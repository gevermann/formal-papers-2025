module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji,
"Fisher entropic Fokker--Planck model of monatomic rarefied gases",
arXiv:2509.06610v1 (staged 2025-09-08 preprint), https://arxiv.org/abs/2509.06610v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2509_06610.BoltzmannMoments
public import Papers.arxiv_2509_06610.Notation

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Truesdell Analyticity and Exponential Trend to Equilibrium (Theorem 4.2)

Section 4.3 (`\label{subsec:weak-consistency}`, Theorem 4.2 `\label{theorem:prod-terms}`) and
Maxwell-molecule stress and heat-flux relaxation (`main.tex:555`) of
Montanaro–Netterdon–Torrilhon–Gorji (`arXiv:2509.06610`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_06610

open MeasureTheory Real
open scoped Matrix

/-! ### Truesdell Analyticity and Exponential Trend to Equilibrium (Theorem 4.2) -/

section TruesdellTrendToEquilibrium

/-- Real-analyticity on `ℝ` together with exponential relaxation `|y(t) - y_eq| ≤ C e^{-α t}`
for `t ≥ 0` (`C ≥ 0, α > 0`). -/
def IsAnalyticExpRelaxing (y : ℝ → ℝ) (yEq : ℝ) : Prop :=
  AnalyticOnNhd ℝ y Set.univ ∧
    ∃ C ≥ 0, ∃ α > 0, ∀ t ≥ 0, |y t - yEq| ≤ C * Real.exp (-α * t)
@[simp, grind =] theorem isAnalyticExpRelaxing_iff (y : ℝ → ℝ) (yEq : ℝ) :
    IsAnalyticExpRelaxing y yEq ↔ AnalyticOnNhd ℝ y Set.univ ∧
      ∃ C ≥ 0, ∃ α > 0, ∀ t ≥ 0, |y t - yEq| ≤ C * Real.exp (-α * t) := by rfl

/-- Constant trajectories are trivially analytic and exponentially relaxing. -/
theorem isAnalyticExpRelaxing_const (c : ℝ) : IsAnalyticExpRelaxing (fun _ ↦ c) c :=
  ⟨fun _ _ ↦ analyticAt_const, 0, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Sum closure of `IsAnalyticExpRelaxing`. -/
theorem IsAnalyticExpRelaxing.add {y₁ y₂ : ℝ → ℝ} {e₁ e₂ : ℝ}
    (h₁ : IsAnalyticExpRelaxing y₁ e₁) (h₂ : IsAnalyticExpRelaxing y₂ e₂) :
    IsAnalyticExpRelaxing (fun t ↦ y₁ t + y₂ t) (e₁ + e₂) := by
  rcases h₁ with ⟨ha₁, C₁, hC₁, α₁, hα₁, hd₁⟩; rcases h₂ with ⟨ha₂, C₂, hC₂, α₂, hα₂, hd₂⟩
  refine ⟨fun t ht ↦ (ha₁ t ht).fun_add (ha₂ t ht), C₁ + C₂, add_nonneg hC₁ hC₂,
    min α₁ α₂, lt_min hα₁ hα₂, fun t ht ↦ ?_⟩
  have he1 : Real.exp (-α₁ * t) ≤ Real.exp (-min α₁ α₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left α₁ α₂])
  have he2 : Real.exp (-α₂ * t) ≤ Real.exp (-min α₁ α₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right α₁ α₂])
  calc |y₁ t + y₂ t - (e₁ + e₂)| = |(y₁ t - e₁) + (y₂ t - e₂)| := by ring_nf
    _ ≤ |y₁ t - e₁| + |y₂ t - e₂| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (-α₁ * t) + C₂ * Real.exp (-α₂ * t) := add_le_add (hd₁ t ht) (hd₂ t ht)
    _ ≤ C₁ * Real.exp (-min α₁ α₂ * t) + C₂ * Real.exp (-min α₁ α₂ * t) := by gcongr
    _ = (C₁ + C₂) * Real.exp (-min α₁ α₂ * t) := by ring

/-- Scalar-multiplication closure of `IsAnalyticExpRelaxing`. -/
theorem IsAnalyticExpRelaxing.const_mul (c : ℝ) {y : ℝ → ℝ} {e : ℝ}
    (hy : IsAnalyticExpRelaxing y e) : IsAnalyticExpRelaxing (fun t ↦ c * y t) (c * e) := by
  rcases hy with ⟨ha, C, hC, α, hα, hd⟩
  refine ⟨fun t ht ↦ analyticAt_const.fun_mul (ha t ht), |c| * C, mul_nonneg (abs_nonneg _) hC,
    α, hα, fun t ht ↦ ?_⟩
  calc |c * y t - c * e| = |c| * |y t - e| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (C * Real.exp (-α * t)) := mul_le_mul_of_nonneg_left (hd t ht) (abs_nonneg _)
    _ = |c| * C * Real.exp (-α * t) := by ring

/-- Product closure of `IsAnalyticExpRelaxing`. -/
theorem IsAnalyticExpRelaxing.mul {y₁ y₂ : ℝ → ℝ} {e₁ e₂ : ℝ}
    (h₁ : IsAnalyticExpRelaxing y₁ e₁) (h₂ : IsAnalyticExpRelaxing y₂ e₂) :
    IsAnalyticExpRelaxing (fun t ↦ y₁ t * y₂ t) (e₁ * e₂) := by
  rcases h₁ with ⟨ha₁, C₁, hC₁, α₁, hα₁, hd₁⟩; rcases h₂ with ⟨ha₂, C₂, hC₂, α₂, hα₂, hd₂⟩
  refine ⟨fun t ht ↦ (ha₁ t ht).fun_mul (ha₂ t ht), C₁ * (|e₂| + C₂) + |e₁| * C₂,
    by positivity, min α₁ α₂, lt_min hα₁ hα₂, fun t ht ↦ ?_⟩
  have he1 : Real.exp (-α₁ * t) ≤ Real.exp (-min α₁ α₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left α₁ α₂])
  have he2 : Real.exp (-α₂ * t) ≤ Real.exp (-min α₁ α₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right α₁ α₂])
  have hb2 : |y₂ t| ≤ |e₂| + C₂ := by
    have he0 : Real.exp (-α₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [(abs_sub_abs_le_abs_sub (y₂ t) e₂).trans (hd₂ t ht)]
  have h1' := hd₁ t ht; have h2' := hd₂ t ht
  calc |y₁ t * y₂ t - e₁ * e₂| = |(y₁ t - e₁) * y₂ t + e₁ * (y₂ t - e₂)| := by ring_nf
    _ ≤ |y₁ t - e₁| * |y₂ t| + |e₁| * |y₂ t - e₂| := by
        simpa only [abs_mul] using abs_add_le ((y₁ t - e₁) * y₂ t) (e₁ * (y₂ t - e₂))
    _ ≤ C₁ * Real.exp (-α₁ * t) * (|e₂| + C₂) + |e₁| * (C₂ * Real.exp (-α₂ * t)) := by gcongr
    _ ≤ C₁ * Real.exp (-min α₁ α₂ * t) * (|e₂| + C₂) +
          |e₁| * (C₂ * Real.exp (-min α₁ α₂ * t)) := by gcongr
    _ = (C₁ * (|e₂| + C₂) + |e₁| * C₂) * Real.exp (-min α₁ α₂ * t) := by ring

/-- Any `MvPolynomial` evaluated on analytic exponentially relaxing coordinates is again analytic
and exponentially relaxing. -/
theorem IsAnalyticExpRelaxing.mvPolynomial {σ : Type*} (Q : MvPolynomial σ ℝ)
    {m : σ → ℝ → ℝ} {mEq : σ → ℝ} (hm : ∀ i, IsAnalyticExpRelaxing (m i) (mEq i)) :
    IsAnalyticExpRelaxing (fun t ↦ MvPolynomial.eval (fun i ↦ m i t) Q)
      (MvPolynomial.eval mEq Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using isAnalyticExpRelaxing_const a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hm i)

/-- Evaluating any `MvPolynomial` over a `Fintype` is real-analytic everywhere. -/
theorem analyticAt_mvPolynomial_eval {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    AnalyticAt ℝ (fun u : σ → ℝ ↦ MvPolynomial.eval u P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
      have hi := (ContinuousLinearMap.proj (R := ℝ) (ι := σ) (φ := fun _ ↦ ℝ) i).analyticAt x
      simpa only [map_mul, MvPolynomial.eval_X, ContinuousLinearMap.proj_apply] using
        hp.fun_mul hi

/-- Real-analyticity on `ℝ` for every solution of an autonomous polynomial ODE `Z'(t) = P(Z t)`. -/
theorem analyticOnNhd_of_hasDerivAt_mvPolynomial_ode {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) {Z : ℝ → Fin n → ℝ}
    (hZ : ∀ t, HasDerivAt Z (fun i ↦ MvPolynomial.eval (Z t) (P i)) t) :
    AnalyticOnNhd ℝ Z Set.univ := fun t _ ↦
  (ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc (a := t - 1) (b := t + 1)
    (fun s _ ↦ (hZ s).hasDerivWithinAt)
    (fun s _ ↦ analyticAt_pi_iff.mpr fun i ↦ analyticAt_mvPolynomial_eval (P i) (Z s)))
    t ⟨by linarith, by linarith⟩

/-- Real-analyticity on `ℝ` for any solution of `x'(t) = A *ᵥ (x t - xEq) + b t` with `b`
analytic on `ℝ`. -/
theorem analyticOnNhd_of_nonautonomous_linear_ode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (xEq : Fin n → ℝ) {b x : ℝ → Fin n → ℝ} (hb : AnalyticOnNhd ℝ b Set.univ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ (x t - xEq) + b t) t) :
    AnalyticOnNhd ℝ x Set.univ := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := A.mulVecLin.toContinuousLinearMap
  let F : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p ↦ (1, L p.2 - L xEq + b p.1)
  have hF_an : ∀ p : ℝ × (Fin n → ℝ), AnalyticAt ℝ F p := fun p ↦
    AnalyticAt.prod analyticAt_const
      ((((L.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).analyticAt p).sub
        analyticAt_const).add
        ((hb p.1 trivial).comp ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).analyticAt p)))
  let Z : ℝ → ℝ × (Fin n → ℝ) := fun t ↦ (t, x t)
  have hZ : ∀ t, HasDerivAt Z (F (Z t)) t := fun t ↦ by
    have hLsub : L (x t) - L xEq = A *ᵥ (x t - xEq) := by rw [← map_sub]; rfl
    refine ((hasDerivAt_id t).hasFDerivAt.prodMk (hx t).hasFDerivAt).hasDerivAt.congr_deriv ?_
    ext <;> simp [F, Z, hLsub]
  intro t _
  have han := ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc (a := t - 1) (b := t + 1)
    (fun s _ ↦ (hZ s).hasDerivWithinAt) (fun s _ ↦ hF_an (Z s))
  exact ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).analyticAt (Z t)).comp
    (han t ⟨by linarith, by linarith⟩)

/-- Exact closed-form integrating-factor solution for homogeneous scalar relaxation
`y'(t) = -ν * (y t - yEq)`. -/
theorem eq_add_mul_exp_of_hasDerivAt {y : ℝ → ℝ} {ν yEq : ℝ}
    (hy : ∀ t, HasDerivAt y (-ν * (y t - yEq)) t) (t : ℝ) :
    y t = yEq + (y 0 - yEq) * Real.exp (-ν * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (ν * s) * (y s - yEq)
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have he := ((hasDerivAt_id' s).const_mul ν |>.congr_deriv (mul_one ν)).exp
    exact (he.fun_mul ((hy s).sub_const yEq)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hconst
  have hmul := congr_arg (· * Real.exp (-ν * t)) hconst
  calc y t = yEq + (Real.exp (ν * t) * (y t - yEq)) * Real.exp (-ν * t) := by
        rw [mul_assoc, mul_comm (y t - yEq), ← mul_assoc, ← Real.exp_add]; simp [add_neg_cancel]
    _ = yEq + (y 0 - yEq) * Real.exp (-ν * t) := by rw [hmul]

private lemma expDecay_of_hasDerivAt_le {E : ℝ → ℝ} {μ C₀ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hE_nn : ∀ t ≥ 0, 0 ≤ E t)
    (hderiv : ∀ t ≥ 0, ∃ E', HasDerivAt E E' t ∧ E' ≤ -μ * E t + C₀ * Real.exp (-β * t)) :
    ∃ C ≥ 0, ∃ α > 0, ∀ t ≥ 0, E t ≤ C * Real.exp (-α * t) := by
  let α : ℝ := min μ (β / 2)
  have hα_pos : 0 < α := lt_min hμ (half_pos hβ)
  have hα_le : α ≤ μ := min_le_left _ _
  have hβα : 0 < β - α := by linarith [min_le_right μ (β / 2)]
  let h : ℝ → ℝ := fun t ↦ Real.exp (α * t) * E t + (C₀ / (β - α)) * Real.exp (-(β - α) * t)
  have hh' : ∀ t ≥ 0, ∃ E', E' ≤ -μ * E t + C₀ * Real.exp (-β * t) ∧
      HasDerivAt h (Real.exp (α * t) * α * E t + Real.exp (α * t) * E' +
        (C₀ / (β - α)) * (Real.exp (-(β - α) * t) * -(β - α))) t := fun t ht ↦ by
    obtain ⟨E', hE', hle⟩ := hderiv t ht
    have he1 := ((hasDerivAt_id' t).const_mul α |>.congr_deriv (mul_one α)).exp
    have he2 := (((hasDerivAt_id' t).const_mul (-(β - α)) |>.congr_deriv
      (mul_one _)).exp).const_mul (C₀ / (β - α))
    exact ⟨E', hle, (he1.fun_mul hE').fun_add he2⟩
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    ContinuousOn.add ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul fun t ht ↦
        (hderiv t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (Continuous.continuousOn (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv h) (convex_Ici 0) hh_cont
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        obtain ⟨_, _, hdt⟩ := hh' t ht0
        exact hdt.deriv ▸ hdt.hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        obtain ⟨E', hle, hdt⟩ := hh' t ht0; rw [hdt.deriv]
        have h1 : E' + α * E t ≤ -(μ - α) * E t + C₀ * Real.exp (-β * t) := by linarith
        have h2 : -(μ - α) * E t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (hE_nn t ht0)
        have hsub : Real.exp (α * t) * (E' + α * E t) ≤ C₀ * Real.exp (-(β - α) * t) := by
          calc Real.exp (α * t) * (E' + α * E t)
              ≤ Real.exp (α * t) * (C₀ * Real.exp (-β * t)) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = C₀ * Real.exp (-(β - α) * t) := by
                rw [mul_left_comm, ← Real.exp_add]; ring_nf
        have hsimp : (C₀ / (β - α)) * (Real.exp (-(β - α) * t) * -(β - α)) =
            -(C₀ * Real.exp (-(β - α) * t)) := by field_simp
        linarith)
  refine ⟨E 0 + C₀ / (β - α), add_nonneg (hE_nn 0 le_rfl) (div_nonneg hC₀ hβα.le), α, hα_pos,
    fun t ht ↦ ?_⟩
  have hle0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  have hdrop : Real.exp (α * t) * E t ≤ h t := le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hC₀ hβα.le) (Real.exp_pos _).le)
  have h0 : h 0 = E 0 + C₀ / (β - α) := by simp [h]
  have hmul := mul_le_mul_of_nonneg_right (hdrop.trans (hle0.trans_eq h0))
    (Real.exp_pos (-α * t)).le
  calc E t = (Real.exp (α * t) * E t) * Real.exp (-α * t) := by
        rw [mul_assoc, mul_comm (E t), ← mul_assoc, ← Real.exp_add]; simp [add_neg_cancel]
    _ ≤ (E 0 + C₀ / (β - α)) * Real.exp (-α * t) := hmul

/-- Rayleigh-quotient spectral lower bound for any positive-definite real matrix `M.PosDef`. -/
theorem rayleigh_lower_bound_posDef {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ μ > 0, ∀ v : n → ℝ, μ * (∑ i : n, v i ^ 2) ≤ v ⬝ᵥ M *ᵥ v := by
  classical
  let q : EuclideanSpace ℝ n → ℝ := fun u ↦ (u : n → ℝ) ⬝ᵥ M *ᵥ (u : n → ℝ)
  have hq_cont : Continuous q := by
    have : q = fun u : EuclideanSpace ℝ n ↦ ∑ i : n, ∑ j : n, M i j * u i * u j := funext fun u ↦ by
      simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]; exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)).mul
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j))
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let u₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]; simp [u₀, Pi.single_apply, ite_pow]
  obtain ⟨uMin, huMin_mem, huMin_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn ⟨u₀, hu₀⟩ hq_cont.continuousOn
  have huMin_ne : (uMin : n → ℝ) ≠ 0 := fun h0 ↦ by
    have hn : ‖uMin‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huMin_mem
    have : uMin = 0 := WithLp.equiv 2 (n → ℝ) |>.injective (by simpa using h0)
    simp [this] at hn
  refine ⟨q uMin, by simpa [q] using hM.dotProduct_mulVec_pos huMin_ne, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · let w : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv (congr_arg WithLp.ofLp h0)
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hmem : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hwn.ne']
    have hmin : q uMin ≤ q (‖w‖⁻¹ • w) := huMin_min hmem
    have hq_hom : q (‖w‖⁻¹ • w) = (‖w‖ ^ 2)⁻¹ * (v ⬝ᵥ M *ᵥ v) := by
      change (‖w‖⁻¹ • v) ⬝ᵥ M *ᵥ (‖w‖⁻¹ • v) = _
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [hq_hom] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖w‖)
    rw [mul_assoc, mul_comm (v ⬝ᵥ M *ᵥ v), ← mul_assoc ((‖w‖ ^ 2)⁻¹),
      inv_mul_cancel₀ (sq_pos_of_pos hwn).ne', one_mul, EuclideanSpace.real_norm_sq_eq w] at hmul
    exact hmul

/-- Analyticity and exponential decay `‖x t - xEq‖ ≤ C * exp(-α * t)` for Hurwitz symmetric
negative-definite matrix ODEs `x'(t) = A *ᵥ (x t - xEq) + b t` with `(-A).PosDef`. -/
theorem expDecay_posDef_ode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : (-A).PosDef)
    (xEq : Fin n → ℝ) {b x : ℝ → Fin n → ℝ} (hb_an : AnalyticOnNhd ℝ b Set.univ)
    (hb_dec : ∃ B ≥ 0, ∃ β > 0, ∀ t ≥ 0, ‖b t‖ ≤ B * Real.exp (-β * t))
    (hx : ∀ t, HasDerivAt x (A *ᵥ (x t - xEq) + b t) t) :
    AnalyticOnNhd ℝ x Set.univ ∧
      ∃ C ≥ 0, ∃ α > 0, ∀ t ≥ 0, ‖x t - xEq‖ ≤ C * Real.exp (-α * t) := by
  refine ⟨analyticOnNhd_of_nonautonomous_linear_ode A xEq hb_an hx, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun t _ ↦ by
      have : x t - xEq = 0 := funext fun i ↦ Fin.elim0 i; simp [this]⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨μ, hμ, hray⟩ := rayleigh_lower_bound_posDef hA
    rcases hb_dec with ⟨B, hB, β, hβ, hbd⟩
    let E : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (x t i - xEq i) ^ 2
    have hEd : ∃ C ≥ 0, ∃ α > 0, ∀ t ≥ 0, E t ≤ C * Real.exp (-α * t) :=
      expDecay_of_hasDerivAt_le hμ (by positivity : 0 < 2 * β)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg B)) hμ.le)
        (fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun t ht ↦ by
          have hcomp : ∀ i : Fin n, HasDerivAt (fun s ↦ (x s i - xEq i) ^ 2)
              (2 * (x t i - xEq i) * (A *ᵥ (x t - xEq) + b t) i) t := fun i ↦ by
            have hd := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t
              (hx t)).sub_const (xEq i)
            have hmul : HasDerivAt (fun s ↦ (x s i - xEq i) * (x s i - xEq i))
                ((A *ᵥ (x t - xEq) + b t) i * (x t i - xEq i) +
                  (x t i - xEq i) * (A *ᵥ (x t - xEq) + b t) i) t := by
              simpa [ContinuousLinearMap.proj_apply] using hd.fun_mul hd
            exact (hmul.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun s ↦ sq _)).congr_deriv (by ring)
          refine ⟨∑ i : Fin n, 2 * (x t i - xEq i) * (A *ᵥ (x t - xEq) + b t) i,
            HasDerivAt.fun_sum fun i _ ↦ hcomp i, ?_⟩
          have hdot : (∑ i : Fin n, 2 * (x t i - xEq i) * (A *ᵥ (x t - xEq) + b t) i) =
              -2 * ((x t - xEq) ⬝ᵥ (-A) *ᵥ (x t - xEq)) + 2 * ((x t - xEq) ⬝ᵥ b t) := by
            simp only [dotProduct, Matrix.neg_mulVec, Pi.neg_apply, Pi.add_apply, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.sub_apply]; ring
          have ham : 2 * ((x t - xEq) ⬝ᵥ b t) ≤ μ * E t + (∑ i : Fin n, b t i ^ 2) / μ := by
            rw [Finset.sum_div, Finset.mul_sum, show 2 * ((x t - xEq) ⬝ᵥ b t) =
              ∑ i : Fin n, 2 * (x t i - xEq i) * b t i from by
              simp [dotProduct, Finset.mul_sum, mul_assoc], ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hsq : 2 * (x t i - xEq i) * b t i * μ ≤
                (μ * (x t i - xEq i)) ^ 2 + b t i ^ 2 := by
              nlinarith [sq_nonneg (μ * (x t i - xEq i) - b t i)]
            have hdiv := div_le_div_of_nonneg_right hsq hμ.le
            have hrew : ((μ * (x t i - xEq i)) ^ 2 + b t i ^ 2) / μ =
                μ * (x t i - xEq i) ^ 2 + b t i ^ 2 / μ := by field_simp
            have hrewL : 2 * (x t i - xEq i) * b t i * μ / μ = 2 * (x t i - xEq i) * b t i := by
              field_simp
            linarith
          have hbn : (∑ i : Fin n, b t i ^ 2) ≤ (n : ℝ) * B ^ 2 * Real.exp (-(2 * β) * t) := by
            calc ∑ i : Fin n, b t i ^ 2
                ≤ ∑ _ : Fin n, (B * Real.exp (-β * t)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
                      ((norm_le_pi_norm (b t) i).trans (hbd t ht)) 2
              _ = (n : ℝ) * B ^ 2 * Real.exp (-(2 * β) * t) := by
                    simp [Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]; ring_nf
          have hray' := hray (x t - xEq); simp only [Pi.sub_apply] at hray'
          have hdivb : (∑ i : Fin n, b t i ^ 2) / μ ≤
              ((n : ℝ) * B ^ 2 / μ) * Real.exp (-(2 * β) * t) :=
            (div_le_div_of_nonneg_right hbn hμ.le).trans_eq (by ring)
          dsimp only [E] at *; linarith
    obtain ⟨C, hC, α, hα, hE⟩ := hEd
    refine ⟨√C, Real.sqrt_nonneg _, α / 2, half_pos hα, fun t ht ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    intro i
    have hsq : |x t i - xEq i| ^ 2 ≤ C * Real.exp (-α * t) := by
      rw [sq_abs]
      exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x t j - xEq j))
        (Finset.mem_univ i)).trans (hE t ht)
    calc ‖(x t - xEq) i‖ = √(|x t i - xEq i| ^ 2) := by
          rw [Real.norm_eq_abs, Pi.sub_apply, Real.sqrt_sq (abs_nonneg _)]
      _ ≤ √(C * Real.exp (-α * t)) := Real.sqrt_le_sqrt hsq
      _ = √C * Real.exp (-(α / 2) * t) := by
          rw [Real.sqrt_mul hC, ← Real.exp_half]; congr 2; ring

/-- Analyticity and exponential relaxation for inhomogeneous scalar linear ODE
`y'(t) = -ν * (y t - yEq) + r t` with `0 < ν` and analytic exponentially decaying `r`. -/
theorem expDecay_scalar_inhomog {y r : ℝ → ℝ} {ν yEq : ℝ} (hν : 0 < ν)
    (hr : IsAnalyticExpRelaxing r 0) (hy : ∀ t, HasDerivAt y (-ν * (y t - yEq) + r t) t) :
    IsAnalyticExpRelaxing y yEq := by
  rcases hr with ⟨hr_an, B, hB, β, hβ, hr_dec⟩
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-ν)]]
  have hA : (-A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i; fin_cases j; simp [A]) fun v hv ↦ ?_
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.neg_apply,
      A, Matrix.of_apply, Matrix.cons_val_zero, neg_neg]
    rw [mul_left_comm]; exact mul_pos hν (mul_self_pos.mpr hv0)
  have hZ : ∀ t, HasDerivAt (fun s (_ : Fin 1) ↦ y s)
      (A *ᵥ ((fun _ : Fin 1 ↦ y t) - fun _ ↦ yEq) + fun _ ↦ r t) t := fun t ↦ by
    convert (hasFDerivAt_pi.mpr fun (_ : Fin 1) ↦ (hy t).hasFDerivAt).hasDerivAt using 1
    ext i; simp [A, dotProduct]
  obtain ⟨han, C, hC, α, hα, hdec⟩ := expDecay_posDef_ode A hA (fun _ ↦ yEq)
    (fun t _ ↦ analyticAt_pi_iff.mpr fun _ ↦ hr_an t trivial)
    ⟨B, hB, β, hβ, fun t ht ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB (Real.exp_pos _).le)]
      intro _; simpa using hr_dec t ht⟩ hZ
  refine ⟨fun t ht ↦ (analyticAt_pi_iff.mp (han t ht)) 0, C, hC, α, hα, fun t ht ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((fun (_ : Fin 1) ↦ y t) - fun _ ↦ yEq) 0).trans
    (hdec t ht)

private lemma scalar_homog_relaxation {y : ℝ → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hy : ∀ t, HasDerivAt y (-ν * y t) t) :
    (∀ t, y t = y 0 * Real.exp (-ν * t)) ∧ IsAnalyticExpRelaxing y 0 := by
  have hy' : ∀ t, HasDerivAt y (-ν * (y t - 0)) t := fun t ↦ by simpa only [sub_zero] using hy t
  exact ⟨fun t ↦ by simpa only [zero_add, sub_zero] using eq_add_mul_exp_of_hasDerivAt hy' t,
    expDecay_scalar_inhomog hν (isAnalyticExpRelaxing_const 0) fun t ↦ by
      simpa only [add_zero] using hy' t⟩

/-- Maxwell-molecule stress tensor relaxation (`main.tex:555` and Theorem 4.2 Eq. (20)):
any trajectory `σ(t) = stressTensor (f t)` solving the homogeneous Boltzmann moment ODE
relaxes exponentially to `0` at rate `2 * κ * M₀ * ρ / 5` and is real-analytic on `ℝ`. -/
theorem maxwell_stress_relaxation {κ ρ : ℝ} (hκ : 0 < κ) (hρ_pos : 0 < ρ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ t, Measurable (f t))
    (hf_int : ∀ t, Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * |f t v|))
    (hρ : ∀ t, gasDensity (f t) = ρ)
    (hode : ∀ t i j, HasDerivAt (fun s ↦ stressTensor (f s) i j)
      (boltzmannProduction κ (fun v ↦ (v - meanVel (f t)) i * (v - meanVel (f t)) j -
        (if i = j then ‖v - meanVel (f t)‖ ^ 2 / 3 else 0)) (f t)) t) :
    ∀ i j : Fin 3,
      (∀ t : ℝ, stressTensor (f t) i j =
        stressTensor (f 0) i j * Real.exp (-(2 * κ * sphereSurfaceMass * ρ / 5) * t)) ∧
      IsAnalyticExpRelaxing (fun t ↦ stressTensor (f t) i j) 0 := by
  have hν : 0 < 2 * κ * sphereSurfaceMass * ρ / 5 := by have := sphereSurfaceMass_pos; positivity
  refine fun i j ↦ scalar_homog_relaxation hν fun t ↦ ?_
  have hd := hode t i j
  rw [boltzmann_stressTensor_production κ (hf t) (hf_int t) (hρ t) hρ_pos.ne' i j] at hd
  exact hd.congr_deriv (by ring)

/-- Maxwell-molecule heat-flux relaxation (Theorem 4.2 Eq. (20)): any trajectory
`q(t) = heatFlux (f t)` solving the homogeneous Boltzmann heat-flux moment ODE relaxes
exponentially to `0` at rate `(2/3) * (2 * κ * M₀ * ρ / 5)` and is real-analytic on `ℝ`. -/
theorem maxwell_heatFlux_relaxation {κ ρ : ℝ} (hκ : 0 < κ) (hρ_pos : 0 < ρ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ t, Measurable (f t))
    (hf_int : ∀ t, Integrable (fun v ↦ (1 + ‖v‖ ^ 3) * |f t v|))
    (hρ : ∀ t, gasDensity (f t) = ρ)
    (hode : ∀ t i, HasDerivAt (fun s ↦ heatFlux (f s) i)
      (boltzmannProduction κ (fun v ↦ (v - meanVel (f t)) i * ‖v - meanVel (f t)‖ ^ 2 / 2)
        (f t)) t) :
    ∀ i : Fin 3,
      (∀ t : ℝ, heatFlux (f t) i =
        heatFlux (f 0) i *
          Real.exp (-((2 / 3 : ℝ) * (2 * κ * sphereSurfaceMass * ρ / 5)) * t)) ∧
      IsAnalyticExpRelaxing (fun t ↦ heatFlux (f t) i) 0 := by
  have hν : 0 < (2 / 3 : ℝ) * (2 * κ * sphereSurfaceMass * ρ / 5) := by
    have := sphereSurfaceMass_pos; positivity
  refine fun i ↦ scalar_homog_relaxation hν fun t ↦ ?_
  have hd := hode t i
  rw [boltzmann_heatFlux_production κ (hf t) (hf_int t) (hρ t) hρ_pos.ne' i] at hd
  exact hd.congr_deriv (by ring)

/-- **Theorem 4.2 (`theorem:prod-terms`, Truesdell trend to equilibrium)**: any graded finite
polynomial Boltzmann moment hierarchy `M n t j` (`n : ℕ, j : Fin (K n)`) solving Eq. (20)
with conserved levels (`ν n = 0`) and lower-triangular polynomial coupling vanishing at
equilibrium `M_eq` is real-analytic on `ℝ` and relaxes exponentially to `M_eq n j` at every
level `n` and component `j`. -/
theorem truesdell_hierarchical_trend_to_equilibrium {K : ℕ → ℕ}
    (M : (n : ℕ) → ℝ → Fin (K n) → ℝ) (M_eq : (n : ℕ) → Fin (K n) → ℝ)
    (ν : ℕ → ℝ) (F : (n : ℕ) → Fin (K n) → MvPolynomial ((k : Fin n) × Fin (K k)) ℝ)
    (hν : ∀ n, 0 ≤ ν n)
    (hcons : ∀ n, ν n = 0 → ∀ t j, M n t j = M_eq n j)
    (hF_eq : ∀ n j, MvPolynomial.eval (fun p : (k : Fin n) × Fin (K k) ↦ M_eq p.1 p.2)
      (F n j) = 0)
    (hode : ∀ n, 0 < ν n → ∀ j t, HasDerivAt (fun s ↦ M n s j)
      (-ν n * (M n t j - M_eq n j) +
        MvPolynomial.eval (fun p : (k : Fin n) × Fin (K k) ↦ M p.1 t p.2) (F n j)) t) :
    ∀ n j, IsAnalyticExpRelaxing (fun t ↦ M n t j) (M_eq n j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro j
      rcases (hν n).eq_or_lt with h0 | hpos
      · have hconst : (fun t ↦ M n t j) = fun _ ↦ M_eq n j := funext fun t ↦ hcons n h0.symm t j
        rw [hconst]; exact isAnalyticExpRelaxing_const _
      · have hsub : ∀ p : (k : Fin n) × Fin (K k),
            IsAnalyticExpRelaxing (fun t ↦ M p.1 t p.2) (M_eq p.1 p.2) :=
          fun p ↦ ih p.1 p.1.isLt p.2
        have hr : IsAnalyticExpRelaxing (fun t ↦
            MvPolynomial.eval (fun p : (k : Fin n) × Fin (K k) ↦ M p.1 t p.2) (F n j)) 0 := by
          simpa [hF_eq n j] using IsAnalyticExpRelaxing.mvPolynomial (F n j) hsub
        exact expDecay_scalar_inhomog hpos hr (hode n hpos j)

/-- Non-vacuity witness: a nontrivial 3-level coupled polynomial moment hierarchy satisfying
`truesdell_hierarchical_trend_to_equilibrium` with nonzero initial perturbations and quadratic
lower-order coupling. -/
theorem truesdell_coupled_hierarchy_witness :
    let K : ℕ → ℕ := fun _ ↦ 1
    let M : (n : ℕ) → ℝ → Fin (K n) → ℝ := fun n t _ ↦
      if n = 0 then 1 else if n = 1 then Real.exp (-2 * t)
      else Real.exp (-3 * t) + (Real.exp (-4 * t) - Real.exp (-3 * t)) * (-1)
    let M_eq : (n : ℕ) → Fin (K n) → ℝ := fun n _ ↦ if n = 0 then 1 else 0
    ∀ n j, IsAnalyticExpRelaxing (fun t ↦ M n t j) (M_eq n j) := by
  let K : ℕ → ℕ := fun _ ↦ 1
  let M : (n : ℕ) → ℝ → Fin (K n) → ℝ := fun n t _ ↦
    if n = 0 then 1 else if n = 1 then Real.exp (-2 * t)
    else Real.exp (-3 * t) + (Real.exp (-4 * t) - Real.exp (-3 * t)) * (-1)
  let M_eq : (n : ℕ) → Fin (K n) → ℝ := fun n _ ↦ if n = 0 then 1 else 0
  let ν : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 2 else 3
  let F : (n : ℕ) → Fin (K n) → MvPolynomial ((k : Fin n) × Fin (K k)) ℝ := fun n _ ↦
    if hn : 1 < n then MvPolynomial.X ⟨⟨1, hn⟩, 0⟩ ^ 2 else 0
  refine truesdell_hierarchical_trend_to_equilibrium M M_eq ν F
    (fun n ↦ by dsimp only [ν]; split_ifs <;> norm_num)
    (fun n hn t j ↦ by dsimp only [ν, M, M_eq] at *; split_ifs at hn ⊢ <;> simp_all)
    (fun n j ↦ by dsimp only [F, M_eq]; split_ifs with hn <;> simp) fun n hpos j t ↦ ?_
  have hexp : ∀ a : ℝ, HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
    fun a ↦ (((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by ring)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [ν] at hpos
  rcases eq_or_ne n 1 with rfl | hn1
  · simpa [M, M_eq, ν, F] using hexp (-2)
  · have hn : 1 < n := by omega
    have hsq : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by rw [← Real.exp_nat_mul]; ring_nf
    have h1 := ((hexp (-3)).fun_add (((hexp (-4)).fun_sub (hexp (-3))).mul_const (-1))).congr_deriv
      (show (-3 * Real.exp (-3 * t) + (-4 * Real.exp (-4 * t) - -3 * Real.exp (-3 * t)) * -1) =
        -3 * ((Real.exp (-3 * t) + (Real.exp (-4 * t) - Real.exp (-3 * t)) * (-1)) - 0) +
          Real.exp (-2 * t) ^ 2 by rw [← hsq]; ring)
    simpa [M, M_eq, ν, F, hn0, hn1, hn] using h1

/-- Sharpness witness: without strictly positive relaxation rate (`ν = 0`), a nonzero constant
trajectory does not relax exponentially to `0`. -/
theorem not_isAnalyticExpRelaxing_const_ne : ¬ IsAnalyticExpRelaxing (fun _ ↦ 1) 0 := by
  rintro ⟨_, C, hC, α, hα, hdec⟩
  have h1 : (1 : ℝ) ≤ C * Real.exp (-C) := by
    simpa [sub_zero, abs_one, mul_div_cancel₀ _ hα.ne'] using hdec (C / α) (div_nonneg hC hα.le)
  have h3 : Real.exp (-C) ≤ (C + 1)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (Real.add_one_le_exp C)
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  have h5 : C * (C + 1)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  linarith

end TruesdellTrendToEquilibrium

end Papers.arxiv_2509_06610
