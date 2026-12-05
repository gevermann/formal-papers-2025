module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Papers.arxiv_2504_00268.OscillatorLimitCycle
public import Papers.arxiv_2504_00268.SecondOrderUniform

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.Basic

/-!
# Main Limit-Cycle Theorems for Polynomial Planar Systems

Assembles the coordinate-reduction machinery (`SecondOrderExpansion`, `SecondOrderUniform`,
`UniformInverse`) with the Poincaré return-map limit-cycle analysis (`OscillatorLimitCycle`) to
prove the main theorems of `arXiv:2504.00268`:

- `proposition_3rdLC_uniform`: uniform quantitative limit-cycle existence, uniqueness, stability,
  sinusoidal approximation, sharp `G₂ = 0` frequency, and original-coordinate lifting for
  uniformly bounded families of concordant polynomial planar systems.
- `proposition_3rdLC`: filter-family version of Proposition `\ref{3rdLC}` (repaired with the
  exact `1 / √δ_α` damping factor, effective Bautin coefficient `p3EffIntegral`, and non-inverted
  frequency `kbmPhaseFreq`).
- `final_proposition`: Final Proposition (`Template.tex:689-693`) giving the $O(|\tau_\alpha|)$
  approximation of the limit cycle $X(t)$ in the original planar coordinates `\eqref{ODE1}`
  (repaired with `√|τ_α|` for both supercritical and subcritical branches).
- `intro_theorem` and `intro_theorem_limit_const`: Introduction Theorem (`Template.tex:200-222`),
  repaired with the $\sqrt{\delta_\alpha}$ time scale in $\sin(\sqrt{\delta_\alpha}\omega_\alpha t)$
  and providing both parameter-dependent and limit-constant `r₀` approximations.

All proofs use standard Lean axioms only.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Introduction Theorem (`Template.tex:200-222`),
  - Section 2, Proposition `\ref{3rdLC}` (`Template.tex:633-655`),
  - Section 2, Final Proposition (`Template.tex:689-693`).
-/

public section

open scoped Topology Real
open Filter Real Set Matrix

namespace Papers.arxiv_2504_00268

/-! ### 1. Quadratic Inverse Remainder Bound and Uniform Master Theorem -/

/-- Uniform $O(\|Y\|^2)$ deviation of a local right inverse `Hinv` of `polyCoordMap Γ m Θ` from
its linear part `Γ⁻¹ *ᵥ Y` on `‖Y‖ ≤ 1`. -/
theorem norm_localInverse_sub_linear_le {m : ℕ} {c₀ M_Γ M_Θ C_inv : ℝ}
    {Γ : Matrix (Fin 2) (Fin 2) ℝ} {Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Y : Fin 2 → ℝ}
    (hc₀ : 0 < c₀) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) (hCinv : 0 ≤ C_inv)
    (hdet : c₀ ≤ |Γ.det|) (hΓM : ∀ i j, |Γ i j| ≤ M_Γ)
    (hΘM : ∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ k i j| ≤ M_Θ)
    (hinv : polyCoordMap Γ m Θ (Hinv Y) = Y) (hnorm : ‖Hinv Y‖ ≤ C_inv * ‖Y‖)
    (hY1 : ‖Y‖ ≤ 1) :
    let K_inv : ℝ := 2 * (M_Γ / c₀)
    let C_nl : ℝ := ∑ k ∈ Finset.Icc 2 m, ((k + 1 : ℕ) : ℝ) * M_Θ * (max 1 C_inv) ^ k
    ‖Hinv Y - Γ⁻¹.mulVec Y‖ ≤ K_inv * C_nl * ‖Y‖ ^ 2 := by
  intro K_inv C_nl
  have hΓ_ne : Γ.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; linarith
  have hinvΓ : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ_ne)
  have heq : Hinv Y - Γ⁻¹.mulVec Y = -Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv Y)) := by
    have h1 : Γ.mulVec (Hinv Y) = Y - polyNonlinearPart m Θ (Hinv Y) := by
      have := hinv; rw [polyCoordMap_apply] at this; exact eq_sub_of_add_eq this
    have h2 : Hinv Y = Γ⁻¹.mulVec (Y - polyNonlinearPart m Θ (Hinv Y)) := by
      calc Hinv Y = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (Hinv Y) := (one_mulVec _).symm
        _ = (Γ⁻¹ * Γ).mulVec (Hinv Y) := by rw [hinvΓ]
        _ = Γ⁻¹.mulVec (Γ.mulVec (Hinv Y)) := (mulVec_mulVec _ _ _).symm
        _ = Γ⁻¹.mulVec (Y - polyNonlinearPart m Θ (Hinv Y)) := by rw [h1]
    nth_rw 1 [h2]
    rw [mulVec_sub, sub_sub_cancel_left]
  rw [heq, norm_neg]
  have hΓi : ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv Y))‖ ≤
      K_inv * ‖polyNonlinearPart m Θ (Hinv Y)‖ := by
    have h := norm_mulVec_le_of_abs_le (by positivity)
      (abs_inv_fin_two_le hc₀ hdet hΓM) (polyNonlinearPart m Θ (Hinv Y))
    simpa [K_inv, mul_assoc] using h
  have hnl : ‖polyNonlinearPart m Θ (Hinv Y)‖ ≤ C_nl * ‖Y‖ ^ 2 := by
    rw [polyNonlinearPart_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hM : ‖(Θ k).mulVec (monomialVec k (Hinv Y 0) (Hinv Y 1))‖ ≤
        ((k + 1 : ℕ) : ℝ) * M_Θ * ‖monomialVec k (Hinv Y 0) (Hinv Y 1)‖ :=
      norm_mulVec_le_of_abs_le hMΘ (hΘM k hk) _
    have hmon : ‖monomialVec k (Hinv Y 0) (Hinv Y 1)‖ ≤ ‖Hinv Y‖ ^ k :=
      norm_monomialVec_le k (Hinv Y)
    have hCmax : 1 ≤ max 1 C_inv := le_max_left 1 C_inv
    have hX_le : ‖Hinv Y‖ ^ k ≤ (max 1 C_inv) ^ k * ‖Y‖ ^ 2 := by
      calc ‖Hinv Y‖ ^ k
          ≤ (C_inv * ‖Y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hnorm k
        _ = C_inv ^ k * ‖Y‖ ^ k := mul_pow _ _ _
        _ ≤ (max 1 C_inv) ^ k * ‖Y‖ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hCinv (le_max_right 1 C_inv) k)
              (pow_le_pow_of_le_one (norm_nonneg Y) hY1 hk2)
              (pow_nonneg (norm_nonneg Y) k) (pow_nonneg (by positivity) k)
    calc ‖(Θ k).mulVec (monomialVec k (Hinv Y 0) (Hinv Y 1))‖
        ≤ ((k + 1 : ℕ) : ℝ) * M_Θ * ‖Hinv Y‖ ^ k :=
          hM.trans (mul_le_mul_of_nonneg_left hmon (by positivity))
      _ ≤ ((k + 1 : ℕ) : ℝ) * M_Θ * ((max 1 C_inv) ^ k * ‖Y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hX_le (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * M_Θ * (max 1 C_inv) ^ k * ‖Y‖ ^ 2 := by ring
  exact hΓi.trans ((mul_le_mul_of_nonneg_left hnl (by positivity)).trans_eq (by ring))

private lemma norm_fin_two_le_max {a b : ℝ} : ‖![a, b]‖ ≤ max |a| |b| := by
  rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))]
  intro i; fin_cases i
  · simp [Real.norm_eq_abs]
  · simp [Real.norm_eq_abs]

private lemma norm_scaled_pair_le {u v ε sδ M_δ R : ℝ}
    (hε : 0 ≤ ε) (hsδ : 0 ≤ sδ) (hsδ_le : sδ ≤ M_δ) (hMδ : 1 ≤ M_δ)
    (hrad : Real.sqrt (u ^ 2 + v ^ 2) ≤ R) :
    ‖![ε * u, ε * sδ * v]‖ ≤ ε * R * M_δ := by
  have hu : |u| ≤ R := by
    have h1 : u ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith
    calc |u| = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
      _ ≤ Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt h1
      _ ≤ R := hrad
  have hv : |v| ≤ R := by
    have h1 : v ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith
    calc |v| = Real.sqrt (v ^ 2) := (Real.sqrt_sq_eq_abs v).symm
      _ ≤ Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt h1
      _ ≤ R := hrad
  have hR : 0 ≤ R := (abs_nonneg u).trans hu
  refine norm_fin_two_le_max.trans (max_le ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hε]
    calc ε * |u| ≤ ε * R := mul_le_mul_of_nonneg_left hu hε
      _ = ε * R * 1 := (mul_one _).symm
      _ ≤ ε * R * M_δ := mul_le_mul_of_nonneg_left hMδ (by positivity)
  · rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hsδ]
    calc ε * sδ * |v| ≤ ε * M_δ * R :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsδ_le hε) hv (abs_nonneg v) (by positivity)
      _ = ε * R * M_δ := by ring

/-- Uniform quantitative master theorem combining `uniform_reducedNonlinearity_expansion`,
`uniform_localInverse_left_inv`, `rescaledRemainder_polar_bounds`, `oscillator_limit_cycle_exists`,
`rescaled_ode_iff`, and `planar_sol_of_secondOrder_ode` / `secondOrder_ode_of_planar_sol`. -/
theorem proposition_3rdLC_uniform
    {n m : ℕ} {l u η δ_min δ_max m_p M_p c₀ M_J M_φ M_Γ M_Θ T_max M_ω : ℝ}
    (hl : 0 < l) (hlu : l < u) (hη : 0 < η) (hδ_min : 0 < δ_min) (hδ_le : δ_min ≤ δ_max)
    (hmp : 0 < m_p) (hmp_le : m_p ≤ M_p)
    (hc₀ : 0 < c₀) (hMJ : 0 ≤ M_J) (hMφ : 0 ≤ M_φ) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ)
    (hT_max : 0 ≤ T_max) (hMω : 0 ≤ M_ω) :
    ∃ ε₀ > 0, ∃ r_inv > 0, ∃ r_x > 0, ∃ C_r > 0, ∃ C_T > 0, ∃ C_T3 > 0, ∃ C_ω3 > 0,
      ∃ C_approx > 0, ∃ C_X > 0, ∃ c_stab > 0,
      ∀ {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
        {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ},
        IsConcordant J Γ →
        SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m Θ) →
        c₀ ≤ |Γ.det| →
        (∀ i j, |J i j| ≤ M_J) →
        (∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ k i j| ≤ M_φ) →
        (∀ i j, |Γ i j| ≤ M_Γ) →
        (∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ k i j| ≤ M_Θ) →
        0 < Real.sqrt |J.trace| → Real.sqrt |J.trace| ≤ ε₀ →
        J.det ∈ Icc δ_min δ_max →
        let G₂ := reducedQuadCoeff J Γ n m φ Θ
        let G₃ := reducedCubicCoeff J Γ n m φ Θ
        let p3 := p3EffIntegral G₂ G₃ J.det
        |p3| ∈ Icc m_p M_p →
        Real.sign J.trace = Real.sign p3 →
        kbmSteadyRadius J.det p3 ∈ Icc (l + η) (u - η) →
        let ε := Real.sqrt |J.trace|
        let δ := J.det
        let r₀ := kbmSteadyRadius δ p3
        let l₁ := max l ((2 / 3) * r₀)
        ∃ Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ),
          Hinv 0 = 0 ∧
          AnalyticOnNhd ℝ Hinv (Metric.ball 0 r_inv) ∧
          (∀ Y ∈ Metric.ball 0 r_inv, polyCoordMap Γ m Θ (Hinv Y) = Y) ∧
          (∀ X ∈ Metric.ball 0 r_x,
            polyCoordMap Γ m Θ X ∈ Metric.ball 0 r_inv ∧ Hinv (polyCoordMap Γ m Θ X) = X) ∧
          let E := rescaledRemainder J Γ n m φ Θ Hinv
          let Δ := oscillatorPert G₂ G₃ E J.trace δ
          let P := ODE.poincareReturnMap (polarClampedField Δ (l / 2) (2 * u)) 0 (2 * π)
          ∃ rStar ∈ Ioo l u, ∃ T > 0, ∃ ς ς' : ℝ → ℝ,
            let z := fun t ↦ ε * ς (Real.sqrt δ * t)
            let z' := fun t ↦ ε * Real.sqrt δ * ς' (Real.sqrt δ * t)
            let X := fun t ↦ Hinv ![z t, z' t]
            P rStar = rStar ∧
            |rStar - r₀| ≤ C_r * ε ∧
            (∀ r ∈ Icc l u, P r = r → r = rStar) ∧
            (0 < J.trace →
              (∀ r ∈ Icc l₁ u, P r ∈ Icc l₁ u) ∧
              (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
                |P r₂ - P r₁| ≤ (1 - c_stab * ε ^ 2) * |r₂ - r₁|) ∧
              (∀ r ∈ Icc l₁ u, Tendsto (fun k ↦ P^[k] r) atTop (nhds rStar))) ∧
            (J.trace < 0 →
              (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
                (1 + c_stab * ε ^ 2) * |r₂ - r₁| ≤ |P r₂ - P r₁|) ∧
              (∀ r ∈ Icc l₁ u, r ≠ rStar → ∃ k : ℕ, P^[k] r ∉ Icc l₁ u)) ∧
            (∀ s, HasDerivAt ς (ς' s) s) ∧
            (∀ s, HasDerivAt ς' (-ς s + Δ (ς s) (ς' s)) s) ∧
            Function.Periodic ς T ∧ Function.Periodic ς' T ∧
            (∃ s₁ s₂, ς s₁ ≠ ς s₂) ∧
            (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (l / 2) (2 * u)) ∧
            |T - 2 * π| ≤ C_T * ε ^ 2 ∧
            (∀ ω, |ω - 1| ≤ M_ω * ε ^ 2 → ∀ s ∈ Icc 0 T_max,
              |ς s - r₀ * sin (ω * s)| ≤ C_approx * ε ∧
              |ς' s - r₀ * ω * cos (ω * s)| ≤ C_approx * ε) ∧
            (G₂ = 0 →
              |T - 2 * π * (1 + (J.trace / (2 * Real.sqrt δ)) *
                (q3Integral G₃ δ / p3Integral G₃ δ))| ≤ C_T3 * ε ^ 3 ∧
              |2 * π / T - kbmPhaseFreq J.trace δ (p3Integral G₃ δ) (q3Integral G₃ δ)| ≤
                C_ω3 * ε ^ 3) ∧
            (∀ t, ![z t, z' t] ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv) ∧
            (∀ t, HasDerivAt z (z' t) t) ∧
            (∀ t, HasDerivAt z' (J.trace * z' t - δ * z t +
              reducedNonlinearity J Γ n m φ Θ Hinv ![z t, z' t]) t) ∧
            Function.Periodic z (T / Real.sqrt δ) ∧
            (∀ t, HasDerivAt X (polyVectorField J n φ (X t)) t) ∧
            (∀ t, polyCoordMap Γ m Θ (X t) = ![z t, z' t]) ∧
            Function.Periodic X (T / Real.sqrt δ) ∧
            (∃ t₁ t₂, X t₁ ≠ X t₂) ∧
            (∀ ω, |ω - 1| ≤ M_ω * ε ^ 2 → ∀ t ∈ Icc 0 (T_max / Real.sqrt δ),
              |z t - ε * r₀ * sin (Real.sqrt δ * ω * t)| ≤ C_approx * |J.trace| ∧
              ‖X t - Γ⁻¹.mulVec ![ε * r₀ * sin (Real.sqrt δ * ω * t),
                ε * Real.sqrt δ * r₀ * ω * cos (Real.sqrt δ * ω * t)]‖ ≤ C_X * |J.trace|) ∧
            (∀ {T₁ : ℝ} {X₁ : ℝ → Fin 2 → ℝ}, 0 < T₁ → Function.Periodic X₁ T₁ →
              (∀ t, HasDerivAt X₁ (polyVectorField J n φ (X₁ t)) t) →
              (∀ t, X₁ t ∈ Metric.ball (0 : Fin 2 → ℝ) r_x) →
              (∀ t, Real.sqrt ((polyCoordMap Γ m Θ (X₁ t) 0 / ε) ^ 2 +
                (polyCoordMap Γ m Θ (X₁ t) 1 / (ε * Real.sqrt δ)) ^ 2) ∈ Icc l u) →
              ∃ s₀ : ℝ, ∀ t, X₁ t = X (t + s₀)) := by
  have hu0 : 0 < u := hl.trans hlu
  have hδmax : 0 < δ_max := hδ_min.trans_le hδ_le
  obtain ⟨r_inv, hr_inv, C_inv, hCinv, C_G4, hCG4, C_G3, hCG3, M_G2, hMG2, M_G3, hMG3, hexp⟩ :=
    uniform_reducedNonlinearity_expansion (n := n) (m := m) hc₀ hMJ hMφ hMΓ hMΘ
  obtain ⟨r_x, hrx, hleft⟩ := uniform_localInverse_left_inv (m := m) hc₀ hMΓ hMΘ hr_inv hCinv.le
  set M_δ := max 1 (Real.sqrt δ_max)
  have hMδ_ge : 1 ≤ M_δ := le_max_left 1 _
  have hMδ_pos : 0 < M_δ := lt_of_lt_of_le zero_lt_one hMδ_ge
  set C_E := C_G4 * ((2 * u) * M_δ) ^ 4 / δ_min
  set C_E' := C_G3 * (2 * u) ^ 3 * M_δ ^ 4 / δ_min
  have hCE : 0 ≤ C_E := by positivity
  have hCE' : 0 ≤ C_E' := by positivity
  obtain ⟨ε₀_osc, hε₀_osc, C_r, hCr, C_T, hCT, C_T3, hCT3, C_ω3, hCω3, C_approx, hCap, c_stab,
      hcs, hosc⟩ :=
    oscillator_limit_cycle_exists hl hlu hη hδ_min hδ_le hMG2.le hMG3.le hCE hCE'
      hmp hmp_le hT_max hMω
  set K_inv := 2 * (M_Γ / c₀)
  set C_nl := ∑ k ∈ Finset.Icc 2 m, ((k + 1 : ℕ) : ℝ) * M_Θ * (max 1 C_inv) ^ k
  have hKinv_nn : 0 ≤ K_inv := by positivity
  have hCnl_nn : 0 ≤ C_nl := Finset.sum_nonneg fun _ _ ↦ by positivity
  set C_X := K_inv * M_δ * C_approx + K_inv * C_nl * (2 * u * M_δ) ^ 2 + 1
  have hCX : 0 < C_X := by positivity
  set ε₀ := min ε₀_osc (min (r_inv / (4 * u * M_δ)) (1 / (2 * u * M_δ)))
  have hε₀ : 0 < ε₀ := lt_min hε₀_osc (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀, r_inv, hr_inv, r_x, hrx, C_r, hCr, C_T, hCT, C_T3, hCT3, C_ω3, hCω3,
    C_approx, hCap, C_X, hCX, c_stab, hcs, ?_⟩
  intro J Γ φ Θ hconc hcond hdet hJM hφM hΓM hΘM hε_pos hε_le hδ G₂ G₃ p3 hp3 hsign hr₀
  set ε := Real.sqrt |J.trace|
  set δ := J.det
  set r₀ := kbmSteadyRadius δ p3
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsδ_le : Real.sqrt δ ≤ M_δ := (Real.sqrt_le_sqrt hδ.2).trans (le_max_right 1 _)
  have hτ_ne : J.trace ≠ 0 := by
    intro h0; dsimp only [ε] at hε_pos; rw [h0, abs_zero, Real.sqrt_zero] at hε_pos
    exact lt_irrefl _ hε_pos
  have hΓ_ne : Γ.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; linarith
  have hε_sq : ε ^ 2 = |J.trace| := Real.sq_sqrt (abs_nonneg _)
  have hε_osc : ε ≤ ε₀_osc := hε_le.trans (min_le_left _ _)
  have hε_r : ε * (2 * u) * M_δ < r_inv := by
    have h1 : ε ≤ r_inv / (4 * u * M_δ) := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε * (4 * u * M_δ) ≤ r_inv := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [mul_pos (mul_pos hu0 hMδ_pos) hε_pos]
  have hε_one : ε * (2 * u) * M_δ ≤ 1 := by
    have h1 : ε ≤ 1 / (2 * u * M_δ) := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity)).mp h1
    linarith [show ε * (2 * u) * M_δ = ε * (2 * u * M_δ) by ring]
  obtain ⟨hG₂, hG₃, Hinv, hHinv0, hHinv_ana, hHinv_inv, _, hHinv_norm, hR_ana, hR_val, hR_dval⟩ :=
    hexp J Γ φ Θ hdet hJM hφM hΓM hΘM
  have hleft_H := hleft Γ Θ Hinv hdet hΓM hΘM hHinv_inv hHinv_norm
  obtain ⟨hE_bd, ⟨dE, hE_d, hE_dbd⟩, hE_cont, _⟩ :=
    rescaledRemainder_polar_bounds hl hlu hδ_min hδ hτ_ne hCG4.le hCG3.le
      hR_ana.differentiableOn hR_val hR_dval hε_r
  obtain ⟨rStar, hrStar, T, hT_pos, ς, ς', hP_fix, hrStar_cl, hP_uniq, hsuper, hsub,
      _, _, hς_d, hς'_d, hς_per, hς'_per, hς_nc, hς_rad, hT_gen, hsin, hG2_freq, hiso⟩ :=
    hosc hε_pos hε_osc hδ hG₂ hG₃ hp3 hsign hr₀ hE_cont hE_bd
      (fun φ s hs ↦ ⟨dE φ s, hE_d φ s hs, hE_dbd φ s hs⟩)
  set z : ℝ → ℝ := fun t ↦ ε * ς (Real.sqrt δ * t)
  set z' : ℝ → ℝ := fun t ↦ ε * Real.sqrt δ * ς' (Real.sqrt δ * t)
  set X : ℝ → Fin 2 → ℝ := fun t ↦ Hinv ![z t, z' t]
  have hz_ode := (rescaled_ode_iff (J := J) (Γ := Γ) (n := n) (m := m) (φ := φ) (Θ := Θ)
    (Hinv := Hinv) hτ_ne hδ0 ς ς').mp (fun s ↦ ⟨hς_d s, hς'_d s⟩)
  have hz_norm : ∀ t, ‖![z t, z' t]‖ ≤ ε * (2 * u) * M_δ := fun t ↦
    norm_scaled_pair_le hε_pos.le hsδ_pos.le hsδ_le hMδ_ge (hς_rad (Real.sqrt δ * t)).2
  have hz_ball : ∀ t, ![z t, z' t] ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv := fun t ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact (hz_norm t).trans_lt hε_r
  obtain ⟨hX_ode, hHX, hX_per_of, hX_nc_of⟩ :=
    planar_sol_of_secondOrder_ode hconc hΓ_ne hcond Metric.isOpen_ball hHinv_ana.differentiableOn
      hHinv_inv (fun t ↦ (hz_ode t).1) hz_ball (fun t ↦ (hz_ode t).2)
  have hz_per : Function.Periodic z (T / Real.sqrt δ) := fun t ↦ by
    change ε * ς (Real.sqrt δ * (t + T / Real.sqrt δ)) = ε * ς (Real.sqrt δ * t)
    rw [mul_add, mul_div_cancel₀ _ hsδ_pos.ne', hς_per]
  have hz'_per : Function.Periodic z' (T / Real.sqrt δ) := fun t ↦ by
    change ε * Real.sqrt δ * ς' (Real.sqrt δ * (t + T / Real.sqrt δ)) =
      ε * Real.sqrt δ * ς' (Real.sqrt δ * t)
    rw [mul_add, mul_div_cancel₀ _ hsδ_pos.ne', hς'_per]
  have hz_nc : ∃ t₁ t₂, z t₁ ≠ z t₂ := by
    obtain ⟨s₁, s₂, hne⟩ := hς_nc
    refine ⟨s₁ / Real.sqrt δ, s₂ / Real.sqrt δ, fun heq ↦ hne ?_⟩
    dsimp only [z] at heq
    rw [mul_div_cancel₀ _ hsδ_pos.ne', mul_div_cancel₀ _ hsδ_pos.ne'] at heq
    exact mul_left_cancel₀ hε_pos.ne' heq
  refine ⟨Hinv, hHinv0, hHinv_ana, hHinv_inv, hleft_H,
    rStar, hrStar, T, hT_pos, ς, ς', hP_fix, hrStar_cl, hP_uniq, hsuper, hsub,
    hς_d, hς'_d, hς_per, hς'_per, hς_nc, hς_rad, hT_gen, hsin, hG2_freq,
    hz_ball, fun t ↦ (hz_ode t).1, fun t ↦ (hz_ode t).2, hz_per,
    hX_ode, hHX, hX_per_of _ hz_per hz'_per, hX_nc_of hz_nc, ?_, ?_⟩
  · intro ω hω t ht
    have hs_mem : Real.sqrt δ * t ∈ Icc 0 T_max :=
      ⟨mul_nonneg hsδ_pos.le ht.1, by
        have := mul_le_mul_of_nonneg_left ht.2 hsδ_pos.le
        rwa [mul_div_cancel₀ _ hsδ_pos.ne'] at this⟩
    obtain ⟨hsin_z, hsin_z'⟩ := hsin ω hω (Real.sqrt δ * t) hs_mem
    have hz_ap : |z t - ε * r₀ * sin (Real.sqrt δ * ω * t)| ≤ C_approx * |J.trace| := by
      rw [show z t - ε * r₀ * sin (Real.sqrt δ * ω * t) =
        ε * (ς (Real.sqrt δ * t) - r₀ * sin (ω * (Real.sqrt δ * t))) by
          dsimp only [z]; ring_nf,
        abs_mul, abs_of_pos hε_pos, ← hε_sq]
      calc ε * |ς (Real.sqrt δ * t) - r₀ * sin (ω * (Real.sqrt δ * t))|
          ≤ ε * (C_approx * ε) := mul_le_mul_of_nonneg_left hsin_z hε_pos.le
        _ = C_approx * ε ^ 2 := by ring
    have hz'_ap : |z' t - ε * Real.sqrt δ * r₀ * ω * cos (Real.sqrt δ * ω * t)| ≤
        M_δ * C_approx * |J.trace| := by
      rw [show z' t - ε * Real.sqrt δ * r₀ * ω * cos (Real.sqrt δ * ω * t) =
        ε * Real.sqrt δ * (ς' (Real.sqrt δ * t) - r₀ * ω * cos (ω * (Real.sqrt δ * t))) by
          dsimp only [z']; ring_nf,
        abs_mul, abs_of_pos (mul_pos hε_pos hsδ_pos), ← hε_sq]
      calc ε * Real.sqrt δ * |ς' (Real.sqrt δ * t) - r₀ * ω * cos (ω * (Real.sqrt δ * t))|
          ≤ ε * M_δ * (C_approx * ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsδ_le hε_pos.le) hsin_z'
              (abs_nonneg _) (by positivity)
        _ = M_δ * C_approx * ε ^ 2 := by ring
    refine ⟨hz_ap, ?_⟩
    set Y := ![z t, z' t]
    set Ybar := ![ε * r₀ * sin (Real.sqrt δ * ω * t),
      ε * Real.sqrt δ * r₀ * ω * cos (Real.sqrt δ * ω * t)]
    have hquad : ‖Hinv Y - Γ⁻¹.mulVec Y‖ ≤ K_inv * C_nl * (2 * u * M_δ) ^ 2 * |J.trace| := by
      have h1 := norm_localInverse_sub_linear_le hc₀ hMΓ hMΘ hCinv.le hdet hΓM hΘM
        (hHinv_inv Y (hz_ball t)) (hHinv_norm Y (hz_ball t)) ((hz_norm t).trans hε_one)
      have h2 : ‖Y‖ ^ 2 ≤ (ε * (2 * u) * M_δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg Y) (hz_norm t) 2
      calc ‖Hinv Y - Γ⁻¹.mulVec Y‖
          ≤ K_inv * C_nl * ‖Y‖ ^ 2 := h1
        _ ≤ K_inv * C_nl * (ε * (2 * u) * M_δ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K_inv * C_nl * (2 * u * M_δ) ^ 2 * |J.trace| := by rw [← hε_sq]; ring
    have hdiffY : ‖Y - Ybar‖ ≤ M_δ * C_approx * |J.trace| := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i
      · change |z t - ε * r₀ * sin (Real.sqrt δ * ω * t)| ≤ M_δ * C_approx * |J.trace|
        calc |z t - ε * r₀ * sin (Real.sqrt δ * ω * t)|
            ≤ 1 * (C_approx * |J.trace|) := by linarith
          _ ≤ M_δ * (C_approx * |J.trace|) := mul_le_mul_of_nonneg_right hMδ_ge (by positivity)
          _ = M_δ * C_approx * |J.trace| := by ring
      · exact hz'_ap
    have hlin : ‖Γ⁻¹.mulVec Y - Γ⁻¹.mulVec Ybar‖ ≤ K_inv * M_δ * C_approx * |J.trace| := by
      rw [← mulVec_sub]
      have h := norm_mulVec_le_of_abs_le (by positivity)
        (abs_inv_fin_two_le hc₀ hdet hΓM) (Y - Ybar)
      calc ‖Γ⁻¹.mulVec (Y - Ybar)‖
          ≤ K_inv * ‖Y - Ybar‖ := by simpa [K_inv, mul_assoc] using h
        _ ≤ K_inv * (M_δ * C_approx * |J.trace|) := mul_le_mul_of_nonneg_left hdiffY hKinv_nn
        _ = K_inv * M_δ * C_approx * |J.trace| := by ring
    have hcoeff_le : K_inv * C_nl * (2 * u * M_δ) ^ 2 + K_inv * M_δ * C_approx ≤ C_X := by
      dsimp only [C_X]; linarith only []
    calc ‖X t - Γ⁻¹.mulVec Ybar‖
        = ‖(Hinv Y - Γ⁻¹.mulVec Y) + (Γ⁻¹.mulVec Y - Γ⁻¹.mulVec Ybar)‖ := by
          dsimp only [X, Y]; abel_nf
      _ ≤ ‖Hinv Y - Γ⁻¹.mulVec Y‖ + ‖Γ⁻¹.mulVec Y - Γ⁻¹.mulVec Ybar‖ := norm_add_le _ _
      _ ≤ K_inv * C_nl * (2 * u * M_δ) ^ 2 * |J.trace| + K_inv * M_δ * C_approx * |J.trace| :=
          add_le_add hquad hlin
      _ = (K_inv * C_nl * (2 * u * M_δ) ^ 2 + K_inv * M_δ * C_approx) * |J.trace| := by ring
      _ ≤ C_X * |J.trace| := mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg J.trace)
  · intro T₁ X₁ hT₁ hX₁_per hX₁_ode hX₁_ball hX₁_rad
    have hinv₁ : ∀ t, Hinv (polyCoordMap Γ m Θ (X₁ t)) = X₁ t := fun t ↦ (hleft_H _ (hX₁_ball t)).2
    obtain ⟨hz₁_d, hz₁'_d⟩ := secondOrder_ode_of_planar_sol hconc hΓ_ne hcond hX₁_ode hinv₁
    set ς₁ : ℝ → ℝ := fun s ↦ polyCoordMap Γ m Θ (X₁ (s / Real.sqrt δ)) 0 / ε
    set ς₁' : ℝ → ℝ := fun s ↦ polyCoordMap Γ m Θ (X₁ (s / Real.sqrt δ)) 1 / (ε * Real.sqrt δ)
    have hς₁_ode : ∀ s, HasDerivAt ς₁ (ς₁' s) s ∧
        HasDerivAt ς₁' (-ς₁ s + oscillatorPert G₂ G₃ (rescaledRemainder J Γ n m φ Θ Hinv)
          J.trace δ (ς₁ s) (ς₁' s)) s := by
      refine (rescaled_ode_iff (J := J) (Γ := Γ) (n := n) (m := m) (φ := φ) (Θ := Θ)
        (Hinv := Hinv) hτ_ne hδ0 ς₁ ς₁').mpr ?_
      have heq1_pt : ∀ t, Real.sqrt |J.trace| * ς₁ (Real.sqrt J.det * t) =
          polyCoordMap Γ m Θ (X₁ t) 0 := fun t ↦ by
        dsimp only [ς₁, ε, δ]; rw [mul_div_cancel_left₀ _ hsδ_pos.ne']
        exact mul_div_cancel₀ _ hε_pos.ne'
      have heq2_pt : ∀ t, Real.sqrt |J.trace| * Real.sqrt J.det * ς₁' (Real.sqrt J.det * t) =
          polyCoordMap Γ m Θ (X₁ t) 1 := fun t ↦ by
        dsimp only [ς₁', ε, δ]; rw [mul_div_cancel_left₀ _ hsδ_pos.ne']
        exact mul_div_cancel₀ _ (mul_pos hε_pos hsδ_pos).ne'
      have heq1 : (fun t ↦ Real.sqrt |J.trace| * ς₁ (Real.sqrt J.det * t)) =
          fun t ↦ polyCoordMap Γ m Θ (X₁ t) 0 := funext heq1_pt
      have heq2 : (fun t ↦ Real.sqrt |J.trace| * Real.sqrt J.det * ς₁' (Real.sqrt J.det * t)) =
          fun t ↦ polyCoordMap Γ m Θ (X₁ t) 1 := funext heq2_pt
      intro t
      simpa only [heq1, heq2, heq1_pt, heq2_pt] using And.intro (hz₁_d t) (hz₁'_d t)
    have hς₁_per : Function.Periodic ς₁ (Real.sqrt δ * T₁) := fun s ↦ by
      dsimp only [ς₁]
      rw [show (s + Real.sqrt δ * T₁) / Real.sqrt δ = s / Real.sqrt δ + T₁ by
        field_simp [hsδ_pos.ne'], hX₁_per]
    obtain ⟨s₀, hs₀⟩ := hiso (mul_pos hsδ_pos hT₁) hς₁_per (fun s ↦ (hς₁_ode s).1)
      (fun s ↦ (hς₁_ode s).2) (fun s ↦ hX₁_rad (s / Real.sqrt δ))
    refine ⟨s₀ / Real.sqrt δ, fun t ↦ ?_⟩
    rw [← hinv₁ t]
    have hH_eq : polyCoordMap Γ m Θ (X₁ t) =
        ![z (t + s₀ / Real.sqrt δ), z' (t + s₀ / Real.sqrt δ)] := by
      have hs := hs₀ (Real.sqrt δ * t)
      have ht_arg : Real.sqrt δ * t + s₀ = Real.sqrt δ * (t + s₀ / Real.sqrt δ) := by
        field_simp [hsδ_pos.ne']
      ext i; fin_cases i
      · have h0 := hs.1
        dsimp only [ς₁] at h0
        rw [mul_div_cancel_left₀ _ hsδ_pos.ne', ht_arg] at h0
        have := congrArg (fun v ↦ ε * v) h0
        rw [mul_div_cancel₀ _ hε_pos.ne'] at this
        simpa [z] using this
      · have h1 := hs.2
        dsimp only [ς₁'] at h1
        rw [mul_div_cancel_left₀ _ hsδ_pos.ne', ht_arg] at h1
        have := congrArg (fun v ↦ ε * Real.sqrt δ * v) h1
        rw [mul_div_cancel₀ _ (mul_pos hε_pos hsδ_pos).ne'] at this
        simpa [z'] using this
    rw [hH_eq]

/-! ### 2. Proposition `\ref{3rdLC}`, Final Proposition, and Introduction Theorem -/

private lemma abs_kbmPhaseFreq_sub_one_le {τ δ p3 q3 δ_min m_p M_q : ℝ}
    (hδ_min : 0 < δ_min) (hδ : δ_min ≤ δ) (hmp : 0 < m_p) (hp3 : m_p ≤ |p3|) (hq3 : |q3| ≤ M_q) :
    |kbmPhaseFreq τ δ p3 q3 - 1| ≤ (M_q / (2 * Real.sqrt δ_min * m_p)) * Real.sqrt |τ| ^ 2 := by
  have hsδ_min : 0 < Real.sqrt δ_min := Real.sqrt_pos.mpr hδ_min
  have hsδ : Real.sqrt δ_min ≤ Real.sqrt δ := Real.sqrt_le_sqrt hδ
  have hδ0 : 0 < δ := hδ_min.trans_le hδ
  have hsδ0 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hp30 : 0 < |p3| := hmp.trans_le hp3
  rw [kbmPhaseFreq_apply, sub_sub_cancel_left, abs_neg, abs_mul, abs_div, abs_div,
    abs_of_pos (mul_pos two_pos hsδ0), Real.sq_sqrt (abs_nonneg τ)]
  have h1 : |τ| / (2 * Real.sqrt δ) ≤ |τ| / (2 * Real.sqrt δ_min) :=
    div_le_div_of_nonneg_left (abs_nonneg τ) (by positivity)
      (mul_le_mul_of_nonneg_left hsδ two_pos.le)
  have h2 : |q3| / |p3| ≤ M_q / m_p :=
    (div_le_div_of_nonneg_right hq3 hp30.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg q3).trans hq3) hmp hp3)
  calc (|τ| / (2 * Real.sqrt δ)) * (|q3| / |p3|)
      ≤ (|τ| / (2 * Real.sqrt δ_min)) * (M_q / m_p) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (M_q / (2 * Real.sqrt δ_min * m_p)) * |τ| := by ring

/-- Proposition `\ref{3rdLC}` (`Template.tex:633-655`, sharp repaired version): for any uniformly
bounded family of planar polynomial systems `(J α, φ α)` and concordant polynomial coordinate
changes `(Γ α, Θ α)` along a filter `F` with $\tau_\alpha = \mathrm{tr}(J_\alpha) \to 0$,
$\delta_\alpha = \det(J_\alpha) \to \delta_0 > 0$, effective Bautin coefficient
$p_{3,\mathrm{eff}}(\alpha) \to p_{3,0} \neq 0$, $q_3(\alpha) \to q_{3,0}$, and
$\sqrt{|\tau_\alpha|} / r_*(\alpha) \to 0$, eventually for every $\alpha$ with
$\tau_\alpha \neq 0$ and $\mathrm{sign}(\tau_\alpha) = \mathrm{sign}(p_{3,0})$:
1. the rescaled second-order equation `\eqref{varsigma2}` admits a nontrivial periodic $C^2$
   solution `(ς, ς')` of period $T = 2\pi + O(|\tau_\alpha|)$ (and sharp frequency
   $2\pi / T = \omega_\alpha + O(|\tau_\alpha|^{3/2})$ when $\mathcal{G}_2 = 0$),
2. `ς(s)` and `ς'(s)` are approximated to order $\sqrt{|\tau_\alpha|}$ on `[0, T_max]` by
   $r_\alpha \sin(\omega_\alpha s)$ and $r_\alpha \omega_\alpha \cos(\omega_\alpha s)$ with
   $r_\alpha = \sqrt{\sqrt{\delta_\alpha}/(2|p_{3,\mathrm{eff}}(\alpha)|)}$ and
   $\omega_\alpha = 1 - (\tau_\alpha / (2\sqrt{\delta_\alpha}))(q_3 / p_{3,\mathrm{eff}})$,
3. the orbit lies inside $B(0, r_*(\alpha)) \cap B(0, r_{\mathrm{inv}})$ and lifts via
   $\mathcal{H}^{-1}$ to an isolated limit cycle `X(t)` of `\eqref{ODE1}` approximated to order
   $|\tau_\alpha|$ by $\Gamma_\alpha^{-1}(\sqrt{|\tau_\alpha|} r_\alpha
   \sin(\sqrt{\delta_\alpha}\omega_\alpha t),\, \sqrt{|\tau_\alpha| \delta_\alpha} r_\alpha
   \omega_\alpha \cos(\sqrt{\delta_\alpha}\omega_\alpha t))$,
4. the Poincaré return map is strictly contracting for $\tau_\alpha > 0$ (supercritical) and
   strictly expanding for $\tau_\alpha < 0$ (subcritical). -/
theorem proposition_3rdLC {ι : Type*} {F : Filter ι} {n m : ℕ}
    {J Γ : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {φ Θ : ι → (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {r_star : ι → ℝ} {δ₀ p₃₀ q₃₀ c₀ M_J M_φ M_Γ M_Θ T_max : ℝ}
    (hδ₀ : 0 < δ₀) (hp₃₀ : p₃₀ ≠ 0) (hc₀ : 0 < c₀)
    (hMJ : 0 ≤ M_J) (hMφ : 0 ≤ M_φ) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) (hT_max : 0 ≤ T_max)
    (hτ_lim : Tendsto (fun α ↦ (J α).trace) F (𝓝 0))
    (hδ_lim : Tendsto (fun α ↦ (J α).det) F (𝓝 δ₀))
    (hp3_lim : Tendsto (fun α ↦ p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det) F (𝓝 p₃₀))
    (hq3_lim : Tendsto (fun α ↦ q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (J α).det) F (𝓝 q₃₀))
    (hr_star_pos : ∀ᶠ α in F, 0 < r_star α)
    (hr_star_lim : Tendsto (fun α ↦ Real.sqrt |(J α).trace| / r_star α) F (𝓝 0))
    (hconc : ∀ᶠ α in F, IsConcordant (J α) (Γ α))
    (hcond : ∀ᶠ α in F,
      SatisfiesSecondOrderCond (polyVectorField (J α) n (φ α)) (polyCoordMap (Γ α) m (Θ α)))
    (hdet : ∀ᶠ α in F, c₀ ≤ |(Γ α).det|)
    (hJM : ∀ᶠ α in F, ∀ i j, |J α i j| ≤ M_J)
    (hφM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ α k i j| ≤ M_φ)
    (hΓM : ∀ᶠ α in F, ∀ i j, |Γ α i j| ≤ M_Γ)
    (hΘM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ α k i j| ≤ M_Θ) :
    let r₀ := kbmSteadyRadius δ₀ p₃₀
    let l := r₀ / 2
    let u := 2 * r₀
    ∃ r_inv > 0, ∃ r_x > 0, ∃ C_r > 0, ∃ C_T > 0, ∃ C_T3 > 0, ∃ C_ω3 > 0,
      ∃ C_approx > 0, ∃ C_X > 0, ∃ c_stab > 0,
      ∀ᶠ α in F,
        (J α).trace ≠ 0 →
        Real.sign (J α).trace = Real.sign p₃₀ →
        let ε := Real.sqrt |(J α).trace|
        let δ := (J α).det
        let G₂ := reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α)
        let G₃ := reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)
        let p3 := p3EffIntegral G₂ G₃ δ
        let q3 := q3Integral G₃ δ
        let r_α := kbmSteadyRadius δ p3
        let ω_α := kbmPhaseFreq (J α).trace δ p3 q3
        let l₁ := max l ((2 / 3) * r_α)
        ∃ Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ),
          Hinv 0 = 0 ∧
          AnalyticOnNhd ℝ Hinv (Metric.ball 0 r_inv) ∧
          (∀ Y ∈ Metric.ball 0 r_inv, polyCoordMap (Γ α) m (Θ α) (Hinv Y) = Y) ∧
          (∀ X ∈ Metric.ball 0 r_x,
            polyCoordMap (Γ α) m (Θ α) X ∈ Metric.ball 0 r_inv ∧
              Hinv (polyCoordMap (Γ α) m (Θ α) X) = X) ∧
          let E := rescaledRemainder (J α) (Γ α) n m (φ α) (Θ α) Hinv
          let Δ := oscillatorPert G₂ G₃ E (J α).trace δ
          let P := ODE.poincareReturnMap (polarClampedField Δ (l / 2) (2 * u)) 0 (2 * π)
          ∃ rStar ∈ Ioo l u, ∃ T > 0, ∃ ς ς' : ℝ → ℝ,
            let z := fun t ↦ ε * ς (Real.sqrt δ * t)
            let z' := fun t ↦ ε * Real.sqrt δ * ς' (Real.sqrt δ * t)
            let X := fun t ↦ Hinv ![z t, z' t]
            P rStar = rStar ∧
            |rStar - r_α| ≤ C_r * ε ∧
            (∀ r ∈ Icc l u, P r = r → r = rStar) ∧
            (0 < (J α).trace →
              (∀ r ∈ Icc l₁ u, P r ∈ Icc l₁ u) ∧
              (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
                |P r₂ - P r₁| ≤ (1 - c_stab * ε ^ 2) * |r₂ - r₁|) ∧
              (∀ r ∈ Icc l₁ u, Tendsto (fun k ↦ P^[k] r) atTop (nhds rStar))) ∧
            ((J α).trace < 0 →
              (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
                (1 + c_stab * ε ^ 2) * |r₂ - r₁| ≤ |P r₂ - P r₁|) ∧
              (∀ r ∈ Icc l₁ u, r ≠ rStar → ∃ k : ℕ, P^[k] r ∉ Icc l₁ u)) ∧
            (∀ s, HasDerivAt ς (ς' s) s) ∧
            (∀ s, HasDerivAt ς' (-ς s + Δ (ς s) (ς' s)) s) ∧
            Function.Periodic ς T ∧ Function.Periodic ς' T ∧
            (∃ s₁ s₂, ς s₁ ≠ ς s₂) ∧
            (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (l / 2) (2 * u)) ∧
            |T - 2 * π| ≤ C_T * ε ^ 2 ∧
            (∀ s ∈ Icc 0 T_max,
              |ς s - r_α * sin (ω_α * s)| ≤ C_approx * ε ∧
              |ς' s - r_α * ω_α * cos (ω_α * s)| ≤ C_approx * ε) ∧
            (G₂ = 0 →
              |T - 2 * π * (1 + ((J α).trace / (2 * Real.sqrt δ)) *
                (q3 / p3Integral G₃ δ))| ≤ C_T3 * ε ^ 3 ∧
              |2 * π / T - kbmPhaseFreq (J α).trace δ (p3Integral G₃ δ) q3| ≤ C_ω3 * ε ^ 3) ∧
            (∀ t, ![z t, z' t] ∈ Metric.ball (0 : Fin 2 → ℝ) (r_star α)) ∧
            (∀ t, ![z t, z' t] ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv) ∧
            (∀ t, HasDerivAt z (z' t) t) ∧
            (∀ t, HasDerivAt z' ((J α).trace * z' t - δ * z t +
              reducedNonlinearity (J α) (Γ α) n m (φ α) (Θ α) Hinv ![z t, z' t]) t) ∧
            Function.Periodic z (T / Real.sqrt δ) ∧
            (∀ t, HasDerivAt X (polyVectorField (J α) n (φ α) (X t)) t) ∧
            (∀ t, polyCoordMap (Γ α) m (Θ α) (X t) = ![z t, z' t]) ∧
            Function.Periodic X (T / Real.sqrt δ) ∧
            (∃ t₁ t₂, X t₁ ≠ X t₂) ∧
            (∀ t ∈ Icc 0 (T_max / Real.sqrt δ),
              |z t - ε * r_α * sin (Real.sqrt δ * ω_α * t)| ≤ C_approx * |(J α).trace| ∧
              ‖X t - (Γ α)⁻¹.mulVec ![ε * r_α * sin (Real.sqrt δ * ω_α * t),
                ε * Real.sqrt δ * r_α * ω_α * cos (Real.sqrt δ * ω_α * t)]‖ ≤
                C_X * |(J α).trace|) ∧
            (∀ {T₁ : ℝ} {X₁ : ℝ → Fin 2 → ℝ}, 0 < T₁ → Function.Periodic X₁ T₁ →
              (∀ t, HasDerivAt X₁ (polyVectorField (J α) n (φ α) (X₁ t)) t) →
              (∀ t, X₁ t ∈ Metric.ball (0 : Fin 2 → ℝ) r_x) →
              (∀ t, Real.sqrt ((polyCoordMap (Γ α) m (Θ α) (X₁ t) 0 / ε) ^ 2 +
                (polyCoordMap (Γ α) m (Θ α) (X₁ t) 1 / (ε * Real.sqrt δ)) ^ 2) ∈ Icc l u) →
              ∃ s₀ : ℝ, ∀ t, X₁ t = X (t + s₀)) := by
  intro r₀ l u
  have hp₃₀_abs : 0 < |p₃₀| := abs_pos.mpr hp₃₀
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; rw [kbmSteadyRadius_apply]; exact Real.sqrt_pos.mpr (by positivity)
  have hl : 0 < l := by dsimp only [l]; positivity
  have hlu : l < u := by dsimp only [l, u]; linarith
  set η := r₀ / 4
  have hη : 0 < η := by positivity
  set δ_min := δ₀ / 2
  set δ_max := 2 * δ₀
  set m_p := |p₃₀| / 2
  set M_p := 2 * |p₃₀|
  set M_q := |q₃₀| + 1
  set M_ω := M_q / (2 * Real.sqrt δ_min * m_p)
  have hδ_min : 0 < δ_min := by positivity
  have hδ_le : δ_min ≤ δ_max := by dsimp only [δ_min, δ_max]; linarith
  have hmp : 0 < m_p := by positivity
  have hmp_le : m_p ≤ M_p := by dsimp only [m_p, M_p]; linarith
  have hMω : 0 ≤ M_ω := by positivity
  obtain ⟨ε₀, hε₀, r_inv, hr_inv, r_x, hrx, C_r, hCr, C_T, hCT, C_T3, hCT3, C_ω3, hCω3,
      C_approx, hCap, C_X, hCX, c_stab, hcs, hunif⟩ :=
    proposition_3rdLC_uniform (n := n) (m := m) hl hlu hη hδ_min hδ_le hmp hmp_le
      hc₀ hMJ hMφ hMΓ hMΘ hT_max hMω
  set M_δ := max 1 (Real.sqrt δ_max)
  have hMδ_ge : 1 ≤ M_δ := le_max_left 1 _
  have hMδ_pos : 0 < M_δ := lt_of_lt_of_le zero_lt_one hMδ_ge
  have hu0 : 0 < u := hl.trans hlu
  have hε_lim : Tendsto (fun α ↦ Real.sqrt |(J α).trace|) F (𝓝 0) := by
    have h1 := (continuous_sqrt.comp continuous_abs).continuousAt.tendsto.comp hτ_lim
    simpa only [Function.comp_def, abs_zero, Real.sqrt_zero] using h1
  have hε_ev : ∀ᶠ α in F, Real.sqrt |(J α).trace| ≤ ε₀ :=
    hε_lim.eventually (Iic_mem_nhds hε₀)
  have hδ_ev : ∀ᶠ α in F, (J α).det ∈ Icc δ_min δ_max :=
    (hδ_lim.eventually (Ioo_mem_nhds (by dsimp only [δ_min]; linarith)
      (by dsimp only [δ_max]; linarith))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hp3_abs_ev : ∀ᶠ α in F,
      |p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det| ∈ Icc m_p M_p :=
    ((continuous_abs.continuousAt.tendsto.comp hp3_lim).eventually
      (Ioo_mem_nhds (by dsimp only [m_p]; linarith) (by dsimp only [M_p]; linarith))).mono
      fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hp3_sign_ev : ∀ᶠ α in F,
      Real.sign (p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det) = Real.sign p₃₀ := by
    rcases lt_or_gt_of_ne hp₃₀ with hneg | hpos
    · exact (hp3_lim.eventually (Iio_mem_nhds hneg)).mono fun α h ↦ by
        rw [Real.sign_of_neg h, Real.sign_of_neg hneg]
    · exact (hp3_lim.eventually (Ioi_mem_nhds hpos)).mono fun α h ↦ by
        rw [Real.sign_of_pos h, Real.sign_of_pos hpos]
  have hr_lim : Tendsto (fun α ↦ kbmSteadyRadius (J α).det
      (p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det)) F (𝓝 r₀) := by
    have hnum : Tendsto (fun α ↦ Real.sqrt (J α).det) F (𝓝 (Real.sqrt δ₀)) :=
      continuous_sqrt.continuousAt.tendsto.comp hδ_lim
    have hden : Tendsto (fun α ↦ 2 * |p3EffIntegral
        (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det|) F (𝓝 (2 * |p₃₀|)) :=
      (continuous_abs.continuousAt.tendsto.comp hp3_lim).const_mul 2
    have hdiv := hnum.div hden (by positivity)
    have hcomp := continuous_sqrt.continuousAt.tendsto.comp hdiv
    simpa only [Function.comp_def, Pi.div_apply, ← kbmSteadyRadius_apply] using hcomp
  have hr_ev : ∀ᶠ α in F, kbmSteadyRadius (J α).det
      (p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det) ∈ Icc (l + η) (u - η) :=
    (hr_lim.eventually (Ioo_mem_nhds (by dsimp only [l, η]; linarith)
      (by dsimp only [u, η]; linarith))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hq3_ev : ∀ᶠ α in F,
      |q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det| ≤ M_q :=
    ((continuous_abs.continuousAt.tendsto.comp hq3_lim).eventually
      (Iio_mem_nhds (by dsimp only [M_q]; linarith))).mono fun _ h ↦ h.le
  have hrstar_ev : ∀ᶠ α in F, Real.sqrt |(J α).trace| / r_star α < 1 / (2 * u * M_δ) :=
    hr_star_lim.eventually (Iio_mem_nhds (by positivity))
  refine ⟨r_inv, hr_inv, r_x, hrx, C_r, hCr, C_T, hCT, C_T3, hCT3, C_ω3, hCω3,
    C_approx, hCap, C_X, hCX, c_stab, hcs, ?_⟩
  filter_upwards [hconc, hcond, hdet, hJM, hφM, hΓM, hΘM, hε_ev, hδ_ev, hp3_abs_ev,
    hp3_sign_ev, hr_ev, hq3_ev, hr_star_pos, hrstar_ev] with
    α hconc_α hcond_α hdet_α hJM_α hφM_α hΓM_α hΘM_α hε_α hδ_α hp3_α hsign_p3 hr_α
    hq3_α hrstar_p hrstar_lt
  intro hτ_ne hsign_α
  have hε_pos : 0 < Real.sqrt |(J α).trace| := Real.sqrt_pos.mpr (abs_pos.mpr hτ_ne)
  obtain ⟨Hinv, hH0, hHana, hHinv, hHleft, rStar, hrStar, T, hT_pos, ς, ς',
      hP_fix, hrStar_cl, hP_uniq, hsuper, hsub, hς_d, hς'_d, hς_per, hς'_per, hς_nc,
      hς_rad, hT_gen, hsin, hG2_freq, hz_ball, hz_d, hz'_d, hz_per,
      hX_ode, hHX, hX_per, hX_nc, happrox, hiso⟩ :=
    hunif hconc_α hcond_α hdet_α hJM_α hφM_α hΓM_α hΘM_α hε_pos hε_α hδ_α hp3_α
      (hsign_α.trans hsign_p3.symm) hr_α
  have hω_bd : |kbmPhaseFreq (J α).trace (J α).det
      (p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det)
      (q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det) - 1| ≤
      M_ω * Real.sqrt |(J α).trace| ^ 2 :=
    abs_kbmPhaseFreq_sub_one_le hδ_min hδ_α.1 hmp hp3_α.1 hq3_α
  have hz_rstar : ∀ t, ![Real.sqrt |(J α).trace| * ς (Real.sqrt (J α).det * t),
      Real.sqrt |(J α).trace| * Real.sqrt (J α).det * ς' (Real.sqrt (J α).det * t)] ∈
      Metric.ball (0 : Fin 2 → ℝ) (r_star α) := fun t ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm := norm_scaled_pair_le hε_pos.le (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt hδ_α.2).trans (le_max_right 1 _)) hMδ_ge
      (hς_rad (Real.sqrt (J α).det * t)).2
    have hlt : Real.sqrt |(J α).trace| * (2 * u) * M_δ < r_star α := by
      have h1 := (div_lt_iff₀ hrstar_p).mp hrstar_lt
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 * u * M_δ)
      have h3 : 1 / (2 * u * M_δ) * r_star α * (2 * u * M_δ) = r_star α := by
        field_simp [hu0.ne', hMδ_pos.ne']
      linarith [h2, h3, show Real.sqrt |(J α).trace| * (2 * u) * M_δ =
        Real.sqrt |(J α).trace| * (2 * u * M_δ) by ring]
    exact hnorm.trans_lt hlt
  exact ⟨Hinv, hH0, hHana, hHinv, hHleft, rStar, hrStar, T, hT_pos, ς, ς',
    hP_fix, hrStar_cl, hP_uniq, hsuper, hsub, hς_d, hς'_d, hς_per, hς'_per, hς_nc,
    hς_rad, hT_gen, hsin _ hω_bd, hG2_freq, hz_rstar, hz_ball, hz_d, hz'_d, hz_per,
    hX_ode, hHX, hX_per, hX_nc, happrox _ hω_bd, hiso⟩

/-- Final Proposition (`Template.tex:689-693`, sharp repaired version): under the hypotheses of
Proposition `\ref{3rdLC}`, eventually a nontrivial limit cycle `X` for the original planar
polynomial system `\eqref{ODE1}` exists, is isolated in the $O(\sqrt{|\tau_\alpha|})$ annulus,
and admits the $O(|\tau_\alpha|)$ approximation
$\bar X(t) = \Gamma_\alpha^{-1}\bigl(\sqrt{|\tau_\alpha|} r_\alpha
\sin(\sqrt{\delta_\alpha}\omega_\alpha t),\,
\sqrt{|\tau_\alpha|\delta_\alpha} r_\alpha \omega_\alpha
\cos(\sqrt{\delta_\alpha}\omega_\alpha t)\bigr)$ on `[0, T_max]`. -/
theorem final_proposition {ι : Type*} {F : Filter ι} {n m : ℕ}
    {J Γ : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {φ Θ : ι → (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {r_star : ι → ℝ} {δ₀ p₃₀ q₃₀ c₀ M_J M_φ M_Γ M_Θ T_max : ℝ}
    (hδ₀ : 0 < δ₀) (hp₃₀ : p₃₀ ≠ 0) (hc₀ : 0 < c₀)
    (hMJ : 0 ≤ M_J) (hMφ : 0 ≤ M_φ) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) (hT_max : 0 ≤ T_max)
    (hτ_lim : Tendsto (fun α ↦ (J α).trace) F (𝓝 0))
    (hδ_lim : Tendsto (fun α ↦ (J α).det) F (𝓝 δ₀))
    (hp3_lim : Tendsto (fun α ↦ p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det) F (𝓝 p₃₀))
    (hq3_lim : Tendsto (fun α ↦ q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (J α).det) F (𝓝 q₃₀))
    (hr_star_pos : ∀ᶠ α in F, 0 < r_star α)
    (hr_star_lim : Tendsto (fun α ↦ Real.sqrt |(J α).trace| / r_star α) F (𝓝 0))
    (hconc : ∀ᶠ α in F, IsConcordant (J α) (Γ α))
    (hcond : ∀ᶠ α in F,
      SatisfiesSecondOrderCond (polyVectorField (J α) n (φ α)) (polyCoordMap (Γ α) m (Θ α)))
    (hdet : ∀ᶠ α in F, c₀ ≤ |(Γ α).det|)
    (hJM : ∀ᶠ α in F, ∀ i j, |J α i j| ≤ M_J)
    (hφM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ α k i j| ≤ M_φ)
    (hΓM : ∀ᶠ α in F, ∀ i j, |Γ α i j| ≤ M_Γ)
    (hΘM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ α k i j| ≤ M_Θ) :
    let r₀ := kbmSteadyRadius δ₀ p₃₀
    ∃ r_x > 0, ∃ C_X > 0,
      ∀ᶠ α in F,
        (J α).trace ≠ 0 →
        Real.sign (J α).trace = Real.sign p₃₀ →
        let ε := Real.sqrt |(J α).trace|
        let δ := (J α).det
        let p3 := p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
          (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) δ
        let q3 := q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) δ
        let r_α := kbmSteadyRadius δ p3
        let ω_α := kbmPhaseFreq (J α).trace δ p3 q3
        ∃ T_X > 0, ∃ X : ℝ → Fin 2 → ℝ,
          (∀ t, HasDerivAt X (polyVectorField (J α) n (φ α) (X t)) t) ∧
          Function.Periodic X T_X ∧
          (∃ t₁ t₂, X t₁ ≠ X t₂) ∧
          (∀ t ∈ Icc 0 T_max,
            ‖X t - (Γ α)⁻¹.mulVec ![ε * r_α * sin (Real.sqrt δ * ω_α * t),
              ε * Real.sqrt δ * r_α * ω_α * cos (Real.sqrt δ * ω_α * t)]‖ ≤
              C_X * |(J α).trace|) ∧
          (∀ {T₁ : ℝ} {X₁ : ℝ → Fin 2 → ℝ}, 0 < T₁ → Function.Periodic X₁ T₁ →
            (∀ t, HasDerivAt X₁ (polyVectorField (J α) n (φ α) (X₁ t)) t) →
            (∀ t, X₁ t ∈ Metric.ball (0 : Fin 2 → ℝ) r_x) →
            (∀ t, Real.sqrt ((polyCoordMap (Γ α) m (Θ α) (X₁ t) 0 / ε) ^ 2 +
              (polyCoordMap (Γ α) m (Θ α) (X₁ t) 1 / (ε * Real.sqrt δ)) ^ 2) ∈
              Icc (r₀ / 2) (2 * r₀)) →
            ∃ s₀ : ℝ, ∀ t, X₁ t = X (t + s₀)) := by
  intro r₀
  set T_scaled := T_max * Real.sqrt (2 * δ₀)
  have hT_scaled : 0 ≤ T_scaled := by positivity
  obtain ⟨_, _, r_x, hrx, _, _, _, _, _, _, _, _, _, _, C_X, hCX, _, _, h3rd⟩ :=
    proposition_3rdLC hδ₀ hp₃₀ hc₀ hMJ hMφ hMΓ hMΘ hT_scaled hτ_lim hδ_lim hp3_lim hq3_lim
      hr_star_pos hr_star_lim hconc hcond hdet hJM hφM hΓM hΘM
  have hδ_ev : ∀ᶠ α in F, (J α).det ∈ Icc (δ₀ / 2) (2 * δ₀) :=
    (hδ_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  refine ⟨r_x, hrx, C_X, hCX, ?_⟩
  filter_upwards [h3rd, hδ_ev] with α hα hδ_α hτ_ne hsign
  obtain ⟨Hinv, _, _, _, _, rStar, _, T, hT_pos, ς, ς',
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hX_ode, _, hX_per, hX_nc, happrox, hiso⟩ := hα hτ_ne hsign
  have hδ0 : 0 < (J α).det := by linarith [hδ_α.1]
  have hsδ_pos : 0 < Real.sqrt (J α).det := Real.sqrt_pos.mpr hδ0
  have hT_le : T_max ≤ T_scaled / Real.sqrt (J α).det := by
    rw [le_div_iff₀ hsδ_pos]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ_α.2) hT_max
  refine ⟨T / Real.sqrt (J α).det, div_pos hT_pos hsδ_pos,
    fun t ↦ Hinv ![Real.sqrt |(J α).trace| * ς (Real.sqrt (J α).det * t),
      Real.sqrt |(J α).trace| * Real.sqrt (J α).det * ς' (Real.sqrt (J α).det * t)],
    hX_ode, hX_per, hX_nc, fun t ht ↦ (happrox t ⟨ht.1, ht.2.trans hT_le⟩).2, hiso⟩

/-- Introduction Theorem (`Template.tex:200-222`, sharp repaired version): under the hypotheses
of Proposition `\ref{3rdLC}`, eventually for every $\alpha$ with $\tau_\alpha \neq 0$ and
$\mathrm{sign}(\tau_\alpha) = \mathrm{sign}(p_{3,0})$:
1. the reduced second-order equation `\eqref{varsigma10}` admits a nontrivial periodic solution
   `z(t)` approximated to order $|\tau_\alpha|$ on `[0, T_max]` by
   $\bar z(t) = \sqrt{|\tau_\alpha|} r_\alpha \sin(\sqrt{\delta_\alpha}\omega_\alpha t)$,
2. it corresponds via $\mathcal{H}^{-1}$ to an isolated limit cycle `X(t)` of `\eqref{ODE1}`,
3. the Poincaré return map is strictly contracting for $\tau_\alpha > 0$ (supercritical Hopf
   bifurcation) and strictly expanding for $\tau_\alpha < 0$ (subcritical Hopf bifurcation). -/
theorem intro_theorem {ι : Type*} {F : Filter ι} {n m : ℕ}
    {J Γ : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {φ Θ : ι → (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {r_star : ι → ℝ} {δ₀ p₃₀ q₃₀ c₀ M_J M_φ M_Γ M_Θ T_max : ℝ}
    (hδ₀ : 0 < δ₀) (hp₃₀ : p₃₀ ≠ 0) (hc₀ : 0 < c₀)
    (hMJ : 0 ≤ M_J) (hMφ : 0 ≤ M_φ) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) (hT_max : 0 ≤ T_max)
    (hτ_lim : Tendsto (fun α ↦ (J α).trace) F (𝓝 0))
    (hδ_lim : Tendsto (fun α ↦ (J α).det) F (𝓝 δ₀))
    (hp3_lim : Tendsto (fun α ↦ p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det) F (𝓝 p₃₀))
    (hq3_lim : Tendsto (fun α ↦ q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (J α).det) F (𝓝 q₃₀))
    (hr_star_pos : ∀ᶠ α in F, 0 < r_star α)
    (hr_star_lim : Tendsto (fun α ↦ Real.sqrt |(J α).trace| / r_star α) F (𝓝 0))
    (hconc : ∀ᶠ α in F, IsConcordant (J α) (Γ α))
    (hcond : ∀ᶠ α in F,
      SatisfiesSecondOrderCond (polyVectorField (J α) n (φ α)) (polyCoordMap (Γ α) m (Θ α)))
    (hdet : ∀ᶠ α in F, c₀ ≤ |(Γ α).det|)
    (hJM : ∀ᶠ α in F, ∀ i j, |J α i j| ≤ M_J)
    (hφM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ α k i j| ≤ M_φ)
    (hΓM : ∀ᶠ α in F, ∀ i j, |Γ α i j| ≤ M_Γ)
    (hΘM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ α k i j| ≤ M_Θ) :
    let r₀ := kbmSteadyRadius δ₀ p₃₀
    let l := r₀ / 2
    let u := 2 * r₀
    ∃ r_inv > 0, ∃ r_x > 0, ∃ C_z > 0, ∃ c_stab > 0,
      ∀ᶠ α in F,
        (J α).trace ≠ 0 →
        Real.sign (J α).trace = Real.sign p₃₀ →
        let ε := Real.sqrt |(J α).trace|
        let G₂ := reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α)
        let G₃ := reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)
        let r_α := kbmSteadyRadius (J α).det (p3EffIntegral G₂ G₃ (J α).det)
        let ω_α := kbmPhaseFreq (J α).trace (J α).det (p3EffIntegral G₂ G₃ (J α).det)
          (q3Integral G₃ (J α).det)
        let l₁ := max l ((2 / 3) * r_α)
        ∃ Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ),
          AnalyticOnNhd ℝ Hinv (Metric.ball 0 r_inv) ∧
          (∀ Y ∈ Metric.ball 0 r_inv, polyCoordMap (Γ α) m (Θ α) (Hinv Y) = Y) ∧
          let E := rescaledRemainder (J α) (Γ α) n m (φ α) (Θ α) Hinv
          let Δ := oscillatorPert G₂ G₃ E (J α).trace (J α).det
          let P := ODE.poincareReturnMap (polarClampedField Δ (l / 2) (2 * u)) 0 (2 * π)
          ∃ rStar ∈ Ioo l u, ∃ T_z > 0, ∃ z z' : ℝ → ℝ,
            let X := fun t ↦ Hinv ![z t, z' t]
            (∀ t, ![z t, z' t] ∈ Metric.ball (0 : Fin 2 → ℝ) (r_star α)) ∧
            (∀ t, HasDerivAt z (z' t) t) ∧
            (∀ t, HasDerivAt z' ((J α).trace * z' t - (J α).det * z t +
              reducedNonlinearity (J α) (Γ α) n m (φ α) (Θ α) Hinv ![z t, z' t]) t) ∧
            Function.Periodic z T_z ∧
            (∀ t ∈ Icc 0 T_max,
              |z t - ε * r_α * sin (Real.sqrt (J α).det * ω_α * t)| ≤ C_z * |(J α).trace|) ∧
            (∀ t, HasDerivAt X (polyVectorField (J α) n (φ α) (X t)) t) ∧
            Function.Periodic X T_z ∧
            (∃ t₁ t₂, X t₁ ≠ X t₂) ∧
            (∀ {T₁ : ℝ} {X₁ : ℝ → Fin 2 → ℝ}, 0 < T₁ → Function.Periodic X₁ T₁ →
              (∀ t, HasDerivAt X₁ (polyVectorField (J α) n (φ α) (X₁ t)) t) →
              (∀ t, X₁ t ∈ Metric.ball (0 : Fin 2 → ℝ) r_x) →
              (∀ t, Real.sqrt ((polyCoordMap (Γ α) m (Θ α) (X₁ t) 0 / ε) ^ 2 +
                (polyCoordMap (Γ α) m (Θ α) (X₁ t) 1 / (ε * Real.sqrt (J α).det)) ^ 2) ∈
                Icc l u) →
              ∃ s₀ : ℝ, ∀ t, X₁ t = X (t + s₀)) ∧
            P rStar = rStar ∧
            (0 < (J α).trace →
              (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
                |P r₂ - P r₁| ≤ (1 - c_stab * ε ^ 2) * |r₂ - r₁|) ∧
              (∀ r ∈ Icc l₁ u, Tendsto (fun k ↦ P^[k] r) atTop (nhds rStar))) ∧
            ((J α).trace < 0 →
              (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
                (1 + c_stab * ε ^ 2) * |r₂ - r₁| ≤ |P r₂ - P r₁|) ∧
              (∀ r ∈ Icc l₁ u, r ≠ rStar → ∃ k : ℕ, P^[k] r ∉ Icc l₁ u)) := by
  intro r₀ l u
  set T_scaled := T_max * Real.sqrt (2 * δ₀)
  have hT_scaled : 0 ≤ T_scaled := by positivity
  obtain ⟨r_inv, hr_inv, r_x, hrx, _, _, _, _, _, _, _, _, C_approx, hCap, _, _, c_stab, hcs,
      h3rd⟩ :=
    proposition_3rdLC hδ₀ hp₃₀ hc₀ hMJ hMφ hMΓ hMΘ hT_scaled hτ_lim hδ_lim hp3_lim hq3_lim
      hr_star_pos hr_star_lim hconc hcond hdet hJM hφM hΓM hΘM
  have hδ_ev : ∀ᶠ α in F, (J α).det ∈ Icc (δ₀ / 2) (2 * δ₀) :=
    (hδ_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  refine ⟨r_inv, hr_inv, r_x, hrx, C_approx, hCap, c_stab, hcs, ?_⟩
  filter_upwards [h3rd, hδ_ev] with α hα hδ_α hτ_ne hsign
  obtain ⟨Hinv, _, hHana, hHinv, _, rStar, hrStar, T, hT_pos, ς, ς',
      hP_fix, _, _, hsuper, hsub, _, _, _, _, _, _, _, _, _,
      hz_rstar, _, hz_d, hz'_d, hz_per, hX_ode, _, hX_per, hX_nc, happrox, hiso⟩ :=
    hα hτ_ne hsign
  have hδ0 : 0 < (J α).det := by linarith [hδ_α.1]
  have hsδ_pos : 0 < Real.sqrt (J α).det := Real.sqrt_pos.mpr hδ0
  have hT_le : T_max ≤ T_scaled / Real.sqrt (J α).det := by
    rw [le_div_iff₀ hsδ_pos]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ_α.2) hT_max
  exact ⟨Hinv, hHana, hHinv, rStar, hrStar, T / Real.sqrt (J α).det, div_pos hT_pos hsδ_pos,
    fun t ↦ Real.sqrt |(J α).trace| * ς (Real.sqrt (J α).det * t),
    fun t ↦ Real.sqrt |(J α).trace| * Real.sqrt (J α).det * ς' (Real.sqrt (J α).det * t),
    hz_rstar, hz_d, hz'_d, hz_per, fun t ht ↦ (happrox t ⟨ht.1, ht.2.trans hT_le⟩).1,
    hX_ode, hX_per, hX_nc, hiso, hP_fix,
    fun hτ ↦ ⟨(hsuper hτ).2.1, (hsuper hτ).2.2⟩, hsub⟩

/-- Quantitative Lipschitz bound on `kbmSteadyRadius δ p3` around `(δ₀, p₃₀)`, used to replace
the parameter-dependent amplitude `r_α` by the limit constant `r₀ = kbmSteadyRadius δ₀ p₃₀`
whenever `δ_α - δ₀ = O(√|τ_α|)` and `p3_eff(α) - p₃₀ = O(√|τ_α|)` (`Template.tex:665`). -/
theorem abs_kbmSteadyRadius_sub_le {δ δ₀ p3 p₃₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₃₀ : p₃₀ ≠ 0)
    (hδ_lo : δ₀ / 2 ≤ δ) (hp_lo : |p₃₀| / 2 ≤ |p3|) :
    |kbmSteadyRadius δ p3 - kbmSteadyRadius δ₀ p₃₀| ≤
      (1 / kbmSteadyRadius δ₀ p₃₀) *
        (|δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) +
          Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2)) := by
  have hp0 : 0 < |p₃₀| := abs_pos.mpr hp₃₀
  have hδ : 0 < δ := by linarith
  have hp : 0 < |p3| := by linarith
  set a := Real.sqrt δ / (2 * |p3|)
  set b := Real.sqrt δ₀ / (2 * |p₃₀|)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hr₀_eq : kbmSteadyRadius δ₀ p₃₀ = Real.sqrt b := kbmSteadyRadius_apply δ₀ p₃₀
  have hr₀_pos : 0 < kbmSteadyRadius δ₀ p₃₀ := hr₀_eq ▸ Real.sqrt_pos.mpr hb
  have hsq_diff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  have hsum_ge : kbmSteadyRadius δ₀ p₃₀ ≤ Real.sqrt a + Real.sqrt b := by
    rw [hr₀_eq]; exact le_add_of_nonneg_left (Real.sqrt_nonneg a)
  have hrad_div : |kbmSteadyRadius δ p3 - kbmSteadyRadius δ₀ p₃₀| =
      |a - b| / (Real.sqrt a + Real.sqrt b) := by
    rw [kbmSteadyRadius_apply, kbmSteadyRadius_apply, eq_div_iff hsum_pos.ne',
      ← abs_of_pos hsum_pos, ← abs_mul, hsq_diff]
  have hsδ_diff : |Real.sqrt δ - Real.sqrt δ₀| ≤ |δ - δ₀| / (2 * Real.sqrt (δ₀ / 2)) := by
    have hsum_s : 2 * Real.sqrt (δ₀ / 2) ≤ Real.sqrt δ + Real.sqrt δ₀ := by
      have h1 : Real.sqrt (δ₀ / 2) ≤ Real.sqrt δ := Real.sqrt_le_sqrt hδ_lo
      have h2 : Real.sqrt (δ₀ / 2) ≤ Real.sqrt δ₀ := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hsp : 0 < Real.sqrt δ + Real.sqrt δ₀ :=
      add_pos (Real.sqrt_pos.mpr hδ) (Real.sqrt_pos.mpr hδ₀)
    have hmul : (Real.sqrt δ - Real.sqrt δ₀) * (Real.sqrt δ + Real.sqrt δ₀) = δ - δ₀ := by
      nlinarith [Real.sq_sqrt hδ.le, Real.sq_sqrt hδ₀.le]
    have heq : |Real.sqrt δ - Real.sqrt δ₀| = |δ - δ₀| / (Real.sqrt δ + Real.sqrt δ₀) := by
      rw [eq_div_iff hsp.ne', ← abs_of_pos hsp, ← abs_mul, hmul]
    rw [heq]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_s
  have hab : |a - b| ≤ |δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) +
      Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2) := by
    have hsplit : a - b = (Real.sqrt δ - Real.sqrt δ₀) / (2 * |p3|) +
        Real.sqrt δ₀ * (|p₃₀| - |p3|) / (2 * |p3| * |p₃₀|) := by
      dsimp only [a, b]; field_simp [hp.ne', hp0.ne']; ring
    rw [hsplit]
    have h1 : |(Real.sqrt δ - Real.sqrt δ₀) / (2 * |p3|)| ≤
        |δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * |p3|)]
      calc |Real.sqrt δ - Real.sqrt δ₀| / (2 * |p3|)
          ≤ (|δ - δ₀| / (2 * Real.sqrt (δ₀ / 2))) / (2 * |p3|) :=
            div_le_div_of_nonneg_right hsδ_diff (by positivity)
        _ ≤ (|δ - δ₀| / (2 * Real.sqrt (δ₀ / 2))) / |p₃₀| :=
            div_le_div_of_nonneg_left (by positivity) hp0 (by linarith)
        _ = |δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) := by rw [div_div]
    have h2 : |Real.sqrt δ₀ * (|p₃₀| - |p3|) / (2 * |p3| * |p₃₀|)| ≤
        Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hδ₀),
        abs_of_pos (by positivity : 0 < 2 * |p3| * |p₃₀|)]
      have htri : abs (|p₃₀| - |p3|) ≤ |p3 - p₃₀| := by
        rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub p3 p₃₀
      have hden : |p₃₀| ^ 2 ≤ 2 * |p3| * |p₃₀| := by nlinarith
      calc Real.sqrt δ₀ * abs (|p₃₀| - |p3|) / (2 * |p3| * |p₃₀|)
          ≤ Real.sqrt δ₀ * |p3 - p₃₀| / (2 * |p3| * |p₃₀|) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)) (by positivity)
        _ ≤ Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp0) hden
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [hrad_div]
  calc |a - b| / (Real.sqrt a + Real.sqrt b)
      ≤ (|δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) +
          Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2)) / (Real.sqrt a + Real.sqrt b) :=
        div_le_div_of_nonneg_right hab hsum_pos.le
    _ ≤ (|δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) +
          Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2)) / kbmSteadyRadius δ₀ p₃₀ :=
        div_le_div_of_nonneg_left (by positivity) hr₀_pos hsum_ge
    _ = (1 / kbmSteadyRadius δ₀ p₃₀) *
          (|δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) +
            Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2)) := by ring

/-- Limit-constant corollary of `intro_theorem` (`Template.tex:213, 665`): when additionally
`|(J α).det - δ₀| = O(√|τ_α|)` and `|p3_eff(α) - p₃₀| = O(√|τ_α|)` (automatic for smooth
parameter families), the parameter-dependent amplitude `r_α` in `intro_theorem` may be replaced
by the limit constant `r₀ = kbmSteadyRadius δ₀ p₃₀` with the same $O(|\tau_\alpha|)$ accuracy. -/
theorem intro_theorem_limit_const {ι : Type*} {F : Filter ι} {n m : ℕ}
    {J Γ : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {φ Θ : ι → (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {r_star : ι → ℝ} {δ₀ p₃₀ q₃₀ c₀ M_J M_φ M_Γ M_Θ T_max L_δ L_p : ℝ}
    (hδ₀ : 0 < δ₀) (hp₃₀ : p₃₀ ≠ 0) (hc₀ : 0 < c₀)
    (hMJ : 0 ≤ M_J) (hMφ : 0 ≤ M_φ) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) (hT_max : 0 ≤ T_max)
    (hLδ : 0 ≤ L_δ) (hLp : 0 ≤ L_p)
    (hτ_lim : Tendsto (fun α ↦ (J α).trace) F (𝓝 0))
    (hδ_lim : Tendsto (fun α ↦ (J α).det) F (𝓝 δ₀))
    (hp3_lim : Tendsto (fun α ↦ p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det) F (𝓝 p₃₀))
    (hq3_lim : Tendsto (fun α ↦ q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α))
      (J α).det) F (𝓝 q₃₀))
    (hδ_rate : ∀ᶠ α in F, |(J α).det - δ₀| ≤ L_δ * Real.sqrt |(J α).trace|)
    (hp3_rate : ∀ᶠ α in F,
      |p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det - p₃₀| ≤
        L_p * Real.sqrt |(J α).trace|)
    (hr_star_pos : ∀ᶠ α in F, 0 < r_star α)
    (hr_star_lim : Tendsto (fun α ↦ Real.sqrt |(J α).trace| / r_star α) F (𝓝 0))
    (hconc : ∀ᶠ α in F, IsConcordant (J α) (Γ α))
    (hcond : ∀ᶠ α in F,
      SatisfiesSecondOrderCond (polyVectorField (J α) n (φ α)) (polyCoordMap (Γ α) m (Θ α)))
    (hdet : ∀ᶠ α in F, c₀ ≤ |(Γ α).det|)
    (hJM : ∀ᶠ α in F, ∀ i j, |J α i j| ≤ M_J)
    (hφM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ α k i j| ≤ M_φ)
    (hΓM : ∀ᶠ α in F, ∀ i j, |Γ α i j| ≤ M_Γ)
    (hΘM : ∀ᶠ α in F, ∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ α k i j| ≤ M_Θ) :
    let r₀ := kbmSteadyRadius δ₀ p₃₀
    ∃ C_z0 > 0,
      ∀ᶠ α in F,
        (J α).trace ≠ 0 →
        Real.sign (J α).trace = Real.sign p₃₀ →
        let ω_α := kbmPhaseFreq (J α).trace (J α).det
          (p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
            (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det)
          (q3Integral (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det)
        ∃ Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ), ∃ T_z > 0, ∃ z z' : ℝ → ℝ,
          (∀ t, HasDerivAt z (z' t) t) ∧
          (∀ t, HasDerivAt z' ((J α).trace * z' t - (J α).det * z t +
            reducedNonlinearity (J α) (Γ α) n m (φ α) (Θ α) Hinv ![z t, z' t]) t) ∧
          Function.Periodic z T_z ∧
          (∃ t₁ t₂, z t₁ ≠ z t₂) ∧
          (∀ t ∈ Icc 0 T_max,
            |z t - Real.sqrt |(J α).trace| * r₀ * sin (Real.sqrt (J α).det * ω_α * t)| ≤
              C_z0 * |(J α).trace|) := by
  intro r₀
  obtain ⟨_, _, _, _, C_z, hCz, _, _, hintro⟩ :=
    intro_theorem hδ₀ hp₃₀ hc₀ hMJ hMφ hMΓ hMΘ hT_max hτ_lim hδ_lim hp3_lim hq3_lim
      hr_star_pos hr_star_lim hconc hcond hdet hJM hφM hΓM hΘM
  have hp0 : 0 < |p₃₀| := abs_pos.mpr hp₃₀
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; rw [kbmSteadyRadius_apply]; exact Real.sqrt_pos.mpr (by positivity)
  set L_r := (1 / r₀) * (L_δ / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) + Real.sqrt δ₀ * L_p / (|p₃₀| ^ 2))
  have hLr : 0 ≤ L_r := by positivity
  have hδ_lo_ev : ∀ᶠ α in F, δ₀ / 2 ≤ (J α).det :=
    (hδ_lim.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hp_lo_ev : ∀ᶠ α in F, |p₃₀| / 2 ≤
      |p3EffIntegral (reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α))
        (reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)) (J α).det| :=
    ((continuous_abs.continuousAt.tendsto.comp hp3_lim).eventually
      (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  refine ⟨C_z + L_r, by linarith, ?_⟩
  filter_upwards [hintro, hδ_lo_ev, hp_lo_ev, hδ_rate, hp3_rate] with
    α hα hδ_lo hp_lo hδr hpr hτ_ne hsign
  obtain ⟨Hinv, _, _, _, _, T_z, hTz, z, z', _, hz_d, hz'_d, hz_per, hz_ap, _, _, hX_nc,
      _, _, _, _⟩ := hα hτ_ne hsign
  have hz_nc : ∃ t₁ t₂, z t₁ ≠ z t₂ := by
    obtain ⟨t₁, t₂, hne⟩ := hX_nc
    by_contra hall; push Not at hall
    have hz_const : ∀ t, z t = z 0 := fun t ↦ hall t 0
    have hz_eq : z = fun _ ↦ z 0 := funext hz_const
    have hz'_zero : ∀ t, z' t = 0 := fun t ↦
      (hz_d t).unique (by rw [hz_eq]; exact hasDerivAt_const t (z 0))
    exact hne (by simp [hz_const t₁, hz_const t₂, hz'_zero t₁, hz'_zero t₂])
  refine ⟨Hinv, T_z, hTz, z, z', hz_d, hz'_d, hz_per, hz_nc, fun t ht ↦ ?_⟩
  set ε := Real.sqrt |(J α).trace|
  set δ := (J α).det
  set G₂ := reducedQuadCoeff (J α) (Γ α) n m (φ α) (Θ α)
  set G₃ := reducedCubicCoeff (J α) (Γ α) n m (φ α) (Θ α)
  set p3 := p3EffIntegral G₂ G₃ δ
  set q3 := q3Integral G₃ δ
  set r_α := kbmSteadyRadius δ p3
  set ω_α := kbmPhaseFreq (J α).trace δ p3 q3
  have hr_diff : |r_α - r₀| ≤ L_r * ε := by
    have h1 := abs_kbmSteadyRadius_sub_le hδ₀ hp₃₀ hδ_lo hp_lo
    have h2 : |δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) ≤
        (L_δ / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|)) * ε := by
      have := div_le_div_of_nonneg_right hδr (by positivity : 0 ≤ 2 * Real.sqrt (δ₀ / 2) * |p₃₀|)
      linarith [show L_δ * ε / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) =
        L_δ / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) * ε by ring]
    have h3 : Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2) ≤
        (Real.sqrt δ₀ * L_p / (|p₃₀| ^ 2)) * ε := by
      have hm := mul_le_mul_of_nonneg_left hpr (Real.sqrt_nonneg δ₀)
      have := div_le_div_of_nonneg_right hm (sq_nonneg |p₃₀|)
      linarith [show Real.sqrt δ₀ * (L_p * ε) / |p₃₀| ^ 2 =
        Real.sqrt δ₀ * L_p / |p₃₀| ^ 2 * ε by ring]
    have h4 : |δ - δ₀| / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) +
        Real.sqrt δ₀ * |p3 - p₃₀| / (|p₃₀| ^ 2) ≤
        (L_δ / (2 * Real.sqrt (δ₀ / 2) * |p₃₀|) + Real.sqrt δ₀ * L_p / (|p₃₀| ^ 2)) * ε := by
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq
      (by dsimp only [L_r]; ring))
  have hshift : |ε * r_α * sin (Real.sqrt δ * ω_α * t) -
      ε * r₀ * sin (Real.sqrt δ * ω_α * t)| ≤ L_r * |(J α).trace| := by
    rw [show ε * r_α * sin (Real.sqrt δ * ω_α * t) - ε * r₀ * sin (Real.sqrt δ * ω_α * t) =
      ε * (r_α - r₀) * sin (Real.sqrt δ * ω_α * t) by ring,
      abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : ε * ε = |(J α).trace| := Real.mul_self_sqrt (abs_nonneg _)
    calc ε * |r_α - r₀| * |sin (Real.sqrt δ * ω_α * t)|
        ≤ ε * (L_r * ε) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_diff (Real.sqrt_nonneg _))
            (abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = L_r * (ε * ε) := by ring
      _ = L_r * |(J α).trace| := by rw [hsq]
  have htri : |z t - ε * r₀ * sin (Real.sqrt δ * ω_α * t)| ≤
      |z t - ε * r_α * sin (Real.sqrt δ * ω_α * t)| +
        |ε * r_α * sin (Real.sqrt δ * ω_α * t) - ε * r₀ * sin (Real.sqrt δ * ω_α * t)| :=
    abs_sub_le _ _ _
  linarith [htri, hz_ap t ht, hshift]

end Papers.arxiv_2504_00268
