module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2502_16574.Identifiability
public import Papers.arxiv_2502_16574.Penalties
public import Papers.arxiv_2502_16574.ScoreHessian

import Mathlib.Analysis.Matrix.PosDef

/-!
# Penalized Score Equations, Regularity Conditions, and Consistency Under KL Identifiability

Formalizes Section 2.2's score equation, Section 3's penalized score identity and
KKT subgradient conditions (`main.tex:137, 146, 167, 228-252`), Section 4's regularity conditions
**C1**–**C4** and omitted rate condition **C5** (`main.tex:275-292`), unconditional refutations
of literal finite-sample Condition **C3**, and general M-estimator consistency under explicit KL
identifiability (`IsKLIdentifiableOn`), from Mouhamed Ndoye and Aba Diop, *"Regularized
zero-inflated Bernoulli regression model"* (`arXiv:2502.16574v1`), under standard Lean axioms.
For the matrix Bartlett identities and `AsymptoticConditionC3`, see
`Papers/arxiv_2502_16574/FisherAsymptotics.lean`.

See `Papers/arxiv_2502_16574/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for the refutations of literal Condition **C3** and Theorem 1.
-/

public section

namespace Papers.arxiv_2502_16574

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

/-! ## Penalized Score Equations and KKT Conditions -/

private lemma hasDerivAt_sum_sq_update {p : ℕ} (β : Fin p → ℝ) (r : Fin p) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin p, (Function.update β r s i) ^ 2) (2 * t) t := by
  have hfun : (fun s ↦ ∑ i : Fin p, (Function.update β r s i) ^ 2) =
      fun s ↦ s ^ 2 + ∑ i ∈ Finset.univ.erase r, (β i) ^ 2 := by
    ext s
    have hs : ∑ i ∈ Finset.univ.erase r, (Function.update β r s i) ^ 2 =
        ∑ i ∈ Finset.univ.erase r, (β i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h0 := (Finset.add_sum_erase Finset.univ
      (fun i ↦ (Function.update β r s i) ^ 2) (Finset.mem_univ r)).symm
    rw [Function.update_self, hs] at h0
    exact h0
  rw [hfun]
  simpa using ((hasDerivAt_pow 2 t).add_const (∑ i ∈ Finset.univ.erase r, (β i) ^ 2))

/-- Partial derivative of `ridgeLogLikelihood` with respect to $\beta_r$. -/
theorem hasDerivAt_ridgeLogLikelihood_beta {p q n : ℕ} (s : Fin n → Observation p q)
    (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin p) :
    HasDerivAt (fun t ↦ ridgeLogLikelihood s lamβ lamγ (Function.update β r t) γ)
      ((designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inl r) - 2 * lamβ * β r) (β r) := by
  have hpen : HasDerivAt (fun t ↦ ridgePenalty lamβ lamγ (Function.update β r t) γ)
      (2 * lamβ * β r) (β r) := by
    rw [show (fun t ↦ ridgePenalty lamβ lamγ (Function.update β r t) γ) =
        fun t ↦ lamβ * (∑ i : Fin p, (Function.update β r t i) ^ 2) +
          lamγ * (∑ j : Fin q, (γ j) ^ 2) from funext fun t ↦ ridgePenalty_def _ _ _ _]
    have h1 := ((hasDerivAt_sum_sq_update β r (β r)).const_mul lamβ).add_const
      (lamγ * ∑ j : Fin q, (γ j) ^ 2)
    simpa [mul_assoc, mul_left_comm] using h1
  have hsub : HasDerivAt (fun t ↦ logLikelihood s (Function.update β r t) γ -
      ridgePenalty lamβ lamγ (Function.update β r t) γ)
      ((designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inl r) - 2 * lamβ * β r) (β r) :=
    (hasDerivAt_logLikelihood_beta_eq_designMatrixW_mulVec s β γ r).sub hpen
  rw [show (fun t ↦ ridgeLogLikelihood s lamβ lamγ (Function.update β r t) γ) =
      fun t ↦ logLikelihood s (Function.update β r t) γ -
        ridgePenalty lamβ lamγ (Function.update β r t) γ from
    funext fun t ↦ penalizedLogLikelihood_def _ _ _ _]
  exact hsub

/-- Partial derivative of `ridgeLogLikelihood` with respect to $\gamma_k$. -/
theorem hasDerivAt_ridgeLogLikelihood_gamma {p q n : ℕ} (s : Fin n → Observation p q)
    (lamβ lamγ : ℝ) (β : Fin p → ℝ) (γ : Fin q → ℝ) (k : Fin q) :
    HasDerivAt (fun t ↦ ridgeLogLikelihood s lamβ lamγ β (Function.update γ k t))
      ((designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inr k) - 2 * lamγ * γ k) (γ k) := by
  have hpen : HasDerivAt (fun t ↦ ridgePenalty lamβ lamγ β (Function.update γ k t))
      (2 * lamγ * γ k) (γ k) := by
    rw [show (fun t ↦ ridgePenalty lamβ lamγ β (Function.update γ k t)) =
        fun t ↦ lamβ * (∑ i : Fin p, (β i) ^ 2) +
          lamγ * (∑ j : Fin q, (Function.update γ k t j) ^ 2) from
      funext fun t ↦ ridgePenalty_def _ _ _ _]
    have h1 := ((hasDerivAt_sum_sq_update γ k (γ k)).const_mul lamγ).const_add
      (lamβ * ∑ i : Fin p, (β i) ^ 2)
    simpa [mul_assoc, mul_left_comm] using h1
  have hsub : HasDerivAt (fun t ↦ logLikelihood s β (Function.update γ k t) -
      ridgePenalty lamβ lamγ β (Function.update γ k t))
      ((designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inr k) - 2 * lamγ * γ k) (γ k) :=
    (hasDerivAt_logLikelihood_gamma_eq_designMatrixW_mulVec s β γ k).sub hpen
  rw [show (fun t ↦ ridgeLogLikelihood s lamβ lamγ β (Function.update γ k t)) =
      fun t ↦ logLikelihood s β (Function.update γ k t) -
        ridgePenalty lamβ lamγ β (Function.update γ k t) from
    funext fun t ↦ penalizedLogLikelihood_def _ _ _ _]
  exact hsub

/-- First-order score equation at any global maximizer of `ridgeLogLikelihood` on
`ParamSpace p q`. -/
theorem ridgeMLE_score_eq_zero {p q n : ℕ} (s : Fin n → Observation p q) (lamβ lamγ : ℝ)
    {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      ridgeLogLikelihood s lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        ridgeLogLikelihood s lamβ lamγ (paramBeta θHat) (paramGamma θHat)) :
    (∀ r : Fin p,
      (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r) -
        2 * lamβ * paramBeta θHat r = 0) ∧
    (∀ k : Fin q,
      (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k) -
        2 * lamγ * paramGamma θHat k = 0) := by
  refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
  · have hloc : IsLocalMax (fun t ↦ ridgeLogLikelihood s lamβ lamγ
        (Function.update (paramBeta θHat) r t) (paramGamma θHat)) (paramBeta θHat r) := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simpa using hmax (mkParam (Function.update (paramBeta θHat) r t) (paramGamma θHat))
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_ridgeLogLikelihood_beta s lamβ lamγ (paramBeta θHat) (paramGamma θHat) r)
  · have hloc : IsLocalMax (fun t ↦ ridgeLogLikelihood s lamβ lamγ
        (paramBeta θHat) (Function.update (paramGamma θHat) k t)) (paramGamma θHat k) := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simpa using hmax (mkParam (paramBeta θHat) (Function.update (paramGamma θHat) k t))
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_ridgeLogLikelihood_gamma s lamβ lamγ (paramBeta θHat) (paramGamma θHat) k)

private lemma continuous_update_coord {k : ℕ} (v : Fin k → ℝ) (idx : Fin k) :
    Continuous (fun t : ℝ ↦ Function.update v idx t) :=
  continuous_pi fun i ↦ by
    by_cases hi : i = idx
    · subst hi; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hi]; exact continuous_const

/-- First-order score equation at any constrained maximizer of `ridgeLogLikelihood` lying in the
interior of $\Theta \subseteq \mathrm{ParamSpace}\ p\ q$. -/
theorem ridgeMLE_score_eq_zero_of_mem_interior {p q n : ℕ} (s : Fin n → Observation p q)
    (lamβ lamγ : ℝ) {Θ : Set (ParamSpace p q)} {θHat : ParamSpace p q}
    (hInt : θHat ∈ interior Θ)
    (hmax : IsEmpiricalMaximizerOn Θ
      (fun θ ↦ ridgeLogLikelihood s lamβ lamγ (paramBeta θ) (paramGamma θ)) θHat) :
    (∀ r : Fin p,
      (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r) -
        2 * lamβ * paramBeta θHat r = 0) ∧
    (∀ k : Fin q,
      (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k) -
        2 * lamγ * paramGamma θHat k = 0) := by
  have hΘ : Θ ∈ 𝓝 θHat := mem_interior_iff_mem_nhds.mp hInt
  refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
  · let g : ℝ → ParamSpace p q := fun t ↦
      mkParam (Function.update (paramBeta θHat) r t) (paramGamma θHat)
    have hg_cont : Continuous g :=
      continuous_mkParam.comp ((continuous_update_coord (paramBeta θHat) r).prodMk continuous_const)
    have hg0 : g (paramBeta θHat r) = θHat := by
      simp [g, Function.update_eq_self, mkParam_paramBeta_paramGamma]
    have hloc : IsLocalMax (fun t ↦ ridgeLogLikelihood s lamβ lamγ
        (Function.update (paramBeta θHat) r t) (paramGamma θHat)) (paramBeta θHat r) := by
      filter_upwards [hg_cont.continuousAt.tendsto.eventually (by rwa [hg0] : Θ ∈ 𝓝 (g _))]
        with t ht
      simpa [g] using hmax.2 (g t) ht
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_ridgeLogLikelihood_beta s lamβ lamγ (paramBeta θHat) (paramGamma θHat) r)
  · let g : ℝ → ParamSpace p q := fun t ↦
      mkParam (paramBeta θHat) (Function.update (paramGamma θHat) k t)
    have hg_cont : Continuous g := continuous_mkParam.comp
      (continuous_const.prodMk (continuous_update_coord (paramGamma θHat) k))
    have hg0 : g (paramGamma θHat k) = θHat := by
      simp [g, Function.update_eq_self, mkParam_paramBeta_paramGamma]
    have hloc : IsLocalMax (fun t ↦ ridgeLogLikelihood s lamβ lamγ
        (paramBeta θHat) (Function.update (paramGamma θHat) k t)) (paramGamma θHat k) := by
      filter_upwards [hg_cont.continuousAt.tendsto.eventually (by rwa [hg0] : Θ ∈ 𝓝 (g _))]
        with t ht
      simpa [g] using hmax.2 (g t) ht
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_ridgeLogLikelihood_gamma s lamβ lamγ (paramBeta θHat) (paramGamma θHat) k)

private lemma hasDerivAt_abs_of_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (x / |x|) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have heq : abs =ᶠ[𝓝 x] fun s : ℝ ↦ -s := by
      filter_upwards [Iio_mem_nhds hneg] with s (hs : s < 0)
      exact abs_of_neg hs
    have hdiv : x / |x| = -1 := by rw [abs_of_neg hneg]; field_simp [hx]
    rw [hdiv]
    exact (hasDerivAt_neg x).congr_of_eventuallyEq heq
  · exact (hx rfl).elim
  · have heq : abs =ᶠ[𝓝 x] id := by
      filter_upwards [Ioi_mem_nhds hpos] with s (hs : 0 < s)
      exact abs_of_pos hs
    have hdiv : x / |x| = 1 := by rw [abs_of_pos hpos]; field_simp [hx]
    rw [hdiv]
    exact (hasDerivAt_id x).congr_of_eventuallyEq heq

private lemma abs_deriv_le_of_sub_abs_localMax {f : ℝ → ℝ} {d lam x₀ : ℝ}
    (hlam : 0 ≤ lam) (hf : HasDerivAt f d x₀)
    (hmax : ∀ t : ℝ, f t - lam * |t| ≤ f x₀ - lam * |x₀|) : |d| ≤ lam := by
  rw [abs_le]
  have hslope := hf.tendsto_slope_zero
  constructor
  · have hle : ∀ᶠ h : ℝ in 𝓝[<] 0, h⁻¹ • (f (x₀ + h) - f x₀) ≥ -lam := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
      have h1 := hmax (x₀ + h)
      have htri : |x₀ + h| - |x₀| ≤ |h| := by
        simpa [add_sub_cancel_left] using abs_sub_abs_le_abs_sub (x₀ + h) x₀
      rw [abs_of_neg hh] at htri
      have h2 : f (x₀ + h) - f x₀ ≤ lam * (-h) := by
        nlinarith [mul_le_mul_of_nonneg_left htri hlam]
      rw [smul_eq_mul]
      have hinv : h⁻¹ ≤ 0 := (inv_lt_zero.mpr hh).le
      have hmul := mul_le_mul_of_nonpos_left h2 hinv
      have hval : h⁻¹ * (lam * (-h)) = -lam := by field_simp [hh.ne]
      linarith
    exact ge_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) hle
  · have hle : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ • (f (x₀ + h) - f x₀) ≤ lam := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have h1 := hmax (x₀ + h)
      have htri : |x₀ + h| - |x₀| ≤ |h| := by
        simpa [add_sub_cancel_left] using abs_sub_abs_le_abs_sub (x₀ + h) x₀
      rw [abs_of_pos hh] at htri
      have h2 : f (x₀ + h) - f x₀ ≤ lam * h := by
        nlinarith [mul_le_mul_of_nonneg_left htri hlam]
      rw [smul_eq_mul]
      have hinv : 0 ≤ h⁻¹ := (inv_pos.mpr hh).le
      have hmul := mul_le_mul_of_nonneg_left h2 hinv
      have hval : h⁻¹ * (lam * h) = lam := by field_simp [hh.ne]
      linarith
    exact le_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) hle

private lemma sum_abs_update {k : ℕ} (v : Fin k → ℝ) (idx : Fin k) (t : ℝ) :
    ∑ i : Fin k, |Function.update v idx t i| = |t| + ∑ i ∈ Finset.univ.erase idx, |v i| := by
  have hrest : ∑ i ∈ Finset.univ.erase idx, |Function.update v idx t i| =
      ∑ i ∈ Finset.univ.erase idx, |v i| :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simpa [hrest] using (Finset.add_sum_erase Finset.univ
    (fun i ↦ |Function.update v idx t i|) (Finset.mem_univ idx)).symm

private lemma sum_sq_update {k : ℕ} (v : Fin k → ℝ) (idx : Fin k) (t : ℝ) :
    ∑ i : Fin k, (Function.update v idx t i) ^ 2 =
      t ^ 2 + ∑ i ∈ Finset.univ.erase idx, (v i) ^ 2 := by
  have hrest : ∑ i ∈ Finset.univ.erase idx, (Function.update v idx t i) ^ 2 =
      ∑ i ∈ Finset.univ.erase idx, (v i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h0 := (Finset.add_sum_erase Finset.univ
    (fun i ↦ (Function.update v idx t i) ^ 2) (Finset.mem_univ idx)).symm
  rw [Function.update_self, hrest] at h0
  exact h0

private lemma subgradient_of_sub_abs_sub_sq_max {f : ℝ → ℝ} {d c₁ c₂ x₀ : ℝ}
    (hc₁ : 0 ≤ c₁) (hf : HasDerivAt f d x₀)
    (hmax : ∀ t : ℝ, f t - c₁ * |t| - (c₂ / 2) * t ^ 2 ≤
      f x₀ - c₁ * |x₀| - (c₂ / 2) * x₀ ^ 2) :
    |d - c₂ * x₀| ≤ c₁ ∧ (x₀ ≠ 0 → d - c₂ * x₀ = c₁ * (x₀ / |x₀|)) := by
  let g : ℝ → ℝ := fun t ↦ f t - (c₂ / 2) * t ^ 2
  have hg : HasDerivAt g (d - c₂ * x₀) x₀ := by
    have hq : HasDerivAt (fun t : ℝ ↦ (c₂ / 2) * t ^ 2) (c₂ * x₀) x₀ := by
      have h1 := (hasDerivAt_pow 2 x₀).const_mul (c₂ / 2)
      have heq : c₂ / 2 * ((2 : ℕ) * x₀ ^ (2 - 1)) = c₂ * x₀ := by norm_num; ring
      rwa [heq] at h1
    exact hf.sub hq
  have hgmax : ∀ t : ℝ, g t - c₁ * |t| ≤ g x₀ - c₁ * |x₀| := fun t ↦ by
    dsimp [g]; linarith [hmax t]
  refine ⟨abs_deriv_le_of_sub_abs_localMax hc₁ hg hgmax, fun hx₀ ↦ ?_⟩
  have hloc : IsLocalMax (fun t ↦ g t - c₁ * |t|) x₀ := Filter.Eventually.of_forall hgmax
  have hderiv : HasDerivAt (fun t ↦ g t - c₁ * |t|) (d - c₂ * x₀ - c₁ * (x₀ / |x₀|)) x₀ :=
    hg.sub ((hasDerivAt_abs_of_ne hx₀).const_mul c₁)
  linarith [hloc.hasDerivAt_eq_zero hderiv]

/-- KKT subgradient optimality conditions for the $\beta$-block at any global LASSO maximizer. -/
theorem lassoMLE_subgradient_beta {p q n : ℕ} (s : Fin n → Observation p q)
    {lamβ lamγ : ℝ} (hβ : 0 ≤ lamβ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      lassoLogLikelihood s lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        lassoLogLikelihood s lamβ lamγ (paramBeta θHat) (paramGamma θHat)) (r : Fin p) :
    |(designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r)| ≤ lamβ ∧
      (paramBeta θHat r ≠ 0 →
        (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r) =
          lamβ * (paramBeta θHat r / |paramBeta θHat r|)) := by
  simpa using subgradient_of_sub_abs_sub_sq_max (c₂ := 0) hβ
    (hasDerivAt_logLikelihood_beta_eq_designMatrixW_mulVec s (paramBeta θHat) (paramGamma θHat) r)
    fun t ↦ by
      have hm := hmax (mkParam (Function.update (paramBeta θHat) r t) (paramGamma θHat))
      simp only [penalizedLogLikelihood_def, lassoPenalty_def, paramBeta_mkParam,
        paramGamma_mkParam] at hm
      have h1 := sum_abs_update (paramBeta θHat) r t
      have h10 := (Finset.add_sum_erase Finset.univ (fun i ↦ |paramBeta θHat i|)
        (Finset.mem_univ r)).symm
      rw [h1, h10] at hm
      rw [Function.update_eq_self]
      linarith

/-- KKT subgradient optimality conditions for the $\gamma$-block at any global LASSO maximizer. -/
theorem lassoMLE_subgradient_gamma {p q n : ℕ} (s : Fin n → Observation p q)
    {lamβ lamγ : ℝ} (hγ : 0 ≤ lamγ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      lassoLogLikelihood s lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        lassoLogLikelihood s lamβ lamγ (paramBeta θHat) (paramGamma θHat)) (k : Fin q) :
    |(designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k)| ≤ lamγ ∧
      (paramGamma θHat k ≠ 0 →
        (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k) =
          lamγ * (paramGamma θHat k / |paramGamma θHat k|)) := by
  simpa using subgradient_of_sub_abs_sub_sq_max (c₂ := 0) hγ
    (hasDerivAt_logLikelihood_gamma_eq_designMatrixW_mulVec s (paramBeta θHat) (paramGamma θHat) k)
    fun t ↦ by
      have hm := hmax (mkParam (paramBeta θHat) (Function.update (paramGamma θHat) k t))
      simp only [penalizedLogLikelihood_def, lassoPenalty_def, paramBeta_mkParam,
        paramGamma_mkParam] at hm
      have h1 := sum_abs_update (paramGamma θHat) k t
      have h10 := (Finset.add_sum_erase Finset.univ (fun j ↦ |paramGamma θHat j|)
        (Finset.mem_univ k)).symm
      rw [h1, h10] at hm
      rw [Function.update_eq_self]
      linarith

/-- KKT subgradient optimality conditions for the $\beta$-block at any global combined Elastic-Net
maximizer. -/
theorem elasticNetMLE_subgradient_beta {p q n : ℕ} (s : Fin n → Observation p q)
    {α lamβ lamγ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ lamβ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      elasticNetLogLikelihood s α lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        elasticNetLogLikelihood s α lamβ lamγ (paramBeta θHat) (paramGamma θHat)) (r : Fin p) :
    |(designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r) -
        (1 - α) * lamγ * paramBeta θHat r| ≤ α * lamβ ∧
      (paramBeta θHat r ≠ 0 →
        (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r) -
          (1 - α) * lamγ * paramBeta θHat r =
            α * lamβ * (paramBeta θHat r / |paramBeta θHat r|)) := by
  refine subgradient_of_sub_abs_sub_sq_max (mul_nonneg hα hβ)
    (hasDerivAt_logLikelihood_beta_eq_designMatrixW_mulVec s (paramBeta θHat) (paramGamma θHat) r)
    fun t ↦ ?_
  have hm := hmax (mkParam (Function.update (paramBeta θHat) r t) (paramGamma θHat))
  simp only [penalizedLogLikelihood_def, elasticNetPenalty_def, paramBeta_mkParam,
    paramGamma_mkParam] at hm
  have h1 := sum_abs_update (paramBeta θHat) r t
  have h2 := sum_sq_update (paramBeta θHat) r t
  have h10 := (Finset.add_sum_erase Finset.univ (fun i ↦ |paramBeta θHat i|)
    (Finset.mem_univ r)).symm
  have h20 := (Finset.add_sum_erase Finset.univ (fun i ↦ (paramBeta θHat i) ^ 2)
    (Finset.mem_univ r)).symm
  rw [h1, h2, h10, h20] at hm
  rw [Function.update_eq_self]
  linarith

/-- KKT subgradient optimality conditions for the $\gamma$-block at any global combined Elastic-Net
maximizer. -/
theorem elasticNetMLE_subgradient_gamma {p q n : ℕ} (s : Fin n → Observation p q)
    {α lamβ lamγ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ lamβ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      elasticNetLogLikelihood s α lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        elasticNetLogLikelihood s α lamβ lamγ (paramBeta θHat) (paramGamma θHat)) (k : Fin q) :
    |(designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k) -
        (1 - α) * lamγ * paramGamma θHat k| ≤ α * lamβ ∧
      (paramGamma θHat k ≠ 0 →
        (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k) -
          (1 - α) * lamγ * paramGamma θHat k =
            α * lamβ * (paramGamma θHat k / |paramGamma θHat k|)) := by
  refine subgradient_of_sub_abs_sub_sq_max (mul_nonneg hα hβ)
    (hasDerivAt_logLikelihood_gamma_eq_designMatrixW_mulVec s (paramBeta θHat) (paramGamma θHat) k)
    fun t ↦ ?_
  have hm := hmax (mkParam (paramBeta θHat) (Function.update (paramGamma θHat) k t))
  simp only [penalizedLogLikelihood_def, elasticNetPenalty_def, paramBeta_mkParam,
    paramGamma_mkParam] at hm
  have h1 := sum_abs_update (paramGamma θHat) k t
  have h2 := sum_sq_update (paramGamma θHat) k t
  have h10 := (Finset.add_sum_erase Finset.univ (fun j ↦ |paramGamma θHat j|)
    (Finset.mem_univ k)).symm
  have h20 := (Finset.add_sum_erase Finset.univ (fun j ↦ (paramGamma θHat j) ^ 2)
    (Finset.mem_univ k)).symm
  rw [h1, h2, h10, h20] at hm
  rw [Function.update_eq_self]
  linarith

/-- KKT subgradient optimality conditions for the $\beta$-block at any global block-separable
Elastic-Net maximizer. -/
theorem sepElasticNetMLE_subgradient_beta {p q n : ℕ} (s : Fin n → Observation p q)
    {α lamβ lamγ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ lamβ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      sepElasticNetLogLikelihood s α lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        sepElasticNetLogLikelihood s α lamβ lamγ (paramBeta θHat) (paramGamma θHat)) (r : Fin p) :
    |(designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r) -
        (1 - α) * lamβ * paramBeta θHat r| ≤ α * lamβ ∧
      (paramBeta θHat r ≠ 0 →
        (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inl r) -
          (1 - α) * lamβ * paramBeta θHat r =
            α * lamβ * (paramBeta θHat r / |paramBeta θHat r|)) := by
  refine subgradient_of_sub_abs_sub_sq_max (mul_nonneg hα hβ)
    (hasDerivAt_logLikelihood_beta_eq_designMatrixW_mulVec s (paramBeta θHat) (paramGamma θHat) r)
    fun t ↦ ?_
  have hm := hmax (mkParam (Function.update (paramBeta θHat) r t) (paramGamma θHat))
  simp only [penalizedLogLikelihood_def, sepElasticNetPenalty_def, paramBeta_mkParam,
    paramGamma_mkParam, Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  have h1 := sum_abs_update (paramBeta θHat) r t
  have h2 := sum_sq_update (paramBeta θHat) r t
  have h10 := (Finset.add_sum_erase Finset.univ (fun i ↦ |paramBeta θHat i|)
    (Finset.mem_univ r)).symm
  have h20 := (Finset.add_sum_erase Finset.univ (fun i ↦ (paramBeta θHat i) ^ 2)
    (Finset.mem_univ r)).symm
  rw [h1, h2, h10, h20] at hm
  rw [Function.update_eq_self]
  linarith

/-- KKT subgradient optimality conditions for the $\gamma$-block at any global block-separable
Elastic-Net maximizer. -/
theorem sepElasticNetMLE_subgradient_gamma {p q n : ℕ} (s : Fin n → Observation p q)
    {α lamβ lamγ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ lamγ) {θHat : ParamSpace p q}
    (hmax : ∀ θ : ParamSpace p q,
      sepElasticNetLogLikelihood s α lamβ lamγ (paramBeta θ) (paramGamma θ) ≤
        sepElasticNetLogLikelihood s α lamβ lamγ (paramBeta θHat) (paramGamma θHat)) (k : Fin q) :
    |(designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k) -
        (1 - α) * lamγ * paramGamma θHat k| ≤ α * lamγ ∧
      (paramGamma θHat k ≠ 0 →
        (designMatrixW s *ᵥ exactScoreVec s (paramBeta θHat) (paramGamma θHat)) (Sum.inr k) -
          (1 - α) * lamγ * paramGamma θHat k =
            α * lamγ * (paramGamma θHat k / |paramGamma θHat k|)) := by
  refine subgradient_of_sub_abs_sub_sq_max (mul_nonneg hα hγ)
    (hasDerivAt_logLikelihood_gamma_eq_designMatrixW_mulVec s (paramBeta θHat) (paramGamma θHat) k)
    fun t ↦ ?_
  have hm := hmax (mkParam (paramBeta θHat) (Function.update (paramGamma θHat) k t))
  simp only [penalizedLogLikelihood_def, sepElasticNetPenalty_def, paramBeta_mkParam,
    paramGamma_mkParam, Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  have h1 := sum_abs_update (paramGamma θHat) k t
  have h2 := sum_sq_update (paramGamma θHat) k t
  have h10 := (Finset.add_sum_erase Finset.univ (fun j ↦ |paramGamma θHat j|)
    (Finset.mem_univ k)).symm
  have h20 := (Finset.add_sum_erase Finset.univ (fun j ↦ (paramGamma θHat j) ^ 2)
    (Finset.mem_univ k)).symm
  rw [h1, h2, h10, h20] at hm
  rw [Function.update_eq_self]
  linarith

/-! ## Regularity Conditions C1–C4 and Omitted Rate Condition C5 -/

/-- Regularity condition **C1** (`main.tex:278-279`): covariates take values in compact sets
$F \subset \mathbb{R}^p$ and $G \subset \mathbb{R}^q$ a.s., non-intercept covariates ($j \ge 2$,
$k \ge 2$) have strictly positive variance, and covariate coordinates are linearly independent. -/
def ConditionC1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p q : ℕ}
    (W : Ω → ObsTuple p q) : Prop :=
  (∃ (F : Set (Fin p → ℝ)) (G : Set (Fin q → ℝ)),
    IsCompact F ∧ IsCompact G ∧ ∀ᵐ ω ∂μ, (W ω).2.1 ∈ F ∧ (W ω).2.2 ∈ G) ∧
  (∀ j : Fin p, 0 < (j : ℕ) → 0 < variance (fun ω ↦ (W ω).2.1 j) μ) ∧
  (∀ k : Fin q, 0 < (k : ℕ) → 0 < variance (fun ω ↦ (W ω).2.2 k) μ) ∧
  (∀ a : Fin p → ℝ, (∀ᵐ ω ∂μ, a ⬝ᵥ (W ω).2.1 = 0) → a = 0) ∧
  (∀ b : Fin q → ℝ, (∀ᵐ ω ∂μ, b ⬝ᵥ (W ω).2.2 = 0) → b = 0)

/-- Characterization of `ConditionC1`. -/
theorem conditionC1_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℕ}
    {W : Ω → ObsTuple p q} :
    ConditionC1 μ W ↔
      (∃ (F : Set (Fin p → ℝ)) (G : Set (Fin q → ℝ)),
        IsCompact F ∧ IsCompact G ∧ ∀ᵐ ω ∂μ, (W ω).2.1 ∈ F ∧ (W ω).2.2 ∈ G) ∧
      (∀ j : Fin p, 0 < (j : ℕ) → 0 < variance (fun ω ↦ (W ω).2.1 j) μ) ∧
      (∀ k : Fin q, 0 < (k : ℕ) → 0 < variance (fun ω ↦ (W ω).2.2 k) μ) ∧
      (∀ a : Fin p → ℝ, (∀ᵐ ω ∂μ, a ⬝ᵥ (W ω).2.1 = 0) → a = 0) ∧
      (∀ b : Fin q → ℝ, (∀ᵐ ω ∂μ, b ⬝ᵥ (W ω).2.2 = 0) → b = 0) := Iff.rfl

/-- Any a.s. compactly supported covariate pair admits a uniform coordinate bound $B \ge 0$. -/
theorem exists_coord_bound_of_ae_mem_compact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℕ} {W : Ω → ObsTuple p q} {F : Set (Fin p → ℝ)} {G : Set (Fin q → ℝ)}
    (hF : IsCompact F) (hG : IsCompact G)
    (hsupp : ∀ᵐ ω ∂μ, (W ω).2.1 ∈ F ∧ (W ω).2.2 ∈ G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ, (∀ i, |(W ω).2.1 i| ≤ B) ∧ (∀ j, |(W ω).2.2 j| ≤ B) := by
  obtain ⟨RF, hRF⟩ := hF.isBounded.subset_closedBall 0
  obtain ⟨RG, hRG⟩ := hG.isBounded.subset_closedBall 0
  refine ⟨max (max RF RG) 0, le_max_right _ _, ?_⟩
  filter_upwards [hsupp] with ω ⟨hxF, hzG⟩
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hnorm : ‖(W ω).2.1‖ ≤ RF := by simpa [Metric.mem_closedBall, dist_zero_right] using hRF hxF
    exact (Real.norm_eq_abs ((W ω).2.1 i) ▸ norm_le_pi_norm (W ω).2.1 i).trans
      (hnorm.trans ((le_max_left RF RG).trans (le_max_left _ 0)))
  · have hnorm : ‖(W ω).2.2‖ ≤ RG := by simpa [Metric.mem_closedBall, dist_zero_right] using hRG hzG
    exact (Real.norm_eq_abs ((W ω).2.2 j) ▸ norm_le_pi_norm (W ω).2.2 j).trans
      (hnorm.trans ((le_max_right RF RG).trans (le_max_left _ 0)))

/-- Compact parameter product box $\Theta_{\mathcal{B}, \mathcal{G}} = \{\theta \in
\mathrm{ParamSpace}\ p\ q \mid \beta(\theta) \in \mathcal{B},\ \gamma(\theta) \in \mathcal{G}\}$. -/
def paramBox {p q : ℕ} (B : Set (Fin p → ℝ)) (G : Set (Fin q → ℝ)) : Set (ParamSpace p q) :=
  {θ | paramBeta θ ∈ B ∧ paramGamma θ ∈ G}

/-- Characterization of membership in `paramBox B G`. -/
@[simp, grind =]
theorem mem_paramBox_iff {p q : ℕ} {B : Set (Fin p → ℝ)} {G : Set (Fin q → ℝ)}
    {θ : ParamSpace p q} : θ ∈ paramBox B G ↔ paramBeta θ ∈ B ∧ paramGamma θ ∈ G := Iff.rfl

/-- `paramBox B G` is the continuous image of `B ×ˢ G` under `mkParam`. -/
theorem paramBox_eq_image_mkParam {p q : ℕ} (B : Set (Fin p → ℝ)) (G : Set (Fin q → ℝ)) :
    paramBox B G = (fun pair : (Fin p → ℝ) × (Fin q → ℝ) ↦ mkParam pair.1 pair.2) '' (B ×ˢ G) := by
  ext θ
  refine ⟨fun ⟨hβ, hγ⟩ ↦ ⟨(paramBeta θ, paramGamma θ), ⟨hβ, hγ⟩, mkParam_paramBeta_paramGamma θ⟩,
    ?_⟩
  rintro ⟨⟨β, γ⟩, ⟨hβ, hγ⟩, rfl⟩
  exact ⟨by simpa using hβ, by simpa using hγ⟩

/-- Compactness of `paramBox B G` when `B` and `G` are compact. -/
theorem isCompact_paramBox {p q : ℕ} {B : Set (Fin p → ℝ)} {G : Set (Fin q → ℝ)}
    (hB : IsCompact B) (hG : IsCompact G) : IsCompact (paramBox B G) := by
  rw [paramBox_eq_image_mkParam]
  exact (hB.prod hG).image continuous_mkParam

/-- Regularity condition **C2** (`main.tex:281`): $\beta_0$ and $\gamma_0$ lie in the interiors of
known compact sets $\mathcal{B} \subset \mathbb{R}^p$ and $\mathcal{G} \subset \mathbb{R}^q$. -/
def ConditionC2 {p q : ℕ} (B : Set (Fin p → ℝ)) (G : Set (Fin q → ℝ))
    (θ₀ : ParamSpace p q) : Prop :=
  IsCompact B ∧ IsCompact G ∧ paramBeta θ₀ ∈ interior B ∧ paramGamma θ₀ ∈ interior G

/-- Characterization of `ConditionC2`. -/
theorem conditionC2_iff {p q : ℕ} {B : Set (Fin p → ℝ)} {G : Set (Fin q → ℝ)}
    {θ₀ : ParamSpace p q} :
    ConditionC2 B G θ₀ ↔
      IsCompact B ∧ IsCompact G ∧ paramBeta θ₀ ∈ interior B ∧ paramGamma θ₀ ∈ interior G :=
  Iff.rfl

/-- Under `ConditionC2 B G θ₀`, the true parameter $\theta_0$ lies in the interior of
`paramBox B G`. -/
theorem mem_interior_paramBox_of_conditionC2 {p q : ℕ} {B : Set (Fin p → ℝ)}
    {G : Set (Fin q → ℝ)} {θ₀ : ParamSpace p q} (hC2 : ConditionC2 B G θ₀) :
    θ₀ ∈ interior (paramBox B G) := by
  have hsub : {θ : ParamSpace p q | paramBeta θ ∈ interior B ∧ paramGamma θ ∈ interior G} ⊆
      paramBox B G := fun _ ⟨hβ, hγ⟩ ↦ ⟨interior_subset hβ, interior_subset hγ⟩
  have hopen : IsOpen {θ : ParamSpace p q | paramBeta θ ∈ interior B ∧ paramGamma θ ∈ interior G} :=
    (isOpen_interior.preimage continuous_paramBeta).inter
      (isOpen_interior.preimage continuous_paramGamma)
  exact mem_interior.mpr ⟨_, hsub, hopen, ⟨hC2.2.2.1, hC2.2.2.2⟩⟩

/-- Spectral norm $\|A\| = \max_i |\lambda_i|$ of a Hermitian matrix (`main.tex:285`, **C4**). -/
noncomputable def spectralNorm {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |hA.eigenvalues i|

/-- Definitional unfolding of `spectralNorm`. -/
theorem spectralNorm_def {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    spectralNorm hA = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |hA.eigenvalues i| := by rfl

/-- Every eigenvalue of a Hermitian matrix is bounded in magnitude by `spectralNorm`. -/
theorem abs_eigenvalues_le_spectralNorm {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) : |hA.eigenvalues i| ≤ spectralNorm hA :=
  Finset.le_sup' (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ i)

/-- Non-negativity of `spectralNorm`. -/
theorem spectralNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : 0 ≤ spectralNorm hA :=
  (abs_nonneg _).trans (abs_eigenvalues_le_spectralNorm hA (Classical.arbitrary ι))

/-- Regularity Condition **C3** (`main.tex:283`) on a random observation process $W$: almost surely,
for every sample size $n \ge 1$, $-\ddot{l}_n(\theta_0)$ is positive definite and the condition
number of $\mathbb{W}\mathbb{D}(\theta_0)\mathbb{W}'$ is uniformly bounded by $c_2 > 0$. -/
def ConditionC3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p q : ℕ} [NeZero (p + q)]
    (W : ℕ → Ω → ObsTuple p q) (θ₀ : ParamSpace p q) : Prop :=
  have : Nonempty (Fin p ⊕ Fin q) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne (p + q)))
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᵐ ω ∂μ, ∀ (n : ℕ), 1 ≤ n →
    let s : Fin n → Observation p q := fun k ↦ tupleToObs (W k ω)
    let hF := expectedFisherMatrix_isHermitian s (paramBeta θ₀) (paramGamma θ₀)
    (-exactHessianMatrix s (paramBeta θ₀) (paramGamma θ₀)).PosDef ∧
    0 < hF.minEigenvalue ∧ hF.maxEigenvalue / hF.minEigenvalue < c₂

/-- Condition **C3** fails for any observation process whenever $p + q > 2$, because
$-\ddot{l}_1(\theta_0)$ has rank at most $2 < p + q$ at $n = 1$. -/
theorem not_conditionC3_of_dim_gt_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} [NeZero (p + q)] (hdim : 2 < p + q)
    (W : ℕ → Ω → ObsTuple p q) (θ₀ : ParamSpace p q) : ¬ ConditionC3 μ W θ₀ := by
  rintro ⟨_, _, h⟩
  have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨ω, hω⟩ := h.exists
  exact not_posDef_neg_exactHessianMatrix_of_fin_lt
    (fun k : Fin 1 ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀) (by omega)
    (hω 1 le_rfl).1

/-- For any zero response $Y = 0$ and any linear predictors $(u, v) \in \mathbb{R}^2$, the
determinant $D_{1}^{\mathrm{exact}}(0,u,v) D_{2}^{\mathrm{exact}}(0,u,v) -
D_{0}^{\mathrm{exact}}(0,u,v)^2$ of the $2 \times 2$ negative Hessian weight block is strictly
negative. -/
theorem det_neg_exactHessian_zero_response_neg (u v : ℝ) :
    exactD1Scalar 0 u v * exactD2Scalar 0 u v - exactD0Scalar 0 u v ^ 2 < 0 := by
  set a := Real.exp u
  set b := Real.exp v
  set M := auxM u v
  have ha : 0 < a := Real.exp_pos u
  have hb : 0 < b := Real.exp_pos v
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hM : 0 < M := auxM_pos u v
  have hD1 : exactD1Scalar 0 u v = a * (1 + b - a ^ 2 * b) / ((1 + a) ^ 2 * M ^ 2) := by
    rw [exactD1Scalar_def, zeroInd_zero, one_mul, sigmoid_eq_exp_div]
    change a / (1 + a) * (1 - a / (1 + a)) - Real.exp (u + v) * (1 + b) / M ^ 2 = _
    rw [Real.exp_add]
    change a / (1 + a) * (1 - a / (1 + a)) - a * b * (1 + b) / M ^ 2 = _
    have hMdef : M = 1 + b * (1 + a) := auxM_def u v
    field_simp [h1a.ne', hM.ne']
    rw [hMdef]; ring
  have hD2 : exactD2Scalar 0 u v =
      a * b * (b ^ 2 - 1 + a * b ^ 2) / ((1 + b) ^ 2 * M ^ 2) := by
    rw [exactD2Scalar_def, zeroInd_zero, one_mul, sigmoid_eq_exp_div]
    change b / (1 + b) * (1 - b / (1 + b)) - b * (1 + a) / M ^ 2 = _
    have hMdef : M = 1 + b * (1 + a) := auxM_def u v
    field_simp [h1b.ne', hM.ne']
    rw [hMdef]; ring
  have hD0 : exactD0Scalar 0 u v = -(a * b) / M ^ 2 := by
    rw [exactD0Scalar_def, zeroInd_zero, Real.exp_add]
    change -1 * (a * b / M ^ 2) = _
    ring
  rw [hD1, hD2, hD0]
  have hid : (a * (1 + b - a ^ 2 * b) / ((1 + a) ^ 2 * M ^ 2)) *
        (a * b * (b ^ 2 - 1 + a * b ^ 2) / ((1 + b) ^ 2 * M ^ 2)) -
        (-(a * b) / M ^ 2) ^ 2 =
      -(a ^ 2 * b * ((1 + b) ^ 2 + a * b * (1 + b) * (b + 2) +
          2 * a ^ 2 * b ^ 2 * (b + 1) + a ^ 3 * b ^ 3)) /
        ((1 + a) ^ 2 * (1 + b) ^ 2 * M ^ 4) := by
    field_simp [h1a.ne', h1b.ne', hM.ne']; ring
  rw [hid]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

/-- At $p = q = 1$, a single observation with $Y_1 = 0$ NEVER yields a positive-definite
negative Hessian $-\ddot{l}_1(\beta, \gamma)$, for ANY $\beta, \gamma$ and ANY covariates. -/
theorem not_posDef_neg_exactHessianMatrix_one_one_zero (obs : Observation 1 1)
    (hy : obs.y = 0) (β γ : Fin 1 → ℝ) :
    ¬ (-exactHessianMatrix (fun _ : Fin 1 ↦ obs) β γ).PosDef := by
  intro hpd
  let A := -exactHessianMatrix (fun _ : Fin 1 ↦ obs) β γ
  let u := β ⬝ᵥ obs.x
  let v := γ ⬝ᵥ obs.z
  have hquad : ∀ a b : ℝ, (Sum.elim ![a] ![b]) ⬝ᵥ (A *ᵥ Sum.elim ![a] ![b]) =
      exactD1Scalar 0 u v * (obs.x 0 * a) ^ 2 +
        2 * exactD0Scalar 0 u v * (obs.x 0 * a) * (obs.z 0 * b) +
        exactD2Scalar 0 u v * (obs.z 0 * b) ^ 2 := fun a b ↦ by
    dsimp [A]
    rw [dotProduct_neg_exactHessianMatrix_mulVec]
    simp only [Fin.sum_univ_one, hy, dotProduct, u, v, Matrix.cons_val_fin_one]
    ring
  by_cases hx : obs.x 0 = 0
  · let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![0]
    have hw : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h (Sum.inl 0)
    have hpos := hpd.dotProduct_mulVec_pos hw
    have hq := hquad 1 0
    simp only [hx, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hq
    rw [star_trivial, hq] at hpos
    exact lt_irrefl 0 hpos
  · by_cases hz : obs.z 0 = 0
    · let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![0] ![1]
      have hw : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h (Sum.inr 0)
      have hpos := hpd.dotProduct_mulVec_pos hw
      have hq := hquad 0 1
      simp only [hz, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero] at hq
      rw [star_trivial, hq] at hpos
      exact lt_irrefl 0 hpos
    · by_cases hD1 : exactD1Scalar 0 u v ≤ 0
      · let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![0]
        have hw : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h (Sum.inl 0)
        have hpos := hpd.dotProduct_mulVec_pos hw
        have hq := hquad 1 0
        simp only [mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at hq
        rw [star_trivial, hq] at hpos
        exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hD1 (sq_nonneg _)) hpos
      · have hD1_pos : 0 < exactD1Scalar 0 u v := lt_of_not_ge hD1
        let a := exactD0Scalar 0 u v * obs.z 0
        let b := -(exactD1Scalar 0 u v * obs.x 0)
        let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![a] ![b]
        have hw : w ≠ 0 := fun h ↦ by
          have hb0 := congrFun h (Sum.inr 0)
          simp only [w, Sum.elim_inr, Matrix.cons_val_fin_one, Pi.zero_apply, b, neg_eq_zero,
            mul_eq_zero, hD1_pos.ne', hx, or_self] at hb0
        have hpos := hpd.dotProduct_mulVec_pos hw
        have hq := hquad a b
        have hval : exactD1Scalar 0 u v * (obs.x 0 * a) ^ 2 +
              2 * exactD0Scalar 0 u v * (obs.x 0 * a) * (obs.z 0 * b) +
              exactD2Scalar 0 u v * (obs.z 0 * b) ^ 2 =
            (obs.x 0) ^ 2 * (obs.z 0) ^ 2 * exactD1Scalar 0 u v *
              (exactD1Scalar 0 u v * exactD2Scalar 0 u v - exactD0Scalar 0 u v ^ 2) := by
          dsimp [a, b]; ring
        rw [star_trivial, hq, hval] at hpos
        have hdet := det_neg_exactHessian_zero_response_neg u v
        have hneg : (obs.x 0) ^ 2 * (obs.z 0) ^ 2 * exactD1Scalar 0 u v *
            (exactD1Scalar 0 u v * exactD2Scalar 0 u v - exactD0Scalar 0 u v ^ 2) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (mul_pos (sq_pos_of_ne_zero hx) (sq_pos_of_ne_zero hz))
            hD1_pos) hdet
        linarith

/-- Even when $p = q = 1$, Condition **C3** fails for **every** ZIBerRM observation law
(arbitrary $\theta_0$ and arbitrary covariates), because $Y_1 = 0$ occurs with positive
probability and $-\ddot{l}_1(\theta_0)$ is never positive definite when $Y_1 = 0$. -/
theorem not_conditionC3_of_ziber_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} [NeZero p] [NeZero q]
    {W : ℕ → Ω → ObsTuple p q} {θ₀ : ParamSpace p q}
    (hW0 : IsZIBerObservationLaw μ (W 0) θ₀) :
    ¬ ConditionC3 μ W θ₀ := by
  by_cases hdim : 2 < p + q
  · exact not_conditionC3_of_dim_gt_two hdim W θ₀
  · have hp : p = 1 := by have := NeZero.pos p; have := NeZero.pos q; omega
    have hq : q = 1 := by have := NeZero.pos p; have := NeZero.pos q; omega
    subst hp hq
    rintro ⟨_, _, hC3⟩
    let S : Set (ObsTuple 1 1) := {w | w.1 = 0}
    have hS : MeasurableSet S := measurable_fst (measurableSet_singleton (0 : ℝ))
    let f : ObsTuple 1 1 → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hS
    have hW0_meas : Measurable (W 0) := (isZIBerObservationLaw_iff.mp hW0).1
    have hmeas_pos : μ {ω | (W 0 ω).1 = 0} ≠ 0 := by
      intro h0
      have hlint0 : ∫⁻ ω, f (W 0 ω) ∂μ = 0 := by
        rw [show {ω | (W 0 ω).1 = 0} = W 0 ⁻¹' S from rfl,
          ← lintegral_indicator_one (hW0_meas hS)] at h0
        simpa [f, S, Set.indicator_apply] using h0
      rw [(isZIBerObservationLaw_iff.mp hW0).2 f hf] at hlint0
      have hmeas_int : Measurable fun ω ↦
          ENNReal.ofReal (1 - ziberEventProb θ₀ (W 0 ω).2.1 (W 0 ω).2.2) :=
        ENNReal.measurable_ofReal.comp (measurable_const.sub
          ((measurable_ziberEventProb θ₀).comp (measurable_snd.comp hW0_meas)))
      have hae0 : ∀ᵐ ω ∂μ, ENNReal.ofReal (1 - ziberEventProb θ₀ (W 0 ω).2.1 (W 0 ω).2.2) = 0 := by
        have hfun : (fun ω ↦
            ENNReal.ofReal (1 - ziberEventProb θ₀ (W 0 ω).2.1 (W 0 ω).2.2) *
              f (0, (W 0 ω).2.1, (W 0 ω).2.2) +
            ENNReal.ofReal (ziberEventProb θ₀ (W 0 ω).2.1 (W 0 ω).2.2) *
              f (1, (W 0 ω).2.1, (W 0 ω).2.2)) =
            fun ω ↦ ENNReal.ofReal (1 - ziberEventProb θ₀ (W 0 ω).2.1 (W 0 ω).2.2) := by
          ext ω
          rw [show f (0, (W 0 ω).2.1, (W 0 ω).2.2) = 1 from Set.indicator_of_mem rfl _,
            show f (1, (W 0 ω).2.1, (W 0 ω).2.2) = 0 from Set.indicator_of_notMem (by simp [S]) _]
          simp
        rw [hfun] at hlint0
        exact (lintegral_eq_zero_iff hmeas_int).mp hlint0
      have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
      obtain ⟨ω, hω⟩ := hae0.exists
      have hpos := ENNReal.ofReal_pos.mpr (sub_pos.mpr (ziberEventProb_lt_one θ₀
        (W 0 ω).2.1 (W 0 ω).2.2))
      exact hpos.ne' hω
    have hex : ∃ ω, (W 0 ω).1 = 0 ∧
        (-exactHessianMatrix (fun k : Fin 1 ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀)).PosDef := by
      by_contra hnone
      push Not at hnone
      have hae : ∀ᵐ ω ∂μ, (W 0 ω).1 ≠ 0 := by
        filter_upwards [hC3] with ω hωC3 h0
        exact hnone ω h0 (hωC3 1 le_rfl).1
      exact hmeas_pos (by simpa [ae_iff] using hae)
    obtain ⟨ω, hy0, hpd⟩ := hex
    have hs_eq : (fun k : Fin 1 ↦ tupleToObs (W k ω)) = fun _ ↦ tupleToObs (W 0 ω) := by
      funext k; rw [Fin.eq_zero k, Fin.val_zero]
    rw [hs_eq] at hpd
    exact not_posDef_neg_exactHessianMatrix_one_one_zero (tupleToObs (W 0 ω))
      (by simpa [tupleToObs_def] using hy0) (paramBeta θ₀) (paramGamma θ₀) hpd

/-- Omitted regularity condition **C5** (`main.tex:291`): the normalized penalty
$n^{-1} |P_n(\theta)|$ converges uniformly to $0$ on $\Theta$ as $n \to \infty$. -/
def VanishingNormalizedPenalty {p q : ℕ} (Θ : Set (ParamSpace p q))
    (penSeq : ℕ → (Fin p → ℝ) → (Fin q → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ, |penSeq n (paramBeta θ) (paramGamma θ)| / (n : ℝ) < ε

/-- LASSO satisfies `VanishingNormalizedPenalty` on any compact $\Theta$ whenever
$\lambda_{\beta,n}/n \to 0$ and $\lambda_{\gamma,n}/n \to 0$. -/
theorem vanishingNormalizedPenalty_lasso {p q : ℕ} {Θ : Set (ParamSpace p q)}
    (hΘ : IsCompact Θ) {lamβ lamγ : ℕ → ℝ}
    (hβ_nn : ∀ n, 0 ≤ lamβ n) (hγ_nn : ∀ n, 0 ≤ lamγ n)
    (hβ : Tendsto (fun n : ℕ ↦ lamβ n / (n : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun n : ℕ ↦ lamγ n / (n : ℝ)) atTop (𝓝 0)) :
    VanishingNormalizedPenalty Θ (fun n ↦ lassoPenalty (lamβ n) (lamγ n)) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hΘ.isBounded.subset_closedBall 0
  let C : ℝ := max R 0 * Real.sqrt ((p + q : ℕ) : ℝ) + 1
  have hC : 0 < C := by positivity
  have hβ' := (Metric.tendsto_atTop.mp hβ (ε / (2 * C)) (by positivity))
  have hγ' := (Metric.tendsto_atTop.mp hγ (ε / (2 * C)) (by positivity))
  filter_upwards [Filter.eventually_atTop.mpr hβ', Filter.eventually_atTop.mpr hγ',
    eventually_ge_atTop 1] with n hnβ hnγ hn1 θ hθ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖θ‖ ≤ max R 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hθ : ‖θ‖ ≤ R).trans
      (le_max_left R 0)
  have hpen_nn : 0 ≤ lassoPenalty (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) :=
    lassoPenalty_nonneg (hβ_nn n) (hγ_nn n) _ _
  have hpen_le := lassoPenalty_le_max_mul_sqrt_norm (lamγ := lamγ n) (hβ_nn n) θ
  have hmax_le : max (lamβ n) (lamγ n) / (n : ℝ) < ε / C := by
    have hb1 : lamβ n / (n : ℝ) < ε / (2 * C) := by
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, abs_of_nonneg (hβ_nn n)] at hnβ
      exact hnβ
    have hg1 : lamγ n / (n : ℝ) < ε / (2 * C) := by
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, abs_of_nonneg (hγ_nn n)] at hnγ
      exact hnγ
    rw [div_lt_iff₀ hn_pos] at hb1 hg1 ⊢
    have hsum : max (lamβ n) (lamγ n) ≤ lamβ n + lamγ n :=
      max_le (le_add_of_nonneg_right (hγ_nn n)) (le_add_of_nonneg_left (hβ_nn n))
    have hhalf : ε / (2 * C) * (n : ℝ) + ε / (2 * C) * (n : ℝ) = ε / C * (n : ℝ) := by
      field_simp [hC.ne']; ring
    linarith
  rw [abs_of_nonneg hpen_nn, div_lt_iff₀ hn_pos]
  have hmul1 : max (lamβ n) (lamγ n) * Real.sqrt ((p + q : ℕ) : ℝ) * ‖θ‖ ≤
      max (lamβ n) (lamγ n) * C := by
    calc max (lamβ n) (lamγ n) * Real.sqrt ((p + q : ℕ) : ℝ) * ‖θ‖
        ≤ max (lamβ n) (lamγ n) * Real.sqrt ((p + q : ℕ) : ℝ) * max R 0 :=
          mul_le_mul_of_nonneg_left hnorm
            (mul_nonneg (le_max_of_le_left (hβ_nn n)) (Real.sqrt_nonneg _))
      _ = max (lamβ n) (lamγ n) * (max R 0 * Real.sqrt ((p + q : ℕ) : ℝ)) := by ring
      _ ≤ max (lamβ n) (lamγ n) * C :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_of_le_left (hβ_nn n))
  have hmul2 : max (lamβ n) (lamγ n) < ε / C * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmax_le
  have hmul3 : max (lamβ n) (lamγ n) * C < ε * (n : ℝ) := by
    calc max (lamβ n) (lamγ n) * C
        < (ε / C * (n : ℝ)) * C := mul_lt_mul_of_pos_right hmul2 hC
      _ = ε * (n : ℝ) := by field_simp [hC.ne']
  linarith

/-- Ridge satisfies `VanishingNormalizedPenalty` on any compact $\Theta$ whenever
$\lambda_{\beta,n}/n \to 0$ and $\lambda_{\gamma,n}/n \to 0$. -/
theorem vanishingNormalizedPenalty_ridge {p q : ℕ} {Θ : Set (ParamSpace p q)}
    (hΘ : IsCompact Θ) {lamβ lamγ : ℕ → ℝ}
    (hβ_nn : ∀ n, 0 ≤ lamβ n) (hγ_nn : ∀ n, 0 ≤ lamγ n)
    (hβ : Tendsto (fun n : ℕ ↦ lamβ n / (n : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun n : ℕ ↦ lamγ n / (n : ℝ)) atTop (𝓝 0)) :
    VanishingNormalizedPenalty Θ (fun n ↦ ridgePenalty (lamβ n) (lamγ n)) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hΘ.isBounded.subset_closedBall 0
  let C : ℝ := (max R 0) ^ 2 + 1
  have hC : 0 < C := by positivity
  have hβ' := (Metric.tendsto_atTop.mp hβ (ε / (2 * C)) (by positivity))
  have hγ' := (Metric.tendsto_atTop.mp hγ (ε / (2 * C)) (by positivity))
  filter_upwards [Filter.eventually_atTop.mpr hβ', Filter.eventually_atTop.mpr hγ',
    eventually_ge_atTop 1] with n hnβ hnγ hn1 θ hθ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖θ‖ ≤ max R 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hθ : ‖θ‖ ≤ R).trans
      (le_max_left R 0)
  have hpen_nn : 0 ≤ ridgePenalty (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) :=
    ridgePenalty_nonneg (hβ_nn n) (hγ_nn n) _ _
  have hpen_le := ridgePenalty_le_max_mul_norm_sq (lamβ n) (lamγ n) θ
  have hmax_le : max (lamβ n) (lamγ n) / (n : ℝ) < ε / C := by
    have hb1 : lamβ n / (n : ℝ) < ε / (2 * C) := by
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, abs_of_nonneg (hβ_nn n)] at hnβ
      exact hnβ
    have hg1 : lamγ n / (n : ℝ) < ε / (2 * C) := by
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, abs_of_nonneg (hγ_nn n)] at hnγ
      exact hnγ
    rw [div_lt_iff₀ hn_pos] at hb1 hg1 ⊢
    have hsum : max (lamβ n) (lamγ n) ≤ lamβ n + lamγ n :=
      max_le (le_add_of_nonneg_right (hγ_nn n)) (le_add_of_nonneg_left (hβ_nn n))
    have hhalf : ε / (2 * C) * (n : ℝ) + ε / (2 * C) * (n : ℝ) = ε / C * (n : ℝ) := by
      field_simp [hC.ne']; ring
    linarith
  rw [abs_of_nonneg hpen_nn, div_lt_iff₀ hn_pos]
  have hmul1 : max (lamβ n) (lamγ n) * ‖θ‖ ^ 2 ≤ max (lamβ n) (lamγ n) * C := by
    refine mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left (hβ_nn n))
    have hsq : ‖θ‖ ^ 2 ≤ (max R 0) ^ 2 := by nlinarith [norm_nonneg θ]
    linarith
  have hmul2 : max (lamβ n) (lamγ n) < ε / C * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmax_le
  have hmul3 : max (lamβ n) (lamγ n) * C < ε * (n : ℝ) := by
    calc max (lamβ n) (lamγ n) * C
        < (ε / C * (n : ℝ)) * C := mul_lt_mul_of_pos_right hmul2 hC
      _ = ε * (n : ℝ) := by field_simp [hC.ne']
  linarith

/-- Elastic-Net satisfies `VanishingNormalizedPenalty` on any compact $\Theta$ whenever
$0 \le \alpha \le 1$, $\lambda_{\beta,n}/n \to 0$, and $\lambda_{\gamma,n}/n \to 0$. -/
theorem vanishingNormalizedPenalty_elasticNet {p q : ℕ} {Θ : Set (ParamSpace p q)}
    (hΘ : IsCompact Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {lamβ lamγ : ℕ → ℝ}
    (hβ_nn : ∀ n, 0 ≤ lamβ n) (hγ_nn : ∀ n, 0 ≤ lamγ n)
    (hβ : Tendsto (fun n : ℕ ↦ lamβ n / (n : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun n : ℕ ↦ lamγ n / (n : ℝ)) atTop (𝓝 0)) :
    VanishingNormalizedPenalty Θ (fun n ↦ elasticNetPenalty α (lamβ n) (lamγ n)) := by
  intro ε hε
  have hL := vanishingNormalizedPenalty_lasso hΘ (fun n ↦ mul_nonneg (hβ_nn n) hα0)
    (fun n ↦ mul_nonneg (hβ_nn n) hα0)
    (by simpa [mul_div_right_comm] using hβ.mul_const α)
    (by simpa [mul_div_right_comm] using hβ.mul_const α) (ε / 2) (by positivity)
  have h1α : 0 ≤ (1 - α) / 2 := by linarith
  have hR := vanishingNormalizedPenalty_ridge hΘ (fun n ↦ mul_nonneg (hγ_nn n) h1α)
    (fun n ↦ mul_nonneg (hγ_nn n) h1α)
    (by simpa [mul_div_right_comm] using hγ.mul_const ((1 - α) / 2))
    (by simpa [mul_div_right_comm] using hγ.mul_const ((1 - α) / 2)) (ε / 2) (by positivity)
  filter_upwards [hL, hR] with n hnL hnR θ hθ
  have hdec : elasticNetPenalty α (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) =
      lassoPenalty (lamβ n * α) (lamβ n * α) (paramBeta θ) (paramGamma θ) +
        ridgePenalty (lamγ n * ((1 - α) / 2)) (lamγ n * ((1 - α) / 2))
          (paramBeta θ) (paramGamma θ) := by
    simp only [elasticNetPenalty_def, lassoPenalty_def, ridgePenalty_def]; ring
  rw [hdec]
  have htri : |lassoPenalty (lamβ n * α) (lamβ n * α) (paramBeta θ) (paramGamma θ) +
      ridgePenalty (lamγ n * ((1 - α) / 2)) (lamγ n * ((1 - α) / 2))
        (paramBeta θ) (paramGamma θ)| / (n : ℝ) ≤
      |lassoPenalty (lamβ n * α) (lamβ n * α) (paramBeta θ) (paramGamma θ)| / (n : ℝ) +
      |ridgePenalty (lamγ n * ((1 - α) / 2)) (lamγ n * ((1 - α) / 2))
        (paramBeta θ) (paramGamma θ)| / (n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg n)
  linarith [hnL θ hθ, hnR θ hθ]

/-- Block-separable Elastic-Net satisfies `VanishingNormalizedPenalty` on any compact $\Theta$
whenever $0 \le \alpha \le 1$, $\lambda_{\beta,n}/n \to 0$, and $\lambda_{\gamma,n}/n \to 0$. -/
theorem vanishingNormalizedPenalty_sepElasticNet {p q : ℕ} {Θ : Set (ParamSpace p q)}
    (hΘ : IsCompact Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {lamβ lamγ : ℕ → ℝ}
    (hβ_nn : ∀ n, 0 ≤ lamβ n) (hγ_nn : ∀ n, 0 ≤ lamγ n)
    (hβ : Tendsto (fun n : ℕ ↦ lamβ n / (n : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun n : ℕ ↦ lamγ n / (n : ℝ)) atTop (𝓝 0)) :
    VanishingNormalizedPenalty Θ (fun n ↦ sepElasticNetPenalty α (lamβ n) (lamγ n)) := by
  intro ε hε
  have hL := vanishingNormalizedPenalty_lasso hΘ (fun n ↦ mul_nonneg (hβ_nn n) hα0)
    (fun n ↦ mul_nonneg (hγ_nn n) hα0)
    (by simpa [mul_div_right_comm] using hβ.mul_const α)
    (by simpa [mul_div_right_comm] using hγ.mul_const α) (ε / 2) (by positivity)
  have h1α : 0 ≤ (1 - α) / 2 := by linarith
  have hR := vanishingNormalizedPenalty_ridge hΘ (fun n ↦ mul_nonneg (hβ_nn n) h1α)
    (fun n ↦ mul_nonneg (hγ_nn n) h1α)
    (by simpa [mul_div_right_comm] using hβ.mul_const ((1 - α) / 2))
    (by simpa [mul_div_right_comm] using hγ.mul_const ((1 - α) / 2)) (ε / 2) (by positivity)
  filter_upwards [hL, hR] with n hnL hnR θ hθ
  have hdec : sepElasticNetPenalty α (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) =
      lassoPenalty (lamβ n * α) (lamγ n * α) (paramBeta θ) (paramGamma θ) +
        ridgePenalty (lamβ n * ((1 - α) / 2)) (lamγ n * ((1 - α) / 2))
          (paramBeta θ) (paramGamma θ) := by
    simp only [sepElasticNetPenalty_def, lassoPenalty_def, ridgePenalty_def,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hdec]
  have htri : |lassoPenalty (lamβ n * α) (lamγ n * α) (paramBeta θ) (paramGamma θ) +
      ridgePenalty (lamβ n * ((1 - α) / 2)) (lamγ n * ((1 - α) / 2))
        (paramBeta θ) (paramGamma θ)| / (n : ℝ) ≤
      |lassoPenalty (lamβ n * α) (lamγ n * α) (paramBeta θ) (paramGamma θ)| / (n : ℝ) +
      |ridgePenalty (lamβ n * ((1 - α) / 2)) (lamγ n * ((1 - α) / 2))
        (paramBeta θ) (paramGamma θ)| / (n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg n)
  linarith [hnL θ hθ, hnR θ hθ]

/-! ## Sufficient-Condition Consistency Under Explicit KL Identifiability -/

/-- Finite-sample existence of a penalized MLE inside `paramBox B G` under `ConditionC2` and any
continuous penalty. -/
theorem exists_penalizedMLE_on_paramBox {p q n : ℕ} (s : Fin n → Observation p q)
    {B : Set (Fin p → ℝ)} {G : Set (Fin q → ℝ)} {θ₀ : ParamSpace p q}
    (hC2 : ConditionC2 B G θ₀) {pen : (Fin p → ℝ) → (Fin q → ℝ) → ℝ}
    (hpen : Continuous fun θ : ParamSpace p q ↦ pen (paramBeta θ) (paramGamma θ)) :
    ∃ θHat ∈ paramBox B G, IsMaxOn (fun θ : ParamSpace p q ↦
      penalizedLogLikelihood s pen (paramBeta θ) (paramGamma θ)) (paramBox B G) θHat :=
  exists_penalizedMLE_on_compact s hpen (isCompact_paramBox hC2.1 hC2.2.1)
    ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩

/-- General M-estimator existence and strong consistency under **C1** (bounded covariates),
**C2** (compact $\mathcal{B} \times \mathcal{G}$), explicit global KL identifiability
(`IsKLIdentifiableOn`), and **C5** (`VanishingNormalizedPenalty`). Unlike Theorem 1
of `arXiv:2502.16574v1`—which omits `IsKLIdentifiableOn` and fails in both directions under
**C1–C5** alone—this lemma records the exact sufficient hypotheses under which penalized MLEs
converge almost surely to $\theta_0$. -/
theorem ae_tendsto_penalizedMLE_of_isKLIdentifiableOn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ}
    {W : ℕ → Ω → ObsTuple p q} {B : Set (Fin p → ℝ)} {G : Set (Fin q → ℝ)}
    {θ₀ : ParamSpace p q} {penSeq : ℕ → (Fin p → ℝ) → (Fin q → ℝ) → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ)
    (hident : ∀ k, IdentDistrib (W k) (W 0) μ μ)
    (hW0 : IsZIBerObservationLaw μ (W 0) θ₀)
    (hC1 : ConditionC1 μ (W 0))
    (hC2 : ConditionC2 B G θ₀)
    (hKL : IsKLIdentifiableOn (paramBox B G)
      (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀)
    (hpen_cont : ∀ n, Continuous fun θ : ParamSpace p q ↦
      penSeq n (paramBeta θ) (paramGamma θ))
    (hC5 : VanishingNormalizedPenalty (paramBox B G) penSeq)
    (θHat : ℕ → Ω → ParamSpace p q)
    (hMLE : ∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
      (fun θ ↦ penalizedLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (penSeq n) (paramBeta θ) (paramGamma θ)) (θHat n ω)) :
    (∀ n ω, ∃ θStar ∈ paramBox B G, IsEmpiricalMaximizerOn (paramBox B G)
      (fun θ ↦ penalizedLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (penSeq n) (paramBeta θ) (paramGamma θ)) θStar) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀)) := by
  let Θ := paramBox B G
  have hΘ : IsCompact Θ := isCompact_paramBox hC2.1 hC2.2.1
  obtain ⟨F, Gcov, hF, hGcov, hsupp⟩ := hC1.1
  obtain ⟨Bcov, _, hBcov⟩ := exists_coord_bound_of_ae_mem_compact hF hGcov hsupp
  have hW0_meas : Measurable (W 0) := (isZIBerObservationLaw_iff.mp hW0).1
  have hbin : ∀ᵐ ω ∂μ, ((W 0 ω).1 = 0 ∨ (W 0 ω).1 = 1) ∧
      (∀ i, |(W 0 ω).2.1 i| ≤ Bcov) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ Bcov) := by
    filter_upwards [ae_binary_of_isZIBerObservationLaw hW0, hBcov] with ω hy ⟨hx, hz⟩
    exact ⟨hy, hx, hz⟩
  have henv := integrable_obsLipEnvelope_of_binary_ae_bound Bcov hW0_meas hbin
  have hint := fun θ : ParamSpace p q ↦
    integrable_obsLogLikKernel_of_binary_ae_bound Bcov hW0_meas hbin θ
  have hunif := ae_uniform_tendsto_sampleAvgLogLik_of_iid Bcov hΘ hindep hident hW0_meas hbin
  let M : ℕ → Ω → ParamSpace p q → ℝ := fun n ω θ ↦
    sampleAvgCriterion (fun k ω' θ' ↦ obsLogLikKernel (W k ω') θ') n ω θ
  let η : ℕ → ℝ := fun n ↦
    2 * SupSet.sSup ((fun θ ↦ |penSeq n (paramBeta θ) (paramGamma θ)| / (n : ℝ)) '' Θ)
  have hΘ_ne : Θ.Nonempty := ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩
  have hη : Tendsto η atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hC5 (ε / 3) (by positivity))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hbdd : BddAbove ((fun θ ↦ |penSeq n (paramBeta θ) (paramGamma θ)| / (n : ℝ)) '' Θ) := by
      refine ⟨ε / 3, ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩
      exact (hN n hnN θ hθ).le
    have hsSup_le : SupSet.sSup ((fun θ ↦ |penSeq n (paramBeta θ) (paramGamma θ)| / (n : ℝ)) '' Θ) ≤
        ε / 3 := by
      refine csSup_le (hΘ_ne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact (hN n hnN θ hθ).le
    have hsSup_nn : 0 ≤ SupSet.sSup
        ((fun θ ↦ |penSeq n (paramBeta θ) (paramGamma θ)| / (n : ℝ)) '' Θ) := by
      obtain ⟨θ₁, hθ₁⟩ := hΘ_ne
      exact (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)).trans (le_csSup hbdd ⟨θ₁, hθ₁, rfl⟩)
    dsimp [η]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have happrox : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, M n ω θ₀ - η n ≤ M n ω (θHat n ω) :=
    Filter.Eventually.of_forall fun ω ↦ by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmax_n := (hMLE n ω).2 θ₀ hKL.1
      simp only [penalizedLogLikelihood_def, logLikelihood_def] at hmax_n
      have hM_eq : ∀ θ : ParamSpace p q, M n ω θ = (n : ℝ)⁻¹ *
          ∑ i : Fin n, obsLogLikelihood (paramBeta θ) (paramGamma θ)
            (tupleToObs (W i ω)) := fun θ ↦ by
        simp only [M, sampleAvgCriterion_def, obsLogLikKernel_def]
        rw [← Fin.sum_univ_eq_sum_range]
      have hbdd : BddAbove ((fun θ ↦ |penSeq n (paramBeta θ) (paramGamma θ)| / (n : ℝ)) '' Θ) :=
        (hΘ.image ((continuous_abs.comp (hpen_cont n)).div_const (n : ℝ))).bddAbove
      have hpen_bound : ∀ θ ∈ Θ,
          |penSeq n (paramBeta θ) (paramGamma θ) / (n : ℝ)| ≤ η n / 2 := fun θ hθ ↦ by
        rw [abs_div, Nat.abs_cast]
        have hle : |penSeq n (paramBeta θ) (paramGamma θ)| / (n : ℝ) ≤
            SupSet.sSup ((fun θ' ↦ |penSeq n (paramBeta θ') (paramGamma θ')| / (n : ℝ)) '' Θ) :=
          le_csSup hbdd ⟨θ, hθ, rfl⟩
        dsimp [η]; linarith
      have hmul := mul_le_mul_of_nonneg_left hmax_n (inv_nonneg.mpr hn_pos.le)
      rw [mul_sub, mul_sub, ← hM_eq θ₀, ← hM_eq (θHat n ω), inv_mul_eq_div, inv_mul_eq_div] at hmul
      have hb0 := (abs_le.mp (hpen_bound θ₀ hKL.1)).2
      have hb1 := (abs_le.mp (hpen_bound (θHat n ω) (hMLE n ω).1)).1
      have hhalf : η n / 2 + η n / 2 = η n := add_halves (η n)
      linarith
  refine ⟨fun n ω ↦ ?_, ?_⟩
  · obtain ⟨θStar, hθStar, hmax⟩ := exists_penalizedMLE_on_paramBox
      (fun k : Fin n ↦ tupleToObs (W k ω)) hC2 (hpen_cont n)
    exact ⟨θStar, hθStar, ⟨hθStar, hmax⟩⟩
  · exact ae_tendsto_of_ae_uniform_tendsto_of_approx_maximizer hΘ
      (continuous_expectedLogLik henv hint).continuousOn hKL hunif
      (Filter.Eventually.of_forall fun ω ↦ Filter.Eventually.of_forall fun n ↦ (hMLE n ω).1)
      (Filter.Eventually.of_forall fun _ ↦ hη) happrox

/-- Strong consistency of the LASSO penalized MLE under **C1**, **C2**, explicit KL
identifiability (`IsKLIdentifiableOn`), and $\lambda_{\beta,n}/n \to 0, \lambda_{\gamma,n}/n \to 0$.
-/
theorem ae_tendsto_lassoMLE_of_isKLIdentifiableOn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ}
    {W : ℕ → Ω → ObsTuple p q} {B : Set (Fin p → ℝ)} {G : Set (Fin q → ℝ)}
    {θ₀ : ParamSpace p q} {lamβ lamγ : ℕ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ)
    (hident : ∀ k, IdentDistrib (W k) (W 0) μ μ)
    (hW0 : IsZIBerObservationLaw μ (W 0) θ₀)
    (hC1 : ConditionC1 μ (W 0))
    (hC2 : ConditionC2 B G θ₀)
    (hKL : IsKLIdentifiableOn (paramBox B G)
      (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀)
    (hβ_nn : ∀ n, 0 ≤ lamβ n) (hγ_nn : ∀ n, 0 ≤ lamγ n)
    (hβ : Tendsto (fun n : ℕ ↦ lamβ n / (n : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun n : ℕ ↦ lamγ n / (n : ℝ)) atTop (𝓝 0))
    (θHat : ℕ → Ω → ParamSpace p q)
    (hMLE : ∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
      (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) (θHat n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀) :=
  (ae_tendsto_penalizedMLE_of_isKLIdentifiableOn hindep hident hW0 hC1 hC2 hKL
    (fun n ↦ continuous_lassoPenalty_paramSpace (lamβ n) (lamγ n))
    (vanishingNormalizedPenalty_lasso (isCompact_paramBox hC2.1 hC2.2.1) hβ_nn hγ_nn hβ hγ)
    θHat hMLE).2

end Papers.arxiv_2502_16574
