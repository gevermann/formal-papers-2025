module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19933.Defs

/-!
# Stochastic Inexact LMO with Momentum: General Time-Varying Bounds

Unrolled expected momentum deviation bound and general weighted convergence inequality for the
inexact Linear Minimization Oracle (LMO) algorithm with momentum under arbitrary time-varying
step sizes and momentum weights on general real Hilbert spaces, formalized under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2510.19933».momentum_error_time_varying_le`: unrolled expected momentum deviation
  bound for general time-varying schedules $\alpha_t \in [0, 1]$ and $\gamma_t \ge 0$.
* `Papers.«arxiv-2510.19933».stochastic_general_convergence_bound`: general weighted expected
  gradient-norm bound separating initial sub-optimality, squared step-size terms, and accumulated
  momentum lag.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* Lemma `\ref{lemma:aligned_momentum_error}` (Appendix B.4, lines 970–1026):
  `momentum_error_time_varying_le`.
* Lemma `\ref{thm:general_stochastic_bound}` (Appendix B.4, lines 1030–1073):
  `stochastic_general_convergence_bound`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Automatic measurability and integrability helpers -/

section IntegrabilityHelpers

private lemma integral_add3_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ : Ω → ℝ} (c : ℝ) (hf₁ : Integrable f₁ μ)
    (hf₂ : Integrable f₂ μ) :
    ∫ ω, (f₁ ω + f₂ ω + c) ∂μ = ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + c := by
  rw [integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (g := fun _ ↦ c) (hf₁.add hf₂)
    (integrable_const c), integral_add hf₁ hf₂, integral_const, probReal_univ, one_smul]

private lemma dualNorm_finset_sum_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q) (s : Finset ℕ) (φ : ℕ → E) :
    q (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, q (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hd.map_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri := isDualNormPair_add_le_right hd (φ a) (∑ i ∈ s, φ i)
    linarith

private lemma step_drift_dualNorm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E → ℝ} {L γ δ : ℝ} {f : E → ℝ} {g : E → E} {x mNext dHat : E}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hlmo : IsInexactLMO p mNext dHat δ) (hγ : 0 ≤ γ) :
    q (g x - g (x + γ • dHat)) ≤ L * γ * (1 + δ) := by
  have hp : p dHat ≤ 1 + δ := hlmo.norm_le hd
  have hdiff : x - (x + γ • dHat) = -(γ • dHat) := by abel
  calc q (g x - g (x + γ • dHat))
      ≤ L * p (x - (x + γ • dHat)) := (isGradientLipschitz_iff.1 hf).2.2 x (x + γ • dHat)
    _ = L * (γ * p dHat) := by
        rw [hdiff, hd.neg_left, hd.smul_left, abs_of_nonneg hγ]
    _ ≤ L * (γ * (1 + δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hγ) hf.nonneg
    _ = L * γ * (1 + δ) := by ring

private lemma stronglyMeasurable_momentum_upTo
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {g : E → E} {x gStoch m : ℕ → Ω → E}
    {α : ℕ → ℝ} {σ : ℝ} {T : ℕ}
    (hg_cont : Continuous g) (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hm0 : m 0 = gStoch 0)
    (hm : ∀ t < T, ∀ ω, m (t + 1) ω = (1 - α t) • m t ω + α t • gStoch t ω) :
    ∀ k ≤ T, StronglyMeasurable (m k) := by
  have hg_sm : ∀ k, StronglyMeasurable (fun ω ↦ g (x k ω)) := fun k ↦
    hg_cont.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k))
  have hgStoch_sm : ∀ k, StronglyMeasurable (gStoch k) := fun k ↦ by
    have hnoise := ((isStochasticGradientOracle_iff.1 horacle).2.1 k).mono (ℱ.le (k + 1))
    rw [show gStoch k = fun ω ↦ (gStoch k ω - g (x k ω)) + g (x k ω) by ext ω; abel]
    exact hnoise.add (hg_sm k)
  intro k hk
  induction k with
  | zero =>
    rw [hm0]
    exact hgStoch_sm 0
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    rw [show m (k + 1) = fun ω ↦ (1 - α k) • m k ω + α k • gStoch k ω from funext (hm k hkT)]
    exact ((ih hkT.le).const_smul (1 - α k)).add ((hgStoch_sm k).const_smul (α k))

private lemma integrable_dualNorm_momentum_error_upTo
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {α γ δ : ℕ → ℝ} {T : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hm0 : m 0 = gStoch 0)
    (hm : ∀ t < T, ∀ ω, m (t + 1) ω = (1 - α t) • m t ω + α t • gStoch t ω)
    (hlmo : ∀ t < T, ∀ ω, IsInexactLMO p (m (t + 1) ω) (dHat t ω) (δ t))
    (hx : ∀ t < T, ∀ ω, x (t + 1) ω = x t ω + γ t • dHat t ω)
    (hγ : ∀ t < T, 0 ≤ γ t) :
    ∀ k < T, Integrable (fun ω ↦ q (m (k + 1) ω - g (x k ω))) μ := by
  have hq_cont : Continuous q := isDualNormPair_continuous_right_of_le_norm hd hρ hcompat
  have hm_sm := stronglyMeasurable_momentum_upTo hg_cont hx_adapt horacle hm0 hm
  have hg_sm : ∀ k, StronglyMeasurable (fun ω ↦ g (x k ω)) := fun k ↦
    hg_cont.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k))
  have hnoise_int : ∀ k, Integrable (fun ω ↦ ‖gStoch k ω - g (x k ω)‖) μ := fun k ↦
    (((isStochasticGradientOracle_iff.1 horacle).2.2.1 k).integrable one_le_two).norm
  intro k hk
  induction k with
  | zero =>
    have hsm : StronglyMeasurable (fun ω ↦ q (m 1 ω - g (x 0 ω))) :=
      hq_cont.comp_stronglyMeasurable ((hm_sm 1 hk).sub (hg_sm 0))
    refine ((hnoise_int 0).const_mul ρ).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hd.nonneg_right _)]
    have hm1 : m 1 ω - g (x 0 ω) = gStoch 0 ω - g (x 0 ω) := by
      have hm0ω : m 0 ω = gStoch 0 ω := congr_fun hm0 ω
      rw [hm 0 hk ω, hm0ω]
      module
    rw [hm1]
    exact hcompat _
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_lt hk
    have hsm : StronglyMeasurable (fun ω ↦ q (m (k + 2) ω - g (x (k + 1) ω))) :=
      hq_cont.comp_stronglyMeasurable ((hm_sm (k + 2) hk).sub (hg_sm (k + 1)))
    let dom : Ω → ℝ := fun ω ↦
      |1 - α (k + 1)| * q (m (k + 1) ω - g (x k ω)) +
        |α (k + 1)| * (ρ * ‖gStoch (k + 1) ω - g (x (k + 1) ω)‖) +
        |1 - α (k + 1)| * (L * γ k * (1 + δ k))
    have hdom_int : Integrable dom μ :=
      (((ih hkT).const_mul |1 - α (k + 1)|).add
        (((hnoise_int (k + 1)).const_mul ρ).const_mul |α (k + 1)|)).add
        (integrable_const _)
    refine hdom_int.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hd.nonneg_right _)]
    have hdecomp : m (k + 2) ω - g (x (k + 1) ω) =
        (1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)) +
          α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)) +
          (1 - α (k + 1)) • (g (x k ω) - g (x (k + 1) ω)) := by
      rw [hm (k + 1) hk ω]
      module
    have htri1 := isDualNormPair_add_le_right hd
      ((1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)) +
        α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)))
      ((1 - α (k + 1)) • (g (x k ω) - g (x (k + 1) ω)))
    have htri2 := isDualNormPair_add_le_right hd
      ((1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)))
      (α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)))
    rw [hd.smul_right] at htri1
    rw [hd.smul_right, hd.smul_right] at htri2
    have hnoise_le : |α (k + 1)| * q (gStoch (k + 1) ω - g (x (k + 1) ω)) ≤
        |α (k + 1)| * (ρ * ‖gStoch (k + 1) ω - g (x (k + 1) ω)‖) :=
      mul_le_mul_of_nonneg_left (hcompat _) (abs_nonneg _)
    have hdr_le : |1 - α (k + 1)| * q (g (x k ω) - g (x (k + 1) ω)) ≤
        |1 - α (k + 1)| * (L * γ k * (1 + δ k)) := by
      rw [hx k hkT ω]
      exact mul_le_mul_of_nonneg_left
        (step_drift_dualNorm_le (x := x k ω) hd hf (hlmo k hkT ω) (hγ k hkT)) (abs_nonneg _)
    rw [hdecomp]
    dsimp only [dom]
    linarith

private lemma exists_primal_dist_bound_upTo
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E → ℝ} {x m dHat : ℕ → Ω → E} {x₀ : E} {γ δ : ℕ → ℝ} {T : ℕ}
    (hd : TauCeti.IsDualNormPair p q)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hlmo : ∀ t < T, ∀ ω, IsInexactLMO p (m (t + 1) ω) (dHat t ω) (δ t))
    (hx : ∀ t < T, ∀ ω, x (t + 1) ω = x t ω + γ t • dHat t ω)
    (hγ : ∀ t < T, 0 ≤ γ t) :
    ∀ k ≤ T, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, p (x k ω - x₀) ≤ R := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun ω ↦ ?_⟩
    rw [hx0 ω, sub_self, hd.map_zero_left]
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    obtain ⟨R, hR0, hR⟩ := ih hkT.le
    refine ⟨R + γ k * (1 + max (0 : ℝ) (δ k)),
      add_nonneg hR0 (mul_nonneg (hγ k hkT) (add_nonneg zero_le_one (le_max_left _ _))),
      fun ω ↦ ?_⟩
    have h1 : x (k + 1) ω - x₀ = (x k ω - x₀) + γ k • dHat k ω := by
      rw [hx k hkT ω]; abel
    rw [h1]
    calc p ((x k ω - x₀) + γ k • dHat k ω)
        ≤ p (x k ω - x₀) + p (γ k • dHat k ω) := isDualNormPair_add_le_left hd _ _
      _ = p (x k ω - x₀) + γ k * p (dHat k ω) := by
          rw [hd.smul_left, abs_of_nonneg (hγ k hkT)]
      _ ≤ R + γ k * (1 + δ k) :=
          add_le_add (hR ω) (mul_le_mul_of_nonneg_left ((hlmo k hkT ω).norm_le hd) (hγ k hkT))
      _ ≤ R + γ k * (1 + max (0 : ℝ) (δ k)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (add_le_add_right (le_max_right (0 : ℝ) (δ k)) 1) (hγ k hkT)) R

private lemma integrable_dualNorm_grad_upTo
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ : ℝ} {f : E → ℝ} {g : E → E}
    {x m dHat : ℕ → Ω → E} {x₀ : E} {γ δ : ℕ → ℝ} {T : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hx_adapt : StronglyAdapted ℱ x)
    (hlmo : ∀ t < T, ∀ ω, IsInexactLMO p (m (t + 1) ω) (dHat t ω) (δ t))
    (hx : ∀ t < T, ∀ ω, x (t + 1) ω = x t ω + γ t • dHat t ω)
    (hγ : ∀ t < T, 0 ≤ γ t) {k : ℕ} (hk : k ≤ T) :
    Integrable (fun ω ↦ q (g (x k ω))) μ := by
  have hq_cont : Continuous q := isDualNormPair_continuous_right_of_le_norm hd hρ hcompat
  have hsm : StronglyMeasurable (fun ω ↦ q (g (x k ω))) :=
    hq_cont.comp_stronglyMeasurable (hg_cont.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k)))
  obtain ⟨R, _, hR⟩ := exists_primal_dist_bound_upTo hd hx0 hlmo hx hγ k hk
  refine (integrable_const (L * R + q (g x₀))).mono' hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hd.nonneg_right _)]
  have htri := isDualNormPair_add_le_right hd (g (x k ω) - g x₀) (g x₀)
  rw [sub_add_cancel] at htri
  have hlip : q (g (x k ω) - g x₀) ≤ L * R :=
    ((isGradientLipschitz_iff.1 hf).2.2 (x k ω) x₀).trans
      (mul_le_mul_of_nonneg_left (hR ω) hf.nonneg)
  linarith

private lemma integrable_obj_upTo
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    {x m dHat : ℕ → Ω → E} {x₀ : E} {γ δ : ℕ → ℝ} {T : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hx_adapt : StronglyAdapted ℱ x)
    (hlmo : ∀ t < T, ∀ ω, IsInexactLMO p (m (t + 1) ω) (dHat t ω) (δ t))
    (hx : ∀ t < T, ∀ ω, x (t + 1) ω = x t ω + γ t • dHat t ω)
    (hγ : ∀ t < T, 0 ≤ γ t) {k : ℕ} (hk : k ≤ T) :
    Integrable (fun ω ↦ f (x k ω)) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ f (x k ω)) :=
    hf.continuous.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k))
  obtain ⟨R, hR0, hR⟩ := exists_primal_dist_bound_upTo hd hx0 hlmo hx hγ k hk
  let M : ℝ := |f x₀| + (L * R + q (g x₀)) * R + (L / 2) * R ^ 2
  refine (integrable_const M).mono' hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hL : 0 ≤ L := hf.nonneg
  have hp_le : p (x k ω - x₀) ≤ R := hR ω
  have hp_nn : 0 ≤ p (x k ω - x₀) := hd.nonneg_left _
  have hp_sq : p (x k ω - x₀) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hp_le
  have hup := hf.descent_le hd x₀ (x k ω)
  have hin1 : ⟪g x₀, x k ω - x₀⟫_ℝ ≤ q (g x₀) * R :=
    (hd.symm.inner_le _ _).trans (mul_le_mul_of_nonneg_left hp_le (hd.nonneg_right _))
  have hlow := hf.descent_le hd (x k ω) x₀
  have hp_symm : p (x₀ - x k ω) = p (x k ω - x₀) := by rw [← neg_sub, hd.neg_left]
  rw [hp_symm] at hlow
  have hq_gx : q (g (x k ω)) ≤ L * R + q (g x₀) := by
    have htri := isDualNormPair_add_le_right hd (g (x k ω) - g x₀) (g x₀)
    rw [sub_add_cancel] at htri
    have hlip := ((isGradientLipschitz_iff.1 hf).2.2 (x k ω) x₀).trans
      (mul_le_mul_of_nonneg_left hp_le hL)
    linarith
  have hin2 : ⟪g (x k ω), x₀ - x k ω⟫_ℝ ≤ (L * R + q (g x₀)) * R := by
    calc ⟪g (x k ω), x₀ - x k ω⟫_ℝ
        ≤ q (g (x k ω)) * p (x₀ - x k ω) := hd.symm.inner_le _ _
      _ = q (g (x k ω)) * p (x k ω - x₀) := by rw [hp_symm]
      _ ≤ (L * R + q (g x₀)) * R :=
          mul_le_mul hq_gx hp_le hp_nn (add_nonneg (mul_nonneg hL hR0) (hd.nonneg_right (g x₀)))
  have hquad : (L / 2) * p (x k ω - x₀) ^ 2 ≤ (L / 2) * R ^ 2 :=
    mul_le_mul_of_nonneg_left hp_sq (by positivity)
  have habs_fx0 : -|f x₀| ≤ f x₀ ∧ f x₀ ≤ |f x₀| := abs_le.1 le_rfl
  dsimp only [M]
  constructor <;> nlinarith

private lemma integrable_dualNorm_next_momentum_error_upTo
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {α γ δ : ℕ → ℝ} {T : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hm0 : m 0 = gStoch 0)
    (hm : ∀ t < T, ∀ ω, m (t + 1) ω = (1 - α t) • m t ω + α t • gStoch t ω)
    (hlmo : ∀ t < T, ∀ ω, IsInexactLMO p (m (t + 1) ω) (dHat t ω) (δ t))
    (hx : ∀ t < T, ∀ ω, x (t + 1) ω = x t ω + γ t • dHat t ω)
    (hγ : ∀ t < T, 0 ≤ γ t) {k : ℕ} (hk : k < T) :
    Integrable (fun ω ↦ q (g (x (k + 1) ω) - m (k + 1) ω)) μ := by
  have hq_cont : Continuous q := isDualNormPair_continuous_right_of_le_norm hd hρ hcompat
  have hm_sm := stronglyMeasurable_momentum_upTo hg_cont hx_adapt horacle hm0 hm (k + 1) hk
  have hg_sm : StronglyMeasurable (fun ω ↦ g (x (k + 1) ω)) :=
    hg_cont.comp_stronglyMeasurable ((hx_adapt (k + 1)).mono (ℱ.le (k + 1)))
  have hsm : StronglyMeasurable (fun ω ↦ q (g (x (k + 1) ω) - m (k + 1) ω)) :=
    hq_cont.comp_stronglyMeasurable (hg_sm.sub hm_sm)
  have hpre := integrable_dualNorm_momentum_error_upTo hd hρ hcompat hf hg_cont hx_adapt horacle
    hm0 hm hlmo hx hγ k hk
  refine (hpre.add (integrable_const (L * γ k * (1 + δ k)))).mono' hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hd.nonneg_right _)]
  have htri := isDualNormPair_add_le_right hd (g (x (k + 1) ω) - g (x k ω))
    (g (x k ω) - m (k + 1) ω)
  rw [sub_add_sub_cancel, isDualNormPair_sub_comm_right hd (g (x k ω)) (m (k + 1) ω),
    isDualNormPair_sub_comm_right hd (g (x (k + 1) ω)) (g (x k ω))] at htri
  have hdr : q (g (x k ω) - g (x (k + 1) ω)) ≤ L * γ k * (1 + δ k) := by
    rw [hx k hk ω]
    exact step_drift_dualNorm_le (x := x k ω) hd hf (hlmo k hk ω) (hγ k hk)
  dsimp only [Pi.add_apply]
  linarith

end IntegrabilityHelpers

/-! ### Unrolled time-varying momentum error and general convergence bound -/

section TimeVaryingCore

/-- **Momentum error bound for time-varying parameters**: unrolling the momentum recursion
`m (t + 1) = (1 - α t) • m t + α t • gStoch t` from `0` to `T - 1` (`1 ≤ T`) with `m 0 = gStoch 0`
separates the expected dual-norm deviation `E[q (m T - g (x (T - 1)))]` into an exponentially
decayed initial-noise term, a martingale-difference accumulated-noise term, and an accumulated
gradient-drift term. -/
theorem momentum_error_time_varying_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {α γ δ : ℕ → ℝ} {T : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hT : 1 ≤ T) (hm0 : m 0 = gStoch 0)
    (hα : ∀ t < T, α t ∈ Set.Icc (0 : ℝ) 1) (hγ : ∀ t < T, 0 ≤ γ t)
    (hm : ∀ t < T, ∀ ω, m (t + 1) ω = (1 - α t) • m t ω + α t • gStoch t ω)
    (hlmo : ∀ t < T, ∀ ω, IsInexactLMO p (m (t + 1) ω) (dHat t ω) (δ t))
    (hx : ∀ t < T, ∀ ω, x (t + 1) ω = x t ω + γ t • dHat t ω) :
    ∫ ω, q (m T ω - g (x (T - 1) ω)) ∂μ ≤
      (∏ t ∈ Finset.range T, (1 - α t)) * (ρ * σ) +
        Real.sqrt (∑ t ∈ Finset.range T,
          α t ^ 2 * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)) * (ρ * σ) +
        L * ∑ t ∈ Finset.range T,
          γ t * (1 + δ t) * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) := by
  have hTm : T - 1 + 1 = T := Nat.sub_add_cancel hT
  have hTm_lt : T - 1 < T := Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hT) Nat.zero_lt_one
  have hm_int : Integrable (fun ω ↦ q (m T ω - g (x (T - 1) ω))) μ := by
    have h := integrable_dualNorm_momentum_error_upTo hd hρ.le hcompat hf hg_cont hx_adapt horacle
      hm0 hm hlmo hx hγ (T - 1) hTm_lt
    simpa only [hTm] using h
  have h1α_nn : ∀ t < T, 0 ≤ 1 - α t := fun t ht ↦ sub_nonneg.2 (hα t ht).2
  have h1α_le1 : ∀ t < T, 1 - α t ≤ 1 := fun t ht ↦ by linarith [(hα t ht).1]
  have hprod_nn : ∀ s : Finset ℕ, (∀ τ ∈ s, τ < T) → 0 ≤ ∏ τ ∈ s, (1 - α τ) :=
    fun s hs ↦ Finset.prod_nonneg fun τ hτ ↦ h1α_nn τ (hs τ hτ)
  have hprod_le1 : ∀ s : Finset ℕ, (∀ τ ∈ s, τ < T) → ∏ τ ∈ s, (1 - α τ) ≤ 1 := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := h1α_le1 a (hs a (Finset.mem_insert_self a s))
      have h2 := ih fun τ hτ ↦ hs τ (Finset.mem_insert_of_mem hτ)
      have hnn := Finset.prod_nonneg fun τ hτ ↦ h1α_nn τ (hs τ (Finset.mem_insert_of_mem hτ))
      nlinarith
  let c : ℕ → ℝ := fun t ↦ (∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)) * α t
  let V : Ω → E := fun ω ↦ ∑ t ∈ Finset.range T, c t • (gStoch t ω - g (x t ω))
  let driftBound : ℝ :=
    L * ∑ t ∈ Finset.range T, γ t * (1 + δ t) * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)
  have hq_cont : Continuous q := isDualNormPair_continuous_right_of_le_norm hd hρ.le hcompat
  have hξ_L2 : ∀ t, MemLp (fun ω ↦ gStoch t ω - g (x t ω)) 2 μ :=
    (isStochasticGradientOracle_iff.1 horacle).2.2.1
  have hξ_sm : ∀ t, StronglyMeasurable (fun ω ↦ gStoch t ω - g (x t ω)) := fun t ↦
    ((isStochasticGradientOracle_iff.1 horacle).2.1 t).mono (ℱ.le (t + 1))
  have hq0_int : Integrable (fun ω ↦ q (gStoch 0 ω - g (x 0 ω))) μ := by
    refine ((((hξ_L2 0).integrable one_le_two).norm).const_mul ρ).mono'
      (hq_cont.comp_stronglyMeasurable (hξ_sm 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hd.nonneg_right _)]
    exact hcompat _
  have hV_L2 : MemLp V 2 μ := by
    have hV_eq : V = MeasureTheory.weightedNoiseSum (fun t _ ↦ c t)
        (fun t ω ↦ gStoch t ω - g (x t ω)) T := by
      ext ω
      dsimp only [V]
      exact (MeasureTheory.weightedNoiseSum_def (fun t _ ↦ c t)
        (fun t ω ↦ gStoch t ω - g (x t ω)) T ω).symm
    rw [hV_eq]
    exact MeasureTheory.memLp_weightedNoiseSum (fun t ↦ (hξ_L2 t).const_smul (c t)) T
  have hqV_int : Integrable (fun ω ↦ q (V ω)) μ := by
    refine (((hV_L2.integrable one_le_two).norm).const_mul ρ).mono'
      (hq_cont.comp_aestronglyMeasurable hV_L2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hd.nonneg_right _)]
    exact hcompat _
  let rhs : Ω → ℝ := fun ω ↦
    (∏ t ∈ Finset.range T, (1 - α t)) * q (gStoch 0 ω - g (x 0 ω)) + q (V ω) + driftBound
  have hrhs_int : Integrable rhs μ :=
    ((hq0_int.const_mul _).add hqV_int).add (integrable_const _)
  have hpt : ∀ ω, q (m T ω - g (x (T - 1) ω)) ≤ rhs ω := fun ω ↦ by
    let mExt : ℕ → E := fun k ↦ Nat.recOn k (m 0 ω) fun t cur ↦
      (1 - α t) • cur + α t • gStoch t ω
    have hmExt_eq : ∀ k ≤ T, mExt k = m k ω := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkT : k < T := Nat.lt_of_succ_le hk
        change (1 - α k) • mExt k + α k • gStoch k ω = m (k + 1) ω
        rw [ih hkT.le, hm k hkT ω]
    have hunroll := momentum_error_unroll mExt (fun t ↦ gStoch t ω) (fun t ↦ g (x t ω)) α
      (fun _ ↦ rfl) (T - 1)
    rw [hTm, hmExt_eq T le_rfl] at hunroll
    have hm0ω : mExt 0 = gStoch 0 ω := congr_fun hm0 ω
    rw [hm0ω] at hunroll
    have htri1 := isDualNormPair_add_le_right hd
      ((∏ t ∈ Finset.range T, (1 - α t)) • (gStoch 0 ω - g (x 0 ω)) + V ω)
      (∑ i ∈ Finset.Ico 1 T,
        (∏ j ∈ Finset.Ico i T, (1 - α j)) • (g (x (i - 1) ω) - g (x i ω)))
    have htri2 := isDualNormPair_add_le_right hd
      ((∏ t ∈ Finset.range T, (1 - α t)) • (gStoch 0 ω - g (x 0 ω))) (V ω)
    rw [hd.smul_right,
      abs_of_nonneg (hprod_nn (Finset.range T) fun τ hτ ↦ Finset.mem_range.1 hτ)] at htri2
    have hdrift_pt : q (∑ i ∈ Finset.Ico 1 T,
        (∏ j ∈ Finset.Ico i T, (1 - α j)) • (g (x (i - 1) ω) - g (x i ω))) ≤ driftBound := by
      refine (dualNorm_finset_sum_le hd _ _).trans ?_
      have hterm : ∑ i ∈ Finset.Ico 1 T,
            q ((∏ j ∈ Finset.Ico i T, (1 - α j)) • (g (x (i - 1) ω) - g (x i ω))) ≤
          L * ∑ t ∈ Finset.range (T - 1),
            γ t * (1 + δ t) * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) := by
        rw [Finset.mul_sum]
        have hreindex : ∑ t ∈ Finset.range (T - 1),
              L * (γ t * (1 + δ t) * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)) =
            ∑ i ∈ Finset.Ico 1 T,
              L * (γ (i - 1) * (1 + δ (i - 1)) * ∏ τ ∈ Finset.Ico i T, (1 - α τ)) := by
          refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_Ico]
            have ht' := Finset.mem_range.1 ht
            omega
          · intro _ _ _ _ h
            omega
          · intro i hi
            rw [Finset.mem_Ico] at hi
            exact ⟨i - 1, Finset.mem_range.2 (by omega), by omega⟩
          · intro t _
            simp
        rw [hreindex]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
        have hiT : i < T := (Finset.mem_Ico.1 hi).2
        have him_lt : i - 1 < T := by omega
        have hprod_i_nn : 0 ≤ ∏ τ ∈ Finset.Ico i T, (1 - α τ) :=
          hprod_nn (Finset.Ico i T) fun τ hτ ↦ (Finset.mem_Ico.1 hτ).2
        rw [hd.smul_right, abs_of_nonneg hprod_i_nn]
        have hxi : x i ω = x (i - 1) ω + γ (i - 1) • dHat (i - 1) ω := by
          simpa [Nat.sub_add_cancel hi1] using hx (i - 1) him_lt ω
        rw [hxi]
        have hdr := step_drift_dualNorm_le (x := x (i - 1) ω) hd hf
          (hlmo (i - 1) him_lt ω) (hγ (i - 1) him_lt)
        calc (∏ j ∈ Finset.Ico i T, (1 - α j)) *
              q (g (x (i - 1) ω) - g (x (i - 1) ω + γ (i - 1) • dHat (i - 1) ω))
            ≤ (∏ j ∈ Finset.Ico i T, (1 - α j)) * (L * γ (i - 1) * (1 + δ (i - 1))) :=
              mul_le_mul_of_nonneg_left hdr hprod_i_nn
          _ = L * (γ (i - 1) * (1 + δ (i - 1)) * ∏ τ ∈ Finset.Ico i T, (1 - α τ)) := by ring
      have hextend : ∑ t ∈ Finset.range (T - 1),
            γ t * (1 + δ t) * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) ≤
          ∑ t ∈ Finset.range T,
            γ t * (1 + δ t) * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le T 1)) fun t ht _ ↦ ?_
        have htT : t < T := Finset.mem_range.1 ht
        have h1δ_nn : 0 ≤ 1 + δ t := by linarith [(hlmo t htT ω).nonneg]
        exact mul_nonneg (mul_nonneg (hγ t htT) h1δ_nn)
          (hprod_nn _ fun τ hτ ↦ (Finset.mem_Ico.1 hτ).2)
      exact hterm.trans (mul_le_mul_of_nonneg_left hextend hf.nonneg)
    rw [hunroll]
    dsimp only [rhs]
    linarith
  have hint_le : ∫ ω, q (m T ω - g (x (T - 1) ω)) ∂μ ≤ ∫ ω, rhs ω ∂μ :=
    integral_mono hm_int hrhs_int hpt
  have hrhs_eq : ∫ ω, rhs ω ∂μ =
      (∏ t ∈ Finset.range T, (1 - α t)) * ∫ ω, q (gStoch 0 ω - g (x 0 ω)) ∂μ +
        ∫ ω, q (V ω) ∂μ + driftBound := by
    dsimp only [rhs]
    rw [integral_add3_const driftBound (hq0_int.const_mul _) hqV_int, integral_const_mul]
  have hinit_le : (∏ t ∈ Finset.range T, (1 - α t)) * ∫ ω, q (gStoch 0 ω - g (x 0 ω)) ∂μ ≤
      (∏ t ∈ Finset.range T, (1 - α t)) * (ρ * σ) :=
    mul_le_mul_of_nonneg_left (horacle.integral_dualNorm_le hd hρ.le hcompat 0)
      (hprod_nn (Finset.range T) fun τ hτ ↦ Finset.mem_range.1 hτ)
  have hnoise_le : ∫ ω, q (V ω) ∂μ ≤
      Real.sqrt (∑ t ∈ Finset.range T,
        α t ^ 2 * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)) * (ρ * σ) := by
    have hv := horacle.integral_dualNorm_sum_smul_le hd hρ.le hcompat c T
    have hsum_le : ∑ t ∈ Finset.range T, c t ^ 2 ≤
        ∑ t ∈ Finset.range T, α t ^ 2 * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hP_nn : 0 ≤ ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) :=
        hprod_nn _ fun τ hτ ↦ (Finset.mem_Ico.1 hτ).2
      have hP_le1 : ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) ≤ 1 :=
        hprod_le1 _ fun τ hτ ↦ (Finset.mem_Ico.1 hτ).2
      have hP_sq : (∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)) ^ 2 ≤
          ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ) := by nlinarith
      dsimp only [c]
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left hP_sq (sq_nonneg (α t))
    calc ∫ ω, q (V ω) ∂μ
        ≤ ρ * σ * Real.sqrt (∑ t ∈ Finset.range T, c t ^ 2) := hv
      _ ≤ ρ * σ * Real.sqrt (∑ t ∈ Finset.range T,
            α t ^ 2 * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le)
            (mul_nonneg hρ.le horacle.nonneg)
      _ = Real.sqrt (∑ t ∈ Finset.range T,
            α t ^ 2 * ∏ τ ∈ Finset.Ico (t + 1) T, (1 - α τ)) * (ρ * σ) := mul_comm _ _
  linarith

/-- **General convergence bound** for the stochastic inexact LMO algorithm with arbitrary
time-varying step sizes `0 ≤ γ k`, momentum weights `α k`, and inexactness levels `δ k ≤ 1`. -/
theorem stochastic_general_convergence_bound
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ fStar : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {x₀ : E} {α γ δ : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hfStar : ∀ z, fStar ≤ f z) (hm0 : m 0 = gStoch 0)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hγ : ∀ k < K, 0 ≤ γ k) (hδ : ∀ k < K, δ k ≤ 1)
    (hm : ∀ k < K, ∀ ω, m (k + 1) ω = (1 - α k) • m k ω + α k • gStoch k ω)
    (hlmo : ∀ k < K, ∀ ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k))
    (hx : ∀ k < K, ∀ ω, x (k + 1) ω = x k ω + γ k • dHat k ω) :
    ∑ k ∈ Finset.range K, γ k * (1 - δ k) * ∫ ω, q (g (x (k + 1) ω)) ∂μ ≤
      (f x₀ - fStar) +
        (3 * L / 2) * ∑ k ∈ Finset.range K, γ k ^ 2 * (1 + δ k) ^ 2 +
        2 * L * ∑ k ∈ Finset.range K, γ k ^ 2 * (1 + δ k) +
        2 * ∑ k ∈ Finset.range K, γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ := by
  let xExt : ℕ → Ω → E := fun k ω ↦
    if k ≤ K then x k ω else x K ω
  have hxExt_eq : ∀ k ≤ K, ∀ ω, xExt k ω = x k ω := fun k hk ω ↦ by simp [xExt, hk]
  have hx_adapt : StronglyAdapted ℱ xExt := by
    intro k
    induction k with
    | zero =>
      rw [show xExt 0 = fun _ ↦ x₀ by ext ω; simp [xExt, hx0 ω]]
      exact stronglyMeasurable_const
    | succ k ih =>
      by_cases hk : k + 1 ≤ K
      · have hkT : k < K := Nat.lt_of_succ_le hk
        have hstep : xExt (k + 1) = fun ω ↦ xExt k ω + γ k • dHat k ω := by
          ext ω
          rw [hxExt_eq (k + 1) hk ω, hxExt_eq k hkT.le ω, hx k hkT ω]
        rw [hstep]
        exact (ih.mono (ℱ.mono (Nat.le_succ k))).add ((hdHat_sm k).const_smul (γ k))
      · have h_eq : xExt (k + 1) = xExt k := by
          ext ω
          simp only [xExt, hk, ↓reduceIte]
          split_ifs with hk'
          · have : k = K := by omega
            rw [this]
          · rfl
        rw [h_eq]
        exact ih.mono (ℱ.mono (Nat.le_succ k))
  have horacle_ext : IsStochasticGradientOracle μ ℱ g xExt
      (fun k ω ↦ g (xExt k ω) + (gStoch k ω - g (x k ω))) σ := by
    rw [isStochasticGradientOracle_iff] at horacle ⊢
    simpa only [add_sub_cancel_left] using horacle
  have hstep_int : ∀ k ∈ Finset.range K,
      γ k * (1 - δ k) * ∫ ω, q (g (x (k + 1) ω)) ∂μ ≤
        (∫ ω, f (x k ω) ∂μ - ∫ ω, f (x (k + 1) ω) ∂μ) +
          (3 * L / 2) * (γ k ^ 2 * (1 + δ k) ^ 2) +
          2 * L * (γ k ^ 2 * (1 + δ k)) +
          2 * (γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ) := by
    intro k hk
    have hkK : k < K := Finset.mem_range.1 hk
    have hgrad_int : Integrable (fun ω ↦ q (g (x (k + 1) ω))) μ := by
      have h := integrable_dualNorm_grad_upTo (μ := μ) hd hρ.le hcompat hf hg_cont
        (fun ω ↦ by rw [hxExt_eq 0 (Nat.zero_le K) ω, hx0 ω]) hx_adapt
        hlmo (fun t ht ω ↦ by rw [hxExt_eq (t + 1) ht ω, hxExt_eq t ht.le ω, hx t ht ω])
        hγ (k := k + 1) hkK
      simpa only [hxExt_eq (k + 1) hkK] using h
    have hfk_int : Integrable (fun ω ↦ f (x k ω)) μ := by
      have h := integrable_obj_upTo (μ := μ) hd hf
        (fun ω ↦ by rw [hxExt_eq 0 (Nat.zero_le K) ω, hx0 ω]) hx_adapt
        hlmo (fun t ht ω ↦ by rw [hxExt_eq (t + 1) ht ω, hxExt_eq t ht.le ω, hx t ht ω])
        hγ (k := k) hkK.le
      simpa only [hxExt_eq k hkK.le] using h
    have hfk1_int : Integrable (fun ω ↦ f (x (k + 1) ω)) μ := by
      have h := integrable_obj_upTo (μ := μ) hd hf
        (fun ω ↦ by rw [hxExt_eq 0 (Nat.zero_le K) ω, hx0 ω]) hx_adapt
        hlmo (fun t ht ω ↦ by rw [hxExt_eq (t + 1) ht ω, hxExt_eq t ht.le ω, hx t ht ω])
        hγ (k := k + 1) hkK
      simpa only [hxExt_eq (k + 1) hkK] using h
    have hlag_int : Integrable (fun ω ↦ q (g (x k ω) - m (k + 1) ω)) μ := by
      have h := integrable_dualNorm_momentum_error_upTo hd hρ.le hcompat hf hg_cont hx_adapt
        horacle_ext
        (by ext ω; simp [hm0, hxExt_eq 0 (Nat.zero_le K) ω])
        (fun t ht ω ↦ by
          have : g (xExt t ω) + (gStoch t ω - g (x t ω)) = gStoch t ω := by
            rw [hxExt_eq t ht.le ω]; abel
          rw [this, hm t ht ω])
        hlmo (fun t ht ω ↦ by rw [hxExt_eq (t + 1) ht ω, hxExt_eq t ht.le ω, hx t ht ω])
        hγ k hkK
      refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hxExt_eq k hkK.le ω, isDualNormPair_sub_comm_right hd]
    have hnext_int : Integrable (fun ω ↦ q (g (x (k + 1) ω) - m (k + 1) ω)) μ := by
      have h := integrable_dualNorm_next_momentum_error_upTo hd hρ.le hcompat hf hg_cont hx_adapt
        horacle_ext
        (by ext ω; simp [hm0, hxExt_eq 0 (Nat.zero_le K) ω])
        (fun t ht ω ↦ by
          have : g (xExt t ω) + (gStoch t ω - g (x t ω)) = gStoch t ω := by
            rw [hxExt_eq t ht.le ω]; abel
          rw [this, hm t ht ω])
        hlmo (fun t ht ω ↦ by rw [hxExt_eq (t + 1) ht ω, hxExt_eq t ht.le ω, hx t ht ω])
        hγ hkK
      simpa only [hxExt_eq (k + 1) hkK] using h
    have hpt1 : ∀ ω, γ k * (1 - δ k) * q (g (x (k + 1) ω)) ≤
        (f (x k ω) - f (x (k + 1) ω)) + 2 * γ k * q (g (x (k + 1) ω) - m (k + 1) ω) +
          (3 * L / 2) * γ k ^ 2 * (1 + δ k) ^ 2 := fun ω ↦ by
      rw [hx k hkK ω]
      exact hf.inexactMomentumStep_grad_norm_le hd (hlmo k hkK ω) (hγ k hkK) (hδ k hkK)
    have hpt2 : ∀ ω, q (g (x (k + 1) ω) - m (k + 1) ω) ≤
        L * γ k * (1 + δ k) + q (g (x k ω) - m (k + 1) ω) := fun ω ↦ by
      have htri := isDualNormPair_add_le_right hd (g (x (k + 1) ω) - g (x k ω))
        (g (x k ω) - m (k + 1) ω)
      rw [sub_add_sub_cancel, isDualNormPair_sub_comm_right hd (g (x (k + 1) ω)) (g (x k ω))]
        at htri
      have hdr : q (g (x k ω) - g (x (k + 1) ω)) ≤ L * γ k * (1 + δ k) := by
        rw [hx k hkK ω]
        exact step_drift_dualNorm_le (x := x k ω) hd hf (hlmo k hkK ω) (hγ k hkK)
      linarith
    have hint1 : ∫ ω, γ k * (1 - δ k) * q (g (x (k + 1) ω)) ∂μ ≤
        ∫ ω, ((f (x k ω) - f (x (k + 1) ω)) + 2 * γ k * q (g (x (k + 1) ω) - m (k + 1) ω) +
          (3 * L / 2) * γ k ^ 2 * (1 + δ k) ^ 2) ∂μ :=
      integral_mono (hgrad_int.const_mul _)
        (((hfk_int.sub hfk1_int).add (hnext_int.const_mul _)).add (integrable_const _)) hpt1
    rw [integral_const_mul, integral_add3_const (f₁ := fun ω ↦ f (x k ω) - f (x (k + 1) ω))
      (f₂ := fun ω ↦ 2 * γ k * q (g (x (k + 1) ω) - m (k + 1) ω)) _
      (hfk_int.sub hfk1_int) (hnext_int.const_mul _),
      integral_sub (f := fun ω ↦ f (x k ω)) (g := fun ω ↦ f (x (k + 1) ω)) hfk_int hfk1_int,
      integral_const_mul] at hint1
    have hint2 : ∫ ω, q (g (x (k + 1) ω) - m (k + 1) ω) ∂μ ≤
        L * γ k * (1 + δ k) + ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ := by
      have hle : ∫ ω, q (g (x (k + 1) ω) - m (k + 1) ω) ∂μ ≤
          ∫ ω, (L * γ k * (1 + δ k) + q (g (x k ω) - m (k + 1) ω)) ∂μ :=
        integral_mono hnext_int ((integrable_const _).add hlag_int) hpt2
      rw [integral_add (integrable_const _) hlag_int,
        integral_const, probReal_univ, one_smul] at hle
      exact hle
    have hmul2 : 2 * γ k * ∫ ω, q (g (x (k + 1) ω) - m (k + 1) ω) ∂μ ≤
        2 * L * (γ k ^ 2 * (1 + δ k)) +
          2 * (γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ) := by
      have := mul_le_mul_of_nonneg_left hint2 (mul_nonneg zero_le_two (hγ k hkK))
      linarith
    linarith
  have hsum := Finset.sum_le_sum hstep_int
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele : ∑ k ∈ Finset.range K, (∫ ω, f (x k ω) ∂μ - ∫ ω, f (x (k + 1) ω) ∂μ) =
      ∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x K ω) ∂μ :=
    Finset.sum_range_sub' (fun k ↦ ∫ ω, f (x k ω) ∂μ) K
  have hf0_eq : ∫ ω, f (x 0 ω) ∂μ = f x₀ := by
    simp only [hx0, integral_const, probReal_univ, one_smul]
  have hfK_ge : fStar ≤ ∫ ω, f (x K ω) ∂μ := by
    have hfK_int : Integrable (fun ω ↦ f (x K ω)) μ := by
      have h := integrable_obj_upTo (μ := μ) hd hf
        (fun ω ↦ by rw [hxExt_eq 0 (Nat.zero_le K) ω, hx0 ω]) hx_adapt
        hlmo (fun t ht ω ↦ by rw [hxExt_eq (t + 1) ht ω, hxExt_eq t ht.le ω, hx t ht ω])
        hγ (k := K) le_rfl
      simpa only [hxExt_eq K le_rfl] using h
    have hle := integral_mono (integrable_const fStar) hfK_int fun ω ↦ hfStar (x K ω)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact hle
  linarith

end TimeVaryingCore

end Papers.arxiv_2510_19933
