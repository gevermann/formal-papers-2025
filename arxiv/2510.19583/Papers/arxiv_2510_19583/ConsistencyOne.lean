module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_19583.Defs

import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.Compact

/-!
# Rank-One Selection Consistency of DICMR

Rank-one selection consistency of DICMR from Section 4.1
(`\label{thm:rank-selection-consistency-one}`) and Appendix A.1 (`\label{appendix:rank-proof-one}`)
of Roy, Ghosh, and Basu, *"Robust Rank Estimation for Noisy Matrices"*, arXiv:2510.19583v1,
under standard Lean axioms.

## Main declarations

* `dicmr_zero_sub_dicmr_one`: decomposition of
  $\mathrm{DICMR}_\alpha(0) - \mathrm{DICMR}_\alpha(1)$.
* `IsBoundedSymmDensity`, `isBoundedSymmDensity_gaussianPDFReal`, and shift/DPD bounds.
* `tendsto_measureReal_abs_avg_rpow_sub_densityPowerIntegral`: matrix WLLN for $f(|E_{ij}|)^\alpha$.
* `rank_selection_consistency_one`, `rank_selection_consistency_one_normal`,
  `rank_selection_consistency_one_of_consistent`, `exists_gaussian_rank_one_consistency_witness`.

## Source correspondence

* Section 4.1 (`\label{thm:rank-selection-consistency-one}`) and Appendix A.1
  (`\label{appendix:rank-proof-one}`), Eq. (20) (`\label{eqn:rank-dicmr-difference}`).
-/

public section

open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

/-! ## Rank-0 vs. Rank-1 DICMR Difference and Bounded Symmetric Densities -/

/-- Exact decomposition of $\mathrm{DICMR}_\alpha(0) - \mathrm{DICMR}_\alpha(1)$ ($n, p \ne 0$). -/
theorem dicmr_zero_sub_dicmr_one {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) (f : ℝ → ℝ) (α : ℝ)
    (θ₀ : NoisyCompactSVD n p 0) (θ₁ : NoisyCompactSVD n p 1) (X : Matrix (Fin n) (Fin p) ℝ) :
    dicmr f α θ₀ X - dicmr f α θ₁ X = (θ₀.sigma ^ (-α) - θ₁.sigma ^ (-α)) *
      densityPowerIntegral f α + (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p,
        (θ₁.sigma ^ (-α) * (f (|(X i j - θ₁.s 0 * θ₁.U i 0 * θ₁.V j 0) / θ₁.sigma|)) ^ α -
          θ₀.sigma ^ (-α) * (f (|X i j / θ₀.sigma|)) ^ α) -
      dicmrPenalty f α n p 1 θ₁.sigma := by
  rw [dicmr_zero_rank, dicmr_def, dpdObjective_eq_sub_avg hn hp f α θ₀ X,
    dpdObjective_eq_sub_avg hn hp f α θ₁ X, show ∑ i : Fin n, ∑ j : Fin p,
      (θ₁.sigma ^ (-α) * (f (|(X i j - θ₁.s 0 * θ₁.U i 0 * θ₁.V j 0) / θ₁.sigma|)) ^ α -
        θ₀.sigma ^ (-α) * (f (|X i j / θ₀.sigma|)) ^ α) =
      (∑ i, ∑ j, θ₁.sigma ^ (-α) * (f (|(X i j - θ₁.eval i j) / θ₁.sigma|)) ^ α) -
        ∑ i, ∑ j, θ₀.sigma ^ (-α) * (f (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α by
    simp only [NoisyCompactSVD.eval_zero, Matrix.zero_apply, sub_zero,
      NoisyCompactSVD.eval_one_apply, Finset.sum_sub_distrib]]
  ring

/-- A non-negative symmetric probability density on $\mathbb{R}$ bounded by its value at $0$. -/
def IsBoundedSymmDensity (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧ (∀ x, f x ≤ f 0) ∧ (∫ x : ℝ, f x = 1)

/-- Definitional unfolding of `IsBoundedSymmDensity`. -/
theorem isBoundedSymmDensity_def (f : ℝ → ℝ) : IsBoundedSymmDensity f ↔
    (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧ (∀ x, f x ≤ f 0) ∧ (∫ x : ℝ, f x = 1) := by rfl

@[simp] theorem isBoundedSymmDensity_iff {f : ℝ → ℝ} : IsBoundedSymmDensity f ↔
    (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧ (∀ x, f x ≤ f 0) ∧ (∫ x : ℝ, f x = 1) := Iff.rfl

namespace IsBoundedSymmDensity

theorem nonneg {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) (x : ℝ) : 0 ≤ f x := hf.1 x
theorem neg_eq {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) (x : ℝ) : f (-x) = f x := hf.2.1 x
theorem le_zero {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) (x : ℝ) : f x ≤ f 0 := hf.2.2.1 x
theorem integral_eq_one {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) : ∫ x : ℝ, f x = 1 := hf.2.2.2

theorem abs_eq {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) (x : ℝ) : f |x| = f x := by
  rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx, hf.neg_eq]

theorem integrable {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) : Integrable f := by
  by_contra hni; exact zero_ne_one (integral_undef hni ▸ hf.integral_eq_one)

theorem zero_pos {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) : 0 < f 0 := by
  by_contra! hle
  exact zero_ne_one (α := ℝ) (by
    simpa [(funext fun x ↦ le_antisymm ((hf.le_zero x).trans hle) (hf.nonneg x) : f = 0)] using
      hf.integral_eq_one)

theorem integrable_rpow {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) (hf_meas : Measurable f)
    {α : ℝ} (hα : 0 ≤ α) : Integrable (fun x : ℝ ↦ (f |x|) ^ (1 + α)) :=
  (hf.integrable.const_mul ((f 0) ^ α)).mono'
    (((hf_meas.comp continuous_abs.measurable).pow_const (1 + α)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf.nonneg |x|) _), add_comm,
        Real.rpow_add' (hf.nonneg |x|) (by positivity), Real.rpow_one, hf.abs_eq x]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf.nonneg x) (hf.le_zero x) hα)
        (hf.nonneg x))

/-- Strict positivity of `densityPowerIntegral f α` for $\alpha \ge 0$ and measurable $f$. -/
theorem densityPowerIntegral_pos {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f)
    (hf_meas : Measurable f) {α : ℝ} (hα : 0 ≤ α) : 0 < densityPowerIntegral f α := by
  rw [densityPowerIntegral_def]
  have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦ (f |x|) ^ (1 + α) :=
    Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf.nonneg |x|) _
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun heq ↦ ?_
  have hf_ae : f =ᵐ[volume] 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae hnn (hf.integrable_rpow hf_meas hα)).mp heq.symm).mono
      fun x hx ↦ hf.abs_eq x ▸ (Real.rpow_eq_zero (hf.nonneg |x|) (by linarith : 1 + α ≠ 0)).mp hx
  exact zero_ne_one (α := ℝ)
    ((by simpa using integral_congr_ae hf_ae : ∫ x, f x = 0).symm.trans hf.integral_eq_one)

theorem integrable_rpow_abs_affine_mul {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f)
    (hf_meas : Measurable f) {α : ℝ} (hα : 0 ≤ α) (r δ : ℝ) :
    Integrable (fun z : ℝ ↦ (f |r * z + δ|) ^ α * f |z|) :=
  (hf.integrable.const_mul ((f 0) ^ α)).mono'
    ((((hf_meas.comp (continuous_abs.measurable.comp
      ((measurable_const.mul measurable_id).add measurable_const))).pow_const α).mul
        (hf_meas.comp continuous_abs.measurable)).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf.nonneg _) _) (hf.nonneg _)),
        hf.abs_eq z]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf.nonneg _) (hf.le_zero _) hα)
        (hf.nonneg z))

/-- Bound $\int_{\mathbb{R}} f(|r z + \delta|)^\alpha f(|z|)\,dz \le f(0)^\alpha$ ($\alpha > 0$). -/
theorem integral_rpow_abs_affine_mul_le {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f)
    (hf_meas : Measurable f) {α : ℝ} (hα : 0 < α) (r δ : ℝ) :
    (∫ z : ℝ, (f |r * z + δ|) ^ α * f |z|) ≤ (f 0) ^ α :=
  (integral_mono (hf.integrable_rpow_abs_affine_mul hf_meas hα.le r δ)
    (hf.integrable.const_mul ((f 0) ^ α)) fun z ↦ by
      rw [hf.abs_eq z]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf.nonneg _) (hf.le_zero _) hα.le)
        (hf.nonneg z)).trans_eq (by rw [integral_const_mul, hf.integral_eq_one, mul_one])

private lemma rpow_mul_neg_rpow_eq_div {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ α * b ^ (-α) = (a / b) ^ α := by
  rw [Real.rpow_neg hb.le, ← div_eq_mul_inv, Real.div_rpow ha.le hb.le]

/-- Deterministic rescaled lower bound on $\sigma_1^\alpha H_\alpha^{(0)}(\boldsymbol{\theta}_0;
\mathbf{X})$. -/
theorem rescaled_dpdObjective_zero_ge {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) {α σ₁ : ℝ} (hα : 0 < α) (hσ₁ : 0 < σ₁)
    (θ₀ : NoisyCompactSVD n p 0) (hθ₀ : 0 < θ₀.sigma) (X : Matrix (Fin n) (Fin p) ℝ) :
    (σ₁ / θ₀.sigma) ^ α * (densityPowerIntegral f α - (1 + 1 / α) * (f 0) ^ α) ≤
      σ₁ ^ α * dpdObjective f α θ₀ X := by
  have hnp : (n : ℝ) * (p : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hp)
  have hsum_le : (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p,
      θ₀.sigma ^ (-α) * (f (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α ≤
      θ₀.sigma ^ (-α) * (f 0) ^ α :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf.nonneg _) (hf.le_zero _) hα.le)
        (Real.rpow_nonneg hθ₀.le _)) (by positivity)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnp])
  have hdpd0 : θ₀.sigma ^ (-α) * densityPowerIntegral f α -
      (1 + 1 / α) * (θ₀.sigma ^ (-α) * (f 0) ^ α) ≤ dpdObjective f α θ₀ X := by
    rw [dpdObjective_eq_sub_avg hn hp f α θ₀ X]
    linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 + 1 / α)]
  exact (by rw [← rpow_mul_neg_rpow_eq_div hσ₁ hθ₀]; ring : (σ₁ / θ₀.sigma) ^ α *
    (densityPowerIntegral f α - (1 + 1 / α) * (f 0) ^ α) = _).trans_le
      (mul_le_mul_of_nonneg_left hdpd0 (Real.rpow_nonneg hσ₁.le α))

/-- Deterministic rescaled lower bound on $\sigma_1^\alpha (\mathrm{DICMR}_\alpha(0) -
\mathrm{DICMR}_\alpha(1))$. -/
theorem rescaled_dicmr_zero_sub_one_ge {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) {α σ₁ : ℝ} (hα : 0 < α) (hσ₁ : 0 < σ₁)
    (θ₀ : NoisyCompactSVD n p 0) (hθ₀ : 0 < θ₀.sigma)
    (θ₁ : NoisyCompactSVD n p 1) (hθ₁ : 0 < θ₁.sigma) (X : Matrix (Fin n) (Fin p) ℝ) :
    (σ₁ / θ₀.sigma) ^ α * densityPowerIntegral f α -
      (1 + 1 / α) * (σ₁ / θ₀.sigma) ^ α * (f 0) ^ α +
      (σ₁ / θ₁.sigma) ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
        (∑ i : Fin n, ∑ j : Fin p, (f (|(X i j - θ₁.eval i j) / θ₁.sigma|)) ^ α) -
        densityPowerIntegral f α) - σ₁ ^ α * dicmrPenalty f α n p 1 θ₁.sigma ≤
      σ₁ ^ α * (dicmr f α θ₀ X - dicmr f α θ₁ X) := by
  have h0 := hf.rescaled_dpdObjective_zero_ge hn hp hα hσ₁ θ₀ hθ₀ X
  have h1 : σ₁ ^ α * dpdObjective f α θ₁ X = (σ₁ / θ₁.sigma) ^ α * densityPowerIntegral f α -
      (σ₁ / θ₁.sigma) ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i, ∑ j, (f (|(X i j - θ₁.eval i j) / θ₁.sigma|)) ^ α) := by
    rw [dpdObjective_eq_sub_avg hn hp f α θ₁ X,
      show (∑ i : Fin n, ∑ j : Fin p,
          θ₁.sigma ^ (-α) * (f (|(X i j - θ₁.eval i j) / θ₁.sigma|)) ^ α) =
        θ₁.sigma ^ (-α) * ∑ i, ∑ j, (f (|(X i j - θ₁.eval i j) / θ₁.sigma|)) ^ α by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm,
      ← rpow_mul_neg_rpow_eq_div hσ₁ hθ₁]
    ring
  rw [dicmr_zero_rank, dicmr_def]; linarith

/-- Deterministic rescaled lower bound under empirical DPD optimality at $\langle \mathbf{L},
\sigma_1 \rangle$. -/
theorem rescaled_dicmr_zero_sub_one_ge_of_dpd_le {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f) {α σ₁ : ℝ} (hα : 0 < α) (hσ₁ : 0 < σ₁)
    (L : Matrix.CompactSVD n p 1) (E : Matrix (Fin n) (Fin p) ℝ)
    (θ₀ : NoisyCompactSVD n p 0) (hθ₀ : 0 < θ₀.sigma) (θ₁ : NoisyCompactSVD n p 1)
    (hopt : dpdObjective f α θ₁ (Matrix.of fun i j ↦ L.eval i j + σ₁ * E i j) ≤
      dpdObjective f α ⟨L, σ₁⟩ (Matrix.of fun i j ↦ L.eval i j + σ₁ * E i j)) :
    (σ₁ / θ₀.sigma) ^ α * densityPowerIntegral f α + densityPowerIntegral f α / α -
      (1 + 1 / α) * (σ₁ / θ₀.sigma) ^ α * (f 0) ^ α +
      (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) * (∑ i : Fin n, ∑ j : Fin p, (f |E i j|) ^ α) -
        densityPowerIntegral f α) - σ₁ ^ α * dicmrPenalty f α n p 1 θ₁.sigma ≤
      σ₁ ^ α * (dicmr f α θ₀ (Matrix.of fun i j ↦ L.eval i j + σ₁ * E i j) -
        dicmr f α θ₁ (Matrix.of fun i j ↦ L.eval i j + σ₁ * E i j)) := by
  set X : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ L.eval i j + σ₁ * E i j
  have hbase := hf.rescaled_dicmr_zero_sub_one_ge hn hp hα hσ₁ θ₀ hθ₀ ⟨L, σ₁⟩ hσ₁ X
  simp only [div_self hσ₁.ne', Real.one_rpow, one_mul] at hbase
  simp_rw [show ∀ (i : Fin n) (j : Fin p),
      |(X i j - (⟨L, σ₁⟩ : NoisyCompactSVD n p 1).eval i j) / σ₁| = |E i j| from fun i j ↦ by
    simp only [X, Matrix.of_apply]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₁.ne']]
    at hbase
  have hdiff : σ₁ ^ α * (dicmrPenalty f α n p 1 σ₁ - dicmrPenalty f α n p 1 θ₁.sigma) ≤
      σ₁ ^ α * (dicmr f α ⟨L, σ₁⟩ X - dicmr f α θ₁ X) := by
    rw [dicmr_def, dicmr_def]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [show -densityPowerIntegral f α + (1 + 1 / α) * densityPowerIntegral f α =
    densityPowerIntegral f α / α by field_simp [hα.ne']; ring]

end IsBoundedSymmDensity

/-- The standard normal density `gaussianPDFReal 0 1` satisfies `IsBoundedSymmDensity`. -/
theorem isBoundedSymmDensity_gaussianPDFReal : IsBoundedSymmDensity (gaussianPDFReal 0 1) :=
  ⟨gaussianPDFReal_nonneg 0 1, gaussianPDFReal_zero_one_neg, gaussianPDFReal_zero_one_le_zero,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-! ## Weak Law of Large Numbers and Rank-One Selection Consistency -/

private lemma integrable_finsetSum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using integrable_zero Ω ℝ P
  | cons a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finsetSum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]; rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finsetSum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- If $n_m \to \infty$ and $n_m / p_m \to c > 0$, then $p_m \to \infty$. -/
theorem tendsto_atTop_of_tendsto_div_nhds_pos {ι : Type*} {l : Filter ι} {n p : ι → ℕ} {c : ℝ}
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun m ↦ (p m : ℝ)) l atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [hn.eventually (eventually_ge_atTop (2 * c * max B 1)),
    hnp.eventually (Ioo_mem_nhds (by linarith : c / 2 < c) (by linarith : c < 2 * c))]
    with m hnm ⟨hlo, hhi⟩
  have hp_pos : 0 < (p m : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _)
    (fun hp0 ↦ by rw [← hp0, div_zero] at hlo; linarith)
  exact (le_max_left B 1).trans (le_of_lt (lt_of_mul_lt_mul_left
    (hnm.trans_lt ((div_lt_iff₀ hp_pos).mp hhi)) (by positivity : 0 ≤ 2 * c)))

private lemma isProbabilityMeasure_withDensity_of_isBoundedSymmDensity {f : ℝ → ℝ}
    (hf : IsBoundedSymmDensity f) :
    IsProbabilityMeasure (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall hf.nonneg),
      hf.integral_eq_one, ENNReal.ofReal_one]

/-- Weak law of large numbers for $\frac{1}{n_m p_m} \sum_{i,j} f(|E_{m,(i,j)}|)^\alpha$. -/
theorem tendsto_measureReal_abs_avg_rpow_sub_densityPowerIntegral
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {f : ℝ → ℝ} (hf : IsBoundedSymmDensity f)
    (hf_meas : Measurable f) {α : ℝ} (hα : 0 < α) (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hp : Tendsto (fun m ↦ (p m : ℝ)) l atTop) {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)) (P m))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ |(1 / ((n m : ℝ) * (p m : ℝ))) *
      (∑ i : Fin (n m), ∑ j : Fin (p m), (f |E m (i, j) ω|) ^ α) - densityPowerIntegral f α|})
      l (𝓝 0) := by
  let μf : Measure ℝ := volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μf := isProbabilityMeasure_withDensity_of_isBoundedSymmDensity hf
  let g : ℝ → ℝ := fun x ↦ (f |x|) ^ α; let M : ℝ := (f 0) ^ α
  have hg_meas : Measurable g := (hf_meas.comp continuous_abs.measurable).pow_const α
  have hg_int_μf : ∫ x, g x ∂μf = densityPowerIntegral f α := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), densityPowerIntegral_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [g, ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul]
    rw [← hf.abs_eq x, add_comm, Real.rpow_add' (hf.nonneg |x|) (by positivity),
      Real.rpow_one, mul_comm]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M ^ 2)).mul
      (tendsto_inv_atTop_zero.comp
        (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hε) (hn.atTop_mul_atTop₀ hp))))
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
    with m hnm hpm
  have := (hlaw m (⟨0, Nat.cast_pos.mp hnm⟩, ⟨0, Nat.cast_pos.mp hpm⟩)).isProbabilityMeasure
  let Y : Fin (n m) × Fin (p m) → Ω m → ℝ := fun idx ω ↦ g (E m idx ω)
  have hY_memLp (idx : Fin (n m) × Fin (p m)) : MemLp (Y idx) 2 (P m) :=
    memLp_of_bounded (a := 0) (b := M) (Eventually.of_forall fun _ ↦
      ⟨Real.rpow_nonneg (hf.nonneg _) α, Real.rpow_le_rpow (hf.nonneg _) (hf.le_zero _) hα.le⟩)
      ((hg_meas.comp_aemeasurable (hlaw m idx).aemeasurable).aestronglyMeasurable) 2
  have hY_mean (idx : Fin (n m) × Fin (p m)) : (P m)[Y idx] = densityPowerIntegral f α :=
    hg_int_μf ▸ (hlaw m idx).integral_comp hg_meas.aestronglyMeasurable
  let S : Ω m → ℝ := ∑ idx : Fin (n m) × Fin (p m), Y idx
  have hS_memLp : MemLp S 2 (P m) := memLp_finsetSum' _ fun idx _ ↦ hY_memLp idx
  have hnp_pos : 0 < (n m : ℝ) * (p m : ℝ) := mul_pos hnm hpm
  have hS_mean : (P m)[S] = ((n m : ℝ) * (p m : ℝ)) * densityPowerIntegral f α := by
    rw [show S = fun ω ↦ ∑ idx, Y idx ω from funext fun ω ↦ Finset.sum_apply ω _ _,
      integral_finsetSum_fun _ fun idx _ ↦ (hY_memLp idx).integrable one_le_two]
    simp [hY_mean, Finset.sum_const, mul_assoc]
  have hS_var : Var[S; P m] ≤ ((n m : ℝ) * (p m : ℝ)) * M ^ 2 := by
    rw [IndepFun.variance_sum (fun idx _ ↦ hY_memLp idx)
      (fun i _ j _ h ↦ ((hindep m).comp (fun _ ↦ g) (fun _ ↦ hg_meas)).indepFun h)]
    have hterm : ∀ idx : Fin (n m) × Fin (p m), Var[Y idx; P m] ≤ M ^ 2 := fun idx ↦
      (variance_le_expectation_sq (hY_memLp idx).aestronglyMeasurable).trans
        ((integral_mono (hY_memLp idx).integrable_sq (integrable_const (M ^ 2)) fun _ ↦
          pow_le_pow_left₀ (Real.rpow_nonneg (hf.nonneg _) α)
            (Real.rpow_le_rpow (hf.nonneg _) (hf.le_zero _) hα.le) 2).trans_eq
          ((integral_const (M ^ 2)).trans (by simp [smul_eq_mul])))
    exact (Finset.sum_le_sum fun idx _ ↦ hterm idx).trans_eq (by simp [mul_assoc])
  have hset : {ω : Ω m | ε ≤ |(1 / ((n m : ℝ) * (p m : ℝ))) *
      (∑ i : Fin (n m), ∑ j : Fin (p m), (f |E m (i, j) ω|) ^ α) - densityPowerIntegral f α|} =
      {ω : Ω m | ((n m : ℝ) * (p m : ℝ)) * ε ≤ |S ω - (P m)[S]|} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hS_mean]; simp only [S, Finset.sum_apply, Y, g]
    rw [← Fintype.sum_prod_type' (fun i j ↦ (f |E m (i, j) ω|) ^ α), show
      1 / ((n m : ℝ) * (p m : ℝ)) * (∑ x : Fin (n m) × Fin (p m), (f |E m x ω|) ^ α) -
        densityPowerIntegral f α = ((∑ x, (f |E m x ω|) ^ α) -
          (n m : ℝ) * (p m : ℝ) * densityPowerIntegral f α) / ((n m : ℝ) * (p m : ℝ)) by
      field_simp [hnp_pos.ne'], abs_div, abs_of_pos hnp_pos, le_div_iff₀ hnp_pos, mul_comm ε]
  rw [hset, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hS_memLp (mul_pos hnp_pos hε))).trans
    ((ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).trans_le
      ((div_le_div_of_nonneg_right hS_var (sq_nonneg _)).trans_eq
        (by field_simp [hnp_pos.ne', hε.ne'])))

private lemma tendsto_dicmr_one_lt_zero_of_lb
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf : IsBoundedSymmDensity f) (hf_meas : Measurable f)
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop) (hp : Tendsto (fun m ↦ (p m : ℝ)) l atTop)
    {σ₁ : ι → ℝ} (hσ₁ : ∀ m, 0 < σ₁ m) {θ₀ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 0}
    (hθ₀_pos : ∀ m ω, 0 < (θ₀ m ω).sigma)
    (hθ₀_ratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ σ₁ m / (θ₀ m ω).sigma}) l (𝓝 0))
    {θ₁ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 1}
    {Xm : ∀ m, Ω m → Matrix (Fin (n m)) (Fin (p m)) ℝ} {R₁ : ∀ m, Ω m → ℝ} {B : ℝ}
    {Sbad : ∀ m, Set (Ω m)} (hprob : ∀ᶠ m in l, IsProbabilityMeasure (P m))
    (hSbad : Tendsto (fun m ↦ (P m).real (Sbad m)) l (𝓝 0))
    (hR₁_lim : ∀ η : ℝ, 0 < η →
      Tendsto (fun m ↦ (P m).real {ω | η ≤ |R₁ m ω - densityPowerIntegral f α / α|}) l (𝓝 0))
    (hbound : ∀ᶠ m in l, ∀ ω, ω ∉ Sbad m →
      0 < (θ₁ m ω).sigma ∧ (σ₁ m / (θ₁ m ω).sigma) ^ α ≤ B ∧
        (σ₁ m / (θ₀ m ω).sigma) ^ α * densityPowerIntegral f α -
          (1 + 1 / α) * (σ₁ m / (θ₀ m ω).sigma) ^ α * (f 0) ^ α + R₁ m ω -
          σ₁ m ^ α * dicmrPenalty f α (n m) (p m) 1 (θ₁ m ω).sigma ≤
        σ₁ m ^ α * (dicmr f α (θ₀ m ω) (Xm m ω) - dicmr f α (θ₁ m ω) (Xm m ω))) :
    Tendsto (fun m ↦ (P m).real {ω | dicmr f α (θ₁ m ω) (Xm m ω) < dicmr f α (θ₀ m ω) (Xm m ω)})
      l (𝓝 1) := by
  have h_dpi := hf.densityPowerIntegral_pos hf_meas hα.le
  let δ : ℝ := densityPowerIntegral f α / (4 * α); have hδ : 0 < δ := by positivity
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := Metric.continuousAt_iff.mp
    ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).mul
      (continuousAt_const (y := densityPowerIntegral f α - (1 + 1 / α) * (f 0) ^ α))) δ hδ
  let Cpen : ℝ := B * |dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α|
  have hpen : Tendsto (fun m ↦ (((n m : ℝ) + (p m : ℝ)) / (2 * (n m : ℝ) * (p m : ℝ))) * Cpen)
      l (𝓝 0) := by
    have hinv : Tendsto (fun m ↦ (2 * (p m : ℝ))⁻¹ + (2 * (n m : ℝ))⁻¹) l (𝓝 0) := by
      simpa only [Function.comp_def, add_zero] using
        (tendsto_inv_atTop_zero.comp (hp.const_mul_atTop two_pos)).add
          (tendsto_inv_atTop_zero.comp (hn.const_mul_atTop two_pos))
    have hprod : Tendsto (fun m ↦ ((2 * (p m : ℝ))⁻¹ + (2 * (n m : ℝ))⁻¹) * Cpen) l (𝓝 0) := by
      simpa only [zero_mul] using hinv.mul_const Cpen
    refine hprod.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm; congr 1; field_simp [hnm.ne', hpm.ne']
  let G (m : ι) := {ω | dicmr f α (θ₁ m ω) (Xm m ω) < dicmr f α (θ₀ m ω) (Xm m ω)}
  suffices h_compl : Tendsto (fun m ↦ 1 - (P m).real (G m)) l (𝓝 0) by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h_compl
  refine squeeze_zero'
    (hprob.mono fun m hp_m ↦ by have := hp_m; exact sub_nonneg.mpr measureReal_le_one)
    ?_ (by simpa only [add_zero] using ((hθ₀_ratio r₀ hr₀).add hSbad).add (hR₁_lim δ hδ))
  filter_upwards [hprob, hbound, hpen.eventually (gt_mem_nhds hδ)] with m hp_m hb_m hpen_m
  have := hp_m
  let D₁ := {ω | r₀ ≤ σ₁ m / (θ₀ m ω).sigma}
  let D₃ := {ω | δ ≤ |R₁ m ω - densityPowerIntegral f α / α|}
  have hsub : (G m)ᶜ ⊆ (D₁ ∪ Sbad m) ∪ D₃ := by
    intro ω hω; by_contra hnot
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot; rcases hnot with ⟨⟨hd1, hd2⟩, hd3⟩
    simp only [D₁, D₃, Set.mem_ofPred_eq, not_le] at hd1 hd3
    obtain ⟨hθ₁_p, hsc, hdet⟩ := hb_m ω hd2
    have hc := @hr₀_lt (σ₁ m / (θ₀ m ω).sigma) (by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hσ₁ m).le (hθ₀_pos m ω).le)])
    rw [Real.dist_eq] at hc; dsimp only [Pi.mul_apply] at hc
    rw [Real.zero_rpow hα.ne', zero_mul, sub_zero] at hc
    have hpen_le : σ₁ m ^ α * dicmrPenalty f α (n m) (p m) 1 (θ₁ m ω).sigma ≤
        (((n m : ℝ) + (p m : ℝ)) / (2 * (n m : ℝ) * (p m : ℝ))) * Cpen := by
      rw [dicmrPenalty_def, show σ₁ m ^ α * (((1 : ℕ) : ℝ) * ((n m : ℝ) + (p m : ℝ)) /
          (2 * (n m : ℝ) * (p m : ℝ)) * (θ₁ m ω).sigma ^ (-α) *
          (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α)) =
          (((n m : ℝ) + (p m : ℝ)) / (2 * (n m : ℝ) * (p m : ℝ))) *
          ((σ₁ m / (θ₁ m ω).sigma) ^ α * (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α)) by
        push_cast; rw [← IsBoundedSymmDensity.rpow_mul_neg_rpow_eq_div (hσ₁ m) hθ₁_p]; ring]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _)
        (Real.rpow_nonneg (div_nonneg (hσ₁ m).le hθ₁_p.le) α)).trans
          (mul_le_mul_of_nonneg_right hsc (abs_nonneg _))) (by positivity)
    have hpos : 0 < σ₁ m ^ α * (dicmr f α (θ₀ m ω) (Xm m ω) - dicmr f α (θ₁ m ω) (Xm m ω)) := by
      linarith [neg_lt_of_abs_lt hc, (abs_lt.mp hd3).1, hpen_le.trans_lt hpen_m,
        show densityPowerIntegral f α / α - 3 * δ = δ by dsimp [δ]; ring]
    exact hω (sub_pos.mp (pos_of_mul_pos_right hpos (Real.rpow_nonneg (hσ₁ m).le α)))
  have hunion : (P m).real (G m ∪ (G m)ᶜ) = 1 := by rw [Set.union_compl_self, probReal_univ]
  have hle := (measureReal_mono hsub (measure_ne_top (P m) _)).trans
    ((measureReal_union_le (D₁ ∪ Sbad m) D₃).trans (add_le_add_left (measureReal_union_le D₁ _) _))
  linarith [measureReal_union_le (G m) (G m)ᶜ (μ := P m)]

/-- **Rank-one selection consistency of DICMR** (DPD optimality form): under a rank-one signal plus
independent noise with `IsBoundedSymmDensity f`, if $\sigma_1 / \widehat{\sigma}_\alpha^{(0)}
\xrightarrow{P} 0$ and the rank-one estimator achieves at least the true-parameter empirical DPD
objective on $a \sigma_1 \le \widehat{\sigma}_\alpha^{(1)}$, then
$P(\mathrm{DICMR}_\alpha(1) < \mathrm{DICMR}_\alpha(0)) \to 1$. -/
theorem rank_selection_consistency_one
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {c : ℝ} (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c)) (hc : 0 < c)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf : IsBoundedSymmDensity f) {α : ℝ} (hα : 0 < α)
    (L : ∀ m, Matrix.CompactSVD (n m) (p m) 1) {σ₁ : ι → ℝ} (hσ₁ : ∀ m, 0 < σ₁ m)
    {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ} (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)) (P m))
    {θ₀ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 0} (hθ₀_pos : ∀ m ω, 0 < (θ₀ m ω).sigma)
    (hθ₀_ratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ σ₁ m / (θ₀ m ω).sigma}) l (𝓝 0))
    {θ₁ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 1} {a : ℝ} (ha : 0 < a)
    (hθ₁_scale : ∀ m ω, a * σ₁ m ≤ (θ₁ m ω).sigma) (hθ₁_opt : ∀ m ω,
      dpdObjective f α (θ₁ m ω) (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω) ≤
        dpdObjective f α ⟨L m, σ₁ m⟩
          (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω)) :
    Tendsto (fun m ↦ (P m).real {ω |
      dicmr f α (θ₁ m ω) (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω) <
        dicmr f α (θ₀ m ω) (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω)})
      l (𝓝 1) := by
  have _ := isProbabilityMeasure_withDensity_of_isBoundedSymmDensity hf
  have hp := tendsto_atTop_of_tendsto_div_nhds_pos hn hnp hc
  let R₁ (m : ι) (ω : Ω m) : ℝ := densityPowerIntegral f α / α + (1 + 1 / α) *
    ((1 / ((n m : ℝ) * (p m : ℝ))) * (∑ i, ∑ j, (f |E m (i, j) ω|) ^ α) - densityPowerIntegral f α)
  refine tendsto_dicmr_one_lt_zero_of_lb hα hf hf_meas hn hp hσ₁ hθ₀_pos hθ₀_ratio
    (R₁ := R₁) (B := a ^ (-α)) (Sbad := fun _ ↦ ∅) ?_
    (by simpa using tendsto_const_nhds) (fun η hη ↦ ?_) ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm
    exact (hlaw m (⟨0, Nat.cast_pos.mp hnm⟩, ⟨0, Nat.cast_pos.mp hpm⟩)).isProbabilityMeasure
  · have h1a : 0 < 1 + 1 / α := by positivity
    refine (tendsto_measureReal_abs_avg_rpow_sub_densityPowerIntegral hf hf_meas hα hn hp hindep
      hlaw (div_pos hη h1a)).congr fun m ↦ ?_; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, R₁, add_sub_cancel_left, abs_mul, abs_of_pos h1a,
      div_le_iff₀' h1a]
  · filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm ω _
    have hθ₁_pos : 0 < (θ₁ m ω).sigma := (mul_pos ha (hσ₁ m)).trans_le (hθ₁_scale m ω)
    refine ⟨hθ₁_pos, by
      rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]
      exact Real.rpow_le_rpow (div_nonneg (hσ₁ m).le hθ₁_pos.le)
        (by rw [div_le_iff₀ hθ₁_pos, ← div_eq_inv_mul, le_div_iff₀' ha]; exact hθ₁_scale m ω) hα.le,
      ?_⟩
    have hdet := hf.rescaled_dicmr_zero_sub_one_ge_of_dpd_le
      (Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)) (Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm))
      hα (hσ₁ m) (L m) (Matrix.of fun i j ↦ E m (i, j) ω) (θ₀ m ω) (hθ₀_pos m ω) (θ₁ m ω)
      (hθ₁_opt m ω)
    simp only [Matrix.of_apply] at hdet; dsimp only [R₁]; linarith

/-- Specialization of `rank_selection_consistency_one` to standard normal errors (`dicmrNormal`). -/
theorem rank_selection_consistency_one_normal
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {c : ℝ} (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c)) (hc : 0 < c) {α : ℝ} (hα : 0 < α)
    (L : ∀ m, Matrix.CompactSVD (n m) (p m) 1) {σ₁ : ι → ℝ} (hσ₁ : ∀ m, 0 < σ₁ m)
    {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ} (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (gaussianReal 0 1) (P m))
    {θ₀ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 0} (hθ₀_pos : ∀ m ω, 0 < (θ₀ m ω).sigma)
    (hθ₀_ratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ σ₁ m / (θ₀ m ω).sigma}) l (𝓝 0))
    {θ₁ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 1} {a : ℝ} (ha : 0 < a)
    (hθ₁_scale : ∀ m ω, a * σ₁ m ≤ (θ₁ m ω).sigma) (hθ₁_opt : ∀ m ω,
      dpdObjective (gaussianPDFReal 0 1) α (θ₁ m ω)
          (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω) ≤
        dpdObjective (gaussianPDFReal 0 1) α ⟨L m, σ₁ m⟩
          (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω)) :
    Tendsto (fun m ↦ (P m).real {ω |
      dicmrNormal α (θ₁ m ω) (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω) <
        dicmrNormal α (θ₀ m ω) (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω)})
      l (𝓝 1) := by
  have hμ : gaussianReal 0 1 =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  simpa only [← dicmr_gaussianPDFReal_eq_dicmrNormal (by linarith : -1 / 2 < α)] using
    rank_selection_consistency_one hn hnp hc (measurable_gaussianPDFReal 0 1)
      isBoundedSymmDensity_gaussianPDFReal hα L hσ₁ hindep (fun m idx ↦ hμ ▸ hlaw m idx)
      hθ₀_pos hθ₀_ratio ha hθ₁_scale hθ₁_opt

private lemma avg_abs_le_frobenius_div_sqrt {n p : ℕ} (hn : 0 < (n : ℝ)) (hp : 0 < (p : ℝ))
    (D : Matrix (Fin n) (Fin p) ℝ) : (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p, |D i j| ≤
      ‖D‖ / Real.sqrt ((n : ℝ) * (p : ℝ)) := by
  have hnp : 0 < (n : ℝ) * (p : ℝ) := mul_pos hn hp
  have hsqrt := Real.sqrt_le_sqrt (by
    rw [frobenius_norm_sq_eq_sum_sq D]; simp_rw [← Fintype.sum_prod_type' (fun i j ↦ |D i j|),
      ← Fintype.sum_prod_type' (fun i j ↦ (D i j) ^ 2)]
    simpa [one_mul, sq_abs, mul_assoc] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n × Fin p)) (fun _ ↦ (1 : ℝ)) (fun idx ↦ |D idx.1 idx.2|) :
    (∑ i : Fin n, ∑ j : Fin p, |D i j|) ^ 2 ≤ ((n : ℝ) * (p : ℝ)) * ‖D‖ ^ 2)
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul hnp.le, Real.sqrt_sq (norm_nonneg D)] at hsqrt
  exact (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * (p : ℝ)) := Real.sqrt_pos.mpr hnp
    field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hnp.le])

/-- **Rank-one selection consistency of DICMR** (estimator consistency form, Appendix A.1): for a
Lipschitz `IsBoundedSymmDensity f`, if $\sigma_1 / \widehat{\sigma}_\alpha^{(0)} \xrightarrow{P} 0$,
$\|\widehat{\mathbf{L}}_1 - \mathbf{L}\|_F / (\sqrt{n p}\,\sigma_1) \xrightarrow{P} 0$, and
$\widehat{\sigma}_\alpha^{(1)} / \sigma_1 \xrightarrow{P} 1$, then
$P(\mathrm{DICMR}_\alpha(1) < \mathrm{DICMR}_\alpha(0)) \to 1$. -/
theorem rank_selection_consistency_one_of_consistent
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {c : ℝ} (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c)) (hc : 0 < c)
    {f : ℝ → ℝ} {K : ℝ≥0} (hf_lip : LipschitzWith K f) (hf : IsBoundedSymmDensity f)
    {α : ℝ} (hα : 0 < α) (L : ∀ m, Matrix.CompactSVD (n m) (p m) 1)
    {σ₁ : ι → ℝ} (hσ₁ : ∀ m, 0 < σ₁ m) {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)) (P m))
    {θ₀ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 0} (hθ₀_pos : ∀ m ω, 0 < (θ₀ m ω).sigma)
    (hθ₀_ratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ σ₁ m / (θ₀ m ω).sigma}) l (𝓝 0))
    {θ₁ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 1} (hθ₁_pos : ∀ m ω, 0 < (θ₁ m ω).sigma)
    (hθ₁_eval : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real {ω |
      ε ≤ ‖(θ₁ m ω).eval - (L m).eval‖ / (Real.sqrt ((n m : ℝ) * (p m : ℝ)) * σ₁ m)}) l (𝓝 0))
    (hθ₁_sigma : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |(θ₁ m ω).sigma / σ₁ m - 1|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real {ω |
      dicmr f α (θ₁ m ω) (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω) <
        dicmr f α (θ₀ m ω) (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω)})
      l (𝓝 1) := by
  let μf : Measure ℝ := volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μf := isProbabilityMeasure_withDensity_of_isBoundedSymmDensity hf
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  have hp := tendsto_atTop_of_tendsto_div_nhds_pos hn hnp hc
  let M : ℝ := (f 0) ^ α; have hM : 0 < M := Real.rpow_pos_of_pos hf.zero_pos α
  let res (m : ι) (ω : Ω m) (i : Fin (n m)) (j : Fin (p m)) : ℝ :=
    ((L m).eval i j + σ₁ m * E m (i, j) ω - (θ₁ m ω).eval i j) / (θ₁ m ω).sigma
  let err (m : ι) (ω : Ω m) : Matrix (Fin (n m)) (Fin (p m)) ℝ := (θ₁ m ω).eval - (L m).eval
  let avg0 (m : ι) (ω : Ω m) : ℝ :=
    (1 / ((n m : ℝ) * (p m : ℝ))) * ∑ i : Fin (n m), ∑ j : Fin (p m), (f |E m (i, j) ω|) ^ α
  let avg1 (m : ι) (ω : Ω m) : ℝ :=
    (1 / ((n m : ℝ) * (p m : ℝ))) * ∑ i : Fin (n m), ∑ j : Fin (p m), (f |res m ω i j|) ^ α
  have hg_uc : UniformContinuous (fun t : ℝ ↦ (f |t|) ^ α) := Metric.uniformContinuous_iff.mpr
    fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 (f 0))
          (Continuous.continuousOn (Real.continuous_rpow_const hα.le))) ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuous_iff.mp
        (hf_lip.uniformContinuous.comp uniformContinuous_abs) δ₁ hδ₁
      exact ⟨δ₂, hδ₂, fun {a b} hab ↦ h₁ (f |a|) ⟨hf.nonneg |a|, hf.le_zero |a|⟩
        (f |b|) ⟨hf.nonneg |b|, hf.le_zero |b|⟩ (h₂ hab)⟩
  have h_avg1 (η : ℝ) (hη : 0 < η) :
      Tendsto (fun m ↦ (P m).real {ω | η ≤ |avg1 m ω - densityPowerIntegral f α|}) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro γ hγ
    obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuous_iff.mp hg_uc (η / 6) (by positivity)
    have hmeas_ind (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have htail_lim :
        Tendsto (fun k : ℕ ↦ μf.real {y : ℝ | ((k + 1 : ℕ) : ℝ) ≤ |y|}) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (μ := μf)
        (fun k ↦ (hmeas_ind (((k + 1 : ℕ) : ℝ))).nullMeasurableSet)
        (fun i j hij x (hx : ((j + 1 : ℕ) : ℝ) ≤ |x|) ↦
          (Nat.cast_le.mpr (Nat.succ_le_succ hij)).trans hx) ⟨0, measure_ne_top μf _⟩
      have hsub : (⋂ k : ℕ, {y : ℝ | ((k + 1 : ℕ) : ℝ) ≤ |y|}) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          obtain ⟨k, hk⟩ := exists_nat_gt |x|
          exact absurd (Set.mem_iInter.mp hx k)
            (not_le.mpr (hk.trans (by exact_mod_cast Nat.lt_succ_self k)))
      rw [hsub, measure_empty] at ht
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    obtain ⟨kR, hkR⟩ := (htail_lim.eventually
      (gt_mem_nhds (by positivity : 0 < (η / 6) * (γ / 4) / M))).exists
    let R : ℝ := ((kR + 1 : ℕ) : ℝ); have hR_pos : 0 < R := by positivity
    let indR : ℝ → ℝ := {y : ℝ | R ≤ |y|}.indicator 1
    have hindR_meas : Measurable indR := measurable_const.indicator (hmeas_ind R)
    let η_sig : ℝ := min (1 / 2) (δ_u / (4 * R)); let η_ev : ℝ := (η / 6) * (δ_u / 4) / (2 * M)
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0),
      (tendsto_measureReal_abs_avg_rpow_sub_densityPowerIntegral hf hf_meas hα hn hp hindep hlaw
        (half_pos hη)).eventually (gt_mem_nhds (by positivity : 0 < γ / 4)),
      (hθ₁_sigma η_sig (lt_min (by norm_num) (by positivity))).eventually
        (gt_mem_nhds (by positivity : 0 < γ / 4)),
      (hθ₁_eval η_ev (by positivity)).eventually (gt_mem_nhds (by positivity : 0 < γ / 4))]
      with m hnm hpm hw hs hev
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have := (hlaw m (⟨0, Nat.cast_pos.mp hnm⟩, ⟨0, Nat.cast_pos.mp hpm⟩)).isProbabilityMeasure
    have hnp_pos : 0 < (n m : ℝ) * (p m : ℝ) := mul_pos hnm hpm
    let T_tail : Ω m → ℝ := fun ω ↦
      (1 / ((n m : ℝ) * (p m : ℝ))) * ∑ idx : Fin (n m) × Fin (p m), indR (E m idx ω)
    have h_ind_int (idx : Fin (n m) × Fin (p m)) : Integrable (fun ω ↦ indR (E m idx ω)) (P m) :=
      Integrable.of_bound ((hindR_meas.comp_aemeasurable (hlaw m idx).aemeasurable
        ).aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦
          (norm_indicator_le_norm_self (1 : ℝ → ℝ) (E m idx ω)).trans (by simp))
    have hT_markov : (P m).real {ω | η / (6 * M) ≤ T_tail ω} < γ / 4 := by
      have hm_le := mul_meas_ge_le_integral_of_nonneg (f := T_tail)
        (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        ((integrable_finsetSum_fun _ fun idx _ ↦ h_ind_int idx).const_mul _) (η / (6 * M))
      have heach (idx : Fin (n m) × Fin (p m)) :
          ∫ ω, indR (E m idx ω) ∂(P m) = μf.real {y : ℝ | R ≤ |y|} :=
        ((hlaw m idx).integral_comp (f := indR) hindR_meas.aestronglyMeasurable).trans
          (integral_indicator_one (hmeas_ind R))
      have hT_mean : (P m)[T_tail] = μf.real {y : ℝ | R ≤ |y|} := by
        dsimp only [T_tail]; rw [integral_const_mul,
          integral_finsetSum_fun _ fun idx _ ↦ h_ind_int idx]; simp_rw [heach]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; field_simp [hnp_pos.ne']
      exact lt_of_mul_lt_mul_left
        ((hm_le.trans_eq hT_mean).trans_lt (by convert hkR using 1; ring)) (by positivity)
    let B₁ := {ω | η / 2 ≤ |avg0 m ω - densityPowerIntegral f α|}
    let B₂ := {ω | η_sig ≤ |(θ₁ m ω).sigma / σ₁ m - 1|}
    let B₃ := {ω | η_ev ≤ ‖err m ω‖ / (Real.sqrt ((n m : ℝ) * (p m : ℝ)) * σ₁ m)}
    let B₄ := {ω | η / (6 * M) ≤ T_tail ω}
    have hsub : {ω | η ≤ |avg1 m ω - densityPowerIntegral f α|} ⊆ (B₁ ∪ B₂) ∪ (B₃ ∪ B₄) := by
      intro ω hω; by_contra hnb
      simp only [B₁, B₂, B₃, B₄, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnb hω
      rcases hnb with ⟨⟨h_w, h_s⟩, ⟨h_e, h_t⟩⟩
      have h_inv_pos : 0 < σ₁ m / (θ₁ m ω).sigma := div_pos (hσ₁ m) (hθ₁_pos m ω)
      have h_inv_le : σ₁ m / (θ₁ m ω).sigma < 2 := by
        rw [div_lt_iff₀ (hθ₁_pos m ω)]; linarith [(lt_div_iff₀ (hσ₁ m)).mp
          (by linarith [(abs_lt.mp (lt_of_lt_of_le h_s (min_le_left _ _))).1] :
            1 / 2 < (θ₁ m ω).sigma / σ₁ m)]
      have h_inv_diff : |σ₁ m / (θ₁ m ω).sigma - 1| < δ_u / (2 * R) := by
        rw [show σ₁ m / (θ₁ m ω).sigma - 1 = -(σ₁ m / (θ₁ m ω).sigma) *
            ((θ₁ m ω).sigma / σ₁ m - 1) by field_simp [(hσ₁ m).ne', (hθ₁_pos m ω).ne']; ring,
          abs_mul, abs_neg, abs_of_pos h_inv_pos]
        exact (mul_lt_mul'' h_inv_le (lt_of_lt_of_le h_s (min_le_right _ _))
          h_inv_pos.le (abs_nonneg _)).trans_eq (by ring)
      have hpt (i : Fin (n m)) (j : Fin (p m)) :
          |(f |res m ω i j|) ^ α - (f |E m (i, j) ω|) ^ α| ≤
            η / 6 + M * indR (E m (i, j) ω) + (4 * M / δ_u) * (|err m ω i j| / (θ₁ m ω).sigma) := by
        set y := res m ω i j; set x := E m (i, j) ω; set d := |err m ω i j| / (θ₁ m ω).sigma
        have hyx : |y - x| ≤ |σ₁ m / (θ₁ m ω).sigma - 1| * |x| + d := by
          rw [show y - x = (σ₁ m / (θ₁ m ω).sigma - 1) * x - err m ω i j / (θ₁ m ω).sigma by
            dsimp [y, res, err]; field_simp [(hθ₁_pos m ω).ne']; ring]
          exact (abs_sub _ _).trans (by rw [abs_mul, abs_div, abs_of_pos (hθ₁_pos m ω)])
        have hbd : |(f |y|) ^ α - (f |x|) ^ α| ≤ M := abs_le.mpr
          ⟨by linarith [Real.rpow_nonneg (hf.nonneg |y|) α,
              Real.rpow_le_rpow (hf.nonneg |x|) (hf.le_zero |x|) hα.le],
           by linarith [Real.rpow_nonneg (hf.nonneg |x|) α,
              Real.rpow_le_rpow (hf.nonneg |y|) (hf.le_zero |y|) hα.le]⟩
        have hnn2 : 0 ≤ M * indR x :=
          mul_nonneg hM.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        have hnn3 : 0 ≤ (4 * M / δ_u) * d :=
          mul_nonneg (by positivity) (div_nonneg (abs_nonneg _) (hθ₁_pos m ω).le)
        by_cases hdist : |y - x| < δ_u
        · have hlt := hδ_u (by rwa [Real.dist_eq]); rw [Real.dist_eq] at hlt; linarith
        · push Not at hdist; by_cases hxR : R ≤ |x|
          · rw [show indR x = 1 from Set.indicator_of_mem hxR _, mul_one]; linarith
          · push Not at hxR
            have h1 := (mul_lt_mul'' h_inv_diff hxR (abs_nonneg _) (abs_nonneg _)).trans_eq
              (by field_simp [hR_pos.ne'] : (δ_u / (2 * R)) * R = δ_u / 2)
            have h3 := (show M = (4 * M / δ_u) * (δ_u / 4) by field_simp [hδ_u_pos.ne']).trans_le
              (mul_le_mul_of_nonneg_left (by linarith : δ_u / 4 ≤ d) (by positivity))
            linarith
      have h1_le := mul_le_mul_of_nonneg_left
        (((Finset.abs_sum_le_sum_abs _ Finset.univ).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ Finset.univ)).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j))
        (by positivity : 0 ≤ 1 / ((n m : ℝ) * (p m : ℝ)))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at h1_le
      rw [← Fintype.sum_prod_type' (fun i j ↦ indR (E m (i, j) ω)), show
          1 / ((n m : ℝ) * (p m : ℝ)) * ((n m : ℝ) * ((p m : ℝ) * (η / 6)) +
            M * (∑ idx : Fin (n m) × Fin (p m), indR (E m idx ω)) +
            (4 * M / δ_u) * ((∑ i, ∑ j, |err m ω i j|) / (θ₁ m ω).sigma)) =
          η / 6 + M * T_tail ω + (4 * M / δ_u) * (σ₁ m / (θ₁ m ω).sigma) *
            ((1 / ((n m : ℝ) * (p m : ℝ)) * ∑ i, ∑ j, |err m ω i j|) / σ₁ m) by
            dsimp [T_tail]; field_simp [hnp_pos.ne', (hσ₁ m).ne', (hθ₁_pos m ω).ne']] at h1_le
      have h_mid : M * T_tail ω < η / 6 :=
        (mul_lt_mul_of_pos_left h_t hM).trans_eq (by field_simp [hM.ne'])
      have h_last : (4 * M / δ_u) * (σ₁ m / (θ₁ m ω).sigma) *
          ((1 / ((n m : ℝ) * (p m : ℝ)) * ∑ i, ∑ j, |err m ω i j|) / σ₁ m) < η / 6 :=
        (mul_lt_mul'' (mul_lt_mul_of_pos_left h_inv_le (by positivity))
          (((div_le_div_of_nonneg_right (avg_abs_le_frobenius_div_sqrt hnm hpm (err m ω))
            (hσ₁ m).le).trans_eq (div_div _ _ _)).trans_lt h_e) (by positivity)
          (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (hσ₁ m).le)).trans_eq
          (by dsimp [η_ev]; field_simp [hδ_u_pos.ne', hM.ne'])
      have havg_diff : |avg1 m ω - avg0 m ω| < η / 2 := by
        dsimp only [avg1, avg0]; rw [← mul_sub, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / ((n m : ℝ) * (p m : ℝ)))]
        simp_rw [← Finset.sum_sub_distrib]; linarith
      linarith [abs_sub_le (avg1 m ω) (avg0 m ω) (densityPowerIntegral f α)]
    linarith [measureReal_mono hsub (measure_ne_top (P m) _),
      measureReal_union_le (B₁ ∪ B₂) (B₃ ∪ B₄) (μ := P m),
      measureReal_union_le B₁ B₂ (μ := P m), measureReal_union_le B₃ B₄ (μ := P m)]
  let R₁ (m : ι) (ω : Ω m) : ℝ :=
    (σ₁ m / (θ₁ m ω).sigma) ^ α * ((1 + 1 / α) * avg1 m ω - densityPowerIntegral f α)
  refine tendsto_dicmr_one_lt_zero_of_lb hα hf hf_meas hn hp hσ₁ hθ₀_pos hθ₀_ratio
    (R₁ := R₁) (B := (2 : ℝ) ^ α) (Sbad := fun m ↦ {ω | (1 / 2 : ℝ) ≤ |(θ₁ m ω).sigma / σ₁ m - 1|})
    ?_ (hθ₁_sigma (1 / 2) (by norm_num)) (fun η hη ↦ ?_) ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm
    exact (hlaw m (⟨0, Nat.cast_pos.mp hnm⟩, ⟨0, Nat.cast_pos.mp hpm⟩)).isProbabilityMeasure
  · let Ψ : ℝ × ℝ → ℝ := fun p ↦ p.1⁻¹ ^ α * ((1 + 1 / α) * p.2 - densityPowerIntegral f α)
    obtain ⟨δ_Ψ, hδ_Ψ, hΨ_lt⟩ := Metric.continuousAt_iff.mp
      ((((continuousAt_fst.inv₀ one_ne_zero).rpow_const (Or.inl (inv_ne_zero one_ne_zero))).mul
        ((continuousAt_const.mul continuousAt_snd).sub continuousAt_const)) :
        ContinuousAt Ψ (1, densityPowerIntegral f α)) η hη
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using
        (hθ₁_sigma (δ_Ψ / 2) (half_pos hδ_Ψ)).add (h_avg1 (δ_Ψ / 2) (half_pos hδ_Ψ)))
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm
    have := (hlaw m (⟨0, Nat.cast_pos.mp hnm⟩, ⟨0, Nat.cast_pos.mp hpm⟩)).isProbabilityMeasure
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P m) _)).trans
      (measureReal_union_le _ _)
    by_contra hnb; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnb hω
    have hc := @hΨ_lt ((θ₁ m ω).sigma / σ₁ m, avg1 m ω) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hnb.1.trans (half_lt_self hδ_Ψ)) (hnb.2.trans (half_lt_self hδ_Ψ)))
    rw [Real.dist_eq] at hc
    change |Ψ ((θ₁ m ω).sigma / σ₁ m, avg1 m ω) - Ψ (1, densityPowerIntegral f α)| < η at hc
    rw [show Ψ ((θ₁ m ω).sigma / σ₁ m, avg1 m ω) = R₁ m ω by
        dsimp [Ψ, R₁]; rw [inv_div],
      show Ψ (1, densityPowerIntegral f α) = densityPowerIntegral f α / α by
        dsimp [Ψ]; rw [inv_one, Real.one_rpow]; field_simp [hα.ne']; ring] at hc
    exact not_lt_of_ge hω hc
  · filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm ω hω
    simp only [not_le] at hω
    have hs_lo : 1 / 2 < (θ₁ m ω).sigma / σ₁ m := by linarith [(abs_lt.mp hω).1]
    refine ⟨hθ₁_pos m ω, Real.rpow_le_rpow (div_nonneg (hσ₁ m).le (hθ₁_pos m ω).le)
      (by rw [div_le_iff₀ (hθ₁_pos m ω)]; linarith [(lt_div_iff₀ (hσ₁ m)).mp hs_lo]) hα.le, ?_⟩
    have hdet := hf.rescaled_dicmr_zero_sub_one_ge
      (Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)) (Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm))
      hα (hσ₁ m) (θ₀ m ω) (hθ₀_pos m ω) (θ₁ m ω) (hθ₁_pos m ω)
      (Matrix.of fun i j ↦ (L m).eval i j + σ₁ m * E m (i, j) ω)
    simp only [Matrix.of_apply] at hdet; dsimp only [R₁, avg1, res]
    exact (by ring_nf : _ = _).trans_le hdet

/-! ## Concrete Joint Gaussian Non-Vacuity Witness -/

private noncomputable def rmsScale (k : ℕ) (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : ℝ :=
  Real.sqrt ((1 / (((k : ℝ) + 1) * ((k : ℝ) + 1))) * (∑ i, ∑ j, (X i j) ^ 2) + ((k : ℝ) + 1)⁻¹ ^ 2)

private lemma continuous_finsetSum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hg a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma isCompact_stiefelCol (k : ℕ) :
    IsCompact {U : Matrix (Fin (k + 1)) (Fin 1) ℝ | U.IsOrthonormalCols} := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin (k + 1) ↦
      Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox : IsCompact ((Matrix.of : (Fin (k + 1) → Fin 1 → ℝ) →
      Matrix (Fin (k + 1)) (Fin 1) ℝ) '' (Set.univ.pi fun _ : Fin (k + 1) ↦
      Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)) :=
    hpi.image (by fun_prop)
  refine hbox.of_isClosed_subset ?_ fun U (hU : U.IsOrthonormalCols) ↦ ?_
  · have hc : Continuous (fun U : Matrix (Fin (k + 1)) (Fin 1) ℝ ↦ U.transpose * U) := by
      fun_prop
    simpa only [Matrix.isOrthonormalCols_iff] using isClosed_eq hc continuous_const
  · refine ⟨Matrix.of.symm U, fun i _ j _ ↦ ?_, Matrix.of.apply_symm_apply U⟩
    fin_cases j
    have h1 := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hle : U i 0 ^ 2 ≤ 1 := by
      calc U i 0 ^ 2 = U.transpose 0 i * U i 0 := by simp [sq]
        _ ≤ ∑ m, U.transpose 0 m * U m 0 :=
          Finset.single_le_sum (fun m _ ↦ by simpa using mul_self_nonneg (U m 0))
            (Finset.mem_univ i)
        _ = 1 := h1
    exact abs_le.mp (by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hle)

private abbrev RankOneParam (k : ℕ) :=
  (Matrix (Fin (k + 1)) (Fin 1) ℝ × ℝ) × (Matrix (Fin (k + 1)) (Fin 1) ℝ × ℝ)

/-- Concrete joint non-vacuity witness for `rank_selection_consistency_one` on standard Gaussian
product spaces, verifying every hypothesis simultaneously and concluding
$P_k(\mathrm{DICMR}_\alpha^\phi(1) < \mathrm{DICMR}_\alpha^\phi(0)) \to 1$. -/
theorem exists_gaussian_rank_one_consistency_witness {α : ℝ} (hα : 0 < α) :
    ∃ (L : ∀ k : ℕ, Matrix.CompactSVD (k + 1) (k + 1) 1) (σ₁ : ℕ → ℝ)
      (θ₀ : ∀ k : ℕ, (Fin (k + 1) × Fin (k + 1) → ℝ) → NoisyCompactSVD (k + 1) (k + 1) 0)
      (θ₁ : ∀ k : ℕ, (Fin (k + 1) × Fin (k + 1) → ℝ) → NoisyCompactSVD (k + 1) (k + 1) 1),
      (∀ k, (L k).IsCompactSVD (L k).eval ∧ 0 < (L k).s 0 ∧ 0 < σ₁ k ∧
        (σ₁ k) ^ 2 = 1 / Real.sqrt (((k + 1 : ℝ)) * ((k + 1 : ℝ)))) ∧
      (∀ k ω, 0 < (θ₀ k ω).sigma ∧ (θ₁ k ω).U.IsOrthonormalCols ∧
        (θ₁ k ω).V.IsOrthonormalCols ∧ (1 / 2 : ℝ) * σ₁ k ≤ (θ₁ k ω).sigma) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun k ↦ (Measure.pi fun _ : Fin (k + 1) × Fin (k + 1) ↦ gaussianReal 0 1).real
          {ω | ε ≤ σ₁ k / (θ₀ k ω).sigma}) atTop (𝓝 0)) ∧
      (∀ k ω, dpdObjective (gaussianPDFReal 0 1) α (θ₁ k ω)
          (Matrix.of fun i j ↦ (L k).eval i j + σ₁ k * ω (i, j)) ≤
        dpdObjective (gaussianPDFReal 0 1) α ⟨L k, σ₁ k⟩
          (Matrix.of fun i j ↦ (L k).eval i j + σ₁ k * ω (i, j))) ∧
      Tendsto (fun k ↦ (Measure.pi fun _ : Fin (k + 1) × Fin (k + 1) ↦ gaussianReal 0 1).real
        {ω | dicmrNormal α (θ₁ k ω) (Matrix.of fun i j ↦ (L k).eval i j + σ₁ k * ω (i, j)) <
          dicmrNormal α (θ₀ k ω) (Matrix.of fun i j ↦ (L k).eval i j + σ₁ k * ω (i, j))})
        atTop (𝓝 1) := by
  let σ₁ (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  have hσ₁_pos (k : ℕ) : 0 < σ₁ k := Real.rpow_pos_of_pos (by positivity) _
  have hσ₁_le (k : ℕ) : σ₁ k ≤ 1 := by
    simpa [σ₁] using Real.rpow_le_rpow_of_nonpos zero_lt_one
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hσ₁_sq (k : ℕ) : (σ₁ k) ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    dsimp only [σ₁]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num; exact Real.rpow_neg_one _
  let U₀ (k : ℕ) : Matrix (Fin (k + 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σ₁ k
  have hU₀_orth (k : ℕ) : (U₀ k).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
    simp only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq, Nat.cast_add,
      Nat.cast_one]
    rw [← sq, hσ₁_sq k, mul_inv_cancel₀ (by positivity)]
  let L (k : ℕ) : Matrix.CompactSVD (k + 1) (k + 1) 1 := ⟨U₀ k, fun _ ↦ (k : ℝ) + 1, U₀ k⟩
  have hL_eval (k : ℕ) (i j : Fin (k + 1)) : (L k).eval i j = 1 := by
    rw [Matrix.CompactSVD.eval_apply, Fin.sum_univ_one]; simp only [L, U₀, Matrix.of_apply]
    rw [show σ₁ k * ((k : ℝ) + 1) * σ₁ k = ((k : ℝ) + 1) * (σ₁ k) ^ 2 by ring, hσ₁_sq k,
      mul_inv_cancel₀ (by positivity)]
  let gfam (k : ℕ) : Fin (k + 1) × Fin (k + 1) → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P (k : ℕ) : Measure (Fin (k + 1) × Fin (k + 1) → ℝ) := Measure.pi (gfam k)
  let X (k : ℕ) (ω : Fin (k + 1) × Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j ↦ (L k).eval i j + σ₁ k * ω (i, j)
  let θ₀ (k : ℕ) (ω : Fin (k + 1) × Fin (k + 1) → ℝ) : NoisyCompactSVD (k + 1) (k + 1) 0 :=
    ⟨⟨0, 0, 0⟩, rmsScale k (X k ω)⟩
  have hrms_pos (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : 0 < rmsScale k M :=
    Real.sqrt_pos.mpr (by positivity)
  have hex_min (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
      ∃ θ : NoisyCompactSVD (k + 1) (k + 1) 1,
        θ.U.IsOrthonormalCols ∧ θ.V.IsOrthonormalCols ∧ (1 / 2 : ℝ) * σ₁ k ≤ θ.sigma ∧
          dpdObjective (gaussianPDFReal 0 1) α θ M ≤
            dpdObjective (gaussianPDFReal 0 1) α ⟨L k, σ₁ k⟩ M := by
    let SU := {U : Matrix (Fin (k + 1)) (Fin 1) ℝ | U.IsOrthonormalCols}
    let Kset : Set (RankOneParam k) := (SU ×ˢ Set.Icc (0 : ℝ) ((k : ℝ) + 1)) ×ˢ
      (SU ×ˢ Set.Icc ((1 / 2 : ℝ) * σ₁ k) (2 * σ₁ k))
    let p₀ : RankOneParam k := ((U₀ k, (k : ℝ) + 1), (U₀ k, σ₁ k))
    have hp₀ : p₀ ∈ Kset := ⟨⟨hU₀_orth k, ⟨by positivity, le_rfl⟩⟩,
      ⟨hU₀_orth k, ⟨by linarith [hσ₁_pos k], by linarith [hσ₁_pos k]⟩⟩⟩
    let σp (r : RankOneParam k) : ℝ := max ((1 / 2 : ℝ) * σ₁ k) r.2.2
    have hσp_pos (r : RankOneParam k) : 0 < σp r :=
      lt_of_lt_of_le (mul_pos (by norm_num) (hσ₁_pos k)) (le_max_left _ _)
    have hσp_cont : Continuous σp := continuous_const.max (by fun_prop)
    have hphi : Continuous (gaussianPDFReal 0 1) := by
      rw [funext gaussianPDFReal_zero_one_eq]; fun_prop
    let obj' (r : RankOneParam k) := dpdObjective (gaussianPDFReal 0 1) α
      ⟨⟨r.1.1, fun _ ↦ r.1.2, r.2.1⟩, σp r⟩ M
    have hcont' : Continuous obj' := by
      simp_rw [obj', dpdObjective_eq_sub_avg (Nat.succ_ne_zero k) (Nat.succ_ne_zero k),
        Matrix.CompactSVD.eval_apply, Fin.sum_univ_one]
      exact ((hσp_cont.rpow_const fun r ↦ Or.inl (hσp_pos r).ne').mul continuous_const).sub
        (continuous_const.mul (continuous_finsetSum_real _ fun i _ ↦
          continuous_finsetSum_real _ fun j _ ↦
            (hσp_cont.rpow_const fun r ↦ Or.inl (hσp_pos r).ne').mul
              ((hphi.comp (continuous_abs.comp ((by fun_prop : Continuous fun r : RankOneParam k ↦
                M i j - r.1.1 i 0 * r.1.2 * r.2.1 j 0).div hσp_cont fun r ↦ (hσp_pos r).ne'))
                  ).rpow_const fun _ ↦ Or.inl (gaussianPDFReal_zero_one_pos _).ne')))
    obtain ⟨pS, hpS, hmin⟩ := (((isCompact_stiefelCol k).prod isCompact_Icc).prod
      ((isCompact_stiefelCol k).prod isCompact_Icc)).exists_isMinOn ⟨p₀, hp₀⟩ hcont'.continuousOn
    have hle : obj' pS ≤ obj' p₀ := hmin hp₀
    dsimp only [obj', σp, p₀] at hle
    rw [max_eq_right hpS.2.2.1, max_eq_right (by linarith [hσ₁_pos k])] at hle
    exact ⟨⟨⟨pS.1.1, fun _ ↦ pS.1.2, pS.2.1⟩, pS.2.2⟩, hpS.1.1, hpS.2.1, hpS.2.2.1, hle⟩
  let θ₁ (k : ℕ) (ω : Fin (k + 1) × Fin (k + 1) → ℝ) := (hex_min k (X k ω)).choose
  have hk_top : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hθ₀_ratio (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (P k).real {ω | ε ≤ σ₁ k / (θ₀ k ω).sigma}) atTop (𝓝 0) := by
    have h2σ : Tendsto (fun k : ℕ ↦ 2 * σ₁ k) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hk_top)
      rwa [mul_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (16 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (hk_top.atTop_mul_atTop₀ hk_top)))
    filter_upwards [h2σ.eventually (gt_mem_nhds hε)] with k hk_eps
    let N : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 1); have hN : 0 < N := by positivity
    have hlaw_idx (idx : Fin (k + 1) × Fin (k + 1)) :
        HasLaw (fun ω : Fin (k + 1) × Fin (k + 1) → ℝ ↦ ω idx) (gaussianReal 0 1) (P k) :=
      (measurePreserving_eval (gfam k) idx).hasLaw
    have hmem (idx) : MemLp (fun ω : Fin (k + 1) × Fin (k + 1) → ℝ ↦ ω idx) 2 (P k) :=
      (hlaw_idx idx).memLp (memLp_id_gaussianReal 2)
    let S : (Fin (k + 1) × Fin (k + 1) → ℝ) → ℝ :=
      ∑ idx : Fin (k + 1) × Fin (k + 1), fun ω ↦ ω idx
    have hS_mem : MemLp S 2 (P k) := memLp_finsetSum' _ fun idx _ ↦ hmem idx
    have hS_mean : (P k)[S] = 0 := by
      rw [show S = fun ω ↦ ∑ idx, ω idx from funext fun ω ↦ Finset.sum_apply ω _ _,
        integral_finsetSum_fun _ fun idx _ ↦ (hmem idx).integrable one_le_two]
      exact Finset.sum_eq_zero fun idx _ ↦
        ((hlaw_idx idx).integral_comp (f := id)
          aestronglyMeasurable_id).trans integral_id_gaussianReal
    have hS_var : Var[S; P k] = N := by
      rw [IndepFun.variance_sum (fun idx _ ↦ hmem idx)
        (fun i _ j _ h ↦ (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun h)]
      have hterm : ∀ idx : Fin (k + 1) × Fin (k + 1), Var[fun ω ↦ ω idx; P k] = 1 := fun idx ↦
        (hlaw_idx idx).variance_eq.trans (by simp [variance_id_gaussianReal])
      simp [N, hterm, Nat.cast_add, Nat.cast_one]
    have hsub : {ω | ε ≤ σ₁ k / (θ₀ k ω).sigma} ⊆ {ω | N * (1 / 4) ≤ |S ω - (P k)[S]|} := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; rw [hS_mean, sub_zero]; by_contra! hlt
      have hquad : N + 2 * σ₁ k * S ω ≤ ∑ i, ∑ j, (X k ω i j) ^ 2 := by
        have hsum : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (1 + 2 * σ₁ k * ω (i, j)) ≤
            ∑ i, ∑ j, (X k ω i j) ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simp only [X, Matrix.of_apply, hL_eval]; nlinarith [sq_nonneg (σ₁ k * ω (i, j))]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one] at hsum
        rw [← Fintype.sum_prod_type' (fun i j ↦ ω (i, j)),
          ← Finset.sum_apply ω Finset.univ (fun idx (w : Fin (k + 1) × Fin (k + 1) → ℝ) ↦ w idx)]
          at hsum
        simpa only [N, S, mul_one, mul_assoc] using hsum
      have h2s : -(N / 2) ≤ 2 * σ₁ k * S ω := by
        nlinarith [(abs_lt.mp hlt).1, hσ₁_pos k, hσ₁_le k]
      have hrms_ge : 1 / 2 ≤ (θ₀ k ω).sigma := by
        dsimp only [θ₀, rmsScale]
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        have hdiv : (1 / 2 : ℝ) ≤ (1 / N) * ∑ i, ∑ j, (X k ω i j) ^ 2 := by
          rw [one_div_mul_eq_div, le_div_iff₀ hN]; linarith
        dsimp only [N] at hdiv; linarith [sq_nonneg ((k : ℝ) + 1)⁻¹]
      have hdiv_le : σ₁ k / (θ₀ k ω).sigma ≤ 2 * σ₁ k := by
        rw [div_le_iff₀ (hrms_pos k (X k ω))]
        linarith [mul_le_mul_of_nonneg_left hrms_ge (by linarith [hσ₁_pos k] : 0 ≤ 2 * σ₁ k)]
      linarith
    refine (measureReal_mono hsub (measure_ne_top (P k) _)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq hS_mem (by positivity))).trans ?_)
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), hS_var]
    exact le_of_eq (by field_simp [hN.ne']; ring)
  have hcons := rank_selection_consistency_one_normal (P := P) (E := fun _ idx ↦ Function.eval idx)
    (θ₀ := θ₀) (θ₁ := θ₁) (by simpa only [Nat.cast_add, Nat.cast_one] using hk_top)
    (tendsto_const_nhds.congr fun k ↦ (div_self (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)).symm)
    zero_lt_one hα L hσ₁_pos (fun _ ↦ iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun k idx ↦ (measurePreserving_eval (gfam k) idx).hasLaw)
    (fun k ω ↦ hrms_pos k (X k ω)) hθ₀_ratio (a := 1 / 2) (by norm_num)
    (fun k ω ↦ (hex_min k (X k ω)).choose_spec.2.2.1)
    (fun k ω ↦ (hex_min k (X k ω)).choose_spec.2.2.2)
  refine ⟨L, σ₁, θ₀, θ₁, fun k ↦ ⟨Matrix.CompactSVD.isCompactSVD_def _ _ |>.mpr
      ⟨hU₀_orth k, hU₀_orth k, fun _ ↦ by dsimp [L]; positivity, rfl⟩,
    by dsimp [L]; positivity, hσ₁_pos k, by rw [hσ₁_sq k, Real.sqrt_mul_self (by positivity),
      one_div]⟩, fun k ω ↦ ⟨hrms_pos k (X k ω), (hex_min k (X k ω)).choose_spec.1,
      (hex_min k (X k ω)).choose_spec.2.1, (hex_min k (X k ω)).choose_spec.2.2.1⟩,
    hθ₀_ratio, fun k ω ↦ (hex_min k (X k ω)).choose_spec.2.2.2, hcons⟩

end Papers.arxiv_2510_19583
