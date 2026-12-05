module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.CollapseLinearRMT

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Linear GLM Replica-Symmetric Saddle Point and RMT Consistency

This module formalizes the GLM replica-symmetric consistency result at the end of Section 4.3
(`main.tex:330–332`) of George, Veiga, and Macris (`arXiv:2502.04339v1`):

- Closed-form channel free energy `linearPsi` (`Ψ(q) = -1/2 - (1/2) log(2 π (a² (m² + ρ - q) + h))`)
  derived by exact Gaussian integration (`integral_gaussianPDFReal_linearChannel` and
  `integral_log_linearChannel_eq_linearPsi`).
- Exact 2D minimax saddle-point evaluation of `fStarLinear` (`f^*(t)`) via the Tulino–Verdú
  Shannon transform (`fStarLinear_eq_tulinoVerdu`), together with `EReal` closed-interval
  equivalence (`iSup_iInf_linearReplicaFun_Icc_ereal_eq`).
- Proof that `α + (1/2) log(2 π h_t) + β f^*(t)` agrees identically with the random-matrix
  Marchenko–Pastur free energy `-(1/2) + α - (1/2) V_{β⁻¹}(η_t ρ)`
  (`linearReplica_rmt_consistency` and `linearReplica_rmt_consistency_tulinoVerdu`).

## Source correspondence

- `main.tex` (Section 4.3, lines 330–332; cf. lines 278–293).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_04339

/-! ### GLM replica-symmetric consistency with the random-matrix calculation -/

section GLMConsistency

/-- Closed-form GLM effective channel integral `Ψ(q) = -1/2 - (1/2) log(2 π (a² (m² + ρ - q) + h))`
for linear activation `φ = id` (`main.tex:331`). -/
@[expose] def linearPsi (ρ m a h q : ℝ) : ℝ :=
  -(1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a ^ 2 * (m ^ 2 + ρ - q) + h))

/-- Unfolding lemma for `linearPsi`. -/
theorem linearPsi_def (ρ m a h q : ℝ) :
    linearPsi ρ m a h q =
      -(1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a ^ 2 * (m ^ 2 + ρ - q) + h)) := rfl

/-- GLM replica-symmetric potential `f_RS(q, r) = ψ(r) + β⁻¹ Ψ(q) - r q / 2` for linear
activation `φ = id` (`main.tex:284, 292, 331`). -/
@[expose] def linearReplicaFun (β ρ m a h q r : ℝ) : ℝ :=
  (r * (m ^ 2 + ρ) / 2 - Real.log (1 + r * ρ) / 2) + β⁻¹ * linearPsi ρ m a h q - r * q / 2

/-- Unfolding lemma for `linearReplicaFun`. -/
theorem linearReplicaFun_def (β ρ m a h q r : ℝ) :
    linearReplicaFun β ρ m a h q r =
      (r * (m ^ 2 + ρ) / 2 - Real.log (1 + r * ρ) / 2) +
        β⁻¹ * linearPsi ρ m a h q - r * q / 2 := rfl

/-- Replica-symmetric saddle value `sup_{q ∈ [0, m² + ρ)} inf_{r ≥ 0} f_RS(q, r)` for linear
activation `φ = id` (`main.tex:279, 331`; the open right endpoint avoids Mathlib `Real.sInf`
totalization to `0`, and `iSup_iInf_linearReplicaFun_Icc_ereal_eq` proves equivalence with the
closed interval `[0, m² + ρ]` over `EReal`). -/
@[expose] def fStarLinear (β ρ m a h : ℝ) : ℝ :=
  sSup ((fun q ↦ sInf ((fun r ↦ linearReplicaFun β ρ m a h q r) '' Set.Ici 0)) ''
    Set.Ico 0 (m ^ 2 + ρ))

/-- Unfolding lemma for `fStarLinear`. -/
theorem fStarLinear_def (β ρ m a h : ℝ) :
    fStarLinear β ρ m a h =
      sSup ((fun q ↦ sInf ((fun r ↦ linearReplicaFun β ρ m a h q r) '' Set.Ici 0)) ''
        Set.Ico 0 (m ^ 2 + ρ)) := rfl

/-- Inner Gaussian channel integral of `Ψ(q)` at `φ = id` (`main.tex:290, 331`). -/
theorem integral_gaussianPDFReal_linearChannel {ρ m a h q : ℝ} (hh : 0 < h)
    (hq : q ∈ Set.Icc 0 (m ^ 2 + ρ)) (v y₀ : ℝ) :
    ∫ w : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 1 w *
          ProbabilityTheory.gaussianPDFReal
            (a * (Real.sqrt q * v + Real.sqrt (m ^ 2 + ρ - q) * w)) (⟨h, hh.le⟩ : ℝ≥0) y₀ =
      ProbabilityTheory.gaussianPDFReal (a * Real.sqrt q * v)
        (⟨a ^ 2 * (m ^ 2 + ρ - q) + h,
          by linarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hq.2)]⟩ : ℝ≥0) y₀ := by
  have hv_nn : 0 ≤ m ^ 2 + ρ - q := sub_nonneg.mpr hq.2
  set s : ℝ := a * Real.sqrt (m ^ 2 + ρ - q)
  set D : ℝ := a ^ 2 * (m ^ 2 + ρ - q) + h
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hD_eq : s ^ 2 + h = D := by
    dsimp only [s, D]; rw [mul_pow, Real.sq_sqrt hv_nn]
  set u : ℝ := y₀ - a * Real.sqrt q * v
  set κ : ℝ := 1 + s ^ 2 / h
  set βc : ℝ := s * u / h
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hκ_eq : κ = D / h := by dsimp only [κ]; rw [← hD_eq]; field_simp [hh.ne']; ring
  have hpoint : ∀ w : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 1 w *
        ProbabilityTheory.gaussianPDFReal
          (a * (Real.sqrt q * v + Real.sqrt (m ^ 2 + ρ - q) * w)) (⟨h, hh.le⟩ : ℝ≥0) y₀ =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * h))⁻¹ *
        Real.exp (-u ^ 2 / (2 * h))) *
        Real.exp (-(κ / 2) * w ^ 2 + βc * w) := fun w ↦ by
    simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    change (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi * h))⁻¹ *
          Real.exp (-(y₀ - a * (Real.sqrt q * v + Real.sqrt (m ^ 2 + ρ - q) * w)) ^ 2 /
            (2 * h))) = _
    rw [show y₀ - a * (Real.sqrt q * v + Real.sqrt (m ^ 2 + ρ - q) * w) = u - s * w by
      dsimp only [u, s]; ring]
    have hexp : -u ^ 2 / (2 * h) + (-(κ / 2) * w ^ 2 + βc * w) =
        -w ^ 2 / 2 + -(u - s * w) ^ 2 / (2 * h) := by
      dsimp only [κ, βc]; field_simp [hh.ne']; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi * h))⁻¹ * Real.exp (-(u - s * w) ^ 2 / (2 * h)))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * h))⁻¹) *
            (Real.exp (-w ^ 2 / 2) * Real.exp (-(u - s * w) ^ 2 / (2 * h))) := by ring
      _ = _ := by rw [← Real.exp_add, ← hexp, Real.exp_add]; ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_exp_neg_half_mul_sq_add_mul hκ_pos]
  have hpre :
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * h))⁻¹ *
          Real.sqrt (2 * Real.pi / κ) = (Real.sqrt (2 * Real.pi * D))⁻¹ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) h, hκ_eq,
      Real.sqrt_div hD_pos.le, Real.sqrt_mul (by positivity) D]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hh_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    have hD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    field_simp [hpi, hh_ne, hD_ne]
  have hexp_final :
      Real.exp (-u ^ 2 / (2 * h)) * Real.exp (βc ^ 2 / (2 * κ)) =
        Real.exp (-(y₀ - a * Real.sqrt q * v) ^ 2 / (2 * D)) := by
    rw [← Real.exp_add]; congr 1
    dsimp only [βc]; rw [hκ_eq, show y₀ - a * Real.sqrt q * v = u from rfl]
    field_simp [hh.ne', hD_pos.ne']; linear_combination u ^ 2 * hD_eq
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * h))⁻¹ *
        Real.exp (-u ^ 2 / (2 * h)) * (Real.sqrt (2 * Real.pi / κ) * Real.exp (βc ^ 2 / (2 * κ)))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * h))⁻¹ *
          Real.sqrt (2 * Real.pi / κ)) *
          (Real.exp (-u ^ 2 / (2 * h)) * Real.exp (βc ^ 2 / (2 * κ))) := by ring
    _ = _ := by rw [hpre, hexp_final]; rfl

/-- **Exact evaluation of GLM `Ψ(q)` at `φ = id`** (`main.tex:290, 331`):
the Gaussian expectation over independent `(V, W, Z) ~ N(0, 1)³` with
`Y₀ = a (√q V + √(m² + ρ - q) W) + √h Z` equals `linearPsi ρ m a h q`. -/
theorem integral_log_linearChannel_eq_linearPsi {ρ m a h q : ℝ} (hh : 0 < h)
    (hq : q ∈ Set.Icc 0 (m ^ 2 + ρ)) :
    ∫ p : ℝ × ℝ × ℝ,
        Real.log (∫ w : ℝ,
          ProbabilityTheory.gaussianPDFReal 0 1 w *
            ProbabilityTheory.gaussianPDFReal
              (a * (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * w)) (⟨h, hh.le⟩ : ℝ≥0)
              (a * (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) +
                Real.sqrt h * p.2.2))
        ∂((ProbabilityTheory.gaussianReal 0 1).prod
          ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) =
      linearPsi ρ m a h q := by
  have hv_nn : 0 ≤ m ^ 2 + ρ - q := sub_nonneg.mpr hq.2
  set D : ℝ := a ^ 2 * (m ^ 2 + ρ - q) + h
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set s : ℝ := a * Real.sqrt (m ^ 2 + ρ - q)
  have hD_eq : s ^ 2 + h = D := by dsimp only [s, D]; rw [mul_pow, Real.sq_sqrt hv_nn]
  have hpoint : ∀ p : ℝ × ℝ × ℝ,
      Real.log (∫ w : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 1 w *
          ProbabilityTheory.gaussianPDFReal
            (a * (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * w)) (⟨h, hh.le⟩ : ℝ≥0)
            (a * (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) +
              Real.sqrt h * p.2.2)) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * D) -
        (s * p.2.1 + Real.sqrt h * p.2.2) ^ 2 / (2 * D) := fun p ↦ by
    rw [integral_gaussianPDFReal_linearChannel hh hq p.1 _]
    change Real.log ((Real.sqrt (2 * Real.pi * D))⁻¹ *
        Real.exp (-((a * (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) +
          Real.sqrt h * p.2.2) - a * Real.sqrt q * p.1) ^ 2 / (2 * D))) = _
    rw [show (a * (Real.sqrt q * p.1 + Real.sqrt (m ^ 2 + ρ - q) * p.2.1) + Real.sqrt h * p.2.2) -
          a * Real.sqrt q * p.1 = s * p.2.1 + Real.sqrt h * p.2.2 by dsimp only [s]; ring,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (Real.exp_pos _).ne', Real.log_inv, Real.sqrt_eq_rpow,
      Real.log_rpow (by positivity), Real.log_exp]
    ring
  simp_rw [hpoint]
  let g1 : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hg1_mean : ∫ x : ℝ, x ∂g1 = 0 := ProbabilityTheory.integral_id_gaussianReal
  have hg1_sq : ∫ x : ℝ, x ^ 2 ∂g1 = 1 := by
    simpa [g1] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hg1_mem1 : Integrable (fun x : ℝ ↦ x) g1 :=
    (ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hg1_mem2 : Integrable (fun x : ℝ ↦ x ^ 2) g1 :=
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hsq_h : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hprod_int : ∫ p : ℝ × ℝ, (s * p.1 + Real.sqrt h * p.2) ^ 2 ∂(g1.prod g1) = D := by
    have hexpand : ∀ p : ℝ × ℝ, (s * p.1 + Real.sqrt h * p.2) ^ 2 =
        s ^ 2 * p.1 ^ 2 + (2 * s * Real.sqrt h * (p.1 * p.2) + h * p.2 ^ 2) := fun p ↦ by
      calc (s * p.1 + Real.sqrt h * p.2) ^ 2
          = s ^ 2 * p.1 ^ 2 + (2 * s * Real.sqrt h * (p.1 * p.2) + Real.sqrt h ^ 2 * p.2 ^ 2) := by
              ring
        _ = _ := by rw [hsq_h]
    simp_rw [hexpand]
    have hi1 : Integrable (fun p : ℝ × ℝ ↦ s ^ 2 * p.1 ^ 2) (g1.prod g1) :=
      (hg1_mem2.comp_fst (ν := g1)).const_mul _
    have hi2 : Integrable (fun p : ℝ × ℝ ↦ 2 * s * Real.sqrt h * (p.1 * p.2)) (g1.prod g1) :=
      (hg1_mem1.mul_prod hg1_mem1).const_mul _
    have hi3 : Integrable (fun p : ℝ × ℝ ↦ h * p.2 ^ 2) (g1.prod g1) :=
      (hg1_mem2.comp_snd (μ := g1)).const_mul _
    rw [MeasureTheory.integral_add
        (f := fun p : ℝ × ℝ ↦ s ^ 2 * p.1 ^ 2)
        (g := fun p : ℝ × ℝ ↦ 2 * s * Real.sqrt h * (p.1 * p.2) + h * p.2 ^ 2)
        hi1 (hi2.add hi3),
      MeasureTheory.integral_add
        (f := fun p : ℝ × ℝ ↦ 2 * s * Real.sqrt h * (p.1 * p.2))
        (g := fun p : ℝ × ℝ ↦ h * p.2 ^ 2) hi2 hi3,
      integral_const_mul, integral_const_mul, integral_const_mul,
      MeasureTheory.integral_fun_fst (fun x : ℝ ↦ x ^ 2),
      MeasureTheory.integral_fun_snd (fun y : ℝ ↦ y ^ 2),
      MeasureTheory.integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)]
    simp only [probReal_univ, one_smul, hg1_mean, hg1_sq]; linarith [hD_eq]
  have hi_quad : Integrable (fun p : ℝ × ℝ ↦ (s * p.1 + Real.sqrt h * p.2) ^ 2 / (2 * D))
      (g1.prod g1) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (2 * s ^ 2 * p.1 ^ 2 + 2 * h * p.2 ^ 2) / (2 * D))
        (g1.prod g1) :=
      (((hg1_mem2.comp_fst (ν := g1)).const_mul _).add
        ((hg1_mem2.comp_snd (μ := g1)).const_mul _)).div_const _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (s * p.1 - Real.sqrt h * p.2), hsq_h]) (by positivity)
  rw [integral_sub (integrable_const _) (hi_quad.comp_snd (μ := g1)), integral_const,
    probReal_univ, one_smul,
    MeasureTheory.integral_fun_snd (fun p : ℝ × ℝ ↦ (s * p.1 + Real.sqrt h * p.2) ^ 2 / (2 * D)),
    probReal_univ, one_smul, integral_div, hprod_int, linearPsi_def]
  change -(1 / 2 : ℝ) * Real.log (2 * Real.pi * D) - D / (2 * D) =
    -(1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * D)
  field_simp [hD_pos.ne']; ring

/-- At the right endpoint `q = m² + ρ`, `r ↦ linearReplicaFun β ρ m a h q r` is unbounded below
on `[0, ∞)` whenever `ρ > 0`. -/
theorem linearReplicaFun_not_bddBelow_at_endpoint {β ρ m a h : ℝ} (hρ : 0 < ρ) :
    ¬ BddBelow ((fun r ↦ linearReplicaFun β ρ m a h (m ^ 2 + ρ) r) '' Set.Ici 0) := by
  rintro ⟨B, hB⟩
  set C : ℝ := β⁻¹ * linearPsi ρ m a h (m ^ 2 + ρ)
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (Real.exp (2 * (C - B + 1)))
  have hr₀_ge1 : (1 : ℝ) ≤ r₀ :=
    Nat.one_le_cast.mpr (Nat.cast_pos.mp ((Real.exp_pos _).trans hr₀))
  let r : ℝ := ((r₀ : ℝ) - 1) / ρ
  have hle : B ≤ linearReplicaFun β ρ m a h (m ^ 2 + ρ) r :=
    hB ⟨r, div_nonneg (sub_nonneg.mpr hr₀_ge1) hρ.le, rfl⟩
  have heval : linearReplicaFun β ρ m a h (m ^ 2 + ρ) r = C - Real.log (r₀ : ℝ) / 2 := by
    have h1r : 1 + r * ρ = (r₀ : ℝ) := by dsimp only [r]; field_simp [hρ.ne']; ring
    rw [linearReplicaFun_def, h1r]; dsimp only [C]; ring
  have hlog_gt : 2 * (C - B + 1) < Real.log (r₀ : ℝ) := by
    rw [← Real.log_exp (2 * (C - B + 1))]; exact Real.log_lt_log (Real.exp_pos _) hr₀
  rw [heval] at hle; linarith

private lemma inf_linearReplicaFun_of_lt_eq {β ρ m a h q : ℝ} (hρ : 0 < ρ)
    (hq : q < m ^ 2 + ρ) :
    IsLeast ((fun r ↦ linearReplicaFun β ρ m a h q r) '' Set.Ici 0)
      (if m ^ 2 ≤ q then
        (1 / 2 : ℝ) * (1 - (m ^ 2 + ρ - q) / ρ + Real.log ((m ^ 2 + ρ - q) / ρ)) +
          β⁻¹ * linearPsi ρ m a h q
      else β⁻¹ * linearPsi ρ m a h q) := by
  let v : ℝ := m ^ 2 + ρ - q
  have hv_pos : 0 < v := sub_pos.mpr hq
  have hval : ∀ r : ℝ, linearReplicaFun β ρ m a h q r =
      (1 / 2 : ℝ) * (r * v - Real.log (1 + r * ρ)) + β⁻¹ * linearPsi ρ m a h q := fun r ↦ by
    rw [linearReplicaFun_def]; dsimp only [v]; ring
  by_cases hm : m ^ 2 ≤ q
  · have hv_le : v ≤ ρ := by dsimp only [v]; linarith
    let rStar : ℝ := v⁻¹ - ρ⁻¹
    have h1rStar : 1 + rStar * ρ = ρ / v := by
      dsimp only [rStar]; field_simp [hv_pos.ne', hρ.ne']; ring
    have hrStar_val : linearReplicaFun β ρ m a h q rStar =
        (1 / 2 : ℝ) * (1 - v / ρ + Real.log (v / ρ)) + β⁻¹ * linearPsi ρ m a h q := by
      rw [hval, h1rStar, Real.log_div hρ.ne' hv_pos.ne', Real.log_div hv_pos.ne' hρ.ne',
        show rStar * v = 1 - v / ρ by dsimp only [rStar]; field_simp [hv_pos.ne', hρ.ne']]
      ring
    simp only [hm, ↓reduceIte]
    refine ⟨⟨rStar, sub_nonneg.mpr (inv_anti₀ hv_pos hv_le), hrStar_val⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩; dsimp only; rw [hval]
    have h1r : 0 < 1 + r * ρ := by linarith [mul_nonneg (Set.mem_Ici.mp hr) hρ.le]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (v / ρ) * (1 + r * ρ) by positivity)
    rw [Real.log_mul (div_pos hv_pos hρ).ne' h1r.ne'] at hlog
    have halg : (v / ρ) * (1 + r * ρ) - 1 = r * v - (1 - v / ρ) := by field_simp [hρ.ne']; ring
    dsimp only [v] at hlog halg ⊢; linarith
  · have hv_ge : ρ ≤ v := by dsimp only [v]; linarith
    simp only [hm, ↓reduceIte]
    refine ⟨⟨0, le_rfl, by dsimp only; rw [hval]; simp⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩; dsimp only; rw [hval]
    have hr_nn : 0 ≤ r := Set.mem_Ici.mp hr
    have h1r : 0 < 1 + r * ρ := by linarith [mul_nonneg hr_nn hρ.le]
    linarith [Real.log_le_sub_one_of_pos h1r, mul_le_mul_of_nonneg_left hv_ge hr_nn]

/-- Explicit evaluation of `inf_{r ≥ 0} linearReplicaFun β ρ m a h q r` for `q < m² + ρ`. -/
theorem sInf_linearReplicaFun_Ici_of_lt {β ρ m a h q : ℝ} (hρ : 0 < ρ)
    (hq : q < m ^ 2 + ρ) :
    sInf ((fun r ↦ linearReplicaFun β ρ m a h q r) '' Set.Ici 0) =
      if m ^ 2 ≤ q then
        (1 / 2 : ℝ) * (1 - (m ^ 2 + ρ - q) / ρ + Real.log ((m ^ 2 + ρ - q) / ρ)) +
          β⁻¹ * linearPsi ρ m a h q
      else β⁻¹ * linearPsi ρ m a h q :=
  (inf_linearReplicaFun_of_lt_eq hρ hq).csInf_eq

private lemma tulinoVerdu_saddle_params {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    let F := ProbabilityTheory.tulinoVerduAux x β
    let A1 := 1 + x - F / 4
    let A2 := 1 + β * x - F / 4
    0 < A1 ∧ 1 < A1 ∧ 0 < A2 ∧ A1 + β * x = A1 * A2 ∧
      (1 - A1⁻¹ = F / (4 * (β * x))) ∧ (1 + β * x * A1⁻¹ = A2) ∧
      ((β * x) * A1⁻¹ ^ 2 + (1 - β * x * (1 - β⁻¹)) * A1⁻¹ - 1 = 0) := by
  intro F A1 A2
  set D := (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β
  have hD_pos : 0 < D := by
    have : 0 ≤ x ^ 2 * (1 - β) ^ 2 := by positivity
    have : 0 < 2 * x * (1 + β) := by positivity
    linarith [show D = 1 + 2 * x * (1 + β) + x ^ 2 * (1 - β) ^ 2 by dsimp only [D]; ring]
  set R := Real.sqrt D
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hD_pos
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hF_eq : F = 2 * (1 + x * (1 + β) - R) := by
    have hp_nn : 0 ≤ x * (1 + Real.sqrt β) ^ 2 + 1 := by positivity
    have hq_nn : 0 ≤ x * (1 - Real.sqrt β) ^ 2 + 1 := by positivity
    have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
    have hprod_eq : (x * (1 + Real.sqrt β) ^ 2 + 1) * (x * (1 - Real.sqrt β) ^ 2 + 1) = D := by
      dsimp only [D]; calc (x * (1 + Real.sqrt β) ^ 2 + 1) * (x * (1 - Real.sqrt β) ^ 2 + 1)
          = x ^ 2 * (1 - Real.sqrt β ^ 2) ^ 2 + x * (2 + 2 * Real.sqrt β ^ 2) + 1 := by ring
        _ = (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β := by rw [hsqβ]; ring
    have hsum_eq : (x * (1 + Real.sqrt β) ^ 2 + 1) + (x * (1 - Real.sqrt β) ^ 2 + 1) =
        2 * (1 + x * (1 + β)) := by
      calc (x * (1 + Real.sqrt β) ^ 2 + 1) + (x * (1 - Real.sqrt β) ^ 2 + 1)
          = x * (2 + 2 * Real.sqrt β ^ 2) + 2 := by ring
        _ = 2 * (1 + x * (1 + β)) := by rw [hsqβ]; ring
    dsimp only [F]
    rw [ProbabilityTheory.tulinoVerduAux_def, sub_sq, Real.sq_sqrt hp_nn, Real.sq_sqrt hq_nn,
      mul_assoc 2, ← Real.sqrt_mul hp_nn, hprod_eq]
    change _ = 2 * (1 + x * (1 + β) - R); linarith [hsum_eq]
  have hA1_eq : A1 = (1 + x * (1 - β) + R) / 2 := by dsimp only [A1]; rw [hF_eq]; ring
  have hA2_eq : A2 = (1 + x * (β - 1) + R) / 2 := by dsimp only [A2]; rw [hF_eq]; ring
  have h1_lt_A1 : 1 < A1 := by
    have hgt : |1 - x * (1 - β)| < R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_pos.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [hR_sq]; linarith [show D - (1 - x * (1 - β)) ^ 2 = 4 * x by dsimp only [D]; ring]
    rw [hA1_eq]; linarith [(le_abs_self (1 - x * (1 - β))).trans_lt hgt]
  have hA1_pos : 0 < A1 := zero_lt_one.trans h1_lt_A1
  have hA2_pos : 0 < A2 := by
    have hgt : |1 + x * (β - 1)| < R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_pos.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [hR_sq]; linarith [show D - (1 + x * (β - 1)) ^ 2 = 4 * x by dsimp only [D]; ring]
    rw [hA2_eq]; linarith [(neg_le_abs (1 + x * (β - 1))).trans_lt hgt]
  have hsum_prod : A1 + β * x = A1 * A2 := by
    have hA1A2 : A1 * A2 = (1 + x * (1 + β) + R) / 2 := by
      rw [hA1_eq, hA2_eq, show ((1 + x * (1 - β) + R) / 2) * ((1 + x * (β - 1) + R) / 2) =
        (1 + 2 * R + R ^ 2 - x ^ 2 * (1 - β) ^ 2) / 4 by ring, hR_sq]
      dsimp only [D]; ring
    rw [hA1A2, hA1_eq]; ring
  have h1_sub : 1 - A1⁻¹ = F / (4 * (β * x)) := by
    have hinv : A1⁻¹ = (A2 - 1) / (β * x) := by
      field_simp [hA1_pos.ne', hβ.ne', hx.ne']; linarith [hsum_prod]
    rw [hinv]; dsimp only [A2]; field_simp [hβ.ne', hx.ne']; ring
  have h1_add : 1 + β * x * A1⁻¹ = A2 := by field_simp [hA1_pos.ne']; linarith [hsum_prod]
  have hquad : (β * x) * A1⁻¹ ^ 2 + (1 - β * x * (1 - β⁻¹)) * A1⁻¹ - 1 = 0 := by
    have hmul : A1 * (A1 - (1 + x * (1 - β))) = β * x := by
      rw [hA1_eq, show ((1 + x * (1 - β) + R) / 2) * ((1 + x * (1 - β) + R) / 2 -
        (1 + x * (1 - β))) = (R ^ 2 - (1 + x * (1 - β)) ^ 2) / 4 by ring, hR_sq]
      dsimp only [D]; ring
    have hpoly : (β * x) + (1 - β * x * (1 - β⁻¹)) * A1 - A1 ^ 2 = 0 := by
      have h2 : (1 - β * x * (1 - β⁻¹)) * A1 = A1 - (A1 * (β * x) - A1 * x) := by
        field_simp [hβ.ne']
      linarith [hmul, h2]
    calc (β * x) * A1⁻¹ ^ 2 + (1 - β * x * (1 - β⁻¹)) * A1⁻¹ - 1
        = ((β * x) + (1 - β * x * (1 - β⁻¹)) * A1 - A1 ^ 2) * A1⁻¹ ^ 2 := by
          field_simp [hA1_pos.ne']
      _ = 0 := by rw [hpoly, zero_mul]
  exact ⟨hA1_pos, h1_lt_A1, hA2_pos, hsum_prod, h1_sub, h1_add, hquad⟩

private lemma max_saddle_1d_fun {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    let F := ProbabilityTheory.tulinoVerduAux (η / β) β
    let uStar := (1 + η / β - F / 4)⁻¹
    0 < uStar ∧ uStar < 1 ∧
      (∀ u : ℝ, 0 < u →
        1 - u + Real.log u - β⁻¹ * Real.log (1 + η * u) ≤
          1 - uStar + Real.log uStar - β⁻¹ * Real.log (1 + η * uStar)) := by
  have hp := tulinoVerdu_saddle_params hβ (div_pos hη hβ)
  dsimp only at hp; rcases hp with ⟨hA1_pos, h1_lt_A1, _, _, _, _, hquad⟩
  set uStar := (1 + η / β - ProbabilityTheory.tulinoVerduAux (η / β) β / 4)⁻¹
  have hu_pos : 0 < uStar := inv_pos.mpr hA1_pos
  have hu_lt1 : uStar < 1 := inv_lt_one_of_one_lt₀ h1_lt_A1
  rw [show β * (η / β) = η by field_simp [hβ.ne']] at hquad
  let k : ℝ → ℝ := fun u ↦ 1 - u + Real.log u - β⁻¹ * Real.log (1 + η * u)
  let Q : ℝ → ℝ := fun u ↦ -η * u ^ 2 + (η * (1 - β⁻¹) - 1) * u + 1
  have hQ_eq : ∀ u : ℝ, Q u = -(u - uStar) * (η * u + uStar⁻¹) := fun u ↦ by
    have hq_u : η * uStar + (1 - η * (1 - β⁻¹)) - uStar⁻¹ = 0 := by
      calc η * uStar + (1 - η * (1 - β⁻¹)) - uStar⁻¹
          = (η * uStar ^ 2 + (1 - η * (1 - β⁻¹)) * uStar - 1) * uStar⁻¹ := by
            field_simp [hu_pos.ne']
        _ = 0 := by rw [hquad, zero_mul]
    have hdiff : Q u - -(u - uStar) * (η * u + uStar⁻¹) =
        -u * (η * uStar + (1 - η * (1 - β⁻¹)) - uStar⁻¹) + (1 - uStar * uStar⁻¹) := by
      dsimp only [Q]; ring
    rw [mul_inv_cancel₀ hu_pos.ne', sub_self, add_zero, hq_u, mul_zero, sub_eq_zero] at hdiff
    exact hdiff
  have hk_deriv : ∀ u : ℝ, 0 < u → HasDerivAt k (Q u / (u * (1 + η * u))) u := fun u hu ↦ by
    have h1u : 0 < 1 + η * u := by positivity
    have hd1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd3 : HasDerivAt (fun v : ℝ ↦ β⁻¹ * Real.log (1 + η * v))
        (β⁻¹ * (η / (1 + η * u))) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ 1 + η * v) η u := by
        simpa using ((hasDerivAt_id u).const_mul η).const_add 1
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using (hlin.log h1u.ne').const_mul β⁻¹
    convert (hd1.add (Real.hasDerivAt_log hu.ne')).sub hd3 using 1
    dsimp only [Q]; field_simp [hu.ne', h1u.ne', hβ.ne']; ring
  have hk_cont : ContinuousOn k (Set.Ioi 0) :=
    (((continuousOn_const.sub continuousOn_id).add
      (continuousOn_id.log fun u hu ↦ (mem_Ioi.mp hu).ne')).sub
      (continuousOn_const.mul ((continuousOn_const.add
        (continuousOn_const.mul continuousOn_id)).log fun u hu ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, id_eq]
        exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_pos hη (mem_Ioi.mp hu)).le).ne')))
  have hmono : MonotoneOn k (Set.Ioc 0 uStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 uStar) (hk_cont.mono Set.Ioc_subset_Ioi_self)
      (fun u hu ↦ (hk_deriv u (interior_subset hu).1).differentiableAt.differentiableWithinAt) ?_
    intro u hu; rw [interior_Ioc] at hu; have hu1 : 0 < u := mem_Ioi.mp hu.1
    rw [(hk_deriv u hu1).deriv, hQ_eq]
    exact div_nonneg (mul_nonneg (by linarith [hu.2])
      (add_pos_of_nonneg_of_pos (mul_nonneg hη.le hu1.le) (inv_pos.mpr hu_pos)).le)
      (mul_nonneg hu1.le (by positivity : (0 : ℝ) ≤ 1 + η * u))
  have hanti : AntitoneOn k (Set.Ici uStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici uStar)
      (hk_cont.mono (fun u hu ↦ hu_pos.trans_le hu))
      (fun u hu ↦ (hk_deriv u
        (hu_pos.trans_le (interior_subset hu))).differentiableAt.differentiableWithinAt) ?_
    intro u hu; rw [interior_Ici] at hu; have hu1 : 0 < u := hu_pos.trans (mem_Ioi.mp hu)
    rw [(hk_deriv u hu1).deriv, hQ_eq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ioi.mp hu])
        (add_pos_of_nonneg_of_pos (mul_nonneg hη.le hu1.le) (inv_pos.mpr hu_pos)).le)
      (mul_nonneg hu1.le (by positivity : (0 : ℝ) ≤ 1 + η * u))
  refine ⟨hu_pos, hu_lt1, fun u hu ↦ ?_⟩
  rcases le_or_gt u uStar with hle | hgt
  · exact hmono ⟨hu, hle⟩ ⟨hu_pos, le_rfl⟩ hle
  · exact hanti (Set.mem_Ici.mpr le_rfl) hgt.le hgt.le

private lemma fStarLinear_isGreatest {β ρ m t : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ht : 0 < t) :
    let a := ouSignalScale t
    let h := ouNoiseVar t
    let η := ouSnr t
    let F := ProbabilityTheory.tulinoVerduAux ((η * ρ) / β) β
    let uStar := (1 + (η * ρ) / β - F / 4)⁻¹
    let qStar := m ^ 2 + ρ * (1 - uStar)
    qStar ∈ Set.Ico (0 : ℝ) (m ^ 2 + ρ) ∧
      IsGreatest ((fun q ↦ sInf ((fun r ↦ linearReplicaFun β ρ m a h q r) '' Set.Ici 0)) ''
          Set.Ico 0 (m ^ 2 + ρ))
        (-(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h) +
          ProbabilityTheory.marchenkoPasturShannonTransform β⁻¹ (η * ρ))) := by
  intro a h η F uStar qStar
  have hh : 0 < h := ouNoiseVar_pos ht
  have hη : 0 < η := by
    dsimp only [η]; rw [ouSnr_def]; exact div_pos (sq_pos_of_pos (ouSignalScale_pos t)) hh
  have hηρ : 0 < η * ρ := mul_pos hη hρ
  have hp := tulinoVerdu_saddle_params hβ (div_pos hηρ hβ)
  dsimp only at hp; rcases hp with ⟨_, _, _, _, h1_sub, h1_add, _⟩
  have hmax := max_saddle_1d_fun hβ hηρ
  dsimp only at hmax; rcases hmax with ⟨hu_pos, hu_lt1, hu_max⟩
  have hqStar_mem : qStar ∈ Set.Ico (0 : ℝ) (m ^ 2 + ρ) :=
    ⟨by nlinarith [sq_nonneg m, mul_pos hρ (sub_pos.mpr hu_lt1)],
      by dsimp only [qStar]; nlinarith [mul_pos hρ hu_pos]⟩
  have hval_eval : ∀ u : ℝ, 0 < u →
      (1 / 2 : ℝ) * (1 - u + Real.log u) + β⁻¹ * linearPsi ρ m a h (m ^ 2 + ρ * (1 - u)) =
        -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h)) +
          (1 / 2 : ℝ) * (1 - u + Real.log u - β⁻¹ * Real.log (1 + (η * ρ) * u)) := fun u hu ↦ by
    have halg : a ^ 2 * (m ^ 2 + ρ - (m ^ 2 + ρ * (1 - u))) + h = h * (1 + (η * ρ) * u) := by
      dsimp only [η]; rw [ouSnr_def]
      change a ^ 2 * (m ^ 2 + ρ - (m ^ 2 + ρ * (1 - u))) + h = h * (1 + (a ^ 2 / h * ρ) * u)
      field_simp [hh.ne']; ring
    rw [linearPsi_def, halg, show 2 * Real.pi * (h * (1 + (η * ρ) * u)) =
        (2 * Real.pi * h) * (1 + (η * ρ) * u) by ring,
      Real.log_mul (by positivity) (by positivity : (0 : ℝ) < 1 + (η * ρ) * u).ne']
    field_simp [hβ.ne']; ring
  have hqStar_form :
      sInf ((fun r ↦ linearReplicaFun β ρ m a h qStar r) '' Set.Ici 0) =
        -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h)) +
          (1 / 2 : ℝ) * (1 - uStar + Real.log uStar -
            β⁻¹ * Real.log (1 + (η * ρ) * uStar)) := by
    have hq_ge : m ^ 2 ≤ qStar := by dsimp only [qStar]; nlinarith [mul_pos hρ (sub_pos.mpr hu_lt1)]
    rw [sInf_linearReplicaFun_Ici_of_lt hρ hqStar_mem.2]; simp only [hq_ge, ↓reduceIte]
    rw [show (m ^ 2 + ρ - qStar) / ρ = uStar by dsimp only [qStar]; field_simp [hρ.ne']; ring]
    exact hval_eval uStar hu_pos
  have hqStar_inf :
      sInf ((fun r ↦ linearReplicaFun β ρ m a h qStar r) '' Set.Ici 0) =
        -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h) +
          ProbabilityTheory.marchenkoPasturShannonTransform β⁻¹ (η * ρ)) := by
    rw [hqStar_form, ProbabilityTheory.marchenkoPasturShannonTransform_inv_eq hβ hηρ]
    have hbx : β * ((η * ρ) / β) = η * ρ := by field_simp [hβ.ne']
    have hlog2 : Real.log (1 + (η * ρ) * uStar) = Real.log (1 + (η * ρ) - F / 4) := by
      congr 1; calc 1 + (η * ρ) * uStar
          = 1 + (β * ((η * ρ) / β)) * (1 + (η * ρ) / β - F / 4)⁻¹ := by rw [hbx]
        _ = 1 + (η * ρ) - F / 4 := by rw [h1_add, hbx]
    have h1u : 1 - uStar = F / (4 * (η * ρ)) := by
      calc 1 - uStar = F / (4 * (β * ((η * ρ) / β))) := h1_sub
        _ = F / (4 * (η * ρ)) := by rw [hbx]
    rw [show Real.log uStar = -Real.log (1 + (η * ρ) / β - F / 4) by
      dsimp only [uStar]; rw [Real.log_inv], hlog2, h1u]
    change -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h)) +
        (1 / 2 : ℝ) * (F / (4 * (η * ρ)) + -Real.log (1 + (η * ρ) / β - F / 4) -
          β⁻¹ * Real.log (1 + (η * ρ) - F / 4)) =
      -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h) +
        (β * Real.log (1 + (η * ρ) / β - F / 4) + Real.log (1 + (η * ρ) - F / 4) -
          (β / (4 * (η * ρ))) * F))
    field_simp [hβ.ne', hηρ.ne']; ring
  refine ⟨hqStar_mem, ⟨qStar, hqStar_mem, hqStar_inf⟩, ?_⟩
  rintro _ ⟨q, hq_mem, rfl⟩; dsimp only
  rw [sInf_linearReplicaFun_Ici_of_lt hρ hq_mem.2]
  set u := (m ^ 2 + ρ - q) / ρ
  have hu_pos' : 0 < u := div_pos (sub_pos.mpr hq_mem.2) hρ
  have hq_eq : q = m ^ 2 + ρ * (1 - u) := by dsimp only [u]; field_simp [hρ.ne']; ring
  by_cases hm : m ^ 2 ≤ q
  · simp only [hm, ↓reduceIte]
    have hev_u :
        (1 / 2 : ℝ) * (1 - u + Real.log u) + β⁻¹ * linearPsi ρ m a h q =
          -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h)) +
            (1 / 2 : ℝ) * (1 - u + Real.log u - β⁻¹ * Real.log (1 + (η * ρ) * u)) := by
      conv_lhs => rw [hq_eq]; exact hval_eval u hu_pos'
    rw [hev_u, ← hqStar_inf, hqStar_form]; linarith [hu_max u hu_pos']
  · simp only [hm, ↓reduceIte]
    have hu_ge1 : 1 ≤ u := by dsimp only [u]; rw [one_le_div hρ]; linarith
    have halg : a ^ 2 * (m ^ 2 + ρ - q) + h = h * (1 + (η * ρ) * u) := by
      dsimp only [u, η]; rw [ouSnr_def]
      change a ^ 2 * (m ^ 2 + ρ - q) + h = h * (1 + (a ^ 2 / h * ρ) * ((m ^ 2 + ρ - q) / ρ))
      field_simp [hh.ne', hρ.ne']; ring
    have hlog_mono : Real.log (1 + (η * ρ) * 1) ≤ Real.log (1 + (η * ρ) * u) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hle_at_1 :
        β⁻¹ * linearPsi ρ m a h q ≤
          -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h)) +
            (1 / 2 : ℝ) * (1 - 1 + Real.log 1 - β⁻¹ * Real.log (1 + (η * ρ) * 1)) := by
      rw [linearPsi_def, halg, show 2 * Real.pi * (h * (1 + (η * ρ) * u)) =
          (2 * Real.pi * h) * (1 + (η * ρ) * u) by ring,
        Real.log_mul (by positivity) (by positivity : (0 : ℝ) < 1 + (η * ρ) * u).ne']
      simp only [sub_self, Real.log_one, add_zero, zero_sub]
      have hdiff : -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * h)) +
          (1 / 2 : ℝ) * -(β⁻¹ * Real.log (1 + (η * ρ) * 1)) -
          β⁻¹ * (-(1 / 2 : ℝ) -
            (1 / 2 : ℝ) * (Real.log (2 * Real.pi * h) + Real.log (1 + (η * ρ) * u))) =
          (2 * β)⁻¹ * (Real.log (1 + (η * ρ) * u) - Real.log (1 + (η * ρ) * 1)) := by
        field_simp [hβ.ne']; ring
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * β)⁻¹) (sub_nonneg.mpr hlog_mono)]
    rw [← hqStar_inf, hqStar_form]; linarith [hu_max 1 zero_lt_one]

/-- **Exact minimax saddle-point evaluation of `fStarLinear`** (`main.tex:279, 331`):
`fStarLinear β ρ m (ouSignalScale t) (ouNoiseVar t)` equals
`-(1 / (2 * β)) * (1 + log (2 * π * h_t) + marchenkoPasturShannonTransform β⁻¹ (η_t * ρ))`. -/
theorem fStarLinear_eq_tulinoVerdu {β ρ m t : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ht : 0 < t) :
    fStarLinear β ρ m (ouSignalScale t) (ouNoiseVar t) =
      -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * ouNoiseVar t) +
        ProbabilityTheory.marchenkoPasturShannonTransform β⁻¹ (ouSnr t * ρ)) := by
  rw [fStarLinear_def]; exact (fStarLinear_isGreatest hβ hρ ht).2.csSup_eq

/-- Closed-interval `EReal` minimax equivalence (`q ∈ [0, m² + ρ]`): over `EReal`, the endpoint
`q = m² + ρ` has `⨅ r ≥ 0, f_RS(q, r) = ⊥`, so the full closed-interval `⨆_{q ∈ [0, m² + ρ]}`
coincides with `fStarLinear`. -/
theorem iSup_iInf_linearReplicaFun_Icc_ereal_eq {β ρ m t : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 < t) :
    (⨆ q ∈ Set.Icc (0 : ℝ) (m ^ 2 + ρ), ⨅ r ∈ Set.Ici (0 : ℝ),
        (linearReplicaFun β ρ m (ouSignalScale t) (ouNoiseVar t) q r : EReal)) =
      (fStarLinear β ρ m (ouSignalScale t) (ouNoiseVar t) : EReal) := by
  rcases fStarLinear_isGreatest (m := m) hβ hρ ht with ⟨_, hgreatest⟩
  set val := fStarLinear β ρ m (ouSignalScale t) (ouNoiseVar t)
  have hval_eq : val = -(1 / (2 * β)) * (1 + Real.log (2 * Real.pi * ouNoiseVar t) +
      ProbabilityTheory.marchenkoPasturShannonTransform β⁻¹ (ouSnr t * ρ)) :=
    fStarLinear_eq_tulinoVerdu hβ hρ ht
  let a := ouSignalScale t; let h := ouNoiseVar t
  have hbot : (⨅ r ∈ Set.Ici (0 : ℝ),
      (linearReplicaFun β ρ m a h (m ^ 2 + ρ) r : EReal)) = ⊥ := by
    rw [EReal.eq_bot_iff_forall_lt]; intro B
    have hnot := linearReplicaFun_not_bddBelow_at_endpoint (β := β) (m := m) (a := a) (h := h) hρ
    rw [bddBelow_def] at hnot; push Not at hnot
    obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := hnot B
    exact lt_of_le_of_lt (iInf₂_le r hr) (EReal.coe_lt_coe_iff.mpr hy)
  have hlt_eq : ∀ q : ℝ, q < m ^ 2 + ρ →
      (⨅ r ∈ Set.Ici (0 : ℝ), (linearReplicaFun β ρ m a h q r : EReal)) =
        ((sInf ((fun r ↦ linearReplicaFun β ρ m a h q r) '' Set.Ici 0) : ℝ) : EReal) := by
    intro q hq
    have hl := inf_linearReplicaFun_of_lt_eq (β := β) (m := m) (a := a) (h := h) hρ hq
    rw [hl.csInf_eq]; obtain ⟨⟨r0, hr0, hval0⟩, hmin⟩ := hl
    exact le_antisymm ((iInf₂_le r0 hr0).trans (EReal.coe_le_coe_iff.mpr hval0.le))
      (le_iInf₂ fun r hr ↦ EReal.coe_le_coe_iff.mpr (hmin ⟨r, hr, rfl⟩))
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun q hq ↦ ?_
    rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
    · rw [hbot]; exact bot_le
    · rw [hlt_eq q hq_lt, EReal.coe_le_coe_iff, hval_eq]
      exact hgreatest.2 ⟨q, ⟨hq.1, hq_lt⟩, rfl⟩
  · obtain ⟨q0, hq0_mem, hq0_eq⟩ := hgreatest.1
    dsimp only at hq0_eq; rw [← hval_eq] at hq0_eq
    exact (congrArg ((↑) : ℝ → EReal) hq0_eq.symm).trans_le
      ((hlt_eq q0 hq0_mem.2).symm.trans_le
        (le_iSup₂ (f := fun q (_ : q ∈ Set.Icc (0 : ℝ) (m ^ 2 + ρ)) ↦
          ⨅ r ∈ Set.Ici (0 : ℝ), (linearReplicaFun β ρ m a h q r : EReal))
          q0 ⟨hq0_mem.1, hq0_mem.2.le⟩))

/-- **GLM–RMT consistency identity** (`main.tex:330–331`):
evaluating `α + (1/2) log(2 π h_t) + β f^*(t)` from the GLM replica formula recovers the exact
random-matrix Marchenko–Pastur free energy `-(1/2) + α - (1/2) V_{β⁻¹}(η_t ρ)`, independent of `m`.
-/
theorem linearReplica_rmt_consistency {α β ρ m t : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (ht : 0 < t) :
    α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
        β * fStarLinear β ρ m (ouSignalScale t) (ouNoiseVar t) =
      -(1 / 2 : ℝ) + α -
        (1 / 2 : ℝ) * ProbabilityTheory.marchenkoPasturShannonTransform β⁻¹ (ouSnr t * ρ) := by
  rw [fStarLinear_eq_tulinoVerdu hβ hρ ht]; field_simp [hβ.ne']; ring

/-- Closed-form Tulino–Verdú version of the GLM–RMT consistency identity (`main.tex:327, 330–331`).
-/
theorem linearReplica_rmt_consistency_tulinoVerdu {α β ρ m t : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 < t) :
    α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
        β * fStarLinear β ρ m (ouSignalScale t) (ouNoiseVar t) =
      -(1 / 2 : ℝ) + α - (1 / 2 : ℝ) *
        (β * Real.log (1 + (ouSnr t * ρ) / β -
              ProbabilityTheory.tulinoVerduAux ((ouSnr t * ρ) / β) β / 4) +
            Real.log (1 + (ouSnr t * ρ) -
              ProbabilityTheory.tulinoVerduAux ((ouSnr t * ρ) / β) β / 4) -
            (β / (4 * (ouSnr t * ρ))) *
              ProbabilityTheory.tulinoVerduAux ((ouSnr t * ρ) / β) β) := by
  have hh : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  have hη : 0 < ouSnr t * ρ := by
    rw [ouSnr_def]; exact mul_pos (div_pos (sq_pos_of_pos (ouSignalScale_pos t)) hh) hρ
  rw [linearReplica_rmt_consistency hβ hρ ht,
    ProbabilityTheory.marchenkoPasturShannonTransform_inv_eq hβ hη]

end GLMConsistency

end Papers.arxiv_2502_04339
