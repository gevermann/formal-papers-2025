module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SchrodingerJost.JostUniqueness
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.EndpointConvergence
public import Papers.arxiv_2505_02169.ScatteringData

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Schrödinger Reduction and Laguerre SPPS Representations for Jost Solutions

Formalization of Sections 3.1 and 3.2 of Vladislav V. Kravchenko, *Spectral parameter power
series for Zakharov-Shabat direct and inverse scattering problems* (`arXiv:2505.02169v1`), under
standard Lean axioms: Zakharov-Shabat to Schrödinger reductions `zsPot1`, `zsPot2`, `zsU`, `zsV`,
factored Darboux ODEs `IsZSSolution.darboux_factor_u` / `.darboux_factor_v`, piecewise-`C¹`
Carathéodory equivalence `IsZSSolution.schrodinger_u` / `.schrodinger_v`, identification of
`u_L, v_L, u_R, v_R` with `ODE.jostLeft` / `ODE.jostRight`, Fourier-Laguerre SPPS coefficients
`schrRightSPPSCoeff`, `schrLeftSPPSCoeff`, `L²` kernel expansion convergence, endpoint sums to
`(1/2) ∫ Q`, Cayley-disk SPPS series, `TauCeti.HardySpace` membership, nonvanishing at `ρ = i/2`,
Abel second solutions `abelSecondRight`, `abelSecondLeft`, and base coefficients `a₀` / `b₀`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex intervalIntegral
open scoped ENNReal Topology

/-! ### 0. Piecewise-`C¹` product FTC, AC integration by parts, and shift maps -/

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t ↦ (f t : ℂ)) volume a b :=
  intervalIntegrable_iff.mpr (Complex.ofRealCLM.integrable_comp (intervalIntegrable_iff.mp hf))

private lemma piecewise_real_mul_sub_eq_integral {q g : ℝ → ℝ} (hq : IsPiecewiseC1Real q)
    (hg_diff : Differentiable ℝ g) (hg_cont : Continuous (deriv g)) (a b : ℝ) :
    q b * g b - q a * g a = ∫ t in a..b, (deriv q t * g t + q t * deriv g t) := by
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr ⟨hg_diff, hg_cont⟩
  have hq' := isPiecewiseC1Real_iff.mp hq
  have hqg_pc1 : IsPiecewiseC1Real (fun t ↦ q t * g t) := isPiecewiseC1Real_iff.mpr fun u v ↦ by
    obtain ⟨p, hp, hC1⟩ := (hq' u v).exists_breakpoints
    exact TauCeti.IsPiecewiseC1On.of_breakpoints
      ((hq' u v).continuousOn.mul hg_c1.continuous.continuousOn) p hp
      fun c d hcd hdisj ↦ (hC1 c d hcd hdisj).mul hg_c1.contDiffOn
  rw [hqg_pc1.sub_eq_integral_deriv a b]
  obtain ⟨p, hp⟩ := (hq' a b).exists_finset_differentiableAt
  have hnull : (↑p ∪ ({min a b, max a b} : Set ℝ)).Countable :=
    p.countable_toSet.union ((Set.countable_singleton _).union (Set.countable_singleton _))
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (hnull.measure_zero volume)] with t ht htu
  have htu' : t ∈ Ioc (min a b) (max a b) := by
    rcases le_total a b with hab | hba
    · rw [uIoc_of_le hab] at htu; rwa [min_eq_left hab, max_eq_right hab]
    · rw [uIoc_comm, uIoc_of_le hba] at htu; rwa [min_eq_right hba, max_eq_left hba]
  exact (((hp t ⟨⟨lt_of_le_of_ne htu'.1.le fun h ↦ ht (Or.inr (Or.inl h.symm)),
    lt_of_le_of_ne htu'.2 fun h ↦ ht (Or.inr (Or.inr h))⟩,
    fun h ↦ ht (Or.inl h)⟩).hasDerivAt).mul (hg_diff t).hasDerivAt).deriv

private lemma piecewise_complex_mul_sub_eq_integral {q : ℝ → ℝ} {g : ℝ → ℂ}
    (hq : IsPiecewiseC1Real q) (hg_diff : Differentiable ℝ g) (hg_cont : Continuous (deriv g))
    (a b : ℝ) :
    (q b : ℂ) * g b - (q a : ℂ) * g a =
      ∫ t in a..b, (((deriv q t : ℝ) : ℂ) * g t + (q t : ℂ) * deriv g t) := by
  have hdR : ∀ t, HasDerivAt (fun s ↦ (g s).re) (deriv g t).re t := fun t ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg_diff t).hasDerivAt
  have hdI : ∀ t, HasDerivAt (fun s ↦ (g s).im) (deriv g t).im t := fun t ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg_diff t).hasDerivAt
  have hR := piecewise_real_mul_sub_eq_integral hq (fun t ↦ (hdR t).differentiableAt)
    ((funext fun t ↦ (hdR t).deriv) ▸ Complex.continuous_re.comp hg_cont) a b
  have hI := piecewise_real_mul_sub_eq_integral hq (fun t ↦ (hdI t).differentiableAt)
    ((funext fun t ↦ (hdI t).deriv) ▸ Complex.continuous_im.comp hg_cont) a b
  simp only [funext fun t ↦ (hdR t).deriv, funext fun t ↦ (hdI t).deriv] at hR hI
  have hint_R : IntervalIntegrable (fun t ↦ deriv q t * (g t).re + q t * (deriv g t).re)
      volume a b :=
    ((hq.intervalIntegrable_deriv a b).mul_continuousOn
      (Complex.continuous_re.comp hg_diff.continuous).continuousOn).add
      ((hq.continuous.mul (Complex.continuous_re.comp hg_cont)).intervalIntegrable a b)
  have hint_I : IntervalIntegrable (fun t ↦ deriv q t * (g t).im + q t * (deriv g t).im)
      volume a b :=
    ((hq.intervalIntegrable_deriv a b).mul_continuousOn
      (Complex.continuous_im.comp hg_diff.continuous).continuousOn).add
      ((hq.continuous.mul (Complex.continuous_im.comp hg_cont)).intervalIntegrable a b)
  have hcomb : (((q b * (g b).re - q a * (g a).re : ℝ) : ℂ) +
      Complex.I * ((q b * (g b).im - q a * (g a).im : ℝ) : ℂ)) =
      ∫ t in a..b, (((deriv q t : ℝ) : ℂ) * g t + (q t : ℂ) * deriv g t) := by
    rw [hR, hI, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (intervalIntegrable_ofReal hint_R)
        ((intervalIntegrable_ofReal hint_I).const_mul Complex.I)]
    exact intervalIntegral.integral_congr fun t _ ↦ Complex.ext (by simp) (by simp)
  exact (Complex.ext (by simp) (by simp)).trans hcomb

private lemma ac_integration_by_parts_of_le {f g f' g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf' : IntervalIntegrable f' volume a b) (hg' : IntervalIntegrable g' volume a b)
    (hf_ftc : ∀ t ∈ Icc a b, f t - f a = ∫ s in a..t, f' s)
    (hg_ftc : ∀ t ∈ Icc a b, g t - g a = ∫ s in a..t, g' s) :
    f b * g b - f a * g a = ∫ t in a..b, (f t * g' t + f' t * g t) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let K : ℝ × ℝ → ℂ := ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator fun p ↦ f' p.1 * g' p.2
  have hK_int : Integrable K (μ.prod μ) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf').mul_prod
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg')).indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  have hfub := (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
  have hL : (∫ s, ∫ t, K (s, t) ∂μ ∂μ) = (f b - f a) * g b - ∫ s in a..b, f' s * g s := by
    have hrow : ∀ s ∈ Ioc a b, (∫ t, K (s, t) ∂μ) = f' s * (g b - g s) := fun s hs ↦ by
      have hset : Ioc a b ∩ Ici s = Icc s b := Set.ext fun t ↦
        ⟨fun ⟨⟨_, h2⟩, hts⟩ ↦ ⟨hts, h2⟩, fun ⟨hts, h2⟩ ↦ ⟨⟨hs.1.trans_le hts, h2⟩, hts⟩⟩
      have hind : (fun t ↦ K (s, t)) = (Ici s).indicator fun t ↦ f' s * g' t :=
        funext fun t ↦ by by_cases hts : s ≤ t <;> simp [K, hts]
      have hg_diff : ∫ t in s..b, g' t = g b - g s := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hg'.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨hs.1.le, hs.2⟩))))
          (hg'.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨hs.1.le, hs.2⟩)) right_mem_uIcc))
        linear_combination ha - hg_ftc b ⟨hab, le_rfl⟩ + hg_ftc s ⟨hs.1.le, hs.2⟩
      rw [hind, setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_const_mul, hg_diff]
    rw [setIntegral_congr_fun measurableSet_Ioc hrow, ← intervalIntegral.integral_of_le hab,
      show (fun s ↦ f' s * (g b - g s)) = fun s ↦ f' s * g b - f' s * g s from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (hf'.mul_const _)
        (hf'.mul_continuousOn (hg_cont.mono (uIcc_of_le hab ▸ Subset.rfl))),
      intervalIntegral.integral_mul_const, ← hf_ftc b ⟨hab, le_rfl⟩]
  have hR : (∫ t, ∫ s, K (s, t) ∂μ ∂μ) = (∫ t in a..b, f t * g' t) - f a * (g b - g a) := by
    have hcol : ∀ t ∈ Ioc a b, (∫ s, K (s, t) ∂μ) = (f t - f a) * g' t := fun t ht ↦ by
      have hset : Ioc a b ∩ Iic t = Ioc a t := Set.ext fun s ↦
        ⟨fun ⟨⟨h1, _⟩, hts⟩ ↦ ⟨h1, hts⟩, fun ⟨h1, hts⟩ ↦ ⟨⟨h1, hts.trans ht.2⟩, hts⟩⟩
      have hind : (fun s ↦ K (s, t)) = (Iic t).indicator fun s ↦ f' s * g' t :=
        funext fun s ↦ by by_cases hts : s ≤ t <;> simp [K, hts]
      rw [hind, setIntegral_indicator measurableSet_Iic, hset,
        ← intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_mul_const,
        ← hf_ftc t ⟨ht.1.le, ht.2⟩]
    rw [setIntegral_congr_fun measurableSet_Ioc hcol, ← intervalIntegral.integral_of_le hab,
      show (fun t ↦ (f t - f a) * g' t) = fun t ↦ f t * g' t - f a * g' t from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_sub
        (hg'.continuousOn_mul (hf_cont.mono (uIcc_of_le hab ▸ Subset.rfl))) (hg'.const_mul _),
      intervalIntegral.integral_const_mul, ← hg_ftc b ⟨hab, le_rfl⟩]
  rw [hL, hR] at hfub
  rw [intervalIntegral.integral_add
    (hg'.continuousOn_mul (hf_cont.mono (uIcc_of_le hab ▸ Subset.rfl)))
    (hf'.mul_continuousOn (hg_cont.mono (uIcc_of_le hab ▸ Subset.rfl)))]
  linear_combination hfub

private def shiftAddEquiv (x : ℝ) : ℝ ≃ᵐ ℝ where
  toFun u := x + u
  invFun t := t - x
  left_inv u := by simp
  right_inv t := by simp
  measurable_toFun := measurable_const.add measurable_id
  measurable_invFun := measurable_id.sub measurable_const

private def shiftSubEquiv (x : ℝ) : ℝ ≃ᵐ ℝ where
  toFun u := x - u
  invFun t := x - t
  left_inv u := by simp
  right_inv t := by simp
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private lemma measurePreserving_shiftAdd (x : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ x + u) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Ioi x)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ x + u) volume volume :=
    ⟨measurable_const.add measurable_id, map_add_left_eq_self volume x⟩
  have hpre : (fun u : ℝ ↦ x + u) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext u; simp
  rw [← hpre]; exact hmp.restrict_preimage_emb (shiftAddEquiv x).measurableEmbedding (Ioi x)

private lemma measurePreserving_shiftSub (x : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ x - u) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Iio x)) := by
  have hpre : (fun u : ℝ ↦ x - u) ⁻¹' Iio x = Ioi (0 : ℝ) := by ext u; simp
  rw [← hpre]
  exact (Measure.measurePreserving_sub_left volume x).restrict_preimage_emb
    (shiftSubEquiv x).measurableEmbedding (Iio x)

/-! ### 1. Section 3.1: Reduction to Schrödinger equations -/

/-- First Schrödinger potential `q₁(x) = -i q'(x) - q(x)²`. -/
@[nolint defsWithUnderscore]
noncomputable def zsPot1 (q : ℝ → ℝ) (x : ℝ) : ℂ :=
  -(Complex.I * ((deriv q x : ℝ) : ℂ)) - (q x : ℂ) ^ 2
theorem zsPot1_def :
    zsPot1 = fun q x ↦ -(Complex.I * ((deriv q x : ℝ) : ℂ)) - (q x : ℂ) ^ 2 := by rfl
@[simp] theorem zsPot1_apply (q : ℝ → ℝ) (x : ℝ) :
    zsPot1 q x = -(Complex.I * ((deriv q x : ℝ) : ℂ)) - (q x : ℂ) ^ 2 := by rfl

/-- Second Schrödinger potential `q₂(x) = i q'(x) - q(x)²`. -/
@[nolint defsWithUnderscore]
noncomputable def zsPot2 (q : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.I * ((deriv q x : ℝ) : ℂ) - (q x : ℂ) ^ 2
theorem zsPot2_def :
    zsPot2 = fun q x ↦ Complex.I * ((deriv q x : ℝ) : ℂ) - (q x : ℂ) ^ 2 := by rfl
@[simp] theorem zsPot2_apply (q : ℝ → ℝ) (x : ℝ) :
    zsPot2 q x = Complex.I * ((deriv q x : ℝ) : ℂ) - (q x : ℂ) ^ 2 := by rfl

/-- Conjugation relation `q₂(x) = star (q₁(x))` for real potentials `q`. -/
theorem zsPot2_eq_star_zsPot1 (q : ℝ → ℝ) (x : ℝ) : zsPot2 q x = star (zsPot1 q x) := by
  simp [zsPot1_apply, zsPot2_apply]

/-- Combined Zakharov-Shabat combination `u(x) = n₁(x) + i n₂(x)`. -/
@[nolint defsWithUnderscore]
def zsU (n : ℝ → ℂ × ℂ) (x : ℝ) : ℂ := (n x).1 + Complex.I * (n x).2
theorem zsU_def : zsU = fun n x ↦ (n x).1 + Complex.I * (n x).2 := by rfl
@[simp] theorem zsU_apply (n : ℝ → ℂ × ℂ) (x : ℝ) : zsU n x = (n x).1 + Complex.I * (n x).2 := by
  rfl

/-- Combined Zakharov-Shabat combination `v(x) = n₁(x) - i n₂(x)`. -/
@[nolint defsWithUnderscore]
def zsV (n : ℝ → ℂ × ℂ) (x : ℝ) : ℂ := (n x).1 - Complex.I * (n x).2
theorem zsV_def : zsV = fun n x ↦ (n x).1 - Complex.I * (n x).2 := by rfl
@[simp] theorem zsV_apply (n : ℝ → ℂ × ℂ) (x : ℝ) : zsV n x = (n x).1 - Complex.I * (n x).2 := by
  rfl

private lemma hasDerivAt_zsU {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ} (hn : IsZSSolution q ρ n)
    (x : ℝ) :
    HasDerivAt (zsU n) (-Complex.I * ρ * zsV n x - Complex.I * (q x : ℂ) * zsU n x) x := by
  refine (((isZSSolution_iff.mp hn x).1).add
    (((isZSSolution_iff.mp hn x).2).const_mul Complex.I)).congr_deriv ?_
  rw [zsU_apply, zsV_apply]; ring_nf; simp only [Complex.I_sq]; ring

private lemma hasDerivAt_zsV {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ} (hn : IsZSSolution q ρ n)
    (x : ℝ) :
    HasDerivAt (zsV n) (-Complex.I * ρ * zsU n x + Complex.I * (q x : ℂ) * zsV n x) x := by
  refine (((isZSSolution_iff.mp hn x).1).sub
    (((isZSSolution_iff.mp hn x).2).const_mul Complex.I)).congr_deriv ?_
  rw [zsU_apply, zsV_apply]; ring_nf; simp only [Complex.I_sq]; ring

/-- Factored Darboux equation `(344)`: `-(d/dx - i q)(d/dx + i q) u = ρ² u`. -/
theorem IsZSSolution.darboux_factor_u {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) (x : ℝ) :
    let u₁ : ℝ → ℂ := fun t ↦ deriv (zsU n) t + Complex.I * (q t : ℂ) * zsU n t
    HasDerivAt u₁ (-ρ ^ 2 * zsU n x + Complex.I * (q x : ℂ) * u₁ x) x ∧
      -(deriv u₁ x - Complex.I * (q x : ℂ) * u₁ x) = ρ ^ 2 * zsU n x := by
  intro u₁
  have hu₁ : u₁ = fun t ↦ -Complex.I * ρ * zsV n t := funext fun t ↦ by
    dsimp [u₁]; rw [(hasDerivAt_zsU hn t).deriv]; ring
  have hd : HasDerivAt (fun t ↦ -Complex.I * ρ * zsV n t)
      (-Complex.I * ρ * (-Complex.I * ρ * zsU n x + Complex.I * (q x : ℂ) * zsV n x)) x :=
    (hasDerivAt_zsV hn x).const_mul (-Complex.I * ρ)
  rw [hu₁]
  refine ⟨hd.congr_deriv ?_, ?_⟩
  · ring_nf; simp only [Complex.I_sq]; ring
  · rw [hd.deriv]; ring_nf; simp only [Complex.I_sq]; ring

/-- Factored Darboux equation `(349)`: `-(d/dx + i q)(d/dx - i q) v = ρ² v`. -/
theorem IsZSSolution.darboux_factor_v {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) (x : ℝ) :
    let v₁ : ℝ → ℂ := fun t ↦ deriv (zsV n) t - Complex.I * (q t : ℂ) * zsV n t
    HasDerivAt v₁ (-ρ ^ 2 * zsV n x - Complex.I * (q x : ℂ) * v₁ x) x ∧
      -(deriv v₁ x + Complex.I * (q x : ℂ) * v₁ x) = ρ ^ 2 * zsV n x := by
  intro v₁
  have hv₁ : v₁ = fun t ↦ -Complex.I * ρ * zsU n t := funext fun t ↦ by
    dsimp [v₁]; rw [(hasDerivAt_zsV hn t).deriv]; ring
  have hd : HasDerivAt (fun t ↦ -Complex.I * ρ * zsU n t)
      (-Complex.I * ρ * (-Complex.I * ρ * zsV n x - Complex.I * (q x : ℂ) * zsU n x)) x :=
    (hasDerivAt_zsU hn x).const_mul (-Complex.I * ρ)
  rw [hv₁]
  refine ⟨hd.congr_deriv ?_, ?_⟩
  · ring_nf; simp only [Complex.I_sq]; ring
  · rw [hd.deriv]; ring_nf; simp only [Complex.I_sq]; ring

/-- Schrödinger reduction `(354)`: `u = n₁ + i n₂` solves `-u'' + q₁ u = ρ² u` in the
Carathéodory sense for any piecewise-`C¹` potential `q`. -/
theorem IsZSSolution.schrodinger_u {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) (hq : IsPiecewiseC1Real q) :
    ODE.IsSchrodingerSol (zsPot1 q) ρ (zsU n) := by
  have hu_diff : Differentiable ℝ (zsU n) := fun x ↦ (hasDerivAt_zsU hn x).differentiableAt
  have hv_diff : Differentiable ℝ (zsV n) := fun x ↦ (hasDerivAt_zsV hn x).differentiableAt
  have hdu : deriv (zsU n) = fun x ↦ -Complex.I * ρ * zsV n x - Complex.I * (q x : ℂ) * zsU n x :=
    funext fun x ↦ (hasDerivAt_zsU hn x).deriv
  have hdu_cont : Continuous (deriv (zsU n)) := hdu ▸ ((continuous_const.mul hv_diff.continuous).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp hq.continuous)).mul hu_diff.continuous))
  refine ODE.isSchrodingerSol_iff.mpr ⟨hu_diff, hdu_cont, fun a b ↦ ?_⟩
  have hint_main : IntervalIntegrable
      (fun t ↦ -ρ ^ 2 * zsU n t + ρ * (q t : ℂ) * zsV n t) volume a b :=
    ((continuous_const.mul hu_diff.continuous).add ((continuous_const.mul
      (Complex.continuous_ofReal.comp hq.continuous)).mul hv_diff.continuous)).intervalIntegrable
      a b
  have h1 : (-Complex.I * ρ * zsV n b) - (-Complex.I * ρ * zsV n a) =
      ∫ t in a..b, (-ρ ^ 2 * zsU n t + ρ * (q t : ℂ) * zsV n t) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Complex.I * ρ * zsV n t)
      (fun t _ ↦ ((hasDerivAt_zsV hn t).const_mul (-Complex.I * ρ)).congr_deriv
        (by ring_nf; simp only [Complex.I_sq]; ring)) hint_main).symm
  have h2_raw := congrArg (-Complex.I * ·)
    (piecewise_complex_mul_sub_eq_integral hq hu_diff hdu_cont a b)
  rw [← intervalIntegral.integral_const_mul] at h2_raw
  have hint_q1 : IntervalIntegrable
      (fun t ↦ -Complex.I * (((deriv q t : ℝ) : ℂ) * zsU n t + (q t : ℂ) * deriv (zsU n) t))
      volume a b :=
    (((intervalIntegrable_ofReal (hq.intervalIntegrable_deriv a b)).mul_continuousOn
      hu_diff.continuous.continuousOn).add
      (((Complex.continuous_ofReal.comp hq.continuous).mul hdu_cont).intervalIntegrable
        a b)).const_mul _
  have hsplit : deriv (zsU n) b - deriv (zsU n) a =
      ((-Complex.I * ρ * zsV n b - -Complex.I * ρ * zsV n a) +
        -Complex.I * ((q b : ℂ) * zsU n b - (q a : ℂ) * zsU n a)) := by rw [hdu]; ring
  rw [hsplit, h1, h2_raw, ← intervalIntegral.integral_add hint_main hint_q1]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hdu]; dsimp only [zsPot1]; ring_nf; simp only [Complex.I_sq]; ring

/-- Schrödinger reduction `(358)`: `v = n₁ - i n₂` solves `-v'' + q₂ v = ρ² v` in the
Carathéodory sense for any piecewise-`C¹` potential `q`. -/
theorem IsZSSolution.schrodinger_v {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) (hq : IsPiecewiseC1Real q) :
    ODE.IsSchrodingerSol (zsPot2 q) ρ (zsV n) := by
  have h := (hn.conj.schrodinger_u hq).star
  have hq2 : (fun x ↦ star (zsPot1 q x)) = zsPot2 q :=
    funext fun x ↦ (zsPot2_eq_star_zsPot1 q x).symm
  have hv : (fun x ↦ star (zsU (fun t ↦ (star (n t).1, star (n t).2)) x)) = zsV n :=
    funext fun x ↦ by
      simp only [zsU_apply, zsV_apply, star_add, star_mul, Complex.star_def,
        Complex.conj_I, starRingEnd_self_apply]
      ring
  have hρ : -star (-star ρ) = ρ := by simp
  rwa [hq2, hv, hρ] at h

/-- Left Schrödinger-reduced Jost solution `u_L = φ₁ + i φ₂` for `q₁`. -/
@[nolint defsWithUnderscore]
noncomputable def zsU_L (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  (zsJostPhi q ρ x).1 + Complex.I * (zsJostPhi q ρ x).2
theorem zsU_L_def :
    zsU_L = fun q ρ x ↦ (zsJostPhi q ρ x).1 + Complex.I * (zsJostPhi q ρ x).2 := by rfl
@[simp] theorem zsU_L_apply (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsU_L q ρ x = (zsJostPhi q ρ x).1 + Complex.I * (zsJostPhi q ρ x).2 := by rfl

/-- Left Schrödinger-reduced Jost solution `v_L = φ₁ - i φ₂` for `q₂`. -/
@[nolint defsWithUnderscore]
noncomputable def zsV_L (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  (zsJostPhi q ρ x).1 - Complex.I * (zsJostPhi q ρ x).2
theorem zsV_L_def :
    zsV_L = fun q ρ x ↦ (zsJostPhi q ρ x).1 - Complex.I * (zsJostPhi q ρ x).2 := by rfl
@[simp] theorem zsV_L_apply (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsV_L q ρ x = (zsJostPhi q ρ x).1 - Complex.I * (zsJostPhi q ρ x).2 := by rfl

/-- Right Schrödinger-reduced Jost solution `u_R = ψ₂ - i ψ₁` for `q₁`. -/
@[nolint defsWithUnderscore]
noncomputable def zsU_R (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  (zsJostPsi q ρ x).2 - Complex.I * (zsJostPsi q ρ x).1
theorem zsU_R_def :
    zsU_R = fun q ρ x ↦ (zsJostPsi q ρ x).2 - Complex.I * (zsJostPsi q ρ x).1 := by rfl
@[simp] theorem zsU_R_apply (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsU_R q ρ x = (zsJostPsi q ρ x).2 - Complex.I * (zsJostPsi q ρ x).1 := by rfl

/-- Right Schrödinger-reduced Jost solution `v_R = ψ₂ + i ψ₁` for `q₂`. -/
@[nolint defsWithUnderscore]
noncomputable def zsV_R (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  (zsJostPsi q ρ x).2 + Complex.I * (zsJostPsi q ρ x).1
theorem zsV_R_def :
    zsV_R = fun q ρ x ↦ (zsJostPsi q ρ x).2 + Complex.I * (zsJostPsi q ρ x).1 := by rfl
@[simp] theorem zsV_R_apply (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsV_R q ρ x = (zsJostPsi q ρ x).2 + Complex.I * (zsJostPsi q ρ x).1 := by rfl

/-- Recovery `(402)` of `φ₁` from `u_L` and `v_L`. -/
theorem zsJostPhi_fst_eq (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    (zsJostPhi q ρ x).1 = (1 / 2 : ℂ) * (zsU_L q ρ x + zsV_L q ρ x) := by
  simp only [zsU_L_apply, zsV_L_apply]; ring

/-- Recovery `(403)` of `φ₂` from `u_L` and `v_L`. -/
theorem zsJostPhi_snd_eq (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    (zsJostPhi q ρ x).2 = (-Complex.I / 2) * (zsU_L q ρ x - zsV_L q ρ x) := by
  simp only [zsU_L_apply, zsV_L_apply]; ring_nf; simp only [Complex.I_sq]; ring

/-- Recovery `(407)` of `ψ₁` from `u_R` and `v_R`. -/
theorem zsJostPsi_fst_eq (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    (zsJostPsi q ρ x).1 = (Complex.I / 2) * (zsU_R q ρ x - zsV_R q ρ x) := by
  simp only [zsU_R_apply, zsV_R_apply]; ring_nf; simp only [Complex.I_sq]; ring

/-- Recovery `(408)` of `ψ₂` from `u_R` and `v_R`. -/
theorem zsJostPsi_snd_eq (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    (zsJostPsi q ρ x).2 = (1 / 2 : ℂ) * (zsU_R q ρ x + zsV_R q ρ x) := by
  simp only [zsU_R_apply, zsV_R_apply]; ring

private lemma isFaddeevPotential_zsPot2 {q : ℝ → ℝ} (hQ1 : ODE.IsFaddeevPotential (zsPot1 q)) :
    ODE.IsFaddeevPotential (zsPot2 q) := by
  simpa only [show (fun x ↦ star (zsPot1 q x)) = zsPot2 q from
    funext fun x ↦ (zsPot2_eq_star_zsPot1 q x).symm] using hQ1.star

private lemma tendsto_comb_of_pair {f : ℝ → ℂ × ℂ} {L : Filter ℝ} {a b : ℂ} (c₁ c₂ : ℂ)
    (hf : Tendsto f L (𝓝 (a, b))) :
    Tendsto (fun x ↦ c₁ * (f x).1 + c₂ * (f x).2) L (𝓝 (c₁ * a + c₂ * b)) :=
  ((continuous_fst.continuousAt.tendsto.comp hf).const_mul c₁).add
    ((continuous_snd.continuousAt.tendsto.comp hf).const_mul c₂)

/-- `u_L(ρ, ·)` equals the left Schrödinger Jost solution for `q₁`. -/
theorem zsU_L_eq_jostLeft {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hq_int : Integrable q volume) (hQ1 : ODE.IsFaddeevPotential (zsPot1 q))
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : zsU_L q ρ = ODE.jostLeft (zsPot1 q) ρ := by
  refine ODE.eq_jostLeft_of_isSchrodingerSol hQ1 hρ
    ((isZSSolution_zsJostPhi hq_pc1.continuous hq_int hρ).schrodinger_u hq_pc1) ?_
  have h := tendsto_comb_of_pair 1 Complex.I
    (tendsto_zsJostPhi_atBot hq_pc1.continuous hq_int hρ)
  rw [one_mul, mul_zero, add_zero] at h
  exact h.congr fun x ↦ by
    simp only [zsU_L_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- `v_L(ρ, ·)` equals the left Schrödinger Jost solution for `q₂`. -/
theorem zsV_L_eq_jostLeft {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hq_int : Integrable q volume) (hQ1 : ODE.IsFaddeevPotential (zsPot1 q))
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : zsV_L q ρ = ODE.jostLeft (zsPot2 q) ρ := by
  refine ODE.eq_jostLeft_of_isSchrodingerSol (isFaddeevPotential_zsPot2 hQ1) hρ
    ((isZSSolution_zsJostPhi hq_pc1.continuous hq_int hρ).schrodinger_v hq_pc1) ?_
  have h := tendsto_comb_of_pair 1 (-Complex.I)
    (tendsto_zsJostPhi_atBot hq_pc1.continuous hq_int hρ)
  rw [one_mul, mul_zero, add_zero] at h
  exact h.congr fun x ↦ by
    simp only [zsV_L_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- `u_R(ρ, ·)` equals the right Schrödinger Jost solution for `q₁`. -/
theorem zsU_R_eq_jostRight {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hq_int : Integrable q volume) (hQ1 : ODE.IsFaddeevPotential (zsPot1 q))
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : zsU_R q ρ = ODE.jostRight (zsPot1 q) ρ := by
  have hmul : zsU_R q ρ = fun x ↦ (-Complex.I) * zsU (zsJostPsi q ρ) x := funext fun x ↦ by
    simp only [zsU_R_apply, zsU_apply]; ring_nf; simp only [Complex.I_sq]; ring
  refine ODE.eq_jostRight_of_isSchrodingerSol hQ1 hρ (hmul ▸
    ((isZSSolution_zsJostPsi hq_pc1.continuous hq_int hρ).schrodinger_u hq_pc1).const_mul _) ?_
  have h := tendsto_comb_of_pair (-Complex.I) 1
    (tendsto_zsJostPsi_atTop hq_pc1.continuous hq_int hρ)
  rw [mul_zero, one_mul, zero_add] at h
  exact h.congr fun x ↦ by
    simp only [zsU_R_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- `v_R(ρ, ·)` equals the right Schrödinger Jost solution for `q₂`. -/
theorem zsV_R_eq_jostRight {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hq_int : Integrable q volume) (hQ1 : ODE.IsFaddeevPotential (zsPot1 q))
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : zsV_R q ρ = ODE.jostRight (zsPot2 q) ρ := by
  have hmul : zsV_R q ρ = fun x ↦ Complex.I * zsV (zsJostPsi q ρ) x := funext fun x ↦ by
    simp only [zsV_R_apply, zsV_apply]; ring_nf; simp only [Complex.I_sq]; ring
  refine ODE.eq_jostRight_of_isSchrodingerSol (isFaddeevPotential_zsPot2 hQ1) hρ (hmul ▸
    ((isZSSolution_zsJostPsi hq_pc1.continuous hq_int hρ).schrodinger_v hq_pc1).const_mul _) ?_
  have h := tendsto_comb_of_pair Complex.I 1
    (tendsto_zsJostPsi_atTop hq_pc1.continuous hq_int hρ)
  rw [mul_zero, one_mul, zero_add] at h
  exact h.congr fun x ↦ by
    simp only [zsV_R_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Conjugation symmetry `u_L(r, x) = star (v_L(-r, x))` for real `r : ℝ`. -/
theorem zsU_L_eq_star_zsV_L_neg (q : ℝ → ℝ) (r : ℝ) (x : ℝ) :
    zsU_L q (r : ℂ) x = star (zsV_L q (-(r : ℂ)) x) := by
  simp only [zsU_L_apply, zsV_L_apply, zsJostPhi_neg_real]; simp

/-- Conjugation symmetry `u_R(r, x) = star (v_R(-r, x))` for real `r : ℝ`. -/
theorem zsU_R_eq_star_zsV_R_neg (q : ℝ → ℝ) (r : ℝ) (x : ℝ) :
    zsU_R q (r : ℂ) x = star (zsV_R q (-(r : ℂ)) x) := by
  simp only [zsU_R_apply, zsV_R_apply, zsJostPsi_neg_real]; simp [sub_eq_add_neg]

/-! ### 2. Section 3.2: Schrödinger SPPS, Hardy Space, Endpoint Sum, and Abel Recurrence -/

/-- Fourier-Laguerre SPPS coefficient `a_n(x)` for the right Levin kernel `A(x, t)`. -/
@[nolint defsWithUnderscore]
noncomputable def schrRightSPPSCoeff (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  Polynomial.laguerreExpCoeff (fun u ↦ ODE.levinKernelRight Q x (x + u)) n
theorem schrRightSPPSCoeff_def :
    schrRightSPPSCoeff = fun Q x n ↦
      Polynomial.laguerreExpCoeff (fun u ↦ ODE.levinKernelRight Q x (x + u)) n := by rfl
@[simp] theorem schrRightSPPSCoeff_apply (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    schrRightSPPSCoeff Q x n =
      Polynomial.laguerreExpCoeff (fun u ↦ ODE.levinKernelRight Q x (x + u)) n := by rfl

/-- Fourier-Laguerre SPPS coefficient `b_n(x)` for the left Levin kernel `B(x, t)`. -/
@[nolint defsWithUnderscore]
noncomputable def schrLeftSPPSCoeff (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  Polynomial.laguerreExpCoeff (fun u ↦ ODE.levinKernelLeft Q x (x - u)) n
theorem schrLeftSPPSCoeff_def :
    schrLeftSPPSCoeff = fun Q x n ↦
      Polynomial.laguerreExpCoeff (fun u ↦ ODE.levinKernelLeft Q x (x - u)) n := by rfl
@[simp] theorem schrLeftSPPSCoeff_apply (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    schrLeftSPPSCoeff Q x n =
      Polynomial.laguerreExpCoeff (fun u ↦ ODE.levinKernelLeft Q x (x - u)) n := by rfl

private lemma memLp_levinKernelRight_shift {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    MemLp (fun u ↦ ODE.levinKernelRight Q x (x + u)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (hQ.memLp_two_levinKernelRight_Ioi x).comp_measurePreserving (measurePreserving_shiftAdd x)

private lemma memLp_levinKernelLeft_shift {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    MemLp (fun u ↦ ODE.levinKernelLeft Q x (x - u)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (hQ.memLp_two_levinKernelLeft_Iio x).comp_measurePreserving (measurePreserving_shiftSub x)

/-- Square-summability `∑' n, ‖a_n(x)‖² < ∞` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem summable_norm_schrRightSPPSCoeff_sq {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (x : ℝ) : Summable (fun n : ℕ ↦ ‖schrRightSPPSCoeff Q x n‖ ^ 2) :=
  Polynomial.summable_norm_laguerreExpCoeff_sq (memLp_levinKernelRight_shift hQ x)

/-- Square-summability `∑' n, ‖b_n(x)‖² < ∞` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem summable_norm_schrLeftSPPSCoeff_sq {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (x : ℝ) : Summable (fun n : ℕ ↦ ‖schrLeftSPPSCoeff Q x n‖ ^ 2) :=
  Polynomial.summable_norm_laguerreExpCoeff_sq (memLp_levinKernelLeft_shift hQ x)

/-- `L²(x, ∞)` convergence `(453)` of the Fourier-Laguerre expansion of `A(x, ·)`. -/
theorem tendsto_eLpNorm_levinKernelRight_sub {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun t : ℝ ↦ ODE.levinKernelRight Q x t -
        ∑ n ∈ Finset.range N, schrRightSPPSCoeff Q x n * (Polynomial.laguerreExpFun n (t - x) : ℂ))
      2 (volume.restrict (Ioi x))) atTop (𝓝 0) := by
  refine (Polynomial.tendsto_eLpNorm_sub_laguerreExpPartialSum
    (memLp_levinKernelRight_shift hQ x)).congr fun N ↦ ?_
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ODE.levinKernelRight Q x t -
      ∑ n ∈ Finset.range N, schrRightSPPSCoeff Q x n * (Polynomial.laguerreExpFun n (t - x) : ℂ))
      (volume.restrict (Ioi x)) :=
    (hQ.memLp_two_levinKernelRight_Ioi x).aestronglyMeasurable.sub
      (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ Continuous.aestronglyMeasurable
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((Polynomial.continuous_laguerreExpFun n).comp (continuous_id.sub continuous_const)))))
  rw [← eLpNorm_comp_measurePreserving hmeas (measurePreserving_shiftAdd x)]
  congr 1; ext u; simp [Polynomial.laguerreExpPartialSum_apply]

/-- `L²(-∞, x)` convergence `(457)` of the Fourier-Laguerre expansion of `B(x, ·)`. -/
theorem tendsto_eLpNorm_levinKernelLeft_sub {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun t : ℝ ↦ ODE.levinKernelLeft Q x t -
        ∑ n ∈ Finset.range N, schrLeftSPPSCoeff Q x n * (Polynomial.laguerreExpFun n (x - t) : ℂ))
      2 (volume.restrict (Iio x))) atTop (𝓝 0) := by
  refine (Polynomial.tendsto_eLpNorm_sub_laguerreExpPartialSum
    (memLp_levinKernelLeft_shift hQ x)).congr fun N ↦ ?_
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ODE.levinKernelLeft Q x t -
      ∑ n ∈ Finset.range N, schrLeftSPPSCoeff Q x n * (Polynomial.laguerreExpFun n (x - t) : ℂ))
      (volume.restrict (Iio x)) :=
    (hQ.memLp_two_levinKernelLeft_Iio x).aestronglyMeasurable.sub
      (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ Continuous.aestronglyMeasurable
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((Polynomial.continuous_laguerreExpFun n).comp (continuous_const.sub continuous_id)))))
  rw [← eLpNorm_comp_measurePreserving hmeas (measurePreserving_shiftSub x)]
  congr 1; ext u; simp [Polynomial.laguerreExpPartialSum_apply]

/-- Endpoint summation `(531)` for `a_n(x)`: `∑ a_n(x) = (1/2) ∫_x^∞ Q(t) dt`. -/
theorem tendsto_sum_schrRightSPPSCoeff {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), schrRightSPPSCoeff Q x n)
      atTop (𝓝 ((1 / 2 : ℂ) * ∫ t in Ioi x, Q t)) := by
  obtain ⟨g, hg_int, hg_ftc⟩ := ODE.exists_integrableOn_deriv_levinKernelRight_shift hQ x
  simpa [add_zero, ODE.levinKernelRight_same] using Polynomial.tendsto_sum_laguerreExpCoeff_zero
    (memLp_levinKernelRight_shift hQ x) hg_int (fun b hb ↦ by simpa using hg_ftc b hb)

/-- Endpoint summation `(531)` for `b_n(x)`: `∑ b_n(x) = (1/2) ∫_{-∞}^x Q(t) dt`. -/
theorem tendsto_sum_schrLeftSPPSCoeff {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), schrLeftSPPSCoeff Q x n)
      atTop (𝓝 ((1 / 2 : ℂ) * ∫ t in Iio x, Q t)) := by
  obtain ⟨g, hg_int, hg_ftc⟩ := ODE.exists_integrableOn_deriv_levinKernelLeft_shift hQ x
  simpa [sub_zero, ODE.levinKernelLeft_same] using Polynomial.tendsto_sum_laguerreExpCoeff_zero
    (memLp_levinKernelLeft_shift hQ x) hg_int (fun b hb ↦ by simpa using hg_ftc b hb)

/-- Right SPPS representation `(550)` on the open upper half-plane `0 < Im ρ`. -/
theorem jostRight_eq_cayley_tsum {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    ODE.jostRight Q ρ x = Complex.exp (Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
          schrRightSPPSCoeff Q x n) := by
  rw [ODE.jostRight_apply]
  have hint :
      (∫ t in Ioi x, ODE.levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ))) =
        Complex.exp (Complex.I * ρ * (x : ℂ)) * ∫ u in Ioi (0 : ℝ),
          ODE.levinKernelRight Q x (x + u) * Complex.exp (Complex.I * ρ * (u : ℂ)) := by
    rw [← (measurePreserving_shiftAdd x).integral_comp (shiftAddEquiv x).measurableEmbedding
      (fun t ↦ ODE.levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ))),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show Complex.I * ρ * ((x + u : ℝ) : ℂ) = Complex.I * ρ * (x : ℂ) +
      Complex.I * ρ * (u : ℂ) by push_cast; ring, Complex.exp_add]; ring
  rw [hint, Complex.integral_mul_exp_eq_cayley_tsum (memLp_levinKernelRight_shift hQ x) hρ]
  simp only [schrRightSPPSCoeff_apply]; ring

/-- Left SPPS representation `(555)` on the open upper half-plane `0 < Im ρ`. -/
theorem jostLeft_eq_cayley_tsum {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    ODE.jostLeft Q ρ x = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
          schrLeftSPPSCoeff Q x n) := by
  rw [ODE.jostLeft_eq_levin]
  have hint :
      (∫ t in Iio x, ODE.levinKernelLeft Q x t * Complex.exp (-Complex.I * ρ * (t : ℂ))) =
        Complex.exp (-Complex.I * ρ * (x : ℂ)) * ∫ u in Ioi (0 : ℝ),
          ODE.levinKernelLeft Q x (x - u) * Complex.exp (Complex.I * ρ * (u : ℂ)) := by
    rw [← (measurePreserving_shiftSub x).integral_comp (shiftSubEquiv x).measurableEmbedding
      (fun t ↦ ODE.levinKernelLeft Q x t * Complex.exp (-Complex.I * ρ * (t : ℂ))),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show -Complex.I * ρ * ((x - u : ℝ) : ℂ) = -Complex.I * ρ * (x : ℂ) +
      Complex.I * ρ * (u : ℂ) by push_cast; ring, Complex.exp_add]; ring
  rw [hint, Complex.integral_mul_exp_eq_cayley_tsum (memLp_levinKernelLeft_shift hQ x) hρ]
  simp only [schrLeftSPPSCoeff_apply]; ring

/-- Hardy space `H²(𝔻)` membership for the right Jost SPPS factor `e(ρ, x) e^{-i ρ x}`. -/
theorem isInUnitDiskHardy_jostRight_spps {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Complex.IsInUnitDiskHardy (Complex.hardySpaceDiskExt
      (Complex.sppsHardyElement 1 (schrRightSPPSCoeff Q x)
        (summable_norm_schrRightSPPSCoeff_sq hQ x))) :=
  Complex.isInUnitDiskHardy_sppsHardyElement 1 (schrRightSPPSCoeff Q x)
    (summable_norm_schrRightSPPSCoeff_sq hQ x)

/-- Hardy space `H²(𝔻)` membership for the left Jost SPPS factor `g(ρ, x) e^{i ρ x}`. -/
theorem isInUnitDiskHardy_jostLeft_spps {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Complex.IsInUnitDiskHardy (Complex.hardySpaceDiskExt
      (Complex.sppsHardyElement 1 (schrLeftSPPSCoeff Q x)
        (summable_norm_schrLeftSPPSCoeff_sq hQ x))) :=
  Complex.isInUnitDiskHardy_sppsHardyElement 1 (schrLeftSPPSCoeff Q x)
    (summable_norm_schrLeftSPPSCoeff_sq hQ x)

/-- Cayley disk evaluation matching the right Jost SPPS factor on `0 < Im ρ`. -/
theorem hardySpaceDiskExt_jostRight_spps_cayley {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Complex.hardySpaceDiskExt (Complex.sppsHardyElement 1 (schrRightSPPSCoeff Q x)
        (summable_norm_schrRightSPPSCoeff_sq hQ x)) (Complex.cayleyUpperToDisk ρ) =
      ODE.jostRight Q ρ x * Complex.exp (-Complex.I * ρ * (x : ℂ)) := by
  have hz : Complex.cayleyUpperToDisk ρ ∈ Complex.openUnitDisk :=
    Complex.mem_openUnitDisk_iff.mpr (Complex.norm_cayleyUpperToDisk_lt_one hρ)
  rw [Complex.hardySpaceDiskExt_of_mem_openUnitDisk _ hz,
    Complex.diskFunction_sppsHardyElement _ _ _ hz, jostRight_eq_cayley_tsum hQ hρ x,
    mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  simp

/-- Cayley disk evaluation matching the left Jost SPPS factor on `0 < Im ρ`. -/
theorem hardySpaceDiskExt_jostLeft_spps_cayley {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Complex.hardySpaceDiskExt (Complex.sppsHardyElement 1 (schrLeftSPPSCoeff Q x)
        (summable_norm_schrLeftSPPSCoeff_sq hQ x)) (Complex.cayleyUpperToDisk ρ) =
      ODE.jostLeft Q ρ x * Complex.exp (Complex.I * ρ * (x : ℂ)) := by
  have hz : Complex.cayleyUpperToDisk ρ ∈ Complex.openUnitDisk :=
    Complex.mem_openUnitDisk_iff.mpr (Complex.norm_cayleyUpperToDisk_lt_one hρ)
  rw [Complex.hardySpaceDiskExt_of_mem_openUnitDisk _ hz,
    Complex.diskFunction_sppsHardyElement _ _ _ hz, jostLeft_eq_cayley_tsum hQ hρ x,
    mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  simp

private lemma pair_eq_zero_of_real_linear {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0)
    (hre : a.re = 0) (him : b.re = 0) : (a, b) = (0, 0) :=
  Prod.ext (Complex.ext (by simp [hre]) (by simp [ha]))
    (Complex.ext (by simp [him]) (by simp [hb]))

/-- Nonvanishing of `u_R(i/2, x)` on `ℝ` for continuous `L¹` real potentials `q`. -/
theorem zsU_R_half_I_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) : zsU_R q (Complex.I / 2) x ≠ 0 := fun h0 ↦ by
  obtain ⟨h1, h2⟩ := zsJostPsi_half_I_im_eq_zero q x
  have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
  simp only [zsU_R_apply, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.mul_im, h1, h2, zero_mul, sub_zero, one_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  exact zsJostPsi_half_I_ne_zero hq_cont hq_int x
    (pair_eq_zero_of_real_linear h1 h2 (by linarith) hre)

/-- Nonvanishing of `v_R(i/2, x)` on `ℝ` for continuous `L¹` real potentials `q`. -/
theorem zsV_R_half_I_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) : zsV_R q (Complex.I / 2) x ≠ 0 := fun h0 ↦ by
  obtain ⟨h1, h2⟩ := zsJostPsi_half_I_im_eq_zero q x
  have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
  simp only [zsV_R_apply, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, h1, h2, zero_mul, sub_zero, one_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  exact zsJostPsi_half_I_ne_zero hq_cont hq_int x
    (pair_eq_zero_of_real_linear h1 h2 (by linarith) (by linarith))

/-- Nonvanishing of `u_L(i/2, x)` on `ℝ` for continuous `L¹` real potentials `q`. -/
theorem zsU_L_half_I_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) : zsU_L q (Complex.I / 2) x ≠ 0 := fun h0 ↦ by
  obtain ⟨h1, h2⟩ := zsJostPhi_half_I_im_eq_zero q x
  have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
  simp only [zsU_L_apply, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, h1, h2, zero_mul, sub_zero, one_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  exact zsJostPhi_half_I_ne_zero hq_cont hq_int x
    (pair_eq_zero_of_real_linear h1 h2 (by linarith) (by linarith))

/-- Nonvanishing of `v_L(i/2, x)` on `ℝ` for continuous `L¹` real potentials `q`. -/
theorem zsV_L_half_I_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) : zsV_L q (Complex.I / 2) x ≠ 0 := fun h0 ↦ by
  obtain ⟨h1, h2⟩ := zsJostPhi_half_I_im_eq_zero q x
  have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
  simp only [zsV_L_apply, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.mul_im, h1, h2, zero_mul, sub_zero, one_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  exact zsJostPhi_half_I_ne_zero hq_cont hq_int x
    (pair_eq_zero_of_real_linear h1 h2 (by linarith) (by linarith))

/-- Abel second solution `(481)` associated to `e`: `η(x) = e(x) ∫_0^x dt / e(t)²`. -/
@[nolint defsWithUnderscore]
noncomputable def abelSecondRight (e : ℝ → ℂ) (x : ℝ) : ℂ :=
  e x * ∫ t in (0 : ℝ)..x, (e t ^ 2)⁻¹
theorem abelSecondRight_def :
    abelSecondRight = fun e x ↦ e x * ∫ t in (0 : ℝ)..x, (e t ^ 2)⁻¹ := by rfl
@[simp] theorem abelSecondRight_apply (e : ℝ → ℂ) (x : ℝ) :
    abelSecondRight e x = e x * ∫ t in (0 : ℝ)..x, (e t ^ 2)⁻¹ := by rfl

/-- Abel second solution `(486)` associated to `g`: `ξ(x) = g(x) ∫_x^0 dt / g(t)²`. -/
@[nolint defsWithUnderscore]
noncomputable def abelSecondLeft (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  g x * ∫ t in x..(0 : ℝ), (g t ^ 2)⁻¹
theorem abelSecondLeft_def :
    abelSecondLeft = fun g x ↦ g x * ∫ t in x..(0 : ℝ), (g t ^ 2)⁻¹ := by rfl
@[simp] theorem abelSecondLeft_apply (g : ℝ → ℂ) (x : ℝ) :
    abelSecondLeft g x = g x * ∫ t in x..(0 : ℝ), (g t ^ 2)⁻¹ := by rfl

theorem abelSecondLeft_eq_abelSecondRight_neg (e : ℝ → ℂ) (x : ℝ) :
    abelSecondLeft (fun s ↦ e (-s)) x = abelSecondRight e (-x) := by
  simp only [abelSecondLeft_apply, abelSecondRight_apply]
  congr 1; simpa using intervalIntegral.integral_comp_neg (fun t ↦ (e t ^ 2)⁻¹) (a := x) (b := 0)

/-- Base coefficient `(472)`: `a₀(x) = e(i/2, x) e^{x/2} - 1`. -/
theorem schrRightSPPSCoeff_zero {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    schrRightSPPSCoeff Q x 0 =
      ODE.jostRight Q (Complex.I / 2) x * Complex.exp ((x : ℂ) / 2) - 1 := by
  have h := jostRight_eq_cayley_tsum hQ (ρ := Complex.I / 2) (by simp) x
  rw [Complex.cayleyUpperToDisk_I_div_two, zero_add, one_mul,
    tsum_eq_single 0 (fun n hn ↦ by simp [hn])] at h
  simp only [pow_zero, mul_one, one_mul] at h
  have hexp : Complex.exp (Complex.I * (Complex.I / 2) * (x : ℂ)) * Complex.exp ((x : ℂ) / 2) =
      1 := by
    rw [← Complex.exp_add, show Complex.I * (Complex.I / 2) * (x : ℂ) + (x : ℂ) / 2 =
      (1 + Complex.I ^ 2) * ((x : ℂ) / 2) by ring, Complex.I_sq]; simp
  rw [h, mul_right_comm, hexp, one_mul, add_sub_cancel_left]

/-- Base coefficient `(476)`: `b₀(x) = g(i/2, x) e^{-x/2} - 1`. -/
theorem schrLeftSPPSCoeff_zero {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    schrLeftSPPSCoeff Q x 0 =
      ODE.jostLeft Q (Complex.I / 2) x * Complex.exp (-(x : ℂ) / 2) - 1 := by
  have h := jostLeft_eq_cayley_tsum hQ (ρ := Complex.I / 2) (by simp) x
  rw [Complex.cayleyUpperToDisk_I_div_two, zero_add, one_mul,
    tsum_eq_single 0 (fun n hn ↦ by simp [hn])] at h
  simp only [pow_zero, mul_one, one_mul] at h
  have hexp : Complex.exp (-Complex.I * (Complex.I / 2) * (x : ℂ)) * Complex.exp (-(x : ℂ) / 2) =
      1 := by
    rw [← Complex.exp_add, show -Complex.I * (Complex.I / 2) * (x : ℂ) + -(x : ℂ) / 2 =
      -(1 + Complex.I ^ 2) * ((x : ℂ) / 2) by ring, Complex.I_sq]; simp
  rw [h, mul_right_comm, hexp, one_mul, add_sub_cancel_left]

end Papers.arxiv_2505_02169
