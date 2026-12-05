module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.Defs
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Analytic Bridge: Polydiscs, Taylor Series, Cauchy Estimates, and Majorants

Connects `FormalSeries ν` and `NonlinPart ν` with holomorphic maps on polydiscs in `Fin ν → ℂ`.

## Main declarations
- `polydisc`, `closedPolydisc`, `seriesOfFun`, `evalSeries`, `hasSum_seriesOfFun`,
  `differentiableOn_evalSeries_of_bound`: polydiscs, formal Taylor series, and convergence.
- `seriesOfFun_{add,smul,mul,comp,linearFamily}`, `cauchy_bound_{polydisc,closedPolydisc}`,
  `nonlinPart_of_holomorphic`: algebra, Cauchy bounds, and `NonlinPart ν` extraction.
- `IsMajorant` (`φ ≺ ψ`), `NonlinPart.majorantSeries`, `IsConvergentOn`,
  `differentiableOn_evalSeries_of_isMajorant`: majorant calculus and convergence transfer.

## Source correspondence
Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`
(§3.2 `\label{eqfwithcN}`, §4.1 `\label{thm:holomorphic}`, §4.2 `\label{thm:bounds}`).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2507_13216

public section

open Filter Metric Set Topology
open scoped MvPowerSeries.WithPiTopology NNReal

/-! ### Complex polydiscs -/

/-- Open complex polydisc `𝔻_b^ν = {z ∈ ℂ^ν | ∀ i, ‖z i‖ < b}`. -/
noncomputable def polydisc (ν : ℕ) (b : ℝ) : Set (Fin ν → ℂ) :=
  Set.univ.pi fun _ ↦ Metric.ball 0 b

/-- Closed complex polydisc `{z ∈ ℂ^ν | ∀ i, ‖z i‖ ≤ b}`. -/
noncomputable def closedPolydisc (ν : ℕ) (b : ℝ) : Set (Fin ν → ℂ) :=
  Set.univ.pi fun _ ↦ Metric.closedBall 0 b

theorem polydisc_def (ν : ℕ) (b : ℝ) :
    polydisc ν b = Set.univ.pi fun _ ↦ Metric.ball 0 b := by rfl
theorem closedPolydisc_def (ν : ℕ) (b : ℝ) :
    closedPolydisc ν b = Set.univ.pi fun _ ↦ Metric.closedBall 0 b := by rfl
@[simp] theorem mem_polydisc_iff {ν : ℕ} {b : ℝ} {z : Fin ν → ℂ} :
    z ∈ polydisc ν b ↔ ∀ i : Fin ν, ‖z i‖ < b := by simp [polydisc_def, Set.mem_pi]
@[simp] theorem mem_closedPolydisc_iff {ν : ℕ} {b : ℝ} {z : Fin ν → ℂ} :
    z ∈ closedPolydisc ν b ↔ ∀ i : Fin ν, ‖z i‖ ≤ b := by simp [closedPolydisc_def, Set.mem_pi]
theorem isOpen_polydisc (ν : ℕ) (b : ℝ) : IsOpen (polydisc ν b) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
theorem isCompact_closedPolydisc (ν : ℕ) (b : ℝ) : IsCompact (closedPolydisc ν b) :=
  isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 b
theorem isCompleteReinhardt_polydisc (ν : ℕ) (b : ℝ) :
    Complex.IsCompleteReinhardt (polydisc ν b) :=
  Complex.isCompleteReinhardt_iff.mpr fun _ _ hz hw ↦
    mem_polydisc_iff.mpr fun i ↦ (hw i).trans_lt (mem_polydisc_iff.mp hz i)
theorem zero_mem_polydisc {ν : ℕ} {b : ℝ} (hb : 0 < b) : (0 : Fin ν → ℂ) ∈ polydisc ν b :=
  mem_polydisc_iff.mpr fun _ ↦ by simpa using hb
theorem polydisc_nonempty {ν : ℕ} {b : ℝ} (hb : 0 < b) : (polydisc ν b).Nonempty :=
  ⟨0, zero_mem_polydisc hb⟩
theorem polydisc_subset_closedPolydisc (ν : ℕ) (b : ℝ) : polydisc ν b ⊆ closedPolydisc ν b :=
  Set.pi_mono fun _ _ ↦ ball_subset_closedBall
theorem polydisc_mono {ν : ℕ} {b₁ b₂ : ℝ} (h : b₁ ≤ b₂) : polydisc ν b₁ ⊆ polydisc ν b₂ :=
  fun _ hz ↦ mem_polydisc_iff.mpr fun i ↦ (mem_polydisc_iff.mp hz i).trans_le h
theorem closedPolydisc_subset_polydisc {ν : ℕ} {s b : ℝ} (h : s < b) :
    closedPolydisc ν s ⊆ polydisc ν b :=
  fun _ hz ↦ mem_polydisc_iff.mpr fun i ↦ (mem_closedPolydisc_iff.mp hz i).trans_lt h
theorem polydisc_eq_ball {ν : ℕ} {b : ℝ} (hb : 0 < b) :
    polydisc ν b = Metric.ball (0 : Fin ν → ℂ) b := (ball_pi 0 hb).symm

/-! ### Formal Taylor series and evaluation on polydiscs -/

/-- Formal Taylor series of `f : (Fin ν → ℂ) → ℂ` at the origin. -/
noncomputable def seriesOfFun {ν : ℕ} (f : (Fin ν → ℂ) → ℂ) : FormalSeries ν :=
  fun m : Fin ν →₀ ℕ ↦ Complex.holomorphicTaylorCoeff f 0 m

theorem seriesOfFun_def {ν : ℕ} (f : (Fin ν → ℂ) → ℂ) :
    seriesOfFun f = fun m : Fin ν →₀ ℕ ↦ Complex.holomorphicTaylorCoeff f 0 m := by rfl
@[simp] theorem coeff_seriesOfFun {ν : ℕ} (f : (Fin ν → ℂ) → ℂ) (m : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff m (seriesOfFun f) = Complex.holomorphicTaylorCoeff f 0 m := by rfl
@[simp] theorem constantCoeff_seriesOfFun {ν : ℕ} (f : (Fin ν → ℂ) → ℂ) :
    MvPowerSeries.constantCoeff (seriesOfFun f) = f 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesOfFun, Finsupp.coe_zero,
    Complex.holomorphicTaylorCoeff_zero]

/-- Evaluation of a formal power series `φ ∈ ℂ[[z_1, …, z_ν]]` at `z ∈ ℂ^ν`. -/
noncomputable def evalSeries {ν : ℕ} (φ : FormalSeries ν) (z : Fin ν → ℂ) : ℂ :=
  ∑' m : Fin ν →₀ ℕ, MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j

theorem evalSeries_def {ν : ℕ} (φ : FormalSeries ν) (z : Fin ν → ℂ) :
    evalSeries φ z = ∑' m : Fin ν →₀ ℕ, MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j := by
  rfl
@[simp] theorem evalSeries_zero_series {ν : ℕ} (z : Fin ν → ℂ) :
    evalSeries (0 : FormalSeries ν) z = 0 := by simp [evalSeries_def]
@[simp] theorem evalSeries_zero {ν : ℕ} (φ : FormalSeries ν) :
    evalSeries φ 0 = MvPowerSeries.constantCoeff φ := by
  rw [evalSeries_def, tsum_eq_single (0 : Fin ν →₀ ℕ)]; · simp
  · intro m hm; obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj))
@[simp] theorem evalSeries_monomial {ν : ℕ} (m : Fin ν →₀ ℕ) (c : ℂ) (z : Fin ν → ℂ) :
    evalSeries (MvPowerSeries.monomial m c) z = c * ∏ j : Fin ν, z j ^ m j := by
  classical
  rw [evalSeries_def, tsum_eq_single m fun d hd ↦ by simp [MvPowerSeries.coeff_monomial_ne hd]]
  simp
@[simp] theorem evalSeries_C {ν : ℕ} (c : ℂ) (z : Fin ν → ℂ) :
    evalSeries (MvPowerSeries.C c : FormalSeries ν) z = c := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, evalSeries_monomial]; simp
@[simp] theorem evalSeries_X {ν : ℕ} (i : Fin ν) (z : Fin ν → ℂ) :
    evalSeries (MvPowerSeries.X i : FormalSeries ν) z = z i := by
  classical
  rw [evalSeries_def, tsum_eq_single (Finsupp.single i 1) fun d hd ↦ by
    simp [MvPowerSeries.coeff_X, hd]]
  simp only [MvPowerSeries.coeff_X, ↓reduceIte, one_mul]
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same, pow_one]

private lemma hasSum_evalSeries_iff_fun {ν : ℕ} (φ : FormalSeries ν) (z : Fin ν → ℂ) (v : ℂ) :
    HasSum (fun m : Fin ν →₀ ℕ ↦ MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j) v ↔
      HasSum (fun α : Fin ν → ℕ ↦ (∏ j : Fin ν, z j ^ α j) •
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) φ) v := by
  rw [← (Finsupp.equivFunOnFinite.symm).hasSum_iff]
  exact iff_of_eq (congrArg (fun g ↦ HasSum g v) (funext fun α ↦ by simp [smul_eq_mul, mul_comm]))

/-- Taylor series expansion of a function holomorphic on an open polydisc. -/
theorem hasSum_seriesOfFun {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} {b : ℝ}
    (hf : DifferentiableOn ℂ f (polydisc ν b)) {z : Fin ν → ℂ} (hz : z ∈ polydisc ν b) :
    HasSum (fun m : Fin ν →₀ ℕ ↦ MvPowerSeries.coeff m (seriesOfFun f) * ∏ j : Fin ν, z j ^ m j)
      (f z) := by
  rw [hasSum_evalSeries_iff_fun]
  exact (Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_polydisc ν b)
    (isCompleteReinhardt_polydisc ν b) hf hz).congr_fun fun α ↦ by
      rw [coeff_seriesOfFun, Finsupp.coe_equivFunOnFinite_symm]
/-- Value recovery `evalSeries (seriesOfFun f) z = f z` on an open polydisc. -/
theorem evalSeries_seriesOfFun {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} {b : ℝ}
    (hf : DifferentiableOn ℂ f (polydisc ν b)) {z : Fin ν → ℂ} (hz : z ∈ polydisc ν b) :
    evalSeries (seriesOfFun f) z = f z := (hasSum_seriesOfFun hf hz).tsum_eq
/-- Two functions agreeing on a neighborhood of `0` have the same Taylor series at `0`. -/
theorem seriesOfFun_congr_nhds {ν : ℕ} {f g : (Fin ν → ℂ) → ℂ} (hfg : f =ᶠ[𝓝 0] g) :
    seriesOfFun f = seriesOfFun g := by
  ext m; simp only [coeff_seriesOfFun, Complex.holomorphicTaylorCoeff_def]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [(hfg.iteratedFDeriv ℂ (∑ j, m j)).eq_of_nhds]
/-- Two functions agreeing on a nonempty open polydisc have the same Taylor series at `0`. -/
theorem seriesOfFun_congr_polydisc {ν : ℕ} {f g : (Fin ν → ℂ) → ℂ} {b : ℝ} (hb : 0 < b)
    (hfg : EqOn f g (polydisc ν b)) : seriesOfFun f = seriesOfFun g :=
  seriesOfFun_congr_nhds (eventuallyEq_iff_exists_mem.mpr
    ⟨polydisc ν b, (isOpen_polydisc ν b).mem_nhds (zero_mem_polydisc hb), hfg⟩)
private lemma norm_smul_bound_of_bound {ν : ℕ} {φ : FormalSeries ν} {b C : ℝ} (hb : 0 < b)
    (hφ : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * b ^ m.degree ≤ C) (α : Fin ν → ℕ) :
    ‖(∏ j : Fin ν, (b : ℂ) ^ α j) •
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) φ‖ ≤ C := by
  have hdeg : (Finsupp.equivFunOnFinite.symm α).degree = ∑ j, α j := by
    rw [Finsupp.degree_eq_sum]; rfl
  rw [norm_smul, norm_prod, mul_comm]
  simpa only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hb.le, Finset.prod_pow_eq_pow_sum,
    ← hdeg] using hφ (Finsupp.equivFunOnFinite.symm α)
theorem summable_norm_evalSeries_of_bound {ν : ℕ} {φ : FormalSeries ν} {b C : ℝ} (hb : 0 < b)
    (hφ : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * b ^ m.degree ≤ C)
    {z : Fin ν → ℂ} (hz : z ∈ polydisc ν b) :
    Summable (fun m : Fin ν →₀ ℕ ↦ ‖MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j‖) := by
  rw [← (Finsupp.equivFunOnFinite.symm).summable_iff]
  exact (Complex.summable_norm_monomial_of_norm_smul_le (w := fun _ : Fin ν ↦ (b : ℂ)) (z := z)
    (norm_smul_bound_of_bound hb hφ) fun i ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg hb.le]; exact mem_polydisc_iff.mp hz i).congr
    fun α ↦ by simp [smul_eq_mul, mul_comm]
theorem hasSum_evalSeries_of_bound {ν : ℕ} {φ : FormalSeries ν} {b C : ℝ} (hb : 0 < b)
    (hφ : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * b ^ m.degree ≤ C)
    {z : Fin ν → ℂ} (hz : z ∈ polydisc ν b) :
    HasSum (fun m : Fin ν →₀ ℕ ↦ MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j)
      (evalSeries φ z) := (summable_norm_evalSeries_of_bound hb hφ hz).of_norm.hasSum
theorem analyticOnNhd_evalSeries_of_bound {ν : ℕ} {φ : FormalSeries ν} {b C : ℝ} (hb : 0 < b)
    (hφ : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * b ^ m.degree ≤ C) :
    AnalyticOnNhd ℂ (evalSeries φ) (polydisc ν b) := by
  have heq : evalSeries φ = fun z : Fin ν → ℂ ↦ ∑' α : Fin ν → ℕ, (∏ j : Fin ν, z j ^ α j) •
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) φ := funext fun z ↦ by
    rw [evalSeries_def, ← (Finsupp.equivFunOnFinite.symm).tsum_eq]
    exact tsum_congr fun α ↦ by simp [smul_eq_mul, mul_comm]
  have hdom : (Set.univ.pi fun _ : Fin ν ↦ Metric.ball (0 : ℂ) ‖(b : ℂ)‖) = polydisc ν b := by
    ext z; simp [Complex.norm_real, Real.norm_of_nonneg hb.le, Set.mem_pi]
  rw [heq, ← hdom]
  exact Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le (norm_smul_bound_of_bound hb hφ)
theorem differentiableOn_evalSeries_of_bound {ν : ℕ} {φ : FormalSeries ν} {b C : ℝ} (hb : 0 < b)
    (hφ : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * b ^ m.degree ≤ C) :
    DifferentiableOn ℂ (evalSeries φ) (polydisc ν b) :=
  (analyticOnNhd_evalSeries_of_bound hb hφ).differentiableOn
private theorem seriesOfFun_eq_of_hasSum_polydisc {ν : ℕ} {f : (Fin ν → ℂ) → ℂ}
    {φ : FormalSeries ν} {b : ℝ} (hb : 0 < b) (hf : DifferentiableOn ℂ f (polydisc ν b))
    (hsum : ∀ z ∈ polydisc ν b,
      HasSum (fun m : Fin ν →₀ ℕ ↦ MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j) (f z)) :
    seriesOfFun f = φ := by
  obtain ⟨_, _, huniq⟩ := Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
    (polydisc_nonempty hb) (isOpen_polydisc ν b) (isCompleteReinhardt_polydisc ν b) hf
  have heq :=
    (huniq _ fun z hz ↦ Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_polydisc ν b) (isCompleteReinhardt_polydisc ν b) hf hz).trans
      (huniq _ fun z hz ↦ (hasSum_evalSeries_iff_fun φ z (f z)).mp (hsum z hz)).symm
  ext m; rw [coeff_seriesOfFun]
  have hm := congr_fun heq (Finsupp.equivFunOnFinite m); rwa [Equiv.symm_apply_apply] at hm
theorem seriesOfFun_evalSeries_of_bound {ν : ℕ} {φ : FormalSeries ν} {b C : ℝ} (hb : 0 < b)
    (hφ : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * b ^ m.degree ≤ C) :
    seriesOfFun (evalSeries φ) = φ :=
  seriesOfFun_eq_of_hasSum_polydisc hb (differentiableOn_evalSeries_of_bound hb hφ)
    fun _ hz ↦ hasSum_evalSeries_of_bound hb hφ hz

/-! ### Cauchy estimates on polydiscs -/

theorem cauchy_bound_polydisc {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} {b C : ℝ} (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (polydisc ν b)) (hC : ∀ z ∈ polydisc ν b, ‖f z‖ ≤ C)
    (m : Fin ν →₀ ℕ) : ‖MvPowerSeries.coeff m (seriesOfFun f)‖ ≤ C / b ^ m.degree := by
  rw [coeff_seriesOfFun]
  have hlt : ∀ᶠ r in 𝓝[<] b, ‖Complex.holomorphicTaylorCoeff f 0 m‖ ≤ C / r ^ m.degree := by
    filter_upwards [Ioo_mem_nhdsLT hb] with r ⟨hr0, hrb⟩
    have hsub : (Set.univ.pi fun _ : Fin ν ↦ Metric.closedBall (0 : ℂ) r) ⊆ polydisc ν b :=
      fun _ hz ↦ mem_polydisc_iff.mpr fun j ↦
        (mem_closedBall_zero_iff.mp (hz j trivial)).trans_lt hrb
    exact (Complex.norm_holomorphicTaylorCoeff_le (c := 0) (isOpen_polydisc ν b) hf (fun _ ↦ hr0)
      hsub (fun ζ hζ ↦ hC ζ (hsub (Set.pi_mono (fun _ _ ↦ Metric.sphere_subset_closedBall) hζ)))
      m).trans_eq (by rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, inv_pow,
        div_eq_mul_inv])
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ((continuousAt_const.div
    (continuousAt_id.pow _) (pow_ne_zero _ hb.ne')).tendsto.mono_left nhdsWithin_le_nhds) hlt
theorem cauchy_bound_closedPolydisc {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} {b C : ℝ} (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (polydisc ν b)) (hC : ∀ z ∈ closedPolydisc ν b, ‖f z‖ ≤ C)
    (m : Fin ν →₀ ℕ) : ‖MvPowerSeries.coeff m (seriesOfFun f)‖ ≤ C / b ^ m.degree :=
  cauchy_bound_polydisc hb hf (fun z hz ↦ hC z (polydisc_subset_closedPolydisc ν b hz)) m
theorem exists_bound_of_continuousOn_closedPolydisc {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} {b : ℝ}
    (hf : ContinuousOn f (closedPolydisc ν b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedPolydisc ν b, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedPolydisc ν b).exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
private lemma exists_shrunk_polydisc {ν : ℕ} {b : ℝ} (hb : 0 < b) {z : Fin ν → ℂ}
    (hz : z ∈ polydisc ν b) :
    ∃ s : ℝ, 0 < s ∧ s < b ∧ z ∈ polydisc ν s ∧ closedPolydisc ν s ⊆ polydisc ν b :=
  have hzn : ‖z‖ < b := by simpa [polydisc_eq_ball hb] using hz
  ⟨(‖z‖ + b) / 2, by positivity, by linarith, mem_polydisc_iff.mpr fun j ↦
    (norm_le_pi_norm z j).trans_lt (by linarith), closedPolydisc_subset_polydisc (by linarith)⟩
theorem summable_norm_seriesOfFun {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} {b : ℝ}
    (hf : DifferentiableOn ℂ f (polydisc ν b)) {z : Fin ν → ℂ} (hz : z ∈ polydisc ν b) :
    Summable (fun m : Fin ν →₀ ℕ ↦ ‖MvPowerSeries.coeff m (seriesOfFun f) * ∏ j, z j ^ m j‖) := by
  by_cases hν : ν = 0
  · subst hν; have : Finite (Fin 0 →₀ ℕ) := Finsupp.equivFunOnFinite.finite_iff.mpr inferInstance
    exact Summable.of_finite
  · have hb : 0 < b := (norm_nonneg (z ⟨0, Nat.pos_of_ne_zero hν⟩)).trans_lt
      (mem_polydisc_iff.mp hz ⟨0, Nat.pos_of_ne_zero hν⟩)
    obtain ⟨s, hs0, _, hz_s, hsub⟩ := exists_shrunk_polydisc hb hz
    obtain ⟨C, _, hC⟩ := exists_bound_of_continuousOn_closedPolydisc (hf.continuousOn.mono hsub)
    refine summable_norm_evalSeries_of_bound hs0 (C := C) (fun m ↦ ?_) hz_s
    exact (mul_le_mul_of_nonneg_right (cauchy_bound_closedPolydisc hs0
      (hf.mono ((polydisc_subset_closedPolydisc ν s).trans hsub)) hC m)
      (pow_nonneg hs0.le _)).trans_eq (div_mul_cancel₀ _ (pow_ne_zero _ hs0.ne'))

/-! ### Algebraic properties and composition of `seriesOfFun` -/

private lemma exists_polydisc_differentiableOn_of_analyticAt {κ : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {k : (Fin κ → ℂ) → E} (hk : AnalyticAt ℂ k 0) :
    ∃ r > 0, DifferentiableOn ℂ k (polydisc κ r) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hk.eventually_analyticAt
  exact ⟨ε, hε, fun z hz ↦
    (hball z ((polydisc_eq_ball hε) ▸ hz)).differentiableAt.differentiableWithinAt⟩
private lemma analyticAt_coord {κ : ℕ} (i : Fin κ) (x : Fin κ → ℂ) :
    AnalyticAt ℂ (fun z : Fin κ → ℂ ↦ z i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin κ ↦ ℂ) i).analyticAt x
private lemma hasSum_cauchy_product {ν : ℕ} {a b : (Fin ν →₀ ℕ) → ℂ} {sa sb : ℂ}
    (ha : HasSum a sa) (hb : HasSum b sb)
    (ha_norm : Summable fun m ↦ ‖a m‖) (hb_norm : Summable fun m ↦ ‖b m‖) :
    HasSum (fun m ↦ ∑ kl ∈ Finset.antidiagonal m, a kl.1 * b kl.2) (sa * sb) := by
  have hab := summable_mul_of_summable_norm ha_norm hb_norm
  rw [← ha.tsum_eq, ← hb.tsum_eq,
    ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hab]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hab).hasSum

@[simp] theorem seriesOfFun_zero {ν : ℕ} : seriesOfFun (0 : (Fin ν → ℂ) → ℂ) = 0 :=
  seriesOfFun_eq_of_hasSum_polydisc one_pos (differentiable_const (0 : ℂ)).differentiableOn
    fun _ _ ↦ by simp
@[simp] theorem seriesOfFun_const {ν : ℕ} (c : ℂ) :
    seriesOfFun (fun _ : Fin ν → ℂ ↦ c) = MvPowerSeries.C c := by
  refine seriesOfFun_eq_of_hasSum_polydisc one_pos (differentiable_const c).differentiableOn
    fun z _ ↦ ?_
  classical
  convert hasSum_single (0 : Fin ν →₀ ℕ) (f := fun m : Fin ν →₀ ℕ ↦
    MvPowerSeries.coeff m (MvPowerSeries.C c) * ∏ j : Fin ν, z j ^ m j)
    (fun m hm ↦ by simp [MvPowerSeries.coeff_C, hm]) using 1
  simp
@[simp] theorem seriesOfFun_X {ν : ℕ} (i : Fin ν) :
    seriesOfFun (fun z : Fin ν → ℂ ↦ z i) = MvPowerSeries.X i := by
  refine seriesOfFun_eq_of_hasSum_polydisc one_pos (differentiable_apply i).differentiableOn
    fun z _ ↦ ?_
  classical
  convert hasSum_single (Finsupp.single i 1) (f := fun m : Fin ν →₀ ℕ ↦
    MvPowerSeries.coeff m (MvPowerSeries.X i) * ∏ j : Fin ν, z j ^ m j)
    (fun m hm ↦ by simp [MvPowerSeries.coeff_X, hm]) using 1
  simp only [MvPowerSeries.coeff_X, ↓reduceIte, one_mul]
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same, pow_one]
theorem seriesOfFun_id {ν : ℕ} :
    (fun i : Fin ν ↦ seriesOfFun (fun z : Fin ν → ℂ ↦ z i)) = MvPowerSeries.X :=
  funext seriesOfFun_X
theorem seriesOfFun_add {ν : ℕ} {f g : (Fin ν → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    seriesOfFun (f + g) = seriesOfFun f + seriesOfFun g := by
  obtain ⟨r₁, hr₁, hf₁⟩ := exists_polydisc_differentiableOn_of_analyticAt hf
  obtain ⟨r₂, hr₂, hg₂⟩ := exists_polydisc_differentiableOn_of_analyticAt hg
  have hfr := hf₁.mono (polydisc_mono (min_le_left r₁ r₂))
  have hgr := hg₂.mono (polydisc_mono (min_le_right r₁ r₂))
  refine seriesOfFun_eq_of_hasSum_polydisc (lt_min hr₁ hr₂) (hfr.add hgr) fun z hz ↦ ?_
  exact ((hasSum_seriesOfFun hfr hz).add (hasSum_seriesOfFun hgr hz)).congr_fun fun m ↦ by
    simp [add_mul]
theorem seriesOfFun_smul {ν : ℕ} (c : ℂ) {f : (Fin ν → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    seriesOfFun (c • f) = c • seriesOfFun f := by
  obtain ⟨r, hr, hfr⟩ := exists_polydisc_differentiableOn_of_analyticAt hf
  refine seriesOfFun_eq_of_hasSum_polydisc hr (hfr.const_smul c) fun z hz ↦ ?_
  exact ((hasSum_seriesOfFun hfr hz).mul_left c).congr_fun fun m ↦ by simp [mul_assoc]
theorem seriesOfFun_neg {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    seriesOfFun (-f) = -seriesOfFun f := by simpa using seriesOfFun_smul (-1 : ℂ) hf
theorem seriesOfFun_sub {ν : ℕ} {f g : (Fin ν → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    seriesOfFun (f - g) = seriesOfFun f - seriesOfFun g := by
  rw [sub_eq_add_neg, seriesOfFun_add hf hg.neg, seriesOfFun_neg hg, sub_eq_add_neg]
theorem seriesOfFun_mul {ν : ℕ} {f g : (Fin ν → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    seriesOfFun (f * g) = seriesOfFun f * seriesOfFun g := by
  obtain ⟨r₁, hr₁, hf₁⟩ := exists_polydisc_differentiableOn_of_analyticAt hf
  obtain ⟨r₂, hr₂, hg₂⟩ := exists_polydisc_differentiableOn_of_analyticAt hg
  have hfr := hf₁.mono (polydisc_mono (min_le_left r₁ r₂))
  have hgr := hg₂.mono (polydisc_mono (min_le_right r₁ r₂))
  refine seriesOfFun_eq_of_hasSum_polydisc (lt_min hr₁ hr₂) (hfr.mul hgr) fun z hz ↦ ?_
  refine (hasSum_cauchy_product (hasSum_seriesOfFun hfr hz) (hasSum_seriesOfFun hgr hz)
    (summable_norm_seriesOfFun hfr hz) (summable_norm_seriesOfFun hgr hz)).congr_fun fun m ↦ ?_
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hpow : (∏ j : Fin ν, z j ^ kl.1 j) * ∏ j : Fin ν, z j ^ kl.2 j =
      ∏ j : Fin ν, z j ^ m j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← pow_add, ← Finsupp.add_apply, Finset.mem_antidiagonal.mp hkl]
  rw [mul_mul_mul_comm, hpow]
theorem seriesOfFun_finset_sum {ν : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin ν → ℂ) → ℂ} (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    seriesOfFun (fun z ↦ ∑ i ∈ s, F i z) = ∑ i ∈ s, seriesOfFun (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun z ↦ F a z + ∑ i ∈ s, F i z) = F a + fun z ↦ ∑ i ∈ s, F i z from rfl,
      seriesOfFun_add (hF a (Finset.mem_insert_self a s)) (Finset.analyticAt_fun_sum s
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
theorem seriesOfFun_pow {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    seriesOfFun (fun z ↦ (f z) ^ k) = (seriesOfFun f) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfn : (fun z : Fin ν → ℂ ↦ f z ^ (k + 1)) = (f ^ k) * f := by ext z; simp [pow_succ]
    rw [hfn, seriesOfFun_mul (hf.pow k) hf,
      show seriesOfFun (f ^ k) = (seriesOfFun f) ^ k from ih, ← pow_succ]
theorem seriesOfFun_finset_prod {ν : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin ν → ℂ) → ℂ} (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    seriesOfFun (fun z ↦ ∏ i ∈ s, F i z) = ∏ i ∈ s, seriesOfFun (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [show (fun z ↦ F a z * ∏ i ∈ s, F i z) = F a * fun z ↦ ∏ i ∈ s, F i z from rfl,
      seriesOfFun_mul (hF a (Finset.mem_insert_self a s)) (Finset.analyticAt_fun_prod s
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
theorem seriesOfFun_linearFamily {ν μ : ℕ} (A : Matrix (Fin μ) (Fin ν) ℂ) (i : Fin μ) :
    seriesOfFun (fun z : Fin ν → ℂ ↦ ∑ j : Fin ν, A i j * z j) =
      MvPowerSeries.linearFamily A i := by
  rw [seriesOfFun_finset_sum Finset.univ (F := fun j z ↦ A i j * z j)
    fun j _ ↦ analyticAt_const.mul (analyticAt_coord j 0), MvPowerSeries.linearFamily_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun z : Fin ν → ℂ ↦ A i j * z j) = A i j • fun z : Fin ν → ℂ ↦ z j from rfl,
    seriesOfFun_smul (A i j) (analyticAt_coord j 0), seriesOfFun_X, MvPowerSeries.smul_eq_C_mul]
theorem seriesOfFun_diagLinearFamily {ν : ℕ} (q : Fin ν → ℂ) (i : Fin ν) :
    seriesOfFun (fun z : Fin ν → ℂ ↦ q i * z i) = diagLinearFamily q i := by
  rw [show (fun z : Fin ν → ℂ ↦ q i * z i) = q i • fun z : Fin ν → ℂ ↦ z i from rfl,
    seriesOfFun_smul (q i) (analyticAt_coord i 0), seriesOfFun_X, diagLinearFamily_apply,
    MvPowerSeries.smul_eq_C_mul]

private lemma seriesOfFun_monomial_comp {ν μ : ℕ} {u : Fin μ → (Fin ν → ℂ) → ℂ}
    (hu : ∀ i, AnalyticAt ℂ (u i) 0) (c : ℂ) (d : Fin μ →₀ ℕ) :
    seriesOfFun (fun z ↦ c * ∏ i : Fin μ, u i z ^ d i) =
      MvPowerSeries.C c * ∏ i : Fin μ, seriesOfFun (u i) ^ d i := by
  have hprod : AnalyticAt ℂ (fun z ↦ ∏ i : Fin μ, u i z ^ d i) 0 :=
    Finset.analyticAt_fun_prod Finset.univ (f := fun i z ↦ u i z ^ d i)
      fun i _ ↦ (hu i).pow (d i)
  rw [show (fun z ↦ c * ∏ i : Fin μ, u i z ^ d i) = c • fun z ↦ ∏ i : Fin μ, u i z ^ d i
      from rfl, seriesOfFun_smul c hprod, seriesOfFun_finset_prod Finset.univ
    (F := fun i z ↦ u i z ^ d i) (fun i _ ↦ (hu i).pow (d i)), MvPowerSeries.smul_eq_C_mul]
  simp_rw [fun i ↦ seriesOfFun_pow (hu i) (d i)]
private lemma prod_X_pow_eq_monomial {μ : ℕ} (d : Fin μ →₀ ℕ) :
    (∏ i : Fin μ, (MvPowerSeries.X i : FormalSeries μ) ^ d i) =
      MvPowerSeries.monomial d (1 : ℂ) := by
  have hcoe : (∏ i : Fin μ, (MvPowerSeries.X i : FormalSeries μ) ^ d i) =
      ((∏ i ∈ Finset.univ, MvPolynomial.X i ^ d i : MvPolynomial (Fin μ) ℂ) :
        FormalSeries μ) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  rw [hcoe, MvPolynomial.prod_X_pow, MvPolynomial.coe_monomial,
    show Finsupp.indicator Finset.univ (fun i _ ↦ d i) = d from
      Finsupp.ext fun i ↦ Finsupp.indicator_of_mem (Finset.mem_univ i) _]
private lemma norm_taylor_tail_bound {μ : ℕ} {h : (Fin μ → ℂ) → ℂ} {N : ℕ}
    (hh_an : AnalyticAt ℂ h 0)
    (hh0 : ∀ d : Fin μ →₀ ℕ, d.degree ≤ N → MvPowerSeries.coeff d (seriesOfFun h) = 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R / 4 →
      ∀ w : Fin μ → ℂ, (∀ i, ‖w i‖ ≤ ρ) → ‖h w‖ ≤ C * ρ ^ (N + 1) := by
  obtain ⟨r₁, hr₁, hdiff₁⟩ := exists_polydisc_differentiableOn_of_analyticAt hh_an
  let R : ℝ := r₁ / 2; have hR0 : 0 < R := half_pos hr₁
  have hR_sub : closedPolydisc μ R ⊆ polydisc μ r₁ :=
    closedPolydisc_subset_polydisc (half_lt_self hr₁)
  have hdiffR := hdiff₁.mono ((polydisc_subset_closedPolydisc μ R).trans hR_sub)
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_of_continuousOn_closedPolydisc (hdiff₁.continuousOn.mono hR_sub)
  have hG_sum : Summable (fun d : Fin μ →₀ ℕ ↦ (1 / 2 : ℝ) ^ d.degree) := by
    rw [← (Finsupp.equivFunOnFinite.symm).summable_iff]
    exact (TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin μ ↦ (1 / 2 : ℝ))
      (fun _ ↦ by norm_num)).summable.congr fun α ↦ by
      simp [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]
  refine ⟨R, M₁ * (2 / R) ^ (N + 1) * ∑' d : Fin μ →₀ ℕ, (1 / 2 : ℝ) ^ d.degree,
    hR0, by positivity, fun ρ hρ0 hρR w hw ↦ ?_⟩
  have hw_poly : w ∈ polydisc μ R := mem_polydisc_iff.mpr fun i ↦ (hw i).trans_lt (by linarith)
  have hterm_le : ∀ d : Fin μ →₀ ℕ,
      ‖MvPowerSeries.coeff d (seriesOfFun h) * ∏ i : Fin μ, w i ^ d i‖ ≤
        (M₁ * (2 * ρ / R) ^ (N + 1)) * (1 / 2 : ℝ) ^ d.degree := fun d ↦ by
    by_cases hd : d.degree ≤ N
    · rw [hh0 d hd, zero_mul, norm_zero]; positivity
    · have hprod : ‖∏ i : Fin μ, w i ^ d i‖ ≤ ρ ^ d.degree := by
        calc ‖∏ i : Fin μ, w i ^ d i‖ = ∏ i, ‖w i‖ ^ d i := by simp [norm_prod]
          _ ≤ ∏ i, ρ ^ d i := by gcongr with i; exact hw i
          _ = ρ ^ d.degree := by rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
      have hpow1 : (2 * ρ / R) ^ d.degree ≤ (2 * ρ / R) ^ (N + 1) :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hR0).mpr (by linarith))
          (Nat.lt_of_not_ge hd)
      calc ‖MvPowerSeries.coeff d (seriesOfFun h) * ∏ i : Fin μ, w i ^ d i‖
          ≤ (M₁ / R ^ d.degree) * ρ ^ d.degree := by
              rw [norm_mul]
              exact mul_le_mul (cauchy_bound_closedPolydisc hR0 hdiffR hM₁ d) hprod
                (norm_nonneg _) (div_nonneg hM₁0 (pow_nonneg hR0.le _))
        _ = M₁ * (2 * ρ / R) ^ d.degree * (1 / 2 : ℝ) ^ d.degree := by
              rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, mul_assoc, ← mul_pow]
              congr 3; ring
        _ ≤ (M₁ * (2 * ρ / R) ^ (N + 1)) * (1 / 2 : ℝ) ^ d.degree := by gcongr
  have hsn := summable_norm_seriesOfFun hdiffR hw_poly
  rw [← (hasSum_seriesOfFun hdiffR hw_poly).tsum_eq]
  refine (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hterm_le (hG_sum.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, show 2 * ρ / R = (2 / R) * ρ from by ring, mul_pow]; ring
private lemma order_prod_pow_ge_degree {ν μ : ℕ} {ψ : Fin μ → FormalSeries ν}
    (hψ0 : ∀ i, MvPowerSeries.constantCoeff (ψ i) = 0) (d : Fin μ →₀ ℕ) :
    ((d.degree : ℕ) : ℕ∞) ≤ (d.prod fun i e ↦ ψ i ^ e).order := by
  rw [Finsupp.prod, Finsupp.degree_eq_sum]
  calc ((∑ i : Fin μ, d i : ℕ) : ℕ∞) = ∑ i ∈ d.support, (d i : ℕ∞) := by
        rw [← Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
          Finsupp.notMem_support_iff.mp hi, Nat.cast_sum]
    _ ≤ (∏ i ∈ d.support, ψ i ^ d i).order := by
        induction d.support using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          have ho : (d a : ℕ∞) ≤ (ψ a ^ d a).order := by
            simpa only [nsmul_eq_mul, mul_one] using
              (nsmul_le_nsmul_right
                (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hψ0 a))
                (d a)).trans (MvPowerSeries.le_order_pow (d a))
          exact (add_le_add ho ih).trans MvPowerSeries.le_order_mul

theorem seriesOfFun_comp {ν μ : ℕ} {f : (Fin μ → ℂ) → ℂ} {g : (Fin ν → ℂ) → (Fin μ → ℂ)}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    seriesOfFun (f ∘ g) =
      MvPowerSeries.subst (fun i : Fin μ ↦ seriesOfFun (fun z ↦ g z i)) (seriesOfFun f) := by
  classical
  let ψ : Fin μ → FormalSeries ν := fun i ↦ seriesOfFun (fun z ↦ g z i)
  have hψ0 : ∀ i, MvPowerSeries.constantCoeff (ψ i) = 0 := fun i ↦ by simp [ψ, hg0]
  have hψ_subst := MvPowerSeries.hasSubst_of_constantCoeff_zero hψ0
  have hg_comp : ∀ i : Fin μ, AnalyticAt ℂ (fun z ↦ g z i) 0 := fun i ↦
    (analyticAt_coord i (g 0)).comp hg
  ext m; set N : ℕ := m.degree
  let S : Finset (Fin μ →₀ ℕ) :=
    ((Fintype.piFinset fun _ : Fin μ ↦ Finset.range (N + 1)).image
      Finsupp.equivFunOnFinite.symm).filter fun d ↦ d.degree ≤ N
  have hS_iff : ∀ d : Fin μ →₀ ℕ, d ∈ S ↔ d.degree ≤ N := fun d ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    intro hd; refine ⟨fun i ↦ d i, fun i ↦ ?_, by ext i; simp⟩
    have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    rw [← Finsupp.degree_eq_sum] at hle; exact Nat.lt_succ_of_le (hle.trans hd)
  let φ : FormalSeries μ := seriesOfFun f
  let p : FormalSeries μ := ∑ d ∈ S, MvPowerSeries.monomial d (MvPowerSeries.coeff d φ)
  let pFun : (Fin μ → ℂ) → ℂ :=
    fun w ↦ ∑ d ∈ S, MvPowerSeries.coeff d φ * ∏ i : Fin μ, w i ^ d i
  have hmon_an : ∀ d : Fin μ →₀ ℕ,
      AnalyticAt ℂ (fun w : Fin μ → ℂ ↦ MvPowerSeries.coeff d φ * ∏ i : Fin μ, w i ^ d i) 0 :=
    fun d ↦ analyticAt_const.mul
      (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ (analyticAt_coord i 0).pow (d i))
  have hp_an : AnalyticAt ℂ pFun 0 := Finset.analyticAt_fun_sum S fun d _ ↦ hmon_an d
  have hp_coeff : ∀ d, MvPowerSeries.coeff d p = if d ∈ S then MvPowerSeries.coeff d φ else 0 :=
    fun d ↦ by simp only [p, map_sum, MvPowerSeries.coeff_monomial, Finset.sum_ite_eq]
  have hp_series : seriesOfFun pFun = p := by
    rw [seriesOfFun_finset_sum S fun d _ ↦ hmon_an d]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [seriesOfFun_monomial_comp (fun i ↦ analyticAt_coord i 0)]
    simp_rw [seriesOfFun_X]
    rw [prod_X_pow_eq_monomial, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
  have hp_comp : seriesOfFun (pFun ∘ g) = MvPowerSeries.subst ψ p := by
    rw [show pFun ∘ g = fun z ↦ ∑ d ∈ S, MvPowerSeries.coeff d φ * ∏ i, g z i ^ d i from rfl,
      seriesOfFun_finset_sum S (F := fun d z ↦ MvPowerSeries.coeff d φ * ∏ i, g z i ^ d i)
        fun d _ ↦ (hmon_an d).comp_of_eq hg hg0,
      ← MvPowerSeries.substAlgHom_apply hψ_subst, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [seriesOfFun_monomial_comp hg_comp, MvPowerSeries.substAlgHom_monomial]
    congr 1; rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]]
  have hsubst_eq : MvPowerSeries.coeff m (MvPowerSeries.subst ψ φ) =
      MvPowerSeries.coeff m (MvPowerSeries.subst ψ p) := by
    rw [MvPowerSeries.coeff_subst hψ_subst, MvPowerSeries.coeff_subst hψ_subst]
    refine finsum_congr fun d ↦ ?_
    by_cases hd : d ∈ S
    · rw [hp_coeff d, ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
    · have hcm := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr
        (Nat.lt_of_not_ge fun hle ↦ hd ((hS_iff d).mpr hle))) (order_prod_pow_ge_degree hψ0 d))
      rw [hp_coeff d, ite_eq_right_iff.mpr (fun h ↦ absurd h hd), hcm, smul_zero, smul_zero]
  let h : (Fin μ → ℂ) → ℂ := f - pFun
  have hh_an : AnalyticAt ℂ h 0 := hf.sub hp_an
  have hh_coeff0 : ∀ d : Fin μ →₀ ℕ, d.degree ≤ N →
      MvPowerSeries.coeff d (seriesOfFun h) = 0 := fun d hd ↦ by
    rw [show h = f - pFun from rfl, seriesOfFun_sub hf hp_an, map_sub, hp_series, hp_coeff d,
      ite_eq_left_iff.mpr (fun h' ↦ absurd ((hS_iff d).mpr hd) h')]
    simp [φ]
  have hh_comp0 : MvPowerSeries.coeff m (seriesOfFun (h ∘ g)) = 0 := by
    obtain ⟨R, C₁, hR0, _, hh_bd⟩ := norm_taylor_tail_bound hh_an hh_coeff0
    obtain ⟨C₂, hC₂0, hbig⟩ := hg.differentiableAt.isBigO_sub.exists_pos
    obtain ⟨δ, hδ0, hball⟩ := Metric.eventually_nhds_iff_ball.mp hbig.bound
    obtain ⟨r₂, hr₂, hdiff₂⟩ :=
      exists_polydisc_differentiableOn_of_analyticAt (hh_an.comp_of_eq hg hg0)
    let c := ‖MvPowerSeries.coeff m (seriesOfFun (h ∘ g))‖
    let K := C₁ * C₂ ^ (N + 1); have hK0 : 0 ≤ K := by dsimp [K]; positivity
    let ε₀ := min (min δ r₂) (R / (4 * C₂))
    have hε₀ : 0 < ε₀ := lt_min (lt_min hδ0 hr₂) (by positivity)
    by_contra hne; have hc : 0 < c := norm_pos_iff.mpr hne
    let ε := min (ε₀ / 2) (c / (2 * (K + 1)))
    have hε0 : 0 < ε := lt_min (half_pos hε₀) (by positivity)
    have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
    have hbd_ε : ∀ z ∈ closedPolydisc ν ε, ‖(h ∘ g) z‖ ≤ K * ε ^ (N + 1) := fun z hz ↦ by
      have hzn : ‖z‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε0.le).mpr (mem_closedPolydisc_iff.mp hz)
      have hgz : ‖g z‖ ≤ C₂ * ‖z‖ := by
        simpa [hg0] using hball z (mem_ball_zero_iff.mpr
          (hzn.trans_lt (hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))))
      refine (hh_bd (C₂ * ε) (mul_nonneg hC₂0.le hε0.le) ((mul_le_mul_of_nonneg_left
        (hε_lt.le.trans (min_le_right _ _)) hC₂0.le).trans_eq (by field_simp)) (g z) fun i ↦
        (norm_le_pi_norm (g z) i).trans
          (hgz.trans (mul_le_mul_of_nonneg_left hzn hC₂0.le))).trans_eq
        (by dsimp [K]; rw [mul_pow]; ring)
    have hcb := cauchy_bound_closedPolydisc hε0
      (hdiff₂.mono (polydisc_mono (hε_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _)))))
      hbd_ε m
    rw [mul_div_assoc, show ε ^ (N + 1) / ε ^ m.degree = ε from by
      dsimp [N]; rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hε0.ne')]] at hcb
    have hlt : K * ε < c := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans_lt <| by
      rw [show K * (c / (2 * (K + 1))) = (K / (2 * (K + 1))) * c from by ring]
      exact (mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hc).trans_eq
        (one_mul c)
    linarith
  have hfg_eq : f ∘ g = pFun ∘ g + h ∘ g := by ext z; simp [h]
  rw [hfg_eq, seriesOfFun_add (hp_an.comp_of_eq hg hg0) (hh_an.comp_of_eq hg hg0), map_add,
    hh_comp0, add_zero, hp_comp, hsubst_eq]

/-! ### Extraction of `NonlinPart ν` from tangent-to-identity holomorphic maps -/

theorem coeff_single_seriesOfFun {ν : ℕ} (f : (Fin ν → ℂ) → ℂ) (j : Fin ν) :
    MvPowerSeries.coeff (Finsupp.single j 1) (seriesOfFun f) =
      fderiv ℂ f 0 (Pi.single j 1) := by
  classical
  have hsum1 : (∑ k : Fin ν, (Finsupp.single j 1 : Fin ν →₀ ℕ) k) = 1 := by
    rw [← Finsupp.degree_eq_sum]; simp
  rw [coeff_seriesOfFun, Complex.holomorphicTaylorCoeff_def]
  have hfilt : (Finset.univ.filter fun a : Fin (∑ k, (Finsupp.single j 1) k) → Fin ν ↦
      ∀ k, Fintype.card {l // a l = k} = (Finsupp.single j 1 : Fin ν →₀ ℕ) k) =
      {fun _ ↦ j} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ha ↦ funext fun l ↦ ?_, fun h k ↦ ?_⟩
    · by_contra hne
      have h0 : Fintype.card {l' // a l' = a l} = 0 := by
        rw [ha (a l), Finsupp.single_eq_of_ne hne]
      exact absurd h0 (Fintype.card_pos_iff.mpr ⟨⟨l, rfl⟩⟩).ne'
    · subst h; by_cases hkj : k = j
      · subst hkj; simp [Finsupp.single_eq_same, hsum1]
      · simp [Finsupp.single_eq_of_ne hkj, Ne.symm hkj]
  rw [hfilt, Finset.sum_singleton, hsum1, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_one_apply]

theorem two_le_order_seriesOfFun_sub_X {ν : ℕ} {f : (Fin ν → ℂ) → (Fin ν → ℂ)} {b : ℝ}
    (hb : 0 < b) (hf : DifferentiableOn ℂ f (polydisc ν b)) (hf0 : f 0 = 0)
    (hf1 : fderiv ℂ f 0 = ContinuousLinearMap.id ℂ (Fin ν → ℂ)) (i : Fin ν) :
    (2 : ℕ∞) ≤ (seriesOfFun (fun z ↦ f z i) - MvPowerSeries.X i).order := by
  classical
  refine MvPowerSeries.nat_le_order (n := 2) fun d hd ↦ ?_
  rw [map_sub, sub_eq_zero]
  rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with hd0 | hd1
  · have hd_eq : d = 0 := Finsupp.ext fun k ↦ Nat.le_zero.mp <| by
      simpa [← Finsupp.degree_eq_sum, hd0] using Finset.single_le_sum (f := fun j ↦ d j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    simp [hd_eq, hf0]
  · obtain ⟨j, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hd1
    have hdiff_at := hf.differentiableAt ((isOpen_polydisc ν b).mem_nhds (zero_mem_polydisc hb))
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ν ↦ ℂ) i
    have hfd : fderiv ℂ (fun z ↦ f z i) 0 = proj.comp (fderiv ℂ f 0) :=
      ((proj.hasFDerivAt).comp 0 hdiff_at.hasFDerivAt).fderiv
    rw [coeff_single_seriesOfFun, MvPowerSeries.coeff_X, hfd, hf1, ContinuousLinearMap.comp_id]
    simp only [proj, ContinuousLinearMap.proj_apply, Pi.single_apply,
      Finsupp.single_left_inj (one_ne_zero (α := ℕ)), eq_comm]

/-- Construct a `NonlinPart ν` from a tangent-to-identity holomorphic map on `polydisc ν b`. -/
noncomputable def nonlinPart_of_holomorphic {ν : ℕ} {f : (Fin ν → ℂ) → (Fin ν → ℂ)} {b : ℝ}
    (hb : 0 < b) (hf : DifferentiableOn ℂ f (polydisc ν b)) (hf0 : f 0 = 0)
    (hf1 : fderiv ℂ f 0 = ContinuousLinearMap.id ℂ (Fin ν → ℂ)) : NonlinPart ν where
  toFun i := seriesOfFun (fun z ↦ f z i) - MvPowerSeries.X i
  order_ge_two := two_le_order_seriesOfFun_sub_X hb hf hf0 hf1

@[simp] theorem nonlinPart_of_holomorphic_apply {ν : ℕ} {f : (Fin ν → ℂ) → (Fin ν → ℂ)} {b : ℝ}
    (hb : 0 < b) (hf : DifferentiableOn ℂ f (polydisc ν b)) (hf0 : f 0 = 0)
    (hf1 : fderiv ℂ f 0 = ContinuousLinearMap.id ℂ (Fin ν → ℂ)) (i : Fin ν) :
    nonlinPart_of_holomorphic hb hf hf0 hf1 i =
      seriesOfFun (fun z ↦ f z i) - MvPowerSeries.X i := by rfl

theorem norm_aCoeff_le_of_bound {ν : ℕ} {a : NonlinPart ν} {f : Fin ν → (Fin ν → ℂ) → ℂ}
    {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hdiff : ∀ i, DifferentiableOn ℂ (f i) (polydisc ν b))
    (hser : ∀ i, seriesOfFun (f i) = a i) (hbd : ∀ i, ∀ z ∈ polydisc ν b, ‖f i z‖ ≤ M * b)
    (i : Fin ν) (n : NIndex ν) : ‖a.aCoeff i n‖ ≤ M / b ^ n.absWeight := by
  by_cases hn : n.isShiftNonneg i
  · rw [NonlinPart.aCoeff_def, dite_eq_left hn, ← hser i]
    have hdeg : (n.shiftNat i).degree = n.absWeight + 1 := Int.natCast_inj.mp (by
      rw [← vecSum_natToIntVec, Nat.cast_add, Nat.cast_one, NIndex.natCast_absWeight,
        ← vecSum_basisVec i]
      simp [vecSum_def, NIndex.shiftNat_apply_of_nonneg hn, Finset.sum_add_distrib])
    have hcb := cauchy_bound_polydisc hb (hdiff i) (hbd i) (n.shiftNat i)
    rwa [hdeg, pow_succ, mul_comm (b ^ n.absWeight) b, ← div_div,
      mul_div_cancel_right₀ M hb.ne'] at hcb
  · rw [NonlinPart.aCoeff_eq_zero_of_not_nonneg _ _ _ hn, norm_zero]
    exact div_nonneg hM (pow_nonneg hb.le _)

/-! ### Majorant series `φ ≺ ψ` and convergence transfer -/

/-- Majorant relation `φ ≺ ψ`: `ψ` has real non-negative coefficients dominating `‖coeff m φ‖`. -/
def IsMajorant {ν : ℕ} (φ ψ : FormalSeries ν) : Prop :=
  ∀ m : Fin ν →₀ ℕ,
    (MvPowerSeries.coeff m ψ).im = 0 ∧ ‖MvPowerSeries.coeff m φ‖ ≤ (MvPowerSeries.coeff m ψ).re

/-- Scoped notation `φ ≺ ψ` for `IsMajorant φ ψ`. -/
scoped infixl:50 " ≺ " => IsMajorant

theorem isMajorant_def {ν : ℕ} (φ ψ : FormalSeries ν) :
    IsMajorant φ ψ = ∀ m : Fin ν →₀ ℕ,
      (MvPowerSeries.coeff m ψ).im = 0 ∧
        ‖MvPowerSeries.coeff m φ‖ ≤ (MvPowerSeries.coeff m ψ).re := by rfl
theorem isMajorant_iff {ν : ℕ} {φ ψ : FormalSeries ν} :
    φ ≺ ψ ↔ ∀ m : Fin ν →₀ ℕ,
      (MvPowerSeries.coeff m ψ).im = 0 ∧
        ‖MvPowerSeries.coeff m φ‖ ≤ (MvPowerSeries.coeff m ψ).re := Iff.rfl

namespace IsMajorant

theorem im_eq_zero {ν : ℕ} {φ ψ : FormalSeries ν} (h : φ ≺ ψ) (m : Fin ν →₀ ℕ) :
    (MvPowerSeries.coeff m ψ).im = 0 := (h m).1
theorem norm_le_re {ν : ℕ} {φ ψ : FormalSeries ν} (h : φ ≺ ψ) (m : Fin ν →₀ ℕ) :
    ‖MvPowerSeries.coeff m φ‖ ≤ (MvPowerSeries.coeff m ψ).re := (h m).2
theorem re_nonneg {ν : ℕ} {φ ψ : FormalSeries ν} (h : φ ≺ ψ) (m : Fin ν →₀ ℕ) :
    0 ≤ (MvPowerSeries.coeff m ψ).re := (norm_nonneg _).trans (h.norm_le_re m)
theorem coeff_eq_ofReal_re {ν : ℕ} {φ ψ : FormalSeries ν} (h : φ ≺ ψ) (m : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff m ψ = ((MvPowerSeries.coeff m ψ).re : ℂ) :=
  Complex.ext rfl (h.im_eq_zero m)
theorem norm_le_norm {ν : ℕ} {φ ψ : FormalSeries ν} (h : φ ≺ ψ) (m : Fin ν →₀ ℕ) :
    ‖MvPowerSeries.coeff m φ‖ ≤ ‖MvPowerSeries.coeff m ψ‖ :=
  (h.norm_le_re m).trans_eq <| by
    rw [← Real.norm_of_nonneg (h.re_nonneg m), ← Complex.norm_real, ← h.coeff_eq_ofReal_re m]
theorem zero_left {ν : ℕ} {ψ : FormalSeries ν}
    (hψ : ∀ m : Fin ν →₀ ℕ,
      (MvPowerSeries.coeff m ψ).im = 0 ∧ 0 ≤ (MvPowerSeries.coeff m ψ).re) :
    (0 : FormalSeries ν) ≺ ψ := fun m ↦ ⟨(hψ m).1, by simpa using (hψ m).2⟩
theorem refl_nonneg {ν : ℕ} {ψ : FormalSeries ν}
    (hψ : ∀ m : Fin ν →₀ ℕ,
      (MvPowerSeries.coeff m ψ).im = 0 ∧ 0 ≤ (MvPowerSeries.coeff m ψ).re) :
    ψ ≺ ψ := fun m ↦ ⟨(hψ m).1, by
  have hcoe : MvPowerSeries.coeff m ψ = ((MvPowerSeries.coeff m ψ).re : ℂ) :=
    Complex.ext rfl (hψ m).1
  conv_lhs => rw [hcoe]
  rw [Complex.norm_real, Real.norm_of_nonneg (hψ m).2]⟩
theorem one {ν : ℕ} : (1 : FormalSeries ν) ≺ 1 := refl_nonneg fun m ↦ by
  classical
  simp only [MvPowerSeries.coeff_one]; split_ifs <;> simp
theorem trans {ν : ℕ} {φ₁ φ₂ φ₃ : FormalSeries ν}
    (h₁₂ : φ₁ ≺ φ₂) (h₂₃ : φ₂ ≺ φ₃) : φ₁ ≺ φ₃ := fun m ↦
  ⟨h₂₃.im_eq_zero m, (h₁₂.norm_le_re m).trans ((Complex.re_le_norm _).trans (h₂₃.norm_le_re m))⟩
theorem add {ν : ℕ} {φ₁ ψ₁ φ₂ ψ₂ : FormalSeries ν}
    (h₁ : φ₁ ≺ ψ₁) (h₂ : φ₂ ≺ ψ₂) : φ₁ + φ₂ ≺ ψ₁ + ψ₂ := fun m ↦ by
  simp only [map_add, Complex.add_im, Complex.add_re, h₁.im_eq_zero m, h₂.im_eq_zero m, add_zero,
    true_and]
  exact (norm_add_le _ _).trans (add_le_add (h₁.norm_le_re m) (h₂.norm_le_re m))
theorem smul_of_norm_le {ν : ℕ} {c : ℂ} {r : ℝ} (hcr : ‖c‖ ≤ r) {φ ψ : FormalSeries ν}
    (h : φ ≺ ψ) : c • φ ≺ (r : ℂ) • ψ := fun m ↦ by
  simp only [MvPowerSeries.coeff_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.mul_re, sub_zero, h.im_eq_zero m, mul_zero, true_and]
  rw [norm_mul]; exact mul_le_mul hcr (h.norm_le_re m) (norm_nonneg _) ((norm_nonneg c).trans hcr)
theorem smul_real_nonneg {ν : ℕ} {r : ℝ} (hr : 0 ≤ r) {φ ψ : FormalSeries ν} (h : φ ≺ ψ) :
    (r : ℂ) • φ ≺ (r : ℂ) • ψ :=
  h.smul_of_norm_le (by rw [Complex.norm_real, Real.norm_of_nonneg hr])
theorem mul {ν : ℕ} {φ₁ ψ₁ φ₂ ψ₂ : FormalSeries ν}
    (h₁ : φ₁ ≺ ψ₁) (h₂ : φ₂ ≺ ψ₂) : φ₁ * φ₂ ≺ ψ₁ * ψ₂ := fun m ↦ by
  classical
  simp only [MvPowerSeries.coeff_mul, Complex.im_sum, Complex.re_sum]
  refine ⟨Finset.sum_eq_zero fun p _ ↦
      by simp [Complex.mul_im, h₁.im_eq_zero p.1, h₂.im_eq_zero p.2],
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)⟩
  rw [norm_mul, Complex.mul_re, h₁.im_eq_zero p.1, h₂.im_eq_zero p.2, mul_zero, sub_zero]
  exact mul_le_mul (h₁.norm_le_re p.1) (h₂.norm_le_re p.2) (norm_nonneg _) (h₁.re_nonneg p.1)
theorem pow {ν : ℕ} {φ ψ : FormalSeries ν} (h : φ ≺ ψ) (k : ℕ) : φ ^ k ≺ ψ ^ k := by
  induction k with | zero => exact one | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem finset_sum {ν : ℕ} {ι : Type*} (s : Finset ι) {φ ψ : ι → FormalSeries ν}
    (h : ∀ i ∈ s, φ i ≺ ψ i) : (∑ i ∈ s, φ i) ≺ (∑ i ∈ s, ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m; simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
theorem finset_prod {ν : ℕ} {ι : Type*} (s : Finset ι) {φ ψ : ι → FormalSeries ν}
    (h : ∀ i ∈ s, φ i ≺ ψ i) : (∏ i ∈ s, φ i) ≺ (∏ i ∈ s, ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
theorem pderiv {ν : ℕ} (i : Fin ν) {φ ψ : FormalSeries ν} (h : φ ≺ ψ) :
    MvPowerSeries.pderiv i φ ≺ MvPowerSeries.pderiv i ψ := fun m ↦ by
  simp only [MvPowerSeries.coeff_pderiv, Complex.mul_im, Complex.add_im, Complex.natCast_im,
    Complex.one_im, add_zero, mul_zero, h.im_eq_zero (m + Finsupp.single i 1), zero_mul,
    Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re, sub_zero, true_and]
  rw [norm_mul, show ((m i : ℂ) + 1) = ((m i + 1 : ℕ) : ℂ) by push_cast; rfl,
    Complex.norm_natCast]
  push_cast; exact mul_le_mul_of_nonneg_right (h.norm_le_re _) (by positivity)
theorem hasSum {ν : ℕ} {ι : Type*} {φ ψ : ι → FormalSeries ν} {φSum ψSum : FormalSeries ν}
    (hφ : HasSum φ φSum) (hψ : HasSum ψ ψSum) (h : ∀ i, φ i ≺ ψ i) : φSum ≺ ψSum := fun m ↦ by
  have hφm := (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hφ) m
  have hψm := (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hψ) m
  have hψ_re := Complex.reCLM.hasSum hψm
  have hns : Summable (fun i ↦ ‖MvPowerSeries.coeff m (φ i)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ (h i).norm_le_re m) hψ_re.summable
  refine ⟨(Complex.imCLM.hasSum hψm).unique (hasSum_zero.congr_fun fun i ↦ (h i).im_eq_zero m),
    ?_⟩
  calc ‖MvPowerSeries.coeff m φSum‖ = ‖∑' i, MvPowerSeries.coeff m (φ i)‖ := by rw [hφm.tsum_eq]
    _ ≤ ∑' i, ‖MvPowerSeries.coeff m (φ i)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ (MvPowerSeries.coeff m ψSum).re :=
        (hns.tsum_le_tsum (fun i ↦ (h i).norm_le_re m) hψ_re.summable).trans_eq hψ_re.tsum_eq
theorem tsum {ν : ℕ} {ι : Type*} {φ ψ : ι → FormalSeries ν}
    (hφ : Summable φ) (hψ : Summable ψ) (h : ∀ i, φ i ≺ ψ i) : (∑' i, φ i) ≺ (∑' i, ψ i) :=
  hasSum hφ.hasSum hψ.hasSum h
theorem X {ν : ℕ} (i : Fin ν) :
    (MvPowerSeries.X i : FormalSeries ν) ≺ (MvPowerSeries.X i : FormalSeries ν) :=
  refl_nonneg fun m ↦ by
    classical
    simp only [MvPowerSeries.coeff_X]; split_ifs <;> simp
theorem monomial {ν : ℕ} (m : Fin ν →₀ ℕ) {c : ℂ} {r : ℝ} (hcr : ‖c‖ ≤ r) :
    (MvPowerSeries.monomial m c : FormalSeries ν) ≺
      (MvPowerSeries.monomial m (r : ℂ) : FormalSeries ν) := fun d ↦ by
  classical
  simp only [MvPowerSeries.coeff_monomial]; split_ifs <;> simp [hcr]
theorem C {ν : ℕ} {c : ℂ} {r : ℝ} (hcr : ‖c‖ ≤ r) :
    (MvPowerSeries.C c : FormalSeries ν) ≺ (MvPowerSeries.C (r : ℂ) : FormalSeries ν) := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, ← MvPowerSeries.monomial_zero_eq_C_apply]
  exact monomial 0 hcr
theorem subst {ν μ : ℕ} {u v : Fin μ → FormalSeries ν} {φ ψ : FormalSeries μ}
    (hu : MvPowerSeries.HasSubst u) (hv : MvPowerSeries.HasSubst v)
    (huv : ∀ i, u i ≺ v i) (hφψ : φ ≺ ψ) :
    MvPowerSeries.subst u φ ≺ MvPowerSeries.subst v ψ := fun m ↦ by
  classical
  have hsu := MvPowerSeries.coeff_subst_finite hu φ m
  have hsv := MvPowerSeries.coeff_subst_finite hv ψ m
  let S := hsu.toFinset ∪ hsv.toFinset
  have hm_prod : ∀ d : Fin μ →₀ ℕ, (d.prod fun i e ↦ u i ^ e) ≺ (d.prod fun i e ↦ v i ^ e) :=
    fun d ↦ finset_prod d.support fun i _ ↦ (huv i).pow (d i)
  rw [MvPowerSeries.coeff_subst hu, MvPowerSeries.coeff_subst hv,
    finsum_eq_sum_of_support_subset (s := S) _ (fun d hd ↦
      Finset.mem_coe.mpr (Finset.mem_union_left hsv.toFinset (hsu.mem_toFinset.mpr hd))),
    finsum_eq_sum_of_support_subset (s := S) _ (fun d hd ↦
      Finset.mem_coe.mpr (Finset.mem_union_right hsu.toFinset (hsv.mem_toFinset.mpr hd)))]
  simp_rw [smul_eq_mul]
  rw [Complex.im_sum, Complex.re_sum]
  refine ⟨Finset.sum_eq_zero fun d _ ↦ ?_,
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)⟩
  · rw [Complex.mul_im, hφψ.im_eq_zero d, (hm_prod d).im_eq_zero m, mul_zero, zero_mul, add_zero]
  · rw [norm_mul, Complex.mul_re, hφψ.im_eq_zero d, (hm_prod d).im_eq_zero m, mul_zero, sub_zero]
    exact mul_le_mul (hφψ.norm_le_re d) ((hm_prod d).norm_le_re m) (norm_nonneg _)
      (hφψ.re_nonneg d)

end IsMajorant

/-- Termwise modulus majorant `ā ∈ \tilde{\mathscr{P}}_ν` of `a ∈ \tilde{\mathscr{P}}_ν`. -/
noncomputable def NonlinPart.majorantSeries {ν : ℕ} (a : NonlinPart ν) : NonlinPart ν where
  toFun i := fun m : Fin ν →₀ ℕ ↦ (‖MvPowerSeries.coeff m (a i)‖ : ℂ)
  order_ge_two i := MvPowerSeries.nat_le_order (n := 2) fun d hd ↦ by
    change ((‖MvPowerSeries.coeff d (a i)‖ : ℝ) : ℂ) = 0
    simp [a.coeff_eq_zero_of_degree_le_one i (m := d) (Nat.le_of_lt_succ hd)]

theorem NonlinPart.majorantSeries_def {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) :
    a.majorantSeries i = fun m : Fin ν →₀ ℕ ↦ (‖MvPowerSeries.coeff m (a i)‖ : ℂ) := by rfl
@[simp] theorem NonlinPart.majorantSeries_apply {ν : ℕ} (a : NonlinPart ν) (i : Fin ν)
    (m : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff m (a.majorantSeries i) = (‖MvPowerSeries.coeff m (a i)‖ : ℂ) := by rfl
@[simp] theorem NonlinPart.aCoeff_majorantSeries {ν : ℕ} (a : NonlinPart ν) (i : Fin ν)
    (n : NIndex ν) : a.majorantSeries.aCoeff i n = (‖a.aCoeff i n‖ : ℂ) := by
  by_cases hn : n.isShiftNonneg i
  · simp [NonlinPart.aCoeff_def, hn]
  · simp [NonlinPart.aCoeff_eq_zero_of_not_nonneg _ _ _ hn]
theorem NonlinPart.isMajorant_majorantSeries {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) :
    a i ≺ a.majorantSeries i := fun _ ↦ by simp

/-! ### Convergence on polydiscs and majorant convergence transfer -/

/-- `φ` is convergent on `polydisc ν r` if it is the origin Taylor series of a function
holomorphic on `polydisc ν r`. -/
def IsConvergentOn {ν : ℕ} (φ : FormalSeries ν) (r : ℝ) : Prop :=
  ∃ f : (Fin ν → ℂ) → ℂ, DifferentiableOn ℂ f (polydisc ν r) ∧ seriesOfFun f = φ

theorem isConvergentOn_def {ν : ℕ} (φ : FormalSeries ν) (r : ℝ) :
    IsConvergentOn φ r =
      ∃ f : (Fin ν → ℂ) → ℂ, DifferentiableOn ℂ f (polydisc ν r) ∧ seriesOfFun f = φ := by rfl
theorem isConvergentOn_seriesOfFun {ν : ℕ} {f : (Fin ν → ℂ) → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (polydisc ν r)) :
    IsConvergentOn (seriesOfFun f) r := ⟨f, hf, rfl⟩
theorem isConvergentOn_of_bound {ν : ℕ} {φ : FormalSeries ν} {r C : ℝ} (hr : 0 < r)
    (hφ : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * r ^ m.degree ≤ C) :
    IsConvergentOn φ r :=
  ⟨evalSeries φ, differentiableOn_evalSeries_of_bound hr hφ,
    seriesOfFun_evalSeries_of_bound hr hφ⟩
theorem IsConvergentOn.mono {ν : ℕ} {φ : FormalSeries ν} {r₁ r₂ : ℝ}
    (h : IsConvergentOn φ r₂) (h₁₂ : r₁ ≤ r₂) : IsConvergentOn φ r₁ := by
  rcases h with ⟨f, hf, rfl⟩; exact ⟨f, hf.mono (polydisc_mono h₁₂), rfl⟩
theorem IsConvergentOn.cauchy_bound {ν : ℕ} {φ : FormalSeries ν} {r s : ℝ}
    (h : IsConvergentOn φ r) (hs0 : 0 < s) (hsr : s < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * s ^ m.degree ≤ C := by
  rcases h with ⟨f, hf, rfl⟩
  have hsub := closedPolydisc_subset_polydisc (ν := ν) hsr
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_continuousOn_closedPolydisc (hf.continuousOn.mono hsub)
  exact ⟨C, hC0, fun m ↦ (mul_le_mul_of_nonneg_right (cauchy_bound_closedPolydisc hs0
    (hf.mono ((polydisc_subset_closedPolydisc ν s).trans hsub)) hC m)
    (pow_nonneg hs0.le _)).trans_eq (div_mul_cancel₀ _ (pow_ne_zero _ hs0.ne'))⟩
theorem IsConvergentOn.summable_norm {ν : ℕ} {φ : FormalSeries ν} {r : ℝ}
    (h : IsConvergentOn φ r) {z : Fin ν → ℂ} (hz : z ∈ polydisc ν r) :
    Summable (fun m : Fin ν →₀ ℕ ↦ ‖MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j‖) := by
  rcases h with ⟨f, hf, rfl⟩; exact summable_norm_seriesOfFun hf hz
theorem IsConvergentOn.analyticOnNhd_evalSeries {ν : ℕ} {φ : FormalSeries ν} {r : ℝ}
    (h : IsConvergentOn φ r) : AnalyticOnNhd ℂ (evalSeries φ) (polydisc ν r) := by
  rcases h with ⟨f, hf, rfl⟩
  exact fun z hz ↦ (hf.analyticAt_of_finiteDimensional ((isOpen_polydisc ν r).mem_nhds hz)).congr
    (eventuallyEq_iff_exists_mem.mpr ⟨polydisc ν r, (isOpen_polydisc ν r).mem_nhds hz,
      fun w hw ↦ (evalSeries_seriesOfFun hf hw).symm⟩)
theorem IsConvergentOn.differentiableOn_evalSeries {ν : ℕ} {φ : FormalSeries ν} {r : ℝ}
    (h : IsConvergentOn φ r) : DifferentiableOn ℂ (evalSeries φ) (polydisc ν r) :=
  h.analyticOnNhd_evalSeries.differentiableOn
theorem IsConvergentOn.seriesOfFun_evalSeries {ν : ℕ} {φ : FormalSeries ν} {r : ℝ}
    (hr : 0 < r) (h : IsConvergentOn φ r) : seriesOfFun (evalSeries φ) = φ := by
  rcases h with ⟨f, hf, rfl⟩
  exact seriesOfFun_congr_polydisc hr fun z hz ↦ evalSeries_seriesOfFun hf hz
theorem isConvergentOn_iff_summable {ν : ℕ} {φ : FormalSeries ν} {r : ℝ} (hr : 0 < r) :
    IsConvergentOn φ r ↔ ∀ z ∈ polydisc ν r,
      Summable (fun m : Fin ν →₀ ℕ ↦ MvPowerSeries.coeff m φ * ∏ j : Fin ν, z j ^ m j) := by
  refine ⟨fun h _ hz ↦ (h.summable_norm hz).of_norm, fun hsum ↦ ?_⟩
  have hloc : ∀ s : ℝ, 0 < s → s < r →
      AnalyticOnNhd ℂ (evalSeries φ) (polydisc ν s) ∧ seriesOfFun (evalSeries φ) = φ := by
    intro s hs0 hsr
    have hw : (fun _ : Fin ν ↦ (s : ℂ)) ∈ polydisc ν r := mem_polydisc_iff.mpr fun _ ↦ by
      simpa [Complex.norm_real, Real.norm_of_nonneg hs0.le] using hsr
    obtain ⟨C, hC⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp
      (hsum _ hw).tendsto_cofinite_zero).bddAbove_range_of_cofinite
    have hbd : ∀ m : Fin ν →₀ ℕ, ‖MvPowerSeries.coeff m φ‖ * s ^ m.degree ≤ C := fun m ↦ by
      simpa [norm_prod, Complex.norm_real, Real.norm_of_nonneg hs0.le,
        Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] using hC ⟨m, rfl⟩
    exact ⟨analyticOnNhd_evalSeries_of_bound hs0 hbd, seriesOfFun_evalSeries_of_bound hs0 hbd⟩
  refine ⟨evalSeries φ, AnalyticOnNhd.differentiableOn fun z hz ↦ ?_,
    (hloc (r / 2) (half_pos hr) (half_lt_self hr)).2⟩
  obtain ⟨s, hs0, hsr, hz_s, _⟩ := exists_shrunk_polydisc hr hz
  exact (hloc s hs0 hsr).1 z hz_s
theorem IsConvergentOn.of_isMajorant {ν : ℕ} {φ ψ : FormalSeries ν} {r : ℝ} (hr : 0 < r)
    (hmaj : φ ≺ ψ) (hψ : IsConvergentOn ψ r) : IsConvergentOn φ r := by
  rw [isConvergentOn_iff_summable hr]
  refine fun z hz ↦ .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (hψ.summable_norm hz))
  simp only [norm_mul, norm_prod, norm_pow]
  exact mul_le_mul_of_nonneg_right (hmaj.norm_le_norm m)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
theorem IsConvergentOn.majorantSeries {ν : ℕ} {a : NonlinPart ν} {r : ℝ} (hr : 0 < r)
    (i : Fin ν) (ha : IsConvergentOn (a i) r) : IsConvergentOn (a.majorantSeries i) r := by
  rw [isConvergentOn_iff_summable hr]
  exact fun z hz ↦ Summable.of_norm ((ha.summable_norm hz).congr fun m ↦ by
    simp [NonlinPart.majorantSeries_apply])
theorem analyticOnNhd_evalSeries_of_isMajorant {ν : ℕ} {φ ψ : FormalSeries ν} {r : ℝ}
    (hr : 0 < r) (hmaj : φ ≺ ψ) (hψ : IsConvergentOn ψ r) :
    AnalyticOnNhd ℂ (evalSeries φ) (polydisc ν r) :=
  (hψ.of_isMajorant hr hmaj).analyticOnNhd_evalSeries
theorem differentiableOn_evalSeries_of_isMajorant {ν : ℕ} {φ ψ : FormalSeries ν} {r : ℝ}
    (hr : 0 < r) (hmaj : φ ≺ ψ) (hψ : IsConvergentOn ψ r) :
    DifferentiableOn ℂ (evalSeries φ) (polydisc ν r) :=
  (hψ.of_isMajorant hr hmaj).differentiableOn_evalSeries
theorem seriesOfFun_evalSeries_of_isMajorant {ν : ℕ} {φ ψ : FormalSeries ν} {r : ℝ}
    (hr : 0 < r) (hmaj : φ ≺ ψ) (hψ : IsConvergentOn ψ r) :
    seriesOfFun (evalSeries φ) = φ := (hψ.of_isMajorant hr hmaj).seriesOfFun_evalSeries hr
theorem differentiableOn_evalSeries_majorantSeries {ν : ℕ} {a : NonlinPart ν} {r : ℝ}
    (hr : 0 < r) (i : Fin ν) (ha : IsConvergentOn (a i) r) :
    DifferentiableOn ℂ (evalSeries (a.majorantSeries i)) (polydisc ν r) :=
  (ha.majorantSeries hr i).differentiableOn_evalSeries

end

end Papers.arxiv_2507_13216
