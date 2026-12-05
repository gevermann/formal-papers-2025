module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Bauer, Alice Le Brigant, Cy Maor, "A Riemannian viewpoint on the Amari-Cencov
alpha-connections and Proudman-Johnson equations", arXiv:2508.00371 (v1),
https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifted Diffeomorphism, Lie Algebra, and Density Carriers (`arXiv:2508.00371v1`, Section 3.2)

Foundational analytic and algebraic carriers for Section 3.2 (`The Proudman--Johnson equations and
the non-invariant \dot H^1-metric on Diff(ℝ)`, lines 560–592) of Martin Bauer, Alice Le Brigant,
and Cy Maor, *A Riemannian viewpoint on the Amari-Čencov $\alpha$-connections and Proudman-Johnson
equations* (`arXiv:2508.00371v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00371.MemSobolevInftyOne`: the smooth $L^1$-Sobolev intersection
  $W^{\infty, 1}(\mathbb{R}) = \bigcap_{k \in \mathbb{N}} W^{k, 1}(\mathbb{R})$ with uniform
  boundedness, decay at $\pm\infty$, and closure under linear combinations, products, derivatives,
  `y ↦ exp y - 1`, positive density powers, and diffeomorphism composition.
- `Papers.arxiv_2508_00371.ShiftedDiffLieAlgebra`: the Lie algebra
  $\mathfrak{g} = \{u \in C^\infty(\mathbb{R}) : u' \in W^{\infty, 1}(\mathbb{R}),
  \lim_{x \to -\infty} u(x) = 0\}$ with `AddCommGroup`, `Module ℝ`, `LieRing`, and `LieAlgebra ℝ`.
- `Papers.arxiv_2508_00371.ShiftedDiffeomorphR`: the shifted diffeomorphism group
  $\widetilde{\mathrm{Diff}}(\mathbb{R})$ with `Group` structure under composition.
- `Papers.arxiv_2508_00371.ShiftedDensityR` and
  `Papers.arxiv_2508_00371.ShiftedDensityTangentR`: the space of shifted positive densities
  $\widetilde{\mathrm{Dens}}_+(\mathbb{R})$ and its tangent space $W^{\infty, 1}(\mathbb{R})$.
- `Papers.arxiv_2508_00371.shiftedAlphaFisherRao`,
  `Papers.arxiv_2508_00371.shiftedDensityAlphaChristoffel`,
  `Papers.arxiv_2508_00371.koszul_shiftedDensityAlphaChristoffel`,
  `Papers.arxiv_2508_00371.thetaPullback`, `Papers.arxiv_2508_00371.dThetaPullback`,
  `Papers.arxiv_2508_00371.thetaPushforward`, `Papers.arxiv_2508_00371.dThetaPushforward`, and
  `Papers.arxiv_2508_00371.exists_curve_hasDerivAt_thetaPullback_and_thetaPushforward`:
  the extended $\alpha$-Fisher–Rao metric and its Koszul Levi-Civita $\alpha$-connection on
  $\widetilde{\mathrm{Dens}}_+(\mathbb{R})$, the density pullback bijection $\Theta(\varphi) =
  \varphi^* \mathrm{d}x = \varphi_x \mathrm{d}x$, and the measure-pushforward density $\varphi_*
  \mathrm{d}x$ with global curve realizations of their differentials.

## Source correspondence

- `alpha_v2.tex` (`arXiv:2508.00371v1`, Section 3.2):
  - Lines 560–568 ($\widetilde{\mathrm{Diff}}(\mathbb{R})$, $W^{\infty, 1}(\mathbb{R})$, and
    $\mathfrak{g}$): `MemSobolevInftyOne`, `ShiftedDiffeomorphR`, `ShiftedDiffLieAlgebra`.
  - Lines 585–615 ($\widetilde{\mathrm{Dens}}_+(\mathbb{R})$, extended $\alpha$-Fisher–Rao metric,
    Levi-Civita $\alpha$-connection, and pullback/pushforward maps): `ShiftedDensityR`,
    `ShiftedDensityTangentR`, `shiftedAlphaFisherRao`, `shiftedDensityAlphaChristoffel`,
    `koszul_shiftedDensityAlphaChristoffel`, `thetaPullback`, `dThetaPullback`,
    `thetaPushforward`, `dThetaPushforward`,
    `exists_curve_hasDerivAt_thetaPullback_and_thetaPushforward`.
  - Source discrepancies: none in this module (see `ProudmanJohnson.lean` for
    `\label{lem:pullback}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### Improper Integral and Change-of-Variables Helpers -/

private lemma tendsto_setIntegral_indicator {f g : ℝ → ℝ} {l : Filter ℝ}
    [l.IsCountablyGenerated] {S : ℝ → Set ℝ} (hS : ∀ x, MeasurableSet (S x))
    (hf : Integrable f volume) (hpt : ∀ y, Tendsto (fun x ↦ (S x).indicator f y) l (𝓝 (g y))) :
    Tendsto (fun x : ℝ ↦ ∫ y in S x, f y) l (𝓝 (∫ y, g y)) := by
  simp_rw [← integral_indicator (hS _)]
  exact tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (Eventually.of_forall fun x ↦ hf.aestronglyMeasurable.indicator (hS x))
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self f y)
    hf.norm (Eventually.of_forall hpt)

/-- Decay `∫_{y ≤ x} f(y) dy → 0` as `x → -∞` for any Lebesgue-integrable `f : ℝ → ℝ`. -/
theorem tendsto_setIntegral_Iic_atBot {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun x : ℝ ↦ ∫ y in Iic x, f y) atBot (𝓝 0) := by
  simpa using tendsto_setIntegral_indicator (fun _ ↦ measurableSet_Iic) hf fun y ↦
    tendsto_const_nhds.congr' <| mem_of_superset (Iio_mem_atBot y) fun x hx ↦
      (indicator_of_notMem (notMem_Iic.mpr hx) f).symm

private lemma tendsto_setIntegral_Ici_atTop {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun x : ℝ ↦ ∫ y in Ici x, f y) atTop (𝓝 0) := by
  simpa using tendsto_setIntegral_indicator (fun _ ↦ measurableSet_Ici) hf fun y ↦
    tendsto_const_nhds.congr' <| mem_of_superset (Ioi_mem_atTop y) fun x hx ↦
      (indicator_of_notMem (notMem_Ici.mpr hx) f).symm

private lemma tendsto_setIntegral_Iic_atTop {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun x : ℝ ↦ ∫ y in Iic x, f y) atTop (𝓝 (∫ y, f y)) :=
  tendsto_setIntegral_indicator (fun _ ↦ measurableSet_Iic) hf fun y ↦
    tendsto_const_nhds.congr' <| mem_of_superset (Ici_mem_atTop y) fun _ hx ↦
      (indicator_of_mem (mem_Iic.mpr (mem_Ici.mp hx)) f).symm

/-- Decomposition `∫_{y ≤ x} f(y) dy = ∫_{y ≤ 0} f(y) dy + ∫_0^x f(y) dy` for integrable `f`. -/
theorem setIntegral_Iic_eq_add_intervalIntegral {f : ℝ → ℝ} (hf : Integrable f volume)
    (x : ℝ) : (∫ y in Iic x, f y) = (∫ y in Iic 0, f y) + ∫ y in (0 : ℝ)..x, f y := by
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx, ← setIntegral_union (Iic_disjoint_Ioc (le_refl 0))
      measurableSet_Ioc hf.integrableOn hf.integrableOn, Iic_union_Ioc_eq_Iic hx]
  · rw [intervalIntegral.integral_of_ge hx, ← sub_eq_add_neg, eq_sub_iff_add_eq,
      ← setIntegral_union (Iic_disjoint_Ioc (le_refl x)) measurableSet_Ioc
        hf.integrableOn hf.integrableOn, Iic_union_Ioc_eq_Iic hx]

/-- Fundamental theorem of calculus for improper half-line integrals `x ↦ ∫_{y ≤ x} f(y) dy`. -/
theorem hasDerivAt_setIntegral_Iic {f : ℝ → ℝ} (hfc : Continuous f)
    (hfi : Integrable f volume) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ∫ y in Iic z, f y) (f x) x := by
  rw [funext (setIntegral_Iic_eq_add_intervalIntegral hfi)]
  simpa using (intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 x)
    (hfc.stronglyMeasurableAtFilter volume (𝓝 x)) hfc.continuousAt).const_add (∫ y in Iic 0, f y)

private lemma integrable_and_integral_comp_mul_deriv_aux {φ g : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ_pos : ∀ x, 0 < deriv φ x) (hφ_bot : Tendsto φ atBot atBot)
    (hφ_top : Tendsto φ atTop atTop) (hgc : Continuous g) (hgi : Integrable g volume) :
    Integrable (fun x ↦ g (φ x) * deriv φ x) volume ∧
      (∫ x, g (φ x) * deriv φ x) = ∫ y, g y := by
  have hφd : Differentiable ℝ φ := (contDiff_infty_iff_deriv.mp hφ).1
  have hφ'c : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have h_int_nonneg : ∀ {w : ℝ → ℝ}, Continuous w → Integrable w volume → (∀ y, 0 ≤ w y) →
      Integrable (fun x ↦ w (φ x) * deriv φ x) volume := fun {w} hwc hwi hw0 ↦ by
    have hcont : Continuous (fun x ↦ w (φ x) * deriv φ x) := (hwc.comp hφ.continuous).mul hφ'c
    refine integrable_of_intervalIntegral_norm_bounded (ι := ℝ) (l := atTop)
      (a := fun R ↦ -R) (b := fun R ↦ R) (∫ y, w y)
      (fun R ↦ hcont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with R _
    simp_rw [fun x ↦ Real.norm_of_nonneg (mul_nonneg (hw0 (φ x)) (hφ_pos x).le)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hasDerivAt_setIntegral_Iic hwc hwi (φ x)).comp x (hφd x).hasDerivAt)
      (hcont.intervalIntegrable (-R) R)]
    simp only [Function.comp_apply]
    linarith [setIntegral_nonneg (μ := volume) (s := Iic (φ (-R))) measurableSet_Iic fun y _ ↦
        hw0 y,
      setIntegral_le_integral (s := Iic (φ R)) hwi (Eventually.of_forall hw0)]
  have hint : Integrable (fun x ↦ g (φ x) * deriv φ x) volume :=
    (h_int_nonneg hgc.abs hgi.abs fun y ↦ abs_nonneg (g y)).mono'
      ((hgc.comp hφ.continuous).mul hφ'c).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos x)])
  refine ⟨hint, ?_⟩
  linarith [integral_of_hasDerivAt_of_tendsto
    (fun x ↦ (hasDerivAt_setIntegral_Iic hgc hgi (φ x)).comp x (hφd x).hasDerivAt) hint
    ((tendsto_setIntegral_Iic_atBot hgi).comp hφ_bot)
    ((tendsto_setIntegral_Iic_atTop hgi).comp hφ_top)]

/-! ### The Smooth $L^1$-Sobolev Space $W^{\infty, 1}(\mathbb{R})$ -/

/-- Membership in the smooth `L¹`-Sobolev intersection `W^{∞,1}(ℝ) = ⋂_{k ∈ ℕ} W^{k,1}(ℝ)` of
smooth real-valued functions on `ℝ` whose iterated derivatives of all orders are integrable with
respect to Lebesgue measure. -/
def MemSobolevInftyOne (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ k : ℕ, Integrable (iteratedDeriv k g) volume

theorem memSobolevInftyOne_def (g : ℝ → ℝ) :
    MemSobolevInftyOne g = (ContDiff ℝ ∞ g ∧ ∀ k : ℕ, Integrable (iteratedDeriv k g) volume) := by
  rw [MemSobolevInftyOne]

@[simp, grind =] theorem memSobolevInftyOne_iff (g : ℝ → ℝ) :
    MemSobolevInftyOne g ↔ ContDiff ℝ ∞ g ∧ ∀ k : ℕ, Integrable (iteratedDeriv k g) volume := by
  rw [MemSobolevInftyOne]

/-- Smoothness of a function in `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.contDiff {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) : ContDiff ℝ ∞ g :=
  hg.1

/-- Lebesgue integrability of all iterated derivatives of a function in `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.integrable_iteratedDeriv {g : ℝ → ℝ} (hg : MemSobolevInftyOne g)
    (k : ℕ) : Integrable (iteratedDeriv k g) volume := hg.2 k

/-- Lebesgue integrability of a function in `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.integrable {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    Integrable g volume := by simpa using hg.integrable_iteratedDeriv 0

/-- Closure of `W^{∞,1}(ℝ)` under differentiation. -/
theorem MemSobolevInftyOne.deriv_mem {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    MemSobolevInftyOne (deriv g) :=
  ⟨(contDiff_infty_iff_deriv.mp hg.contDiff).2, fun k ↦ by
    rw [← iteratedDeriv_succ']; exact hg.integrable_iteratedDeriv (k + 1)⟩

/-- Closure of `W^{∞,1}(ℝ)` under iterated differentiation. -/
theorem MemSobolevInftyOne.iteratedDeriv_mem {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) (m : ℕ) :
    MemSobolevInftyOne (iteratedDeriv m g) := by
  induction m generalizing g with
  | zero => simpa using hg
  | succ m ih => rw [iteratedDeriv_succ']; exact ih hg.deriv_mem

private lemma abs_le_setIntegral_unit {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) (x : ℝ)
    {S : Set ℝ} (hsub : Ioc x (x + 1) ⊆ S) :
    |g x| ≤ (∫ y in S, |g y|) + ∫ t in S, |deriv g t| := by
  have hgd : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg.contDiff).1
  have hpt : ∀ y ∈ Ioc x (x + 1), |g x| ≤ |g y| + ∫ t in S, |deriv g t| := fun y hy ↦ by
    have hftc : ∫ t in x..y, deriv g t = g y - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hgd t).hasDerivAt)
        ((hg.deriv_mem.contDiff.continuous).intervalIntegrable x y)
    have hint_le : |∫ t in x..y, deriv g t| ≤ ∫ t in S, |deriv g t| := by
      rw [intervalIntegral.integral_of_le hy.1.le]
      exact abs_integral_le_integral_abs.trans
        (setIntegral_mono_set hg.deriv_mem.integrable.abs.integrableOn
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((Ioc_subset_Ioc_right hy.2).trans hsub).eventuallySubset)
    calc |g x| = |g y - ∫ t in x..y, deriv g t| := congrArg abs (by linarith)
      _ ≤ |g y| + |∫ t in x..y, deriv g t| := abs_sub _ _
      _ ≤ |g y| + ∫ t in S, |deriv g t| := by linarith
  have hmeas : volume.real (Ioc x (x + 1)) = 1 := by simp [Measure.real, Real.volume_Ioc]
  have h_mono : ∫ _ in Ioc x (x + 1), |g x| ≤
      ∫ y in Ioc x (x + 1), (|g y| + ∫ t in S, |deriv g t|) :=
    setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
      (hg.integrable.abs.integrableOn.add (integrableOn_const (by simp [Real.volume_Ioc])))
      measurableSet_Ioc hpt
  rw [setIntegral_const, hmeas, one_smul, integral_add hg.integrable.abs.integrableOn
    (integrableOn_const (by simp [Real.volume_Ioc])), setIntegral_const, hmeas,
    one_smul] at h_mono
  linarith [setIntegral_mono_set hg.integrable.abs.integrableOn
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset]

/-- Uniform `L^∞` Sobolev inequality on `ℝ`: `|g x| ≤ ∫ |g| + ∫ |g'|` for `g ∈ W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.abs_le_integral_add_integral_deriv {g : ℝ → ℝ}
    (hg : MemSobolevInftyOne g) (x : ℝ) : |g x| ≤ (∫ y, |g y|) + ∫ t, |deriv g t| := by
  simpa using abs_le_setIntegral_unit hg x (subset_univ _)

/-- Uniform boundedness of any function in `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.exists_abs_le {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C :=
  ⟨(∫ y, |g y|) + ∫ t, |deriv g t|,
    add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _),
    hg.abs_le_integral_add_integral_deriv⟩

/-- Decay to zero at `-∞` for every function in `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.tendsto_atBot {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    Tendsto g atBot (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ (Real.norm_eq_abs _).trans_le <|
      abs_le_setIntegral_unit hg x fun _ hy ↦ hy.2) <| by
    simpa using ((tendsto_setIntegral_Iic_atBot hg.integrable.abs).comp
      (tendsto_atBot_add_const_right atBot 1 tendsto_id)).add
      ((tendsto_setIntegral_Iic_atBot hg.deriv_mem.integrable.abs).comp
        (tendsto_atBot_add_const_right atBot 1 tendsto_id))

/-- Decay to zero at `+∞` for every function in `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.tendsto_atTop {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    Tendsto g atTop (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ (Real.norm_eq_abs _).trans_le <|
      abs_le_setIntegral_unit hg x fun _ hy ↦ hy.1.le) <| by
    simpa using (tendsto_setIntegral_Ici_atTop hg.integrable.abs).add
      (tendsto_setIntegral_Ici_atTop hg.deriv_mem.integrable.abs)

private def BddSmooth (b : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ b ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv k b x| ≤ C

private lemma BddSmooth.deriv_mem {b : ℝ → ℝ} (hb : BddSmooth b) : BddSmooth (deriv b) :=
  ⟨(contDiff_infty_iff_deriv.mp hb.1).2, fun k ↦ by
    rw [← iteratedDeriv_succ']; exact hb.2 (k + 1)⟩

private lemma MemSobolevInftyOne.bddSmooth {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    BddSmooth g :=
  ⟨hg.contDiff, fun k ↦ let ⟨C, _, hC⟩ := (hg.iteratedDeriv_mem k).exists_abs_le; ⟨C, hC⟩⟩

/-- The zero function belongs to `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.zero : MemSobolevInftyOne 0 :=
  ⟨contDiff_const, fun k ↦ by
    rw [show iteratedDeriv k (0 : ℝ → ℝ) = 0 from funext fun _ ↦ iteratedDeriv_const_zero]
    exact integrable_zero ℝ ℝ volume⟩

/-- Closure of `W^{∞,1}(ℝ)` under addition. -/
theorem MemSobolevInftyOne.add {f g : ℝ → ℝ} (hf : MemSobolevInftyOne f)
    (hg : MemSobolevInftyOne g) : MemSobolevInftyOne (f + g) :=
  ⟨hf.contDiff.add hg.contDiff, fun k ↦ by
    rw [show iteratedDeriv k (f + g) = iteratedDeriv k f + iteratedDeriv k g from
      funext fun _ ↦ iteratedDeriv_add (hf.contDiff.contDiffAt.of_le (by simp))
        (hg.contDiff.contDiffAt.of_le (by simp))]
    exact (hf.integrable_iteratedDeriv k).add (hg.integrable_iteratedDeriv k)⟩

/-- Closure of `W^{∞,1}(ℝ)` under negation. -/
theorem MemSobolevInftyOne.neg {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    MemSobolevInftyOne (-g) :=
  ⟨hg.contDiff.neg, fun k ↦ by
    rw [show iteratedDeriv k (-g) = -iteratedDeriv k g from
      funext fun x ↦ iteratedDeriv_neg k g x]
    exact (hg.integrable_iteratedDeriv k).neg⟩

/-- Closure of `W^{∞,1}(ℝ)` under subtraction. -/
theorem MemSobolevInftyOne.sub {f g : ℝ → ℝ} (hf : MemSobolevInftyOne f)
    (hg : MemSobolevInftyOne g) : MemSobolevInftyOne (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `W^{∞,1}(ℝ)` under scalar multiplication. -/
theorem MemSobolevInftyOne.const_smul {g : ℝ → ℝ} (c : ℝ) (hg : MemSobolevInftyOne g) :
    MemSobolevInftyOne (c • g) :=
  ⟨hg.contDiff.const_smul c, fun k ↦ by
    rw [show iteratedDeriv k (c • g) = c • iteratedDeriv k g from
      funext fun _ ↦ iteratedDeriv_const_smul (hg.contDiff.contDiffAt.of_le (by simp)) c]
    exact (hg.integrable_iteratedDeriv k).smul c⟩

private lemma BddSmooth.mul_memSobolevInftyOne {b g : ℝ → ℝ} (hb : BddSmooth b)
    (hg : MemSobolevInftyOne g) : MemSobolevInftyOne (fun x ↦ b x * g x) := by
  refine ⟨hb.1.mul hg.contDiff, fun k ↦ ?_⟩
  induction k generalizing b g with
  | zero =>
    obtain ⟨C, hC⟩ := hb.2 0
    simpa using hg.integrable.bdd_mul hb.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x ↦ b x * g x) =
        (fun x ↦ deriv b x * g x) + fun x ↦ b x * deriv g x from
      funext fun x ↦ deriv_mul ((contDiff_infty_iff_deriv.mp hb.1).1 x)
        ((contDiff_infty_iff_deriv.mp hg.contDiff).1 x),
      show iteratedDeriv k ((fun x ↦ deriv b x * g x) + fun x ↦ b x * deriv g x) =
        iteratedDeriv k (fun x ↦ deriv b x * g x) + iteratedDeriv k (fun x ↦ b x * deriv g x) from
      funext fun _ ↦ iteratedDeriv_add
        ((hb.deriv_mem.1.mul hg.contDiff).contDiffAt.of_le (by simp))
        ((hb.1.mul hg.deriv_mem.contDiff).contDiffAt.of_le (by simp))]
    exact (ih hb.deriv_mem hg).add (ih hb hg.deriv_mem)

/-- Pointwise multiplication preserves `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.mul {f g : ℝ → ℝ} (hf : MemSobolevInftyOne f)
    (hg : MemSobolevInftyOne g) : MemSobolevInftyOne (fun x ↦ f x * g x) :=
  hf.bddSmooth.mul_memSobolevInftyOne hg

/-- Multiplying a `W^{∞,1}(ℝ)` function by `Real.exp ∘ g` with `g ∈ W^{∞,1}(ℝ)` stays in
`W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.mul_exp {h g : ℝ → ℝ} (hh : MemSobolevInftyOne h)
    (hg : MemSobolevInftyOne g) : MemSobolevInftyOne (fun x ↦ h x * Real.exp (g x)) := by
  have hgd : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg.contDiff).1
  refine ⟨hh.contDiff.mul hg.contDiff.exp, fun k ↦ ?_⟩
  induction k generalizing h with
  | zero =>
    obtain ⟨C, _, hC⟩ := hg.exists_abs_le
    simpa [mul_comm] using hh.integrable.bdd_mul hg.contDiff.exp.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))))
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x ↦ h x * Real.exp (g x)) =
        fun x ↦ (deriv h x + h x * deriv g x) * Real.exp (g x) from funext fun x ↦ by
      rw [((((contDiff_infty_iff_deriv.mp hh.contDiff).1 x).hasDerivAt.fun_mul
        ((hgd x).hasDerivAt.exp))).deriv]; ring]
    exact ih (hh.deriv_mem.add (hh.mul hg.deriv_mem))

/-- Post-composition by `y ↦ exp y - 1` preserves `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.exp_sub_one {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    MemSobolevInftyOne (fun x ↦ Real.exp (g x) - 1) := by
  have hgd : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg.contDiff).1
  refine ⟨hg.contDiff.exp.sub contDiff_const, fun k ↦ ?_⟩
  cases k with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := hg.exists_abs_le
    simpa using (hg.integrable.abs.const_mul (Real.exp C)).mono'
      (hg.contDiff.exp.sub contDiff_const).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.exp) (f' := Real.exp) (s := Icc (-C) C)
          (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt)
          (fun y hy ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
            (Real.exp_le_exp.mpr hy.2))
          (convex_Icc (-C) C) ⟨by linarith, hC0⟩ (abs_le.mp (hC x)))
  | succ k =>
    rw [iteratedDeriv_succ', show deriv (fun x ↦ Real.exp (g x) - 1) =
        fun x ↦ deriv g x * Real.exp (g x) from funext fun x ↦ by
      rw [(((hgd x).hasDerivAt.exp).sub_const (1 : ℝ)).deriv]; ring]
    exact (hg.deriv_mem.mul_exp hg).integrable_iteratedDeriv k

private lemma exists_pos_lower_upper_of_sub_one {h : ℝ → ℝ}
    (hh : MemSobolevInftyOne (fun x ↦ h x - 1)) (hpos : ∀ x, 0 < h x) :
    ∃ δ > 0, ∃ M ≥ 1, δ ≤ 1 ∧ ∀ x : ℝ, δ ≤ h x ∧ h x ≤ M := by
  have hcont : Continuous h := by
    rw [show h = fun x ↦ (h x - 1) + 1 from funext fun x ↦ by ring]
    exact hh.contDiff.continuous.add continuous_const
  obtain ⟨C, _, hC⟩ := hh.exists_abs_le
  have hnhds : Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨A, hA⟩ := mem_atBot_sets.mp (hh.tendsto_atBot.eventually hnhds)
  obtain ⟨B, hB⟩ := mem_atTop_sets.mp (hh.tendsto_atTop.eventually hnhds)
  obtain ⟨x₀, _, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ((min_le_right A 0).trans (le_max_right B 0))) hcont.continuousOn
  refine ⟨min (1 / 2) (h x₀), lt_min (by norm_num) (hpos x₀), 1 + C,
    by linarith [abs_nonneg (h 0 - 1), hC 0], (min_le_left _ _).trans (by norm_num),
    fun x ↦ ⟨?_, by linarith [(le_abs_self (h x - 1)).trans (hC x)]⟩⟩
  by_cases hxa : x ≤ min A 0
  · exact (min_le_left _ _).trans (by linarith [(hA x (hxa.trans (min_le_left A 0))).1])
  · by_cases hxb : max B 0 ≤ x
    · exact (min_le_left _ _).trans (by linarith [(hB x ((le_max_left B 0).trans hxb)).1])
    · exact (min_le_right _ _).trans (hx₀_min ⟨(not_le.mp hxa).le, (not_le.mp hxb).le⟩)

private lemma memSobolevInftyOne_rpow_mul {h r : ℝ → ℝ}
    (hh : MemSobolevInftyOne (fun x ↦ h x - 1)) (hpos : ∀ x, 0 < h x) (p : ℝ)
    (hr : MemSobolevInftyOne r) : MemSobolevInftyOne (fun x ↦ (h x) ^ p * r x) := by
  have hh_smooth : ContDiff ℝ ∞ h := by
    rw [show h = fun x ↦ (h x - 1) + 1 from funext fun x ↦ by ring]
    exact hh.contDiff.add contDiff_const
  have hhd : Differentiable ℝ h := (contDiff_infty_iff_deriv.mp hh_smooth).1
  have hrpow_smooth : ∀ q : ℝ, ContDiff ℝ ∞ (fun x ↦ (h x) ^ q) := fun q ↦
    hh_smooth.rpow_const_of_ne fun x ↦ (hpos x).ne'
  obtain ⟨δ, hδ0, M, _, _, hδM⟩ := exists_pos_lower_upper_of_sub_one hh hpos
  refine ⟨(hrpow_smooth p).mul hr.contDiff, fun k ↦ ?_⟩
  induction k generalizing p r with
  | zero =>
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hδ0.trans_le ht.1).ne')
    simpa using hr.integrable.bdd_mul (hrpow_smooth p).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hK (h x) (hδM x))
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hrd : Differentiable ℝ r := (contDiff_infty_iff_deriv.mp hr.contDiff).1
    rw [show deriv (fun x ↦ (h x) ^ p * r x) = fun x ↦ (h x) ^ (p - 1) *
        (p * deriv (fun y ↦ h y - 1) x * r x + (deriv r x + (h x - 1) * deriv r x)) from
      funext fun x ↦ by
        rw [((((hhd x).hasDerivAt).rpow_const (Or.inl (hpos x).ne')).fun_mul
          (hrd x).hasDerivAt).deriv, show deriv h = deriv (fun x ↦ h x - 1) from
          funext fun _ ↦ by simp,
          show (h x) ^ p = (h x) ^ (p - 1) * h x by
            rw [← Real.rpow_add_one (hpos x).ne' (p - 1)]; congr 1; ring]
        ring]
    exact ih (p - 1)
      (((hh.deriv_mem.const_smul p).mul hr).add (hr.deriv_mem.add (hh.mul hr.deriv_mem)))

private lemma memSobolevInftyOne_rpow_sub_one {h : ℝ → ℝ}
    (hh : MemSobolevInftyOne (fun x ↦ h x - 1)) (hpos : ∀ x, 0 < h x) (p : ℝ) :
    MemSobolevInftyOne (fun x ↦ (h x) ^ p - 1) := by
  have hh_smooth : ContDiff ℝ ∞ h := by
    rw [show h = fun x ↦ (h x - 1) + 1 from funext fun x ↦ by ring]
    exact hh.contDiff.add contDiff_const
  have hhd : Differentiable ℝ h := (contDiff_infty_iff_deriv.mp hh_smooth).1
  have hrpow_smooth : ContDiff ℝ ∞ (fun x ↦ (h x) ^ p - 1) :=
    (hh_smooth.rpow_const_of_ne fun x ↦ (hpos x).ne').sub contDiff_const
  obtain ⟨δ, hδ0, M, hM1, hδ1, hδM⟩ := exists_pos_lower_upper_of_sub_one hh hpos
  refine ⟨hrpow_smooth, fun k ↦ ?_⟩
  cases k with
  | zero =>
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (hδ0.trans_le ht.1).ne'))
    exact (hh.integrable.abs.const_mul (max L 0)).mono'
      hrpow_smooth.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t : ℝ ↦ t ^ p) (f' := fun t : ℝ ↦ p * t ^ (p - 1)) (s := Icc δ M)
          (fun t ht ↦ by
            have hd := (hasDerivAt_id t).rpow_const (p := p) (Or.inl (hδ0.trans_le ht.1).ne')
            rw [one_mul] at hd; exact hd.hasDerivWithinAt)
          (fun t ht ↦ (hL t ht).trans (le_max_left L 0)) (convex_Icc δ M) ⟨hδ1, hM1⟩ (hδM x))
  | succ k =>
    rw [iteratedDeriv_succ', show deriv (fun x ↦ (h x) ^ p - 1) =
        fun x ↦ (h x) ^ (p - 1) * (p • deriv (fun y ↦ h y - 1)) x from funext fun x ↦ by
      rw [((((hhd x).hasDerivAt).rpow_const (Or.inl (hpos x).ne')).sub_const (1 : ℝ)).deriv,
        show deriv h = deriv (fun x ↦ h x - 1) from funext fun _ ↦ by simp,
        Pi.smul_apply, smul_eq_mul]; ring]
    exact (memSobolevInftyOne_rpow_mul hh hpos (p - 1)
      (hh.deriv_mem.const_smul p)).integrable_iteratedDeriv k

/-- The Gaussian profile `x ↦ exp (-x ^ 2)` belongs to `W^{∞,1}(ℝ)`. -/
theorem memSobolevInftyOne_gaussian : MemSobolevInftyOne (fun x ↦ Real.exp (-x ^ 2)) := by
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.exp (-x ^ 2)) := (contDiff_fun_id.pow 2).neg.exp
  have hpow_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-x ^ 2)) volume := fun m ↦ by
    let C : ℝ := max (Real.exp (1 / 2)) (2 ^ m * (m.factorial : ℝ))
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono'
      ((continuous_pow m).mul hsmooth.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), neg_mul]
    by_cases hx : |x| ≤ 1
    · have h2 : Real.exp (-x ^ 2) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 * x ^ 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc |x| ^ m * Real.exp (-x ^ 2) ≤ 1 * Real.exp (-x ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx) (Real.exp_pos _).le
        _ ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 * x ^ 2)) := by linarith
        _ ≤ C * Real.exp (-(1 / 2 * x ^ 2)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hx2 : |x| ≤ x ^ 2 := by nlinarith [sq_abs x, not_le.mp hx]
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
      have hpow_le : ((1 / 2 : ℝ) * x ^ 2) ^ m ≤ m.factorial * Real.exp (1 / 2 * x ^ 2) := by
        linarith [(div_le_iff₀ hfac_pos).mp
          (Real.pow_div_factorial_le_exp (1 / 2 * x ^ 2) (by positivity) m)]
      have hxm : |x| ^ m ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2 * x ^ 2) := by
        calc |x| ^ m ≤ (x ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg x) hx2 m
          _ = 2 ^ m * ((1 / 2 : ℝ) * x ^ 2) ^ m := by rw [← mul_pow]; ring
          _ ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2 * x ^ 2) := by
              linarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ 2 ^ m)]
      calc |x| ^ m * Real.exp (-x ^ 2)
          ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2 * x ^ 2) * Real.exp (-x ^ 2) :=
            mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le
        _ = 2 ^ m * (m.factorial : ℝ) * Real.exp (-(1 / 2 * x ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C * Real.exp (-(1 / 2 * x ^ 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hmain : ∀ k m : ℕ,
      Integrable (iteratedDeriv k (fun x : ℝ ↦ x ^ m * Real.exp (-x ^ 2))) volume := by
    intro k
    induction k with
    | zero => intro m; simpa using hpow_int m
    | succ k ih =>
      intro m; rw [iteratedDeriv_succ']
      let fm : ℕ → ℝ → ℝ := fun d x ↦ x ^ d * Real.exp (-x ^ 2)
      have hcf : ∀ d : ℕ, ContDiff ℝ ∞ (fm d) := fun d ↦ (contDiff_fun_id.pow d).mul hsmooth
      have hexp_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
          ((-2 * x) * Real.exp (-x ^ 2)) x := fun x ↦ by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (((hasDerivAt_pow 2 x).fun_neg).exp)
      cases m with
      | zero =>
        change Integrable (iteratedDeriv k (deriv (fm 0))) volume
        rw [show deriv (fm 0) = (-2 : ℝ) • fm 1 from funext fun x ↦ by
          rw [(by simpa [fm] using hexp_d x : HasDerivAt (fm 0) _ x).deriv]; simp [fm]; ring,
          show iteratedDeriv k ((-2 : ℝ) • fm 1) = (-2 : ℝ) • iteratedDeriv k (fm 1) from
            funext fun _ ↦ iteratedDeriv_const_smul ((hcf 1).contDiffAt.of_le (by simp)) (-2 : ℝ)]
        exact (ih 1).smul (-2 : ℝ)
      | succ m =>
        change Integrable (iteratedDeriv k (deriv (fm (m + 1)))) volume
        rw [show deriv (fm (m + 1)) = ((m + 1 : ℝ) • fm m) + ((-2 : ℝ) • fm (m + 2)) from
          funext fun x ↦ by
            have h := ((hasDerivAt_pow (m + 1) x).fun_mul (hexp_d x)).deriv
            change deriv (fun y : ℝ ↦ y ^ (m + 1) * Real.exp (-y ^ 2)) x = _
            rw [h]; simp only [fm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring,
          show iteratedDeriv k (((m + 1 : ℝ) • fm m) + ((-2 : ℝ) • fm (m + 2))) =
            (m + 1 : ℝ) • iteratedDeriv k (fm m) + (-2 : ℝ) • iteratedDeriv k (fm (m + 2)) from
          funext fun x ↦ by
            rw [iteratedDeriv_add (f := (m + 1 : ℝ) • fm m) (g := (-2 : ℝ) • fm (m + 2))
              (((hcf m).const_smul (m + 1 : ℝ)).contDiffAt.of_le (by simp))
              (((hcf (m + 2)).const_smul (-2 : ℝ)).contDiffAt.of_le (by simp)),
              iteratedDeriv_const_smul ((hcf m).contDiffAt.of_le (by simp)) (m + 1 : ℝ),
              iteratedDeriv_const_smul ((hcf (m + 2)).contDiffAt.of_le (by simp)) (-2 : ℝ)]; rfl]
        exact ((ih m).smul (m + 1 : ℝ)).add ((ih (m + 2)).smul (-2 : ℝ))
  exact ⟨hsmooth, fun k ↦ by simpa using hmain k 0⟩

/-! ### The Lie Algebra $\mathfrak{g}$ and Shifted Diffeomorphisms -/

/-- The Lie algebra `𝔤 = {u ∈ C^∞(ℝ) : u' ∈ W^{∞,1}(ℝ) ∧ lim_{x → -∞} u(x) = 0}` of smooth
velocity fields on `ℝ` decaying at `-∞` with `W^{∞,1}(ℝ)` derivative. -/
@[ext]
structure ShiftedDiffLieAlgebra where
  /-- Underlying smooth velocity function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Smoothness of the velocity profile. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- Membership of the spatial derivative in `W^{∞,1}(ℝ)`. -/
  memSobolevInftyOne_deriv : MemSobolevInftyOne (deriv toFun)
  /-- Decay to zero at `-∞`. -/
  tendsto_atBot : Tendsto toFun atBot (𝓝 0)

instance : CoeFun ShiftedDiffLieAlgebra (fun _ ↦ ℝ → ℝ) := ⟨ShiftedDiffLieAlgebra.toFun⟩

@[simp] theorem ShiftedDiffLieAlgebra.coe_mk (f : ℝ → ℝ) (hc hd ht) :
    ((⟨f, hc, hd, ht⟩ : ShiftedDiffLieAlgebra) : ℝ → ℝ) = f := rfl

/-- Differentiability of `u ∈ 𝔤`. -/
theorem ShiftedDiffLieAlgebra.differentiable (u : ShiftedDiffLieAlgebra) : Differentiable ℝ u :=
  (contDiff_infty_iff_deriv.mp u.contDiff).1

/-- Integral representation `u(x) = ∫_{y ≤ x} u'(y) dy` from `-∞`. -/
theorem ShiftedDiffLieAlgebra.eq_integral_Iic_deriv (u : ShiftedDiffLieAlgebra) (x : ℝ) :
    u x = ∫ y in Iic x, deriv u y := by
  linarith [integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (m := 0)
    (fun y _ ↦ (u.differentiable y).hasDerivAt)
    (u.memSobolevInftyOne_deriv.integrable.integrableOn (s := Iic x)) u.tendsto_atBot]

/-- Global `L^∞` bound `|u(x)| ≤ ∫ |u'(y)| dy` for `u ∈ 𝔤`. -/
theorem ShiftedDiffLieAlgebra.abs_le_integral_abs_deriv (u : ShiftedDiffLieAlgebra) (x : ℝ) :
    |u x| ≤ ∫ y, |deriv u y| := by
  rw [u.eq_integral_Iic_deriv x]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral u.memSobolevInftyOne_deriv.integrable.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _))

private lemma ShiftedDiffLieAlgebra.bddSmooth (u : ShiftedDiffLieAlgebra) : BddSmooth u :=
  ⟨u.contDiff, fun
    | 0 => ⟨∫ y, |deriv u y|, fun x ↦ by simpa using u.abs_le_integral_abs_deriv x⟩
    | k + 1 => by
      rw [iteratedDeriv_succ']
      obtain ⟨C, _, hC⟩ := (u.memSobolevInftyOne_deriv.iteratedDeriv_mem k).exists_abs_le
      exact ⟨C, hC⟩⟩

/-- Multiplying `u ∈ 𝔤` by any `g ∈ W^{∞,1}(ℝ)` yields a function in `W^{∞,1}(ℝ)`. -/
theorem ShiftedDiffLieAlgebra.mul_memSobolevInftyOne (u : ShiftedDiffLieAlgebra) {g : ℝ → ℝ}
    (hg : MemSobolevInftyOne g) : MemSobolevInftyOne (fun x ↦ u x * g x) :=
  u.bddSmooth.mul_memSobolevInftyOne hg

/-- Elements of `𝔤` are uniquely determined by their spatial derivative. -/
theorem ShiftedDiffLieAlgebra.eq_of_deriv_eq {u v : ShiftedDiffLieAlgebra}
    (h : deriv (u : ℝ → ℝ) = deriv (v : ℝ → ℝ)) : u = v := by
  ext x; rw [u.eq_integral_Iic_deriv x, v.eq_integral_Iic_deriv x, h]

/-- Embedding `W^{∞,1}(ℝ)` into `𝔤`. -/
@[expose] def ShiftedDiffLieAlgebra.ofMemSobolevInftyOne {g : ℝ → ℝ}
    (hg : MemSobolevInftyOne g) : ShiftedDiffLieAlgebra :=
  ⟨g, hg.contDiff, hg.deriv_mem, hg.tendsto_atBot⟩

@[simp, grind =] theorem ShiftedDiffLieAlgebra.ofMemSobolevInftyOne_apply {g : ℝ → ℝ}
    (hg : MemSobolevInftyOne g) (x : ℝ) :
    ShiftedDiffLieAlgebra.ofMemSobolevInftyOne hg x = g x := rfl

instance : Zero ShiftedDiffLieAlgebra :=
  ⟨ShiftedDiffLieAlgebra.ofMemSobolevInftyOne MemSobolevInftyOne.zero⟩
instance : Add ShiftedDiffLieAlgebra :=
  ⟨fun u v ↦ ⟨fun x ↦ u x + v x, u.contDiff.add v.contDiff, by
    rw [show deriv (fun x ↦ u x + v x) = deriv u + deriv v from
      funext fun x ↦ deriv_add (u.differentiable x) (v.differentiable x)]
    exact u.memSobolevInftyOne_deriv.add v.memSobolevInftyOne_deriv,
    by simpa using u.tendsto_atBot.add v.tendsto_atBot⟩⟩
instance : Neg ShiftedDiffLieAlgebra :=
  ⟨fun u ↦ ⟨fun x ↦ -u x, u.contDiff.neg, by
    rw [show deriv (fun x ↦ -u x) = -deriv u from funext fun _ ↦ deriv.neg]
    exact u.memSobolevInftyOne_deriv.neg, by simpa using u.tendsto_atBot.neg⟩⟩
instance : Sub ShiftedDiffLieAlgebra := ⟨fun u v ↦ u + -v⟩
instance : SMul ℝ ShiftedDiffLieAlgebra :=
  ⟨fun c u ↦ ⟨fun x ↦ c * u x, u.contDiff.const_smul c, by
    rw [show deriv (fun x ↦ c * u x) = c • deriv u from
      funext fun x ↦ deriv_const_mul c (u.differentiable x)]
    exact u.memSobolevInftyOne_deriv.const_smul c,
    by simpa using u.tendsto_atBot.const_mul c⟩⟩

@[simp] theorem ShiftedDiffLieAlgebra.zero_apply (x : ℝ) : (0 : ShiftedDiffLieAlgebra) x = 0 :=
  rfl
@[simp] theorem ShiftedDiffLieAlgebra.add_apply (u v : ShiftedDiffLieAlgebra) (x : ℝ) :
    (u + v) x = u x + v x := rfl
@[simp] theorem ShiftedDiffLieAlgebra.neg_apply (u : ShiftedDiffLieAlgebra) (x : ℝ) :
    (-u) x = -u x := rfl
@[simp] theorem ShiftedDiffLieAlgebra.sub_apply (u v : ShiftedDiffLieAlgebra) (x : ℝ) :
    (u - v) x = u x - v x := rfl
@[simp] theorem ShiftedDiffLieAlgebra.smul_apply (c : ℝ) (u : ShiftedDiffLieAlgebra) (x : ℝ) :
    (c • u) x = c * u x := rfl

instance : AddCommGroup ShiftedDiffLieAlgebra where
  add_assoc _ _ _ := by ext x; exact add_assoc _ _ _
  zero_add _ := by ext x; exact zero_add _
  add_zero _ := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext x; exact neg_add_cancel _
  add_comm _ _ := by ext x; exact add_comm _ _

instance : Module ℝ ShiftedDiffLieAlgebra where
  one_smul _ := by ext x; exact one_mul _
  mul_smul _ _ _ := by ext x; exact mul_assoc _ _ _
  smul_zero _ := by ext x; exact mul_zero _
  smul_add _ _ _ := by ext x; exact mul_add _ _ _
  add_smul _ _ _ := by ext x; exact add_mul _ _ _
  zero_smul _ := by ext x; exact zero_mul _

/-- Vector-field Lie bracket `[u, v](x) = u'(x) v(x) - u(x) v'(x)` on `𝔤`. -/
def ShiftedDiffLieAlgebra.lieBracket (u v : ShiftedDiffLieAlgebra) : ShiftedDiffLieAlgebra :=
  have h1 : MemSobolevInftyOne (fun x ↦ deriv u x * v x) := by
    simpa [mul_comm] using v.mul_memSobolevInftyOne u.memSobolevInftyOne_deriv
  ShiftedDiffLieAlgebra.ofMemSobolevInftyOne
    (h1.sub (u.mul_memSobolevInftyOne v.memSobolevInftyOne_deriv))

@[simp, grind =] theorem ShiftedDiffLieAlgebra.lieBracket_apply (u v : ShiftedDiffLieAlgebra)
    (x : ℝ) : u.lieBracket v x = deriv u x * v x - u x * deriv v x := by rw [lieBracket]; rfl

instance : Bracket ShiftedDiffLieAlgebra ShiftedDiffLieAlgebra :=
  ⟨ShiftedDiffLieAlgebra.lieBracket⟩

instance : LieRing ShiftedDiffLieAlgebra where
  add_lie u v _ := by
    ext x; simp only [Bracket.bracket, ShiftedDiffLieAlgebra.lieBracket_apply,
      ShiftedDiffLieAlgebra.add_apply]
    rw [show deriv ((u + v : ShiftedDiffLieAlgebra) : ℝ → ℝ) x = deriv u x + deriv v x from
      deriv_add (u.differentiable x) (v.differentiable x)]; ring
  lie_add _ v w := by
    ext x; simp only [Bracket.bracket, ShiftedDiffLieAlgebra.lieBracket_apply,
      ShiftedDiffLieAlgebra.add_apply]
    rw [show deriv ((v + w : ShiftedDiffLieAlgebra) : ℝ → ℝ) x = deriv v x + deriv w x from
      deriv_add (v.differentiable x) (w.differentiable x)]; ring
  lie_self _ := by
    ext x; simp only [Bracket.bracket, ShiftedDiffLieAlgebra.lieBracket_apply,
      ShiftedDiffLieAlgebra.zero_apply]; ring
  leibniz_lie u v w := by
    have hd_lie : ∀ (a b : ShiftedDiffLieAlgebra) (x : ℝ), deriv (a.lieBracket b : ℝ → ℝ) x =
        deriv (deriv a) x * b x - a x * deriv (deriv b) x := fun a b x ↦ by
      have hda := (contDiff_infty_iff_deriv.mp a.memSobolevInftyOne_deriv.contDiff).1 x
      have hdb := (contDiff_infty_iff_deriv.mp b.memSobolevInftyOne_deriv.contDiff).1 x
      rw [show (a.lieBracket b : ℝ → ℝ) = fun y ↦ deriv a y * b y - a y * deriv b y from
        funext (a.lieBracket_apply b),
        (((hda.hasDerivAt.fun_mul (b.differentiable x).hasDerivAt).fun_sub
          ((a.differentiable x).hasDerivAt.fun_mul hdb.hasDerivAt))).deriv]; ring
    ext x; simp only [Bracket.bracket, ShiftedDiffLieAlgebra.lieBracket_apply,
      ShiftedDiffLieAlgebra.add_apply, hd_lie]; ring

instance : LieAlgebra ℝ ShiftedDiffLieAlgebra where
  lie_smul c _ v := by
    ext x; simp only [Bracket.bracket, ShiftedDiffLieAlgebra.lieBracket_apply,
      ShiftedDiffLieAlgebra.smul_apply]
    rw [show deriv ((c • v : ShiftedDiffLieAlgebra) : ℝ → ℝ) x = c * deriv v x from
      deriv_const_mul c (v.differentiable x)]; ring

/-- Gaussian velocity profile `u₀(x) = exp (-x ^ 2) ∈ 𝔤`. -/
def gaussianVelocity : ShiftedDiffLieAlgebra :=
  ShiftedDiffLieAlgebra.ofMemSobolevInftyOne memSobolevInftyOne_gaussian

@[simp, grind =] theorem gaussianVelocity_apply (x : ℝ) :
    gaussianVelocity x = Real.exp (-x ^ 2) := by
  rw [gaussianVelocity, ShiftedDiffLieAlgebra.ofMemSobolevInftyOne_apply]

/-- Explicit derivative `(gaussianVelocity)'(x) = -2 x exp (-x ^ 2)`. -/
theorem deriv_gaussianVelocity (x : ℝ) :
    deriv (gaussianVelocity : ℝ → ℝ) x = -2 * x * Real.exp (-x ^ 2) := by
  rw [show (gaussianVelocity : ℝ → ℝ) = fun y ↦ Real.exp (-y ^ 2) from
    funext gaussianVelocity_apply]
  exact (by simpa [mul_comm, mul_left_comm, mul_assoc] using
    (((hasDerivAt_pow 2 x).fun_neg).exp) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x).deriv

/-- The group `Diff̃(ℝ) = {φ(x) = x + f(x) : f' ∈ W^{∞,1}(ℝ), f' > -1, lim_{x → -∞} f(x) = 0}`
of shifted orientation-preserving diffeomorphisms of the real line. -/
@[ext]
structure ShiftedDiffeomorphR where
  /-- Shift profile `f` with `φ(x) = x + f(x)`. -/
  shift : ℝ → ℝ
  /-- Smoothness of the shift profile. -/
  contDiff_shift : ContDiff ℝ ∞ shift
  /-- Membership of `f'` in `W^{∞,1}(ℝ)`. -/
  memSobolevInftyOne_deriv : MemSobolevInftyOne (deriv shift)
  /-- Orientation-preserving lower bound `f'(x) > -1`. -/
  deriv_gt_neg_one : ∀ x : ℝ, -1 < deriv shift x
  /-- Decay `lim_{x → -∞} f(x) = 0`. -/
  tendsto_atBot : Tendsto shift atBot (𝓝 0)

/-- Underlying diffeomorphism map `x ↦ x + φ.shift x`. -/
@[expose] def ShiftedDiffeomorphR.toFun (φ : ShiftedDiffeomorphR) (x : ℝ) : ℝ := x + φ.shift x

instance : CoeFun ShiftedDiffeomorphR (fun _ ↦ ℝ → ℝ) := ⟨ShiftedDiffeomorphR.toFun⟩

/-- Pointwise evaluation `φ x = x + φ.shift x` of `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.coe_apply (φ : ShiftedDiffeomorphR) (x : ℝ) :
    φ x = x + φ.shift x := rfl

/-- Extensionality of `φ, ψ ∈ Diff̃(ℝ)` by pointwise values on `ℝ`. -/
theorem ShiftedDiffeomorphR.ext_apply {φ ψ : ShiftedDiffeomorphR} (h : ∀ x : ℝ, φ x = ψ x) :
    φ = ψ := by ext x; have hx := h x; simp only [coe_apply] at hx; linarith

/-- The shift of `φ ∈ Diff̃(ℝ)` viewed as an element of `𝔤`. -/
@[expose] def ShiftedDiffeomorphR.shiftLie (φ : ShiftedDiffeomorphR) : ShiftedDiffLieAlgebra :=
  ⟨φ.shift, φ.contDiff_shift, φ.memSobolevInftyOne_deriv, φ.tendsto_atBot⟩

/-- Smoothness of `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.contDiff (φ : ShiftedDiffeomorphR) : ContDiff ℝ ∞ φ :=
  contDiff_fun_id.add φ.contDiff_shift

/-- Differentiability of `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.differentiable (φ : ShiftedDiffeomorphR) : Differentiable ℝ φ :=
  (contDiff_infty_iff_deriv.mp φ.contDiff).1

/-- Derivative formula `φ'(x) = 1 + (φ.shift)'(x)` for `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.deriv_apply (φ : ShiftedDiffeomorphR) (x : ℝ) :
    deriv φ x = 1 + deriv φ.shift x :=
  ((hasDerivAt_id x).add (φ.shiftLie.differentiable x).hasDerivAt).deriv

/-- Strict positivity `φ'(x) > 0` for every `φ ∈ Diff̃(ℝ)` and `x ∈ ℝ`. -/
theorem ShiftedDiffeomorphR.deriv_pos (φ : ShiftedDiffeomorphR) (x : ℝ) : 0 < deriv φ x := by
  rw [φ.deriv_apply x]; linarith [φ.deriv_gt_neg_one x]

/-- Membership `(φ' - 1) ∈ W^{∞,1}(ℝ)` for `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.memSobolevInftyOne_deriv_sub_one (φ : ShiftedDiffeomorphR) :
    MemSobolevInftyOne (fun x ↦ deriv φ x - 1) := by
  rw [show (fun x ↦ deriv φ x - 1) = deriv φ.shift from funext fun x ↦ by
    rw [φ.deriv_apply x]; ring]
  exact φ.memSobolevInftyOne_deriv

/-- Strict monotonicity of `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.strictMono (φ : ShiftedDiffeomorphR) : StrictMono φ :=
  strictMono_of_deriv_pos φ.deriv_pos

/-- Divergence `φ(x) → -∞` as `x → -∞`. -/
theorem ShiftedDiffeomorphR.tendsto_atBot_coe (φ : ShiftedDiffeomorphR) :
    Tendsto φ atBot atBot := by
  refine tendsto_atBot_mono (fun x ↦ ?_)
    (tendsto_atBot_add_const_right atBot (∫ y, |deriv φ.shift y|) tendsto_id)
  have hb : |φ.shift x| ≤ ∫ y, |deriv φ.shift y| := φ.shiftLie.abs_le_integral_abs_deriv x
  change x + φ.shift x ≤ x + ∫ y, |deriv φ.shift y|; linarith [le_abs_self (φ.shift x)]

/-- Divergence `φ(x) → +∞` as `x → +∞`. -/
theorem ShiftedDiffeomorphR.tendsto_atTop_coe (φ : ShiftedDiffeomorphR) :
    Tendsto φ atTop atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-(∫ y, |deriv φ.shift y|)) tendsto_id)
  have hb : |φ.shift x| ≤ ∫ y, |deriv φ.shift y| := φ.shiftLie.abs_le_integral_abs_deriv x
  change x + -(∫ y, |deriv φ.shift y|) ≤ x + φ.shift x; linarith [neg_le_abs (φ.shift x)]

/-- Change-of-variables formula on `ℝ` for `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.integrable_and_integral_comp_mul_deriv (φ : ShiftedDiffeomorphR)
    {g : ℝ → ℝ} (hgc : Continuous g) (hgi : Integrable g volume) :
    Integrable (fun x ↦ g (φ x) * deriv φ x) volume ∧
      (∫ x, g (φ x) * deriv φ x) = ∫ y, g y :=
  integrable_and_integral_comp_mul_deriv_aux φ.contDiff φ.deriv_pos
    φ.tendsto_atBot_coe φ.tendsto_atTop_coe hgc hgi

/-- Surjectivity of `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.surjective (φ : ShiftedDiffeomorphR) :
    Function.Surjective φ := fun y ↦
  let ⟨a, ha⟩ := (φ.tendsto_atBot_coe.eventually (Iic_mem_atBot y)).exists
  let ⟨b, hb⟩ := (φ.tendsto_atTop_coe.eventually (Ici_mem_atTop y)).exists
  let ⟨x, _, hx⟩ := intermediate_value_Icc ((min_le_left a b).trans (le_max_left a b))
    φ.contDiff.continuous.continuousOn
    ⟨(φ.strictMono.monotone (min_le_left a b)).trans ha,
      hb.trans (φ.strictMono.monotone (le_max_right a b))⟩
  ⟨x, hx⟩

/-- Bijectivity of `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.bijective (φ : ShiftedDiffeomorphR) : Function.Bijective φ :=
  ⟨φ.strictMono.injective, φ.surjective⟩

/-- Topological homeomorphism `ℝ ≃ₜ ℝ` induced by `φ ∈ Diff̃(ℝ)`. -/
def ShiftedDiffeomorphR.homeomorph (φ : ShiftedDiffeomorphR) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective φ φ.strictMono φ.surjective).toHomeomorph

@[simp] theorem ShiftedDiffeomorphR.homeomorph_apply (φ : ShiftedDiffeomorphR) (x : ℝ) :
    φ.homeomorph x = φ x := by rw [homeomorph]; rfl

/-- Smoothness of the inverse homeomorphism of `φ ∈ Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.contDiff_symm (φ : ShiftedDiffeomorphR) :
    ContDiff ℝ ∞ φ.homeomorph.symm := by
  have hcoe : (φ.homeomorph : ℝ → ℝ) = φ := funext φ.homeomorph_apply
  refine φ.homeomorph.contDiff_symm (f₀' := fun x ↦
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv φ x) (φ.deriv_pos x).ne'))
    (fun x ↦ ?_) (by rw [hcoe]; exact φ.contDiff)
  rw [hcoe]
  refine ((φ.differentiable x).hasDerivAt.hasFDerivAt).congr_fderiv ?_
  ext
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
    Units.val_mk0, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply, one_mul]

private lemma hasDerivAt_homeomorph_symm (φ : ShiftedDiffeomorphR) (y : ℝ) :
    HasDerivAt φ.homeomorph.symm (deriv φ (φ.homeomorph.symm y))⁻¹ y := by
  have hd_symm : DifferentiableAt ℝ φ.homeomorph.symm y :=
    (contDiff_infty_iff_deriv.mp φ.contDiff_symm).1 y
  have hcomp := (φ.differentiable (φ.homeomorph.symm y)).hasDerivAt.comp y hd_symm.hasDerivAt
  rw [show (φ ∘ φ.homeomorph.symm) = id from funext fun z ↦ by
    simpa [φ.homeomorph_apply] using φ.homeomorph.apply_symm_apply z] at hcomp
  exact eq_inv_of_mul_eq_one_right (hcomp.unique (hasDerivAt_id y)) ▸ hd_symm.hasDerivAt

private lemma tendsto_homeomorph_symm_atBot (φ : ShiftedDiffeomorphR) :
    Tendsto φ.homeomorph.symm atBot atBot := by
  refine tendsto_atBot_mono (fun y ↦ ?_)
    (tendsto_atBot_add_const_right atBot (∫ t, |deriv φ.shift t|) tendsto_id)
  have hy : φ (φ.homeomorph.symm y) = y := by
    simpa [φ.homeomorph_apply] using φ.homeomorph.apply_symm_apply y
  have hb : |φ.shift (φ.homeomorph.symm y)| ≤ ∫ t, |deriv φ.shift t| :=
    φ.shiftLie.abs_le_integral_abs_deriv (φ.homeomorph.symm y)
  rw [φ.coe_apply] at hy
  change φ.homeomorph.symm y ≤ y + ∫ t, |deriv φ.shift t|
  linarith [neg_le_abs (φ.shift (φ.homeomorph.symm y))]

private lemma tendsto_homeomorph_symm_atTop (φ : ShiftedDiffeomorphR) :
    Tendsto φ.homeomorph.symm atTop atTop := by
  refine tendsto_atTop_mono (fun y ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-(∫ t, |deriv φ.shift t|)) tendsto_id)
  have hy : φ (φ.homeomorph.symm y) = y := by
    simpa [φ.homeomorph_apply] using φ.homeomorph.apply_symm_apply y
  have hb : |φ.shift (φ.homeomorph.symm y)| ≤ ∫ t, |deriv φ.shift t| :=
    φ.shiftLie.abs_le_integral_abs_deriv (φ.homeomorph.symm y)
  rw [φ.coe_apply] at hy
  change y + -(∫ t, |deriv φ.shift t|) ≤ φ.homeomorph.symm y
  linarith [le_abs_self (φ.shift (φ.homeomorph.symm y))]

private lemma memSobolevInftyOne_comp_homeomorph_symm (φ : ShiftedDiffeomorphR)
    {g : ℝ → ℝ} (hg : MemSobolevInftyOne g) :
    MemSobolevInftyOne (fun y ↦ g (φ.homeomorph.symm y)) := by
  let ψ := φ.homeomorph.symm
  let h := deriv φ
  have hh_sub : MemSobolevInftyOne (fun x ↦ h x - 1) := φ.memSobolevInftyOne_deriv_sub_one
  have hh_pos : ∀ x, 0 < h x := φ.deriv_pos
  have hh_smooth : ContDiff ℝ ∞ h := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  have hhd : Differentiable ℝ h := (contDiff_infty_iff_deriv.mp hh_smooth).1
  obtain ⟨δ, hδ0, M, _, _, hδM⟩ := exists_pos_lower_upper_of_sub_one hh_sub hh_pos
  have hint0 : ∀ {r : ℝ → ℝ}, MemSobolevInftyOne r → Integrable (fun y ↦ r (ψ y)) volume := by
    intro r hr
    have hint_mul := (integrable_and_integral_comp_mul_deriv_aux φ.contDiff_symm
      (fun y ↦ by rw [(hasDerivAt_homeomorph_symm φ y).deriv]; exact inv_pos.mpr (φ.deriv_pos _))
      (tendsto_homeomorph_symm_atBot φ) (tendsto_homeomorph_symm_atTop φ)
      hr.contDiff.continuous.abs hr.integrable.abs).1
    refine (hint_mul.const_mul M).mono'
      (hr.contDiff.comp φ.contDiff_symm).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have hinv : 1 ≤ M * deriv ψ y := by
      rw [(hasDerivAt_homeomorph_symm φ y).deriv]
      exact (le_mul_inv_iff₀ (hh_pos (ψ y))).mpr (by linarith [(hδM (ψ y)).2])
    nlinarith [abs_nonneg (r (ψ y))]
  have hpow : ∀ k : ℕ, ∀ (p : ℝ) {r : ℝ → ℝ}, MemSobolevInftyOne r →
      Integrable (iteratedDeriv k (fun y ↦ (h (ψ y)) ^ p * r (ψ y))) volume := fun k ↦ by
    induction k with
    | zero =>
      intro p r hr
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hδ0.trans_le ht.1).ne')
      simpa using (hint0 hr).bdd_mul
        ((hh_smooth.comp φ.contDiff_symm).rpow_const_of_ne
          fun y ↦ (hh_pos (ψ y)).ne').continuous.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ hK (h (ψ y)) (hδM (ψ y)))
    | succ k ih =>
      intro p r hr; rw [iteratedDeriv_succ']
      have hrd : Differentiable ℝ r := (contDiff_infty_iff_deriv.mp hr.contDiff).1
      let r' : ℝ → ℝ := fun x ↦
        p * deriv (fun z ↦ h z - 1) x * r x + (deriv r x + (h x - 1) * deriv r x)
      rw [show deriv (fun y ↦ (h (ψ y)) ^ p * r (ψ y)) =
          fun y ↦ (h (ψ y)) ^ (p - 2) * r' (ψ y) from funext fun y ↦ by
        have hd_pow : HasDerivAt (fun z ↦ (h (ψ z)) ^ p)
            ((deriv h (ψ y) * (h (ψ y))⁻¹) * p * (h (ψ y)) ^ (p - 1)) y :=
          ((hhd (ψ y)).hasDerivAt.comp y (hasDerivAt_homeomorph_symm φ y)).rpow_const
            (Or.inl (hh_pos (ψ y)).ne')
        have hd_rpsi : HasDerivAt (fun z ↦ r (ψ z)) (deriv r (ψ y) * (h (ψ y))⁻¹) y :=
          (hrd (ψ y)).hasDerivAt.comp y (hasDerivAt_homeomorph_symm φ y)
        rw [(hd_pow.fun_mul hd_rpsi).deriv, show deriv h (ψ y) = deriv (fun z ↦ h z - 1) (ψ y) by
          simp]
        have hp1 : (h (ψ y)) ^ (p - 1) * (h (ψ y))⁻¹ = (h (ψ y)) ^ (p - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (hh_pos (ψ y))]; congr 1; ring
        have hp2 : (h (ψ y)) ^ p * (h (ψ y))⁻¹ = (h (ψ y)) ^ (p - 2) * h (ψ y) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (hh_pos (ψ y)),
            ← Real.rpow_add_one (hh_pos (ψ y)).ne' (p - 2)]; congr 1; ring
        calc deriv (fun z ↦ h z - 1) (ψ y) * (h (ψ y))⁻¹ * p * (h (ψ y)) ^ (p - 1) * r (ψ y) +
              (h (ψ y)) ^ p * (deriv r (ψ y) * (h (ψ y))⁻¹)
            = ((h (ψ y)) ^ (p - 1) * (h (ψ y))⁻¹) *
                (p * deriv (fun z ↦ h z - 1) (ψ y) * r (ψ y)) +
                ((h (ψ y)) ^ p * (h (ψ y))⁻¹) * deriv r (ψ y) := by ring
          _ = (h (ψ y)) ^ (p - 2) * r' (ψ y) := by rw [hp1, hp2]; dsimp [r']; ring]
      exact ih (p - 2)
        (((hh_sub.deriv_mem.const_smul p).mul hr).add
          (hr.deriv_mem.add (hh_sub.mul hr.deriv_mem)))
  exact ⟨hg.contDiff.comp φ.contDiff_symm, fun k ↦ by simpa using hpow k 0 hg⟩

instance : One ShiftedDiffeomorphR :=
  ⟨{ shift := 0, contDiff_shift := contDiff_const,
     memSobolevInftyOne_deriv := by simpa using MemSobolevInftyOne.zero,
     deriv_gt_neg_one := fun _ ↦ by simp, tendsto_atBot := tendsto_const_nhds }⟩

@[simp] theorem ShiftedDiffeomorphR.one_apply (x : ℝ) : (1 : ShiftedDiffeomorphR) x = x :=
  add_zero x
@[simp] theorem ShiftedDiffeomorphR.one_shift : (1 : ShiftedDiffeomorphR).shift = 0 := rfl
@[simp] theorem ShiftedDiffeomorphR.deriv_one_apply (x : ℝ) :
    deriv (1 : ShiftedDiffeomorphR) x = 1 := by
  rw [ShiftedDiffeomorphR.deriv_apply, ShiftedDiffeomorphR.one_shift]; simp

instance : Inv ShiftedDiffeomorphR where
  inv φ :=
    { shift := fun y ↦ φ.homeomorph.symm y - y
      contDiff_shift := φ.contDiff_symm.sub contDiff_fun_id
      memSobolevInftyOne_deriv := by
        rw [show deriv (fun y ↦ φ.homeomorph.symm y - y) =
          fun y ↦ (deriv φ (φ.homeomorph.symm y)) ^ (-1 : ℝ) - 1 from funext fun y ↦ by
            rw [((hasDerivAt_homeomorph_symm φ y).fun_sub (hasDerivAt_id' y)).deriv,
              Real.rpow_neg_one]]
        exact memSobolevInftyOne_comp_homeomorph_symm φ
          (memSobolevInftyOne_rpow_sub_one φ.memSobolevInftyOne_deriv_sub_one φ.deriv_pos (-1))
      deriv_gt_neg_one := fun y ↦ by
        rw [((hasDerivAt_homeomorph_symm φ y).fun_sub (hasDerivAt_id' y)).deriv]
        linarith [inv_pos.mpr (φ.deriv_pos (φ.homeomorph.symm y))]
      tendsto_atBot := by
        rw [show (fun y ↦ φ.homeomorph.symm y - y) =
            fun y ↦ -φ.shift (φ.homeomorph.symm y) from funext fun y ↦ by
          have hy : φ (φ.homeomorph.symm y) = y := by
            simpa [φ.homeomorph_apply] using φ.homeomorph.apply_symm_apply y
          rw [φ.coe_apply] at hy; linarith]
        simpa using (φ.tendsto_atBot.comp (tendsto_homeomorph_symm_atBot φ)).neg }

/-- Evaluation `(φ⁻¹)(y) = φ.homeomorph.symm y` of the group inverse in `Diff̃(ℝ)`. -/
theorem ShiftedDiffeomorphR.inv_apply (φ : ShiftedDiffeomorphR) (y : ℝ) :
    (φ⁻¹ : ShiftedDiffeomorphR) y = φ.homeomorph.symm y := by
  change y + (φ.homeomorph.symm y - y) = φ.homeomorph.symm y; ring

@[simp] theorem ShiftedDiffeomorphR.apply_inv_apply (φ : ShiftedDiffeomorphR) (y : ℝ) :
    φ (φ⁻¹ y) = y := by rw [inv_apply, ← homeomorph_apply]; exact φ.homeomorph.apply_symm_apply y

@[simp] theorem ShiftedDiffeomorphR.inv_apply_apply (φ : ShiftedDiffeomorphR) (x : ℝ) :
    φ⁻¹ (φ x) = x := by rw [inv_apply, ← homeomorph_apply]; exact φ.homeomorph.symm_apply_apply x

@[simp] theorem ShiftedDiffeomorphR.deriv_inv_apply (φ : ShiftedDiffeomorphR) (y : ℝ) :
    deriv (φ⁻¹ : ShiftedDiffeomorphR) y = (deriv φ (φ⁻¹ y))⁻¹ := by
  rw [show ((φ⁻¹ : ShiftedDiffeomorphR) : ℝ → ℝ) = φ.homeomorph.symm from funext φ.inv_apply,
    (hasDerivAt_homeomorph_symm φ y).deriv, ← φ.inv_apply]

/-- Precomposition by `φ ∈ Diff̃(ℝ)` preserves `W^{∞,1}(ℝ)`. -/
theorem MemSobolevInftyOne.comp_shiftedDiffeomorphR {g : ℝ → ℝ} (hg : MemSobolevInftyOne g)
    (φ : ShiftedDiffeomorphR) : MemSobolevInftyOne (fun x ↦ g (φ x)) := by
  rw [show (fun x ↦ g (φ x)) = fun x ↦ g ((φ⁻¹).homeomorph.symm x) from funext fun x ↦
    congrArg g ((φ⁻¹).homeomorph.injective
      (by rw [(φ⁻¹).homeomorph_apply, φ.inv_apply_apply, (φ⁻¹).homeomorph.apply_symm_apply]))]
  exact memSobolevInftyOne_comp_homeomorph_symm φ⁻¹ hg

instance : Mul ShiftedDiffeomorphR where
  mul φ ψ :=
    have hd : ∀ x, deriv (fun y ↦ ψ.shift y + φ.shift (ψ y)) x =
        deriv ψ.shift x + deriv φ.shift (ψ x) * deriv ψ x := fun x ↦
      (((ψ.shiftLie.differentiable x).hasDerivAt).fun_add
        ((φ.shiftLie.differentiable (ψ x)).hasDerivAt.comp x
          (ψ.differentiable x).hasDerivAt)).deriv
    { shift := fun x ↦ ψ.shift x + φ.shift (ψ x)
      contDiff_shift := ψ.contDiff_shift.add (φ.contDiff_shift.comp ψ.contDiff)
      memSobolevInftyOne_deriv := by
        rw [show deriv (fun x ↦ ψ.shift x + φ.shift (ψ x)) =
            fun x ↦ deriv ψ.shift x + deriv φ.shift (ψ x) +
              deriv φ.shift (ψ x) * deriv ψ.shift x from funext fun x ↦ by
          rw [hd x, ψ.deriv_apply]; ring]
        exact (ψ.memSobolevInftyOne_deriv.add
          (φ.memSobolevInftyOne_deriv.comp_shiftedDiffeomorphR ψ)).add
          ((φ.memSobolevInftyOne_deriv.comp_shiftedDiffeomorphR ψ).mul ψ.memSobolevInftyOne_deriv)
      deriv_gt_neg_one := fun x ↦ by
        have hpos := mul_pos (φ.deriv_pos (ψ x)) (ψ.deriv_pos x)
        rw [φ.deriv_apply, ψ.deriv_apply] at hpos; rw [hd x, ψ.deriv_apply]; linarith
      tendsto_atBot := by
        simpa using ψ.tendsto_atBot.add (φ.tendsto_atBot.comp ψ.tendsto_atBot_coe) }

@[simp] theorem ShiftedDiffeomorphR.mul_apply (φ ψ : ShiftedDiffeomorphR) (x : ℝ) :
    (φ * ψ) x = φ (ψ x) := by
  change x + (ψ.shift x + φ.shift (ψ x)) = (x + ψ.shift x) + φ.shift (x + ψ.shift x)
  rw [ψ.coe_apply]; ring

instance : Group ShiftedDiffeomorphR where
  mul_assoc _ _ _ := ShiftedDiffeomorphR.ext_apply fun _ ↦ by
    simp only [ShiftedDiffeomorphR.mul_apply]
  one_mul _ := ShiftedDiffeomorphR.ext_apply fun _ ↦ by
    rw [ShiftedDiffeomorphR.mul_apply, ShiftedDiffeomorphR.one_apply]
  mul_one _ := ShiftedDiffeomorphR.ext_apply fun _ ↦ by
    rw [ShiftedDiffeomorphR.mul_apply, ShiftedDiffeomorphR.one_apply]
  inv_mul_cancel _ := ShiftedDiffeomorphR.ext_apply fun _ ↦ by
    rw [ShiftedDiffeomorphR.mul_apply, ShiftedDiffeomorphR.inv_apply_apply,
      ShiftedDiffeomorphR.one_apply]

/-! ### Shifted Densities $\widetilde{\mathrm{Dens}}_+(\mathbb{R})$ -/

/-- The space `Dens̃_+(ℝ) = {h λ : (h - 1) ∈ W^{∞,1}(ℝ) ∧ h > 0}` of positive smooth densities on
`ℝ` asymptotic to Lebesgue measure `λ`. -/
@[ext]
structure ShiftedDensityR where
  /-- Radon–Nikodym density profile `h` with respect to Lebesgue measure. -/
  profile : ℝ → ℝ
  /-- Decay and smoothness `(h - 1) ∈ W^{∞,1}(ℝ)`. -/
  memSobolevInftyOne_sub_one : MemSobolevInftyOne (fun x ↦ profile x - 1)
  /-- Pointwise positivity `h(x) > 0` for all `x ∈ ℝ`. -/
  pos : ∀ x : ℝ, 0 < profile x

instance : CoeFun ShiftedDensityR (fun _ ↦ ℝ → ℝ) := ⟨ShiftedDensityR.profile⟩

@[simp] theorem ShiftedDensityR.coe_mk (h : ℝ → ℝ) (hm hp) :
    ((⟨h, hm, hp⟩ : ShiftedDensityR) : ℝ → ℝ) = h := rfl

/-- Smoothness of any density profile in `Dens̃_+(ℝ)`. -/
theorem ShiftedDensityR.contDiff (h : ShiftedDensityR) : ContDiff ℝ ∞ h := by
  rw [show (h : ℝ → ℝ) = fun x ↦ (h x - 1) + 1 from funext fun x ↦ by ring]
  exact h.memSobolevInftyOne_sub_one.contDiff.add contDiff_const

/-- Multiplying `(h x) ^ p` (`h ∈ Dens̃_+(ℝ)`) by `r ∈ W^{∞,1}(ℝ)` stays in `W^{∞,1}(ℝ)`. -/
theorem ShiftedDensityR.rpow_mul_memSobolevInftyOne (h : ShiftedDensityR) (p : ℝ)
    {r : ℝ → ℝ} (hr : MemSobolevInftyOne r) : MemSobolevInftyOne (fun x ↦ (h x) ^ p * r x) :=
  memSobolevInftyOne_rpow_mul h.memSobolevInftyOne_sub_one h.pos p hr

/-- Global positive lower and upper bounds for any `h ∈ Dens̃_+(ℝ)`. -/
theorem ShiftedDensityR.exists_pos_lower_upper (h : ShiftedDensityR) :
    ∃ δ > 0, ∃ M ≥ 1, ∀ x : ℝ, δ ≤ h x ∧ h x ≤ M :=
  let ⟨δ, hδ0, M, hM1, _, hb⟩ :=
    exists_pos_lower_upper_of_sub_one h.memSobolevInftyOne_sub_one h.pos
  ⟨δ, hδ0, M, hM1, hb⟩

/-- Tangent space `{r λ : r ∈ W^{∞,1}(ℝ)}` to `Dens̃_+(ℝ)`. -/
@[ext]
structure ShiftedDensityTangentR where
  /-- Underlying tangent density profile `r : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Membership `r ∈ W^{∞,1}(ℝ)`. -/
  memSobolevInftyOne : MemSobolevInftyOne toFun

instance : CoeFun ShiftedDensityTangentR (fun _ ↦ ℝ → ℝ) := ⟨ShiftedDensityTangentR.toFun⟩
@[simp] theorem ShiftedDensityTangentR.coe_mk (r : ℝ → ℝ) (hr) :
    ((⟨r, hr⟩ : ShiftedDensityTangentR) : ℝ → ℝ) = r := rfl
instance : Zero ShiftedDensityTangentR := ⟨⟨0, MemSobolevInftyOne.zero⟩⟩
instance : Add ShiftedDensityTangentR :=
  ⟨fun r₁ r₂ ↦ ⟨fun x ↦ r₁ x + r₂ x, r₁.memSobolevInftyOne.add r₂.memSobolevInftyOne⟩⟩
instance : Neg ShiftedDensityTangentR := ⟨fun r ↦ ⟨fun x ↦ -r x, r.memSobolevInftyOne.neg⟩⟩
instance : Sub ShiftedDensityTangentR := ⟨fun r₁ r₂ ↦ r₁ + -r₂⟩
instance : SMul ℝ ShiftedDensityTangentR :=
  ⟨fun c r ↦ ⟨fun x ↦ c * r x, r.memSobolevInftyOne.const_smul c⟩⟩
@[simp] theorem ShiftedDensityTangentR.zero_apply (x : ℝ) : (0 : ShiftedDensityTangentR) x = 0 :=
  rfl
@[simp] theorem ShiftedDensityTangentR.add_apply (r₁ r₂ : ShiftedDensityTangentR) (x : ℝ) :
    (r₁ + r₂) x = r₁ x + r₂ x := rfl
@[simp] theorem ShiftedDensityTangentR.neg_apply (r : ShiftedDensityTangentR) (x : ℝ) :
    (-r) x = -r x := rfl
@[simp] theorem ShiftedDensityTangentR.sub_apply (r₁ r₂ : ShiftedDensityTangentR) (x : ℝ) :
    (r₁ - r₂) x = r₁ x - r₂ x := rfl
@[simp] theorem ShiftedDensityTangentR.smul_apply (c : ℝ) (r : ShiftedDensityTangentR) (x : ℝ) :
    (c • r) x = c * r x := rfl

instance : AddCommGroup ShiftedDensityTangentR where
  add_assoc _ _ _ := by ext x; exact add_assoc _ _ _
  zero_add _ := by ext x; exact zero_add _
  add_zero _ := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext x; exact neg_add_cancel _
  add_comm _ _ := by ext x; exact add_comm _ _

instance : Module ℝ ShiftedDensityTangentR where
  one_smul _ := by ext x; exact one_mul _
  mul_smul _ _ _ := by ext x; exact mul_assoc _ _ _
  smul_zero _ := by ext x; exact mul_zero _
  smul_add _ _ _ := by ext x; exact mul_add _ _ _
  add_smul _ _ _ := by ext x; exact add_mul _ _ _
  zero_smul _ := by ext x; exact zero_mul _

/-! ### Extended $\alpha$-Fisher–Rao Metric and Density Pullback -/

/-- The extended `α`-Fisher–Rao metric `G^α_h(r₁, r₂) = ∫ h(x)^{-α - 1} r₁(x) r₂(x) dx` on
`Dens̃_+(ℝ)`. -/
def shiftedAlphaFisherRao (α : ℝ) (h : ShiftedDensityR) (r₁ r₂ : ShiftedDensityTangentR) : ℝ :=
  ∫ x, (h x) ^ (-α - 1) * r₁ x * r₂ x

theorem shiftedAlphaFisherRao_def (α : ℝ) (h : ShiftedDensityR)
    (r₁ r₂ : ShiftedDensityTangentR) :
    shiftedAlphaFisherRao α h r₁ r₂ = ∫ x, (h x) ^ (-α - 1) * r₁ x * r₂ x := by
  rw [shiftedAlphaFisherRao]

@[simp, grind =] theorem shiftedAlphaFisherRao_apply (α : ℝ) (h : ShiftedDensityR)
    (r₁ r₂ : ShiftedDensityTangentR) :
    shiftedAlphaFisherRao α h r₁ r₂ = ∫ x, (h x) ^ (-α - 1) * r₁ x * r₂ x := by
  rw [shiftedAlphaFisherRao]

/-- Integrability of the `α`-Fisher–Rao integrand on `Dens̃_+(ℝ)`. -/
theorem integrable_shiftedAlphaFisherRao (α : ℝ) (h : ShiftedDensityR)
    (r₁ r₂ : ShiftedDensityTangentR) :
    Integrable (fun x ↦ (h x) ^ (-α - 1) * r₁ x * r₂ x) volume := by
  simpa [mul_assoc] using
    (h.rpow_mul_memSobolevInftyOne (-α - 1)
      (r₁.memSobolevInftyOne.mul r₂.memSobolevInftyOne)).integrable

/-- Symmetry of the `α`-Fisher–Rao metric on `Dens̃_+(ℝ)`. -/
theorem shiftedAlphaFisherRao_comm (α : ℝ) (h : ShiftedDensityR)
    (r₁ r₂ : ShiftedDensityTangentR) :
    shiftedAlphaFisherRao α h r₁ r₂ = shiftedAlphaFisherRao α h r₂ r₁ := by
  simp only [shiftedAlphaFisherRao_apply]; congr 1; ext x; ring

/-- Left additivity of the `α`-Fisher–Rao metric on `Dens̃_+(ℝ)`. -/
theorem shiftedAlphaFisherRao_add_left (α : ℝ) (h : ShiftedDensityR)
    (r₁ r₂ r₃ : ShiftedDensityTangentR) :
    shiftedAlphaFisherRao α h (r₁ + r₂) r₃ =
      shiftedAlphaFisherRao α h r₁ r₃ + shiftedAlphaFisherRao α h r₂ r₃ := by
  simp only [shiftedAlphaFisherRao_apply, ShiftedDensityTangentR.add_apply]
  rw [show (fun x ↦ (h x) ^ (-α - 1) * (r₁ x + r₂ x) * r₃ x) =
    fun x ↦ ((h x) ^ (-α - 1) * r₁ x * r₃ x) + ((h x) ^ (-α - 1) * r₂ x * r₃ x) from
      funext fun x ↦ by ring]
  exact integral_add (integrable_shiftedAlphaFisherRao α h r₁ r₃)
    (integrable_shiftedAlphaFisherRao α h r₂ r₃)

/-- Left scalar linearity of the `α`-Fisher–Rao metric on `Dens̃_+(ℝ)`. -/
theorem shiftedAlphaFisherRao_smul_left (α c : ℝ) (h : ShiftedDensityR)
    (r₁ r₂ : ShiftedDensityTangentR) :
    shiftedAlphaFisherRao α h (c • r₁) r₂ = c * shiftedAlphaFisherRao α h r₁ r₂ := by
  simp only [shiftedAlphaFisherRao_apply, ShiftedDensityTangentR.smul_apply]
  rw [show (fun x ↦ (h x) ^ (-α - 1) * (c * r₁ x) * r₂ x) =
    fun x ↦ c * ((h x) ^ (-α - 1) * r₁ x * r₂ x) from funext fun x ↦ by ring, integral_const_mul]

/-- Nonnegativity of `G^α_h(r, r)` on `Dens̃_+(ℝ)`. -/
theorem shiftedAlphaFisherRao_self_nonneg (α : ℝ) (h : ShiftedDensityR)
    (r : ShiftedDensityTangentR) : 0 ≤ shiftedAlphaFisherRao α h r r := by
  rw [shiftedAlphaFisherRao_apply]
  exact integral_nonneg fun x ↦ by
    rw [mul_assoc]
    exact mul_nonneg (Real.rpow_pos_of_pos (h.pos x) (-α - 1)).le (mul_self_nonneg (r x))

/-- Positive definiteness of `G^α` on `Dens̃_+(ℝ)`: `G^α_h(r, r) = 0 ↔ r = 0`. -/
theorem shiftedAlphaFisherRao_self_eq_zero_iff (α : ℝ) (h : ShiftedDensityR)
    (r : ShiftedDensityTangentR) : shiftedAlphaFisherRao α h r r = 0 ↔ r = 0 := by
  constructor
  · intro h0; rw [shiftedAlphaFisherRao_apply] at h0
    have hfun_eq : (fun x ↦ (h x) ^ (-α - 1) * r x * r x) = 0 :=
      Continuous.ae_eq_iff_eq volume
        (((h.contDiff.rpow_const_of_ne fun x ↦ (h.pos x).ne').continuous.mul
          r.memSobolevInftyOne.contDiff.continuous).mul r.memSobolevInftyOne.contDiff.continuous)
        continuous_const |>.mp
        ((integral_eq_zero_iff_of_nonneg (fun x ↦ by
          rw [mul_assoc]
          exact mul_nonneg (Real.rpow_pos_of_pos (h.pos x) (-α - 1)).le (mul_self_nonneg (r x)))
          (integrable_shiftedAlphaFisherRao α h r r)).mp h0)
    ext x
    have hx : (h x) ^ (-α - 1) * r x * r x = 0 := congrFun hfun_eq x
    rw [mul_assoc] at hx; rw [ShiftedDensityTangentR.zero_apply]
    exact mul_self_eq_zero.mp
      ((mul_eq_zero.mp hx).resolve_left (Real.rpow_pos_of_pos (h.pos x) (-α - 1)).ne')
  · rintro rfl; simp [shiftedAlphaFisherRao_apply]

/-- Pullback bijection `Θ(φ) = φ^* λ = φ_x λ` from `Diff̃(ℝ)` onto `Dens̃_+(ℝ)`. -/
def thetaPullback : ShiftedDiffeomorphR ≃ ShiftedDensityR where
  toFun φ := ⟨deriv φ, φ.memSobolevInftyOne_deriv_sub_one, φ.deriv_pos⟩
  invFun h :=
    have hd : ∀ x, HasDerivAt (fun z ↦ ∫ y in Iic z, (h y - 1)) (h x - 1) x :=
      hasDerivAt_setIntegral_Iic h.memSobolevInftyOne_sub_one.contDiff.continuous
        h.memSobolevInftyOne_sub_one.integrable
    { shift := fun x ↦ ∫ y in Iic x, (h y - 1)
      contDiff_shift := contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, by
        rw [show deriv (fun x ↦ ∫ y in Iic x, (h y - 1)) = fun x ↦ h x - 1 from
          funext fun x ↦ (hd x).deriv]; exact h.memSobolevInftyOne_sub_one.contDiff⟩
      memSobolevInftyOne_deriv := by
        rw [show deriv (fun x ↦ ∫ y in Iic x, (h y - 1)) = fun x ↦ h x - 1 from
          funext fun x ↦ (hd x).deriv]; exact h.memSobolevInftyOne_sub_one
      deriv_gt_neg_one := fun x ↦ by rw [(hd x).deriv]; linarith [h.pos x]
      tendsto_atBot := tendsto_setIntegral_Iic_atBot h.memSobolevInftyOne_sub_one.integrable }
  left_inv φ := by
    ext x; change (∫ y in Iic x, (deriv φ y - 1)) = φ.shift x
    rw [show (fun y ↦ deriv φ y - 1) = deriv φ.shift from funext fun y ↦ by
      rw [φ.deriv_apply y]; ring]
    exact (φ.shiftLie.eq_integral_Iic_deriv x).symm
  right_inv h := by
    ext x; change deriv (fun z ↦ z + ∫ y in Iic z, (h y - 1)) x = h x
    rw [((hasDerivAt_id' x).fun_add (hasDerivAt_setIntegral_Iic
      h.memSobolevInftyOne_sub_one.contDiff.continuous
      h.memSobolevInftyOne_sub_one.integrable x)).deriv]; ring

@[simp] theorem thetaPullback_apply (φ : ShiftedDiffeomorphR) (x : ℝ) :
    thetaPullback φ x = deriv φ x := by rw [thetaPullback]; rfl

@[simp] theorem thetaPullback_symm_shift (h : ShiftedDensityR) (x : ℝ) :
    (thetaPullback.symm h).shift x = ∫ y in Iic x, (h y - 1) := by rw [thetaPullback]; rfl

/-- Differential `T_φ Θ (u ∘ φ) = (u ∘ φ)_x` of `thetaPullback` along right-translated tangent
vectors. -/
def dThetaPullback (φ : ShiftedDiffeomorphR) (u : ShiftedDiffLieAlgebra) :
    ShiftedDensityTangentR where
  toFun := deriv (u ∘ φ)
  memSobolevInftyOne := by
    rw [show deriv (u ∘ φ) = fun x ↦ deriv u (φ x) + deriv φ.shift x * deriv u (φ x) from
      funext fun x ↦ by
        rw [((u.differentiable (φ x)).hasDerivAt.comp x (φ.differentiable x).hasDerivAt).deriv,
          φ.deriv_apply]; ring]
    exact (u.memSobolevInftyOne_deriv.comp_shiftedDiffeomorphR φ).add
      (φ.memSobolevInftyOne_deriv.mul (u.memSobolevInftyOne_deriv.comp_shiftedDiffeomorphR φ))

@[simp] theorem dThetaPullback_apply (φ : ShiftedDiffeomorphR) (u : ShiftedDiffLieAlgebra)
    (x : ℝ) : dThetaPullback φ u x = deriv (u ∘ φ) x := by rw [dThetaPullback]

/-- The measure-pushforward density map `Θ_push(φ) = φ_* λ = ((φ_x ∘ φ⁻¹)⁻¹) λ` on `Diff̃(ℝ)`. -/
def thetaPushforward (φ : ShiftedDiffeomorphR) : ShiftedDensityR := thetaPullback φ⁻¹

theorem thetaPushforward_def (φ : ShiftedDiffeomorphR) : thetaPushforward φ = thetaPullback φ⁻¹ :=
  by rw [thetaPushforward]

@[simp] theorem thetaPushforward_apply (φ : ShiftedDiffeomorphR) (y : ℝ) :
    thetaPushforward φ y = (deriv φ (φ⁻¹ y))⁻¹ := by
  rw [thetaPushforward, thetaPullback_apply, ShiftedDiffeomorphR.deriv_inv_apply]

/-- Change-of-variables characterization confirming `thetaPushforward φ` is the Radon–Nikodym
density of the pushforward measure `φ_* λ`: `∫ f(y) (Θ_push φ)(y) dy = ∫ f(φ(x)) dx`. -/
theorem integral_mul_thetaPushforward (φ : ShiftedDiffeomorphR) {f : ℝ → ℝ}
    (hfc : Continuous f) (hfi : Integrable (fun x ↦ f (φ x)) volume) :
    (∫ y, f y * thetaPushforward φ y) = ∫ x, f (φ x) := by
  rw [show (fun y ↦ f y * thetaPushforward φ y) =
      fun y ↦ f (φ (φ⁻¹ y)) * deriv (φ⁻¹ : ShiftedDiffeomorphR) y from funext fun y ↦ by
    rw [φ.apply_inv_apply, thetaPushforward_apply, φ.deriv_inv_apply]]
  exact ((φ⁻¹).integrable_and_integral_comp_mul_deriv (hfc.comp φ.contDiff.continuous) hfi).2

/-- Directional derivative `T_φ Θ_push (u ∘ φ) = -(u · Θ_push(φ))_y` of `thetaPushforward` along a
right-translated tangent vector `u ∘ φ`. -/
def dThetaPushforward (φ : ShiftedDiffeomorphR) (u : ShiftedDiffLieAlgebra) :
    ShiftedDensityTangentR where
  toFun := fun y ↦ -deriv (fun z ↦ u z * thetaPushforward φ z) y
  memSobolevInftyOne := by
    have hm : MemSobolevInftyOne (fun z ↦ deriv (fun w ↦ u w * thetaPushforward φ w) z) := by
      rw [show (fun z ↦ deriv (fun w ↦ u w * thetaPushforward φ w) z) =
          (deriv u + fun z ↦ deriv u z * (thetaPushforward φ z - 1)) +
            fun z ↦ u z * deriv (fun w ↦ thetaPushforward φ w - 1) z from funext fun z ↦ by
        have hhd := (contDiff_infty_iff_deriv.mp (thetaPushforward φ).contDiff).1 z
        simp only [Pi.add_apply]
        rw [((u.differentiable z).hasDerivAt.fun_mul hhd.hasDerivAt).deriv,
          ← (hhd.hasDerivAt.sub_const 1).deriv]; ring]
      exact (u.memSobolevInftyOne_deriv.add
        (u.memSobolevInftyOne_deriv.mul (thetaPushforward φ).memSobolevInftyOne_sub_one)).add
        (u.mul_memSobolevInftyOne (thetaPushforward φ).memSobolevInftyOne_sub_one.deriv_mem)
    exact hm.neg

@[simp] theorem dThetaPushforward_apply (φ : ShiftedDiffeomorphR) (u : ShiftedDiffLieAlgebra)
    (y : ℝ) : dThetaPushforward φ u y = -deriv (fun z ↦ u z * thetaPushforward φ z) y := by
  rw [dThetaPushforward]

/-- The Christoffel bilinear form `Γ^α_h(a, b)(x) = -((1 + α) / 2) a(x) b(x) / h(x)` of the
Levi-Civita connection of `shiftedAlphaFisherRao α` on `Dens̃_+(ℝ)`. -/
def shiftedDensityAlphaChristoffel (α : ℝ) (h : ShiftedDensityR)
    (a b : ShiftedDensityTangentR) : ShiftedDensityTangentR where
  toFun x := -((1 + α) / 2) * a x * b x / h x
  memSobolevInftyOne := by
    rw [show (fun x ↦ -((1 + α) / 2) * a x * b x / h x) =
        (-((1 + α) / 2)) • fun x ↦ (h x) ^ (-1 : ℝ) * (a x * b x) from funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Real.rpow_neg_one]; ring]
    exact (h.rpow_mul_memSobolevInftyOne (-1 : ℝ)
      (a.memSobolevInftyOne.mul b.memSobolevInftyOne)).const_smul (-((1 + α) / 2))

@[simp] theorem shiftedDensityAlphaChristoffel_apply (α : ℝ) (h : ShiftedDensityR)
    (a b : ShiftedDensityTangentR) (x : ℝ) :
    shiftedDensityAlphaChristoffel α h a b x = -((1 + α) / 2) * a x * b x / h x := by
  rw [shiftedDensityAlphaChristoffel]

theorem shiftedDensityAlphaChristoffel_def (α : ℝ) (h : ShiftedDensityR)
    (a b : ShiftedDensityTangentR) :
    (shiftedDensityAlphaChristoffel α h a b : ℝ → ℝ) =
      fun x ↦ -((1 + α) / 2) * a x * b x / h x :=
  funext (shiftedDensityAlphaChristoffel_apply α h a b)

/-- Directional derivative `D G^α_h[a](b, c) = ∫ (-α - 1) h^{-α - 2} a b c dx` of the
`α`-Fisher–Rao metric tensor on `Dens̃_+(ℝ)` along a constant tangent field `a`. -/
def dShiftedAlphaFisherRao (α : ℝ) (h : ShiftedDensityR)
    (a b c : ShiftedDensityTangentR) : ℝ :=
  ∫ x, (-α - 1) * (h x) ^ (-α - 2) * a x * b x * c x

theorem dShiftedAlphaFisherRao_def (α : ℝ) (h : ShiftedDensityR)
    (a b c : ShiftedDensityTangentR) :
    dShiftedAlphaFisherRao α h a b c =
      ∫ x, (-α - 1) * (h x) ^ (-α - 2) * a x * b x * c x := by rw [dShiftedAlphaFisherRao]

@[simp, grind =] theorem dShiftedAlphaFisherRao_apply (α : ℝ) (h : ShiftedDensityR)
    (a b c : ShiftedDensityTangentR) :
    dShiftedAlphaFisherRao α h a b c =
      ∫ x, (-α - 1) * (h x) ^ (-α - 2) * a x * b x * c x := by rw [dShiftedAlphaFisherRao]

/-- Integrability of the metric directional-derivative integrand on `Dens̃_+(ℝ)`. -/
theorem integrable_dShiftedAlphaFisherRao (α : ℝ) (h : ShiftedDensityR)
    (a b c : ShiftedDensityTangentR) :
    Integrable (fun x ↦ (-α - 1) * (h x) ^ (-α - 2) * a x * b x * c x) volume :=
  (((h.rpow_mul_memSobolevInftyOne (-α - 2)
    ((a.memSobolevInftyOne.mul b.memSobolevInftyOne).mul c.memSobolevInftyOne)).const_smul
      (-α - 1)).integrable).congr
    (Eventually.of_forall fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Koszul Levi-Civita characterization: `shiftedDensityAlphaChristoffel α h` is symmetric and is
the unique tangent vector satisfying Koszul's identity for `shiftedAlphaFisherRao α`. -/
theorem koszul_shiftedDensityAlphaChristoffel (α : ℝ) (h : ShiftedDensityR)
    (a b : ShiftedDensityTangentR) :
    shiftedDensityAlphaChristoffel α h a b = shiftedDensityAlphaChristoffel α h b a ∧
    ∀ Γ : ShiftedDensityTangentR,
      (∀ c : ShiftedDensityTangentR,
        2 * shiftedAlphaFisherRao α h Γ c =
          dShiftedAlphaFisherRao α h a b c + dShiftedAlphaFisherRao α h b a c -
            dShiftedAlphaFisherRao α h c a b) ↔
        Γ = shiftedDensityAlphaChristoffel α h a b := by
  refine ⟨by ext x; simp only [shiftedDensityAlphaChristoffel_apply]; ring, fun Γ ↦ ?_⟩
  have hmain : ∀ c : ShiftedDensityTangentR,
      2 * shiftedAlphaFisherRao α h (shiftedDensityAlphaChristoffel α h a b) c =
        dShiftedAlphaFisherRao α h a b c + dShiftedAlphaFisherRao α h b a c -
          dShiftedAlphaFisherRao α h c a b := fun c ↦ by
    have hab := integrable_dShiftedAlphaFisherRao α h a b c
    have hba := integrable_dShiftedAlphaFisherRao α h b a c
    have hca := integrable_dShiftedAlphaFisherRao α h c a b
    have hab_add : Integrable (fun x ↦
        (-α - 1) * (h x) ^ (-α - 2) * a x * b x * c x +
          (-α - 1) * (h x) ^ (-α - 2) * b x * a x * c x) volume := hab.add hba
    rw [shiftedAlphaFisherRao_apply, dShiftedAlphaFisherRao_apply, dShiftedAlphaFisherRao_apply,
      dShiftedAlphaFisherRao_apply, ← integral_const_mul, ← integral_add hab hba,
      ← integral_sub hab_add hca]
    congr 1; ext x; simp only [shiftedDensityAlphaChristoffel_apply]
    have hp : (h x) ^ (-α - 1) / h x = (h x) ^ (-α - 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (h.pos x)]; congr 1; ring
    calc 2 * ((h x) ^ (-α - 1) * (-((1 + α) / 2) * a x * b x / h x) * c x)
        = (-α - 1) * ((h x) ^ (-α - 1) / h x) * a x * b x * c x := by ring
      _ = (-α - 1) * (h x) ^ (-α - 2) * a x * b x * c x := by rw [hp]
      _ = (-α - 1) * (h x) ^ (-α - 2) * a x * b x * c x +
            (-α - 1) * (h x) ^ (-α - 2) * b x * a x * c x -
            (-α - 1) * (h x) ^ (-α - 2) * c x * a x * b x := by ring
  constructor
  · intro hΓ
    let d := Γ - shiftedDensityAlphaChristoffel α h a b
    have hd0 : shiftedAlphaFisherRao α h d d = 0 := by
      have hlin : shiftedAlphaFisherRao α h d d =
          shiftedAlphaFisherRao α h Γ d -
            shiftedAlphaFisherRao α h (shiftedDensityAlphaChristoffel α h a b) d := by
        change shiftedAlphaFisherRao α h (Γ + -shiftedDensityAlphaChristoffel α h a b) d = _
        rw [shiftedAlphaFisherRao_add_left, show -shiftedDensityAlphaChristoffel α h a b =
          (-1 : ℝ) • shiftedDensityAlphaChristoffel α h a b from by ext x; simp,
          shiftedAlphaFisherRao_smul_left]; ring
      linarith [hΓ d, hmain d]
    exact sub_eq_zero.mp ((shiftedAlphaFisherRao_self_eq_zero_iff α h d).mp hd0)
  · rintro rfl; exact hmain

/-- Every right-translated tangent vector `u ∘ φ` at `φ ∈ Diff̃(ℝ)` is realized by a global curve
`ψ : ℝ → Diff̃(ℝ)` with `ψ 0 = φ` whose `thetaPullback` and `thetaPushforward` variations at
`t = 0` are `dThetaPullback φ u` and `dThetaPushforward φ u`. -/
theorem exists_curve_hasDerivAt_thetaPullback_and_thetaPushforward
    (φ : ShiftedDiffeomorphR) (u : ShiftedDiffLieAlgebra) :
    ∃ ψ : ℝ → ShiftedDiffeomorphR,
      ψ 0 = φ ∧
      (∀ x, HasDerivAt (fun t ↦ ψ t x) (u (φ x)) 0) ∧
      (∀ x, HasDerivAt (fun t ↦ thetaPullback (ψ t) x) (dThetaPullback φ u x) 0) ∧
      (∀ y, HasDerivAt (fun t ↦ thetaPushforward (ψ t) y) (dThetaPushforward φ u y) 0) := by
  obtain ⟨M, hM0, hM⟩ := u.memSobolevInftyOne_deriv.exists_abs_le
  let ε : ℝ := 1 / (M + 1)
  have hε0 : 0 < ε := by positivity
  let s : ℝ → ℝ := fun t ↦ if |t| < ε then t else 0
  have hs_ev : s =ᶠ[𝓝 0] id := mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hε0) fun t ht ↦ by
    simp [s, show |t| < ε by simpa [Real.dist_eq] using ht]
  have hs0 : s 0 = 0 := by simp [s]
  have hs_deriv : HasDerivAt s 1 0 := (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hs_ev
  have hs_bound : ∀ t, |s t| * M < 1 := fun t ↦ by
    by_cases ht : |t| < ε
    · simp only [s, ht, ↓reduceIte]
      calc |t| * M ≤ ε * M := mul_le_mul_of_nonneg_right ht.le hM0
        _ < ε * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hε0
        _ = 1 := by dsimp [ε]; field_simp [(by positivity : (M + 1 : ℝ) ≠ 0)]
    · simp [s, ht]
  let η : ℝ → ShiftedDiffeomorphR := fun t ↦
    { shift := fun x ↦ s t * u x
      contDiff_shift := u.contDiff.const_smul (s t)
      memSobolevInftyOne_deriv := by
        rw [show deriv (fun x ↦ s t * u x) = s t • deriv (u : ℝ → ℝ) from
          funext fun x ↦ deriv_const_mul (s t) (u.differentiable x)]
        exact u.memSobolevInftyOne_deriv.const_smul (s t)
      deriv_gt_neg_one := fun x ↦ by
        rw [deriv_const_mul (s t) (u.differentiable x)]
        have hb : |s t * deriv u x| < 1 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)).trans_lt (hs_bound t)
        linarith [(abs_lt.mp hb).1]
      tendsto_atBot := by simpa using u.tendsto_atBot.const_mul (s t) }
  have hη0 : η 0 = 1 := by ext x; change s 0 * u x = 0; simp [hs0]
  refine ⟨fun t ↦ η t * φ, by dsimp; rw [hη0, one_mul], fun x ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [show (fun t ↦ (η t * φ) x) = fun t ↦ φ x + s t * u (φ x) from
      funext fun t ↦ by rw [(η t).mul_apply, (η t).coe_apply]]
    simpa using (hs_deriv.mul_const (u (φ x))).const_add (φ x)
  · rw [show (fun t ↦ thetaPullback (η t * φ) x) =
        fun t ↦ deriv φ x + s t * deriv (u ∘ φ) x from funext fun t ↦ by
      have hux := ((u.differentiable (φ x)).comp x (φ.differentiable x)).hasDerivAt
      rw [thetaPullback_apply, show ((η t * φ : ShiftedDiffeomorphR) : ℝ → ℝ) =
        fun z ↦ φ z + s t * (u ∘ φ) z from funext fun z ↦ by
          rw [(η t).mul_apply, (η t).coe_apply]; rfl]
      exact ((φ.differentiable x).hasDerivAt.fun_add (hux.const_mul (s t))).deriv,
      dThetaPullback_apply]
    simpa using (hs_deriv.mul_const (deriv (u ∘ φ) x)).const_add (deriv φ x)
  · let g : ℝ → ℝ := fun t ↦ (η t)⁻¹ y
    have hg0 : g 0 = y := by
      change (η 0)⁻¹ y = y; rw [hη0, inv_one, ShiftedDiffeomorphR.one_apply]
    have hg_sub : ∀ t, g t - y = -(s t * u (g t)) := fun t ↦ by
      have hid := (η t).apply_inv_apply y; rw [(η t).coe_apply] at hid
      change g t + s t * u (g t) = y at hid; linarith
    have hg_tendsto : Tendsto g (𝓝 0) (𝓝 y) := by
      have hsub0 : Tendsto (fun t ↦ g t - y) (𝓝 0) (𝓝 0) :=
        squeeze_zero_norm (a := fun t ↦ |s t| * ∫ z, |deriv u z|)
          (fun t ↦ by
            rw [Real.norm_eq_abs, hg_sub t, abs_neg, abs_mul]
            exact mul_le_mul_of_nonneg_left (u.abs_le_integral_abs_deriv (g t)) (abs_nonneg _))
          (by simpa [hs0] using (hs_deriv.continuousAt.tendsto.abs).mul_const (∫ z, |deriv u z|))
      simpa using hsub0.add_const y
    have h_inv_deriv : HasDerivAt g (-u y) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine ((u.contDiff.continuous.continuousAt.tendsto.comp hg_tendsto).neg.mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε0)]
        with t ht htb
      rw [mem_compl_singleton_iff] at ht
      have ht' : |t| < ε := by simpa [Real.dist_eq] using htb
      rw [zero_add, hg0, smul_eq_mul, hg_sub t]
      simp only [Function.comp_apply, s, ht', ↓reduceIte]
      field_simp [ht]
    simp_rw [show ∀ t, thetaPushforward (η t * φ) y =
        thetaPushforward φ (g t) / (1 + s t * deriv u (g t)) from fun t ↦ by
      rw [thetaPushforward_def, mul_inv_rev, thetaPullback_apply,
        show ((φ⁻¹ * (η t)⁻¹ : ShiftedDiffeomorphR) : ℝ → ℝ) =
          (φ⁻¹ : ShiftedDiffeomorphR) ∘ ((η t)⁻¹ : ShiftedDiffeomorphR) from
          funext fun z ↦ (φ⁻¹).mul_apply (η t)⁻¹ z,
        (((φ⁻¹).differentiable (g t)).hasDerivAt.comp y
          (((η t)⁻¹).differentiable y).hasDerivAt).deriv, (η t).deriv_inv_apply,
        (η t).deriv_apply, deriv_const_mul (s t) (u.differentiable (g t)), div_eq_mul_inv,
        thetaPushforward_apply, φ.deriv_inv_apply]]
    have hd_num : HasDerivAt (fun t ↦ thetaPushforward φ (g t))
        (deriv (thetaPushforward φ) y * (-u y)) 0 := by
      have hc := (((contDiff_infty_iff_deriv.mp (thetaPushforward φ).contDiff).1
        (g 0)).hasDerivAt).comp 0 h_inv_deriv
      rwa [hg0] at hc
    have hd_den : HasDerivAt (fun t ↦ 1 + s t * deriv u (g t)) (deriv u y) 0 :=
      ((hs_deriv.fun_mul ((((contDiff_infty_iff_deriv.mp u.memSobolevInftyOne_deriv.contDiff).1
        (g 0)).hasDerivAt).comp 0 h_inv_deriv)).const_add 1).congr_deriv
        (by simp only [Function.comp_apply, hg0, hs0]; ring)
    have hd_quot := hd_num.div hd_den (by simp [hs0])
    rw [hg0, hs0] at hd_quot
    rw [dThetaPushforward_apply, ((u.differentiable y).hasDerivAt.fun_mul
      ((contDiff_infty_iff_deriv.mp (thetaPushforward φ).contDiff).1 y).hasDerivAt).deriv]
    exact hd_quot.congr_deriv (by ring)

end Papers.arxiv_2508_00371

end
