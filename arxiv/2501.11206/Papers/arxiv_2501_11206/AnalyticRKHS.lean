module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Papers.arxiv_2501_11206.KernelOrder

import PaperLib.Analysis.PositiveDefinite.KernelTensorPower
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Analytic Reproducing Kernel Hilbert Spaces, Szegő–Bergman Equivalence, and Bargmann–Fock

Analytic positive-definite kernels on open subsets of $\mathbb{C}^d$ and $\mathbb{C}$, the
Drury–Arveson kernel on the unit ball of $\mathbb{C}^d$, the coefficient-rescaling unitary
equivalence $A : B_2(\mathbb{D}) \simeq_{\ell i} H_2(\mathbb{D})$, and the Cayley-transform
upper-half-plane Szegő kernel and entire Bargmann–Fock reproducing kernel (with counterexamples to
two compiled-source sign/exponent discrepancies) from `arXiv:2501.11206`, proved in Lean with
standard axioms.

## Main declarations

- `IsAnalyticKernel`, `IsAnalyticKernel1D`, `isAnalyticKernel_iff_differentiableOn`,
  `isAnalyticKernel_of_hasSum_analyticOnNhd`, `druryArvesonKernel`,
  `isAnalyticKernel_druryArvesonKernel`.
- `bergmanKernel_sub_szegoKernel_eq`, `bergmanToHardyEquiv`, `hasSum_bergmanToHardyEquiv_apply`,
  `szegoToBergmanInclusion_comp_bergmanToHardyEquiv_eq_posSqrt`.
- `upperHalfPlaneKernel`, `isAnalyticKernel1D_upperHalfPlaneKernel`,
  `not_isPosDefKernel_rawUpperHalfPlaneKernel`, `bargmannEntireKernel`, `bargmannEntireRKHSEquiv`,
  `norm_bargmannEntireRKHS_sq_eq_integral`,
  `exists_bargmannEntireRKHS_not_integrable_half_gaussian`.

## Source correspondence

Corresponds to the first half of Section 6 (`Analytic RKHSs`, Definition 6.1 through Remark 6.4)
of `arXiv:2501.11206v1`:
- Definition 6.1 & Remark 6.2: `IsAnalyticKernel`, `IsAnalyticKernel1D`,
  `isAnalyticKernel_iff_differentiableOn`, `isAnalyticKernel_of_hasSum_analyticOnNhd`,
  `druryArvesonKernel`, `isAnalyticKernel_druryArvesonKernel`.
- Example 6.3 & `(6.1)`: `bergmanKernel_sub_szegoKernel_eq`, `bergmanToHardyEquiv`,
  `hasSum_bergmanToHardyEquiv_apply`, `hasSum_norm_bergmanPowerCoeff_sq_eq_norm_sq`.
- Remark 6.4: `isAnalyticKernel1D_szegoKernel`, `isAnalyticKernel1D_bergmanKernel`,
  `upperHalfPlaneKernel`, `isAnalyticKernel1D_upperHalfPlaneKernel`, `bargmannEntireKernel`,
  `isAnalyticKernel1D_bargmannEntireKernel`, `bargmannEntireRKHSEquiv`,
  `norm_bargmannEntireRKHS_sq_eq_integral`.

## Formalization Notes

Two minor normalization/sign discrepancies in Remark 6.4 of `arXiv:2501.11206v1` are repaired:
1. Remark 6.4(2) prints $K(z, w) = \frac{1}{2 i (z - \overline{w})}$ on $\mathbb{C}_+$, which
   equals $-\frac{1}{4} < 0$ at $z = w = i$ (`not_isPosDefKernel_rawUpperHalfPlaneKernel`); the
   positive-definite Cayley pullback of the Szegő kernel is $\frac{1}{2 i (\overline{w} - z)}$
   (`upperHalfPlaneKernel`, `isPosDefKernel_upperHalfPlaneKernel`).
2. Remark 6.4(3) pairs $K(z, w) = e^{z\overline{w}}$ with weight $e^{-|z|^2/2}$; the reproducing
   kernel $e^{z\overline{w}}$ corresponds to $\frac{1}{\pi} e^{-|z|^2}\, dA(z)$
   (`norm_bargmannEntireRKHS_sq_eq_integral`), while $F(z) = e^{\frac{3}{8} z^2}$ lies in
   $\mathscr{H}_{e^{z\overline{w}}}$ with
   $\int_{\mathbb{C}} |F(z)|^2 e^{-|z|^2 / 2}\, dA(z) = \infty$
   (`exists_bargmannEntireRKHS_not_integrable_half_gaussian`).
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
  TopologicalSpace Topology UniformSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real TensorProduct lp

namespace Papers.arxiv_2501_11206
private abbrev SzegoRKHS : Type := KernelRKHS szegoKernel isPosDefKernel_szegoKernel
private abbrev BergmanRKHS : Type := KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel

/-! ### 1. Analytic positive-definite kernels, Osgood–Weierstrass criterion, and Drury–Arveson -/

section AnalyticKernels

/-- A kernel `K : Ω → Ω → ℂ` on `Ω ⊆ ℂ^d` is an **analytic positive-definite kernel** if `Ω` is
open, `K` is positive definite, and every `f : KernelRKHS K hK` extends analytically to `Ω`. -/
def IsAnalyticKernel {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))} (K : Ω → Ω → ℂ) : Prop :=
  IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
    ∃ F : EuclideanSpace ℂ (Fin d) → ℂ, AnalyticOnNhd ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z
/-- Definitional unfolding of `IsAnalyticKernel`. -/
theorem isAnalyticKernel_def {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))} (K : Ω → Ω → ℂ) :
    IsAnalyticKernel K = (IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      ∃ F : EuclideanSpace ℂ (Fin d) → ℂ, AnalyticOnNhd ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z) := by rfl
/-- Unfolding equivalence for `IsAnalyticKernel`. -/
@[simp, grind =]
theorem isAnalyticKernel_iff {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))} {K : Ω → Ω → ℂ} :
    IsAnalyticKernel K ↔ IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      ∃ F : EuclideanSpace ℂ (Fin d) → ℂ, AnalyticOnNhd ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z := by rfl

/-- Every `IsAnalyticKernel` is positive definite. -/
theorem IsAnalyticKernel.isPosDefKernel {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {K : Ω → Ω → ℂ} (h : IsAnalyticKernel K) : IsPosDefKernel K := h.2.1

/-- One-dimensional specialization: `K : Ω → Ω → ℂ` on `Ω ⊆ ℂ` is an **analytic positive-definite
kernel** if `Ω` is open, `K` is positive definite, and every RKHS element is analytic on `Ω`. -/
def IsAnalyticKernel1D {Ω : Set ℂ} (K : Ω → Ω → ℂ) : Prop :=
  IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z
/-- Definitional unfolding of `IsAnalyticKernel1D`. -/
theorem isAnalyticKernel1D_def {Ω : Set ℂ} (K : Ω → Ω → ℂ) :
    IsAnalyticKernel1D K = (IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z) := by rfl
/-- Unfolding equivalence for `IsAnalyticKernel1D`. -/
@[simp, grind =] theorem isAnalyticKernel1D_iff {Ω : Set ℂ} {K : Ω → Ω → ℂ} :
    IsAnalyticKernel1D K ↔ IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z := by rfl

/-- Every `IsAnalyticKernel1D` is positive definite. -/
theorem IsAnalyticKernel1D.isPosDefKernel {Ω : Set ℂ} {K : Ω → Ω → ℂ}
    (h : IsAnalyticKernel1D K) : IsPosDefKernel K := h.2.1

/-- Zero-extension characterization of `IsAnalyticKernel`. -/
theorem isAnalyticKernel_iff_extend {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))} {K : Ω → Ω → ℂ} :
    IsAnalyticKernel K ↔ IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      AnalyticOnNhd ℂ (Function.extend Subtype.val (⇑f) 0) Ω := by
  rw [isAnalyticKernel_iff]
  refine and_congr_right fun hΩ ↦ exists_congr fun hK ↦ forall_congr' fun f ↦
    ⟨fun ⟨F, hF, hFz⟩ w hw ↦ ?_, fun h ↦ ⟨Function.extend Subtype.val (⇑f) 0, h,
      fun z ↦ Subtype.val_injective.extend_apply (⇑f) 0 z⟩⟩
  refine (hF w hw).congr (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun u hu ↦ ?_)
  exact (hFz ⟨u, hu⟩).trans (Subtype.val_injective.extend_apply (⇑f) 0 ⟨u, hu⟩).symm

/-- Equivalence of complex power-series analyticity and holomorphicity (`DifferentiableOn ℂ`) for
`IsAnalyticKernel` on open subsets of `ℂ^d`. -/
theorem isAnalyticKernel_iff_differentiableOn {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {K : Ω → Ω → ℂ} :
    IsAnalyticKernel K ↔ IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      ∃ F : EuclideanSpace ℂ (Fin d) → ℂ, DifferentiableOn ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z := by
  rw [isAnalyticKernel_iff]
  exact and_congr_right fun hΩ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦ exists_congr fun _ ↦
    and_congr_left fun _ ↦ TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional hΩ

/-- Zero-extension characterization of `IsAnalyticKernel1D`. -/
theorem isAnalyticKernel1D_iff_extend {Ω : Set ℂ} {K : Ω → Ω → ℂ} :
    IsAnalyticKernel1D K ↔ IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      AnalyticOnNhd ℂ (Function.extend Subtype.val (⇑f) 0) Ω := by
  rw [isAnalyticKernel1D_iff]
  refine and_congr_right fun hΩ ↦ exists_congr fun hK ↦ forall_congr' fun f ↦
    ⟨fun ⟨F, hF, hFz⟩ w hw ↦ ?_, fun h ↦ ⟨Function.extend Subtype.val (⇑f) 0, h,
      fun z ↦ Subtype.val_injective.extend_apply (⇑f) 0 z⟩⟩
  refine (hF w hw).congr (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun u hu ↦ ?_)
  exact (hFz ⟨u, hu⟩).trans (Subtype.val_injective.extend_apply (⇑f) 0 ⟨u, hu⟩).symm

/-- Equivalence of complex power-series analyticity and holomorphicity (`DifferentiableOn ℂ`) for
`IsAnalyticKernel1D` on open subsets of `ℂ`. -/
theorem isAnalyticKernel1D_iff_differentiableOn {Ω : Set ℂ} {K : Ω → Ω → ℂ} :
    IsAnalyticKernel1D K ↔ IsOpen Ω ∧ ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z := by
  rw [isAnalyticKernel1D_iff]
  exact and_congr_right fun hΩ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦ exists_congr fun _ ↦
    and_congr_left fun _ ↦ Complex.analyticOnNhd_iff_differentiableOn hΩ
private theorem analyticOnNhd_of_tendstoLocallyUniformlyOn_finDim {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {φ : Filter ι} [φ.NeBot]
    {U : Set V} (hU : IsOpen U) {G : ι → V → ℂ} {g : V → ℂ}
    (hlim : TendstoLocallyUniformlyOn G g φ U) (hG : ∀ i, AnalyticOnNhd ℂ (G i) U) :
    AnalyticOnNhd ℂ g U := by
  let e := (Module.finBasis ℂ V).equivFunL
  let W : Set (Fin (Module.finrank ℂ V) → ℂ) := e.symm ⁻¹' U
  have hW : IsOpen W := hU.preimage e.symm.continuous
  have hcont_ge : ContinuousOn (g ∘ e.symm) W :=
    (hlim.continuousOn (Eventually.of_forall fun i ↦ (hG i).continuousOn).frequently).comp
      e.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have hslice : ∀ y ∈ W, ∀ k : Fin (Module.finrank ℂ V),
      DifferentiableAt ℂ (fun x : ℂ ↦ (g ∘ e.symm) (Function.update y k x)) (y k) := by
    intro y _ k
    let ins : ℂ → (Fin (Module.finrank ℂ V) → ℂ) := Function.update y k
    have hins_diff : Differentiable ℂ ins := differentiable_pi.mpr fun j ↦ by
      by_cases hjk : j = k; · subst hjk; simp [ins]
      · simp [ins, hjk]
    let S : Set ℂ := ins ⁻¹' W
    have hS_open : IsOpen S := hW.preimage hins_diff.continuous
    have hyk : y k ∈ S := by change Function.update y k (y k) ∈ W; rwa [Function.update_eq_self]
    have hlim_slice := hlim.comp (t := S) (e.symm ∘ ins) (fun _ hx ↦ hx)
      (e.symm.continuous.comp hins_diff.continuous).continuousOn
    have hdiff_slice : ∀ i, DifferentiableOn ℂ (fun x ↦ G i (e.symm (ins x))) S := fun i x hx ↦
      (((hG i).differentiableOn.comp e.symm.differentiableOn
        (mapsTo_preimage _ _)).differentiableAt (hW.mem_nhds hx) |>.comp x
          (hins_diff x)).differentiableWithinAt
    exact (hlim_slice.differentiableOn (Eventually.of_forall hdiff_slice) hS_open).differentiableAt
      (hS_open.mem_nhds hyk)
  have hanW := hcont_ge.analyticOnNhd_of_differentiableAt_update hW hslice
  intro z hz
  have hze : e z ∈ W := by change e.symm (e z) ∈ U; rwa [e.symm_apply_apply]
  have hcomp : ((g ∘ e.symm) ∘ e) = g := funext fun u ↦ congrArg g (e.symm_apply_apply u)
  exact hcomp ▸ (hanW (e z) hze).comp (e.analyticAt z)
private theorem tendstoLocallyUniformlyOn_parseval_series {V ι : Type*}
    [TopologicalSpace V] {Ω : Set V} {c : ι → ℂ} (hc : Memℓp c 2) {Φ : ι → V → ℂ}
    {d : Ω → ℝ} (hd_sum : ∀ z : Ω, HasSum (fun i ↦ ‖Φ i z.1‖ ^ 2) (d z))
    (hd_loc : ∀ z₀ : Ω, ∃ U ∈ 𝓝 z₀.1, ∃ B : ℝ, ∀ z : Ω, z.1 ∈ U → d z ≤ B) :
    TendstoLocallyUniformlyOn (fun (s : Finset ι) (w : V) ↦ ∑ i ∈ s, c i * Φ i w)
      (fun w : V ↦ ∑' i : ι, c i * Φ i w) atTop Ω := by
  classical
  have hc_sum : Summable fun i : ι ↦ ‖c i‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using hc.summable (by norm_num)
  have hfin_cs : ∀ (t : Finset ι) (z : Ω),
      (∑ i ∈ t, ‖c i * Φ i z.1‖) ≤ Real.sqrt (∑ i ∈ t, ‖c i‖ ^ 2) * Real.sqrt (d z) :=
    fun t z ↦ by
      simp_rw [norm_mul]
      refine (Real.sum_mul_le_sqrt_mul_sqrt t (fun i ↦ ‖c i‖) (fun i ↦ ‖Φ i z.1‖)).trans ?_
      gcongr
      exact ((hd_sum z).summable.sum_le_tsum t fun _ _ ↦ sq_nonneg _).trans_eq (hd_sum z).tsum_eq
  have hcmul_sum : ∀ z : Ω, Summable fun i : ι ↦ c i * Φ i z.1 := fun z ↦
    .of_norm <| summable_of_sum_le (fun _ ↦ norm_nonneg _) fun t ↦
      (hfin_cs t z).trans <| mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (hc_sum.sum_le_tsum t fun _ _ ↦ sq_nonneg _)) (Real.sqrt_nonneg _)
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨U, hU_nhds, B₀, hB₀⟩ := hd_loc ⟨x, hx⟩
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right B₀ 1)
  let δ : ℝ := (ε / 2) ^ 2 / B
  have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos (half_pos hε)) hB_pos
  obtain ⟨s₀, hs₀⟩ := cauchySeq_finset_iff_vanishing_norm.mp hc_sum.hasSum.cauchySeq δ hδ_pos
  refine ⟨Ω ∩ U, inter_mem_nhdsWithin Ω hU_nhds, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop s₀] with s hs w ⟨hwΩ, hwU⟩
  let z : Ω := ⟨w, hwΩ⟩
  have hdB : d z ≤ B := (hB₀ z hwU).trans (le_max_left B₀ 1)
  have hclosed : IsClosed {u : ℂ | ‖u - ∑ i ∈ s, c i * Φ i w‖ ≤ ε / 2} :=
    isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have hle : ‖(∑' i : ι, c i * Φ i w) - ∑ i ∈ s, c i * Φ i w‖ ≤ ε / 2 := by
    refine hclosed.mem_of_tendsto (hcmul_sum z).hasSum ?_
    filter_upwards [Filter.eventually_ge_atTop s] with s' hs'
    dsimp only [z, Set.mem_ofPred_eq]
    rw [← Finset.sum_sdiff_eq_sub hs']
    have hdisj : Disjoint (s' \ s) s₀ :=
      Finset.disjoint_left.mpr fun i hi hs₀i ↦ (Finset.mem_sdiff.mp hi).2 (hs hs₀i)
    have hcs_lt : ∑ i ∈ s' \ s, ‖c i‖ ^ 2 < δ := by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
        hs₀ (s' \ s) hdisj
    have hd0 : 0 ≤ d z := by rw [← (hd_sum z).tsum_eq]; exact tsum_nonneg fun _ ↦ sq_nonneg _
    have hprod_sq : (Real.sqrt (∑ i ∈ s' \ s, ‖c i‖ ^ 2) * Real.sqrt (d z)) ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hd0]
      exact (mul_le_mul hcs_lt.le hdB hd0 hδ_pos.le).trans_eq (div_mul_cancel₀ _ hB_pos.ne')
    exact (norm_sum_le _ _).trans ((hfin_cs (s' \ s) z).trans
      ((sq_le_sq₀ (by positivity) (half_pos hε).le).mp hprod_sq))
  rw [dist_eq_norm]; linarith
private theorem analytic_rkhs_of_hasSum_finDim {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {Ω : Set V} (hΩ : IsOpen Ω) {K : Ω → Ω → ℂ} {Φ : ι → V → ℂ}
    (hΦ_an : ∀ i, AnalyticOnNhd ℂ (Φ i) Ω)
    (hsum : ∀ z w : Ω, HasSum (fun i ↦ Φ i z.1 * conj (Φ i w.1)) (K z w))
    (hloc : ∀ z₀ : Ω, ∃ U ∈ 𝓝 z₀.1, ∃ B : ℝ, ∀ z : Ω, z.1 ∈ U → (K z z).re ≤ B) :
    ∃ hK : IsPosDefKernel K, ∀ f : KernelRKHS K hK,
      ∃ F : V → ℂ, AnalyticOnNhd ℂ F Ω ∧ ∀ z : Ω, F z.1 = f z := by
  have hK : IsPosDefKernel K :=
    isPosDefKernel_of_hasSum_mul_conj (F := fun i (z : Ω) ↦ Φ i z.1) hsum
  refine ⟨hK, fun f ↦ ?_⟩
  let φ := liftedParsevalFrame (fun i (z : Ω) ↦ Φ i z.1) K hsum hK
  have hφ_pf : IsParsevalFrame φ :=
    isParsevalFrame_liftedParsevalFrame (fun i (z : Ω) ↦ Φ i z.1) K hsum hK
  let c : ι → ℂ := fun i ↦ ⟪φ i, f⟫_ℂ
  have hd_sum : ∀ z : Ω, HasSum (fun i ↦ ‖Φ i z.1‖ ^ 2) (K z z).re := fun z ↦
    (Complex.reCLM.hasSum (hsum z z)).congr_fun fun i ↦ by
      change ‖Φ i z.1‖ ^ 2 = (Φ i z.1 * conj (Φ i z.1)).re
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hlim := tendstoLocallyUniformlyOn_parseval_series (hφ_pf.memℓp_inner f) hd_sum hloc
  have hF_an : AnalyticOnNhd ℂ (fun w ↦ ∑' i : ι, c i * Φ i w) Ω :=
    analyticOnNhd_of_tendstoLocallyUniformlyOn_finDim hΩ hlim fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using analyticOnNhd_const (v := (0 : ℂ))
      | insert a s ha ih =>
        simpa only [Finset.sum_insert ha, Pi.add_def] using
          ((analyticOnNhd_const (v := c a)).mul (hΦ_an a)).add ih
  refine ⟨fun w ↦ ∑' i : ι, c i * Φ i w, hF_an, fun z ↦ ?_⟩
  have hev := (hφ_pf.hasSum_inner_mul_inner (scalarKerFun (KernelRKHS K hK) z) f).congr_fun
    fun i ↦ by rw [inner_scalarKerFun, liftedParsevalFrame_apply, mul_comm]
  rw [inner_scalarKerFun] at hev; exact hev.tsum_eq
private theorem loc_bounded_of_continuous {V : Type*} [TopologicalSpace V] {Ω : Set V}
    {d : Ω → ℝ} (hcont : Continuous d) (z₀ : Ω) :
    ∃ U ∈ 𝓝 z₀.1, ∃ B : ℝ, ∀ z : Ω, z.1 ∈ U → d z ≤ B := by
  have hmem : d ⁻¹' Metric.ball (d z₀) 1 ∈ 𝓝 z₀ :=
    hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  rw [nhds_induced] at hmem; obtain ⟨U, hU_nhds, hU_sub⟩ := hmem
  refine ⟨U, hU_nhds, d z₀ + 1, fun z hz ↦ ?_⟩
  have hdist : |d z - d z₀| < 1 := by simpa [Real.dist_eq] using hU_sub hz
  linarith [(abs_lt.mp hdist).2]

/-- **General analytic Parseval-frame criterion on `ℂ^d`**. -/
theorem isAnalyticKernel_of_hasSum_analyticOnNhd {d : ℕ} {ι : Type*}
    {Ω : Set (EuclideanSpace ℂ (Fin d))} (hΩ : IsOpen Ω) {K : Ω → Ω → ℂ}
    {Φ : ι → EuclideanSpace ℂ (Fin d) → ℂ} (hΦ_an : ∀ i, AnalyticOnNhd ℂ (Φ i) Ω)
    (hsum : ∀ z w : Ω, HasSum (fun i ↦ Φ i z.1 * conj (Φ i w.1)) (K z w))
    (hloc : ∀ z₀ : Ω, ∃ U ∈ 𝓝 z₀.1, ∃ B : ℝ, ∀ z : Ω, z.1 ∈ U → (K z z).re ≤ B) :
    IsAnalyticKernel K := ⟨hΩ, analytic_rkhs_of_hasSum_finDim hΩ hΦ_an hsum hloc⟩

/-- Continuous-diagonal specialization of `isAnalyticKernel_of_hasSum_analyticOnNhd`. -/
theorem isAnalyticKernel_of_hasSum_analyticOnNhd_continuous_diag {d : ℕ} {ι : Type*}
    {Ω : Set (EuclideanSpace ℂ (Fin d))} (hΩ : IsOpen Ω) {K : Ω → Ω → ℂ}
    {Φ : ι → EuclideanSpace ℂ (Fin d) → ℂ} (hΦ_an : ∀ i, AnalyticOnNhd ℂ (Φ i) Ω)
    (hsum : ∀ z w : Ω, HasSum (fun i ↦ Φ i z.1 * conj (Φ i w.1)) (K z w))
    (hcont : Continuous fun z : Ω ↦ (K z z).re) : IsAnalyticKernel K :=
  isAnalyticKernel_of_hasSum_analyticOnNhd hΩ hΦ_an hsum (loc_bounded_of_continuous hcont)

/-- **General 1D analytic Parseval-frame criterion on `Ω ⊆ ℂ`**. -/
theorem isAnalyticKernel1D_of_hasSum_analyticOnNhd {ι : Type*} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {K : Ω → Ω → ℂ} {Φ : ι → ℂ → ℂ} (hΦ_an : ∀ i, AnalyticOnNhd ℂ (Φ i) Ω)
    (hsum : ∀ z w : Ω, HasSum (fun i ↦ Φ i z.1 * conj (Φ i w.1)) (K z w))
    (hloc : ∀ z₀ : Ω, ∃ U ∈ 𝓝 z₀.1, ∃ B : ℝ, ∀ z : Ω, z.1 ∈ U → (K z z).re ≤ B) :
    IsAnalyticKernel1D K := ⟨hΩ, analytic_rkhs_of_hasSum_finDim hΩ hΦ_an hsum hloc⟩

/-- Continuous-diagonal specialization of `isAnalyticKernel1D_of_hasSum_analyticOnNhd`. -/
theorem isAnalyticKernel1D_of_hasSum_analyticOnNhd_continuous_diag {ι : Type*} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) {K : Ω → Ω → ℂ} {Φ : ι → ℂ → ℂ} (hΦ_an : ∀ i, AnalyticOnNhd ℂ (Φ i) Ω)
    (hsum : ∀ z w : Ω, HasSum (fun i ↦ Φ i z.1 * conj (Φ i w.1)) (K z w))
    (hcont : Continuous fun z : Ω ↦ (K z z).re) : IsAnalyticKernel1D K :=
  isAnalyticKernel1D_of_hasSum_analyticOnNhd hΩ hΦ_an hsum (loc_bounded_of_continuous hcont)

/-- `unitDisk` is an open subset of `ℂ`. -/
theorem isOpen_unitDisk : IsOpen unitDisk := by rw [unitDisk_def]; exact Metric.isOpen_ball

/-- **Analyticity of the Szegő kernel** on `unitDisk`. -/
theorem isAnalyticKernel1D_szegoKernel : IsAnalyticKernel1D szegoKernel := by
  refine isAnalyticKernel1D_of_hasSum_analyticOnNhd_continuous_diag isOpen_unitDisk
    (Φ := fun (n : ℕ) (z : ℂ) ↦ z ^ n)
    (fun n ↦ (differentiable_id.pow n).differentiableOn.analyticOnNhd isOpen_unitDisk)
    (fun z w ↦ (hasSum_szegoKernel z w).congr_fun fun n ↦ by rw [map_pow]) ?_
  have hdiag : (fun z : unitDisk ↦ (szegoKernel z z).re) =
      fun z : unitDisk ↦ (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ := funext fun z ↦ by
    rw [szegoKernel_apply, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hdiag]
  refine (continuous_const.sub
    ((continuous_norm.comp continuous_subtype_val).pow 2)).inv₀ fun z ↦ ?_
  change 1 - ‖(z : ℂ)‖ ^ 2 ≠ 0
  exact sub_ne_zero.mpr (by nlinarith [norm_coe_unitDisk_lt_one z, norm_nonneg (z : ℂ)])

/-- **Analyticity of the Bergman kernel** on `unitDisk`. -/
theorem isAnalyticKernel1D_bergmanKernel : IsAnalyticKernel1D bergmanKernel := by
  refine ⟨isOpen_unitDisk, isPosDefKernel_bergmanKernel, fun f ↦
    ⟨bergmanAnalyticExtension f, ?_, bergmanAnalyticExtension_coe f⟩⟩
  rw [unitDisk_def]; exact analyticOnNhd_bergmanAnalyticExtension f

/-- Open Euclidean unit ball `{z ∈ ℂ^d : ‖z‖ < 1}`. -/
def unitBall (d : ℕ) : Set (EuclideanSpace ℂ (Fin d)) :=
  Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1
/-- Definitional unfolding of `unitBall`. -/
theorem unitBall_def (d : ℕ) : unitBall d = Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by rfl

/-- `unitBall d` is an open subset of `EuclideanSpace ℂ (Fin d)`. -/
theorem isOpen_unitBall (d : ℕ) : IsOpen (unitBall d) := Metric.isOpen_ball

/-- Membership in `unitBall d` is equivalent to `‖z‖ < 1`. -/
@[simp, grind =] theorem mem_unitBall_iff {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ unitBall d ↔ ‖z‖ < 1 := by simp [unitBall]

/-- Every point of `unitBall d` has Euclidean norm strictly less than `1`. -/
theorem norm_coe_unitBall_lt_one {d : ℕ} (z : unitBall d) : ‖z.1‖ < 1 := mem_unitBall_iff.mp z.2

/-- For `z, w : unitBall d`, `‖⟪w, z⟫_ℂ‖ < 1`. -/
theorem norm_inner_lt_one_unitBall {d : ℕ} (z w : unitBall d) : ‖⟪w.1, z.1⟫_ℂ‖ < 1 :=
  (norm_inner_le_norm w.1 z.1).trans_lt (by
    nlinarith [norm_coe_unitBall_lt_one z, norm_coe_unitBall_lt_one w, norm_nonneg z.1])

/-- **Drury–Arveson kernel** `K(z, w) = (1 - ⟪w, z⟫_ℂ)⁻¹` on `unitBall d ⊆ ℂ^d`. -/
def druryArvesonKernel (d : ℕ) (z w : unitBall d) : ℂ := (1 - ⟪w.1, z.1⟫_ℂ)⁻¹
/-- Definitional unfolding of `druryArvesonKernel`. -/
theorem druryArvesonKernel_def (d : ℕ) (z w : unitBall d) :
    druryArvesonKernel d z w = (1 - ⟪w.1, z.1⟫_ℂ)⁻¹ := by rfl
/-- Evaluation formula for `druryArvesonKernel`. -/
@[simp, grind =] theorem druryArvesonKernel_apply (d : ℕ) (z w : unitBall d) :
    druryArvesonKernel d z w = (1 - ⟪w.1, z.1⟫_ℂ)⁻¹ := by rfl

/-- Ordered word monomial `z_{α(0)} ⋯ z_{α(n-1)}` on `EuclideanSpace ℂ (Fin d)`. -/
def druryArvesonMonomial (d : ℕ) (p : Σ n : ℕ, Fin n → Fin d)
    (z : EuclideanSpace ℂ (Fin d)) : ℂ := ∏ j : Fin p.1, z (p.2 j)
/-- Definitional unfolding of `druryArvesonMonomial`. -/
theorem druryArvesonMonomial_def (d : ℕ) (p : Σ n : ℕ, Fin n → Fin d)
    (z : EuclideanSpace ℂ (Fin d)) : druryArvesonMonomial d p z = ∏ j : Fin p.1, z (p.2 j) := by rfl
private theorem sum_druryArvesonMonomial_mul_conj (d n : ℕ) (z w : EuclideanSpace ℂ (Fin d)) :
    (∑ α : Fin n → Fin d,
        druryArvesonMonomial d ⟨n, α⟩ z * conj (druryArvesonMonomial d ⟨n, α⟩ w)) =
      ⟪w, z⟫_ℂ ^ n := by
  have hinner : ⟪w, z⟫_ℂ = ∑ k : Fin d, z.ofLp k * conj (w.ofLp k) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply]
  have hpow : ⟪w, z⟫_ℂ ^ n = ∏ _j : Fin n, ∑ k : Fin d, z.ofLp k * conj (w.ofLp k) := by
    rw [hinner]; simp
  rw [hpow, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [druryArvesonMonomial_def, druryArvesonMonomial_def, map_prod, ← Finset.prod_mul_distrib]
private theorem sum_norm_druryArvesonMonomial_mul_conj (d n : ℕ) (z w : EuclideanSpace ℂ (Fin d)) :
    (∑ α : Fin n → Fin d,
        ‖druryArvesonMonomial d ⟨n, α⟩ z * conj (druryArvesonMonomial d ⟨n, α⟩ w)‖) =
      (∑ k : Fin d, ‖z.ofLp k‖ * ‖w.ofLp k‖) ^ n := by
  have hpow : (∑ k : Fin d, ‖z.ofLp k‖ * ‖w.ofLp k‖) ^ n =
      ∏ _j : Fin n, ∑ k : Fin d, ‖z.ofLp k‖ * ‖w.ofLp k‖ := by simp
  rw [hpow, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [druryArvesonMonomial_def, druryArvesonMonomial_def, norm_mul, Complex.norm_conj,
      norm_prod, norm_prod, ← Finset.prod_mul_distrib]
private theorem sum_norm_coord_mul_le_norm_mul {d : ℕ} (z w : EuclideanSpace ℂ (Fin d)) :
    (∑ k : Fin d, ‖z.ofLp k‖ * ‖w.ofLp k‖) ≤ ‖z‖ * ‖w‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k : Fin d ↦ ‖z.ofLp k‖) (fun k : Fin d ↦ ‖w.ofLp k‖)
  have hz : Real.sqrt (∑ k : Fin d, ‖z.ofLp k‖ ^ 2) = ‖z‖ := (EuclideanSpace.norm_eq z).symm
  have hw : Real.sqrt (∑ k : Fin d, ‖w.ofLp k‖ ^ 2) = ‖w‖ := (EuclideanSpace.norm_eq w).symm
  rwa [hz, hw] at hcs

/-- Unconditional word-monomial Parseval series expansion of `druryArvesonKernel d`. -/
theorem hasSum_druryArvesonKernel (d : ℕ) (z w : unitBall d) :
    HasSum (fun p : (Σ n : ℕ, Fin n → Fin d) ↦
        druryArvesonMonomial d p z.1 * conj (druryArvesonMonomial d p w.1))
      (druryArvesonKernel d z w) := by
  let r : ℝ := ∑ k : Fin d, ‖z.1.ofLp k‖ * ‖w.1.ofLp k‖
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hr1 : r < 1 := (sum_norm_coord_mul_le_norm_mul z.1 w.1).trans_lt
    (by nlinarith [norm_coe_unitBall_lt_one z, norm_coe_unitBall_lt_one w, norm_nonneg z.1])
  have habs : Summable fun p : (Σ n : ℕ, Fin n → Fin d) ↦
      ‖druryArvesonMonomial d p z.1 * conj (druryArvesonMonomial d p w.1)‖ := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun _ ↦ Summable.of_finite, (summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ ?_⟩
    rw [tsum_fintype, sum_norm_druryArvesonMonomial_mul_conj]
  have hs := habs.of_norm
  rw [hs.hasSum_iff, hs.tsum_sigma' fun _ ↦ Summable.of_finite]
  simp_rw [tsum_fintype, sum_druryArvesonMonomial_mul_conj]
  exact (hasSum_geometric_of_norm_lt_one (norm_inner_lt_one_unitBall z w)).tsum_eq

/-- **Positivity of the Drury–Arveson kernel** on `unitBall d` for every dimension `d : ℕ`. -/
theorem isPosDefKernel_druryArvesonKernel (d : ℕ) : IsPosDefKernel (druryArvesonKernel d) :=
  isPosDefKernel_of_hasSum_mul_conj
    (F := fun p (z : unitBall d) ↦ druryArvesonMonomial d p z.1) (hasSum_druryArvesonKernel d)

/-- **Analyticity of the Drury–Arveson kernel** on `unitBall d ⊆ ℂ^d` for every `d : ℕ`. -/
theorem isAnalyticKernel_druryArvesonKernel (d : ℕ) : IsAnalyticKernel (druryArvesonKernel d) := by
  refine isAnalyticKernel_of_hasSum_analyticOnNhd_continuous_diag (isOpen_unitBall d)
    (Φ := druryArvesonMonomial d) (fun p ↦ ?_) (hasSum_druryArvesonKernel d) ?_
  · have hcoord : ∀ j : Fin p.1,
        Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin d) ↦ z (p.2 j)) :=
      fun j ↦ (EuclideanSpace.proj (𝕜 := ℂ) (p.2 j)).differentiable
    have hdiff : ∀ s : Finset (Fin p.1),
        Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin d) ↦ ∏ j ∈ s, z (p.2 j)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simpa only [Finset.prod_insert ha] using (hcoord a).fun_mul ih
    exact (hdiff Finset.univ).differentiableOn.analyticOnNhd_of_finiteDimensional
      (isOpen_unitBall d)
  · have hdiag : (fun z : unitBall d ↦ (druryArvesonKernel d z z).re) =
        fun z : unitBall d ↦ (1 - ‖z.1‖ ^ 2)⁻¹ := funext fun z ↦ by
      rw [druryArvesonKernel_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      have hcast : (1 - (‖z.1‖ : ℂ) ^ 2)⁻¹ = (((1 - ‖z.1‖ ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hdiag]
    refine (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).inv₀
      fun z ↦ ?_
    change 1 - ‖z.1‖ ^ 2 ≠ 0
    exact sub_ne_zero.mpr (by nlinarith [norm_coe_unitBall_lt_one z, norm_nonneg z.1])

end AnalyticKernels

/-! ### 2. Coefficient-rescaling unitary operator `A : B_2(𝔻) ≃ₗᵢ[ℂ] H_2(𝔻)` -/

section SzegoBergmanIsometry

/-- Algebraic difference formulas for the Bergman and Szegő kernels. -/
theorem bergmanKernel_sub_szegoKernel_eq (z w : unitDisk) :
    (bergmanKernel - szegoKernel) z w = szegoKernel z w * (szegoKernel z w - 1) ∧
      (bergmanKernel - szegoKernel) z w = bergmanKernel z w * ((z : ℂ) * conj (w : ℂ)) := by
  have hne := one_sub_conj_mul_ne_zero_unitDisk z w
  simp only [Pi.sub_apply, bergmanKernel_apply, szegoKernel_apply]
  exact ⟨by field_simp [hne], by field_simp [hne]; ring⟩

/-- **Coefficient-rescaling unitary equivalence** `A : B_2(𝔻) ≃ₗᵢ[ℂ] H_2(𝔻)` sending
`bergmanMonomialBasis n` (`√(n + 1) z^n`) to `szegoMonomialBasis n` (`z^n`). -/
def bergmanToHardyEquiv : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel ≃ₗᵢ[ℂ]
      KernelRKHS szegoKernel isPosDefKernel_szegoKernel :=
  bergmanMonomialBasis.repr.trans szegoMonomialBasis.repr.symm
/-- Definitional unfolding of `bergmanToHardyEquiv`. -/
theorem bergmanToHardyEquiv_def :
    bergmanToHardyEquiv = bergmanMonomialBasis.repr.trans szegoMonomialBasis.repr.symm := by rfl

/-- `bergmanToHardyEquiv` maps `bergmanMonomialBasis n` to `szegoMonomialBasis n`. -/
@[simp, grind =] theorem bergmanToHardyEquiv_bergmanMonomialBasis (n : ℕ) :
    bergmanToHardyEquiv (bergmanMonomialBasis n) = szegoMonomialBasis n := by
  simp [bergmanToHardyEquiv, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]

/-- `bergmanToHardyEquiv.symm` maps `szegoMonomialBasis n` to `bergmanMonomialBasis n`. -/
@[simp, grind =] theorem bergmanToHardyEquiv_symm_szegoMonomialBasis (n : ℕ) :
    bergmanToHardyEquiv.symm (szegoMonomialBasis n) = bergmanMonomialBasis n := by
  apply bergmanToHardyEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply, bergmanToHardyEquiv_bergmanMonomialBasis]

/-- On unnormalized monomials `z^n = bergmanRawMonomial n`, `bergmanToHardyEquiv` rescales by
`(√(n + 1))⁻¹`. -/ @[simp] theorem bergmanToHardyEquiv_bergmanRawMonomial (n : ℕ) :
    bergmanToHardyEquiv (bergmanRawMonomial n) =
      ((Real.sqrt (n + 1))⁻¹ : ℂ) • szegoMonomialBasis n := by
  rw [bergmanRawMonomial_def, map_smul, bergmanToHardyEquiv_bergmanMonomialBasis, add_comm (1 : ℝ)]

/-- `n`-th Taylor coefficient `c_n(f) = ⟪e_n, f⟫_{B_2} √(n + 1)` of `f` in the Bergman RKHS. -/
def bergmanPowerCoeff (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) (n : ℕ) : ℂ :=
  ⟪bergmanMonomialBasis n, f⟫_ℂ * (Real.sqrt (n + 1) : ℂ)
/-- Definitional unfolding of `bergmanPowerCoeff`. -/
theorem bergmanPowerCoeff_def (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) (n : ℕ) :
    bergmanPowerCoeff f n = ⟪bergmanMonomialBasis n, f⟫_ℂ * (Real.sqrt (n + 1) : ℂ) := by rfl

/-- Pointwise Taylor power-series expansion `f(z) = ∑_{n=0}^∞ c_n(f) z^n` on `unitDisk`. -/
theorem hasSum_bergmanPowerCoeff (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel)
    (z : unitDisk) : HasSum (fun n : ℕ ↦ bergmanPowerCoeff f n * (z : ℂ) ^ n) (f z) := by
  have hev := (RKHS.eval BergmanRKHS z).hasSum (bergmanMonomialBasis.hasSum_repr f)
  rw [RKHS.eval_apply] at hev
  exact hev.congr_fun fun n ↦ by
    rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      bergmanMonomialBasis.repr_apply_apply, bergmanMonomialBasis_apply, bergmanPowerCoeff_def,
      mul_assoc]

/-- **Pointwise coefficient-rescaling formula**: `(A f)(z) = ∑_{n=0}^∞ (c_n(f) / √(n + 1)) z^n`. -/
theorem hasSum_bergmanToHardyEquiv_apply
    (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) (z : unitDisk) :
    HasSum (fun n : ℕ ↦ (bergmanPowerCoeff f n / (Real.sqrt (n + 1) : ℂ)) * (z : ℂ) ^ n)
      (bergmanToHardyEquiv f z) := by
  have hs_ne : ∀ n : ℕ, ((Real.sqrt (n + 1) : ℝ) : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrepr : szegoMonomialBasis.repr (bergmanToHardyEquiv f) = bergmanMonomialBasis.repr f := by
    simp [bergmanToHardyEquiv]
  have hev := (RKHS.eval SzegoRKHS z).hasSum
    (szegoMonomialBasis.hasSum_repr (bergmanToHardyEquiv f))
  rw [RKHS.eval_apply] at hev
  exact hev.congr_fun fun n ↦ by
    rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr,
      bergmanMonomialBasis.repr_apply_apply, szegoMonomialBasis_apply, bergmanPowerCoeff_def,
      mul_div_cancel_right₀ _ (hs_ne n)]

/-- Bergman- and Hardy-norm Parseval identities `‖f‖_{B_2}^2 = ‖A f‖_{H_2}^2 = ∑_{n=0}^∞
|c_n(f)|^2 / (n + 1)`. -/ theorem hasSum_norm_bergmanPowerCoeff_sq_eq_norm_sq
    (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) :
    HasSum (fun n : ℕ ↦ ‖bergmanPowerCoeff f n‖ ^ 2 / (n + 1)) (‖f‖ ^ 2) ∧
      HasSum (fun n : ℕ ↦ ‖bergmanPowerCoeff f n‖ ^ 2 / (n + 1)) (‖bergmanToHardyEquiv f‖ ^ 2) := by
  have hB : HasSum (fun n : ℕ ↦ ‖bergmanPowerCoeff f n‖ ^ 2 / (n + 1)) (‖f‖ ^ 2) :=
    (bergmanMonomialBasis.hasSum_norm_sq_inner f).congr_fun fun n ↦ by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [bergmanPowerCoeff_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hpos.le,
        mul_div_cancel_right₀ _ hpos.ne']
  exact ⟨hB, by rwa [bergmanToHardyEquiv.norm_map]⟩
private theorem clm_eq_of_forall_bergmanMonomialBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L₁ L₂ : BergmanRKHS →L[ℂ] E}
    (h : ∀ n : ℕ, L₁ (bergmanMonomialBasis n) = L₂ (bergmanMonomialBasis n)) : L₁ = L₂ :=
  ContinuousLinearMap.ext fun g ↦
    (L₁.hasSum (bergmanMonomialBasis.hasSum_repr g)).unique
      ((L₂.hasSum (bergmanMonomialBasis.hasSum_repr g)).congr_fun fun n ↦ by
        rw [map_smul, map_smul, h n])

/-- Intertwining `A⁻¹ ∘L j† = j ∘L A` on the Bergman RKHS. -/
theorem bergmanToHardyEquiv_symm_comp_adjoint_szegoToBergmanInclusion :
    bergmanToHardyEquiv.symm.toLinearIsometry.toContinuousLinearMap ∘L
        szegoToBergmanInclusion.adjoint =
      szegoToBergmanInclusion ∘L bergmanToHardyEquiv.toLinearIsometry.toContinuousLinearMap :=
  clm_eq_of_forall_bergmanMonomialBasis fun n ↦ by
    change bergmanToHardyEquiv.symm (szegoToBergmanInclusion.adjoint (bergmanMonomialBasis n)) =
      szegoToBergmanInclusion (bergmanToHardyEquiv (bergmanMonomialBasis n))
    rw [adjoint_szegoToBergmanInclusion_bergmanMonomialBasis, map_smul,
      bergmanToHardyEquiv_symm_szegoMonomialBasis, bergmanToHardyEquiv_bergmanMonomialBasis,
      szegoToBergmanInclusion_szegoMonomialBasis, bergmanRawMonomial_def]

/-- **Factorization of `bergmanLoewnerOperator.posSqrt`**: `j ∘L A = L_B^{1/2}`. -/
theorem szegoToBergmanInclusion_comp_bergmanToHardyEquiv_eq_posSqrt :
    szegoToBergmanInclusion ∘L bergmanToHardyEquiv.toLinearIsometry.toContinuousLinearMap =
      bergmanLoewnerOperator.posSqrt := by
  let S := szegoToBergmanInclusion ∘L bergmanToHardyEquiv.toLinearIsometry.toContinuousLinearMap
  have hS_basis : ∀ n : ℕ, S (bergmanMonomialBasis n) =
      ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) • bergmanMonomialBasis n := fun n ↦ by
    change szegoToBergmanInclusion (bergmanToHardyEquiv (bergmanMonomialBasis n)) = _
    rw [bergmanToHardyEquiv_bergmanMonomialBasis, szegoToBergmanInclusion_szegoMonomialBasis,
      bergmanRawMonomial_def]
  have hL_pos : 0 ≤ bergmanLoewnerOperator :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_loewnerOperator isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
        szegoKernel_le_bergmanKernel)
  have hS_sa : S.adjoint = S := by
    have hadj_A : bergmanToHardyEquiv.toLinearIsometry.toContinuousLinearMap.adjoint =
        bergmanToHardyEquiv.symm.toLinearIsometry.toContinuousLinearMap :=
      ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by
        change ⟪bergmanToHardyEquiv.symm x, y⟫_ℂ = ⟪x, bergmanToHardyEquiv y⟫_ℂ
        rw [← bergmanToHardyEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]).symm
    change (szegoToBergmanInclusion ∘L
      bergmanToHardyEquiv.toLinearIsometry.toContinuousLinearMap).adjoint = S
    rw [ContinuousLinearMap.adjoint_comp, hadj_A]
    exact bergmanToHardyEquiv_symm_comp_adjoint_szegoToBergmanInclusion
  rw [ContinuousLinearMap.eq_posSqrt_iff hL_pos]
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ⟨fun x y ↦ by change ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ; rw [← ContinuousLinearMap.adjoint_inner_left,
      hS_sa], fun f ↦ ?_⟩, ?_⟩
  · have hrepr_S : ∀ n : ℕ, ⟪bergmanMonomialBasis n, S f⟫_ℂ =
        ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) * ⟪bergmanMonomialBasis n, f⟫_ℂ := fun n ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, hS_sa, hS_basis n, inner_smul_left,
        ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    have hinner := lp.hasSum_inner (𝕜 := ℂ)
      (bergmanMonomialBasis.repr (S f)) (bergmanMonomialBasis.repr f)
    rw [bergmanMonomialBasis.repr.inner_map_map] at hinner
    have hre := (Complex.reCLM.hasSum hinner).congr_fun fun n ↦ by
      change (Real.sqrt (1 + (n : ℝ)))⁻¹ * ‖⟪bergmanMonomialBasis n, f⟫_ℂ‖ ^ 2 =
        (⟪(bergmanMonomialBasis.repr (S f)) n, (bergmanMonomialBasis.repr f) n⟫_ℂ).re
      rw [bergmanMonomialBasis.repr_apply_apply, bergmanMonomialBasis.repr_apply_apply,
        hrepr_S n, RCLike.inner_apply, map_mul, ← Complex.ofReal_inv, Complex.conj_ofReal]
      have hc : ⟪bergmanMonomialBasis n, f⟫_ℂ *
          (((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℝ) * conj ⟪bergmanMonomialBasis n, f⟫_ℂ) =
          (((Real.sqrt (1 + (n : ℝ)))⁻¹ * ‖⟪bergmanMonomialBasis n, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        calc _ = (((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℝ) : ℂ) *
              (⟪bergmanMonomialBasis n, f⟫_ℂ * conj ⟪bergmanMonomialBasis n, f⟫_ℂ) := by ring
          _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [hc, Complex.ofReal_re]
    change 0 ≤ Complex.reCLM ⟪S f, f⟫_ℂ
    rw [← hre.tsum_eq]; exact tsum_nonneg fun n ↦ by positivity
  · refine clm_eq_of_forall_bergmanMonomialBasis fun n ↦ ?_
    change S (S (bergmanMonomialBasis n)) = bergmanLoewnerOperator (bergmanMonomialBasis n)
    have hsq : ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) * ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) =
        ((1 + (n : ℝ))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity), Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hS_basis n, map_smul, hS_basis n, smul_smul, hsq,
      bergmanLoewnerOperator_bergmanMonomialBasis]

end SzegoBergmanIsometry

/-! ### 3. Upper-half-plane Cayley Szegő kernel and entire Bargmann–Fock kernel -/

section UpperHalfPlaneAndBargmann

/-- Open upper half-plane `ℂ_+ = {z ∈ ℂ : 0 < z.im}`. -/
def upperHalfPlane : Set ℂ := {z : ℂ | 0 < z.im}
/-- Definitional unfolding of `upperHalfPlane`. -/
theorem upperHalfPlane_def : upperHalfPlane = {z : ℂ | 0 < z.im} := by rfl

/-- `upperHalfPlane` is an open subset of `ℂ`. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

/-- Membership in `upperHalfPlane` is equivalent to `0 < z.im`. -/
@[simp, grind =] theorem mem_upperHalfPlane_iff {z : ℂ} : z ∈ upperHalfPlane ↔ 0 < z.im := Iff.rfl

/-- For `z : upperHalfPlane`, `z + I ≠ 0`. -/
theorem add_I_ne_zero_upperHalfPlane (z : upperHalfPlane) : z.1 + I ≠ 0 :=
  TauCeti.add_I_ne_zero_of_im_nonneg z.2.le

/-- For `z, w : upperHalfPlane`, `conj w - z ≠ 0`. -/
theorem conj_sub_ne_zero_upperHalfPlane (z w : upperHalfPlane) : conj w.1 - z.1 ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
  have hz : 0 < z.1.im := z.2
  have hw : 0 < w.1.im := w.2
  linarith

/-- Canonical Cayley bijection `z ↦ (z - i) / (z + i)` from `upperHalfPlane` onto `unitDisk`. -/
def cayleyDiskEquiv : upperHalfPlane ≃ unitDisk where
  toFun z := ⟨(z.1 - I) / (z.1 + I), mem_unitDisk_iff.mpr
    ((TauCeti.norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_upperHalfPlane z)).mpr z.2)⟩
  invFun w := ⟨I * (1 + w.1) / (1 - w.1),
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
      (mem_ball_zero_iff.mpr (norm_coe_unitDisk_lt_one w))⟩
  left_inv z := Subtype.ext
    (TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_upperHalfPlane z))
  right_inv w := Subtype.ext <| by
    obtain ⟨z, hz, hzw⟩ := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.surjOn
      (mem_ball_zero_iff.mpr (norm_coe_unitDisk_lt_one w))
    have hzw' : (z - I) / (z + I) = w.1 := hzw
    have hinv : I * (1 + w.1) / (1 - w.1) = z := by
      rw [← hzw']
      exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz))
    exact (congrArg (fun u : ℂ ↦ (u - I) / (u + I)) hinv).trans hzw'

/-- Underlying complex formula for `cayleyDiskEquiv`. -/
@[simp, grind =] theorem cayleyDiskEquiv_apply_coe (z : upperHalfPlane) :
    (cayleyDiskEquiv z : ℂ) = (z.1 - I) / (z.1 + I) := by rfl

/-- Underlying complex formula for `cayleyDiskEquiv.symm`. -/
@[simp, grind =] theorem cayleyDiskEquiv_symm_apply_coe (w : unitDisk) :
    (cayleyDiskEquiv.symm w : ℂ) = I * (1 + w.1) / (1 - w.1) := by rfl

/-- **Upper-half-plane Szegő reproducing kernel** `K(z, w) = (2 i (\overline{w} - z))⁻¹`. -/
def upperHalfPlaneKernel (z w : upperHalfPlane) : ℂ := (2 * I * (conj w.1 - z.1))⁻¹
/-- Definitional unfolding of `upperHalfPlaneKernel`. -/
theorem upperHalfPlaneKernel_def (z w : upperHalfPlane) :
    upperHalfPlaneKernel z w = (2 * I * (conj w.1 - z.1))⁻¹ := by rfl
/-- Evaluation formula for `upperHalfPlaneKernel`. -/
@[simp, grind =] theorem upperHalfPlaneKernel_apply (z w : upperHalfPlane) :
    upperHalfPlaneKernel z w = (2 * I * (conj w.1 - z.1))⁻¹ := by rfl

/-- **Cayley-transform factorization of `upperHalfPlaneKernel`**. -/
theorem upperHalfPlaneKernel_eq_cayley_szegoKernel (z w : upperHalfPlane) :
    upperHalfPlaneKernel z w = (z.1 + I)⁻¹ * conj ((w.1 + I)⁻¹) *
        szegoKernel (cayleyDiskEquiv z) (cayleyDiskEquiv w) := by
  have hz : z.1 + I ≠ 0 := add_I_ne_zero_upperHalfPlane z
  have hcw : conj (w.1 + I) = conj w.1 - I := by rw [map_add, Complex.conj_I, ← sub_eq_add_neg]
  have hw : conj w.1 - I ≠ 0 := by
    rw [← hcw]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (add_I_ne_zero_upperHalfPlane w)
  have hdiff : conj w.1 - z.1 ≠ 0 := conj_sub_ne_zero_upperHalfPlane z w
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [upperHalfPlaneKernel_apply, szegoKernel_apply, cayleyDiskEquiv_apply_coe,
    cayleyDiskEquiv_apply_coe, map_inv₀, map_div₀, hcw]
  simp only [map_sub, Complex.conj_I, sub_neg_eq_add]
  have h1 : 1 - (conj w.1 + I) / (conj w.1 - I) * ((z.1 - I) / (z.1 + I)) =
      2 * I * (conj w.1 - z.1) / ((conj w.1 - I) * (z.1 + I)) := by field_simp [hz, hw]; ring
  rw [h1]; field_simp [hz, hw, hdiff, h2I]

/-- Rational Parseval basis functions `Φ_n(z) = (z + i)⁻¹ ((z - i) / (z + i))^n`. -/
def upperHalfPlaneFrameFun (n : ℕ) (z : ℂ) : ℂ := (z + I)⁻¹ * ((z - I) / (z + I)) ^ n
/-- Definitional unfolding of `upperHalfPlaneFrameFun`. -/
theorem upperHalfPlaneFrameFun_def (n : ℕ) (z : ℂ) :
    upperHalfPlaneFrameFun n z = (z + I)⁻¹ * ((z - I) / (z + I)) ^ n := by rfl

/-- Series expansion of `upperHalfPlaneKernel` in terms of `upperHalfPlaneFrameFun`. -/
theorem hasSum_upperHalfPlaneKernel (z w : upperHalfPlane) :
    HasSum (fun n : ℕ ↦ upperHalfPlaneFrameFun n z.1 * conj (upperHalfPlaneFrameFun n w.1))
      (upperHalfPlaneKernel z w) := by
  rw [upperHalfPlaneKernel_eq_cayley_szegoKernel]
  refine ((hasSum_szegoKernel (cayleyDiskEquiv z) (cayleyDiskEquiv w)).mul_left
    ((z.1 + I)⁻¹ * conj ((w.1 + I)⁻¹))).congr_fun fun n ↦ ?_
  simp only [upperHalfPlaneFrameFun_def, cayleyDiskEquiv_apply_coe, map_mul, map_pow]; ring

/-- `upperHalfPlaneKernel` is positive definite on `upperHalfPlane`. -/
theorem isPosDefKernel_upperHalfPlaneKernel : IsPosDefKernel upperHalfPlaneKernel :=
  isPosDefKernel_of_hasSum_mul_conj
    (F := fun n (z : upperHalfPlane) ↦ upperHalfPlaneFrameFun n z.1) hasSum_upperHalfPlaneKernel

/-- **Analyticity of `upperHalfPlaneKernel`** on `upperHalfPlane`. -/
theorem isAnalyticKernel1D_upperHalfPlaneKernel : IsAnalyticKernel1D upperHalfPlaneKernel := by
  refine isAnalyticKernel1D_of_hasSum_analyticOnNhd_continuous_diag isOpen_upperHalfPlane
    (Φ := upperHalfPlaneFrameFun) (fun n ↦ ?_) hasSum_upperHalfPlaneKernel ?_
  · have hadd : DifferentiableOn ℂ (fun z : ℂ ↦ z + I) upperHalfPlane :=
      differentiableOn_id.add (differentiableOn_const I)
    have hne : ∀ z ∈ upperHalfPlane, z + I ≠ 0 := fun z hz ↦ add_I_ne_zero_upperHalfPlane ⟨z, hz⟩
    exact ((hadd.inv hne).mul
      (((differentiableOn_id.sub (differentiableOn_const I)).div hadd hne).pow n)).analyticOnNhd
      isOpen_upperHalfPlane
  · have hdiag : (fun z : upperHalfPlane ↦ (upperHalfPlaneKernel z z).re) =
        fun z : upperHalfPlane ↦ (4 * z.1.im)⁻¹ := funext fun z ↦ by
      have hsub : conj z.1 - z.1 = -2 * I * (z.1.im : ℂ) := by apply Complex.ext <;> simp; ring
      have hprod : 2 * I * (-2 * I * (z.1.im : ℂ)) = ((4 * z.1.im : ℝ) : ℂ) := by
        calc 2 * I * (-2 * I * (z.1.im : ℂ)) = -4 * I ^ 2 * (z.1.im : ℂ) := by ring
          _ = 4 * (z.1.im : ℂ) := by rw [Complex.I_sq]; ring
          _ = ((4 * z.1.im : ℝ) : ℂ) := by push_cast; rfl
      rw [upperHalfPlaneKernel_apply, hsub, hprod, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hdiag]
    refine (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)).inv₀
      fun z ↦ ?_
    change 4 * z.1.im ≠ 0; have hz : 0 < z.1.im := z.2; positivity

/-- Negative-definite sign variant `(2 i (z - \overline{w}))⁻¹` on `upperHalfPlane`. -/
def rawUpperHalfPlaneKernel (z w : upperHalfPlane) : ℂ := (2 * I * (z.1 - conj w.1))⁻¹
/-- Definitional unfolding of `rawUpperHalfPlaneKernel`. -/
theorem rawUpperHalfPlaneKernel_def (z w : upperHalfPlane) :
    rawUpperHalfPlaneKernel z w = (2 * I * (z.1 - conj w.1))⁻¹ := by rfl
/-- Evaluation formula for `rawUpperHalfPlaneKernel`. -/
@[simp, grind =] theorem rawUpperHalfPlaneKernel_apply (z w : upperHalfPlane) :
    rawUpperHalfPlaneKernel z w = (2 * I * (z.1 - conj w.1))⁻¹ := by rfl

/-- **Counterexample to positive definiteness of `(2 i (z - \overline{w}))⁻¹`** at `z₀ = i`. -/
theorem not_isPosDefKernel_rawUpperHalfPlaneKernel : let z₀ : upperHalfPlane := ⟨I, by simp⟩
    rawUpperHalfPlaneKernel z₀ z₀ = -(1 / 4 : ℂ) ∧ ¬ IsPosDefKernel rawUpperHalfPlaneKernel := by
  intro z₀
  have hval : rawUpperHalfPlaneKernel z₀ z₀ = -(1 / 4 : ℂ) := by
    change (2 * I * (I - conj I))⁻¹ = -(1 / 4 : ℂ)
    have h4 : 2 * I * (I - conj I) = (-4 : ℂ) := by
      rw [Complex.conj_I, sub_neg_eq_add]
      calc 2 * I * (I + I) = 4 * I ^ 2 := by ring
        _ = -4 := by rw [Complex.I_sq]; ring
    rw [h4]; norm_num
  refine ⟨hval, fun hpsd ↦ ?_⟩
  have hdiag := hpsd.re_diag_nonneg z₀; rw [hval] at hdiag; norm_num at hdiag

/-- **Entire Bargmann–Fock reproducing kernel** `K(z, w) = exp (z * conj w)` on `ℂ`. -/
def bargmannEntireKernel (z w : ℂ) : ℂ := Complex.exp (z * conj w)
/-- Definitional unfolding of `bargmannEntireKernel`. -/
theorem bargmannEntireKernel_def (z w : ℂ) :
    bargmannEntireKernel z w = Complex.exp (z * conj w) := by rfl
/-- Evaluation formula for `bargmannEntireKernel`. -/
@[simp, grind =] theorem bargmannEntireKernel_apply (z w : ℂ) :
    bargmannEntireKernel z w = Complex.exp (z * conj w) := by rfl

/-- Exponential Taylor expansion `exp (z * conj w) = ∑_{n=0}^∞ z^n \overline{w}^n / n!`. -/
theorem hasSum_bargmannEntireKernel (z w : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n * conj w ^ n / (Nat.factorial n : ℂ)) (bargmannEntireKernel z w) := by
  rw [bargmannEntireKernel_apply, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) (z * conj w)).hasSum.congr_fun fun _ ↦ by
    rw [mul_pow]

/-- Orthonormal-monomial Parseval series expansion of `bargmannEntireKernel`. -/
theorem hasSum_monomial_bargmannEntireKernel (z w : ℂ) : HasSum (fun n : ℕ ↦
        (z ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) *
          conj (w ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ))) (bargmannEntireKernel z w) :=
  (hasSum_bargmannEntireKernel z w).congr_fun fun n ↦ by
    have hsq : ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) *
        ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) = (Nat.factorial n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n.factorial),
        Complex.ofReal_natCast]
    rw [map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm, hsq]

/-- `bargmannEntireKernel` is positive definite on `ℂ`. -/
theorem isPosDefKernel_bargmannEntireKernel : IsPosDefKernel bargmannEntireKernel :=
  isPosDefKernel_of_hasSum_mul_conj hasSum_monomial_bargmannEntireKernel

/-- `bargmannEntireKernel` restricted to `Set.univ : Set ℂ` satisfies `IsAnalyticKernel1D`. -/
theorem isAnalyticKernel1D_bargmannEntireKernel :
    IsAnalyticKernel1D (Ω := Set.univ) (fun z w ↦ bargmannEntireKernel z.1 w.1) := by
  refine isAnalyticKernel1D_of_hasSum_analyticOnNhd_continuous_diag isOpen_univ
    (Φ := fun (n : ℕ) (z : ℂ) ↦ z ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ))
    (fun n ↦ ((differentiable_id.pow n).div_const _).differentiableOn.analyticOnNhd isOpen_univ)
    (fun z w ↦ hasSum_monomial_bargmannEntireKernel z.1 w.1) ?_
  have hdiag : (fun z : (Set.univ : Set ℂ) ↦ (bargmannEntireKernel z.1 z.1).re) =
      fun z : (Set.univ : Set ℂ) ↦ Real.exp (‖z.1‖ ^ 2) := funext fun z ↦ by
    rw [bargmannEntireKernel_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hdiag]; exact Real.continuous_exp.comp ((continuous_norm.comp continuous_subtype_val).pow 2)

/-- `scalarKernel (Complex.BargmannFockSpace (1 : ℝ))` agrees with `bargmannEntireKernel`. -/
theorem scalarKernel_bargmannFockSpace_one (z w : ℂ) :
    scalarKernel (Complex.BargmannFockSpace (1 : ℝ)) z w = bargmannEntireKernel z w := by
  rw [← inner_scalarKerFun_scalarKerFun, scalarKerFun_def, scalarKerFun_def,
    ← Complex.fockKernel_eq_kerFun, ← Complex.fockKernel_eq_kerFun, Complex.inner_fockKernel,
    Complex.ofReal_one, one_mul, bargmannEntireKernel_apply]

/-- **Canonical unitary equivalence** between `KernelRKHS bargmannEntireKernel ...` and
`Complex.BargmannFockSpace (1 : ℝ)`. -/ def bargmannEntireRKHSEquiv :
    KernelRKHS bargmannEntireKernel isPosDefKernel_bargmannEntireKernel ≃ₗᵢ[ℂ]
      Complex.BargmannFockSpace (1 : ℝ) :=
  (rkhsEquivKernelRKHS (H := Complex.BargmannFockSpace (1 : ℝ)) bargmannEntireKernel
    isPosDefKernel_bargmannEntireKernel scalarKernel_bargmannFockSpace_one).symm

/-- `bargmannEntireRKHSEquiv` preserves pointwise evaluation at every `z : ℂ`. -/
@[simp, grind =] theorem bargmannEntireRKHSEquiv_apply_eval
    (f : KernelRKHS bargmannEntireKernel isPosDefKernel_bargmannEntireKernel) (z : ℂ) :
    bargmannEntireRKHSEquiv f z = f z :=
  rkhsEquivKernelRKHS_symm_apply_eval (H := Complex.BargmannFockSpace (1 : ℝ))
    bargmannEntireKernel isPosDefKernel_bargmannEntireKernel scalarKernel_bargmannFockSpace_one f z

/-- `bargmannEntireRKHSEquiv.symm` preserves pointwise evaluation at every `z : ℂ`. -/
@[simp, grind =] theorem bargmannEntireRKHSEquiv_symm_apply_eval
    (g : Complex.BargmannFockSpace (1 : ℝ)) (z : ℂ) :
    bargmannEntireRKHSEquiv.symm g z = g z := by simp [bargmannEntireRKHSEquiv]

/-- Every element of `KernelRKHS bargmannEntireKernel ...` is an entire function on `ℂ`. -/
theorem differentiable_bargmannEntireRKHS
    (f : KernelRKHS bargmannEntireKernel isPosDefKernel_bargmannEntireKernel) :
    Differentiable ℂ (⇑f) := by
  have heq : (⇑f : ℂ → ℂ) = ⇑(bargmannEntireRKHSEquiv f) :=
    funext fun z ↦ (bargmannEntireRKHSEquiv_apply_eval f z).symm
  rw [heq]; exact (bargmannEntireRKHSEquiv f).differentiable

/-- **Exact Gaussian $L^2$-norm identity for `bargmannEntireKernel`**: `‖f‖^2 = ∫ z : ℂ, (1 / π)
* Real.exp (-‖z‖^2) * ‖f z‖^2`. -/ theorem norm_bargmannEntireRKHS_sq_eq_integral
    (f : KernelRKHS bargmannEntireKernel isPosDefKernel_bargmannEntireKernel) :
    ‖f‖ ^ 2 = ∫ z : ℂ, (1 / Real.pi) * Real.exp (-‖z‖ ^ 2) * ‖f z‖ ^ 2 := by
  rw [← bargmannEntireRKHSEquiv.norm_map f, (bargmannEntireRKHSEquiv f).norm_sq_eq_integral,
    Complex.integral_gaussianPlanarMeasure zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [bargmannEntireRKHSEquiv_apply_eval, smul_eq_mul, neg_one_mul]

/-- **Counterexample to the half-Gaussian exponent `exp (-|z|^2 / 2)` for `exp (z * conj w)`**:
`F(z) = exp ((3 / 8) * z^2)` belongs to `KernelRKHS bargmannEntireKernel ...`, yet `|F(z)|^2 exp
(-|z|^2 / 2)` is not integrable with respect to planar Lebesgue measure on `ℂ`. -/
theorem exists_bargmannEntireRKHS_not_integrable_half_gaussian :
    ∃ f : KernelRKHS bargmannEntireKernel isPosDefKernel_bargmannEntireKernel,
      (∀ z : ℂ, f z = Complex.exp ((3 / 8 : ℂ) * z ^ 2)) ∧
        ¬ Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / 2)) MeasureTheory.volume := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp ((3 / 8 : ℂ) * z ^ 2)
  have hF_diff : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hsq_re : ∀ z : ℂ, (((3 / 8 : ℂ) * z ^ 2).re) = (3 / 8) * (z.re ^ 2 - z.im ^ 2) :=
    fun z ↦ by rw [sq, Complex.mul_re, Complex.mul_re, Complex.mul_im]; norm_num; ring
  have hF_norm_sq : ∀ z : ℂ, ‖F z‖ ^ 2 = Real.exp ((3 / 4) * (z.re ^ 2 - z.im ^ 2)) := fun z ↦ by
    dsimp [F]; rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat, hsq_re z]; congr 1; ring
  have hmemLp : MemLp F 2 (Complex.gaussianPlanarMeasure (1 : ℝ)) := by
    rw [memLp_two_iff_integrable_sq_norm hF_diff.continuous.aestronglyMeasurable,
      Complex.integrable_gaussianPlanarMeasure_iff zero_le_one]
    have hint_gauss : Integrable (fun z : ℂ ↦
        ((1 / 4 : ℝ) / Real.pi) * Real.exp (-(1 / 4 : ℝ) * ‖z‖ ^ 2)) MeasureTheory.volume := by
      simpa only [pow_zero, smul_eq_mul, mul_one] using
        (Complex.integrable_gaussianPlanarMeasure_iff (α := 1 / 4) (by positivity)).mp
          (Complex.integrable_norm_pow_gaussianPlanarMeasure (α := 1 / 4) (by positivity) 0)
    refine Integrable.mono' (hint_gauss.const_mul 4) (by dsimp [F]; fun_prop)
      (ae_of_all _ fun z ↦ ?_)
    have hpos : 0 ≤ ((1 / Real.pi) * Real.exp (-1 * ‖z‖ ^ 2)) • ‖F z‖ ^ 2 := by
      rw [smul_eq_mul]; positivity
    rw [Real.norm_of_nonneg hpos, smul_eq_mul, hF_norm_sq z, mul_assoc, ← Real.exp_add]
    have hexp_le : -1 * ‖z‖ ^ 2 + (3 / 4) * (z.re ^ 2 - z.im ^ 2) ≤ -(1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.im]
    calc (1 / Real.pi) * Real.exp (-1 * ‖z‖ ^ 2 + 3 / 4 * (z.re ^ 2 - z.im ^ 2))
        ≤ (1 / Real.pi) * Real.exp (-(1 / 4 : ℝ) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = 4 * ((1 / 4 : ℝ) / Real.pi * Real.exp (-(1 / 4 : ℝ) * ‖z‖ ^ 2)) := by ring
  let f := bargmannEntireRKHSEquiv.symm (Complex.BargmannFockSpace.ofEntire hF_diff hmemLp)
  have hf_eval : ∀ z : ℂ, f z = F z := fun z ↦ by
    rw [show f = _ from rfl, bargmannEntireRKHSEquiv_symm_apply_eval,
      Complex.BargmannFockSpace.ofEntire_apply]
  refine ⟨f, hf_eval, fun hint ↦ ?_⟩
  let T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hT_meas : MeasurableSet T :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ici.prod measurableSet_Icc)
  have hvolT : MeasureTheory.volume T = ∞ := by
    dsimp only [T]
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ici.prod measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp [Real.volume_Ici, Real.volume_Icc]
  have hc_pos : (0 : ℝ) < Real.exp (-(5 / 4 : ℝ)) := Real.exp_pos _
  have hconst_int : IntegrableOn (fun _ : ℂ ↦ Real.exp (-(5 / 4 : ℝ))) T MeasureTheory.volume := by
    refine hint.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hT_meas] with z ⟨_, him1, him2⟩
    simp only [Complex.measurableEquivRealProd_apply] at him1 him2
    rw [Real.norm_of_nonneg hc_pos.le, hf_eval z, hF_norm_sq z, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.re])
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with h0 | hlt
  · exact hc_pos.ne' (eNorm_eq_zero.mp h0)
  · exact hlt.ne hvolT

end UpperHalfPlaneAndBargmann

end Papers.arxiv_2501_11206

end
