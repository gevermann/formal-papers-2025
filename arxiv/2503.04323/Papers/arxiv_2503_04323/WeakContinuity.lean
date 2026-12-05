module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Papers.arxiv_2503_04323.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sequential Weak Lower Semicontinuity of the Negated Gain Functional

Sequential weak lower semicontinuity of `-𝒥` on `ProgL2 ℱ P` over countable discrete probability
spaces via convex weak lower semicontinuity, positive-atom slices, Hilbert–Schmidt Volterra
compactness, uniform `(1 / ζ)`-moment bounds, and Vitali convergence (`arXiv:2503.04323v1`).

## Main declarations

* `linQuadPenalty`, `detVolterraOp`, `omegaSliceL2`, `integral_slice_mul_eq_inner_progCondExpL2`,
  `ae_tendsto_pathL2Sq_compProgL2_distortionProcess`,
  `exists_uniformIntegrable_pathL2Sq_compProgL2_sub`,
  `isWeakSeqLowerSemicontinuous_neg_gainFunctional`,
  `neg_gainFunctional_le_liminf_of_tendsto_toWeakSpace`.

## Source correspondence

* Section 6.2, `\label{ss:wlsc}` (`Nonlinear_Impact_paper.tex`, lines 1290–1382):
  `\label{lemma_wlsc}`, `\label{strong_Gcompact}`, `\label{eq_strict_sub_for_proof}`,
  `\label{est_Vitali}`, `\label{eq:estimate_intermediate_proof_existence_countable}`,
  `\label{eq:h_Z_n_convergence}`.
-/

public section

namespace Papers.arxiv_2503_04323

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology
local notation:max "TimeI[" T "]" => Icc (0 : ℝ) T
local notation:max "μT[" T "]" => timeMeasure T
local notation:max "wkTendsto[" E ", " u_seq ", " u "]" =>
  Tendsto (fun n ↦ toWeakSpace ℝ E (u_seq n)) atTop (𝓝 (toWeakSpace ℝ E u))
local notation:max "hzComp[" ℱ ", " P ", " hh ", " hG ", " g ", " u "]" =>
  compProgL2 ℱ P hh (distortionProcess ℱ P hG g u)
local notation:max "gainF[" ℱ ", " P ", " hT ", " X₀ ", " γ ", " φ ", " ϱ ", " hG ", " hK ", "
    α ", " g ", " S_T ", " u "]" =>
  gainFunctional ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK) α g S_T u
section PrivateHelpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ} {P : Measure Ω}
private theorem ae_omega_ae_time [SFinite P] {Q : TimeI[T] × Ω → Prop}
    (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) : ∀ᵐ ω ∂P, ∀ᵐ s ∂μT[T], Q (s, ω) := by
  rw [ambMeasure_def] at hQ; exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P) (ν := μT[T])).quasiMeasurePreserving.tendsto_ae hQ)
private theorem of_ae_of_singleton_ne_zero {Q : Ω → Prop} (hQ : ∀ᵐ ω' ∂P, Q ω') {ω : Ω}
    (hω : P {ω} ≠ 0) : Q ω := by
  by_contra hnot; exact hω (measure_mono_null (singleton_subset_iff.mpr hnot) hQ)
private theorem ae_of_forall_singleton_ne_zero [Countable Ω] {Q : Ω → Prop}
    (hQ : ∀ ω, P {ω} ≠ 0 → Q ω) : ∀ᵐ ω ∂P, Q ω := by
  rw [ae_iff]; exact measure_mono_null (s := _) (t := ⋃ x : {ω : Ω // P {ω} = 0}, ({x.1} : Set Ω))
    (fun ω hnot ↦ mem_iUnion.mpr ⟨⟨ω, Classical.byContradiction fun hne ↦ hnot (hQ ω hne)⟩, rfl⟩)
    (measure_iUnion_null fun x ↦ x.2)
private theorem integral_sq_lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℝ 2 μ) : ∫ x, ((w : α → ℝ) x) ^ 2 ∂μ = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
private theorem integrable_rpow_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f dom : α → ℝ} (q : ℝ) (hf_m : AEStronglyMeasurable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hq : 0 ≤ q) (hdom : Integrable dom μ) (hle : ∀ᵐ x ∂μ, (f x) ^ q ≤ dom x) :
    Integrable (fun x ↦ (f x) ^ q) μ :=
  hdom.mono' ((continuous_id.rpow_const fun _ ↦ Or.inr hq).comp_aestronglyMeasurable hf_m)
    (hle.mono fun x hx ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn x) q)).trans_le hx)
private theorem convexOn_half_mul_norm_add_clm_sq {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ} (hq : 0 ≤ q) (c : F)
    (L : E →L[ℝ] F) : ConvexOn ℝ univ (fun x : E ↦ (q / 2) * ‖c + L x‖ ^ 2) := by
  have h1 : ConvexOn ℝ univ (fun x : E ↦ ‖c + L x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcomb : c + L (a • x + b • y) = a • (c + L x) + b • (c + L y) := by
      rw [show c + L (a • x + b • y) = (a + b) • c + (a • L x + b • L y) by
        rw [hab, one_smul, map_add, map_smul, map_smul], add_smul, smul_add, smul_add]; abel
    have htri : ‖c + L (a • x + b • y)‖ ≤ a * ‖c + L x‖ + b * ‖c + L y‖ :=
      hcomb ▸ (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2; dsimp only; simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖c + L x‖ - ‖c + L y‖))]
  simpa only [smul_eq_mul] using h1.smul (div_nonneg hq zero_le_two)
private theorem half_mul_norm_add_clm_sq_le {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {q M : ℝ} (hq : 0 ≤ q) (c : F)
    (L : E →L[ℝ] F) {x : E} (hx : ‖x‖ ≤ M) :
    (q / 2) * ‖c + L x‖ ^ 2 ≤ (q / 2) * (‖c‖ + ‖L‖ * M) ^ 2 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add le_rfl ((L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))))) 2)
    (div_nonneg hq zero_le_two)
private theorem tendsto_toWeakSpace_clm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u_seq : ℕ → E} {u : E}
    (hu : wkTendsto[E, u_seq, u]) : wkTendsto[F, fun n ↦ L (u_seq n), L u] :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ℓ ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (ℓ.comp L)
private theorem tendsto_norm_of_isCompactOperator_of_tendsto_toWeakSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : E →L[ℝ] F} (hK : IsCompactOperator K) {u_seq : ℕ → E} {u : E}
    (hu : wkTendsto[E, u_seq, u]) : Tendsto (fun n ↦ K (u_seq n)) atTop (𝓝 (K u)) :=
  TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact
    (((hK : IsCompactOperator (K : E →ₗ[ℝ] F))).isCompact_closure_image_of_bounded
      hu.isBounded_range_of_toWeakSpace)
    (Eventually.of_forall fun n ↦ subset_closure ⟨u_seq n, mem_range_self n, rfl⟩)
    (tendsto_toWeakSpace_clm K hu)
private theorem rpow_le_one_add_rpow {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    x ^ p ≤ 1 + x ^ q := (le_or_gt x 1).elim
  (fun hle ↦ by linarith [Real.rpow_le_rpow hx hle hp, Real.one_rpow p, Real.rpow_nonneg hx q])
  (fun hgt ↦ by linarith [Real.rpow_le_rpow_of_exponent_le hgt.le hpq])
private theorem rpow_mul_add3_le {x K a b c p : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p) (hle : x ≤ K * (a + b + c)) :
    x ^ p ≤ (3 * K) ^ p * (a ^ p + b ^ p + c ^ p) := by
  let M := max a (max b c); have hM : x ≤ (3 * K) * M := hle.trans (by
    have := le_max_left a (max b c); have := (le_max_left b c).trans (le_max_right a _)
    have := (le_max_right b c).trans (le_max_right a _); nlinarith)
  have hMp : M ^ p ≤ a ^ p + b ^ p + c ^ p := by
    have := Real.rpow_nonneg ha p; have := Real.rpow_nonneg hb p; have := Real.rpow_nonneg hc p
    dsimp only [M]; rcases max_cases a (max b c) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith
    · rw [h]; rcases max_cases b c with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> linarith
  exact (Real.rpow_le_rpow hx hM hp).trans ((Real.mul_rpow (by positivity)
    (ha.trans (le_max_left _ _))).trans_le (mul_le_mul_of_nonneg_left hMp (by positivity)))
end PrivateHelpers
section LinearQuadraticWLSC
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ} (ℱ : Filtration TimeI[T] mΩ) (P : Measure Ω)
/-- Linear-quadratic plus constant risk part of `-𝒥(u)`. -/
noncomputable def linQuadPenalty [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ) (α : ProgL2 ℱ P)
    (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) : ℝ := -⟪α, u⟫_ℝ + (γ / 2) * ‖u‖ ^ 2 +
  (φ / 2) * ‖inventoryProcess ℱ P X₀ u‖ ^ 2 + (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ u‖ ^ 2 -
  X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P
theorem linQuadPenalty_def [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ) (α : ProgL2 ℱ P)
    (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) : linQuadPenalty ℱ P hT X₀ γ φ ϱ α S_T u = -⟪α, u⟫_ℝ +
      (γ / 2) * ‖u‖ ^ 2 + (φ / 2) * ‖inventoryProcess ℱ P X₀ u‖ ^ 2 +
      (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ u‖ ^ 2 - X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P := by rfl
/-- Decomposition of `-𝒥(u)` into `linQuadPenalty` plus `⟪h(Z^u), u⟫_ℝ`. -/
theorem neg_gainFunctional_eq_linQuadPenalty_add [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    -gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u =
      linQuadPenalty ℱ P hT X₀ γ φ ϱ α S_T u + ⟪hzComp[ℱ, P, hh, hG, g, u], u⟫_ℝ := by
  rw [gainFunctional_def, linQuadPenalty_def]; ring
/-- For `0 ≤ γ`, `0 ≤ φ`, `0 ≤ ϱ`, `linQuadPenalty` is convex on `ProgL2 ℱ P`. -/
theorem convexOn_linQuadPenalty [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 ≤ γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) (α : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    ConvexOn ℝ univ (linQuadPenalty ℱ P hT X₀ γ φ ϱ α S_T) := by
  have h1 : ConvexOn ℝ univ (fun u : ProgL2 ℱ P ↦ -⟪α, u⟫_ℝ) :=
    (-(innerSL ℝ α : ProgL2 ℱ P →ₗ[ℝ] ℝ)).convexOn convex_univ
  have h2 : ConvexOn ℝ univ (fun u : ProgL2 ℱ P ↦ (γ / 2) * ‖u‖ ^ 2) := by
    simpa using convexOn_half_mul_norm_add_clm_sq hγ (0 : ProgL2 ℱ P) (.id ℝ _)
  convert (((h1.add h2).add (convexOn_half_mul_norm_add_clm_sq hφ (constProgL2 ℱ P X₀)
    (intOp ℱ P))).add (convexOn_half_mul_norm_add_clm_sq hϱ (Lp.const 2 P X₀)
      (inventoryChangeAt ℱ P ⟨T, ⟨hT, le_rfl⟩⟩))).add
    (convexOn_const (-(X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P)) convex_univ) using 1
  ext u; rw [linQuadPenalty_def, inventoryProcess_def, terminalInventory_def, inventoryAt_def]
  dsimp only [Pi.add_apply]; ring
/-- Norm continuity of `linQuadPenalty` on `ProgL2 ℱ P`. -/
theorem continuous_linQuadPenalty [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    (α : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) : Continuous (linQuadPenalty ℱ P hT X₀ γ φ ϱ α S_T) := by
  change Continuous fun u ↦ linQuadPenalty ℱ P hT X₀ γ φ ϱ α S_T u
  simp_rw [linQuadPenalty_def, inventoryProcess_def, terminalInventory_def, inventoryAt_def]
  exact (((((innerSL ℝ α).continuous.neg.add (continuous_const.mul (continuous_norm.pow 2))).add
    (continuous_const.mul ((continuous_const.add (intOp ℱ P).continuous).norm.pow 2))).add
    (continuous_const.mul ((continuous_const.add
      (inventoryChangeAt ℱ P ⟨T, ⟨hT, le_rfl⟩⟩).continuous).norm.pow 2))).sub continuous_const)
/-- Sequential weak lower semicontinuity of `linQuadPenalty` on `ProgL2 ℱ P`. -/
theorem isWeakSeqLowerSemicontinuous_linQuadPenalty [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ : ℝ)
    {γ φ ϱ : ℝ} (hγ : 0 ≤ γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) (α : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : ProgL2 ℱ P ↦ (linQuadPenalty ℱ P hT X₀ γ φ ϱ α S_T u : EReal)) :=
  TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
    (convexOn_linQuadPenalty ℱ P hT X₀ hγ hφ hϱ α S_T).isWeakSeqLowerSemicontinuousOn_coe
      isClosed_univ ((continuous_linQuadPenalty ℱ P hT X₀ γ φ ϱ α
        S_T).lowerSemicontinuous.lowerSemicontinuousOn univ)
end LinearQuadraticWLSC
/-- Every weakly convergent sequence in `ProgL2 ℱ P` is norm-bounded (`sup_n ‖u_seq n‖ < ∞`). -/
theorem exists_norm_le_of_tendsto_toWeakSpace {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    {ℱ : Filtration TimeI[T] mΩ} {P : Measure Ω} {u_seq : ℕ → ProgL2 ℱ P} {u : ProgL2 ℱ P}
    (hu : wkTendsto[ProgL2 ℱ P, u_seq, u]) :
    IsBounded (range u_seq) ∧ ∃ M ≥ 0, ∀ n, ‖u_seq n‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  exact ⟨hu.isBounded_range_of_toWeakSpace, max M₀ 0, le_max_right _ _,
    fun n ↦ (hM₀ _ (mem_range_self n)).trans (le_max_left _ _)⟩
section CountableSliceAndVolterraCompact
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℝ}
private theorem measurableSingletonClass_iff_eq_top [Countable Ω] :
    MeasurableSingletonClass Ω ↔ mΩ = ⊤ :=
  ⟨fun h ↦ by ext s; exact ⟨fun _ ↦ trivial, fun _ ↦ @Set.Countable.measurableSet Ω mΩ h s
    (to_countable s)⟩, fun hm ↦ ⟨fun _ ↦ hm ▸ trivial⟩⟩
private noncomputable abbrev sliceFn {ℱ : Filtration TimeI[T] mΩ} {P : Measure Ω}
    (v : ProgL2 ℱ P) (ω : Ω) (t : TimeI[T]) : ℝ := (v : TimeI[T] × Ω → ℝ) (t, ω)
private theorem memLp_indOmegaTime [MeasurableSingletonClass Ω] (T : ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (ω : Ω) (ψ : Lp ℝ 2 μT[T]) : MemLp (fun p : TimeI[T] × Ω ↦
      (ψ : TimeI[T] → ℝ) p.1 * ({ω} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) p.2)
      2 (ambMeasure T P) := by
  rw [ambMeasure_def]; exact (Lp.memLp ψ).mul_prod
    ((memLp_const (μ := P) (1 : ℝ)).indicator (measurableSet_singleton ω).nullMeasurableSet)
/-- Ambient `L²(dt ⊗ P)` tensor test function `(t, ω') ↦ 1_{ω}(ω') ψ(t)`. -/
noncomputable def indOmegaTimeL2 [MeasurableSingletonClass Ω] (T : ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (ω : Ω) (ψ : Lp ℝ 2 μT[T]) : Lp ℝ 2 (ambMeasure T P) :=
  (memLp_indOmegaTime T P ω ψ).toLp _
private noncomputable def detVolterraRaw (T : ℝ) (G : ℝ → ℝ → ℝ) (p : TimeI[T] × TimeI[T]) : ℝ :=
  if p.2.1 ≤ p.1.1 then G p.1.1 p.2.1 else 0
private theorem memLp_detVolterraRaw {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    MemLp (detVolterraRaw T G) 2 (μT[T].prod μT[T]) ∧
      ∫ p, (detVolterraRaw T G p) ^ 2 ∂(μT[T].prod μT[T]) ≤ max T 0 * max (kernelConst T G) 0 := by
  have hm : Measurable (detVolterraRaw T G) := Measurable.ite (measurableSet_le
    (measurable_subtype_coe.comp measurable_snd) (measurable_subtype_coe.comp measurable_fst))
    (((isAdmissibleKernel_iff T G).mp hG).1) measurable_const
  have hslice : ∀ t : TimeI[T], Integrable (fun s ↦ (detVolterraRaw T G (t, s)) ^ 2) μT[T] ∧
      (∫ s, (detVolterraRaw T G (t, s)) ^ 2 ∂μT[T]) ≤ max (kernelConst T G) 0 := fun t ↦ by
    have hind : (fun s : TimeI[T] ↦ (detVolterraRaw T G (t, s)) ^ 2) =
        fun s ↦ (Icc (0 : ℝ) t.1).indicator (fun r ↦ |G t.1 r| ^ 2) s.1 := by
      ext s; by_cases hs : s.1 ≤ t.1 <;> simp [detVolterraRaw, hs, s.2.1, sq_abs]
    refine ⟨by rw [hind, integrable_timeMeasure_iff]; exact ((integrableOn_kernel_sq hG
      t.2).integrable_indicator measurableSet_Icc).integrableOn, ?_⟩
    rw [hind, integral_timeMeasure, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc_right t.2.2)]
    exact (setIntegral_sq_le_kernelConst hG t.2).trans (le_max_left _ _)
  have hint_prod : Integrable (fun p ↦ (detVolterraRaw T G p) ^ 2) (μT[T].prod μT[T]) :=
    (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr ⟨Eventually.of_forall
      fun t ↦ (hslice t).1, (integrable_const (max (kernelConst T G) 0)).mono'
        ((hm.pow_const 2).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hslice t).2)⟩
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hint_prod, ?_⟩
  rw [integral_prod _ hint_prod]; refine (integral_mono hint_prod.integral_prod_left
    (integrable_const _) fun t ↦ (hslice t).2).trans ?_
  rw [integral_const, smul_eq_mul]; by_cases hT : 0 ≤ T
  · rw [timeMeasure_univ hT]; exact mul_le_mul_of_nonneg_right (le_max_left T 0) (le_max_right _ _)
  · rw [timeMeasure_eq_zero_of_nonpos (le_of_not_ge hT), measureReal_def, FunLike.coe_zero,
      Pi.zero_apply, ENNReal.toReal_zero, zero_mul]; positivity
/-- Square-integrable causal kernel `(t, s) ↦ 1_{s ≤ t} G(t, s)` on `[0, T]²`. -/
noncomputable def detVolterraKernelL2 {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    Lp ℝ 2 (μT[T].prod μT[T]) := (memLp_detVolterraRaw hG).1.toLp (detVolterraRaw T G)
private theorem detVolterraKernelL2_coeFn {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    (detVolterraKernelL2 hG : TimeI[T] × TimeI[T] → ℝ) =ᵐ[μT[T].prod μT[T]] detVolterraRaw T G :=
  (memLp_detVolterraRaw hG).1.coeFn_toLp
/-- Squared `L²([0, T]²)` norm bound `‖detVolterraKernelL2 hG‖² ≤ T C_G` for `0 ≤ T`. -/
theorem norm_detVolterraKernelL2_sq_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    ‖detVolterraKernelL2 hG‖ ^ 2 ≤ T * kernelConst T G := by
  rw [← integral_sq_lp_two, show ∫ p, ((detVolterraKernelL2 hG : _ → ℝ) p) ^ 2
      ∂(μT[T].prod μT[T]) = ∫ p, (detVolterraRaw T G p) ^ 2 ∂(μT[T].prod μT[T]) from
    integral_congr_ae ((detVolterraKernelL2_coeFn hG).mono fun _ hp ↦ by dsimp only; rw [hp])]
  exact (memLp_detVolterraRaw hG).2.trans_eq
    (by rw [max_eq_left hT, max_eq_left (kernelConst_nonneg hT hG)])
/-- Deterministic Volterra integral operator on `Lp ℝ 2 (timeMeasure T)`. -/
noncomputable def detVolterraOp {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    Lp ℝ 2 μT[T] →L[ℝ] Lp ℝ 2 μT[T] := hilbertSchmidtIntegralCLM (detVolterraKernelL2 hG)
/-- Parseval / Hilbert–Schmidt energy bound `∑_i ‖detVolterraOp hG (b i)‖² ≤ T C_G`. -/
theorem hilbertSchmidtEnergy_detVolterraOp_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μT[T])) :
    (detVolterraOp hG).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (T * kernelConst T G) :=
  (hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_le b (detVolterraKernelL2 hG)).trans
    (ENNReal.ofReal_le_ofReal (norm_detVolterraKernelL2_sq_le hT hG))
/-- The deterministic Volterra operator `detVolterraOp hG` is a compact operator. -/
theorem isCompactOperator_detVolterraOp {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    IsCompactOperator (detVolterraOp hG) := isCompactOperator_hilbertSchmidtIntegralCLM _
variable (ℱ : Filtration TimeI[T] mΩ) (P : Measure Ω)
private theorem memLp_omegaSlice [MeasurableSingletonClass Ω] [IsFiniteMeasure P] (ω : Ω)
    (hω : P {ω} ≠ 0) (v : ProgL2 ℱ P) :
    MemLp (sliceFn v ω) 2 μT[T] ∧ pathL2Sq v ω ≤ (P.real {ω})⁻¹ * ‖v‖ ^ 2 := by
  have haesm := (((measurable_progRep v).comp (measurable_id.prodMk
    (measurable_const (a := ω)))).aestronglyMeasurable).congr
    (of_ae_of_singleton_ne_zero (ae_omega_ae_time (progRep_ae_eq v)) hω)
  have hset : P.real {ω} * pathL2Sq v ω ≤ ‖v‖ ^ 2 := by
    rw [show P.real {ω} * pathL2Sq v ω = ∫ ω' in ({ω} : Set Ω), pathL2Sq v ω' ∂P by
      rw [setIntegral_congr_fun (measurableSet_singleton ω) fun _ hx ↦
        congrArg _ (mem_singleton_iff.mp hx), setIntegral_const, smul_eq_mul]]
    exact (setIntegral_le_integral (integrable_pathL2Sq v)
      (Eventually.of_forall (pathL2Sq_nonneg v))).trans_eq (integral_pathL2Sq_eq_norm_sq v)
  exact ⟨(memLp_two_iff_integrable_sq haesm).mpr
    (of_ae_of_singleton_ne_zero (ae_integrable_time_sq v) hω), div_eq_inv_mul (‖v‖ ^ 2) _ ▸
    (le_div_iff₀' (ENNReal.toReal_pos hω (measure_ne_top P {ω}))).mpr hset⟩
/-- Continuous linear slice operator `u ↦ u(·, ω)` into `Lp ℝ 2` when `P {ω} ≠ 0`. -/
noncomputable def omegaSliceL2 [MeasurableSingletonClass Ω] [IsFiniteMeasure P] (ω : Ω)
    (hω : P {ω} ≠ 0) : ProgL2 ℱ P →L[ℝ] Lp ℝ 2 μT[T] :=
  let m := memLp_omegaSlice ℱ P ω hω
  LinearMap.mkContinuous
    { toFun := fun v ↦ (m v).1.toLp (sliceFn v ω)
      map_add' := fun u v ↦ ((m (u + v)).1.toLp_congr ((m u).1.add (m v).1)
        (of_ae_of_singleton_ne_zero (ae_omega_ae_time (Lp.coeFn_add u.1 v.1)) hω)).trans
        ((m u).1.toLp_add (m v).1)
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]; exact ((m (c • u)).1.toLp_congr ((m u).1.const_smul c)
          (of_ae_of_singleton_ne_zero (ae_omega_ae_time (Lp.coeFn_smul c u.1)) hω)).trans
          ((m u).1.toLp_const_smul c) }
    ((Real.sqrt (P.real {ω}))⁻¹) (fun v ↦ by
      have hsq : ‖(m v).1.toLp (sliceFn v ω)‖ ^ 2 ≤ ((Real.sqrt (P.real {ω}))⁻¹ * ‖v‖) ^ 2 := by
        rw [← integral_sq_lp_two, integral_congr_ae ((m v).1.coeFn_toLp.mono fun _ ht ↦ by rw [ht]),
          ← pathL2Sq_def, mul_pow, inv_pow, Real.sq_sqrt measureReal_nonneg]; exact (m v).2
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg v))))
/-- `timeMeasure T`-a.e. evaluation rule for `omegaSliceL2`. -/
theorem omegaSliceL2_coeFn [MeasurableSingletonClass Ω] [IsFiniteMeasure P] (ω : Ω) (hω : P {ω} ≠ 0)
    (v : ProgL2 ℱ P) : (omegaSliceL2 ℱ P ω hω v : TimeI[T] → ℝ) =ᵐ[μT[T]]
      fun t ↦ (v : TimeI[T] × Ω → ℝ) (t, ω) := (memLp_omegaSlice ℱ P ω hω v).1.coeFn_toLp
/-- Squared `L²([0, T])` norm of `omegaSliceL2 ℱ P ω hω v` equals `pathL2Sq v ω`. -/
theorem norm_omegaSliceL2_sq_eq_pathL2Sq [MeasurableSingletonClass Ω] [IsFiniteMeasure P] (ω : Ω)
    (hω : P {ω} ≠ 0) (v : ProgL2 ℱ P) : ‖omegaSliceL2 ℱ P ω hω v‖ ^ 2 = pathL2Sq v ω := by
  rw [← integral_sq_lp_two, pathL2Sq_def]
  exact integral_congr_ae ((omegaSliceL2_coeFn ℱ P ω hω v).mono fun _ ht ↦ by dsimp only; rw [ht])
/-- Progressive conditional-expectation pairing formula for `∫_0^T u_t(ω) ψ(t) dt`. -/
theorem integral_slice_mul_eq_inner_progCondExpL2 [MeasurableSingletonClass Ω] [IsFiniteMeasure P]
    {ω : Ω} (hω : P {ω} ≠ 0) (u : ProgL2 ℱ P) (ψ : Lp ℝ 2 μT[T]) :
    ∫ t : TimeI[T], (u : TimeI[T] × Ω → ℝ) (t, ω) * (ψ : TimeI[T] → ℝ) t ∂μT[T] =
      (P.real {ω})⁻¹ * ⟪u, progCondExpL2 ℱ P (indOmegaTimeL2 T P ω ψ)⟫_ℝ := by
  let g_prod : TimeI[T] × Ω → ℝ := fun p ↦ (u : _ → ℝ) p *
    ((ψ : _ → ℝ) p.1 * ({ω} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) p.2)
  let φ_om : Ω → ℝ := fun ω' ↦ ∫ t, sliceFn u ω' t * (ψ : _ → ℝ) t ∂μT[T]
  have hslice : (fun ω' ↦ ∫ t, g_prod (t, ω') ∂μT[T]) = ({ω} : Set Ω).indicator φ_om := by
    ext ω'; by_cases hω' : ω' = ω
    · rw [hω', indicator_of_mem (mem_singleton ω)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [g_prod])
    · simp [g_prod, indicator_of_notMem (mem_singleton_iff.not.mpr hω')]
  rw [inner_progCondExpL2_right, show ∫ p, (u : _ → ℝ) p * (indOmegaTimeL2 T P ω ψ : _ → ℝ) p
      ∂(ambMeasure T P) = ∫ p, g_prod p ∂(μT[T].prod P) by
    rw [← ambMeasure_def]; exact integral_congr_ae ((memLp_indOmegaTime T P ω ψ).coeFn_toLp.mono
      fun _ hp ↦ by dsimp [g_prod, indOmegaTimeL2]; rw [hp]),
    integral_prod_symm _ (ambMeasure_def T P ▸ (Lp.memLp u.1).integrable_mul
      (memLp_indOmegaTime T P ω ψ)), hslice, integral_indicator (measurableSet_singleton ω),
    setIntegral_congr_fun (measurableSet_singleton ω) (fun _ hω' ↦ congrArg φ_om
      (mem_singleton_iff.mp hω')), setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀
      (show P.real {ω} ≠ 0 from (ENNReal.toReal_pos hω (measure_ne_top P {ω})).ne')]
/-- Weak convergence in `ProgL2 ℱ P` implies weak convergence of positive-mass `ω`-slices. -/
theorem tendsto_toWeakSpace_omegaSliceL2 [MeasurableSingletonClass Ω] [IsFiniteMeasure P] {ω : Ω}
    (hω : P {ω} ≠ 0) {u_seq : ℕ → ProgL2 ℱ P} {u : ProgL2 ℱ P}
    (hu : wkTendsto[ProgL2 ℱ P, u_seq, u]) :
    wkTendsto[Lp ℝ 2 μT[T], fun n ↦ omegaSliceL2 ℱ P ω hω (u_seq n), omegaSliceL2 ℱ P ω hω u] :=
  tendsto_toWeakSpace_clm (omegaSliceL2 ℱ P ω hω) hu
/-- Intertwining `(𝐆 u)(·, ω) = detVolterraOp hG (u(·, ω))` when `P {ω} ≠ 0`. -/
theorem omegaSliceL2_volterraOp [MeasurableSingletonClass Ω] [IsFiniteMeasure P] {ω : Ω}
    (hω : P {ω} ≠ 0) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (u : ProgL2 ℱ P) :
    omegaSliceL2 ℱ P ω hω (volterraOp ℱ P hG u) = detVolterraOp hG (omegaSliceL2 ℱ P ω hω u) := by
  symm; refine hilbertSchmidtIntegralCLM_eq_iff.mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (detVolterraKernelL2_coeFn hG),
    of_ae_of_singleton_ne_zero (ae_omega_ae_time (volterraOp_coeFn ℱ P hG u)) hω,
    omegaSliceL2_coeFn ℱ P ω hω (volterraOp ℱ P hG u)] with t htK htvol htsl
  rw [htsl, htvol, ← setIntegral_Iic_timeMeasure t (fun s ↦ G t.1 s * evalProg u s ω),
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae ((htK.and (omegaSliceL2_coeFn ℱ P ω hω u)).mono fun s ⟨hsK, hsu⟩ ↦ ?_)
  dsimp only; rw [hsK, hsu]; dsimp only [detVolterraRaw]; by_cases hs : s.1 ≤ t.1
  · simp only [hs, ↓reduceIte]; rw [indicator_of_mem (show s ∈ Iic t from hs), evalProg_coe]
  · simp only [hs, ↓reduceIte, zero_mul]; rw [indicator_of_notMem (show s ∉ Iic t from hs)]
private theorem ae_pathL2Sq_compProgL2_sub_le [IsFiniteMeasure P] {K : ℝ≥0} {h : ℝ → ℝ}
    (hK : LipschitzWith K h) (hh : HasLinearGrowth h) (v₁ v₂ : ProgL2 ℱ P) : ∀ᵐ ω ∂P,
      pathL2Sq (compProgL2 ℱ P hh v₁ - compProgL2 ℱ P hh v₂) ω ≤
        (K : ℝ) ^ 2 * pathL2Sq (v₁ - v₂) ω := by
  have hlhs := (Lp.coeFn_sub (compProgL2 ℱ P hh v₁).1 (compProgL2 ℱ P hh v₂).1).trans
    ((compProgL2_coeFn ℱ P hh v₁).sub (compProgL2_coeFn ℱ P hh v₂))
  filter_upwards [ae_omega_ae_time hlhs, ae_omega_ae_time (Lp.coeFn_sub v₁.1 v₂.1),
    ae_integrable_time_sq (compProgL2 ℱ P hh v₁ - compProgL2 ℱ P hh v₂),
    ae_integrable_time_sq (v₁ - v₂)] with ω hωl hωr hint_l hint_r
  rw [pathL2Sq_def, pathL2Sq_def, ← integral_const_mul]
  refine integral_mono_ae hint_l (hint_r.const_mul _) ((hωl.and hωr).mono fun t ⟨htl, htr⟩ ↦ ?_)
  dsimp only [Pi.sub_apply] at htl htr; rw [← Submodule.coe_sub] at htl htr; dsimp only
  rw [htl, htr, ← sq_abs (h _ - h _), ← sq_abs (sliceFn v₁ ω t - sliceFn v₂ ω t), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa only [Real.dist_eq] using hK.dist_le_mul (sliceFn v₁ ω t) (sliceFn v₂ ω t)) 2
/-- Pathwise `L²` convergence `h(Z^{u_n}) → h(Z^u)` a.e. (`\label{strong_Gcompact}`). -/
theorem ae_tendsto_pathL2Sq_compProgL2_distortionProcess [Countable Ω] [MeasurableSingletonClass Ω]
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ}
    (hK : LipschitzWith K h) (hh : HasLinearGrowth h) (g : ProgL2 ℱ P)
    {u_seq : ℕ → ProgL2 ℱ P} {u : ProgL2 ℱ P} (hu : wkTendsto[ProgL2 ℱ P, u_seq, u]) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ pathL2Sq
      (hzComp[ℱ, P, hh, hG, g, u_seq n] - hzComp[ℱ, P, hh, hG, g, u]) ω) atTop (𝓝 0) := by
  refine ae_of_forall_singleton_ne_zero fun ω hω ↦ ?_
  have hnorm := tendsto_norm_of_isCompactOperator_of_tendsto_toWeakSpace
    (isCompactOperator_detVolterraOp hG) (tendsto_toWeakSpace_omegaSliceL2 ℱ P hω hu)
  have hnorm_zero : Tendsto (fun n ↦ (K : ℝ) ^ 2 * ‖omegaSliceL2 ℱ P ω hω
      (volterraOp ℱ P hG (u_seq n) - volterraOp ℱ P hG u)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [map_sub, omegaSliceL2_volterraOp]
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hnorm).pow 2).const_mul ((K : ℝ) ^ 2)
  refine squeeze_zero (fun _ ↦ pathL2Sq_nonneg _ ω) (fun n ↦ ?_) hnorm_zero
  have hlip := of_ae_of_singleton_ne_zero (ae_pathL2Sq_compProgL2_sub_le ℱ P hK hh
    (distortionProcess ℱ P hG g (u_seq n)) (distortionProcess ℱ P hG g u)) hω
  rwa [show distortionProcess ℱ P hG g (u_seq n) - distortionProcess ℱ P hG g u =
      volterraOp ℱ P hG (u_seq n) - volterraOp ℱ P hG u by
    rw [distortionProcess_def, distortionProcess_def]; abel,
    ← norm_omegaSliceL2_sq_eq_pathL2Sq ℱ P ω hω
      (volterraOp ℱ P hG (u_seq n) - volterraOp ℱ P hG u)] at hlip
end CountableSliceAndVolterraCompact
section UniformIntegrabilityAndWLSC
private theorem rpow_integral_two_zeta_le {T ζ : ℝ} (hT : 0 ≤ T) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {f : TimeI[T] → ℝ} (hf_m : AEStronglyMeasurable f μT[T])
    (hf_sq : Integrable (fun t ↦ (f t) ^ 2) μT[T]) : Integrable (fun t ↦ |f t| ^ (2 * ζ)) μT[T] ∧
      (∫ t, |f t| ^ (2 * ζ) ∂μT[T]) ^ (1 / ζ) ≤ T ^ ((1 - ζ) / ζ) * ∫ t, (f t) ^ 2 ∂μT[T] := by
  have hζ0 : 0 < ζ := hζ.1; have hζ1 : ζ < 1 := hζ.2
  have hdom_1 : Integrable (fun t ↦ 1 + (f t) ^ 2) μT[T] := (integrable_const (1 : ℝ)).add hf_sq
  have hint := integrable_rpow_of_ae_le (2 * ζ) (continuous_abs.comp_aestronglyMeasurable hf_m)
    (fun t ↦ abs_nonneg (f t)) (by positivity) hdom_1 (Eventually.of_forall fun t ↦ by
      simpa only [Real.rpow_two, sq_abs] using
        rpow_le_one_add_rpow (abs_nonneg (f t)) (by positivity) (by linarith : 2 * ζ ≤ 2))
  refine ⟨hint, ?_⟩; let S : ℝ := ∫ t, (f t) ^ 2 ∂μT[T]
  rcases eq_or_lt_of_le (show 0 ≤ S from integral_nonneg fun _ ↦ sq_nonneg (f _)) with hS0 | hS_pos
  · change (∫ t, |f t| ^ (2 * ζ) ∂μT[T]) ^ (1 / ζ) ≤ T ^ ((1 - ζ) / ζ) * S
    rw [← hS0, mul_zero, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_sq).mp hS0.symm).mono fun _ ht ↦ by
        dsimp only; rw [sq_eq_zero_iff.mp ht, abs_zero, Real.zero_rpow (by positivity)]),
      integral_zero, Real.zero_rpow (by positivity)]
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0 ↦ hS_pos.ne'
    (by subst h0; simp [S, timeMeasure_eq_zero_of_nonpos le_rfl])
  let D : ℝ := S ^ ζ * T ^ (1 - ζ); have hD : 0 < D := by positivity
  let dom : TimeI[T] → ℝ := fun t ↦ (ζ * ((f t) ^ 2 / S) + (1 - ζ) * (1 / T)) * D
  have hdom_int : Integrable dom μT[T] :=
    (((hf_sq.div_const S).const_mul ζ).add (integrable_const _)).mul_const D
  have hpt : ∀ t, |f t| ^ (2 * ζ) ≤ dom t := fun t ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hζ0.le (sub_nonneg.mpr hζ1.le)
      (div_nonneg (sq_nonneg (f t)) hS_pos.le) (one_div_nonneg.mpr hT_pos.le) (add_sub_cancel ζ 1)
    rw [Real.div_rpow (sq_nonneg _) hS_pos.le, Real.div_rpow zero_le_one hT_pos.le, Real.one_rpow,
      div_mul_div_comm, mul_one] at hgm
    nth_rw 1 [← sq_abs (f t)] at hgm
    rw [← Real.rpow_natCast |f t| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat] at hgm
    exact (div_le_iff₀ hD).mp hgm
  have hint_le : ∫ t, |f t| ^ (2 * ζ) ∂μT[T] ≤ D := (integral_mono hint hdom_int hpt).trans_eq <| by
    dsimp only [dom]; rw [integral_mul_const, integral_add ((hf_sq.div_const S).const_mul ζ)
      (integrable_const _), integral_const_mul, integral_div, integral_const, smul_eq_mul,
      timeMeasure_univ hT_pos.le, show ∫ a, f a ^ 2 ∂μT[T] = S from rfl]
    field_simp [hS_pos.ne', hT_pos.ne']; ring
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS_pos.le,
    ← Real.rpow_mul hT_pos.le, mul_one_div_cancel hζ0.ne', Real.rpow_one, mul_one_div, mul_comm]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℝ} (ℱ : Filtration TimeI[T] mΩ) (P : Measure Ω)
private theorem ae_aestronglyMeasurable_slice [SFinite P] (v : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, AEStronglyMeasurable (sliceFn v ω) μT[T] :=
  (ae_omega_ae_time (progRep_ae_eq v)).mono fun ω hω ↦ (((measurable_progRep v).comp
    (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable).congr hω
/-- `(1 / ζ)`-moment bound (`\label{eq:estimate_intermediate_proof_existence_countable}`). -/
theorem exists_ae_rpow_pathL2Sq_compProgL2_le [IsFiniteMeasure P] (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (hsub : HasStrictSublinearGrowth h) : ∃ ζ ∈ Ioo (0 : ℝ) 1, ∃ C' > 0, ∀ g w : ProgL2 ℱ P,
      Integrable (fun ω ↦ (pathL2Sq hzComp[ℱ, P, hh, hG, g, w] ω) ^ (1 / ζ)) P ∧
      ∀ᵐ ω ∂P, (pathL2Sq hzComp[ℱ, P, hh, hG, g, w] ω) ^ (1 / ζ) ≤
        C' * (1 + pathL2Sq g ω + pathL2Sq (volterraOp ℱ P hG w) ω) := by
  obtain ⟨ζ, hζ, C, hC, hb⟩ := (hasStrictSublinearGrowth_iff h).mp hsub
  have hζ0 : 0 < ζ := hζ.1; let K₁ : ℝ := C ^ 2 * 3; have hK₁_pos : 0 < K₁ := by positivity
  let K₂ : ℝ := (3 * K₁) ^ (1 / ζ) * (1 + T ^ (1 / ζ) + T ^ ((1 - ζ) / ζ))
  refine ⟨ζ, hζ, K₂, by positivity, fun g w ↦ ?_⟩
  let z := distortionProcess ℱ P hG g w; let hz := compProgL2 ℱ P hh z
  let vw := volterraOp ℱ P hG w
  have hz_ae : (z : TimeI[T] × Ω → ℝ) =ᵐ[ambMeasure T P] (g : _ → ℝ) + (vw : _ → ℝ) := by
    rw [show z = g + vw from distortionProcess_def ℱ P hG g w]; exact Lp.coeFn_add g.1 vw.1
  have hp2 : ∀ u : ℝ, 0 ≤ u → (u ^ ζ) ^ 2 = u ^ (2 * ζ) := fun u hu ↦ by
    rw [← Real.rpow_natCast (u ^ ζ) 2, ← Real.rpow_mul hu, Nat.cast_ofNat, mul_comm]
  have hae : ∀ᵐ ω ∂P, (pathL2Sq hz ω) ^ (1 / ζ) ≤ K₂ * (1 + pathL2Sq g ω + pathL2Sq vw ω) := by
    filter_upwards [ae_omega_ae_time (compProgL2_coeFn ℱ P hh z), ae_omega_ae_time hz_ae,
      ae_integrable_time_sq hz, ae_integrable_time_sq g, ae_integrable_time_sq vw,
      ae_aestronglyMeasurable_slice ℱ P g, ae_aestronglyMeasurable_slice ℱ P vw]
      with ω hω_hz hω_z hint_hz hint_g hint_vw hgm hvwm
    have hg_z := rpow_integral_two_zeta_le hT hζ hgm hint_g
    have hvw_z := rpow_integral_two_zeta_le hT hζ hvwm hint_vw
    have hpt_ae : ∀ᵐ t ∂μT[T], (sliceFn hz ω t) ^ 2 ≤
        K₁ * (1 + |sliceFn g ω t| ^ (2 * ζ) + |sliceFn vw ω t| ^ (2 * ζ)) := by
      filter_upwards [hω_hz, hω_z] with t ht_hz ht_z; dsimp only [Pi.add_apply] at ht_z
      let A := |sliceFn g ω t| ^ ζ; let B := |sliceFn vw ω t| ^ ζ
      have hsub_t : |sliceFn hz ω t| ≤ C * (1 + A + B) := by
        have h2 := (Real.rpow_le_rpow (abs_nonneg _)
          (abs_add_le (sliceFn g ω t) (sliceFn vw ω t)) hζ0.le).trans
          (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hζ0.le hζ.2.le)
        refine (show |sliceFn hz ω t| ≤ C * (1 + |sliceFn g ω t + sliceFn vw ω t| ^ ζ) by
          change |(hz : _ → ℝ) (t, ω)| ≤ _; rw [ht_hz, ht_z]; exact hb _).trans ?_
        dsimp only [A, B]; nlinarith [hC]
      rw [← sq_abs (sliceFn hz ω t)]; refine (pow_le_pow_left₀ (abs_nonneg _) hsub_t 2).trans ?_
      rw [mul_pow, ← hp2 _ (abs_nonneg _), ← hp2 _ (abs_nonneg _), show K₁ = C ^ 2 * 3 from rfl,
        mul_assoc]; exact mul_le_mul_of_nonneg_left
        (by dsimp only [A, B]; nlinarith [sq_nonneg (1 - A), sq_nonneg (1 - B), sq_nonneg (A - B)])
        (sq_nonneg C)
    have hi1 : Integrable (fun t ↦ 1 + |sliceFn g ω t| ^ (2 * ζ)) μT[T] :=
      (integrable_const (1 : ℝ)).add hg_z.1
    have hdom_t : Integrable (fun t ↦ K₁ * (1 + |sliceFn g ω t| ^ (2 * ζ) +
        |sliceFn vw ω t| ^ (2 * ζ))) μT[T] := (hi1.add hvw_z.1).const_mul K₁
    have hint_le : pathL2Sq hz ω ≤ K₁ * (T + (∫ t, |sliceFn g ω t| ^ (2 * ζ) ∂μT[T]) +
        ∫ t, |sliceFn vw ω t| ^ (2 * ζ) ∂μT[T]) := by
      rw [pathL2Sq_def]; refine (integral_mono_ae hint_hz hdom_t hpt_ae).trans_eq ?_
      rw [integral_const_mul, integral_add hi1 hvw_z.1, integral_add (integrable_const _) hg_z.1,
        integral_const, smul_eq_mul, mul_one, timeMeasure_univ hT]
    have hstep1 := rpow_mul_add3_le (pathL2Sq_nonneg hz ω) hK₁_pos.le hT
      (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
      (by positivity : 0 ≤ 1 / ζ) hint_le
    refine (hstep1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (pathL2Sq_def g ω ▸ hg_z.2))
        (pathL2Sq_def vw ω ▸ hvw_z.2)) (by positivity))).trans ?_
    dsimp only [K₂]; rw [mul_assoc]; have ht1 := Real.rpow_nonneg hT (1 / ζ)
    have ht2 := Real.rpow_nonneg hT ((1 - ζ) / ζ); exact mul_le_mul_of_nonneg_left
      (by nlinarith [pathL2Sq_nonneg g ω, pathL2Sq_nonneg vw ω]) (by positivity)
  have hdom_P : Integrable (fun ω ↦ K₂ * (1 + pathL2Sq g ω + pathL2Sq vw ω)) P :=
    (((integrable_const (1 : ℝ)).add (integrable_pathL2Sq g)).add
      (integrable_pathL2Sq vw)).const_mul K₂
  exact ⟨integrable_rpow_of_ae_le (1 / ζ) (integrable_pathL2Sq hz).aestronglyMeasurable
    (pathL2Sq_nonneg hz) (by positivity) hdom_P hae, hae⟩
private theorem ae_pathL2Sq_sub_le_two_mul_add [SFinite P] (v₁ v₂ : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, pathL2Sq (v₁ - v₂) ω ≤ 2 * (pathL2Sq v₁ ω + pathL2Sq v₂ ω) := by
  filter_upwards [ae_omega_ae_time (Lp.coeFn_sub v₁.1 v₂.1), ae_integrable_time_sq (v₁ - v₂),
    ae_integrable_time_sq v₁, ae_integrable_time_sq v₂] with ω hω hint_sub hint₁ hint₂
  rw [pathL2Sq_def, pathL2Sq_def, pathL2Sq_def, ← integral_add hint₁ hint₂, ← integral_const_mul]
  refine integral_mono_ae hint_sub ((hint₁.add hint₂).const_mul 2) (hω.mono fun t ht ↦ ?_)
  dsimp only [Pi.sub_apply] at ht; rw [← Submodule.coe_sub] at ht; dsimp only; rw [ht]
  nlinarith [sq_nonneg (sliceFn v₁ ω t + sliceFn v₂ ω t)]
private theorem uniformIntegrable_of_uniform_rpow_bound [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hf_nn : ∀ n ω, 0 ≤ f n ω) (hf_int : ∀ n, Integrable (f n) P) {p : ℝ} (hp : 1 < p) {B : ℝ}
    (_hB : 0 ≤ B) (hfp_int : ∀ n, Integrable (fun ω ↦ (f n ω) ^ p) P)
    (hfp_le : ∀ n, ∫ ω, (f n ω) ^ p ∂P ≤ B) : UniformIntegrable f 1 P := by
  have hfm : ∀ n, AEStronglyMeasurable (f n) P := fun n ↦ (hf_int n).aestronglyMeasurable
  have hsuper : Tendsto (fun t : ℝ ↦ t ^ p / t) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by rw [Real.rpow_sub ht, Real.rpow_one])
  have hlint : ∀ n, ∫⁻ ω, ENNReal.ofReal (‖f n ω‖ ^ p) ∂P ≤ ENNReal.ofReal B := fun n ↦ by
    simp_rw [Real.norm_of_nonneg (hf_nn n _), ← ofReal_integral_eq_lintegral_ofReal (hfp_int n)
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn n ω) p)]
    exact ENNReal.ofReal_le_ofReal (hfp_le n)
  have hsup : (⨆ n, eLpNorm (f n) 1 P) ≤ ENNReal.ofReal (P.real univ + B) := by
    refine iSup_le fun n ↦ ?_
    simp_rw [eLpNorm_one_eq_lintegral_eNorm (hfm n), Real.eNorm_eq_ofReal (hf_nn n _),
      ← ofReal_integral_eq_lintegral_ofReal (hf_int n) (Eventually.of_forall (hf_nn n))]
    have hdom : Integrable (fun ω ↦ 1 + (f n ω) ^ p) P :=
      (integrable_const (1 : ℝ)).add (hfp_int n)
    have hint_le : ∫ ω, f n ω ∂P ≤ P.real univ + B :=
      (integral_mono (hf_int n) hdom fun ω ↦ by
        simpa only [Real.rpow_one] using rpow_le_one_add_rpow (hf_nn n ω) zero_le_one hp.le).trans
        (by rw [integral_add (integrable_const _) (hfp_int n), integral_const, smul_eq_mul,
              mul_one]
            linarith [hfp_le n])
    exact ENNReal.ofReal_le_ofReal hint_le
  exact ⟨TauCeti.unifIntegrable_of_lintegral_ofReal_le hsuper hfm ENNReal.ofReal_ne_top hlint,
    hsup.trans_lt ENNReal.ofReal_lt_top⟩
/-- Uniform `(1 / ζ)`-moment bound (`\label{est_Vitali}`) and `L¹(P)` uniform integrability. -/
theorem exists_uniformIntegrable_pathL2Sq_compProgL2_sub [IsProbabilityMeasure P] (hT : 0 ≤ T)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (hsub : HasStrictSublinearGrowth h) (g : ProgL2 ℱ P) {u_seq : ℕ → ProgL2 ℱ P} {u : ProgL2 ℱ P}
    (hu : wkTendsto[ProgL2 ℱ P, u_seq, u]) :
    let f_seq : ℕ → Ω → ℝ := fun n ↦ pathL2Sq
      (hzComp[ℱ, P, hh, hG, g, u_seq n] - hzComp[ℱ, P, hh, hG, g, u])
    (∃ ζ ∈ Ioo (0 : ℝ) 1, ∃ B ≥ 0, ∀ n : ℕ,
      Integrable (fun ω ↦ (f_seq n ω) ^ (1 / ζ)) P ∧ ∫ ω, (f_seq n ω) ^ (1 / ζ) ∂P ≤ B) ∧
    UniformIntegrable f_seq 1 P := by
  intro f_seq; obtain ⟨M, hM0, hM⟩ := (exists_norm_le_of_tendsto_toWeakSpace hu).2
  obtain ⟨ζ, hζ, C', hC', hmom⟩ := exists_ae_rpow_pathL2Sq_compProgL2_le ℱ P hT hG hh hsub
  have hζ0 : 0 < ζ := hζ.1; let M_all : ℝ := max M ‖u‖
  have hCG_nn : 0 ≤ T * kernelConst T G := mul_nonneg hT (kernelConst_nonneg hT hG)
  let B₀ : ℝ := C' * (1 + ‖g‖ ^ 2 + T * kernelConst T G * M_all ^ 2)
  let c₄ := (6 : ℝ) ^ (1 / ζ); let B := c₄ * (2 * B₀); let H w := hzComp[ℱ, P, hh, hG, g, w]
  have hB_nn : 0 ≤ B := by have : 0 ≤ M_all := le_max_of_le_left hM0; positivity
  have hsingle : ∀ w : ProgL2 ℱ P, ‖w‖ ≤ M_all → ∫ ω, (pathL2Sq (H w) ω) ^ (1 / ζ) ∂P ≤ B₀ :=
    fun w hw ↦ by
      have hi1 : Integrable (fun ω ↦ 1 + pathL2Sq g ω) P :=
        (integrable_const (1 : ℝ)).add (integrable_pathL2Sq g)
      have hdom : Integrable (fun ω ↦ C' * (1 + pathL2Sq g ω + pathL2Sq (volterraOp ℱ P hG w) ω))
          P := (hi1.add (integrable_pathL2Sq _)).const_mul C'
      refine (integral_mono_ae (hmom g w).1 hdom (hmom g w).2).trans ?_
      rw [integral_const_mul, integral_add hi1 (integrable_pathL2Sq _),
        integral_add (integrable_const _) (integrable_pathL2Sq g), integral_const, probReal_univ,
        one_smul, integral_pathL2Sq_eq_norm_sq, integral_pathL2Sq_eq_norm_sq]
      have hvol := (norm_volterraOp_sq_le ℱ P hT hG w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw 2) hCG_nn)
      exact mul_le_mul_of_nonneg_left (by linarith) hC'.le
  have hmain : ∀ n : ℕ, Integrable (fun ω ↦ (f_seq n ω) ^ (1 / ζ)) P ∧
      ∫ ω, (f_seq n ω) ^ (1 / ζ) ∂P ≤ B := fun n ↦ by
    have hpt_ae : ∀ᵐ ω ∂P, (f_seq n ω) ^ (1 / ζ) ≤
        c₄ * ((pathL2Sq (H (u_seq n)) ω) ^ (1 / ζ) + (pathL2Sq (H u) ω) ^ (1 / ζ)) := by
      filter_upwards [ae_pathL2Sq_sub_le_two_mul_add ℱ P (H (u_seq n)) (H u)] with ω hω
      simpa only [c₄, show (3 : ℝ) * 2 = 6 by norm_num,
        Real.zero_rpow (one_div_pos.mpr hζ0).ne', add_zero] using
        rpow_mul_add3_le (pathL2Sq_nonneg _ ω) zero_le_two (pathL2Sq_nonneg _ ω)
          (pathL2Sq_nonneg _ ω) le_rfl (by positivity : 0 ≤ 1 / ζ) (by rwa [add_zero])
    have hdom_n : Integrable (fun ω ↦ c₄ *
        ((pathL2Sq (H (u_seq n)) ω) ^ (1 / ζ) + (pathL2Sq (H u) ω) ^ (1 / ζ))) P :=
      ((hmom g (u_seq n)).1.add (hmom g u).1).const_mul c₄
    have hint_n := integrable_rpow_of_ae_le (1 / ζ)
      (integrable_pathL2Sq (P := P) (H (u_seq n) - H u)).aestronglyMeasurable
      (pathL2Sq_nonneg _) (by positivity) hdom_n hpt_ae
    refine ⟨hint_n, (integral_mono_ae hint_n hdom_n hpt_ae).trans ?_⟩
    rw [integral_const_mul, integral_add (hmom g (u_seq n)).1 (hmom g u).1]
    exact mul_le_mul_of_nonneg_left ((add_le_add (hsingle _ ((hM n).trans (le_max_left _ _)))
      (hsingle u (le_max_right _ _))).trans_eq (two_mul B₀).symm) (by positivity)
  exact ⟨⟨ζ, hζ, B, hB_nn, hmain⟩, uniformIntegrable_of_uniform_rpow_bound P
    (fun _ ω ↦ pathL2Sq_nonneg _ ω) (fun _ ↦ integrable_pathL2Sq _) (one_lt_one_div hζ.1 hζ.2)
    hB_nn (fun n ↦ (hmain n).1) (fun n ↦ (hmain n).2)⟩
/-- Vitali strong convergence `h(Z^{u_n}) → h(Z^u)` in `ProgL2` (`\label{eq:h_Z_n_convergence}`). -/
theorem tendsto_compProgL2_distortionProcess_of_tendsto_toWeakSpace [Countable Ω]
    [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h)
    (hh : HasLinearGrowth h) (hsub : HasStrictSublinearGrowth h) (g : ProgL2 ℱ P)
    {u_seq : ℕ → ProgL2 ℱ P} {u : ProgL2 ℱ P} (hu : wkTendsto[ProgL2 ℱ P, u_seq, u]) :
    Tendsto (fun n ↦ hzComp[ℱ, P, hh, hG, g, u_seq n]) atTop (𝓝 hzComp[ℱ, P, hh, hG, g, u]) := by
  have heLp := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun _ ↦ (integrable_pathL2Sq _).aestronglyMeasurable) (MemLp.zero (ε := ℝ))
    (exists_uniformIntegrable_pathL2Sq_compProgL2_sub ℱ P hT hG hh hsub g hu).2.1
    (ae_tendsto_pathL2Sq_compProgL2_distortionProcess ℱ P hG hK hh g hu)
  have hint := tendsto_integral_of_L1' (fun _ : Ω ↦ (0 : ℝ))
    (Eventually.of_forall fun _ ↦ integrable_pathL2Sq _) heLp
  rw [integral_zero] at hint; simp_rw [integral_pathL2Sq_eq_norm_sq] at hint
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hint
/-- Sequential weak continuity of `u ↦ ⟪h(Z^u), u⟫_ℝ` on a countable discrete probability space. -/
theorem tendsto_inner_compProgL2_distortionProcess [Countable Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure P] (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h) (hh : HasLinearGrowth h)
    (hsub : HasStrictSublinearGrowth h) (g : ProgL2 ℱ P) {u_seq : ℕ → ProgL2 ℱ P} {u : ProgL2 ℱ P}
    (hu : wkTendsto[ProgL2 ℱ P, u_seq, u]) :
    Tendsto (fun n ↦ ⟪hzComp[ℱ, P, hh, hG, g, u_seq n], u_seq n⟫_ℝ)
      atTop (𝓝 ⟪hzComp[ℱ, P, hh, hG, g, u], u⟫_ℝ) := by
  let hz_n := fun n ↦ hzComp[ℱ, P, hh, hG, g, u_seq n]; let hz := hzComp[ℱ, P, hh, hG, g, u]
  obtain ⟨M, _, hM⟩ := (exists_norm_le_of_tendsto_toWeakSpace hu).2
  have hI : Tendsto (fun n ↦ ⟪hz, u_seq n⟫_ℝ) atTop (𝓝 ⟪hz, u⟫_ℝ) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (innerSL ℝ hz)
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_compProgL2_distortionProcess_of_tendsto_toWeakSpace ℱ P hT hG hK hh hsub g hu)
  have hII : Tendsto (fun n ↦ ⟪hz_n n - hz, u_seq n⟫_ℝ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [Real.norm_eq_abs, mul_comm M]; exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))) (mul_zero M ▸ hnorm.const_mul M)
  simpa only [← inner_add_left, add_sub_cancel, add_zero] using hI.add hII
/-- Sequential weak lower semicontinuity of `-𝒥` in `EReal` form (`\label{lemma_wlsc}`). -/
theorem isWeakSeqLowerSemicontinuous_neg_gainFunctional [Countable Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure P] (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 ≤ γ) (hφ : 0 ≤ φ)
    (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ}
    (hK : LipschitzWith K h) (hsub : HasStrictSublinearGrowth h) (α g : ProgL2 ℱ P)
    (S_T : Lp ℝ 2 P) : TauCeti.IsWeakSeqLowerSemicontinuous (fun u : ProgL2 ℱ P ↦
      ((-gainF[ℱ, P, hT, X₀, γ, φ, ϱ, hG, hK, α, g, S_T, u] : ℝ) : EReal)) := by
  let hh := LipschitzWith.hasLinearGrowth hK
  have hnl : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : ProgL2 ℱ P ↦ (⟪hzComp[ℱ, P, hh, hG, g, u], u⟫_ℝ : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hu ↦
      (((continuous_coe_real_ereal.tendsto _).comp
        (tendsto_inner_compProgL2_distortionProcess ℱ P hT hG hK hh hsub g hu)).liminf_eq).ge
  simpa only [neg_gainFunctional_eq_linQuadPenalty_add, EReal.coe_add] using
    (isWeakSeqLowerSemicontinuous_linQuadPenalty ℱ P hT X₀ hγ hφ hϱ α S_T).add hnl
/-- Sequential weak lower semicontinuity of `-𝒥` in real `liminf` form (`\label{lemma_wlsc}`). -/
theorem neg_gainFunctional_le_liminf_of_tendsto_toWeakSpace [Countable Ω]
    [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ}
    (hγ : 0 ≤ γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h) (hsub : HasStrictSublinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) {u_seq : ℕ → ProgL2 ℱ P} {u : ProgL2 ℱ P}
    (hu : wkTendsto[ProgL2 ℱ P, u_seq, u]) :
    -gainF[ℱ, P, hT, X₀, γ, φ, ϱ, hG, hK, α, g, S_T, u] ≤
      liminf (fun n ↦ -gainF[ℱ, P, hT, X₀, γ, φ, ϱ, hG, hK, α, g, S_T, u_seq n]) atTop := by
  let hh := LipschitzWith.hasLinearGrowth hK
  let F : ProgL2 ℱ P → ℝ := fun v ↦ -gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T v
  have hereal := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
    (isWeakSeqLowerSemicontinuous_neg_gainFunctional ℱ P hT X₀ hγ hφ hϱ hG hK hsub α g S_T) hu
  obtain ⟨M, _, hM⟩ := (exists_norm_le_of_tendsto_toWeakSpace hu).2
  have hev_nl := ((tendsto_inner_compProgL2_distortionProcess ℱ P hT hG hK hh hsub g hu).eventually
    (Iio_mem_nhds (lt_add_one _))).mono fun _ hn ↦ le_of_lt hn
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ F (u_seq n)) :=
    isCoboundedUnder_ge_of_eventually_le atTop (hev_nl.mono fun n hn ↦ by
      dsimp only [F]; rw [neg_gainFunctional_eq_linQuadPenalty_add, linQuadPenalty_def,
        inventoryProcess_def, terminalInventory_def, inventoryAt_def]
      have hcs : -⟪α, u_seq n⟫_ℝ ≤ ‖α‖ * M := (le_abs_self _).trans ((abs_neg _).trans_le
        ((abs_real_inner_le_norm α _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg α))))
      exact add_le_add (sub_le_sub_right (add_le_add (add_le_add (add_le_add hcs
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2)
          (div_nonneg hγ zero_le_two)))
        (half_mul_norm_add_clm_sq_le hφ (constProgL2 ℱ P X₀) (intOp ℱ P) (hM n)))
        (half_mul_norm_add_clm_sq_le hϱ (Lp.const 2 P X₀)
          (inventoryChangeAt ℱ P ⟨T, ⟨hT, le_rfl⟩⟩) (hM n))) _) hn)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt := (EReal.coe_lt_coe_iff.mpr (sub_lt_self (F u) hε)).trans_le hereal
  linarith [le_liminf_of_le hcobdd ((eventually_lt_of_lt_liminf hlt).mono fun _ hn ↦
    (EReal.coe_lt_coe_iff.mp hn).le)]
end UniformIntegrabilityAndWLSC
/-- Power-set `σ`-algebra (`mΩ = ⊤`) sequential weak lower semicontinuity (`\label{lemma_wlsc}`). -/
theorem isWeakSeqLowerSemicontinuous_neg_gainFunctional_of_eq_top {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {T : ℝ} (ℱ : Filtration TimeI[T] mΩ) (P : Measure Ω) [Countable Ω]
    [IsProbabilityMeasure P] (hmΩ : mΩ = ⊤) (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ} (hγ : 0 ≤ γ)
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ}
    (hK : LipschitzWith K h) (hsub : HasStrictSublinearGrowth h) (α g : ProgL2 ℱ P)
    (S_T : Lp ℝ 2 P) : TauCeti.IsWeakSeqLowerSemicontinuous (fun u : ProgL2 ℱ P ↦
      ((-gainF[ℱ, P, hT, X₀, γ, φ, ϱ, hG, hK, α, g, S_T, u] : ℝ) : EReal)) ∧
    ∀ ⦃u_seq : ℕ → ProgL2 ℱ P⦄ ⦃u : ProgL2 ℱ P⦄, wkTendsto[ProgL2 ℱ P, u_seq, u] →
      -gainF[ℱ, P, hT, X₀, γ, φ, ϱ, hG, hK, α, g, S_T, u] ≤
        liminf (fun n ↦ -gainF[ℱ, P, hT, X₀, γ, φ, ϱ, hG, hK, α, g, S_T, u_seq n]) atTop := by
  let _ : MeasurableSpace Ω := mΩ; have := measurableSingletonClass_iff_eq_top.mpr hmΩ
  exact ⟨isWeakSeqLowerSemicontinuous_neg_gainFunctional ℱ P hT X₀ hγ hφ hϱ hG hK hsub α g S_T,
    fun _ _ hu ↦ neg_gainFunctional_le_liminf_of_tendsto_toWeakSpace
      ℱ P hT X₀ hγ hφ hϱ hG hK hsub α g S_T hu⟩

end Papers.arxiv_2503_04323
