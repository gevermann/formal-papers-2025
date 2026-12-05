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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2503_04323.ProgressiveSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Admissible Volterra Propagators and Progressive Hilbert Adjoints

Admissible Volterra kernels, bounded forward Volterra operators `𝐆`, and progressive Hilbert
adjoints `𝐆^*` on `ProgL2 ℱ P` for `arXiv:2503.04323v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04323».IsAdmissibleKernel`, `Papers.«arxiv-2503.04323».kernelConst`,
  `Papers.«arxiv-2503.04323».IsAdmissibleDualKernel`, `Papers.«arxiv-2503.04323».dualKernelConst`:
  admissible Volterra propagators and kernel constants `C_G`, `C_G^*`.
* `Papers.«arxiv-2503.04323».volterraOp`, `Papers.«arxiv-2503.04323».norm_volterraOp_le`,
  `Papers.«arxiv-2503.04323».norm_volterraOp_sq_le`,
  `Papers.«arxiv-2503.04323».ae_pathL2Sq_volterraOp_le`,
  `Papers.«arxiv-2503.04323».ae_integral_volterraOp_sq_mul_le`: forward Volterra operator `𝐆` and
  `L²` / pathwise bounds.
* `Papers.«arxiv-2503.04323».volterraAdjoint`,
  `Papers.«arxiv-2503.04323».inner_volterraOp_eq_volterraAdjoint`,
  `Papers.«arxiv-2503.04323».ae_time_volterraAdjoint_ae_eq_condExp_integral`: progressive Hilbert
  adjoint `𝐆^*`, adjoint pairing identity, and slicewise `ℱ_t`-conditional expectation formula.
* `Papers.«arxiv-2503.04323».IsPosSemidefKernel`,
  `Papers.«arxiv-2503.04323».isPosSemidefKernel_iff_add_adjoint`: positive semi-definiteness of
  `𝐆` and its symmetrized characterization via `𝐆 + 𝐆^*`.

## Source correspondence

* Section 2, `\label{s:problem_formulation_and_main_results}` (`Nonlinear_Impact_paper.tex`,
  lines 316–340, 423–434, 512–514): `\label{def:admissible_kernel}`,
  `\label{eq:constant_norm_of_G}`, `\label{eq:estimate_on_admissible_G_operator}`,
  `\label{eq:dual_operator_def}`, `\label{eq:estimate_on_adjoint}`, and
  `\label{eq:sdp_operator_def}`.
-/

public section

namespace Papers.arxiv_2503_04323

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section KernelFoundations

/-- Zero-extended evaluation of `u : ProgL2 ℱ P` at `(s, ω) ∈ ℝ × Ω`. -/
noncomputable def evalProg {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) (s : ℝ) (ω : Ω) : ℝ :=
  if hs : s ∈ Set.Icc (0 : ℝ) T then (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (⟨s, hs⟩, ω) else 0

@[simp]
theorem evalProg_coe {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    evalProg u t.1 ω = (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) := by simp [evalProg, t.2]

theorem evalProg_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) (s : ℝ) (ω : Ω) :
    evalProg u s ω =
      if hs : s ∈ Set.Icc (0 : ℝ) T then (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (⟨s, hs⟩, ω) else 0 := by
  rfl

private theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun s ↦ (f s) ^ 2) μ) (hg : Integrable (fun s ↦ (g s) ^ 2) μ) :
    (∫ s, f s * g s ∂μ) ^ 2 ≤ (∫ s, (f s) ^ 2 ∂μ) * ∫ s, (g s) ^ 2 ∂μ := by
  have hf2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_m).mpr hf
  have hg2 : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg_m).mpr hg
  have hns : ∀ {w : α → ℝ} (hw : MemLp w 2 μ), ‖hw.toLp w‖ ^ 2 = ∫ s, (w s) ^ 2 ∂μ := fun hw ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((hw.coeFn_toLp.mul hw.coeFn_toLp).mono fun s hs ↦ by
      dsimp only [Pi.mul_apply] at hs; simp [hs, sq])
  have hin : ∫ s, f s * g s ∂μ = ⟪hf2.toLp f, hg2.toLp g⟫_ℝ := by
    rw [L2.inner_def]; exact integral_congr_ae ((hf2.coeFn_toLp.mul hg2.coeFn_toLp).symm.mono
      fun s hs ↦ by dsimp only [Pi.mul_apply] at hs; simp [hs, mul_comm])
  rw [hin, ← hns hf2, ← hns hg2, ← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans_eq
    (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)

private theorem integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun s ↦ (f s) ^ 2) μ) (hg : Integrable (fun s ↦ (g s) ^ 2) μ) :
    Integrable (fun s ↦ f s * g s) μ :=
  ((memLp_two_iff_integrable_sq hf_m).mpr hf).integrable_mul
    ((memLp_two_iff_integrable_sq hg_m).mpr hg)

private theorem integrableOn_Iic_timeMeasure {T : ℝ} (t : Set.Icc (0 : ℝ) T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) t.1) volume) :
    IntegrableOn (fun s : Set.Icc (0 : ℝ) T ↦ f s.1) (Set.Iic t) (timeMeasure T) := by
  rw [← integrable_indicator_iff measurableSet_Iic]
  have hind : (Set.Iic t).indicator (fun s : Set.Icc (0 : ℝ) T ↦ f s.1) =
      fun s : Set.Icc (0 : ℝ) T ↦ (Set.Icc (0 : ℝ) t.1).indicator f s.1 := by
    ext s; by_cases hs : s.1 ≤ t.1
    · rw [indicator_of_mem (show s ∈ Set.Iic t from hs),
        indicator_of_mem (show s.1 ∈ Set.Icc (0 : ℝ) t.1 from ⟨s.2.1, hs⟩)]
    · rw [indicator_of_notMem (show s ∉ Set.Iic t from hs),
        indicator_of_notMem (show s.1 ∉ Set.Icc (0 : ℝ) t.1 from fun h ↦ hs h.2)]
  rw [hind, integrable_timeMeasure_iff]
  exact (hf.integrable_indicator measurableSet_Icc).integrableOn

/-- Admissible Volterra propagator `G` on `[0, T]²` (`\label{def:admissible_kernel}`). -/
def IsAdmissibleKernel (T : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ G p.1.1 p.2.1) ∧
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      IntegrableOn (fun s ↦ |G t s| ^ 2) (Set.Icc 0 t) ∧ (∫ s in Set.Icc 0 t, |G t s| ^ 2) ≤ M

@[simp]
theorem isAdmissibleKernel_iff (T : ℝ) (G : ℝ → ℝ → ℝ) :
    IsAdmissibleKernel T G ↔
      Measurable (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ G p.1.1 p.2.1) ∧
        ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          IntegrableOn (fun s ↦ |G t s| ^ 2) (Set.Icc 0 t) ∧
            (∫ s in Set.Icc 0 t, |G t s| ^ 2) ≤ M := by rfl

/-- Admissible kernel constant `C_G := sup_{t ∈ [0, T]} ∫_0^t |G(t, s)|² ds`
(`\label{eq:constant_norm_of_G}`). -/
noncomputable def kernelConst (T : ℝ) (G : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ ∫ s in Set.Icc 0 t, |G t s| ^ 2) '' Set.Icc 0 T)

/-- Definitional unfolding of `kernelConst`. -/
theorem kernelConst_def (T : ℝ) (G : ℝ → ℝ → ℝ) :
    kernelConst T G = sSup ((fun t ↦ ∫ s in Set.Icc 0 t, |G t s| ^ 2) '' Set.Icc 0 T) := by rfl

/-- Under `IsAdmissibleKernel T G`, the slice `L²` energy set defining `C_G` is bounded above. -/
theorem bddAbove_kernelConst_set {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    BddAbove ((fun t ↦ ∫ s in Set.Icc 0 t, |G t s| ^ 2) '' Set.Icc 0 T) := by
  obtain ⟨M, hM⟩ := hG.2; exact ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact (hM t ht).2⟩

/-- Slice square-integrability of an admissible Volterra kernel on `[0, t]`. -/
theorem integrableOn_kernel_sq {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : IntegrableOn (fun s ↦ |G t s| ^ 2) (Set.Icc 0 t) := by
  obtain ⟨_, hM⟩ := hG.2; exact (hM t ht).1

/-- Pointwise bound `∫_0^t |G(t, s)|² ds ≤ C_G` for `t ∈ [0, T]`. -/
theorem setIntegral_sq_le_kernelConst {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (∫ s in Set.Icc 0 t, |G t s| ^ 2) ≤ kernelConst T G :=
  le_csSup (bddAbove_kernelConst_set hG) ⟨t, ht, rfl⟩

/-- Nonnegativity of `kernelConst T G` for `0 ≤ T` and admissible `G`. -/
theorem kernelConst_nonneg {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    0 ≤ kernelConst T G :=
  (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _).trans
    (setIntegral_sq_le_kernelConst hG ⟨le_rfl, hT⟩)

/-- Dual Volterra kernel square-integrability condition `sup_{t ∈ [0, T]} ∫_t^T |G(s, t)|² ds < ∞`.
-/
def IsAdmissibleDualKernel (T : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ G p.1.1 p.2.1) ∧
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      IntegrableOn (fun s ↦ |G s t| ^ 2) (Set.Icc t T) ∧ (∫ s in Set.Icc t T, |G s t| ^ 2) ≤ M

@[simp]
theorem isAdmissibleDualKernel_iff (T : ℝ) (G : ℝ → ℝ → ℝ) :
    IsAdmissibleDualKernel T G ↔
      Measurable (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ G p.1.1 p.2.1) ∧
        ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          IntegrableOn (fun s ↦ |G s t| ^ 2) (Set.Icc t T) ∧
            (∫ s in Set.Icc t T, |G s t| ^ 2) ≤ M := by rfl

/-- Dual kernel constant `C_G^* := sup_{t ∈ [0, T]} ∫_t^T |G(s, t)|² ds`. -/
noncomputable def dualKernelConst (T : ℝ) (G : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ ∫ s in Set.Icc t T, |G s t| ^ 2) '' Set.Icc 0 T)

/-- Definitional unfolding of `dualKernelConst`. -/
theorem dualKernelConst_def (T : ℝ) (G : ℝ → ℝ → ℝ) :
    dualKernelConst T G = sSup ((fun t ↦ ∫ s in Set.Icc t T, |G s t| ^ 2) '' Set.Icc 0 T) := by rfl

/-- Under `IsAdmissibleDualKernel T G`, the dual slice `L²` energy set is bounded above. -/
theorem bddAbove_dualKernelConst_set {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleDualKernel T G) :
    BddAbove ((fun t ↦ ∫ s in Set.Icc t T, |G s t| ^ 2) '' Set.Icc 0 T) := by
  obtain ⟨M, hM⟩ := hG.2; exact ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact (hM t ht).2⟩

/-- Dual slice square-integrability of `s ↦ |G(s, t)|²` on `[t, T]`. -/
theorem integrableOn_dualKernel_sq {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleDualKernel T G)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : IntegrableOn (fun s ↦ |G s t| ^ 2) (Set.Icc t T) := by
  obtain ⟨_, hM⟩ := hG.2; exact (hM t ht).1

/-- Pointwise bound `∫_t^T |G(s, t)|² ds ≤ C_G^*` for `t ∈ [0, T]`. -/
theorem setIntegral_sq_le_dualKernelConst {T : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleDualKernel T G) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ s in Set.Icc t T, |G s t| ^ 2) ≤ dualKernelConst T G :=
  le_csSup (bddAbove_dualKernelConst_set hG) ⟨t, ht, rfl⟩

/-- Nonnegativity of `dualKernelConst T G` for `0 ≤ T` and dual-admissible `G`. -/
theorem dualKernelConst_nonneg {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleDualKernel T G) : 0 ≤ dualKernelConst T G :=
  (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _).trans
    (setIntegral_sq_le_dualKernelConst hG ⟨le_rfl, hT⟩)

/-- Pointwise absolute value preserves `IsAdmissibleKernel`. -/
theorem IsAdmissibleKernel.abs {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    IsAdmissibleKernel T (fun t s ↦ |G t s|) :=
  ⟨continuous_abs.measurable.comp hG.1, by simpa only [abs_abs] using hG.2⟩

@[simp]
theorem kernelConst_abs (T : ℝ) (G : ℝ → ℝ → ℝ) :
    kernelConst T (fun t s ↦ |G t s|) = kernelConst T G := by simp_rw [kernelConst, abs_abs]

/-- Pointwise absolute value preserves `IsAdmissibleDualKernel`. -/
theorem IsAdmissibleDualKernel.abs {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleDualKernel T G) :
    IsAdmissibleDualKernel T (fun t s ↦ |G t s|) :=
  ⟨continuous_abs.measurable.comp hG.1, by simpa only [abs_abs] using hG.2⟩

@[simp]
theorem dualKernelConst_abs (T : ℝ) (G : ℝ → ℝ → ℝ) :
    dualKernelConst T (fun t s ↦ |G t s|) = dualKernelConst T G := by
  simp_rw [dualKernelConst, abs_abs]

/-- Scalar multiplication preserves `IsAdmissibleKernel`. -/
theorem IsAdmissibleKernel.const_mul {T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (c : ℝ) : IsAdmissibleKernel T (fun t s ↦ c * G t s) := by
  obtain ⟨M, hM⟩ := hG.2
  refine ⟨hG.1.const_mul c, c ^ 2 * max M 0, fun t ht ↦ ?_⟩
  have heq : (fun s ↦ |c * G t s| ^ 2) = fun s ↦ c ^ 2 * |G t s| ^ 2 := by
    ext s; rw [abs_mul, mul_pow, sq_abs c]
  rw [heq, integral_const_mul]
  exact ⟨(hM t ht).1.const_mul _,
    mul_le_mul_of_nonneg_left ((hM t ht).2.trans (le_max_left M 0)) (sq_nonneg c)⟩

/-- Pointwise addition preserves `IsAdmissibleKernel`. -/
theorem IsAdmissibleKernel.add {T : ℝ} {G₁ G₂ : ℝ → ℝ → ℝ}
    (hG₁ : IsAdmissibleKernel T G₁) (hG₂ : IsAdmissibleKernel T G₂) :
    IsAdmissibleKernel T (fun t s ↦ G₁ t s + G₂ t s) := by
  obtain ⟨M₁, hM₁⟩ := hG₁.2; obtain ⟨M₂, hM₂⟩ := hG₂.2
  refine ⟨hG₁.1.add hG₂.1, 2 * (M₁ + M₂), fun t ht ↦ ?_⟩
  let cl : ℝ → Set.Icc (0 : ℝ) T := fun s ↦
    ⟨max 0 (min s T), ⟨le_max_left _ _, max_le (ht.1.trans ht.2) (min_le_right _ _)⟩⟩
  have hcl : Measurable cl := (measurable_const.max (measurable_id.min measurable_const)).subtype_mk
  have haesm : AEStronglyMeasurable (fun s ↦ |G₁ t s + G₂ t s| ^ 2)
      (volume.restrict (Set.Icc 0 t)) := by
    refine ((continuous_abs.measurable.comp ((hG₁.1.add hG₂.1).comp
      ((measurable_const (a := (⟨t, ht⟩ : Set.Icc 0 T))).prodMk
        hcl))).pow_const 2).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    have hcs : (cl s).1 = s := by
      dsimp only [cl]; rw [min_eq_left (hs.2.trans ht.2), max_eq_right hs.1]
    dsimp only [Function.comp_apply, Pi.add_apply]; rw [hcs]
  have hpt : ∀ s : ℝ, |G₁ t s + G₂ t s| ^ 2 ≤ 2 * (|G₁ t s| ^ 2 + |G₂ t s| ^ 2) := fun s ↦ by
    rw [sq_abs, sq_abs, sq_abs]; nlinarith [sq_nonneg (G₁ t s - G₂ t s)]
  have hdom : IntegrableOn (fun s ↦ 2 * (|G₁ t s| ^ 2 + |G₂ t s| ^ 2)) (Set.Icc 0 t) :=
    ((hM₁ t ht).1.add (hM₂ t ht).1).const_mul 2
  have hint : IntegrableOn (fun s ↦ |G₁ t s + G₂ t s| ^ 2) (Set.Icc 0 t) :=
    hdom.mono' haesm (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt s)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (hM₁ t ht).1 (hM₂ t ht).1]
  exact mul_le_mul_of_nonneg_left (add_le_add (hM₁ t ht).2 (hM₂ t ht).2) zero_le_two

/-- Pointwise subtraction preserves `IsAdmissibleKernel`. -/
theorem IsAdmissibleKernel.sub {T : ℝ} {G₁ G₂ : ℝ → ℝ → ℝ}
    (hG₁ : IsAdmissibleKernel T G₁) (hG₂ : IsAdmissibleKernel T G₂) :
    IsAdmissibleKernel T (fun t s ↦ G₁ t s - G₂ t s) := by
  let c : ℝ := -1
  have heq : (fun t s ↦ G₁ t s - G₂ t s) = fun t s ↦ G₁ t s + c * G₂ t s := by
    ext t s; simp [c]; ring
  rw [heq]; exact hG₁.add (hG₂.const_mul c)

end KernelFoundations

section VolterraRep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

private theorem ae_omega_ae_time {P : Measure Ω} [SFinite P]
    {Q : Set.Icc (0 : ℝ) T × Ω → Prop} (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) := by
  rw [ambMeasure_def] at hQ
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P)
      (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae hQ)

private theorem ae_ambMeasure_of_ae_omega_forall {P : Measure Ω}
    {Q : Set.Icc (0 : ℝ) T × Ω → Prop} (hQ : ∀ᵐ ω ∂P, ∀ t, Q (t, ω)) :
    ∀ᵐ p ∂(ambMeasure T P), Q p := by
  rw [ambMeasure_def]
  have hQ' : {ω | ∀ t, Q (t, ω)} ∈ ae P := hQ
  have hpre : ∀ᵐ p : Set.Icc (0 : ℝ) T × Ω ∂(timeMeasure T).prod P, ∀ t, Q (t, p.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).tendsto_ae hQ'
  exact hpre.mono fun p hp ↦ hp p.1

/-- Canonical progressively measurable representative of `u : ProgL2 ℱ P`. -/
noncomputable def progRep {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) (t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  @AEStronglyMeasurable.mk _ _ _ ℱ.progressive _ (ambMeasure T P) u
    (lpMeas.aestronglyMeasurable u) (t, ω)

/-- `progRep u` is progressively measurable with respect to `ℱ`. -/
theorem isProgressive_progRep {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) : MeasureTheory.IsProgressive ℱ (progRep u) :=
  (ℱ.measurable_progressive_iff (f := Function.uncurry (progRep u))).mp
    (lpMeas.aestronglyMeasurable u).stronglyMeasurable_mk.measurable

/-- `Function.uncurry (progRep u)` is jointly measurable on `[0, T] × Ω`. -/
theorem measurable_progRep {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) : Measurable (Function.uncurry (progRep u)) :=
  (lpMeas.aestronglyMeasurable u).stronglyMeasurable_mk.measurable.mono
    (progressive_le_prod ℱ) le_rfl

/-- `Function.uncurry (progRep u)` agrees `ambMeasure T P`-almost everywhere with `u`. -/
theorem progRep_ae_eq {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) :
    Function.uncurry (progRep u) =ᵐ[ambMeasure T P] (u : Set.Icc (0 : ℝ) T × Ω → ℝ) :=
  (lpMeas.aestronglyMeasurable u).ae_eq_mk.symm

private theorem integrable_progRep_sq {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) :
    Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ (progRep u p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) := by
  rw [← ambMeasure_def]
  exact ((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).ae_eq (progRep_ae_eq u).symm).integrable_sq

private theorem ae_pathL2Sq_eq_progRep {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [SFinite P] (u : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, pathL2Sq u ω = ∫ s : Set.Icc (0 : ℝ) T, (progRep u s ω) ^ 2 ∂(timeMeasure T) := by
  filter_upwards [ae_omega_ae_time (progRep_ae_eq u).symm] with ω hω
  rw [pathL2Sq_def]
  exact integral_congr_ae (hω.mono fun s hs ↦ by dsimp only [Function.uncurry] at hs ⊢; rw [hs])

private noncomputable def volterraRaw (G : ℝ → ℝ → ℝ) (v : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  ∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, G t.1 s.1 * v s ω ∂(timeMeasure T)

private theorem measurable_volterra_aux {γ : Type*} [MeasurableSpace γ]
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (t₀ : Set.Icc (0 : ℝ) T)
    {τ : γ → Set.Iic t₀} (hτ : Measurable τ) {w : Set.Iic t₀ × γ → ℝ} (hw : Measurable w) :
    Measurable (fun x : γ ↦ ∫ s : Set.Icc (0 : ℝ) T in Set.Iic (τ x).1,
      G (τ x).1.1 s.1 * (if hs : s ∈ Set.Iic t₀ then w (⟨s, hs⟩, x) else 0) ∂(timeMeasure T)) := by
  let μ₀ : Measure (Set.Iic t₀) := Measure.comap Subtype.val (timeMeasure T)
  have : IsFiniteMeasure μ₀ := ⟨by
    rw [comap_subtype_coe_apply measurableSet_Iic, image_univ, Subtype.range_coe]
    exact measure_lt_top (timeMeasure T) _⟩
  let F : γ × Set.Iic t₀ → ℝ := fun q ↦
    if q.2 ≤ τ q.1 then G (τ q.1).1.1 q.2.1.1 * w (q.2, q.1) else 0
  have hF : Measurable F :=
    Measurable.ite
      (measurableSet_le measurable_snd (hτ.comp measurable_fst))
      ((hG.1.comp ((measurable_subtype_coe.comp (hτ.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp measurable_snd))).mul
        (hw.comp (measurable_snd.prodMk measurable_fst)))
      measurable_const
  have heq : (fun x : γ ↦ ∫ s : Set.Icc (0 : ℝ) T in Set.Iic (τ x).1,
      G (τ x).1.1 s.1 * (if hs : s ∈ Set.Iic t₀ then w (⟨s, hs⟩, x) else 0) ∂(timeMeasure T)) =
      fun x : γ ↦ ∫ r : Set.Iic t₀, F (x, r) ∂μ₀ := by
    ext x
    have hset : (Set.Iic (τ x).1 : Set (Set.Icc (0 : ℝ) T)) = Set.Iic (τ x).1 ∩ Set.Iic t₀ := by
      ext s; exact ⟨fun hs ↦ ⟨hs, hs.trans (τ x).2⟩, fun hs ↦ hs.1⟩
    rw [hset, ← Measure.restrict_restrict measurableSet_Iic,
      ← integral_indicator measurableSet_Iic, ← integral_subtype_comap measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    dsimp only [F]
    have hr₀ : r.1 ∈ Set.Iic t₀ := r.2
    by_cases hr : r ≤ τ x
    · have hr' : r.1 ∈ Set.Iic (τ x).1 := hr
      rw [indicator_of_mem hr', dite_eq_left_of_eq_true (eq_true hr₀)]; simp only [hr, ↓reduceIte]
    · have hr' : r.1 ∉ Set.Iic (τ x).1 := hr
      rw [indicator_of_notMem hr']; simp only [hr, ↓reduceIte]
  rw [heq]; exact hF.stronglyMeasurable.integral_prod_right'.measurable

private theorem isProgressive_volterraRaw (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {v : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hv : MeasureTheory.IsProgressive ℱ v) :
    MeasureTheory.IsProgressive ℱ (volterraRaw G v) := by
  intro t₀
  have hm := @measurable_volterra_aux T (Set.Iic t₀ × Ω)
    (Subtype.instMeasurableSpace.prod (ℱ t₀)) G hG t₀ Prod.fst
    (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ t₀)) (fun q ↦ v q.1.1 q.2.2)
    ((hv t₀).comp (measurable_fst.prodMk
      (@measurable_snd _ _ Subtype.instMeasurableSpace (ℱ t₀) |>.comp measurable_snd)))
  have heq : (fun p : Set.Iic t₀ × Ω ↦ ∫ s : Set.Icc (0 : ℝ) T in Set.Iic p.1.1,
      G p.1.1.1 s.1 * (if hs : s ∈ Set.Iic t₀ then v s p.2 else 0) ∂(timeMeasure T)) =
      fun p ↦ volterraRaw G v p.1.1 p.2 := by
    ext p; refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hs₀ : s ∈ Set.Iic t₀ := hs.trans p.1.2
    simp [hs₀]
  rwa [heq] at hm

private theorem volterraRaw_sq_le {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {f : Set.Icc (0 : ℝ) T → ℝ} (hf_m : Measurable f)
    (hf_sq : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure T)) (t : Set.Icc (0 : ℝ) T) :
    (∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, G t.1 s.1 * f s ∂(timeMeasure T)) ^ 2 ≤
      kernelConst T G * ∫ s : Set.Icc (0 : ℝ) T, (f s) ^ 2 ∂(timeMeasure T) := by
  have hG_t_m : Measurable (fun s : Set.Icc (0 : ℝ) T ↦ G t.1 s.1) :=
    hG.1.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hG_t_sq : Integrable (fun s : Set.Icc (0 : ℝ) T ↦ (G t.1 s.1) ^ 2)
      ((timeMeasure T).restrict (Set.Iic t)) := by
    simpa only [IntegrableOn, sq_abs] using
      integrableOn_Iic_timeMeasure t (integrableOn_kernel_sq hG t.2)
  have hG_le : (∫ s : Set.Icc (0 : ℝ) T, (G t.1 s.1) ^ 2 ∂(timeMeasure T).restrict (Set.Iic t)) ≤
      kernelConst T G := by
    have heq : (∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, (G t.1 s.1) ^ 2 ∂(timeMeasure T)) =
        ∫ s in Set.Icc (0 : ℝ) t.1, |G t.1 s| ^ 2 := by
      rw [setIntegral_Iic_timeMeasure t (fun s ↦ (G t.1 s) ^ 2)]; simp_rw [sq_abs]
    exact heq.trans_le (setIntegral_sq_le_kernelConst hG t.2)
  have hf_le := setIntegral_le_integral (s := Set.Iic t) hf_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (sq_integral_mul_le hG_t_m.aestronglyMeasurable hf_m.aestronglyMeasurable
    hG_t_sq hf_sq.integrableOn).trans
    (mul_le_mul hG_le hf_le (integral_nonneg fun _ ↦ sq_nonneg _)
      ((integral_nonneg fun _ ↦ sq_nonneg _).trans hG_le))

private theorem slice_volterraRaw_sq_bound (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {v : Set.Icc (0 : ℝ) T → Ω → ℝ} (hv_prog : MeasureTheory.IsProgressive ℱ v) {ω : Ω}
    (hω : Integrable (fun s : Set.Icc (0 : ℝ) T ↦ (v s ω) ^ 2) (timeMeasure T)) :
    Integrable (fun t : Set.Icc (0 : ℝ) T ↦ (volterraRaw G v t ω) ^ 2) (timeMeasure T) ∧
      (∫ t : Set.Icc (0 : ℝ) T, (volterraRaw G v t ω) ^ 2 ∂(timeMeasure T)) ≤
        T * kernelConst T G * ∫ s : Set.Icc (0 : ℝ) T, (v s ω) ^ 2 ∂(timeMeasure T) := by
  have hv_m := ((ℱ.measurable_progressive_iff (f := Function.uncurry v)).mpr hv_prog).mono
    (progressive_le_prod ℱ) le_rfl
  have hraw_m := ((ℱ.measurable_progressive_iff (f := Function.uncurry (volterraRaw G v))).mpr
    (isProgressive_volterraRaw ℱ hG hv_prog)).mono (progressive_le_prod ℱ) le_rfl
  have hpt : ∀ t : Set.Icc (0 : ℝ) T, (volterraRaw G v t ω) ^ 2 ≤
      kernelConst T G * ∫ s : Set.Icc (0 : ℝ) T, (v s ω) ^ 2 ∂(timeMeasure T) := fun t ↦
    volterraRaw_sq_le hG (hv_m.comp (measurable_id.prodMk (measurable_const (a := ω)))) hω t
  let Cω : ℝ := kernelConst T G * ∫ s : Set.Icc (0 : ℝ) T, (v s ω) ^ 2 ∂(timeMeasure T)
  have hint := (integrable_const (μ := timeMeasure T) Cω).mono'
    ((hraw_m.comp
      (measurable_id.prodMk (measurable_const (a := ω)))).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      change ‖(volterraRaw G v t ω) ^ 2‖ ≤ Cω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
  refine ⟨hint, (integral_mono hint (integrable_const (μ := timeMeasure T) Cω) hpt).trans_eq ?_⟩
  rw [integral_const, smul_eq_mul, timeMeasure_univ hT, mul_assoc]

private theorem memLp_volterraRaw (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [SFinite P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {v : Set.Icc (0 : ℝ) T → Ω → ℝ} (hv_prog : MeasureTheory.IsProgressive ℱ v)
    (hv_mem : MemLp (Function.uncurry v) 2 (ambMeasure T P)) :
    MemLp (Function.uncurry (volterraRaw G v)) 2 (ambMeasure T P) := by
  by_cases hT : 0 ≤ T
  swap
  · exact (MemLp.zero (ε := ℝ) (p := 2) (μ := ambMeasure T P)).ae_eq
      (Eventually.of_forall fun p ↦ False.elim (hT (p.1.2.1.trans p.1.2.2)))
  have hv_sq : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ (v p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) := by rw [← ambMeasure_def]; exact hv_mem.integrable_sq
  have hraw_m := ((ℱ.measurable_progressive_iff (f := Function.uncurry (volterraRaw G v))).mpr
    (isProgressive_volterraRaw ℱ hG hv_prog)).mono (progressive_le_prod ℱ) le_rfl
  refine memLp_uncurry_two_of_iterated (isProgressive_volterraRaw ℱ hG hv_prog)
    (hv_sq.prod_left_ae.mono fun _ hω ↦ (slice_volterraRaw_sq_bound ℱ hT hG hv_prog hω).1) ?_
  refine ((hv_sq.integral_prod_right).const_mul (T * kernelConst T G)).mono'
    ((hraw_m.pow_const 2).stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
  filter_upwards [hv_sq.prod_left_ae] with ω hω
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (slice_volterraRaw_sq_bound ℱ hT hG hv_prog hω).2

end VolterraRep

section VolterraSFinite

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
  (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]

private noncomputable def volterraProgL2 {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  mkProgL2 (volterraRaw G (progRep u))
    (isProgressive_volterraRaw ℱ hG (isProgressive_progRep u))
    (memLp_volterraRaw ℱ P hG (isProgressive_progRep u)
      ((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).ae_eq (progRep_ae_eq u).symm))

private theorem volterraProgL2_coeFn {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) :
    (volterraProgL2 ℱ P hG u : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      Function.uncurry (volterraRaw G (progRep u)) := mkProgL2_coeFn _ _ _

private theorem ae_pathL2Sq_volterraProgL2_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) (u : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, pathL2Sq (volterraProgL2 ℱ P hG u) ω ≤ T * kernelConst T G * pathL2Sq u ω := by
  filter_upwards [ae_omega_ae_time (volterraProgL2_coeFn ℱ P hG u), ae_pathL2Sq_eq_progRep u,
    (integrable_progRep_sq u).prod_left_ae] with ω hωgu hpu hωsq
  have hlhs : pathL2Sq (volterraProgL2 ℱ P hG u) ω =
      ∫ t : Set.Icc (0 : ℝ) T, (volterraRaw G (progRep u) t ω) ^ 2 ∂(timeMeasure T) := by
    rw [pathL2Sq_def]
    exact integral_congr_ae (hωgu.mono fun t ht ↦ by dsimp only [Function.uncurry] at ht ⊢; rw [ht])
  rw [hlhs, hpu]; exact (slice_volterraRaw_sq_bound ℱ hT hG (isProgressive_progRep u) hωsq).2

/-- Forward Volterra integral operator `𝐆 : ProgL2 ℱ P →L[ℝ] ProgL2 ℱ P`
(`\label{def:admissible_kernel}`). -/
noncomputable def volterraOp {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    ProgL2 ℱ P →L[ℝ] ProgL2 ℱ P :=
  LinearMap.mkContinuous
    { toFun := volterraProgL2 ℱ P hG
      map_add' := fun u v ↦ by
        rw [progL2_ext_ae]
        have hadd_ae := (progRep_ae_eq (u + v)).trans
          ((Lp.coeFn_add (u : Lp ℝ 2 (ambMeasure T P)) (v : Lp ℝ 2 (ambMeasure T P))).trans
            ((progRep_ae_eq u).add (progRep_ae_eq v)).symm)
        have hfiber : Function.uncurry (volterraRaw G (progRep (u + v))) =ᵐ[ambMeasure T P]
            Function.uncurry (volterraRaw G (progRep u)) +
              Function.uncurry (volterraRaw G (progRep v)) := by
          refine ae_ambMeasure_of_ae_omega_forall ?_
          filter_upwards [ae_omega_ae_time hadd_ae, (integrable_progRep_sq u).prod_left_ae,
            (integrable_progRep_sq v).prod_left_ae] with ω hω huω hvω t
          have hint : ∀ (w : ProgL2 ℱ P),
              Integrable (fun s ↦ (progRep w s ω) ^ 2) (timeMeasure T) →
              Integrable (fun s : Set.Icc (0 : ℝ) T ↦ G t.1 s.1 * progRep w s ω)
                ((timeMeasure T).restrict (Set.Iic t)) := fun w hwω ↦
            integrable_mul_of_sq
              (hG.1.comp ((measurable_const (a := t)).prodMk measurable_id)).aestronglyMeasurable
              ((measurable_progRep w).comp (measurable_id.prodMk (measurable_const (a := ω)))
                |>.aestronglyMeasurable)
              (by simpa only [IntegrableOn, sq_abs] using
                integrableOn_Iic_timeMeasure t (integrableOn_kernel_sq hG t.2))
              hwω.integrableOn
          change volterraRaw G (progRep (u + v)) t ω =
            volterraRaw G (progRep u) t ω + volterraRaw G (progRep v) t ω
          dsimp only [volterraRaw]
          rw [← integral_add (hint u huω) (hint v hvω)]
          exact integral_congr_ae (ae_restrict_of_ae (hω.mono fun s hs ↦ by
            dsimp only [Function.uncurry, Pi.add_apply] at hs ⊢; rw [hs, mul_add]))
        exact (volterraProgL2_coeFn ℱ P hG (u + v)).trans
          (hfiber.trans (((volterraProgL2_coeFn ℱ P hG u).add
            (volterraProgL2_coeFn ℱ P hG v)).symm.trans (Lp.coeFn_add _ _).symm))
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]; rw [progL2_ext_ae]
        have hsmul_ae : Function.uncurry (progRep (c • u)) =ᵐ[ambMeasure T P]
            fun p ↦ c * progRep u p.1 p.2 :=
          (progRep_ae_eq (c • u)).trans ((Lp.coeFn_smul c (u : Lp ℝ 2 (ambMeasure T P))).trans
            ((progRep_ae_eq u).symm.mono fun p hp ↦ by
              dsimp only [Pi.smul_apply, smul_eq_mul, Function.uncurry] at hp ⊢; rw [hp]))
        have hfiber : Function.uncurry (volterraRaw G (progRep (c • u))) =ᵐ[ambMeasure T P]
            c • Function.uncurry (volterraRaw G (progRep u)) := by
          refine ae_ambMeasure_of_ae_omega_forall ?_
          filter_upwards [ae_omega_ae_time hsmul_ae] with ω hω t
          change volterraRaw G (progRep (c • u)) t ω = c * volterraRaw G (progRep u) t ω
          dsimp only [volterraRaw]
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_restrict_of_ae (hω.mono fun s hs ↦ by
            dsimp only [Function.uncurry] at hs ⊢; rw [hs]; ring))
        exact (volterraProgL2_coeFn ℱ P hG (c • u)).trans
          (hfiber.trans (((volterraProgL2_coeFn ℱ P hG u).const_smul c).symm.trans
            (Lp.coeFn_smul c _).symm)) }
    (Real.sqrt (max (T * kernelConst T G) 0)) (fun u ↦ by
      change ‖volterraProgL2 ℱ P hG u‖ ≤ _
      by_cases hT : 0 ≤ T
      · have hC : 0 ≤ T * kernelConst T G := mul_nonneg hT (kernelConst_nonneg hT hG)
        rw [max_eq_left hC]
        have hsq : ‖volterraProgL2 ℱ P hG u‖ ^ 2 ≤ T * kernelConst T G * ‖u‖ ^ 2 := by
          rw [← integral_pathL2Sq_eq_norm_sq, ← integral_pathL2Sq_eq_norm_sq u,
            ← integral_const_mul]
          exact integral_mono_ae (integrable_pathL2Sq _) ((integrable_pathL2Sq u).const_mul _)
            (ae_pathL2Sq_volterraProgL2_le ℱ P hT hG u)
        exact (Real.le_sqrt_of_sq_le hsq).trans_eq <| by
          rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg u)]
      · have hgu0 : volterraProgL2 ℱ P hG u = 0 := by
          rw [progL2_ext_ae]
          exact Eventually.of_forall fun p ↦ False.elim (hT (p.1.2.1.trans p.1.2.2))
        rw [hgu0, norm_zero]; positivity)

private theorem volterraOp_ae_eq_raw {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) :
    (volterraOp ℱ P hG u : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      Function.uncurry (volterraRaw G (progRep u)) := volterraProgL2_coeFn ℱ P hG u

/-- Almost-everywhere evaluation formula for `volterraOp` on `[0, t]`. -/
theorem volterraOp_coeFn {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (u : ProgL2 ℱ P) :
    (volterraOp ℱ P hG u : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ ∫ s in Set.Icc (0 : ℝ) p.1.1, G p.1.1 s * evalProg u s p.2 := by
  refine (volterraOp_ae_eq_raw ℱ P hG u).trans (ae_ambMeasure_of_ae_omega_forall ?_)
  filter_upwards [ae_omega_ae_time (progRep_ae_eq u)] with ω hω t
  have h1 : volterraRaw G (progRep u) t ω =
      ∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, G t.1 s.1 * evalProg u s.1 ω ∂(timeMeasure T) :=
    integral_congr_ae (ae_restrict_of_ae (hω.mono fun s hs ↦ by
      dsimp only [Function.uncurry] at hs; simp [hs]))
  exact h1.trans (setIntegral_Iic_timeMeasure t (fun s ↦ G t.1 s * evalProg u s ω))

/-- Norm bound `‖𝐆 u‖ ≤ √(T C_G) ‖u‖` on `ProgL2 ℱ P`
(`\label{eq:estimate_on_admissible_G_operator}`). -/
theorem norm_volterraOp_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) : ‖volterraOp ℱ P hG u‖ ≤ Real.sqrt (T * kernelConst T G) * ‖u‖ := by
  have hC : 0 ≤ T * kernelConst T G := mul_nonneg hT (kernelConst_nonneg hT hG)
  have hop : ‖volterraOp ℱ P hG‖ ≤ Real.sqrt (T * kernelConst T G) := by
    rw [volterraOp]; simpa only [max_eq_left hC] using
      LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  exact ((volterraOp ℱ P hG).le_opNorm u).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

/-- Squared `L²` operator bound `‖𝐆 u‖² ≤ T C_G ‖u‖²`
(`\label{eq:estimate_on_admissible_G_operator}`). -/
theorem norm_volterraOp_sq_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) : ‖volterraOp ℱ P hG u‖ ^ 2 ≤ T * kernelConst T G * ‖u‖ ^ 2 := by
  have hC : 0 ≤ T * kernelConst T G := mul_nonneg hT (kernelConst_nonneg hT hG)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_volterraOp_le ℱ P hT hG u) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hC])

/-- Pathwise `L²([0, T])` bound `pathL2Sq (𝐆 u) ω ≤ T C_G pathL2Sq u ω` for `P`-almost every `ω`.
-/
theorem ae_pathL2Sq_volterraOp_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, pathL2Sq (volterraOp ℱ P hG u) ω ≤ T * kernelConst T G * pathL2Sq u ω :=
  ae_pathL2Sq_volterraProgL2_le ℱ P hT hG u

/-- Pathwise weighted Cauchy–Schwarz bound `∫_0^T ((𝐆 v)(t, ω))² u(t, ω)² dt ≤ C_G ‖v(ω)‖² ‖u(ω)‖²`
holding for `P`-almost every `ω`. -/
theorem ae_integral_volterraOp_sq_mul_le {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (v u : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P,
      (∫ t : Set.Icc (0 : ℝ) T,
        ((volterraOp ℱ P hG v : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 *
          ((u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 ∂(timeMeasure T)) ≤
        kernelConst T G * pathL2Sq v ω * pathL2Sq u ω := by
  have hraw_m :=
    ((ℱ.measurable_progressive_iff (f := Function.uncurry (volterraRaw G (progRep v)))).mpr
      (isProgressive_volterraRaw ℱ hG (isProgressive_progRep v))).mono
      (progressive_le_prod ℱ) le_rfl
  filter_upwards [ae_omega_ae_time (volterraOp_ae_eq_raw ℱ P hG v), ae_pathL2Sq_eq_progRep v,
    ae_pathL2Sq_eq_progRep u, ae_omega_ae_time (progRep_ae_eq u).symm,
    (integrable_progRep_sq v).prod_left_ae, (integrable_progRep_sq u).prod_left_ae]
    with ω hωgv hpv hpu hωu hvω huω
  have hlhs : (∫ t : Set.Icc (0 : ℝ) T,
      ((volterraOp ℱ P hG v : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 *
        ((u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 ∂(timeMeasure T)) =
      ∫ t : Set.Icc (0 : ℝ) T,
        (volterraRaw G (progRep v) t ω) ^ 2 * (progRep u t ω) ^ 2 ∂(timeMeasure T) :=
    integral_congr_ae ((hωgv.and hωu).mono fun t ⟨htv, htu⟩ ↦ by
      dsimp only [Function.uncurry] at htv htu ⊢; rw [htv, htu])
  rw [hlhs, hpv, hpu]
  have hpt : ∀ t : Set.Icc (0 : ℝ) T,
      (volterraRaw G (progRep v) t ω) ^ 2 * (progRep u t ω) ^ 2 ≤
        (kernelConst T G * ∫ s : Set.Icc (0 : ℝ) T, (progRep v s ω) ^ 2 ∂(timeMeasure T)) *
          (progRep u t ω) ^ 2 := fun t ↦
    mul_le_mul_of_nonneg_right
      (volterraRaw_sq_le hG ((measurable_progRep v).comp (measurable_id.prodMk measurable_const))
        hvω t) (sq_nonneg _)
  have hdom := huω.const_mul
    (kernelConst T G * ∫ s : Set.Icc (0 : ℝ) T, (progRep v s ω) ^ 2 ∂(timeMeasure T))
  have hint := hdom.mono'
    ((((hraw_m.comp (measurable_id.prodMk (measurable_const (a := ω)))).pow_const 2).mul
      (((measurable_progRep u).comp (measurable_id.prodMk (measurable_const (a := ω)))).pow_const
        2))).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      change ‖(volterraRaw G (progRep v) t ω) ^ 2 * (progRep u t ω) ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpt t)
  exact (integral_mono hint hdom hpt).trans_eq (integral_const_mul _ _)

/-- Additivity of `volterraOp` with respect to the Volterra kernel. -/
theorem volterraOp_add_kernel {G₁ G₂ : ℝ → ℝ → ℝ} (hG₁ : IsAdmissibleKernel T G₁)
    (hG₂ : IsAdmissibleKernel T G₂) :
    volterraOp ℱ P (hG₁.add hG₂) = volterraOp ℱ P hG₁ + volterraOp ℱ P hG₂ := by
  ext1 u; rw [add_apply, progL2_ext_ae]
  have hfiber : Function.uncurry (volterraRaw (fun t s ↦ G₁ t s + G₂ t s) (progRep u)) =ᵐ[
      ambMeasure T P]
      Function.uncurry (volterraRaw G₁ (progRep u)) +
        Function.uncurry (volterraRaw G₂ (progRep u)) := by
    refine ae_ambMeasure_of_ae_omega_forall ?_
    filter_upwards [(integrable_progRep_sq u).prod_left_ae] with ω huω t
    have hint : ∀ {G : ℝ → ℝ → ℝ}, IsAdmissibleKernel T G →
        Integrable (fun s : Set.Icc (0 : ℝ) T ↦ G t.1 s.1 * progRep u s ω)
          ((timeMeasure T).restrict (Set.Iic t)) := fun {G} hG ↦
      integrable_mul_of_sq
        (hG.1.comp ((measurable_const (a := t)).prodMk measurable_id)).aestronglyMeasurable
        ((measurable_progRep u).comp
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
        (by simpa only [IntegrableOn, sq_abs] using
          integrableOn_Iic_timeMeasure t (integrableOn_kernel_sq hG t.2))
        huω.integrableOn
    change volterraRaw (fun t s ↦ G₁ t s + G₂ t s) (progRep u) t ω =
      volterraRaw G₁ (progRep u) t ω + volterraRaw G₂ (progRep u) t ω
    dsimp only [volterraRaw]
    simp_rw [add_mul]; exact integral_add (hint hG₁) (hint hG₂)
  exact (volterraOp_ae_eq_raw ℱ P (hG₁.add hG₂) u).trans
    (hfiber.trans (((volterraOp_ae_eq_raw ℱ P hG₁ u).add
      (volterraOp_ae_eq_raw ℱ P hG₂ u)).symm.trans (Lp.coeFn_add _ _).symm))

/-- Scalar-kernel linearity of `volterraOp`. -/
theorem volterraOp_const_mul_kernel {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (c : ℝ) :
    volterraOp ℱ P (hG.const_mul c) = c • volterraOp ℱ P hG := by
  ext1 u; rw [smul_apply, progL2_ext_ae]
  have hfiber : Function.uncurry (volterraRaw (fun t s ↦ c * G t s) (progRep u)) =ᵐ[ambMeasure T P]
      c • Function.uncurry (volterraRaw G (progRep u)) := Eventually.of_forall fun ⟨t, ω⟩ ↦ by
    change volterraRaw (fun t s ↦ c * G t s) (progRep u) t ω = c * volterraRaw G (progRep u) t ω
    dsimp only [volterraRaw]
    simp_rw [mul_assoc]; exact integral_const_mul c _
  exact (volterraOp_ae_eq_raw ℱ P (hG.const_mul c) u).trans
    (hfiber.trans (((volterraOp_ae_eq_raw ℱ P hG u).const_smul c).symm.trans
      (Lp.coeFn_smul c _).symm))

/-- Subtractitivity of `volterraOp` with respect to the Volterra kernel. -/
theorem volterraOp_sub_kernel {G₁ G₂ : ℝ → ℝ → ℝ} (hG₁ : IsAdmissibleKernel T G₁)
    (hG₂ : IsAdmissibleKernel T G₂) :
    volterraOp ℱ P (hG₁.sub hG₂) = volterraOp ℱ P hG₁ - volterraOp ℱ P hG₂ := by
  let c : ℝ := -1
  have heq : (fun t s ↦ G₁ t s - G₂ t s) = fun t s ↦ G₁ t s + c * G₂ t s := by
    ext t s; simp [c]; ring
  have hcongr : ∀ {K₁ K₂ : ℝ → ℝ → ℝ} (hK : K₁ = K₂) (hK₁ : IsAdmissibleKernel T K₁)
      (hK₂ : IsAdmissibleKernel T K₂), volterraOp ℱ P hK₁ = volterraOp ℱ P hK₂ := by
    rintro K _ rfl _ _; rfl
  rw [hcongr heq (hG₁.sub hG₂) (hG₁.add (hG₂.const_mul c)),
    volterraOp_add_kernel ℱ P hG₁ (hG₂.const_mul c), volterraOp_const_mul_kernel ℱ P hG₂ c]
  simp [c, sub_eq_add_neg]

local instance instCompleteSpaceProgL2Volterra
    {ℱ₀ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P₀ : Measure Ω} :
    CompleteSpace (ProgL2 ℱ₀ P₀) := completeSpace_progL2 ℱ₀ P₀

/-- Adjoint Volterra operator `𝐆^* : ProgL2 ℱ P →L[ℝ] ProgL2 ℱ P` realized as the Hilbert space
adjoint of `volterraOp` (`\label{eq:dual_operator_def}`). -/
noncomputable def volterraAdjoint {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    ProgL2 ℱ P →L[ℝ] ProgL2 ℱ P :=
  ContinuousLinearMap.adjoint (volterraOp ℱ P hG)

theorem volterraAdjoint_def {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    volterraAdjoint ℱ P hG = ContinuousLinearMap.adjoint (volterraOp ℱ P hG) := by rfl

/-- Adjoint pairing identity `⟪𝐆 v, u⟫ = ⟪v, 𝐆^* u⟫` (`\label{eq:dual_operator_def}`). -/
theorem inner_volterraOp_eq_volterraAdjoint {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (v u : ProgL2 ℱ P) :
    ⟪volterraOp ℱ P hG v, u⟫_ℝ = ⟪v, volterraAdjoint ℱ P hG u⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right (volterraOp ℱ P hG) v u).symm

/-- Norm bound `‖𝐆^* u‖ ≤ √(T C_G) ‖u‖` (`\label{eq:estimate_on_adjoint}`). -/
theorem norm_volterraAdjoint_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) : ‖volterraAdjoint ℱ P hG u‖ ≤ Real.sqrt (T * kernelConst T G) * ‖u‖ := by
  have hop : ‖volterraAdjoint ℱ P hG‖ ≤ Real.sqrt (T * kernelConst T G) := by
    rw [volterraAdjoint, ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_volterraOp_le ℱ P hT hG)
  exact ((volterraAdjoint ℱ P hG).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

/-- Squared norm bound `‖𝐆^* u‖² ≤ T C_G ‖u‖²` (`\label{eq:estimate_on_adjoint}`). -/
theorem norm_volterraAdjoint_sq_le (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) : ‖volterraAdjoint ℱ P hG u‖ ^ 2 ≤ T * kernelConst T G * ‖u‖ ^ 2 := by
  have hC : 0 ≤ T * kernelConst T G := mul_nonneg hT (kernelConst_nonneg hT hG)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_volterraAdjoint_le ℱ P hT hG u) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hC])

/-- Additivity of `volterraAdjoint` with respect to the Volterra kernel. -/
theorem volterraAdjoint_add_kernel {G₁ G₂ : ℝ → ℝ → ℝ} (hG₁ : IsAdmissibleKernel T G₁)
    (hG₂ : IsAdmissibleKernel T G₂) :
    volterraAdjoint ℱ P (hG₁.add hG₂) = volterraAdjoint ℱ P hG₁ + volterraAdjoint ℱ P hG₂ := by
  rw [volterraAdjoint, volterraAdjoint, volterraAdjoint, volterraOp_add_kernel, map_add]

/-- Subtractitivity of `volterraAdjoint` with respect to the Volterra kernel. -/
theorem volterraAdjoint_sub_kernel {G₁ G₂ : ℝ → ℝ → ℝ} (hG₁ : IsAdmissibleKernel T G₁)
    (hG₂ : IsAdmissibleKernel T G₂) :
    volterraAdjoint ℱ P (hG₁.sub hG₂) = volterraAdjoint ℱ P hG₁ - volterraAdjoint ℱ P hG₂ := by
  rw [volterraAdjoint, volterraAdjoint, volterraAdjoint, volterraOp_sub_kernel, map_sub]

/-- Positive semi-definiteness of a Volterra propagator `𝐆` on `ProgL2 ℱ P`
(`\label{eq:sdp_operator_def}`). -/
def IsPosSemidefKernel {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) : Prop :=
  ∀ u : ProgL2 ℱ P, 0 ≤ ⟪u, volterraOp ℱ P hG u⟫_ℝ

@[simp]
theorem isPosSemidefKernel_iff {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    IsPosSemidefKernel ℱ P hG ↔ ∀ u : ProgL2 ℱ P, 0 ≤ ⟪u, volterraOp ℱ P hG u⟫_ℝ := by rfl

/-- Symmetrized quadratic form identity `⟪u, (𝐆 + 𝐆^*) u⟫ = 2 ⟪u, 𝐆 u⟫`. -/
theorem inner_add_volterraAdjoint_self {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (u : ProgL2 ℱ P) :
    ⟪u, (volterraOp ℱ P hG + volterraAdjoint ℱ P hG) u⟫_ℝ = 2 * ⟪u, volterraOp ℱ P hG u⟫_ℝ := by
  rw [add_apply, inner_add_right, ← inner_volterraOp_eq_volterraAdjoint,
    real_inner_comm (volterraOp ℱ P hG u) u, two_mul]

/-- Equivalence `⟪u, 𝐆 u⟫ ≥ 0 ∀ u ↔ ⟪u, (𝐆 + 𝐆^*) u⟫ ≥ 0 ∀ u` (`\label{eq:sdp_operator_def}`). -/
theorem isPosSemidefKernel_iff_add_adjoint {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) :
    IsPosSemidefKernel ℱ P hG ↔
      ∀ u : ProgL2 ℱ P, 0 ≤ ⟪u, (volterraOp ℱ P hG + volterraAdjoint ℱ P hG) u⟫_ℝ := by
  simp_rw [IsPosSemidefKernel, inner_add_volterraAdjoint_self]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ mul_nonneg zero_le_two h,
    fun h ↦ nonneg_of_mul_nonneg_right h zero_lt_two⟩

end VolterraSFinite

section VolterraAdjointSlice

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

private noncomputable def backwardRaw (G : ℝ → ℝ → ℝ) (v : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (p : Set.Icc (0 : ℝ) T × Ω) : ℝ :=
  ∫ s : Set.Icc (0 : ℝ) T in Set.Ici p.1, G s.1 p.1.1 * v s p.2 ∂(timeMeasure T)

private theorem backward_l1_fubini (hT : 0 ≤ T) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {f : Set.Icc (0 : ℝ) T → ℝ} (hf_m : Measurable f)
    (hf_sq : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure T)) :
    let J : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → ℝ :=
      fun q ↦ if q.2 ≤ q.1 then G q.1.1 q.2.1 * f q.1 else 0
    Integrable J ((timeMeasure T).prod (timeMeasure T)) ∧
      (∫ q, ‖J q‖ ∂((timeMeasure T).prod (timeMeasure T))) ≤
        Real.sqrt (T * kernelConst T G) * ∫ s, |f s| ∂(timeMeasure T) := by
  intro J; let μ := timeMeasure T
  have hf_abs : Integrable (fun s ↦ |f s|) μ :=
    ((memLp_two_iff_integrable_sq hf_m.aestronglyMeasurable).mpr hf_sq).integrable one_le_two
      |>.norm
  have hJ_m : Measurable J :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hG.1.mul (hf_m.comp measurable_fst)) measurable_const
  have hG_l1 : ∀ s : Set.Icc (0 : ℝ) T,
      Integrable (fun t : Set.Icc (0 : ℝ) T ↦ |G s.1 t.1|) (μ.restrict (Set.Iic s)) ∧
        (∫ t : Set.Icc (0 : ℝ) T, |G s.1 t.1| ∂μ.restrict (Set.Iic s)) ≤
          Real.sqrt (T * kernelConst T G) := fun s ↦ by
    have hm : Measurable (fun t : Set.Icc (0 : ℝ) T ↦ |G s.1 t.1|) :=
      continuous_abs.measurable.comp (hG.1.comp ((measurable_const (a := s)).prodMk measurable_id))
    have hsq := integrableOn_Iic_timeMeasure s (integrableOn_kernel_sq hG s.2)
    have hle := (setIntegral_Iic_timeMeasure s (fun t ↦ |G s.1 t| ^ 2)).trans_le
      (setIntegral_sq_le_kernelConst hG s.2)
    have hint1 := integrable_mul_of_sq (f := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      hm.aestronglyMeasurable (integrable_const _) hsq
    have hcs := sq_integral_mul_le (μ := μ.restrict (Set.Iic s)) (f := fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const hm.aestronglyMeasurable (integrable_const _) hsq
    simp only [one_mul, one_pow] at hint1 hcs
    have hb : (∫ _ : Set.Icc (0 : ℝ) T in Set.Iic s, (1 : ℝ) ∂μ) ≤ T :=
      (setIntegral_le_integral (integrable_const (μ := μ) (1 : ℝ))
        (Eventually.of_forall fun _ ↦ zero_le_one)).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_one]; exact timeMeasure_univ hT)
    exact ⟨hint1, Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul hb hle
      (integral_nonneg fun _ ↦ sq_nonneg _) hT))⟩
  have hrow_norm : ∀ s : Set.Icc (0 : ℝ) T, (∫ t, ‖J (s, t)‖ ∂μ) =
      |f s| * ∫ t : Set.Icc (0 : ℝ) T, |G s.1 t.1| ∂μ.restrict (Set.Iic s) := fun s ↦ by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ≤ s
    · simp [J, ht, mul_comm]
    · simp [J, ht]
  have hJ_int : Integrable J (μ.prod μ) := by
    rw [integrable_prod_iff hJ_m.aestronglyMeasurable]; refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · have heq : (fun t ↦ J (s, t)) =
          fun t ↦ f s * (Set.Iic s).indicator (fun q : Set.Icc (0 : ℝ) T ↦ G s.1 q.1) t := by
        ext t; by_cases ht : t ≤ s
        · simp [J, ht, mul_comm]
        · simp [J, ht]
      rw [heq]; refine Integrable.const_mul ?_ (f s)
      rw [integrable_indicator_iff measurableSet_Iic]
      exact (hG_l1 s).1.mono'
        (hG.1.comp ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ le_rfl)
    · refine (hf_abs.const_mul (Real.sqrt (T * kernelConst T G))).mono'
        (hJ_m.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hrow_norm s, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG_l1 s).2 (abs_nonneg _)
  refine ⟨hJ_int, ?_⟩
  rw [integral_prod _ hJ_int.norm, ← integral_const_mul]
  refine integral_mono hJ_int.norm.integral_prod_left (hf_abs.const_mul _) fun s ↦ ?_
  dsimp only; rw [hrow_norm s, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG_l1 s).2 (abs_nonneg _)

/-- Slicewise `ℱ t`-conditional expectation formula for `volterraAdjoint`
(`\label{eq:dual_operator_def}`). -/
theorem ae_time_volterraAdjoint_ae_eq_condExp_integral
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (u : ProgL2 ℱ P) :
    ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T),
      (fun ω ↦ (volterraAdjoint ℱ P hG u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) =ᵐ[P]
        P[fun ω ↦ ∫ s in Set.Icc t.1 T, G s t.1 * evalProg u s ω | ℱ t] := by
  by_cases hT : 0 ≤ T
  swap; · rw [timeMeasure_eq_zero_of_nonpos (le_of_not_ge hT), ae_zero]; exact eventually_bot
  let μ := timeMeasure T
  let W := backwardRaw G (progRep u)
  have hW_sm : StronglyMeasurable W := by
    let F : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ :=
      fun q ↦ if q.1.1 ≤ q.2 then G q.2.1 q.1.1.1 * progRep u q.2 q.1.2 else 0
    have hF : Measurable F :=
      Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd)
        ((hG.1.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
          ((measurable_progRep u).comp
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))) measurable_const
    have heq : W = fun p ↦ ∫ s, F (p, s) ∂μ := by
      ext p; dsimp only [W, backwardRaw]; rw [← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : p.1 ≤ s
      · simp [F, hs]
      · simp [F, hs]
    exact heq ▸ hF.stronglyMeasurable.integral_prod_right'
  have hW_pt : ∀ ω (t : Set.Icc (0 : ℝ) T), ‖W (t, ω)‖ ≤
      ∫ s, ‖if t ≤ s then G s.1 t.1 * progRep u s ω else 0‖ ∂μ := fun ω t ↦ by
    dsimp only [W, backwardRaw]; rw [← integral_indicator measurableSet_Ici]
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
    by_cases hs : t ≤ s
    · simp [hs]
    · simp [hs]
  have hW_int : Integrable W (ambMeasure T P) := by
    have hu_l1 : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ |progRep u p.1 p.2|) (μ.prod P) := by
      rw [← ambMeasure_def]
      exact (((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).ae_eq (progRep_ae_eq u).symm).integrable
        one_le_two).norm
    rw [ambMeasure_def, integrable_prod_iff' hW_sm.aestronglyMeasurable]
    have hslice : ∀ {ω : Ω}, Integrable (fun s ↦ (progRep u s ω) ^ 2) μ →
        Integrable (fun t ↦ W (t, ω)) μ ∧
          (∫ t, ‖W (t, ω)‖ ∂μ) ≤
            Real.sqrt (T * kernelConst T G) * ∫ s, |progRep u s ω| ∂μ := fun {ω} huω ↦ by
      obtain ⟨hJ, hJ_le⟩ := backward_l1_fubini hT hG
        ((measurable_progRep u).comp (measurable_id.prodMk (measurable_const (a := ω)))) huω
      have hint : Integrable (fun t ↦ W (t, ω)) μ :=
        hJ.norm.integral_prod_right.mono'
          (hW_sm.measurable.comp
            (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
          (Eventually.of_forall fun t ↦ hW_pt ω t)
      exact ⟨hint, (integral_mono hint.norm hJ.norm.integral_prod_right (hW_pt ω)).trans
        ((integral_prod_symm _ hJ.norm).symm.trans_le hJ_le)⟩
    refine ⟨(integrable_progRep_sq u).prod_left_ae.mono fun _ h ↦ (hslice h).1, ?_⟩
    refine (hu_l1.integral_prod_right.const_mul (Real.sqrt (T * kernelConst T G))).mono'
      hW_sm.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [(integrable_progRep_sq u).prod_left_ae] with ω huω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hslice huω).2
  let adjU := volterraAdjoint ℱ P hG u
  have hadj_int : Integrable (adjU : Set.Icc (0 : ℝ) T × Ω → ℝ) (ambMeasure T P) :=
    (Lp.memLp (adjU : Lp ℝ 2 (ambMeasure T P))).integrable one_le_two
  have hadj_ce : (adjU : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      (ambMeasure T P)[W | ℱ.progressive] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (progressive_le_prod ℱ) hW_int
      (fun _ _ _ ↦ hadj_int.integrableOn) (fun S hS _ ↦ ?_) (lpMeas.aestronglyMeasurable adjU)
    let indS : Set.Icc (0 : ℝ) T → Ω → ℝ := fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t, ω)
    have hS_prod : MeasurableSet S := progressive_le_prod ℱ S hS
    let vS : ProgL2 ℱ P := mkProgL2 indS
      ((ℱ.measurable_progressive_iff (f := Function.uncurry indS)).mp
        (measurable_const.indicator hS))
      (MemLp.indicator hS_prod.nullMeasurableSet (memLp_const (μ := ambMeasure T P) (1 : ℝ)))
    have hvS_coe : (vS : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P] S.indicator fun _ ↦ 1 :=
      mkProgL2_coeFn _ _ _
    have hlhs : ⟪vS, adjU⟫_ℝ =
        ∫ p in S, (adjU : Set.Icc (0 : ℝ) T × Ω → ℝ) p ∂(ambMeasure T P) := by
      rw [inner_progL2_ambMeasure, ← integral_indicator hS_prod]
      exact integral_congr_ae (hvS_coe.mono fun p hp ↦ by by_cases hpS : p ∈ S <;> simp [hp, hpS])
    have hrhs : ⟪volterraOp ℱ P hG vS, u⟫_ℝ = ∫ p in S, W p ∂(ambMeasure T P) := by
      have hind_int : ∫ p in S, W p ∂(ambMeasure T P) =
          ∫ ω, (∫ t, S.indicator W (t, ω) ∂μ) ∂P := by
        rw [← integral_indicator hS_prod]
        have hWI : Integrable (S.indicator W) (μ.prod P) := by
          rw [← ambMeasure_def]; exact hW_int.indicator hS_prod
        rw [ambMeasure_def, integral_prod_symm _ hWI]
      rw [inner_progL2_eq, hind_int]; refine integral_congr_ae ?_
      filter_upwards [ae_omega_ae_time (volterraOp_ae_eq_raw ℱ P hG vS),
        ae_omega_ae_time ((progRep_ae_eq vS).trans hvS_coe),
        ae_omega_ae_time (progRep_ae_eq u).symm,
        (integrable_progRep_sq u).prod_left_ae] with ω hωgv hωind hωu huω
      have h1 : (∫ s : Set.Icc (0 : ℝ) T,
          (volterraOp ℱ P hG vS : _ → ℝ) (s, ω) * (u : _ → ℝ) (s, ω) ∂μ) =
          ∫ s : Set.Icc (0 : ℝ) T, volterraRaw G indS s ω * progRep u s ω ∂μ := by
        refine integral_congr_ae ((hωgv.and hωu).mono fun s ⟨hsv, hsu⟩ ↦ ?_)
        dsimp only [Function.uncurry] at hsv hsu ⊢; rw [hsv, hsu]; congr 1
        exact integral_congr_ae (ae_restrict_of_ae (hωind.mono fun r hr ↦ by
          dsimp only [Function.uncurry] at hr ⊢; rw [hr]))
      rw [h1]
      obtain ⟨hJ, _⟩ := backward_l1_fubini hT hG
        ((measurable_progRep u).comp (measurable_id.prodMk (measurable_const (a := ω)))) huω
      let JS : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → ℝ :=
        fun q ↦ if q.2 ≤ q.1 then G q.1.1 q.2.1 * indS q.2 ω * progRep u q.1 ω else 0
      have hind_m : Measurable (fun t ↦ indS t ω) :=
        (measurable_const.indicator hS_prod).comp
          (measurable_id.prodMk (measurable_const (a := ω)))
      have hJS_m : Measurable JS :=
        Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          ((hG.1.mul (hind_m.comp measurable_snd)).mul
            (((measurable_progRep u).comp
              (measurable_id.prodMk (measurable_const (a := ω)))).comp
              measurable_fst)) measurable_const
      have hJS_int : Integrable JS (μ.prod μ) :=
        hJ.norm.mono' hJS_m.aestronglyMeasurable (Eventually.of_forall fun q ↦ by
          by_cases hq : q.2 ≤ q.1
          · have hle1 : |indS q.2 ω| ≤ 1 := by
              dsimp only [indS]; by_cases hm : (q.2, ω) ∈ S <;> simp [hm]
            simp only [JS, hq, ite_true, Real.norm_eq_abs, abs_mul, Function.comp_apply,
              Function.uncurry, id_eq]
            rw [mul_right_comm]
            exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hle1
          · simp [JS, hq])
      have ha : ∫ s, volterraRaw G indS s ω * progRep u s ω ∂μ = ∫ q, JS q ∂(μ.prod μ) := by
        rw [integral_prod _ hJS_int]; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [volterraRaw]; rw [← integral_mul_const, ← integral_indicator measurableSet_Iic]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ≤ s
        · simp [JS, ht]
        · simp [JS, ht]
      have hb : ∫ t, S.indicator W (t, ω) ∂μ = ∫ q, JS q ∂(μ.prod μ) := by
        rw [integral_prod_symm _ hJS_int]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        have hind_eq : S.indicator W (t, ω) = indS t ω * W (t, ω) := by
          dsimp only [indS]; by_cases hm : (t, ω) ∈ S <;> simp [hm]
        dsimp only; rw [hind_eq]; dsimp only [W, backwardRaw]
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : t ≤ s
        · simp [JS, hs]; ring
        · simp [JS, hs]
      exact ha.trans hb.symm
    exact hlhs.symm.trans ((inner_volterraOp_eq_volterraAdjoint ℱ P hG vS u).symm.trans hrhs)
  have hW_eval : W =ᵐ[ambMeasure T P]
      fun p ↦ ∫ s in Set.Icc p.1.1 T, G s p.1.1 * evalProg u s p.2 := by
    refine ae_ambMeasure_of_ae_omega_forall ?_
    filter_upwards [ae_omega_ae_time (progRep_ae_eq u)] with ω hω t
    have h1 : W (t, ω) =
        ∫ s : Set.Icc (0 : ℝ) T in Set.Ici t, G s.1 t.1 * evalProg u s.1 ω ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (hω.mono fun s hs ↦ by
        dsimp only [Function.uncurry] at hs; simp [hs]))
    exact h1.trans (setIntegral_Ici_timeMeasure t (fun s ↦ G s t.1 * evalProg u s ω))
  have hadj_prod : (adjU : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[μ.prod P]
      (ambMeasure T P)[W | ℱ.progressive] := by rwa [← ambMeasure_def]
  have heval_prod : W =ᵐ[μ.prod P]
      fun p ↦ ∫ s in Set.Icc p.1.1 T, G s p.1.1 * evalProg u s p.2 := by rwa [← ambMeasure_def]
  filter_upwards [Measure.ae_ae_of_ae_prod hadj_prod, ae_time_progCondExp_ae_eq_condExp ℱ P hW_int,
    Measure.ae_ae_of_ae_prod heval_prod] with t ht_adj ht_ce ht_eval
  exact EventuallyEq.trans ht_adj (ht_ce.trans (condExp_congr_ae ht_eval))

end VolterraAdjointSlice

end Papers.arxiv_2503_04323
