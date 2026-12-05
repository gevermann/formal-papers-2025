module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fournier,
   "On gelation for the Smoluchowski equation", arXiv:2501.03867 (v1),
   https://arxiv.org/abs/2501.03867. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_03867.Basic

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Gelation Time and Mass-Conservation Criterion for the Smoluchowski Equation

This module defines the gelation time $T_{\mathrm{gel}}(f) = \inf \{t \ge 0 : M_1(f_t) < M_1(f_0)\}$
and the gelling predicate `IsGelling`, proves that absence of gelation is equivalent to mass
conservation $M_1(f_t) = M_1(f_0)$ for all $t \ge 0$, establishes the shared mass-conservation
criterion under local time-integrability of $\iint (x \wedge y) K(x, y) \, f_s(dy) \, f_s(dx)$, and
shows that any measure with strictly positive first moment charges some tail $(x_0, \infty)$ with
$x_0 > 0$.

## Main declarations

* `Papers.«arxiv-2501.03867».gelationTime`, `Papers.«arxiv-2501.03867».IsGelling`,
  `Papers.«arxiv-2501.03867».isGelling_iff`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.not_isGelling_iff`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.moment_one_eq_of_lt_gelationTime`: gelation time,
  gelling predicate, equivalence of non-gelation with mass conservation, and pre-gelation mass
  conservation.
* `Papers.«arxiv-2501.03867».IsWeakSolution.moment_one_eq_of_lintegral_min_mul_lt_top`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.not_isGelling_of_forall_lintegral_min_mul_lt_top`:
  mass-conservation and non-gelation criteria under local integrability of $(x \wedge y) K(x, y)$.
* `Papers.«arxiv-2501.03867».exists_pos_measure_Ioi_of_moment_one_pos`: any measure with
  $M_1(\mu) > 0$ satisfies $\mu((x_0, \infty)) > 0$ for some $x_0 > 0$.

## Source correspondence

* `main.tex` (`arXiv:2501.03867v1`):
  * Gelation time (line 203) and `\label{tbru}` (lines 478–500, 557–569):
    `gelationTime`, `IsGelling`, `IsWeakSolution.moment_one_eq_of_lt_gelationTime`,
    `IsWeakSolution.moment_one_eq_of_lintegral_min_mul_lt_top`,
    `IsWeakSolution.not_isGelling_of_forall_lintegral_min_mul_lt_top`.
-/

@[expose] public section

namespace Papers.arxiv_2501_03867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Gelation Time and Pre-Gelation Mass Conservation -/

section GelationTime

/-- Gelation time $T_{\mathrm{gel}}(f) = \inf \{t \ge 0 : M_1(f_t) < M_1(f_0)\} \in [0, \infty]$
of a measure family $(f_t)_{t \ge 0}$. -/
noncomputable def gelationTime (f : ℝ → Measure ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : moment 1 (f t) < moment 1 (f 0)), ENNReal.ofReal t

/-- Definitional unfolding of `gelationTime`. -/
lemma gelationTime_def (f : ℝ → Measure ℝ) :
    gelationTime f =
      ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : moment 1 (f t) < moment 1 (f 0)), ENNReal.ofReal t := rfl

/-- A measure family $(f_t)_{t \ge 0}$ is gelling if $T_{\mathrm{gel}}(f) < \infty$. -/
def IsGelling (f : ℝ → Measure ℝ) : Prop :=
  gelationTime f < ⊤

/-- Definitional unfolding of `IsGelling`. -/
lemma isGelling_def (f : ℝ → Measure ℝ) :
    IsGelling f ↔ gelationTime f < ⊤ := Iff.rfl

@[simp, grind =]
theorem isGelling_iff {f : ℝ → Measure ℝ} :
    IsGelling f ↔ ∃ t ≥ 0, moment 1 (f t) < moment 1 (f 0) := by
  simp only [isGelling_def, gelationTime_def, iInf_lt_iff, ENNReal.ofReal_lt_top, and_true,
    exists_prop]

/-- For a weak solution $(f_t)_{t \ge 0}$ with measurable symmetric kernel $K$, absence of gelation
is equivalent to conservation of mass $M_1(f_t) = M_1(f_0)$ for all $t \ge 0$. -/
theorem IsWeakSolution.not_isGelling_iff {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) :
    ¬ IsGelling f ↔ ∀ t ≥ 0, moment 1 (f t) = moment 1 (f 0) := by
  rw [isGelling_iff]
  push Not
  exact ⟨fun h t ht ↦ le_antisymm (hf.moment_one_le hK ht) (h t ht),
    fun h t ht ↦ (h t ht).ge⟩

/-- Prior to the gelation time ($\mathrm{ofReal}(s) < T_{\mathrm{gel}}(f)$ with $s \ge 0$), a weak
solution conserves its initial mass: $M_1(f_s) = M_1(f_0)$. -/
theorem IsWeakSolution.moment_one_eq_of_lt_gelationTime {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) {s : ℝ} (hs : 0 ≤ s)
    (hlt : ENNReal.ofReal s < gelationTime f) :
    moment 1 (f s) = moment 1 (f 0) := by
  refine le_antisymm (hf.moment_one_le hK hs) ?_
  by_contra! hlt_mom
  have hle : gelationTime f ≤ ENNReal.ofReal s :=
    iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le hlt_mom le_rfl))
  exact not_lt_of_ge hle hlt

end GelationTime

/-! ### Section 2: Mass-Conservation Criterion via Dominated Truncation -/

section MassConservation

private lemma measurable_indicator_subtype {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Zero β] {s : Set α} (hs : MeasurableSet s)
    {g : α → β} (hg : Measurable (fun x : s ↦ g x)) :
    Measurable (s.indicator g) := by
  classical
  intro t ht
  have hpre : s.indicator g ⁻¹' t =
      Subtype.val '' ((fun x : s ↦ g x) ⁻¹' t) ∪ if (0 : β) ∈ t then sᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hg ht)).union ?_
  split_ifs
  · exact hs.compl
  · exact MeasurableSet.empty

private lemma iSup_ofReal_min_nat (x : ℝ) :
    (⨆ n : ℕ, ENNReal.ofReal (min x (n : ℝ))) = ENNReal.ofReal x := by
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left x n)) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact le_trans (by rw [min_eq_left hn]) (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (min x (m : ℝ))) n)

private lemma setIntegral_Ioi_min_eq_toReal (μ : Measure ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi 0, min x a ∂μ = (∫⁻ x in Ioi 0, ENNReal.ofReal (min x a) ∂μ).toReal := by
  have hmeas : Measurable ((Ioi (0 : ℝ)).indicator fun x ↦ min x a) :=
    (measurable_id.min measurable_const).indicator measurableSet_Ioi
  have haesm : AEStronglyMeasurable (fun x ↦ min x a) (μ.restrict (Ioi 0)) :=
    hmeas.stronglyMeasurable.aestronglyMeasurable.congr
      (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet)
  have hnn : 0 ≤ᵐ[μ.restrict (Ioi 0)] fun x ↦ min x a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ le_min hx.le ha
  exact integral_eq_lintegral_of_nonneg_ae hnn haesm

private lemma tendsto_setIntegral_min_nat {μ : Measure ℝ} (hμ : moment 1 μ < ⊤) :
    Tendsto (fun n : ℕ ↦ ∫ x in Ioi 0, min x (n : ℝ) ∂μ) atTop (𝓝 (moment 1 μ).toReal) := by
  have heq : (fun n : ℕ ↦ ∫ x in Ioi 0, min x (n : ℝ) ∂μ) =
      fun n : ℕ ↦ (∫⁻ x in Ioi 0, ENNReal.ofReal (min x (n : ℝ)) ∂μ).toReal := by
    ext n
    exact setIntegral_Ioi_min_eq_toReal μ (Nat.cast_nonneg n)
  rw [heq]
  refine (ENNReal.tendsto_toReal hμ.ne).comp ?_
  rw [moment_one_eq]
  have hsup : (fun x : ℝ ↦ ENNReal.ofReal x) =
      fun x : ℝ ↦ ⨆ n : ℕ, ENNReal.ofReal (min x (n : ℝ)) := by
    ext x; exact (iSup_ofReal_min_nat x).symm
  rw [hsup]
  exact lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ ((measurable_id.min measurable_const).ennreal_ofReal).aemeasurable)
    (ae_of_all _ fun x i j hij ↦ ENNReal.ofReal_le_ofReal
      (min_le_min_left x (Nat.cast_le.mpr hij)))
    (ae_of_all _ fun x ↦ tendsto_atTop_ciSup
      (fun i j hij ↦ ENNReal.ofReal_le_ofReal (min_le_min_left x (Nat.cast_le.mpr hij)))
      ⟨ENNReal.ofReal x, by rintro _ ⟨n, rfl⟩; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)⟩)

private lemma measurable_min_mul_kernel_indicator {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K) :
    Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (min p.1 p.2 * K p.1 p.2))) := by
  have hKi := hK.measurable_indicator
  have heq : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (min p.1 p.2 * K p.1 p.2)) =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (min p.1 p.2 *
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p)) := by
    ext ⟨x, y⟩; by_cases hp : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) <;> simp [hp]
  rw [heq]
  exact (((measurable_fst.min measurable_snd).mul hKi).ennreal_ofReal).indicator
    (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma measurable_abs_testDiff_min_mul_kernel_indicator {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) (n : ℕ) :
    Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) p.1 p.2| * K p.1 p.2))) := by
  have hKi := hK.measurable_indicator
  have hdiff : Measurable (fun p : ℝ × ℝ ↦
      |testDiff (fun u ↦ min u (n : ℝ)) p.1 p.2| *
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ testDiff (fun u ↦ min u (n : ℝ)) p.1 p.2) :=
      (((measurable_fst.add measurable_snd).min measurable_const).sub
        (measurable_fst.min measurable_const)).sub (measurable_snd.min measurable_const)
    exact (continuous_abs.measurable.comp hm1).mul hKi
  have heq : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) p.1 p.2| * K p.1 p.2)) =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) p.1 p.2| *
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p)) := by
    ext ⟨x, y⟩
    by_cases hxy : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) <;> simp [hxy]
  rw [heq]
  exact (hdiff.ennreal_ofReal).indicator (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma isSFiniteKernel_fst' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α γ) [IsSFiniteKernel κ] :
    IsSFiniteKernel (Kernel.mk (fun p : α × β ↦ κ p.1) (κ.measurable.comp measurable_fst)) := by
  refine ⟨⟨fun n ↦ Kernel.mk (fun p : α × β ↦ Kernel.seq κ n p.1)
      ((Kernel.seq κ n).measurable.comp measurable_fst), fun n ↦ ?_, ?_⟩⟩
  · refine ⟨⟨(Kernel.seq κ n).bound, (Kernel.seq κ n).bound_lt_top, fun p ↦ ?_⟩⟩
    exact Kernel.measure_le_bound (Kernel.seq κ n) p.1 univ
  · ext1 p
    simp only [Kernel.coe_mk, Kernel.sum_apply, Kernel.measure_sum_seq]

private lemma measurable_double_setLIntegral_Ioi {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f)
    [IsSFiniteKernel (Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici)]
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator G)) :
    Measurable (fun s : Ici (0 : ℝ) ↦
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, G (x, y) ∂(f s) ∂(f s)) := by
  let Gi := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator G
  let κ : Kernel (Ici (0 : ℝ)) ℝ := Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici
  let κ' : Kernel (Ici (0 : ℝ)) ℝ := κ.restrict (s := Ioi (0 : ℝ)) measurableSet_Ioi
  let η : Kernel (Ici (0 : ℝ) × ℝ) ℝ :=
    Kernel.mk (fun p : Ici (0 : ℝ) × ℝ ↦ κ' p.1) (κ'.measurable.comp measurable_fst)
  have : IsSFiniteKernel η := isSFiniteKernel_fst' κ'
  have hinner : Measurable (fun p : Ici (0 : ℝ) × ℝ ↦ ∫⁻ y, Gi (p.2, y) ∂(η p)) := by
    refine Measurable.lintegral_kernel_prod_right (κ := η)
      (f := fun (p : Ici (0 : ℝ) × ℝ) (y : ℝ) ↦ Gi (p.2, y)) ?_
    exact hG.comp (measurable_fst.snd.prodMk measurable_snd)
  have houter : Measurable (fun s : Ici (0 : ℝ) ↦ ∫⁻ x, (∫⁻ y, Gi (x, y) ∂(κ' s)) ∂(κ' s)) :=
    hinner.lintegral_kernel_prod_right' (κ := κ')
  have heq : (fun s : Ici (0 : ℝ) ↦ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, G (x, y) ∂(f s) ∂(f s)) =
      fun s : Ici (0 : ℝ) ↦ ∫⁻ x, (∫⁻ y, Gi (x, y) ∂(κ' s)) ∂(κ' s) := by
    ext s
    simp only [κ', κ, Kernel.restrict_apply, Kernel.coe_mk]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    exact (indicator_of_mem (mk_mem_prod hx hy) G).symm
  rwa [heq]

private lemma measurable_single_setLIntegral_Ioi {μ : Measure ℝ} [SigmaFinite μ]
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator G)) :
    Measurable ((Ioi (0 : ℝ)).indicator fun x ↦ ∫⁻ y in Ioi 0, G (x, y) ∂μ) := by
  let Gi := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator G
  have heq : ((Ioi (0 : ℝ)).indicator fun x ↦ ∫⁻ y in Ioi 0, G (x, y) ∂μ) =
      fun x : ℝ ↦ ∫⁻ y in Ioi 0, Gi (x, y) ∂μ := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
      exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
        (indicator_of_mem (mk_mem_prod hx hy) G).symm
    · rw [indicator_of_notMem hx]
      have hzero : ∀ y ∈ Ioi (0 : ℝ), Gi (x, y) = 0 := fun y hy ↦
        indicator_of_notMem (fun h : (x, y) ∈ Ioi 0 ×ˢ Ioi 0 ↦ hx h.1) G
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
  rw [heq]
  exact hG.lintegral_prod_right'

private lemma tendsto_inner_lintegral_testDiff_min {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) (μ : Measure ℝ) {x : ℝ} (hx : 0 < x)
    (hbx : ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂μ < ⊤) :
    Tendsto (fun n : ℕ ↦ ∫⁻ y in Ioi 0,
      ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂μ) atTop (𝓝 0) := by
  let bound : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (min x y * K x y)
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioi (0 : ℝ)).indicator fun y ↦
    ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y)
  have hfn_meas : ∀ n, Measurable (fn n) := by
    intro n
    have hmn := measurable_abs_testDiff_min_mul_kernel_indicator hK n
    have heq : fn n = fun y ↦ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) p.1 p.2| * K p.1 p.2)) (x, y) := by
      ext y
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · simp [fn, hx, hy]
      · simp [fn, hy]
    rw [heq]
    exact hmn.comp (measurable_const.prodMk measurable_id)
  have hfn_eq : (fun n : ℕ ↦ ∫⁻ y in Ioi 0,
        ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂μ) =
      fun n : ℕ ↦ ∫⁻ y in Ioi 0, fn n y ∂μ := by
    ext n
    exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by simp [fn, hy]
  rw [hfn_eq, show (0 : ℝ≥0∞) = ∫⁻ _ in Ioi 0, (0 : ℝ≥0∞) ∂μ by simp]
  refine tendsto_lintegral_of_dominated_convergence bound hfn_meas ?_ hbx.ne ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [fn, bound, indicator_of_mem hy]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (abs_testDiff_min_le_min hx.le hy.le (Nat.cast_nonneg n)) (hK.nonneg hx hy))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [fn, indicator_of_mem hy]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (x + y))] with n hn
    have hle_n : x + y ≤ (n : ℝ) := (Nat.le_ceil (x + y)).trans (Nat.cast_le.mpr hn)
    rw [testDiff_min_eq_zero hx.le hy.le hle_n]
    simp

private lemma tendsto_double_lintegral_testDiff_min {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) (μ : Measure ℝ) [SigmaFinite μ]
    (hB : ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂μ ∂μ < ⊤) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
      ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂μ ∂μ) atTop (𝓝 0) := by
  let bs : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun x ↦
    ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂μ
  have hbs_meas : Measurable bs :=
    measurable_single_setLIntegral_Ioi _ (measurable_min_mul_kernel_indicator hK)
  have hbs_fin : ∫⁻ x in Ioi 0, bs x ∂μ < ⊤ := by
    have hcongr : ∫⁻ x in Ioi 0, bs x ∂μ =
        ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂μ ∂μ :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ indicator_of_mem hx _
    rwa [hcongr]
  let gx : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioi (0 : ℝ)).indicator fun x ↦
    ∫⁻ y in Ioi 0, ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂μ
  have hgx_meas : ∀ n, Measurable (gx n) := fun n ↦
    measurable_single_setLIntegral_Ioi _ (measurable_abs_testDiff_min_mul_kernel_indicator hK n)
  have hgx_eq : (fun n : ℕ ↦ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
        ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂μ ∂μ) =
      fun n : ℕ ↦ ∫⁻ x in Ioi 0, gx n x ∂μ := by
    ext n
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [gx, hx]
  rw [hgx_eq, show (0 : ℝ≥0∞) = ∫⁻ _ in Ioi 0, (0 : ℝ≥0∞) ∂μ by simp]
  refine tendsto_lintegral_of_dominated_convergence bs hgx_meas ?_ hbs_fin.ne ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [gx, bs, indicator_of_mem hx]
    refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (abs_testDiff_min_le_min hx.le hy.le (Nat.cast_nonneg n)) (hK.nonneg hx hy))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_lt_top hbs_meas hbs_fin.ne] with x hx hbx
    simp only [bs, indicator_of_mem hx] at hbx
    have hgx_x : (fun n : ℕ ↦ gx n x) = fun n : ℕ ↦ ∫⁻ y in Ioi 0,
        ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂μ := by
      ext n; exact indicator_of_mem hx _
    rw [hgx_x]
    exact tendsto_inner_lintegral_testDiff_min hK μ hx hbx

/-- Mass-conservation criterion: if $(f_t)_{t \ge 0}$ is a weak solution with measurable symmetric
kernel $K$, finite initial mass $M_1(f_0) < \infty$, $t \ge 0$, and
$\int_0^t \int_{(0, \infty)} \int_{(0, \infty)} (x \wedge y) K(x, y) \, f_s(dy) \, f_s(dx) \, ds
< \infty$, then $M_1(f_t) = M_1(f_0)$. -/
theorem IsWeakSolution.moment_one_eq_of_lintegral_min_mul_lt_top
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    (hm : moment 1 (f 0) < ⊤) {t : ℝ} (ht : 0 ≤ t)
    (hInt : ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
      ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s) < ⊤) :
    moment 1 (f t) = moment 1 (f 0) := by
  have hsf : IsSFiniteKernel (Kernel.mk (fun s : Ici (0 : ℝ) ↦ f s) hf.measurable_on_Ici) :=
    hf.isSFiniteKernel hK hm
  have hmt : moment 1 (f t) < ⊤ := (hf.moment_one_le hK ht).trans_lt hm
  let I : ℕ → ℝ := fun n ↦ ∫ s in Ioc 0 t,
    ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff (fun u ↦ min u (n : ℝ)) x y * K x y ∂(f s) ∂(f s)
  let J : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ s in Ioc 0 t,
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
      ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂(f s) ∂(f s)
  have hIJ : ∀ n : ℕ, ‖I n‖ₑ ≤ J n := by
    intro n
    calc ‖I n‖ₑ
        ≤ ∫⁻ s in Ioc 0 t,
            ‖∫ x in Ioi 0, ∫ y in Ioi 0,
              testDiff (fun u ↦ min u (n : ℝ)) x y * K x y ∂(f s) ∂(f s)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0,
            ‖∫ y in Ioi 0, testDiff (fun u ↦ min u (n : ℝ)) x y * K x y ∂(f s)‖ₑ ∂(f s) :=
          setLIntegral_mono' measurableSet_Ioc fun s _ ↦ eNorm_integral_le_lintegral_eNorm _
      _ ≤ J n := by
          refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
          refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
          refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hK.nonneg hx hy)]
  let B : ℝ → ℝ≥0∞ := (Ici (0 : ℝ)).indicator fun s ↦
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s)
  have hB_meas : Measurable B :=
    measurable_indicator_subtype measurableSet_Ici
      (measurable_double_setLIntegral_Ioi hf (fun p ↦ ENNReal.ofReal (min p.1 p.2 * K p.1 p.2))
        (measurable_min_mul_kernel_indicator hK))
  have hB_fin : ∫⁻ s in Ioc 0 t, B s < ⊤ := by
    have hcongr : ∫⁻ s in Ioc 0 t, B s = ∫⁻ s in Ioc 0 t,
        ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        indicator_of_mem (hs.1.le : s ∈ Ici (0 : ℝ)) _
    rwa [hcongr]
  have hJ_le_B : ∀ n, J n ≤ ∫⁻ s in Ioc 0 t, B s := by
    intro n
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    have hBs_eq : B s =
        ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s) :=
      indicator_of_mem (hs.1.le : s ∈ Ici (0 : ℝ)) _
    rw [hBs_eq]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
    refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (abs_testDiff_min_le_min hx.le hy.le (Nat.cast_nonneg n)) (hK.nonneg hx hy))
  have hJ_tendsto : Tendsto J atTop (𝓝 0) := by
    let Fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ici (0 : ℝ)).indicator fun s ↦
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
        ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂(f s) ∂(f s)
    have hFn_meas : ∀ n, Measurable (Fn n) := fun n ↦
      measurable_indicator_subtype measurableSet_Ici
        (measurable_double_setLIntegral_Ioi hf
          (fun p ↦ ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) p.1 p.2| * K p.1 p.2))
          (measurable_abs_testDiff_min_mul_kernel_indicator hK n))
    have hJ_eq : J = fun n ↦ ∫⁻ s in Ioc 0 t, Fn n s := by
      ext n
      exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [Fn, (hs.1.le : s ∈ Ici (0 : ℝ))]
    rw [hJ_eq, show (0 : ℝ≥0∞) = ∫⁻ _ in Ioc 0 t, (0 : ℝ≥0∞) by simp]
    refine tendsto_lintegral_of_dominated_convergence B hFn_meas ?_ hB_fin.ne ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : s ∈ Ici (0 : ℝ) := hs.1.le
      rw [show Fn n s = ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
            ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂(f s) ∂(f s) from
          indicator_of_mem hs0 _,
        show B s = ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
            ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s) from
          indicator_of_mem hs0 _]
      refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
      refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (abs_testDiff_min_le_min hx.le hy.le (Nat.cast_nonneg n)) (hK.nonneg hx hy))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_lt_top hB_meas hB_fin.ne] with s hs hBs
      have hs0 : s ∈ Ici (0 : ℝ) := hs.1.le
      have hBs' : ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
          ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s) < ⊤ := by
        rwa [show B s = _ from indicator_of_mem hs0 _] at hBs
      have hFn_s : (fun n : ℕ ↦ Fn n s) = fun n : ℕ ↦ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
          ENNReal.ofReal (|testDiff (fun u ↦ min u (n : ℝ)) x y| * K x y) ∂(f s) ∂(f s) := by
        ext n; exact indicator_of_mem hs0 _
      rw [hFn_s]
      have : SigmaFinite (f s) := hf.sigmaFinite hK hm hs.1.le
      exact tendsto_double_lintegral_testDiff_min hK (f s) hBs'
  have hI_tendsto : Tendsto I atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_le : ∀ n, ‖I n‖ ≤ (J n).toReal := fun n ↦ by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono ((hJ_le_B n).trans_lt hB_fin).ne (hIJ n)
    have hJ_toReal : Tendsto (fun n ↦ (J n).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hJ_tendsto
      simpa [Function.comp_def] using hc
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hJ_toReal
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ∫ x in Ioi 0, min x (n : ℝ) ∂(f 0) + (1 / 2 : ℝ) * I n) atTop
      (𝓝 ((moment 1 (f 0)).toReal + (1 / 2 : ℝ) * 0)) :=
    (tendsto_setIntegral_min_nat hm).add (hI_tendsto.const_mul (1 / 2 : ℝ))
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      ∫ x in Ioi 0, min x (n : ℝ) ∂(f 0) + (1 / 2 : ℝ) * I n) atTop
      (𝓝 (moment 1 (f t)).toReal) :=
    (tendsto_setIntegral_min_nat hmt).congr fun n ↦ hf.integral_min_eq hm (Nat.cast_nonneg n) ht
  have htoReal_eq : (moment 1 (f t)).toReal = (moment 1 (f 0)).toReal := by
    have := tendsto_nhds_unique hlim_lhs hlim_rhs
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' hmt.ne hm.ne).mp htoReal_eq

/-- Global non-gelation criterion: if $(f_t)_{t \ge 0}$ is a weak solution with measurable
symmetric kernel $K$, $M_1(f_0) < \infty$, and
$\int_0^t \int_{(0, \infty)} \int_{(0, \infty)} (x \wedge y) K(x, y) \, f_s(dy) \, f_s(dx) \, ds
< \infty$ for every $t \ge 0$, then $(f_t)_{t \ge 0}$ is non-gelling. -/
theorem IsWeakSolution.not_isGelling_of_forall_lintegral_min_mul_lt_top
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    (hm : moment 1 (f 0) < ⊤)
    (hInt : ∀ t ≥ 0, ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
      ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s) < ⊤) :
    ¬ IsGelling f :=
  (hf.not_isGelling_iff hK).mpr fun t ht ↦
    hf.moment_one_eq_of_lintegral_min_mul_lt_top hK hm ht (hInt t ht)

/-- If a Borel measure $\mu$ on $\mathbb{R}$ has strictly positive first moment $M_1(\mu) > 0$,
then there exists $x_0 > 0$ such that $\mu((x_0, \infty)) > 0$. -/
theorem exists_pos_measure_Ioi_of_moment_one_pos {μ : Measure ℝ} (hm : 0 < moment 1 μ) :
    ∃ x₀ > 0, 0 < μ (Ioi x₀) := by
  by_contra! hzero
  have hcover : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (((n : ℝ) + 1)⁻¹) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
      refine ⟨n, ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (inv_lt_comm₀ hpos hx).mpr (hn.trans_le (by linarith))
    · rintro ⟨n, hn⟩
      exact lt_trans (by positivity) hn
  have hnull : μ (Ioi 0) = 0 := by
    rw [hcover]
    exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hzero _ (by positivity))
  have hmom0 : moment 1 μ = 0 := by
    rw [moment_one_eq, Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
  exact hm.ne' hmom0

end MassConservation

end Papers.arxiv_2501_03867
