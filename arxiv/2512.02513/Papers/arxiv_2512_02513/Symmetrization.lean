module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Carlo Fischione,
   "Decentralized Fairness Aware Multi Task Federated Learning for VR Network", arXiv:2512.02513
   (v1), https://arxiv.org/abs/2512.02513. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02513.Defs
public import PaperLib.Probability.EmpiricalProcess.Basic

import TauCeti.Probability.McDiarmid.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Azuma
import TauCeti.Algebra.Order.BigOperators.BoundedDifferences

/-!
# Heterogeneous McDiarmid Concentration and Multi-Source Rademacher Symmetrization

Formalization of the concentration and symmetrization machinery in Appendix A of Tharakan and
Fischione, *Decentralized Fairness Aware Multi Task Federated Learning for VR Network*
(`arXiv:2512.02513v1`, `main.tex` lines 435–494):

1. **Heterogeneous product McDiarmid inequality (`hasSubgaussianMGF_pi_of_bounded_differences`)**:
   extends `TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences` from i.i.d. product spaces
   to arbitrary finite products `Measure.pi ν` of distinct probability spaces `(β i, ν i)` with
   heterogeneous coordinate oscillation bounds `c i`.
2. **Multi-source supremum excess and tail bound (`multiSourceSupExcess`,
   `measureReal_multiSourceSupExcess_sub_ge_le`)**: defines the one-sided generalization gap
   $\Upsilon(S) = \sup_{\Phi \in \mathcal{H}}
   (\theta_{\Phi, \mathbf{w}, \bm{\alpha}} - \widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S))$,
   establishes its single-coordinate stability
   $H (\sum_b w_b \alpha_{b,i}) / m_i$ and variance proxy sum
   $\frac{1}{4} H^2 \sum_i m_i^{-1} (\sum_b w_b \alpha_{b,i})^2$, and derives the fixed-$\mathbf{w}$
   McDiarmid tail bound (`eq:second_bound`).
3. **Multi-source Gini–Vapnik–Chervonenkis symmetrization (`integral_empWeightedCrossLoss_pi`,
   `integral_multiSourceSupExcess_le_two_mul`, `integral_multiSourceSupExcess_le_two_mul_minimax`,
   `minimaxWeightedRademacherComplexity_le_supAlpha`)**: proves unbiasedness of
   $\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S)$, bounds $\mathbb{E}[\Upsilon(S)]$ by
   $2 \mathcal{R}_{\mathbf{w}}(\mathcal{H})$ and $2 \mathcal{R}_\Lambda(\mathcal{H})$
   (`eq:third_bound`), and relates $\mathcal{R}_\Lambda(\mathcal{H})$ to the joint policy-mixing
   supremum complexity.

## Main declarations

* `Papers.arxiv_2512_02513.hasSubgaussianMGF_pi_of_bounded_differences`
* `Papers.arxiv_2512_02513.multiSourceSupExcess`,
  `Papers.arxiv_2512_02513.multiSourceSupExcess_def`
* `Papers.arxiv_2512_02513.abs_multiSourceSupExcess_sub_le`,
  `Papers.arxiv_2512_02513.sum_multiSource_variance_proxy_eq`,
  `Papers.arxiv_2512_02513.hasSubgaussianMGF_multiSourceSupExcess`,
  `Papers.arxiv_2512_02513.measureReal_multiSourceSupExcess_sub_ge_le`
* `Papers.arxiv_2512_02513.integral_empWeightedCrossLoss_pi`,
  `Papers.arxiv_2512_02513.integral_multiSourceSupExcess_finset_le`,
  `Papers.arxiv_2512_02513.integral_multiSourceSupExcess_le_two_mul`,
  `Papers.arxiv_2512_02513.integral_multiSourceSupExcess_le_two_mul_minimax`,
  `Papers.arxiv_2512_02513.weightedRademacherComplexity_le_supAlpha`,
  `Papers.arxiv_2512_02513.minimaxWeightedRademacherComplexity_le_supAlpha`
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_02513

/-! ### 1. Heterogeneous Multi-Source McDiarmid Bounded-Differences Concentration -/

section HeterogeneousMcDiarmid

private theorem abs_le_sum_add_abs_pi {ι : Type*} [Fintype ι] {β : ι → Type*}
    (c : ι → ℝ) (f : (∀ i, β i) → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (x₀ x : ∀ i, β i) : |f x| ≤ (∑ i, c i) + |f x₀| := by
  have h1 := TauCeti.abs_sub_le_of_bounded_differences c f hbd x x₀
  calc
    |f x| = |(f x - f x₀) + f x₀| := by ring_nf
    _ ≤ |f x - f x₀| + |f x₀| := abs_add_le _ _
    _ ≤ (∑ i, c i) + |f x₀| := by linarith

private theorem integrable_exp_mul_sub_pi {ι : Type*} [Finite ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    {μ : Measure (∀ i, β i)} [IsFiniteMeasure μ]
    (c : ι → ℝ) {f : (∀ i, β i) → ℝ} (hf : AEMeasurable f μ)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (I t : ℝ) : Integrable (fun x ↦ Real.exp (t * (f x - I))) μ := by
  have : Fintype ι := Fintype.ofFinite ι
  set x₀ : ∀ i, β i := fun i ↦ Classical.arbitrary (β i)
  set K : ℝ := (∑ i, c i) + |f x₀| + |I|
  refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := -K) (b := K) (hf.sub_const I)
    (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub (f x) I).trans ?_))
  linarith [abs_le_sum_add_abs_pi c f hbd x₀ x]

private abbrev depCons {n : ℕ} {β : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (β i)]
    (a : β 0) (w : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) : ∀ i : Fin (n + 1), β i :=
  (MeasurableEquiv.piFinSuccAbove β (0 : Fin (n + 1))).symm (a, w)

private lemma depCons_zero {n : ℕ} {β : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (β i)]
    (a : β 0) (w : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) :
    depCons a w 0 = a := by
  rw [depCons, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_same 0 a w

private lemma depCons_succAbove {n : ℕ} {β : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (β i)]
    (a : β 0) (w : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) (j : Fin n) :
    depCons a w ((0 : Fin (n + 1)).succAbove j) = w j := by
  rw [depCons, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_succAbove 0 a w j

private theorem abs_integral_depCons_sub_le {n : ℕ} {β : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (β i)] (ν₀ : Measure (β 0)) [IsProbabilityMeasure ν₀]
    {f : (∀ i, β i) → ℝ} {c : Fin (n + 1) → ℝ}
    (hint : ∀ w : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j),
      Integrable (fun a ↦ f (depCons a w)) ν₀)
    (hbd : ∀ (i : Fin (n + 1)) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (i : Fin n) (w w' : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j))
    (hww' : ∀ l, l ≠ i → w l = w' l) :
    |(∫ a, f (depCons a w) ∂ν₀) - ∫ a, f (depCons a w') ∂ν₀| ≤
      c ((0 : Fin (n + 1)).succAbove i) := by
  have hpt : ∀ a : β 0, |f (depCons a w) - f (depCons a w')| ≤
      c ((0 : Fin (n + 1)).succAbove i) := by
    intro a
    apply hbd ((0 : Fin (n + 1)).succAbove i)
    intro l hl
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
    · simp [depCons_zero]
    · have hji : j ≠ i := fun h ↦ hl (by rw [Fin.succAbove_zero, h])
      rw [← Fin.succAbove_zero, depCons_succAbove, depCons_succAbove]
      exact hww' j hji
  rw [← integral_sub (hint w) (hint w')]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (ae_of_all ν₀ fun a ↦ (Real.norm_eq_abs _).trans_le (hpt a))

private theorem integral_integral_exp_depCons_le {n : ℕ} {β : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (β i)] (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {f : (∀ i, β i) → ℝ} (hf : Measurable f) {c : Fin (n + 1) → ℝ}
    (hbd : ∀ (i : Fin (n + 1)) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (hint : ∀ w : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j),
      Integrable (fun a ↦ f (depCons a w)) (ν 0))
    (I t : ℝ) :
    ∫ w, ∫ a, Real.exp (t * (f (depCons a w) - I)) ∂(ν 0)
        ∂Measure.pi (fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j)) ≤
      Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) *
        ∫ w, Real.exp (t * ((∫ a, f (depCons a w) ∂(ν 0)) - I))
          ∂Measure.pi (fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j)) := by
  have : ∀ i, Nonempty (β i) := fun i ↦ nonempty_of_isProbabilityMeasure (ν i)
  set e0 := MeasurableEquiv.piFinSuccAbove β (0 : Fin (n + 1))
  set πn := Measure.pi (fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j))
  set g : (∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) → ℝ :=
    fun w ↦ ∫ a, f (depCons a w) ∂(ν 0)
  have hf_comp : Measurable (fun p : β 0 × (∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) ↦
      f (depCons p.1 p.2)) := hf.comp e0.symm.measurable
  have hg_meas : Measurable g := hf_comp.stronglyMeasurable.integral_prod_left.measurable
  have hsec_meas : ∀ w, Measurable (fun a ↦ f (depCons a w)) := fun w ↦
    hf_comp.comp (measurable_id.prodMk measurable_const)
  have hg_bd : ∀ (i : Fin n) (w w' : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)),
      (∀ l, l ≠ i → w l = w' l) → |g w - g w'| ≤ c ((0 : Fin (n + 1)).succAbove i) :=
    fun i w w' hww' ↦ abs_integral_depCons_sub_le (ν 0) hint hbd i w w' hww'
  have hHoeff : ∀ w, ∫ a, Real.exp (t * (f (depCons a w) - g w)) ∂(ν 0) ≤
      Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) := fun w ↦
    (ν 0).integral_exp_mul_sub_integral_le_of_abs_sub_le (hsec_meas w).aemeasurable
      (fun a a' ↦ hbd 0 _ _ (fun l hl ↦ by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
        · exact absurd rfl hl
        · rw [← Fin.succAbove_zero, depCons_succAbove, depCons_succAbove])) t
  have hpoint : ∀ w, ∫ a, Real.exp (t * (f (depCons a w) - I)) ∂(ν 0) ≤
      Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * Real.exp (t * (g w - I)) := by
    intro w
    have hsplit : (fun a ↦ Real.exp (t * (f (depCons a w) - I))) =
        fun a ↦ Real.exp (t * (f (depCons a w) - g w)) * Real.exp (t * (g w - I)) := by
      funext a
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hHoeff w) (Real.exp_nonneg _)
  have hR_int : Integrable (fun w ↦ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) *
      Real.exp (t * (g w - I))) πn :=
    (integrable_exp_mul_sub_pi (fun j ↦ c ((0 : Fin (n + 1)).succAbove j))
      hg_meas.aemeasurable hg_bd I t).const_mul _
  have hLmeas : Measurable (fun w ↦ ∫ a, Real.exp (t * (f (depCons a w) - I)) ∂(ν 0)) :=
    (((hf_comp.sub_const I).const_mul t).exp).stronglyMeasurable.integral_prod_left.measurable
  have hL_int : Integrable
      (fun w ↦ ∫ a, Real.exp (t * (f (depCons a w) - I)) ∂(ν 0)) πn := by
    refine hR_int.mono' hLmeas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact hpoint w
  rw [← integral_const_mul]
  exact integral_mono hL_int hR_int hpoint

private theorem integral_exp_mul_centered_le_pi_fin_succ {n : ℕ} {β : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (β i)] (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (∀ i, β i) → ℝ) (hf : Measurable f) (c : Fin (n + 1) → ℝ)
    (hbd : ∀ (i : Fin (n + 1)) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (t : ℝ)
    (ih : ∀ (g : (∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) → ℝ), Measurable g →
      (∀ (j : Fin n) (w w' : ∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)),
        (∀ l, l ≠ j → w l = w' l) → |g w - g w'| ≤ c ((0 : Fin (n + 1)).succAbove j)) →
      ∫ w, Real.exp (t * (g w -
        ∫ w', g w' ∂Measure.pi (fun j ↦ ν ((0 : Fin (n + 1)).succAbove j))))
        ∂Measure.pi (fun j ↦ ν ((0 : Fin (n + 1)).succAbove j))
        ≤ Real.exp ((∑ j : Fin n, (c ((0 : Fin (n + 1)).succAbove j) / 2) ^ 2) * t ^ 2 / 2)) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi ν)) ∂Measure.pi ν
      ≤ Real.exp ((∑ i, (c i / 2) ^ 2) * t ^ 2 / 2) := by
  have : ∀ i, Nonempty (β i) := fun i ↦ nonempty_of_isProbabilityMeasure (ν i)
  set e0 := MeasurableEquiv.piFinSuccAbove β (0 : Fin (n + 1))
  set ν' : ∀ j : Fin n, Measure (β ((0 : Fin (n + 1)).succAbove j)) :=
    fun j ↦ ν ((0 : Fin (n + 1)).succAbove j)
  set πn := Measure.pi ν'
  set I : ℝ := ∫ x', f x' ∂Measure.pi ν with hI_def
  set x₀ : ∀ i, β i := fun i ↦ Classical.arbitrary (β i)
  set M : ℝ := (∑ i, c i) + |f x₀| with hM
  have hMf : ∀ x, |f x| ≤ M := fun x ↦ by
    rw [hM]
    exact abs_le_sum_add_abs_pi c f hbd x₀ x
  have hf_int : Integrable f (Measure.pi ν) :=
    (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hMf x)
  have hf_comp : Measurable (fun p : β 0 × (∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) ↦
      f (depCons p.1 p.2)) := hf.comp e0.symm.measurable
  have hint : ∀ w, Integrable (fun a ↦ f (depCons a w)) (ν 0) := fun w ↦
    (integrable_const M).mono'
      (hf_comp.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by simpa using hMf (depCons a w))
  set g : (∀ j : Fin n, β ((0 : Fin (n + 1)).succAbove j)) → ℝ :=
    fun w ↦ ∫ a, f (depCons a w) ∂(ν 0)
  have hgf : I = ∫ w, g w ∂πn := by
    rw [hI_def, TauCeti.integral_pi_succ ν f,
      integral_prod_symm _ (TauCeti.integrable_pi_succ ν hf_int)]
  have hexp_int : Integrable (fun x ↦ Real.exp (t * (f x - I))) (Measure.pi ν) :=
    integrable_exp_mul_sub_pi c hf.aemeasurable hbd I t
  rw [TauCeti.integral_pi_succ ν (fun x ↦ Real.exp (t * (f x - I))),
    integral_prod_symm _ (TauCeti.integrable_pi_succ ν hexp_int)]
  calc
    _ ≤ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * ∫ w, Real.exp (t * (g w - I)) ∂πn :=
      integral_integral_exp_depCons_le ν hf hbd hint I t
    _ ≤ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) *
        Real.exp ((∑ j : Fin n, (c ((0 : Fin (n + 1)).succAbove j) / 2) ^ 2) * t ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [hgf]
      have hg_meas : Measurable g := hf_comp.stronglyMeasurable.integral_prod_left.measurable
      refine ih g hg_meas fun j w w' hww' ↦ ?_
      dsimp only [g]
      exact abs_integral_depCons_sub_le (ν 0) hint hbd j w w' hww'
    _ = Real.exp ((∑ i : Fin (n + 1), (c i / 2) ^ 2) * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      rw [Fin.sum_univ_succAbove (fun i ↦ (c i / 2) ^ 2) 0]
      ring

private theorem integral_exp_mul_centered_le_pi_fin {n : ℕ} {β : Fin n → Type*}
    [∀ i, MeasurableSpace (β i)] (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (∀ i, β i) → ℝ) (hf : Measurable f) (c : Fin n → ℝ)
    (hbd : ∀ (i : Fin n) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi ν)) ∂Measure.pi ν
      ≤ Real.exp ((∑ i, (c i / 2) ^ 2) * t ^ 2 / 2) := by
  induction n with
  | zero =>
      have : Subsingleton (∀ i : Fin 0, β i) := ⟨fun a b ↦ funext fun i ↦ i.elim0⟩
      have hconst : ∀ x y : ∀ i : Fin 0, β i, f x = f y := fun x y ↦ by rw [Subsingleton.elim x y]
      have hInt : ∀ x : ∀ i : Fin 0, β i, (∫ x', f x' ∂Measure.pi ν) = f x := fun x ↦ by
        have hfun : (fun x' ↦ f x') = (fun _ ↦ f x) := funext fun y ↦ hconst y x
        rw [hfun]
        simp
      have hone : (fun x : ∀ i : Fin 0, β i ↦
          Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi ν))) = fun _ ↦ 1 := by
        funext x
        rw [hInt x]
        simp
      rw [hone]
      simp
  | succ n ih =>
      exact integral_exp_mul_centered_le_pi_fin_succ ν f hf c hbd t
        fun g hg hgbd ↦ ih (fun j ↦ ν ((0 : Fin (n + 1)).succAbove j)) g hg
          (fun j ↦ c ((0 : Fin (n + 1)).succAbove j)) hgbd

private theorem integral_exp_mul_centered_le_pi_dep {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (∀ i, β i) → ℝ) (hf : Measurable f) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi ν)) ∂Measure.pi ν
      ≤ Real.exp ((∑ i, (c i / 2) ^ 2) * t ^ 2 / 2) := by
  set e := Fintype.equivFin ι
  set φ := MeasurableEquiv.piCongrLeft β e.symm
  have mp : MeasurePreserving φ (Measure.pi fun j ↦ ν (e.symm j)) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν e.symm
  have hbdF : ∀ (i : Fin (Fintype.card ι)) (w w' : ∀ j, β (e.symm j)),
      (∀ l, l ≠ i → w l = w' l) → |f (φ w) - f (φ w')| ≤ c (e.symm i) := by
    intro i w w' hww'
    apply hbd (e.symm i)
    intro l hl
    have hl' : e l ≠ i := fun h ↦ hl (by rw [← e.symm_apply_apply l, h])
    have heq := hww' (e l) hl'
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := β) e.symm w (e l)
    have h2 := MeasurableEquiv.piCongrLeft_apply_apply (β := β) e.symm w' (e l)
    have hl_eq : e.symm (e l) = l := e.symm_apply_apply l
    generalize hk : e l = k at h1 h2 heq hl_eq
    subst hl_eq
    exact h1.trans (heq.trans h2.symm)
  have key := integral_exp_mul_centered_le_pi_fin (fun j ↦ ν (e.symm j)) (fun w ↦ f (φ w))
    (hf.comp φ.measurable) (fun i ↦ c (e.symm i)) hbdF t
  have hI : (∫ x', f x' ∂Measure.pi ν) =
      ∫ w', f (φ w') ∂Measure.pi (fun j ↦ ν (e.symm j)) :=
    (mp.integral_comp' f).symm
  have hOuter :
      (∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi ν)) ∂Measure.pi ν) =
        ∫ w, Real.exp (t * (f (φ w) - ∫ x', f x' ∂Measure.pi ν))
          ∂Measure.pi (fun j ↦ ν (e.symm j)) :=
    (mp.integral_comp'
      (fun x ↦ Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi ν)))).symm
  rw [hOuter, hI]
  rw [e.symm.sum_comp (fun i ↦ (c i / 2) ^ 2)] at key
  exact key

/-- **Heterogeneous McDiarmid bounded-differences inequality at MGF level.**
If `ν : ∀ i, Measure (β i)` is a finite family of probability measures and changing coordinate `i`
moves a measurable function `f : (∀ i, β i) → ℝ` by at most `c i`, then `f - 𝔼[f]` is
sub-Gaussian under `Measure.pi ν` with variance proxy `∑ i, (c i).toNNReal ^ 2 / 4`. -/
theorem hasSubgaussianMGF_pi_of_bounded_differences
    {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (∀ i, β i) → ℝ) (hf : Measurable f) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun x ↦ f x - ∫ y, f y ∂Measure.pi ν)
      (∑ i, (c i).toNNReal ^ 2 / 4)
      (Measure.pi ν) := by
  have : ∀ i, Nonempty (β i) := fun i ↦ nonempty_of_isProbabilityMeasure (ν i)
  set π : Measure (∀ i, β i) := Measure.pi ν
  set I : ℝ := ∫ y, f y ∂π
  set x₀ : ∀ i, β i := fun i ↦ Classical.arbitrary (β i)
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by
    simpa using hbd i x₀ x₀ (fun _ _ ↦ rfl)
  have hint : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * (f x - I))) π := fun t ↦
    integrable_exp_mul_sub_pi c hf.aemeasurable hbd I t
  refine ⟨hint, fun t ↦ ?_⟩
  have hkey := integral_exp_mul_centered_le_pi_dep ν f hf c hbd t
  rw [ProbabilityTheory.mgf, TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc]
  exact hkey

end HeterogeneousMcDiarmid

/-! ### 2. Multi-Source Supremum Excess and McDiarmid Tail Bound -/

section MultiSourceSupExcess

variable {B : ℕ}

/-- One-sided multi-source supremum excess
$\Upsilon(S) = \sup_{\Phi \in \mathcal{H}}
  (\theta_{\Phi, \mathbf{w}, \bm{\alpha}} - \widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S))$
for multi-BS sample tuple `S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y` (`main.tex` line 435). -/
def multiSourceSupExcess {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (ℋ : Set (Fin B → C)) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ)
    (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) : ℝ :=
  sSup ((fun Φ : Fin B → C ↦
    weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α) '' ℋ)

/-- Definitional expansion of `multiSourceSupExcess`. -/
theorem multiSourceSupExcess_def {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (ℋ : Set (Fin B → C)) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ)
    (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    multiSourceSupExcess μ m h ℓ ℋ w α S =
      sSup ((fun Φ : Fin B → C ↦
        weightedCrossLoss μ h ℓ Φ w α -
          empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α) '' ℋ) := by
  rfl

/-- `multiSourceSupExcess` over the empty hypothesis class is `0`. -/
@[simp, grind =]
theorem multiSourceSupExcess_empty {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ)
    (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    multiSourceSupExcess μ m h ℓ ∅ w α S = 0 := by
  simp [multiSourceSupExcess_def]

/-- Over a nonempty `Finset` of policy tuples, `multiSourceSupExcess` agrees with `Finset.sup'`. -/
theorem multiSourceSupExcess_coe_finset_eq_sup' {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ) (h : C → X → Y)
    (ℓ : Y → Y → ℝ) {ℱ : Finset (Fin B → C)} (hℱ : ℱ.Nonempty) (w : Fin B → ℝ)
    (α : Fin B → Fin B → ℝ) (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    multiSourceSupExcess μ m h ℓ (ℱ : Set (Fin B → C)) w α S =
      ℱ.sup' hℱ fun Φ ↦
        weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α :=
  (Finset.sup'_eq_csSup_image ℱ hℱ _).symm

private theorem abs_weightedCrossLoss_sub_empWeightedCrossLoss_le {X Y C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)}
    [∀ i, IsProbabilityMeasure (μ i)] {m : Fin B → ℕ} (hm : ∀ i, 0 < m i)
    {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H)
    {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b) {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i)
    {Φ : Fin B → C} (hint : ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i))
    (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    |weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α| ≤
      H * ∑ b, ∑ i, w b * α b i := by
  rw [weightedCrossLoss_def, empWeightedCrossLoss_def, ← Finset.sum_sub_distrib]
  calc
    |∑ b, (∑ i, w b * α b i * expectedBsLoss (μ i) h ℓ (Φ b) -
        ∑ i, w b * α b i * empiricalBsLoss (fun j ↦ S ⟨i, j⟩) h ℓ (Φ b))|
      ≤ ∑ b, |∑ i, w b * α b i * expectedBsLoss (μ i) h ℓ (Φ b) -
          ∑ i, w b * α b i * empiricalBsLoss (fun j ↦ S ⟨i, j⟩) h ℓ (Φ b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, ∑ i, w b * α b i * H := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hw b) (hα b i))]
        have hexp := expectedBsLoss_mem_Icc (h := h) hℓ (hint b i)
        have hemp := empiricalBsLoss_mem_Icc (hm i) (fun j ↦ S ⟨i, j⟩) (h := h) hℓ (Φ b)
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hexp.1, hemp.2],
          by linarith [hexp.2, hemp.1]⟩) (mul_nonneg (hw b) (hα b i))
    _ = H * ∑ b, ∑ i, w b * α b i := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Upper boundedness of the image defining `multiSourceSupExcess`. -/
theorem bddAbove_multiSourceSupExcess {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)] {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H)
    {ℋ : Set (Fin B → C)} {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b) {α : Fin B → Fin B → ℝ}
    (hα : ∀ b i, 0 ≤ α b i)
    (hint : ∀ Φ ∈ ℋ, ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i))
    (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    BddAbove ((fun Φ : Fin B → C ↦
      weightedCrossLoss μ h ℓ Φ w α -
        empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α) '' ℋ) :=
  ⟨H * ∑ b, ∑ i, w b * α b i, fun _ ⟨Φ, hΦ, hEq⟩ ↦
    hEq ▸ (le_abs_self _).trans
      (abs_weightedCrossLoss_sub_empWeightedCrossLoss_le hm hℓ hw hα (hint Φ hΦ) S)⟩

/-- Uniform magnitude bound `|multiSourceSupExcess ... S| ≤ H * ∑ b, ∑ i, w b * α b i`. -/
theorem abs_multiSourceSupExcess_le {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)] {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b)
    {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i)
    (hint : ∀ Φ ∈ ℋ, ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i))
    (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    |multiSourceSupExcess μ m h ℓ ℋ w α S| ≤ H * ∑ b, ∑ i, w b * α b i := by
  have hK : 0 ≤ H * ∑ b, ∑ i, w b * α b i := mul_nonneg hH
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw b) (hα b i))
  rcases ℋ.eq_empty_or_nonempty with rfl | ⟨Φ₀, hΦ₀⟩
  · simpa using hK
  · have hbdd := bddAbove_multiSourceSupExcess hm hℓ hw hα hint S
    have h0 := abs_le.mp (abs_weightedCrossLoss_sub_empWeightedCrossLoss_le hm hℓ hw hα
      (hint Φ₀ hΦ₀) S)
    refine abs_le.mpr ⟨h0.1.trans (le_csSup hbdd ⟨Φ₀, hΦ₀, rfl⟩),
      csSup_le (Set.Nonempty.image _ ⟨Φ₀, hΦ₀⟩) fun _ ⟨Φ, hΦ, hEq⟩ ↦ ?_⟩
    exact hEq ▸ (le_abs_self _).trans
      (abs_weightedCrossLoss_sub_empWeightedCrossLoss_le hm hℓ hw hα (hint Φ hΦ) S)

/-- Countable-class Borel measurability of `multiSourceSupExcess`. -/
theorem measurable_multiSourceSupExcess {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    Measurable (multiSourceSupExcess μ m h ℓ ℋ w α) := by
  have hfun : multiSourceSupExcess μ m h ℓ ℋ w α = fun S ↦
      sSup ((fun Φ : Fin B → C ↦
        weightedCrossLoss μ h ℓ Φ w α -
          empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α) '' ℋ) :=
    funext fun S ↦ multiSourceSupExcess_def μ m h ℓ ℋ w α S
  rw [hfun]
  refine Measurable.sSup hcount fun Φ hΦ ↦ measurable_const.sub ?_
  simp_rw [empWeightedCrossLoss_def, empiricalBsLoss_def]
  refine Finset.measurable_sum _ fun b _ ↦ Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
  exact (hmeas Φ hΦ b).comp (measurable_pi_apply (⟨i, j⟩ : Σ i : Fin B, Fin (m i)))

/-- Single-coordinate bounded-differences stability of `multiSourceSupExcess` (`main.tex` line 449):
replacing coordinate `p = ⟨i, j⟩` changes `multiSourceSupExcess` by at most
`H * (∑ b, w b * α b p.1) / (m p.1 : ℝ)`. -/
theorem abs_multiSourceSupExcess_sub_le {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)] {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b)
    {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i)
    (hint : ∀ Φ ∈ ℋ, ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i))
    {p : Σ i : Fin B, Fin (m i)} {S S' : ∀ _ : Σ i : Fin B, Fin (m i), X × Y}
    (hSS' : ∀ q, q ≠ p → S q = S' q) :
    |multiSourceSupExcess μ m h ℓ ℋ w α S - multiSourceSupExcess μ m h ℓ ℋ w α S'| ≤
      H * (∑ b, w b * α b p.1) / (m p.1 : ℝ) := by
  have hc : 0 ≤ H * (∑ b, w b * α b p.1) / (m p.1 : ℝ) :=
    div_nonneg (mul_nonneg hH (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw b) (hα b p.1)))
      (Nat.cast_nonneg _)
  rcases ℋ.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  have hbddS := bddAbove_multiSourceSupExcess hm hℓ hw hα hint S
  have hbddS' := bddAbove_multiSourceSupExcess hm hℓ hw hα hint S'
  have hpt : ∀ Φ : Fin B → C,
      |empWeightedCrossLoss (fun i j ↦ S' ⟨i, j⟩) h ℓ Φ w α -
        empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α| ≤
      H * (∑ b, w b * α b p.1) / (m p.1 : ℝ) := by
    intro Φ
    rw [empWeightedCrossLoss_def, empWeightedCrossLoss_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∀ b : Fin B,
        |∑ i, w b * α b i * empiricalBsLoss (fun j ↦ S' ⟨i, j⟩) h ℓ (Φ b) -
          ∑ i, w b * α b i * empiricalBsLoss (fun j ↦ S ⟨i, j⟩) h ℓ (Φ b)| ≤
        w b * α b p.1 * (H / (m p.1 : ℝ)) := by
      intro b
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p.1]
      · rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hw b) (hα b p.1)),
          empiricalBsLoss_def, empiricalBsLoss_def, ← mul_sub, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single p.2, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_mul_inv, mul_comm H]
        · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr
            (Nat.cast_nonneg _))) (mul_nonneg (hw b) (hα b p.1))
          have h1 := isBoundedLoss_iff.mp hℓ (h (Φ b) (S' p).1) (S' p).2
          have h2 := isBoundedLoss_iff.mp hℓ (h (Φ b) (S p).1) (S p).2
          exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        · intro j _ hjp
          have hne_q : (⟨p.1, j⟩ : Σ i : Fin B, Fin (m i)) ≠ p := fun hq ↦
            hjp (by cases p; cases hq; rfl)
          rw [hSS' _ hne_q, sub_self]
        · simp
      · intro i _ hip
        have heq_i : (fun j : Fin (m i) ↦ S' ⟨i, j⟩) = (fun j : Fin (m i) ↦ S ⟨i, j⟩) := by
          funext j
          exact (hSS' ⟨i, j⟩ (fun hq ↦ hip (congrArg Sigma.fst hq))).symm
        rw [heq_i, sub_self]
      · simp
    calc
      ∑ b, |∑ i, w b * α b i * empiricalBsLoss (fun j ↦ S' ⟨i, j⟩) h ℓ (Φ b) -
          ∑ i, w b * α b i * empiricalBsLoss (fun j ↦ S ⟨i, j⟩) h ℓ (Φ b)|
        ≤ ∑ b, w b * α b p.1 * (H / (m p.1 : ℝ)) := Finset.sum_le_sum fun b _ ↦ hrow b
      _ = H * (∑ b, w b * α b p.1) / (m p.1 : ℝ) := by
          rw [← Finset.sum_mul]
          ring
  refine abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (csSup_le (hne.image _) ?_),
     sub_le_iff_le_add.mpr (csSup_le (hne.image _) ?_)⟩
  · rintro _ ⟨Φ, hΦ, rfl⟩
    have hdiff := (abs_le.mp (hpt Φ)).2
    have hle : weightedCrossLoss μ h ℓ Φ w α -
        empWeightedCrossLoss (fun i j ↦ S' ⟨i, j⟩) h ℓ Φ w α ≤
        multiSourceSupExcess μ m h ℓ ℋ w α S' := le_csSup hbddS' ⟨Φ, hΦ, rfl⟩
    linarith
  · rintro _ ⟨Φ, hΦ, rfl⟩
    have hdiff := (abs_le.mp (hpt Φ)).1
    have hle : weightedCrossLoss μ h ℓ Φ w α -
        empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α ≤
        multiSourceSupExcess μ m h ℓ ℋ w α S := le_csSup hbddS ⟨Φ, hΦ, rfl⟩
    linarith

/-- Exact variance proxy sum identity over all `∑ i m_i` coordinates (`main.tex` line 455):
$\sum_{i=1}^B \sum_{j=1}^{m_i} \left(\frac{H \sum_b w_b \alpha_{b,i}}{2 m_i}\right)^2 =
  \frac{1}{4} H^2 \sum_{i=1}^B m_i^{-1} \left(\sum_b w_b \alpha_{b,i}\right)^2$. -/
theorem sum_multiSource_variance_proxy_eq (m : Fin B → ℕ) (hm : ∀ i, 0 < m i)
    (H : ℝ) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    ∑ p : Σ i : Fin B, Fin (m i), ((H * (∑ b, w b * α b p.1) / (m p.1 : ℝ)) / 2) ^ 2 =
      (1 / 4 : ℝ) * H ^ 2 * ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
  field_simp
  norm_num

/-- Sub-Gaussian MGF bound for centered `multiSourceSupExcess` under the heterogeneous product
measure `Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)`. -/
theorem hasSubgaussianMGF_multiSourceSupExcess {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b) {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun S ↦ multiSourceSupExcess μ m h ℓ ℋ w α S -
        ∫ S', multiSourceSupExcess μ m h ℓ ℋ w α S'
          ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1))
      (∑ p : Σ i : Fin B, Fin (m i),
        (H * (∑ b, w b * α b p.1) / (m p.1 : ℝ)).toNNReal ^ 2 / 4)
      (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) := by
  have hint : ∀ Φ ∈ ℋ, ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i) :=
    fun Φ hΦ b i ↦ Integrable.of_bound (hmeas Φ hΦ b).aestronglyMeasurable H
      (ae_of_all (μ i) fun z ↦ by
        have hb := isBoundedLoss_iff.mp hℓ (h (Φ b) z.1) z.2
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2)
  exact hasSubgaussianMGF_pi_of_bounded_differences
    (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
    (multiSourceSupExcess μ m h ℓ ℋ w α)
    (measurable_multiSourceSupExcess μ m h ℓ hcount hmeas w α)
    (fun p ↦ H * (∑ b, w b * α b p.1) / (m p.1 : ℝ))
    (fun _ _ _ hSS' ↦ abs_multiSourceSupExcess_sub_le hm hH hℓ hw hα hint hSS')

/-- **One-sided McDiarmid tail bound for `multiSourceSupExcess`** (`main.tex` line 455):
for fixed weights `w` and mixing matrix `α`, the deviation of `multiSourceSupExcess` above its
mean by `t ≥ 0` has probability at most
$\exp\left(\frac{-2 t^2}{H^2 \sum_{i=1}^B m_i^{-1} (\sum_b w_b \alpha_{b,i})^2}\right)$. -/
theorem measureReal_multiSourceSupExcess_sub_ge_le {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hH : 0 < H) (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b) {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i)
    (hpos : 0 < ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)).real
      {S | t ≤ multiSourceSupExcess μ m h ℓ ℋ w α S -
        ∫ S', multiSourceSupExcess μ m h ℓ ℋ w α S'
          ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)} ≤
      Real.exp (-2 * t ^ 2 /
        (H ^ 2 * ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2)) := by
  have hsub := hasSubgaussianMGF_multiSourceSupExcess (μ := μ) hm hH.le hℓ hcount hmeas hw hα
  have htail := hsub.measure_ge_le ht
  have hc : ∀ p : Σ i : Fin B, Fin (m i),
      0 ≤ H * (∑ b, w b * α b p.1) / (m p.1 : ℝ) := fun p ↦
    div_nonneg (mul_nonneg hH.le (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw b) (hα b p.1)))
      (Nat.cast_nonneg _)
  have hv : (((∑ p : Σ i : Fin B, Fin (m i),
      (H * (∑ b, w b * α b p.1) / (m p.1 : ℝ)).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
      (1 / 4 : ℝ) * H ^ 2 * ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2 := by
    rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc,
      sum_multiSource_variance_proxy_eq m hm H w α]
  have hne_H : H ≠ 0 := hH.ne'
  have hne_S : (∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2) ≠ 0 := hpos.ne'
  refine htail.trans_eq (congrArg Real.exp ?_)
  rw [hv]
  field_simp
  norm_num

end MultiSourceSupExcess

/-! ### 3. Multi-Source Gini–Vapnik–Chervonenkis Symmetrization -/

section MultiSourceSymmetrization

variable {B : ℕ}

/-- Product integrability of `empWeightedCrossLoss` under `Measure.pi (fun p ↦ μ p.1)`. -/
theorem integrable_empWeightedCrossLoss_pi {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)] (m : Fin B → ℕ)
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ)
    (hint : ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i)) :
    Integrable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
      empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α)
      (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) := by
  simp_rw [empWeightedCrossLoss_def, empiricalBsLoss_def]
  refine integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun i _ ↦ ?_
  refine ((integrable_finsetSum _ fun j _ ↦ ?_).const_mul _).const_mul _
  exact (measurePreserving_eval (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
    ⟨i, j⟩).integrable_comp_of_integrable (hint b i)

/-- **Unbiasedness of `empWeightedCrossLoss`** (`main.tex` line 435): under independent multi-BS
sampling `Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)` with `m i > 0`,
$\mathbb{E}_S[\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S)] =
  \theta_{\Phi, \mathbf{w}, \bm{\alpha}}$. -/
theorem integral_empWeightedCrossLoss_pi {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)] {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) (Φ : Fin B → C) (w : Fin B → ℝ)
    (α : Fin B → Fin B → ℝ)
    (hint : ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i)) :
    ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
      empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α
      ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) =
      weightedCrossLoss μ h ℓ Φ w α := by
  set πμ := Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
  have hint_j : ∀ b i (j : Fin (m i)),
      Integrable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
        ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2) πμ := fun b i j ↦
    (measurePreserving_eval (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
      ⟨i, j⟩).integrable_comp_of_integrable (hint b i)
  simp_rw [empWeightedCrossLoss_def, empiricalBsLoss_def, weightedCrossLoss_def, expectedBsLoss_def]
  rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun i _ ↦
    ((integrable_finsetSum _ fun j _ ↦ hint_j b i j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦
    ((integrable_finsetSum _ fun j _ ↦ hint_j b i j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j b i j]
  have hcoord : ∀ j : Fin (m i),
      (∫ S, ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2 ∂πμ) =
        ∫ z : X × Y, ℓ (h (Φ b) z.1) z.2 ∂μ i := by
    intro j
    have hmap : Measure.map (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦ S ⟨i, j⟩)
        (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) = μ i :=
      (measurePreserving_eval (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) ⟨i, j⟩).map_eq
    have hae : AEStronglyMeasurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2)
        (Measure.map (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦ S ⟨i, j⟩)
          (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1))) :=
      hmap.symm ▸ (hint b i).aestronglyMeasurable
    dsimp only [πμ]
    rw [← hmap, integral_map (measurable_pi_apply (⟨i, j⟩ : Σ i : Fin B, Fin (m i))).aemeasurable
      hae]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmi : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
  field_simp

private def sampleCoordSwap {ι α : Type*} (σ : ι → ℤˣ) (q : (ι → α) × (ι → α)) :
    (ι → α) × (ι → α) :=
  (fun p ↦ if σ p = 1 then q.1 p else q.2 p, fun p ↦ if σ p = 1 then q.2 p else q.1 p)

private lemma measurePreserving_sampleCoordSwap {ι α : Type*} [MeasurableSpace α] [Fintype ι]
    (ν : ι → Measure α) [∀ p, IsProbabilityMeasure (ν p)] (σ : ι → ℤˣ) :
    MeasurePreserving (sampleCoordSwap (α := α) σ)
      ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α ι
  let f (p : ι) : α × α → α × α := if σ p = 1 then id else Prod.swap
  have mp_f : ∀ p : ι, MeasurePreserving (f p) ((ν p).prod (ν p)) ((ν p).prod (ν p)) := fun p ↦ by
    by_cases h : σ p = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α ι ν ν
  rw [← show (e1 ∘ (fun (z : ι → α × α) p ↦ f p (z p)) ∘ e1.symm) = sampleCoordSwap σ by
    ext q p <;> by_cases h : σ p = 1 <;> simp [e1, f, sampleCoordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma empWeightedCrossLoss_sub_sampleCoordSwap {X Y C : Type*} {m : Fin B → ℕ}
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ)
    (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ)
    (q : (∀ _ : Σ i : Fin B, Fin (m i), X × Y) × (∀ _ : Σ i : Fin B, Fin (m i), X × Y)) :
    empWeightedCrossLoss (fun i j ↦ (sampleCoordSwap σ q).2 ⟨i, j⟩) h ℓ Φ w α -
      empWeightedCrossLoss (fun i j ↦ (sampleCoordSwap σ q).1 ⟨i, j⟩) h ℓ Φ w α =
    weightedRademacherSum (fun i j ↦ q.2 ⟨i, j⟩) h ℓ w α Φ σ +
      weightedRademacherSum (fun i j ↦ q.1 ⟨i, j⟩) h ℓ w α Φ (-σ) := by
  rw [empWeightedCrossLoss_def, empWeightedCrossLoss_def, weightedRademacherSum_def,
    weightedRademacherSum_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empiricalBsLoss_def, empiricalBsLoss_def, ← mul_sub, ← mul_sub, ← mul_add, ← mul_assoc,
    ← div_eq_mul_inv, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Int.units_eq_one_or (σ ⟨i, j⟩) with hs | hs <;> simp [sampleCoordSwap, hs] <;> ring

private lemma measurable_weightedRademacherSum {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m : Fin B → ℕ} {h : C → X → Y} {ℓ : Y → Y → ℝ} {Φ : Fin B → C}
    (hmeas : ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ) :
    Measurable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
      weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) := by
  simp_rw [weightedRademacherSum_def]
  refine Finset.measurable_sum _ fun b _ ↦ Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_)
  exact (hmeas b).comp (measurable_pi_apply (⟨i, j⟩ : Σ i : Fin B, Fin (m i)))

private lemma integrable_weightedRademacherSum {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    (m : Fin B → ℕ) (h : C → X → Y) (ℓ : Y → Y → ℝ) (Φ : Fin B → C) (w : Fin B → ℝ)
    (α : Fin B → Fin B → ℝ) (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ)
    (hint : ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i)) :
    Integrable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
      weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ)
      (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) := by
  simp_rw [weightedRademacherSum_def]
  refine integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun i _ ↦
    (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
  exact ((measurePreserving_eval (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
    ⟨i, j⟩).integrable_comp_of_integrable (hint b i)).const_mul _

private lemma abs_weightedRademacherSum_le {X Y C : Type*} {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hℓ : IsBoundedLoss ℓ H) {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b)
    {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i) (Φ : Fin B → C)
    (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ) (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    |weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ| ≤ H * ∑ b, ∑ i, w b * α b i := by
  rw [weightedRademacherSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ b, |∑ i, (w b * α b i / (m i : ℝ)) *
        ∑ j : Fin (m i), ((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2|
      ≤ ∑ b, ∑ i, w b * α b i * H := by
        refine Finset.sum_le_sum fun b _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)
        have hmi : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
        rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (hw b) (hα b i)) hmi.le)]
        have hsum_j : |∑ j : Fin (m i),
            ((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2| ≤ (m i : ℝ) * H := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ j : Fin (m i),
                |((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2|
              ≤ ∑ _j : Fin (m i), H := Finset.sum_le_sum fun j _ ↦ by
                have hb := isBoundedLoss_iff.mp hℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2
                rcases Int.units_eq_one_or (σ ⟨i, j⟩) with hs | hs <;> simp [hs,
                  abs_of_nonneg hb.1, hb.2]
            _ = (m i : ℝ) * H := by simp
        calc
          (w b * α b i / (m i : ℝ)) * |∑ j : Fin (m i),
              ((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2|
            ≤ (w b * α b i / (m i : ℝ)) * ((m i : ℝ) * H) :=
              mul_le_mul_of_nonneg_left hsum_j
                (div_nonneg (mul_nonneg (hw b) (hα b i)) hmi.le)
          _ = w b * α b i * H := by
              have hne_i : (m i : ℝ) ≠ 0 := hmi.ne'
              field_simp
    _ = H * ∑ b, ∑ i, w b * α b i := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma abs_weightedRademacherSum_le_of_isSimplexWeight {X Y C : Type*} {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hℓ : IsBoundedLoss ℓ H) {w : Fin B → ℝ} (hw : IsSimplexWeight w)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) (Φ : Fin B → C)
    (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ) (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    |weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ| ≤ H := by
  rw [isSimplexWeight_iff] at hw
  rw [isMixingMatrix_iff] at hα
  refine (abs_weightedRademacherSum_le hm h ℓ hℓ hw.1 (fun b ↦ (hα b).1) Φ σ S).trans_eq ?_
  simp_rw [← Finset.mul_sum, (hα _).2, mul_one, hw.2, mul_one]

private lemma integrable_expect_sSup_weightedRademacherSum {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b) {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i) :
    Integrable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
      𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
        sSup ((fun Φ : Fin B → C ↦
          weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) '' ℋ))
      (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) := by
  classical
  let K : ℝ := H * ∑ b, ∑ i, w b * α b i
  have hK : 0 ≤ K := mul_nonneg hH
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw b) (hα b i))
  refine (integrable_const K).mono' ?_ (ae_of_all _ fun S ↦ ?_)
  · simp_rw [Fintype.expect_eq_sum_div_card]
    exact ((Finset.measurable_sum _ fun σ _ ↦ Measurable.sSup hcount fun Φ hΦ ↦
      measurable_weightedRademacherSum (hmeas Φ hΦ) w α σ).div_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (Finset.abs_expect_le Finset.univ _).trans
      (Finset.expect_le Finset.univ_nonempty fun σ _ ↦ ?_)
    rcases ℋ.eq_empty_or_nonempty with rfl | ⟨Φ₀, hΦ₀⟩
    · simpa using hK
    have hbdd : BddAbove ((fun Φ : Fin B → C ↦
        weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) '' ℋ) :=
      ⟨K, fun _ ⟨Φ, _, hEq⟩ ↦
        hEq ▸ (le_abs_self _).trans (abs_weightedRademacherSum_le hm h ℓ hℓ hw hα Φ σ S)⟩
    refine abs_le.mpr ⟨?_, csSup_le (Set.Nonempty.image _ ⟨Φ₀, hΦ₀⟩) fun _ ⟨Φ, _, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (abs_weightedRademacherSum_le hm h ℓ hℓ hw hα Φ σ S)⟩
    exact (abs_le.mp (abs_weightedRademacherSum_le hm h ℓ hℓ hw hα Φ₀ σ S)).1.trans
      (le_csSup hbdd ⟨Φ₀, hΦ₀, rfl⟩)

private lemma measurable_sup'_finset {Ω ι : Type*} [MeasurableSpace Ω] (ℱ : Finset ι)
    (hℱ : ℱ.Nonempty) (g : ι → Ω → ℝ) (hg : ∀ j ∈ ℱ, Measurable (g j)) :
    Measurable (fun x ↦ ℱ.sup' hℱ fun j ↦ g j x) := by
  induction hℱ using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma integrable_sup'_finset {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (ℱ : Finset ι) (hℱ : ℱ.Nonempty) (g : ι → Ω → ℝ) (hg_meas : ∀ j ∈ ℱ, Measurable (g j))
    (hg_int : ∀ j ∈ ℱ, Integrable (g j) ν) :
    Integrable (fun x ↦ ℱ.sup' hℱ fun j ↦ g j x) ν := by
  refine Integrable.mono' (integrable_finsetSum ℱ fun j hj ↦ (hg_int j hj).norm)
    (measurable_sup'_finset ℱ hℱ g hg_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨j₀, hj₀, hsup⟩ := ℱ.exists_mem_eq_sup' hℱ fun j ↦ g j x
  rw [hsup]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (g j x)) hj₀

private lemma tendsto_sup'_range_of_bddAbove {ι : Type*} (u : ℕ → ι) (φ : ι → ℝ)
    (hbdd : BddAbove (range fun k ↦ φ (u k))) :
    Tendsto (fun n : ℕ ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ φ (u k))
      atTop (𝓝 (sSup (range fun k ↦ φ (u k)))) :=
  tendsto_atTop_isLUB
    (fun _ _ hmn ↦ Finset.sup'_mono (fun k ↦ φ (u k))
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
    ⟨by rintro _ ⟨n, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩,
     fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, h⟩ ↦ h ▸ (Finset.le_sup' (fun j ↦ φ (u j))
       (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩

/-- **Multi-source Gini–Vapnik–Chervonenkis symmetrization for nonempty finite classes**
(`main.tex` lines 466–483). -/
theorem integral_multiSourceSupExcess_finset_le {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    {ℱ : Finset (Fin B → C)} (hℱ : ℱ.Nonempty)
    (hmeas : ∀ Φ ∈ ℱ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    (hint : ∀ Φ ∈ ℱ, ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i))
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
      multiSourceSupExcess μ m h ℓ (ℱ : Set (Fin B → C)) w α S
      ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) ≤
      2 * weightedRademacherComplexity μ m h ℓ (ℱ : Set (Fin B → C)) w α := by
  classical
  set πμ := Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
  let diffSup (q : (∀ _ : Σ i : Fin B, Fin (m i), X × Y) ×
      (∀ _ : Σ i : Fin B, Fin (m i), X × Y)) : ℝ :=
    ℱ.sup' hℱ fun Φ ↦
      empWeightedCrossLoss (fun i j ↦ q.2 ⟨i, j⟩) h ℓ Φ w α -
        empWeightedCrossLoss (fun i j ↦ q.1 ⟨i, j⟩) h ℓ Φ w α
  have hm_emp : ∀ Φ ∈ ℱ, Measurable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
      empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α) := by
    intro Φ hΦ
    simp_rw [empWeightedCrossLoss_def, empiricalBsLoss_def]
    refine Finset.measurable_sum _ fun b _ ↦ Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
    exact (hmeas Φ hΦ b).comp (measurable_pi_apply (⟨i, j⟩ : Σ i : Fin B, Fin (m i)))
  have hm_d : ∀ Φ ∈ ℱ, Measurable fun q : (∀ _ : Σ i : Fin B, Fin (m i), X × Y) ×
      (∀ _ : Σ i : Fin B, Fin (m i), X × Y) ↦
      empWeightedCrossLoss (fun i j ↦ q.2 ⟨i, j⟩) h ℓ Φ w α -
        empWeightedCrossLoss (fun i j ↦ q.1 ⟨i, j⟩) h ℓ Φ w α := fun Φ hΦ ↦
    ((hm_emp Φ hΦ).comp measurable_snd).sub ((hm_emp Φ hΦ).comp measurable_fst)
  have hdiff_meas : Measurable diffSup := measurable_sup'_finset ℱ hℱ _ hm_d
  have hdiff_int : Integrable diffSup (πμ.prod πμ) :=
    integrable_sup'_finset ℱ hℱ _ hm_d fun Φ hΦ ↦
      ((integrable_empWeightedCrossLoss_pi m h ℓ Φ w α (hint Φ hΦ)).comp_snd _).sub
        ((integrable_empWeightedCrossLoss_pi m h ℓ Φ w α (hint Φ hΦ)).comp_fst _)
  have hsup_int : Integrable (multiSourceSupExcess μ m h ℓ (ℱ : Set (Fin B → C)) w α) πμ :=
    (integrable_sup'_finset ℱ hℱ _
      (fun Φ hΦ ↦ measurable_const.sub (hm_emp Φ hΦ))
      (fun Φ hΦ ↦ (integrable_const _).sub
        (integrable_empWeightedCrossLoss_pi m h ℓ Φ w α (hint Φ hΦ)))).congr
      (ae_of_all _ fun S ↦ (multiSourceSupExcess_coe_finset_eq_sup' μ m h ℓ hℱ w α S).symm)
  have hdesym : ∫ S, multiSourceSupExcess μ m h ℓ (ℱ : Set (Fin B → C)) w α S ∂πμ ≤
      ∫ q, diffSup q ∂(πμ.prod πμ) := by
    refine (integral_mono_ae hsup_int hdiff_int.integral_prod_left ?_).trans_eq
      (integral_prod diffSup hdiff_int).symm
    filter_upwards [hdiff_int.prod_right_ae] with S hS_int
    rw [multiSourceSupExcess_coe_finset_eq_sup' μ m h ℓ hℱ]
    refine (Finset.sup'_le_iff hℱ _).mpr fun Φ hΦ ↦ ?_
    have hemp_Φ := integrable_empWeightedCrossLoss_pi m h ℓ Φ w α (hint Φ hΦ)
    rw [← integral_empWeightedCrossLoss_pi hm h ℓ Φ w α (hint Φ hΦ),
      ← one_smul ℝ (empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α),
      ← probReal_univ (μ := πμ), ← integral_const, ← integral_sub hemp_Φ (integrable_const _)]
    exact integral_mono (hemp_Φ.sub (integrable_const _)) hS_int fun S' ↦
      Finset.le_sup' (fun Ψ ↦ empWeightedCrossLoss (fun i j ↦ S' ⟨i, j⟩) h ℓ Ψ w α -
        empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Ψ w α) hΦ
  let radTerm (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ)
      (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) : ℝ :=
    ℱ.sup' hℱ fun Φ ↦ weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ
  have hrad_int : ∀ σ, Integrable (radTerm σ) πμ := fun σ ↦
    integrable_sup'_finset ℱ hℱ _
      (fun Φ hΦ ↦ measurable_weightedRademacherSum (hmeas Φ hΦ) w α σ)
      (fun Φ hΦ ↦ integrable_weightedRademacherSum m h ℓ Φ w α σ (hint Φ hΦ))
  have hswap_le : ∀ σ, ∫ q, diffSup q ∂(πμ.prod πμ) ≤
      (∫ S', radTerm σ S' ∂πμ) + ∫ S, radTerm (-σ) S ∂πμ := fun σ ↦ by
    have hmp := measurePreserving_sampleCoordSwap (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) σ
    have hi1 := (hrad_int σ).comp_snd πμ
    have hi2 := (hrad_int (-σ)).comp_fst πμ
    rw [show ∫ q, diffSup q ∂(πμ.prod πμ) = ∫ q, diffSup (sampleCoordSwap σ q) ∂(πμ.prod πμ) by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable hdiff_meas.aestronglyMeasurable]
    refine (integral_mono ((integrable_map_measure hdiff_meas.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq])) (hi1.add hi2) fun q ↦
        (Finset.sup'_le_iff hℱ _).mpr fun Φ hΦ ↦ ?_).trans_eq
      (by rw [integral_add' hi1 hi2, integral_prod_symm _ hi1, integral_prod _ hi2]; simp)
    rw [empWeightedCrossLoss_sub_sampleCoordSwap]
    exact add_le_add
      (Finset.le_sup' (fun Ψ ↦ weightedRademacherSum (fun i j ↦ q.2 ⟨i, j⟩) h ℓ w α Ψ σ) hΦ)
      (Finset.le_sup' (fun Ψ ↦ weightedRademacherSum (fun i j ↦ q.1 ⟨i, j⟩) h ℓ w α Ψ (-σ)) hΦ)
  have havg := Finset.le_expect Finset.univ_nonempty fun σ (_ : σ ∈ Finset.univ) ↦ hswap_le σ
  have hneg : (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ, ∫ S, radTerm (-σ) S ∂πμ) =
      𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ, ∫ S, radTerm σ S ∂πμ :=
    Fintype.expect_equiv (Equiv.neg ((Σ i : Fin B, Fin (m i)) → ℤˣ)) _ _ fun _ ↦ rfl
  have hexp_int : (𝔼 σ, ∫ S, radTerm σ S ∂πμ) =
      weightedRademacherComplexity μ m h ℓ (ℱ : Set (Fin B → C)) w α := by
    rw [weightedRademacherComplexity_def, Fintype.expect_eq_sum_div_card,
      ← integral_finsetSum _ fun σ _ ↦ hrad_int σ, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
    dsimp only
    rw [Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦
      Finset.sup'_eq_csSup_image ℱ hℱ _)
  rw [Finset.expect_add_distrib, hneg, hexp_int] at havg
  linarith

/-- **Multi-source Gini–Vapnik–Chervonenkis symmetrization** (`main.tex` line 483):
for a countable bounded policy class $\mathcal{H}$,
$\mathbb{E}_S[\Upsilon(S)] \le 2 \mathcal{R}_{\mathbf{w}}(\mathcal{H})$. -/
theorem integral_multiSourceSupExcess_le_two_mul {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    {w : Fin B → ℝ} (hw : ∀ b, 0 ≤ w b) {α : Fin B → Fin B → ℝ} (hα : ∀ b i, 0 ≤ α b i) :
    ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
      multiSourceSupExcess μ m h ℓ ℋ w α S
      ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) ≤
      2 * weightedRademacherComplexity μ m h ℓ ℋ w α := by
  classical
  set πμ := Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
  rcases ℋ.eq_empty_or_nonempty with rfl | hne
  · simp [weightedRademacherComplexity_def]
  obtain ⟨g, rfl⟩ := hcount.exists_eq_range hne
  have hint_g : ∀ Φ ∈ range g, ∀ b i,
      Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i) :=
    fun Φ hΦ b i ↦ Integrable.of_bound (hmeas Φ hΦ b).aestronglyMeasurable H
      (ae_of_all (μ i) fun z ↦ by
        have hb := isBoundedLoss_iff.mp hℓ (h (Φ b) z.1) z.2
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2)
  let K : ℝ := H * ∑ b, ∑ i, w b * α b i
  let ℱ (n : ℕ) : Finset (Fin B → C) := (Finset.range (n + 1)).image g
  have hℱ_ne : ∀ n, (ℱ n).Nonempty := fun _ ↦ Finset.Nonempty.image Finset.nonempty_range_add_one g
  have hℱ_sub : ∀ n, (ℱ n : Set (Fin B → C)) ⊆ range g := fun _ _ hΦ ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hΦ; hk ▸ mem_range_self k
  have hmℱ (n) : ∀ Φ ∈ ℱ n, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) :=
    fun Φ hΦ b ↦ hmeas Φ (hℱ_sub n hΦ) b
  have hiℱ (n) : ∀ Φ ∈ ℱ n, ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i) :=
    fun Φ hΦ b i ↦ hint_g Φ (hℱ_sub n hΦ) b i
  have hrad_int_range := integrable_expect_sSup_weightedRademacherSum (μ := μ) hm (h := h) ℓ hH hℓ
    hcount hmeas hw hα
  have hstep : ∀ n : ℕ,
      ∫ S, multiSourceSupExcess μ m h ℓ (ℱ n : Set (Fin B → C)) w α S ∂πμ ≤
        2 * weightedRademacherComplexity μ m h ℓ (range g) w α := by
    intro n
    have hrad_int_n := integrable_expect_sSup_weightedRademacherSum (μ := μ) hm (h := h) ℓ hH hℓ
      (ℱ n).finite_toSet.countable (hmℱ n) hw hα
    have hrad_mono : weightedRademacherComplexity μ m h ℓ (ℱ n : Set (Fin B → C)) w α ≤
        weightedRademacherComplexity μ m h ℓ (range g) w α := by
      rw [weightedRademacherComplexity_def, weightedRademacherComplexity_def]
      refine integral_mono hrad_int_n hrad_int_range fun S ↦
        Finset.expect_le_expect fun σ _ ↦ ?_
      exact csSup_le_csSup
        ⟨K, fun _ ⟨Φ, _, hEq⟩ ↦
          hEq ▸ (le_abs_self _).trans (abs_weightedRademacherSum_le hm h ℓ hℓ hw hα Φ σ S)⟩
        ((hℱ_ne n).to_set.image _) (image_mono (hℱ_sub n))
    linarith [integral_multiSourceSupExcess_finset_le hm h ℓ (hℱ_ne n) (hmℱ n) (hiℱ n) w α]
  have htend : Tendsto
      (fun n : ℕ ↦ ∫ S, multiSourceSupExcess μ m h ℓ (ℱ n : Set (Fin B → C)) w α S ∂πμ)
      atTop (𝓝 (∫ S, multiSourceSupExcess μ m h ℓ (range g) w α S ∂πμ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ (measurable_multiSourceSupExcess μ m h ℓ (ℱ n).finite_toSet.countable
        (hmℱ n) w α).aestronglyMeasurable)
      (integrable_const K)
      (fun n ↦ ae_of_all _ fun S ↦ (Real.norm_eq_abs _).trans_le
        (abs_multiSourceSupExcess_le hm hH hℓ hw hα (hiℱ n) S))
      (ae_of_all _ fun S ↦ ?_)
    rw [show (fun n : ℕ ↦ multiSourceSupExcess μ m h ℓ (ℱ n : Set (Fin B → C)) w α S) =
        fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
          weightedCrossLoss μ h ℓ (g k) w α -
            empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ (g k) w α from
      funext fun n ↦ by
        rw [multiSourceSupExcess_coe_finset_eq_sup' μ m h ℓ (hℱ_ne n), Finset.sup'_image]
        rfl,
      multiSourceSupExcess_def, ← range_comp]
    exact tendsto_sup'_range_of_bddAbove g
      (fun Φ ↦ weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α)
      ⟨K, fun _ ⟨k, hk⟩ ↦ hk ▸ (le_abs_self _).trans
        (abs_weightedCrossLoss_sub_empWeightedCrossLoss_le hm hℓ hw hα
          (hint_g (g k) (mem_range_self k)) S)⟩
  exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- Uniform upper bound `weightedRademacherComplexity μ m h ℓ ℋ w α ≤ H` when `w` is a simplex
weight vector and `α` is a row-stochastic mixing matrix. -/
theorem weightedRademacherComplexity_le_of_isSimplexWeight {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) (ℋ : Set (Fin B → C))
    {w : Fin B → ℝ} (hw : IsSimplexWeight w) {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    weightedRademacherComplexity μ m h ℓ ℋ w α ≤ H := by
  rcases ℋ.eq_empty_or_nonempty with rfl | hne
  · simpa [weightedRademacherComplexity_def] using hH
  rw [weightedRademacherComplexity_def]
  have hpt : ∀ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
      (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
        sSup ((fun Φ : Fin B → C ↦
          weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) '' ℋ)) ≤ H := by
    intro S
    refine Finset.expect_le Finset.univ_nonempty fun σ _ ↦ csSup_le (hne.image _) ?_
    rintro _ ⟨Φ, _, rfl⟩
    exact (le_abs_self _).trans
      (abs_weightedRademacherSum_le_of_isSimplexWeight hm h ℓ hℓ hw hα Φ σ S)
  by_cases hint_f : Integrable
      (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
        𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
          sSup ((fun Φ : Fin B → C ↦
            weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) '' ℋ))
      (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1))
  · calc
      ∫ S, (𝔼 σ, sSup ((fun Φ ↦ weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) '' ℋ))
          ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
        ≤ ∫ _ : ∀ _ : Σ i : Fin B, Fin (m i), X × Y, H
            ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) :=
          integral_mono hint_f (integrable_const H) hpt
      _ = H := by simp
  · rw [integral_undef hint_f]
    exact hH

/-- **Minimax multi-source symmetrization** (`main.tex` line 484): for any `w ∈ Λ` where `Λ` is a
subset of the probability simplex $\Delta_B$ and `α` is a row-stochastic mixing matrix,
$\mathbb{E}_S[\Upsilon(S)] \le 2 \mathcal{R}_\Lambda(\mathcal{H})$. -/
theorem integral_multiSourceSupExcess_le_two_mul_minimax {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    {Λ : Set (Fin B → ℝ)} (hΛ : ∀ w' ∈ Λ, IsSimplexWeight w') {w : Fin B → ℝ} (hw : w ∈ Λ)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
      multiSourceSupExcess μ m h ℓ ℋ w α S
      ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) ≤
      2 * minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α := by
  have hw_simp : IsSimplexWeight w := hΛ w hw
  have hα_nonneg : ∀ b i, 0 ≤ α b i := fun b ↦ ((isMixingMatrix_iff.mp hα) b).1
  have hsym := integral_multiSourceSupExcess_le_two_mul (μ := μ) hm h ℓ hH hℓ hcount hmeas
    (isSimplexWeight_iff.mp hw_simp).1 hα_nonneg
  have hbdd : BddAbove ((fun w' : Fin B → ℝ ↦
      weightedRademacherComplexity μ m h ℓ ℋ w' α) '' Λ) :=
    ⟨H, fun _ ⟨w', hw', hEq⟩ ↦
      hEq ▸ weightedRademacherComplexity_le_of_isSimplexWeight hm h ℓ hH hℓ ℋ (hΛ w' hw') hα⟩
  have hle : weightedRademacherComplexity μ m h ℓ ℋ w α ≤
      minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α := by
    rw [minimaxWeightedRademacherComplexity_def]
    exact le_csSup hbdd ⟨w, hw, rfl⟩
  linarith

private lemma sSup_joint_mixing_eq_sup'_rows {X Y C : Type*} {m : Fin B → ℕ}
    (hB : 0 < B) (h : C → X → Y) (ℓ : Y → Y → ℝ) (ℋ : Set (Fin B → C))
    (w : Fin B → ℝ) (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ)
    (S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y) :
    sSup ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
        weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
      (ℋ ×ˢ {α | IsMixingMatrix α})) =
    sSup ((fun Φ : Fin B → C ↦
      ∑ b : Fin B, (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hB))
        fun i : Fin B ↦
          (w b / (m i : ℝ)) *
            ∑ j : Fin (m i), ((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2)) ''
      ℋ) := by
  have : Nonempty (Fin B) := Fin.pos_iff_nonempty.mp hB
  rcases ℋ.eq_empty_or_nonempty with rfl | ⟨Φ₀, hΦ₀⟩
  · simp
  let rowTerm (Φ : Fin B → C) (b i : Fin B) : ℝ :=
    (w b / (m i : ℝ)) *
      ∑ j : Fin (m i), ((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S ⟨i, j⟩).1) (S ⟨i, j⟩).2
  let maxRow (Φ : Fin B → C) : ℝ :=
    ∑ b : Fin B, Finset.univ.sup' Finset.univ_nonempty fun i : Fin B ↦ rowTerm Φ b i
  change _ = sSup (maxRow '' ℋ)
  have hrow_eq : ∀ (Φ : Fin B → C) (α : Fin B → Fin B → ℝ),
      weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ =
        ∑ b : Fin B, ∑ i : Fin B, α b i * rowTerm Φ b i := by
    intro Φ α
    rw [weightedRademacherSum_def]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [rowTerm]
    ring
  have hle_max : ∀ (Φ : Fin B → C) {α : Fin B → Fin B → ℝ}, IsMixingMatrix α →
      weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ ≤ maxRow Φ := by
    intro Φ α hα
    rw [isMixingMatrix_iff] at hα
    rw [hrow_eq]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    calc
      ∑ i : Fin B, α b i * rowTerm Φ b i
        ≤ ∑ i : Fin B, α b i *
            Finset.univ.sup' Finset.univ_nonempty (fun j : Fin B ↦ rowTerm Φ b j) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin B ↦ rowTerm Φ b j) (Finset.mem_univ i)) ((hα b).1 i)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin B ↦ rowTerm Φ b j) := by
          rw [← Finset.sum_mul, (hα b).2, one_mul]
  have hex_att : ∀ Φ : Fin B → C,
      ∃ α : Fin B → Fin B → ℝ, IsMixingMatrix α ∧
        weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ = maxRow Φ := by
    intro Φ
    choose i₀ hi₀ using fun b : Fin B ↦
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin B ↦ rowTerm Φ b i)
    refine ⟨fun b i ↦ if i = i₀ b then 1 else 0, ?_, ?_⟩
    · rw [isMixingMatrix_iff]
      intro b
      exact ⟨fun i ↦ by split_ifs <;> norm_num, by simp⟩
    · rw [hrow_eq]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single (i₀ b)]
      · simp [(hi₀ b).2]
      · intro i _ hne_i
        simp [hne_i]
      · simp
  by_cases hbdd2 : BddAbove (maxRow '' ℋ)
  · obtain ⟨M, hM⟩ := hbdd2
    have hbdd1 : BddAbove ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
        weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
        (ℋ ×ˢ {α | IsMixingMatrix α})) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨⟨Φ, α⟩, ⟨hΦ, hα⟩, rfl⟩
      exact (hle_max Φ hα).trans (hM ⟨Φ, hΦ, rfl⟩)
    obtain ⟨α₀, hα₀, _⟩ := hex_att Φ₀
    have hne1 : (ℋ ×ˢ {α | IsMixingMatrix α}).Nonempty :=
      Set.Nonempty.prod ⟨Φ₀, hΦ₀⟩ ⟨α₀, hα₀⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne1.image _) ?_
      rintro _ ⟨⟨Φ, α⟩, ⟨hΦ, hα⟩, rfl⟩
      exact (hle_max Φ hα).trans (le_csSup ⟨M, hM⟩ ⟨Φ, hΦ, rfl⟩)
    · refine csSup_le (Set.Nonempty.image _ ⟨Φ₀, hΦ₀⟩) ?_
      rintro _ ⟨Φ, hΦ, rfl⟩
      obtain ⟨α', hα', hEq⟩ := hex_att Φ
      rw [← hEq]
      exact le_csSup hbdd1 ⟨(Φ, α'), ⟨hΦ, hα'⟩, rfl⟩
  · have hnot1 : ¬ BddAbove ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
        weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
        (ℋ ×ˢ {α | IsMixingMatrix α})) := by
      rintro ⟨M, hM⟩
      refine hbdd2 ⟨M, ?_⟩
      rintro _ ⟨Φ, hΦ, rfl⟩
      obtain ⟨α', hα', hEq⟩ := hex_att Φ
      rw [← hEq]
      exact hM ⟨(Φ, α'), ⟨hΦ, hα'⟩, rfl⟩
    rw [Real.sSup_of_not_bddAbove hnot1, Real.sSup_of_not_bddAbove hbdd2]

/-- **Fixed-weight domination by the joint policy-and-mixing Rademacher complexity**:
for any row-stochastic mixing matrix `α` (`IsMixingMatrix α`), `weightedRademacherComplexity` at
`(w, α)` is bounded above by the inner expectation in `supAlphaWeightedRademacherComplexity`. -/
theorem weightedRademacherComplexity_le_supAlpha {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    {w : Fin B → ℝ} (hw : IsSimplexWeight w) {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    weightedRademacherComplexity μ m h ℓ ℋ w α ≤
      ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
        (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
          sSup ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
            weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
            (ℋ ×ˢ {α' | IsMixingMatrix α'})))
        ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) := by
  classical
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rcases ℋ.eq_empty_or_nonempty with rfl | hne <;>
      simp [weightedRademacherComplexity_def, weightedRademacherSum_def, *]
  have : Nonempty (Fin B) := Fin.pos_iff_nonempty.mp hB
  rcases ℋ.eq_empty_or_nonempty with rfl | ⟨Φ₀, hΦ₀⟩
  · simp [weightedRademacherComplexity_def]
  set πμ := Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
  rw [weightedRademacherComplexity_def]
  have h1_int := integrable_expect_sSup_weightedRademacherSum (μ := μ) hm (h := h) ℓ hH hℓ
    hcount hmeas (isSimplexWeight_iff.mp hw).1 (fun b ↦ ((isMixingMatrix_iff.mp hα) b).1)
  have h2_int : Integrable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
      𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
        sSup ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
          weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
          (ℋ ×ˢ {α' | IsMixingMatrix α'}))) πμ := by
    simp_rw [sSup_joint_mixing_eq_sup'_rows hB h ℓ ℋ w]
    refine (integrable_const H).mono' ?_ (ae_of_all _ fun S ↦ ?_)
    · simp_rw [Fintype.expect_eq_sum_div_card]
      refine ((Finset.measurable_sum _ fun σ _ ↦ Measurable.sSup hcount fun Φ hΦ ↦ ?_).div_const
        _).aestronglyMeasurable
      refine Finset.measurable_sum _ fun b _ ↦
        measurable_sup'_finset Finset.univ _ _ fun i _ ↦
          measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_)
      exact (hmeas Φ hΦ b).comp (measurable_pi_apply (⟨i, j⟩ : Σ i : Fin B, Fin (m i)))
    · rw [Real.norm_eq_abs]
      refine (Finset.abs_expect_le Finset.univ _).trans
        (Finset.expect_le Finset.univ_nonempty fun σ _ ↦ ?_)
      rw [← sSup_joint_mixing_eq_sup'_rows hB h ℓ ℋ w σ S]
      have hbdd : BddAbove ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
          weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
          (ℋ ×ˢ {α' | IsMixingMatrix α'})) :=
        ⟨H, fun _ ⟨⟨Φ, α'⟩, ⟨_, hα'⟩, hEq⟩ ↦
          hEq ▸ (le_abs_self _).trans (abs_weightedRademacherSum_le_of_isSimplexWeight hm h ℓ hℓ
            hw hα' Φ σ S)⟩
      refine abs_le.mpr ⟨?_, csSup_le
        ((Set.Nonempty.prod ⟨Φ₀, hΦ₀⟩ ⟨α, hα⟩).image _) fun _ ⟨⟨Φ, α'⟩, ⟨_, hα'⟩, hEq⟩ ↦
          hEq ▸ (le_abs_self _).trans (abs_weightedRademacherSum_le_of_isSimplexWeight hm h ℓ hℓ
            hw hα' Φ σ S)⟩
      exact (abs_le.mp (abs_weightedRademacherSum_le_of_isSimplexWeight hm h ℓ hℓ
        hw hα Φ₀ σ S)).1.trans (le_csSup hbdd ⟨(Φ₀, α), ⟨hΦ₀, hα⟩, rfl⟩)
  refine integral_mono h1_int h2_int fun S ↦ Finset.expect_le_expect fun σ _ ↦ ?_
  have hbdd : BddAbove ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
      weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
      (ℋ ×ˢ {α' | IsMixingMatrix α'})) :=
    ⟨H, fun _ ⟨⟨Φ, α'⟩, ⟨_, hα'⟩, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (abs_weightedRademacherSum_le_of_isSimplexWeight hm h ℓ hℓ
        hw hα' Φ σ S)⟩
  refine csSup_le (Set.Nonempty.image _ ⟨Φ₀, hΦ₀⟩) fun _ ⟨Φ, hΦ, hEq⟩ ↦ ?_
  exact hEq ▸ le_csSup hbdd ⟨(Φ, α), ⟨hΦ, hα⟩, rfl⟩

/-- **Minimax complexity bound by joint policy-and-mixing Rademacher complexity**:
for any row-stochastic mixing matrix `α` (`IsMixingMatrix α`),
$\mathcal{R}_\Lambda(\mathcal{H}) \le \mathcal{R}_\Lambda^{\mathrm{joint}}(\mathcal{H})$. -/
theorem minimaxWeightedRademacherComplexity_le_supAlpha {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) (h : C → X → Y) (ℓ : Y → Y → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    {Λ : Set (Fin B → ℝ)} (hΛ : ∀ w ∈ Λ, IsSimplexWeight w)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α ≤
      supAlphaWeightedRademacherComplexity μ m h ℓ ℋ Λ := by
  rcases Λ.eq_empty_or_nonempty with rfl | hΛne
  · simp [minimaxWeightedRademacherComplexity_def, supAlphaWeightedRademacherComplexity_def]
  rw [minimaxWeightedRademacherComplexity_def, supAlphaWeightedRademacherComplexity_def]
  have hbdd_sup : BddAbove ((fun w : Fin B → ℝ ↦
      ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
        (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
          sSup ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
            weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
            (ℋ ×ˢ {α' | IsMixingMatrix α'})))
        ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) '' Λ) := by
    refine ⟨H, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    dsimp only
    by_cases hint : Integrable (fun S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y ↦
        𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
          sSup ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
            weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
            (ℋ ×ˢ {α' | IsMixingMatrix α'})))
        (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1))
    · refine (integral_mono hint (integrable_const H) fun S ↦ ?_).trans_eq (by simp)
      rcases ℋ.eq_empty_or_nonempty with rfl | hne
      · simpa using hH
      refine Finset.expect_le Finset.univ_nonempty fun σ _ ↦ ?_
      refine csSup_le ((Set.Nonempty.prod hne ⟨α, hα⟩).image _) fun _ ⟨⟨Φ, α'⟩, ⟨_, hα'⟩, hEq⟩ ↦ ?_
      exact hEq ▸ (le_abs_self _).trans
        (abs_weightedRademacherSum_le_of_isSimplexWeight hm h ℓ hℓ (hΛ w hw) hα' Φ σ S)
    · rw [integral_undef hint]
      exact hH
  refine csSup_le (hΛne.image _) fun y ⟨w, hw, hEq⟩ ↦ ?_
  rw [← hEq]
  exact (weightedRademacherComplexity_le_supAlpha hm h ℓ hH hℓ hcount hmeas (hΛ w hw) hα).trans
    (le_csSup hbdd_sup ⟨w, hw, rfl⟩)

end MultiSourceSymmetrization

end Papers.arxiv_2512_02513
