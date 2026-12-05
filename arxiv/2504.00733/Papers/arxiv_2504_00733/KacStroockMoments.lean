module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs
public import Papers.arxiv_2504_00733.KacStroock
public import Papers.arxiv_2504_00733.KernelMomentDensity
public import Papers.arxiv_2504_00733.PoissonParity
public import Papers.arxiv_2504_00733.KacStroockKernelBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Bounds for Kac–Stroock Kernels (Propositions 3.2 and 3.3)

Formalization of Propositions 3.2 and 3.3 in Section 3.2 (, lines
494–636) of Xavier Bardina and Salim Boukfal, *Weak convergence of stochastic integrals*
(`arXiv:2504.00733`):

1. **Higher-dimensional Kac–Stroock kernel moment bound (Proposition 3.2, lines 494–587)**:
   for $d \geq 1$, $q > 1$, even $m \geq 2$, and
   $\{g_n\}_{n \in \mathbb{N}} \subset L^{2q}([0, T])$,
   $\mathbb{E}\left[\left|\int_{[0, T]} g_n(u)\, \theta_n(u)\, du\right|^m\right] \leq
   C \left(\int_{[0, T]} |g_n(u)|^{2q}\, du\right)^{m/(2q)}$
   (`kacStroockKernel_integral_moment_le`).
2. **One-dimensional $L^2$ Kac–Stroock kernel moment bound (Proposition 3.3, lines 593–636)**:
   for $d = 1$ ($q = 1$), even $m \geq 2$, and $\{g_n\}_{n \in \mathbb{N}} \subset L^2([0, T])$,
   $\mathbb{E}\left[\left|\int_{[0, T]} g_n(u)\, \theta_n(u)\, du\right|^m\right] \leq
   C \left(\int_{[0, T]} |g_n(u)|^2\, du\right)^{m/2}$
   (`kacStroockKernel_integral_moment_le_one_dim`).

## Main declarations

* `Papers.arxiv_2504_00733.kacStroockKernel_integral_moment_le`:
  Uniform $L^m(P)$ moment bound for Kac–Stroock integrals of $L^{2q}([0, T])$ sequences
  ($d \geq 1, q > 1$).
* `Papers.arxiv_2504_00733.kacStroockKernel_integral_moment_le_one_dim`:
  Uniform $L^m(P)$ moment bound for Kac–Stroock integrals of $L^2([0, T])$ sequences
  ($d = 1, q = 1$).

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 3.2, Proposition 3.2 (lines 494–587): `kacStroockKernel_integral_moment_le`.
  * Section 3.2, Proposition 3.3 (lines 593–636): `kacStroockKernel_integral_moment_le_one_dim`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00733

section KacStroockHighDim

variable {d : ℕ}

private lemma integral_pow_eq_pi_integral {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {φ : α → ℝ} (_hφ : Integrable φ ν) (m : ℕ) :
    (∫ x, φ x ∂ν) ^ m =
      ∫ u : Fin m → α, ∏ j : Fin m, φ (u j) ∂(Measure.pi fun _ : Fin m ↦ ν) := by
  induction m with
  | zero =>
    have h1 : (Measure.pi fun _ : Fin 0 ↦ ν) Set.univ = 1 := by
      rw [← Set.pi_univ, Measure.pi_pi]; simp
    simp [Measure.real, h1]
  | succ m ih =>
    let mp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0
    rw [← mp.symm.integral_comp']
    have hcongr : (fun p : α × (Fin m → α) ↦
        ∏ j : Fin (m + 1), φ ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0).symm p j)) =
        fun p : α × (Fin m → α) ↦ φ p.1 * ∏ j : Fin m, φ (p.2 j) := by
      ext ⟨x₀, x'⟩
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hcongr, integral_prod_mul (f := φ) (g := fun x' : Fin m → α ↦ ∏ j, φ (x' j)),
      ← ih, pow_succ']

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma openClosedRect_ae_eq_paramBox {d : ℕ} (T : Fin d → ℝ) :
    openClosedRect (0 : Fin d → ℝ) T =ᵐ[volume] paramBox T := by
  have hsub : openClosedRect (0 : Fin d → ℝ) T ⊆ paramBox T := fun x hx ↦
    mem_paramBox_iff.mpr fun i ↦ ⟨((mem_openClosedRect_iff.mp hx) i).1.le,
      ((mem_openClosedRect_iff.mp hx) i).2⟩
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun _ hx ↦ absurd (hsub hx.1) hx.2) measure_empty, ?_⟩
  have hdiff_sub : paramBox T \ openClosedRect (0 : Fin d → ℝ) T ⊆
      ⋃ i : Fin d, {x : Fin d → ℝ | x i = 0} := by
    intro x ⟨hx_box, hx_not⟩
    rw [mem_openClosedRect_iff, not_forall] at hx_not
    obtain ⟨i, hi⟩ := hx_not
    change ¬(0 < x i ∧ x i ≤ T i) at hi
    rw [not_and_or] at hi
    rw [Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rcases hi with hle | hgt
    · exact le_antisymm (not_lt.mp hle) ((mem_paramBox_iff.mp hx_box) i).1
    · exact absurd ((mem_paramBox_iff.mp hx_box) i).2 hgt
  refine measure_mono_null hdiff_sub (measure_iUnion_null fun i ↦ ?_)
  have hzero : {x : Fin d → ℝ | x i = 0} =
      Set.univ.pi (Function.update (fun _ ↦ Set.univ) i {0}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun hx l ↦ by by_cases hl : l = i <;> simp_all, fun h ↦ by simpa using h i⟩
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
  rw [hzero, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ i)]
  simp

private lemma setIntegral_Icc_lipschitz_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ u : Fin d → ℝ, |f u| ≤ M) (x y : Fin d → ℝ) :
    |(∫ u in Set.Icc (0 : Fin d → ℝ) x, f u) - (∫ u in Set.Icc (0 : Fin d → ℝ) y, f u)| ≤
      M * ∑ i : Fin d, |x i - y i| *
        ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1) := by
  induction d with
  | zero =>
    have h0 : Set.Icc (0 : Fin 0 → ℝ) x = Set.Icc (0 : Fin 0 → ℝ) y := by
      ext u; simp [Subsingleton.elim u 0]
    rw [h0, sub_self, abs_zero]
    simp
  | succ d ih =>
    have hrhs_nn : 0 ≤ M * ∑ i : Fin (d + 1), |x i - y i| *
        ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1) :=
      mul_nonneg hM (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun j _ ↦ by linarith [le_max_right (max (x j) (y j)) 0]))
    have hsplit_Icc (z : Fin (d + 1) → ℝ) :
        ∫ u in Set.Icc (0 : Fin (d + 1) → ℝ) z, f u =
          if 0 ≤ z 0 then
            ∫ u₀ in (0 : ℝ)..z 0,
              ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail z), f (Fin.cons u₀ u')
          else 0 := by
      split_ifs with hz0
      · have heq_set : Set.Icc (0 : Fin (d + 1) → ℝ) z =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm ''
              (Set.Icc (0 : ℝ) (z 0) ×ˢ Set.Icc (0 : Fin d → ℝ) (Fin.tail z)) := by
          ext u
          simp only [Set.mem_Icc, Pi.le_def, Fin.forall_iff_succ,
            Pi.zero_apply, Set.mem_image, Set.mem_prod,
            MeasurableEquiv.piFinSuccAbove_symm_apply]
          refine ⟨fun h ↦ ⟨(u 0, Fin.tail u), ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩, ?_⟩, ?_⟩
          · ext i; cases i using Fin.cases <;> rfl
          · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
        let mp := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) 0
        let hemb :=
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.measurableEmbedding
        rw [heq_set, volume_pi, ← mp.symm.map_eq, hemb.setIntegral_map,
          hemb.injective.preimage_image, ← volume_pi, setIntegral_prod]
        · rw [intervalIntegral.integral_of_le hz0, ← integral_Icc_eq_integral_Ioc]
          refine setIntegral_congr_fun (measurableSet_Icc (α := ℝ)) fun (u₀ : ℝ) _ ↦ ?_
          congr 1 with y
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
            Fin.consEquiv_apply]
        · have : IsFiniteMeasure
              ((volume.prod volume).restrict
                (Set.Icc (0 : ℝ) (z 0) ×ˢ Set.Icc (0 : Fin d → ℝ) (Fin.tail z))) :=
            ⟨by
              rw [Measure.restrict_apply_univ, Measure.prod_prod]
              exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩
          refine Integrable.of_bound ((hf.comp hemb.measurable).aestronglyMeasurable.restrict) M
            (.of_forall fun p ↦ ?_)
          rw [Real.norm_eq_abs]; exact hf_bdd _
      · have hemp : Set.Icc (0 : Fin (d + 1) → ℝ) z = ∅ := by
          ext u; simp only [Set.mem_Icc, Pi.le_def, Set.mem_empty_iff_false, iff_false, not_and_or]
          by_cases h1 : ∀ i : Fin (d + 1), 0 ≤ u i
          · exact Or.inr fun h2 ↦ hz0 ((h1 0).trans (h2 0))
          · exact Or.inl h1
        simp [hemp]
    have h1d_slice (z' : Fin d → ℝ) (u₀ : ℝ) :
        |∫ u' in Set.Icc (0 : Fin d → ℝ) z', f (Fin.cons u₀ u')| ≤
          M * ∏ j : Fin d, (max (z' j) 0 + 1) := by
      by_cases hz_all : ∀ j : Fin d, 0 ≤ z' j
      · have hpi_eq : Set.Icc (0 : Fin d → ℝ) z' =
            Set.univ.pi fun j : Fin d ↦ Set.Icc 0 (z' j) := by
          ext u'; simp [Set.mem_Icc, Pi.le_def]
        have hvol_lt : volume (Set.Icc (0 : Fin d → ℝ) z') < ∞ := by
          rw [hpi_eq]; change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ < ∞
          rw [Measure.pi_pi]
          exact ENNReal.prod_lt_top fun j _ ↦ by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
        have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : Fin d → ℝ) z')) := ⟨by
          rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
        have hint_sl : IntegrableOn (fun u' ↦ f (Fin.cons u₀ u'))
            (Set.Icc (0 : Fin d → ℝ) z') volume :=
          Integrable.of_bound ((hf.comp (Measurable.of_eval fun i ↦ by
            cases i using Fin.cases with
            | zero => exact measurable_const
            | succ l => exact measurable_pi_apply l)).aestronglyMeasurable) M
            (.of_forall fun u' ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
        calc |∫ u' in Set.Icc (0 : Fin d → ℝ) z', f (Fin.cons u₀ u')|
            ≤ ∫ u' in Set.Icc (0 : Fin d → ℝ) z', |f (Fin.cons u₀ u')| := by
              rw [← Real.norm_eq_abs]
              exact (norm_integral_le_integral_norm _).trans_eq (by simp [Real.norm_eq_abs])
          _ ≤ ∫ _u' in Set.Icc (0 : Fin d → ℝ) z', M :=
              setIntegral_mono_on hint_sl.norm (integrableOn_const hvol_lt.ne)
                measurableSet_Icc fun u' _ ↦ hf_bdd _
          _ = M * volume.real (Set.Icc (0 : Fin d → ℝ) z') := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ M * ∏ j : Fin d, (max (z' j) 0 + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ hM
              rw [Measure.real, hpi_eq]
              change ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _).toReal ≤ _
              rw [Measure.pi_pi, ENNReal.toReal_prod]
              refine Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun j _ ↦ ?_
              rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (hz_all j),
                max_eq_left (hz_all j)]
              linarith
      · push Not at hz_all
        obtain ⟨j₀, hj₀⟩ := hz_all
        have hemp : Set.Icc (0 : Fin d → ℝ) z' = ∅ := by
          ext u'; simp only [Set.mem_Icc, Pi.le_def, Set.mem_empty_iff_false, iff_false, not_and_or]
          by_cases h1 : ∀ i : Fin d, 0 ≤ u' i
          · exact Or.inr fun h2 ↦ not_le.mpr hj₀ ((h1 j₀).trans (h2 j₀))
          · exact Or.inl h1
        rw [hemp, setIntegral_empty, abs_zero]
        exact mul_nonneg hM (Finset.prod_nonneg fun j _ ↦ by linarith [le_max_right (z' j) 0])
    have h_erase0 (a b : Fin (d + 1) → ℝ) :
        ∏ j ∈ Finset.univ.erase (0 : Fin (d + 1)), (max (max (a j) (b j)) 0 + 1) =
        ∏ j : Fin d, (max (max (a j.succ) (b j.succ)) 0 + 1) := by
      refine (Finset.prod_bij (fun (j : Fin d) _ ↦ j.succ)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective d h)
        (fun i hi ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hi).1
      exact ⟨j, Finset.mem_univ j, rfl⟩
    have hslice_int (z' : Fin d → ℝ) (a b : ℝ) :
        IntervalIntegrable (fun u₀ ↦ ∫ u' in Set.Icc (0 : Fin d → ℝ) z', f (Fin.cons u₀ u'))
          volume a b := by
      have hmeas_sl : StronglyMeasurable
          (fun u₀ ↦ ∫ u' in Set.Icc (0 : Fin d → ℝ) z', f (Fin.cons u₀ u')) := by
        have hsm : StronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2)) :=
          (hf.comp (Measurable.of_eval fun i ↦ by
            cases i using Fin.cases with
            | zero => exact measurable_fst
            | succ l => exact (measurable_pi_apply l).comp measurable_snd)).stronglyMeasurable
        exact hsm.integral_prod_right'
      by_cases hz_all : ∀ j : Fin d, 0 ≤ z' j
      · have hpi_eq : Set.Icc (0 : Fin d → ℝ) z' =
            Set.univ.pi fun j : Fin d ↦ Set.Icc 0 (z' j) := by
          ext u'; simp [Set.mem_Icc, Pi.le_def]
        have hvol_lt : volume (Set.Icc (0 : Fin d → ℝ) z') < ∞ := by
          rw [hpi_eq]; change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ < ∞
          rw [Measure.pi_pi]
          exact ENNReal.prod_lt_top fun j _ ↦ by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
        have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : Fin d → ℝ) z')) := ⟨by
          rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
        have : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) := ⟨by
          rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
        exact (IntegrableOn.intervalIntegrable (Integrable.of_bound hmeas_sl.aestronglyMeasurable
          (M * ∏ j : Fin d, (max (z' j) 0 + 1)) (.of_forall fun u₀ ↦ by
            rw [Real.norm_eq_abs]; exact h1d_slice z' u₀)))
      · push Not at hz_all; obtain ⟨j₀, hj₀⟩ := hz_all
        have hemp : Set.Icc (0 : Fin d → ℝ) z' = ∅ := by
          ext u'; simp only [Set.mem_Icc, Pi.le_def, Set.mem_empty_iff_false, iff_false, not_and_or]
          by_cases h1 : ∀ i : Fin d, 0 ≤ u' i
          · exact Or.inr fun h2 ↦ not_le.mpr hj₀ ((h1 j₀).trans (h2 j₀))
          · exact Or.inl h1
        simp [hemp]
    have hx_split : ∫ u in Set.Icc (0 : Fin (d + 1) → ℝ) x, f u =
        if 0 ≤ x 0 then
          ∫ u₀ in (0 : ℝ)..x 0,
            ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')
        else 0 := hsplit_Icc x
    have hy_split : ∫ u in Set.Icc (0 : Fin (d + 1) → ℝ) y, f u =
        if 0 ≤ y 0 then
          ∫ u₀ in (0 : ℝ)..y 0,
            ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u')
        else 0 := hsplit_Icc y
    rw [hx_split, hy_split]
    by_cases hx0 : 0 ≤ x 0 <;> by_cases hy0 : 0 ≤ y 0
    · simp only [hx0, hy0, ↓reduceIte]
      have hdecomp :
          (∫ u₀ in (0 : ℝ)..x 0,
            ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) -
          (∫ u₀ in (0 : ℝ)..y 0,
            ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u')) =
          (∫ u₀ in y 0..x 0, ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) +
          ∫ u₀ in (0 : ℝ)..y 0,
            ((∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) -
              (∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u'))) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hslice_int (Fin.tail x) 0 (y 0)) (hslice_int (Fin.tail x) (y 0) (x 0)),
          intervalIntegral.integral_sub (hslice_int (Fin.tail x) 0 (y 0))
            (hslice_int (Fin.tail y) 0 (y 0))]
        ring
      rw [hdecomp]
      have hterm1 :
          |∫ u₀ in y 0..x 0, ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')| ≤
          M * |x 0 - y 0| *
            ∏ j ∈ Finset.univ.erase (0 : Fin (d + 1)), (max (max (x j) (y j)) 0 + 1) := by
        have hbd :
            |∫ u₀ in y 0..x 0, ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')| ≤
            (M * ∏ j : Fin d, (max (x j.succ) 0 + 1)) * |x 0 - y 0| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const
            fun u₀ _ ↦ by rw [Real.norm_eq_abs]; exact h1d_slice (Fin.tail x) u₀
        refine hbd.trans ?_
        rw [h_erase0]
        calc (M * ∏ j : Fin d, (max (x j.succ) 0 + 1)) * |x 0 - y 0|
            = M * |x 0 - y 0| * ∏ j : Fin d, (max (x j.succ) 0 + 1) := by ring
          _ ≤ M * |x 0 - y 0| * ∏ j : Fin d, (max (max (x j.succ) (y j.succ)) 0 + 1) :=
              mul_le_mul_of_nonneg_left
                (Finset.prod_le_prod₀ (fun j _ ↦ by linarith [le_max_right (x j.succ) 0])
                  fun j _ ↦ by
                    have hm :=
                      max_le_max (le_max_left (x j.succ) (y j.succ)) (le_rfl (a := (0 : ℝ)))
                    linarith)
                (mul_nonneg hM (abs_nonneg _))
      have hterm2 :
          |∫ u₀ in (0 : ℝ)..y 0,
            ((∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) -
              (∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u')))| ≤
          M * ∑ i : Fin d, |x i.succ - y i.succ| *
            ∏ j ∈ Finset.univ.erase i.succ, (max (max (x j) (y j)) 0 + 1) := by
        let C_tail : ℝ := M * ∑ i : Fin d, |x i.succ - y i.succ| *
          ∏ j ∈ Finset.univ.erase i, (max (max (x j.succ) (y j.succ)) 0 + 1)
        have hbd :
            |∫ u₀ in (0 : ℝ)..y 0,
              ((∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) -
                (∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u')))| ≤
            C_tail * |y 0 - 0| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const fun u₀ _ ↦ by
            rw [Real.norm_eq_abs]
            have hcons_meas : Measurable (fun u' : Fin d → ℝ ↦ f (Fin.cons u₀ u')) :=
              hf.comp (Measurable.of_eval fun i ↦ by
                cases i using Fin.cases with
                | zero => exact measurable_const
                | succ l => exact measurable_pi_apply l)
            exact ih hcons_meas (fun u' ↦ hf_bdd _) (Fin.tail x) (Fin.tail y)
        refine hbd.trans ?_
        rw [sub_zero, abs_of_nonneg hy0]
        have hy0_le : y 0 ≤ max (max (x 0) (y 0)) 0 + 1 := by
          linarith [le_max_of_le_left (c := (0 : ℝ)) (le_max_right (x 0) (y 0))]
        have hC_nn : 0 ≤ C_tail := mul_nonneg hM (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ by
            linarith [le_max_right (max (x j.succ) (y j.succ)) 0]))
        calc C_tail * y 0
            ≤ C_tail * (max (max (x 0) (y 0)) 0 + 1) := mul_le_mul_of_nonneg_left hy0_le hC_nn
          _ = M * ∑ i : Fin d, |x i.succ - y i.succ| *
                ((max (max (x 0) (y 0)) 0 + 1) *
                  ∏ j ∈ Finset.univ.erase i, (max (max (x j.succ) (y j.succ)) 0 + 1)) := by
              dsimp only [C_tail]
              rw [mul_comm _ (max (max (x 0) (y 0)) 0 + 1), ← mul_assoc,
                mul_comm (max (max (x 0) (y 0)) 0 + 1) M, mul_assoc,
                Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = M * ∑ i : Fin d, |x i.succ - y i.succ| *
                ∏ j ∈ Finset.univ.erase i.succ, (max (max (x j) (y j)) 0 + 1) := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
              rw [← Finset.mul_prod_erase (Finset.univ.erase i.succ) _
                (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩)]
              congr 1
              refine Finset.prod_nbij Fin.succ
                (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
                  Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hj (Fin.succ_injective d h),
                    Finset.mem_univ _⟩⟩)
                (fun _ _ _ _ h ↦ Fin.succ_injective d h)
                (fun j hj ↦ by
                  cases j using Fin.cases with
                  | zero => exact absurd rfl (Finset.ne_of_mem_erase hj)
                  | succ l =>
                    exact ⟨l, Finset.mem_erase.mpr
                      ⟨fun hli ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                        (congrArg Fin.succ hli), Finset.mem_univ _⟩, rfl⟩)
                (fun _ _ ↦ rfl)
      calc |(∫ u₀ in y 0..x 0, ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) +
            ∫ u₀ in (0 : ℝ)..y 0,
              ((∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) -
                (∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u')))|
          ≤ |∫ u₀ in y 0..x 0, ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')| +
            |∫ u₀ in (0 : ℝ)..y 0,
              ((∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')) -
                (∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u')))| :=
            abs_add_le _ _
        _ ≤ M * |x 0 - y 0| *
              ∏ j ∈ Finset.univ.erase (0 : Fin (d + 1)), (max (max (x j) (y j)) 0 + 1) +
            M * ∑ i : Fin d, |x i.succ - y i.succ| *
              ∏ j ∈ Finset.univ.erase i.succ, (max (max (x j) (y j)) 0 + 1) :=
            add_le_add hterm1 hterm2
        _ = M * ∑ i : Fin (d + 1), |x i - y i| *
              ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1) := by
            rw [Fin.sum_univ_succ]; ring
    · simp only [hx0, hy0, ↓reduceIte, sub_zero]
      push Not at hy0
      have hbd :
          |∫ u₀ in (0 : ℝ)..x 0, ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail x), f (Fin.cons u₀ u')| ≤
          (M * ∏ j : Fin d, (max (x j.succ) 0 + 1)) * |x 0 - 0| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const
          fun u₀ _ ↦ by rw [Real.norm_eq_abs]; exact h1d_slice (Fin.tail x) u₀
      have hx0_le : x 0 ≤ |x 0 - y 0| := by rw [abs_of_nonneg (by linarith)]; linarith
      refine hbd.trans ?_
      rw [sub_zero, abs_of_nonneg hx0]
      have h0_bound : (M * ∏ j : Fin d, (max (x j.succ) 0 + 1)) * x 0 ≤
          M * |x 0 - y 0| *
            ∏ j ∈ Finset.univ.erase (0 : Fin (d + 1)), (max (max (x j) (y j)) 0 + 1) := by
        rw [h_erase0]
        calc (M * ∏ j : Fin d, (max (x j.succ) 0 + 1)) * x 0
            = M * x 0 * ∏ j : Fin d, (max (x j.succ) 0 + 1) := by ring
          _ ≤ M * |x 0 - y 0| * ∏ j : Fin d, (max (max (x j.succ) (y j.succ)) 0 + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx0_le hM)
                (Finset.prod_le_prod₀ (fun j _ ↦ by linarith [le_max_right (x j.succ) 0])
                  fun j _ ↦ by
                    have hm :=
                      max_le_max (le_max_left (x j.succ) (y j.succ)) (le_rfl (a := (0 : ℝ)))
                    linarith)
                (Finset.prod_nonneg fun j _ ↦ by linarith [le_max_right (x j.succ) 0])
                (mul_nonneg hM (abs_nonneg _))
      refine h0_bound.trans ?_
      rw [Fin.sum_univ_succ, mul_add, ← mul_assoc]
      exact le_add_of_nonneg_right (mul_nonneg hM (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ by
          linarith [le_max_right (max (x j) (y j)) 0])))
    · simp only [hx0, hy0, ↓reduceIte, zero_sub, abs_neg]
      push Not at hx0
      have hbd :
          |∫ u₀ in (0 : ℝ)..y 0, ∫ u' in Set.Icc (0 : Fin d → ℝ) (Fin.tail y), f (Fin.cons u₀ u')| ≤
          (M * ∏ j : Fin d, (max (y j.succ) 0 + 1)) * |y 0 - 0| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const
          fun u₀ _ ↦ by rw [Real.norm_eq_abs]; exact h1d_slice (Fin.tail y) u₀
      have hy0_le : y 0 ≤ |x 0 - y 0| := by rw [abs_of_nonpos (by linarith)]; linarith
      refine hbd.trans ?_
      rw [sub_zero, abs_of_nonneg hy0]
      have h0_bound : (M * ∏ j : Fin d, (max (y j.succ) 0 + 1)) * y 0 ≤
          M * |x 0 - y 0| *
            ∏ j ∈ Finset.univ.erase (0 : Fin (d + 1)), (max (max (x j) (y j)) 0 + 1) := by
        rw [h_erase0]
        calc (M * ∏ j : Fin d, (max (y j.succ) 0 + 1)) * y 0
            = M * y 0 * ∏ j : Fin d, (max (y j.succ) 0 + 1) := by ring
          _ ≤ M * |x 0 - y 0| * ∏ j : Fin d, (max (max (x j.succ) (y j.succ)) 0 + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hy0_le hM)
                (Finset.prod_le_prod₀ (fun j _ ↦ by linarith [le_max_right (y j.succ) 0])
                  fun j _ ↦ by
                    have hm :=
                      max_le_max (le_max_right (x j.succ) (y j.succ)) (le_rfl (a := (0 : ℝ)))
                    linarith)
                (Finset.prod_nonneg fun j _ ↦ by linarith [le_max_right (y j.succ) 0])
                (mul_nonneg hM (abs_nonneg _))
      refine h0_bound.trans ?_
      rw [Fin.sum_univ_succ, mul_add, ← mul_assoc]
      exact le_add_of_nonneg_right (mul_nonneg hM (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ by
          linarith [le_max_right (max (x j) (y j)) 0])))
    · simp only [hx0, hy0, ↓reduceIte]
      rw [sub_self, abs_zero]
      exact hrhs_nn

private lemma continuous_setIntegral_Icc {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ u : Fin d → ℝ, |f u| ≤ M) :
    Continuous (fun x : Fin d → ℝ ↦ ∫ u in Set.Icc (0 : Fin d → ℝ) x, f u) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hconst : (fun x : Fin 0 → ℝ ↦ ∫ u in Set.Icc (0 : Fin 0 → ℝ) x, f u) =
        fun _ ↦ ∫ u in Set.Icc (0 : Fin 0 → ℝ) 0, f u := by
      ext x; congr 1; ext u; simp [Subsingleton.elim x 0]
    rw [hconst]; exact continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := (M + 1) * (d : ℝ) * ∏ j : Fin d, (max (|x j| + 1) 0 + 1)
  have hL_pos : 0 < L := by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  refine ⟨min 1 (ε / (2 * L)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  have hy_lt1 : dist y x < 1 := hy.trans_le (min_le_left _ _)
  have hy_lt2 : dist y x < ε / (2 * L) := hy.trans_le (min_le_right _ _)
  have hcoord (j : Fin d) : |y j - x j| ≤ dist y x := by
    simpa [Real.dist_eq] using dist_le_pi_dist y x j
  have hbox_le (j : Fin d) : max (max (x j) (y j)) 0 + 1 ≤ max (|x j| + 1) 0 + 1 := by
    have hxj : x j ≤ |x j| + 1 := by linarith [le_abs_self (x j)]
    have hyj : y j ≤ |x j| + 1 := by
      have : y j - x j ≤ |y j - x j| := le_abs_self _
      linarith [hcoord j, le_abs_self (x j)]
    have hm1 : max (x j) (y j) ≤ max (|x j| + 1) 0 := (max_le hxj hyj).trans (le_max_left _ _)
    have hm2 : max (max (x j) (y j)) 0 ≤ max (|x j| + 1) 0 := max_le hm1 (le_max_right _ _)
    linarith
  have hlip := setIntegral_Icc_lipschitz_bound hf hM hf_bdd x y
  have hsum_le : M * ∑ i : Fin d, |x i - y i| *
      ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1) ≤ L * dist y x := by
    have hprod_le (i : Fin d) :
        ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1) ≤
          ∏ j : Fin d, (max (|x j| + 1) 0 + 1) := by
      calc ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1)
          ≤ ∏ j ∈ Finset.univ.erase i, (max (|x j| + 1) 0 + 1) :=
            Finset.prod_le_prod₀ (fun j _ ↦ by linarith [le_max_right (max (x j) (y j)) 0])
              (fun j _ ↦ hbox_le j)
        _ ≤ ∏ j : Fin d, (max (|x j| + 1) 0 + 1) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            exact le_mul_of_one_le_left
              (Finset.prod_nonneg fun j _ ↦ by linarith [le_max_right (|x j| + 1) 0])
              (by linarith [le_max_right (|x i| + 1) 0])
    calc M * ∑ i : Fin d, |x i - y i| * ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1)
        ≤ (M + 1) * ∑ _i : Fin d, dist y x * ∏ j : Fin d, (max (|x j| + 1) 0 + 1) :=
          mul_le_mul (by linarith) (Finset.sum_le_sum fun i _ ↦
            mul_le_mul (by rw [abs_sub_comm]; exact hcoord i) (hprod_le i)
              (Finset.prod_nonneg fun j _ ↦ by linarith [le_max_right (max (x j) (y j)) 0])
              dist_nonneg)
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
              (Finset.prod_nonneg fun j _ ↦ by linarith [le_max_right (max (x j) (y j)) 0]))
            (by linarith)
      _ = L * dist y x := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L]; ring
  have hlt_eps : L * dist y x < ε := by
    calc L * dist y x < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hy_lt2 hL_pos
      _ = ε / 2 := by field_simp [hL_pos.ne']
      _ < ε := half_lt_self hε
  calc dist (∫ u in Set.Icc (0 : Fin d → ℝ) y, f u) (∫ u in Set.Icc (0 : Fin d → ℝ) x, f u)
      ≤ M * ∑ i : Fin d, |x i - y i| *
          ∏ j ∈ Finset.univ.erase i, (max (max (x j) (y j)) 0 + 1) := by
        rw [Real.dist_eq, abs_sub_comm]; exact hlip
    _ ≤ L * dist y x := hsum_le
    _ < ε := hlt_eps

private lemma measurable_kacStroockKernel_eval {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ → (Fin d → ℝ) → Ω → ℕ} {n : ℕ}
    (hθ : Measurable (Function.uncurry (kacStroockKernel N n)))
    {α : Type*} [MeasurableSpace α] {f : α → Fin d → ℝ} (hf : Measurable f)
    {g : α → Ω} (hg : Measurable g) :
    Measurable (fun a ↦ kacStroockKernel N n (f a) (g a)) :=
  hθ.comp (hf.prodMk hg)

private lemma kacStroockKernel_simpleFunc_rect_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : ℕ → (Fin d → ℝ) → MeasurableSpace Ω} {T : Fin d → ℝ}
    {N : ℕ → (Fin d → ℝ) → Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : ∀ n : ℕ, 1 ≤ n → IsMultiparameterPoissonProcess (ℱ n) T (n : ℝ≥0) (N n) P)
    (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (_hr : 1 ≤ r)
    {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {C₁ : Fin d → ℝ} (hC₁_nn : ∀ i : Fin d, 0 ≤ C₁ i)
    (hker_lint : ∀ (i : Fin d) (x : ℝ), x ∈ Set.Ioc (s i) (t i) →
      ∫⁻ y in Set.Ioc (s i) (t i),
        ENNReal.ofReal (symmExpKernel1D n (∏ l ∈ Finset.univ.erase i, s l) d x y) ≤
        ENNReal.ofReal (C₁ i))
    (g : SimpleFunc (Fin d → ℝ) ℝ) :
    ∫ ω, (∫ u in openClosedRect s t, g u * kacStroockKernel N n u ω) ^ (2 * r) ∂P ≤
      ((n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
        ((2 * r).factorial : ℝ) ^ d * (∏ i : Fin d, C₁ i) ^ r) *
        (∫ u in openClosedRect s t, |g u| ^ 2) ^ r := by
  have hT_nn : 0 ≤ T := fun i ↦ (hs i).trans ((hst i).trans (htT i))
  have hsub_box : openClosedRect s t ⊆ paramBox T := fun u hu ↦
    mem_paramBox_iff.mpr fun i ↦
      ⟨(hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
       ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
  let ν := volume.restrict (openClosedRect s t)
  have hbox_lt : volume (paramBox T) < ∞ := by
    have h := measure_lt_top (boxMeasure T) Set.univ
    rwa [boxMeasure_def, Measure.restrict_apply_univ] at h
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub_box) hbox_lt⟩
  obtain ⟨M_g, hM_g⟩ := (g.map abs).exists_forall_le
  let M_g' := max M_g 0
  have hg_bdd : ∀ u : Fin d → ℝ, |g u| ≤ M_g' := fun u ↦
    (hM_g u).trans (le_max_left M_g 0)
  obtain ⟨B_n, hB_n⟩ := kacStroockKernel_bdd_on_box hd T N n
  let B_n' := max B_n 0
  have hθ_meas : Measurable (Function.uncurry (kacStroockKernel N n)) :=
    kacStroockKernel_jointly_measurable (fun k hk ↦ (hN k hk).jointly_measurable) hn
  have hφ_int (ω : Ω) : Integrable (fun u ↦ g u * kacStroockKernel N n u ω) ν := by
    refine Integrable.of_bound ((g.measurable.mul
      (measurable_kacStroockKernel_eval hθ_meas
        measurable_id measurable_const)).aestronglyMeasurable)
      (M_g' * B_n') ?_
    rw [ae_restrict_iff' (measurableSet_openClosedRect s t)]
    exact Filter.Eventually.of_forall fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg_bdd u) ((hB_n u (hsub_box hu) ω).trans (le_max_left B_n 0))
        (abs_nonneg _) (le_max_right M_g 0)
  have hpow_eq (ω : Ω) :
      (∫ u in openClosedRect s t, g u * kacStroockKernel N n u ω) ^ (2 * r) =
      ∫ u : Fin (2 * r) → Fin d → ℝ,
        ∏ j : Fin (2 * r), g (u j) * kacStroockKernel N n (u j) ω
        ∂(Measure.pi fun _ : Fin (2 * r) ↦ ν) :=
    integral_pow_eq_pi_integral ν (hφ_int ω) (2 * r)
  simp_rw [hpow_eq]
  let P_ν := Measure.pi fun _ : Fin (2 * r) ↦ ν
  have hae_u : ∀ᵐ u ∂P_ν, ∀ j : Fin (2 * r), u j ∈ openClosedRect s t := by
    rw [ae_all_iff]; intro j
    rw [ae_iff, show {u : Fin (2 * r) → Fin d → ℝ | u j ∉ openClosedRect s t} =
        Set.univ.pi (Function.update (fun _ ↦ Set.univ) j (openClosedRect s t)ᶜ) by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      exact ⟨fun hu l ↦ by by_cases hl : l = j <;> simp_all, fun h ↦ by simpa using h j⟩]
    rw [Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ j)]
    simp only [Function.update_self]
    dsimp only [ν]
    rw [Measure.restrict_apply (measurableSet_openClosedRect s t).compl, Set.compl_inter_self,
      measure_empty]
  have hprod_int : Integrable (fun p : Ω × (Fin (2 * r) → Fin d → ℝ) ↦
      ∏ j : Fin (2 * r), g (p.2 j) * kacStroockKernel N n (p.2 j) p.1) (P.prod P_ν) := by
    have hm : Measurable (fun p : Ω × (Fin (2 * r) → Fin d → ℝ) ↦
        ∏ j : Fin (2 * r), g (p.2 j) * kacStroockKernel N n (p.2 j) p.1) :=
      Finset.measurable_prod _ fun j _ ↦
        (g.measurable.comp ((measurable_pi_apply j).comp measurable_snd)).mul
          (measurable_kacStroockKernel_eval hθ_meas
            ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
    have hae_p : ∀ᵐ p : Ω × (Fin (2 * r) → Fin d → ℝ) ∂(P.prod P_ν),
        ∀ j : Fin (2 * r), p.2 j ∈ openClosedRect s t := by
      have hm_set : MeasurableSet {p : Ω × (Fin (2 * r) → Fin d → ℝ) |
          ∀ j : Fin (2 * r), p.2 j ∈ openClosedRect s t} := by
        have hset : {p : Ω × (Fin (2 * r) → Fin d → ℝ) |
            ∀ j : Fin (2 * r), p.2 j ∈ openClosedRect s t} =
            Prod.snd ⁻¹' Set.univ.pi fun _ : Fin (2 * r) ↦ openClosedRect s t := by
          ext p; simp
        rw [hset]
        exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_openClosedRect s t).preimage
          measurable_snd
      exact (Measure.ae_prod_iff_ae_ae hm_set).mpr
        (Filter.Eventually.of_forall fun _ ↦ hae_u.mono fun _ h ↦ h)
    refine Integrable.of_bound hm.aestronglyMeasurable ((M_g' * B_n') ^ (2 * r)) ?_
    have hpow_bd : (M_g' * B_n') ^ (2 * r) = ∏ _j : Fin (2 * r), (M_g' * B_n') := by simp
    filter_upwards [hae_p] with p hp
    rw [Real.norm_eq_abs, Finset.abs_prod, hpow_bd]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hg_bdd _) ((hB_n _ (hsub_box (hp j)) p.1).trans (le_max_left B_n 0))
        (abs_nonneg _) (le_max_right M_g 0)
  rw [integral_integral_swap hprod_int]
  let S_vec (i : Fin d) : ℝ := ∏ l ∈ Finset.univ.erase i, s l
  let F_rhs (u : Fin (2 * r) → Fin d → ℝ) : ℝ :=
    (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
      ((∏ j : Fin (2 * r), |g (u j)|) *
        ∏ i : Fin d, ∏ q : Fin r,
          symmExpKernel1D n (S_vec i) d
            (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1, by omega⟩) i)
            (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1 + 1, by omega⟩) i))
  have hpt_bound : ∀ u : Fin (2 * r) → Fin d → ℝ,
      (∀ j : Fin (2 * r), u j ∈ openClosedRect s t) →
      (∫ ω, ∏ j : Fin (2 * r), g (u j) * kacStroockKernel N n (u j) ω ∂P) ≤ F_rhs u := by
    intro u hu
    have hfactor : ∀ ω : Ω,
        (∏ j : Fin (2 * r), g (u j) * kacStroockKernel N n (u j) ω) =
        ((∏ j : Fin (2 * r), g (u j)) * (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
          ∏ j : Fin (2 * r), (∏ i : Fin d, u j i) ^ (((d : ℝ) - 1) / 2)) *
          (-1 : ℝ) ^ (∑ j : Fin (2 * r), N n (u j) ω) := by
      intro ω
      simp only [kacStroockKernel_def, Finset.prod_mul_distrib]
      have hpow_n : (∏ _j : Fin (2 * r), (n : ℝ) ^ ((d : ℝ) / 2)) =
          (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1; push_cast; ring
      have hpow_neg : (∏ j : Fin (2 * r), (-1 : ℝ) ^ (N n (u j) ω)) =
          (-1 : ℝ) ^ (∑ j : Fin (2 * r), N n (u j) ω) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      rw [hpow_n, hpow_neg]; ring
    simp_rw [hfactor, integral_const_mul]
    have hpar := multiparameterPoisson_alternating_parity_le (hN n hn) hs hst htT
      (even_two_mul r) u hu
    have hu_nn : ∀ (j : Fin (2 * r)) (i : Fin d), 0 ≤ u j i := fun j i ↦
      (hs i).trans ((mem_openClosedRect_iff.mp (hu j)) i).1.le
    have hdet_nn : 0 ≤ (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
        ∏ j : Fin (2 * r), (∏ i : Fin d, u j i) ^ (((d : ℝ) - 1) / 2) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hu_nn j i) _)
    calc ((∏ j : Fin (2 * r), g (u j)) * (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
            ∏ j : Fin (2 * r), (∏ i : Fin d, u j i) ^ (((d : ℝ) - 1) / 2)) *
          ∫ ω, (-1 : ℝ) ^ (∑ j : Fin (2 * r), N n (u j) ω) ∂P
        ≤ |((∏ j : Fin (2 * r), g (u j)) * (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
              ∏ j : Fin (2 * r), (∏ i : Fin d, u j i) ^ (((d : ℝ) - 1) / 2)) *
            ∫ ω, (-1 : ℝ) ^ (∑ j : Fin (2 * r), N n (u j) ω) ∂P| := le_abs_self _
      _ = (∏ j : Fin (2 * r), |g (u j)|) * ((n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
            ∏ j : Fin (2 * r), (∏ i : Fin d, u j i) ^ (((d : ℝ) - 1) / 2)) *
            |∫ ω, (-1 : ℝ) ^ (∑ j : Fin (2 * r), N n (u j) ω) ∂P| := by
          rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ((2 * (r : ℝ)) * ((d : ℝ) / 2))),
            abs_of_nonneg (Finset.prod_nonneg fun j _ ↦
              Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hu_nn j i) _)]
          ring
      _ ≤ (∏ j : Fin (2 * r), |g (u j)|) * ((n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
            ∏ j : Fin (2 * r), (∏ i : Fin d, u j i) ^ (((d : ℝ) - 1) / 2)) *
            ∏ i : Fin d, Real.exp (-2 * ((n : ℝ≥0) : ℝ) * S_vec i *
              ∑ q : Fin ((2 * r) / 2),
                (u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                  u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i)) :=
          mul_le_mul_of_nonneg_left hpar
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hdet_nn)
      _ = F_rhs u := by
          let pairEquiv : Fin r × Fin 2 ≃ Fin (2 * r) :=
            { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
              invFun := fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
              left_inv := fun p ↦ by ext <;> dsimp <;> omega
              right_inv := fun k ↦ by ext; dsimp; omega }
          have hpow_prod : ∏ j : Fin (2 * r), (∏ i : Fin d, u j i) ^ (((d : ℝ) - 1) / 2) =
              ∏ i : Fin d, ∏ q : Fin r,
                (u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i *
                  u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i) ^
                    (((d : ℝ) - 1) / 2) := by
            simp_rw [prod_rpow_nonneg _ _ fun i _ ↦ hu_nn _ i]
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            let σ_i := Tuple.sort (fun p ↦ u p i)
            have hperm : ∏ j : Fin (2 * r), (u j i) ^ (((d : ℝ) - 1) / 2) =
                ∏ j : Fin (2 * r), (u (σ_i j) i) ^ (((d : ℝ) - 1) / 2) :=
              (Fintype.prod_equiv σ_i _ _ fun _ ↦ rfl).symm
            rw [hperm, ← Fintype.prod_equiv pairEquiv
              (fun p ↦ (u (σ_i (pairEquiv p)) i) ^ (((d : ℝ) - 1) / 2))
              (fun j ↦ (u (σ_i j) i) ^ (((d : ℝ) - 1) / 2)) fun _ ↦ rfl,
              Fintype.prod_prod_type]
            refine Finset.prod_congr rfl fun q _ ↦ ?_
            rw [Fin.prod_univ_two]
            dsimp only [pairEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Nat.add_zero, σ_i]
            rw [← Real.mul_rpow (hu_nn _ i) (hu_nn _ i)]
          have hexp_prod :
              (∏ i : Fin d, Real.exp (-2 * ((n : ℝ≥0) : ℝ) * S_vec i *
                ∑ q : Fin ((2 * r) / 2),
                  (u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                    u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i))) =
              ∏ i : Fin d, ∏ q : Fin r,
                Real.exp (-2 * (n : ℝ) * S_vec i *
                  |u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                    u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i|) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hsum_idx :
                (∑ q : Fin ((2 * r) / 2),
                  (u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                    u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i)) =
                ∑ q : Fin r,
                  |u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                    u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i| := by
              refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun q ↦ ?_
              have hmono : u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i ≤
                  u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i :=
                Tuple.monotone_sort (fun p ↦ u p i) (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
              simp only [finCongr_apply, Fin.val_cast, abs_of_nonneg (sub_nonneg.mpr hmono)]
            rw [hsum_idx, Finset.mul_sum, Real.exp_sum]
            rfl
          rw [hpow_prod, hexp_prod]
          dsimp only [F_rhs]
          simp only [symmExpKernel1D_def]
          calc (∏ j : Fin (2 * r), |g (u j)|) *
                  ((n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
                    ∏ i : Fin d, ∏ q : Fin r,
                      (u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i *
                        u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i) ^
                          (((d : ℝ) - 1) / 2)) *
                  ∏ i : Fin d, ∏ q : Fin r,
                    Real.exp (-2 * (n : ℝ) * S_vec i *
                      |u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                        u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i|)
              = (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
                  ((∏ j : Fin (2 * r), |g (u j)|) *
                    ((∏ i : Fin d, ∏ q : Fin r,
                        (u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i *
                          u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i) ^
                            (((d : ℝ) - 1) / 2)) *
                      ∏ i : Fin d, ∏ q : Fin r,
                        Real.exp (-2 * (n : ℝ) * S_vec i *
                          |u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                            u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i|))) := by ring
            _ = (n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
                  ((∏ j : Fin (2 * r), |g (u j)|) *
                    ∏ i : Fin d, ∏ q : Fin r,
                      ((u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i *
                          u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i) ^
                            (((d : ℝ) - 1) / 2) *
                        Real.exp (-2 * (n : ℝ) * S_vec i *
                          |u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1 + 1, by omega⟩) i -
                            u (Tuple.sort (fun p ↦ u p i) ⟨2 * q.1, by omega⟩) i|))) := by
                  simp only [Finset.prod_mul_distrib]
  have hF_meas : Measurable F_rhs :=
    measurable_const.mul ((Finset.measurable_prod _ fun j _ ↦
      g.measurable.norm.comp (measurable_pi_apply j)).mul
      (Finset.measurable_prod _ fun i _ ↦
        let proj_i : (Fin (2 * r) → Fin d → ℝ) → Fin (2 * r) → ℝ := fun u j ↦ u j i
        have hproj_i : Measurable proj_i :=
          Measurable.of_eval fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)
        Finset.measurable_prod _ fun q _ ↦
          measurable_symmExpKernel1D n (S_vec i) d
            ((measurable_tuple_sort_apply (2 * r) ⟨2 * q.1, by omega⟩).comp hproj_i)
            ((measurable_tuple_sort_apply (2 * r) ⟨2 * q.1 + 1, by omega⟩).comp hproj_i)))
  have hF_nn : ∀ u : Fin (2 * r) → Fin d → ℝ,
      (∀ j : Fin (2 * r), u j ∈ openClosedRect s t) → 0 ≤ F_rhs u := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun q _ ↦
          symmExpKernel1D_nonneg ((hs i).trans ((mem_openClosedRect_iff.mp (hu _)) i).1.le)
            ((hs i).trans ((mem_openClosedRect_iff.mp (hu _)) i).1.le)))
  have hlint := lintegral_mFold_multiCoord_le (n := n) (d_dim := d) (k := d) hs hker_lint r
    (fun _ x ↦ |g x|) (fun _ ↦ g.measurable.norm) (fun _ _ ↦ abs_nonneg _)
    ⟨M_g', fun _ u ↦ hg_bdd u⟩
  have hrhs_fin : (((2 * r).factorial : ℕ) : ℝ≥0∞) ^ d * (∏ i : Fin d, ENNReal.ofReal (C₁ i)) ^ r *
      ∏ _j : Fin (2 * r), (∫⁻ x in openClosedRect s t, ENNReal.ofReal (|g x| ^ 2)) ^ ((1 : ℝ) / 2) =
      ENNReal.ofReal ((((2 * r).factorial : ℝ) ^ d * (∏ i : Fin d, C₁ i) ^ r) *
        (∫ u in openClosedRect s t, |g u| ^ 2) ^ r) := by
    have hg2_int : IntegrableOn (fun x ↦ |g x| ^ 2) (openClosedRect s t) volume :=
      Integrable.of_bound (g.measurable.norm.pow_const 2).aestronglyMeasurable (M_g' ^ 2)
        (.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd u) 2)
    have hlint_g2 : (∫⁻ x in openClosedRect s t, ENNReal.ofReal (|g x| ^ 2)) =
        ENNReal.ofReal (∫ u in openClosedRect s t, |g u| ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hg2_int (.of_forall fun _ ↦ sq_nonneg _)).symm
    simp_rw [hlint_g2, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((1 : ℝ) / 2) * ((2 * r : ℕ) : ℝ) = (r : ℝ) by push_cast; ring,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hC₁_nn i,
      ← ENNReal.ofReal_pow (Finset.prod_nonneg fun i _ ↦ hC₁_nn i) r,
      ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _) r,
      ← ENNReal.ofReal_natCast ((2 * r).factorial),
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _) d,
      ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) d),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) d)
        (pow_nonneg (Finset.prod_nonneg fun i _ ↦ hC₁_nn i) r))]
  have hF_int : Integrable F_rhs P_ν := by
    have hlint_F : (∫⁻ u, ‖F_rhs u‖₊ ∂P_ν) < ∞ := by
      have hcongr : (∫⁻ u, ‖F_rhs u‖₊ ∂P_ν) =
          ENNReal.ofReal ((n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2))) *
            ∫⁻ u : Fin (2 * r) → Fin d → ℝ,
              ENNReal.ofReal ((∏ j : Fin (2 * r), |g (u j)|) *
                ∏ i : Fin d, ∏ q : Fin r,
                  symmExpKernel1D n (S_vec i) d
                    (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1, by omega⟩) i)
                    (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1 + 1, by omega⟩) i)) ∂P_ν := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_u] with u hu
        have hnn_inner : 0 ≤ (∏ j : Fin (2 * r), |g (u j)|) *
            ∏ i : Fin d, ∏ q : Fin r,
              symmExpKernel1D n (S_vec i) d
                (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1, by omega⟩) i)
                (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1 + 1, by omega⟩) i) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun q _ ↦
              symmExpKernel1D_nonneg ((hs i).trans ((mem_openClosedRect_iff.mp (hu _)) i).1.le)
                ((hs i).trans ((mem_openClosedRect_iff.mp (hu _)) i).1.le))
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (hF_nn u hu),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      rw [hcongr]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [hrhs_fin] at hlint
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    exact ⟨hF_meas.aestronglyMeasurable, hlint_F⟩
  have hint_lhs_le : ∫ u : Fin (2 * r) → Fin d → ℝ,
      (∫ ω, ∏ j : Fin (2 * r), g (u j) * kacStroockKernel N n (u j) ω ∂P) ∂P_ν ≤
      ∫ u : Fin (2 * r) → Fin d → ℝ, F_rhs u ∂P_ν := by
    refine integral_mono_ae ?_ hF_int (hae_u.mono fun u hu ↦ hpt_bound u hu)
    refine Integrable.of_bound (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
      ((M_g' * B_n') ^ (2 * r)) (hae_u.mono fun u hu ↦ ?_)
    · refine (StronglyMeasurable.integral_prod_right'
        (hf := (Finset.measurable_prod (s := Finset.univ)
          (f := fun (j : Fin (2 * r)) (p : (Fin (2 * r) → Fin d → ℝ) × Ω) ↦
            g (p.1 j) * kacStroockKernel N n (p.1 j) p.2)
          fun j _ ↦ ?_).stronglyMeasurable)).measurable
      let eval_j : (Fin (2 * r) → Fin d → ℝ) × Ω → Fin d → ℝ := fun p ↦ p.1 j
      have heval_j : Measurable eval_j := (measurable_pi_apply j).comp measurable_fst
      exact (g.measurable.comp heval_j).mul
        (measurable_kacStroockKernel_eval hθ_meas heval_j measurable_snd)
    · calc |∫ ω, ∏ j : Fin (2 * r), g (u j) * kacStroockKernel N n (u j) ω ∂P|
          ≤ ∫ ω, |∏ j : Fin (2 * r), g (u j) * kacStroockKernel N n (u j) ω| ∂P := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm
              (fun ω ↦ ∏ j : Fin (2 * r), g (u j) * kacStroockKernel N n (u j) ω)
        _ ≤ ∫ _ω, (M_g' * B_n') ^ (2 * r) ∂P := by
            have hpow_bd : (M_g' * B_n') ^ (2 * r) = ∏ _j : Fin (2 * r), (M_g' * B_n') := by simp
            refine integral_mono (Integrable.of_bound (Finset.measurable_prod _ fun j _ ↦
              (g.measurable.comp measurable_const).mul
                (measurable_kacStroockKernel_eval hθ_meas
                  measurable_const measurable_id)).norm.aestronglyMeasurable
              ((M_g' * B_n') ^ (2 * r)) (.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_abs, Finset.abs_prod, hpow_bd]
                exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                  rw [abs_mul]; exact mul_le_mul (hg_bdd _)
                    ((hB_n _ (hsub_box (hu j)) ω).trans (le_max_left B_n 0))
                    (abs_nonneg _) (le_max_right M_g 0))) (integrable_const _) fun ω ↦ ?_
            rw [Finset.abs_prod, hpow_bd]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hg_bdd _)
                ((hB_n _ (hsub_box (hu j)) ω).trans (le_max_left B_n 0))
                (abs_nonneg _) (le_max_right M_g 0)
        _ = (M_g' * B_n') ^ (2 * r) := by rw [integral_const, probReal_univ, one_smul]
  refine hint_lhs_le.trans ?_
  have hrhs_nn : 0 ≤ ((n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
      ((2 * r).factorial : ℝ) ^ d * (∏ i : Fin d, C₁ i) ^ r) *
      (∫ u in openClosedRect s t, |g u| ^ 2) ^ r := by
    have : 0 ≤ ((2 * r).factorial : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ ∏ i : Fin d, C₁ i := Finset.prod_nonneg fun i _ ↦ hC₁_nn i
    have : 0 ≤ ∫ u in openClosedRect s t, |g u| ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal hF_int (hae_u.mono fun u hu ↦ hF_nn u hu)]
  have hcongr2 : ∫⁻ u, ENNReal.ofReal (F_rhs u) ∂P_ν =
      ENNReal.ofReal ((n : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2))) *
        ∫⁻ u : Fin (2 * r) → Fin d → ℝ,
          ENNReal.ofReal ((∏ j : Fin (2 * r), |g (u j)|) *
            ∏ i : Fin d, ∏ q : Fin r,
              symmExpKernel1D n (S_vec i) d
                (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1, by omega⟩) i)
                (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1 + 1, by omega⟩) i)) ∂P_ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_u] with u hu
    have hnn_inner : 0 ≤ (∏ j : Fin (2 * r), |g (u j)|) *
        ∏ i : Fin d, ∏ q : Fin r,
          symmExpKernel1D n (S_vec i) d
            (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1, by omega⟩) i)
            (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1 + 1, by omega⟩) i) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun q _ ↦
          symmExpKernel1D_nonneg ((hs i).trans ((mem_openClosedRect_iff.mp (hu _)) i).1.le)
            ((hs i).trans ((mem_openClosedRect_iff.mp (hu _)) i).1.le))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rw [hcongr2]
  refine (mul_le_mul_of_nonneg_left (hlint.trans (le_of_eq hrhs_fin)) bot_le).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  congr 1; ring

/-- **Proposition 3.2** of `arXiv:2504.00733` (Section 3.2, lines 494–587): for $d \geq 1$,
$q > 1$, an even integer $m \geq 2$, $T \in \mathbb{R}_+^d$, and a family of multiparameter
Poisson processes $N_n$ of intensity $\mu_n = n$, there exists a constant $C > 0$ independent of
$n \geq 1$ and $\{g_n\}_{n \in \mathbb{N}} \subset L^{2q}([0, T])$ such that for all $n \geq 1$,
$$\mathbb{E}\left[\left|\int_{[0, T]} g_n(u)\, \theta_n(u)\, du\right|^m\right] \leq
  C \left(\int_{[0, T]} |g_n(u)|^{2q}\, du\right)^{\frac{m}{2q}}.$$ -/
theorem kacStroockKernel_integral_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : ℕ → (Fin d → ℝ) → MeasurableSpace Ω} {T : Fin d → ℝ}
    {N : ℕ → (Fin d → ℝ) → Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : ∀ n : ℕ, 1 ≤ n → IsMultiparameterPoissonProcess (ℱ n) T (n : ℝ≥0) (N n) P)
    (hd : 1 ≤ d) (hT : 0 ≤ T) {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (gn : ℕ → (Fin d → ℝ) → ℝ),
        (∀ n : ℕ, MemLp (gn n) (ENNReal.ofReal (2 * q)) (boxMeasure T)) →
        ∀ n : ℕ, 1 ≤ n →
          ∫ ω, |∫ u in paramBox T, gn n u * kacStroockKernel N n u ω| ^ m ∂P ≤
            C * (∫ u in paramBox T, |gn n u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)) := by
  obtain ⟨r, hr_eq⟩ := hm
  have hm_eq : m = 2 * r := by omega
  have hr : 1 ≤ r := by omega
  clear hr_eq
  subst hm_eq
  let δ : Fin d → ℝ := fun _ ↦ (q - 1) / (2 * q)
  have hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1 := fun _ ↦ by
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  let C_loc : ℝ := ((2 * r).factorial : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) - 1)) ^ (d * r)
  let C_glob : ℝ := localToGlobalMomentConst (2 * r) δ * C_loc *
    ∏ i : Fin d, (max 1 (T i)) ^ (((2 * r : ℕ) : ℝ) * δ i)
  have hC_loc_pos : 0 < C_loc := by
    have : (0 : ℝ) < ((2 * r).factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hC_glob_pos : 0 < C_glob := by
    have h1 := localToGlobalMomentConst_pos (2 * r) hδ
    have h2 : ∀ i : Fin d, 0 < max 1 (T i) := fun i ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hbox_lt : volume (paramBox T) < ∞ := by
    have h := measure_lt_top (boxMeasure T) Set.univ
    rwa [boxMeasure_def, Measure.restrict_apply_univ] at h
  refine ⟨C_glob, hC_glob_pos, fun gn hgn n hn ↦ ?_⟩
  let θ_seq : ℕ → (Fin d → ℝ) → Ω → ℝ := fun k u ω ↦ kacStroockKernel N (max k 1) u ω
  have hsf_bound : ∀ k : ℕ, ∀ g : SimpleFunc (Fin d → ℝ) ℝ,
      ∫ ω, (∫ u in paramBox T, g u * θ_seq k u ω) ^ (2 * r) ∂P ≤
        C_glob * (∫ u in paramBox T, |g u| ^ (2 * q)) ^ (((2 * r : ℕ) : ℝ) / (2 * q)) := by
    intro k g
    let n' : ℕ := max k 1
    have hn' : 1 ≤ n' := le_max_right k 1
    have hθ_eq : θ_seq k = kacStroockKernel N n' := rfl
    rw [hθ_eq]
    let A_g : ℝ := C_loc * (∫ u in paramBox T, |g u| ^ (2 * q)) ^ (((2 * r : ℕ) : ℝ) / (2 * q))
    have hA_nn : 0 ≤ A_g :=
      mul_nonneg hC_loc_pos.le
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    obtain ⟨M_g, hM_g⟩ := (g.map abs).exists_forall_le
    let M_g' := max M_g 0
    have hg_bdd : ∀ u : Fin d → ℝ, |g u| ≤ M_g' := fun u ↦ (hM_g u).trans (le_max_left M_g 0)
    obtain ⟨B_n', hB_n'⟩ := kacStroockKernel_bdd_on_box hd T N n'
    let B' := max B_n' 0
    have hθ_meas : Measurable (Function.uncurry (kacStroockKernel N n')) :=
      kacStroockKernel_jointly_measurable (fun j hj ↦ (hN j hj).jointly_measurable) hn'
    let f_ω (ω : Ω) (u : Fin d → ℝ) : ℝ :=
      (paramBox T).indicator (fun x ↦ g x * kacStroockKernel N n' x ω) u
    have hf_meas (ω : Ω) : Measurable (f_ω ω) :=
      (g.measurable.mul
        (measurable_kacStroockKernel_eval hθ_meas measurable_id measurable_const)).indicator
        (measurableSet_paramBox T)
    have hf_bdd (ω : Ω) (u : Fin d → ℝ) : |f_ω ω u| ≤ M_g' * B' := by
      dsimp only [f_ω, Set.indicator]
      split_ifs with hu
      · rw [abs_mul]
        exact mul_le_mul (hg_bdd u) ((hB_n' u hu ω).trans (le_max_left B_n' 0))
          (abs_nonneg _) (le_max_right M_g 0)
      · rw [abs_zero]; positivity
    let X_g (ω : Ω) (x : Fin d → ℝ) : ℝ := ∫ u in Set.Icc (0 : Fin d → ℝ) x, f_ω ω u
    have hX_cont (ω : Ω) : Continuous (X_g ω) :=
      continuous_setIntegral_Icc (hf_meas ω) (by positivity) (hf_bdd ω)
    have hX_meas (x : Fin d → ℝ) : Measurable (fun ω ↦ X_g ω x) := by
      have hsm : StronglyMeasurable
          (fun p : Ω × (Fin d → ℝ) ↦ f_ω p.1 p.2) :=
        ((g.measurable.comp measurable_snd).mul
          (measurable_kacStroockKernel_eval hθ_meas measurable_snd measurable_fst)).indicator
          ((measurableSet_paramBox T).preimage measurable_snd) |>.stronglyMeasurable
      exact hsm.integral_prod_right'.measurable
    have hrect_eq (s t : Fin d → ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (ω : Ω) :
        rectIncrement (X_g ω) s t = ∫ u in openClosedRect s t, g u * kacStroockKernel N n' u ω := by
      have : IsFiniteMeasure (volume.restrict (paramBox T)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hbox_lt⟩
      have hint_box : IntegrableOn (f_ω ω) (paramBox T) volume :=
        Integrable.of_bound (hf_meas ω).aestronglyMeasurable (M_g' * B')
          (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hf_bdd ω u)
      have hsub_box : openClosedRect s t ⊆ paramBox T := fun u hu ↦
        mem_paramBox_iff.mpr fun i ↦
          ⟨(hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
           ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
      rw [rectIncrement_integral_Icc hs hst htT hint_box]
      refine setIntegral_congr_fun (measurableSet_openClosedRect s t) fun u hu ↦ ?_
      dsimp only [f_ω]; rw [Set.indicator_of_mem (hsub_box hu)]
    have hloc_int : ∀ s t : Fin d → ℝ,
        (∀ i : Fin d, 0 < s i ∧ s i < t i ∧ t i < 2 * s i) → t ≤ T →
        Integrable (fun ω ↦ |rectIncrement (X_g ω) s t| ^ (2 * r)) P := by
      intro s t hloc htT
      have hs : 0 ≤ s := fun i ↦ (hloc i).1.le
      have hst : s ≤ t := fun i ↦ (hloc i).2.1.le
      have hsub_box : openClosedRect s t ⊆ paramBox T := fun u hu ↦
        mem_paramBox_iff.mpr fun i ↦
          ⟨(hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
           ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
      have hmeas_inc : Measurable (fun ω ↦ |rectIncrement (X_g ω) s t| ^ (2 * r)) := by
        simp only [rectIncrement_def]
        exact ((Finset.measurable_sum _ fun J _ ↦
          (hX_meas _).const_mul _).norm.pow_const (2 * r))
      refine Integrable.of_bound hmeas_inc.aestronglyMeasurable
        ((M_g' * B' * volume.real (openClosedRect s t)) ^ (2 * r)) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), hrect_eq s t hs hst htT ω]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * r)
      have hvol_lt : volume (openClosedRect s t) < ∞ :=
        lt_of_le_of_lt (measure_mono hsub_box) hbox_lt
      have : IsFiniteMeasure (volume.restrict (openClosedRect s t)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
      have hcongr_st : ∫ u in openClosedRect s t, g u * kacStroockKernel N n' u ω =
          ∫ u in openClosedRect s t, f_ω ω u := by
        refine setIntegral_congr_fun (measurableSet_openClosedRect s t) fun u hu ↦ ?_
        dsimp only [f_ω]; rw [Set.indicator_of_mem (hsub_box hu)]
      rw [hcongr_st]
      have hint_f : IntegrableOn (f_ω ω) (openClosedRect s t) volume :=
        Integrable.of_bound (hf_meas ω).aestronglyMeasurable (M_g' * B')
          (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hf_bdd ω u)
      calc |∫ u in openClosedRect s t, f_ω ω u|
          ≤ ∫ u in openClosedRect s t, |f_ω ω u| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := volume.restrict (openClosedRect s t))
                (f := fun u ↦ f_ω ω u)
        _ ≤ ∫ _u in openClosedRect s t, (M_g' * B') :=
            setIntegral_mono_on hint_f.norm (integrableOn_const hvol_lt.ne)
              (measurableSet_openClosedRect s t) fun u _ ↦ hf_bdd ω u
        _ = M_g' * B' * volume.real (openClosedRect s t) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hloc_bound : ∀ s t : Fin d → ℝ,
        (∀ i : Fin d, 0 < s i ∧ s i < t i ∧ t i < 2 * s i) → t ≤ T →
        ∫ ω, |rectIncrement (X_g ω) s t| ^ (2 * r) ∂P ≤
          A_g * ∏ i : Fin d, (t i - s i) ^ (((2 * r : ℕ) : ℝ) * δ i) := by
      intro s t hloc htT
      have hs : 0 ≤ s := fun i ↦ (hloc i).1.le
      have hst : s ≤ t := fun i ↦ (hloc i).2.1.le
      have hsub_box : openClosedRect s t ⊆ paramBox T := fun u hu ↦
        mem_paramBox_iff.mpr fun i ↦
          ⟨(hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
           ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
      let S_vec (i : Fin d) : ℝ := ∏ l ∈ Finset.univ.erase i, s l
      let C₁ (i : Fin d) : ℝ := (2 * s i) ^ ((d : ℝ) - 1) / ((n' : ℝ) * S_vec i)
      have hS_pos : ∀ i : Fin d, 0 < S_vec i := fun i ↦
        Finset.prod_pos fun l _ ↦ (hloc l).1
      have hC₁_nn : ∀ i : Fin d, 0 ≤ C₁ i := fun i ↦
        div_nonneg (Real.rpow_nonneg (by linarith [(hloc i).1]) _)
          (mul_nonneg (Nat.cast_nonneg _) (hS_pos i).le)
      have hker_int : ∀ (i : Fin d) (x : ℝ), x ∈ Set.Ioc (s i) (t i) →
          ∫ y in Set.Ioc (s i) (t i), symmExpKernel1D n' (S_vec i) d x y ≤ C₁ i := by
        intro i x hx
        have hexp_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
          have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
        refine integral_symmExpKernel1D_le hn' (hs i) (hst i) (hS_pos i)
          (Real.rpow_nonneg (by linarith [(hloc i).1]) _) hx fun y hy ↦ ?_
        have hxy_le : x * y ≤ (2 * s i) ^ (2 : ℝ) := by
          have hsq : (2 * s i) ^ (2 : ℝ) = (2 * s i) * (2 * s i) := by norm_num; ring
          rw [hsq]
          exact mul_le_mul (hx.2.trans (hloc i).2.2.le) (hy.2.trans (hloc i).2.2.le)
            ((hloc i).1.trans hy.1).le (by linarith [(hloc i).1])
        calc (x * y) ^ (((d : ℝ) - 1) / 2)
            ≤ ((2 * s i) ^ (2 : ℝ)) ^ (((d : ℝ) - 1) / 2) :=
              Real.rpow_le_rpow (mul_nonneg ((hloc i).1.trans hx.1).le ((hloc i).1.trans hy.1).le)
                hxy_le hexp_nn
          _ = (2 * s i) ^ ((d : ℝ) - 1) := by
              rw [← Real.rpow_mul (by linarith [(hloc i).1])]; congr 1; ring
      have hker_lint : ∀ (i : Fin d) (x : ℝ), x ∈ Set.Ioc (s i) (t i) →
          ∫⁻ y in Set.Ioc (s i) (t i), ENNReal.ofReal (symmExpKernel1D n' (S_vec i) d x y) ≤
            ENNReal.ofReal (C₁ i) := by
        intro i
        refine lintegral_symmExpKernel1D_le_of_integral_le (hs i) (fun x hx ↦ ?_) (hker_int i)
        have hM_nn : 0 ≤ (2 * s i) ^ ((d : ℝ) - 1) :=
          Real.rpow_nonneg (by linarith [(hloc i).1]) _
        let c : ℝ := 2 * (n' : ℝ) * S_vec i
        have hint_exp :
            IntegrableOn (fun y ↦ Real.exp (-c * |y - x|)) (Set.Ioc (s i) (t i)) volume :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const).abs)).integrableOn_Ioc
        refine (hint_exp.const_mul ((2 * s i) ^ ((d : ℝ) - 1))).mono'
          (measurable_symmExpKernel1D n' (S_vec i) d
            measurable_const measurable_id).aestronglyMeasurable
          (by rw [ae_restrict_iff' measurableSet_Ioc]
              exact Filter.Eventually.of_forall fun y hy ↦ by
                rw [Real.norm_of_nonneg (symmExpKernel1D_nonneg
                  ((hs i).trans hx.1.le) ((hs i).trans hy.1.le))]
                have hexp_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
                  have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
                have hxy_le : x * y ≤ (2 * s i) ^ (2 : ℝ) := by
                  have hsq : (2 * s i) ^ (2 : ℝ) = (2 * s i) * (2 * s i) := by norm_num; ring
                  rw [hsq]; exact mul_le_mul (hx.2.trans (hloc i).2.2.le)
                    (hy.2.trans (hloc i).2.2.le)
                    ((hloc i).1.trans hy.1).le (by linarith [(hloc i).1])
                have hrpow : (x * y) ^ (((d : ℝ) - 1) / 2) ≤ (2 * s i) ^ ((d : ℝ) - 1) := by
                  calc (x * y) ^ (((d : ℝ) - 1) / 2)
                      ≤ ((2 * s i) ^ (2 : ℝ)) ^ (((d : ℝ) - 1) / 2) :=
                        Real.rpow_le_rpow (mul_nonneg ((hloc i).1.trans hx.1).le
                          ((hloc i).1.trans hy.1).le) hxy_le hexp_nn
                    _ = (2 * s i) ^ ((d : ℝ) - 1) := by
                        rw [← Real.rpow_mul (by linarith [(hloc i).1])]; congr 1; ring
                have hexp_eq : Real.exp (-2 * (n' : ℝ) * S_vec i * |y - x|) =
                    Real.exp (-c * |y - x|) := by congr 1; dsimp [c]; ring
                rw [symmExpKernel1D_def, hexp_eq]
                exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le)
      have hrect_mom := kacStroockKernel_simpleFunc_rect_moment_le hN hd hn' hr hs hst htT
        hC₁_nn hker_lint g
      have hconst_simp :
          (n' : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
            ((2 * r).factorial : ℝ) ^ d * (∏ i : Fin d, C₁ i) ^ r = C_loc := by
        have hprod_C1 : ∏ i : Fin d, C₁ i =
            ((2 : ℝ) ^ ((d : ℝ) - 1)) ^ d / (n' : ℝ) ^ d := by
          have h1 : ∏ i : Fin d, C₁ i =
              (∏ i : Fin d, (2 * s i) ^ ((d : ℝ) - 1) / S_vec i) / (n' : ℝ) ^ d := by
            simp only [C₁, div_mul_eq_div_div_swap, Finset.prod_div_distrib, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
          rw [h1]
          congr 1
          have h2 : ∀ i : Fin d, (2 * s i) ^ ((d : ℝ) - 1) / S_vec i =
              (2 : ℝ) ^ ((d : ℝ) - 1) * ((s i) ^ (d : ℝ) / ∏ l : Fin d, s l) := by
            intro i
            have hmul_S : s i * S_vec i = ∏ l : Fin d, s l :=
              Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)
            have hS_eq : S_vec i = (∏ l : Fin d, s l) / s i :=
              eq_div_of_mul_eq (hloc i).1.ne' (by linarith)
            rw [Real.mul_rpow zero_le_two (hs i), hS_eq, div_div_eq_mul_div,
              mul_assoc, ← Real.rpow_add_one (hloc i).1.ne', sub_add_cancel, mul_div_assoc]
          simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← prod_rpow_nonneg _ _ fun i _ ↦ hs i,
            Real.rpow_natCast]
          have hP_ne : (∏ l : Fin d, s l) ^ d ≠ 0 :=
            pow_ne_zero d (Finset.prod_ne_zero_iff.mpr fun l _ ↦ (hloc l).1.ne')
          field_simp [hP_ne]
        have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow_n : (n' : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) = ((n' : ℝ) ^ d) ^ r := by
          have hexp : (2 * r : ℝ) * ((d : ℝ) / 2) = ((d * r : ℕ) : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast, pow_mul]
        rw [hprod_C1, div_pow, hpow_n]
        dsimp only [C_loc]
        rw [pow_mul]
        field_simp [pow_ne_zero r (pow_ne_zero d hn'_ne)]
      have hholder : (∫ u in openClosedRect s t, |g u| ^ 2) ^ r ≤
          (∫ u in paramBox T, |g u| ^ (2 * q)) ^ (((2 * r : ℕ) : ℝ) / (2 * q)) *
            ∏ i : Fin d, (t i - s i) ^ (((2 * r : ℕ) : ℝ) * δ i) := by
        let μ_st := volume.restrict (openClosedRect s t)
        have hvol_lt : volume (openClosedRect s t) < ∞ :=
          lt_of_le_of_lt (measure_mono hsub_box) hbox_lt
        have : IsFiniteMeasure μ_st := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
        have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
        have hq_pos : 0 < q := by linarith
        have h2q_pos : 0 < 2 * q := by linarith
        have hg2_meas : Measurable (fun u ↦ |g u| ^ 2) := g.measurable.norm.pow_const 2
        have hg2_int : Integrable (fun u ↦ |g u| ^ 2) μ_st :=
          Integrable.of_bound hg2_meas.aestronglyMeasurable (M_g' ^ 2)
            (.of_forall fun u ↦ by
              rw [Real.norm_eq_abs, abs_pow, abs_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd u) 2)
        have hlp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ_st) hq_ge1
          hg2_meas.aestronglyMeasurable
        rw [ENNReal.toReal_ofReal hq_pos.le] at hlp
        have hlhs_eq : eLpNorm (fun u ↦ |g u| ^ 2) 1 μ_st =
            ENNReal.ofReal (∫ u in openClosedRect s t, |g u| ^ 2) := by
          rw [eLpNorm_one_eq_lintegral_eNorm hg2_meas.aestronglyMeasurable,
            ofReal_integral_eq_lintegral_ofReal hg2_int (.of_forall fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun u ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_abs]
        have hrhs_g_le : eLpNorm (fun u ↦ |g u| ^ 2) (ENNReal.ofReal q) μ_st ≤
            (ENNReal.ofReal (∫ u in paramBox T, |g u| ^ (2 * q))) ^ (1 / q) := by
          have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
            hg2_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          have hcongr_q : (∫⁻ u, ‖|g u| ^ 2‖ₑ ^ q ∂μ_st) =
              (∫⁻ u in openClosedRect s t, ENNReal.ofReal (|g u| ^ (2 * q))) := by
            refine lintegral_congr fun u ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_abs,
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (abs_nonneg _) 2) hq_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
            norm_num
          rw [hcongr_q]
          have : IsFiniteMeasure (volume.restrict (paramBox T)) := ⟨by
            rw [Measure.restrict_apply_univ]; exact hbox_lt⟩
          have hg2q_int : IntegrableOn (fun u ↦ |g u| ^ (2 * q)) (paramBox T) volume :=
            Integrable.of_bound (g.measurable.norm.pow_const (2 * q)).aestronglyMeasurable
              (M_g' ^ (2 * q)) (.of_forall fun u ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
                exact Real.rpow_le_rpow (abs_nonneg _) (hg_bdd u) h2q_pos.le)
          rw [ofReal_integral_eq_lintegral_ofReal hg2q_int
            (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          exact lintegral_mono_set hsub_box
        have hvol_st : μ_st Set.univ = ENNReal.ofReal (∏ i : Fin d, (t i - s i)) := by
          dsimp only [μ_st]
          rw [Measure.restrict_apply_univ, volume_openClosedRect s t,
            ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hst i)]
        rw [hlhs_eq, hvol_st] at hlp
        have hpow_r := ENNReal.rpow_le_rpow
          (hlp.trans (mul_le_mul_of_nonneg_right hrhs_g_le bot_le)) (Nat.cast_nonneg r)
        have hprod_nn : 0 ≤ ∏ i : Fin d, (t i - s i) :=
          Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hst i)
        have hint2q_nn : 0 ≤ ∫ u in paramBox T, |g u| ^ (2 * q) :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        have hint2_nn : 0 ≤ ∫ u in openClosedRect s t, |g u| ^ 2 :=
          integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 2
        have h1_sub_inv_q : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq_pos).mpr hq.le)
        rw [ENNReal.toReal_one, div_one,
          ENNReal.ofReal_rpow_of_nonneg hint2_nn (Nat.cast_nonneg r),
          Real.rpow_natCast, ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg r),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg hint2q_nn (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hprod_nn (mul_nonneg h1_sub_inv_q (Nat.cast_nonneg r)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hint2q_nn _),
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hint2q_nn _)
            (Real.rpow_nonneg hprod_nn _))] at hpow_r
        refine hpow_r.trans (le_of_eq ?_)
        have he1 : (1 / q) * (r : ℝ) = ((2 * r : ℕ) : ℝ) / (2 * q) := by
          push_cast; field_simp [hq_pos.ne']
        have he2 : (1 - 1 / q) * (r : ℝ) = ((2 * r : ℕ) : ℝ) * ((q - 1) / (2 * q)) := by
          push_cast; field_simp [hq_pos.ne']
        rw [he1, he2, prod_rpow_nonneg _ _ fun i _ ↦ sub_nonneg.mpr (hst i)]
      simp_rw [hrect_eq s t hs hst htT, (even_two_mul r).pow_abs]
      calc ∫ ω, (∫ u in openClosedRect s t, g u * kacStroockKernel N n' u ω) ^ (2 * r) ∂P
          ≤ ((n' : ℝ) ^ ((2 * r : ℝ) * ((d : ℝ) / 2)) *
              ((2 * r).factorial : ℝ) ^ d * (∏ i : Fin d, C₁ i) ^ r) *
              (∫ u in openClosedRect s t, |g u| ^ 2) ^ r := hrect_mom
        _ = C_loc * (∫ u in openClosedRect s t, |g u| ^ 2) ^ r := by rw [hconst_simp]
        _ ≤ C_loc * ((∫ u in paramBox T, |g u| ^ (2 * q)) ^ (((2 * r : ℕ) : ℝ) / (2 * q)) *
              ∏ i : Fin d, (t i - s i) ^ (((2 * r : ℕ) : ℝ) * δ i)) :=
            mul_le_mul_of_nonneg_left hholder hC_loc_pos.le
        _ = A_g * ∏ i : Fin d, (t i - s i) ^ (((2 * r : ℕ) : ℝ) * δ i) := by
            dsimp only [A_g]; ring
    have hglob := (rectIncrement_moment_le_of_local_process hX_cont hX_meas
      (by omega : 1 ≤ 2 * r) hδ hA_nn hloc_int hloc_bound (fun _ ↦ le_rfl) hT le_rfl).2
    have hrect_0T : ∀ ω : Ω, rectIncrement (X_g ω) 0 T =
        ∫ u in paramBox T, g u * kacStroockKernel N n' u ω := by
      intro ω
      rw [hrect_eq 0 T (fun _ ↦ le_rfl) hT le_rfl ω]
      exact setIntegral_congr_set (openClosedRect_ae_eq_paramBox T)
    simp_rw [hrect_0T, (even_two_mul r).pow_abs] at hglob
    refine hglob.trans ?_
    have hT_prod_le : ∏ i : Fin d, (T i - (0 : Fin d → ℝ) i) ^ (((2 * r : ℕ) : ℝ) * δ i) ≤
        ∏ i : Fin d, (max 1 (T i)) ^ (((2 * r : ℕ) : ℝ) * δ i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hT i)) _) fun i _ ↦
        Real.rpow_le_rpow (sub_nonneg.mpr (hT i)) (by simp) (by positivity)
    calc (localToGlobalMomentConst (2 * r) δ * A_g) *
            ∏ i : Fin d, (T i - (0 : Fin d → ℝ) i) ^ (((2 * r : ℕ) : ℝ) * δ i)
        ≤ (localToGlobalMomentConst (2 * r) δ * A_g) *
            ∏ i : Fin d, (max 1 (T i)) ^ (((2 * r : ℕ) : ℝ) * δ i) :=
          mul_le_mul_of_nonneg_left hT_prod_le
            (mul_nonneg (localToGlobalMomentConst_pos (2 * r) hδ).le hA_nn)
      _ = C_glob * (∫ u in paramBox T, |g u| ^ (2 * q)) ^ (((2 * r : ℕ) : ℝ) / (2 * q)) := by
          dsimp only [C_glob, A_g]; ring
  have hθ_meas_all : ∀ k : ℕ, Measurable (Function.uncurry (θ_seq k)) := fun k ↦
    kacStroockKernel_jointly_measurable (fun j hj ↦ (hN j hj).jointly_measurable) (le_max_right k 1)
  have hθ_bdd_all : ∀ k : ℕ, ∃ B : ℝ, ∀ u ∈ paramBox T, ∀ ω : Ω, |θ_seq k u ω| ≤ B := fun k ↦
    kacStroockKernel_bdd_on_box hd T N (max k 1)
  have hfinal := integral_kernel_moment_le_of_simpleFunc (by linarith : (1 : ℝ) ≤ q)
    (even_two_mul r) hm2 hθ_meas_all hθ_bdd_all hsf_bound hgn n
  have hmax_n : max n 1 = n := Nat.max_eq_left hn
  dsimp only [θ_seq] at hfinal
  simp_rw [hmax_n] at hfinal
  exact hfinal

/-- **Proposition 3.3** of `arXiv:2504.00733` (Section 3.2, lines 593–636): when $d = 1$ ($q = 1$),
for any even integer $m \geq 2$, $T \in \mathbb{R}_+^1$, and family of Poisson processes $N_n$ of
intensity $\mu_n = n$, there exists a constant $C > 0$ independent of $n \geq 1$ and
$\{g_n\}_{n \in \mathbb{N}} \subset L^2([0, T])$ such that for all $n \geq 1$,
$$\mathbb{E}\left[\left|\int_{[0, T]} g_n(u)\, \theta_n(u)\, du\right|^m\right] \leq
  C \left(\int_{[0, T]} |g_n(u)|^2\, du\right)^{\frac{m}{2}}.$$ -/
theorem kacStroockKernel_integral_moment_le_one_dim {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : ℕ → (Fin 1 → ℝ) → MeasurableSpace Ω} {T : Fin 1 → ℝ}
    {N : ℕ → (Fin 1 → ℝ) → Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : ∀ n : ℕ, 1 ≤ n → IsMultiparameterPoissonProcess (ℱ n) T (n : ℝ≥0) (N n) P)
    (hT : 0 ≤ T) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (gn : ℕ → (Fin 1 → ℝ) → ℝ),
        (∀ n : ℕ, MemLp (gn n) (ENNReal.ofReal 2) (boxMeasure T)) →
        ∀ n : ℕ, 1 ≤ n →
          ∫ ω, |∫ u in paramBox T, gn n u * kacStroockKernel N n u ω| ^ m ∂P ≤
            C * (∫ u in paramBox T, |gn n u| ^ 2) ^ ((m : ℝ) / 2) := by
  obtain ⟨r, hr_eq⟩ := hm
  have hm_eq : m = 2 * r := by omega
  have hr : 1 ≤ r := by omega
  clear hr_eq
  subst hm_eq
  let C : ℝ := ((2 * r).factorial : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨C, hC_pos, fun gn hgn n hn ↦ ?_⟩
  let θ_seq : ℕ → (Fin 1 → ℝ) → Ω → ℝ := fun k u ω ↦ kacStroockKernel N (max k 1) u ω
  have hsf_bound : ∀ k : ℕ, ∀ g : SimpleFunc (Fin 1 → ℝ) ℝ,
      ∫ ω, (∫ u in paramBox T, g u * θ_seq k u ω) ^ (2 * r) ∂P ≤
        C * (∫ u in paramBox T, |g u| ^ (2 * (1 : ℝ))) ^ (((2 * r : ℕ) : ℝ) / (2 * (1 : ℝ))) := by
    intro k g
    let n' : ℕ := max k 1
    have hn' : 1 ≤ n' := le_max_right k 1
    have hθ_eq : θ_seq k = kacStroockKernel N n' := rfl
    rw [hθ_eq]
    let C₁ : Fin 1 → ℝ := fun _ ↦ 1 / (n' : ℝ)
    have hC₁_nn : ∀ i : Fin 1, 0 ≤ C₁ i := fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hS1 : ∀ i : Fin 1, (∏ l ∈ Finset.univ.erase i, (0 : Fin 1 → ℝ) l) = 1 := fun i ↦ by
      have hemp : Finset.univ.erase i = ∅ := by
        ext j; simp [Subsingleton.elim j i]
      rw [hemp, Finset.prod_empty]
    have hker_int : ∀ (i : Fin 1) (x : ℝ), x ∈ Set.Ioc ((0 : Fin 1 → ℝ) i) (T i) →
        ∫ y in Set.Ioc ((0 : Fin 1 → ℝ) i) (T i),
          symmExpKernel1D n' (∏ l ∈ Finset.univ.erase i, (0 : Fin 1 → ℝ) l) 1 x y ≤ C₁ i := by
      intro i x hx
      rw [hS1 i]
      simp only [Pi.zero_apply] at hx ⊢
      refine (integral_symmExpKernel1D_le (d := 1) hn' le_rfl (hT i) zero_lt_one zero_le_one hx
        fun y _ ↦ by simp).trans (le_of_eq (by dsimp [C₁]; ring))
    have hker_lint : ∀ (i : Fin 1) (x : ℝ), x ∈ Set.Ioc ((0 : Fin 1 → ℝ) i) (T i) →
        ∫⁻ y in Set.Ioc ((0 : Fin 1 → ℝ) i) (T i),
          ENNReal.ofReal (symmExpKernel1D n' (∏ l ∈ Finset.univ.erase i, (0 : Fin 1 → ℝ) l) 1 x y) ≤
          ENNReal.ofReal (C₁ i) := by
      intro i
      refine lintegral_symmExpKernel1D_le_of_integral_le le_rfl (fun x hx ↦ ?_) (hker_int i)
      rw [hS1 i]
      let c : ℝ := 2 * (n' : ℝ) * 1
      have hint_exp : IntegrableOn (fun y ↦ Real.exp (-c * |y - x|))
          (Set.Ioc ((0 : Fin 1 → ℝ) i) (T i)) volume :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const).abs)).integrableOn_Ioc
      refine hint_exp.mono'
        (measurable_symmExpKernel1D n' 1 1 measurable_const measurable_id).aestronglyMeasurable
        (by rw [ae_restrict_iff' measurableSet_Ioc]
            exact Filter.Eventually.of_forall fun y hy ↦ by
              rw [Real.norm_of_nonneg (symmExpKernel1D_nonneg hx.1.le hy.1.le)]
              simp [symmExpKernel1D_def, c])
    have hrect_mom := kacStroockKernel_simpleFunc_rect_moment_le hN le_rfl hn' hr
      (fun _ ↦ le_rfl) hT le_rfl hC₁_nn hker_lint g
    have hae_0T := openClosedRect_ae_eq_paramBox T
    have hset_eq (ω : Ω) :
        ∫ u in paramBox T, g u * kacStroockKernel N n' u ω =
        ∫ u in openClosedRect 0 T, g u * kacStroockKernel N n' u ω :=
      (setIntegral_congr_set hae_0T).symm
    have hcongr_lhs : ∫ ω, (∫ u in paramBox T, g u * kacStroockKernel N n' u ω) ^ (2 * r) ∂P =
        ∫ ω, (∫ u in openClosedRect 0 T, g u * kacStroockKernel N n' u ω) ^ (2 * r) ∂P := by
      simp_rw [hset_eq]
    have hcongr_rhs : ∫ u in openClosedRect 0 T, |g u| ^ 2 = ∫ u in paramBox T, |g u| ^ 2 :=
      setIntegral_congr_set hae_0T
    have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hconst_1d :
        (n' : ℝ) ^ ((2 * r : ℝ) * (((1 : ℕ) : ℝ) / 2)) *
          ((2 * r).factorial : ℝ) ^ (1 : ℕ) * (∏ i : Fin 1, C₁ i) ^ r = C := by
      have hexp : (2 * r : ℝ) * (((1 : ℕ) : ℝ) / 2) = (r : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_one, Fin.prod_univ_one]
      dsimp only [C₁, C]
      rw [div_pow, one_pow]
      field_simp [hn'_ne]
    rw [hcongr_lhs]
    refine hrect_mom.trans (le_of_eq ?_)
    rw [hconst_1d, hcongr_rhs]
    have hexp2 : (((2 * r : ℕ) : ℝ) / (2 * (1 : ℝ))) = (r : ℝ) := by push_cast; ring
    rw [hexp2, Real.rpow_natCast]
    congr 2
    refine setIntegral_congr_fun (measurableSet_paramBox T) fun u _ ↦ ?_
    norm_num
  have hθ_meas_all : ∀ k : ℕ, Measurable (Function.uncurry (θ_seq k)) := fun k ↦
    kacStroockKernel_jointly_measurable (fun j hj ↦ (hN j hj).jointly_measurable) (le_max_right k 1)
  have hθ_bdd_all : ∀ k : ℕ, ∃ B : ℝ, ∀ u ∈ paramBox T, ∀ ω : Ω, |θ_seq k u ω| ≤ B := fun k ↦
    kacStroockKernel_bdd_on_box le_rfl T N (max k 1)
  have hgn' : ∀ k : ℕ, MemLp (gn k) (ENNReal.ofReal (2 * (1 : ℝ))) (boxMeasure T) := by
    simpa using hgn
  have hfinal := integral_kernel_moment_le_of_simpleFunc le_rfl
    (even_two_mul r) hm2 hθ_meas_all hθ_bdd_all hsf_bound hgn' n
  have hmax_n : max n 1 = n := Nat.max_eq_left hn
  dsimp only [θ_seq] at hfinal
  simp_rw [hmax_n] at hfinal
  simpa using hfinal

end KacStroockHighDim

end Papers.arxiv_2504_00733
