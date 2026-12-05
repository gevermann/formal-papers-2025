module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14451.MixedPartials
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Koksma–Hlawka Inequality and Product-Distribution Inversion Sampling

This module formalizes Section III.A (`main.tex:259-299`) of Kawamata, Mitarai, and Fujii
(`arXiv:2509.14451`), proving Hlawka's identity, the $d$-dimensional Koksma–Hlawka inequality,
and exact invariance of the Hardy–Krause variation under component-wise inverse CDF sampling for
product probability densities.

## Main definitions

* `Papers.arxiv_2509_14451.qmcQuadrature`: QMC average
  $Q(K) = \frac{1}{K}\sum_{k=0}^{K-1} h(u_k)$ (Eq. 269).

## Main results

* `Papers.arxiv_2509_14451.hlawka_identity_unitCube`: exact Hlawka identity on $[0, 1]^d$.
* `Papers.arxiv_2509_14451.koksma_hlawka_unitCube`: Koksma–Hlawka inequality on $[0, 1]^d$.
* `Papers.arxiv_2509_14451.exists_smooth_invCDF`: constructs a global $C^1$ strictly increasing
  inverse CDF for any strictly positive continuous 1D density on $[a, b]$.
* `Papers.arxiv_2509_14451.hardyKrauseVariation_comp_invCDF`: exact invariance
  $V_{\mathrm{HK}}(h \circ \mathrm{CDF}_p^{-1}; [0, 1]^d) = V_{\mathrm{HK}}(h; V)$.
* `Papers.arxiv_2509_14451.koksma_hlawka_weighted`: unconditional Koksma–Hlawka bound for
  product densities (Eq. 276) and $\mathcal{O}((\log K)^d / K)$ Halton convergence (Eq. 293).
* `Papers.arxiv_2509_14451.hardyKrause_anchor_one_counterexample` and
  `Papers.arxiv_2509_14451.starDiscrepancy_lebesgue_counterexample`: Formalization Notes
  counterexamples to literal Eqs. (281) and (282) (`main.tex:281-287`).
-/

namespace Papers.arxiv_2509_14451

public section

open MeasureTheory Finset Filter Topology

/-- QMC quadrature average $Q(K) = \frac{1}{K}\sum_{k=0}^{K-1} h(\mathbf{u}_k)$
(Sec. III.A Eq. (269), `main.tex:269`). -/
noncomputable def qmcQuadrature {d : ℕ} (u : ℕ → Fin d → ℝ) (K : ℕ)
    (h : (Fin d → ℝ) → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, h (u k)

/-- Unfolding formula for `qmcQuadrature`. -/
theorem qmcQuadrature_eq {d : ℕ} (u : ℕ → Fin d → ℝ) (K : ℕ) (h : (Fin d → ℝ) → ℝ) :
    qmcQuadrature u K h = (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, h (u k) := by
  unfold qmcQuadrature; rfl

/-! ### Hlawka's identity and Koksma–Hlawka on $[0, 1]^d$ -/

private noncomputable def weightedLocalDiscrepancy {d : ℕ} (w : ℕ → ℝ) (c : ℝ)
    (x : ℕ → Fin d → ℝ) (K : ℕ) (t : Fin d → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, w k * (if ∀ j : Fin d, x k j ≤ t j then (1 : ℝ) else 0) -
    c * ∏ j : Fin d, t j

private lemma continuous_vecCons {d : ℕ} :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦
      Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) p.1 p.2) :=
  continuous_pi fun j ↦
    Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j

private lemma continuous_vecCons_left {d : ℕ} (x' : Fin d → ℝ) :
    Continuous (fun t : ℝ ↦ Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t x') :=
  continuous_pi fun j ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) j

private lemma continuous_vecCons_right {d : ℕ} (t : ℝ) :
    Continuous (fun x' : Fin d → ℝ ↦ Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t x') :=
  continuous_pi fun j ↦ Fin.cases continuous_const (fun i ↦ continuous_apply i) j

private lemma integrableOn_weightedLocalDiscrepancy_mul {d : ℕ} (w : ℕ → ℝ) (c : ℝ)
    (x : ℕ → Fin d → ℝ) (K : ℕ) (r : Finset (Fin d)) {M : (Fin d → ℝ) → ℝ}
    (hM : ContinuousOn M (hyperrect (fun _ ↦ 0) (fun _ ↦ 1))) :
    IntegrableOn
      (fun y : r → ℝ ↦
        weightedLocalDiscrepancy w c x K (faceEmbed (fun _ ↦ 1) r y) *
          M (faceEmbed (fun _ ↦ 1) r y))
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) := by
  have hM_face : ContinuousOn (fun y : r → ℝ ↦ M (faceEmbed (fun _ ↦ 1) r y))
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) :=
    hM.comp (continuous_faceEmbed _ r).continuousOn fun y hy ↦
      faceEmbed_mem_hyperrect (fun _ ↦ zero_le_one) hy
  have hterm_int : ∀ k : ℕ, IntegrableOn
      (fun y : r → ℝ ↦
        w k * (if ∀ j : Fin d, x k j ≤ faceEmbed (fun _ ↦ 1) r y j then (1 : ℝ) else 0) *
          M (faceEmbed (fun _ ↦ 1) r y))
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) := by
    intro k
    let S : Set (r → ℝ) := Set.univ.pi fun j : r ↦ Set.Ici (x k j.1)
    have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
    have hbase : IntegrableOn (fun y : r → ℝ ↦ w k * M (faceEmbed (fun _ ↦ 1) r y))
        (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) :=
      (hM_face.const_mul (w k)).integrableOn_compact (faceBox_compact _ _ r)
    by_cases hout : ∀ j : Fin d, j ∉ r → x k j ≤ 1
    · refine (hbase.indicator hS).congr_fun (fun y _ ↦ ?_) (faceBox_measurable _ _ r)
      have hiff : (∀ j : Fin d, x k j ≤ faceEmbed (fun _ ↦ 1) r y j) ↔ y ∈ S := by
        simp only [S, Set.mem_univ_pi, Set.mem_Ici]
        constructor
        · intro hall j
          have := hall j.1
          rwa [faceEmbed_apply_mem _ _ j.2] at this
        · intro hin j
          by_cases hj : j ∈ r
          · rw [faceEmbed_apply_mem _ _ hj]; exact hin ⟨j, hj⟩
          · rw [faceEmbed_apply_notMem _ _ hj]; exact hout j hj
      by_cases hyS : y ∈ S
      · simp [Set.indicator, hyS, hiff.mpr hyS]
      · simp [Set.indicator, hyS, mt hiff.mp hyS]
    · have hzero : ∀ y : r → ℝ,
          w k * (if ∀ j : Fin d, x k j ≤ faceEmbed (fun _ ↦ 1) r y j then (1 : ℝ) else 0) *
            M (faceEmbed (fun _ ↦ 1) r y) = 0 := by
        intro y
        have hfalse : ¬ ∀ j : Fin d, x k j ≤ faceEmbed (fun _ ↦ 1) r y j := by
          intro hall; apply hout; intro j hj
          have := hall j; rwa [faceEmbed_apply_notMem _ _ hj] at this
        simp [hfalse]
      simp_rw [hzero]
      exact integrableOn_zero
  have hsum_int : IntegrableOn
      (fun y : r → ℝ ↦ ∑ k ∈ Finset.range K,
        w k * (if ∀ j : Fin d, x k j ≤ faceEmbed (fun _ ↦ 1) r y j then (1 : ℝ) else 0) *
          M (faceEmbed (fun _ ↦ 1) r y))
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) :=
    integrableOn_finset_sum (Finset.range K) fun k _ ↦ hterm_int k
  have hprod_cont : ContinuousOn
      (fun y : r → ℝ ↦ c * (∏ j : Fin d, faceEmbed (fun _ ↦ 1) r y j) *
        M (faceEmbed (fun _ ↦ 1) r y))
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) := by
    have hp : ContinuousOn (fun y : r → ℝ ↦ ∏ j : Fin d, faceEmbed (fun _ ↦ 1) r y j)
        (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) :=
      continuousOn_finset_prod' _ fun j _ ↦
        ((continuous_apply j).comp (continuous_faceEmbed _ r)).continuousOn
    exact ((hp.const_mul c).mul hM_face)
  have hprod_int : IntegrableOn
      (fun y : r → ℝ ↦ c * (∏ j : Fin d, faceEmbed (fun _ ↦ 1) r y j) *
        M (faceEmbed (fun _ ↦ 1) r y))
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) volume :=
    hprod_cont.integrableOn_compact (faceBox_compact _ _ r)
  exact (hsum_int.sub hprod_int).congr_fun (fun y _ ↦ by
    simp [weightedLocalDiscrepancy, sub_mul, Finset.sum_mul]) (faceBox_measurable _ _ r)

private lemma ftc_one_sub_indicator {f : ℝ → ℝ}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hcont' : ContinuousOn (deriv f) (Set.Icc (0 : ℝ) 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    f x₀ = f 1 - ∫ t in Set.Icc (0 : ℝ) 1,
      (if x₀ ≤ t then (1 : ℝ) else 0) * deriv f t := by
  have hint : IntervalIntegrable (deriv f) volume x₀ 1 := by
    refine (hcont'.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx₀.2]
    exact Set.Icc_subset_Icc hx₀.1 le_rfl
  have hftc : ∫ t in x₀..1, deriv f t = f 1 - f x₀ := by
    refine intervalIntegral.integral_deriv_eq_sub ?_ hint
    intro t ht
    rw [Set.uIcc_of_le hx₀.2] at ht
    exact hdiff t ⟨hx₀.1.trans ht.1, ht.2⟩
  have hset : ∫ t in Set.Icc (0 : ℝ) 1, (if x₀ ≤ t then (1 : ℝ) else 0) * deriv f t =
      ∫ t in x₀..1, deriv f t := by
    have hind : (fun t ↦ (if x₀ ≤ t then (1 : ℝ) else 0) * deriv f t) =
        (Set.Ici x₀).indicator (deriv f) := by
      ext t
      by_cases h : x₀ ≤ t <;> simp [Set.indicator, h]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici x₀ = Set.Icc x₀ 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      constructor
      · intro ⟨⟨_, h1⟩, hx⟩; exact ⟨hx, h1⟩
      · intro ⟨hx, h1⟩; exact ⟨⟨hx₀.1.trans hx, h1⟩, hx⟩
    rw [hinter, intervalIntegral.integral_of_le hx₀.2, MeasureTheory.integral_Icc_eq_integral_Ioc]
  linarith

private lemma weighted_hlawka_identity :
    ∀ {d : ℕ} (w : ℕ → ℝ) (c : ℝ) (x : ℕ → Fin d → ℝ) (K : ℕ)
      (_hx : ∀ k < K, x k ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1))
      {g : (Fin d → ℝ) → ℝ} (_hg : HasMixedPartialsOn (fun _ ↦ 0) (fun _ ↦ 1) g),
      ∑ k ∈ Finset.range K, w k * g (x k) -
          c * ∫ t in hyperrect (fun _ ↦ 0) (fun _ ↦ 1), g t =
        ∑ r : Finset (Fin d), (-1 : ℝ) ^ r.card *
          faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) r
            (fun t ↦ weightedLocalDiscrepancy w c x K t * mixedPartial r g t)
  | 0, w, c, x, K, _hx, g, _hg => by
    have hg_const : ∀ y : Fin 0 → ℝ, g y = g Fin.elim0 :=
      fun y ↦ congrArg g (Subsingleton.elim y Fin.elim0)
    have hint : ∫ t in hyperrect (fun _ : Fin 0 ↦ (0 : ℝ)) (fun _ ↦ 1), g t = g Fin.elim0 := by
      rw [hyperrect_fin0, Measure.restrict_univ]
      have : g = fun _ ↦ g Fin.elim0 := funext hg_const
      rw [this, MeasureTheory.integral_const, smul_eq_mul]
      have hvol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        rw [← hyperrect_fin0 (fun _ ↦ 0) (fun _ ↦ 1),
          volume_real_hyperrect (fun j ↦ Fin.elim0 j), hyperrectVolume_eq_prod]
        simp
      rw [hvol, one_mul]
    have hsum_k : ∑ k ∈ Finset.range K, w k * g (x k) =
        (∑ k ∈ Finset.range K, w k) * g Fin.elim0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hg_const]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty r
    rw [hsum_k, hint, huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      faceIntegral_fin0, mixedPartial_zero]
    simp [weightedLocalDiscrepancy, sub_mul]
  | d + 1, w, c, x, K, hx, g, hg => by
    obtain ⟨δ, hδ, hopen⟩ := hg.exists_open
    have hcont_g : ContinuousOn g (hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :=
      hopen.continuousOn.mono (hyperrect_subset_openHyperrect hδ)
    have hcont_d0 : ContinuousOn (fun y : Fin (d + 1) → ℝ ↦
        deriv (fun s ↦ g (Fin.cons s (fun j ↦ y j.succ))) (y 0))
        (hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) := by
      have hmp0 : mixedPartial ({0} : Finset (Fin (d + 1))) g =
          fun y ↦ deriv (fun s ↦ g (Fin.cons s (fun j ↦ y j.succ))) (y 0) := by
        ext y
        have h0mem : (0 : Fin (d + 1)) ∈ ({0} : Finset (Fin (d + 1))) := Finset.mem_singleton_self 0
        have hpre : ({0} : Finset (Fin (d + 1))).preimage Fin.succ (Fin.succ_injective d).injOn =
            ∅ := by
          ext j; simp [Finset.mem_preimage, Fin.succ_ne_zero]
        rw [mixedPartial_succ_of_mem h0mem, hpre, mixedPartial_empty]
      rw [← hmp0]
      exact (hopen.continuousOn_mixedPartial {0}).mono (hyperrect_subset_openHyperrect hδ)
    have hslice_g : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        HasMixedPartialsOn (fun _ : Fin d ↦ 0) (fun _ ↦ 1) (fun y' ↦ g (Fin.cons t₀ y')) :=
      fun t₀ ht₀ ↦ HasMixedPartialsOn.of_open hδ
        (hopen.slice_val ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
    have hslice_d0 : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        HasMixedPartialsOn (fun _ : Fin d ↦ 0) (fun _ ↦ 1)
          (fun y' ↦ deriv (fun s ↦ g (Fin.cons s y')) t₀) :=
      fun t₀ ht₀ ↦ HasMixedPartialsOn.of_open hδ
        (hopen.slice_deriv ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
    have hftc_pt : ∀ (x₀ : ℝ) (x' : Fin d → ℝ),
        x₀ ∈ Set.Icc (0 : ℝ) 1 → x' ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1) →
        g (Fin.cons x₀ x') = g (Fin.cons 1 x') -
          ∫ t₀ in Set.Icc (0 : ℝ) 1,
            (if x₀ ≤ t₀ then (1 : ℝ) else 0) * deriv (fun s ↦ g (Fin.cons s x')) t₀ := by
      intro x₀ x' hx₀ hx'
      have hx'_open : x' ∈ openHyperrect (fun _ : Fin d ↦ (0 : ℝ) - δ) (fun _ ↦ 1 + δ) :=
        hyperrect_subset_openHyperrect hδ hx'
      refine ftc_one_sub_indicator (f := fun s ↦ g (Fin.cons s x')) (fun t ht ↦ ?_) ?_ hx₀
      · exact hopen.differentiableAt_zero hx'_open ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · have hcomp := hcont_d0.comp (continuous_vecCons_left x').continuousOn fun t ht ↦ by
          rw [mem_hyperrect_iff]
          exact fun j ↦ Fin.cases ht (fun i ↦ (mem_hyperrect_iff.mp hx') i) j
        exact hcomp.congr fun t _ ↦ by simp
    have hterm_int_k : ∀ k ∈ Finset.range K, IntegrableOn
        (fun t₀ : ℝ ↦ (w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) *
          deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀)
        (Set.Icc (0 : ℝ) 1) := by
      intro k hk
      have hxk := hx k (Finset.mem_range.mp hk)
      have hx' : (fun j : Fin d ↦ x k j.succ) ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1) := by
        rw [mem_hyperrect_iff]; intro j; exact (mem_hyperrect_iff.mp hxk) j.succ
      have hc : ContinuousOn (fun t₀ ↦ w k * deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀)
          (Set.Icc (0 : ℝ) 1) := by
        refine ((hcont_d0.comp
          (continuous_vecCons_left (fun j : Fin d ↦ x k j.succ)).continuousOn fun t ht ↦ ?_).congr
          fun t _ ↦ by simp).const_mul (w k)
        rw [mem_hyperrect_iff]
        exact fun j ↦ Fin.cases ht (fun i ↦ (mem_hyperrect_iff.mp hx') i) j
      have hc_int : IntegrableOn
          (fun t₀ ↦ w k * deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀)
          (Set.Icc (0 : ℝ) 1) volume := hc.integrableOn_compact isCompact_Icc
      have hind := Integrable.indicator hc_int (s := Set.Ici (x k 0)) measurableSet_Ici
      exact hind.congr (Filter.Eventually.of_forall fun t₀ ↦ by
        by_cases hle : x k 0 ≤ t₀ <;> simp [Set.indicator, hle])
    have hsum_expand : ∑ k ∈ Finset.range K, w k * g (x k) =
        ∑ k ∈ Finset.range K, w k * g (Fin.cons 1 (fun j ↦ x k j.succ)) -
          ∫ t₀ in Set.Icc (0 : ℝ) 1, ∑ k ∈ Finset.range K,
            (w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) *
              deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀ := by
      have hterm : ∀ k ∈ Finset.range K,
          w k * g (x k) = w k * g (Fin.cons 1 (fun j ↦ x k j.succ)) -
            ∫ t₀ in Set.Icc (0 : ℝ) 1,
              (w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) *
                deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀ := by
        intro k hk
        have hxk := hx k (Finset.mem_range.mp hk)
        have hx0 : x k 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_hyperrect_iff.mp hxk) 0
        have hx' : (fun j : Fin d ↦ x k j.succ) ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1) := by
          rw [mem_hyperrect_iff]; intro j; exact (mem_hyperrect_iff.mp hxk) j.succ
        have h1 := hftc_pt (x k 0) (fun j ↦ x k j.succ) hx0 hx'
        have hxk_eq :
            Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (x k 0) (fun j ↦ x k j.succ) = x k := by
          ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
        rw [hxk_eq] at h1
        rw [h1, mul_sub, ← MeasureTheory.integral_const_mul]
        congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₀ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      exact (MeasureTheory.integral_finsetSum _ hterm_int_k).symm
    have hprod_td : Integrable
        (fun p : ℝ × (Fin d → ℝ) ↦ p.1 * deriv (fun s ↦ g (Fin.cons s p.2)) p.1)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)))) := by
      have hc : ContinuousOn
          (fun p : ℝ × (Fin d → ℝ) ↦ p.1 * deriv (fun s ↦ g (Fin.cons s p.2)) p.1)
          (Set.Icc (0 : ℝ) 1 ×ˢ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) := by
        have hd_p : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦
            deriv (fun s ↦ g (Fin.cons s p.2)) p.1)
            (Set.Icc (0 : ℝ) 1 ×ˢ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) :=
          (hcont_d0.comp continuous_vecCons.continuousOn fun p hp ↦ by
            rw [mem_hyperrect_iff]
            exact fun j ↦ Fin.cases hp.1 (fun i ↦ (mem_hyperrect_iff.mp hp.2) i) j).congr
            fun _ _ ↦ by simp
        exact continuous_fst.continuousOn.mul hd_p
      have h1 : IntegrableOn
          (fun p : ℝ × (Fin d → ℝ) ↦ p.1 * deriv (fun s ↦ g (Fin.cons s p.2)) p.1)
          (Set.Icc (0 : ℝ) 1 ×ˢ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1))
          (volume.prod volume) :=
        hc.integrableOn_compact (isCompact_Icc.prod (isCompact_hyperrect _ _))
      simpa only [IntegrableOn, ← Measure.prod_restrict] using h1
    have hint_expand : (∫ y in hyperrect (fun _ : Fin (d + 1) ↦ (0 : ℝ)) (fun _ ↦ 1), g y) =
        (∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1), g (Fin.cons 1 x')) -
          ∫ t₀ in Set.Icc (0 : ℝ) 1, t₀ *
            ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
              deriv (fun s ↦ g (Fin.cons s x')) t₀ := by
      rw [setIntegral_hyperrect_succ_of_cont _ _ hcont_g]
      have hswap : ∀ x' ∈ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
          ∫ x₀ in Set.Icc (0 : ℝ) 1, g (Fin.cons x₀ x') =
            g (Fin.cons 1 x') - ∫ t₀ in Set.Icc (0 : ℝ) 1,
              t₀ * deriv (fun s ↦ g (Fin.cons s x')) t₀ := by
        intro x' hx'
        have hd_cont : ContinuousOn (fun t₀ ↦ deriv (fun s ↦ g (Fin.cons s x')) t₀)
            (Set.Icc (0 : ℝ) 1) :=
          (hcont_d0.comp (continuous_vecCons_left x').continuousOn fun t ht ↦ by
            rw [mem_hyperrect_iff]
            exact fun j ↦ Fin.cases ht (fun i ↦ (mem_hyperrect_iff.mp hx') i) j).congr
            fun _ _ ↦ by simp
        have hprod_int : Integrable
            (fun p : ℝ × ℝ ↦ (if p.1 ≤ p.2 then (1 : ℝ) else 0) *
              deriv (fun s ↦ g (Fin.cons s x')) p.2)
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
          have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (Fin.cons s x')) p.2)
              (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
            hd_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
          have hi2 : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (Fin.cons s x')) p.2)
              ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
                (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
            have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (Fin.cons s x')) p.2)
                (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
              hc2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
            simpa only [IntegrableOn, ← Measure.prod_restrict] using h1
          have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
            (isClosed_le continuous_fst continuous_snd).measurableSet
          exact (hi2.indicator hmeas).congr (Filter.Eventually.of_forall fun p ↦ by
            by_cases h : p.1 ≤ p.2 <;> simp [Set.indicator, h])
        have h1 : ∫ x₀ in Set.Icc (0 : ℝ) 1, g (Fin.cons x₀ x') =
            ∫ x₀ in Set.Icc (0 : ℝ) 1, (g (Fin.cons 1 x') -
              ∫ t₀ in Set.Icc (0 : ℝ) 1,
                (if x₀ ≤ t₀ then (1 : ℝ) else 0) * deriv (fun s ↦ g (Fin.cons s x')) t₀) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x₀ hx₀ ↦
            hftc_pt x₀ x' hx₀ hx'
        rw [h1, MeasureTheory.integral_sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hprod_int.integral_prod_left, MeasureTheory.setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
        congr 1
        rw [MeasureTheory.integral_integral_swap hprod_int]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₀ ht₀ ↦ ?_
        dsimp only
        rw [MeasureTheory.integral_mul_const]
        congr 1
        have hind : (fun x₀ : ℝ ↦ if x₀ ≤ t₀ then (1 : ℝ) else 0) =
            (Set.Iic t₀).indicator (fun _ ↦ (1 : ℝ)) := by
          ext x₀; by_cases h : x₀ ≤ t₀ <;> simp [Set.indicator, h]
        rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic]
        have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic t₀ = Set.Icc 0 t₀ := by
          ext x₀; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
          exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨⟨h0, hle.trans ht₀.2⟩, hle⟩⟩
        rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc_of_le ht₀.1, sub_zero]
      have hprod_g : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2))
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            (volume.restrict (hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)))) := by
        have hc : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2))
            (Set.Icc (0 : ℝ) 1 ×ˢ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) :=
          hcont_g.comp continuous_vecCons.continuousOn fun p hp ↦ by
            rw [mem_hyperrect_iff]
            exact fun j ↦ Fin.cases hp.1 (fun i ↦ (mem_hyperrect_iff.mp hp.2) i) j
        have h1 : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2))
            (Set.Icc (0 : ℝ) 1 ×ˢ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1))
            (volume.prod volume) :=
          hc.integrableOn_compact (isCompact_Icc.prod (isCompact_hyperrect _ _))
        simpa only [IntegrableOn, ← Measure.prod_restrict] using h1
      rw [MeasureTheory.integral_integral_swap hprod_g]
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_hyperrect _ _) hswap]
      have hint_g1 : IntegrableOn (fun x' : Fin d → ℝ ↦ g (Fin.cons 1 x'))
          (hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :=
        (hslice_g 1 ⟨zero_le_one, le_rfl⟩).continuousOn.integrableOn_compact
          (isCompact_hyperrect _ _)
      rw [MeasureTheory.integral_sub hint_g1 hprod_td.integral_prod_right]
      congr 1
      have hprod_td_swap : Integrable
          (Function.uncurry fun (x' : Fin d → ℝ) (t₀ : ℝ) ↦
            t₀ * deriv (fun s ↦ g (Fin.cons s x')) t₀)
          ((volume.restrict (hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1))).prod
            (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
        hprod_td.swap
      rw [MeasureTheory.integral_integral_swap hprod_td_swap]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₀ _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
    have hx' : ∀ k < K, (fun j : Fin d ↦ x k j.succ) ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1) := by
      intro k hk; rw [mem_hyperrect_iff]; intro j; exact (mem_hyperrect_iff.mp (hx k hk)) j.succ
    have hIH1 := weighted_hlawka_identity w c (fun k j ↦ x k j.succ) K hx'
      (hslice_g 1 ⟨zero_le_one, le_rfl⟩)
    have hIH2 : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        ∑ k ∈ Finset.range K, (w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) *
            deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀ -
          (c * t₀) * ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
            deriv (fun s ↦ g (Fin.cons s x')) t₀ =
          ∑ r' : Finset (Fin d), (-1 : ℝ) ^ r'.card *
            faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) r'
              (fun t' ↦
                weightedLocalDiscrepancy w c x K (Fin.cons t₀ t') *
                  mixedPartial (insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩)) g
                    (Fin.cons t₀ t')) := by
      intro t₀ ht₀
      have hraw := weighted_hlawka_identity
        (fun k ↦ w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) (c * t₀)
        (fun k j ↦ x k j.succ) K hx' (hslice_d0 t₀ ht₀)
      rw [hraw]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      congr 1
      refine faceIntegral_congr (fun _ ↦ zero_le_one) fun t' _ ↦ ?_
      have hdisc : weightedLocalDiscrepancy
            (fun k ↦ w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) (c * t₀)
            (fun k j ↦ x k j.succ) K t' =
          weightedLocalDiscrepancy w c x K (Fin.cons t₀ t') := by
        unfold weightedLocalDiscrepancy
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, mul_assoc]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : (∀ j : Fin (d + 1), x k j ≤ Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t₀ t' j) ↔
            (x k 0 ≤ t₀ ∧ ∀ j : Fin d, x k j.succ ≤ t' j) := by
          constructor
          · intro hall; exact ⟨hall 0, fun j ↦ hall j.succ⟩
          · intro ⟨h0, hrest⟩ j; exact Fin.cases h0 hrest j
        by_cases h0 : x k 0 ≤ t₀ <;> by_cases hrest : ∀ j : Fin d, x k j.succ ≤ t' j <;>
          simp [hiff, h0, hrest]
      have hmp_eq : mixedPartial (insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩)) g
            (Fin.cons t₀ t') =
          mixedPartial r' (fun y' ↦ deriv (fun s ↦ g (Fin.cons s y')) t₀) t' := by
        have h0mem : (0 : Fin (d + 1)) ∈ insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩) :=
          Finset.mem_insert_self 0 _
        have hpre : (insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩)).preimage Fin.succ
            (Fin.succ_injective d).injOn = r' := by
          ext j; simp [Finset.mem_preimage, Fin.succ_ne_zero]
        rw [mixedPartial_succ_of_mem h0mem, hpre]
        simp
      rw [hdisc, hmp_eq]
    have hintA : IntegrableOn (fun t₀ : ℝ ↦ ∑ k ∈ Finset.range K,
        (w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) *
          deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀) (Set.Icc (0 : ℝ) 1) :=
      integrableOn_finset_sum (Finset.range K) hterm_int_k
    have hintB : IntegrableOn (fun t₀ : ℝ ↦
        (c * t₀) * ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
          deriv (fun s ↦ g (Fin.cons s x')) t₀) (Set.Icc (0 : ℝ) 1) := by
      have h1 : IntegrableOn (fun t₀ : ℝ ↦
          ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
            t₀ * deriv (fun s ↦ g (Fin.cons s x')) t₀) (Set.Icc (0 : ℝ) 1) :=
        hprod_td.integral_prod_left
      exact (h1.const_mul c).congr (Filter.Eventually.of_forall fun t₀ ↦ by
        dsimp only; rw [MeasureTheory.integral_const_mul]; ring)
    have hcomb :
        (∑ k ∈ Finset.range K, w k * g (Fin.cons 1 (fun j ↦ x k j.succ)) -
            ∫ t₀ in Set.Icc (0 : ℝ) 1, ∑ k ∈ Finset.range K,
              (w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) *
                deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀) -
          (c * (∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1), g (Fin.cons 1 x')) -
            c * ∫ t₀ in Set.Icc (0 : ℝ) 1, t₀ *
              ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
                deriv (fun s ↦ g (Fin.cons s x')) t₀) =
        (∑ k ∈ Finset.range K, w k * g (Fin.cons 1 (fun j ↦ x k j.succ)) -
            c * ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1), g (Fin.cons 1 x')) -
          ∫ t₀ in Set.Icc (0 : ℝ) 1,
            (∑ k ∈ Finset.range K, (w k * (if x k 0 ≤ t₀ then (1 : ℝ) else 0)) *
                deriv (fun s ↦ g (Fin.cons s (fun j ↦ x k j.succ))) t₀ -
              (c * t₀) * ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
                deriv (fun s ↦ g (Fin.cons s x')) t₀) := by
      rw [MeasureTheory.integral_sub hintA hintB]
      have hcB : c * ∫ t₀ in Set.Icc (0 : ℝ) 1, t₀ *
            ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
              deriv (fun s ↦ g (Fin.cons s x')) t₀ =
          ∫ t₀ in Set.Icc (0 : ℝ) 1, (c * t₀) *
            ∫ x' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
              deriv (fun s ↦ g (Fin.cons s x')) t₀ := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₀ _ ↦ by ring
      rw [hcB]; ring
    rw [hsum_expand, hint_expand, mul_sub, hcomb, hIH1,
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc hIH2]
    have hint_r' : ∀ r' ∈ (Finset.univ : Finset (Finset (Fin d))),
        IntegrableOn (fun t₀ : ℝ ↦ (-1 : ℝ) ^ r'.card *
          faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) r'
            (fun t' ↦
              weightedLocalDiscrepancy w c x K (Fin.cons t₀ t') *
                mixedPartial (insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩)) g
                  (Fin.cons t₀ t')))
          (Set.Icc (0 : ℝ) 1) := by
      intro r' _
      let r : Finset (Fin (d + 1)) := insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩)
      have h0r : (0 : Fin (d + 1)) ∈ r := Finset.mem_insert_self 0 _
      have hrpre : r.preimage Fin.succ (Fin.succ_injective d).injOn = r' := by
        ext j; simp [r, Finset.mem_preimage, Fin.succ_ne_zero]
      have hcont_r : ContinuousOn (mixedPartial r g) (hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :=
        (hopen.continuousOn_mixedPartial r).mono (hyperrect_subset_openHyperrect hδ)
      have hint_full := integrableOn_weightedLocalDiscrepancy_mul w c x K r hcont_r
      have hslice := integrableOn_faceIntegral_succ_of_mem
        (f := fun t ↦ weightedLocalDiscrepancy w c x K t * mixedPartial r g t)
        (fun _ ↦ 0) (fun _ ↦ 1) h0r hint_full
      rw [hrpre] at hslice
      exact hslice.const_mul ((-1 : ℝ) ^ r'.card)
    rw [MeasureTheory.integral_finsetSum _ hint_r']
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ r), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_bij (fun r _ ↦ r.preimage Fin.succ (Fin.succ_injective d).injOn)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ hpre
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact ⟨fun h ↦ absurd h hr₁, fun h ↦ absurd h hr₂⟩
        · simpa [Finset.mem_preimage] using Finset.ext_iff.mp hpre j
      · intro r' _
        refine ⟨r'.map ⟨Fin.succ, Fin.succ_injective d⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          rintro ⟨j, _, hj0⟩; exact Fin.succ_ne_zero j hj0
        · ext j; simp [Finset.mem_preimage]
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hcard : r.card = (r.preimage Fin.succ (Fin.succ_injective d).injOn).card := by
          have heq : r = (r.preimage Fin.succ (Fin.succ_injective d).injOn).map
              ⟨Fin.succ, Fin.succ_injective d⟩ := by
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simp [hr, Fin.succ_ne_zero]
            · simp [Finset.mem_preimage]
          conv_lhs => rw [heq]
          rw [Finset.card_map]
        rw [hcard, faceIntegral_succ_of_notMem _ _ hr]
        congr 1
        refine faceIntegral_congr (fun _ ↦ zero_le_one) fun t' _ ↦ ?_
        have hdisc : weightedLocalDiscrepancy w c x K (Fin.cons 1 t') =
            weightedLocalDiscrepancy w c (fun k j ↦ x k j.succ) K t' := by
          unfold weightedLocalDiscrepancy
          rw [Fin.prod_univ_succ, Fin.cons_zero, one_mul]
          simp only [Fin.cons_succ]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hxk0 : x k 0 ≤ 1 := ((mem_hyperrect_iff.mp (hx k (Finset.mem_range.mp hk))) 0).2
          have hiff :
              (∀ j : Fin (d + 1), x k j ≤ Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) 1 t' j) ↔
              (∀ j : Fin d, x k j.succ ≤ t' j) := by
            constructor
            · intro hall j; exact hall j.succ
            · intro hrest j; exact Fin.cases hxk0 hrest j
          simp [hiff]
        have hmp : mixedPartial r g (Fin.cons 1 t') =
            mixedPartial (r.preimage Fin.succ (Fin.succ_injective d).injOn)
              (fun y' ↦ g (Fin.cons 1 y')) t' := by
          rw [mixedPartial_succ_of_notMem hr]
          simp
        rw [hdisc, hmp]
    · refine Finset.sum_bij (fun r _ ↦ r.preimage Fin.succ (Fin.succ_injective d).injOn)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ hpre
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr₁ hr₂
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact ⟨fun _ ↦ hr₂, fun _ ↦ hr₁⟩
        · simpa [Finset.mem_preimage] using Finset.ext_iff.mp hpre j
      · intro r' _
        refine ⟨insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩), ?_, ?_⟩
        · simp
        · ext j; simp [Finset.mem_preimage, Fin.succ_ne_zero]
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
        let r' := r.preimage Fin.succ (Fin.succ_injective d).injOn
        have hreq : r = insert 0 (r'.map ⟨Fin.succ, Fin.succ_injective d⟩) := by
          ext i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · simp [hr]
          · simp [r', Finset.mem_preimage, Fin.succ_ne_zero]
        have h0not : (0 : Fin (d + 1)) ∉ r'.map ⟨Fin.succ, Fin.succ_injective d⟩ := by
          simp [Fin.succ_ne_zero]
        have hcard : r.card = r'.card + 1 := by
          conv_lhs => rw [hreq]
          rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
        have hcont_r : ContinuousOn (mixedPartial r g) (hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :=
          (hopen.continuousOn_mixedPartial r).mono (hyperrect_subset_openHyperrect hδ)
        have hint_r := integrableOn_weightedLocalDiscrepancy_mul w c x K r hcont_r
        rw [faceIntegral_succ_of_mem _ _ hr hint_r, hcard, pow_succ, mul_neg, mul_one,
          MeasureTheory.integral_const_mul, neg_mul]
        congr 2
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₀ _ ↦ ?_
        refine faceIntegral_congr (fun _ ↦ zero_le_one) fun t' _ ↦ ?_
        rw [← hreq]

/-- **Hlawka's identity on $[0, 1]^d$**: for any $K \ge 1$, any points $x_0, \dots, x_{K-1} \in
[0, 1]^d$, and any $g \in C^{1,\dots,1}([0, 1]^d)$,
$$Q(K) - \int_{[0, 1]^d} g(\mathbf{t})\, d\mathbf{t}
  = \sum_{\emptyset \ne r \subseteq \{0,\dots,d-1\}} (-1)^{|r|}
    \int_{[0, 1]^r} \Delta_K(\mathbf{y}_r, \mathbf{1}_{r^c})\,
      \frac{\partial^{|r|} g(\mathbf{y}_r, \mathbf{1}_{r^c})}{\partial \mathbf{y}_r}\,
      d\mathbf{y}_r.$$ -/
theorem hlawka_identity_unitCube {d : ℕ} {x : ℕ → Fin d → ℝ} {K : ℕ} (hK : K ≠ 0)
    (hx : ∀ k < K, x k ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1))
    {g : (Fin d → ℝ) → ℝ} (hg : HasMixedPartialsOn (fun _ ↦ 0) (fun _ ↦ 1) g) :
    qmcQuadrature x K g - (∫ t in hyperrect (fun _ ↦ 0) (fun _ ↦ 1), g t) =
      ∑ r ∈ Finset.univ.filter (fun r : Finset (Fin d) ↦ r.Nonempty), (-1 : ℝ) ^ r.card *
        faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) r
          (fun t ↦ localDiscrepancy x K t * mixedPartial r g t) := by
  have hw := weighted_hlawka_identity (fun _ ↦ (1 : ℝ) / (K : ℝ)) 1 x K hx hg
  have hlhs : qmcQuadrature x K g - (∫ t in hyperrect (fun _ ↦ 0) (fun _ ↦ 1), g t) =
      ∑ k ∈ Finset.range K, (1 / (K : ℝ)) * g (x k) -
        1 * ∫ t in hyperrect (fun _ ↦ 0) (fun _ ↦ 1), g t := by
    rw [qmcQuadrature, Finset.mul_sum, one_mul]
  rw [hlhs, hw]
  have hdisc : ∀ t : Fin d → ℝ,
      weightedLocalDiscrepancy (fun _ ↦ 1 / (K : ℝ)) 1 x K t = localDiscrepancy x K t := by
    intro t
    rw [localDiscrepancy_eq_sum_indicator, weightedLocalDiscrepancy, one_mul]
  simp_rw [hdisc]
  have h0term : (-1 : ℝ) ^ (∅ : Finset (Fin d)).card *
      faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) ∅
        (fun t ↦ localDiscrepancy x K t * mixedPartial ∅ g t) = 0 := by
    rw [faceIntegral_empty]
    have hloc1 : localDiscrepancy x K (fun _ ↦ 1) = 0 := by
      rw [localDiscrepancy_eq_sum_indicator]
      have hall : ∀ k ∈ Finset.range K, ∀ j : Fin d, x k j ≤ (1 : ℝ) := fun k hk j ↦
        ((mem_hyperrect_iff.mp (hx k (Finset.mem_range.mp hk))) j).2
      have hsum : ∑ k ∈ Finset.range K,
          (1 / (K : ℝ)) * (if ∀ j : Fin d, x k j ≤ (1 : ℝ) then (1 : ℝ) else 0) = 1 := by
        calc
          ∑ k ∈ Finset.range K,
              (1 / (K : ℝ)) * (if ∀ j : Fin d, x k j ≤ (1 : ℝ) then (1 : ℝ) else 0)
              = ∑ _k ∈ Finset.range K, (1 / (K : ℝ)) := by
                refine Finset.sum_congr rfl fun k hk ↦ by simp [hall k hk]
          _ = (K : ℝ) * (1 / (K : ℝ)) := by simp
          _ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hK)
      rw [hsum]; simp
    rw [hloc1, zero_mul, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Finset (Fin d) ↦ r.Nonempty)]
  have hnot : (Finset.univ.filter (fun r : Finset (Fin d) ↦ ¬r.Nonempty)) = {∅} := by
    ext r; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hnot, Finset.sum_singleton, h0term, add_zero]

/-- **Koksma–Hlawka inequality on $[0, 1]^d$** (Sec. III.A Eq. (276) on $[0, 1]^d$,
`main.tex:276`):
$$\left| \int_{[0, 1]^d} g(\mathbf{t})\, d\mathbf{t} - Q(K) \right|
  \le V_{\mathrm{HK}}(g; [0, 1]^d) \cdot D^*(\{\mathbf{x}_k\}, K).$$ -/
theorem koksma_hlawka_unitCube {d : ℕ} {x : ℕ → Fin d → ℝ} {K : ℕ} (hK : K ≠ 0)
    (hx : ∀ k < K, x k ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1))
    {g : (Fin d → ℝ) → ℝ} (hg : HasMixedPartialsOn (fun _ ↦ 0) (fun _ ↦ 1) g) :
    |(∫ t in hyperrect (fun _ ↦ 0) (fun _ ↦ 1), g t) - qmcQuadrature x K g| ≤
      hardyKrauseVariationUnitCube g * starDiscrepancy x K := by
  rw [abs_sub_comm, hlawka_identity_unitCube hK hx hg, hardyKrauseVariationUnitCube_eq,
    hardyKrauseVariation_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    faceIntegral_eq_setIntegral, faceIntegral_eq_setIntegral]
  have hcont_r : ContinuousOn (fun y : r → ℝ ↦ |mixedPartial r g (faceEmbed (fun _ ↦ 1) r y)|)
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) :=
    ((hg.continuousOn_mixedPartial r).comp (continuous_faceEmbed _ r).continuousOn
      fun y hy ↦ faceEmbed_mem_hyperrect (fun _ ↦ zero_le_one) hy).abs
  have hint_rhs : IntegrableOn
      (fun y : r → ℝ ↦ |mixedPartial r g (faceEmbed (fun _ ↦ 1) r y)| * starDiscrepancy x K)
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) :=
    (hcont_r.mul continuousOn_const).integrableOn_compact (faceBox_compact _ _ r)
  have hint_lhs : IntegrableOn
      (fun y : r → ℝ ↦
        |localDiscrepancy x K (faceEmbed (fun _ ↦ 1) r y) *
          mixedPartial r g (faceEmbed (fun _ ↦ 1) r y)|)
      (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) := by
    have h1 := integrableOn_weightedLocalDiscrepancy_mul (fun _ ↦ 1 / (K : ℝ)) 1 x K r
      (hg.continuousOn_mixedPartial r)
    refine h1.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [localDiscrepancy_eq_sum_indicator, weightedLocalDiscrepancy, one_mul, Real.norm_eq_abs]
  calc
    |∫ y : r → ℝ in faceBox (fun _ ↦ 0) (fun _ ↦ 1) r,
        localDiscrepancy x K (faceEmbed (fun _ ↦ 1) r y) *
          mixedPartial r g (faceEmbed (fun _ ↦ 1) r y)|
        ≤ ∫ y : r → ℝ in faceBox (fun _ ↦ 0) (fun _ ↦ 1) r,
            |localDiscrepancy x K (faceEmbed (fun _ ↦ 1) r y) *
              mixedPartial r g (faceEmbed (fun _ ↦ 1) r y)| :=
          MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ y : r → ℝ in faceBox (fun _ ↦ 0) (fun _ ↦ 1) r,
          |mixedPartial r g (faceEmbed (fun _ ↦ 1) r y)| * starDiscrepancy x K := by
          refine MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs (faceBox_measurable _ _ r)
            fun y hy ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (abs_localDiscrepancy_le_starDiscrepancy x K
              (faceEmbed_mem_hyperrect (fun _ ↦ zero_le_one) hy))
            (abs_nonneg _)
    _ = (∫ y : r → ℝ in faceBox (fun _ ↦ 0) (fun _ ↦ 1) r,
          |mixedPartial r g (faceEmbed (fun _ ↦ 1) r y)|) * starDiscrepancy x K :=
          MeasureTheory.integral_mul_const _ _

/-! ### Smooth 1D inverse CDF and product-distribution Koksma–Hlawka -/

/-- **Existence of a global $C^1$ strictly increasing inverse CDF**: for any continuous strictly
positive 1D probability density $p$ on $[a, b]$ ($a < b$, $\int_a^b p = 1$), there exists a global
$C^1$ strictly increasing function $\phi : \mathbb{R} \to \mathbb{R}$ mapping $[0, 1]$ onto $[a, b]$
such that $\int_a^{\phi(t)} p(u)\, du = t$ for all $t \in [0, 1]$ and
$\phi'(t) = 1 / p(\max(a, \min(b, \phi(t)))) > 0$ for all $t \in \mathbb{R}$. -/
theorem exists_smooth_invCDF {a b : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc a b))
    (hp_pos : ∀ u ∈ Set.Icc a b, 0 < p u)
    (hp_int : ∫ u in Set.Icc a b, p u = 1) :
    ∃ φ : ℝ → ℝ,
      StrictMono φ ∧ Continuous φ ∧ φ 0 = a ∧ φ 1 = b ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ u in a..φ t, p u = t) ∧
      (∀ t : ℝ, HasDerivAt φ (1 / p (max a (min b (φ t)))) t) := by
  let clamp : ℝ → ℝ := fun u ↦ max a (min b u)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc a b := fun u ↦
    ⟨le_max_left a _, max_le hab.le (min_le_left b u)⟩
  have hclamp_eq : ∀ u ∈ Set.Icc a b, clamp u = u := fun u hu ↦ by
    simp only [clamp, min_eq_right hu.2, max_eq_right hu.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let pExt : ℝ → ℝ := fun u ↦ p (clamp u)
  have hpExt_cont : Continuous pExt := hp_cont.comp_continuous hclamp_cont hclamp_mem
  have hpExt_pos : ∀ u : ℝ, 0 < pExt u := fun u ↦ hp_pos _ (hclamp_mem u)
  let F : ℝ → ℝ := fun u ↦ ∫ s in a..u, pExt s
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (pExt u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hpExt_cont.intervalIntegrable a u)
      (hpExt_cont.stronglyMeasurable.stronglyMeasurableAtFilter (μ := volume) (l := 𝓝 u))
      hpExt_cont.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun u ↦
    (hF_deriv u).continuousAt
  have hF_strictMono : StrictMono F := by
    intro u v huv
    have hdiff : F v - F u = ∫ s in u..v, pExt s := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hpExt_cont.intervalIntegrable (μ := volume) a u)
        (hpExt_cont.intervalIntegrable (μ := volume) u v)
      dsimp only [F]
      linarith
    have hpos : 0 < ∫ s in u..v, pExt s :=
      intervalIntegral.integral_pos huv hpExt_cont.continuousOn
        (fun s _ ↦ (hpExt_pos s).le) ⟨u, Set.left_mem_Icc.mpr huv.le, hpExt_pos u⟩
    linarith
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : F b = 1 := by
    dsimp only [F]
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hcongr : ∫ u in Set.Icc a b, pExt u = ∫ u in Set.Icc a b, p u :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
        simp only [pExt, hclamp_eq u hu]
    rw [hcongr]
    exact hp_int
  have hF_le_a : ∀ u ≤ a, F u = p a * (u - a) := by
    intro u hu
    dsimp only [F]
    rw [intervalIntegral.integral_symm]
    have hcongr : ∫ s in u..a, pExt s = ∫ _s in u..a, p a := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu] at hs
      have hmin : min b s = s := min_eq_right (hs.2.trans hab.le)
      simp only [pExt, clamp, hmin, max_eq_left hs.2]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hF_ge_b : ∀ u ≥ b, F u = 1 + p b * (u - b) := by
    intro u hu
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hpExt_cont.intervalIntegrable (μ := volume) a b)
      (hpExt_cont.intervalIntegrable (μ := volume) b u)
    have hcongr : ∫ s in b..u, pExt s = ∫ _s in b..u, p b := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu] at hs
      have hmin : min b s = b := min_eq_left hs.1
      simp only [pExt, clamp, hmin, max_eq_right hab.le]
    dsimp only [F]
    rw [← hadd, show (∫ s in a..b, pExt s) = 1 from hFb, hcongr,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hF_surj : Function.Surjective F := by
    intro y
    have hpa : 0 < p a := hp_pos a ⟨le_rfl, hab.le⟩
    have hpb : 0 < p b := hp_pos b ⟨hab.le, le_rfl⟩
    let u₁ : ℝ := min a (a + (y - 1) / p a)
    let u₂ : ℝ := max b (b + (|y| + 1) / p b)
    have hu₁_le_a : u₁ ≤ a := min_le_left _ _
    have hb_le_u₂ : b ≤ u₂ := le_max_left _ _
    have hu₁_le_u₂ : u₁ ≤ u₂ := hu₁_le_a.trans (hab.le.trans hb_le_u₂)
    have hFu₁ : F u₁ ≤ y := by
      rw [hF_le_a u₁ hu₁_le_a]
      have h1 : u₁ - a ≤ (y - 1) / p a := by linarith [min_le_right a (a + (y - 1) / p a)]
      have h2 := mul_le_mul_of_nonneg_left h1 hpa.le
      rw [mul_div_cancel₀ _ hpa.ne'] at h2
      linarith
    have hFu₂ : y ≤ F u₂ := by
      rw [hF_ge_b u₂ hb_le_u₂]
      have h1 : (|y| + 1) / p b ≤ u₂ - b := by linarith [le_max_right b (b + (|y| + 1) / p b)]
      have h2 := mul_le_mul_of_nonneg_left h1 hpb.le
      rw [mul_div_cancel₀ _ hpb.ne'] at h2
      linarith [le_abs_self y]
    obtain ⟨u, _, hFu⟩ := intermediate_value_Icc hu₁_le_u₂ hF_cont.continuousOn ⟨hFu₁, hFu₂⟩
    exact ⟨u, hFu⟩
  let e : ℝ ≃o ℝ := hF_strictMono.orderIsoOfSurjective F hF_surj
  let φ : ℝ → ℝ := e.symm
  have hFφ : ∀ t : ℝ, F (φ t) = t := fun t ↦ e.apply_symm_apply t
  have hφ0 : φ 0 = a := by
    apply e.injective
    change F (φ 0) = F a
    rw [hFφ, hFa]
  have hφ1 : φ 1 = b := by
    apply e.injective
    change F (φ 1) = F b
    rw [hFφ, hFb]
  refine ⟨φ, e.symm.strictMono, e.symm.continuous, hφ0, hφ1, ?_, ?_⟩
  · intro t ht
    have hφ_mem : φ t ∈ Set.Icc a b :=
      ⟨hφ0 ▸ e.symm.monotone ht.1, hφ1 ▸ e.symm.monotone ht.2⟩
    have hcongr : ∫ u in a..φ t, p u = ∫ u in a..φ t, pExt u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hφ_mem.1] at hu
      exact (congrArg p (hclamp_eq u ⟨hu.1, hu.2.trans hφ_mem.2⟩)).symm
    rw [hcongr]
    exact hFφ t
  · intro t
    have hinv := HasDerivAt.of_local_left_inverse (e.symm.continuous.continuousAt)
      (hF_deriv (φ t)) (hpExt_pos (φ t)).ne' (Filter.Eventually.of_forall hFφ)
    simpa only [one_div] using hinv

/-- **Change of variables for product densities**: for coordinate maps $\phi_j$ satisfying
$\phi_j(0) = a_j$, $\phi_j(1) = b_j$, and $p_j(\phi_j(t)) \phi'_j(t) = 1$ on $[0, 1]$,
$$\int_V \left(\prod_{j=0}^{d-1} p_j(u_j)\right) h(\mathbf{u})\, d\mathbf{u}
  = \int_{[0, 1]^d} h(\phi_0(t_0), \dots, \phi_{d-1}(t_{d-1}))\, d\mathbf{t}.$$ -/
theorem integral_product_density_eq_unitCube :
    ∀ {d : ℕ} {a b : Fin d → ℝ} (_hab : ∀ j, a j ≤ b j)
      {p φ φ' : Fin d → ℝ → ℝ}
      (_hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
      (_hφ_0 : ∀ j, φ j 0 = a j) (_hφ_1 : ∀ j, φ j 1 = b j)
      (_hφ_mem : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ j t ∈ Set.Icc (a j) (b j))
      (_hφ_deriv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (φ j) (φ' j t) t)
      (_hφ'_cont : ∀ j, ContinuousOn (φ' j) (Set.Icc (0 : ℝ) 1))
      (_hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
      {h : (Fin d → ℝ) → ℝ} (_hh : ContinuousOn h (hyperrect a b)),
      ∫ u in hyperrect a b, (∏ j : Fin d, p j (u j)) * h u =
        ∫ t in hyperrect (fun _ ↦ 0) (fun _ ↦ 1), h (fun j ↦ φ j (t j))
  | 0, a, b, _hab, p, φ, _φ', _hp, _h0, _h1, _hm, _hd, _h'c, _hi, h, _hh => by
    have h1 : ∀ u : Fin 0 → ℝ, (∏ j : Fin 0, p j (u j)) * h u = h Fin.elim0 := fun u ↦ by
      simp [Subsingleton.elim u Fin.elim0]
    have h2 : ∀ t : Fin 0 → ℝ, h (fun j : Fin 0 ↦ φ j (t j)) = h Fin.elim0 := fun t ↦
      congrArg h (Subsingleton.elim _ Fin.elim0)
    rw [hyperrect_fin0 a b, hyperrect_fin0 _ _, Measure.restrict_univ]
    simp_rw [h1, h2]
  | d + 1, a, b, hab, p, φ, φ', hp_cont, hφ_0, hφ_1, hφ_mem, hφ_deriv, hφ'_cont, hinv, h, hh => by
    have hp_prod_cont : ContinuousOn (fun u : Fin (d + 1) → ℝ ↦
        (∏ j : Fin (d + 1), p j (u j)) * h u) (hyperrect a b) := by
      refine (continuousOn_finset_prod' _ fun j _ ↦ ?_).mul hh
      exact (hp_cont j).comp (continuous_apply j).continuousOn
        fun u hu ↦ (mem_hyperrect_iff.mp hu) j
    have hΦ_cont : ContinuousOn (fun t : Fin (d + 1) → ℝ ↦ fun j ↦ φ j (t j))
        (hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) := by
      refine continuousOn_pi.mpr fun j ↦ ?_
      have hφc : ContinuousOn (φ j) (Set.Icc (0 : ℝ) 1) :=
        fun t ht ↦ (hφ_deriv j t ht).continuousAt.continuousWithinAt
      exact hφc.comp (continuous_apply j).continuousOn fun t ht ↦ (mem_hyperrect_iff.mp ht) j
    have hhΦ_cont : ContinuousOn (fun t : Fin (d + 1) → ℝ ↦ h (fun j ↦ φ j (t j)))
        (hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :=
      hh.comp hΦ_cont fun t ht ↦ by
        rw [mem_hyperrect_iff]; intro j; exact hφ_mem j (t j) ((mem_hyperrect_iff.mp ht) j)
    rw [setIntegral_hyperrect_succ_of_cont a b hp_prod_cont,
      setIntegral_hyperrect_succ_of_cont _ _ hhΦ_cont]
    have hinner : ∀ u₀ ∈ Set.Icc (a 0) (b 0),
        ∫ u' in hyperrect (fun j : Fin d ↦ a j.succ) (fun j ↦ b j.succ),
          (∏ j : Fin (d + 1), p j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) u₀ u' j)) *
            h (Fin.cons u₀ u') =
        p 0 u₀ * ∫ t' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
          h (Fin.cons u₀ (fun j ↦ φ j.succ (t' j))) := by
      intro u₀ hu₀
      have hrew : ∀ u' : Fin d → ℝ,
          (∏ j : Fin (d + 1), p j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) u₀ u' j)) *
              h (Fin.cons u₀ u') =
            p 0 u₀ * ((∏ j : Fin d, p j.succ (u' j)) * h (Fin.cons u₀ u')) := by
        intro u'; rw [Fin.prod_univ_succ]; simp [mul_assoc]
      simp_rw [hrew, MeasureTheory.integral_const_mul]
      congr 1
      have hslice_cont : ContinuousOn (fun u' : Fin d → ℝ ↦ h (Fin.cons u₀ u'))
          (hyperrect (fun j ↦ a j.succ) (fun j ↦ b j.succ)) := by
        refine hh.comp (continuous_vecCons_right u₀).continuousOn fun u' hu' ↦ ?_
        rw [mem_hyperrect_iff]
        exact fun j ↦ Fin.cases hu₀ (fun i ↦ (mem_hyperrect_iff.mp hu') i) j
      exact integral_product_density_eq_unitCube (fun j ↦ hab j.succ)
        (fun j ↦ hp_cont j.succ) (fun j ↦ hφ_0 j.succ) (fun j ↦ hφ_1 j.succ)
        (fun j ↦ hφ_mem j.succ) (fun j ↦ hφ_deriv j.succ) (fun j ↦ hφ'_cont j.succ)
        (fun j ↦ hinv j.succ) hslice_cont
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner]
    let G : ℝ → ℝ := fun u₀ ↦
      p 0 u₀ * ∫ t' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
        h (Fin.cons u₀ (fun j ↦ φ j.succ (t' j)))
    have hG_cont : ContinuousOn G (Set.Icc (a 0) (b 0)) := by
      refine (hp_cont 0).mul ?_
      have hcont_joint : ContinuousOn
          (fun q : ℝ × (Fin d → ℝ) ↦
            h (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) q.1 (fun j ↦ φ j.succ (q.2 j))))
          (Set.Icc (a 0) (b 0) ×ˢ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) := by
        have hmap_cont : ContinuousOn
            (fun q : ℝ × (Fin d → ℝ) ↦
              Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) q.1 (fun j ↦ φ j.succ (q.2 j)))
            (Set.Icc (a 0) (b 0) ×ˢ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) := by
          refine continuousOn_pi.mpr fun j ↦ ?_
          refine Fin.cases continuous_fst.continuousOn (fun i ↦ ?_) j
          have hφi : ContinuousOn (φ i.succ) (Set.Icc (0 : ℝ) 1) :=
            fun t ht ↦ (hφ_deriv i.succ t ht).continuousAt.continuousWithinAt
          exact hφi.comp ((continuous_apply i).comp continuous_snd).continuousOn
            fun q hq ↦ (mem_hyperrect_iff.mp hq.2) i
        refine hh.comp hmap_cont fun q hq ↦ ?_
        rw [mem_hyperrect_iff]
        exact fun j ↦ Fin.cases hq.1 (fun i ↦ hφ_mem i.succ (q.2 i)
          ((mem_hyperrect_iff.mp hq.2) i)) j
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_hyperrect (fun _ : Fin d ↦ (0 : ℝ))
        (fun _ ↦ 1))).exists_bound_of_continuousOn hcont_joint
      intro u₀ hu₀
      have hdom : Integrable (fun _ : Fin d → ℝ ↦ C)
          (volume.restrict (hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1))) :=
        integrableOn_const (hs := (isCompact_hyperrect _ _).measure_lt_top.ne)
      refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ hdom ?_
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_
        have hcu : ContinuousOn (fun t' : Fin d → ℝ ↦ h (Fin.cons u (fun j ↦ φ j.succ (t' j))))
            (hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) :=
          hcont_joint.comp (continuous_const.prodMk continuous_id).continuousOn
            fun t' ht' ↦ ⟨hu, ht'⟩
        exact hcu.aestronglyMeasurable (measurableSet_hyperrect _ _)
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_
        filter_upwards [ae_restrict_mem (measurableSet_hyperrect _ _)] with t' ht'
        exact hC (u, t') ⟨hu, ht'⟩
      · filter_upwards [ae_restrict_mem (measurableSet_hyperrect _ _)] with t' ht'
        have hc_slice : ContinuousOn (fun u ↦ h (Fin.cons u (fun j ↦ φ j.succ (t' j))))
            (Set.Icc (a 0) (b 0)) :=
          hcont_joint.comp (continuous_id.prodMk continuous_const).continuousOn
            fun u hu ↦ ⟨hu, ht'⟩
        exact hc_slice u₀ hu₀
    have hsub : (∫ t₀ in (0 : ℝ)..1, (G ∘ φ 0) t₀ * φ' 0 t₀) =
        ∫ u₀ in φ 0 0..φ 0 1, G u₀ := by
      refine intervalIntegral.integral_comp_mul_deriv' ?_ ?_ ?_
      · intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht; exact hφ_deriv 0 t ht
      · rw [Set.uIcc_of_le zero_le_one]; exact hφ'_cont 0
      · refine hG_cont.mono ?_
        rintro u ⟨t, ht, rfl⟩
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact hφ_mem 0 t ht
    rw [hφ_0 0, hφ_1 0] at hsub
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab 0),
      ← hsub, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₀ ht₀ ↦ ?_
    simp only [Function.comp_def, G]
    have h1 : p 0 (φ 0 t₀) *
        (∫ t' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
          h (Fin.cons (φ 0 t₀) (fun j ↦ φ j.succ (t' j)))) * φ' 0 t₀ =
        (p 0 (φ 0 t₀) * φ' 0 t₀) *
          ∫ t' in hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1),
            h (Fin.cons (φ 0 t₀) (fun j ↦ φ j.succ (t' j))) := by ring
    rw [h1, hinv 0 t₀ ht₀, one_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_hyperrect _ _) fun t' _ ↦ ?_
    congr 1; ext j; exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma faceIntegral_comp_coord_eq :
    ∀ {d : ℕ} (r : Finset (Fin d)) {a b : Fin d → ℝ} (_hab : ∀ j, a j ≤ b j)
      {φ φ' : Fin d → ℝ → ℝ}
      (_hφ_0 : ∀ j, φ j 0 = a j) (_hφ_1 : ∀ j, φ j 1 = b j)
      (_hφ_mem : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ j t ∈ Set.Icc (a j) (b j))
      (_hφ_deriv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (φ j) (φ' j t) t)
      (_hφ'_cont : ∀ j, ContinuousOn (φ' j) (Set.Icc (0 : ℝ) 1))
      {f : (Fin d → ℝ) → ℝ} (_hf : ContinuousOn f (hyperrect a b)),
      faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) r
          (fun t ↦ (∏ j ∈ r, φ' j (t j)) * f (fun j ↦ φ j (t j))) =
        faceIntegral a b r f
  | 0, r, a, b, _hab, φ, _φ', _h0, _h1, _hm, _hd, _hc, f, _hf => by
    rw [faceIntegral_fin0, faceIntegral_fin0]
    have hr : r = ∅ := Finset.eq_empty_of_isEmpty r
    subst hr
    simp only [Finset.prod_empty, one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | d + 1, r, a, b, hab, φ, φ', hφ_0, hφ_1, hφ_mem, hφ_deriv, hφ'_cont, f, hf => by
    let r' : Finset (Fin d) := r.preimage Fin.succ (Fin.succ_injective d).injOn
    have hcons_eq : ∀ (s : ℝ) (t' : Fin d → ℝ),
        (fun j : Fin (d + 1) ↦ φ j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) s t' j)) =
          Fin.cons (φ 0 s) (fun j : Fin d ↦ φ j.succ (t' j)) := by
      intro s t'; ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    have hprod_r' : ∀ (t : Fin (d + 1) → ℝ),
        ∏ j ∈ r', φ' j.succ (t j.succ) = ∏ i ∈ r.erase 0, φ' i (t i) := by
      intro t
      refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp hj⟩
      · intro j₁ _ j₂ _ hEq; exact Fin.succ_injective d hEq
      · intro i hi
        rw [Finset.mem_erase] at hi
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd rfl hi.1
        · exact ⟨j, Finset.mem_preimage.mpr hi.2, rfl⟩
      · intro _ _; rfl
    by_cases h0 : (0 : Fin (d + 1)) ∈ r
    · have hcont_lhs : ContinuousOn
          (fun y : r → ℝ ↦
            (∏ j ∈ r, φ' j (faceEmbed (fun _ ↦ 1) r y j)) *
              f (fun j ↦ φ j (faceEmbed (fun _ ↦ 1) r y j)))
          (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) := by
        have h1 : ContinuousOn (fun y : r → ℝ ↦ ∏ j ∈ r, φ' j (faceEmbed (fun _ ↦ 1) r y j))
            (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) := by
          refine continuousOn_finset_prod' _ fun j _ ↦ ?_
          have hcoord : Continuous (fun y : r → ℝ ↦ faceEmbed (fun _ ↦ 1) r y j) :=
            (continuous_apply j).comp (continuous_faceEmbed _ r)
          exact (hφ'_cont j).comp hcoord.continuousOn
            fun y hy ↦ (mem_hyperrect_iff.mp (faceEmbed_mem_hyperrect (fun _ ↦ zero_le_one) hy)) j
        have h2 : ContinuousOn (fun y : r → ℝ ↦ fun j ↦ φ j (faceEmbed (fun _ ↦ 1) r y j))
            (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) := by
          refine continuousOn_pi.mpr fun j ↦ ?_
          have hφc : ContinuousOn (φ j) (Set.Icc (0 : ℝ) 1) :=
            fun t ht ↦ (hφ_deriv j t ht).continuousAt.continuousWithinAt
          have hcoord : Continuous (fun y : r → ℝ ↦ faceEmbed (fun _ ↦ 1) r y j) :=
            (continuous_apply j).comp (continuous_faceEmbed _ r)
          exact hφc.comp hcoord.continuousOn
            fun y hy ↦ (mem_hyperrect_iff.mp (faceEmbed_mem_hyperrect (fun _ ↦ zero_le_one) hy)) j
        exact h1.mul (hf.comp h2 fun y hy ↦ by
          rw [mem_hyperrect_iff]; intro j
          exact hφ_mem j _ ((mem_hyperrect_iff.mp
            (faceEmbed_mem_hyperrect (fun _ ↦ zero_le_one) hy)) j))
      have hint_lhs : IntegrableOn
          (fun y : r → ℝ ↦
            (∏ j ∈ r, φ' j (faceEmbed (fun _ ↦ 1) r y j)) *
              f (fun j ↦ φ j (faceEmbed (fun _ ↦ 1) r y j)))
          (faceBox (fun _ ↦ 0) (fun _ ↦ 1) r) volume :=
        hcont_lhs.integrableOn_compact (faceBox_compact _ _ r)
      have hint_rhs : IntegrableOn (fun y : r → ℝ ↦ f (faceEmbed b r y)) (faceBox a b r) :=
        (hf.comp (continuous_faceEmbed b r).continuousOn
          fun y hy ↦ faceEmbed_mem_hyperrect hab hy).integrableOn_compact (faceBox_compact a b r)
      rw [faceIntegral_succ_of_mem _ _ h0 hint_lhs, faceIntegral_succ_of_mem a b h0 hint_rhs]
      have hinner : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
          faceIntegral (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) r'
            (fun t' ↦ (∏ j ∈ r, φ' j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t₀ t' j)) *
              f (fun j ↦ φ j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t₀ t' j))) =
          faceIntegral (fun j ↦ a j.succ) (fun j ↦ b j.succ) r'
            (fun u' ↦ f (Fin.cons (φ 0 t₀) u')) * φ' 0 t₀ := by
        intro t₀ ht₀
        have hrew : ∀ t' : Fin d → ℝ,
            (∏ j ∈ r, φ' j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t₀ t' j)) *
                f (fun j ↦ φ j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t₀ t' j)) =
              φ' 0 t₀ * ((∏ j ∈ r', φ' j.succ (t' j)) *
                f (Fin.cons (φ 0 t₀) (fun j ↦ φ j.succ (t' j)))) := by
          intro t'
          rw [← Finset.mul_prod_erase r
              (fun j ↦ φ' j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t₀ t' j)) h0,
            ← hprod_r' (Fin.cons t₀ t'), Fin.cons_zero, hcons_eq]
          simp only [Fin.cons_succ]; ring
        simp_rw [hrew]
        rw [faceIntegral_eq_setIntegral, MeasureTheory.integral_const_mul]
        have hf_slice : ContinuousOn (fun u' : Fin d → ℝ ↦ f (Fin.cons (φ 0 t₀) u'))
            (hyperrect (fun j ↦ a j.succ) (fun j ↦ b j.succ)) := by
          refine hf.comp (continuous_vecCons_right (φ 0 t₀)).continuousOn fun u' hu' ↦ ?_
          rw [mem_hyperrect_iff]
          exact fun j ↦ Fin.cases (hφ_mem 0 t₀ ht₀) (fun i ↦ (mem_hyperrect_iff.mp hu') i) j
        have hih := faceIntegral_comp_coord_eq r' (fun j ↦ hab j.succ)
          (fun j ↦ hφ_0 j.succ) (fun j ↦ hφ_1 j.succ) (fun j ↦ hφ_mem j.succ)
          (fun j ↦ hφ_deriv j.succ) (fun j ↦ hφ'_cont j.succ) hf_slice
        rw [faceIntegral_eq_setIntegral] at hih
        rw [hih, mul_comm]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner]
      let G : ℝ → ℝ := fun u₀ ↦
        faceIntegral (fun j ↦ a j.succ) (fun j ↦ b j.succ) r' (fun u' ↦ f (Fin.cons u₀ u'))
      have hG_cont : ContinuousOn G (Set.Icc (a 0) (b 0)) := by
        have hjoint : ContinuousOn
            (fun q : ℝ × (r' → ℝ) ↦
              f (Fin.cons q.1 (faceEmbed (fun j ↦ b j.succ) r' q.2)))
            (Set.Icc (a 0) (b 0) ×ˢ faceBox (fun j ↦ a j.succ) (fun j ↦ b j.succ) r') := by
          have hm : Continuous (fun q : ℝ × (r' → ℝ) ↦
              Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) q.1 (faceEmbed (fun j ↦ b j.succ) r' q.2)) :=
            continuous_vecCons.comp (continuous_fst.prodMk
              ((continuous_faceEmbed _ r').comp continuous_snd))
          refine hf.comp hm.continuousOn fun q hq ↦ ?_
          rw [mem_hyperrect_iff]
          exact fun j ↦ Fin.cases hq.1 (fun i ↦ (mem_hyperrect_iff.mp
            (faceEmbed_mem_hyperrect (fun k ↦ hab k.succ) hq.2)) i) j
        obtain ⟨C, hC⟩ := (isCompact_Icc.prod (faceBox_compact (fun j ↦ a j.succ)
          (fun j ↦ b j.succ) r')).exists_bound_of_continuousOn hjoint
        intro u₀ hu₀
        have hdom : Integrable (fun _ : r' → ℝ ↦ C)
            (volume.restrict (faceBox (fun j ↦ a j.succ) (fun j ↦ b j.succ) r')) :=
          integrableOn_const (hs := (faceBox_compact _ _ r').measure_lt_top.ne)
        have hG_eq : G = fun u₀ ↦ ∫ y' in faceBox (fun j ↦ a j.succ) (fun j ↦ b j.succ) r',
            f (Fin.cons u₀ (faceEmbed (fun j ↦ b j.succ) r' y')) := by
          ext u₀; exact faceIntegral_eq_setIntegral _ _ _ _
        rw [hG_eq]
        refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ hdom ?_
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_
          exact (hjoint.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y' hy' ↦ ⟨hu, hy'⟩).aestronglyMeasurable (faceBox_measurable _ _ r')
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_
          filter_upwards [ae_restrict_mem (faceBox_measurable _ _ r')] with y' hy'
          exact hC (u, y') ⟨hu, hy'⟩
        · filter_upwards [ae_restrict_mem (faceBox_measurable _ _ r')] with y' hy'
          exact (hjoint.comp (continuous_id.prodMk continuous_const).continuousOn
            fun u hu ↦ ⟨hu, hy'⟩) u₀ hu₀
      have hsub : (∫ t₀ in (0 : ℝ)..1, (G ∘ φ 0) t₀ * φ' 0 t₀) =
          ∫ u₀ in φ 0 0..φ 0 1, G u₀ := by
        refine intervalIntegral.integral_comp_mul_deriv' ?_ ?_ ?_
        · intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht; exact hφ_deriv 0 t ht
        · rw [Set.uIcc_of_le zero_le_one]; exact hφ'_cont 0
        · refine hG_cont.mono ?_
          rintro u ⟨t, ht, rfl⟩
          rw [Set.uIcc_of_le zero_le_one] at ht
          exact hφ_mem 0 t ht
      rw [hφ_0 0, hφ_1 0] at hsub
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        show (∫ t₀ in (0 : ℝ)..1, G (φ 0 t₀) * φ' 0 t₀) = ∫ u₀ in a 0..b 0, G u₀ from hsub,
        intervalIntegral.integral_of_le (hab 0), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    · rw [faceIntegral_succ_of_notMem _ _ h0, faceIntegral_succ_of_notMem a b h0]
      have hrew : ∀ t' : Fin d → ℝ,
          (∏ j ∈ r, φ' j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (1 : ℝ) t' j)) *
            f (fun j ↦ φ j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (1 : ℝ) t' j)) =
          (∏ j ∈ r', φ' j.succ (t' j)) *
            f (Fin.cons (b 0) (fun j ↦ φ j.succ (t' j))) := by
        intro t'
        have hp : ∏ j ∈ r, φ' j (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (1 : ℝ) t' j) =
            ∏ j ∈ r', φ' j.succ (t' j) := by
          rw [← Finset.erase_eq_of_notMem h0, ← hprod_r' (Fin.cons (1 : ℝ) t')]
          simp
        rw [hp, hcons_eq, hφ_1 0]
      simp_rw [hrew]
      have hf_slice : ContinuousOn (fun u' : Fin d → ℝ ↦ f (Fin.cons (b 0) u'))
          (hyperrect (fun j ↦ a j.succ) (fun j ↦ b j.succ)) := by
        refine hf.comp (continuous_vecCons_right (b 0)).continuousOn fun u' hu' ↦ ?_
        rw [mem_hyperrect_iff]
        exact fun j ↦ Fin.cases ⟨hab 0, le_rfl⟩ (fun i ↦ (mem_hyperrect_iff.mp hu') i) j
      exact faceIntegral_comp_coord_eq r' (fun j ↦ hab j.succ)
        (fun j ↦ hφ_0 j.succ) (fun j ↦ hφ_1 j.succ) (fun j ↦ hφ_mem j.succ)
        (fun j ↦ hφ_deriv j.succ) (fun j ↦ hφ'_cont j.succ) hf_slice

/-- **Exact invariance of Hardy–Krause variation under component-wise inverse CDF sampling**:
for any $h \in C^{1,\dots,1}(V)$ on $V = \prod_{j=0}^{d-1} [a_j, b_j]$ and any strictly increasing
$C^1$ coordinate maps $\phi_j : \mathbb{R} \to \mathbb{R}$ mapping $[0, 1]$ onto $[a_j, b_j]$
with $\phi'_j > 0$,
$$V_{\mathrm{HK}}(h \circ \Phi; [0, 1]^d) = V_{\mathrm{HK}}(h; V).$$ -/
theorem hardyKrauseVariation_comp_invCDF {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) {φ φ' : Fin d → ℝ → ℝ}
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    {h : (Fin d → ℝ) → ℝ} (hh : HasMixedPartialsOn a b h) :
    HasMixedPartialsOn (fun _ ↦ 0) (fun _ ↦ 1) (fun t ↦ h (fun j ↦ φ j (t j))) ∧
      hardyKrauseVariationUnitCube (fun t ↦ h (fun j ↦ φ j (t j))) =
        hardyKrauseVariation a b h := by
  obtain ⟨δ, hδ, hopen⟩ := hh.exists_open
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ j : Fin d, ∀ t ∈ Set.Ioo (-ε) (1 + ε),
      φ j t ∈ Set.Ioo (a j - δ) (b j + δ) := by
    have hcoord : ∀ j : Fin d, ∃ εj : ℝ, 0 < εj ∧ ∀ t ∈ Set.Ioo (-εj) (1 + εj),
        φ j t ∈ Set.Ioo (a j - δ) (b j + δ) := by
      intro j
      have h0_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), a j - δ < φ j t :=
        ((hφ_cont j).continuousAt.eventually (Ioi_mem_nhds (by rw [hφ_0 j]; linarith)))
      have h1_nhds : ∀ᶠ t in 𝓝 (1 : ℝ), φ j t < b j + δ :=
        ((hφ_cont j).continuousAt.eventually (Iio_mem_nhds (by rw [hφ_1 j]; linarith)))
      rw [Metric.eventually_nhds_iff] at h0_nhds h1_nhds
      obtain ⟨ε₀, hε₀, h0⟩ := h0_nhds
      obtain ⟨ε₁, hε₁, h1⟩ := h1_nhds
      refine ⟨min ε₀ ε₁ / 2, by positivity, fun t ht ↦ ?_⟩
      have hmin_pos : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
      have hlt0 : a j - δ < φ j (-(min ε₀ ε₁ / 2)) := by
        apply h0
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
        linarith [min_le_left ε₀ ε₁]
      have hlt1 : φ j (1 + min ε₀ ε₁ / 2) < b j + δ := by
        apply h1
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith [min_le_right ε₀ ε₁]
      exact ⟨lt_trans hlt0 (hφ_mono j ht.1), lt_trans (hφ_mono j ht.2) hlt1⟩
    choose εj hεj_pos hεj_mem using hcoord
    by_cases hd : (Finset.univ : Finset (Fin d)).Nonempty
    · let ε : ℝ := Finset.inf' Finset.univ hd εj
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff hd).mpr fun j _ ↦ hεj_pos j
      refine ⟨ε, hε_pos, fun j t ht ↦ hεj_mem j t ?_⟩
      have hle : ε ≤ εj j := Finset.inf'_le εj (Finset.mem_univ j)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine ⟨1, zero_lt_one, fun j ↦ absurd ⟨j, Finset.mem_univ j⟩ hd⟩
  obtain ⟨ε, hε_pos, hε_mem⟩ := hex_eps
  have hcomp := hasMixedPartialsOnOpen_comp_coord
    (u := fun _ : Fin d ↦ (0 : ℝ) - ε) (v := fun _ : Fin d ↦ (1 : ℝ) + ε)
    (a' := fun j ↦ a j - δ) (b' := fun j ↦ b j + δ)
    (fun j ↦ (hφ_cont j).continuousOn) (fun j ↦ (hφ'_cont j).continuousOn)
    (fun j t _ ↦ hφ_deriv j t)
    (fun j t ht ↦ by simpa only [zero_sub] using hε_mem j t (by simpa only [zero_sub] using ht))
    hopen
  refine ⟨HasMixedPartialsOn.of_open hε_pos hcomp.1, ?_⟩
  rw [hardyKrauseVariationUnitCube_eq, hardyKrauseVariation_eq_sum, hardyKrauseVariation_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcongr : faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) r
        (fun t ↦ |mixedPartial r (fun s ↦ h (fun j ↦ φ j (s j))) t|) =
      faceIntegral (fun _ ↦ 0) (fun _ ↦ 1) r
        (fun t ↦ (∏ j ∈ r, φ' j (t j)) * |mixedPartial r h (fun j ↦ φ j (t j))|) := by
    refine faceIntegral_congr (fun _ ↦ zero_le_one) fun t ht ↦ ?_
    have ht_open : t ∈ openHyperrect (fun _ : Fin d ↦ (0 : ℝ) - ε) (fun _ ↦ 1 + ε) :=
      hyperrect_subset_openHyperrect hε_pos ht
    rw [hcomp.2 r t ht_open, abs_mul, abs_of_nonneg]
    exact Finset.prod_nonneg fun j _ ↦ (hφ'_pos j (t j) ((mem_hyperrect_iff.mp ht) j)).le
  rw [hcongr]
  have hφ_mem_box : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ j t ∈ Set.Icc (a j) (b j) := fun j t ht ↦
    ⟨hφ_0 j ▸ (hφ_mono j).monotone ht.1, hφ_1 j ▸ (hφ_mono j).monotone ht.2⟩
  exact faceIntegral_comp_coord_eq r hab hφ_0 hφ_1 hφ_mem_box
    (fun j t _ ↦ hφ_deriv j t) (fun j ↦ (hφ'_cont j).continuousOn)
    ((hopen.continuousOn_mixedPartial r).mono (hyperrect_subset_openHyperrect hδ)).abs

/-- **Unconditional weighted Koksma–Hlawka inequality for product densities**
(Sec. III.A Eq. (276), `main.tex:276`): for a product density $p(\mathbf{u}) = \prod_j p_j(u_j)$ on
$V = \prod_j [a_j, b_j]$ with smooth strictly increasing inverse marginal CDFs $\phi_j$ and
transformed points $u_{k, j} = \phi_j(x_{k, j})$ from any sequence $\{\mathbf{x}_k\} \subset
[0, 1]^d$,
$$\left| \int_V \left(\prod_{j=0}^{d-1} p_j(u_j)\right) h(\mathbf{u})\, d\mathbf{u} - Q(K) \right|
  \le V_{\mathrm{HK}}(h; V) \cdot D^*(\{\mathbf{x}_k\}, K).$$
This eliminates the paper's ad-hoc assumption (`main.tex:289`) on the transformed sequence:
$V_{\mathrm{HK}}(h \circ \Phi; [0, 1]^d) = V_{\mathrm{HK}}(h; V)$ holds identically. -/
theorem koksma_hlawka_weighted {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {h : (Fin d → ℝ) → ℝ} (hh : HasMixedPartialsOn a b h)
    {x : ℕ → Fin d → ℝ} {K : ℕ} (hK : K ≠ 0)
    (hx : ∀ k < K, x k ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :
    |(∫ u in hyperrect a b, (∏ j : Fin d, p j (u j)) * h u) -
        qmcQuadrature (fun k j ↦ φ j (x k j)) K h| ≤
      hardyKrauseVariation a b h * starDiscrepancy x K := by
  have hφ_mem : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ j t ∈ Set.Icc (a j) (b j) := fun j t ht ↦
    ⟨hφ_0 j ▸ (hφ_mono j).monotone ht.1, hφ_1 j ▸ (hφ_mono j).monotone ht.2⟩
  have hint := integral_product_density_eq_unitCube hab hp_cont hφ_0 hφ_1 hφ_mem
    (fun j t _ ↦ hφ_deriv j t) (fun j ↦ (hφ'_cont j).continuousOn) hinv hh.continuousOn
  have hvar := hardyKrauseVariation_comp_invCDF hab hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hh
  rw [hint, ← hvar.2]
  exact koksma_hlawka_unitCube hK hx hvar.1

/-- **Non-asymptotic Halton QMC quadrature error bound** (Sec. III.A Eq. (293),
`main.tex:293`): for pairwise coprime bases $b_0, \dots, b_{d-1} \ge 2$ and every $K \ge 2$,
$$|I - Q(K)| \le V_{\mathrm{HK}}(h; V) \cdot C_{\mathrm{Halton}}(b) \cdot \frac{(\log K)^d}{K}.$$ -/
theorem qmc_halton_error_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {h : (Fin d → ℝ) → ℝ} (hh : HasMixedPartialsOn a b h)
    {bases : Fin d → ℕ} (hbases : ∀ j, 2 ≤ bases j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (bases i) (bases j))
    {K : ℕ} (hK : 2 ≤ K) :
    |(∫ u in hyperrect a b, (∏ j : Fin d, p j (u j)) * h u) -
        qmcQuadrature (fun k j ↦ φ j (haltonPoint bases k j)) K h| ≤
      (hardyKrauseVariation a b h * haltonDiscrepancyConst bases) *
        ((Real.log (K : ℝ)) ^ d / (K : ℝ)) := by
  have hx : ∀ k < K, haltonPoint bases k ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1) :=
    fun k _ ↦ haltonPoint_mem_unitCube hbases k
  have hkh := koksma_hlawka_weighted hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hh (by omega : K ≠ 0) hx
  have hdisc := halton_starDiscrepancy_le_const_mul_log_pow_div hbases hcop hK
  calc
    |(∫ u in hyperrect a b, (∏ j : Fin d, p j (u j)) * h u) -
        qmcQuadrature (fun k j ↦ φ j (haltonPoint bases k j)) K h|
        ≤ hardyKrauseVariation a b h * starDiscrepancy (haltonPoint bases) K := hkh
    _ ≤ hardyKrauseVariation a b h *
          (haltonDiscrepancyConst bases * ((Real.log (K : ℝ)) ^ d / (K : ℝ))) :=
        mul_le_mul_of_nonneg_left hdisc (hardyKrauseVariation_nonneg a b h)
    _ = (hardyKrauseVariation a b h * haltonDiscrepancyConst bases) *
          ((Real.log (K : ℝ)) ^ d / (K : ℝ)) := by ring

/-- **Asymptotic $\mathcal{O}((\log K)^d / K)$ convergence of Halton QMC quadrature**
(Sec. III.A Eq. (293), `main.tex:293`). -/
theorem qmc_halton_error_isBigO {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {h : (Fin d → ℝ) → ℝ} (hh : HasMixedPartialsOn a b h)
    {bases : Fin d → ℕ} (hbases : ∀ j, 2 ≤ bases j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (bases i) (bases j)) :
    (fun K : ℕ ↦
      (∫ u in hyperrect a b, (∏ j : Fin d, p j (u j)) * h u) -
        qmcQuadrature (fun k j ↦ φ j (haltonPoint bases k j)) K h) =O[atTop]
      fun K : ℕ ↦ (Real.log (K : ℝ)) ^ d / (K : ℝ) := by
  refine Asymptotics.IsBigO.of_bound
    (hardyKrauseVariation a b h * haltonDiscrepancyConst bases) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with K hK
  have hlog_nn : 0 ≤ Real.log (K : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hterm_nn : 0 ≤ (Real.log (K : ℝ)) ^ d / (K : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hterm_nn]
  exact qmc_halton_error_le hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hh hbases hcop hK

/-! ### Formalization Notes: counterexamples to literal Sec. III.A Eqs. (281)–(282) -/

/-- **Counterexample to literal Eq. (281) (`main.tex:281, 284`) anchoring $V_r$ at $\mathbf{1}$**:
for $d = 2$, $V = [2, 3]^2$, uniform density $p \equiv 1$ on $V$, and $h(x_0, x_1) = x_0$:
1. The literal faces $V_r^{\mathrm{lit}} = \{x \in V \mid \forall j \notin r, x_j = 1\}$ are empty
   for $r = \{0\}$ and $r = \{1\}$ (since $1 \notin [2, 3]$), while
   $\partial_0 \partial_1 h \equiv 0$ on $V_{\{0,1\}} = V$, so the literal Eq. (281) formula
   evaluates to $0$.
2. Yet for $K = 1$ with $\mathbf{u}_0 = (2, 2) \in V$, $|I - Q(1)| = |5/2 - 2| = 1/2 > 0$,
   violating $|I - Q(1)| \le V_{\mathrm{HK}}^{\mathrm{lit}}(h) \cdot D^*$.
Anchoring $V_r$ at the upper corner $\mathbf{b} = (3, 3)$ yields $V_{\mathrm{HK}}(h; V) = 1$. -/
theorem hardyKrause_anchor_one_counterexample :
    let a : Fin 2 → ℝ := fun _ ↦ 2
    let b : Fin 2 → ℝ := fun _ ↦ 3
    let h : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    ({x ∈ hyperrect a b | x 1 = 1} = ∅) ∧
    ({x ∈ hyperrect a b | x 0 = 1} = ∅) ∧
    (∀ x : Fin 2 → ℝ, mixedPartial Finset.univ h x = 0) ∧
    |(∫ x in hyperrect a b, h x) - qmcQuadrature (fun _ _ ↦ (2 : ℝ)) 1 h| = 1 / 2 ∧
    hardyKrauseVariation a b h = 1 := by
  intro a b h
  have h1 : {x ∈ hyperrect a b | x 1 = 1} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx h1x
    have := ((mem_hyperrect_iff.mp hx) 1).1
    simp only [a] at this; linarith
  have h2 : {x ∈ hyperrect a b | x 0 = 1} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx h0x
    have := ((mem_hyperrect_iff.mp hx) 0).1
    simp only [a] at this; linarith
  have h3 : ∀ x : Fin 2 → ℝ, mixedPartial Finset.univ h x = 0 := by
    intro x
    have h0mem : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
    have hpre : (Finset.univ : Finset (Fin 2)).preimage Fin.succ (Fin.succ_injective 1).injOn =
        Finset.univ := by ext j; fin_cases j; simp
    rw [mixedPartial_succ_of_mem h0mem, hpre]
    have hder : (fun x' : Fin 1 → ℝ ↦ deriv (fun t : ℝ ↦ h (Fin.cons t x')) (x 0)) =
        fun _ ↦ 1 := by ext x'; simp [h]
    rw [hder]
    exact mixedPartial_const (Finset.univ_nonempty (α := Fin 1)) 1 _
  have hint : ∫ x in hyperrect a b, h x = 5 / 2 := by
    have hcont : ContinuousOn h (hyperrect a b) := (continuous_apply 0).continuousOn
    rw [setIntegral_hyperrect_succ_of_cont a b hcont]
    have hinner : ∀ t : ℝ, ∫ x' in hyperrect (fun j : Fin 1 ↦ a j.succ) (fun j ↦ b j.succ),
        h (Fin.cons t x') = t := by
      intro t
      simp only [h, Fin.cons_zero, MeasureTheory.setIntegral_const, smul_eq_mul]
      rw [volume_real_hyperrect (fun _ : Fin 1 ↦ by norm_num), hyperrectVolume_eq_prod]
      simp only [a, b, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      ring
    simp_rw [hinner]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    have hftc : ∫ t in (2 : ℝ)..3, t = (3 : ℝ) ^ 2 / 2 - (2 : ℝ) ^ 2 / 2 := by
      have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) 3,
          HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        simpa [pow_one] using this
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 2 3)
    rw [hftc]; norm_num
  have h4 : |(∫ x in hyperrect a b, h x) - qmcQuadrature (fun _ _ ↦ (2 : ℝ)) 1 h| = 1 / 2 := by
    rw [hint, qmcQuadrature]
    simp only [h, Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one, one_mul]
    norm_num
  have h5 : hardyKrauseVariation a b h = 1 := by
    have hfilt : Finset.univ.filter (fun r : Finset (Fin 2) ↦ r.Nonempty) =
        {{(0 : Fin 2)}, {(1 : Fin 2)}, Finset.univ} := by
      decide
    rw [hardyKrauseVariation_eq_sum, hfilt, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h_01 : faceIntegral a b Finset.univ (fun x ↦ |mixedPartial Finset.univ h x|) = 0 := by
      simp_rw [h3, abs_zero, faceIntegral_eq_setIntegral]; simp
    have h_1 : faceIntegral a b {(1 : Fin 2)} (fun x ↦ |mixedPartial {(1 : Fin 2)} h x|) = 0 := by
      have hmp1 : ∀ x : Fin 2 → ℝ, mixedPartial {(1 : Fin 2)} h x = 0 := by
        intro x
        have h0not : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
        have hpre : ({1} : Finset (Fin 2)).preimage Fin.succ (Fin.succ_injective 1).injOn =
            {0} := by ext j; fin_cases j; simp [Finset.mem_preimage]
        rw [mixedPartial_succ_of_notMem h0not, hpre]
        have hconst : (fun x' : Fin 1 → ℝ ↦ h (Fin.cons (x 0) x')) = fun _ ↦ x 0 := by
          ext; simp [h]
        rw [hconst]
        exact mixedPartial_const (Finset.singleton_nonempty 0) (x 0) _
      simp_rw [hmp1, abs_zero, faceIntegral_eq_setIntegral]; simp
    have h_0 : faceIntegral a b {(0 : Fin 2)} (fun x ↦ |mixedPartial {(0 : Fin 2)} h x|) = 1 := by
      have h0mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
      have hpre : ({0} : Finset (Fin 2)).preimage Fin.succ (Fin.succ_injective 1).injOn =
          ∅ := by ext j; fin_cases j; simp [Finset.mem_preimage]
      have hmp0 : ∀ x : Fin 2 → ℝ, mixedPartial {(0 : Fin 2)} h x = 1 := by
        intro x
        rw [mixedPartial_succ_of_mem h0mem, hpre, mixedPartial_empty]
        simp [h]
      simp_rw [hmp0, abs_one]
      rw [faceIntegral_succ_of_mem a b h0mem
        (integrableOn_const (hs := (faceBox_compact a b {0}).measure_lt_top.ne))]
      simp_rw [hpre, faceIntegral_empty]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by norm_num : (2 : ℝ) ≤ 3)]
      norm_num
    rw [h_0, h_1, h_01]
    ring
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Counterexample to literal Eq. (282) (`main.tex:282, 287`) using Lebesgue measure
$\mathrm{Vol}(J')$**: on $V = [0, 2]$ ($d = 1$) with uniform probability density $p \equiv 1/2$ and
$\mathrm{CDF}_p^{-1}(t) = 2 t$, taking $t = 1$ gives $J' = [0, 2]$ with $\mathrm{Vol}(J') = 2$, so
for every $K \ge 1$ and EVERY sequence $u : \mathbb{N} \to \mathbb{R}$,
$$\sup_{t \in [0, 1]} \left| \frac{1}{K} \#\{k < K : u_k \le 2 t\} - \mathrm{Vol}([0, 2 t]) \right|
  \ge 1,$$
which can never be $\mathcal{O}(\log K / K)$. Measuring $J'$ by $\mu_p(J') = \mathrm{Vol}([0, t])$
restores $D^* = \mathcal{O}(\log K / K)$. -/
theorem starDiscrepancy_lebesgue_counterexample (u : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (1 : ℝ) ≤ |(((Finset.range K).filter (fun k ↦ u k ≤ 2 * (1 : ℝ))).card : ℝ) / (K : ℝ) -
      volume.real (Set.Icc (0 : ℝ) (2 * (1 : ℝ)))| := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hvol : volume.real (Set.Icc (0 : ℝ) (2 * (1 : ℝ))) = 2 := by
    rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hcard : (((Finset.range K).filter (fun k ↦ u k ≤ 2 * (1 : ℝ))).card : ℝ) / (K : ℝ) ≤ 1 := by
    rw [div_le_one hKpos]
    have hle : ((Finset.range K).filter (fun k ↦ u k ≤ 2 * (1 : ℝ))).card ≤ K :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hle
  rw [hvol, abs_of_nonpos (by linarith)]
  linarith

end

end Papers.arxiv_2509_14451
