module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.NegEnergyFourier
public import Papers.arxiv_2507_11387.Counterexamples

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Leave-Diagonal-Out U-Statistic Unbiased Gradients for `-n < α < 0`

Formalization of the Section 7.1.3 leave-diagonal-out U-statistic unbiased-gradient repair for
negative-order energy and Fourier divergences (`empNegEnergyUStatQuadForm`) with a non-degenerate
1D Gaussian witness (`arXiv:2507.11387v1`), under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_2507_11387

private lemma derivWithin_eqOn_nhds {f g : ℝ → ℝ} {I s : Set ℝ} {θ : ℝ} (hs : s ∈ 𝓝[I] θ)
    (hθ : θ ∈ s) (h : ∀ t ∈ s, f t = g t) : derivWithin f I θ = derivWithin g I θ :=
  Filter.EventuallyEq.derivWithin_eq (eventually_of_mem hs h) (h θ hθ)
private lemma energySign_neg {β : ℝ} (hβ : 0 < β) : energySign (-β) = -1 := by
  rw [energySign_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (neg_lt_zero.mpr hβ))]
private lemma euclid1_norm_sub_eq (u y : EuclidVec 1) : ‖u - y‖ = |u 0 - y 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq]; simp
private lemma stdGaussian1_coord_eq :
    (stdGaussianProb 1 : Measure (EuclidVec 1)).map (fun x ↦ x 0) = gaussianReal 0 1 := by
  rw [stdGaussianProb_toMeasure, ← multivariateGaussian_zero_one]
  simpa using (measurePreserving_eval_multivariateGaussian (ι := Fin 1) (μ := 0) .one
    (i := 0)).map_eq
private lemma gaussianShiftFamily_coord_eq (t : ℝ) :
    (gaussianShiftFamily t : Measure (EuclidVec 1)).map (fun x ↦ x 0) = gaussianReal t 1 := by
  have hm : Measurable (fun x : EuclidVec 1 ↦ x 0) := (PiLp.continuous_apply 2 _ 0).measurable
  rw [gaussianShiftFamily_def, probMap_toMeasure, Measure.map_map hm (by fun_prop),
    show (fun x : EuclidVec 1 ↦ x 0) ∘ (id + fun _ ↦ t • EuclideanSpace.single 0 1) =
      (· + t) ∘ (fun x ↦ x 0) by ext; simp, ← Measure.map_map (by fun_prop) hm,
    stdGaussian1_coord_eq]; simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) t
private lemma integral_euclid1_coord_eq {α m : ℝ} {v : ℝ≥0} {η : ProbMeasure 1}
    (hmap : (η : Measure (EuclidVec 1)).map (fun y ↦ y 0) = gaussianReal m v) (u : EuclidVec 1) :
    ∫ y, ‖u - y‖ ^ α ∂(η : Measure _) = ∫ z, |u 0 - z| ^ α ∂(gaussianReal m v) := by
  simp_rw [euclid1_norm_sub_eq]; rw [← hmap]; exact (integral_map (PiLp.continuous_apply 2
    (fun _ ↦ ℝ) 0).aemeasurable ((continuous_const.sub continuous_id).abs.measurable.pow_const
    α).aestronglyMeasurable).symm
private lemma integral_euclid1_pdf_of_coord_eq {α m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {η : ProbMeasure 1}
    (hmap : (η : Measure (EuclidVec 1)).map (fun y ↦ y 0) = gaussianReal m v) (u : EuclidVec 1) :
    ∫ y, ‖u - y‖ ^ α ∂(η : Measure _) = ∫ z, |u 0 - z| ^ α * gaussianPDFReal m v z := by
  rw [integral_euclid1_coord_eq hmap u, integral_gaussianReal_eq_integral_smul hv]
  simp_rw [smul_eq_mul, mul_comm]
private lemma energyCrossIntegral_gaussianShift_self (α t : ℝ) :
    energyCrossIntegral α (gaussianShiftFamily t) (gaussianShiftFamily t) =
      energyCrossIntegral α (stdGaussianProb 1) (stdGaussianProb 1) := by
  rw [energyCrossIntegral_def, energyCrossIntegral_def, gaussianShiftFamily_def,
    probMap_toMeasure, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  exact (integral_map (by fun_prop) ((continuous_norm.comp (continuous_fst.sub
    continuous_snd)).measurable.pow_const α).aestronglyMeasurable).trans
    (integral_congr_ae (.of_forall fun _ ↦ by simp))

/-- Leave-diagonal-out U-statistic empirical estimator for `rawEnergyQuadForm (-β)`. -/
def empNegEnergyUStatQuadForm {n N : ℕ} (β : ℝ) (x : Fin N → EuclidVec n) (ν : ProbMeasure n) :
    ℝ := (-1) * (2 * (N : ℝ)⁻¹ * ∑ i : Fin N, energyCrossIntegral (-β) (probDirac (x i)) ν -
  ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    (if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-β)) - energyCrossIntegral (-β) ν ν)

/-- Definitional unfolding of `empNegEnergyUStatQuadForm`. -/
theorem empNegEnergyUStatQuadForm_def {n N : ℕ} (β : ℝ) (x : Fin N → EuclidVec n)
    (ν : ProbMeasure n) : empNegEnergyUStatQuadForm β x ν = (-1) * (2 * (N : ℝ)⁻¹ *
      ∑ i : Fin N, energyCrossIntegral (-β) (probDirac (x i)) ν - ((N : ℝ) * ((N : ℝ) - 1))⁻¹ *
      ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-β)) -
      energyCrossIntegral (-β) ν ν) := by rfl

private lemma energyCrossIntegral_probDirac_left_any {n : ℕ} (α : ℝ) (u : EuclidVec n)
    (η : ProbMeasure n) :
    energyCrossIntegral α (probDirac u) η = ∫ y, ‖u - y‖ ^ α ∂(η : Measure (EuclidVec n)) := by
  rw [energyCrossIntegral_def, probDirac_toMeasure, Measure.dirac_prod]
  exact integral_map measurable_prodMk_left.aemeasurable ((continuous_norm.comp
    (continuous_fst.sub continuous_snd)).measurable.pow_const α).aestronglyMeasurable
private lemma measure_pi_map_pair_eq_prod {n N : ℕ} (μ : ProbMeasure n) {i j : Fin N}
    (hij : i ≠ j) : (Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))).map
      (fun x ↦ (x i, x j)) = (μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n)) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  let g : Fin N → Set (EuclidVec n) := fun k ↦ if k = i then s else if k = j then t else univ
  have hpre : (fun x : Fin N → EuclidVec n ↦ (x i, x j)) ⁻¹' (s ×ˢ t) = Set.pi univ g := by
    ext x; simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_true_left, g]
    refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun h ↦ ⟨by simpa using h i, by simpa [hij.symm] using h j⟩⟩
    split_ifs with k1 k2 <;> [rwa [k1]; rwa [k2]; trivial]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (μ : Measure _) (g k) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [g, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht),
    hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr
      ⟨hij.symm, Finset.mem_univ j⟩), hrest, mul_one]; simp [g, hij.symm]
private lemma integrable_energyCrossIntegral_probDirac_neg {n : ℕ} [NeZero n] {β : ℝ}
    (hβ0 : 0 < β) (hβn : β < n) {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    Integrable (fun u : EuclidVec n ↦ energyCrossIntegral (-β) (probDirac u) ν) (μ : Measure _) ∧
      ∫ u, energyCrossIntegral (-β) (probDirac u) ν ∂(μ : Measure _) =
        energyCrossIntegral (-β) μ ν := by
  have hint := integrable_norm_sub_rpow_neg hβ0 hβn hμ hν
  have heq : (fun u ↦ energyCrossIntegral (-β) (probDirac u) ν) = fun u ↦ ∫ y, ‖u - y‖ ^ (-β)
      ∂(ν : Measure _) := funext fun u ↦ energyCrossIntegral_probDirac_left_any (-β) u ν
  exact ⟨heq ▸ hint.integral_prod_left,
    by rw [heq, ← integral_prod _ hint, energyCrossIntegral_def]⟩

/-- `empNegEnergyUStatQuadForm β` is unbiased for `rawEnergyQuadForm (-β)` (`N ≥ 2`). -/
theorem empNegEnergyUStatQuadForm_expectation {n N : ℕ} [NeZero n] (hN : 2 ≤ N) {β : ℝ}
    (hβ0 : 0 < β) (hβn : β < n) {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    ∫ x : Fin N → EuclidVec n, empNegEnergyUStatQuadForm β x ν
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) = rawEnergyQuadForm (-β) μ ν := by
  let μs : Fin N → Measure (EuclidVec n) := fun _ ↦ (μ : Measure _); let Ppi := Measure.pi μs
  obtain ⟨hci, hceq⟩ := integrable_energyCrossIntegral_probDirac_neg hβ0 hβn hμ hν
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  let S₁ : (Fin N → EuclidVec n) → ℝ := fun x ↦ ∑ i, energyCrossIntegral (-β) (probDirac (x i)) ν
  let S₂ : (Fin N → EuclidVec n) → ℝ := fun x ↦ ∑ i, ∑ j, if i = j then 0 else ‖x i - x j‖ ^ (-β)
  have hS₁ : Integrable S₁ Ppi ∧ ∫ x, S₁ x ∂Ppi = N * energyCrossIntegral (-β) μ ν :=
    ⟨integrable_finsetSum _ fun _ _ ↦ integrable_comp_eval (μ := μs) hci, by
      rw [integral_finsetSum _ fun _ _ ↦ integrable_comp_eval (μ := μs) hci]
      simp [(integral_comp_eval (μ := μs) hci.aestronglyMeasurable).trans hceq]⟩
  have hdiag (i j : Fin N) : Integrable (fun x : Fin N → EuclidVec n ↦
      if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-β)) Ppi ∧ ∫ x : Fin N → EuclidVec n,
      (if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-β)) ∂Ppi =
      if i = j then (0 : ℝ) else energyCrossIntegral (-β) μ μ := by
    by_cases hij : i = j
    · simp [hij]
    · have hm : Measurable (fun x : Fin N → EuclidVec n ↦ (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      have hmeas : AEStronglyMeasurable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ (-β))
          (Ppi.map fun x ↦ (x i, x j)) :=
        ((continuous_norm.comp continuous_sub).measurable.pow_const (-β)).aestronglyMeasurable
      simpa [hij] using ⟨(integrable_map_measure hmeas hm.aemeasurable).mp
        (measure_pi_map_pair_eq_prod μ hij ▸ integrable_norm_sub_rpow_neg hβ0 hβn hμ hμ), by
        rw [energyCrossIntegral_def, ← measure_pi_map_pair_eq_prod μ hij,
          integral_map hm.aemeasurable hmeas]⟩
  have hS₂ : Integrable S₂ Ppi ∧
      ∫ x, S₂ x ∂Ppi = N * ((N : ℝ) - 1) * energyCrossIntegral (-β) μ μ :=
    ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hdiag i j).1, by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hdiag i j).1]
      simp_rw [integral_finsetSum _ fun j _ ↦ (hdiag _ j).1, (hdiag _ _).2]
      have hrow (i : Fin N) : (∑ j : Fin N, if i = j then (0 : ℝ) else
          energyCrossIntegral (-β) μ μ) = ((N : ℝ) - 1) * energyCrossIntegral (-β) μ μ := by
        simp [eq_comm (a := i), Finset.sum_ite, Finset.filter_ne',
          Nat.cast_sub (by omega : 1 ≤ N)]
      simp [hrow, mul_assoc]⟩
  have hA := hS₁.1.const_mul (2 * (N : ℝ)⁻¹); have hB := hS₂.1.const_mul ((N : ℝ) * ((N : ℝ) - 1))⁻¹
  have hAB : Integrable (fun x ↦ 2 * (N : ℝ)⁻¹ * S₁ x - ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * S₂ x)
      Ppi := hA.sub hB
  change ∫ x, (-1) * ((2 * (N : ℝ)⁻¹ * S₁ x - ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * S₂ x) -
    energyCrossIntegral (-β) ν ν) ∂Ppi = _
  rw [integral_const_mul, integral_sub hAB (integrable_const _), integral_sub hA hB,
    integral_const_mul, integral_const_mul, hS₁.2, hS₂.2, integral_const, probReal_univ, one_smul,
    rawEnergyQuadForm_def, energySign_neg hβ0]; field_simp

private lemma hasDerivWithinAt_integral_of_dominated_loc_of_deriv_le {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {F F' : ℝ → α → ℝ} {bound : α → ℝ} {I s : Set ℝ}
    {θ : ℝ} (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hF_meas : ∀ᶠ t in 𝓝[I] θ, AEStronglyMeasurable (F t) μ) (hF_int : Integrable (F θ) μ)
    (hF'_meas : AEStronglyMeasurable (F' θ) μ) (h_bound : ∀ᵐ a ∂μ, ∀ t ∈ s, ‖F' t a‖ ≤ bound a)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ t ∈ s, HasDerivWithinAt (F · a) (F' t a) s t) :
    Integrable (F' θ) μ ∧ HasDerivWithinAt (fun t ↦ ∫ a, F t a ∂μ) (∫ a, F' θ a ∂μ) I θ := by
  have hlip : ∀ᵐ a ∂μ, LipschitzOnWith (nnabs (bound a)) (fun t ↦ F t a) s :=
    (h_diff.and h_bound).mono fun a ⟨had, hab⟩ ↦
      hs_conv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le had fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnabs]; exact (hab t ht).trans (le_abs_self _)
  have hs_diff : s ∈ 𝓝[I \ {θ}] θ := nhdsWithin_mono θ sdiff_subset hs_mem
  have hF_int_diff : ∀ᶠ t in 𝓝[I \ {θ}] θ, Integrable (F t) μ :=
    nhdsWithin_mono θ sdiff_subset <| by
      filter_upwards [hs_mem, hF_meas] with t hts htm
      refine (hF_int.add ((bound_int.norm.const_mul (dist t θ)).mono'
        (htm.sub hF_int.aestronglyMeasurable) (hlip.mono fun a ha ↦ ?_))).congr
        (.of_forall fun _ ↦ by simp)
      simpa [Real.dist_eq, coe_nnabs, mul_comm |bound a|] using
        lipschitzOnWith_iff_dist_le_mul.mp ha t hts θ hθs
  refine ⟨bound_int.mono' hF'_meas (h_bound.mono fun a ha ↦ ha θ hθs), ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun t a ↦ slope (F · a) θ t)
    (fun a ↦ |bound a|) (hF_int_diff.mono fun t ht ↦ ((ht.sub hF_int).div_const
      (t - θ)).aestronglyMeasurable.congr (.of_forall fun a ↦ by simp [slope_def_field]))
    (by filter_upwards [hs_diff, self_mem_nhdsWithin] with t hts ht_d; filter_upwards [hlip]
          with a ha; have hd := lipschitzOnWith_iff_dist_le_mul.mp ha t hts θ hθs
        rw [Real.dist_eq, Real.dist_eq, coe_nnabs] at hd; rwa [slope_def_field, norm_div,
          norm_eq_abs, norm_eq_abs, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht_d.2))])
    bound_int.norm (h_diff.mono fun a ha ↦ ((hasDerivWithinAt_iff_tendsto_slope).mp
      (ha θ hθs)).mono_left (nhdsWithin_le_iff.mpr (mem_of_superset
      (inter_mem hs_diff self_mem_nhdsWithin) fun _ h ↦ ⟨h.1, h.2.2⟩)))).congr'
    (hF_int_diff.mono fun t ht ↦ by simp_rw [slope_def_field, integral_div, integral_sub ht hF_int])
private lemma integral_derivWithin_empQuad_eq {n N M : ℕ} [NeZero M] {α a c : ℝ}
    {μ : ProbMeasure n} {ν : ℝ → ProbMeasure n} {F' : ℝ → EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hθs : θ ∈ s) (hF_diff : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_int : Integrable (F' θ) (μ : Measure _)) (hcross_deriv : HasDerivWithinAt
      (fun t ↦ energyCrossIntegral α μ (ν t)) (∫ u, F' θ u ∂(μ : Measure _)) I θ)
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ)
    (idx : Fin M → Fin N) (φ : Fin M → EuclidVec n → EuclidVec n) (hφm : ∀ k, Measurable (φ k))
    (hφ : ∀ k, MeasurePreserving (φ k) (μ : Measure _) (μ : Measure _))
    (diag : (Fin N → EuclidVec n) → ℝ) (f_x : (Fin N → EuclidVec n) → ℝ → ℝ) (f_μ : ℝ → ℝ)
    (hf_x : ∀ x : Fin N → EuclidVec n, ∀ t ∈ s, f_x x t = a * (2 * ((M : ℝ)⁻¹ * ∑ k : Fin M,
      energyCrossIntegral α (probDirac (φ k (x (idx k)))) (ν t)) - diag x -
      energyCrossIntegral α (ν t) (ν t))) (hf_μ : ∀ t ∈ s, f_μ t = a * (2 *
      energyCrossIntegral α μ (ν t) - c - energyCrossIntegral α (ν t) (ν t))) :
    ∫ x : Fin N → EuclidVec n, derivWithin (f_x x) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) = derivWithin f_μ I θ := by
  by_cases hu : UniqueDiffWithinAt ℝ I θ
  · let μs : Fin N → Measure (EuclidVec n) := fun _ ↦ (μ : Measure _); let Ppi := Measure.pi μs
    let dself := derivWithin (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ
    have hq {f : ℝ → ℝ} {df k : ℝ} (hf : HasDerivWithinAt f df I θ) : HasDerivWithinAt
        (fun t ↦ a * (2 * f t - k - energyCrossIntegral α (ν t) (ν t))) (a * (2 * df - dself))
        I θ := (((hf.const_mul 2).sub (hasDerivWithinAt_const θ I k)).sub
      hself_diff.hasDerivWithinAt).const_mul a |>.congr_deriv (by ring)
    have hae_x : ∀ᵐ x ∂Ppi, derivWithin (f_x x) I θ =
        a * (2 * ((M : ℝ)⁻¹ * ∑ k : Fin M, F' θ (φ k (x (idx k)))) - dself) := by
      filter_upwards [ae_all_iff.mpr fun k ↦ (measurePreserving_eval μs (idx
        k)).quasiMeasurePreserving.ae ((hφ k).quasiMeasurePreserving.ae hF_diff)] with x hx
      rw [derivWithin_eqOn_nhds hs_mem hθs (hf_x x), (hq (by simpa using (HasDerivWithinAt.fun_sum
        fun k _ ↦ (hx k θ hθs).mono_of_mem_nhdsWithin hs_mem).const_mul (M : ℝ)⁻¹)).derivWithin hu]
    have hF'_φ (k : Fin M) : Integrable (fun u ↦ F' θ (φ k u)) (μ : Measure _) :=
      (integrable_map_measure ((hφ k).map_eq.symm ▸ hF'_int.aestronglyMeasurable)
        (hφm k).aemeasurable).mp ((hφ k).map_eq.symm ▸ hF'_int)
    have hint_k (k : Fin M) : Integrable (fun x ↦ F' θ (φ k (x (idx k)))) Ppi :=
      integrable_comp_eval (μ := μs) (i := idx k) (hF'_φ k)
    have hmean_sum : ∫ x, (M : ℝ)⁻¹ * ∑ k : Fin M, F' θ (φ k (x (idx k))) ∂Ppi =
        ∫ u, F' θ u ∂(μ : Measure _) := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k,
        Finset.sum_congr rfl fun k _ ↦ (integral_comp_eval (μ := μs) (i := idx k)
          (hF'_φ k).aestronglyMeasurable).trans ((integral_map (hφm k).aemeasurable
          ((hφ k).map_eq.symm ▸ hF'_int.aestronglyMeasurable)).symm.trans
          (congrArg (∫ u, F' θ u ∂·) (hφ k).map_eq)),
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne M)), one_mul]
    rw [integral_congr_ae hae_x, derivWithin_eqOn_nhds hs_mem hθs hf_μ,
      (hq hcross_deriv).derivWithin hu, integral_const_mul, integral_sub
      (((integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul _).const_mul 2)
      (integrable_const dself), integral_const_mul, hmean_sum, integral_const, probReal_univ,
      one_smul]
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]

/-- Unbiased gradient theorem for `empNegEnergyUStatQuadForm β` (`0 < β < n`, `N ≥ 2`). -/
theorem empNegEnergyUStatQuadForm_unbiasedGradient {n N : ℕ} [NeZero n] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 < β) (hβn : β < n) {μ : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ) {ν : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hν : ∀ t ∈ s, HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) (ν t))
    (hF_diff : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, HasDerivWithinAt
      (fun r ↦ energyCrossIntegral (-β) (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure _))
    (h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral (-β) (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ empNegEnergyUStatQuadForm β x (ν t)) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ rawEnergyQuadForm (-β) μ (ν t)) I θ := by
  have : NeZero N := ⟨by omega⟩
  have hF_meas : ∀ᶠ t in 𝓝[I] θ, AEStronglyMeasurable
      (fun u ↦ energyCrossIntegral (-β) (probDirac u) (ν t)) (μ : Measure _) :=
    eventually_of_mem hs_mem fun t _ ↦ (funext fun u ↦
      energyCrossIntegral_probDirac_left_any (-β) u (ν t)) ▸ ((continuous_fst.sub
      continuous_snd).norm.measurable.pow_const (-β)).stronglyMeasurable.integral_prod_right'
      |>.aestronglyMeasurable
  obtain ⟨hF_int, _⟩ := integrable_energyCrossIntegral_probDirac_neg hβ0 hβn hμ (hν θ hθs)
  obtain ⟨hF'_int, hd⟩ := hasDerivWithinAt_integral_of_dominated_loc_of_deriv_le hs_mem hs_conv hθs
    hF_meas hF_int hF'_meas h_bound hbound_int hF_diff
  have hcross := hd.congr_of_eventuallyEq (eventually_of_mem hs_mem fun t ht ↦
      (integrable_energyCrossIntegral_probDirac_neg hβ0 hβn hμ (hν t ht)).2.symm)
    (integrable_energyCrossIntegral_probDirac_neg hβ0 hβn hμ (hν θ hθs)).2.symm
  exact integral_derivWithin_empQuad_eq (a := -1) (c := energyCrossIntegral (-β) μ μ)
    hs_mem hθs hF_diff hF'_int hcross hself_diff id (fun _ ↦ id) (fun _ ↦ measurable_id)
    (fun _ ↦ MeasurePreserving.id _) (fun x ↦ ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * ∑ i : Fin N,
      ∑ j : Fin N, if i = j then (0 : ℝ) else ‖x i - x j‖ ^ (-β))
    (fun x t ↦ empNegEnergyUStatQuadForm β x (ν t)) (fun t ↦ rawEnergyQuadForm (-β) μ (ν t))
    (fun x t _ ↦ by rw [empNegEnergyUStatQuadForm_def]; simp [mul_assoc])
    (fun t _ ↦ by rw [rawEnergyQuadForm_def, energySign_neg hβ0])

/-- Fourier version of `empNegEnergyUStatQuadForm_unbiasedGradient` (`0 < β < n`, `N ≥ 2`). -/
theorem empNegEnergyUStatQuadForm_unbiasedGradient_fourier {n N : ℕ} [NeZero n] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 < β) (hβn : β < n) {μ : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ) {ν : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hν : ∀ t ∈ s, HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) (ν t))
    (hF_diff : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, HasDerivWithinAt
      (fun r ↦ energyCrossIntegral (-β) (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure _))
    (h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral (-β) (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ empNegEnergyUStatQuadForm β x (ν t)) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      negEnergyFourierConst n β * derivWithin (fun t ↦ (fourierDiv ((n : ℝ) - β) μ (ν t)) ^ 2)
        I θ := by
  have heq (t : ℝ) (ht : t ∈ s) : rawEnergyQuadForm (-β) μ (ν t) =
      negEnergyFourierConst n β * (fourierDiv ((n : ℝ) - β) μ (ν t)) ^ 2 := by
    have hsq := congrArg (· ^ 2) (energyDiv_neg_eq_fourier hβ0 hβn hμ (hν t ht))
    rwa [energyDiv_sq, energySq_neg_eq_raw hβ0 hβn hμ (hν t ht), mul_pow,
      sq_sqrt (negEnergyFourierConst_pos hβ0 hβn).le] at hsq
  rw [empNegEnergyUStatQuadForm_unbiasedGradient hN hβ0 hβn hμ hs_mem hs_conv hθs hν hF_diff
    hF'_meas h_bound hbound_int hself_diff, derivWithin_eqOn_nhds hs_mem hθs heq,
    derivWithin_const_mul_field]

private lemma gaussianShiftFamily_hasDensityInLp (t : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasDensityInLp p (gaussianShiftFamily t) := by
  obtain ⟨f, hf_nn, hdens, hf_mem⟩ := hasDensityInLp_iff.mp (stdGaussianProb_hasDensityInLp 1 hp)
  let v : EuclidVec 1 := t • EuclideanSpace.single 0 1; let eAdd := MeasurableEquiv.addRight v
  have hsub : MeasurePreserving (fun y : EuclidVec 1 ↦ y - v) volume volume :=
    ⟨(continuous_sub_right v).measurable, map_sub_right_eq_self volume v⟩
  refine hasDensityInLp_iff.mpr ⟨fun y ↦ f (y - v), hsub.quasiMeasurePreserving.ae hf_nn, ?_,
    hf_mem.comp_measurePreserving hsub⟩
  rw [gaussianShiftFamily_def, probMap_toMeasure, hdens]
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hm {g : EuclidVec 1 → ℝ} (hg : MemLp g p volume) :
      AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg.aestronglyMeasurable.aemeasurable
  rw [show (id + fun _ : EuclidVec 1 ↦ v) = ⇑eAdd from rfl, lintegral_map hφ eAdd.measurable]
  refine ((lintegral_withDensity_eq_lintegral_mul₀ (hm hf_mem)
    (hφ.comp eAdd.measurable).aemeasurable).trans ?_).trans
    (lintegral_withDensity_eq_lintegral_mul₀
      (hm (hf_mem.comp_measurePreserving hsub)) hφ.aemeasurable).symm
  exact (lintegral_congr fun x ↦ by simp [Pi.mul_apply, eAdd]).trans ((⟨eAdd.measurable,
    map_add_right_eq_self volume v⟩ : MeasurePreserving eAdd volume volume).lintegral_comp_emb
    eAdd.measurableEmbedding _)
private lemma gaussianPDFReal_shift_le {r z : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    (1 + |z - r|) * gaussianPDFReal r 1 z ≤ (4 * Real.exp 1) * gaussianPDFReal 0 4 z := by
  have hsq : √(2 * Real.pi * ((4 : ℝ≥0) : ℝ)) = 2 * √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
    rw [← sqrt_sq zero_le_two, ← sqrt_mul (sq_nonneg 2)]; congr 1; norm_num; ring
  have hA : (1 + |z - r|) * Real.exp (-(z - r) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤
      2 * Real.exp (-(z - r) ^ 2 / 4) := by
    have h1 : 1 + |z - r| ≤ 2 * Real.exp ((z - r) ^ 2 / 4) := by
      nlinarith [sq_nonneg (|z - r| - 1), sq_abs (z - r), add_one_le_exp ((z - r) ^ 2 / 4)]
    exact (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq
      (by
        rw [mul_assoc, ← exp_add]; congr 1
        simp only [Real.exp_eq_exp, NNReal.coe_one, mul_one]; ring)
  have hB : Real.exp (-(z - r) ^ 2 / 4) ≤ Real.exp 1 *
      Real.exp (-(z - 0) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ))) := (exp_le_exp.mpr (by
    simp only [sub_zero, NNReal.coe_ofNat]
    nlinarith [hr.1, hr.2, sq_nonneg (z - 2 * r)])).trans_eq (exp_add _ _)
  rw [gaussianPDFReal_def, gaussianPDFReal_def, show (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ =
    2 * (√(2 * Real.pi * ((4 : ℝ≥0) : ℝ)))⁻¹ by rw [hsq]; field_simp]
  have hcomb := hA.trans (mul_le_mul_of_nonneg_left hB zero_le_two)
  calc _ = 2 * (√(2 * Real.pi * ((4 : ℝ≥0) : ℝ)))⁻¹ * ((1 + |z - r|) *
        Real.exp (-(z - r) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) := by ring
    _ ≤ 2 * (√(2 * Real.pi * ((4 : ℝ≥0) : ℝ)))⁻¹ * _ :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = _ := by ring
private lemma hasDerivAt_gaussianPDFReal_mean (z r : ℝ) :
    HasDerivAt (fun q : ℝ ↦ gaussianPDFReal q 1 z) ((z - r) * gaussianPDFReal r 1 z) r := by
  simpa [gaussianPDFReal_def, mul_comm, mul_left_comm, mul_assoc] using
    (((((hasDerivAt_id r).const_sub z).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))).congr_deriv
      (by simp)).exp.const_mul (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹

/-- Non-degenerate 1D Gaussian witness (`β = 1/2`, `N = 2`) for U-statistic gradient theorems. -/
theorem exists_nondegenerate_empNegEnergyUStat_witness :
    let μ := stdGaussianProb 1; let ν := gaussianShiftFamily; let I : Set ℝ := Ioo 0 2
    let Ppi := Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec 1))
    ∫ x : Fin 2 → EuclidVec 1, derivWithin (fun t ↦ empNegEnergyUStatQuadForm (1 / 2 : ℝ) x (ν t))
        I 1 ∂Ppi = derivWithin (fun t ↦ rawEnergyQuadForm (-(1 / 2 : ℝ)) μ (ν t)) I 1 ∧
      0 < energyDiv (-(1 / 2 : ℝ)) μ (ν 1) := by
  let μ := stdGaussianProb 1; let ν := gaussianShiftFamily; let I : Set ℝ := Ioo (0 : ℝ) 2
  have hp1 : 1 ≤ ENNReal.ofReal (negEnergyExponent 1 (1 / 2 : ℝ)) := ENNReal.ofReal_one ▸
    ENNReal.ofReal_le_ofReal (one_lt_negEnergyExponent (by norm_num) (by norm_num)).le
  have hμ_lp := stdGaussianProb_hasDensityInLp 1 hp1
  have hc0 : Continuous (fun y : EuclidVec 1 ↦ y 0) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have hmap2 : (probScale 2 μ : Measure (EuclidVec 1)).map (fun y ↦ y 0) = gaussianReal 0 4 := by
    rw [probScale_toMeasure, Measure.map_map hc0.measurable (by fun_prop), show
      (fun y : EuclidVec 1 ↦ y 0) ∘ (fun y : EuclidVec 1 ↦ (2 : ℝ) • y) = (fun z : ℝ ↦ 2 * z) ∘
        fun y ↦ y 0 by ext; simp, ← Measure.map_map (by fun_prop) hc0.measurable,
      stdGaussian1_coord_eq, gaussianReal_map_const_mul, mul_zero]; congr 1; ext; norm_num
  have hcross2 := integrable_norm_sub_rpow_neg (n := 1) (β := 1 / 2) (by norm_num) (by norm_num)
    hμ_lp (hμ_lp.probScale two_ne_zero)
  have hm_r (a : ℝ) : Measurable (fun z : ℝ ↦ |a - z| ^ (-(1 / 2 : ℝ))) :=
    (continuous_const.sub continuous_id).abs.measurable.pow_const _
  have hae_u : ∀ᵐ u ∂(μ : Measure (EuclidVec 1)),
      Integrable (fun z : ℝ ↦ |u 0 - z| ^ (-(1 / 2 : ℝ)) * gaussianPDFReal 0 4 z) volume := by
    filter_upwards [hcross2.prod_right_ae] with u hu
    have hu0 : Integrable (fun z : ℝ ↦ |u 0 - z| ^ (-(1 / 2 : ℝ))) (gaussianReal 0 4) := by
      rw [← hmap2, integrable_map_measure (hm_r (u 0)).aestronglyMeasurable hc0.aemeasurable]
      exact hu.congr (.of_forall fun y ↦ by simp [euclid1_norm_sub_eq])
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (4 : ℝ≥0) ≠ 0), integrable_withDensity_iff
      (measurable_gaussianPDF 0 4) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hu0
    exact hu0.congr (.of_forall fun z ↦ by simp)
  let ker (r : ℝ) (u : EuclidVec 1) (z : ℝ) : ℝ :=
    |u 0 - z| ^ (-(1 / 2 : ℝ)) * ((z - r) * gaussianPDFReal r 1 z)
  let F' (r : ℝ) (u : EuclidVec 1) : ℝ := ∫ z : ℝ, ker r u z
  have hbd (u : EuclidVec 1) {t c : ℝ} (ht : t ∈ I) (z : ℝ) (hc : |c| ≤ 1 + |z - t|) :
      ‖|u 0 - z| ^ (-(1 / 2 : ℝ)) * (c * gaussianPDFReal t 1 z)‖ ≤
        (4 * Real.exp 1) * (|u 0 - z| ^ (-(1 / 2 : ℝ)) * gaussianPDFReal 0 4 z) := by
    rw [norm_mul, norm_mul, norm_of_nonneg (rpow_nonneg (abs_nonneg _) _), norm_eq_abs,
      norm_of_nonneg (gaussianPDFReal_nonneg t 1 z)]
    nlinarith [(mul_le_mul_of_nonneg_right hc (gaussianPDFReal_nonneg t 1 z)).trans
      (gaussianPDFReal_shift_le ht), rpow_nonneg (abs_nonneg (u 0 - z)) (-(1 / 2 : ℝ))]
  have hF_diff : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ I, HasDerivWithinAt
      (fun r ↦ energyCrossIntegral (-(1 / 2 : ℝ)) (probDirac u) (ν r)) (F' t u) I t := by
    filter_upwards [hae_u] with u hu t ht
    have hceq (r : ℝ) := (energyCrossIntegral_probDirac_left_any (-(1 / 2 : ℝ)) u (ν r)).trans
      (integral_euclid1_pdf_of_coord_eq one_ne_zero (gaussianShiftFamily_coord_eq r) u)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds ht)
      (.of_forall fun r ↦ ((hm_r (u 0)).mul (measurable_gaussianPDFReal r 1)).aestronglyMeasurable)
      ((hu.const_mul (4 * Real.exp 1)).mono'
        ((hm_r (u 0)).mul (measurable_gaussianPDFReal t 1)).aestronglyMeasurable
        (.of_forall fun z ↦ by simpa [one_mul] using hbd u ht z (c := 1) (by simp)))
      ((hm_r (u 0)).mul ((measurable_id.sub_const t).mul
        (measurable_gaussianPDFReal t 1))).aestronglyMeasurable
      (.of_forall fun z r hr ↦ hbd u hr z (le_add_of_nonneg_left zero_le_one)) (hu.const_mul _)
      (.of_forall fun z r _ ↦ (hasDerivAt_gaussianPDFReal_mean z r).const_mul
        _)).2.hasDerivWithinAt.congr_of_eventuallyEq (.of_forall hceq) (hceq t)
  have hm_ker1 : Measurable (fun q : EuclidVec 1 × ℝ ↦ ker 1 q.1 q.2) :=
    ((continuous_abs.measurable.comp ((hc0.measurable.comp measurable_fst).sub
      measurable_snd)).pow_const _).mul ((measurable_snd.sub_const 1).mul
      ((measurable_gaussianPDFReal 1 1).comp measurable_snd))
  have h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ I, ‖F' t u‖ ≤
      (4 * Real.exp 1) * ∫ z : ℝ, |u 0 - z| ^ (-(1 / 2 : ℝ)) * gaussianPDFReal 0 4 z := by
    filter_upwards [hae_u] with u hu t ht
    have hi : Integrable (fun z ↦ ‖ker t u z‖) volume := (hu.const_mul (4 * Real.exp 1)).mono'
      (((hm_r (u 0)).mul ((measurable_id.sub_const t).mul
      (measurable_gaussianPDFReal t 1))).norm.aestronglyMeasurable)
      (.of_forall fun z ↦ (norm_norm _).trans_le (hbd u ht z (le_add_of_nonneg_left zero_le_one)))
    exact ((norm_integral_le_integral_norm _).trans (integral_mono hi (hu.const_mul _)
      fun z ↦ hbd u ht z (le_add_of_nonneg_left zero_le_one))).trans_eq (integral_const_mul _ _)
  have hne : μ ≠ ν 1 := fun h ↦ by
    have hm := congrArg (fun ρ : ProbMeasure 1 ↦
      ∫ z : ℝ, z ∂((ρ : Measure (EuclidVec 1)).map (fun y ↦ y 0))) h
    rw [stdGaussian1_coord_eq, gaussianShiftFamily_coord_eq, integral_id_gaussianReal,
      integral_id_gaussianReal] at hm; norm_num at hm
  exact ⟨empNegEnergyUStatQuadForm_unbiasedGradient (n := 1) (N := 2) (le_refl 2) (β := 1 / 2)
    (by norm_num) (by norm_num) hμ_lp (I := I) (s := I) (θ := 1) self_mem_nhdsWithin
    (convex_Ioo 0 2) (by norm_num [I]) (fun t _ ↦ gaussianShiftFamily_hasDensityInLp t hp1)
    hF_diff hm_ker1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable h_bound (by
      simp_rw [← integral_euclid1_pdf_of_coord_eq (by norm_num : (4 : ℝ≥0) ≠ 0) hmap2]
      exact hcross2.integral_prod_left.const_mul (4 * Real.exp 1))
    ((differentiableWithinAt_const _).congr (fun t _ ↦ energyCrossIntegral_gaussianShift_self
      (-(1 / 2 : ℝ)) t) (energyCrossIntegral_gaussianShift_self (-(1 / 2 : ℝ)) 1)),
    lt_of_le_of_ne' (energyDiv_nonneg _ _ _) (mt ((isDivMetricOn_energyDiv_neg (n := 1)
      (β := 1 / 2) (by norm_num) (by norm_num)).eq_zero_iff μ hμ_lp (ν 1)
      (gaussianShiftFamily_hasDensityInLp 1 hp1)).mp hne)⟩

end Papers.arxiv_2507_11387
