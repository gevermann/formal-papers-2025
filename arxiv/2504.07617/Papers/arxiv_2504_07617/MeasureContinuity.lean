module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Hayashi, Shigeru Yamagami,
   "Möbius transformation and the integral representation of endofunctions", arXiv:2504.07617v2,
   https://arxiv.org/abs/2504.07617v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2504_07617.ContactBiorbits
public import Papers.arxiv_2504_07617.RationalEndofunctions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Continuity of Möbius Representing Measures

This module formalizes under standard Lean axioms the continuity and norm-continuity theory for
the family of Herglotz–Nevanlinna representing measures $M \mapsto \mu_M$ on
$\mathrm{GL}_+(2, \mathbb{C})$ from Section 2 of the paper.

## Main declarations

* `Papers.«arxiv-2504.07617».dense_span_atomicKernelContinuousMap`: density of the linear span of
  $\{s \mapsto \phi_s(z) \mid \mathrm{Im}\,z \neq 0\}$ in $C(\overline{\mathbb{R}}, \mathbb{C})$,
  proved via Stone–Weierstrass on $\mathbb{T}$ and discrete Fourier averages over roots of unity.
* `Papers.«arxiv-2504.07617».moebiusMeasureWeakDual`,
  `Papers.«arxiv-2504.07617».moebiusMeasureDual`: canonical evaluation functionals
  $f \mapsto \int_{\overline{\mathbb{R}}} f\,d\mu_M$ in `WeakDual ℂ C(OnePoint ℝ, ℂ)` and
  `StrongDual ℂ C(OnePoint ℝ, ℂ)`, together with their real counterparts.
* `Papers.«arxiv-2504.07617».continuous_integral_moebiusMeasure`,
  `Papers.«arxiv-2504.07617».continuous_moebiusMeasure_finiteMeasure`,
  `Papers.«arxiv-2504.07617».continuous_moebiusMeasureWeakDual`: weak\*-continuity of
  $M \mapsto \mu_M$ on `EndomatrixSubmonoid`.
* `Papers.«arxiv-2504.07617».moebiusMeasure_eq_withDensity_of_isBounded`,
  `Papers.«arxiv-2504.07617».continuousOn_moebiusMeasureDual_isBounded`: explicit Lebesgue density
  $\bigl(\mathrm{Im}\,\phi_M(x) / (\pi (1 + x^2))\bigr)\,dx$ and norm continuity on the open
  locus of bounded-image endomatrices.
* `Papers.«arxiv-2504.07617».not_continuousAt_moebiusMeasureDual_of_not_isBounded`: failure of
  dual-norm continuity at every unbounded-image endomatrix.

## Source correspondence

* Section 2 (lines 706–801): Theorem 2.4 (`continuity`) and Remark 3.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-! ### Totality of atomic kernels in `C(OnePoint ℝ, ℂ)` -/

private def circlePowCMap (k : ℤ) : C(Circle, ℂ) where
  toFun ζ := (ζ : ℂ) ^ k
  continuous_toFun :=
    (Continuous.zpow₀ (continuous_subtype_val : Continuous fun ζ : Circle ↦ (ζ : ℂ)) k
      fun ζ ↦ Or.inl (Circle.coe_ne_zero ζ))

@[simp] private lemma circlePowCMap_apply (k : ℤ) (ζ : Circle) :
    circlePowCMap k ζ = (ζ : ℂ) ^ k := rfl

private def laurentSubmodule : Submodule ℂ C(Circle, ℂ) :=
  Submodule.span ℂ (Set.range circlePowCMap)

private def laurentStarSubalgebra : StarSubalgebra ℂ C(Circle, ℂ) where
  carrier := (laurentSubmodule : Set C(Circle, ℂ))
  add_mem' := laurentSubmodule.add_mem
  zero_mem' := laurentSubmodule.zero_mem
  one_mem' := Submodule.subset_span ⟨0, by ext; simp⟩
  mul_mem' {f g} hf hg := by
    change f ∈ laurentSubmodule at hf
    change g ∈ laurentSubmodule at hg
    change f * g ∈ laurentSubmodule
    refine Submodule.span_induction (p := fun f _ ↦ f * g ∈ laurentSubmodule)
      (fun _ hx ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by simpa [add_mul] using laurentSubmodule.add_mem h₁ h₂)
      (fun c f₁ _ hf₁ ↦ by simpa [smul_mul_assoc] using laurentSubmodule.smul_mem c hf₁) hf
    rcases hx with ⟨k₁, rfl⟩
    refine Submodule.span_induction (p := fun g _ ↦ circlePowCMap k₁ * g ∈ laurentSubmodule)
      (fun _ hx₂ ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by simpa [mul_add] using laurentSubmodule.add_mem h₁ h₂)
      (fun c g₁ _ hg₁ ↦ by simpa [mul_smul_comm] using laurentSubmodule.smul_mem c hg₁) hg
    rcases hx₂ with ⟨k₂, rfl⟩
    have heq : circlePowCMap k₁ * circlePowCMap k₂ = circlePowCMap (k₁ + k₂) := by
      ext ζ; simp [zpow_add₀ (Circle.coe_ne_zero ζ)]
    rw [heq]
    exact Submodule.subset_span ⟨k₁ + k₂, rfl⟩
  algebraMap_mem' c := by
    change algebraMap ℂ C(Circle, ℂ) c ∈ laurentSubmodule
    rw [Algebra.algebraMap_eq_smul_one]
    exact laurentSubmodule.smul_mem c (Submodule.subset_span ⟨0, by ext; simp⟩)
  star_mem' {f} hf := by
    change f ∈ laurentSubmodule at hf
    change star f ∈ laurentSubmodule
    refine Submodule.span_induction (p := fun f _ ↦ star f ∈ laurentSubmodule)
      (fun _ hx ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by simpa [star_add] using laurentSubmodule.add_mem h₁ h₂)
      (fun c f₁ _ hf₁ ↦ by simpa [star_smul] using laurentSubmodule.smul_mem (star c) hf₁) hf
    rcases hx with ⟨k, rfl⟩
    have hstar : star (circlePowCMap k) = circlePowCMap (-k) := by
      ext ζ
      have hconjζ : conj (ζ : ℂ) = (ζ : ℂ)⁻¹ := by
        have hmul : conj (ζ : ℂ) * (ζ : ℂ) = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self]
          norm_cast
          exact Circle.normSq_coe ζ
        exact eq_inv_of_mul_eq_one_left hmul
      simp only [ContinuousMap.star_apply, circlePowCMap_apply, RCLike.star_def, map_zpow₀,
        hconjζ, inv_zpow, zpow_neg]
    rw [hstar]
    exact Submodule.subset_span ⟨-k, rfl⟩

private lemma laurentStarSubalgebra_topologicalClosure :
    laurentStarSubalgebra.topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro ζ₁ ζ₂ hne
  refine ⟨circlePowCMap 1, ?_, ?_⟩
  · exact ⟨circlePowCMap 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩
  · simpa using fun h ↦ hne (Subtype.ext h)

private def circleCayleyKernel (w : ℂ) (hw : ‖w‖ ≠ 1) : C(Circle, ℂ) where
  toFun ζ := ((ζ : ℂ) + w) / ((ζ : ℂ) - w)
  continuous_toFun :=
    (continuous_subtype_val.add continuous_const).div
      (continuous_subtype_val.sub continuous_const) fun ζ ↦ sub_ne_zero.mpr fun h ↦ by
        have hnorm : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
        rw [h] at hnorm
        exact hw hnorm

@[simp] private lemma circleCayleyKernel_apply (w : ℂ) (hw : ‖w‖ ≠ 1) (ζ : Circle) :
    circleCayleyKernel w hw ζ = ((ζ : ℂ) + w) / ((ζ : ℂ) - w) := rfl

private def onePointCircleSymmCMap : C(Circle, OnePoint ℝ) :=
  ⟨onePointRealHomeomorphCircle.symm, onePointRealHomeomorphCircle.symm.continuous⟩

private def onePointCircleCMap : C(OnePoint ℝ, Circle) :=
  ⟨onePointRealHomeomorphCircle, onePointRealHomeomorphCircle.continuous⟩

private def kernelPullbackSpan : Submodule ℂ C(Circle, ℂ) :=
  Submodule.span ℂ (Set.range fun z : {z : ℂ // z.im ≠ 0} ↦
    (atomicKernelContinuousMap z.1 z.2).comp onePointCircleSymmCMap)

private lemma I_mul_herglotzKernel_onePointRealHomeomorphCircle_ne (s : OnePoint ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (hzpI : z + I ≠ 0) :
    I * (((onePointRealHomeomorphCircle s : ℂ) + (z - I) / (z + I)) /
      ((onePointRealHomeomorphCircle s : ℂ) - (z - I) / (z + I))) = atomicKernel s z := by
  rcases hz.lt_or_gt with hz_neg | hz_pos
  · have hzc : conj z ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet, hz_neg]
    have hconj := congrArg conj (I_mul_herglotzKernel_onePointRealHomeomorphCircle s hzc)
    have hζ_ne : (onePointRealHomeomorphCircle s : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hconjζ : conj (onePointRealHomeomorphCircle s : ℂ) =
        (onePointRealHomeomorphCircle s : ℂ)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Complex.normSq_eq_conj_mul_self]; norm_cast; exact Circle.normSq_coe _
    rw [atomicKernel_conj, Complex.conj_conj, map_mul, Complex.conj_I, map_div₀, map_add,
      map_sub, map_div₀, map_sub, map_add, Complex.conj_conj, Complex.conj_I, hconjζ] at hconj
    have hzmI : z - I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; linarith
    have hden1 : (onePointRealHomeomorphCircle s : ℂ) - (z - I) / (z + I) ≠ 0 := fun h0 ↦ by
      have hn : ‖(z - I) / (z + I)‖ = 1 := (sub_eq_zero.mp h0) ▸ Circle.norm_coe _
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hzpI)] at hn
      have hsq : Complex.normSq (z - I) = Complex.normSq (z + I) := by
        have := congrArg (· ^ 2) hn
        rwa [Complex.norm_def, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
          Real.sq_sqrt (Complex.normSq_nonneg _)] at this
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, sub_zero, add_zero] at hsq
      linarith
    have h_eq1 : (z - -I) / (z + -I) = (z + I) / (z - I) := by
      rw [sub_neg_eq_add, ← sub_eq_add_neg]
    have hden2 : (onePointRealHomeomorphCircle s : ℂ)⁻¹ - (z + I) / (z - I) ≠ 0 := fun h0 ↦
      hden1 <| sub_eq_zero.mpr <| by
        calc (onePointRealHomeomorphCircle s : ℂ)
            = ((onePointRealHomeomorphCircle s : ℂ)⁻¹)⁻¹ := (inv_inv _).symm
          _ = ((z + I) / (z - I))⁻¹ := by rw [sub_eq_zero.mp h0]
          _ = (z - I) / (z + I) := inv_div _ _
    rw [← hconj]
    rw [h_eq1]
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hden1 hden2]
    field_simp [hζ_ne, hzpI, hzmI]; ring
  · exact I_mul_herglotzKernel_onePointRealHomeomorphCircle s hz_pos

private lemma circleCayleyKernel_mem_kernelPullbackSpan (w : ℂ) (hw : ‖w‖ ≠ 1) :
    circleCayleyKernel w hw ∈ kernelPullbackSpan := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw (h ▸ by simp)
  let z : ℂ := I * (1 + w) / (1 - w)
  have hzpI : z + I ≠ 0 := by
    rw [show z + I = (2 * I) / (1 - w) by dsimp only [z]; field_simp [h1w]; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) h1w
  have hzw : (z - I) / (z + I) = w := by dsimp only [z]; field_simp [h1w]; ring
  have hzim : z.im ≠ 0 := fun him ↦ hw <| by
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl him
    have hnorm : ‖z - I‖ = ‖z + I‖ := by
      rw [hz_real, show (z.re : ℂ) - I = conj ((z.re : ℂ) + I) by simp [sub_eq_add_neg],
        Complex.norm_conj]
    rw [← hzw, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hzpI)]
  have hsmul : (-I) • ((atomicKernelContinuousMap z hzim).comp onePointCircleSymmCMap) =
      circleCayleyKernel w hw := by
    ext ζ
    simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, onePointCircleSymmCMap,
      ContinuousMap.coe_mk, atomicKernelContinuousMap_apply, smul_eq_mul, circleCayleyKernel_apply]
    have hker := I_mul_herglotzKernel_onePointRealHomeomorphCircle_ne
      (onePointRealHomeomorphCircle.symm ζ) hzim hzpI
    simp only [Homeomorph.apply_symm_apply, hzw] at hker
    rw [← hker, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [← hsmul]
  exact kernelPullbackSpan.smul_mem (-I) (Submodule.subset_span ⟨⟨z, hzim⟩, rfl⟩)

private lemma one_mem_kernelPullbackSpan : (1 : C(Circle, ℂ)) ∈ kernelPullbackSpan := by
  have h1 : (1 : C(Circle, ℂ)) = circleCayleyKernel 0 (by norm_num) := by
    ext ζ; simp [Circle.coe_ne_zero ζ]
  exact h1 ▸ circleCayleyKernel_mem_kernelPullbackSpan 0 (by norm_num)

private lemma circlePowCMap_neg_mem_closure (m : ℕ) (hm : 1 ≤ m) :
    circlePowCMap (-(m : ℤ)) ∈ kernelPullbackSpan.topologicalClosure := by
  change circlePowCMap (-(m : ℤ)) ∈ closure (kernelPullbackSpan : Set C(Circle, ℂ))
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r : ℝ := 1 / 2
  have hr_pos : 0 < r := by norm_num
  have hr_lt : r < 1 := by norm_num
  have hr_pow : Tendsto (fun N : ℕ ↦ 2 * r ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_pow) ε hε
  let M : ℕ := max N (m + 1)
  have hM_ge : N ≤ M := le_max_left _ _
  have hM_gt : m < M := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le hm hM_gt.le
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let ω : Fin M → ℂ := fun k ↦ Complex.exp (2 * Real.pi * I * (k : ℂ) / (M : ℂ))
  have hω_norm : ∀ k, ‖ω k‖ = 1 := fun k ↦ by
    dsimp only [ω]
    rw [show 2 * Real.pi * I * (k : ℂ) / (M : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (M : ℝ)) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  let w : Fin M → ℂ := fun k ↦ (r : ℂ) * ω k
  have hw_norm : ∀ k, ‖w k‖ = r := fun k ↦ by
    simp [w, Real.norm_of_nonneg hr_pos.le, hω_norm]
  have hw_ne : ∀ k, ‖w k‖ ≠ 1 := fun k ↦ by rw [hw_norm]; norm_num [r]
  let approx : C(Circle, ℂ) := ((1 : ℂ) / ((M : ℂ) * (r : ℂ) ^ m)) •
    ∑ k : Fin M, ((ω k)⁻¹ ^ m / 2) • (circleCayleyKernel (w k) (hw_ne k) - 1)
  have happrox_mem : approx ∈ kernelPullbackSpan :=
    kernelPullbackSpan.smul_mem _ (kernelPullbackSpan.sum_mem fun k _ ↦
      kernelPullbackSpan.smul_mem _ (kernelPullbackSpan.sub_mem
        (circleCayleyKernel_mem_kernelPullbackSpan _ _) one_mem_kernelPullbackSpan))
  refine ⟨approx, happrox_mem, ?_⟩
  rw [dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro ζ
  have hζ_norm : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hζ_ne : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
  have hgeom_sum : ∀ k : Fin M,
      ((1 / 2 : ℂ) * (circleCayleyKernel (w k) (hw_ne k) ζ - 1)) =
        ∑' j : ℕ, (w k / (ζ : ℂ)) ^ (j + 1) := fun k ↦ by
    have hq_norm : ‖w k / (ζ : ℂ)‖ = r := by rw [norm_div, hw_norm, hζ_norm, div_one]
    have hq_lt : ‖w k / (ζ : ℂ)‖ < 1 := hq_norm.symm ▸ hr_lt
    have hne_sub : 1 - w k / (ζ : ℂ) ≠ 0 := fun h0 ↦ by
      have h1 : w k / (ζ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hq_norm; linarith
    have hne_ζw : (ζ : ℂ) - w k ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := congrArg norm h; rw [hζ_norm, hw_norm] at this; linarith
    have hlhs : (1 / 2 : ℂ) * (circleCayleyKernel (w k) (hw_ne k) ζ - 1) =
        (w k / (ζ : ℂ)) * (1 - w k / (ζ : ℂ))⁻¹ := by
      rw [circleCayleyKernel_apply]; field_simp [hζ_ne, hne_ζw, hne_sub]; ring
    rw [hlhs, ← ((hasSum_geometric_of_norm_lt_one hq_lt).mul_left (w k / (ζ : ℂ))).tsum_eq]
    exact tsum_congr fun j ↦ (pow_succ' _ j).symm
  have havg_term : ∀ j : ℕ, (∑ k : Fin M, (ω k)⁻¹ ^ m * (w k / (ζ : ℂ)) ^ (j + 1)) =
      if (M : ℤ) ∣ ((j + 1 : ℤ) - (m : ℤ)) then
        (M : ℂ) * (r : ℂ) ^ (j + 1) * (ζ : ℂ) ^ (-((j + 1 : ℤ))) else 0 := fun j ↦ by
    let α : ℂ := Complex.exp (2 * Real.pi * I * (((j + 1 : ℤ) - (m : ℤ)) : ℂ) / (M : ℂ))
    have hrewrite : ∀ k : Fin M, (ω k)⁻¹ ^ m * (w k / (ζ : ℂ)) ^ (j + 1) =
        (r : ℂ) ^ (j + 1) * (ζ : ℂ) ^ (-((j + 1 : ℤ))) * α ^ (k : ℕ) := fun k ↦ by
      dsimp only [w, ω, α]
      rw [div_pow, mul_pow, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, zpow_neg, div_eq_mul_inv]
      have hzpow : ((ζ : ℂ) ^ ((j + 1 : ℤ))) = (ζ : ℂ) ^ (j + 1) := by
        exact_mod_cast zpow_natCast (ζ : ℂ) (j + 1)
      have harg : -(↑m * (2 * ↑Real.pi * I * ↑↑k / ↑M)) +
          ↑(j + 1) * (2 * ↑Real.pi * I * ↑↑k / ↑M) =
          ↑↑k * (2 * ↑Real.pi * I * (((j + 1 : ℤ) - (m : ℤ)) : ℂ) / ↑M) := by push_cast; ring
      rw [hzpow]
      calc Complex.exp (-(↑m * (2 * ↑Real.pi * I * ↑↑k / ↑M))) *
            ((r : ℂ) ^ (j + 1) * Complex.exp (↑(j + 1) * (2 * ↑Real.pi * I * ↑↑k / ↑M)) *
              ((ζ : ℂ) ^ (j + 1))⁻¹)
          = (r : ℂ) ^ (j + 1) * ((ζ : ℂ) ^ (j + 1))⁻¹ *
              (Complex.exp (-(↑m * (2 * ↑Real.pi * I * ↑↑k / ↑M))) *
                Complex.exp (↑(j + 1) * (2 * ↑Real.pi * I * ↑↑k / ↑M))) := by ring
        _ = (r : ℂ) ^ (j + 1) * ((ζ : ℂ) ^ (j + 1))⁻¹ *
              Complex.exp (↑↑k * (2 * ↑Real.pi * I * (((j + 1 : ℤ) - (m : ℤ)) : ℂ) / ↑M)) := by
            rw [← Complex.exp_add, harg]
    simp_rw [hrewrite, ← Finset.mul_sum]
    by_cases hdiv : (M : ℤ) ∣ ((j + 1 : ℤ) - (m : ℤ))
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hdiv hn]
      obtain ⟨q, hq⟩ := hdiv
      have hα1 : α = 1 := by
        have hnum : (((j + 1 : ℤ) - (m : ℤ)) : ℂ) = ((q * (M : ℤ) : ℤ) : ℂ) := by
          exact_mod_cast (show (j + 1 : ℤ) - (m : ℤ) = q * (M : ℤ) by linarith)
        dsimp only [α]
        rw [hnum, show 2 * Real.pi * I * ((q * (M : ℤ) : ℤ) : ℂ) / (M : ℂ) =
          (q : ℤ) * (2 * Real.pi * I) by push_cast; field_simp [hM0]]
        exact Complex.exp_int_mul_two_pi_mul_I q
      have hsum : (∑ k : Fin M, α ^ (k : ℕ)) = (M : ℂ) := by
        simp [hα1, Finset.sum_const]
      rw [hsum]; ring
    · rw [ite_eq_right_iff.mpr fun hd ↦ absurd hd hdiv]
      have hα_ne : α ≠ 1 := fun h1 ↦ by
        obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
        have hq' : ((((j + 1 : ℤ) - (m : ℤ)) : ℤ) : ℂ) = ((q * (M : ℤ) : ℤ) : ℂ) := by
          have := congrArg (fun z : ℂ ↦ z * (M : ℂ) / (2 * Real.pi * I)) hq
          have hl : 2 * Real.pi * I * (((j + 1 : ℤ) - (m : ℤ)) : ℂ) / (M : ℂ) * (M : ℂ) /
              (2 * Real.pi * I) = (((j + 1 : ℤ) - (m : ℤ) : ℤ) : ℂ) := by
            push_cast; field_simp [hM0, Real.pi_ne_zero, I_ne_zero]
          have hr : (q : ℂ) * (2 * Real.pi * I) * (M : ℂ) / (2 * Real.pi * I) =
              ((q * (M : ℤ) : ℤ) : ℂ) := by push_cast; field_simp [Real.pi_ne_zero, I_ne_zero]
          rwa [hl, hr] at this
        exact hdiv ⟨q, by have := Int.cast_injective hq'; linarith⟩
      have hαM : α ^ M = 1 := by
        dsimp only [α]; rw [← Complex.exp_nat_mul]
        rw [show (M : ℂ) * (2 * Real.pi * I * (((j + 1 : ℤ) - (m : ℤ)) : ℂ) / (M : ℂ)) =
          ((((j + 1 : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; field_simp [hM0]]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have hsum0 : (∑ k : Fin M, α ^ (k : ℕ)) = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hα_ne, hαM]; simp
      rw [hsum0, mul_zero]
  have hsummable_k : ∀ k : Fin M, Summable fun j : ℕ ↦ (ω k)⁻¹ ^ m * (w k / (ζ : ℂ)) ^ (j + 1) :=
    fun k ↦ by
      have hq_lt : ‖w k / (ζ : ℂ)‖ < 1 := by rw [norm_div, hw_norm, hζ_norm, div_one]; exact hr_lt
      exact ((summable_geometric_of_norm_lt_one hq_lt).mul_left _).comp_injective
        Nat.succ_injective
  have hsum_approx : approx ζ - circlePowCMap (-(m : ℤ)) ζ =
      ∑' q : ℕ, (r : ℂ) ^ ((q + 1) * M) * (ζ : ℂ) ^ (-((m + (q + 1) * M : ℤ))) := by
    have hlhs : approx ζ = ((1 : ℂ) / ((M : ℂ) * (r : ℂ) ^ m)) *
        ∑' j : ℕ, ∑ k : Fin M, (ω k)⁻¹ ^ m * (w k / (ζ : ℂ)) ^ (j + 1) := by
      simp only [approx, ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        smul_eq_mul]
      congr 1
      have hswap : (∑ k : Fin M, ((ω k)⁻¹ ^ m / 2) *
          ((circleCayleyKernel (w k) (hw_ne k) - 1) ζ)) =
          ∑ k : Fin M, ∑' j : ℕ, (ω k)⁻¹ ^ m * (w k / (ζ : ℂ)) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ContinuousMap.sub_apply, ContinuousMap.one_apply,
          show ((ω k)⁻¹ ^ m / 2) * (circleCayleyKernel (w k) (hw_ne k) ζ - 1) =
          (ω k)⁻¹ ^ m * ((1 / 2 : ℂ) * (circleCayleyKernel (w k) (hw_ne k) ζ - 1)) by ring,
          hgeom_sum k, ← tsum_mul_left]
      rw [hswap, Summable.tsum_finsetSum (fun k _ ↦ hsummable_k k)]
    rw [hlhs]; simp_rw [havg_term]
    let g : ℕ → ℕ := fun q ↦ m + q * M - 1
    have hg_inj : Function.Injective g := fun q₁ q₂ hq ↦ by
      have h1 : 1 ≤ m + q₁ * M := le_trans hm (Nat.le_add_right _ _)
      have h2 : 1 ≤ m + q₂ * M := le_trans hm (Nat.le_add_right _ _)
      have hadd : m + q₁ * M = m + q₂ * M := by
        dsimp only [g] at hq
        have := congrArg (· + 1) hq
        rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
      exact Nat.eq_of_mul_eq_mul_right hM_pos (add_left_cancel hadd)
    have hg_eq : ∀ q : ℕ, g q + 1 = m + q * M := fun q ↦ by
      dsimp only [g]; have : 1 ≤ m + q * M := le_trans hm (Nat.le_add_right _ _); omega
    have hsupp : Function.support
        (fun j : ℕ ↦ if (M : ℤ) ∣ ((j + 1 : ℤ) - (m : ℤ)) then
          (M : ℂ) * (r : ℂ) ^ (j + 1) * (ζ : ℂ) ^ (-((j + 1 : ℤ))) else 0) ⊆
        Set.range g := fun j hj ↦ by
      rw [Function.mem_support] at hj
      by_cases hdiv : (M : ℤ) ∣ ((j + 1 : ℤ) - (m : ℤ))
      · obtain ⟨q, hq⟩ := hdiv
        have hq_nn : 0 ≤ q := by
          by_contra hlt; push Not at hlt
          have h1 : q ≤ -1 := by omega
          have h2 : q * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
          have : (m : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr hM_gt
          have : (j + 1 : ℤ) ≤ 0 := by linarith
          omega
        refine ⟨q.toNat, ?_⟩
        have h1 : (j + 1 : ℤ) = (m : ℤ) + (q.toNat : ℤ) * (M : ℤ) := by
          rw [Int.toNat_of_nonneg hq_nn]; linarith
        have h2 : j + 1 = m + q.toNat * M := by exact_mod_cast h1
        dsimp only [g]; omega
      · simp [hdiv] at hj
    have hsplit : (∑' j : ℕ, if (M : ℤ) ∣ ((j + 1 : ℤ) - (m : ℤ)) then
          (M : ℂ) * (r : ℂ) ^ (j + 1) * (ζ : ℂ) ^ (-((j + 1 : ℤ))) else 0) =
        ∑' q : ℕ, (M : ℂ) * (r : ℂ) ^ (m + q * M) * (ζ : ℂ) ^ (-((m + q * M : ℤ))) := by
      rw [← hg_inj.tsum_eq hsupp]
      refine tsum_congr fun q ↦ ?_
      have hdiv_q' : (M : ℤ) ∣ ((g q : ℤ) + 1 - (m : ℤ)) := by
        have hdiv_q : (M : ℤ) ∣ (((g q + 1 : ℕ) : ℤ) - (m : ℤ)) := by
          rw [hg_eq q]; exact ⟨(q : ℤ), by push_cast; ring⟩
        simpa [Nat.cast_add, Nat.cast_one] using hdiv_q
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hdiv_q' hn]
      have hcast : ((g q : ℤ) + 1) = ((m + q * M : ℕ) : ℤ) := by exact_mod_cast hg_eq q
      rw [show (g q + 1 : ℕ) = m + q * M from hg_eq q, hcast]; norm_cast
    rw [hsplit]
    have hsummable_q : Summable fun q : ℕ ↦
        (M : ℂ) * (r : ℂ) ^ (m + q * M) * (ζ : ℂ) ^ (-((m + q * M : ℤ))) := by
      refine Summable.of_norm_bounded (g := fun q : ℕ ↦ (M : ℝ) * r ^ (m + q * M)) ?_ fun q ↦ ?_
      · have hgeo : Summable fun q : ℕ ↦ (r ^ M) ^ q := summable_geometric_of_lt_one
          (pow_nonneg hr_pos.le _) (pow_lt_one₀ hr_pos.le hr_lt hM_pos.ne')
        convert hgeo.mul_left ((M : ℝ) * r ^ m) using 1
        ext q; rw [pow_add, ← pow_mul, mul_comm M q, mul_assoc]
      · rw [norm_mul, norm_mul, norm_zpow, hζ_norm, one_zpow, mul_one, Complex.norm_natCast,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    rw [← tsum_mul_left, (hsummable_q.mul_left _).tsum_eq_zero_add]
    have h0_eq : ((1 : ℂ) / ((M : ℂ) * (r : ℂ) ^ m)) *
        ((M : ℂ) * (r : ℂ) ^ (m + 0 * M) * (ζ : ℂ) ^ (-(((m : ℤ) + (0 : ℤ) * (M : ℤ))))) =
        circlePowCMap (-(m : ℤ)) ζ := by
      simp only [zero_mul, add_zero, circlePowCMap_apply]; field_simp [hM0, hr0]
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0_eq ⊢
    rw [h0_eq, add_sub_cancel_left]
    refine tsum_congr fun q ↦ ?_
    rw [pow_add]; push_cast; field_simp [hM0, hr0]
  rw [ContinuousMap.sub_apply, hsum_approx]
  have hnorm_le : ‖∑' q : ℕ, (r : ℂ) ^ ((q + 1) * M) * (ζ : ℂ) ^ (-((m + (q + 1) * M : ℤ)))‖ ≤
      ∑' q : ℕ, (r ^ M) ^ (q + 1) := by
    refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun q ↦ by
      rw [norm_mul, norm_zpow, hζ_norm, one_zpow, mul_one, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, mul_comm, pow_mul])
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (pow_nonneg hr_pos.le _)
      (pow_lt_one₀ hr_pos.le hr_lt hM_pos.ne')).comp_injective Nat.succ_injective) fun q ↦ ?_
    simp only [Function.comp_apply, norm_mul, norm_zpow, hζ_norm, one_zpow, mul_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm ((_ : ℕ)) M, pow_mul,
      Nat.succ_eq_add_one, le_rfl]
  have hgeo_val : ∑' q : ℕ, (r ^ M) ^ (q + 1) = r ^ M / (1 - r ^ M) := by
    have hsum := hasSum_geometric_of_lt_one (pow_nonneg hr_pos.le _)
      (pow_lt_one₀ hr_pos.le hr_lt hM_pos.ne')
    rw [tsum_congr (fun q ↦ pow_succ' (r ^ M) q), tsum_mul_left, hsum.tsum_eq]; ring
  have hrM_le : r ^ M ≤ r ^ N := pow_le_pow_of_le_one hr_pos.le hr_lt.le hM_ge
  have hrM_half : r ^ M ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt.le hM_pos).trans (by norm_num [r])
  have hrem_le : r ^ M / (1 - r ^ M) ≤ 2 * r ^ N := by
    calc r ^ M / (1 - r ^ M) ≤ r ^ M / (1 / 2) :=
          div_le_div_of_nonneg_left (pow_nonneg hr_pos.le _) (by norm_num) (by linarith)
      _ = 2 * r ^ M := by ring
      _ ≤ 2 * r ^ N := by gcongr
  have hN_lt : 2 * r ^ N < ε := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  exact lt_of_le_of_lt hnorm_le (hgeo_val ▸ lt_of_le_of_lt hrem_le hN_lt)

private lemma star_mem_kernelPullbackSpan {f : C(Circle, ℂ)} (hf : f ∈ kernelPullbackSpan) :
    star f ∈ kernelPullbackSpan := by
  refine Submodule.span_induction (p := fun f _ ↦ star f ∈ kernelPullbackSpan)
    (fun _ hx ↦ ?_) (by simp)
    (fun f₁ f₂ _ _ h₁ h₂ ↦ by simpa [star_add] using kernelPullbackSpan.add_mem h₁ h₂)
    (fun c f₁ _ hf₁ ↦ by simpa [star_smul] using kernelPullbackSpan.smul_mem (star c) hf₁) hf
  rcases hx with ⟨⟨z, hz⟩, rfl⟩
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  have hstar : star ((atomicKernelContinuousMap z hz).comp onePointCircleSymmCMap) =
      (atomicKernelContinuousMap (conj z) hzc).comp onePointCircleSymmCMap := by
    ext ζ
    simp only [ContinuousMap.star_apply, ContinuousMap.comp_apply,
      atomicKernelContinuousMap_apply, RCLike.star_def, atomicKernel_conj]
  rw [hstar]
  exact Submodule.subset_span ⟨⟨conj z, hzc⟩, rfl⟩

private lemma circlePowCMap_pos_mem_closure (m : ℕ) (hm : 1 ≤ m) :
    circlePowCMap (m : ℤ) ∈ kernelPullbackSpan.topologicalClosure := by
  have hmem := circlePowCMap_neg_mem_closure m hm
  change circlePowCMap (-(m : ℤ)) ∈ closure (kernelPullbackSpan : Set C(Circle, ℂ)) at hmem
  change circlePowCMap (m : ℤ) ∈ closure (kernelPullbackSpan : Set C(Circle, ℂ))
  have hstar_eq : star (circlePowCMap (-(m : ℤ))) = circlePowCMap (m : ℤ) := by
    ext ζ
    have hconjζ : conj (ζ : ℂ) = (ζ : ℂ)⁻¹ := by
      have hmul : conj (ζ : ℂ) * (ζ : ℂ) = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self]
        norm_cast
        exact Circle.normSq_coe _
      exact eq_inv_of_mul_eq_one_left hmul
    simp only [ContinuousMap.star_apply, circlePowCMap_apply, RCLike.star_def, zpow_neg,
      map_inv₀, map_pow, hconjζ, inv_pow, inv_inv, zpow_natCast]
  rw [← hstar_eq]
  rw [Metric.mem_closure_iff] at hmem ⊢
  intro ε hε
  obtain ⟨g, hg, hdist⟩ := hmem ε hε
  refine ⟨star g, star_mem_kernelPullbackSpan hg, ?_⟩
  simpa [dist_eq_norm, ← star_sub] using hdist

private lemma kernelPullbackSpan_topologicalClosure :
    kernelPullbackSpan.topologicalClosure = ⊤ := by
  have hsub : laurentSubmodule ≤ kernelPullbackSpan.topologicalClosure := by
    rw [laurentSubmodule, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases Int.lt_trichotomy k 0 with hk | rfl | hk
    · have hk_neg : 0 ≤ -k := by omega
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk_neg
      have hm1 : 1 ≤ m := by omega
      rw [show k = -(m : ℤ) by omega]
      exact circlePowCMap_neg_mem_closure m hm1
    · have h0 : circlePowCMap 0 = 1 := by ext ζ; simp
      rw [h0]
      exact Submodule.le_topologicalClosure _ one_mem_kernelPullbackSpan
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk.le
      have hm1 : 1 ≤ m := by omega
      rw [hm]
      exact circlePowCMap_pos_mem_closure m hm1
  have hclosed : IsClosed (kernelPullbackSpan.topologicalClosure : Set C(Circle, ℂ)) :=
    kernelPullbackSpan.isClosed_topologicalClosure
  have htop : (laurentStarSubalgebra.topologicalClosure : Set C(Circle, ℂ)) ⊆
      (kernelPullbackSpan.topologicalClosure : Set C(Circle, ℂ)) :=
    closure_minimal hsub hclosed
  rw [laurentStarSubalgebra_topologicalClosure] at htop
  exact eq_top_iff.mpr fun f _ ↦ htop (by simp)

/-- The linear span of the atomic kernel functions $\{s \mapsto \phi_s(z) \mid \mathrm{Im}\,z \neq
0\}$ is dense in $C(\overline{\mathbb{R}}, \mathbb{C})$. -/
theorem dense_span_atomicKernelContinuousMap :
    (Submodule.span ℂ (Set.range fun z : {z : ℂ // z.im ≠ 0} ↦
      atomicKernelContinuousMap z.1 z.2)).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun z : {z : ℂ // z.im ≠ 0} ↦
    atomicKernelContinuousMap z.1 z.2)
  let e : C(OnePoint ℝ, ℂ) ≃L[ℂ] C(Circle, ℂ) :=
    { toFun := fun f ↦ f.comp onePointCircleSymmCMap
      invFun := fun g ↦ g.comp onePointCircleCMap
      left_inv := fun f ↦ by ext s; simp [onePointCircleSymmCMap, onePointCircleCMap]
      right_inv := fun g ↦ by ext ζ; simp [onePointCircleSymmCMap, onePointCircleCMap]
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      continuous_toFun := ContinuousMap.compRightAlgHom_continuous ℂ ℂ onePointCircleSymmCMap
      continuous_invFun := ContinuousMap.compRightAlgHom_continuous ℂ ℂ onePointCircleCMap }
  have hmap : S.map (e : C(OnePoint ℝ, ℂ) →ₗ[ℂ] C(Circle, ℂ)) = kernelPullbackSpan := by
    rw [show S = Submodule.span ℂ _ from rfl, Submodule.map_span]
    congr 1; ext g; simp [e]
  have hcl : S.topologicalClosure.map (e : C(OnePoint ℝ, ℂ) →ₗ[ℂ] C(Circle, ℂ)) = ⊤ := by
    have himg : closure ((e.toHomeomorph) '' (S : Set C(OnePoint ℝ, ℂ))) =
        (e.toHomeomorph) '' closure (S : Set C(OnePoint ℝ, ℂ)) :=
      e.toHomeomorph.isClosedEmbedding.closure_image_eq (S : Set C(OnePoint ℝ, ℂ))
    rw [Submodule.eq_top_iff']
    intro g
    have hc : closure ((e.toHomeomorph) '' (S : Set C(OnePoint ℝ, ℂ))) =
        (kernelPullbackSpan.topologicalClosure : Set C(Circle, ℂ)) := by
      rw [Submodule.topologicalClosure_coe]; congr 1; rw [← hmap]; rfl
    have hmem : g ∈ (e.toHomeomorph) '' closure (S : Set C(OnePoint ℝ, ℂ)) := by
      rw [← himg, hc, kernelPullbackSpan_topologicalClosure]; simp
    obtain ⟨f, hf, rfl⟩ := hmem
    exact ⟨f, hf, rfl⟩
  rw [eq_top_iff]
  intro f _
  have he : e f ∈ S.topologicalClosure.map (e : C(OnePoint ℝ, ℂ) →ₗ[ℂ] C(Circle, ℂ)) :=
    hcl ▸ Submodule.mem_top
  obtain ⟨f', hf', heq⟩ := he
  exact e.injective heq ▸ hf'

/-! ### Weak\* and dual-norm continuity of $M \mapsto \mu_M$ (Theorem 2.4 & Remark 3) -/

private lemma continuous_gl_entry (i j : Fin 2) :
    Continuous fun M : EndomatrixSubmonoid ↦ M.1 i j :=
  ((continuous_apply_apply i j).comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℂ))).comp
    continuous_subtype_val

/-- Continuity of $M \mapsto \phi_M(z)$ on `EndomatrixSubmonoid` for every fixed $z \in
\mathbb{C}_+$. -/
theorem continuous_moebiusMap_apply {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Continuous fun M : EndomatrixSubmonoid ↦ moebiusMap M.1 z := by
  simp_rw [moebiusMap_def]
  refine Continuous.div
    (((continuous_gl_entry 0 0).mul continuous_const).add (continuous_gl_entry 0 1))
    (((continuous_gl_entry 1 0).mul continuous_const).add (continuous_gl_entry 1 1)) ?_
  intro M
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  exact (isEndomatrix_iff.mp hM z hz).1

private lemma differentiableOn_moebiusMap {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M) :
    DifferentiableOn ℂ (moebiusMap M) upperHalfPlaneSet :=
  (isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap).1

private lemma im_moebiusMap_pos {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : 0 < (moebiusMap M z).im :=
  (isEndofunction_iff.mp hM.isEndofunction_moebiusMap).2 z hz

/-- For every fixed $z$ with $\mathrm{Im}\,z \ne 0$, the integral $\int_{\overline{\mathbb{R}}}
\phi_s(z)\,d\mu_M(s)$ varies continuously with $M \in \mathrm{GL}_+(2, \mathbb{C})$. -/
theorem continuous_integral_atomicKernel_moebiusMeasure {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun M : EndomatrixSubmonoid ↦
      ∫ s : OnePoint ℝ, atomicKernel s z ∂(moebiusMeasure M) := by
  have hpos : ∀ {w : ℂ}, w ∈ upperHalfPlaneSet →
      Continuous fun M : EndomatrixSubmonoid ↦
        ∫ s : OnePoint ℝ, atomicKernel s w ∂(moebiusMeasure M) := by
    intro w hw
    have heq : (fun M : EndomatrixSubmonoid ↦
          ∫ s : OnePoint ℝ, atomicKernel s w ∂(moebiusMeasure M)) =
        fun M : EndomatrixSubmonoid ↦
          moebiusMap M.1 w - ((moebiusMap M.1 I).re : ℂ) := by
      ext M
      have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
      have hspec := representingMeasure_spec (differentiableOn_moebiusMap hM)
        (fun u hu ↦ (im_moebiusMap_pos hM hu).le) hw
      rw [← moebiusMeasure_def M, nevanlinnaIntegral_def] at hspec
      rw [hspec]; ring
    rw [heq]
    refine (continuous_moebiusMap_apply hw).sub ?_
    exact Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_moebiusMap_apply (by simp [upperHalfPlaneSet])))
  rcases hz.lt_or_gt with hz_neg | hz_pos
  · have hzc : conj z ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet, hz_neg]
    have heq : (fun M : EndomatrixSubmonoid ↦
          ∫ s : OnePoint ℝ, atomicKernel s z ∂(moebiusMeasure M)) =
        fun M : EndomatrixSubmonoid ↦
          conj (∫ s : OnePoint ℝ, atomicKernel s (conj z) ∂(moebiusMeasure M)) := by
      ext M
      have hcon : (fun s : OnePoint ℝ ↦ atomicKernel s z) =
          fun s : OnePoint ℝ ↦ conj (atomicKernel s (conj z)) := by
        ext s; rw [atomicKernel_conj, Complex.conj_conj]
      rw [hcon, integral_conj]
    rw [heq]
    exact Complex.continuous_conj.comp (hpos hzc)
  · exact hpos hz_pos

/-- Total mass of `moebiusMeasure M` equals $\mathrm{Im}\,\phi_M(i)$ and is continuous in $M$. -/
theorem moebiusMeasure_real_univ (M : EndomatrixSubmonoid) :
    (moebiusMeasure M).real univ = (moebiusMap M.1 I).im := by
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  have hspec := representingMeasure_spec (differentiableOn_moebiusMap hM)
    (fun u hu ↦ (im_moebiusMap_pos hM hu).le) (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)
  rw [← moebiusMeasure_def M] at hspec
  have him := congrArg Complex.im hspec
  simpa [nevanlinnaIntegral_I_im] using him.symm

/-- Continuity of $M \mapsto \int_{\overline{\mathbb{R}}} f\,d\mu_M$ for every $f \in
C(\overline{\mathbb{R}}, \mathbb{C})$. -/
theorem continuous_integral_moebiusMeasure (f : C(OnePoint ℝ, ℂ)) :
    Continuous fun M : EndomatrixSubmonoid ↦ ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M) := by
  let P : Set C(OnePoint ℝ, ℂ) :=
    Set.range fun z : {z : ℂ // z.im ≠ 0} ↦ atomicKernelContinuousMap z.1 z.2
  have hspan_cont : ∀ g ∈ Submodule.span ℂ P,
      Continuous fun M : EndomatrixSubmonoid ↦ ∫ s : OnePoint ℝ, g s ∂(moebiusMeasure M) := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ ↦
        Continuous fun M : EndomatrixSubmonoid ↦ ∫ s : OnePoint ℝ, g s ∂(moebiusMeasure M))
      (fun g hg0 ↦ ?_) (by simp [continuous_const])
      (fun g₁ g₂ _ _ h₁ h₂ ↦ ?_) (fun c g₁ _ h₁ ↦ ?_) hg
    · rcases hg0 with ⟨⟨z, hz⟩, rfl⟩
      simpa [atomicKernelContinuousMap_apply] using
        continuous_integral_atomicKernel_moebiusMeasure hz
    · have heq : (fun M : EndomatrixSubmonoid ↦
            ∫ s : OnePoint ℝ, (g₁ + g₂) s ∂(moebiusMeasure M)) =
          fun M ↦ (∫ s, g₁ s ∂(moebiusMeasure M)) + ∫ s, g₂ s ∂(moebiusMeasure M) := by
        ext M
        exact integral_add (g₁.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
          (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [heq]; exact h₁.add h₂
    · have heq : (fun M : EndomatrixSubmonoid ↦
            ∫ s : OnePoint ℝ, (c • g₁) s ∂(moebiusMeasure M)) =
          fun M ↦ c * ∫ s, g₁ s ∂(moebiusMeasure M) := by
        ext M
        simpa [smul_eq_mul] using
          integral_const_mul c (fun s : OnePoint ℝ ↦ g₁ s) (μ := moebiusMeasure M)
      rw [heq]; exact continuous_const.mul h₁
  rw [continuous_iff_continuousAt]
  intro M₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hmass_cont : Continuous fun M : EndomatrixSubmonoid ↦ (moebiusMeasure M).real univ := by
    simp_rw [moebiusMeasure_real_univ]
    exact Complex.continuous_im.comp (continuous_moebiusMap_apply (by simp [upperHalfPlaneSet]))
  let B : ℝ := (moebiusMeasure M₀).real univ + 1
  have hB_pos : 0 < B := by positivity
  have hU_mass : ∀ᶠ M in 𝓝 M₀, (moebiusMeasure M).real univ < B :=
    (hmass_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  have hcl : f ∈ (Submodule.span ℂ P).topologicalClosure := by
    rw [dense_span_atomicKernelContinuousMap]; exact Submodule.mem_top
  change f ∈ closure (Submodule.span ℂ P : Set C(OnePoint ℝ, ℂ)) at hcl
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨g, hg_mem, hfg⟩ := hcl (ε / (3 * B)) (by positivity)
  have hgf_norm : ‖f - g‖ < ε / (3 * B) := by
    simpa [dist_eq_norm, norm_sub_rev] using hfg
  have hg_ev : ∀ᶠ M in 𝓝 M₀,
      dist (∫ s, g s ∂(moebiusMeasure M)) (∫ s, g s ∂(moebiusMeasure M₀)) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hspan_cont g hg_mem).continuousAt) (ε / 3) (by positivity)
  refine (hU_mass.and hg_ev).mono fun M ⟨hMB, hgM⟩ ↦ ?_
  have hint : ∀ (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] (h : C(OnePoint ℝ, ℂ)),
      ‖∫ s, h s ∂ν‖ ≤ ‖h‖ * ν.real univ := fun ν _ h ↦ by
    calc
      ‖∫ s, h s ∂ν‖ ≤ ∫ s, ‖h s‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : OnePoint ℝ, ‖h‖ ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun s ↦ ContinuousMap.norm_coe_le_norm h s)
      _ = ν.real univ * ‖h‖ := by simp [Measure.real]
      _ = ‖h‖ * ν.real univ := mul_comm _ _
  have hsub_eq : ∀ (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν],
      (∫ s, f s ∂ν) - (∫ s, g s ∂ν) = ∫ s, (f - g) s ∂ν := fun ν _ ↦ by
    rw [← integral_sub
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rfl
  have h1 : ‖(∫ s, f s ∂(moebiusMeasure M)) - (∫ s, g s ∂(moebiusMeasure M))‖ < ε / 3 := by
    rw [hsub_eq]
    calc
      ‖∫ s, (f - g) s ∂(moebiusMeasure M)‖ ≤ ‖f - g‖ * (moebiusMeasure M).real univ :=
        hint _ (f - g)
      _ ≤ ‖f - g‖ * B := mul_le_mul_of_nonneg_left hMB.le (norm_nonneg _)
      _ < (ε / (3 * B)) * B := mul_lt_mul_of_pos_right hgf_norm hB_pos
      _ = ε / 3 := by field_simp [hB_pos.ne']
  have h3 : ‖(∫ s, g s ∂(moebiusMeasure M₀)) - (∫ s, f s ∂(moebiusMeasure M₀))‖ < ε / 3 := by
    rw [norm_sub_rev, hsub_eq]
    calc
      ‖∫ s, (f - g) s ∂(moebiusMeasure M₀)‖ ≤ ‖f - g‖ * (moebiusMeasure M₀).real univ :=
        hint _ (f - g)
      _ ≤ ‖f - g‖ * B := mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _)) (norm_nonneg _)
      _ < (ε / (3 * B)) * B := mul_lt_mul_of_pos_right hgf_norm hB_pos
      _ = ε / 3 := by field_simp [hB_pos.ne']
  have d1 : dist (∫ s, f s ∂(moebiusMeasure M)) (∫ s, g s ∂(moebiusMeasure M)) < ε / 3 := by
    rwa [dist_eq_norm]
  have d3 : dist (∫ s, g s ∂(moebiusMeasure M₀)) (∫ s, f s ∂(moebiusMeasure M₀)) < ε / 3 := by
    rwa [dist_eq_norm]
  calc
    dist (∫ s, f s ∂(moebiusMeasure M)) (∫ s, f s ∂(moebiusMeasure M₀))
      ≤ dist (∫ s, f s ∂(moebiusMeasure M)) (∫ s, g s ∂(moebiusMeasure M)) +
          dist (∫ s, g s ∂(moebiusMeasure M)) (∫ s, f s ∂(moebiusMeasure M₀)) :=
        dist_triangle _ _ _
    _ ≤ dist (∫ s, f s ∂(moebiusMeasure M)) (∫ s, g s ∂(moebiusMeasure M)) +
          (dist (∫ s, g s ∂(moebiusMeasure M)) (∫ s, g s ∂(moebiusMeasure M₀)) +
            dist (∫ s, g s ∂(moebiusMeasure M₀)) (∫ s, f s ∂(moebiusMeasure M₀))) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add d1 (add_lt_add hgM d3)
    _ = ε := by ring

/-- Real-valued version of `continuous_integral_moebiusMeasure`. -/
theorem continuous_integral_moebiusMeasure_real (f : C(OnePoint ℝ, ℝ)) :
    Continuous fun M : EndomatrixSubmonoid ↦ ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M) := by
  let fc : C(OnePoint ℝ, ℂ) := ⟨fun s ↦ (f s : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have heq : (fun M : EndomatrixSubmonoid ↦ ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M)) =
      fun M : EndomatrixSubmonoid ↦ (∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure M)).re := by
    ext M
    have h1 : ∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure M) =
        ((∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h1, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp (continuous_integral_moebiusMeasure fc)

/-- Canonical `StrongDual ℂ C(OnePoint ℝ, ℂ)` functional $f \mapsto \int_{\overline{\mathbb{R}}}
f\,d\mu_M$. -/
def moebiusMeasureDual (M : EndomatrixSubmonoid) : StrongDual ℂ C(OnePoint ℝ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M)
      map_add' := fun f g ↦
        integral_add (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f ↦ by
        simpa [smul_eq_mul] using
          integral_const_mul c (fun s : OnePoint ℝ ↦ f s) (μ := moebiusMeasure M) }
    ((moebiusMeasure M).real univ)
    fun f ↦ by
      calc
        ‖∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M)‖ ≤
            ∫ s : OnePoint ℝ, ‖f s‖ ∂(moebiusMeasure M) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : OnePoint ℝ, ‖f‖ ∂(moebiusMeasure M) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun s ↦ ContinuousMap.norm_coe_le_norm f s)
        _ = (moebiusMeasure M).real univ * ‖f‖ := by simp [Measure.real, mul_comm]

@[simp] theorem moebiusMeasureDual_apply (M : EndomatrixSubmonoid) (f : C(OnePoint ℝ, ℂ)) :
    moebiusMeasureDual M f = ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M) := by
  rw [moebiusMeasureDual]; rfl

/-- Weak\* representative of `moebiusMeasure M` in `WeakDual ℂ C(OnePoint ℝ, ℂ)`. -/
def moebiusMeasureWeakDual (M : EndomatrixSubmonoid) : WeakDual ℂ C(OnePoint ℝ, ℂ) :=
  StrongDual.toWeakDual (moebiusMeasureDual M)

@[simp] theorem moebiusMeasureWeakDual_apply (M : EndomatrixSubmonoid) (f : C(OnePoint ℝ, ℂ)) :
    moebiusMeasureWeakDual M f = ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M) := by
  rw [moebiusMeasureWeakDual, StrongDual.toWeakDual_apply, moebiusMeasureDual_apply]

/-- `moebiusMeasure M` packaged as a `FiniteMeasure (OnePoint ℝ)`. -/
def moebiusFiniteMeasure (M : EndomatrixSubmonoid) : FiniteMeasure (OnePoint ℝ) :=
  ⟨moebiusMeasure M, inferInstance⟩

/-- Weak convergence in `FiniteMeasure (OnePoint ℝ)`:
$M \mapsto \mu_M$ is weakly continuous on $\mathrm{GL}_+(2, \mathbb{C})$. -/
theorem continuous_moebiusMeasure_finiteMeasure : Continuous moebiusFiniteMeasure := by
  rw [continuous_iff_continuousAt]
  intro M₀
  rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simpa [moebiusFiniteMeasure] using
    (continuous_integral_moebiusMeasure_real f.toContinuousMap).continuousAt.tendsto

/-- Weak\* convergence in `WeakDual ℂ C(OnePoint ℝ, ℂ)`:
$M \mapsto \mu_M$ is continuous into the weak\* dual of $C(\overline{\mathbb{R}}, \mathbb{C})$. -/
theorem continuous_moebiusMeasureWeakDual : Continuous moebiusMeasureWeakDual :=
  WeakBilin.continuous_of_continuous_eval (topDualPairing ℂ C(OnePoint ℝ, ℂ)) fun f ↦ by
    change Continuous fun M : EndomatrixSubmonoid ↦ moebiusMeasureDual M f
    simpa [moebiusMeasureDual_apply] using continuous_integral_moebiusMeasure f

private lemma im_div_pos_iff_im_mul_conj_pos' {c d : ℂ} :
    (c ≠ 0 ∧ 0 < (d / c).im) ↔ 0 < (d * conj c).im := by
  constructor
  · rintro ⟨hc, him⟩
    have hnsq : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
    have hdiv : (d / c).im = (d * conj c).im / Complex.normSq c := by
      rw [div_eq_mul_inv, Complex.inv_def]; simp [Complex.mul_im, div_eq_mul_inv]
      field_simp [hnsq.ne']
    rw [hdiv] at him
    exact (div_pos_iff_of_pos_right hnsq).mp him
  · intro him
    have hc : c ≠ 0 := by rintro rfl; simp at him
    have hnsq : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
    have hdiv : (d / c).im = (d * conj c).im / Complex.normSq c := by
      rw [div_eq_mul_inv, Complex.inv_def]; simp [Complex.mul_im, div_eq_mul_inv]
      field_simp [hnsq.ne']
    exact ⟨hc, hdiv ▸ div_pos him hnsq⟩

/-- The subset of endomatrices $M \in \mathrm{GL}_+(2, \mathbb{C})$ with bounded image
$\phi_M(\mathbb{C}_+)$ is open in `EndomatrixSubmonoid`. -/
theorem isOpen_isBounded_image_moebiusMap :
    IsOpen {M : EndomatrixSubmonoid |
      Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)} := by
  have heq : {M : EndomatrixSubmonoid |
        Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)} =
      {M : EndomatrixSubmonoid | 0 < (M.1 1 1 * conj (M.1 1 0)).im} := by
    ext M
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isBounded_image_moebiusMap_iff,
      im_div_pos_iff_im_mul_conj_pos']
  rw [heq]
  refine isOpen_lt continuous_const ?_
  exact Complex.continuous_im.comp
    ((continuous_gl_entry 1 1).mul (Complex.continuous_conj.comp (continuous_gl_entry 1 0)))

private lemma den_ne_zero_of_im_pos {c d : ℂ} (hc : c ≠ 0) (him : 0 < (d / c).im) (x : ℝ) :
    c * (x : ℂ) + d ≠ 0 := fun hx ↦ by
  have hxz : (x : ℂ) + d / c = 0 := by
    calc (x : ℂ) + d / c = (c * (x : ℂ) + d) / c := by field_simp [hc]
      _ = 0 := by rw [hx, zero_div]
  have h0 := congrArg Complex.im hxz
  simp at h0; linarith

private lemma im_moebiusMap_real_nonneg_of_isBounded {M : EndomatrixSubmonoid}
    (hM : Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)) (x : ℝ) :
    0 ≤ (moebiusMap M.1 (x : ℂ)).im := by
  have hM_endo : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  obtain ⟨hc0, hz0⟩ := (isBounded_image_moebiusMap_iff M).mp hM
  have hcont : ContinuousAt (fun y : ℝ ↦ (moebiusMap M.1 ((x : ℂ) + I * (y : ℂ))).im) 0 := by
    refine Complex.continuous_im.continuousAt.comp ?_
    simp_rw [moebiusMap_def]
    refine ContinuousAt.div
      ((continuous_const.mul (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).continuousAt
      ((continuous_const.mul (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal))).add continuous_const).continuousAt
      (by simpa [Complex.ofReal_zero, mul_zero, add_zero] using
        den_ne_zero_of_im_pos hc0 hz0 x)
  have htend : Tendsto (fun y : ℝ ↦ (moebiusMap M.1 ((x : ℂ) + I * (y : ℂ))).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (moebiusMap M.1 (x : ℂ)).im) := by
    simpa using hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦
    (im_moebiusMap_pos hM_endo (by simp [upperHalfPlaneSet, hy])).le)

/-- For any endomatrix $M$ with bounded image $\phi_M(\mathbb{C}_+)$, the representing measure
$\mu_M$ has no atom at $\infty$ and equals $\frac{\mathrm{Im}\,\phi_M(x)}{\pi(1+x^2)}\,dx$ pushed
forward from $\mathbb{R}$ to $\overline{\mathbb{R}}$. -/
theorem moebiusMeasure_eq_withDensity_of_isBounded {M : EndomatrixSubmonoid}
    (hM : Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)) :
    moebiusMeasure M =
      Measure.map ((↑) : ℝ → OnePoint ℝ)
        (volume.withDensity fun x : ℝ ↦
          ENNReal.ofReal ((moebiusMap M.1 (x : ℂ)).im / (Real.pi * (1 + x ^ 2)))) := by
  have hM_endo : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  obtain ⟨hc0, hz0_pos⟩ := (isBounded_image_moebiusMap_iff M).mp hM
  let w₀ : ℂ := M.1 0 0 / M.1 1 0
  let z₀ : ℂ := M.1 1 1 / M.1 1 0
  let r₀ : ℂ := -(M.1 : Matrix (Fin 2) (Fin 2) ℂ).det / (M.1 1 0) ^ 2
  let R : Polynomial ℂ := Polynomial.C r₀
  let D : Polynomial ℂ := Polynomial.X + Polynomial.C z₀
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) h0; simp [D] at this
  have hdeg : R = 0 ∨ R.natDegree < D.natDegree := by
    right; simp [R, D, Polynomial.natDegree_C]
  have hD_roots : ∀ z : ℂ, D.eval z = 0 → z.im < 0 := fun z hz ↦ by
    have hze : z + z₀ = 0 := by simpa [D] using hz
    have hzim := congrArg Complex.im hze
    simp at hzim; linarith
  have hden_ne : ∀ x : ℝ, M.1 1 0 * (x : ℂ) + M.1 1 1 ≠ 0 := den_ne_zero_of_im_pos hc0 hz0_pos
  let φ₂ : ℂ → ℂ := fun z ↦ ((0 : ℝ) : ℂ) * z + ((w₀.re : ℂ) + I * (w₀.im : ℂ)) +
    (∑ s ∈ (∅ : Finset ℝ), ((0 : ℝ) : ℂ) / ((s : ℂ) - z)) + ratEval R D z
  have hphi_eq : ∀ z : ℂ, M.1 1 0 * z + M.1 1 1 ≠ 0 → moebiusMap M.1 z = φ₂ z := fun z hz ↦ by
    have hw₀ : ((0 : ℝ) : ℂ) * z + ((w₀.re : ℂ) + I * (w₀.im : ℂ)) = w₀ := by
      rw [Complex.ofReal_zero, zero_mul, zero_add, mul_comm I, Complex.re_add_im]
    dsimp only [φ₂]
    rw [moebiusMap_def, ratEval_def]
    simp only [Finset.sum_empty, add_zero]
    rw [hw₀]
    simp only [R, D, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, w₀, z₀, r₀,
      Matrix.det_fin_two]
    have hcz : M.1 1 0 * (z + M.1 1 1 / M.1 1 0) = M.1 1 0 * z + M.1 1 1 := by
      rw [mul_add, mul_div_cancel₀ _ hc0]
    rw [div_div, sq, mul_assoc, hcz, div_add_div _ _ hc0 (mul_ne_zero hc0 hz),
      div_eq_div_iff hz (mul_ne_zero hc0 (mul_ne_zero hc0 hz))]
    ring
  have hc_le : -sInf (Set.range fun x : ℝ ↦ (ratEval R D (x : ℂ)).im) ≤ w₀.im := by
    have hle : -(w₀.im) ≤ sInf (Set.range fun x : ℝ ↦ (ratEval R D (x : ℂ)).im) := by
      refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩
      have hre := congrArg Complex.im (hphi_eq (x : ℂ) (hden_ne x))
      simp only [φ₂, Finset.sum_empty, add_zero, zero_mul, zero_add, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
        Complex.ofReal_re, one_mul] at hre
      linarith [im_moebiusMap_real_nonneg_of_isBounded hM x]
    linarith
  have hrep := representingMeasure_nonreal_rational (a := 0) (b := w₀.re) (c := w₀.im) le_rfl
    (S := ∅) (res := fun _ ↦ 0) (fun _ hx ↦ by simp at hx) hD_ne hdeg hD_roots hc_le
  have hmeas_eq : representingMeasure (moebiusMap M.1) = representingMeasure φ₂ := by
    refine eq_representingMeasure_of_eq (α := (moebiusMap M.1 I).re) fun z hz ↦ ?_
    have hφ2_diff : DifferentiableOn ℂ φ₂ upperHalfPlaneSet :=
      (differentiableOn_moebiusMap hM_endo).congr fun w hw ↦
        (hphi_eq w (isEndomatrix_iff.mp hM_endo w hw).1).symm
    have hφ2_im : ∀ w ∈ upperHalfPlaneSet, 0 ≤ (φ₂ w).im := fun w hw ↦ by
      rw [← hphi_eq w (isEndomatrix_iff.mp hM_endo w hw).1]
      exact (im_moebiusMap_pos hM_endo hw).le
    have hspec2 := representingMeasure_spec hφ2_diff hφ2_im hz
    have hreI : (moebiusMap M.1 I).re = (φ₂ I).re := by
      rw [hphi_eq I (isEndomatrix_iff.mp hM_endo I (by simp [upperHalfPlaneSet])).1]
    rw [hphi_eq z (isEndomatrix_iff.mp hM_endo z hz).1, hreI]
    exact hspec2
  rw [moebiusMeasure_def, hmeas_eq, hrep]
  simp only [ENNReal.ofReal_zero, zero_smul, Finset.sum_empty, add_zero, zero_add]
  congr 2; funext x; congr 1
  have hre := congrArg Complex.im (hphi_eq (x : ℂ) (hden_ne x))
  simp only [φ₂, Finset.sum_empty, add_zero, zero_mul, zero_add, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_re,
    one_mul] at hre
  rw [hre]

private lemma secondCountableTopology_endomatrixSubmonoid :
    SecondCountableTopology EndomatrixSubmonoid := by
  let eM : Matrix (Fin 2) (Fin 2) ℂ ≃ₜ (Fin 2 → Fin 2 → ℂ) := Homeomorph.refl _
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    eM.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact (Units.isEmbedding_embedProduct.comp
    Topology.IsEmbedding.subtypeVal).secondCountableTopology

private lemma continuous_moebiusMap_im_of_isBounded (N : EndomatrixSubmonoid)
    (hN : Bornology.IsBounded (moebiusMap N.1 '' upperHalfPlaneSet)) :
    Continuous fun x : ℝ ↦ (moebiusMap N.1 (x : ℂ)).im := by
  obtain ⟨hcN, hzN⟩ := (isBounded_image_moebiusMap_iff N).mp hN
  refine Complex.continuous_im.comp ?_
  simp_rw [moebiusMap_def]
  exact ((continuous_const.mul Complex.continuous_ofReal).add continuous_const).div
    ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
    (den_ne_zero_of_im_pos hcN hzN)

private lemma integral_moebiusMeasure_eq_of_isBounded (N : EndomatrixSubmonoid)
    (hN : Bornology.IsBounded (moebiusMap N.1 '' upperHalfPlaneSet))
    {K : ℝ} (hNK : ∀ x : ℝ, |(moebiusMap N.1 (x : ℂ)).im| ≤ K) (f : C(OnePoint ℝ, ℂ)) :
    ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure N) =
      ∫ x : ℝ, f (x : OnePoint ℝ) *
        (((moebiusMap N.1 (x : ℂ)).im / (Real.pi * (1 + x ^ 2)) : ℝ) : ℂ) := by
  let dN : ℝ → ℝ := fun x ↦ (moebiusMap N.1 (x : ℂ)).im / (Real.pi * (1 + x ^ 2))
  have hdN_cont : Continuous dN :=
    (continuous_moebiusMap_im_of_isBounded N hN).div (by fun_prop) fun _ ↦ by positivity
  have hdN_nn : ∀ x : ℝ, 0 ≤ dN x := fun x ↦
    div_nonneg (im_moebiusMap_real_nonneg_of_isBounded hN x) (by positivity)
  have hdN_int : Integrable dN volume := by
    refine (integrable_inv_one_add_sq.const_mul (K / Real.pi)).mono'
      hdN_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hdN_nn x)]
    have hden_pos : 0 < Real.pi * (1 + x ^ 2) := by positivity
    calc
      dN x ≤ |(moebiusMap N.1 (x : ℂ)).im| / (Real.pi * (1 + x ^ 2)) :=
        div_le_div_of_nonneg_right (le_abs_self _) hden_pos.le
      _ ≤ K / (Real.pi * (1 + x ^ 2)) := div_le_div_of_nonneg_right (hNK x) hden_pos.le
      _ = (K / Real.pi) * (1 + x ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hfin : IsFiniteMeasure (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (dN x)) :=
    isFiniteMeasure_withDensity_ofReal hdN_int.hasFiniteIntegral
  rw [moebiusMeasure_eq_withDensity_of_isBounded hN,
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.integral_map]
  rw [integral_withDensity_eq_integral_toReal_smul (hdN_cont.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [dN]
  rw [ENNReal.toReal_ofReal (hdN_nn x), Complex.real_smul, mul_comm]

private lemma integrable_mul_moebiusMap_im_of_isBounded (N : EndomatrixSubmonoid)
    (hN : Bornology.IsBounded (moebiusMap N.1 '' upperHalfPlaneSet))
    {K : ℝ} (hNK : ∀ x : ℝ, |(moebiusMap N.1 (x : ℂ)).im| ≤ K) (f : C(OnePoint ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ f (x : OnePoint ℝ) *
      (((moebiusMap N.1 (x : ℂ)).im / (Real.pi * (1 + x ^ 2)) : ℝ) : ℂ)) volume := by
  refine (integrable_inv_one_add_sq.const_mul (‖f‖ * K / Real.pi)).mono' ?_
    (ae_of_all _ fun x ↦ ?_)
  · refine ((f.continuous.comp OnePoint.continuous_coe).mul (Complex.continuous_ofReal.comp
      ((continuous_moebiusMap_im_of_isBounded N hN).div (by fun_prop)
        fun _ ↦ by positivity))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < Real.pi * (1 + x ^ 2))]
    calc
      ‖f (x : OnePoint ℝ)‖ * (|(moebiusMap N.1 (x : ℂ)).im| / (Real.pi * (1 + x ^ 2)))
        ≤ ‖f‖ * (K / (Real.pi * (1 + x ^ 2))) :=
          mul_le_mul (ContinuousMap.norm_coe_le_norm f _)
            (div_le_div_of_nonneg_right (hNK x) (by positivity)) (by positivity) (norm_nonneg _)
      _ = (‖f‖ * K / Real.pi) * (1 + x ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Dual-norm continuity of $M \mapsto \mu_M$ into `StrongDual ℂ C(OnePoint ℝ, ℂ)` on the open
locus of endomatrices $M$ with bounded image $\phi_M(\mathbb{C}_+)$. -/
theorem continuousOn_moebiusMeasureDual_isBounded :
    ContinuousOn moebiusMeasureDual
      {M : EndomatrixSubmonoid | Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)} := by
  let U : Set EndomatrixSubmonoid :=
    {M : EndomatrixSubmonoid | Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)}
  have : SecondCountableTopology EndomatrixSubmonoid :=
    secondCountableTopology_endomatrixSubmonoid
  rw [isOpen_isBounded_image_moebiusMap.continuousOn_iff]
  intro M₀ hM₀
  have : (𝓝 M₀).IsCountablyGenerated := inferInstance
  obtain ⟨hc0, hz0_pos⟩ := (isBounded_image_moebiusMap_iff M₀).mp hM₀
  let η : ℝ := (M₀.1 1 1 / M₀.1 1 0).im / 2
  have hη_pos : 0 < η := half_pos hz0_pos
  have hcont_c : Continuous fun M : EndomatrixSubmonoid ↦ M.1 1 0 := continuous_gl_entry 1 0
  have hcont_a : Continuous fun M : EndomatrixSubmonoid ↦ M.1 0 0 := continuous_gl_entry 0 0
  have hcont_d : Continuous fun M : EndomatrixSubmonoid ↦ M.1 1 1 := continuous_gl_entry 1 1
  have hcont_b : Continuous fun M : EndomatrixSubmonoid ↦ M.1 0 1 := continuous_gl_entry 0 1
  have hcont_det : Continuous fun M : EndomatrixSubmonoid ↦
      (M.1 : Matrix (Fin 2) (Fin 2) ℂ).det := by
    simp_rw [Matrix.det_fin_two]
    exact ((hcont_a.mul hcont_d).sub (hcont_b.mul hcont_c))
  have hev_U : ∀ᶠ M in 𝓝 M₀, M ∈ U := isOpen_isBounded_image_moebiusMap.mem_nhds hM₀
  have hev_c : ∀ᶠ M in 𝓝 M₀, M.1 1 0 ≠ 0 := hcont_c.continuousAt.eventually_ne hc0
  have hev_z0 : ∀ᶠ M in 𝓝 M₀, η < (M.1 1 1 / M.1 1 0).im := by
    have hcont_im : ContinuousAt (fun M : EndomatrixSubmonoid ↦ (M.1 1 1 / M.1 1 0).im) M₀ :=
      Complex.continuous_im.continuousAt.comp (hcont_d.continuousAt.div hcont_c.continuousAt hc0)
    exact hcont_im.eventually (lt_mem_nhds (show η < (M₀.1 1 1 / M₀.1 1 0).im by
      dsimp only [η]; linarith))
  have hev_w0 : ∀ᶠ M in 𝓝 M₀, ‖M.1 0 0 / M.1 1 0‖ < ‖M₀.1 0 0 / M₀.1 1 0‖ + 1 :=
    (hcont_a.continuousAt.div hcont_c.continuousAt hc0).norm.eventually (gt_mem_nhds (lt_add_one _))
  have hev_r0 : ∀ᶠ M in 𝓝 M₀,
      ‖(M.1 : Matrix (Fin 2) (Fin 2) ℂ).det / (M.1 1 0) ^ 2‖ <
        ‖(M₀.1 : Matrix (Fin 2) (Fin 2) ℂ).det / (M₀.1 1 0) ^ 2‖ + 1 :=
    (hcont_det.continuousAt.div (hcont_c.continuousAt.pow 2) (pow_ne_zero 2 hc0)).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  let K : ℝ := (‖M₀.1 0 0 / M₀.1 1 0‖ + 1) +
    (‖(M₀.1 : Matrix (Fin 2) (Fin 2) ℂ).det / (M₀.1 1 0) ^ 2‖ + 1) / η
  have hK_pos : 0 < K := by positivity
  have hev_bd : ∀ᶠ M in 𝓝 M₀, M ∈ U ∧ ∀ x : ℝ, |(moebiusMap M.1 (x : ℂ)).im| ≤ K := by
    refine (hev_U.and (hev_c.and (hev_z0.and (hev_w0.and hev_r0)))).mono fun M h ↦ ?_
    rcases h with ⟨hMU, hMc, hMz0, hMw0, hMr0⟩
    refine ⟨hMU, fun x ↦ ?_⟩
    have hden_ne : M.1 1 0 * (x : ℂ) + M.1 1 1 ≠ 0 :=
      den_ne_zero_of_im_pos hMc (lt_trans hη_pos hMz0) x
    have hsplit : moebiusMap M.1 (x : ℂ) =
        M.1 0 0 / M.1 1 0 +
          (-(M.1 : Matrix (Fin 2) (Fin 2) ℂ).det / (M.1 1 0) ^ 2) /
            ((x : ℂ) + M.1 1 1 / M.1 1 0) := by
      rw [moebiusMap_def, Matrix.det_fin_two]
      have hcz : M.1 1 0 * ((x : ℂ) + M.1 1 1 / M.1 1 0) = M.1 1 0 * (x : ℂ) + M.1 1 1 := by
        rw [mul_add, mul_div_cancel₀ _ hMc]
      rw [div_div, sq, mul_assoc, hcz, div_add_div _ _ hMc (mul_ne_zero hMc hden_ne),
        div_eq_div_iff hden_ne (mul_ne_zero hMc (mul_ne_zero hMc hden_ne))]
      ring
    have hnorm_den : η ≤ ‖(x : ℂ) + M.1 1 1 / M.1 1 0‖ := by
      have him_eq : ((x : ℂ) + M.1 1 1 / M.1 1 0).im = (M.1 1 1 / M.1 1 0).im := by simp
      calc
        η ≤ (M.1 1 1 / M.1 1 0).im := hMz0.le
        _ ≤ |((x : ℂ) + M.1 1 1 / M.1 1 0).im| := him_eq ▸ le_abs_self _
        _ ≤ ‖(x : ℂ) + M.1 1 1 / M.1 1 0‖ := Complex.abs_im_le_norm _
    calc
      |(moebiusMap M.1 (x : ℂ)).im| ≤ ‖moebiusMap M.1 (x : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖M.1 0 0 / M.1 1 0‖ +
            ‖-(M.1 : Matrix (Fin 2) (Fin 2) ℂ).det / (M.1 1 0) ^ 2‖ /
              ‖(x : ℂ) + M.1 1 1 / M.1 1 0‖ := by
          rw [hsplit, ← norm_div]
          exact norm_add_le _ _
      _ ≤ (‖M₀.1 0 0 / M₀.1 1 0‖ + 1) +
            (‖(M₀.1 : Matrix (Fin 2) (Fin 2) ℂ).det / (M₀.1 1 0) ^ 2‖ + 1) / η := by
          refine add_le_add hMw0.le ?_
          rw [neg_div, norm_neg]
          exact div_le_div₀ (by positivity) hMr0.le hη_pos hnorm_den
  have hM₀_bd : ∀ x : ℝ, |(moebiusMap M₀.1 (x : ℂ)).im| ≤ K := (mem_of_mem_nhds hev_bd).2
  let bound : ℝ → ℝ := fun x ↦ (2 * K / Real.pi) * (1 + x ^ 2)⁻¹
  have hbound_int : Integrable bound volume := integrable_inv_one_add_sq.const_mul _
  let F : EndomatrixSubmonoid → ℝ → ℝ := fun M x ↦
    |(moebiusMap M.1 (x : ℂ)).im - (moebiusMap M₀.1 (x : ℂ)).im| / (Real.pi * (1 + x ^ 2))
  have hF_cont : ∀ M ∈ U, Continuous (F M) := fun M hMU ↦
    (((continuous_moebiusMap_im_of_isBounded M hMU).sub
      (continuous_moebiusMap_im_of_isBounded M₀ hM₀)).abs).div (by fun_prop)
      fun _ ↦ by positivity
  have hF_meas : ∀ᶠ M in 𝓝 M₀, AEStronglyMeasurable (F M) volume :=
    hev_bd.mono fun M ⟨hMU, _⟩ ↦ (hF_cont M hMU).aestronglyMeasurable
  have hF_bound : ∀ᶠ M in 𝓝 M₀, ∀ᵐ x ∂volume, ‖F M x‖ ≤ bound x := by
    refine hev_bd.mono fun M ⟨_, hMK⟩ ↦ ae_of_all _ fun x ↦ ?_
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (by positivity))]
    calc
      |(moebiusMap M.1 (x : ℂ)).im - (moebiusMap M₀.1 (x : ℂ)).im| / (Real.pi * (1 + x ^ 2))
        ≤ (|(moebiusMap M.1 (x : ℂ)).im| + |(moebiusMap M₀.1 (x : ℂ)).im|) /
            (Real.pi * (1 + x ^ 2)) :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
      _ ≤ (K + K) / (Real.pi * (1 + x ^ 2)) :=
          div_le_div_of_nonneg_right (add_le_add (hMK x) (hM₀_bd x)) (by positivity)
      _ = (2 * K / Real.pi) * (1 + x ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun M ↦ F M x) (𝓝 M₀) (𝓝 0) := by
    refine ae_of_all _ fun x ↦ ?_
    have hcont_x : ContinuousAt (fun M : EndomatrixSubmonoid ↦ (moebiusMap M.1 (x : ℂ)).im) M₀ := by
      refine Complex.continuous_im.continuousAt.comp ?_
      simp_rw [moebiusMap_def]
      exact ContinuousAt.div
        (((hcont_a.continuousAt).mul continuousAt_const).add hcont_b.continuousAt)
        (((hcont_c.continuousAt).mul continuousAt_const).add hcont_d.continuousAt)
        (den_ne_zero_of_im_pos hc0 hz0_pos x)
    have hcont_F : ContinuousAt (fun M : EndomatrixSubmonoid ↦ F M x) M₀ :=
      ((hcont_x.sub continuousAt_const).abs).div continuousAt_const (by positivity)
    simpa [F] using hcont_F.tendsto
  have htend_int : Tendsto (fun M : EndomatrixSubmonoid ↦ ∫ x : ℝ, F M x) (𝓝 M₀) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
      hbound_int hF_lim
  have hnorm_le : ∀ᶠ M in 𝓝 M₀,
      ‖moebiusMeasureDual M - moebiusMeasureDual M₀‖ ≤ ∫ x : ℝ, F M x := by
    refine hev_bd.mono fun M ⟨hMU, hMK⟩ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦
      div_nonneg (abs_nonneg _) (by positivity)) fun f ↦ ?_
    have hdiff_eq : (moebiusMeasureDual M - moebiusMeasureDual M₀) f =
        ∫ x : ℝ, f (x : OnePoint ℝ) *
          ((((moebiusMap M.1 (x : ℂ)).im - (moebiusMap M₀.1 (x : ℂ)).im) /
            (Real.pi * (1 + x ^ 2)) : ℝ) : ℂ) := by
      simp only [sub_apply, moebiusMeasureDual_apply]
      rw [integral_moebiusMeasure_eq_of_isBounded M hMU hMK f,
        integral_moebiusMeasure_eq_of_isBounded M₀ hM₀ hM₀_bd f,
        ← integral_sub (integrable_mul_moebiusMap_im_of_isBounded M hMU hMK f)
          (integrable_mul_moebiusMap_im_of_isBounded M₀ hM₀ hM₀_bd f)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      push_cast; ring
    have hF_int : Integrable (fun x : ℝ ↦ F M x * ‖f‖) volume :=
      (hbound_int.mul_const ‖f‖).mono' ((hF_cont M hMU).mul_const _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity))
            (norm_nonneg _))]
          calc
            F M x * ‖f‖ ≤ bound x * ‖f‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              dsimp only [F, bound]
              calc
                |(moebiusMap M.1 (x : ℂ)).im - (moebiusMap M₀.1 (x : ℂ)).im| /
                    (Real.pi * (1 + x ^ 2))
                  ≤ (K + K) / (Real.pi * (1 + x ^ 2)) :=
                    div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hMK x) (hM₀_bd x)))
                      (by positivity)
                _ = (2 * K / Real.pi) * (1 + x ^ 2)⁻¹ := by
                  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring)
    calc
      ‖(moebiusMeasureDual M - moebiusMeasureDual M₀) f‖
        = ‖∫ x : ℝ, f (x : OnePoint ℝ) *
            ((((moebiusMap M.1 (x : ℂ)).im - (moebiusMap M₀.1 (x : ℂ)).im) /
              (Real.pi * (1 + x ^ 2)) : ℝ) : ℂ)‖ := by rw [hdiff_eq]
      _ ≤ ∫ x : ℝ, ‖f (x : OnePoint ℝ) *
            ((((moebiusMap M.1 (x : ℂ)).im - (moebiusMap M₀.1 (x : ℂ)).im) /
              (Real.pi * (1 + x ^ 2)) : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, F M x * ‖f‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hF_int
          (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : 0 < Real.pi * (1 + x ^ 2))]
        dsimp only [F]
        rw [mul_comm (F M x) ‖f‖]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _) (by positivity)
      _ = (∫ x : ℝ, F M x) * ‖f‖ := integral_mul_const _ _
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  refine ((Metric.tendsto_nhds.mp htend_int ε hε).and hnorm_le).mono fun M ⟨hdist, hle⟩ ↦ ?_
  have hlt : ∫ x : ℝ, F M x < ε := by
    have hnn : 0 ≤ ∫ x : ℝ, F M x :=
      integral_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (by positivity)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hdist
  calc
    dist (moebiusMeasureDual M) (moebiusMeasureDual M₀)
      = ‖moebiusMeasureDual M - moebiusMeasureDual M₀‖ := dist_eq_norm _ _
    _ < ε := hle.trans_lt hlt

private def epsTiltMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, I * (ε : ℂ); -(I * (ε : ℂ)), 1]

private lemma epsTiltMatrix_det {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (epsTiltMatrix ε).det ≠ 0 := by
  simp only [epsTiltMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
  have h_eq : (1 : ℂ) - I * (ε : ℂ) * -(I * (ε : ℂ)) = ((1 - ε ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc
      (1 : ℂ) - I * (ε : ℂ) * -(I * (ε : ℂ)) = 1 + (I ^ 2) * (ε : ℂ) ^ 2 := by ring
      _ = 1 - (ε : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [h_eq]
  exact Complex.ofReal_ne_zero.mpr (by nlinarith)

private noncomputable def epsTiltGL (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mk' (epsTiltMatrix ε)
    (invertibleOfNonzero (epsTiltMatrix_det hε0 hε1))

private lemma epsTiltGL_mem_endomatrixSubmonoid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    epsTiltGL ε hε0 hε1 ∈ EndomatrixSubmonoid := by
  rw [mem_endomatrixSubmonoid_iff, isEndomatrix_iff]
  intro z hz
  have hzim : 0 < z.im := hz
  have hden : (epsTiltGL ε hε0 hε1) 1 0 * z + (epsTiltGL ε hε0 hε1) 1 1 =
      -(I * (ε : ℂ)) * z + 1 := by
    simp [epsTiltGL, epsTiltMatrix]
  have hden_ne : (epsTiltGL ε hε0 hε1) 1 0 * z + (epsTiltGL ε hε0 hε1) 1 1 ≠ 0 := by
    rw [hden]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, one_mul,
      neg_mul, Complex.one_re, Complex.zero_re] at hre
    nlinarith
  have hnum : (epsTiltGL ε hε0 hε1) 0 0 * z + (epsTiltGL ε hε0 hε1) 0 1 = z + I * (ε : ℂ) := by
    simp [epsTiltGL, epsTiltMatrix]
  refine ⟨hden_ne, ?_⟩
  rw [moebiusMap_def, hnum, hden, upperHalfPlaneSet, Set.mem_ofPred_eq]
  refine (im_div_pos_iff_im_mul_conj_pos'.mpr ?_).2
  have him : ((z + I * (ε : ℂ)) * conj (-(I * (ε : ℂ)) * z + 1)).im =
      z.im * (1 + ε ^ 2) + ε * (1 + z.re ^ 2 + z.im ^ 2) := by
    simp only [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [him]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private noncomputable def epsTiltEndomatrix (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    EndomatrixSubmonoid :=
  ⟨epsTiltGL ε hε0 hε1, epsTiltGL_mem_endomatrixSubmonoid hε0 hε1⟩

/-- Every unbounded-image endomatrix $M \in \mathrm{GL}_+(2, \mathbb{C})$ (equivalently
every $M$ whose representing measure $\mu_M$ has an atom) is a point of discontinuity of
$M \mapsto \mu_M$ in the dual norm on `StrongDual ℂ C(OnePoint ℝ, ℂ)`. -/
theorem not_continuousAt_moebiusMeasureDual_of_not_isBounded {M : EndomatrixSubmonoid}
    (hM : ¬ Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)) :
    ¬ ContinuousAt moebiusMeasureDual M := by
  have htfae := moebiusMeasure_hasAtom_tfae M
  obtain ⟨s₀, hs₀⟩ := (htfae.out 1 2).mpr hM
  have hfinM : IsFiniteMeasure (moebiusMeasure M) := inferInstance
  have ha_pos : 0 < (moebiusMeasure M).real {s₀} := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr hs₀, measure_lt_top _ _⟩
  let a : ℝ := (moebiusMeasure M).real {s₀}
  have hnorm_lower : ∀ N : EndomatrixSubmonoid, moebiusMeasure N {s₀} = 0 →
      a / 2 ≤ ‖moebiusMeasureDual N - moebiusMeasureDual M‖ := by
    intro N hN0
    let ζ₀ : Circle := onePointRealHomeomorphCircle s₀
    let B : ℕ → Set (OnePoint ℝ) := fun n ↦
      {s : OnePoint ℝ | dist (onePointRealHomeomorphCircle s) ζ₀ ≤ 1 / ((n : ℝ) + 1)}
    have hB_mble : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
      (isClosed_le (continuous_dist.comp (onePointRealHomeomorphCircle.continuous.prodMk
        continuous_const)) continuous_const).measurableSet
    have hB_anti : Antitone B := fun m n hmn s hs ↦
      le_trans hs (one_div_le_one_div_of_le (show (0 : ℝ) < (m : ℝ) + 1 by positivity) (by gcongr))
    have hB_inter : (⋂ n : ℕ, B n) = {s₀} := by
      ext s
      simp only [mem_iInter, mem_singleton_iff, B, Set.mem_ofPred_eq]
      constructor
      · intro hs
        have hle0 : dist (onePointRealHomeomorphCircle s) ζ₀ ≤ 0 := by
          refine le_of_tendsto_of_tendsto tendsto_const_nhds ?_
            (eventually_atTop.mpr ⟨0, fun n _ ↦ hs n⟩)
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact onePointRealHomeomorphCircle.injective (dist_le_zero.mp hle0)
      · rintro rfl n; simp only [ζ₀, dist_self]; positivity
    have htend_N : Tendsto (fun n : ℕ ↦ moebiusMeasure N (B n)) atTop
        (𝓝 (moebiusMeasure N {s₀})) := by
      rw [← hB_inter]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hB_mble n).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top (moebiusMeasure N) (B 0)⟩
    rw [hN0] at htend_N
    obtain ⟨n, hn⟩ := (htend_N.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos ha_pos)))).exists
    let f : C(OnePoint ℝ, ℝ) :=
      { toFun := fun s ↦ max 0 (1 - ((n : ℝ) + 1) * dist (onePointRealHomeomorphCircle s) ζ₀)
        continuous_toFun := continuous_const.max (continuous_const.sub (continuous_const.mul
          (continuous_dist.comp (onePointRealHomeomorphCircle.continuous.prodMk
            continuous_const)))) }
    let fc : C(OnePoint ℝ, ℂ) := ⟨fun s ↦ (f s : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hf_range : ∀ s : OnePoint ℝ, 0 ≤ f s ∧ f s ≤ 1 := fun s ↦ by
      have hmul : 0 ≤ ((n : ℝ) + 1) * dist (onePointRealHomeomorphCircle s) ζ₀ :=
        mul_nonneg (by positivity) dist_nonneg
      exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    have hfc_norm : ‖fc‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro s
      rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg (hf_range s).1]
      exact (hf_range s).2
    have hfc_s0 : f s₀ = 1 := by simp [f, ζ₀]
    have hsupp_f : ∀ s : OnePoint ℝ, s ∉ B n → f s = 0 := fun s hs ↦ by
      dsimp only [B, Set.mem_ofPred_eq] at hs
      rw [not_le] at hs
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul : 1 < ((n : ℝ) + 1) * dist (onePointRealHomeomorphCircle s) ζ₀ := by
        calc
          1 = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp [hpos.ne']
          _ < ((n : ℝ) + 1) * dist (onePointRealHomeomorphCircle s) ζ₀ :=
            mul_lt_mul_of_pos_left hs hpos
      exact max_eq_left (by linarith)
    have hM_ge : a ≤ (∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure M)).re := by
      have h1 : (∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure M)).re =
          ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M) := by
        simp only [fc, ContinuousMap.coe_mk]; rw [integral_complex_ofReal, Complex.ofReal_re]
      rw [h1]
      have hmono : ∫ s : OnePoint ℝ, ({s₀} : Set (OnePoint ℝ)).indicator (fun _ ↦ (1 : ℝ)) s
          ∂(moebiusMeasure M) ≤ ∫ s : OnePoint ℝ, f s ∂(moebiusMeasure M) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun s ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ae_of_all _ fun s ↦ ?_)
        by_cases hs : s = s₀
        · subst hs; simp [hfc_s0]
        · simp [hs, (hf_range s).1]
      have hind : ∫ s : OnePoint ℝ, ({s₀} : Set (OnePoint ℝ)).indicator (fun _ ↦ (1 : ℝ)) s
          ∂(moebiusMeasure M) = a := by
        rw [integral_indicator (measurableSet_singleton s₀), setIntegral_const, smul_eq_mul,
          mul_one]
      exact hind ▸ hmono
    have hN_le : ‖∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure N)‖ < a / 2 := by
      have hbound : ‖∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure N)‖ ≤
          ∫ s : OnePoint ℝ, (B n).indicator (fun _ ↦ (1 : ℝ)) s ∂(moebiusMeasure N) := by
        calc
          ‖∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure N)‖ ≤
              ∫ s : OnePoint ℝ, ‖fc s‖ ∂(moebiusMeasure N) := norm_integral_le_integral_norm _
          _ ≤ ∫ s : OnePoint ℝ, (B n).indicator (fun _ ↦ (1 : ℝ)) s ∂(moebiusMeasure N) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrable_const (1 : ℝ)).indicator (hB_mble n)) (ae_of_all _ fun s ↦ ?_)
            by_cases hs : s ∈ B n
            · rw [Set.indicator_of_mem hs]
              simp only [fc, ContinuousMap.coe_mk, Complex.norm_real,
                Real.norm_of_nonneg (hf_range s).1]
              exact (hf_range s).2
            · rw [Set.indicator_of_notMem hs]
              simp only [fc, ContinuousMap.coe_mk, hsupp_f s hs, Complex.ofReal_zero, norm_zero,
                le_rfl]
      have hindN : ∫ s : OnePoint ℝ, (B n).indicator (fun _ ↦ (1 : ℝ)) s ∂(moebiusMeasure N) =
          (moebiusMeasure N).real (B n) := by
        rw [integral_indicator (hB_mble n), setIntegral_const, smul_eq_mul, mul_one]
      have hltN : (moebiusMeasure N).real (B n) < a / 2 := by
        rw [Measure.real, ← ENNReal.ofReal_lt_ofReal_iff (half_pos ha_pos),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact hn
      exact hbound.trans_lt (hindN ▸ hltN)
    have hdiff_ge : a / 2 ≤ ‖(moebiusMeasureDual N - moebiusMeasureDual M) fc‖ := by
      have hre_ge : a / 2 ≤ ((moebiusMeasureDual M - moebiusMeasureDual N) fc).re := by
        simp only [sub_apply, moebiusMeasureDual_apply, Complex.sub_re]
        have hreN : (∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure N)).re ≤
            ‖∫ s : OnePoint ℝ, fc s ∂(moebiusMeasure N)‖ :=
          (abs_le.mp (Complex.abs_re_le_norm _)).2
        linarith
      calc
        a / 2 ≤ |((moebiusMeasureDual M - moebiusMeasureDual N) fc).re| :=
          hre_ge.trans (le_abs_self _)
        _ ≤ ‖(moebiusMeasureDual M - moebiusMeasureDual N) fc‖ := Complex.abs_re_le_norm _
        _ = ‖(moebiusMeasureDual N - moebiusMeasureDual M) fc‖ := by
          rw [← norm_neg]; congr 1; simp [neg_sub]
    calc
      a / 2 ≤ ‖(moebiusMeasureDual N - moebiusMeasureDual M) fc‖ := hdiff_ge
      _ ≤ ‖moebiusMeasureDual N - moebiusMeasureDual M‖ * ‖fc‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖moebiusMeasureDual N - moebiusMeasureDual M‖ * 1 :=
        mul_le_mul_of_nonneg_left hfc_norm (norm_nonneg _)
      _ = ‖moebiusMeasureDual N - moebiusMeasureDual M‖ := mul_one _
  intro hcont
  let εk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hεk0 : ∀ k, 0 < εk k := fun k ↦ by positivity
  have hεk1 : ∀ k, εk k < 1 := fun k ↦ by dsimp only [εk]; rw [div_lt_one (by positivity)]; linarith
  have hzero : Tendsto εk atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun k ↦ ?_
    dsimp only [Function.comp_def, εk]; congr 1; push_cast; ring
  have hzeroC : Tendsto (fun k ↦ (εk k : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hzero
  have htend_tilt : Tendsto (fun k : ℕ ↦ M * epsTiltEndomatrix (εk k) (hεk0 k) (hεk1 k))
      atTop (𝓝 M) := by
    have hgl_tend : Tendsto (fun k : ℕ ↦ epsTiltGL (εk k) (hεk0 k) (hεk1 k))
        atTop (𝓝 (1 : GL (Fin 2) ℂ)) := by
      simp only [Units.isEmbedding_embedProduct.tendsto_nhds_iff, Units.embedProduct_apply,
        Function.comp_def, Prod.tendsto_iff,
        MulOpposite.opHomeomorph.symm.isInducing.tendsto_nhds_iff,
        MulOpposite.opHomeomorph_symm_apply, MulOpposite.unop_op, inv_one, Units.val_one]
      refine ⟨?_, ?_⟩
      · refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
        fin_cases i <;> fin_cases j
        · simp [epsTiltGL, epsTiltMatrix]
        · simpa [epsTiltGL, epsTiltMatrix] using tendsto_const_nhds.mul hzeroC
        · simpa [epsTiltGL, epsTiltMatrix] using (tendsto_const_nhds.mul hzeroC).neg
        · simp [epsTiltGL, epsTiltMatrix]
      · have h_inv : ∀ k, (((epsTiltGL (εk k) (hεk0 k) (hεk1 k))⁻¹ : GL (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) =
            ((1 / (1 - (εk k) ^ 2) : ℝ) : ℂ) •
              !![1, -(I * (εk k : ℂ)); I * (εk k : ℂ), 1] := fun k ↦ by
          let g := epsTiltGL (εk k) (hεk0 k) (hεk1 k)
          let A : Matrix (Fin 2) (Fin 2) ℂ :=
            ((1 / (1 - (εk k) ^ 2) : ℝ) : ℂ) •
              !![1, -(I * (εk k : ℂ)); I * (εk k : ℂ), 1]
          have h1e : (1 - (εk k : ℂ) ^ 2) ≠ 0 := by
            exact_mod_cast (by nlinarith [hεk0 k, hεk1 k] : 1 - (εk k) ^ 2 ≠ 0)
          have hmul1 : (g : Matrix (Fin 2) (Fin 2) ℂ) * A = 1 := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [g, A, epsTiltGL, epsTiltMatrix, Matrix.mul_apply, Fin.sum_univ_two,
                smul_eq_mul] <;>
              field_simp [h1e] <;>
              [ (ring_nf; rw [Complex.I_sq]; ring); ring; ring; (ring_nf; rw [Complex.I_sq]; ring) ]
          calc
            ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
              = ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
                  ((g : Matrix (Fin 2) (Fin 2) ℂ) * A) := by rw [hmul1, mul_one]
            _ = (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
                  (g : Matrix (Fin 2) (Fin 2) ℂ)) * A := (Matrix.mul_assoc _ _ _).symm
            _ = A := by
                have hg1 : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
                    (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
                  rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
                    Matrix.GeneralLinearGroup.coe_one]
                rw [hg1, one_mul]
        have hscale : Tendsto (fun k ↦ ((1 / (1 - (εk k) ^ 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun k ↦ 1 / (1 - (εk k) ^ 2)) atTop (𝓝 (1 / (1 - (0 : ℝ) ^ 2))) :=
            tendsto_const_nhds.div (tendsto_const_nhds.sub (hzero.pow 2)) (by norm_num)
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
        simp_rw [h_inv]
        refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
        · exact (hscale.mul tendsto_const_nhds).trans_eq (by simp [Complex.ext_iff])
        · exact (hscale.mul ((tendsto_const_nhds.mul hzeroC).neg)).trans_eq (by simp)
        · exact (hscale.mul (tendsto_const_nhds.mul hzeroC)).trans_eq (by simp)
        · exact (hscale.mul tendsto_const_nhds).trans_eq (by simp [Complex.ext_iff])
    rw [tendsto_subtype_rng]
    have hmul_tend : Tendsto (fun k : ℕ ↦ M.1 * epsTiltGL (εk k) (hεk0 k) (hεk1 k))
        atTop (𝓝 M.1) := by
      have h1 := ((continuous_const (y := M.1)).mul continuous_id).continuousAt.tendsto.comp
        hgl_tend
      simpa [Function.comp_def, mul_one] using h1
    exact hmul_tend
  have hcomp := (hcont.tendsto.comp htend_tilt)
  rw [Metric.tendsto_atTop] at hcomp
  obtain ⟨K, hK⟩ := hcomp (a / 2) (half_pos ha_pos)
  let N := M * epsTiltEndomatrix (εk K) (hεk0 K) (hεk1 K)
  have hN_bd : Bornology.IsBounded (moebiusMap N.1 '' upperHalfPlaneSet) := by
    rw [isBounded_image_moebiusMap_iff, im_div_pos_iff_im_mul_conj_pos']
    let c := M.1 1 0
    let d := M.1 1 1
    have hN10 : N.1 1 0 = c - I * (εk K : ℂ) * d := by
      simp [N, epsTiltEndomatrix, epsTiltGL, epsTiltMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        c, d]; ring
    have hN11 : N.1 1 1 = I * (εk K : ℂ) * c + d := by
      simp [N, epsTiltEndomatrix, epsTiltGL, epsTiltMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        c, d]; ring
    have hid : (N.1 1 1 * conj (N.1 1 0)).im =
        (1 + (εk K) ^ 2) * (d * conj c).im + εk K * (Complex.normSq c + Complex.normSq d) := by
      rw [hN11, hN10]
      simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
    have hM_im : 0 ≤ (d * conj c).im :=
      im_mul_conj_nonneg_of_isEndomatrix (mem_endomatrixSubmonoid_iff.mp M.2)
    have hcd_ne : 0 < Complex.normSq c + Complex.normSq d := by
      by_contra hle; push Not at hle
      have hc0 : c = 0 := Complex.normSq_eq_zero.mp (by
        linarith [Complex.normSq_nonneg c, Complex.normSq_nonneg d])
      have hd0 : d = 0 := Complex.normSq_eq_zero.mp (by
        linarith [Complex.normSq_nonneg c, Complex.normSq_nonneg d])
      have hdet0 : (M.1 : Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by
        rw [Matrix.det_fin_two]; change M.1 0 0 * d - M.1 0 1 * c = 0; rw [hc0, hd0]; ring
      exact (Matrix.GeneralLinearGroup.det_ne_zero M.1) hdet0
    rw [hid]; nlinarith [sq_nonneg (εk K), hεk0 K]
  have hN_atom0 : moebiusMeasure N {s₀} = 0 := by
    rw [moebiusMeasure_def]
    exact representingMeasure_singleton_eq_zero_of_isBounded
      (mem_endomatrixSubmonoid_iff.mp N.2).isEndofunction_moebiusMap hN_bd s₀
  have hdist_lt := hK K le_rfl
  rw [dist_eq_norm] at hdist_lt
  exact absurd (hnorm_lower N hN_atom0) (not_le_of_gt hdist_lt)

end Papers.arxiv_2504_07617

end
