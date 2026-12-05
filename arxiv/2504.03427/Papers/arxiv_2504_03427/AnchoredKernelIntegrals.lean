module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03427.KernelSmoothness

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Anchored Kernel Product Factorizations and Subset-Complement Integral Bridges

This module develops the coordinate-blending map `itePt`, the single-coordinate squared difference
factor `kernelDiffSq`, the permuted product kernel `permKernelProd`, Fubini product-integral
factorizations for anchored heat-kernel terms, and `spliceFin` subset-complement integral bridges
for Section `\label{section:variance}` of `arXiv:2504.03427v2`.

## Main declarations

* `kernelDiffSq`, `itePt`, `permKernelProd`.
* `integral_pi_permKernelProd`, `integral_anchoredZero_ite_le_perm`.
* `integral_anchoredTerm_swap_eq`, `integral_anchoredTerm_swap_sq_eq`,
  `integral_hodgeUStatKernel_itePt_eq`.
* `integral_spliceFin_eq_pi`, `integral_spliceFin_sq_eq_pi`.

## Source correspondence

Corresponds to the determinant-expansion and Fubini subset-marginal factorization steps in the
proof of Lemma `\label{lemma:bounds:apply:U:concentation}` in Section `\label{section:variance}`
of `arXiv:2504.03427v2`.
-/

@[expose] public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace Papers.arxiv_2504_03427

/-! ### Private combinatorial, measure, and compactness helpers -/

private lemma prod_erase_zero_eq_univ {α : Type*} [CommMonoid α] {ℓ : ℕ} (g : Fin (ℓ + 1) → α) :
    ∏ b ∈ Finset.univ.erase (0 : Fin (ℓ + 1)), g b = ∏ b : Fin ℓ, g b.succ := by
  refine Finset.prod_bij (fun b hb ↦ Fin.pred b (Finset.mem_erase.mp hb).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
    (fun b _ ↦ ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b, Finset.mem_univ _⟩, by simp⟩)
    (fun b hb ↦ by
      obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hb).1; simp)
  obtain ⟨b1, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hb₁).1
  obtain ⟨b2, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hb₂).1
  simp only [Fin.pred_succ] at h; subst h; rfl

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private lemma integrable_of_continuous_compact {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [IsFiniteMeasure μ]
    {g : N → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_piFinSuccAbove_symm {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] {ℓ : ℕ} :
    Continuous (fun p : M × (Fin ℓ → M) ↦
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p) := by
  rw [show (fun p : M × (Fin ℓ → M) ↦
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p) =
      fun p ↦ @Fin.cons ℓ (fun _ ↦ M) p.1 p.2 from
    funext fun p ↦ MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2]
  refine continuous_pi fun i ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨b, rfl⟩
  · simpa using continuous_fst
  · exact (continuous_apply b).comp continuous_snd

private lemma continuous_integral_prod_compact
    {α N : Type*} [TopologicalSpace α] [TopologicalSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [IsFiniteMeasure μ]
    {F : α → N → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun a : α ↦ ∫ y : N, F a y ∂μ) := by
  rw [Metric.continuous_iff']; intro a ε hε
  have hδ : 0 < ε / (μ.real univ + 1) := by positivity
  have htube : ∀ y : N, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 y, ∀ a' ∈ U, ∀ y' ∈ V,
      |F a' y' - F a y'| < ε / (μ.real univ + 1) := fun y ↦ by
    have hcont : ContinuousAt (fun p : α × N ↦ F p.1 p.2 - F a p.2) (a, y) :=
      hF.continuousAt.sub
        ((hF.comp (Continuous.prodMk_right a)).continuousAt.comp continuousAt_snd)
    have hpre : {p : α × N | |F p.1 p.2 - F a p.2| < ε / (μ.real univ + 1)} ∈ 𝓝 (a, y) :=
      hcont.preimage_mem_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa [abs_zero] using hδ))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre; obtain ⟨U, hU, V, hV, hUV⟩ := hpre
    exact ⟨U, hU, V, hV, fun a' ha' y' hy' ↦ by
      simpa only [Set.mem_ofPred_eq] using hUV (show (a', y') ∈ U ×ˢ V from ⟨ha', hy'⟩)⟩
  choose U hU V hV hUV using htube
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ interior (V y))
    (fun _ ↦ isOpen_interior) fun y _ ↦ mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩
  filter_upwards [(Filter.biInter_finset_mem s).mpr fun y _ ↦ hU y] with a' ha'
  rw [Real.dist_eq, ← integral_sub
    (integrable_of_continuous_compact μ
      (show Continuous (fun y ↦ F a' y) from hF.comp (Continuous.prodMk_right a')))
    (integrable_of_continuous_compact μ
      (show Continuous (fun y ↦ F a y) from hF.comp (Continuous.prodMk_right a)))]
  have hpt (y : N) : |F a' y - F a y| ≤ ε / (μ.real univ + 1) := by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact (hUV z a' (mem_iInter₂.mp ha' z hz) y (interior_subset hyz)).le
  calc |∫ y, (F a' y - F a y) ∂μ| ≤ ∫ y, |F a' y - F a y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, ε / (μ.real univ + 1) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = μ.real univ * (ε / (μ.real univ + 1)) := by rw [integral_const, smul_eq_mul]
    _ < ε := by
        have hpos : 0 < μ.real univ + 1 := by linarith [measureReal_nonneg (μ := μ) (s := univ)]
        rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith [measureReal_nonneg (μ := μ) (s := univ)]

/-- Unit Riemannian total volume induces a probability measure on `M`. -/
theorem isProbabilityMeasure_riemannianVolume
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hvol : riemannianTotalVolume I M = 1) : IsProbabilityMeasure (riemannianVolume I M) :=
  ⟨by rw [← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]⟩

/-! ### Section 1: Coordinate blending and single-factor heat-kernel differences -/

section KernelLocalDefs

/-- Single-coordinate heat-weighted squared increment `(1 / t) * k_t(u, v) * (f_b(u) - f_b(v))^2`.
-/
def kernelDiffSq {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ) (f : Fin ℓ → M → ℝ)
    (b : Fin ℓ) (u v : M) : ℝ :=
  (1 / t) * k t u v * (f b u - f b v) ^ 2

/-- Unfolding lemma for `kernelDiffSq`. -/
theorem kernelDiffSq_def {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ) (f : Fin ℓ → M → ℝ)
    (b : Fin ℓ) (u v : M) :
    kernelDiffSq k t f b u v = (1 / t) * k t u v * (f b u - f b v) ^ 2 := (rfl)

/-- Symmetry of `kernelDiffSq` in its spatial arguments when `k t` is symmetric. -/
theorem kernelDiffSq_comm {M : Type*} {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (h_symm : ∀ u v : M, k t u v = k t v u) (b : Fin ℓ) (u v : M) :
    kernelDiffSq k t f b u v = kernelDiffSq k t f b v u := by
  dsimp only [kernelDiffSq]; rw [h_symm u v]; ring

/-- Coordinate-wise blending of tuples `x, y : Fin n → M` along `J : Finset (Fin n)`, taking `x i`
for `i ∈ J` and `y i` for `i ∉ J`. -/
def itePt {M : Type*} {n : ℕ} (J : Finset (Fin n)) (x y : Fin n → M) (i : Fin n) : M :=
  if i ∈ J then x i else y i

/-- Function-level unfolding lemma for `itePt`. -/
theorem itePt_def {M : Type*} {n : ℕ} (J : Finset (Fin n)) (x y : Fin n → M) :
    itePt J x y = fun i ↦ if i ∈ J then x i else y i := (rfl)

/-- Pointwise evaluation rule for `itePt`. -/
@[simp]
theorem itePt_apply {M : Type*} {n : ℕ} (J : Finset (Fin n)) (x y : Fin n → M) (i : Fin n) :
    itePt J x y i = if i ∈ J then x i else y i := (rfl)

/-- Continuity of `(x, y) ↦ itePt J x y` on product spaces. -/
theorem continuous_itePt {M : Type*} [TopologicalSpace M] {n : ℕ} (J : Finset (Fin n)) :
    Continuous (fun p : (Fin n → M) × (Fin n → M) ↦ itePt J p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ J
  · simp only [itePt, hi, ↓reduceIte]; exact (continuous_apply i).comp continuous_fst
  · simp only [itePt, hi, ↓reduceIte]; exact (continuous_apply i).comp continuous_snd

/-- Product of `kernelDiffSq` factors anchored at `z 0` along a permutation `σ : Perm (Fin ℓ)`. -/
def permKernelProd {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ)
    (f : Fin ℓ → M → ℝ) (σ : Equiv.Perm (Fin ℓ)) (z : Fin (ℓ + 1) → M) : ℝ :=
  ∏ b : Fin ℓ, kernelDiffSq k t f (σ b) (z 0) (z b.succ)

/-- Unfolding lemma for `permKernelProd`. -/
theorem permKernelProd_def {M : Type*} {ℓ : ℕ} (k : ℝ → M → M → ℝ) (t : ℝ)
    (f : Fin ℓ → M → ℝ) (σ : Equiv.Perm (Fin ℓ)) (z : Fin (ℓ + 1) → M) :
    permKernelProd k t f σ z = ∏ b : Fin ℓ, kernelDiffSq k t f (σ b) (z 0) (z b.succ) := (rfl)

end KernelLocalDefs

/-! ### Section 2: Regularity and product-integral factorizations -/

section KernelRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Nonnegativity of `kernelDiffSq` for positive heat kernels at `t > 0`. -/
theorem kernelDiffSq_nonneg {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    (hk : IsHeatKernel I k) (ht : 0 < t) (f : Fin ℓ → M → ℝ) (b : Fin ℓ) (u v : M) :
    0 ≤ kernelDiffSq k t f b u v := by
  obtain ⟨_, _, hk_pos, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  exact mul_nonneg (mul_nonneg (by positivity) (hk_pos u v).le) (sq_nonneg _)

/-- Joint continuity of `(u, v) ↦ kernelDiffSq k t f b u v`. -/
theorem continuous_kernelDiffSq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (b : Fin ℓ) :
    Continuous (Function.uncurry (kernelDiffSq k t f b)) := by
  obtain ⟨hk_cont, _, _, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  exact (continuous_const.mul hk_cont).mul
    ((((hf b).continuous.comp continuous_fst).sub
      ((hf b).continuous.comp continuous_snd)).pow 2)

private lemma continuous_integral_kernelDiffSq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (b : Fin ℓ) :
    Continuous (fun u : M ↦ ∫ v : M, kernelDiffSq k t f b u v ∂riemannianVolume I M) :=
  continuous_integral_prod_compact _ (continuous_kernelDiffSq hk ht hf b)

/-- Continuity of the single-coordinate conditional factor in the `permKernelProd` marginal. -/
theorem continuous_ite_kernelDiffSq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (J : Finset (Fin (ℓ + 1))) (σ : Equiv.Perm (Fin ℓ))
    (b : Fin ℓ) :
    Continuous (fun p : (Fin (ℓ + 1) → M) × M ↦
      if b.succ ∈ J then kernelDiffSq k t f (σ b) p.2 (p.1 b.succ)
      else ∫ u : M, kernelDiffSq k t f (σ b) p.2 u ∂riemannianVolume I M) := by
  by_cases hb : b.succ ∈ J
  · simp only [hb, ↓reduceIte]
    exact (continuous_kernelDiffSq hk ht hf (σ b)).comp
      (Continuous.prodMk continuous_snd ((continuous_apply b.succ).comp continuous_fst))
  · simp only [hb, ↓reduceIte]
    exact (continuous_integral_kernelDiffSq hk ht hf (σ b)).comp continuous_snd

/-- Nonnegativity of `anchoredTerm` for a heat kernel at `t > 0`. -/
theorem anchoredTerm_nonneg {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    (hk : IsHeatKernel I k) (ht : 0 < t) (f : Fin ℓ → M → ℝ) (a : Fin (ℓ + 1))
    (x : Fin (ℓ + 1) → M) : 0 ≤ anchoredTerm k t f a x := by
  obtain ⟨_, _, hk_pos, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  rw [anchoredTerm_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
    (Finset.prod_nonneg fun b _ ↦ (hk_pos (x a) (x b)).le)) (sq_nonneg _)

/-- Continuity of `anchoredTerm k t f a` on `Fin (ℓ + 1) → M`. -/
theorem continuous_anchoredTerm {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) (a : Fin (ℓ + 1)) :
    Continuous (anchoredTerm k t f a) := by
  obtain ⟨hk_cont, _, _, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  have hdet : Continuous (detDiff f) := by
    rw [show detDiff f = fun x : Fin (ℓ + 1) → M ↦ ∑ σ : Equiv.Perm (Fin ℓ),
        Equiv.Perm.sign σ • ∏ b : Fin ℓ, (f (σ b) (x b.succ) - f (σ b) (x 0)) from
      funext fun x ↦ by rw [detDiff_def, Matrix.det_apply]; rfl]
    refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul (continuous_finsetProd _ fun b _ ↦
      (((hf (σ b)).continuous.comp (continuous_apply b.succ)).sub
        ((hf (σ b)).continuous.comp (continuous_apply 0)))) _
  rw [show anchoredTerm k t f a = fun x ↦
      t ^ (-(ℓ : ℝ)) * (∏ b ∈ Finset.univ.erase a, k t (x a) (x b)) * (detDiff f x) ^ 2 from
    funext (anchoredTerm_def k t f a)]
  exact (continuous_const.mul (continuous_finsetProd _ fun b _ ↦
    hk_cont.comp (Continuous.prodMk (continuous_apply a) (continuous_apply b)))).mul (hdet.pow 2)

private lemma continuous_anchoredTerm_ite {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (a : Fin (ℓ + 1)) (J : Finset (Fin (ℓ + 1))) :
    Continuous (fun p : (Fin (ℓ + 1) → M) × (Fin (ℓ + 1) → M) ↦
      anchoredTerm k t f a (itePt J p.1 p.2)) :=
  (continuous_anchoredTerm hk ht hf a).comp (continuous_itePt J)

/-- Continuity of `permKernelProd k t f σ` on `Fin (ℓ + 1) → M`. -/
theorem continuous_permKernelProd {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (σ : Equiv.Perm (Fin ℓ)) :
    Continuous (permKernelProd k t f σ) :=
  continuous_finsetProd _ fun b _ ↦ (continuous_kernelDiffSq hk ht hf (σ b)).comp
    (Continuous.prodMk (continuous_apply 0) (continuous_apply b.succ))

/-- Continuity of the `Jᶜ`-marginal integral of `permKernelProd k t f σ`. -/
theorem continuous_integral_permKernelProd_ite {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (σ : Equiv.Perm (Fin ℓ))
    (J : Finset (Fin (ℓ + 1))) :
    Continuous (fun x : Fin (ℓ + 1) → M ↦ ∫ y : Fin (ℓ + 1) → M,
      permKernelProd k t f σ (itePt J x y)
      ∂(Measure.pi fun _ ↦ riemannianVolume I M)) := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact continuous_integral_prod_compact _
    ((continuous_permKernelProd hk ht hf σ).comp (continuous_itePt J))

/-- Continuity of the `Jᶜ`-marginal integral of `anchoredTerm k t f a`. -/
theorem continuous_integral_anchoredTerm_ite {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (a : Fin (ℓ + 1)) (J : Finset (Fin (ℓ + 1))) :
    Continuous (fun x : Fin (ℓ + 1) → M ↦ ∫ y : Fin (ℓ + 1) → M,
      anchoredTerm k t f a (itePt J x y) ∂(Measure.pi fun _ ↦ riemannianVolume I M)) := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact continuous_integral_prod_compact _ (continuous_anchoredTerm_ite hk ht hf a J)

private lemma anchoredZero_le_detDiff_sum {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    (hk : IsHeatKernel I k) (ht : 0 < t) (f : Fin ℓ → M → ℝ) (z : Fin (ℓ + 1) → M) :
    anchoredTerm k t f 0 z ≤
      (ℓ.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin ℓ), permKernelProd k t f σ z := by
  obtain ⟨_, _, hk_pos, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht
  have hprod_k : t ^ (-(ℓ : ℝ)) * (∏ b ∈ Finset.univ.erase (0 : Fin (ℓ + 1)), k t (z 0) (z b)) =
      ∏ b : Fin ℓ, ((1 / t) * k t (z 0) (z b.succ)) := by
    rw [show t ^ (-(ℓ : ℝ)) = ∏ _b : Fin ℓ, (1 / t) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div,
        Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow],
      prod_erase_zero_eq_univ (fun b ↦ k t (z 0) (z b)), ← Finset.prod_mul_distrib]
  rw [anchoredTerm_def, hprod_k]
  calc (∏ b : Fin ℓ, (1 / t) * k t (z 0) (z b.succ)) * (detDiff f z) ^ 2
      ≤ (∏ b : Fin ℓ, (1 / t) * k t (z 0) (z b.succ)) * ((ℓ.factorial : ℝ) *
          ∑ σ : Equiv.Perm (Fin ℓ), ∏ b : Fin ℓ, (f (σ b) (z b.succ) - f (σ b) (z 0)) ^ 2) :=
        mul_le_mul_of_nonneg_left (detDiff_sq_le f z)
          (Finset.prod_nonneg fun b _ ↦ mul_nonneg (by positivity) (hk_pos (z 0) (z b.succ)).le)
    _ = (ℓ.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin ℓ), permKernelProd k t f σ z := by
        rw [mul_left_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [permKernelProd, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun b _ ↦ by dsimp only [kernelDiffSq]; ring

/-- Fubini product factorization of the `Jᶜ`-marginal integral of `permKernelProd` into an outer
anchor integral over `y₀ : M` of a product of `ℓ` single-variable integrals or evaluations. -/
theorem integral_pi_permKernelProd {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hf : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (f a)) (ht : 0 < t)
    (J : Finset (Fin (ℓ + 1))) (σ : Equiv.Perm (Fin ℓ)) (x : Fin (ℓ + 1) → M) :
    ∫ y : Fin (ℓ + 1) → M, permKernelProd k t f σ (itePt J x y)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      ∫ y₀ : M, ∏ b : Fin ℓ,
        (if b.succ ∈ J then
          kernelDiffSq k t f (σ b) (if (0 : Fin (ℓ + 1)) ∈ J then x 0 else y₀) (x b.succ)
        else
          ∫ u : M, kernelDiffSq k t f (σ b) (if (0 : Fin (ℓ + 1)) ∈ J then x 0 else y₀) u
            ∂riemannianVolume I M)
        ∂riemannianVolume I M := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν : Measure M := riemannianVolume I M
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ ν) 0).symm
  have hint_prod : Integrable (fun p : M × (Fin ℓ → M) ↦
      permKernelProd k t f σ (itePt J x
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p)))
      (ν.prod (Measure.pi fun _ : Fin ℓ ↦ ν)) :=
    integrable_of_continuous_compact _ (((continuous_permKernelProd hk ht hf σ).comp
      ((continuous_itePt J).comp (Continuous.prodMk_right x))).comp continuous_piFinSuccAbove_symm)
  rw [← hmp.integral_comp' (g := fun y ↦ permKernelProd k t f σ (itePt J x y)),
    integral_prod _ hint_prod]
  simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y₀ ↦ ?_)
  dsimp only [permKernelProd, itePt]; simp only [Fin.cons_zero, Fin.cons_succ]
  let g : Fin ℓ → M → ℝ := fun b u ↦ if b.succ ∈ J then
      kernelDiffSq k t f (σ b) (if (0 : Fin (ℓ + 1)) ∈ J then x 0 else y₀) (x b.succ)
    else kernelDiffSq k t f (σ b) (if (0 : Fin (ℓ + 1)) ∈ J then x 0 else y₀) u
  rw [show (fun y : Fin ℓ → M ↦ ∏ b : Fin ℓ, kernelDiffSq k t f (σ b)
        (if (0 : Fin (ℓ + 1)) ∈ J then x 0 else y₀) (if b.succ ∈ J then x b.succ else y b)) =
      fun y : Fin ℓ → M ↦ ∏ b : Fin ℓ, g b (y b) from
    funext fun y ↦ Finset.prod_congr rfl fun b _ ↦ by dsimp only [g]; split_ifs <;> rfl,
    MeasureTheory.integral_fintype_prod_eq_prod g (μ := fun _ ↦ ν)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  by_cases hb : b.succ ∈ J
  · simp only [g, hb, ↓reduceIte, integral_const, probReal_univ, one_smul]
  · simp only [g, hb, ↓reduceIte]; rfl

/-- Upper bound on the `Jᶜ`-marginal integral of `anchoredTerm k t f 0` via Cauchy--Schwarz on the
Leibniz determinant sum. -/
theorem integral_anchoredZero_ite_le_perm {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (J : Finset (Fin (ℓ + 1))) (x : Fin (ℓ + 1) → M) :
    ∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f 0 (itePt J x y)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤
      (ℓ.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin ℓ),
        ∫ y : Fin (ℓ + 1) → M, permKernelProd k t f σ (itePt J x y)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M) := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ riemannianVolume I M
  have hint_σ (σ : Equiv.Perm (Fin ℓ)) :
      Integrable (fun y ↦ permKernelProd k t f σ (itePt J x y)) μPi :=
    integrable_of_continuous_compact μPi
      (((continuous_permKernelProd hk ht hf σ).comp (continuous_itePt J)).comp
        (Continuous.prodMk_right x))
  exact (integral_mono (integrable_of_continuous_compact μPi
      ((continuous_anchoredTerm_ite hk ht hf 0 J).comp (Continuous.prodMk_right x)))
    ((integrable_finsetSum _ fun σ _ ↦ hint_σ σ).const_mul _)
    fun y ↦ anchoredZero_le_detDiff_sum hk ht f (itePt J x y)).trans_eq
    (by rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint_σ σ])

/-- Nonnegativity of each conditional factor in `integral_pi_permKernelProd`. -/
theorem ite_kernelDiffSq_nonneg {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    (hk : IsHeatKernel I k) (ht : 0 < t) (f : Fin ℓ → M → ℝ) (J : Finset (Fin (ℓ + 1)))
    (σ : Equiv.Perm (Fin ℓ)) (y₀ : M) (x : Fin (ℓ + 1) → M) (b : Fin ℓ) :
    0 ≤ if b.succ ∈ J then kernelDiffSq k t f (σ b) y₀ (x b.succ)
      else ∫ u : M, kernelDiffSq k t f (σ b) y₀ u ∂riemannianVolume I M := by
  by_cases hb : b.succ ∈ J
  · simp only [hb, ↓reduceIte]; exact kernelDiffSq_nonneg hk ht f (σ b) y₀ (x b.succ)
  · simp only [hb, ↓reduceIte]; exact integral_nonneg fun u ↦ kernelDiffSq_nonneg hk ht f (σ b) y₀ u

/-- Fixing coordinate `0` via `itePt {0} (fun _ ↦ x₀)` reduces the `(ℓ + 1)`-fold product integral
of `anchoredTerm k t f 0` to the `ℓ`-fold slice integral at `Fin.cons x₀ y'`. -/
theorem integral_anchoredZero_singleton_zero_eq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (ht : 0 < t) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (x₀ : M) :
    ∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f 0 (itePt {0} (fun _ ↦ x₀) y)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      ∫ y' : Fin ℓ → M, anchoredTerm k t f 0 (Fin.cons x₀ y')
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν : Measure M := riemannianVolume I M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ ν
  let x : Fin (ℓ + 1) → M := fun _ ↦ x₀
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ ν) 0).symm
  have hint_ite : Integrable (fun p : M × (Fin ℓ → M) ↦ anchoredTerm k t f 0
      (itePt {0} x ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p)))
      (ν.prod (Measure.pi fun _ : Fin ℓ ↦ ν)) :=
    hmp.integrable_comp_of_integrable (integrable_of_continuous_compact μPi
      ((continuous_anchoredTerm_ite hk ht hf 0 {0}).comp (Continuous.prodMk_right x)))
  rw [← hmp.integral_comp' (g := fun y ↦ anchoredTerm k t f 0 (itePt {0} x y)),
    integral_prod _ hint_ite]
  simp_rw [fun p : M × (Fin ℓ → M) ↦ show itePt {0} x ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p) = Fin.cons x₀ p.2 by
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨b, rfl⟩ <;> simp [itePt, x],
    integral_const, probReal_univ, one_smul]
  rfl

/-- Swapping coordinate `0` with `a` reduces the `Jᶜ`-marginal integral of `anchoredTerm k t f a`
to the `(J.map (Equiv.swap 0 a).toEmbedding)ᶜ`-marginal integral of `anchoredTerm k t f 0`. -/
theorem integral_anchoredTerm_swap_eq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (ht : 0 < t) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (a : Fin (ℓ + 1)) (J : Finset (Fin (ℓ + 1))) (x : Fin (ℓ + 1) → M) :
    ∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f a (itePt J x y)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      ∫ y' : Fin (ℓ + 1) → M,
        anchoredTerm k t f 0
          (itePt (J.map (Equiv.swap 0 a).toEmbedding) (x ∘ Equiv.swap 0 a) y')
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ riemannianVolume I M
  set τ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.swap 0 a
  let J' : Finset (Fin (ℓ + 1)) := J.map τ.toEmbedding
  have hmp : MeasurePreserving (fun z : Fin (ℓ + 1) → M ↦ z ∘ τ) μPi μPi :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (ℓ + 1) ↦ riemannianVolume I M)
      τ.toEmbedding
  have hmem_iff (i : Fin (ℓ + 1)) : τ i ∈ J ↔ i ∈ J' := by
    rw [Finset.mem_map]; exact ⟨fun hi ↦ ⟨τ i, hi, by simp [τ]⟩, fun ⟨j, hj, hij⟩ ↦ by
      have : j = τ i := by rw [← hij]; simp [τ]
      simpa [this] using hj⟩
  simp_rw [fun y ↦ show anchoredTerm k t f a (itePt J x y) =
      anchoredTerm k t f 0 (itePt J' (x ∘ τ) (y ∘ τ)) by
    rw [← anchoredTerm_comp_swap k t f a]
    refine congrArg (anchoredTerm k t f 0) (funext fun i ↦ ?_)
    simp only [Function.comp_apply, itePt]
    by_cases hi : i ∈ J'
    · have hτ := (hmem_iff i).mpr hi; dsimp only [τ] at hτ ⊢; simp only [hi, hτ, ↓reduceIte]
    · have hτ : τ i ∉ J := fun h ↦ hi ((hmem_iff i).mp h)
      dsimp only [τ] at hτ ⊢; simp only [hi, hτ, ↓reduceIte]]
  exact integral_comp_mp hmp ((continuous_anchoredTerm_ite hk ht hf 0 J').comp
    (Continuous.prodMk_right (x ∘ τ))).measurable.aestronglyMeasurable

/-- Swapping coordinate `0` with `a` reduces the `L^2` integral of the `Jᶜ`-marginal of
`anchoredTerm k t f a` to that of `anchoredTerm k t f 0` along `J.map (Equiv.swap 0 a)`. -/
theorem integral_anchoredTerm_swap_sq_eq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (ht : 0 < t) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (a : Fin (ℓ + 1)) (J : Finset (Fin (ℓ + 1))) :
    ∫ x : Fin (ℓ + 1) → M,
        (∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f a (itePt J x y)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      ∫ x' : Fin (ℓ + 1) → M,
        (∫ y' : Fin (ℓ + 1) → M,
          anchoredTerm k t f 0 (itePt (J.map (Equiv.swap 0 a).toEmbedding) x' y')
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ riemannianVolume I M
  set τ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.swap 0 a
  have hmp : MeasurePreserving (fun z : Fin (ℓ + 1) → M ↦ z ∘ τ) μPi μPi :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (ℓ + 1) ↦ riemannianVolume I M)
      τ.toEmbedding
  simp_rw [integral_anchoredTerm_swap_eq hvol hk ht hf a J]
  exact integral_comp_mp hmp
    ((continuous_integral_anchoredTerm_ite hk ht hf 0 (J.map τ.toEmbedding)).pow
      2).measurable.aestronglyMeasurable

/-- The `Jᶜ`-marginal integral of `hodgeUStatKernel` is the average over `a : Fin (ℓ + 1)` of the
`Jᶜ`-marginal integrals of `anchoredTerm k t f a`. -/
theorem integral_hodgeUStatKernel_itePt_eq {ℓ : ℕ} {k : ℝ → M → M → ℝ} {t : ℝ}
    {f : Fin ℓ → M → ℝ} (hk : IsHeatKernel I k) (ht : 0 < t)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (J : Finset (Fin (ℓ + 1))) (x : Fin (ℓ + 1) → M) :
    ∫ y : Fin (ℓ + 1) → M, hodgeUStatKernel k t f (itePt J x y)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      ((ℓ + 1 : ℝ)⁻¹) * ∑ a : Fin (ℓ + 1),
        ∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f a (itePt J x y)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M) := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ riemannianVolume I M
  simp_rw [hodgeUStatKernel_eq_avg_anchoredTerm k ht f]
  rw [integral_const_mul, integral_finsetSum _ fun a _ ↦
    (integrable_of_continuous_compact μPi ((continuous_anchoredTerm_ite hk ht hf a J).comp
      (Continuous.prodMk_right x)) : Integrable (fun y ↦ anchoredTerm k t f a (itePt J x y)) μPi)]

end KernelRegularity

/-! ### Section 3: Subset-complement `spliceFin` integral bridges -/

section SpliceIntegral

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Integrating a continuous function `F` along `spliceFin J xJ` over `↥(Jᶜ) → M` coincides with
integrating over the full product space `Fin (ℓ + 1) → M` with coordinates in `J` fixed to `xJ`. -/
theorem integral_spliceFin_eq_pi {ℓ : ℕ} (hvol : riemannianTotalVolume I M = 1)
    (J : Finset (Fin (ℓ + 1))) {F : (Fin (ℓ + 1) → M) → ℝ} (hF : Continuous F) (xJ : J → M) :
    ∫ yJc : ↥(Jᶜ) → M, F (spliceFin J xJ yJc)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      ∫ y : Fin (ℓ + 1) → M, F (fun i ↦ if hi : i ∈ J then xJ ⟨i, hi⟩ else y i)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin (ℓ + 1) ↦ riemannianVolume I M)
    (Function.Embedding.subtype fun i : Fin (ℓ + 1) ↦ i ∈ Jᶜ)
  have hcont_g : Continuous (fun yJc : ↥(Jᶜ) → M ↦ F (spliceFin J xJ yJc)) := by
    refine hF.comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i ∈ J
    · simp only [spliceFin_def, hi, ↓reduceDIte]; exact continuous_const
    · simp only [spliceFin_def, hi, ↓reduceDIte]
      exact continuous_apply (⟨i, Finset.mem_compl.mpr hi⟩ : ↥(Jᶜ))
  rw [show (fun y : Fin (ℓ + 1) → M ↦ F (fun i ↦ if hi : i ∈ J then xJ ⟨i, hi⟩ else y i)) =
      fun y : Fin (ℓ + 1) → M ↦ F (spliceFin J xJ (fun j : ↥(Jᶜ) ↦ y j.1)) from
    funext fun y ↦ congrArg F (funext fun i ↦ by rw [spliceFin_def])]
  exact (integral_comp_mp hmp hcont_g.measurable.aestronglyMeasurable).symm

/-- For any continuous `F : (Fin (ℓ + 1) → M) → ℝ` and subset `J`, the `L^2` integral over
`J → M` of the `Jᶜ`-marginal of `F` equals the `L^2` integral over `Fin (ℓ + 1) → M` via `itePt J`.
-/
theorem integral_spliceFin_sq_eq_pi {ℓ : ℕ} (hvol : riemannianTotalVolume I M = 1)
    (J : Finset (Fin (ℓ + 1))) {F : (Fin (ℓ + 1) → M) → ℝ} (hF : Continuous F) :
    ∫ xJ : J → M,
        (∫ yJc : ↥(Jᶜ) → M, F (spliceFin J xJ yJc)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) =
      ∫ x : Fin (ℓ + 1) → M,
        (∫ y : Fin (ℓ + 1) → M, F (itePt J x y)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν : Measure M := riemannianVolume I M
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (ℓ + 1) ↦ ν)
    (Function.Embedding.subtype fun i : Fin (ℓ + 1) ↦ i ∈ J)
  let F_inner : (J → M) → ℝ := fun xJ ↦
    ∫ yJc : ↥(Jᶜ) → M, F (spliceFin J xJ yJc) ∂(Measure.pi fun _ ↦ ν)
  have hF_splice_cont : Continuous (Function.uncurry fun (xJ : J → M) (yJc : ↥(Jᶜ) → M) ↦
      F (spliceFin J xJ yJc)) := by
    refine hF.comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i ∈ J
    · simp only [spliceFin_def, hi, ↓reduceDIte]
      exact (continuous_apply (⟨i, hi⟩ : J)).comp continuous_fst
    · simp only [spliceFin_def, hi, ↓reduceDIte]
      exact (continuous_apply (⟨i, Finset.mem_compl.mpr hi⟩ : ↥(Jᶜ))).comp continuous_snd
  have hF_inner_cont : Continuous fun xJ : J → M ↦ F_inner xJ ^ 2 :=
    (continuous_integral_prod_compact (Measure.pi fun _ ↦ ν) hF_splice_cont).pow 2
  rw [← integral_comp_mp hmp hF_inner_cont.measurable.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg (· ^ 2) ?_)
  dsimp only [F_inner, Function.Embedding.subtype_apply, ν]
  rw [integral_spliceFin_eq_pi hvol J hF (fun j : J ↦ x j.1)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ congrArg F
    (funext fun i ↦ by by_cases hi : i ∈ J <;> simp [itePt, hi]))

end SpliceIntegral

end Papers.arxiv_2504_03427
