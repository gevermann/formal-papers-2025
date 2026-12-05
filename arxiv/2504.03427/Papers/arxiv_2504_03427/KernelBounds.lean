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

public import Papers.arxiv_2504_03427.AnchoredKernelIntegrals

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Marginal Subset $L^\infty$ and $L^2$ Bounds for the U-Statistic Kernel

This module establishes the subset-marginal $L^\infty$ and $L^2$ bounds for anchored terms and for
the symmetrized kernel `hodgeUStatKernel` across all coordinate subsets from Section
`\label{section:variance}` of `arXiv:2504.03427v2`.

## Main declarations

* `subsetKernelConst`, `subsetKernelConst_def`, `subsetKernelConst_pos`.
* `subset_integral_anchoredZero_linfty_le`, `subset_integral_anchoredZero_l2_le`,
  `subset_integral_anchoredZero_pi_linfty_le`, `subset_integral_anchoredZero_pi_l2_le`,
  `subset_integral_hodgeUStatKernel_bounds`.

## Source correspondence

Corresponds to `arXiv:2504.03427v2`, Section `\label{section:variance}`,
Lemma `\label{lemma:bounds:apply:U:concentation}`
(`\eqref{eq:bounds:apply:U:concentation:1}`, `\eqref{eq:bounds:apply:U:concentation:2}`).
-/

public section

noncomputable section

open Bundle Matrix MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace Papers.arxiv_2504_03427

/-! ### Private arithmetic and compactness helpers -/

private lemma rpow_half_le_of_le_sq {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ≤ B ^ 2) :
    a ^ (1 / 2 : ℝ) ≤ B := by
  have hr := Real.rpow_le_rpow ha h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB] at hr; norm_num only at hr
  rwa [Real.rpow_one] at hr

private lemma sq_le_const_mul_card_sum_sq {ι : Type*} [Fintype ι] {a c : ℝ} {g : ι → ℝ}
    (ha : 0 ≤ a) (hle : a ≤ c * ∑ i : ι, g i) :
    a ^ 2 ≤ c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2 := by
  have h1 := pow_le_pow_left₀ ha hle 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := g)
  rw [Finset.card_univ] at hcs
  calc a ^ 2 ≤ (c * ∑ i : ι, g i) ^ 2 := h1
    _ = c ^ 2 * (∑ i : ι, g i) ^ 2 := mul_pow _ _ _
    _ ≤ c ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = c ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2 := by ring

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

/-! ### Subset marginal `L^∞` and `L^2` bounds -/

section SubsetBounds

private def kernelMixConst (c₁ C₁ C₂ : ℝ) : ℝ :=
  C₁ * (C₂ ^ 2 + C₂ / 2) / (Real.exp 1 * c₁) + (4 * C₂ ^ 2 + 2 * C₂)

private lemma kernelMixConst_pos {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    0 < kernelMixConst c₁ C₁ C₂ := by
  dsimp only [kernelMixConst]; have := Real.exp_pos 1; positivity

/-- Explicit positive constant in the subset-marginal `L^∞` and `L^2` kernel bounds, depending
only on `ℓ`, `c₁`, `C₁`, and `C₂`. -/
def subsetKernelConst (ℓ : ℕ) (c₁ C₁ C₂ : ℝ) : ℝ :=
  (ℓ.factorial : ℝ) ^ 2 *
    (C₁ * (C₂ ^ 2 + C₂ / 2) / (Real.exp 1 * c₁) + (4 * C₂ ^ 2 + 2 * C₂)) ^ ℓ

/-- Unfolding lemma for `subsetKernelConst`. -/
theorem subsetKernelConst_def (ℓ : ℕ) (c₁ C₁ C₂ : ℝ) :
    subsetKernelConst ℓ c₁ C₁ C₂ =
      (ℓ.factorial : ℝ) ^ 2 *
        (C₁ * (C₂ ^ 2 + C₂ / 2) / (Real.exp 1 * c₁) + (4 * C₂ ^ 2 + 2 * C₂)) ^ ℓ := (rfl)

/-- Positivity of `subsetKernelConst` whenever `0 < c₁`, `0 < C₁`, and `0 < C₂`. -/
theorem subsetKernelConst_pos (ℓ : ℕ) {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) : 0 < subsetKernelConst ℓ c₁ C₁ C₂ := by
  rw [subsetKernelConst_def]
  have : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  exact mul_pos (by positivity) (pow_pos (kernelMixConst_pos hc₁ hC₁ hC₂) ℓ)

private lemma card_filter_succ_mem_of_mem {ℓ : ℕ} {J : Finset (Fin (ℓ + 1))}
    (h0 : (0 : Fin (ℓ + 1)) ∈ J) :
    (Finset.univ.filter fun b : Fin ℓ ↦ b.succ ∈ J).card = J.card - 1 := by
  rw [← Finset.card_erase_of_mem h0]
  refine Finset.card_bij (fun b _ ↦ b.succ)
    (fun b hb ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun j hj ↦ ?_)
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hj).1
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hj).2⟩, rfl⟩

private lemma card_erase_filter_succ_mem_of_notMem {ℓ : ℕ} {J : Finset (Fin (ℓ + 1))}
    (h0 : (0 : Fin (ℓ + 1)) ∉ J) {a₀ : Fin ℓ} (ha₀ : a₀.succ ∈ J) :
    ((Finset.univ.erase a₀).filter fun b : Fin ℓ ↦ b.succ ∈ J).card = J.card - 1 := by
  have hcard : (Finset.univ.filter fun b : Fin ℓ ↦ b.succ ∈ J).card = J.card := by
    refine Finset.card_bij (fun b _ ↦ b.succ) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun j hj ↦ ?_)
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0 (h ▸ hj))
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  rw [Finset.filter_erase,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩), hcard]

private lemma prod_ite_rpow_le {ℓ d : ℕ} {t C : ℝ} (ht : 0 < t)
    (J : Finset (Fin (ℓ + 1))) (s : Finset (Fin ℓ)) (g : Fin ℓ → ℝ)
    (hnn : ∀ b ∈ s, 0 ≤ g b)
    (hle : ∀ b ∈ s, g b ≤ C * (if b.succ ∈ J then (t ^ ((d : ℝ) / 2))⁻¹ else 1)) :
    ∏ b ∈ s, g b ≤
      C ^ s.card / t ^ (((d * (s.filter fun b ↦ b.succ ∈ J).card : ℕ) : ℝ) / 2) := by
  calc ∏ b ∈ s, g b
      ≤ ∏ b ∈ s, (C * (if b.succ ∈ J then (t ^ ((d : ℝ) / 2))⁻¹ else 1)) :=
        Finset.prod_le_prod₀ hnn hle
    _ = C ^ s.card * ((t ^ ((d : ℝ) / 2))⁻¹) ^ (s.filter fun b ↦ b.succ ∈ J).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
          Finset.prod_const_one, mul_one, Finset.prod_const]
    _ = C ^ s.card / t ^ (((d * (s.filter fun b ↦ b.succ ∈ J).card : ℕ) : ℝ) / 2) := by
        rw [inv_pow, ← Real.rpow_natCast (t ^ ((d : ℝ) / 2)), ← Real.rpow_mul ht.le,
          ← div_eq_mul_inv]
        congr 2; push_cast; ring

private lemma l2_avg_sq_rpow_le {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} {G : ι → α → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hF_int : Integrable (fun x ↦ F x ^ 2) μ) (hG_int : ∀ i, Integrable (fun x ↦ G i x ^ 2) μ)
    (hpt : ∀ x, F x ^ 2 ≤ c * (Fintype.card ι : ℝ) * ∑ i : ι, G i x ^ 2)
    (hG_bound : ∀ i, ∫ x, G i x ^ 2 ∂μ ≤ B ^ 2) :
    (∫ x, F x ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ Real.sqrt c * (Fintype.card ι : ℝ) * B := by
  refine rpow_half_le_of_le_sq (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity) ?_
  calc ∫ x, F x ^ 2 ∂μ
      ≤ ∫ x, c * (Fintype.card ι : ℝ) * ∑ i : ι, G i x ^ 2 ∂μ :=
        integral_mono hF_int ((integrable_finsetSum _ fun i _ ↦ hG_int i).const_mul _) hpt
    _ = c * (Fintype.card ι : ℝ) * ∑ i : ι, ∫ x, G i x ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hG_int i]
    _ ≤ c * (Fintype.card ι : ℝ) * ∑ _i : ι, B ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hG_bound i) (by positivity)
    _ = (Real.sqrt c * (Fintype.card ι : ℝ) * B) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow,
          Real.sq_sqrt hc]; ring

private lemma sq_integral_mul_le_bound {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    {g h : M → ℝ} (hg : Continuous g) (hh : Continuous h) (hh_nn : ∀ y, 0 ≤ h y)
    {B : ℝ} (hB : ∫ y, h y ∂ν ≤ B) :
    (∫ y, g y * h y ∂ν) ^ 2 ≤ B * ∫ y, g y ^ 2 * h y ∂ν := by
  have h1m : MemLp (fun y ↦ g y * Real.sqrt (h y)) 2 ν :=
    (hg.mul hh.sqrt).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2m : MemLp (fun y ↦ Real.sqrt (h y)) 2 ν :=
    hh.sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1m h2m
  simp_rw [fun y ↦ show (g y * Real.sqrt (h y)) * Real.sqrt (h y) = g y * h y by
      rw [mul_assoc, Real.mul_self_sqrt (hh_nn y)],
    fun y ↦ show (g y * Real.sqrt (h y)) ^ 2 = g y ^ 2 * h y by
      rw [mul_pow, Real.sq_sqrt (hh_nn y)],
    fun y ↦ Real.sq_sqrt (hh_nn y)] at hcs
  exact (hcs.trans (mul_le_mul_of_nonneg_left hB
    (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hh_nn y)))).trans_eq (mul_comm _ _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma kernelDiffSq_le_mix_rpow [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (b : Fin ℓ) (u v : M) :
    kernelDiffSq k t f b u v ≤
      kernelMixConst c₁ C₁ C₂ * (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ := by
  have hC₂ := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  have hB_nn : 0 ≤ 4 * C₂ ^ 2 + 2 * C₂ := by positivity
  have htd_nn : 0 ≤ t ^ ((Module.finrank ℝ E : ℝ) / 2) := (Real.rpow_pos_of_pos ht.1 _).le
  rw [kernelDiffSq_def]
  exact (kernel_diff_sq_le hG hS hf ht u v b).trans (by
    rw [div_eq_mul_inv]; gcongr; dsimp only [kernelMixConst]; linarith)

private lemma integral_kernelDiffSq_le_mix {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (b : Fin ℓ) (u : M) :
    ∫ v : M, kernelDiffSq k t f b u v ∂riemannianVolume I M ≤ kernelMixConst c₁ C₁ C₂ := by
  obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hC₂ : 0 < C₂ := ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hA_nn : 0 ≤ C₁ * (C₂ ^ 2 + C₂ / 2) / (Real.exp 1 * c₁) := by positivity
  simp_rw [kernelDiffSq_def]
  exact (integral_kernel_diff_sq_le hk hS hf ht u b).trans
    (by dsimp only [kernelMixConst]; linarith)

private lemma integral_kernelDiffSq_sq_le_mix_sq [ConnectedSpace M] {ℓ : ℕ}
    {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (b : Fin ℓ) (u : M) :
    ∫ v : M, kernelDiffSq k t f b u v ^ 2 ∂riemannianVolume I M ≤
      kernelMixConst c₁ C₁ C₂ ^ 2 * (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ := by
  obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hM_pos := kernelMixConst_pos hc₁ hC₁ ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  have htd_nn : 0 ≤ (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_pos_of_pos ht.1 _).le
  have hcont : Continuous (fun v : M ↦ kernelDiffSq k t f b u v) :=
    (continuous_kernelDiffSq hk ht.1 hf b).comp (Continuous.prodMk_right u)
  calc ∫ v : M, kernelDiffSq k t f b u v ^ 2 ∂riemannianVolume I M
      ≤ ∫ v : M, (kernelMixConst c₁ C₁ C₂ * (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹) *
          kernelDiffSq k t f b u v ∂riemannianVolume I M :=
        integral_mono (integrable_of_continuous_compact _ (hcont.pow 2))
          ((integrable_of_continuous_compact _ hcont).const_mul _) fun v ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right
              (kernelDiffSq_le_mix_rpow hG hS hf ht b u v) (kernelDiffSq_nonneg hk ht.1 f b u v)
    _ = (kernelMixConst c₁ C₁ C₂ * (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹) *
          ∫ v : M, kernelDiffSq k t f b u v ∂riemannianVolume I M := integral_const_mul _ _
    _ ≤ kernelMixConst c₁ C₁ C₂ ^ 2 * (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ := by
        have := mul_le_mul_of_nonneg_left (integral_kernelDiffSq_le_mix hk hG hS hf ht b u)
          (mul_nonneg hM_pos.le htd_nn)
        linarith [show (kernelMixConst c₁ C₁ C₂ * (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹) *
            kernelMixConst c₁ C₁ C₂ = kernelMixConst c₁ C₁ C₂ ^ 2 *
            (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ by ring]

private lemma ite_kernelDiffSq_le [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (J : Finset (Fin (ℓ + 1))) (σ : Equiv.Perm (Fin ℓ)) (y₀ : M) (x : Fin (ℓ + 1) → M)
    (b : Fin ℓ) :
    (if b.succ ∈ J then kernelDiffSq k t f (σ b) y₀ (x b.succ)
      else ∫ u : M, kernelDiffSq k t f (σ b) y₀ u ∂riemannianVolume I M) ≤
      kernelMixConst c₁ C₁ C₂ *
        (if b.succ ∈ J then (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ else 1) := by
  by_cases hb : b.succ ∈ J
  · simp only [hb, ↓reduceIte]; exact kernelDiffSq_le_mix_rpow hG hS hf ht (σ b) y₀ (x b.succ)
  · simp only [hb, ↓reduceIte, mul_one]; exact integral_kernelDiffSq_le_mix hk hG hS hf ht (σ b) y₀

private lemma integral_ite_kernelDiffSq_sq_le [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (J : Finset (Fin (ℓ + 1))) (b c : Fin ℓ) (x₀ : M) :
    (∫ u : M, (if b.succ ∈ J then kernelDiffSq k t f c x₀ u ^ 2
        else (∫ v : M, kernelDiffSq k t f c x₀ v ∂riemannianVolume I M) ^ 2)
        ∂riemannianVolume I M) ≤
      kernelMixConst c₁ C₁ C₂ ^ 2 *
        (if b.succ ∈ J then (t ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ else 1) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  by_cases hb : b.succ ∈ J
  · simp only [hb, ↓reduceIte]; exact integral_kernelDiffSq_sq_le_mix_sq hk hG hS hf ht c x₀
  · simp only [hb, ↓reduceIte, integral_const, probReal_univ, one_smul, mul_one]
    exact pow_le_pow_left₀ (integral_nonneg fun v ↦ kernelDiffSq_nonneg hk ht.1 f c x₀ v)
      (integral_kernelDiffSq_le_mix hk hG hS hf ht c x₀) 2

private lemma perm_linfty_bound [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {J : Finset (Fin (ℓ + 1))} (hJ : J.Nonempty)
    (σ : Equiv.Perm (Fin ℓ)) (x : Fin (ℓ + 1) → M) :
    ∫ y : Fin (ℓ + 1) → M, permKernelProd k t f σ (itePt J x y)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤
      (kernelMixConst c₁ C₁ C₂) ^ ℓ /
        t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  obtain ⟨_, hk_symm, _, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht.1
  obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hM_pos := kernelMixConst_pos hc₁ hC₁ ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  rw [integral_pi_permKernelProd hvol hk hf ht.1 J σ x]
  by_cases h0 : (0 : Fin (ℓ + 1)) ∈ J
  · simp only [h0, ↓reduceIte, integral_const, probReal_univ, one_smul]
    simpa only [Finset.card_univ, Fintype.card_fin, card_filter_succ_mem_of_mem h0] using
      prod_ite_rpow_le ht.1 J Finset.univ (fun b ↦
          if b.succ ∈ J then kernelDiffSq k t f (σ b) (x 0) (x b.succ)
          else ∫ u : M, kernelDiffSq k t f (σ b) (x 0) u ∂riemannianVolume I M)
        (fun b _ ↦ ite_kernelDiffSq_nonneg hk ht.1 f J σ (x 0) x b)
        (fun b _ ↦ ite_kernelDiffSq_le hk hG hS hf ht J σ (x 0) x b)
  · obtain ⟨aJ, haJ⟩ := hJ
    obtain ⟨a₀, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0 (h ▸ haJ))
    have hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 a₀)
    simp only [h0, ↓reduceIte]
    let restBound : ℝ := (kernelMixConst c₁ C₁ C₂) ^ (ℓ - 1) /
      t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ))
    have hpt (y₀ : M) : (∏ b : Fin ℓ, (if b.succ ∈ J then kernelDiffSq k t f (σ b) y₀ (x b.succ)
          else ∫ u : M, kernelDiffSq k t f (σ b) y₀ u ∂riemannianVolume I M)) ≤
          restBound * kernelDiffSq k t f (σ a₀) (x a₀.succ) y₀ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      simp only [haJ, ↓reduceIte]
      rw [kernelDiffSq_comm (hk_symm · ·) (σ a₀) y₀ (x a₀.succ),
        mul_comm (kernelDiffSq k t f (σ a₀) (x a₀.succ) y₀)]
      refine mul_le_mul_of_nonneg_right ?_ (kernelDiffSq_nonneg hk ht.1 f (σ a₀) (x a₀.succ) y₀)
      simpa only [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin,
        card_erase_filter_succ_mem_of_notMem h0 haJ] using
        prod_ite_rpow_le ht.1 J (Finset.univ.erase a₀) (fun b ↦
            if b.succ ∈ J then kernelDiffSq k t f (σ b) y₀ (x b.succ)
            else ∫ u : M, kernelDiffSq k t f (σ b) y₀ u ∂riemannianVolume I M)
          (fun b _ ↦ ite_kernelDiffSq_nonneg hk ht.1 f J σ y₀ x b)
          (fun b _ ↦ ite_kernelDiffSq_le hk hG hS hf ht J σ y₀ x b)
    calc ∫ y₀ : M, ∏ b : Fin ℓ, (if b.succ ∈ J then kernelDiffSq k t f (σ b) y₀ (x b.succ)
            else ∫ u : M, kernelDiffSq k t f (σ b) y₀ u ∂riemannianVolume I M) ∂riemannianVolume I M
        ≤ ∫ y₀ : M, restBound * kernelDiffSq k t f (σ a₀) (x a₀.succ) y₀ ∂riemannianVolume I M :=
          integral_mono (integrable_of_continuous_compact _ (continuous_finsetProd _ fun b _ ↦
            (continuous_ite_kernelDiffSq hk ht.1 hf J σ b).comp (Continuous.prodMk_right x)))
            (integrable_of_continuous_compact _ (((continuous_kernelDiffSq hk ht.1 hf (σ a₀)).comp
              (Continuous.prodMk_right (x a₀.succ))).const_mul _)) hpt
      _ = restBound * ∫ y₀ : M, kernelDiffSq k t f (σ a₀) (x a₀.succ) y₀ ∂riemannianVolume I M :=
          integral_const_mul _ _
      _ ≤ restBound * kernelMixConst c₁ C₁ C₂ := mul_le_mul_of_nonneg_left
          (integral_kernelDiffSq_le_mix hk hG hS hf ht (σ a₀) (x a₀.succ))
          (div_nonneg (pow_nonneg hM_pos.le _) (Real.rpow_pos_of_pos ht.1 _).le)
      _ = (kernelMixConst c₁ C₁ C₂) ^ ℓ /
            t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
          dsimp only [restBound]; rw [div_mul_eq_mul_div, ← pow_succ, Nat.sub_add_cancel hℓ]

/-- **Pointwise (`L^∞`) subset-marginal bound**: for any nonempty subset `J ⊆ Fin (ℓ + 1)`,
integrating `anchoredTerm k t f 0` over the remaining coordinates gives a uniform bound
`subsetKernelConst ℓ c₁ C₁ C₂ / t ^ (d * (J.card - 1) / 2)`. -/
theorem subset_integral_anchoredZero_linfty_le [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (J : Finset (Fin (ℓ + 1))) (hJ : J.Nonempty)
    (x : Fin (ℓ + 1) → M) :
    ∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f 0 (fun i ↦ if i ∈ J then x i else y i)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤
      subsetKernelConst ℓ c₁ C₁ C₂ /
        t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
  refine (integral_anchoredZero_ite_le_perm hk ht.1 hf J x).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun σ _ ↦ perm_linfty_bound hvol hk hG hS hf ht hJ σ x)
    (by positivity)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    subsetKernelConst_def]; dsimp only [kernelMixConst]; ring

private lemma perm_l2_bound_mem_zero [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {J : Finset (Fin (ℓ + 1))} (h0 : (0 : Fin (ℓ + 1)) ∈ J)
    (σ : Equiv.Perm (Fin ℓ)) :
    ∫ x : Fin (ℓ + 1) → M,
        (∫ y : Fin (ℓ + 1) → M, permKernelProd k t f σ (itePt J x y)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤
      (kernelMixConst c₁ C₁ C₂) ^ (2 * ℓ) /
        t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν : Measure M := riemannianVolume I M
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ ν) 0).symm
  let G : (Fin (ℓ + 1) → M) → ℝ := fun x ↦ ∏ b : Fin ℓ, (if b.succ ∈ J then
    kernelDiffSq k t f (σ b) (x 0) (x b.succ)
    else ∫ u : M, kernelDiffSq k t f (σ b) (x 0) u ∂ν) ^ 2
  have hint_prod : Integrable (fun p : M × (Fin ℓ → M) ↦
      G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p))
      (ν.prod (Measure.pi fun _ : Fin ℓ ↦ ν)) :=
    integrable_of_continuous_compact _ ((continuous_finsetProd _ fun b _ ↦
      ((continuous_ite_kernelDiffSq hk ht.1 hf J σ b).comp
        (Continuous.prodMk continuous_id (continuous_apply 0))).pow 2).comp
      continuous_piFinSuccAbove_symm)
  have hslice (x₀ : M) :
      ∫ y : Fin ℓ → M, G (Fin.cons x₀ y) ∂(Measure.pi fun _ : Fin ℓ ↦ ν) ≤
        (kernelMixConst c₁ C₁ C₂) ^ (2 * ℓ) /
          t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
    let g : Fin ℓ → M → ℝ := fun b u ↦ if b.succ ∈ J then kernelDiffSq k t f (σ b) x₀ u ^ 2
      else (∫ v : M, kernelDiffSq k t f (σ b) x₀ v ∂ν) ^ 2
    rw [show (fun y : Fin ℓ → M ↦ G (Fin.cons x₀ y)) = fun y ↦ ∏ b, g b (y b) from
        funext fun y ↦ by simp only [G, g, Fin.cons_zero, Fin.cons_succ, ite_pow],
      MeasureTheory.integral_fintype_prod_eq_prod g (μ := fun _ ↦ ν)]
    simpa only [Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 ℓ,
      card_filter_succ_mem_of_mem h0] using prod_ite_rpow_le ht.1 J Finset.univ
        (fun b ↦ ∫ u : M, g b u ∂ν)
        (fun b _ ↦ integral_nonneg fun u ↦ by dsimp only [g]; split_ifs <;> exact sq_nonneg _)
        (fun b _ ↦ integral_ite_kernelDiffSq_sq_le hvol hk hG hS hf ht J b (σ b) x₀)
  rw [show (fun x : Fin (ℓ + 1) → M ↦ (∫ y : Fin (ℓ + 1) → M, permKernelProd k t f σ
      (itePt J x y) ∂(Measure.pi fun _ ↦ ν)) ^ 2) = G from funext fun x ↦ by
      rw [integral_pi_permKernelProd hvol hk hf ht.1 J σ x]
      simp only [h0, ↓reduceIte, integral_const, probReal_univ, one_smul, ← Finset.prod_pow]; rfl,
    ← hmp.integral_comp' (g := G), integral_prod _ hint_prod]
  simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  refine (integral_mono (by simpa only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    using hint_prod.integral_prod_left) (integrable_const _) hslice).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private lemma perm_l2_bound_notMem_zero [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {J : Finset (Fin (ℓ + 1))} (h0 : (0 : Fin (ℓ + 1)) ∉ J)
    (hJ : J.Nonempty) (σ : Equiv.Perm (Fin ℓ)) :
    ∫ x : Fin (ℓ + 1) → M,
        (∫ y : Fin (ℓ + 1) → M, permKernelProd k t f σ (itePt J x y)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤
      (kernelMixConst c₁ C₁ C₂) ^ (2 * ℓ) /
        t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨_, hk_symm, _, _⟩ := ((isHeatKernel_iff I k).mp hk).1 t ht.1
  obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hM_pos := kernelMixConst_pos hc₁ hC₁ ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
  obtain ⟨aJ, haJ⟩ := hJ
  obtain ⟨a₀, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0 (h ▸ haJ))
  have hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 a₀)
  let ν : Measure M := riemannianVolume I M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ ν
  let B := kernelMixConst c₁ C₁ C₂
  let G : (Fin (ℓ + 1) → M) → M → ℝ := fun x y₀ ↦
    ∏ b ∈ Finset.univ.erase a₀, (if b.succ ∈ J then kernelDiffSq k t f (σ b) y₀ (x b.succ)
      else ∫ v : M, kernelDiffSq k t f (σ b) y₀ v ∂ν)
  let H : (Fin (ℓ + 1) → M) → M → ℝ := fun x y₀ ↦ kernelDiffSq k t f (σ a₀) y₀ (x a₀.succ)
  have hG_cont : Continuous (Function.uncurry G) :=
    continuous_finsetProd _ fun b _ ↦ continuous_ite_kernelDiffSq hk ht.1 hf J σ b
  have hH_cont : Continuous (Function.uncurry H) := (continuous_kernelDiffSq hk ht.1 hf (σ a₀)).comp
    (Continuous.prodMk continuous_snd ((continuous_apply a₀.succ).comp continuous_fst))
  have hcs (x : Fin (ℓ + 1) → M) : (∫ y : Fin (ℓ + 1) → M,
      permKernelProd k t f σ (itePt J x y) ∂μPi) ^ 2 ≤ B * ∫ y₀ : M, G x y₀ ^ 2 * H x y₀ ∂ν := by
    rw [integral_pi_permKernelProd hvol hk hf ht.1 J σ x]; simp only [h0, ↓reduceIte]
    rw [show (fun y₀ : M ↦ ∏ b : Fin ℓ, (if b.succ ∈ J then
          kernelDiffSq k t f (σ b) y₀ (x b.succ) else ∫ u : M, kernelDiffSq k t f (σ b) y₀ u ∂ν)) =
        fun y₀ : M ↦ G x y₀ * H x y₀ from funext fun y₀ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      simp only [haJ, ↓reduceIte]; exact mul_comm _ _]
    refine sq_integral_mul_le_bound ν (hG_cont.comp (Continuous.prodMk_right x))
      (hH_cont.comp (Continuous.prodMk_right x)) (fun _ ↦ kernelDiffSq_nonneg hk ht.1 f (σ a₀) _ _)
      ?_
    rw [show (fun y₀ : M ↦ (Function.uncurry H ∘ fun y ↦ (x, y)) y₀) =
        fun y₀ ↦ kernelDiffSq k t f (σ a₀) (x a₀.succ) y₀ from
      funext fun y₀ ↦ kernelDiffSq_comm (hk_symm · ·) (σ a₀) y₀ (x a₀.succ)]
    exact integral_kernelDiffSq_le_mix hk hG hS hf ht (σ a₀) (x a₀.succ)
  have hGH_int : Integrable (fun p : (Fin (ℓ + 1) → M) × M ↦ G p.1 p.2 ^ 2 * H p.1 p.2)
      (μPi.prod ν) := integrable_of_continuous_compact _ ((hG_cont.pow 2).mul hH_cont)
  have hinner_y₀ (y₀ : M) :
      ∫ x : Fin (ℓ + 1) → M, G x y₀ ^ 2 * H x y₀ ∂μPi ≤
        B * B ^ (2 * (ℓ - 1)) / t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
    let ψ : Fin (ℓ + 1) → M → ℝ := fun i u ↦ Fin.cases (motive := fun _ ↦ ℝ) (1 : ℝ) (fun b ↦
      if b = a₀ then kernelDiffSq k t f (σ a₀) y₀ u
      else if b.succ ∈ J then kernelDiffSq k t f (σ b) y₀ u ^ 2
      else (∫ v : M, kernelDiffSq k t f (σ b) y₀ v ∂ν) ^ 2) i
    simp_rw [fun x : Fin (ℓ + 1) → M ↦ show G x y₀ ^ 2 * H x y₀ = ∏ i : Fin (ℓ + 1), ψ i (x i) by
      rw [Fin.prod_univ_succ]; simp only [ψ, Fin.cases_zero, Fin.cases_succ, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      simp only [↓reduceIte, G, H, mul_comm (kernelDiffSq k t f (σ a₀) y₀ (x a₀.succ))]
      congr 1; rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun b hb ↦ ?_
      simp only [(Finset.mem_erase.mp hb).1, ↓reduceIte]; split_ifs <;> rfl]
    rw [MeasureTheory.integral_fintype_prod_eq_prod _ (μ := fun _ ↦ ν), Fin.prod_univ_succ]
    simp only [ψ, Fin.cases_zero, Fin.cases_succ, integral_const, probReal_univ, one_smul, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]; simp only [↓reduceIte]
    have hrest_nn (b : Fin ℓ) : 0 ≤ ∫ u : M, ψ b.succ u ∂ν := integral_nonneg fun u ↦ by
      dsimp only [ψ]; simp only [Fin.cases_succ]; split_ifs
      · exact kernelDiffSq_nonneg hk ht.1 f (σ a₀) y₀ u
      · exact sq_nonneg _
      · exact sq_nonneg _
    have hprod_rest : (∏ b ∈ Finset.univ.erase a₀, ∫ u : M, ψ b.succ u ∂ν) ≤
        B ^ (2 * (ℓ - 1)) / t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
      have hp := prod_ite_rpow_le ht.1 J (Finset.univ.erase a₀) (fun b ↦ ∫ u : M, ψ b.succ u ∂ν)
        (fun b _ ↦ hrest_nn b) (fun b hb ↦ by
          dsimp only [ψ]; simp only [Fin.cases_succ, (Finset.mem_erase.mp hb).1, ↓reduceIte]
          exact integral_ite_kernelDiffSq_sq_le hvol hk hG hS hf ht J b (σ b) y₀)
      rwa [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin,
        ← pow_mul, card_erase_filter_succ_mem_of_notMem h0 haJ] at hp
    refine (mul_le_mul (integral_kernelDiffSq_le_mix hk hG hS hf ht (σ a₀) y₀) hprod_rest
      (Finset.prod_nonneg fun b _ ↦ hrest_nn b) hM_pos.le).trans_eq (mul_div_assoc' _ _ _)
  calc ∫ x : Fin (ℓ + 1) → M, (∫ y : Fin (ℓ + 1) → M,
          permKernelProd k t f σ (itePt J x y) ∂μPi) ^ 2 ∂μPi
      ≤ ∫ x : Fin (ℓ + 1) → M, (B * ∫ y₀ : M, G x y₀ ^ 2 * H x y₀ ∂ν) ∂μPi :=
        integral_mono (integrable_of_continuous_compact μPi
          ((continuous_integral_permKernelProd_ite hk ht.1 hf σ J).pow 2))
          (hGH_int.integral_prod_left.const_mul B) hcs
    _ = B * ∫ y₀ : M, (∫ x : Fin (ℓ + 1) → M, G x y₀ ^ 2 * H x y₀ ∂μPi) ∂ν := by
        rw [integral_const_mul, ← integral_prod _ hGH_int, integral_prod_symm _ hGH_int]
    _ ≤ B ^ (2 * ℓ) / t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left (integral_mono hGH_int.integral_prod_right
          (integrable_const _) hinner_y₀) hM_pos.le).trans_eq ?_
        rw [integral_const, probReal_univ, one_smul, mul_div_assoc']; congr 1
        rw [← mul_assoc, ← sq, ← pow_add]; congr 1; omega

/-- **L² subset-marginal bound**: for any nonempty subset `J ⊆ Fin (ℓ + 1)`, the `L^2` norm of
the `Jᶜ`-marginal of `anchoredTerm k t f 0` is bounded by
`subsetKernelConst ℓ c₁ C₁ C₂ / t ^ (d * (J.card - 1) / 4)`. -/
theorem subset_integral_anchoredZero_l2_le [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (J : Finset (Fin (ℓ + 1))) (hJ : J.Nonempty) :
    (∫ x : Fin (ℓ + 1) → M,
        (∫ y : Fin (ℓ + 1) → M,
          anchoredTerm k t f 0 (fun i ↦ if i ∈ J then x i else y i)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ (1 / 2 : ℝ) ≤
      subsetKernelConst ℓ c₁ C₁ C₂ /
        t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (4 : ℝ)) := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ riemannianVolume I M
  obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
  have hM_nn := (kernelMixConst_pos hc₁ hC₁ ((isHeatTaylorBounded_iff I k f C₂).mp hS).1).le
  have hperm_l2 (σ : Equiv.Perm (Fin ℓ)) :
      ∫ x, (∫ y, permKernelProd k t f σ (itePt J x y) ∂μPi) ^ 2 ∂μPi ≤
        ((kernelMixConst c₁ C₁ C₂) ^ ℓ /
          t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (4 : ℝ))) ^ 2 := by
    have hb : ∫ x, (∫ y, permKernelProd k t f σ (itePt J x y) ∂μPi) ^ 2 ∂μPi ≤
        (kernelMixConst c₁ C₁ C₂) ^ (2 * ℓ) /
          t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
      by_cases h0 : (0 : Fin (ℓ + 1)) ∈ J
      · exact perm_l2_bound_mem_zero hvol hk hG hS hf ht h0 σ
      · exact perm_l2_bound_notMem_zero hvol hk hG hS hf ht h0 hJ σ
    refine hb.trans_eq ?_
    rw [div_pow, ← pow_mul, mul_comm ℓ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.1.le]
    congr 2; ring
  refine (l2_avg_sq_rpow_le (sq_nonneg (ℓ.factorial : ℝ)) (div_nonneg (pow_nonneg hM_nn _)
      (Real.rpow_pos_of_pos ht.1 _).le)
    (integrable_of_continuous_compact μPi
      ((continuous_integral_anchoredTerm_ite hk ht.1 hf 0 J).pow 2))
    (fun σ ↦ integrable_of_continuous_compact μPi
      ((continuous_integral_permKernelProd_ite hk ht.1 hf σ J).pow 2))
    (fun x ↦ sq_le_const_mul_card_sum_sq
      (integral_nonneg fun y ↦ anchoredTerm_nonneg hk ht.1 f 0 _)
      (integral_anchoredZero_ite_le_perm hk ht.1 hf J x)) hperm_l2).trans_eq ?_
  rw [Real.sqrt_sq (Nat.cast_nonneg _), Fintype.card_perm, Fintype.card_fin, subsetKernelConst_def]
  dsimp only [kernelMixConst]; ring

/-- **Literal `Jᶜ`-product `L^∞` bound**: for any nonempty `J ⊆ Fin (ℓ + 1)` and `xJ : J → M`,
integrating `anchoredTerm k t f 0` over `↥(Jᶜ) → M` is bounded by
`subsetKernelConst ℓ c₁ C₁ C₂ / t ^ (d * (J.card - 1) / 2)`. -/
theorem subset_integral_anchoredZero_pi_linfty_le [ConnectedSpace M] {ℓ : ℕ}
    {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (J : Finset (Fin (ℓ + 1))) (hJ : J.Nonempty) (xJ : J → M) :
    ∫ yJc : ↥(Jᶜ) → M, anchoredTerm k t f 0 (spliceFin J xJ yJc)
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤
      subsetKernelConst ℓ c₁ C₁ C₂ /
        t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ)) := by
  let x : Fin (ℓ + 1) → M := fun i ↦ if hi : i ∈ J then xJ ⟨i, hi⟩ else Classical.arbitrary M
  rw [integral_spliceFin_eq_pi hvol J (continuous_anchoredTerm hk ht.1 hf 0) xJ,
    show (fun y : Fin (ℓ + 1) → M ↦ anchoredTerm k t f 0 (fun i ↦ if hi : i ∈ J then xJ ⟨i, hi⟩
        else y i)) = fun y ↦ anchoredTerm k t f 0 (fun i ↦ if i ∈ J then x i else y i) from
      funext fun y ↦ congrArg (anchoredTerm k t f 0) (funext fun i ↦ by
        by_cases hi : i ∈ J <;> simp [x, hi])]
  exact subset_integral_anchoredZero_linfty_le hvol hk hG hS hf ht J hJ x

/-- **Literal `J`-and-`Jᶜ`-product `L^2` bound**: for any nonempty `J ⊆ Fin (ℓ + 1)`, the
`L^2(M^|J|)` norm of the `Jᶜ`-marginal of `anchoredTerm k t f 0` is bounded by
`subsetKernelConst ℓ c₁ C₁ C₂ / t ^ (d * (J.card - 1) / 4)`. -/
theorem subset_integral_anchoredZero_pi_l2_le [ConnectedSpace M] {ℓ : ℕ}
    {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (J : Finset (Fin (ℓ + 1))) (hJ : J.Nonempty) :
    (∫ xJ : J → M,
        (∫ yJc : ↥(Jᶜ) → M, anchoredTerm k t f 0 (spliceFin J xJ yJc)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
        ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ (1 / 2 : ℝ) ≤
      subsetKernelConst ℓ c₁ C₁ C₂ /
        t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (4 : ℝ)) := by
  rw [integral_spliceFin_sq_eq_pi hvol J (continuous_anchoredTerm hk ht.1 hf 0)]
  exact subset_integral_anchoredZero_l2_le hvol hk hG hS hf ht J hJ

private lemma integral_anchoredZero_empty_le [ConnectedSpace M] {ℓ : ℕ} {k : ℝ → M → M → ℝ}
    {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ} (hvol : riemannianTotalVolume I M = 1)
    (hk : IsHeatKernel I k) (hG : IsGaussianHeatKernelBounded I k c₁ C₁)
    (hS : IsHeatTaylorBounded I k f C₂) (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f 0 y
        ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤ subsetKernelConst ℓ c₁ C₁ C₂ := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ν : Measure M := riemannianVolume I M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ ν
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ ν) 0).symm
  have hint : Integrable (fun p : M × (Fin ℓ → M) ↦ anchoredTerm k t f 0
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ M) 0).symm p))
      (ν.prod (Measure.pi fun _ : Fin ℓ ↦ ν)) :=
    hmp.integrable_comp_of_integrable
      (integrable_of_continuous_compact μPi (continuous_anchoredTerm hk ht.1 hf 0))
  have hslice (x₀ : M) :
      ∫ y' : Fin ℓ → M, anchoredTerm k t f 0 (Fin.cons x₀ y') ∂(Measure.pi fun _ ↦ ν) ≤
        subsetKernelConst ℓ c₁ C₁ C₂ := by
    simpa only [Finset.card_singleton, Nat.sub_self, mul_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero, div_one] using
      (integral_anchoredZero_singleton_zero_eq hvol hk ht.1 hf x₀).symm.trans_le
        (subset_integral_anchoredZero_linfty_le hvol hk hG hS hf ht
          {0} (Finset.singleton_nonempty 0) (fun _ ↦ x₀))
  rw [← hmp.integral_comp' (g := anchoredTerm k t f 0), integral_prod _ hint]
  simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  refine (integral_mono (by simpa only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    using hint.integral_prod_left) (integrable_const _) hslice).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private lemma subset_integral_anchoredTerm_bounds [ConnectedSpace M] {ℓ : ℕ}
    {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (a : Fin (ℓ + 1)) (J : Finset (Fin (ℓ + 1))) :
    (∀ x : Fin (ℓ + 1) → M,
        ∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f a (itePt J x y)
          ∂(Measure.pi fun _ ↦ riemannianVolume I M) ≤
          subsetKernelConst ℓ c₁ C₁ C₂ /
            t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ))) ∧
      ((∫ x : Fin (ℓ + 1) → M,
          (∫ y : Fin (ℓ + 1) → M, anchoredTerm k t f a (itePt J x y)
            ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ (1 / 2 : ℝ) ≤
          subsetKernelConst ℓ c₁ C₁ C₂ /
            t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (4 : ℝ))) := by
  let _ : IsProbabilityMeasure (riemannianVolume I M) := isProbabilityMeasure_riemannianVolume hvol
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ riemannianVolume I M
  set τ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.swap 0 a
  let J' : Finset (Fin (ℓ + 1)) := J.map τ.toEmbedding
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have hconst_val (x : Fin (ℓ + 1) → M) :
        ∫ y, anchoredTerm k t f a (itePt ∅ x y) ∂μPi = ∫ y', anchoredTerm k t f 0 y' ∂μPi := by
      rw [integral_anchoredTerm_swap_eq hvol hk ht.1 hf a ∅ x]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y' ↦
        congrArg (anchoredTerm k t f 0) (funext fun i ↦ by simp [itePt_apply]))
    have hle := integral_anchoredZero_empty_le hvol hk hG hS hf ht
    have hnn : 0 ≤ ∫ y', anchoredTerm k t f 0 y' ∂μPi :=
      integral_nonneg fun y' ↦ anchoredTerm_nonneg hk ht.1 f 0 y'
    simp only [Finset.card_empty, Nat.zero_sub, mul_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero, div_one]
    refine ⟨fun x ↦ (hconst_val x).symm ▸ hle, ?_⟩
    change (∫ x, (∫ y, anchoredTerm k t f a (itePt ∅ x y) ∂μPi) ^ 2 ∂μPi) ^ (1 / 2 : ℝ) ≤ _
    simp_rw [hconst_val]; rw [integral_const, probReal_univ, one_smul]
    exact rpow_half_le_of_le_sq (sq_nonneg _) (hnn.trans hle) (pow_le_pow_left₀ hnn hle 2)
  · have hJ' : J'.Nonempty := by obtain ⟨j, hj⟩ := hJ; exact ⟨τ j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [integral_anchoredTerm_swap_eq hvol hk ht.1 hf a J x,
        ← Finset.card_map (f := τ.toEmbedding) (s := J)]
      exact subset_integral_anchoredZero_linfty_le hvol hk hG hS hf ht J' hJ' (x ∘ τ)
    · rw [integral_anchoredTerm_swap_sq_eq hvol hk ht.1 hf a J,
        ← Finset.card_map (f := τ.toEmbedding) (s := J)]
      exact subset_integral_anchoredZero_l2_le hvol hk hG hS hf ht J' hJ'

/-- **Subset-marginal `L^∞` and `L^2` bounds for `hodgeUStatKernel`**: for EVERY subset
`J : Finset (Fin (ℓ + 1))` (including `J = ∅`),
1. `|∫ y, h_t(if i ∈ J then x i else y i) dVol^{⊗(ℓ+1)}| ≤ subsetKernelConst / t^{d(|J|-1)/2}`,
2. `‖∫ y, h_t(if i ∈ J then · i else y i) dVol^{⊗(ℓ+1)}‖_{L²} ≤ subsetKernelConst / t^{d(|J|-1)/4}`.
-/
theorem subset_integral_hodgeUStatKernel_bounds [ConnectedSpace M] {ℓ : ℕ}
    {k : ℝ → M → M → ℝ} {f : Fin ℓ → M → ℝ} {c₁ C₁ C₂ t : ℝ}
    (hvol : riemannianTotalVolume I M = 1) (hk : IsHeatKernel I k)
    (hG : IsGaussianHeatKernelBounded I k c₁ C₁) (hS : IsHeatTaylorBounded I k f C₂)
    (hf : ∀ b, ContMDiff I 𝓘(ℝ) ∞ (f b)) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (J : Finset (Fin (ℓ + 1))) :
    (∀ x : Fin (ℓ + 1) → M,
        |∫ y : Fin (ℓ + 1) → M,
            hodgeUStatKernel k t f (fun i ↦ if i ∈ J then x i else y i)
            ∂(Measure.pi fun _ ↦ riemannianVolume I M)| ≤
          subsetKernelConst ℓ c₁ C₁ C₂ /
            t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (2 : ℝ))) ∧
      ((∫ x : Fin (ℓ + 1) → M,
          (∫ y : Fin (ℓ + 1) → M,
            hodgeUStatKernel k t f (fun i ↦ if i ∈ J then x i else y i)
            ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ 2
          ∂(Measure.pi fun _ ↦ riemannianVolume I M)) ^ (1 / 2 : ℝ) ≤
          subsetKernelConst ℓ c₁ C₁ C₂ /
            t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (4 : ℝ))) := by
  let _ := I.secondCountableTopology; let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μPi : Measure (Fin (ℓ + 1) → M) := Measure.pi fun _ ↦ riemannianVolume I M
  have havg_y := integral_hodgeUStatKernel_itePt_eq hk ht.1 hf J
  have hbound_a (a : Fin (ℓ + 1)) := subset_integral_anchoredTerm_bounds hvol hk hG hS hf ht a J
  have h1 : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · intro x; rw [abs_of_nonneg (integral_nonneg fun y ↦ hodgeUStatKernel_nonneg hk ht.1 f _)]
    change ∫ y, hodgeUStatKernel k t f (itePt J x y) ∂μPi ≤ _; rw [havg_y x]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ (hbound_a a).1 x)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Nat.cast_add_one ℓ, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]
  · obtain ⟨hc₁, hC₁, _⟩ := (isGaussianHeatKernelBounded_iff I k c₁ C₁).mp hG
    have hC_pos := subsetKernelConst_pos ℓ hc₁ hC₁ ((isHeatTaylorBounded_iff I k f C₂).mp hS).1
    have h_l2_sq (a : Fin (ℓ + 1)) :
        ∫ x, (∫ y, anchoredTerm k t f a (itePt J x y) ∂μPi) ^ 2 ∂μPi ≤
          (subsetKernelConst ℓ c₁ C₁ C₂ /
            t ^ (((Module.finrank ℝ E) * (J.card - 1) : ℕ) / (4 : ℝ))) ^ 2 := by
      have ha_nn : 0 ≤ ∫ x, (∫ y, anchoredTerm k t f a (itePt J x y) ∂μPi) ^ 2 ∂μPi :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ha_nn (1 / 2 : ℝ)) (hbound_a a).2 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_nn] at hpow
      norm_num only at hpow; rwa [Real.rpow_one] at hpow
    refine (l2_avg_sq_rpow_le (sq_nonneg ((ℓ + 1 : ℝ)⁻¹))
      (div_nonneg hC_pos.le (Real.rpow_pos_of_pos ht.1 _).le)
      (integrable_of_continuous_compact μPi (by
        rw [show (fun x ↦ (∫ y, hodgeUStatKernel k t f (itePt J x y) ∂μPi) ^ 2) =
            fun x ↦ (((ℓ + 1 : ℝ)⁻¹) * ∑ a : Fin (ℓ + 1),
              ∫ y, anchoredTerm k t f a (itePt J x y) ∂μPi) ^ 2 from
          funext fun x ↦ congrArg (· ^ 2) (havg_y x)]
        exact (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
          continuous_integral_anchoredTerm_ite hk ht.1 hf a J)).pow 2))
      (fun a ↦ integrable_of_continuous_compact μPi
        ((continuous_integral_anchoredTerm_ite hk ht.1 hf a J).pow 2))
      (fun x ↦ sq_le_const_mul_card_sum_sq
        (integral_nonneg fun y ↦ hodgeUStatKernel_nonneg hk ht.1 f _) (havg_y x).le)
      h_l2_sq).trans_eq ?_
    rw [Real.sqrt_sq (inv_nonneg.mpr (by positivity)), Fintype.card_fin,
      ← Nat.cast_add_one ℓ, inv_mul_cancel₀ h1, one_mul]

end SubsetBounds

end Papers.arxiv_2504_03427
