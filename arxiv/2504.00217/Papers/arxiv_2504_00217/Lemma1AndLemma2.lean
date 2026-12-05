module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.SupportingLemmas

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Full Proof of Lemma 1 ($L$-Mixing Inheritance and Constants)

Completes the proof of Lemma 1 (`lem:L-mixing_constant_collection`, Section 4.1) of Zheng and
Lamperski (`arXiv:2504.00217v2`):
- `Papers.arxiv_2504_00217.isDiscreteLMixing_and_mixingSum_centeredSegmentFourier_le`:
  $L$-mixing inheritance and $\Gamma_{d,2q}(\tilde{\mathbf{y}}(s)) \le c_{2,q}$
  (equations `eq:Gamma_tilde_y_term_2` and `eq:Gamma_tilde_y`).
- `Papers.arxiv_2504_00217.momentBound_outerCenteredSegmentFourier_le` and
  `Papers.arxiv_2504_00217.mixingSum_outerCenteredSegmentFourier_le`: moment bound
  $M_{2q}(\tilde{\mathbf{y}}(s)\tilde{\mathbf{y}}(s)^\star) \le c_{1,2q}^2$ and mixing-sum bound
  $\Gamma_{d,2q}(\tilde{\mathbf{y}}(s)\tilde{\mathbf{y}}(s)^\star) \le 6 c_{1,2q} c_{2,2q}$.
- `Papers.arxiv_2504_00217.lemma_L_mixing_constant_collection`: bundled statement and proof of
  Lemma 1 (`lem:L-mixing_constant_collection`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section OuterHelpers

variable {n : ℕ}

lemma outerComplex_sub_outerComplex (u v : EuclideanSpace ℂ (Fin n)) :
    outerComplex u u - outerComplex v v = outerComplex (u - v) u + outerComplex v (u - v) := by
  ext a b
  simp only [outerComplex_def, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
    PiLp.sub_apply, star_sub]
  ring

lemma norm_outerComplex_sub_outerComplex_le (u v : EuclideanSpace ℂ (Fin n)) :
    ‖outerComplex u u - outerComplex v v‖ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
  rw [outerComplex_sub_outerComplex]
  calc ‖outerComplex (u - v) u + outerComplex v (u - v)‖
      ≤ ‖outerComplex (u - v) u‖ + ‖outerComplex v (u - v)‖ := norm_add_le _ _
    _ = ‖u - v‖ * ‖u‖ + ‖v‖ * ‖u - v‖ := by rw [norm_outerComplex, norm_outerComplex]
    _ = ‖u - v‖ * (‖u‖ + ‖v‖) := by ring

lemma continuous_outerComplex :
    Continuous (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      outerComplex p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      outerComplex p.1 p.2) =
      fun p ↦ Matrix.of fun a b ↦ p.1.ofLp a * starRingEnd ℂ (p.2.ofLp b) := by
    ext p a b; rw [outerComplex_def]; rfl
  rw [heq]
  refine continuous_matrix fun a b ↦ ?_
  have ha : Continuous (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      p.1.ofLp a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) a).comp continuous_fst
  have hb : Continuous (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      p.2.ofLp b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) b).comp continuous_snd
  exact ha.mul (Complex.continuous_conj.comp hb)

/-- Overlap-counting inequality for shifted lag sums:
$\sum_{\ell = L_0 + 1}^{L_0 + 1 + N} \sum_{k=0}^{M-1} \gamma(\ell K + k - (M - 1)) \le
(L_0 + 1) \sum_{\tau=0}^\infty \gamma(\tau)$ where $L_0 = \lfloor (M-1)/K \rfloor$. -/
lemma sum_Icc_range_mixingCoeff_le {γ : ℕ → ℝ} (hγ_nn : ∀ τ, 0 ≤ γ τ)
    (hγ_sum : Summable γ) {M K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ l ∈ Finset.Icc ((M - 1) / K + 1) ((M - 1) / K + 1 + N),
      ∑ k ∈ Finset.range M, γ (l * K + k - (M - 1)) ≤
      (((M - 1) / K + 1 : ℕ) : ℝ) * ∑' τ : ℕ, γ τ := by
  let L0 : ℕ := (M - 1) / K
  let S : Finset (ℕ × ℕ) := Finset.Icc (L0 + 1) (L0 + 1 + N) ×ˢ Finset.range M
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * K + p.2 - (M - 1)
  have hprod : ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + N),
      ∑ k ∈ Finset.range M, γ (l * K + k - (M - 1)) = ∑ p ∈ S, γ (g p) :=
    (Finset.sum_product _ _ fun p ↦ γ (g p)).symm
  have hfib : ∑ p ∈ S, γ (g p) = ∑ τ ∈ S.image g, ∑ p ∈ S with g p = τ, γ τ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := S.image g)
      (fun p hp ↦ Finset.mem_image_of_mem g hp) (fun p ↦ γ (g p))]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hcard : ∀ τ ∈ S.image g,
      ((S.filter fun p ↦ g p = τ).card : ℝ) ≤ ((L0 + 1 : ℕ) : ℝ) := fun τ hτ ↦ by
    obtain ⟨p₀, hp₀S, hp₀g⟩ := Finset.mem_image.mp hτ
    have hne : (S.filter fun p ↦ g p = τ).Nonempty :=
      ⟨p₀, Finset.mem_filter.mpr ⟨hp₀S, hp₀g⟩⟩
    let lmin : ℕ := ((S.filter fun p ↦ g p = τ).image Prod.fst).min' (hne.image _)
    obtain ⟨q₀, hq₀F, hq₀fst⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((S.filter fun p ↦ g p = τ).image Prod.fst) (hne.image _))
    have hq₀S : q₀ ∈ S := (Finset.mem_filter.mp hq₀F).1
    have hq₀g : g q₀ = τ := (Finset.mem_filter.mp hq₀F).2
    have hq₀_l : L0 + 1 ≤ q₀.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hq₀S).1).1
    have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
    have hq₀_gt : M - 1 < q₀.1 * K :=
      (Nat.lt_mul_div_succ (M - 1) hK_pos).trans_le
        ((Nat.mul_le_mul_left K hq₀_l).trans_eq (Nat.mul_comm K q₀.1))
    have hinj : Set.InjOn Prod.fst (S.filter fun p ↦ g p = τ : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
      have hag : g a = τ := (Finset.mem_filter.mp ha).2
      have hbg : g b = τ := (Finset.mem_filter.mp hb).2
      have ha_gt : M - 1 < a.1 * K :=
        (Nat.lt_mul_div_succ (M - 1) hK_pos).trans_le
          ((Nat.mul_le_mul_left K (Finset.mem_Icc.mp (Finset.mem_product.mp haS).1).1).trans_eq
            (Nat.mul_comm K a.1))
      have hb_gt : M - 1 < b.1 * K :=
        (Nat.lt_mul_div_succ (M - 1) hK_pos).trans_le
          ((Nat.mul_le_mul_left K (Finset.mem_Icc.mp (Finset.mem_product.mp hbS).1).1).trans_eq
            (Nat.mul_comm K b.1))
      have hsum_eq : a.1 * K + a.2 = b.1 * K + b.2 := by
        dsimp only [g] at hag hbg; omega
      ext
      · exact hab
      · rw [hab] at hsum_eq; omega
    have hmaps : ∀ p ∈ S.filter (fun p ↦ g p = τ), p.1 ∈ Finset.Icc lmin (lmin + L0) := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hpg : g p = τ := (Finset.mem_filter.mp hp).2
      have hp_gt : M - 1 < p.1 * K :=
        (Nat.lt_mul_div_succ (M - 1) hK_pos).trans_le
          ((Nat.mul_le_mul_left K (Finset.mem_Icc.mp (Finset.mem_product.mp hpS).1).1).trans_eq
            (Nat.mul_comm K p.1))
      have hle1 : lmin ≤ p.1 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hsum_eq : p.1 * K + p.2 = q₀.1 * K + q₀.2 := by
        dsimp only [g] at hpg hq₀g; omega
      have hq₀fst' : q₀.1 = lmin := hq₀fst
      have hq₂ : q₀.2 < M := Finset.mem_range.mp (Finset.mem_product.mp hq₀S).2
      have hp1_mul : q₀.1 * K ≤ p.1 * K :=
        Nat.mul_le_mul_right K (hq₀fst'.symm ▸ hle1)
      have hdiff_mul : (p.1 - lmin) * K ≤ M - 1 := by
        rw [Nat.sub_mul, ← hq₀fst']
        omega
      have hdiff_le : p.1 - lmin ≤ L0 :=
        (Nat.le_div_iff_mul_le hK_pos).mpr hdiff_mul
      exact Finset.mem_Icc.mpr
        ⟨hle1, (Nat.sub_le_iff_le_add.mp hdiff_le).trans_eq (Nat.add_comm _ _)⟩
    have hcard_le := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
    rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left] at hcard_le
    exact Nat.cast_le.mpr hcard_le
  rw [hprod, hfib]
  calc ∑ τ ∈ S.image g, ∑ p ∈ S with g p = τ, γ τ
      = ∑ τ ∈ S.image g, ((S.filter fun p ↦ g p = τ).card : ℝ) * γ τ :=
        Finset.sum_congr rfl fun τ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ τ ∈ S.image g, ((L0 + 1 : ℕ) : ℝ) * γ τ :=
        Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_right (hcard τ hτ) (hγ_nn τ)
    _ = ((L0 + 1 : ℕ) : ℝ) * ∑ τ ∈ S.image g, γ τ := (Finset.mul_sum _ _ _).symm
    _ ≤ ((L0 + 1 : ℕ) : ℝ) * ∑' τ : ℕ, γ τ :=
        mul_le_mul_of_nonneg_left
          (hγ_sum.sum_le_tsum (S.image g) fun τ _ ↦ hγ_nn τ) (Nat.cast_nonneg _)

private lemma condExp_finset_sum {Ω E ι : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (μ[fun ω ↦ ∑ i ∈ s, f i ω | m]) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (μ[f i | m]) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear hfa ha ih hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simp only [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
    have hadd := condExp_add hfa hfs m
    filter_upwards [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    exact h1.trans (by rw [Pi.add_apply, h2])

end OuterHelpers

section Lemma1Complete

variable {n : ℕ}

/-- Lag-$\ell$ mixing coefficient bound (`eq:Gamma_tilde_y_term_2`) for
$\ell \ge \lfloor (M-1)/K \rfloor + 1$. -/
lemma mixingCoeff_centeredSegmentFourier_tail_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {M K : ℕ} {w : ℕ → ℝ → ℂ}
    (hw : IsValidWindow M K w) {r : ℝ≥0} (hr : 1 ≤ r) (s : ℝ) {l : ℕ}
    (hl : (M - 1) / K + 1 ≤ l) :
    mixingCoeff μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) r l ≤
      ∑ k ∈ Finset.range M, mixingCoeff μ 𝒢 Y r (l * K + k - (M - 1)) := by
  have hw' := (isValidWindow_def M K w).mp hw
  have hK1 : 1 ≤ K := hw'.1
  have hr' : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hr
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ Y k ω - processMean μ Y
  have hYc_mix : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun k ω ↦ toComplexVec (Yc k ω)
  have hZ_mix : IsDiscreteLMixing μ ℱ 𝒢 Z := isDiscreteLMixing_toComplexVec hYc_mix
  have hw_le1 : ∀ k ∈ Finset.range M, ‖w k s‖ ≤ 1 := fun k hk ↦ by
    have hsq : ‖w k s‖ ^ 2 ≤ ∑ j ∈ Finset.range M, ‖w j s‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖w j s‖ ^ 2) (fun j _ ↦ sq_nonneg _) hk
    rw [hw'.2.2 s] at hsq
    nlinarith [norm_nonneg (w k s)]
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK1
  have hlK : M - 1 < l * K :=
    (Nat.lt_mul_div_succ (M - 1) hK_pos).trans_le
      ((Nat.mul_le_mul_left K hl).trans_eq (Nat.mul_comm K l))
  have hrhs_nn : 0 ≤ ∑ k ∈ Finset.range M, mixingCoeff μ 𝒢 Y r (l * K + k - (M - 1)) :=
    Finset.sum_nonneg fun k _ ↦ mixingCoeff_nonneg μ 𝒢 Y r _
  refine mixingCoeff_le_of_bound hrhs_nn (fun i hli ↦ ?_) (fun i _ ↦ ?_)
  · have hsum_eq : (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) =
        fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω :=
      funext fun ω ↦ centeredSegmentFourier_eq_sum μ M K w Y i s ω
    have hint_k : ∀ k ∈ Finset.range M, Integrable (fun ω ↦ w k s • Z (i * K + k) ω) μ :=
      fun k _ ↦ (hZ_mix.integrable (i * K + k)).smul (w k s)
    have hce_sum : (μ[fun ω ↦ centeredSegmentFourier μ M K w Y i s ω |
        segmentFuture 𝒢 M K (i - l)]) =ᵐ[μ]
        fun ω ↦ ∑ k ∈ Finset.range M,
          w k s • (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω := by
      rw [hsum_eq]
      have h1 := condExp_finset_sum (m := segmentFuture 𝒢 M K (i - l)) (Finset.range M) hint_k
      have h2 : ∀ k ∈ Finset.range M,
          (μ[fun ω ↦ w k s • Z (i * K + k) ω | segmentFuture 𝒢 M K (i - l)]) =ᵐ[μ]
          fun ω ↦ w k s • (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω := fun k _ ↦
        condExp_smul (w k s) (Z (i * K + k)) (segmentFuture 𝒢 M K (i - l))
      have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range M,
          (μ[fun ω' ↦ w k s • Z (i * K + k) ω' | segmentFuture 𝒢 M K (i - l)]) ω =
          w k s • (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr h2
      refine h1.trans ?_
      filter_upwards [hall] with ω hω
      exact Finset.sum_congr rfl fun k hk ↦ hω k hk
    have hae_diff : (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω -
        (μ[fun ω' ↦ centeredSegmentFourier μ M K w Y i s ω' |
          segmentFuture 𝒢 M K (i - l)]) ω) =ᵐ[μ]
        fun ω ↦ ∑ k ∈ Finset.range M,
          w k s • (Z (i * K + k) ω - (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω) := by
      filter_upwards [hce_sum] with ω hω
      rw [hω, centeredSegmentFourier_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [eLpNorm_congr_ae hae_diff]
    have htri : eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M,
        w k s • (Z (i * K + k) ω -
          (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ ≤
        ∑ k ∈ Finset.range M, eLpNorm (fun ω ↦ w k s • (Z (i * K + k) ω -
          (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ := by
      have hfn : (fun ω ↦ ∑ k ∈ Finset.range M,
          w k s • (Z (i * K + k) ω -
            (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) =
          ∑ k ∈ Finset.range M, fun ω ↦ w k s • (Z (i * K + k) ω -
            (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω) := by
        ext ω; simp
      rw [hfn]
      exact eLpNorm_sum_le (μ := μ) (m := mΩ) (s := Finset.range M) hr'
    have hsum_ne : (∑ k ∈ Finset.range M,
        eLpNorm (fun ω ↦ w k s • (Z (i * K + k) ω -
          (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun k _ ↦
        (((hZ_mix.memLp hr (i * K + k)).sub
          ((hZ_mix.memLp hr (i * K + k)).condExp hr')).const_smul (w k s)).eLpNorm_ne_top
    calc (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M,
            w k s • (Z (i * K + k) ω -
              (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ).toReal
        ≤ (∑ k ∈ Finset.range M,
            eLpNorm (fun ω ↦ w k s • (Z (i * K + k) ω -
              (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ).toReal :=
          ENNReal.toReal_mono hsum_ne htri
      _ = ∑ k ∈ Finset.range M,
            (eLpNorm (fun ω ↦ w k s • (Z (i * K + k) ω -
              (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ).toReal :=
          ENNReal.toReal_sum fun k _ ↦
            (((hZ_mix.memLp hr (i * K + k)).sub
              ((hZ_mix.memLp hr (i * K + k)).condExp hr')).const_smul (w k s)).eLpNorm_ne_top
      _ ≤ ∑ k ∈ Finset.range M, mixingCoeff μ 𝒢 Y r (l * K + k - (M - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hsmul_norm : (eLpNorm (fun ω ↦ w k s •
              (Z (i * K + k) ω - (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ).toReal =
              ‖w k s‖ * (eLpNorm (fun ω ↦
                Z (i * K + k) ω -
                  (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω) r μ).toReal := by
            change (eLpNorm (w k s • fun ω ↦
                Z (i * K + k) ω -
                  (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω) r μ).toReal = _
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
              ENNReal.toReal_ofReal (norm_nonneg _)]
          have hidx_eq : (i - l) * K + M - 1 = (i * K + k) - (l * K + k - (M - 1)) := by
            have : l * K ≤ i * K := Nat.mul_le_mul_right K hli
            have : (i - l) * K = i * K - l * K := Nat.sub_mul i l K
            omega
          have hlag_le : l * K + k - (M - 1) ≤ i * K + k := by
            have : l * K ≤ i * K := Nat.mul_le_mul_right K hli
            omega
          have hcoeff_k : (eLpNorm (fun ω ↦
              Z (i * K + k) ω - (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω) r μ).toReal ≤
              mixingCoeff μ 𝒢 Y r (l * K + k - (M - 1)) := by
            rw [segmentFuture_def, hidx_eq]
            have h1 := hZ_mix.eLpNorm_sub_condExp_le_mixingCoeff hr hlag_le
            rwa [mixingCoeff_toComplexVec hYc_mix hr,
              mixingCoeff_sub_const hY (processMean μ Y)] at h1
          calc (eLpNorm (fun ω ↦ w k s •
                  (Z (i * K + k) ω -
                    (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω)) r μ).toReal
              = ‖w k s‖ * (eLpNorm (fun ω ↦
                  Z (i * K + k) ω -
                    (μ[Z (i * K + k) | segmentFuture 𝒢 M K (i - l)]) ω) r μ).toReal :=
                hsmul_norm
            _ ≤ 1 * mixingCoeff μ 𝒢 Y r (l * K + k - (M - 1)) :=
                mul_le_mul (hw_le1 k hk) hcoeff_k ENNReal.toReal_nonneg zero_le_one
            _ = mixingCoeff μ 𝒢 Y r (l * K + k - (M - 1)) := one_mul _
  · have hsum_eq : (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) =
        fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω :=
      funext fun ω ↦ centeredSegmentFourier_eq_sum μ M K w Y i s ω
    have hmem : MemLp (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) r μ := by
      rw [hsum_eq]
      exact memLp_finsetSum (Finset.range M) fun k _ ↦
        (hZ_mix.memLp hr (i * K + k)).const_smul (w k s)
    exact (hmem.sub (hmem.condExp hr')).eLpNorm_ne_top

/-- $L$-mixing property and $\Gamma_{d,2q}(\tilde{\mathbf{y}}(s)) \le c_{2,q}$ from Lemma 1
(`lem:L-mixing_constant_collection`). -/
theorem isDiscreteLMixing_and_mixingSum_centeredSegmentFourier_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q) (s : ℝ) :
    IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K)
      (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) ∧
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC2 μ 𝒢 Y M K q := by
  have hw' := (isValidWindow_def M K w).mp hw
  have hK1 : 1 ≤ K := hw'.1
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ Y k ω - processMean μ Y
  have hYc_mix : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun k ω ↦ toComplexVec (Yc k ω)
  have hZ_mix : IsDiscreteLMixing μ ℱ 𝒢 Z := isDiscreteLMixing_toComplexVec hYc_mix
  let Ytilde : ℕ → Ω → EuclideanSpace ℂ (Fin n) :=
    fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω
  have hYtilde_sum : ∀ i ω, Ytilde i ω = ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω :=
    fun i ω ↦ centeredSegmentFourier_eq_sum μ M K w Y i s ω
  have hM_le : momentBound μ Ytilde (2 * q) ≤ constC1 μ 𝒢 Y q :=
    momentBound_centeredSegmentFourier_le hY hstat hw hq s
  have hmeas : ∀ i : ℕ, StronglyMeasurable[segmentPast ℱ M K i] (Ytilde i) := fun i ↦ by
    have heq : Ytilde i = fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω :=
      funext (hYtilde_sum i)
    rw [heq, segmentPast_def]
    refine Finset.stronglyMeasurable_fun_sum (Finset.range M) fun k hk ↦ ?_
    have hk_le : i * K + k ≤ i * K + M - 1 := by
      have : k < M := Finset.mem_range.mp hk
      omega
    exact ((hZ_mix.stronglyMeasurable (i * K + k)).mono
      (hZ_mix.pastFuture.mono_past hk_le)).const_smul (w k s)
  have hmem_all : ∀ (r : ℝ≥0) (hr : 1 ≤ r) (i : ℕ), MemLp (Ytilde i) r μ := fun r hr i ↦ by
    have heq : Ytilde i = fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω :=
      funext (hYtilde_sum i)
    rw [heq]
    exact memLp_finsetSum (Finset.range M) fun k _ ↦
      (hZ_mix.memLp hr (i * K + k)).const_smul (w k s)
  have hmom_all : ∀ (r : ℝ≥0) (hr : 1 ≤ r), ⨆ i : ℕ, eLpNorm (Ytilde i) r μ < ⊤ := by
    intro r hr
    let B : ℝ≥0∞ := ∑ k ∈ Finset.range M, ⨆ j : ℕ, eLpNorm (Z j) r μ
    have hB_lt : B < ⊤ := ENNReal.sum_lt_top.mpr fun k _ ↦ hZ_mix.moment_lt_top hr
    refine (iSup_le fun i ↦ ?_).trans_lt hB_lt
    have heq : Ytilde i = fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω :=
      funext (hYtilde_sum i)
    rw [heq]
    have hr' : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hr
    have htri : eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω) r μ ≤
        ∑ k ∈ Finset.range M, eLpNorm (fun ω ↦ w k s • Z (i * K + k) ω) r μ := by
      have hfn : (fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω) =
          ∑ k ∈ Finset.range M, fun ω ↦ w k s • Z (i * K + k) ω := by
        ext ω; simp
      rw [hfn]
      exact eLpNorm_sum_le (μ := μ) (m := mΩ) (s := Finset.range M) hr'
    refine htri.trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hw1 : ‖w k s‖ ≤ 1 := by
      have hsq : ‖w k s‖ ^ 2 ≤ ∑ j ∈ Finset.range M, ‖w j s‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖w j s‖ ^ 2) (fun j _ ↦ sq_nonneg _) hk
      rw [hw'.2.2 s] at hsq
      nlinarith [norm_nonneg (w k s)]
    change eLpNorm (w k s • Z (i * K + k)) r μ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm]
    calc ENNReal.ofReal ‖w k s‖ * eLpNorm (Z (i * K + k)) r μ
        ≤ 1 * (⨆ j : ℕ, eLpNorm (Z j) r μ) :=
          mul_le_mul' (ENNReal.ofReal_le_one.mpr hw1)
            (le_iSup (fun j ↦ eLpNorm (Z j) r μ) (i * K + k))
      _ = ⨆ j : ℕ, eLpNorm (Z j) r μ := one_mul _
  let L0 : ℕ := (M - 1) / K
  have hYtilde_mix : IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) Ytilde := by
    rw [isDiscreteLMixing_def]
    refine ⟨isDiscretePastFuturePair_segment hY.pastFuture M K, hmeas, hmom_all, fun r hr ↦ ?_⟩
    let a : ℕ → ℝ≥0∞ := fun l ↦ ⨆ i : ℕ, ⨆ (_ : l ≤ i),
      eLpNorm (fun ω ↦ Ytilde i ω - (μ[Ytilde i | segmentFuture 𝒢 M K (i - l)]) ω) r μ
    have ha_ne : ∀ l : ℕ, a l ≠ ⊤ := fun l ↦ by
      let B0 : ℝ≥0∞ := 2 * (⨆ i : ℕ, eLpNorm (Ytilde i) r μ)
      have hB0 : B0 < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hmom_all r hr)
      refine ((iSup₂_le fun i _ ↦ ?_).trans_lt hB0).ne
      exact (eLpNorm_sub_condExp_le_two_mul (μ := μ)
        (m := segmentFuture 𝒢 M K (i - l)) hr).trans
        (mul_le_mul' le_rfl (le_iSup (fun j ↦ eLpNorm (Ytilde j) r μ) i))
    have ha_eq_coeff : ∀ l : ℕ, (a l).toReal = mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde r l :=
      fun l ↦ (mixingCoeff_def μ (segmentFuture 𝒢 M K) Ytilde r l).symm
    have ha_tail_bound : ∀ N : ℕ,
        ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + N), (a l).toReal ≤
        ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y r := fun N ↦ by
      simp_rw [ha_eq_coeff]
      calc ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + N),
              mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde r l
          ≤ ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + N),
              ∑ k ∈ Finset.range M, mixingCoeff μ 𝒢 Y r (l * K + k - (M - 1)) :=
            Finset.sum_le_sum fun l hl ↦
              mixingCoeff_centeredSegmentFourier_tail_le hY hw hr s (Finset.mem_Icc.mp hl).1
        _ ≤ ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y r := by
            rw [mixingSum_def]
            exact sum_Icc_range_mixingCoeff_le (mixingCoeff_nonneg μ 𝒢 Y r)
              (hY.summable_mixingCoeff hr) hK1 N
    have hsum_real : Summable (fun l ↦ (a l).toReal) := by
      refine summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg)
        (c := (∑ l ∈ Finset.range (L0 + 1), (a l).toReal) +
          ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y r) fun N ↦ ?_
      by_cases hN : N ≤ L0 + 1
      · calc ∑ l ∈ Finset.range N, (a l).toReal
            ≤ ∑ l ∈ Finset.range (L0 + 1), (a l).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
                (fun _ _ _ ↦ ENNReal.toReal_nonneg)
          _ ≤ (∑ l ∈ Finset.range (L0 + 1), (a l).toReal) +
              ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y r :=
            le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mixingSum_nonneg μ 𝒢 Y r))
      · push Not at hN
        have hsplit : Finset.range N =
            Finset.range (L0 + 1) ∪ Finset.Icc (L0 + 1) (L0 + 1 + (N - (L0 + 2))) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.range (L0 + 1))
            (Finset.Icc (L0 + 1) (L0 + 1 + (N - (L0 + 2)))) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
        rw [hsplit, Finset.sum_union hdisj]
        exact add_le_add_right (ha_tail_bound _) _
    let b : ℕ → ℝ≥0 := fun l ↦ (a l).toNNReal
    have hb_sum : Summable b := NNReal.summable_coe.mp hsum_real
    have htop : (∑' l : ℕ, (b l : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mpr hb_sum
    have heq_a : (fun l : ℕ ↦ (b l : ℝ≥0∞)) = a :=
      funext fun l ↦ ENNReal.coe_toNNReal (ha_ne l)
    rw [heq_a] at htop
    exact lt_top_iff_ne_top.mpr htop
  refine ⟨hYtilde_mix, ?_⟩
  have hhead_coeff : ∀ l : ℕ,
      mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l ≤
      2 * momentBound μ Ytilde (2 * q) := fun l ↦ by
    have h2q' : (1 : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2q
    refine mixingCoeff_le_of_bound
      (mul_nonneg (by norm_num) (momentBound_nonneg μ Ytilde _))
      (fun i _ ↦ ?_) (fun i _ ↦ ((hmem_all _ h2q i).sub
        ((hmem_all _ h2q i).condExp h2q')).eLpNorm_ne_top)
    have h1 := eLpNorm_sub_condExp_le_two_mul (μ := μ)
      (m := segmentFuture 𝒢 M K (i - l)) (f := Ytilde i) h2q
    have hne : 2 * eLpNorm (Ytilde i) (2 * q) μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hmem_all _ h2q i).eLpNorm_ne_top
    have h2 : (eLpNorm (fun ω ↦ Ytilde i ω -
        (μ[Ytilde i | segmentFuture 𝒢 M K (i - l)]) ω) (2 * q) μ).toReal ≤
        2 * (eLpNorm (Ytilde i) (2 * q) μ).toReal :=
      (ENNReal.toReal_mono hne h1).trans_eq (by simp)
    have h3 : (eLpNorm (Ytilde i) (2 * q) μ).toReal ≤
        momentBound μ Ytilde (2 * q) := by
      rw [momentBound_def]
      exact ENNReal.toReal_mono (hmom_all _ h2q).ne
        (le_iSup (fun j ↦ eLpNorm (Ytilde j) (2 * q) μ) i)
    calc (eLpNorm (fun ω ↦ Ytilde i ω -
            (μ[Ytilde i | segmentFuture 𝒢 M K (i - l)]) ω) (2 * q) μ).toReal
        ≤ 2 * (eLpNorm (Ytilde i) (2 * q) μ).toReal := h2
      _ ≤ 2 * momentBound μ Ytilde (2 * q) := by linarith
  have htsum_split : mixingSum μ (segmentFuture 𝒢 M K) Ytilde (2 * q) =
      (∑ l ∈ Finset.range (L0 + 1),
        mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l) +
      (∑' l : ℕ, mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) (l + (L0 + 1))) := by
    rw [mixingSum_def]
    exact ((hYtilde_mix.summable_mixingCoeff h2q).sum_add_tsum_nat_add (L0 + 1)).symm
  have hhead_sum : ∑ l ∈ Finset.range (L0 + 1),
      mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l ≤
      2 * ((L0 + 1 : ℕ) : ℝ) * constC1 μ 𝒢 Y q := by
    calc ∑ l ∈ Finset.range (L0 + 1),
            mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l
        ≤ ∑ _l ∈ Finset.range (L0 + 1), 2 * momentBound μ Ytilde (2 * q) :=
          Finset.sum_le_sum fun l _ ↦ hhead_coeff l
      _ = ((L0 + 1 : ℕ) : ℝ) * (2 * momentBound μ Ytilde (2 * q)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((L0 + 1 : ℕ) : ℝ) * (2 * constC1 μ 𝒢 Y q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (by norm_num))
            (Nat.cast_nonneg _)
      _ = 2 * ((L0 + 1 : ℕ) : ℝ) * constC1 μ 𝒢 Y q := by ring
  have htail_sum : (∑' l : ℕ,
      mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) (l + (L0 + 1))) ≤
      ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y (2 * q) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ mixingCoeff_nonneg _ _ _ _ _) fun N ↦ ?_
    by_cases hN : N = 0
    · subst hN
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg (L0 + 1)) (mixingSum_nonneg μ 𝒢 Y _)
    · have hshift_eq : ∑ l ∈ Finset.range N,
          mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) (l + (L0 + 1)) =
          ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + (N - 1)),
            mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l := by
        refine Finset.sum_bij (fun l _ ↦ l + (L0 + 1)) (fun l hl ↦ ?_)
          (fun a _ b _ hab ↦ by omega) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_range] at hl
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · simp only [Finset.mem_Icc] at hb
          exact ⟨b - (L0 + 1), Finset.mem_range.mpr (by omega), by omega⟩
      rw [hshift_eq]
      calc ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + (N - 1)),
              mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l
          ≤ ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + (N - 1)),
              ∑ k ∈ Finset.range M, mixingCoeff μ 𝒢 Y (2 * q) (l * K + k - (M - 1)) :=
            Finset.sum_le_sum fun l hl ↦
              mixingCoeff_centeredSegmentFourier_tail_le hY hw h2q s (Finset.mem_Icc.mp hl).1
        _ ≤ ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y (2 * q) := by
            rw [mixingSum_def]
            exact sum_Icc_range_mixingCoeff_le (mixingCoeff_nonneg μ 𝒢 Y _)
              (hY.summable_mixingCoeff h2q) hK1 (N - 1)
  change mixingSum μ (segmentFuture 𝒢 M K) Ytilde (2 * q) ≤ constC2 μ 𝒢 Y M K q
  rw [htsum_split, constC2_def]
  have hL0_cast : (((M - 1) / K : ℕ) + 1 : ℝ) = ((L0 + 1 : ℕ) : ℝ) := by
    dsimp only [L0]; push_cast; rfl
  rw [hL0_cast]
  linarith

end Lemma1Complete

end Papers.arxiv_2504_00217
