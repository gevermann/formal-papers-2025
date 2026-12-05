module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13908.GelfandConvolution

import PaperLib.RepresentationTheory.PositiveDefinite.Basic

/-!
# Counterexample to Pointwise Positive-Definite `L²` Convolution Roots (`Errata #5`)

This module formalizes the counterexample (`Errata #5`, `main.tex:770-772`) showing that Theorem 21
cannot produce a **pointwise** positive definite (`Group.IsPositiveType` / `IsRealPositiveDefinite`)
convolution square root `g ∈ L²(G)`:

* `harmonicCirclePD`, `harmonicCirclePD_mem_P_GK`: on the compact Gelfand pair
  `(Multiplicative (AddCircle 1), ⊥)`, the continuous positive definite function
  `f(x) = ∑_{k ≥ 1} k^{-2} Re(e^{2πi k x})` belongs to `P_GK`.
* `nonvacuous_theorem21_pointwise_counterexample`: non-vacuity of the hypotheses of Theorem 21 on
  `(Multiplicative (AddCircle 1), ⊥)`.
* `not_exists_isPositiveType_L2_conv_root`: `harmonicCirclePD` admits **no** pointwise positive
  definite `g ∈ L²` with `groupConv g g = harmonicCirclePD`, because any `Group.IsPositiveType`
  function `g` satisfies `‖g x‖ ≤ Re(g 1)` everywhere and has real nonnegative Fourier coefficients
  `c_k = 1 / (√2 k)`, whose Fejér partial sums diverge logarithmically.
-/

public section

noncomputable section

open AddCircle Filter InnerProductSpace
open MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ComplexOrder ENNReal InnerProductSpace

namespace Papers.arxiv_2511_13908

section PointwiseRootCounterexample

local instance instFactZeroLtOneConvRoot : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev CircleMultGroup : Type := Multiplicative (AddCircle (1 : ℝ))

private lemma summable_inv_sq_succ : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ := by
  have htele : ∀ N : ℕ, (∑ k ∈ Finset.range N, (((k + 1 : ℝ) ^ 2)⁻¹)) ≤ 2 := fun N ↦ by
    rcases N with _ | M
    · simp
    · rw [Finset.sum_range_succ']
      norm_num
      have hle : ∀ k ∈ Finset.range M,
          ((k + 1 + 1 : ℝ) ^ 2)⁻¹ ≤ (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ := fun k _ ↦ by
        have hk1 : (0 : ℝ) < k + 1 := by positivity
        have hk2 : (0 : ℝ) < k + 2 := by positivity
        have hdiff : (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ = ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ := by
          field_simp; ring
        rw [hdiff, show (k + 1 + 1 : ℝ) = k + 2 by ring, sq]
        exact inv_anti₀ (mul_pos hk1 hk2) (by nlinarith)
      have hsum_sub : (∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹)) =
          1 - (M + 1 : ℝ)⁻¹ := by
        clear hle
        induction M with
        | zero => simp
        | succ M' ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      have hinv_nn : (0 : ℝ) ≤ (M + 1 : ℝ)⁻¹ := by positivity
      linarith [Finset.sum_le_sum hle]
  exact summable_of_sum_range_le (fun _ ↦ by positivity) htele

private lemma harmonic_partial_sum_ge_half (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), ((k + 1 : ℝ)⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have htail : (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ m), ((2 ^ m + j + 1 : ℝ)⁻¹) := by
      have hterm : ∀ j ∈ Finset.range (2 ^ m),
          ((2 * (2 ^ m : ℝ))⁻¹) ≤ ((2 ^ m + j + 1 : ℝ)⁻¹) := fun j hj ↦ by
        have hj_le : (j : ℝ) + 1 ≤ ((2 ^ m : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        push_cast at hj_le
        have hpos : (0 : ℝ) < 2 ^ m + j + 1 := by positivity
        exact inv_anti₀ hpos (by linarith)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
      have hp : (2 ^ m : ℝ) ≠ 0 := by positivity
      have heq : (2 ^ m : ℝ) * (2 * (2 ^ m : ℝ))⁻¹ = 1 / 2 := by field_simp
      linarith
    push_cast; linarith

private def harmonicBochnerFamily (n : ℤ) :
    EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim) :=
  if n = 0 then 0
  else ((1 / (2 * (n.natAbs : ℝ) ^ 2) : ℝ) : ℂ) •
    ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim))

private lemma trace_harmonicBochnerFamily (n : ℤ) :
    ((fourierIrrepModel (1 : ℝ) n).dim : ℝ) *
      (LinearMap.trace ℂ _ (harmonicBochnerFamily n).toLinearMap).re =
    if n = 0 then 0 else 1 / (2 * (n.natAbs : ℝ) ^ 2) := by
  have hd1 : ((fourierIrrepModel (1 : ℝ) n).dim : ℝ) = 1 := by simp [fourierIrrepModel_dim]
  have hcard :
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim)) = 1 := by
    rw [finrank_euclideanSpace_fin, fourierIrrepModel_dim]
  rw [hd1, one_mul]
  dsimp only [harmonicBochnerFamily]
  split_ifs with hn
  · simp
  · rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.map_smul, LinearMap.trace_id, hcard, Nat.cast_one, smul_eq_mul,
      mul_one, Complex.ofReal_re]

private lemma isBochnerPositiveFamily_harmonicBochnerFamily :
    IsBochnerPositiveFamily (fourierIrrepModel (1 : ℝ)) harmonicBochnerFamily := by
  rw [TauCeti.isBochnerPositiveFamily_iff]
  refine ⟨fun n ↦ ?_, ?_⟩
  · dsimp only [harmonicBochnerFamily]
    split_ifs with hn
    · exact ContinuousLinearMap.isPositive_zero
    · refine (ContinuousLinearMap.isPositive_iff_complex _).mpr fun v ↦ ?_
      have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, Complex.conj_ofReal,
        hvv, ← Complex.ofReal_mul]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      exact ⟨trivial, by positivity⟩
  · simp_rw [trace_harmonicBochnerFamily]
    have hnat : Summable fun k : ℕ ↦
        if (k : ℤ) = 0 then (0 : ℝ) else 1 / (2 * ((k : ℤ).natAbs : ℝ) ^ 2) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_inv_sq_succ.mul_left (1 / 2)).congr fun k ↦ by
        have hk0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have habs : (((k + 1 : ℕ) : ℤ).natAbs : ℝ) = (k : ℝ) + 1 := by
          exact_mod_cast Int.natAbs_natCast (k + 1)
        simp only [hk0, ↓reduceIte]
        rw [habs]; field_simp
    refine Summable.of_nat_of_neg hnat ?_
    rw [← summable_nat_add_iff 1]
    exact (summable_inv_sq_succ.mul_left (1 / 2)).congr fun k ↦ by
      have hk0 : -(((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      have habs : ((-(((k + 1 : ℕ) : ℤ))).natAbs : ℝ) = (k : ℝ) + 1 := by
        have h1 : (-(((k + 1 : ℕ) : ℤ))).natAbs = k + 1 := by omega
        exact_mod_cast h1
      simp only [hk0, ↓reduceIte]
      rw [habs]; field_simp

/-- Continuous positive definite function `f(x) = ∑_{k ≥ 1} k^{-2} Re(e^{2πi k x})` on
`Multiplicative (AddCircle 1)` (`Errata #5`). -/
def harmonicCirclePD (x : Multiplicative (AddCircle (1 : ℝ))) : ℝ :=
  (bochnerSynthesis (fourierIrrepModel (1 : ℝ)) harmonicBochnerFamily x).re

private lemma coe_harmonicCirclePD_eq_bochnerSynthesis :
    (fun x : CircleMultGroup ↦ (harmonicCirclePD x : ℂ)) =
      bochnerSynthesis (fourierIrrepModel (1 : ℝ)) harmonicBochnerFamily := by
  let F := bochnerSynthesis (fourierIrrepModel (1 : ℝ)) harmonicBochnerFamily
  have hB := isBochnerPositiveFamily_harmonicBochnerFamily
  have hB_pair := TauCeti.isBochnerPositiveFamily_iff.mp hB
  have him0 : ∀ x : CircleMultGroup, (F x).im = 0 := fun x ↦ by
    have hval := bochnerSynthesis_apply hB x
    have hterm_eq (n : ℤ) :
        ((fourierIrrepModel (1 : ℝ) n).dim : ℂ) *
          LinearMap.trace ℂ _
            ((fourierIrrepModel (1 : ℝ) n).rep x ∘L harmonicBochnerFamily n).toLinearMap =
        ((if n = 0 then (0 : ℝ) else 1 / (2 * (n.natAbs : ℝ) ^ 2)) : ℂ) *
          fourier n (Multiplicative.toAdd x) := by
      by_cases hn : n = 0
      · simp [harmonicBochnerFamily, hn]
      · have hbas := LinearMap.trace_eq_sum_inner
          ((fourierIrrepModel (1 : ℝ) n).rep x ∘L harmonicBochnerFamily n).toLinearMap
          (fourierIrrepModel (1 : ℝ) n).basis
        have hd1 : ((fourierIrrepModel (1 : ℝ) n).dim : ℂ) = 1 := by simp [fourierIrrepModel_dim]
        rw [hd1, one_mul, hbas]
        let i0 : Fin (fourierIrrepModel (1 : ℝ) n).dim :=
          ⟨0, by simp [fourierIrrepModel_dim]⟩
        have huniv : (Finset.univ : Finset (Fin (fourierIrrepModel (1 : ℝ) n).dim)) = {i0} := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have hj_lt : j.1 < 1 := j.2.trans_eq (fourierIrrepModel_dim (1 : ℝ) n)
          ext; dsimp only [i0]; omega
        rw [huniv, Finset.sum_singleton]
        dsimp only [harmonicBochnerFamily]
        simp only [hn, ↓reduceIte]
        change ⟪(fourierIrrepModel (1 : ℝ) n).basis i0,
          (fourierIrrepModel (1 : ℝ) n).rep x
            (((1 / (2 * (n.natAbs : ℝ) ^ 2) : ℝ) : ℂ) •
              (fourierIrrepModel (1 : ℝ) n).basis i0)⟫_ℂ = _
        rw [map_smul, fourierIrrepModel_rep_apply, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, (fourierIrrepModel (1 : ℝ) n).basis.orthonormal.1 i0]
        simp only [RCLike.ofReal_one, one_pow, mul_one]
        push_cast; ring
    have hsum_r : Summable fun n : ℤ ↦
        if n = 0 then (0 : ℝ) else 1 / (2 * (n.natAbs : ℝ) ^ 2) := by
      simpa only [trace_harmonicBochnerFamily] using hB_pair.2
    have hsum_c : Summable fun n : ℤ ↦
        ((if n = 0 then (0 : ℝ) else 1 / (2 * (n.natAbs : ℝ) ^ 2)) : ℂ) *
          fourier n (Multiplicative.toAdd x) := by
      refine Summable.of_norm_bounded hsum_r fun n ↦ ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
        have hc_eq : (1 / (2 * (((n.natAbs : ℝ) : ℂ)) ^ 2) : ℂ) =
            ((1 / (2 * (n.natAbs : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hconj : Complex.conjCLE.toContinuousLinearMap (F x) = F x := by
      rw [hval]
      simp_rw [hterm_eq]
      rw [(Complex.conjCLE.toContinuousLinearMap).map_tsum hsum_c,
        ← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n = 0
      · simp [hn]
      · have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
        simp only [Equiv.neg_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
          hn, hneg, ↓reduceIte, Int.natAbs_neg]
        rw [map_mul, ← fourier_neg, neg_neg]
        congr 1
        have hc_eq : (1 / (2 * (((n.natAbs : ℝ) : ℂ)) ^ 2) : ℂ) =
            ((1 / (2 * (n.natAbs : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [hc_eq, Complex.conj_ofReal]
    have him := congrArg Complex.im hconj
    dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at him
    rw [Complex.conj_im] at him
    linarith
  ext x
  apply Complex.ext
  · rfl
  · exact (him0 x).symm

/-- `harmonicCirclePD` belongs to `P_GK (Multiplicative (AddCircle 1)) ⊥`. -/
theorem harmonicCirclePD_mem_P_GK :
    harmonicCirclePD ∈ P_GK (Multiplicative (AddCircle (1 : ℝ))) ⊥ := by
  rw [mem_P_GK_iff]
  refine ⟨Complex.continuous_re.comp (bochnerSynthesis _ _).continuous, ?_,
    TauCeti.isBiInvariant_bot _⟩
  rw [isRealPositiveDefinite_iff, coe_harmonicCirclePD_eq_bochnerSynthesis]
  exact isPositiveType_bochnerSynthesis isBochnerPositiveFamily_harmonicBochnerFamily

/-- Iterated Haar expectation on `(Multiplicative (AddCircle 1))^M` used to extract Fourier
nonnegativity of measurable positive-type functions without continuity hypotheses. -/
private def iterCircleInt : (m : ℕ) → ((Fin m → CircleMultGroup) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | m + 1, F =>
      ∫ head : CircleMultGroup,
        iterCircleInt m (fun tail ↦ F (Fin.cons head tail)) ∂haarProb CircleMultGroup

private lemma iterCircleInt_re_nonneg :
    ∀ (m : ℕ) (F : (Fin m → CircleMultGroup) → ℂ),
      (∀ x, 0 ≤ (F x).re) → 0 ≤ (iterCircleInt m F).re
  | 0, F, hF => hF Fin.elim0
  | m + 1, F, hF => by
      dsimp only [iterCircleInt]
      by_cases hint : Integrable
          (fun head : CircleMultGroup ↦ iterCircleInt m (fun tail ↦ F (Fin.cons head tail)))
          (haarProb CircleMultGroup)
      · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
        exact integral_nonneg fun head ↦
          iterCircleInt_re_nonneg m _ fun tail ↦ hF (Fin.cons head tail)
      · rw [integral_undef hint, Complex.zero_re]

private lemma iterCircleInt_im_eq_zero :
    ∀ (m : ℕ) (F : (Fin m → CircleMultGroup) → ℂ),
      (∀ x, (F x).im = 0) → (iterCircleInt m F).im = 0
  | 0, F, hF => hF Fin.elim0
  | m + 1, F, hF => by
      dsimp only [iterCircleInt]
      by_cases hint : Integrable
          (fun head : CircleMultGroup ↦ iterCircleInt m (fun tail ↦ F (Fin.cons head tail)))
          (haarProb CircleMultGroup)
      · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
        exact integral_eq_zero_of_ae (.of_forall fun head ↦
          iterCircleInt_im_eq_zero m _ fun tail ↦ hF (Fin.cons head tail))
      · rw [integral_undef hint, Complex.zero_im]

private lemma iterCircleInt_const :
    ∀ (m : ℕ) (c : ℂ), iterCircleInt m (fun _ ↦ c) = c
  | 0, c => rfl
  | m + 1, c => by
      dsimp only [iterCircleInt]
      simp_rw [iterCircleInt_const m c]
      rw [integral_const, probReal_univ, one_smul]

private lemma fourier_coeff_nonneg_of_isPositiveType {g : CircleMultGroup → ℂ}
    (hg_pd : Group.IsPositiveType g) (hg_int : Integrable g (haarProb CircleMultGroup)) (n : ℤ) :
    (∫ x : CircleMultGroup, g x * star (fourier n (Multiplicative.toAdd x))
      ∂haarProb CircleMultGroup).im = 0 ∧
    0 ≤ (∫ x : CircleMultGroup, g x * star (fourier n (Multiplicative.toAdd x))
      ∂haarProb CircleMultGroup).re := by
  let χ : CircleMultGroup →* ℂ := (Units.coeHom ℂ).comp (TauCeti.fourierChar (1 : ℝ) n)
  have hχ_eq (x : CircleMultGroup) : χ x = fourier n (Multiplicative.toAdd x) :=
    TauCeti.coe_fourierChar (1 : ℝ) n x
  have hχ_cont : Continuous χ := by
    have hχ_fn : (χ : CircleMultGroup → ℂ) = fun x ↦ fourier n (Multiplicative.toAdd x) :=
      funext hχ_eq
    rw [hχ_fn]; exact (fourier n).continuous.comp continuous_id
  have hχ_norm (x : CircleMultGroup) : ‖χ x‖ = 1 := by
    rw [hχ_eq, fourier_apply, Circle.norm_coe]
  have hχ_star_mul (x : CircleMultGroup) : star (χ x) * χ x = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hχ_norm, one_pow, Complex.ofReal_one]
  have hχ_inv (x : CircleMultGroup) : χ x⁻¹ = star (χ x) := by
    have hne : χ x ≠ 0 := fun h0 ↦ by have := hχ_norm x; simp [h0] at this
    refine mul_right_cancel₀ hne ?_
    rw [← map_mul, inv_mul_cancel, map_one, hχ_star_mul]
  let c_n : ℂ := ∫ x : CircleMultGroup, g x * star (χ x) ∂haarProb CircleMultGroup
  have hbound (x : CircleMultGroup) : ‖g x‖ ≤ (g 1).re := hg_pd.norm_le_re_one x
  have hconst_tail_right : ∀ (m0 : ℕ) (idx : Fin m0) (a : CircleMultGroup),
      iterCircleInt m0 (fun t : Fin m0 → CircleMultGroup ↦
        star (χ a) * χ (t idx) * g ((t idx)⁻¹ * a)) = c_n := by
    intro m0 idx a
    induction m0 with
    | zero => exact Fin.elim0 idx
    | succ m1 ihm =>
      dsimp only [iterCircleInt]
      refine Fin.cases ?_ (fun idx1 ↦ ?_) idx
      · simp_rw [Fin.cons_zero, iterCircleInt_const]
        have hmp := measurePreserving_inv_mul_haarProb a
        have hcomp_eq := hmp.integral_comp
          ((Homeomorph.inv CircleMultGroup).trans (Homeomorph.mulRight a)).measurableEmbedding
          (fun w : CircleMultGroup ↦ star (χ a) * χ (a * w⁻¹) * g w)
        rw [show (∫ u : CircleMultGroup,
              star (χ a) * χ u * g (u⁻¹ * a) ∂haarProb CircleMultGroup) =
            ∫ w : CircleMultGroup,
              star (χ a) * χ (a * w⁻¹) * g w ∂haarProb CircleMultGroup by
          rw [← hcomp_eq]
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [show a * (u⁻¹ * a)⁻¹ = u by group]]
        have hpull : (fun w : CircleMultGroup ↦ star (χ a) * χ (a * w⁻¹) * g w) =
            fun w : CircleMultGroup ↦ g w * star (χ w) := funext fun w ↦ by
          rw [map_mul, hχ_inv]
          calc star (χ a) * (χ a * star (χ w)) * g w
              = (star (χ a) * χ a) * (g w * star (χ w)) := by ring
            _ = g w * star (χ w) := by rw [hχ_star_mul a, one_mul]
        rw [hpull]
      · simp_rw [Fin.cons_succ, ihm idx1]
        rw [integral_const, probReal_univ, one_smul]
  have hconst_tail_left : ∀ (m0 : ℕ) (idx : Fin m0) (a : CircleMultGroup),
      iterCircleInt m0 (fun t : Fin m0 → CircleMultGroup ↦
        star (χ (t idx)) * χ a * g (a⁻¹ * t idx)) = c_n := by
    intro m0 idx a
    induction m0 with
    | zero => exact Fin.elim0 idx
    | succ m1 ihm =>
      dsimp only [iterCircleInt]
      refine Fin.cases ?_ (fun idx1 ↦ ?_) idx
      · simp_rw [Fin.cons_zero, iterCircleInt_const]
        have hshift := integral_mul_left_eq_self (μ := haarProb CircleMultGroup)
          (fun u : CircleMultGroup ↦ star (χ u) * χ a * g (a⁻¹ * u)) a
        rw [← hshift]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only
        rw [map_mul, star_mul, inv_mul_cancel_left]
        calc (star (χ w) * star (χ a)) * χ a * g w
            = g w * star (χ w) * (star (χ a) * χ a) := by ring
          _ = g w * star (χ w) := by rw [hχ_star_mul a, mul_one]
      · simp_rw [Fin.cons_succ, ihm idx1]
        rw [integral_const, probReal_univ, one_smul]
  have h_offdiag : ∀ (M : ℕ) (p q : Fin M), p ≠ q →
      iterCircleInt M (fun x ↦ star (χ (x p)) * χ (x q) * g ((x q)⁻¹ * x p)) = c_n := by
    intro M
    induction M with
    | zero => intro p; exact Fin.elim0 p
    | succ m ih =>
      intro p q
      dsimp only [iterCircleInt]
      refine Fin.cases ?_ (fun p' ↦ ?_) p <;> refine Fin.cases ?_ (fun q' ↦ ?_) q <;> intro hpq
      · exact (hpq rfl).elim
      · simp_rw [Fin.cons_zero, Fin.cons_succ, hconst_tail_right m q']
        rw [integral_const, probReal_univ, one_smul]
      · simp_rw [Fin.cons_succ, Fin.cons_zero, hconst_tail_left m p']
        rw [integral_const, probReal_univ, one_smul]
      · have hne' : p' ≠ q' := fun h ↦ hpq (congrArg Fin.succ h)
        simp_rw [Fin.cons_succ, ih p' q' hne']
        rw [integral_const, probReal_univ, one_smul]
  have hind_lin : ∀ (k : ℕ) (M : ℕ) (emb : (Fin k → CircleMultGroup) → (Fin M → CircleMultGroup))
      (_hemb : ∀ i : Fin M, (∃ c : CircleMultGroup, ∀ y, emb y i = c) ∨
        (∃ j : Fin k, ∀ y, emb y i = y j)),
      let term := fun (pq : Fin M × Fin M) (y : Fin k → CircleMultGroup) ↦
        star (χ (emb y pq.1)) * χ (emb y pq.2) * g ((emb y pq.2)⁻¹ * emb y pq.1)
      ∀ S : Finset (Fin M × Fin M),
        iterCircleInt k (fun y ↦ ∑ pq ∈ S, term pq y) =
          ∑ pq ∈ S, iterCircleInt k (term pq) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; rfl
    | succ k' ih =>
      intro M emb hemb term S
      let emb_head (head : CircleMultGroup) (tail : Fin k' → CircleMultGroup) :
          Fin M → CircleMultGroup :=
        emb (Fin.cons head tail)
      have hemb_head (head : CircleMultGroup) (i : Fin M) :
          (∃ c : CircleMultGroup, ∀ tail, emb_head head tail i = c) ∨
            (∃ j : Fin k', ∀ tail, emb_head head tail i = tail j) := by
        rcases hemb i with ⟨c, hc⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨c, fun tail ↦ hc _⟩
        · revert hj
          refine Fin.cases (fun hj ↦ ?_) (fun j' hj ↦ ?_) j
          · exact Or.inl ⟨head, fun tail ↦ by dsimp only [emb_head]; rw [hj, Fin.cons_zero]⟩
          · exact Or.inr ⟨j', fun tail ↦ by dsimp only [emb_head]; rw [hj, Fin.cons_succ]⟩
      have hterm_eval : ∀ pq : Fin M × Fin M,
          Integrable (fun h : CircleMultGroup ↦
            iterCircleInt k' (fun tail ↦ term pq (Fin.cons h tail)))
            (haarProb CircleMultGroup) := by
        intro ⟨p, q⟩
        have hp := hemb p
        have hq := hemb q
        have heval_k' :
            (∃ c_val : ℂ, ∀ h,
              iterCircleInt k' (fun tail ↦ term (p, q) (Fin.cons h tail)) = c_val) ∨
            (∃ a : CircleMultGroup, ∀ h,
              iterCircleInt k' (fun tail ↦ term (p, q) (Fin.cons h tail)) =
                star (χ h) * χ a * g (a⁻¹ * h)) ∨
            (∃ a : CircleMultGroup, ∀ h,
              iterCircleInt k' (fun tail ↦ term (p, q) (Fin.cons h tail)) =
                star (χ a) * χ h * g (h⁻¹ * a)) := by
          by_cases hpq : p = q
          · subst hpq
            refine Or.inl ⟨g 1, fun h ↦ ?_⟩
            have h1 : ∀ tail, term (p, p) (Fin.cons h tail) = g 1 := fun tail ↦ by
              dsimp only [term]
              rw [hχ_star_mul, one_mul, inv_mul_cancel]
            simp_rw [h1, iterCircleInt_const]
          · rcases hp with ⟨cp, hcp⟩ | ⟨jp, hjp⟩ <;> rcases hq with ⟨cq, hcq⟩ | ⟨jq, hjq⟩
            · refine Or.inl ⟨star (χ cp) * χ cq * g (cq⁻¹ * cp), fun h ↦ ?_⟩
              have ht : ∀ tail, term (p, q) (Fin.cons h tail) =
                  star (χ cp) * χ cq * g (cq⁻¹ * cp) := fun tail ↦ by
                dsimp only [term]; rw [hcp, hcq]
              simp_rw [ht, iterCircleInt_const]
            · revert hjq
              refine Fin.cases (fun hjq ↦ ?_) (fun jq' hjq ↦ ?_) jq
              · refine Or.inr (Or.inr ⟨cp, fun h ↦ ?_⟩)
                have ht : ∀ tail, term (p, q) (Fin.cons h tail) =
                    star (χ cp) * χ h * g (h⁻¹ * cp) := fun tail ↦ by
                  dsimp only [term]; rw [hcp, hjq, Fin.cons_zero]
                simp_rw [ht, iterCircleInt_const]
              · refine Or.inl ⟨c_n, fun h ↦ ?_⟩
                have ht : (fun tail ↦ term (p, q) (Fin.cons h tail)) =
                    fun tail ↦ star (χ cp) * χ (tail jq') * g ((tail jq')⁻¹ * cp) := by
                  ext tail; dsimp only [term]; rw [hcp, hjq, Fin.cons_succ]
                rw [ht, hconst_tail_right k' jq' cp]
            · revert hjp
              refine Fin.cases (fun hjp ↦ ?_) (fun jp' hjp ↦ ?_) jp
              · refine Or.inr (Or.inl ⟨cq, fun h ↦ ?_⟩)
                have ht : ∀ tail, term (p, q) (Fin.cons h tail) =
                    star (χ h) * χ cq * g (cq⁻¹ * h) := fun tail ↦ by
                  dsimp only [term]; rw [hjp, hcq, Fin.cons_zero]
                simp_rw [ht, iterCircleInt_const]
              · refine Or.inl ⟨c_n, fun h ↦ ?_⟩
                have ht : (fun tail ↦ term (p, q) (Fin.cons h tail)) =
                    fun tail ↦ star (χ (tail jp')) * χ cq * g (cq⁻¹ * tail jp') := by
                  ext tail; dsimp only [term]; rw [hjp, hcq, Fin.cons_succ]
                rw [ht, hconst_tail_left k' jp' cq]
            · by_cases hj_eq : jp = jq
              · refine Or.inl ⟨g 1, fun h ↦ ?_⟩
                have ht : ∀ tail, term (p, q) (Fin.cons h tail) = g 1 := fun tail ↦ by
                  dsimp only [term]
                  rw [hjp, hjq, hj_eq, hχ_star_mul, one_mul, inv_mul_cancel]
                simp_rw [ht, iterCircleInt_const]
              · revert hj_eq hjp hjq
                refine Fin.cases ?_ (fun jp' ↦ ?_) jp <;>
                  refine Fin.cases ?_ (fun jq' ↦ ?_) jq <;> intro hjp hjq hj_eq
                · exact (hj_eq rfl).elim
                · refine Or.inl ⟨c_n, fun h ↦ ?_⟩
                  have ht : (fun tail ↦ term (p, q) (Fin.cons h tail)) =
                      fun tail ↦ star (χ h) * χ (tail jq') * g ((tail jq')⁻¹ * h) := by
                    ext tail; dsimp only [term]; rw [hjp, hjq, Fin.cons_zero, Fin.cons_succ]
                  rw [ht, hconst_tail_right k' jq' h]
                · refine Or.inl ⟨c_n, fun h ↦ ?_⟩
                  have ht : (fun tail ↦ term (p, q) (Fin.cons h tail)) =
                      fun tail ↦ star (χ (tail jp')) * χ h * g (h⁻¹ * tail jp') := by
                    ext tail; dsimp only [term]; rw [hjp, hjq, Fin.cons_succ, Fin.cons_zero]
                  rw [ht, hconst_tail_left k' jp' h]
                · have hne' : jp' ≠ jq' := fun hc ↦ hj_eq (congrArg Fin.succ hc)
                  refine Or.inl ⟨c_n, fun h ↦ ?_⟩
                  have ht : (fun tail ↦ term (p, q) (Fin.cons h tail)) =
                      fun tail ↦
                        star (χ (tail jp')) * χ (tail jq') * g ((tail jq')⁻¹ * tail jp') := by
                    ext tail; dsimp only [term]; rw [hjp, hjq, Fin.cons_succ, Fin.cons_succ]
                  rw [ht, h_offdiag k' jp' jq' hne']
        rcases heval_k' with ⟨c_val, hc⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
        · simp_rw [hc]; exact integrable_const c_val
        · simp_rw [ha]
          have hgm : AEStronglyMeasurable (fun h ↦ g (a⁻¹ * h)) (haarProb CircleMultGroup) :=
            hg_int.1.comp_quasiMeasurePreserving
              (measurePreserving_mul_left (haarProb CircleMultGroup) a⁻¹).quasiMeasurePreserving
          exact (integrable_const (g 1).re).mono'
            (((hχ_cont.star.mul continuous_const).aestronglyMeasurable).mul hgm)
            (.of_forall fun h ↦ by
              rw [norm_mul, norm_mul, norm_star, hχ_norm, hχ_norm, one_mul, one_mul]
              exact hbound _)
        · simp_rw [ha]
          have hgm : AEStronglyMeasurable (fun h ↦ g (h⁻¹ * a)) (haarProb CircleMultGroup) :=
            hg_int.1.comp_quasiMeasurePreserving
              (measurePreserving_inv_mul_haarProb a).quasiMeasurePreserving
          exact (integrable_const (g 1).re).mono'
            (((continuous_const.mul hχ_cont).aestronglyMeasurable).mul hgm)
            (.of_forall fun h ↦ by
              rw [norm_mul, norm_mul, norm_star, hχ_norm, hχ_norm, one_mul, one_mul]
              exact hbound _)
      dsimp only [iterCircleInt]
      have hrec (h : CircleMultGroup) :
          iterCircleInt k' (fun tail ↦ ∑ pq ∈ S, term pq (Fin.cons h tail)) =
            ∑ pq ∈ S, iterCircleInt k' (fun tail ↦ term pq (Fin.cons h tail)) :=
        ih M (emb_head h) (hemb_head h) S
      simp_rw [hrec]
      exact integral_finsetSum S fun pq _ ↦ hterm_eval pq
  have hM_id : ∀ M : ℕ,
      (M : ℂ) * g 1 + ((M * (M - 1) : ℕ) : ℂ) * c_n =
        iterCircleInt M (fun x ↦
          ∑ pq ∈ (Finset.univ : Finset (Fin M × Fin M)),
            star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1)) := by
    intro M
    have hlin := hind_lin M M id (fun i ↦ Or.inr ⟨i, fun _ ↦ rfl⟩) Finset.univ
    dsimp only [id] at hlin
    rw [hlin]
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun pq : Fin M × Fin M ↦ pq.1 = pq.2)]
    have hdiag_sum :
        (∑ pq ∈ Finset.univ.filter (fun pq : Fin M × Fin M ↦ pq.1 = pq.2),
          iterCircleInt M (fun x ↦ star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1))) =
        (M : ℂ) * g 1 := by
      have hval : ∀ pq ∈ Finset.univ.filter (fun pq : Fin M × Fin M ↦ pq.1 = pq.2),
          iterCircleInt M (fun x ↦ star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1)) =
          g 1 := by
        intro ⟨p, q⟩ hpq
        have heq : p = q := (Finset.mem_filter.mp hpq).2
        subst heq
        have h1 : ∀ x : Fin M → CircleMultGroup,
            star (χ (x p)) * χ (x p) * g ((x p)⁻¹ * x p) = g 1 := fun x ↦ by
          rw [hχ_star_mul, one_mul, inv_mul_cancel]
        simp_rw [h1, iterCircleInt_const]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun pq : Fin M × Fin M ↦ pq.1 = pq.2)).card = M := by
        have himg : Finset.univ.filter (fun pq : Fin M × Fin M ↦ pq.1 = pq.2) =
            Finset.univ.image (fun p : Fin M ↦ (p, p)) := by
          ext ⟨p, q⟩; simp [eq_comm]
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    have hoff_sum :
        (∑ pq ∈ Finset.univ.filter (fun pq : Fin M × Fin M ↦ ¬pq.1 = pq.2),
          iterCircleInt M (fun x ↦ star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1))) =
        ((M * (M - 1) : ℕ) : ℂ) * c_n := by
      have hval : ∀ pq ∈ Finset.univ.filter (fun pq : Fin M × Fin M ↦ ¬pq.1 = pq.2),
          iterCircleInt M (fun x ↦ star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1)) =
          c_n := fun ⟨p, q⟩ hpq ↦ h_offdiag M p q (Finset.mem_filter.mp hpq).2
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin M × Fin M))) (p := fun pq ↦ pq.1 = pq.2)
      have hdiag_c : (Finset.univ.filter (fun pq : Fin M × Fin M ↦ pq.1 = pq.2)).card = M := by
        have himg : Finset.univ.filter (fun pq : Fin M × Fin M ↦ pq.1 = pq.2) =
            Finset.univ.image (fun p : Fin M ↦ (p, p)) := by
          ext ⟨p, q⟩; simp [eq_comm]
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      rw [hdiag_c, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hsub : (Finset.univ.filter (fun pq : Fin M × Fin M ↦ ¬pq.1 = pq.2)).card =
          M * (M - 1) := by
        rcases M with _ | M'
        · omega
        · simp [Nat.mul_succ, Nat.succ_mul] at htot ⊢; omega
      rw [hsub]
    rw [hdiag_sum, hoff_sum]
  have hquad_pd (M : ℕ) (x : Fin M → CircleMultGroup) :
      (∑ pq ∈ (Finset.univ : Finset (Fin M × Fin M)),
        star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1)).im = 0 ∧
      0 ≤ (∑ pq ∈ (Finset.univ : Finset (Fin M × Fin M)),
        star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1)).re := by
    have h := (Group.isPositiveType_iff g).mp hg_pd M x (fun p ↦ star (χ (x p)))
    have hsum_eq :
        (∑ pq ∈ (Finset.univ : Finset (Fin M × Fin M)),
          star (χ (x pq.1)) * χ (x pq.2) * g ((x pq.2)⁻¹ * x pq.1)) =
        ∑ p : Fin M, ∑ q : Fin M,
          star (χ (x p)) * star (star (χ (x q))) * g ((x q)⁻¹ * x p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [star_star]
    rwa [hsum_eq]
  have him_zero : c_n.im = 0 := by
    have h2 := congrArg Complex.im (hM_id 2)
    rw [iterCircleInt_im_eq_zero 2 _ (fun x ↦ (hquad_pd 2 x).1)] at h2
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat, Complex.add_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, hg_pd.im_one_eq_zero] at h2
    linarith
  have hre_nn : 0 ≤ c_n.re := by
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨K, hK⟩ := exists_nat_gt ((g 1).re / (-c_n.re))
    let M := K + 2
    have hM_re := congrArg Complex.re (hM_id M)
    have hnn := iterCircleInt_re_nonneg M _ (fun x ↦ (hquad_pd M x).2)
    rw [← hM_re] at hnn
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero] at hnn
    have hM1 : ((M * (M - 1) : ℕ) : ℝ) = (M : ℝ) * ((K : ℝ) + 1) := by
      dsimp only [M]; push_cast; ring
    rw [hM1] at hnn
    have hM_pos : (0 : ℝ) < M := by dsimp only [M]; positivity
    have hdiv : (g 1).re < ((K : ℝ) + 1) * (-c_n.re) := by
      have h1 := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hK
      nlinarith [neg_pos.mpr hneg]
    nlinarith
  simp_rw [← hχ_eq]
  exact ⟨him_zero, hre_nn⟩

/-- Non-vacuity of the hypotheses of Theorem 21 (`main.tex:770-772`) on the compact Gelfand pair
`(Multiplicative (AddCircle 1), ⊥)` (`Errata #5`). -/
theorem nonvacuous_theorem21_pointwise_counterexample :
    IsGelfandPair (haarProb (Multiplicative (AddCircle (1 : ℝ)))) ⊥ ∧
      TauCeti.IsCompactGelfandPair (Multiplicative (AddCircle (1 : ℝ))) ⊥ ∧
      harmonicCirclePD ∈ P_GK (Multiplicative (AddCircle (1 : ℝ))) ⊥ := by
  have hgelf : TauCeti.IsCompactGelfandPair (Multiplicative (AddCircle (1 : ℝ))) ⊥ :=
    isCompactGelfandPair_of_mul_comm ⊥ mul_comm
  exact ⟨(isGelfandPair_haarProb_iff_isCompactGelfandPair ⊥).mpr hgelf,
    hgelf, harmonicCirclePD_mem_P_GK⟩

/-- **Counterexample to Pointwise-PD `L²` Root in Theorem 21 (`Errata #5`, `main.tex:770-772`)**:
`(Multiplicative (AddCircle 1), ⊥)` is a compact Gelfand pair and
`harmonicCirclePD ∈ P_GK (Multiplicative (AddCircle 1)) ⊥`, yet there exists **no** pointwise
positive definite (`Group.IsPositiveType`) `g ∈ L²` satisfying `groupConv g g = harmonicCirclePD`
(and hence no `IsRealPositiveDefinite` real `g ∈ L²` with `groupConvReal g g = harmonicCirclePD`).
-/
theorem not_exists_isPositiveType_L2_conv_root :
    let G := Multiplicative (AddCircle (1 : ℝ))
    IsGelfandPair (haarProb G) ⊥ ∧
      harmonicCirclePD ∈ P_GK G ⊥ ∧
      (¬ ∃ g : G → ℂ, Group.IsPositiveType g ∧ MemLp g 2 (haarProb G) ∧
          groupConv (haarProb G) g g = fun x ↦ (harmonicCirclePD x : ℂ)) ∧
      (¬ ∃ g : G → ℝ, IsRealPositiveDefinite g ∧ MemLp g 2 (haarProb G) ∧
          groupConvReal (haarProb G) g g = harmonicCirclePD) := by
  intro G
  have hno_c : ¬ ∃ g : G → ℂ, Group.IsPositiveType g ∧ MemLp g 2 (haarProb G) ∧
      groupConv (haarProb G) g g = fun x ↦ (harmonicCirclePD x : ℂ) := by
    rintro ⟨g, hg_pd, hg_l2, hg_conv⟩
    have hg_int : Integrable g (haarProb G) := hg_l2.integrable one_le_two
    let c : ℤ → ℂ := fun n ↦
      ∫ x : G, g x * star (fourier n (Multiplicative.toAdd x)) ∂haarProb G
    have hc_im_re : ∀ n : ℤ, (c n).im = 0 ∧ 0 ≤ (c n).re :=
      fun n ↦ fourier_coeff_nonneg_of_isPositiveType hg_pd hg_int n
    have hc_fourierOp : ∀ n : ℤ,
        (fourierIrrepModel (1 : ℝ) n).fourierOp g =
          c n • ContinuousLinearMap.id ℂ _ := fun n ↦ by
      let i0 : Fin (fourierIrrepModel (1 : ℝ) n).dim :=
        ⟨0, by simp [fourierIrrepModel_dim]⟩
      let e0 := (fourierIrrepModel (1 : ℝ) n).basis i0
      have hspan : ∀ v : EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim),
          v = ⟪e0, v⟫_ℂ • e0 := fun v ↦ by
        have hexp := ((fourierIrrepModel (1 : ℝ) n).basis).sum_repr v
        have huniv : (Finset.univ : Finset (Fin (fourierIrrepModel (1 : ℝ) n).dim)) = {i0} := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have hj_lt : j.1 < 1 := j.2.trans_eq (fourierIrrepModel_dim (1 : ℝ) n)
          ext; dsimp only [i0]; omega
        conv_lhs => rw [← hexp, huniv, Finset.sum_singleton, OrthonormalBasis.repr_apply_apply]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      suffices h1 : ⟪e0, (fourierIrrepModel (1 : ℝ) n).fourierOp g e0⟫_ℂ = c n by
        rw [hspan v, map_smul, map_smul, smul_apply, ContinuousLinearMap.id_apply,
          hspan ((fourierIrrepModel (1 : ℝ) n).fourierOp g e0), h1, smul_smul]
      rw [(fourierIrrepModel (1 : ℝ) n).inner_fourierOp_right hg_int e0 e0]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have he0_norm : ‖e0‖ = 1 := (fourierIrrepModel (1 : ℝ) n).basis.orthonormal.1 i0
      rw [fourierIrrepModel_rep_apply, inner_smul_left,
        inner_self_eq_norm_sq_to_K, he0_norm]
      simp [RCLike.star_def]
    have hc_val : ∀ k : ℕ, (c ((k + 1 : ℕ) : ℤ)).re =
        1 / (Real.sqrt 2 * (k + 1 : ℝ)) := fun k ↦ by
      set n : ℤ := ((k + 1 : ℕ) : ℤ)
      have hn0 : n ≠ 0 := by omega
      have hconv_op :=
        (continuous_and_fourierOp_groupConv_of_memLp_two hg_l2 hg_l2).2
          (fourierIrrepModel (1 : ℝ) n)
      rw [hg_conv, coe_harmonicCirclePD_eq_bochnerSynthesis,
        fourierOp_bochnerSynthesis (isIrrepSkeleton_fourierIrrepModel (1 : ℝ))
          isBochnerPositiveFamily_harmonicBochnerFamily n,
        hc_fourierOp n] at hconv_op
      dsimp only [harmonicBochnerFamily] at hconv_op
      simp only [hn0, ↓reduceIte] at hconv_op
      let i0 : Fin (fourierIrrepModel (1 : ℝ) n).dim :=
        ⟨0, by simp [fourierIrrepModel_dim]⟩
      let e0 := (fourierIrrepModel (1 : ℝ) n).basis i0
      have he0_norm : ‖e0‖ = 1 := (fourierIrrepModel (1 : ℝ) n).basis.orthonormal.1 i0
      have heval := congrArg (fun T : _ →L[ℂ] _ ↦ ⟪e0, T e0⟫_ℂ) hconv_op
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K, he0_norm,
        RCLike.ofReal_one, one_pow, mul_one] at heval
      have hreal_c : c n = ((c n).re : ℂ) := by
        apply Complex.ext
        · rfl
        · rw [Complex.ofReal_im]; exact (hc_im_re n).1
      rw [hreal_c] at heval
      have hsq_re : (1 / (2 * (n.natAbs : ℝ) ^ 2) : ℝ) = ((c n).re) ^ 2 := by
        have h := congrArg Complex.re heval
        simpa [sq] using h
      have habs : (n.natAbs : ℝ) = (k + 1 : ℝ) := by
        dsimp only [n]; rw [Int.natAbs_natCast]; push_cast; rfl
      rw [habs] at hsq_re
      have htarget_sq : (1 / (Real.sqrt 2 * (k + 1 : ℝ))) ^ 2 =
          1 / (2 * (k + 1 : ℝ) ^ 2) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_eq : ((c n).re) ^ 2 = (1 / (Real.sqrt 2 * (k + 1 : ℝ))) ^ 2 := by
        rw [← hsq_re, htarget_sq]
      exact (sq_eq_sq₀ (hc_im_re n).2 (by positivity)).mp hsq_eq
    have hfejer_bound : ∀ M : ℕ,
        (1 / (2 * Real.sqrt 2)) * (∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹)) ≤ (g 1).re := by
      intro M
      let N := 2 * M
      let D : G → ℂ := fun x ↦
        ∑ j ∈ Finset.range (N + 1), fourier (j : ℤ) (Multiplicative.toAdd x)
      let P : G → ℝ := fun x ↦ ((N + 1 : ℝ)⁻¹) * Complex.normSq (D x)
      have hP_nn : ∀ x : G, 0 ≤ P x := fun x ↦
        mul_nonneg (by positivity) (Complex.normSq_nonneg _)
      have hsum_cont : Continuous D := by
        dsimp only [D]
        suffices ∀ S : Finset ℕ,
            Continuous (fun x : G ↦ ∑ j ∈ S, fourier (j : ℤ) (Multiplicative.toAdd x)) from
          this _
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact continuous_const
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          exact ((fourier (a : ℤ)).continuous.comp continuous_id).add ih
      have hP_cont : Continuous P :=
        continuous_const.mul (Complex.continuous_normSq.comp hsum_cont)
      have hP_coe (x : G) : (P x : ℂ) =
          (((N + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range (N + 1),
            ∑ l ∈ Finset.range (N + 1),
              fourier ((j : ℤ) - (l : ℤ)) (Multiplicative.toAdd x) := by
        dsimp only [P, D]
        rw [Complex.ofReal_mul, ← Complex.mul_conj, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [_root_.map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sub_eq_add_neg, fourier_add, fourier_neg]
      have hfourier_int (m : ℤ) :
          ∫ x : G, fourier m (Multiplicative.toAdd x) ∂haarProb G =
            if m = 0 then 1 else 0 := by
        have horth := inner_characterLp_fourierRep (1 : ℝ) 0 m
        rw [ContRepresentation.characterLp_def, ContRepresentation.characterLp_def,
          ContinuousMap.inner_toLp, character_fourierRep, character_fourierRep] at horth
        rw [show (if m = 0 then (1 : ℂ) else 0) = if 0 = m then 1 else 0 by
          by_cases hm : m = 0 <;> simp [hm, eq_comm], ← horth]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change fourier m (Multiplicative.toAdd x) =
          fourier m (Multiplicative.toAdd x) * (starRingEnd ℂ) (fourier 0 (Multiplicative.toAdd x))
        rw [fourier_zero, map_one, mul_one]
      have hP_int_one : ∫ x : G, P x ∂haarProb G = 1 := by
        have hc := Complex.ofRealCLM.integral_comp_comm
          (hP_cont.integrable_of_hasCompactSupport (μ := haarProb G)
            (HasCompactSupport.of_compactSpace _))
        have hc' : (∫ x : G, (P x : ℂ) ∂haarProb G) = 1 := by
          have hint_f (m : ℤ) :
              Integrable (fun x : G ↦ fourier m (Multiplicative.toAdd x)) (haarProb G) := by
            have hcont : Continuous (fun x : G ↦ fourier m (Multiplicative.toAdd x)) :=
              (fourier m).continuous.comp continuous_id
            exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          simp_rw [hP_coe]
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun l _ ↦ hint_f _]
          have hrow (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
              (∫ x : G, ∑ l ∈ Finset.range (N + 1),
                fourier ((j : ℤ) - (l : ℤ)) (Multiplicative.toAdd x) ∂haarProb G) = 1 := by
            rw [integral_finsetSum _ fun l _ ↦ hint_f _]
            simp_rw [hfourier_int]
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj
              have hne : (j : ℤ) - (l : ℤ) ≠ 0 := by omega
              simp [hne]
            · intro hnot; exact (hnot hj).elim
          rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          have hN1 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
          field_simp
        have hre := congrArg Complex.re hc'
        have hre2 : (∫ x : G, (P x : ℂ) ∂haarProb G).re = ∫ x : G, P x ∂haarProb G := by
          have := congrArg Complex.re hc
          simpa [Function.comp_def] using this
        rw [← hre2, hre, Complex.one_re]
      have hpair_upper :
          (∫ x : G, g x * star (P x : ℂ) ∂haarProb G).re ≤ (g 1).re := by
        refine (Complex.re_le_norm _).trans ?_
        calc ‖∫ x : G, g x * star (P x : ℂ) ∂haarProb G‖
            ≤ ∫ x : G, (g 1).re * P x ∂haarProb G := by
              refine norm_integral_le_of_norm_le
                ((hP_cont.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).const_mul (g 1).re)
                (.of_forall fun x ↦ ?_)
              rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hP_nn x)]
              exact mul_le_mul_of_nonneg_right (hg_pd.norm_le_re_one x) (hP_nn x)
          _ = (g 1).re := by rw [integral_const_mul, hP_int_one, mul_one]
      have hpair_eq :
          (∫ x : G, g x * star (P x : ℂ) ∂haarProb G).re =
            ((N + 1 : ℝ)⁻¹) * ∑ j ∈ Finset.range (N + 1),
              ∑ l ∈ Finset.range (N + 1), (c ((l : ℤ) - (j : ℤ))).re := by
        have hexp_x (x : G) : g x * star (P x : ℂ) =
            (((N + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range (N + 1),
              ∑ l ∈ Finset.range (N + 1),
                g x * star (fourier ((l : ℤ) - (j : ℤ)) (Multiplicative.toAdd x)) := by
          have hPs : star (P x : ℂ) = (P x : ℂ) := by simp
          rw [hPs, hP_coe x, ← mul_assoc, mul_comm (g x), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hfl : fourier ((j : ℤ) - (l : ℤ)) (Multiplicative.toAdd x) =
              star (fourier ((l : ℤ) - (j : ℤ)) (Multiplicative.toAdd x)) := by
            rw [show (j : ℤ) - (l : ℤ) = -((l : ℤ) - (j : ℤ)) by ring,
              fourier_neg, Complex.star_def]
          rw [hfl]
        simp_rw [hexp_x]
        have hint_term (m : ℤ) :
            Integrable (fun x : G ↦ g x * star (fourier m (Multiplicative.toAdd x)))
              (haarProb G) := by
          refine hg_int.norm.mono'
            (hg_int.1.mul ((fourier m).continuous.comp continuous_id).star.aestronglyMeasurable)
            (.of_forall fun x ↦ ?_)
          rw [norm_mul, norm_star, fourier_apply, Circle.norm_coe, mul_one]
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
          integrable_finsetSum _ fun l _ ↦ hint_term _]
        have hrow_c (j : ℕ) :
            (∫ x : G, ∑ l ∈ Finset.range (N + 1),
              g x * star (fourier ((l : ℤ) - (j : ℤ)) (Multiplicative.toAdd x)) ∂haarProb G) =
            ∑ l ∈ Finset.range (N + 1), c ((l : ℤ) - (j : ℤ)) :=
          integral_finsetSum _ fun l _ ↦ hint_term _
        simp_rw [hrow_c]
        rw [Complex.re_ofReal_mul]
        congr 1
        rw [← Complex.reCLM_apply, _root_.map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [_root_.map_sum]; rfl
      have hdouble_ge :
          ((M + 1 : ℝ) * ∑ k ∈ Finset.range M, (c ((k + 1 : ℕ) : ℤ)).re) ≤
            ∑ j ∈ Finset.range (N + 1),
              ∑ l ∈ Finset.range (N + 1), (c ((l : ℤ) - (j : ℤ))).re := by
        have hsub_j : Finset.range (M + 1) ⊆ Finset.range (N + 1) :=
          Finset.range_mono (by dsimp only [N]; omega)
        have outer_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j : ℕ ↦ ∑ l ∈ Finset.range (N + 1), (c ((l : ℤ) - (j : ℤ))).re)
          hsub_j fun j _ _ ↦ Finset.sum_nonneg fun l _ ↦ (hc_im_re _).2
        have inner_le : ∀ j ∈ Finset.range (M + 1),
            (∑ k ∈ Finset.range M, (c ((k + 1 : ℕ) : ℤ)).re) ≤
              ∑ l ∈ Finset.range (N + 1), (c ((l : ℤ) - (j : ℤ))).re := fun j hj ↦ by
          have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          let emb_k : ℕ ↪ ℕ :=
            ⟨fun k ↦ j + k + 1, fun a b h ↦ by dsimp at h; omega⟩
          have hemb_apply (k : ℕ) : emb_k k = j + k + 1 := rfl
          have himg_sub : (Finset.range M).map emb_k ⊆ Finset.range (N + 1) := by
            intro l hl
            obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hl
            have hk_lt : k < M := Finset.mem_range.mp hk
            exact Finset.mem_range.mpr (by rw [hemb_apply]; dsimp only [N]; omega)
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun l : ℕ ↦ (c ((l : ℤ) - (j : ℤ))).re)
            himg_sub fun l _ _ ↦ (hc_im_re _).2
          rw [Finset.sum_map] at hle1
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).le.trans hle1
          have hsub_eq : ((j + k + 1 : ℕ) : ℤ) - (j : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
          rw [hemb_apply, hsub_eq]
        have hconst_M := (Finset.sum_le_sum inner_le).trans outer_le
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one] at hconst_M
        exact hconst_M
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹) :=
        Finset.sum_nonneg fun k _ ↦ by positivity
      have hratio : (1 / 2 : ℝ) ≤ ((N + 1 : ℝ)⁻¹) * (M + 1 : ℝ) := by
        have hN_pos : (0 : ℝ) < N + 1 := by positivity
        rw [le_inv_mul_iff₀' hN_pos]
        dsimp only [N]; push_cast; linarith
      have hc_sum_eq : (∑ k ∈ Finset.range M, (c ((k + 1 : ℕ) : ℤ)).re) =
          (1 / Real.sqrt 2) * ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹) := by
        simp_rw [hc_val, one_div, mul_inv, ← Finset.mul_sum]
      have h1 : (((N + 1 : ℝ)⁻¹) * (M + 1 : ℝ)) *
          ((1 / Real.sqrt 2) * ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹)) ≤ (g 1).re := by
        rw [← hc_sum_eq, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hdouble_ge (by positivity)).trans
          (by linarith [hpair_eq, hpair_upper])
      have h2 : (1 / 2 : ℝ) * ((1 / Real.sqrt 2) * ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹)) ≤
          (((N + 1 : ℝ)⁻¹) * (M + 1 : ℝ)) *
            ((1 / Real.sqrt 2) * ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      linarith [show (1 / 2 : ℝ) * ((1 / Real.sqrt 2) *
          ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹)) =
        (1 / (2 * Real.sqrt 2)) * ∑ k ∈ Finset.range M, ((k + 1 : ℝ)⁻¹) by ring]
    obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.sqrt 2 * ((g 1).re + 1))
    have hh := harmonic_partial_sum_ge_half m
    have hb := hfejer_bound (2 ^ m)
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul_b := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.sqrt 2)
    have hcancel : (2 * Real.sqrt 2) * (1 / (2 * Real.sqrt 2)) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at hmul_b
    linarith [hg_pd.zero_le_re_one]
  refine ⟨nonvacuous_theorem21_pointwise_counterexample.1, harmonicCirclePD_mem_P_GK,
    hno_c, ?_⟩
  rintro ⟨g, hg_pd, hg_l2, hg_conv⟩
  apply hno_c
  refine ⟨fun x ↦ (g x : ℂ), isRealPositiveDefinite_iff.mp hg_pd, memLp_ofReal_two hg_l2, ?_⟩
  ext x
  rw [← hg_conv, groupConv_apply, groupConvReal_apply]
  have hint_r : Integrable (fun y : G ↦ g y * g (y⁻¹ * x)) (haarProb G) := by
    have hg_c : MemLp (fun z : G ↦ (g z : ℂ)) 2 (haarProb G) := memLp_ofReal_two hg_l2
    have hi := integrable_mul_inv_mul_of_memLp_two hg_c hg_c x
    exact (Complex.reCLM.integrable_comp hi).congr (.of_forall fun y ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      norm_cast)
  have hc := Complex.ofRealCLM.integral_comp_comm hint_r
  simpa [Function.comp_def] using hc

end PointwiseRootCounterexample

end Papers.arxiv_2511_13908
