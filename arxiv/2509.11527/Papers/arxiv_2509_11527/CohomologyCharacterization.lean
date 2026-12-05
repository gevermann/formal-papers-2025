module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Johannes Jaerisch,
   "Equality of Hölder exponents for distribution functions of Gibbs measures",
   arXiv:2509.11527 (v1), https://arxiv.org/abs/2509.11527. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FullShiftLivsic
public import Papers.arxiv_2509_11527.GibbsLebesgueDensity

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Cohomology Characterization via Bounded Lebesgue Density of Gibbs Pushforwards

Formalizes Proposition 3.3 and the full-interval Gibbs/conformal pushforward characterizations
for one-dimensional conformal iterated function systems on `Icc a b` (`arXiv:2509.11527v1`):

1. **Conformal eigenmeasure and Gibbs pushforwards onto Lebesgue measure**: whenever
   `h.limitSet = Icc a b`, the Ruelle–Perron–Frobenius eigenmeasure pushes forward to normalized
   Lebesgue measure on `[a, b]`, and any zero-pressure Gibbs measure pushes forward to normalized
   Lebesgue measure whenever `∑ i, |deriv (Φ i) x| = 1` on `[a, b]`.
2. **Cohomology characterization (Proposition 3.3)**: for a Hölder potential `ψ` with
   symbolic pressure `0`, `ψ` is cohomologous to `oneDimGeometricPotential h` if and only if
   `h.limitSet` is connected and some (equivalently, every) zero-pressure Gibbs measure `μ` for `ψ`
   satisfies `HasBoundedLebesgueDensityOnIcc (μ.map (fun ω ↦ h.codingMap ω.1)) a b`.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.11527».exists_conformalEigenmeasure_map_codingMap_eq_normalized_volume`,
  `Papers.«arxiv-2509.11527».exists_conformalEigenmeasure_map_codingMap_eq_volume_restrict`:
  conformal eigenmeasure pushforward onto normalized Lebesgue measure when `h.limitSet = Icc a b`.
- `Papers.«arxiv-2509.11527».exists_oneSidedGibbsMeasure_map_codingMap_eq_normalized_volume`,
  `Papers.«arxiv-2509.11527».exists_oneSidedGibbsMeasure_map_codingMap_eq_volume_restrict`:
  zero-pressure Gibbs measure pushforward onto normalized Lebesgue measure under Jacobian sum `1`.
- `Papers.«arxiv-2509.11527».isFullShiftCohomologous_oneDimGeometricPotential_iff_exists`,
  `Papers.«arxiv-2509.11527».isFullShiftCohomologous_oneDimGeometricPotential_iff_forall`:
  existential and universal characterizations of cohomology to the geometric potential.

## Source correspondence

Corresponds to `Equality-of-Holder-exponents-revised.tex`:
- Proposition 3.3:
  `Papers.«arxiv-2509.11527».isFullShiftCohomologous_oneDimGeometricPotential_iff_exists` and
  `Papers.«arxiv-2509.11527».isFullShiftCohomologous_oneDimGeometricPotential_iff_forall`.

## Formalization Notes

None.
-/

public section

open Dynamics Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_11527


private lemma norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ f x‖ = |deriv f x| := by
  have hL : ∀ L : ℝ →L[ℝ] ℝ, ‖L‖ = |L 1| := fun L ↦
    le_antisymm (ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun v ↦ by
      rw [show L v = v * L 1 by
        simpa [smul_eq_mul] using (L.map_smul v (1 : ℝ)).trans (by simp),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm])
      (by simpa [Real.norm_eq_abs] using L.le_opNorm (1 : ℝ))
  exact (hL (fderiv ℝ f x)).trans rfl

private lemma seqRestrict_eq_list_ofFn {ι : Type*} (f : ℕ → ι) (n : ℕ) :
    seqRestrict f n = List.ofFn (fun j : Fin n ↦ f j.1) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => rw [seqRestrict_succ, List.ofFn_succ]; congr 1; exact ih (fun m ↦ f (m + 1))

private lemma seqAppendWord_apply_of_lt {ι : Type*} (w : Word ι) (ω : ℕ → ι)
    {k : ℕ} (hk : k < w.length) : seqAppendWord w ω k = w[k]'hk := by
  induction w generalizing k with
  | nil => simp at hk
  | cons _ _ ih =>
    cases k with
    | zero => rfl
    | succ _ =>
      rw [seqAppendWord_cons, seqPrepend_succ]; exact ih (Nat.lt_of_succ_lt_succ hk)

private lemma seqAppendWord_apply_of_ge {ι : Type*} (w : Word ι) (ω : ℕ → ι)
    {k : ℕ} (hk : w.length ≤ k) : seqAppendWord w ω k = ω (k - w.length) := by
  induction w generalizing k with
  | nil => simp
  | cons _ _ ih =>
    cases k with
    | zero => simp at hk
    | succ _ =>
      rw [seqAppendWord_cons, seqPrepend_succ, List.length_cons, Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ hk)

private lemma seqAppendWord_shift_eq_self {ι : Type*} (w : Word ι)
    {ω : OneSidedMarkovSpace (FullRel ι)}
    (hω_cyl : ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w)) :
    seqAppendWord w ((oneSidedMarkovShift (FullRel ι))^[w.length] ω).1 = ω.1 := by
  ext k; by_cases hk : k < w.length
  · rw [seqAppendWord_apply_of_lt _ _ hk]
    simpa [wordToFin_apply] using (hω_cyl ⟨k, hk⟩).symm
  · rw [seqAppendWord_apply_of_ge _ _ (Nat.not_lt.mp hk), oneSidedMarkovShift_iterate_val_apply]
    exact congrArg ω.1 (by omega)

private lemma isFiniteMeasure_volume_restrict_Icc (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma nullSingleton_volume_restrict_Icc (a b : ℝ) :
    NullSingletonClass ((volume : Measure ℝ).restrict (Icc a b)) :=
  ⟨fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)⟩

private lemma measure_compl_eq_zero_iff_eq_univ {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ sᶜ = 0 ↔ μ s = μ univ := by
  have h := measure_add_measure_compl (μ := μ) hs
  exact ⟨fun hc ↦ by rwa [hc, add_zero] at h,
    fun heq ↦ (ENNReal.add_right_inj (measure_ne_top μ univ)).mp
      ((heq ▸ h).trans (add_zero _).symm)⟩

private lemma measure_Ioo_eq_one_of_compl_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a b : ℝ} (hno : NullSingletonClass ν) (hsupp : ν (Icc a b)ᶜ = 0) :
    ν (Ioo a b) = 1 := by
  have hIcc : ν (Icc a b) = 1 := by
    rw [← measure_univ (μ := ν)]
    exact (measure_compl_eq_zero_iff_eq_univ measurableSet_Icc).mp hsupp
  have hsub : Icc a b ⊆ Ioo a b ∪ ({a} ∪ {b}) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | h1
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hy.2 with rfl | h2
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h1, h2⟩
  have hnull : ν ({a} ∪ {b}) = 0 :=
    measure_union_null (hno.measure_singleton a) (hno.measure_singleton b)
  refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
  calc (1 : ℝ≥0∞) = ν (Icc a b) := hIcc.symm
    _ ≤ ν (Ioo a b ∪ ({a} ∪ {b})) := measure_mono hsub
    _ ≤ ν (Ioo a b) + ν ({a} ∪ {b}) := measure_union_le _ _
    _ = ν (Ioo a b) := by rw [hnull, add_zero]

private lemma setIntegral_gt_of_ae_lt_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α}
    (hs_pos : 0 < μ s) {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hlt : ∀ᵐ x ∂(μ.restrict s), f x < g x) :
    ∫ x in s, f x ∂μ < ∫ x in s, g x ∂μ := by
  have hle : ∀ᵐ x ∂(μ.restrict s), f x ≤ g x := hlt.mono fun _ hx ↦ hx.le
  refine lt_of_le_of_ne (setIntegral_mono_ae_restrict hf hg hle) fun heq ↦ ?_
  have hae_false : ∀ᵐ x ∂(μ.restrict s), False :=
    (hlt.and ((integral_eq_iff_of_ae_le hf hg hle).mp heq)).mono fun _ ⟨h1, h2⟩ ↦ h1.ne h2
  have h0 : μ.restrict s univ = 0 := by simpa [ae_iff, Measure.restrict_apply_univ] using hae_false
  rw [Measure.restrict_apply_univ] at h0; exact hs_pos.ne' h0

private lemma ae_le_of_forall_add_one_div_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (M : ℝ)
    (hnull : ∀ k : ℕ, μ {x | M + 1 / ((k : ℝ) + 1) ≤ f x} = 0) :
    ∀ᵐ x ∂μ, f x ≤ M := by
  have hsub : {x | ¬ f x ≤ M} ⊆ ⋃ k : ℕ, {x | M + 1 / ((k : ℝ) + 1) ≤ f x} := by
    intro x hx; simp only [mem_ofPred_eq, not_le, mem_iUnion] at hx ⊢
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact ⟨k, by linarith⟩
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull))

/-! ### Section 1: Conformal Eigenmeasure and Gibbs Pushforwards on Full-Interval Attractors -/

section FullIntervalGibbs

private lemma conformal_jacobian_pushforward {ι : Type*} [Fintype ι]
    [TopologicalSpace ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} {eigenf : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {m μ_φ : Measure (OneSidedMarkovSpace (FullRel ι))}
    {νHat : Measure (TwoSidedMarkovSpace (FullRel ι))}
    (H : IsRuelleGibbsEquilibrium (FullRel ι) ρ (oneDimGeometricPotential h) 1 eigenf m μ_φ νHat)
    (w : Word ι) {B : Set ℝ} (hB_meas : MeasurableSet B) (hB_sub : B ⊆ Ioo a b) :
    (m.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) (wordMap Φ w '' B) =
      ∫⁻ x in B, ENNReal.ofReal |deriv (wordMap Φ w) x| ∂
        (m.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) := by
  let _ : IsProbabilityMeasure m := H.isProbabilityMeasure_m
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let σ := oneSidedMarkovShift (FullRel ι)
  let φ := oneDimGeometricPotential h
  have hπ_meas : Measurable π := measurable_codingMap_oneSided h
  have hσ_meas : Measurable σ := measurable_oneSidedMarkovShift (FullRel ι)
  let n : ℕ := w.length
  let u : Fin n → ι := wordToFin w
  have hw_eq : List.ofFn u = w := by
    refine List.ext_getElem (by simp [u, n]) fun i hi _ ↦ by simp [u]
  have hB_V : B ⊆ V := hB_sub.trans (Ioo_subset_Icc_self.trans h.X_subset_V)
  have hwB_meas : MeasurableSet (wordMap Φ w '' B) :=
    hB_meas.image_of_continuousOn_injOn
      ((h.wordMap_contDiffOn_V w).continuousOn.mono hB_V)
      ((h.wordMap_injOn_V w).mono hB_V)
  have hpre : π ⁻¹' (wordMap Φ w '' B) =
      oneSidedCylinder (FullRel ι) u ∩ σ^[n] ⁻¹' (π ⁻¹' B) := by
    ext ω
    simp only [mem_preimage, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨y, hyB, hy_eq⟩
      have hω_cyl : ω ∈ oneSidedCylinder (FullRel ι) u := by
        by_contra hnot
        let w' : Word ι := List.ofFn (fun j : Fin n ↦ ω.1 j.1)
        have hne : w' ≠ w := fun heq ↦ hnot fun j ↦ by
          have hj : w'[j.1]'(by simp [w']) = w[j.1] := by simp [heq]
          simpa [w', u] using hj
        have hdisj : Disjoint (wordMap Φ w '' Ioo a b) (wordMap Φ w' '' Ioo a b) := by
          rw [← interior_Icc]
          apply h.wordMap_osc_pairwise
          exact ⟨fun hp ↦ hne (hp.eq_of_length (by simp [w', n])).symm,
            fun hp ↦ hne (hp.eq_of_length (by simp [w', n]))⟩
        have hdisj_cl : Disjoint (wordMap Φ w '' Ioo a b) (closure (wordMap Φ w' '' Ioo a b)) :=
          Set.disjoint_left.mpr fun z hz1 hz2 ↦ (Set.mem_compl_iff _ _).mp
            (closure_minimal hdisj.subset_compl_left (by
              rw [h.wordMap_image_Ioo_eq_Ioo w]; exact isOpen_Ioo.isClosed_compl) hz2) hz1
        have hcl_eq : closure (wordMap Φ w' '' Ioo a b) = wordMap Φ w' '' Icc a b := by
          rw [h.wordMap_image_Ioo_eq_Ioo w', h.wordMap_image_Icc_eq_Icc w',
            closure_Ioo (min_lt_max.mpr (h.wordMap_endpoints_ne w')).ne]
        have hmem1 : π ω ∈ wordMap Φ w '' Ioo a b := hy_eq ▸ mem_image_of_mem _ (hB_sub hyB)
        have hmem2 : π ω ∈ wordMap Φ w' '' Icc a b := by
          have hm := h.codingMap_mem_wordMap_image ω.1 n
          rwa [seqRestrict_eq_list_ofFn] at hm
        exact Set.disjoint_left.mp hdisj_cl hmem1 (hcl_eq ▸ hmem2)
      refine ⟨hω_cyl, ?_⟩
      have hπ_ω : π ω = wordMap Φ w (π (σ^[n] ω)) := by
        have happend : seqAppendWord w (σ^[n] ω).1 = ω.1 := by
          ext k
          by_cases hk : k < n
          · rw [seqAppendWord_apply_of_lt _ _ (by simpa [n] using hk)]
            have h1 := hω_cyl ⟨k, hk⟩
            simpa [u] using h1.symm
          · rw [seqAppendWord_apply_of_ge _ _ (by simpa [n] using Nat.not_lt.mp hk),
              oneSidedMarkovShift_iterate_val_apply]
            exact congrArg ω.1 (by omega)
        dsimp [π]
        rw [← happend, h.codingMap_seqAppendWord]
      have hy_inj : y = π (σ^[n] ω) :=
        h.wordMap_injOn_V w (hB_V hyB) (h.X_subset_V (h.codingMap_mem_X _))
          (hy_eq.trans hπ_ω)
      exact hy_inj ▸ hyB
    · rintro ⟨hω_cyl, hyB⟩
      refine ⟨π (σ^[n] ω), hyB, ?_⟩
      have happend : seqAppendWord w (σ^[n] ω).1 = ω.1 := by
        ext k
        by_cases hk : k < n
        · rw [seqAppendWord_apply_of_lt _ _ (by simpa [n] using hk)]
          have h1 := hω_cyl ⟨k, hk⟩
          simpa [u] using h1.symm
        · rw [seqAppendWord_apply_of_ge _ _ (by simpa [n] using Nat.not_lt.mp hk),
            oneSidedMarkovShift_iterate_val_apply]
          exact congrArg ω.1 (by omega)
      dsimp [π]
      rw [← happend, h.codingMap_seqAppendWord]
  let E_set := oneSidedCylinder (FullRel ι) u ∩ σ^[n] ⁻¹' (π ⁻¹' B)
  have hE_meas : MeasurableSet E_set := (measurableSet_oneSidedCylinder (FullRel ι) u).inter
    ((hπ_meas.comp (hσ_meas.iterate n)) hB_meas)
  let F : OneSidedMarkovSpace (FullRel ι) → ℝ := E_set.indicator (fun _ ↦ (1 : ℝ))
  have hF_meas : Measurable F := measurable_const.indicator hE_meas
  have hF_bdd : ∀ z, |F z| ≤ 1 := fun z ↦ by
    dsimp [F]; by_cases hz : z ∈ E_set <;> simp [hz]
  have hiter_int : ∀ k : ℕ,
      ∫ z, (sftTransferOp (FullRel ι) φ)^[k] F z ∂m = ∫ z, F z ∂m := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',
        H.integral_sftTransferOp_m _
          (measurable_sftTransferOp_iterate (H.isOneSidedHolder_potential.measurable H.rho_lt_one)
            hF_meas r)
          ⟨((Fintype.card ι ^ r : ℕ) : ℝ) *
            Real.exp ((r : ℝ) * oneSidedSupNorm φ), fun z ↦ by
            have hsum := sftTransferOp_iterate_eq_sum_words (FullRel ι) φ F r z
            classical
            rw [hsum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hb_le : ∀ w : Fin r → ι, (hw : CanPrepend (FullRel ι) w z) →
                birkhoffSum σ φ r (prependWord (FullRel ι) w z hw) ≤
                  (r : ℝ) * oneSidedSupNorm φ := by
              intro w hw
              rw [birkhoffSum]
              have hterm_le : ∀ j ∈ Finset.range r,
                  φ (σ^[j] (prependWord (FullRel ι) w z hw)) ≤ oneSidedSupNorm φ := fun j _ ↦
                (le_abs_self _).trans
                  (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential _)
              simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
                Finset.sum_le_sum hterm_le
            calc ∑ v ∈ (Finset.univ : Finset (Fin r → ι)),
                  |if hv : CanPrepend (FullRel ι) v z then
                    Real.exp (birkhoffSum σ φ r (prependWord (FullRel ι) v z hv)) *
                      F (prependWord (FullRel ι) v z hv)
                  else 0|
                ≤ ∑ _v ∈ (Finset.univ : Finset (Fin r → ι)),
                    Real.exp ((r : ℝ) * oneSidedSupNorm φ) := by
                  refine Finset.sum_le_sum fun v _ ↦ ?_
                  split_ifs with hv
                  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                    calc Real.exp (birkhoffSum σ φ r (prependWord (FullRel ι) v z hv)) *
                          |F (prependWord (FullRel ι) v z hv)|
                        ≤ Real.exp ((r : ℝ) * oneSidedSupNorm φ) * 1 :=
                          mul_le_mul (Real.exp_le_exp.mpr (hb_le v hv)) (hF_bdd _) (abs_nonneg _)
                            (Real.exp_nonneg _)
                      _ = Real.exp ((r : ℝ) * oneSidedSupNorm φ) := mul_one _
                  · simp [Real.exp_nonneg]
              _ = ((Fintype.card ι ^ r : ℕ) : ℝ) * Real.exp ((r : ℝ) * oneSidedSupNorm φ) := by
                  simp⟩,
        one_mul, ih]
  have htransfer_n : ∀ x : OneSidedMarkovSpace (FullRel ι),
      (sftTransferOp (FullRel ι) φ)^[n] F x =
        |deriv (wordMap Φ w) (π x)| * B.indicator (fun _ ↦ (1 : ℝ)) (π x) := by
    intro x
    classical
    rw [sftTransferOp_iterate_eq_sum_words (FullRel ι) φ F n x]
    have hv_ok : ∀ v : Fin n → ι, CanPrepend (FullRel ι) v x := fun _ ↦
      ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩
    rw [Finset.sum_eq_single u]
    · rw [dite_eq_left (hv_ok u)]
      set z₀ := prependWord (FullRel ι) u x (hv_ok u)
      have hz₀_cyl : z₀ ∈ oneSidedCylinder (FullRel ι) (wordToFin w) :=
        prependWord_mem_oneSidedCylinder (FullRel ι) u x (hv_ok u)
      have hz₀_shift : σ^[n] z₀ = x :=
        oneSidedMarkovShift_iterate_prependWord (FullRel ι) u x (hv_ok u)
      have hbirk := birkhoffSum_oneDimGeometricPotential_eq h hz₀_cyl
      rw [hz₀_shift] at hbirk
      have hderiv_pos : 0 < |deriv (wordMap Φ w) (π x)| := by
        rw [← norm_fderiv_real_eq_abs_deriv]
        exact norm_pos_iff.mpr
          (conformalAt_iff_isConformalMap_fderiv.mp
            (h.wordMap_conformalAt_V w (h.X_subset_V (h.codingMap_mem_X x.1)))).ne_zero
      have hexp_eq : Real.exp (birkhoffSum σ φ n z₀) = |deriv (wordMap Φ w) (π x)| := by
        rw [hbirk, Real.exp_log hderiv_pos]
      have hFz₀ : F z₀ = B.indicator (fun _ ↦ (1 : ℝ)) (π x) := by
        dsimp [F, E_set]
        by_cases hxB : π x ∈ B
        · have hz₀E : z₀ ∈ E_set := ⟨hz₀_cyl, by simpa [E_set, hz₀_shift] using hxB⟩
          rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hz₀E]
        · have hz₀E : z₀ ∉ E_set := fun hx' ↦ hxB (by simpa [E_set, hz₀_shift] using hx'.2)
          rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hz₀E]
      rw [hexp_eq, hFz₀]
    · intro v _ hvu
      rw [dite_eq_left (hv_ok v)]
      have hnot_cyl : prependWord (FullRel ι) v x (hv_ok v) ∉ oneSidedCylinder (FullRel ι) u := by
        intro hmem; apply hvu; ext j
        have hj := hmem j; rwa [prependWord_val_of_lt v x (hv_ok v) j.2] at hj
      have hFz : F (prependWord (FullRel ι) v x (hv_ok v)) = 0 := by
        dsimp [F, E_set]; simp [hnot_cyl]
      rw [hFz, mul_zero]
    · intro hu_not; exact (hu_not (Finset.mem_univ u)).elim
  have hm_real_lhs : (m.map π).real (wordMap Φ w '' B) = ∫ z, F z ∂m := by
    rw [Measure.real_def, Measure.map_apply hπ_meas hwB_meas, hpre,
      ← Measure.real_def, integral_indicator hE_meas]
    simp [E_set]
  have hg_cont : ContinuousOn (fun y : ℝ ↦ |deriv (wordMap Φ w) y|) (Icc a b) := by
    have hfderiv := (h.wordMap_contDiffOn_V w).continuousOn_fderiv_of_isOpen h.isOpen_V le_rfl
    have hnorm : ContinuousOn (fun y : ℝ ↦ ‖fderiv ℝ (wordMap Φ w) y‖) V :=
      continuous_norm.comp_continuousOn hfderiv
    have heq : (fun y : ℝ ↦ |deriv (wordMap Φ w) y|) =
        (fun y : ℝ ↦ ‖fderiv ℝ (wordMap Φ w) y‖) := by
      ext y; exact (norm_fderiv_real_eq_abs_deriv _ y).symm
    rw [heq]; exact hnorm.mono h.X_subset_V
  have hg_meas : Measurable (fun y : ℝ ↦ |deriv (wordMap Φ w) y|) :=
    continuous_abs.measurable.comp (measurable_deriv (wordMap Φ w))
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hg_int : IntegrableOn (fun y : ℝ ↦ |deriv (wordMap Φ w) y|) B (m.map π) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (max Mg 0) ?_
    have hae_Icc : ∀ᵐ y ∂(m.map π), y ∈ Icc a b := by
      rw [ae_iff]; exact map_codingMap_compl_Icc_eq_zero h m
    filter_upwards [ae_restrict_of_ae hae_Icc] with y hy
    change ‖|deriv (wordMap Φ w) y|‖ ≤ max Mg 0
    have hby := hMg y hy; rw [Real.norm_eq_abs, abs_abs] at hby ⊢
    exact hby.trans (le_max_left _ _)
  have hm_real_rhs : ∫ z, F z ∂m = ∫ y in B, |deriv (wordMap Φ w) y| ∂(m.map π) := by
    rw [← hiter_int n]; simp_rw [htransfer_n]
    have hind : (fun x : OneSidedMarkovSpace (FullRel ι) ↦
        |deriv (wordMap Φ w) (π x)| * B.indicator (fun _ ↦ (1 : ℝ)) (π x)) =
        (π ⁻¹' B).indicator (fun x ↦ |deriv (wordMap Φ w) (π x)|) := by
      ext x; by_cases hx : π x ∈ B <;> simp [hx]
    rw [hind, integral_indicator (hπ_meas hB_meas),
      ← setIntegral_map hB_meas hg_meas.aestronglyMeasurable hπ_meas.aemeasurable]
  have hreal_eq : (m.map π).real (wordMap Φ w '' B) =
      ∫ y in B, |deriv (wordMap Φ w) y| ∂(m.map π) := hm_real_lhs.trans hm_real_rhs
  have henn_rhs : ENNReal.ofReal (∫ y in B, |deriv (wordMap Φ w) y| ∂(m.map π)) =
      ∫⁻ y in B, ENNReal.ofReal |deriv (wordMap Φ w) y| ∂(m.map π) :=
    ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (m.map π) _), ← Measure.real_def, hreal_eq, henn_rhs]

/-- When `h.limitSet = Icc a b`, the Ruelle–Perron–Frobenius conformal eigenmeasure `m` for
`oneDimGeometricPotential h` pushes forward under `ω ↦ h.codingMap ω.1` onto normalized
Lebesgue measure `(ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Icc a b)`. -/
theorem exists_conformalEigenmeasure_map_codingMap_eq_normalized_volume
    {ι : Type*} [Fintype ι] [Nontrivial ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b) :
    ∃ (ρ : ℝ) (eigenf : OneSidedMarkovSpace (FullRel ι) → ℝ)
      (m μ_φ : Measure (OneSidedMarkovSpace (FullRel ι)))
      (νHat : Measure (TwoSidedMarkovSpace (FullRel ι))),
      ρ ∈ Ioo (0 : ℝ) 1 ∧
      IsRuelleGibbsEquilibrium (FullRel ι) ρ (oneDimGeometricPotential h) 1 eigenf m μ_φ νHat ∧
      IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ ∧
      m.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) =
        (ENNReal.ofReal (b - a))⁻¹ • (volume : Measure ℝ).restrict (Icc a b) := by
  obtain ⟨ρ, eigenf, m, μ_φ, νHat, hρ, H1, hμ_gibbs⟩ :=
    exists_ruelleGibbsEquilibrium_oneDimGeometricPotential_of_limitSet_eq_Icc h hlim
  refine ⟨ρ, eigenf, m, μ_φ, νHat, hρ, H1, hμ_gibbs, ?_⟩
  let _ : IsProbabilityMeasure m := H1.isProbabilityMeasure_m
  let _ : IsProbabilityMeasure μ_φ := H1.isProbabilityMeasure_nu
  let π : OneSidedMarkovSpace (FullRel ι) → ℝ := fun ω ↦ h.codingMap ω.1
  let ρ₁ : Measure ℝ := m.map π
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc a b)
  let ρ₂ : Measure ℝ := (ENNReal.ofReal (b - a))⁻¹ • μ₀
  have hab : a < b := h.lt_of_Icc
  have hba : 0 < b - a := sub_pos.mpr hab
  have hπ_meas : Measurable π := measurable_codingMap_oneSided h
  have _ : IsProbabilityMeasure ρ₁ := isProbabilityMeasure_map_codingMap h
  have hinv_pos : 0 < (ENNReal.ofReal (b - a))⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_volume_restrict_Icc a b
  have _ : IsProbabilityMeasure ρ₂ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hba).ne' ENNReal.ofReal_ne_top]⟩
  obtain ⟨ρ₀, hρ₀, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  have hno_μφ : NullSingletonClass (μ_φ.map π) := noAtoms_map_codingMap h hμ_gibbs hφ_hol hρ₀
  have hm_ac_μφ : m ≪ μ_φ := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
    rw [H1.nu_eq_withDensity, withDensity_apply _ hs] at hμs
    have hmeas_e : Measurable (fun x ↦ ENNReal.ofReal (eigenf x)) := ENNReal.measurable_ofReal.comp
      (H1.isOneSidedHolder_eigenfunc.continuous H1.rho_lt_one).measurable
    rw [setLIntegral_eq_zero_iff hs hmeas_e] at hμs
    by_contra hms
    have hfalse : ∀ᵐ x ∂m, x ∈ s → False := hμs.mono fun x hx hx_s ↦
      (ENNReal.ofReal_pos.mpr (H1.eigenfunc_pos x)).ne' (hx hx_s)
    have h0 : m s = 0 := by
      have h1 : ∀ᵐ x ∂(m.restrict s), False := (ae_restrict_iff' hs).mpr hfalse
      simpa [Measure.restrict_apply_univ] using ae_iff.mp h1
    exact hms h0
  have hno_ρ₁ : NullSingletonClass ρ₁ :=
    ⟨fun x ↦ (hm_ac_μφ.map hπ_meas) (hno_μφ.measure_singleton x)⟩
  have hno_ρ₂ : NullSingletonClass ρ₂ := ⟨fun x ↦ by
    rw [smul_apply, smul_eq_mul,
      (nullSingleton_volume_restrict_Icc a b).measure_singleton x, mul_zero]⟩
  have hsupp_ρ₁ : ρ₁ (Icc a b)ᶜ = 0 := map_codingMap_compl_Icc_eq_zero h m
  have hsupp_ρ₂ : ρ₂ (Icc a b)ᶜ = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hρ₁_Ioo : ρ₁ (Ioo a b) = 1 := measure_Ioo_eq_one_of_compl_Icc hno_ρ₁ hsupp_ρ₁
  have hρ₂_Ioo : ρ₂ (Ioo a b) = 1 := measure_Ioo_eq_one_of_compl_Icc hno_ρ₂ hsupp_ρ₂
  have hρ₂_compl_Ioo : ρ₂ (Ioo a b)ᶜ = 0 :=
    (measure_compl_eq_zero_iff_eq_univ measurableSet_Ioo).mpr (hρ₂_Ioo.trans measure_univ.symm)
  have hdens_μφ :=
    isOneSidedGibbsMeasure_oneDimGeometricPotential_hasBoundedLebesgueDensityOnIcc h hlim hμ_gibbs
  rw [hasBoundedLebesgueDensityOnIcc_iff_measureReal_bounds] at hdens_μφ
  obtain ⟨c₁, hc₁, c₂, hc₂, hμφ_bds⟩ := hdens_μφ
  have heig_cont : Continuous eigenf := H1.isOneSidedHolder_eigenfunc.continuous H1.rho_lt_one
  obtain ⟨ymin, _, hymin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty heig_cont.continuousOn
  let emin : ℝ := eigenf ymin
  have hemin_pos : 0 < emin := H1.eigenfunc_pos ymin
  have hm_μφ_bds : ∀ E : Set (OneSidedMarkovSpace (FullRel ι)), MeasurableSet E →
      ENNReal.ofReal emin * m E ≤ μ_φ E := fun E hE ↦ by
    rw [H1.nu_eq_withDensity, withDensity_apply _ hE, ← setLIntegral_const]
    exact setLIntegral_mono' hE fun x _ ↦ ENNReal.ofReal_le_ofReal (hymin (mem_univ x))
  let Mg : ℝ := c₂ * emin⁻¹ * (b - a)
  have hMg_pos : 0 < Mg := by positivity
  have hρ₁_le_Mg : ∀ s : Set ℝ, MeasurableSet s → ρ₁ s ≤ ENNReal.ofReal Mg * ρ₂ s := fun s hs ↦ by
    obtain ⟨_, hhi_φ⟩ := hμφ_bds s hs
    have hμ₀_s : μ₀.real s = volume.real (s ∩ Icc a b) := by
      simp [μ₀, Measure.real_def, Measure.restrict_apply hs]
    have hρ₂_s : ρ₂.real s = (b - a)⁻¹ * volume.real (s ∩ Icc a b) := by
      rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, ← Measure.real_def, hμ₀_s]
    have hm_lo_r := ENNReal.toReal_mono (measure_ne_top μ_φ _) (hm_μφ_bds (π ⁻¹' s) (hπ_meas hs))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hemin_pos.le] at hm_lo_r
    have hρ₁_eq : ρ₁.real s = m.real (π ⁻¹' s) := by
      rw [Measure.real_def, Measure.map_apply hπ_meas hs, ← Measure.real_def]
    have hμφ_eq : (μ_φ.map π).real s = μ_φ.real (π ⁻¹' s) := by
      rw [Measure.real_def, Measure.map_apply hπ_meas hs, ← Measure.real_def]
    have hhi_r : ρ₁.real s ≤ Mg * ρ₂.real s := by
      rw [hρ₂_s, hρ₁_eq]
      have hhi_φ' : μ_φ.real (π ⁻¹' s) ≤ c₂ * volume.real (s ∩ Icc a b) := hμφ_eq ▸ hhi_φ
      have h1 : emin * m.real (π ⁻¹' s) ≤ c₂ * volume.real (s ∩ Icc a b) := hm_lo_r.trans hhi_φ'
      have h2 : m.real (π ⁻¹' s) ≤ emin⁻¹ * (c₂ * volume.real (s ∩ Icc a b)) :=
        (le_inv_mul_iff₀ hemin_pos).mpr (by linarith)
      exact h2.trans_eq (by dsimp [Mg]; field_simp [hba.ne'])
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ₁ s),
      ← ENNReal.ofReal_toReal (measure_ne_top ρ₂ s), ← ENNReal.ofReal_mul hMg_pos.le]
    exact ENNReal.ofReal_le_ofReal hhi_r
  have hρ₁_ac_ρ₂ : ρ₁ ≪ ρ₂ := Measure.AbsolutelyContinuous.mk fun s hs hρ₂0 ↦ by
    have hle := hρ₁_le_Mg s hs; rw [hρ₂0, mul_zero] at hle; exact le_antisymm hle bot_le
  let g : ℝ → ℝ := fun x ↦ (ρ₁.rnDeriv ρ₂ x).toReal
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ρ₁ ρ₂).ennreal_toReal
  have hg_nonneg : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hwd_g : ρ₂.withDensity (fun x ↦ ENNReal.ofReal (g x)) = ρ₁ := by
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq ρ₁ ρ₂ hρ₁_ac_ρ₂)
    filter_upwards [Measure.rnDeriv_lt_top ρ₁ ρ₂] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hg_bdd_ae : ∀ᵐ x ∂ρ₂, g x ≤ Mg := by
    have hnull : ρ₂ {x | Mg < g x} = 0 := by
      have hsub : {x | Mg < g x} ⊆ ⋃ k : ℕ, {x | Mg + 1 / ((k : ℝ) + 1) ≤ g x} := by
        intro x hx; simp only [mem_ofPred_eq, mem_iUnion] at hx ⊢
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨k, by linarith⟩
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      let tk : Set ℝ := {x | Mg + 1 / ((k : ℝ) + 1) ≤ g x}
      have htk_meas : MeasurableSet tk := hg_meas measurableSet_Ici
      have hle2 : ENNReal.ofReal (Mg + 1 / ((k : ℝ) + 1)) * ρ₂ tk ≤ ENNReal.ofReal Mg * ρ₂ tk := by
        have hle1 : ENNReal.ofReal (Mg + 1 / ((k : ℝ) + 1)) * ρ₂ tk ≤ ρ₁ tk := by
          rw [← hwd_g, withDensity_apply _ htk_meas, ← setLIntegral_const]
          exact setLIntegral_mono' htk_meas fun _ hx ↦ ENNReal.ofReal_le_ofReal hx
        exact hle1.trans (hρ₁_le_Mg tk htk_meas)
      have hr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ₂ tk)) hle2
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hMg_pos.le] at hr
      have hpos_eps : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hk1
      have hρ₂_zero : ρ₂.real tk = 0 := by
        by_contra hne
        have hpos_m : 0 < ρ₂.real tk := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        change (Mg + 1 / ((k : ℝ) + 1)) * ρ₂.real tk ≤ Mg * ρ₂.real tk at hr
        nlinarith
      exact (measureReal_eq_zero_iff (measure_ne_top ρ₂ tk)).mp hρ₂_zero
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx; exact not_lt.mp hx
  have hg_inv_ae : ∀ w : Word ι, ∀ᵐ x ∂(ρ₂.restrict (Ioo a b)), g (wordMap Φ w x) = g x := by
    intro w
    have hw_V : Ioo a b ⊆ V := Ioo_subset_Icc_self.trans h.X_subset_V
    have hg_meas_e : Measurable (fun y : ℝ ↦ ENNReal.ofReal (g y)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hjac_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal |deriv (wordMap Φ w) x|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (measurable_deriv (wordMap Φ w)))
    let wExt : ℝ → ℝ := (Ioo a b).piecewise (wordMap Φ w) (fun _ ↦ a)
    have hwExt_meas : Measurable wExt :=
      ((h.wordMap_contDiffOn_V w).continuousOn.mono hw_V).measurable_piecewise
        continuousOn_const measurableSet_Ioo
    let F_lhs : ℝ → ℝ≥0∞ := (Ioo a b).indicator
      (fun x ↦ ENNReal.ofReal (g (wExt x)) * ENNReal.ofReal |deriv (wordMap Φ w) x|)
    have hF_meas : Measurable F_lhs :=
      ((hg_meas_e.comp hwExt_meas).mul hjac_meas).indicator measurableSet_Ioo
    have hae_e : F_lhs =ᵐ[ρ₂.restrict (Ioo a b)]
        (fun x : ℝ ↦ ENNReal.ofReal (g x) * ENNReal.ofReal |deriv (wordMap Φ w) x|) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        hF_meas (hg_meas_e.mul hjac_meas) fun B hB _ ↦ ?_
      let B' : Set ℝ := B ∩ Ioo a b
      have hB'_meas : MeasurableSet B' := hB.inter measurableSet_Ioo
      have hB'_sub : B' ⊆ Ioo a b := inter_subset_right
      have hB'_V : B' ⊆ V := hB'_sub.trans hw_V
      have hwB'_meas : MeasurableSet (wordMap Φ w '' B') :=
        hB'_meas.image_of_continuousOn_injOn
          ((h.wordMap_contDiffOn_V w).continuousOn.mono hB'_V)
          ((h.wordMap_injOn_V w).mono hB'_V)
      have hderiv_within : ∀ x ∈ B',
          HasDerivWithinAt (wordMap Φ w) (deriv (wordMap Φ w) x) B' x := fun x hx ↦
        (((h.wordMap_contDiffOn_V w).contDiffAt (h.isOpen_V.mem_nhds (hB'_V hx))).differentiableAt
          one_ne_zero).hasDerivAt.hasDerivWithinAt
      have h_lhs : ∫⁻ x in B, F_lhs x ∂(ρ₂.restrict (Ioo a b)) = ρ₁ (wordMap Φ w '' B') := by
        rw [Measure.restrict_restrict hB]
        have heq_B' : ∫⁻ x in B', F_lhs x ∂ρ₂ =
            ∫⁻ x in B', ENNReal.ofReal (g (wordMap Φ w x)) *
              ENNReal.ofReal |deriv (wordMap Φ w) x| ∂ρ₂ := by
          refine setLIntegral_congr_fun hB'_meas fun x hx ↦ ?_
          simp [F_lhs, wExt, hx.2, Set.piecewise_eq_of_mem]
        rw [heq_B']
        dsimp [ρ₂, μ₀]
        rw [Measure.restrict_smul, lintegral_smul_measure,
          Measure.restrict_restrict hB'_meas,
          inter_eq_left.mpr (hB'_sub.trans Ioo_subset_Icc_self)]
        conv_rhs =>
          rw [← hwd_g, withDensity_apply _ hwB'_meas,
            Measure.restrict_smul, lintegral_smul_measure,
            Measure.restrict_restrict hwB'_meas,
            inter_eq_left.mpr ((image_mono (hB'_sub.trans Ioo_subset_Icc_self)).trans
              (h.wordMap_mapsTo_X w).image_subset)]
        congr 1
        rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hB'_meas hderiv_within
          ((h.wordMap_injOn_V w).mono hB'_V) (fun y ↦ ENNReal.ofReal (g y))]
        exact setLIntegral_congr_fun hB'_meas fun _ _ ↦ mul_comm _ _
      have h_rhs : ∫⁻ x in B, ENNReal.ofReal (g x) *
          ENNReal.ofReal |deriv (wordMap Φ w) x| ∂(ρ₂.restrict (Ioo a b)) =
          ρ₁ (wordMap Φ w '' B') := by
        rw [Measure.restrict_restrict hB]
        change ∫⁻ x in B', ENNReal.ofReal (g x) *
          ENNReal.ofReal |deriv (wordMap Φ w) x| ∂ρ₂ = ρ₁ (wordMap Φ w '' B')
        have hc := conformal_jacobian_pushforward h H1 w hB'_meas hB'_sub
        change ρ₁ (wordMap Φ w '' B') = ∫⁻ x in B', ENNReal.ofReal |deriv (wordMap Φ w) x| ∂ρ₁ at hc
        rw [hc, ← hwd_g,
          setLIntegral_withDensity_eq_setLIntegral_mul ρ₂ hg_meas_e hjac_meas hB'_meas]
        rfl
      exact h_lhs.trans h_rhs.symm
    filter_upwards [hae_e, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hx' : ENNReal.ofReal (g (wordMap Φ w x)) * ENNReal.ofReal |deriv (wordMap Φ w) x| =
        ENNReal.ofReal (g x) * ENNReal.ofReal |deriv (wordMap Φ w) x| := by
      simpa [F_lhs, wExt, hxIoo, Set.piecewise_eq_of_mem] using hx
    have hderiv_pos : 0 < |deriv (wordMap Φ w) x| := by
      rw [← norm_fderiv_real_eq_abs_deriv]
      exact norm_pos_iff.mpr
        (conformalAt_iff_isConformalMap_fderiv.mp
          (h.wordMap_conformalAt_V w (hw_V hxIoo))).ne_zero
    have heq_e : ENNReal.ofReal (g (wordMap Φ w x)) = ENNReal.ofReal (g x) :=
      (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hderiv_pos).ne' ENNReal.ofReal_ne_top).mp hx'
    simpa [ENNReal.toReal_ofReal (hg_nonneg _)] using congrArg ENNReal.toReal heq_e
  have hg_int_Ioo : IntegrableOn g (Ioo a b) ρ₂ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable Mg ?_
    filter_upwards [ae_restrict_of_ae hg_bdd_ae] with x hx
    change ‖g x‖ ≤ Mg; rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]; exact hx
  have h1_int_Ioo : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo a b) ρ₂ :=
    integrableOn_const (hs := (measure_lt_top ρ₂ _).ne)
  have h1_val : ∫ x in Ioo a b, (1 : ℝ) ∂ρ₂ = 1 := by simp [Measure.real_def, hρ₂_Ioo]
  have hg_val : ∫ x in Ioo a b, g x ∂ρ₂ = 1 := by
    have henn : ENNReal.ofReal (∫ x in Ioo a b, g x ∂ρ₂) = ρ₁ (Ioo a b) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int_Ioo (Eventually.of_forall hg_nonneg),
        ← withDensity_apply _ measurableSet_Ioo, hwd_g]
    rw [hρ₁_Ioo] at henn
    have hnonneg : 0 ≤ ∫ x in Ioo a b, g x ∂ρ₂ :=
      setIntegral_nonneg measurableSet_Ioo fun x _ ↦ hg_nonneg x
    simpa [ENNReal.toReal_ofReal hnonneg] using congrArg ENNReal.toReal henn
  let f_pos : ℝ → ℝ := fun x ↦ max (g x - 1) 0
  have hf_meas : Measurable f_pos := (hg_meas.sub measurable_const).max measurable_const
  have hf_nonneg : ∀ x, 0 ≤ f_pos x := fun _ ↦ le_max_right _ _
  have hf_bdd_ae : ∀ᵐ x ∂ρ₂, f_pos x ≤ Mg := by
    filter_upwards [hg_bdd_ae] with x hx; exact max_le (by linarith) hMg_pos.le
  have hf_int : IntegrableOn f_pos (Ioo a b) ρ₂ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable Mg ?_
    filter_upwards [ae_restrict_of_ae hf_bdd_ae] with x hx
    change ‖f_pos x‖ ≤ Mg; rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]; exact hx
  let I_pos : ℝ := ∫ x in Ioo a b, f_pos x ∂ρ₂
  have hI_nonneg : 0 ≤ I_pos := setIntegral_nonneg measurableSet_Ioo fun x _ ↦ hf_nonneg x
  have hI_zero : I_pos = 0 := by
    by_contra hI_ne
    have hI_pos : 0 < I_pos := lt_of_le_of_ne hI_nonneg (Ne.symm hI_ne)
    obtain ⟨K_bdp, hK_ge1, hbdp⟩ := h.bdp
    have hK_pos : 0 < K_bdp := zero_lt_one.trans_le hK_ge1
    let δ : ℝ := K_bdp⁻¹ * I_pos
    have hδ_pos : 0 < δ := mul_pos (inv_pos.mpr hK_pos) hI_pos
    let ν_f : Measure ℝ := (ρ₂.restrict (Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (f_pos x))
    have _ : IsFiniteMeasure ν_f := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hle : ∫⁻ x in Ioo a b, ENNReal.ofReal (f_pos x) ∂ρ₂ ≤
          ENNReal.ofReal Mg * ρ₂ (Ioo a b) := by
        rw [← setLIntegral_const]
        exact lintegral_mono_ae
          (ae_restrict_of_ae (hf_bdd_ae.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx))
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ₂ _))⟩
    have hno_νf : NullSingletonClass ν_f := ⟨fun x ↦ by
      rw [withDensity_apply _ (measurableSet_singleton x)]
      exact setLIntegral_measure_zero _ _ (by
        rw [Measure.restrict_apply (measurableSet_singleton x)]
        exact measure_mono_null inter_subset_left (hno_ρ₂.measure_singleton x))⟩
    have hsupp_νf : ν_f (Icc a b)ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Icc.compl]
      refine setLIntegral_measure_zero _ _ ?_
      rw [Measure.restrict_apply measurableSet_Icc.compl]
      have hdisj : (Icc a b)ᶜ ∩ Ioo a b = ∅ := by
        ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ioo, mem_empty_iff_false,
          iff_false, not_and]; intro hnc hxa hxb; exact hnc (le_of_lt hxa) (le_of_lt hxb)
      rw [hdisj, measure_empty]
    have hcyl_f : ∀ w : Word ι,
        ρ₂ (wordMap Φ w '' Icc a b) ≤ ENNReal.ofReal δ⁻¹ * ν_f (wordMap Φ w '' Icc a b) := by
      intro w
      have hw_V : Ioo a b ⊆ V := Ioo_subset_Icc_self.trans h.X_subset_V
      have hwIoo_meas : MeasurableSet (wordMap Φ w '' Ioo a b) := by
        rw [h.wordMap_image_Ioo_eq_Ioo]; exact measurableSet_Ioo
      have hderiv_within : ∀ x ∈ Ioo a b,
          HasDerivWithinAt (wordMap Φ w) (deriv (wordMap Φ w) x) (Ioo a b) x := fun x hx ↦
        (((h.wordMap_contDiffOn_V w).contDiffAt (h.isOpen_V.mem_nhds (hw_V hx))).differentiableAt
          one_ne_zero).hasDerivAt.hasDerivWithinAt
      have h_vol_w : ρ₂ (wordMap Φ w '' Icc a b) ≤ ENNReal.ofReal (derivSupNorm Φ V w) := by
        rw [← measure_wordMap_Ioo_eq_Icc_of_nullSingleton h hno_ρ₂ w]
        dsimp [ρ₂]
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hwIoo_meas,
          inter_eq_left.mpr ((image_mono Ioo_subset_Icc_self).trans
            (h.wordMap_mapsTo_X w).image_subset),
          ← setLIntegral_one (wordMap Φ w '' Ioo a b),
          MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv_within
            ((h.wordMap_injOn_V w).mono hw_V) (fun _ ↦ 1)]
        simp only [mul_one]
        calc (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ x in Ioo a b, ENNReal.ofReal |deriv (wordMap Φ w) x|
            ≤ (ENNReal.ofReal (b - a))⁻¹ *
                ∫⁻ _ in Ioo a b, ENNReal.ofReal (derivSupNorm Φ V w) := by
              refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_) _
              apply ENNReal.ofReal_le_ofReal
              rw [← norm_fderiv_real_eq_abs_deriv]
              exact h.le_derivSupNorm w (hw_V hx)
          _ = ENNReal.ofReal (derivSupNorm Φ V w) := by
              rw [setLIntegral_const, Real.volume_Ioo,
                mul_comm (ENNReal.ofReal (derivSupNorm Φ V w)),
                ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hba).ne'
                  ENNReal.ofReal_ne_top, one_mul]
      have h_νf_w : ENNReal.ofReal δ * ENNReal.ofReal (derivSupNorm Φ V w) ≤
          ν_f (wordMap Φ w '' Icc a b) := by
        rw [← measure_wordMap_Ioo_eq_Icc_of_nullSingleton h hno_νf w]
        have hwIoo_sub : wordMap Φ w '' Ioo a b ⊆ Ioo a b := by
          rw [h.wordMap_image_Ioo_eq_Ioo]
          have hsub : Icc (min (wordMap Φ w a) (wordMap Φ w b))
              (max (wordMap Φ w a) (wordMap Φ w b)) ⊆ Icc a b := by
            rw [← h.wordMap_image_Icc_eq_Icc w]; exact (h.wordMap_mapsTo_X w).image_subset
          exact fun z hz ↦ ⟨lt_of_le_of_lt (hsub ⟨le_rfl, min_le_max⟩).1 hz.1,
            lt_of_lt_of_le hz.2 (hsub ⟨min_le_max, le_rfl⟩).2⟩
        dsimp [ν_f, ρ₂]
        rw [withDensity_apply _ hwIoo_meas, Measure.restrict_smul,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Icc_self,
          setLIntegral_smul_measure, smul_eq_mul,
          Measure.restrict_restrict hwIoo_meas, inter_eq_left.mpr hwIoo_sub,
          MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv_within
            ((h.wordMap_injOn_V w).mono hw_V) (fun y ↦ ENNReal.ofReal (f_pos y))]
        have hae_f : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
            ENNReal.ofReal (K_bdp⁻¹ * derivSupNorm Φ V w) * ENNReal.ofReal (f_pos x) ≤
              ENNReal.ofReal |deriv (wordMap Φ w) x| * ENNReal.ofReal (f_pos (wordMap Φ w x)) := by
          have hae_ρ₂ : ∀ᵐ x ∂(ρ₂.restrict (Ioo a b)), f_pos (wordMap Φ w x) = f_pos x :=
            (hg_inv_ae w).mono fun x hx ↦ by dsimp [f_pos]; rw [hx]
          have hae_vol : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f_pos (wordMap Φ w x) = f_pos x := by
            rw [ae_iff] at hae_ρ₂ ⊢
            have hsmul :
                (ρ₂.restrict (Ioo a b)) {x | ¬ f_pos (wordMap Φ w x) = f_pos x} = 0 := hae_ρ₂
            dsimp [ρ₂, μ₀] at hsmul
            rw [Measure.restrict_smul, smul_apply, smul_eq_mul,
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_left.mpr Ioo_subset_Icc_self] at hsmul
            exact (mul_eq_zero.mp hsmul).resolve_left hinv_pos.ne'
          filter_upwards [hae_vol, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
          rw [hx]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [← norm_fderiv_real_eq_abs_deriv]
          exact h.derivSupNorm_bdp_lower hK_pos hbdp w (hw_V hxIoo)
        have h_lint_ge : ENNReal.ofReal (K_bdp⁻¹ * derivSupNorm Φ V w) *
            ∫⁻ x in Ioo a b, ENNReal.ofReal (f_pos x) ≤
            ∫⁻ x in Ioo a b, ENNReal.ofReal |deriv (wordMap Φ w) x| *
              ENNReal.ofReal (f_pos (wordMap Φ w x)) := by
          have hf_e : Measurable fun x ↦ ENNReal.ofReal (f_pos x) :=
            ENNReal.measurable_ofReal.comp hf_meas
          rw [← lintegral_const_mul _ hf_e]
          exact lintegral_mono_ae hae_f
        have hI_enn : (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ x in Ioo a b, ENNReal.ofReal (f_pos x) =
            ENNReal.ofReal I_pos := by
          have h1 : ∫⁻ x in Ioo a b, ENNReal.ofReal (f_pos x) ∂ρ₂ = ENNReal.ofReal I_pos :=
            (ofReal_integral_eq_lintegral_ofReal hf_int
              (Eventually.of_forall fun _ ↦ hf_nonneg _)).symm
          dsimp [ρ₂, μ₀] at h1
          rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.mpr Ioo_subset_Icc_self] at h1
          exact h1
        calc ENNReal.ofReal δ * ENNReal.ofReal (derivSupNorm Φ V w)
            = ENNReal.ofReal (K_bdp⁻¹ * derivSupNorm Φ V w) * ENNReal.ofReal I_pos := by
              rw [← ENNReal.ofReal_mul hδ_pos.le,
                ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hK_pos.le)
                  (derivSupNorm_nonneg Φ V w))]
              congr 1; dsimp [δ]; ring
          _ = ENNReal.ofReal (K_bdp⁻¹ * derivSupNorm Φ V w) *
                ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ x in Ioo a b, ENNReal.ofReal (f_pos x)) := by
              rw [hI_enn]
          _ = (ENNReal.ofReal (b - a))⁻¹ *
                (ENNReal.ofReal (K_bdp⁻¹ * derivSupNorm Φ V w) *
                  ∫⁻ x in Ioo a b, ENNReal.ofReal (f_pos x)) := by ring
          _ ≤ (ENNReal.ofReal (b - a))⁻¹ *
                ∫⁻ x in Ioo a b, ENNReal.ofReal |deriv (wordMap Φ w) x| *
                  ENNReal.ofReal (f_pos (wordMap Φ w x)) := mul_le_mul_right h_lint_ge _
      have hmul_le := (mul_le_mul_right h_vol_w (ENNReal.ofReal δ)).trans h_νf_w
      have hinv_mul := mul_le_mul_right hmul_le (ENNReal.ofReal δ⁻¹)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le),
        inv_mul_cancel₀ hδ_pos.ne', ENNReal.ofReal_one, one_mul] at hinv_mul
      exact hinv_mul
    let S_le1 : Set ℝ := {x ∈ Ioo a b | g x ≤ 1}
    have hS_meas : MeasurableSet S_le1 := measurableSet_Ioo.inter (hg_meas measurableSet_Iic)
    have hS_le := measure_le_mul_of_cylinder_le h hlim hno_ρ₂ hno_νf hsupp_ρ₂ hsupp_νf
      (inv_nonneg.mpr hδ_pos.le) hcyl_f hS_meas
    have hνf_S0 : ν_f S_le1 = 0 := by
      rw [withDensity_apply _ hS_meas]
      refine (setLIntegral_eq_zero_iff' hS_meas
        (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable).mpr
        (Eventually.of_forall fun x hx ↦ ?_)
      have hgx : g x ≤ 1 := hx.2
      simp [f_pos, hgx]
    rw [hνf_S0, mul_zero] at hS_le
    have hρ₂_S0 : ρ₂ S_le1 = 0 := le_antisymm hS_le bot_le
    have hgt1_ae : ∀ᵐ x ∂(ρ₂.restrict (Ioo a b)), 1 < g x := by
      have hsub : {x ∈ Ioo a b | ¬ 1 < g x} ⊆ S_le1 := fun x hx ↦ ⟨hx.1, not_lt.mp hx.2⟩
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null (fun x hx ↦ hsub ⟨hx.2, hx.1⟩) hρ₂_S0
    have h_strict := setIntegral_gt_of_ae_lt_aux
      (by rw [hρ₂_Ioo]; exact zero_lt_one) h1_int_Ioo hg_int_Ioo hgt1_ae
    linarith
  have hle1_ae : ∀ᵐ x ∂(ρ₂.restrict (Ioo a b)), g x ≤ 1 := by
    have hf0_ae : ∀ᵐ x ∂(ρ₂.restrict (Ioo a b)), f_pos x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nonneg) hf_int).mp hI_zero
    filter_upwards [hf0_ae] with x hx
    dsimp [f_pos] at hx
    linarith [(max_eq_right_iff).mp hx]
  have heq1_Ioo : ∀ᵐ x ∂(ρ₂.restrict (Ioo a b)), g x = 1 :=
    (integral_eq_iff_of_ae_le hg_int_Ioo h1_int_Ioo hle1_ae).mp (hg_val.trans h1_val.symm)
  have heq1_ae : ∀ᵐ x ∂ρ₂, ENNReal.ofReal (g x) = 1 := by
    have hc : ∀ᵐ x ∂(ρ₂.restrict (Ioo a b)ᶜ), g x = 1 := by
      rw [ae_iff]
      have hzero : ρ₂.restrict (Ioo a b)ᶜ = 0 := Measure.restrict_eq_zero.mpr hρ₂_compl_Ioo
      simp [hzero]
    filter_upwards [ae_of_ae_restrict_of_ae_restrict_compl (Ioo a b) heq1_Ioo hc] with x hx
    simp [hx]
  change ρ₁ = ρ₂
  rw [← hwd_g, withDensity_congr_ae heq1_ae]
  change ρ₂.withDensity 1 = ρ₂
  exact withDensity_one

/-- Unit-length specialization (`b - a = 1`, in particular `[a, b] = [0, 1]`): when
`h.limitSet = Icc a b` and `b - a = 1`, the conformal eigenmeasure `m` pushes forward onto
`volume.restrict (Icc a b)`. -/
theorem exists_conformalEigenmeasure_map_codingMap_eq_volume_restrict
    {ι : Type*} [Fintype ι] [Nontrivial ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b) (hb : b - a = 1) :
    ∃ (ρ : ℝ) (eigenf : OneSidedMarkovSpace (FullRel ι) → ℝ)
      (m μ_φ : Measure (OneSidedMarkovSpace (FullRel ι)))
      (νHat : Measure (TwoSidedMarkovSpace (FullRel ι))),
      ρ ∈ Ioo (0 : ℝ) 1 ∧
      IsRuelleGibbsEquilibrium (FullRel ι) ρ (oneDimGeometricPotential h) 1 eigenf m μ_φ νHat ∧
      IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ ∧
      m.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) =
        (volume : Measure ℝ).restrict (Icc a b) := by
  obtain ⟨ρ, eigenf, m, μ_φ, νHat, hρ, H1, hμ_gibbs, hm_map⟩ :=
    exists_conformalEigenmeasure_map_codingMap_eq_normalized_volume h hlim
  refine ⟨ρ, eigenf, m, μ_φ, νHat, hρ, H1, hμ_gibbs, ?_⟩
  simpa [hb] using hm_map

/-- When `h.limitSet = Icc a b` and the Jacobian sum satisfies `∑ i, |deriv (Φ i) x| = 1` on
`Icc a b`, there exists a zero-pressure Gibbs probability measure `μ_φ` for
`oneDimGeometricPotential h` whose coding pushforward equals normalized Lebesgue measure
`(ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Icc a b)`. -/
theorem exists_oneSidedGibbsMeasure_map_codingMap_eq_normalized_volume
    {ι : Type*} [Fintype ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b)
    (hsum : ∀ x ∈ Icc a b, ∑ i : ι, |deriv (Φ i) x| = 1) :
    ∃ μ_φ : Measure (OneSidedMarkovSpace (FullRel ι)),
      IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ ∧
      IsProbabilityMeasure μ_φ ∧
      μ_φ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) =
        (ENNReal.ofReal (b - a))⁻¹ • (volume : Measure ℝ).restrict (Icc a b) := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨ρ, eigenf, m, μ_φ, νHat, hρ, H1, hμ_gibbs, hm_map⟩ :=
    exists_conformalEigenmeasure_map_codingMap_eq_normalized_volume h hlim
  let _ : IsProbabilityMeasure m := H1.isProbabilityMeasure_m
  let φ := oneDimGeometricPotential h
  have h1_eig : ∀ x : OneSidedMarkovSpace (FullRel ι),
      sftTransferOp (FullRel ι) φ (fun _ ↦ 1) x = 1 := by
    intro x
    classical
    rw [sftTransferOp_def]
    have hterm : ∀ i : ι,
        (if hrel : FullRel ι i (x.1 0) then
          Real.exp (φ (oneSidedMarkovCons i x hrel)) * (1 : ℝ)
        else 0) = |deriv (Φ i) (h.codingMap x.1)| := by
      intro i
      have hrel : FullRel ι i (x.1 0) := trivial
      rw [dite_eq_left hrel, mul_one]
      have hshift : oneSidedMarkovShift (FullRel ι) (oneSidedMarkovCons i x hrel) = x :=
        Subtype.ext (funext fun _ ↦ rfl)
      dsimp [φ]
      rw [hshift]
      refine Real.exp_log ?_
      rw [← norm_fderiv_real_eq_abs_deriv]
      exact norm_pos_iff.mpr
        (conformalAt_iff_isConformalMap_fderiv.mp
          (h.conformalAt_V i _ (h.X_subset_V (h.codingMap_mem_X x.1)))).ne_zero
    simp_rw [hterm]
    exact hsum (h.codingMap x.1) (h.codingMap_mem_X x.1)
  have h1_iter : ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)),
      (sftTransferOp (FullRel ι) φ)^[n] (fun _ ↦ 1) x = 1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', show (sftTransferOp (FullRel ι) φ)^[k] (fun _ ↦ 1) =
        fun _ ↦ 1 from funext ih, h1_eig x]
  have heig_one : eigenf = fun _ ↦ 1 := by
    obtain ⟨C, _, θ, hθ, hgap⟩ := H1.spectral_gap
    have h1_hol : IsOneSidedHolder ρ (fun _ : OneSidedMarkovSpace (FullRel ι) ↦ (1 : ℝ)) :=
      isOneSidedHolder_const H1.rho_pos 1
    have hint1 : ∫ _, (1 : ℝ) ∂m = 1 := by simp
    ext x
    have hbd : ∀ n : ℕ, |1 - eigenf x| ≤
        C * θ ^ n * oneSidedHolderNorm ρ (fun _ : OneSidedMarkovSpace (FullRel ι) ↦ (1 : ℝ)) := by
      intro n
      have hn := hgap (fun _ ↦ 1) h1_hol n
      have hfn_eq : (fun y : OneSidedMarkovSpace (FullRel ι) ↦
          (1 : ℝ)⁻¹ ^ n * (sftTransferOp (FullRel ι) φ)^[n] (fun _ ↦ 1) y -
            (∫ _, (1 : ℝ) ∂m) * eigenf y) = (fun y ↦ 1 - eigenf y) := by
        ext y; rw [h1_iter n y, hint1, inv_one, one_pow, one_mul, one_mul]
      rw [hfn_eq] at hn
      have hdiff_hol : IsOneSidedHolder ρ
          (fun y : OneSidedMarkovSpace (FullRel ι) ↦ 1 - eigenf y) :=
        (isOneSidedHolder_const H1.rho_pos 1).sub H1.isOneSidedHolder_eigenfunc
      have hpt := abs_apply_le_oneSidedSupNorm hdiff_hol x
      have hsup_le : oneSidedSupNorm (fun y ↦ 1 - eigenf y) ≤
          oneSidedHolderNorm ρ (fun y ↦ 1 - eigenf y) :=
        le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg H1.rho_pos _)
      exact hpt.trans (hsup_le.trans hn)
    have htend : Tendsto (fun n : ℕ ↦
        C * θ ^ n * oneSidedHolderNorm ρ (fun _ : OneSidedMarkovSpace (FullRel ι) ↦ (1 : ℝ)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ C * θ ^ n) atTop (𝓝 0) := by
        simpa [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2)
      simpa [zero_mul] using h0.mul tendsto_const_nhds
    have h0_eq : |1 - eigenf x| = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbd) (abs_nonneg _)
    linarith [abs_eq_zero.mp h0_eq]
  have hμφ_eq_m : μ_φ = m := by
    rw [H1.nu_eq_withDensity, heig_one]
    simp only [ENNReal.ofReal_one]
    change m.withDensity 1 = m
    exact withDensity_one
  exact ⟨μ_φ, hμ_gibbs, hμ_gibbs.1, hμφ_eq_m ▸ hm_map⟩

/-- Unit-length specialization (`b - a = 1`, e.g. `a = 0, b = 1`): when `h.limitSet = Icc a b`,
`b - a = 1`, and `∀ x ∈ Icc a b, ∑ i, |deriv (Φ i) x| = 1`, there exists a zero-pressure Gibbs
probability measure `μ_φ` for `oneDimGeometricPotential h` whose coding pushforward equals
`(volume : Measure ℝ).restrict (Icc a b)`. -/
theorem exists_oneSidedGibbsMeasure_map_codingMap_eq_volume_restrict
    {ι : Type*} [Fintype ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (hlim : h.limitSet = Icc a b) (hb : b - a = 1)
    (hsum : ∀ x ∈ Icc a b, ∑ i : ι, |deriv (Φ i) x| = 1) :
    ∃ μ_φ : Measure (OneSidedMarkovSpace (FullRel ι)),
      IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ ∧
      IsProbabilityMeasure μ_φ ∧
      μ_φ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) =
        (volume : Measure ℝ).restrict (Icc a b) := by
  obtain ⟨μ_φ, hμ_gibbs, hprob, hmap⟩ :=
    exists_oneSidedGibbsMeasure_map_codingMap_eq_normalized_volume h hlim hsum
  refine ⟨μ_φ, hμ_gibbs, hprob, ?_⟩
  simpa [hb] using hmap

end FullIntervalGibbs

/-! ### Section 4: Cohomology Characterization (Proposition 3.3) -/

section CohomologyCharacterization

private lemma birkhoffSum_periodicSeq_eq_of_cylinder_comparable
    {ι : Type*} [Finite ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {μ μ_φ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ)
    (hμ_φ : IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ_φ)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hcomp : ∀ s : Set ℝ, MeasurableSet s →
      K₁ * (μ_φ.map (fun ω ↦ h.codingMap ω.1)).real s ≤
        (μ.map (fun ω ↦ h.codingMap ω.1)).real s ∧
      (μ.map (fun ω ↦ h.codingMap ω.1)).real s ≤
        K₂ * (μ_φ.map (fun ω ↦ h.codingMap ω.1)).real s)
    {l : ℕ} (hl : 0 < l) (u : Fin l → ι) :
    birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l (periodicSeq hl u) =
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) l
        (periodicSeq hl u) := by
  have _ : IsProbabilityMeasure μ := hμ.1
  have _ : IsProbabilityMeasure μ_φ := hμ_φ.1
  obtain ⟨ρ₀, hρ₀, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  have hno_ψ : NullSingletonClass (μ.map (fun ω ↦ h.codingMap ω.1)) :=
    noAtoms_map_codingMap h hμ hψ hρ
  have hno_φ : NullSingletonClass (μ_φ.map (fun ω ↦ h.codingMap ω.1)) :=
    noAtoms_map_codingMap h hμ_φ hφ_hol hρ₀
  obtain ⟨c₁, hc₁, c₂, hc₂, hb_ψ⟩ := hμ.exists_pos_mul_bounds
  obtain ⟨d₁, hd₁, d₂, hd₂, hb_φ⟩ := hμ_φ.exists_pos_mul_bounds
  set S_ψ := birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l (periodicSeq hl u)
  set S_φ := birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) l
    (periodicSeq hl u)
  have hq_bds : ∀ k : ℕ, 0 < k →
      K₁ * d₁ * Real.exp ((k : ℝ) * S_φ) ≤ c₂ * Real.exp ((k : ℝ) * S_ψ) ∧
      c₁ * Real.exp ((k : ℝ) * S_ψ) ≤ K₂ * d₂ * Real.exp ((k : ℝ) * S_φ) := by
    intro k hk
    let hkl : 0 < k * l := Nat.mul_pos hk hl
    let uk : Fin (k * l) → ι := fun j ↦ u ⟨j.1 % l, Nat.mod_lt j.1 hl⟩
    let wk : Word ι := List.ofFn uk
    have hwk_len : wk.length = k * l := List.length_ofFn
    have hwk_fin : ∀ x : OneSidedMarkovSpace (FullRel ι),
        x ∈ oneSidedCylinder (FullRel ι) (wordToFin wk) ↔
        x ∈ oneSidedCylinder (FullRel ι) uk := fun x ↦ by
      simp only [mem_oneSidedCylinder_iff, wordToFin_apply]
      constructor
      · intro hx j
        simpa [wk] using hx ⟨j.1, hwk_len.symm ▸ j.2⟩
      · intro hx j
        simpa [wk] using hx ⟨j.1, hwk_len ▸ j.2⟩
    have hwk_cyl_eq : oneSidedCylinder (FullRel ι) (wordToFin wk) =
        oneSidedCylinder (FullRel ι) uk := Set.ext hwk_fin
    have hwk_meas : MeasurableSet (wordMap Φ wk '' Icc a b) := by
      rw [h.wordMap_image_Icc_eq_Icc]; exact measurableSet_Icc
    obtain ⟨hcomp_lo, hcomp_hi⟩ := hcomp (wordMap Φ wk '' Icc a b) hwk_meas
    have hμ_wk : (μ.map (fun ω ↦ h.codingMap ω.1)).real (wordMap Φ wk '' Icc a b) =
        μ.real (oneSidedCylinder (FullRel ι) uk) := by
      rw [h.wordMap_image_Icc_eq_Icc wk, Measure.real_def, Measure.real_def,
        (map_codingMap_wordMap_intervals h hno_ψ wk).2.2.1, hwk_cyl_eq]
    have hμφ_wk : (μ_φ.map (fun ω ↦ h.codingMap ω.1)).real (wordMap Φ wk '' Icc a b) =
        μ_φ.real (oneSidedCylinder (FullRel ι) uk) := by
      rw [h.wordMap_image_Icc_eq_Icc wk, Measure.real_def, Measure.real_def,
        (map_codingMap_wordMap_intervals h hno_φ wk).2.2.1, hwk_cyl_eq]
    have hfin_seq : (fun j : Fin (k * l) ↦ (periodicSeq hkl uk).1 j.1) = uk := by
      ext j; simp [Nat.mod_eq_of_lt j.2]
    obtain ⟨_, hrep_ψ⟩ := birkhoffSum_periodicSeq_repeat hl u k hk ψ
    obtain ⟨_, hrep_φ⟩ :=
      birkhoffSum_periodicSeq_repeat hl u k hk (oneDimGeometricPotential h)
    have hgb_ψ := hb_ψ (k * l) (periodicSeq hkl uk)
    have hgb_φ := hb_φ (k * l) (periodicSeq hkl uk)
    rw [hfin_seq, neg_zero, zero_mul, zero_add, hrep_ψ] at hgb_ψ
    rw [hfin_seq, neg_zero, zero_mul, zero_add, hrep_φ] at hgb_φ
    refine ⟨?_, ?_⟩
    · calc K₁ * d₁ * Real.exp ((k : ℝ) * S_φ)
          = K₁ * (d₁ * Real.exp ((k : ℝ) * S_φ)) := by ring
        _ ≤ K₁ * μ_φ.real (oneSidedCylinder (FullRel ι) uk) :=
            mul_le_mul_of_nonneg_left hgb_φ.1 hK₁.le
        _ ≤ μ.real (oneSidedCylinder (FullRel ι) uk) := by rwa [hμφ_wk, hμ_wk] at hcomp_lo
        _ ≤ c₂ * Real.exp ((k : ℝ) * S_ψ) := hgb_ψ.2
    · calc c₁ * Real.exp ((k : ℝ) * S_ψ)
          ≤ μ.real (oneSidedCylinder (FullRel ι) uk) := hgb_ψ.1
        _ ≤ K₂ * μ_φ.real (oneSidedCylinder (FullRel ι) uk) := by rwa [hμφ_wk, hμ_wk] at hcomp_hi
        _ ≤ K₂ * (d₂ * Real.exp ((k : ℝ) * S_φ)) :=
            mul_le_mul_of_nonneg_left hgb_φ.2 hK₂.le
        _ = K₂ * d₂ * Real.exp ((k : ℝ) * S_φ) := by ring
  have hle₁ : S_φ ≤ S_ψ := by
    have hdiff_le : ∀ n : ℕ, S_φ - S_ψ ≤ Real.log (c₂ / (K₁ * d₁)) / ((n : ℝ) + 1) := by
      intro n
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨h1, _⟩ := hq_bds (n + 1) (Nat.succ_pos n)
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul hc₂.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, Nat.cast_succ] at hlog
      have hsub : ((n : ℝ) + 1) * (S_φ - S_ψ) ≤ Real.log (c₂ / (K₁ * d₁)) := by
        rw [Real.log_div hc₂.ne' (by positivity)]; linarith
      exact (le_div_iff₀' hpos_n).mpr hsub
    have htend : Tendsto (fun n : ℕ ↦ Real.log (c₂ / (K₁ * d₁)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdiff_le]
  have hle₂ : S_ψ ≤ S_φ := by
    have hdiff_le : ∀ n : ℕ, S_ψ - S_φ ≤ Real.log (K₂ * d₂ / c₁) / ((n : ℝ) + 1) := by
      intro n
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨_, h2⟩ := hq_bds (n + 1) (Nat.succ_pos n)
      have hlog := Real.log_le_log (by positivity) h2
      rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, Nat.cast_succ] at hlog
      have hsub : ((n : ℝ) + 1) * (S_ψ - S_φ) ≤ Real.log (K₂ * d₂ / c₁) := by
        rw [Real.log_div (by positivity) hc₁.ne']; linarith
      exact (le_div_iff₀' hpos_n).mpr hsub
    have htend : Tendsto (fun n : ℕ ↦ Real.log (K₂ * d₂ / c₁) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdiff_le]
  exact le_antisymm hle₂ hle₁

/-- **Proposition 3.3 (existential form)**: for a Hölder potential `ψ`
with `sftTopologicalPressure (FullRel ι) ψ = 0`, `ψ` is cohomologous to
`oneDimGeometricPotential h` if and only if `h.limitSet` is connected and there exists a
zero-pressure Gibbs probability measure `μ` for `ψ` whose coding pushforward has bounded
Lebesgue density on `[a, b]`. -/
theorem isFullShiftCohomologous_oneDimGeometricPotential_iff_exists
    {ι : Type*} [Fintype ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0) :
    IsFullShiftCohomologous ψ (oneDimGeometricPotential h) ↔
      IsConnected h.limitSet ∧
        ∃ μ : Measure (OneSidedMarkovSpace (FullRel ι)),
          IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ ∧
          IsProbabilityMeasure μ ∧
          HasBoundedLebesgueDensityOnIcc
            (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) a b := by
  obtain ⟨ρ₀, hρ₀, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  let ρ₁ : ℝ := max ρ ρ₀
  have hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left hρ.1, max_lt hρ.2 hρ₀.2⟩
  have hψ₁ : IsOneSidedHolder ρ₁ ψ := hψ.mono (le_max_left _ _)
  have hφ₁ : IsOneSidedHolder ρ₁ (oneDimGeometricPotential h) := hφ_hol.mono (le_max_right _ _)
  constructor
  · intro hcoh
    have hPφ : sftTopologicalPressure (FullRel ι) (oneDimGeometricPotential h) = 0 :=
      (sftTopologicalPressure_eq_of_isFullShiftCohomologous_of_isOneSidedHolder
        hφ_hol hcoh).symm.trans hP
    obtain ⟨htop, hbot, hbr⟩ := sftTopologicalPressure_smul_oneDimGeometricPotential h 1
    rw [one_smul, hPφ] at hbr
    have hP1 : cifsPressure Φ V 1 = 0 := by
      rw [← EReal.coe_toReal htop hbot, ← hbr, EReal.coe_zero]
    have hlim : h.limitSet = Icc a b :=
      h.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero.mpr hP1
    refine ⟨h.isConnected_limitSet_iff.mpr hlim, ?_⟩
    obtain ⟨μ_φ, hμ_φ, hprob_φ, hdens_φ⟩ :=
      exists_oneSidedGibbsMeasure_map_codingMap_hasBoundedLebesgueDensity h hlim
    have hμ_ψ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ_φ :=
      (isOneSidedGibbsMeasure_iff_of_isFullShiftCohomologous hcoh 0 μ_φ).mpr hμ_φ
    exact ⟨μ_φ, hμ_ψ, hprob_φ, hdens_φ⟩
  · rintro ⟨hconn, μ, hμ, _, hdens⟩
    have hlim : h.limitSet = Icc a b := h.isConnected_limitSet_iff.mp hconn
    obtain ⟨μ_φ, hμ_φ, _, hdens_φ⟩ :=
      exists_oneSidedGibbsMeasure_map_codingMap_hasBoundedLebesgueDensity h hlim
    have _ : IsProbabilityMeasure (μ.map (fun ω ↦ h.codingMap ω.1)) :=
      isProbabilityMeasure_map_codingMap h
    have _ : IsProbabilityMeasure (μ_φ.map (fun ω ↦ h.codingMap ω.1)) :=
      isProbabilityMeasure_map_codingMap h
    rw [hasBoundedLebesgueDensityOnIcc_iff_measureReal_bounds] at hdens hdens_φ
    obtain ⟨c₁, hc₁, c₂, hc₂, hb_ψ⟩ := hdens
    obtain ⟨d₁, hd₁, d₂, hd₂, hb_φ⟩ := hdens_φ
    rw [isFullShiftCohomologous_iff_forall_periodicSeq hρ₁.1 hρ₁.2 hψ₁ hφ₁]
    intro l hl u
    refine birkhoffSum_periodicSeq_eq_of_cylinder_comparable h hψ hρ hμ hμ_φ
      (mul_pos hc₁ (inv_pos.mpr hd₂)) (mul_pos hc₂ (inv_pos.mpr hd₁))
      (fun s hs ↦ ?_) hl u
    obtain ⟨hψ_lo, hψ_hi⟩ := hb_ψ s hs
    obtain ⟨hφ_lo, hφ_hi⟩ := hb_φ s hs
    refine ⟨?_, ?_⟩
    · calc c₁ * d₂⁻¹ * (μ_φ.map (fun ω ↦ h.codingMap ω.1)).real s
          ≤ c₁ * d₂⁻¹ * (d₂ * volume.real (s ∩ Icc a b)) :=
            mul_le_mul_of_nonneg_left hφ_hi (by positivity)
        _ = c₁ * volume.real (s ∩ Icc a b) := by field_simp [hd₂.ne']
        _ ≤ (μ.map (fun ω ↦ h.codingMap ω.1)).real s := hψ_lo
    · calc (μ.map (fun ω ↦ h.codingMap ω.1)).real s
          ≤ c₂ * volume.real (s ∩ Icc a b) := hψ_hi
        _ = c₂ * d₁⁻¹ * (d₁ * volume.real (s ∩ Icc a b)) := by field_simp [hd₁.ne']
        _ ≤ c₂ * d₁⁻¹ * (μ_φ.map (fun ω ↦ h.codingMap ω.1)).real s :=
            mul_le_mul_of_nonneg_left hφ_lo (by positivity)

/-- **Proposition 3.3 (universal form)**: for a Hölder potential `ψ`
with `sftTopologicalPressure (FullRel ι) ψ = 0`, `ψ` is cohomologous to
`oneDimGeometricPotential h` if and only if `h.limitSet` is connected and every zero-pressure
Gibbs probability measure `μ` for `ψ` satisfies
`HasBoundedLebesgueDensityOnIcc (μ.map (fun ω ↦ h.codingMap ω.1)) a b`. -/
theorem isFullShiftCohomologous_oneDimGeometricPotential_iff_forall
    {ι : Type*} [Fintype ι] [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {ρ : ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0) :
    IsFullShiftCohomologous ψ (oneDimGeometricPotential h) ↔
      IsConnected h.limitSet ∧
        ∀ μ : Measure (OneSidedMarkovSpace (FullRel ι)),
          IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ →
          IsProbabilityMeasure μ →
          HasBoundedLebesgueDensityOnIcc
            (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) a b := by
  constructor
  · intro hcoh
    have hconn :=
      ((isFullShiftCohomologous_oneDimGeometricPotential_iff_exists h hψ hρ hP).mp hcoh).1
    have hlim : h.limitSet = Icc a b := h.isConnected_limitSet_iff.mp hconn
    refine ⟨hconn, fun μ hμ _ ↦ ?_⟩
    have hμ_φ : IsOneSidedGibbsMeasure (FullRel ι) (oneDimGeometricPotential h) 0 μ :=
      (isOneSidedGibbsMeasure_iff_of_isFullShiftCohomologous hcoh 0 μ).mp hμ
    exact isOneSidedGibbsMeasure_oneDimGeometricPotential_hasBoundedLebesgueDensityOnIcc h hlim hμ_φ
  · rintro ⟨hconn, hall⟩
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    classical
    have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
      isPrimitive_transitionMatrix_fullRel
    obtain ⟨lam, eigenf, m, μ_ψ, νHat, H⟩ :=
      ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ.1 hρ.2 hψ
    have hlog_lam : Real.log lam = 0 := H.sftTopologicalPressure_eq_log_eigval.symm.trans hP
    have hμ_gibbs : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ_ψ := by
      have h0 := H.isOneSidedGibbsMeasure_nu hprim
      simpa [hlog_lam] using h0
    have hprob : IsProbabilityMeasure μ_ψ := H.isProbabilityMeasure_nu
    exact (isFullShiftCohomologous_oneDimGeometricPotential_iff_exists h hψ hρ hP).mpr
      ⟨hconn, μ_ψ, hμ_gibbs, hprob, hall μ_ψ hμ_gibbs hprob⟩

end CohomologyCharacterization

end Papers.arxiv_2509_11527
