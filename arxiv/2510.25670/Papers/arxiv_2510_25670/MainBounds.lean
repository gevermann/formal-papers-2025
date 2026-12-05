module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2510_25670.ContourBootstrap
public import Papers.arxiv_2510_25670.Defs
public import Papers.arxiv_2510_25670.SegmentIntegrals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Main Positive-Semidefinite Spectral Perturbation Bounds

This module proves the three principal positive-semidefinite spectral perturbation theorems from
`arXiv:2510.25670v1` (Sections 2, 3, and 6) under standard Lean axioms:

1. **PSD singular-value separation and tail identity (`psd_perturbed_truncatedSVD_eq_top_subsum`,
   `psd_tail_sub_truncatedSVD_eq`)**: preservation of the top-`p` singular eigenspace under
   `4 ‖E‖ ≤ δ_p`, and complementary rank-`p` tail decompositions.
2. **Main PSD spectral perturbation bound (`psd_spectral_perturbation_bound`,
   `psd_spectral_perturbation_bound_seven`, `psd_spectral_perturbation_mul_le`,
   `psd_spectral_perturbation_eym_form`, `psd_spectral_perturbation_tight_smul_one`)**:
   Theorem 2.1 (`‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤ 6 ‖E‖ (λ_{p-1} / δ_p)`), the
   factor-`7` bound, cleared-denominator form, Eckart–Young–Mirsky comparison, and identity-shift
   tightness.
3. **General entire spectral functional bounds (`psdContourX0`, `psdContourX1`, `supNormOnRect`,
   `psd_contourF1_one_le`, `remark_contourF1_general_le`,
   `psd_general_functional_perturbation_bound`, `psd_cubic_perturbation_bound`)**: Remark 3.2,
   Theorem 2.3 (Section 6), and the cubic functional corollary.
4. **Interaction-aware PSD spectral bound (`psd_interaction_perturbation_bound`)**: Theorem 2.2
   incorporating the halving distance `r` and interaction parameter `x`.
5. **Non-degenerate PSD witness (`exists_psd_perturbation_witness`)**: explicit `3 × 3` symmetric
   PSD matrix and non-diagonal symmetric perturbation jointly satisfying all theorem hypotheses.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_25670

section PSDSeparationAndContourHelpers

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private abbrev ltIdx (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k

private abbrev geIdx (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.val

private lemma topFinset_card {p : ℕ} (hpn : p < n) : (ltIdx n p).card = p := by
  rw [ltIdx, Fin.card_filter_val_lt, min_eq_right hpn.le]

private lemma norm_ofReal_add_mul_I (x t : ℝ) :
    ‖(x : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

private lemma dist_sq_ofReal_add_mul_I (x t r : ℝ) :
    ‖(x : ℂ) + (t : ℂ) * Complex.I - (r : ℂ)‖ ^ 2 = (x - r) ^ 2 + t ^ 2 := by
  have heq : (x : ℂ) + (t : ℂ) * Complex.I - (r : ℂ) =
      ((x - r : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  rw [heq, norm_ofReal_add_mul_I, Real.sq_sqrt (by positivity)]

private lemma continuousOn_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma psd_perturbed_abs_eigval_sep {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    (∀ i j : Fin n, i.val < p → p ≤ j.val →
      |eigval hA.isHermitian j| < eigval hA.isHermitian i) ∧
    (∀ i j : Fin n, i.val < p → p ≤ j.val →
      |eigval (hA.isHermitian.add hE) j| < eigval (hA.isHermitian.add hE) i) := by
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · have h0j := eigval_nonneg_of_posSemidef hA j
    have hj_le := eigval_antitone hA.isHermitian (Fin.le_def.mpr hj : (⟨p, hpn⟩ : Fin n) ≤ j)
    have hi_ge := eigval_antitone hA.isHermitian
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt hi) : i ≤ ⟨p - 1, by omega⟩)
    rw [eigengap_def] at hδ; rw [abs_of_nonneg h0j]; linarith
  · have hwi : |eigval (hA.isHermitian.add hE) i - eigval hA.isHermitian i| ≤ ‖E‖ := by
      simpa using abs_eigval_sub_le (hA.isHermitian.add hE) hA.isHermitian i
    have hwj : |eigval (hA.isHermitian.add hE) j - eigval hA.isHermitian j| ≤ ‖E‖ := by
      simpa using abs_eigval_sub_le (hA.isHermitian.add hE) hA.isHermitian j
    have hi_ge := eigval_antitone hA.isHermitian
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt hi) : i ≤ ⟨p - 1, by omega⟩)
    have hj_le := eigval_antitone hA.isHermitian (Fin.le_def.mpr hj : (⟨p, hpn⟩ : Fin n) ≤ j)
    have h0j := eigval_nonneg_of_posSemidef hA j
    have h0p := eigval_nonneg_of_posSemidef hA ⟨p, hpn⟩
    rw [eigengap_def] at hδ hgap
    have hi_lb : eigval hA.isHermitian ⟨p, hpn⟩ + 3 * ‖E‖ ≤ eigval (hA.isHermitian.add hE) i := by
      linarith [(abs_le.mp hwi).1]
    have hj_abs : |eigval (hA.isHermitian.add hE) j| ≤ eigval hA.isHermitian ⟨p, hpn⟩ + ‖E‖ :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hwj).1], by linarith [(abs_le.mp hwj).2]⟩
    by_cases hE0 : ‖E‖ = 0
    · have hj_eq : eigval (hA.isHermitian.add hE) j = eigval hA.isHermitian j := by
        linarith [abs_nonpos_iff.mp (hwj.trans_eq hE0)]
      have hi_eq : eigval (hA.isHermitian.add hE) i = eigval hA.isHermitian i := by
        linarith [abs_nonpos_iff.mp (hwi.trans_eq hE0)]
      rw [hi_eq, hj_eq, abs_of_nonneg h0j]; linarith
    · have hEpos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg E) (Ne.symm hE0); linarith

private lemma eigengap_add_pos {A E : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA p hp1 hpn) (hgap : 4 * ‖E‖ ≤ eigengap hA p hp1 hpn) :
    0 < eigengap (hA.add hE) p hp1 hpn := by
  have hw1 : |eigval (hA.add hE) ⟨p - 1, by omega⟩ - eigval hA ⟨p - 1, by omega⟩| ≤ ‖E‖ := by
    simpa using abs_eigval_sub_le (hA.add hE) hA ⟨p - 1, by omega⟩
  have hw2 : |eigval (hA.add hE) ⟨p, hpn⟩ - eigval hA ⟨p, hpn⟩| ≤ ‖E‖ := by
    simpa using abs_eigval_sub_le (hA.add hE) hA ⟨p, hpn⟩
  rw [eigengap_def] at hδ hgap ⊢; linarith [(abs_le.mp hw1).1, (abs_le.mp hw2).2]

/-- **PSD singular-value separation under `4 * ‖E‖ ≤ δ_p`.** Both `A` and `A + E` have
`truncatedSVD p` equal to the spectral subsum over `{i : Fin n | i.val < p}`, and their rank-`p`
remainders equal the complementary spectral subsum over `{i : Fin n | p ≤ i.val}`. -/
theorem psd_perturbed_truncatedSVD_eq_top_subsum {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA.isHermitian u)
    (hv : IsOrderedEigenbasis (hA.isHermitian.add hE) v)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    let S := Finset.univ.filter (fun i : Fin n ↦ i.val < p)
    let Sc := Finset.univ.filter (fun i : Fin n ↦ p ≤ i.val)
    A.truncatedSVD p = spectralSubsum hA.isHermitian u S ∧
      (A + E).truncatedSVD p = spectralSubsum (hA.isHermitian.add hE) v S ∧
      A - A.truncatedSVD p = spectralSubsum hA.isHermitian u Sc ∧
      (A + E) - (A + E).truncatedSVD p = spectralSubsum (hA.isHermitian.add hE) v Sc := by
  classical
  intro S Sc
  obtain ⟨hsepA0, hsepAE0⟩ := psd_perturbed_abs_eigval_sep hA hE hp1 hpn hδ hgap
  have mk_sep : ∀ {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian),
      (∀ i j : Fin n, i.val < p → p ≤ j.val → |eigval hM j| < eigval hM i) →
      ∀ i ∈ S, ∀ j ∉ S, |eigval hM j| < |eigval hM i| := fun hM h i hi j hj ↦ by
    have hlt := h i j (Finset.mem_filter.mp hi).2
      (not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hlt)]
  have hsvdA := truncatedSVD_eq_spectralSubsum_of_gap hA.isHermitian hu (topFinset_card hpn)
    (mk_sep hA.isHermitian hsepA0)
  have hsvdAE := truncatedSVD_eq_spectralSubsum_of_gap (hA.isHermitian.add hE) hv
    (topFinset_card hpn) (mk_sep (hA.isHermitian.add hE) hsepAE0)
  have hdisj : Disjoint S Sc := Finset.disjoint_left.mpr fun i hi hSc ↦
    absurd ((Finset.mem_filter.mp hi).2.trans_le (Finset.mem_filter.mp hSc).2) (lt_irrefl _)
  have hunion : S ∪ Sc = Finset.univ := by
    ext i; simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact Nat.lt_or_ge i.val p
  have hdec (M : Matrix (Fin n) (Fin n) 𝕜) (hM : M.IsHermitian)
      (w : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (hw : IsOrderedEigenbasis hM w)
      (hsvd : M.truncatedSVD p = spectralSubsum hM w S) :
      M - M.truncatedSVD p = spectralSubsum hM w Sc := by
    have hsum : M = spectralSubsum hM w S + spectralSubsum hM w Sc := by
      rw [← spectralSubsum_union_disjoint hM w hdisj, hunion, spectralSubsum_def]
      exact spectral_decomp_of_isOrderedEigenbasis hw
    conv_lhs => rw [hsvd]; arg 1; rw [hsum]
    exact add_sub_cancel_left _ _
  exact ⟨hsvdA, hsvdAE, hdec A hA.isHermitian u hu hsvdA,
    hdec (A + E) (hA.isHermitian.add hE) v hv hsvdAE⟩

/-- Complementary rank-`p` tail spectral identities under `4 * ‖E‖ ≤ δ_p`. -/
theorem psd_tail_sub_truncatedSVD_eq {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA.isHermitian u)
    (hv : IsOrderedEigenbasis (hA.isHermitian.add hE) v)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    let Sc := Finset.univ.filter (fun i : Fin n ↦ p ≤ i.val)
    A - A.truncatedSVD p = spectralSubsum hA.isHermitian u Sc ∧
      (A + E) - (A + E).truncatedSVD p = spectralSubsum (hA.isHermitian.add hE) v Sc :=
  let h := psd_perturbed_truncatedSVD_eq_top_subsum hA hE hu hv hp1 hpn hδ hgap
  ⟨h.2.2.1, h.2.2.2⟩

private noncomputable abbrev resSand {A E : Matrix (Fin n) (Fin n) 𝕜} (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  matResolvent (toComplexMatrix A) z * toComplexMatrix E * matResolvent (toComplexMatrix A) z

private lemma continuousOn_matResolvent_of_avoid {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {S : Set ℂ} (havoid : ∀ z ∈ S, ∀ i : Fin n, z ≠ (eigval hA i : ℂ)) :
    ContinuousOn (matResolvent (toComplexMatrix A)) S := by
  let u := orderedEigenbasis hA
  refine ContinuousOn.congr (continuousOn_finset_sum Finset.univ fun i _ ↦
    ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz ↦ sub_ne_zero.mpr (havoid z hz i)).smul continuousOn_const)
    fun z hz ↦ matResolvent_toComplexMatrix_eq_sum hA (isOrderedEigenbasis_orderedEigenbasis hA)
      (havoid z hz)

private lemma l2_opNorm_smul_resolvent_sandwich_le {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (z c : ℂ) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ i : Fin n, d ^ 2 ≤ ‖z - (eigval hA i : ℂ)‖ ^ 2) :
    ‖c • resSand (A := A) (E := E) z‖ ≤ ‖E‖ * (‖c‖ / d ^ 2) := by
  have hR := l2_opNorm_matResolvent_toComplexMatrix_le hA hd fun i ↦
    (sq_le_sq₀ hd.le (norm_nonneg _)).mp (hdist i)
  have hmul : ‖resSand (A := A) (E := E) z‖ ≤ ‖E‖ / d ^ 2 := by
    calc ‖resSand (A := A) (E := E) z‖
        ≤ ‖matResolvent (toComplexMatrix A) z‖ * ‖toComplexMatrix E‖ *
            ‖matResolvent (toComplexMatrix A) z‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ d⁻¹ * ‖E‖ * d⁻¹ := by
          rw [l2_opNorm_toComplexMatrix]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hR (norm_nonneg E)) hR (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hd.le) (norm_nonneg E))
      _ = ‖E‖ / d ^ 2 := by ring
  rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hmul (norm_nonneg c)).trans_eq (by ring)

private lemma seg_integral_resolvent_sandwich_le {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (E : Matrix (Fin n) (Fin n) 𝕜) {c d : ℝ} (hcd : c ≤ d)
    {γ : ℝ → ℂ} (hγc : Continuous γ) (havoid : ∀ t ∈ Set.uIcc c d, ∀ i : Fin n,
      γ t ≠ (eigval hA i : ℂ))
    {f : ℂ → ℂ} (hf : Continuous f) {ψ : ℝ → ℝ}
    (hψ_int : IntervalIntegrable ψ MeasureTheory.volume c d)
    (hpt : ∀ t ∈ Set.Icc c d, ‖f (γ t) • resSand (A := A) (E := E) (γ t)‖ ≤ ‖E‖ * ψ t) :
    (∫ t : ℝ in c..d, ‖f (γ t) • resSand (A := A) (E := E) (γ t)‖) ≤
      ‖E‖ * ∫ t : ℝ in c..d, ψ t := by
  have hcR : ContinuousOn (fun t : ℝ ↦ matResolvent (toComplexMatrix A) (γ t)) (Set.uIcc c d) :=
    (continuousOn_matResolvent_of_avoid hA (S := γ '' Set.uIcc c d) fun z ⟨t, ht, heq⟩ i ↦
      heq ▸ havoid t ht i).comp hγc.continuousOn (Set.mapsTo_image γ _)
  have hintL : IntervalIntegrable
      (fun t : ℝ ↦ ‖f (γ t) • resSand (A := A) (E := E) (γ t)‖) MeasureTheory.volume c d :=
    ((hf.comp hγc).continuousOn.smul
      ((hcR.mul continuousOn_const).mul hcR)).norm.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hcd hintL (hψ_int.const_mul ‖E‖) hpt

private lemma vert_id_integral_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) (x : ℝ) {T d : ℝ} (hT : 0 ≤ T) (hd : 0 < d)
    (hgap : ∀ i : Fin n, d ≤ |x - eigval hA i|) :
    (∫ t : ℝ in (-T)..T,
        ‖id ((x : ℂ) + (t : ℂ) * Complex.I) •
          resSand (A := A) (E := E) ((x : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      ‖E‖ * ∫ t : ℝ in (-T)..T, Real.sqrt (x ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2) := by
  have hdist : ∀ (t : ℝ) (i : Fin n),
      (Real.sqrt (d ^ 2 + t ^ 2)) ^ 2 ≤
        ‖((x : ℂ) + (t : ℂ) * Complex.I) - (eigval hA i : ℂ)‖ ^ 2 := fun t i ↦ by
    rw [Real.sq_sqrt (by positivity), dist_sq_ofReal_add_mul_I]
    have hsq : d ^ 2 ≤ (x - eigval hA i) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hd.le (hgap i) 2
    linarith
  have havoid : ∀ t ∈ Set.uIcc (-T) T, ∀ i : Fin n,
      (x : ℂ) + (t : ℂ) * Complex.I ≠ (eigval hA i : ℂ) := fun t _ i heq ↦ by
    have h0 := hdist t i
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero, Real.sq_sqrt (by positivity)] at h0
    linarith [sq_pos_of_pos hd, sq_nonneg t]
  refine seg_integral_resolvent_sandwich_le hA E (neg_le_self hT) (by fun_prop) havoid
    continuous_id
    ((by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-T) T)
    fun t _ ↦ ?_
  have hres := l2_opNorm_smul_resolvent_sandwich_le hA ((x : ℂ) + (t : ℂ) * Complex.I)
    (id ((x : ℂ) + (t : ℂ) * Complex.I)) (E := E)
    (Real.sqrt_pos.mpr (by positivity)) (hdist t)
  rwa [id_eq, norm_ofReal_add_mul_I, Real.sq_sqrt (by positivity)] at hres

private lemma horiz_id_integral_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) :
    (∫ x : ℝ in a..b,
        ‖id ((x : ℂ) + (T : ℂ) * Complex.I) •
          resSand (A := A) (E := E) ((x : ℂ) + (T : ℂ) * Complex.I)‖) ≤
        ‖E‖ * ∫ x : ℝ in a..b, Real.sqrt (x ^ 2 + T ^ 2) / T ^ 2 ∧
      (∫ x : ℝ in a..b,
        ‖id ((x : ℂ) - (T : ℂ) * Complex.I) •
          resSand (A := A) (E := E) ((x : ℂ) - (T : ℂ) * Complex.I)‖) ≤
        ‖E‖ * ∫ x : ℝ in a..b, Real.sqrt (x ^ 2 + T ^ 2) / T ^ 2 := by
  have hintR : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (x ^ 2 + T ^ 2) / T ^ 2)
      MeasureTheory.volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
  have haux (sgn : ℝ) (hsgn : |sgn| = 1) :
      (∫ x : ℝ in a..b, ‖id ((x : ℂ) + (sgn * T : ℂ) * Complex.I) •
          resSand (A := A) (E := E) ((x : ℂ) + (sgn * T : ℂ) * Complex.I)‖) ≤
        ‖E‖ * ∫ x : ℝ in a..b, Real.sqrt (x ^ 2 + T ^ 2) / T ^ 2 := by
    have hav : ∀ x ∈ Set.uIcc a b, ∀ i : Fin n,
        (x : ℂ) + (sgn * T : ℂ) * Complex.I ≠ (eigval hA i : ℂ) := fun x _ i heq ↦ by
      have him : sgn * T = 0 := by simpa using congrArg Complex.im heq
      rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith
    refine seg_integral_resolvent_sandwich_le hA E hab (by fun_prop) hav continuous_id hintR
      fun x _ ↦ ?_
    have hsx : (sgn * T) ^ 2 = T ^ 2 := by rw [mul_pow, ← sq_abs, hsgn]; ring
    have hres := l2_opNorm_smul_resolvent_sandwich_le hA ((x : ℂ) + (sgn * T : ℂ) * Complex.I)
      (id ((x : ℂ) + (sgn * T : ℂ) * Complex.I)) (E := E) hT fun i ↦ by
        have hsq := dist_sq_ofReal_add_mul_I x (sgn * T) (eigval hA i)
        push_cast at hsq; rw [hsq, hsx]; linarith [sq_nonneg (x - eigval hA i)]
    rw [id_eq, show (x : ℂ) + (sgn * T : ℂ) * Complex.I =
      (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I by push_cast; rfl] at hres ⊢
    rwa [norm_ofReal_add_mul_I, hsx] at hres
  refine ⟨?_, ?_⟩
  · convert haux 1 (by norm_num) using 2; ext x; simp
  · convert haux (-1) (by norm_num) using 2; ext x; simp [sub_eq_add_neg]

end PSDSeparationAndContourHelpers

section Theorem21

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma bottom_contour_numeric_six {r : ℝ} (hr : 1 ≤ r) :
    1 + (2 * Real.pi * (r - 1 / 2) + 2 * Real.log (3 * r) + 2 + 4 * Real.sqrt 2) / Real.pi ≤
      6 * r := by
  have hpi := Real.pi_gt_three; have hpi_pos := Real.pi_pos
  have hsqrt2 := Real.sqrt_two_lt_three_halves
  have hlog_sub := Real.log_le_sub_one_of_pos (by linarith : 0 < 3 * r)
  have hsplit : 1 + (2 * Real.pi * (r - 1 / 2) + 2 * Real.log (3 * r) +
        2 + 4 * Real.sqrt 2) / Real.pi =
      2 * r + (2 * Real.log (3 * r) + 2 + 4 * Real.sqrt 2) / Real.pi := by
    field_simp [hpi_pos.ne']; ring
  rw [hsplit]
  have hdiv : (2 * Real.log (3 * r) + 2 + 4 * Real.sqrt 2) / Real.pi ≤ 4 * r :=
    (div_le_iff₀ hpi_pos).mpr (by nlinarith)
  linarith

/-- **Main PSD Spectral Perturbation Bound.** For positive-semidefinite `A` and Hermitian `E` over
`𝕜` (`RCLike 𝕜`), under `4 * ‖E‖ ≤ δ_p` and `0 < δ_p`,
`‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤ 6 * ‖E‖ * (λ_{p-1} / δ_p)`. -/
theorem psd_spectral_perturbation_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      6 * ‖E‖ * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
        eigengap hA.isHermitian p hp1 hpn) := by
  let L := eigval hA.isHermitian ⟨p - 1, by omega⟩
  let δ := eigengap hA.isHermitian p hp1 hpn; let x₀ := L - δ / 2
  let u := orderedEigenbasis hA.isHermitian; let v := orderedEigenbasis (hA.isHermitian.add hE)
  have hu := isOrderedEigenbasis_orderedEigenbasis hA.isHermitian
  have hv := isOrderedEigenbasis_orderedEigenbasis (hA.isHermitian.add hE)
  have hδL : δ ≤ L := eigengap_le_eigval_of_posSemidef hA p hp1 hpn
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith
  have h_le_x₀ : -L ≤ x₀ := by linarith
  have hsplit := psd_tail_sub_truncatedSVD_eq hA hE hu hv hp1 hpn hδ hgap
  dsimp only at hsplit
  have hnorm_tri : ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      ‖E‖ + ‖((A + E) - (A + E).truncatedSVD p) - (A - A.truncatedSVD p)‖ := by
    rw [show (A + E).truncatedSVD p - A.truncatedSVD p =
      E - (((A + E) - (A + E).truncatedSVD p) - (A - A.truncatedSVD p)) by abel]
    exact norm_sub_le _ _
  have hSc_eq : Finset.univ.filter (fun i : Fin n ↦ p ≤ i.val) =
      Finset.univ.filter (fun i : Fin n ↦ eigval hA.isHermitian i ∈ Set.Ioo (-L) x₀) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo]
    refine ⟨fun hi ↦ ?_, fun ⟨_, hi⟩ ↦ ?_⟩
    · have h0 := eigval_nonneg_of_posSemidef hA i
      have hle := eigval_antitone hA.isHermitian (Fin.le_def.mpr hi : (⟨p, hpn⟩ : Fin n) ≤ i)
      have hp_eq : eigval hA.isHermitian ⟨p, hpn⟩ = L - δ := by
        dsimp [L, δ]; rw [eigengap_def]; ring
      exact ⟨by linarith, by dsimp [x₀]; linarith⟩
    · by_contra hlt; push Not at hlt
      have hle := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt) : i ≤ ⟨p - 1, by omega⟩)
      dsimp [x₀] at hi; linarith
  have hgap_Ioo : ∀ i : Fin n, δ / 2 ≤ |-L - eigval hA.isHermitian i| ∧
      δ / 2 ≤ |x₀ - eigval hA.isHermitian i| := fun i ↦ by
    have h0 := eigval_nonneg_of_posSemidef hA i
    refine ⟨by rw [abs_of_nonpos (by linarith)]; linarith, ?_⟩
    by_cases hip : i.val < p
    · have hLp := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt hip) : i ≤ ⟨p - 1, by omega⟩)
      rw [abs_of_nonpos (by dsimp [x₀]; linarith)]; dsimp [x₀]; linarith
    · have hp_le := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (not_lt.mp hip) : (⟨p, hpn⟩ : Fin n) ≤ i)
      have hx0_eq : x₀ = eigval hA.isHermitian ⟨p, hpn⟩ + δ / 2 := by
        dsimp [x₀, L, δ]; rw [eigengap_def]; ring
      rw [abs_of_nonneg (by linarith)]; linarith
  have hcontour := l2_opNorm_spectralSubsum_sub_le_two_mul_contourF1_id hA.isHermitian hE hu hv
    (a := -L) (b := x₀) (T := L) (by dsimp [x₀]; linarith) hδ (by linarith [hδL]) hgap hgap_Ioo
  dsimp only at hcontour; rw [← hSc_eq, ← hsplit.1, ← hsplit.2] at hcontour
  have hM1 : (∫ t : ℝ in (-L)..L, ‖id ((-L : ℂ) + (t : ℂ) * Complex.I) •
        resSand (A := A) (E := E) ((-L : ℂ) + (t : ℂ) * Complex.I)‖) ≤ ‖E‖ * 2 := by
    have hv1 := vert_id_integral_le hA.isHermitian E (-L) hL.le hL fun i ↦ by
      have h0 := eigval_nonneg_of_posSemidef hA i
      rw [abs_of_nonpos (by linarith)]; linarith
    simp_rw [neg_sq, Complex.ofReal_neg] at hv1
    exact hv1.trans (mul_le_mul_of_nonneg_left (bottom_left_vertical_bound hL) (norm_nonneg E))
  have hM3 := (vert_id_integral_le hA.isHermitian E x₀ hL.le (by positivity)
      fun i ↦ (hgap_Ioo i).2).trans
    (mul_le_mul_of_nonneg_left (vertical_left_segment_bound hx₀_pos.le hδ hδL) (norm_nonneg E))
  have hhor_sc := horizontal_segment_bound_Icc le_rfl h_le_x₀ (by dsimp [x₀]; linarith) hL
  obtain ⟨hM2_raw, hM4_raw⟩ := horiz_id_integral_le hA.isHermitian E h_le_x₀ hL
  have hM2 := hM2_raw.trans (mul_le_mul_of_nonneg_left hhor_sc (norm_nonneg E))
  have hM4 := hM4_raw.trans (mul_le_mul_of_nonneg_left hhor_sc (norm_nonneg E))
  let r := L / δ; have hr : 1 ≤ r := (one_le_div hδ).mpr hδL
  have hhor_le : 2 * Real.sqrt 2 * (x₀ - -L) / L ≤ 4 * Real.sqrt 2 := calc
    2 * Real.sqrt 2 * (x₀ - -L) / L ≤ 2 * Real.sqrt 2 * (2 * L) / L := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by dsimp [x₀]; linarith) (by positivity)) hL.le
    _ = 4 * Real.sqrt 2 := by field_simp [hL.ne']; ring
  have hnum_le : 2 * Real.pi * x₀ / δ + 2 * Real.log (3 * L / δ) + 2 +
        2 * Real.sqrt 2 * (x₀ - -L) / L ≤
      2 * Real.pi * (r - 1 / 2) + 2 * Real.log (3 * r) + 2 + 4 * Real.sqrt 2 := by
    have hx₀_eq : x₀ / δ = r - 1 / 2 := (div_eq_iff hδ.ne').mpr (by
      dsimp [x₀, r]; rw [sub_mul, div_mul_cancel₀ _ hδ.ne']; ring)
    rw [show 2 * Real.pi * x₀ / δ = 2 * Real.pi * (x₀ / δ) by ring, hx₀_eq,
      show 3 * L / δ = 3 * r by dsimp [r]; ring]
    linarith only [hhor_le]
  have h2F1_le : 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id (-L) x₀ L ≤
      ‖E‖ * ((2 * Real.pi * (r - 1 / 2) + 2 * Real.log (3 * r) + 2 + 4 * Real.sqrt 2) /
        Real.pi) := by
    rw [contourF1_def, rectArcIntegral_def]
    have hsum : (∫ t in (-L)..L, _) + (∫ x in (-L)..x₀, _) + (∫ t in (-L)..L, _) +
          (∫ x in (-L)..x₀, _) ≤ ‖E‖ * (2 * Real.pi * x₀ / δ + 2 * Real.log (3 * L / δ) + 2 +
            2 * Real.sqrt 2 * (x₀ - -L) / L) :=
      (add_le_add (add_le_add (add_le_add hM1 hM2) hM3) hM4).trans_eq (by ring)
    simp_rw [Complex.ofReal_neg]
    have hmul : 2 * (1 / (2 * Real.pi) * ((∫ t in (-L)..L, _) + (∫ x in (-L)..x₀, _) +
          (∫ t in (-L)..L, _) + (∫ x in (-L)..x₀, _))) ≤
        ‖E‖ * ((2 * Real.pi * x₀ / δ + 2 * Real.log (3 * L / δ) + 2 +
          2 * Real.sqrt 2 * (x₀ - -L) / L) / Real.pi) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
        (by norm_num)).trans_eq (by field_simp [Real.pi_ne_zero])
    exact hmul.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le Real.pi_pos.le)
      (norm_nonneg E))
  have hmul6 := mul_le_mul_of_nonneg_left (bottom_contour_numeric_six hr) (norm_nonneg E)
  calc ‖(A + E).truncatedSVD p - A.truncatedSVD p‖
      ≤ ‖E‖ + 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id (-L) x₀ L := by
        linarith only [hnorm_tri, hcontour]
    _ ≤ ‖E‖ * (1 + (2 * Real.pi * (r - 1 / 2) + 2 * Real.log (3 * r) + 2 +
          4 * Real.sqrt 2) / Real.pi) := by linarith only [h2F1_le]
    _ ≤ ‖E‖ * (6 * r) := hmul6
    _ = 6 * ‖E‖ * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
          eigengap hA.isHermitian p hp1 hpn) := by dsimp [r, L, δ]; ring

/-- Factor-`7` form of the main PSD spectral perturbation bound under `4 * ‖E‖ ≤ δ_p` and
`0 < δ_p`. -/
theorem psd_spectral_perturbation_bound_seven {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      7 * ‖E‖ * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
        eigengap hA.isHermitian p hp1 hpn) := by
  have h6 := psd_spectral_perturbation_bound hA hE hp1 hpn hδ hgap
  have hle : 0 ≤ ‖E‖ *
      (eigval hA.isHermitian ⟨p - 1, by omega⟩ / eigengap hA.isHermitian p hp1 hpn) :=
    mul_nonneg (norm_nonneg E)
      (div_nonneg (eigval_nonneg_of_posSemidef hA ⟨p - 1, by omega⟩) hδ.le)
  linarith

/-- Cleared-denominator unconditional form of the PSD spectral perturbation bound (no strict
`0 < δ_p` binder). -/
theorem psd_spectral_perturbation_mul_le {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    eigengap hA.isHermitian p hp1 hpn * ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      7 * ‖E‖ * eigval hA.isHermitian ⟨p - 1, by omega⟩ := by
  by_cases hδ : 0 < eigengap hA.isHermitian p hp1 hpn
  · have h7 := psd_spectral_perturbation_bound_seven hA hE hp1 hpn hδ hgap
    exact (mul_le_mul_of_nonneg_left h7 hδ.le).trans_eq (by field_simp [hδ.ne'])
  · have hδ0 : eigengap hA.isHermitian p hp1 hpn = 0 :=
      le_antisymm (not_lt.mp hδ) (eigengap_nonneg hA.isHermitian p hp1 hpn)
    have hE0 : ‖E‖ = 0 := by linarith [norm_nonneg E]
    rw [hδ0, hE0, zero_mul, mul_zero, zero_mul]

/-- Eckart–Young–Mirsky comparison form of the PSD spectral perturbation bound:
`‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤ 7 * (‖E‖ + λ_p * (‖E‖ / δ_p))`. -/
theorem psd_spectral_perturbation_eym_form {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      7 * (‖E‖ + eigval hA.isHermitian ⟨p, by omega⟩ *
        (‖E‖ / eigengap hA.isHermitian p hp1 hpn)) := by
  have h7 := psd_spectral_perturbation_bound_seven hA hE hp1 hpn hδ hgap
  have heq : 7 * ‖E‖ * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
        eigengap hA.isHermitian p hp1 hpn) =
      7 * (‖E‖ + eigval hA.isHermitian ⟨p, by omega⟩ *
        (‖E‖ / eigengap hA.isHermitian p hp1 hpn)) := by
    rw [eigval_pred_eq_eigengap_add hA.isHermitian p hp1 hpn]; field_simp [hδ.ne']
  linarith only [h7, heq]

/-- Scalar-identity tightness of the PSD spectral perturbation bound: for `E = μ • 1` (`μ > 0`,
`4 * μ ≤ δ_p`), `‖E‖ = μ` and `‖(A + E).truncatedSVD p - A.truncatedSVD p‖ = μ`. -/
theorem psd_spectral_perturbation_tight_smul_one {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    {μ : ℝ} (hμ : 0 < μ) (hgap : 4 * μ ≤ eigengap hA.isHermitian p hp1 hpn) :
    let E : Matrix (Fin n) (Fin n) 𝕜 := (μ : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)
    ‖E‖ = μ ∧ ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ = μ := by
  intro E; have hnpos : 0 < n := by omega
  let u := orderedEigenbasis hA.isHermitian
  have hu := isOrderedEigenbasis_orderedEigenbasis hA.isHermitian
  have hE : E.IsHermitian := by rw [Matrix.IsHermitian]; simp [E, Matrix.conjTranspose_smul]
  have hE_norm : ‖E‖ = μ := by
    have hdiag : E = Matrix.diagonal (fun _ : Fin n ↦ (μ : 𝕜)) := by
      ext i j; by_cases hij : i = j <;> simp [E, hij, RCLike.real_smul_eq_coe_mul]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
    rw [Pi.norm_def, Finset.sup_const Finset.univ_nonempty _, coe_nnNorm, RCLike.norm_ofReal,
      abs_of_pos hμ]
  have hgap' : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn := hE_norm ▸ hgap
  have hδ : 0 < eigengap hA.isHermitian p hp1 hpn := by linarith
  have hμ_vec : ∀ i : Fin n,
      (A + E).toEuclideanLin (u i) = ((eigval hA.isHermitian i + μ : ℝ) : 𝕜) • u i := fun i ↦ by
    have h1 : (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin (u i) = u i := by
      simp [Matrix.toEuclideanLin]
    have hE_app : E.toEuclideanLin (u i) = (μ : 𝕜) • u i := by
      change ((μ : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).toEuclideanLin (u i) = _
      rw [map_smul, LinearMap.smul_apply, h1]
    rw [map_add, LinearMap.add_apply, isOrderedEigenbasis_iff.mp hu i, hE_app,
      RCLike.ofReal_add, add_smul]
  have heigAE : ∀ i : Fin n, eigval (hA.isHermitian.add hE) i = eigval hA.isHermitian i + μ :=
    fun i ↦ eigval_eq_of_eigenbasis (hA.isHermitian.add hE) u
      (fun _ _ hab ↦ by linarith [eigval_antitone hA.isHermitian hab]) hμ_vec i
  have huAE : IsOrderedEigenbasis (hA.isHermitian.add hE) u := by
    rw [isOrderedEigenbasis_iff]; intro i; rw [heigAE i]; exact hμ_vec i
  have hsep := psd_perturbed_truncatedSVD_eq_top_subsum hA hE hu huAE hp1 hpn hδ hgap'
  dsimp only at hsep; let S := ltIdx n p
  have hdiff_eq : (A + E).truncatedSVD p - A.truncatedSVD p =
      ∑ i ∈ S, (μ : 𝕜) • outerMatrix (u i) (u i) := by
    rw [hsep.1, hsep.2.1, spectralSubsum_def, spectralSubsum_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [heigAE i, RCLike.ofReal_add, add_smul, add_sub_cancel_left]
  refine ⟨hE_norm, ?_⟩; rw [hdiff_eq, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hμ.le fun x ↦ ?_) ?_
  · change ‖(∑ i ∈ S, (μ : 𝕜) • outerMatrix (u i) (u i)).toEuclideanLin x‖ ≤ μ * ‖x‖
    have hsum_eq : (∑ i ∈ S, (μ : 𝕜) • outerMatrix (u i) (u i)).toEuclideanLin x =
        (μ : 𝕜) • ∑ i ∈ S, ⟪u i, x⟫_𝕜 • u i := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        toEuclideanLin_outerMatrix, Finset.smul_sum]
    rw [hsum_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hμ]
    refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) hμ.le
    have hpyth : ‖∑ i ∈ S, ⟪u i, x⟫_𝕜 • u i‖ ^ 2 = ∑ i ∈ S, ‖⟪u i, x⟫_𝕜‖ ^ 2 := by
      rw [← u.sum_sq_norm_inner_right (∑ i ∈ S, ⟪u i, x⟫_𝕜 • u i)]
      have hinner : ∀ k : Fin n, ‖⟪u k, ∑ i ∈ S, ⟪u i, x⟫_𝕜 • u i⟫_𝕜‖ ^ 2 =
          if k ∈ S then ‖⟪u k, x⟫_𝕜‖ ^ 2 else 0 := fun k ↦ by
        rw [inner_sum]
        have hk : ∀ i : Fin n, ⟪u k, ⟪u i, x⟫_𝕜 • u i⟫_𝕜 =
            if k = i then ⟪u i, x⟫_𝕜 else 0 := fun i ↦ by
          rw [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal k i]; split_ifs <;> simp
        simp_rw [hk]; split_ifs with hmem <;> simp [hmem]
      simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hpyth, ← u.sum_sq_norm_inner_right x]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  · let i₀ : Fin n := ⟨0, hnpos⟩
    have hi₀ : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
    have hle := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
      (∑ i ∈ S, (μ : 𝕜) • outerMatrix (u i) (u i))).le_opNorm (u i₀)
    have happ : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
        (∑ i ∈ S, (μ : 𝕜) • outerMatrix (u i) (u i))) (u i₀) = (μ : 𝕜) • u i₀ := by
      change (∑ i ∈ S, (μ : 𝕜) • outerMatrix (u i) (u i)).toEuclideanLin (u i₀) = _
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        toEuclideanLin_outerMatrix]
      have hterm : ∀ i : Fin n, (μ : 𝕜) • ⟪u i, u i₀⟫_𝕜 • u i =
          if i = i₀ then (μ : 𝕜) • u i₀ else 0 := fun i ↦ by
        rw [orthonormal_iff_ite.mp u.orthonormal i i₀]; split_ifs with hij <;> simp [hij]
      simp_rw [hterm, Finset.sum_ite_eq' _ i₀, ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim]
    rw [happ, norm_smul, RCLike.norm_ofReal, abs_of_pos hμ, u.norm_eq_one i₀] at hle
    simpa only [mul_one] using hle

end Theorem21

section GeneralFunctionalAndTheorem23

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Left vertical abscissa `x₀ = λ_{p-1} - δ_p / 2` of the canonical PSD top-spectrum contour. -/
noncomputable def psdContourX0 {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p < n) : ℝ :=
  eigval hA ⟨p - 1, by omega⟩ - eigengap hA p hp1 hpn / 2

theorem psdContourX0_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p < n) :
    psdContourX0 hA p hp1 hpn =
      eigval hA ⟨p - 1, by omega⟩ - eigengap hA p hp1 hpn / 2 := by rfl

/-- Right vertical abscissa and contour height `x₁ = T = 2 * λ_0` of the canonical PSD
top-spectrum contour. -/
noncomputable def psdContourX1 {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 0 < n) : ℝ :=
  2 * eigval hA ⟨0, hn⟩

theorem psdContourX1_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hn : 0 < n) :
    psdContourX1 hA hn = 2 * eigval hA ⟨0, hn⟩ := by rfl

/-- Supremum norm `sup_{z ∈ Γ} ‖f z‖` on the rectangular boundary `rectFrontierSet a b T`. -/
noncomputable def supNormOnRect (f : ℂ → ℂ) (a b T : ℝ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' rectFrontierSet a b T)

theorem supNormOnRect_def (f : ℂ → ℂ) (a b T : ℝ) :
    supNormOnRect f a b T = sSup ((fun z ↦ ‖f z‖) '' rectFrontierSet a b T) := by rfl

theorem supNormOnRect_nonneg (f : ℂ → ℂ) (a b T : ℝ) : 0 ≤ supNormOnRect f a b T := by
  rw [supNormOnRect_def]; exact Real.sSup_nonneg fun y ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

theorem isGreatest_norm_on_rectFrontierSet {f : ℂ → ℂ} {a b T : ℝ}
    (_hab : a ≤ b) (hT : 0 ≤ T) (hf : ContinuousOn f (rectFrontierSet a b T)) :
    IsGreatest ((fun z ↦ ‖f z‖) '' rectFrontierSet a b T) (supNormOnRect f a b T) := by
  have hcomp := (isCompact_rectFrontierSet a b T).image_of_continuousOn hf.norm
  have hmem := mem_rectFrontierSet_left (a := a) (b := b) ⟨neg_nonpos.mpr hT, hT⟩
  rw [supNormOnRect_def]
  exact hcomp.isGreatest_sSup ⟨‖f ((a : ℂ) + (0 : ℂ) * Complex.I)‖, _, hmem, rfl⟩

theorem norm_le_supNormOnRect {f : ℂ → ℂ} {a b T : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hf : ContinuousOn f (rectFrontierSet a b T))
    {z : ℂ} (hz : z ∈ rectFrontierSet a b T) :
    ‖f z‖ ≤ supNormOnRect f a b T :=
  (isGreatest_norm_on_rectFrontierSet hab hT hf).2 ⟨z, hz, rfl⟩

private lemma psdContour_basics {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn) :
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    let lam₁ := eigval hA.isHermitian ⟨0, by omega⟩
    let δ := eigengap hA.isHermitian p hp1 hpn
    0 < x₀ ∧ x₀ < x₁ ∧ δ ≤ lam₁ ∧ 0 < lam₁ ∧ 0 < x₁ ∧ δ / 2 ≤ x₁ ∧
      (∀ i : Fin n, δ / 2 ≤ |x₀ - eigval hA.isHermitian i| ∧
        δ / 2 ≤ |x₁ - eigval hA.isHermitian i|) ∧
      (∀ z ∈ rectFrontierSet x₀ x₁ x₁, ∀ i : Fin n, z ≠ (eigval hA.isHermitian i : ℂ)) ∧
      Finset.univ.filter (fun i : Fin n ↦ eigval hA.isHermitian i ∈ Set.Ioo x₀ x₁) =
        ltIdx n p := by
  intro x₀ x₁ lam₁ δ
  have hlam0 := eigval_antitone hA.isHermitian
    (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, by omega⟩ : Fin n) ≤ ⟨p - 1, by omega⟩)
  have hδ_lam₁ : δ ≤ lam₁ := (eigengap_le_eigval_of_posSemidef hA p hp1 hpn).trans hlam0
  have hlam1_pos : 0 < lam₁ := lt_of_lt_of_le hδ hδ_lam₁
  have hx₁_eq : x₁ = 2 * lam₁ := psdContourX1_def _ _
  have hx₁_pos : 0 < x₁ := by rw [hx₁_eq]; positivity
  have hx₀_eq' : x₀ = eigval hA.isHermitian ⟨p, hpn⟩ + δ / 2 := by
    change psdContourX0 hA.isHermitian p hp1 hpn = _
    rw [psdContourX0_def, eigval_pred_eq_eigengap_add hA.isHermitian p hp1 hpn]; dsimp [δ]; ring
  have hx₀_pos : 0 < x₀ := by linarith [eigval_nonneg_of_posSemidef hA ⟨p, hpn⟩]
  have hx₀x₁ : x₀ < x₁ := by
    change psdContourX0 hA.isHermitian p hp1 hpn < _; rw [psdContourX0_def, hx₁_eq]; linarith
  have hgap : ∀ i : Fin n, δ / 2 ≤ |x₀ - eigval hA.isHermitian i| ∧
      δ / 2 ≤ |x₁ - eigval hA.isHermitian i| := fun i ↦ by
    have hi_top := eigval_antitone hA.isHermitian
      (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, by omega⟩ : Fin n) ≤ i)
    refine ⟨?_, by rw [abs_of_nonneg (by rw [hx₁_eq]; linarith), hx₁_eq]; linarith⟩
    by_cases hip : i.val < p
    · have hle := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt hip) : i ≤ ⟨p - 1, by omega⟩)
      have hx₀_eq := psdContourX0_def hA.isHermitian p hp1 hpn
      rw [abs_of_nonpos (by change psdContourX0 _ _ _ _ - _ ≤ 0; linarith)]; linarith
    · have hle := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (not_lt.mp hip) : (⟨p, hpn⟩ : Fin n) ≤ i)
      rw [abs_of_nonneg (by linarith)]; linarith
  have havoid : ∀ z ∈ rectFrontierSet x₀ x₁ x₁, ∀ i : Fin n,
      z ≠ (eigval hA.isHermitian i : ℂ) := by
    intro z hz i heq; rw [rectFrontierSet_def] at hz
    rcases hz with ((⟨t, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨t, _, rfl⟩) | ⟨x, _, rfl⟩
    · have hre := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
      have hg := (hgap i).1; rw [← hre, sub_self, abs_zero] at hg; linarith
    · have him := congrArg Complex.im heq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
      linarith
    · have hre := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
      have hg := (hgap i).2; rw [← hre, sub_self, abs_zero] at hg; linarith
    · have him := congrArg Complex.im heq
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at him
      linarith
  have hS : Finset.univ.filter (fun i : Fin n ↦ eigval hA.isHermitian i ∈ Set.Ioo x₀ x₁) =
      ltIdx n p := by
    ext i; simp only [ltIdx, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo]
    refine ⟨fun ⟨hx₀, _⟩ ↦ ?_, fun hip ↦ ?_⟩
    · by_contra hlt
      have hle := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (not_lt.mp hlt) : (⟨p, hpn⟩ : Fin n) ≤ i)
      linarith
    · have hle := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt hip) : i ≤ ⟨p - 1, by omega⟩)
      have htop := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, by omega⟩ : Fin n) ≤ i)
      have hx₀_eq := psdContourX0_def hA.isHermitian p hp1 hpn
      exact ⟨by linarith, by rw [hx₁_eq]; linarith⟩
  exact ⟨hx₀_pos, hx₀x₁, hδ_lam₁, hlam1_pos, hx₁_pos, by rw [hx₁_eq]; linarith, hgap, havoid, hS⟩

/-- **Constant-`1` contour functional bound:** `F₁(1) ≤ 2 * ‖E‖ / δ_p` on the canonical PSD
top-spectrum rectangle `[x₀, x₁] × [-x₁, x₁]`. -/
theorem psd_contourF1_one_le {A E : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) (hδ : 0 < eigengap hA.isHermitian p hp1 hpn) :
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    contourF1 (toComplexMatrix A) (toComplexMatrix E) (fun _ ↦ 1) x₀ x₁ x₁ ≤
      2 * ‖E‖ / eigengap hA.isHermitian p hp1 hpn := by
  intro x₀ x₁
  set δ := eigengap hA.isHermitian p hp1 hpn; set lam₁ := eigval hA.isHermitian ⟨0, by omega⟩
  obtain ⟨hx₀_pos, hx₀x₁, hδ_le_lam₁, hlam₁_pos, hx₁_pos, _, hgap, havoid, _⟩ :=
    psdContour_basics hA hp1 hpn hδ
  have hx₁_eq : x₁ = 2 * lam₁ := psdContourX1_def _ _
  have hvert (c d : ℝ) (hd : 0 < d)
      (hc : ∀ t ∈ Set.uIcc (-x₁) x₁, ∀ i : Fin n,
        (c : ℂ) + (t : ℂ) * Complex.I ≠ (eigval hA.isHermitian i : ℂ))
      (hg : ∀ i : Fin n, d ≤ |c - eigval hA.isHermitian i|) :
      (∫ t : ℝ in (-x₁)..x₁,
          ‖(1 : ℂ) • resSand (A := A) (E := E) ((c : ℂ) + (t : ℂ) * Complex.I)‖) ≤
        ‖E‖ * (Real.pi / d) := by
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ 1 / (t ^ 2 + d ^ 2))
        MeasureTheory.volume (-x₁) x₁ :=
      (continuous_const.div (by fun_prop) fun t ↦
        (by positivity : t ^ 2 + d ^ 2 ≠ 0)).intervalIntegrable (-x₁) x₁
    refine (seg_integral_resolvent_sandwich_le hA.isHermitian E (by linarith) (by fun_prop) hc
      continuous_const hinv_int fun t _ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hd hx₁_pos.le) (norm_nonneg E))
    have hres := l2_opNorm_smul_resolvent_sandwich_le hA.isHermitian
      ((c : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) (E := E)
      (Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + d ^ 2)) fun i ↦ by
        rw [Real.sq_sqrt (by positivity), dist_sq_ofReal_add_mul_I]
        have hsq : d ^ 2 ≤ (c - eigval hA.isHermitian i) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ hd.le (hg i) 2
        linarith
    rwa [norm_one, Real.sq_sqrt (by positivity)] at hres
  have hM1 : _ ≤ ‖E‖ * (2 * Real.pi / δ) := (hvert x₀ (δ / 2) (by positivity)
    (fun t ht i ↦ havoid _ (mem_rectFrontierSet_left
      (by rwa [Set.uIcc_of_le (by linarith : -x₁ ≤ x₁)] at ht)) i)
    fun i ↦ (hgap i).1).trans_eq (by ring)
  have hM3 := hvert x₁ lam₁ hlam₁_pos
    (fun t ht i ↦ havoid _ (mem_rectFrontierSet_right
      (by rwa [Set.uIcc_of_le (by linarith : -x₁ ≤ x₁)] at ht)) i)
    fun i ↦ by
      have hi_top := eigval_antitone hA.isHermitian
        (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, by omega⟩ : Fin n) ≤ i)
      rw [abs_of_nonneg (by rw [hx₁_eq]; linarith), hx₁_eq]; linarith
  have hdiv_le : (x₁ - x₀) / x₁ ^ 2 ≤ 1 / (2 * lam₁) := calc
    (x₁ - x₀) / x₁ ^ 2 ≤ (2 * lam₁) / (2 * lam₁) ^ 2 := by
          rw [hx₁_eq]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / (2 * lam₁) := by field_simp [hlam₁_pos.ne']
  have hM2_M4_aux : ∀ sgn : ℝ, |sgn| = 1 →
      (∫ x : ℝ in x₀..x₁, ‖(1 : ℂ) •
          resSand (A := A) (E := E) ((x : ℂ) + (sgn * x₁ : ℂ) * Complex.I)‖) ≤
        ‖E‖ * (1 / (2 * lam₁)) := fun sgn hsgn ↦ by
    have hav : ∀ x ∈ Set.uIcc x₀ x₁, ∀ i : Fin n,
        (x : ℂ) + (sgn * x₁ : ℂ) * Complex.I ≠ (eigval hA.isHermitian i : ℂ) :=
      fun x _ i heq ↦ by
        have him : sgn * x₁ = 0 := by simpa using congrArg Complex.im heq
        rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith
    refine (seg_integral_resolvent_sandwich_le hA.isHermitian E hx₀x₁.le (by fun_prop) hav
      continuous_const (ψ := fun _ : ℝ ↦ 1 / x₁ ^ 2)
      (continuous_const.intervalIntegrable x₀ x₁) fun x _ ↦ ?_).trans ?_
    · have hres := l2_opNorm_smul_resolvent_sandwich_le hA.isHermitian
        ((x : ℂ) + (sgn * x₁ : ℂ) * Complex.I) (1 : ℂ) (E := E) hx₁_pos fun i ↦ by
          have hsx : (sgn * x₁) ^ 2 = x₁ ^ 2 := by rw [mul_pow, ← sq_abs, hsgn]; ring
          have hsq := dist_sq_ofReal_add_mul_I x (sgn * x₁) (eigval hA.isHermitian i)
          push_cast at hsq; rw [hsq, hsx]; linarith [sq_nonneg (x - eigval hA.isHermitian i)]
      simpa [one_div] using hres
    · rw [const_one_horizontal_bound hx₀x₁.le hx₁_pos]
      exact mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg E)
  have hM2 : (∫ x : ℝ in x₀..x₁,
        ‖(1 : ℂ) • resSand (A := A) (E := E) ((x : ℂ) + (x₁ : ℂ) * Complex.I)‖) ≤
      ‖E‖ * (1 / (2 * lam₁)) := by convert hM2_M4_aux 1 (by norm_num) using 2; ext x; simp
  have hM4 : (∫ x : ℝ in x₀..x₁,
        ‖(1 : ℂ) • resSand (A := A) (E := E) ((x : ℂ) - (x₁ : ℂ) * Complex.I)‖) ≤
      ‖E‖ * (1 / (2 * lam₁)) := by
    convert hM2_M4_aux (-1) (by norm_num) using 2; ext x; simp [sub_eq_add_neg]
  have hnum_le : 2 * Real.pi / δ + (Real.pi + 1 / 2 + 1 / 2) / lam₁ ≤ 4 * Real.pi / δ := by
    have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have h1 : (Real.pi + 1 / 2 + 1 / 2) / lam₁ ≤ (Real.pi + 1 / 2 + 1 / 2) / δ :=
      div_le_div_of_nonneg_left (by linarith) hδ hδ_le_lam₁
    have h2 : (Real.pi + 1 / 2 + 1 / 2) / δ ≤ 2 * Real.pi / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    linarith [show 2 * Real.pi / δ + 2 * Real.pi / δ = 4 * Real.pi / δ by ring]
  rw [contourF1_def, rectArcIntegral_def]
  have hsum : (∫ t in (-x₁)..x₁, _) + (∫ x in x₀..x₁, _) + (∫ t in (-x₁)..x₁, _) +
        (∫ x in x₀..x₁, _) ≤ ‖E‖ * (4 * Real.pi / δ) := calc
    _ ≤ ‖E‖ * (2 * Real.pi / δ) + ‖E‖ * (1 / (2 * lam₁)) +
        ‖E‖ * (Real.pi / lam₁) + ‖E‖ * (1 / (2 * lam₁)) :=
      add_le_add (add_le_add (add_le_add hM1 hM2) hM3) hM4
    _ = ‖E‖ * (2 * Real.pi / δ + (Real.pi + 1 / 2 + 1 / 2) / lam₁) := by ring
    _ ≤ ‖E‖ * (4 * Real.pi / δ) := mul_le_mul_of_nonneg_left hnum_le (norm_nonneg E)
  calc (1 / (2 * Real.pi)) * _ ≤ (1 / (2 * Real.pi)) * (‖E‖ * (4 * Real.pi / δ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ‖E‖ / δ := by field_simp [Real.pi_ne_zero]; ring

/-- **Continuous-integrand contour functional bound:**
`F₁(f) ≤ supNormOnRect f x₀ x₁ x₁ * (2 * ‖E‖ / δ_p)` for continuous `f` on the boundary. -/
theorem remark_contourF1_general_le {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    {f : ℂ → ℂ}
    (hf : ContinuousOn f (rectFrontierSet
      (psdContourX0 hA.isHermitian p hp1 hpn)
      (psdContourX1 hA.isHermitian (by omega))
      (psdContourX1 hA.isHermitian (by omega)))) :
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    contourF1 (toComplexMatrix A) (toComplexMatrix E) f x₀ x₁ x₁ ≤
      supNormOnRect f x₀ x₁ x₁ * (2 * ‖E‖ / eigengap hA.isHermitian p hp1 hpn) := by
  intro x₀ x₁
  obtain ⟨_, hx₀x₁, _, _, hx₁_pos, _, _, havoid, _⟩ := psdContour_basics hA hp1 hpn hδ
  have h1 := contourF1_le_mul_contourF1_one (E := E) hA.isHermitian hx₀x₁.le hx₁_pos.le hf havoid
    fun z hz ↦ norm_le_supNormOnRect hx₀x₁.le hx₁_pos.le hf hz
  exact h1.trans (mul_le_mul_of_nonneg_left (psd_contourF1_one_le (E := E) hA hp1 hpn hδ)
    (supNormOnRect_nonneg f x₀ x₁ x₁))

/-- **General Functional PSD Spectral Perturbation Bound.** For any entire function `f : ℂ → ℂ`,
positive-semidefinite `A`, and Hermitian `E` under `4 * ‖E‖ ≤ δ_p` and `0 < δ_p`,
`‖f_p(A + E) - f_p(A)‖ ≤ 4 * (supNormOnRect f x₀ x₁ x₁ * (‖E‖ / δ_p))`. -/
theorem psd_general_functional_perturbation_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    ‖spectralTrunc (hA.isHermitian.add hE) f p - spectralTrunc hA.isHermitian f p‖ ≤
      4 * (supNormOnRect f x₀ x₁ x₁ * (‖E‖ / eigengap hA.isHermitian p hp1 hpn)) := by
  intro x₀ x₁
  obtain ⟨_, hx₀x₁, _, _, _, hδx₁, hgap_Ioo, _, hS_eq⟩ := psdContour_basics hA hp1 hpn hδ
  have htrA := spectralTrunc_eq_of_isOrderedEigenbasis hA.isHermitian f p
    (isOrderedEigenbasis_orderedEigenbasis hA.isHermitian) (Or.inr (Or.inr ⟨hp1, hpn, hδ⟩))
  have htrAE := spectralTrunc_eq_of_isOrderedEigenbasis (hA.isHermitian.add hE) f p
    (isOrderedEigenbasis_orderedEigenbasis (hA.isHermitian.add hE))
    (Or.inr (Or.inr ⟨hp1, hpn, eigengap_add_pos hA.isHermitian hE hp1 hpn hδ hgap⟩))
  have hsub := l2_opNorm_spectralSubsum_f_sub_le_two_mul_contourF1 hA.isHermitian hE
    (isOrderedEigenbasis_orderedEigenbasis hA.isHermitian)
    (isOrderedEigenbasis_orderedEigenbasis (hA.isHermitian.add hE))
    hx₀x₁ hδ hδx₁ hgap hf hgap_Ioo
  dsimp only at hsub; rw [hS_eq, ← htrA, ← htrAE] at hsub
  have hrem := remark_contourF1_general_le (E := E) hA hp1 hpn hδ hf.continuous.continuousOn
  dsimp only at hrem
  exact (hsub.trans (mul_le_mul_of_nonneg_left hrem (by positivity))).trans_eq (by ring)

private lemma spectralTrunc_pow_eq_toComplexMatrix_truncatedSVD {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : M.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hgap : 0 < eigengap hM p hp1 hpn)
    (hsep_abs : ∀ i j : Fin n, i.val < p → p ≤ j.val → |eigval hM j| < eigval hM i)
    (k : ℕ) (hk : 1 ≤ k) :
    spectralTrunc hM (fun z ↦ z ^ k) p = toComplexMatrix ((M ^ k).truncatedSVD p) := by
  let u := orderedEigenbasis hM; have hu := isOrderedEigenbasis_orderedEigenbasis hM
  have hpow_vec : ∀ m : ℕ, ∀ i : Fin n,
      (M ^ m).toEuclideanLin (u i) = ((eigval hM i ^ m : ℝ) : 𝕜) • u i := by
    intro m i; induction m with
    | zero => simp [Matrix.toEuclideanLin]
    | succ m ihm =>
      rw [pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change M.toEuclideanLin ((M ^ m).toEuclideanLin (u i)) = _
      rw [ihm, map_smul, (isOrderedEigenbasis_iff.mp hu) i, smul_smul, pow_succ',
        RCLike.ofReal_mul, mul_comm]
  let S := ltIdx n p; let σ := Tuple.sort (fun i : Fin n ↦ -(eigval hM i ^ k))
  let w : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) := u.reindex σ.symm
  have hanti : Antitone (fun i : Fin n ↦ eigval hM (σ i) ^ k) := fun _ _ hab ↦
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i : Fin n ↦ -(eigval hM i ^ k)) hab)
  have hw_vec : ∀ i : Fin n,
      (M ^ k).toEuclideanLin (w i) = ((eigval hM (σ i) ^ k : ℝ) : 𝕜) • w i := fun i ↦ by
    simpa [w] using hpow_vec k (σ i)
  have heig_pow : ∀ i : Fin n, eigval (hM.pow k) i = eigval hM (σ i) ^ k := fun i ↦
    eigval_eq_of_eigenbasis (hM.pow k) w hanti hw_vec i
  have hw_pow : IsOrderedEigenbasis (hM.pow k) w := by
    rw [isOrderedEigenbasis_iff]; intro i; rw [heig_pow i]; exact hw_vec i
  let T : Finset (Fin n) := S.map σ.symm.toEmbedding
  have hmemT : ∀ i : Fin n, i ∈ T ↔ σ i ∈ S := fun i ↦ by
    simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ by subst heq; simpa using ha, fun hσ ↦ ⟨σ i, hσ, by simp⟩⟩
  have hsep : ∀ i ∈ T, ∀ j ∉ T, |eigval (hM.pow k) j| < |eigval (hM.pow k) i| := by
    intro i hi j hj
    have hlt_abs := hsep_abs (σ i) (σ j) (Finset.mem_filter.mp ((hmemT i).mp hi)).2
      (not_lt.mp fun hlt ↦ hj ((hmemT j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)))
    rw [heig_pow i, heig_pow j, abs_pow, abs_pow,
      abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hlt_abs)]
    exact pow_lt_pow_left₀ hlt_abs (abs_nonneg _) (by omega)
  have hsvd := truncatedSVD_eq_spectralSubsum_of_gap (hM.pow k) hw_pow
    ((Finset.card_map _).trans (topFinset_card hpn)) hsep
  have htr := spectralTrunc_eq_of_isOrderedEigenbasis hM (fun z ↦ z ^ k) p hu
    (Or.inr (Or.inr ⟨hp1, hpn, hgap⟩))
  rw [hsvd, spectralSubsum_def, toComplexMatrix_sum, htr]
  refine Finset.sum_bij (fun a _ ↦ σ.symm a)
    (fun a ha ↦ (hmemT _).mpr (by simpa [S, ltIdx] using ha))
    (fun _ _ _ _ h ↦ σ.symm.injective h)
    (fun b hb ↦ ⟨σ b, by simpa [S, ltIdx] using (hmemT b).mp hb, by simp⟩) fun a _ ↦ ?_
  rw [toComplexMatrix_smul_ofReal, heig_pow (σ.symm a), Equiv.apply_symm_apply, Complex.ofReal_pow]
  simp [w, u]

/-- **Cubic Functional Perturbation Bound:** for `f(z) = z ^ 3`, under `hA : A.PosSemidef`,
`hE : E.IsHermitian`, `4 * ‖E‖ ≤ δ_p`, and `0 < δ_p`:
1. `supNormOnRect (fun z ↦ z ^ 3) x₀ x₁ x₁ ≤ 64 * ‖A‖ ^ 3`,
2. `spectralTrunc` of `z ^ 3` equals `toComplexMatrix ((A ^ 3).truncatedSVD p)` (and for `A + E`),
3. `‖((A + E) ^ 3).truncatedSVD p - (A ^ 3).truncatedSVD p‖ ≤ 256 * ‖A‖ ^ 3 * (‖E‖ / δ_p)`. -/
theorem psd_cubic_perturbation_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    supNormOnRect (fun z : ℂ ↦ z ^ 3) x₀ x₁ x₁ ≤ 64 * ‖A‖ ^ 3 ∧
      spectralTrunc hA.isHermitian (fun z : ℂ ↦ z ^ 3) p =
        toComplexMatrix ((A ^ 3).truncatedSVD p) ∧
      spectralTrunc (hA.isHermitian.add hE) (fun z : ℂ ↦ z ^ 3) p =
        toComplexMatrix (((A + E) ^ 3).truncatedSVD p) ∧
      ‖((A + E) ^ 3).truncatedSVD p - (A ^ 3).truncatedSVD p‖ ≤
        256 * ‖A‖ ^ 3 * (‖E‖ / eigengap hA.isHermitian p hp1 hpn) := by
  intro x₀ x₁
  obtain ⟨_, hx₀x₁, _, _, hx₁_pos, _, _, _, _⟩ := psdContour_basics hA hp1 hpn hδ
  have hx₁_pos' : 0 ≤ x₁ := hx₁_pos.le
  have hx₁_eq : x₁ = 2 * ‖A‖ := by
    change psdContourX1 hA.isHermitian (by omega) = 2 * ‖A‖
    rw [psdContourX1_def, l2_opNorm_eq_eigval_zero_of_posSemidef hA (by omega)]
  have hsup : supNormOnRect (fun z : ℂ ↦ z ^ 3) x₀ x₁ x₁ ≤ 64 * ‖A‖ ^ 3 := by
    rw [supNormOnRect_def]; refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨z, hz, rfl⟩
    have hre_im : |z.re| ≤ x₁ ∧ |z.im| ≤ x₁ := by
      rw [rectFrontierSet_def] at hz
      rcases hz with ((⟨t, ht, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨x, hx, rfl⟩
      · exact ⟨by simpa [abs_le] using ⟨by linarith, hx₀x₁.le⟩, by simpa [abs_le] using ht⟩
      · exact ⟨by simpa [abs_le] using ⟨by linarith [hx.1], hx.2⟩,
          by simpa using (abs_of_nonneg hx₁_pos').le⟩
      · exact ⟨by simpa using (abs_of_nonneg hx₁_pos').le, by simpa [abs_le] using ht⟩
      · exact ⟨by simpa [abs_le] using ⟨by linarith [hx.1], hx.2⟩,
          by simpa using (abs_of_nonneg hx₁_pos').le⟩
    have hz_bound : ‖z‖ ≤ 4 * ‖A‖ := calc
      ‖z‖ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := by
          simpa [Complex.re_add_im] using norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
      _ = |z.re| + |z.im| := by simp
      _ ≤ x₁ + x₁ := add_le_add hre_im.1 hre_im.2
      _ = 4 * ‖A‖ := by rw [hx₁_eq]; ring
    dsimp only; rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz_bound 3).trans_eq (by ring)
  obtain ⟨hsepA, hsepAE⟩ := psd_perturbed_abs_eigval_sep hA hE hp1 hpn hδ hgap
  have htrA := spectralTrunc_pow_eq_toComplexMatrix_truncatedSVD hA.isHermitian hp1 hpn hδ hsepA 3
    (by omega)
  have htrAE := spectralTrunc_pow_eq_toComplexMatrix_truncatedSVD (hA.isHermitian.add hE) hp1 hpn
    (eigengap_add_pos hA.isHermitian hE hp1 hpn hδ hgap) hsepAE 3 (by omega)
  refine ⟨hsup, htrA, htrAE, ?_⟩
  have hgen := psd_general_functional_perturbation_bound hA hE hp1 hpn hδ hgap
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ z ^ 3)
  dsimp only at hgen; rw [htrA, htrAE, ← toComplexMatrix_sub, l2_opNorm_toComplexMatrix] at hgen
  have hdiv0 : 0 ≤ ‖E‖ / eigengap hA.isHermitian p hp1 hpn := div_nonneg (norm_nonneg E) hδ.le
  exact (hgen.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsup hdiv0)
    (by positivity))).trans_eq (by ring)

end GeneralFunctionalAndTheorem23

section InteractionBoundAndTheorem22

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma topContour_M2_M3_M4_bounds {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn) :
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    (∫ x : ℝ in x₀..x₁, ‖id ((x : ℂ) + (x₁ : ℂ) * Complex.I) •
        resSand (A := A) (E := E) ((x : ℂ) + (x₁ : ℂ) * Complex.I)‖) ≤ ‖E‖ * Real.sqrt 2 ∧
    (∫ t : ℝ in (-x₁)..x₁, ‖id ((x₁ : ℂ) + (t : ℂ) * Complex.I) •
        resSand (A := A) (E := E) ((x₁ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      ‖E‖ * (2 * Real.sqrt 2 * Real.pi) ∧
    (∫ x : ℝ in x₀..x₁, ‖id ((x : ℂ) - (x₁ : ℂ) * Complex.I) •
        resSand (A := A) (E := E) ((x : ℂ) - (x₁ : ℂ) * Complex.I)‖) ≤
      ‖E‖ * Real.sqrt 2 := by
  intro x₀ x₁; set lam₁ := eigval hA.isHermitian ⟨0, by omega⟩
  obtain ⟨hx₀_pos, hx₀x₁, _, hlam₁_pos, hx₁_pos, _, _, _, _⟩ := psdContour_basics hA hp1 hpn hδ
  have hx₁_eq : x₁ = 2 * lam₁ := psdContourX1_def _ _
  have hgap1 : ∀ i : Fin n, lam₁ ≤ |x₁ - eigval hA.isHermitian i| := fun i ↦ by
    have hi_top := eigval_antitone hA.isHermitian
      (Fin.le_def.mpr (Nat.zero_le i.val) : (⟨0, by omega⟩ : Fin n) ≤ i)
    rw [abs_of_nonneg (by rw [hx₁_eq]; linarith), hx₁_eq]; linarith
  have hM3 : _ ≤ ‖E‖ * (2 * Real.sqrt 2 * Real.pi) :=
    (vert_id_integral_le hA.isHermitian E x₁ hx₁_pos.le hlam₁_pos hgap1).trans
      ((mul_le_mul_of_nonneg_left (vertical_right_segment_sharp_bound hlam₁_pos hx₁_pos.le)
        (norm_nonneg E)).trans_eq (by
          change ‖E‖ * (Real.sqrt 2 * Real.pi * x₁ / lam₁) = _
          rw [hx₁_eq, ← mul_assoc (Real.sqrt 2 * Real.pi) 2 lam₁,
            mul_div_cancel_right₀ _ hlam₁_pos.ne']; ring))
  have hhor_le : Real.sqrt 2 * (x₁ - x₀) / x₁ ≤ Real.sqrt 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      hx₁_pos.le).trans_eq (mul_div_cancel_right₀ (Real.sqrt 2) hx₁_pos.ne')
  have hhb := (horizontal_segment_bound hx₀_pos.le hx₀x₁.le le_rfl hx₁_pos).trans hhor_le
  obtain ⟨hM2_raw, hM4_raw⟩ := horiz_id_integral_le hA.isHermitian E hx₀x₁.le hx₁_pos
  exact ⟨hM2_raw.trans (mul_le_mul_of_nonneg_left hhb (norm_nonneg E)), hM3,
    hM4_raw.trans (mul_le_mul_of_nonneg_left hhb (norm_nonneg E))⟩

private lemma psd_interaction_contour_small_s {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hs : eigval hA.isHermitian ⟨0, by omega⟩ / eigengap hA.isHermitian p hp1 hpn ≤ 2) :
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    let lam₁ := eigval hA.isHermitian ⟨0, by omega⟩
    let δ := eigengap hA.isHermitian p hp1 hpn
    2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id x₀ x₁ x₁ ≤
      12 * ‖E‖ * Real.log (6 * lam₁ / δ) := by
  intro x₀ x₁ lam₁ δ
  obtain ⟨hx₀_pos, _, hδ_le_lam₁, _, hx₁_pos, _, hgap, _, _⟩ := psdContour_basics hA hp1 hpn hδ
  have hx₁_eq : x₁ = 2 * lam₁ := psdContourX1_def _ _
  have hM1 := (vert_id_integral_le hA.isHermitian E x₀ hx₁_pos.le (by positivity)
      fun i ↦ (hgap i).1).trans
    (mul_le_mul_of_nonneg_left (vertical_left_segment_bound hx₀_pos.le hδ (by linarith))
      (norm_nonneg E))
  obtain ⟨hM2, hM3, hM4⟩ := topContour_M2_M3_M4_bounds (E := E) hA hp1 hpn hδ
  set s := lam₁ / δ
  have hx₀_le_s : x₀ / δ ≤ s := div_le_div_of_nonneg_right (by
    have := eigval_antitone hA.isHermitian
      (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, by omega⟩ : Fin n) ≤ ⟨p - 1, by omega⟩)
    change psdContourX0 hA.isHermitian p hp1 hpn ≤ lam₁; rw [psdContourX0_def]; linarith) hδ.le
  have hlog_eq : 3 * x₁ / δ = 6 * s := by dsimp [s]; rw [hx₁_eq]; ring
  have hs1 : 1 ≤ s := (one_le_div hδ).mpr hδ_le_lam₁
  have hF1_eq : contourF1 (toComplexMatrix A) (toComplexMatrix E) id x₀ x₁ x₁ ≤
      ‖E‖ * ((2 * Real.pi + 4 * Real.log 6 + 2 * Real.sqrt 2 + 2 * Real.pi * s +
        4 * Real.log (6 * s)) / (2 * Real.pi)) := by
    rw [contourF1_def, rectArcIntegral_def]
    have hsum1 : 2 * Real.pi * x₀ / δ + 2 * Real.log (3 * x₁ / δ) + Real.sqrt 2 +
          2 * Real.sqrt 2 * Real.pi + Real.sqrt 2 ≤ 2 * Real.pi + 4 * Real.log 6 +
          2 * Real.sqrt 2 + 2 * Real.pi * s + 4 * Real.log (6 * s) := by
      have hterm1 : 2 * Real.pi * x₀ / δ ≤ 2 * Real.pi * s := by
        rw [show 2 * Real.pi * x₀ / δ = 2 * Real.pi * (x₀ / δ) by ring]
        exact mul_le_mul_of_nonneg_left hx₀_le_s (by positivity)
      have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
      have hsqrt2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hlog6_lo : 1.7917 < Real.log 6 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hlog_pos := Real.log_nonneg (by linarith : 1 ≤ 6 * s); rw [hlog_eq]; nlinarith
    have hsum_all : (∫ t in (-x₁)..x₁, _) + (∫ x in x₀..x₁, _) + (∫ t in (-x₁)..x₁, _) +
          (∫ x in x₀..x₁, _) ≤ ‖E‖ * (2 * Real.pi + 4 * Real.log 6 + 2 * Real.sqrt 2 +
            2 * Real.pi * s + 4 * Real.log (6 * s)) :=
      ((add_le_add (add_le_add (add_le_add hM1 hM2) hM3) hM4).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hsum1 (norm_nonneg E))
    exact (mul_le_mul_of_nonneg_left hsum_all (by positivity : 0 ≤ 1 / (2 * Real.pi))).trans_eq
      (by ring)
  have hcomb := (symm_contour_numeric_bound (by linarith : 1 / 2 ≤ s) (by linarith : 0 ≤ s)).trans
    (psd_interaction_contour_numeric_small_s (by linarith) hs)
  have h12 : 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id x₀ x₁ x₁ ≤
      12 * ‖E‖ * Real.log (6 * s) := by
    have := mul_le_mul_of_nonneg_left hcomb (norm_nonneg E); linarith only [hF1_eq, this]
  simpa only [s, mul_div_assoc'] using h12

private noncomputable def threeBlockTerm {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (x₀ : ℝ) (p₁ : Fin n × Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (((x₀ : ℂ) + (t : ℂ) * Complex.I) /
      ((((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.1 : ℂ)) *
        (((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.2 : ℂ)))) •
    toComplexMatrix (outerMatrix (u p₁.1) (u p₁.1) * E * outerMatrix (u p₁.2) (u p₁.2))

private lemma psd_interaction_M1_split {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) {x₀ x₁ : ℝ} (hx₁ : 0 < x₁) (r : ℕ)
    (havoid : ∀ z ∈ rectFrontierSet x₀ x₁ x₁, ∀ i : Fin n, z ≠ (eigval hA i : ℂ)) :
    let P := ltIdx n r; let Q := geIdx n r
    (∀ S : Finset (Fin n × Fin n), IntervalIntegrable
        (fun t : ℝ ↦ ‖∑ p₁ ∈ S, threeBlockTerm hA E u x₀ p₁ t‖) MeasureTheory.volume (-x₁) x₁) ∧
      (∫ t : ℝ in (-x₁)..x₁, ‖id ((x₀ : ℂ) + (t : ℂ) * Complex.I) •
          resSand (A := A) (E := E) ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
        (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ P ×ˢ P, threeBlockTerm hA E u x₀ p₁ t‖) +
          (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ Q ×ˢ Q, threeBlockTerm hA E u x₀ p₁ t‖) +
          (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ P ×ˢ Q ∪ Q ×ˢ P, threeBlockTerm hA E u x₀ p₁ t‖) := by
  intro P Q
  have hdisjPQ : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hQ ↦
    absurd ((Finset.mem_filter.mp hi).2.trans_le (Finset.mem_filter.mp hQ).2) (lt_irrefl _)
  have hint_sum (S : Finset (Fin n × Fin n)) : IntervalIntegrable
      (fun t : ℝ ↦ ‖∑ p₁ ∈ S, threeBlockTerm hA E u x₀ p₁ t‖) MeasureTheory.volume (-x₁) x₁ := by
    have hc : ContinuousOn (fun t : ℝ ↦ ∑ p₁ ∈ S, threeBlockTerm hA E u x₀ p₁ t)
        (Set.Icc (-x₁) x₁) := continuousOn_finset_sum _ fun p₁ _ ↦ ContinuousOn.smul
      ((by fun_prop : Continuous fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I).continuousOn.div
        (((by fun_prop : Continuous _).continuousOn.sub continuousOn_const).mul
          ((by fun_prop : Continuous _).continuousOn.sub continuousOn_const))
        fun t ht ↦ mul_ne_zero (sub_ne_zero.mpr (havoid _ (mem_rectFrontierSet_left ht) p₁.1))
          (sub_ne_zero.mpr (havoid _ (mem_rectFrontierSet_left ht) p₁.2))) continuousOn_const
    exact (hc.norm.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  refine ⟨hint_sum, ?_⟩
  have hcR : ContinuousOn (fun t : ℝ ↦
      matResolvent (toComplexMatrix A) ((x₀ : ℂ) + (t : ℂ) * Complex.I)) (Set.uIcc (-x₁) x₁) :=
    (continuousOn_matResolvent_of_avoid hA havoid).comp
      (by fun_prop : Continuous fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I).continuousOn
      fun t ht ↦ mem_rectFrontierSet_left (by rwa [Set.uIcc_of_le (by linarith)] at ht)
  have hintL : IntervalIntegrable (fun t : ℝ ↦ ‖id ((x₀ : ℂ) + (t : ℂ) * Complex.I) •
      resSand (A := A) (E := E) ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-x₁) x₁ :=
    (((by fun_prop : Continuous fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I).continuousOn.smul
      ((hcR.mul continuousOn_const).mul hcR)).norm).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (by linarith) hintL
    (((hint_sum (P ×ˢ P)).add (hint_sum (Q ×ˢ Q))).add (hint_sum (P ×ˢ Q ∪ Q ×ˢ P)))
    fun t ht ↦ by
      have hexp : id ((x₀ : ℂ) + (t : ℂ) * Complex.I) •
          resSand (A := A) (E := E) ((x₀ : ℂ) + (t : ℂ) * Complex.I) =
          ∑ p₁ ∈ (Finset.univ : Finset (Fin n × Fin n)), threeBlockTerm hA E u x₀ p₁ t := by
        rw [resSand, matResolvent_toComplexMatrix_eq_sum hA hu
            (havoid _ (mem_rectFrontierSet_left ht)),
          Finset.sum_mul, Finset.sum_mul, Finset.smul_sum, ← Finset.univ_product_univ,
          Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [threeBlockTerm, id_eq, Matrix.smul_mul, Matrix.mul_smul, toComplexMatrix_mul,
          smul_smul, div_eq_mul_inv, mul_inv]; congr 1; ring
      have hprod_eq : (Finset.univ : Finset (Fin n × Fin n)) =
          (P ×ˢ P) ∪ (Q ×ˢ Q) ∪ (P ×ˢ Q ∪ Q ×ˢ P) := by
        ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_product, P, Q, ltIdx,
          geIdx, Finset.mem_filter, true_and, true_iff]
        rcases Nat.lt_or_ge i.val r with hi | hi <;> rcases Nat.lt_or_ge j.val r with hj | hj
        · exact Or.inl (Or.inl ⟨hi, hj⟩)
        · exact Or.inr (Or.inl ⟨hi, hj⟩)
        · exact Or.inr (Or.inr ⟨hi, hj⟩)
        · exact Or.inl (Or.inr ⟨hi, hj⟩)
      have hd12 : Disjoint (P ×ˢ P) (Q ×ˢ Q) := Finset.disjoint_product.mpr (Or.inl hdisjPQ)
      have hd123 : Disjoint ((P ×ˢ P) ∪ (Q ×ˢ Q)) (P ×ˢ Q ∪ Q ×ˢ P) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨Finset.disjoint_product.mpr (Or.inr hdisjPQ),
            Finset.disjoint_product.mpr (Or.inl hdisjPQ)⟩,
          ⟨Finset.disjoint_product.mpr (Or.inl hdisjPQ.symm),
            Finset.disjoint_product.mpr (Or.inr hdisjPQ.symm)⟩⟩
      rw [hexp, hprod_eq, Finset.sum_union hd123, Finset.sum_union hd12]
      linarith [norm_add_le
          (∑ p₁ ∈ P ×ˢ P, threeBlockTerm hA E u x₀ p₁ t +
            ∑ p₁ ∈ Q ×ˢ Q, threeBlockTerm hA E u x₀ p₁ t)
          (∑ p₁ ∈ P ×ˢ Q ∪ Q ×ˢ P, threeBlockTerm hA E u x₀ p₁ t),
        norm_add_le (∑ p₁ ∈ P ×ˢ P, threeBlockTerm hA E u x₀ p₁ t)
          (∑ p₁ ∈ Q ×ˢ Q, threeBlockTerm hA E u x₀ p₁ t)]
  rwa [intervalIntegral.integral_add ((hint_sum (P ×ˢ P)).add (hint_sum (Q ×ˢ Q)))
      (hint_sum (P ×ˢ Q ∪ Q ×ˢ P)),
    intervalIntegral.integral_add (hint_sum (P ×ˢ P)) (hint_sum (Q ×ˢ Q))] at hmono

private lemma psd_interaction_top_block {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    {x₀ x₁ δ : ℝ} (hx₀ : 0 ≤ x₀) (hδ : 0 < δ) (hδx₁ : δ ≤ x₁) {r : ℕ} (hrn : r ≤ n)
    (hP_dist : ∀ (t : ℝ) (i : Fin n), Real.sqrt (t ^ 2 + (δ / 2) ^ 2) ≤
      ‖((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA i : ℂ)‖)
    (hint : IntervalIntegrable (fun t : ℝ ↦ ‖∑ p₁ ∈ ltIdx n r ×ˢ ltIdx n r,
      threeBlockTerm hA E u x₀ p₁ t‖) MeasureTheory.volume (-x₁) x₁) :
    (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ ltIdx n r ×ˢ ltIdx n r, threeBlockTerm hA E u x₀ p₁ t‖) ≤
      (r : ℝ) ^ 2 * interactionPos E u r * (2 * Real.pi * x₀ / δ + 2 * Real.log (3 * x₁ / δ)) := by
  let P := ltIdx n r; let x := interactionPos E u r; have hx0 : 0 ≤ x := interactionPos_nonneg E u r
  have hintR : IntervalIntegrable
      (fun t : ℝ ↦ (r : ℝ) ^ 2 * x * (Real.sqrt (x₀ ^ 2 + t ^ 2) / ((δ / 2) ^ 2 + t ^ 2)))
      MeasureTheory.volume (-x₁) x₁ :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-x₁) x₁
  have hmono : (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ P ×ˢ P, threeBlockTerm hA E u x₀ p₁ t‖) ≤
      ∫ t : ℝ in (-x₁)..x₁,
        (r : ℝ) ^ 2 * x * (Real.sqrt (x₀ ^ 2 + t ^ 2) / ((δ / 2) ^ 2 + t ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by linarith) hint hintR fun t _ ↦ ?_
    have hpt : ∀ p₁ ∈ P ×ˢ P, ‖threeBlockTerm hA E u x₀ p₁ t‖ ≤
        x * (Real.sqrt (x₀ ^ 2 + t ^ 2) / ((δ / 2) ^ 2 + t ^ 2)) := fun p₁ hp₁ ↦ by
      dsimp only [threeBlockTerm]
      rw [outerMatrix_mul_mul_outerMatrix, toComplexMatrix_smul, smul_smul, norm_smul, norm_mul,
        toComplexMatrix_outerMatrix, l2_opNorm_outerMatrix, norm_toComplexVec, norm_toComplexVec,
        u.norm_eq_one p₁.1, u.norm_eq_one p₁.2, mul_one, mul_one, norm_toComplexHom, norm_div,
        norm_ofReal_add_mul_I]
      have hden : (δ / 2) ^ 2 + t ^ 2 ≤
          ‖(((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.1 : ℂ)) *
            (((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA p₁.2 : ℂ))‖ := by
        rw [norm_mul, ← Real.mul_self_sqrt (by positivity : 0 ≤ (δ / 2) ^ 2 + t ^ 2)]
        exact mul_le_mul (by simpa [add_comm] using hP_dist t p₁.1)
          (by simpa [add_comm] using hP_dist t p₁.2) (Real.sqrt_nonneg _) (norm_nonneg _)
      exact (mul_le_mul (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden)
        (norm_inner_le_interactionPos E u (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
          (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2)
        (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    calc ‖∑ p₁ ∈ P ×ˢ P, threeBlockTerm hA E u x₀ p₁ t‖
        ≤ ∑ p₁ ∈ P ×ˢ P, ‖threeBlockTerm hA E u x₀ p₁ t‖ := norm_sum_le _ _
      _ ≤ ∑ _p₁ ∈ P ×ˢ P, x * (Real.sqrt (x₀ ^ 2 + t ^ 2) / ((δ / 2) ^ 2 + t ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (r : ℝ) ^ 2 * x * (Real.sqrt (x₀ ^ 2 + t ^ 2) / ((δ / 2) ^ 2 + t ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Fin.card_filter_val_lt,
            min_eq_right hrn]; push_cast; ring
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (vertical_left_segment_bound hx₀ hδ hδx₁)
    (by positivity))

private lemma psd_interaction_tail_cross {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    {x₀ x₁ δ lam_p : ℝ} (hx₀ : 0 ≤ x₀) (hx₀_le : x₀ ≤ lam_p) (hδ : 0 < δ) (hx₁ : δ ≤ x₁)
    (hx₀_eq_lam : x₀ = lam_p - δ / 2)
    {r : ℕ} (hr_lt : r < n) (hdQ1 : δ / 2 ≤ |x₀ - eigval hA ⟨r, hr_lt⟩|)
    (hdQ_eq : |x₀ - eigval hA ⟨r, hr_lt⟩| = x₀ - eigval hA ⟨r, hr_lt⟩)
    (hdQ2 : lam_p / 4 ≤ |x₀ - eigval hA ⟨r, hr_lt⟩|)
    (hdQ3 : lam_p / 2 ≤ |x₀ - eigval hA ⟨r, hr_lt⟩| + δ / 2)
    (hP_dist : ∀ (t : ℝ) (i : Fin n), Real.sqrt (t ^ 2 + (δ / 2) ^ 2) ≤
      ‖((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA i : ℂ)‖)
    (hintQ : IntervalIntegrable (fun t : ℝ ↦ ‖∑ p₁ ∈ geIdx n r ×ˢ geIdx n r,
      threeBlockTerm hA E u x₀ p₁ t‖) MeasureTheory.volume (-x₁) x₁)
    (hintC : IntervalIntegrable (fun t : ℝ ↦ ‖∑ p₁ ∈ ltIdx n r ×ˢ geIdx n r ∪
      geIdx n r ×ˢ ltIdx n r, threeBlockTerm hA E u x₀ p₁ t‖) MeasureTheory.volume (-x₁) x₁) :
    (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ geIdx n r ×ˢ geIdx n r, threeBlockTerm hA E u x₀ p₁ t‖) +
    (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ ltIdx n r ×ˢ geIdx n r ∪ geIdx n r ×ˢ ltIdx n r,
      threeBlockTerm hA E u x₀ p₁ t‖) ≤
      ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * x₁ / δ) + 16 * Real.log (5 * x₁ / δ)) := by
  let P := ltIdx n r; let Q := geIdx n r
  have hdisjPQ : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hQ ↦
    absurd ((Finset.mem_filter.mp hi).2.trans_le (Finset.mem_filter.mp hQ).2) (lt_irrefl _)
  let dQ := |x₀ - eigval hA ⟨r, hr_lt⟩|
  have hdQ_pos : 0 < dQ := lt_of_lt_of_le (by positivity) hdQ1
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hδ hx₁
  have hQ_dist : ∀ (t : ℝ), ∀ i ∈ Q, Real.sqrt (dQ ^ 2 + t ^ 2) ≤
      ‖((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA i : ℂ)‖ := fun t i hiQ ↦ by
    have hi_le := eigval_antitone hA
      (Fin.le_def.mpr (Finset.mem_filter.mp hiQ).2 : (⟨r, hr_lt⟩ : Fin n) ≤ i)
    rw [← Real.sqrt_sq (norm_nonneg _), dist_sq_ofReal_add_mul_I]
    exact Real.sqrt_le_sqrt (by
      have hsq : dQ ^ 2 ≤ (x₀ - eigval hA i) ^ 2 := by
        dsimp [dQ]; rw [hdQ_eq]; exact pow_le_pow_left₀ (by linarith [hdQ1, hδ]) (by linarith) 2
      linarith)
  have hTail_le : (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ Q ×ˢ Q, threeBlockTerm hA E u x₀ p₁ t‖) ≤
      ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * x₁ / δ)) := by
    have hintR : IntervalIntegrable
        (fun t : ℝ ↦ ‖E‖ * (Real.sqrt (x₀ ^ 2 + t ^ 2) / (dQ ^ 2 + t ^ 2)))
        MeasureTheory.volume (-x₁) x₁ :=
      (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-x₁) x₁
    have hmono := intervalIntegral.integral_mono_on (by linarith) hintQ hintR fun t _ ↦ by
      have hcb := l2_opNorm_crossBlock_resolvent_le hA E u Q Q
        (Real.sqrt_pos.mpr (by positivity : 0 < dQ ^ 2 + t ^ 2))
        (Real.sqrt_pos.mpr (by positivity : 0 < dQ ^ 2 + t ^ 2)) (hQ_dist t) (hQ_dist t)
      rw [Finset.sum_product]; refine hcb.trans_eq ?_
      rw [norm_ofReal_add_mul_I, Real.mul_self_sqrt (by positivity)]; ring
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (tail_block_segment_bound hx₀ hx₀_le hδ hx₁ hdQ1 hdQ2) (norm_nonneg E))
  have hCross_le : (∫ t : ℝ in (-x₁)..x₁,
        ‖∑ p₁ ∈ P ×ˢ Q ∪ Q ×ˢ P, threeBlockTerm hA E u x₀ p₁ t‖) ≤
      ‖E‖ * (16 * Real.log (5 * x₁ / δ)) := by
    let ψ : ℝ → ℝ := fun t ↦
      2 * ‖E‖ * ((x₀ + |t|) / Real.sqrt ((t ^ 2 + (δ / 2) ^ 2) * (t ^ 2 + dQ ^ 2)))
    have hψ_cont : Continuous ψ := by
      fun_prop (disch := intro t; exact (Real.sqrt_pos.mpr (by positivity)).ne')
    have hmono := intervalIntegral.integral_mono_on (by linarith) hintC
      (hψ_cont.intervalIntegrable (-x₁) x₁) fun t _ ↦ by
        have hcb := l2_opNorm_symmCrossBlock_resolvent_le hA E u hdisjPQ
          (Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + (δ / 2) ^ 2))
          (Real.sqrt_pos.mpr (by positivity : 0 < dQ ^ 2 + t ^ 2)) (fun i _ ↦ hP_dist t i)
          (hQ_dist t)
        refine hcb.trans ?_
        rw [norm_ofReal_add_mul_I, ← Real.sqrt_mul (by positivity),
          show (t ^ 2 + (δ / 2) ^ 2) * (dQ ^ 2 + t ^ 2) =
            (t ^ 2 + (δ / 2) ^ 2) * (t ^ 2 + dQ ^ 2) by ring]
        have hsqrt_le : Real.sqrt (x₀ ^ 2 + t ^ 2) ≤ x₀ + |t| := Real.sqrt_le_iff.mpr
          ⟨by positivity, by nlinarith [sq_abs t, mul_nonneg hx₀ (abs_nonneg t)]⟩
        exact (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)) (by positivity)).trans_eq'
          (by ring)
    have heven : (∫ t : ℝ in (-x₁)..x₁, ψ t) = ‖E‖ * (4 * (∫ t : ℝ in (0 : ℝ)..x₁,
        (x₀ + t) / Real.sqrt ((t ^ 2 + (δ / 2) ^ 2) * (t ^ 2 + dQ ^ 2)))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable (-x₁) 0) (hψ_cont.intervalIntegrable 0 x₁)]
      have hneg : (∫ t : ℝ in (-x₁)..0, ψ t) = ∫ t : ℝ in (0 : ℝ)..x₁, ψ t := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x₁) ψ
        simp only [ψ, neg_zero, abs_neg, even_two.neg_pow] at hcomp; exact hcomp.symm
      rw [hneg, ← two_mul]
      have hcongr : (∫ t : ℝ in (0 : ℝ)..x₁, ψ t) = ∫ t : ℝ in (0 : ℝ)..x₁,
          2 * ‖E‖ * ((x₀ + t) / Real.sqrt ((t ^ 2 + (δ / 2) ^ 2) * (t ^ 2 + dQ ^ 2))) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hx₁_pos.le] at ht; dsimp only [ψ]; rw [abs_of_nonneg ht.1]
      rw [hcongr, intervalIntegral.integral_const_mul]; ring
    have ha0_le : x₀ ≤ 3 * dQ := by
      rw [hx₀_eq_lam]; exact a₀_le_three_mul_gap hδ hdQ1 hdQ3
    exact (hmono.trans_eq heven).trans (mul_le_mul_of_nonneg_left
      (cross_segment_integral_bound hx₀ hδ (by linarith) hdQ1 ha0_le) (norm_nonneg E))
  linarith only [hTail_le, hCross_le]

private lemma psd_interaction_contour_large_s {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA.isHermitian u)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hs : 3 / 2 ≤ eigval hA.isHermitian ⟨0, by omega⟩ / eigengap hA.isHermitian p hp1 hpn) :
    let r := halvingDistPSD hA.isHermitian p hp1 (by omega)
    let x := interactionPos E u r
    let x₀ := psdContourX0 hA.isHermitian p hp1 hpn
    let x₁ := psdContourX1 hA.isHermitian (by omega)
    let lam₁ := eigval hA.isHermitian ⟨0, by omega⟩
    let lam_p := eigval hA.isHermitian ⟨p - 1, by omega⟩
    let δ := eigengap hA.isHermitian p hp1 hpn
    2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id x₀ x₁ x₁ ≤
      12 * (‖E‖ + (r : ℝ) ^ 2 * x) * Real.log (6 * lam₁ / δ) +
        2 * (r : ℝ) ^ 2 * x * (lam_p / δ) := by
  intro r x x₀ x₁ lam₁ lam_p δ
  obtain ⟨hx₀_pos, _, hδ_lam₁, _, hx₁_pos, _, hgap, havoid, _⟩ := psdContour_basics hA hp1 hpn hδ
  have hlam0 := eigval_antitone hA.isHermitian
    (Fin.le_def.mpr (Nat.zero_le _) : (⟨0, by omega⟩ : Fin n) ≤ ⟨p - 1, by omega⟩)
  have hδ_le_p := eigengap_le_eigval_of_posSemidef hA p hp1 hpn
  have hlam_p_pos : 0 < lam_p := lt_of_lt_of_le hδ hδ_le_p
  have hx₁_eq : x₁ = 2 * lam₁ := psdContourX1_def _ _
  have hx₀_eq : x₀ = lam_p - δ / 2 := psdContourX0_def _ _ _ _
  have hx₀_le_lamp : x₀ ≤ lam_p := by linarith
  have hrn : r ≤ n := halvingDistPSD_le hA.isHermitian p hp1 (by omega)
  have hx0 : 0 ≤ x := interactionPos_nonneg E u r
  obtain ⟨hM2, hM3, hM4⟩ := topContour_M2_M3_M4_bounds (E := E) hA hp1 hpn hδ
  let P := ltIdx n r; let Q := geIdx n r
  obtain ⟨hint_sum, hM1_split⟩ := psd_interaction_M1_split hA.isHermitian E hu hx₁_pos r havoid
  have hP_dist : ∀ (t : ℝ) (i : Fin n), Real.sqrt (t ^ 2 + (δ / 2) ^ 2) ≤
      ‖((x₀ : ℂ) + (t : ℂ) * Complex.I) - (eigval hA.isHermitian i : ℂ)‖ := fun t i ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), dist_sq_ofReal_add_mul_I]
    exact Real.sqrt_le_sqrt (by
      have hsq : (δ / 2) ^ 2 ≤ (x₀ - eigval hA.isHermitian i) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) (hgap i).1 2
      linarith)
  have hTop_bound := psd_interaction_top_block hA.isHermitian E u hx₀_pos.le hδ
    (by linarith) hrn hP_dist (hint_sum (P ×ˢ P))
  have hTailCross :
      (∫ t : ℝ in (-x₁)..x₁, ‖∑ p₁ ∈ Q ×ˢ Q, threeBlockTerm hA.isHermitian E u x₀ p₁ t‖) +
      (∫ t : ℝ in (-x₁)..x₁,
        ‖∑ p₁ ∈ P ×ˢ Q ∪ Q ×ˢ P, threeBlockTerm hA.isHermitian E u x₀ p₁ t‖) ≤
      ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * x₁ / δ) + 16 * Real.log (5 * x₁ / δ)) := by
    by_cases hr_lt : r < n
    · have hlamr := eigval_halvingDistPSD_le hA.isHermitian p hp1 (by omega) hr_lt
      have hr_le_p := eigval_antitone hA.isHermitian (Fin.le_def.mpr
        (le_halvingDistPSD_of_eigval_pos hA.isHermitian p hp1 (by omega) hlam_p_pos) :
        (⟨p, hpn⟩ : Fin n) ≤ ⟨r, hr_lt⟩)
      have hx0_ge : x₀ - eigval hA.isHermitian ⟨r, hr_lt⟩ ≥ δ / 2 := by
        change psdContourX0 hA.isHermitian p hp1 hpn - _ ≥ δ / 2
        rw [psdContourX0_def, eigval_pred_eq_eigengap_add hA.isHermitian p hp1 hpn]
        dsimp [δ]; linarith
      have hdQ_eq : |x₀ - eigval hA.isHermitian ⟨r, hr_lt⟩| =
          x₀ - eigval hA.isHermitian ⟨r, hr_lt⟩ := abs_of_nonneg (by linarith)
      have hQ_sub : |x₀ - eigval hA.isHermitian ⟨r, hr_lt⟩| + δ / 2 =
          lam_p - eigval hA.isHermitian ⟨r, hr_lt⟩ := by rw [hdQ_eq, hx₀_eq]; ring
      exact psd_interaction_tail_cross hA.isHermitian E u hx₀_pos.le hx₀_le_lamp hδ
        (by linarith) hx₀_eq hr_lt (hgap ⟨r, hr_lt⟩).1 hdQ_eq (by linarith) (by linarith)
        hP_dist (hint_sum (Q ×ˢ Q)) (hint_sum (P ×ˢ Q ∪ Q ×ˢ P))
    · have hr_eq : r = n := Nat.le_antisymm hrn (not_lt.mp hr_lt)
      have hQ_empty : Q = ∅ := by
        ext i; simp only [Q, geIdx, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]; omega
      simp_rw [hQ_empty, Finset.product_empty, Finset.empty_product, Finset.union_empty,
        Finset.sum_empty, norm_zero, intervalIntegral.integral_zero, add_zero]
      have hlog1 := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by rw [hx₁_eq]; linarith) :
        1 ≤ 3 * x₁ / δ)
      have hlog2 := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by rw [hx₁_eq]; linarith) :
        1 ≤ 5 * x₁ / δ)
      exact mul_nonneg (norm_nonneg E) (by positivity)
  set s := lam₁ / δ
  have hlog3 : 3 * x₁ / δ = 6 * s := by dsimp [s]; rw [hx₁_eq]; ring
  have hlog5 : 5 * x₁ / δ = 10 * s := by dsimp [s]; rw [hx₁_eq]; ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hF1_le : contourF1 (toComplexMatrix A) (toComplexMatrix E) id x₀ x₁ x₁ ≤
      (r : ℝ) ^ 2 * x * ((2 * Real.pi * (lam_p / δ) + 2 * Real.log (6 * s)) / (2 * Real.pi)) +
        ‖E‖ * ((4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) +
          2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi) / (2 * Real.pi)) := by
    rw [contourF1_def, rectArcIntegral_def]
    have hcoeff_r : 2 * Real.pi * x₀ / δ + 2 * Real.log (3 * x₁ / δ) ≤
        2 * Real.pi * (lam_p / δ) + 2 * Real.log (6 * s) := by
      rw [show 2 * Real.pi * x₀ / δ = 2 * Real.pi * (x₀ / δ) by ring, hlog3]
      linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx₀_le_lamp hδ.le)
        h2pi_pos.le]
    have hM1 : (∫ t : ℝ in (-x₁)..x₁, ‖id ((x₀ : ℂ) + (t : ℂ) * Complex.I) •
          resSand (A := A) (E := E) ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
        (r : ℝ) ^ 2 * x * (2 * Real.pi * x₀ / δ + 2 * Real.log (3 * x₁ / δ)) +
          ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * x₁ / δ) + 16 * Real.log (5 * x₁ / δ)) := by
      linarith only [hM1_split, hTop_bound, hTailCross]
    have h1 := mul_le_mul_of_nonneg_left hcoeff_r (by positivity : 0 ≤ (r : ℝ) ^ 2 * x)
    have hsum1 := add_le_add (add_le_add (add_le_add hM1 hM2) hM3) hM4
    have hsum2 : (r : ℝ) ^ 2 * x * (2 * Real.pi * x₀ / δ + 2 * Real.log (3 * x₁ / δ)) +
          ‖E‖ * (4 * Real.pi + 2 * Real.log (3 * x₁ / δ) + 16 * Real.log (5 * x₁ / δ)) +
          ‖E‖ * Real.sqrt 2 + ‖E‖ * (2 * Real.sqrt 2 * Real.pi) + ‖E‖ * Real.sqrt 2 ≤
        (r : ℝ) ^ 2 * x * (2 * Real.pi * (lam_p / δ) + 2 * Real.log (6 * s)) +
          ‖E‖ * (4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) +
            2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi) := by
      rw [hlog3] at h1; rw [hlog3, hlog5]; linarith only [h1]
    exact (mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (by positivity)).trans_eq (by ring)
  have hs1 : 1 ≤ s := by dsimp [s]; exact (one_le_div hδ).mpr hδ_lam₁
  have hr2_log : (2 * Real.pi * (lam_p / δ) + 2 * Real.log (6 * s)) / Real.pi ≤
      2 * (lam_p / δ) + 12 * Real.log (6 * s) := by
    have hlog_pos := Real.log_nonneg (by linarith : 1 ≤ 6 * s)
    have hdiv_log := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.log (6 * s)) one_pos
      (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
    rw [show (2 * Real.pi * (lam_p / δ) + 2 * Real.log (6 * s)) / Real.pi =
      2 * (lam_p / δ) + 2 * Real.log (6 * s) / Real.pi by field_simp [Real.pi_ne_zero]]; linarith
  have hE_mul := mul_le_mul_of_nonneg_left (psd_interaction_contour_numeric_large_s hs)
    (norm_nonneg E)
  have hx_mul := mul_le_mul_of_nonneg_left hr2_log (by positivity : 0 ≤ (r : ℝ) ^ 2 * x)
  have hres : 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id x₀ x₁ x₁ ≤
      12 * (‖E‖ + (r : ℝ) ^ 2 * x) * Real.log (6 * s) + 2 * (r : ℝ) ^ 2 * x * (lam_p / δ) :=
    calc 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id x₀ x₁ x₁
        ≤ (r : ℝ) ^ 2 * x * ((2 * Real.pi * (lam_p / δ) + 2 * Real.log (6 * s)) / Real.pi) +
            2 * (‖E‖ * ((4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) +
              2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi) / (2 * Real.pi))) :=
          (mul_le_mul_of_nonneg_left hF1_le (by positivity)).trans_eq (by ring)
      _ ≤ (r : ℝ) ^ 2 * x * (2 * (lam_p / δ) + 12 * Real.log (6 * s)) +
            2 * (‖E‖ * (6 * Real.log (6 * s))) := add_le_add hx_mul (by linarith only [hE_mul])
      _ = 12 * (‖E‖ + (r : ℝ) ^ 2 * x) * Real.log (6 * s) + 2 * (r : ℝ) ^ 2 * x * (lam_p / δ) := by
          ring
  simpa only [s, mul_div_assoc'] using hres

/-- **Interaction-Aware PSD Spectral Perturbation Bound.**
Let `r = halvingDistPSD hA.isHermitian p hp1 (by omega)` and `x = interactionPos E u r`.
Under `4 * ‖E‖ ≤ δ_p` and `0 < δ_p`: `‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
12 * (‖E‖ + r^2 * x) * log(6 λ_0 / δ_p) + 2 * r^2 * x * (λ_{p-1} / δ_p)`. -/
theorem psd_interaction_perturbation_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA.isHermitian u)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hδ : 0 < eigengap hA.isHermitian p hp1 hpn)
    (hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn) :
    let r := halvingDistPSD hA.isHermitian p hp1 (by omega)
    let x := interactionPos E u r
    let lam₁ := eigval hA.isHermitian ⟨0, by omega⟩
    let lam_p := eigval hA.isHermitian ⟨p - 1, by omega⟩
    let δ_p := eigengap hA.isHermitian p hp1 hpn
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      12 * (‖E‖ + (r : ℝ) ^ 2 * x) * Real.log (6 * lam₁ / δ_p) +
        2 * (r : ℝ) ^ 2 * x * (lam_p / δ_p) := by
  intro r x lam₁ lam_p δ_p
  let v := orderedEigenbasis (hA.isHermitian.add hE)
  have hv := isOrderedEigenbasis_orderedEigenbasis (hA.isHermitian.add hE)
  obtain ⟨_, hx₀x₁, _, _, _, hδx₁, hgap_Ioo, _, hS_eq⟩ := psdContour_basics hA hp1 hpn hδ
  have hsep := psd_perturbed_truncatedSVD_eq_top_subsum hA hE hu hv hp1 hpn hδ hgap
  dsimp only at hsep
  have hcontour := l2_opNorm_spectralSubsum_sub_le_two_mul_contourF1_id hA.isHermitian hE hu hv
    hx₀x₁ hδ hδx₁ hgap hgap_Ioo
  dsimp only at hcontour; rw [hS_eq, ← hsep.1, ← hsep.2.1] at hcontour
  have hlam_p_nonneg := eigval_nonneg_of_posSemidef hA ⟨p - 1, by omega⟩
  have hx_nonneg := interactionPos_nonneg E u r
  rcases le_or_gt (lam₁ / δ_p) 2 with hs | hs
  · have hsmall := psd_interaction_contour_small_s (E := E) hA hp1 hpn hδ hs
    dsimp only at hsmall
    have hlog_pos := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith) : 1 ≤ 6 * lam₁ / δ_p)
    have hr2x_log : 0 ≤ 12 * (r : ℝ) ^ 2 * x * Real.log (6 * lam₁ / δ_p) := by positivity
    have hr2x_rat : 0 ≤ 2 * (r : ℝ) ^ 2 * x * (lam_p / δ_p) := by positivity
    linarith only [hcontour.trans hsmall, hr2x_log, hr2x_rat]
  · exact hcontour.trans (psd_interaction_contour_large_s (E := E) hA hu hp1 hpn hδ (by linarith))

end InteractionBoundAndTheorem22

section Witness

/-- **Non-degenerate intended-domain PSD witness:**
a `3 × 3` real symmetric PSD matrix `A = diag(100, 20, 2)` and a non-diagonal symmetric
perturbation `E` supported in the bottom coordinate (`E_{1,2} = E_{2,1} = 1`), satisfying
`4 ‖E‖ = 4 ≤ 18 = δ_2` and the joint hypotheses and spectral bound of the PSD theory. -/
theorem exists_psd_perturbation_witness :
    ∃ (A E : Matrix (Fin 3) (Fin 3) ℝ) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p < 3)
      (hA : A.PosSemidef), E.IsHermitian ∧
      E ≠ Matrix.diagonal (Matrix.diag E) ∧
      0 < ‖E‖ ∧
      0 < eigengap hA.isHermitian p hp1 hpn ∧
      4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn ∧
      ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
        6 * ‖E‖ * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
          eigengap hA.isHermitian p hp1 hpn) := by
  let d : Fin 3 → ℝ := ![100, 20, 2]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  let E : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℝ) else 0
  have hA : A.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [d]
  have hE : E.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hanti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  have hA_vec : ∀ i : Fin 3, A.toEuclideanLin (b i) = (d i : ℝ) • b i := fun i ↦ by
    ext k; simp [A, b, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, eq_comm]
  have heig : ∀ i : Fin 3, eigval hA.isHermitian i = d i :=
    eigval_eq_of_eigenbasis hA.isHermitian b hanti hA_vec
  have hδ_val : eigengap hA.isHermitian 2 (by omega) (by omega) = 18 := by
    rw [eigengap_def, heig ⟨1, by omega⟩, heig ⟨2, by omega⟩]; norm_num [d]
  have hE_not_diag : E ≠ Matrix.diagonal (Matrix.diag E) := fun heq ↦ by
    have h12 := congrFun (congrFun heq 1) 2; simp [E] at h12
  have hE_norm_le : ‖E‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖E.toEuclideanLin x‖ ≤ 1 * ‖x‖
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hE_coord : (E.toEuclideanLin x).ofLp 0 = 0 ∧ (E.toEuclideanLin x).ofLp 1 = x.ofLp 2 ∧
        (E.toEuclideanLin x).ofLp 2 = x.ofLp 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [E, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_three, hE_coord.1, hE_coord.2.1, hE_coord.2.2, norm_zero, sq]
    nlinarith [Real.norm_eq_abs (x.ofLp 0), Real.norm_eq_abs (x.ofLp 1),
      Real.norm_eq_abs (x.ofLp 2)]
  have hE_norm : ‖E‖ = 1 :=
    le_antisymm hE_norm_le (by simpa [E] using Matrix.norm_apply_le_l2_opNorm E 1 2)
  have hδ_pos : 0 < eigengap hA.isHermitian 2 (by omega) (by omega) := by linarith
  have hgap : 4 * ‖E‖ ≤ eigengap hA.isHermitian 2 (by omega) (by omega) := by linarith
  exact ⟨A, E, 2, by omega, by omega, hA, hE, hE_not_diag, by linarith, hδ_pos, hgap,
    psd_spectral_perturbation_bound hA hE (by omega) (by omega) hδ_pos hgap⟩

end Witness

end Papers.arxiv_2510_25670
