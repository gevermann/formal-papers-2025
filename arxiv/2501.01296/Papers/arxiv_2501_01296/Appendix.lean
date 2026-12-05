module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Shailesh Trivedi, "Wold-type
   decomposition for left-invertible weighted shifts on a rootless directed tree",
   arXiv:2501.01296, https://arxiv.org/abs/2501.01296, DOI:
   https://doi.org/10.4064/sm250201-5-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import Papers.arxiv_2501_01296.Defs
public import Papers.arxiv_2501_01296.OperatorBasics
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Invariant Subspaces and Weyl Sequences for Cauchy Duals

This module establishes the weak-convergence criteria, approximate-eigenvalue results, and
Weyl-sequence dichotomy for analytic norm-increasing operators and their Cauchy duals on complex
Hilbert spaces.

## Main declarations

* Weak convergence and sequential compactness in arbitrary complex Hilbert spaces:
  `tendsto_toWeakSpace_iff_inner`, `exists_subseq_tendsto_toWeakSpace_of_bounded`.
* Approximate fixed points of contractions and weakly null approximate eigenvector subsequences:
  `tendsto_adjoint_sub_of_contraction`, `exists_weaklyNull_subseq_of_notMem_pointSpectrum`.
* Simultaneous Weyl sequences for an analytic norm-increasing operator and its Cauchy dual:
  `exists_weylSequence_of_mem_approximatePointSpectrum_cauchyDual`,
  `theorem_dichotomy_new_coro`.

## Source correspondence

Corresponds to the Appendix (Theorem A.1 / `dichotomy-new`, Lemma A.2 / `app-NF`, Lemma A.3 /
`lemma-ap-p`) and Theorem 1.1 (`dichotomy-new-coro`) of Sameer Chavan and Shailesh Trivedi,
*Wold-type decomposition for left-invertible weighted shifts on a rootless directed tree*,
`arXiv:2501.01296`. All results are proved under standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2501_01296

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Weak convergence and sequential compactness in Hilbert spaces -/

/-- A complex Hilbert space is reflexive: the canonical map into the double dual is surjective. -/
private theorem surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ H) := by
  intro Φ
  let fLin : H →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ starRingEnd ℂ (Φ (InnerProductSpace.toDual ℂ H y))
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun c y ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply, smul_eq_mul, map_mul,
          RingHomCompTriple.comp_apply] }
  let f : StrongDual ℂ H :=
    fLin.mkContinuous ‖Φ‖ fun y ↦ by
      change ‖starRingEnd ℂ (Φ (InnerProductSpace.toDual ℂ H y))‖ ≤ ‖Φ‖ * ‖y‖
      rw [RCLike.norm_conj]
      calc
        ‖Φ (InnerProductSpace.toDual ℂ H y)‖ ≤ ‖Φ‖ * ‖InnerProductSpace.toDual ℂ H y‖ :=
          Φ.le_opNorm _
        _ = ‖Φ‖ * ‖y‖ := by rw [(InnerProductSpace.toDual ℂ H).norm_map]
  refine ⟨(InnerProductSpace.toDual ℂ H).symm f, ?_⟩
  ext ψ
  set y : H := (InnerProductSpace.toDual ℂ H).symm ψ
  have hψ : InnerProductSpace.toDual ℂ H y = ψ :=
    (InnerProductSpace.toDual ℂ H).apply_symm_apply ψ
  change ψ ((InnerProductSpace.toDual ℂ H).symm f) = Φ ψ
  rw [← hψ, InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    ← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℂ H).apply_symm_apply]
  change starRingEnd ℂ (starRingEnd ℂ (Φ (InnerProductSpace.toDual ℂ H y))) =
    Φ (InnerProductSpace.toDual ℂ H y)
  exact starRingEnd_self_apply _

/-- A sequence in a complex Hilbert space converges weakly to `g` if and only if its inner product
with every vector `x` converges to `⟪x, g⟫_ℂ`. -/
theorem tendsto_toWeakSpace_iff_inner {u : ℕ → H} {g : H} :
    Tendsto (fun n ↦ toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H g)) ↔
      ∀ x : H, Tendsto (fun n ↦ ⟪x, u n⟫_ℂ) atTop (𝓝 ⟪x, g⟫_ℂ) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h x
    simpa [InnerProductSpace.toDual_apply_apply] using h (InnerProductSpace.toDual ℂ H x)
  · intro h f
    have hx := h ((InnerProductSpace.toDual ℂ H).symm f)
    have hfun : ∀ v : H, ⟪(InnerProductSpace.toDual ℂ H).symm f, v⟫_ℂ = f v := fun v ↦ by
      rw [← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℂ H).apply_symm_apply]
    simpa [hfun] using hx

/-- Every bounded sequence in a complex Hilbert space admits a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_toWeakSpace_of_bounded {u : ℕ → H} {M : ℝ}
    (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : H), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℂ H (u (φ k))) atTop (𝓝 (toWeakSpace ℂ H g)) := by
  have hcomp : IsCompact (toWeakSpace ℂ H '' Metric.closedBall (0 : H) M) :=
    TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_hilbert 0 M
  have hseq : IsSeqCompact (toWeakSpace ℂ H '' Metric.closedBall (0 : H) M) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  have hmem :
      ∀ n : ℕ, toWeakSpace ℂ H (u n) ∈ toWeakSpace ℂ H '' Metric.closedBall (0 : H) M := by
    intro n
    refine ⟨u n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM n
  rcases hseq hmem with ⟨w, ⟨g, _, rfl⟩, φ, hφ, hlim⟩
  exact ⟨φ, g, hφ, hlim⟩

/-! ### Approximate fixed points of contractions and weakly null subsequences -/

/-- Approximate fixed-point symmetry for contractions: if `‖S‖ ≤ 1` and `(h n)` is a sequence of
unit vectors with `S (h n) - h n → 0`, then `S.adjoint (h n) - h n → 0`. -/
theorem tendsto_adjoint_sub_of_contraction {S : H →L[ℂ] H} (hS : ‖S‖ ≤ 1)
    {h : ℕ → H} (hnorm : ∀ n, ‖h n‖ = 1)
    (htend : Tendsto (fun n ↦ S (h n) - h n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ S.adjoint (h n) - h n) atTop (𝓝 0) := by
  have hSadj : ‖S.adjoint‖ ≤ 1 := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  have hsq_bound : ∀ n : ℕ, ‖S.adjoint (h n) - h n‖ ^ 2 ≤ 2 * ‖S (h n) - h n‖ := by
    intro n
    have hnorm_adj : ‖S.adjoint (h n)‖ ≤ 1 := by
      calc
        ‖S.adjoint (h n)‖ ≤ ‖S.adjoint‖ * ‖h n‖ := S.adjoint.le_opNorm (h n)
        _ ≤ 1 * 1 := by rw [hnorm n]; exact mul_le_mul_of_nonneg_right hSadj zero_le_one
        _ = 1 := one_mul 1
    have hnorm_adj_sq : ‖S.adjoint (h n)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (S.adjoint (h n))]
    have hre_self : Complex.re ⟪h n, h n⟫_ℂ = 1 := by
      have h1 : Complex.re ⟪h n, h n⟫_ℂ = ‖h n‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (h n)
      rw [h1, hnorm n, one_pow]
    have hexpand :
        ‖S.adjoint (h n) - h n‖ ^ 2 =
          ‖S.adjoint (h n)‖ ^ 2 - 2 * Complex.re ⟪S.adjoint (h n), h n⟫_ℂ + ‖h n‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) (S.adjoint (h n)) (h n)
    have hadj_inner : ⟪S.adjoint (h n), h n⟫_ℂ = ⟪h n, S (h n)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left S (h n) (h n)
    have hsub_inner :
        Complex.re ⟪h n, S (h n) - h n⟫_ℂ = Complex.re ⟪h n, S (h n)⟫_ℂ - 1 := by
      rw [inner_sub_right, Complex.sub_re, hre_self]
    have hcs : -Complex.re ⟪h n, S (h n) - h n⟫_ℂ ≤ ‖S (h n) - h n‖ := by
      calc
        -Complex.re ⟪h n, S (h n) - h n⟫_ℂ
            ≤ |Complex.re ⟪h n, S (h n) - h n⟫_ℂ| := neg_le_abs _
        _ ≤ ‖⟪h n, S (h n) - h n⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖h n‖ * ‖S (h n) - h n‖ := norm_inner_le_norm _ _
        _ = ‖S (h n) - h n‖ := by rw [hnorm n, one_mul]
    rw [hexpand, hadj_inner, hnorm n, one_pow]
    linarith
  have hnorm_tend : Tendsto (fun n ↦ ‖S (h n) - h n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp htend
  have h2_tend : Tendsto (fun n ↦ 2 * ‖S (h n) - h n‖) atTop (𝓝 0) := by
    simpa using hnorm_tend.const_mul (2 : ℝ)
  have hsq_tend : Tendsto (fun n ↦ ‖S.adjoint (h n) - h n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg _) hsq_bound h2_tend
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt :
      Tendsto (fun n ↦ Real.sqrt (‖S.adjoint (h n) - h n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Every approximate eigenvector sequence for a scalar outside the point spectrum admits a weakly
null subsequence. -/
theorem exists_weaklyNull_subseq_of_notMem_pointSpectrum {S : H →L[ℂ] H} {μ : ℂ}
    (hμ : μ ∉ ContinuousLinearMap.pointSpectrum ℂ S)
    {h : ℕ → H} (hnorm : ∀ n, ‖h n‖ = 1)
    (htend : Tendsto (fun n ↦ S (h n) - μ • h n) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℂ H (h (φ k))) atTop (𝓝 0) := by
  rcases exists_subseq_tendsto_toWeakSpace_of_bounded (u := h) (M := 1)
    (fun n ↦ le_of_eq (hnorm n)) with ⟨φ, g, hφ, hweak⟩
  have hinner : ∀ x : H, Tendsto (fun k ↦ ⟪x, h (φ k)⟫_ℂ) atTop (𝓝 ⟪x, g⟫_ℂ) :=
    tendsto_toWeakSpace_iff_inner.mp hweak
  have hSg : S g = μ • g := by
    apply sub_eq_zero.mp
    apply ext_inner_left ℂ
    intro x
    rw [inner_zero_right]
    have h1 : Tendsto (fun k ↦ ⟪x, S (h (φ k)) - μ • h (φ k)⟫_ℂ) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ S (h (φ k)) - μ • h (φ k)) atTop (𝓝 0) :=
        htend.comp hφ.tendsto_atTop
      have hcont : Continuous (fun y : H ↦ ⟪x, y⟫_ℂ) :=
        continuous_const.inner continuous_id
      simpa only [Function.comp_def, inner_zero_right] using
        (hcont.continuousAt.tendsto).comp hsub
    have h2 :
        Tendsto (fun k ↦ ⟪x, S (h (φ k)) - μ • h (φ k)⟫_ℂ) atTop (𝓝 ⟪x, S g - μ • g⟫_ℂ) := by
      have hSa : Tendsto (fun k ↦ ⟪S.adjoint x, h (φ k)⟫_ℂ) atTop (𝓝 ⟪S.adjoint x, g⟫_ℂ) :=
        hinner (S.adjoint x)
      have hmu : Tendsto (fun k ↦ μ * ⟪x, h (φ k)⟫_ℂ) atTop (𝓝 (μ * ⟪x, g⟫_ℂ)) :=
        (hinner x).const_mul μ
      have hdiff := hSa.sub hmu
      have heq_lim : ⟪S.adjoint x, g⟫_ℂ - μ * ⟪x, g⟫_ℂ = ⟪x, S g - μ • g⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_right, inner_smul_right]
      rw [heq_lim] at hdiff
      refine hdiff.congr fun k ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_right, inner_smul_right]
    exact tendsto_nhds_unique h2 h1
  have hg : g = 0 := by
    have hker : (S - μ • (1 : H →L[ℂ] H)).ker = ⊥ := by
      by_contra hne
      exact hμ (ContinuousLinearMap.mem_pointSpectrum_iff.mpr hne)
    have hmem : g ∈ (S - μ • (1 : H →L[ℂ] H)).ker := by
      change (S - μ • (1 : H →L[ℂ] H)) g = 0
      simp [hSg]
    rwa [hker, Submodule.mem_bot] at hmem
  refine ⟨φ, hφ, ?_⟩
  simpa [hg] using hweak

/-! ### Simultaneous Weyl sequences for analytic norm-increasing operators -/

/-- Helper: `z ∈ spectrum ℂ T.adjoint → star z ∈ spectrum ℂ T`. -/
private theorem star_mem_spectrum_of_mem_spectrum_adjoint {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ spectrum ℂ T.adjoint) :
    star z ∈ spectrum ℂ T := by
  intro hunit
  apply hz
  have hstar : IsUnit (star (algebraMap ℂ (H →L[ℂ] H) (star z) - T)) := hunit.star
  have heq :
      star (algebraMap ℂ (H →L[ℂ] H) (star z) - T) =
        algebraMap ℂ (H →L[ℂ] H) z - T.adjoint := by
    rw [star_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul,
      star_star, star_one, ContinuousLinearMap.star_eq_adjoint]
  rwa [heq] at hstar

/-- For an analytic norm-increasing operator `T` with spectrum in the closed unit disc, every
approximate eigenvalue `μ` of the restriction of the Cauchy dual `T'` to an invariant subspace `M`
admits a simultaneous Weyl sequence in `M` for both `(μ, T)` and `(μ, T')`. -/
theorem exists_weylSequence_of_mem_approximatePointSpectrum_cauchyDual
    {T : H →L[ℂ] H} (hA : IsAnalytic T) (hNI : IsNormIncreasing T)
    (hspec : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ 1)
    {M : Submodule ℂ H} (hM_inv : ∀ x ∈ M, cauchyDual T x ∈ M)
    {μ : ℂ} (hμ : μ ∈ ((cauchyDual T).restrict hM_inv).approximatePointSpectrum) :
    ∃ u : ℕ → H, (∀ n, u n ∈ M) ∧ IsWeylSequence T μ u ∧ IsWeylSequence (cauchyDual T) μ u := by
  have hL : T.IsLeftInvertible := hNI.isLeftInvertible
  have hL' : (cauchyDual T).IsLeftInvertible := IsLeftInvertible.cauchyDual_isLeftInvertible hL
  rcases (ContinuousLinearMap.mem_approximatePointSpectrum_iff
    ((cauchyDual T).restrict hM_inv) μ).mp hμ with ⟨x, hxnorm, hxtend⟩
  let h : ℕ → H := fun n ↦ (x n : H)
  have hhM : ∀ n : ℕ, h n ∈ M := fun n ↦ (x n).2
  have hhnorm : ∀ n : ℕ, ‖h n‖ = 1 := fun n ↦ hxnorm n
  have htend' : Tendsto (fun n ↦ cauchyDual T (h n) - μ • h n) atTop (𝓝 0) := by
    have hcomp :
        Tendsto (fun n ↦ (((cauchyDual T).restrict hM_inv (x n) - μ • x n : M) : H))
          atTop (𝓝 0) := by
      simpa only [Function.comp_def, Submodule.coe_zero] using
        (continuous_subtype_val.tendsto (0 : M)).comp hxtend
    exact hcomp.congr fun n ↦ rfl
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rcases IsLeftInvertible.exists_lower_bound hL' with ⟨c, hc, hbound⟩
    have hlim0 : Tendsto (fun n ↦ ‖cauchyDual T (h n)‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      simpa [h0] using htend'
    have hge : ∀ n : ℕ, c ≤ ‖cauchyDual T (h n)‖ := fun n ↦ by
      simpa [hhnorm n] using hbound (h n)
    have hc0 : c ≤ 0 := ge_of_tendsto' hlim0 hge
    linarith
  have hμ_le_one : ‖μ‖ ≤ 1 := by
    have hle : ∀ n : ℕ, ‖μ‖ ≤ 1 + ‖cauchyDual T (h n) - μ • h n‖ := fun n ↦ by
      have htri : ‖μ • h n‖ ≤ ‖cauchyDual T (h n)‖ + ‖cauchyDual T (h n) - μ • h n‖ := by
        calc
          ‖μ • h n‖ = ‖cauchyDual T (h n) - (cauchyDual T (h n) - μ • h n)‖ := by
            congr 1
            abel
          _ ≤ ‖cauchyDual T (h n)‖ + ‖cauchyDual T (h n) - μ • h n‖ := norm_sub_le _ _
      rw [norm_smul, hhnorm n, mul_one] at htri
      have hcontr : ‖cauchyDual T (h n)‖ ≤ 1 := by
        calc
          ‖cauchyDual T (h n)‖ ≤ ‖h n‖ := hNI.norm_cauchyDual_le (h n)
          _ = 1 := hhnorm n
      linarith
    have hlim1 : Tendsto (fun n ↦ 1 + ‖cauchyDual T (h n) - μ • h n‖) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_zero_iff_norm_tendsto_zero.mp htend')
    exact ge_of_tendsto' hlim1 hle
  have hμ_ge_one : 1 ≤ ‖μ‖ := by
    have hadj_tend : Tendsto (fun n ↦ T.adjoint (h n) - μ⁻¹ • h n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ T.adjoint (cauchyDual T (h n) - μ • h n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          (T.adjoint.continuous.tendsto 0).comp htend'
      have h2 : Tendsto (fun n ↦ (-μ⁻¹) • T.adjoint (cauchyDual T (h n) - μ • h n))
          atTop (𝓝 0) := by
        simpa using h1.const_smul (-μ⁻¹)
      refine h2.congr fun n ↦ ?_
      have hcancel : T.adjoint (cauchyDual T (h n)) = h n := by
        simpa using DFunLike.congr_fun (IsLeftInvertible.adjoint_comp_cauchyDual hL) (h n)
      rw [map_sub, map_smul, hcancel, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hμ_ne,
        neg_smul, neg_smul, one_smul]
      abel
    have hmem_ap : μ⁻¹ ∈ (T.adjoint).approximatePointSpectrum :=
      (ContinuousLinearMap.mem_approximatePointSpectrum_iff T.adjoint μ⁻¹).mpr
        ⟨h, hhnorm, hadj_tend⟩
    have hmem_spec : star μ⁻¹ ∈ spectrum ℂ T :=
      star_mem_spectrum_of_mem_spectrum_adjoint
        (ContinuousLinearMap.approximatePointSpectrum_subset_spectrum T.adjoint hmem_ap)
    have hle1 : ‖star μ⁻¹‖ ≤ 1 := hspec (star μ⁻¹) hmem_spec
    rw [norm_star, norm_inv] at hle1
    have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
    exact (inv_le_one_iff₀.mp hle1).resolve_left (not_le_of_gt hpos)
  have hμ_norm : ‖μ‖ = 1 := le_antisymm hμ_le_one hμ_ge_one
  have hconj_mul : starRingEnd ℂ μ * μ = 1 := by
    rw [Complex.conj_mul', hμ_norm]
    norm_num
  have hmul_conj : μ * starRingEnd ℂ μ = 1 := by
    rw [mul_comm, hconj_mul]
  let S : H →L[ℂ] H := (starRingEnd ℂ μ) • cauchyDual T
  have hS_norm : ‖S‖ ≤ 1 := by
    rw [norm_smul, RCLike.norm_conj, hμ_norm, one_mul]
    exact hNI.opNorm_cauchyDual_le_one
  have hS_tend : Tendsto (fun n ↦ S (h n) - h n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (starRingEnd ℂ μ) • (cauchyDual T (h n) - μ • h n))
        atTop (𝓝 0) := by
      simpa using htend'.const_smul (starRingEnd ℂ μ)
    refine h1.congr fun n ↦ ?_
    change (starRingEnd ℂ μ) • (cauchyDual T (h n) - μ • h n) =
      (starRingEnd ℂ μ) • cauchyDual T (h n) - h n
    rw [smul_sub, smul_smul, hconj_mul, one_smul]
  have hSadj_tend : Tendsto (fun n ↦ S.adjoint (h n) - h n) atTop (𝓝 0) :=
    tendsto_adjoint_sub_of_contraction hS_norm hhnorm hS_tend
  have hT'adj_tend :
      Tendsto (fun n ↦ (cauchyDual T).adjoint (h n) - (starRingEnd ℂ μ) • h n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (starRingEnd ℂ μ) • (S.adjoint (h n) - h n)) atTop (𝓝 0) := by
      simpa using hSadj_tend.const_smul (starRingEnd ℂ μ)
    have hSadj_eq : S.adjoint = μ • (cauchyDual T).adjoint := by
      dsimp only [S]
      rw [map_smulₛₗ, starRingEnd_self_apply]
    refine h1.congr fun n ↦ ?_
    rw [hSadj_eq, smul_apply, smul_sub, smul_smul, hconj_mul, one_smul]
  let A' : H →L[ℂ] H := (cauchyDual T).adjoint ∘L cauchyDual T
  have hA'_tend : Tendsto (fun n ↦ A' (h n) - h n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (cauchyDual T).adjoint (cauchyDual T (h n) - μ • h n))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((cauchyDual T).adjoint.continuous.tendsto 0).comp htend'
    have h2 : Tendsto (fun n ↦ μ • ((cauchyDual T).adjoint (h n) - (starRingEnd ℂ μ) • h n))
        atTop (𝓝 0) := by
      simpa using hT'adj_tend.const_smul μ
    have hadd : Tendsto (fun n ↦
        (cauchyDual T).adjoint (cauchyDual T (h n) - μ • h n) +
          μ • ((cauchyDual T).adjoint (h n) - (starRingEnd ℂ μ) • h n)) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine hadd.congr fun n ↦ ?_
    change (cauchyDual T).adjoint (cauchyDual T (h n) - μ • h n) +
        μ • ((cauchyDual T).adjoint (h n) - (starRingEnd ℂ μ) • h n) =
      (cauchyDual T).adjoint (cauchyDual T (h n)) - h n
    rw [map_sub, map_smul, smul_sub, smul_smul, hmul_conj, one_smul]
    abel
  let B' : H →L[ℂ] H := Ring.inverse A'
  have hB'_tend : Tendsto (fun n ↦ B' (h n) - h n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ -(B' (A' (h n) - h n))) atTop (𝓝 0) := by
      have hB'0 : Tendsto (fun n ↦ B' (A' (h n) - h n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (B'.continuous.tendsto 0).comp hA'_tend
      simpa using hB'0.neg
    have hBA' : B' * A' = 1 :=
      Ring.inverse_mul_cancel A' (IsLeftInvertible.isUnit_adjoint_comp_self hL')
    refine h1.congr fun n ↦ ?_
    have hcancel : B' (A' (h n)) = h n := by
      simpa using DFunLike.congr_fun hBA' (h n)
    rw [map_sub, hcancel, neg_sub]
  have htend_T : Tendsto (fun n ↦ T (h n) - μ • h n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ cauchyDual T (B' (h n) - h n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((cauchyDual T).continuous.tendsto 0).comp hB'_tend
    have hadd : Tendsto
        (fun n ↦ cauchyDual T (B' (h n) - h n) + (cauchyDual T (h n) - μ • h n))
        atTop (𝓝 0) := by
      simpa using h1.add htend'
    refine hadd.congr fun n ↦ ?_
    have hT_eq : T (h n) = cauchyDual T (B' (h n)) := by
      calc
        T (h n) = cauchyDual (cauchyDual T) (h n) := by
          rw [IsLeftInvertible.cauchyDual_cauchyDual hL]
        _ = cauchyDual T (B' (h n)) := by
          rw [cauchyDual_def (cauchyDual T)]
          rfl
    rw [map_sub, hT_eq]
    abel
  have hnot_pt : μ ∉ ContinuousLinearMap.pointSpectrum ℂ T :=
    hA.not_mem_pointSpectrum_of_ne_zero hμ_ne
  rcases exists_weaklyNull_subseq_of_notMem_pointSpectrum hnot_pt hhnorm htend_T with
    ⟨φ, hφ, hweak0⟩
  refine ⟨fun k ↦ h (φ k), fun k ↦ hhM (φ k), ?_, ?_⟩
  · exact isWeylSequence_iff.mpr
      ⟨hweak0, fun k ↦ hhnorm (φ k), htend_T.comp hφ.tendsto_atTop⟩
  · exact isWeylSequence_iff.mpr
      ⟨hweak0, fun k ↦ hhnorm (φ k), htend'.comp hφ.tendsto_atTop⟩

/-- Helper: every bounded operator on a nontrivial complex Banach space has a nonempty approximate
point spectrum. -/
private theorem nonempty_approximatePointSpectrum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] (S : E →L[ℂ] E) :
    S.approximatePointSpectrum.Nonempty := by
  have hnt : Nontrivial (E →L[ℂ] E) := by
    rcases exists_ne (0 : E) with ⟨x, hx⟩
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    exact hx (by simpa using DFunLike.congr_fun h10 x)
  have hne : (spectrum ℂ S).Nonempty := spectrum.nonempty S
  have hne_univ : spectrum ℂ S ≠ Set.univ := by
    intro huniv
    have hsub := spectrum.subset_closedBall_norm_mul (𝕜 := ℂ) S
    let r : ℝ := ‖S‖ * ‖(1 : E →L[ℂ] E)‖ + 1
    have hr : (r : ℂ) ∈ spectrum ℂ S := by rw [huniv]; trivial
    have hle : ‖(r : ℂ)‖ ≤ ‖S‖ * ‖(1 : E →L[ℂ] E)‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub hr
    have hr_nonneg : 0 ≤ r := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hr_nonneg] at hle
    linarith
  have hfr : (frontier (spectrum ℂ S)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hne, hne_univ⟩
  exact hfr.mono (ContinuousLinearMap.frontier_spectrum_subset_approximatePointSpectrum S)

/-- For an analytic, norm-increasing, `m`-concave (`1 ≤ m`) operator `T` failing the wandering
subspace property, on `M = ([ker T†]_T)ᗮ`, every approximate eigenvalue `μ` of `T'|_M` admits a
simultaneous Weyl sequence in `M` for both `(μ, T)` and `(μ, T')`, and `M` is
infinite-dimensional. -/
theorem theorem_dichotomy_new_coro {m : ℕ} (hm : 1 ≤ m) {T : H →L[ℂ] H}
    (hA : IsAnalytic T) (hNI : IsNormIncreasing T) (hC : IsMConcave m T)
    (hnoWSP : ¬ HasWanderingSubspaceProperty T) :
    let M := (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)))ᗮ
    (∀ μ ∈ ((cauchyDual T).restrict
        (mapsTo_cauchyDual_orthogonal_cyclicSpan_ker_adjoint
          hNI.isLeftInvertible)).approximatePointSpectrum,
      ∃ u : ℕ → H, (∀ n, u n ∈ M) ∧ IsWeylSequence T μ u ∧ IsWeylSequence (cauchyDual T) μ u) ∧
    ¬ FiniteDimensional ℂ M := by
  intro M
  have hspec : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ 1 :=
    spectrum_subset_closedUnitBall_of_isMConcave hm hC
  have hM_inv : ∀ x ∈ M, cauchyDual T x ∈ M :=
    mapsTo_cauchyDual_orthogonal_cyclicSpan_ker_adjoint hNI.isLeftInvertible
  have hweyl :
      ∀ μ ∈ ((cauchyDual T).restrict hM_inv).approximatePointSpectrum,
        ∃ u : ℕ → H, (∀ n, u n ∈ M) ∧ IsWeylSequence T μ u ∧ IsWeylSequence (cauchyDual T) μ u :=
    fun μ hμ ↦
      exists_weylSequence_of_mem_approximatePointSpectrum_cauchyDual hA hNI hspec hM_inv hμ
  refine ⟨hweyl, ?_⟩
  intro hfin
  set K : Submodule ℂ H := cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H))
  have hK_closed : IsClosed (K : Set H) := by
    rw [show K = cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) from rfl, cyclicSpan_def]
    exact Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    apply hnoWSP
    rw [hasWanderingSubspaceProperty_iff]
    change K = ⊤
    rw [← K.orthogonal_orthogonal]
    change Mᗮ = ⊤
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  have hM_nt : Nontrivial M := by
    have hnot : ¬ ∀ x : H, x ∈ M → x = 0 := by
      intro hall
      apply hM_ne_bot
      rw [Submodule.eq_bot_iff]
      exact hall
    push Not at hnot
    rcases hnot with ⟨x, hxM, hx0⟩
    exact ⟨⟨⟨x, hxM⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_orthogonal _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  rcases nonempty_approximatePointSpectrum ((cauchyDual T).restrict hM_inv) with ⟨μ, hμ⟩
  rcases hweyl μ hμ with ⟨u, huM, hWeylT, _⟩
  rcases isWeylSequence_iff.mp hWeylT with ⟨hweak0, hunorm, _⟩
  have hweak_zero : Tendsto (fun n ↦ toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H 0)) := by
    simpa using hweak0
  have hinner0 : ∀ x : H, Tendsto (fun n ↦ ⟪x, u n⟫_ℂ) atTop (𝓝 0) := fun x ↦ by
    simpa using tendsto_toWeakSpace_iff_inner.mp hweak_zero x
  let b := stdOrthonormalBasis ℂ M
  have hsum_one : ∀ n : ℕ, ∑ i : Fin (Module.finrank ℂ M), ‖⟪(b i : H), u n⟫_ℂ‖ ^ 2 = 1 := by
    intro n
    let v : M := ⟨u n, huM n⟩
    have hparseval := b.sum_sq_norm_inner_right v
    have hvnorm : ‖v‖ = 1 := hunorm n
    rw [hvnorm, one_pow] at hparseval
    exact hparseval
  have hsum_zero :
      Tendsto (fun n : ℕ ↦ ∑ i : Fin (Module.finrank ℂ M), ‖⟪(b i : H), u n⟫_ℂ‖ ^ 2)
        atTop (𝓝 0) := by
    have hterm :
        ∀ i : Fin (Module.finrank ℂ M),
          Tendsto (fun n : ℕ ↦ ‖⟪(b i : H), u n⟫_ℂ‖ ^ 2) atTop (𝓝 0) := fun i ↦ by
      have h1 : Tendsto (fun n ↦ ‖⟪(b i : H), u n⟫_ℂ‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (hinner0 (b i : H))
      simpa using h1.pow 2
    suffices ∀ s : Finset (Fin (Module.finrank ℂ M)),
        Tendsto (fun n : ℕ ↦ ∑ i ∈ s, ‖⟪(b i : H), u n⟫_ℂ‖ ^ 2) atTop (𝓝 0) from this Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hadd : Tendsto (fun n : ℕ ↦
          ‖⟪(b a : H), u n⟫_ℂ‖ ^ 2 + ∑ i ∈ s, ‖⟪(b i : H), u n⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hterm a).add ih
      exact hadd.congr fun n ↦ (Finset.sum_insert ha).symm
  have h10 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hsum_zero.congr hsum_one
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h10
  norm_num at heq

end Papers.arxiv_2501_01296
