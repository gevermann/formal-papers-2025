module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.NonVacuityK1
public import PaperLib.Analysis.Matrix.DavisKahan

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Refutation of `Lemma B.1` Eq. `(B.1)` and Shared `K = 1` Witness (`arxiv-2508.11619`)

This module constructs the shared `K = 1` affine approximate factor model witness family
(`k1AffineModel c`, satisfying `IsMarkovianSVineModel`, `Assumption1`–`Assumption3`, and the rate
regime $T^{4/\delta_\varepsilon + 1} \ll N \ll \exp(T^{1/5})$), proves PCA factor existence
(`exists_isPCAFactors_k1`), and proves the standard-Lean-axiom (`propext`, `Classical.choice`,
`Quot.sound`) refutation `lemmaB1_eqB1_refuted` of literal `Lemma B.1` eq. `(B.1)`
(`MainScript-July.tex` L1450–1454) both pathwise and almost surely via Paley–Zygmund block
amplification and the second Borel–Cantelli lemma. The remaining refutations and the sound
`Theorem 4.1` eq. `(4.6)` reduction are formalized in `Papers.arxiv_2508_11619.RefutedTheorem4`.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Shared `K = 1` Affine Witness Family and PCA Factor Existence -/

private def k1PreVine11 : PreVine (ℤ × Fin 1) 1 where
  verts0 := windowVerts 1 1
  edges
    | ⟨0, _⟩ => {s(((0 : ℤ), (0 : Fin 1)), ((1 : ℤ), (0 : Fin 1)))}

/-- Canonical `K = 1, p = 1` stationary S-vine used for `K = 1` counterexamples. -/
def k1SVine11 : SVine 1 1 where
  vine := k1PreVine11
  verts0_eq := rfl
  isRVine := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (windowVerts 1 1).card = 1 + 1; rw [card_windowVerts]
    · intro k e he; fin_cases k
      simp only [k1PreVine11, Finset.mem_singleton] at he; subst he
      simp [Sym2.mk_isDiag_iff]
    · intro k e he u hu; fin_cases k
      change e ∈ ({s(((0 : ℤ), (0 : Fin 1)), ((1 : ℤ), (0 : Fin 1)))} : Finset _) at he
      rw [Finset.mem_singleton] at he; subst he
      dsimp only; rw [PreVine.verts_zero]; change u ∈ windowVerts 1 1
      rw [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> rw [mem_windowVerts_one_iff] <;> norm_num
    · intro k; fin_cases k
      have hw0 : ((0 : ℤ), (0 : Fin 1)) ∈ k1PreVine11.verts 0 := by
        rw [PreVine.verts_zero]; change _ ∈ windowVerts 1 1
        rw [mem_windowVerts_one_iff]; left; rfl
      have hw1 : ((1 : ℤ), (0 : Fin 1)) ∈ k1PreVine11.verts 0 := by
        rw [PreVine.verts_zero]; change _ ∈ windowVerts 1 1
        rw [mem_windowVerts_one_iff]; right; rfl
      let v0 : ↥(k1PreVine11.verts 0) := ⟨(0, 0), hw0⟩
      let v1 : ↥(k1PreVine11.verts 0) := ⟨(1, 0), hw1⟩
      let idx : ↥(k1PreVine11.verts 0) → Fin 2 := fun v ↦ if v.1.1 = 0 then 0 else 1
      let inv : Fin 2 → ↥(k1PreVine11.verts 0) := fun i ↦ if i = 0 then v0 else v1
      have hv_cases (v : ↥(k1PreVine11.verts 0)) : v = v0 ∨ v = v1 := by
        rcases v with ⟨⟨t, j⟩, hv⟩
        change (t, j) ∈ k1PreVine11.verts 0 at hv; rw [PreVine.verts_zero] at hv
        have ht := (mem_windowVerts_one_iff (t, j)).mp hv
        fin_cases j; rcases ht with rfl | rfl <;> [left; right] <;> rfl
      let eqv : ↥(k1PreVine11.verts 0) ≃ Fin 2 :=
        ⟨idx, inv, fun v ↦ by rcases hv_cases v with rfl | rfl <;> rfl,
          fun i ↦ by fin_cases i <;> rfl⟩
      have heqv (v : ↥(k1PreVine11.verts 0)) : eqv v = idx v := rfl
      have hiso : (k1PreVine11.levelGraph 0) ≃g SimpleGraph.pathGraph 2 :=
        ⟨eqv, fun {a b} ↦ by
          rw [PreVine.levelGraph_adj, SimpleGraph.pathGraph_adj, heqv, heqv]
          rcases hv_cases a with rfl | rfl <;> rcases hv_cases b with rfl | rfl <;>
            simp [idx, v0, v1, k1PreVine11]⟩
      exact (SimpleGraph.Iso.isTree_iff hiso).mpr (SimpleGraph.isTree_pathGraph_add_one 1)
    · intro k hk; omega
  transInv := by
    rw [isWindowTranslationInvariant_def]
    intro k e he τ hτ; fin_cases k
    change e ∈ ({s(((0 : ℤ), (0 : Fin 1)), ((1 : ℤ), (0 : Fin 1)))} : Finset _) at he
    rw [Finset.mem_singleton] at he; subst he
    have hm0 : shiftVertex τ (0, (0 : Fin 1)) ∈
        completeUnion 1 (timeShiftNode τ s((0, (0 : Fin 1)), (1, (0 : Fin 1)))) :=
      shiftVertex_mem_completeUnion_shift (by rw [completeUnion_succ, completeUnion_zero]; simp)
    have hm1 : shiftVertex τ (1, (0 : Fin 1)) ∈
        completeUnion 1 (timeShiftNode τ s((0, (0 : Fin 1)), (1, (0 : Fin 1)))) :=
      shiftVertex_mem_completeUnion_shift (by rw [completeUnion_succ, completeUnion_zero]; simp)
    have h0 := (mem_windowVerts_one_iff _).mp (hτ _ hm0)
    have h1 := (mem_windowVerts_one_iff _).mp (hτ _ hm1)
    rw [shiftVertex_apply] at h0 h1
    have hτ0 : τ = 0 := by omega
    subst hτ0; rw [timeShiftNode_zero_lag]; exact Finset.mem_singleton_self _

/-- Sample space for the bi-infinite i.i.d. `K = 1` witness process. -/
abbrev k1Omega : Type := ℤ → (ℝ × (ℕ → Bool))

/-- Product probability measure on `k1Omega` with bump-density factors and Rademacher errors. -/
def k1Mu : Measure k1Omega := omegaProdMeasure nuBump

theorem k1Mu_def : k1Mu = omegaProdMeasure nuBump := (rfl)

scoped instance instIsProbabilityMeasureK1Mu : IsProbabilityMeasure k1Mu :=
  let _ := isProbabilityMeasure_nuBump
  isProbabilityMeasure_omegaProdMeasure nuBump

lemma isProbabilityMeasure_k1Mu : IsProbabilityMeasure k1Mu := inferInstance

lemma k1Omega_nontrivial : Nontrivial k1Omega := by
  refine ⟨⟨fun _ ↦ (0, fun _ ↦ false), fun _ ↦ (1, fun _ ↦ false), fun h ↦ ?_⟩⟩
  have h0 : (0 : ℝ) = 1 := congrArg (fun f ↦ (f 0).1) h
  norm_num at h0

/-- Mean-shifted `K = 1` approximate factor process `F_t = Z_t + c`, `λ_i = 1`, Rademacher `ε`. -/
def k1AffineModel (c : ℝ) : ApproxFactorProcess k1Omega 1 where
  F t ω := ![(ω t).1 + c]
  loadings _ _ := 1
  eps t i ω := boolRad ((ω t).2 i)

@[simp]
lemma k1AffineModel_F_apply (c : ℝ) (t : ℤ) (ω : k1Omega) (k : Fin 1) :
    (k1AffineModel c).F t ω k = (ω t).1 + c := by
  fin_cases k; rfl

@[simp]
lemma k1AffineModel_loadings (c : ℝ) (i : ℕ) (k : Fin 1) :
    (k1AffineModel c).loadings i k = 1 := (rfl)

@[simp]
lemma k1AffineModel_eps (c : ℝ) (t : ℤ) (i : ℕ) (ω : k1Omega) :
    (k1AffineModel c).eps t i ω = boolRad ((ω t).2 i) := (rfl)

/-- Marginal projection density of `h^\top F_t` for `k1AffineModel c`. -/
def gAffine (c : ℝ) (h : Fin 1 → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ h 0 then rhoBump (x - c) else rhoBump (-x - c)

theorem gAffine_def (c : ℝ) (h : Fin 1 → ℝ) (x : ℝ) :
    gAffine c h x = if 0 ≤ h 0 then rhoBump (x - c) else rhoBump (-x - c) := (rfl)

lemma k1Affine_F_meas (c : ℝ) (t : ℤ) (j : Fin 1) :
    Measurable (fun ω ↦ (k1AffineModel c).F t ω j) := by
  fin_cases j; dsimp [k1AffineModel]; fun_prop

lemma k1_coord_map (t : ℤ) :
    k1Mu.map (fun ω : k1Omega ↦ (ω t).1) = nuBump := by
  have := isProbabilityMeasure_nuBump; have := isProbabilityMeasure_nuBoolSeq
  dsimp only [k1Mu]; rw [omegaProdMeasure_def]
  change (Measure.infinitePi (fun _ : ℤ ↦ nuBump.prod nuBoolSeq)).map
    (Prod.fst ∘ fun ω ↦ ω t) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply t), Measure.infinitePi_map_eval]
  simp

lemma k1Affine_coord_ae_abs_le_one (t : ℤ) :
    ∀ᵐ ω : k1Omega ∂k1Mu, |(ω t).1| ≤ 1 := by
  have hm : Measurable (fun ω : k1Omega ↦ (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  exact ae_of_ae_map hm.aemeasurable (by rw [k1_coord_map t]; exact nuBump_ae_abs_le_one)

lemma k1Affine_F_iIndepFun (c : ℝ) :
    iIndepFun (fun (t : ℤ) (ω : k1Omega) ↦ (k1AffineModel c).F t ω 0) k1Mu := by
  have := isProbabilityMeasure_nuBump; have := isProbabilityMeasure_nuBoolSeq
  rw [k1Mu_def, omegaProdMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ nuBump.prod nuBoolSeq)
    (X := fun _ (p : ℝ × (ℕ → Bool)) ↦ p.1 + c) (fun _ ↦ measurable_fst.add_const c)

lemma k1Affine_map_F_eval (c : ℝ) (t : ℤ) :
    k1Mu.map (fun ω ↦ (k1AffineModel c).F t ω 0) = nuBump.map (· + c) := by
  have hm : Measurable (fun ω : k1Omega ↦ (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  change k1Mu.map ((· + c) ∘ fun ω : k1Omega ↦ (ω t).1) = _
  rw [← Measure.map_map (measurable_add_const c) hm, k1_coord_map t]

private lemma withDensity_map_add_right {f : ℝ → ℝ≥0∞} (hf : Measurable f) (c : ℝ) :
    (volume.withDensity f).map (· + c) = volume.withDensity (fun y ↦ f (y - c)) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const c) hs, withDensity_apply _
    (hs.preimage (measurable_add_const c)), withDensity_apply _ hs]
  simp_rw [← lintegral_indicator (hs.preimage (measurable_add_const c)),
    ← lintegral_indicator hs]
  have hmap : Measure.map (· + c) (volume : Measure ℝ) = volume := map_add_right_eq_self _ c
  have hm : Measurable (s.indicator fun a ↦ f (a - c)) :=
    (hf.comp (measurable_sub_const c)).indicator hs
  conv_rhs => rw [← hmap, lintegral_map hm (measurable_add_const c)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x + c ∈ s <;> simp [Set.indicator, Set.mem_preimage, hx]

lemma k1Affine_proj_map (c : ℝ) (h : Fin 1 → ℝ) (hh : vecNorm h = 1) :
    k1Mu.map (fun ω ↦ ∑ k : Fin 1, h k * (k1AffineModel c).F 1 ω k) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gAffine c h x)) := by
  have hh0 : h 0 = 1 ∨ h 0 = -1 := by
    simp only [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] at hh
    exact (abs_eq (by norm_num)).mp hh
  have hm_rho : Measurable (fun x ↦ ENNReal.ofReal (rhoBump x)) :=
    ENNReal.measurable_ofReal.comp continuous_rhoBump.measurable
  have h1m : Measurable (fun ω : k1Omega ↦ (ω 1).1) :=
    measurable_fst.comp (measurable_pi_apply 1)
  rw [show (fun ω ↦ ∑ k : Fin 1, h k * (k1AffineModel c).F 1 ω k) =
    fun ω ↦ h 0 * (k1AffineModel c).F 1 ω 0 from funext fun _ ↦ by simp]
  rcases hh0 with h1 | hm1
  · simp only [h1, one_mul, gAffine, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    rw [k1Affine_map_F_eval c 1, nuBump_def, withDensity_map_add_right hm_rho c]
  · simp only [hm1, neg_one_mul, gAffine, show ¬ (0 : ℝ) ≤ -1 by norm_num, ↓reduceIte]
    have hcomp : (fun ω : k1Omega ↦ -(k1AffineModel c).F 1 ω 0) =
        (· + (-c)) ∘ Neg.neg ∘ fun ω : k1Omega ↦ (ω 1).1 := by
      ext ω; dsimp [k1AffineModel]; ring
    rw [hcomp, ← Measure.map_map (measurable_add_const (-c)) (measurable_neg.comp h1m),
      ← Measure.map_map measurable_neg h1m,
      k1_coord_map 1, nuBump_map_neg, nuBump_def, withDensity_map_add_right hm_rho (-c)]
    congrm volume.withDensity fun x ↦ ENNReal.ofReal ?_
    rw [sub_neg_eq_add, ← rhoBump_neg (x + c)]; ring_nf

lemma k1Affine_assumption1 (c : ℝ) :
    Assumption1 k1Mu (k1AffineModel c) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.diagonal ![1 / 9]) (gAffine c) 4 := by
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  have hmu : k1Mu = Measure.infinitePi (fun _ : ℤ ↦ nuBump.prod nuBoolSeq) :=
    omegaProdMeasure_def nuBump
  have hstat := stationary_and_betaMixing_of_infinitePi (nuBump.prod nuBoolSeq)
    (fun (p : ℝ × (ℕ → Bool)) ↦ (![p.1 + c], fun i ↦ boolRad (p.2 i)))
    (Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j; exact measurable_fst.add_const c)
      (measurable_pi_iff.mpr fun i ↦
        measurable_boolRad.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hcoord1 : Measurable (fun ω : k1Omega ↦ (ω 1).1) :=
    measurable_fst.comp (measurable_pi_apply 1)
  have hae_le : ∀ᵐ ω ∂k1Mu, |(ω 1).1| ≤ 1 :=
    ae_of_ae_map hcoord1.aemeasurable (by rw [k1_coord_map 1]; exact nuBump_ae_abs_le_one)
  have h_abs_le : ∀ᵐ ω ∂k1Mu, |(k1AffineModel c).F 1 ω 0| ≤ |c| + 1 := by
    filter_upwards [hae_le] with ω hω
    dsimp [k1AffineModel]; exact (abs_add_le _ _).trans (by linarith)
  have h_id_mem : MemLp (fun ω : k1Omega ↦ (ω 1).1) 2 k1Mu :=
    MemLp.of_bound hcoord1.aestronglyMeasurable 1 hae_le
  have h_F_mem : MemLp (fun ω : k1Omega ↦ (k1AffineModel c).F 1 ω 0) 2 k1Mu :=
    MemLp.of_bound (k1Affine_F_meas c 1 0).aestronglyMeasurable (|c| + 1) h_abs_le
  refine
    { F_meas := fun t ↦ measurable_pi_iff.mpr (k1Affine_F_meas c t)
      eps_meas := fun t i ↦ measurable_boolRad_coord t i
      stationary := hmu ▸ hstat.1
      beta_mixing := hmu ▸ hstat.2
      sigmaL_posDef := Matrix.PosDef.one
      lam_rate := ⟨0, le_rfl, fun N hN ↦ ?_⟩
      lam_unif_bound := ⟨1, by norm_num, fun _ ↦ by
        simp [k1AffineModel, vecNorm_apply, vecSqNorm_apply]⟩
      sigmaF_posDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
      sigmaF_eq := fun j k ↦ ?_
      eps_mean_zero := fun t i ↦ boolRad_mean_zero nuBump t i
      eps_F_uncorr := fun t i k ↦ by
        fin_cases k
        exact boolRad_F_uncorr nuBump (fun x ↦ x + c) (measurable_add_const c)
          (((integrable_const 1).mono' measurable_id.aestronglyMeasurable
            nuBump_ae_abs_le_one).add (integrable_const c))
          t i
      subgauss_moments := ?_
      deltaEps_gt_two := by norm_num
      lam_eps_moment := boolRad_lam_eps_moment nuBump (k1AffineModel c).loadings (B := 1)
        (by norm_num) fun _ k ↦ by fin_cases k; simp [k1AffineModel]
      eps_quad_moment := boolRad_quad_moment nuBump
      pop_eigs_distinct := fun _ i j hij ↦ by fin_cases i; fin_cases j; simp at hij
      proj_density_nonneg := fun h _ x ↦ by
        dsimp [gAffine]; split_ifs <;> exact rhoBump_nonneg _
      proj_density_eq := k1Affine_proj_map c
      proj_supp_bounded := ⟨|c| + 1, fun h _ ↦ closure_minimal (fun x hx ↦ ?_) isClosed_Icc⟩
      proj_sup_pos := ⟨35 / 32, by norm_num, fun h _ ↦ ?_⟩
      proj_deriv_bounded := ⟨105 / 16, fun h _ ↦ ?_⟩
      proj_log_moment := ?_ }
  · have hcov : sampleLoadingsCov (k1AffineModel c).loadings N = 1 := by
      ext j k; fin_cases j; fin_cases k
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sampleLoadingsCov_def, Matrix.smul_apply, Matrix.sum_apply]
      simp [k1AffineModel, outerProd_apply, smul_eq_mul, hNr]
    rw [hcov, sub_self, Matrix.spectralNorm_zero, zero_mul]
  · fin_cases j; fin_cases k
    change (1 / 9 : ℝ) =
      cov[fun ω ↦ (k1AffineModel c).F 1 ω 0, fun ω ↦ (k1AffineModel c).F 1 ω 0; k1Mu]
    have hmean0 : ∫ ω : k1Omega, (ω 1).1 ∂k1Mu = 0 := by
      change ∫ ω : k1Omega, id (ω 1).1 ∂k1Mu = 0
      rw [← integral_map hcoord1.aemeasurable measurable_id.aestronglyMeasurable, k1_coord_map 1]
      simpa using integral_id_nuBump
    have hm2 : ∫ ω : k1Omega, (ω 1).1 ^ 2 ∂k1Mu = 1 / 9 := by
      change ∫ ω : k1Omega, (fun x : ℝ ↦ x ^ 2) (ω 1).1 ∂k1Mu = 1 / 9
      rw [← integral_map hcoord1.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable,
        k1_coord_map 1, integral_sq_nuBump]
    have hint0 : Integrable (fun ω : k1Omega ↦ (ω 1).1) k1Mu :=
      h_id_mem.integrable one_le_two
    have hint_c : Integrable (fun ω : k1Omega ↦ (ω 1).1 + c) k1Mu :=
      hint0.add (integrable_const c)
    have hcov_eq : cov[fun ω : k1Omega ↦ (k1AffineModel c).F 1 ω 0,
        fun ω : k1Omega ↦ (k1AffineModel c).F 1 ω 0; k1Mu] =
        cov[fun ω : k1Omega ↦ (ω 1).1, fun ω : k1Omega ↦ (ω 1).1; k1Mu] := by
      change cov[fun ω : k1Omega ↦ (ω 1).1 + c, fun ω : k1Omega ↦ (ω 1).1 + c; k1Mu] = _
      exact (covariance_add_const_left hint0 c).trans (covariance_add_const_right hint0 c)
    rw [hcov_eq, covariance_eq_sub h_id_mem h_id_mem, hmean0, mul_zero, sub_zero]
    simp_rw [← sq]
    exact hm2.symm
  · refine ⟨1, max (Real.exp ((|c| + 1) ^ 2)) (Real.exp 1), by norm_num, ?_, fun t i ↦ ?_⟩
    · simp_rw [vecSqNorm_apply, Fin.sum_univ_one]
      refine (integrable_const (Real.exp ((|c| + 1) ^ 2))).mono'
        ((Real.measurable_exp.comp
          (measurable_const.mul ((k1Affine_F_meas c 1 0).pow_const 2))).aestronglyMeasurable) ?_
      filter_upwards [h_abs_le] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_le_exp, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    · have h1 : (fun ω ↦ Real.exp (1 * ((k1AffineModel c).eps t i ω) ^ 2)) =
          fun _ ↦ Real.exp 1 := by
        ext ω; dsimp [k1AffineModel]; cases (ω t).2 i <;> simp [boolRad_apply]
      rw [h1]; exact ⟨integrable_const _, by simp⟩
  · by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have hgt : |c| + 1 < |x| := lt_abs.mpr (hnot.elim (fun h ↦ Or.inr (by linarith)) Or.inl)
    apply hx; dsimp [gAffine]; split_ifs
    · exact rhoBump_eq_zero_of_one_lt_abs (by
        have := abs_sub_abs_le_abs_sub x c; linarith)
    · exact rhoBump_eq_zero_of_one_lt_abs (by
        have := abs_sub_abs_le_abs_sub (-x) c; rw [abs_neg] at this; linarith)
  · refine ⟨if 0 ≤ h 0 then c else -c, subset_closure ?_, ?_⟩
    · change gAffine c h (if 0 ≤ h 0 then c else -c) ≠ 0
      dsimp [gAffine]; split_ifs <;> simp [rhoBump_apply]
    · dsimp [gAffine]; split_ifs <;> norm_num [rhoBump_apply]
  · rw [show gAffine c h = fun x ↦ if 0 ≤ h 0 then rhoBump (x - c) else rhoBump (-x - c)
        from funext fun _ ↦ rfl]
    split_ifs with hh0
    · refine ⟨(contDiff_rhoBump.of_le (by norm_num)).comp
          (contDiff_id.sub contDiff_const), fun x _ ↦ ?_⟩
      have hf : DifferentiableAt ℝ (fun y : ℝ ↦ y - c) x :=
        differentiableAt_id.sub (differentiableAt_const c)
      rw [show (fun x ↦ rhoBump (x - c)) = rhoBump ∘ (fun y ↦ y - c) from rfl,
        deriv_comp x (contDiff_rhoBump.differentiable (by norm_num) _) hf]
      have hd : deriv (fun y : ℝ ↦ y - c) x = 1 := by simp
      rw [hd, mul_one]
      exact abs_deriv_rhoBump_le (x - c)
    · refine ⟨(contDiff_rhoBump.of_le (by norm_num)).comp
          (contDiff_id.neg.sub contDiff_const), fun x _ ↦ ?_⟩
      have hf : DifferentiableAt ℝ (fun y : ℝ ↦ -y - c) x :=
        differentiableAt_id.neg.sub (differentiableAt_const c)
      rw [show (fun x ↦ rhoBump (-x - c)) = rhoBump ∘ (fun y ↦ -y - c) from rfl,
        deriv_comp x (contDiff_rhoBump.differentiable (by norm_num) _) hf]
      have hd : deriv (fun y : ℝ ↦ -y - c) x = -1 := by simp
      rw [hd, mul_neg_one, abs_neg]
      exact abs_deriv_rhoBump_le (-x - c)
  · refine ⟨1, 32 * (|c| + 1), by norm_num, fun h hh ↦ ?_⟩
    have hZ_meas : Measurable (fun ω ↦ ∑ k : Fin 1, h k * (k1AffineModel c).F 1 ω k) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (k1Affine_F_meas c 1 k)
    have hg_meas : Measurable (gAffine c h) := by
      rw [show gAffine c h = fun x ↦ if 0 ≤ h 0 then rhoBump (x - c) else rhoBump (-x - c)
        from funext fun _ ↦ rfl]
      split_ifs
      · exact continuous_rhoBump.measurable.comp (measurable_sub_const c)
      · exact continuous_rhoBump.measurable.comp (measurable_neg.sub_const c)
    refine proj_log_moment_of_density hZ_meas hg_meas
      (fun x ↦ by dsimp [gAffine]; split_ifs <;> exact rhoBump_nonneg _)
      (fun x ↦ by dsimp [gAffine]; split_ifs <;> exact (rhoBump_le _).trans (by norm_num))
      (by positivity) (fun x hx ↦ ?_) (k1Affine_proj_map c h hh)
    dsimp [gAffine]; split_ifs
    · exact rhoBump_eq_zero_of_one_lt_abs (by have := abs_sub_abs_le_abs_sub x c; linarith)
    · exact rhoBump_eq_zero_of_one_lt_abs (by
        have := abs_sub_abs_le_abs_sub (-x) c; rw [abs_neg] at this; linarith)

lemma k1Affine_isMarkovianSVine (c : ℝ) :
    IsMarkovianSVineModel k1Mu 1 1 (k1AffineModel c).F k1SVine11
      ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩ := by
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  refine isMarkovianSVineModel_indep k1Mu 1 1 (k1AffineModel c).F (k1Affine_F_meas c) ?_
    (fun t j ↦ ?_) k1SVine11
  · exact ((k1Affine_F_iIndepFun c).precomp (f := fun (t : ℤ) ω ↦ (k1AffineModel c).F t ω 0)
      (g := fun v : ℤ × Fin 1 ↦ v.1) fun ⟨_, j₁⟩ ⟨_, j₂⟩ h ↦ by
        fin_cases j₁; fin_cases j₂; exact Prod.ext h rfl).congr
      fun ⟨_, j⟩ ↦ Filter.Eventually.of_forall fun _ ↦ by fin_cases j; rfl
  · fin_cases j; dsimp; rw [k1Affine_map_F_eval c t]
    refine ⟨fun x ↦ ?_⟩
    rw [Measure.map_apply (measurable_add_const c) (measurableSet_singleton x)]
    have hpre : (· + c) ⁻¹' ({x} : Set ℝ) = {x - c} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hpre, nullSingletonClass_nuBump.1]

lemma k1Affine_joint_witness (c : ℝ) :
    let PH₁ := Fin 1 → Fin (1 - 1) → ℝ
    let SigmaL₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let SigmaF₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 9]
    let v0₁ : Fin 1 → ℝ := ![1 / 9]
    let U0₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R0₁ : Matrix (Fin 1) (Fin 1) ℝ := rotMatrix0 SigmaL₁ v0₁ U0₁
    let C₁ : VineCopulaFamily (ℤ × Fin 1) k1SVine11.vine :=
      ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩
    let Gc : PH₁ → Fin 1 → ℝ → ℝ := fun _ _ x ↦ cdf nuBump (x / 3 - c)
    let phic : PH₁ × ℝ → (PH₁ → Fin 1 → ℝ → ℝ) → (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ :=
      fun θ ν x _ ↦ θ.2 + (ν θ.1 0 0 - Gc θ.1 0 0) + (x 0 0 - 3 * c)
    let psic : PH₁ → Fin 1 → ℝ := fun _ _ ↦ 0
    Nontrivial k1Omega ∧ IsProbabilityMeasure k1Mu ∧
    IsMarkovianSVineModel k1Mu 1 1 (k1AffineModel c).F k1SVine11 C₁ ∧
    Assumption1 k1Mu (k1AffineModel c) SigmaL₁ SigmaF₁ (gAffine c) 4 ∧
    Assumption2 atTop TSeq rhoBump bSeq ∧
    U0₁ᵀ * popGramMat SigmaL₁ SigmaF₁ * U0₁ = limitEigMat v0₁ ∧
    U0₁ * U0₁ᵀ = 1 ∧ U0₁ᵀ * U0₁ = 1 ∧ (∀ i : Fin 1, 0 < v0₁ i) ∧
    sphericalRotMatrix 1 (0 : PH₁) = 1 ∧ R0₁ = !![3] ∧
    Assumption3 k1Mu (k1AffineModel c).F R0₁ Set.univ (Set.Icc (-1) 1) (0, 0) Gc phic psic ∧
    IsMuchLess atTop (fun m ↦ (TSeq m : ℝ) ^ (4 / (4 : ℝ) + 1)) (fun m ↦ (NSeq m : ℝ)) ∧
    IsMuchLess atTop (fun m ↦ (NSeq m : ℝ))
      (fun m ↦ Real.exp ((TSeq m : ℝ) ^ (1 / 5 : ℝ))) := by
  intro PH₁ SigmaL₁ SigmaF₁ v0₁ U0₁ R0₁ C₁ Gc phic psic
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have hcov : Matrix.covSqrt SigmaL₁ = 1 :=
    ((Matrix.PosSemidef.one.eq_covSqrt_iff Matrix.PosSemidef.one).mpr (Matrix.one_mul 1)).symm
  have hR0 : R0₁ = !![3] := by
    ext i j; fin_cases i; fin_cases j
    have hsq : (Real.sqrt (1 / 9 : ℝ))⁻¹ = 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    simpa [R0₁, rotMatrix0_def, hcov, v0₁, U0₁] using hsq
  have hcoord1 : Measurable (fun ω : k1Omega ↦ (ω 1).1) :=
    measurable_fst.comp (measurable_pi_apply 1)
  have hmean0 : ∫ ω : k1Omega, (ω 1).1 ∂k1Mu = 0 := by
    change ∫ ω : k1Omega, id (ω 1).1 ∂k1Mu = 0
    rw [← integral_map hcoord1.aemeasurable measurable_id.aestronglyMeasurable, k1_coord_map 1]
    simpa using integral_id_nuBump
  have hae : ∀ᵐ ω ∂k1Mu, |(ω 1).1| ≤ 1 :=
    ae_of_ae_map hcoord1.aemeasurable (by rw [k1_coord_map 1]; exact nuBump_ae_abs_le_one)
  have hint0 : Integrable (fun ω : k1Omega ↦ (ω 1).1) k1Mu :=
    (integrable_const 1).mono' hcoord1.aestronglyMeasurable hae
  have hF_int : Integrable (fun ω : k1Omega ↦ (k1AffineModel c).F 1 ω 0) k1Mu := by
    change Integrable (fun ω : k1Omega ↦ (ω 1).1 + c) k1Mu
    exact hint0.add (integrable_const c)
  have hmean_sub : ∫ ω : k1Omega, 3 * (k1AffineModel c).F 1 ω 0 - 3 * c ∂k1Mu = 0 := by
    have heq : (fun ω : k1Omega ↦ 3 * (k1AffineModel c).F 1 ω 0 - 3 * c) =
        fun ω ↦ 3 * (ω 1).1 := by ext ω; dsimp [k1AffineModel]; ring
    rw [heq, integral_const_mul, hmean0, mul_zero]
  refine ⟨k1Omega_nontrivial, isProbabilityMeasure_k1Mu, k1Affine_isMarkovianSVine c,
    k1Affine_assumption1 c, assumption2_witness, ?_, by simp [U0₁], by simp [U0₁],
    fun i ↦ by fin_cases i; norm_num [v0₁], ?_, hR0, ?_, rates_isMuchLess.1, rates_isMuchLess.2⟩
  · ext i j; fin_cases i; fin_cases j
    simp [popGramMat_def, hcov, SigmaF₁, limitEigMat_def, v0₁, U0₁]
  · ext r i; fin_cases r; fin_cases i; simp [sphericalRotMatrix_apply, sphericalUnitVec_def]
  · have : CompactSpace PH₁ := inferInstanceAs (CompactSpace (Fin 1 → Fin 0 → ℝ))
    have : Subsingleton PH₁ := inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
    let Lθ : (PH₁ × ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.snd ℝ PH₁ ℝ
    let Lx : (Fin 2 → Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦
        { toFun := fun x ↦ x 0 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 2)) }
    let Lz : ((PH₁ × ℝ) × (Fin 2 → Fin 1 → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
      Lθ.comp (ContinuousLinearMap.fst ℝ (PH₁ × ℝ) (Fin 2 → Fin 1 → ℝ)) +
        Lx.comp (ContinuousLinearMap.snd ℝ (PH₁ × ℝ) (Fin 2 → Fin 1 → ℝ))
    have hphi_eq_θ (ν : PH₁ → Fin 1 → ℝ → ℝ) (x : Fin 2 → Fin 1 → ℝ) :
        (fun θ' : PH₁ × ℝ ↦ phic θ' ν x) =
          fun θ' ↦ Lθ θ' + (fun _ : Fin 1 ↦ (ν 0 0 0 - Gc 0 0 0) + (x 0 0 - 3 * c)) := by
      ext θ' j
      change θ'.2 + (ν θ'.1 0 0 - Gc θ'.1 0 0) + (x 0 0 - 3 * c) =
        θ'.2 + ((ν 0 0 0 - Gc 0 0 0) + (x 0 0 - 3 * c))
      rw [Subsingleton.elim θ'.1 0, add_assoc]
    have hphi_fderiv_θ (ν : PH₁ → Fin 1 → ℝ → ℝ) (x : Fin 2 → Fin 1 → ℝ) (θ : PH₁ × ℝ) :
        DifferentiableAt ℝ (fun θ' : PH₁ × ℝ ↦ phic θ' ν x) θ ∧
          fderiv ℝ (fun θ' : PH₁ × ℝ ↦ phic θ' ν x) θ = Lθ := by
      rw [hphi_eq_θ ν x]
      exact ⟨Lθ.differentiableAt.add_const _, by rw [fderiv_add_const]; exact Lθ.fderiv⟩
    have hphi_fderiv_x (θ : PH₁ × ℝ) (x : Fin 2 → Fin 1 → ℝ) :
        fderiv ℝ (fun x' : Fin 2 → Fin 1 → ℝ ↦ phic θ Gc x') x = Lx := by
      have heq : (fun x' : Fin 2 → Fin 1 → ℝ ↦ phic θ Gc x') =
          fun x' ↦ (fun _ : Fin 1 ↦ θ.2 - 3 * c) + Lx x' := by
        ext x' j
        change θ.2 + (Gc θ.1 0 0 - Gc θ.1 0 0) + (x' 0 0 - 3 * c) = (θ.2 - 3 * c) + x' 0 0
        rw [sub_self, add_zero]; ring
      rw [heq, fderiv_const_add]; exact Lx.fderiv
    refine
      { thetaH_compact := isCompact_univ
        thetaC_compact := isCompact_Icc
        thetaStar_interior := by
          rw [interior_prod_eq, interior_univ, interior_Icc]; exact ⟨trivial, by norm_num⟩
        score_zero_at_star := fun j ↦ by
          fin_cases j
          have heq : (fun ω : k1Omega ↦ phic (0, 0) Gc
              (fun s k ↦ ∑ l : Fin 1, R0₁ k l * (k1AffineModel c).F ((s.1 : ℤ) + 1) ω l) 0 +
              psic 0 0) = fun ω ↦ 3 * (k1AffineModel c).F 1 ω 0 - 3 * c := by
            ext ω; simp [phic, psic, hR0]
          rw [heq, hmean_sub]
        identifiable := fun ε hε ↦ ⟨ε, hε, fun θ _ hnorm ↦ ?_⟩
        phi_contDiff := by
          have heq : (fun z : (PH₁ × ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ phic z.1 Gc z.2) =
              fun z ↦ Lz z - (fun _ : Fin 1 ↦ 3 * c) := by
            ext z j
            change z.1.2 + (Gc z.1.1 0 0 - Gc z.1.1 0 0) + (z.2 0 0 - 3 * c) =
              (z.1.2 + z.2 0 0) - 3 * c
            rw [sub_self, add_zero]; ring
          rw [heq]; exact Lz.contDiff.sub contDiff_const
        phi_envelope := ⟨fun ω ↦ 1 + 3 * |c| + 3 * |(k1AffineModel c).F 1 ω 0|,
          ((integrable_const _).add (hF_int.abs.const_mul 3)), fun θ hθ ω ↦ ?_⟩
        phi_theta_deriv_envelope := ⟨fun _ ↦ ‖Lθ‖, integrable_const _, fun θ _ ω ↦ by
          let xω : Fin 2 → Fin 1 → ℝ := fun s k ↦
            ∑ l : Fin 1, R0₁ k l * (k1AffineModel c).F ((s.1 : ℤ) + 1) ω l
          exact (congrArg norm (hphi_fderiv_θ Gc xω θ).2).le⟩
        phi_nuisance_lip := ⟨1, by norm_num, fun _ ↦ 1, integrable_const _,
          fun θ _ ν₁ ν₂ _ _ supDiff hs ω ↦ ?_⟩
        phi_mixed_deriv_differentiable := fun x ↦ by
          rw [show (fun θ : PH₁ × ℝ ↦ fderiv ℝ (fun x' ↦ phic θ Gc x') x) = fun _ ↦ Lx from
            funext fun θ ↦ hphi_fderiv_x θ x]
          exact differentiable_const Lx
        phi_mixed_deriv_continuous := fun θ _ ↦ by
          have hconst : (fun x : Fin 2 → Fin 1 → ℝ ↦
              fderiv ℝ (fun θ' : PH₁ × ℝ ↦ fderiv ℝ (fun x' ↦ phic θ' Gc x') x) θ) =
              fun _ ↦ 0 := funext fun x ↦ by
            have hLx : (fun θ' : PH₁ × ℝ ↦ fderiv ℝ (fun x' ↦ phic θ' Gc x') x) =
                fun _ ↦ Lx := funext fun θ' ↦ hphi_fderiv_x θ' x
            rw [hLx, fderiv_const_apply]
          rw [hconst]
          exact continuous_const
        phi_spatial_lip := ⟨1, by norm_num, 1, by norm_num, fun θ _ ν _ x y ↦ ?_⟩
        phi_theta_deriv_nuisance_lip := ⟨1, by norm_num, fun _ ↦ 1, integrable_const _,
          fun θ _ ν₁ ν₂ _ _ _ _ supDiff derivDiff hs hd ω ↦ ?_⟩ }
    · have hPH : θ.1 - (0 : PH₁) = 0 := Subsingleton.elim _ _
      have hC : ε < |θ.2| := by simpa [Prod.norm_def, hPH, Real.norm_eq_abs] using hnorm
      have hint : (fun j : Fin 1 ↦ ∫ ω, (phic θ Gc
          (fun s k ↦ ∑ l : Fin 1, R0₁ k l * (k1AffineModel c).F ((s.1 : ℤ) + 1) ω l) j +
          psic θ.1 j) ∂k1Mu) = fun _ ↦ θ.2 := by
        ext j; fin_cases j
        have heq : (fun ω ↦ phic θ Gc
            (fun s k ↦ ∑ l : Fin 1, R0₁ k l * (k1AffineModel c).F ((s.1 : ℤ) + 1) ω l) 0 +
            psic θ.1 0) = fun ω ↦ θ.2 + (3 * (k1AffineModel c).F 1 ω 0 - 3 * c) := by
          ext ω; simp [phic, psic, hR0]
        have hsub_int : Integrable (fun ω ↦ 3 * (k1AffineModel c).F 1 ω 0 - 3 * c) k1Mu :=
          (hF_int.const_mul 3).sub (integrable_const (3 * c))
        rw [heq, integral_add (integrable_const θ.2) hsub_int, integral_const, hmean_sub, add_zero]
        simp
      rw [hint, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      exact hC.le
    · have hC : |θ.2| ≤ 1 := abs_le.mpr hθ.2
      have hR00 : R0₁ 0 0 = 3 := by simp [hR0]
      have hsum : (∑ l : Fin 1, R0₁ 0 l * (k1AffineModel c).F (((0 : Fin 2).1 : ℤ) + 1) ω l) =
          3 * (k1AffineModel c).F 1 ω 0 := by rw [Fin.sum_univ_one, hR00]; rfl
      rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      dsimp only [phic]; rw [hsum, sub_self, add_zero]
      have h1 : |3 * (k1AffineModel c).F 1 ω 0 - 3 * c| ≤
          3 * |(k1AffineModel c).F 1 ω 0| + 3 * |c| := by
        calc |3 * (k1AffineModel c).F 1 ω 0 - 3 * c|
            ≤ |3 * (k1AffineModel c).F 1 ω 0| + |3 * c| := abs_sub _ _
          _ = 3 * |(k1AffineModel c).F 1 ω 0| + 3 * |c| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      calc |θ.2 + (3 * (k1AffineModel c).F 1 ω 0 - 3 * c)|
          ≤ |θ.2| + |3 * (k1AffineModel c).F 1 ω 0 - 3 * c| := abs_add_le _ _
        _ ≤ 1 + 3 * |c| + 3 * |(k1AffineModel c).F 1 ω 0| := by linarith
    · have hd : ∀ a : ℝ, (θ.2 + (ν₁ θ.1 0 0 - Gc θ.1 0 0) + (a - 3 * c)) -
          (θ.2 + (ν₂ θ.1 0 0 - Gc θ.1 0 0) + (a - 3 * c)) = ν₁ θ.1 0 0 - ν₂ θ.1 0 0 :=
        fun _ ↦ by ring
      rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, one_mul]
      dsimp only [phic]; rw [hd]; exact hs θ.1 0 0
    · simp only [phic, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs, one_mul]
      have hd : (θ.2 + (ν θ.1 0 0 - Gc θ.1 0 0) + (x 0 0 - 3 * c)) -
          (θ.2 + (ν θ.1 0 0 - Gc θ.1 0 0) + (y 0 0 - 3 * c)) = x 0 0 - y 0 0 := by ring
      rw [hd, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
      simpa [vecSqNorm_apply] using
        Finset.single_le_sum (f := fun s : Fin 2 ↦ (x s 0 - y s 0) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    · let xω : Fin 2 → Fin 1 → ℝ := fun s k ↦
        ∑ l : Fin 1, R0₁ k l * (k1AffineModel c).F ((s.1 : ℤ) + 1) ω l
      refine ⟨(hphi_fderiv_θ ν₁ xω θ).1, (hphi_fderiv_θ ν₂ xω θ).1, ?_⟩
      rw [(hphi_fderiv_θ ν₁ xω θ).2, (hphi_fderiv_θ ν₂ xω θ).2, sub_self, norm_zero, one_mul]
      exact add_nonneg ((abs_nonneg _).trans (hs 0 0 0)) ((norm_nonneg _).trans (hd 0 0 0))

lemma exists_isPCAFactors_k1 {T N : ℕ} (hT : 1 ≤ T) (X : Matrix (Fin T) (Fin N) ℝ) :
    ∃ Fhat : Matrix (Fin T) (Fin 1) ℝ, IsPCAFactors X hT Fhat := by
  let Ahat : Matrix (Fin T) (Fin T) ℝ := pcaSampleGram X
  have hAhat : Ahat.IsHermitian := isHermitian_pcaSampleGram X
  let i0 : Fin (Fintype.card (Fin T)) := finCongr (Fintype.card_fin T).symm ⟨0, hT⟩
  let j0 : Fin T := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin T))) i0
  let v0 : EuclideanSpace ℝ (Fin T) := hAhat.eigenvectorBasis j0
  have hv0_norm : ‖v0‖ = 1 := hAhat.eigenvectorBasis.orthonormal.1 j0
  have hv0_ne : ∃ t : Fin T, v0 t ≠ 0 := by
    by_contra h0; push Not at h0
    have hzero : v0 = 0 := PiLp.ext h0
    rw [hzero, norm_zero] at hv0_norm; norm_num at hv0_norm
  let nz : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ v0 t ≠ 0
  have hnz : nz.Nonempty := by
    rcases hv0_ne with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t0 : Fin T := nz.min' hnz
  have ht0_ne : v0 t0 ≠ 0 := (Finset.mem_filter.mp (nz.min'_mem hnz)).2
  let s : ℝ := if 0 < v0 t0 then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_pos : 0 < s * v0 t0 := by
    dsimp [s]; split_ifs with h
    · simpa using h
    · have hlt : v0 t0 < 0 := lt_of_le_of_ne (not_lt.mp h) ht0_ne
      linarith
  let Fhat : Matrix (Fin T) (Fin 1) ℝ := Matrix.of fun t _ ↦ Real.sqrt T * (s * v0 t)
  refine ⟨Fhat, ?_⟩
  rw [isPCAFactors_def, isRawPCAFactors_def]
  refine ⟨⟨?_, ?_⟩, fun k ↦ ?_⟩
  · ext t k; fin_cases k
    have heig : hAhat.eigenvalues j0 = sampleGramEig X (Fin.castLE hT 0) := by
      dsimp [j0, i0]; rw [sampleGramEig_def, hAhat.eigenvalues_apply_equivOfCardEq]; rfl
    have hmul := congrFun (hAhat.mulVec_eigenvectorBasis j0) t
    simp only [Pi.smul_apply, smul_eq_mul, heig] at hmul
    rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [Fin.sum_univ_one]
    change (∑ x : Fin T, Ahat t x * (Real.sqrt T * (s * v0 x))) =
      (Real.sqrt T * (s * v0 t)) * pcaEigMat X 1 hT 0 0
    have hlhs : (∑ x : Fin T, Ahat t x * (Real.sqrt T * (s * v0 x))) =
        (Real.sqrt T * s) * (Ahat *ᵥ v0.ofLp) t := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hlhs, hmul, pcaEigMat_def, Matrix.diagonal_apply_eq]
    ring
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hv0_sq : (∑ t : Fin T, v0 t ^ 2) = 1 := by
      have h := congrArg (· ^ 2) hv0_norm
      rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    calc ∑ t : Fin T, (Fhatᵀ 0 t) * Fhat t 0
        = ∑ t : Fin T, (Real.sqrt T * (s * v0 t)) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [Fhat, sq]
      _ = (Real.sqrt T) ^ 2 * s ^ 2 * ∑ t : Fin T, v0 t ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]; ring
      _ = T := by rw [Real.sq_sqrt (Nat.cast_nonneg T), hs_sq, hv0_sq, mul_one, mul_one]
  · fin_cases k; rw [isFirstNonzeroPos_def]
    intro t ht_zero ht_ne
    have hv0_t : v0 t ≠ 0 := by
      intro hz; apply ht_ne; dsimp [Fhat]; rw [hz, mul_zero, mul_zero]
    have ht_nz : t ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hv0_t⟩
    have hle : t0 ≤ t := nz.min'_le t ht_nz
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hs_pos
    · exfalso
      have h0 : Fhat t0 0 = 0 := ht_zero t0 hlt
      have h0' : Real.sqrt T * (s * v0 t0) = 0 := h0
      have hsqT : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      linarith [mul_pos hsqT hs_pos]

/-! ### 2. Refutation of `Lemma B.1` Eq. `(B.1)` -/

private lemma iIndepFun_finset_sum_of_pairwise_disjoint {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY_m : ∀ n, Measurable (Y n))
    (hY_ind : iIndepFun Y μ) {I : ι → Finset ℕ} (hdisj : Pairwise (Function.onFun Disjoint I)) :
    iIndepFun (fun k ω ↦ ∑ t ∈ I k, Y t ω) μ := by
  classical
  let f : ι → Ω → ℝ := fun k ω ↦ ∑ t ∈ I k, Y t ω
  have hf_m : ∀ k, Measurable (f k) := fun k ↦ Finset.measurable_sum _ fun t _ ↦ hY_m t
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    let U : Finset ℕ := S'.biUnion I
    have hUa : Disjoint (I a) U := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (fun h ↦ ha (h ▸ hb))
    have hind_raw := hY_ind.indepFun_finset (I a) U hUa hY_m
    have hm1 : Measurable (fun g : ↥(I a) → ℝ ↦ ∑ t : ↥(I a), g t) :=
      Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
    have hm2 : Measurable (fun (g : ↥U → ℝ) (k : ↥S') ↦
        ∑ t : ↥(I k.1), g ⟨t.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, t.2⟩⟩) :=
      measurable_pi_iff.mpr fun k ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
    have hind_a : f a ⟂ᵢ[μ] (fun ω (k : ↥S') ↦ f k.1 ω) := by
      have hcomp := hind_raw.comp hm1 hm2
      convert hcomp using 1
      · ext ω; exact (Finset.sum_coe_sort (I a) (fun t ↦ Y t ω)).symm
      · ext ω k; exact (Finset.sum_coe_sort (I k.1) (fun t ↦ Y t ω)).symm
    let T_set : Set (↥S' → ℝ) := Set.univ.pi fun k ↦ sets k.1
    have hT_m : MeasurableSet T_set :=
      MeasurableSet.univ_pi fun k ↦ hsets k.1 (Finset.mem_insert_of_mem k.2)
    have hfa_m : MeasurableSet (sets a) := hsets a (Finset.mem_insert_self a S')
    have hpre : (fun ω (k : ↥S') ↦ f k.1 ω) ⁻¹' T_set = ⋂ k ∈ S', f k ⁻¹' sets k := by
      ext ω; simp [T_set]
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← hpre,
      hind_a.measure_inter_preimage_eq_mul _ _ hfa_m hT_m, hpre,
      ih fun k hk ↦ hsets k (Finset.mem_insert_of_mem hk)]

private lemma block_ge_prob_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY_m : ∀ n, Measurable (Y n))
    (hY_ind : iIndepFun Y μ) (hY_b : ∀ n ω, |Y n ω| ≤ 1) (hY_mean : ∀ n, ∫ ω, Y n ω ∂μ = 0)
    {σsq : ℝ} (hσ_pos : 0 < σsq) (hY_var : ∀ n, ∫ ω, Y n ω ^ 2 ∂μ = σsq)
    {a q : ℕ} (hq : 1 ≤ q) :
    let c1 : ℝ := σsq ^ 2 / (8 * Real.sqrt 6 * Real.sqrt σsq)
    let p0 : ℝ := c1 ^ 2 / σsq
    0 < c1 ∧ 0 < p0 ∧
      p0 ≤ μ.real {ω | c1 * Real.sqrt q ≤ ∑ t ∈ Finset.Ico a (a + q), Y t ω} := by
  intro c1 p0
  have hc1_pos : 0 < c1 := by positivity
  have hp0_pos : 0 < p0 := by positivity
  refine ⟨hc1_pos, hp0_pos, ?_⟩
  let Y' : ℕ → Ω → ℝ := fun j ω ↦ Y (a + j) ω
  have hY'_m : ∀ j, Measurable (Y' j) := fun j ↦ hY_m (a + j)
  have hY'_ind : iIndepFun Y' μ := hY_ind.precomp (fun m n h ↦ by omega)
  let B : Ω → ℝ := fun ω ↦ ∑ j : Fin q, Y' j.1 ω
  have hB_eq (ω : Ω) : (∑ t ∈ Finset.Ico a (a + q), Y t ω) = B ω := by
    calc (∑ t ∈ Finset.Ico a (a + q), Y t ω)
        = ∑ t ∈ Finset.Ico (0 + a) (q + a), Y t ω := by rw [zero_add, add_comm a q]
      _ = ∑ j ∈ Finset.Ico 0 q, Y (a + j) ω := (Finset.sum_Ico_add (fun t ↦ Y t ω) 0 q a).symm
      _ = B ω := by rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hB_eq]
  have hB_m : Measurable B := Finset.measurable_sum _ fun j _ ↦ hY'_m j.1
  have hB_b : ∀ ω, |B ω| ≤ q := fun ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hY_b (a + j.1) ω).trans_eq (by simp))
  have hB_mem (k : ℕ) : Integrable (fun ω ↦ B ω ^ k) μ :=
    (integrable_const ((q : ℝ) ^ k)).mono' (hB_m.pow_const k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB_b ω) k)
  have hYi_mem (j : ℕ) : MemLp (Y' j) 2 μ :=
    MemLp.of_bound (hY'_m j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY_b (a + j) ω)
  have hB_mean : ∫ ω, B ω ∂μ = 0 := by
    dsimp [B]; rw [integral_finsetSum _ fun j _ ↦ (hYi_mem j.1).integrable one_le_two]
    simp [Y', hY_mean]
  have hB2_eq : ∫ ω, B ω ^ 2 ∂μ = (q : ℝ) * σsq := by
    have hvarB : variance B μ = ∫ ω, B ω ^ 2 ∂μ := by
      have hB2 : MemLp B 2 μ := MemLp.of_bound hB_m.aestronglyMeasurable q
        (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB_b ω)
      rw [variance_eq_integral hB2.aemeasurable, hB_mean]; simp
    rw [← hvarB]
    have hsum_eq : B = ∑ j ∈ (Finset.univ : Finset (Fin q)), fun ω ↦ Y' j.1 ω := by
      ext ω; simp [B]
    rw [hsum_eq, IndepFun.variance_sum (fun j _ ↦ hYi_mem j.1)
      (fun i _ j _ hij ↦ hY'_ind.indepFun (Fin.val_ne_of_ne hij))]
    have hYj (j : Fin q) : variance (fun ω ↦ Y' j.1 ω) μ = σsq := by
      rw [variance_eq_integral (hYi_mem j.1).aemeasurable]
      simp [Y', hY_mean, hY_var]
    simp [hYj]
  have hB4_le : ∫ ω, B ω ^ 4 ∂μ ≤ 3 * (q : ℝ) ^ 2 := by
    simpa [B] using (integral_sum_pow_two_and_four_of_iIndepFun hY'_m hY'_ind
      (by norm_num) (fun j ω ↦ hY_b (a + j) ω) (fun j ↦ hY_mean (a + j)) q).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let A : ℝ := Real.sqrt (6 / σsq) * Real.sqrt q
  have hA_pos : 0 < A := by positivity
  have hA_sq : A ^ 2 = 6 * (q : ℝ) / σsq := by
    dsimp [A]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hq_pos.le]; ring
  have hpt1 (ω : Ω) : B ω ^ 2 ≤ A * |B ω| + A⁻¹ ^ 2 * B ω ^ 4 := by
    by_cases hle : |B ω| ≤ A
    · have h1 : B ω ^ 2 = |B ω| * |B ω| := by rw [← sq_abs (B ω), sq]
      have h2 : |B ω| * |B ω| ≤ A * |B ω| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      linarith [mul_nonneg (sq_nonneg A⁻¹) (pow_nonneg (sq_nonneg (B ω)) 2)]
    · have hlt : A < |B ω| := not_le.mp hle
      have h1 : A ^ 2 < |B ω| ^ 2 := by nlinarith [abs_nonneg (B ω)]
      have h2 : B ω ^ 2 ≤ A⁻¹ ^ 2 * B ω ^ 4 := by
        have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA_pos
        have hprod : 1 ≤ A⁻¹ ^ 2 * |B ω| ^ 2 := by
          rw [inv_pow, inv_mul_eq_div, one_le_div hA2_pos]
          exact h1.le
        rw [← sq_abs (B ω), show B ω ^ 4 = (|B ω| ^ 2) ^ 2 by rw [sq_abs]; ring]
        nlinarith [sq_nonneg |B ω|, hprod]
      linarith [mul_nonneg hA_pos.le (abs_nonneg (B ω))]
  have hB_abs_int : Integrable (fun ω ↦ |B ω|) μ := (hB_mem 1).abs.congr
    (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hint1 : (q : ℝ) * σsq ≤ A * ∫ ω, |B ω| ∂μ + A⁻¹ ^ 2 * (3 * (q : ℝ) ^ 2) := by
    calc (q : ℝ) * σsq = ∫ ω, B ω ^ 2 ∂μ := hB2_eq.symm
      _ ≤ ∫ ω, A * |B ω| + A⁻¹ ^ 2 * B ω ^ 4 ∂μ :=
          integral_mono (hB_mem 2) ((hB_abs_int.const_mul _).add ((hB_mem 4).const_mul _)) hpt1
      _ = A * ∫ ω, |B ω| ∂μ + A⁻¹ ^ 2 * ∫ ω, B ω ^ 4 ∂μ := by
          rw [integral_add (hB_abs_int.const_mul _) ((hB_mem 4).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ A * ∫ ω, |B ω| ∂μ + A⁻¹ ^ 2 * (3 * (q : ℝ) ^ 2) := by gcongr
  have hinv_term : A⁻¹ ^ 2 * (3 * (q : ℝ) ^ 2) = (q : ℝ) * σsq / 2 := by
    rw [inv_pow, hA_sq]; field_simp; ring
  have hE_abs : 4 * c1 * Real.sqrt q ≤ ∫ ω, |B ω| ∂μ := by
    have hle : (q : ℝ) * σsq / 2 ≤ A * ∫ ω, |B ω| ∂μ := by linarith
    have hdiv : (q : ℝ) * σsq / (2 * A) ≤ ∫ ω, |B ω| ∂μ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine le_trans ?_ hdiv
    have h6 : Real.sqrt (6 / σsq) = Real.sqrt 6 / Real.sqrt σsq := Real.sqrt_div (by norm_num) σsq
    have hne1 : Real.sqrt σsq ≠ 0 := (Real.sqrt_pos.mpr hσ_pos).ne'
    have hne2 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne3 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hid : (4 * c1 * Real.sqrt q) * (2 * A) = (q : ℝ) * σsq := by
      dsimp [c1, A]
      rw [h6]
      calc (4 * (σsq ^ 2 / (8 * Real.sqrt 6 * Real.sqrt σsq)) * Real.sqrt q) *
            (2 * (Real.sqrt 6 / Real.sqrt σsq * Real.sqrt q))
          = (σsq ^ 2 / (Real.sqrt σsq * Real.sqrt σsq)) * (Real.sqrt q * Real.sqrt q) := by
            field_simp; ring
        _ = (σsq ^ 2 / σsq) * (q : ℝ) := by
            rw [Real.mul_self_sqrt hσ_pos.le, Real.mul_self_sqrt hq_pos.le]
        _ = (q : ℝ) * σsq := by field_simp
    rw [le_div_iff₀ (by positivity), hid]
  let Z : Ω → ℝ := fun ω ↦ max (B ω) 0
  have hZ_m : Measurable Z := hB_m.max measurable_const
  have hZ_int : Integrable Z μ :=
    (integrable_const (q : ℝ)).mono' hZ_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hB_b ω)) (Nat.cast_nonneg q))
  have hZ_eq : ∫ ω, Z ω ∂μ = (1 / 2 : ℝ) * ∫ ω, |B ω| ∂μ := by
    have hpt (ω : Ω) : (2 : ℝ) * Z ω - B ω = |B ω| := by
      dsimp [Z]; by_cases h : 0 ≤ B ω
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right (not_le.mp h).le, abs_of_neg (not_le.mp h)]; ring
    have h1 : ∫ ω, ((2 : ℝ) * Z ω - B ω) ∂μ = 2 * ∫ ω, Z ω ∂μ - ∫ ω, B ω ∂μ := by
      rw [integral_sub (hZ_int.const_mul 2) (by simpa using hB_mem 1), integral_const_mul]
    simp_rw [hpt] at h1
    rw [hB_mean, sub_zero] at h1; linarith
  have hZ_lb : 2 * c1 * Real.sqrt q ≤ ∫ ω, Z ω ∂μ := by linarith
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ :=
    (hB_mem 2).mono' (hZ_m.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp [Z]; by_cases h : 0 ≤ B ω
        · rw [max_eq_left h]
        · rw [max_eq_right (not_le.mp h).le]; simp [sq_nonneg])
  have hZ2_ub : ∫ ω, Z ω ^ 2 ∂μ ≤ (q : ℝ) * σsq := by
    rw [← hB2_eq]
    refine integral_mono hZ2_int (hB_mem 2) fun ω ↦ ?_
    dsimp [Z]; by_cases h : 0 ≤ B ω
    · rw [max_eq_left h]
    · rw [max_eq_right (not_le.mp h).le]; simp [sq_nonneg]
  let m : ℝ := c1 * Real.sqrt q
  let t : ℝ := (σsq / c1) * Real.sqrt q
  have ht_pos : 0 < t := by positivity
  let E : Set Ω := {ω | m ≤ B ω}
  have hE_m : MeasurableSet E := measurableSet_le measurable_const hB_m
  have hpt2 (ω : Ω) : Z ω ≤ m + Z ω ^ 2 / (2 * t) + (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases h : m ≤ B ω
    · have hZm : m ≤ Z ω := h.trans (le_max_left _ _)
      rw [Set.indicator_of_mem h, mul_one]
      have hsq : 0 ≤ (Z ω - t) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : Z ω ^ 2 / (2 * t) + t / 2 - Z ω = (Z ω - t) ^ 2 / (2 * t) := by
        field_simp; ring
      linarith [show 0 ≤ m by positivity]
    · have hZ_lt : Z ω ≤ m := by
        dsimp [Z]; exact max_le (not_le.mp h).le (by positivity)
      rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      linarith [div_nonneg (sq_nonneg (Z ω)) (by positivity : 0 ≤ 2 * t)]
  have hind_int : Integrable (fun ω ↦ (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hE_m).const_mul _
  have hmZ_int : Integrable (fun ω ↦ m + Z ω ^ 2 / (2 * t)) μ :=
    (integrable_const m).add (hZ2_int.div_const _)
  have hE_ineq : 2 * c1 * Real.sqrt q ≤
      m + (q : ℝ) * σsq / (2 * t) + (t / 2) * μ.real E := by
    calc 2 * c1 * Real.sqrt q ≤ ∫ ω, Z ω ∂μ := hZ_lb
      _ ≤ ∫ ω, m + Z ω ^ 2 / (2 * t) + (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
          integral_mono hZ_int (hmZ_int.add hind_int) hpt2
      _ = m + (∫ ω, Z ω ^ 2 ∂μ) / (2 * t) + (t / 2) * μ.real E := by
          rw [integral_add hmZ_int hind_int,
            integral_add (integrable_const m) (hZ2_int.div_const _), integral_const,
            integral_div, integral_const_mul, integral_indicator hE_m, setIntegral_const,
            probReal_univ]
          simp [smul_eq_mul]
      _ ≤ m + (q : ℝ) * σsq / (2 * t) + (t / 2) * μ.real E := by gcongr
  have hq_term : (q : ℝ) * σsq / (2 * t) = (c1 / 2) * Real.sqrt q := by
    dsimp [t]
    have hne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    calc (q : ℝ) * σsq / (2 * (σsq / c1 * Real.sqrt q))
        = (Real.sqrt q * Real.sqrt q) * σsq / (2 * (σsq / c1 * Real.sqrt q)) := by
          rw [Real.mul_self_sqrt hq_pos.le]
      _ = (c1 / 2) * Real.sqrt q := by field_simp
  have hfin : (c1 / 2) * Real.sqrt q ≤ (t / 2) * μ.real E := by
    dsimp [m] at hE_ineq; linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hfin2 : c1 ^ 2 / σsq ≤ μ.real E := by
    dsimp [t] at hfin
    rw [div_le_iff₀ hσ_pos]
    have hmul : (c1 / 2) * Real.sqrt q * (2 * c1) ≤
        (σsq / c1 * Real.sqrt q / 2) * μ.real E * (2 * c1) :=
      mul_le_mul_of_nonneg_right hfin (by positivity)
    have hl : (c1 / 2) * Real.sqrt q * (2 * c1) = Real.sqrt q * c1 ^ 2 := by ring
    have hr : (σsq / c1 * Real.sqrt q / 2) * μ.real E * (2 * c1) =
        Real.sqrt q * (μ.real E * σsq) := by
      field_simp
    rw [hl, hr] at hmul
    exact le_of_mul_le_mul_left hmul hsqq
  exact hfin2

/-- Refutes literal `Lemma B.1` eq. `(B.1)` (`MainScript-July.tex` L1450–1454) under all standing
and local hypotheses, showing both pathwise and almost-sure divergence to `+∞` along subsequences
for every `r ∈ (0, 1/4)`. -/
theorem lemmaB1_eqB1_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 4),
        let empDiff := fun (T' : ℕ) (ω : Ω) ↦
          sSup {d : ℝ | ∃ (h' h'' : Fin 1 → ℝ) (x' x'' : ℝ),
            vecNorm h' = 1 ∧ vecNorm h'' = 1 ∧
            (∫ ω', |(if (∑ k, h' k * M.F 1 ω' k) ≤ x' then (1 : ℝ) else 0) -
              (if (∑ k, h'' k * M.F 1 ω' k) ≤ x'' then 1 else 0)| ∂μ) < r ∧
            d = empProcess μ M.F T' h' x' ω - empProcess μ M.F T' h'' x'' ω}
        (∃ ω₀ : Ω, (∀ B : ℝ, ∃ᶠ T' : ℕ in atTop, B < empDiff T' ω₀) ∧
          ¬ ∃ L : ℝ, Tendsto (fun T' ↦ empDiff T' ω₀) atTop (𝓝 L)) ∧
        (∀ᵐ ω ∂μ, (∀ B : ℝ, ∃ᶠ T' : ℕ in atTop, B < empDiff T' ω) ∧
          ¬ ∃ L : ℝ, Tendsto (fun T' ↦ empDiff T' ω) atTop (𝓝 L)) := by
  have hw := k1Affine_joint_witness 0
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  refine ⟨k1Omega, ℝ, inferInstance, k1Mu, isProbabilityMeasure_k1Mu, inferInstance, inferInstance,
    k1AffineModel 0, 1, Matrix.diagonal ![1 / 9], gAffine 0, 4, k1SVine11,
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩,
    TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1, Set.univ, Set.Icc (-1) 1, (0, 0),
    _, _, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  intro r hr empDiff
  have hr0 : 0 < r := hr.1
  have hr14 : r < 1 / 4 := hr.2
  let M0 := k1AffineModel 0
  let p : ℝ := k1Mu.real {ω | -r / 4 < M0.F 1 ω 0 ∧ M0.F 1 ω 0 ≤ 0}
  have hF0_m (t : ℤ) : Measurable (fun ω : k1Omega ↦ M0.F t ω 0) := k1Affine_F_meas 0 t 0
  have hF0_map (t : ℤ) : k1Mu.map (fun ω : k1Omega ↦ M0.F t ω 0) = nuBump := by
    simpa [M0, k1AffineModel] using k1_coord_map t
  have hp_int : p = ∫ t in (-r / 4)..0, rhoBump t := by
    have hset : {ω : k1Omega | -r / 4 < M0.F 1 ω 0 ∧ M0.F 1 ω 0 ≤ 0} =
        (fun ω ↦ M0.F 1 ω 0) ⁻¹' Set.Ioc (-r / 4) 0 := rfl
    rw [show p = k1Mu.real {ω | -r / 4 < M0.F 1 ω 0 ∧ M0.F 1 ω 0 ≤ 0} from rfl, hset,
      measureReal_def, ← Measure.map_apply (hF0_m 1) measurableSet_Ioc, hF0_map 1,
      nuBump_def, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        (continuous_rhoBump.integrableOn_Ioc) (Filter.Eventually.of_forall rhoBump_nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ rhoBump_nonneg _),
      ← intervalIntegral.integral_of_le (by linarith : -r / 4 ≤ 0)]
  have hp_lb : r / 16 ≤ p := by
    rw [hp_int]
    have h1 : ∫ t in (-r / 4)..0, (1 / 4 : ℝ) ≤ ∫ t in (-r / 4)..0, rhoBump t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (continuous_rhoBump.intervalIntegrable _ _) fun t ht ↦ ?_
      have ht1 : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht1]
      rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith [abs_le.mp ht1])).elim]
      have hpow : (3 / 4 : ℝ) ^ 3 ≤ (1 - t ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    have h0 : r / 16 ≤ ∫ t in (-r / 4)..0, (1 / 4 : ℝ) := by simp; linarith
    exact h0.trans h1
  have hp_ub : p ≤ 35 * r / 128 := by
    rw [hp_int]
    have h1 : ∫ t in (-r / 4)..0, rhoBump t ≤ ∫ t in (-r / 4)..0, (35 / 32 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (continuous_rhoBump.intervalIntegrable _ _)
        intervalIntegrable_const fun t _ ↦ rhoBump_le t
    have h2 : ∫ t in (-r / 4)..0, (35 / 32 : ℝ) ≤ 35 * r / 128 := by simp; linarith
    exact h1.trans h2
  have hp_pos : 0 < p := lt_of_lt_of_le (by linarith) hp_lb
  have hp_lt_r : p < r := lt_of_le_of_lt hp_ub (by linarith)
  have hp_lt_half : p < 1 / 2 := lt_of_le_of_lt hp_ub (by linarith)
  have hσ_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hdiff_set : ∀ (ω : k1Omega),
      |(if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * M0.F 1 ω k) ≤ 0 then (1 : ℝ) else 0) -
        (if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * M0.F 1 ω k) ≤ -r / 4 then 1 else 0)| =
      (Set.Ioc (-r / 4) 0).indicator (fun _ ↦ (1 : ℝ)) (M0.F 1 ω 0) := fun ω ↦ by
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, Set.indicator, Set.mem_Ioc]
    by_cases h1 : M0.F 1 ω 0 ≤ 0 <;> by_cases h2 : M0.F 1 ω 0 ≤ -r / 4 <;>
      simp [h1, h2, not_lt_of_ge]; linarith
  have hL1_lt :
      (∫ ω', |(if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * M0.F 1 ω' k) ≤ 0 then (1 : ℝ) else 0) -
        (if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * M0.F 1 ω' k) ≤ -r / 4 then 1 else 0)| ∂k1Mu) <
      r := by
    simp_rw [hdiff_set]
    have hmS0 : MeasurableSet {ω : k1Omega | -r / 4 < M0.F 1 ω 0 ∧ M0.F 1 ω 0 ≤ 0} :=
      (measurableSet_lt measurable_const (hF0_m 1)).inter
        (measurableSet_le (hF0_m 1) measurable_const)
    change ∫ ω', ({ω : k1Omega | -r / 4 < M0.F 1 ω 0 ∧ M0.F 1 ω 0 ≤ 0}).indicator
      (fun _ ↦ (1 : ℝ)) ω' ∂k1Mu < r
    rw [integral_indicator hmS0, setIntegral_const, smul_eq_mul, mul_one]
    exact hp_lt_r
  have hemp_bdd (T' : ℕ) (ω : k1Omega) : BddAbove
      {d : ℝ | ∃ (h' h'' : Fin 1 → ℝ) (x' x'' : ℝ),
        vecNorm h' = 1 ∧ vecNorm h'' = 1 ∧
        (∫ ω', |(if (∑ k, h' k * M0.F 1 ω' k) ≤ x' then (1 : ℝ) else 0) -
          (if (∑ k, h'' k * M0.F 1 ω' k) ≤ x'' then 1 else 0)| ∂k1Mu) < r ∧
        d = empProcess k1Mu M0.F T' h' x' ω - empProcess k1Mu M0.F T' h'' x'' ω} := by
    refine ⟨4 * Real.sqrt T', ?_⟩
    rintro d ⟨h', h'', x', x'', _, _, _, rfl⟩
    have hemp_abs (h : Fin 1 → ℝ) (x : ℝ) :
        |empProcess k1Mu M0.F T' h x ω| ≤ 2 * Real.sqrt T' := by
      rw [empProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm 2 (Real.sqrt T')]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have ha1 : (T' : ℝ)⁻¹ * (∑ t : Fin T',
          if (∑ k, h k * M0.F ((t.1 : ℤ) + 1) ω k) ≤ x then (1 : ℝ) else 0) ∈
          Set.Icc (0 : ℝ) 1 := by
        rcases Nat.eq_zero_or_pos T' with rfl | hTpos
        · simp
        · refine ⟨by positivity, ?_⟩
          have hsum : (∑ t : Fin T',
              if (∑ k, h k * M0.F ((t.1 : ℤ) + 1) ω k) ≤ x then (1 : ℝ) else 0) ≤
              (T' : ℝ) :=
            (Finset.sum_le_sum (g := fun _ : Fin T' ↦ (1 : ℝ)) fun _ _ ↦ by
              split_ifs <;> norm_num).trans_eq (by simp)
          rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hTpos), mul_one]; exact hsum
      have ha2 : k1Mu.real {ω' | (∑ k, h k * M0.F 1 ω' k) ≤ x} ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨measureReal_nonneg, measureReal_le_one⟩
      have htr0 := abs_sub_le ((T' : ℝ)⁻¹ * ∑ t : Fin T',
        if (∑ k, h k * M0.F ((t.1 : ℤ) + 1) ω k) ≤ x then (1 : ℝ) else 0) 0
        (k1Mu.real {ω' | (∑ k, h k * M0.F 1 ω' k) ≤ x})
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg ha1.1, abs_of_nonneg ha2.1] at htr0
      linarith [ha1.2, ha2.2]
    have htr := abs_sub_le (empProcess k1Mu M0.F T' h' x' ω) 0 (empProcess k1Mu M0.F T' h'' x'' ω)
    rw [sub_zero, zero_sub, abs_neg] at htr
    exact (le_abs_self _).trans <| htr.trans
      ((add_le_add (hemp_abs h' x') (hemp_abs h'' x'')).trans_eq
        (show 2 * Real.sqrt T' + 2 * Real.sqrt T' = 4 * Real.sqrt T' by ring))
  let Y : ℕ → k1Omega → ℝ := fun n ω ↦
    (if -r / 4 < M0.F ((n : ℤ) + 1) ω 0 ∧ M0.F ((n : ℤ) + 1) ω 0 ≤ 0 then (1 : ℝ) else 0) - p
  have hY_eq_emp {T' : ℕ} (hT' : 1 ≤ T') (ω : k1Omega) :
      empProcess k1Mu M0.F T' ![1] 0 ω - empProcess k1Mu M0.F T' ![1] (-r / 4) ω =
        (Real.sqrt T')⁻¹ * ∑ t ∈ Finset.range T', Y t ω := by
    have hTpos : (0 : ℝ) < T' := Nat.cast_pos.mpr hT'
    have hp_sub : k1Mu.real {ω' | (∑ k, (![1] : Fin 1 → ℝ) k * M0.F 1 ω' k) ≤ 0} -
        k1Mu.real {ω' | (∑ k, (![1] : Fin 1 → ℝ) k * M0.F 1 ω' k) ≤ -r / 4} = p := by
      have hsub : {ω' : k1Omega | M0.F 1 ω' 0 ≤ -r / 4} ⊆ {ω' | M0.F 1 ω' 0 ≤ 0} := by
        intro ω' h; dsimp at h ⊢; linarith
      have hm2 : MeasurableSet {ω' : k1Omega | M0.F 1 ω' 0 ≤ -r / 4} :=
        measurableSet_le (hF0_m 1) measurable_const
      have hdiff_s : {ω' : k1Omega | M0.F 1 ω' 0 ≤ 0} \ {ω' | M0.F 1 ω' 0 ≤ -r / 4} =
          {ω' | -r / 4 < M0.F 1 ω' 0 ∧ M0.F 1 ω' 0 ≤ 0} := by
        ext ω'; simp [not_le, and_comm]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
      rw [← measureReal_sdiff hsub hm2, hdiff_s]
    have hsum_eq : (∑ t : Fin T',
        ((if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ 0 then (1 : ℝ) else 0) -
          if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ -r / 4 then 1 else 0)) =
        ∑ t ∈ Finset.range T', (Y t ω + p) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [Y]; by_cases h1 : M0.F ((t.1 : ℤ) + 1) ω 0 ≤ 0 <;>
        by_cases h2 : M0.F ((t.1 : ℤ) + 1) ω 0 ≤ -r / 4 <;>
        simp [h1, h2, not_lt_of_ge]; linarith
    rw [empProcess_def, empProcess_def]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hp_sub ⊢
    have hsub_s : (∑ t : Fin T', if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ 0 then (1 : ℝ) else 0) -
        (∑ t : Fin T', if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ -r / 4 then (1 : ℝ) else 0) =
        ∑ t ∈ Finset.range T', (Y t ω + p) := by
      rw [← Finset.sum_sub_distrib, hsum_eq]
    have hfactor : Real.sqrt T' * ((T' : ℝ)⁻¹ * (∑ t : Fin T',
        if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ 0 then (1 : ℝ) else 0) -
          k1Mu.real {ω' | M0.F 1 ω' 0 ≤ 0}) -
        Real.sqrt T' * ((T' : ℝ)⁻¹ * (∑ t : Fin T',
          if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ -r / 4 then (1 : ℝ) else 0) -
            k1Mu.real {ω' | M0.F 1 ω' 0 ≤ -r / 4}) =
        Real.sqrt T' * ((T' : ℝ)⁻¹ * (∑ t ∈ Finset.range T', (Y t ω + p)) - p) := by
      calc Real.sqrt T' * ((T' : ℝ)⁻¹ * (∑ t : Fin T',
              if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ 0 then (1 : ℝ) else 0) -
                k1Mu.real {ω' | M0.F 1 ω' 0 ≤ 0}) -
              Real.sqrt T' * ((T' : ℝ)⁻¹ * (∑ t : Fin T',
                if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ -r / 4 then (1 : ℝ) else 0) -
                  k1Mu.real {ω' | M0.F 1 ω' 0 ≤ -r / 4})
          = Real.sqrt T' * ((T' : ℝ)⁻¹ * ((∑ t : Fin T',
              if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ 0 then (1 : ℝ) else 0) -
              ∑ t : Fin T', if M0.F ((t.1 : ℤ) + 1) ω 0 ≤ -r / 4 then (1 : ℝ) else 0) -
              (k1Mu.real {ω' | M0.F 1 ω' 0 ≤ 0} - k1Mu.real {ω' | M0.F 1 ω' 0 ≤ -r / 4})) := by
              ring
        _ = Real.sqrt T' * ((T' : ℝ)⁻¹ * (∑ t ∈ Finset.range T', (Y t ω + p)) - p) := by
              rw [hsub_s, hp_sub]
    rw [hfactor, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq : Real.sqrt T' * (T' : ℝ)⁻¹ = (Real.sqrt T')⁻¹ := by
      have hne : Real.sqrt T' ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
      calc Real.sqrt T' * (T' : ℝ)⁻¹
          = Real.sqrt T' * (Real.sqrt T' * Real.sqrt T')⁻¹ := by rw [Real.mul_self_sqrt hTpos.le]
        _ = (Real.sqrt T')⁻¹ := by field_simp
    calc Real.sqrt T' * ((T' : ℝ)⁻¹ * (∑ t ∈ Finset.range T', Y t ω + T' * p) - p)
        = (Real.sqrt T' * (T' : ℝ)⁻¹) * ∑ t ∈ Finset.range T', Y t ω := by
          field_simp; ring
      _ = (Real.sqrt T')⁻¹ * ∑ t ∈ Finset.range T', Y t ω := by rw [hsq]
  have hY_le_emp {T' : ℕ} (hT' : 1 ≤ T') (ω : k1Omega) :
      (Real.sqrt T')⁻¹ * ∑ t ∈ Finset.range T', Y t ω ≤ empDiff T' ω := by
    rw [← hY_eq_emp hT' ω]
    refine le_csSup (hemp_bdd T' ω) ⟨![1], ![1], 0, -r / 4, ?_, ?_, hL1_lt, rfl⟩ <;>
      simp [vecNorm_apply, vecSqNorm_apply]
  have hno_lim : ∀ f : ℕ → ℝ, (∀ B : ℝ, ∃ᶠ T' in atTop, B < f T') →
      ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
    intro f hf ⟨L, hL⟩
    obtain ⟨T', hball, hgt⟩ :=
      ((hL.eventually (Metric.ball_mem_nhds L zero_lt_one)).and_frequently (hf (L + 1))).exists
    rw [Real.dist_eq, abs_lt] at hball
    linarith
  refine ⟨?_, ?_⟩
  · let ω₀ : k1Omega := fun _ ↦ (0, fun _ ↦ false)
    have hω₀_freq : ∀ B : ℝ, ∃ᶠ T' : ℕ in atTop, B < empDiff T' ω₀ := by
      intro B
      rw [Filter.frequently_atTop]
      intro a
      let u : ℝ := max B 0 / (1 - p) + 1
      have hu_pos : 0 < u :=
        add_pos_of_nonneg_of_pos (div_nonneg (le_max_right _ _) (by linarith)) zero_lt_one
      let T' : ℕ := max (max a 1) (Nat.ceil (u ^ 2))
      have hT'1 : 1 ≤ T' := le_trans (le_max_right a 1) (le_max_left _ _)
      have haT' : a ≤ T' := le_trans (le_max_left a 1) (le_max_left _ _)
      have hT'pos : (0 : ℝ) < T' := Nat.cast_pos.mpr hT'1
      have hsq_le : u ^ 2 ≤ (T' : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hu_le_sqrt : u ≤ Real.sqrt T' := Real.le_sqrt_of_sq_le hsq_le
      have hY_ω₀ (t : ℕ) : Y t ω₀ = 1 - p := by
        have hmem : -r / 4 < M0.F ((t : ℤ) + 1) ω₀ 0 ∧ M0.F ((t : ℤ) + 1) ω₀ 0 ≤ 0 := by
          simp [M0, ω₀]; linarith
        simp [Y, hmem]
      have hsum_ω₀ : (Real.sqrt T')⁻¹ * ∑ t ∈ Finset.range T', Y t ω₀ =
          Real.sqrt T' * (1 - p) := by
        simp_rw [hY_ω₀, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hne : Real.sqrt T' ≠ 0 := (Real.sqrt_pos.mpr hT'pos).ne'
        calc (Real.sqrt T')⁻¹ * ((T' : ℝ) * (1 - p))
            = (Real.sqrt T')⁻¹ * ((Real.sqrt T' * Real.sqrt T') * (1 - p)) := by
              rw [Real.mul_self_sqrt hT'pos.le]
          _ = Real.sqrt T' * (1 - p) := by field_simp
      have hBlt : B < (Real.sqrt T')⁻¹ * ∑ t ∈ Finset.range T', Y t ω₀ := by
        rw [hsum_ω₀]
        have h1 : B ≤ max B 0 := le_max_left B 0
        have h2 : max B 0 < u * (1 - p) := by
          dsimp [u]
          rw [add_mul, div_mul_cancel₀ _ (by linarith : 1 - p ≠ 0)]
          linarith
        have h3 : u * (1 - p) ≤ Real.sqrt T' * (1 - p) :=
          mul_le_mul_of_nonneg_right hu_le_sqrt (by linarith)
        linarith
      exact ⟨T', haT', hBlt.trans_le (hY_le_emp hT'1 ω₀)⟩
    exact ⟨ω₀, hω₀_freq, hno_lim _ hω₀_freq⟩
  · let S : ℕ → Set k1Omega := fun n ↦
      {ω | -r / 4 < M0.F ((n : ℤ) + 1) ω 0 ∧ M0.F ((n : ℤ) + 1) ω 0 ≤ 0}
    have hS_m (n : ℕ) : MeasurableSet (S n) :=
      (measurableSet_lt measurable_const (hF0_m _)).inter
        (measurableSet_le (hF0_m _) measurable_const)
    have hY_m (n : ℕ) : Measurable (Y n) :=
      ((measurable_const.ite (hS_m n) measurable_const).sub_const p)
    have hFn_ind : iIndepFun (fun (n : ℕ) (ω : k1Omega) ↦ M0.F ((n : ℤ) + 1) ω 0) k1Mu :=
      (k1Affine_F_iIndepFun 0).precomp (g := fun n : ℕ ↦ (n : ℤ) + 1)
        fun _ _ h ↦ by dsimp at h; omega
    let φ : ℝ → ℝ := fun x ↦ (if -r / 4 < x ∧ x ≤ 0 then (1 : ℝ) else 0) - p
    have hφ_m : Measurable φ :=
      ((measurable_const.ite
        ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const)) measurable_const).sub_const p)
    have hY_ind : iIndepFun Y k1Mu := hFn_ind.comp (fun _ ↦ φ) (fun _ ↦ hφ_m)
    have hY_b (n : ℕ) (ω : k1Omega) : |Y n ω| ≤ 1 := by
      dsimp [Y]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hS_prob (n : ℕ) : k1Mu.real (S n) = p := by
      have hpre : S n = (fun ω ↦ M0.F ((n : ℤ) + 1) ω 0) ⁻¹' Set.Ioc (-r / 4) 0 := rfl
      have hpre0 : {ω : k1Omega | -r / 4 < M0.F 1 ω 0 ∧ M0.F 1 ω 0 ≤ 0} =
          (fun ω ↦ M0.F 1 ω 0) ⁻¹' Set.Ioc (-r / 4) 0 := rfl
      rw [hpre, measureReal_def, ← Measure.map_apply (hF0_m _) measurableSet_Ioc, hF0_map _]
      dsimp only [p]
      rw [hpre0, measureReal_def, ← Measure.map_apply (hF0_m 1) measurableSet_Ioc, hF0_map 1]
    have hY_mean (n : ℕ) : ∫ ω, Y n ω ∂k1Mu = 0 := by
      have hYq : Y n = fun ω ↦ (S n).indicator (fun _ ↦ (1 : ℝ)) ω - p := by
        ext ω
        dsimp [Y, S]
        by_cases h : -r / 4 < M0.F ((n : ℤ) + 1) ω 0 ∧ M0.F ((n : ℤ) + 1) ω 0 ≤ 0 <;> simp [h]
      rw [hYq, integral_sub ((integrable_const (1 : ℝ)).indicator (hS_m n)) (integrable_const p),
        integral_indicator (hS_m n), setIntegral_const, smul_eq_mul, mul_one,
        integral_const, probReal_univ, one_smul, hS_prob n, sub_self]
    have hY_var (n : ℕ) : ∫ ω, Y n ω ^ 2 ∂k1Mu = p * (1 - p) := by
      have hYq : (fun ω ↦ Y n ω ^ 2) =
          fun ω ↦ (1 - 2 * p) * (S n).indicator (fun _ ↦ (1 : ℝ)) ω + p ^ 2 := by
        ext ω
        dsimp [Y, S]
        by_cases h : -r / 4 < M0.F ((n : ℤ) + 1) ω 0 ∧ M0.F ((n : ℤ) + 1) ω 0 ≤ 0
        · simp [h]; ring
        · simp [h]
      rw [hYq, integral_add (((integrable_const (1 : ℝ)).indicator (hS_m n)).const_mul _)
          (integrable_const _), integral_const_mul, integral_indicator (hS_m n),
        setIntegral_const, smul_eq_mul, mul_one,
        integral_const, probReal_univ, one_smul, hS_prob n]
      ring
    have hbase :=
      block_ge_prob_lower hY_m hY_ind hY_b hY_mean hσ_pos hY_var (a := 0) (q := 1) le_rfl
    let c1 : ℝ := (p * (1 - p)) ^ 2 / (8 * Real.sqrt 6 * Real.sqrt (p * (1 - p)))
    let p0 : ℝ := c1 ^ 2 / (p * (1 - p))
    have hc1_pos : 0 < c1 := hbase.1
    have hp0_pos : 0 < p0 := hbase.2.1
    have h_ae_nat : ∀ B : ℕ, ∀ᵐ ω ∂k1Mu, ∃ᶠ T' : ℕ in atTop, (B : ℝ) < empDiff T' ω := by
      intro B
      let m : ℕ :=
        max (Nat.ceil (2 / c1) + 1) (Nat.ceil ((4 * ((B : ℝ) + 1) / c1) ^ (2 : ℕ)) + 1)
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
      have hmc1 : 2 ≤ (m : ℝ) * c1 := by
        have hle : 2 / c1 ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_max_left _ _)))
        exact (div_le_iff₀ hc1_pos).mp hle
      have hmsq : (4 * ((B : ℝ) + 1) / c1) ^ (2 : ℕ) < (m : ℝ) := by
        have hlt : (4 * ((B : ℝ) + 1) / c1) ^ (2 : ℕ) <
            (Nat.ceil ((4 * ((B : ℝ) + 1) / c1) ^ (2 : ℕ)) : ℝ) + 1 :=
          lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
        have hm_ge : (Nat.ceil ((4 * ((B : ℝ) + 1) / c1) ^ (2 : ℕ)) : ℝ) + 1 ≤ (m : ℝ) := by
          have hnat : Nat.ceil ((4 * ((B : ℝ) + 1) / c1) ^ (2 : ℕ)) + 1 ≤ m :=
            le_max_right _ _
          simpa using (Nat.cast_le (α := ℝ)).mpr hnat
        exact lt_of_lt_of_le hlt hm_ge
      have hm_ineq : (B : ℝ) < ((m : ℝ) * c1 - 1) / Real.sqrt ((m : ℝ) + 1) := by
        have hsq_rt : 4 * ((B : ℝ) + 1) / c1 < Real.sqrt m := Real.lt_sqrt_of_sq_lt hmsq
        have hc1_m : (B : ℝ) + 1 < (c1 / 4) * Real.sqrt m := by
          have := mul_lt_mul_of_pos_left hsq_rt (show 0 < c1 / 4 by positivity)
          have hlhs : (c1 / 4) * (4 * ((B : ℝ) + 1) / c1) = (B : ℝ) + 1 := by
            field_simp
          linarith
        have hm_le : (m : ℝ) + 1 ≤ 4 * (m : ℝ) := by
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have hsqrt_le : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt m := by
          calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hm_le
            _ = Real.sqrt (2 ^ 2 * (m : ℝ)) := by norm_num
            _ = 2 * Real.sqrt m := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have hnum : (m : ℝ) * c1 / 2 ≤ (m : ℝ) * c1 - 1 := by linarith
        have hquot : (c1 / 4) * Real.sqrt m = ((m : ℝ) * c1 / 2) / (2 * Real.sqrt m) := by
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
          have hmsq' : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm0.le
          have hne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
          calc (c1 / 4) * Real.sqrt m
              = ((Real.sqrt m * Real.sqrt m) * c1 / 2) / (2 * Real.sqrt m) := by
                field_simp; ring
            _ = ((m : ℝ) * c1 / 2) / (2 * Real.sqrt m) := by rw [hmsq']
        have hdiv : ((m : ℝ) * c1 / 2) / (2 * Real.sqrt m) ≤
            ((m : ℝ) * c1 - 1) / Real.sqrt ((m : ℝ) + 1) :=
          div_le_div₀ (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ (m : ℝ) * c1)) hnum
            (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
        linarith
      let a : ℕ → ℕ := Nat.rec 1 (fun _ acc ↦ acc + m * acc ^ 2)
      let q : ℕ → ℕ := fun k ↦ (a k) ^ 2
      have ha_pos (k : ℕ) : 1 ≤ a k := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact le_trans ih (Nat.le_add_right _ _)
      have ha_strictMono : StrictMono a := by
        refine strictMono_nat_of_lt_succ fun k ↦ ?_
        have hpos : 0 < m * (a k) ^ 2 := mul_pos hm1 (pow_pos (ha_pos k) 2)
        change a k < a k + m * (a k) ^ 2
        omega
      have hq_ge (k : ℕ) : 1 ≤ q k := by dsimp [q]; nlinarith [ha_pos k]
      let I : ℕ × Fin m → Finset ℕ := fun p ↦
        Finset.Ico (a p.1 + p.2.1 * q p.1) (a p.1 + (p.2.1 + 1) * q p.1)
      have hI_range (k : ℕ) (j : Fin m) :
          ∀ t ∈ I (k, j), a k ≤ t ∧ t < a (k + 1) := by
        intro t ht
        simp only [I, Finset.mem_Ico] at ht
        have hjm : j.1 + 1 ≤ m := j.2
        have hjq : (j.1 + 1) * q k ≤ m * q k := Nat.mul_le_mul_right (q k) hjm
        have ha1 : a (k + 1) = a k + m * q k := rfl
        omega
      have hdisj : Pairwise (Function.onFun Disjoint I) := by
        intro p1 p2 hp
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht1 ht2
        rcases lt_trichotomy p1.1 p2.1 with hk | hk | hk
        · have h1 := (hI_range p1.1 p1.2 t ht1).2
          have h2 := (hI_range p2.1 p2.2 t ht2).1
          have hle : a (p1.1 + 1) ≤ a p2.1 := ha_strictMono.monotone hk
          omega
        · have hjne : p1.2 ≠ p2.2 := fun hj ↦ hp (Prod.ext hk hj)
          have h1 := Finset.mem_Ico.mp ht1
          have h2 := Finset.mem_Ico.mp ht2
          rw [hk] at h1
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
          · have hmul : (p1.2.1 + 1) * q p2.1 ≤ p2.2.1 * q p2.1 :=
              Nat.mul_le_mul_right _ hlt
            omega
          · have hmul : (p2.2.1 + 1) * q p2.1 ≤ p1.2.1 * q p2.1 :=
              Nat.mul_le_mul_right _ hlt
            omega
        · have h1 := (hI_range p1.1 p1.2 t ht1).1
          have h2 := (hI_range p2.1 p2.2 t ht2).2
          have hle : a (p2.1 + 1) ≤ a p1.1 := ha_strictMono.monotone hk
          omega
      let Bsum : ℕ × Fin m → k1Omega → ℝ := fun p ω ↦ ∑ t ∈ I p, Y t ω
      have hBsum_m (p : ℕ × Fin m) : Measurable (Bsum p) :=
        Finset.measurable_sum _ fun t _ ↦ hY_m t
      have hBsum_ind : iIndepFun Bsum k1Mu :=
        iIndepFun_finset_sum_of_pairwise_disjoint hY_m hY_ind hdisj
      let F : ℕ → Set k1Omega := fun k ↦
        ⋂ j : Fin m, {ω | c1 * Real.sqrt (q k) ≤ Bsum (k, j) ω}
      have hF_m (k : ℕ) : MeasurableSet (F k) :=
        MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const (hBsum_m (k, j))
      have hF_inter (S : Finset ℕ) :
          k1Mu (⋂ k ∈ S, F k) = ∏ k ∈ S, ∏ j : Fin m,
            k1Mu {ω | c1 * Real.sqrt (q k) ≤ Bsum (k, j) ω} := by
        have hinter : (⋂ k ∈ S, F k) =
            ⋂ p ∈ S ×ˢ (Finset.univ : Finset (Fin m)),
              Bsum p ⁻¹' Set.Ici (c1 * Real.sqrt (q p.1)) := by
          ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici,
            Finset.mem_product, Finset.mem_univ, and_true, Prod.forall, F]
          exact ⟨fun h a b ha ↦ h a ha b, fun h a ha b ↦ h a b ha⟩
        rw [hinter, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hBsum_ind)
          (S ×ˢ Finset.univ) (fun _ _ ↦ measurableSet_Ici), Finset.prod_product]
        rfl
      have hF_ind : iIndepSet F k1Mu := by
        rw [iIndepSet_iff_meas_biInter hF_m]
        intro S
        rw [hF_inter S]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk := hF_inter {k}
        simpa using hk.symm
      have hFk_lb (k : ℕ) : ENNReal.ofReal (p0 ^ m) ≤ k1Mu (F k) := by
        have hFk_eq : k1Mu (F k) = ∏ j : Fin m,
            k1Mu {ω | c1 * Real.sqrt (q k) ≤ Bsum (k, j) ω} := by
          simpa using hF_inter {k}
        rw [hFk_eq, ENNReal.ofReal_pow hp0_pos.le]
        have hprod : (ENNReal.ofReal p0) ^ m = ∏ _j : Fin m, ENNReal.ofReal p0 := by simp
        rw [hprod]
        refine Finset.prod_le_prod fun j _ ↦ ?_
        have hbl := (block_ge_prob_lower hY_m hY_ind hY_b hY_mean hσ_pos hY_var
          (a := a k + j.1 * q k) (q := q k) (hq_ge k)).2.2
        have hI_eq : Finset.Ico (a k + j.1 * q k) (a k + j.1 * q k + q k) = I (k, j) := by
          dsimp [I]; congr 1; ring
        dsimp [Bsum]; rw [← hI_eq]
        rw [← MeasureTheory.ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hbl
      have hF_tsum : ∑' k : ℕ, k1Mu (F k) = ⊤ := by
        have hne : ENNReal.ofReal (p0 ^ m) ≠ 0 := by positivity
        rw [eq_top_iff, ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hne]
        exact tsum_le_tsum hFk_lb
      have hlim_one : k1Mu (limsup F atTop) = 1 :=
        ProbabilityTheory.measure_limsup_eq_one hF_m hF_ind hF_tsum
      have hlim_m : MeasurableSet (limsup F atTop) := by
        rw [Filter.limsup_eq_iInf_iSup_of_nat]
        exact MeasurableSet.iInter fun _ ↦
          MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hF_m i
      have h_ae_lim : ∀ᵐ ω ∂k1Mu, ω ∈ limsup F atTop := by
        rw [ae_iff]
        exact (MeasureTheory.prob_compl_eq_zero_iff hlim_m).mpr hlim_one
      filter_upwards [h_ae_lim] with ω hω
      have hfreq_k : ∃ᶠ k : ℕ in atTop, ω ∈ F k := by
        rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
        rw [Filter.frequently_atTop]
        simpa [Set.mem_iInter, Set.mem_iUnion] using hω
      have himp : ∀ k : ℕ, ω ∈ F k → (B : ℝ) < empDiff (a (k + 1)) ω := by
        intro k hk
        have hsum_blocks : ∀ n : ℕ,
            (∑ j ∈ Finset.range n,
              ∑ t ∈ Finset.Ico (a k + j * q k) (a k + (j + 1) * q k), Y t ω) =
              ∑ t ∈ Finset.Ico (a k) (a k + n * q k), Y t ω := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih,
              show a k + (n + 1) * q k = a k + n * q k + q k by ring]
            exact Finset.sum_Ico_consecutive (fun t ↦ Y t ω)
              (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have hsum_range : ∑ t ∈ Finset.range (a (k + 1)), Y t ω =
            (∑ t ∈ Finset.range (a k), Y t ω) + ∑ j : Fin m, Bsum (k, j) ω := by
          have ha_le : a k ≤ a (k + 1) := by
            change a k ≤ a k + m * (a k) ^ 2; omega
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
            ← Finset.sum_Ico_consecutive (fun t ↦ Y t ω) (Nat.zero_le (a k)) ha_le]
          congr 1
          dsimp only [Bsum, I]
          rw [Fin.sum_univ_eq_sum_range
            (fun j ↦ ∑ t ∈ Finset.Ico (a k + j * q k) (a k + (j + 1) * q k), Y t ω) m]
          exact (hsum_blocks m).symm
        let akR : ℝ := Nat.cast (a k)
        have hhead : -akR ≤ ∑ t ∈ Finset.range (a k), Y t ω := by
          have habs : |∑ t ∈ Finset.range (a k), Y t ω| ≤ akR :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun t _ ↦ hY_b t ω).trans_eq (by simp [akR]))
          exact (abs_le.mp habs).1
        have hsqrt_q : Real.sqrt (q k) = akR := by
          dsimp [q, akR]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg _)
        have htail : (m : ℝ) * (c1 * akR) ≤ ∑ j : Fin m, Bsum (k, j) ω := by
          have hj (j : Fin m) : c1 * akR ≤ Bsum (k, j) ω := by
            rw [← hsqrt_q]
            exact (Set.mem_iInter.mp hk j)
          calc (m : ℝ) * (c1 * akR) = ∑ _j : Fin m, c1 * akR := by simp
            _ ≤ ∑ j : Fin m, Bsum (k, j) ω := Finset.sum_le_sum fun j _ ↦ hj j
        have hsum_lb : ((m : ℝ) * c1 - 1) * akR ≤
            ∑ t ∈ Finset.range (a (k + 1)), Y t ω := by
          rw [hsum_range]; linarith
        have ha1_le : a (k + 1) ≤ (m + 1) * (a k) ^ 2 := by
          have hle : a k ≤ (a k) ^ 2 := by nlinarith [ha_pos k]
          change a k + m * (a k) ^ 2 ≤ (m + 1) * (a k) ^ 2
          nlinarith
        have ha1_sqrt_le : Real.sqrt (a (k + 1)) ≤ Real.sqrt ((m : ℝ) + 1) * akR := by
          have hcast : (Nat.cast (a (k + 1)) : ℝ) ≤ ((m : ℝ) + 1) * akR ^ (2 : ℕ) := by
            simpa [akR] using (Nat.cast_le (α := ℝ)).mpr ha1_le
          calc Real.sqrt (a (k + 1))
              ≤ Real.sqrt (((m : ℝ) + 1) * akR ^ (2 : ℕ)) := Real.sqrt_le_sqrt hcast
            _ = Real.sqrt ((m : ℝ) + 1) * Real.sqrt (akR ^ (2 : ℕ)) :=
                Real.sqrt_mul (by positivity) _
            _ = Real.sqrt ((m : ℝ) + 1) * akR := by
                rw [Real.sqrt_sq (Nat.cast_nonneg _)]
        have ha1_pos : 1 ≤ a (k + 1) := ha_pos (k + 1)
        have hsq_pos : 0 < Real.sqrt (a (k + 1)) := Real.sqrt_pos.mpr (by exact_mod_cast ha1_pos)
        have hak_pos : 0 < akR := Nat.cast_pos.mpr (ha_pos k)
        have hfrac_le : ((m : ℝ) * c1 - 1) / Real.sqrt ((m : ℝ) + 1) ≤
            (Real.sqrt (a (k + 1)))⁻¹ * ∑ t ∈ Finset.range (a (k + 1)), Y t ω := by
          rw [← div_eq_inv_mul, le_div_iff₀ hsq_pos]
          have h1 : (((m : ℝ) * c1 - 1) / Real.sqrt ((m : ℝ) + 1)) * Real.sqrt (a (k + 1)) ≤
              (((m : ℝ) * c1 - 1) / Real.sqrt ((m : ℝ) + 1)) *
                (Real.sqrt ((m : ℝ) + 1) * akR) :=
            mul_le_mul_of_nonneg_left ha1_sqrt_le (div_nonneg (by linarith) (Real.sqrt_nonneg _))
          have h2 : (((m : ℝ) * c1 - 1) / Real.sqrt ((m : ℝ) + 1)) *
              (Real.sqrt ((m : ℝ) + 1) * akR) = ((m : ℝ) * c1 - 1) * akR := by
            have hne : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp
          linarith
        exact lt_of_lt_of_le (lt_of_lt_of_le hm_ineq hfrac_le) (hY_le_emp ha1_pos ω)
      rw [Filter.frequently_atTop] at hfreq_k ⊢
      intro N0
      obtain ⟨k, hkN, hkF⟩ := hfreq_k N0
      refine ⟨a (k + 1), le_trans hkN (le_trans (Nat.le_succ k) ?_), himp k hkF⟩
      exact ha_strictMono.id_le (k + 1)
    have h_ae_all : ∀ᵐ ω ∂k1Mu, ∀ B : ℕ, ∃ᶠ T' : ℕ in atTop, (B : ℝ) < empDiff T' ω :=
      ae_all_iff.mpr h_ae_nat
    filter_upwards [h_ae_all] with ω hω
    have hB : ∀ B : ℝ, ∃ᶠ T' : ℕ in atTop, B < empDiff T' ω := by
      intro B
      let N0 : ℕ := Nat.ceil (max B 0) + 1
      have hBN0 : B < (N0 : ℝ) := by
        have : max B 0 < (N0 : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast lt_add_one _)
        exact lt_of_le_of_lt (le_max_left B 0) this
      exact (hω N0).mono fun _ hT' ↦ hBN0.trans hT'
    exact ⟨hB, hno_lim _ hB⟩

end Papers.arxiv_2508_11619
