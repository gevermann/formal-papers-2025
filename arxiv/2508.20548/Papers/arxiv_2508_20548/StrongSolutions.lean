module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20548.RegionalResolvent
public import PaperLib.Analysis.HarmonicAnalysis.VladimirovTaibleson.Unramified

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Strong and Distributional Non-Archimedean Neumann Solutions

Formalization of Section 7 (`\label{sec7}`, `\eqref{7-1}`--`\eqref{7-8}`) of
Alexandra V. Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong
solutions* (`arXiv:2508.20548v1`) under standard Lean axioms.

Over a nonarchimedean local field $K$, this module establishes:

1. **Section 7.1 (`theorem_T2_distributional`, `theorem_T2_strong`, `theorem_T2_strong_unique`)**:
   explicit closed-form solution family $u_h$ via Kochubei's resolvent kernel $r_{\lambda_N}$ for
   $\alpha > 1$ and $\int_{B_N} f = 0$, yielding distributional $L^1(B_N)$ solutions, pointwise
   strong solutions for locally constant $f$, and exact uniqueness on locally constant functions
   on $B_N$.
2. **Section 7.2 (`neumannNormalOp_ball_eq_iff`, `section7_2_interior_reduction`,
   `strongInhomogeneousSol`, `section7_2_inhomogeneous_strong`,
   `section7_2_compatibility_of_isStrongNeumannSol`, `section7_2_inhomogeneous_strong_unique`)**:
   exterior Neumann condition equivalence, repaired interior reduction for $g \in L^1(B_N^c)$,
   closed-form inhomogeneous strong solutions under $\int_{B_N} f + \int_{B_N^c} g = 0$,
   necessity of compatibility, and uniqueness.
3. **Section 7.3 (`section7_3_vladimirovOp_eq`, `section7_3_neumannNormalOp_eq`,
   `section7_3_isStrongNeumannSol_iff`, `section7_3_multidim_strong_exists`)**: reduction of
   the $n$-dimensional strong Neumann problem on $K^n$ ($\alpha > n$) to the $1$-dimensional
   problem on an unramified degree-$n$ extension $L / K$ of order $\alpha / n > 1$.
4. **Section 7 errata counterexamples**: explicit witnesses over every local field $K$ refuting
   `\eqref{7-7}`, showing divergence of the Kochubei symbol integral for $0 < \alpha \le 1$, and
   refuting the spurious $\lvert x \rvert_K^{1 + \alpha}$ factor in the Section 7.2 reduction.

## Source correspondence

* `Neumann_AK-10.tex` (`\label{sec7}`, L596--703):
  - Section 7.1 (`\label{T2}`, `\eqref{7-1}`--`\eqref{7-6}`): `strongHomogeneousSol`,
    `IsDistributionalStrongNeumannSol`, `isDistributionalStrongNeumannSol_iff_regional`,
    `theorem_T2_distributional`, `theorem_T2_strong`, `theorem_T2_strong_unique`.
  - Section 7.2 (L683--693): `neumannNormalOp_ball_eq_iff`, `section7_2_interior_reduction`,
    `strongInhomogeneousSol`, `section7_2_inhomogeneous_strong`,
    `section7_2_compatibility_of_isStrongNeumannSol`, `section7_2_inhomogeneous_strong_unique`.
  - Section 7.3 (`\eqref{7-8}`, L698--703): `section7_3_vladimirovOp_eq`,
    `section7_3_neumannNormalOp_eq`, `section7_3_isStrongNeumannSol_iff`,
    `section7_3_multidim_strong_exists`.

## Formalization Notes

* In `arXiv:2508.20548v1` Section 7.1:
  1. Line 652 writes $A_N \varphi = \Delta^\alpha_N \varphi - \lambda_N \varphi$, whereas the
     resolvent formula at L654--658 corresponds to
     $A_N = \Delta^\alpha_N = D^{\alpha, 1}_N - \lambda_N I$; moreover, `\eqref{7-7}` (L663)
     applies $(A_N + \lambda_N I)^{-1}$ to `\eqref{7-6}` with a sign/double-counting slip leaving
     $\lambda_N \int_{B_N} r_{\lambda_N}(x - \xi) u(\xi)$. Witnessed by
     `errata_section7_eq77_counterexample`.
  2. Theorem `\label{T2}` (L667) writes $\alpha > 0$ despite L652 requiring $\alpha > 1$; for
     $0 < \alpha \le 1$, the Kochubei symbol reciprocal is not integrable on
     $\lvert \eta \rvert_K \ge q^{-N + 1}$. Witnessed by `errata_section7_alpha_le_one_diverges`.
* In `arXiv:2508.20548v1` Section 7.2, display L691 writes domain $x \in K \setminus B_N$ instead
  of $x \in B_N$ and retains a spurious factor $\lvert x \rvert_K^{1 + \alpha}$ multiplying
  $q^{-N} \int_{\lvert z \rvert_K > q^N} g(z)\, dz$. Repaired in
  `section7_2_interior_reduction` and witnessed by
  `errata_section7_2_spurious_factor_counterexample`.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2508_20548

section SharedHelpers

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma card_res_gt_one_ss : (1 : ℝ) < Nat.card 𝓀[K] := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma card_res_pos_ss : (0 : ℝ) < Nat.card 𝓀[K] :=
  zero_lt_one.trans (card_res_gt_one_ss (K := K))

private lemma isLocallyConstant_indicator_of_isLocallyConstant_ss {E : Type*} [Zero E] {n : ℕ}
    (N : ℤ) {u : (Fin n → K) → E} (hu : IsLocallyConstant u) :
    IsLocallyConstant ((localClosedBall K n N).indicator u) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x; by_cases hx : x ∈ localClosedBall K n N
  · filter_upwards [(isOpen_localClosedBall n N).mem_nhds hx, hu.eventually_eq x] with y hy hyu
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx, hyu]
  · filter_upwards [(isClosed_localClosedBall n N).isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

private lemma isLocallyConstant_indicator_sub_const {N : ℤ} (h : ℝ) {u : (Fin 1 → K) → ℝ}
    (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u)) :
    IsLocallyConstant ((localClosedBall K 1 N).indicator fun x ↦ u x - h) := by
  set B := localClosedBall K 1 N
  let oneB : (Fin 1 → K) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have h1 : IsLocallyConstant oneB :=
    isLocallyConstant_indicator_of_isLocallyConstant_ss N (IsLocallyConstant.const 1)
  have heq : B.indicator (fun x ↦ u x - h) = B.indicator u - (fun _ ↦ h) * oneB := by
    ext x; by_cases hx : x ∈ B <;> simp [B, oneB, hx]
  rw [heq]; exact hu_loc.sub ((IsLocallyConstant.const h).mul h1)

private lemma exists_bound_of_isLocallyConstant_supp_ss {n : ℕ} (N : ℤ) {u : (Fin n → K) → ℝ}
    (hu_loc : IsLocallyConstant u) (hu_supp : EqOn u 0 (localClosedBall K n N)ᶜ) :
    ∃ C : ℝ, ∀ w : Fin n → K, |u w| ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_localClosedBall (K := K) n N).image hu_loc.continuous.norm).bddAbove
  refine ⟨max C 0, fun w ↦ ?_⟩; by_cases hw : w ∈ localClosedBall K n N
  · exact (hC ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  · simp [hu_supp hw]

private lemma zpow_mul_neg_zpow_mul (N : ℤ) (a : ℝ) :
    (Nat.card 𝓀[K] : ℝ) ^ N * ((Nat.card 𝓀[K] : ℝ) ^ (-N) * a) = a := by
  rw [← mul_assoc, ← zpow_add₀ (card_res_pos_ss (K := K)).ne', add_neg_cancel, zpow_zero, one_mul]

private lemma neg_zpow_mul_zpow_mul (N : ℤ) (a : ℝ) :
    (Nat.card 𝓀[K] : ℝ) ^ (-N) * ((Nat.card 𝓀[K] : ℝ) ^ N * a) = a := by
  rw [← mul_assoc, ← zpow_add₀ (card_res_pos_ss (K := K)).ne', neg_add_cancel, zpow_zero, one_mul]

variable [MeasurableSpace K] [BorelSpace K]

private lemma integrableOn_of_isLocallyConstant_indicator {n : ℕ} {N : ℤ}
    {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant ((localClosedBall K n N).indicator u)) :
    IntegrableOn u (localClosedBall K n N) (localVecAddHaar K n) :=
  (hu.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall n N)).congr_fun
    (fun _ hx ↦ Set.indicator_of_mem hx _) (measurableSet_localClosedBall n N)

private lemma setIntegral_regionalVladimirovOp_eq_zero {α : ℝ} (hα : 0 < α) (N : ℤ)
    {φ : (Fin 1 → K) → ℝ} (hφ_loc : IsLocallyConstant φ)
    (hφ_supp : EqOn φ 0 (localClosedBall K 1 N)ᶜ) :
    ∫ x in localClosedBall K 1 N, regionalVladimirovOp K α N φ x ∂(localVecAddHaar K 1) = 0 := by
  have hφ_bdd := exists_bound_of_isLocallyConstant_supp_ss N hφ_loc hφ_supp
  simp_rw [regionalVladimirovOp_def, integral_const_mul]
  simpa only [Nat.cast_one] using section4_iterated_ball_integral_eq_zero
    ((integrableOn_offComplDomain_vladimirov_of_isLocallyConstant_bounded hα N hφ_loc
      hφ_bdd).mono_set (prod_subset_offComplDomain_left (S := localClosedBall K 1 N)))

private lemma regionalVladimirovOp_add_eq_vladimirovOp_on_ball_ss {α : ℝ} (hα : 0 < α) {N : ℤ}
    {θ : (Fin 1 → K) → ℝ} (hθ_loc : IsLocallyConstant θ)
    (hθ_supp : EqOn θ 0 (localClosedBall K 1 N)ᶜ) {x : Fin 1 → K}
    (hx : x ∈ localClosedBall K 1 N) :
    regionalVladimirovOp K α N θ x + ballEigenvalue K α N * θ x = vladimirovOp K 1 α θ x := by
  have hreg := restrictedDirichletOp_eq_regionalVladimirovOp_add hα
    (isLocallyConstant_indicator_of_isLocallyConstant_ss N hθ_loc) hx
  have hind : (localClosedBall K 1 N).indicator θ = θ :=
    Set.indicator_eq_self.mpr fun w h0 ↦ by_contra fun hw ↦ h0 (hθ_supp hw)
  rw [restrictedDirichletOp_def, hind] at hreg; exact hreg.symm

private lemma integrableOn_regionalVladimirovOp_ball {α : ℝ} (hα : 0 < α) (N : ℤ)
    {φ : (Fin 1 → K) → ℝ} (hφ_loc : IsLocallyConstant φ)
    (hφ_supp : EqOn φ 0 (localClosedBall K 1 N)ᶜ) :
    IntegrableOn (regionalVladimirovOp K α N φ)
      (localClosedBall K 1 N) (localVecAddHaar K 1) := by
  have hDφ := integrableOn_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hφ_loc
    (exists_bound_of_isLocallyConstant_supp_ss N hφ_loc hφ_supp)
  have hφ_int : IntegrableOn φ (localClosedBall K 1 N) (localVecAddHaar K 1) :=
    hφ_loc.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall (K := K) 1 N)
  exact (hDφ.sub (hφ_int.const_mul (ballEigenvalue K α N))).congr_fun (fun x hx ↦ by
    dsimp only [Pi.sub_apply]
    rw [← regionalVladimirovOp_add_eq_vladimirovOp_on_ball_ss hα hφ_loc hφ_supp hx]; ring)
    (measurableSet_localClosedBall 1 N)

private lemma kochubeiResolvent_indicator_eq (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (μ : ℝ)
    (f : (Fin 1 → K) → ℝ) :
    kochubeiResolvent K χ α N μ ((localClosedBall K 1 N).indicator f) =
      kochubeiResolvent K χ α N μ f := by
  ext x; simp_rw [kochubeiResolvent_def]; congr 1
  · exact setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun _ hξ ↦ by
      rw [Set.indicator_of_mem hξ]
  · congr 1; exact setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun _ hξ ↦
      Set.indicator_of_mem hξ _

private lemma regionalVladimirovOp_sub_const_on_ball {α : ℝ} {N : ℤ} (c : ℝ)
    {u : (Fin 1 → K) → ℝ} {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    regionalVladimirovOp K α N ((localClosedBall K 1 N).indicator fun y ↦ u y - c) x =
      regionalVladimirovOp K α N u x := by
  simp_rw [regionalVladimirovOp_def]; congr 1
  refine setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun y hy ↦ ?_
  rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]; ring_nf

private lemma setIntegral_indicator_sub_const_eq_zero {N : ℤ} {u : (Fin 1 → K) → ℝ}
    (hu_int : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    let B := localClosedBall K 1 N
    let h : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ z in B, u z ∂(localVecAddHaar K 1)
    ∫ x in B, B.indicator (fun y ↦ u y - h) x ∂(localVecAddHaar K 1) = 0 := by
  intro B h
  rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 N)
      (fun x hx ↦ Set.indicator_of_mem hx _ : EqOn (B.indicator fun y ↦ u y - h) _ B),
    integral_sub hu_int
      (integrableOn_const (hs := (isCompact_localClosedBall 1 N).measure_lt_top.ne)),
    setIntegral_const, measureReal_localVecAddHaar_localClosedBall, smul_eq_mul, Int.ofNat_one,
    one_mul, zpow_mul_neg_zpow_mul (K := K) N, sub_self]

private lemma bound_vladimirovOp_of_supp {α : ℝ} (hα : 0 < α) (N : ℤ)
    {θ : (Fin 1 → K) → ℝ} (hθ_loc : IsLocallyConstant θ)
    (hθ_supp : EqOn θ 0 (localClosedBall K 1 N)ᶜ) :
    ∃ C : ℝ, ∀ x : Fin 1 → K, ‖vladimirovOp K 1 α θ x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_bound_of_isLocallyConstant_supp_ss N hθ_loc hθ_supp
  obtain ⟨M, hMN, hθM⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hθ_loc
  have hcoset : ∀ x z : Fin 1 → K, z ∈ localClosedBall K 1 M → θ (x + z) = θ x := by
    intro x z hz; by_cases hx : x ∈ localClosedBall K 1 N
    · exact hθM x hx z hz
    · have hxz : x + z ∉ localClosedBall K 1 N := fun hmem ↦ hx <| by
        simpa [add_sub_cancel_right] using
          sub_mem_localClosedBall hmem (localClosedBall_monotone 1 hMN hz)
      simp [hθ_supp hxz, hθ_supp hx]
  refine ⟨_, fun x ↦ norm_vladimirovOp_le_of_uniform_locallyConstant hα
    hθ_loc.continuous.aestronglyMeasurable (fun y ↦ Real.norm_eq_abs _ ▸ hC₀ y) hcoset x⟩

private lemma setIntegral_kochubeiKernel_sub_eq_zero {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ)
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    ∫ ξ in localClosedBall K 1 N, kochubeiKernel K χ α N μ (x 0 - ξ 0)
      ∂(localVecAddHaar K 1) = 0 := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  have hB_meas : MeasurableSet B := measurableSet_localClosedBall 1 N
  let e : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
  have hpre_x : (fun z : Fin 1 → K ↦ z + (-x)) ⁻¹' B = B := by
    ext z; simp only [mem_preimage, B]
    exact ⟨fun hz ↦ by simpa [add_assoc] using add_mem_localClosedBall hz hx,
      fun hz ↦ add_mem_localClosedBall hz (neg_mem_localClosedBall hx)⟩
  have hinv : ∫ z in B, kochubeiKernel K χ α N μ (x 0 - z 0) ∂μ₁ =
      ∫ z in B, kochubeiKernel K χ α N μ (-(z 0)) ∂μ₁ := by
    have hcongr : EqOn (fun z ↦ kochubeiKernel K χ α N μ (x 0 - z 0))
        (fun z ↦ kochubeiKernel K χ α N μ (-((z + (-x)) 0))) B := fun z _ ↦ by
      dsimp only; simp [Pi.add_apply]; ring
    rw [setIntegral_congr_fun hB_meas hcongr]
    conv_lhs => rw [← hpre_x]
    exact (measurePreserving_add_right μ₁ (-x)).setIntegral_preimage_emb
      (Homeomorph.addRight (-x)).measurableEmbedding
      (fun w ↦ kochubeiKernel K χ α N μ (-(w 0))) B
  have hneg : ∫ z in B, kochubeiKernel K χ α N μ (-(z 0)) ∂μ₁ =
      ∫ z in B, kochubeiKernel K χ α N μ (z 0) ∂μ₁ :=
    setIntegral_congr_fun hB_meas fun z _ ↦ kochubeiKernel_neg hχ.isSmoothUnitaryAddChar α N μ _
  have hpre : e ⁻¹' valuationBall K (-N) = B := (localClosedBall_fin_one_eq N).symm
  rw [hinv, hneg, ← setIntegral_kochubeiKernel_eq_zero hχ hα N hμ,
    ← measurePreserving_funUnique_localVecAddHaar.map_eq,
    setIntegral_map_equiv e (kochubeiKernel K χ α N μ) (valuationBall K (-N)), hpre]; rfl

private lemma kochubeiKernel_conv_of_pde {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) {N : ℤ} {φ f : (Fin 1 → K) → ℝ}
    (hφ_loc : IsLocallyConstant φ) (hφ_supp : EqOn φ 0 (localClosedBall K 1 N)ᶜ)
    (hf_int : IntegrableOn f (localClosedBall K 1 N) (localVecAddHaar K 1))
    (hpde : EqOn (fun y ↦ regionalVladimirovOp K α N φ y + ballEigenvalue K α N * φ y)
      (fun y ↦ f y - (Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ ξ in localClosedBall K 1 N, f ξ ∂(localVecAddHaar K 1)) (localClosedBall K 1 N))
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    φ x = ∫ ξ in localClosedBall K 1 N,
      kochubeiKernel K χ α N (ballEigenvalue K α N) (x 0 - ξ 0) * f ξ
        ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  have hB_meas : MeasurableSet B := measurableSet_localClosedBall 1 N
  have hlam_pos := ballEigenvalue_pos (K := K) (by linarith : 0 < α) N
  let cf : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁
  have hinv := kochubeiResolvent_regionalVladimirovOp_add_eq hχ hα N hlam_pos hφ_loc hφ_supp hx
  have hR_eq : kochubeiResolvent K χ α N (ballEigenvalue K α N)
      (fun y ↦ regionalVladimirovOp K α N φ y + ballEigenvalue K α N * φ y) x =
      kochubeiResolvent K χ α N (ballEigenvalue K α N) (fun y ↦ f y - cf) x := by
    simp_rw [kochubeiResolvent_def]; congr 1
    · exact setIntegral_congr_fun hB_meas fun ξ hξ ↦ by
        rw [show regionalVladimirovOp K α N φ ξ + ballEigenvalue K α N * φ ξ =
          f ξ - cf from hpde hξ]
    · congr 1; exact setIntegral_congr_fun hB_meas fun ξ hξ ↦ hpde hξ
  have hmean0 : ∫ ξ in B, (f ξ - cf) ∂μ₁ = 0 := by
    rw [integral_sub hf_int
        (integrableOn_const (hs := (isCompact_localClosedBall 1 N).measure_lt_top.ne)),
      setIntegral_const, measureReal_localVecAddHaar_localClosedBall, smul_eq_mul,
      Int.ofNat_one, one_mul, zpow_mul_neg_zpow_mul (K := K) N, sub_self]
  have hcont_k : Continuous (fun ξ : Fin 1 → K ↦
      kochubeiKernel K χ α N (ballEigenvalue K α N) (x 0 - ξ 0)) :=
    (continuous_kochubeiKernel hχ.isSmoothUnitaryAddChar hα N hlam_pos).comp
      (continuous_const.sub (continuous_apply 0))
  have hfk_int : IntegrableOn (fun ξ ↦
      kochubeiKernel K χ α N (ballEigenvalue K α N) (x 0 - ξ 0) * f ξ) B μ₁ := by
    refine (hf_int.norm.const_mul (∫ η in (valuationBall K N)ᶜ,
      ((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N +
        ballEigenvalue K α N)⁻¹ ∂(localAddHaar K))).mono'
      (hcont_k.aestronglyMeasurable.restrict.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards with ξ; rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_kochubeiKernel_le hχ.isSmoothUnitaryAddChar hα N hlam_pos _) (norm_nonneg _)
  have hck_int : IntegrableOn (fun ξ ↦
      kochubeiKernel K χ α N (ballEigenvalue K α N) (x 0 - ξ 0) * cf) B μ₁ :=
    (hcont_k.continuousOn.integrableOn_compact (isCompact_localClosedBall 1 N)).mul_const _
  rw [hR_eq, kochubeiResolvent_eq_integral_of_integral_eq_zero _ _ _ _ hmean0] at hinv
  simp_rw [mul_sub] at hinv
  rw [integral_sub hfk_int hck_int, integral_mul_const,
    setIntegral_kochubeiKernel_sub_eq_zero hχ hα N hlam_pos hx, zero_mul, sub_zero] at hinv
  exact hinv.symm

private lemma regional_add_eigen_of_eqOn_kochubeiResolvent {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 1 < α) {N : ℤ} {c : ℝ}
    {f u : (Fin 1 → K) → ℝ} (hf_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator f))
    (hu_eq : EqOn u (fun z ↦ c + (localClosedBall K 1 N).indicator
      (kochubeiResolvent K χ α N (ballEigenvalue K α N) f) z) (localClosedBall K 1 N))
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    regionalVladimirovOp K α N u x + ballEigenvalue K α N * u x - ballEigenvalue K α N * c =
      f x := by
  set B := localClosedBall K 1 N
  set ψ : (Fin 1 → K) → ℝ := B.indicator (kochubeiResolvent K χ α N (ballEigenvalue K α N) f)
  have hlam_pos := ballEigenvalue_pos (K := K) (by linarith : 0 < α) N
  have hreg : regionalVladimirovOp K α N u x = regionalVladimirovOp K α N ψ x := by
    simp_rw [regionalVladimirovOp_def]; congr 1
    exact setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun y hy ↦ by
      rw [hu_eq hx, hu_eq hy]; ring_nf
  have hright := regionalVladimirovOp_add_kochubeiResolvent_eq hχ hα N hlam_pos hf_loc hx
  have hψ_eq : B.indicator (kochubeiResolvent K χ α N (ballEigenvalue K α N) (B.indicator f)) =
      ψ := by dsimp only [ψ]; rw [kochubeiResolvent_indicator_eq]
  rw [hψ_eq, Set.indicator_of_mem hx] at hright
  rw [hreg, hu_eq hx]; linear_combination hright

end SharedHelpers

/-! ### Section 7.1: Homogeneous 1D Strong and Distributional Solutions -/

section Section71

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Explicit closed-form solution family $u_h$ of the homogeneous one-dimensional Neumann problem
for $\alpha > 1$:
$$u_h(x) = \begin{cases}
  h + \int_{B_N} r_{\lambda_N}(x - \xi) f(\xi)\, d\xi, & x \in B_N(K^1), \\
  h, & x \in (B_N(K^1))^c.
\end{cases}$$ -/
noncomputable def strongHomogeneousSol (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (h : ℝ)
    (f : (Fin 1 → K) → ℝ) (x : Fin 1 → K) : ℝ :=
  h + (localClosedBall K 1 N).indicator (fun y ↦ ∫ ξ in localClosedBall K 1 N,
    kochubeiKernel K χ α N (ballEigenvalue K α N) (y 0 - ξ 0) * f ξ
      ∂(localVecAddHaar K 1)) x

/-- Unfolding equation for `strongHomogeneousSol`. -/
theorem strongHomogeneousSol_def (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (h : ℝ)
    (f : (Fin 1 → K) → ℝ) (x : Fin 1 → K) :
    strongHomogeneousSol K χ α N h f x =
      h + (localClosedBall K 1 N).indicator (fun y ↦ ∫ ξ in localClosedBall K 1 N,
        kochubeiKernel K χ α N (ballEigenvalue K α N) (y 0 - ξ 0) * f ξ
          ∂(localVecAddHaar K 1)) x := by rfl

/-- Distributional $L^1(B_N)$ solution predicate for the homogeneous one-dimensional Neumann
problem (`\label{sec7}`, L652): $u \in L^1(B_N(K^1))$ agrees with its average
$h = q^{-N} \int_{B_N} u$ on $(B_N(K^1))^c$, and for every $\theta \in \mathcal{D}(B_N(K^1))$,
$\int_{B_N} (u(x) - h)(D^{\alpha, 1} \theta)(x)\, dx = \int_{B_N} f(x) \theta(x)\, dx$. -/
def IsDistributionalStrongNeumannSol (α : ℝ) (N : ℤ) (f u : (Fin 1 → K) → ℝ) : Prop :=
  IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1) ∧
    (∀ y ∈ (localClosedBall K 1 N)ᶜ,
      u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) ∧
    ∀ θ : (Fin 1 → K) → ℝ, IsLocallyConstant θ →
      EqOn θ 0 (localClosedBall K 1 N)ᶜ →
      ∫ x in localClosedBall K 1 N,
        (u x - (Nat.card 𝓀[K] : ℝ) ^ (-N) *
          ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) *
          vladimirovOp K 1 α θ x ∂(localVecAddHaar K 1) =
        ∫ x in localClosedBall K 1 N, f x * θ x ∂(localVecAddHaar K 1)

/-- Unfolding equation for `IsDistributionalStrongNeumannSol`. -/
theorem isDistributionalStrongNeumannSol_def (α : ℝ) (N : ℤ) (f u : (Fin 1 → K) → ℝ) :
    IsDistributionalStrongNeumannSol K α N f u =
      (IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1) ∧
        (∀ y ∈ (localClosedBall K 1 N)ᶜ,
          u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) *
            ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) ∧
        ∀ θ : (Fin 1 → K) → ℝ, IsLocallyConstant θ →
          EqOn θ 0 (localClosedBall K 1 N)ᶜ →
          ∫ x in localClosedBall K 1 N,
            (u x - (Nat.card 𝓀[K] : ℝ) ^ (-N) *
              ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) *
              vladimirovOp K 1 α θ x ∂(localVecAddHaar K 1) =
            ∫ x in localClosedBall K 1 N, f x * θ x ∂(localVecAddHaar K 1)) := by rfl

variable {K}

/-- Evaluation of `strongHomogeneousSol` on $B_N(K^1)$. -/
@[simp, grind =]
theorem strongHomogeneousSol_of_mem {χ : AddChar K ℂ} {α : ℝ} {N : ℤ} {h : ℝ}
    {f : (Fin 1 → K) → ℝ} {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    strongHomogeneousSol K χ α N h f x =
      h + ∫ ξ in localClosedBall K 1 N,
        kochubeiKernel K χ α N (ballEigenvalue K α N) (x 0 - ξ 0) * f ξ
          ∂(localVecAddHaar K 1) := by
  rw [strongHomogeneousSol_def, Set.indicator_of_mem hx]

/-- Evaluation of `strongHomogeneousSol` outside $B_N(K^1)$. -/
@[simp, grind =]
theorem strongHomogeneousSol_of_notMem {χ : AddChar K ℂ} {α : ℝ} {N : ℤ} {h : ℝ}
    {f : (Fin 1 → K) → ℝ} {x : Fin 1 → K} (hx : x ∉ localClosedBall K 1 N) :
    strongHomogeneousSol K χ α N h f x = h := by
  rw [strongHomogeneousSol_def, Set.indicator_of_notMem hx, add_zero]

/-- When $\int_{B_N} f = 0$, `strongHomogeneousSol` on $B_N(K^1)$ equals
$h + R_{\lambda_N} f$. -/
theorem strongHomogeneousSol_eq_add_kochubeiResolvent {χ : AddChar K ℂ} {α : ℝ} {N : ℤ}
    {h : ℝ} {f : (Fin 1 → K) → ℝ}
    (hf_mean : ∫ ξ in localClosedBall K 1 N, f ξ ∂(localVecAddHaar K 1) = 0)
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    strongHomogeneousSol K χ α N h f x =
      h + kochubeiResolvent K χ α N (ballEigenvalue K α N) f x := by
  rw [strongHomogeneousSol_of_mem hx,
    kochubeiResolvent_eq_integral_of_integral_eq_zero χ α N (ballEigenvalue K α N) hf_mean x]

/-- Characterization of `IsDistributionalStrongNeumannSol`. -/
@[simp, grind =]
theorem isDistributionalStrongNeumannSol_iff {α : ℝ} {N : ℤ} {f u : (Fin 1 → K) → ℝ} :
    IsDistributionalStrongNeumannSol K α N f u ↔
      IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1) ∧
        (∀ y ∈ (localClosedBall K 1 N)ᶜ,
          u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) *
            ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) ∧
        ∀ θ : (Fin 1 → K) → ℝ, IsLocallyConstant θ →
          EqOn θ 0 (localClosedBall K 1 N)ᶜ →
          ∫ x in localClosedBall K 1 N,
            (u x - (Nat.card 𝓀[K] : ℝ) ^ (-N) *
              ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) *
              vladimirovOp K 1 α θ x ∂(localVecAddHaar K 1) =
            ∫ x in localClosedBall K 1 N, f x * θ x ∂(localVecAddHaar K 1) := by rfl

/-- Equivalent regional-operator formulation of `IsDistributionalStrongNeumannSol` for
$\alpha > 0$:
$$\int_{B_N} u(x)\bigl(\Delta^\alpha_N \theta(x) + \lambda_N \theta(x)\bigr)\, dx -
  \lambda_N h \int_{B_N} \theta(x)\, dx = \int_{B_N} f(x) \theta(x)\, dx.$$ -/
theorem isDistributionalStrongNeumannSol_iff_regional {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f u : (Fin 1 → K) → ℝ} :
    IsDistributionalStrongNeumannSol K α N f u ↔
      IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1) ∧
        (∀ y ∈ (localClosedBall K 1 N)ᶜ,
          u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) *
            ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) ∧
        ∀ θ : (Fin 1 → K) → ℝ, IsLocallyConstant θ →
          EqOn θ 0 (localClosedBall K 1 N)ᶜ →
          (∫ x in localClosedBall K 1 N,
              u x * (regionalVladimirovOp K α N θ x + ballEigenvalue K α N * θ x)
                ∂(localVecAddHaar K 1)) -
            ballEigenvalue K α N * ((Nat.card 𝓀[K] : ℝ) ^ (-N) *
              ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) *
              ∫ x in localClosedBall K 1 N, θ x ∂(localVecAddHaar K 1) =
            ∫ x in localClosedBall K 1 N, f x * θ x ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  rw [isDistributionalStrongNeumannSol_iff]
  refine and_congr_right fun hu_int ↦ and_congr_right fun _ ↦
    forall_congr' fun θ ↦ forall_congr' fun hθ_loc ↦ forall_congr' fun hθ_supp ↦ ?_
  let h : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ z in B, u z ∂μ₁
  have hθ_bdd := exists_bound_of_isLocallyConstant_supp_ss N hθ_loc hθ_supp
  have hDθ_int : IntegrableOn (vladimirovOp K 1 α θ) B μ₁ :=
    integrableOn_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hθ_loc hθ_bdd
  obtain ⟨C, hC⟩ := bound_vladimirovOp_of_supp hα N hθ_loc hθ_supp
  have huDθ_int : IntegrableOn (fun x ↦ u x * vladimirovOp K 1 α θ x) B μ₁ :=
    (hu_int.bdd_mul hDθ_int.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hθ_int : IntegrableOn θ B μ₁ :=
    hθ_loc.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall 1 N)
  have hreg_eq : EqOn (fun x ↦ u x * vladimirovOp K 1 α θ x)
      (fun x ↦ u x * (regionalVladimirovOp K α N θ x + ballEigenvalue K α N * θ x)) B :=
    fun x hx ↦ by
      dsimp only; rw [regionalVladimirovOp_add_eq_vladimirovOp_on_ball_ss hα hθ_loc hθ_supp hx]
  have hD_int_eq : ∫ x in B, vladimirovOp K 1 α θ x ∂μ₁ =
      ballEigenvalue K α N * ∫ x in B, θ x ∂μ₁ := by
    have hpt : EqOn (vladimirovOp K 1 α θ)
        (fun x ↦ regionalVladimirovOp K α N θ x + ballEigenvalue K α N * θ x) B :=
      fun x hx ↦ (regionalVladimirovOp_add_eq_vladimirovOp_on_ball_ss hα hθ_loc hθ_supp hx).symm
    have hreg_int := integrableOn_regionalVladimirovOp_ball hα N hθ_loc hθ_supp
    rw [setIntegral_congr_fun hB_meas hpt, integral_add hreg_int (hθ_int.const_mul _),
      setIntegral_regionalVladimirovOp_eq_zero hα N hθ_loc hθ_supp, zero_add, integral_const_mul]
  have hlhs : ∫ x in B, (u x - h) * vladimirovOp K 1 α θ x ∂μ₁ =
      (∫ x in B, u x * (regionalVladimirovOp K α N θ x + ballEigenvalue K α N * θ x) ∂μ₁) -
        ballEigenvalue K α N * h * ∫ x in B, θ x ∂μ₁ := by
    have hsub : EqOn (fun x ↦ (u x - h) * vladimirovOp K 1 α θ x)
        (fun x ↦ u x * vladimirovOp K 1 α θ x - h * vladimirovOp K 1 α θ x) B :=
      fun _ _ ↦ sub_mul _ _ _
    rw [setIntegral_congr_fun hB_meas hsub, integral_sub huDθ_int (hDθ_int.const_mul h),
      integral_const_mul, setIntegral_congr_fun hB_meas hreg_eq, hD_int_eq]; ring
  rw [hlhs]

/-- **Theorem 7.1 (Distributional $L^1(B_N)$ version):** for $\alpha > 1$, rank-zero
$\chi$, $f \in L^1(B_N(K^1))$ with $\int_{B_N} f = 0$, and any $h \in \mathbb{R}$,
`u = strongHomogeneousSol K χ α N h f` is continuous and bounded on $B_N$ (and bounded on $K^1$),
integrable on $B_N$ with average $q^{-N} \int_{B_N} u = h$, satisfies $\mathcal{N}_\alpha u = 0$
on $B_N^c$, and is a distributional strong Neumann solution in $L^1(B_N)$. -/
theorem theorem_T2_distributional {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) (h : ℝ) {f : (Fin 1 → K) → ℝ}
    (hf_int : IntegrableOn f (localClosedBall K 1 N) (localVecAddHaar K 1))
    (hf_mean : ∫ x in localClosedBall K 1 N, f x ∂(localVecAddHaar K 1) = 0) :
    let u := strongHomogeneousSol K χ α N h f
    ContinuousOn u (localClosedBall K 1 N) ∧
      (∃ C : ℝ, ∀ x : Fin 1 → K, |u x| ≤ C) ∧
      IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1) ∧
      (Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ x in localClosedBall K 1 N, u x ∂(localVecAddHaar K 1) = h ∧
      (∀ y ∈ (localClosedBall K 1 N)ᶜ,
        neumannNormalOp K 1 α (localClosedBall K 1 N) u y = 0) ∧
      IsDistributionalStrongNeumannSol K α N f u := by
  intro u; set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  have hα0 : 0 < α := by linarith
  have hlam_pos := ballEigenvalue_pos (K := K) hα0 N
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  have hu_eqOn : EqOn u (fun x ↦ h + kochubeiResolvent K χ α N (ballEigenvalue K α N) f x) B :=
    fun _ hx ↦ strongHomogeneousSol_eq_add_kochubeiResolvent hf_mean hx
  have hu_cont : ContinuousOn u B := by
    have hcont_R := continuous_kochubeiResolvent hχ.isSmoothUnitaryAddChar hα N hlam_pos hf_int
    exact (continuous_const.add hcont_R).continuousOn.congr fun _ hx ↦ hu_eqOn hx
  obtain ⟨C₀, hC₀⟩ :=
    kochubeiResolvent_bounded_on_ball hχ.isSmoothUnitaryAddChar hα N hlam_pos hf_int
  have hu_bdd : ∃ C : ℝ, ∀ x : Fin 1 → K, |u x| ≤ C := by
    refine ⟨max (|h| + C₀) |h|, fun x ↦ ?_⟩
    by_cases hx : x ∈ B
    · rw [hu_eqOn hx]
      linarith [abs_add_le h (kochubeiResolvent K χ α N (ballEigenvalue K α N) f x),
        hC₀ x hx, le_max_left (|h| + C₀) |h|]
    · dsimp only [u]; rw [strongHomogeneousSol_of_notMem hx]; exact le_max_right _ _
  have hu_int : IntegrableOn u B μ₁ :=
    hu_cont.integrableOn_compact (isCompact_localClosedBall 1 N)
  have hu_mean : (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ x in B, u x ∂μ₁ = h := by
    rw [setIntegral_congr_fun hB_meas hu_eqOn,
      integral_add (integrableOn_const (hs := (isCompact_localClosedBall 1 N).measure_lt_top.ne))
        (integrableOn_kochubeiResolvent_ball hχ.isSmoothUnitaryAddChar hα N hlam_pos hf_int),
      setIntegral_const, measureReal_localVecAddHaar_localClosedBall, smul_eq_mul, Int.ofNat_one,
      one_mul, setIntegral_kochubeiResolvent_ball hχ hα N hlam_pos hf_int, hf_mean, mul_zero,
      add_zero, neg_zpow_mul_zpow_mul (K := K) N]
  have hu_compl : ∀ y ∈ Bᶜ, u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ z in B, u z ∂μ₁ :=
    fun y hy ↦ by dsimp only [u]; rw [strongHomogeneousSol_of_notMem hy, hu_mean]
  have hu_neumann : ∀ y ∈ Bᶜ, neumannNormalOp K 1 α B u y = 0 := fun y hy ↦
    (neumannNormalOp_ball_eq_zero_iff hα0 hu_int hy).mpr (hu_compl y hy)
  refine ⟨hu_cont, hu_bdd, hu_int, hu_mean, hu_neumann, isDistributionalStrongNeumannSol_iff.mpr
    ⟨hu_int, hu_compl, fun θ hθ_loc hθ_supp ↦ ?_⟩⟩
  have hpt : EqOn (fun x ↦ (u x - (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ z in B, u z ∂μ₁) *
      vladimirovOp K 1 α θ x)
      (fun x ↦ kochubeiResolvent K χ α N (ballEigenvalue K α N) f x * vladimirovOp K 1 α θ x)
      B := fun x hx ↦ by dsimp only; rw [hu_mean, hu_eqOn hx, add_sub_cancel_left]
  rw [setIntegral_congr_fun hB_meas hpt]
  exact integral_kochubeiResolvent_ballEigenvalue_mul_vladimirovOp hχ hα N hf_int hθ_loc hθ_supp

/-- **Theorem 7.1 (Pointwise strong solution version):** if $\alpha > 1$,
$\chi$ has rank zero, $f$ is locally constant on $B_N(K^1)$ with $\int_{B_N} f = 0$, and
$h \in \mathbb{R}$, then `u = strongHomogeneousSol K χ α N h f` is globally bounded and locally
constant, satisfies `\eqref{7-5}`, and is a pointwise strong solution of
`\eqref{7-1}`--`\eqref{7-2}` with $g = 0$. -/
theorem theorem_T2_strong {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) (h : ℝ) {f : (Fin 1 → K) → ℝ}
    (hf_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator f))
    (hf_mean : ∫ x in localClosedBall K 1 N, f x ∂(localVecAddHaar K 1) = 0) :
    let u := strongHomogeneousSol K χ α N h f
    (∃ C : ℝ, ∀ x : Fin 1 → K, |u x| ≤ C) ∧
      IsLocallyConstant u ∧
      (∀ y ∈ (localClosedBall K 1 N)ᶜ,
        u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) *
          ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) ∧
      IsStrongNeumannSol K 1 α (localClosedBall K 1 N) f 0 u := by
  intro u; set B := localClosedBall K 1 N
  have hα0 : 0 < α := by linarith
  obtain ⟨_, hu_bdd, _, hu_mean, hu_neumann, _⟩ := theorem_T2_distributional hχ hα N h
    (integrableOn_of_isLocallyConstant_indicator hf_loc) hf_mean
  let ψ : (Fin 1 → K) → ℝ :=
    B.indicator (kochubeiResolvent K χ α N (ballEigenvalue K α N) f)
  have hu_eq : u = (fun _ ↦ h) + ψ := by
    ext x; dsimp only [Pi.add_apply, u, ψ]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, strongHomogeneousSol_eq_add_kochubeiResolvent hf_mean hx]
    · rw [Set.indicator_of_notMem hx, add_zero, strongHomogeneousSol_of_notMem hx]
  have hu_loc : IsLocallyConstant u := by
    rw [hu_eq]
    exact (IsLocallyConstant.const h).add
      (kochubeiResolvent_isLocallyConstant_on_ball χ α N (ballEigenvalue K α N) hf_loc)
  have hu_compl : ∀ y ∈ Bᶜ, u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) *
      ∫ z in B, u z ∂(localVecAddHaar K 1) := fun y hy ↦ by
    dsimp only [u]; rw [strongHomogeneousSol_of_notMem hy, hu_mean]
  refine ⟨hu_bdd, hu_loc, hu_compl, isStrongNeumannSol_iff.mpr ⟨fun x hx ↦ ?_, hu_neumann⟩⟩
  rw [vladimirovOp_ball_eq_of_eqOn_compl_const hα0
    (isLocallyConstant_indicator_of_isLocallyConstant_ss N hu_loc)
    (fun y hy ↦ strongHomogeneousSol_of_notMem hy) hx]
  exact regional_add_eigen_of_eqOn_kochubeiResolvent hχ hα hf_loc
    (fun z _ ↦ by rw [hu_eq]; rfl) hx

end Section71

/-! ### Section 7.2: Inhomogeneous 1D Strong Solutions -/

section Section72

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Explicit closed-form solution family $u_h$ of the inhomogeneous one-dimensional Neumann
problem (`\label{sec7}`, Section 7.2) for $\alpha > 1$:
$$u_h(x) = \begin{cases}
  h + \int_{B_N} r_{\lambda_N}(x - \xi) f(\xi)\, d\xi, & x \in B_N(K^1), \\
  h + \dfrac{\lvert x_0 \rvert_K^{1 + \alpha} g(x)}{c_{1, \alpha} q^N}, & x \in (B_N(K^1))^c.
\end{cases}$$ -/
noncomputable def strongInhomogeneousSol (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (h : ℝ)
    (f g : (Fin 1 → K) → ℝ) (x : Fin 1 → K) : ℝ :=
  h + (localClosedBall K 1 N).indicator (fun y ↦ ∫ ξ in localClosedBall K 1 N,
      kochubeiKernel K χ α N (ballEigenvalue K α N) (y 0 - ξ 0) * f ξ
        ∂(localVecAddHaar K 1)) x +
    (localClosedBall K 1 N)ᶜ.indicator (fun y ↦
      (normalizedAbsoluteValue K (y 0) : ℝ) ^ ((1 : ℝ) + α) * g y /
        (vladimirovConst K 1 α * (Nat.card 𝓀[K] : ℝ) ^ N)) x

/-- Unfolding equation for `strongInhomogeneousSol`. -/
theorem strongInhomogeneousSol_def (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (h : ℝ)
    (f g : (Fin 1 → K) → ℝ) (x : Fin 1 → K) :
    strongInhomogeneousSol K χ α N h f g x =
      h + (localClosedBall K 1 N).indicator (fun y ↦ ∫ ξ in localClosedBall K 1 N,
          kochubeiKernel K χ α N (ballEigenvalue K α N) (y 0 - ξ 0) * f ξ
            ∂(localVecAddHaar K 1)) x +
        (localClosedBall K 1 N)ᶜ.indicator (fun y ↦
          (normalizedAbsoluteValue K (y 0) : ℝ) ^ ((1 : ℝ) + α) * g y /
            (vladimirovConst K 1 α * (Nat.card 𝓀[K] : ℝ) ^ N)) x := by rfl

variable {K}

/-- Evaluation of `strongInhomogeneousSol` on $B_N(K^1)$. -/
@[simp, grind =]
theorem strongInhomogeneousSol_of_mem {χ : AddChar K ℂ} {α : ℝ} {N : ℤ} {h : ℝ}
    {f g : (Fin 1 → K) → ℝ} {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    strongInhomogeneousSol K χ α N h f g x =
      h + ∫ ξ in localClosedBall K 1 N,
        kochubeiKernel K χ α N (ballEigenvalue K α N) (x 0 - ξ 0) * f ξ
          ∂(localVecAddHaar K 1) := by
  rw [strongInhomogeneousSol_def, Set.indicator_of_mem hx,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]

/-- Evaluation of `strongInhomogeneousSol` outside $B_N(K^1)$. -/
@[simp, grind =]
theorem strongInhomogeneousSol_of_notMem {χ : AddChar K ℂ} {α : ℝ} {N : ℤ} {h : ℝ}
    {f g : (Fin 1 → K) → ℝ} {x : Fin 1 → K} (hx : x ∉ localClosedBall K 1 N) :
    strongInhomogeneousSol K χ α N h f g x =
      h + (normalizedAbsoluteValue K (x 0) : ℝ) ^ ((1 : ℝ) + α) * g x /
        (vladimirovConst K 1 α * (Nat.card 𝓀[K] : ℝ) ^ N) := by
  rw [strongInhomogeneousSol_def, Set.indicator_of_notMem hx, add_zero, Set.indicator_of_mem hx]

/-- Specialization of `strongInhomogeneousSol` at $g = 0$ recovers `strongHomogeneousSol`. -/
@[simp]
theorem strongInhomogeneousSol_zero_right (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (h : ℝ)
    (f : (Fin 1 → K) → ℝ) :
    strongInhomogeneousSol K χ α N h f 0 = strongHomogeneousSol K χ α N h f := by
  ext x; simp [strongInhomogeneousSol_def, strongHomogeneousSol_def]

/-- **Equivalent exterior inhomogeneous Neumann condition (Section 7.2, L687):** for
$u \in L^1(B_N(K^1))$ and $y \in (B_N(K^1))^c$,
$$(\mathcal{N}_\alpha u)(y) = g(y) \iff
  c_{1, \alpha}\bigl(q^N u(y) - \int_{B_N} u\bigr) = \lvert y_0 \rvert_K^{1 + \alpha} g(y).$$ -/
theorem neumannNormalOp_ball_eq_iff {α : ℝ} {N : ℤ} {u g : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1))
    {y : Fin 1 → K} (hy : y ∈ (localClosedBall K 1 N)ᶜ) :
    neumannNormalOp K 1 α (localClosedBall K 1 N) u y = g y ↔
      vladimirovConst K 1 α * ((Nat.card 𝓀[K] : ℝ) ^ N * u y -
        ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) =
        (normalizedAbsoluteValue K (y 0) : ℝ) ^ ((1 : ℝ) + α) * g y := by
  have hy_lt : (Nat.card 𝓀[K] : ℝ) ^ N < (normalizedAbsoluteValue K (y 0) : ℝ) := by
    have hlt := not_le.mp (show ¬ localSupNorm K 1 y ≤ (Nat.card 𝓀[K] : ℝ) ^ N from hy)
    rwa [localSupNorm_fin_one] at hlt
  have hy_pos : 0 < (normalizedAbsoluteValue K (y 0) : ℝ) ^ ((1 : ℝ) + α) :=
    Real.rpow_pos_of_pos ((zpow_pos (card_res_pos_ss (K := K)) N).trans hy_lt) _
  rw [neumannNormalOp_localClosedBall_eq α hy hu]
  simp only [Nat.cast_one, one_mul, localSupNorm_fin_one]
  rw [div_mul_eq_mul_div, div_eq_iff hy_pos.ne', mul_comm (g y)]

/-- **Repaired interior reduction (Section 7.2, L691 repaired):** for $\alpha > 0$,
$g \in L^1(B_N(K^1)^c)$, $u$ locally constant on $B_N(K^1)$ satisfying
$\mathcal{N}_\alpha u = g$ on $(B_N(K^1))^c$, and $h = q^{-N} \int_{B_N} u$, the function
$y \mapsto u(y) / \lvert y_0 \rvert_K^{1 + \alpha}$ is integrable on $(B_N(K^1))^c$ and for every
$x \in B_N(K^1)$,
$$(D^{\alpha, 1} u)(x) = (\Delta^\alpha_N u)(x) + \lambda_N u(x) - \lambda_N h -
  q^{-N} \int_{(B_N(K^1))^c} g(y)\, dy.$$ -/
theorem section7_2_interior_reduction {α : ℝ} (hα : 0 < α) {N : ℤ} {g u : (Fin 1 → K) → ℝ}
    (hg : IntegrableOn g (localClosedBall K 1 N)ᶜ (localVecAddHaar K 1))
    (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    (hu_neumann : ∀ y ∈ (localClosedBall K 1 N)ᶜ,
      neumannNormalOp K 1 α (localClosedBall K 1 N) u y = g y) :
    let h : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-N) *
      ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)
    IntegrableOn (fun y : Fin 1 → K ↦
        u y / (normalizedAbsoluteValue K (y 0) : ℝ) ^ ((1 : ℝ) + α))
      (localClosedBall K 1 N)ᶜ (localVecAddHaar K 1) ∧
      ∀ x ∈ localClosedBall K 1 N,
        vladimirovOp K 1 α u x =
          regionalVladimirovOp K α N u x + ballEigenvalue K α N * u x -
            ballEigenvalue K α N * h -
            (Nat.card 𝓀[K] : ℝ) ^ (-N) *
              ∫ y in (localClosedBall K 1 N)ᶜ, g y ∂(localVecAddHaar K 1) := by
  intro h; set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  have hB_compl := (measurableSet_localClosedBall (K := K) 1 N).compl
  have hu_int := integrableOn_of_isLocallyConstant_indicator hu_loc
  have hq_pos := card_res_pos_ss (K := K); have hc_pos := vladimirovConst_pos K 1 hα
  have hqN_ne : (Nat.card 𝓀[K] : ℝ) ^ N ≠ 0 := (zpow_pos hq_pos N).ne'
  let rhs : (Fin 1 → K) → ℝ := fun y ↦
    h * ((localSupNorm K 1 y) ^ ((1 : ℝ) + α))⁻¹ +
      (vladimirovConst K 1 α * (Nat.card 𝓀[K] : ℝ) ^ N)⁻¹ * g y
  have hEq_norm : EqOn (fun y ↦ u y / (localSupNorm K 1 y) ^ ((1 : ℝ) + α)) rhs Bᶜ := by
    intro y hy
    have hrel := (neumannNormalOp_ball_eq_iff hu_int hy).mp (hu_neumann y hy)
    have hy_lt : (Nat.card 𝓀[K] : ℝ) ^ N < (normalizedAbsoluteValue K (y 0) : ℝ) := by
      have hlt := not_le.mp (show ¬ localSupNorm K 1 y ≤ (Nat.card 𝓀[K] : ℝ) ^ N from hy)
      rwa [localSupNorm_fin_one] at hlt
    have hy_pos : 0 < (normalizedAbsoluteValue K (y 0) : ℝ) ^ ((1 : ℝ) + α) :=
      Real.rpow_pos_of_pos ((zpow_pos hq_pos N).trans hy_lt) _
    rw [(zpow_mul_neg_zpow_mul (K := K) N
      (∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1))).symm] at hrel
    dsimp only [rhs]; rw [localSupNorm_fin_one]
    field_simp [hc_pos.ne', hqN_ne, hy_pos.ne']; linear_combination hrel
  have hEq_abs : EqOn (fun y ↦ u y / (normalizedAbsoluteValue K (y 0) : ℝ) ^ ((1 : ℝ) + α))
      rhs Bᶜ := fun y hy ↦ by dsimp only; rw [← localSupNorm_fin_one y]; exact hEq_norm hy
  have hinv_int : IntegrableOn (fun y : Fin 1 → K ↦ ((localSupNorm K 1 y) ^ ((1 : ℝ) + α))⁻¹)
      Bᶜ μ₁ := by
    simpa only [Nat.cast_one] using
      integrableOn_inv_rpow_localClosedBall_compl (K := K) (n := 1) hα N
  have hrhs_int : IntegrableOn rhs Bᶜ μ₁ := (hinv_int.const_mul h).add (hg.const_mul _)
  have hu_div_int : IntegrableOn (fun y ↦ u y / (localSupNorm K 1 y) ^ ((1 : ℝ) + α)) Bᶜ μ₁ :=
    hrhs_int.congr_fun hEq_norm.symm hB_compl
  refine ⟨hrhs_int.congr_fun hEq_abs.symm hB_compl, fun x hx ↦ ?_⟩
  rw [vladimirovOp_ball_eq_regional_add_sub hα hu_loc hu_div_int hx,
    setIntegral_congr_fun hB_compl hEq_norm, integral_add (hinv_int.const_mul h) (hg.const_mul _),
    integral_const_mul, integral_const_mul, mul_add, mul_left_comm _ h,
    vladimirovConst_mul_exterior_ball hα N]
  have hcancel : vladimirovConst K 1 α *
      ((vladimirovConst K 1 α * (Nat.card 𝓀[K] : ℝ) ^ N)⁻¹ * ∫ y in Bᶜ, g y ∂μ₁) =
      (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ y in Bᶜ, g y ∂μ₁ := by
    rw [zpow_neg]; field_simp [hc_pos.ne', hqN_ne]
  rw [hcancel]; ring

/-- Local constancy of `strongInhomogeneousSol` on $B_N(K^1)$. -/
theorem isLocallyConstant_indicator_strongInhomogeneousSol {χ : AddChar K ℂ} {α : ℝ}
    {N : ℤ} (h : ℝ) {f g : (Fin 1 → K) → ℝ}
    (hf_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator f)) :
    IsLocallyConstant ((localClosedBall K 1 N).indicator
      (strongInhomogeneousSol K χ α N h f g)) := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  let c₀ : ℝ := (ballEigenvalue K α N)⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁
  let oneB : (Fin 1 → K) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have h1 : IsLocallyConstant oneB :=
    isLocallyConstant_indicator_of_isLocallyConstant_ss N (IsLocallyConstant.const 1)
  have hind_eq : B.indicator (strongInhomogeneousSol K χ α N h f g) =
      (fun _ ↦ h - c₀) * oneB +
        B.indicator (kochubeiResolvent K χ α N (ballEigenvalue K α N) f) := by
    ext x; by_cases hx : x ∈ B
    · simp only [Pi.add_apply, Pi.mul_apply, oneB]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        strongInhomogeneousSol_of_mem hx, kochubeiResolvent_def]
      dsimp only [c₀]; ring
    · simp [oneB, Set.indicator_of_notMem hx]
  rw [hind_eq]
  exact ((IsLocallyConstant.const (h - c₀)).mul h1).add
    (kochubeiResolvent_isLocallyConstant_on_ball χ α N (ballEigenvalue K α N) hf_loc)

/-- Ball average of `strongInhomogeneousSol` over $B_N(K^1)$ equals $h$ for $\alpha > 1$. -/
theorem average_strongInhomogeneousSol {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) (h : ℝ) {f : (Fin 1 → K) → ℝ} (g : (Fin 1 → K) → ℝ)
    (hf_int : IntegrableOn f (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    (Nat.card 𝓀[K] : ℝ) ^ (-N) *
      ∫ z in localClosedBall K 1 N,
        strongInhomogeneousSol K χ α N h f g z ∂(localVecAddHaar K 1) = h := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  have hlam_pos := ballEigenvalue_pos (K := K) (by linarith : 0 < α) N
  let c₀ : ℝ := (ballEigenvalue K α N)⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁
  have hEq : EqOn (strongInhomogeneousSol K χ α N h f g)
      (fun x ↦ (h - c₀) + kochubeiResolvent K χ α N (ballEigenvalue K α N) f x) B :=
    fun x hx ↦ by
      dsimp only
      rw [strongInhomogeneousSol_of_mem hx, kochubeiResolvent_def]; dsimp only [c₀]; ring
  rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 N) hEq,
    integral_add (integrableOn_const (hs := (isCompact_localClosedBall 1 N).measure_lt_top.ne))
      (integrableOn_kochubeiResolvent_ball hχ.isSmoothUnitaryAddChar hα N hlam_pos hf_int),
    setIntegral_const, measureReal_localVecAddHaar_localClosedBall, smul_eq_mul, Int.ofNat_one,
    one_mul, setIntegral_kochubeiResolvent_ball hχ hα N hlam_pos hf_int]
  have hc₀_mul : (Nat.card 𝓀[K] : ℝ) ^ N * c₀ = (ballEigenvalue K α N)⁻¹ * ∫ ξ in B, f ξ ∂μ₁ := by
    dsimp only [c₀]; rw [mul_assoc, mul_left_comm _ (ballEigenvalue K α N)⁻¹,
      zpow_mul_neg_zpow_mul (K := K) N]
  rw [mul_sub, hc₀_mul, sub_add_cancel, neg_zpow_mul_zpow_mul (K := K) N]

/-- **Inhomogeneous strong solution theorem (Section 7.2):** for $\alpha > 1$, rank-zero $\chi$,
$f$ locally constant on $B_N(K^1)$, $g \in L^1(B_N(K^1)^c)$ satisfying the compatibility relation
$\int_{B_N} f + \int_{B_N^c} g = 0$, and any $h \in \mathbb{R}$,
`strongInhomogeneousSol K χ α N h f g` is a pointwise strong solution of
`\eqref{7-1}`--`\eqref{7-2}`. -/
theorem section7_2_inhomogeneous_strong {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) (h : ℝ) {f g : (Fin 1 → K) → ℝ}
    (hf_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator f))
    (hg_int : IntegrableOn g (localClosedBall K 1 N)ᶜ (localVecAddHaar K 1))
    (hcompat : (∫ x in localClosedBall K 1 N, f x ∂(localVecAddHaar K 1)) +
      (∫ y in (localClosedBall K 1 N)ᶜ, g y ∂(localVecAddHaar K 1)) = 0) :
    IsStrongNeumannSol K 1 α (localClosedBall K 1 N) f g
      (strongInhomogeneousSol K χ α N h f g) := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  set u := strongInhomogeneousSol K χ α N h f g
  have hα0 : 0 < α := by linarith
  have hlam_pos := ballEigenvalue_pos (K := K) hα0 N
  have hf_int := integrableOn_of_isLocallyConstant_indicator hf_loc
  have hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u) :=
    isLocallyConstant_indicator_strongInhomogeneousSol h hf_loc
  have hu_int := integrableOn_of_isLocallyConstant_indicator hu_loc
  have hu_mean := average_strongInhomogeneousSol hχ hα N h g hf_int
  have hq_pos := card_res_pos_ss (K := K); have hc_pos := vladimirovConst_pos K 1 hα0
  have hqN_ne : (Nat.card 𝓀[K] : ℝ) ^ N ≠ 0 := (zpow_pos hq_pos N).ne'
  have hu_neumann : ∀ y ∈ Bᶜ, neumannNormalOp K 1 α B u y = g y := by
    intro y hy
    refine (neumannNormalOp_ball_eq_iff hu_int hy).mpr ?_
    have hint_eq : ∫ z in B, u z ∂μ₁ = (Nat.card 𝓀[K] : ℝ) ^ N * h := by
      rw [← hu_mean, zpow_mul_neg_zpow_mul (K := K) N]
    dsimp only [u]; rw [strongInhomogeneousSol_of_notMem hy, hint_eq]
    field_simp [hc_pos.ne', hqN_ne]; ring
  have hred := (section7_2_interior_reduction hα0 hg_int hu_loc hu_neumann).2
  refine isStrongNeumannSol_iff.mpr ⟨fun x hx ↦ ?_, hu_neumann⟩
  rw [hred x hx, hu_mean]
  let c₀ : ℝ := (ballEigenvalue K α N)⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁
  have hpde := regional_add_eigen_of_eqOn_kochubeiResolvent hχ hα hf_loc (c := h - c₀) (u := u)
    (fun y hy ↦ by
      dsimp only [u]; rw [Set.indicator_of_mem hy, strongInhomogeneousSol_of_mem hy,
        kochubeiResolvent_def]; dsimp only [c₀]; ring) hx
  have hlam_c₀ : ballEigenvalue K α N * c₀ = (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁ := by
    dsimp only [c₀]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
  have hcompat' : (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁ +
      (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ y in Bᶜ, g y ∂μ₁ = 0 := by
    rw [← mul_add, hcompat, mul_zero]
  linear_combination hpde - hlam_c₀ - hcompat'

/-- **Necessity of the compatibility condition (Section 7.2):** every strong Neumann solution
locally constant on $B_N(K^1)$ with $g \in L^1(B_N(K^1)^c)$ ($\alpha > 0$) satisfies
$f \in L^1(B_N(K^1))$ and $\int_{B_N} f + \int_{B_N^c} g = 0$. -/
theorem section7_2_compatibility_of_isStrongNeumannSol {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g u : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    (hg_int : IntegrableOn g (localClosedBall K 1 N)ᶜ (localVecAddHaar K 1))
    (hsol : IsStrongNeumannSol K 1 α (localClosedBall K 1 N) f g u) :
    IntegrableOn f (localClosedBall K 1 N) (localVecAddHaar K 1) ∧
      (∫ x in localClosedBall K 1 N, f x ∂(localVecAddHaar K 1)) +
        (∫ y in (localClosedBall K 1 N)ᶜ, g y ∂(localVecAddHaar K 1)) = 0 := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  have hu_int := integrableOn_of_isLocallyConstant_indicator hu_loc
  let h : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ z in B, u z ∂μ₁
  have hred := (section7_2_interior_reduction hα hg_int hu_loc
    ((isStrongNeumannSol_iff.mp hsol).2)).2
  let φ : (Fin 1 → K) → ℝ := B.indicator fun x ↦ u x - h
  have hφ_loc : IsLocallyConstant φ := isLocallyConstant_indicator_sub_const h hu_loc
  have hφ_supp : EqOn φ 0 Bᶜ := fun y hy ↦ Set.indicator_of_notMem hy _
  have hφ_int : IntegrableOn φ B μ₁ :=
    hφ_loc.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall 1 N)
  have hreg_int := integrableOn_regionalVladimirovOp_ball hα N hφ_loc hφ_supp
  let cg : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ y in Bᶜ, g y ∂μ₁
  have hf_eq : EqOn (fun x ↦ regionalVladimirovOp K α N φ x + ballEigenvalue K α N * φ x - cg)
      f B := fun x hx ↦ by
    have hx_sol := (isStrongNeumannSol_iff.mp hsol).1 x hx
    have hreg := regionalVladimirovOp_sub_const_on_ball (α := α) (u := u) h hx
    dsimp only [φ, cg] at hreg ⊢
    rw [Set.indicator_of_mem hx, hreg, ← hx_sol, hred x hx]; ring
  have hcg_int : IntegrableOn (fun _ : Fin 1 → K ↦ cg) B μ₁ :=
    integrableOn_const (hs := (isCompact_localClosedBall 1 N).measure_lt_top.ne)
  have hf_int : IntegrableOn f B μ₁ :=
    ((hreg_int.add (hφ_int.const_mul _)).sub hcg_int).congr_fun hf_eq hB_meas
  refine ⟨hf_int, ?_⟩
  have hsub_int : ∫ x in B, (regionalVladimirovOp K α N φ x +
      ballEigenvalue K α N * φ x - cg) ∂μ₁ =
      ∫ x in B, (regionalVladimirovOp K α N φ x + ballEigenvalue K α N * φ x) ∂μ₁ -
        ∫ _ in B, cg ∂μ₁ :=
    integral_sub (hreg_int.add (hφ_int.const_mul _)) hcg_int
  rw [← setIntegral_congr_fun hB_meas hf_eq, hsub_int,
    integral_add hreg_int (hφ_int.const_mul _),
    setIntegral_regionalVladimirovOp_eq_zero hα N hφ_loc hφ_supp, zero_add,
    integral_const_mul, setIntegral_indicator_sub_const_eq_zero hu_int, mul_zero, zero_sub,
    setIntegral_const, measureReal_localVecAddHaar_localClosedBall, smul_eq_mul, Int.ofNat_one,
    one_mul]
  linarith [zpow_mul_neg_zpow_mul (K := K) N (∫ y in Bᶜ, g y ∂μ₁)]

/-- **Uniqueness of strong inhomogeneous solutions (Section 7.2):** if $\alpha > 1$, $u$ is
locally constant on $B_N(K^1)$, $g \in L^1(B_N(K^1)^c)$, and
`IsStrongNeumannSol K 1 α B_N f g u`, then
$u = \mathrm{strongInhomogeneousSol}\, K\, \chi\, \alpha\, N\, h\, f\, g$ where
$h = q^{-N} \int_{B_N} u$. -/
theorem section7_2_inhomogeneous_strong_unique {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) {N : ℤ} {f g u : (Fin 1 → K) → ℝ}
    (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    (hg_int : IntegrableOn g (localClosedBall K 1 N)ᶜ (localVecAddHaar K 1))
    (hsol : IsStrongNeumannSol K 1 α (localClosedBall K 1 N) f g u) :
    u = strongInhomogeneousSol K χ α N
      ((Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) f g := by
  set B := localClosedBall K 1 N; set μ₁ := localVecAddHaar K 1
  set h : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ z in B, u z ∂μ₁
  have hα0 : 0 < α := by linarith
  have hu_int := integrableOn_of_isLocallyConstant_indicator hu_loc
  have hq_pos := card_res_pos_ss (K := K); have hc_pos := vladimirovConst_pos K 1 hα0
  have hqN_ne : (Nat.card 𝓀[K] : ℝ) ^ N ≠ 0 := (zpow_pos hq_pos N).ne'
  obtain ⟨hf_int, hcompat⟩ :=
    section7_2_compatibility_of_isStrongNeumannSol hα0 hu_loc hg_int hsol
  have hred := (section7_2_interior_reduction hα0 hg_int hu_loc
    ((isStrongNeumannSol_iff.mp hsol).2)).2
  let φ : (Fin 1 → K) → ℝ := B.indicator fun x ↦ u x - h
  have hφ_loc : IsLocallyConstant φ := isLocallyConstant_indicator_sub_const h hu_loc
  have hφ_supp : EqOn φ 0 Bᶜ := fun y hy ↦ Set.indicator_of_notMem hy _
  have hφ_pde : EqOn (fun y ↦ regionalVladimirovOp K α N φ y + ballEigenvalue K α N * φ y)
      (fun y ↦ f y - (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁) B := by
    intro y hy
    have hy_sol := (isStrongNeumannSol_iff.mp hsol).1 y hy
    have hreg := regionalVladimirovOp_sub_const_on_ball (α := α) (u := u) h hy
    have hcompat' : (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, f ξ ∂μ₁ +
        (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ z in Bᶜ, g z ∂μ₁ = 0 := by
      rw [← mul_add, hcompat, mul_zero]
    dsimp only [φ] at hreg ⊢
    rw [Set.indicator_of_mem hy, hreg, ← hy_sol, hred y hy]; linarith
  ext x; by_cases hx : x ∈ B
  · have hker := kochubeiKernel_conv_of_pde hχ hα hφ_loc hφ_supp hf_int hφ_pde hx
    have hφx : φ x = u x - h := Set.indicator_of_mem hx _
    rw [strongInhomogeneousSol_of_mem hx, ← hker, hφx]; ring
  · have hy_rel := (neumannNormalOp_ball_eq_iff hu_int hx).mp
      ((isStrongNeumannSol_iff.mp hsol).2 x hx)
    rw [strongInhomogeneousSol_of_notMem hx]
    field_simp [hc_pos.ne', hqN_ne]
    rw [(zpow_mul_neg_zpow_mul (K := K) N (∫ z in B, u z ∂μ₁)).symm] at hy_rel
    linear_combination hy_rel

/-- **Uniqueness of strong homogeneous solutions:** if $\alpha > 1$, $u$ is
locally constant on $B_N(K^1)$, and `IsStrongNeumannSol K 1 α B_N f 0 u`, then
$u = \mathrm{strongHomogeneousSol}\, K\, \chi\, \alpha\, N\, h\, f$ where
$h = q^{-N} \int_{B_N} u$. -/
theorem theorem_T2_strong_unique {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) {N : ℤ} {f u : (Fin 1 → K) → ℝ}
    (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    (hsol : IsStrongNeumannSol K 1 α (localClosedBall K 1 N) f 0 u) :
    u = strongHomogeneousSol K χ α N
      ((Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1)) f := by
  have huniq := section7_2_inhomogeneous_strong_unique hχ hα hu_loc
    (integrableOn_zero : IntegrableOn (0 : (Fin 1 → K) → ℝ)
      (localClosedBall K 1 N)ᶜ (localVecAddHaar K 1)) hsol
  change u = strongInhomogeneousSol K χ α N _ f 0 at huniq
  rwa [strongInhomogeneousSol_zero_right] at huniq

end Section72

/-! ### Section 7.3: Multidimensional Reduction via Unramified Degree-$n$ Extension -/

section Section73

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

private lemma finrank_eq_of_basis_ss {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    Module.finrank K L = n :=
  ((finrank_integerRing K L).symm.trans (Module.finrank_eq_card_basis B)).trans
    (Fintype.card_fin n)

private lemma one_le_of_basis_ss {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : 1 ≤ n := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  rw [← finrank_eq_of_basis_ss B]
  exact Module.finrank_pos

variable [IsUnramified K L]

private lemma unramified_kernel_rpow_eq_ss {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (α : ℝ) (x y : Fin n → K) :
    ((normalizedAbsoluteValue L
        (unramifiedIntegralBasisLinearEquiv B x - unramifiedIntegralBasisLinearEquiv B y) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ)) =
      (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) := by
  have hn1 : 1 ≤ n := one_le_of_basis_ss B
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← map_sub, normalizedAbsoluteValue_unramifiedIntegralBasisLinearEquiv B (x - y),
    ← Real.rpow_natCast, ← Real.rpow_mul (localSupNorm_nonneg (x - y))]
  congr 1; field_simp [hn_ne]

variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]

/-- **Multidimensional Vladimirov--Taibleson intertwining `\eqref{7-8}`:** via an integral basis
$\Phi_B : K^n \xrightarrow{\sim} L$ of an unramified extension $L/K$ of degree $n$,
$$(D_K^{\alpha, n}(u \circ \Phi_B))(x) = (D_L^{\alpha / n, 1} u)(\Phi_B(x)).$$ -/
theorem section7_3_vladimirovOp_eq {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (α : ℝ) (u : L → ℝ) (x : Fin n → K) :
    vladimirovOp K n α (u ∘ unramifiedIntegralBasisLinearEquiv B) x =
      vladimirovOp L 1 (α / (n : ℝ)) (fun z : Fin 1 → L ↦ u (z 0))
        (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) :=
  vladimirovOp_comp_unramifiedIntegralBasisLinearEquiv B α u x

/-- **Multidimensional Neumann normal operator intertwining (Section 7.3):** via $\Phi_B$,
$$(\mathcal{N}_{\alpha, K, B_N(K^n)} (u \circ \Phi_B))(x) =
  (\mathcal{N}_{\alpha / n, L, B_N(L^1)} u)(\Phi_B(x)).$$ -/
theorem section7_3_neumannNormalOp_eq {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (α : ℝ) (N : ℤ) (u : L → ℝ) (x : Fin n → K) :
    neumannNormalOp K n α (localClosedBall K n N)
        (u ∘ unramifiedIntegralBasisLinearEquiv B) x =
      neumannNormalOp L 1 (α / (n : ℝ)) (localClosedBall L 1 N)
        (fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) := by
  let e : (Fin n → K) ≃ᵐ L := (unramifiedIntegralBasisHomeomorph B).toMeasurableEquiv
  let e₁ : (Fin 1 → L) ≃ᵐ L := MeasurableEquiv.funUnique (Fin 1) L
  have he_mp : MeasurePreserving e (localVecAddHaar K n) (localAddHaar L) :=
    measurePreserving_unramifiedIntegralBasisHomeomorph B
  let g : L → ℝ := fun z ↦ (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
    (normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ) ^
      ((1 : ℝ) + α / (n : ℝ))
  have hpre : e ⁻¹' (valuationBall L (-N) : Set L) = localClosedBall K n N :=
    unramifiedIntegralBasisLinearEquiv_preimage_valuationBall B N
  have hpre₁ : e₁ ⁻¹' (valuationBall L (-N) : Set L) = localClosedBall L 1 N :=
    (localClosedBall_fin_one_eq N).symm
  have hcongr_K : EqOn (fun y : Fin n → K ↦
      ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
        (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
        (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (fun y ↦ g (e y))
      (localClosedBall K n N) := fun y _ ↦ by
    dsimp only [Function.comp_apply, g, e]
    rw [Homeomorph.toMeasurableEquiv_coe, unramifiedIntegralBasisHomeomorph_apply,
      unramified_kernel_rpow_eq_ss B α x y]
  have hcongr_L : EqOn (fun w : Fin 1 → L ↦
      ((fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) -
        (fun z : Fin 1 → L ↦ u (z 0)) w) /
        (localSupNorm L 1 ((fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) - w)) ^
          (((1 : ℕ) : ℝ) + α / (n : ℝ))) (fun w ↦ g (e₁ w))
      (localClosedBall L 1 N) := fun w _ ↦ by
    dsimp only [g, e₁]
    rw [localSupNorm_fin_one, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero,
      Pi.sub_apply, Nat.cast_one]
  rw [neumannNormalOp_def, neumannNormalOp_def,
    setIntegral_congr_fun (measurableSet_localClosedBall n N) hcongr_K,
    setIntegral_congr_fun (measurableSet_localClosedBall 1 N) hcongr_L,
    ← hpre, ← hpre₁,
    he_mp.setIntegral_preimage_emb e.measurableEmbedding g _,
    (measurePreserving_funUnique_localVecAddHaar (K := L)).setIntegral_preimage_emb
      e₁.measurableEmbedding g _,
    vladimirovConst_one_div_eq_of_isUnramified (finrank_eq_of_basis_ss B) α]

/-- **Equivalence of multidimensional and 1D strong Neumann problems:** $u \circ \Phi_B$ is a
strong Neumann solution of order $\alpha$ on $B_N(K^n)$ with data
$(f \circ \Phi_B, g \circ \Phi_B)$ iff $u$ is a strong Neumann solution of order $\alpha / n$
on $B_N(L^1)$. -/
theorem section7_3_isStrongNeumannSol_iff {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (α : ℝ) (N : ℤ) (f g u : L → ℝ) :
    IsStrongNeumannSol K n α (localClosedBall K n N)
        (f ∘ unramifiedIntegralBasisLinearEquiv B)
        (g ∘ unramifiedIntegralBasisLinearEquiv B)
        (u ∘ unramifiedIntegralBasisLinearEquiv B) ↔
      IsStrongNeumannSol L 1 (α / (n : ℝ)) (localClosedBall L 1 N)
        (fun z : Fin 1 → L ↦ f (z 0)) (fun z : Fin 1 → L ↦ g (z 0))
        (fun z : Fin 1 → L ↦ u (z 0)) := by
  let Φ := unramifiedIntegralBasisLinearEquiv B
  have hmem (x : Fin n → K) : x ∈ localClosedBall K n N ↔
      (fun _ : Fin 1 ↦ Φ x) ∈ localClosedBall L 1 N := by
    rw [mem_localClosedBall_fin_one_iff,
      ← unramifiedIntegralBasisLinearEquiv_preimage_valuationBall B N, Set.mem_preimage]
  rw [isStrongNeumannSol_iff, isStrongNeumannSol_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩⟩
  · obtain ⟨x, hxΦ⟩ := Φ.surjective (z 0)
    have hz_eq : z = fun _ ↦ Φ x := funext fun i ↦ by fin_cases i; exact hxΦ.symm
    rw [hz_eq, ← section7_3_vladimirovOp_eq B α u x]
    exact h1 x ((hmem x).mpr (hz_eq ▸ hz))
  · obtain ⟨x, hxΦ⟩ := Φ.surjective (z 0)
    have hz_eq : z = fun _ ↦ Φ x := funext fun i ↦ by fin_cases i; exact hxΦ.symm
    rw [hz_eq, ← section7_3_neumannNormalOp_eq B α N u x]
    exact h2 x (mt (hmem x).mp (hz_eq ▸ hz))
  · rw [section7_3_vladimirovOp_eq B α u x]
    exact h1 (fun _ ↦ Φ x) ((hmem x).mp hx)
  · rw [section7_3_neumannNormalOp_eq B α N u x]
    exact h2 (fun _ ↦ Φ x) (mt (hmem x).mpr hx)

/-- **Multidimensional strong solution existence via unramified reduction (Section 7.3):**
for an unramified extension $L/K$ of degree $n$, $\alpha > n$, $f$ locally constant on $B_N(K^n)$,
$g \in L^1(B_N(K^n)^c)$ with $\int_{B_N} f + \int_{B_N^c} g = 0$, and any prescribed ball average
$h \in \mathbb{R}$, there exists a pointwise strong solution $u : K^n \to \mathbb{R}$ of the
$n$-dimensional Neumann problem with $q^{-n N} \int_{B_N(K^n)} u = h$. -/
theorem section7_3_multidim_strong_exists {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    {α : ℝ} (hα : (n : ℝ) < α) (N : ℤ) (h : ℝ) {f g : (Fin n → K) → ℝ}
    (hf_loc : IsLocallyConstant ((localClosedBall K n N).indicator f))
    (hg_int : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (hcompat : (∫ x in localClosedBall K n N, f x ∂(localVecAddHaar K n)) +
      (∫ y in (localClosedBall K n N)ᶜ, g y ∂(localVecAddHaar K n)) = 0) :
    ∃ u : (Fin n → K) → ℝ,
      IsStrongNeumannSol K n α (localClosedBall K n N) f g u ∧
        (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * N) *
          ∫ x in localClosedBall K n N, u x ∂(localVecAddHaar K n) = h := by
  obtain ⟨χ, hχ⟩ := exists_isRankZeroAddChar L
  have hn1 : 1 ≤ n := one_le_of_basis_ss B
  have hαn : 1 < α / (n : ℝ) := (one_lt_div (by exact_mod_cast hn1 : (0 : ℝ) < n)).mpr hα
  let Φ := unramifiedIntegralBasisLinearEquiv B
  let Φ_h := unramifiedIntegralBasisHomeomorph B
  let e : (Fin n → K) ≃ᵐ L := Φ_h.toMeasurableEquiv
  let fL : L → ℝ := f ∘ Φ.symm; let gL : L → ℝ := g ∘ Φ.symm
  let f₁ : (Fin 1 → L) → ℝ := fun z ↦ fL (z 0)
  let g₁ : (Fin 1 → L) → ℝ := fun z ↦ gL (z 0)
  let ψ : (Fin 1 → L) ≃ᵐ (Fin n → K) := (MeasurableEquiv.funUnique (Fin 1) L).trans e.symm
  have he_mp := measurePreserving_unramifiedIntegralBasisHomeomorph B
  have hψ_mp : MeasurePreserving ψ (localVecAddHaar L 1) (localVecAddHaar K n) :=
    (he_mp.symm e).comp (measurePreserving_funUnique_localVecAddHaar (K := L))
  have hψ_pre : ψ ⁻¹' localClosedBall K n N = localClosedBall L 1 N := by
    ext z
    simp only [mem_preimage, ψ, MeasurableEquiv.trans_apply, MeasurableEquiv.funUnique_apply,
      Fin.default_eq_zero, e, Φ_h, Homeomorph.toMeasurableEquiv_symm_coe,
      coe_unramifiedIntegralBasisHomeomorph_symm]
    rw [mem_localClosedBall_fin_one_iff,
      ← unramifiedIntegralBasisLinearEquiv_preimage_valuationBall B N,
      mem_preimage, LinearEquiv.apply_symm_apply]
  have hψ_pre_c : ψ ⁻¹' (localClosedBall K n N)ᶜ = (localClosedBall L 1 N)ᶜ := by
    rw [Set.preimage_compl, hψ_pre]
  have hf₁_loc : IsLocallyConstant ((localClosedBall L 1 N).indicator f₁) := by
    have hcomp : (localClosedBall L 1 N).indicator f₁ =
        ((localClosedBall K n N).indicator f) ∘ fun z : Fin 1 → L ↦ Φ_h.symm (z 0) := by
      ext z; dsimp only [Function.comp_apply, f₁, fL]
      have hmem : z ∈ localClosedBall L 1 N ↔ Φ_h.symm (z 0) ∈ localClosedBall K n N := by
        rw [← hψ_pre]; rfl
      by_cases hz : z ∈ localClosedBall L 1 N
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz)]; rfl
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mpr hz)]
    rw [hcomp]
    exact hf_loc.comp_continuous (Φ_h.symm.continuous.comp (continuous_apply 0))
  have hf₁_int : IntegrableOn f₁ (localClosedBall L 1 N) (localVecAddHaar L 1) :=
    (hf₁_loc.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall 1 N)).congr_fun
      (fun _ hx ↦ Set.indicator_of_mem hx f₁) (measurableSet_localClosedBall 1 N)
  have hg₁_int : IntegrableOn g₁ (localClosedBall L 1 N)ᶜ (localVecAddHaar L 1) := by
    rw [← hψ_pre_c]
    exact (hψ_mp.integrableOn_comp_preimage ψ.measurableEmbedding).mpr hg_int
  have hcompat₁ : (∫ z in localClosedBall L 1 N, f₁ z ∂(localVecAddHaar L 1)) +
      (∫ z in (localClosedBall L 1 N)ᶜ, g₁ z ∂(localVecAddHaar L 1)) = 0 := by
    have hf_eq : ∫ z in localClosedBall L 1 N, f₁ z ∂(localVecAddHaar L 1) =
        ∫ x in localClosedBall K n N, f x ∂(localVecAddHaar K n) := by
      rw [← hψ_pre]
      exact hψ_mp.setIntegral_preimage_emb ψ.measurableEmbedding f (localClosedBall K n N)
    have hg_eq : ∫ z in (localClosedBall L 1 N)ᶜ, g₁ z ∂(localVecAddHaar L 1) =
        ∫ y in (localClosedBall K n N)ᶜ, g y ∂(localVecAddHaar K n) := by
      rw [← hψ_pre_c]
      exact hψ_mp.setIntegral_preimage_emb ψ.measurableEmbedding g (localClosedBall K n N)ᶜ
    rw [hf_eq, hg_eq, hcompat]
  let u₁ := strongInhomogeneousSol L χ (α / (n : ℝ)) N h f₁ g₁
  have hsol₁ := section7_2_inhomogeneous_strong hχ hαn N h hf₁_loc hg₁_int hcompat₁
  let uL : L → ℝ := fun w ↦ u₁ (fun _ ↦ w)
  refine ⟨uL ∘ Φ, ?_, ?_⟩
  · have hsol_rw : IsStrongNeumannSol K n α (localClosedBall K n N)
        (fL ∘ Φ) (gL ∘ Φ) (uL ∘ Φ) := by
      rw [section7_3_isStrongNeumannSol_iff B α N fL gL uL]
      simpa [f₁, g₁, uL, show ∀ z : Fin 1 → L, (fun _ : Fin 1 ↦ z 0) = z from
        fun z ↦ funext fun i ↦ by fin_cases i; rfl] using hsol₁
    have hcomp_f : fL ∘ Φ = f := by
      ext x; dsimp only [Function.comp_apply, fL]; exact congrArg f (Φ.symm_apply_apply x)
    have hcomp_g : gL ∘ Φ = g := by
      ext x; dsimp only [Function.comp_apply, gL]; exact congrArg g (Φ.symm_apply_apply x)
    rwa [hcomp_f, hcomp_g] at hsol_rw
  · have hu_int : ∫ x in localClosedBall K n N, (uL ∘ Φ) x ∂(localVecAddHaar K n) =
        ∫ z in localClosedBall L 1 N, u₁ z ∂(localVecAddHaar L 1) := by
      rw [← hψ_mp.setIntegral_preimage_emb ψ.measurableEmbedding (uL ∘ Φ)
        (localClosedBall K n N), hψ_pre]
      refine setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun z _ ↦ ?_
      have hψz : Φ (ψ z) = z 0 := by
        simp only [ψ, MeasurableEquiv.trans_apply, MeasurableEquiv.funUnique_apply,
          Fin.default_eq_zero, e, Φ_h, Homeomorph.toMeasurableEquiv_symm_coe,
          coe_unramifiedIntegralBasisHomeomorph_symm, Φ]
        exact (unramifiedIntegralBasisLinearEquiv B).apply_symm_apply (z 0)
      change u₁ (fun _ ↦ Φ (ψ z)) = u₁ z
      rw [hψz]; congr 1; ext i; fin_cases i; rfl
    have hqL : (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * N) = (Nat.card 𝓀[L] : ℝ) ^ (-N) := by
      rw [natCard_residueField_eq_pow_of_isUnramified (K := K) (L := L) (finrank_eq_of_basis_ss B),
        Nat.cast_pow, ← zpow_natCast, ← zpow_mul]; ring_nf
    rw [hu_int, hqL]
    exact average_strongInhomogeneousSol hχ hαn N h g₁ hf₁_int

end Section73

/-! ### Section 7 Errata Counterexamples -/

section Section7Errata

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **Erratum 1 (counterexample to `\eqref{7-7}`):** over every local field $K$, taking
$n = 1$, $N = 0$, $\alpha = 2$, rank-zero $\chi$, $x_0 \in K$ with $\lvert x_0 \rvert_K = q$ and
$\chi(x_0) \ne 1$, $f(x) = \mathbf{1}_{B_0}(x) \mathrm{Re}\,\chi(x_0 \cdot x(0))$, and
$u(x) = (q^2 + \lambda_0)^{-1} f(x)$, the function $u$ is an exact solution of the literal
Fredholm equation `\eqref{7-7}` and satisfies `\eqref{7-5}`, yet
$D^{2, 1} u(0) = q^2 / (q^2 + \lambda_0) \ne 1 = f(0)$, so $u$ is not a strong solution of
`\eqref{7-1}`--`\eqref{7-2}`. -/
theorem errata_section7_eq77_counterexample {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) :
    ∃ f u : (Fin 1 → K) → ℝ,
      IsLocallyConstant f ∧
      IntegrableOn f (localClosedBall K 1 0) (localVecAddHaar K 1) ∧
      (∫ x in localClosedBall K 1 0, f x ∂(localVecAddHaar K 1) = 0) ∧
      f 0 = 1 ∧
      (∀ x ∈ localClosedBall K 1 0,
        u x + ballEigenvalue K 2 0 * ∫ ξ in localClosedBall K 1 0,
          kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * u ξ
          ∂(localVecAddHaar K 1) =
        ∫ ξ in localClosedBall K 1 0,
          kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * f ξ
          ∂(localVecAddHaar K 1)) ∧
      (∀ y ∈ (localClosedBall K 1 0)ᶜ,
        u y = (Nat.card 𝓀[K] : ℝ) ^ (-(0 : ℤ)) *
          ∫ z in localClosedBall K 1 0, u z ∂(localVecAddHaar K 1) ∧ u y = 0) ∧
      vladimirovOp K 1 2 u 0 =
        (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) /
          ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) + ballEigenvalue K 2 0) ∧
      vladimirovOp K 1 2 u 0 ≠ f 0 ∧
      ¬ IsStrongNeumannSol K 1 2 (localClosedBall K 1 0) f 0 u := by
  set B₀ := localClosedBall K 1 0; set μ₁ := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 0
  have hq1 := card_res_gt_one_ss (K := K); have hq0 := card_res_pos_ss (K := K)
  have hlam_pos := ballEigenvalue_pos (K := K) (by norm_num : (0 : ℝ) < 2) 0
  obtain ⟨x₀, hx₀_abs, _⟩ := hχ.2.2
  let f : (Fin 1 → K) → ℝ := B₀.indicator fun x ↦ (χ (x₀ * x 0)).re
  let u : (Fin 1 → K) → ℝ := ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) + ballEigenvalue K 2 0)⁻¹ • f
  have hχ_lc : IsLocallyConstant (fun x : Fin 1 → K ↦ χ (x₀ * x 0)) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro w₀
    filter_upwards [((isOpen_localClosedBall (K := K) 1 (-1)).vadd w₀).mem_nhds
      ⟨0, zero_mem_localClosedBall 1 (-1), by simp [vadd_eq_add]⟩] with w ⟨z, hz, hw⟩
    change w₀ + z = w at hw; subst hw; rw [Pi.add_apply, mul_add, AddChar.map_add_eq_mul]
    have hz_triv : χ (x₀ * z 0) = 1 := hχ.2.1 _ (by
      rw [SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one]
      have hz_le : (normalizedAbsoluteValue K (z 0) : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-1 : ℤ) := by
        simpa [localSupNorm_fin_one] using mem_localClosedBall_iff.mp hz
      have hle : (normalizedAbsoluteValue K (x₀ * z 0) : ℝ) ≤ 1 := by
        rw [map_mul, NNRat.cast_mul, hx₀_abs]
        exact (mul_le_mul_of_nonneg_left hz_le hq0.le).trans_eq
          (by rw [zpow_neg_one]; exact mul_inv_cancel₀ hq0.ne')
      exact_mod_cast hle)
    rw [hz_triv, mul_one]
  have hf_loc : IsLocallyConstant f :=
    isLocallyConstant_indicator_of_isLocallyConstant_ss 0 (hχ_lc.comp Complex.re)
  have hf_supp : EqOn f 0 B₀ᶜ := fun y hy ↦ Set.indicator_of_notMem hy _
  have hf_int : IntegrableOn f B₀ μ₁ :=
    hf_loc.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall 1 0)
  let η₁ : Fin 1 → K := fun _ ↦ x₀
  have hη₁ : (Nat.card 𝓀[K] : ℝ) ^ (-(0 : ℤ)) < localSupNorm K 1 η₁ := by
    rw [localSupNorm_fin_one, hx₀_abs, neg_zero, zpow_zero]; exact hq1
  have hf_mean : ∫ x in B₀, f x ∂μ₁ = 0 := by
    have hC_int : IntegrableOn (fun x : Fin 1 → K ↦ χ (localDotProduct x η₁)) B₀ μ₁ :=
      (hχ.1.1.comp (continuous_localDotProduct_left η₁)).continuousOn.integrableOn_compact
        (isCompact_localClosedBall 1 0)
    have hC_zero := setIntegral_localClosedBall_addChar_of_gt hχ hη₁
    have hre_eq : EqOn f (fun x ↦ Complex.reCLM (χ (localDotProduct x η₁))) B₀ := fun x hx ↦ by
      dsimp only [f]; rw [Set.indicator_of_mem hx, Complex.reCLM_apply, localDotProduct_fin_one,
        mul_comm x₀ (x 0)]
    rw [setIntegral_congr_fun hB_meas hre_eq, Complex.reCLM.integral_comp_comm hC_int, hC_zero,
      map_zero]
  have hf0 : f 0 = 1 := by
    dsimp only [f]; rw [Set.indicator_of_mem (zero_mem_localClosedBall 1 0)]; simp
  have hDf : ∀ x ∈ B₀, vladimirovOp K 1 2 f x = (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) * f x := by
    intro x hx
    let fC : (Fin 1 → K) → ℂ := B₀.indicator fun y ↦ χ (localDotProduct y η₁)
    have hDC := vladimirovOpComplex_indicator_mul_addChar hχ (by norm_num : (0 : ℝ) < 2) 0 hη₁ hx
    have hχ_dot_lc : IsLocallyConstant (fun y : Fin 1 → K ↦ χ (localDotProduct y η₁)) := by
      have h_eq : (fun y : Fin 1 → K ↦ χ (localDotProduct y η₁)) =
          (fun w : Fin 1 → K ↦ χ (x₀ * w 0)) := by
        ext y; simp only [η₁, localDotProduct_fin_one, mul_comm]
      rw [h_eq]; exact hχ_lc
    have hC_int : Integrable (fun y : Fin 1 → K ↦
        (fC x - fC y) / (((localSupNorm K 1 (x - y)) ^ (((1 : ℕ) : ℝ) + 2) : ℝ) : ℂ)) μ₁ := by
      refine integrable_vladimirovIntegrandComplex_of_isLocallyConstant_bounded
        (by norm_num : (0 : ℝ) < 2)
        (isLocallyConstant_indicator_of_isLocallyConstant_ss 0 hχ_dot_lc) ⟨1, fun y ↦ ?_⟩ x
      by_cases hy : y ∈ B₀
      · rw [Set.indicator_of_mem hy]; exact (hχ.1.2.1 _).le
      · rw [Set.indicator_of_notMem hy, norm_zero]; norm_num
    have hre_Df : Complex.reCLM (vladimirovOpComplex K 1 2 fC x) = vladimirovOp K 1 2 f x := by
      rw [vladimirovOpComplex_def, vladimirovOp_def, Complex.reCLM_apply, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hC_int]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hfC_re (w : Fin 1 → K) : (fC w).re = f w := by
        by_cases hw : w ∈ B₀
        · simp [fC, f, η₁, hw, localDotProduct_fin_one, mul_comm x₀]
        · simp [fC, f, hw]
      dsimp only
      rw [Complex.reCLM_apply, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
        hfC_re x, hfC_re y, div_eq_mul_inv]
    have hnorm_η : (localSupNorm K 1 η₁) ^ (2 : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) := by
      rw [localSupNorm_fin_one, hx₀_abs, Real.rpow_two]
    have hre_rhs : Complex.reCLM ((((localSupNorm K 1 η₁) ^ (2 : ℝ) : ℝ) : ℂ) *
        χ (localDotProduct x η₁)) = (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) * f x := by
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hnorm_η]
      dsimp only [f]; rw [Set.indicator_of_mem hx, localDotProduct_fin_one, mul_comm x₀]
    rw [← hre_Df, hDC, hre_rhs]
  have hRf : ∀ x ∈ B₀, ∫ ξ in B₀,
      kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * f ξ ∂μ₁ =
      ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ))⁻¹ * f x := by
    intro x hx
    have hinv := kochubeiResolvent_regionalVladimirovOp_add_eq hχ (by norm_num : (1 : ℝ) < 2)
      0 hlam_pos hf_loc hf_supp hx
    have hpde : EqOn (fun y ↦ regionalVladimirovOp K 2 0 f y + ballEigenvalue K 2 0 * f y)
        (fun y ↦ (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) * f y) B₀ := fun y hy ↦ by
      dsimp only
      rw [regionalVladimirovOp_add_eq_vladimirovOp_on_ball_ss (by norm_num : (0 : ℝ) < 2)
        hf_loc hf_supp hy, hDf y hy]
    have hker_eq : EqOn (fun ξ ↦ kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) *
        (regionalVladimirovOp K 2 0 f ξ + ballEigenvalue K 2 0 * f ξ))
        (fun ξ ↦ (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) *
          (kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * f ξ)) B₀ :=
      fun ξ hξ ↦ by
        dsimp only
        rw [show regionalVladimirovOp K 2 0 f ξ + ballEigenvalue K 2 0 * f ξ =
          (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) * f ξ from hpde hξ, mul_left_comm]
    have hR_eq : kochubeiResolvent K χ 2 0 (ballEigenvalue K 2 0)
        (fun y ↦ regionalVladimirovOp K 2 0 f y + ballEigenvalue K 2 0 * f y) x =
        ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ)) * ∫ ξ in B₀,
          kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * f ξ ∂μ₁ := by
      rw [kochubeiResolvent_def, setIntegral_congr_fun hB_meas hker_eq,
        setIntegral_congr_fun hB_meas hpde]
      simp_rw [integral_const_mul]; rw [hf_mean, mul_zero, mul_zero, add_zero]
    rw [hR_eq] at hinv
    exact (eq_inv_mul_iff_mul_eq₀ (pow_pos hq0 2).ne').mpr hinv
  have hu_mean : ∫ z in B₀, u z ∂μ₁ = 0 := by
    simp_rw [u, Pi.smul_apply, smul_eq_mul, integral_const_mul, hf_mean, mul_zero]
  have hq2_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) := pow_pos hq0 2
  have h77 : ∀ x ∈ B₀, u x + ballEigenvalue K 2 0 * ∫ ξ in B₀,
      kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * u ξ ∂μ₁ =
      ∫ ξ in B₀, kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * f ξ ∂μ₁ := by
    intro x hx
    have hRu : ∫ ξ in B₀, kochubeiKernel K χ 2 0 (ballEigenvalue K 2 0) (x 0 - ξ 0) * u ξ ∂μ₁ =
        ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) + ballEigenvalue K 2 0)⁻¹ *
          (((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ))⁻¹ * f x) := by
      simp_rw [u, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) + ballEigenvalue K 2 0)⁻¹]
      rw [integral_const_mul, hRf x hx]
    rw [hRu, hRf x hx]; dsimp only [u, Pi.smul_apply, smul_eq_mul]
    field_simp [hq2_pos.ne', (add_pos hq2_pos hlam_pos).ne']
  have h75 : ∀ y ∈ B₀ᶜ, u y = (Nat.card 𝓀[K] : ℝ) ^ (-(0 : ℤ)) * ∫ z in B₀, u z ∂μ₁ ∧
      u y = 0 := fun y hy ↦ by
    have huy : u y = 0 := by dsimp only [u]; rw [Pi.smul_apply, hf_supp hy]; simp
    rw [huy, hu_mean, mul_zero]; exact ⟨rfl, rfl⟩
  have hDu0 : vladimirovOp K 1 2 u 0 =
      (Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) /
        ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) + ballEigenvalue K 2 0) := by
    rw [show u = ((Nat.card 𝓀[K] : ℝ) ^ (2 : ℕ) + ballEigenvalue K 2 0)⁻¹ • f from rfl,
      vladimirovOp_smul, hDf 0 (zero_mem_localClosedBall 1 0), hf0, mul_one, inv_mul_eq_div]
  have hne : vladimirovOp K 1 2 u 0 ≠ f 0 := by
    rw [hDu0, hf0]
    exact (div_lt_one (add_pos hq2_pos hlam_pos) |>.mpr (lt_add_of_pos_right _ hlam_pos)).ne
  refine ⟨f, u, hf_loc, hf_int, hf_mean, hf0, h77, h75, hDu0, hne,
    fun hsol ↦ hne ((isStrongNeumannSol_iff.mp hsol).1 0 (zero_mem_localClosedBall 1 0))⟩

/-- **Erratum 2 (divergence of the Kochubei symbol reciprocal for $0 < \alpha \le 1$):**
for $0 < \alpha \le 1$, $N \in \mathbb{Z}$, and $\mu > 0$, the integrand
$\eta \mapsto (\lvert \eta \rvert_K^\alpha - \lambda_N + \mu)^{-1}$ is not integrable on
$\{\eta \in K \mid \lvert \eta \rvert_K \ge q^{-N + 1}\}$, demonstrating why Theorem `\label{T2}`
requires $\alpha > 1$ rather than $\alpha > 0$. -/
theorem errata_section7_alpha_le_one_diverges {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (N : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    ¬ IntegrableOn (fun η : K ↦
        ((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ)⁻¹)
      (valuationBall K N)ᶜ (localAddHaar K) := by
  intro hint; have hq1 := card_res_gt_one_ss (K := K)
  let e : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
  have hpre : e ⁻¹' (valuationBall K N)ᶜ = (localClosedBall K 1 (-N))ᶜ := by
    ext z; simp [e, localClosedBall_fin_one_eq]
  have hint1 : IntegrableOn (fun z : Fin 1 → K ↦
      ((normalizedAbsoluteValue K (e z) : ℝ) ^ α - ballEigenvalue K α N + μ)⁻¹)
      (localClosedBall K 1 (-N))ᶜ (localVecAddHaar K 1) := by
    rw [← hpre]; exact (measurePreserving_funUnique_localVecAddHaar.integrableOn_comp_preimage
      e.measurableEmbedding).mpr hint
  rw [compl_localClosedBall_eq_iUnion_localSphere 1 (-N)] at hint1
  have hsum := (hasSum_integral_iUnion
    (fun k : ℕ ↦ measurableSet_localSphere 1 (-N + 1 + (k : ℤ)))
    (fun _ _ hij ↦ pairwiseDisjoint_localSphere 1 (by omega)) hint1).summable
  let c : ℝ := (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℤ))) / (1 + μ)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr (zpow_lt_one_of_neg₀ hq1 (by omega))) (by linarith)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hc_pos))
  let k : ℕ := max k₀ (N - 1).toNat
  have hm_nonneg : 0 ≤ -N + 1 + (k : ℤ) := by
    have : (N - 1).toNat ≤ k := le_max_right _ _; omega
  set m : ℤ := -N + 1 + (k : ℤ)
  have hcongr : EqOn (fun z : Fin 1 → K ↦
      ((normalizedAbsoluteValue K (e z) : ℝ) ^ α - ballEigenvalue K α N + μ)⁻¹)
      (fun _ ↦ (((Nat.card 𝓀[K] : ℝ) ^ m) ^ α - ballEigenvalue K α N + μ)⁻¹)
      (localSphere K 1 m) := fun z hz ↦ by
    dsimp only [e]; rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero,
      ← localSupNorm_fin_one, mem_localSphere_iff.mp hz]
  have hint_k : ∫ z in localSphere K 1 m,
      ((normalizedAbsoluteValue K (e z) : ℝ) ^ α - ballEigenvalue K α N + μ)⁻¹
      ∂(localVecAddHaar K 1) =
      ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℤ))) * (Nat.card 𝓀[K] : ℝ) ^ m) /
        (((Nat.card 𝓀[K] : ℝ) ^ m) ^ α - ballEigenvalue K α N + μ) := by
    rw [setIntegral_congr_fun (measurableSet_localSphere 1 m) hcongr, setIntegral_const,
      measureReal_localVecAddHaar_localSphere, smul_eq_mul, Int.ofNat_one, one_mul,
      div_eq_mul_inv]
  have hqm_ge : 1 ≤ (Nat.card 𝓀[K] : ℝ) ^ m := one_le_zpow₀ hq1.le hm_nonneg
  have hqm_α : ((Nat.card 𝓀[K] : ℝ) ^ m) ^ α ≤ (Nat.card 𝓀[K] : ℝ) ^ m :=
    (Real.rpow_le_rpow_of_exponent_le hqm_ge hα_le).trans_eq (Real.rpow_one _)
  have hden_pos : 0 < ((Nat.card 𝓀[K] : ℝ) ^ m) ^ α - ballEigenvalue K α N + μ := by
    obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd (-m))
    have hnorm_ϖ : (normalizedAbsoluteValue K ((ϖ : Kˣ) : K) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ m := by
      rw [normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd, neg_neg,
        NNRat.cast_zpow, NNRat.cast_natCast]
    have hmem_compl : ((ϖ : Kˣ) : K) ∈ (valuationBall K N)ᶜ := by
      rw [compl_valuationBall_eq_setOf_le, Set.mem_ofPred_eq, hnorm_ϖ]
      exact (zpow_le_zpow_iff_right₀ hq1).mpr (by omega)
    have hpos := (kochubeiSymbol_pos hα_pos N hμ hmem_compl).2
    rwa [hnorm_ϖ] at hpos
  have hden_le : ((Nat.card 𝓀[K] : ℝ) ^ m) ^ α - ballEigenvalue K α N + μ ≤
      (1 + μ) * (Nat.card 𝓀[K] : ℝ) ^ m := by
    have hlam := ballEigenvalue_pos (K := K) hα_pos N
    nlinarith [mul_le_mul_of_nonneg_left hqm_ge hμ.le]
  have hge : c ≤ ∫ z in localSphere K 1 m,
      ((normalizedAbsoluteValue K (e z) : ℝ) ^ α - ballEigenvalue K α N + μ)⁻¹
      ∂(localVecAddHaar K 1) := by
    rw [hint_k, le_div_iff₀ hden_pos]
    calc c * (((Nat.card 𝓀[K] : ℝ) ^ m) ^ α - ballEigenvalue K α N + μ)
      _ ≤ c * ((1 + μ) * (Nat.card 𝓀[K] : ℝ) ^ m) := mul_le_mul_of_nonneg_left hden_le hc_pos.le
      _ = (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℤ))) * (Nat.card 𝓀[K] : ℝ) ^ m := by
          dsimp only [c]; field_simp [(by linarith : (1 : ℝ) + μ ≠ 0)]
  linarith [hk₀ k (le_max_left _ _)]

/-- **Erratum 3 (counterexample to the spurious $\lvert x \rvert_K^{1 + \alpha}$ factor in
Section 7.2, L691):** over every local field $K$, taking $n = 1$, $N = 0$, $\alpha = 1$, and
$u = \mathbf{1}_{B_0(K^1)}$ gives a genuine strong solution with
$g = \mathcal{N}_1 u \in L^1(B_0^c)$, $f = D^{1, 1} u$, and $h = q^0 \int_{B_0} u = 1$, yet at
$x = 0 \in B_0$ the literal L691 formula evaluates to
$2 \lambda_0 \ne \lambda_0 = \Delta^1_0 u(0) + \lambda_0 u(0)$. -/
theorem errata_section7_2_spurious_factor_counterexample :
    let B₀ := localClosedBall K 1 0
    let μ₁ := localVecAddHaar K 1
    let u : (Fin 1 → K) → ℝ := B₀.indicator fun _ ↦ (1 : ℝ)
    let g : (Fin 1 → K) → ℝ := neumannNormalOp K 1 1 B₀ u
    let f : (Fin 1 → K) → ℝ := vladimirovOp K 1 1 u
    let h : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-(0 : ℤ)) * ∫ z in B₀, u z ∂μ₁
    IsStrongNeumannSol K 1 1 B₀ f g u ∧ IntegrableOn g B₀ᶜ μ₁ ∧ h = 1 ∧
      (0 : Fin 1 → K) ∈ B₀ ∧
      regionalVladimirovOp K 1 0 u 0 + ballEigenvalue K 1 0 * u 0 = ballEigenvalue K 1 0 ∧
      ballEigenvalue K 1 0 * h +
        (Nat.card 𝓀[K] : ℝ) ^ (-(0 : ℤ)) * (∫ z in B₀ᶜ, g z ∂μ₁) *
          (normalizedAbsoluteValue K ((0 : Fin 1 → K) 0) : ℝ) ^ ((1 : ℝ) + 1) + f 0 =
        2 * ballEigenvalue K 1 0 ∧
      ballEigenvalue K 1 0 * h +
        (Nat.card 𝓀[K] : ℝ) ^ (-(0 : ℤ)) * (∫ z in B₀ᶜ, g z ∂μ₁) *
          (normalizedAbsoluteValue K ((0 : Fin 1 → K) 0) : ℝ) ^ ((1 : ℝ) + 1) + f 0 ≠
        regionalVladimirovOp K 1 0 u 0 + ballEigenvalue K 1 0 * u 0 := by
  intro B₀ μ₁ u g f h
  have hu_loc : IsLocallyConstant u :=
    isLocallyConstant_indicator_of_isLocallyConstant_ss 0 (IsLocallyConstant.const 1)
  have hu_bdd : ∃ C : ℝ, ∀ x : Fin 1 → K, |u x| ≤ C :=
    exists_bound_of_isLocallyConstant_supp_ss 0 hu_loc fun _ hx ↦ Set.indicator_of_notMem hx _
  have hg_int : IntegrableOn g B₀ᶜ μ₁ :=
    (integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp zero_lt_one hu_loc hu_bdd
      (fun _ _ ↦ rfl)).1
  have hh1 : h = 1 := by
    dsimp only [h, u]; rw [neg_zero, zpow_zero, one_mul,
      setIntegral_congr_fun (measurableSet_localClosedBall 1 0)
        (fun x hx ↦ Set.indicator_of_mem hx _ : EqOn (B₀.indicator fun _ ↦ (1 : ℝ)) _ B₀),
      setIntegral_const, measureReal_localVecAddHaar_localClosedBall]; simp
  have h0_mem : (0 : Fin 1 → K) ∈ B₀ := zero_mem_localClosedBall 1 0
  have hf_on_B : ∀ x ∈ B₀, f x = ballEigenvalue K 1 0 := fun x hx ↦ by
    dsimp only [f, u]
    rw [vladimirovOp_ball_eq_of_eqOn_compl_const zero_lt_one
      (by simpa only [Set.indicator_indicator, Set.inter_self] using hu_loc)
      (fun y hy ↦ Set.indicator_of_notMem hy _) hx,
      regionalVladimirovOp_indicator_localClosedBall 1 0 hx, Set.indicator_of_mem hx]; ring
  have hlhs : regionalVladimirovOp K 1 0 u 0 + ballEigenvalue K 1 0 * u 0 =
      ballEigenvalue K 1 0 := by
    dsimp only [u]; rw [regionalVladimirovOp_indicator_localClosedBall 1 0 h0_mem,
      Set.indicator_of_mem h0_mem, zero_add, mul_one]
  have hdiv := section4_divergence_identity (K := K) zero_lt_one 0 hu_loc hu_bdd
  have hg_int_eq : ∫ z in B₀ᶜ, g z ∂μ₁ = -ballEigenvalue K 1 0 := by
    have hB_int : ∫ x in B₀, f x ∂μ₁ = ballEigenvalue K 1 0 := by
      rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 0) hf_on_B, setIntegral_const,
        measureReal_localVecAddHaar_localClosedBall, smul_eq_mul, Int.ofNat_one, mul_zero,
        zpow_zero, one_mul]
    change ∫ x in B₀, f x ∂μ₁ = -∫ z in B₀ᶜ, g z ∂μ₁ at hdiv; linarith
  have h0_abs : (normalizedAbsoluteValue K ((0 : Fin 1 → K) 0) : ℝ) ^ ((1 : ℝ) + 1) = 0 := by
    simp [Real.zero_rpow (by norm_num : (1 : ℝ) + 1 ≠ 0)]
  have hrhs : ballEigenvalue K 1 0 * h +
      (Nat.card 𝓀[K] : ℝ) ^ (-(0 : ℤ)) * (∫ z in B₀ᶜ, g z ∂μ₁) *
        (normalizedAbsoluteValue K ((0 : Fin 1 → K) 0) : ℝ) ^ ((1 : ℝ) + 1) + f 0 =
      2 * ballEigenvalue K 1 0 := by
    rw [hh1, hg_int_eq, h0_abs, hf_on_B 0 h0_mem]; ring
  have hlam_pos := ballEigenvalue_pos (K := K) zero_lt_one 0
  refine ⟨isStrongNeumannSol_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    hg_int, hh1, h0_mem, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; linarith

end Section7Errata

end Papers.arxiv_2508_20548
