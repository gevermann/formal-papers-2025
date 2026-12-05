module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Joint numerical radius of
   Tuples: Extreme points, subdifferential set and Gateaux derivative", arXiv:2507.04700,
   https://arxiv.org/abs/2507.04700v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04700.Subdifferential

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Gâteaux Differentiability of the Joint Numerical Radius

Formalization of Section 4 (Theorem 4.1 and Corollary 4.2) of Arpita Mal,
*Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux derivative*
(`arXiv:2507.04700v1`, lines 468–521).

## Main declarations

* `Papers.arxiv_2507_04700.isGateauxDiffAt_iff_attainingSet_eq_orbit` (Theorem 4.1, equivalence):
  for `dim X < ∞` and `T ≠ 0`, `w_p(·)` is Gâteaux differentiable at `T` if and only if there
  exists `(x₀, x₀*) ∈ Π` with `x₀ ∈ E_X` and `x₀* ∈ E_{X*}` such that
  `M_{w_p(T)} = { (μ • x₀, star μ • x₀*) | ‖μ‖ = 1 }`.
* `Papers.arxiv_2507_04700.gateauxDeriv_eq_of_isGateauxDiffAt` (Theorem 4.1, derivative formula):
  in this case,
  `G(T, S) = w_p(T)^{-(p-1)} ∑_i Re(conj(x₀*(T_i x₀)) |x₀*(T_i x₀)|^{p-2} x₀*(S_i x₀))`.
* `Papers.arxiv_2507_04700.gateauxDeriv_hilbert_of_isGateauxDiffAt` (Corollary 4.2):
  specialization of the Gâteaux derivative formula to Hilbert spaces.
* `Papers.arxiv_2507_04700.isGateauxDiffAt_witness`: non-degenerate joint-hypothesis witness
  instantiating `isGateauxDiffAt_iff_attainingSet_eq_orbit` on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

Read against `subdiff.tex` (Section 4, lines 468–521):
* Lines 470–511: `isGateauxDiffAt_iff_attainingSet_eq_orbit`,
  `gateauxDeriv_eq_of_isGateauxDiffAt`.
* Lines 514–521: `gateauxDeriv_hilbert_of_isGateauxDiffAt`.
-/

namespace Papers.arxiv_2507_04700

public section

open scoped InnerProductSpace
open ContinuousLinearMap

section GateauxHelpers

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] {d : ℕ} {p : ℝ} [Fact (1 < p)]

private lemma isGateauxDiffAt_iff_supportingSet_subsingleton
    {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) :
    IsGateauxDiffAt 𝕜 T ↔ (supportingSet 𝕜 T).Subsingleton := by
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have h1 : IsGateauxDiffAt 𝕜 T ↔ (TauCeti.dualitySet 𝕜 T).Subsingleton := by
    rw [isGateauxDiffAt_def, NormedSpace.dualitySet_subsingleton_iff 𝕜,
      NormedSpace.dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hT_pos]
    refine forall_congr' fun S ↦ ?_
    rw [rightGateaux_def, leftGateaux_def]
    exact eq_comm
  rw [h1]
  have hmem : ∀ f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p),
      f ∈ supportingSet 𝕜 T ↔ ‖T‖ • f ∈ TauCeti.dualitySet 𝕜 T := by
    intro f
    rw [mem_supportingSet_iff, TauCeti.mem_dualitySet_iff, norm_smul,
      Real.norm_of_nonneg hT_pos.le]
    constructor
    · rintro ⟨hf1, hfT⟩
      refine ⟨?_, by rw [hf1, mul_one]⟩
      simp only [smul_apply, RCLike.real_smul_eq_coe_mul, hfT, sq]
    · rintro ⟨hfT, hf1⟩
      refine ⟨mul_left_cancel₀ hT_pos.ne' (hf1.trans (mul_one _).symm), ?_⟩
      simp only [smul_apply, RCLike.real_smul_eq_coe_mul] at hfT
      have hne : ((‖T‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hT_pos.ne'
      have hsq : (‖T‖ : 𝕜) ^ 2 = ((‖T‖ : ℝ) : 𝕜) * (‖T‖ : 𝕜) := sq _
      rw [hsq] at hfT
      exact mul_left_cancel₀ hne hfT
  constructor
  · intro hs f₁ hf₁ f₂ hf₂
    have heq := hs ((hmem f₁).mp hf₁) ((hmem f₂).mp hf₂)
    exact smul_right_injective _ hT_pos.ne' heq
  · intro hs g₁ hg₁ g₂ hg₂
    let f₁ : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) := ‖T‖⁻¹ • g₁
    let f₂ : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) := ‖T‖⁻¹ • g₂
    have hf₁_eq : ‖T‖ • f₁ = g₁ := smul_inv_smul₀ hT_pos.ne' g₁
    have hf₂_eq : ‖T‖ • f₂ = g₂ := smul_inv_smul₀ hT_pos.ne' g₂
    have hf₁ : f₁ ∈ supportingSet 𝕜 T := (hmem f₁).mpr (hf₁_eq ▸ hg₁)
    have hf₂ : f₂ ∈ supportingSet 𝕜 T := (hmem f₂).mpr (hf₂_eq ▸ hg₂)
    rw [← hf₁_eq, ← hf₂_eq, hs hf₁ hf₂]

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] in
private lemma smul_orbit_mem_piSet {x₀ : X} {xStar₀ : StrongDual 𝕜 X}
    (hxx₀ : (x₀, xStar₀) ∈ piSet 𝕜 X) {μ : 𝕜} (hμ : ‖μ‖ = 1) :
    (μ • x₀, star μ • xStar₀) ∈ piSet 𝕜 X := by
  rw [mem_piSet_iff] at hxx₀ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, hμ, one_mul, hxx₀.1]
  · rw [norm_smul, norm_star, hμ, one_mul, hxx₀.2.1]
  · simp only [smul_apply, map_smul, smul_eq_mul, hxx₀.2.2, mul_one]
    rw [RCLike.star_def, RCLike.mul_conj, hμ, RCLike.ofReal_one, one_pow]

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] in
private lemma smul_orbit_apply {x₀ : X} {xStar₀ : StrongDual 𝕜 X}
    {μ : 𝕜} (hμ : ‖μ‖ = 1) (A : X →L[𝕜] X) :
    (star μ • xStar₀) (A (μ • x₀)) = xStar₀ (A x₀) := by
  simp only [smul_apply, map_smul, smul_eq_mul]
  have h1 : μ * (star μ * xStar₀ (A x₀)) = (μ * star μ) * xStar₀ (A x₀) := by ring
  rw [h1, RCLike.star_def, RCLike.mul_conj, hμ, RCLike.ofReal_one, one_pow, one_mul]

private lemma rankOneGenerator_mem_supportingSet {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    {x : X} {xStar : StrongDual 𝕜 X} (hatt : (x, xStar) ∈ attainingSet 𝕜 T) :
    (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
      rankOneTupleFunctional (p := p) 𝕜
        (fun i : Fin d ↦ star (xStar (T.toTuple i x)) *
          ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜))
        ((mem_attainingSet_iff 𝕜).mp hatt).1 ∈
      supportingSet 𝕜 T := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := by linarith
  have hq : 1 < Real.conjExponent p := one_lt_conjExponent hp
  have hq0 : 0 < Real.conjExponent p := by linarith
  have hconj := Real.HolderConjugate.conjExponent hp
  have hatt_mem := (mem_attainingSet_iff 𝕜).mp hatt
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have hTp1_pos : 0 < ‖T‖ ^ (p - 1) := Real.rpow_pos_of_pos hT_pos _
  let α : Fin d → 𝕜 := fun i ↦
    (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
      (star (xStar (T.toTuple i x)) * ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜))
  have heq_f : (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
      rankOneTupleFunctional (p := p) 𝕜
        (fun i : Fin d ↦ star (xStar (T.toTuple i x)) *
          ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜)) hatt_mem.1 =
      rankOneTupleFunctional (p := p) 𝕜 α hatt_mem.1 := by
    ext S
    rw [smul_apply, rankOneTupleFunctional_apply, rankOneTupleFunctional_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [α]
    ring
  rw [heq_f, mem_supportingSet_iff]
  have hα_lp : lpNorm (Real.conjExponent p) α = 1 := by
    have hterm : ∀ i : Fin d,
        ‖α i‖ ^ Real.conjExponent p = (‖T‖ ^ p)⁻¹ * ‖xStar (T.toTuple i x)‖ ^ p := fun i ↦ by
      rcases eq_or_ne (xStar (T.toTuple i x)) 0 with h0 | hne
      · simp [α, h0, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']
      · have hv_pos : 0 < ‖xStar (T.toTuple i x)‖ := (norm_pos_iff (a := _)).mpr hne
        have hnorm_i : ‖α i‖ = (‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ (p - 1) := by
          simp only [α, norm_mul, norm_star, RCLike.norm_ofReal,
            abs_of_nonneg (inv_nonneg.mpr hTp1_pos.le),
            abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
          calc (‖T‖ ^ (p - 1))⁻¹ * (‖xStar (T.toTuple i x)‖ * ‖xStar (T.toTuple i x)‖ ^ (p - 2))
              = (‖T‖ ^ (p - 1))⁻¹ *
                  (‖xStar (T.toTuple i x)‖ ^ (1 : ℝ) * ‖xStar (T.toTuple i x)‖ ^ (p - 2)) := by
                  rw [Real.rpow_one]
            _ = (‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ (1 + (p - 2)) := by
                  rw [← Real.rpow_add hv_pos]
            _ = (‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ (p - 1) := by ring_nf
        rw [hnorm_i, Real.mul_rpow (inv_nonneg.mpr hTp1_pos.le)
          (Real.rpow_nonneg hv_pos.le _), Real.inv_rpow hTp1_pos.le,
          ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hv_pos.le,
          hconj.sub_one_mul_conj]
    rw [lpNorm_def]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← lpNorm_rpow hp0, hatt_mem.2,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hT_pos p).ne', Real.one_rpow]
  refine ⟨norm_rankOneTupleFunctional_eq_one 𝕜 hα_lp hatt_mem.1, ?_⟩
  rw [rankOneTupleFunctional_apply]
  have hterm_val : ∀ i : Fin d,
      α i * xStar (T.toTuple i x) =
        (((‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ p : ℝ) : 𝕜) := fun i ↦ by
    rcases eq_or_ne (xStar (T.toTuple i x)) 0 with h0 | hne
    · simp [α, h0, Real.zero_rpow hp0.ne']
    · have hv_pos : 0 < ‖xStar (T.toTuple i x)‖ := (norm_pos_iff (a := _)).mpr hne
      calc α i * xStar (T.toTuple i x)
          = (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
              ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜) *
              (star (xStar (T.toTuple i x)) * xStar (T.toTuple i x)) := by
              dsimp only [α]; ring
        _ = (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
              ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜) *
              ((‖xStar (T.toTuple i x)‖ ^ (2 : ℝ) : ℝ) : 𝕜) := by
              rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, Real.rpow_two]
        _ = (((‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ p : ℝ) : 𝕜) := by
              rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
              congr 1
              rw [mul_assoc, ← Real.rpow_add hv_pos]
              congr 2
              ring
  simp_rw [hterm_val, ← RCLike.ofReal_sum, ← Finset.mul_sum, ← lpNorm_rpow hp0, hatt_mem.2]
  congr 1
  calc (‖T‖ ^ (p - 1))⁻¹ * ‖T‖ ^ p
      = (‖T‖ ^ (p - 1))⁻¹ * (‖T‖ ^ (p - 1) * ‖T‖ ^ (1 : ℝ)) := by
          rw [← Real.rpow_add hT_pos]; congr 2; ring
    _ = ((‖T‖ ^ (p - 1))⁻¹ * ‖T‖ ^ (p - 1)) * ‖T‖ := by rw [Real.rpow_one]; ring
    _ = ‖T‖ := by rw [inv_mul_cancel₀ hTp1_pos.ne', one_mul]

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] in
private lemma exists_dual_eq_zero_apply_eq_one_of_notMem_span
    {x₀ y : X} (hK_closed : IsClosed (Submodule.span 𝕜 ({x₀} : Set X) : Set X))
    (hy : y ∉ Submodule.span 𝕜 ({x₀} : Set X)) :
    ∃ φ : StrongDual 𝕜 X, φ x₀ = 0 ∧ φ y = 1 := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let K : Submodule 𝕜 X := Submodule.span 𝕜 ({x₀} : Set X)
  obtain ⟨f, u, hKu, huy⟩ :=
    geometric_hahn_banach_closed_point (K.restrictScalars ℝ).convex hK_closed hy
  have hu_pos : 0 < u := by
    have h0 := hKu 0 K.zero_mem
    rwa [map_zero] at h0
  have hKf : ∀ z ∈ K, f z = 0 := by
    intro z hz
    by_contra hne
    rcases lt_trichotomy (f z : ℝ) 0 with hneg | hzero | hpos
    · have hmem : ((u + 1) / (f z : ℝ)) • z ∈ K :=
        (K.restrictScalars ℝ).smul_mem ((u + 1) / (f z : ℝ)) hz
      have hlt := hKu _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
      linarith
    · exact hne hzero
    · have hmem : ((u + 1) / (f z : ℝ)) • z ∈ K :=
        (K.restrictScalars ℝ).smul_mem ((u + 1) / (f z : ℝ)) hz
      have hlt := hKu _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
      linarith
  let g : StrongDual 𝕜 X := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) f
  have hg_zero : ∀ z ∈ K, g z = 0 := by
    intro z hz
    have hre0 : RCLike.re (g z) = 0 := by
      have h := DFunLike.congr_fun
        ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := X)).symm_apply_apply f) z
      exact h.trans (hKf z hz)
    have him0 : RCLike.im (g z) = 0 := by
      have hI : ((-RCLike.I : 𝕜)) • z ∈ K := K.smul_mem (-RCLike.I) hz
      have h := DFunLike.congr_fun
        ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := X)).symm_apply_apply f) (((-RCLike.I : 𝕜)) • z)
      have hreI : RCLike.re (g (((-RCLike.I : 𝕜)) • z)) = 0 := h.trans (hKf _ hI)
      have hmul : g (((-RCLike.I : 𝕜)) • z) = (-RCLike.I) * g z := by
        rw [map_smul, smul_eq_mul]
      rw [hmul, neg_mul, map_neg, RCLike.I_mul_re] at hreI
      linarith
    apply RCLike.ext
    · simp [hre0]
    · simp [him0]
  have hgy_ne : g y ≠ 0 := by
    intro h0
    have hre := DFunLike.congr_fun
      ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := X)).symm_apply_apply f) y
    change RCLike.re (g y) = f y at hre
    rw [h0, map_zero] at hre
    linarith
  refine ⟨(g y)⁻¹ • g, ?_, ?_⟩
  · simp only [smul_apply, hg_zero x₀ (Submodule.subset_span (Set.mem_singleton x₀)), smul_zero]
  · simp only [smul_apply, smul_eq_mul, inv_mul_cancel₀ hgy_ne]

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] in
private lemma mem_unitBallExt_of_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {x : H} (hx : ‖x‖ = 1) : x ∈ unitBallExt 𝕜 H := by
  rw [unitBallExt_def]
  refine ⟨by simp [hx], fun u hu v hv hopen ↦ ?_⟩
  rcases hopen with ⟨a, b, ha, hb, hab, hcomb⟩
  change ((a : ℝ) : 𝕜) • u + ((b : ℝ) : 𝕜) • v = x at hcomb
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  have hre_le : ∀ w : H, ‖w‖ ≤ 1 → RCLike.re ⟪x, w⟫_𝕜 ≤ 1 := fun w hw ↦ by
    calc RCLike.re ⟪x, w⟫_𝕜 ≤ ‖⟪x, w⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖w‖ := norm_inner_le_norm x w
      _ ≤ 1 * 1 := mul_le_mul hx.le hw (norm_nonneg w) zero_le_one
      _ = 1 := one_mul 1
  have hcomb_re : a * RCLike.re ⟪x, u⟫_𝕜 + b * RCLike.re ⟪x, v⟫_𝕜 = 1 := by
    have hinner : ⟪x, ((a : ℝ) : 𝕜) • u + ((b : ℝ) : 𝕜) • v⟫_𝕜 = 1 := by
      rw [hcomb, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
    have hre := congrArg RCLike.re hinner
    rw [inner_add_right, inner_smul_right, inner_smul_right, map_add,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, RCLike.one_re] at hre
    exact hre
  have hre_u : RCLike.re ⟪x, u⟫_𝕜 = 1 := by
    have h1 := hre_le u hu
    have h2 := hre_le v hv
    nlinarith
  have hnorm_xu : ‖⟪x, u⟫_𝕜‖ ≤ 1 := by
    calc ‖⟪x, u⟫_𝕜‖ ≤ ‖x‖ * ‖u‖ := norm_inner_le_norm x u
      _ ≤ 1 * 1 := mul_le_mul hx.le hu (norm_nonneg u) zero_le_one
      _ = 1 := one_mul 1
  have hxu : ⟪x, u⟫_𝕜 = 1 := unit_of_norm_le_one_of_re_eq_one hnorm_xu hre_u
  have horth : ⟪x, u - x⟫_𝕜 = 0 := by
    rw [inner_sub_right, hxu, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
      sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (u - x) horth
  rw [add_sub_cancel, hx] at hpyth
  have hsub0 : ‖u - x‖ = 0 := by nlinarith [norm_nonneg u, norm_nonneg (u - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub0)

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] in
private lemma innerSL_mem_dualUnitBallExt_of_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {x : H} (hx : ‖x‖ = 1) :
    innerSL 𝕜 x ∈ dualUnitBallExt 𝕜 H := by
  rw [dualUnitBallExt_def, mem_extremePoints_iff_left]
  refine ⟨by simp [hx], fun uStar huStar vStar hvStar hopen ↦ ?_⟩
  rw [openSegment_eq_image] at hopen
  obtain ⟨t, ht, hcomb⟩ := hopen
  rw [Metric.mem_closedBall, dist_zero_right] at huStar hvStar
  have hu_x : ‖uStar x‖ ≤ 1 := by
    calc ‖uStar x‖ ≤ ‖uStar‖ * ‖x‖ := uStar.le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul huStar hx.le (norm_nonneg x) zero_le_one
      _ = 1 := one_mul 1
  have hv_x : ‖vStar x‖ ≤ 1 := by
    calc ‖vStar x‖ ≤ ‖vStar‖ * ‖x‖ := vStar.le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul hvStar hx.le (norm_nonneg x) zero_le_one
      _ = 1 := one_mul 1
  have hcombo : ((1 - t : ℝ) : 𝕜) * uStar x + (t : 𝕜) * vStar x = 1 := by
    have happ := DFunLike.congr_fun hcomb x
    simpa [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul, innerSL_apply_apply,
      inner_self_eq_norm_sq_to_K, hx] using happ
  obtain ⟨hu1, _⟩ := eq_one_of_rclike_convex_comb ht hu_x hv_x hcombo
  have hu_norm : ‖uStar‖ = 1 := by
    refine le_antisymm huStar ?_
    have hop := uStar.le_opNorm x
    rw [hu1, norm_one, hx, mul_one] at hop
    exact hop
  exact ((mem_piSet_innerProductSpace_iff 𝕜).mp ((mem_piSet_iff 𝕜 H).mpr ⟨hx, hu_norm, hu1⟩)).2

end GateauxHelpers

section GateauxMain

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] {d : ℕ} {p : ℝ} [Fact (1 < p)]

/-- **Theorem 4.1 (`\label{th-04}`, characterization of Gâteaux differentiability)**:
When `dim X < ∞` (`[FiniteDimensional 𝕜 X]`, `[Nontrivial X]`, `[NeZero d]`) and `T ≠ 0`,
`w_p(·)` is Gâteaux differentiable at `T` if and only if there exists `(x₀, x₀*) ∈ Π` with
`x₀ ∈ E_X` and `x₀* ∈ E_{X*}` such that `M_{w_p(T)} = {(μ x₀, star μ x₀*) | ‖μ‖ = 1}`. -/
theorem isGateauxDiffAt_iff_attainingSet_eq_orbit [FiniteDimensional 𝕜 X]
    [Nontrivial X] [NeZero d] {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) :
    IsGateauxDiffAt 𝕜 T ↔
      ∃ (x₀ : X) (xStar₀ : StrongDual 𝕜 X),
        (x₀, xStar₀) ∈ piSet 𝕜 X ∧ x₀ ∈ unitBallExt 𝕜 X ∧ xStar₀ ∈ dualUnitBallExt 𝕜 X ∧
        attainingSet 𝕜 T = {uv | ∃ μ : 𝕜, ‖μ‖ = 1 ∧ uv = (μ • x₀, star μ • xStar₀)} := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := by linarith
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have hTp1_ne : (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (inv_ne_zero (Real.rpow_pos_of_pos hT_pos _).ne')
  rw [isGateauxDiffAt_iff_supportingSet_subsingleton 𝕜 hT]
  constructor
  · intro hsub
    have hsupp_ne : (supportingSet 𝕜 T).Nonempty := by
      obtain ⟨g, hg⟩ := TauCeti.dualitySet_nonempty 𝕜 T
      obtain ⟨hgT, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg
      refine ⟨‖T‖⁻¹ • g, ?_⟩
      rw [mem_supportingSet_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le),
        hgn, inv_mul_cancel₀ hT_pos.ne']
      refine ⟨rfl, ?_⟩
      simp only [smul_apply, RCLike.real_smul_eq_coe_mul]
      rw [hgT, sq, ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hT_pos.ne',
        RCLike.ofReal_one, one_mul]
    rw [supportingSet_eq_convexHull_subdiffGeneratorSet 𝕜 hT] at hsupp_ne
    obtain ⟨f₀, hf₀_mem⟩ := convexHull_nonempty_iff.mp hsupp_ne
    rw [subdiffGeneratorSet_def] at hf₀_mem
    obtain ⟨x₀, xStar₀, hatt₀, hx₀_ext, hxStar₀_ext, rfl⟩ := hf₀_mem
    have hatt₀_mem := (mem_attainingSet_iff 𝕜).mp hatt₀
    refine ⟨x₀, xStar₀, hatt₀_mem.1, hx₀_ext, hxStar₀_ext, ?_⟩
    ext ⟨y, yStar⟩
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · intro hyy
      have hyy_mem := (mem_attainingSet_iff 𝕜).mp hyy
      have hg_supp := rankOneGenerator_mem_supportingSet 𝕜 hT hyy
      have hf₀_supp := rankOneGenerator_mem_supportingSet 𝕜 hT hatt₀
      have heq_func := hsub hg_supp hf₀_supp
      have hcoeff_eq :
          rankOneTupleFunctional (p := p) 𝕜
            (fun i : Fin d ↦ star (yStar (T.toTuple i y)) *
              ((‖yStar (T.toTuple i y)‖ ^ (p - 2) : ℝ) : 𝕜)) hyy_mem.1 =
          rankOneTupleFunctional (p := p) 𝕜
            (fun i : Fin d ↦ star (xStar₀ (T.toTuple i x₀)) *
              ((‖xStar₀ (T.toTuple i x₀)‖ ^ (p - 2) : ℝ) : 𝕜)) hatt₀_mem.1 :=
        smul_right_injective _ hTp1_ne heq_func
      have hexists_i₀ : ∃ i₀ : Fin d, yStar (T.toTuple i₀ y) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hlp0 : lpNorm p (fun i : Fin d ↦ yStar (T.toTuple i y)) = 0 :=
          (lpNorm_eq_zero_iff hp0).mpr (funext hall)
        rw [hyy_mem.2] at hlp0
        exact hT_pos.ne' hlp0
      obtain ⟨i₀, hi₀⟩ := hexists_i₀
      let cy : 𝕜 := star (yStar (T.toTuple i₀ y)) *
        ((‖yStar (T.toTuple i₀ y)‖ ^ (p - 2) : ℝ) : 𝕜)
      let cx : 𝕜 := star (xStar₀ (T.toTuple i₀ x₀)) *
        ((‖xStar₀ (T.toTuple i₀ x₀)‖ ^ (p - 2) : ℝ) : 𝕜)
      have hcy_ne : cy ≠ 0 := by
        refine mul_ne_zero (star_ne_zero.mpr hi₀) ?_
        exact RCLike.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos ((norm_pos_iff (a := _)).mpr hi₀) _).ne'
      have hop_eq : ∀ A : X →L[𝕜] X, cy * yStar (A y) = cx * xStar₀ (A x₀) := by
        intro A
        let S : JointNumRadTuple 𝕜 X d p := ⟨Pi.single i₀ A⟩
        have hS := DFunLike.congr_fun hcoeff_eq S
        simp only [rankOneTupleFunctional_apply] at hS
        have hS_lhs :
            ∑ i : Fin d, (star (yStar (T.toTuple i y)) *
              ((‖yStar (T.toTuple i y)‖ ^ (p - 2) : ℝ) : 𝕜)) * yStar (S.toTuple i y) =
            cy * yStar (A y) := by
          rw [Finset.sum_eq_single i₀]
          · dsimp only [S, cy]
            simp
          · intro i _ hi
            dsimp only [S]
            simp [Pi.single_eq_of_ne hi]
          · intro hi
            exact (hi (Finset.mem_univ i₀)).elim
        have hS_rhs :
            ∑ i : Fin d, (star (xStar₀ (T.toTuple i x₀)) *
              ((‖xStar₀ (T.toTuple i x₀)‖ ^ (p - 2) : ℝ) : 𝕜)) * xStar₀ (S.toTuple i x₀) =
            cx * xStar₀ (A x₀) := by
          rw [Finset.sum_eq_single i₀]
          · dsimp only [S, cx]
            simp
          · intro i _ hi
            dsimp only [S]
            simp [Pi.single_eq_of_ne hi]
          · intro hi
            exact (hi (Finset.mem_univ i₀)).elim
        rw [← hS_lhs, ← hS_rhs]
        exact hS
      have hy_span : y ∈ Submodule.span 𝕜 ({x₀} : Set X) := by
        by_contra hnot
        obtain ⟨φ, hφx, hφy⟩ :=
          exists_dual_eq_zero_apply_eq_one_of_notMem_span 𝕜
            (Submodule.isClosed_of_finiteDimensional _) hnot
        have hA := hop_eq (φ.smulRight y)
        simp only [smulRight_apply, hφx, zero_smul, map_zero, mul_zero, hφy, one_smul,
          ((mem_piSet_iff 𝕜 X).mp hyy_mem.1).2.2, mul_one] at hA
        exact hcy_ne hA
      rw [Submodule.mem_span_singleton] at hy_span
      obtain ⟨μ, hμ_eq⟩ := hy_span
      have hμ_norm : ‖μ‖ = 1 := by
        have hy1 : ‖y‖ = 1 := ((mem_piSet_iff 𝕜 X).mp hyy_mem.1).1
        have hx1 : ‖x₀‖ = 1 := ((mem_piSet_iff 𝕜 X).mp hatt₀_mem.1).1
        rw [← hμ_eq, norm_smul, hx1, mul_one] at hy1
        exact hy1
      have hker : ∀ u : X, xStar₀ u = 0 → yStar u = 0 := by
        intro u hu
        have hA := hop_eq (xStar₀.smulRight u)
        have hx₀x₀ : xStar₀ x₀ = 1 := ((mem_piSet_iff 𝕜 X).mp hatt₀_mem.1).2.2
        have hyx₀ : xStar₀ y = μ := by
          rw [← hμ_eq, map_smul, smul_eq_mul, hx₀x₀, mul_one]
        simp only [smulRight_apply, hx₀x₀, one_smul, hu, mul_zero, hyx₀, map_smul,
          smul_eq_mul] at hA
        have hμ_ne : μ ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hμ_norm
          norm_num at hμ_norm
        have hmul0 : μ * yStar u = 0 := (mul_eq_zero.mp hA).resolve_left hcy_ne
        exact (mul_eq_zero.mp hmul0).resolve_left hμ_ne
      have hyStar_x₀ : yStar x₀ = star μ := by
        have hyy1 : yStar y = 1 := ((mem_piSet_iff 𝕜 X).mp hyy_mem.1).2.2
        rw [← hμ_eq, map_smul, smul_eq_mul] at hyy1
        have hst := congrArg (star μ * ·) hyy1
        have h1 : star μ * (μ * yStar x₀) = (star μ * μ) * yStar x₀ := by ring
        rw [h1, RCLike.star_def, RCLike.conj_mul, hμ_norm, RCLike.ofReal_one, one_pow,
          one_mul, mul_one] at hst
        exact hst
      have hyStar_eq : yStar = star μ • xStar₀ := by
        ext z
        have hz_ker : xStar₀ (z - xStar₀ z • x₀) = 0 := by
          have hx₀x₀ : xStar₀ x₀ = 1 := ((mem_piSet_iff 𝕜 X).mp hatt₀_mem.1).2.2
          simp [map_sub, map_smul, smul_eq_mul, hx₀x₀]
        have hy_sub := hker _ hz_ker
        rw [map_sub, map_smul, smul_eq_mul, hyStar_x₀, sub_eq_zero] at hy_sub
        simp only [smul_apply, smul_eq_mul]
        rw [hy_sub, mul_comm]
      exact ⟨μ, hμ_norm, hμ_eq.symm, hyStar_eq⟩
    · rintro ⟨μ, hμ, rfl, rfl⟩
      rw [mem_attainingSet_iff]
      refine ⟨smul_orbit_mem_piSet 𝕜 hatt₀_mem.1 hμ, ?_⟩
      have hfn : (fun i : Fin d ↦ (star μ • xStar₀) (T.toTuple i (μ • x₀))) =
          fun i : Fin d ↦ xStar₀ (T.toTuple i x₀) := by
        ext i
        exact smul_orbit_apply 𝕜 hμ (T.toTuple i)
      rw [hfn]
      exact hatt₀_mem.2
  · rintro ⟨x₀, xStar₀, hxx₀, hx₀_ext, hxStar₀_ext, hatt_eq⟩
    have hatt₀ : (x₀, xStar₀) ∈ attainingSet 𝕜 T := by
      rw [hatt_eq]
      exact ⟨1, norm_one, by simp⟩
    let f₀ : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) :=
      (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
        rankOneTupleFunctional (p := p) 𝕜
          (fun i : Fin d ↦ star (xStar₀ (T.toTuple i x₀)) *
            ((‖xStar₀ (T.toTuple i x₀)‖ ^ (p - 2) : ℝ) : 𝕜)) hxx₀
    have hB_sub : subdiffGeneratorSet 𝕜 T ⊆ {f₀} := by
      rw [subdiffGeneratorSet_def]
      rintro _ ⟨y, yStar, hyy, _, _, rfl⟩
      rw [Set.mem_singleton_iff]
      have hyy' := hyy
      rw [hatt_eq] at hyy'
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hyy'
      obtain ⟨μ, hμ, hy_eq, hyStar_eq⟩ := hyy'
      subst hy_eq
      subst hyStar_eq
      congr 1
      ext S
      simp only [rankOneTupleFunctional_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_orbit_apply 𝕜 hμ (T.toTuple i), smul_orbit_apply 𝕜 hμ (S.toTuple i)]
    rw [supportingSet_eq_convexHull_subdiffGeneratorSet 𝕜 hT]
    exact Set.Subsingleton.anti
      (by rw [convexHull_singleton]; exact Set.subsingleton_singleton)
      (convexHull_mono hB_sub)

/-- **Theorem 4.1 (`\label{th-04}`, Gâteaux derivative formula)**:
When `T ≠ 0`, `w_p(·)` is Gâteaux differentiable at `T`, and `(x₀, x₀*) ∈ Π`
generates the attaining orbit `M_{w_p(T)} = {(μ x₀, star μ x₀*) | ‖μ‖ = 1}`, for every
`S : JointNumRadTuple 𝕜 X d p`,
`G(T, S) = w_p(T)^{-(p-1)} ∑_i Re(conj(x₀*(T_i x₀)) |x₀*(T_i x₀)|^{p-2} x₀*(S_i x₀))`. -/
theorem gateauxDeriv_eq_of_isGateauxDiffAt
    {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0)
    (hdiff : IsGateauxDiffAt 𝕜 T) {x₀ : X} {xStar₀ : StrongDual 𝕜 X}
    (hxx₀ : (x₀, xStar₀) ∈ piSet 𝕜 X)
    (hatt_eq : attainingSet 𝕜 T =
      {uv | ∃ μ : 𝕜, ‖μ‖ = 1 ∧ uv = (μ • x₀, star μ • xStar₀)})
    (S : JointNumRadTuple 𝕜 X d p) :
    gateauxDeriv 𝕜 T S =
      (‖T‖ ^ (p - 1))⁻¹ * ∑ i : Fin d, RCLike.re (star (xStar₀ (T.toTuple i x₀)) *
        ((‖xStar₀ (T.toTuple i x₀)‖ ^ (p - 2) : ℝ) : 𝕜) * xStar₀ (S.toTuple i x₀)) := by
  have hatt₀ : (x₀, xStar₀) ∈ attainingSet 𝕜 T := by
    rw [hatt_eq]
    exact ⟨1, norm_one, by simp⟩
  let f₀ : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) :=
    (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
      rankOneTupleFunctional (p := p) 𝕜
        (fun i : Fin d ↦ star (xStar₀ (T.toTuple i x₀)) *
          ((‖xStar₀ (T.toTuple i x₀)‖ ^ (p - 2) : ℝ) : 𝕜)) hxx₀
  have hf₀_supp : f₀ ∈ supportingSet 𝕜 T := rankOneGenerator_mem_supportingSet 𝕜 hT hatt₀
  obtain ⟨hf₀_norm, hf₀_T⟩ := (mem_supportingSet_iff 𝕜).mp hf₀_supp
  let g₀ : StrongDual ℝ (JointNumRadTuple 𝕜 X d p) :=
    (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜)).symm f₀
  have hg₀_norm : ‖g₀‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map, hf₀_norm]
  have hg₀_T : g₀ T = ‖T‖ := by
    change RCLike.re (f₀ T) = ‖T‖
    rw [hf₀_T, RCLike.ofReal_re]
  have hle_pos := NormedSpace.apply_le_normTangentPos_of_norm_le_one hg₀_norm hg₀_T S
  have hge_neg := NormedSpace.normTangentNeg_le_apply_of_norm_le_one hg₀_norm hg₀_T S
  have heq_tangent : NormedSpace.normTangentPos T S = NormedSpace.normTangentNeg T S := by
    have h := (isGateauxDiffAt_def 𝕜 T).mp hdiff S
    rwa [rightGateaux_def, leftGateaux_def] at h
  have hval : gateauxDeriv 𝕜 T S = g₀ S := by
    rw [gateauxDeriv_def, rightGateaux_def]
    linarith
  rw [hval]
  change RCLike.re (f₀ S) = _
  simp only [f₀, smul_apply, rankOneTupleFunctional_apply, smul_eq_mul, Finset.mul_sum, map_sum,
    RCLike.re_ofReal_mul]

/-- **Corollary 4.2 (`\label{cor-06}`, Gâteaux derivative on a Hilbert space)**:
When `H` is a Hilbert space, `w_p(·)` is Gâteaux differentiable
at `T`, and `x₀ : H` with `‖x₀‖ = 1` generates
`M_{w_p(T)} = {(μ x₀, star μ (innerSL 𝕜 x₀)) | ‖μ‖ = 1}`, for every
`S : JointNumRadTuple 𝕜 H d p`,
`G(T, S) = w_p(T)^{-(p-1)} ∑_i Re(conj(⟪T_i x₀, x₀⟫_𝕜) |⟪T_i x₀, x₀⟫_𝕜|^{p-2} ⟪S_i x₀, x₀⟫_𝕜)`. -/
theorem gateauxDeriv_hilbert_of_isGateauxDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    {T : JointNumRadTuple 𝕜 H d p} (hdiff : IsGateauxDiffAt 𝕜 T)
    {x₀ : H} (hx₀ : ‖x₀‖ = 1)
    (hatt_eq : attainingSet 𝕜 T =
      {uv | ∃ μ : 𝕜, ‖μ‖ = 1 ∧ uv = (μ • x₀, star μ • innerSL 𝕜 x₀)})
    (S : JointNumRadTuple 𝕜 H d p) :
    gateauxDeriv 𝕜 T S =
      (‖T‖ ^ (p - 1))⁻¹ * ∑ i : Fin d, RCLike.re (star ⟪T.toTuple i x₀, x₀⟫_𝕜 *
        ((‖⟪T.toTuple i x₀, x₀⟫_𝕜‖ ^ (p - 2) : ℝ) : 𝕜) * ⟪S.toTuple i x₀, x₀⟫_𝕜) := by
  by_cases hd : d = 0
  · subst hd
    have hS0 : S = 0 := JointNumRadTuple.ext (funext fun i ↦ Fin.elim0 i)
    rw [hS0, gateauxDeriv_def, rightGateaux_def, NormedSpace.normTangentPos_zero_right]
    simp
  · have : NeZero d := ⟨hd⟩
    let S₁ : JointNumRadTuple 𝕜 H d p := ⟨Pi.single 0 (ContinuousLinearMap.id 𝕜 H)⟩
    have hS₁ : S₁ ≠ 0 := by
      intro h0
      have happ := congrArg (fun U : JointNumRadTuple 𝕜 H d p ↦ U.toTuple 0 x₀) h0
      simp only [S₁, JointNumRadTuple.toTuple_zero, Pi.zero_apply, zero_apply,
        Pi.single_eq_same, id_apply] at happ
      rw [happ, norm_zero] at hx₀
      exact zero_ne_one hx₀
    have hS₁_pos : 0 < ‖S₁‖ := (norm_pos_iff (a := S₁)).mpr hS₁
    have hT : T ≠ 0 := by
      intro hT0
      have h := (isGateauxDiffAt_def 𝕜 T).mp hdiff S₁
      rw [hT0, rightGateaux_def, leftGateaux_def, NormedSpace.normTangentPos_zero_left,
        NormedSpace.normTangentNeg_zero_left] at h
      linarith
    have hxx₀ : (x₀, innerSL 𝕜 x₀) ∈ piSet 𝕜 H :=
      (mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx₀, rfl⟩
    rw [gateauxDeriv_eq_of_isGateauxDiffAt 𝕜 hT hdiff hxx₀ hatt_eq S]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [innerSL_apply_apply, norm_inner_symm]
    have hstar :
        star ⟪x₀, T.toTuple i x₀⟫_𝕜 *
          ((‖⟪x₀, T.toTuple i x₀⟫_𝕜‖ ^ (p - 2) : ℝ) : 𝕜) * ⟪x₀, S.toTuple i x₀⟫_𝕜 =
        star (star ⟪T.toTuple i x₀, x₀⟫_𝕜 *
          ((‖⟪x₀, T.toTuple i x₀⟫_𝕜‖ ^ (p - 2) : ℝ) : 𝕜) * ⟪S.toTuple i x₀, x₀⟫_𝕜) := by
      rw [star_mul, star_mul, star_star, RCLike.star_def, RCLike.conj_ofReal,
        inner_conj_symm, inner_conj_symm]
      ring
    rw [hstar, RCLike.star_def, RCLike.conj_re]

/-- Non-degenerate joint-hypothesis witness instantiating
`isGateauxDiffAt_iff_attainingSet_eq_orbit` on `H = EuclideanSpace ℂ (Fin 2)` with `d = 2`,
`p = 2`, and `T = ⟨![(innerSL ℂ e₀).smulRight e₀, 0]⟩`. -/
theorem isGateauxDiffAt_witness :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    let H := EuclideanSpace ℂ (Fin 2)
    let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
    let P₀ : H →L[ℂ] H := (innerSL ℂ e₀).smulRight e₀
    let T : JointNumRadTuple ℂ H 2 2 := ⟨![P₀, 0]⟩
    T ≠ 0 ∧ IsGateauxDiffAt ℂ T := by
  intro _ H e₀ P₀ T
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℂ)).norm_eq_one 0
  have hpi₀ : (e₀, innerSL ℂ e₀) ∈ piSet ℂ H :=
    (mem_piSet_innerProductSpace_iff ℂ).mpr ⟨he₀, rfl⟩
  have hlp_eq : ∀ {x : H} {xStar : StrongDual ℂ H}, (x, xStar) ∈ piSet ℂ H →
      lpNorm 2 (fun i : Fin 2 ↦ xStar (T.toTuple i x)) = ‖⟪e₀, x⟫_ℂ‖ ^ 2 := by
    intro x xStar hxx
    obtain ⟨_, rfl⟩ := (mem_piSet_innerProductSpace_iff ℂ).mp hxx
    have h0 : (innerSL ℂ x) (T.toTuple 0 x) = ((‖⟪e₀, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [T, Matrix.cons_val_zero, P₀, smulRight_apply, innerSL_apply_apply,
        inner_smul_right]
      rw [← inner_conj_symm e₀ x, RCLike.conj_mul, RCLike.norm_conj]
      norm_cast
    have h1 : (innerSL ℂ x) (T.toTuple 1 x) = 0 := by
      simp [T]
    rw [lpNorm_def, Fin.sum_univ_two, h0, h1]
    simp only [Complex.norm_real, norm_pow, norm_norm, norm_zero]
    rw [Real.zero_rpow (by norm_num), add_zero, ← Real.rpow_mul (sq_nonneg _)]
    norm_num
  have hT_norm : ‖T‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [JointNumRadTuple.norm_def, jointNumericalRadius_le_iff ℂ (by norm_num) _ zero_le_one]
      rintro ⟨x, xStar⟩ hxx
      rw [hlp_eq hxx]
      obtain ⟨hx, _⟩ := (mem_piSet_iff ℂ H).mp hxx
      have hcs : ‖⟪e₀, x⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm e₀ x).trans (by rw [he₀, hx, mul_one])
      nlinarith [norm_nonneg ⟪e₀, x⟫_ℂ]
    · have hle := lpNorm_pair_le_jointNumericalRadius ℂ (by norm_num : (0 : ℝ) < 2) T.toTuple hpi₀
      rw [← JointNumRadTuple.norm_def, hlp_eq hpi₀, inner_self_eq_norm_sq_to_K, he₀] at hle
      simpa using hle
  have hT_ne : T ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hT_norm
    exact zero_ne_one hT_norm
  have hatt_eq : attainingSet ℂ T =
      {uv | ∃ μ : ℂ, ‖μ‖ = 1 ∧ uv = (μ • e₀, star μ • innerSL ℂ e₀)} := by
    ext ⟨x, xStar⟩
    rw [mem_attainingSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxx, hlp⟩
      rw [hlp_eq hxx, hT_norm] at hlp
      obtain ⟨hx, rfl⟩ := (mem_piSet_innerProductSpace_iff ℂ).mp hxx
      let μ : ℂ := ⟪e₀, x⟫_ℂ
      have hμ : ‖μ‖ = 1 := by nlinarith [norm_nonneg μ]
      have horth : ⟪μ • e₀, x - μ • e₀⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀]
        simp [μ]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (μ • e₀) (x - μ • e₀) horth
      rw [add_sub_cancel, norm_smul, he₀, mul_one, hμ, hx] at hpyth
      have hsub0 : ‖x - μ • e₀‖ = 0 := by nlinarith [norm_nonneg (x - μ • e₀)]
      have hx_eq : x = μ • e₀ := sub_eq_zero.mp (norm_eq_zero.mp hsub0)
      refine ⟨μ, hμ, Prod.ext hx_eq ?_⟩
      rw [hx_eq, (innerSL ℂ).map_smulₛₗ, RCLike.star_def]
    · rintro ⟨μ, hμ, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hmem : (μ • e₀, star μ • innerSL ℂ e₀) ∈ piSet ℂ H := smul_orbit_mem_piSet ℂ hpi₀ hμ
      refine ⟨hmem, ?_⟩
      rw [hlp_eq hmem, hT_norm, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀]
      simp [hμ]
  exact ⟨hT_ne, (isGateauxDiffAt_iff_attainingSet_eq_orbit ℂ hT_ne).mpr
    ⟨e₀, innerSL ℂ e₀, hpi₀, mem_unitBallExt_of_norm_eq_one ℂ he₀,
      innerSL_mem_dualUnitBallExt_of_norm_eq_one ℂ he₀, hatt_eq⟩⟩

end GateauxMain

end

end Papers.arxiv_2507_04700
