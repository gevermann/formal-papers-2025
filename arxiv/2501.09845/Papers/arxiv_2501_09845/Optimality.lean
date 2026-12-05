

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Adaptive Weighted Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2501.09845v1,
   https://arxiv.org/abs/2501.09845v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2501_09845.Existence

import PaperLib.Analysis.Convex.CompositionSubdiff
import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# First-Order Optimality Conditions and Uniqueness for Adaptive Weighted TV

This module characterizes the convex subdifferentials of the isotropic TV functional, the adaptive
weighted TV regularizer, the quadratic fidelity term, and the full objective `weightedTVObj`,
computes the Riesz-identified Fréchet normal cone to `nonnegCone n`, derives first-order KKT
optimality conditions over `nonnegCone n`, and proves uniqueness of minimizers under the strict
dual-certificate condition.

## Main declarations

* `Papers.arxiv_2501_09845.mem_subdifferential_tvFunctional_iff` — exact subdifferential
  characterization `∂TV(x)` via `gradOp` adjoint and pixelwise Euclidean unit-disk dual fields.
* `Papers.arxiv_2501_09845.mem_subdifferential_weightedTVReg_iff` — exact subdifferential
  characterization `∂R_{Ψ,δ}(x)` for `0 < η`, with `diagWeightOp` inside the `gradOp` adjoint.
* `Papers.arxiv_2501_09845.subdifferential_fidelity_eq` — singleton subdifferential
  `{2 • K† (K x - y)}` of `z ↦ ‖K z - y‖ ^ 2`.
* `Papers.arxiv_2501_09845.subdifferential_weightedTVObj_eq` — subdifferential sum rule for
  `weightedTVObj` when `0 < η` and `0 ≤ lam`.
* `Papers.arxiv_2501_09845.mem_innerFrechetNormalCone_nonnegCone_iff` — coordinatewise
  characterization of `innerFrechetNormalCone (nonnegCone n) x`.
* `Papers.arxiv_2501_09845.mem_minimizerSet_iff_exists_gradDual_normalCone` — full KKT
  characterization of `xStar ∈ minimizerSet` for `0 < η` and `0 ≤ lam`.
* `Papers.arxiv_2501_09845.exists_gradDual_normalCone_of_mem_minimizerSet` and
  `Papers.arxiv_2501_09845.exists_gradDual_eq_of_mem_minimizerSet_of_pos` — scaled KKT
  conditions for `0 < lam`, reducing to `D† (W g) = -(2 / lam) • K† (K xStar - y)` on the
  strictly positive interior.
* `Papers.arxiv_2501_09845.eq_of_mem_minimizerSet` and
  `Papers.arxiv_2501_09845.minimizerSet_eq_singleton` — uniqueness of minimizers under
  `ker K ⊓ constGradSubspace D_h D_v xStar = ⊥` and a strict dual certificate.

## Source correspondence

* Section 3 (`4_well-posedness.tex`): Lemma 3 (`mem_subdifferential_tvFunctional_iff`),
  Equation (3.5) (`subdifferential_fidelity_eq`, `subdifferential_weightedTVObj_eq`), Equation (3.8)
  (`mem_subdifferential_weightedTVReg_iff`), Lemma 4
  (`mem_minimizerSet_iff_exists_gradDual_normalCone`,
  `exists_gradDual_normalCone_of_mem_minimizerSet`,
  `exists_gradDual_eq_of_mem_minimizerSet_of_pos`), and Theorem 2
  (`eq_of_mem_minimizerSet`, `minimizerSet_eq_singleton`).
* Appendix A.2 (`7_appendix_proof.tex`): `mem_subdifferential_tvFunctional_iff`.

## Implementation notes

* Lemma 3 (Equation (3.6)) and Appendix A.2 restrict `g` at zero-gradient pixels `i ∈ Ī(x)` to
  equal components `(c, c)` with `c ∈ [-1, 1]` instead of independent pairs `(g_h i, g_v i)` with
  `g_h i ^ 2 + g_v i ^ 2 ≤ 1`; `mem_subdifferential_tvFunctional_iff` formalizes the exact
  Euclidean unit-disk characterization.
* Equation (3.8) places weights outside `D^T` (`w ⊙ D^T g`); `mem_subdifferential_weightedTVReg_iff`
  places `W = diagWeightOp w` inside the adjoint `D^T (W g)`.
* Lemma 4 omits the normal-cone multiplier `ν ∈ N_{nonnegCone n}(x*)` for boundary minimizers and
  misplaces `w`; `mem_minimizerSet_iff_exists_gradDual_normalCone` formalizes the full constrained
  KKT condition.
* Theorem 2 uses `c ∈ (-1, 1)` on `(c, c)`, omits `ν ∈ N_{nonnegCone n}(x*)`, and includes unused
  `Ψ ∈ Rec_{m,n}`; `eq_of_mem_minimizerSet` and `minimizerSet_eq_singleton` use the strict
  Euclidean disk `g_h i ^ 2 + g_v i ^ 2 < 1` together with the full constrained KKT equation.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2501_09845

/-! ### TV and Weighted TV Subdifferentials -/

section TVSubdifferential

private def pairAtLinear {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then D_h z i else D_v z i
  map_add' x y := by
    ext j; fin_cases j <;> simp
  map_smul' c x := by
    ext j; fin_cases j <;> simp

private def pairAt {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (pairAtLinear D_h D_v i)

private lemma pairAt_apply_zero {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    pairAt D_h D_v i z 0 = D_h z i :=
  rfl

private lemma pairAt_apply_one {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    pairAt D_h D_v i z 1 = D_v z i :=
  rfl

private lemma norm_pairAt_eq_gradMag {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    ‖pairAt D_h D_v i z‖ = gradMag D_h D_v z i := by
  rw [gradMag_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [pairAt_apply_zero, pairAt_apply_one]

private lemma subdifferential_innerₗ_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ ((0 : ℝ) : EReal)) x = {0} := by
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, mem_singleton_iff]
  constructor
  · intro h
    have h1 := h (x + v)
    have h2 := h (x - v)
    simp only [add_sub_cancel_left, sub_sub_cancel_left, innerₗ_apply_apply,
      inner_neg_left] at h1 h2
    have hsq : ‖v‖ ^ 2 ≤ 0 := by
      rw [real_inner_self_eq_norm_sq] at h1
      linarith
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  · rintro rfl z
    simp [innerₗ_apply_apply]

private lemma mem_subdifferential_norm_pairAt_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun v ↦ (‖v‖ : EReal)) (pairAt D_h D_v i x) ↔
      (gradMag D_h D_v x i ≠ 0 →
        u 0 = D_h x i / gradMag D_h D_v x i ∧ u 1 = D_v x i / gradMag D_h D_v x i) ∧
      (gradMag D_h D_v x i = 0 → u 0 ^ 2 + u 1 ^ 2 ≤ 1) := by
  rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff, TauCeti.mem_subdifferential_norm_iff,
    LinearIsometryEquiv.norm_map, InnerProductSpace.toDual_apply_apply, norm_pairAt_eq_gradMag]
  have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hle_one : ‖u‖ ≤ 1 ↔ u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
    rw [← hnorm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg u]
    · intro h; nlinarith [norm_nonneg u]
  have hinner : ⟪u, pairAt D_h D_v i x⟫ = u 0 * D_h x i + u 1 * D_v x i := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [pairAt_apply_zero, pairAt_apply_one, RCLike.inner_apply, conj_trivial]
    ring
  rw [hle_one, hinner]
  set r : ℝ := gradMag D_h D_v x i
  have hr_sq : r ^ 2 = D_h x i ^ 2 + D_v x i ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hr0 ↦ ?_, fun _ ↦ h1⟩
    have hsum : (u 0 - D_h x i / r) ^ 2 + (u 1 - D_v x i / r) ^ 2 ≤ 0 := by
      have hid : (u 0 - D_h x i / r) ^ 2 + (u 1 - D_v x i / r) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) - 2 * (u 0 * D_h x i + u 1 * D_v x i) / r +
            (D_h x i ^ 2 + D_v x i ^ 2) / r ^ 2 := by
        field_simp [hr0]
        ring
      rw [hid, h2, ← hr_sq]
      have hdiv1 : 2 * r / r = 2 := by field_simp [hr0]
      have hdiv2 : r ^ 2 / r ^ 2 = 1 := by field_simp [hr0]
      linarith
    exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by
        linarith [sq_nonneg (u 1 - D_v x i / r)]) (sq_nonneg _))),
      sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by
        linarith [sq_nonneg (u 0 - D_h x i / r)]) (sq_nonneg _)))⟩
  · rintro ⟨hne, heq⟩
    by_cases hr0 : r = 0
    · obtain ⟨hdh, hdv⟩ := (gradMag_eq_zero_iff D_h D_v).1 hr0
      refine ⟨heq hr0, ?_⟩
      simp [hdh, hdv, hr0]
    · obtain ⟨hu0, hu1⟩ := hne hr0
      rw [hu0, hu1]
      refine ⟨?_, ?_⟩
      · have hid : (D_h x i / r) ^ 2 + (D_v x i / r) ^ 2 =
            (D_h x i ^ 2 + D_v x i ^ 2) / r ^ 2 := by
          field_simp [hr0]
        rw [hid, ← hr_sq, div_self (pow_ne_zero 2 hr0)]
      · have hid : D_h x i / r * D_h x i + D_v x i / r * D_v x i =
            (D_h x i ^ 2 + D_v x i ^ 2) / r := by
          field_simp [hr0]
        rw [hid, ← hr_sq, sq, mul_div_cancel_right₀ r hr0]

private lemma subdifferential_norm_comp_pairAt_eq {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (‖pairAt D_h D_v i z‖ : EReal)) x =
      (pairAt D_h D_v i).adjoint ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun u ↦ (‖u‖ : EReal)) (pairAt D_h D_v i x) := by
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | ((0 : ℝ) : EReal) ≤ p.2} := by
    have hconst : ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) :=
      convexOn_const 0 convex_univ
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconst
  have hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | (‖q.1‖ : EReal) ≤ q.2} := by
    have hnorm : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖) :=
      convexOn_norm convex_univ
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1 hnorm
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin n),
      ((0 : ℝ) : EReal) ≠ ⊤ ∧ ((‖pairAt D_h D_v i x₀‖ : ℝ) : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 (pairAt D_h D_v i x₀), ((‖w‖ : ℝ) : EReal) ≤ M := by
    refine ⟨x, EReal.coe_ne_top 0, EReal.coe_ne_top _, ‖pairAt D_h D_v i x‖ + 1, ?_⟩
    exact (continuous_norm.continuousAt.eventually
      (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
  have hsub := TauCeti.subdifferential_innerₗ_add_comp_eq (pairAt D_h D_v i) hf_conv hg_conv
    (fun _ ↦ EReal.coe_ne_bot 0) (fun w ↦ EReal.coe_ne_bot ‖w‖) hqual x
  have hsum_eq : (fun z ↦ ((0 : ℝ) : EReal) + (‖pairAt D_h D_v i z‖ : EReal)) =
      fun z ↦ (‖pairAt D_h D_v i z‖ : EReal) := by
    ext z; simp
  rw [hsum_eq, subdifferential_innerₗ_zero] at hsub
  rw [hsub]
  ext v
  simp

private lemma subdifferential_linearSum_eq {n : ℕ} (w u₀ : Fin n → ℝ) :
    TauCeti.subdifferential (TauCeti.piDotPairing (Fin n))
        (fun u : Fin n → ℝ ↦ ((∑ i : Fin n, w i * u i : ℝ) : EReal)) u₀ = {w} := by
  ext α
  rw [TauCeti.mem_subdifferential_coe_iff, mem_singleton_iff]
  constructor
  · intro h
    ext i
    have h1 := h (u₀ + Pi.single i 1)
    have h2 := h (u₀ - Pi.single i 1)
    simp only [TauCeti.piDotPairing_apply, Pi.add_apply, Pi.sub_apply, add_sub_cancel_left,
      sub_sub_cancel_left, Pi.neg_apply, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one,
      zero_mul, mul_zero, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
    linarith
  · intro hα v
    rw [hα]
    simp only [TauCeti.piDotPairing_apply, Pi.sub_apply]
    have heq : ∑ i : Fin n, w i * u₀ i + ∑ i : Fin n, (v i - u₀ i) * w i =
        ∑ i : Fin n, w i * v i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact heq.le

private lemma sum_smul_adjoint_pairAt_eq {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ∑ i : Fin n, w i • (pairAt D_h D_v i).adjoint
        (WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then g (Sum.inl i) else g (Sum.inr i)) =
      (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint (diagWeightOp w g) := by
  apply ext_inner_right ℝ
  intro z
  rw [sum_inner, inner_adjoint_gradOp_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    diagWeightOp_apply_inl, diagWeightOp_apply_inr, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, pairAt_apply_zero, pairAt_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma mem_subdifferential_sum_mul_gradMag_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i : Fin n, 0 ≤ w i)
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((∑ i : Fin n, w i * gradMag D_h D_v z i : ℝ) : EReal)) x ↔
      ∃ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        v = (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint (diagWeightOp w g) ∧
        ∀ i : Fin n,
          (gradMag D_h D_v x i ≠ 0 →
            g (Sum.inl i) = D_h x i / gradMag D_h D_v x i ∧
            g (Sum.inr i) = D_v x i / gradMag D_h D_v x i) ∧
          (gradMag D_h D_v x i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1) := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i z ↦ ‖pairAt D_h D_v i z‖
  let Φ : (Fin n → ℝ) → ℝ := fun u ↦ ∑ i : Fin n, w i * u i
  have hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb _ ↦ ?_⟩
    dsimp only [f]
    rw [map_add, map_smul, map_smul]
    calc
      ‖a • pairAt D_h D_v i z₁ + b • pairAt D_h D_v i z₂‖
          ≤ ‖a • pairAt D_h D_v i z₁‖ + ‖b • pairAt D_h D_v i z₂‖ := norm_add_le _ _
      _ = a • ‖pairAt D_h D_v i z₁‖ + b • ‖pairAt D_h D_v i z₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul,
          smul_eq_mul]
  have hf_cont : ∀ i : Fin n, ContinuousAt (f i) x := fun i ↦
    (continuous_norm.comp (pairAt D_h D_v i).continuous).continuousAt
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb _ ↦ ?_⟩
    simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have heq : ∑ i : Fin n, w i * (a * u₁ i + b * u₂ i) =
        a * (∑ i : Fin n, w i * u₁ i) + b * (∑ i : Fin n, w i * u₂ i) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact heq.le
  have hΦ_sub : ∀ u₀, TauCeti.subdifferential (TauCeti.piDotPairing (Fin n))
      (fun u ↦ (Φ u : EReal)) u₀ = {fun i ↦ w i} := fun u₀ ↦
    subdifferential_linearSum_eq (fun i ↦ w i) u₀
  have hnonneg : ∀ α ∈ TauCeti.subdifferential (TauCeti.piDotPairing (Fin n))
      (fun u ↦ (Φ u : EReal)) (fun i ↦ f i x), 0 ≤ α := by
    intro α hα
    rw [hΦ_sub, mem_singleton_iff] at hα
    subst hα
    exact fun i ↦ hw i
  have hsum_fun : (fun z ↦ ((∑ i : Fin n, w i * gradMag D_h D_v z i : ℝ) : EReal)) =
      fun z ↦ (Φ (fun i ↦ f i z) : EReal) := by
    ext z
    simp only [Φ, f, norm_pairAt_eq_gradMag]
  rw [hsum_fun, ← TauCeti.mem_subdifferential_topDualPairing_toDual_iff,
    TauCeti.subdifferential_comp_eq hf_conv hf_cont hΦ_conv hnonneg]
  simp only [Set.mem_ofPred_eq, hΦ_sub, mem_singleton_iff]
  constructor
  · rintro ⟨α, xStar, rfl, hxStar, hsum⟩
    let r : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (xStar i)
    have hr_sub (i : Fin n) : r i ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f i z : EReal)) x := by
      rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff]
      simpa [r] using hxStar i
    have hex_u : ∀ i : Fin n, ∃ u : EuclideanSpace ℝ (Fin 2),
        u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (‖z‖ : EReal)) (pairAt D_h D_v i x) ∧
        (pairAt D_h D_v i).adjoint u = r i := by
      intro i
      have h := hr_sub i
      rw [subdifferential_norm_comp_pairAt_eq] at h
      exact h
    choose u hu_sub hu_adj using hex_u
    let g : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
      WithLp.toLp 2 (Sum.elim (fun i ↦ u i 0) (fun i ↦ u i 1))
    refine ⟨g, ?_, fun i ↦ ?_⟩
    · apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [hsum]
      have h_lhs : ∑ i : Fin n, w i • xStar i =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∑ i : Fin n, w i • r i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
      rw [h_lhs]
      congr 1
      have hu_eq (i : Fin n) : u i = WithLp.toLp 2
          fun j : Fin 2 ↦ if j = 0 then g (Sum.inl i) else g (Sum.inr i) := by
        ext j; fin_cases j <;> simp [g]
      rw [← sum_smul_adjoint_pairAt_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hu_eq i, hu_adj i]
    · have hcond := (mem_subdifferential_norm_pairAt_iff D_h D_v i x (u i)).1 (hu_sub i)
      simpa [g] using hcond
  · rintro ⟨g, rfl, hg⟩
    let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦
      WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then g (Sum.inl i) else g (Sum.inr i)
    let xStar : Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fun i ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((pairAt D_h D_v i).adjoint (u i))
    refine ⟨fun i ↦ w i, xStar, rfl, fun i ↦ ?_, ?_⟩
    · rw [TauCeti.mem_subdifferential_topDualPairing_toDual_iff,
        subdifferential_norm_comp_pairAt_eq]
      refine ⟨u i, (mem_subdifferential_norm_pairAt_iff D_h D_v i x (u i)).2 ?_, rfl⟩
      simpa [u] using hg i
    · rw [← sum_smul_adjoint_pairAt_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]

/-- Exact subdifferential characterization of isotropic `tvFunctional` via `(gradOp D_h D_v)†`
and pixelwise Euclidean unit-disk dual fields `g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1` at
flat pixels. -/
theorem mem_subdifferential_tvFunctional_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (tvFunctional D_h D_v z : EReal)) x ↔
      ∃ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        v = (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g ∧
        ∀ i : Fin n,
          (gradMag D_h D_v x i ≠ 0 →
            g (Sum.inl i) = D_h x i / gradMag D_h D_v x i ∧
            g (Sum.inr i) = D_v x i / gradMag D_h D_v x i) ∧
          (gradMag D_h D_v x i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1) := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
  have hfun : (fun z ↦ (tvFunctional D_h D_v z : EReal)) =
      fun z ↦ ((∑ i : Fin n, w i * gradMag D_h D_v z i : ℝ) : EReal) := by
    ext z
    simp [tvFunctional_def, w]
  have hdiag (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : diagWeightOp w g = g := by
    ext j
    rcases j with i | i <;> simp [diagWeightOp_apply_inl, diagWeightOp_apply_inr, w]
  rw [hfun, mem_subdifferential_sum_mul_gradMag_iff D_h D_v (fun _ ↦ zero_le_one) x v]
  simp only [hdiag]

/-- Exact subdifferential characterization of `weightedTVReg` for all `0 < η`, applying
`diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y))` inside `(gradOp D_h D_v)†`. -/
theorem mem_subdifferential_weightedTVReg_iff {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (weightedTVReg D_h D_v η p Ψ y z : EReal)) x ↔
      ∃ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        v = (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
            (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) ∧
        ∀ i : Fin n,
          (gradMag D_h D_v x i ≠ 0 →
            g (Sum.inl i) = D_h x i / gradMag D_h D_v x i ∧
            g (Sum.inr i) = D_v x i / gradMag D_h D_v x i) ∧
          (gradMag D_h D_v x i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1) := by
  have hfun : (fun z ↦ (weightedTVReg D_h D_v η p Ψ y z : EReal)) =
      fun z ↦ ((∑ i : Fin n,
        adaptiveWeights D_h D_v η p (Ψ y) i * gradMag D_h D_v z i : ℝ) : EReal) := by
    ext z
    simp [weightedTVReg_def]
  rw [hfun]
  exact mem_subdifferential_sum_mul_gradMag_iff D_h D_v
    (adaptiveWeights_nonneg D_h D_v hη p (Ψ y)) x v

end TVSubdifferential

/-! ### Fidelity Subdifferential and Objective Sum Rule -/

section ObjectiveSubdifferential

private lemma convexOn_sq_norm_sub {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖K z - y‖ ^ 2) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hmap : K (a • x₁ + b • x₂) - y = a • (K x₁ - y) + b • (K x₂ - y) := by
    calc
      K (a • x₁ + b • x₂) - y = a • K x₁ + b • K x₂ - (a + b) • y := by
        rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (K x₁ - y) + b • (K x₂ - y) := by
        simp only [add_smul, smul_sub]; abel
  dsimp only
  rw [hmap]
  have hnorm : ‖a • (K x₁ - y) + b • (K x₂ - y)‖ ≤ a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq_mono :
      ‖a • (K x₁ - y) + b • (K x₂ - y)‖ ^ 2 ≤ (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsub : (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 =
      a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 - a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by
    calc
      (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2
          = a ^ 2 * ‖K x₁ - y‖ ^ 2 + 2 * a * b * ‖K x₁ - y‖ * ‖K x₂ - y‖ +
              b ^ 2 * ‖K x₂ - y‖ ^ 2 := by ring
      _ = (a + b) * a * ‖K x₁ - y‖ ^ 2 + (a + b) * b * ‖K x₂ - y‖ ^ 2 -
            a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by ring
      _ = a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 -
            a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by rw [hab]; ring
  simp only [smul_eq_mul] at *
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖K x₁ - y‖ - ‖K x₂ - y‖))]

private lemma nonempty_subdifferential_weightedTVReg {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (weightedTVReg D_h D_v η p Ψ y z : EReal)) x).Nonempty := by
  let g : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 (Sum.elim
    (fun i ↦ if gradMag D_h D_v x i = 0 then 0 else D_h x i / gradMag D_h D_v x i)
    (fun i ↦ if gradMag D_h D_v x i = 0 then 0 else D_v x i / gradMag D_h D_v x i))
  refine ⟨(LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
      (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g), ?_⟩
  rw [mem_subdifferential_weightedTVReg_iff D_h D_v hη p Ψ y]
  refine ⟨g, rfl, fun i ↦ ?_⟩
  have hgl : g (Sum.inl i) =
      if gradMag D_h D_v x i = 0 then 0 else D_h x i / gradMag D_h D_v x i := rfl
  have hgr : g (Sum.inr i) =
      if gradMag D_h D_v x i = 0 then 0 else D_v x i / gradMag D_h D_v x i := rfl
  rw [hgl, hgr]
  by_cases h0 : gradMag D_h D_v x i = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact ⟨fun hne ↦ False.elim (hne h0), fun _ ↦ by norm_num⟩
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun heq ↦ False.elim (h0 heq)⟩

/-- Singleton subdifferential `{2 • K† (K x - y)}` of the least-squares fidelity term
`z ↦ ‖K z - y‖ ^ 2`. -/
theorem subdifferential_fidelity_eq {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (‖K z - y‖ ^ 2 : EReal)) x =
      {2 • (LinearMap.toContinuousLinearMap K).adjoint (K x - y)} := by
  have hcoe : (fun z ↦ (‖K z - y‖ ^ 2 : EReal)) =
      fun z ↦ ((‖K z - y‖ ^ 2 : ℝ) : EReal) := by
    ext z
    exact (EReal.coe_pow ‖K z - y‖ 2).symm
  rw [hcoe]
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, mem_singleton_iff]
  set g₀ : EuclideanSpace ℝ (Fin n) := 2 • (LinearMap.toContinuousLinearMap K).adjoint (K x - y)
  have hsq (z : EuclideanSpace ℝ (Fin n)) :
      ‖K z - y‖ ^ 2 =
        ‖K x - y‖ ^ 2 + innerₗ (EuclideanSpace ℝ (Fin n)) (z - x) g₀ +
          ‖K (z - x)‖ ^ 2 := by
    have hsplit : K z - y = (K x - y) + K (z - x) := by
      rw [map_sub]; abel
    rw [hsplit, norm_add_sq_real]
    have hin : ⟪K x - y, K (z - x)⟫ =
        (1 / 2 : ℝ) * innerₗ (EuclideanSpace ℝ (Fin n)) (z - x) g₀ := by
      dsimp only [g₀]
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, innerₗ_apply_apply, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, LinearMap.coe_toContinuousLinearMap',
        real_inner_comm]
      ring
    linarith
  constructor
  · intro hv
    have hle : ∀ w : EuclideanSpace ℝ (Fin n),
        innerₗ (EuclideanSpace ℝ (Fin n)) w (v - g₀) ≤ 0 := by
      intro w
      by_cases hw : K w = 0
      · have h1 := hv (x + w)
        rw [add_sub_cancel_left, hsq (x + w), add_sub_cancel_left, hw, norm_zero,
          zero_pow two_ne_zero, add_zero] at h1
        rw [map_sub]
        linarith
      · have hKw_pos : 0 < ‖K w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let t : ℝ := ε / ‖K w‖ ^ 2
        have ht_pos : 0 < t := div_pos hε hKw_pos
        have h1 := hv (x + t • w)
        rw [add_sub_cancel_left, hsq (x + t • w), add_sub_cancel_left] at h1
        have hlin_v : innerₗ (EuclideanSpace ℝ (Fin n)) (t • w) v =
            t * innerₗ (EuclideanSpace ℝ (Fin n)) w v := by
          simp
        have hlin_g : innerₗ (EuclideanSpace ℝ (Fin n)) (t • w) g₀ =
            t * innerₗ (EuclideanSpace ℝ (Fin n)) w g₀ := by
          simp
        have hnorm_t : ‖K (t • w)‖ ^ 2 = t ^ 2 * ‖K w‖ ^ 2 := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
        rw [hlin_v, hlin_g, hnorm_t] at h1
        have hmul : t * innerₗ (EuclideanSpace ℝ (Fin n)) w (v - g₀) ≤
            t * (t * ‖K w‖ ^ 2) := by
          rw [map_sub]; linarith
        have hdiv := le_of_mul_le_mul_left hmul ht_pos
        have htsq : t * ‖K w‖ ^ 2 = ε := by
          dsimp [t]; field_simp [hKw_pos.ne']
        linarith
    have hzero : v - g₀ = 0 := by
      have hself := hle (v - g₀)
      rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hself
      exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (v - g₀)]) (norm_nonneg _))
    exact sub_eq_zero.1 hzero
  · rintro rfl z
    rw [hsq z]
    linarith [sq_nonneg ‖K (z - x)‖]

/-- Subdifferential sum rule for `weightedTVObj` when `0 < η` and `0 ≤ lam`. -/
theorem subdifferential_weightedTVObj_eq {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (weightedTVObj K D_h D_v η p lam Ψ y z : EReal)) x =
      {v | ∃ r ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (weightedTVReg D_h D_v η p Ψ y z : EReal)) x,
        v = 2 • (LinearMap.toContinuousLinearMap K).adjoint (K x - y) + lam • r} := by
  let f : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ (‖K z - y‖ ^ 2 : EReal)
  let g : EuclideanSpace ℝ (Fin n) → EReal :=
    fun z ↦ ((lam * weightedTVReg D_h D_v η p Ψ y z : ℝ) : EReal)
  have hf_coe : f = fun z ↦ ((‖K z - y‖ ^ 2 : ℝ) : EReal) := by
    ext z
    exact (EReal.coe_pow ‖K z - y‖ 2).symm
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2} := by
    rw [hf_coe]
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_sq_norm_sub K y)
  have hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | g q.1 ≤ q.2} := by
    simpa [g] using TauCeti.convexOn_iff_convex_epigraph_ite.1
      ((convexOn_weightedTVReg D_h D_v hη p Ψ y).smul hlam)
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin n), f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M := by
    rw [hf_coe]
    refine ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _,
      lam * weightedTVReg D_h D_v η p Ψ y x + 1, ?_⟩
    have hcont : Continuous fun w ↦ lam * weightedTVReg D_h D_v η p Ψ y w :=
      continuous_const.mul (continuous_weightedTVReg D_h D_v η p Ψ y)
    exact (hcont.continuousAt.eventually
      (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
  have hsum_fun : (fun z ↦ (weightedTVObj K D_h D_v η p lam Ψ y z : EReal)) = f + g := by
    ext z
    simp only [f, g, Pi.add_apply, weightedTVObj_def, EReal.coe_add, EReal.coe_pow]
  have hadd := TauCeti.subdifferential_innerₗ_add_eq hf_conv hg_conv
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x
  rw [hsum_fun, hadd, subdifferential_fidelity_eq]
  have hscale : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g x =
      {s | ∃ r ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (weightedTVReg D_h D_v η p Ψ y z : EReal)) x, s = lam • r} := by
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · have hzero : g = fun _ ↦ ((0 : ℝ) : EReal) := by ext z; simp [g]
      rw [hzero, subdifferential_innerₗ_zero]
      obtain ⟨r₀, hr₀⟩ := nonempty_subdifferential_weightedTVReg D_h D_v hη p Ψ y x
      ext s
      simp only [mem_singleton_iff, Set.mem_ofPred_eq, zero_smul]
      exact ⟨fun hs ↦ ⟨r₀, hr₀, hs⟩, fun ⟨_, _, hs⟩ ↦ hs⟩
    · ext s
      simp only [g, Set.mem_ofPred_eq]
      rw [TauCeti.mem_subdifferential_coe_iff]
      constructor
      · intro hs
        refine ⟨lam⁻¹ • s, ?_, (smul_inv_smul₀ hlam_pos.ne' s).symm⟩
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro z
        have h1 := hs z
        rw [innerₗ_apply_apply, real_inner_smul_right]
        rw [innerₗ_apply_apply] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam_pos.le)
        have hl : lam⁻¹ * (lam * weightedTVReg D_h D_v η p Ψ y x + ⟪z - x, s⟫) =
            weightedTVReg D_h D_v η p Ψ y x + lam⁻¹ * ⟪z - x, s⟫ := by
          field_simp [hlam_pos.ne']
        have hr : lam⁻¹ * (lam * weightedTVReg D_h D_v η p Ψ y z) =
            weightedTVReg D_h D_v η p Ψ y z := by
          field_simp [hlam_pos.ne']
        linarith
      · rintro ⟨r, hr, rfl⟩ z
        rw [TauCeti.mem_subdifferential_coe_iff] at hr
        have h1 := hr z
        rw [innerₗ_apply_apply] at h1 ⊢
        rw [real_inner_smul_right]
        have hmul := mul_le_mul_of_nonneg_left h1 hlam_pos.le
        linarith
  ext v
  simp only [Set.mem_add, mem_singleton_iff, Set.mem_ofPred_eq, hscale]
  constructor
  · rintro ⟨_, rfl, s, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, rfl, lam • r, ⟨r, hr, rfl⟩, rfl⟩

end ObjectiveSubdifferential

/-! ### Normal Cone of `nonnegCone` and First-Order KKT Optimality -/

section OptimalityConditions

/-- Coordinatewise characterization of `innerFrechetNormalCone (nonnegCone n) x`:
`ν` is normal to `nonnegCone n` at `x` iff `x ∈ nonnegCone n`, every `ν i ≤ 0`, and `ν i = 0`
whenever `0 < x i`. -/
theorem mem_innerFrechetNormalCone_nonnegCone_iff {n : ℕ}
    {x ν : EuclideanSpace ℝ (Fin n)} :
    ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone n) x ↔
      x ∈ nonnegCone n ∧ ∀ i : Fin n, ν i ≤ 0 ∧ (0 < x i → ν i = 0) := by
  by_cases hx : x ∈ nonnegCone n
  · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_nonnegCone n) hx]
    simp only [hx, true_and, innerSL_apply_apply]
    constructor
    · intro h i
      have hle : ν i ≤ 0 := by
        let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = i then x i + 1 else x j
        have hz : z ∈ nonnegCone n := by
          intro j
          by_cases hj : j = i
          · subst hj; simp only [z, ↓reduceIte]; linarith [hx j]
          · simp [z, hj, hx j]
        have h1 := h z hz
        rw [PiLp.inner_apply] at h1
        have hsum : ∑ j : Fin n, inner ℝ (ν j) ((z - x) j) = ν i := by
          rw [Finset.sum_eq_single i]
          · simp [z]
          · intro j _ hj; simp [z, hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        linarith
      refine ⟨hle, fun hpos ↦ ?_⟩
      let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = i then 0 else x j
      have hz : z ∈ nonnegCone n := by
        intro j
        by_cases hj : j = i <;> simp [z, hj, hx j]
      have h1 := h z hz
      rw [PiLp.inner_apply] at h1
      have hsum : ∑ j : Fin n, inner ℝ (ν j) ((z - x) j) = -(x i * ν i) := by
        rw [Finset.sum_eq_single i]
        · simp [z, RCLike.inner_apply]
        · intro j _ hj; simp [z, hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hmul_nonneg : 0 ≤ x i * ν i := by linarith
      exact le_antisymm hle (nonneg_of_mul_nonneg_right hmul_nonneg hpos)
    · intro h z hz
      rw [PiLp.inner_apply]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [PiLp.sub_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
      rcases (hx i).eq_or_lt with hxi0 | hxi_pos
      · rw [← hxi0, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hz i) (h i).1
      · rw [(h i).2 hxi_pos, mul_zero, map_zero]
  · refine ⟨fun h ↦ False.elim (hx ?_), fun h ↦ False.elim (hx h.1)⟩
    exact (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 h).1

/-- Full first-order KKT optimality equivalence for `xStar ∈ minimizerSet` when `0 < η` and
`0 ≤ lam`, pairing the normal cone multiplier `ν ∈ innerFrechetNormalCone (nonnegCone n) xStar`
with `diagWeightOp` inside `(gradOp D_h D_v)†`. -/
theorem mem_minimizerSet_iff_exists_gradDual_normalCone {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ minimizerSet K D_h D_v η p lam Ψ y ↔
      xStar ∈ nonnegCone n ∧
        ∃ (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (ν : EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin n,
            (gradMag D_h D_v xStar i ≠ 0 →
              g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
              g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
            (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1)) ∧
          ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone n) xStar ∧
          2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
            lam • (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
              (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + ν = 0 := by
  classical
  rw [mem_minimizerSet_iff]
  constructor
  · rintro ⟨hxStar, hmin⟩
    refine ⟨hxStar, ?_⟩
    let ind : EuclideanSpace ℝ (Fin n) → EReal :=
      fun z ↦ if z ∈ nonnegCone n then ((0 : ℝ) : EReal) else ⊤
    let objE : EuclideanSpace ℝ (Fin n) → EReal :=
      fun z ↦ (weightedTVObj K D_h D_v η p lam Ψ y z : EReal)
    have hind_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | ind p.1 ≤ p.2} := by
      have hconst : ConvexOn ℝ (nonnegCone n) (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) :=
        convexOn_const 0 (convex_nonnegCone n)
      exact TauCeti.convexOn_iff_convex_epigraph_ite.1 hconst
    have hobj_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | objE q.1 ≤ q.2} := by
      simpa [objE] using TauCeti.convexOn_iff_convex_epigraph_ite.1
        (convexOn_weightedTVObj K D_h D_v hη p hlam Ψ y)
    have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin n), ind x₀ ≠ ⊤ ∧ objE x₀ ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, objE w ≤ M := by
      refine ⟨xStar, ?_, EReal.coe_ne_top _,
        weightedTVObj K D_h D_v η p lam Ψ y xStar + 1, ?_⟩
      · dsimp only [ind]; rw [ite_eq_left hxStar]; exact EReal.coe_ne_top 0
      · exact ((continuous_weightedTVObj K D_h D_v η p lam Ψ y).continuousAt.eventually
          (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
    have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (ind + objE) xStar := by
      rw [TauCeti.mem_subdifferential_iff]
      have hind_xStar : ind xStar = 0 := ite_eq_left hxStar
      refine ⟨by dsimp only [Pi.add_apply]; rw [hind_xStar, zero_add]; exact EReal.coe_ne_bot _,
        by dsimp only [Pi.add_apply]; rw [hind_xStar, zero_add]; exact EReal.coe_ne_top _,
        fun z ↦ ?_⟩
      dsimp only [Pi.add_apply]
      rw [hind_xStar, zero_add, innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero]
      by_cases hz : z ∈ nonnegCone n
      · have hind_z : ind z = 0 := ite_eq_left hz
        rw [hind_z, zero_add, EReal.coe_le_coe_iff]
        exact hmin hz
      · have hind_z : ind z = ⊤ := ite_eq_right hz
        rw [hind_z, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    have hsum := TauCeti.subdifferential_innerₗ_add_eq hind_conv hobj_conv
      (fun z ↦ by dsimp only [ind]; split_ifs <;> simp)
      (fun _ ↦ EReal.coe_ne_bot _) hqual xStar
    rw [hsum, Set.mem_add] at hzero_mem
    rcases hzero_mem with ⟨ν, hν_sub, q, hq_sub, hsum0⟩
    have hν : ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone n) xStar := by
      dsimp only [ind] at hν_sub
      rw [TauCeti.mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ (Fin n)))
        (u := fun _ ↦ (0 : ℝ)) hxStar] at hν_sub
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_nonnegCone n) hxStar]
      intro z hz
      have h1 := hν_sub z hz
      rw [innerₗ_apply_apply, real_inner_comm] at h1
      simpa [innerSL_apply_apply] using h1
    rw [subdifferential_weightedTVObj_eq K D_h D_v hη hlam p Ψ y xStar] at hq_sub
    rcases hq_sub with ⟨r, hr, rfl⟩
    rw [mem_subdifferential_weightedTVReg_iff D_h D_v hη p Ψ y] at hr
    rcases hr with ⟨g, rfl, hg⟩
    refine ⟨g, ν, hg, hν, ?_⟩
    rw [add_comm, hsum0]
  · rintro ⟨hxStar, g, ν, hg, hν, hkkt⟩
    refine ⟨hxStar, fun z hz ↦ ?_⟩
    have hr : (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
        (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun w ↦ (weightedTVReg D_h D_v η p Ψ y w : EReal)) xStar :=
      (mem_subdifferential_weightedTVReg_iff D_h D_v hη p Ψ y).2 ⟨g, rfl, hg⟩
    let q : EuclideanSpace ℝ (Fin n) :=
      2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
        lam • (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
          (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g)
    have hq : q ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun w ↦ (weightedTVObj K D_h D_v η p lam Ψ y w : EReal)) xStar := by
      rw [subdifferential_weightedTVObj_eq K D_h D_v hη hlam p Ψ y xStar]
      exact ⟨_, hr, rfl⟩
    rw [TauCeti.mem_subdifferential_coe_iff] at hq
    have hqz := hq z
    have hq_eq : q = -ν := eq_neg_of_add_eq_zero_left hkkt
    have hν_ineq : ⟪ν, z - xStar⟫ ≤ 0 := by
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_nonnegCone n) hxStar] at hν
      simpa [innerSL_apply_apply] using hν z hz
    rw [hq_eq, innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hqz
    exact (le_add_of_nonneg_right (neg_nonneg.2 hν_ineq)).trans hqz

/-- Scaled first-order KKT condition for `0 < η` and `0 < lam`, relating
`(gradOp D_h D_v)† (diagWeightOp w g) + ν` to `-(2 / lam) • K† (K xStar - y)` with
`ν ∈ innerFrechetNormalCone (nonnegCone n) xStar`. -/
theorem exists_gradDual_normalCone_of_mem_minimizerSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ minimizerSet K D_h D_v η p lam Ψ y) :
    ∃ (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (ν : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n,
        (gradMag D_h D_v xStar i ≠ 0 →
          g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
          g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
        (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1)) ∧
      ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone n) xStar ∧
      (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
          (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + ν =
        -(2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) := by
  obtain ⟨_, g, ν₀, hg, hν₀, hkkt⟩ :=
    (mem_minimizerSet_iff_exists_gradDual_normalCone K D_h D_v hη hlam.le p Ψ y).1 hxStar
  refine ⟨g, lam⁻¹ • ν₀, hg,
    VariationalAnalysis.smul_mem_innerFrechetNormalCone (inv_nonneg.2 hlam.le) hν₀, ?_⟩
  have hscaled : lam⁻¹ • (2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
      lam • (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
        (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + ν₀) = 0 := by
    rw [hkkt, smul_zero]
  simp only [smul_add, smul_smul] at hscaled
  have hlam_inv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
  rw [hlam_inv, one_smul] at hscaled
  have h2 : lam⁻¹ • (2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y)) =
      (2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, div_eq_mul_inv, mul_comm, Nat.cast_ofNat]
  rw [h2] at hscaled
  have heq : (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
      (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + lam⁻¹ • ν₀ =
      -((2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y)) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
            (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + lam⁻¹ • ν₀ +
          (2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y)
          = (2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
            (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
              (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + lam⁻¹ • ν₀ := by abel
      _ = 0 := hscaled
  simpa [neg_smul] using heq

/-- Interior KKT specialization for `0 < η` and `0 < lam`: when `0 < xStar i` for all `i`,
the normal cone multiplier vanishes and `D† (diagWeightOp w g) = -(2 / lam) • K† (K xStar - y)`. -/
theorem exists_gradDual_eq_of_mem_minimizerSet_of_pos {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ minimizerSet K D_h D_v η p lam Ψ y)
    (hpos : ∀ i : Fin n, 0 < xStar i) :
    ∃ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      (∀ i : Fin n,
        (gradMag D_h D_v xStar i ≠ 0 →
          g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
          g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
        (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1)) ∧
      (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
          (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) =
        -(2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) := by
  obtain ⟨g, ν, hg, hν, heq⟩ :=
    exists_gradDual_normalCone_of_mem_minimizerSet K D_h D_v hη hlam p Ψ y hxStar
  have hν0 : ν = 0 := by
    ext i
    exact ((mem_innerFrechetNormalCone_nonnegCone_iff.1 hν).2 i).2 (hpos i)
  rw [hν0, add_zero] at heq
  exact ⟨g, hg, heq⟩

end OptimalityConditions

/-! ### Uniqueness under Strict Dual Certificate -/

section Uniqueness

private lemma dot_le_sqrt_of_sq_add_sq_le_one {a b c d : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) :
    a * c + b * d ≤ √(c ^ 2 + d ^ 2) := by
  have hcs : (a * c + b * d) ^ 2 ≤ c ^ 2 + d ^ 2 := by
    have h1 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a * d - b * c)]
    exact h1.trans (mul_le_of_le_one_left (add_nonneg (sq_nonneg c) (sq_nonneg d)) hab)
  have hsq : (a * c + b * d) ^ 2 ≤ (√(c ^ 2 + d ^ 2)) ^ 2 := by
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg c) (sq_nonneg d))]
  by_contra hgt
  push Not at hgt
  have hsqrt_nn : 0 ≤ √(c ^ 2 + d ^ 2) := Real.sqrt_nonneg _
  nlinarith

private lemma dot_lt_sqrt_of_sq_add_sq_lt_one {a b c d : ℝ}
    (hab : a ^ 2 + b ^ 2 < 1) (hcd : 0 < √(c ^ 2 + d ^ 2)) :
    a * c + b * d < √(c ^ 2 + d ^ 2) := by
  have hcd_pos : 0 < c ^ 2 + d ^ 2 := by
    by_contra hle
    push Not at hle
    have hsq0 : c ^ 2 + d ^ 2 = 0 := le_antisymm hle (add_nonneg (sq_nonneg c) (sq_nonneg d))
    rw [hsq0, Real.sqrt_zero] at hcd
    exact lt_irrefl 0 hcd
  have hcs : (a * c + b * d) ^ 2 < (√(c ^ 2 + d ^ 2)) ^ 2 := by
    have h1 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a * d - b * c)]
    have h2 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) < 1 * (c ^ 2 + d ^ 2) :=
      mul_lt_mul_of_pos_right hab hcd_pos
    rw [Real.sq_sqrt hcd_pos.le]
    linarith
  by_contra hle
  push Not at hle
  have hsqrt_nn : 0 ≤ √(c ^ 2 + d ^ 2) := Real.sqrt_nonneg _
  nlinarith

/-- Uniqueness of minimizers under `ker K ⊓ constGradSubspace D_h D_v xStar = ⊥` and a strict
dual certificate (`g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 < 1` at flat pixels plus constrained KKT
optimality with normal-cone multiplier `ν`). -/
theorem eq_of_mem_minimizerSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ minimizerSet K D_h D_v η p lam Ψ y)
    (hkerS : LinearMap.ker K ⊓ constGradSubspace D_h D_v xStar = ⊥)
    (hcert : ∃ (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (ν : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n,
        (gradMag D_h D_v xStar i ≠ 0 →
          g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
          g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
        (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 < 1)) ∧
      ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone n) xStar ∧
      2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
        lam • (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
          (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + ν = 0)
    {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : x' ∈ minimizerSet K D_h D_v η p lam Ψ y) :
    x' = xStar := by
  have hkerK : x' - xStar ∈ LinearMap.ker K :=
    sub_mem_ker_of_mem_minimizerSet K D_h D_v hη hlam.le p Ψ y hx' hxStar
  by_cases hx'S : x' ∈ constGradSubspace D_h D_v xStar
  · have hsubS : x' - xStar ∈ constGradSubspace D_h D_v xStar :=
      (constGradSubspace D_h D_v xStar).sub_mem hx'S (self_mem_constGradSubspace D_h D_v xStar)
    have hbot : x' - xStar ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      rw [← hkerS]
      exact ⟨hkerK, hsubS⟩
    exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hbot)
  · exfalso
    rw [mem_constGradSubspace_iff] at hx'S
    push Not at hx'S
    rcases hx'S with ⟨i₀, hi₀_star, hi₀_x'⟩
    rw [mem_zeroGradIndices_iff] at hi₀_star
    have hi₀_pos : 0 < gradMag D_h D_v x' i₀ :=
      lt_of_le_of_ne (gradMag_nonneg D_h D_v x' i₀) (Ne.symm hi₀_x')
    rcases hcert with ⟨g, ν, hg, hν, hkkt⟩
    set w : EuclideanSpace ℝ (Fin n) := adaptiveWeights D_h D_v η p (Ψ y)
    let Dg : EuclideanSpace ℝ (Fin n) :=
      (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint (diagWeightOp w g)
    have hDg_diff : ⟪Dg, xStar - x'⟫ ≤ 0 := by
      have hlamDg : lam • Dg =
          -(2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y)) - ν := by
        calc
          lam • Dg = (2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
                lam • Dg + ν) -
              2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) - ν := by abel
          _ = 0 - 2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) - ν := by
              rw [hkkt]
          _ = -(2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y)) - ν := by abel
      have hK_diff :
          ⟪(LinearMap.toContinuousLinearMap K).adjoint (K xStar - y), xStar - x'⟫ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap']
        have hK0 : K (xStar - x') = 0 := by
          rw [map_sub, sub_eq_zero]
          have := (LinearMap.mem_ker.1 hkerK)
          rw [map_sub, sub_eq_zero] at this
          exact this.symm
        rw [hK0, inner_zero_right]
      have hν_diff : 0 ≤ ⟪ν, xStar - x'⟫ := by
        have hxStar_mem : xStar ∈ nonnegCone n :=
          (mem_minimizerSet_iff K D_h D_v η p lam Ψ y).1 hxStar |>.1
        have hx'_mem : x' ∈ nonnegCone n :=
          (mem_minimizerSet_iff K D_h D_v η p lam Ψ y).1 hx' |>.1
        rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
          VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_nonnegCone n) hxStar_mem]
          at hν
        have h1 := hν x' hx'_mem
        simp only [innerSL_apply_apply] at h1
        rw [← neg_sub xStar x', inner_neg_right] at h1
        linarith
      have hK_diff2 :
          ⟪(2 : ℕ) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y), xStar - x'⟫ =
            0 := by
        rw [← Nat.cast_smul_eq_nsmul ℝ 2, real_inner_smul_left, hK_diff, mul_zero]
      have hmul_le : lam * ⟪Dg, xStar - x'⟫ ≤ 0 := by
        rw [← real_inner_smul_left, hlamDg, inner_sub_left, inner_neg_left, hK_diff2,
          neg_zero, zero_sub]
        linarith
      rcases mul_nonpos_iff.1 hmul_le with ⟨_, hle0⟩ | ⟨hlam_le, _⟩
      · exact hle0
      · exact False.elim (not_lt.2 hlam_le hlam)
    have hDg_xStar : ⟪Dg, xStar⟫ = weightedTVReg D_h D_v η p Ψ y xStar := by
      rw [inner_adjoint_gradOp_left, weightedTVReg_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagWeightOp_apply_inl, diagWeightOp_apply_inr]
      by_cases h0 : gradMag D_h D_v xStar i = 0
      · obtain ⟨hdh, hdv⟩ := (gradMag_eq_zero_iff D_h D_v).1 h0
        simp [hdh, hdv]
      · obtain ⟨hg1, hg2⟩ := (hg i).1 h0
        rw [hg1, hg2]
        have hr_sq : gradMag D_h D_v xStar i ^ 2 = D_h xStar i ^ 2 + D_v xStar i ^ 2 := by
          rw [gradMag_apply, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hid : w i * (D_h xStar i / gradMag D_h D_v xStar i) * D_h xStar i +
            w i * (D_v xStar i / gradMag D_h D_v xStar i) * D_v xStar i =
            w i * ((D_h xStar i ^ 2 + D_v xStar i ^ 2) / gradMag D_h D_v xStar i) := by
          field_simp [h0]
        rw [hid, ← hr_sq, sq, mul_div_cancel_right₀ _ h0]
    have hR_eq : weightedTVReg D_h D_v η p Ψ y xStar = weightedTVReg D_h D_v η p Ψ y x' :=
      weightedTVReg_eq_of_mem_minimizerSet K D_h D_v hη hlam p Ψ y hxStar hx'
    have hR_le_Dg : weightedTVReg D_h D_v η p Ψ y x' ≤ ⟪Dg, x'⟫ := by
      rw [inner_sub_right] at hDg_diff
      linarith
    have hsq_le : ∀ i : Fin n, g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1 := by
      intro i
      by_cases h0 : gradMag D_h D_v xStar i = 0
      · exact ((hg i).2 h0).le
      · obtain ⟨hg1, hg2⟩ := (hg i).1 h0
        rw [hg1, hg2]
        have hr_sq : gradMag D_h D_v xStar i ^ 2 = D_h xStar i ^ 2 + D_v xStar i ^ 2 := by
          rw [gradMag_apply, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hid : (D_h xStar i / gradMag D_h D_v xStar i) ^ 2 +
            (D_v xStar i / gradMag D_h D_v xStar i) ^ 2 =
            (D_h xStar i ^ 2 + D_v xStar i ^ 2) / gradMag D_h D_v xStar i ^ 2 := by
          field_simp [h0]
        rw [hid, ← hr_sq, div_self (pow_ne_zero 2 h0)]
    have hDg_lt_R : ⟪Dg, x'⟫ < weightedTVReg D_h D_v η p Ψ y x' := by
      rw [inner_adjoint_gradOp_left, weightedTVReg_def]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rw [diagWeightOp_apply_inl, diagWeightOp_apply_inr, gradMag_apply]
        have hdot := dot_le_sqrt_of_sq_add_sq_le_one (c := D_h x' i) (d := D_v x' i) (hsq_le i)
        have hmul : w i * (g (Sum.inl i) * D_h x' i + g (Sum.inr i) * D_v x' i) ≤
            w i * √(D_h x' i ^ 2 + D_v x' i ^ 2) :=
          mul_le_mul_of_nonneg_left hdot (adaptiveWeights_nonneg D_h D_v hη p (Ψ y) i)
        linarith
      · rw [diagWeightOp_apply_inl, diagWeightOp_apply_inr, gradMag_apply]
        have hpos_w : 0 < w i₀ := adaptiveWeights_pos D_h D_v hη p (Ψ y) i₀
        have hstrict := (hg i₀).2 hi₀_star
        have hpos_sq : 0 < √(D_h x' i₀ ^ 2 + D_v x' i₀ ^ 2) := by
          simpa [gradMag_apply] using hi₀_pos
        have hdot := dot_lt_sqrt_of_sq_add_sq_lt_one hstrict hpos_sq
        have hmul : w i₀ * (g (Sum.inl i₀) * D_h x' i₀ + g (Sum.inr i₀) * D_v x' i₀) <
            w i₀ * √(D_h x' i₀ ^ 2 + D_v x' i₀ ^ 2) :=
          mul_lt_mul_of_pos_left hdot hpos_w
        linarith
    linarith

/-- Singleton characterization `minimizerSet = {xStar}` under
`ker K ⊓ constGradSubspace D_h D_v xStar = ⊥` and a strict dual certificate. -/
theorem minimizerSet_eq_singleton {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ minimizerSet K D_h D_v η p lam Ψ y)
    (hkerS : LinearMap.ker K ⊓ constGradSubspace D_h D_v xStar = ⊥)
    (hcert : ∃ (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (ν : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n,
        (gradMag D_h D_v xStar i ≠ 0 →
          g (Sum.inl i) = D_h xStar i / gradMag D_h D_v xStar i ∧
          g (Sum.inr i) = D_v xStar i / gradMag D_h D_v xStar i) ∧
        (gradMag D_h D_v xStar i = 0 → g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 < 1)) ∧
      ν ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegCone n) xStar ∧
      2 • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - y) +
        lam • (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
          (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y)) g) + ν = 0) :
    minimizerSet K D_h D_v η p lam Ψ y = {xStar} :=
  Set.eq_singleton_iff_unique_mem.2
    ⟨hxStar, fun _ hx' ↦ eq_of_mem_minimizerSet K D_h D_v hη hlam p Ψ y hxStar hkerS hcert hx'⟩

end Uniqueness

end Papers.arxiv_2501_09845
