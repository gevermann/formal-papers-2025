module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Maronikolakis, "Simultaneous
   Approximation by Finite Blaschke Products and Bounded Universal Functions", arXiv:2511.06543,
   https://arxiv.org/abs/2511.06543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06543.HerglotzBoundary

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeApprox
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Theorems of Fisher and Carathéodory and Unimodular Simultaneous Approximation

This module proves Fisher's theorem on uniform approximation of unimodular continuous functions on
arclength-zero compact subsets $K \subseteq S^1$ by finite Blaschke products, and the simultaneous
approximation theorems on $K \subseteq S^1$ ($\mu_H^1(K) = 0$) and compact subsets
$L \subseteq B(0, 1)$ by a single finite Blaschke product, building on
`Papers.arxiv_2511_06543.HerglotzBoundary` (which also exports Carathéodory's theorem
`Papers.arxiv_2511_06543.exists_finiteBlaschke_approx_on_compact_disc`).

## Main declarations

- `Papers.arxiv_2511_06543.exists_finiteBlaschke_approx_on_circle`: Fisher's theorem on uniform
  approximation of unimodular $\varphi \in C(K, \mathbb{C})$ on compact subsets $K \subseteq S^1$
  of one-dimensional Hausdorff measure $0$ by finite Blaschke products.
- `Papers.arxiv_2511_06543.exists_finiteBlaschke_simul_approx_one`: simultaneous uniform
  approximation of unimodular $\varphi \in C(K, \mathbb{C})$ on $K \subseteq S^1$ ($\mu_H^1(K) = 0$)
  and the constant $1$ on compact $L \subseteq B(0, 1)$ by a finite Blaschke product.
- `Papers.arxiv_2511_06543.exists_finiteBlaschke_simul_approx_circle`: simultaneous uniform
  approximation of unimodular $\varphi \in C(K, \mathbb{C})$ on $K \subseteq S^1$ ($\mu_H^1(K) = 0$)
  and $f \in \mathcal{B}$ on compact $L \subseteq B(0, 1)$ by a finite Blaschke product.

## Source correspondence

- `Blaschke.tex`:
  - `\label{fisher_cont}` (`lines 144–147`): `exists_finiteBlaschke_approx_on_circle`.
  - `\label{caratheo}` (`lines 157–160`):
    `exists_finiteBlaschke_approx_on_compact_disc` (in `HerglotzBoundary.lean`).
  - `\label{sim_approx_circle}` (`lines 162–165`, `203–218`):
    `exists_finiteBlaschke_simul_approx_circle`.
  - `\label{simul_approx1}` (`lines 174–199`): `exists_finiteBlaschke_simul_approx_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Fisher's theorem on arclength-zero compact subsets of the unit circle -/

section FisherTheorem

private lemma exists_finiteBlaschke_approx_inv {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) {η : ℝ} (hη : 0 < η) :
    ∃ β : ℂ → ℂ, IsFiniteBlaschkeProduct β ∧ ∀ z : K, ‖β z.1 - (z.1)⁻¹‖ < η := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨blaschkeProduct 1 {0}, isFiniteBlaschkeProduct_iff.mpr
      ⟨1, {0}, isUnitDiscBlaschkeZeros_singleton.mpr (by simp), Multiset.singleton_ne_zero 0, rfl⟩,
      fun z ↦ False.elim z.2⟩
  obtain ⟨N, w, c, hN2, hw_inj, hw_K, hc_pos, hc_sum, hH_gt⟩ :=
    exists_herglotz_im_gt_on_measure_zero hK_sub hK_comp hK_null hK_ne (div_pos zero_lt_two hη)
  let D₀ : Polynomial ℂ := ∏ i : Fin N, (Polynomial.C (w i : ℂ) - Polynomial.X)
  let N₀ : Polynomial ℂ := ∑ i : Fin N,
    Polynomial.C (c i : ℂ) * (Polynomial.C (w i : ℂ) + Polynomial.X) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (w j : ℂ) - Polynomial.X)
  let P : Polynomial ℂ := N₀ - D₀
  let Q : Polynomial ℂ := N₀ + D₀
  let H : ℂ → ℂ := fun z ↦ ∑ i : Fin N, (c i : ℂ) * (((w i : ℂ) + z) / ((w i : ℂ) - z))
  have hD₀_eval : ∀ z : ℂ, D₀.eval z = ∏ i : Fin N, ((w i : ℂ) - z) := fun z ↦ by
    change Polynomial.evalRingHom z D₀ = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hN₀_eval : ∀ z : ℂ, N₀.eval z = ∑ i : Fin N,
      (c i : ℂ) * ((w i : ℂ) + z) * ∏ j ∈ Finset.univ.erase i, ((w j : ℂ) - z) := fun z ↦ by
    change Polynomial.evalRingHom z N₀ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_add, map_prod]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hN₀_wi : ∀ i : Fin N, N₀.eval (w i : ℂ) ≠ 0 := fun i ↦ by
    rw [hN₀_eval]
    rw [Finset.sum_eq_single i]
    · refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hc_pos i).ne') ?_) ?_
      · rw [← two_mul]; exact mul_ne_zero two_ne_zero (Circle.coe_ne_zero (w i))
      · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun h ↦ ?_
        exact (Finset.mem_erase.mp hj).1 (hw_inj (Subtype.ext h))
    · intro j _ hij
      have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hN₀_mul : ∀ {z : ℂ}, (∀ i : Fin N, (w i : ℂ) - z ≠ 0) → N₀.eval z = D₀.eval z * H z :=
    fun {z} hz_ne ↦ by
      rw [hN₀_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod : D₀.eval z =
          ((w i : ℂ) - z) * ∏ j ∈ Finset.univ.erase i, ((w j : ℂ) - z) := by
        rw [hD₀_eval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [hprod]
      field_simp [hz_ne i]
  have hH_re_nn : ∀ {z : ℂ}, ‖z‖ ≤ 1 → (∀ i : Fin N, (w i : ℂ) - z ≠ 0) → 0 ≤ (H z).re :=
    fun {z} hz1 _ ↦ by
      dsimp only [H]
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z)) (w i : ℂ)
      simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
        Circle.norm_coe, one_pow] at hp
      rw [← hp]
      exact mul_nonneg (hc_pos i).le
        (div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz1)) (sq_nonneg _))
  have hH_re_sph : ∀ {z : ℂ}, ‖z‖ = 1 → (∀ i : Fin N, (w i : ℂ) - z ≠ 0) → (H z).re = 0 :=
    fun {z} hz1 _ ↦ by
      dsimp only [H]
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z)) (w i : ℂ)
      simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
        Circle.norm_coe, hz1, one_pow, sub_self, zero_div] at hp
      rw [← hp, mul_zero]
  have hQ_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Q.eval z ≠ 0 := fun z hz ↦ by
    dsimp only [Q]; rw [Polynomial.eval_add]
    by_cases hex : ∃ i : Fin N, (w i : ℂ) - z = 0
    · obtain ⟨i, hi⟩ := hex
      have hzeq : z = (w i : ℂ) := (sub_eq_zero.mp hi).symm
      subst hzeq
      rw [hD₀_eval, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), add_zero]
      exact hN₀_wi i
    · push Not at hex
      have hD_ne : D₀.eval z ≠ 0 := by
        rw [hD₀_eval]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hex i
      rw [hN₀_mul hex, show D₀.eval z * H z + D₀.eval z = D₀.eval z * (H z + 1) by ring]
      refine mul_ne_zero hD_ne fun h0 ↦ ?_
      have hre := congrArg Complex.re h0
      simp only [add_re, one_re, zero_re] at hre
      linarith [hH_re_nn (mem_closedBall_zero_iff.mp hz) hex]
  have hPQ_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖P.eval z / Q.eval z‖ = 1 := fun z hz ↦ by
    dsimp only [P, Q]; rw [Polynomial.eval_sub, Polynomial.eval_add]
    by_cases hex : ∃ i : Fin N, (w i : ℂ) - z = 0
    · obtain ⟨i, hi⟩ := hex
      have hzeq : z = (w i : ℂ) := (sub_eq_zero.mp hi).symm
      subst hzeq
      rw [hD₀_eval, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), sub_zero, add_zero,
        div_self (hN₀_wi i), norm_one]
    · push Not at hex
      have hD_ne : D₀.eval z ≠ 0 := by
        rw [hD₀_eval]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hex i
      rw [hN₀_mul hex, show D₀.eval z * H z - D₀.eval z = D₀.eval z * (H z - 1) by ring,
        show D₀.eval z * H z + D₀.eval z = D₀.eval z * (H z + 1) by ring,
        mul_div_mul_left _ _ hD_ne]
      have hre0 := hH_re_sph (mem_sphere_zero_iff_norm.mp hz) hex
      have hH_im : H z = ((H z).im : ℂ) * I := by
        have h := Complex.re_add_im (H z); rw [hre0, ofReal_zero, zero_add] at h; exact h.symm
      rw [hH_im]
      set t : ℝ := (H z).im
      have hsq1 : Complex.normSq ((t : ℂ) * I + 1) = t ^ 2 + 1 := by
        rw [show (t : ℂ) * I + 1 = (1 : ℝ) + (t : ℂ) * I by push_cast; ring,
          Complex.normSq_add_mul_I]; ring
      have hsq2 : Complex.normSq ((t : ℂ) * I - 1) = t ^ 2 + 1 := by
        rw [show (t : ℂ) * I - 1 = (-1 : ℝ) + (t : ℂ) * I by push_cast; ring,
          Complex.normSq_add_mul_I]; ring
      have hne : (t : ℂ) * I + 1 ≠ 0 := Complex.normSq_pos.mp (by rw [hsq1]; positivity)
      have hn : ‖(t : ℂ) * I - 1‖ = ‖(t : ℂ) * I + 1‖ := (sq_eq_sq₀ (norm_nonneg _)
        (norm_nonneg _)).mp (by rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          hsq1, hsq2])
      rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hne)]
  obtain ⟨u, A, hA, hcount, hPQ_eq⟩ := exists_blaschkeProduct_eq_of_poly_div_norm_one hQ_ne hPQ_sph
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have := hPQ_sph (w i₀ : ℂ) (w i₀).2; simp [h0] at this
  have hP0 : P.eval 0 = 0 := by
    dsimp only [P]; rw [Polynomial.eval_sub]
    have hz0 : ∀ i : Fin N, (w i : ℂ) - 0 ≠ 0 := fun i ↦ by simp [Circle.coe_ne_zero]
    have hH0 : H 0 = 1 := by
      dsimp only [H]
      simp_rw [add_zero, sub_zero, div_self (Circle.coe_ne_zero _), mul_one]
      rw [← Complex.ofReal_sum, hc_sum, Complex.ofReal_one]
    rw [hN₀_mul hz0, hH0, mul_one, sub_self]
  have h0_mem : (0 : ℂ) ∈ A := by
    refine Multiset.count_pos.mp ?_
    rw [hcount 0 (by simp)]
    exact (Polynomial.rootMultiplicity_pos hP_ne).mpr hP0
  have hB'_ne : A.erase 0 ≠ 0 := fun h0 ↦ by
    have hA_eq : A = {0} := by
      have hc := Multiset.cons_erase h0_mem; rw [h0] at hc; exact hc.symm
    have hwi_eq : ∀ i : Fin N, P.eval (w i : ℂ) / Q.eval (w i : ℂ) = 1 := fun i ↦ by
      dsimp only [P, Q]
      rw [Polynomial.eval_sub, Polynomial.eval_add, hD₀_eval,
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), sub_zero, add_zero,
        div_self (hN₀_wi i)]
    have heval : ∀ i : Fin N, (u : ℂ) * (w i : ℂ) = 1 := fun i ↦ by
      have hcb : (w i : ℂ) ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (w i).2
      have h1 := hPQ_eq (w i : ℂ) hcb
      rw [hwi_eq i, hA_eq, blaschkeProduct_singleton, blaschkeFactor_zero] at h1
      exact h1.symm
    have hw01 : (w i₀ : ℂ) = (w i₁ : ℂ) :=
      mul_left_cancel₀ (Circle.coe_ne_zero u) ((heval i₀).trans (heval i₁).symm)
    have hi01 : i₀ = i₁ := hw_inj (Subtype.ext hw01)
    exact absurd (congrArg Fin.val hi01) (by simp [i₀, i₁])
  let β : ℂ → ℂ := blaschkeProduct u (A.erase 0)
  have hβ : IsFiniteBlaschkeProduct β := isFiniteBlaschkeProduct_iff.mpr
    ⟨u, A.erase 0, isUnitDiscBlaschkeZeros_iff.mpr fun a ha ↦
      isUnitDiscBlaschkeZeros_iff.mp hA a (Multiset.mem_of_mem_erase ha), hB'_ne, rfl⟩
  refine ⟨β, hβ, fun z ↦ ?_⟩
  have hz_sph : z.1 ∈ sphere (0 : ℂ) 1 := hK_sub z.2
  have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
  have hz_ne0 : z.1 ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
  have hz_wi : ∀ i : Fin N, (w i : ℂ) - z.1 ≠ 0 := fun i h0 ↦
    hw_K i ((sub_eq_zero.mp h0).symm ▸ z.2)
  have hD_ne : D₀.eval z.1 ≠ 0 := by
    rw [hD₀_eval]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz_wi i
  have hbp_z : blaschkeProduct u A z.1 = z.1 * β z.1 := by
    conv_lhs => rw [← Multiset.cons_erase h0_mem]
    rw [blaschkeProduct_cons, blaschkeFactor_zero]
  have hzβ_eq : z.1 * β z.1 = (H z.1 - 1) / (H z.1 + 1) := by
    rw [← hbp_z, ← hPQ_eq z.1 (sphere_subset_closedBall hz_sph)]
    dsimp only [P, Q]
    rw [Polynomial.eval_sub, Polynomial.eval_add, hN₀_mul hz_wi,
      show D₀.eval z.1 * H z.1 - D₀.eval z.1 = D₀.eval z.1 * (H z.1 - 1) by ring,
      show D₀.eval z.1 * H z.1 + D₀.eval z.1 = D₀.eval z.1 * (H z.1 + 1) by ring,
      mul_div_mul_left _ _ hD_ne]
  have hHz_re : (H z.1).re = 0 := hH_re_sph hz1 hz_wi
  set Y : ℝ := (H z.1).im
  have hY_gt : 2 / η < Y := by
    have him : Y = ∑ i : Fin N, c i * (((w i : ℂ) + z.1) / ((w i : ℂ) - z.1)).im := by
      dsimp only [Y, H]
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rw [him]; exact hH_gt z
  have hY_pos : 0 < Y := (div_pos zero_lt_two hη).trans hY_gt
  have hHz_eq : H z.1 = (Y : ℂ) * I := by
    have h := Complex.re_add_im (H z.1); rw [hHz_re, ofReal_zero, zero_add] at h; exact h.symm
  have hden_ne : (Y : ℂ) * I + 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hnorm_gt : Y < ‖(Y : ℂ) * I + 1‖ := by
    have hsq : Y ^ 2 < ‖(Y : ℂ) * I + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq,
        show (Y : ℂ) * I + 1 = (1 : ℝ) + (Y : ℂ) * I by push_cast; ring,
        Complex.normSq_add_mul_I]
      linarith
    nlinarith [norm_nonneg ((Y : ℂ) * I + 1)]
  calc ‖β z.1 - (z.1)⁻¹‖
      = ‖z.1‖ * ‖β z.1 - (z.1)⁻¹‖ := by rw [hz1, one_mul]
    _ = ‖z.1 * β z.1 - 1‖ := by
        rw [← norm_mul, mul_sub, mul_inv_cancel₀ hz_ne0]
    _ = ‖((Y : ℂ) * I - 1) / ((Y : ℂ) * I + 1) - 1‖ := by rw [hzβ_eq, hHz_eq]
    _ = 2 / ‖(Y : ℂ) * I + 1‖ := by
        have hid : ((Y : ℂ) * I - 1) / ((Y : ℂ) * I + 1) - 1 = (-2 : ℂ) / ((Y : ℂ) * I + 1) := by
          field_simp [hden_ne]; ring
        rw [hid, norm_div, norm_neg, Complex.norm_ofNat]
    _ < 2 / Y := div_lt_div_of_pos_left zero_lt_two hY_pos hnorm_gt
    _ < 2 / (2 / η) := div_lt_div_of_pos_left zero_lt_two (div_pos zero_lt_two hη) hY_gt
    _ = η := by field_simp [hη.ne']

private lemma exists_polynomial_re_approx_on_sphere_subset {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (v : C(K, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : Polynomial ℂ, ∀ z : K, |(H.eval z.1).re - v z| < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hz_mul_conj : ∀ z : K, z.1 * starRingEnd ℂ z.1 = 1 := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (hK_sub z.2), one_pow, Complex.ofReal_one]
  have hmul_cross : ∀ (P Q : Polynomial ℂ), ∃ P' Q' : Polynomial ℂ,
      ∀ z : K, P.eval z.1 * starRingEnd ℂ (Q.eval z.1) =
        P'.eval z.1 + starRingEnd ℂ (Q'.eval z.1) := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro p₁ p₂ ih₁ ih₂ Q
      obtain ⟨P₁', Q₁', h₁⟩ := ih₁ Q
      obtain ⟨P₂', Q₂', h₂⟩ := ih₂ Q
      refine ⟨P₁' + P₂', Q₁' + Q₂', fun z ↦ ?_⟩
      rw [Polynomial.eval_add, add_mul, h₁ z, h₂ z, Polynomial.eval_add, Polynomial.eval_add,
        map_add]
      ring
    · intro a c₁ Q
      refine Polynomial.induction_on' Q ?_ ?_
      · intro q₁ q₂ ih₁ ih₂
        obtain ⟨P₁', Q₁', h₁⟩ := ih₁
        obtain ⟨P₂', Q₂', h₂⟩ := ih₂
        refine ⟨P₁' + P₂', Q₁' + Q₂', fun z ↦ ?_⟩
        rw [Polynomial.eval_add, map_add, mul_add, h₁ z, h₂ z, Polynomial.eval_add,
          Polynomial.eval_add, map_add]
        ring
      · intro b c₂
        by_cases hba : b ≤ a
        · refine ⟨Polynomial.monomial (a - b) (c₁ * starRingEnd ℂ c₂), 0, fun z ↦ ?_⟩
          simp only [Polynomial.eval_monomial, Polynomial.eval_zero, map_zero, add_zero, map_mul,
            map_pow]
          have hpow : z.1 ^ a * (starRingEnd ℂ z.1) ^ b = z.1 ^ (a - b) := by
            conv_lhs => rw [← Nat.sub_add_cancel hba, pow_add]
            rw [mul_assoc, ← mul_pow, hz_mul_conj z, one_pow, mul_one]
          calc c₁ * z.1 ^ a * (starRingEnd ℂ c₂ * (starRingEnd ℂ z.1) ^ b)
              = c₁ * starRingEnd ℂ c₂ * (z.1 ^ a * (starRingEnd ℂ z.1) ^ b) := by ring
            _ = c₁ * starRingEnd ℂ c₂ * z.1 ^ (a - b) := by rw [hpow]
        · have hab : a ≤ b := le_of_not_ge hba
          refine ⟨0, Polynomial.monomial (b - a) (starRingEnd ℂ c₁ * c₂), fun z ↦ ?_⟩
          simp only [Polynomial.eval_monomial, Polynomial.eval_zero, zero_add, map_mul, map_pow,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
          have hpow : z.1 ^ a * (starRingEnd ℂ z.1) ^ b = (starRingEnd ℂ z.1) ^ (b - a) := by
            conv_lhs =>
              rw [← Nat.sub_add_cancel hab, pow_add (starRingEnd ℂ z.1),
                mul_comm ((starRingEnd ℂ z.1) ^ (b - a)) _, ← mul_assoc]
            rw [← mul_pow, hz_mul_conj z, one_pow, one_mul]
          calc c₁ * z.1 ^ a * (starRingEnd ℂ c₂ * (starRingEnd ℂ z.1) ^ b)
              = c₁ * starRingEnd ℂ c₂ * (z.1 ^ a * (starRingEnd ℂ z.1) ^ b) := by ring
            _ = c₁ * starRingEnd ℂ c₂ * (starRingEnd ℂ z.1) ^ (b - a) := by rw [hpow]
  let S : Set C(K, ℂ) :=
    {g | ∃ P Q : Polynomial ℂ, ∀ z : K, g z = P.eval z.1 + starRingEnd ℂ (Q.eval z.1)}
  let ι : C(K, ℂ) := ContinuousMap.restrict K (.id ℂ)
  let A : StarSubalgebra ℂ C(K, ℂ) := StarAlgebra.adjoin ℂ ({ι} : Set C(K, ℂ))
  have hA_sep : A.SeparatesPoints := fun x y hxy ↦
    ⟨ι, ⟨ι, SetLike.mem_coe.mpr (StarAlgebra.subset_adjoin ℂ ({ι} : Set C(K, ℂ)) rfl), rfl⟩,
      Subtype.coe_ne_coe.mpr hxy⟩
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hA_sub : (A : Set C(K, ℂ)) ⊆ S := by
    intro f hf
    rw [SetLike.mem_coe] at hf
    refine StarAlgebra.adjoin_induction (p := fun g _ ↦ g ∈ S)
      (fun g hg ↦ ?_) (fun r ↦ ?_) (fun f₁ f₂ _ _ hf₁ hf₂ ↦ ?_)
      (fun f₁ f₂ _ _ hf₁ hf₂ ↦ ?_) (fun g _ hg ↦ ?_) hf
    · rw [Set.mem_singleton_iff] at hg; subst hg
      exact ⟨Polynomial.X, 0, fun z ↦ by simp [ι]⟩
    · exact ⟨Polynomial.C r, 0, fun z ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
    · rcases hf₁ with ⟨P₁, Q₁, h₁⟩; rcases hf₂ with ⟨P₂, Q₂, h₂⟩
      exact ⟨P₁ + P₂, Q₁ + Q₂, fun z ↦ by
        change f₁ z + f₂ z = _; rw [h₁ z, h₂ z]; simp; ring⟩
    · rcases hf₁ with ⟨P₁, Q₁, h₁⟩; rcases hf₂ with ⟨P₂, Q₂, h₂⟩
      obtain ⟨A₁, B₁, hAB₁⟩ := hmul_cross P₁ Q₂
      obtain ⟨A₂, B₂, hAB₂⟩ := hmul_cross P₂ Q₁
      refine ⟨P₁ * P₂ + A₁ + A₂, Q₁ * Q₂ + B₁ + B₂, fun z ↦ ?_⟩
      change f₁ z * f₂ z = _
      rw [h₁ z, h₂ z]
      have hexp : (P₁.eval z.1 + starRingEnd ℂ (Q₁.eval z.1)) *
          (P₂.eval z.1 + starRingEnd ℂ (Q₂.eval z.1)) =
          P₁.eval z.1 * P₂.eval z.1 + P₁.eval z.1 * starRingEnd ℂ (Q₂.eval z.1) +
          P₂.eval z.1 * starRingEnd ℂ (Q₁.eval z.1) +
          starRingEnd ℂ (Q₁.eval z.1 * Q₂.eval z.1) := by rw [map_mul]; ring
      rw [hexp, hAB₁ z, hAB₂ z]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, map_add]; ring
    · rcases hg with ⟨P, Q, hPQ⟩
      refine ⟨Q, P, fun z ↦ ?_⟩
      change starRingEnd ℂ (g z) = _
      rw [hPQ z, map_add, RingHomCompTriple.comp_apply, RingHom.id_apply, add_comm]
  have hd : Dense S := by
    refine Dense.mono hA_sub ?_
    intro g
    have hg : g ∈ A.topologicalClosure := hA_top ▸ StarSubalgebra.mem_top
    rwa [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hg
  let gv : C(K, ℂ) := ⟨fun z ↦ (v z : ℂ), Complex.continuous_ofReal.comp v.continuous⟩
  obtain ⟨f, hdist, P, Q, hPQ⟩ := Metric.dense_iff.mp hd gv δ hδ
  refine ⟨P + Q, fun z ↦ ?_⟩
  rw [Polynomial.eval_add, add_re, ← Complex.conj_re (Q.eval z.1), ← add_re, ← hPQ z]
  have hle : |(f z).re - v z| ≤ ‖f z - gv z‖ := by
    have : (f z).re - v z = (f z - gv z).re := by simp [gv]
    rw [this]; exact Complex.abs_re_le_norm _
  have hfz : ‖f z - gv z‖ ≤ dist f gv := by
    rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist z
  exact (hle.trans hfz).trans_lt (mem_ball.mp hdist)

private lemma norm_exp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖exp ((x : ℂ) * I) - exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  have hlip : LipschitzWith 1 (circleMap 0 1) :=
    lipschitzWith_of_nnNorm_deriv_le (differentiable_circleMap 0 1) fun t ↦ by
      simp [deriv_circleMap, ← norm_toNNReal, norm_circleMap_zero]
  simpa [circleMap, dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul x y

private lemma norm_conj_div_sub_conj_div_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖starRingEnd ℂ a / a - starRingEnd ℂ b / b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hid : starRingEnd ℂ a / a - starRingEnd ℂ b / b =
      (starRingEnd ℂ (a - b) * b + starRingEnd ℂ b * (b - a)) / (a * b) := by
    rw [map_sub]; field_simp [ha, hb]; ring
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [hid, norm_div, norm_mul]
  have hnum : ‖starRingEnd ℂ (a - b) * b + starRingEnd ℂ b * (b - a)‖ ≤ 2 * ‖a - b‖ * ‖b‖ := by
    calc ‖starRingEnd ℂ (a - b) * b + starRingEnd ℂ b * (b - a)‖
        ≤ ‖starRingEnd ℂ (a - b) * b‖ + ‖starRingEnd ℂ b * (b - a)‖ := norm_add_le _ _
      _ = ‖a - b‖ * ‖b‖ + ‖b‖ * ‖a - b‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_sub_rev b a]
      _ = 2 * ‖a - b‖ * ‖b‖ := by ring
  calc ‖starRingEnd ℂ (a - b) * b + starRingEnd ℂ b * (b - a)‖ / (‖a‖ * ‖b‖)
      ≤ (2 * ‖a - b‖ * ‖b‖) / (‖a‖ * ‖b‖) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 * ‖a - b‖ / ‖a‖ := mul_div_mul_right _ _ hb_pos.ne'

private lemma norm_pow_sub_pow_le_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (m : ℕ) : ‖a ^ m - b ^ m‖ ≤ (m : ℝ) * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hid : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    calc ‖a ^ (k + 1) - b ^ (k + 1)‖
        ≤ ‖(a - b) * a ^ k‖ + ‖b * (a ^ k - b ^ k)‖ := hid ▸ norm_add_le _ _
      _ = ‖a - b‖ * ‖a‖ ^ k + ‖b‖ * ‖a ^ k - b ^ k‖ := by rw [norm_mul, norm_pow, norm_mul]
      _ ≤ ‖a - b‖ * 1 + 1 * ((k : ℝ) * ‖a - b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg a) ha) (norm_nonneg _))
            (mul_le_mul hb ih (norm_nonneg _) zero_le_one)
      _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

private lemma isFiniteBlaschkeProduct_pow {B : ℂ → ℂ} (hB : IsFiniteBlaschkeProduct B) :
    ∀ {m : ℕ}, 1 ≤ m → IsFiniteBlaschkeProduct (fun z ↦ B z ^ m)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simpa using hB
  | k + 2, _ => by
    have heq : (fun z ↦ B z ^ (k + 2)) = B * fun z ↦ B z ^ (k + 1) := by
      ext z; simp [pow_succ']
    rw [heq]
    exact hB.mul (isFiniteBlaschkeProduct_pow hB (by omega))

/-- **Fisher's theorem**: for every compact subset $K \subseteq S^1$ of one-dimensional Hausdorff
(arclength) measure $0$, every unimodular continuous function $\varphi \in C(K, \mathbb{C})$
($\|\varphi(z)\| = 1$ on $K$), and every $\varepsilon > 0$, there exists a finite Blaschke product
$B$ that approximates $\varphi$ uniformly within $\varepsilon$ on $K$. -/
theorem exists_finiteBlaschke_approx_on_circle {K : Set ℂ} {φ : C(K, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hφ : ∀ z : K, ‖φ z‖ = 1) (hε : 0 < ε) :
    ∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
      ∀ z : K, ‖B z.1 - φ z‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨blaschkeProduct 1 {0}, isFiniteBlaschkeProduct_iff.mpr
      ⟨1, {0}, isUnitDiscBlaschkeZeros_singleton.mpr (by simp), Multiset.singleton_ne_zero 0, rfl⟩,
      fun z ↦ False.elim z.2⟩
  have hφ_ne : ∀ z : K, φ z ≠ 0 := fun z h0 ↦ by
    have hnorm : ‖φ z‖ = 0 := by rw [h0, norm_zero]
    linarith [hφ z]
  obtain ⟨φ₀, hφ₀_exp, _, hφ₀_re⟩ :=
    exists_continuous_log_of_hausdorffMeasure_zero hK_sub hK_comp hK_null φ hφ_ne
  let u : C(K, ℝ) := Complex.imCLM.compLeftContinuous ℝ K φ₀
  have hφ_eq_exp : ∀ z : K, φ z = exp ((u z : ℂ) * I) := fun z ↦ by
    rw [← hφ₀_exp z]
    congr 1
    have h := Complex.re_add_im (φ₀ z)
    rw [hφ₀_re z (hφ z), ofReal_zero, zero_add] at h
    exact h.symm
  obtain ⟨H, hH_approx⟩ := exists_polynomial_re_approx_on_sphere_subset hK_sub hK_comp
    (-(1 / 2 : ℝ) • u) (by positivity : 0 < ε / 8)
  let F : DiskAlgebra :=
    ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ exp (I * H.eval z.1),
      Complex.continuous_exp.comp
        (continuous_const.mul (H.continuous.comp continuous_subtype_val))⟩,
      by
        rw [mem_diskAlgebra_iff]
        have hd : DifferentiableOn ℂ (fun z : ℂ ↦ exp (I * H.eval z)) (ball (0 : ℂ) 1) :=
          ((differentiable_const I).mul H.differentiable).cexp.differentiableOn
        refine hd.congr fun z hz ↦ ?_
        rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
        rfl⟩
  obtain ⟨z_min, _, hz_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_norm.comp F.1.continuous).continuousOn
  set m_F : ℝ := ‖F.1 z_min‖
  have hmF_pos : 0 < m_F := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hmF_le : ∀ z : closedBall (0 : ℂ) 1, m_F ≤ ‖F.1 z‖ := fun z ↦ hz_min (mem_univ z)
  let η₀ : ℝ := min (m_F / 2) (m_F * ε / 16)
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hmF_pos) (by positivity)
  obtain ⟨Q₀, hQ₀_dist⟩ :=
    Metric.denseRange_iff.mp denseRange_polynomialToDiskAlgebra F η₀ hη₀_pos
  have hQ₀_close : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Q₀.eval z - exp (I * H.eval z)‖ < η₀ := fun z hz ↦ by
    have hd : dist (polynomialToDiskAlgebra Q₀).1 F.1 < η₀ := by rwa [dist_comm] at hQ₀_dist
    have hpt := (ContinuousMap.dist_apply_le_dist ⟨z, hz⟩).trans_lt hd
    rwa [dist_eq_norm, coe_polynomialToDiskAlgebra_apply] at hpt
  have hQ₀_ge : ∀ z ∈ closedBall (0 : ℂ) 1, m_F / 2 < ‖Q₀.eval z‖ := fun z hz ↦ by
    have hc := hQ₀_close z hz
    have hle : η₀ ≤ m_F / 2 := min_le_left _ _
    have hge : m_F ≤ ‖exp (I * H.eval z)‖ := hmF_le ⟨z, hz⟩
    have htri := norm_sub_norm_le (exp (I * H.eval z)) (exp (I * H.eval z) - Q₀.eval z)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    linarith
  have hQ₀_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Q₀.eval z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp ((half_pos hmF_pos).trans (hQ₀_ge z hz))
  have hQ₀_quot_approx : ∀ z : K,
      ‖starRingEnd ℂ (Q₀.eval z.1) / Q₀.eval z.1 - φ z‖ < ε / 2 := fun z ↦ by
    have hz_cb : z.1 ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (hK_sub z.2)
    set wz : ℂ := exp (I * H.eval z.1)
    have hwz_ne : wz ≠ 0 := Complex.exp_ne_zero _
    have hstep1 : ‖starRingEnd ℂ (Q₀.eval z.1) / Q₀.eval z.1 - starRingEnd ℂ wz / wz‖ <
        ε / 4 := by
      have h1 := norm_conj_div_sub_conj_div_le (hQ₀_ne z.1 hz_cb) hwz_ne
      have h2 : ‖Q₀.eval z.1 - wz‖ < m_F * ε / 16 :=
        (hQ₀_close z.1 hz_cb).trans_le (min_le_right _ _)
      have h3 := hQ₀_ge z.1 hz_cb
      have hnum_lt : 2 * ‖Q₀.eval z.1 - wz‖ < 2 * (m_F * ε / 16) := by linarith
      calc ‖starRingEnd ℂ (Q₀.eval z.1) / Q₀.eval z.1 - starRingEnd ℂ wz / wz‖
          ≤ 2 * ‖Q₀.eval z.1 - wz‖ / ‖Q₀.eval z.1‖ := h1
        _ < 2 * (m_F * ε / 16) / (m_F / 2) :=
            div_lt_div₀ hnum_lt h3.le (by positivity) (half_pos hmF_pos)
        _ = ε / 4 := by field_simp [hmF_pos.ne']; ring
    have hconj_wz : starRingEnd ℂ wz / wz = exp (((-2 * (H.eval z.1).re : ℝ) : ℂ) * I) := by
      dsimp only [wz]
      rw [← Complex.exp_conj, ← Complex.exp_sub]
      congr 1
      have h := Complex.re_add_im (H.eval z.1)
      conv_lhs => rw [← h]
      simp only [map_mul, conj_I, map_add, conj_ofReal]
      push_cast; ring
    have hstep2 : ‖starRingEnd ℂ wz / wz - φ z‖ < ε / 4 := by
      rw [hconj_wz, hφ_eq_exp z]
      have hlip := norm_exp_ofReal_mul_I_sub_le (-2 * (H.eval z.1).re) (u z)
      have hH_z := hH_approx z
      change |(H.eval z.1).re - (-(1 / 2 : ℝ) * u z)| < ε / 8 at hH_z
      have habs : |-2 * (H.eval z.1).re - u z| < ε / 4 := by
        rw [abs_lt] at hH_z ⊢; constructor <;> linarith
      exact hlip.trans_lt habs
    calc ‖starRingEnd ℂ (Q₀.eval z.1) / Q₀.eval z.1 - φ z‖
        ≤ ‖starRingEnd ℂ (Q₀.eval z.1) / Q₀.eval z.1 - starRingEnd ℂ wz / wz‖ +
            ‖starRingEnd ℂ wz / wz - φ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hstep1 hstep2
      _ = ε / 2 := by ring
  let m : ℕ := Q₀.natDegree + 1
  have hm_pos : 1 ≤ m := Nat.le_add_left 1 _
  let P₀ : Polynomial ℂ := ∑ j ∈ Finset.range m,
    Polynomial.C (starRingEnd ℂ (Q₀.coeff j)) * Polynomial.X ^ (m - j)
  have hP₀_zero : P₀.eval 0 = 0 := by
    change Polynomial.evalRingHom 0 P₀ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    simp [zero_pow (Nat.sub_ne_zero_of_lt hj_lt)]
  have hP₀_sph : ∀ z ∈ sphere (0 : ℂ) 1, P₀.eval z = z ^ m * starRingEnd ℂ (Q₀.eval z) :=
    fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
      have hconj_z : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right <| by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one]
      change Polynomial.evalRingHom z P₀ = _
      rw [map_sum, Polynomial.eval_eq_sum_range, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := (Finset.mem_range.mp hj).le
      simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, map_pow, hconj_z, inv_pow]
      have hpow : z ^ m * (z ^ j)⁻¹ = z ^ (m - j) := by
        rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero j hz_ne), ← pow_add, Nat.sub_add_cancel hjm]
      rw [← mul_assoc, mul_comm (z ^ m), mul_assoc, hpow]
  have hPQ₀_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖P₀.eval z / Q₀.eval z‖ = 1 := fun z hz ↦ by
    rw [hP₀_sph z hz, norm_div, norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz, one_pow,
      one_mul, RCLike.norm_conj,
      div_self (norm_ne_zero_iff.mpr (hQ₀_ne z (sphere_subset_closedBall hz)))]
  obtain ⟨u₀, A₀, hA₀, hcount₀, hPQ₀_eq⟩ :=
    exists_blaschkeProduct_eq_of_poly_div_norm_one hQ₀_ne hPQ₀_sph
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by simpa [h0] using hPQ₀_sph (1 : ℂ) (by simp)
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0
    have hmem : (0 : ℂ) ∈ A₀ := Multiset.count_pos.mp <| by
      rw [hcount₀ 0 (by simp)]
      exact (Polynomial.rootMultiplicity_pos hP₀_ne).mpr hP₀_zero
    exact Multiset.notMem_zero 0 (h0 ▸ hmem)
  let B₀ : ℂ → ℂ := blaschkeProduct u₀ A₀
  have hB₀ : IsFiniteBlaschkeProduct B₀ :=
    isFiniteBlaschkeProduct_iff.mpr ⟨u₀, A₀, hA₀, hA₀_ne, rfl⟩
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  obtain ⟨β, hβ, hβ_approx⟩ := exists_finiteBlaschke_approx_inv hK_sub hK_comp hK_null
    (div_pos hε (mul_pos zero_lt_two hm_real_pos))
  let B : ℂ → ℂ := B₀ * fun z ↦ β z ^ m
  refine ⟨B, hB₀.mul (isFiniteBlaschkeProduct_pow hβ hm_pos), fun z ↦ ?_⟩
  have hz_sph : z.1 ∈ sphere (0 : ℂ) 1 := hK_sub z.2
  have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
  have hz_ne : z.1 ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
  have hB₀_z : B₀ z.1 = z.1 ^ m * (starRingEnd ℂ (Q₀.eval z.1) / Q₀.eval z.1) := by
    rw [show B₀ z.1 = blaschkeProduct u₀ A₀ z.1 from rfl,
      ← hPQ₀_eq z.1 (sphere_subset_closedBall hz_sph), hP₀_sph z.1 hz_sph, mul_div_assoc]
  have hB₀_norm : ‖B₀ z.1‖ = 1 := hB₀.norm_eq_one_of_mem_sphere hz_sph
  have hβ_norm : ‖β z.1‖ = 1 := hβ.norm_eq_one_of_mem_sphere hz_sph
  have hinv_norm : ‖(z.1)⁻¹‖ = 1 := by rw [norm_inv, hz1, inv_one]
  have hpow_approx : ‖β z.1 ^ m - ((z.1)⁻¹) ^ m‖ < ε / 2 := by
    calc ‖β z.1 ^ m - ((z.1)⁻¹) ^ m‖
        ≤ (m : ℝ) * ‖β z.1 - (z.1)⁻¹‖ :=
          norm_pow_sub_pow_le_of_norm_le_one hβ_norm.le hinv_norm.le m
      _ < (m : ℝ) * (ε / (2 * (m : ℝ))) := mul_lt_mul_of_pos_left (hβ_approx z) hm_real_pos
      _ = ε / 2 := by field_simp [hm_real_pos.ne']
  have hsplit : B z.1 - φ z =
      B₀ z.1 * (β z.1 ^ m - ((z.1)⁻¹) ^ m) +
        (B₀ z.1 - z.1 ^ m * φ z) * ((z.1)⁻¹) ^ m := by
    change B₀ z.1 * β z.1 ^ m - φ z = _
    have hmul1 : z.1 ^ m * ((z.1)⁻¹) ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow]
    calc B₀ z.1 * β z.1 ^ m - φ z
        = B₀ z.1 * (β z.1 ^ m - ((z.1)⁻¹) ^ m) + B₀ z.1 * ((z.1)⁻¹) ^ m -
            (z.1 ^ m * ((z.1)⁻¹) ^ m) * φ z := by rw [hmul1]; ring
      _ = B₀ z.1 * (β z.1 ^ m - ((z.1)⁻¹) ^ m) +
            (B₀ z.1 - z.1 ^ m * φ z) * ((z.1)⁻¹) ^ m := by ring
  have hB₀_φ : ‖B₀ z.1 - z.1 ^ m * φ z‖ < ε / 2 := by
    rw [hB₀_z, ← mul_sub, norm_mul, norm_pow, hz1, one_pow, one_mul]
    exact hQ₀_quot_approx z
  calc ‖B z.1 - φ z‖
      ≤ ‖B₀ z.1 * (β z.1 ^ m - ((z.1)⁻¹) ^ m)‖ +
          ‖(B₀ z.1 - z.1 ^ m * φ z) * ((z.1)⁻¹) ^ m‖ := hsplit ▸ norm_add_le _ _
    _ = ‖β z.1 ^ m - ((z.1)⁻¹) ^ m‖ + ‖B₀ z.1 - z.1 ^ m * φ z‖ := by
        rw [norm_mul, hB₀_norm, one_mul, norm_mul, norm_pow, hinv_norm, one_pow, mul_one]
    _ < ε / 2 + ε / 2 := add_lt_add hpow_approx hB₀_φ
    _ = ε := add_halves ε

end FisherTheorem

/-! ### 2. Simultaneous approximation on $K \subseteq S^1$ and compact $L \subseteq B(0, 1)$ -/

section SimultaneousApproximation

private lemma exists_finiteBlaschke_eqOn_closedBall_blaschkeFactor_comp {a : ℂ} (ha : ‖a‖ < 1)
    {g : ℂ → ℂ} (hg : IsFiniteBlaschkeProduct g) :
    ∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, B z = blaschkeFactor a (g z) := by
  rcases isFiniteBlaschkeProduct_iff.mp hg with ⟨u₁, A₁, hA₁, hA₁_ne, rfl⟩
  let N_A : Polynomial ℂ := (A₁.map fun c ↦ Polynomial.X - Polynomial.C c).prod
  let D_A : Polynomial ℂ :=
    (A₁.map fun c ↦ 1 - Polynomial.C (starRingEnd ℂ c) * Polynomial.X).prod
  have hNA_eval : ∀ z : ℂ, N_A.eval z = (A₁.map fun c ↦ z - c).prod := fun z ↦ by
    dsimp only [N_A]
    clear hA₁ hA₁_ne hg D_A
    induction A₁ using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [ih]
  have hDA_eval : ∀ z : ℂ, D_A.eval z = (A₁.map fun c ↦ 1 - starRingEnd ℂ c * z).prod := fun z ↦ by
    dsimp only [D_A]
    clear hA₁ hA₁_ne hg N_A hNA_eval
    induction A₁ using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      rw [ih]
  have hDA_ne : ∀ z ∈ closedBall (0 : ℂ) 1, D_A.eval z ≠ 0 := fun z hz ↦ by
    rw [hDA_eval]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp h0
    exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA₁ hc hz hc0
  have hbp_div : ∀ z ∈ closedBall (0 : ℂ) 1,
      blaschkeProduct u₁ A₁ z = ((u₁ : ℂ) * N_A.eval z) / D_A.eval z := fun z _ ↦ by
    rw [blaschkeProduct_def, hNA_eval, hDA_eval, mul_div_assoc]
    congr 1
    clear hA₁ hA₁_ne hg N_A D_A hNA_eval hDA_eval hDA_ne
    induction A₁ using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons, ih, blaschkeFactor_def, div_mul_div_comm]
  let P : Polynomial ℂ := Polynomial.C (u₁ : ℂ) * N_A - Polynomial.C a * D_A
  let Q : Polynomial ℂ := D_A - Polynomial.C (starRingEnd ℂ a * (u₁ : ℂ)) * N_A
  have hPQ_rel : ∀ z ∈ closedBall (0 : ℂ) 1,
      Q.eval z ≠ 0 ∧ P.eval z / Q.eval z = blaschkeFactor a (blaschkeProduct u₁ A₁ z) :=
    fun z hz ↦ by
      have hD_ne := hDA_ne z hz
      have hbp_le : ‖blaschkeProduct u₁ A₁ z‖ ≤ 1 := hg.norm_le_one_of_mem_closedBall hz
      have hden_bf : 1 - starRingEnd ℂ a * blaschkeProduct u₁ A₁ z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hbp_le ha
      have hP_eq : P.eval z = D_A.eval z * (blaschkeProduct u₁ A₁ z - a) := by
        dsimp only [P]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, hbp_div z hz]
        field_simp [hD_ne]
      have hQ_eq : Q.eval z = D_A.eval z * (1 - starRingEnd ℂ a * blaschkeProduct u₁ A₁ z) := by
        dsimp only [Q]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hbp_div z hz]
        field_simp [hD_ne]
      refine ⟨hQ_eq ▸ mul_ne_zero hD_ne hden_bf, ?_⟩
      rw [hP_eq, hQ_eq, mul_div_mul_left _ _ hD_ne, blaschkeFactor_def]
  have hPQ_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖P.eval z / Q.eval z‖ = 1 := fun z hz ↦ by
    rw [(hPQ_rel z (sphere_subset_closedBall hz)).2]
    exact norm_blaschkeFactor_eq_one ha
      (mem_sphere_zero_iff_norm.mpr (hg.norm_eq_one_of_mem_sphere hz))
  obtain ⟨u', A', hA', _, hB_eq⟩ :=
    exists_blaschkeProduct_eq_of_poly_div_norm_one (fun z hz ↦ (hPQ_rel z hz).1) hPQ_sph
  have hA'_ne : A' ≠ 0 := by
    intro h0
    obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hA₁_ne
    have hc₀_lt : ‖c₀‖ < 1 := isUnitDiscBlaschkeZeros_iff.mp hA₁ c₀ hc₀
    have hc₀_cb : c₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hc₀_lt.le
    have hbp_c₀ : blaschkeProduct u₁ A₁ c₀ = 0 :=
      (blaschkeProduct_eq_zero_iff u₁ hA₁ (mem_ball_zero_iff.mpr hc₀_lt)).mpr hc₀
    have heq := (hB_eq c₀ hc₀_cb).symm.trans (hPQ_rel c₀ hc₀_cb).2
    rw [h0, blaschkeProduct_zero, hbp_c₀, blaschkeFactor_apply_zero] at heq
    have hn := congrArg norm heq
    rw [Circle.norm_coe, norm_neg] at hn
    linarith
  exact ⟨blaschkeProduct u' A', isFiniteBlaschkeProduct_iff.mpr ⟨u', A', hA', hA'_ne, rfl⟩,
    fun z hz ↦ (hB_eq z hz).symm.trans (hPQ_rel z hz).2⟩

private lemma blaschkeFactor_neg_blaschkeFactor_of_real {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    blaschkeFactor (-(r : ℂ)) (blaschkeFactor (r : ℂ) ζ) = ζ := by
  have hr_lt : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr.1.le]; exact hr.2
  have hden1 : 1 - (r : ℂ) * ζ ≠ 0 := by
    have := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hζ) hr_lt
    rwa [conj_ofReal] at this
  have hbf_le : ‖blaschkeFactor (r : ℂ) ζ‖ ≤ 1 := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hζ) with hlt | heq
    · have := norm_blaschkeProduct_lt_one 1 (isUnitDiscBlaschkeZeros_singleton.mpr hr_lt)
        (Multiset.singleton_ne_zero _) (mem_ball_zero_iff.mpr hlt)
      simpa [blaschkeProduct_singleton] using this.le
    · have := norm_blaschkeProduct_eq_one 1 (isUnitDiscBlaschkeZeros_singleton.mpr hr_lt)
        (mem_sphere_zero_iff_norm.mpr heq)
      simpa [blaschkeProduct_singleton] using this.le
  have hden2 : 1 + (r : ℂ) * blaschkeFactor (r : ℂ) ζ ≠ 0 := by
    have hlt : ‖-(r : ℂ)‖ < 1 := by rwa [norm_neg]
    have := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hbf_le hlt
    simpa [conj_ofReal] using this
  rw [blaschkeFactor_def (-(r : ℂ)), map_neg, conj_ofReal, sub_neg_eq_add, neg_mul, sub_neg_eq_add,
    div_eq_iff hden2, blaschkeFactor_def, conj_ofReal]
  have hid : ((ζ - (r : ℂ)) / (1 - (r : ℂ) * ζ) + (r : ℂ)) * (1 - (r : ℂ) * ζ) =
      (ζ * (1 + (r : ℂ) * ((ζ - (r : ℂ)) / (1 - (r : ℂ) * ζ)))) * (1 - (r : ℂ) * ζ) := by
    rw [add_mul, div_mul_cancel₀ _ hden1, mul_assoc ζ, add_mul, one_mul, mul_assoc (r : ℂ),
      div_mul_cancel₀ _ hden1]
    ring
  exact mul_right_cancel₀ hden1 hid

private lemma norm_blaschkeFactor_neg_sub_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {u v : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) (hv : v ∈ closedBall (0 : ℂ) 1) :
    ‖blaschkeFactor (-(r : ℂ)) u - blaschkeFactor (-(r : ℂ)) v‖ ≤
      ((1 + r) / (1 - r)) * ‖u - v‖ := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hden_ge : ∀ w ∈ closedBall (0 : ℂ) 1, 1 - r ≤ ‖1 + (r : ℂ) * w‖ := fun w hw ↦ by
    have hrw : ‖(r : ℂ) * w‖ ≤ r := by
      rw [norm_mul, Complex.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hw)
    have htri := norm_sub_norm_le (1 : ℂ) (-((r : ℂ) * w))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hdu_ge := hden_ge u hu
  have hdv_ge := hden_ge v hv
  have hdu_ne : 1 + (r : ℂ) * u ≠ 0 := norm_pos_iff.mp (h1r_pos.trans_le hdu_ge)
  have hdv_ne : 1 + (r : ℂ) * v ≠ 0 := norm_pos_iff.mp (h1r_pos.trans_le hdv_ge)
  have hid : blaschkeFactor (-(r : ℂ)) u - blaschkeFactor (-(r : ℂ)) v =
      (((1 - r ^ 2 : ℝ) : ℂ) * (u - v)) / ((1 + (r : ℂ) * u) * (1 + (r : ℂ) * v)) := by
    simp only [blaschkeFactor_def, map_neg, conj_ofReal, sub_neg_eq_add, neg_mul]
    rw [div_sub_div _ _ hdu_ne hdv_ne]
    congr 1; push_cast; ring
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [hid, norm_div, norm_mul, Complex.norm_of_nonneg h1r2_nn, norm_mul]
  have hden_prod : (1 - r) ^ 2 ≤ ‖1 + (r : ℂ) * u‖ * ‖1 + (r : ℂ) * v‖ := by
    rw [sq]; exact mul_le_mul hdu_ge hdv_ge h1r_pos.le (norm_nonneg _)
  calc (1 - r ^ 2) * ‖u - v‖ / (‖1 + (r : ℂ) * u‖ * ‖1 + (r : ℂ) * v‖)
      ≤ (1 - r ^ 2) * ‖u - v‖ / (1 - r) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg h1r2_nn (norm_nonneg _)) (by positivity) hden_prod
    _ = ((1 + r) / (1 - r)) * ‖u - v‖ := by field_simp [h1r_pos.ne']; ring

private lemma eventually_norm_sub_one_lt_of_tendsto_eval_zero {B_seq : ℕ → ℂ → ℂ}
    (hB : ∀ n, IsFiniteBlaschkeProduct (B_seq n))
    (h0_lim : Tendsto (fun n ↦ B_seq n 0) atTop (𝓝 1))
    {L : Set ℂ} (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : L, ‖B_seq n z.1 - 1‖ < ε := by
  have : LocallyCompactSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyCompactSpace
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨φ_sub, hφ_mono, hφ_bad⟩ := extraction_of_frequently_atTop hnot
  let F : ℕ → C(ball (0 : ℂ) 1, ℂ) := fun k ↦
    finiteBlaschkeToContinuousMap (B_seq (φ_sub k)) (hB (φ_sub k))
  have hF_mem : ∀ k, F k ∈ unitBallHInfty := fun k ↦
    finiteBlaschkeToContinuousMap_mem_unitBallHInfty _ _
  obtain ⟨g, hg_mem, ψ, hψ_mono, hg_tend⟩ := isCompact_unitBallHInfty.tendsto_subseq hF_mem
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hpt0_g : Tendsto (fun k ↦ (F (ψ k)) z₀) atTop (𝓝 (g z₀)) :=
    ((continuous_eval_const z₀).tendsto g).comp hg_tend
  have hpt0_1 : Tendsto (fun k ↦ (F (ψ k)) z₀) atTop (𝓝 1) :=
    h0_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hg0 : g z₀ = 1 := tendsto_nhds_unique hpt0_g hpt0_1
  obtain ⟨hg_diff, hg_le⟩ := mem_unitBallHInfty_iff.mp hg_mem
  have hg_const_ball : EqOn (discExtendZero g) (fun _ ↦ 1) (ball (0 : ℂ) 1) := by
    have h0_val : discExtendZero g 0 = 1 := by
      rw [discExtendZero_of_mem g (mem_ball_self zero_lt_one)]; exact hg0
    have heq :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hg_diff (mem_ball_self zero_lt_one) fun z hz ↦ show ‖discExtendZero g z‖ ≤
        ‖discExtendZero g 0‖ by
        rw [h0_val, norm_one, discExtendZero_of_mem g hz]; exact hg_le ⟨z, hz⟩
    exact fun z hz ↦ (heq hz).trans h0_val
  have hg_eq_one : g = .const (ball (0 : ℂ) 1) 1 := by
    ext z
    simpa only [discExtendZero_coe, ContinuousMap.const_apply] using hg_const_ball z.2
  rw [hg_eq_one] at hg_tend
  have hKL_comp : IsCompact ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' L) := by
    have : CompactSpace L := isCompact_iff_compactSpace.mp hL_comp
    have heq : (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' L =
        Set.range fun x : L ↦ (⟨x.1, hL_sub x.2⟩ : ball (0 : ℂ) 1) := by
      ext z; exact ⟨fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
    exact heq ▸ isCompact_range (continuous_subtype_val.subtype_mk _)
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hg_tend) _
    hKL_comp
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).exists
  refine hφ_bad (ψ k) fun z ↦ ?_
  have hz_mem : (⟨z.1, hL_sub z.2⟩ : ball (0 : ℂ) 1) ∈
      (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' L := z.2
  have hdist := hk ⟨z.1, hL_sub z.2⟩ hz_mem
  rw [dist_comm, dist_eq_norm] at hdist
  exact hdist

/-- For every compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, every
compact subset $L \subseteq B(0, 1)$, every unimodular continuous function
$\varphi \in C(K, \mathbb{C})$ ($\|\varphi(z)\| = 1$ on $K$), and every $\varepsilon > 0$, there
exists a finite Blaschke product $B$ that simultaneously approximates $\varphi$ within
$\varepsilon$ on $K$ and the constant function $1$ within $\varepsilon$ on $L$. -/
theorem exists_finiteBlaschke_simul_approx_one {K L : Set ℂ} {φ : C(K, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ : ∀ z : K, ‖φ z‖ = 1) (hε : 0 < ε) :
    ∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
      (∀ z : K, ‖B z.1 - φ z‖ < ε) ∧
      ∀ z : L, ‖B z.1 - 1‖ < ε := by
  let w : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hw_mem : ∀ n : ℕ, w n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨?_, sub_lt_self 1 (div_pos zero_lt_one (by positivity))⟩
    dsimp only [w]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
  have hw_lim : Tendsto w atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa [w] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  let ψ : ℕ → C(K, ℂ) := fun n ↦
    ⟨fun z : K ↦ blaschkeFactor (w n : ℂ) (φ z) / z.1, by
      have hwn : ‖(w n : ℂ)‖ < 1 := by
        rw [Complex.norm_of_nonneg (hw_mem n).1.le]; exact (hw_mem n).2
      have hbf_cont : Continuous fun z : K ↦ blaschkeFactor (w n : ℂ) (φ z) := by
        simp only [blaschkeFactor_def]
        refine (φ.continuous.sub continuous_const).div
          (continuous_const.sub (continuous_const.mul φ.continuous)) fun z ↦ ?_
        exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hφ z).le hwn
      refine hbf_cont.div continuous_subtype_val fun z ↦ norm_ne_zero_iff.mp ?_
      rw [mem_sphere_zero_iff_norm.mp (hK_sub z.2)]; exact one_ne_zero⟩
  have hψ_norm : ∀ (n : ℕ) (z : K), ‖ψ n z‖ = 1 := fun n z ↦ by
    change ‖blaschkeFactor (w n : ℂ) (φ z) / z.1‖ = 1
    have hwn : ‖(w n : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg (hw_mem n).1.le]; exact (hw_mem n).2
    rw [norm_div, norm_blaschkeFactor_eq_one hwn (mem_sphere_zero_iff_norm.mpr (hφ z)),
      mem_sphere_zero_iff_norm.mp (hK_sub z.2), div_one]
  have hex_B₀ : ∀ n : ℕ, ∃ B₀ : ℂ → ℂ, IsFiniteBlaschkeProduct B₀ ∧
      ∀ z : K, ‖B₀ z.1 - ψ n z‖ < (1 - w n) ^ 2 := fun n ↦
    exists_finiteBlaschke_approx_on_circle hK_sub hK_comp hK_null (hψ_norm n)
      (sq_pos_of_pos (sub_pos.mpr (hw_mem n).2))
  choose B₀ hB₀ hB₀_approx using hex_B₀
  have hid_fb : IsFiniteBlaschkeProduct (blaschkeProduct 1 {0}) := isFiniteBlaschkeProduct_iff.mpr
    ⟨1, {0}, isUnitDiscBlaschkeZeros_singleton.mpr (by simp), Multiset.singleton_ne_zero 0, rfl⟩
  have hex_Bn : ∀ n : ℕ, ∃ Bn : ℂ → ℂ, IsFiniteBlaschkeProduct Bn ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        Bn z = blaschkeFactor (-(w n : ℂ)) (z * B₀ n z) := fun n ↦ by
    have hneg_lt : ‖-(w n : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_of_nonneg (hw_mem n).1.le]; exact (hw_mem n).2
    obtain ⟨Bn, hBn, hBn_eq⟩ := exists_finiteBlaschke_eqOn_closedBall_blaschkeFactor_comp hneg_lt
      (hid_fb.mul (hB₀ n))
    refine ⟨Bn, hBn, fun z hz ↦ (hBn_eq z hz).trans ?_⟩
    change blaschkeFactor (-(w n : ℂ)) (blaschkeProduct 1 {0} z * B₀ n z) = _
    rw [blaschkeProduct_singleton, Circle.coe_one, one_mul, blaschkeFactor_zero]
  choose Bn hBn hBn_eq using hex_Bn
  have hBn_zero_lim : Tendsto (fun n ↦ Bn n 0) atTop (𝓝 1) := by
    have heq : (fun n ↦ Bn n 0) = fun n ↦ (w n : ℂ) := by
      ext n
      rw [hBn_eq n 0 (mem_closedBall_self zero_le_one), zero_mul, blaschkeFactor_apply_zero,
        neg_neg]
    rw [heq]
    have hcont := (Complex.continuous_ofReal.tendsto 1).comp hw_lim
    simpa only [Function.comp_def, Complex.ofReal_one] using hcont
  have hev_L : ∀ᶠ n in atTop, ∀ z : L, ‖Bn n z.1 - 1‖ < ε :=
    eventually_norm_sub_one_lt_of_tendsto_eval_zero hBn hBn_zero_lim hL_sub hL_comp hε
  have hev_K : ∀ᶠ n in atTop, ∀ z : K, ‖Bn n z.1 - φ z‖ < ε := by
    have h1w_lim : Tendsto (fun n ↦ 1 - (w n) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hw_lim.pow 2)
    filter_upwards [h1w_lim.eventually (gt_mem_nhds hε)] with n hn z
    have hwn := hw_mem n
    have hz_sph : z.1 ∈ sphere (0 : ℂ) 1 := hK_sub z.2
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
    have hz_ne : z.1 ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
    have hu_cb : z.1 * B₀ n z.1 ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, hz1, one_mul,
        (hB₀ n).norm_eq_one_of_mem_sphere hz_sph]
    have hv_cb : blaschkeFactor (w n : ℂ) (φ z) ∈ closedBall (0 : ℂ) 1 := by
      have hlt : ‖(w n : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hwn.1.le]; exact hwn.2
      rw [mem_closedBall_zero_iff,
        norm_blaschkeFactor_eq_one hlt (mem_sphere_zero_iff_norm.mpr (hφ z))]
    have hφ_cb : φ z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (hφ z).le
    rw [hBn_eq n z.1 (sphere_subset_closedBall hz_sph),
      ← blaschkeFactor_neg_blaschkeFactor_of_real hwn hφ_cb]
    have hlip := norm_blaschkeFactor_neg_sub_le hwn hu_cb hv_cb
    have hdiff_lt : ‖z.1 * B₀ n z.1 - blaschkeFactor (w n : ℂ) (φ z)‖ < (1 - w n) ^ 2 := by
      have hzψ : z.1 * ψ n z = blaschkeFactor (w n : ℂ) (φ z) := by
        change z.1 * (blaschkeFactor (w n : ℂ) (φ z) / z.1) = _
        exact mul_div_cancel₀ _ hz_ne
      rw [← hzψ, ← mul_sub, norm_mul, hz1, one_mul]
      exact hB₀_approx n z
    have hpos : 0 < (1 + w n) / (1 - w n) := div_pos (by linarith [hwn.1]) (sub_pos.mpr hwn.2)
    have h1r_ne : 1 - w n ≠ 0 := (sub_pos.mpr hwn.2).ne'
    calc ‖blaschkeFactor (-(w n : ℂ)) (z.1 * B₀ n z.1) -
            blaschkeFactor (-(w n : ℂ)) (blaschkeFactor (w n : ℂ) (φ z))‖
        ≤ ((1 + w n) / (1 - w n)) * ‖z.1 * B₀ n z.1 - blaschkeFactor (w n : ℂ) (φ z)‖ := hlip
      _ < ((1 + w n) / (1 - w n)) * (1 - w n) ^ 2 := mul_lt_mul_of_pos_left hdiff_lt hpos
      _ = 1 - (w n) ^ 2 := by field_simp [h1r_ne]; ring
      _ < ε := hn
  obtain ⟨n, hnK, hnL⟩ := (hev_K.and hev_L).exists
  exact ⟨Bn n, hBn n, hnK, hnL⟩

/-- **Simultaneous approximation by finite Blaschke products**: for every compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$, every compact subset
$L \subseteq B(0, 1)$, every unimodular continuous function $\varphi \in C(K, \mathbb{C})$
($\|\varphi(z)\| = 1$ on $K$), every $f \in \mathcal{B}$ (`unitBallHInfty`), and every
$\varepsilon > 0$, there exists a finite Blaschke product $B$ that simultaneously approximates
$\varphi$ within $\varepsilon$ on $K$ and $f$ within $\varepsilon$ on $L$. -/
theorem exists_finiteBlaschke_simul_approx_circle {K L : Set ℂ} {φ : C(K, ℂ)}
    {f : C(ball (0 : ℂ) 1, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ : ∀ z : K, ‖φ z‖ = 1) (hf : f ∈ unitBallHInfty) (hε : 0 < ε) :
    ∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
      (∀ z : K, ‖B z.1 - φ z‖ < ε) ∧
      ∀ z : L, ‖B z.1 - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  obtain ⟨B₀, hB₀, hB₀_L⟩ :=
    exists_finiteBlaschke_approx_on_compact_disc hL_sub hL_comp hf (half_pos hε)
  have hB₀_ne_K : ∀ z : K, B₀ z.1 ≠ 0 := fun z ↦ norm_ne_zero_iff.mp <| by
    rw [hB₀.norm_eq_one_of_mem_sphere (hK_sub z.2)]; exact one_ne_zero
  let ψ : C(K, ℂ) :=
    ⟨fun z : K ↦ φ z / B₀ z.1,
      φ.continuous.div
        (hB₀.continuousOn_closedBall.comp_continuous continuous_subtype_val
          fun z ↦ sphere_subset_closedBall (hK_sub z.2))
        hB₀_ne_K⟩
  have hψ_norm : ∀ z : K, ‖ψ z‖ = 1 := fun z ↦ by
    change ‖φ z / B₀ z.1‖ = 1
    rw [norm_div, hφ z, hB₀.norm_eq_one_of_mem_sphere (hK_sub z.2), div_one]
  obtain ⟨B₁, hB₁, hB₁_K, hB₁_L⟩ := exists_finiteBlaschke_simul_approx_one hK_sub hK_comp hK_null
    hL_sub hL_comp hψ_norm (half_pos hε)
  refine ⟨B₀ * B₁, hB₀.mul hB₁, fun z ↦ ?_, fun z ↦ ?_⟩
  · change ‖B₀ z.1 * B₁ z.1 - φ z‖ < ε
    have hid : B₀ z.1 * B₁ z.1 - φ z = B₀ z.1 * (B₁ z.1 - ψ z) := by
      change B₀ z.1 * B₁ z.1 - φ z = B₀ z.1 * (B₁ z.1 - φ z / B₀ z.1)
      rw [mul_sub, mul_div_cancel₀ _ (hB₀_ne_K z)]
    rw [hid, norm_mul, hB₀.norm_eq_one_of_mem_sphere (hK_sub z.2), one_mul]
    exact (hB₁_K z).trans (half_lt_self hε)
  · change ‖B₀ z.1 * B₁ z.1 - f ⟨z.1, hL_sub z.2⟩‖ < ε
    have hid : B₀ z.1 * B₁ z.1 - f ⟨z.1, hL_sub z.2⟩ =
        (B₀ z.1 - f ⟨z.1, hL_sub z.2⟩) * B₁ z.1 + f ⟨z.1, hL_sub z.2⟩ * (B₁ z.1 - 1) := by ring
    have hB₁_le : ‖B₁ z.1‖ ≤ 1 := (hB₁.norm_lt_one_of_mem_ball (hL_sub z.2)).le
    have hf_le : ‖f ⟨z.1, hL_sub z.2⟩‖ ≤ 1 := (mem_unitBallHInfty_iff.mp hf).2 _
    calc ‖B₀ z.1 * B₁ z.1 - f ⟨z.1, hL_sub z.2⟩‖
        ≤ ‖(B₀ z.1 - f ⟨z.1, hL_sub z.2⟩) * B₁ z.1‖ +
            ‖f ⟨z.1, hL_sub z.2⟩ * (B₁ z.1 - 1)‖ := hid ▸ norm_add_le _ _
      _ = ‖B₀ z.1 - f ⟨z.1, hL_sub z.2⟩‖ * ‖B₁ z.1‖ +
            ‖f ⟨z.1, hL_sub z.2⟩‖ * ‖B₁ z.1 - 1‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖B₀ z.1 - f ⟨z.1, hL_sub z.2⟩‖ * 1 + 1 * ‖B₁ z.1 - 1‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hB₁_le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hf_le (norm_nonneg _))
      _ < ε / 2 + ε / 2 := by linarith [hB₀_L z, hB₁_L z]
      _ = ε := add_halves ε

end SimultaneousApproximation

end Papers.arxiv_2511_06543
