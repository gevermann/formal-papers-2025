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

public import Papers.arxiv_2511_06543.Defs

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeApprox
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Circle

/-!
# Hahn--Banach Herglotz Boundary Separation and Carathéodory Approximation

Helper infrastructure for `Papers.arxiv-2511.06543.FisherCaratheodory`:
- Carathéodory's theorem on uniform approximation on compact subsets of $B(0, 1)$ by finite
  Blaschke products (`Complex.exists_finiteBlaschke_approx_on_compact_disc`).
- Rational Blaschke factorization of unimodular polynomial quotients
  (`Complex.exists_blaschkeProduct_eq_of_poly_div_norm_one`).
- Hahn--Banach and Löwner-type boundary separation producing Herglotz sums on arclength-zero
  compact subsets of $S^1$ (`Complex.exists_herglotz_im_gt_on_measure_zero`).

## Main declarations

- `Papers.arxiv_2511_06543.exists_finiteBlaschke_approx_on_compact_disc`: Carathéodory's theorem
  on uniform approximation on compact subsets $L \subseteq B(0, 1)$ of $f \in \mathcal{B}$ by finite
  Blaschke products.
- `Papers.arxiv_2511_06543.exists_blaschkeProduct_eq_of_poly_div_norm_one`: unimodular polynomial
  quotient on $S^1$ without poles in $\overline{\mathbb{D}}$ agrees with a finite Blaschke product
  on $\overline{\mathbb{D}}$.
- `Papers.arxiv_2511_06543.exists_herglotz_im_gt_on_measure_zero`: convex combination of boundary
  Herglotz kernels achieving arbitrarily large imaginary part on a compact arclength-zero subset
  $K \subseteq S^1$.

## Source correspondence

- `Blaschke.tex`:
  - `\label{caratheo}` (`lines 157–160`): `exists_finiteBlaschke_approx_on_compact_disc`.
  - `\label{fisher_cont}` (`lines 144–147`): supporting Löwner/Herglotz separation lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Carathéodory's theorem on compact subsets of the open unit disc -/

section Caratheodory

private lemma norm_neg_blaschkeFactor_sub_one_le {r R : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hR1 : R < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖-blaschkeFactor (r : ℂ) z - 1‖ ≤ 2 * (1 - r) / (1 - R) := by
  have hz_le : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hR_nn : 0 ≤ R := (norm_nonneg z).trans hz_le
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hden_ge : 1 - R ≤ ‖1 - (r : ℂ) * z‖ := by
    have hrz : ‖(r : ℂ) * z‖ ≤ R := by
      rw [norm_mul, Complex.norm_of_nonneg hr.1.le]
      exact (mul_le_mul_of_nonneg_left hz_le hr.1.le).trans (mul_le_of_le_one_left hR_nn hr.2.le)
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
    rw [norm_one] at htri
    linarith
  have hden_ne : 1 - (r : ℂ) * z ≠ 0 := norm_pos_iff.mp (h1R.trans_le hden_ge)
  have hid : -blaschkeFactor (r : ℂ) z - 1 =
      -(((1 - r : ℝ) : ℂ) * (1 + z)) / (1 - (r : ℂ) * z) := by
    rw [blaschkeFactor_def, conj_ofReal, eq_div_iff hden_ne]
    calc (-((z - (r : ℂ)) / (1 - (r : ℂ) * z)) - 1) * (1 - (r : ℂ) * z)
        = -((z - (r : ℂ)) / (1 - (r : ℂ) * z) * (1 - (r : ℂ) * z)) - (1 - (r : ℂ) * z) := by ring
      _ = -(z - (r : ℂ)) - (1 - (r : ℂ) * z) := by rw [div_mul_cancel₀ _ hden_ne]
      _ = -(((1 - r : ℝ) : ℂ) * (1 + z)) := by push_cast; ring
  rw [hid, norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hr.2.le)]
  have h1z : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
      _ ≤ 2 := by linarith
  have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
  have hprod_nn : 0 ≤ (1 - r) * 2 := mul_nonneg h1r_nn zero_le_two
  calc (1 - r) * ‖1 + z‖ / ‖1 - (r : ℂ) * z‖
      ≤ (1 - r) * 2 / ‖1 - (r : ℂ) * z‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1z h1r_nn) (norm_nonneg _)
    _ ≤ (1 - r) * 2 / (1 - R) := div_le_div_of_nonneg_left hprod_nn h1R hden_ge
    _ = 2 * (1 - r) / (1 - R) := by ring

/-- **Carathéodory's theorem**: for every compact subset $L \subseteq B(0, 1)$, every holomorphic
function $f$ in the closed unit ball $\mathcal{B}$ (`unitBallHInfty`), and every $\varepsilon > 0$,
there exists a finite Blaschke product $B$ that approximates $f$ uniformly within $\varepsilon$ on
$L$. -/
theorem exists_finiteBlaschke_approx_on_compact_disc {L : Set ℂ} {f : C(ball (0 : ℂ) 1, ℂ)}
    {ε : ℝ} (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hf : f ∈ unitBallHInfty) (hε : 0 < ε) :
    ∃ B : ℂ → ℂ, IsFiniteBlaschkeProduct B ∧
      ∀ z : L, ‖B z.1 - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  rcases L.eq_empty_or_nonempty with rfl | hL_ne
  · refine ⟨blaschkeProduct 1 {0}, isFiniteBlaschkeProduct_iff.mpr
      ⟨1, {0}, isUnitDiscBlaschkeZeros_singleton.mpr (by simp), Multiset.singleton_ne_zero 0, rfl⟩,
      fun z ↦ False.elim z.2⟩
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := hL_comp.exists_isMaxOn hL_ne continuous_norm.continuousOn
  let R : ℝ := ‖z_max‖
  have hR0 : 0 ≤ R := norm_nonneg z_max
  have hR1 : R < 1 := mem_ball_zero_iff.mp (hL_sub hz_max_mem)
  have hL_cb : ∀ w ∈ L, w ∈ closedBall (0 : ℂ) R := fun w hw ↦
    mem_closedBall_zero_iff.mpr (hz_max hw)
  obtain ⟨hf_diff, hf_le⟩ := mem_unitBallHInfty_iff.mp hf
  have hf_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (discExtendZero f) :=
    isBoundedHolomorphicOn_iff.mpr ⟨hf_diff, 1, zero_le_one, fun z hz ↦ by
      rw [discExtendZero_of_mem f hz]; exact hf_le ⟨z, hz⟩⟩
  let F : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hf_hol
  have hF_norm : ‖F‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
      change ‖F.1 z‖ ≤ 1
      rw [coe_toHInftyBanachAlg_apply hf_hol z, discExtendZero_coe]
      exact hf_le z
  obtain ⟨u, A, hA, hA_approx⟩ :=
    exists_simpleFiniteBlaschke_approx F hF_norm hR0 hR1 (half_pos hε)
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · let r : ℝ := max (1 / 2) (1 - (1 - R) * ε / 8)
    have h1R_pos : 0 < 1 - R := sub_pos.mpr hR1
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_lt : r < 1 := max_lt (by norm_num) (sub_lt_self 1 (by positivity))
    have hr_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg hr_pos.le]; exact hr_lt
    refine ⟨blaschkeProduct (-u) {(r : ℂ)}, isFiniteBlaschkeProduct_iff.mpr
      ⟨-u, {(r : ℂ)}, isUnitDiscBlaschkeZeros_singleton.mpr hr_norm,
        Multiset.singleton_ne_zero _, rfl⟩, fun z ↦ ?_⟩
    have hz_cb : z.1 ∈ closedBall (0 : ℂ) R := hL_cb z.1 z.2
    have hu_approx := hA_approx z.1 hz_cb
    simp only [Finset.empty_val, blaschkeProduct_zero] at hu_approx
    rw [coe_toHInftyBanachAlg_apply hf_hol, discExtendZero_of_mem f (hL_sub z.2)] at hu_approx
    have hB_sub : ‖blaschkeProduct (-u) {(r : ℂ)} z.1 - (u : ℂ)‖ < ε / 2 := by
      rw [blaschkeProduct_singleton, Circle.coe_neg,
        show -(u : ℂ) * blaschkeFactor (r : ℂ) z.1 - (u : ℂ) =
          (u : ℂ) * (-blaschkeFactor (r : ℂ) z.1 - 1) by ring,
        norm_mul, Circle.norm_coe, one_mul]
      have h1 : 1 - r ≤ (1 - R) * ε / 8 := by linarith [le_max_right (1 / 2) (1 - (1 - R) * ε / 8)]
      calc ‖-blaschkeFactor (r : ℂ) z.1 - 1‖
          ≤ 2 * (1 - r) / (1 - R) := norm_neg_blaschkeFactor_sub_one_le ⟨hr_pos, hr_lt⟩ hR1 hz_cb
        _ ≤ 2 * ((1 - R) * ε / 8) / (1 - R) := by gcongr
        _ = ε / 4 := by field_simp [h1R_pos.ne']; ring
        _ < ε / 2 := by linarith
    calc ‖blaschkeProduct (-u) {(r : ℂ)} z.1 - f ⟨z.1, hL_sub z.2⟩‖
        ≤ ‖blaschkeProduct (-u) {(r : ℂ)} z.1 - (u : ℂ)‖ +
            ‖(u : ℂ) - f ⟨z.1, hL_sub z.2⟩‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hB_sub hu_approx
      _ = ε := add_halves ε
  · refine ⟨blaschkeProduct u A.val, isFiniteBlaschkeProduct_iff.mpr
      ⟨u, A.val, isUnitDiscBlaschkeZeros_iff.mpr fun a ha ↦ hA a (Finset.mem_val.mp ha),
        fun h0 ↦ Multiset.notMem_zero a₀ (h0 ▸ Finset.mem_val.mpr ha₀), rfl⟩, fun z ↦ ?_⟩
    have hu_approx := hA_approx z.1 (hL_cb z.1 z.2)
    rw [coe_toHInftyBanachAlg_apply hf_hol, discExtendZero_of_mem f (hL_sub z.2)] at hu_approx
    exact hu_approx.trans (half_lt_self hε)

end Caratheodory

/-! ### 2. Rational Blaschke factorizations of unimodular polynomial quotients -/

section PolyQuotientBlaschke

private lemma exists_poly_factor_of_le_roots (S : Multiset ℂ) :
    ∀ {P₀ : Polynomial ℂ}, P₀ ≠ 0 → S ≤ P₀.roots →
      ∃ R : Polynomial ℂ, P₀ = (S.map fun a ↦ Polynomial.X - Polynomial.C a).prod * R := by
  classical
  induction S using Multiset.induction_on with
  | empty => exact fun {P₀} _ _ ↦ ⟨P₀, by simp⟩
  | cons a S ih =>
    intro P₀ hP₀_ne hS
    have ha_root : a ∈ P₀.roots := Multiset.mem_of_le hS (Multiset.mem_cons_self a S)
    obtain ⟨P', hP'⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots ha_root)
    have hP'_ne : P' ≠ 0 := fun h0 ↦ hP₀_ne (by rw [hP', h0, mul_zero])
    have hS_le : S ≤ P'.roots := by
      have hroots := Polynomial.roots_mul (show (Polynomial.X - Polynomial.C a) * P' ≠ 0 from
        hP' ▸ hP₀_ne)
      rw [← hP', Polynomial.roots_X_sub_C] at hroots
      rw [hroots] at hS
      exact (Multiset.cons_le_cons_iff a).mp (by simpa using hS)
    obtain ⟨R, hR⟩ := ih hP'_ne hS_le
    exact ⟨R, by rw [hP', hR, Multiset.map_cons, Multiset.prod_cons, mul_assoc]⟩

/-- Any rational function $P / Q$ with $Q$ nonvanishing on $\overline{B(0, 1)}$ and
$\|P(z) / Q(z)\| = 1$ on $S^1$ agrees on $\overline{B(0, 1)}$ with a finite Blaschke product
whose zeros in $B(0, 1)$ match the roots of $P$ counted with multiplicity. -/
theorem exists_blaschkeProduct_eq_of_poly_div_norm_one {P Q : Polynomial ℂ}
    (hQ_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Q.eval z ≠ 0)
    (hnorm_one : ∀ z ∈ sphere (0 : ℂ) 1, ‖P.eval z / Q.eval z‖ = 1) :
    ∃ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A ∧
      (∀ a : ℂ, ‖a‖ < 1 → A.count a = P.rootMultiplicity a) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, P.eval z / Q.eval z = blaschkeProduct u A z := by
  classical
  have hP_ne : P ≠ 0 := fun h0 ↦ by simpa [h0] using hnorm_one (1 : ℂ) (by simp)
  let A : Multiset ℂ := P.roots.filter fun a ↦ ‖a‖ < 1
  have hA : IsUnitDiscBlaschkeZeros A :=
    isUnitDiscBlaschkeZeros_iff.mpr fun _ ha ↦ (Multiset.mem_filter.mp ha).2
  have hcount : ∀ a : ℂ, ‖a‖ < 1 → A.count a = P.rootMultiplicity a := fun a ha ↦ by
    simp [A, ha, Polynomial.count_roots]
  have hP_no_sph : ∀ z ∈ sphere (0 : ℂ) 1, P.eval z ≠ 0 := fun z hz h0 ↦
    zero_ne_one (by simpa [h0] using hnorm_one z hz : (0 : ℝ) = 1)
  obtain ⟨R, hPR⟩ := exists_poly_factor_of_le_roots A hP_ne (Multiset.filter_le _ _)
  have hR_ne : ∀ z ∈ closedBall (0 : ℂ) 1, R.eval z ≠ 0 := fun z hz hRz ↦ by
    have hR0 : R ≠ 0 := fun h0 ↦ hP_ne (by rw [hPR, h0, mul_zero])
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hz_lt | heq
    · have hroots_eq : P.roots = A + R.roots := by
        rw [hPR, Polynomial.roots_mul (hPR ▸ hP_ne)]
        congr 1; clear hPR hR0 hRz
        induction A using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have hmul_ne : (Polynomial.X - Polynomial.C a) *
              (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod ≠ 0 :=
            mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Multiset.prod_ne_zero fun h0 ↦ by
              obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h0; exact Polynomial.X_sub_C_ne_zero b hb)
          rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hmul_ne,
            Polynomial.roots_X_sub_C, ih]; simp
      have hcnt := congrArg (Multiset.count z) hroots_eq
      rw [Multiset.count_add, Polynomial.count_roots, hcount z hz_lt] at hcnt
      have hpos : 0 < Multiset.count z R.roots :=
        Multiset.count_pos.mpr ((Polynomial.mem_roots hR0).mpr hRz)
      omega
    · exact hP_no_sph z (mem_sphere_zero_iff_norm.mpr heq)
        (by rw [hPR, Polynomial.eval_mul, hRz, mul_zero])
  let q : ℂ → ℂ := fun z ↦
    ((A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod * R.eval z) / Q.eval z
  have hden_ne : ∀ z ∈ closedBall (0 : ℂ) 1, (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod ≠ 0 :=
    fun z hz ↦ Multiset.prod_ne_zero fun h0 ↦ by
      obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp h0
      exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha hz ha0
  have hq_diff : DifferentiableOn ℂ q (closedBall (0 : ℂ) 1) := by
    refine (DifferentiableOn.mul ?_ R.differentiableOn).div Q.differentiableOn hQ_ne
    clear hPR hR_ne hden_ne
    induction A using Multiset.induction_on with
    | empty => simp [differentiableOn_const]
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact ((differentiableOn_const 1).sub
        ((differentiableOn_const _).mul differentiableOn_id)).mul ih
  have hq_ne : ∀ z ∈ closedBall (0 : ℂ) 1, q z ≠ 0 := fun z hz ↦
    div_ne_zero (mul_ne_zero (hden_ne z hz) (hR_ne z hz)) (hQ_ne z hz)
  have hq_rel : ∀ z ∈ closedBall (0 : ℂ) 1, P.eval z / Q.eval z = blaschkeProduct 1 A z * q z :=
    fun z hz ↦ by
      have hbp : blaschkeProduct 1 A z =
          (A.map fun a ↦ z - a).prod / (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod := by
        rw [blaschkeProduct_def, Circle.coe_one, one_mul]
        clear hPR hR_ne hden_ne hq_diff hq_ne
        induction A using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.map_cons, Multiset.prod_cons, ih, blaschkeFactor_def, div_mul_div_comm]
      have hPeval : P.eval z = (A.map fun a ↦ z - a).prod * R.eval z := by
        rw [hPR, Polynomial.eval_mul]; congr 1
        clear hPR hR_ne hden_ne hq_diff hq_ne hbp
        induction A using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [ih]
      dsimp only [q]
      have hY : (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod ≠ 0 := hden_ne z hz
      have hQ := hQ_ne z hz
      rw [hbp, hPeval, div_mul_div_comm, div_eq_div_iff hQ (mul_ne_zero hY hQ)]
      ring
  have hq_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖q z‖ = 1 := fun z hz ↦ by
    simpa [hq_rel z (sphere_subset_closedBall hz), norm_blaschkeProduct_eq_one 1 hA hz]
      using hnorm_one z hz
  have hq_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖q z‖ ≤ 1 := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hq_diff.mono ball_subset_closedBall,
        by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hq_diff.continuousOn⟩
      (fun w hw ↦ by rw [frontier_ball (0 : ℂ) one_ne_zero] at hw; exact (hq_sph w hw).le)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have hq_ge : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖q z‖ := fun z hz ↦ by
    have hinv_diff : DifferentiableOn ℂ (fun w ↦ (q w)⁻¹) (closedBall (0 : ℂ) 1) :=
      hq_diff.inv hq_ne
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hinv_diff.mono ball_subset_closedBall,
        by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hinv_diff.continuousOn⟩ (C := 1)
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw; rw [norm_inv, hq_sph w hw, inv_one])
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [norm_inv] at hle
    exact (inv_le_one_iff₀.mp hle).resolve_left (not_le.mpr (norm_pos_iff.mpr (hq_ne z hz)))
  have hq0_norm : ‖q 0‖ = 1 := le_antisymm (hq_le 0 (mem_closedBall_self zero_le_one))
    (hq_ge 0 (mem_closedBall_self zero_le_one))
  have hq_const : EqOn q (fun _ ↦ q 0) (closedBall (0 : ℂ) 1) :=
    (Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball (hq_diff.mono ball_subset_closedBall) (mem_ball_self zero_lt_one)
      fun z hz ↦ show ‖q z‖ ≤ ‖q 0‖ by rw [hq0_norm]; exact hq_le z (ball_subset_closedBall hz))
    |>.of_subset_closure hq_diff.continuousOn continuousOn_const
      ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
  let u : Circle := ⟨q 0, mem_sphere_zero_iff_norm.mpr hq0_norm⟩
  refine ⟨u, A, hA, hcount, fun z hz ↦ ?_⟩
  rw [hq_rel z hz, hq_const hz]
  rw [blaschkeProduct_def, blaschkeProduct_def, Circle.coe_one, one_mul, mul_comm]

end PolyQuotientBlaschke

/-! ### 3. Hahn–Banach and Löwner boundary argument on arclength-zero circle subsets -/

section HerglotzBoundarySeparation

private lemma volume_preimage_exp_mul_I_eq_zero {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_null : μH[1] K = 0) :
    volume (Icc 0 (2 * Real.pi) ∩ (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) ⁻¹' K) = 0 := by
  set γ : ℝ → ℂ := circleMap 0 1
  have hγ_eq : (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) = γ := by ext θ; simp [γ, circleMap]
  rw [hγ_eq]
  let E : Set ℝ := Icc 0 (2 * Real.pi) ∩ γ ⁻¹' K
  have hE_meas : MeasurableSet E := measurableSet_Icc.inter
    (hK_comp.isClosed.measurableSet.preimage (continuous_circleMap 0 1).measurable)
  have hderiv : ∀ t : ℝ, ‖deriv γ t‖ = 1 := fun t ↦ by
    simp [γ, deriv_circleMap, norm_circleMap_zero]
  have hlip : LipschitzWith 1 γ :=
    lipschitzWith_of_nnNorm_deriv_le (differentiable_circleMap 0 1) fun t ↦ by
      rw [← norm_toNNReal, hderiv t, Real.toNNReal_one]
  let g : ℝ → ℝ≥0∞ := E.indicator fun _ ↦ 1
  have harea := (hlip.lipschitzOnWith (s := Icc 0 (2 * Real.pi)))
    |>.lintegral_enorm_deriv_mul_eq_lintegral_tsum (measurable_const.indicator hE_meas) (g := g)
  have hlhs : (∫⁻ t in Icc 0 (2 * Real.pi), ‖deriv γ t‖ₑ * g t) = volume E := by
    have h1 : ∀ t, ‖deriv γ t‖ₑ * g t = g t := fun t ↦ by
      rw [eNorm_eq_nnNorm, ← norm_toNNReal, hderiv t, Real.toNNReal_one, ENNReal.coe_one, one_mul]
    simp_rw [h1]
    rw [lintegral_indicator hE_meas, Measure.restrict_restrict hE_meas,
      inter_eq_self_of_subset_left inter_subset_left, setLIntegral_one]
  have hrhs : (∫⁻ y, ∑' t : ↥(Icc 0 (2 * Real.pi) ∩ γ ⁻¹' {y}), g t ∂μHE[1]) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_one]
    have hae : (fun y ↦ ∑' t : ↥(Icc 0 (2 * Real.pi) ∩ γ ⁻¹' {y}), g t) =ᵐ[μH[1]]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hK_null] with y hyK
      have hz : ∀ t : ↥(Icc 0 (2 * Real.pi) ∩ γ ⁻¹' {y}), g t = 0 := by
        rintro ⟨t, _, hty⟩
        have hγt : γ t = y := hty
        have htE : t ∉ E := fun ht ↦ hyK (hγt ▸ ht.2)
        exact indicator_of_notMem htE _
      simp [hz]
    rw [lintegral_congr_ae hae, lintegral_zero]
  exact hlhs.symm.trans (harea.trans hrhs)

private noncomputable def circleHerglotzImMap (K : Set ℂ) (ζ : Circle) (hζ : (ζ : ℂ) ∉ K) :
    C(K, ℝ) where
  toFun z := (((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).im
  continuous_toFun := by
    refine Complex.continuous_im.comp (Continuous.div
      (continuous_const.add continuous_subtype_val)
      (continuous_const.sub continuous_subtype_val)
      fun z ↦ sub_ne_zero.mpr fun h ↦ hζ (h ▸ z.2))

private lemma exists_normalized_pos_functional_of_disjoint {K : Set ℂ} [CompactSpace K]
    {M : ℝ} {S : Set C(K, ℝ)} (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    (hdisj : Disjoint {g : C(K, ℝ) | ∀ z : K, M < g z} S) :
    ∃ Λ : C(K, ℝ) →L[ℝ] ℝ, Λ (.const K 1) = 1 ∧
      (∀ h : C(K, ℝ), (∀ z : K, 0 ≤ h z) → 0 ≤ Λ h) ∧
      ∀ g ∈ S, Λ g ≤ M := by
  let U : Set C(K, ℝ) := {g : C(K, ℝ) | ∀ z : K, M < g z}
  have hU_open : IsOpen U := by
    have heq : U = {g : C(K, ℝ) | MapsTo g univ (Ioi M)} := by ext g; simp [U, MapsTo]
    exact heq ▸ ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
  have hU_conv : Convex ℝ U := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab z
    change M < a * g₁ z + b * g₂ z
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hg₂ z
    · have hb_nn : 0 ≤ b := hb
      have h1 : M * a < a * g₁ z := by linarith [mul_lt_mul_of_pos_left (hg₁ z) ha_pos]
      rcases eq_or_lt_of_le hb_nn with rfl | hb_pos
      · simp only [add_zero] at hab; subst hab; linarith
      · have h2 : M * b < b * g₂ z := by linarith [mul_lt_mul_of_pos_left (hg₂ z) hb_pos]
        linarith [show M * a + M * b = M by rw [← mul_add, hab, mul_one]]
  obtain ⟨f, u, hfU, hfS⟩ := geometric_hahn_banach_open hU_conv hU_open hS_conv hdisj
  let Λ₀ : C(K, ℝ) →L[ℝ] ℝ := -f
  let t₀ : ℝ := -u
  have hΛ₀_S : ∀ g ∈ S, Λ₀ g ≤ t₀ := fun g hg ↦ neg_le_neg (hfS g hg)
  have hΛ₀_U : ∀ g ∈ U, t₀ < Λ₀ g := fun g hg ↦ neg_lt_neg (hfU g hg)
  have hΛ₀_pos : ∀ h : C(K, ℝ), (∀ z : K, 0 ≤ h z) → 0 ≤ Λ₀ h := by
    intro h hh
    by_contra! hneg
    let c₀ : ℝ := Λ₀ (.const K (M + 1))
    have hden_pos : 0 < -Λ₀ h := neg_pos.mpr hneg
    let R : ℝ := (|c₀ - t₀| + 1) / (-Λ₀ h)
    have hR_pos : 0 < R := div_pos (by positivity) hden_pos
    have ha_mem : .const K (M + 1) + R • h ∈ U := fun z ↦ by
      change M < (M + 1) + R * h z
      nlinarith [mul_nonneg hR_pos.le (hh z)]
    have hlt := hΛ₀_U _ ha_mem
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hmul : R * Λ₀ h = -(|c₀ - t₀| + 1) := by
      dsimp only [R]
      rw [div_mul_eq_mul_div, div_eq_iff hden_pos.ne']
      ring
    linarith [le_abs_self (c₀ - t₀)]
  have hΛ₀_one : 0 < Λ₀ (.const K 1) := by
    refine lt_of_le_of_ne (hΛ₀_pos _ fun _ ↦ zero_le_one) fun heq ↦ ?_
    have heq0 : Λ₀ (.const K 1) = 0 := heq.symm
    have hall : ∀ h : C(K, ℝ), Λ₀ h = 0 := fun h ↦ by
      have hc : ∀ r : ℝ, Λ₀ (.const K r) = 0 := fun r ↦ by
        have hsmul : (.const K r : C(K, ℝ)) = r • .const K 1 := by ext; simp
        rw [hsmul, map_smul, smul_eq_mul, heq0, mul_zero]
      have h1 := hΛ₀_pos (.const K ‖h‖ - h) fun z ↦
        sub_nonneg.mpr ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm h z))
      have h2 := hΛ₀_pos (h + .const K ‖h‖) fun z ↦ by
        change 0 ≤ h z + ‖h‖
        have hneg : -‖h‖ ≤ h z := neg_le_of_abs_le (ContinuousMap.norm_coe_le_norm h z)
        linarith
      rw [map_sub, hc] at h1
      rw [map_add, hc] at h2
      linarith
    obtain ⟨g₀, hg₀⟩ := hS_ne
    have hU₀ : (.const K (M + 1) : C(K, ℝ)) ∈ U := fun _ ↦ by change M < M + 1; linarith
    linarith [hΛ₀_S g₀ hg₀, hΛ₀_U _ hU₀, hall g₀, hall (.const K (M + 1))]
  have ht₀_le : t₀ ≤ M * Λ₀ (.const K 1) := by
    by_contra! hgt
    let δ : ℝ := (t₀ - M * Λ₀ (.const K 1)) / (2 * Λ₀ (.const K 1))
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hgt) (by positivity)
    have hmem : ((M + δ) • .const K 1 : C(K, ℝ)) ∈ U := fun _ ↦ by
      change M < (M + δ) * 1; linarith
    have hlt := hΛ₀_U _ hmem
    rw [map_smul, smul_eq_mul] at hlt
    have hcalc : (M + δ) * Λ₀ (.const K 1) = (t₀ + M * Λ₀ (.const K 1)) / 2 := by
      dsimp only [δ]; field_simp [hΛ₀_one.ne']; ring
    linarith
  refine ⟨(Λ₀ (.const K 1))⁻¹ • Λ₀, ?_, fun h hh ↦ ?_, fun g hg ↦ ?_⟩
  · change (Λ₀ (.const K 1))⁻¹ * Λ₀ (.const K 1) = 1
    exact inv_mul_cancel₀ hΛ₀_one.ne'
  · exact mul_nonneg (inv_nonneg.mpr hΛ₀_one.le) (hΛ₀_pos h hh)
  · change (Λ₀ (.const K 1))⁻¹ * Λ₀ g ≤ M
    calc (Λ₀ (.const K 1))⁻¹ * Λ₀ g
        ≤ (Λ₀ (.const K 1))⁻¹ * (M * Λ₀ (.const K 1)) :=
          mul_le_mul_of_nonneg_left ((hΛ₀_S g hg).trans ht₀_le) (inv_nonneg.mpr hΛ₀_one.le)
      _ = M := by field_simp [hΛ₀_one.ne']

private noncomputable def complexifyCLM {X : Type*} [TopologicalSpace X]
    (Λ : C(X, ℝ) →L[ℝ] ℝ) : C(X, ℂ) →L[ℂ] ℂ where
  toFun f := (Λ (Complex.reCLM.compLeftContinuous ℝ X f) : ℂ) +
    (Λ (Complex.imCLM.compLeftContinuous ℝ X f) : ℂ) * I
  map_add' f g := by
    simp only [map_add, Complex.ofReal_add]
    ring
  map_smul' c f := by
    let reM := Complex.reCLM.compLeftContinuous ℝ X
    let imM := Complex.imCLM.compLeftContinuous ℝ X
    have hre : reM (c • f) = c.re • reM f - c.im • imM f := by
      ext x; simp [reM, imM, Complex.mul_re]
    have him : imM (c • f) = c.re • imM f + c.im • reM f := by
      ext x; simp [reM, imM, Complex.mul_im]
    change (Λ (reM (c • f)) : ℂ) + (Λ (imM (c • f)) : ℂ) * I =
      c * ((Λ (reM f) : ℂ) + (Λ (imM f) : ℂ) * I)
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    calc ((c.re : ℂ) * Λ (reM f) - (c.im : ℂ) * Λ (imM f)) +
          ((c.re : ℂ) * Λ (imM f) + (c.im : ℂ) * Λ (reM f)) * I
        = ((c.re : ℂ) + (c.im : ℂ) * I) * ((Λ (reM f) : ℂ) + (Λ (imM f) : ℂ) * I) +
            ((c.im : ℂ) * (Λ (imM f) : ℂ)) * (-1 - I ^ 2) := by ring
      _ = ((c.re : ℂ) + (c.im : ℂ) * I) * ((Λ (reM f) : ℂ) + (Λ (imM f) : ℂ) * I) := by
            rw [Complex.I_sq]; ring
      _ = c * ((Λ (reM f) : ℂ) + (Λ (imM f) : ℂ) * I) := by rw [Complex.re_add_im]
  cont := by fun_prop

private lemma exists_holomorphic_herglotz_of_pos_functional {K : Set ℂ} [CompactSpace K]
    [Nonempty K] (hK_sub : K ⊆ sphere (0 : ℂ) 1) (Λ : C(K, ℝ) →L[ℝ] ℝ)
    (hΛ_one : Λ (.const K 1) = 1) (hΛ_pos : ∀ h : C(K, ℝ), (∀ z : K, 0 ≤ h z) → 0 ≤ Λ h) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (0 : ℂ) 1) ∧ G 0 = 1 ∧
      (∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (G w).re) ∧
      ∀ (ζ : Circle) (hζ : (ζ : ℂ) ∉ K),
        Tendsto (fun r : ℝ ↦ G ((r : ℂ) * (ζ : ℂ))) (𝓝[<] (1 : ℝ))
          (𝓝 (-(Λ (circleHerglotzImMap K ζ hζ) : ℂ) * I)) := by
  classical
  have hz_sub_ne : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ∀ z : K, z.1 - w ≠ 0 := by
    intro w hw z h0
    have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hK_sub z.2)
    have h2 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [sub_eq_zero.mp h0] at h1; linarith
  let κ_ball : ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 → C(K, ℂ) := fun w hw ↦
    ⟨fun z : K ↦ (z.1 + w) / (z.1 - w),
      (continuous_subtype_val.add continuous_const).div
        (continuous_subtype_val.sub continuous_const) (hz_sub_ne hw)⟩
  let κ : ℂ → C(K, ℂ) := fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 then κ_ball w hw else 0
  have hκ_deriv : ∀ w₀ ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ κ w₀ := fun w₀ hw₀ ↦ by
    let κ' : C(K, ℂ) := ⟨fun z : K ↦ 2 * z.1 / (z.1 - w₀) ^ 2,
      (continuous_const.mul continuous_subtype_val).div
        ((continuous_subtype_val.sub continuous_const).pow 2)
        fun z ↦ pow_ne_zero 2 (hz_sub_ne hw₀ z)⟩
    refine HasDerivAt.differentiableAt (f' := κ') ?_
    rw [hasDerivAt_iff_tendsto]
    have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
    let δ : ℝ := (1 - ‖w₀‖) / 2
    have hδ_def : δ = (1 - ‖w₀‖) / 2 := rfl
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hw₀_lt)
    have hbound : ∀ᶠ w in 𝓝 w₀,
        ‖w - w₀‖⁻¹ * ‖κ w - κ w₀ - (w - w₀) • κ'‖ ≤ (2 / δ ^ 3) * ‖w - w₀‖ := by
      filter_upwards [ball_mem_nhds w₀ hδ_pos] with w hw_δ
      have hw_lt : ‖w - w₀‖ < δ := mem_ball_iff_norm.mp hw_δ
      have hw_ball : w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        linarith [norm_le_norm_add_norm_sub' w w₀, hδ_def]
      simp only [κ, hw_ball, hw₀, ↓reduceDIte]
      have hnorm_le : ‖κ_ball w hw_ball - κ_ball w₀ hw₀ - (w - w₀) • κ'‖ ≤
          (2 / δ ^ 3) * ‖w - w₀‖ ^ 2 := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ ?_
        have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hK_sub z.2)
        have hzw_ge : δ ≤ ‖z.1 - w‖ := by
          have := norm_sub_norm_le z.1 w
          have := norm_le_norm_add_norm_sub' w w₀
          linarith [hδ_def]
        have hzw₀_ge : δ ≤ ‖z.1 - w₀‖ := by
          have := norm_sub_norm_le z.1 w₀
          linarith [hδ_def]
        have hzw_ne : z.1 - w ≠ 0 := hz_sub_ne hw_ball z
        have hzw₀_ne : z.1 - w₀ ≠ 0 := hz_sub_ne hw₀ z
        change ‖(z.1 + w) / (z.1 - w) - (z.1 + w₀) / (z.1 - w₀) -
          (w - w₀) * (2 * z.1 / (z.1 - w₀) ^ 2)‖ ≤ (2 / δ ^ 3) * ‖w - w₀‖ ^ 2
        have hid : (z.1 + w) / (z.1 - w) - (z.1 + w₀) / (z.1 - w₀) -
            (w - w₀) * (2 * z.1 / (z.1 - w₀) ^ 2) =
            2 * z.1 * (w - w₀) ^ 2 / ((z.1 - w) * (z.1 - w₀) ^ 2) := by
          field_simp [hzw_ne, hzw₀_ne]; ring
        rw [hid, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hz1, mul_one, norm_pow,
          norm_mul, norm_pow]
        have hden : δ ^ 3 ≤ ‖z.1 - w‖ * ‖z.1 - w₀‖ ^ 2 := by
          calc δ ^ 3 = δ * δ ^ 2 := by ring
            _ ≤ ‖z.1 - w‖ * ‖z.1 - w₀‖ ^ 2 :=
              mul_le_mul hzw_ge (pow_le_pow_left₀ hδ_pos.le hzw₀_ge 2) (by positivity)
                (norm_nonneg _)
        calc 2 * ‖w - w₀‖ ^ 2 / (‖z.1 - w‖ * ‖z.1 - w₀‖ ^ 2)
            ≤ 2 * ‖w - w₀‖ ^ 2 / δ ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (2 / δ ^ 3) * ‖w - w₀‖ ^ 2 := by ring
      rcases eq_or_ne ‖w - w₀‖ 0 with h0 | hne
      · simp [h0]
      · calc ‖w - w₀‖⁻¹ * ‖κ_ball w hw_ball - κ_ball w₀ hw₀ - (w - w₀) • κ'‖
            ≤ ‖w - w₀‖⁻¹ * ((2 / δ ^ 3) * ‖w - w₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (norm_nonneg _))
          _ = (2 / δ ^ 3) * ‖w - w₀‖ := by field_simp [hne]
    have hlim0 : Tendsto (fun w ↦ (2 / δ ^ 3) * ‖w - w₀‖) (𝓝 w₀) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ ↦ (2 / δ ^ 3) * ‖w - w₀‖) :=
        continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))
      simpa using hc.tendsto w₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ by positivity) hbound
  let ΛC : C(K, ℂ) →L[ℂ] ℂ := complexifyCLM Λ
  let G : ℂ → ℂ := fun w ↦ ΛC (κ w)
  refine ⟨G, fun w hw ↦ (ΛC.differentiableAt.comp w (hκ_deriv w hw)).differentiableWithinAt, ?_,
    fun w hw ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hκ0 : κ 0 = .const K 1 := by
      simp only [κ, h0, ↓reduceDIte]
      ext z
      have hz_ne : z.1 ≠ 0 := norm_ne_zero_iff.mp
        ((mem_sphere_zero_iff_norm.mp (hK_sub z.2)).symm ▸ one_ne_zero)
      change (z.1 + 0) / (z.1 - 0) = 1
      simp [hz_ne]
    change ΛC (κ 0) = 1
    rw [hκ0]
    have hre1 : Complex.reCLM.compLeftContinuous ℝ K (.const K 1) = .const K 1 := by ext; simp
    have him1 : Complex.imCLM.compLeftContinuous ℝ K (.const K 1) = 0 := by ext; simp
    change (Λ (Complex.reCLM.compLeftContinuous ℝ K (.const K 1)) : ℂ) +
      (Λ (Complex.imCLM.compLeftContinuous ℝ K (.const K 1)) : ℂ) * I = 1
    rw [hre1, him1, hΛ_one, map_zero]
    simp
  · change 0 ≤ (ΛC (κ w)).re
    simp only [κ, hw, ↓reduceDIte]
    change 0 ≤ ((Λ (Complex.reCLM.compLeftContinuous ℝ K (κ_ball w hw)) : ℂ) +
      (Λ (Complex.imCLM.compLeftContinuous ℝ K (κ_ball w hw)) : ℂ) * I).re
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero]
    refine hΛ_pos _ fun z ↦ ?_
    change 0 ≤ ((z.1 + w) / (z.1 - w)).re
    have hle := le_re_herglotzRieszKernel (c := 0) (R := 1) (z := z.1) (w := w)
      (hK_sub z.2) hw
    have hnn : 0 ≤ (1 - ‖w - 0‖) / (1 + ‖w - 0‖) :=
      div_nonneg (sub_nonneg.mpr (by simpa using (mem_ball_zero_iff.mp hw).le)) (by positivity)
    simpa using hnn.trans hle
  · obtain ⟨z_min, _, hz_min⟩ := isCompact_univ.exists_isMinOn
      (univ_nonempty : (univ : Set K).Nonempty)
      (continuous_norm.comp (continuous_const.sub continuous_subtype_val)).continuousOn
    set d : ℝ := ‖(ζ : ℂ) - z_min.1‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hζ (h ▸ z_min.2))
    have hd_le : ∀ z : K, d ≤ ‖(ζ : ℂ) - z.1‖ := fun z ↦ hz_min (mem_univ z)
    let kMap := circleHerglotzImMap K ζ hζ
    let limMap : C(K, ℂ) :=
      ⟨fun z : K ↦ -(kMap z : ℂ) * I, (Complex.continuous_ofReal.comp kMap.continuous).neg.mul
        continuous_const⟩
    have hlim_val : ∀ z : K, (z.1 + (ζ : ℂ)) / (z.1 - (ζ : ℂ)) = limMap z := fun z ↦ by
      have hneg_div : (z.1 + (ζ : ℂ)) / (z.1 - (ζ : ℂ)) =
          -(((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)) := by
        rw [show z.1 - (ζ : ℂ) = -((ζ : ℂ) - z.1) by ring, div_neg, add_comm]
      have hre0 : (((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).re = 0 := by
        have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z.1)) (ζ : ℂ)
        simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
          Circle.norm_coe, mem_sphere_zero_iff_norm.mp (hK_sub z.2), one_pow, sub_self,
          zero_div] at hp
        exact hp.symm
      have hreim := Complex.re_add_im (((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1))
      rw [hre0, Complex.ofReal_zero, zero_add] at hreim
      rw [hneg_div, ← hreim]
      change -(↑(((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).im * I) =
        -(↑(((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).im) * I
      ring
    have hκ_tend : Tendsto (fun r : ℝ ↦ κ ((r : ℂ) * (ζ : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 limMap) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      let δ₀ : ℝ := min (d / 2) (d ^ 2 * η / 8)
      have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hd_pos) (by positivity)
      filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ₀_pos))] with r hr
      have hr0 : 0 < r := (le_max_left 0 (1 - δ₀)).trans_lt hr.1
      have hr_ball : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
        exact hr.2
      simp only [κ, hr_ball, ↓reduceDIte, dist_eq_norm]
      have h1r_lt : 1 - r < δ₀ := by linarith [(le_max_right 0 (1 - δ₀)).trans_lt hr.1]
      have hle : ‖κ_ball ((r : ℂ) * (ζ : ℂ)) hr_ball - limMap‖ ≤ (4 / d ^ 2) * (1 - r) := by
        refine (ContinuousMap.norm_le _
          (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le))).mpr fun z ↦ ?_
        change ‖(z.1 + (r : ℂ) * (ζ : ℂ)) / (z.1 - (r : ℂ) * (ζ : ℂ)) - limMap z‖ ≤ _
        rw [← hlim_val z]
        have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hK_sub z.2)
        have hdz : d ≤ ‖z.1 - (ζ : ℂ)‖ := by rw [norm_sub_rev]; exact hd_le z
        have hdr : d / 2 ≤ ‖z.1 - (r : ℂ) * (ζ : ℂ)‖ := by
          have hsub : z.1 - (r : ℂ) * (ζ : ℂ) =
              (z.1 - (ζ : ℂ)) + ((1 - r : ℝ) : ℂ) * (ζ : ℂ) := by push_cast; ring
          have htri := norm_sub_norm_le (z.1 - (ζ : ℂ)) (-(((1 - r : ℝ) : ℂ) * (ζ : ℂ)))
          rw [sub_neg_eq_add, ← hsub, norm_neg, norm_mul,
            Complex.norm_of_nonneg (sub_nonneg.mpr hr.2.le), Circle.norm_coe, mul_one] at htri
          have : δ₀ ≤ d / 2 := min_le_left _ _
          linarith
        have hne1 : z.1 - (r : ℂ) * (ζ : ℂ) ≠ 0 := hz_sub_ne hr_ball z
        have hne2 : z.1 - (ζ : ℂ) ≠ 0 := norm_pos_iff.mp (hd_pos.trans_le hdz)
        have hid : (z.1 + (r : ℂ) * (ζ : ℂ)) / (z.1 - (r : ℂ) * (ζ : ℂ)) -
            (z.1 + (ζ : ℂ)) / (z.1 - (ζ : ℂ)) =
            -(2 * z.1 * ((1 - r : ℝ) : ℂ) * (ζ : ℂ)) /
              ((z.1 - (r : ℂ) * (ζ : ℂ)) * (z.1 - (ζ : ℂ))) := by
          field_simp [hne1, hne2]; push_cast; ring
        rw [hid, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hz1,
          Complex.norm_of_nonneg (sub_nonneg.mpr hr.2.le), Circle.norm_coe, mul_one, mul_one,
          norm_mul]
        have hden : d ^ 2 / 2 ≤ ‖z.1 - (r : ℂ) * (ζ : ℂ)‖ * ‖z.1 - (ζ : ℂ)‖ := by
          calc d ^ 2 / 2 = (d / 2) * d := by ring
            _ ≤ ‖z.1 - (r : ℂ) * (ζ : ℂ)‖ * ‖z.1 - (ζ : ℂ)‖ :=
              mul_le_mul hdr hdz hd_pos.le (norm_nonneg _)
        calc 2 * (1 - r) / (‖z.1 - (r : ℂ) * (ζ : ℂ)‖ * ‖z.1 - (ζ : ℂ)‖)
            ≤ 2 * (1 - r) / (d ^ 2 / 2) :=
              div_le_div_of_nonneg_left (by linarith [hr.2]) (by positivity) hden
          _ = (4 / d ^ 2) * (1 - r) := by ring
      have hδ₀_le : δ₀ ≤ d ^ 2 * η / 8 := min_le_right _ _
      calc ‖κ_ball ((r : ℂ) * (ζ : ℂ)) hr_ball - limMap‖
          ≤ (4 / d ^ 2) * (1 - r) := hle
        _ < (4 / d ^ 2) * δ₀ := mul_lt_mul_of_pos_left h1r_lt (by positivity)
        _ ≤ (4 / d ^ 2) * (d ^ 2 * η / 8) :=
            mul_le_mul_of_nonneg_left hδ₀_le (by positivity)
        _ = η / 2 := by field_simp [hd_pos.ne']; ring
        _ < η := half_lt_self hη
    have hΛC_lim : ΛC limMap = -(Λ kMap : ℂ) * I := by
      have hre : Complex.reCLM.compLeftContinuous ℝ K limMap = 0 := by
        ext z; change (-(kMap z : ℂ) * I).re = 0; simp
      have him : Complex.imCLM.compLeftContinuous ℝ K limMap = -kMap := by
        ext z; change (-(kMap z : ℂ) * I).im = -kMap z; simp
      change (Λ (Complex.reCLM.compLeftContinuous ℝ K limMap) : ℂ) +
        (Λ (Complex.imCLM.compLeftContinuous ℝ K limMap) : ℂ) * I = -(Λ kMap : ℂ) * I
      rw [hre, him, map_zero, map_neg]
      simp
    exact hΛC_lim ▸ ΛC.continuous.continuousAt.tendsto.comp hκ_tend

private lemma cayley_imag_norm_and_dist {M y : ℝ} (hM : 0 < M) (hy : -M ≤ y) :
    let y₀ : ℝ := -2 * M - 2
    let ω₀ : ℂ := ((y₀ : ℂ) * I - 1) / ((y₀ : ℂ) * I + 1)
    let z : ℂ := ((y : ℂ) * I - 1) / ((y : ℂ) * I + 1)
    ‖ω₀‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / (2 * M + 3) ≤ ‖1 - starRingEnd ℂ ω₀ * z‖ := by
  intro y₀ ω₀ z
  have hnorm_aux : ∀ t : ℝ, ((t : ℂ) * I + 1) ≠ 0 ∧
      ‖((t : ℂ) * I - 1) / ((t : ℂ) * I + 1)‖ = 1 := fun t ↦ by
    have hsq1 : Complex.normSq ((t : ℂ) * I + 1) = t ^ 2 + 1 := by
      rw [show (t : ℂ) * I + 1 = (1 : ℝ) + (t : ℂ) * I by push_cast; ring,
        Complex.normSq_add_mul_I]; ring
    have hsq2 : Complex.normSq ((t : ℂ) * I - 1) = t ^ 2 + 1 := by
      rw [show (t : ℂ) * I - 1 = (-1 : ℝ) + (t : ℂ) * I by push_cast; ring,
        Complex.normSq_add_mul_I]; ring
    have hne : (t : ℂ) * I + 1 ≠ 0 :=
      Complex.normSq_pos.mp (by rw [hsq1]; positivity)
    have hn_eq : ‖(t : ℂ) * I - 1‖ = ‖(t : ℂ) * I + 1‖ := by
      have h1 : ‖(t : ℂ) * I - 1‖ ^ 2 = ‖(t : ℂ) * I + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq1, hsq2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
    exact ⟨hne, by rw [norm_div, hn_eq, div_self (norm_ne_zero_iff.mpr hne)]⟩
  obtain ⟨hy₀_ne, hω₀_norm⟩ := hnorm_aux y₀
  obtain ⟨hy_ne, hz_norm⟩ := hnorm_aux y
  refine ⟨hω₀_norm, hz_norm, ?_⟩
  have hconj_mul : ‖1 - starRingEnd ℂ ω₀ * z‖ = ‖z - ω₀‖ := by
    have hmul : ω₀ * starRingEnd ℂ ω₀ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω₀_norm, one_pow, Complex.ofReal_one]
    calc ‖1 - starRingEnd ℂ ω₀ * z‖
        = ‖ω₀‖ * ‖1 - starRingEnd ℂ ω₀ * z‖ := by rw [hω₀_norm, one_mul]
      _ = ‖ω₀ * (1 - starRingEnd ℂ ω₀ * z)‖ := (norm_mul _ _).symm
      _ = ‖ω₀ - z‖ := by
          congr 1; calc ω₀ * (1 - starRingEnd ℂ ω₀ * z)
              = ω₀ - (ω₀ * starRingEnd ℂ ω₀) * z := by ring
            _ = ω₀ - z := by rw [hmul, one_mul]
      _ = ‖z - ω₀‖ := norm_sub_rev _ _
  rw [hconj_mul]
  have hdiff : z - ω₀ =
      (2 * ((y - y₀ : ℝ) : ℂ) * I) / (((y : ℂ) * I + 1) * ((y₀ : ℂ) * I + 1)) := by
    dsimp only [z, ω₀]
    rw [div_sub_div _ _ hy_ne hy₀_ne]
    congr 1; push_cast; ring
  have hsq : ‖z - ω₀‖ ^ 2 = 4 * (y - y₀) ^ 2 / ((y ^ 2 + 1) * (y₀ ^ 2 + 1)) := by
    rw [hdiff, norm_div, div_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, norm_I, mul_one, mul_pow, sq_abs, norm_mul, mul_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      show (y : ℂ) * I + 1 = (1 : ℝ) + (y : ℂ) * I by push_cast; ring,
      show (y₀ : ℂ) * I + 1 = (1 : ℝ) + (y₀ : ℂ) * I by push_cast; ring,
      Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
    ring
  suffices hsq_le : (1 / (2 * M + 3)) ^ 2 ≤ ‖z - ω₀‖ ^ 2 from
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_le
  rw [hsq, div_pow, one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : y ^ 2 + 1 ≤ 2 * (y - y₀) ^ 2 := by
    dsimp only [y₀]; nlinarith [sq_nonneg (y + M)]
  have hy₀_bound : y₀ ^ 2 + 1 ≤ 2 * (2 * M + 3) ^ 2 := by
    dsimp only [y₀]; nlinarith
  nlinarith [mul_le_mul hpoly hy₀_bound (by positivity) (by positivity)]

private lemma false_of_herglotz_radial_im_ge {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_null : μH[1] K = 0) {M : ℝ} (hM : 0 < M) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1)) (hG0 : G 0 = 1)
    (hG_re : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (G w).re)
    (hG_rad : ∀ (ζ : Circle), (ζ : ℂ) ∉ K → ∃ y : ℝ, -M ≤ y ∧
      Tendsto (fun r : ℝ ↦ G ((r : ℂ) * (ζ : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 ((y : ℂ) * I))) :
    False := by
  classical
  let Θ : ℂ → ℂ := fun w ↦ (G w - 1) / (G w + 1)
  have hG_add_ne : ∀ w ∈ ball (0 : ℂ) 1, G w + 1 ≠ 0 := fun w hw h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith [hG_re w hw]
  have hΘ_diff : DifferentiableOn ℂ Θ (ball (0 : ℂ) 1) :=
    (hG_diff.sub (differentiableOn_const 1)).div
      (hG_diff.add (differentiableOn_const 1)) hG_add_ne
  have hΘ0 : Θ 0 = 0 := by simp [Θ, hG0]
  have hΘ_le : ∀ w ∈ ball (0 : ℂ) 1, ‖Θ w‖ ≤ 1 := fun w hw ↦ by
    dsimp only [Θ]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hG_add_ne w hw))]
    have hsq : ‖G w - 1‖ ^ 2 ≤ ‖G w + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im,
        add_zero]
      nlinarith [hG_re w hw]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let y₀ : ℝ := -2 * M - 2
  let ω₀ : ℂ := ((y₀ : ℂ) * I - 1) / ((y₀ : ℂ) * I + 1)
  have hω₀_norm : ‖ω₀‖ = 1 := (cayley_imag_norm_and_dist hM (le_rfl : -M ≤ -M)).1
  let δ : ℝ := 1 / (2 * M + 3)
  have hδ_pos : 0 < δ := by positivity
  let s : ℝ := 1 - δ ^ 2 / 16
  have hs_pos : 0 < s := by
    have hδ_lt : δ < 1 / 3 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [s]; nlinarith
  have hs_lt : s < 1 := by dsimp only [s]; nlinarith [sq_pos_of_pos hδ_pos]
  have h1s_le : 1 - s ≤ δ / 2 := by
    have hδ_lt : δ < 1 / 3 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [s]; nlinarith
  let F_s : ℂ → ℂ := fun w ↦
    (1 + (s : ℂ) * starRingEnd ℂ ω₀ * Θ w) / (1 - (s : ℂ) * starRingEnd ℂ ω₀ * Θ w)
  have hF_den_ge : ∀ w ∈ ball (0 : ℂ) 1,
      1 - s ≤ ‖1 - (s : ℂ) * starRingEnd ℂ ω₀ * Θ w‖ := fun w hw ↦ by
    have hle : ‖(s : ℂ) * starRingEnd ℂ ω₀ * Θ w‖ ≤ s := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hs_pos.le, RCLike.norm_conj, hω₀_norm,
        mul_one]
      exact mul_le_of_le_one_right hs_pos.le (hΘ_le w hw)
    have htri := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * starRingEnd ℂ ω₀ * Θ w)
    rw [norm_one] at htri; linarith
  have hF_diff : DifferentiableOn ℂ F_s (ball (0 : ℂ) 1) := by
    have hc : DifferentiableOn ℂ (fun w ↦ (s : ℂ) * starRingEnd ℂ ω₀ * Θ w) (ball (0 : ℂ) 1) :=
      (differentiableOn_const ((s : ℂ) * starRingEnd ℂ ω₀)).mul hΘ_diff
    exact ((differentiableOn_const 1).add hc).div ((differentiableOn_const 1).sub hc) fun w hw ↦
      norm_pos_iff.mp ((sub_pos.mpr hs_lt).trans_le (hF_den_ge w hw))
  have hF0 : F_s 0 = 1 := by simp [F_s, hΘ0]
  have hF_bound : ∀ w ∈ ball (0 : ℂ) 1, ‖F_s w‖ ≤ (1 + s) / (1 - s) := fun w hw ↦ by
    dsimp only [F_s]
    rw [norm_div]
    have hnum : ‖1 + (s : ℂ) * starRingEnd ℂ ω₀ * Θ w‖ ≤ 1 + s := by
      calc ‖1 + (s : ℂ) * starRingEnd ℂ ω₀ * Θ w‖
          ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * starRingEnd ℂ ω₀ * Θ w‖ := norm_add_le _ _
        _ ≤ 1 + s := by
            rw [norm_one, norm_mul, norm_mul, Complex.norm_of_nonneg hs_pos.le, RCLike.norm_conj,
              hω₀_norm, mul_one]
            linarith [mul_le_of_le_one_right hs_pos.le (hΘ_le w hw)]
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hs_lt) (hF_den_ge w hw))
  let r_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem : ∀ n : ℕ, r_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨?_, sub_lt_self 1 (div_pos zero_lt_one (by positivity))⟩
    dsimp only [r_seq]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
  have hr_tend : Tendsto r_seq atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hr_mem n).2⟩
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa [r_seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hcm_mem : ∀ (n : ℕ) (θ : ℝ), circleMap 0 (r_seq n) θ ∈ ball (0 : ℂ) 1 := fun n θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr_mem n).1]; exact (hr_mem n).2
  have hint_eq : ∀ n : ℕ,
      ∫ θ, (F_s (circleMap 0 (r_seq n) θ)).re ∂μ₀ = 2 * Real.pi := fun n ↦ by
    have hrn := hr_mem n
    have hsub : closedBall (0 : ℂ) (r_seq n) ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hrn.2
    have hdcl : DiffContOnCl ℂ F_s (ball (0 : ℂ) |(r_seq n)|) := by
      rw [abs_of_pos hrn.1]
      exact ⟨hF_diff.mono (ball_subset_closedBall.trans hsub),
        by rw [closure_ball 0 hrn.1.ne']; exact hF_diff.continuousOn.mono hsub⟩
    have hci : CircleIntegrable F_s 0 (r_seq n) :=
      (hF_diff.continuousOn.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable hrn.1.le
    have havg : Real.circleAverage (Complex.reCLM ∘ F_s) 0 (r_seq n) = 1 := by
      rw [Complex.reCLM.circleAverage_comp_comm hci, hdcl.circleAverage, hF0]; rfl
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul] at havg
    exact (inv_mul_eq_one₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp havg |>.symm
  let g_lim : ℝ → ℝ := fun θ ↦
    if hθ : exp ((θ : ℂ) * I) ∉ K then
      let ζ : Circle := ⟨exp ((θ : ℂ) * I),
        mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩
      let y : ℝ := (hG_rad ζ hθ).choose
      let z_star : ℂ := ((y : ℂ) * I - 1) / ((y : ℂ) * I + 1)
      ((1 + (s : ℂ) * starRingEnd ℂ ω₀ * z_star) /
        (1 - (s : ℂ) * starRingEnd ℂ ω₀ * z_star)).re
    else 0
  have hg_lim_le : ∀ θ : ℝ, g_lim θ ≤ 1 / 2 := fun θ ↦ by
    dsimp only [g_lim]
    by_cases hθ : exp ((θ : ℂ) * I) ∉ K
    · rw [dite_eq_left hθ]
      set ζ : Circle := ⟨exp ((θ : ℂ) * I),
        mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩
      set y : ℝ := (hG_rad ζ hθ).choose
      have hy : -M ≤ y := (hG_rad ζ hθ).choose_spec.1
      set z_star : ℂ := ((y : ℂ) * I - 1) / ((y : ℂ) * I + 1)
      obtain ⟨_, hz_norm, hdist_ge⟩ := cayley_imag_norm_and_dist hM hy
      set w_star : ℂ := (s : ℂ) * starRingEnd ℂ ω₀ * z_star
      have hw_norm : ‖w_star‖ = s := by
        dsimp only [w_star]
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hs_pos.le, RCLike.norm_conj, hω₀_norm,
          hz_norm, mul_one, mul_one]
      have hden_ge : δ / 2 ≤ ‖1 - w_star‖ := by
        have hsub : 1 - w_star =
            (1 - starRingEnd ℂ ω₀ * z_star) + ((1 - s : ℝ) : ℂ) * starRingEnd ℂ ω₀ * z_star := by
          dsimp only [w_star]; push_cast; ring
        have htri := norm_sub_norm_le (1 - starRingEnd ℂ ω₀ * z_star)
          (-(((1 - s : ℝ) : ℂ) * starRingEnd ℂ ω₀ * z_star))
        rw [sub_neg_eq_add, ← hsub, norm_neg, norm_mul, norm_mul,
          Complex.norm_of_nonneg (sub_nonneg.mpr hs_lt.le), RCLike.norm_conj, hω₀_norm, hz_norm,
          mul_one, mul_one] at htri
        linarith
      have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w_star)) (1 : ℂ)
      simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
        norm_one, one_pow, hw_norm] at hp
      change ((1 + w_star) / (1 - w_star)).re ≤ 1 / 2
      rw [← hp]
      have hden_sq : (δ / 2) ^ 2 ≤ ‖1 - w_star‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_ge 2
      have hnum_le : 1 - s ^ 2 ≤ 2 * (1 - s) := by nlinarith
      calc (1 - s ^ 2) / ‖1 - w_star‖ ^ 2
          ≤ 2 * (1 - s) / ‖1 - w_star‖ ^ 2 :=
            div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
        _ ≤ 2 * (1 - s) / (δ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden_sq
        _ = 1 / 2 := by dsimp only [s]; field_simp [hδ_pos.ne']; ring
    · rw [dite_eq_right hθ]; norm_num
  have hae_notMem : ∀ᵐ (θ : ℝ) ∂μ₀, exp ((θ : ℂ) * I) ∉ K := by
    rw [ae_iff]
    have hsub : {θ : ℝ | ¬exp ((θ : ℂ) * I) ∉ K} ∩ Ioc 0 (2 * Real.pi) ⊆
        Icc 0 (2 * Real.pi) ∩ (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) ⁻¹' K := by
      rintro θ ⟨hθK, hθI⟩
      exact ⟨Ioc_subset_Icc_self hθI, not_not.mp hθK⟩
    rw [Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono_null hsub (volume_preimage_exp_mul_I_eq_zero hK_comp hK_null)
  have hae_tend : ∀ᵐ (θ : ℝ) ∂μ₀,
      Tendsto (fun n ↦ (F_s (circleMap 0 (r_seq n) θ)).re) atTop (𝓝 (g_lim θ)) := by
    filter_upwards [hae_notMem] with θ hθ
    dsimp only [g_lim]
    rw [dite_eq_left hθ]
    set ζ : Circle := ⟨exp ((θ : ℂ) * I),
      mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩
    set y : ℝ := (hG_rad ζ hθ).choose
    have hGy : Tendsto (fun n ↦ G (circleMap 0 (r_seq n) θ)) atTop (𝓝 ((y : ℂ) * I)) := by
      have heq : (fun n ↦ G (circleMap 0 (r_seq n) θ)) =
          (fun r : ℝ ↦ G ((r : ℂ) * (ζ : ℂ))) ∘ r_seq := by
        ext n; simp [ζ, circleMap]
      rw [heq]
      exact (hG_rad ζ hθ).choose_spec.2.comp hr_tend
    have hy_add_ne : (y : ℂ) * I + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have hΘy : Tendsto (fun n ↦ Θ (circleMap 0 (r_seq n) θ)) atTop
        (𝓝 (((y : ℂ) * I - 1) / ((y : ℂ) * I + 1))) :=
      (hGy.sub tendsto_const_nhds).div (hGy.add tendsto_const_nhds) hy_add_ne
    set z_star : ℂ := ((y : ℂ) * I - 1) / ((y : ℂ) * I + 1)
    obtain ⟨_, hz_norm, hdist_ge⟩ := cayley_imag_norm_and_dist hM (hG_rad ζ hθ).choose_spec.1
    have hden_ne : 1 - (s : ℂ) * starRingEnd ℂ ω₀ * z_star ≠ 0 := by
      intro h0
      have h1 : ‖(s : ℂ) * starRingEnd ℂ ω₀ * z_star‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hs_pos.le, RCLike.norm_conj, hω₀_norm,
        hz_norm, mul_one, mul_one] at h1
      linarith
    have hFy : Tendsto (fun n ↦ F_s (circleMap 0 (r_seq n) θ)) atTop
        (𝓝 ((1 + (s : ℂ) * starRingEnd ℂ ω₀ * z_star) /
          (1 - (s : ℂ) * starRingEnd ℂ ω₀ * z_star))) := by
      have hm := hΘy.const_mul ((s : ℂ) * starRingEnd ℂ ω₀)
      exact (tendsto_const_nhds.add hm).div (tendsto_const_nhds.sub hm) hden_ne
    exact Complex.continuous_re.continuousAt.tendsto.comp hFy
  let B_const : ℝ := (1 + s) / (1 - s)
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun θ ↦ (F_s (circleMap 0 (r_seq n) θ)).re) μ₀ := fun n ↦ by
    refine Continuous.aestronglyMeasurable (Complex.continuous_re.comp ?_)
    exact hF_diff.continuousOn.comp_continuous (continuous_circleMap 0 (r_seq n)) (hcm_mem n)
  have hF_norm_le : ∀ n : ℕ, ∀ᵐ (θ : ℝ) ∂μ₀,
      ‖(F_s (circleMap 0 (r_seq n) θ)).re‖ ≤ B_const := fun n ↦
    Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hF_bound _ (hcm_mem n θ))
  have hμ₀_fin : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint_tend := tendsto_integral_of_dominated_convergence (fun _ ↦ B_const) hF_meas
    (integrable_const B_const) hF_norm_le hae_tend
  have hlim_eq : ∫ θ, g_lim θ ∂μ₀ = 2 * Real.pi :=
    tendsto_nhds_unique (hint_tend.congr fun n ↦ hint_eq n) tendsto_const_nhds
  have hg_meas : AEStronglyMeasurable g_lim μ₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas hae_tend
  have hg_int : Integrable g_lim μ₀ := by
    refine (integrable_const B_const).mono' hg_meas ?_
    filter_upwards [hae_tend] with θ hθ
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hθ)
      (Eventually.of_forall fun n ↦ by
        change ‖(F_s (circleMap 0 (r_seq n) θ)).re‖ ≤ B_const
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hF_bound _ (hcm_mem n θ)))
  have hint_le : ∫ θ, g_lim θ ∂μ₀ ≤ Real.pi := by
    calc ∫ θ, g_lim θ ∂μ₀
        ≤ ∫ _, (1 / 2 : ℝ) ∂μ₀ := integral_mono hg_int (integrable_const _) hg_lim_le
      _ = μ₀.real univ * (1 / 2) := by rw [integral_const, smul_eq_mul]
      _ = Real.pi := by
          rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal Real.two_pi_pos.le]
          ring
  linarith [Real.pi_pos]

/-- On any nonempty compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$,
for every $M > 0$ there exist at least two distinct points $w_0, \dots, w_{N-1} \in S^1 \setminus K$
and positive weights $c_i > 0$ summing to $1$ such that the imaginary part of the weighted
Herglotz kernel exceeds $M$ uniformly on $K$. -/
theorem exists_herglotz_im_gt_on_measure_zero {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_comp : IsCompact K) (hK_null : μH[1] K = 0) (hK_ne : K.Nonempty) {M : ℝ} (hM : 0 < M) :
    ∃ (N : ℕ) (w : Fin N → Circle) (c : Fin N → ℝ),
      2 ≤ N ∧ Function.Injective w ∧ (∀ i, (w i : ℂ) ∉ K) ∧ (∀ i, 0 < c i) ∧ ∑ i, c i = 1 ∧
      ∀ z : K, M < ∑ i : Fin N, c i * (((w i : ℂ) + z.1) / ((w i : ℂ) - z.1)).im := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := hK_ne.to_subtype
  let S : Set C(K, ℝ) :=
    {g | ∃ (T : Finset Circle) (c : Circle → ℝ),
      T.Nonempty ∧ (∀ ζ ∈ T, (ζ : ℂ) ∉ K) ∧ (∀ ζ ∈ T, 0 < c ζ) ∧ ∑ ζ ∈ T, c ζ = 1 ∧
      ∀ z : K, g z = ∑ ζ ∈ T, c ζ * (((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).im}
  obtain ⟨ζ₀_c, hζ₀_sph, hζ₀_notK⟩ := exists_notMem_of_hausdorffMeasure_zero hK_sub hK_null
  let ζ₀ : Circle := ⟨ζ₀_c, hζ₀_sph⟩
  have hS_ne : S.Nonempty :=
    ⟨circleHerglotzImMap K ζ₀ hζ₀_notK, {ζ₀}, fun _ ↦ 1, Finset.singleton_nonempty ζ₀,
      fun ζ hζ ↦ by rw [Finset.mem_singleton.mp hζ]; exact hζ₀_notK,
      fun _ _ ↦ zero_lt_one, by simp, fun z ↦ by simp [circleHerglotzImMap]⟩
  have hS_conv : Convex ℝ S := by
    rintro g₁ ⟨T₁, c₁, hT₁_ne, hT₁_K, hc₁_pos, hc₁_sum, hg₁⟩
      g₂ ⟨T₂, c₂, hT₂_ne, hT₂_K, hc₂_pos, hc₂_sum, hg₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab
      simpa using ⟨T₂, c₂, hT₂_ne, hT₂_K, hc₂_pos, hc₂_sum, hg₂⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab
      simpa using ⟨T₁, c₁, hT₁_ne, hT₁_K, hc₁_pos, hc₁_sum, hg₁⟩
    let T := T₁ ∪ T₂
    let c : Circle → ℝ := fun ζ ↦
      (if ζ ∈ T₁ then a * c₁ ζ else 0) + (if ζ ∈ T₂ then b * c₂ ζ else 0)
    refine ⟨T, c, hT₁_ne.mono Finset.subset_union_left, fun ζ hζ ↦
      (Finset.mem_union.mp hζ).elim (hT₁_K ζ) (hT₂_K ζ), fun ζ hζ ↦ ?_, ?_, fun z ↦ ?_⟩
    · rcases Finset.mem_union.mp hζ with h1 | h2
      · have hnn : 0 ≤ if ζ ∈ T₂ then b * c₂ ζ else 0 := by
          split_ifs with h2' <;> [exact mul_nonneg hb_pos.le (hc₂_pos ζ h2').le; exact le_rfl]
        dsimp only [c]; rw [ite_eq_left h1]; linarith [mul_pos ha_pos (hc₁_pos ζ h1)]
      · have hnn : 0 ≤ if ζ ∈ T₁ then a * c₁ ζ else 0 := by
          split_ifs with h1' <;> [exact mul_nonneg ha_pos.le (hc₁_pos ζ h1').le; exact le_rfl]
        dsimp only [c]; rw [ite_eq_left h2]; linarith [mul_pos hb_pos (hc₂_pos ζ h2)]
    · dsimp only [c]
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr Finset.subset_union_left,
        Finset.inter_eq_right.mpr Finset.subset_union_right,
        ← Finset.mul_sum, ← Finset.mul_sum, hc₁_sum, hc₂_sum]
      linarith
    · change a * g₁ z + b * g₂ z = _
      rw [hg₁ z, hg₂ z, Finset.mul_sum, Finset.mul_sum]
      dsimp only [c]
      simp_rw [add_mul, ite_mul, zero_mul, mul_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr Finset.subset_union_left,
        Finset.inter_eq_right.mpr Finset.subset_union_right]
  let U : Set C(K, ℝ) := {g : C(K, ℝ) | ∀ z : K, M < g z}
  have hSU_ne : (U ∩ S).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_empty
    obtain ⟨Λ, hΛ_one, hΛ_pos, hΛ_S⟩ :=
      exists_normalized_pos_functional_of_disjoint hS_conv hS_ne h_empty
    obtain ⟨G, hG_diff, hG0, hG_re, hG_rad⟩ :=
      exists_holomorphic_herglotz_of_pos_functional hK_sub Λ hΛ_one hΛ_pos
    refine false_of_herglotz_radial_im_ge hK_comp hK_null hM hG_diff hG0 hG_re fun ζ hζ ↦ ?_
    have hmem_S : circleHerglotzImMap K ζ hζ ∈ S :=
      ⟨{ζ}, fun _ ↦ 1, Finset.singleton_nonempty ζ,
        fun ξ hξ ↦ by rw [Finset.mem_singleton.mp hξ]; exact hζ,
        fun _ _ ↦ zero_lt_one, by simp, fun z ↦ by simp [circleHerglotzImMap]⟩
    exact ⟨-Λ (circleHerglotzImMap K ζ hζ), neg_le_neg (hΛ_S _ hmem_S), by
      simpa using hG_rad ζ hζ⟩
  obtain ⟨g, hgU, T₀, c₀, hT₀_ne, hT₀_K, hc₀_pos, hc₀_sum, hg_eq⟩ := hSU_ne
  have hex_two : ∃ (T : Finset Circle) (c : Circle → ℝ),
      2 ≤ T.card ∧ (∀ ζ ∈ T, (ζ : ℂ) ∉ K) ∧ (∀ ζ ∈ T, 0 < c ζ) ∧ ∑ ζ ∈ T, c ζ = 1 ∧
      ∀ z : K, M < ∑ ζ ∈ T, c ζ * (((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).im := by
    by_cases hcard : 2 ≤ T₀.card
    · exact ⟨T₀, c₀, hcard, hT₀_K, hc₀_pos, hc₀_sum, fun z ↦ by rw [← hg_eq z]; exact hgU z⟩
    · have hcard1 : T₀.card = 1 := by have := Finset.Nonempty.card_pos hT₀_ne; omega
      obtain ⟨ξ₀, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hξ₀_K : (ξ₀ : ℂ) ∉ K := hT₀_K ξ₀ (Finset.mem_singleton_self ξ₀)
      have hc₀_one : c₀ ξ₀ = 1 := by simpa using hc₀_sum
      have hg_ξ₀ : ∀ z : K, M < circleHerglotzImMap K ξ₀ hξ₀_K z := fun z ↦ by
        have := hgU z; rw [hg_eq z, Finset.sum_singleton, hc₀_one, one_mul] at this; exact this
      have hex_ξ₁ : ∃ ξ₁ : Circle, ξ₁ ≠ ξ₀ ∧ (ξ₁ : ℂ) ∉ K := by
        have hopen : IsOpen (Kᶜ) := hK_comp.isClosed.isOpen_compl
        have hcont : Continuous (fun θ : ℝ ↦ (ξ₀ : ℂ) * exp ((θ : ℂ) * I)) := by fun_prop
        have htend : Tendsto (fun n : ℕ ↦ (ξ₀ : ℂ) * exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))
            atTop (𝓝 (ξ₀ : ℂ)) := by
          have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hc := (hcont.tendsto 0).comp h0
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
            mul_one, one_div] using hc
        obtain ⟨n, hn⟩ := (htend.eventually (hopen.mem_nhds hξ₀_K)).exists
        let θ : ℝ := 1 / ((n : ℝ) + 1)
        let ξ₁ : Circle := ξ₀ * Circle.exp θ
        refine ⟨ξ₁, fun heq ↦ ?_, by simpa [ξ₁, θ, Circle.coe_mul, Circle.coe_exp] using hn⟩
        have hexp1 : Circle.exp θ = 1 :=
          mul_left_cancel (show ξ₀ * Circle.exp θ = ξ₀ * 1 by simpa [ξ₁] using heq)
        have hcexp : exp ((θ : ℂ) * I) = 1 := by
          simpa [Circle.coe_exp] using congrArg (Subtype.val : Circle → ℂ) hexp1
        rw [Complex.exp_eq_one_iff] at hcexp
        obtain ⟨m, hm⟩ := hcexp
        have hm_re : θ = m * (2 * Real.pi) := by
          have := congrArg Complex.im hm
          simpa [mul_comm _ (2 * Real.pi)] using this
        have hθ_pos : 0 < θ := div_pos zero_lt_one (by positivity)
        have hθ_le : θ ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)
        rcases le_or_gt m 0 with hm0 | hm1
        · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          nlinarith [Real.pi_gt_three]
      obtain ⟨ξ₁, hξ₁_ne, hξ₁_K⟩ := hex_ξ₁
      let f₀ := circleHerglotzImMap K ξ₀ hξ₀_K
      let f₁ := circleHerglotzImMap K ξ₁ hξ₁_K
      obtain ⟨z_min, _, hz_min⟩ :=
        isCompact_univ.exists_isMinOn univ_nonempty f₀.continuous.continuousOn
      have hm_gt : M < f₀ z_min := hg_ξ₀ z_min
      let B₁ : ℝ := ‖f₀‖ + ‖f₁‖ + 1
      let τ : ℝ := min (1 / 2) ((f₀ z_min - M) / (2 * B₁))
      have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos (sub_pos.mpr hm_gt) (by positivity))
      have hτ_lt : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨{ξ₀, ξ₁}, fun ζ ↦ if ζ = ξ₀ then 1 - τ else τ, ?_, ?_, ?_, ?_, fun z ↦ ?_⟩
      · rw [Finset.card_pair hξ₁_ne.symm]
      · intro ζ hζ
        rcases Finset.mem_insert.mp hζ with rfl | hζ'
        · exact hξ₀_K
        · rw [Finset.mem_singleton.mp hζ']; exact hξ₁_K
      · intro ζ _; dsimp only; split_ifs <;> linarith
      · rw [Finset.sum_pair hξ₁_ne.symm]; simp only [hξ₁_ne, ↓reduceIte]; ring
      · rw [Finset.sum_pair hξ₁_ne.symm]; simp only [hξ₁_ne, ↓reduceIte]
        change M < (1 - τ) * f₀ z + τ * f₁ z
        have hf₀_ge : f₀ z_min ≤ f₀ z := hz_min (mem_univ z)
        have hdiff_le : f₀ z - f₁ z ≤ B₁ := by
          have h0 := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f₀ z)
          have h1 := (neg_abs_le (f₁ z)).trans' (neg_le_neg (ContinuousMap.norm_coe_le_norm f₁ z))
          dsimp only [B₁]; linarith
        have hτ_le : τ * B₁ ≤ (f₀ z_min - M) / 2 := by
          have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((f₀ z_min - M) / (2 * B₁)))
            (show 0 ≤ B₁ by dsimp [B₁]; positivity)
          calc τ * B₁ ≤ ((f₀ z_min - M) / (2 * B₁)) * B₁ := this
            _ = (f₀ z_min - M) / 2 := by
                have hB₁_ne : B₁ ≠ 0 := by dsimp [B₁]; positivity
                field_simp [hB₁_ne]
        nlinarith
  obtain ⟨T, cT, hT_card, hT_K, hcT_pos, hcT_sum, hT_gt⟩ := hex_two
  let e : Fin T.card ≃ T := (Finset.equivFin T).symm
  refine ⟨T.card, fun i ↦ (e i).1, fun i ↦ cT (e i).1, hT_card,
    Subtype.val_injective.comp e.injective, fun i ↦ hT_K (e i).1 (e i).2,
    fun i ↦ hcT_pos (e i).1 (e i).2, ?_, fun z ↦ ?_⟩
  · exact (Equiv.sum_comp e fun x : T ↦ cT x.1).trans
      ((Finset.sum_attach T cT).trans hcT_sum)
  · have hsum_eq : (∑ i : Fin T.card,
        cT (e i).1 * ((((e i).1 : ℂ) + z.1) / (((e i).1 : ℂ) - z.1)).im) =
        ∑ ζ ∈ T, cT ζ * (((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).im :=
      (Equiv.sum_comp e fun x : T ↦
        cT x.1 * (((x.1 : ℂ) + z.1) / ((x.1 : ℂ) - z.1)).im).trans
        (Finset.sum_attach T fun ζ : Circle ↦ cT ζ * (((ζ : ℂ) + z.1) / ((ζ : ℂ) - z.1)).im)
    rw [hsum_eq]
    exact hT_gt z

end HerglotzBoundarySeparation

end Papers.arxiv_2511_06543
