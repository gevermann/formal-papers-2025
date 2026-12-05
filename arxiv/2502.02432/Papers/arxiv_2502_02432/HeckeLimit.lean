module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs

import PaperLib.Analysis.Asymptotics.IntegrableEulerMaclaurin
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable

/-!
# Hecke's Limit for the Weight-2 Eisenstein Series and Coprime-Ray Factorization

This module establishes the absolute summability and $s \to 0^+$ Hecke-regularized limits of the
weight-$2$ lattice and coprime-ray Eisenstein series needed in the formalization of
*Some topological genera and Jacobi forms* (`arXiv:2502.02432`), using only standard Lean axioms:

1. **Absolute summability for $s > 0$ (`summable_norm_hecke_G2`, `summable_hecke_G2`,
   `summable_hecke_G2_gammaSet`)**: proves unconditional summability of
   $(m\tau + n)^{-2} |m\tau + n|^{-s}$ over nonzero integer vectors and over coprime integer pairs
   `EisensteinSeries.gammaSet 1 1 0`.
2. **Euler--Maclaurin analysis and Hecke's trick (`tendsto_tsum_hecke_G2`)**: evaluates the
   $s \to 0^+$ limit of the radially damped lattice series as $G_2(\tau) - \pi / \mathrm{Im}\,\tau$.
3. **Coprime-ray factorization (`tendsto_tsum_nat_gammaSet_hecke_G2`)**: factors out
   $\mathrm{gcd}(m, n)$ via $\zeta(2 + s)$ and establishes
   $\lim_{s \to 0^+} \sum_{k = 0}^{\infty} \sum_{\gcd(m, n) = 1}
   ((k + 1)^2 (m\tau + n)^2 |m\tau + n|^s)^{-1} = G_2(\tau) - \pi / \mathrm{Im}\,\tau$.

## Main declarations

* `Papers.arxiv_2502_02432.summable_norm_hecke_G2`,
  `Papers.arxiv_2502_02432.summable_hecke_G2`,
  `Papers.arxiv_2502_02432.summable_hecke_G2_gammaSet`: absolute and unconditional summability
  for $s > 0$.
* `Papers.arxiv_2502_02432.tendsto_tsum_hecke_G2`: Hecke's limit
  $\sum_{(m, n) \neq (0, 0)} (m\tau + n)^{-2} |m\tau + n|^{-s} \to G_2(\tau) - \pi /
  \mathrm{Im}\,\tau$.
* `Papers.arxiv_2502_02432.tendsto_tsum_nat_gammaSet_hecke_G2`: coprime-ray double-series
  Hecke limit.

## Source correspondence

Supports Section 2.1 (Lemma 2.3 and the half-lattice coprime-ray reductions) of
`GenusJacobi_Revision.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_02432

noncomputable section

open Asymptotics Complex EisensteinSeries Filter MeasureTheory Set Topology
open scoped MatrixGroups ModularForm Real UpperHalfPlane

/-! ### 1. Absolute Summability and Coprime-Ray Factorization -/

private def heckeVecTerm (τ : ℍ) (s : ℝ) (v : Fin 2 → ℤ) : ℂ :=
  if v = 0 then 0
  else (((v 0 : ℂ) * (τ : ℂ) + v 1) ^ 2 * ((‖(v 0 : ℂ) * (τ : ℂ) + v 1‖ ^ s : ℝ) : ℂ))⁻¹

private lemma pair_vec_eq_zero_iff (a b : ℤ) :
    (![a, b] : Fin 2 → ℤ) = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨ha, hb⟩ ↦ funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)⟩

private lemma linear_ne_zero_of_vec_ne_zero (τ : ℍ) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    (v 0 : ℂ) * (τ : ℂ) + v 1 ≠ 0 := by
  intro h0
  have hpos : 0 < r τ * ‖v‖ := mul_pos (r_pos τ) (norm_pos_iff.mpr hv)
  have hle := r_mul_max_le τ hv
  rw [h0, norm_zero] at hle
  linarith

private lemma norm_hecke_term_eq (τ : ℍ) (s : ℝ) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    ‖(((v 0 : ℂ) * (τ : ℂ) + v 1) ^ 2 * ((‖(v 0 : ℂ) * (τ : ℂ) + v 1‖ ^ s : ℝ) : ℂ))⁻¹‖ =
      ‖(v 0 : ℂ) * (τ : ℂ) + v 1‖ ^ (-(2 + s)) := by
  set w : ℂ := (v 0 : ℂ) * (τ : ℂ) + v 1
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (linear_ne_zero_of_vec_ne_zero τ hv)
  rw [norm_inv, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hw.le s),
    ← Real.rpow_natCast ‖w‖ 2, Nat.cast_ofNat, ← Real.rpow_add hw, ← Real.rpow_neg hw.le]

private lemma summable_norm_heckeVecTerm (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun v : Fin 2 → ℤ ↦ ‖heckeVecTerm τ s v‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    ((summable_one_div_norm_rpow (by linarith : 2 < 2 + s)).mul_left ((r τ) ^ (-(2 + s))))
  by_cases hv : v = 0
  · simp only [heckeVecTerm, hv, ↓reduceIte, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (r_pos τ).le _) (Real.rpow_nonneg le_rfl _)
  · simp only [heckeVecTerm, hv, ↓reduceIte]
    rw [norm_hecke_term_eq τ s hv]
    exact summand_bound τ (by linarith : 0 ≤ 2 + s) v

private lemma summable_heckeVecTerm (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable (heckeVecTerm τ s) := (summable_norm_heckeVecTerm τ hs).of_norm

private lemma tsum_subtype_eq_tsum_heckeVecTerm (τ : ℍ) (s : ℝ) :
    (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
          ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      ∑' v : Fin 2 → ℤ, heckeVecTerm τ s v := by
  rw [show (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
          ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      ∑' v : {v : Fin 2 → ℤ | v ≠ 0}, heckeVecTerm τ s v from
    tsum_congr fun v ↦ by simp [heckeVecTerm, v.2],
    tsum_subtype {v : Fin 2 → ℤ | v ≠ 0} (heckeVecTerm τ s)]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v = 0 <;> simp [Set.indicator, heckeVecTerm, hv]

/-- Absolute summability of the Hecke-regularized weight-$2$ lattice series for $s > 0$. -/
theorem summable_norm_hecke_G2 (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
      ‖(((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
          ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹‖ :=
  ((summable_norm_heckeVecTerm τ hs).subtype _).congr fun v ↦ by simp [heckeVecTerm, v.2]

/-- Unconditional summability of the Hecke-regularized weight-$2$ lattice series for $s > 0$. -/
theorem summable_hecke_G2 (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
      (((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
        ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹ :=
  (summable_norm_hecke_G2 τ hs).of_norm

private lemma vec_ne_zero_of_mem_gammaSet_one {u : Fin 2 → ℤ}
    (hu : u ∈ EisensteinSeries.gammaSet 1 1 0) : u ≠ 0 := by
  intro h0
  have hgcd : (u 0).gcd (u 1) = 1 := hu.2
  rw [h0] at hgcd
  simp only [Pi.zero_apply, Int.gcd_zero_left, Int.natAbs_zero] at hgcd
  exact Nat.zero_ne_one hgcd

/-- Unconditional summability of the Hecke-regularized weight-$2$ series over coprime integer
pairs `EisensteinSeries.gammaSet 1 1 0` for $s > 0$. -/
theorem summable_hecke_G2_gammaSet (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun u : EisensteinSeries.gammaSet 1 1 0 ↦
      (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
        ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹ := by
  let ι : EisensteinSeries.gammaSet 1 1 0 → {v : Fin 2 → ℤ // v ≠ 0} :=
    fun u ↦ ⟨u.1, vec_ne_zero_of_mem_gammaSet_one u.2⟩
  have hι : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {v : Fin 2 → ℤ // v ≠ 0} ↦ x.1) h)
  exact ((summable_hecke_G2 τ hs).comp_injective hι).congr fun _ ↦ rfl

private lemma nat_succ_cpow_two_add (k : ℕ) (s : ℝ) :
    (((k : ℂ) + 1) ^ ((2 : ℂ) + s)) =
      ((k + 1 : ℕ) : ℂ) ^ 2 * ((((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
  set r : ℕ := k + 1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1 : (((r : ℝ) ^ (2 + s) : ℝ) : ℂ) = ((r : ℝ) : ℂ) ^ ((2 + s : ℝ) : ℂ) :=
    Complex.ofReal_cpow hr_pos.le (2 + s)
  rw [Real.rpow_add hr_pos 2 s, Real.rpow_ofNat] at h1
  simpa [r] using h1.symm

private lemma tsum_hecke_G2_eq_riemannZeta_mul_gammaSet (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
          ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      riemannZeta (2 + s) *
        ∑' u : EisensteinSeries.gammaSet 1 1 0,
          (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
            ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹ := by
  rw [tsum_subtype_eq_tsum_heckeVecTerm]
  have hσ := gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr (summable_heckeVecTerm τ hs)
  rw [Function.comp_def] at hσ
  rw [← gammaSetDivGcdSigmaEquiv.symm.tsum_eq, hσ.tsum_sigma, hσ.sigma.tsum_eq_zero_add]
  simp only [gammaSetDivGcdSigmaEquiv_symm_eq]
  have hzero : (∑' x : gammaSet 1 0 0, heckeVecTerm τ s x.1) = 0 := by
    have h0 : ∀ x : gammaSet 1 0 0, x.1 = 0 := fun x ↦ by
      simpa using gammaSet_eq_gcd_mul_divIntMap x.2
    simp [heckeVecTerm, h0]
  rw [hzero, zero_add]
  have hsucc : ∀ k : ℕ,
      (∑' x : gammaSet 1 (k + 1) 0, heckeVecTerm τ s x.1) =
        (1 / ((k : ℂ) + 1) ^ ((2 : ℂ) + s)) *
          ∑' u : gammaSet 1 1 0,
            (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
              ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹ := fun k ↦ by
    set r : ℕ := k + 1
    have hr : r ≠ 0 := Nat.succ_ne_zero k
    have : NeZero r := ⟨hr⟩
    rw [← (gammaSetDivGcdEquiv r).symm.tsum_eq]
    have hterm : ∀ u : gammaSet 1 1 0,
        heckeVecTerm τ s (((gammaSetDivGcdEquiv r).symm u).1) =
          (1 / ((k : ℂ) + 1) ^ ((2 : ℂ) + s)) *
            (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
              ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹ := fun u ↦ by
      have hmul : ((gammaSetDivGcdEquiv r).symm u).1 = r • u.1 := by
        conv_lhs => rw [gammaSet_eq_gcd_mul_divIntMap ((gammaSetDivGcdEquiv r).symm u).2]
        rw [← gammaSetDivGcdEquiv_eq, Equiv.apply_symm_apply]
      rw [hmul]
      have hru_ne : r • u.1 ≠ 0 := fun h0 ↦ vec_ne_zero_of_mem_gammaSet_one u.2 <| by
        ext i
        have hi := congrFun h0 i
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero,
          Int.natCast_eq_zero] at hi
        exact hi.resolve_left hr
      simp only [heckeVecTerm, hru_ne, ↓reduceIte]
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      set w : ℂ := (u.1 0 : ℂ) * (τ : ℂ) + u.1 1
      rw [show (r : ℂ) * (u.1 0 : ℂ) * (τ : ℂ) + (r : ℂ) * (u.1 1 : ℂ) = (r : ℂ) * w by
        dsimp [w]; ring, norm_mul, Complex.norm_natCast,
        Real.mul_rpow (Nat.cast_nonneg r) (norm_nonneg w), nat_succ_cpow_two_add k s,
        Complex.ofReal_mul, one_div]
      calc (((r : ℂ) * w) ^ 2 * ((((r : ℝ) ^ s : ℝ) : ℂ) * ((‖w‖ ^ s : ℝ) : ℂ)))⁻¹
          = (((r : ℂ) ^ 2 * (((r : ℝ) ^ s : ℝ) : ℂ)) * (w ^ 2 * ((‖w‖ ^ s : ℝ) : ℂ)))⁻¹ := by
            congr 1; ring
        _ = (((k + 1 : ℕ) : ℂ) ^ 2 * ((((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))⁻¹ *
              (w ^ 2 * ((‖w‖ ^ s : ℝ) : ℂ))⁻¹ := mul_inv _ _
    rw [tsum_congr hterm, tsum_mul_left]
  rw [tsum_congr hsucc, tsum_mul_right,
    ← zeta_eq_tsum_one_div_nat_add_one_cpow (s := (2 : ℂ) + s) (by simp; linarith)]

/-! ### 2. Euler–Maclaurin Analysis of the Positive Rows `m = k + 1` -/

private lemma tendsto_finset_Icc_int_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
  tendsto_atTop_finset_of_monotone
    (fun _ _ _ _ hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
    (fun m ↦ ⟨m.natAbs, by rw [Finset.mem_Icc]; omega⟩)

private lemma sum_Icc_eq_integral_first_order_complex {f f' : ℝ → ℂ} {a b : ℤ} (hab : a ≤ b)
    (hf : Continuous f) (hf' : Continuous f') (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f a + f b) / 2 +
        ∫ x in (a : ℝ)..(b : ℝ), (periodicBernoulli 1 x : ℂ) * f' x := by
  have hre_c : Continuous fun x : ℝ ↦ (f x).re := Complex.continuous_re.comp hf
  have hre_c' : Continuous fun x : ℝ ↦ (f' x).re := Complex.continuous_re.comp hf'
  have him_c : Continuous fun x : ℝ ↦ (f x).im := Complex.continuous_im.comp hf
  have him_c' : Continuous fun x : ℝ ↦ (f' x).im := Complex.continuous_im.comp hf'
  have hre := sum_Icc_eq_integral_first_order_of_continuousOn
    (f := fun x ↦ (f x).re) (f' := fun x ↦ (f' x).re) hab hre_c.continuousOn
    (fun x _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x))
    (hre_c'.intervalIntegrable _ _)
  have him := sum_Icc_eq_integral_first_order_of_continuousOn
    (f := fun x ↦ (f x).im) (f' := fun x ↦ (f' x).im) hab him_c.continuousOn
    (fun x _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x))
    (him_c'.intervalIntegrable _ _)
  have hint_f : IntervalIntegrable f volume (a : ℝ) (b : ℝ) := hf.intervalIntegrable _ _
  have hm : Measurable fun x : ℝ ↦ (periodicBernoulli 1 x : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (measurable_periodicBernoulli 1)
  have hb : ∀ x : ℝ, ‖(periodicBernoulli 1 x : ℂ)‖ ≤ bernoulliPolyBound 1 := fun x ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      abs_periodicBernoulli_le_bernoulliPolyBound 1 x
  have hint_f' : IntervalIntegrable f' volume (a : ℝ) (b : ℝ) := hf'.intervalIntegrable _ _
  have hint_pb : IntervalIntegrable (fun x ↦ (periodicBernoulli 1 x : ℂ) * f' x)
      volume (a : ℝ) (b : ℝ) :=
    ⟨hint_f'.1.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hb),
     hint_f'.2.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)⟩
  apply Complex.ext
  · have h1 : (∫ x in (a : ℝ)..(b : ℝ), f x).re = ∫ x in (a : ℝ)..(b : ℝ), (f x).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_f).symm
    have h2 : (∫ x in (a : ℝ)..(b : ℝ), (periodicBernoulli 1 x : ℂ) * f' x).re =
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * (f' x).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint_pb).symm
    rw [Complex.re_sum, Complex.add_re, Complex.add_re, h1, h2,
      show ((f a + f b) / 2).re = ((f a).re + (f b).re) / 2 by simp [div_eq_mul_inv]]
    exact hre
  · have h1 : (∫ x in (a : ℝ)..(b : ℝ), f x).im = ∫ x in (a : ℝ)..(b : ℝ), (f x).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hint_f).symm
    have h2 : (∫ x in (a : ℝ)..(b : ℝ), (periodicBernoulli 1 x : ℂ) * f' x).im =
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * (f' x).im := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm hint_pb).symm
    rw [Complex.im_sum, Complex.add_im, Complex.add_im, h1, h2,
      show ((f a + f b) / 2).im = ((f a).im + (f b).im) / 2 by simp [div_eq_mul_inv]]
    exact him

private def rowPhi (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  ((((k : ℂ) + 1) * (τ : ℂ) + t) ^ 2)⁻¹ *
    ((((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-s / 2) : ℝ) : ℂ)

private def rowPhiDeriv (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  (-2) * ((((k : ℂ) + 1) * (τ : ℂ) + t) ^ 3)⁻¹ *
      ((((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-s / 2) : ℝ) : ℂ) -
    ((((k : ℂ) + 1) * (τ : ℂ) + t) ^ 2)⁻¹ *
      ((s * (((k : ℝ) + 1) * τ.re + t) *
        ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-s / 2 - 1) : ℝ) : ℂ)

private lemma norm_sq_row_linear (τ : ℍ) (k : ℕ) (t : ℝ) :
    ‖((k : ℂ) + 1) * (τ : ℂ) + t‖ ^ 2 =
      (((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2 := by
  have h : ((k : ℂ) + 1) * (τ : ℂ) + t =
      ((((k : ℝ) + 1) * τ.re + t : ℝ) : ℂ) + ((((k : ℝ) + 1) * τ.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  rw [Complex.sq_norm, h, Complex.normSq_add_mul_I]

private lemma norm_row_linear_eq_rpow (τ : ℍ) (k : ℕ) (t : ℝ) :
    ‖((k : ℂ) + 1) * (τ : ℂ) + t‖ =
      ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← norm_sq_row_linear τ k t, Real.sqrt_sq (norm_nonneg _)]

private lemma row_linear_ne_zero (τ : ℍ) (k : ℕ) (t : ℝ) :
    ((k : ℂ) + 1) * (τ : ℂ) + t ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.one_re, Complex.add_re,
    UpperHalfPlane.coe_im, Complex.natCast_im, Complex.one_im, UpperHalfPlane.coe_re, add_zero,
    zero_mul, Complex.ofReal_im, Complex.zero_im] at him
  linarith [mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) τ.im_pos]

private lemma rowPhi_int_eq (τ : ℍ) (k : ℕ) (s : ℝ) (n : ℤ) :
    rowPhi τ k s n = heckeVecTerm τ s ![(k : ℤ) + 1, n] := by
  have hne : (![(k : ℤ) + 1, n] : Fin 2 → ℤ) ≠ 0 :=
    fun h ↦ by have h0 := (pair_vec_eq_zero_iff _ _).mp h; omega
  simp only [heckeVecTerm, hne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_add, Int.cast_natCast, Int.cast_one]
  dsimp [rowPhi]
  rw [← norm_sq_row_linear τ k n]
  set w : ℂ := ((k : ℂ) + 1) * (τ : ℂ) + (n : ℂ)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (by simpa [w] using row_linear_ne_zero τ k n)
  have hrpow : (‖w‖ ^ 2) ^ (-s / 2) = (‖w‖ ^ s)⁻¹ := by
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hw_pos.le, Nat.cast_ofNat,
      show (2 : ℝ) * (-s / 2) = -s by ring, Real.rpow_neg hw_pos.le]
  change (w ^ 2)⁻¹ * (((‖w‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) = (w ^ 2 * ((‖w‖ ^ s : ℝ) : ℂ))⁻¹
  rw [hrpow, Complex.ofReal_inv, mul_inv]

private lemma continuous_row_linear (τ : ℍ) (k : ℕ) :
    Continuous fun t : ℝ ↦ ((k : ℂ) + 1) * (τ : ℂ) + t :=
  continuous_const.add Complex.continuous_ofReal

private lemma continuous_quad (X Y : ℝ) : Continuous fun t : ℝ ↦ (X + t) ^ 2 + Y ^ 2 :=
  ((continuous_const.add continuous_id).pow 2).add continuous_const

private lemma continuous_rowPhi (τ : ℍ) (k : ℕ) (s : ℝ) : Continuous (rowPhi τ k s) := by
  have hY : 0 < ((k : ℝ) + 1) * τ.im := mul_pos (by positivity) τ.im_pos
  refine Continuous.mul ?_ ?_
  · exact ((continuous_row_linear τ k).pow 2).inv₀ fun t ↦ pow_ne_zero 2 (row_linear_ne_zero τ k t)
  · exact Complex.continuous_ofReal.comp
      ((continuous_quad (((k : ℝ) + 1) * τ.re) (((k : ℝ) + 1) * τ.im)).rpow_const
        fun _ ↦ Or.inl (by positivity))

private lemma continuous_rowPhiDeriv (τ : ℍ) (k : ℕ) (s : ℝ) :
    Continuous (rowPhiDeriv τ k s) := by
  have hY : 0 < ((k : ℝ) + 1) * τ.im := mul_pos (by positivity) τ.im_pos
  have hcw := continuous_row_linear τ k
  have hcq := continuous_quad (((k : ℝ) + 1) * τ.re) (((k : ℝ) + 1) * τ.im)
  refine Continuous.sub (Continuous.mul ?_ ?_) (Continuous.mul ?_ ?_)
  · exact continuous_const.mul ((hcw.pow 3).inv₀ fun t ↦ pow_ne_zero 3 (row_linear_ne_zero τ k t))
  · exact Complex.continuous_ofReal.comp (hcq.rpow_const fun _ ↦ Or.inl (by positivity))
  · exact (hcw.pow 2).inv₀ fun t ↦ pow_ne_zero 2 (row_linear_ne_zero τ k t)
  · refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
    · exact continuous_const.mul (continuous_const.add continuous_id)
    · exact hcq.rpow_const fun _ ↦ Or.inl (by positivity)

private lemma hasDerivAt_row_linear (τ : ℍ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ((k : ℂ) + 1) * (τ : ℂ) + u) 1 t :=
  ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_add
    (((k : ℂ) + 1) * (τ : ℂ))).congr_deriv (by simp)

private lemma hasDerivAt_quad (X Y t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (X + u) ^ 2 + Y ^ 2) (2 * (X + t)) t :=
  ((((hasDerivAt_id' t).const_add X).pow 2).add_const (Y ^ 2)).congr_deriv (by ring)

private lemma hasDerivAt_rowPhi (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) :
    HasDerivAt (rowPhi τ k s) (rowPhiDeriv τ k s t) t := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  let w : ℝ → ℂ := fun u ↦ ((k : ℂ) + 1) * (τ : ℂ) + u
  let Q : ℝ → ℝ := fun u ↦ (X + u) ^ 2 + Y ^ 2
  have hQt : 0 < Q t := by dsimp [Q]; positivity
  have hwt : w t ≠ 0 := row_linear_ne_zero τ k t
  have hwinv : HasDerivAt (fun u : ℝ ↦ (w u)⁻¹) (-(w t ^ 2)⁻¹) t :=
    ((hasDerivAt_row_linear τ k t).inv hwt).congr_deriv (by ring)
  have hw2_deriv : HasDerivAt (fun u : ℝ ↦ (w u ^ 2)⁻¹) ((-2) * (w t ^ 3)⁻¹) t := by
    refine ((hwinv.fun_mul hwinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by rw [sq, mul_inv])).congr_deriv ?_
    field_simp [hwt]
    ring
  have hr1 : HasDerivAt (fun u : ℝ ↦ Q u ^ (-s / 2))
      (-(s * (X + t) * Q t ^ (-s / 2 - 1))) t :=
    ((hasDerivAt_quad X Y t).rpow_const (p := -s / 2) (Or.inl hQt.ne')).congr_deriv (by ring)
  have hQrpow : HasDerivAt (fun u : ℝ ↦ ((Q u ^ (-s / 2) : ℝ) : ℂ))
      (-((s * (X + t) * Q t ^ (-s / 2 - 1) : ℝ) : ℂ)) t :=
    hr1.ofReal_comp.congr_deriv (by rw [Complex.ofReal_neg])
  refine (hw2_deriv.fun_mul hQrpow).congr_deriv ?_
  dsimp [rowPhiDeriv, w, Q, X, Y]
  ring

private lemma hasDerivAt_rowPhi_antideriv (τ : ℍ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    let X : ℝ := ((k : ℝ) + 1) * τ.re; let Y : ℝ := ((k : ℝ) + 1) * τ.im
    let w : ℝ → ℂ := fun u ↦ ((k : ℂ) + 1) * (τ : ℂ) + u
    let Q : ℝ → ℝ := fun u ↦ (X + u) ^ 2 + Y ^ 2
    HasDerivAt (fun u : ℝ ↦ -((2 / (s + 2) : ℝ) : ℂ) * (w u)⁻¹ * ((Q u ^ (-s / 2) : ℝ) : ℂ))
      (rowPhi τ k s t + (((s / (s + 2)) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ)) t := by
  intro X Y w Q
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  have hQt : 0 < Q t := by dsimp [Q]; positivity
  have hs2 : s + 2 ≠ 0 := by linarith
  have hwt : w t ≠ 0 := row_linear_ne_zero τ k t
  have hwinv : HasDerivAt (fun u : ℝ ↦ (w u)⁻¹) (-(w t ^ 2)⁻¹) t :=
    ((hasDerivAt_row_linear τ k t).inv hwt).congr_deriv (by ring)
  have hr1 : HasDerivAt (fun u : ℝ ↦ Q u ^ (-s / 2)) (-(s * (X + t) * Q t ^ (-s / 2 - 1))) t :=
    ((hasDerivAt_quad X Y t).rpow_const (p := -s / 2) (Or.inl hQt.ne')).congr_deriv (by ring)
  have hQrpow : HasDerivAt (fun u : ℝ ↦ ((Q u ^ (-s / 2) : ℝ) : ℂ))
      (-((s * (X + t) * Q t ^ (-s / 2 - 1) : ℝ) : ℂ)) t :=
    hr1.ofReal_comp.congr_deriv (by rw [Complex.ofReal_neg])
  refine ((hwinv.const_mul (-((2 / (s + 2) : ℝ) : ℂ))).fun_mul hQrpow).congr_deriv ?_
  have hw_alg : (w t) ^ 2 + (Q t : ℂ) = 2 * ((X : ℂ) + t) * w t := by
    have hw_re_im : w t = ((X + t : ℝ) : ℂ) + (Y : ℂ) * Complex.I := by
      dsimp [w, X, Y]
      apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [hw_re_im]
    dsimp [Q]
    push_cast
    linear_combination (Y : ℂ) ^ 2 * Complex.I_sq
  have hQ_subC : (Q t : ℂ) * ((Q t ^ (-s / 2 - 1) : ℝ) : ℂ) = ((Q t ^ (-s / 2) : ℝ) : ℂ) := by
    exact_mod_cast (by rw [mul_comm, Real.rpow_sub_one hQt.ne', div_mul_cancel₀ _ hQt.ne'] :
      Q t * Q t ^ (-s / 2 - 1) = Q t ^ (-s / 2))
  dsimp [rowPhi]
  change -((2 / (s + 2) : ℝ) : ℂ) * -(w t ^ 2)⁻¹ * ((Q t ^ (-s / 2) : ℝ) : ℂ) +
      -((2 / (s + 2) : ℝ) : ℂ) * (w t)⁻¹ * -((s * (X + t) * Q t ^ (-s / 2 - 1) : ℝ) : ℂ) =
    (w t ^ 2)⁻¹ * ((Q t ^ (-s / 2) : ℝ) : ℂ) + ((s / (s + 2) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ)
  rw [show -(s + 2) / 2 = -s / 2 - 1 by ring]
  push_cast
  have hs2C : (s : ℂ) + 2 ≠ 0 := by exact_mod_cast hs2
  set R1 : ℂ := ((Q t ^ (-s / 2 - 1) : ℝ) : ℂ)
  set R0 : ℂ := ((Q t ^ (-s / 2) : ℝ) : ℂ)
  have h2w : 2 * ((X : ℂ) + t) * (w t)⁻¹ = 1 + (Q t : ℂ) * (w t ^ 2)⁻¹ := by
    field_simp [hwt]
    linear_combination -hw_alg
  calc -(2 / ((s : ℂ) + 2)) * -(w t ^ 2)⁻¹ * R0 +
        -(2 / ((s : ℂ) + 2)) * (w t)⁻¹ * -((s : ℂ) * ((X : ℂ) + t) * R1)
      = (2 / ((s : ℂ) + 2)) * (w t ^ 2)⁻¹ * R0 +
          ((s : ℂ) / ((s : ℂ) + 2)) * (2 * ((X : ℂ) + t) * (w t)⁻¹) * R1 := by ring
    _ = (2 / ((s : ℂ) + 2)) * (w t ^ 2)⁻¹ * R0 + ((s : ℂ) / ((s : ℂ) + 2)) * R1 +
          ((s : ℂ) / ((s : ℂ) + 2)) * (w t ^ 2)⁻¹ * ((Q t : ℂ) * R1) := by rw [h2w]; ring
    _ = (w t ^ 2)⁻¹ * R0 + (s : ℂ) / ((s : ℂ) + 2) * R1 := by
          rw [hQ_subC]; field_simp [hs2C]; ring

private lemma quad_rpow_le_inv_one_add_sq (X : ℝ) {Y p : ℝ} (hY : 0 < Y) (hp : p ≤ -1) (t : ℝ) :
    ((X + t) ^ 2 + Y ^ 2) ^ p ≤ Y ^ (2 * p) * (1 + ((X + t) / Y) ^ 2)⁻¹ := by
  have h1 : 1 ≤ 1 + ((X + t) / Y) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  rw [show (X + t) ^ 2 + Y ^ 2 = Y ^ 2 * (1 + ((X + t) / Y) ^ 2) by field_simp [hY.ne']; ring,
    Real.mul_rpow (sq_nonneg Y) (by positivity), ← Real.rpow_natCast Y 2,
    ← Real.rpow_mul hY.le, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le h1 hp).trans_eq (Real.rpow_neg_one _))
    (Real.rpow_nonneg hY.le _)

private lemma integrable_quad_rpow (X : ℝ) {Y p : ℝ} (hY : 0 < Y) (hp : p ≤ -1) :
    Integrable fun t : ℝ ↦ ((X + t) ^ 2 + Y ^ 2) ^ p :=
  (((integrable_inv_one_add_sq.comp_div hY.ne').comp_add_left X).const_mul (Y ^ (2 * p))).mono'
    ((continuous_quad X Y).rpow_const fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) p)]
      exact quad_rpow_le_inv_one_add_sq X hY hp t)

private lemma integral_quad_rpow_eq (X : ℝ) {Y s : ℝ} (hY : 0 < Y) :
    (∫ t : ℝ, (((X + t) ^ 2 + Y ^ 2) ^ (-(s + 2) / 2))) =
      Y ^ (-1 - s) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  let g : ℝ → ℝ := fun u ↦ (1 + u ^ 2) ^ (-(s + 2) / 2)
  have hcongr : (fun t : ℝ ↦ ((X + t) ^ 2 + Y ^ 2) ^ (-(s + 2) / 2)) =
      fun t ↦ Y ^ (-(s + 2)) * g ((X + t) / Y) := by
    ext t
    rw [show (X + t) ^ 2 + Y ^ 2 = Y ^ 2 * (1 + ((X + t) / Y) ^ 2) by field_simp [hY.ne']; ring,
      Real.mul_rpow (sq_nonneg Y) (by positivity), ← Real.rpow_natCast Y 2,
      ← Real.rpow_mul hY.le, Nat.cast_ofNat]
    congr 2
    ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_add_left_eq_self (fun t : ℝ ↦ g (t / Y)) X,
    Measure.integral_comp_div g Y, abs_of_pos hY, smul_eq_mul, ← mul_assoc]
  congr 1
  calc Y ^ (-(s + 2)) * Y = Y ^ (-(s + 2)) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = Y ^ (-1 - s) := by rw [← Real.rpow_add hY]; congr 1; ring

private lemma norm_rowPhi_eq (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) :
    ‖rowPhi τ k s t‖ =
      ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-(s + 2) / 2) := by
  set Q : ℝ := (((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2
  have hY : 0 < ((k : ℝ) + 1) * τ.im := mul_pos (by positivity) τ.im_pos
  have hQt : 0 < Q := by dsimp [Q]; positivity
  dsimp [rowPhi]
  rw [norm_mul, norm_inv, norm_pow, norm_sq_row_linear, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hQt.le _), ← Real.rpow_neg_one Q, ← Real.rpow_add hQt]
  congr 1
  ring

private lemma tendsto_quad_atTop (X Y : ℝ) :
    Tendsto (fun t : ℝ ↦ (X + t) ^ 2 + Y ^ 2) atTop atTop :=
  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_const_nhds.add_atTop tendsto_id)).atTop_add tendsto_const_nhds

private lemma tendsto_quad_atBot (X Y : ℝ) :
    Tendsto (fun t : ℝ ↦ (X + t) ^ 2 + Y ^ 2) atBot atTop := by
  have hneg : Tendsto (fun t : ℝ ↦ -(X + t)) atBot atTop :=
    ((tendsto_const_nhds (x := -X)).add_atTop tendsto_neg_atBot_atTop).congr fun t ↦ by ring
  exact ((show Tendsto (fun t : ℝ ↦ (X + t) ^ 2) atBot atTop by
    simpa only [Function.comp_def, neg_sq] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg)).atTop_add tendsto_const_nhds

private lemma integral_rowPhi_eq (τ : ℍ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t : ℝ, rowPhi τ k s t) =
      -(((s / (s + 2) * (((k : ℝ) + 1) * τ.im) ^ (-1 - s) *
          ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2) : ℝ)) : ℂ) := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  let w : ℝ → ℂ := fun u ↦ ((k : ℂ) + 1) * (τ : ℂ) + u
  let Q : ℝ → ℝ := fun u ↦ (X + u) ^ 2 + Y ^ 2
  let H : ℝ → ℂ := fun u ↦ -((2 / (s + 2) : ℝ) : ℂ) * (w u)⁻¹ * ((Q u ^ (-s / 2) : ℝ) : ℂ)
  have hint_Q : Integrable fun t : ℝ ↦ Q t ^ (-(s + 2) / 2) :=
    integrable_quad_rpow X hY (by linarith)
  have hint_phi : Integrable (rowPhi τ k s) :=
    hint_Q.mono' (continuous_rowPhi τ k s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (norm_rowPhi_eq τ k s t).le)
  have hint_2 : Integrable fun t : ℝ ↦ (((s / (s + 2)) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integrable_comp (hint_Q.const_mul (s / (s + 2)))
  have hH_norm : ∀ t : ℝ, ‖H t‖ = (2 / (s + 2)) * Q t ^ (-(s + 1) / 2) := fun t ↦ by
    have hQt : 0 < Q t := by dsimp [Q]; positivity
    dsimp [H]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / (s + 2)), norm_inv, norm_row_linear_eq_rpow,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hQt.le _), mul_assoc,
      ← Real.rpow_neg hQt.le, ← Real.rpow_add hQt]
    congr 2
    ring
  have hH_top : Tendsto H atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ ↦ (2 / (s + 2)) * Q t ^ (-((s + 1) / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 1) / 2)).comp
        (tendsto_quad_atTop X Y)).const_mul (2 / (s + 2))
    exact h0.congr fun t ↦ by rw [hH_norm, neg_div]
  have hH_bot : Tendsto H atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ ↦ (2 / (s + 2)) * Q t ^ (-((s + 1) / 2))) atBot (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 1) / 2)).comp
        (tendsto_quad_atBot X Y)).const_mul (2 / (s + 2))
    exact h0.congr fun t ↦ by rw [hH_norm, neg_div]
  have hftc := integral_of_hasDerivAt_of_tendsto (hasDerivAt_rowPhi_antideriv τ k hs)
    (hint_phi.add hint_2) hH_bot hH_top
  rw [sub_self, integral_add hint_phi hint_2] at hftc
  have hint2_eq : (∫ t : ℝ, (((s / (s + 2)) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ)) =
      (((s / (s + 2) * Y ^ (-1 - s) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2) : ℝ)) : ℂ) := by
    have hc := (Complex.ofRealCLM.integral_comp_comm (hint_Q.const_mul (s / (s + 2)))).symm
    simp only [Complex.ofRealCLM_apply] at hc
    rw [← hc, MeasureTheory.integral_const_mul, integral_quad_rpow_eq X hY, ← mul_assoc]
  rw [hint2_eq] at hftc
  exact eq_neg_of_add_eq_zero_left hftc

private lemma norm_rowPhiDeriv_le (τ : ℍ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    ‖rowPhiDeriv τ k s t‖ ≤
      3 * max 1 (τ.im)⁻¹ *
        ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-3 / 2 : ℝ) := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  set Q : ℝ := (X + t) ^ 2 + Y ^ 2
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  have him_le_Y : τ.im ≤ Y := by dsimp [Y]; nlinarith [τ.im_pos]
  have hQt : 0 < Q := by dsimp [Q]; positivity
  have hQrpow_le : Q ^ (-s / 2) ≤ max 1 (τ.im)⁻¹ := by
    rcases le_or_gt 1 Q with hQ1 | hQ1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)).trans (le_max_left _ _)
    · have him2_le : τ.im ^ 2 ≤ Q := by
        dsimp [Q]
        nlinarith [sq_nonneg (X + t), him_le_Y, τ.im_pos]
      have hinv_ge : 1 ≤ (τ.im)⁻¹ := (one_le_inv₀ τ.im_pos).mpr (by nlinarith [τ.im_pos])
      calc Q ^ (-s / 2)
          ≤ (τ.im ^ 2) ^ (-s / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos τ.im_pos) him2_le (by linarith)
        _ = ((τ.im)⁻¹) ^ s := by
            rw [← Real.rpow_natCast τ.im 2, ← Real.rpow_mul τ.im_pos.le, Nat.cast_ofNat,
              show (2 : ℝ) * (-s / 2) = -s by ring, Real.rpow_neg τ.im_pos.le,
              Real.inv_rpow τ.im_pos.le]
        _ ≤ (τ.im)⁻¹ := (Real.rpow_le_rpow_of_exponent_le hinv_ge hs1).trans_eq (Real.rpow_one _)
        _ ≤ max 1 (τ.im)⁻¹ := le_max_right _ _
  set w : ℂ := ((k : ℂ) + 1) * (τ : ℂ) + t
  have hw3_inv : ‖(w ^ 3)⁻¹‖ = Q ^ (-3 / 2 : ℝ) := by
    rw [norm_inv, norm_pow, norm_row_linear_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hQt.le, Nat.cast_ofNat, ← Real.rpow_neg hQt.le]
    congr 1
    ring
  have hw2_inv : ‖(w ^ 2)⁻¹‖ = Q ^ (-1 : ℝ) := by
    rw [norm_inv, norm_pow, norm_sq_row_linear, Real.rpow_neg_one]
  have hXt_le : |X + t| ≤ Q ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [Q]; linarith [sq_nonneg Y])
  change ‖(-2) * (w ^ 3)⁻¹ * ((Q ^ (-s / 2) : ℝ) : ℂ) -
    (w ^ 2)⁻¹ * ((s * (X + t) * Q ^ (-s / 2 - 1) : ℝ) : ℂ)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖(-2) * (w ^ 3)⁻¹ * ((Q ^ (-s / 2) : ℝ) : ℂ)‖ =
      2 * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hw3_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hQt.le _)]
    ring
  have ht2 : ‖(w ^ 2)⁻¹ * ((s * (X + t) * Q ^ (-s / 2 - 1) : ℝ) : ℂ)‖ ≤
      s * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by
    rw [norm_mul, hw2_inv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hs0, abs_of_nonneg (Real.rpow_nonneg hQt.le _)]
    calc Q ^ (-1 : ℝ) * (s * |X + t| * Q ^ (-s / 2 - 1))
        ≤ Q ^ (-1 : ℝ) * (s * Q ^ (1 / 2 : ℝ) * Q ^ (-s / 2 - 1)) := by gcongr
      _ = s * (Q ^ (-1 : ℝ) * Q ^ (1 / 2 : ℝ) * Q ^ (-s / 2 - 1)) := by ring
      _ = s * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add hQt, ← Real.rpow_add hQt, mul_assoc, ← Real.rpow_add hQt]
          congr 2
          ring
  calc ‖(-2) * (w ^ 3)⁻¹ * ((Q ^ (-s / 2) : ℝ) : ℂ)‖ +
        ‖(w ^ 2)⁻¹ * ((s * (X + t) * Q ^ (-s / 2 - 1) : ℝ) : ℂ)‖
      ≤ (2 + s) * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by rw [ht1]; linarith
    _ ≤ 3 * max 1 (τ.im)⁻¹ * Q ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hQrpow_le (Real.rpow_nonneg hQt.le _) (by positivity))
          (Real.rpow_nonneg hQt.le _)

private lemma tsum_int_rowPhi_eq (τ : ℍ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑' n : ℤ, rowPhi τ k s n) =
      (∫ t : ℝ, rowPhi τ k s t) +
        ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  have hint_phi : Integrable (rowPhi τ k s) :=
    (integrable_quad_rpow X hY (p := -(s + 2) / 2) (by linarith)).mono'
      (continuous_rowPhi τ k s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (norm_rowPhi_eq τ k s t).le)
  have hint_rem : Integrable fun t : ℝ ↦ (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := by
    refine ((integrable_quad_rpow X hY (p := -3 / 2) (by norm_num)).const_mul
        ((3 / 2) * max 1 (τ.im)⁻¹)).mono'
      ((Complex.continuous_ofReal.measurable.comp (measurable_periodicBernoulli 1)).mul
        (continuous_rowPhiDeriv τ k s).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |periodicBernoulli 1 t| * ‖rowPhiDeriv τ k s t‖
        ≤ (1 / 2) * (3 * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)) :=
          mul_le_mul (abs_periodicBernoulli_one_le t) (norm_rowPhiDeriv_le τ k hs0 hs1 t)
            (norm_nonneg _) (by positivity)
      _ = (3 / 2) * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ) := by ring
  have hsum_int : Summable fun n : ℤ ↦ rowPhi τ k s n := by
    rcases hs0.eq_or_lt with rfl | hs_pos
    · exact (linear_right_summable (τ : ℂ) ((k : ℤ) + 1) (k := 2) le_rfl).congr fun n ↦ by
        simp [rowPhi]
    · exact (((finTwoArrowEquiv ℤ).symm.summable_iff.mpr
        (summable_heckeVecTerm τ hs_pos)).prod_factor ((k : ℤ) + 1)).congr
        fun n ↦ (rowPhi_int_eq τ k s n).symm
  have hsum_lim := hsum_int.hasSum.comp tendsto_finset_Icc_int_atTop
  have hneg_nat : Tendsto (fun N : ℕ ↦ ((-(N : ℤ) : ℤ) : ℝ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).congr fun N ↦ by simp
  have hpos_nat : Tendsto (fun N : ℕ ↦ ((N : ℤ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.congr fun N ↦ by simp
  have hphi_top : Tendsto (rowPhi τ k s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 2) / 2)).comp
      (tendsto_quad_atTop X Y)).congr fun t ↦ by rw [Function.comp_apply, norm_rowPhi_eq, neg_div]
  have hphi_bot : Tendsto (rowPhi τ k s) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 2) / 2)).comp
      (tendsto_quad_atBot X Y)).congr fun t ↦ by rw [Function.comp_apply, norm_rowPhi_eq, neg_div]
  have hend_lim : Tendsto
      (fun N : ℕ ↦ (rowPhi τ k s (-(N : ℤ) : ℤ) + rowPhi τ k s (N : ℤ)) / 2) atTop (𝓝 0) := by
    simpa using ((hphi_bot.comp hneg_nat).add (hphi_top.comp hpos_nat)).div_const (2 : ℂ)
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ (∫ x in ((-(N : ℤ) : ℤ) : ℝ)..((N : ℤ) : ℝ), rowPhi τ k s x) +
        (rowPhi τ k s (-(N : ℤ) : ℤ) + rowPhi τ k s (N : ℤ)) / 2 +
        ∫ x in ((-(N : ℤ) : ℤ) : ℝ)..((N : ℤ) : ℝ),
          (periodicBernoulli 1 x : ℂ) * rowPhiDeriv τ k s x)
      atTop (𝓝 ((∫ t : ℝ, rowPhi τ k s t) +
        ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t)) := by
    simpa only [add_zero] using
      ((intervalIntegral_tendsto_integral hint_phi hneg_nat hpos_nat).add hend_lim).add
        (intervalIntegral_tendsto_integral hint_rem hneg_nat hpos_nat)
  exact tendsto_nhds_unique hsum_lim (hrhs_lim.congr fun N ↦
    (sum_Icc_eq_integral_first_order_complex (by omega : -(N : ℤ) ≤ (N : ℤ))
      (continuous_rowPhi τ k s) (continuous_rowPhiDeriv τ k s) (hasDerivAt_rowPhi τ k s)).symm)

private lemma e2Summand_succ_eq_integral_rem (τ : ℍ) (k : ℕ) :
    e2Summand ((k : ℤ) + 1) τ =
      ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k 0 t := by
  have h := tsum_int_rowPhi_eq τ k le_rfl zero_le_one
  rw [integral_rowPhi_eq τ k le_rfl] at h
  simp only [zero_div, zero_mul, Complex.ofReal_zero, neg_zero, zero_add] at h
  rw [← h]
  exact tsum_congr fun n ↦ by simp [eisSummand, rowPhi, zpow_neg, zpow_ofNat]

private lemma norm_integral_rem_le (τ : ℍ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t‖ ≤
      ((3 / 2) * max 1 (τ.im)⁻¹ * π / τ.im ^ 2) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  let B : ℝ → ℝ := fun t ↦
    (3 / 2) * max 1 (τ.im)⁻¹ * (Y ^ (-3 : ℝ) * (1 + ((X + t) / Y) ^ 2)⁻¹)
  have hB_int : Integrable B :=
    (((integrable_inv_one_add_sq.comp_div hY.ne').comp_add_left X).const_mul
      (Y ^ (-3 : ℝ))).const_mul _
  have hle : ∀ t : ℝ, ‖(periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t‖ ≤ B t := fun t ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hq := quad_rpow_le_inv_one_add_sq X hY (by norm_num : (-3 / 2 : ℝ) ≤ -1) t
    rw [show (2 : ℝ) * (-3 / 2 : ℝ) = -3 by ring] at hq
    calc |periodicBernoulli 1 t| * ‖rowPhiDeriv τ k s t‖
        ≤ (1 / 2) * (3 * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)) :=
          mul_le_mul (abs_periodicBernoulli_one_le t) (norm_rowPhiDeriv_le τ k hs0 hs1 t)
            (norm_nonneg _) (by positivity)
      _ = (3 / 2) * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ) := by ring
      _ ≤ B t := mul_le_mul_of_nonneg_left hq (by positivity)
  refine (norm_integral_le_of_norm_le hB_int (Filter.Eventually.of_forall hle)).trans_eq ?_
  dsimp [B]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_add_left_eq_self (fun t : ℝ ↦ (1 + (t / Y) ^ 2)⁻¹) X,
    Measure.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) Y, abs_of_pos hY,
    smul_eq_mul, integral_univ_inv_one_add_sq]
  have hY3 : Y ^ (-3 : ℝ) * (Y * π) = π / Y ^ 2 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
    field_simp [hY.ne']
  rw [hY3]
  dsimp [Y]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [τ.im_ne_zero, hk]

private lemma summable_rem_majorant (τ : ℍ) :
    Summable fun k : ℕ ↦
      ((3 / 2) * max 1 (τ.im)⁻¹ * π / τ.im ^ 2) * (((k : ℝ) + 1) ^ 2)⁻¹ :=
  Summable.mul_left _ <|
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr
      fun k ↦ by push_cast; rfl

private lemma G2_eq_zero_add_two_mul_tsum_nat (τ : ℍ) :
    G2 τ = e2Summand 0 τ + 2 * ∑' k : ℕ, e2Summand ((k : ℤ) + 1) τ := by
  have hsum_nat : Summable fun k : ℕ ↦ e2Summand ((k : ℤ) + 1) τ :=
    Summable.of_norm_bounded (summable_rem_majorant τ) fun k ↦ by
      rw [e2Summand_succ_eq_integral_rem]
      exact norm_integral_rem_le τ k le_rfl zero_le_one
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), e2Summand m τ)
      atTop (𝓝 (G2 τ)) := by
    have hs := hasSum_e2Summand_symmetricIcc τ
    rw [← G2_eq_tsum_cexp] at hs
    simpa only [HasSum, SummationFilter.symmetricIcc_eq_map_Icc_nat, tendsto_map'_iff,
      Function.comp_def] using hs
  refine tendsto_nhds_unique hlim1
    ((((hsum_nat.hasSum.comp tendsto_finset_range).const_mul 2).const_add (e2Summand 0 τ)).congr
      fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.sum_Icc_of_even_eq_range (e2Summand_even τ), Finset.sum_range_succ',
    smul_add, nsmul_eq_mul, Nat.cast_zero, Nat.cast_ofNat]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private lemma tendsto_tsum_integral_rem (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' k : ℕ, ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t)
      (𝓝[>] 0) (𝓝 (∑' k : ℕ, e2Summand ((k : ℤ) + 1) τ)) := by
  have hev : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hpt : ∀ k : ℕ, Tendsto
      (fun s : ℝ ↦ ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t)
      (𝓝[>] 0) (𝓝 (e2Summand ((k : ℤ) + 1) τ)) := fun k ↦ by
    rw [e2Summand_succ_eq_integral_rem]
    set X : ℝ := ((k : ℝ) + 1) * τ.re
    set Y : ℝ := ((k : ℝ) + 1) * τ.im
    have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
    let B : ℝ → ℝ := fun t ↦ (3 / 2) * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)
    refine tendsto_integral_filter_of_dominated_convergence B
      (Filter.Eventually.of_forall fun s ↦
        ((Complex.continuous_ofReal.measurable.comp (measurable_periodicBernoulli 1)).mul
          (continuous_rowPhiDeriv τ k s).measurable).aestronglyMeasurable)
      ?_ ((integrable_quad_rpow X hY (p := -3 / 2) (by norm_num)).const_mul _) ?_
    · filter_upwards [hev] with s hs
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |periodicBernoulli 1 t| * ‖rowPhiDeriv τ k s t‖
          ≤ (1 / 2) * (3 * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)) :=
            mul_le_mul (abs_periodicBernoulli_one_le t)
              (norm_rowPhiDeriv_le τ k hs.1.le hs.2.le t) (norm_nonneg _) (by positivity)
        _ = B t := by dsimp [B]; ring
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hQ_pos : 0 < (X + t) ^ 2 + Y ^ 2 := by positivity
      have hc1 : Continuous fun s : ℝ ↦ -s / 2 := (continuous_id.neg).div_const 2
      have hc2 : Continuous fun s : ℝ ↦ -s / 2 - 1 := hc1.sub continuous_const
      have hcont_s : Continuous fun s : ℝ ↦
          (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := by
        refine continuous_const.mul (Continuous.sub (Continuous.mul continuous_const ?_)
          (Continuous.mul continuous_const ?_))
        · exact Complex.continuous_ofReal.comp ((Real.continuous_const_rpow hQ_pos.ne').comp hc1)
        · refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
          · exact continuous_id.mul continuous_const
          · exact (Real.continuous_const_rpow hQ_pos.ne').comp hc2
      exact (hcont_s.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_tsum_of_dominated_convergence (summable_rem_majorant τ) hpt ?_
  filter_upwards [hev] with s hs k
  exact norm_integral_rem_le τ k hs.1.le hs.2.le

private lemma tendsto_integral_one_add_sq_rpow :
    Tendsto (fun s : ℝ ↦ ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2)) (𝓝[>] 0) (𝓝 π) := by
  rw [← integral_univ_inv_one_add_sq]
  have hev : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hc_base : Continuous fun u : ℝ ↦ 1 + u ^ 2 := continuous_const.add (continuous_pow 2)
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
    (Filter.Eventually.of_forall fun s ↦
      (hc_base.rpow_const fun u ↦ Or.inl (by positivity)).aestronglyMeasurable)
    ?_ integrable_inv_one_add_sq ?_
  · filter_upwards [hev] with s hs
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg u))
      (by linarith [hs.1])).trans_eq (Real.rpow_neg_one _)
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    have hu_pos : 0 < 1 + u ^ 2 := by positivity
    have hcont : Continuous fun s : ℝ ↦ (1 + u ^ 2) ^ (-(s + 2) / 2) :=
      (Real.continuous_const_rpow hu_pos.ne').comp
        (((continuous_id.add continuous_const).neg).div_const 2)
    simpa only [zero_add, show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_tsum_succ_rpow :
    Tendsto (fun s : ℝ ↦ s * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-1 - s)) (𝓝[>] 0) (𝓝 1) := by
  have hc_add : Continuous fun s : ℝ ↦ 1 + s := continuous_const.add continuous_id
  have hshift : Tendsto (fun s : ℝ ↦ 1 + s) (𝓝[>] 0) (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hc_add.tendsto 0).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact mem_Ioi.mpr (by linarith)⟩
  refine (tendsto_sub_mul_tsum_nat_rpow.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_apply]
  rw [show (1 + s) - 1 = s by ring]
  congr 1
  have hsum_nat : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 + s) := by
    simpa [one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
      Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s)
  rw [hsum_nat.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : 1 + s ≠ 0),
    div_zero, zero_add]
  exact tsum_congr fun k ↦ by
    rw [Nat.cast_add, Nat.cast_one, one_div, ← Real.rpow_neg (by positivity)]
    congr 1
    ring

private lemma tendsto_tsum_integral_rowPhi (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ ∑' k : ℕ, ∫ t : ℝ, rowPhi τ k s t) (𝓝[>] 0)
      (𝓝 (-((π / (2 * τ.im) : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun s : ℝ ↦ 1 / (s + 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ 1 / (s + 2)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ ↦ (τ.im) ^ (-1 - s)) (𝓝[>] 0) (𝓝 ((τ.im)⁻¹)) := by
    have hc : Continuous fun s : ℝ ↦ (τ.im) ^ (-1 - s) :=
      (Real.continuous_const_rpow τ.im_ne_zero).comp (continuous_const.sub continuous_id)
    simpa [Real.rpow_neg_one] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_real : Tendsto (fun s : ℝ ↦ -(1 / (s + 2) * (τ.im) ^ (-1 - s) *
      (∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2)) * (s * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-1 - s))))
      (𝓝[>] 0) (𝓝 (-(π / (2 * τ.im)))) := by
    convert (((h1.mul h2).mul tendsto_integral_one_add_sq_rpow).mul
      tendsto_mul_tsum_succ_rpow).neg using 2
    ring
  have hlim_c := (Complex.continuous_ofReal.tendsto _).comp hlim_real
  rw [Complex.ofReal_neg] at hlim_c
  refine hlim_c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_apply]
  have hterm : ∀ k : ℕ, (∫ t : ℝ, rowPhi τ k s t) =
      ((( -(s / (s + 2) * (τ.im) ^ (-1 - s) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2)) *
          ((k : ℝ) + 1) ^ (-1 - s) : ℝ)) : ℂ) := fun k ↦ by
    rw [integral_rowPhi_eq τ k hs.le,
      Real.mul_rpow (by positivity : 0 ≤ (k : ℝ) + 1) τ.im_pos.le]
    push_cast
    ring
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, tsum_mul_left]
  push_cast
  ring

private lemma hecke_tsum_decomp (τ : ℍ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
          ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      2 * riemannZeta ((2 : ℂ) + s) +
        2 * ((∑' k : ℕ, ∫ t : ℝ, rowPhi τ k s t) +
          ∑' k : ℕ, ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t) := by
  rw [tsum_subtype_eq_tsum_heckeVecTerm]
  have hprod : Summable fun p : ℤ × ℤ ↦ heckeVecTerm τ s ![p.1, p.2] :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_heckeVecTerm τ hs0)
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  simp only [finTwoArrowEquiv_symm_apply]
  rw [hprod.tsum_prod]
  let row : ℤ → ℂ := fun m ↦ ∑' n : ℤ, heckeVecTerm τ s ![m, n]
  have hrow_even : Function.Even row := fun m ↦ by
    dsimp [row]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change heckeVecTerm τ s ![-m, -n] = heckeVecTerm τ s ![m, n]
    have hzero_iff : (![-m, -n] : Fin 2 → ℤ) = 0 ↔ (![m, n] : Fin 2 → ℤ) = 0 := by
      rw [pair_vec_eq_zero_iff, pair_vec_eq_zero_iff, neg_eq_zero, neg_eq_zero]
    by_cases hv : (![m, n] : Fin 2 → ℤ) = 0
    · simp [heckeVecTerm, hv, hzero_iff.mpr hv]
    · simp only [heckeVecTerm, hv, mt hzero_iff.mp hv, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_neg]
      rw [show -(m : ℂ) * (τ : ℂ) + -(n : ℂ) = -((m : ℂ) * (τ : ℂ) + n) by ring, neg_sq, norm_neg]
  have hint_even : (∑' m : ℤ, row m) = row 0 + 2 * ∑' k : ℕ, row ((k : ℤ) + 1) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hrow_even hprod.prod,
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ row k)]
    simp [Nat.cast_add, Nat.cast_one]
  rw [show (∑' m : ℤ, ∑' n : ℤ, heckeVecTerm τ s ![m, n]) = ∑' m : ℤ, row m from rfl, hint_even]
  have h0_eq : row 0 = 2 * riemannZeta ((2 : ℂ) + s) := by
    dsimp [row]
    have h0_ev : Function.Even (fun n : ℤ ↦ heckeVecTerm τ s ![0, n]) := fun n ↦ by
      dsimp only
      by_cases hn : n = 0
      · simp [hn]
      · have h1 : (![0, n] : Fin 2 → ℤ) ≠ 0 := fun h ↦ hn ((pair_vec_eq_zero_iff _ _).mp h).2
        have h2 : (![0, -n] : Fin 2 → ℤ) ≠ 0 :=
          fun h ↦ hn (neg_eq_zero.mp ((pair_vec_eq_zero_iff _ _).mp h).2)
        simp [heckeVecTerm, h1, h2]
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat h0_ev (hprod.prod_factor 0),
      show heckeVecTerm τ s ![0, 0] = 0 by
        simp [heckeVecTerm, (pair_vec_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩],
      zero_add, nsmul_eq_mul, Nat.cast_ofNat,
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ heckeVecTerm τ s ![0, k]),
      zeta_eq_tsum_one_div_nat_add_one_cpow (s := (2 : ℂ) + s) (by simp; linarith)]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hk_ne : (![0, ((k + 1 : ℕ) : ℤ)] : Fin 2 → ℤ) ≠ 0 :=
      fun h ↦ by have h0 := (pair_vec_eq_zero_iff _ _).mp h; omega
    simp only [heckeVecTerm, hk_ne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, Complex.norm_natCast]
    rw [nat_succ_cpow_two_add k s, one_div]
  have hk_eq : ∀ k : ℕ, row ((k : ℤ) + 1) = (∫ t : ℝ, rowPhi τ k s t) +
      ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := fun k ↦ by
    rw [← tsum_int_rowPhi_eq τ k hs0.le hs1.le]
    exact tsum_congr fun n ↦ (rowPhi_int_eq τ k s n).symm
  have hsum1 : Summable fun k : ℕ ↦ ∫ t : ℝ, rowPhi τ k s t := by
    have h1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-1 - s) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s))).congr fun k ↦ by
        rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity)]
        congr 1
        ring
    refine (Complex.ofRealCLM.summable (h1.mul_left (-(s / (s + 2) * (τ.im) ^ (-1 - s) *
      ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2))))).congr fun k ↦ ?_
    rw [integral_rowPhi_eq τ k hs0.le, Real.mul_rpow (by positivity : 0 ≤ (k : ℝ) + 1) τ.im_pos.le]
    simp only [Complex.ofRealCLM_apply]
    push_cast
    ring
  have hsum2 : Summable fun k : ℕ ↦ ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t :=
    Summable.of_norm_bounded (summable_rem_majorant τ)
      fun k ↦ norm_integral_rem_le τ k hs0.le hs1.le
  rw [h0_eq, tsum_congr hk_eq, hsum1.tsum_add hsum2]

private lemma tendsto_riemannZeta_two_add :
    Tendsto (fun s : ℝ ↦ riemannZeta ((2 : ℂ) + s)) (𝓝[>] 0) (𝓝 (riemannZeta 2)) := by
  have hd : DifferentiableAt ℂ riemannZeta 2 := differentiableAt_riemannZeta (by norm_num)
  have hc_inner : Continuous fun s : ℝ ↦ (2 : ℂ) + s :=
    continuous_const.add Complex.continuous_ofReal
  have hc0 : Tendsto (fun s : ℝ ↦ (2 : ℂ) + s) (𝓝 0) (𝓝 2) := by simpa using hc_inner.tendsto 0
  exact (hd.continuousAt.tendsto.comp hc0).mono_left nhdsWithin_le_nhds

/-! ### 3. Main Hecke Limit Theorems -/

/-- Hecke's trick for the weight-$2$ Eisenstein series: as $s \to 0^+$, the radially damped
lattice series $\sum_{(m, n) \neq (0, 0)} (m\tau + n)^{-2} |m\tau + n|^{-s}$ converges to the
non-holomorphic modular form $G_2(\tau) - \pi / \mathrm{Im}\,\tau$. -/
theorem tendsto_tsum_hecke_G2 (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
          ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 (EisensteinSeries.G2 τ - π / (τ.im : ℂ))) := by
  have hrow0 : Tendsto (fun s : ℝ ↦ 2 * riemannZeta ((2 : ℂ) + s)) (𝓝[>] 0)
      (𝓝 (e2Summand 0 τ)) := by
    rw [e2Summand_zero_eq_two_riemannZeta_two]
    exact tendsto_riemannZeta_two_add.const_mul 2
  have hall := hrow0.add
    (((tendsto_tsum_integral_rowPhi τ).add (tendsto_tsum_integral_rem τ)).const_mul 2)
  have htarget : e2Summand 0 τ +
      2 * (-((π / (2 * τ.im) : ℝ) : ℂ) + ∑' k : ℕ, e2Summand ((k : ℤ) + 1) τ) =
      G2 τ - π / (τ.im : ℂ) := by
    rw [G2_eq_zero_add_two_mul_tsum_nat τ]
    have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
    push_cast
    field_simp [him]
    ring
  rw [htarget] at hall
  refine hall.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using (hecke_tsum_decomp τ hs.1 hs.2).symm

private lemma tendsto_tsum_hecke_G2_gammaSet (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' u : EisensteinSeries.gammaSet 1 1 0,
        (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
          ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 ((EisensteinSeries.G2 τ - π / (τ.im : ℂ)) / riemannZeta 2)) := by
  have hzeta2_ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  refine ((tendsto_tsum_hecke_G2 τ).div tendsto_riemannZeta_two_add hzeta2_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_riemannZeta_two_add.eventually_ne hzeta2_ne] with s (hs : 0 < s) hzne
  dsimp only [Pi.div_apply]
  rw [tsum_hecke_G2_eq_riemannZeta_mul_gammaSet τ hs, mul_div_cancel_left₀ _ hzne]

/-- Coprime-ray $k^{-2}$ Hecke limit: as $s \to 0^+$,
$\sum_{k = 0}^{\infty} \sum_{\mathrm{gcd}(m, n) = 1}
((k + 1)^2 (m\tau + n)^2 |m\tau + n|^s)^{-1} \to G_2(\tau) - \pi / \mathrm{Im}\,\tau$. -/
theorem tendsto_tsum_nat_gammaSet_hecke_G2 (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' k : ℕ, ∑' u : EisensteinSeries.gammaSet 1 1 0,
        (((k : ℂ) + 1) ^ 2 * ((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
          ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 (EisensteinSeries.G2 τ - π / (τ.im : ℂ))) := by
  have hzeta2_ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hzeta2_sum : (∑' k : ℕ, (((k : ℂ) + 1) ^ 2)⁻¹) = riemannZeta 2 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (2 : ℂ)) (by norm_num)]
    exact tsum_congr fun k ↦ by simp [one_div, cpow_ofNat]
  have hmul := (tendsto_tsum_hecke_G2_gammaSet τ).const_mul (riemannZeta 2)
  rw [mul_div_cancel₀ _ hzeta2_ne] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
  rw [← hzeta2_sum, ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun _ ↦ by rw [← mul_inv, mul_assoc]

end

end Papers.arxiv_2502_02432
