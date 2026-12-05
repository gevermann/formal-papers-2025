module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Blaschke-Quotient Representations of Schwarz–Christoffel Pre-Schwarzians

This module proves the Chuaqui–Duren–Osgood (2012) Blaschke-quotient factorizations (equations
(16) and (17) in `arXiv:2510.20065v1`, Section 4) directly from Schwarz–Christoffel partial
fractions under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.20065».exists_blaschkeQuotient_of_preSchwarzian_sum`: for injective unit
  circle prevertices `w : Fin N → Circle` and nonzero real turning exponents `e : Fin N → ℝ` with
  `∑ i, e i = -2`, constructs disjoint unit-disc zero multisets `A_k`, `A_m` (`k + m + 1 = N`)
  and Blaschke products `B_k`, `B_m` such that `B_m z - z * B_k z ≠ 0` on
  `Metric.closedBall 0 1 \ range w`, `B_m 0 ≠ 0`, and
  `∑ i, e i / (z - w i) = 2 * B_k z / (B_m z - z * B_k z)`.
* `Papers.«arxiv-2510.20065».exists_blaschkeQuotient_of_exterior_preSchwarzian_sum`: the exterior
  counterpart for `∑ i, e i = 2` and `∑ i, e i / w i = 0`, constructing disjoint unit-disc zero
  multisets `A_k`, `A_m` (`k + m + 2 = N`) with `B_m 0 ≠ 0`, `z ^ 2 * B_k z - B_m z ≠ 0` on
  `Metric.closedBall 0 1 \ range w`, and
  `z * (-2 / z + ∑ i, e i / (z - w i)) = 2 * B_m z / (z ^ 2 * B_k z - B_m z)` away from `0`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology
open scoped ComplexConjugate

section PolynomialBlaschke

private noncomputable def blaschkeDenom (A : Multiset ℂ) (z : ℂ) : ℂ :=
  (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod

private lemma blaschkeDenom_ne_zero {A : Multiset ℂ} (hA : Complex.IsUnitDiscBlaschkeZeros A)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : blaschkeDenom A z ≠ 0 := by
  refine Multiset.prod_ne_zero fun hy ↦ ?_
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp hy
  exact Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha hz h0

private lemma blaschkeProduct_mul_blaschkeDenom (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Complex.blaschkeProduct u A z * blaschkeDenom A z =
      (u : ℂ) * (A.map fun a ↦ z - a).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [Complex.blaschkeProduct_zero, blaschkeDenom]
  | cons a s ih =>
    rw [Complex.isUnitDiscBlaschkeZeros_cons] at hA
    have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
      Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
        (Complex.isUnitDiscBlaschkeZeros_singleton.mpr hA.1) (Multiset.mem_singleton_self a) hz
    rw [Complex.blaschkeProduct_cons, Complex.blaschkeFactor_def, blaschkeDenom,
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have ih' := ih hA.2
    rw [blaschkeDenom] at ih'
    calc
      (z - a) / (1 - starRingEnd ℂ a * z) * Complex.blaschkeProduct u s z *
          ((1 - starRingEnd ℂ a * z) * (s.map fun x ↦ 1 - starRingEnd ℂ x * z).prod) =
        (z - a) * ((1 - starRingEnd ℂ a * z) / (1 - starRingEnd ℂ a * z)) *
          (Complex.blaschkeProduct u s z * (s.map fun x ↦ 1 - starRingEnd ℂ x * z).prod) := by ring
      _ = (z - a) * 1 * ((u : ℂ) * (s.map fun x ↦ z - x).prod) := by rw [div_self hden, ih']
      _ = (u : ℂ) * ((z - a) * (s.map fun x ↦ z - x).prod) := by ring

private lemma infinite_unitCircle : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  have hinj : Set.InjOn (fun t : ℝ ↦ (Circle.exp t : ℂ)) (Ioo 0 1) := fun t₁ ht₁ t₂ ht₂ heq ↦
    Circle.exp_injOn_Ico (a := 0) (b := 1) (by linarith [Real.two_le_pi])
      ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₂.1.le, ht₂.2⟩ (Subtype.ext heq)
  refine ((Set.Ioo_infinite zero_lt_one).image hinj).mono fun z hz ↦ ?_
  rcases hz with ⟨t, _, rfl⟩
  exact Circle.norm_coe _

private lemma continuous_circle_eq_of_forall_ne {N : ℕ} (w : Fin N → Circle)
    {lhs rhs : ℂ → ℂ} (hlhs : Continuous lhs) (hrhs : Continuous rhs)
    (heq : ∀ y : ℂ, ‖y‖ = 1 → (∀ j, y ≠ (w j : ℂ)) → lhs y = rhs y)
    {z : ℂ} (hz : ‖z‖ = 1) : lhs z = rhs z := by
  by_cases hzw : ∀ j, z ≠ (w j : ℂ)
  · exact heq z hz hzw
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hγ_cont : Continuous γ :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦ Complex.norm_exp_ofReal_mul_I t
  have hγ_arg : γ z.arg = z := by
    dsimp [γ]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h
  have hlim : Filter.Tendsto γ (𝓝[≠] z.arg) (𝓝 z) := by
    have h1 : Filter.Tendsto γ (𝓝[≠] z.arg) (𝓝 (γ z.arg)) :=
      hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hγ_arg] at h1
  have hne_fin : ∀ᶠ t in 𝓝[≠] z.arg, ∀ j : Fin N, γ t ≠ (w j : ℂ) := by
    let Sset : Set ℂ := Finset.univ.image (fun j : Fin N ↦ (w j : ℂ))
    have hS : Sset.Finite := Finset.finite_toSet _
    have hfin_t : Set.Finite {t ∈ Ioo (z.arg - 1) (z.arg + 1) | γ t ∈ Sset} := by
      refine Set.Finite.of_finite_image (hS.subset (image_subset_iff.mpr fun t ht ↦ ht.2)) ?_
      intro t₁ ht₁ t₂ ht₂ heqt
      exact Circle.exp_injOn_Ico (a := z.arg - 1) (b := z.arg + 1) (by linarith [Real.two_le_pi])
        ⟨ht₁.1.1.le, ht₁.1.2⟩ ⟨ht₂.1.1.le, ht₂.1.2⟩
        (Subtype.ext (by simpa only [γ, Circle.coe_exp, Complex.ofReal_mul] using heqt))
    let F : Set ℝ := {t | t ∈ Ioo (z.arg - 1) (z.arg + 1) ∧ γ t ∈ Sset} \ {z.arg}
    have hnhds : Fᶜ ∈ 𝓝[≠] z.arg := by
      rw [mem_nhdsWithin]
      exact ⟨Fᶜ, (hfin_t.subset Set.sdiff_subset).isClosed.isOpen_compl,
        fun h ↦ h.2 rfl, fun t ht ↦ ht.1⟩
    have hIoo : Ioo (z.arg - 1) (z.arg + 1) ∈ 𝓝 z.arg :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin, hnhds] with
      t ht_int ht_ne ht_not j heqj
    exact ht_not ⟨⟨ht_int, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heqj.symm⟩⟩, ht_ne⟩
  have hev_eq : (fun t : ℝ ↦ lhs (γ t)) =ᶠ[𝓝[≠] z.arg] (fun t : ℝ ↦ rhs (γ t)) := by
    filter_upwards [hne_fin] with t ht
    exact heq (γ t) (hγ_norm t) ht
  exact tendsto_nhds_unique ((hlhs.continuousAt.tendsto.comp hlim).congr' hev_eq)
    (hrhs.continuousAt.tendsto.comp hlim)

private lemma reciprocal_eval_factor_prod (P : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    z ^ P.natDegree * starRingEnd ℂ (P.eval z) =
      starRingEnd ℂ P.leadingCoeff *
        (P.roots.map fun r ↦ 1 - starRingEnd ℂ r * z).prod := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hinv : starRingEnd ℂ z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hdeg : P.roots.card = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hPeval : P.eval z = P.leadingCoeff * (P.roots.map fun r ↦ z - r).prod := by
    conv_lhs => rw [hsplit]
    simp [Polynomial.eval_multiset_prod]
  rw [hPeval, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def]
  have hpow : z ^ P.natDegree = (P.roots.map fun _ ↦ z).prod := by simp [hdeg]
  have hprod : (P.roots.map fun _ ↦ z).prod *
      (P.roots.map fun r ↦ starRingEnd ℂ (z - r)).prod =
      (P.roots.map fun r ↦ 1 - starRingEnd ℂ r * z).prod := by
    clear hsplit hdeg hPeval hpow
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have h1 : z * starRingEnd ℂ (z - r) = 1 - starRingEnd ℂ r * z := by
        rw [map_sub, hinv, mul_sub, mul_inv_cancel₀ hz0, mul_comm z]
      calc
        (z * (s.map fun _ ↦ z).prod) * (starRingEnd ℂ (z - r) *
            (s.map fun x ↦ starRingEnd ℂ (z - x)).prod) =
          (z * starRingEnd ℂ (z - r)) *
            ((s.map fun _ ↦ z).prod * (s.map fun x ↦ starRingEnd ℂ (z - x)).prod) := by ring
        _ = (1 - starRingEnd ℂ r * z) * (s.map fun x ↦ 1 - starRingEnd ℂ x * z).prod := by
          rw [h1, ih]
  rw [mul_left_comm, hpow, hprod]

private lemma prod_one_sub_conj_mul_eq_prod_sub {R : Multiset ℂ}
    (hR : ∀ c ∈ R, 1 < ‖c‖) (z : ℂ) :
    let A_m := R.map (fun c ↦ (starRingEnd ℂ c)⁻¹)
    (R.map fun c ↦ 1 - starRingEnd ℂ c * z).prod =
      (A_m.map fun d ↦ -d⁻¹).prod * (A_m.map fun d ↦ z - d).prod ∧
    (R.map fun c ↦ z - c).prod =
      (A_m.map fun d ↦ -(starRingEnd ℂ d)⁻¹).prod * blaschkeDenom A_m z := by
  intro A_m
  induction R using Multiset.induction_on with
  | empty => simp [A_m, blaschkeDenom]
  | cons c s ih =>
    have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hR c (Multiset.mem_cons_self c s)))
    have hc' : starRingEnd ℂ c ≠ 0 := (map_ne_zero _).mpr hc0
    have ih' := ih fun x hx ↦ hR x (Multiset.mem_cons_of_mem hx)
    set d : ℂ := (starRingEnd ℂ c)⁻¹
    have hconj_d : starRingEnd ℂ d = c⁻¹ := by simp [d]
    have h1 : 1 - starRingEnd ℂ c * z = (-d⁻¹) * (z - d) := by
      dsimp [d]; rw [inv_inv]; field_simp [hc']; ring
    have h2 : z - c = (-(starRingEnd ℂ d)⁻¹) * (1 - starRingEnd ℂ d * z) := by
      rw [hconj_d, inv_inv]; field_simp [hc0]; ring
    constructor
    · dsimp [A_m] at ih' ⊢
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [h1, ih'.1]; ring
    · dsimp [A_m] at ih' ⊢
      simp only [blaschkeDenom, Multiset.map_cons, Multiset.prod_cons] at ih' ⊢
      rw [h2, ih'.2]; ring

private lemma exists_blaschke_pair_of_reciprocal_polynomial
    {P Q_target : Polynomial ℂ} {d : ℕ} {c_unit : Circle}
    (hP_deg : P.natDegree = d) (hP_ne : P ≠ 0)
    (hcoprime : ∀ z : ℂ, ¬ (P.eval z = 0 ∧ Q_target.eval z = 0))
    (hrec : ∀ z : ℂ, ‖z‖ = 1 →
      z ^ d * starRingEnd ℂ (P.eval z) = (c_unit : ℂ) * Q_target.eval z) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ) (H : ℂ → ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧ Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧ A_k.card + A_m.card = d ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, H z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        P.eval z = H z * Complex.blaschkeProduct u_k A_k z ∧
        Q_target.eval z = H z * Complex.blaschkeProduct u_m A_m z) := by
  classical
  have hP_split := IsAlgClosed.splits P
  have hP_card : P.roots.card = d := by rw [← hP_deg, hP_split.natDegree_eq_card_roots]
  have hQ_ne_on_circle : ∀ z : ℂ, ‖z‖ = 1 → P.eval z ≠ 0 ∧ Q_target.eval z ≠ 0 := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hr := hrec z hz
    have hP0 : P.eval z ≠ 0 := fun h ↦ by
      rw [h, map_zero, mul_zero] at hr
      exact hcoprime z ⟨h, (mul_eq_zero.mp hr.symm).resolve_left (Circle.coe_ne_zero c_unit)⟩
    have hQ0 : Q_target.eval z ≠ 0 := fun h ↦ by
      rw [h, mul_zero, mul_eq_zero] at hr
      rcases hr with hzpow | hconj
      · exact hz0 (eq_zero_of_pow_eq_zero hzpow)
      · exact hP0 ((map_eq_zero _).mp hconj)
    exact ⟨hP0, hQ0⟩
  let P_prod : Polynomial ℂ := Polynomial.C (starRingEnd ℂ P.leadingCoeff) *
    (P.roots.map fun r ↦ 1 - Polynomial.C (starRingEnd ℂ r) * Polynomial.X).prod
  have hP_prod_eq : P_prod = Polynomial.C (c_unit : ℂ) * Q_target := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (infinite_unitCircle.mono ?_)
    intro z hz
    have h1 := reciprocal_eval_factor_prod P z hz
    rw [hP_deg, hrec z hz] at h1
    simpa [P_prod, Polynomial.eval_multiset_prod] using h1.symm
  let A_k : Multiset ℂ := P.roots.filter (fun z ↦ ‖z‖ < 1)
  let R_out : Multiset ℂ := P.roots.filter (fun z ↦ ¬ ‖z‖ < 1)
  have hR_out_gt : ∀ c ∈ R_out, 1 < ‖c‖ := fun c hc ↦ by
    rw [Multiset.mem_filter] at hc
    have hne : ‖c‖ ≠ 1 := fun h1 ↦ (hQ_ne_on_circle c h1).1 ((Polynomial.mem_roots hP_ne).mp hc.1)
    exact lt_of_le_of_ne (not_lt.mp hc.2) hne.symm
  let A_m : Multiset ℂ := R_out.map (fun c ↦ (starRingEnd ℂ c)⁻¹)
  have hAk : Complex.IsUnitDiscBlaschkeZeros A_k := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hAm : Complex.IsUnitDiscBlaschkeZeros A_m := fun x hx ↦ by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_inv, Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ (hR_out_gt c hc)
  have hdisj : Disjoint A_k A_m := by
    rw [Multiset.disjoint_left]
    intro x hxAk hxAm
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hxAm
    have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hR_out_gt c hc))
    have hx_root_P : P.eval (starRingEnd ℂ c)⁻¹ = 0 :=
      (Polynomial.mem_roots hP_ne).mp (Multiset.mem_filter.mp hxAk).1
    have h0 : P_prod.eval (starRingEnd ℂ c)⁻¹ = 0 := by
      have hmem : (1 - Polynomial.C (starRingEnd ℂ c) * Polynomial.X) ∈
          P.roots.map (fun r ↦ 1 - Polynomial.C (starRingEnd ℂ r) * Polynomial.X) :=
        Multiset.mem_map.mpr ⟨c, (Multiset.mem_filter.mp hc).1, rfl⟩
      have hfactor : (Polynomial.eval (starRingEnd ℂ c)⁻¹)
          (1 - Polynomial.C (starRingEnd ℂ c) * Polynomial.X) = 0 := by
        simp [mul_inv_cancel₀ ((map_ne_zero _).mpr hc0)]
      have hprod0 :
          (P.roots.map fun r ↦ 1 - Polynomial.C (starRingEnd ℂ r) * Polynomial.X).prod.eval
            (starRingEnd ℂ c)⁻¹ = 0 := by
        rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        exact Multiset.mem_map.mpr ⟨_, hmem, hfactor⟩
      simp [P_prod, hprod0]
    rw [hP_prod_eq, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at h0
    exact hcoprime (starRingEnd ℂ c)⁻¹ ⟨hx_root_P, h0.resolve_left (Circle.coe_ne_zero c_unit)⟩
  have hpart : P.roots = A_k + R_out := (Multiset.filter_add_not _ P.roots).symm
  have hcard : A_k.card + A_m.card = d := by
    rw [← hP_card, hpart, Multiset.card_add, Multiset.card_map]
  let α_P : ℂ := P.leadingCoeff * (A_m.map fun d ↦ -(starRingEnd ℂ d)⁻¹).prod
  let α_Q : ℂ := (c_unit : ℂ)⁻¹ * starRingEnd ℂ P.leadingCoeff * (A_m.map fun d ↦ -d⁻¹).prod
  have hAm_ne_zero : ∀ d ∈ A_m, d ≠ 0 := fun d hd ↦ by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hd
    exact inv_ne_zero ((map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans (hR_out_gt c hc))))
  have hα_Q_ne : α_Q ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero c_unit))
    ((map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)))
    (Multiset.prod_ne_zero fun hx ↦ by
      obtain ⟨d, hd, h0⟩ := Multiset.mem_map.mp hx
      exact neg_ne_zero.mpr (inv_ne_zero (hAm_ne_zero d hd)) h0)
  have hnorm_α : ‖α_P‖ = ‖α_Q‖ := by
    have hprod_norm :
        ‖(A_m.map fun d ↦ -(starRingEnd ℂ d)⁻¹).prod‖ = ‖(A_m.map fun d ↦ -d⁻¹).prod‖ := by
      simp only [Multiset.norm_prod, Multiset.map_map, Function.comp_def, norm_neg, norm_inv,
        Complex.norm_conj]
    simp only [α_P, α_Q, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, Complex.norm_conj,
      hprod_norm]
  let u_k : Circle := ⟨α_P / α_Q, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_div, hnorm_α, div_self (norm_ne_zero_iff.mpr hα_Q_ne)])⟩
  let H : ℂ → ℂ := fun z ↦ α_Q * blaschkeDenom A_k z * blaschkeDenom A_m z
  refine ⟨u_k, 1, A_k, A_m, H, hAk, hAm, hdisj, hcard, ?_, ?_⟩
  · intro z hz
    exact mul_ne_zero (mul_ne_zero hα_Q_ne (blaschkeDenom_ne_zero hAk hz))
      (blaschkeDenom_ne_zero hAm hz)
  · intro z hz
    have hprod_fac := prod_one_sub_conj_mul_eq_prod_sub hR_out_gt z
    have hPe : P.eval z = α_P * (A_k.map fun a ↦ z - a).prod * blaschkeDenom A_m z := by
      conv_lhs => rw [hP_split.eq_prod_roots, hpart, Multiset.map_add, Multiset.prod_add]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
      rw [hprod_fac.2]; dsimp [α_P]; ring
    have hQe : Q_target.eval z = α_Q * blaschkeDenom A_k z * (A_m.map fun d ↦ z - d).prod := by
      have hQ1 : Q_target.eval z = (c_unit : ℂ)⁻¹ * P_prod.eval z := by
        rw [hP_prod_eq, Polynomial.eval_mul, Polynomial.eval_C,
          inv_mul_cancel_left₀ (Circle.coe_ne_zero c_unit)]
      rw [hQ1]
      conv_lhs => dsimp [P_prod]; rw [hpart, Multiset.map_add, Multiset.prod_add]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X]
      rw [hprod_fac.1]; dsimp [α_Q, blaschkeDenom]; ring
    constructor
    · rw [hPe]
      have hB := blaschkeProduct_mul_blaschkeDenom u_k hAk hz
      have hu : (u_k : ℂ) = α_P / α_Q := rfl
      calc
        α_P * (A_k.map fun a ↦ z - a).prod * blaschkeDenom A_m z =
          α_Q * blaschkeDenom A_m z * ((u_k : ℂ) * (A_k.map fun a ↦ z - a).prod) := by
            rw [hu]; field_simp [hα_Q_ne]
        _ = α_Q * blaschkeDenom A_m z *
            (Complex.blaschkeProduct u_k A_k z * blaschkeDenom A_k z) := by rw [hB]
        _ = H z * Complex.blaschkeProduct u_k A_k z := by dsimp [H]; ring
    · rw [hQe]
      have hB := blaschkeProduct_mul_blaschkeDenom 1 hAm hz
      rw [Circle.coe_one, one_mul] at hB
      calc
        α_Q * blaschkeDenom A_k z * (A_m.map fun d ↦ z - d).prod =
          α_Q * blaschkeDenom A_k z *
            (Complex.blaschkeProduct 1 A_m z * blaschkeDenom A_m z) := by rw [hB]
        _ = H z * Complex.blaschkeProduct 1 A_m z := by dsimp [H]; ring

private lemma q_eval_ne_zero {N : ℕ} (w : Fin N → Circle) {z : ℂ} (hz : ∀ i, z ≠ (w i : ℂ)) :
    (∏ j : Fin N, (Polynomial.X - Polynomial.C (w j : ℂ))).eval z ≠ 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    simpa [Polynomial.eval_sub] using sub_ne_zero.mpr (hz j)

private lemma p₀_div_q_eval {N : ℕ} (w : Fin N → Circle) (e : Fin N → ℝ)
    {z : ℂ} (hz : ∀ i, z ≠ (w i : ℂ)) :
    (∑ j : Fin N, Polynomial.C (e j : ℂ) *
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))).eval z /
      (∏ j : Fin N, (Polynomial.X - Polynomial.C (w j : ℂ))).eval z =
      ∑ j : Fin N, (e j : ℂ) / (z - (w j : ℂ)) := by
  simp only [Polynomial.eval_finsetSum, Finset.sum_div, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : (∏ l : Fin N, (z - (w l : ℂ))) =
      (z - (w j : ℂ)) * ∏ l ∈ Finset.univ.erase j, (z - (w l : ℂ)) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hq, mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun l _ ↦ sub_ne_zero.mpr (hz l))]

private lemma p₀_natDegree_and_coeff {N : ℕ} (w : Fin N → Circle)
    (e : Fin N → ℝ) {s : ℝ} (hs : s ≠ 0) (hsum : ∑ i, e i = s) :
    let p₀ := ∑ j : Fin N, Polynomial.C (e j : ℂ) *
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))
    p₀.natDegree = N - 1 ∧ p₀ ≠ 0 := by
  intro p₀
  have hprod_deg : ∀ j : Fin N,
      (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))).natDegree = N - 1 := by
    intro j
    rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j), Fintype.card_fin]
  have hp_le : p₀.natDegree ≤ N - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (hprod_deg j).le
  have hcoeff : p₀.coeff (N - 1) = (s : ℂ) := by
    rw [Polynomial.finsetSum_coeff]
    have hterm_coeff : ∀ j : Fin N,
        (Polynomial.C (e j : ℂ) *
          ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))).coeff (N - 1) =
          (e j : ℂ) := fun j ↦ by
      have hmon :
          (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
      rw [Polynomial.coeff_C_mul, ← hprod_deg j]
      exact (congrArg ((e j : ℂ) * ·) hmon.coeff_natDegree).trans (mul_one _)
    simp_rw [hterm_coeff, ← Complex.ofReal_sum, hsum]
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  exact ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hp_le (by rw [hcoeff]; exact hs_c),
    fun h ↦ by simp [h] at hcoeff; exact hs_c hcoeff.symm⟩

private lemma p₀_eval_prevertex_ne_zero {N : ℕ} (w : Fin N → Circle) (hw : Function.Injective w)
    (e : Fin N → ℝ) (he : ∀ i, e i ≠ 0) (i : Fin N) :
    (∑ j : Fin N, Polynomial.C (e j : ℂ) *
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))).eval (w i : ℂ) ≠ 0 := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  rw [Finset.sum_eq_single i]
  · refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (he i))
      (Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_)
    exact sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hl) (hw (Circle.coe_injective h.symm))
  · intro j _ hji
    have hz : (∏ l ∈ Finset.univ.erase j, ((w i : ℂ) - (w l : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (sub_self _)
    exact mul_eq_zero_of_right _ hz
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma conj_sum_div_sub_unitCircle {N : ℕ} (w : Fin N → Circle) (e : Fin N → ℝ)
    {z : ℂ} (hz : ‖z‖ = 1) (hzw : ∀ i, z ≠ (w i : ℂ)) :
    starRingEnd ℂ (∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ))) =
      -z ^ 2 * (∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ))) + z * (∑ i : Fin N, (e i : ℂ)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hz_inv : starRingEnd ℂ z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  have hw_inv : ∀ i, starRingEnd ℂ (w i : ℂ) = (w i : ℂ)⁻¹ :=
    fun i ↦ (Complex.inv_eq_conj (Circle.norm_coe (w i))).symm
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw0 : (w i : ℂ) ≠ 0 := Circle.coe_ne_zero (w i)
  have hsub : z - (w i : ℂ) ≠ 0 := sub_ne_zero.mpr (hzw i)
  have hsub' : (w i : ℂ) - z ≠ 0 := sub_ne_zero.mpr (hzw i).symm
  rw [map_div₀, Complex.conj_ofReal, map_sub, hz_inv, hw_inv i]
  field_simp [hz0, hw0, hsub, hsub']; ring

private lemma conj_q_eval_unitCircle {N : ℕ} (w : Fin N → Circle) {z : ℂ} (hz : ‖z‖ = 1) :
    let q := ∏ j : Fin N, (Polynomial.X - Polynomial.C (w j : ℂ))
    starRingEnd ℂ (q.eval z) =
      (-1 : ℂ) ^ N * (∏ j : Fin N, ((w j : ℂ)⁻¹)) * z⁻¹ ^ N * q.eval z := by
  intro q
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hz_inv : starRingEnd ℂ z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  have hw_inv : ∀ j, starRingEnd ℂ (w j : ℂ) = (w j : ℂ)⁻¹ :=
    fun j ↦ (Complex.inv_eq_conj (Circle.norm_coe (w j))).symm
  dsimp [q]; rw [Polynomial.eval_prod, map_prod]
  have hterm : ∀ j : Fin N,
      starRingEnd ℂ ((Polynomial.X - Polynomial.C (w j : ℂ)).eval z) =
        (-1 : ℂ) * (w j : ℂ)⁻¹ * z⁻¹ * (z - (w j : ℂ)) := fun j ↦ by
    have hw0 : (w j : ℂ) ≠ 0 := Circle.coe_ne_zero (w j)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub, hz_inv, hw_inv j]
    field_simp [hz0, hw0]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

private noncomputable def circleRecipUnit {N : ℕ} (w : Fin N → Circle) : Circle :=
  ⟨(-1 : ℂ) ^ (N + 1) * ∏ j : Fin N, (w j : ℂ)⁻¹,
    mem_sphere_zero_iff_norm.mpr (by simp [Circle.norm_coe])⟩

/-- **Chuaqui–Duren–Osgood (2012) Blaschke-quotient factorization (eq. (16))**:
Given injective prevertices `w : Fin N → Circle` and nonzero real turning exponents
`e : Fin N → ℝ` with `∑ i, e i = -2`, there exist finite Blaschke products `B_k` and `B_m` with
disjoint zero multisets `A_k`, `A_m` in the open unit disc (`A_k.card + A_m.card + 1 = N`),
`B_m 0 ≠ 0`, `B_m z - z * B_k z ≠ 0` away from `range w` in `closedBall 0 1`, and
`∑ i, e i / (z - w i) = 2 * B_k z / (B_m z - z * B_k z)` throughout `closedBall 0 1 \ range w`. -/
theorem exists_blaschkeQuotient_of_preSchwarzian_sum {N : ℕ} (w : Fin N → Circle)
    (hw : Function.Injective w) (e : Fin N → ℝ) (he : ∀ i, e i ≠ 0)
    (hsum : ∑ i, e i = -2) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧
      Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧
      A_k.card + A_m.card + 1 = N ∧
      Complex.blaschkeProduct u_m A_m 0 ≠ 0 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
        Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
        ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ)) =
          2 * Complex.blaschkeProduct u_k A_k z /
            (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z)) ∧
      (∀ i : Fin N,
        (w i : ℂ) * Complex.blaschkeProduct u_k A_k (w i : ℂ) =
          Complex.blaschkeProduct u_m A_m (w i : ℂ)) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
        z * (Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z) =
          (z * ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ))) /
            (2 + z * ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ)))) := by
  have hN : 1 ≤ N := by
    by_contra hlt
    have h0 : N = 0 := by omega
    subst h0; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum; norm_num at hsum
  let q : Polynomial ℂ := ∏ j : Fin N, (Polynomial.X - Polynomial.C (w j : ℂ))
  let p : Polynomial ℂ := ∑ j : Fin N, Polynomial.C (e j : ℂ) *
    ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))
  let Q : Polynomial ℂ := Polynomial.C 2 * q + Polynomial.X * p
  obtain ⟨hp_deg, hp_ne⟩ := p₀_natDegree_and_coeff w e (by norm_num) hsum
  have hcoprime : ∀ z : ℂ, ¬ (p.eval z = 0 ∧ Q.eval z = 0) := by
    rintro z ⟨hpz, hQz⟩
    have hqz : q.eval z = 0 := by
      have : Q.eval z = 2 * q.eval z + z * p.eval z := by simp [Q]
      rw [hQz, hpz, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left two_ne_zero
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hqz
    obtain ⟨i, _, hi⟩ := hqz
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi] at hpz
    exact p₀_eval_prevertex_ne_zero w hw e he i hpz
  let c_unit : Circle := circleRecipUnit w
  have hrec : ∀ z : ℂ, ‖z‖ = 1 →
      z ^ (N - 1) * starRingEnd ℂ (p.eval z) = (c_unit : ℂ) * Q.eval z := by
    intro z hz
    refine continuous_circle_eq_of_forall_ne w
      (lhs := fun y ↦ y ^ (N - 1) * starRingEnd ℂ (p.eval y))
      (rhs := fun y ↦ (c_unit : ℂ) * Q.eval y)
      ((continuous_pow (N - 1)).mul (Complex.continuous_conj.comp p.continuous))
      (continuous_const.mul Q.continuous) (fun y hy hyw ↦ ?_) hz
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    have hqne : q.eval y ≠ 0 := q_eval_ne_zero w hyw
    have hconj_frac := conj_sum_div_sub_unitCircle w e hy hyw
    rw [← p₀_div_q_eval w e hyw, show (∑ i : Fin N, (e i : ℂ)) = -2 by
      rw [← Complex.ofReal_sum, hsum]; norm_num] at hconj_frac
    have hQ_frac : Q.eval y / q.eval y = 2 + y * (p.eval y / q.eval y) := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hqne]
    have hconj_p : starRingEnd ℂ (p.eval y) = starRingEnd ℂ (q.eval y) *
        (-y * (Q.eval y / q.eval y)) := by
      calc
        starRingEnd ℂ (p.eval y) =
          starRingEnd ℂ (q.eval y) * starRingEnd ℂ (p.eval y / q.eval y) := by
            rw [← map_mul, mul_div_cancel₀ _ hqne]
        _ = starRingEnd ℂ (q.eval y) * (-y ^ 2 * (p.eval y / q.eval y) + y * (-2)) := by
            rw [hconj_frac]
        _ = starRingEnd ℂ (q.eval y) * (-y * (Q.eval y / q.eval y)) := by rw [hQ_frac]; ring
    rw [hconj_p, conj_q_eval_unitCircle w hy]
    have hpow_N : y ^ (N - 1) * y⁻¹ ^ N * (-y) = (-1 : ℂ) := by
      calc
        y ^ (N - 1) * y⁻¹ ^ N * (-y) = -(y ^ (N - 1 + 1) * (y ^ N)⁻¹) := by
          rw [inv_pow, pow_succ]; ring
        _ = -1 := by rw [Nat.sub_add_cancel hN, mul_inv_cancel₀ (pow_ne_zero N hy0)]
    have hc_val : (c_unit : ℂ) = (-1 : ℂ) ^ (N + 1) * ∏ j : Fin N, (w j : ℂ)⁻¹ := rfl
    rw [hc_val]
    calc
      y ^ (N - 1) * ((-1 : ℂ) ^ N * (∏ j : Fin N, (w j : ℂ)⁻¹) * y⁻¹ ^ N * q.eval y *
          (-y * (Q.eval y / q.eval y))) =
        ((-1 : ℂ) ^ N * (∏ j : Fin N, (w j : ℂ)⁻¹) * Q.eval y) *
          (y ^ (N - 1) * y⁻¹ ^ N * (-y)) := by field_simp [hqne]
      _ = (-1 : ℂ) ^ (N + 1) * (∏ j : Fin N, (w j : ℂ)⁻¹) * Q.eval y := by
          rw [hpow_N, pow_succ]; ring
  obtain ⟨u_k, u_m, A_k, A_m, H, hAk, hAm, hdisj, hcard, hH_ne, hPQ⟩ :=
    exists_blaschke_pair_of_reciprocal_polynomial hp_deg hp_ne hcoprime hrec
  have hden_all : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
      Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z ≠ 0 := by
    intro z hz hzw h0
    have hPQz := hPQ z hz
    have hrel : H z * (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z) =
        2 * q.eval z := by
      calc
        H z * (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z) =
          Q.eval z - z * p.eval z := by rw [hPQz.2, hPQz.1]; ring
        _ = 2 * q.eval z := by simp only [Q, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]; ring
    rw [h0, mul_zero] at hrel
    exact mul_ne_zero two_ne_zero (q_eval_ne_zero w hzw) hrel.symm
  refine ⟨u_k, u_m, A_k, A_m, hAk, hAm, hdisj, by omega, ?_, hden_all, ?_, ?_, ?_⟩
  · have hQ0 : Q.eval 0 ≠ 0 := fun hQ0 ↦
      q_eval_ne_zero w (fun i heq ↦ by
        have := Circle.norm_coe (w i); rw [← heq, norm_zero] at this; norm_num at this)
        (by simpa [Q] using hQ0)
    intro hm0; have h0 := (hPQ 0 (mem_closedBall_self zero_le_one)).2
    rw [hm0, mul_zero] at h0; exact hQ0 h0
  · intro z hz hzw
    have hPQz := hPQ z hz; have hHz := hH_ne z hz; have hq_ne : q.eval z ≠ 0 := q_eval_ne_zero w hzw
    have hden := hden_all z hz hzw
    have hq_eq : 2 * q.eval z =
        H z * (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z) := by
      calc
        2 * q.eval z = Q.eval z - z * p.eval z := by
          simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]; ring
        _ = H z * (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z) := by
          rw [hPQz.2, hPQz.1]; ring
    have hp_val : p.eval z = H z * Complex.blaschkeProduct u_k A_k z := hPQz.1
    rw [← p₀_div_q_eval w e hzw,
      show p.eval z / q.eval z = (2 * p.eval z) / (2 * q.eval z) by field_simp [hq_ne],
      hp_val, hq_eq]
    field_simp [hHz, hden]
  · intro i
    have hwi : (w i : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Circle.norm_coe]
    have hPQw := hPQ (w i : ℂ) hwi
    have hqw : q.eval (w i : ℂ) = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hQeq : Q.eval (w i : ℂ) = (w i : ℂ) * p.eval (w i : ℂ) := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        hqw, mul_zero, zero_add]
    have hp_val : p.eval (w i : ℂ) = H (w i : ℂ) * Complex.blaschkeProduct u_k A_k (w i : ℂ) :=
      hPQw.1
    have hmul : H (w i : ℂ) * ((w i : ℂ) * Complex.blaschkeProduct u_k A_k (w i : ℂ)) =
        H (w i : ℂ) * Complex.blaschkeProduct u_m A_m (w i : ℂ) := by
      calc
        H (w i : ℂ) * ((w i : ℂ) * Complex.blaschkeProduct u_k A_k (w i : ℂ)) =
          (w i : ℂ) * (H (w i : ℂ) * Complex.blaschkeProduct u_k A_k (w i : ℂ)) := by ring
        _ = Q.eval (w i : ℂ) := by rw [← hp_val, ← hQeq]
        _ = H (w i : ℂ) * Complex.blaschkeProduct u_m A_m (w i : ℂ) := hPQw.2
    exact mul_left_cancel₀ (hH_ne (w i : ℂ) hwi) hmul
  · intro z hz hzw
    have hzcl : z ∈ Metric.closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hPQz := hPQ z hzcl; have hHz := hH_ne z hzcl
    have hm_ne : Complex.blaschkeProduct u_m A_m z ≠ 0 := norm_ne_zero_iff.mp
      (by rw [Complex.norm_blaschkeProduct_eq_one u_m hAm hz]; exact one_ne_zero)
    have hq_ne : q.eval z ≠ 0 := q_eval_ne_zero w hzw
    have hdiv_eq : p.eval z / q.eval z = ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ)) :=
      p₀_div_q_eval w e hzw
    have h2sum : 2 + z * (p.eval z / q.eval z) = Q.eval z / q.eval z := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hq_ne]
    rw [← hdiv_eq, h2sum, hPQz.1, hPQz.2]
    field_simp [hHz, hq_ne, hm_ne]

/-- **Chuaqui–Duren–Osgood (2012) Blaschke-quotient factorization for exterior polygons (17)**:
Given injective prevertices `w : Fin N → Circle` and nonzero real turning exponents
`e : Fin N → ℝ` with `∑ i, e i = 2` and `∑ i, (e i : ℂ) / (w i : ℂ) = 0`, there exist finite
Blaschke products `B_k` and `B_m` with disjoint zero multisets `A_k`, `A_m`
(`A_k.card + A_m.card + 2 = N`), `B_m 0 ≠ 0`, `z ^ 2 * B_k z - B_m z ≠ 0` away from `range w`
in `closedBall 0 1`, and
`z * (-2 / z + ∑ i, e i / (z - w i)) = 2 * B_m z / (z ^ 2 * B_k z - B_m z)` away from
`{0} ∪ range w`. -/
theorem exists_blaschkeQuotient_of_exterior_preSchwarzian_sum {N : ℕ} (w : Fin N → Circle)
    (hw : Function.Injective w) (e : Fin N → ℝ) (he : ∀ i, e i ≠ 0)
    (hsum : ∑ i, e i = 2) (hres : ∑ i, (e i : ℂ) / (w i : ℂ) = 0) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧
      Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧
      A_k.card + A_m.card + 2 = N ∧
      Complex.blaschkeProduct u_m A_m 0 ≠ 0 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
        z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → (∀ i, z ≠ (w i : ℂ)) →
        z * (-2 / z + ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ))) =
          2 * Complex.blaschkeProduct u_m A_m z /
            (z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z)) ∧
      (∀ i : Fin N,
        (w i : ℂ) ^ 2 * Complex.blaschkeProduct u_k A_k (w i : ℂ) =
          Complex.blaschkeProduct u_m A_m (w i : ℂ)) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
        z ^ 2 * (Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z) =
          (2 + z * (-2 / z + ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ)))) /
            (z * (-2 / z + ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ))))) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum; norm_num at hsum
    · let i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      rw [Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (Subsingleton.elim j i0) hj)
        (fun h ↦ absurd (Finset.mem_univ i0) h)] at hres
      exact he i0
        (Complex.ofReal_eq_zero.mp ((div_eq_zero_iff.mp hres).resolve_right (Circle.coe_ne_zero _)))
  let q : Polynomial ℂ := ∏ j : Fin N, (Polynomial.X - Polynomial.C (w j : ℂ))
  let p₀ : Polynomial ℂ := ∑ j : Fin N, Polynomial.C (e j : ℂ) *
    ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (w l : ℂ))
  obtain ⟨hp₀_deg, hp₀_ne⟩ := p₀_natDegree_and_coeff w e (by norm_num) hsum
  have hp₀_zero : p₀.eval 0 = 0 := by
    have hall0 : ∀ j : Fin N, (0 : ℂ) ≠ (w j : ℂ) := fun j heq ↦ by
      have := Circle.norm_coe (w j); rw [← heq, norm_zero] at this; norm_num at this
    have hdiv := p₀_div_q_eval w e hall0
    have hrhs : (∑ j : Fin N, (e j : ℂ) / (0 - (w j : ℂ))) = 0 := by
      simp_rw [zero_sub, div_neg, Finset.sum_neg_distrib, hres, neg_zero]
    rw [hrhs, div_eq_zero_iff] at hdiv
    exact hdiv.resolve_right (q_eval_ne_zero w hall0)
  let p₁ : Polynomial ℂ := p₀ /ₘ Polynomial.X
  have hp₀_eq : p₀ = Polynomial.X * p₁ := by
    have hx : Polynomial.X - Polynomial.C (0 : ℂ) = Polynomial.X := by simp
    have hmul := (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hp₀_zero).symm
    rwa [hx] at hmul
  have hp₁_ne : p₁ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hp₀_eq; exact hp₀_ne hp₀_eq
  have hp₁_deg : p₁.natDegree = N - 2 := by
    have := Polynomial.natDegree_X_mul hp₁_ne; rw [← hp₀_eq, hp₀_deg] at this; omega
  let Q_target : Polynomial ℂ := Polynomial.X ^ 2 * p₁ - Polynomial.C 2 * q
  have hcoprime : ∀ z : ℂ, ¬ (p₁.eval z = 0 ∧ Q_target.eval z = 0) := by
    rintro z ⟨hp₁z, hQz⟩
    have hqz : q.eval z = 0 := by
      have : Q_target.eval z = z ^ 2 * p₁.eval z - 2 * q.eval z := by simp [Q_target]
      rw [hQz, hp₁z, mul_zero, zero_sub] at this
      exact (mul_eq_zero.mp (neg_eq_zero.mp this.symm)).resolve_left two_ne_zero
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hqz
    obtain ⟨i, _, hi⟩ := hqz
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    have hp₀z : p₀.eval (w i : ℂ) = 0 := by
      rw [hp₀_eq, Polynomial.eval_mul, Polynomial.eval_X, ← hi, hp₁z, mul_zero]
    exact p₀_eval_prevertex_ne_zero w hw e he i hp₀z
  let c_unit : Circle := circleRecipUnit w
  have hrec : ∀ z : ℂ, ‖z‖ = 1 →
      z ^ (N - 2) * starRingEnd ℂ (p₁.eval z) = (c_unit : ℂ) * Q_target.eval z := by
    intro z hz
    refine continuous_circle_eq_of_forall_ne w
      (lhs := fun y ↦ y ^ (N - 2) * starRingEnd ℂ (p₁.eval y))
      (rhs := fun y ↦ (c_unit : ℂ) * Q_target.eval y)
      ((continuous_pow (N - 2)).mul (Complex.continuous_conj.comp p₁.continuous))
      (continuous_const.mul Q_target.continuous) (fun y hy hyw ↦ ?_) hz
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    have hqne : q.eval y ≠ 0 := q_eval_ne_zero w hyw
    have hconj_frac := conj_sum_div_sub_unitCircle w e hy hyw
    rw [← p₀_div_q_eval w e hyw, show (∑ i : Fin N, (e i : ℂ)) = 2 by
      rw [← Complex.ofReal_sum, hsum]; norm_num] at hconj_frac
    have hy_conj : starRingEnd ℂ y = y⁻¹ := (Complex.inv_eq_conj hy).symm
    have hp₀_eval : p₀.eval y = y * p₁.eval y := by
      rw [hp₀_eq, Polynomial.eval_mul, Polynomial.eval_X]
    have hQ_frac : Q_target.eval y / q.eval y = y ^ 2 * (p₁.eval y / q.eval y) - 2 := by
      simp only [Q_target, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hqne]
    have hconj_p₀_div : starRingEnd ℂ (p₀.eval y / q.eval y) =
        -y * (Q_target.eval y / q.eval y) := by rw [hconj_frac, hp₀_eval, hQ_frac]; ring
    have hconj_p₁ : starRingEnd ℂ (p₁.eval y) =
        starRingEnd ℂ (q.eval y) * (-y ^ 2 * (Q_target.eval y / q.eval y)) := by
      calc
        starRingEnd ℂ (p₁.eval y) =
          starRingEnd ℂ (q.eval y) * (y * starRingEnd ℂ (p₀.eval y / q.eval y)) := by
            rw [hp₀_eval, map_div₀, map_mul, hy_conj]
            field_simp [hy0, (map_ne_zero _).mpr hqne]
        _ = starRingEnd ℂ (q.eval y) * (-y ^ 2 * (Q_target.eval y / q.eval y)) := by
            rw [hconj_p₀_div]; ring
    rw [hconj_p₁, conj_q_eval_unitCircle w hy]
    have hpow_N : y ^ (N - 2) * y⁻¹ ^ N * (-y ^ 2) = (-1 : ℂ) := by
      calc
        y ^ (N - 2) * y⁻¹ ^ N * (-y ^ 2) = -(y ^ (N - 2 + 2) * (y ^ N)⁻¹) := by
          rw [inv_pow, pow_add]; ring
        _ = -1 := by rw [Nat.sub_add_cancel hN2, mul_inv_cancel₀ (pow_ne_zero N hy0)]
    have hc_val : (c_unit : ℂ) = (-1 : ℂ) ^ (N + 1) * ∏ j : Fin N, (w j : ℂ)⁻¹ := rfl
    rw [hc_val]
    calc
      y ^ (N - 2) * ((-1 : ℂ) ^ N * (∏ j : Fin N, (w j : ℂ)⁻¹) * y⁻¹ ^ N * q.eval y *
          (-y ^ 2 * (Q_target.eval y / q.eval y))) =
        ((-1 : ℂ) ^ N * (∏ j : Fin N, (w j : ℂ)⁻¹) * Q_target.eval y) *
          (y ^ (N - 2) * y⁻¹ ^ N * (-y ^ 2)) := by field_simp [hqne]
      _ = (-1 : ℂ) ^ (N + 1) * (∏ j : Fin N, (w j : ℂ)⁻¹) * Q_target.eval y := by
          rw [hpow_N, pow_succ]; ring
  obtain ⟨u_k, u_m, A_k, A_m, H, hAk, hAm, hdisj, hcard, hH_ne, hPQ⟩ :=
    exists_blaschke_pair_of_reciprocal_polynomial hp₁_deg hp₁_ne hcoprime hrec
  have hden_all : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
      z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z ≠ 0 := by
    intro z hz hzw h0
    have hPQz := hPQ z hz
    have hrel :
        H z * (z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z) =
          2 * q.eval z := by
      calc
        H z * (z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z) =
          z ^ 2 * p₁.eval z - Q_target.eval z := by rw [hPQz.1, hPQz.2]; ring
        _ = 2 * q.eval z := by simp only [Q_target, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring
    rw [h0, mul_zero] at hrel
    exact mul_ne_zero two_ne_zero (q_eval_ne_zero w hzw) hrel.symm
  refine ⟨u_k, u_m, A_k, A_m, hAk, hAm, hdisj, by omega, ?_, hden_all, ?_, ?_, ?_⟩
  · have hQ0 : Q_target.eval 0 ≠ 0 := fun hQ0 ↦
      q_eval_ne_zero w (fun i heq ↦ by
        have := Circle.norm_coe (w i); rw [← heq, norm_zero] at this; norm_num at this)
        (by simpa [Q_target] using hQ0)
    intro hm0; have h0 := (hPQ 0 (mem_closedBall_self zero_le_one)).2
    rw [hm0, mul_zero] at h0; exact hQ0 h0
  · intro z hz hz0 hzw
    have hPQz := hPQ z hz; have hHz := hH_ne z hz; have hq_ne : q.eval z ≠ 0 := q_eval_ne_zero w hzw
    have hden := hden_all z hz hzw
    have hp₀_eval : p₀.eval z = z * p₁.eval z := by
      rw [hp₀_eq, Polynomial.eval_mul, Polynomial.eval_X]
    have hlhs : z * (-2 / z + p₀.eval z / q.eval z) = Q_target.eval z / q.eval z := by
      simp only [Q_target, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, hp₀_eval]
      field_simp [hz0, hq_ne]; ring
    have hq_eq : 2 * q.eval z =
        H z * (z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z) := by
      calc
        2 * q.eval z = z ^ 2 * p₁.eval z - Q_target.eval z := by
          simp only [Q_target, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]; ring
        _ = H z * (z ^ 2 * Complex.blaschkeProduct u_k A_k z -
            Complex.blaschkeProduct u_m A_m z) := by rw [hPQz.1, hPQz.2]; ring
    have hQ_val : Q_target.eval z = H z * Complex.blaschkeProduct u_m A_m z := hPQz.2
    rw [← p₀_div_q_eval w e hzw, hlhs,
      show Q_target.eval z / q.eval z = (2 * Q_target.eval z) / (2 * q.eval z) by
        field_simp [hq_ne], hQ_val, hq_eq]
    field_simp [hHz, hden]
  · intro i
    have hwi : (w i : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Circle.norm_coe]
    have hPQw := hPQ (w i : ℂ) hwi
    have hqw : q.eval (w i : ℂ) = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hQeq : Q_target.eval (w i : ℂ) = (w i : ℂ) ^ 2 * p₁.eval (w i : ℂ) := by
      simp only [Q_target, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, hqw, mul_zero, sub_zero]
    have hp_val : p₁.eval (w i : ℂ) = H (w i : ℂ) * Complex.blaschkeProduct u_k A_k (w i : ℂ) :=
      hPQw.1
    have hmul : H (w i : ℂ) * ((w i : ℂ) ^ 2 * Complex.blaschkeProduct u_k A_k (w i : ℂ)) =
        H (w i : ℂ) * Complex.blaschkeProduct u_m A_m (w i : ℂ) := by
      calc
        H (w i : ℂ) * ((w i : ℂ) ^ 2 * Complex.blaschkeProduct u_k A_k (w i : ℂ)) =
          (w i : ℂ) ^ 2 * (H (w i : ℂ) * Complex.blaschkeProduct u_k A_k (w i : ℂ)) := by ring
        _ = Q_target.eval (w i : ℂ) := by rw [← hp_val, ← hQeq]
        _ = H (w i : ℂ) * Complex.blaschkeProduct u_m A_m (w i : ℂ) := hPQw.2
    exact mul_left_cancel₀ (hH_ne (w i : ℂ) hwi) hmul
  · intro z hz hzw
    have hz0 : z ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact one_ne_zero)
    have hzcl : z ∈ Metric.closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hPQz := hPQ z hzcl; have hHz := hH_ne z hzcl
    have hm_ne : Complex.blaschkeProduct u_m A_m z ≠ 0 := norm_ne_zero_iff.mp
      (by rw [Complex.norm_blaschkeProduct_eq_one u_m hAm hz]; exact one_ne_zero)
    have hq_ne : q.eval z ≠ 0 := q_eval_ne_zero w hzw
    have hdiv_eq : p₀.eval z / q.eval z = ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ)) :=
      p₀_div_q_eval w e hzw
    have hp₀_eval : p₀.eval z = z * p₁.eval z := by
      rw [hp₀_eq, Polynomial.eval_mul, Polynomial.eval_X]
    have hnum : 2 + z * (-2 / z + p₀.eval z / q.eval z) = z ^ 2 * p₁.eval z / q.eval z := by
      rw [hp₀_eval]; field_simp [hz0, hq_ne]; ring
    have hden : z * (-2 / z + p₀.eval z / q.eval z) = Q_target.eval z / q.eval z := by
      simp only [Q_target, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, hp₀_eval]
      field_simp [hz0, hq_ne]; ring
    rw [← hdiv_eq, hnum, hden, hPQz.1, hPQz.2]
    field_simp [hHz, hq_ne, hm_ne]

end PolynomialBlaschke

end Papers.arxiv_2510_20065
