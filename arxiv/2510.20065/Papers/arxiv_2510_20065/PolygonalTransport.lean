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
public import Papers.arxiv_2510_20065.Basic
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.JordanPolygon
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.MultipleEnds.PolygonalDomain

import Mathlib.Data.Fintype.EquivFin
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Disc.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Disc.Infinity

/-!
# Disc Schwarz–Christoffel Pre-Schwarzian Transport for Polygonal Domains

This module proves unit-disc Möbius invariance of the Schwarz–Christoffel pre-Schwarzian sum under
the closing condition `∑ i, e i = -2` and transports `TauCeti`'s Schwarz–Christoffel theorems
from a model map to **arbitrary** conformal bijections `f : ball 0 1 → U` for:

1. bounded polygonal Jordan domains (`exists_polygonal_preSchwarzian_boundedPolygon`),
2. unbounded polygonal Jordan domains with a sector at infinity
   (`exists_polygonal_preSchwarzian_unboundedPolygon`), and
3. unbounded simply connected polygonal domains with finitely many polygonal ends
   (`exists_polygonal_preSchwarzian_polygonalEnds`).

It also provides `filter_nonzero_exponents`, allowing flat vertices (`e i = 0`, straight-angle
subdivisions) to be dropped before applying the Blaschke-quotient and vertex-count theorems.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Bornology Complex Filter Function Metric Set Topology
open scoped ComplexConjugate OnePoint Real

section PreSchwarzianTransport

/-- Removing zero exponents (`e i = 0`) from an injective family `w : ι → Circle` preserves
injectivity, sums, reciprocal sums, and partial-fraction sums, while reindexing over `Fin M`
with all remaining exponents nonzero and preserving strict-sign cardinalities. -/
theorem filter_nonzero_exponents {ι : Type*} [Fintype ι] (w : ι → Circle)
    (hw : Injective w) (e : ι → ℝ) :
    ∃ (M : ℕ) (w' : Fin M → Circle) (e' : Fin M → ℝ),
      Injective w' ∧
      (∀ j, e' j ≠ 0) ∧
      (∑ j, e' j = ∑ i, e i) ∧
      (∑ j, (e' j : ℂ) / (w' j : ℂ) = ∑ i, (e i : ℂ) / (w i : ℂ)) ∧
      (∀ z : ℂ, ∑ j, (e' j : ℂ) / (z - (w' j : ℂ)) = ∑ i, (e i : ℂ) / (z - (w i : ℂ))) ∧
      (∀ z : ℂ, (∀ i, z ≠ (w i : ℂ)) → ∀ j, z ≠ (w' j : ℂ)) ∧
      (Finset.univ.filter fun j : Fin M ↦ e' j < 0).card =
        (Finset.univ.filter fun i : ι ↦ e i < 0).card ∧
      (Finset.univ.filter fun j : Fin M ↦ 0 < e' j).card =
        (Finset.univ.filter fun i : ι ↦ 0 < e i).card := by
  classical
  let P : ι → Prop := fun i ↦ e i ≠ 0
  let S : Type _ := {i : ι // P i}
  let M : ℕ := Fintype.card S
  let eqv : Fin M ≃ S := (Fintype.equivFin S).symm
  let w' : Fin M → Circle := fun j ↦ w (eqv j).1
  let e' : Fin M → ℝ := fun j ↦ e (eqv j).1
  have hw' : Injective w' := fun j₁ j₂ h ↦ eqv.injective (Subtype.ext (hw h))
  have he' : ∀ j, e' j ≠ 0 := fun j ↦ (eqv j).2
  have hsum_sub_c : ∀ (G : ι → ℂ),
      (∑ j : Fin M, G (eqv j).1) = ∑ i : ι, if P i then G i else 0 := fun G ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ (eqv j).1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv j).2⟩)
      (fun j₁ _ j₂ _ h ↦ eqv.injective (Subtype.ext h))
      (fun i hi ↦ ⟨eqv.symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  have hsum_real : ∑ j : Fin M, e' j = ∑ i : ι, e i := by
    have h1 : (∑ j : Fin M, e' j) = ∑ i ∈ Finset.univ.filter P, e i :=
      Finset.sum_bij (fun j _ ↦ (eqv j).1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv j).2⟩)
        (fun j₁ _ j₂ _ h ↦ eqv.injective (Subtype.ext h))
        (fun i hi ↦ ⟨eqv.symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : P i
    · exact ite_eq_left hi
    · have hi0 : e i = 0 := not_not.mp hi
      rw [ite_eq_right hi, hi0]
  have hrec : ∑ j, (e' j : ℂ) / (w' j : ℂ) = ∑ i, (e i : ℂ) / (w i : ℂ) := by
    refine (hsum_sub_c (fun i ↦ (e i : ℂ) / (w i : ℂ))).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hi : P i
    · exact ite_eq_left hi
    · have hi0 : e i = 0 := not_not.mp hi
      rw [ite_eq_right hi, hi0, Complex.ofReal_zero, zero_div]
  have hpf : ∀ z : ℂ, ∑ j, (e' j : ℂ) / (z - (w' j : ℂ)) =
      ∑ i, (e i : ℂ) / (z - (w i : ℂ)) := fun z ↦ by
    refine (hsum_sub_c (fun i ↦ (e i : ℂ) / (z - (w i : ℂ)))).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hi : P i
    · exact ite_eq_left hi
    · have hi0 : e i = 0 := not_not.mp hi
      rw [ite_eq_right hi, hi0, Complex.ofReal_zero, zero_div]
  have hcard_neg : (Finset.univ.filter fun j : Fin M ↦ e' j < 0).card =
      (Finset.univ.filter fun i : ι ↦ e i < 0).card := by
    refine Finset.card_bij (fun j _ ↦ (eqv j).1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun j₁ _ j₂ _ h ↦ eqv.injective (Subtype.ext h))
      (fun i hi ↦ ?_)
    have hneg : e i < 0 := (Finset.mem_filter.mp hi).2
    let s : S := ⟨i, hneg.ne⟩
    exact ⟨eqv.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e', s] using hneg⟩,
      by simp [s]⟩
  have hcard_pos : (Finset.univ.filter fun j : Fin M ↦ 0 < e' j).card =
      (Finset.univ.filter fun i : ι ↦ 0 < e i).card := by
    refine Finset.card_bij (fun j _ ↦ (eqv j).1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun j₁ _ j₂ _ h ↦ eqv.injective (Subtype.ext h))
      (fun i hi ↦ ?_)
    have hpos : 0 < e i := (Finset.mem_filter.mp hi).2
    let s : S := ⟨i, hpos.ne'⟩
    exact ⟨eqv.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e', s] using hpos⟩,
      by simp [s]⟩
  exact ⟨M, w', e', hw', he', hsum_real, hrec, hpf, fun z hz j ↦ hz (eqv j).1,
    hcard_neg, hcard_pos⟩

private lemma one_sub_conj_mul_self_ne_zero (a : Complex.UnitDisc) :
    1 - conj (a : ℂ) * (a : ℂ) ≠ 0 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  intro h0
  have ha2 : ‖(a : ℂ)‖ ^ 2 < 1 := by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)]
  have h1 : (1 : ℝ) - ‖(a : ℂ)‖ ^ 2 = 0 := by exact_mod_cast h0
  linarith

private noncomputable def discAutoCircle (u : Circle) (a : Complex.UnitDisc) (y : Circle) :
    Circle :=
  ⟨(((y : ℂ) * ((u⁻¹ : Circle) : ℂ) + (a : ℂ)) /
      (1 + conj (a : ℂ) * ((y : ℂ) * ((u⁻¹ : Circle) : ℂ)))), by
    refine mem_sphere_zero_iff_norm.mpr ?_
    let x := (y : ℂ) * ((u⁻¹ : Circle) : ℂ)
    have hy : ‖x‖ = 1 := by simp [x, Circle.norm_coe]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    have hx_conj : conj x = x⁻¹ := (Complex.inv_eq_conj hy).symm
    have hden_eq : 1 + conj (a : ℂ) * x = x * conj (x + (a : ℂ)) := by
      rw [map_add, hx_conj, mul_add, mul_inv_cancel₀ hx_ne, mul_comm]
    have hxa_ne : x + (a : ℂ) ≠ 0 := fun h0 ↦ by
      have hn : ‖x‖ = ‖-(a : ℂ)‖ := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rw [hy, norm_neg] at hn
      exact a.norm_lt_one.ne hn.symm
    change ‖(x + (a : ℂ)) / (1 + conj (a : ℂ) * x)‖ = 1
    rw [hden_eq, norm_div, norm_mul, hy, one_mul, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hxa_ne)]⟩

private lemma discAuto_forward_on_circle (u : Circle) (a : Complex.UnitDisc) (y : Circle) :
    let w := discAutoCircle u a y
    1 - conj (a : ℂ) * (w : ℂ) ≠ 0 ∧
      (u : ℂ) * (((w : ℂ) - (a : ℂ)) / (1 - conj (a : ℂ) * (w : ℂ))) = (y : ℂ) := by
  intro w
  let x := (y : ℂ) * ((u⁻¹ : Circle) : ℂ)
  have hx_norm : ‖x‖ = 1 := by simp [x, Circle.norm_coe]
  have h1_add : 1 + conj (a : ℂ) * x ≠ 0 := fun h0 ↦ by
    have hn : ‖conj (a : ℂ) * x‖ = ‖(-1 : ℂ)‖ :=
      congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_mul, Complex.norm_conj, hx_norm, mul_one, norm_neg, norm_one] at hn
    exact a.norm_lt_one.ne hn
  have hnorm_a := one_sub_conj_mul_self_ne_zero a
  have hw_val : (w : ℂ) = (x + (a : ℂ)) / (1 + conj (a : ℂ) * x) := rfl
  have hden : 1 - conj (a : ℂ) * (w : ℂ) =
      (1 - conj (a : ℂ) * (a : ℂ)) / (1 + conj (a : ℂ) * x) := by
    rw [hw_val]; field_simp [h1_add]; ring
  have hden_ne : 1 - conj (a : ℂ) * (w : ℂ) ≠ 0 := by
    rw [hden]; exact div_ne_zero hnorm_a h1_add
  refine ⟨hden_ne, ?_⟩
  have hnum : (w : ℂ) - (a : ℂ) = x * (1 - conj (a : ℂ) * (a : ℂ)) / (1 + conj (a : ℂ) * x) := by
    rw [hw_val, div_sub' h1_add]; congr 1; ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1_add, mul_div_cancel_right₀ _ hnorm_a]
  have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  change (u : ℂ) * ((y : ℂ) * ((u⁻¹ : Circle) : ℂ)) = (y : ℂ)
  rw [Circle.coe_inv]
  field_simp [hu0]

/-- **Unit-disc Möbius invariance of Schwarz–Christoffel pre-Schwarzians**:
If `F₀ : ball 0 1 → U` is a conformal bijection whose pre-Schwarzian has the form
`preSchwarzian F₀ ζ = ∑ i, e i / (ζ - w₀ i)` with distinct `w₀ : ι → Circle` and `∑ i, e i = -2`,
then *every* conformal bijection `f : ball 0 1 → U` also satisfies
`preSchwarzian f ζ = ∑ i, e i / (ζ - w i)` for distinct unit-circle prevertices `w : ι → Circle`. -/
theorem transport_polygonal_preSchwarzian_of_bijOn {ι : Type*} [Fintype ι] {U : Set ℂ}
    (hUo : IsOpen U) {F₀ : ℂ → ℂ} (hF₀d : DifferentiableOn ℂ F₀ (Metric.ball 0 1))
    (hF₀bij : BijOn F₀ (Metric.ball 0 1) U)
    {w₀ : ι → Circle} (hw₀ : Injective w₀) {e : ι → ℝ} (hsum : ∑ i, e i = -2)
    (hF₀pre : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      preSchwarzian F₀ ζ = ∑ i, (e i : ℂ) / (ζ - (w₀ i : ℂ)))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfbij : BijOn f (Metric.ball 0 1) U) :
    ∃ w : ι → Circle, Injective w ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian f ζ = ∑ i, (e i : ℂ) / (ζ - (w i : ℂ)) := by
  have hfinv_d : DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1)) U :=
    (DifferentiableOn.invFunOn hfd isOpen_ball hfbij.injOn).mono hfbij.surjOn
  have hF₀inv_d : DifferentiableOn ℂ (Function.invFunOn F₀ (Metric.ball 0 1)) U :=
    (DifferentiableOn.invFunOn hF₀d isOpen_ball hF₀bij.injOn).mono hF₀bij.surjOn
  have hfinv_bij : BijOn (Function.invFunOn f (Metric.ball 0 1)) U (Metric.ball 0 1) :=
    hfbij.symm ⟨hfbij.surjOn.rightInvOn_invFunOn, hfbij.injOn.leftInvOn_invFunOn⟩
  have hF₀inv_bij : BijOn (Function.invFunOn F₀ (Metric.ball 0 1)) U (Metric.ball 0 1) :=
    hF₀bij.symm ⟨hF₀bij.surjOn.rightInvOn_invFunOn, hF₀bij.injOn.leftInvOn_invFunOn⟩
  obtain ⟨u, a, hrel_U⟩ := TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp hUo
    hfinv_d hF₀inv_d hfinv_bij.injOn hF₀inv_bij.injOn hfinv_bij.image_eq hF₀inv_bij.image_eq
  let σ : ℂ → ℂ := fun ζ ↦ (u : ℂ) * ((ζ - (a : ℂ)) / (1 - conj (a : ℂ) * ζ))
  have hf_eq : EqOn f (F₀ ∘ σ) (Metric.ball 0 1) := fun ζ hζ ↦ by
    have h1 := hrel_U (hfbij.mapsTo hζ)
    dsimp only at h1
    rw [hfbij.injOn.leftInvOn_invFunOn hζ] at h1
    have h2 := congrArg F₀ h1
    rwa [hF₀bij.surjOn.rightInvOn_invFunOn (hfbij.mapsTo hζ)] at h2
  let w : ι → Circle := fun i ↦ discAutoCircle u a (w₀ i)
  have hw_prop : ∀ i, 1 - conj (a : ℂ) * (w i : ℂ) ≠ 0 ∧ σ (w i : ℂ) = (w₀ i : ℂ) :=
    fun i ↦ discAuto_forward_on_circle u a (w₀ i)
  have hw_inj : Injective w := fun i j hij ↦
    hw₀ (Circle.coe_injective (by rw [← (hw_prop i).2, ← (hw_prop j).2, hij]))
  refine ⟨w, hw_inj, fun ζ hζ ↦ ?_⟩
  have hden_ζ : 1 - conj (a : ℂ) * ζ ≠ 0 := fun h0 ↦ by
    have hn : ‖conj (a : ℂ) * ζ‖ = 1 := by
      have := congrArg norm (sub_eq_zero.mp h0); simpa using this.symm
    rw [norm_mul, Complex.norm_conj] at hn
    nlinarith [a.norm_lt_one, mem_ball_zero_iff.mp hζ, norm_nonneg ζ]
  have hnorm_a := one_sub_conj_mul_self_ne_zero a
  have hσ_maps : σ ζ ∈ Metric.ball (0 : ℂ) 1 := by
    dsimp [σ]
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one a.norm_lt_one hζ)
  have hσ_an : AnalyticAt ℂ σ ζ :=
    analyticAt_const.mul ((by fun_prop : AnalyticAt ℂ (fun x ↦ x - (a : ℂ)) ζ).div
      (by fun_prop) hden_ζ)
  have hF₀_an : AnalyticAt ℂ F₀ (σ ζ) := hF₀d.analyticOnNhd isOpen_ball _ hσ_maps
  have hdF₀_ne : deriv F₀ (σ ζ) ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hF₀d isOpen_ball hF₀bij.injOn hσ_maps
  have hdσ_at : ∀ ξ : ℂ, 1 - conj (a : ℂ) * ξ ≠ 0 →
      HasDerivAt σ ((u : ℂ) * ((1 - conj (a : ℂ) * (a : ℂ)) / (1 - conj (a : ℂ) * ξ) ^ 2)) ξ :=
    fun ξ hξ ↦ (TauCeti.hasDerivAt_unitDiscMoebiusFormula (a : ℂ) ξ hξ).const_mul (u : ℂ)
  have hlog_σ : logDeriv (deriv σ) ζ = 2 * conj (a : ℂ) / (1 - conj (a : ℂ) * ζ) := by
    have hev : deriv σ =ᶠ[𝓝 ζ] fun ξ ↦
        ((u : ℂ) * (1 - conj (a : ℂ) * (a : ℂ))) * ((1 - conj (a : ℂ) * ξ) ^ 2)⁻¹ := by
      filter_upwards [(isOpen_ne.preimage (by fun_prop :
        Continuous fun ξ ↦ 1 - conj (a : ℂ) * ξ)).mem_nhds hden_ζ] with ξ hξ
      have hdξ := (hdσ_at ξ hξ).deriv
      change deriv σ ξ = ((u : ℂ) * (1 - conj (a : ℂ) * (a : ℂ))) *
        ((1 - conj (a : ℂ) * ξ) ^ 2)⁻¹
      rw [hdξ, div_eq_mul_inv, mul_assoc]
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_const_mul ζ _ (mul_ne_zero (Circle.coe_ne_zero u) hnorm_a)]
    have hd_inv : HasDerivAt (fun ξ : ℂ ↦ ((1 - conj (a : ℂ) * ξ) ^ 2)⁻¹)
        (-(2 * (1 - conj (a : ℂ) * ζ) ^ 1 * (-conj (a : ℂ))) /
          ((1 - conj (a : ℂ) * ζ) ^ 2) ^ 2) ζ := by
      have h1 : HasDerivAt (fun ξ : ℂ ↦ 1 - conj (a : ℂ) * ξ) (-conj (a : ℂ)) ζ := by
        simpa using ((hasDerivAt_id ζ).const_mul (conj (a : ℂ))).const_sub 1
      exact (h1.pow 2).inv (pow_ne_zero 2 hden_ζ)
    rw [logDeriv_apply, hd_inv.deriv]
    field_simp [hden_ζ]
  have hf_pre_eq : preSchwarzian f ζ = logDeriv (deriv (F₀ ∘ σ)) ζ := by
    have hev : f =ᶠ[𝓝 ζ] (F₀ ∘ σ) := eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) hf_eq
    rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv.deriv_eq,
      hev.deriv_eq, logDeriv_apply]
  have hF₀_pre_eq : logDeriv (deriv F₀) (σ ζ) = preSchwarzian F₀ (σ ζ) := by
    rw [logDeriv_apply, preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hf_pre_eq, TauCeti.logDeriv_deriv_comp hF₀_an hσ_an hdF₀_ne, hF₀_pre_eq,
    hF₀pre (σ ζ) hσ_maps, (hdσ_at ζ hden_ζ).deriv, hlog_σ, Finset.sum_mul]
  have hterm : ∀ i : ι,
      (e i : ℂ) / (σ ζ - (w₀ i : ℂ)) *
          ((u : ℂ) * ((1 - conj (a : ℂ) * (a : ℂ)) / (1 - conj (a : ℂ) * ζ) ^ 2)) =
        (e i : ℂ) / (ζ - (w i : ℂ)) +
          (e i : ℂ) * (conj (a : ℂ) / (1 - conj (a : ℂ) * ζ)) := fun i ↦ by
    obtain ⟨hden_wi, hσ_wi⟩ := hw_prop i
    have hζ_ne_wi : ζ - (w i : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have hn : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      rw [heq, Circle.norm_coe] at hn; exact lt_irrefl 1 hn
    have hdiff : σ ζ - (w₀ i : ℂ) =
        (u : ℂ) * ((1 - conj (a : ℂ) * (a : ℂ)) * (ζ - (w i : ℂ)) /
          ((1 - conj (a : ℂ) * ζ) * (1 - conj (a : ℂ) * (w i : ℂ)))) := by
      rw [← hσ_wi]; dsimp [σ]
      rw [← mul_sub, TauCeti.unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula (a : ℂ)
        hden_ζ hden_wi]
    rw [hdiff]
    have hu_ne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
    field_simp [hu_ne, hnorm_a, hden_ζ, hden_wi, hζ_ne_wi]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum]
  push_cast; ring

private lemma preSchwarzian_affine_discPrimitive {Λ : Type*} [Fintype Λ]
    (w₀ : Λ → Circle) (e₀ : Λ → ℝ) {A B : ℂ} (hA : A ≠ 0) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    preSchwarzian (fun ξ ↦ A * TauCeti.schwarzChristoffelDiscPrimitive w₀ e₀ ξ + B) ζ =
      ∑ l, (e₀ l : ℂ) / (ζ - (w₀ l : ℂ)) := by
  have hderiv_ev :
      deriv (fun ξ ↦ A * TauCeti.schwarzChristoffelDiscPrimitive w₀ e₀ ξ + B) =ᶠ[𝓝 ζ]
        fun ξ ↦ A * deriv (TauCeti.schwarzChristoffelDiscPrimitive w₀ e₀) ξ := by
    filter_upwards [isOpen_ball.mem_nhds hζ] with ξ hξ
    rw [(((TauCeti.hasDerivAt_schwarzChristoffelDiscPrimitive w₀ e₀ hξ).const_mul
      A).add_const B).deriv, TauCeti.deriv_schwarzChristoffelDiscPrimitive w₀ e₀ hξ]
  rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one, ← logDeriv_apply,
    (logDeriv_congr_nhds hderiv_ev).eq_of_nhds, logDeriv_const_mul ζ A hA,
    TauCeti.logDeriv_deriv_schwarzChristoffelDiscPrimitive w₀ e₀ hζ]

/-- Helper constructing the model disc Schwarz–Christoffel bijection and pre-Schwarzian from an
upper-half-plane Schwarz–Christoffel bijection when `∑ l, e_all l = -2`. -/
private lemma disc_model_of_uhp_sc {Λ : Type*} [Fintype Λ] (a_all e_all : Λ → ℝ)
    (ha_inj : Injective a_all) (hsum : ∑ l, e_all l = -2) {U : Set ℂ} {A B : ℂ}
    (hbij : BijOn (fun z ↦ A * TauCeti.schwarzChristoffelPrimitive a_all e_all
      UpperHalfPlane.I z + B) UpperHalfPlane.upperHalfPlaneSet U) :
    ∃ (F₀ : ℂ → ℂ) (w₀ : Λ → Circle),
      DifferentiableOn ℂ F₀ (Metric.ball 0 1) ∧
      BijOn F₀ (Metric.ball 0 1) U ∧
      Injective w₀ ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian F₀ ζ = ∑ l, (e_all l : ℂ) / (ζ - (w₀ l : ℂ)) := by
  obtain ⟨A', hA', B', hbij', _, _⟩ :=
    TauCeti.exists_bijOn_const_mul_schwarzChristoffelDiscPrimitive_add_with_infty_of_bijOn
      a_all e_all UpperHalfPlane.I hbij
  have hexp0 : -∑ l, e_all l - 2 = 0 := by rw [hsum]; ring
  let w₀ : Λ → Circle := fun l ↦ TauCeti.boundaryCayley (a_all l)
  have hw₀_inj : Injective w₀ := fun l₁ l₂ h ↦ by
    have hc : ((a_all l₁ : ℂ) - I) / ((a_all l₁ : ℂ) + I) =
        ((a_all l₂ : ℂ) - I) / ((a_all l₂ : ℂ) + I) := by
      simpa [w₀, TauCeti.coe_boundaryCayley] using congrArg ((↑) : Circle → ℂ) h
    have hd1 : (a_all l₁ : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
    have hd2 : (a_all l₂ : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
    rw [div_eq_div_iff hd1 hd2] at hc
    have hlin : (2 * I) * ((a_all l₁ : ℂ) - (a_all l₂ : ℂ)) = 0 := by linear_combination hc
    exact ha_inj (Complex.ofReal_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp hlin).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))))
  simp only [hexp0, TauCeti.schwarzChristoffelDiscPrimitive_option_zero] at hbij'
  let F₀ : ℂ → ℂ := fun ζ ↦ A' * TauCeti.schwarzChristoffelDiscPrimitive w₀ e_all ζ + B'
  have hF₀d : DifferentiableOn ℂ F₀ (Metric.ball 0 1) :=
    ((TauCeti.differentiableOn_schwarzChristoffelDiscPrimitive w₀ e_all).const_mul A').add_const B'
  exact ⟨F₀, w₀, hF₀d, hbij', hw₀_inj, fun ζ hζ ↦
    preSchwarzian_affine_discPrimitive w₀ e_all hA' hζ⟩

/-- **Pre-Schwarzian of any conformal bijection onto a bounded polygonal Jordan domain**:
`preSchwarzian f ζ = ∑ i, e i / (ζ - w i)` with distinct `w : Fin N → Circle` and
`∑ i, e i = -2`. -/
theorem exists_polygonal_preSchwarzian_boundedPolygon {N : ℕ} {U : Set ℂ}
    (hUJ : TauCeti.IsJordanDomain U) {v : Fin N → ℂ} (hv : Injective v)
    {e : Fin N → ℝ} (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1)
    (hside : ∀ y ∈ frontier U, (∀ i, y ≠ v i) → ∃ ρ > 0, ∃ q b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball y ρ, (z ∈ U ↔ 0 < ((z - q) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfbij : BijOn f (Metric.ball 0 1) U) :
    (∑ i, e i = -2) ∧
    ∃ w : Fin N → Circle, Injective w ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian f ζ = ∑ i : Fin N, (e i : ℂ) / (ζ - (w i : ℂ)) := by
  have hsum : ∑ i, e i = -2 :=
    TauCeti.exponent_sum_eq_neg_two_of_isJordanCurve_frontier e he
      hUJ.isOpen hUJ.isConnected hUJ.isBounded hUJ.isJordanCurve_frontier hv hside hcorner
  obtain ⟨a, ha, A, _, B, hbij, _⟩ :=
    TauCeti.exists_bijOn_const_mul_schwarzChristoffelPrimitive_add_of_isJordanCurve_frontier
      e he UpperHalfPlane.I hUJ.isOpen hUJ.isBounded hUJ.isJordanCurve_frontier hv hside hcorner
  obtain ⟨F₀, w₀, hF₀d, hF₀bij, hw₀, hF₀pre⟩ := disc_model_of_uhp_sc a e ha hsum hbij
  exact ⟨hsum, transport_polygonal_preSchwarzian_of_bijOn hUJ.isOpen hF₀d hF₀bij hw₀ hsum
    hF₀pre hfd hfbij⟩

/-- **Pre-Schwarzian of any conformal bijection onto an unbounded polygonal Jordan domain with a
sector of opening `β * π` at infinity**: the prevertices are indexed by `Option (Fin N)` with
turning exponents `Option.elim' (-β - 1) e` summing to `-2`. -/
theorem exists_polygonal_preSchwarzian_unboundedPolygon {N : ℕ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U)
    (hUJ : TauCeti.IsJordanCurve (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' frontier U)))
    {v : Fin N → ℂ} (hv : Injective v)
    {e : Fin N → ℝ} (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2)
    (hside : ∀ y ∈ frontier U, (∀ i, y ≠ v i) → ∃ ρ > 0, ∃ q b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball y ρ, (z ∈ U ↔ 0 < ((z - q) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    (hinfty : ∃ ρ : ℝ, ∃ c b : ℂ, b ≠ 0 ∧ ∀ z : ℂ, ρ < ‖z - c‖ →
      (z ∈ U ↔ |((z - c) / b).arg| < β * π / 2))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfbij : BijOn f (Metric.ball 0 1) U) :
    (∑ o : Option (Fin N), Option.elim' (-β - 1) e o = -2) ∧
    ∃ w : Option (Fin N) → Circle, Injective w ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian f ζ =
          ∑ o : Option (Fin N), ((Option.elim' (-β - 1) e o : ℝ) : ℂ) / (ζ - (w o : ℂ)) := by
  have hsum_fin := TauCeti.exponent_sum_eq_sub_one_of_isJordanCurve_insert_infty
    e he hβ hUo hUc hUJ hv hside hcorner hinfty
  have hsum_opt : ∑ o : Option (Fin N), Option.elim' (-β - 1) e o = -2 := by
    simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, hsum_fin]
    ring
  obtain ⟨a, ha, A, hA, B, hbij, _, _⟩ :=
    TauCeti.exists_bijOn_const_mul_schwarzChristoffelDiscPrimitive_add_of_isJordanCurve_insert_infty
      e he hβ hUo hUc hUJ hv hside hcorner hinfty
  let w₀ : Option (Fin N) → Circle := Option.elim' 1 (fun i ↦ TauCeti.boundaryCayley (a i))
  let e₀ : Option (Fin N) → ℝ := Option.elim' (-β - 1) e
  have hw₀_inj : Injective w₀ := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (TauCeti.boundaryCayley_ne_one (a j))
    · exact absurd h (TauCeti.boundaryCayley_ne_one (a i))
    · congr 1
      have hc : ((a i : ℂ) - I) / ((a i : ℂ) + I) = ((a j : ℂ) - I) / ((a j : ℂ) + I) := by
        simpa [w₀, TauCeti.coe_boundaryCayley] using congrArg ((↑) : Circle → ℂ) h
      have hd1 : (a i : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
      have hd2 : (a j : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
      rw [div_eq_div_iff hd1 hd2] at hc
      have hlin : (2 * I) * ((a i : ℂ) - (a j : ℂ)) = 0 := by linear_combination hc
      exact ha (Complex.ofReal_injective (sub_eq_zero.mp
        ((mul_eq_zero.mp hlin).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))))
  let F₀ : ℂ → ℂ := fun ζ ↦ A * TauCeti.schwarzChristoffelDiscPrimitive w₀ e₀ ζ + B
  have hF₀d : DifferentiableOn ℂ F₀ (Metric.ball 0 1) :=
    ((TauCeti.differentiableOn_schwarzChristoffelDiscPrimitive w₀ e₀).const_mul A).add_const B
  exact ⟨hsum_opt, transport_polygonal_preSchwarzian_of_bijOn hUo hF₀d hbij hw₀_inj hsum_opt
    (fun ζ hζ ↦ preSchwarzian_affine_discPrimitive w₀ e₀ hA hζ) hfd hfbij⟩

/-- **Pre-Schwarzian of any conformal bijection onto an unbounded simply connected polygonal domain
with finitely many polygonal ends**: the prevertices are indexed by `ι ⊕ κ` with turning exponents
`Sum.elim e e'` summing to `-2`. -/
theorem exists_polygonal_preSchwarzian_polygonalEnds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ℝ) (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1) (e' : κ → ℝ)
    {U : Set ℂ} (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUb : ¬IsBounded U)
    {v : ι → ℂ} (hv : Injective v)
    (hside : ∀ w ∈ frontier U, (∀ i, w ≠ v i) → ∃ ρ > 0, ∃ p b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball w ρ, (z ∈ U ↔ 0 < ((z - p) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    {σ τ : Type*} [Finite σ] [Finite τ] {x y : σ → ℂ} {o d : τ → ℂ} (hd : ∀ k, d k ≠ 0)
    (hfr : frontier U =
      (⋃ i, segment ℝ (x i) (y i)) ∪ ⋃ k, (fun t : ℝ ↦ o k + (t : ℂ) * d k) '' Ici 0)
    {q : ℂ} (hq : q ∉ closure U)
    {E : κ → Set ℂ} {c b : κ → ℂ} {ρ : κ → ℝ} {R : ℝ} (hb : ∀ k, b k ≠ 0)
    (hE : ∀ k, (e' k ∈ Ioo (-3 : ℝ) (-1) ∧
        E k = {w : ℂ | ρ k < ‖w - c k‖ ∧ |((w - c k) / b k).arg| < (-e' k - 1) * π / 2}) ∨
      (e' k = -1 ∧
        E k = {w : ℂ | ρ k < ((w - c k) / b k).re ∧ ((w - c k) / b k).im ∈ Ioo 0 π}) ∨
      (e' k = -3 ∧ E k = {w : ℂ | ρ k < ‖w - c k‖ ∧
        (((w - c k) / b k).re < 0 ∨ ((w - c k) / b k).im ∉ Icc 0 π)}))
    (hEU : ∀ k, E k ⊆ U) (hUE : ∀ w ∈ U, R < ‖w‖ → ∃ k, w ∈ E k)
    (hEd : Pairwise (Disjoint on E))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfbij : BijOn f (Metric.ball 0 1) U) :
    (∑ s : ι ⊕ κ, Sum.elim e e' s = -2) ∧
    ∃ w : ι ⊕ κ → Circle, Injective w ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian f ζ = ∑ s : ι ⊕ κ, ((Sum.elim e e' s : ℝ) : ℂ) / (ζ - (w s : ℂ)) := by
  have hsum_split := TauCeti.exponent_sum_eq_neg_two_of_polygonal_ends e he e'
    hUo hUs hUb hv hside hcorner hd hfr hq hb hE hEU hUE hEd
  have hsum_tot : ∑ s : ι ⊕ κ, Sum.elim e e' s = -2 := by
    rw [Fintype.sum_sum_type]; exact hsum_split
  obtain ⟨a, a', hinj, A, _, B, hbij, _, _⟩ :=
    TauCeti.exists_bijOn_const_mul_schwarzChristoffelPrimitive_add_of_polygonal_ends e he e'
      UpperHalfPlane.I hUo hUs hUb hv hside hcorner hd hfr hq hb hE hEU hUE hEd
  obtain ⟨F₀, w₀, hF₀d, hF₀bij, hw₀, hF₀pre⟩ :=
    disc_model_of_uhp_sc (Sum.elim a a') (Sum.elim e e') hinj hsum_tot hbij
  exact ⟨hsum_tot, transport_polygonal_preSchwarzian_of_bijOn hUo hF₀d hF₀bij hw₀ hsum_tot
    hF₀pre hfd hfbij⟩

end PreSchwarzianTransport

end Papers.arxiv_2510_20065
