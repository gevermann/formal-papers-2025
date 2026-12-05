module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ouattara Kouma, Gossrin Jean-Marc
   Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré, "Analysis of the weak formulation
   of a coupled nonlinear parabolic system modeling a heat exchanger", arXiv:2505.06623,
   https://arxiv.org/abs/2505.06623. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06623.Forms
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic

/-!
# Total coupled operator and weak solution formulation (Section 3)

This file formalizes the total continuous bilinear operator $\mathcal{A} - \mathcal{K} :
\mathcal{V} \to_L \mathcal{V}'$, its Gårding inequality, the shifted source term
$\mathbb{S}(x,t)$ (`(3.1)`–`(3.2)`), Definition 3.1 (`\label{definition1}`) of a weak solution,
and the variational equivalence between the 4-component formulation `(3.3)` and the Gelfand-triple
evolution identity in $\mathcal{V}'$.

## Main declarations

* `Papers.«arxiv-2505.06623».coupledOp` and `Papers.«arxiv-2505.06623».garding_coupledOp`: the
  total continuous bilinear operator $\mathcal{A} - \mathcal{K} : \mathcal{V} \to_L \mathcal{V}'$
  and its Gårding coercivity estimate.
* `Papers.«arxiv-2505.06623».shiftedSourceFun` and `Papers.«arxiv-2505.06623».shiftedSource`: the
  shifted source vector $\mathbb{S}(x,t) \in \mathbb{H}_2$.
* `Papers.«arxiv-2505.06623».IsWeakSolution`: Definition 3.1 (`\label{definition1}`).
* `Papers.«arxiv-2505.06623».forall_region_eq_iff_dual_eq`: equivalence between the 4-vector
  variational equation and the scalarized evolution equation in $\mathcal{V}'$.

## Source correspondence

* Section 3 (`kouma_projet2.tex`, lines 283–366): shifted system `(3.1)`–`(3.2)`, variational
  formulation `(3.3)`–`(3.4)`, and Definition 3.1 (`\label{definition1}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06623

theorem opLDual_gelfandDual (C : HeatExchangerCoeff) (w : H2Space) (u : RegionProd C) :
    opLDual C ((embedV C).gelfandDual w) u = opL w (embedV C u) := by
  funext α
  rw [opLDual_apply, ContinuousLinearMap.gelfandDual_apply, PiLp.inner_apply,
    Finset.sum_eq_single α]
  · simp [opL_apply]
  · intro β _ hβα
    simp [singleV_apply_ne C hβα]
  · intro hmem
    exact (hmem (Finset.mem_univ α)).elim

/-! ### Total continuous bilinear operator $\mathcal{A} - \mathcal{K}$ -/

private theorem abs_formAlpha_le (C : HeatExchangerCoeff) (α : Region) (u₁ u₂ : RegionSpace C α) :
    |formAlpha C α u₁ u₂| ≤
      (1 + max C.convFluid C.convGas * C.vNormMin⁻¹) * ‖u₁‖ * ‖u₂‖ := by
  let c := C.vNormMin
  have hc : 0 < c := C.vNormMin_pos
  let speedMax := max C.convFluid C.convGas
  have hsmax : 0 ≤ speedMax := le_trans C.convFluid_pos.le (le_max_left _ _)
  have hconv : |convectionSpeed C α| ≤ speedMax := by
    cases α with
    | f =>
      simp only [convectionSpeed_f, abs_of_pos C.convFluid_pos]
      exact le_max_left _ _
    | s =>
      simp only [convectionSpeed_s, abs_zero]
      exact hsmax
    | g =>
      simp only [convectionSpeed_g, abs_neg, abs_of_pos C.convGas_pos]
      exact le_max_right _ _
    | p =>
      simp only [convectionSpeed_p, abs_zero]
      exact hsmax
  have hg_le : ‖TauCeti.W1p.gradient u₁.val.1‖ ≤ Real.sqrt c⁻¹ * ‖u₁‖ := by
    have hlow := RegionSpace.lower_norm_sq u₁
    have hsq : ‖TauCeti.W1p.gradient u₁.val.1‖ ^ 2 ≤ c⁻¹ * ‖u₁‖ ^ 2 := by
      have h1 : ‖TauCeti.W1p.gradient u₁.val.1‖ ^ 2 ≤ ‖u₁.val.1‖ ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖TauCeti.W1p.value u₁.val.1‖]
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      have h2 := (mul_le_mul_of_nonneg_left h1 hc.le).trans hlow
      linarith
    calc ‖TauCeti.W1p.gradient u₁.val.1‖ = Real.sqrt (‖TauCeti.W1p.gradient u₁.val.1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (c⁻¹ * ‖u₁‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt c⁻¹ * ‖u₁‖ := by
          rw [Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_sq (norm_nonneg _)]
  have hv_le : ‖TauCeti.W1p.value u₂.val.1‖ ≤ Real.sqrt c⁻¹ * ‖u₂‖ := by
    have hlow := RegionSpace.lower_norm_sq u₂
    have hsq : ‖TauCeti.W1p.value u₂.val.1‖ ^ 2 ≤ c⁻¹ * ‖u₂‖ ^ 2 := by
      have h1 : ‖TauCeti.W1p.value u₂.val.1‖ ^ 2 ≤ ‖u₂.val.1‖ ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖TauCeti.W1p.gradient u₂.val.1‖]
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      have h2 := (mul_le_mul_of_nonneg_left h1 hc.le).trans hlow
      linarith
    calc ‖TauCeti.W1p.value u₂.val.1‖ = Real.sqrt (‖TauCeti.W1p.value u₂.val.1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (c⁻¹ * ‖u₂‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt c⁻¹ * ‖u₂‖ := by
          rw [Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_sq (norm_nonneg _)]
  have hsqrt : Real.sqrt c⁻¹ * Real.sqrt c⁻¹ = c⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.2 hc.le)
  calc |formAlpha C α u₁ u₂|
      ≤ |⟪u₁, u₂⟫_ℝ| + |convectionSpeed C α| *
          |∫ x in Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient u₁.val.1 x * TauCeti.W1p.value u₂.val.1 x| := by
        rw [formAlpha_def, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ ‖u₁‖ * ‖u₂‖ +
          speedMax * (‖TauCeti.W1p.gradient u₁.val.1‖ * ‖TauCeti.W1p.value u₂.val.1‖) := by
        refine add_le_add (abs_real_inner_le_norm u₁ u₂) ?_
        exact mul_le_mul hconv (abs_integral_mul_le_norm_mul _ _) (abs_nonneg _) hsmax
    _ ≤ ‖u₁‖ * ‖u₂‖ + speedMax * ((Real.sqrt c⁻¹ * ‖u₁‖) * (Real.sqrt c⁻¹ * ‖u₂‖)) := by
        gcongr
    _ = (1 + speedMax * c⁻¹) * ‖u₁‖ * ‖u₂‖ := by
        calc ‖u₁‖ * ‖u₂‖ + speedMax * ((Real.sqrt c⁻¹ * ‖u₁‖) * (Real.sqrt c⁻¹ * ‖u₂‖))
            = ‖u₁‖ * ‖u₂‖ + speedMax * (Real.sqrt c⁻¹ * Real.sqrt c⁻¹) * ‖u₁‖ * ‖u₂‖ := by ring
          _ = (1 + speedMax * c⁻¹) * ‖u₁‖ * ‖u₂‖ := by rw [hsqrt]; ring

private theorem formAlpha_add_left (C : HeatExchangerCoeff) (α : Region)
    (u₁ u₂ v : RegionSpace C α) :
    formAlpha C α (u₁ + u₂) v = formAlpha C α u₁ v + formAlpha C α u₂ v := by
  simp only [formAlpha_def, inner_add_left, RegionSpace.val_add, Submodule.coe_add]
  have hg : ⇑(TauCeti.W1p.gradient (u₁.val.1 + u₂.val.1)) =ᵐ[mu01]
      ⇑(TauCeti.W1p.gradient u₁.val.1) + ⇑(TauCeti.W1p.gradient u₂.val.1) := by
    have hlin : TauCeti.W1p.gradient (u₁.val.1 + u₂.val.1) =
        TauCeti.W1p.gradient u₁.val.1 + TauCeti.W1p.gradient u₂.val.1 := by
      rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
        ← TauCeti.W1p.gradientL_apply]
      exact map_add TauCeti.W1p.gradientL u₁.val.1 u₂.val.1
    rw [hlin]
    exact Lp.coeFn_add _ _
  have h1 : Integrable (fun x =>
      TauCeti.W1p.gradient u₁.val.1 x * TauCeti.W1p.value v.val.1 x) mu01 :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have h2 : Integrable (fun x =>
      TauCeti.W1p.gradient u₂.val.1 x * TauCeti.W1p.value v.val.1 x) mu01 :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hint : (∫ x in Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient (u₁.val.1 + u₂.val.1) x * TauCeti.W1p.value v.val.1 x) =
      (∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u₁.val.1 x * TauCeti.W1p.value v.val.1 x) +
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u₂.val.1 x * TauCeti.W1p.value v.val.1 x := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, Pi.add_apply]
    ring
  rw [hint]
  ring

private theorem formAlpha_smul_left (C : HeatExchangerCoeff) (α : Region)
    (r : ℝ) (u v : RegionSpace C α) :
    formAlpha C α (r • u) v = r * formAlpha C α u v := by
  simp only [formAlpha_def, inner_smul_left, RCLike.conj_to_real, RegionSpace.val_smul,
    Submodule.coe_smul]
  have hg : ⇑(TauCeti.W1p.gradient (r • u.val.1)) =ᵐ[mu01]
      r • ⇑(TauCeti.W1p.gradient u.val.1) := by
    have hlin : TauCeti.W1p.gradient (r • u.val.1) = r • TauCeti.W1p.gradient u.val.1 := by
      rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply]
      exact map_smul TauCeti.W1p.gradientL r u.val.1
    rw [hlin]
    exact Lp.coeFn_smul _ _
  have hint : (∫ x in Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient (r • u.val.1) x * TauCeti.W1p.value v.val.1 x) =
      r * ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value v.val.1 x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hint]
  ring

private theorem formAlpha_add_right (C : HeatExchangerCoeff) (α : Region)
    (u v₁ v₂ : RegionSpace C α) :
    formAlpha C α u (v₁ + v₂) = formAlpha C α u v₁ + formAlpha C α u v₂ := by
  simp only [formAlpha_def, inner_add_right, RegionSpace.val_add, Submodule.coe_add]
  have hv' := TauCeti.W1p.value_add_ae v₁.val.1 v₂.val.1
  have h1 : Integrable (fun x =>
      TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value v₁.val.1 x) mu01 :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have h2 : Integrable (fun x =>
      TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value v₂.val.1 x) mu01 :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hint : (∫ x in Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value (v₁.val.1 + v₂.val.1) x) =
      (∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value v₁.val.1 x) +
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value v₂.val.1 x := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hv'] with x hx
    rw [hx, Pi.add_apply]
    ring
  rw [hint]
  ring

private theorem formAlpha_smul_right (C : HeatExchangerCoeff) (α : Region)
    (r : ℝ) (u v : RegionSpace C α) :
    formAlpha C α u (r • v) = r * formAlpha C α u v := by
  simp only [formAlpha_def, inner_smul_right, RegionSpace.val_smul, Submodule.coe_smul]
  have hv := TauCeti.W1p.value_smul_ae r v.val.1
  have hint : (∫ x in Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value (r • v.val.1) x) =
      r * ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value v.val.1 x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hint]
  ring

private theorem opKH2_add_left (C : HeatExchangerCoeff) (φ₁ φ₂ ψ : H2Space) :
    opKH2 C (φ₁ + φ₂) ψ = opKH2 C φ₁ ψ + opKH2 C φ₂ ψ := by
  funext α
  have hint_prod : ∀ (j : Fin 6) (a b : L2Space),
      Integrable (fun x => C.exchange j x * a x * b x) mu01 := fun j a b => by
    have hab := (Lp.memLp a).integrable_mul (Lp.memLp b)
    simpa [mul_assoc] using Integrable.bdd_mul hab (exchange_aestronglyMeasurable C j)
      (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C j)
  cases α with
  | f =>
    simp only [opKH2_f, Pi.add_apply, PiLp.add_apply]
    rw [← integral_add (hint_prod 0 _ _) (hint_prod 0 _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (φ₁ .s) (φ₂ .s)] with x hx
    rw [hx, Pi.add_apply]
    ring
  | s =>
    simp only [opKH2_s, Pi.add_apply, PiLp.add_apply]
    have h1 : Integrable (fun x =>
        (C.exchange 1 x * φ₁ .f x + C.exchange 2 x * φ₁ .g x) * ψ .s x) mu01 := by
      have heq : (fun x => (C.exchange 1 x * φ₁ .f x + C.exchange 2 x * φ₁ .g x) * ψ .s x) =
          (fun x => C.exchange 1 x * φ₁ .f x * ψ .s x + C.exchange 2 x * φ₁ .g x * ψ .s x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 1 _ _).add (hint_prod 2 _ _)
    have h2 : Integrable (fun x =>
        (C.exchange 1 x * φ₂ .f x + C.exchange 2 x * φ₂ .g x) * ψ .s x) mu01 := by
      have heq : (fun x => (C.exchange 1 x * φ₂ .f x + C.exchange 2 x * φ₂ .g x) * ψ .s x) =
          (fun x => C.exchange 1 x * φ₂ .f x * ψ .s x + C.exchange 2 x * φ₂ .g x * ψ .s x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 1 _ _).add (hint_prod 2 _ _)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (φ₁ .f) (φ₂ .f), Lp.coeFn_add (φ₁ .g) (φ₂ .g)] with x hxf hxg
    rw [hxf, hxg, Pi.add_apply, Pi.add_apply]
    ring
  | g =>
    simp only [opKH2_g, Pi.add_apply, PiLp.add_apply]
    have h1 : Integrable (fun x =>
        (C.exchange 3 x * φ₁ .s x + C.exchange 4 x * φ₁ .p x) * ψ .g x) mu01 := by
      have heq : (fun x => (C.exchange 3 x * φ₁ .s x + C.exchange 4 x * φ₁ .p x) * ψ .g x) =
          (fun x => C.exchange 3 x * φ₁ .s x * ψ .g x + C.exchange 4 x * φ₁ .p x * ψ .g x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 3 _ _).add (hint_prod 4 _ _)
    have h2 : Integrable (fun x =>
        (C.exchange 3 x * φ₂ .s x + C.exchange 4 x * φ₂ .p x) * ψ .g x) mu01 := by
      have heq : (fun x => (C.exchange 3 x * φ₂ .s x + C.exchange 4 x * φ₂ .p x) * ψ .g x) =
          (fun x => C.exchange 3 x * φ₂ .s x * ψ .g x + C.exchange 4 x * φ₂ .p x * ψ .g x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 3 _ _).add (hint_prod 4 _ _)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (φ₁ .s) (φ₂ .s), Lp.coeFn_add (φ₁ .p) (φ₂ .p)] with x hxs hxp
    rw [hxs, hxp, Pi.add_apply, Pi.add_apply]
    ring
  | p =>
    simp only [opKH2_p, Pi.add_apply, PiLp.add_apply]
    rw [← integral_add (hint_prod 5 _ _) (hint_prod 5 _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (φ₁ .g) (φ₂ .g)] with x hx
    rw [hx, Pi.add_apply]
    ring

private theorem opKH2_smul_left (C : HeatExchangerCoeff) (r : ℝ) (φ ψ : H2Space) :
    opKH2 C (r • φ) ψ = r • opKH2 C φ ψ := by
  funext α
  cases α with
  | f =>
    simp only [opKH2_f, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (φ .s)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  | s =>
    simp only [opKH2_s, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (φ .f), Lp.coeFn_smul r (φ .g)] with x hxf hxg
    rw [hxf, hxg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  | g =>
    simp only [opKH2_g, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (φ .s), Lp.coeFn_smul r (φ .p)] with x hxs hxp
    rw [hxs, hxp, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  | p =>
    simp only [opKH2_p, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (φ .g)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring

private theorem opKH2_add_right (C : HeatExchangerCoeff) (φ ψ₁ ψ₂ : H2Space) :
    opKH2 C φ (ψ₁ + ψ₂) = opKH2 C φ ψ₁ + opKH2 C φ ψ₂ := by
  funext α
  have hint_prod : ∀ (j : Fin 6) (a b : L2Space),
      Integrable (fun x => C.exchange j x * a x * b x) mu01 := fun j a b => by
    have hab := (Lp.memLp a).integrable_mul (Lp.memLp b)
    simpa [mul_assoc] using Integrable.bdd_mul hab (exchange_aestronglyMeasurable C j)
      (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C j)
  cases α with
  | f =>
    simp only [opKH2_f, Pi.add_apply, PiLp.add_apply]
    rw [← integral_add (hint_prod 0 _ _) (hint_prod 0 _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (ψ₁ .f) (ψ₂ .f)] with x hx
    rw [hx, Pi.add_apply]
    ring
  | s =>
    simp only [opKH2_s, Pi.add_apply, PiLp.add_apply]
    have h1 : Integrable (fun x =>
        (C.exchange 1 x * φ .f x + C.exchange 2 x * φ .g x) * ψ₁ .s x) mu01 := by
      have heq : (fun x => (C.exchange 1 x * φ .f x + C.exchange 2 x * φ .g x) * ψ₁ .s x) =
          (fun x => C.exchange 1 x * φ .f x * ψ₁ .s x + C.exchange 2 x * φ .g x * ψ₁ .s x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 1 _ _).add (hint_prod 2 _ _)
    have h2 : Integrable (fun x =>
        (C.exchange 1 x * φ .f x + C.exchange 2 x * φ .g x) * ψ₂ .s x) mu01 := by
      have heq : (fun x => (C.exchange 1 x * φ .f x + C.exchange 2 x * φ .g x) * ψ₂ .s x) =
          (fun x => C.exchange 1 x * φ .f x * ψ₂ .s x + C.exchange 2 x * φ .g x * ψ₂ .s x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 1 _ _).add (hint_prod 2 _ _)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (ψ₁ .s) (ψ₂ .s)] with x hx
    rw [hx, Pi.add_apply]
    ring
  | g =>
    simp only [opKH2_g, Pi.add_apply, PiLp.add_apply]
    have h1 : Integrable (fun x =>
        (C.exchange 3 x * φ .s x + C.exchange 4 x * φ .p x) * ψ₁ .g x) mu01 := by
      have heq : (fun x => (C.exchange 3 x * φ .s x + C.exchange 4 x * φ .p x) * ψ₁ .g x) =
          (fun x => C.exchange 3 x * φ .s x * ψ₁ .g x + C.exchange 4 x * φ .p x * ψ₁ .g x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 3 _ _).add (hint_prod 4 _ _)
    have h2 : Integrable (fun x =>
        (C.exchange 3 x * φ .s x + C.exchange 4 x * φ .p x) * ψ₂ .g x) mu01 := by
      have heq : (fun x => (C.exchange 3 x * φ .s x + C.exchange 4 x * φ .p x) * ψ₂ .g x) =
          (fun x => C.exchange 3 x * φ .s x * ψ₂ .g x + C.exchange 4 x * φ .p x * ψ₂ .g x) := by
        funext x; ring
      rw [heq]
      exact (hint_prod 3 _ _).add (hint_prod 4 _ _)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (ψ₁ .g) (ψ₂ .g)] with x hx
    rw [hx, Pi.add_apply]
    ring
  | p =>
    simp only [opKH2_p, Pi.add_apply, PiLp.add_apply]
    rw [← integral_add (hint_prod 5 _ _) (hint_prod 5 _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (ψ₁ .p) (ψ₂ .p)] with x hx
    rw [hx, Pi.add_apply]
    ring

private theorem opKH2_smul_right (C : HeatExchangerCoeff) (r : ℝ) (φ ψ : H2Space) :
    opKH2 C φ (r • ψ) = r • opKH2 C φ ψ := by
  funext α
  cases α with
  | f =>
    simp only [opKH2_f, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (ψ .f)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  | s =>
    simp only [opKH2_s, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (ψ .s)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  | g =>
    simp only [opKH2_g, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (ψ .g)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  | p =>
    simp only [opKH2_p, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r (ψ .p)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring

private theorem sum_abs_opKH2_le (C : HeatExchangerCoeff) (φ ψ : H2Space) :
    ∑ α : Region, |opKH2 C φ ψ α| ≤ 6 * C.exchangeMax * ‖φ‖ * ‖ψ‖ := by
  have hM0 : 0 ≤ C.exchangeMax := (exchangeMax_pos C).le
  have hφ : ∀ β : Region, ‖φ β‖ ≤ ‖φ‖ := fun β => PiLp.norm_apply_le φ β
  have hψ : ∀ β : Region, ‖ψ β‖ ≤ ‖ψ‖ := fun β => PiLp.norm_apply_le ψ β
  have hpair : ∀ (j : Fin 6) (β₁ β₂ : Region),
      |∫ x in Ioo (0 : ℝ) 1, C.exchange j x * φ β₁ x * ψ β₂ x| ≤ C.exchangeMax * ‖φ‖ * ‖ψ‖ := by
    intro j β₁ β₂
    calc |∫ x in Ioo (0 : ℝ) 1, C.exchange j x * φ β₁ x * ψ β₂ x|
        ≤ C.exchangeMax * ‖φ β₁‖ * ‖ψ β₂‖ :=
          abs_weighted_l2_integral_le hM0 (exchange_aestronglyMeasurable C j)
            (exchange_ae_abs_le C j) (φ β₁) (ψ β₂)
      _ ≤ C.exchangeMax * ‖φ‖ * ‖ψ‖ := by
          gcongr
          · exact hφ β₁
          · exact hψ β₂
  have hf := hpair 0 .s .f
  have hs1 := hpair 1 .f .s
  have hs2 := hpair 2 .g .s
  have hg1 := hpair 3 .s .g
  have hg2 := hpair 4 .p .g
  have hp := hpair 5 .g .p
  have hs_split : |opKH2 C φ ψ .s| ≤
      |∫ x in Ioo (0 : ℝ) 1, C.exchange 1 x * φ .f x * ψ .s x| +
        |∫ x in Ioo (0 : ℝ) 1, C.exchange 2 x * φ .g x * ψ .s x| := by
    have h1 : Integrable (fun x => C.exchange 1 x * φ .f x * ψ .s x) mu01 := by
      have hab := (Lp.memLp (φ .f)).integrable_mul (Lp.memLp (ψ .s))
      simpa [mul_assoc] using Integrable.bdd_mul hab (exchange_aestronglyMeasurable C 1)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 1)
    have h2 : Integrable (fun x => C.exchange 2 x * φ .g x * ψ .s x) mu01 := by
      have hab := (Lp.memLp (φ .g)).integrable_mul (Lp.memLp (ψ .s))
      simpa [mul_assoc] using Integrable.bdd_mul hab (exchange_aestronglyMeasurable C 2)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 2)
    have heq : opKH2 C φ ψ .s =
        (∫ x in Ioo (0 : ℝ) 1, C.exchange 1 x * φ .f x * ψ .s x) +
          ∫ x in Ioo (0 : ℝ) 1, C.exchange 2 x * φ .g x * ψ .s x := by
      rw [← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [heq]
    exact abs_add_le _ _
  have hg_split : |opKH2 C φ ψ .g| ≤
      |∫ x in Ioo (0 : ℝ) 1, C.exchange 3 x * φ .s x * ψ .g x| +
        |∫ x in Ioo (0 : ℝ) 1, C.exchange 4 x * φ .p x * ψ .g x| := by
    have h1 : Integrable (fun x => C.exchange 3 x * φ .s x * ψ .g x) mu01 := by
      have hab := (Lp.memLp (φ .s)).integrable_mul (Lp.memLp (ψ .g))
      simpa [mul_assoc] using Integrable.bdd_mul hab (exchange_aestronglyMeasurable C 3)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 3)
    have h2 : Integrable (fun x => C.exchange 4 x * φ .p x * ψ .g x) mu01 := by
      have hab := (Lp.memLp (φ .p)).integrable_mul (Lp.memLp (ψ .g))
      simpa [mul_assoc] using Integrable.bdd_mul hab (exchange_aestronglyMeasurable C 4)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 4)
    have heq : opKH2 C φ ψ .g =
        (∫ x in Ioo (0 : ℝ) 1, C.exchange 3 x * φ .s x * ψ .g x) +
          ∫ x in Ioo (0 : ℝ) 1, C.exchange 4 x * φ .p x * ψ .g x := by
      rw [← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [heq]
    exact abs_add_le _ _
  have hsum : ∑ α : Region, |opKH2 C φ ψ α| =
      |opKH2 C φ ψ .f| + |opKH2 C φ ψ .s| + |opKH2 C φ ψ .g| + |opKH2 C φ ψ .p| := by
    have huniv : (Finset.univ : Finset Region) = {.f, .s, .g, .p} := by
      ext r; cases r <;> simp
    rw [huniv]
    simp [add_assoc]
  rw [hsum, opKH2_f, opKH2_p]
  calc |∫ x in Ioo (0 : ℝ) 1, C.exchange 0 x * φ .s x * ψ .f x| + |opKH2 C φ ψ .s| +
        |opKH2 C φ ψ .g| + |∫ x in Ioo (0 : ℝ) 1, C.exchange 5 x * φ .g x * ψ .p x|
      ≤ C.exchangeMax * ‖φ‖ * ‖ψ‖ +
          (|∫ x in Ioo (0 : ℝ) 1, C.exchange 1 x * φ .f x * ψ .s x| +
            |∫ x in Ioo (0 : ℝ) 1, C.exchange 2 x * φ .g x * ψ .s x|) +
          (|∫ x in Ioo (0 : ℝ) 1, C.exchange 3 x * φ .s x * ψ .g x| +
            |∫ x in Ioo (0 : ℝ) 1, C.exchange 4 x * φ .p x * ψ .g x|) +
          C.exchangeMax * ‖φ‖ * ‖ψ‖ := by
        gcongr
    _ ≤ C.exchangeMax * ‖φ‖ * ‖ψ‖ +
          (C.exchangeMax * ‖φ‖ * ‖ψ‖ + C.exchangeMax * ‖φ‖ * ‖ψ‖) +
          (C.exchangeMax * ‖φ‖ * ‖ψ‖ + C.exchangeMax * ‖φ‖ * ‖ψ‖) +
          C.exchangeMax * ‖φ‖ * ‖ψ‖ := by
        gcongr
    _ = 6 * C.exchangeMax * ‖φ‖ * ‖ψ‖ := by ring

/-- Underlying bilinear map of the coupled operator $\mathcal{A} - \mathcal{K}$. -/
def coupledBilin (C : HeatExchangerCoeff) :
    RegionProd C →ₗ[ℝ] RegionProd C →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => ∑ α : Region, (opA C u v α - opK C u v α)
      map_add' := fun v₁ v₂ => by
        have hA : ∀ α : Region, opA C u (v₁ + v₂) α = opA C u v₁ α + opA C u v₂ α := fun α =>
          formAlpha_add_right C α (u α) (v₁ α) (v₂ α)
        simp only [hA, opK_apply, map_add, opKH2_add_right, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => by ring
      map_smul' := fun r v => by
        have hA : ∀ α : Region, opA C u (r • v) α = r * opA C u v α := fun α =>
          formAlpha_smul_right C α r (u α) (v α)
        simp only [hA, opK_apply, map_smul, opKH2_smul_right, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring }
  map_add' u₁ u₂ := by
    ext v
    have hA : ∀ α : Region, opA C (u₁ + u₂) v α = opA C u₁ v α + opA C u₂ v α := fun α =>
      formAlpha_add_left C α (u₁ α) (u₂ α) (v α)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hA, opK_apply, map_add,
      opKH2_add_left, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring
  map_smul' r u := by
    ext v
    have hA : ∀ α : Region, opA C (r • u) v α = r * opA C u v α := fun α =>
      formAlpha_smul_left C α r (u α) (v α)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, hA, opK_apply, map_smul, opKH2_smul_left, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring

/-- Total continuous bilinear operator $\mathcal{A} - \mathcal{K} : \mathcal{V} \to_L \mathcal{V}'$
obtained by summing the four region components. -/
def coupledOp (C : HeatExchangerCoeff) : RegionProd C →L[ℝ] DualRegionProd C :=
  LinearMap.mkContinuous₂ (coupledBilin C)
    (4 * (1 + max C.convFluid C.convGas * C.vNormMin⁻¹) +
      6 * C.exchangeMax * ‖embedV C‖ ^ 2)
    (fun u v => by
      let c := C.vNormMin
      have hc : 0 < c := C.vNormMin_pos
      let C_A := 1 + max C.convFluid C.convGas * c⁻¹
      have hCA : 0 ≤ C_A := by
        have : 0 ≤ max C.convFluid C.convGas := le_trans C.convFluid_pos.le (le_max_left _ _)
        positivity
      have hA_sum : ∑ α : Region, |opA C u v α| ≤ 4 * C_A * ‖u‖ * ‖v‖ := by
        calc ∑ α : Region, |opA C u v α|
            ≤ ∑ _ : Region, C_A * ‖u‖ * ‖v‖ := by
              refine Finset.sum_le_sum fun α _ => ?_
              have h1 := abs_formAlpha_le C α (u α) (v α)
              have hu : ‖u α‖ ≤ ‖u‖ := PiLp.norm_apply_le u α
              have hv : ‖v α‖ ≤ ‖v‖ := PiLp.norm_apply_le v α
              calc |formAlpha C α (u α) (v α)| ≤ C_A * ‖u α‖ * ‖v α‖ := h1
                _ ≤ C_A * ‖u‖ * ‖v‖ := by gcongr
          _ = 4 * C_A * ‖u‖ * ‖v‖ := by
              simp [Finset.sum_const, Region.card_eq]
              ring
      have hK_sum : ∑ α : Region, |opK C u v α| ≤
          6 * C.exchangeMax * ‖embedV C‖ ^ 2 * ‖u‖ * ‖v‖ := by
        have hM0 : 0 ≤ C.exchangeMax := (exchangeMax_pos C).le
        calc ∑ α : Region, |opK C u v α|
            ≤ 6 * C.exchangeMax * ‖embedV C u‖ * ‖embedV C v‖ := sum_abs_opKH2_le C _ _
          _ ≤ 6 * C.exchangeMax * (‖embedV C‖ * ‖u‖) * (‖embedV C‖ * ‖v‖) := by
              gcongr
              · exact (embedV C).le_opNorm u
              · exact (embedV C).le_opNorm v
          _ = 6 * C.exchangeMax * ‖embedV C‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      change |∑ α : Region, (opA C u v α - opK C u v α)| ≤ _
      calc |∑ α : Region, (opA C u v α - opK C u v α)|
          ≤ ∑ α : Region, |opA C u v α - opK C u v α| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α : Region, (|opA C u v α| + |opK C u v α|) :=
            Finset.sum_le_sum fun α _ => abs_sub _ _
        _ = (∑ α : Region, |opA C u v α|) + ∑ α : Region, |opK C u v α| := Finset.sum_add_distrib
        _ ≤ 4 * C_A * ‖u‖ * ‖v‖ + 6 * C.exchangeMax * ‖embedV C‖ ^ 2 * ‖u‖ * ‖v‖ :=
            add_le_add hA_sum hK_sum
        _ = (4 * C_A + 6 * C.exchangeMax * ‖embedV C‖ ^ 2) * ‖u‖ * ‖v‖ := by ring)

@[simp]
theorem coupledOp_apply (C : HeatExchangerCoeff) (u v : RegionProd C) :
    coupledOp C u v = ∑ α : Region, (opA C u v α - opK C u v α) :=
  LinearMap.mkContinuous₂_apply _ _ u v

/-- Gårding inequality for the coupled operator $\mathcal{A} - \mathcal{K}$ on $\mathcal{V}$. -/
theorem garding_coupledOp (C : HeatExchangerCoeff) :
    ∃ α₀ β₀ : ℝ, 0 < α₀ ∧ 0 ≤ β₀ ∧ ∀ u : RegionProd C,
      α₀ * ‖u‖ ^ 2 - β₀ * ‖embedV C u‖ ^ 2 ≤ coupledOp C u u := by
  obtain ⟨β, γ, hβ, hγ, hgA⟩ := garding_formAlpha C
  obtain ⟨M₁, hM₁, hbK⟩ := bound_opK C
  let βMin := min (min (β .f) (β .s)) (min (β .g) (β .p))
  have hβMin : 0 < βMin := lt_min (lt_min (hβ .f) (hβ .s)) (lt_min (hβ .g) (hβ .p))
  have hβ_le : ∀ α : Region, βMin ≤ β α := fun α => by
    cases α with
    | f => exact (min_le_left _ _).trans (min_le_left _ _)
    | s => exact (min_le_left _ _).trans (min_le_right _ _)
    | g => exact (min_le_right _ _).trans (min_le_left _ _)
    | p => exact (min_le_right _ _).trans (min_le_right _ _)
  let γMax := max (max (γ .f) (γ .s)) (max (γ .g) (γ .p))
  have hγMax : 0 ≤ γMax := le_trans (hγ .f) ((le_max_left _ _).trans (le_max_left _ _))
  have hγ_le : ∀ α : Region, γ α ≤ γMax := fun α => by
    cases α with
    | f => exact (le_max_left _ _).trans (le_max_left _ _)
    | s => exact (le_max_right _ _).trans (le_max_left _ _)
    | g => exact (le_max_left _ _).trans (le_max_right _ _)
    | p => exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨βMin, γMax + 4 * M₁, hβMin, by positivity, fun u => ?_⟩
  have hA_sum : βMin * ‖u‖ ^ 2 ≤
      (∑ α : Region, opA C u u α) + γMax * ‖embedV C u‖ ^ 2 := by
    have h1 : ∀ α : Region, βMin * ‖u α‖ ^ 2 ≤
        opA C u u α + γMax * ‖embedV C u α‖ ^ 2 := fun α => by
      have hα := hgA α (u α)
      have hb1 : βMin * ‖u α‖ ^ 2 ≤ β α * ‖u α‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hβ_le α) (sq_nonneg _)
      have hg1 : γ α * ‖RegionSpace.toL2 (u α)‖ ^ 2 ≤ γMax * ‖embedV C u α‖ ^ 2 := by
        rw [embedV_apply]
        exact mul_le_mul_of_nonneg_right (hγ_le α) (sq_nonneg _)
      rw [opA_apply]
      linarith
    calc βMin * ‖u‖ ^ 2
        = ∑ α : Region, βMin * ‖u α‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      _ ≤ ∑ α : Region, (opA C u u α + γMax * ‖embedV C u α‖ ^ 2) :=
          Finset.sum_le_sum fun α _ => h1 α
      _ = (∑ α : Region, opA C u u α) + ∑ α : Region, γMax * ‖embedV C u α‖ ^ 2 :=
          Finset.sum_add_distrib
      _ = (∑ α : Region, opA C u u α) + γMax * ‖embedV C u‖ ^ 2 := by
          rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
  have hK_sum : ∑ α : Region, opK C u u α ≤ 4 * M₁ * ‖embedV C u‖ ^ 2 := by
    calc ∑ α : Region, opK C u u α
        ≤ ∑ _ : Region, M₁ * ‖embedV C u‖ ^ 2 := Finset.sum_le_sum fun α _ => hbK u α
      _ = 4 * M₁ * ‖embedV C u‖ ^ 2 := by
          simp [Finset.sum_const, Region.card_eq]
          ring
  rw [coupledOp_apply, Finset.sum_sub_distrib]
  linarith

/-! ### Shifted source term $\mathbb{S}(x,t)$ and Definition 3.1 (`IsWeakSolution`) -/

/-- Spatial profile of the shifted source vector $\mathbb{S}(x,t)$ from Section 3:
$\mathbb{S}_f(x,t) = -f_0 K_1(x) + S_f(t)$,
$\mathbb{S}_s(x,t) = f_0 K_2(x) + g_0 K_3(x) + S_s(t)$,
$\mathbb{S}_g(x,t) = -g_0 (K_4(x) + K_5(x)) + S_g(t)$, and
$\mathbb{S}_p(x,t) = g_0 K_6(x) + S_p(t)$. -/
def shiftedSourceFun (C : HeatExchangerCoeff) (S_raw : Region → ℝ → ℝ) (t : ℝ)
    (α : Region) (x : ℝ) : ℝ :=
  match α with
  | .f => -C.inletFluid * C.exchange 0 x + S_raw .f t
  | .s => C.inletFluid * C.exchange 1 x + C.inletGas * C.exchange 2 x + S_raw .s t
  | .g => -C.inletGas * (C.exchange 3 x + C.exchange 4 x) + S_raw .g t
  | .p => C.inletGas * C.exchange 5 x + S_raw .p t

private theorem continuousOn_shiftedSourceFun (C : HeatExchangerCoeff) (S_raw : Region → ℝ → ℝ)
    (t : ℝ) (α : Region) :
    ContinuousOn (shiftedSourceFun C S_raw t α) (Ioo 0 1) := by
  cases α with
  | f => exact (continuousOn_const.mul (C.exchange_continuousOn 0)).add continuousOn_const
  | s => exact ((continuousOn_const.mul (C.exchange_continuousOn 1)).add
      (continuousOn_const.mul (C.exchange_continuousOn 2))).add continuousOn_const
  | g => exact (continuousOn_const.mul ((C.exchange_continuousOn 3).add
      (C.exchange_continuousOn 4))).add continuousOn_const
  | p => exact (continuousOn_const.mul (C.exchange_continuousOn 5)).add continuousOn_const

theorem memLp_shiftedSourceFun (C : HeatExchangerCoeff) (S_raw : Region → ℝ → ℝ)
    (t : ℝ) (α : Region) :
    MemLp (shiftedSourceFun C S_raw t α) 2 mu01 := by
  have hmeas : AEStronglyMeasurable (shiftedSourceFun C S_raw t α) mu01 :=
    (continuousOn_shiftedSourceFun C S_raw t α).aestronglyMeasurable measurableSet_Ioo
  have : IsFiniteMeasure mu01 := ⟨by simp⟩
  let M : ℝ := (C.inletFluid + 2 * C.inletGas) * C.exchangeMax + |S_raw α t|
  refine MemLp.of_bound hmeas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hf0 := C.inletFluid_pos.le
  have hg0 := C.inletGas_pos.le
  have hM0 := C.exchangeMax_pos.le
  rw [Real.norm_eq_abs]
  cases α with
  | f =>
    dsimp [shiftedSourceFun, M]
    have hK0 := (C.exchange_pos 0 x hx).le
    have hKM := C.le_exchangeMax 0 hx
    have habs := abs_add_le (-C.inletFluid * C.exchange 0 x) (S_raw .f t)
    rw [abs_mul, abs_neg, abs_of_nonneg hf0, abs_of_nonneg hK0] at habs
    nlinarith
  | s =>
    dsimp [shiftedSourceFun, M]
    have hK1 := (C.exchange_pos 1 x hx).le
    have hK2 := (C.exchange_pos 2 x hx).le
    have hKM1 := C.le_exchangeMax 1 hx
    have hKM2 := C.le_exchangeMax 2 hx
    have habs := abs_add_le (C.inletFluid * C.exchange 1 x + C.inletGas * C.exchange 2 x)
      (S_raw .s t)
    have hsum_nn : 0 ≤ C.inletFluid * C.exchange 1 x + C.inletGas * C.exchange 2 x := by
      positivity
    rw [abs_of_nonneg hsum_nn] at habs
    nlinarith
  | g =>
    dsimp [shiftedSourceFun, M]
    have hK3 := (C.exchange_pos 3 x hx).le
    have hK4 := (C.exchange_pos 4 x hx).le
    have hKM3 := C.le_exchangeMax 3 hx
    have hKM4 := C.le_exchangeMax 4 hx
    have habs := abs_add_le (-C.inletGas * (C.exchange 3 x + C.exchange 4 x)) (S_raw .g t)
    rw [abs_mul, abs_neg, abs_of_nonneg hg0, abs_of_nonneg (add_nonneg hK3 hK4)] at habs
    nlinarith
  | p =>
    dsimp [shiftedSourceFun, M]
    have hK5 := (C.exchange_pos 5 x hx).le
    have hKM5 := C.le_exchangeMax 5 hx
    have habs := abs_add_le (C.inletGas * C.exchange 5 x) (S_raw .p t)
    rw [abs_mul, abs_of_nonneg hg0, abs_of_nonneg hK5] at habs
    nlinarith

/-- The shifted source vector $\mathbb{S}(t) \in \mathbb{H}_2$ at time $t \in \mathbb{R}$. -/
def shiftedSource (C : HeatExchangerCoeff) (S_raw : Region → ℝ → ℝ) (t : ℝ) : H2Space :=
  WithLp.toLp 2 fun α => (memLp_shiftedSourceFun C S_raw t α).toLp (shiftedSourceFun C S_raw t α)

/-- **Definition 3.1 (`\label{definition1}`)**: a function
$\hat{\mathbf{U}} \in L^2(0,T;\mathcal{V})$ with
$\partial_t \hat{\mathbf{U}} \in L^2(0,T;\mathcal{V}')$
(modeled as `U : TauCeti.EvolutionSpace (embedV C) 0 T`) is a weak solution to `(3.3)`–`(3.4)` if:
(i) $\mathcal{L}^*(\partial_t \hat{\mathbf{U}}(t), \boldsymbol{\phi}) +
\mathcal{A}(\hat{\mathbf{U}}(t), \boldsymbol{\phi}) -
\mathcal{K}(\hat{\mathbf{U}}(t), \boldsymbol{\phi}) = \mathcal{L}(\mathbb{S}(t), \boldsymbol{\phi})$
for almost every $t \in (0,T)$ and all $\boldsymbol{\phi} \in \mathcal{V}$, and
(ii) $\hat{\mathbf{U}}(0) = \hat{\mathbf{U}}_0$. -/
def IsWeakSolution (C : HeatExchangerCoeff) (T : ℝ) (hT : 0 < T)
    (S : ℝ → H2Space) (U₀ : H2Space)
    (U : TauCeti.EvolutionSpace (embedV C) 0 T) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ φ : RegionProd C,
      opLDual C (TauCeti.EvolutionSpace.timeDeriv U t) φ +
        opA C (TauCeti.EvolutionSpace.value U t) φ -
        opK C (TauCeti.EvolutionSpace.value U t) φ =
        opL (S t) (embedV C φ)) ∧
    TauCeti.EvolutionSpace.toContinuousMap hT U ⟨0, left_mem_Icc.2 hT.le⟩ = U₀

/-- Pointwise variational equivalence between the 4-vector system `(3.5)` and the scalarized
evolution identity
$\partial_t \hat{\mathbf{U}}(t) + (\mathcal{A} - \mathcal{K})\hat{\mathbf{U}}(t) =
\iota^* \mathbb{S}(t)$ in $\mathcal{V}'$. -/
theorem forall_region_eq_iff_dual_eq (C : HeatExchangerCoeff)
    (ψ : DualRegionProd C) (u : RegionProd C) (s : H2Space) :
    (∀ φ : RegionProd C, opLDual C ψ φ + opA C u φ - opK C u φ = opL s (embedV C φ)) ↔
      ψ + coupledOp C u = (embedV C).gelfandDual s := by
  constructor
  · intro h
    ext φ
    have hsum : ∑ α : Region, (opLDual C ψ φ α + opA C u φ α - opK C u φ α) =
        ∑ α : Region, opL s (embedV C φ) α :=
      Finset.sum_congr rfl fun α _ => congrFun (h φ) α
    have hadd : ∑ α : Region, (opLDual C ψ φ α + opA C u φ α - opK C u φ α) =
        (∑ α : Region, opLDual C ψ φ α) +
          ∑ α : Region, (opA C u φ α - opK C u φ α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hrhs : ∑ α : Region, opL s (embedV C φ) α = (embedV C).gelfandDual s φ := by
      rw [← opLDual_gelfandDual C s φ, sum_opLDual]
    rw [hadd, sum_opLDual, hrhs] at hsum
    simpa [add_apply, coupledOp_apply] using hsum
  · intro h φ
    funext α
    have heval := congrArg (fun L : DualRegionProd C => L (singleV C α (φ α))) h
    simp only [add_apply, coupledOp_apply] at heval
    have hL : opLDual C ψ φ α = ψ (singleV C α (φ α)) := rfl
    have hA : ∑ β : Region,
        (opA C u (singleV C α (φ α)) β - opK C u (singleV C α (φ α)) β) =
        opA C u φ α - opK C u φ α := by
      rw [Finset.sum_eq_single α]
      · have hAα : opA C u (singleV C α (φ α)) α = opA C u φ α := by
          simp only [opA_apply, singleV_apply_same]
        have hKα : opK C u (singleV C α (φ α)) α = opK C u φ α := by
          cases α <;>
            simp only [opK_apply, opKH2_f, opKH2_s, opKH2_g, opKH2_p, embedV_apply,
              singleV_apply_same]
        rw [hAα, hKα]
      · intro β _ hβα
        have hAβ : opA C u (singleV C α (φ α)) β = 0 := by
          simp only [opA_apply, singleV_apply_ne C hβα]
          have h0 : (0 : RegionSpace C β) = (0 : ℝ) • (0 : RegionSpace C β) := by simp
          rw [h0, formAlpha_smul_right, zero_mul]
        have hKβ : opK C u (singleV C α (φ α)) β = 0 := by
          have hz : (0 : L2Space) =ᵐ[mu01] 0 := Lp.coeFn_zero ℝ 2 mu01
          cases β <;>
            · simp only [opK_apply, opKH2_f, opKH2_s, opKH2_g, opKH2_p, embedV_apply,
                singleV_apply_ne C hβα, map_zero]
              rw [integral_congr_ae (hz.mono fun x hx => by rw [hx, Pi.zero_apply, mul_zero])]
              exact integral_zero _ _
        rw [hAβ, hKβ, sub_self]
      · intro hmem
        exact (hmem (Finset.mem_univ α)).elim
    have hR : (embedV C).gelfandDual s (singleV C α (φ α)) = opL s (embedV C φ) α := by
      rw [← opLDual_gelfandDual C s φ]
      rfl
    dsimp only [Pi.add_apply, Pi.sub_apply]
    linarith

end Papers.arxiv_2505_06623
