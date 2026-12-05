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

public import Papers.arxiv_2505_06623.Spaces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Vector variational forms and regional coercivity bounds

This file formalizes the vector-valued operators $\mathcal{L}$, $\mathcal{A}$, $\mathcal{K}$,
$\mathcal{L}^*$, componentwise order $\preceq$, componentwise interval integrals (Section 2),
and the coercivity and coupling inequalities `(4.7)`–`(4.8)` of Kouma et al., *Analysis of the
weak formulation of a coupled nonlinear parabolic system modeling a heat exchanger*
(`arXiv:2505.06623`).

## Main declarations

* `Papers.«arxiv-2505.06623».vecLe` and `Papers.«arxiv-2505.06623».regionVecLe`: componentwise
  order $X \preceq Y$ on $\mathbb{R}^n$ and $\mathbb{R}^{\mathcal{I}}$.
* `Papers.«arxiv-2505.06623».vecIntegral`: componentwise integral $\int_0^T \mathbf{u}(t)\,dt$.
* `Papers.«arxiv-2505.06623».formAlpha`, `Papers.«arxiv-2505.06623».opL`,
  `Papers.«arxiv-2505.06623».opA`, `Papers.«arxiv-2505.06623».opKH2`,
  `Papers.«arxiv-2505.06623».opK`, and `Papers.«arxiv-2505.06623».opLDual`: the bilinear
  and duality operators of the coupled system.
* `Papers.«arxiv-2505.06623».garding_formAlpha`, `Papers.«arxiv-2505.06623».coercivity_opA`,
  `Papers.«arxiv-2505.06623».bound_opKH2`, `Papers.«arxiv-2505.06623».bound_opK`, and
  `Papers.«arxiv-2505.06623».bound_opL`: regional Gårding, coercivity, and coupling bounds.

## Source correspondence

* Section 2 (`kouma_projet2.tex`, lines 225–281): $\mathcal{L}, \mathcal{A}, \mathcal{K},
  \mathcal{L}^*$, $X \preceq Y$, and componentwise $\int_0^T \mathbf{u}(t)\,dt$.
* Section 4.1.2 (`kouma_projet2.tex`, lines 523–533): inequalities `(4.7)` (`\label{e14}`) and
  `(4.8)` (`\label{e16}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06623

/-! ### Componentwise order $X \preceq Y$ and componentwise interval integral -/

/-- Componentwise inequality $X \preceq Y$ on $\mathbb{R}^n$: $x_i \le y_i$ for all $i$. -/
def vecLe {n : ℕ} (X Y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, X i ≤ Y i

/-- Componentwise inequality $X \preceq Y$ on $\mathcal{I}$-indexed vectors in $\mathbb{R}^4$. -/
def regionVecLe (X Y : Region → ℝ) : Prop :=
  ∀ α : Region, X α ≤ Y α

theorem regionVecLe_refl (X : Region → ℝ) : regionVecLe X X :=
  fun _ => le_rfl

theorem regionVecLe_trans {X Y Z : Region → ℝ} (hXY : regionVecLe X Y)
    (hYZ : regionVecLe Y Z) : regionVecLe X Z :=
  fun α => (hXY α).trans (hYZ α)

theorem regionVecLe_add {X₁ Y₁ X₂ Y₂ : Region → ℝ} (h₁ : regionVecLe X₁ Y₁)
    (h₂ : regionVecLe X₂ Y₂) : regionVecLe (X₁ + X₂) (Y₁ + Y₂) :=
  fun α => add_le_add (h₁ α) (h₂ α)

theorem regionVecLe_smul {c : ℝ} (hc : 0 ≤ c) {X Y : Region → ℝ} (hXY : regionVecLe X Y) :
    regionVecLe (c • X) (c • Y) :=
  fun α => mul_le_mul_of_nonneg_left (hXY α) hc

theorem sum_le_of_regionVecLe {X Y : Region → ℝ} (hXY : regionVecLe X Y) :
    ∑ α : Region, X α ≤ ∑ α : Region, Y α :=
  Finset.sum_le_sum fun α _ => hXY α

theorem regionVecLe_iff_vecLe (X Y : Region → ℝ) :
    regionVecLe X Y ↔ vecLe (X ∘ Region.equivFin.symm) (Y ∘ Region.equivFin.symm) :=
  ⟨fun h i => h (Region.equivFin.symm i), fun h α => by
    simpa using h (Region.equivFin α)⟩

/-- Componentwise integral $\int_0^T \mathbf{u}(t)\,dt$ of a vector-valued function on $[0,T]$. -/
def vecIntegral (T : ℝ) (u : ℝ → Region → ℝ) (α : Region) : ℝ :=
  ∫ t in (0 : ℝ)..T, u t α

theorem vecIntegral_mono {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Region → ℝ}
    (hu : ∀ α, IntervalIntegrable (fun t => u t α) volume 0 T)
    (hv : ∀ α, IntervalIntegrable (fun t => v t α) volume 0 T)
    (huv : ∀ t ∈ Icc (0 : ℝ) T, regionVecLe (u t) (v t)) :
    regionVecLe (vecIntegral T u) (vecIntegral T v) := by
  intro α
  exact intervalIntegral.integral_mono_on hT (hu α) (hv α) fun t ht => huv t ht α

/-! ### Bilinear forms $a_\alpha$ and vector operators $\mathcal{L}, \mathcal{A}, \mathcal{K}$ -/

/-- Signed convection speed for each region: $+f_f$ in the fluid, $-f_g$ in the gas, and $0$ in
the separating and insulating walls. -/
def convectionSpeed (C : HeatExchangerCoeff) : Region → ℝ
  | .f => C.convFluid
  | .s => 0
  | .g => -C.convGas
  | .p => 0

@[simp]
theorem convectionSpeed_f (C : HeatExchangerCoeff) : convectionSpeed C .f = C.convFluid := rfl

@[simp]
theorem convectionSpeed_s (C : HeatExchangerCoeff) : convectionSpeed C .s = 0 := rfl

@[simp]
theorem convectionSpeed_g (C : HeatExchangerCoeff) : convectionSpeed C .g = -C.convGas := rfl

@[simp]
theorem convectionSpeed_p (C : HeatExchangerCoeff) : convectionSpeed C .p = 0 := rfl

/-- Regional bilinear form $a_\alpha(u_1, u_2)$ on
$\mathcal{V}_\alpha \times \mathcal{V}_\alpha$. -/
def formAlpha (C : HeatExchangerCoeff) (α : Region) (u₁ u₂ : RegionSpace C α) : ℝ :=
  ⟪u₁, u₂⟫_ℝ + convectionSpeed C α *
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u₁.val.1 x * TauCeti.W1p.value u₂.val.1 x

theorem formAlpha_def (C : HeatExchangerCoeff) (α : Region) (u₁ u₂ : RegionSpace C α) :
    formAlpha C α u₁ u₂ = ⟪u₁, u₂⟫_ℝ + convectionSpeed C α *
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient u₁.val.1 x * TauCeti.W1p.value u₂.val.1 x := rfl

@[simp]
theorem formAlpha_f (C : HeatExchangerCoeff) (u₁ u₂ : RegionSpace C .f) :
    formAlpha C .f u₁ u₂ = ⟪u₁, u₂⟫_ℝ + C.convFluid *
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient u₁.val.1 x * TauCeti.W1p.value u₂.val.1 x := by
  simp [formAlpha, convectionSpeed]

@[simp]
theorem formAlpha_s (C : HeatExchangerCoeff) (v₁ v₂ : RegionSpace C .s) :
    formAlpha C .s v₁ v₂ = ⟪v₁, v₂⟫_ℝ := by
  simp [formAlpha, convectionSpeed]

@[simp]
theorem formAlpha_g (C : HeatExchangerCoeff) (w₁ w₂ : RegionSpace C .g) :
    formAlpha C .g w₁ w₂ = ⟪w₁, w₂⟫_ℝ - C.convGas *
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient w₁.val.1 x * TauCeti.W1p.value w₂.val.1 x := by
  simp [formAlpha, convectionSpeed, sub_eq_add_neg]

@[simp]
theorem formAlpha_p (C : HeatExchangerCoeff) (z₁ z₂ : RegionSpace C .p) :
    formAlpha C .p z₁ z₂ = ⟪z₁, z₂⟫_ℝ := by
  simp [formAlpha, convectionSpeed]

/-- Vector-valued $L^2(0,1)$ inner-product operator
$\mathcal{L}(\boldsymbol{\Phi}_1, \boldsymbol{\Psi}_2)$ on $\mathbb{H}_2 \times \mathbb{H}_2$. -/
def opL (φ₁ φ₂ : H2Space) (α : Region) : ℝ :=
  ⟪φ₁ α, φ₂ α⟫_ℝ

@[simp]
theorem opL_apply (φ₁ φ₂ : H2Space) (α : Region) :
    opL φ₁ φ₂ α = ⟪φ₁ α, φ₂ α⟫_ℝ := rfl

/-- Vector-valued elliptic-convective operator
$\mathcal{A}(\boldsymbol{\Phi}_1, \boldsymbol{\Psi}_2)$ on $\mathcal{V} \times \mathcal{V}$. -/
def opA (C : HeatExchangerCoeff) (u₁ u₂ : RegionProd C) (α : Region) : ℝ :=
  formAlpha C α (u₁ α) (u₂ α)

@[simp]
theorem opA_apply (C : HeatExchangerCoeff) (u₁ u₂ : RegionProd C) (α : Region) :
    opA C u₁ u₂ α = formAlpha C α (u₁ α) (u₂ α) := rfl

/-- Interfacial coupling operator
$\mathcal{K}_{\mathbb{H}_2}(\boldsymbol{\Phi}_1, \boldsymbol{\Psi}_2)$ on
$\mathbb{H}_2 \times \mathbb{H}_2$. -/
def opKH2 (C : HeatExchangerCoeff) (φ₁ φ₂ : H2Space) : Region → ℝ
  | .f => ∫ x in Ioo (0 : ℝ) 1, C.exchange 0 x * φ₁ .s x * φ₂ .f x
  | .s => ∫ x in Ioo (0 : ℝ) 1, (C.exchange 1 x * φ₁ .f x + C.exchange 2 x * φ₁ .g x) * φ₂ .s x
  | .g => ∫ x in Ioo (0 : ℝ) 1, (C.exchange 3 x * φ₁ .s x + C.exchange 4 x * φ₁ .p x) * φ₂ .g x
  | .p => ∫ x in Ioo (0 : ℝ) 1, C.exchange 5 x * φ₁ .g x * φ₂ .p x

@[simp]
theorem opKH2_f (C : HeatExchangerCoeff) (φ₁ φ₂ : H2Space) :
    opKH2 C φ₁ φ₂ .f = ∫ x in Ioo (0 : ℝ) 1, C.exchange 0 x * φ₁ .s x * φ₂ .f x := rfl

@[simp]
theorem opKH2_s (C : HeatExchangerCoeff) (φ₁ φ₂ : H2Space) :
    opKH2 C φ₁ φ₂ .s =
      ∫ x in Ioo (0 : ℝ) 1, (C.exchange 1 x * φ₁ .f x + C.exchange 2 x * φ₁ .g x) * φ₂ .s x := rfl

@[simp]
theorem opKH2_g (C : HeatExchangerCoeff) (φ₁ φ₂ : H2Space) :
    opKH2 C φ₁ φ₂ .g =
      ∫ x in Ioo (0 : ℝ) 1, (C.exchange 3 x * φ₁ .s x + C.exchange 4 x * φ₁ .p x) * φ₂ .g x := rfl

@[simp]
theorem opKH2_p (C : HeatExchangerCoeff) (φ₁ φ₂ : H2Space) :
    opKH2 C φ₁ φ₂ .p = ∫ x in Ioo (0 : ℝ) 1, C.exchange 5 x * φ₁ .g x * φ₂ .p x := rfl

/-- Interfacial coupling operator $\mathcal{K}(\boldsymbol{\Phi}_1, \boldsymbol{\Psi}_2)$ on
$\mathcal{V} \times \mathcal{V}$. -/
def opK (C : HeatExchangerCoeff) (u₁ u₂ : RegionProd C) : Region → ℝ :=
  opKH2 C (embedV C u₁) (embedV C u₂)

@[simp]
theorem opK_apply (C : HeatExchangerCoeff) (u₁ u₂ : RegionProd C) (α : Region) :
    opK C u₁ u₂ α = opKH2 C (embedV C u₁) (embedV C u₂) α := rfl

/-- Duality-pairing operator $\mathcal{L}^*(\boldsymbol{\psi}, \boldsymbol{\Phi})$ on
$\mathcal{V}' \times \mathcal{V}$, replacing each $L^2(0,1)$ inner product by the pairing
$\langle \boldsymbol{\psi}, e_\alpha(\Phi_\alpha) \rangle_{\mathcal{V}', \mathcal{V}}$. -/
def opLDual (C : HeatExchangerCoeff) (ψ : DualRegionProd C) (u : RegionProd C) (α : Region) : ℝ :=
  ψ (singleV C α (u α))

@[simp]
theorem opLDual_apply (C : HeatExchangerCoeff) (ψ : DualRegionProd C) (u : RegionProd C)
    (α : Region) :
    opLDual C ψ u α = ψ (singleV C α (u α)) := rfl

theorem sum_opLDual (C : HeatExchangerCoeff) (ψ : DualRegionProd C) (u : RegionProd C) :
    ∑ α : Region, opLDual C ψ u α = ψ u := by
  change ∑ α : Region, ψ (singleV C α (u α)) = ψ u
  rw [← map_sum]
  congr 1
  have hof : WithLp.ofLp (∑ α : Region, singleV C α (u α)) = WithLp.ofLp u := by
    funext β
    have hcomp : (∑ α : Region, singleV C α (u α)) β = ∑ α : Region, singleV C α (u α) β := by
      change (WithLp.ofLp (∑ α : Region, singleV C α (u α))) β = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hcomp, Finset.sum_eq_single β]
    · exact singleV_apply_same C β (u β)
    · intro α _ hαβ
      exact singleV_apply_ne C hαβ.symm (u α)
    · intro hmem
      exact (hmem (Finset.mem_univ β)).elim
  exact congrArg (WithLp.toLp 2) hof

/-! ### Coercivity, coupling, and Gårding estimates -/

theorem abs_integral_mul_le_norm_mul (f g : L2Space) :
    |∫ x in Ioo (0 : ℝ) 1, f x * g x| ≤ ‖f‖ * ‖g‖ := by
  have hinner : ⟪g, f⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [RCLike.inner_apply]
  rw [← hinner]
  exact (abs_real_inner_le_norm g f).trans_eq (mul_comm _ _)

theorem abs_weighted_l2_integral_le {w : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw_meas : AEStronglyMeasurable w mu01)
    (hw_bdd : ∀ᵐ x ∂mu01, |w x| ≤ M) (f g : L2Space) :
    |∫ x in Ioo (0 : ℝ) 1, w x * f x * g x| ≤ M * ‖f‖ * ‖g‖ := by
  have hint : Integrable (fun x => w x * f x * g x) mu01 := by
    have hfg : Integrable (fun x => f x * g x) mu01 :=
      (Lp.memLp f).integrable_mul (Lp.memLp g)
    simpa [mul_assoc] using Integrable.bdd_mul hfg hw_meas
      (by simpa [Real.norm_eq_abs] using hw_bdd)
  let fn : L2Space := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  let gn : L2Space := (Lp.memLp g).norm.toLp (fun x => ‖g x‖)
  have hfn_norm : ‖fn‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable f
  have hgn_norm : ‖gn‖ = ‖g‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    exact Lp.aestronglyMeasurable g
  calc |∫ x in Ioo (0 : ℝ) 1, w x * f x * g x|
      ≤ ∫ x in Ioo (0 : ℝ) 1, ‖w x * f x * g x‖ := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, M * (‖f x‖ * ‖g x‖) := by
        refine integral_mono_ae hint.norm
          (((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).const_mul M) ?_
        filter_upwards [hw_bdd] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |w x| * |f x| * |g x| ≤ M * |f x| * |g x| := by gcongr
          _ = M * (|f x| * |g x|) := by ring
    _ = M * ∫ x in Ioo (0 : ℝ) 1, ‖f x‖ * ‖g x‖ := integral_const_mul _ _
    _ ≤ M * (‖f‖ * ‖g‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have heq : ∫ x in Ioo (0 : ℝ) 1, fn x * gn x =
            ∫ x in Ioo (0 : ℝ) 1, ‖f x‖ * ‖g x‖ := by
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp f).norm.coeFn_toLp,
            (Lp.memLp g).norm.coeFn_toLp] with x hxf hxg
          rw [hxf, hxg]
        rw [← heq, ← hfn_norm, ← hgn_norm]
        exact (le_abs_self _).trans (abs_integral_mul_le_norm_mul fn gn)
    _ = M * ‖f‖ * ‖g‖ := by ring

theorem exchange_aestronglyMeasurable (C : HeatExchangerCoeff) (j : Fin 6) :
    AEStronglyMeasurable (C.exchange j) mu01 :=
  (C.exchange_continuousOn j).aestronglyMeasurable measurableSet_Ioo

theorem exchange_ae_abs_le (C : HeatExchangerCoeff) (j : Fin 6) :
    ∀ᵐ x ∂mu01, |C.exchange j x| ≤ C.exchangeMax := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [abs_of_pos (C.exchange_pos j x hx)]
  exact C.le_exchangeMax j hx

theorem exchangeMax_pos (C : HeatExchangerCoeff) : 0 < C.exchangeMax :=
  C.exchangeMax_pos

/-- Gårding inequality for each regional bilinear form $a_\alpha$ on $\mathcal{V}_\alpha$. -/
theorem garding_formAlpha (C : HeatExchangerCoeff) :
    ∃ β γ : Region → ℝ, (∀ α, 0 < β α) ∧ (∀ α, 0 ≤ γ α) ∧
      ∀ (α : Region) (u : RegionSpace C α),
        β α * ‖u‖ ^ 2 ≤ formAlpha C α u u + γ α * ‖RegionSpace.toL2 u‖ ^ 2 := by
  let c := C.vNormMin
  have hc : 0 < c := C.vNormMin_pos
  let speedMax := max C.convFluid C.convGas
  have hsmax : 0 ≤ speedMax := le_trans C.convFluid_pos.le (le_max_left _ _)
  refine ⟨fun _ => (1 : ℝ) / 2, fun _ => speedMax ^ 2 / (2 * c),
    fun _ => by norm_num, fun _ => by positivity, fun α u => ?_⟩
  have hconv : |convectionSpeed C α| ≤ speedMax := by
    cases α with
    | f =>
      simp only [convectionSpeed, abs_of_pos C.convFluid_pos]
      exact le_max_left _ _
    | s =>
      simp only [convectionSpeed, abs_zero]
      exact hsmax
    | g =>
      simp only [convectionSpeed, abs_neg, abs_of_pos C.convGas_pos]
      exact le_max_right _ _
    | p =>
      simp only [convectionSpeed, abs_zero]
      exact hsmax
  have hint : |∫ x in Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value u.val.1 x| ≤
        ‖TauCeti.W1p.gradient u.val.1‖ * ‖TauCeti.W1p.value u.val.1‖ :=
    abs_integral_mul_le_norm_mul _ _
  have hgrad_sq : ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 ≤ ‖u.val‖ ^ 2 := by
    change ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 ≤ ‖u.val.1‖ ^ 2
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖TauCeti.W1p.value u.val.1‖]
  have hlow := RegionSpace.lower_norm_sq u
  have hgrad_u : c * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hgrad_sq hc.le).trans hlow
  have hyoung : speedMax * (‖TauCeti.W1p.gradient u.val.1‖ * ‖TauCeti.W1p.value u.val.1‖) ≤
      (c / 2) * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 +
        (speedMax ^ 2 / (2 * c)) * ‖TauCeti.W1p.value u.val.1‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt c * ‖TauCeti.W1p.gradient u.val.1‖ -
        (speedMax / Real.sqrt c) * ‖TauCeti.W1p.value u.val.1‖) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have hexp : (Real.sqrt c * ‖TauCeti.W1p.gradient u.val.1‖ -
        (speedMax / Real.sqrt c) * ‖TauCeti.W1p.value u.val.1‖) ^ 2 =
        c * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 +
          (speedMax ^ 2 / c) * ‖TauCeti.W1p.value u.val.1‖ ^ 2 -
          2 * speedMax * (‖TauCeti.W1p.gradient u.val.1‖ * ‖TauCeti.W1p.value u.val.1‖) := by
      calc (Real.sqrt c * ‖TauCeti.W1p.gradient u.val.1‖ -
            (speedMax / Real.sqrt c) * ‖TauCeti.W1p.value u.val.1‖) ^ 2
          = (Real.sqrt c ^ 2) * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 +
              (speedMax ^ 2 / Real.sqrt c ^ 2) * ‖TauCeti.W1p.value u.val.1‖ ^ 2 -
              2 * (Real.sqrt c * (speedMax / Real.sqrt c)) *
                (‖TauCeti.W1p.gradient u.val.1‖ * ‖TauCeti.W1p.value u.val.1‖) := by ring
        _ = c * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 +
              (speedMax ^ 2 / c) * ‖TauCeti.W1p.value u.val.1‖ ^ 2 -
              2 * speedMax * (‖TauCeti.W1p.gradient u.val.1‖ * ‖TauCeti.W1p.value u.val.1‖) := by
            rw [hsqrt]
            congr 2
            field_simp [hsqrt_ne]
    have hhalf1 : (c / 2) * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 =
        (1 / 2) * (c * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2) := by ring
    have hhalf2 : (speedMax ^ 2 / (2 * c)) * ‖TauCeti.W1p.value u.val.1‖ ^ 2 =
        (1 / 2) * ((speedMax ^ 2 / c) * ‖TauCeti.W1p.value u.val.1‖ ^ 2) := by ring
    rw [hexp] at hsq
    linarith
  have hterm : |convectionSpeed C α *
      ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value u.val.1 x| ≤
      (1 / 2) * ‖u‖ ^ 2 + (speedMax ^ 2 / (2 * c)) * ‖RegionSpace.toL2 u‖ ^ 2 := by
    rw [abs_mul, RegionSpace.toL2_apply]
    calc |convectionSpeed C α| *
          |∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value u.val.1 x|
        ≤ speedMax * (‖TauCeti.W1p.gradient u.val.1‖ * ‖TauCeti.W1p.value u.val.1‖) :=
          mul_le_mul hconv hint (abs_nonneg _) hsmax
      _ ≤ (c / 2) * ‖TauCeti.W1p.gradient u.val.1‖ ^ 2 +
            (speedMax ^ 2 / (2 * c)) * ‖TauCeti.W1p.value u.val.1‖ ^ 2 := hyoung
      _ ≤ (1 / 2) * ‖u‖ ^ 2 +
            (speedMax ^ 2 / (2 * c)) * ‖TauCeti.W1p.value u.val.1‖ ^ 2 := by linarith
  have habs := neg_abs_le (convectionSpeed C α *
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u.val.1 x * TauCeti.W1p.value u.val.1 x)
  dsimp only [formAlpha]
  rw [RegionSpace.inner_def, ← RegionSpace.norm_sq_eq]
  linarith

/-- Vector coercivity inequality `(4.7)` (`\label{e14}`) for the diagonal operator $\mathcal{A}$. -/
theorem coercivity_opA (C : HeatExchangerCoeff) :
    ∃ β γ : Region → ℝ, (∀ α, 0 < β α) ∧ (∀ α, 0 ≤ γ α) ∧
      ∀ u : RegionProd C,
        regionVecLe (fun α => β α * ‖u α‖ ^ 2)
          (opA C u u + fun α => γ α * ‖u α‖ ^ 2) := by
  obtain ⟨β, γ₀, hβ, hγ₀, hg⟩ := garding_formAlpha C
  let c := C.vNormMin
  have hc : 0 < c := C.vNormMin_pos
  refine ⟨β, fun α => γ₀ α * c⁻¹, hβ, fun α => mul_nonneg (hγ₀ α) (inv_nonneg.2 hc.le),
    fun u α => ?_⟩
  have hgu := hg α (u α)
  have hv_sq : ‖RegionSpace.toL2 (u α)‖ ^ 2 ≤ ‖(u α).val‖ ^ 2 := by
    rw [RegionSpace.toL2_apply]
    change ‖TauCeti.W1p.value (u α).val.1‖ ^ 2 ≤ ‖(u α).val.1‖ ^ 2
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖TauCeti.W1p.gradient (u α).val.1‖]
  have hlow := RegionSpace.lower_norm_sq (u α)
  have huc : ‖RegionSpace.toL2 (u α)‖ ^ 2 ≤ c⁻¹ * ‖u α‖ ^ 2 := by
    have hmul : c * ‖RegionSpace.toL2 (u α)‖ ^ 2 ≤ ‖u α‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hv_sq hc.le).trans hlow
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  have hmul_γ : γ₀ α * ‖RegionSpace.toL2 (u α)‖ ^ 2 ≤ γ₀ α * c⁻¹ * ‖u α‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left huc (hγ₀ α)
  dsimp only [opA, Pi.add_apply]
  linarith

/-- Componentwise bound `(4.8a)` (`\label{e16}`) for the coupling operator $\mathcal{K}$ on
$\mathbb{H}_2$ and $\mathcal{V}$. -/
theorem bound_opKH2 (C : HeatExchangerCoeff) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ φ : H2Space,
      regionVecLe (opKH2 C φ φ) (fun _ => M₁ * ‖φ‖ ^ 2) := by
  have hM0 : 0 ≤ C.exchangeMax := (exchangeMax_pos C).le
  refine ⟨2 * C.exchangeMax, mul_pos two_pos (exchangeMax_pos C), fun φ α => ?_⟩
  have hcomp_sq : ∀ β : Region, ‖φ β‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro β
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun i : Region => ‖φ i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
  have hprod : ∀ β₁ β₂ : Region, C.exchangeMax * ‖φ β₁‖ * ‖φ β₂‖ ≤ C.exchangeMax * ‖φ‖ ^ 2 := by
    intro β₁ β₂
    have hp : ‖φ β₁‖ * ‖φ β₂‖ ≤ ‖φ‖ ^ 2 := by
      have hsq : 0 ≤ (‖φ β₁‖ - ‖φ β₂‖) ^ 2 := sq_nonneg _
      have hexp : (‖φ β₁‖ - ‖φ β₂‖) ^ 2 =
          ‖φ β₁‖ ^ 2 + ‖φ β₂‖ ^ 2 - 2 * (‖φ β₁‖ * ‖φ β₂‖) := by ring
      have hb1 := hcomp_sq β₁
      have hb2 := hcomp_sq β₂
      rw [hexp] at hsq
      linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hM0
  have hnonneg : 0 ≤ C.exchangeMax * ‖φ‖ ^ 2 := mul_nonneg hM0 (sq_nonneg _)
  cases α with
  | f =>
    have hb := abs_weighted_l2_integral_le hM0
      (exchange_aestronglyMeasurable C 0) (exchange_ae_abs_le C 0) (φ .s) (φ .f)
    have h1 := le_abs_self (∫ x in Ioo (0 : ℝ) 1, C.exchange 0 x * φ .s x * φ .f x)
    have hp := hprod .s .f
    dsimp only [opKH2]
    linarith
  | s =>
    have h1 : Integrable (fun x => C.exchange 1 x * φ .f x * φ .s x) mu01 := by
      have hfg := (Lp.memLp (φ .f)).integrable_mul (Lp.memLp (φ .s))
      simpa [mul_assoc] using Integrable.bdd_mul hfg (exchange_aestronglyMeasurable C 1)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 1)
    have h2 : Integrable (fun x => C.exchange 2 x * φ .g x * φ .s x) mu01 := by
      have hfg := (Lp.memLp (φ .g)).integrable_mul (Lp.memLp (φ .s))
      simpa [mul_assoc] using Integrable.bdd_mul hfg (exchange_aestronglyMeasurable C 2)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 2)
    have heq : opKH2 C φ φ .s =
        (∫ x in Ioo (0 : ℝ) 1, C.exchange 1 x * φ .f x * φ .s x) +
          ∫ x in Ioo (0 : ℝ) 1, C.exchange 2 x * φ .g x * φ .s x := by
      rw [← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    have hb1 := abs_weighted_l2_integral_le hM0
      (exchange_aestronglyMeasurable C 1) (exchange_ae_abs_le C 1) (φ .f) (φ .s)
    have hb2 := abs_weighted_l2_integral_le hM0
      (exchange_aestronglyMeasurable C 2) (exchange_ae_abs_le C 2) (φ .g) (φ .s)
    have hp1 := hprod .f .s
    have hp2 := hprod .g .s
    have ha1 := le_abs_self (∫ x in Ioo (0 : ℝ) 1, C.exchange 1 x * φ .f x * φ .s x)
    have ha2 := le_abs_self (∫ x in Ioo (0 : ℝ) 1, C.exchange 2 x * φ .g x * φ .s x)
    rw [heq]
    linarith
  | g =>
    have h1 : Integrable (fun x => C.exchange 3 x * φ .s x * φ .g x) mu01 := by
      have hfg := (Lp.memLp (φ .s)).integrable_mul (Lp.memLp (φ .g))
      simpa [mul_assoc] using Integrable.bdd_mul hfg (exchange_aestronglyMeasurable C 3)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 3)
    have h2 : Integrable (fun x => C.exchange 4 x * φ .p x * φ .g x) mu01 := by
      have hfg := (Lp.memLp (φ .p)).integrable_mul (Lp.memLp (φ .g))
      simpa [mul_assoc] using Integrable.bdd_mul hfg (exchange_aestronglyMeasurable C 4)
        (by simpa [Real.norm_eq_abs] using exchange_ae_abs_le C 4)
    have heq : opKH2 C φ φ .g =
        (∫ x in Ioo (0 : ℝ) 1, C.exchange 3 x * φ .s x * φ .g x) +
          ∫ x in Ioo (0 : ℝ) 1, C.exchange 4 x * φ .p x * φ .g x := by
      rw [← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    have hb1 := abs_weighted_l2_integral_le hM0
      (exchange_aestronglyMeasurable C 3) (exchange_ae_abs_le C 3) (φ .s) (φ .g)
    have hb2 := abs_weighted_l2_integral_le hM0
      (exchange_aestronglyMeasurable C 4) (exchange_ae_abs_le C 4) (φ .p) (φ .g)
    have hp1 := hprod .s .g
    have hp2 := hprod .p .g
    have ha1 := le_abs_self (∫ x in Ioo (0 : ℝ) 1, C.exchange 3 x * φ .s x * φ .g x)
    have ha2 := le_abs_self (∫ x in Ioo (0 : ℝ) 1, C.exchange 4 x * φ .p x * φ .g x)
    rw [heq]
    linarith
  | p =>
    have hb := abs_weighted_l2_integral_le hM0
      (exchange_aestronglyMeasurable C 5) (exchange_ae_abs_le C 5) (φ .g) (φ .p)
    have h1 := le_abs_self (∫ x in Ioo (0 : ℝ) 1, C.exchange 5 x * φ .g x * φ .p x)
    have hp := hprod .g .p
    dsimp only [opKH2]
    linarith

/-- Componentwise bound `(4.8a)` (`\label{e16}`) for `opK` on $\mathcal{V}$. -/
theorem bound_opK (C : HeatExchangerCoeff) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ u : RegionProd C,
      regionVecLe (opK C u u) (fun _ => M₁ * ‖embedV C u‖ ^ 2) := by
  obtain ⟨M₁, hM₁, hb⟩ := bound_opKH2 C
  exact ⟨M₁, hM₁, fun u => hb (embedV C u)⟩

/-- Componentwise bound `(4.8b)` (`\label{e16}`) for $\mathcal{L}(\mathbb{S}, \mathbf{u})$ via
Cauchy-Schwarz and Young's inequality. -/
theorem bound_opL :
    ∃ M₂ M₃ : ℝ, 0 < M₂ ∧ 0 < M₃ ∧ ∀ (S φ : H2Space),
      regionVecLe (opL S φ) (fun α => M₂ * ‖φ α‖ ^ 2 + M₃ * ‖S α‖ ^ 2) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun S φ α => ?_⟩
  have hcs : opL S φ α ≤ ‖S α‖ * ‖φ α‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm (S α) (φ α))
  have hsq : 0 ≤ (‖S α‖ - ‖φ α‖) ^ 2 := sq_nonneg _
  have hexp : (‖S α‖ - ‖φ α‖) ^ 2 = ‖S α‖ ^ 2 + ‖φ α‖ ^ 2 - 2 * (‖S α‖ * ‖φ α‖) := by ring
  rw [hexp] at hsq
  linarith

end Papers.arxiv_2505_06623
