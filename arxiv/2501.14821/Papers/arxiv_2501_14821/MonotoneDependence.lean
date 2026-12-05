module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio Diaz, Jesus Ildefonso Diaz, "A
   bang-bang optimal control for a nonlinear system modeling the Gate Control Theory of Pain",
   arXiv:2501.14821, https://arxiv.org/abs/2501.14821. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_14821/README.md.
-/

public import Papers.arxiv_2501_14821.StationaryAndStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gate Control Theory of Pain: Monotone Dependence of Stationary Potentials

This module formalizes the second half of Section 3 (`lema:variacionVtVi`, Proposition
`prop:variationVtparameters`, Remarks `obser:Vtxl` and `obser:Vtfe`, Proposition
`prop:variationVtphi`, Proposition `prop:Vi`, and Remark `obser:Vi`) of Gregorio Díaz and
Jesús Ildefonso Díaz, *"A bang-bang optimal control for a nonlinear system modeling the Gate
Control Theory of Pain"* (`arXiv:2501.14821`), in Lean under standard Lean axioms.

## Main declarations

* `sub_eq_of_monotone_pair`, `statPair_sub_eq_of_slope`, `statPair_sub_eq_of_gt_threshold`:
  difference identities for the stationary equilibrium system (`lema:variacionVtVi`, repairing the
  sign error in `eq:variacionVi`).
* `withAlpha`, `withXl`, `withFE`, `withVarphi`: parameter and response-function modifiers with
  admissibility preservation lemmas.
* `strictMonoOn_gST_add_responseE`, `statVT_strictMonoOn_xs`, `statVT_monotoneOn_xs`,
  `statVT_sub_posPart_le`: monotonicity and positive-part estimate of `V_T(∞)` in `x_s`
  (`prop:variationVtparameters` part (a), `eq:Vtxs`).
* `statVT_le_of_alpha_le`, `statVT_antitoneOn_alpha`, `statVT_sub_negPart_le_twoVar`,
  `statVT_sub_negPart_le_of_lip`: antitone dependence of `V_T(∞)` on `\alpha_{cI}` and
  two-variable / Lipschitz negative-part bounds (`prop:variationVtparameters` part (b), repaired
  `eq:Vtaci`).
* `statVT_sub_xl`, `statVT_sub_xl_of_gt_threshold`, `statVT_sub_fE`,
  `statVT_sub_fE_of_gt_threshold`, `statVT_le_of_fE_le`: dependence of `V_T(∞)` on `x_l` and `f_E`
  (`obser:Vtxl`, `obser:Vtfe`).
* `statVT_le_of_varphi_le`, `statVT_lt_of_varphi_lt`: opposite-sense monotonicity of `V_T(∞)` in
  `\varphi` (`prop:variationVtphi`).
* `statVI_le_of_alpha_le`, `statVI_monotoneOn_alpha`, `statVI_sub_posPart_le`,
  `statVI_sub_xs_eq`, `statVI_sub_xs_eq_of_gt_threshold`, `statVI_monotoneOn_xs`: monotone
  dependence of `V_I(∞)` on `\alpha_{cI}` and `x_s` (`prop:Vi` and repaired `obser:Vi`).

## Source correspondence

* Lemma 1 (`lema:variacionVtVi`, `eq:variacionVi`, `eq:variacionVt`):
  `sub_eq_of_monotone_pair`, `statPair_sub_eq_of_slope`, `statPair_sub_eq_of_gt_threshold`.
* Proposition 1 (`prop:variationVtparameters`, `eq:Vtxs`, `eq:Vtaci`):
  `statVT_strictMonoOn_xs`, `statVT_monotoneOn_xs`, `statVT_sub_posPart_le`,
  `statVT_antitoneOn_alpha`, `statVT_sub_negPart_le_twoVar`, `statVT_sub_negPart_le_of_lip`.
* Remarks `obser:Vtxl` & `obser:Vtfe`:
  `statVT_sub_xl`, `statVT_sub_xl_of_gt_threshold`, `statVT_sub_fE`,
  `statVT_sub_fE_of_gt_threshold`, `statVT_le_of_fE_le`.
* Proposition 2 (`prop:variationVtphi`): `statVT_le_of_varphi_le`, `statVT_lt_of_varphi_lt`.
* Proposition 3 (`prop:Vi`, `eq:Viaci`) & Remark `obser:Vi`:
  `statVI_monotoneOn_alpha`, `statVI_sub_posPart_le`, `statVI_sub_xs_eq`,
  `statVI_sub_xs_eq_of_gt_threshold`, `statVI_monotoneOn_xs`, `strictMonoOn_gST_add_responseE`.

## Formalization Notes

See `Papers/arxiv_2501_14821/README.md` for the sign repair in `eq:variacionVi` and Proposition 3
part (b), the two-variable supremum (with `BddAbove` and above-threshold hypotheses) in
`eq:Vtaci`, and strict monotonicity of `x_s ↦ g_{sT}(x_s) + G_E(V_{E0} + g_{sE}(x_s))`.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. Two-equation monotone difference identities -/

section DifferenceIdentities

/-- General secant-slope difference identities for two solutions of a coupled monotone pair
`vI - G_T(vT) = cI` and `G_I(vI) + vT = rhsT`. -/
theorem sub_eq_of_monotone_pair {GI GT : ℝ → ℝ} (hGI : Monotone GI) (hGT : Monotone GT)
    {vI vIh vT vTh cI cIh rhsT rhsTh : ℝ}
    (h1 : vI - GT vT = cI) (h2 : GI vI + vT = rhsT)
    (h1h : vIh - GT vTh = cIh) (h2h : GI vIh + vTh = rhsTh) :
    ∃ kI kT : ℝ, 0 ≤ kI ∧ 0 ≤ kT ∧
      kI * (vI - vIh) = GI vI - GI vIh ∧
      kT * (vT - vTh) = GT vT - GT vTh ∧
      vI - vIh = ((cI - cIh) + kT * (rhsT - rhsTh)) / (1 + kI * kT) ∧
      vT - vTh = ((rhsT - rhsTh) - kI * (cI - cIh)) / (1 + kI * kT) := by
  classical
  let kI : ℝ := if vI = vIh then 0 else (GI vI - GI vIh) / (vI - vIh)
  let kT : ℝ := if vT = vTh then 0 else (GT vT - GT vTh) / (vT - vTh)
  have hkI_nn : 0 ≤ kI := by
    dsimp only [kI]
    split_ifs with h
    · exact le_rfl
    · rcases lt_or_gt_of_ne h with hlt | hlt
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hGI hlt.le)) (sub_nonpos.mpr hlt.le)
      · exact div_nonneg (sub_nonneg.mpr (hGI hlt.le)) (sub_nonneg.mpr hlt.le)
  have hkT_nn : 0 ≤ kT := by
    dsimp only [kT]
    split_ifs with h
    · exact le_rfl
    · rcases lt_or_gt_of_ne h with hlt | hlt
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hGT hlt.le)) (sub_nonpos.mpr hlt.le)
      · exact div_nonneg (sub_nonneg.mpr (hGT hlt.le)) (sub_nonneg.mpr hlt.le)
  have hkI_mul : kI * (vI - vIh) = GI vI - GI vIh := by
    dsimp only [kI]
    split_ifs with h
    · subst h; simp
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hkT_mul : kT * (vT - vTh) = GT vT - GT vTh := by
    dsimp only [kT]
    split_ifs with h
    · subst h; simp
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hden : 0 < 1 + kI * kT := by positivity
  refine ⟨kI, kT, hkI_nn, hkT_nn, hkI_mul, hkT_mul, ?_, ?_⟩
  · rw [eq_div_iff hden.ne']
    calc (vI - vIh) * (1 + kI * kT)
      _ = (vI - vIh) + kT * (kI * (vI - vIh)) := by ring
      _ = (vI - vIh) + kT * (GI vI - GI vIh) := by rw [hkI_mul]
      _ = ((vI - GT vT) - (vIh - GT vTh)) + (GT vT - GT vTh) +
            kT * ((GI vI + vT) - (GI vIh + vTh) - (vT - vTh)) := by ring
      _ = (cI - cIh) + kT * (rhsT - rhsTh) + (GT vT - GT vTh - kT * (vT - vTh)) := by
            rw [h1, h1h, h2, h2h]; ring
      _ = (cI - cIh) + kT * (rhsT - rhsTh) := by rw [hkT_mul]; ring
  · rw [eq_div_iff hden.ne']
    calc (vT - vTh) * (1 + kI * kT)
      _ = (vT - vTh) + kI * (kT * (vT - vTh)) := by ring
      _ = (vT - vTh) + kI * (GT vT - GT vTh) := by rw [hkT_mul]
      _ = ((GI vI + vT) - (GI vIh + vTh)) - (GI vI - GI vIh) -
            kI * ((vI - GT vT) - (vIh - GT vTh) - (vI - vIh)) := by ring
      _ = (rhsT - rhsTh) - kI * (cI - cIh) - (GI vI - GI vIh - kI * (vI - vIh)) := by
            rw [h1, h1h, h2, h2h]; ring
      _ = (rhsT - rhsTh) - kI * (cI - cIh) := by rw [hkI_mul]; ring

/-- Unconditional secant-slope difference identities for the stationary response pair
`(responseI p, responseT p)`. -/
theorem statPair_sub_eq_of_slope (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {vI vIh vT vTh cI cIh rhsT rhsTh : ℝ}
    (h1 : vI - responseT p vT = cI) (h2 : responseI p vI + vT = rhsT)
    (h1h : vIh - responseT p vTh = cIh) (h2h : responseI p vIh + vTh = rhsTh) :
    ∃ kI kT : ℝ, 0 ≤ kI ∧ 0 ≤ kT ∧
      kI * (vI - vIh) = responseI p vI - responseI p vIh ∧
      kT * (vT - vTh) = responseT p vT - responseT p vTh ∧
      vI - vIh = ((cI - cIh) + kT * (rhsT - rhsTh)) / (1 + kI * kT) ∧
      vT - vTh = ((rhsT - rhsTh) - kI * (cI - cIh)) / (1 + kI * kT) :=
  sub_eq_of_monotone_pair (monotone_responseI p) (monotone_responseT p) h1 h2 h1h h2h

private lemma exists_deriv_eq_slope_of_gt {f : ℝ → ℝ} {vu a b : ℝ}
    (hf_cont : Continuous f)
    (hf_deriv : ∀ x, vu < x → HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x)
    (ha : vu < a) (hb : vu < b) :
    ∃ θ ∈ Set.Icc (min a b) (max a b),
      vu < θ ∧ 0 ≤ deriv f θ ∧ deriv f θ * (a - b) = f a - f b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hslope :
        ∃ θ ∈ Ioo a b, deriv f θ = (f b - f a) / (b - a) :=
      exists_hasDerivAt_eq_slope f (deriv f) hlt hf_cont.continuousOn
        fun x hx ↦ (hf_deriv x (ha.trans hx.1)).1
    obtain ⟨θ, hθ, hθ_eq⟩ := hslope
    have hθ_gt : vu < θ := ha.trans hθ.1
    refine ⟨θ, ⟨(min_le_left a b).trans hθ.1.le, hθ.2.le.trans (le_max_right a b)⟩,
      hθ_gt, (hf_deriv θ hθ_gt).2, ?_⟩
    rw [hθ_eq, show a - b = -(b - a) by ring, mul_neg,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    ring
  · exact ⟨a, ⟨min_le_left a a, le_max_left a a⟩, ha, (hf_deriv a ha).2, by ring⟩
  · have hslope :
        ∃ θ ∈ Ioo b a, deriv f θ = (f a - f b) / (a - b) :=
      exists_hasDerivAt_eq_slope f (deriv f) hgt hf_cont.continuousOn
        fun x hx ↦ (hf_deriv x (hb.trans hx.1)).1
    obtain ⟨θ, hθ, hθ_eq⟩ := hslope
    have hθ_gt : vu < θ := hb.trans hθ.1
    refine ⟨θ, ⟨(min_le_right a b).trans hθ.1.le, hθ.2.le.trans (le_max_left a b)⟩,
      hθ_gt, (hf_deriv θ hθ_gt).2, ?_⟩
    rw [hθ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]

/-- Mean-value derivative difference identities for the stationary response pair above the firing
thresholds `p.vuI` and `p.vuT`. -/
theorem statPair_sub_eq_of_gt_threshold (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {vI vIh vT vTh cI cIh rhsT rhsTh : ℝ}
    (h1 : vI - responseT p vT = cI) (h2 : responseI p vI + vT = rhsT)
    (h1h : vIh - responseT p vTh = cIh) (h2h : responseI p vIh + vTh = rhsTh)
    (hvI : p.vuI < vI) (hvIh : p.vuI < vIh) (hvT : p.vuT < vT) (hvTh : p.vuT < vTh) :
    ∃ θI ∈ Set.Icc (min vI vIh) (max vI vIh),
      ∃ θT ∈ Set.Icc (min vT vTh) (max vT vTh),
        p.vuI < θI ∧ p.vuT < θT ∧
        0 ≤ deriv (responseI p) θI ∧ 0 ≤ deriv (responseT p) θT ∧
        vI - vIh = ((cI - cIh) + deriv (responseT p) θT * (rhsT - rhsTh)) /
          (1 + deriv (responseI p) θI * deriv (responseT p) θT) ∧
        vT - vTh = ((rhsT - rhsTh) - deriv (responseI p) θI * (cI - cIh)) /
          (1 + deriv (responseI p) θI * deriv (responseT p) θT) := by
  obtain ⟨θI, hθI_mem, hθI_gt, hdI_nn, hdI_mul⟩ := exists_deriv_eq_slope_of_gt
    (continuous_responseI p) (fun x hx ↦ hasDerivAt_responseI_of_ne p hx.ne') hvI hvIh
  obtain ⟨θT, hθT_mem, hθT_gt, hdT_nn, hdT_mul⟩ := exists_deriv_eq_slope_of_gt
    (continuous_responseT p) (fun x hx ↦ hasDerivAt_responseT_of_ne p hx.ne') hvT hvTh
  have hden : 0 < 1 + deriv (responseI p) θI * deriv (responseT p) θT := by positivity
  refine ⟨θI, hθI_mem, θT, hθT_mem, hθI_gt, hθT_gt, hdI_nn, hdT_nn, ?_, ?_⟩
  · rw [eq_div_iff hden.ne']
    calc (vI - vIh) * (1 + deriv (responseI p) θI * deriv (responseT p) θT)
      _ = (vI - vIh) + deriv (responseT p) θT * (deriv (responseI p) θI * (vI - vIh)) := by ring
      _ = (vI - vIh) + deriv (responseT p) θT * (responseI p vI - responseI p vIh) := by
            rw [hdI_mul]
      _ = ((vI - responseT p vT) - (vIh - responseT p vTh)) +
            (responseT p vT - responseT p vTh) +
            deriv (responseT p) θT *
              ((responseI p vI + vT) - (responseI p vIh + vTh) - (vT - vTh)) := by ring
      _ = (cI - cIh) + deriv (responseT p) θT * (rhsT - rhsTh) +
            (responseT p vT - responseT p vTh - deriv (responseT p) θT * (vT - vTh)) := by
            rw [h1, h1h, h2, h2h]; ring
      _ = (cI - cIh) + deriv (responseT p) θT * (rhsT - rhsTh) := by rw [hdT_mul]; ring
  · rw [eq_div_iff hden.ne']
    calc (vT - vTh) * (1 + deriv (responseI p) θI * deriv (responseT p) θT)
      _ = (vT - vTh) + deriv (responseI p) θI * (deriv (responseT p) θT * (vT - vTh)) := by ring
      _ = (vT - vTh) + deriv (responseI p) θI * (responseT p vT - responseT p vTh) := by
            rw [hdT_mul]
      _ = ((responseI p vI + vT) - (responseI p vIh + vTh)) - (responseI p vI - responseI p vIh) -
            deriv (responseI p) θI *
              ((vI - responseT p vT) - (vIh - responseT p vTh) - (vI - vIh)) := by ring
      _ = (rhsT - rhsTh) - deriv (responseI p) θI * (cI - cIh) -
            (responseI p vI - responseI p vIh - deriv (responseI p) θI * (vI - vIh)) := by
            rw [h1, h1h, h2, h2h]; ring
      _ = (rhsT - rhsTh) - deriv (responseI p) θI * (cI - cIh) := by rw [hdI_mul]; ring

end DifferenceIdentities

/-! ### 2. Parameter and response-function modification constructors -/

section ParameterModifiers

/-- Replace the cognitive control weight `\alpha_{cI}` of a `GateControlSystem`. -/
@[expose] def withAlpha (p : GateControlSystem) (α : ℝ) : GateControlSystem :=
  { p with alphaCI := α }

/-- Definitional unfolding of `withAlpha`. -/
theorem withAlpha_def (p : GateControlSystem) (α : ℝ) :
    withAlpha p α = { p with alphaCI := α } := rfl

/-- Cognitive control weight of `withAlpha p α`. -/
@[simp]
theorem withAlpha_alphaCI (p : GateControlSystem) (α : ℝ) : (withAlpha p α).alphaCI = α := rfl

private lemma isAdmissibleGateSystem_modify (p q : GateControlSystem)
    [hp : IsAdmissibleGateSystem p]
    (htauE : q.tauE = p.tauE) (htauI : q.tauI = p.tauI) (htauT : q.tauT = p.tauT)
    (hvuI : q.vuI = p.vuI) (hvuT : q.vuT = p.vuT)
    (hfI : q.fI = p.fI) (hfT : q.fT = p.fT)
    (hgSE : q.gSE = p.gSE) (hgST : q.gST = p.gST) (hgLI : q.gLI = p.gLI) (hgLT : q.gLT = p.gLT)
    (hgDI : q.gDI = p.gDI) (hgCI : q.gCI = p.gCI) (hgET : q.gET = p.gET) (hgIT : q.gIT = p.gIT)
    (hpsi : q.psi = p.psi)
    (hα : q.alphaCI ∈ Set.Icc (-1 : ℝ) 1) (hxl : 0 ≤ q.xl)
    (hfE : IsAdmissibleFiringRate q.fE q.vuE) (hφ : IsAdmissibleControlResponse q.varphi) :
    IsAdmissibleGateSystem q where
  tauE_pos := htauE ▸ hp.tauE_pos
  tauI_pos := htauI ▸ hp.tauI_pos
  tauT_pos := htauT ▸ hp.tauT_pos
  alphaCI_mem := hα
  xl_nonneg := hxl
  fE_adm := hfE
  fI_adm := hfI ▸ hvuI ▸ hp.fI_adm
  fT_adm := hfT ▸ hvuT ▸ hp.fT_adm
  gSE_adm := hgSE ▸ hp.gSE_adm
  gST_adm := hgST ▸ hp.gST_adm
  gLI_adm := hgLI ▸ hp.gLI_adm
  gLT_adm := hgLT ▸ hp.gLT_adm
  gDI_adm := hgDI ▸ hp.gDI_adm
  gCI_adm := hgCI ▸ hp.gCI_adm
  gET_adm := hgET ▸ hp.gET_adm
  gIT_adm := hgIT ▸ hp.gIT_adm
  varphi_adm := hφ
  psi_adm := hpsi ▸ hp.psi_adm

/-- Admissibility of `withAlpha p α` whenever `α ∈ [-1, 1]`. -/
theorem isAdmissibleGateSystem_withAlpha (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) : IsAdmissibleGateSystem (withAlpha p α) :=
  isAdmissibleGateSystem_modify p (withAlpha p α) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl hα hp.xl_nonneg hp.fE_adm hp.varphi_adm

/-- Invariance of `responseE` under `withAlpha`. -/
theorem responseE_withAlpha (p : GateControlSystem) (α : ℝ) :
    responseE (withAlpha p α) = responseE p := rfl

/-- Invariance of `responseI` under `withAlpha`. -/
theorem responseI_withAlpha (p : GateControlSystem) (α : ℝ) :
    responseI (withAlpha p α) = responseI p := rfl

/-- Invariance of `responseT` under `withAlpha`. -/
theorem responseT_withAlpha (p : GateControlSystem) (α : ℝ) :
    responseT (withAlpha p α) = responseT p := rfl

/-- Invariance of `constCT` under `withAlpha`. -/
theorem constCT_withAlpha (p : GateControlSystem) (α xs : ℝ) :
    constCT (withAlpha p α) xs = constCT p xs := rfl

/-- Invariance of `statVE` under `withAlpha`. -/
theorem statVE_withAlpha (p : GateControlSystem) (α xs : ℝ) :
    statVE (withAlpha p α) xs = statVE p xs := rfl

/-- Formula for `constCI (withAlpha p α)`. -/
theorem constCI_withAlpha (p : GateControlSystem) (α : ℝ) :
    constCI (withAlpha p α) = p.vI0 + p.gLI p.xl + α * p.gCI (p.psi p.xl) := rfl

/-- Replace the large-fiber firing frequency `x_l` of a `GateControlSystem`. -/
@[expose] def withXl (p : GateControlSystem) (xl : ℝ) : GateControlSystem :=
  { p with xl := xl }

/-- Definitional unfolding of `withXl`. -/
theorem withXl_def (p : GateControlSystem) (xl : ℝ) :
    withXl p xl = { p with xl := xl } := rfl

/-- Large-fiber frequency of `withXl p xl`. -/
@[simp]
theorem withXl_xl (p : GateControlSystem) (xl : ℝ) : (withXl p xl).xl = xl := rfl

/-- Admissibility of `withXl p xl` whenever `0 ≤ xl`. -/
theorem isAdmissibleGateSystem_withXl (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {xl : ℝ} (hxl : 0 ≤ xl) : IsAdmissibleGateSystem (withXl p xl) :=
  isAdmissibleGateSystem_modify p (withXl p xl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl hp.alphaCI_mem hxl hp.fE_adm hp.varphi_adm

/-- Invariance of `responseE` under `withXl`. -/
theorem responseE_withXl (p : GateControlSystem) (xl : ℝ) :
    responseE (withXl p xl) = responseE p := rfl

/-- Invariance of `responseI` under `withXl`. -/
theorem responseI_withXl (p : GateControlSystem) (xl : ℝ) :
    responseI (withXl p xl) = responseI p := rfl

/-- Invariance of `responseT` under `withXl`. -/
theorem responseT_withXl (p : GateControlSystem) (xl : ℝ) :
    responseT (withXl p xl) = responseT p := rfl

/-- Invariance of `statVE` under `withXl`. -/
theorem statVE_withXl (p : GateControlSystem) (xl xs : ℝ) :
    statVE (withXl p xl) xs = statVE p xs := rfl

/-- Formula for `constCI (withXl p xl)`. -/
theorem constCI_withXl (p : GateControlSystem) (xl : ℝ) :
    constCI (withXl p xl) = p.vI0 + p.gLI xl + p.alphaCI * p.gCI (p.psi xl) := rfl

/-- Formula for `constCT (withXl p xl) xs`. -/
theorem constCT_withXl (p : GateControlSystem) (xl xs : ℝ) :
    constCT (withXl p xl) xs = p.vT0 + p.gST xs + p.gLT xl := rfl

/-- Replace the excitatory firing-rate function `f_E` of a `GateControlSystem`. -/
@[expose] def withFE (p : GateControlSystem) (fE' : ℝ → ℝ) : GateControlSystem :=
  { p with fE := fE' }

/-- Definitional unfolding of `withFE`. -/
theorem withFE_def (p : GateControlSystem) (fE' : ℝ → ℝ) :
    withFE p fE' = { p with fE := fE' } := rfl

/-- Excitatory firing rate of `withFE p fE'`. -/
@[simp]
theorem withFE_fE (p : GateControlSystem) (fE' : ℝ → ℝ) : (withFE p fE').fE = fE' := rfl

/-- Admissibility of `withFE p fE'` whenever `fE'` is an admissible firing rate at `p.vuE`. -/
theorem isAdmissibleGateSystem_withFE (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {fE' : ℝ → ℝ} (hfE' : IsAdmissibleFiringRate fE' p.vuE) :
    IsAdmissibleGateSystem (withFE p fE') :=
  isAdmissibleGateSystem_modify p (withFE p fE') rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl hp.alphaCI_mem hp.xl_nonneg hfE' hp.varphi_adm

/-- Invariance of `responseI` under `withFE`. -/
theorem responseI_withFE (p : GateControlSystem) (fE' : ℝ → ℝ) :
    responseI (withFE p fE') = responseI p := rfl

/-- Invariance of `responseT` under `withFE`. -/
theorem responseT_withFE (p : GateControlSystem) (fE' : ℝ → ℝ) :
    responseT (withFE p fE') = responseT p := rfl

/-- Invariance of `constCI` under `withFE`. -/
theorem constCI_withFE (p : GateControlSystem) (fE' : ℝ → ℝ) :
    constCI (withFE p fE') = constCI p := rfl

/-- Invariance of `constCT` under `withFE`. -/
theorem constCT_withFE (p : GateControlSystem) (fE' : ℝ → ℝ) (xs : ℝ) :
    constCT (withFE p fE') xs = constCT p xs := rfl

/-- Invariance of `statVE` under `withFE`. -/
theorem statVE_withFE (p : GateControlSystem) (fE' : ℝ → ℝ) (xs : ℝ) :
    statVE (withFE p fE') xs = statVE p xs := rfl

/-- Evaluation formula for `responseE (withFE p fE')`. -/
theorem responseE_withFE_apply (p : GateControlSystem) (fE' : ℝ → ℝ) (v : ℝ) :
    responseE (withFE p fE') v = p.gET (fE' v) := rfl

/-- Replace the descending control response `\varphi` of a `GateControlSystem`. -/
@[expose] def withVarphi (p : GateControlSystem) (φ' : ℝ → ℝ) : GateControlSystem :=
  { p with varphi := φ' }

/-- Definitional unfolding of `withVarphi`. -/
theorem withVarphi_def (p : GateControlSystem) (φ' : ℝ → ℝ) :
    withVarphi p φ' = { p with varphi := φ' } := rfl

/-- Descending control response of `withVarphi p φ'`. -/
@[simp]
theorem withVarphi_varphi (p : GateControlSystem) (φ' : ℝ → ℝ) :
    (withVarphi p φ').varphi = φ' := rfl

/-- Admissibility of `withVarphi p φ'` whenever `φ'` is an admissible control response. -/
theorem isAdmissibleGateSystem_withVarphi (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {φ' : ℝ → ℝ} (hφ' : IsAdmissibleControlResponse φ') :
    IsAdmissibleGateSystem (withVarphi p φ') :=
  isAdmissibleGateSystem_modify p (withVarphi p φ') rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hp.alphaCI_mem hp.xl_nonneg hp.fE_adm hφ'

/-- Invariance of `responseE` under `withVarphi`. -/
theorem responseE_withVarphi (p : GateControlSystem) (φ' : ℝ → ℝ) :
    responseE (withVarphi p φ') = responseE p := rfl

/-- Invariance of `responseI` under `withVarphi`. -/
theorem responseI_withVarphi (p : GateControlSystem) (φ' : ℝ → ℝ) :
    responseI (withVarphi p φ') = responseI p := rfl

/-- Invariance of `constCI` under `withVarphi`. -/
theorem constCI_withVarphi (p : GateControlSystem) (φ' : ℝ → ℝ) :
    constCI (withVarphi p φ') = constCI p := rfl

/-- Invariance of `constCT` under `withVarphi`. -/
theorem constCT_withVarphi (p : GateControlSystem) (φ' : ℝ → ℝ) (xs : ℝ) :
    constCT (withVarphi p φ') xs = constCT p xs := rfl

/-- Invariance of `statVE` under `withVarphi`. -/
theorem statVE_withVarphi (p : GateControlSystem) (φ' : ℝ → ℝ) (xs : ℝ) :
    statVE (withVarphi p φ') xs = statVE p xs := rfl

/-- Evaluation formula for `responseT (withVarphi p φ')`. -/
theorem responseT_withVarphi_apply (p : GateControlSystem) (φ' : ℝ → ℝ) (v : ℝ) :
    responseT (withVarphi p φ') v = p.gDI (φ' (p.fT v)) := rfl

private lemma statPair_sub_eq_of_same_responses (p p₁ p₂ : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] [hp₁ : IsAdmissibleGateSystem p₁]
    [hp₂ : IsAdmissibleGateSystem p₂]
    (hI₁ : responseI p₁ = responseI p) (hT₁ : responseT p₁ = responseT p)
    (hI₂ : responseI p₂ = responseI p) (hT₂ : responseT p₂ = responseT p)
    (xs₁ xs₂ : ℝ) :
    ∃ kI kT : ℝ, 0 ≤ kI ∧ 0 ≤ kT ∧
      kI * (statVI p₁ xs₁ - statVI p₂ xs₂) =
        responseI p (statVI p₁ xs₁) - responseI p (statVI p₂ xs₂) ∧
      kT * (statVT p₁ xs₁ - statVT p₂ xs₂) =
        responseT p (statVT p₁ xs₁) - responseT p (statVT p₂ xs₂) ∧
      statVI p₁ xs₁ - statVI p₂ xs₂ =
        ((constCI p₁ - constCI p₂) +
          kT * ((constCT p₁ xs₁ + responseE p₁ (statVE p₁ xs₁)) -
            (constCT p₂ xs₂ + responseE p₂ (statVE p₂ xs₂)))) / (1 + kI * kT) ∧
      statVT p₁ xs₁ - statVT p₂ xs₂ =
        (((constCT p₁ xs₁ + responseE p₁ (statVE p₁ xs₁)) -
            (constCT p₂ xs₂ + responseE p₂ (statVE p₂ xs₂))) -
          kI * (constCI p₁ - constCI p₂)) / (1 + kI * kT) := by
  have h1 : statVI p₁ xs₁ - responseT p (statVT p₁ xs₁) = constCI p₁ := by
    rw [statVI_apply, hT₁]; ring
  have h2 : responseI p (statVI p₁ xs₁) + statVT p₁ xs₁ =
      constCT p₁ xs₁ + responseE p₁ (statVE p₁ xs₁) := by
    rw [← hI₁, statVI_apply, add_comm, statVT_add_responseI]
  have h1h : statVI p₂ xs₂ - responseT p (statVT p₂ xs₂) = constCI p₂ := by
    rw [statVI_apply, hT₂]; ring
  have h2h : responseI p (statVI p₂ xs₂) + statVT p₂ xs₂ =
      constCT p₂ xs₂ + responseE p₂ (statVE p₂ xs₂) := by
    rw [← hI₂, statVI_apply, add_comm, statVT_add_responseI]
  exact statPair_sub_eq_of_slope p h1 h2 h1h h2h

private lemma statPair_sub_eq_of_same_responses_gt (p p₁ p₂ : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] [hp₁ : IsAdmissibleGateSystem p₁]
    [hp₂ : IsAdmissibleGateSystem p₂]
    (hI₁ : responseI p₁ = responseI p) (hT₁ : responseT p₁ = responseT p)
    (hI₂ : responseI p₂ = responseI p) (hT₂ : responseT p₂ = responseT p)
    (xs₁ xs₂ : ℝ)
    (hvI₁ : p.vuI < statVI p₁ xs₁) (hvI₂ : p.vuI < statVI p₂ xs₂)
    (hvT₁ : p.vuT < statVT p₁ xs₁) (hvT₂ : p.vuT < statVT p₂ xs₂) :
    ∃ θI ∈ Set.Icc (min (statVI p₁ xs₁) (statVI p₂ xs₂)) (max (statVI p₁ xs₁) (statVI p₂ xs₂)),
      ∃ θT ∈ Set.Icc (min (statVT p₁ xs₁) (statVT p₂ xs₂)) (max (statVT p₁ xs₁) (statVT p₂ xs₂)),
        p.vuI < θI ∧ p.vuT < θT ∧
        0 ≤ deriv (responseI p) θI ∧ 0 ≤ deriv (responseT p) θT ∧
        statVI p₁ xs₁ - statVI p₂ xs₂ =
          ((constCI p₁ - constCI p₂) +
            deriv (responseT p) θT * ((constCT p₁ xs₁ + responseE p₁ (statVE p₁ xs₁)) -
              (constCT p₂ xs₂ + responseE p₂ (statVE p₂ xs₂)))) /
            (1 + deriv (responseI p) θI * deriv (responseT p) θT) ∧
        statVT p₁ xs₁ - statVT p₂ xs₂ =
          (((constCT p₁ xs₁ + responseE p₁ (statVE p₁ xs₁)) -
              (constCT p₂ xs₂ + responseE p₂ (statVE p₂ xs₂))) -
            deriv (responseI p) θI * (constCI p₁ - constCI p₂)) /
            (1 + deriv (responseI p) θI * deriv (responseT p) θT) := by
  have h1 : statVI p₁ xs₁ - responseT p (statVT p₁ xs₁) = constCI p₁ := by
    rw [statVI_apply, hT₁]; ring
  have h2 : responseI p (statVI p₁ xs₁) + statVT p₁ xs₁ =
      constCT p₁ xs₁ + responseE p₁ (statVE p₁ xs₁) := by
    rw [← hI₁, statVI_apply, add_comm, statVT_add_responseI]
  have h1h : statVI p₂ xs₂ - responseT p (statVT p₂ xs₂) = constCI p₂ := by
    rw [statVI_apply, hT₂]; ring
  have h2h : responseI p (statVI p₂ xs₂) + statVT p₂ xs₂ =
      constCT p₂ xs₂ + responseE p₂ (statVE p₂ xs₂) := by
    rw [← hI₂, statVI_apply, add_comm, statVT_add_responseI]
  exact statPair_sub_eq_of_gt_threshold p h1 h2 h1h h2h hvI₁ hvI₂ hvT₁ hvT₂

end ParameterModifiers

/-! ### 3. Monotone dependence of `V_T(∞)` on `x_s`, `\alpha_{cI}`, `x_l`, `f_E`, and `\varphi` -/

section MonotoneDependenceVT

/-- Global strict monotonicity of `x_s ↦ g_{sT}(x_s) + G_E(V_{E0} + g_{sE}(x_s))` on `[0, ∞)`
for every admissible system, regardless of the sign of `V_{E0}`. -/
theorem strictMonoOn_gST_add_responseE (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    StrictMonoOn (fun xs ↦ p.gST xs + responseE p (p.vE0 + p.gSE xs)) (Set.Ici 0) := by
  intro xs₁ hxs₁ xs₂ hxs₂ hlt
  have hST : p.gST xs₁ < p.gST xs₂ := hp.gST_adm.strictMonoOn hxs₁ hxs₂ hlt
  have hSE : p.gSE xs₁ ≤ p.gSE xs₂ := hp.gSE_adm.monotoneOn hxs₁ hxs₂ hlt.le
  have hE : responseE p (p.vE0 + p.gSE xs₁) ≤ responseE p (p.vE0 + p.gSE xs₂) :=
    monotone_responseE p (add_le_add_right hSE p.vE0)
  exact add_lt_add_of_lt_of_le hST hE

/-- Strict monotonicity of the stationary T-cell potential `V_T(∞)` with respect to the
short-fiber frequency `x_s ≥ 0`. -/
theorem statVT_strictMonoOn_xs (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    StrictMonoOn (statVT p) (Set.Ici 0) := by
  intro xs₁ hxs₁ xs₂ hxs₂ hlt
  have hstrict := strictMonoOn_gST_add_responseE p hxs₁ hxs₂ hlt
  have hrhs :
      statEquilibriumMap p 0 (statVT p xs₁) < statEquilibriumMap p 0 (statVT p xs₂) := by
    rw [statEquilibriumMap_apply, statVT_add_responseI p xs₁, statEquilibriumMap_apply,
      statVT_add_responseI p xs₂]
    simp only [constCT_apply, statVE_apply]
    linarith
  exact (strictMono_statEquilibriumMap p 0).lt_iff_lt.mp hrhs

/-- Monotonicity of the stationary T-cell potential `V_T(∞)` with respect to `x_s ≥ 0`. -/
theorem statVT_monotoneOn_xs (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    MonotoneOn (statVT p) (Set.Ici 0) :=
  (statVT_strictMonoOn_xs p).monotoneOn

/-- Quantitative positive-part bound for `V_T(∞; x_s) - V_T(∞; \hat{x}_s)` in terms of `x_s`
variation. -/
theorem statVT_sub_posPart_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs xsh : ℝ) :
    max (statVT p xs - statVT p xsh) 0 ≤
      max (p.gST xs + responseE p (statVE p xs) - p.gST xsh - responseE p (statVE p xsh)) 0 := by
  obtain ⟨kI, kT, hkI_nn, hkT_nn, _, _, _, hvT⟩ :=
    statPair_sub_eq_of_same_responses p p p rfl rfl rfl rfl xs xsh
  have hden : 1 ≤ 1 + kI * kT := by nlinarith
  have hdiff : statVT p xs - statVT p xsh =
      (p.gST xs + responseE p (statVE p xs) - p.gST xsh - responseE p (statVE p xsh)) /
        (1 + kI * kT) := by
    rw [hvT]
    simp only [constCI_apply, constCT_apply]
    ring
  rw [hdiff]
  refine max_le ?_ (le_max_right _ _)
  exact (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)).trans
    (div_le_self (le_max_right _ _) hden)

/-- Antitone inequality for `V_T(∞; \alpha_{cI})` in `\alpha_{cI} ∈ [-1, 1]`. -/
theorem statVT_le_of_alpha_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (-1 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α₁ ≤ α₂) :
    let _ := isAdmissibleGateSystem_withAlpha p hα₁
    let _ := isAdmissibleGateSystem_withAlpha p hα₂
    statVT (withAlpha p α₂) xs ≤ statVT (withAlpha p α₁) xs := by
  intro _ _
  obtain ⟨kI, kT, hkI_nn, hkT_nn, _, _, _, hvT⟩ :=
    statPair_sub_eq_of_same_responses p (withAlpha p α₁) (withAlpha p α₂)
      rfl rfl rfl rfl xs xs
  have hgCI_nn : 0 ≤ p.gCI (p.psi p.xl) :=
    hp.gCI_adm.nonneg _ (hp.psi_adm.nonneg_of_nonneg hp.xl_nonneg)
  have hden : 0 < 1 + kI * kT := by positivity
  have hdiff : statVT (withAlpha p α₁) xs - statVT (withAlpha p α₂) xs =
      (kI * p.gCI (p.psi p.xl) * (α₂ - α₁)) / (1 + kI * kT) := by
    rw [hvT]
    simp only [constCT_withAlpha, responseE_withAlpha, statVE_withAlpha, constCI_withAlpha]
    ring
  have hsub_nn : 0 ≤ statVT (withAlpha p α₁) xs - statVT (withAlpha p α₂) xs := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (mul_nonneg hkI_nn hgCI_nn) (sub_nonneg.mpr hα)) hden.le
  linarith

/-- Antitone dependence of `V_T(∞; \alpha_{cI})` on `\alpha_{cI} ∈ [-1, 1]`. -/
theorem statVT_antitoneOn_alpha (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) :
    AntitoneOn
      (fun α ↦ if hα : α ∈ Set.Icc (-1 : ℝ) 1 then
        let _ := isAdmissibleGateSystem_withAlpha p hα
        statVT (withAlpha p α) xs else 0)
      (Set.Icc (-1) 1) := by
  intro α₁ hα₁ α₂ hα₂ hα
  dsimp only
  split_ifs
  exact statVT_le_of_alpha_le p xs hα₁ hα₂ hα

/-- Quantitative negative-part bound for `V_T(∞; \alpha_1) - V_T(∞; \alpha_2)` using the
two-variable supremum over `\theta_I > V_{uI}` and `\theta_T > V_{uT}`. -/
theorem statVT_sub_negPart_le_twoVar (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (-1 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hI_gt : ∀ (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1),
      let _ := isAdmissibleGateSystem_withAlpha p hα
      p.vuI < statVI (withAlpha p α) xs)
    (hT_gt : ∀ (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1),
      let _ := isAdmissibleGateSystem_withAlpha p hα
      p.vuT < statVT (withAlpha p α) xs)
    (hbdd : BddAbove { r : ℝ | ∃ θI > p.vuI, ∃ θT > p.vuT,
      r = deriv (responseI p) θI / (1 + deriv (responseI p) θI * deriv (responseT p) θT) }) :
    let _ := isAdmissibleGateSystem_withAlpha p hα₁
    let _ := isAdmissibleGateSystem_withAlpha p hα₂
    let S₂ := sSup { r : ℝ | ∃ θI > p.vuI, ∃ θT > p.vuT,
      r = deriv (responseI p) θI / (1 + deriv (responseI p) θI * deriv (responseT p) θT) }
    max (-(statVT (withAlpha p α₁) xs - statVT (withAlpha p α₂) xs)) 0 ≤
      S₂ * p.gCI (p.psi p.xl) * max (α₁ - α₂) 0 := by
  intro _ _ S₂
  have hgCI_nn : 0 ≤ p.gCI (p.psi p.xl) :=
    hp.gCI_adm.nonneg _ (hp.psi_adm.nonneg_of_nonneg hp.xl_nonneg)
  rcases le_or_gt α₁ α₂ with hα | hα
  · have hvT_le : statVT (withAlpha p α₂) xs ≤ statVT (withAlpha p α₁) xs :=
      statVT_le_of_alpha_le p xs hα₁ hα₂ hα
    rw [max_eq_right (by linarith), max_eq_right (sub_nonpos.mpr hα), mul_zero]
  · obtain ⟨θI, _, θT, _, hθI_gt, hθT_gt, _, _, _, hvT⟩ :=
      statPair_sub_eq_of_same_responses_gt p (withAlpha p α₁) (withAlpha p α₂)
        rfl rfl rfl rfl xs xs (hI_gt α₁ hα₁) (hI_gt α₂ hα₂) (hT_gt α₁ hα₁) (hT_gt α₂ hα₂)
    have hmem : deriv (responseI p) θI /
        (1 + deriv (responseI p) θI * deriv (responseT p) θT) ∈
        { r : ℝ | ∃ θI > p.vuI, ∃ θT > p.vuT,
          r = deriv (responseI p) θI / (1 + deriv (responseI p) θI * deriv (responseT p) θT) } :=
      ⟨θI, hθI_gt, θT, hθT_gt, rfl⟩
    have hle_S :
        deriv (responseI p) θI / (1 + deriv (responseI p) θI * deriv (responseT p) θT) ≤ S₂ :=
      le_csSup hbdd hmem
    have hneg : -(statVT (withAlpha p α₁) xs - statVT (withAlpha p α₂) xs) =
        (deriv (responseI p) θI / (1 + deriv (responseI p) θI * deriv (responseT p) θT)) *
          p.gCI (p.psi p.xl) * (α₁ - α₂) := by
      rw [hvT]
      simp only [constCT_withAlpha, responseE_withAlpha, statVE_withAlpha, constCI_withAlpha]
      ring
    have hα_pos : 0 ≤ α₁ - α₂ := sub_nonneg.mpr hα.le
    rw [max_eq_left hα_pos, hneg]
    refine max_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_S hgCI_nn) hα_pos) ?_
    have h0_le : 0 ≤ deriv (responseI p) θI /
        (1 + deriv (responseI p) θI * deriv (responseT p) θT) :=
      div_nonneg (hasDerivAt_responseI_of_ne p hθI_gt.ne').2
        (by have := (hasDerivAt_responseI_of_ne p hθI_gt.ne').2
            have := (hasDerivAt_responseT_of_ne p hθT_gt.ne').2
            positivity)
    exact mul_nonneg (mul_nonneg (h0_le.trans hle_S) hgCI_nn) hα_pos

/-- Global negative-part bound for `V_T(∞; \alpha_1) - V_T(∞; \alpha_2)` under a global Lipschitz
bound on `responseI p`, requiring no threshold hypotheses. -/
theorem statVT_sub_negPart_le_of_lip (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KI : ℝ≥0} (hI_lip : LipschitzWith KI (responseI p)) (xs : ℝ)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (-1 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (-1 : ℝ) 1) :
    let _ := isAdmissibleGateSystem_withAlpha p hα₁
    let _ := isAdmissibleGateSystem_withAlpha p hα₂
    max (-(statVT (withAlpha p α₁) xs - statVT (withAlpha p α₂) xs)) 0 ≤
      (KI : ℝ) * p.gCI (p.psi p.xl) * max (α₁ - α₂) 0 := by
  intro _ _
  have hgCI_nn : 0 ≤ p.gCI (p.psi p.xl) :=
    hp.gCI_adm.nonneg _ (hp.psi_adm.nonneg_of_nonneg hp.xl_nonneg)
  by_cases heq : statVI (withAlpha p α₁) xs = statVI (withAlpha p α₂) xs
  · have h1 := statVT_add_responseI (withAlpha p α₁) xs
    have h2 := statVT_add_responseI (withAlpha p α₂) xs
    rw [responseI_withAlpha, ← statVI_apply, constCT_withAlpha, responseE_withAlpha,
      statVE_withAlpha] at h1 h2
    rw [heq] at h1
    rw [show statVT (withAlpha p α₁) xs - statVT (withAlpha p α₂) xs = 0 by linarith]
    simp only [neg_zero, le_refl, max_eq_right]
    exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg KI) hgCI_nn) (le_max_right _ _)
  · obtain ⟨kI, kT, hkI_nn, hkT_nn, hkI_mul, _, _, hvT⟩ :=
      statPair_sub_eq_of_same_responses p (withAlpha p α₁) (withAlpha p α₂)
        rfl rfl rfl rfl xs xs
    have hne : statVI (withAlpha p α₁) xs - statVI (withAlpha p α₂) xs ≠ 0 :=
      sub_ne_zero.mpr heq
    have hkI_le : kI ≤ KI := by
      have hdist := hI_lip.dist_le_mul (statVI (withAlpha p α₁) xs) (statVI (withAlpha p α₂) xs)
      rw [Real.dist_eq, Real.dist_eq, ← hkI_mul, abs_mul, abs_of_nonneg hkI_nn] at hdist
      exact le_of_mul_le_mul_right hdist (abs_pos.mpr hne)
    have hden : 1 ≤ 1 + kI * kT := by nlinarith
    have hq_le : kI / (1 + kI * kT) ≤ KI :=
      (div_le_self hkI_nn hden).trans hkI_le
    have hneg : -(statVT (withAlpha p α₁) xs - statVT (withAlpha p α₂) xs) =
        (kI / (1 + kI * kT)) * p.gCI (p.psi p.xl) * (α₁ - α₂) := by
      rw [hvT]
      simp only [constCT_withAlpha, responseE_withAlpha, statVE_withAlpha, constCI_withAlpha]
      ring
    rw [hneg]
    refine max_le ?_ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg KI) hgCI_nn) (le_max_right _ _))
    calc (kI / (1 + kI * kT)) * p.gCI (p.psi p.xl) * (α₁ - α₂)
      _ ≤ (kI / (1 + kI * kT)) * p.gCI (p.psi p.xl) * max (α₁ - α₂) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _)
            (mul_nonneg (div_nonneg hkI_nn (by linarith)) hgCI_nn)
      _ ≤ (KI : ℝ) * p.gCI (p.psi p.xl) * max (α₁ - α₂) 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_le hgCI_nn) (le_max_right _ _)

/-- Secant-slope variation identity for `V_T(∞)` with respect to the large-fiber frequency `x_l`
when `\alpha_{cI} = 0`. -/
theorem statVT_sub_xl (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (hα0 : p.alphaCI = 0) (xs : ℝ) {xl₁ xl₂ : ℝ} (hxl₁ : 0 ≤ xl₁) (hxl₂ : 0 ≤ xl₂) :
    let _ := isAdmissibleGateSystem_withXl p hxl₁
    let _ := isAdmissibleGateSystem_withXl p hxl₂
    ∃ kI kT : ℝ, 0 ≤ kI ∧ 0 ≤ kT ∧
      statVT (withXl p xl₁) xs - statVT (withXl p xl₂) xs =
        ((p.gLT xl₁ - kI * p.gLI xl₁) - (p.gLT xl₂ - kI * p.gLI xl₂)) / (1 + kI * kT) := by
  intro _ _
  obtain ⟨kI, kT, hkI_nn, hkT_nn, _, _, _, hvT⟩ :=
    statPair_sub_eq_of_same_responses p (withXl p xl₁) (withXl p xl₂) rfl rfl rfl rfl xs xs
  refine ⟨kI, kT, hkI_nn, hkT_nn, ?_⟩
  rw [hvT]
  simp only [constCT_withXl, responseE_withXl, statVE_withXl, constCI_withXl, hα0, zero_mul,
    add_zero]
  ring

/-- Derivative variation identity for `V_T(∞)` with respect to `x_l` above the firing thresholds
when `\alpha_{cI} = 0`. -/
theorem statVT_sub_xl_of_gt_threshold (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (hα0 : p.alphaCI = 0) (xs : ℝ) {xl₁ xl₂ : ℝ} (hxl₁ : 0 ≤ xl₁) (hxl₂ : 0 ≤ xl₂)
    (hvI₁ : let _ := isAdmissibleGateSystem_withXl p hxl₁; p.vuI < statVI (withXl p xl₁) xs)
    (hvI₂ : let _ := isAdmissibleGateSystem_withXl p hxl₂; p.vuI < statVI (withXl p xl₂) xs)
    (hvT₁ : let _ := isAdmissibleGateSystem_withXl p hxl₁; p.vuT < statVT (withXl p xl₁) xs)
    (hvT₂ : let _ := isAdmissibleGateSystem_withXl p hxl₂; p.vuT < statVT (withXl p xl₂) xs) :
    let _ := isAdmissibleGateSystem_withXl p hxl₁
    let _ := isAdmissibleGateSystem_withXl p hxl₂
    ∃ ξI > p.vuI, ∃ ξT > p.vuT,
      0 ≤ deriv (responseI p) ξI ∧ 0 ≤ deriv (responseT p) ξT ∧
      statVT (withXl p xl₁) xs - statVT (withXl p xl₂) xs =
        ((p.gLT xl₁ - deriv (responseI p) ξI * p.gLI xl₁) -
          (p.gLT xl₂ - deriv (responseI p) ξI * p.gLI xl₂)) /
          (1 + deriv (responseI p) ξI * deriv (responseT p) ξT) := by
  intro _ _
  obtain ⟨ξI, _, ξT, _, hξI_gt, hξT_gt, hdI_nn, hdT_nn, _, hvT⟩ :=
    statPair_sub_eq_of_same_responses_gt p (withXl p xl₁) (withXl p xl₂) rfl rfl rfl rfl xs xs
      hvI₁ hvI₂ hvT₁ hvT₂
  refine ⟨ξI, hξI_gt, ξT, hξT_gt, hdI_nn, hdT_nn, ?_⟩
  rw [hvT]
  simp only [constCT_withXl, responseE_withXl, statVE_withXl, constCI_withXl, hα0, zero_mul,
    add_zero]
  ring

/-- Secant-slope variation identity for `V_T(∞)` when replacing `f_E` by `fEh`. -/
theorem statVT_sub_fE (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {fEh : ℝ → ℝ} [hfEh : IsAdmissibleFiringRate fEh p.vuE] (xs : ℝ) :
    let _ := isAdmissibleGateSystem_withFE p hfEh
    ∃ kI kT : ℝ, 0 ≤ kI ∧ 0 ≤ kT ∧
      statVT p xs - statVT (withFE p fEh) xs =
        (p.gET (p.fE (statVE p xs)) - p.gET (fEh (statVE p xs))) / (1 + kI * kT) := by
  intro _
  obtain ⟨kI, kT, hkI_nn, hkT_nn, _, _, _, hvT⟩ :=
    statPair_sub_eq_of_same_responses p p (withFE p fEh) rfl rfl rfl rfl xs xs
  refine ⟨kI, kT, hkI_nn, hkT_nn, ?_⟩
  rw [hvT, constCI_withFE, constCT_withFE, statVE_withFE, responseE_withFE_apply, responseE_apply]
  ring

/-- Derivative variation identity for `V_T(∞)` above thresholds when replacing `f_E` by `fEh`. -/
theorem statVT_sub_fE_of_gt_threshold (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {fEh : ℝ → ℝ} [hfEh : IsAdmissibleFiringRate fEh p.vuE] (xs : ℝ)
    (hvI₁ : p.vuI < statVI p xs)
    (hvI₂ : let _ := isAdmissibleGateSystem_withFE p hfEh; p.vuI < statVI (withFE p fEh) xs)
    (hvT₁ : p.vuT < statVT p xs)
    (hvT₂ : let _ := isAdmissibleGateSystem_withFE p hfEh; p.vuT < statVT (withFE p fEh) xs) :
    let _ := isAdmissibleGateSystem_withFE p hfEh
    ∃ ξI > p.vuI, ∃ ξT > p.vuT,
      0 ≤ deriv (responseI p) ξI ∧ 0 ≤ deriv (responseT p) ξT ∧
      statVT p xs - statVT (withFE p fEh) xs =
        (p.gET (p.fE (statVE p xs)) - p.gET (fEh (statVE p xs))) /
          (1 + deriv (responseI p) ξI * deriv (responseT p) ξT) := by
  intro _
  obtain ⟨ξI, _, ξT, _, hξI_gt, hξT_gt, hdI_nn, hdT_nn, _, hvT⟩ :=
    statPair_sub_eq_of_same_responses_gt p p (withFE p fEh) rfl rfl rfl rfl xs xs
      hvI₁ hvI₂ hvT₁ hvT₂
  refine ⟨ξI, hξI_gt, ξT, hξT_gt, hdI_nn, hdT_nn, ?_⟩
  rw [hvT, constCI_withFE, constCT_withFE, statVE_withFE, responseE_withFE_apply, responseE_apply]
  ring

/-- Monotone comparison of `V_T(∞)` when replacing `f_E` by `fEh` satisfying
`f_E(V_E(∞)) ≤ \hat{f}_E(V_E(∞))`. -/
theorem statVT_le_of_fE_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {fEh : ℝ → ℝ} [hfEh : IsAdmissibleFiringRate fEh p.vuE] (xs : ℝ)
    (hle : p.fE (statVE p xs) ≤ fEh (statVE p xs)) :
    let _ := isAdmissibleGateSystem_withFE p hfEh
    statVT p xs ≤ statVT (withFE p fEh) xs := by
  intro _
  obtain ⟨kI, kT, hkI_nn, hkT_nn, hdiff⟩ := statVT_sub_fE p (hfEh := hfEh) xs
  have hgET_le : p.gET (p.fE (statVE p xs)) ≤ p.gET (fEh (statVE p xs)) :=
    hp.gET_adm.monotoneOn (hp.fE_adm.nonneg _) (hfEh.nonneg _) hle
  have hden : 0 < 1 + kI * kT := by positivity
  have hsub_le : statVT p xs - statVT (withFE p fEh) xs ≤ 0 := by
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgET_le) hden.le
  linarith

/-- Opposite-sense monotonicity of `V_T(∞; \varphi)` with respect to `\varphi` on `[0, ∞)`. -/
theorem statVT_le_of_varphi_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {φ₁ φ₂ : ℝ → ℝ} [hφ₁ : IsAdmissibleControlResponse φ₁]
    [hφ₂ : IsAdmissibleControlResponse φ₂] (xs : ℝ)
    (hφ : ∀ y ≥ 0, φ₂ y ≤ φ₁ y) :
    let _ := isAdmissibleGateSystem_withVarphi p hφ₁
    let _ := isAdmissibleGateSystem_withVarphi p hφ₂
    statVT (withVarphi p φ₁) xs ≤ statVT (withVarphi p φ₂) xs := by
  intro _ _
  let p₁ := withVarphi p φ₁
  let p₂ := withVarphi p φ₂
  by_contra hnot
  have hlt : statVT p₂ xs < statVT p₁ xs := lt_of_not_ge hnot
  have hfT : p.fT (statVT p₂ xs) ≤ p.fT (statVT p₁ xs) := hp.fT_adm.monotone hlt.le
  have hφ_le : φ₂ (p.fT (statVT p₂ xs)) ≤ φ₁ (p.fT (statVT p₁ xs)) :=
    (hφ₂.strictMono.monotone hfT).trans (hφ _ (hp.fT_adm.nonneg _))
  have hgDI :
      responseT p₂ (statVT p₂ xs) ≤ responseT p₁ (statVT p₁ xs) := by
    simp only [p₁, p₂, responseT_withVarphi_apply]
    exact hp.gDI_adm.monotoneOn (hφ₂.nonneg_of_nonneg (hp.fT_adm.nonneg _))
      (hφ₁.nonneg_of_nonneg (hp.fT_adm.nonneg _)) hφ_le
  have hI : responseI p (constCI p + responseT p₂ (statVT p₂ xs)) ≤
      responseI p (constCI p + responseT p₁ (statVT p₁ xs)) :=
    monotone_responseI p (add_le_add_right hgDI (constCI p))
  have heq₁ : statVT p₁ xs + responseI p (constCI p + responseT p₁ (statVT p₁ xs)) =
      constCT p xs + responseE p (statVE p xs) := by
    simpa only [p₁, responseI_withVarphi, constCI_withVarphi, constCT_withVarphi,
      responseE_withVarphi, statVE_withVarphi] using statVT_add_responseI p₁ xs
  have heq₂ : statVT p₂ xs + responseI p (constCI p + responseT p₂ (statVT p₂ xs)) =
      constCT p xs + responseE p (statVE p xs) := by
    simpa only [p₂, responseI_withVarphi, constCI_withVarphi, constCT_withVarphi,
      responseE_withVarphi, statVE_withVarphi] using statVT_add_responseI p₂ xs
  linarith

/-- Strict opposite-sense comparison of `V_T(∞; \varphi)` when `\varphi_2 < \varphi_1` on
`(0, ∞)` and the equilibrium potentials lie above their firing thresholds `V_{uT}` and `V_{uI}`. -/
theorem statVT_lt_of_varphi_lt (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {φ₁ φ₂ : ℝ → ℝ} [hφ₁ : IsAdmissibleControlResponse φ₁]
    [hφ₂ : IsAdmissibleControlResponse φ₂] (xs : ℝ)
    (hφ : ∀ y > 0, φ₂ y < φ₁ y)
    (hT_gt : let _ := isAdmissibleGateSystem_withVarphi p hφ₁
      p.vuT < statVT (withVarphi p φ₁) xs)
    (hI_gt : let _ := isAdmissibleGateSystem_withVarphi p hφ₁
      p.vuI < statVI (withVarphi p φ₁) xs) :
    let _ := isAdmissibleGateSystem_withVarphi p hφ₁
    let _ := isAdmissibleGateSystem_withVarphi p hφ₂
    statVT (withVarphi p φ₁) xs < statVT (withVarphi p φ₂) xs := by
  intro _ _
  let p₁ := withVarphi p φ₁
  let p₂ := withVarphi p φ₂
  have hle : statVT p₁ xs ≤ statVT p₂ xs := by
    refine statVT_le_of_varphi_le p xs fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [hφ₁.zero_at_zero, hφ₂.zero_at_zero]
    · exact (hφ y hy_pos).le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfT_pos : 0 < p.fT (statVT p₁ xs) := hp.fT_adm.pos_of_gt hT_gt
  have hφ_lt : φ₂ (p.fT (statVT p₁ xs)) < φ₁ (p.fT (statVT p₁ xs)) := hφ _ hfT_pos
  have hgDI_lt :
      responseT p₂ (statVT p₂ xs) < responseT p₁ (statVT p₁ xs) := by
    rw [← heq]
    simp only [p₁, p₂, responseT_withVarphi_apply]
    exact hp.gDI_adm.strictMonoOn (hφ₂.nonneg_of_nonneg hfT_pos.le)
      (hφ₁.nonneg_of_nonneg hfT_pos.le) hφ_lt
  set a := constCI p + responseT p₂ (statVT p₂ xs)
  set b := constCI p + responseT p₁ (statVT p₁ xs)
  have hab : a < b := add_lt_add_right hgDI_lt (constCI p)
  have hb_gt : p.vuI < b := by
    simpa only [b, p₁, statVI_apply, constCI_withVarphi] using hI_gt
  have hI_lt : responseI p a < responseI p b := by
    rcases le_or_gt a p.vuI with ha | ha
    · rw [responseI_eq_zero_of_le p ha]
      exact responseI_pos_of_gt p hb_gt
    · simp only [responseI_apply]
      exact hp.gIT_adm.strictMonoOn (hp.fI_adm.nonneg a) (hp.fI_adm.nonneg b)
        (hp.fI_adm.strictMonoOn ha hb_gt hab)
  have heq₁ : statVT p₁ xs + responseI p b = constCT p xs + responseE p (statVE p xs) := by
    simpa only [b, p₁, responseI_withVarphi, constCI_withVarphi, constCT_withVarphi,
      responseE_withVarphi, statVE_withVarphi] using statVT_add_responseI p₁ xs
  have heq₂ : statVT p₂ xs + responseI p a = constCT p xs + responseE p (statVE p xs) := by
    simpa only [a, p₂, responseI_withVarphi, constCI_withVarphi, constCT_withVarphi,
      responseE_withVarphi, statVE_withVarphi] using statVT_add_responseI p₂ xs
  linarith

end MonotoneDependenceVT

/-! ### 4. Monotone dependence of `V_I(∞)` on `\alpha_{cI}` and `x_s` -/

section MonotoneDependenceVI

/-- Monotone inequality for `V_I(∞; \alpha_{cI})` in `\alpha_{cI} ∈ [-1, 1]`. -/
theorem statVI_le_of_alpha_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (-1 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α₁ ≤ α₂) :
    let _ := isAdmissibleGateSystem_withAlpha p hα₁
    let _ := isAdmissibleGateSystem_withAlpha p hα₂
    statVI (withAlpha p α₁) xs ≤ statVI (withAlpha p α₂) xs := by
  intro _ _
  obtain ⟨kI, kT, hkI_nn, hkT_nn, _, _, hvI, _⟩ :=
    statPair_sub_eq_of_same_responses p (withAlpha p α₁) (withAlpha p α₂)
      rfl rfl rfl rfl xs xs
  have hgCI_nn : 0 ≤ p.gCI (p.psi p.xl) :=
    hp.gCI_adm.nonneg _ (hp.psi_adm.nonneg_of_nonneg hp.xl_nonneg)
  have hden : 0 < 1 + kI * kT := by positivity
  have hdiff : statVI (withAlpha p α₁) xs - statVI (withAlpha p α₂) xs =
      ((α₁ - α₂) * p.gCI (p.psi p.xl)) / (1 + kI * kT) := by
    rw [hvI]
    simp only [constCT_withAlpha, responseE_withAlpha, statVE_withAlpha, constCI_withAlpha]
    ring
  have hsub_le : statVI (withAlpha p α₁) xs - statVI (withAlpha p α₂) xs ≤ 0 := by
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) hgCI_nn) hden.le
  linarith

/-- Monotone dependence of `V_I(∞; \alpha_{cI})` on `\alpha_{cI} ∈ [-1, 1]`. -/
theorem statVI_monotoneOn_alpha (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) :
    MonotoneOn
      (fun α ↦ if hα : α ∈ Set.Icc (-1 : ℝ) 1 then
        let _ := isAdmissibleGateSystem_withAlpha p hα
        statVI (withAlpha p α) xs else 0)
      (Set.Icc (-1) 1) := by
  intro α₁ hα₁ α₂ hα₂ hα
  dsimp only
  split_ifs
  exact statVI_le_of_alpha_le p xs hα₁ hα₂ hα

/-- Quantitative positive-part bound for `V_I(∞; \alpha_1) - V_I(∞; \alpha_2)`. -/
theorem statVI_sub_posPart_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (-1 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (-1 : ℝ) 1) :
    let _ := isAdmissibleGateSystem_withAlpha p hα₁
    let _ := isAdmissibleGateSystem_withAlpha p hα₂
    max (statVI (withAlpha p α₁) xs - statVI (withAlpha p α₂) xs) 0 ≤
      p.gCI (p.psi p.xl) * max (α₁ - α₂) 0 := by
  intro _ _
  obtain ⟨kI, kT, hkI_nn, hkT_nn, _, _, hvI, _⟩ :=
    statPair_sub_eq_of_same_responses p (withAlpha p α₁) (withAlpha p α₂)
      rfl rfl rfl rfl xs xs
  have hgCI_nn : 0 ≤ p.gCI (p.psi p.xl) :=
    hp.gCI_adm.nonneg _ (hp.psi_adm.nonneg_of_nonneg hp.xl_nonneg)
  have hden : 1 ≤ 1 + kI * kT := by nlinarith
  have hdiff : statVI (withAlpha p α₁) xs - statVI (withAlpha p α₂) xs =
      (p.gCI (p.psi p.xl) * (α₁ - α₂)) / (1 + kI * kT) := by
    rw [hvI]
    simp only [constCT_withAlpha, responseE_withAlpha, statVE_withAlpha, constCI_withAlpha]
    ring
  rw [hdiff]
  refine max_le ?_ (mul_nonneg hgCI_nn (le_max_right _ _))
  calc (p.gCI (p.psi p.xl) * (α₁ - α₂)) / (1 + kI * kT)
    _ ≤ (p.gCI (p.psi p.xl) * max (α₁ - α₂) 0) / (1 + kI * kT) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hgCI_nn)
          (by linarith)
    _ ≤ p.gCI (p.psi p.xl) * max (α₁ - α₂) 0 :=
        div_le_self (mul_nonneg hgCI_nn (le_max_right _ _)) hden

/-- Repaired secant-slope identity for `V_I(∞; x_s) - V_I(∞; \hat{x}_s)` with a positive `+`
sign on the `G_T` slope factor. -/
theorem statVI_sub_xs_eq (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs xsh : ℝ) :
    ∃ kI kT : ℝ, 0 ≤ kI ∧ 0 ≤ kT ∧
      statVI p xs - statVI p xsh =
        kT * ((p.gST xs + responseE p (statVE p xs)) -
          (p.gST xsh + responseE p (statVE p xsh))) / (1 + kI * kT) := by
  obtain ⟨kI, kT, hkI_nn, hkT_nn, _, _, hvI, _⟩ :=
    statPair_sub_eq_of_same_responses p p p rfl rfl rfl rfl xs xsh
  refine ⟨kI, kT, hkI_nn, hkT_nn, ?_⟩
  rw [hvI]
  simp only [constCI_apply, constCT_apply]
  ring

/-- Repaired above-threshold derivative identity for `V_I(∞; x_s) - V_I(∞; \hat{x}_s)`. -/
theorem statVI_sub_xs_eq_of_gt_threshold (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {xs xsh : ℝ} (hvI : p.vuI < statVI p xs) (hvIh : p.vuI < statVI p xsh)
    (hvT : p.vuT < statVT p xs) (hvTh : p.vuT < statVT p xsh) :
    ∃ θI > p.vuI, ∃ θT > p.vuT,
      0 ≤ deriv (responseI p) θI ∧ 0 ≤ deriv (responseT p) θT ∧
      statVI p xs - statVI p xsh =
        deriv (responseT p) θT * ((p.gST xs + responseE p (statVE p xs)) -
          (p.gST xsh + responseE p (statVE p xsh))) /
          (1 + deriv (responseI p) θI * deriv (responseT p) θT) := by
  obtain ⟨θI, _, θT, _, hθI_gt, hθT_gt, hdI_nn, hdT_nn, hvI_eq, _⟩ :=
    statPair_sub_eq_of_same_responses_gt p p p rfl rfl rfl rfl xs xsh hvI hvIh hvT hvTh
  refine ⟨θI, hθI_gt, θT, hθT_gt, hdI_nn, hdT_nn, ?_⟩
  rw [hvI_eq]
  simp only [constCI_apply, constCT_apply]
  ring

/-- Nondecreasing dependence of `V_I(∞)` on `x_s ≥ 0` (repaired monotonicity direction). -/
theorem statVI_monotoneOn_xs (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    MonotoneOn (statVI p) (Set.Ici 0) := by
  intro xs₁ hxs₁ xs₂ hxs₂ hle
  simp only [statVI_apply]
  exact add_le_add_right
    (monotone_responseT p (statVT_monotoneOn_xs p hxs₁ hxs₂ hle)) (constCI p)

end MonotoneDependenceVI

end Papers.arxiv_2501_14821
