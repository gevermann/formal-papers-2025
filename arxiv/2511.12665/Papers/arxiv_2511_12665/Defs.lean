/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Problem Setup, Inexact Proximity Operator, and Deterministic FISTA

This module formalizes the composite optimization setup, Assumption 1, Definition 1.1 of the
inexact proximity criterion `≃_δ prox`, Proposition 1.2, Algorithm 1.3 (deterministic inexact
FISTA), and the exact proximal-gradient mapping from Section 1 of
`arXiv:2511.12665v4`:

* `optSet`, `optVal`, `IsCompositeAssump`: composite objective minimizer set `S_*`, optimal value
  `F_*`, and Assumption 1.
* `IsInexactProx`: Salzo–Villa inexact proximity criterion `z ≃_δ prox_g(y)` (Definition 1.1,
  lines 361–367).
* `inexactProx_scaled_norm_sub_le`, `exists_inexactProx_scaled_epsSubdiff`,
  `inexactProx_scaled_properties`: Proposition 1.2 (`\label{prop:20251109a}`, items (i)–(ii))
  characterizing `z ≃_δ prox_{γ g}(y)`.
* `IsInexactFISTA`: Algorithm 1.3, deterministic inexact FISTA.
* `exactGradMap`: deterministic proximal-gradient mapping `G_γ`.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* `\label{eq:mainprob}`, `\label{ass:1}` (lines 163–172, 667–670): `optSet`, `optVal`,
  `IsCompositeAssump`.
* Definition 1.1 (`≃_δ prox`, lines 361–367): `IsInexactProx`.
* Proposition 1.2 (`\label{prop:20251109a}`, lines 369–380): `inexactProx_scaled_norm_sub_le`,
  `exists_inexactProx_scaled_epsSubdiff`, `inexactProx_scaled_properties`.
* Algorithm 1.3 (`\label{fista}`, lines 384–404): `IsInexactFISTA`.
* Deterministic gradient mapping `G_γ` (lines 423–428): `exactGradMap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### Composite objective optimal set, optimal value, and Assumption 1 -/

section CompositeOptSetup

variable {H : Type*}

/-- Minimizer set `S_* = argmin_{x ∈ H} (f x + g x)` of the extended-real composite objective. -/
def optSet (f : H → ℝ) (g : H → EReal) : Set H :=
  {x : H | IsMinOn (TauCeti.erealCompositeObj f g) univ x}

/-- Defining formula for `optSet`. -/
theorem optSet_def (f : H → ℝ) (g : H → EReal) :
    optSet f g = {x : H | IsMinOn (TauCeti.erealCompositeObj f g) univ x} := by rfl

/-- Membership characterization for `optSet`. -/
@[simp, grind =]
theorem mem_optSet_iff {f : H → ℝ} {g : H → EReal} {x : H} :
    x ∈ optSet f g ↔ IsMinOn (TauCeti.erealCompositeObj f g) univ x := by rfl

/-- Minimal objective value `F_* = inf_{x ∈ H} (f x + g x)` as a real number. -/
def optVal (f : H → ℝ) (g : H → EReal) : ℝ :=
  (⨅ x : H, TauCeti.erealCompositeObj f g x).toReal

/-- Defining formula for `optVal`. -/
theorem optVal_def (f : H → ℝ) (g : H → EReal) :
    optVal f g = (⨅ x : H, TauCeti.erealCompositeObj f g x).toReal := by rfl

end CompositeOptSetup

section CompositeAssumpSetup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing composite optimization hypothesis: `f : H → ℝ` is convex and differentiable with
`L`-Lipschitz gradient (`L > 0`), `g : H → EReal` is proper, convex, and lower semicontinuous, and
`optSet f g` is nonempty. -/
def IsCompositeAssump (L : ℝ) (f : H → ℝ) (g : H → EReal) : Prop :=
  0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
    TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
    (optSet f g).Nonempty

/-- Defining formula for `IsCompositeAssump`. -/
theorem isCompositeAssump_def (L : ℝ) (f : H → ℝ) (g : H → EReal) :
    IsCompositeAssump L f g =
      (0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
        TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
        (optSet f g).Nonempty) := by rfl

/-- Unfolding characterization for `IsCompositeAssump`. -/
@[simp, grind =]
theorem isCompositeAssump_iff {L : ℝ} {f : H → ℝ} {g : H → EReal} :
    IsCompositeAssump L f g ↔
      0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
        TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
        (optSet f g).Nonempty := by rfl

namespace IsCompositeAssump

variable {L : ℝ} {f : H → ℝ} {g : H → EReal}

/-- Strict positivity `0 < L` of the gradient Lipschitz constant. -/
theorem pos_L (h : IsCompositeAssump L f g) : 0 < L := h.1

/-- Convexity of `f` on `Set.univ`. -/
theorem convex_f (h : IsCompositeAssump L f g) : ConvexOn ℝ univ f := h.2.1

/-- Coordinate-free `L`-smoothness of `f` with gradient `gradient f`. -/
theorem smooth_f (h : IsCompositeAssump L f g) : TauCeti.HasLipschitzGrad L f (gradient f) :=
  h.2.2.1

/-- Properness of `g`. -/
theorem proper_g (h : IsCompositeAssump L f g) : TauCeti.IsProper g := h.2.2.2.1

/-- Convexity of the real epigraph of `g`. -/
theorem convex_g (h : IsCompositeAssump L f g) : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} :=
  h.2.2.2.2.1

/-- Lower semicontinuity of `g`. -/
theorem lsc_g (h : IsCompositeAssump L f g) : LowerSemicontinuous g := h.2.2.2.2.2.1

/-- Nonemptiness of the minimizer set `optSet f g`. -/
theorem nonempty_optSet (h : IsCompositeAssump L f g) : (optSet f g).Nonempty :=
  h.2.2.2.2.2.2

/-- Under `IsCompositeAssump`, every point `x : H` satisfies `g x ≠ ⊥`. -/
theorem g_ne_bot (h : IsCompositeAssump L f g) (x : H) : g x ≠ ⊥ := h.proper_g.ne_bot x

/-- Every minimizer `x_* ∈ optSet f g` lies in `dom(g)`, i.e., `g x_* ≠ ⊤`. -/
theorem g_ne_top_of_mem_optSet (h : IsCompositeAssump L f g) {xStar : H}
    (hx : xStar ∈ optSet f g) : g xStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := h.proper_g.exists_ne_top
  have hmin : TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g z₀ :=
    (mem_optSet_iff.mp hx) (mem_univ z₀)
  intro htop
  rw [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top, top_le_iff,
    TauCeti.erealCompositeObj_eq_top_iff] at hmin
  exact hz₀ hmin

/-- Under `IsCompositeAssump`, `TauCeti.compositeObj f g` agrees with `optVal f g` on
`optSet f g`. -/
theorem compositeObj_eq_optVal_of_mem_optSet (h : IsCompositeAssump L f g) {xStar : H}
    (hx : xStar ∈ optSet f g) : TauCeti.compositeObj f g xStar = optVal f g := by
  have hmin : ∀ z : H, TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g z :=
    fun z ↦ (mem_optSet_iff.mp hx) (mem_univ z)
  have hiInf : ⨅ z : H, TauCeti.erealCompositeObj f g z = TauCeti.erealCompositeObj f g xStar :=
    le_antisymm (iInf_le _ xStar) (le_iInf hmin)
  rw [optVal_def, hiInf,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (h.g_ne_bot xStar) (h.g_ne_top_of_mem_optSet hx),
    EReal.toReal_coe]

/-- For every `z : H` with `g z ≠ ⊤`, `optVal f g ≤ TauCeti.compositeObj f g z`. -/
theorem optVal_le_compositeObj (h : IsCompositeAssump L f g) {z : H} (hz : g z ≠ ⊤) :
    optVal f g ≤ TauCeti.compositeObj f g z := by
  obtain ⟨xStar, hxStar⟩ := h.nonempty_optSet
  rw [← h.compositeObj_eq_optVal_of_mem_optSet hxStar]
  have hmin : TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g z :=
    (mem_optSet_iff.mp hxStar) (mem_univ z)
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (h.g_ne_bot xStar)
      (h.g_ne_top_of_mem_optSet hxStar),
    TauCeti.erealCompositeObj_eq_coe_compositeObj (h.g_ne_bot z) hz, EReal.coe_le_coe_iff] at hmin
  exact hmin

/-- Under `IsCompositeAssump`, `TauCeti.compositeObj f g` is convex on `{x | g x ≠ ⊤}`. -/
theorem convexOn_compositeObj (h : IsCompositeAssump L f g) :
    ConvexOn ℝ {x : H | g x ≠ ⊤} (TauCeti.compositeObj f g) :=
  TauCeti.convexOn_compositeObj h.convex_f h.convex_g h.g_ne_bot

/-- Under `IsCompositeAssump`, the extended-real composite objective `TauCeti.erealCompositeObj f g`
is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_erealCompositeObj (h : IsCompositeAssump L f g) :
    TauCeti.IsWeakSeqLowerSemicontinuous (TauCeti.erealCompositeObj f g) := by
  have hf_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (f x : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp
      (h.convex_f.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (h.smooth_f.continuous.lowerSemicontinuous.lowerSemicontinuousOn univ))
  have hg_lsc : TauCeti.IsWeakSeqLowerSemicontinuous g :=
    h.lsc_g.isWeakSeqLowerSemicontinuous_of_convex_epigraph h.convex_g
  have hsum := hf_lsc.add hg_lsc
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff] at hsum ⊢
  intro x u hlim
  simpa only [TauCeti.erealCompositeObj_def] using hsum hlim

/-- If `u_n ⇀ xBar` and `compositeObj f g (u n) → optVal f g` with `g (u n) ≠ ⊤`, then
`xBar ∈ optSet f g`. -/
theorem mem_optSet_of_tendsto_toWeakSpace (h : IsCompositeAssump L f g) {u : ℕ → H} {xBar : H}
    (hu_top : ∀ n, g (u n) ≠ ⊤)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H xBar)))
    (hu_val : Tendsto (fun n ↦ TauCeti.compositeObj f g (u n)) atTop (𝓝 (optVal f g))) :
    xBar ∈ optSet f g := by
  have he_lim : Tendsto (fun n ↦ TauCeti.erealCompositeObj f g (u n)) atTop
      (𝓝 ((optVal f g : ℝ) : EReal)) := by
    have heq : (fun n ↦ TauCeti.erealCompositeObj f g (u n)) =
        fun n ↦ ((TauCeti.compositeObj f g (u n) : ℝ) : EReal) :=
      funext fun n ↦ TauCeti.erealCompositeObj_eq_coe_compositeObj (h.g_ne_bot (u n)) (hu_top n)
    rw [heq]
    exact (continuous_coe_real_ereal.tendsto (optVal f g)).comp hu_val
  have hle : TauCeti.erealCompositeObj f g xBar ≤ ((optVal f g : ℝ) : EReal) := by
    calc TauCeti.erealCompositeObj f g xBar
        ≤ liminf (fun n ↦ TauCeti.erealCompositeObj f g (u n)) atTop :=
            (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
              h.isWeakSeqLowerSemicontinuous_erealCompositeObj) hu_weak
      _ = ((optVal f g : ℝ) : EReal) := he_lim.liminf_eq
  obtain ⟨xStar, hxStar⟩ := h.nonempty_optSet
  have hxStar_eq : ((optVal f g : ℝ) : EReal) = TauCeti.erealCompositeObj f g xStar := by
    rw [← h.compositeObj_eq_optVal_of_mem_optSet hxStar]
    exact (TauCeti.erealCompositeObj_eq_coe_compositeObj (h.g_ne_bot xStar)
      (h.g_ne_top_of_mem_optSet hxStar)).symm
  rw [mem_optSet_iff, isMinOn_univ_iff]
  intro z
  exact (hle.trans_eq hxStar_eq).trans ((mem_optSet_iff.mp hxStar) (mem_univ z))

/-- Under `IsCompositeAssump`, `optSet f g` is sequentially weakly closed. -/
theorem isWeakSeqClosed_optSet (h : IsCompositeAssump L f g) :
    TauCeti.IsWeakSeqClosed (optSet f g) := by
  rw [TauCeti.isWeakSeqClosed_iff]
  intro u xBar hu hlim
  exact h.mem_optSet_of_tendsto_toWeakSpace (fun n ↦ h.g_ne_top_of_mem_optSet (hu n)) hlim
    (tendsto_const_nhds.congr fun n ↦ (h.compositeObj_eq_optVal_of_mem_optSet (hu n)).symm)

end IsCompositeAssump

end CompositeAssumpSetup

/-! ### Definition 1.1 (inexact proximity operator) and Proposition 1.2 -/

section InexactProximal

variable {H : Type*} [NormedAddCommGroup H]

/-- Salzo–Villa `δ`-inexact proximity criterion `z ≃_δ prox_g(y)`: `0 ≤ δ` and
`g z + ‖z - y‖^2 / 2 ≤ (⨅ x, g x + ‖x - y‖^2 / 2) + δ^2 / 2`. -/
def IsInexactProx (g : H → EReal) (y z : H) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ g z + ((‖z - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
    (⨅ x : H, g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal)) + ((δ ^ 2 / 2 : ℝ) : EReal)

/-- Defining formula for `IsInexactProx`. -/
theorem isInexactProx_def (g : H → EReal) (y z : H) (δ : ℝ) :
    IsInexactProx g y z δ =
      (0 ≤ δ ∧ g z + ((‖z - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
        (⨅ x : H, g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal)) + ((δ ^ 2 / 2 : ℝ) : EReal)) := by rfl

/-- Characterization of `IsInexactProx`. -/
@[simp, grind =]
theorem isInexactProx_iff {g : H → EReal} {y z : H} {δ : ℝ} :
    IsInexactProx g y z δ ↔
      0 ≤ δ ∧ g z + ((‖z - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
        (⨅ x : H, g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal)) + ((δ ^ 2 / 2 : ℝ) : EReal) := by rfl

/-- Nonnegativity `0 ≤ δ` extracted from `IsInexactProx`. -/
theorem IsInexactProx.nonneg {g : H → EReal} {y z : H} {δ : ℝ}
    (h : IsInexactProx g y z δ) : 0 ≤ δ := h.1

/-- Defining variational inequality extracted from `IsInexactProx`. -/
theorem IsInexactProx.le_iInf_add {g : H → EReal} {y z : H} {δ : ℝ}
    (h : IsInexactProx g y z δ) :
    g z + ((‖z - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
      (⨅ x : H, g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal)) + ((δ ^ 2 / 2 : ℝ) : EReal) := h.2

private lemma coe_mul_coe_inv_mul {γ : ℝ} (hγ : 0 < γ) (a : EReal) :
    (γ : EReal) * (((γ⁻¹ : ℝ) : EReal) * a) = a := by
  induction a with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hγ), EReal.coe_mul_bot_of_pos hγ]
  | top =>
    rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hγ), EReal.coe_mul_top_of_pos hγ]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hγ.ne']

private lemma coe_mul_moreauYosida_eq_iInf {g : H → EReal} (hg_bot : ∀ x, g x ≠ ⊥)
    {γ : ℝ} (hγ : 0 < γ) (y : H) :
    (⨅ x : H, (γ : EReal) * g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal)) =
      (γ : EReal) * TauCeti.moreauYosida g (⟨γ, hγ.le⟩ : ℝ≥0) y := by
  let γNN : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγNN : 0 < γNN := hγ
  have hγNN_coe : (γNN : ℝ) = γ := rfl
  have hterm (x : H) :
      (γ : EReal) * g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal) =
        (γ : EReal) * (g x + (edist y x ^ 2 / (2 * γNN) : ℝ≥0∞)) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγNN y x, dist_eq_norm, norm_sub_rev y x]
    rcases eq_or_ne (g x) ⊤ with htop | htop
    · rw [htop, EReal.coe_mul_top_of_pos hγ, EReal.top_add_coe, EReal.top_add_coe,
        EReal.coe_mul_top_of_pos hγ]
    · rw [← EReal.coe_toReal htop (hg_bot x), ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_mul, EReal.coe_eq_coe_iff, hγNN_coe]
      field_simp
  simp_rw [hterm]
  change (⨅ x : H, (γ : EReal) * (g x + (edist y x ^ 2 / (2 * γNN) : ℝ≥0∞))) =
    (γ : EReal) * TauCeti.moreauYosida g γNN y
  rw [TauCeti.moreauYosida_eq_iInf]
  refine le_antisymm ?_ ?_
  · set a : EReal := ⨅ x : H, (γ : EReal) * (g x + (edist y x ^ 2 / (2 * γNN) : ℝ≥0∞))
    have ha_le :
        ((γ⁻¹ : ℝ) : EReal) * a ≤ ⨅ x : H, (g x + (edist y x ^ 2 / (2 * γNN) : ℝ≥0∞)) := by
      refine le_iInf fun x ↦ ?_
      rw [← EReal.coe_mul_le_coe_mul_iff hγ, coe_mul_coe_inv_mul hγ a]
      exact iInf_le _ x
    calc a = (γ : EReal) * (((γ⁻¹ : ℝ) : EReal) * a) := (coe_mul_coe_inv_mul hγ a).symm
      _ ≤ (γ : EReal) * ⨅ x : H, (g x + (edist y x ^ 2 / (2 * γNN) : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left ha_le (EReal.coe_nonneg.2 hγ.le)
  · refine le_iInf fun x ↦ ?_
    exact mul_le_mul_of_nonneg_left (iInf_le _ x) (EReal.coe_nonneg.2 hγ.le)

/-- Any `z` satisfying `z ≃_δ prox_{γ g}(y)` with `γ > 0` and proper `g` lies in `dom(g)`
(`g z ≠ ⊤`). -/
theorem ne_top_of_isInexactProx_scaled {g : H → EReal} (hg_p : TauCeti.IsProper g)
    {γ : ℝ} (hγ : 0 < γ) {y z : H} {δ : ℝ}
    (hz : IsInexactProx (fun x ↦ (γ : EReal) * g x) y z δ) : g z ≠ ⊤ := by
  obtain ⟨w₀, hw₀⟩ := hg_p.exists_ne_top
  have hle := hz.le_iInf_add
  have hiInf_le : (⨅ x : H, (γ : EReal) * g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal)) ≤
      (γ : EReal) * g w₀ + ((‖w₀ - y‖ ^ 2 / 2 : ℝ) : EReal) :=
    iInf_le (fun x : H ↦ (γ : EReal) * g x + ((‖x - y‖ ^ 2 / 2 : ℝ) : EReal)) w₀
  have hterm_lt : (γ : EReal) * g w₀ + ((‖w₀ - y‖ ^ 2 / 2 : ℝ) : EReal) < ⊤ := by
    rw [← EReal.coe_toReal hw₀ (hg_p.ne_bot w₀), ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  have hlt : (γ : EReal) * g z + ((‖z - y‖ ^ 2 / 2 : ℝ) : EReal) < ⊤ :=
    hle.trans_lt (EReal.add_lt_top (hiInf_le.trans_lt hterm_lt).ne (EReal.coe_ne_top _))
  intro htop
  rw [htop, EReal.coe_mul_top_of_pos hγ, EReal.top_add_coe] at hlt
  exact lt_irrefl ⊤ hlt

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real-valued characterization of `z ≃_δ prox_{γ g}(y)` via `TauCeti.moreauEnvelope`. -/
theorem isInexactProx_scaled_iff {g : H → EReal} (hg_p : TauCeti.IsProper g)
    (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_l : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (y z : H) (δ : ℝ) :
    IsInexactProx (fun x ↦ (γ : EReal) * g x) y z δ ↔
      0 ≤ δ ∧ g z ≠ ⊤ ∧
        (g z).toReal + ‖z - y‖ ^ 2 / (2 * γ) ≤
          TauCeti.moreauEnvelope g (⟨γ, hγ.le⟩ : ℝ≥0) y + δ ^ 2 / (2 * γ) := by
  let γNN : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγNN : 0 < γNN := hγ
  constructor
  · intro hz
    have hzt := ne_top_of_isInexactProx_scaled hg_p hγ hz
    have hle := hz.le_iInf_add
    rw [coe_mul_moreauYosida_eq_iInf hg_p.ne_bot hγ y,
      ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hg_p hg_c hg_l hγNN y,
      ← EReal.coe_toReal hzt (hg_p.ne_bot z), ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    refine ⟨hz.nonneg, hzt, ?_⟩
    have hmul : γ * ((g z).toReal + ‖z - y‖ ^ 2 / (2 * γ)) ≤
        γ * (TauCeti.moreauEnvelope g γNN y + δ ^ 2 / (2 * γ)) := by
      have h1 : γ * ((g z).toReal + ‖z - y‖ ^ 2 / (2 * γ)) =
          γ * (g z).toReal + ‖z - y‖ ^ 2 / 2 := by field_simp
      have h2 : γ * (TauCeti.moreauEnvelope g γNN y + δ ^ 2 / (2 * γ)) =
          γ * TauCeti.moreauEnvelope g γNN y + δ ^ 2 / 2 := by field_simp
      linarith
    exact le_of_mul_le_mul_left hmul hγ
  · rintro ⟨hδ, hzt, hreal⟩
    refine ⟨hδ, ?_⟩
    dsimp only
    rw [coe_mul_moreauYosida_eq_iInf hg_p.ne_bot hγ y,
      ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hg_p hg_c hg_l hγNN y,
      ← EReal.coe_toReal hzt (hg_p.ne_bot z), ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hreal hγ.le
    have h1 : γ * ((g z).toReal + ‖z - y‖ ^ 2 / (2 * γ)) =
        γ * (g z).toReal + ‖z - y‖ ^ 2 / 2 := by field_simp
    have h2 : γ * (TauCeti.moreauEnvelope g γNN y + δ ^ 2 / (2 * γ)) =
        γ * TauCeti.moreauEnvelope g γNN y + δ ^ 2 / 2 := by field_simp
    linarith

/-- Exact proximal points satisfy `prox_{γ g}(y) ≃_0 prox_{γ g}(y)`. -/
theorem isInexactProx_scaled_proximalMap {g : H → EReal} (hg_p : TauCeti.IsProper g)
    (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_l : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (y : H) :
    IsInexactProx (fun x ↦ (γ : EReal) * g x) y
      (TauCeti.proximalMap g (⟨γ, hγ.le⟩ : ℝ≥0) y) 0 := by
  let γNN : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγNN : 0 < γNN := hγ
  have hγNN_coe : (γNN : ℝ) = γ := rfl
  rw [isInexactProx_scaled_iff hg_p hg_c hg_l hγ]
  refine ⟨le_rfl, TauCeti.apply_proximalMap_ne_top hg_p hg_c hg_l hγNN y, ?_⟩
  have heq := TauCeti.moreauEnvelope_eq_toReal_add_div hg_p hg_c hg_l hγNN y
  rw [norm_sub_rev, hγNN_coe] at heq
  simp only [zero_pow two_ne_zero, zero_div, add_zero]
  exact heq.symm.le

/-- If `z` is a `δ`-inexact proximal point of `γ g` at `y` (`γ > 0`), then
`‖z - prox_{γ g}(y)‖ ≤ δ`. -/
theorem inexactProx_scaled_norm_sub_le {g : H → EReal} (hg_p : TauCeti.IsProper g)
    (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_l : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) {y z : H} {δ : ℝ}
    (hz : IsInexactProx (fun x ↦ (γ : EReal) * g x) y z δ) :
    ‖z - TauCeti.proximalMap g (⟨γ, hγ.le⟩ : ℝ≥0) y‖ ≤ δ := by
  let γNN : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγNN : 0 < γNN := hγ
  have hγNN_coe : (γNN : ℝ) = γ := rfl
  obtain ⟨hδ, hzt, hreal⟩ := (isInexactProx_scaled_iff hg_p hg_c hg_l hγ y z δ).1 hz
  have hstrong := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hg_p hg_c hg_l hγNN y hzt
  rw [norm_sub_rev y z, hγNN_coe] at hstrong
  have hdiv : ‖z - TauCeti.proximalMap g γNN y‖ ^ 2 / (2 * γ) ≤ δ ^ 2 / (2 * γ) := by
    change TauCeti.moreauEnvelope g γNN y + ‖z - TauCeti.proximalMap g γNN y‖ ^ 2 / (2 * γ) ≤
      (g z).toReal + ‖z - y‖ ^ 2 / (2 * γ) at hstrong
    linarith
  have hsq : ‖z - TauCeti.proximalMap g γNN y‖ ^ 2 ≤ δ ^ 2 :=
    (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * γ)).mp hdiv
  exact (abs_le_of_sq_le_sq' hsq hδ).2

/-- If `z` is a `δ`-inexact proximal point of `γ g` at `y` (`γ > 0`), there exist `δ₁, δ₂ ≥ 0`
and `e : H` such that `δ₁^2 + δ₂^2 ≤ δ^2`, `‖e‖ ≤ δ₂`, and
`γ⁻¹ • (y + e - z) ∈ ∂_{δ₁^2 / (2 γ)} g(z)`. -/
theorem exists_inexactProx_scaled_epsSubdiff {g : H → EReal} (hg_p : TauCeti.IsProper g)
    (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_l : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) {y z : H} {δ : ℝ}
    (hz : IsInexactProx (fun x ↦ (γ : EReal) * g x) y z δ) :
    ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ ^ 2 + δ₂ ^ 2 ≤ δ ^ 2 ∧ ∃ e : H, ‖e‖ ≤ δ₂ ∧
      γ⁻¹ • (y + e - z) ∈ TauCeti.epsSubdifferential (innerₗ H) g (δ₁ ^ 2 / (2 * γ)) z := by
  let γNN : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγNN : 0 < γNN := hγ
  have hγNN_coe : (γNN : ℝ) = γ := rfl
  obtain ⟨_, hzt, hreal⟩ := (isInexactProx_scaled_iff hg_p hg_c hg_l hγ y z δ).1 hz
  set p : H := TauCeti.proximalMap g γNN y
  set e : H := z - p
  set δ₂ : ℝ := ‖z - p‖
  have hδ₂ : 0 ≤ δ₂ := norm_nonneg _
  have hp_sub : γ⁻¹ • (y - p) ∈ TauCeti.subdifferential (innerₗ H) g p :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hg_p hg_c hg_l hγNN y
  have hsub_z := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp_sub hzt
  rw [innerₗ_apply_apply, real_inner_smul_right] at hsub_z
  set S : ℝ := (g z).toReal - (g p).toReal - γ⁻¹ * ⟪z - p, y - p⟫
  have hS_nonneg : 0 ≤ S := by dsimp [S]; linarith
  set δ₁ : ℝ := Real.sqrt (2 * γ * S)
  have hδ₁ : 0 ≤ δ₁ := Real.sqrt_nonneg _
  have hδ₁_sq : δ₁ ^ 2 = 2 * γ * S := Real.sq_sqrt (by positivity)
  have hnorm_diff :
      ‖z - y‖ ^ 2 - ‖y - p‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, y - p⟫ := by
    have hid : z - y = (z - p) - (y - p) := by abel
    rw [hid, norm_sub_sq_real]
    ring
  have hS_eq :
      S = ((g z).toReal + ‖z - y‖ ^ 2 / (2 * γ) - TauCeti.moreauEnvelope g γNN y) -
        δ₂ ^ 2 / (2 * γ) := by
    have henv := TauCeti.moreauEnvelope_eq_toReal_add_div hg_p hg_c hg_l hγNN y
    rw [hγNN_coe] at henv
    dsimp [S, δ₂, p] at *
    have hdiv : ‖z - y‖ ^ 2 / (2 * γ) - ‖y - TauCeti.proximalMap g γNN y‖ ^ 2 / (2 * γ) =
        ‖z - TauCeti.proximalMap g γNN y‖ ^ 2 / (2 * γ) -
          γ⁻¹ * ⟪z - TauCeti.proximalMap g γNN y, y - TauCeti.proximalMap g γNN y⟫ := by
      rw [← sub_div, hnorm_diff]; field_simp
    linarith
  have hsum_sq : δ₁ ^ 2 + δ₂ ^ 2 ≤ δ ^ 2 := by
    have hle_env :
        (g z).toReal + ‖z - y‖ ^ 2 / (2 * γ) - TauCeti.moreauEnvelope g γNN y ≤ δ ^ 2 / (2 * γ) :=
      sub_le_iff_le_add'.mpr hreal
    have hmul : 2 * γ * S + δ₂ ^ 2 ≤ δ ^ 2 := by
      have h2γS : 2 * γ * S = 2 * γ *
          ((g z).toReal + ‖z - y‖ ^ 2 / (2 * γ) - TauCeti.moreauEnvelope g γNN y) - δ₂ ^ 2 := by
        rw [hS_eq]; field_simp
      linarith [mul_le_mul_of_nonneg_left hle_env (by positivity : 0 ≤ 2 * γ),
        show 2 * γ * (δ ^ 2 / (2 * γ)) = δ ^ 2 by field_simp]
    linarith
  refine ⟨δ₁, δ₂, hδ₁, hδ₂, hsum_sq, e, le_rfl, ?_⟩
  rw [TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ H) hg_p.ne_bot hzt]
  intro w hw
  have hsub_w := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp_sub hw
  rw [innerₗ_apply_apply, real_inner_smul_right] at hsub_w
  have he_eq : y + e - z = y - p := by dsimp [e]; abel
  have hS_div : δ₁ ^ 2 / (2 * γ) = S := by rw [hδ₁_sq]; field_simp
  rw [innerₗ_apply_apply, he_eq, real_inner_smul_right, hS_div]
  have hinner : ⟪w - p, y - p⟫ = ⟪w - z, y - p⟫ + ⟪z - p, y - p⟫ := by
    rw [show w - p = (w - z) + (z - p) by abel, inner_add_left]
  rw [hinner] at hsub_w
  dsimp [S]
  linarith

/-- Combined norm-distance and `ε`-subdifferential error-splitting properties for a `δ`-inexact
proximal point of `γ g` at `y`. -/
theorem inexactProx_scaled_properties {g : H → EReal} (hg_p : TauCeti.IsProper g)
    (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_l : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) {y z : H} {δ : ℝ}
    (hz : IsInexactProx (fun x ↦ (γ : EReal) * g x) y z δ) :
    ‖z - TauCeti.proximalMap g (⟨γ, hγ.le⟩ : ℝ≥0) y‖ ≤ δ ∧
      ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ ^ 2 + δ₂ ^ 2 ≤ δ ^ 2 ∧ ∃ e : H, ‖e‖ ≤ δ₂ ∧
        γ⁻¹ • (y + e - z) ∈ TauCeti.epsSubdifferential (innerₗ H) g (δ₁ ^ 2 / (2 * γ)) z :=
  ⟨inexactProx_scaled_norm_sub_le hg_p hg_c hg_l hγ hz,
    exists_inexactProx_scaled_epsSubdiff hg_p hg_c hg_l hγ hz⟩

end InexactProximal

/-! ### Algorithm 1.3 (deterministic inexact FISTA) and exact gradient mapping -/

section DeterministicAlgo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Deterministic inexact FISTA trajectory predicate for `(f, g)` with stepsize `γ > 0`, admissible
Nesterov weights `t`, proximal tolerances `δ`, gradient perturbations `b`, and initialization
`x₀ = y₀`. -/
def IsInexactFISTA (f : H → ℝ) (g : H → EReal) (γ : ℝ) (t δ : ℕ → ℝ) (b x y : ℕ → H) : Prop :=
  0 < γ ∧ TauCeti.IsNesterovWeightSeq t ∧ (∀ k, 0 ≤ δ k) ∧ y 0 = x 0 ∧
    ∀ k : ℕ,
      IsInexactProx (fun w ↦ (γ : EReal) * g w)
        (y k - γ • (gradient f (y k) + b k)) (x (k + 1)) (δ k) ∧
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)

/-- Defining formula for `IsInexactFISTA`. -/
theorem isInexactFISTA_def (f : H → ℝ) (g : H → EReal) (γ : ℝ) (t δ : ℕ → ℝ) (b x y : ℕ → H) :
    IsInexactFISTA f g γ t δ b x y =
      (0 < γ ∧ TauCeti.IsNesterovWeightSeq t ∧ (∀ k, 0 ≤ δ k) ∧ y 0 = x 0 ∧
        ∀ k : ℕ,
          IsInexactProx (fun w ↦ (γ : EReal) * g w)
            (y k - γ • (gradient f (y k) + b k)) (x (k + 1)) (δ k) ∧
          y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) := by rfl

/-- Characterization of `IsInexactFISTA`. -/
@[simp, grind =]
theorem isInexactFISTA_iff {f : H → ℝ} {g : H → EReal} {γ : ℝ} {t δ : ℕ → ℝ} {b x y : ℕ → H} :
    IsInexactFISTA f g γ t δ b x y ↔
      0 < γ ∧ TauCeti.IsNesterovWeightSeq t ∧ (∀ k, 0 ≤ δ k) ∧ y 0 = x 0 ∧
        ∀ k : ℕ,
          IsInexactProx (fun w ↦ (γ : EReal) * g w)
            (y k - γ • (gradient f (y k) + b k)) (x (k + 1)) (δ k) ∧
          y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := by rfl

namespace IsInexactFISTA

variable {f : H → ℝ} {g : H → EReal} {γ : ℝ} {t δ : ℕ → ℝ} {b x y : ℕ → H}

/-- Strict positivity `0 < γ` of the stepsize. -/
theorem pos_gamma (h : IsInexactFISTA f g γ t δ b x y) : 0 < γ := h.1

/-- Admissibility of the momentum weights `t`. -/
theorem weights (h : IsInexactFISTA f g γ t δ b x y) : TauCeti.IsNesterovWeightSeq t := h.2.1

/-- Nonnegativity of proximal error tolerances `δ k`. -/
theorem nonneg_delta (h : IsInexactFISTA f g γ t δ b x y) (k : ℕ) : 0 ≤ δ k := h.2.2.1 k

/-- Initial extrapolation agreement `y 0 = x 0`. -/
theorem y_zero (h : IsInexactFISTA f g γ t δ b x y) : y 0 = x 0 := h.2.2.2.1

/-- Inexact proximal update at step `k`. -/
theorem x_succ (h : IsInexactFISTA f g γ t δ b x y) (k : ℕ) :
    IsInexactProx (fun w ↦ (γ : EReal) * g w)
      (y k - γ • (gradient f (y k) + b k)) (x (k + 1)) (δ k) := (h.2.2.2.2 k).1

/-- Extrapolation update at step `k`. -/
theorem y_succ (h : IsInexactFISTA f g γ t δ b x y) (k : ℕ) :
    y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := (h.2.2.2.2 k).2

/-- Under `IsInexactFISTA` and properness of `g`, every iterate `x (k + 1)` lies in `dom(g)`. -/
theorem g_x_succ_ne_top (h : IsInexactFISTA f g γ t δ b x y)
    (hg_p : TauCeti.IsProper g) (k : ℕ) : g (x (k + 1)) ≠ ⊤ :=
  ne_top_of_isInexactProx_scaled hg_p h.pos_gamma (h.x_succ k)

end IsInexactFISTA

/-- Deterministic proximal-gradient mapping `G_γ(y) = γ⁻¹ • (y - prox_{γ g}(y - γ ∇f(y)))`. -/
def exactGradMap (f : H → ℝ) (g : H → EReal) (γ : ℝ) (y : H) : H :=
  TauCeti.gradMapping (gradient f) g (Real.toNNReal γ) y

/-- Defining formula for `exactGradMap`. -/
theorem exactGradMap_def (f : H → ℝ) (g : H → EReal) (γ : ℝ) (y : H) :
    exactGradMap f g γ y = TauCeti.gradMapping (gradient f) g (Real.toNNReal γ) y := by rfl

/-- Formula `exactGradMap f g γ y = γ⁻¹ • (y - prox_{γ g}(y - γ ∇f(y)))` for `γ > 0`. -/
theorem exactGradMap_of_pos (f : H → ℝ) (g : H → EReal) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    exactGradMap f g γ y =
      γ⁻¹ • (y - TauCeti.proximalMap g (⟨γ, hγ.le⟩ : ℝ≥0) (y - γ • gradient f y)) := by
  have hnn : 0 < Real.toNNReal γ := Real.toNNReal_pos.2 hγ
  have hcoe : Real.toNNReal γ = (⟨γ, hγ.le⟩ : ℝ≥0) := Real.toNNReal_of_nonneg hγ.le
  rw [exactGradMap_def, TauCeti.gradMapping_of_pos _ _ hnn, TauCeti.proxGradStep_def,
    Real.coe_toNNReal _ hγ.le, hcoe]

/-- For `g = 0` and `γ > 0`, `exactGradMap f 0 γ y = gradient f y`. -/
theorem exactGradMap_zero (f : H → ℝ) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    exactGradMap f 0 γ y = gradient f y := by
  rw [exactGradMap_def, TauCeti.gradMapping_zero_regularizer _ (Real.toNNReal_pos.2 hγ)]

end DeterministicAlgo

end Papers.arxiv_2511_12665

end
