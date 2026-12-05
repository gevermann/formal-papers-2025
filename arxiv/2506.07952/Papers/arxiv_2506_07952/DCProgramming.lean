module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# DC Programming, ε-Criticality, and Inexact DCA (`arXiv:2506.07952`)

Formalization of the DC programming objective (`+∞ - (+∞) = +∞`), `ε`-criticality comparison
(`prop:criticality`), inexact DCA properties (`prop:DCAproperties`), and a nontrivial quadratic
DCA witness from George Orfanides, Tim Hoheisel, and Marwa El Halabi, *Discrete and Continuous
Difference of Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **DC objectives & ε-criticality**: `Papers.arxiv_2506_07952.dcObjective`,
  `Papers.arxiv_2506_07952.IsEpsCriticalPoint`,
  `Papers.arxiv_2506_07952.prop_criticality`,
  `Papers.arxiv_2506_07952.prop_criticality_toReal`.
- **Inexact DCA**: `Papers.arxiv_2506_07952.IsDCASeq`,
  `Papers.arxiv_2506_07952.prop_DCAproperties_descent`,
  `Papers.arxiv_2506_07952.prop_DCAproperties_descent_ereal`,
  `Papers.arxiv_2506_07952.prop_DCAproperties_critical`,
  `Papers.arxiv_2506_07952.prop_DCAproperties_isEpsCriticalPoint`,
  `Papers.arxiv_2506_07952.prop_DCAproperties_rate`,
  `Papers.arxiv_2506_07952.prop_DCAproperties`,
  `Papers.arxiv_2506_07952.nontrivial_dca_witness`,
  `Papers.arxiv_2506_07952.erratum_dca_rate_one_based_counterexample`.

## Source correspondence

- `preliminaries.tex`: all declarations.

## Formalization Notes

- `preliminaries.tex:6, 269` (`\label{prop:DCAproperties}`, item (c)): `[T - 1]` is defined at
  line 6 as `{1, ..., T - 1}`, which is empty for `T = 1` and fails when `T = 2, ε_x = 1`
  (`erratum_dca_rate_one_based_counterexample`). The proof telescopes over `t = 0 .. T - 1`
  (`Fin T`, i.e., `[0 : T - 1]`), matching `prop_DCAproperties_rate`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section DCProgramming

/-- The DC objective `(g - h)(x)` with the DC convention `+∞ - (+∞) = +∞` realized via
`VariationalAnalysis.erealDomSub`. -/
noncomputable def dcObjective {E : Type*} (g h : E → EReal) (x : E) : EReal :=
  VariationalAnalysis.erealDomSub (g x) (h x)

/-- Definitional unfolding of `Papers.arxiv_2506_07952.dcObjective`. -/
theorem dcObjective_def {E : Type*} (g h : E → EReal) (x : E) :
    dcObjective g h x = VariationalAnalysis.erealDomSub (g x) (h x) := rfl

@[simp]
theorem dcObjective_eq_top_of_eq_top {E : Type*} {g h : E → EReal} {x : E} (hg : g x = ⊤) :
    dcObjective g h x = ⊤ := by
  rw [dcObjective_def, hg, VariationalAnalysis.erealDomSub_top_left]

/-- When `g x ≠ ⊤`, `dcObjective g h x` reduces to standard `EReal` subtraction `g x - h x`. -/
theorem dcObjective_of_ne_top {E : Type*} {g h : E → EReal} {x : E} (hg : g x ≠ ⊤) :
    dcObjective g h x = g x - h x := by
  rw [dcObjective_def, VariationalAnalysis.erealDomSub_of_ne_top hg]

@[simp]
theorem dcObjective_coe {E : Type*} (g h : E → ℝ) (x : E) :
    dcObjective (fun z ↦ (g z : EReal)) (fun z ↦ (h z : EReal)) x = ((g x - h x : ℝ) : EReal) := by
  rw [dcObjective_def, VariationalAnalysis.erealDomSub_coe_coe]

@[simp]
theorem dcObjective_zero_right {E : Type*} (g : E → EReal) (x : E) :
    dcObjective g (fun _ ↦ 0) x = g x := by
  rw [dcObjective_def, VariationalAnalysis.erealDomSub_zero_right]

/-- At points where both `g x` and `h x` are finite, `dcObjective g h x` equals the coercion of
`(g x).toReal - (h x).toReal`. -/
theorem dcObjective_eq_coe_toReal {E : Type*} {g h : E → EReal} {x : E}
    (hg_bot : g x ≠ ⊥) (hg_top : g x ≠ ⊤) (hh_bot : h x ≠ ⊥) (hh_top : h x ≠ ⊤) :
    dcObjective g h x = (((g x).toReal - (h x).toReal : ℝ) : EReal) := by
  rw [dcObjective_of_ne_top hg_top, EReal.coe_sub, EReal.coe_toReal hg_top hg_bot,
    EReal.coe_toReal hh_top hh_bot]

/-- Real representative of `dcObjective g h x` when `g x` and `h x` are both finite. -/
theorem toReal_dcObjective {E : Type*} {g h : E → EReal} {x : E}
    (hg_bot : g x ≠ ⊥) (hg_top : g x ≠ ⊤) (hh_bot : h x ≠ ⊥) (hh_top : h x ≠ ⊤) :
    (dcObjective g h x).toReal = (g x).toReal - (h x).toReal := by
  rw [dcObjective_eq_coe_toReal hg_bot hg_top hh_bot hh_top, EReal.toReal_coe]

/-- A point `x` is an `ε`-critical point of `g - h` with respect to pairing `B` if
`∂_ε g(x) ∩ ∂h(x)` is nonempty. -/
def IsEpsCriticalPoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g h : E → EReal) (ε : ℝ) (x : E) : Prop :=
  (TauCeti.epsSubdifferential B g ε x ∩ TauCeti.subdifferential B h x).Nonempty

/-- Definitional unfolding of `Papers.arxiv_2506_07952.IsEpsCriticalPoint`. -/
theorem isEpsCriticalPoint_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g h : E → EReal) (ε : ℝ) (x : E) :
    IsEpsCriticalPoint B g h ε x =
      (TauCeti.epsSubdifferential B g ε x ∩ TauCeti.subdifferential B h x).Nonempty := rfl

@[simp, grind =]
theorem isEpsCriticalPoint_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g h : E → EReal) (ε : ℝ) (x : E) :
    IsEpsCriticalPoint B g h ε x ↔
      (TauCeti.epsSubdifferential B g ε x ∩ TauCeti.subdifferential B h x).Nonempty := Iff.rfl

private lemma dcObjective_le_of_mem_eps_mem_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal} (hg_bot : ∀ z, g z ≠ ⊥)
    (hh_bot : ∀ z, h z ≠ ⊥) {ε : ℝ} {x x' : E} {y : E}
    (hyg : y ∈ TauCeti.epsSubdifferential B g ε x) (hyh : y ∈ TauCeti.subdifferential B h x') :
    dcObjective g h x ≤ dcObjective g h x' + (ε : EReal) := by
  have hgx_top : g x ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential B hyg
  have hhx'_top : h x' ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential B hyh
  rcases eq_or_ne (g x') ⊤ with hgx'_top | hgx'_top
  · rw [dcObjective_eq_top_of_eq_top hgx'_top, EReal.top_add_coe]; exact le_top
  rcases eq_or_ne (h x) ⊤ with hhx_top | hhx_top
  · rw [dcObjective_of_ne_top hgx_top, hhx_top, ← EReal.coe_toReal hgx_top (hg_bot x)]
    simp
  have hg_ineq := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential B hyg hgx'_top
  have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential B hyh hhx_top
  have hflip : B (x - x') y = -B (x' - x) y := by
    rw [← neg_sub x' x, map_neg, LinearMap.neg_apply]
  rw [dcObjective_eq_coe_toReal (hg_bot x) hgx_top (hh_bot x) hhx_top,
    dcObjective_eq_coe_toReal (hg_bot x') hgx'_top (hh_bot x') hhx'_top,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Criticality value comparison (`prop:criticality`)**: if `g, h ∈ Γ₀(E)` and
`∂_ε g(x) ∩ ∂h(x')` is nonempty (which automatically implies `0 ≤ ε`), then
`(g - h)(x) ≤ (g - h)(x') + ε`. -/
theorem prop_criticality {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (hh : VariationalAnalysis.InGamma0 h)
    {ε : ℝ} {x x' : E}
    (hcrit : (TauCeti.epsSubdifferential B g ε x ∩ TauCeti.subdifferential B h x').Nonempty) :
    dcObjective g h x ≤ dcObjective g h x' + (ε : EReal) :=
  let ⟨_, hyg, hyh⟩ := hcrit; dcObjective_le_of_mem_eps_mem_sub hg.ne_bot hh.ne_bot hyg hyh

/-- Real-representative form of `prop_criticality` when `h x ≠ ⊤` and `g x' ≠ ⊤` (so both DC
objective values are finite). -/
theorem prop_criticality_toReal {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (hh : VariationalAnalysis.InGamma0 h)
    {ε : ℝ} {x x' : E}
    (hcrit : (TauCeti.epsSubdifferential B g ε x ∩ TauCeti.subdifferential B h x').Nonempty)
    (hx_h : h x ≠ ⊤) (hx'_g : g x' ≠ ⊤) :
    (dcObjective g h x).toReal ≤ (dcObjective g h x').toReal + ε := by
  obtain ⟨y, hyg, hyh⟩ := hcrit
  have hle := prop_criticality hg hh ⟨y, hyg, hyh⟩
  have hgx_top := TauCeti.ne_top_of_mem_epsSubdifferential B hyg
  have hhx'_top := TauCeti.ne_top_of_mem_subdifferential B hyh
  rw [dcObjective_eq_coe_toReal (hg.ne_bot x) hgx_top (hh.ne_bot x) hx_h,
    dcObjective_eq_coe_toReal (hg.ne_bot x') hx'_g (hh.ne_bot x') hhx'_top,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rwa [toReal_dcObjective (hg.ne_bot x) hgx_top (hh.ne_bot x) hx_h,
    toReal_dcObjective (hg.ne_bot x') hx'_g (hh.ne_bot x') hhx'_top]

/-- Inexact DCA iterate sequence `(x, y)` with subproblem primal tolerance `ε_x`: `g (x 0) ≠ ⊤`,
and at every step `t`, `y t ∈ ∂h(x t)`, `g (x (t + 1)) ≠ ⊤`, and `x (t + 1)` is an
`ε_x`-minimizer of `z ↦ g z - B z (y t)`. -/
def IsDCASeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g h : E → EReal) (ε_x : ℝ) (x y : ℕ → E) : Prop :=
  g (x 0) ≠ ⊤ ∧ ∀ t : ℕ, y t ∈ TauCeti.subdifferential B h (x t) ∧ g (x (t + 1)) ≠ ⊤ ∧
    ∀ z : E, g (x (t + 1)) - (B (x (t + 1)) (y t) : EReal) ≤
      g z - (B z (y t) : EReal) + (ε_x : EReal)

/-- Definitional unfolding of `Papers.arxiv_2506_07952.IsDCASeq`. -/
theorem isDCASeq_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g h : E → EReal) (ε_x : ℝ) (x y : ℕ → E) :
    IsDCASeq B g h ε_x x y = (g (x 0) ≠ ⊤ ∧ ∀ t : ℕ, y t ∈ TauCeti.subdifferential B h (x t) ∧
      g (x (t + 1)) ≠ ⊤ ∧ ∀ z : E, g (x (t + 1)) - (B (x (t + 1)) (y t) : EReal) ≤
        g z - (B z (y t) : EReal) + (ε_x : EReal)) := rfl

@[simp, grind =]
theorem isDCASeq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g h : E → EReal) (ε_x : ℝ) (x y : ℕ → E) :
    IsDCASeq B g h ε_x x y ↔ g (x 0) ≠ ⊤ ∧ ∀ t : ℕ, y t ∈ TauCeti.subdifferential B h (x t) ∧
      g (x (t + 1)) ≠ ⊤ ∧ ∀ z : E, g (x (t + 1)) - (B (x (t + 1)) (y t) : EReal) ≤
        g z - (B z (y t) : EReal) + (ε_x : EReal) := Iff.rfl

namespace IsDCASeq

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal} {ε_x : ℝ} {x y : ℕ → E}

/-- Every DCA iterate `x t` has `g (x t) ≠ ⊤`. -/
theorem g_ne_top (hdca : IsDCASeq B g h ε_x x y) (t : ℕ) : g (x t) ≠ ⊤ := by
  cases t with | zero => exact hdca.1 | succ k => exact (hdca.2 k).2.1

/-- Every DCA dual iterate satisfies `y t ∈ ∂h(x t)`. -/
theorem mem_subdifferential_h (hdca : IsDCASeq B g h ε_x x y) (t : ℕ) :
    y t ∈ TauCeti.subdifferential B h (x t) := (hdca.2 t).1

/-- Every DCA iterate `x t` has `h (x t) ≠ ⊤`. -/
theorem h_ne_top (hdca : IsDCASeq B g h ε_x x y) (t : ℕ) : h (x t) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential B (hdca.mem_subdifferential_h t)

/-- Every DCA iterate `x t` has `h (x t) ≠ ⊥`. -/
theorem h_ne_bot (hdca : IsDCASeq B g h ε_x x y) (t : ℕ) : h (x t) ≠ ⊥ :=
  TauCeti.ne_bot_of_mem_subdifferential B (hdca.mem_subdifferential_h t)

/-- Every DCA iterate `x t` has finite DC objective value `dcObjective g h (x t) ≠ ⊤`. -/
theorem dcObjective_ne_top (hdca : IsDCASeq B g h ε_x x y) (t : ℕ) :
    dcObjective g h (x t) ≠ ⊤ := by
  rw [dcObjective_of_ne_top (hdca.g_ne_top t), sub_eq_add_neg]
  exact EReal.add_ne_top (hdca.g_ne_top t) (by simpa [EReal.neg_eq_top_iff] using hdca.h_ne_bot t)

private lemma subproblem_toReal_le (hdca : IsDCASeq B g h ε_x x y)
    (hg_bot : ∀ w, g w ≠ ⊥) (t : ℕ) {z : E} (hz : g z ≠ ⊤) :
    (g (x (t + 1))).toReal - B (x (t + 1)) (y t) ≤ (g z).toReal - B z (y t) + ε_x := by
  have hle := (hdca.2 t).2.2 z
  rw [← EReal.coe_toReal (hdca.g_ne_top (t + 1)) (hg_bot _), ← EReal.coe_toReal hz (hg_bot _),
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

end IsDCASeq

/-- **Inexact DCA descent (real representative, `prop:DCAproperties` item a)**:
`(g - h)(x_{t+1}) ≤ (g - h)(x_t) + ε_x`. -/
theorem prop_DCAproperties_descent {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {ε_x : ℝ} {x y : ℕ → E}
    (hdca : IsDCASeq B g h ε_x x y) (t : ℕ) :
    (dcObjective g h (x (t + 1))).toReal ≤ (dcObjective g h (x t)).toReal + ε_x := by
  have hg_sub := hdca.subproblem_toReal_le hg.ne_bot t (hdca.g_ne_top t)
  have hh_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential B
    (hdca.mem_subdifferential_h t) (hdca.h_ne_top (t + 1))
  rw [map_sub, LinearMap.sub_apply] at hh_sub
  rw [toReal_dcObjective (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _) (hdca.h_ne_top _),
    toReal_dcObjective (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _) (hdca.h_ne_top _)]
  linarith

/-- **Inexact DCA descent (`EReal` version, `prop:DCAproperties` item a)**:
`dcObjective g h (x (t + 1)) ≤ dcObjective g h (x t) + ε_x`. -/
theorem prop_DCAproperties_descent_ereal {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {ε_x : ℝ} {x y : ℕ → E}
    (hdca : IsDCASeq B g h ε_x x y) (t : ℕ) :
    dcObjective g h (x (t + 1)) ≤ dcObjective g h (x t) + (ε_x : EReal) := by
  have hr := prop_DCAproperties_descent hg hdca t
  rw [toReal_dcObjective (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _) (hdca.h_ne_top _),
    toReal_dcObjective (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _) (hdca.h_ne_top _)] at hr
  rw [dcObjective_eq_coe_toReal (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _)
      (hdca.h_ne_top _),
    dcObjective_eq_coe_toReal (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _)
      (hdca.h_ne_top _), ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hr

/-- **Inexact DCA approximate criticality (`prop:DCAproperties` item b)**: if
`(g - h)(x_t) - (g - h)(x_{t+1}) ≤ ε`, then `y_t ∈ ∂_{ε + ε_x} g(x_t) ∩ ∂h(x_t)`. -/
theorem prop_DCAproperties_critical {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {ε ε_x : ℝ} {x y : ℕ → E}
    (hdca : IsDCASeq B g h ε_x x y) {t : ℕ}
    (hstep : (dcObjective g h (x t)).toReal - (dcObjective g h (x (t + 1))).toReal ≤ ε) :
    y t ∈ TauCeti.epsSubdifferential B g (ε + ε_x) (x t) ∩ TauCeti.subdifferential B h (x t) := by
  refine ⟨?_, hdca.mem_subdifferential_h t⟩
  refine (TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le B hg.ne_bot
    (hdca.g_ne_top t)).2 fun z hz ↦ ?_
  have hg_sub := hdca.subproblem_toReal_le hg.ne_bot t hz
  have hh_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential B
    (hdca.mem_subdifferential_h t) (hdca.h_ne_top (t + 1))
  rw [toReal_dcObjective (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _) (hdca.h_ne_top _),
    toReal_dcObjective (hg.ne_bot _) (hdca.g_ne_top _) (hdca.h_ne_bot _) (hdca.h_ne_top _)]
    at hstep
  rw [map_sub, LinearMap.sub_apply] at hh_sub ⊢
  linarith

/-- Corollary of `prop_DCAproperties_critical`: `x t` is an `(ε + ε_x)`-critical point of
`g - h`. -/
theorem prop_DCAproperties_isEpsCriticalPoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {ε ε_x : ℝ} {x y : ℕ → E}
    (hdca : IsDCASeq B g h ε_x x y) {t : ℕ}
    (hstep : (dcObjective g h (x t)).toReal - (dcObjective g h (x (t + 1))).toReal ≤ ε) :
    IsEpsCriticalPoint B g h (ε + ε_x) (x t) :=
  ⟨y t, prop_DCAproperties_critical hg hdca hstep⟩

/-- **Inexact DCA `O(1/T)` rate (`prop:DCAproperties` item c)**: given a finite lower bound
`fStar` on `g - h` and `0 < T`, some iterate `t : Fin T` has objective decrease at most
`((g - h)(x_0) - fStar) / T`. -/
theorem prop_DCAproperties_rate {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {ε_x : ℝ} {x y : ℕ → E}
    (hdca : IsDCASeq B g h ε_x x y)
    {fStar : ℝ} (hfStar : ∀ z : E, (fStar : EReal) ≤ dcObjective g h z)
    {T : ℕ} (hT : 0 < T) :
    ∃ t : Fin T, (dcObjective g h (x t)).toReal - (dcObjective g h (x (t + 1))).toReal ≤
      ((dcObjective g h (x 0)).toReal - fStar) / (T : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ (dcObjective g h (x k)).toReal
  have hfT : fStar ≤ f T := by
    have hlb := hfStar (x T)
    rw [dcObjective_eq_coe_toReal (hg.ne_bot _) (hdca.g_ne_top T) (hdca.h_ne_bot T)
      (hdca.h_ne_top T), EReal.coe_le_coe_iff] at hlb
    have htr := toReal_dcObjective (hg.ne_bot _) (hdca.g_ne_top T) (hdca.h_ne_bot T)
      (hdca.h_ne_top T)
    dsimp only [f]; linarith
  have hsum : ∑ t : Fin T, (f t - f (t + 1)) = f 0 - f T := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f k - f (k + 1)) T]
    exact Finset.sum_range_sub' f T
  by_contra! hgt
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hlt : ∑ _t : Fin T, (f 0 - fStar) / (T : ℝ) < ∑ t : Fin T, (f t - f (t + 1)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hgt t
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne', hsum] at hlt
  linarith

/-- **Inexact DCA properties (`prop:DCAproperties`)**: combines descent, approximate criticality,
and `O(1/T)` suboptimality decrease rate. -/
theorem prop_DCAproperties {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {g h : E → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {ε ε_x : ℝ} {x y : ℕ → E}
    (hdca : IsDCASeq B g h ε_x x y) :
    (∀ t : ℕ, dcObjective g h (x (t + 1)) ≤ dcObjective g h (x t) + (ε_x : EReal) ∧
        (dcObjective g h (x (t + 1))).toReal ≤ (dcObjective g h (x t)).toReal + ε_x) ∧
      (∀ t : ℕ,
        (dcObjective g h (x t)).toReal - (dcObjective g h (x (t + 1))).toReal ≤ ε →
        y t ∈ TauCeti.epsSubdifferential B g (ε + ε_x) (x t) ∩
          TauCeti.subdifferential B h (x t) ∧
        IsEpsCriticalPoint B g h (ε + ε_x) (x t)) ∧
      (∀ fStar : ℝ, (∀ z : E, (fStar : EReal) ≤ dcObjective g h z) →
        ∀ T : ℕ, 0 < T →
          ∃ t : Fin T, (dcObjective g h (x t)).toReal - (dcObjective g h (x (t + 1))).toReal ≤
            ((dcObjective g h (x 0)).toReal - fStar) / (T : ℝ)) :=
  ⟨fun t ↦ ⟨prop_DCAproperties_descent_ereal hg hdca t,
      prop_DCAproperties_descent hg hdca t⟩,
    fun t hstep ↦ ⟨prop_DCAproperties_critical hg hdca (t := t) hstep,
      prop_DCAproperties_isEpsCriticalPoint hg hdca (t := t) hstep⟩,
    fun _ hfStar _ hT ↦ prop_DCAproperties_rate hg hdca hfStar hT⟩

private lemma inGamma0_coe_of_convexOn_continuous {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) :
    VariationalAnalysis.InGamma0 (fun z : ℝ ↦ (φ z : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at h₁ h₂ ⊢
  have hle := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hle
  nlinarith

/-- Non-vacuity witness for `IsDCASeq` and `prop_DCAproperties`: on `ℝ` with `g(z) = z^2 / 2` and
`h(z) = z^2 / 4 + z`, exact DCA starting at `x 0 = 0` generates the strictly increasing sequence
`x t = 2 - 2 / 2^t` bounded below by `-1`. -/
theorem nontrivial_dca_witness :
    let B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let g : ℝ → EReal := fun z ↦ ((z ^ 2 / 2 : ℝ) : EReal)
    let h : ℝ → EReal := fun z ↦ ((z ^ 2 / 4 + z : ℝ) : EReal)
    let x : ℕ → ℝ := fun t ↦ 2 - 2 / ((2 : ℝ) ^ t)
    let y : ℕ → ℝ := fun t ↦ 2 - 1 / ((2 : ℝ) ^ t)
    VariationalAnalysis.InGamma0 g ∧ VariationalAnalysis.InGamma0 h ∧
    IsDCASeq B g h 0 x y ∧ x 0 ≠ x 1 ∧
    ∀ z : ℝ, ((-1 : ℝ) : EReal) ≤ dcObjective g h z := by
  intro B g h x y
  have hsq_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
        linear_combination (a * u ^ 2 + b * v ^ 2) * hab.symm
      nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]⟩
  have hg_c : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 2) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hsq_conv.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hh_q : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 4) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hsq_conv.smul (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
  have hg : VariationalAnalysis.InGamma0 g :=
    inGamma0_coe_of_convexOn_continuous hg_c (by fun_prop)
  have hh : VariationalAnalysis.InGamma0 h := inGamma0_coe_of_convexOn_continuous
    (hh_q.add ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ)) (by fun_prop)
  have hdca : IsDCASeq B g h 0 x y := by
    refine ⟨EReal.coe_ne_top _, fun t ↦ ⟨?_, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]; intro z
      have hyx : y t = x t / 2 + 1 := by simp only [x, y]; ring
      simp only [B, LinearMap.mul_apply']; rw [hyx]; nlinarith [sq_nonneg (z - x t)]
    · rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
      have hxy : x (t + 1) = y t := by simp only [x, y, pow_succ]; ring
      simp only [B, LinearMap.mul_apply']; rw [hxy]; nlinarith [sq_nonneg (z - y t)]
  refine ⟨hg, hh, hdca, by simp only [x, pow_zero, pow_one]; norm_num, fun z ↦ ?_⟩
  rw [dcObjective_coe, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (z / 2 - 1)]

/-- **Index-set erratum witness (`preliminaries.tex:6, 269`, `prop:DCAproperties` item c)**:
for `g(z) = z^2 / 2`, `h(z) = 0`, `ε_x = 1`, `x = (0, 1, 0, ...)`, `T = 2`, and `fStar = 0`,
`IsDCASeq B g h 1 x y` holds, yet the 1-based index set `[T - 1] = {1}` (`Finset.Icc 1 (T - 1)`)
violates `f(x_t) - f(x_{t+1}) ≤ (f(x_0) - fStar) / T` (`Fin T` (`[0 : T - 1]`) is required). -/
theorem erratum_dca_rate_one_based_counterexample :
    let B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let g : ℝ → EReal := fun z ↦ ((z ^ 2 / 2 : ℝ) : EReal)
    let h : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    let x : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 0
    let y : ℕ → ℝ := fun _ ↦ 0
    let T : ℕ := 2
    VariationalAnalysis.InGamma0 g ∧ VariationalAnalysis.InGamma0 h ∧
    IsDCASeq B g h 1 x y ∧ (∀ z : ℝ, ((0 : ℝ) : EReal) ≤ dcObjective g h z) ∧
    ∀ t ∈ Finset.Icc 1 (T - 1),
      ((dcObjective g h (x 0)).toReal - 0) / (T : ℝ) <
        (dcObjective g h (x t)).toReal - (dcObjective g h (x (t + 1))).toReal := by
  intro B g h x y T
  have hsq_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
        linear_combination (a * u ^ 2 + b * v ^ 2) * hab.symm
      nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]⟩
  have hg_c : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 2) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hsq_conv.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hg : VariationalAnalysis.InGamma0 g :=
    inGamma0_coe_of_convexOn_continuous hg_c (by fun_prop)
  have hh : VariationalAnalysis.InGamma0 h :=
    inGamma0_coe_of_convexOn_continuous (convexOn_const 0 convex_univ) continuous_const
  have hdca : IsDCASeq B g h 1 x y := by
    refine ⟨EReal.coe_ne_top _, fun t ↦ ⟨?_, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]; intro z; simp [B, y]
    · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsub : x (t + 1) = 0 ∨ x (t + 1) = 1 := by dsimp [x]; split_ifs <;> simp
      rcases hsub with hx0 | hx1
      · simp [hx0, B, y]; nlinarith [sq_nonneg z]
      · simp [hx1, B, y]; nlinarith [sq_nonneg z]
  refine ⟨hg, hh, hdca, fun z ↦ ?_, fun t ht ↦ ?_⟩
  · rw [dcObjective_coe, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg z]
  · have ht1 : t = 1 := by simp [T] at ht; omega
    subst ht1
    simp only [x, T, g, h, dcObjective_coe, EReal.toReal_coe]
    norm_num

end DCProgramming

end Papers.arxiv_2506_07952
