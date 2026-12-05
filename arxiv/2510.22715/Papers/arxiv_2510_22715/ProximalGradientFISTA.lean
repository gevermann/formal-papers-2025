/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Jalal Fadili, Dang-Khoa
   Nguyen, "The Iterates of Nesterov's Accelerated Algorithm Converge in The Critical Regimes",
   arXiv:2510.22715, https://arxiv.org/abs/2510.22715. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_2510_22715.WeakConvergence

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak Convergence of the Accelerated Proximal-Gradient Algorithm (FISTA)

This module formalizes Section 2.4 of `arXiv:2510.22715` (`nesterovcriticalregimes20251030.tex`),
extending Algorithm 1 and Theorem 1 to composite convex optimization problems
$\min_{x \in \mathcal{H}} \{ f(x) + g(x) \}$ where $f : \mathcal{H} \to \mathbb{R}$ is convex
and $L_{\nabla f}$-smooth and $g : \mathcal{H} \to \mathbb{R} \cup \{+\infty\}$ is proper,
convex, and lower semicontinuous with nonempty set of minimizers, together with concrete
joint-satisfiability witnesses on any nontrivial real Hilbert space.

## Main declarations

* `Papers.arxiv_2510_22715.compositeOptVal`,
  `Papers.arxiv_2510_22715.compositeOptVal_eq_of_isMinOn`,
  `Papers.arxiv_2510_22715.compositeOptVal_le_of_isMinOn`,
  `Papers.arxiv_2510_22715.isMinOn_erealCompositeObj_iff`: composite optimal value and
  minimizer characterizations for `TauCeti.erealCompositeObj f g`.
* `Papers.arxiv_2510_22715.proximalMap_mem_moreauYosidaResolvent`,
  `Papers.arxiv_2510_22715.fistaIter`, `Papers.arxiv_2510_22715.fistaExtrapIter`,
  `Papers.arxiv_2510_22715.fistaIter_succ_eq_proximalMap`,
  `Papers.arxiv_2510_22715.apply_fistaIter_ne_top_of_two_le`: Hilbert proximal operator
  variational characterization and FISTA forward–backward iterates.
* `Papers.arxiv_2510_22715.fistaStepEnergy`, `Papers.arxiv_2510_22715.fistaLyapunovEnergy`,
  `Papers.arxiv_2510_22715.fistaStepEnergy_nonneg_of_two_le`,
  `Papers.arxiv_2510_22715.fistaStepEnergy_succ_le`,
  `Papers.arxiv_2510_22715.antitoneOn_fistaStepEnergy`,
  `Papers.arxiv_2510_22715.exists_tendsto_fistaStepEnergy`,
  `Papers.arxiv_2510_22715.antitoneOn_fistaLyapunovEnergy`,
  `Papers.arxiv_2510_22715.exists_tendsto_fistaLyapunovEnergy`,
  `Papers.arxiv_2510_22715.tendsto_compositeObj_fistaIter`: composite step and Lyapunov
  energies, monotonicity, finite energy limits, and objective convergence under `\eqref{cond:t}`.
* `Papers.arxiv_2510_22715.isBounded_range_fistaIter`,
  `Papers.arxiv_2510_22715.tendsto_fistaIter_sub_pred_zero`,
  `Papers.arxiv_2510_22715.isMinOn_of_weak_subseq_tendsto_fistaIter`: iterate boundedness,
  velocity decay, and weak cluster-point optimality for FISTA.
* `Papers.arxiv_2510_22715.tendsto_weakSpace_fistaIter`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_fistaIter_of_isCritical`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_fistaIter_nesterov`,
  `Papers.arxiv_2510_22715.tendsto_weakSpace_fistaIter_chambolleDossal_three`: weak convergence
  of FISTA iterates `(x_k)_{k ≥ 0}` to a global minimizer of `f + g` under `\eqref{cond:t}`, in
  the critical regimes `\eqref{defi:t}`, and under the Nesterov and Chambolle–Dossal (`α = 3`)
  rules.
* `Papers.arxiv_2510_22715.exists_theorem1_nontrivial_witness`,
  `Papers.arxiv_2510_22715.exists_fista_nontrivial_witness`: non-vacuity witnesses verifying
  joint satisfiability of all hypotheses (with genuinely nonsmooth indicator `g`) on any
  nontrivial real Hilbert space.

## Source correspondence

Read against `arXiv:2510.22715` (`nesterovcriticalregimes20251030.tex`):

* Section 2.4 (`Accelerated proximal-gradient algorithm`, lines 500–524): `compositeOptVal`,
  `compositeOptVal_eq_of_isMinOn`, `proximalMap_mem_moreauYosidaResolvent`, `fistaIter`,
  `fistaExtrapIter`, `fistaIter_succ_of_one_le`, `fistaIter_succ_eq_proximalMap`,
  `apply_fistaIter_ne_top_of_two_le`, `fistaStepEnergy`, `fistaLyapunovEnergy`,
  `fistaStepEnergy_nonneg_of_two_le`, `fistaStepEnergy_succ_le`, `antitoneOn_fistaStepEnergy`,
  `exists_tendsto_fistaStepEnergy`, `fistaLyapunovEnergy_nonneg_of_two_le`,
  `antitoneOn_fistaLyapunovEnergy`, `exists_tendsto_fistaLyapunovEnergy`,
  `tendsto_compositeObj_fistaIter`, `isBounded_range_fistaIter`,
  `tendsto_fistaIter_sub_pred_zero`, `isMinOn_of_weak_subseq_tendsto_fistaIter`,
  `tendsto_weakSpace_fistaIter`, `tendsto_weakSpace_fistaIter_of_isCritical`,
  `tendsto_weakSpace_fistaIter_nesterov`, `tendsto_weakSpace_fistaIter_chambolleDossal_three`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_22715

/-! ### Composite optimal value and FISTA proximal-gradient iterates -/

section CompositeOptVal

variable {H : Type*}

/-- Global infimal value `sInf {r | ∃ x, g x ≠ ⊤ ∧ compositeObj f g x = r}` of `f + g` over the
effective domain of `g`. -/
def compositeOptVal (f : H → ℝ) (g : H → EReal) : ℝ :=
  sInf {r : ℝ | ∃ x : H, g x ≠ ⊤ ∧ TauCeti.compositeObj f g x = r}

/-- Defining formula for `Papers.arxiv_2510_22715.compositeOptVal`. -/
theorem compositeOptVal_def (f : H → ℝ) (g : H → EReal) :
    compositeOptVal f g = sInf {r : ℝ | ∃ x : H, g x ≠ ⊤ ∧ TauCeti.compositeObj f g x = r} := rfl

/-- Any global minimizer `z` of a proper composite objective `erealCompositeObj f g` lies in the
effective domain `{x | g x ≠ ⊤}`. -/
theorem ne_top_of_isMinOn_erealCompositeObj {f : H → ℝ} {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) : g z ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hg_prop.exists_ne_top
  intro htop
  have hle := hz (Set.mem_univ z₀)
  dsimp only [Set.mem_ofPred_eq] at hle
  rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, top_le_iff,
    TauCeti.erealCompositeObj_eq_top_iff] at hle
  exact hz₀ hle

/-- At any global minimizer `z` of `erealCompositeObj f g`,
`compositeObj f g z ≤ compositeObj f g w` for every `w` with `g w ≠ ⊤`. -/
theorem compositeObj_le_of_isMinOn_erealCompositeObj {f : H → ℝ} {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) {w : H} (hw : g w ≠ ⊤) :
    TauCeti.compositeObj f g z ≤ TauCeti.compositeObj f g w := by
  have hz_top := ne_top_of_isMinOn_erealCompositeObj hg_prop hz
  have hle := hz (Set.mem_univ w)
  dsimp only [Set.mem_ofPred_eq] at hle
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hz_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot w) hw,
    EReal.coe_le_coe_iff] at hle
  exact hle

/-- At any global minimizer `z` of `erealCompositeObj f g`,
`compositeOptVal f g = compositeObj f g z`. -/
theorem compositeOptVal_eq_of_isMinOn {f : H → ℝ} {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) :
    compositeOptVal f g = TauCeti.compositeObj f g z := by
  have hz_top := ne_top_of_isMinOn_erealCompositeObj hg_prop hz
  rw [compositeOptVal_def]
  refine le_antisymm ?_ (le_csInf ⟨TauCeti.compositeObj f g z, z, hz_top, rfl⟩ ?_)
  · refine csInf_le ⟨TauCeti.compositeObj f g z, ?_⟩ ⟨z, hz_top, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    exact compositeObj_le_of_isMinOn_erealCompositeObj hg_prop hz hw
  · rintro _ ⟨w, hw, rfl⟩
    exact compositeObj_le_of_isMinOn_erealCompositeObj hg_prop hz hw

/-- Whenever `erealCompositeObj f g` has a global minimizer `z`,
`compositeOptVal f g ≤ compositeObj f g w` for every `w` with `g w ≠ ⊤`. -/
theorem compositeOptVal_le_of_isMinOn {f : H → ℝ} {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) {w : H} (hw : g w ≠ ⊤) :
    compositeOptVal f g ≤ TauCeti.compositeObj f g w :=
  (compositeOptVal_eq_of_isMinOn hg_prop hz).symm ▸
    compositeObj_le_of_isMinOn_erealCompositeObj hg_prop hz hw

/-- Characterization of global minimizers of `erealCompositeObj f g` in terms of
`compositeOptVal f g`. -/
theorem isMinOn_erealCompositeObj_iff {f : H → ℝ} {g : H → EReal}
    (hg_prop : TauCeti.IsProper g)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty) {x : H} :
    IsMinOn (TauCeti.erealCompositeObj f g) Set.univ x ↔
      g x ≠ ⊤ ∧ TauCeti.compositeObj f g x = compositeOptVal f g := by
  obtain ⟨z, hz⟩ := hargmin
  refine ⟨fun hx ↦ ⟨ne_top_of_isMinOn_erealCompositeObj hg_prop hx,
    (compositeOptVal_eq_of_isMinOn hg_prop hx).symm⟩, ?_⟩
  rintro ⟨hx_top, hx_val⟩ w _
  dsimp only [Set.mem_ofPred_eq]
  rcases eq_or_ne (g w) ⊤ with hw_top | hw_top
  · rw [TauCeti.erealCompositeObj_eq_top_iff.2 hw_top]
    exact le_top
  · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot x) hx_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot w) hw_top,
      EReal.coe_le_coe_iff, hx_val]
    exact compositeOptVal_le_of_isMinOn hg_prop hz hw_top

private lemma convex_dom_of_convex_epigraph [AddCommMonoid H] [Module ℝ H] {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) :
    Convex ℝ {x : H | g x ≠ ⊤} := by
  intro x hx y hy a b ha hb hab
  have hx_mem : (x, (g x).toReal) ∈ {p : H × ℝ | g p.1 ≤ p.2} :=
    (EReal.coe_toReal hx (hg_prop.ne_bot x)).ge
  have hy_mem : (y, (g y).toReal) ∈ {p : H × ℝ | g p.1 ≤ p.2} :=
    (EReal.coe_toReal hy (hg_prop.ne_bot y)).ge
  have hcomb := hg_conv hx_mem hy_mem ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb ⊢
  intro htop
  rw [htop, top_le_iff] at hcomb
  exact EReal.coe_ne_top _ hcomb

end CompositeOptVal

section FISTADefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Variational characterization of the Hilbert proximal operator `TauCeti.proximalMap g lam y` as
the unique minimizer in `TauCeti.moreauYosidaResolvent g lam y` (Section 2.4, line 515). -/
theorem proximalMap_mem_moreauYosidaResolvent {g : H → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {lam : ℝ≥0} (hlam₀ : 0 < lam) (y : H) :
    TauCeti.proximalMap g lam y ∈ TauCeti.moreauYosidaResolvent g lam y := by
  obtain ⟨p, hp, _⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hlam₀ y
  exact TauCeti.proximalMap_mem_of_nonempty ⟨p, hp⟩

/-- Primal iterate sequence `(x_k)` of the accelerated proximal-gradient algorithm (FISTA) in
Section 2.4 (`x_{k+1} = prox_{λ g}(y_k - λ ∇ f(y_k))`). -/
def fistaIter (f : H → ℝ) (g : H → EReal) (α : ℕ → ℝ) (lam : ℝ≥0) (x₀ x₁ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₁
  | m + 2 =>
    let xPrev := fistaIter f g α lam x₀ x₁ m
    let xCurr := fistaIter f g α lam x₀ x₁ (m + 1)
    let yCurr := xCurr + α (m + 1) • (xCurr - xPrev)
    TauCeti.proxGradStep (∇ f) g lam yCurr

/-- Initial FISTA iterate `fistaIter f g α lam x₀ x₁ 0 = x₀`. -/
@[simp, grind =] theorem fistaIter_zero (f : H → ℝ) (g : H → EReal) (α : ℕ → ℝ) (lam : ℝ≥0)
    (x₀ x₁ : H) : fistaIter f g α lam x₀ x₁ 0 = x₀ := rfl

/-- First FISTA iterate `fistaIter f g α lam x₀ x₁ 1 = x₁`. -/
@[simp, grind =] theorem fistaIter_one (f : H → ℝ) (g : H → EReal) (α : ℕ → ℝ) (lam : ℝ≥0)
    (x₀ x₁ : H) : fistaIter f g α lam x₀ x₁ 1 = x₁ := rfl

/-- Recursive characterization of `Papers.arxiv_2510_22715.fistaIter`. -/
theorem fistaIter_def (f : H → ℝ) (g : H → EReal) (α : ℕ → ℝ) (lam : ℝ≥0) (x₀ x₁ : H)
    (k : ℕ) :
    fistaIter f g α lam x₀ x₁ k =
      match k with
      | 0 => x₀
      | 1 => x₁
      | m + 2 =>
        let xPrev := fistaIter f g α lam x₀ x₁ m
        let xCurr := fistaIter f g α lam x₀ x₁ (m + 1)
        let yCurr := xCurr + α (m + 1) • (xCurr - xPrev)
        TauCeti.proxGradStep (∇ f) g lam yCurr := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Extrapolated sequence `y_k = x_k + α k • (x_k - x (k - 1))` associated with `fistaIter`. -/
def fistaExtrapIter (f : H → ℝ) (g : H → EReal) (α : ℕ → ℝ) (lam : ℝ≥0) (x₀ x₁ : H)
    (k : ℕ) : H :=
  fistaIter f g α lam x₀ x₁ k +
    α k • (fistaIter f g α lam x₀ x₁ k - fistaIter f g α lam x₀ x₁ (k - 1))

/-- Defining formula for `Papers.arxiv_2510_22715.fistaExtrapIter`. -/
theorem fistaExtrapIter_def (f : H → ℝ) (g : H → EReal) (α : ℕ → ℝ) (lam : ℝ≥0) (x₀ x₁ : H)
    (k : ℕ) :
    fistaExtrapIter f g α lam x₀ x₁ k =
      fistaIter f g α lam x₀ x₁ k +
        α k • (fistaIter f g α lam x₀ x₁ k - fistaIter f g α lam x₀ x₁ (k - 1)) := rfl

/-- Proximal-gradient successor step for `fistaIter` at index `m + 2`. -/
@[simp] theorem fistaIter_add_two (f : H → ℝ) (g : H → EReal) (α : ℕ → ℝ) (lam : ℝ≥0)
    (x₀ x₁ : H) (m : ℕ) :
    fistaIter f g α lam x₀ x₁ (m + 2) =
      TauCeti.proxGradStep (∇ f) g lam (fistaExtrapIter f g α lam x₀ x₁ (m + 1)) := rfl

/-- Proximal-gradient successor step `x (k + 1) = prox_{λ g}(y k - λ ∇ f(y k))` for `1 ≤ k`. -/
theorem fistaIter_succ_of_one_le {f : H → ℝ} {g : H → EReal} {α : ℕ → ℝ} {lam : ℝ≥0}
    {x₀ x₁ : H} {k : ℕ} (hk : 1 ≤ k) :
    fistaIter f g α lam x₀ x₁ (k + 1) =
      TauCeti.proxGradStep (∇ f) g lam (fistaExtrapIter f g α lam x₀ x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Explicit forward–backward formula
`x (k + 1) = proximalMap g lam (y k - lam • ∇ f (y k))` for `1 ≤ k`. -/
theorem fistaIter_succ_eq_proximalMap {f : H → ℝ} {g : H → EReal} {α : ℕ → ℝ} {lam : ℝ≥0}
    {x₀ x₁ : H} {k : ℕ} (hk : 1 ≤ k) :
    fistaIter f g α lam x₀ x₁ (k + 1) =
      TauCeti.proximalMap g lam
        (fistaExtrapIter f g α lam x₀ x₁ k -
          (lam : ℝ) • ∇ f (fistaExtrapIter f g α lam x₀ x₁ k)) := by
  rw [fistaIter_succ_of_one_le hk, TauCeti.proxGradStep_def]

/-- Every FISTA iterate `x_k` with `k ≥ 2` lies in the effective domain `{x | g x ≠ ⊤}`. -/
theorem apply_fistaIter_ne_top_of_two_le (f : H → ℝ) {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (α : ℕ → ℝ) {lam : ℝ≥0} (hlam₀ : 0 < lam)
    (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    g (fistaIter f g α lam x₀ x₁ k) ≠ ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [fistaIter_add_two]
  exact TauCeti.apply_proxGradStep_ne_top (∇ f) hg_prop hg_lsc hg_conv hlam₀ _

end FISTADefs

/-! ### Composite Lyapunov energy, boundedness, and weak convergence of FISTA -/

section FISTAConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Composite step-size-weighted mechanical energy
`W_{λ,k} = lam * (F(x_k) - F_*) + (1 / 2) * ‖x_k - x_{k-1}‖ ^ 2`. -/
def fistaStepEnergy (f : H → ℝ) (g : H → EReal) (lam : ℝ≥0) (x : ℕ → H) (k : ℕ) : ℝ :=
  (lam : ℝ) * (TauCeti.compositeObj f g (x k) - compositeOptVal f g) +
    (1 / 2) * ‖x k - x (k - 1)‖ ^ 2

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Defining formula for `Papers.arxiv_2510_22715.fistaStepEnergy`. -/
theorem fistaStepEnergy_def (f : H → ℝ) (g : H → EReal) (lam : ℝ≥0) (x : ℕ → H) (k : ℕ) :
    fistaStepEnergy f g lam x k =
      (lam : ℝ) * (TauCeti.compositeObj f g (x k) - compositeOptVal f g) +
        (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 := rfl

/-- Nonnegativity of `fistaStepEnergy` for `k ≥ 2` when `erealCompositeObj f g` attains its
infimum. -/
theorem fistaStepEnergy_nonneg_of_two_le {f : H → ℝ} {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (α : ℕ → ℝ) {lam : ℝ≥0} (hlam₀ : 0 < lam)
    {zMin : H} (hzMin : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ zMin)
    (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ fistaStepEnergy f g lam (fistaIter f g α lam x₀ x₁) k := by
  rw [fistaStepEnergy_def]
  have hdom := apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv α hlam₀ x₀ x₁ hk
  have hsub : 0 ≤ TauCeti.compositeObj f g (fistaIter f g α lam x₀ x₁ k) - compositeOptVal f g :=
    sub_nonneg.2 (compositeOptVal_le_of_isMinOn hg_prop hzMin hdom)
  positivity

/-- One-step descent of `fistaStepEnergy` along `fistaIter` for `k ≥ 2` and `|α k| ≤ 1`. -/
theorem fistaStepEnergy_succ_le {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {α : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) (hα : |α k| ≤ 1) :
    fistaStepEnergy f g lam (fistaIter f g α lam x₀ x₁) (k + 1) ≤
      fistaStepEnergy f g lam (fistaIter f g α lam x₀ x₁) k := by
  set x := fistaIter f g α lam x₀ x₁
  set y := fistaExtrapIter f g α lam x₀ x₁
  have hxk_dom : g (x k) ≠ ⊤ :=
    apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv α hlam₀ x₀ x₁ hk
  have hlamL : (lam : ℝ) * L ≤ 1 := by
    have h := (le_div_iff₀ hL).1 hlam₁
    linarith
  have hprox := TauCeti.two_mul_compositeObj_proxGradStep_sub_le hg_prop hg_lsc hg_conv hlam₀
    (fun u v ↦ hf_smooth.apply_le_add_inner_add_div_norm_sq u v)
    (fun u v ↦ hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt u) v)
    hlamL (y k) hxk_dom
  rw [← fistaIter_succ_of_one_le (by omega : 1 ≤ k)] at hprox
  have hyk : y k - x k = α k • (x k - x (k - 1)) := by
    dsimp only [y, x]
    rw [fistaExtrapIter_def, add_sub_cancel_left]
  have hnorm_y : ‖y k - x k‖ ^ 2 ≤ ‖x k - x (k - 1)‖ ^ 2 := by
    rw [hyk, norm_smul, Real.norm_eq_abs, mul_pow]
    have hsq : |α k| ^ 2 ≤ 1 := by
      have : |α k| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα 2
      linarith
    calc
      |α k| ^ 2 * ‖x k - x (k - 1)‖ ^ 2 ≤ 1 * ‖x k - x (k - 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ‖x k - x (k - 1)‖ ^ 2 := one_mul _
  rw [fistaStepEnergy_def, fistaStepEnergy_def, Nat.add_sub_cancel]
  linarith

/-- Monotonicity of `fistaStepEnergy` on `{k : ℕ | 2 ≤ k}` along FISTA in the critical regimes. -/
theorem antitoneOn_fistaStepEnergy {L θ : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    AntitoneOn (fistaStepEnergy f g lam (fistaIter f g (momentumParam t) lam x₀ x₁))
      (Set.Ici 2) := by
  intro m hm n _ hmn
  rw [Set.mem_Ici] at hm
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hmk
    · rfl
    · have hk : 2 ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      have hα_abs : |momentumParam t k| ≤ 1 := by
        rw [abs_of_nonneg (ht.momentumParam_nonneg hk1)]
        exact (ht.momentumParam_lt_one hk1).le
      exact (fistaStepEnergy_succ_le hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁ hL
        x₀ x₁ hk hα_abs).trans (ih hk (Nat.le_of_lt_succ hmk))

/-- Convergence of `fistaStepEnergy` to a nonnegative finite limit along FISTA in the critical
regimes. -/
theorem exists_tendsto_fistaStepEnergy {L θ : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (ht : IsCriticalWeightSeq θ t) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) (x₀ x₁ : H) :
    ∃ WStar : ℝ, 0 ≤ WStar ∧
      Filter.Tendsto
        (fistaStepEnergy f g lam (fistaIter f g (momentumParam t) lam x₀ x₁))
        Filter.atTop (nhds WStar) := by
  let ψ : ℕ → ℝ := fun n ↦
    fistaStepEnergy f g lam (fistaIter f g (momentumParam t) lam x₀ x₁) (n + 2)
  have hanti := antitoneOn_fistaStepEnergy hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀
    hlam₁ hL ht x₀ x₁
  have hψ_anti : Antitone ψ := fun m n hmn ↦
    hanti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (by omega)
  have hψ_nonneg : ∀ n : ℕ, 0 ≤ ψ n := fun n ↦
    fistaStepEnergy_nonneg_of_two_le hg_prop hg_lsc hg_conv (momentumParam t) hlam₀ hz
      x₀ x₁ (by omega)
  have hψ_bdd : BddBelow (Set.range ψ) := ⟨0, Set.forall_mem_range.2 hψ_nonneg⟩
  refine ⟨⨅ n, ψ n, le_ciInf hψ_nonneg, ?_⟩
  exact (Filter.tendsto_add_atTop_iff_nat 2).1 (tendsto_atTop_ciInf hψ_anti hψ_bdd)

/-- Composite step-size-weighted Lyapunov energy
`E_{λ,z,k} = lam * t_k^2 * (F(x_k) - F_*) + (1 / 2) * ‖z_k - z‖ ^ 2`. -/
def fistaLyapunovEnergy (f : H → ℝ) (g : H → EReal) (lam : ℝ≥0) (t : ℕ → ℝ) (x : ℕ → H)
    (z : H) (k : ℕ) : ℝ :=
  (lam : ℝ) * t k ^ 2 * (TauCeti.compositeObj f g (x k) - compositeOptVal f g) +
    (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2

omit [CompleteSpace H] in
/-- Defining formula for `Papers.arxiv_2510_22715.fistaLyapunovEnergy`. -/
theorem fistaLyapunovEnergy_def (f : H → ℝ) (g : H → EReal) (lam : ℝ≥0) (t : ℕ → ℝ)
    (x : ℕ → H) (z : H) (k : ℕ) :
    fistaLyapunovEnergy f g lam t x z k =
      (lam : ℝ) * t k ^ 2 * (TauCeti.compositeObj f g (x k) - compositeOptVal f g) +
        (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2 := rfl

/-- Nonnegativity of `fistaLyapunovEnergy` for `k ≥ 2` when `erealCompositeObj f g` attains its
infimum. -/
theorem fistaLyapunovEnergy_nonneg_of_two_le {f : H → ℝ} {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (α : ℕ → ℝ) {lam : ℝ≥0} (hlam₀ : 0 < lam)
    {zMin : H} (hzMin : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ zMin)
    (t : ℕ → ℝ) (x₀ x₁ z : H) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ fistaLyapunovEnergy f g lam t (fistaIter f g α lam x₀ x₁) z k := by
  rw [fistaLyapunovEnergy_def]
  have hdom := apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv α hlam₀ x₀ x₁ hk
  have hsub : 0 ≤ TauCeti.compositeObj f g (fistaIter f g α lam x₀ x₁ k) - compositeOptVal f g :=
    sub_nonneg.2 (compositeOptVal_le_of_isMinOn hg_prop hzMin hdom)
  positivity

private lemma fistaLyapunovEnergy_succ_le {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hs : IsSubquadraticWeightSeq t) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 2 ≤ k) :
    fistaLyapunovEnergy f g lam t (fistaIter f g (momentumParam t) lam x₀ x₁) z (k + 1) ≤
      fistaLyapunovEnergy f g lam t (fistaIter f g (momentumParam t) lam x₀ x₁) z k := by
  set x := fistaIter f g (momentumParam t) lam x₀ x₁
  set y := fistaExtrapIter f g (momentumParam t) lam x₀ x₁
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have htk1_pos : 0 < t (k + 1) := hs.pos hk1
  have htk1_ne : t (k + 1) ≠ 0 := htk1_pos.ne'
  have hinv_le : (t (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hs.one_le hk1)
  have ha_nonneg : 0 ≤ 1 - (t (k + 1))⁻¹ := sub_nonneg.2 hinv_le
  have hb_nonneg : 0 ≤ (t (k + 1))⁻¹ := inv_nonneg.2 htk1_pos.le
  have hab : (1 - (t (k + 1))⁻¹) + (t (k + 1))⁻¹ = 1 := sub_add_cancel 1 _
  have hxk_dom : g (x k) ≠ ⊤ :=
    apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv (momentumParam t) hlam₀ x₀ x₁ hk
  have hz_dom : g z ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg_prop hz
  set w := (1 - (t (k + 1))⁻¹) • x k + (t (k + 1))⁻¹ • z
  have hwk_dom : g w ≠ ⊤ :=
    (convex_dom_of_convex_epigraph hg_prop hg_conv) hxk_dom hz_dom ha_nonneg hb_nonneg hab
  have hF_conv := TauCeti.convexOn_compositeObj hf_conv hg_conv hg_prop.ne_bot
  have hF_wk : TauCeti.compositeObj f g w ≤
      (1 - (t (k + 1))⁻¹) * TauCeti.compositeObj f g (x k) +
        (t (k + 1))⁻¹ * TauCeti.compositeObj f g z := by
    simpa only [smul_eq_mul] using hF_conv.2 hxk_dom hz_dom ha_nonneg hb_nonneg hab
  have hy_scale : y k - w = (t (k + 1))⁻¹ • (anchorSeq t x k - z) := by
    have hsmul : t (k + 1) • (y k - w) = anchorSeq t x k - z := by
      have hy_eq : t (k + 1) • y k = (t (k + 1) - 1) • x k + anchorSeq t x k := by
        dsimp only [y]
        rw [fistaExtrapIter_def, momentumParam_def, smul_add, smul_smul, mul_div_cancel₀ _ htk1_ne,
          anchorSeq_eq_sub_one_smul_add]
        module
      rw [smul_sub, hy_eq]
      simp only [w, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne, one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have hx_scale : x (k + 1) - w = (t (k + 1))⁻¹ • (anchorSeq t x (k + 1) - z) := by
    have hsmul : t (k + 1) • (x (k + 1) - w) = anchorSeq t x (k + 1) - z := by
      rw [anchorSeq_eq_smul_sub_sub_one_smul, Nat.add_sub_cancel]
      simp only [w, smul_sub, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne,
        one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have hlamL : (lam : ℝ) * L ≤ 1 := by
    have h := (le_div_iff₀ hL).1 hlam₁
    linarith
  have hprox := TauCeti.two_mul_compositeObj_proxGradStep_sub_le hg_prop hg_lsc hg_conv hlam₀
    (fun u v ↦ hf_smooth.apply_le_add_inner_add_div_norm_sq u v)
    (fun u v ↦ hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt u) v)
    hlamL (y k) hwk_dom
  rw [← fistaIter_succ_of_one_le (by omega : 1 ≤ k), hy_scale, hx_scale, norm_smul, norm_smul,
    Real.norm_of_nonneg hb_nonneg, mul_pow, mul_pow] at hprox
  have hmul_prox := mul_le_mul_of_nonneg_left hprox (sq_nonneg (t (k + 1)))
  have hrhs_prox : t (k + 1) ^ 2 *
      ((t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x k - z‖ ^ 2 -
        (t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x (k + 1) - z‖ ^ 2) =
      ‖anchorSeq t x k - z‖ ^ 2 - ‖anchorSeq t x (k + 1) - z‖ ^ 2 := by
    field_simp [htk1_ne]
  rw [hrhs_prox] at hmul_prox
  have hF_scaled : t (k + 1) ^ 2 * TauCeti.compositeObj f g w ≤
      (t (k + 1) ^ 2 - t (k + 1)) * TauCeti.compositeObj f g (x k) +
        t (k + 1) * TauCeti.compositeObj f g z := by
    have hm := mul_le_mul_of_nonneg_left hF_wk (sq_nonneg (t (k + 1)))
    have hid : t (k + 1) ^ 2 * ((1 - (t (k + 1))⁻¹) * TauCeti.compositeObj f g (x k) +
        (t (k + 1))⁻¹ * TauCeti.compositeObj f g z) =
        (t (k + 1) ^ 2 - t (k + 1)) * TauCeti.compositeObj f g (x k) +
          t (k + 1) * TauCeti.compositeObj f g z := by
      field_simp [htk1_ne]
    rwa [hid] at hm
  have hlin_F := mul_le_mul_of_nonneg_left hF_scaled (by positivity : (0 : ℝ) ≤ 2 * lam)
  have hsub_nonneg : 0 ≤ TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g z :=
    sub_nonneg.2 (compositeObj_le_of_isMinOn_erealCompositeObj hg_prop hz hxk_dom)
  have hslack : 0 ≤ t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1)) := by
    linarith [hs.sq_sub_sq_le (by omega : 1 ≤ k)]
  have hdrop : 0 ≤ 2 * (lam : ℝ) * (t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1))) *
      (TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g z) := by
    positivity
  rw [fistaLyapunovEnergy_def, fistaLyapunovEnergy_def, compositeOptVal_eq_of_isMinOn hg_prop hz]
  linarith [hmul_prox, hlin_F, hdrop]

/-- Monotonicity of `fistaLyapunovEnergy` on `{k : ℕ | 2 ≤ k}` for any subquadratic momentum
weight sequence `hs : IsSubquadraticWeightSeq t`. -/
theorem antitoneOn_fistaLyapunovEnergy {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hs : IsSubquadraticWeightSeq t) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) (x₀ x₁ : H) :
    AntitoneOn (fistaLyapunovEnergy f g lam t (fistaIter f g (momentumParam t) lam x₀ x₁) z)
      (Set.Ici 2) := by
  intro m hm n _ hmn
  rw [Set.mem_Ici] at hm
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hmk
    · rfl
    · have hk : 2 ≤ k := by omega
      exact (fistaLyapunovEnergy_succ_le hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁ hL
        hs hz x₀ x₁ hk).trans (ih hk (Nat.le_of_lt_succ hmk))

/-- Convergence of `fistaLyapunovEnergy` to a nonnegative finite limit along FISTA. -/
theorem exists_tendsto_fistaLyapunovEnergy {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hs : IsSubquadraticWeightSeq t) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) (x₀ x₁ : H) :
    ∃ EStar : ℝ, 0 ≤ EStar ∧
      Filter.Tendsto
        (fistaLyapunovEnergy f g lam t (fistaIter f g (momentumParam t) lam x₀ x₁) z)
        Filter.atTop (nhds EStar) := by
  let ψ : ℕ → ℝ := fun n ↦
    fistaLyapunovEnergy f g lam t (fistaIter f g (momentumParam t) lam x₀ x₁) z (n + 2)
  have hanti := antitoneOn_fistaLyapunovEnergy hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀
    hlam₁ hL hs hz x₀ x₁
  have hψ_anti : Antitone ψ := fun m n hmn ↦
    hanti (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (by omega)
  have hψ_nonneg : ∀ n : ℕ, 0 ≤ ψ n := fun n ↦
    fistaLyapunovEnergy_nonneg_of_two_le hg_prop hg_lsc hg_conv (momentumParam t) hlam₀ hz t
      x₀ x₁ z (by omega)
  have hψ_bdd : BddBelow (Set.range ψ) := ⟨0, Set.forall_mem_range.2 hψ_nonneg⟩
  refine ⟨⨅ n, ψ n, le_ciInf hψ_nonneg, ?_⟩
  exact (Filter.tendsto_add_atTop_iff_nat 2).1 (tendsto_atTop_ciInf hψ_anti hψ_bdd)

private lemma fistaLyapunovEnergy_succ_add_defect_le {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hs : IsSubquadraticWeightSeq t) {z : H}
    (hz : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 2 ≤ k) :
    fistaLyapunovEnergy f g lam t (fistaIter f g (momentumParam t) lam x₀ x₁) z (k + 1) +
        (lam : ℝ) * t (k + 1) ^ 2 *
          (L / 2 * ‖fistaIter f g (momentumParam t) lam x₀ x₁ (k + 1) -
              fistaExtrapIter f g (momentumParam t) lam x₀ x₁ k‖ ^ 2 -
            (f (fistaIter f g (momentumParam t) lam x₀ x₁ (k + 1)) -
              f (fistaExtrapIter f g (momentumParam t) lam x₀ x₁ k) -
              ⟪∇ f (fistaExtrapIter f g (momentumParam t) lam x₀ x₁ k),
                fistaIter f g (momentumParam t) lam x₀ x₁ (k + 1) -
                  fistaExtrapIter f g (momentumParam t) lam x₀ x₁ k⟫)) +
        (1 / 2) * (lam : ℝ) ^ 2 * t (k + 1) ^ 2 * (1 - L * (lam : ℝ)) *
          ‖TauCeti.gradMapping (∇ f) g lam
            (fistaExtrapIter f g (momentumParam t) lam x₀ x₁ k)‖ ^ 2 ≤
      fistaLyapunovEnergy f g lam t (fistaIter f g (momentumParam t) lam x₀ x₁) z k := by
  set x := fistaIter f g (momentumParam t) lam x₀ x₁
  set y := fistaExtrapIter f g (momentumParam t) lam x₀ x₁
  set G := TauCeti.gradMapping (∇ f) g lam (y k)
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have htk1_pos : 0 < t (k + 1) := hs.pos hk1
  have htk1_ne : t (k + 1) ≠ 0 := htk1_pos.ne'
  have hinv_le : (t (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hs.one_le hk1)
  have ha_nonneg : 0 ≤ 1 - (t (k + 1))⁻¹ := sub_nonneg.2 hinv_le
  have hb_nonneg : 0 ≤ (t (k + 1))⁻¹ := inv_nonneg.2 htk1_pos.le
  have hab : (1 - (t (k + 1))⁻¹) + (t (k + 1))⁻¹ = 1 := sub_add_cancel 1 _
  have hxk_dom : g (x k) ≠ ⊤ :=
    apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv (momentumParam t) hlam₀ x₀ x₁ hk
  have hz_dom : g z ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg_prop hz
  set w := (1 - (t (k + 1))⁻¹) • x k + (t (k + 1))⁻¹ • z
  have hwk_dom : g w ≠ ⊤ :=
    (convex_dom_of_convex_epigraph hg_prop hg_conv) hxk_dom hz_dom ha_nonneg hb_nonneg hab
  have hF_conv := TauCeti.convexOn_compositeObj hf_conv hg_conv hg_prop.ne_bot
  have hF_wk : TauCeti.compositeObj f g w ≤
      (1 - (t (k + 1))⁻¹) * TauCeti.compositeObj f g (x k) +
        (t (k + 1))⁻¹ * TauCeti.compositeObj f g z := by
    simpa only [smul_eq_mul] using hF_conv.2 hxk_dom hz_dom ha_nonneg hb_nonneg hab
  have hy_scale : y k - w = (t (k + 1))⁻¹ • (anchorSeq t x k - z) := by
    have hsmul : t (k + 1) • (y k - w) = anchorSeq t x k - z := by
      have hy_eq : t (k + 1) • y k = (t (k + 1) - 1) • x k + anchorSeq t x k := by
        dsimp only [y]
        rw [fistaExtrapIter_def, momentumParam_def, smul_add, smul_smul, mul_div_cancel₀ _ htk1_ne,
          anchorSeq_eq_sub_one_smul_add]
        module
      rw [smul_sub, hy_eq]
      simp only [w, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne, one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have hx_scale : x (k + 1) - w = (t (k + 1))⁻¹ • (anchorSeq t x (k + 1) - z) := by
    have hsmul : t (k + 1) • (x (k + 1) - w) = anchorSeq t x (k + 1) - z := by
      rw [anchorSeq_eq_smul_sub_sub_one_smul, Nat.add_sub_cancel]
      simp only [w, smul_sub, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne,
        one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have hx_eq_prox : x (k + 1) = TauCeti.proxGradStep (∇ f) g lam (y k) :=
    fistaIter_succ_of_one_le (by omega : 1 ≤ k)
  have hxstep : x (k + 1) - y k = -(lam : ℝ) • G := by
    dsimp only [G]
    rw [hx_eq_prox, TauCeti.proxGradStep_eq_sub_smul_gradMapping _ _ hlam₀, sub_sub_cancel_left,
      neg_smul]
  have hnorm_step : ‖x (k + 1) - y k‖ ^ 2 = (lam : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    rw [hxstep, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (NNReal.coe_nonneg lam),
      mul_pow]
  have hnorm_sq : ‖x (k + 1) - w‖ ^ 2 =
      ‖y k - w‖ ^ 2 - 2 * (lam : ℝ) * ⟪G, y k - w⟫ + (lam : ℝ) ^ 2 * ‖G‖ ^ 2 := by
    have hsplit : x (k + 1) - w = (y k - w) - (lam : ℝ) • G := by
      dsimp only [G]
      rw [hx_eq_prox, TauCeti.proxGradStep_eq_sub_smul_gradMapping _ _ hlam₀]
      abel
    rw [hsplit, norm_sub_sq_real, inner_smul_right, real_inner_comm (y k - w) G, norm_smul,
      Real.norm_of_nonneg (NNReal.coe_nonneg lam), mul_pow]
    ring
  have hp_mem : G - ∇ f (y k) ∈ TauCeti.subdifferential (innerₗ H) g (x (k + 1)) := by
    dsimp only [G]
    rw [hx_eq_prox]
    exact TauCeti.gradMapping_sub_mem_subdifferential (∇ f) hg_prop hg_lsc hg_conv hlam₀ (y k)
  have hg_sub : (g (x (k + 1))).toReal + ⟪w - x (k + 1), G - ∇ f (y k)⟫ ≤ (g w).toReal := by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp_mem hwk_dom
    rwa [innerₗ_apply_apply] at hsub
  have hf_cv : f (y k) + ⟪∇ f (y k), w - y k⟫ ≤ f w :=
    hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt (y k)) w
  have hinner_comb : ⟪w - x (k + 1), G - ∇ f (y k)⟫ + ⟪∇ f (y k), w - y k⟫ =
      -⟪G, y k - w⟫ + (lam : ℝ) * ‖G‖ ^ 2 + ⟪∇ f (y k), x (k + 1) - y k⟫ := by
    have h1 : ⟪w - x (k + 1), G⟫ = -⟪G, y k - w⟫ + (lam : ℝ) * ‖G‖ ^ 2 := by
      have hwx : w - x (k + 1) = -(y k - w) + (lam : ℝ) • G := by
        dsimp only [G]
        rw [hx_eq_prox, TauCeti.proxGradStep_eq_sub_smul_gradMapping _ _ hlam₀]
        abel
      rw [hwx, inner_add_left, inner_neg_left, real_inner_smul_left,
        real_inner_comm (y k - w) G, real_inner_self_eq_norm_sq]
    have h2 : ⟪∇ f (y k), w - y k⟫ - ⟪w - x (k + 1), ∇ f (y k)⟫ =
        ⟪∇ f (y k), x (k + 1) - y k⟫ := by
      conv_lhs => arg 2; rw [real_inner_comm]
      rw [← inner_sub_right]
      congr 1
      abel
    rw [inner_sub_right, h1]
    linarith [h2]
  have hcomb : (g (x (k + 1))).toReal + f (y k) - ⟪G, y k - w⟫ + (lam : ℝ) * ‖G‖ ^ 2 +
      ⟪∇ f (y k), x (k + 1) - y k⟫ ≤ f w + (g w).toReal := by
    linarith [hg_sub, hf_cv, hinner_comb]
  have h2lam_comb := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 * (lam : ℝ))
  have htp_exact :
      2 * (lam : ℝ) * (TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g w) +
        2 * (lam : ℝ) * (L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
          (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)) +
        (lam : ℝ) ^ 2 * (1 - L * (lam : ℝ)) * ‖G‖ ^ 2 ≤
      ‖y k - w‖ ^ 2 - ‖x (k + 1) - w‖ ^ 2 := by
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, hnorm_step, hnorm_sq]
    have halg :
        ‖y k - w‖ ^ 2 -
            (‖y k - w‖ ^ 2 - 2 * (lam : ℝ) * ⟪G, y k - w⟫ + (lam : ℝ) ^ 2 * ‖G‖ ^ 2) -
          (2 * (lam : ℝ) * (f (x (k + 1)) + (g (x (k + 1))).toReal - (f w + (g w).toReal)) +
            2 * (lam : ℝ) * (L / 2 * ((lam : ℝ) ^ 2 * ‖G‖ ^ 2) -
              (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)) +
            (lam : ℝ) ^ 2 * (1 - L * (lam : ℝ)) * ‖G‖ ^ 2) =
          2 * (lam : ℝ) * (f w + (g w).toReal) -
            2 * (lam : ℝ) * ((g (x (k + 1))).toReal + f (y k) - ⟪G, y k - w⟫ +
              (lam : ℝ) * ‖G‖ ^ 2 + ⟪∇ f (y k), x (k + 1) - y k⟫) := by ring
    linarith [h2lam_comb, halg]
  rw [hy_scale, hx_scale, norm_smul, norm_smul, Real.norm_of_nonneg hb_nonneg, mul_pow,
    mul_pow] at htp_exact
  have hmul_tp := mul_le_mul_of_nonneg_left htp_exact (sq_nonneg (t (k + 1)))
  have hrhs_tp : t (k + 1) ^ 2 *
      ((t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x k - z‖ ^ 2 -
        (t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x (k + 1) - z‖ ^ 2) =
      ‖anchorSeq t x k - z‖ ^ 2 - ‖anchorSeq t x (k + 1) - z‖ ^ 2 := by
    field_simp [htk1_ne]
  rw [hrhs_tp] at hmul_tp
  have hF_scaled : t (k + 1) ^ 2 * TauCeti.compositeObj f g w ≤
      (t (k + 1) ^ 2 - t (k + 1)) * TauCeti.compositeObj f g (x k) +
        t (k + 1) * TauCeti.compositeObj f g z := by
    have hm := mul_le_mul_of_nonneg_left hF_wk (sq_nonneg (t (k + 1)))
    have hid : t (k + 1) ^ 2 * ((1 - (t (k + 1))⁻¹) * TauCeti.compositeObj f g (x k) +
        (t (k + 1))⁻¹ * TauCeti.compositeObj f g z) =
        (t (k + 1) ^ 2 - t (k + 1)) * TauCeti.compositeObj f g (x k) +
          t (k + 1) * TauCeti.compositeObj f g z := by
      field_simp [htk1_ne]
    rwa [hid] at hm
  have hlin_F := mul_le_mul_of_nonneg_left hF_scaled (by positivity : (0 : ℝ) ≤ 2 * lam)
  have hsub_nonneg : 0 ≤ TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g z :=
    sub_nonneg.2 (compositeObj_le_of_isMinOn_erealCompositeObj hg_prop hz hxk_dom)
  have hslack : 0 ≤ t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1)) := by
    linarith [hs.sq_sub_sq_le (by omega : 1 ≤ k)]
  have hdrop : 0 ≤ 2 * (lam : ℝ) * (t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1))) *
      (TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g z) := by
    positivity
  have hdiff_id :
      2 * (fistaLyapunovEnergy f g lam t x z k -
          (fistaLyapunovEnergy f g lam t x z (k + 1) +
            (lam : ℝ) * t (k + 1) ^ 2 *
              (L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
                (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)) +
            (1 / 2) * (lam : ℝ) ^ 2 * t (k + 1) ^ 2 * (1 - L * (lam : ℝ)) * ‖G‖ ^ 2)) =
        ((‖anchorSeq t x k - z‖ ^ 2 - ‖anchorSeq t x (k + 1) - z‖ ^ 2) -
          t (k + 1) ^ 2 *
            (2 * (lam : ℝ) * (TauCeti.compositeObj f g (x (k + 1)) - TauCeti.compositeObj f g w) +
              2 * (lam : ℝ) * (L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
                (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)) +
              (lam : ℝ) ^ 2 * (1 - L * (lam : ℝ)) * ‖G‖ ^ 2)) +
        (2 * (lam : ℝ) * ((t (k + 1) ^ 2 - t (k + 1)) * TauCeti.compositeObj f g (x k) +
            t (k + 1) * TauCeti.compositeObj f g z) -
          2 * (lam : ℝ) * (t (k + 1) ^ 2 * TauCeti.compositeObj f g w)) +
        2 * (lam : ℝ) * (t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1))) *
          (TauCeti.compositeObj f g (x k) - TauCeti.compositeObj f g z) := by
    rw [fistaLyapunovEnergy_def, fistaLyapunovEnergy_def, compositeOptVal_eq_of_isMinOn hg_prop hz]
    ring
  linarith [hdiff_id, hmul_tp, hlin_F, hdrop]

/-- Boundedness of the FISTA iterate sequence `(x_k)_{k ≥ 0}` under `\eqref{cond:t}`. -/
theorem isBounded_range_fistaIter {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) :
    Bornology.IsBounded (Set.range (fistaIter f g (momentumParam t) lam x₀ x₁)) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := fistaIter f g (momentumParam t) lam x₀ x₁
  set C := max (max ‖x₀ - z‖ ‖x₁ - z‖) (Real.sqrt (2 * fistaLyapunovEnergy f g lam t x z 2))
  have hz_bd : ∀ k : ℕ, 2 ≤ k → ‖anchorSeq t x k - z‖ ≤ C := by
    intro k hk
    have hE := antitoneOn_fistaLyapunovEnergy hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀
      hlam₁ hL hs hz x₀ x₁ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hk) hk
    have hdom := apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv (momentumParam t)
      hlam₀ x₀ x₁ hk
    have hsub : 0 ≤ TauCeti.compositeObj f g (x k) - compositeOptVal f g :=
      sub_nonneg.2 (compositeOptVal_le_of_isMinOn hg_prop hz hdom)
    have hterm : 0 ≤ (lam : ℝ) * t k ^ 2 *
        (TauCeti.compositeObj f g (x k) - compositeOptVal f g) := by
      positivity
    have hsq : ‖anchorSeq t x k - z‖ ^ 2 ≤ 2 * fistaLyapunovEnergy f g lam t x z 2 := by
      rw [fistaLyapunovEnergy_def] at hE
      linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans (le_max_right _ _)
  have hbound : ∀ k : ℕ, ‖x k - z‖ ≤ C := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        dsimp only [x]; rw [fistaIter_zero]
        exact (le_max_left _ _).trans (le_max_left _ _)
      | succ m =>
        cases m with
        | zero =>
          dsimp only [x]; rw [fistaIter_one]
          exact (le_max_right _ _).trans (le_max_left _ _)
        | succ n =>
          have hk2 : 2 ≤ n + 2 := by omega
          have htk_pos : 0 < t (n + 2) := hs.pos (by omega : 1 ≤ n + 2)
          have htk_ne : t (n + 2) ≠ 0 := htk_pos.ne'
          have ha_nonneg : 0 ≤ 1 - (t (n + 2))⁻¹ :=
            sub_nonneg.2 (inv_le_one_of_one_le₀ (hs.one_le (by omega : 1 ≤ n + 2)))
          have hb_nonneg : 0 ≤ (t (n + 2))⁻¹ := inv_nonneg.2 htk_pos.le
          have hab : (1 - (t (n + 2))⁻¹) + (t (n + 2))⁻¹ = 1 := sub_add_cancel 1 _
          have hconv_id : x (n + 2) - z =
              (1 - (t (n + 2))⁻¹) • (x (n + 1) - z) +
                (t (n + 2))⁻¹ • (anchorSeq t x (n + 2) - z) := by
            have hstep := eq_one_sub_inv_smul_add_inv_smul_anchorSeq htk_ne x (k := n + 2)
            change x (n + 2) = (1 - (t (n + 2))⁻¹) • x (n + 1) +
              (t (n + 2))⁻¹ • anchorSeq t x (n + 2) at hstep
            calc
              x (n + 2) - z =
                  ((1 - (t (n + 2))⁻¹) • x (n + 1) +
                    (t (n + 2))⁻¹ • anchorSeq t x (n + 2)) -
                    ((1 - (t (n + 2))⁻¹) + (t (n + 2))⁻¹) • z := by rw [← hstep, hab, one_smul]
              _ = (1 - (t (n + 2))⁻¹) • (x (n + 1) - z) +
                    (t (n + 2))⁻¹ • (anchorSeq t x (n + 2) - z) := by
                  rw [add_smul, smul_sub, smul_sub]; abel
          calc
            ‖x (n + 2) - z‖ ≤
                ‖(1 - (t (n + 2))⁻¹) • (x (n + 1) - z)‖ +
                  ‖(t (n + 2))⁻¹ • (anchorSeq t x (n + 2) - z)‖ := by
              rw [hconv_id]; exact norm_add_le _ _
            _ = (1 - (t (n + 2))⁻¹) * ‖x (n + 1) - z‖ +
                  (t (n + 2))⁻¹ * ‖anchorSeq t x (n + 2) - z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_nonneg,
                Real.norm_of_nonneg hb_nonneg]
            _ ≤ (1 - (t (n + 2))⁻¹) * C + (t (n + 2))⁻¹ * C :=
              add_le_add (mul_le_mul_of_nonneg_left (ih (n + 1) (by omega)) ha_nonneg)
                (mul_le_mul_of_nonneg_left (hz_bd (n + 2) hk2) hb_nonneg)
            _ = C := by rw [← add_mul, hab, one_mul]
  refine (Metric.isBounded_iff_subset_closedBall z).2 ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hbound k

/-- Composite objective convergence `compositeObj f g (x_k) → compositeOptVal f g` along FISTA
for any subquadratic weight sequence `hs : IsSubquadraticWeightSeq t`. -/
theorem tendsto_compositeObj_fistaIter {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) :
    Filter.Tendsto
      (fun k ↦ TauCeti.compositeObj f g (fistaIter f g (momentumParam t) lam x₀ x₁ k))
      Filter.atTop (nhds (compositeOptVal f g)) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := fistaIter f g (momentumParam t) lam x₀ x₁
  set y := fistaExtrapIter f g (momentumParam t) lam x₀ x₁
  set G : ℕ → H := fun k ↦ TauCeti.gradMapping (∇ f) g lam (y k)
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam₀
  have hLlam : 0 ≤ 1 - L * (lam : ℝ) := sub_nonneg.2 (by linarith [(le_div_iff₀ hL).1 hlam₁])
  obtain ⟨EStar, _, hE_lim⟩ := exists_tendsto_fistaLyapunovEnergy hf_conv hf_smooth hg_prop hg_lsc
    hg_conv hlam₀ hlam₁ hL hs hz x₀ x₁
  have hE_diff : Filter.Tendsto
      (fun k ↦ fistaLyapunovEnergy f g lam t x z k - fistaLyapunovEnergy f g lam t x z (k + 1))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, sub_self] using
      hE_lim.sub (hE_lim.comp (Filter.tendsto_add_atTop_nat 1))
  let bregErr : ℕ → ℝ := fun k ↦
    L / 2 * ‖x (k + 1) - y k‖ ^ 2 -
      (f (x (k + 1)) - f (y k) - ⟪∇ f (y k), x (k + 1) - y k⟫)
  have hbreg_nonneg : ∀ k : ℕ, 0 ≤ bregErr k := fun k ↦ by
    dsimp only [bregErr]
    linarith [hf_smooth.apply_le_add_inner_add_div_norm_sq (y k) (x (k + 1))]
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (lam : ℝ) * bregErr k + (1 / 2) * (lam : ℝ) ^ 2 * (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2 ≤
        fistaLyapunovEnergy f g lam t x z k - fistaLyapunovEnergy f g lam t x z (k + 1) := by
    intro k hk
    have hdec := fistaLyapunovEnergy_succ_add_defect_le hf_conv hf_smooth hg_prop hg_lsc hg_conv
      hlam₀ hs hz x₀ x₁ hk
    have htk_ge : 1 ≤ t (k + 1) ^ 2 := one_le_pow₀ (hs.one_le (by omega : 1 ≤ k + 1))
    have h1 : (lam : ℝ) * bregErr k ≤ (lam : ℝ) * t (k + 1) ^ 2 * bregErr k := by
      have h := mul_le_mul_of_nonneg_left htk_ge (mul_nonneg hlam'.le (hbreg_nonneg k))
      linarith
    have h2 : (1 / 2) * (lam : ℝ) ^ 2 * (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2 ≤
        (1 / 2) * (lam : ℝ) ^ 2 * t (k + 1) ^ 2 * (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left htk_ge
        (by positivity : 0 ≤ (1 / 2) * (lam : ℝ) ^ 2 * (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2)
      linarith
    change fistaLyapunovEnergy f g lam t x z (k + 1) + (lam : ℝ) * t (k + 1) ^ 2 * bregErr k +
        (1 / 2) * (lam : ℝ) ^ 2 * t (k + 1) ^ 2 * (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2 ≤
      fistaLyapunovEnergy f g lam t x z k at hdec
    linarith
  have hbreg_lim : Filter.Tendsto bregErr Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto
        (fun k ↦ (fistaLyapunovEnergy f g lam t x z k -
          fistaLyapunovEnergy f g lam t x z (k + 1)) / (lam : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [zero_div] using hE_diff.div_const (lam : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
    · filter_upwards with k
      exact hbreg_nonneg k
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      rw [le_div_iff₀ hlam']
      have hterm2 : 0 ≤ (1 / 2) * (lam : ℝ) ^ 2 * (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2 := by
        positivity
      linarith [hstep k hk]
  have hG_lim : Filter.Tendsto (fun k ↦ (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2)
      Filter.atTop (nhds 0) := by
    set c := (1 / 2) * (lam : ℝ) ^ 2
    have hc : 0 < c := by positivity
    have hdiv : Filter.Tendsto
        (fun k ↦ (fistaLyapunovEnergy f g lam t x z k -
          fistaLyapunovEnergy f g lam t x z (k + 1)) / c)
        Filter.atTop (nhds 0) := by
      simpa only [zero_div] using hE_diff.div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
    · filter_upwards with k
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      rw [le_div_iff₀ hc]
      have hterm1 : 0 ≤ (lam : ℝ) * bregErr k := mul_nonneg hlam'.le (hbreg_nonneg k)
      have hle := hstep k hk
      have hswap : (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2 * c =
          c * (1 - L * (lam : ℝ)) * ‖G k‖ ^ 2 := by ring
      linarith
  let q : ℕ → H := fun k ↦ ∇ f (x (k + 1)) + (G k - ∇ f (y k))
  have hq_lim : Filter.Tendsto (fun k ↦ ‖q k‖) Filter.atTop (nhds 0) := by
    have hpart1 : Filter.Tendsto
        (fun k ↦ Real.sqrt (2 * L * bregErr k)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k ↦ 2 * L * bregErr k) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using hbreg_lim.const_mul (2 * L)
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0
    have hpart2 : Filter.Tendsto
        (fun k ↦ Real.sqrt ((1 - L * (lam : ℝ)) * ((1 - L * (lam : ℝ)) * ‖G k‖ ^ 2)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto
          (fun k ↦ (1 - L * (lam : ℝ)) * ((1 - L * (lam : ℝ)) * ‖G k‖ ^ 2))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using hG_lim.const_mul (1 - L * (lam : ℝ))
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0
    have hsum : Filter.Tendsto
        (fun k ↦ Real.sqrt (2 * L * bregErr k) +
          Real.sqrt ((1 - L * (lam : ℝ)) * ((1 - L * (lam : ℝ)) * ‖G k‖ ^ 2)))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using hpart1.add hpart2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards with k
      exact norm_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hsplit : q k =
          ((L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))) +
            (1 - L * (lam : ℝ)) • G k := by
        have hxstep : x (k + 1) = y k - (lam : ℝ) • G k := by
          dsimp only [x, y, G]
          rw [fistaIter_succ_of_one_le hk, TauCeti.proxGradStep_eq_sub_smul_gradMapping _ _ hlam₀]
        dsimp only [q]
        rw [hxstep, smul_sub, smul_smul, sub_smul, one_smul]
        abel
      have hbh := div_two_mul_norm_smul_sub_grad_sq_le_bregman_defect hL hf_conv hf_smooth
        (y k) (x (k + 1))
      have hsq1 : ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ^ 2 ≤
          2 * L * bregErr k := by
        have hm := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * L)
        have hid : 2 * L * (1 / (2 * L) *
            ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ^ 2) =
            ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ^ 2 := by
          field_simp [hL.ne']
        rw [hid] at hm
        exact hm
      have hn1 : ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ ≤
          Real.sqrt (2 * L * bregErr k) :=
        Real.le_sqrt_of_sq_le hsq1
      have hsq2 : ‖(1 - L * (lam : ℝ)) • G k‖ ^ 2 ≤
          (1 - L * (lam : ℝ)) * ((1 - L * (lam : ℝ)) * ‖G k‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hLlam, mul_pow]
        linarith
      have hn2 : ‖(1 - L * (lam : ℝ)) • G k‖ ≤
          Real.sqrt ((1 - L * (lam : ℝ)) * ((1 - L * (lam : ℝ)) * ‖G k‖ ^ 2)) :=
        Real.le_sqrt_of_sq_le hsq2
      calc
        ‖q k‖
            = ‖((L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))) +
                (1 - L * (lam : ℝ)) • G k‖ := by conv_lhs => rw [hsplit]
        _ ≤ ‖(L • y k - ∇ f (y k)) - (L • x (k + 1) - ∇ f (x (k + 1)))‖ +
              ‖(1 - L * (lam : ℝ)) • G k‖ := norm_add_le _ _
        _ ≤ Real.sqrt (2 * L * bregErr k) +
              Real.sqrt ((1 - L * (lam : ℝ)) * ((1 - L * (lam : ℝ)) * ‖G k‖ ^ 2)) :=
            add_le_add hn1 hn2
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z).1
    (isBounded_range_fistaIter hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁ hL
      ⟨z, hz⟩ hs x₀ x₁)
  set R' := max R 0
  have hupper : Filter.Tendsto (fun k ↦ compositeOptVal f g + ‖q k‖ * R')
      Filter.atTop (nhds (compositeOptVal f g)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hq_lim.mul_const R')
  have hsucc : Filter.Tendsto (fun k ↦ TauCeti.compositeObj f g (x (k + 1)))
      Filter.atTop (nhds (compositeOptVal f g)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hdom := apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv (momentumParam t)
        hlam₀ x₀ x₁ (by omega : 2 ≤ k + 1)
      exact compositeOptVal_le_of_isMinOn hg_prop hz hdom
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hz_dom : g z ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg_prop hz
      have hp_mem : G k - ∇ f (y k) ∈ TauCeti.subdifferential (innerₗ H) g (x (k + 1)) := by
        dsimp only [x, y, G]
        rw [fistaIter_succ_of_one_le hk]
        exact TauCeti.gradMapping_sub_mem_subdifferential (∇ f) hg_prop hg_lsc hg_conv hlam₀ (y k)
      have hg_sub : (g (x (k + 1))).toReal + ⟪z - x (k + 1), G k - ∇ f (y k)⟫ ≤ (g z).toReal := by
        have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp_mem hz_dom
        rwa [innerₗ_apply_apply] at hsub
      have hf_cv : f (x (k + 1)) + ⟪∇ f (x (k + 1)), z - x (k + 1)⟫ ≤ f z :=
        hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt (x (k + 1))) z
      have hinner_add : ⟪∇ f (x (k + 1)), z - x (k + 1)⟫ + ⟪z - x (k + 1), G k - ∇ f (y k)⟫ =
          -⟪q k, x (k + 1) - z⟫ := by
        dsimp only [q]
        conv_lhs => arg 2; rw [real_inner_comm]
        rw [← inner_add_left, ← inner_neg_right, neg_sub]
      have hcs := abs_real_inner_le_norm (q k) (x (k + 1) - z)
      have hle_cs : ⟪q k, x (k + 1) - z⟫ ≤ ‖q k‖ * ‖x (k + 1) - z‖ := (le_abs_self _).trans hcs
      have hbd : ‖x (k + 1) - z‖ ≤ R' := by
        have hm := Metric.mem_closedBall.1 (hR (Set.mem_range_self (k + 1)))
        rw [dist_eq_norm] at hm
        exact hm.trans (le_max_left R 0)
      have hmul : ‖q k‖ * ‖x (k + 1) - z‖ ≤ ‖q k‖ * R' :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      rw [TauCeti.compositeObj_def, compositeOptVal_eq_of_isMinOn hg_prop hz,
        TauCeti.compositeObj_def]
      linarith
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 hsucc

/-- Discrete velocity decay `x_{k+1} - x_k → 0` for FISTA when `t_k → +∞`. -/
theorem tendsto_fistaIter_sub_pred_zero {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (hs : IsSubquadraticWeightSeq t) (ht_top : Filter.Tendsto t Filter.atTop Filter.atTop)
    (x₀ x₁ : H) :
    Filter.Tendsto
      (fun k ↦ fistaIter f g (momentumParam t) lam x₀ x₁ (k + 1) -
        fistaIter f g (momentumParam t) lam x₀ x₁ k)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := fistaIter f g (momentumParam t) lam x₀ x₁
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z).1
    (isBounded_range_fistaIter hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁ hL
      ⟨z, hz⟩ hs x₀ x₁)
  set C := Real.sqrt (2 * fistaLyapunovEnergy f g lam t x z 2) + max R 0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun k : ℕ ↦ C / t (k + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (ht_top.comp (Filter.tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with k
    exact norm_nonneg _
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk2 : 2 ≤ k + 1 := by omega
    have htk : 0 < t (k + 1) := hs.pos (by omega : 1 ≤ k + 1)
    have hE := antitoneOn_fistaLyapunovEnergy hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀
      hlam₁ hL hs hz x₀ x₁ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hk2) hk2
    have hdom := apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv (momentumParam t)
      hlam₀ x₀ x₁ hk2
    have hsub : 0 ≤ TauCeti.compositeObj f g (x (k + 1)) - compositeOptVal f g :=
      sub_nonneg.2 (compositeOptVal_le_of_isMinOn hg_prop hz hdom)
    have hterm : 0 ≤ (lam : ℝ) * t (k + 1) ^ 2 *
        (TauCeti.compositeObj f g (x (k + 1)) - compositeOptVal f g) := by positivity
    have hz_bd : ‖anchorSeq t x (k + 1) - z‖ ≤
        Real.sqrt (2 * fistaLyapunovEnergy f g lam t x z 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [fistaLyapunovEnergy_def] at hE
      linarith
    have hxk_bd : ‖x k - z‖ ≤ max R 0 := by
      have hm := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
      rw [dist_eq_norm] at hm
      exact hm.trans (le_max_left R 0)
    have hsmul : t (k + 1) • (x (k + 1) - x k) =
        (anchorSeq t x (k + 1) - z) - (x k - z) := by
      rw [anchorSeq_def]
      simp only [Nat.add_sub_cancel]
      abel
    have hprod : t (k + 1) * ‖x (k + 1) - x k‖ ≤ C := by
      calc
        t (k + 1) * ‖x (k + 1) - x k‖ = ‖t (k + 1) • (x (k + 1) - x k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg htk.le]
        _ = ‖(anchorSeq t x (k + 1) - z) - (x k - z)‖ := by rw [hsmul]
        _ ≤ ‖anchorSeq t x (k + 1) - z‖ + ‖x k - z‖ := norm_sub_le _ _
        _ ≤ C := add_le_add hz_bd hxk_bd
    exact (le_div_iff₀ htk).2 (by linarith)

/-- Every weak subsequential cluster point of FISTA is a global minimizer of `f + g`. -/
theorem isMinOn_of_weak_subseq_tendsto_fistaIter {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H}
    (hlim : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ H (fistaIter f g (momentumParam t) lam x₀ x₁ (φ n)))
      Filter.atTop (nhds (toWeakSpace ℝ H xBar))) :
    IsMinOn (TauCeti.erealCompositeObj f g) Set.univ xBar := by
  set x := fistaIter f g (momentumParam t) lam x₀ x₁
  set FStar := compositeOptVal f g
  have hF_lim : Filter.Tendsto (fun k ↦ TauCeti.compositeObj f g (x k))
      Filter.atTop (nhds FStar) :=
    tendsto_compositeObj_fistaIter hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁ hL
      hargmin hs x₀ x₁
  have hmem_sublevel : ∀ ε : ℝ, 0 < ε →
      g xBar ≠ ⊤ ∧ TauCeti.compositeObj f g xBar ≤ FStar + ε := by
    intro ε hε
    let S : Set H := {u : H | g u ≠ ⊤ ∧ TauCeti.compositeObj f g u ≤ FStar + ε}
    have hS_conv : Convex ℝ S := by
      intro u hu v hv a b ha hb hab
      refine ⟨(convex_dom_of_convex_epigraph hg_prop hg_conv) hu.1 hv.1 ha hb hab, ?_⟩
      have hF_conv := TauCeti.convexOn_compositeObj hf_conv hg_conv hg_prop.ne_bot
      have hcv : TauCeti.compositeObj f g (a • u + b • v) ≤
          a * TauCeti.compositeObj f g u + b * TauCeti.compositeObj f g v := by
        simpa only [smul_eq_mul] using hF_conv.2 hu.1 hv.1 ha hb hab
      calc
        TauCeti.compositeObj f g (a • u + b • v) ≤
            a * TauCeti.compositeObj f g u + b * TauCeti.compositeObj f g v := hcv
        _ ≤ a * (FStar + ε) + b * (FStar + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
        _ = FStar + ε := by rw [← add_mul, hab, one_mul]
    have hS_closed : IsClosed S := by
      refine isSeqClosed_iff_isClosed.1 fun u uBar hu_mem hu_lim ↦ ?_
      have hstep : ∀ δ : ℝ, 0 < δ →
          g uBar ≤ ((FStar + ε - f uBar + δ : ℝ) : EReal) := by
        intro δ hδ
        have hf_cont := (hf_smooth.continuous.tendsto uBar).comp hu_lim
        have hlt : ∀ᶠ n in Filter.atTop, f uBar - δ < f (u n) :=
          hf_cont.eventually (lt_mem_nhds (sub_lt_self _ hδ))
        have hg_ev : ∀ᶠ n in Filter.atTop,
            g (u n) ≤ ((FStar + ε - f uBar + δ : ℝ) : EReal) := by
          filter_upwards [hlt] with n hn
          have hdom := (hu_mem n).1
          have hval := (hu_mem n).2
          rw [TauCeti.compositeObj_def] at hval
          rw [← EReal.coe_toReal hdom (hg_prop.ne_bot (u n)), EReal.coe_le_coe_iff]
          linarith
        have hpre : IsClosed {w : H | g w ≤ ((FStar + ε - f uBar + δ : ℝ) : EReal)} :=
          hg_lsc.isClosed_preimage _
        exact hpre.mem_of_tendsto hu_lim hg_ev
      have htop : g uBar ≠ ⊤ := by
        intro h
        have h1 := hstep 1 zero_lt_one
        rw [h, top_le_iff] at h1
        exact EReal.coe_ne_top _ h1
      refine ⟨htop, ?_⟩
      rw [TauCeti.compositeObj_def]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h1 := hstep δ hδ
      rw [← EReal.coe_toReal htop (hg_prop.ne_bot uBar), EReal.coe_le_coe_iff] at h1
      linarith
    have hS_wclosed : IsClosed (toWeakSpace ℝ H '' S) := by
      rw [← hS_closed.closure_eq, hS_conv.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hev : ∀ᶠ n in Filter.atTop, toWeakSpace ℝ H (x (φ n)) ∈ toWeakSpace ℝ H '' S := by
      have hidx : ∀ᶠ n in Filter.atTop, 2 ≤ φ n :=
        hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop 2)
      have hlt : ∀ᶠ n in Filter.atTop, TauCeti.compositeObj f g (x (φ n)) < FStar + ε :=
        (hF_lim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
      filter_upwards [hidx, hlt] with n hn2 hnlt
      refine ⟨x (φ n), ⟨?_, hnlt.le⟩, rfl⟩
      exact apply_fistaIter_ne_top_of_two_le f hg_prop hg_lsc hg_conv (momentumParam t)
        hlam₀ x₀ x₁ hn2
    have hxBar_mem : toWeakSpace ℝ H xBar ∈ toWeakSpace ℝ H '' S :=
      hS_wclosed.mem_of_tendsto hlim hev
    exact (toWeakSpace ℝ H).injective.mem_set_image.1 hxBar_mem
  have hxBar_top : g xBar ≠ ⊤ := (hmem_sublevel 1 zero_lt_one).1
  obtain ⟨z₀, hz₀⟩ := hargmin
  rw [isMinOn_erealCompositeObj_iff hg_prop ⟨z₀, hz₀⟩]
  refine ⟨hxBar_top, le_antisymm ?_ (compositeOptVal_le_of_isMinOn hg_prop hz₀ hxBar_top)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ (hmem_sublevel ε hε).2

/-- **Section 2.4 Main FISTA Theorem (`\eqref{cond:t}`):** If `f` is convex and `L`-smooth, `g` is
proper, convex, and lower semicontinuous with nonempty set of minimizers, `0 < lam ≤ 1 / L`, and
`(t_k)_{k ≥ 1}` satisfies `\eqref{cond:t}` (`IsSubquadraticWeightSeq t`), then the FISTA iterate
sequence `(x_k)_{k ≥ 0}` converges weakly to a global minimizer of `f + g`. -/
theorem tendsto_weakSpace_fistaIter {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (hs : IsSubquadraticWeightSeq t) (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn (TauCeti.erealCompositeObj f g) Set.univ xStar ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (fistaIter f g (momentumParam t) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) := by
  set x := fistaIter f g (momentumParam t) lam x₀ x₁
  have hbdd := isBounded_range_fistaIter hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁ hL
    hargmin hs x₀ x₁
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨z, φ, hφ, hz_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
  have hz_min : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z :=
    isMinOn_of_weak_subseq_tendsto_fistaIter hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀
      hlam₁ hL hargmin hs x₀ x₁ hφ hz_lim
  refine ⟨z, hz_min, tendsto_weakSpace_of_isBounded_of_subseq_unique hbdd fun ψ v hψ hv_lim ↦ ?_⟩
  have hv_min : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ v :=
    isMinOn_of_weak_subseq_tendsto_fistaIter hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀
      hlam₁ hL hargmin hs x₀ x₁ hψ hv_lim
  obtain ⟨Ez, _, hEz⟩ := exists_tendsto_fistaLyapunovEnergy hf_conv hf_smooth hg_prop hg_lsc
    hg_conv hlam₀ hlam₁ hL hs hz_min x₀ x₁
  obtain ⟨Ev, _, hEv⟩ := exists_tendsto_fistaLyapunovEnergy hf_conv hf_smooth hg_prop hg_lsc
    hg_conv hlam₀ hlam₁ hL hs hv_min x₀ x₁
  have hD : Filter.Tendsto (anchorEnergyDiff t x z v) Filter.atTop (nhds (Ez - Ev)) := by
    have hsub := hEz.sub hEv
    refine hsub.congr fun k ↦ ?_
    rw [fistaLyapunovEnergy_def, fistaLyapunovEnergy_def, anchorEnergyDiff_def]
    ring
  have hR := tendsto_distSqDiff_of_subquadratic hs x hD
  exact eq_of_weak_subseq_tendsto_of_tendsto_distSqDiff hR hφ hψ hz_lim hv_lim

/-- **Section 2.4 Critical-Regime Specialization (`\eqref{defi:t}`):** For any critical-regime
momentum weight sequence `ht : IsCriticalWeightSeq θ t` (including Nesterov's rule
`nesterovWeightSeq` and Chambolle–Dossal `chambolleDossalSeq 3`), the FISTA iterates
`(x_k)_{k ≥ 0}` converge weakly to a global minimizer of `f + g`. -/
theorem tendsto_weakSpace_fistaIter_of_isCritical {L θ : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {t : ℕ → ℝ} {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn (TauCeti.erealCompositeObj f g) Set.univ xStar ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (fistaIter f g (momentumParam t) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) :=
  tendsto_weakSpace_fistaIter hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁ hL hargmin
    ht.isSubquadraticWeightSeq x₀ x₁

/-- **Section 2.4 FISTA Convergence (Nesterov rule, `θ = 0`):** The FISTA iterates generated with
classical Nesterov weights `nesterovWeightSeq` converge weakly to a global minimizer of `f + g`. -/
theorem tendsto_weakSpace_fistaIter_nesterov {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn (TauCeti.erealCompositeObj f g) Set.univ xStar ∧
      Filter.Tendsto
        (fun k ↦ toWeakSpace ℝ H
          (fistaIter f g (momentumParam nesterovWeightSeq) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) :=
  tendsto_weakSpace_fistaIter_of_isCritical hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁
    hL hargmin isCriticalWeightSeq_nesterovWeightSeq x₀ x₁

/-- **Section 2.4 FISTA Convergence (Chambolle–Dossal rule, `α = 3`, `θ = 1 / 2`):** The FISTA
iterates generated with Chambolle–Dossal weights `chambolleDossalSeq 3` converge weakly to a global
minimizer of `f + g`. -/
theorem tendsto_weakSpace_fistaIter_chambolleDossal_three {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {lam : ℝ≥0} (hlam₀ : 0 < lam) (hlam₁ : (lam : ℝ) ≤ 1 / L) (hL : 0 < L)
    (hargmin : {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty)
    (x₀ x₁ : H) :
    ∃ xStar : H, IsMinOn (TauCeti.erealCompositeObj f g) Set.univ xStar ∧
      Filter.Tendsto
        (fun k ↦ toWeakSpace ℝ H
          (fistaIter f g (momentumParam (chambolleDossalSeq 3)) lam x₀ x₁ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xStar)) :=
  tendsto_weakSpace_fistaIter_of_isCritical hf_conv hf_smooth hg_prop hg_lsc hg_conv hlam₀ hlam₁
    hL hargmin isCriticalWeightSeq_chambolleDossalSeq_three x₀ x₁

end FISTAConvergence

/-! ### Non-vacuity and joint-satisfiability witnesses on nontrivial Hilbert spaces -/

section NonVacuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]

omit [CompleteSpace H] [Nontrivial H] in
private lemma convexOn_half_norm_sq : ConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm := (convexOn_norm convex_univ).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hnorm
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  linarith

omit [Nontrivial H] in
private lemma gradient_half_norm_sq (x : H) : ∇ (fun u : H ↦ ‖u‖ ^ 2 / 2) x = x := by
  apply (InnerProductSpace.toDual ℝ H).injective
  rw [(TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).hasGradientAt.gradient,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

omit [Nontrivial H] in
private lemma hasLipschitzGrad_gradient_half_norm_sq :
    TauCeti.HasLipschitzGrad 1 (fun x : H ↦ ‖x‖ ^ 2 / 2)
      (∇ (fun x : H ↦ ‖x‖ ^ 2 / 2)) := by
  convert TauCeti.hasLipschitzGrad_half_norm_sq (E := H) using 1
  ext x
  exact gradient_half_norm_sq x

omit [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] in
private lemma isMinOn_half_norm_sq_zero : IsMinOn (fun x : H ↦ ‖x‖ ^ 2 / 2) Set.univ 0 := by
  intro x _
  dsimp only [Set.mem_ofPred_eq]
  norm_num
  positivity

/-- Joint-satisfiability witness for **Theorem 1** (`tendsto_weakSpace_accelIter`): on any
nontrivial real Hilbert space `H`, the quadratic objective `f x = ‖x‖ ^ 2 / 2`, `L = 1`,
`lam = 1`, Nesterov weights `nesterovWeightSeq` (`θ = 0`), and nonzero initialization `x₀ ≠ 0`
jointly satisfy every hypothesis and converge weakly to `0`. -/
theorem exists_theorem1_nontrivial_witness :
    ∃ (f : H → ℝ) (L θ lam : ℝ) (t : ℕ → ℝ) (x₀ x₁ xStar : H),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧ 0 < L ∧
        {z : H | IsMinOn f Set.univ z}.Nonempty ∧ 0 < lam ∧ lam ≤ 1 / L ∧
        IsCriticalWeightSeq θ t ∧ x₀ ≠ 0 ∧ IsMinOn f Set.univ xStar ∧
        Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ k))
          Filter.atTop (nhds (toWeakSpace ℝ H xStar)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  obtain ⟨xStar, hxStar, hlim⟩ := tendsto_weakSpace_accelIter
    convexOn_half_norm_sq hasLipschitzGrad_gradient_half_norm_sq zero_lt_one
    ⟨0, isMinOn_half_norm_sq_zero⟩ zero_lt_one (by norm_num)
    isCriticalWeightSeq_nesterovWeightSeq x₀ x₀
  exact ⟨f, 1, 0, 1, nesterovWeightSeq, x₀, x₀, xStar,
    convexOn_half_norm_sq, hasLipschitzGrad_gradient_half_norm_sq, zero_lt_one,
    ⟨0, isMinOn_half_norm_sq_zero⟩, zero_lt_one, by norm_num,
    isCriticalWeightSeq_nesterovWeightSeq, hx₀, hxStar, hlim⟩

/-- Joint-satisfiability witness for the **FISTA convergence theorem**
(`tendsto_weakSpace_fistaIter_of_isCritical`): on any nontrivial real Hilbert space `H`,
`f x = ‖x‖ ^ 2 / 2`, the nonsmooth closed-unit-ball indicator
`g x = if x ∈ Metric.closedBall 0 1 then 0 else ⊤` (attaining `⊤` outside the unit ball),
`L = 1`, `lam = 1 / 2`, and Chambolle–Dossal weights `chambolleDossalSeq 3` (`θ = 1 / 2`)
jointly satisfy every hypothesis with nonzero initialization `x₀ ≠ 0`. -/
theorem exists_fista_nontrivial_witness :
    ∃ (f : H → ℝ) (g : H → EReal) (L θ : ℝ) (lam : ℝ≥0) (t : ℕ → ℝ) (x₀ x₁ xStar : H),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧ 0 < L ∧
        TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧
        {z : H | IsMinOn (TauCeti.erealCompositeObj f g) Set.univ z}.Nonempty ∧
        0 < lam ∧ (lam : ℝ) ≤ 1 / L ∧ IsCriticalWeightSeq θ t ∧ x₀ ≠ 0 ∧ (∃ u : H, g u = ⊤) ∧
        IsMinOn (TauCeti.erealCompositeObj f g) Set.univ xStar ∧
        Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (fistaIter f g (momentumParam t) lam x₀ x₁ k))
          Filter.atTop (nhds (toWeakSpace ℝ H xStar)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let B : Set H := Metric.closedBall (0 : H) 1
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : H → EReal := fun x ↦ if x ∈ B then 0 else ⊤
  have h0B : (0 : H) ∈ B := Metric.mem_closedBall_self zero_le_one
  have hg_prop : TauCeti.IsProper g := by
    simpa only [g, EReal.coe_zero] using TauCeti.isProper_ite ⟨0, h0B⟩ (fun _ : H ↦ (0 : ℝ))
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · have heq : g ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
      rw [heq]
      exact isClosed_univ
    · by_cases hy0 : (0 : EReal) ≤ y
      · have heq : g ⁻¹' Set.Iic y = B := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, g]
          split_ifs with hx
          · simp [hx, hy0]
          · simp [hx, hy_top]
        rw [heq]
        exact Metric.isClosed_closedBall
      · have heq : g ⁻¹' Set.Iic y = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, g]
          split_ifs with hx
          · exact hy0
          · simp [hy_top]
        rw [heq]
        exact isClosed_empty
  have hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} := by
    have hepi : {p : H × ℝ | g p.1 ≤ p.2} = B ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨x, r⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici, g]
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    rw [hepi]
    exact (convex_closedBall (0 : H) 1).prod (convex_Ici (0 : ℝ))
  have hmin0 : IsMinOn (TauCeti.erealCompositeObj f g) Set.univ 0 := by
    intro x _
    dsimp only [Set.mem_ofPred_eq]
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g, h0B]
    rw [hf0, hg0, EReal.coe_zero, zero_add]
    have hfx : (0 : EReal) ≤ (f x : EReal) := EReal.coe_nonneg.2 (by dsimp [f]; positivity)
    have hgx : (0 : EReal) ≤ g x := by
      dsimp only [g]
      split_ifs <;> simp
    exact add_nonneg hfx hgx
  have htop : ∃ u : H, g u = ⊤ := by
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
    refine ⟨(2 / ‖x₀‖) • x₀, ?_⟩
    have hnotB : (2 / ‖x₀‖) • x₀ ∉ B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ 2 hx₀_pos.ne']
      norm_num
    simp [g, hnotB]
  let lam : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hlam₀ : 0 < lam := by change (0 : ℝ) < 1 / 2; norm_num
  obtain ⟨xStar, hxStar, hlim⟩ := tendsto_weakSpace_fistaIter_of_isCritical
    convexOn_half_norm_sq hasLipschitzGrad_gradient_half_norm_sq hg_prop hg_lsc hg_conv hlam₀
    (by change (1 / 2 : ℝ) ≤ 1 / 1; norm_num) zero_lt_one ⟨0, hmin0⟩
    isCriticalWeightSeq_chambolleDossalSeq_three x₀ x₀
  exact ⟨f, g, 1, 1 / 2, lam, chambolleDossalSeq 3, x₀, x₀, xStar,
    convexOn_half_norm_sq, hasLipschitzGrad_gradient_half_norm_sq, zero_lt_one,
    hg_prop, hg_lsc, hg_conv, ⟨0, hmin0⟩, hlam₀, by change (1 / 2 : ℝ) ≤ 1 / 1; norm_num,
    isCriticalWeightSeq_chambolleDossalSeq_three, hx₀, htop, hxStar, hlim⟩

end NonVacuity

end Papers.arxiv_2510_22715
