module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "Regularized Multiobjective Optimization with
   Directionally Lipschitzian Data", arXiv:2511.16336, https://arxiv.org/abs/2511.16336v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_16336/README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.VariationalAnalysis.DirectionalLipschitz
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

/-!
# Core Definitions for Regularized Multiobjective Optimization with Directionally Lipschitzian Data

Core variational-analytic, directional-Lipschitz, Pareto-optimality, and proximal-regularization
definitions from Sections 2–4 of Bento, Cruz Neto, Lopes, Mordukhovich, and Silva Filho
(`arXiv:2511.16336`):

- `TendstoAttentively`, `pkOuterLimit`: attentive convergence $u^k \stackrel{f}{\to} \bar{x}$ and
  Painlevé–Kuratowski sequential outer limits.
- `IsDirectionallyLipschitzVecAt`, `IsDirectionallyLipschitzVec`: componentwise directional
  Lipschitzness of vector-valued objective mappings.
- `paretoArgmin`, `regObjective`, `regExcess`, `regFeasibleSet`, `IsRegParetoSol`, `meritMaxFun`:
  constrained Pareto optimality, proximal-type regularized multiobjective models, and the
  auxiliary scalar merit function $\varphi_\gamma$.

## Main declarations

- `Papers.arxiv_2511_16336.TendstoAttentively`
- `Papers.arxiv_2511_16336.pkOuterLimit`
- `Papers.arxiv_2511_16336.IsDirectionallyLipschitzVecAt`
- `Papers.arxiv_2511_16336.IsDirectionallyLipschitzVec`
- `Papers.arxiv_2511_16336.paretoArgmin`
- `Papers.arxiv_2511_16336.regObjective`
- `Papers.arxiv_2511_16336.regExcess`
- `Papers.arxiv_2511_16336.regFeasibleSet`
- `Papers.arxiv_2511_16336.IsRegParetoSol`
- `Papers.arxiv_2511_16336.meritMaxFun`

## Source correspondence

Anchored to `MainRevised.tex` (`arXiv:2511.16336`):
- Section 2 (`\label{prel}`, `\eqref{pk}`): `TendstoAttentively`, `pkOuterLimit`.
- Definition `\label{dir-lip}` (`\eqref{dir-lip1}`): `IsDirectionallyLipschitzVecAt`,
  `IsDirectionallyLipschitzVec`.
- Definition `\label{pareto}` (`\eqref{eq:mp}`): `paretoArgmin`.
- Regularized multiobjective model `\eqref{eq:mp1}`: `regObjective`, `regExcess`,
  `regFeasibleSet`, `IsRegParetoSol`.
- Proposition `\label{lemma3.1}` (`\eqref{max-func}`): `meritMaxFun`.

## Formalization notes

None in this module; formalization notes regarding Example `\ref{ex(H)}`,
Proposition `\ref{max}`(ii), Theorem `\ref{minindirectionally}`, and Theorem `\ref{teoCO}` are
recorded in `Papers/arxiv_2511_16336/README.md` (`## Formalization Notes`) and witnessed in
`Examples.lean`, `SubdiffCalculus.lean`, and `Optimality.lean`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2511_16336

/-! ### Attentive Sequence Convergence and Outer Limits -/

/-- Attentive sequence convergence `u k → xBar` with `f (u k) → f xBar` in `EReal`
at a finite-valued point `xBar` (`f xBar ≠ ⊥` and `f xBar ≠ ⊤`). -/
def TendstoAttentively {E : Type*} [TopologicalSpace E]
    (f : E → EReal) (u : ℕ → E) (xBar : E) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
    Tendsto u atTop (nhds xBar) ∧
    Tendsto (f ∘ u) atTop (nhds (f xBar))

/-- Definitional unfolding of `TendstoAttentively`. -/
theorem tendstoAttentively_def {E : Type*} [TopologicalSpace E]
    (f : E → EReal) (u : ℕ → E) (xBar : E) :
    TendstoAttentively f u xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        Tendsto u atTop (nhds xBar) ∧
        Tendsto (f ∘ u) atTop (nhds (f xBar)) := Iff.rfl

/-- Logical characterization of `TendstoAttentively`. -/
@[simp, grind =]
theorem tendstoAttentively_iff {E : Type*} [TopologicalSpace E]
    {f : E → EReal} {u : ℕ → E} {xBar : E} :
    TendstoAttentively f u xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        Tendsto u atTop (nhds xBar) ∧
        Tendsto (f ∘ u) atTop (nhds (f xBar)) := Iff.rfl

/-- Characterization of `TendstoAttentively` for a real-valued function coerced to `EReal`. -/
theorem tendstoAttentively_coe_iff {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} {u : ℕ → E} {xBar : E} :
    TendstoAttentively (fun x ↦ (g x : EReal)) u xBar ↔
      Tendsto u atTop (nhds xBar) ∧ Tendsto (g ∘ u) atTop (nhds (g xBar)) := by
  simp only [tendstoAttentively_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and]
  exact and_congr_right fun _ ↦ EReal.tendsto_coe

/-- Painlevé–Kuratowski sequential outer limit `Limsup_{z → zBar} G(z)` of a set-valued map
`G : E → Set F`. -/
def pkOuterLimit {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (G : E → Set F) (zBar : E) : Set F :=
  {y : F | ∃ (z : ℕ → E) (w : ℕ → F),
    Tendsto z atTop (nhds zBar) ∧ Tendsto w atTop (nhds y) ∧ ∀ k, w k ∈ G (z k)}

/-- Definitional unfolding of `pkOuterLimit`. -/
theorem pkOuterLimit_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (G : E → Set F) (zBar : E) :
    pkOuterLimit G zBar =
      {y : F | ∃ (z : ℕ → E) (w : ℕ → F),
        Tendsto z atTop (nhds zBar) ∧ Tendsto w atTop (nhds y) ∧ ∀ k, w k ∈ G (z k)} := by
  exact rfl

/-- Membership characterization for `pkOuterLimit`. -/
@[simp, grind =]
theorem mem_pkOuterLimit_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {G : E → Set F} {zBar : E} {y : F} :
    y ∈ pkOuterLimit G zBar ↔
      ∃ (z : ℕ → E) (w : ℕ → F),
        Tendsto z atTop (nhds zBar) ∧ Tendsto w atTop (nhds y) ∧ ∀ k, w k ∈ G (z k) := by
  exact Iff.rfl

/-! ### Directionally Lipschitzian Vector Mappings -/

section VectorDirLip

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector mapping `F : E → ι → ℝ` is directionally Lipschitzian at `xBar : E` if each
coordinate function `x ↦ (F x i : EReal)` is directionally Lipschitzian at `xBar`. -/
def IsDirectionallyLipschitzVecAt (F : E → ι → ℝ) (xBar : E) : Prop :=
  ∀ i : ι, VariationalAnalysis.IsDirectionallyLipschitzAt (fun x ↦ (F x i : EReal)) xBar

/-- Definitional unfolding of `IsDirectionallyLipschitzVecAt`. -/
theorem isDirectionallyLipschitzVecAt_def (F : E → ι → ℝ) (xBar : E) :
    IsDirectionallyLipschitzVecAt F xBar ↔
      ∀ i : ι, VariationalAnalysis.IsDirectionallyLipschitzAt (fun x ↦ (F x i : EReal)) xBar :=
  Iff.rfl

/-- Logical characterization of `IsDirectionallyLipschitzVecAt`. -/
@[simp, grind =]
theorem isDirectionallyLipschitzVecAt_iff {F : E → ι → ℝ} {xBar : E} :
    IsDirectionallyLipschitzVecAt F xBar ↔
      ∀ i : ι, VariationalAnalysis.IsDirectionallyLipschitzAt (fun x ↦ (F x i : EReal)) xBar :=
  Iff.rfl

/-- A vector mapping `F : E → ι → ℝ` is globally directionally Lipschitzian on `E` if it is
directionally Lipschitzian at every point `x : E`. -/
def IsDirectionallyLipschitzVec (F : E → ι → ℝ) : Prop :=
  ∀ x : E, IsDirectionallyLipschitzVecAt F x

/-- Definitional unfolding of `IsDirectionallyLipschitzVec`. -/
theorem isDirectionallyLipschitzVec_def (F : E → ι → ℝ) :
    IsDirectionallyLipschitzVec F ↔ ∀ x : E, IsDirectionallyLipschitzVecAt F x := Iff.rfl

/-- Logical characterization of `IsDirectionallyLipschitzVec`. -/
@[simp, grind =]
theorem isDirectionallyLipschitzVec_iff {F : E → ι → ℝ} :
    IsDirectionallyLipschitzVec F ↔ ∀ x : E, IsDirectionallyLipschitzVecAt F x := Iff.rfl

/-- Every coordinate of a globally directionally Lipschitzian vector mapping is lower
semicontinuous on `E`. -/
theorem IsDirectionallyLipschitzVec.lowerSemicontinuous_coord {F : E → ι → ℝ}
    (hF : IsDirectionallyLipschitzVec F) (i : ι) :
    LowerSemicontinuous (fun x ↦ F x i) :=
  VariationalAnalysis.lowerSemicontinuous_of_isDirectionallyLipschitz_coe fun x ↦ hF x i

end VectorDirLip

/-! ### Pareto Optimality and Proximal-Type Regularized Multiobjective Problems -/

/-- The Pareto optimal solution set `argmin {F(x) | x ∈ Ω}` of `min {F(x) | x ∈ Ω}`. -/
def paretoArgmin {E ι : Type*} (Ω : Set E) (F : E → ι → ℝ) : Set E :=
  {xBar : E | Multiobjective.IsEfficient Ω F xBar}

/-- Definitional unfolding of `paretoArgmin`. -/
theorem paretoArgmin_def {E ι : Type*} (Ω : Set E) (F : E → ι → ℝ) :
    paretoArgmin Ω F = {xBar : E | Multiobjective.IsEfficient Ω F xBar} := by exact rfl

/-- Membership characterization for `paretoArgmin`. -/
@[simp, grind =]
theorem mem_paretoArgmin_iff {E ι : Type*} {Ω : Set E} {F : E → ι → ℝ} {xBar : E} :
    xBar ∈ paretoArgmin Ω F ↔ Multiobjective.IsEfficient Ω F xBar := by exact Iff.rfl

/-- Proximal-type regularized multiobjective objective mapping
`Ψ(x) = F(x) + λ ‖x - xTilde‖² Υ`. -/
def regObjective {E ι : Type*} [NormedAddCommGroup E]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ) (x : E) (i : ι) : ℝ :=
  F x i + lam * ‖x - xTilde‖ ^ 2 * upsilon i

/-- Definitional unfolding of `regObjective`. -/
theorem regObjective_def {E ι : Type*} [NormedAddCommGroup E]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ) (x : E) (i : ι) :
    regObjective F xTilde lam upsilon x i = F x i + lam * ‖x - xTilde‖ ^ 2 * upsilon i := by
  exact rfl

/-- Pointwise evaluation formula for `regObjective`. -/
@[simp, grind =]
theorem regObjective_apply {E ι : Type*} [NormedAddCommGroup E]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ) (x : E) (i : ι) :
    regObjective F xTilde lam upsilon x i = F x i + lam * ‖x - xTilde‖ ^ 2 * upsilon i := by
  exact rfl

/-- At `x = xTilde`, `regObjective` agrees with `F xTilde`. -/
theorem regObjective_self {E ι : Type*} [NormedAddCommGroup E]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ) (i : ι) :
    regObjective F xTilde lam upsilon xTilde i = F xTilde i := by
  simp

/-- Improvement-constraint mapping `Φ(x) = F(x) - F(xTilde)` defining `𝒟`. -/
def regExcess {E ι : Type*} (F : E → ι → ℝ) (xTilde : E) (x : E) (i : ι) : ℝ :=
  F x i - F xTilde i

/-- Definitional unfolding of `regExcess`. -/
theorem regExcess_def {E ι : Type*} (F : E → ι → ℝ) (xTilde : E) (x : E) (i : ι) :
    regExcess F xTilde x i = F x i - F xTilde i := by exact rfl

/-- Pointwise evaluation formula for `regExcess`. -/
@[simp, grind =]
theorem regExcess_apply {E ι : Type*} (F : E → ι → ℝ) (xTilde : E) (x : E) (i : ι) :
    regExcess F xTilde x i = F x i - F xTilde i := by exact rfl

/-- At `x = xTilde`, `regExcess` vanishes identically. -/
theorem regExcess_self {E ι : Type*} (F : E → ι → ℝ) (xTilde : E) (i : ι) :
    regExcess F xTilde xTilde i = 0 := by
  simp

/-- Regularized feasible set `𝒟 = {x ∈ Ω | F(x) - F(xTilde) ≤ 0}`. -/
def regFeasibleSet {E ι : Type*} (Ω : Set E) (F : E → ι → ℝ) (xTilde : E) : Set E :=
  {x ∈ Ω | ∀ i, regExcess F xTilde x i ≤ 0}

/-- Definitional unfolding of `regFeasibleSet`. -/
theorem regFeasibleSet_def {E ι : Type*} (Ω : Set E) (F : E → ι → ℝ) (xTilde : E) :
    regFeasibleSet Ω F xTilde = {x ∈ Ω | ∀ i, regExcess F xTilde x i ≤ 0} := by exact rfl

/-- Membership characterization for `regFeasibleSet`. -/
@[simp, grind =]
theorem mem_regFeasibleSet_iff {E ι : Type*} {Ω : Set E} {F : E → ι → ℝ} {xTilde x : E} :
    x ∈ regFeasibleSet Ω F xTilde ↔ x ∈ Ω ∧ ∀ i, regExcess F xTilde x i ≤ 0 := by exact Iff.rfl

/-- Whenever `xTilde ∈ Ω`, `xTilde` belongs to `regFeasibleSet Ω F xTilde`. -/
theorem mem_regFeasibleSet_self {E ι : Type*} {Ω : Set E} {F : E → ι → ℝ} {xTilde : E}
    (hx : xTilde ∈ Ω) : xTilde ∈ regFeasibleSet Ω F xTilde :=
  ⟨hx, fun i ↦ by simp⟩

/-- `regFeasibleSet Ω F xTilde` is a subset of `Ω`. -/
theorem regFeasibleSet_subset {E ι : Type*} (Ω : Set E) (F : E → ι → ℝ) (xTilde : E) :
    regFeasibleSet Ω F xTilde ⊆ Ω := fun _ hx ↦ hx.1

/-- `xBar` is a Pareto optimal solution to the proximal-type regularized multiobjective
problem `min {Ψ(x) | x ∈ 𝒟}`. -/
def IsRegParetoSol {E ι : Type*} [NormedAddCommGroup E]
    (Ω : Set E) (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ) (xBar : E) : Prop :=
  Multiobjective.IsEfficient (regFeasibleSet Ω F xTilde) (regObjective F xTilde lam upsilon) xBar

/-- Definitional unfolding of `IsRegParetoSol`. -/
theorem isRegParetoSol_def {E ι : Type*} [NormedAddCommGroup E]
    (Ω : Set E) (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ) (xBar : E) :
    IsRegParetoSol Ω F xTilde lam upsilon xBar ↔
      Multiobjective.IsEfficient (regFeasibleSet Ω F xTilde)
        (regObjective F xTilde lam upsilon) xBar := Iff.rfl

/-- Logical characterization of `IsRegParetoSol`. -/
@[simp, grind =]
theorem isRegParetoSol_iff {E ι : Type*} [NormedAddCommGroup E]
    {Ω : Set E} {F : E → ι → ℝ} {xTilde : E} {lam : ℝ} {upsilon : ι → ℝ} {xBar : E} :
    IsRegParetoSol Ω F xTilde lam upsilon xBar ↔
      Multiobjective.IsEfficient (regFeasibleSet Ω F xTilde)
        (regObjective F xTilde lam upsilon) xBar := Iff.rfl

/-- Any regularized Pareto optimal solution belongs to `regFeasibleSet Ω F xTilde`. -/
theorem IsRegParetoSol.mem_regFeasibleSet {E ι : Type*} [NormedAddCommGroup E]
    {Ω : Set E} {F : E → ι → ℝ} {xTilde : E} {lam : ℝ} {upsilon : ι → ℝ} {xBar : E}
    (h : IsRegParetoSol Ω F xTilde lam upsilon xBar) : xBar ∈ regFeasibleSet Ω F xTilde := h.1

/-- Any regularized Pareto optimal solution belongs to the geometric constraint set `Ω`. -/
theorem IsRegParetoSol.mem {E ι : Type*} [NormedAddCommGroup E]
    {Ω : Set E} {F : E → ι → ℝ} {xTilde : E} {lam : ℝ} {upsilon : ι → ℝ} {xBar : E}
    (h : IsRegParetoSol Ω F xTilde lam upsilon xBar) : xBar ∈ Ω := h.1.1

/-- Any regularized Pareto optimal solution satisfies `F xBar i ≤ F xTilde i` for every `i`. -/
theorem IsRegParetoSol.excess_nonpos {E ι : Type*} [NormedAddCommGroup E]
    {Ω : Set E} {F : E → ι → ℝ} {xTilde : E} {lam : ℝ} {upsilon : ι → ℝ} {xBar : E}
    (h : IsRegParetoSol Ω F xTilde lam upsilon xBar) (i : ι) :
    regExcess F xTilde xBar i ≤ 0 := h.1.2 i

/-- Auxiliary scalar merit function
`φ_γ(x) = max_{i ∈ ι} max(ψ_i(x) - ψ_i(xBar) + γ, φ_i(x))` used in the Ekeland variational
argument for regularized Pareto optimal solutions. -/
def meritMaxFun {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] [Nonempty ι]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ)
    (xBar : E) (gamma : ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    max (regObjective F xTilde lam upsilon x i - regObjective F xTilde lam upsilon xBar i + gamma)
      (regExcess F xTilde x i)

/-- Definitional unfolding of `meritMaxFun`. -/
theorem meritMaxFun_def {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] [Nonempty ι]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ)
    (xBar : E) (gamma : ℝ) (x : E) :
    meritMaxFun F xTilde lam upsilon xBar gamma x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        max (regObjective F xTilde lam upsilon x i -
          regObjective F xTilde lam upsilon xBar i + gamma) (regExcess F xTilde x i) := by
  exact rfl

/-- Pointwise evaluation formula for `meritMaxFun`. -/
@[simp, grind =]
theorem meritMaxFun_apply {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] [Nonempty ι]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ)
    (xBar : E) (gamma : ℝ) (x : E) :
    meritMaxFun F xTilde lam upsilon xBar gamma x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        max (regObjective F xTilde lam upsilon x i -
          regObjective F xTilde lam upsilon xBar i + gamma) (regExcess F xTilde x i) := by
  exact rfl

/-- Nonpositivity characterization for `meritMaxFun`: `meritMaxFun ... x ≤ 0` iff every coordinate
satisfies both `ψ_i(x) - ψ_i(xBar) + γ ≤ 0` and `φ_i(x) ≤ 0`. -/
theorem meritMaxFun_nonpos_iff {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] [Nonempty ι]
    {F : E → ι → ℝ} {xTilde : E} {lam : ℝ} {upsilon : ι → ℝ}
    {xBar x : E} {gamma : ℝ} :
    meritMaxFun F xTilde lam upsilon xBar gamma x ≤ 0 ↔
      ∀ i : ι,
        regObjective F xTilde lam upsilon x i -
          regObjective F xTilde lam upsilon xBar i + gamma ≤ 0 ∧
        regExcess F xTilde x i ≤ 0 := by
  simp only [meritMaxFun_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    max_le_iff]

/-- At `x = xBar ∈ regFeasibleSet Ω F xTilde`, `meritMaxFun` evaluates to `gamma` whenever
`0 ≤ gamma`. -/
theorem meritMaxFun_self_eq {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] [Nonempty ι]
    {Ω : Set E} {F : E → ι → ℝ} {xTilde : E} {lam : ℝ} {upsilon : ι → ℝ}
    {xBar : E} (hxBar : xBar ∈ regFeasibleSet Ω F xTilde) {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    meritMaxFun F xTilde lam upsilon xBar gamma xBar = gamma := by
  refine le_antisymm ?_ ?_
  · rw [meritMaxFun_apply, Finset.sup'_le_iff]
    intro i _
    exact max_le (by linarith) ((hxBar.2 i).trans hgamma)
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hle :
        max (regObjective F xTilde lam upsilon xBar i₀ -
          regObjective F xTilde lam upsilon xBar i₀ + gamma) (regExcess F xTilde xBar i₀) ≤
          meritMaxFun F xTilde lam upsilon xBar gamma xBar :=
      Finset.le_sup' (f := fun i ↦ max (regObjective F xTilde lam upsilon xBar i -
        regObjective F xTilde lam upsilon xBar i + gamma) (regExcess F xTilde xBar i))
        (Finset.mem_univ i₀)
    linarith [le_max_left (regObjective F xTilde lam upsilon xBar i₀ -
      regObjective F xTilde lam upsilon xBar i₀ + gamma) (regExcess F xTilde xBar i₀)]

end Papers.arxiv_2511_16336
