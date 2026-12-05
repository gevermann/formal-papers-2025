module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Sobolev and Periodic Sobolev Function Spaces on the Unit Interval (`arXiv:2501.16660v1`)

This module formalizes the continuous Sobolev spaces $H^1(\mathbb{I})$, $H_p^1(\mathbb{I})$, and
$[H_p^1(\mathbb{I})]^2$ on the unit parameter interval $\mathbb{I} = [0, 1]$ used in the weak
formulation and structure-preserving discretization of two-dimensional anisotropic surface
diffusion (`arXiv:2501.16660v1`, Section 2.2) under standard Lean axioms:

1. **Unit-interval Sobolev space $H^1(\mathbb{I})$ (`Papers.arxiv_2501_16660.H1Unit`)**: modeled
   directly on `TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2`, equipped with its
   bounded continuous representative `H1Unit.repCLM : H1Unit →L[ℝ] C(Set.Icc 0 1, ℝ)`, pointwise
   evaluation `H1Unit.eval`, $L^2$ weak derivative `H1Unit.deriv`, fundamental theorem of calculus
   on $[0, 1]$, $L^2$ product integrability, integration by parts, and Lipschitz lift
   `H1Unit.ofLipschitzOn`.
2. **Periodic Sobolev spaces $H_p^1(\mathbb{I})$ (`Papers.arxiv_2501_16660.PeriodicH1`) and
   $[H_p^1(\mathbb{I})]^2$ (`Papers.arxiv_2501_16660.PeriodicH1Vec`)**: cut out as the closed
   submodule `Papers.arxiv_2501_16660.periodicH1Submodule` of endpoint-matching classes
   $u(0) = u(1)$, with constant functions, zero-mean weak derivatives, scalar and planar Euclidean
   periodic integration by parts, and $C^1$ periodic constructors `PeriodicH1.ofContDiff` and
   `PeriodicH1Vec.ofContDiff`.

Conforming piecewise-linear parametric finite element subspaces $\mathbb{K}^h$ and $\mathbb{K}_p^h$
are formalized in `Papers.arxiv_2501_16660.FiniteElementSpaces`.

## Main declarations

* `Papers.arxiv_2501_16660.H1Unit`, `Papers.arxiv_2501_16660.H1Unit.repCLM`,
  `Papers.arxiv_2501_16660.H1Unit.eval`, `Papers.arxiv_2501_16660.H1Unit.deriv`,
  `Papers.arxiv_2501_16660.H1Unit.ofLipschitzOn`.
* `Papers.arxiv_2501_16660.periodicH1Submodule`, `Papers.arxiv_2501_16660.PeriodicH1`,
  `Papers.arxiv_2501_16660.PeriodicH1Vec`,
  `Papers.arxiv_2501_16660.PeriodicH1.integral_eval_mul_deriv_eq_neg`,
  `Papers.arxiv_2501_16660.PeriodicH1Vec.integral_inner_eval_deriv_eq_neg`,
  `Papers.arxiv_2501_16660.PeriodicH1.ofContDiff`,
  `Papers.arxiv_2501_16660.PeriodicH1Vec.ofContDiff`.

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* Section 2.2 (`\eqref{eqn:weak deduce 1}`, `\eqref{eqn:weak deduce 2}`,
  `\eqref{eqn:weak formulation}`): `Papers.arxiv_2501_16660.H1Unit`,
  `Papers.arxiv_2501_16660.periodicH1Submodule`, `Papers.arxiv_2501_16660.PeriodicH1`,
  `Papers.arxiv_2501_16660.PeriodicH1Vec`,
  `Papers.arxiv_2501_16660.PeriodicH1.integral_eval_mul_deriv_eq_neg`,
  `Papers.arxiv_2501_16660.PeriodicH1Vec.integral_inner_eval_deriv_eq_neg`.
-/

public section

namespace Papers.arxiv_2501_16660

open MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Unit-Interval Sobolev Space $H^1(\mathbb{I})$ -/

/-- The first-order Hilbert Sobolev space $H^1(\mathbb{I}) = W^{1,2}((0, 1))$ on $(0, 1)$. -/
abbrev H1Unit : Type :=
  TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

local instance instIsFiniteMeasureUnitIoo : IsFiniteMeasure (MeasureTheory.volume.restrict
    ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

namespace H1Unit

/-- Continuous linear map sending $u \in H^1(\mathbb{I})$ to its continuous representative on
$[0, 1]$. -/
noncomputable def repCLM : H1Unit →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

/-- Definitional expansion of `H1Unit.repCLM`. -/
theorem repCLM_def : repCLM = TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one := by rfl

/-- Pointwise evaluation of the continuous representative of $u \in H^1(\mathbb{I})$, clamped via
`Set.projIcc 0 1 zero_le_one` outside $[0, 1]$. -/
noncomputable def eval (u : H1Unit) (ρ : ℝ) : ℝ := repCLM u (Set.projIcc 0 1 zero_le_one ρ)

/-- Definitional expansion of `H1Unit.eval`. -/
theorem eval_def (u : H1Unit) (ρ : ℝ) :
    eval u ρ = repCLM u (Set.projIcc 0 1 zero_le_one ρ) := by rfl

@[simp, grind =]
theorem eval_coe_Icc (u : H1Unit) (ρ : Set.Icc (0 : ℝ) 1) : eval u ρ = repCLM u ρ := by
  rw [eval_def, Set.projIcc_of_mem zero_le_one ρ.property]

/-- The $L^2((0, 1))$ weak derivative $\partial_\rho u$ of $u \in H^1(\mathbb{I})$. -/
noncomputable def deriv (u : H1Unit) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  TauCeti.W1p.gradient u

/-- Definitional expansion of `H1Unit.deriv`. -/
theorem deriv_def (u : H1Unit) : deriv u = TauCeti.W1p.gradient u := by rfl

/-- The constant function $c \in \mathbb{R}$ as an element of $H^1(\mathbb{I})$. -/
noncomputable def const (c : ℝ) : H1Unit := TauCeti.W1p.const c

/-- Definitional expansion of `H1Unit.const`. -/
theorem const_def (c : ℝ) : const c = TauCeti.W1p.const c := by rfl

@[simp, grind =]
theorem eval_add (u v : H1Unit) (ρ : ℝ) : eval (u + v) ρ = eval u ρ + eval v ρ := by
  simp [eval_def]

@[simp, grind =]
theorem eval_smul (c : ℝ) (u : H1Unit) (ρ : ℝ) : eval (c • u) ρ = c * eval u ρ := by
  simp [eval_def]

@[simp, grind =]
theorem eval_sub (u v : H1Unit) (ρ : ℝ) : eval (u - v) ρ = eval u ρ - eval v ρ := by
  simp [eval_def]

@[simp, grind =]
theorem eval_neg (u : H1Unit) (ρ : ℝ) : eval (-u) ρ = -eval u ρ := by simp [eval_def]

@[simp, grind =]
theorem eval_zero (ρ : ℝ) : eval 0 ρ = 0 := by simp [eval_def]

/-- Pointwise evaluation commutes with finite sums in $H^1(\mathbb{I})$. -/
theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → H1Unit) (ρ : ℝ) :
    eval (∑ i ∈ s, f i) ρ = ∑ i ∈ s, eval (f i) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, eval_add, ih, Finset.sum_insert hi]

@[simp, grind =]
theorem eval_const (c ρ : ℝ) : eval (const c) ρ = c := by
  rw [eval_def, repCLM_def, const_def, TauCeti.W1p.intervalRepresentativeL_const]; rfl

@[simp, grind =]
theorem deriv_add (u v : H1Unit) : deriv (u + v) = deriv u + deriv v := by simp [deriv_def]

@[simp, grind =]
theorem deriv_sub (u v : H1Unit) : deriv (u - v) = deriv u - deriv v := by simp [deriv_def]

@[simp, grind =]
theorem deriv_neg (u : H1Unit) : deriv (-u) = -deriv u := by simp [deriv_def]

@[simp, grind =]
theorem deriv_smul (c : ℝ) (u : H1Unit) : deriv (c • u) = c • deriv u := by
  rw [deriv_def, deriv_def, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]

@[simp, grind =]
theorem deriv_zero : deriv 0 = 0 := by
  rw [deriv_def, ← TauCeti.W1p.gradientL_apply, map_zero]

@[simp, grind =]
theorem deriv_const (c : ℝ) : deriv (const c) = 0 := by
  rw [deriv_def, const_def, TauCeti.W1p.gradient_const]

/-- Almost-everywhere additivity of `H1Unit.deriv` on $(0, 1)$. -/
theorem deriv_add_ae (u v : H1Unit) :
    ⇑(deriv (u + v)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ deriv u ρ + deriv v ρ := by
  rw [deriv_add]; exact Lp.coeFn_add (deriv u) (deriv v)

/-- Almost-everywhere scalar homogeneity of `H1Unit.deriv` on $(0, 1)$. -/
theorem deriv_smul_ae (c : ℝ) (u : H1Unit) :
    ⇑(deriv (c • u)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ c * deriv u ρ := by
  rw [deriv_smul]; exact Lp.coeFn_smul c (deriv u)

/-- Almost-everywhere subtraction rule for `H1Unit.deriv` on $(0, 1)$. -/
theorem deriv_sub_ae (u v : H1Unit) :
    ⇑(deriv (u - v)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ deriv u ρ - deriv v ρ := by
  rw [deriv_sub]; exact Lp.coeFn_sub (deriv u) (deriv v)

/-- Almost-everywhere negation rule for `H1Unit.deriv` on $(0, 1)$. -/
theorem deriv_neg_ae (u : H1Unit) :
    ⇑(deriv (-u)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ -deriv u ρ := by
  rw [deriv_neg]; exact Lp.coeFn_neg (deriv u)

/-- The weak derivative of `0 : H1Unit` vanishes almost everywhere on $(0, 1)$. -/
theorem deriv_zero_ae :
    ⇑(deriv 0) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ 0 := by
  rw [deriv_zero]; exact Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- The weak derivative of `H1Unit.const c` vanishes almost everywhere on $(0, 1)$. -/
theorem deriv_const_ae (c : ℝ) :
    ⇑(deriv (const c)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ 0 := by
  rw [deriv_const]; exact Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Continuity of `H1Unit.eval u` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_eval (u : H1Unit) : Continuous (eval u) :=
  (repCLM u).continuous.comp continuous_projIcc

/-- Almost-everywhere agreement of `TauCeti.W1p.value u` and `H1Unit.eval u` on $(0, 1)$. -/
theorem value_ae_eq_eval (u : H1Unit) :
    TauCeti.W1p.value u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] eval u :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u

/-- Two elements of $H^1(\mathbb{I})$ are equal whenever their continuous evaluations agree on
$[0, 1]$. -/
theorem ext_eval {u v : H1Unit} (h : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, eval u ρ = eval v ρ) : u = v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext ρ; simpa only [repCLM_def, eval_coe_Icc] using h ρ.1 ρ.2

/-- Any function $w$ continuous on $[0, 1]$ and equal a.e. on $(0, 1)$ to `TauCeti.W1p.value u`
coincides with `H1Unit.eval u` throughout $[0, 1]$. -/
theorem eval_eq_of_value_ae_eq {u : H1Unit} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (hae : TauCeti.W1p.value u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] w)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : eval u ρ = w ρ := by
  let wMap : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ w t, hw.domRestrict⟩
  have hrep : repCLM u = wMap := by
    rw [repCLM_def, TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one u wMap]
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)]; exact ht
  have heval : repCLM u ⟨ρ, hρ⟩ = w ρ := congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨ρ, hρ⟩) hrep
  simpa only [eval_def, Set.projIcc_of_mem zero_le_one hρ] using heval

/-- Fundamental theorem of calculus on $[0, 1]$ for $u \in H^1(\mathbb{I})$. -/
theorem integral_deriv_eq_eval_sub (u : H1Unit) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in a..b, deriv u r = eval u b - eval u a := by
  simpa only [deriv_def, eval_def, repCLM_def, Set.projIcc_of_mem zero_le_one ha,
    Set.projIcc_of_mem zero_le_one hb] using
    TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u ⟨a, ha⟩ ⟨b, hb⟩

/-- Almost everywhere on $(0, 1)$, `H1Unit.eval u` has classical derivative `H1Unit.deriv u r`. -/
theorem ae_hasDerivAt_eval (u : H1Unit) :
    ∀ᵐ r, r ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (eval u) (deriv u r) r := by
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u] with r hr hmem
  exact hr (Set.uIoc_of_le (zero_le_one' ℝ) ▸ Set.Ioo_subset_Ioc_self hmem)

/-- `H1Unit.eval u` belongs to $L^2((0, 1))$. -/
theorem memLp_eval (u : H1Unit) :
    MeasureTheory.MemLp (eval u) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (Lp.memLp (TauCeti.W1p.value u)).ae_eq (value_ae_eq_eval u)

/-- `H1Unit.deriv u` belongs to $L^2((0, 1))$. -/
theorem memLp_deriv (u : H1Unit) :
    MeasureTheory.MemLp (deriv u) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  Lp.memLp (deriv u)

/-- Interval integrability of `H1Unit.eval u` on $a..b$ for all $a, b \in \mathbb{R}$. -/
theorem intervalIntegrable_eval (u : H1Unit) (a b : ℝ) :
    IntervalIntegrable (eval u) MeasureTheory.volume a b :=
  (continuous_eval u).intervalIntegrable a b

/-- Integrability of `H1Unit.deriv u` on $(0, 1)$. -/
theorem integrableOn_deriv (u : H1Unit) :
    MeasureTheory.IntegrableOn (deriv u) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
  (memLp_deriv u).integrable one_le_two

end H1Unit

/-- Any function integrable on $(0, 1)$ is interval integrable on $a..b$ for $a, b \in [0, 1]$. -/
theorem intervalIntegrable_of_integrableOn_unitIoo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact hf.mono_set (Set.Ioo_subset_Ioo ha.1 hb.2)
  · rw [IntervalIntegrable.symm_iff, intervalIntegrable_iff_integrableOn_Ioo_of_le hba]
    exact hf.mono_set (Set.Ioo_subset_Ioo hb.1 ha.2)

/-- The pointwise product of two $L^2((0, 1))$ functions is interval integrable on $a..b$ for all
$a, b \in [0, 1]$. -/
theorem intervalIntegrable_mul_of_memLp_two {f g : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ f ρ * g ρ) MeasureTheory.volume a b :=
  intervalIntegrable_of_integrableOn_unitIoo (hf.integrable_mul hg) ha hb

namespace H1Unit

/-- Interval integrability of `H1Unit.deriv u` on $a..b$ for $a, b \in [0, 1]$. -/
theorem intervalIntegrable_deriv (u : H1Unit) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (deriv u) MeasureTheory.volume a b :=
  intervalIntegrable_of_integrableOn_unitIoo (integrableOn_deriv u) ha hb

/-- Interval integrability of `H1Unit.eval u * H1Unit.deriv v` on $a..b$ for $a, b \in [0, 1]$. -/
theorem intervalIntegrable_eval_mul_deriv (u v : H1Unit) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ eval u ρ * deriv v ρ) MeasureTheory.volume a b :=
  intervalIntegrable_mul_of_memLp_two (memLp_eval u) (memLp_deriv v) ha hb

/-- Interval integrability of `H1Unit.deriv u * H1Unit.eval v` on $a..b$ for $a, b \in [0, 1]$. -/
theorem intervalIntegrable_deriv_mul_eval (u v : H1Unit) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ deriv u ρ * eval v ρ) MeasureTheory.volume a b :=
  intervalIntegrable_mul_of_memLp_two (memLp_deriv u) (memLp_eval v) ha hb

/-- Interval integrability of `H1Unit.deriv u * H1Unit.deriv v` on $a..b$ for $a, b \in [0, 1]$. -/
theorem intervalIntegrable_deriv_mul_deriv (u v : H1Unit) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ deriv u ρ * deriv v ρ) MeasureTheory.volume a b :=
  intervalIntegrable_mul_of_memLp_two (memLp_deriv u) (memLp_deriv v) ha hb

/-- Integration by parts on $[0, 1]$ for $u, v \in H^1(\mathbb{I})$. -/
theorem integral_eval_mul_deriv_eq_sub (u v : H1Unit) :
    ∫ ρ in (0 : ℝ)..1, eval u ρ * deriv v ρ =
      eval u 1 * eval v 1 - eval u 0 * eval v 0 -
        ∫ ρ in (0 : ℝ)..1, deriv u ρ * eval v ρ := by
  have h := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u v
  simpa only [eval_def, repCLM_def, deriv_def, TauCeti.W1p.intervalTraceL_apply,
    Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one),
    Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one)] using h

private theorem exists_ofLipschitzOn {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (0 : ℝ) 1)) :
    ∃ u : H1Unit,
      TauCeti.W1p.value u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        _root_.deriv f := by
  let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have hf_open : LipschitzOnWith K f (Set.Ioo (0 : ℝ) 1) := hf.mono Set.Ioo_subset_Icc_self
  have hf_loc : LocallyLipschitzOn (Ω : Set ℝ) f :=
    fun _ _ ↦ ⟨K, Set.Ioo (0 : ℝ) 1, self_mem_nhdsWithin, hf_open⟩
  have hw : TauCeti.HasWeakFDerivOn MeasureTheory.volume Ω f (fderiv ℝ f) :=
    hf_loc.hasWeakFDerivOn_fderiv
  have hmeas_f : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Ω : Set ℝ)) :=
    (hf.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet
  have hmem_f : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Ω : Set ℝ)) := by
    refine MemLp.of_bound hmeas_f (‖f 0‖ + K) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    have hdist : dist (f x) (f 0) ≤ K * dist x 0 :=
      hf.dist_le_mul x (Set.Ioo_subset_Icc_self hx) 0 (Set.left_mem_Icc.mpr zero_le_one)
    have hx1 : dist x 0 ≤ 1 := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2.le
    calc ‖f x‖ ≤ ‖f 0‖ + dist (f x) (f 0) := by rw [dist_eq_norm]; exact norm_le_insert' _ _
      _ ≤ ‖f 0‖ + K * dist x 0 := by linarith
      _ ≤ ‖f 0‖ + K * 1 := by gcongr
      _ = ‖f 0‖ + K := by ring
  have hline : MeasureTheory.MemLp (fun x ↦ lineDeriv ℝ f x 1) 2
      (MeasureTheory.volume.restrict (Ω : Set ℝ)) :=
    (hf_open.memLp_lineDeriv isOpen_Ioo 1).mono_exponent le_top
  let smulId : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hsmul_mem : MeasureTheory.MemLp (fun x ↦ smulId (lineDeriv ℝ f x 1)) 2
      (MeasureTheory.volume.restrict (Ω : Set ℝ)) :=
    smulId.lipschitzWith.comp_memLp smulId.map_zero hline
  have hfderiv_ae :
      (fun x ↦ smulId (lineDeriv ℝ f x 1)) =ᵐ[MeasureTheory.volume.restrict (Ω : Set ℝ)]
        fderiv ℝ f := by
    change ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      smulId (lineDeriv ℝ f x 1) = fderiv ℝ f x
    rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
    filter_upwards [hf_loc.ae_differentiableAt_of_mem isOpen_Ioo] with x hx hxΩ
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change y * lineDeriv ℝ f x 1 = fderiv ℝ f x y
    rw [(hx hxΩ).lineDeriv_eq_fderiv]
    simpa only [smul_eq_mul, mul_one] using ((fderiv ℝ f x).map_smul y (1 : ℝ)).symm
  obtain ⟨u, hval, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_f
      (hsmul_mem.ae_eq hfderiv_ae) hw
  refine ⟨u, hval, hgrad.trans (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hdual := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := (1 : ℝ))
    (y := fderiv ℝ f x)
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul, fderiv_apply_one_eq_deriv]
    using hdual

/-- Lift a function $f : \mathbb{R} \to \mathbb{R}$ that is Lipschitz on $[0, 1]$ to
$H^1(\mathbb{I})$. -/
noncomputable def ofLipschitzOn {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (0 : ℝ) 1)) : H1Unit :=
  (exists_ofLipschitzOn hf).choose

@[simp, grind =]
theorem eval_ofLipschitzOn {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (0 : ℝ) 1)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    eval (ofLipschitzOn hf) ρ = f ρ :=
  eval_eq_of_value_ae_eq hf.continuousOn (exists_ofLipschitzOn hf).choose_spec.1 hρ

/-- Almost everywhere on $(0, 1)$, `H1Unit.deriv (H1Unit.ofLipschitzOn hf)` equals `deriv f`. -/
theorem deriv_ofLipschitzOn_ae {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (0 : ℝ) 1)) :
    ⇑(deriv (ofLipschitzOn hf)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      _root_.deriv f :=
  (exists_ofLipschitzOn hf).choose_spec.2

/-- If $f$ is Lipschitz on $[0, 1]$ with a.e. classical derivative $f'$ on $(0, 1)$, then
`H1Unit.deriv (H1Unit.ofLipschitzOn hf)` agrees a.e. on $(0, 1)$ with $f'$. -/
theorem deriv_ofLipschitzOn_ae_eq {K : ℝ≥0} {f f' : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (0 : ℝ) 1))
    (hf' : ∀ᵐ ρ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), HasDerivAt f (f' ρ) ρ) :
    ⇑(deriv (ofLipschitzOn hf)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f' := by
  filter_upwards [deriv_ofLipschitzOn_ae hf, hf'] with ρ h1 h2
  exact h1.trans h2.deriv

end H1Unit

/-! ### 2. Periodic Sobolev Spaces $H_p^1(\mathbb{I})$ and $[H_p^1(\mathbb{I})]^2$ -/

/-- The closed submodule $H_p^1(\mathbb{I}) \le H^1(\mathbb{I})$ of classes with equal endpoint
traces at $0$ and $1$. -/
noncomputable def periodicH1Submodule : Submodule ℝ H1Unit where
  carrier := {u : H1Unit |
    (TauCeti.W1p.intervalTraceL zero_lt_one u).1 = (TauCeti.W1p.intervalTraceL zero_lt_one u).2}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, map_add, Prod.fst_add, Prod.snd_add] at *; rw [hu, hv]
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    rw [hu]

/-- Trace-equality characterization of membership in `periodicH1Submodule`. -/
theorem mem_periodicH1Submodule_iff_trace (u : H1Unit) :
    u ∈ periodicH1Submodule ↔
      (TauCeti.W1p.intervalTraceL zero_lt_one u).1 =
        (TauCeti.W1p.intervalTraceL zero_lt_one u).2 := by rfl

@[simp, grind =]
theorem mem_periodicH1Submodule_iff (u : H1Unit) :
    u ∈ periodicH1Submodule ↔ H1Unit.eval u 0 = H1Unit.eval u 1 := by
  rw [mem_periodicH1Submodule_iff_trace, TauCeti.W1p.intervalTraceL_apply]
  simp only [H1Unit.eval_def, H1Unit.repCLM_def,
    Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one),
    Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one)]

/-- Closedness of $H_p^1(\mathbb{I})$ in $H^1(\mathbb{I})$. -/
theorem isClosed_periodicH1Submodule : IsClosed (periodicH1Submodule : Set H1Unit) :=
  isClosed_eq (continuous_fst.comp (TauCeti.W1p.intervalTraceL zero_lt_one).continuous)
    (continuous_snd.comp (TauCeti.W1p.intervalTraceL zero_lt_one).continuous)

/-- The periodic Sobolev space $H_p^1(\mathbb{I}) = \{u \in H^1(\mathbb{I}) \mid u(0) = u(1)\}$. -/
abbrev PeriodicH1 : Type := ↥periodicH1Submodule

/-- Complete Hilbert-space instance on `PeriodicH1`. -/
instance instCompleteSpacePeriodicH1 : CompleteSpace PeriodicH1 :=
  isClosed_periodicH1Submodule.completeSpace_coe

/-- The planar vector-valued periodic Sobolev space $[H_p^1(\mathbb{I})]^2$. -/
abbrev PeriodicH1Vec : Type := Fin 2 → PeriodicH1

namespace PeriodicH1

/-- Pointwise evaluation of $u \in H_p^1(\mathbb{I})$ via its continuous representative. -/
noncomputable def eval (u : PeriodicH1) (ρ : ℝ) : ℝ := H1Unit.eval u.1 ρ

/-- Definitional expansion of `PeriodicH1.eval`. -/
theorem eval_def (u : PeriodicH1) (ρ : ℝ) : eval u ρ = H1Unit.eval u.1 ρ := by rfl

/-- Pointwise representative of the weak derivative $\partial_\rho u$ of $u \in H_p^1(\mathbb{I})$.
-/
noncomputable def deriv (u : PeriodicH1) : ℝ → ℝ := fun ρ ↦ H1Unit.deriv u.1 ρ

/-- Definitional expansion of `PeriodicH1.deriv`. -/
theorem deriv_def (u : PeriodicH1) : deriv u = fun ρ ↦ H1Unit.deriv u.1 ρ := by rfl

/-- Pointwise unfolding of `PeriodicH1.deriv`. -/
theorem deriv_apply (u : PeriodicH1) (ρ : ℝ) : deriv u ρ = H1Unit.deriv u.1 ρ := by rfl

/-- Constant function $c \in \mathbb{R}$ in $H_p^1(\mathbb{I})$. -/
noncomputable def const (c : ℝ) : PeriodicH1 := ⟨H1Unit.const c, by simp⟩

/-- Definitional expansion of `PeriodicH1.const`. -/
theorem const_def (c : ℝ) : const c = ⟨H1Unit.const c, by simp⟩ := by rfl

@[simp, grind =]
theorem coe_const (c : ℝ) : (const c).1 = H1Unit.const c := by rfl

@[simp, grind =]
theorem eval_const (c ρ : ℝ) : eval (const c) ρ = c := by simp [eval_def]

@[simp, grind =]
theorem eval_add (u v : PeriodicH1) (ρ : ℝ) : eval (u + v) ρ = eval u ρ + eval v ρ :=
  H1Unit.eval_add u.1 v.1 ρ

@[simp, grind =]
theorem eval_smul (c : ℝ) (u : PeriodicH1) (ρ : ℝ) : eval (c • u) ρ = c * eval u ρ :=
  H1Unit.eval_smul c u.1 ρ

@[simp, grind =]
theorem eval_sub (u v : PeriodicH1) (ρ : ℝ) : eval (u - v) ρ = eval u ρ - eval v ρ :=
  H1Unit.eval_sub u.1 v.1 ρ

@[simp, grind =]
theorem eval_neg (u : PeriodicH1) (ρ : ℝ) : eval (-u) ρ = -eval u ρ := H1Unit.eval_neg u.1 ρ

@[simp, grind =]
theorem eval_zero (ρ : ℝ) : eval 0 ρ = 0 := H1Unit.eval_zero ρ

/-- Pointwise evaluation commutes with finite sums in $H_p^1(\mathbb{I})$. -/
theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → PeriodicH1) (ρ : ℝ) :
    eval (∑ i ∈ s, f i) ρ = ∑ i ∈ s, eval (f i) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, eval_add, ih, Finset.sum_insert hi]

/-- Continuity of `PeriodicH1.eval u` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_eval (u : PeriodicH1) : Continuous (eval u) := H1Unit.continuous_eval u.1

/-- Extensionality of $H_p^1(\mathbb{I})$ by pointwise evaluation on $[0, 1]$. -/
theorem ext_eval {u v : PeriodicH1} (h : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, eval u ρ = eval v ρ) : u = v :=
  Subtype.ext (H1Unit.ext_eval h)

/-- Periodic boundary condition $u(0) = u(1)$ for $u \in H_p^1(\mathbb{I})$. -/
theorem eval_zero_eq_eval_one (u : PeriodicH1) : eval u 0 = eval u 1 :=
  (mem_periodicH1Submodule_iff u.1).mp u.2

/-- Almost-everywhere additivity of `PeriodicH1.deriv` on $(0, 1)$. -/
theorem deriv_add_ae (u v : PeriodicH1) :
    deriv (u + v) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ deriv u ρ + deriv v ρ := H1Unit.deriv_add_ae u.1 v.1

/-- Almost-everywhere scalar homogeneity of `PeriodicH1.deriv` on $(0, 1)$. -/
theorem deriv_smul_ae (c : ℝ) (u : PeriodicH1) :
    deriv (c • u) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ c * deriv u ρ := H1Unit.deriv_smul_ae c u.1

/-- Almost-everywhere subtraction rule for `PeriodicH1.deriv` on $(0, 1)$. -/
theorem deriv_sub_ae (u v : PeriodicH1) :
    deriv (u - v) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ deriv u ρ - deriv v ρ := H1Unit.deriv_sub_ae u.1 v.1

/-- Almost-everywhere negation rule for `PeriodicH1.deriv` on $(0, 1)$. -/
theorem deriv_neg_ae (u : PeriodicH1) :
    deriv (-u) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ -deriv u ρ := H1Unit.deriv_neg_ae u.1

/-- The weak derivative of `0 : PeriodicH1` vanishes almost everywhere on $(0, 1)$. -/
theorem deriv_zero_ae :
    deriv 0 =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ 0 :=
  H1Unit.deriv_zero_ae

/-- The weak derivative of `PeriodicH1.const c` vanishes almost everywhere on $(0, 1)$. -/
theorem deriv_const_ae (c : ℝ) :
    deriv (const c) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ 0 :=
  H1Unit.deriv_const_ae c

/-- Fundamental theorem of calculus on $[0, 1]$ for $u \in H_p^1(\mathbb{I})$. -/
theorem integral_deriv_eq_eval_sub (u : PeriodicH1) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in a..b, deriv u r = eval u b - eval u a :=
  H1Unit.integral_deriv_eq_eval_sub u.1 ha hb

/-- Every $u \in H_p^1(\mathbb{I})$ has zero-mean weak derivative over $[0, 1]$. -/
@[simp, grind =]
theorem integral_deriv_eq_zero (u : PeriodicH1) : ∫ ρ in (0 : ℝ)..1, deriv u ρ = 0 := by
  rw [integral_deriv_eq_eval_sub u (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one), eval_zero_eq_eval_one u, sub_self]

/-- `PeriodicH1.eval u` belongs to $L^2((0, 1))$. -/
theorem memLp_eval (u : PeriodicH1) :
    MeasureTheory.MemLp (eval u) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  H1Unit.memLp_eval u.1

/-- `PeriodicH1.deriv u` belongs to $L^2((0, 1))$. -/
theorem memLp_deriv (u : PeriodicH1) :
    MeasureTheory.MemLp (deriv u) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  H1Unit.memLp_deriv u.1

/-- Interval integrability of `PeriodicH1.deriv u` on $a..b$ for $a, b \in [0, 1]$. -/
theorem intervalIntegrable_deriv (u : PeriodicH1) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (deriv u) MeasureTheory.volume a b :=
  H1Unit.intervalIntegrable_deriv u.1 ha hb

/-- Interval integrability of `PeriodicH1.eval u * PeriodicH1.deriv v` on $a..b$ for
$a, b \in [0, 1]$. -/
theorem intervalIntegrable_eval_mul_deriv (u v : PeriodicH1) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ eval u ρ * deriv v ρ) MeasureTheory.volume a b :=
  H1Unit.intervalIntegrable_eval_mul_deriv u.1 v.1 ha hb

/-- Interval integrability of `PeriodicH1.deriv u * PeriodicH1.eval v` on $a..b$ for
$a, b \in [0, 1]$. -/
theorem intervalIntegrable_deriv_mul_eval (u v : PeriodicH1) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ deriv u ρ * eval v ρ) MeasureTheory.volume a b :=
  H1Unit.intervalIntegrable_deriv_mul_eval u.1 v.1 ha hb

/-- Interval integrability of `PeriodicH1.deriv u * PeriodicH1.deriv v` on $a..b$ for
$a, b \in [0, 1]$. -/
theorem intervalIntegrable_deriv_mul_deriv (u v : PeriodicH1) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ deriv u ρ * deriv v ρ) MeasureTheory.volume a b :=
  H1Unit.intervalIntegrable_deriv_mul_deriv u.1 v.1 ha hb

/-- **Periodic integration by parts** on $H_p^1(\mathbb{I})$. -/
theorem integral_eval_mul_deriv_eq_neg (u v : PeriodicH1) :
    ∫ ρ in (0 : ℝ)..1, eval u ρ * deriv v ρ =
      -∫ ρ in (0 : ℝ)..1, deriv u ρ * eval v ρ := by
  have h := H1Unit.integral_eval_mul_deriv_eq_sub u.1 v.1
  change ∫ ρ in (0 : ℝ)..1, eval u ρ * deriv v ρ =
    eval u 1 * eval v 1 - eval u 0 * eval v 0 - ∫ ρ in (0 : ℝ)..1, deriv u ρ * eval v ρ at h
  rw [h, eval_zero_eq_eval_one u, eval_zero_eq_eval_one v, sub_self, zero_sub]

private theorem exists_ofContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ u : H1Unit,
      TauCeti.W1p.value u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        _root_.deriv f := by
  obtain ⟨u, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := MeasureTheory.volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
    isOpen_univ hf.contDiffOn isCompact_Icc Set.Ioo_subset_Icc_self (Set.subset_univ _)
  refine ⟨u, hval, hgrad.trans (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hdiff : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have hdual := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := (1 : ℝ))
    (y := fderiv ℝ f x)
  rw [hdiff.hasFDerivAt.hasGradientAt.gradient]
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul, fderiv_apply_one_eq_deriv]
    using hdual

/-- Lift a $C^1$ function $f : \mathbb{R} \to \mathbb{R}$ satisfying $f(0) = f(1)$ to
$H_p^1(\mathbb{I})$. -/
noncomputable def ofContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : f 0 = f 1) : PeriodicH1 :=
  ⟨(exists_ofContDiff hf).choose, by
    rw [mem_periodicH1Submodule_iff,
      H1Unit.eval_eq_of_value_ae_eq hf.continuous.continuousOn
        (exists_ofContDiff hf).choose_spec.1 (Set.left_mem_Icc.mpr zero_le_one),
      H1Unit.eval_eq_of_value_ae_eq hf.continuous.continuousOn
        (exists_ofContDiff hf).choose_spec.1 (Set.right_mem_Icc.mpr zero_le_one), hper]⟩

@[simp, grind =]
theorem eval_ofContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : f 0 = f 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : eval (ofContDiff hf hper) ρ = f ρ :=
  H1Unit.eval_eq_of_value_ae_eq hf.continuous.continuousOn (exists_ofContDiff hf).choose_spec.1 hρ

/-- Almost everywhere on $(0, 1)$, `PeriodicH1.deriv (PeriodicH1.ofContDiff hf hper)` equals
`deriv f`. -/
theorem deriv_ofContDiff_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : f 0 = f 1) :
    deriv (ofContDiff hf hper) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      _root_.deriv f :=
  (exists_ofContDiff hf).choose_spec.2

end PeriodicH1

namespace PeriodicH1Vec

/-- Pointwise Euclidean evaluation $\boldsymbol{X}(\rho) \in \mathbb{R}^2$ of
$\boldsymbol{X} \in [H_p^1(\mathbb{I})]^2$. -/
noncomputable def eval (X : PeriodicH1Vec) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[PeriodicH1.eval (X 0) ρ, PeriodicH1.eval (X 1) ρ]

/-- Definitional expansion of `PeriodicH1Vec.eval`. -/
theorem eval_def (X : PeriodicH1Vec) (ρ : ℝ) :
    eval X ρ = !₂[PeriodicH1.eval (X 0) ρ, PeriodicH1.eval (X 1) ρ] := by rfl

@[simp, grind =]
theorem eval_apply (X : PeriodicH1Vec) (ρ : ℝ) (i : Fin 2) :
    eval X ρ i = PeriodicH1.eval (X i) ρ := by fin_cases i <;> rfl

/-- Pointwise Euclidean weak derivative $\partial_\rho \boldsymbol{X}(\rho) \in \mathbb{R}^2$ of
$\boldsymbol{X} \in [H_p^1(\mathbb{I})]^2$. -/
noncomputable def deriv (X : PeriodicH1Vec) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[PeriodicH1.deriv (X 0) ρ, PeriodicH1.deriv (X 1) ρ]

/-- Definitional expansion of `PeriodicH1Vec.deriv`. -/
theorem deriv_def (X : PeriodicH1Vec) (ρ : ℝ) :
    deriv X ρ = !₂[PeriodicH1.deriv (X 0) ρ, PeriodicH1.deriv (X 1) ρ] := by rfl

@[simp, grind =]
theorem deriv_apply (X : PeriodicH1Vec) (ρ : ℝ) (i : Fin 2) :
    deriv X ρ i = PeriodicH1.deriv (X i) ρ := by fin_cases i <;> rfl

/-- Constant planar vector in $[H_p^1(\mathbb{I})]^2$. -/
noncomputable def const (v : EuclideanSpace ℝ (Fin 2)) : PeriodicH1Vec :=
  fun i ↦ PeriodicH1.const (v i)

/-- Definitional expansion of `PeriodicH1Vec.const`. -/
theorem const_def (v : EuclideanSpace ℝ (Fin 2)) :
    const v = fun i ↦ PeriodicH1.const (v i) := by rfl

@[simp, grind =]
theorem eval_const (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : eval (const v) ρ = v := by
  ext i; fin_cases i <;> simp [const_def]

@[simp, grind =]
theorem eval_add (X Y : PeriodicH1Vec) (ρ : ℝ) : eval (X + Y) ρ = eval X ρ + eval Y ρ := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem eval_smul (c : ℝ) (X : PeriodicH1Vec) (ρ : ℝ) : eval (c • X) ρ = c • eval X ρ := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem eval_sub (X Y : PeriodicH1Vec) (ρ : ℝ) : eval (X - Y) ρ = eval X ρ - eval Y ρ := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem eval_neg (X : PeriodicH1Vec) (ρ : ℝ) : eval (-X) ρ = -eval X ρ := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem eval_zero (ρ : ℝ) : eval 0 ρ = 0 := by ext i; fin_cases i <;> simp

/-- Continuity of `PeriodicH1Vec.eval X` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_eval (X : PeriodicH1Vec) : Continuous (eval X) := by
  have heq : eval X = fun ρ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ PeriodicH1.eval (X i) ρ) := by
    funext ρ; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ PeriodicH1.continuous_eval (X i))

/-- Extensionality of $[H_p^1(\mathbb{I})]^2$ by Euclidean evaluation on $[0, 1]$. -/
theorem ext_eval {X Y : PeriodicH1Vec}
    (h : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, eval X ρ = eval Y ρ) : X = Y := by
  funext i
  exact PeriodicH1.ext_eval fun ρ hρ ↦ by
    simpa only [eval_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (h ρ hρ)

/-- Closed-curve periodicity $\boldsymbol{X}(0) = \boldsymbol{X}(1)$. -/
theorem eval_zero_eq_eval_one (X : PeriodicH1Vec) : eval X 0 = eval X 1 := by
  ext i; simp [PeriodicH1.eval_zero_eq_eval_one]

/-- Almost-everywhere additivity of `PeriodicH1Vec.deriv` on $(0, 1)$. -/
theorem deriv_add_ae (X Y : PeriodicH1Vec) :
    deriv (X + Y) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ deriv X ρ + deriv Y ρ := by
  filter_upwards [PeriodicH1.deriv_add_ae (X 0) (Y 0),
    PeriodicH1.deriv_add_ae (X 1) (Y 1)] with ρ h0 h1
  ext i; fin_cases i <;> assumption

/-- Almost-everywhere scalar homogeneity of `PeriodicH1Vec.deriv` on $(0, 1)$. -/
theorem deriv_smul_ae (c : ℝ) (X : PeriodicH1Vec) :
    deriv (c • X) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ c • deriv X ρ := by
  filter_upwards [PeriodicH1.deriv_smul_ae c (X 0),
    PeriodicH1.deriv_smul_ae c (X 1)] with ρ h0 h1
  ext i; fin_cases i <;> assumption

/-- Almost-everywhere subtraction rule for `PeriodicH1Vec.deriv` on $(0, 1)$. -/
theorem deriv_sub_ae (X Y : PeriodicH1Vec) :
    deriv (X - Y) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ deriv X ρ - deriv Y ρ := by
  filter_upwards [PeriodicH1.deriv_sub_ae (X 0) (Y 0),
    PeriodicH1.deriv_sub_ae (X 1) (Y 1)] with ρ h0 h1
  ext i; fin_cases i <;> assumption

/-- Almost-everywhere negation rule for `PeriodicH1Vec.deriv` on $(0, 1)$. -/
theorem deriv_neg_ae (X : PeriodicH1Vec) :
    deriv (-X) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ρ ↦ -deriv X ρ := by
  filter_upwards [PeriodicH1.deriv_neg_ae (X 0), PeriodicH1.deriv_neg_ae (X 1)] with ρ h0 h1
  ext i; fin_cases i <;> assumption

/-- The weak derivative of `0 : PeriodicH1Vec` vanishes almost everywhere on $(0, 1)$. -/
theorem deriv_zero_ae :
    deriv 0 =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ 0 := by
  filter_upwards [PeriodicH1.deriv_zero_ae, PeriodicH1.deriv_zero_ae] with ρ h0 h1
  ext i; fin_cases i <;> assumption

/-- The weak derivative of `PeriodicH1Vec.const v` vanishes almost everywhere on $(0, 1)$. -/
theorem deriv_const_ae (v : EuclideanSpace ℝ (Fin 2)) :
    deriv (const v) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ 0 := by
  filter_upwards [PeriodicH1.deriv_const_ae (v 0), PeriodicH1.deriv_const_ae (v 1)] with ρ h0 h1
  ext i; fin_cases i <;> assumption

/-- Interval integrability of `PeriodicH1Vec.deriv X` on $a..b$ for $a, b \in [0, 1]$. -/
theorem intervalIntegrable_deriv (X : PeriodicH1Vec) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (deriv X) MeasureTheory.volume a b := by
  have heq : deriv X = fun ρ ↦ PeriodicH1.deriv (X 0) ρ • !₂[(1 : ℝ), 0] +
      PeriodicH1.deriv (X 1) ρ • !₂[0, (1 : ℝ)] := by
    funext ρ; ext i; fin_cases i <;> simp
  have h0 := PeriodicH1.intervalIntegrable_deriv (X 0) ha hb
  have h1 := PeriodicH1.intervalIntegrable_deriv (X 1) ha hb
  rw [heq]
  exact IntervalIntegrable.add ⟨h0.1.smul_const _, h0.2.smul_const _⟩
    ⟨h1.1.smul_const _, h1.2.smul_const _⟩

/-- Fundamental theorem of calculus on $[0, 1]$ for $\boldsymbol{X} \in [H_p^1(\mathbb{I})]^2$. -/
theorem integral_deriv_eq_eval_sub (X : PeriodicH1Vec) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in a..b, deriv X r = eval X b - eval X a := by
  have heq : deriv X = fun ρ ↦ PeriodicH1.deriv (X 0) ρ • !₂[(1 : ℝ), 0] +
      PeriodicH1.deriv (X 1) ρ • !₂[0, (1 : ℝ)] := by
    funext ρ; ext i; fin_cases i <;> simp
  have h0 := PeriodicH1.intervalIntegrable_deriv (X 0) ha hb
  have h1 := PeriodicH1.intervalIntegrable_deriv (X 1) ha hb
  rw [heq,
    intervalIntegral.integral_add ⟨h0.1.smul_const _, h0.2.smul_const _⟩
      ⟨h1.1.smul_const _, h1.2.smul_const _⟩,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    PeriodicH1.integral_deriv_eq_eval_sub (X 0) ha hb,
    PeriodicH1.integral_deriv_eq_eval_sub (X 1) ha hb]
  ext i; fin_cases i <;> simp

/-- Every closed curve $\boldsymbol{X} \in [H_p^1(\mathbb{I})]^2$ has zero-mean weak derivative on
$[0, 1]$. -/
@[simp, grind =]
theorem integral_deriv_eq_zero (X : PeriodicH1Vec) : ∫ ρ in (0 : ℝ)..1, deriv X ρ = 0 := by
  rw [integral_deriv_eq_eval_sub X (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one), eval_zero_eq_eval_one X, sub_self]

/-- Interval integrability of `⟪PeriodicH1Vec.eval X ρ, PeriodicH1Vec.deriv Y ρ⟫_ℝ` on $a..b$ for
$a, b \in [0, 1]$. -/
theorem intervalIntegrable_inner_eval_deriv (X Y : PeriodicH1Vec) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ ⟪eval X ρ, deriv Y ρ⟫_ℝ) MeasureTheory.volume a b := by
  have heq : (fun ρ ↦ ⟪eval X ρ, deriv Y ρ⟫_ℝ) =
      fun ρ ↦ PeriodicH1.eval (X 0) ρ * PeriodicH1.deriv (Y 0) ρ +
        PeriodicH1.eval (X 1) ρ * PeriodicH1.deriv (Y 1) ρ := by
    funext ρ; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [heq]
  exact (PeriodicH1.intervalIntegrable_eval_mul_deriv (X 0) (Y 0) ha hb).add
    (PeriodicH1.intervalIntegrable_eval_mul_deriv (X 1) (Y 1) ha hb)

/-- Interval integrability of `⟪PeriodicH1Vec.deriv X ρ, PeriodicH1Vec.eval Y ρ⟫_ℝ` on $a..b$ for
$a, b \in [0, 1]$. -/
theorem intervalIntegrable_inner_deriv_eval (X Y : PeriodicH1Vec) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ ⟪deriv X ρ, eval Y ρ⟫_ℝ) MeasureTheory.volume a b := by
  have heq : (fun ρ ↦ ⟪deriv X ρ, eval Y ρ⟫_ℝ) =
      fun ρ ↦ PeriodicH1.deriv (X 0) ρ * PeriodicH1.eval (Y 0) ρ +
        PeriodicH1.deriv (X 1) ρ * PeriodicH1.eval (Y 1) ρ := by
    funext ρ; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [heq]
  exact (PeriodicH1.intervalIntegrable_deriv_mul_eval (X 0) (Y 0) ha hb).add
    (PeriodicH1.intervalIntegrable_deriv_mul_eval (X 1) (Y 1) ha hb)

/-- Interval integrability of `⟪PeriodicH1Vec.deriv X ρ, PeriodicH1Vec.deriv Y ρ⟫_ℝ` on $a..b$ for
$a, b \in [0, 1]$. -/
theorem intervalIntegrable_inner_deriv_deriv (X Y : PeriodicH1Vec) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ ↦ ⟪deriv X ρ, deriv Y ρ⟫_ℝ) MeasureTheory.volume a b := by
  have heq : (fun ρ ↦ ⟪deriv X ρ, deriv Y ρ⟫_ℝ) =
      fun ρ ↦ PeriodicH1.deriv (X 0) ρ * PeriodicH1.deriv (Y 0) ρ +
        PeriodicH1.deriv (X 1) ρ * PeriodicH1.deriv (Y 1) ρ := by
    funext ρ; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [heq]
  exact (PeriodicH1.intervalIntegrable_deriv_mul_deriv (X 0) (Y 0) ha hb).add
    (PeriodicH1.intervalIntegrable_deriv_mul_deriv (X 1) (Y 1) ha hb)

/-- **Planar vector periodic integration by parts** on $[H_p^1(\mathbb{I})]^2$. -/
theorem integral_inner_eval_deriv_eq_neg (X Y : PeriodicH1Vec) :
    ∫ ρ in (0 : ℝ)..1, ⟪eval X ρ, deriv Y ρ⟫_ℝ =
      -∫ ρ in (0 : ℝ)..1, ⟪deriv X ρ, eval Y ρ⟫_ℝ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have hL : (fun ρ ↦ ⟪eval X ρ, deriv Y ρ⟫_ℝ) =
      fun ρ ↦ PeriodicH1.eval (X 0) ρ * PeriodicH1.deriv (Y 0) ρ +
        PeriodicH1.eval (X 1) ρ * PeriodicH1.deriv (Y 1) ρ := by
    funext ρ; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hR : (fun ρ ↦ ⟪deriv X ρ, eval Y ρ⟫_ℝ) =
      fun ρ ↦ PeriodicH1.deriv (X 0) ρ * PeriodicH1.eval (Y 0) ρ +
        PeriodicH1.deriv (X 1) ρ * PeriodicH1.eval (Y 1) ρ := by
    funext ρ; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hL, hR,
    intervalIntegral.integral_add
      (PeriodicH1.intervalIntegrable_eval_mul_deriv (X 0) (Y 0) h0 h1)
      (PeriodicH1.intervalIntegrable_eval_mul_deriv (X 1) (Y 1) h0 h1),
    intervalIntegral.integral_add
      (PeriodicH1.intervalIntegrable_deriv_mul_eval (X 0) (Y 0) h0 h1)
      (PeriodicH1.intervalIntegrable_deriv_mul_eval (X 1) (Y 1) h0 h1),
    PeriodicH1.integral_eval_mul_deriv_eq_neg (X 0) (Y 0),
    PeriodicH1.integral_eval_mul_deriv_eq_neg (X 1) (Y 1), neg_add]

/-- Lift a $C^1$ closed planar curve $\boldsymbol{X} : \mathbb{R} \to \mathbb{R}^2$ satisfying
$\boldsymbol{X}(0) = \boldsymbol{X}(1)$ to $[H_p^1(\mathbb{I})]^2$. -/
noncomputable def ofContDiff {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : ContDiff ℝ 1 X) (hper : X 0 = X 1) : PeriodicH1Vec :=
  fun i ↦ PeriodicH1.ofContDiff ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).contDiff.comp hX)
    (congrArg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) hper)

@[simp, grind =]
theorem eval_ofContDiff {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : ContDiff ℝ 1 X) (hper : X 0 = X 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    eval (ofContDiff hX hper) ρ = X ρ := by
  ext i
  rw [eval_apply, ofContDiff, PeriodicH1.eval_ofContDiff _ _ hρ]
  rfl

/-- Almost everywhere on $(0, 1)$, `PeriodicH1Vec.deriv (PeriodicH1Vec.ofContDiff hX hper)` agrees
with `deriv X`. -/
theorem deriv_ofContDiff_ae {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : ContDiff ℝ 1 X) (hper : X 0 = X 1) :
    deriv (ofContDiff hX hper) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      _root_.deriv X := by
  let proj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
  have hcomp (i : Fin 2) (ρ : ℝ) : _root_.deriv (proj i ∘ X) ρ = _root_.deriv X ρ i := by
    have hdiff : HasDerivAt X (_root_.deriv X ρ) ρ := (hX.differentiable one_ne_zero ρ).hasDerivAt
    exact ((proj i).hasFDerivAt.comp_hasDerivAt ρ hdiff).deriv
  filter_upwards [PeriodicH1.deriv_ofContDiff_ae ((proj 0).contDiff.comp hX)
      (congrArg (proj 0) hper),
    PeriodicH1.deriv_ofContDiff_ae ((proj 1).contDiff.comp hX)
      (congrArg (proj 1) hper)] with ρ hr0 hr1
  ext i; fin_cases i
  · exact hr0.trans (hcomp 0 ρ)
  · exact hr1.trans (hcomp 1 ρ)

end PeriodicH1Vec

/-! ### 3. Smooth Closed Planar Curve Benchmark -/

/-- Non-constant smooth closed planar curve benchmark via `PeriodicH1Vec.ofContDiff`:
$\boldsymbol{X}(\rho) = (\rho (1 - \rho), \rho^2 (1 - \rho)^2)^T$ defines a non-constant closed
curve in $[H_p^1(\mathbb{I})]^2$. -/
theorem exists_nonconstant_periodicH1Vec_ofContDiff :
    ∃ X : PeriodicH1Vec, PeriodicH1Vec.eval X 0 = PeriodicH1Vec.eval X 1 ∧
      PeriodicH1Vec.eval X (1 / 2 : ℝ) ≠ PeriodicH1Vec.eval X 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ρ ↦ !₂[ρ * (1 - ρ), ρ ^ 2 * (1 - ρ) ^ 2]
  have hγ : ContDiff ℝ 1 γ := by
    rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).comp_contDiff_iff, contDiff_pi]
    intro i; fin_cases i
    · change ContDiff ℝ 1 (fun x : ℝ ↦ x * (1 - x)); fun_prop
    · change ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2); fun_prop
  have hper : γ 0 = γ 1 := by ext i; fin_cases i <;> simp [γ]
  refine ⟨PeriodicH1Vec.ofContDiff hγ hper, PeriodicH1Vec.eval_zero_eq_eval_one _, ?_⟩
  rw [PeriodicH1Vec.eval_ofContDiff hγ hper (by norm_num),
    PeriodicH1Vec.eval_ofContDiff hγ hper (Set.left_mem_Icc.mpr zero_le_one)]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [γ] at h0
  norm_num at h0

end Papers.arxiv_2501_16660
