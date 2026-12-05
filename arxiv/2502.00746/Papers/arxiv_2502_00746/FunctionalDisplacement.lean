module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu and
   Nguyen Dong Yen, "The Hartman-Stampacchia Theorem and the Maximum
   Displacements of Nonvanishing Continuous Vector-Valued Functions",
   arXiv:2502.00746, https://arxiv.org/abs/2502.00746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2502_00746.Defs

import PaperLib.Topology.FixedPoint.InfiniteDimensionalBall
import Papers.arxiv_2502_00746.CompactConvex
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Functional Nonvanishing Conditions and Maximum Displacements on Normed Spaces

This module formalizes the impossibility of finite global maximum displacement for continuous
self-maps of real normed spaces whose images avoid the common kernel of finitely many continuous
linear functionals. Every continuous map `ψ : E → E` with `globalMaxDisplacement ψ < ⊤` and every
finite family `φ : Fin n → StrongDual ℝ E` must admit a point `x : E` at which `φ i (ψ x) = 0` for
all `i : Fin n`. Alongside the main theorems on finite-dimensional subspaces and general real
normed spaces, this module formalizes the symmetric sublevel-set boundedness lemma, a counterexample
on `ℓ²(ℕ, ℝ)` to the one-sided sublevel formulation, and a concrete nonlinear witness on the
infinite-dimensional Banach space `ℓ^∞(ℕ, ℝ)`.

## Main declarations

* `NormedSpace.not_exists_continuous_nonvanishing_globalMaxDisplacement_lt_top`,
  `NormedSpace.globalMaxDisplacement_eq_top_of_continuous_of_ne_zero`, and
  `NormedSpace.not_exists_continuous_subspace_globalMaxDisplacement_lt_top`: on any
  finite-dimensional real normed space `X` (or finite-dimensional subspace `L₀` of a real normed
  space `E`), every nonvanishing continuous self-map has infinite global maximum displacement.
* `NormedSpace.exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top`,
  `NormedSpace.globalMaxDisplacement_eq_top_of_exists_apply_ne_zero`, and
  `NormedSpace.not_exists_continuous_globalMaxDisplacement_lt_top_exists_ne_zero`: for any real
  normed space `E`, finite family `φ : Fin n → StrongDual ℝ E`, and continuous `ψ : E → E` with
  `globalMaxDisplacement ψ < ⊤`, there exists `x : E` with `∀ i, φ i (ψ x) = 0`; equivalently,
  bounded global displacement and pointwise nonvanishing under `φ` cannot hold simultaneously.
* `NormedSpace.isBounded_setOf_abs_apply_le`: when `z ↦ (i ↦ φ i z.1)` is injective on a
  finite-dimensional subspace `L₀ ≤ E`, the symmetric sublevel set
  `{z : L₀ | ∀ i, |φ i z.1| ≤ ρ}` is bounded for every `ρ : ℝ`.
* `NormedSpace.not_isBounded_setOf_apply_le_lp_two` and
  `NormedSpace.lp_two_one_sided_sublevel_counterexample`: on the infinite-dimensional real Hilbert
  space `lp (fun _ : ℕ ↦ ℝ) 2` with `L₀ = ℝ ∙ lp.single 2 0 1` (`finrank = 1`) and coordinate
  functional `φ₀ 0 x = x 0`, the evaluation map on `L₀` is injective while the one-sided set
  `{z : L₀ | ∀ i, φ₀ i z.1 ≤ ρ}` is unbounded for every `ρ : ℝ`.
* `NormedSpace.lp_top_two_functionals_zero_witness`: concrete nonlinear witness on the
  infinite-dimensional Banach space `lp (fun _ : ℕ ↦ ℝ) ⊤` with two linearly independent coordinate
  functionals and bounded-displacement perturbation
  `ψ x = x + sin (x 0) • e₀ + cos (x 1) • e₁` admitting `x` with `(ψ x) 0 = 0` and `(ψ x) 1 = 0`.

## Source correspondence

* `main.tex` (`arXiv:2502.00746`), Section 4.3:
  * `\label{lem_2}` (`NormedSpace.not_exists_continuous_nonvanishing_globalMaxDisplacement_lt_top`,
    `NormedSpace.globalMaxDisplacement_eq_top_of_continuous_of_ne_zero`,
    `NormedSpace.not_exists_continuous_subspace_globalMaxDisplacement_lt_top`).
  * Question 4 and `\label{prop_9}`
    (`NormedSpace.exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top`,
    `NormedSpace.globalMaxDisplacement_eq_top_of_exists_apply_ne_zero`,
    `NormedSpace.not_exists_continuous_globalMaxDisplacement_lt_top_exists_ne_zero`,
    `NormedSpace.lp_top_two_functionals_zero_witness`).
  * Claim 2 in the proof of `\label{prop_9}`, lines 639–643
    (`NormedSpace.isBounded_setOf_abs_apply_le`,
    `NormedSpace.not_isBounded_setOf_apply_le_lp_two`,
    `NormedSpace.lp_two_one_sided_sublevel_counterexample`).

## Formalization notes

* In `main.tex` (`arXiv:2502.00746`), Claim 2 in the proof of
  `\label{prop_9}` (line 639) writes the one-sided set
  `S(ρ) := {z ∈ L₀ | max_{i ∈ {1, ..., n}} φ_i(z) ≤ ρ}` without absolute values and deduces
  `[φ_i(z)]² ≤ ρ²` on line 642 (with line 646 similarly bounding `φ_i(ψ(x) - x) ≤ ‖φ_i‖ ‖ψ(x) - x‖`
  on one side only). Without absolute values, `S(ρ)` need not be bounded: on
  `E = lp (fun _ : ℕ ↦ ℝ) 2` with `n = 1`, `L₀ = ℝ ∙ lp.single 2 0 1` (`dim L₀ = 1`), and the
  coordinate functional `φ₀(x) = x₀`, the restriction of `φ₀` to `L₀` is injective yet `S(ρ)` is
  unbounded for every `ρ ∈ ℝ` (`NormedSpace.not_isBounded_setOf_apply_le_lp_two`,
  `NormedSpace.lp_two_one_sided_sublevel_counterexample`). Replacing `φ_i(z) ≤ ρ` by
  `|φ_i(z)| ≤ ρ` yields a bounded symmetric sublevel set
  (`NormedSpace.isBounded_setOf_abs_apply_le`), since `|φ_i(ψ(x) - x)| ≤ ‖φ_i‖ ‖ψ(x) - x‖`, and
  establishes `\label{prop_9}` unconditionally for all real normed spaces `E` without modifying its
  statement.
-/

@[expose] public section

namespace Papers.arxiv_2502_00746

open scoped ENNReal

namespace NormedSpace

section FiniteDimensionalSubspace

/-- On any finite-dimensional real normed space `X`, no nonvanishing continuous self-map
`ψ₀ : X → X` can have finite global maximum displacement. -/
theorem not_exists_continuous_nonvanishing_globalMaxDisplacement_lt_top
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    ¬ ∃ ψ₀ : X → X, Continuous ψ₀ ∧
      globalMaxDisplacement ψ₀ < ⊤ ∧
      ∀ x : X, ψ₀ x ≠ 0 := by
  rintro ⟨ψ₀, hcont, hdisp, hne⟩
  obtain ⟨C, hC_nonneg, hC⟩ := globalMaxDisplacement_lt_top_iff.mp hdisp
  obtain ⟨ν, hν_pos, hK_ex⟩ := exists_pos_forall_pos_exists_compact_convex_of_finiteDimensional X
  set r : ℝ := (C + 1) / ν
  have hr_pos : 0 < r := div_pos (by linarith) hν_pos
  obtain ⟨K, hK_ne, _, _, _, _, hK_est⟩ := hK_ex hr_pos
  let f : K → X := fun x ↦ ψ₀ x.1
  have hf_cont : Continuous f := hcont.comp continuous_subtype_val
  have hf_ne : ∀ x : K, f x ≠ 0 := fun x ↦ hne x.1
  have hest := hK_est f hf_cont hf_ne
  have hinf_nonneg : 0 ≤ sInf (Set.range fun x : K ↦ ‖f x‖) :=
    Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hsup_le : sSup (Set.range fun x : K ↦ ‖f x - (x : X)‖) ≤ C := by
    refine csSup_le ⟨‖f ⟨x₀, hx₀⟩ - x₀‖, ⟨x₀, hx₀⟩, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hC x.1
  have hνr : C + 1 ≤ ν * (r + sInf (Set.range fun x : K ↦ ‖f x‖)) := by
    calc
      C + 1 = ν * r := (mul_div_cancel₀ (C + 1) hν_pos.ne').symm
      _ ≤ ν * (r + sInf (Set.range fun x : K ↦ ‖f x‖)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hinf_nonneg) hν_pos.le
  linarith

/-- Every nonvanishing continuous self-map `ψ₀ : X → X` on a finite-dimensional real normed space
`X` has infinite global maximum displacement (`globalMaxDisplacement ψ₀ = ⊤`). -/
theorem globalMaxDisplacement_eq_top_of_continuous_of_ne_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {ψ₀ : X → X} (hcont : Continuous ψ₀) (hne : ∀ x : X, ψ₀ x ≠ 0) :
    globalMaxDisplacement ψ₀ = ⊤ := by
  by_contra hlt
  exact not_exists_continuous_nonvanishing_globalMaxDisplacement_lt_top X
    ⟨ψ₀, hcont, lt_top_iff_ne_top.mpr hlt, hne⟩

/-- For any finite-dimensional linear subspace `L₀` of a real normed space `E`, no nonvanishing
continuous self-map `ψ₀ : L₀ → L₀` can have finite global maximum displacement. No
infinite-dimensionality assumption on the ambient normed space `E` is needed, strictly generalizing
the infinite-dimensional setting while specializing immediately when `¬ FiniteDimensional ℝ E`. -/
theorem not_exists_continuous_subspace_globalMaxDisplacement_lt_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₀ : Submodule ℝ E) [FiniteDimensional ℝ L₀] :
    ¬ ∃ ψ₀ : L₀ → L₀, Continuous ψ₀ ∧
      globalMaxDisplacement ψ₀ < ⊤ ∧
      ∀ x : L₀, ψ₀ x ≠ 0 :=
  not_exists_continuous_nonvanishing_globalMaxDisplacement_lt_top L₀

end FiniteDimensionalSubspace

section FunctionalDisplacement

/-- For any real normed space `E`, finite family of continuous linear functionals
`φ : Fin n → StrongDual ℝ E`, and continuous self-map `ψ : E → E` with finite global maximum
displacement (`globalMaxDisplacement ψ < ⊤`), there exists `x : E` such that `φ i (ψ x) = 0` for
every `i : Fin n`. No infinite-dimensionality assumption on `E` is required, strictly generalizing
the infinite-dimensional setting while specializing immediately when `¬ FiniteDimensional ℝ E`. -/
theorem exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (φ : Fin n → StrongDual ℝ E) {ψ : E → E} (hψ : Continuous ψ)
    (hdisp : globalMaxDisplacement ψ < ⊤) :
    ∃ x : E, ∀ i : Fin n, φ i (ψ x) = 0 := by
  by_contra hnot
  push Not at hnot
  let A : E →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi φ
  let M : Submodule ℝ (Fin n → ℝ) := LinearMap.range A.toLinearMap
  obtain ⟨B₀, hB₀⟩ :=
    A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective A.toLinearMap.range_rangeRestrict
  have hAB₀ (v : M) : A (B₀ v) = v.1 :=
    congrArg Subtype.val (LinearMap.congr_fun hB₀ v)
  let B : M →L[ℝ] E := B₀.toContinuousLinearMap
  let L₀ : Submodule ℝ E := LinearMap.range B₀
  let A_M : E →L[ℝ] M := A.codRestrict M (fun y ↦ LinearMap.mem_range_self A.toLinearMap y)
  let B_L₀ : M →L[ℝ] L₀ := B.codRestrict L₀ (fun v ↦ LinearMap.mem_range_self B₀ v)
  let P : E →L[ℝ] L₀ := B_L₀.comp A_M
  have hAP (y : E) : A (P y).1 = A y := hAB₀ (A_M y)
  have hφP (y : E) (i : Fin n) : φ i (P y).1 = φ i y := congrFun (hAP y) i
  have hP_id (x : L₀) : P x.1 = x := by
    obtain ⟨v, hv⟩ := x.2
    apply Subtype.ext
    have hAM : A_M x.1 = v := by
      apply Subtype.ext
      change A x.1 = v.1
      rw [← hv, hAB₀ v]
    change B₀ (A_M x.1) = x.1
    rw [hAM, hv]
  let ψ₀ : L₀ → L₀ := fun x ↦ P (ψ x.1)
  have hψ₀_cont : Continuous ψ₀ := P.continuous.comp (hψ.comp continuous_subtype_val)
  have hψ₀_ne (x : L₀) : ψ₀ x ≠ 0 := by
    obtain ⟨i, hi⟩ := hnot x.1
    intro hzero
    apply hi
    rw [← hφP (ψ x.1) i]
    have hval : (ψ₀ x).1 = 0 := congrArg Subtype.val hzero
    change φ i (ψ₀ x).1 = 0
    rw [hval, map_zero]
  obtain ⟨C, hC_nonneg, hC⟩ := globalMaxDisplacement_lt_top_iff.mp hdisp
  have hψ₀_disp : globalMaxDisplacement ψ₀ < ⊤ := by
    refine globalMaxDisplacement_lt_top_iff.mpr ⟨‖P‖ * C,
      mul_nonneg (ContinuousLinearMap.opNorm_nonneg P) hC_nonneg, fun x ↦ ?_⟩
    have hsub : ψ₀ x - x = P (ψ x.1 - x.1) := by
      rw [map_sub, hP_id x]
    rw [hsub]
    exact (P.le_opNorm (ψ x.1 - x.1)).trans
      (mul_le_mul_of_nonneg_left (hC x.1) (ContinuousLinearMap.opNorm_nonneg P))
  exact not_exists_continuous_subspace_globalMaxDisplacement_lt_top L₀
    ⟨ψ₀, hψ₀_cont, hψ₀_disp, hψ₀_ne⟩

/-- If `ψ : E → E` is continuous on a real normed space `E` and for every `x : E` at least one
functional among `φ : Fin n → StrongDual ℝ E` is nonzero at `ψ x`, then `ψ` has infinite global
maximum displacement (`globalMaxDisplacement ψ = ⊤`). -/
theorem globalMaxDisplacement_eq_top_of_exists_apply_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (φ : Fin n → StrongDual ℝ E) {ψ : E → E} (hψ : Continuous ψ)
    (hne : ∀ x : E, ∃ i : Fin n, φ i (ψ x) ≠ 0) :
    globalMaxDisplacement ψ = ⊤ := by
  by_contra hlt
  obtain ⟨x, hx⟩ := exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top φ hψ
    (lt_top_iff_ne_top.mpr hlt)
  obtain ⟨i, hi⟩ := hne x
  exact hi (hx i)

/-- On any real normed space `E` and for any `n : ℕ`, there do not exist a continuous self-map
`ψ : E → E` and a finite family `φ : Fin n → StrongDual ℝ E` such that `ψ` has finite global
maximum displacement and for every `x : E` some `φ i (ψ x)` is nonzero. Dropping the
infinite-dimensionality assumption on `E` strictly generalizes the infinite-dimensional case while
specializing immediately when `¬ FiniteDimensional ℝ E`. -/
theorem not_exists_continuous_globalMaxDisplacement_lt_top_exists_ne_zero
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ¬ ∃ (ψ : E → E) (φ : Fin n → StrongDual ℝ E),
      Continuous ψ ∧ globalMaxDisplacement ψ < ⊤ ∧
        ∀ x : E, ∃ i : Fin n, φ i (ψ x) ≠ 0 := by
  rintro ⟨ψ, φ, hψ, hdisp, hne⟩
  obtain ⟨x, hx⟩ := exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top φ hψ hdisp
  obtain ⟨i, hi⟩ := hne x
  exact hi (hx i)

end FunctionalDisplacement

section SymmetricSublevelAndCounterexample

/-- If `L₀` is a finite-dimensional linear subspace of a real normed space `E` on which the joint
evaluation map `z ↦ (i ↦ φ i z.1)` of `φ : Fin n → StrongDual ℝ E` is injective, then for every
`ρ : ℝ` the symmetric sublevel set `{z : L₀ | ∀ i : Fin n, |φ i z.1| ≤ ρ}` is bounded. -/
theorem isBounded_setOf_abs_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (φ : Fin n → StrongDual ℝ E) (L₀ : Submodule ℝ E) [FiniteDimensional ℝ L₀]
    (hinj : Function.Injective (fun z : L₀ ↦ fun i : Fin n ↦ φ i z.1)) (ρ : ℝ) :
    Bornology.IsBounded {z : L₀ | ∀ i : Fin n, |φ i z.1| ≤ ρ} := by
  let T : L₀ →ₗ[ℝ] (Fin n → ℝ) :=
    ((ContinuousLinearMap.pi φ).toLinearMap).comp L₀.subtype
  have hT_inj : Function.Injective T := hinj
  let e : L₀ ≃L[ℝ] LinearMap.range T :=
    (LinearEquiv.ofInjective T hT_inj).toContinuousLinearEquiv
  let invCLM : LinearMap.range T →L[ℝ] L₀ := e.symm.toContinuousLinearMap
  refine isBounded_iff_forall_norm_le.mpr ⟨‖invCLM‖ * max ρ 0, fun z hz ↦ ?_⟩
  let y : LinearMap.range T := ⟨T z, LinearMap.mem_range_self T z⟩
  have hy_eq : invCLM y = z := e.symm_apply_apply z
  have hy_norm : ‖y‖ ≤ max ρ 0 := by
    change ‖T z‖ ≤ max ρ 0
    refine (pi_norm_le_iff_of_nonneg (le_max_right ρ 0)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hz i).trans (le_max_left ρ 0)
  rw [← hy_eq]
  exact (invCLM.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left hy_norm (ContinuousLinearMap.opNorm_nonneg invCLM))

private lemma not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

private lemma injective_evalCLM_span_single_zero :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let L₀ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := ℝ ∙ e₀
    let φ₀ : Fin 1 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      fun _ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    Function.Injective (fun z : L₀ ↦ fun i : Fin 1 ↦ φ₀ i z.1) := by
  intro e₀ L₀ φ₀ z₁ z₂ hz
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp z₁.2
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp z₂.2
  have h0 : φ₀ 0 z₁.1 = φ₀ 0 z₂.1 := congrFun hz 0
  have he₀ : e₀ 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 1
  have hc₁_val : φ₀ 0 z₁.1 = c₁ := by
    change z₁.1 0 = c₁
    rw [← hc₁]
    simp [he₀]
  have hc₂_val : φ₀ 0 z₂.1 = c₂ := by
    change z₂.1 0 = c₂
    rw [← hc₂]
    simp [he₀]
  have hceq : c₁ = c₂ := by linarith
  apply Subtype.ext
  rw [← hc₁, ← hc₂, hceq]

/-- On the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, with one-dimensional
subspace `L₀ = ℝ ∙ lp.single 2 0 1` and 0-th coordinate functional `φ₀ 0 x = x 0`, the one-sided
sublevel set `{z : L₀ | ∀ i : Fin 1, φ₀ i z.1 ≤ ρ}` is unbounded for every `ρ : ℝ`. -/
theorem not_isBounded_setOf_apply_le_lp_two (ρ : ℝ) :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let L₀ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := ℝ ∙ e₀
    let φ₀ : Fin 1 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      fun _ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    ¬ Bornology.IsBounded {z : L₀ | ∀ i : Fin 1, φ₀ i z.1 ≤ ρ} := by
  intro e₀ L₀ φ₀ hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  set t : ℝ := max (max R 0 + 1) (-ρ + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let z : L₀ := ⟨(-t) • e₀, Submodule.smul_mem L₀ (-t) (Submodule.mem_span_singleton_self e₀)⟩
  have hz_mem : z ∈ {w : L₀ | ∀ i : Fin 1, φ₀ i w.1 ≤ ρ} := by
    intro i
    change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) ((-t) • e₀) ≤ ρ
    have he₀ : (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) e₀ = 1 :=
      lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 1
    rw [map_smul, smul_eq_mul, he₀, mul_one]
    have hle : -ρ + 1 ≤ t := le_max_right _ _
    linarith
  have hz_le : ‖z‖ ≤ R := hR z hz_mem
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hz_norm : ‖z‖ = t := by
    change ‖(-t) • e₀‖ = t
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, he₀_norm, mul_one]
  have hR_lt : R < t := by
    have h1 : R ≤ max R 0 := le_max_left R 0
    have h2 : max R 0 + 1 ≤ t := le_max_left _ _
    linarith
  linarith

/-- Joint verification on `E = lp (fun _ : ℕ ↦ ℝ) 2` that `E` is infinite-dimensional, the span
`L₀ = ℝ ∙ lp.single 2 0 1` is one-dimensional, the coordinate functional `φ₀ 0 x = x 0` restricts
injectively to `L₀`, its symmetric sublevel sets `{z : L₀ | ∀ i, |φ₀ i z.1| ≤ ρ}` are bounded for
all `ρ : ℝ`, and its one-sided sublevel sets `{z : L₀ | ∀ i, φ₀ i z.1 ≤ ρ}` are unbounded for all
`ρ : ℝ`. -/
theorem lp_two_one_sided_sublevel_counterexample :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : E := lp.single 2 0 (1 : ℝ)
    let L₀ : Submodule ℝ E := ℝ ∙ e₀
    let φ₀ : Fin 1 → StrongDual ℝ E := fun _ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    ¬ FiniteDimensional ℝ E ∧
      FiniteDimensional ℝ L₀ ∧
      Module.finrank ℝ L₀ = 1 ∧
      Function.Injective (fun z : L₀ ↦ fun i : Fin 1 ↦ φ₀ i z.1) ∧
      (∀ ρ : ℝ, Bornology.IsBounded {z : L₀ | ∀ i : Fin 1, |φ₀ i z.1| ≤ ρ}) ∧
      ∀ ρ : ℝ, ¬ Bornology.IsBounded {z : L₀ | ∀ i : Fin 1, φ₀ i z.1 ≤ ρ} := by
  intro E e₀ L₀ φ₀
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ 0 = 0 := by rw [h0]; rfl
    have h2 : e₀ 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 1
    linarith
  have hinj : Function.Injective (fun z : L₀ ↦ fun i : Fin 1 ↦ φ₀ i z.1) :=
    injective_evalCLM_span_single_zero
  exact ⟨not_finiteDimensional_lp_nat_two, inferInstance, finrank_span_singleton he₀_ne, hinj,
    isBounded_setOf_abs_apply_le φ₀ L₀ hinj, not_isBounded_setOf_apply_le_lp_two⟩

end SymmetricSublevelAndCounterexample

section InfiniteDimensionalWitness

/-- Concrete infinite-dimensional witness on `E = lp (fun _ : ℕ ↦ ℝ) ⊤` with two linearly
independent continuous coordinate functionals `φ 0 x = x 0`, `φ 1 x = x 1` and the nonlinear
continuous operator `ψ x = x + sin (x 0) • e₀ + cos (x 1) • e₁`: `E` is infinite-dimensional,
`ψ 0 ≠ 0`, `globalMaxDisplacement ψ ≤ 2 < ⊤`, and there exists `x : E` with `(ψ x) 0 = 0` and
`(ψ x) 1 = 0`. -/
theorem lp_top_two_functionals_zero_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) ⊤
    let φ : Fin 2 → StrongDual ℝ E := fun i ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ⊤ i.val
    let ψ : E → E := fun x ↦
      x + Real.sin (x 0) • (lp.single ⊤ 0 (1 : ℝ) : E) +
        Real.cos (x 1) • (lp.single ⊤ 1 (1 : ℝ) : E)
    ¬ FiniteDimensional ℝ E ∧
      LinearIndependent ℝ φ ∧
      Continuous ψ ∧
      ψ 0 ≠ 0 ∧
      globalMaxDisplacement ψ ≤ 2 ∧
      globalMaxDisplacement ψ < ⊤ ∧
      ∃ x : E, (ψ x) 0 = 0 ∧ (ψ x) 1 = 0 := by
  intro E φ ψ
  have hlin : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · change c 0 = 0
      have h0 : (∑ j : Fin 2, c j • φ j) (lp.single ⊤ 0 (1 : ℝ)) = 0 := by rw [hc]; rfl
      rw [Fin.sum_univ_two, add_apply, smul_apply, smul_apply] at h0
      change c 0 * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 1) 0 +
          c 1 * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 1) 1 = 0 at h0
      rw [lp.single_apply_self, lp.single_apply_ne _ _ _ one_ne_zero] at h0
      linarith
    · change c 1 = 0
      have h1 : (∑ j : Fin 2, c j • φ j) (lp.single ⊤ 1 (1 : ℝ)) = 0 := by rw [hc]; rfl
      rw [Fin.sum_univ_two, add_apply, smul_apply, smul_apply] at h1
      change c 0 * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 1 1) 0 +
          c 1 * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 1 1) 1 = 0 at h1
      rw [lp.single_apply_ne _ _ _ zero_ne_one, lp.single_apply_self] at h1
      linarith
  have hcont0 : Continuous (fun x : E ↦ Real.sin (x 0) • (lp.single ⊤ 0 (1 : ℝ) : E)) :=
    (Real.continuous_sin.comp (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ⊤ 0).continuous).smul continuous_const
  have hcont1 : Continuous (fun x : E ↦ Real.cos (x 1) • (lp.single ⊤ 1 (1 : ℝ) : E)) :=
    (Real.continuous_cos.comp (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ⊤ 1).continuous).smul continuous_const
  have hψ_cont : Continuous ψ := (continuous_id.add hcont0).add hcont1
  have hψ0_ne : ψ 0 ≠ 0 := by
    intro h0
    have hcoord : (ψ 0) 1 = 0 := by rw [h0]; rfl
    change ((0 : E) + Real.sin ((0 : E) 0) • (lp.single ⊤ 0 (1 : ℝ) : E) +
      Real.cos ((0 : E) 1) • (lp.single ⊤ 1 (1 : ℝ) : E)) 1 = 0 at hcoord
    simp at hcoord
  have hdisp_le : globalMaxDisplacement ψ ≤ 2 := by
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [← h2, globalMaxDisplacement_le_ofReal_iff (by positivity)]
    intro x
    have hsub : ψ x - x =
        Real.sin (x 0) • (lp.single ⊤ 0 (1 : ℝ) : E) +
          Real.cos (x 1) • (lp.single ⊤ 1 (1 : ℝ) : E) := by
      dsimp only [ψ]
      abel
    rw [hsub]
    have hnorm0 : ‖(lp.single ⊤ 0 (1 : ℝ) : E)‖ = 1 := by simp
    have hnorm1 : ‖(lp.single ⊤ 1 (1 : ℝ) : E)‖ = 1 := by simp
    have hsin : ‖Real.sin (x 0) • (lp.single ⊤ 0 (1 : ℝ) : E)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, hnorm0, mul_one]
      exact Real.abs_sin_le_one (x 0)
    have hcos : ‖Real.cos (x 1) • (lp.single ⊤ 1 (1 : ℝ) : E)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
      exact Real.abs_cos_le_one (x 1)
    calc
      ‖Real.sin (x 0) • (lp.single ⊤ 0 (1 : ℝ) : E) +
          Real.cos (x 1) • (lp.single ⊤ 1 (1 : ℝ) : E)‖
        ≤ ‖Real.sin (x 0) • (lp.single ⊤ 0 (1 : ℝ) : E)‖ +
            ‖Real.cos (x 1) • (lp.single ⊤ 1 (1 : ℝ) : E)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hsin hcos
      _ = 2 := one_add_one_eq_two
  have hdisp_lt : globalMaxDisplacement ψ < ⊤ := hdisp_le.trans_lt ENNReal.ofNat_lt_top
  obtain ⟨x, hx⟩ := exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top φ hψ_cont hdisp_lt
  exact ⟨Metric.not_finiteDimensional_lp_nat_top, hlin, hψ_cont, hψ0_ne, hdisp_le, hdisp_lt,
    ⟨x, hx 0, hx 1⟩⟩

end InfiniteDimensionalWitness

end NormedSpace

end Papers.arxiv_2502_00746
