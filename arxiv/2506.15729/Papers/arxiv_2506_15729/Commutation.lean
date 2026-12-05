module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the transpositional
   relation for nonholonomic systems", arXiv:2506.15729 (v1), https://arxiv.org/abs/2506.15729.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15729.VariationalPrinciples
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Necessary Conditions for Commutation and the Double Assumption `(AB)` (`arXiv:2506.15729v1`, §2)

This module formalizes Sections 2.1 and 2.2 (`transp3arxive.tex:562-846`) of Federico Talamucci,
*On the transpositional relation for nonholonomic systems* (`arXiv:2506.15729v1`).

## Main declarations

- `Papers.«arxiv-2506.15729».prop1_caseA`, `Papers.«arxiv-2506.15729».prop1_caseB`,
  `Papers.«arxiv-2506.15729».prop1_caseAB`,
  `Papers.«arxiv-2506.15729».non_converse_prop1_counterexample`: Proposition 1
  (`\label{dvderlagr}`, `\label{dcderlagr}`, `\label{derlagr0}`) and the non-converse remark
  (`transp3arxive.tex:567-591`).
- `Papers.«arxiv-2506.15729».prop2_firstVar_eq_deriv_cetaevVar`,
  `Papers.«arxiv-2506.15729».prop2_conditionB_of_conditionA`,
  `Papers.«arxiv-2506.15729».prop2_conditionA_of_conditionB`: Proposition 2
  (`transp3arxive.tex:594-608`).
- `Papers.«arxiv-2506.15729».transpositional_rule_of_conditionAB`,
  `Papers.«arxiv-2506.15729».property1_conditionAB_C0`: Property 1 (`\label{transpruleab}`,
  `\label{abc1}`, `transp3arxive.tex:627-646`).
- `Papers.«arxiv-2506.15729».prop3_lagrangianDeriv_mem_span_iff`: Proposition 3 (`\label{zero2}`,
  `transp3arxive.tex:651-670`).
- `Papers.«arxiv-2506.15729».compatibleVelVarAffineSubspace`,
  `Papers.«arxiv-2506.15729».prop4_displacement_subspace_and_velocity_affine`: Proposition 4
  (`\label{matrab}`–`\label{deltadotq}`, `transp3arxive.tex:682-742`) characterizing the `(n - κ)`-
  dimensional displacement subspace and affine velocity-variation space `𝔸^{(n-κ)}`.
- `Papers.«arxiv-2506.15729».transpositional_rule_ab_matrix`,
  `Papers.«arxiv-2506.15729».prop5_matrix_consequences`,
  `Papers.«arxiv-2506.15729».llibre_condition_implies_transpositional_rule`,
  `Papers.«arxiv-2506.15729».llibre_condition_not_implied_counterexample`: Proposition 5
  (`\label{transpruleabmatr}`, `transp3arxive.tex:746-784`) and analysis of Llibre's condition
  (`\label{llibredq}`, `transp3arxive.tex:795-805`).
- `Papers.«arxiv-2506.15729».transpositional_rule_explicit_of_conditionAB`,
  `Papers.«arxiv-2506.15729».transpositional_rule_explicit_of_conditionAB_C1`,
  `Papers.«arxiv-2506.15729».property2_explicit_dependent_commutation_iff`,
  `Papers.«arxiv-2506.15729».corollary1_explicit_full_commutation_iff`: Property 2 and Corollary 1
  (`\label{transpruleexplab}`, `\label{treabc1}`, `transp3arxive.tex:810-841`).
-/

@[expose] public section

namespace Papers.arxiv_2506_15729

open scoped Matrix

/-! ### 2.1 Necessary Conditions for Commutation (`transp3arxive.tex:562-612`) -/

/-- **Proposition 1, Case `(A)`** (`\label{dvderlagr}`, `transp3arxive.tex:567-573`):
under `(C_0)` and `(A)` along the trajectory, `δ^(v) g_ν = -∑_{i=1}^n 𝒟_i g_ν δq_i`. -/
theorem prop1_caseA {n κ : ℕ} (g : Fin κ → StateFunc n) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hA : ∀ᶠ s in nhds t, SatisfiesConditionA g s (q s) (deriv q s) (δq s))
    (hC0 : SatisfiesConditionC0 δq δv t) (ν : Fin κ) :
    firstVar (g ν) t (q t) (deriv q t) (δq t) (δv t) =
      -∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i := by
  rw [transpositional_rule_of_conditionA g q δq δv t hMom hδq hA ν]
  have hzero : (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
      (δv t i - deriv (fun s ↦ δq s i) t)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hC0 i, mul_zero]
  rw [hzero, zero_sub]

/-- **Proposition 1, Case `(B)`** (`\label{dcderlagr}`, `transp3arxive.tex:574-576`):
under `(C_0)` and `(B)`, `d/dt (δ^(c) g_ν) = ∑_{i=1}^n 𝒟_i g_ν δq_i`. -/
theorem prop1_caseB {n κ : ℕ} (g : Fin κ → StateFunc n) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hB : SatisfiesConditionB g t (q t) (deriv q t) (δq t) (δv t))
    (hC0 : SatisfiesConditionC0 δq δv t) (ν : Fin κ) :
    deriv (fun s ↦ cetaevVar (g ν) s (q s) (deriv q s) (δq s)) t =
      ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i := by
  have htr := transpositional_rule_constraints g q δq δv t hMom hδq ν
  have hzero : (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
      (δv t i - deriv (fun s ↦ δq s i) t)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hC0 i, mul_zero]
  rw [hB ν, zero_sub, hzero, zero_sub] at htr
  linarith

/-- **Proposition 1, Case `(AB)`** (`\label{derlagr0}`, `transp3arxive.tex:578-581`):
under `(C_0)` and `(AB)`, `∑_{i=1}^n 𝒟_i g_ν δq_i = 0`. -/
theorem prop1_caseAB {n κ : ℕ} (g : Fin κ → StateFunc n) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hA : ∀ᶠ s in nhds t, SatisfiesConditionA g s (q s) (deriv q s) (δq s))
    (hB : SatisfiesConditionB g t (q t) (deriv q t) (δq t) (δv t))
    (hC0 : SatisfiesConditionC0 δq δv t) (ν : Fin κ) :
    ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i = 0 := by
  have h1 := prop1_caseA g q δq δv t hMom hδq hA hC0 ν
  rw [hB ν] at h1
  linarith

/-- **Non-converse remark after Proposition 1** (`transp3arxive.tex:587-591`):
since `κ < n`, vanishing of `∑_i (∂g_ν/∂v_i)(δv_i - d/dt δq_i) = 0` for all `ν = 1, ..., κ`
(which follows from any of `\label{dvderlagr}`, `\label{dcderlagr}`, or `\label{derlagr0}`) does
not imply `(C_0)`. Demonstrated for `n = 2`, `κ = 1`, `g_0(t, q, v) = v_0`. -/
theorem non_converse_prop1_counterexample :
    ∃ (g : Fin 1 → StateFunc 2) (q δq δv : ℝ → ConfigSpace 2),
      IsRegularConstraintSystem g 0 (q 0) (deriv q 0) ∧
      (∀ ν : Fin 1, ∑ i : Fin 2, velDeriv (g ν) 0 (q 0) (deriv q 0) i *
        (δv 0 i - deriv (fun s ↦ δq s i) 0) = 0) ∧
      ¬ SatisfiesConditionC0 δq δv 0 := by
  let g : Fin 1 → StateFunc 2 := fun _ _ p ↦ p.2 0
  let q : ℝ → ConfigSpace 2 := fun _ ↦ 0
  let δq : ℝ → ConfigSpace 2 := fun _ ↦ 0
  let δv : ℝ → ConfigSpace 2 := fun _ ↦ EuclideanSpace.single 1 1
  have hvel : ∀ i : Fin 2, velDeriv (g 0) 0 (q 0) (deriv q 0) i = if i = 0 then 1 else 0 :=
    fun i ↦ velDeriv_proj 0 i 0 (q 0) (deriv q 0)
  have hreg : IsRegularConstraintSystem g 0 (q 0) (deriv q 0) := by
    refine ⟨by omega, ?_⟩
    let B0 : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0
    have hB : velJacobian g 0 (q 0) (deriv q 0) = B0 := by
      ext ν j
      fin_cases ν
      simp [B0, velJacobian_apply, hvel]
    rw [hB]
    refine le_antisymm (Matrix.rank_le_card_height B0) ?_
    have hcol0 : B0.col 0 = fun _ ↦ 1 := by
      ext ν
      simp [B0]
    have hli : LinearIndependent ℝ (fun _ : Unit ↦ B0.col 0) := by
      rw [hcol0, linearIndependent_unique_iff]
      intro h
      have h0 := congrFun h 0
      norm_num at h0
    have hrank_ge := finrank_span_eq_card hli
    rw [Fintype.card_unit] at hrank_ge
    calc
      1 = Module.finrank ℝ (Submodule.span ℝ (Set.range fun _ : Unit ↦ B0.col 0)) := hrank_ge.symm
      _ ≤ B0.rank := by
          rw [Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_mono ?_)
          rintro _ ⟨_, rfl⟩
          exact ⟨0, rfl⟩
  refine ⟨g, q, δq, δv, hreg, ?_, ?_⟩
  · intro ν
    fin_cases ν
    rw [Fin.sum_univ_two]
    simp [hvel, δq, δv]
  · intro hC0
    have h1 := hC0 1
    simp [δq, δv] at h1

/-- **Proposition 2 (identity)** (`transp3arxive.tex:594-602`):
assuming `(C_0)` and `∑_i 𝒟_i g_ν δq_i = 0` (`\label{derlagrsomma0}`), we have
`δ^(v) g_ν = d/dt (δ^(c) g_ν)`. -/
theorem prop2_firstVar_eq_deriv_cetaevVar {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hC0 : SatisfiesConditionC0 δq δv t)
    (hD0 : ∀ ν : Fin κ, ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i = 0) (ν : Fin κ) :
    firstVar (g ν) t (q t) (deriv q t) (δq t) (δv t) =
      deriv (fun s ↦ cetaevVar (g ν) s (q s) (deriv q s) (δq s)) t := by
  have htr := transpositional_rule_constraints g q δq δv t hMom hδq ν
  have hzero : (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
      (δv t i - deriv (fun s ↦ δq s i) t)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hC0 i, mul_zero]
  rw [hzero, hD0 ν, sub_zero] at htr
  linarith

/-- **Proposition 2 (`(A) → (B)`)** (`transp3arxive.tex:603, 606-608`):
under `(C_0)` and `\label{derlagrsomma0}`, condition `(A)` along the trajectory implies `(B)`. -/
theorem prop2_conditionB_of_conditionA {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hC0 : SatisfiesConditionC0 δq δv t)
    (hD0 : ∀ ν : Fin κ, ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i = 0)
    (hA : ∀ᶠ s in nhds t, SatisfiesConditionA g s (q s) (deriv q s) (δq s)) :
    SatisfiesConditionB g t (q t) (deriv q t) (δq t) (δv t) := by
  intro ν
  rw [prop2_firstVar_eq_deriv_cetaevVar g q δq δv t hMom hδq hC0 hD0 ν]
  have hev : (fun s ↦ cetaevVar (g ν) s (q s) (deriv q s) (δq s)) =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [hA] with s hs
    exact hs ν
  rw [hev.deriv_eq, deriv_const]

/-- **Proposition 2 (`(B) → (A)`)** (`transp3arxive.tex:603-608`):
under `(C_0)` and `\label{derlagrsomma0}` on `[t₀, t₁]`, if `(B)` holds on `[t₀, t₁]` and the
virtual displacement vanishes at the initial time (`δq t₀ = 0`), then `(A)` holds on `[t₀, t₁]`. -/
theorem prop2_conditionA_of_conditionB {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t₀ t₁ : ℝ)
    (hMom : ∀ ν i, ∀ t ∈ Set.uIcc t₀ t₁,
      DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ δq t)
    (hC0 : ∀ t ∈ Set.uIcc t₀ t₁, SatisfiesConditionC0 δq δv t)
    (hD0 : ∀ t ∈ Set.uIcc t₀ t₁, ∀ ν : Fin κ,
      ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i = 0)
    (hB : ∀ t ∈ Set.uIcc t₀ t₁, SatisfiesConditionB g t (q t) (deriv q t) (δq t) (δv t))
    (ht₀ : δq t₀ = 0) :
    ∀ t ∈ Set.uIcc t₀ t₁, SatisfiesConditionA g t (q t) (deriv q t) (δq t) := by
  intro t ht ν
  let f : ℝ → ℝ := fun s ↦ cetaevVar (g ν) s (q s) (deriv q s) (δq s)
  have hdiff : ∀ s ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ f s := by
    intro s hs
    simp only [f, cetaevVar_def]
    refine DifferentiableAt.fun_sum fun i _ ↦ (hMom ν i s hs).mul ?_
    exact ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
      (hδq s hs).hasDerivAt).differentiableAt
  have hderiv0 : ∀ s ∈ Set.uIcc t₀ t₁, deriv f s = 0 := by
    intro s hs
    rw [← prop2_firstVar_eq_deriv_cetaevVar g q δq δv s (fun μ i ↦ hMom μ i s hs)
      (hδq s hs) (hC0 s hs) (hD0 s hs) ν]
    exact hB s hs ν
  have hsub_uIcc : Set.uIcc t₀ t ⊆ Set.uIcc t₀ t₁ :=
    Set.uIcc_subset_uIcc_left ht
  have hInt : IntervalIntegrable (deriv f) MeasureTheory.volume t₀ t :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      fun s hs ↦ (hderiv0 s (hsub_uIcc (Set.uIoc_subset_uIcc hs))).symm
  have hFTC := intervalIntegral.integral_deriv_eq_sub
    (fun s hs ↦ hdiff s (hsub_uIcc hs)) hInt
  have hInt0 : (∫ s in t₀..t, deriv f s) = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ hderiv0 s (hsub_uIcc hs),
      intervalIntegral.integral_zero]
  have hconst : f t = f t₀ := by linarith
  change f t = 0
  rw [hconst]
  simp [f, ht₀]

/-! ### 2.2 The Double Assumption `(A)` and `(B)` (`transp3arxive.tex:614-845`) -/

/-- Transpositional rule under the combined assumption `(AB)` (`\label{transpruleab}`,
`transp3arxive.tex:630-635`):
`∑_{i=1}^n (∂g_ν / ∂v_i)(δv_i - d/dt δq_i) = ∑_{i=1}^n 𝒟_i g_ν δq_i`. -/
theorem transpositional_rule_of_conditionAB {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t, SatisfiesConditionAB g s (q s) (deriv q s) (δq s) (δv s))
    (ν : Fin κ) :
    (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
        (δv t i - deriv (fun s ↦ δq s i) t)) =
      ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i := by
  have hA : ∀ᶠ s in nhds t, SatisfiesConditionA g s (q s) (deriv q s) (δq s) := by
    filter_upwards [hAB] with s hs
    exact hs.1
  have hB : SatisfiesConditionB g t (q t) (deriv q t) (δq t) (δv t) := hAB.self_of_nhds.2
  have htr := transpositional_rule_of_conditionA g q δq δv t hMom hδq hA ν
  rw [hB ν] at htr
  linarith

/-- **Property 1** (`\label{abc1}`, `transp3arxive.tex:627-646`):
assuming `(AB)` holds along the trajectory, `(C_0)` implies `∑_i 𝒟_i g_ν δq_i = 0` for all `ν`,
and conversely `∑_i 𝒟_i g_ν δq_i = 0` implies `∑_i (∂g_ν/∂v_i)(δv_i - d/dt δq_i) = 0`. -/
theorem property1_conditionAB_C0 {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t, SatisfiesConditionAB g s (q s) (deriv q s) (δq s) (δv s)) :
    (SatisfiesConditionC0 δq δv t →
      ∀ ν : Fin κ, ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i = 0) ∧
    (∀ ν : Fin κ,
      (∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i = 0) →
        ∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t) = 0) := by
  refine ⟨?_, ?_⟩
  · intro hC0 ν
    rw [← transpositional_rule_of_conditionAB g q δq δv t hMom hδq hAB ν]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hC0 i, mul_zero]
  · intro ν hD0
    rw [transpositional_rule_of_conditionAB g q δq δv t hMom hδq hAB ν, hD0]

/-- **Proposition 3** (`\label{zero2}`, `transp3arxive.tex:651-670`):
the identity `∑_{i=1}^n 𝒟_i g_ν δq_i = 0` holds for every virtual displacement `δq` satisfying
condition `(A)` if and only if there exist real multipliers `ρ_1^{(ν)}, ..., ρ_κ^{(ν)}` such that
`𝒟_i g_ν = ∑_{μ=1}^κ ρ_μ^{(ν)} (∂g_μ / ∂v_i)` for all `i = 1, ..., n`. -/
theorem prop3_lagrangianDeriv_mem_span_iff {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q : ℝ → ConfigSpace n) (t : ℝ) (ν : Fin κ) :
    (∀ δq : ConfigSpace n, SatisfiesConditionA g t (q t) (deriv q t) δq →
      ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq i = 0) ↔
    ∃ ρ : Fin κ → ℝ, ∀ i : Fin n,
      lagrangianDeriv (g ν) q t i = ∑ μ : Fin κ, ρ μ * velDeriv (g μ) t (q t) (deriv q t) i := by
  constructor
  · intro h
    let Dν : ConfigSpace n := WithLp.toLp 2 fun i ↦ lagrangianDeriv (g ν) q t i
    have hmem_orth : Dν ∈ (cetaevSubspace g t (q t) (deriv q t))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro δq hδq
      rw [mem_cetaevSubspace_iff] at hδq
      simpa [Dν, PiLp.inner_apply, mul_comm] using h δq hδq
    have hmem_span : Dν ∈ Submodule.span ℝ
        (Set.range fun μ : Fin κ ↦ velGrad (g μ) t (q t) (deriv q t)) := by
      rw [← Submodule.orthogonal_orthogonal
        (Submodule.span ℝ (Set.range fun μ : Fin κ ↦ velGrad (g μ) t (q t) (deriv q t)))]
      exact hmem_orth
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
    rcases hmem_span with ⟨ρ, hρ⟩
    refine ⟨ρ, fun i ↦ ?_⟩
    have hi := congrArg (fun x : ConfigSpace n ↦ x i) hρ.symm
    simpa [Dν, Finset.sum_apply] using hi
  · rintro ⟨ρ, hρ⟩ δq hA
    calc
      (∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq i)
        = ∑ i : Fin n, (∑ μ : Fin κ, ρ μ * velDeriv (g μ) t (q t) (deriv q t) i) * δq i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hρ i]
      _ = ∑ μ : Fin κ, ρ μ * (∑ i : Fin n, velDeriv (g μ) t (q t) (deriv q t) i * δq i) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun μ _ ↦ by rw [← cetaevVar_def, hA μ, mul_zero]

/-! #### 2.2.1 The Set of Displacements `δq` and `δv` (`transp3arxive.tex:677-805`) -/

/-- Matrix characterization of condition `(A)` (`\label{abvett}`, `transp3arxive.tex:701-705`):
`δ^(c) g_ν = 0` for all `ν` iff `B *ᵥ δq = 0`. -/
theorem conditionA_matrix_iff {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v δq : ConfigSpace n) :
    SatisfiesConditionA g t q v δq ↔ velJacobian g t q v *ᵥ (δq : Fin n → ℝ) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun ν ↦ ?_
  simp [cetaevVar_def, Matrix.mulVec, dotProduct]

/-- Matrix characterization of condition `(AB)` (`\label{abvett}`, `transp3arxive.tex:701-709`):
`(AB)` holds iff `B *ᵥ δq = 0` and `A *ᵥ δq + B *ᵥ δv = 0`. -/
theorem conditionAB_matrix_iff {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v δq δv : ConfigSpace n) :
    SatisfiesConditionAB g t q v δq δv ↔
      velJacobian g t q v *ᵥ (δq : Fin n → ℝ) = 0 ∧
      coordJacobian g t q v *ᵥ (δq : Fin n → ℝ) +
        velJacobian g t q v *ᵥ (δv : Fin n → ℝ) = 0 := by
  rw [satisfiesConditionAB_iff, conditionA_matrix_iff]
  refine and_congr_right' ?_
  rw [funext_iff]
  refine forall_congr' fun ν ↦ ?_
  simp [firstVar_def, Matrix.mulVec, dotProduct, Pi.add_apply]

/-- Under the regularity condition `rank B = κ`, the `κ × n` velocity Jacobian matrix `B` admits
an `n × κ` right-inverse `B⁺` satisfying `B * B⁺ = 1` (`transp3arxive.tex:738-740`). -/
theorem exists_velJacobian_rightInverse {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v : ConfigSpace n} (hreg : IsRegularConstraintSystem g t q v) :
    ∃ Bplus : Matrix (Fin n) (Fin κ) ℝ, velJacobian g t q v * Bplus = 1 := by
  have hsurj : Function.Surjective (velJacobian g t q v).mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hreg.2)
  choose col hcol using fun ν : Fin κ ↦ hsurj (Pi.single ν (1 : ℝ))
  refine ⟨Matrix.of fun i ν ↦ col ν i, ?_⟩
  ext μ ν
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hμ := congrFun (hcol ν) μ
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using hμ

/-- Particular solution `-B⁺ (A δq)` of the nonhomogeneous system `B δv = -A δq`
(`transp3arxive.tex:738`). -/
noncomputable def velVarParticular {n κ : ℕ} (g : Fin κ → StateFunc n)
    (Bplus : Matrix (Fin n) (Fin κ) ℝ) (t : ℝ) (q v δq : ConfigSpace n) : ConfigSpace n :=
  WithLp.toLp 2 (-(Bplus *ᵥ (coordJacobian g t q v *ᵥ (δq : Fin n → ℝ))))

/-- The affine subspace `𝔸^{(n-κ)} = (-B⁺ A δq) + 𝒲^⊥` of velocity variations `δv` compatible
with `(AB)` (`\label{deltadotq}`, `transp3arxive.tex:737-743`). -/
noncomputable def compatibleVelVarAffineSubspace {n κ : ℕ} (g : Fin κ → StateFunc n)
    (Bplus : Matrix (Fin n) (Fin κ) ℝ) (t : ℝ) (q v δq : ConfigSpace n) :
    AffineSubspace ℝ (ConfigSpace n) :=
  AffineSubspace.mk' (velVarParticular g Bplus t q v δq) (cetaevSubspace g t q v)

theorem mem_compatibleVelVarAffineSubspace_iff {n κ : ℕ} {g : Fin κ → StateFunc n}
    {Bplus : Matrix (Fin n) (Fin κ) ℝ} {t : ℝ} {q v δq δv : ConfigSpace n}
    (hBplus : velJacobian g t q v * Bplus = 1) :
    δv ∈ compatibleVelVarAffineSubspace g Bplus t q v δq ↔
      coordJacobian g t q v *ᵥ (δq : Fin n → ℝ) +
        velJacobian g t q v *ᵥ (δv : Fin n → ℝ) = 0 := by
  rw [compatibleVelVarAffineSubspace, AffineSubspace.mem_mk', vsub_eq_sub, mem_cetaevSubspace_iff]
  have hA_iff : (∀ ν : Fin κ,
      cetaevVar (g ν) t q v (δv - velVarParticular g Bplus t q v δq) = 0) ↔
      velJacobian g t q v *ᵥ
        ((δv - velVarParticular g Bplus t q v δq : ConfigSpace n) : Fin n → ℝ) = 0 :=
    conditionA_matrix_iff g t q v (δv - velVarParticular g Bplus t q v δq)
  rw [hA_iff]
  have hsub : ((δv - velVarParticular g Bplus t q v δq : ConfigSpace n) : Fin n → ℝ) =
      (δv : Fin n → ℝ) + Bplus *ᵥ (coordJacobian g t q v *ᵥ (δq : Fin n → ℝ)) := by
    ext i
    simp [velVarParticular, sub_eq_add_neg]
  rw [hsub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBplus, Matrix.one_mulVec, add_comm]

/-- **Proposition 4** (`\label{matrab}`–`\label{deltadotq}`, `transp3arxive.tex:682-742`):
at any regular state `(t, q, v)`:
1. The set of virtual displacements `δq` satisfying `(A)` equals the `(n - κ)`-dimensional
   subspace `𝒲^⊥ = cetaevSubspace g t q v`.
2. For each `δq ∈ 𝒲^⊥`, the set of velocity variations `δv` satisfying `(AB)` coincides with the
   affine space `𝔸^{(n-κ)} = compatibleVelVarAffineSubspace g Bplus t q v δq` obtained by
   translating `𝒲^⊥` by `-B⁺ A δq`, whose direction has dimension `n - κ`. -/
theorem prop4_displacement_subspace_and_velocity_affine {n κ : ℕ} (g : Fin κ → StateFunc n)
    (t : ℝ) (q v : ConfigSpace n) (hreg : IsRegularConstraintSystem g t q v) :
    (∀ δq : ConfigSpace n, SatisfiesConditionA g t q v δq ↔ δq ∈ cetaevSubspace g t q v) ∧
    Module.finrank ℝ (cetaevSubspace g t q v) = n - κ ∧
    ∃ Bplus : Matrix (Fin n) (Fin κ) ℝ,
      velJacobian g t q v * Bplus = 1 ∧
      ∀ δq : ConfigSpace n, SatisfiesConditionA g t q v δq →
        (∀ δv : ConfigSpace n,
          SatisfiesConditionAB g t q v δq δv ↔
            δv ∈ compatibleVelVarAffineSubspace g Bplus t q v δq) ∧
        (compatibleVelVarAffineSubspace g Bplus t q v δq).direction = cetaevSubspace g t q v ∧
        Module.finrank ℝ (compatibleVelVarAffineSubspace g Bplus t q v δq).direction = n - κ := by
  refine ⟨fun δq ↦ mem_cetaevSubspace_iff.symm, finrank_cetaevSubspace hreg, ?_⟩
  rcases exists_velJacobian_rightInverse hreg with ⟨Bplus, hBplus⟩
  refine ⟨Bplus, hBplus, fun δq hA ↦ ?_⟩
  refine ⟨fun δv ↦ ?_, ?_, ?_⟩
  · rw [conditionAB_matrix_iff, mem_compatibleVelVarAffineSubspace_iff hBplus]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(conditionA_matrix_iff g t q v δq).mp hA, h⟩⟩
  · exact AffineSubspace.direction_mk' _ _
  · rw [compatibleVelVarAffineSubspace, AffineSubspace.direction_mk']
    exact finrank_cetaevSubspace hreg

/-- Matrix form of the transpositional rule under `(AB)` (`\label{transpruleabmatr}`,
`transp3arxive.tex:746-751`): `B (δv - d/dt δq) = D δq`. -/
theorem transpositional_rule_ab_matrix {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t, SatisfiesConditionAB g s (q s) (deriv q s) (δq s) (δv s)) :
    velJacobian g t (q t) (deriv q t) *ᵥ ((transpositionDiff δq δv t : ConfigSpace n) : Fin n → ℝ) =
      lagrangianMatrix g q t *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ) := by
  ext ν
  have htr := transpositional_rule_of_conditionAB g q δq δv t hMom hδq hAB ν
  simpa [Matrix.mulVec, dotProduct, transpositionDiff_apply hδq] using htr

/-- **Proposition 5** (`transp3arxive.tex:753-784`):
assuming `(AB)` and a right-inverse `B⁺` of `B`:
- `(0)` `(C_0)` implies `D δq = 0`.
- `(i)` `D δq = 0` implies `δv - d/dt δq ∈ 𝒲^⊥`.
- `(ii)` `D δq = 0` implies `A δq + B δv = 0` and `A δq + B (d/dt δq) = 0`.
- `(iii)` `D δq = 0` implies `d/dt δq ∈ 𝔸^{(n-κ)}`. -/
theorem prop5_matrix_consequences {n κ : ℕ} (g : Fin κ → StateFunc n)
    {Bplus : Matrix (Fin n) (Fin κ) ℝ}
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hBplus : velJacobian g t (q t) (deriv q t) * Bplus = 1)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t, SatisfiesConditionAB g s (q s) (deriv q s) (δq s) (δv s)) :
    (SatisfiesConditionC0 δq δv t →
      lagrangianMatrix g q t *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ) = 0) ∧
    (lagrangianMatrix g q t *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ) = 0 →
      transpositionDiff δq δv t ∈ cetaevSubspace g t (q t) (deriv q t) ∧
      (coordJacobian g t (q t) (deriv q t) *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ) +
          velJacobian g t (q t) (deriv q t) *ᵥ ((δv t : ConfigSpace n) : Fin n → ℝ) = 0 ∧
        coordJacobian g t (q t) (deriv q t) *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ) +
          velJacobian g t (q t) (deriv q t) *ᵥ ((deriv δq t : ConfigSpace n) : Fin n → ℝ) = 0) ∧
      deriv δq t ∈ compatibleVelVarAffineSubspace g Bplus t (q t) (deriv q t) (δq t)) := by
  have htr := transpositional_rule_ab_matrix g q δq δv t hMom hδq hAB
  have hAB_t := (conditionAB_matrix_iff g t (q t) (deriv q t) (δq t) (δv t)).mp hAB.self_of_nhds
  refine ⟨?_, ?_⟩
  · intro hC0
    have hdiff0 : ((transpositionDiff δq δv t : ConfigSpace n) : Fin n → ℝ) = 0 := by
      ext i
      rw [transpositionDiff_apply hδq]
      exact hC0 i
    rw [← htr, hdiff0, Matrix.mulVec_zero]
  · intro hD0
    have hBdiff : velJacobian g t (q t) (deriv q t) *ᵥ
        ((transpositionDiff δq δv t : ConfigSpace n) : Fin n → ℝ) = 0 := by
      rw [htr, hD0]
    have hmem_W : transpositionDiff δq δv t ∈ cetaevSubspace g t (q t) (deriv q t) :=
      mem_cetaevSubspace_iff.mpr ((conditionA_matrix_iff _ _ _ _ _).mpr hBdiff)
    have hB_eq : velJacobian g t (q t) (deriv q t) *ᵥ ((deriv δq t : ConfigSpace n) : Fin n → ℝ) =
        velJacobian g t (q t) (deriv q t) *ᵥ ((δv t : ConfigSpace n) : Fin n → ℝ) := by
      have hsub_vec : ((transpositionDiff δq δv t : ConfigSpace n) : Fin n → ℝ) =
          (δv t : Fin n → ℝ) - ((deriv δq t : ConfigSpace n) : Fin n → ℝ) := by
        ext i
        rfl
      rw [hsub_vec, Matrix.mulVec_sub, sub_eq_zero] at hBdiff
      exact hBdiff.symm
    have hB_deriv : coordJacobian g t (q t) (deriv q t) *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ) +
        velJacobian g t (q t) (deriv q t) *ᵥ ((deriv δq t : ConfigSpace n) : Fin n → ℝ) = 0 := by
      rw [hB_eq]
      exact hAB_t.2
    have hmem_A : deriv δq t ∈
        compatibleVelVarAffineSubspace g Bplus t (q t) (deriv q t) (δq t) :=
      (mem_compatibleVelVarAffineSubspace_iff hBplus).mpr hB_deriv
    exact ⟨hmem_W, ⟨hAB_t.2, hB_deriv⟩, hmem_A⟩

/-- **Disjointness Remark after Proposition 5** (`transp3arxive.tex:792`):
under `(AB)`, if `D δq ≠ 0` (`lagrangianMatrix g q t *ᵥ δq t ≠ 0`), then the derivative
`deriv δq t` cannot lie in the compatible velocity-variation affine space `𝔸^{(n-κ)}`. -/
theorem disjoint_velVar_and_derivDisp_of_lagrangianMatrix_ne_zero {n κ : ℕ}
    (g : Fin κ → StateFunc n) {Bplus : Matrix (Fin n) (Fin κ) ℝ}
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hBplus : velJacobian g t (q t) (deriv q t) * Bplus = 1)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t, SatisfiesConditionAB g s (q s) (deriv q s) (δq s) (δv s))
    (hD_ne : lagrangianMatrix g q t *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ) ≠ 0) :
    deriv δq t ∉ compatibleVelVarAffineSubspace g Bplus t (q t) (deriv q t) (δq t) := by
  intro hmem
  have hB_deriv := (mem_compatibleVelVarAffineSubspace_iff hBplus).mp hmem
  have hAB_t := (conditionAB_matrix_iff g t (q t) (deriv q t) (δq t) (δv t)).mp hAB.self_of_nhds
  have htr := transpositional_rule_ab_matrix g q δq δv t hMom hδq hAB
  have hBdiff : velJacobian g t (q t) (deriv q t) *ᵥ
      ((transpositionDiff δq δv t : ConfigSpace n) : Fin n → ℝ) = 0 := by
    have hsub_vec : ((transpositionDiff δq δv t : ConfigSpace n) : Fin n → ℝ) =
        (δv t : Fin n → ℝ) - ((deriv δq t : ConfigSpace n) : Fin n → ℝ) := by
      ext i; rfl
    rw [hsub_vec, Matrix.mulVec_sub, sub_eq_zero]
    have h1 : velJacobian g t (q t) (deriv q t) *ᵥ ((δv t : ConfigSpace n) : Fin n → ℝ) =
        -(coordJacobian g t (q t) (deriv q t) *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ)) :=
      eq_neg_of_add_eq_zero_right hAB_t.2
    have h2 : velJacobian g t (q t) (deriv q t) *ᵥ ((deriv δq t : ConfigSpace n) : Fin n → ℝ) =
        -(coordJacobian g t (q t) (deriv q t) *ᵥ ((δq t : ConfigSpace n) : Fin n → ℝ)) :=
      eq_neg_of_add_eq_zero_right hB_deriv
    rw [h1, h2]
  exact hD_ne (htr.symm.trans hBdiff)

/-- **Llibre's condition implies the transpositional relation `\label{llibredq}`**
(`transp3arxive.tex:798-803`): if `(C)` holds (`δv_i - d/dt δq_i = ∑_j W_{i,j} δq_j`) and
`𝒟_i g_ν - ∑_j W_{j,i} (∂g_ν / ∂v_j) = 0` for all `i`, then
`∑_i 𝒟_i g_ν δq_i - ∑_j (∂g_ν / ∂v_j)(δv_j - d/dt δq_j) = 0`. -/
theorem llibre_condition_implies_transpositional_rule {n κ : ℕ} (g : Fin κ → StateFunc n)
    (W : Matrix (Fin n) (Fin n) ℝ) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hC : SatisfiesConditionC W δq δv t)
    (hLlibre : ∀ ν i,
      lagrangianDeriv (g ν) q t i -
        ∑ j : Fin n, W j i * velDeriv (g ν) t (q t) (deriv q t) j = 0) (ν : Fin κ) :
    (∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i) -
      ∑ j : Fin n, velDeriv (g ν) t (q t) (deriv q t) j *
        (δv t j - deriv (fun s ↦ δq s j) t) = 0 := by
  have h1 : (∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i) =
      ∑ i : Fin n, ∑ j : Fin n, W j i * velDeriv (g ν) t (q t) (deriv q t) j * δq t i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := sub_eq_zero.mp (hLlibre ν i)
    rw [hi, Finset.sum_mul]
  have h2 : (∑ j : Fin n, velDeriv (g ν) t (q t) (deriv q t) j *
      (δv t j - deriv (fun s ↦ δq s j) t)) =
      ∑ j : Fin n, ∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) j * (W j i * δq t i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hC j, Finset.mul_sum]
  rw [h1, h2, Finset.sum_comm]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- **Non-converse remark on Llibre's condition** (`transp3arxive.tex:804-805`):
`\label{llibredq}` does not imply the `κ × n` pointwise equations `\label{llibre2}`.
Demonstrated for `n = 3`, `κ = 1`, `g_0 = v_0`, `W_{0,1} = 1`, `δq = (0, 0, 1)`, `δv = 0`. -/
theorem llibre_condition_not_implied_counterexample :
    ∃ (g : Fin 1 → StateFunc 3) (W : Matrix (Fin 3) (Fin 3) ℝ) (q δq δv : ℝ → ConfigSpace 3),
      SatisfiesConditionC W δq δv 0 ∧
      ((∑ i : Fin 3, lagrangianDeriv (g 0) q 0 i * δq 0 i) -
        ∑ j : Fin 3, velDeriv (g 0) 0 (q 0) (deriv q 0) j *
          (δv 0 j - deriv (fun s ↦ δq s j) 0) = 0) ∧
      ¬ (∀ i : Fin 3,
        lagrangianDeriv (g 0) q 0 i -
          ∑ j : Fin 3, W j i * velDeriv (g 0) 0 (q 0) (deriv q 0) j = 0) := by
  let g : Fin 1 → StateFunc 3 := fun _ _ p ↦ p.2 0
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0
  let q : ℝ → ConfigSpace 3 := fun _ ↦ 0
  let δq : ℝ → ConfigSpace 3 := fun _ ↦ EuclideanSpace.single 2 1
  let δv : ℝ → ConfigSpace 3 := fun _ ↦ 0
  have hvel : ∀ s x u (i : Fin 3), velDeriv (g 0) s x u i = if i = 0 then 1 else 0 :=
    fun s x u i ↦ velDeriv_proj 0 i s x u
  have hcoord : ∀ s x u (i : Fin 3), coordDeriv (g 0) s x u i = 0 :=
    fun s x u i ↦ coordDeriv_proj_vel 0 i s x u
  have hC : SatisfiesConditionC W δq δv 0 := by
    rw [satisfiesConditionC_iff]
    intro i
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [W, δq, δv]
  have htr : (∑ i : Fin 3, lagrangianDeriv (g 0) q 0 i * δq 0 i) -
      ∑ j : Fin 3, velDeriv (g 0) 0 (q 0) (deriv q 0) j *
        (δv 0 j - deriv (fun s ↦ δq s j) 0) = 0 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [lagrangianDeriv_def, hvel, hcoord, δq, δv]
  refine ⟨g, W, q, δq, δv, hC, htr, ?_⟩
  intro hAll
  have h1 := hAll 1
  rw [Fin.sum_univ_three] at h1
  simp [lagrangianDeriv_def, W, hvel, hcoord] at h1

/-! #### 2.2.2 Explicit Form under `(AB)` and `(C_1)`: Property 2 & Corollary 1 -/

/-- Explicit-form transpositional relation under `(AB)` (`\label{transpruleexplab}`,
`transp3arxive.tex:812-818`). -/
theorem transpositional_rule_explicit_of_conditionAB {m κ : ℕ} (α : Fin κ → ExplicitAlpha m κ)
    (ν : Fin κ) (q δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ)
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ μ : Fin κ, ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α μ s (q s, u)) (indepVelProj m κ (deriv q s)))
    (hMom : ∀ r : Fin m,
      DifferentiableAt ℝ (fun s ↦ alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t,
      SatisfiesConditionAB (explicitConstraint α) s (q s) (deriv q s) (δq s) (δv s)) :
    δv t (Fin.natAdd m ν) - deriv (fun s ↦ δq s (Fin.natAdd m ν)) t =
      (∑ r : Fin m, alphaVelDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) r *
          (δv t (Fin.castAdd κ r) - deriv (fun s ↦ δq s (Fin.castAdd κ r)) t)) -
        ∑ r : Fin m,
          (alphaLagrangianDeriv (α ν) q t r -
            ∑ μ : Fin κ,
              alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
                alphaVelDeriv (α μ) t (q t) (indepVelProj m κ (deriv q t)) r) *
            δq t (Fin.castAdd κ r) := by
  have htr := transpositional_rule_explicitConstraint α ν q δq δv t hαq (hαv ν) hMom hδq
  have hA_t := hAB.self_of_nhds.1
  have hB_t := hAB.self_of_nhds.2
  have hA_nhds : ∀ᶠ s in nhds t,
      SatisfiesConditionA (explicitConstraint α) s (q s) (deriv q s) (δq s) := by
    filter_upwards [hAB] with s hs
    exact hs.1
  have hev : (fun s ↦ cetaevVar (explicitConstraint α ν) s (q s) (deriv q s) (δq s))
      =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [hA_nhds] with s hs
    exact hs ν
  rw [hB_t ν, hev.deriv_eq, deriv_const, sub_zero] at htr
  have hdep : (∑ μ : Fin κ,
      alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
        δq t (Fin.natAdd m μ)) =
      ∑ r : Fin m, ∑ μ : Fin κ,
        alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
          alphaVelDeriv (α μ) t (q t) (indepVelProj m κ (deriv q t)) r *
          δq t (Fin.castAdd κ r) := by
    have h1 : ∀ μ ∈ (Finset.univ : Finset (Fin κ)),
        alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
          δq t (Fin.natAdd m μ) =
          ∑ r : Fin m,
            alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
              alphaVelDeriv (α μ) t (q t) (indepVelProj m κ (deriv q t)) r *
              δq t (Fin.castAdd κ r) := by
      intro μ _
      rw [(cetaevVar_explicitConstraint_eq_zero_iff (hαv μ).self_of_nhds (δq t)).mp (hA_t μ),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hdep] at htr
  have hsub : (∑ r : Fin m, alphaLagrangianDeriv (α ν) q t r * δq t (Fin.castAdd κ r)) -
      (∑ r : Fin m, ∑ μ : Fin κ,
        alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
          alphaVelDeriv (α μ) t (q t) (indepVelProj m κ (deriv q t)) r *
          δq t (Fin.castAdd κ r)) =
      ∑ r : Fin m,
        (alphaLagrangianDeriv (α ν) q t r -
          ∑ μ : Fin κ,
            alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
              alphaVelDeriv (α μ) t (q t) (indepVelProj m κ (deriv q t)) r) *
          δq t (Fin.castAdd κ r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sub_mul, Finset.sum_mul]
  linarith

/-- Explicit-form transpositional relation under `(AB)` and `(C_1)` (`\label{treabc1}`,
`transp3arxive.tex:820-828`). -/
theorem transpositional_rule_explicit_of_conditionAB_C1 {m κ : ℕ} (α : Fin κ → ExplicitAlpha m κ)
    (ν : Fin κ) (q δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ)
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ μ : Fin κ, ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α μ s (q s, u)) (indepVelProj m κ (deriv q s)))
    (hMom : ∀ r : Fin m,
      DifferentiableAt ℝ (fun s ↦ alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t,
      SatisfiesConditionAB (explicitConstraint α) s (q s) (deriv q s) (δq s) (δv s))
    (hC1 : SatisfiesConditionC1 δq δv t) :
    δv t (Fin.natAdd m ν) - deriv (fun s ↦ δq s (Fin.natAdd m ν)) t =
      -∑ r : Fin m,
        (alphaLagrangianDeriv (α ν) q t r -
          ∑ μ : Fin κ,
            alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
              alphaVelDeriv (α μ) t (q t) (indepVelProj m κ (deriv q t)) r) *
          δq t (Fin.castAdd κ r) := by
  rw [transpositional_rule_explicit_of_conditionAB α ν q δq δv t hαq hαv hMom hδq hAB]
  have hzero : (∑ r : Fin m, alphaVelDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) r *
      (δv t (Fin.castAdd κ r) - deriv (fun s ↦ δq s (Fin.castAdd κ r)) t)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hC1 r, mul_zero]
  rw [hzero, zero_sub]

/-- **Property 2** (`transp3arxive.tex:831-837`):
assuming `(AB)` and `(C_1)` for the independent variables, the dependent variable `q_{m+ν}`
satisfies `δv_{m+ν} = d/dt (δq_{m+ν})` if and only if
`∑_{i=1}^n 𝒟_i g_ν δq_i = 0`. -/
theorem property2_explicit_dependent_commutation_iff {m κ : ℕ} (α : Fin κ → ExplicitAlpha m κ)
    (ν : Fin κ) (q δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ)
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ μ : Fin κ, ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α μ s (q s, u)) (indepVelProj m κ (deriv q s)))
    (hMom : ∀ r : Fin m,
      DifferentiableAt ℝ (fun s ↦ alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t,
      SatisfiesConditionAB (explicitConstraint α) s (q s) (deriv q s) (δq s) (δv s))
    (hC1 : SatisfiesConditionC1 δq δv t) :
    δv t (Fin.natAdd m ν) = deriv (fun s ↦ δq s (Fin.natAdd m ν)) t ↔
      ∑ i : Fin (m + κ),
        lagrangianDeriv (explicitConstraint α ν) q t i * δq t i = 0 := by
  have htr := transpositional_rule_explicitConstraint α ν q δq δv t hαq (hαv ν) hMom hδq
  have hB_t := hAB.self_of_nhds.2
  have hA_nhds : ∀ᶠ s in nhds t,
      SatisfiesConditionA (explicitConstraint α) s (q s) (deriv q s) (δq s) := by
    filter_upwards [hAB] with s hs
    exact hs.1
  have hev : (fun s ↦ cetaevVar (explicitConstraint α ν) s (q s) (deriv q s) (δq s))
      =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [hA_nhds] with s hs
    exact hs ν
  rw [hB_t ν, hev.deriv_eq, deriv_const, sub_zero] at htr
  have hC1_sum : (∑ r : Fin m, alphaVelDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) r *
      (δv t (Fin.castAdd κ r) - deriv (fun s ↦ δq s (Fin.castAdd κ r)) t)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hC1 r, mul_zero]
  rw [hC1_sum, sub_zero] at htr
  have hsum_lag := sum_lagrangianDeriv_explicitConstraint hαq (hαv ν) (δq t)
  constructor
  · intro heq
    have h0 : δv t (Fin.natAdd m ν) - deriv (fun s ↦ δq s (Fin.natAdd m ν)) t = 0 :=
      sub_eq_zero.mpr heq
    linarith
  · intro hD0
    have h0 : δv t (Fin.natAdd m ν) - deriv (fun s ↦ δq s (Fin.natAdd m ν)) t = 0 := by
      linarith
    exact sub_eq_zero.mp h0

/-- **Corollary 1** (`transp3arxive.tex:839-841`):
under `(AB)` and `(C_1)` for the independent variables `q_1, ..., q_m`, full commutation `(C_0)`
holds for all `n = m + κ` variables if and only if
`∑_{i=1}^n 𝒟_i g_ν δq_i = 0` for every `ν = 1, ..., κ`. -/
theorem corollary1_explicit_full_commutation_iff {m κ : ℕ} (α : Fin κ → ExplicitAlpha m κ)
    (q δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ)
    (hαq : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ μ : Fin κ, ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α μ s (q s, u)) (indepVelProj m κ (deriv q s)))
    (hMom : ∀ ν : Fin κ, ∀ r : Fin m,
      DifferentiableAt ℝ (fun s ↦ alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hAB : ∀ᶠ s in nhds t,
      SatisfiesConditionAB (explicitConstraint α) s (q s) (deriv q s) (δq s) (δv s))
    (hC1 : SatisfiesConditionC1 δq δv t) :
    SatisfiesConditionC0 δq δv t ↔
      ∀ ν : Fin κ,
        ∑ i : Fin (m + κ), lagrangianDeriv (explicitConstraint α ν) q t i * δq t i = 0 := by
  constructor
  · intro hC0 ν
    exact (property2_explicit_dependent_commutation_iff α ν q δq δv t
      (hαq ν) hαv (hMom ν) hδq hAB hC1).mp (sub_eq_zero.mp (hC0 (Fin.natAdd m ν)))
  · intro hD0 i
    refine Fin.addCases (fun r ↦ hC1 r) (fun ν ↦ ?_) i
    exact sub_eq_zero.mpr ((property2_explicit_dependent_commutation_iff α ν q δq δv t
      (hαq ν) hαv (hMom ν) hδq hAB hC1).mpr (hD0 ν))

end Papers.arxiv_2506_15729
