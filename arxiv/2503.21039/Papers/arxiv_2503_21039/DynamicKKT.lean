module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2503_21039.Basic
public import Papers.arxiv_2503_21039.Beckmann
public import Papers.arxiv_2503_21039.TimeExtended

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Karush–Kuhn–Tucker Conditions and Constitutive Relations

Sections 4.1 (affine KKT and specializations) and 4.3 (constitutive relations on `G^{T,ω}`) of
Chang-Lara and Zapeta-Tzul, "A dynamic model of congestion" (`arXiv:2503.21039v1`), plus
time-dependent separable potentials `H^T(i) = ∑_{t=1}^T H(i(t), t)` shared across Sections 4.4 and
5.1–5.2. Formalizes `dynamic_kkt_long_{necessity,sufficiency_of_convex}`,
`dynamic_long_term_kkt_*`, `dynamic_min_time_mfg_kkt_*`, `dynamic_deposit_kkt_*` (`thm:main`),
`constitutive_deposit_const_on_pos`, `dynamic_deposit_{long_term,min_time_mfg}_*`, and explicit
counterexamples (`min_time_mfg_literal_counterexample`, `thm_main_literal_sign_counterexample`,
`deposit_min_time_mfg_literal_counterexample`) showing the literal sign/multiplier omissions fail.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff Topology Papers.arxiv_2503_21039

/-! ### 1. Time-Dependent Separable Potentials -/

section TimeSeparablePotentials
variable {V : Type*} {G : Digraph V}

/-- Time slice `i(t) : Edge G → ℝ` of an edge flow `i` on `timeDigraph G T` at step `t : Fin T`. -/
def timeSlice {T : ℕ} (i : Edge (timeDigraph G T) → ℝ) (t : Fin T) (e : Edge G) : ℝ :=
  i (timeEdge e t)
theorem timeSlice_def {T : ℕ} (i : Edge (timeDigraph G T) → ℝ) (t : Fin T) :
    timeSlice i t = fun e ↦ i (timeEdge e t) := rfl
@[simp, grind =] theorem timeSlice_apply {T : ℕ} (i : Edge (timeDigraph G T) → ℝ) (t : Fin T)
    (e : Edge G) : timeSlice i t e = i (timeEdge e t) := rfl
theorem timeSlice_mem_orthant {T : ℕ} {i : Edge (timeDigraph G T) → ℝ}
    (hi : i ∈ orthant (Edge (timeDigraph G T))) (t : Fin T) :
    timeSlice i t ∈ orthant (Edge G) := fun e ↦ hi (timeEdge e t)
@[simp, grind =] theorem timeSlice_add {T : ℕ} (i₁ i₂ : Edge (timeDigraph G T) → ℝ) (t : Fin T) :
    timeSlice (i₁ + i₂) t = timeSlice i₁ t + timeSlice i₂ t := rfl
@[simp, grind =] theorem timeSlice_smul {T : ℕ} (c : ℝ) (i : Edge (timeDigraph G T) → ℝ)
    (t : Fin T) : timeSlice (c • i) t = c • timeSlice i t := rfl

/-- Time slice of an edge flow on `depositDigraph G T`, obtained by restricting to `G^T`. -/
def depositTimeSlice {T : ℕ} (i : Edge (depositDigraph G T) → ℝ) (t : Fin T) : Edge G → ℝ :=
  timeSlice (depositEdgeRestrict T i) t
theorem depositTimeSlice_def {T : ℕ} (i : Edge (depositDigraph G T) → ℝ) (t : Fin T) :
    depositTimeSlice i t = timeSlice (depositEdgeRestrict T i) t := rfl
@[simp, grind =] theorem depositTimeSlice_apply {T : ℕ} (i : Edge (depositDigraph G T) → ℝ)
    (t : Fin T) (e : Edge G) : depositTimeSlice i t e = i (timeEdge e t).toDeposit := rfl

/-- Separable time-dependent potential `H^T(i) = ∑_{t=0}^{T-1} H(i(t), t + 1)` on `G^T`. -/
def timeSumPotential (T : ℕ) (H : (Edge G → ℝ) → ℕ → ℝ) (i : Edge (timeDigraph G T) → ℝ) : ℝ :=
  ∑ t : Fin T, H (timeSlice i t) (t.val + 1)
theorem timeSumPotential_def (T : ℕ) (H : (Edge G → ℝ) → ℕ → ℝ) :
    timeSumPotential T H = fun i ↦ ∑ t : Fin T, H (timeSlice i t) (t.val + 1) := rfl
@[simp] theorem timeSumPotential_apply (T : ℕ) (H : (Edge G → ℝ) → ℕ → ℝ)
    (i : Edge (timeDigraph G T) → ℝ) :
    timeSumPotential T H i = ∑ t : Fin T, H (timeSlice i t) (t.val + 1) := rfl

/-- Deposit-extended separable potential `H^T` on `G^{T,ω}`. -/
def depositTimeSumPotential (T : ℕ) (H : (Edge G → ℝ) → ℕ → ℝ) :
    (Edge (depositDigraph G T) → ℝ) → ℝ := depositPotentialExt T (timeSumPotential T H)
theorem depositTimeSumPotential_def (T : ℕ) (H : (Edge G → ℝ) → ℕ → ℝ) :
    depositTimeSumPotential T H = depositPotentialExt T (timeSumPotential T H) := rfl
@[simp] theorem depositTimeSumPotential_apply (T : ℕ) (H : (Edge G → ℝ) → ℕ → ℝ)
    (i : Edge (depositDigraph G T) → ℝ) :
    depositTimeSumPotential T H i = ∑ t : Fin T, H (depositTimeSlice i t) (t.val + 1) := rfl

/-- Convexity of `timeSumPotential T H` on the orthant. -/
theorem convexOn_timeSumPotential (T : ℕ) {H : (Edge G → ℝ) → ℕ → ℝ}
    (hconv : ∀ t : Fin T, ConvexOn ℝ (orthant (Edge G)) (fun j ↦ H j (t.val + 1))) :
    ConvexOn ℝ (orthant (Edge (timeDigraph G T))) (timeSumPotential T H) := by
  refine ⟨convex_orthant _, fun i₁ hi₁ i₂ hi₂ a b ha hb hab ↦ ?_⟩
  simp only [timeSumPotential_apply, timeSlice_add, timeSlice_smul, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦
    (hconv t).2 (timeSlice_mem_orthant hi₁ t) (timeSlice_mem_orthant hi₂ t) ha hb hab

/-- Convexity of `depositTimeSumPotential T H` on the orthant. -/
theorem convexOn_depositTimeSumPotential (T : ℕ) {H : (Edge G → ℝ) → ℕ → ℝ}
    (hconv : ∀ t : Fin T, ConvexOn ℝ (orthant (Edge G)) (fun j ↦ H j (t.val + 1))) :
    ConvexOn ℝ (orthant (Edge (depositDigraph G T))) (depositTimeSumPotential T H) :=
  convexOn_depositPotentialExt T (convexOn_timeSumPotential T hconv)

section TimeSeparableCalculus
variable [Fintype V]

private noncomputable def timeSliceCLM (T : ℕ) (t : Fin T) :
    (Edge (timeDigraph G T) → ℝ) →L[ℝ] (Edge G → ℝ) :=
  ContinuousLinearMap.pi fun e ↦ ContinuousLinearMap.proj (timeEdge e t)

/-- `C¹` regularity of `timeSumPotential T H` on `orthant (Edge (timeDigraph G T))`. -/
theorem contDiffOn_timeSumPotential (T : ℕ) {H : (Edge G → ℝ) → ℕ → ℝ}
    (hH : ∀ t : Fin T, ContDiffOn ℝ 1 (fun j ↦ H j (t.val + 1)) (orthant (Edge G))) :
    ContDiffOn ℝ 1 (timeSumPotential T H) (orthant (Edge (timeDigraph G T))) :=
  ContDiffOn.sum fun t _ ↦ (hH t).comp (timeSliceCLM (G := G) T t).contDiff.contDiffOn
    fun _ hi ↦ timeSlice_mem_orthant hi t

/-- `C¹` regularity of `depositTimeSumPotential T H` on `orthant (Edge (depositDigraph G T))`. -/
theorem contDiffOn_depositTimeSumPotential (T : ℕ) {H : (Edge G → ℝ) → ℕ → ℝ}
    (hH : ∀ t : Fin T, ContDiffOn ℝ 1 (fun j ↦ H j (t.val + 1)) (orthant (Edge G))) :
    ContDiffOn ℝ 1 (depositTimeSumPotential T H) (orthant (Edge (depositDigraph G T))) :=
  contDiffOn_depositPotentialExt T (contDiffOn_timeSumPotential T hH)

/-- Partial derivative formula for `timeSumPotential T H` along a time-extended edge `(e, t)`. -/
theorem gradWithin_timeSumPotential_timeEdge (T : ℕ) {H : (Edge G → ℝ) → ℕ → ℝ}
    (hH : ∀ t : Fin T, ContDiffOn ℝ 1 (fun j ↦ H j (t.val + 1)) (orthant (Edge G)))
    {i : Edge (timeDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (timeDigraph G T)))
    (e : Edge G) (t : Fin T) :
    gradWithin (timeSumPotential T H) i (timeEdge e t) =
      gradWithin (fun j ↦ H j (t.val + 1)) (timeSlice i t) e := by
  have hsum := HasFDerivWithinAt.fun_sum (u := Finset.univ) fun s _ ↦
    ((hH s).differentiableOn one_ne_zero (timeSlice i s)
      (timeSlice_mem_orthant hi s)).hasFDerivWithinAt.comp i
      (timeSliceCLM (G := G) T s).hasFDerivAt.hasFDerivWithinAt
      fun _ hk ↦ timeSlice_mem_orthant hk s
  rw [gradWithin_apply, partialDerivWithin_def,
    show timeSumPotential T H =
      fun k ↦ ∑ s : Fin T, ((fun j ↦ H j (s.val + 1)) ∘ timeSliceCLM (G := G) T s) k from rfl,
    hsum.fderivWithin (uniqueDiffOn_orthant _ i hi), FunLike.coe_sum, Finset.sum_apply]
  have hslice_eq : ∀ s : Fin T, timeSliceCLM (G := G) T s (basisVec (timeEdge e t)) =
      if s = t then basisVec e else 0 := fun s ↦ by
    ext e'; simp only [timeSliceCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    by_cases hs : s = t
    · subst hs; simp only [↓reduceIte]; by_cases he : e' = e
      · subst he; simp
      · have hne : timeEdge e' s ≠ timeEdge e s := fun h ↦ he <| congrArg Prod.fst <|
          (timeEdgeEquiv G T).symm.injective (a₁ := (e', s)) (a₂ := (e, s)) h
        rw [basisVec_apply_of_ne hne, basisVec_apply_of_ne he]
    · simp only [hs, ↓reduceIte, Pi.zero_apply]
      exact basisVec_apply_of_ne fun h ↦ hs <| congrArg Prod.snd <|
        (timeEdgeEquiv G T).symm.injective (a₁ := (e', s)) (a₂ := (e, t)) h
  rw [Finset.sum_eq_single t (fun s _ hs ↦ by simp [ContinuousLinearMap.comp_apply, hslice_eq, hs])
    (fun h ↦ absurd (Finset.mem_univ t) h)]
  simp [ContinuousLinearMap.comp_apply, hslice_eq t, gradWithin_apply, partialDerivWithin_def]

/-- Gradient of `depositTimeSumPotential T H` along an embedded time edge `(e, t)`. -/
theorem gradWithin_depositTimeSumPotential_toDeposit (T : ℕ) {H : (Edge G → ℝ) → ℕ → ℝ}
    (hH : ∀ t : Fin T, ContDiffOn ℝ 1 (fun j ↦ H j (t.val + 1)) (orthant (Edge G)))
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T)))
    (e : Edge G) (t : Fin T) :
    gradWithin (depositTimeSumPotential T H) i (timeEdge e t).toDeposit =
      gradWithin (fun j ↦ H j (t.val + 1)) (depositTimeSlice i t) e := by
  have hi' : depositEdgeRestrict T i ∈ orthant (Edge (timeDigraph G T)) := fun e' ↦ hi e'.toDeposit
  rw [depositTimeSumPotential_def,
    gradWithin_depositPotentialExt_toDeposit T (contDiffOn_timeSumPotential T hH) hi (timeEdge e t),
    gradWithin_timeSumPotential_timeEdge T hH hi' e t, depositTimeSlice_def]

/-- Gradient of `depositTimeSumPotential T H` vanishes on every deposit edge. -/
theorem gradWithin_depositTimeSumPotential_depositEdge (T : ℕ) {H : (Edge G → ℝ) → ℕ → ℝ}
    (hH : ∀ t : Fin T, ContDiffOn ℝ 1 (fun j ↦ H j (t.val + 1)) (orthant (Edge G)))
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T)))
    (x : V) (t : Fin T) :
    gradWithin (depositTimeSumPotential T H) i (depositEdge G T x t) = 0 :=
  gradWithin_depositPotentialExt_depositEdge T (contDiffOn_timeSumPotential T hH) hi x t

end TimeSeparableCalculus
end TimeSeparablePotentials

/-! ### 2. Section 4.1 Affine KKT Conditions and Specializations -/

section TimeProjections
variable {V : Type*}

private lemma sum_mul_basisVec_zero {α β : Type*} [Fintype α] (g : α → β) (v : α → ℝ) (b : β)
    (hne : ∀ a, b ≠ g a) : ∑ a : α, v a * basisVec b (g a) = 0 :=
  Finset.sum_eq_zero fun a _ ↦ by rw [basisVec_apply_of_ne (hne a).symm, mul_zero]
private lemma sum_mul_basisVec_eq {α β : Type*} [Fintype α] (g : α → β)
    (hg : Function.Injective g) (v : α → ℝ) (a₀ : α) :
    ∑ a : α, v a * basisVec (g a₀) (g a) = v a₀ := by
  classical
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by rw [basisVec_apply_of_ne (hg.ne ha), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ a₀) h), basisVec_apply_self, mul_one]
private lemma fin_zero_or_succ {T : ℕ} (t : Fin (T + 1)) : t = 0 ∨ ∃ s : Fin T, t = s.succ :=
  Fin.cases (Or.inl rfl) (fun s ↦ Or.inr ⟨s, rfl⟩) t
private lemma linAdjoint_eq_of_sum_mul {α β : Type*} [Fintype α] [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v : β → ℝ) (w : α → ℝ)
    (h : ∀ f : α → ℝ, ∑ j : β, v j * A f j = ∑ x : α, w x * f x) : linAdjoint A v = w := by
  classical
  ext x; have hx := h (basisVec x); rw [sum_mul_eq_sum_linAdjoint_mul] at hx
  have hs : ∀ g : α → ℝ, ∑ y : α, g y * basisVec x y = g x := fun g ↦ by
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by rw [basisVec_apply_of_ne hy, mul_zero])
      (fun h' ↦ absurd (Finset.mem_univ x) h'), basisVec_apply_self, mul_one]
  rwa [hs, hs] at hx

/-- Initial-time projection `π[1_{N × {0}} f](x) = f(x, 0)`. -/
def timeZeroProj (T : ℕ) (f : V × Fin (T + 1) → ℝ) (x : V) : ℝ := f (x, 0)
theorem timeZeroProj_def (T : ℕ) (f : V × Fin (T + 1) → ℝ) :
    timeZeroProj T f = fun x ↦ f (x, 0) := rfl
@[simp, grind =] theorem timeZeroProj_apply (T : ℕ) (f : V × Fin (T + 1) → ℝ) (x : V) :
    timeZeroProj T f x = f (x, 0) := rfl
@[simp, grind =] theorem timeZeroProj_zero (T : ℕ) : timeZeroProj (V := V) T 0 = 0 := rfl
@[simp, grind =] theorem timeZeroProj_add (T : ℕ) (f₁ f₂ : V × Fin (T + 1) → ℝ) :
    timeZeroProj T (f₁ + f₂) = timeZeroProj T f₁ + timeZeroProj T f₂ := rfl
@[simp, grind =] theorem timeZeroProj_smul (T : ℕ) (c : ℝ) (f : V × Fin (T + 1) → ℝ) :
    timeZeroProj T (c • f) = c • timeZeroProj T f := rfl
@[simp, grind =] theorem timeZeroProj_sub (T : ℕ) (f₁ f₂ : V × Fin (T + 1) → ℝ) :
    timeZeroProj T (f₁ - f₂) = timeZeroProj T f₁ - timeZeroProj T f₂ := rfl

/-- Positive-time projection `π[1_{N × {1,...,T}} f](x) = ∑_{t : Fin T} f(x, t.succ)`. -/
def timePosProj (T : ℕ) (f : V × Fin (T + 1) → ℝ) (x : V) : ℝ := ∑ t : Fin T, f (x, t.succ)
theorem timePosProj_def (T : ℕ) (f : V × Fin (T + 1) → ℝ) :
    timePosProj T f = fun x ↦ ∑ t : Fin T, f (x, t.succ) := rfl
@[simp, grind =] theorem timePosProj_apply (T : ℕ) (f : V × Fin (T + 1) → ℝ) (x : V) :
    timePosProj T f x = ∑ t : Fin T, f (x, t.succ) := rfl
@[simp, grind =] theorem timePosProj_zero (T : ℕ) : timePosProj (V := V) T 0 = 0 := by ext; simp
@[simp, grind =] theorem timePosProj_add (T : ℕ) (f₁ f₂ : V × Fin (T + 1) → ℝ) :
    timePosProj T (f₁ + f₂) = timePosProj T f₁ + timePosProj T f₂ := by
  ext; simp [Finset.sum_add_distrib]
@[simp, grind =] theorem timePosProj_smul (T : ℕ) (c : ℝ) (f : V × Fin (T + 1) → ℝ) :
    timePosProj T (c • f) = c • timePosProj T f := by ext; simp [Finset.mul_sum]
@[simp, grind =] theorem timePosProj_sub (T : ℕ) (f₁ f₂ : V × Fin (T + 1) → ℝ) :
    timePosProj T (f₁ - f₂) = timePosProj T f₁ - timePosProj T f₂ := by
  ext; simp [Finset.sum_sub_distrib]

/-- Decomposition `timeProjDiv T f = timeZeroProj T f + timePosProj T f`. -/
theorem timeProjDiv_eq_timeZeroProj_add_timePosProj (T : ℕ) (f : V × Fin (T + 1) → ℝ) (x : V) :
    timeProjDiv T f x = timeZeroProj T f x + timePosProj T f x :=
  Fin.sum_univ_succ fun t ↦ f (x, t)

/-- Affine coupling constraint set `S = {(μ, ν) | A₁₋ μ + A₁₊ ν = b₁ ∧ b₂ ≤ A₂₋ μ + A₂₊ ν}`
(Section 4.1, line 1570). -/
def affineCouplingSet {ι₁ ι₂ : Type*} (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ) : Set ((V → ℝ) × (V → ℝ)) :=
  {p | A₁neg p.1 + A₁pos p.2 = b₁ ∧ b₂ ≤ A₂neg p.1 + A₂pos p.2}
theorem affineCouplingSet_def {ι₁ ι₂ : Type*} (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ))
    (b₁ : ι₁ → ℝ) (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ) :
    affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂ =
      {p | A₁neg p.1 + A₁pos p.2 = b₁ ∧ b₂ ≤ A₂neg p.1 + A₂pos p.2} := rfl
@[simp, grind =] theorem mem_affineCouplingSet_iff {ι₁ ι₂ : Type*}
    {A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)} {b₁ : ι₁ → ℝ}
    {A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)} {b₂ : ι₂ → ℝ} {p : (V → ℝ) × (V → ℝ)} :
    p ∈ affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂ ↔
      A₁neg p.1 + A₁pos p.2 = b₁ ∧ b₂ ≤ A₂neg p.1 + A₂pos p.2 := Iff.rfl

private lemma timeProjDiv_parts_of_sign {T : ℕ} {f : V × Fin (T + 1) → ℝ}
    (h0 : ∀ x : V, 0 ≤ f (x, 0)) (h1 : ∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) :
    timeProjDiv T (f⁺) = timeZeroProj T f ∧ timeProjDiv T (f⁻) = -timePosProj T f := by
  constructor <;> ext x
  · rw [timeProjDiv_apply, Fin.sum_univ_succ, Pi.posPart_apply, posPart_eq_self.2 (h0 x),
      Finset.sum_eq_zero (fun t _ ↦ by rw [Pi.posPart_apply, posPart_eq_zero.2 (h1 x t)]),
      add_zero, timeZeroProj_apply]
  · rw [timeProjDiv_apply, Fin.sum_univ_succ, Pi.negPart_apply, negPart_eq_zero.2 (h0 x), zero_add,
      Pi.neg_apply, timePosProj_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Pi.negPart_apply, negPart_eq_neg.2 (h1 x t)]

/-- Affine representation of `dynamicMSet T (affineCouplingSet ...)` (Section 4.1, lines
1573–1579). -/
theorem dynamicMSet_affine_eq {ι₁ ι₂ : Type*} (T : ℕ)
    (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ) :
    dynamicMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂) =
      {f : V × Fin (T + 1) → ℝ |
        (∀ x : V, 0 ≤ f (x, 0)) ∧ (∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) ∧
        A₁neg (timeZeroProj T f) - A₁pos (timePosProj T f) = b₁ ∧
        b₂ ≤ A₂neg (timeZeroProj T f) - A₂pos (timePosProj T f)} := by
  ext f; rw [mem_dynamicMSet_iff, mem_affineCouplingSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf0, hf1, h1, h2⟩
    have h0' : ∀ x : V, 0 ≤ f (x, 0) := fun x ↦ hf0 x 0 rfl
    have h1' : ∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0 := fun x t ↦ hf1 x t.succ (by simp)
    obtain ⟨hp, hn⟩ := timeProjDiv_parts_of_sign h0' h1'; dsimp only at h1 h2
    rw [hp, hn, map_neg, ← sub_eq_add_neg] at h1 h2; exact ⟨h0', h1', h1, h2⟩
  · rintro ⟨h0', h1', h1, h2⟩
    obtain ⟨hp, hn⟩ := timeProjDiv_parts_of_sign h0' h1'
    refine ⟨fun x t ht ↦ ?_, fun x t ht ↦ ?_, ?_, ?_⟩
    · rcases fin_zero_or_succ t with rfl | ⟨s, rfl⟩ <;> [exact h0' x; simp at ht]
    · rcases fin_zero_or_succ t with rfl | ⟨s, rfl⟩ <;> [simp at ht; exact h1' x s]
    · dsimp only; rwa [hp, hn, map_neg, ← sub_eq_add_neg]
    · dsimp only; rwa [hp, hn, map_neg, ← sub_eq_add_neg]

private def timeZeroProjLM (T : ℕ) : (V × Fin (T + 1) → ℝ) →ₗ[ℝ] (V → ℝ) :=
  ⟨⟨timeZeroProj T, timeZeroProj_add T⟩, timeZeroProj_smul T⟩
private def timePosProjLM (T : ℕ) : (V × Fin (T + 1) → ℝ) →ₗ[ℝ] (V → ℝ) :=
  ⟨⟨timePosProj T, timePosProj_add T⟩, timePosProj_smul T⟩
private def dynAffA₁ {ι₁ : Type*} (T : ℕ) (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) :
    (V × Fin (T + 1) → ℝ) →ₗ[ℝ] (ι₁ → ℝ) :=
  A₁neg.comp (timeZeroProjLM T) - A₁pos.comp (timePosProjLM T)
private def dynAffA₂ {ι₂ : Type*} (T : ℕ) (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) :
    (V × Fin (T + 1) → ℝ) →ₗ[ℝ] ((ι₂ ⊕ (V ⊕ (V × Fin T))) → ℝ) :=
  ⟨⟨fun f ↦ Sum.elim (A₂neg (timeZeroProj T f) - A₂pos (timePosProj T f))
      (Sum.elim (fun x ↦ f (x, 0)) (fun p ↦ -f (p.1, p.2.succ))),
    fun _ _ ↦ by ext (j | x | p) <;> simp [Pi.add_apply] <;> ring⟩,
    fun _ _ ↦ by
      ext (j | x | p) <;> [skip; rfl; simp [Pi.smul_apply, smul_eq_mul]]
      simp [Pi.smul_apply, smul_eq_mul]; ring⟩

private lemma dynAff_set_eq {ι₁ ι₂ : Type*} (T : ℕ)
    (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ) :
    {f : V × Fin (T + 1) → ℝ | dynAffA₁ T A₁neg A₁pos f = b₁ ∧
        Sum.elim b₂ (0 : V ⊕ (V × Fin T) → ℝ) ≤ dynAffA₂ T A₂neg A₂pos f} =
      dynamicMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂) := by
  rw [dynamicMSet_affine_eq]; ext f; simp only [Set.mem_ofPred_eq, dynAffA₁, dynAffA₂,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.le_def,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_nonneg, Prod.forall]
  exact ⟨fun ⟨h1, h2, h0, hp⟩ ↦ ⟨h0, hp, h1, h2⟩, fun ⟨h0, hp, h1, h2⟩ ↦ ⟨h1, h2, h0, hp⟩⟩

private lemma sum_mul_timeZero_sub_timePos [Fintype V] {ι : Type*} [Fintype ι] (T : ℕ)
    (Bneg Bpos : (V → ℝ) →ₗ[ℝ] (ι → ℝ)) (w : ι → ℝ) (f : V × Fin (T + 1) → ℝ) :
    ∑ j, w j * (Bneg (timeZeroProj T f) j - Bpos (timePosProj T f) j) =
      (∑ x, linAdjoint Bneg w x * f (x, 0)) -
        ∑ x, ∑ t : Fin T, linAdjoint Bpos w x * f (x, t.succ) := by
  have hs : ∑ j, w j * (Bneg (timeZeroProj T f) j - Bpos (timePosProj T f) j) =
      (∑ j, w j * Bneg (timeZeroProj T f) j) - ∑ j, w j * Bpos (timePosProj T f) j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs, sum_mul_eq_sum_linAdjoint_mul, sum_mul_eq_sum_linAdjoint_mul]; congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [timePosProj_apply, Finset.mul_sum]

private lemma linAdjoint_dynAff_eq [Fintype V] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (T : ℕ)
    (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ))
    (u₁ : ι₁ → ℝ) (v₂ : ι₂ ⊕ (V ⊕ (V × Fin T)) → ℝ) :
    let u₂ : ι₂ → ℝ := fun j ↦ v₂ (Sum.inl j)
    let u_neg : V → ℝ := linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂
    let u_pos : V → ℝ := linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂
    let u : V × Fin (T + 1) → ℝ :=
      linAdjoint (dynAffA₁ T A₁neg A₁pos) u₁ - linAdjoint (dynAffA₂ T A₂neg A₂pos) v₂
    (∀ x : V, u (x, 0) = u_neg x - v₂ (Sum.inr (Sum.inl x))) ∧
    (∀ x : V, ∀ t : Fin T, u (x, t.succ) = -u_pos x + v₂ (Sum.inr (Sum.inr (x, t)))) := by
  intro u₂ u_neg u_pos u
  have hA₁ : linAdjoint (dynAffA₁ T A₁neg A₁pos) u₁ =
      fun p ↦ Fin.cases (linAdjoint A₁neg u₁ p.1) (fun _ ↦ -linAdjoint A₁pos u₁ p.1) p.2 := by
    refine linAdjoint_eq_of_sum_mul _ _ _ fun f ↦ ?_
    change ∑ j, u₁ j * (A₁neg (timeZeroProj T f) j - A₁pos (timePosProj T f) j) = _
    rw [sum_mul_timeZero_sub_timePos, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Fin.sum_univ_succ]; simp [Finset.sum_neg_distrib, sub_eq_add_neg]
  have hA₂ : linAdjoint (dynAffA₂ T A₂neg A₂pos) v₂ = fun p ↦ Fin.cases
      (linAdjoint A₂neg u₂ p.1 + v₂ (Sum.inr (Sum.inl p.1)))
      (fun t ↦ -linAdjoint A₂pos u₂ p.1 - v₂ (Sum.inr (Sum.inr (p.1, t)))) p.2 := by
    refine linAdjoint_eq_of_sum_mul _ _ _ fun f ↦ ?_
    have hL : ∑ j : ι₂, v₂ (Sum.inl j) * dynAffA₂ T A₂neg A₂pos f (Sum.inl j) =
        ∑ j, u₂ j * (A₂neg (timeZeroProj T f) j - A₂pos (timePosProj T f) j) := rfl
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, hL,
      sum_mul_timeZero_sub_timePos, Fintype.sum_prod_type, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.sum_univ_succ]; simp only [dynAffA₂, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
      Sum.elim_inl, Fin.cases_zero, Fin.cases_succ, sub_mul, neg_mul, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  refine ⟨fun x ↦ ?_, fun x t ↦ ?_⟩ <;>
    simp only [u, u_neg, u_pos, Pi.sub_apply, hA₁, hA₂, Fin.cases_zero, Fin.cases_succ] <;> ring

/-- First-order KKT necessity for the affine dynamic Beckmann problem on `G^T` (`eq:main_long`,
Section 4.1, lines 1580–1589). -/
theorem dynamic_kkt_long_necessity [Fintype V] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G : Digraph V} (T : ℕ) (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {iStar : Edge (timeDigraph G T) → ℝ}
    (hi : iStar ∈ BeckmannMinimizers (timeDigraph G T)
      (dynamicMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂)) H) :
    ∃ (u : V × Fin (T + 1) → ℝ) (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ),
      let u_neg : V → ℝ := linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂
      let u_pos : V → ℝ := linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂
      (∀ e : Edge (timeDigraph G T), min (iStar e) (gradWithin H iStar e - gradNode u e) = 0) ∧
      (∀ x : V, min (divFlow iStar (x, 0)) (timeProjTranspose T u_neg (x, 0) - u (x, 0)) = 0) ∧
      (∀ x : V, ∀ t : Fin T, min (-divFlow iStar (x, t.succ))
        (u (x, t.succ) + timeProjTranspose T u_pos (x, t.succ)) = 0) ∧
      (∀ j : ι₂, min ((A₂neg (timeZeroProj T (divFlow iStar)) -
        A₂pos (timePosProj T (divFlow iStar))) j - b₂ j) (u₂ j) = 0) ∧
      A₁neg (timeZeroProj T (divFlow iStar)) - A₁pos (timePosProj T (divFlow iStar)) = b₁ := by
  rw [← dynAff_set_eq] at hi
  obtain ⟨u₁, v₂, hconst, hcomp, heq⟩ := beckmann_kkt_necessity (dynAffA₁ T A₁neg A₁pos)
    (dynAffA₂ T A₂neg A₂pos) b₁ (Sum.elim b₂ (0 : V ⊕ (V × Fin T) → ℝ)) hH hi
  obtain ⟨hu0, hu1⟩ := linAdjoint_dynAff_eq T A₁neg A₁pos A₂neg A₂pos u₁ v₂
  refine ⟨linAdjoint (dynAffA₁ T A₁neg A₁pos) u₁ - linAdjoint (dynAffA₂ T A₂neg A₂pos) v₂,
    u₁, fun j ↦ v₂ (.inl j), hconst, fun x ↦ ?_, fun x t ↦ ?_, fun j ↦ ?_, heq⟩
  · have hc := hcomp (.inr (.inl x))
    simp only [dynAffA₂, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Sum.elim_inl,
      Pi.zero_apply, sub_zero] at hc
    rwa [timeProjTranspose_apply, show (linAdjoint A₁neg u₁ - linAdjoint A₂neg fun j ↦
      v₂ (.inl j)) x - (linAdjoint (dynAffA₁ T A₁neg A₁pos) u₁ -
      linAdjoint (dynAffA₂ T A₂neg A₂pos) v₂) (x, 0) = v₂ (.inr (.inl x)) by linarith [hu0 x]]
  · have hc := hcomp (.inr (.inr (x, t)))
    simp only [dynAffA₂, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply,
      sub_zero] at hc
    rwa [timeProjTranspose_apply, show (linAdjoint (dynAffA₁ T A₁neg A₁pos) u₁ -
      linAdjoint (dynAffA₂ T A₂neg A₂pos) v₂) (x, t.succ) +
      (linAdjoint A₁pos u₁ - linAdjoint A₂pos fun j ↦ v₂ (.inl j)) x =
      v₂ (.inr (.inr (x, t))) by linarith [hu1 x t]]
  · simpa [dynAffA₂] using hcomp (.inl j)

/-- Convex KKT sufficiency for the affine dynamic Beckmann problem on `G^T` (`eq:main_long`,
Section 4.1, lines 1580–1589). -/
theorem dynamic_kkt_long_sufficiency_of_convex [Fintype V] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {G : Digraph V} (T : ℕ) (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    (hconv : ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H)
    {i : Edge (timeDigraph G T) → ℝ} (u : V × Fin (T + 1) → ℝ) (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ)
    (hconst : ∀ e : Edge (timeDigraph G T), min (i e) (gradWithin H i e - gradNode u e) = 0)
    (hzero : ∀ x : V, min (divFlow i (x, 0))
      (timeProjTranspose T (linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂) (x, 0) - u (x, 0)) = 0)
    (hpos : ∀ x : V, ∀ t : Fin T, min (-divFlow i (x, t.succ))
      (u (x, t.succ) + timeProjTranspose T (linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂)
        (x, t.succ)) = 0)
    (hcomp : ∀ j : ι₂, min ((A₂neg (timeZeroProj T (divFlow i)) -
      A₂pos (timePosProj T (divFlow i))) j - b₂ j) (u₂ j) = 0)
    (heq : A₁neg (timeZeroProj T (divFlow i)) - A₁pos (timePosProj T (divFlow i)) = b₁) :
    i ∈ BeckmannMinimizers (timeDigraph G T)
      (dynamicMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂)) H := by
  rw [← dynAff_set_eq]
  let u_neg : V → ℝ := linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂
  let u_pos : V → ℝ := linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂
  let v₂ : ι₂ ⊕ (V ⊕ (V × Fin T)) → ℝ := Sum.elim u₂
    (Sum.elim (fun x ↦ u_neg x - u (x, 0)) (fun p ↦ u (p.1, p.2.succ) + u_pos p.1))
  have hu_eq : linAdjoint (dynAffA₁ T A₁neg A₁pos) u₁ - linAdjoint (dynAffA₂ T A₂neg A₂pos) v₂ =
      u := by
    obtain ⟨hu0, hu1⟩ := linAdjoint_dynAff_eq T A₁neg A₁pos A₂neg A₂pos u₁ v₂
    ext ⟨x, t⟩; rcases fin_zero_or_succ t with rfl | ⟨s, rfl⟩
    · have h := hu0 x; dsimp only [v₂, Sum.elim_inl, Sum.elim_inr, u_neg] at h ⊢; linarith
    · have h := hu1 x s; dsimp only [v₂, Sum.elim_inl, Sum.elim_inr, u_pos] at h ⊢; linarith
  refine beckmann_kkt_sufficiency_of_convex (dynAffA₁ T A₁neg A₁pos) (dynAffA₂ T A₂neg A₂pos) b₁
    (Sum.elim b₂ (0 : V ⊕ (V × Fin T) → ℝ)) hH hconv u₁ v₂ (by rw [hu_eq]; exact hconst) ?_ heq
  rintro (j | x | ⟨x, t⟩)
  · simpa [dynAffA₂, v₂] using hcomp j
  · simpa [dynAffA₂, v₂, u_neg, timeProjTranspose_apply] using hzero x
  · simpa [dynAffA₂, v₂, u_pos, timeProjTranspose_apply] using hpos x t

/-! #### 2.1. Dynamic Long-Term Problem (`eq:long_term1`, Section 4.1.1) -/

/-- Dynamic long-term divergence constraint set `M` (Section 4.1.1, lines 1625–1631). -/
def dynamicLongTermMSet (T : ℕ) (μ ν : V → ℝ) : Set (V × Fin (T + 1) → ℝ) :=
  {f : V × Fin (T + 1) → ℝ |
    (∀ x : V, 0 ≤ f (x, 0)) ∧ (∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) ∧
    timeZeroProj T f = μ ∧ timePosProj T f = -ν}
theorem dynamicLongTermMSet_def (T : ℕ) (μ ν : V → ℝ) :
    dynamicLongTermMSet T μ ν = {f : V × Fin (T + 1) → ℝ |
      (∀ x : V, 0 ≤ f (x, 0)) ∧ (∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) ∧
      timeZeroProj T f = μ ∧ timePosProj T f = -ν} := rfl
@[simp, grind =] theorem mem_dynamicLongTermMSet_iff (T : ℕ) (μ ν : V → ℝ)
    {f : V × Fin (T + 1) → ℝ} :
    f ∈ dynamicLongTermMSet T μ ν ↔
      (∀ x : V, 0 ≤ f (x, 0)) ∧ (∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) ∧
      timeZeroProj T f = μ ∧ timePosProj T f = -ν := Iff.rfl

private def longTermA₁neg : (V → ℝ) →ₗ[ℝ] (V ⊕ V → ℝ) :=
  ⟨⟨fun μ ↦ Sum.elim μ 0, fun _ _ ↦ by ext (x | x) <;> simp⟩, fun _ _ ↦ by ext (x | x) <;> simp⟩
private def longTermA₁pos : (V → ℝ) →ₗ[ℝ] (V ⊕ V → ℝ) :=
  ⟨⟨fun ν ↦ Sum.elim 0 ν, fun _ _ ↦ by ext (x | x) <;> simp⟩, fun _ _ ↦ by ext (x | x) <;> simp⟩

private lemma dynamicLongTermMSet_eq_affine (T : ℕ) (μ ν : V → ℝ) :
    dynamicLongTermMSet T μ ν =
      dynamicMSet T (affineCouplingSet longTermA₁neg longTermA₁pos (Sum.elim μ ν)
        (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) 0) := by
  rw [dynamicMSet_affine_eq]; ext f; simp only [mem_dynamicLongTermMSet_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨h0, h1⟩ ↦
    ⟨by ext (x | x) <;> simp [longTermA₁neg, longTermA₁pos, h0, h1], fun j ↦ j.elim⟩,
    fun ⟨heq, _⟩ ↦ ⟨funext fun x ↦ by
        simpa [longTermA₁neg, longTermA₁pos] using congr_fun heq (.inl x),
      funext fun x ↦ by
        have h := congr_fun heq (Sum.inr x)
        simp only [Pi.sub_apply, longTermA₁neg, longTermA₁pos, LinearMap.coe_mk, AddHom.coe_mk,
          Sum.elim_inr, Pi.zero_apply, zero_sub] at h
        rw [Pi.neg_apply]; linarith⟩⟩

private lemma linAdjoint_longTermA₁ [Fintype V] (u₁ : V ⊕ V → ℝ) :
    linAdjoint longTermA₁neg u₁ = (fun x ↦ u₁ (.inl x)) ∧
    linAdjoint longTermA₁pos u₁ = (fun x ↦ u₁ (.inr x)) := by
  constructor <;> ext x <;> rw [linAdjoint_apply, Fintype.sum_sum_type]
  · simp only [longTermA₁neg, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact sum_mul_basisVec_eq id Function.injective_id (fun y ↦ u₁ (.inl y)) x
  · simp only [longTermA₁pos, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact sum_mul_basisVec_eq id Function.injective_id (fun y ↦ u₁ (.inr y)) x

/-- First-order KKT necessity for the dynamic long-term problem (`eq:long_term1`,
lines 1633–1641). -/
theorem dynamic_long_term_kkt_necessity [Fintype V] {G : Digraph V} (T : ℕ) (μ ν : V → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {iStar : Edge (timeDigraph G T) → ℝ}
    (hi : iStar ∈ BeckmannMinimizers (timeDigraph G T) (dynamicLongTermMSet T μ ν) H) :
    ∃ (u : V × Fin (T + 1) → ℝ) (u_neg u_pos : V → ℝ),
      (∀ e : Edge (timeDigraph G T), min (iStar e) (gradWithin H iStar e - gradNode u e) = 0) ∧
      (∀ x : V, min (divFlow iStar (x, 0)) (timeProjTranspose T u_neg (x, 0) - u (x, 0)) = 0) ∧
      (∀ x : V, ∀ t : Fin T, min (-divFlow iStar (x, t.succ))
        (u (x, t.succ) + timeProjTranspose T u_pos (x, t.succ)) = 0) ∧
      (∀ x : V, divFlow iStar (x, 0) = μ x) ∧
      timePosProj T (divFlow iStar) = -ν := by
  rw [dynamicLongTermMSet_eq_affine] at hi
  obtain ⟨u, u₁, u₂, hc, h0, h1, _, heq⟩ := dynamic_kkt_long_necessity T longTermA₁neg
    longTermA₁pos (Sum.elim μ ν) (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ)
    0 hH hi
  obtain ⟨hln, hlp⟩ := linAdjoint_longTermA₁ u₁
  have hz0 : linAdjoint (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) u₂ = 0 := by ext; simp
  rw [hln, hz0, sub_zero] at h0; rw [hlp, hz0, sub_zero] at h1
  refine ⟨u, fun x ↦ u₁ (.inl x), fun x ↦ u₁ (.inr x), hc, h0, h1, fun x ↦ ?_,
    funext fun x ↦ ?_⟩
  · simpa [longTermA₁neg, longTermA₁pos] using congr_fun heq (.inl x)
  · have h := congr_fun heq (.inr x)
    simp only [Pi.sub_apply, longTermA₁neg, longTermA₁pos, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inr, Pi.zero_apply, zero_sub] at h
    rw [Pi.neg_apply]; linarith

/-- Complete KKT characterization for the convex `C¹` dynamic long-term problem (`eq:long_term1`,
lines 1633–1641). -/
theorem dynamic_long_term_kkt_iff [Fintype V] {G : Digraph V} (T : ℕ) (μ ν : V → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    (hconv : ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H)
    (i : Edge (timeDigraph G T) → ℝ) :
    i ∈ BeckmannMinimizers (timeDigraph G T) (dynamicLongTermMSet T μ ν) H ↔
      ∃ (u : V × Fin (T + 1) → ℝ) (u_neg u_pos : V → ℝ),
        (∀ e : Edge (timeDigraph G T), min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        (∀ x : V, min (divFlow i (x, 0)) (timeProjTranspose T u_neg (x, 0) - u (x, 0)) = 0) ∧
        (∀ x : V, ∀ t : Fin T, min (-divFlow i (x, t.succ))
          (u (x, t.succ) + timeProjTranspose T u_pos (x, t.succ)) = 0) ∧
        (∀ x : V, divFlow i (x, 0) = μ x) ∧
        timePosProj T (divFlow i) = -ν := by
  refine ⟨dynamic_long_term_kkt_necessity T μ ν hH,
    fun ⟨u, u_neg, u_pos, hc, h0, h1, hμ, hν⟩ ↦ ?_⟩
  rw [dynamicLongTermMSet_eq_affine]
  obtain ⟨hln, hlp⟩ := linAdjoint_longTermA₁ (Sum.elim u_neg u_pos)
  have hz0 : linAdjoint (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) (0 : Empty → ℝ) = 0 := by ext; simp
  refine dynamic_kkt_long_sufficiency_of_convex T longTermA₁neg longTermA₁pos (Sum.elim μ ν)
    (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) 0 hH hconv u
    (Sum.elim u_neg u_pos) 0 hc (by simpa [hln, hz0] using h0) (by simpa [hlp, hz0] using h1)
    (fun j ↦ j.elim) ?_
  ext (x | x)
  · simpa [longTermA₁neg, longTermA₁pos] using hμ x
  · simp only [Pi.sub_apply, longTermA₁neg, longTermA₁pos, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inr, Pi.zero_apply, zero_sub, hν, Pi.neg_apply, neg_neg]

/-! #### 2.2. Dynamic Minimal-Time Mean Field Game (`eq:min_time_mfg`, Section 4.1.2) -/

/-- Dynamic minimal-time mean field game divergence set `M` (Section 4.1.2, lines 1647–1652). -/
def dynamicMinTimeMSet (T : ℕ) (μ : V → ℝ) (S : Set V) : Set (V × Fin (T + 1) → ℝ) :=
  {f : V × Fin (T + 1) → ℝ |
    (∀ x : V, 0 ≤ f (x, 0)) ∧ (∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) ∧
    timeZeroProj T f = μ ∧ ∀ x ∉ S, ∀ t : Fin T, f (x, t.succ) = 0}
theorem dynamicMinTimeMSet_def (T : ℕ) (μ : V → ℝ) (S : Set V) :
    dynamicMinTimeMSet T μ S = {f : V × Fin (T + 1) → ℝ |
      (∀ x : V, 0 ≤ f (x, 0)) ∧ (∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) ∧
      timeZeroProj T f = μ ∧ ∀ x ∉ S, ∀ t : Fin T, f (x, t.succ) = 0} := rfl
@[simp, grind =] theorem mem_dynamicMinTimeMSet_iff (T : ℕ) (μ : V → ℝ) (S : Set V)
    {f : V × Fin (T + 1) → ℝ} :
    f ∈ dynamicMinTimeMSet T μ S ↔
      (∀ x : V, 0 ≤ f (x, 0)) ∧ (∀ x : V, ∀ t : Fin T, f (x, t.succ) ≤ 0) ∧
      timeZeroProj T f = μ ∧ ∀ x ∉ S, ∀ t : Fin T, f (x, t.succ) = 0 := Iff.rfl

private def minTimeA₁ (T : ℕ) (S : Set V) :
    (V × Fin (T + 1) → ℝ) →ₗ[ℝ] (V ⊕ ({x : V // x ∉ S} × Fin T) → ℝ) :=
  ⟨⟨fun f ↦ Sum.elim (fun x ↦ f (x, 0)) (fun p ↦ f (p.1.1, p.2.succ)),
    fun _ _ ↦ by ext (x | p) <;> rfl⟩, fun _ _ ↦ by ext (x | p) <;> rfl⟩
private def minTimeA₂ (T : ℕ) (S : Set V) :
    (V × Fin (T + 1) → ℝ) →ₗ[ℝ] (V ⊕ ({x : V // x ∈ S} × Fin T) → ℝ) :=
  ⟨⟨fun f ↦ Sum.elim (fun x ↦ f (x, 0)) (fun p ↦ -f (p.1.1, p.2.succ)),
    fun _ _ ↦ by ext (x | p) <;> [rfl; (simp [Pi.add_apply]; ring)]⟩,
    fun _ _ ↦ by ext (x | p) <;> simp [Pi.smul_apply, smul_eq_mul]⟩

private lemma minTime_set_eq (T : ℕ) (μ : V → ℝ) (S : Set V) :
    {f : V × Fin (T + 1) → ℝ | minTimeA₁ T S f = Sum.elim μ 0 ∧
        (0 : V ⊕ ({x : V // x ∈ S} × Fin T) → ℝ) ≤ minTimeA₂ T S f} =
      dynamicMinTimeMSet T μ S := by
  ext f; simp only [Set.mem_ofPred_eq, mem_dynamicMinTimeMSet_iff, minTimeA₁, minTimeA₂,
    LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.le_def, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, neg_nonneg, Prod.forall, Subtype.forall, timeZeroProj_apply]
  refine ⟨fun ⟨⟨hμ, hns⟩, ⟨h0, hs⟩⟩ ↦ ⟨h0, fun x t ↦ ?_, hμ, hns⟩,
    fun ⟨h0, h1, hμ, hns⟩ ↦ ⟨⟨hμ, hns⟩, ⟨h0, fun x _ t ↦ h1 x t⟩⟩⟩
  by_cases hx : x ∈ S
  · exact hs x hx t
  · exact (hns x hx t).le

private lemma linAdjoint_minTime_eq [Fintype V] (T : ℕ) (S : Set V)
    [Fintype {x : V // x ∉ S}] [Fintype {x : V // x ∈ S}]
    (u₁ : V ⊕ ({x : V // x ∉ S} × Fin T) → ℝ)
    (u₂ : V ⊕ ({x : V // x ∈ S} × Fin T) → ℝ) :
    let u := linAdjoint (minTimeA₁ T S) u₁ - linAdjoint (minTimeA₂ T S) u₂
    (∀ x : V, u (x, 0) = u₁ (.inl x) - u₂ (.inl x)) ∧
    (∀ x : V, ∀ hx : x ∈ S, ∀ t : Fin T, u (x, t.succ) = u₂ (.inr (⟨x, hx⟩, t))) ∧
    (∀ x : V, ∀ hx : x ∉ S, ∀ t : Fin T, u (x, t.succ) = u₁ (.inr (⟨x, hx⟩, t))) := by
  classical
  intro u
  let w₁ : V × Fin (T + 1) → ℝ := fun p ↦ Fin.cases (u₁ (.inl p.1))
    (fun t ↦ if h : p.1 ∉ S then u₁ (.inr (⟨p.1, h⟩, t)) else 0) p.2
  let w₂ : V × Fin (T + 1) → ℝ := fun p ↦ Fin.cases (u₂ (.inl p.1))
    (fun t ↦ if h : p.1 ∈ S then -u₂ (.inr (⟨p.1, h⟩, t)) else 0) p.2
  have h1 : linAdjoint (minTimeA₁ T S) u₁ = w₁ := by
    refine linAdjoint_eq_of_sum_mul _ _ _ fun f ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_succ, w₁, Fin.cases_zero, Fin.cases_succ]
    rw [Finset.sum_add_distrib]; congr 1; symm
    rw [← (Equiv.sumCompl (· ∉ S)).sum_comp, Fintype.sum_sum_type, add_comm,
      Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero fun t _ ↦ by simp [x.2]), zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ by simp [minTimeA₁, x.2]
  have h2 : linAdjoint (minTimeA₂ T S) u₂ = w₂ := by
    refine linAdjoint_eq_of_sum_mul _ _ _ fun f ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_succ, w₂, Fin.cases_zero, Fin.cases_succ]
    rw [Finset.sum_add_distrib]; congr 1; symm
    rw [← (Equiv.sumCompl (· ∈ S)).sum_comp, Fintype.sum_sum_type, add_comm,
      Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero fun t _ ↦ by simp [x.2]), zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ by simp [minTimeA₂, x.2]
  refine ⟨fun x ↦ by simp [u, h1, h2, w₁, w₂],
    fun x hx t ↦ by simp [u, h1, h2, w₁, w₂, hx], fun x hx t ↦ by simp [u, h1, h2, w₁, w₂, hx]⟩

/-- Repaired first-order KKT necessity for the dynamic minimal-time mean field game
(`eq:min_time_mfg`, Section 4.1.2, lines 1645–1662), with `u_+ = 0` on `S × {1, ..., T}`. -/
theorem dynamic_min_time_mfg_kkt_necessity [Fintype V] {G : Digraph V} (T : ℕ) (μ : V → ℝ)
    (S : Set V) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {iStar : Edge (timeDigraph G T) → ℝ}
    (hi : iStar ∈ BeckmannMinimizers (timeDigraph G T) (dynamicMinTimeMSet T μ S) H) :
    ∃ (u : V × Fin (T + 1) → ℝ) (u_neg : V → ℝ),
      (∀ e : Edge (timeDigraph G T), min (iStar e) (gradWithin H iStar e - gradNode u e) = 0) ∧
      (∀ x : V, min (divFlow iStar (x, 0)) (timeProjTranspose T u_neg (x, 0) - u (x, 0)) = 0) ∧
      (∀ x ∈ S, ∀ t : Fin T, min (-divFlow iStar (x, t.succ)) (u (x, t.succ)) = 0) ∧
      (∀ x ∉ S, ∀ t : Fin T, divFlow iStar (x, t.succ) = 0) ∧
      (∀ x : V, divFlow iStar (x, 0) = μ x) := by
  classical
  let := Fintype.ofFinite {x : V // x ∉ S}; let := Fintype.ofFinite {x : V // x ∈ S}
  rw [← minTime_set_eq T μ S] at hi
  obtain ⟨u₁, u₂, hc, hcomp, heq⟩ := beckmann_kkt_necessity (minTimeA₁ T S) (minTimeA₂ T S)
    (Sum.elim μ 0) 0 hH hi
  obtain ⟨hu0, hus, _⟩ := linAdjoint_minTime_eq T S u₁ u₂
  refine ⟨linAdjoint (minTimeA₁ T S) u₁ - linAdjoint (minTimeA₂ T S) u₂,
    fun x ↦ u₁ (.inl x), hc, fun x ↦ ?_, fun x hx t ↦ ?_,
    fun x hx t ↦ congr_fun heq (.inr (⟨x, hx⟩, t)), fun x ↦ congr_fun heq (.inl x)⟩
  · have h := hcomp (.inl x); simp only [minTimeA₂, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Pi.zero_apply, sub_zero] at h
    rw [timeProjTranspose_apply, show u₁ (.inl x) - (linAdjoint (minTimeA₁ T S) u₁ -
        linAdjoint (minTimeA₂ T S) u₂) (x, 0) = u₂ (.inl x) by linarith [hu0 x]]; exact h
  · have h := hcomp (.inr (⟨x, hx⟩, t)); simp only [minTimeA₂, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inr, Pi.zero_apply, sub_zero] at h
    rw [hus x hx t]; exact h

/-- Complete repaired KKT characterization for the convex `C¹` dynamic minimal-time mean field
game (`eq:min_time_mfg`, Section 4.1.2, lines 1645–1662). -/
theorem dynamic_min_time_mfg_kkt_iff [Fintype V] {G : Digraph V} (T : ℕ) (μ : V → ℝ)
    (S : Set V) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    (hconv : ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H)
    (i : Edge (timeDigraph G T) → ℝ) :
    i ∈ BeckmannMinimizers (timeDigraph G T) (dynamicMinTimeMSet T μ S) H ↔
      ∃ (u : V × Fin (T + 1) → ℝ) (u_neg : V → ℝ),
        (∀ e : Edge (timeDigraph G T), min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        (∀ x : V, min (divFlow i (x, 0)) (timeProjTranspose T u_neg (x, 0) - u (x, 0)) = 0) ∧
        (∀ x ∈ S, ∀ t : Fin T, min (-divFlow i (x, t.succ)) (u (x, t.succ)) = 0) ∧
        (∀ x ∉ S, ∀ t : Fin T, divFlow i (x, t.succ) = 0) ∧
        (∀ x : V, divFlow i (x, 0) = μ x) := by
  classical
  refine ⟨dynamic_min_time_mfg_kkt_necessity T μ S hH, fun ⟨u, u_neg, hc, h0, hs, hns, hμ⟩ ↦ ?_⟩
  let := Fintype.ofFinite {x : V // x ∉ S}; let := Fintype.ofFinite {x : V // x ∈ S}
  rw [← minTime_set_eq T μ S]
  let u₁ : V ⊕ ({x : V // x ∉ S} × Fin T) → ℝ := Sum.elim u_neg fun p ↦ u (p.1.1, p.2.succ)
  let u₂ : V ⊕ ({x : V // x ∈ S} × Fin T) → ℝ :=
    Sum.elim (fun x ↦ u_neg x - u (x, 0)) fun p ↦ u (p.1.1, p.2.succ)
  have hu_eq : linAdjoint (minTimeA₁ T S) u₁ - linAdjoint (minTimeA₂ T S) u₂ = u := by
    obtain ⟨hu0, hus, huns⟩ := linAdjoint_minTime_eq T S u₁ u₂
    ext ⟨x, t⟩; rcases fin_zero_or_succ t with rfl | ⟨s, rfl⟩
    · simp only [hu0 x, u₁, u₂, Sum.elim_inl]; ring
    · by_cases hx : x ∈ S
      · simpa [u₂] using hus x hx s
      · simpa [u₁] using huns x hx s
  refine beckmann_kkt_sufficiency_of_convex (minTimeA₁ T S) (minTimeA₂ T S)
    (Sum.elim μ 0) 0 hH hconv u₁ u₂ (by rw [hu_eq]; exact hc) ?_ ?_
  · rintro (x | ⟨⟨x, hx⟩, t⟩)
    · simpa [minTimeA₂, u₂, timeProjTranspose_apply] using h0 x
    · simpa [minTimeA₂, u₂] using hs x hx t
  · ext (x | ⟨⟨x, hx⟩, t⟩) <;> [exact hμ x; exact hns x hx t]

private noncomputable def weightedQuadPot {V : Type*} [Fintype V] {G : Digraph V}
    (w : Edge G → ℝ) (i : Edge G → ℝ) : ℝ := ∑ e : Edge G, (w e / 2) * (i e) ^ 2
private lemma contDiffOn_weightedQuadPot {V : Type*} [Fintype V] {G : Digraph V}
    (w : Edge G → ℝ) : ContDiffOn ℝ 1 (weightedQuadPot w) (orthant (Edge G)) :=
  (ContDiff.sum fun e _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj e : (Edge G → ℝ) →L[ℝ] ℝ).contDiff.pow 2)).contDiffOn
private lemma convexOn_weightedQuadPot {V : Type*} [Fintype V] {G : Digraph V}
    {w : Edge G → ℝ} (hw : ∀ e, 0 ≤ w e) : ConvexOn ℝ (orthant (Edge G)) (weightedQuadPot w) := by
  refine ⟨convex_orthant _, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [weightedQuadPot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hsq : a * (a + b) * x e ^ 2 + b * (a + b) * y e ^ 2 - (a * x e + b * y e) ^ 2 =
      a * b * (x e - y e) ^ 2 := by ring
  rw [hab, mul_one, mul_one] at hsq
  nlinarith [hw e, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x e - y e))]
private lemma gradWithin_weightedQuadPot {V : Type*} [Fintype V] {G : Digraph V}
    (w : Edge G → ℝ) {i : Edge G → ℝ} (hi : i ∈ orthant (Edge G)) (e : Edge G) :
    gradWithin (weightedQuadPot w) i e = w e * i e := by
  have hd : HasFDerivAt (weightedQuadPot w) (∑ e' : Edge G,
      (w e' * i e') • (ContinuousLinearMap.proj e' : (Edge G → ℝ) →L[ℝ] ℝ)) i :=
    HasFDerivAt.fun_sum fun e' _ ↦ by
      let P : (Edge G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e'
      have heq : (w e' / 2) • (((2 : ℕ) • P i ^ (2 - 1)) • P) = (w e' * i e') • P := by
        ext v; simp only [smul_apply, P, ContinuousLinearMap.proj_apply, smul_eq_mul,
          nsmul_eq_mul]; ring
      exact heq ▸ ((P.hasFDerivAt (x := i)).pow 2).const_mul (w e' / 2)
  rw [gradWithin_apply, partialDerivWithin_def, hd.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_orthant (Edge G) i hi), FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single e (fun _ _ he' ↦ by
      simp [ContinuousLinearMap.proj_apply, basisVec_apply_of_ne he'])
    (fun h ↦ absurd (Finset.mem_univ e) h)]
  simp [ContinuousLinearMap.proj_apply, basisVec_apply_self]

private abbrev fin2PairGraph : Digraph (Fin 2) := ⟨fun x y ↦ x = 0 ∧ (y = 0 ∨ y = 1)⟩
private abbrev fin2PairE0 : Edge (timeDigraph fin2PairGraph 1) :=
  timeEdge (Edge.mk' (G := fin2PairGraph) (x := 0) (y := 0) ⟨rfl, Or.inl rfl⟩) 0
private abbrev fin2PairE1 : Edge (timeDigraph fin2PairGraph 1) :=
  timeEdge (Edge.mk' (G := fin2PairGraph) (x := 0) (y := 1) ⟨rfl, Or.inr rfl⟩) 0
private abbrev fin2PairW : Edge (timeDigraph fin2PairGraph 1) → ℝ :=
  fun e ↦ if e.dst.1 = 0 then 1 else 2
private lemma fin2Pair_ne : fin2PairE0 ≠ fin2PairE1 := fun h ↦ by
  have := congrArg (fun e : Edge (timeDigraph fin2PairGraph 1) ↦ e.dst.1) h
  norm_num [fin2PairE0, fin2PairE1] at this
private lemma fin2Pair_cases (e : Edge (timeDigraph fin2PairGraph 1)) :
    e = fin2PairE0 ∨ e = fin2PairE1 := by
  rcases e with ⟨⟨⟨x, t⟩, ⟨y, s⟩⟩, hadj⟩
  have ht : t.val + 1 = s.val := hadj.1
  have ht0 : t = 0 := Fin.ext (by have := s.isLt; simp; omega)
  have hs1 : s = 1 := Fin.ext (by have := s.isLt; simp; omega)
  rcases hadj.2.2 with hy | hy <;>
    [exact Or.inl (Edge.ext (Prod.ext hadj.2.1 ht0) (Prod.ext hy hs1));
     exact Or.inr (Edge.ext (Prod.ext hadj.2.1 ht0) (Prod.ext hy hs1))]
private lemma fin2Pair_pot_val (k : Edge (timeDigraph fin2PairGraph 1) → ℝ) :
    weightedQuadPot fin2PairW k = (1 / 2 : ℝ) * k fin2PairE0 ^ 2 + k fin2PairE1 ^ 2 := by
  have huniv : (Finset.univ : Finset (Edge (timeDigraph fin2PairGraph 1))) =
      {fin2PairE0, fin2PairE1} := by ext e; simp [fin2Pair_cases e]
  rw [weightedQuadPot, huniv, Finset.sum_pair fin2Pair_ne]
  norm_num [fin2PairW, fin2PairE0, fin2PairE1]

/-- Counterexample showing that the literal system `eq:min_time_mfg` (lines 1653–1658), where
`u_pos : V × Fin (T + 1) → ℝ` is an unconstrained multiplier, admits a non-minimizing solution for
a strictly convex `C¹` quadratic potential on `G = (Fin 2, {(0, 0), (0, 1)})`, `T = 1`,
`S = Set.univ`, `μ = basisVec 0`. -/
theorem min_time_mfg_literal_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (T : ℕ) (μ : V → ℝ) (S : Set V)
      (H : (Edge (timeDigraph G T) → ℝ) → ℝ) (i : Edge (timeDigraph G T) → ℝ),
      μ ∈ ProbDistSet V ∧ ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))) ∧
      ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H ∧
      i ∉ BeckmannMinimizers (timeDigraph G T) (dynamicMinTimeMSet T μ S) H ∧
      ∃ (u u_pos : V × Fin (T + 1) → ℝ) (u_neg : V → ℝ),
        (∀ e : Edge (timeDigraph G T), min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        (∀ x ∈ S, min (divFlow i (x, 0)) (timeProjTranspose T u_neg (x, 0) - u (x, 0)) = 0) ∧
        (∀ x ∈ S, ∀ t : Fin T, min (-divFlow i (x, t.succ))
          (u (x, t.succ) + u_pos (x, t.succ)) = 0) ∧
        (∀ x ∉ S, ∀ t : Fin T, divFlow i (x, t.succ) = 0) ∧
        (∀ x : V, divFlow i (x, 0) = μ x) := by
  let i : Edge (timeDigraph fin2PairGraph 1) → ℝ := fun e ↦ if e.dst.1 = 0 then 0 else 1
  let j : Edge (timeDigraph fin2PairGraph 1) → ℝ := fun e ↦ if e.dst.1 = 0 then 1 else 0
  have hdiv : ∀ (k : Edge (timeDigraph fin2PairGraph 1) → ℝ) (a b : ℝ),
      (∀ e, k e = if e.dst.1 = 0 then a else b) → 0 ≤ a → 0 ≤ b → a + b = 1 →
      divFlow k ∈ dynamicMinTimeMSet 1 (basisVec (0 : Fin 2)) Set.univ ∧
      ∀ x, divFlow k (x, 0) = basisVec (0 : Fin 2) x := by
    classical
    intro k a b hk ha hb hab
    have huniv : (Finset.univ : Finset (Edge (timeDigraph fin2PairGraph 1))) =
        {fin2PairE0, fin2PairE1} := by ext e; simp [fin2Pair_cases e]
    have hd : divFlow k (0, 0) = a + b ∧ divFlow k (1, 0) = 0 ∧
        divFlow k (0, 1) = -a ∧ divFlow k (1, 1) = -b := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [divFlow_def, huniv, Finset.sum_pair fin2Pair_ne,
        Finset.sum_pair fin2Pair_ne] <;> simp [hk, fin2PairE0, fin2PairE1]
    have hx : ∀ x, divFlow k (x, 0) = basisVec (0 : Fin 2) x := fun x ↦ by
      fin_cases x <;> simp [hd.1, hd.2.1, hab]
    refine ⟨?_, hx⟩
    rw [mem_dynamicMinTimeMSet_iff]
    refine ⟨fun x ↦ by fin_cases x <;> simp [hd.1, hd.2.1, hab],
      fun x t ↦ by fin_cases t; fin_cases x <;> simp [hd.2.2.1, hd.2.2.2, ha, hb],
      funext hx, fun x h ↦ absurd (Set.mem_univ x) h⟩
  have hnotmin : i ∉ BeckmannMinimizers (timeDigraph fin2PairGraph 1)
      (dynamicMinTimeMSet 1 (basisVec (0 : Fin 2)) Set.univ)
      (weightedQuadPot fin2PairW) := fun hmin ↦ by
    have hle : weightedQuadPot fin2PairW i ≤ weightedQuadPot fin2PairW j :=
      (mem_beckmannMinimizers_iff.1 hmin).2.2 ⟨fun e ↦ by dsimp only [j]; split_ifs <;> norm_num,
        (hdiv j 1 0 (fun _ ↦ rfl) (by norm_num) le_rfl (by norm_num)).1⟩
    rw [fin2Pair_pot_val, fin2Pair_pot_val] at hle; norm_num [i, j, fin2PairE0, fin2PairE1] at hle
  let u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 0 else if p.1 = 0 then 0 else 2
  have hi_div := hdiv i 0 1 (fun _ ↦ rfl) le_rfl (by norm_num) (by norm_num)
  refine ⟨Fin 2, inferInstance, fin2PairGraph, 1, basisVec 0, Set.univ,
    weightedQuadPot fin2PairW, i, basisVec_mem_probDistSet 0,
    contDiffOn_weightedQuadPot fin2PairW,
    convexOn_weightedQuadPot (fun e ↦ by dsimp only [fin2PairW]; split_ifs <;> norm_num),
    hnotmin, u, -u, fun x ↦ u (x, 0), fun e ↦ ?_, fun x _ ↦ ?_, fun x _ t ↦ ?_,
    fun x hx ↦ absurd (Set.mem_univ x) hx, hi_div.2⟩
  · have hi_orth : i ∈ orthant (Edge (timeDigraph fin2PairGraph 1)) := fun e' ↦ by
      dsimp only [i]; split_ifs <;> norm_num
    rw [gradWithin_weightedQuadPot fin2PairW hi_orth e, gradNode_def]
    rcases fin2Pair_cases e with rfl | rfl <;> norm_num [i, fin2PairW, u, fin2PairE0, fin2PairE1]
  · rw [timeProjTranspose_apply, hi_div.2 x, sub_self,
      min_eq_right ((basisVec_mem_probDistSet (0 : Fin 2)).1 x)]
  · have hm := (mem_dynamicMinTimeMSet_iff 1 (basisVec (0 : Fin 2)) Set.univ).1 hi_div.1
    simp [hm.2.1 x t]

end TimeProjections

/-! ### 3. Section 4.3 Constitutive Relations on `G^{T,ω}` (`thm:main`) -/

section DepositProjections
variable {V : Type*}

/-- Initial-time deposit projection `ι₀ᵀ[f](x) = f(x, 0)` (Section 4.3, line 1888). -/
def depositInitProj (T : ℕ) (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) (x : V) : ℝ := f (x, Sum.inl 0)
theorem depositInitProj_def (T : ℕ) (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositInitProj T f = fun x ↦ f (x, Sum.inl 0) := rfl
@[simp, grind =] theorem depositInitProj_apply (T : ℕ) (f : V × (Fin (T + 1) ⊕ Unit) → ℝ)
    (x : V) : depositInitProj T f x = f (x, Sum.inl 0) := rfl
@[simp, grind =] theorem depositInitProj_zero (T : ℕ) : depositInitProj (V := V) T 0 = 0 := rfl
@[simp, grind =] theorem depositInitProj_add (T : ℕ) (f₁ f₂ : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositInitProj T (f₁ + f₂) = depositInitProj T f₁ + depositInitProj T f₂ := rfl
@[simp, grind =] theorem depositInitProj_smul (T : ℕ) (c : ℝ)
    (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositInitProj T (c • f) = c • depositInitProj T f := rfl
@[simp, grind =] theorem depositInitProj_sub (T : ℕ) (f₁ f₂ : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositInitProj T (f₁ - f₂) = depositInitProj T f₁ - depositInitProj T f₂ := rfl

/-- Final-deposit projection `ι_ωᵀ[f](x) = f(x, ω)` (Section 4.3, line 1888). -/
def depositEndProj (T : ℕ) (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) (x : V) : ℝ := f (x, Sum.inr ())
theorem depositEndProj_def (T : ℕ) (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositEndProj T f = fun x ↦ f (x, Sum.inr ()) := rfl
@[simp, grind =] theorem depositEndProj_apply (T : ℕ) (f : V × (Fin (T + 1) ⊕ Unit) → ℝ)
    (x : V) : depositEndProj T f x = f (x, Sum.inr ()) := rfl
@[simp, grind =] theorem depositEndProj_zero (T : ℕ) : depositEndProj (V := V) T 0 = 0 := rfl
@[simp, grind =] theorem depositEndProj_add (T : ℕ) (f₁ f₂ : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositEndProj T (f₁ + f₂) = depositEndProj T f₁ + depositEndProj T f₂ := rfl
@[simp, grind =] theorem depositEndProj_smul (T : ℕ) (c : ℝ)
    (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositEndProj T (c • f) = c • depositEndProj T f := rfl
@[simp, grind =] theorem depositEndProj_sub (T : ℕ) (f₁ f₂ : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    depositEndProj T (f₁ - f₂) = depositEndProj T f₁ - depositEndProj T f₂ := rfl

private lemma sum_deposit_prod [Fintype V] (T : ℕ) (g : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    (∑ p : V × (Fin (T + 1) ⊕ Unit), g p) =
      ∑ x : V, ((∑ t : Fin (T + 1), g (x, Sum.inl t)) + g (x, Sum.inr ())) := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_sum_type]; congr 1; exact Fintype.sum_unique fun u : Unit ↦ g (x, Sum.inr u)

/-- Adjoint pairing `∑ x, v x * ι₀ᵀ[f](x) = ∑ p, ι₀[v](p) * f(p)`. -/
theorem sum_mul_depositInitProj [Fintype V] (T : ℕ) (v : V → ℝ)
    (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    ∑ x : V, v x * depositInitProj T f x =
      ∑ p : V × (Fin (T + 1) ⊕ Unit), depositInitInc T v p * f p := by
  rw [sum_deposit_prod]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [depositInitInc_inr, zero_mul, add_zero, Finset.sum_eq_single (0 : Fin (T + 1))
    (fun t _ ht ↦ by simp [ht]) (fun h ↦ absurd (Finset.mem_univ (0 : Fin (T + 1))) h)]; simp

/-- Adjoint pairing `∑ x, v x * ι_ωᵀ[f](x) = ∑ p, ι_ω[v](p) * f(p)`. -/
theorem sum_mul_depositEndProj [Fintype V] (T : ℕ) (v : V → ℝ)
    (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    ∑ x : V, v x * depositEndProj T f x =
      ∑ p : V × (Fin (T + 1) ⊕ Unit), depositEndInc T v p * f p := by
  rw [sum_deposit_prod]; exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- Affine characterization of `depositMSet T (affineCouplingSet ...)` (Section 4.3, lines
1893–1898). -/
theorem depositMSet_affine_eq {ι₁ ι₂ : Type*} (T : ℕ)
    (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ) :
    depositMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂) =
      {f : V × (Fin (T + 1) ⊕ Unit) → ℝ |
        (∀ x : V, ∀ t : Fin T, f (x, Sum.inl t.succ) = 0) ∧
        A₁neg (depositInitProj T f) - A₁pos (depositEndProj T f) = b₁ ∧
        b₂ ≤ A₂neg (depositInitProj T f) - A₂pos (depositEndProj T f)} := by
  ext f; rw [mem_depositMSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨μ, ν⟩, ⟨h1, h2⟩, rfl⟩
    have hi : depositInitProj T (depositInitInc T μ - depositEndInc T ν) = μ := by ext; simp
    have he : depositEndProj T (depositInitInc T μ - depositEndInc T ν) = -ν := by ext; simp
    refine ⟨fun x t ↦ by simp [Fin.succ_ne_zero t], ?_, ?_⟩ <;>
      rwa [hi, he, map_neg, sub_neg_eq_add]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(depositInitProj T f, -depositEndProj T f),
      ⟨by rwa [map_neg, ← sub_eq_add_neg], by rwa [map_neg, ← sub_eq_add_neg]⟩, ?_⟩
    ext ⟨x, a⟩; rcases a with t | u
    · rcases fin_zero_or_succ t with rfl | ⟨s, rfl⟩ <;> simp [Fin.succ_ne_zero, h0]
    · cases u; simp

private def depositInitProjLM (T : ℕ) : (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] (V → ℝ) :=
  ⟨⟨depositInitProj T, depositInitProj_add T⟩, depositInitProj_smul T⟩
private def depositEndProjLM (T : ℕ) : (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] (V → ℝ) :=
  ⟨⟨depositEndProj T, depositEndProj_add T⟩, depositEndProj_smul T⟩
private def depAffA₁ {ι₁ : Type*} (T : ℕ) (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) :
    (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] ((ι₁ ⊕ (V × Fin T)) → ℝ) :=
  ⟨⟨fun f ↦ Sum.elim (A₁neg (depositInitProj T f) - A₁pos (depositEndProj T f))
      (fun p ↦ f (p.1, .inl p.2.succ)),
    fun _ _ ↦ by ext (j | p) <;> [skip; rfl]; simp [Pi.add_apply]; ring⟩,
    fun _ _ ↦ by ext (j | p) <;> [skip; rfl]; simp [Pi.smul_apply, smul_eq_mul]; ring⟩
private def depAffA₂ {ι₂ : Type*} (T : ℕ) (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) :
    (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] (ι₂ → ℝ) :=
  A₂neg.comp (depositInitProjLM T) - A₂pos.comp (depositEndProjLM T)

private lemma depAff_set_eq {ι₁ ι₂ : Type*} (T : ℕ)
    (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ) :
    {f : V × (Fin (T + 1) ⊕ Unit) → ℝ |
        depAffA₁ T A₁neg A₁pos f = Sum.elim b₁ (0 : V × Fin T → ℝ) ∧
        b₂ ≤ depAffA₂ T A₂neg A₂pos f} =
      depositMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂) := by
  rw [depositMSet_affine_eq]; ext f; simp only [Set.mem_ofPred_eq, depAffA₁, depAffA₂,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Prod.forall, depositInitProjLM,
    depositEndProjLM]
  exact ⟨fun ⟨⟨h1, h0⟩, h2⟩ ↦ ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h1, h0⟩, h2⟩⟩

private lemma sum_mul_depInit_sub_depEnd [Fintype V] {ι : Type*} [Fintype ι] (T : ℕ)
    (Bneg Bpos : (V → ℝ) →ₗ[ℝ] (ι → ℝ)) (w : ι → ℝ) (f : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    ∑ j, w j * (Bneg (depositInitProj T f) j - Bpos (depositEndProj T f) j) =
      (∑ x, linAdjoint Bneg w x * f (x, .inl 0)) - ∑ x, linAdjoint Bpos w x * f (x, .inr ()) := by
  have hs : ∑ j, w j * (Bneg (depositInitProj T f) j - Bpos (depositEndProj T f) j) =
      (∑ j, w j * Bneg (depositInitProj T f) j) - ∑ j, w j * Bpos (depositEndProj T f) j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs, sum_mul_eq_sum_linAdjoint_mul, sum_mul_eq_sum_linAdjoint_mul]; rfl

private lemma linAdjoint_depAff_eq [Fintype V] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (T : ℕ)
    (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ))
    (v₁ : ι₁ ⊕ (V × Fin T) → ℝ) (u₂ : ι₂ → ℝ) :
    let u₁ : ι₁ → ℝ := fun j ↦ v₁ (Sum.inl j)
    let u : V × (Fin (T + 1) ⊕ Unit) → ℝ :=
      linAdjoint (depAffA₁ T A₁neg A₁pos) v₁ - linAdjoint (depAffA₂ T A₂neg A₂pos) u₂
    depositInitProj T u = linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂ ∧
    depositEndProj T u = -(linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂) ∧
    (∀ x : V, ∀ t : Fin T, u (x, Sum.inl t.succ) = v₁ (Sum.inr (x, t))) := by
  intro u₁ u
  have h1 : linAdjoint (depAffA₁ T A₁neg A₁pos) v₁ = fun p ↦ Sum.elim
      (Fin.cases (linAdjoint A₁neg u₁ p.1) (fun t ↦ v₁ (.inr (p.1, t))))
      (fun _ ↦ -linAdjoint A₁pos u₁ p.1) p.2 := by
    refine linAdjoint_eq_of_sum_mul _ _ _ fun f ↦ ?_
    have hL : ∑ j : ι₁, v₁ (.inl j) * depAffA₁ T A₁neg A₁pos f (.inl j) =
        ∑ j, u₁ j * (A₁neg (depositInitProj T f) j - A₁pos (depositEndProj T f) j) := rfl
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_deposit_prod, hL,
      sum_mul_depInit_sub_depEnd, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.sum_univ_succ]; simp only [depAffA₁, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
      Sum.elim_inl, Fin.cases_zero, Fin.cases_succ, neg_mul]; ring
  have h2 : linAdjoint (depAffA₂ T A₂neg A₂pos) u₂ =
      depositInitInc T (linAdjoint A₂neg u₂) - depositEndInc T (linAdjoint A₂pos u₂) := by
    refine linAdjoint_eq_of_sum_mul _ _ _ fun f ↦ ?_
    change ∑ j, u₂ j * (A₂neg (depositInitProj T f) j - A₂pos (depositEndProj T f) j) = _
    rw [sum_mul_depInit_sub_depEnd, show (∑ x, linAdjoint A₂neg u₂ x * f (x, .inl 0)) -
        ∑ x, linAdjoint A₂pos u₂ x * f (x, .inr ()) =
        (∑ x, linAdjoint A₂neg u₂ x * depositInitProj T f x) -
          ∑ x, linAdjoint A₂pos u₂ x * depositEndProj T f x from rfl,
      sum_mul_depositInitProj, sum_mul_depositEndProj, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring
  refine ⟨by ext x; simp [u, h1, h2], by ext x; simp [u, h1, h2]; ring,
    fun x t ↦ by simp [u, h1, h2, Fin.succ_ne_zero t]⟩

/-- Repaired first-order KKT necessity for the dynamic Beckmann problem on `G^{T,ω}` (`thm:main`,
Section 4.3, lines 1864–1880), with the corrected sign
`depositEndProj T u = -(linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂)`. -/
theorem dynamic_deposit_kkt_necessity [Fintype V] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G : Digraph V} (T : ℕ) (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {iStar : Edge (depositDigraph G T) → ℝ}
    (hi : iStar ∈ BeckmannMinimizers (depositDigraph G T)
      (depositMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂))
      (depositPotentialExt T H)) :
    ∃ (u : V × (Fin (T + 1) ⊕ Unit) → ℝ) (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ),
      depositInitProj T u = linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂ ∧
      depositEndProj T u = -(linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂) ∧
      (∀ e : Edge (depositDigraph G T),
        min (iStar e) (gradWithin (depositPotentialExt T H) iStar e - gradNode u e) = 0) ∧
      (∀ x : V, ∀ t : Fin T, divFlow iStar (x, Sum.inl t.succ) = 0) ∧
      (∀ j : ι₂, min ((A₂neg (depositInitProj T (divFlow iStar)) -
        A₂pos (depositEndProj T (divFlow iStar))) j - b₂ j) (u₂ j) = 0) ∧
      A₁neg (depositInitProj T (divFlow iStar)) -
        A₁pos (depositEndProj T (divFlow iStar)) = b₁ := by
  rw [← depAff_set_eq] at hi
  obtain ⟨v₁, u₂, hc, hcomp, heq⟩ := beckmann_kkt_necessity (depAffA₁ T A₁neg A₁pos)
    (depAffA₂ T A₂neg A₂pos) (Sum.elim b₁ 0) b₂ (contDiffOn_depositPotentialExt T hH) hi
  obtain ⟨hinit, hend, _⟩ := linAdjoint_depAff_eq T A₁neg A₁pos A₂neg A₂pos v₁ u₂
  refine ⟨linAdjoint (depAffA₁ T A₁neg A₁pos) v₁ - linAdjoint (depAffA₂ T A₂neg A₂pos) u₂,
    fun j ↦ v₁ (.inl j), u₂, hinit, hend, hc, fun x t ↦ congr_fun heq (.inr (x, t)), hcomp,
    funext fun j ↦ congr_fun heq (.inl j)⟩

/-- Repaired convex KKT sufficiency for the dynamic Beckmann problem on `G^{T,ω}` (`thm:main`,
Section 4.3, lines 1864–1880). -/
theorem dynamic_deposit_kkt_sufficiency_of_convex [Fintype V] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {G : Digraph V} (T : ℕ) (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
    (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    (hconv : ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H)
    {i : Edge (depositDigraph G T) → ℝ} (u : V × (Fin (T + 1) ⊕ Unit) → ℝ)
    (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ)
    (hinit : depositInitProj T u = linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂)
    (hend : depositEndProj T u = -(linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂))
    (hconst : ∀ e : Edge (depositDigraph G T),
      min (i e) (gradWithin (depositPotentialExt T H) i e - gradNode u e) = 0)
    (hmid : ∀ x : V, ∀ t : Fin T, divFlow i (x, Sum.inl t.succ) = 0)
    (hcomp : ∀ j : ι₂, min ((A₂neg (depositInitProj T (divFlow i)) -
      A₂pos (depositEndProj T (divFlow i))) j - b₂ j) (u₂ j) = 0)
    (heq : A₁neg (depositInitProj T (divFlow i)) - A₁pos (depositEndProj T (divFlow i)) = b₁) :
    i ∈ BeckmannMinimizers (depositDigraph G T)
      (depositMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂))
      (depositPotentialExt T H) := by
  rw [← depAff_set_eq]
  let v₁ : ι₁ ⊕ (V × Fin T) → ℝ := Sum.elim u₁ fun p ↦ u (p.1, .inl p.2.succ)
  have hu_eq : linAdjoint (depAffA₁ T A₁neg A₁pos) v₁ - linAdjoint (depAffA₂ T A₂neg A₂pos) u₂ =
      u := by
    obtain ⟨hi', he', hm'⟩ := linAdjoint_depAff_eq T A₁neg A₁pos A₂neg A₂pos v₁ u₂
    ext ⟨x, a⟩; rcases a with t | u'
    · rcases fin_zero_or_succ t with rfl | ⟨s, rfl⟩ <;>
        [exact (congr_fun hi' x).trans (congr_fun hinit.symm x); exact hm' x s]
    · cases u'; exact (congr_fun he' x).trans (congr_fun hend.symm x)
  refine beckmann_kkt_sufficiency_of_convex (depAffA₁ T A₁neg A₁pos) (depAffA₂ T A₂neg A₂pos)
    (Sum.elim b₁ 0) b₂ (contDiffOn_depositPotentialExt T hH)
    (convexOn_depositPotentialExt T hconv) v₁ u₂ (by rw [hu_eq]; exact hconst) hcomp ?_
  ext (j | ⟨x, t⟩) <;> [exact congr_fun heq j; exact hmid x t]

private lemma depositEdge_fin2_sum {G : Digraph (Fin 2)} {te₀ te₁ : Edge (timeDigraph G 1)}
    (hne : te₀ ≠ te₁) (hcases : ∀ e : Edge (timeDigraph G 1), e = te₀ ∨ e = te₁)
    (f : Edge (depositDigraph G 1) → ℝ) :
    ∑ e : Edge (depositDigraph G 1), f e =
      f te₀.toDeposit + f te₁.toDeposit + f (depositEdge G 1 0 0) + f (depositEdge G 1 1 0) := by
  have hde : ∀ e : Edge (depositDigraph G 1), e = te₀.toDeposit ∨ e = te₁.toDeposit ∨
      e = depositEdge G 1 0 0 ∨ e = depositEdge G 1 1 0 := fun e ↦ by
    rcases (depositEdgeEquiv G 1).symm.surjective e with ⟨e' | ⟨x, t⟩, rfl⟩
    · rcases hcases e' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    · fin_cases t; fin_cases x <;>
        [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
  have hne01 : te₀.toDeposit ≠ te₁.toDeposit := Edge.toDeposit_injective.ne hne
  have hned : depositEdge G 1 0 0 ≠ depositEdge G 1 1 0 := fun h ↦ by
    have := congrArg (fun e : Edge (depositDigraph G 1) ↦ e.src.1) h; norm_num at this
  have huniv : (Finset.univ : Finset (Edge (depositDigraph G 1))) =
      {te₀.toDeposit, te₁.toDeposit, depositEdge G 1 0 0, depositEdge G 1 1 0} := by
    ext e; simp [hde e]
  rw [huniv, Finset.sum_insert (by simp [hne01, Edge.toDeposit_ne_depositEdge te₀ 0 0,
      Edge.toDeposit_ne_depositEdge te₀ 1 0]),
    Finset.sum_insert (by simp [Edge.toDeposit_ne_depositEdge te₁ 0 0,
      Edge.toDeposit_ne_depositEdge te₁ 1 0]), Finset.sum_pair hned]; ring

/-- Counterexample showing that the literal positive sign
`ι_ωᵀ[u] = A_{1,+}ᵀ[u₁] - A_{2,+}ᵀ[u₂]` printed in `thm:main` (Section 4.3, line 1869) is
unsatisfiable at the unique minimizer of a smooth convex potential with `∇H ≥ 1` on a two-loop
digraph with `S ⊆ ProbDistSet (Fin 2) ×ˢ ProbDistSet (Fin 2)`. -/
theorem thm_main_literal_sign_counterexample :
    ∃ (V : Type) (_ : Fintype V) (ι₁ ι₂ : Type) (_ : Fintype ι₁) (_ : Fintype ι₂)
      (G : Digraph V) (T : ℕ) (A₁neg A₁pos : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (b₁ : ι₁ → ℝ)
      (A₂neg A₂pos : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₂ : ι₂ → ℝ)
      (H : (Edge (timeDigraph G T) → ℝ) → ℝ) (iStar : Edge (depositDigraph G T) → ℝ),
      affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂ ⊆ ProbDistSet V ×ˢ ProbDistSet V ∧
      ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))) ∧
      ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H ∧
      iStar ∈ BeckmannMinimizers (depositDigraph G T)
        (depositMSet T (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂))
        (depositPotentialExt T H) ∧
      ¬ ∃ (u : V × (Fin (T + 1) ⊕ Unit) → ℝ) (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ),
        depositInitProj T u = linAdjoint A₁neg u₁ - linAdjoint A₂neg u₂ ∧
        depositEndProj T u = linAdjoint A₁pos u₁ - linAdjoint A₂pos u₂ ∧
        (∀ e : Edge (depositDigraph G T),
          min (iStar e) (gradWithin (depositPotentialExt T H) iStar e - gradNode u e) = 0) ∧
        (∀ x : V, ∀ t : Fin T, divFlow iStar (x, Sum.inl t.succ) = 0) ∧
        (∀ j : ι₂, min ((A₂neg (depositInitProj T (divFlow iStar)) -
          A₂pos (depositEndProj T (divFlow iStar))) j - b₂ j) (u₂ j) = 0) ∧
        A₁neg (depositInitProj T (divFlow iStar)) -
          A₁pos (depositEndProj T (divFlow iStar)) = b₁ := by
  let G : Digraph (Fin 2) := ⟨fun x y ↦ x = y⟩
  let te₀ : Edge (timeDigraph G 1) := timeEdge (Edge.mk' (G := G) (x := 0) (y := 0) rfl) 0
  let te₁ : Edge (timeDigraph G 1) := timeEdge (Edge.mk' (G := G) (x := 1) (y := 1) rfl) 0
  let de₀ : Edge (depositDigraph G 1) := depositEdge G 1 0 0
  let de₁ : Edge (depositDigraph G 1) := depositEdge G 1 1 0
  have hte_ne : te₀ ≠ te₁ := fun h ↦ by
    have := congrArg (fun e : Edge (timeDigraph G 1) ↦ e.src.1) h; norm_num [te₀, te₁] at this
  have hte_cases : ∀ e : Edge (timeDigraph G 1), e = te₀ ∨ e = te₁ := fun e ↦ by
    rcases e with ⟨⟨⟨x, t⟩, ⟨y, s⟩⟩, hadj⟩
    have ht : t.val + 1 = s.val := hadj.1; have hxy : x = y := hadj.2
    have ht0 : t = 0 := Fin.ext (by have := s.isLt; simp; omega)
    have hs1 : s = 1 := Fin.ext (by have := s.isLt; simp; omega)
    fin_cases x <;> [exact Or.inl (Edge.ext (Prod.ext rfl ht0) (Prod.ext hxy.symm hs1));
      exact Or.inr (Edge.ext (Prod.ext rfl ht0) (Prod.ext hxy.symm hs1))]
  let A₁neg : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    ⟨⟨fun μ k ↦ match k with | ⟨0, _⟩ => μ 0 | ⟨1, _⟩ => μ 1 | ⟨2, _⟩ => μ 0 + μ 1,
      fun _ _ ↦ by ext k; fin_cases k <;> [rfl; rfl; (simp [Pi.add_apply]; ring)]⟩,
      fun _ _ ↦ by ext k; fin_cases k <;> [rfl; rfl; (simp [Pi.smul_apply, smul_eq_mul]; ring)]⟩
  let A₁pos : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    ⟨⟨fun ν k ↦ match k with | ⟨0, _⟩ => ν 0 | ⟨1, _⟩ => ν 1 | ⟨2, _⟩ => 0,
      fun _ _ ↦ by ext k; fin_cases k <;> simp⟩, fun _ _ ↦ by ext k; fin_cases k <;> simp⟩
  let b₁ : Fin 3 → ℝ := fun _ ↦ 1
  let A₂neg : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) := longTermA₁neg
  let A₂pos : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) := longTermA₁pos
  let b₂ : Fin 2 ⊕ Fin 2 → ℝ := 0
  let hH_clm : (Edge (timeDigraph G 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj te₀ + (2 : ℝ) • ContinuousLinearMap.proj te₁
  let H : (Edge (timeDigraph G 1) → ℝ) → ℝ := fun k ↦ hH_clm k
  have hH_c1 : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G 1))) := hH_clm.contDiff.contDiffOn
  have hH_conv : ConvexOn ℝ (orthant (Edge (timeDigraph G 1))) H :=
    ⟨convex_orthant _, fun x _ y _ a b _ _ _ ↦ by simp [H, hH_clm]; linarith⟩
  have hgradH : ∀ k ∈ orthant (Edge (timeDigraph G 1)),
      gradWithin H k te₀ = 1 ∧ gradWithin H k te₁ = 2 := fun k hk ↦ by
    have hfd := hH_clm.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant _ k hk)
    constructor <;> rw [gradWithin_apply, partialDerivWithin_def, hfd] <;>
      simp [hH_clm, hte_ne, hte_ne.symm]
  have hS_sub : affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂ ⊆
      ProbDistSet (Fin 2) ×ˢ ProbDistSet (Fin 2) := by
    rintro ⟨μ, ν⟩ ⟨h1, h2⟩
    have h10 := congr_fun h1 0; have h11 := congr_fun h1 1; have h12 := congr_fun h1 2
    simp only [Pi.add_apply, A₁neg, A₁pos, b₁, LinearMap.coe_mk, AddHom.coe_mk] at h10 h11 h12
    have hμ : ∀ x, 0 ≤ μ x := fun x ↦ by
      simpa [A₂neg, A₂pos, longTermA₁neg, longTermA₁pos, b₂] using h2 (.inl x)
    have hν : ∀ x, 0 ≤ ν x := fun x ↦ by
      simpa [A₂neg, A₂pos, longTermA₁neg, longTermA₁pos, b₂] using h2 (.inr x)
    rw [Set.mem_prod, mem_probDistSet_iff_sum, mem_probDistSet_iff_sum]
    exact ⟨⟨hμ, by rw [Fin.sum_univ_two]; linarith⟩,
      ⟨hν, by rw [Fin.sum_univ_two]; linarith [hμ 0, hμ 1, hν 0, hν 1]⟩⟩
  have hdiv_dep : ∀ k : Edge (depositDigraph G 1) → ℝ,
      divFlow k (0, .inl 0) = k te₀.toDeposit ∧ divFlow k (1, .inl 0) = k te₁.toDeposit ∧
      divFlow k (0, .inl 1) = k de₀ - k te₀.toDeposit ∧
      divFlow k (1, .inl 1) = k de₁ - k te₁.toDeposit ∧
      divFlow k (0, .inr ()) = -k de₀ ∧ divFlow k (1, .inr ()) = -k de₁ := fun k ↦ by
    classical
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [divFlow_def,
      depositEdge_fin2_sum hte_ne hte_cases, depositEdge_fin2_sum hte_ne hte_cases] <;>
      simp [te₀, te₁, de₀, de₁]
  let iStar : Edge (depositDigraph G 1) → ℝ := fun _ ↦ 1 / 2
  have hi0 : divFlow iStar (0, .inl 0) = 1 / 2 := (hdiv_dep iStar).1
  have hi1 : divFlow iStar (1, .inl 0) = 1 / 2 := (hdiv_dep iStar).2.1
  have him0 : divFlow iStar (0, .inl 1) = 0 := by rw [(hdiv_dep iStar).2.2.1]; norm_num [iStar]
  have him1 : divFlow iStar (1, .inl 1) = 0 := by rw [(hdiv_dep iStar).2.2.2.1]; norm_num [iStar]
  have hie0 : divFlow iStar (0, .inr ()) = -(1 / 2) := (hdiv_dep iStar).2.2.2.2.1
  have hie1 : divFlow iStar (1, .inr ()) = -(1 / 2) := (hdiv_dep iStar).2.2.2.2.2
  have hi_min : iStar ∈ BeckmannMinimizers (depositDigraph G 1)
      (depositMSet 1 (affineCouplingSet A₁neg A₁pos b₁ A₂neg A₂pos b₂))
      (depositPotentialExt 1 H) := by
    rw [mem_beckmannMinimizers_iff, depositMSet_affine_eq]
    refine ⟨fun _ ↦ by norm_num [iStar], ⟨fun x t ↦ ?_, ?_, ?_⟩, fun j ⟨hj_o, hmid, heq, _⟩ ↦ ?_⟩
    · fin_cases t; fin_cases x <;> [exact him0; exact him1]
    · ext k; fin_cases k
      · change divFlow iStar (0, .inl 0) - divFlow iStar (0, .inr ()) = 1; linarith [hi0, hie0]
      · change divFlow iStar (1, .inl 0) - divFlow iStar (1, .inr ()) = 1; linarith [hi1, hie1]
      · change divFlow iStar (0, .inl 0) + divFlow iStar (1, .inl 0) - 0 = 1; linarith [hi0, hi1]
    · rintro (x | x) <;> fin_cases x <;>
        [change 0 ≤ divFlow iStar (0, .inl 0) - 0; change 0 ≤ divFlow iStar (1, .inl 0) - 0;
         change 0 ≤ 0 - divFlow iStar (0, .inr ()); change 0 ≤ 0 - divFlow iStar (1, .inr ())] <;>
        linarith [hi0, hi1, hie0, hie1]
    · have hd := hdiv_dep j
      have hm0 : divFlow j (0, .inl 1) = 0 := hmid 0 0
      have hm1 : divFlow j (1, .inl 1) = 0 := hmid 1 0
      have he0 : divFlow j (0, .inl 0) - divFlow j (0, .inr ()) = 1 := by
        simpa [A₁neg, A₁pos, b₁] using congr_fun heq 0
      have he1 : divFlow j (1, .inl 0) - divFlow j (1, .inr ()) = 1 := by
        simpa [A₁neg, A₁pos, b₁] using congr_fun heq 1
      change depositPotentialExt 1 H iStar ≤ depositPotentialExt 1 H j
      simp only [depositPotentialExt_apply, H, hH_clm, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, depositEdgeRestrict_apply, iStar]
      linarith [hm0, hm1, he0, he1, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1,
        hd.2.2.2.2.1, hd.2.2.2.2.2]
  refine ⟨Fin 2, inferInstance, Fin 3, Fin 2 ⊕ Fin 2, inferInstance, inferInstance, G, 1,
    A₁neg, A₁pos, b₁, A₂neg, A₂pos, b₂, H, iStar, hS_sub, hH_c1, hH_conv, hi_min, ?_⟩
  rintro ⟨u, u₁, u₂, hinit, hend, hconst, _, hcomp, _⟩
  have hpos_min : ∀ {a : ℝ}, min (1 / 2 : ℝ) a = 0 → a = 0 := fun {a} h ↦ by
    rcases min_cases (1 / 2 : ℝ) a with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have hu2_zero : u₂ = 0 := by
    ext (x | x) <;> fin_cases x <;> apply hpos_min
    · have hc : min (divFlow iStar (0, .inl 0) - 0 - 0) (u₂ (.inl 0)) = 0 := hcomp (.inl 0)
      rwa [hi0, sub_zero, sub_zero] at hc
    · have hc : min (divFlow iStar (1, .inl 0) - 0 - 0) (u₂ (.inl 1)) = 0 := hcomp (.inl 1)
      rwa [hi1, sub_zero, sub_zero] at hc
    · have hc : min (0 - divFlow iStar (0, .inr ()) - 0) (u₂ (.inr 0)) = 0 := hcomp (.inr 0)
      rwa [hie0, zero_sub, neg_neg, sub_zero] at hc
    · have hc : min (0 - divFlow iStar (1, .inr ()) - 0) (u₂ (.inr 1)) = 0 := hcomp (.inr 1)
      rwa [hie1, zero_sub, neg_neg, sub_zero] at hc
  have hi_orth : iStar ∈ orthant (Edge (depositDigraph G 1)) := fun _ ↦ by norm_num [iStar]
  have hi_res : depositEdgeRestrict 1 iStar ∈ orthant (Edge (timeDigraph G 1)) :=
    fun e ↦ hi_orth e.toDeposit
  have hlin_neg : ∀ x : Fin 2, linAdjoint A₁neg u₁ x = u₁ x.castSucc + u₁ 2 := fun x ↦ by
    fin_cases x <;> rw [linAdjoint_apply, Fin.sum_univ_three] <;> simp [A₁neg]
  have hlin_pos : ∀ x : Fin 2, linAdjoint A₁pos u₁ x = u₁ x.castSucc := fun x ↦ by
    fin_cases x <;> rw [linAdjoint_apply, Fin.sum_univ_three] <;> simp [A₁pos]
  rw [hu2_zero, linAdjoint_zero, sub_zero] at hinit hend
  have hct0 := hpos_min (hconst te₀.toDeposit); have hct1 := hpos_min (hconst te₁.toDeposit)
  have hcd0 := hpos_min (hconst de₀); have hcd1 := hpos_min (hconst de₁)
  rw [gradWithin_depositPotentialExt_toDeposit 1 hH_c1 hi_orth te₀, (hgradH _ hi_res).1,
    gradNode_def] at hct0
  rw [gradWithin_depositPotentialExt_toDeposit 1 hH_c1 hi_orth te₁, (hgradH _ hi_res).2,
    gradNode_def] at hct1
  rw [gradWithin_depositPotentialExt_depositEdge 1 hH_c1 hi_orth 0 0, gradNode_def] at hcd0
  rw [gradWithin_depositPotentialExt_depositEdge 1 hH_c1 hi_orth 1 0, gradNode_def] at hcd1
  simp only [Edge.toDeposit_src, Edge.toDeposit_dst, te₀, te₁, timeEdge_src, timeEdge_dst,
    Edge.src_mk', Edge.dst_mk', depositEdge_src, depositEdge_dst, de₀, de₁, Fin.castSucc_zero,
    Fin.succ_zero_eq_one] at hct0 hct1 hcd0 hcd1
  have hu00 := (congr_fun hinit 0).trans (hlin_neg 0)
  have hu10 := (congr_fun hinit 1).trans (hlin_neg 1)
  have hu0w := (congr_fun hend 0).trans (hlin_pos 0)
  have hu1w := (congr_fun hend 1).trans (hlin_pos 1)
  simp only [depositInitProj_apply, depositEndProj_apply, Fin.castSucc_zero,
    Fin.castSucc_one] at hu00 hu10 hu0w hu1w
  linarith [hu00, hu10, hu0w, hu1w, hct0, hct1, hcd0, hcd1]

/-- Constancy of the potential `u(x, ·)` across active deposit times (Section 4.3, lines
1902–1910): if `min (i e) (∇H(i)(e) - Du(e)) = 0` on `E^{T,ω}` and both `i((x, t₁+1), (x, ω)) > 0`
and `i((x, t₂+1), (x, ω)) > 0`, then `u(x, t₁+1) = u(x, ω) = u(x, t₂+1)`. -/
theorem constitutive_deposit_const_on_pos [Fintype V] {G : Digraph V} (T : ℕ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {i : Edge (depositDigraph G T) → ℝ} {u : V × (Fin (T + 1) ⊕ Unit) → ℝ}
    (hconst : ∀ e : Edge (depositDigraph G T),
      min (i e) (gradWithin (depositPotentialExt T H) i e - gradNode u e) = 0)
    {x : V} {t₁ t₂ : Fin T}
    (h₁ : 0 < i (depositEdge G T x t₁)) (h₂ : 0 < i (depositEdge G T x t₂)) :
    u (x, Sum.inl t₁.succ) = u (x, Sum.inr ()) ∧
    u (x, Sum.inl t₁.succ) = u (x, Sum.inl t₂.succ) := by
  have hi : i ∈ orthant (Edge (depositDigraph G T)) := fun e ↦ (hconst e) ▸ min_le_left _ _
  have heq : ∀ t : Fin T, 0 < i (depositEdge G T x t) →
      u (x, Sum.inl t.succ) = u (x, Sum.inr ()) := fun t ht ↦ by
    have hc := hconst (depositEdge G T x t)
    rw [gradWithin_depositPotentialExt_depositEdge T hH hi x t, gradNode_def,
      depositEdge_src, depositEdge_dst] at hc
    rcases min_cases (i (depositEdge G T x t)) (0 - (u (x, Sum.inr ()) - u (x, Sum.inl t.succ)))
      with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  exact ⟨heq t₁ h₁, (heq t₁ h₁).trans (heq t₂ h₂).symm⟩

/-! #### 3.1. Deposit Specializations (Section 4.3, lines 1928–1944) -/

/-- First-order KKT necessity for the deposit dynamic long-term problem (lines 1928–1934). -/
theorem dynamic_deposit_long_term_necessity [Fintype V] {G : Digraph V} (T : ℕ) (μ ν : V → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {iStar : Edge (depositDigraph G T) → ℝ}
    (hi : iStar ∈ BeckmannMinimizers (depositDigraph G T)
      {depositInitInc T μ - depositEndInc T ν} (depositPotentialExt T H)) :
    ∃ u : V × (Fin (T + 1) ⊕ Unit) → ℝ,
      (∀ e : Edge (depositDigraph G T),
        min (iStar e) (gradWithin (depositPotentialExt T H) iStar e - gradNode u e) = 0) ∧
      divFlow iStar = depositInitInc T μ - depositEndInc T ν :=
  beckmann_long_term_necessity (depositInitInc T μ - depositEndInc T ν)
    (contDiffOn_depositPotentialExt T hH) hi

/-- Complete KKT characterization for the convex `C¹` deposit dynamic long-term problem
(lines 1928–1934). -/
theorem dynamic_deposit_long_term_iff [Fintype V] {G : Digraph V} (T : ℕ) (μ ν : V → ℝ)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    (hconv : ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H)
    (i : Edge (depositDigraph G T) → ℝ) :
    i ∈ BeckmannMinimizers (depositDigraph G T)
      {depositInitInc T μ - depositEndInc T ν} (depositPotentialExt T H) ↔
      ∃ u : V × (Fin (T + 1) ⊕ Unit) → ℝ,
        (∀ e : Edge (depositDigraph G T),
          min (i e) (gradWithin (depositPotentialExt T H) i e - gradNode u e) = 0) ∧
        divFlow i = depositInitInc T μ - depositEndInc T ν := by
  rw [beckmannMinimizers_singleton_iff (depositInitInc T μ - depositEndInc T ν)
    (contDiffOn_depositPotentialExt T hH) (convexOn_depositPotentialExt T hconv)]
  exact ⟨fun ⟨⟨u, hc⟩, hd⟩ ↦ ⟨u, hc, hd⟩, fun ⟨u, hc, hd⟩ ↦ ⟨⟨u, hc⟩, hd⟩⟩

private lemma divFlow_deposit_inr_nonpos [Fintype V] {G : Digraph V} (T : ℕ)
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T))) (x : V) :
    divFlow i (x, Sum.inr ()) ≤ 0 := by
  classical
  rw [divFlow_def]
  have h1 : ∀ e : Edge (depositDigraph G T), e.src ≠ (x, Sum.inr ()) := fun e h ↦
    depositDigraph_not_adj_inr G T x e.dst (h ▸ e.adj)
  simp only [h1, ↓reduceIte, Finset.sum_const_zero, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hi e; exact le_rfl]

/-- Divergence characterization on `G^{T,ω}` for the minimal-time mean field game constraint set
`M = depositMSet T ({μ} ×ˢ {ν ∈ ProbDistSet V | ∀ x, 0 < ν x → x ∈ S})`: for any nonnegative flow
`i`, `divFlow i ∈ M` holds if and only if `divFlow i = ι₀[μ]` outside `S × {ω}`. -/
theorem divFlow_mem_depositMinTimeMSet_iff [Fintype V] {G : Digraph V} (T : ℕ)
    {μ : V → ℝ} (hμ : μ ∈ ProbDistSet V) (S : Set V)
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T))) :
    divFlow i ∈ depositMSet T ({μ} ×ˢ {ν ∈ ProbDistSet V | ∀ x, 0 < ν x → x ∈ S}) ↔
      ∀ v : V × (Fin (T + 1) ⊕ Unit), (∀ x ∈ S, v ≠ (x, Sum.inr ())) →
        divFlow i v = depositInitInc T μ v := by
  constructor
  · rintro ⟨⟨μ', ν⟩, ⟨hμ', hνP, hνS⟩, hdiv⟩ v hv
    rw [Set.mem_singleton_iff] at hμ'; subst hμ'; rw [hdiv, Pi.sub_apply]
    rcases v with ⟨y, t | u⟩
    · simp
    · cases u
      have hy : y ∉ S := fun hyS ↦ hv y hyS rfl
      have hνy : ν y = 0 := le_antisymm (not_lt.1 fun hp ↦ hy (hνS y hp)) (ProbDistSet.nonneg hνP y)
      simp [hνy]
  · intro hdiv
    let ν : V → ℝ := fun x ↦ -divFlow i (x, Sum.inr ())
    have hν_nn : ∀ x : V, 0 ≤ ν x := fun x ↦ neg_nonneg.2 (divFlow_deposit_inr_nonpos T hi x)
    have hν_supp : ∀ x : V, 0 < ν x → x ∈ S := fun x hx ↦ by
      by_contra hxS
      have h0 := hdiv (x, .inr ()) fun y hy h ↦ hxS (by
        have := congrArg Prod.fst h; subst this; exact hy)
      simp only [depositInitInc_inr] at h0; dsimp only [ν] at hx; linarith
    have hν_sum : ∑ x : V, ν x = 1 := by
      have htot := sum_divFlow_eq_zero i
      rw [sum_deposit_prod, Finset.sum_add_distrib] at htot
      have hleft : ∑ x : V, ∑ t : Fin (T + 1), divFlow i (x, Sum.inl t) = 1 := by
        have hcongr : ∀ x : V, ∑ t : Fin (T + 1), divFlow i (x, Sum.inl t) = μ x := fun x ↦ by
          rw [Fin.sum_univ_succ,
            hdiv (x, .inl 0) (fun _ _ h ↦ Sum.inl_ne_inr (congrArg Prod.snd h))]
          simp only [depositInitInc_inl, ↓reduceIte]
          rw [Finset.sum_eq_zero fun t _ ↦ by
            rw [hdiv (x, .inl t.succ) (fun _ _ h ↦ Sum.inl_ne_inr (congrArg Prod.snd h))]
            simp [Fin.succ_ne_zero t], add_zero]
        simp_rw [hcongr]; exact (mem_probDistSet_iff_sum.1 hμ).2
      have hneg : ∑ x : V, ν x = -∑ x : V, divFlow i (x, .inr ()) := by simp [ν]
      linarith
    refine ⟨(μ, ν), ⟨rfl, mem_probDistSet_iff_sum.2 ⟨hν_nn, hν_sum⟩, hν_supp⟩, ?_⟩
    ext ⟨x, a⟩; rcases a with t | u
    · rw [hdiv (x, .inl t) (fun _ _ h ↦ Sum.inl_ne_inr (congrArg Prod.snd h))]; simp
    · cases u; simp [ν]

private def depMinTimeA₁ (T : ℕ) (S : Set V) :
    (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ]
      ({v : V × (Fin (T + 1) ⊕ Unit) // ∀ x ∈ S, v ≠ (x, Sum.inr ())} → ℝ) :=
  ⟨⟨fun f v ↦ f v.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private lemma linAdjoint_depMinTimeA₁ (T : ℕ) (S : Set V)
    [Fintype {v : V × (Fin (T + 1) ⊕ Unit) // ∀ x ∈ S, v ≠ (x, Sum.inr ())}]
    (u₁ : {v : V × (Fin (T + 1) ⊕ Unit) // ∀ x ∈ S, v ≠ (x, Sum.inr ())} → ℝ)
    (v : V × (Fin (T + 1) ⊕ Unit)) :
    linAdjoint (depMinTimeA₁ T S) u₁ v =
      (by classical exact if h : ∀ x ∈ S, v ≠ (x, Sum.inr ()) then u₁ ⟨v, h⟩ else 0) := by
  classical
  rw [linAdjoint_apply]; split_ifs with hv
  · exact sum_mul_basisVec_eq Subtype.val Subtype.val_injective u₁ ⟨v, hv⟩
  · exact sum_mul_basisVec_zero Subtype.val u₁ v fun w h ↦ hv (h ▸ w.2)

/-- Repaired first-order KKT necessity for the deposit minimal-time mean field game
(Section 4.3, lines 1936–1942), restoring `u(x, ω) = 0` for `x ∈ S` and the full constitutive
relation on `E^{T,ω}`. -/
theorem dynamic_deposit_min_time_mfg_necessity [Fintype V] {G : Digraph V} (T : ℕ)
    {μ : V → ℝ} (hμ : μ ∈ ProbDistSet V) (S : Set V)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {iStar : Edge (depositDigraph G T) → ℝ}
    (hi : iStar ∈ BeckmannMinimizers (depositDigraph G T)
      (depositMSet T ({μ} ×ˢ {ν ∈ ProbDistSet V | ∀ x, 0 < ν x → x ∈ S}))
      (depositPotentialExt T H)) :
    ∃ u : V × (Fin (T + 1) ⊕ Unit) → ℝ,
      (∀ x ∈ S, u (x, Sum.inr ()) = 0) ∧
      (∀ e : Edge (depositDigraph G T),
        min (iStar e) (gradWithin (depositPotentialExt T H) iStar e - gradNode u e) = 0) ∧
      (∀ v : V × (Fin (T + 1) ⊕ Unit), (∀ x ∈ S, v ≠ (x, Sum.inr ())) →
        divFlow iStar v = depositInitInc T μ v) := by
  classical
  let := Fintype.ofFinite {v : V × (Fin (T + 1) ⊕ Unit) // ∀ x ∈ S, v ≠ (x, Sum.inr ())}
  let M' : Set (V × (Fin (T + 1) ⊕ Unit) → ℝ) :=
    {f | depMinTimeA₁ T S f = (fun v ↦ depositInitInc T μ v.1) ∧
      (0 : Empty → ℝ) ≤ (0 : (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] Empty → ℝ) f}
  have hmin' : iStar ∈ BeckmannMinimizers (depositDigraph G T) M' (depositPotentialExt T H) := by
    rw [mem_beckmannMinimizers_iff] at hi ⊢
    refine ⟨hi.1, ⟨funext fun v ↦ (divFlow_mem_depositMinTimeMSet_iff T hμ S hi.1).1 hi.2.1 v.1 v.2,
      fun j ↦ j.elim⟩, fun j ⟨hj_orth, hj_M'⟩ ↦ hi.2.2 ⟨hj_orth,
        (divFlow_mem_depositMinTimeMSet_iff T hμ S hj_orth).2 fun v hv ↦ congr_fun hj_M'.1 ⟨v, hv⟩⟩⟩
  obtain ⟨u₁, u₂, hc, _, heq⟩ := beckmann_kkt_necessity (depMinTimeA₁ T S)
    (0 : (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] Empty → ℝ) (fun v ↦ depositInitInc T μ v.1) 0
    (contDiffOn_depositPotentialExt T hH) hmin'
  have hz : linAdjoint (0 : (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] Empty → ℝ) u₂ = 0 := by ext; simp
  rw [hz, sub_zero] at hc
  refine ⟨linAdjoint (depMinTimeA₁ T S) u₁, fun x hx ↦ ?_, hc, fun v hv ↦ congr_fun heq ⟨v, hv⟩⟩
  rw [linAdjoint_depMinTimeA₁]; exact dite_eq_right fun h ↦ h x hx rfl

/-- Complete repaired KKT characterization for the convex `C¹` deposit minimal-time mean field
game (Section 4.3, lines 1936–1942). -/
theorem dynamic_deposit_min_time_mfg_iff [Fintype V] {G : Digraph V} (T : ℕ)
    {μ : V → ℝ} (hμ : μ ∈ ProbDistSet V) (S : Set V)
    {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    (hconv : ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H)
    (i : Edge (depositDigraph G T) → ℝ) :
    i ∈ BeckmannMinimizers (depositDigraph G T)
      (depositMSet T ({μ} ×ˢ {ν ∈ ProbDistSet V | ∀ x, 0 < ν x → x ∈ S}))
      (depositPotentialExt T H) ↔
      ∃ u : V × (Fin (T + 1) ⊕ Unit) → ℝ,
        (∀ x ∈ S, u (x, Sum.inr ()) = 0) ∧
        (∀ e : Edge (depositDigraph G T),
          min (i e) (gradWithin (depositPotentialExt T H) i e - gradNode u e) = 0) ∧
        (∀ v : V × (Fin (T + 1) ⊕ Unit), (∀ x ∈ S, v ≠ (x, Sum.inr ())) →
          divFlow i v = depositInitInc T μ v) := by
  classical
  refine ⟨dynamic_deposit_min_time_mfg_necessity T hμ S hH, fun ⟨u, huS, hc, hdiv⟩ ↦ ?_⟩
  let := Fintype.ofFinite {v : V × (Fin (T + 1) ⊕ Unit) // ∀ x ∈ S, v ≠ (x, Sum.inr ())}
  let u₁ : {v : V × (Fin (T + 1) ⊕ Unit) // ∀ x ∈ S, v ≠ (x, Sum.inr ())} → ℝ := fun v ↦ u v.1
  have hu_eq : linAdjoint (depMinTimeA₁ T S) u₁ -
      linAdjoint (0 : (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] Empty → ℝ) (0 : Empty → ℝ) = u := by
    ext v; rw [Pi.sub_apply, linAdjoint_depMinTimeA₁]; simp only [linAdjoint_apply,
      LinearMap.zero_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    split_ifs with hv
    · rfl
    · push Not at hv; obtain ⟨x, hx, rfl⟩ := hv; exact (huS x hx).symm
  have hmin' := beckmann_kkt_sufficiency_of_convex (depMinTimeA₁ T S)
    (0 : (V × (Fin (T + 1) ⊕ Unit) → ℝ) →ₗ[ℝ] Empty → ℝ) (fun v ↦ depositInitInc T μ v.1) 0
    (contDiffOn_depositPotentialExt T hH) (convexOn_depositPotentialExt T hconv) u₁ 0
    (by rw [hu_eq]; exact hc) (fun j ↦ j.elim) (funext fun v ↦ hdiv v.1 v.2)
  rw [mem_beckmannMinimizers_iff] at hmin' ⊢
  refine ⟨hmin'.1, (divFlow_mem_depositMinTimeMSet_iff T hμ S hmin'.1).2 hdiv,
    fun j ⟨hj_orth, hj_M⟩ ↦ hmin'.2.2 ⟨hj_orth,
      funext fun v ↦ (divFlow_mem_depositMinTimeMSet_iff T hμ S hj_orth).1 hj_M v.1 v.2,
      fun k ↦ k.elim⟩⟩

private lemma depositEdge_fin2_div (k : Edge (depositDigraph fin2PairGraph 1) → ℝ) :
    divFlow k (0, .inl 0) = k fin2PairE0.toDeposit + k fin2PairE1.toDeposit ∧
    divFlow k (1, .inl 0) = 0 ∧
    divFlow k (0, .inl 1) = k (depositEdge fin2PairGraph 1 0 0) - k fin2PairE0.toDeposit ∧
    divFlow k (1, .inl 1) = k (depositEdge fin2PairGraph 1 1 0) - k fin2PairE1.toDeposit := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [divFlow_def, depositEdge_fin2_sum fin2Pair_ne fin2Pair_cases,
    depositEdge_fin2_sum fin2Pair_ne fin2Pair_cases] <;> simp [fin2PairE0, fin2PairE1]

/-- Counterexample showing that the literal minimal-time mean field game system on `G^{T,ω}`
(Section 4.3, lines 1938–1941), omitting `u|_{S × {ω}} = 0` and restricting the constitutive
relation to `E^T`, fails convex sufficiency on `G = (Fin 2, {(0, 0), (0, 1)})`, `T = 1`,
`S = Set.univ`, `μ = basisVec 0`, `H(i) = (1/2) i_{00}^2 + i_{01}^2`. -/
theorem deposit_min_time_mfg_literal_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (T : ℕ) (μ : V → ℝ) (S : Set V)
      (H : (Edge (timeDigraph G T) → ℝ) → ℝ) (i : Edge (depositDigraph G T) → ℝ),
      μ ∈ ProbDistSet V ∧ ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))) ∧
      ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H ∧
      i ∉ BeckmannMinimizers (depositDigraph G T)
        (depositMSet T ({μ} ×ˢ {ν ∈ ProbDistSet V | ∀ x, 0 < ν x → x ∈ S}))
        (depositPotentialExt T H) ∧
      ∃ u : V × (Fin (T + 1) ⊕ Unit) → ℝ,
        (∀ e : Edge (timeDigraph G T),
          min (i e.toDeposit)
            (gradWithin (depositPotentialExt T H) i e.toDeposit - gradNode u e.toDeposit) = 0) ∧
        (∀ v : V × (Fin (T + 1) ⊕ Unit), (∀ x ∈ S, v ≠ (x, Sum.inr ())) →
          divFlow i v = depositInitInc T μ v) := by
  have hdiv : ∀ (k : Edge (depositDigraph fin2PairGraph 1) → ℝ) (a b : ℝ),
      (∀ e, k e = if e.dst.1 = 0 then a else b) → a + b = 1 →
      ∀ v : Fin 2 × (Fin 2 ⊕ Unit), (∀ x ∈ (Set.univ : Set (Fin 2)), v ≠ (x, Sum.inr ())) →
        divFlow k v = depositInitInc 1 (basisVec 0) v := by
    intro k a b hk hab v hv
    have hd := depositEdge_fin2_div k
    rcases v with ⟨x, t | u'⟩
    · fin_cases t <;> fin_cases x <;>
        simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hk, fin2PairE0, fin2PairE1, hab]
    · cases u'; exact absurd rfl (hv x (Set.mem_univ x))
  let i : Edge (depositDigraph fin2PairGraph 1) → ℝ := fun e ↦ if e.dst.1 = 0 then 0 else 1
  let j : Edge (depositDigraph fin2PairGraph 1) → ℝ := fun e ↦ if e.dst.1 = 0 then 1 else 0
  have hj_orth : j ∈ orthant (Edge (depositDigraph fin2PairGraph 1)) := fun e ↦ by
    dsimp only [j]; split_ifs <;> norm_num
  have hnotmin : i ∉ BeckmannMinimizers (depositDigraph fin2PairGraph 1)
      (depositMSet 1 ({basisVec (0 : Fin 2)} ×ˢ
        {ν ∈ ProbDistSet (Fin 2) | ∀ x, 0 < ν x → x ∈ (Set.univ : Set (Fin 2))}))
      (depositPotentialExt 1 (weightedQuadPot fin2PairW)) := fun hmin ↦ by
    have hle : depositPotentialExt 1 (weightedQuadPot fin2PairW) i ≤
        depositPotentialExt 1 (weightedQuadPot fin2PairW) j :=
      (mem_beckmannMinimizers_iff.1 hmin).2.2 ⟨hj_orth, (divFlow_mem_depositMinTimeMSet_iff 1
        (basisVec_mem_probDistSet 0) Set.univ hj_orth).2 (hdiv j 1 0 (fun _ ↦ rfl) (by norm_num))⟩
    rw [depositPotentialExt_apply, depositPotentialExt_apply, fin2Pair_pot_val, fin2Pair_pot_val]
      at hle
    norm_num [i, j, fin2PairE0, fin2PairE1] at hle
  let u : Fin 2 × (Fin 2 ⊕ Unit) → ℝ := fun p ↦ match p.2 with
    | .inl t => if t = 0 then 0 else if p.1 = 0 then 0 else 2 | .inr () => if p.1 = 0 then 0 else 2
  refine ⟨Fin 2, inferInstance, fin2PairGraph, 1, basisVec 0, Set.univ,
    weightedQuadPot fin2PairW, i, basisVec_mem_probDistSet 0,
    contDiffOn_weightedQuadPot fin2PairW,
    convexOn_weightedQuadPot (fun e ↦ by dsimp only [fin2PairW]; split_ifs <;> norm_num),
    hnotmin, u, fun e ↦ ?_, hdiv i 0 1 (fun _ ↦ rfl) (by norm_num)⟩
  have hi_orth : i ∈ orthant (Edge (depositDigraph fin2PairGraph 1)) := fun e' ↦ by
    dsimp only [i]; split_ifs <;> norm_num
  have hi_res : depositEdgeRestrict 1 i ∈ orthant (Edge (timeDigraph fin2PairGraph 1)) :=
    fun e' ↦ hi_orth e'.toDeposit
  rw [gradWithin_depositPotentialExt_toDeposit 1 (contDiffOn_weightedQuadPot fin2PairW)
    hi_orth e, gradWithin_weightedQuadPot fin2PairW hi_res e, gradNode_def]
  rcases fin2Pair_cases e with rfl | rfl <;> norm_num [i, fin2PairW, u, fin2PairE0, fin2PairE1]

end DepositProjections

end Papers.arxiv_2503_21039
