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
public import Papers.arxiv_2503_21039.GeodesicWardrop
public import Papers.arxiv_2503_21039.Smirnov

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_21039.Poincare

/-!
# Constitutive Relations, Wardrop Link, and Finite Propagation

Sections 3.3–3.4 of Chang-Lara and Zapeta-Tzul, "A dynamic model of congestion"
(`arXiv:2503.21039v1`): affine KKT (`lem:4`), specializations (`eq:long_term`, `eq:eikonal`,
`eq:capacity`, sink `G^ω`), Pontryagin/Wardrop (`lem:pontryagin`, `cor:beckeq_to_wareq`), and
finite propagation (`cor:4`, `rmk:1`, `thm:fin_prop`, `cor:fin_prop`).

## Formalization Notes

* `eq:capacity` (lines 958–967): omits scalar Lagrange multiplier `c : ℝ` for
  `∑ x ∈ S⁻, div i x = 1` (`capacity_kkt_literal_counterexample`); `beckmannMinimizers_capacity_iff`
  restores `min (divFlow i x) (c - u x) = 0` on `S⁻` under `Disjoint S⁻ S⁺`.
* `cor:beckeq_to_wareq` (lines 1023–1025): `i[q] ≤ i` fails for convex `H` when `div i[q] ≠ div i`
  (`cor_beckeq_to_wareq_convex_counterexample`) and for nonconvex `C¹` `H` with `0 ≤ ∇H` and
  `div i[q] = div i` (`cor_beckeq_to_wareq_nonconvex_counterexample`). Repairs:
  `isGeodesic_support_of_constitutive_le`, `isWardropEquilibrium_of_constitutive_eq_cost`,
  `mem_wardropEquilibria_of_constitutive_convex`.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

/-! ### 1. Linear Adjoint and Affine KKT Conditions (Section 3.3, `lem:4`) -/

section LinearAdjoint

/-- Coordinate adjoint `Aᵀ v x = ∑ j, v j * A (basisVec x) j` of a linear map
`A : (α → ℝ) →ₗ[ℝ] (β → ℝ)`. -/
noncomputable def linAdjoint {α β : Type*} [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v : β → ℝ) (x : α) : ℝ := ∑ j : β, v j * A (basisVec x) j
theorem linAdjoint_def {α β : Type*} [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v : β → ℝ) :
    linAdjoint A v = fun x ↦ ∑ j : β, v j * A (basisVec x) j := rfl
@[simp, grind =] theorem linAdjoint_apply {α β : Type*} [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v : β → ℝ) (x : α) :
    linAdjoint A v x = ∑ j : β, v j * A (basisVec x) j := rfl
@[simp, grind =] theorem linAdjoint_zero {α β : Type*} [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) : linAdjoint A 0 = 0 := by ext; simp
@[simp, grind =] theorem linAdjoint_add {α β : Type*} [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v₁ v₂ : β → ℝ) :
    linAdjoint A (v₁ + v₂) = linAdjoint A v₁ + linAdjoint A v₂ := by
  ext; simp [add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem linAdjoint_smul {α β : Type*} [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (c : ℝ) (v : β → ℝ) :
    linAdjoint A (c • v) = c • linAdjoint A v := by ext; simp [Finset.mul_sum, mul_assoc]
@[simp, grind =] theorem linAdjoint_sub {α β : Type*} [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v₁ v₂ : β → ℝ) :
    linAdjoint A (v₁ - v₂) = linAdjoint A v₁ - linAdjoint A v₂ := by
  ext; simp [sub_mul, Finset.sum_sub_distrib]
@[simp, grind =] theorem linAdjoint_id {α : Type*} [Fintype α] (v : α → ℝ) :
    linAdjoint (LinearMap.id : (α → ℝ) →ₗ[ℝ] (α → ℝ)) v = v := by
  classical ext x; rw [linAdjoint_apply, LinearMap.id_apply, Finset.sum_eq_single x (fun _ _ hj ↦
    by rw [basisVec_apply_of_ne hj, mul_zero]) (fun h ↦ absurd (Finset.mem_univ x) h),
    basisVec_apply_self, mul_one]

/-- Adjoint pairing identity: `∑ j, v j * A f j = ∑ x, linAdjoint A v x * f x`. -/
theorem sum_mul_eq_sum_linAdjoint_mul {α β : Type*} [Fintype α] [Fintype β]
    (A : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v : β → ℝ) (f : α → ℝ) :
    ∑ j : β, v j * A f j = ∑ x : α, linAdjoint A v x * f x := by
  have hf : f = ∑ x : α, f x • basisVec x := by
    classical ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y (fun _ _ hx ↦ by rw [basisVec_apply_of_ne hx.symm, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ y) h), basisVec_apply_self, mul_one]
  conv_lhs => rw [hf, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    linAdjoint_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
end LinearAdjoint
section AffineKKT
private noncomputable def divFlowLM {V : Type*} [Fintype V] (G : Digraph V) :
    (Edge G → ℝ) →ₗ[ℝ] (V → ℝ) := ⟨⟨divFlow, divFlow_add⟩, divFlow_smul⟩
private lemma mul_sub_nonneg_of_min_eq_zero {a b c : ℝ} (hc : 0 ≤ c) (hmin : min a b = 0) :
    0 ≤ b * (c - a) := by
  rcases min_cases a b with ⟨h, hle⟩ | ⟨h, _⟩ <;> rw [h] at hmin
  · rw [hmin, sub_zero]; exact mul_nonneg (hmin ▸ hle) hc
  · rw [hmin, zero_mul]
private lemma sum_subtype_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : {x : α // P x} → ℝ) :
    (∑ x : {x : α // P x}, f x) = ∑ x : α, if h : P x then f ⟨x, h⟩ else 0 := by
  symm; rw [← (Equiv.sumCompl P).sum_comp, Fintype.sum_sum_type, add_comm,
    Finset.sum_eq_zero (fun x _ ↦ dite_eq_right x.2), zero_add]
  exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left x.2
private lemma eventually_lt_add_mul {a b d : ℝ} (h : a < b) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a < b + t * d :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun t : ℝ ↦ b + t * d) 0).eventually
    (Ioi_mem_nhds (by simpa using h)))

/-- First-order Karush–Kuhn–Tucker necessity for the affine-constrained Beckmann problem
(`lem:4`, part 1): every minimizer `iStar ∈ BeckmannMinimizers G M H` for a `C¹` potential `H`
on `orthant (Edge G)` and `M = {f | A₁ f = b₁ ∧ b₂ ≤ A₂ f}` admits Lagrange multipliers
`u₁ : ι₁ → ℝ` and `u₂ : ι₂ → ℝ` satisfying the constitutive relation and complementarity. -/
theorem beckmann_kkt_necessity {V ι₁ ι₂ : Type*} [Fintype V] [Fintype ι₁] [Fintype ι₂]
    {G : Digraph V} (A₁ : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (A₂ : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ))
    (b₁ : ι₁ → ℝ) (b₂ : ι₂ → ℝ) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {iStar : Edge G → ℝ}
    (hi : iStar ∈ BeckmannMinimizers G {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f} H) :
    ∃ (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ),
      let uStar : V → ℝ := linAdjoint A₁ u₁ - linAdjoint A₂ u₂
      (∀ e : Edge G, min (iStar e) (gradWithin H iStar e - gradNode uStar e) = 0) ∧
      (∀ j : ι₂, min (A₂ (divFlow iStar) j - b₂ j) (u₂ j) = 0) ∧
      A₁ (divFlow iStar) = b₁ := by
  classical
  rw [mem_beckmannMinimizers_iff] at hi; rcases hi with ⟨hi_orth, hi_M, hi_min⟩
  let C : Set (Edge G → ℝ) := {j ∈ orthant (Edge G) | divFlow j ∈ {f | A₁ f = b₁ ∧ b₂ ≤ A₂ f}}
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦
    ⟨convex_orthant _ hx.1 hy.1 ha hb hab,
     by simp [divFlow_add, divFlow_smul, hx.2.1, hy.2.1, ← add_smul, hab], fun j ↦ by
      have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 j) ha)
        (mul_le_mul_of_nonneg_left (hy.2.2 j) hb)
      rw [← add_mul, hab, one_mul] at h; simpa [divFlow_add, divFlow_smul, smul_eq_mul] using h⟩
  let A₂act := {j₂ : ι₂ // A₂ (divFlow iStar) j₂ = b₂ j₂}; let Eact := {e : Edge G // iStar e = 0}
  let eqF (j₁ : ι₁) : StrongDual ℝ (Edge G → ℝ) :=
    ((LinearMap.proj j₁).comp (A₁.comp (divFlowLM G))).toContinuousLinearMap
  let ineqF (j₂ : A₂act) : StrongDual ℝ (Edge G → ℝ) :=
    ((LinearMap.proj j₂.1).comp (A₂.comp (divFlowLM G))).toContinuousLinearMap
  let edgeF (e : Eact) : StrongDual ℝ (Edge G → ℝ) := ContinuousLinearMap.proj e.1
  let f := Sum.elim (Sum.elim eqF (-eqF ·)) (Sum.elim ineqF edgeF)
  let g : StrongDual ℝ (Edge G → ℝ) := fderivWithin ℝ H (orthant (Edge G)) iStar
  have hnonneg : ∀ d : Edge G → ℝ, (∀ k, 0 ≤ f k d) → 0 ≤ g d := fun d hd ↦ by
    have hd_A₁ : A₁ (divFlow d) = 0 := by
      ext j₁; exact le_antisymm (neg_nonneg.1 (hd (.inl (.inr j₁)))) (hd (.inl (.inl j₁)))
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hevt_e : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), iStar + t • d ∈ orthant (Edge G) :=
      eventually_all.2 fun e ↦ by
        by_cases he : iStar e = 0
        · have hd_e : 0 ≤ d e := hd (Sum.inr (Sum.inr ⟨e, he⟩))
          exact hpos.mono fun _ ht ↦ by simpa [he] using mul_nonneg ht.le hd_e
        · exact (eventually_lt_add_mul <| lt_of_le_of_ne (hi_orth e) (Ne.symm he)).mono fun _ h ↦
            h.le
    have hevt_j₂ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), b₂ ≤ A₂ (divFlow (iStar + t • d)) :=
      eventually_all.2 fun j₂ ↦ by
        by_cases hj₂ : A₂ (divFlow iStar) j₂ = b₂ j₂
        · have hd_j : 0 ≤ A₂ (divFlow d) j₂ := hd (Sum.inr (Sum.inl ⟨j₂, hj₂⟩))
          exact hpos.mono fun _ ht ↦ by
            simpa [divFlow_add, divFlow_smul, hj₂] using mul_nonneg ht.le hd_j
        · exact (eventually_lt_add_mul (lt_of_le_of_ne (hi_M.2 j₂) (Ne.symm hj₂))).mono
            fun _ h ↦ by simpa [divFlow_add, divFlow_smul, smul_eq_mul] using h.le
    obtain ⟨t, ht_pos, ht_e, ht_j₂⟩ := (hpos.and (hevt_e.and hevt_j₂)).exists
    have hvar := fderivWithin_nonneg_of_isMinOn (C := C) ⟨hi_orth, hi_M⟩ hC_conv (fun _ hj ↦ hj.1)
      (by rw [← orthant_def (Edge G)]; exact hH.differentiableOn one_ne_zero iStar hi_orth)
      hi_min ⟨ht_e, by rw [divFlow_add, divFlow_smul, map_add, map_smul, hi_M.1, hd_A₁,
        smul_zero, add_zero], ht_j₂⟩
    rw [← orthant_def (Edge G), add_sub_cancel_left, map_smul, smul_eq_mul] at hvar
    exact nonneg_of_mul_nonneg_right hvar ht_pos
  obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g hnonneg
  let u₁ : ι₁ → ℝ := fun j₁ ↦ c (Sum.inl (Sum.inr j₁)) - c (Sum.inl (Sum.inl j₁))
  let u₂ : ι₂ → ℝ := fun j₂ ↦
    if h : A₂ (divFlow iStar) j₂ = b₂ j₂ then c (Sum.inr (Sum.inl ⟨j₂, h⟩)) else 0
  let lam : Edge G → ℝ := fun e ↦ if h : iStar e = 0 then c (Sum.inr (Sum.inr ⟨e, h⟩)) else 0
  let uStar : V → ℝ := linAdjoint A₁ u₁ - linAdjoint A₂ u₂
  have hgrad_eq : ∀ e₀ : Edge G, gradWithin H iStar e₀ - gradNode uStar e₀ = lam e₀ := fun e₀ ↦ by
    have hv := congrArg (fun φ : StrongDual ℝ (Edge G → ℝ) ↦ φ (basisVec e₀)) hcsum
    have hR : g (basisVec e₀) = gradWithin H iStar e₀ := rfl
    have h1 : (∑ x : ι₁, c (Sum.inl (Sum.inl x)) * eqF x (basisVec e₀)) +
        (∑ x : ι₁, c (Sum.inl (Sum.inr x)) * -eqF x (basisVec e₀)) =
        -∑ x : ι₁, u₁ x * A₁ (divFlow (basisVec e₀)) x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [u₁, eqF, divFlowLM]; ring
    have h2 : ∑ x : A₂act, c (Sum.inr (Sum.inl x)) * ineqF x (basisVec e₀) =
        ∑ x : ι₂, u₂ x * A₂ (divFlow (basisVec e₀)) x := by
      rw [sum_subtype_ite (fun j₂ ↦ A₂ (divFlow iStar) j₂ = b₂ j₂) _]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [u₂, ineqF]; split_ifs <;> simp [divFlowLM]
    have h3 : ∑ x : Eact, c (Sum.inr (Sum.inr x)) * edgeF x (basisVec e₀) = lam e₀ := by
      rw [sum_subtype_ite (fun e : Edge G ↦ iStar e = 0) _, Finset.sum_eq_single e₀ (fun _ _ he ↦
        by simp [edgeF, basisVec_apply_of_ne he]) (fun h ↦ absurd (Finset.mem_univ e₀) h)]
      dsimp only [lam, edgeF]; split_ifs <;> simp [basisVec_apply_self]
    have hgs : gradNode uStar e₀ = -∑ x : V, uStar x * divFlow (basisVec e₀) x := by
      have hibp := sum_mul_divFlow_eq_neg_sum_mul_gradNode uStar (basisVec e₀)
      rw [Finset.sum_eq_single e₀ (fun _ _ he ↦ by rw [basisVec_apply_of_ne he, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ e₀) h), basisVec_apply_self, one_mul] at hibp; linarith
    have hL : (∑ k, c k • f k) (basisVec e₀) = gradNode uStar e₀ + lam e₀ := by
      rw [FunLike.coe_sum, Finset.sum_apply]; simp only [f, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_apply]
      rw [h1, h2, h3, sum_mul_eq_sum_linAdjoint_mul A₁ u₁, sum_mul_eq_sum_linAdjoint_mul A₂ u₂, hgs]
      simp only [uStar, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
    linarith [hv, hR, hL]
  refine ⟨u₁, u₂, fun e ↦ ?_, fun j₂ ↦ ?_, hi_M.1⟩
  · rw [hgrad_eq e]; by_cases he : iStar e = 0
    · simpa [lam, he] using hc_nn _
    · simpa [lam, he] using hi_orth e
  · by_cases hj₂ : A₂ (divFlow iStar) j₂ = b₂ j₂
    · simpa [u₂, hj₂] using hc_nn _
    · simpa [u₂, hj₂] using sub_nonneg.2 (hi_M.2 j₂)

/-- Sufficient first-order Karush–Kuhn–Tucker optimality for a convex `C¹` potential (`lem:4`,
part 2): any `(i, u₁, u₂)` solving the affine constitutive system minimizes `H` over
`{j ∈ orthant (Edge G) | A₁ (divFlow j) = b₁ ∧ b₂ ≤ A₂ (divFlow j)}`. -/
theorem beckmann_kkt_sufficiency_of_convex {V ι₁ ι₂ : Type*} [Fintype V] [Fintype ι₁]
    [Fintype ι₂] {G : Digraph V} (A₁ : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ))
    (A₂ : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₁ : ι₁ → ℝ) (b₂ : ι₂ → ℝ)
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) {i : Edge G → ℝ} (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ)
    (hconst : ∀ e : Edge G,
      min (i e) (gradWithin H i e - gradNode (linAdjoint A₁ u₁ - linAdjoint A₂ u₂) e) = 0)
    (hcomp : ∀ j : ι₂, min (A₂ (divFlow i) j - b₂ j) (u₂ j) = 0)
    (heq : A₁ (divFlow i) = b₁) :
    i ∈ BeckmannMinimizers G {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f} H := by
  have hi_orth : i ∈ orthant (Edge G) := fun e ↦ (hconst e) ▸ min_le_left _ _
  rw [mem_beckmannMinimizers_iff]
  refine ⟨hi_orth, ⟨heq, fun j ↦ sub_nonneg.1 ((hcomp j) ▸ min_le_left _ _)⟩,
    fun j ⟨hj_orth, hj_M⟩ ↦ ?_⟩
  let u := linAdjoint A₁ u₁ - linAdjoint A₂ u₂
  have hle : ∑ e : Edge G, gradWithin H i e * (j e - i e) ≤ H j - H i := by
    have ht := sub_ge_fderivWithin_of_convexOn_orthant (orthant_def _ ▸ hconv) hi_orth
      (by rw [← orthant_def (Edge G)]; exact hH.differentiableOn one_ne_zero i hi_orth) hj_orth
    rw [← orthant_def (Edge G), fderivWithin_orthant_apply] at ht; convert ht
  have hdecomp : ∑ e : Edge G, gradWithin H i e * (j e - i e) =
      (∑ e : Edge G, (gradWithin H i e - gradNode u e) * (j e - i e)) +
        ∑ j₂ : ι₂, u₂ j₂ * (A₂ (divFlow j) j₂ - A₂ (divFlow i) j₂) := by
    have hibp := sum_mul_divFlow_eq_neg_sum_mul_gradNode u (j - i)
    have hA₁ : A₁ (divFlow (j - i)) = 0 := by rw [divFlow_sub, map_sub, hj_M.1, heq, sub_self]
    have h1 : (∑ e : Edge G, gradWithin H i e * (j e - i e)) =
        (∑ e : Edge G, (gradWithin H i e - gradNode u e) * (j e - i e)) -
          ∑ x : V, u x * divFlow (j - i) x := by
      rw [sub_eq_add_neg, hibp, neg_neg, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
    rw [h1, sub_eq_add_neg]; congr 1
    simp only [u, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      ← sum_mul_eq_sum_linAdjoint_mul A₁ u₁, ← sum_mul_eq_sum_linAdjoint_mul A₂ u₂, hA₁]
    simp [divFlow_sub]
  refine sub_nonneg.1 (le_trans (hdecomp ▸ add_nonneg (Finset.sum_nonneg fun e _ ↦
    mul_sub_nonneg_of_min_eq_zero (hj_orth e) (hconst e)) (Finset.sum_nonneg fun j₂ _ ↦ by
      simpa [sub_sub_sub_cancel_right] using
        mul_sub_nonneg_of_min_eq_zero (sub_nonneg.2 (hj_M.2 j₂)) (hcomp j₂))) hle)

end AffineKKT

/-! ### 2. Affine Specializations and Sink Extension `G^ω` (Section 3.3) -/

section Specializations
variable {V : Type*} {G : Digraph V}

/-- Divergence constraint set `M` (`eq:M`) for the stationary minimal-time escape problem with
target set `S` and source distribution `μ`: `f = μ` off `S` and `f ≤ 0` on `S`. -/
def escapeDivSet (S : Set V) (μ : V → ℝ) : Set (V → ℝ) :=
  {f : V → ℝ | (∀ x ∉ S, f x = μ x) ∧ (∀ x ∈ S, f x ≤ 0)}
theorem escapeDivSet_def (S : Set V) (μ : V → ℝ) :
    escapeDivSet S μ = {f : V → ℝ | (∀ x ∉ S, f x = μ x) ∧ (∀ x ∈ S, f x ≤ 0)} := rfl
@[simp, grind =] theorem mem_escapeDivSet_iff {S : Set V} {μ f : V → ℝ} :
    f ∈ escapeDivSet S μ ↔ (∀ x ∉ S, f x = μ x) ∧ (∀ x ∈ S, f x ≤ 0) := Iff.rfl
private lemma singleton_set_eq (f : V → ℝ) :
    {g : V → ℝ | (LinearMap.id : (V → ℝ) →ₗ[ℝ] V → ℝ) g = f ∧
      (fun _ : Empty ↦ (0 : ℝ)) ≤ (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) g} = {f} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j ↦ j.elim⟩⟩
private noncomputable def escapeA₁ (S : Set V) : (V → ℝ) →ₗ[ℝ] ({x : V // x ∉ S} → ℝ) where
  toFun f x := f x.1; map_add' _ _ := rfl; map_smul' _ _ := rfl
private noncomputable def escapeA₂ (S : Set V) : (V → ℝ) →ₗ[ℝ] ({x : V // x ∈ S} → ℝ) where
  toFun f x := -f x.1; map_add' _ _ := by ext; simp [Pi.add_apply, add_comm]
  map_smul' _ _ := by ext; simp [Pi.smul_apply, smul_eq_mul]
private lemma escape_set_eq (S : Set V) (μ : V → ℝ) :
    {f : V → ℝ | escapeA₁ S f = (fun x ↦ μ x.1) ∧
      (fun _ : {x : V // x ∈ S} ↦ (0 : ℝ)) ≤ escapeA₂ S f} = escapeDivSet S μ :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ congr_fun h1 ⟨x, hx⟩, fun x hx ↦ neg_nonneg.1
    (h2 ⟨x, hx⟩)⟩, fun ⟨h1, h2⟩ ↦ ⟨funext fun x ↦ h1 x.1 x.2, fun x ↦ neg_nonneg.2 (h2 x.1 x.2)⟩⟩
private noncomputable def quadPot [Fintype V] (G : Digraph V) (i : Edge G → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : Edge G, (i e) ^ 2
private lemma contDiffOn_quadPot [Fintype V] (G : Digraph V) :
    ContDiffOn ℝ 1 (quadPot G) (orthant (Edge G)) :=
  (contDiff_const.mul (ContDiff.sum fun e _ ↦
    ((ContinuousLinearMap.proj e : (Edge G → ℝ) →L[ℝ] ℝ).contDiff.pow 2))).contDiffOn
private lemma convexOn_quadPot [Fintype V] (G : Digraph V) :
    ConvexOn ℝ (orthant (Edge G)) (quadPot G) :=
  ⟨convex_orthant (Edge G), fun x _ y _ a b ha hb hab ↦ by
    simp only [quadPot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ e : Edge G, (a * x e + b * y e) ^ 2 ≤
        a * ∑ e : Edge G, x e ^ 2 + b * ∑ e : Edge G, y e ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hsq : a * (a + b) * x e ^ 2 + b * (a + b) * y e ^ 2 - (a * x e + b * y e) ^ 2 =
          a * b * (x e - y e) ^ 2 := by ring
      rw [hab, mul_one, mul_one] at hsq
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x e - y e))]
    linarith⟩
private lemma gradWithin_quadPot [Fintype V] (G : Digraph V)
    {i : Edge G → ℝ} (hi : i ∈ orthant (Edge G)) (e : Edge G) :
    gradWithin (quadPot G) i e = i e := by
  have hd : HasFDerivAt (quadPot G) ((1 / 2 : ℝ) • ∑ e' : Edge G,
      (2 * i e') • (ContinuousLinearMap.proj e' : (Edge G → ℝ) →L[ℝ] ℝ)) i :=
    (HasFDerivAt.fun_sum fun e' _ ↦ by simpa [one_mul, pow_one, mul_comm, mul_assoc] using
      ((ContinuousLinearMap.proj e' : (Edge G → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := i)).pow 2
      ).const_smul (1 / 2 : ℝ)
  rw [gradWithin_apply, partialDerivWithin_def, hd.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_orthant (Edge G) i hi)]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single e (fun _ _ he' ↦ by rw [basisVec_apply_of_ne he', mul_zero])
    (fun h ↦ absurd (Finset.mem_univ e) h), basisVec_apply_self, mul_one]; ring
private lemma sum_subtype_mul_basisVec (P : V → Prop) [Fintype {y : V // P y}]
    (v : {y : V // P y} → ℝ) (x : V) : (∑ j : {y : V // P y}, v j * basisVec x j.1) =
      (by classical exact (if h : P x then v ⟨x, h⟩ else 0)) := by
  classical split_ifs with hx
  · rw [Finset.sum_eq_single ⟨x, hx⟩ (fun _ _ hj ↦ by rw [basisVec_apply_of_ne
      (fun h ↦ hj (Subtype.ext h)), mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
      basisVec_apply_self, mul_one]
  · exact Finset.sum_eq_zero fun j _ ↦ by
      rw [basisVec_apply_of_ne (fun h ↦ hx (by subst h; exact j.2)), mul_zero]
section SpecializationsFinite
variable [Fintype V]

/-- Divergence constraint set `M` for the capacity problem between `S⁻` (`Sneg`) and `S⁺`
(`Spos`): nonnegative and summing to `1` on `Sneg`, zero off `Sneg ∪ Spos`, and nonpositive on
`Spos`. -/
noncomputable def capacityDivSet (Sneg Spos : Set V) : Set (V → ℝ) :=
  {f : V → ℝ | (∀ x ∈ Sneg, 0 ≤ f x) ∧ (∀ x ∉ Sneg ∪ Spos, f x = 0) ∧
    (∀ x ∈ Spos, f x ≤ 0) ∧ (by classical exact ∑ x : V, if x ∈ Sneg then f x else 0) = (1 : ℝ)}
theorem capacityDivSet_def (Sneg Spos : Set V) :
    capacityDivSet Sneg Spos =
      {f : V → ℝ | (∀ x ∈ Sneg, 0 ≤ f x) ∧ (∀ x ∉ Sneg ∪ Spos, f x = 0) ∧
        (∀ x ∈ Spos, f x ≤ 0) ∧
        (by classical exact ∑ x : V, if x ∈ Sneg then f x else 0) = (1 : ℝ)} := rfl
@[simp, grind =] theorem mem_capacityDivSet_iff {Sneg Spos : Set V} {f : V → ℝ} :
    f ∈ capacityDivSet Sneg Spos ↔
      (∀ x ∈ Sneg, 0 ≤ f x) ∧ (∀ x ∉ Sneg ∪ Spos, f x = 0) ∧
        (∀ x ∈ Spos, f x ≤ 0) ∧
        (by classical exact ∑ x : V, if x ∈ Sneg then f x else 0) = (1 : ℝ) := Iff.rfl
private lemma linAdjoint_id_sub_zero (u : V → ℝ) (v : Empty → ℝ) :
    linAdjoint (LinearMap.id : (V → ℝ) →ₗ[ℝ] V → ℝ) u -
      linAdjoint (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) v = u := by rw [linAdjoint_id]; ext; simp

/-- First-order KKT necessity for the long-term Beckmann problem (`eq:long_term`, `M = {f}`). -/
theorem beckmann_long_term_necessity (f : V → ℝ) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {iStar : Edge G → ℝ}
    (hi : iStar ∈ BeckmannMinimizers G {f} H) : ∃ u : V → ℝ,
      (∀ e : Edge G, min (iStar e) (gradWithin H iStar e - gradNode u e) = 0) ∧
        divFlow iStar = f := by
  rw [← singleton_set_eq f] at hi; obtain ⟨u₁, _, hc, _, hd⟩ := beckmann_kkt_necessity
    (LinearMap.id : (V → ℝ) →ₗ[ℝ] V → ℝ) (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) f 0 hH hi
  rw [linAdjoint_id_sub_zero] at hc; exact ⟨u₁, hc, hd⟩

/-- Convex KKT sufficiency for the long-term Beckmann problem (`eq:long_term`, `M = {f}`). -/
theorem beckmann_long_term_sufficiency_of_convex (f : V → ℝ) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) {i : Edge G → ℝ} (u : V → ℝ)
    (hconst : ∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0)
    (hdiv : divFlow i = f) : i ∈ BeckmannMinimizers G {f} H := by
  rw [← singleton_set_eq f]
  refine beckmann_kkt_sufficiency_of_convex (LinearMap.id : (V → ℝ) →ₗ[ℝ] V → ℝ)
    (0 : (V → ℝ) →ₗ[ℝ] Empty → ℝ) f 0 hH hconv u Empty.elim ?_ (fun j ↦ j.elim) hdiv
  rwa [linAdjoint_id_sub_zero]

/-- Complete KKT characterization (`eq:long_term`) of minimizers for a convex `C¹` potential over
a singleton divergence set `{f}`. -/
theorem beckmannMinimizers_singleton_iff (f : V → ℝ) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) (i : Edge G → ℝ) :
    i ∈ BeckmannMinimizers G {f} H ↔
      (∃ u : V → ℝ, ∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        divFlow i = f :=
  ⟨fun hi ↦ let ⟨u, hc, hd⟩ := beckmann_long_term_necessity f hH hi; ⟨⟨u, hc⟩, hd⟩,
   fun ⟨⟨u, hc⟩, hd⟩ ↦ beckmann_long_term_sufficiency_of_convex f hH hconv u hc hd⟩
omit [Fintype V] in
private lemma escape_linAdjoint_eq (S : Set V) [Fintype {x : V // x ∉ S}]
    [Fintype {x : V // x ∈ S}] (u₁ : {x : V // x ∉ S} → ℝ) (u₂ : {x : V // x ∈ S} → ℝ) (x : V) :
    (linAdjoint (escapeA₁ S) u₁ - linAdjoint (escapeA₂ S) u₂) x =
      (by classical exact (if hx : x ∈ S then u₂ ⟨x, hx⟩ else u₁ ⟨x, hx⟩)) := by
  classical
  rw [Pi.sub_apply, linAdjoint_apply, linAdjoint_apply, show ∑ j : {y : V // y ∈ S},
    u₂ j * escapeA₂ S (basisVec x) j = -∑ j : {y : V // y ∈ S}, u₂ j * basisVec x j.1 from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [escapeA₂]]
  simp only [escapeA₁, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_subtype_mul_basisVec, sum_subtype_mul_basisVec]; split_ifs <;> ring

/-- First-order KKT necessity (`eq:eikonal`) for the stationary minimal-time escape problem over
`escapeDivSet S μ`. -/
theorem beckmann_escape_necessity (S : Set V) (μ : V → ℝ) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {iStar : Edge G → ℝ}
    (hi : iStar ∈ BeckmannMinimizers G (escapeDivSet S μ) H) : ∃ u : V → ℝ,
      (∀ e : Edge G, min (iStar e) (gradWithin H iStar e - gradNode u e) = 0) ∧
        (∀ x ∈ S, min (-divFlow iStar x) (u x) = 0) ∧ (∀ x ∉ S, divFlow iStar x = μ x) := by
  classical
  let := Fintype.ofFinite {x : V // x ∉ S}; let := Fintype.ofFinite {x : V // x ∈ S}
  rw [← escape_set_eq S μ] at hi; obtain ⟨u₁, u₂, hconst, hcomp, heq⟩ :=
    beckmann_kkt_necessity (escapeA₁ S) (escapeA₂ S) (fun x ↦ μ x.1) 0 hH hi
  let u := linAdjoint (escapeA₁ S) u₁ - linAdjoint (escapeA₂ S) u₂
  refine ⟨u, hconst, fun x hx ↦ ?_, fun x hx ↦ congr_fun heq ⟨x, hx⟩⟩
  have h := escape_linAdjoint_eq S u₁ u₂ x
  simpa [escapeA₂, show u x = u₂ ⟨x, hx⟩ by dsimp only [u]; split_ifs at h; exact h] using
    hcomp ⟨x, hx⟩

/-- Complete KKT characterization (`eq:eikonal`) of minimizers for a convex `C¹` potential over
`escapeDivSet S μ`. -/
theorem beckmannMinimizers_escape_iff (S : Set V) (μ : V → ℝ) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) (i : Edge G → ℝ) :
    i ∈ BeckmannMinimizers G (escapeDivSet S μ) H ↔ ∃ u : V → ℝ,
      (∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        (∀ x ∈ S, min (-divFlow i x) (u x) = 0) ∧ (∀ x ∉ S, divFlow i x = μ x) := by
  classical
  refine ⟨fun hi ↦ beckmann_escape_necessity S μ hH hi, fun ⟨u, hc, hs, hns⟩ ↦ ?_⟩
  let := Fintype.ofFinite {x : V // x ∉ S}; let := Fintype.ofFinite {x : V // x ∈ S}
  rw [← escape_set_eq S μ]
  have hu : linAdjoint (escapeA₁ S) (u ·.1) - linAdjoint (escapeA₂ S) (u ·.1) = u := by
    ext x; rw [escape_linAdjoint_eq]; split_ifs <;> rfl
  exact beckmann_kkt_sufficiency_of_convex (escapeA₁ S) (escapeA₂ S) (μ ·.1) 0 hH hconv
    (u ·.1) (u ·.1) (by rw [hu]; exact hc) (fun j ↦ by simpa [escapeA₂] using hs j.1 j.2)
    (funext fun x ↦ hns x.1 x.2)

/-- Counterexample showing that the literal KKT system `eq:capacity` (omitting the scalar Lagrange
multiplier `c : ℝ` for `∑ x ∈ S⁻, divFlow i x = 1`) is unsatisfiable at a genuine minimizer of a
convex `C¹` potential on a two-vertex one-edge digraph. -/
theorem capacity_kkt_literal_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (Sneg Spos : Set V)
      (H : (Edge G → ℝ) → ℝ) (iStar : Edge G → ℝ),
      Disjoint Sneg Spos ∧ ContDiffOn ℝ 1 H (orthant (Edge G)) ∧
        ConvexOn ℝ (orthant (Edge G)) H ∧
        iStar ∈ BeckmannMinimizers G (capacityDivSet Sneg Spos) H ∧ ¬ ∃ u : V → ℝ,
          (∀ e : Edge G, min (iStar e) (gradWithin H iStar e - gradNode u e) = 0) ∧
          (∀ x ∈ Sneg, min (divFlow iStar x) (-u x) = 0) ∧
          (∀ x ∉ Sneg ∪ Spos, divFlow iStar x = 0) ∧
          (∀ x ∈ Spos, min (-divFlow iStar x) (u x) = 0) ∧
          (by classical exact ∑ x : V, if x ∈ Sneg then divFlow iStar x else 0) = (1 : ℝ) := by
  let G : Digraph (Fin 2) := ⟨fun x y ↦ x = 0 ∧ y = 1⟩
  let e₀ : Edge G := Edge.mk' (show G.Adj 0 1 from ⟨rfl, rfl⟩)
  have he_uniq : ∀ e : Edge G, e = e₀ := fun e ↦ Edge.ext e.adj.1 e.adj.2
  let iStar : Edge G → ℝ := fun _ ↦ 1
  have hdiv_all : ∀ j : Edge G → ℝ, divFlow j 0 = j e₀ ∧ divFlow j 1 = -j e₀ := fun j ↦ by
    classical
    rw [divFlow_def, divFlow_def]; simp only [Finset.sum_eq_single e₀ (fun e _ he ↦
      absurd (he_uniq e) he) (fun h ↦ absurd (Finset.mem_univ e₀) h), e₀, Edge.src_mk',
      Edge.dst_mk']; constructor <;> norm_num
  have hmin : iStar ∈ BeckmannMinimizers G (capacityDivSet {0} {1}) (quadPot G) := by
    rw [mem_beckmannMinimizers_iff, mem_capacityDivSet_iff]
    refine ⟨fun _ ↦ zero_le_one,
      ⟨fun x hx ↦ by simp [Set.mem_singleton_iff.1 hx, (hdiv_all _).1, iStar],
       fun x hx ↦ absurd (by fin_cases x <;> simp) hx,
       fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx, (hdiv_all _).2]; norm_num [iStar],
       by classical rw [Fin.sum_univ_two]; simp [(hdiv_all iStar).1, iStar]⟩, fun j ⟨_, hjM⟩ ↦ ?_⟩
    have hj0 : j e₀ = 1 := by
      classical
      have hs := (mem_capacityDivSet_iff.1 hjM).2.2.2
      rw [Fin.sum_univ_two] at hs; simpa [(hdiv_all j).1] using hs
    exact (congrArg (quadPot G) (by ext e; rw [he_uniq e]; exact hj0)).ge
  refine ⟨Fin 2, inferInstance, G, {0}, {1}, quadPot G, iStar,
    Set.disjoint_singleton.2 (by decide), contDiffOn_quadPot G, convexOn_quadPot G, hmin, ?_⟩
  rintro ⟨u, hconst, hSneg, _, hSpos, _⟩
  have hm {x : ℝ} (h : min 1 x = 0) : x = 0 := by rcases min_cases 1 x with h' | h' <;> linarith
  have hc := hconst e₀; rw [gradWithin_quadPot G (fun _ ↦ zero_le_one) e₀, gradNode_def] at hc
  have h0 : min (1 : ℝ) (-u 0) = 0 := by simpa [(hdiv_all iStar).1] using hSneg 0 rfl
  have h1 : min (1 : ℝ) (u 1) = 0 := by simpa [(hdiv_all iStar).2] using hSpos 1 rfl
  linarith [hm h0, hm h1, hm (show min (1 : ℝ) (1 - (u 1 - u 0)) = 0 from hc)]
private noncomputable def capA₁ (Sneg Spos : Set V) :
    (V → ℝ) →ₗ[ℝ] (({x : V // x ∉ Sneg ∪ Spos} ⊕ Unit) → ℝ) where
  toFun f := Sum.elim (f ·.1) (fun _ ↦ by classical exact ∑ x : V, if x ∈ Sneg then f x else 0)
  map_add' _ _ := by
    classical
    ext (x | _); · rfl
    simp only [Sum.elim_inr, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := by
    classical
    ext (x | _); · rfl
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
private noncomputable def capA₂ (Sneg Spos : Set V) :
    (V → ℝ) →ₗ[ℝ] (({x : V // x ∈ Sneg} ⊕ {x : V // x ∈ Spos}) → ℝ) where
  toFun f := Sum.elim (f ·.1) (-f ·.1)
  map_add' _ _ := by ext (x | x) <;> simp [Pi.add_apply, add_comm]
  map_smul' _ _ := by ext (x | x) <;> simp [Pi.smul_apply, smul_eq_mul]
private lemma cap_linAdjoint_eq {Sneg Spos : Set V} (hdisj : Disjoint Sneg Spos)
    [Fintype {x : V // x ∉ Sneg ∪ Spos}] [Fintype {x : V // x ∈ Sneg}]
    [Fintype {x : V // x ∈ Spos}] (u₁ : {x : V // x ∉ Sneg ∪ Spos} ⊕ Unit → ℝ)
    (u₂ : {x : V // x ∈ Sneg} ⊕ {x : V // x ∈ Spos} → ℝ) (x : V) :
    (linAdjoint (capA₁ Sneg Spos) u₁ - linAdjoint (capA₂ Sneg Spos) u₂) x =
      (by classical exact (if hx : x ∈ Sneg then u₁ (Sum.inr ()) - u₂ (Sum.inl ⟨x, hx⟩)
        else if hx' : x ∈ Spos then u₂ (Sum.inr ⟨x, hx'⟩)
        else u₁ (Sum.inl ⟨x, fun h ↦ h.elim hx hx'⟩))) := by
  classical
  rw [Pi.sub_apply, linAdjoint_apply, linAdjoint_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hunit : (∑ _ : Unit, u₁ (Sum.inr ()) * capA₁ Sneg Spos (basisVec x) (Sum.inr ())) =
      if x ∈ Sneg then u₁ (Sum.inr ()) else 0 := by
    simp only [Fintype.sum_unique, capA₁, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    rw [Finset.sum_eq_single x (fun _ _ hy ↦ by split_ifs <;> [exact basisVec_apply_of_ne hy; rfl])
      (fun h ↦ absurd (Finset.mem_univ x) h)]; split_ifs <;> simp [basisVec_apply_self]
  have hA₂_neg : ∑ j : {y : V // y ∈ Spos},
      u₂ (Sum.inr j) * capA₂ Sneg Spos (basisVec x) (Sum.inr j) =
      -∑ j : {y : V // y ∈ Spos}, u₂ (Sum.inr j) * basisVec x j.1 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [capA₂]
  simp only [capA₁, capA₂, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] at *
  rw [hunit, hA₂_neg, sum_subtype_mul_basisVec, sum_subtype_mul_basisVec, sum_subtype_mul_basisVec]
  by_cases h1 : x ∈ Sneg
  · simp [h1, Set.disjoint_left.1 hdisj h1]
  · by_cases h2 : x ∈ Spos <;> simp [h1, h2]
private lemma cap_set_eq (Sneg Spos : Set V) :
    {f : V → ℝ | capA₁ Sneg Spos f =
        Sum.elim (0 : {x : V // x ∉ Sneg ∪ Spos} → ℝ) (fun _ ↦ (1 : ℝ)) ∧
      (fun _ : {x : V // x ∈ Sneg} ⊕ {x : V // x ∈ Spos} ↦ (0 : ℝ)) ≤ capA₂ Sneg Spos f} =
      capacityDivSet Sneg Spos := by
  classical ext f; rw [Set.mem_ofPred_eq, mem_capacityDivSet_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ h2 (Sum.inl ⟨x, hx⟩), fun x hx ↦ congr_fun h1
    (Sum.inl ⟨x, hx⟩), fun x hx ↦ neg_nonneg.1 (h2 (Sum.inr ⟨x, hx⟩)), congr_fun h1 (Sum.inr ())⟩,
    fun ⟨hn, h0, hp, hs⟩ ↦ ⟨funext fun z ↦ by rcases z with x | _ <;> [exact h0 x.1 x.2; exact hs],
      fun z ↦ by rcases z with x | x <;> [exact hn x.1 x.2; exact neg_nonneg.2 (hp x.1 x.2)]⟩⟩

/-- Repaired first-order KKT necessity (`eq:capacity`) for the capacity problem over
`capacityDivSet Sneg Spos` under `Disjoint Sneg Spos`, including the scalar normalization
multiplier `c : ℝ` on `Sneg`. -/
theorem beckmann_capacity_necessity {Sneg Spos : Set V} (hdisj : Disjoint Sneg Spos)
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {iStar : Edge G → ℝ}
    (hi : iStar ∈ BeckmannMinimizers G (capacityDivSet Sneg Spos) H) : ∃ (u : V → ℝ) (c : ℝ),
      (∀ e : Edge G, min (iStar e) (gradWithin H iStar e - gradNode u e) = 0) ∧
        (∀ x ∈ Sneg, min (divFlow iStar x) (c - u x) = 0) ∧
        (∀ x ∉ Sneg ∪ Spos, divFlow iStar x = 0) ∧
        (∀ x ∈ Spos, min (-divFlow iStar x) (u x) = 0) ∧
        (by classical exact ∑ x : V, if x ∈ Sneg then divFlow iStar x else 0) = (1 : ℝ) := by
  classical
  let := Fintype.ofFinite {x : V // x ∉ Sneg ∪ Spos}
  let := Fintype.ofFinite {x : V // x ∈ Sneg}; let := Fintype.ofFinite {x : V // x ∈ Spos}
  rw [← cap_set_eq Sneg Spos] at hi
  obtain ⟨u₁, u₂, hconst, hcomp, heq⟩ := beckmann_kkt_necessity (capA₁ Sneg Spos)
    (capA₂ Sneg Spos) (Sum.elim (0 : {x : V // x ∉ Sneg ∪ Spos} → ℝ) (fun _ ↦ (1 : ℝ))) 0 hH hi
  let u := linAdjoint (capA₁ Sneg Spos) u₁ - linAdjoint (capA₂ Sneg Spos) u₂
  refine ⟨u, u₁ (Sum.inr ()), hconst, fun x hx ↦ ?_,
    fun x hx ↦ congr_fun heq (Sum.inl ⟨x, hx⟩), fun x hx ↦ ?_, congr_fun heq (Sum.inr ())⟩
  · have h := cap_linAdjoint_eq hdisj u₁ u₂ x
    simpa [capA₂, show u₁ (Sum.inr ()) - u x = u₂ (Sum.inl ⟨x, hx⟩) by
      dsimp only [u] at *; split_ifs at h; linarith] using hcomp (Sum.inl ⟨x, hx⟩)
  · have hx_neg : x ∉ Sneg := Set.disjoint_right.1 hdisj hx
    have h := cap_linAdjoint_eq hdisj u₁ u₂ x
    simpa [capA₂, show u x = u₂ (Sum.inr ⟨x, hx⟩) by dsimp only [u]; split_ifs at h; exact h] using
      hcomp (Sum.inr ⟨x, hx⟩)

/-- Complete repaired KKT characterization (`eq:capacity`) of minimizers for a convex `C¹`
potential over `capacityDivSet Sneg Spos` under `Disjoint Sneg Spos`. -/
theorem beckmannMinimizers_capacity_iff {Sneg Spos : Set V} (hdisj : Disjoint Sneg Spos)
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) (i : Edge G → ℝ) :
    i ∈ BeckmannMinimizers G (capacityDivSet Sneg Spos) H ↔ ∃ (u : V → ℝ) (c : ℝ),
      (∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        (∀ x ∈ Sneg, min (divFlow i x) (c - u x) = 0) ∧
        (∀ x ∉ Sneg ∪ Spos, divFlow i x = 0) ∧ (∀ x ∈ Spos, min (-divFlow i x) (u x) = 0) ∧
        (by classical exact ∑ x : V, if x ∈ Sneg then divFlow i x else 0) = (1 : ℝ) := by
  classical
  refine ⟨fun hi ↦ beckmann_capacity_necessity hdisj hH hi,
    fun ⟨u, c, hc, hsneg, h0, hspos, hsum⟩ ↦ ?_⟩
  let := Fintype.ofFinite {x : V // x ∉ Sneg ∪ Spos}
  let := Fintype.ofFinite {x : V // x ∈ Sneg}; let := Fintype.ofFinite {x : V // x ∈ Spos}
  rw [← cap_set_eq Sneg Spos]
  let u₁ : {x : V // x ∉ Sneg ∪ Spos} ⊕ Unit → ℝ := Sum.elim (u ·.1) (fun _ ↦ c)
  let u₂ : {x : V // x ∈ Sneg} ⊕ {x : V // x ∈ Spos} → ℝ := Sum.elim (c - u ·.1) (u ·.1)
  have hu : linAdjoint (capA₁ Sneg Spos) u₁ - linAdjoint (capA₂ Sneg Spos) u₂ = u := by
    ext x; rw [cap_linAdjoint_eq hdisj]
    split_ifs <;> simp only [u₁, u₂, Sum.elim_inl, Sum.elim_inr, sub_sub_cancel]
  refine beckmann_kkt_sufficiency_of_convex (capA₁ Sneg Spos) (capA₂ Sneg Spos)
    (Sum.elim (0 : {x : V // x ∉ Sneg ∪ Spos} → ℝ) (fun _ ↦ (1 : ℝ))) 0 hH hconv u₁ u₂
    (by rw [hu]; exact hc) ?_ (by ext z; rcases z with x | _ <;> [exact h0 x.1 x.2; exact hsum])
  rintro (x | x) <;> [simpa [capA₂, u₂] using hsneg x.1 x.2; simpa [capA₂, u₂] using hspos x.1 x.2]

end SpecializationsFinite
end Specializations

/-! ### 3. Sink Extension `G^ω` (Section 3.3, Remark) -/

section SinkExtension

/-- Sink-extended digraph `G^ω` on `V ⊕ Unit`, retaining all edges of `G` on `V` and adding one
edge `(Sum.inl x, Sum.inr ())` for every `x ∈ S`. -/
def sinkDigraph {V : Type*} (G : Digraph V) (S : Set V) : Digraph (V ⊕ Unit) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y | Sum.inl x, Sum.inr () => x ∈ S | Sum.inr (), _ => False
theorem sinkDigraph_def {V : Type*} (G : Digraph V) (S : Set V) :
    (sinkDigraph G S).Adj = fun a b ↦ match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y | Sum.inl x, Sum.inr () => x ∈ S
      | Sum.inr (), _ => False := rfl
@[grind =] theorem sinkDigraph_adj {V : Type*} (G : Digraph V) (S : Set V)
    (a b : V ⊕ Unit) : (sinkDigraph G S).Adj a b ↔
      (∃ x y : V, a = Sum.inl x ∧ b = Sum.inl y ∧ G.Adj x y) ∨
      (∃ x : V, x ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr ()) := by
  rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩ <;> simp [sinkDigraph]
@[simp] theorem sinkDigraph_adj_inl_inl {V : Type*} (G : Digraph V) (S : Set V) (x y : V) :
    (sinkDigraph G S).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := Iff.rfl
@[simp] theorem sinkDigraph_adj_inl_inr {V : Type*} (G : Digraph V) (S : Set V) (x : V) :
    (sinkDigraph G S).Adj (Sum.inl x) (Sum.inr ()) ↔ x ∈ S := Iff.rfl
@[simp] theorem sinkDigraph_not_adj_inr {V : Type*} (G : Digraph V) (S : Set V) (b : V ⊕ Unit) :
    ¬(sinkDigraph G S).Adj (Sum.inr ()) b := by simp [sinkDigraph]

/-- Embed an edge `e : Edge G` into `Edge (sinkDigraph G S)`. -/
def Edge.toSink {V : Type*} {G : Digraph V} (S : Set V) (e : Edge G) : Edge (sinkDigraph G S) :=
  Edge.mk' (x := Sum.inl e.src) (y := Sum.inl e.dst) e.adj
theorem Edge.toSink_def {V : Type*} {G : Digraph V} (S : Set V) (e : Edge G) :
    e.toSink S = Edge.mk' (x := Sum.inl e.src) (y := Sum.inl e.dst) e.adj := rfl
@[simp, grind =] theorem Edge.toSink_src {V : Type*} {G : Digraph V} (S : Set V) (e : Edge G) :
    (e.toSink S).src = Sum.inl e.src := rfl
@[simp, grind =] theorem Edge.toSink_dst {V : Type*} {G : Digraph V} (S : Set V) (e : Edge G) :
    (e.toSink S).dst = Sum.inl e.dst := rfl
theorem Edge.toSink_injective {V : Type*} {G : Digraph V} (S : Set V) :
    Function.Injective (Edge.toSink S (G := G)) := fun _ _ h ↦
  Edge.ext (Sum.inl.inj (congrArg Edge.src h)) (Sum.inl.inj (congrArg Edge.dst h))

/-- Directed sink edge `(x, ω)` for `x ∈ S`. -/
def sinkEdge {V : Type*} {G : Digraph V} {S : Set V} {x : V} (hx : x ∈ S) :
    Edge (sinkDigraph G S) := Edge.mk' (x := Sum.inl x) (y := Sum.inr ()) hx
theorem sinkEdge_def {V : Type*} {G : Digraph V} {S : Set V} {x : V} (hx : x ∈ S) :
    sinkEdge (G := G) hx = Edge.mk' (x := Sum.inl x) (y := Sum.inr ()) hx := rfl
@[simp, grind =] theorem sinkEdge_src {V : Type*} {G : Digraph V} {S : Set V} {x : V}
    (hx : x ∈ S) : (sinkEdge (G := G) hx).src = Sum.inl x := rfl
@[simp, grind =] theorem sinkEdge_dst {V : Type*} {G : Digraph V} {S : Set V} {x : V}
    (hx : x ∈ S) : (sinkEdge (G := G) hx).dst = Sum.inr () := rfl

/-- Partition of `Edge (sinkDigraph G S)` into `Edge G` and `{x : V // x ∈ S}`. -/
def sinkEdgeEquiv {V : Type*} (G : Digraph V) (S : Set V) :
    Edge (sinkDigraph G S) ≃ Edge G ⊕ {x : V // x ∈ S} where
  toFun
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => Sum.inl (Edge.mk' h)
    | ⟨(Sum.inl x, Sum.inr ()), h⟩ => Sum.inr ⟨x, h⟩
    | ⟨(Sum.inr (), _), h⟩ => h.elim
  invFun := Sum.elim (Edge.toSink S) (fun x ↦ sinkEdge x.2)
  left_inv e := by rcases e with ⟨⟨a | ⟨⟩, b | ⟨⟩⟩, h⟩ <;> [rfl; rfl; exact h.elim; exact h.elim]
  right_inv e := by rcases e with e | ⟨x, hx⟩ <;> rfl

private lemma sinkEdge_cases {V : Type*} {G : Digraph V} (S : Set V) (e : Edge (sinkDigraph G S)) :
    (∃ e₀ : Edge G, e = e₀.toSink S) ∨ ∃ x : {x : V // x ∈ S}, e = sinkEdge (G := G) x.2 := by
  rcases e with ⟨⟨a | ⟨⟩, b | ⟨⟩⟩, h⟩ <;> [exact .inl ⟨Edge.mk' h, Edge.ext rfl rfl⟩;
    exact .inr ⟨⟨a, h⟩, Edge.ext rfl rfl⟩; exact h.elim; exact h.elim]

/-- Restrict a flow `j` on `G^ω` to the original edges `Edge G`. -/
def sinkEdgeRestrict {V : Type*} {G : Digraph V} (S : Set V)
    (j : Edge (sinkDigraph G S) → ℝ) (e : Edge G) : ℝ := j (e.toSink S)
theorem sinkEdgeRestrict_def {V : Type*} {G : Digraph V} (S : Set V)
    (j : Edge (sinkDigraph G S) → ℝ) : sinkEdgeRestrict S j = fun e ↦ j (e.toSink S) := rfl
@[simp, grind =] theorem sinkEdgeRestrict_apply {V : Type*} {G : Digraph V} (S : Set V)
    (j : Edge (sinkDigraph G S) → ℝ) (e : Edge G) : sinkEdgeRestrict S j e = j (e.toSink S) := rfl

/-- Lift a flow `i` on `G` to `G^ω` by assigning `-divFlow i x` to each sink edge `(x, ω)`. -/
noncomputable def sinkFlowExt {V : Type*} [Fintype V] {G : Digraph V} (S : Set V)
    (i : Edge G → ℝ) (e : Edge (sinkDigraph G S)) : ℝ :=
  match sinkEdgeEquiv G S e with | Sum.inl e₀ => i e₀ | Sum.inr x => -divFlow i x.1
theorem sinkFlowExt_def {V : Type*} [Fintype V] {G : Digraph V} (S : Set V) (i : Edge G → ℝ) :
    sinkFlowExt S i = fun e ↦ match sinkEdgeEquiv G S e with
      | Sum.inl e₀ => i e₀ | Sum.inr x => -divFlow i x.1 := rfl
@[simp, grind =] theorem sinkFlowExt_toSink {V : Type*} [Fintype V] {G : Digraph V} (S : Set V)
    (i : Edge G → ℝ) (e : Edge G) : sinkFlowExt S i (e.toSink S) = i e := rfl
@[simp, grind =] theorem sinkFlowExt_sinkEdge {V : Type*} [Fintype V] {G : Digraph V}
    (S : Set V) (i : Edge G → ℝ) {x : V} (hx : x ∈ S) :
    sinkFlowExt S i (sinkEdge hx) = -divFlow i x := rfl
@[simp, grind =] theorem sinkEdgeRestrict_sinkFlowExt {V : Type*} [Fintype V] {G : Digraph V}
    (S : Set V) (i : Edge G → ℝ) : sinkEdgeRestrict S (sinkFlowExt S i) = i := rfl

/-- Extend a potential `H` on `G` to `G^ω` by evaluating `H` on the `Edge G`-coordinates. -/
def sinkCostExt {V : Type*} {G : Digraph V} (S : Set V) (H : (Edge G → ℝ) → ℝ)
    (j : Edge (sinkDigraph G S) → ℝ) : ℝ := H (sinkEdgeRestrict S j)
theorem sinkCostExt_def {V : Type*} {G : Digraph V} (S : Set V) (H : (Edge G → ℝ) → ℝ) :
    sinkCostExt S H = fun j ↦ H (sinkEdgeRestrict S j) := rfl
@[simp, grind =] theorem sinkCostExt_apply {V : Type*} {G : Digraph V} (S : Set V)
    (H : (Edge G → ℝ) → ℝ) (j : Edge (sinkDigraph G S) → ℝ) :
    sinkCostExt S H j = H (sinkEdgeRestrict S j) := rfl

/-- Extended divergence target `μ - 1_ω` on `V ⊕ Unit`. -/
def sinkDiv {V : Type*} (μ : V → ℝ) : V ⊕ Unit → ℝ := Sum.elim μ (fun _ ↦ -1)
theorem sinkDiv_def {V : Type*} (μ : V → ℝ) : sinkDiv μ = Sum.elim μ (fun _ ↦ -1) := rfl
@[simp, grind =] theorem sinkDiv_inl {V : Type*} (μ : V → ℝ) (x : V) :
    sinkDiv μ (Sum.inl x) = μ x := rfl
@[simp, grind =] theorem sinkDiv_inr {V : Type*} (μ : V → ℝ) : sinkDiv μ (Sum.inr ()) = -1 := rfl
private lemma convexOn_sinkCostExt {V : Type*} {G : Digraph V} {S : Set V} {H : (Edge G → ℝ) → ℝ}
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) :
    ConvexOn ℝ (orthant (Edge (sinkDigraph G S))) (sinkCostExt S H) :=
  ⟨convex_orthant _, fun _ hx _ hy _ _ ha hb hab ↦
    hconv.2 (fun e ↦ hx (e.toSink S)) (fun e ↦ hy (e.toSink S)) ha hb hab⟩
section SinkProofs
variable {V : Type*} [Fintype V] {G : Digraph V}
private noncomputable def sinkRestrictCLM (S : Set V) :
    (Edge (sinkDigraph G S) → ℝ) →L[ℝ] (Edge G → ℝ) :=
  ContinuousLinearMap.pi fun e ↦ ContinuousLinearMap.proj (e.toSink S)
private lemma contDiffOn_sinkCostExt {S : Set V} {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) :
    ContDiffOn ℝ 1 (sinkCostExt S H) (orthant (Edge (sinkDigraph G S))) :=
  hH.comp (sinkRestrictCLM (G := G) S).contDiff.contDiffOn fun _ hj e ↦ hj (e.toSink S)
private lemma fderivWithin_sinkCostExt {S : Set V} {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {j : Edge (sinkDigraph G S) → ℝ}
    (hj : j ∈ orthant (Edge (sinkDigraph G S))) :
    fderivWithin ℝ (sinkCostExt S H) (orthant (Edge (sinkDigraph G S))) j =
      (fderivWithin ℝ H (orthant (Edge G)) (sinkEdgeRestrict S j)).comp
        (sinkRestrictCLM (G := G) S) :=
  have hm : MapsTo (sinkRestrictCLM (G := G) S) (orthant (Edge (sinkDigraph G S)))
      (orthant (Edge G)) := fun _ hx e' ↦ hx (e'.toSink S)
  ((hH.differentiableOn one_ne_zero (sinkEdgeRestrict S j) (hm hj)).hasFDerivWithinAt.comp j
    (sinkRestrictCLM (G := G) S).hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
    (uniqueDiffOn_orthant _ j hj)
private lemma gradWithin_sinkCostExt_toSink {S : Set V} {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {j : Edge (sinkDigraph G S) → ℝ}
    (hj : j ∈ orthant (Edge (sinkDigraph G S))) (e : Edge G) :
    gradWithin (sinkCostExt S H) j (e.toSink S) = gradWithin H (sinkEdgeRestrict S j) e := by
  have hR : sinkRestrictCLM (G := G) S (basisVec (e.toSink S)) = basisVec e := by
    ext e'; by_cases h : e' = e <;> simp [sinkRestrictCLM, h, (Edge.toSink_injective S).ne]
  rw [gradWithin_apply, partialDerivWithin_def, fderivWithin_sinkCostExt hH hj,
    ContinuousLinearMap.comp_apply, hR, ← partialDerivWithin_def, ← gradWithin_apply]
private lemma gradWithin_sinkCostExt_sinkEdge {S : Set V} {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {j : Edge (sinkDigraph G S) → ℝ}
    (hj : j ∈ orthant (Edge (sinkDigraph G S))) {x : V} (hx : x ∈ S) :
    gradWithin (sinkCostExt S H) j (sinkEdge (G := G) hx) = 0 := by
  have hR : sinkRestrictCLM (G := G) S (basisVec (sinkEdge (G := G) hx)) = 0 := by
    ext e'; simp only [sinkRestrictCLM, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, Pi.zero_apply]
    exact basisVec_apply_of_ne fun h ↦ Sum.inl_ne_inr (congrArg Edge.dst h)
  rw [gradWithin_apply, partialDerivWithin_def, fderivWithin_sinkCostExt hH hj,
    ContinuousLinearMap.comp_apply, hR, map_zero]
private lemma sum_sink_edges (S : Set V) [Fintype {y : V // y ∈ S}]
    [Fintype (Edge (sinkDigraph G S))] (g : Edge (sinkDigraph G S) → ℝ) :
    (∑ e : Edge (sinkDigraph G S), g e) =
      (∑ e : Edge G, g (e.toSink S)) + ∑ y : {y : V // y ∈ S}, g (sinkEdge y.2) := by
  rw [← (sinkEdgeEquiv G S).symm.sum_comp, Fintype.sum_sum_type]; rfl
private lemma divFlow_sink_inl (S : Set V) (j : Edge (sinkDigraph G S) → ℝ) (x : V) :
    divFlow j (Sum.inl x) = divFlow (sinkEdgeRestrict S j) x +
      (by classical exact if hx : x ∈ S then j (sinkEdge (G := G) hx) else 0) := by
  classical
  rw [divFlow_def, divFlow_def, sub_add_eq_add_sub, sum_sink_edges, sum_sink_edges]; congr 1
  · congr 1
    · exact Finset.sum_congr (congrArg (fun i ↦ @Finset.univ (Edge G) i) (Subsingleton.elim _ _))
        fun e _ ↦ by by_cases h : e.src = x <;> simp [h, sinkEdgeRestrict]
    · by_cases hx : x ∈ S
      · rw [Finset.sum_eq_single ⟨x, hx⟩ (fun y _ hy ↦ by
          simp [show y.1 ≠ x from fun h ↦ hy (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hx]
      · simp [hx, fun y : {y : V // y ∈ S} ↦ show y.1 ≠ x from fun h ↦ hx (h ▸ y.2)]
  · rw [← add_zero (∑ e : Edge G, if e.dst = x then sinkEdgeRestrict S j e else 0)]
    exact congrArg₂ (· + ·) (Finset.sum_congr (congrArg (fun i ↦ @Finset.univ (Edge G) i)
      (Subsingleton.elim _ _)) fun e _ ↦ by by_cases h : e.dst = x <;> simp [h, sinkEdgeRestrict])
      (Finset.sum_eq_zero fun _ _ ↦ by simp)
private lemma divFlow_sink_inr (S : Set V) [Fintype {y : V // y ∈ S}]
    (j : Edge (sinkDigraph G S) → ℝ) :
    divFlow j (Sum.inr ()) = -∑ y : {y : V // y ∈ S}, j (sinkEdge (G := G) y.2) := by
  rw [divFlow_def, ← zero_sub (∑ y : {y : V // y ∈ S}, j (sinkEdge (G := G) y.2))]; congr 1
  · exact Finset.sum_eq_zero fun e _ ↦ by
      simp [show e.src ≠ Sum.inr () from fun hs ↦ sinkDigraph_not_adj_inr G S _ (hs ▸ e.adj)]
  · rw [sum_sink_edges, ← zero_add (∑ y : {y : V // y ∈ S}, j (sinkEdge (G := G) y.2))]
    exact congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ ↦ by simp)
      (Finset.sum_congr (congrArg (fun i ↦ @Finset.univ {y : V // y ∈ S} i)
        (Subsingleton.elim _ _)) fun _ _ ↦ by simp)
private lemma divFlow_sinkFlowExt (S : Set V) {μ : V → ℝ} (hSμ : ∀ x ∈ S, μ x = 0)
    (hμ_sum : ∑ x : V, μ x = 1) {i : Edge G → ℝ} (hi_M : divFlow i ∈ escapeDivSet S μ) :
    divFlow (sinkFlowExt S i) = sinkDiv μ := by
  classical
  ext (x | ⟨⟩)
  · rw [divFlow_sink_inl, sinkDiv_inl, sinkEdgeRestrict_sinkFlowExt]; split_ifs with hx
    · rw [sinkFlowExt_sinkEdge, hSμ x hx]; ring
    · rw [add_zero]; exact hi_M.1 x hx
  · rw [divFlow_sink_inr, sinkDiv_inr]
    have hsub : ∑ y : {y : V // y ∈ S}, sinkFlowExt S i (sinkEdge (G := G) y.2) =
        -∑ z : V, if z ∈ S then divFlow i z else 0 := by
      simp only [sinkFlowExt_sinkEdge, Finset.sum_neg_distrib,
        sum_subtype_ite (· ∈ S) (fun y ↦ divFlow i y.1)]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl)
    have hsplit : (∑ z : V, if z ∈ S then divFlow i z else 0) + ∑ z : V, μ z =
        ∑ z : V, divFlow i z := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ ↦ by
        split_ifs with hz <;> [rw [hSμ z hz, add_zero]; rw [hi_M.1 z hz, zero_add]]
    linarith [sum_divFlow_eq_zero i]
private lemma sinkFlowExt_mem_orthant {S : Set V} {j : Edge G → ℝ}
    (hj_orth : j ∈ orthant (Edge G)) (hj_S : ∀ x ∈ S, divFlow j x ≤ 0) :
    sinkFlowExt S j ∈ orthant (Edge (sinkDigraph G S)) := fun e ↦ by
  rcases sinkEdge_cases S e with ⟨e₀, rfl⟩ | ⟨x, rfl⟩ <;>
    [exact hj_orth e₀; exact neg_nonneg.2 (hj_S x.1 x.2)]
private lemma mem_beckmannMinimizers_iff_sinkFlowExt (S : Set V) {μ : V → ℝ}
    (hSμ : ∀ x ∈ S, μ x = 0) (hμ_sum : ∑ x : V, μ x = 1) {H : (Edge G → ℝ) → ℝ}
    (i : Edge G → ℝ) :
    i ∈ BeckmannMinimizers G (escapeDivSet S μ) H ↔
      sinkFlowExt S i ∈ BeckmannMinimizers (sinkDigraph G S) {sinkDiv μ} (sinkCostExt S H) := by
  classical
  rw [mem_beckmannMinimizers_iff, mem_beckmannMinimizers_iff]; constructor
  · rintro ⟨hi_orth, hi_M, hi_min⟩
    refine ⟨sinkFlowExt_mem_orthant hi_orth hi_M.2, divFlow_sinkFlowExt S hSμ hμ_sum hi_M,
      fun ⦃j⦄ ⟨hj_orth, hj_M⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hj_M
    have hm (x : V) : divFlow (fun e ↦ j (e.toSink S)) x +
        (if hx : x ∈ S then j (sinkEdge (G := G) hx) else 0) = μ x := by
      simpa [divFlow_sink_inl, sinkEdgeRestrict_def, sinkDiv_inl] using congr_fun hj_M (Sum.inl x)
    simpa [sinkCostExt_apply, sinkEdgeRestrict_def] using hi_min ⟨fun e ↦ hj_orth (e.toSink S),
      fun x hx ↦ by simpa [hx] using hm x, fun x hx ↦ by
        have h := hm x; rw [dite_eq_left hx, hSμ x hx] at h; linarith [hj_orth (sinkEdge hx)]⟩
  · rintro ⟨hs_orth, hs_div, hs_min⟩; rw [Set.mem_singleton_iff] at hs_div
    refine ⟨fun e ↦ by simpa using hs_orth (e.toSink S), ⟨fun x hx ↦ by
      simpa [divFlow_sink_inl, sinkEdgeRestrict_sinkFlowExt, sinkDiv_inl, hx] using
        congr_fun hs_div (Sum.inl x),
      fun x hx ↦ neg_nonneg.1 (by simpa using hs_orth (sinkEdge (G := G) hx))⟩,
      fun j ⟨hj_orth, hj_M⟩ ↦ by simpa [sinkCostExt_apply] using hs_min (show sinkFlowExt S j ∈ _
        from ⟨sinkFlowExt_mem_orthant hj_orth hj_M.2, divFlow_sinkFlowExt S hSμ hμ_sum hj_M⟩)⟩

/-- Equivalence between the KKT multiplier systems of the escape problem (`eq:eikonal`) on `G`
and the long-term problem (`eq:long_term`) on `G^ω`, via `u x = v (Sum.inl x) - v (Sum.inr ())`. -/
theorem escape_kkt_iff_sink_long_term_kkt (S : Set V) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {i : Edge G → ℝ}
    (hi_orth : i ∈ orthant (Edge G)) (hi_S : ∀ x ∈ S, divFlow i x ≤ 0) :
    (∃ u : V → ℝ,
      (∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        (∀ x ∈ S, min (-divFlow i x) (u x) = 0)) ↔
      (∃ v : V ⊕ Unit → ℝ, ∀ e : Edge (sinkDigraph G S),
        min (sinkFlowExt S i e)
          (gradWithin (sinkCostExt S H) (sinkFlowExt S i) e - gradNode v e) = 0) := by
  have hs_orth := sinkFlowExt_mem_orthant hi_orth hi_S; constructor
  · rintro ⟨u, hconst, hS⟩; refine ⟨Sum.elim u (fun _ ↦ 0), fun e ↦ ?_⟩
    rcases sinkEdge_cases S e with ⟨e₀, rfl⟩ | ⟨x, rfl⟩
    · rw [sinkFlowExt_toSink, gradWithin_sinkCostExt_toSink hH hs_orth e₀,
        sinkEdgeRestrict_sinkFlowExt]; simpa [gradNode_def] using hconst e₀
    · rw [sinkFlowExt_sinkEdge, gradWithin_sinkCostExt_sinkEdge hH hs_orth x.2]
      simpa [gradNode_def] using hS x.1 x.2
  · rintro ⟨v, hv⟩; refine ⟨fun x ↦ v (Sum.inl x) - v (Sum.inr ()), fun e ↦ ?_, fun x hx ↦ ?_⟩
    · have h := hv (e.toSink S); rw [sinkFlowExt_toSink, gradWithin_sinkCostExt_toSink hH hs_orth e,
        sinkEdgeRestrict_sinkFlowExt] at h; simpa [gradNode_def] using h
    · have h := hv (sinkEdge (G := G) hx); rw [sinkFlowExt_sinkEdge,
        gradWithin_sinkCostExt_sinkEdge hH hs_orth hx] at h; simpa [gradNode_def] using h

/-- Equivalence deriving the minimal-time escape KKT characterization (`eq:eikonal`) from the
long-term KKT characterization (`eq:long_term`) on the sink-extended graph `G^ω`. -/
theorem beckmannMinimizers_escape_iff_sink (S : Set V) {μ : V → ℝ}
    (hSμ : ∀ x ∈ S, μ x = 0) (hμ_sum : ∑ x : V, μ x = 1) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) (i : Edge G → ℝ) :
    i ∈ BeckmannMinimizers G (escapeDivSet S μ) H ↔ ∃ u : V → ℝ,
      (∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        (∀ x ∈ S, min (-divFlow i x) (u x) = 0) ∧ (∀ x ∉ S, divFlow i x = μ x) := by
  classical
  rw [mem_beckmannMinimizers_iff_sinkFlowExt S hSμ hμ_sum,
    beckmannMinimizers_singleton_iff (sinkDiv μ) (contDiffOn_sinkCostExt hH)
      (convexOn_sinkCostExt hconv)]; constructor
  · rintro ⟨⟨v, hv⟩, hdiv⟩
    have hi_orth : i ∈ orthant (Edge G) := fun e ↦ by
      simpa using (hv (e.toSink S)) ▸ min_le_left _ _
    have hi_S : ∀ x ∈ S, divFlow i x ≤ 0 := fun x hx ↦ by
      have h := (hv (sinkEdge (G := G) hx)) ▸ min_le_left _ _; simp only [sinkFlowExt_sinkEdge] at h
      linarith
    obtain ⟨u, hconst, hS⟩ := (escape_kkt_iff_sink_long_term_kkt S hH hi_orth hi_S).2 ⟨v, hv⟩
    exact ⟨u, hconst, hS, fun x hx ↦ by
      simpa [divFlow_sink_inl, sinkEdgeRestrict_sinkFlowExt, sinkDiv_inl, hx] using
        congr_fun hdiv (Sum.inl x)⟩
  · rintro ⟨u, hconst, hS, hnS⟩
    have hi_S : ∀ x ∈ S, divFlow i x ≤ 0 := fun x hx ↦ by
      have h := (hS x hx) ▸ min_le_left _ _; linarith
    exact ⟨(escape_kkt_iff_sink_long_term_kkt S hH (fun e ↦ (hconst e) ▸ min_le_left _ _)
      hi_S).1 ⟨u, hconst, hS⟩, divFlow_sinkFlowExt S hSμ hμ_sum ⟨hnS, hi_S⟩⟩

end SinkProofs
end SinkExtension

/-! ### 4. Pontryagin Geodesic Lemma and Wardrop Link (Section 3.3) -/

section PontryaginAndWardrop
variable {V : Type*} {G : Digraph V}

/-- Pontryagin geodesic lemma (`lem:pontryagin`): if `0 ≤ ξ` and `min (i e) (ξ e - gradNode u e)
= 0` on every edge, then every walk `w` supported in `{e | 0 < i e}` is a `(toENNReal ξ)`-geodesic
with `(edistWeight (toENNReal ξ) w.src w.dst).toReal = walkLength ξ w = u w.dst - u w.src`. -/
theorem isGeodesic_of_constitutive {i ξ : Edge G → ℝ} (hξ : ∀ e : Edge G, 0 ≤ ξ e)
    {u : V → ℝ} (hmin : ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0)
    {w : Walk G} (hw : ∀ e : Edge G, w.memEdge e → 0 < i e) :
    IsGeodesic (toENNReal ξ) w ∧
      (edistWeight (toENNReal ξ) w.src w.dst).toReal = walkLength ξ w ∧
      walkLength ξ w = u w.dst - u w.src := by
  have hgle : ∀ e : Edge G, gradNode u e ≤ ξ e := fun e ↦ sub_nonneg.1 ((hmin e) ▸ min_le_right _ _)
  have hgeq : ∀ e : Edge G, w.memEdge e → ξ e = gradNode u e := fun e he ↦ by
    rcases min_cases (i e) (ξ e - gradNode u e) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact absurd (hm ▸ hmin e) (hw e he).ne'
    · linarith [hm ▸ hmin e]
  have hlen : walkLength ξ w = u w.dst - u w.src := by
    rw [show walkLength ξ w = walkLength (gradNode u) w from
      congrArg List.sum (List.map_congr_left hgeq), walkLength_gradNode]
  have hgeo : IsGeodesic (toENNReal ξ) w := (isGeodesic_iff _ _).2 <| le_antisymm (by
    rw [edistWeight_def]; refine le_iInf fun wb ↦ ?_
    rw [walkLengthENN_toENNReal hξ, walkLengthENN_toENNReal hξ]; refine ENNReal.ofReal_le_ofReal ?_
    exact (hlen.trans (by rw [walkLength_gradNode, wb.2.1, wb.2.2])).trans_le
      (walkLength_mono hgle wb.1))
    (edistWeight_le_walkLengthENN (toENNReal ξ) rfl rfl)
  exact ⟨hgeo, by rw [← (isGeodesic_iff (toENNReal ξ) w).1 hgeo, walkLengthENN_toENNReal hξ,
    ENNReal.toReal_ofReal (walkLength_nonneg hξ w)], hlen⟩
private lemma hasFiniteFlow_basisVec_walk {w₀ : Walk G} :
    HasFiniteFlow (basisVec w₀ : Walk G → ℝ) :=
  hasFiniteFlow_of_finite_support <| (Set.finite_singleton w₀).subset fun _ hw ↦
    Set.mem_singleton_iff.2 (Classical.byContradiction fun hne ↦ hw (basisVec_apply_of_ne hne))
private lemma divFlow_basisVec_eq [Fintype V] [DecidableEq V] (e₀ : Edge G) (z : V) :
    divFlow (basisVec e₀) z =
      (if e₀.src = z then (1 : ℝ) else 0) - (if e₀.dst = z then 1 else 0) := by
  classical
  have h : basisVec e₀ = fun e : Edge G ↦ ((Walk.single e₀).edgeCount e : ℝ) := by
    ext e; simp [Walk.edgeCount_single, basisVec_def, Pi.single_apply, eq_comm]
  rw [h, divFlow_edgeCount]; simp only [Walk.src_single, Walk.dst_single]
  by_cases hs : e₀.src = z <;> by_cases hd : e₀.dst = z <;> simp [hs, hd]
private lemma not_isWardrop_triangle {H : (Edge G → ℝ) → ℝ} {e₀₁ e₁₂ e₀₂ : Edge G}
    (h012 : (Walk.single e₀₁).dst = (Walk.single e₁₂).src)
    (hs : e₀₁.src = e₀₂.src) (hd : e₁₂.dst = e₀₂.dst)
    (hL : walkLengthENN (toENNReal (gradWithin H (edgeFlow (basisVec (Walk.single e₀₂)))))
      (Walk.single e₀₂) = 1)
    (hR : walkLengthENN (toENNReal (gradWithin H (edgeFlow (basisVec (Walk.single e₀₂)))))
      ((Walk.single e₀₁).comp (Walk.single e₁₂) h012) = 0) :
    ¬ IsWardropEquilibrium (gradWithin H) (basisVec (Walk.single e₀₂)) := fun hwe ↦ by
  have hle := ((isWardropEquilibrium_iff _ _).1 hwe |>.2.2 (Walk.single e₀₂)
    (by simp)).le_walkLengthENN (u := (Walk.single e₀₁).comp (Walk.single e₁₂) h012) hs hd
  rw [hL, hR] at hle; exact absurd hle (by simp)

/-- Convex counterexample to literal `cor:beckeq_to_wareq`: when `H` is convex `C¹` with
`0 ≤ gradWithin H` on the orthant and `i[q] ≤ i`, omitting `div i[q] = div i` allows `q` to
fail to be a Wardrop equilibrium for `gradWithin H`. -/
theorem cor_beckeq_to_wareq_convex_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (H : (Edge G → ℝ) → ℝ)
      (i : Edge G → ℝ) (u : V → ℝ) (q : Walk G → ℝ),
      ContDiffOn ℝ 1 H (orthant (Edge G)) ∧ ConvexOn ℝ (orthant (Edge G)) H ∧
        (∀ j ∈ orthant (Edge G), ∀ e : Edge G, 0 ≤ gradWithin H j e) ∧
        i ∈ orthant (Edge G) ∧ (∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        q ∈ ProbDistSet (Walk G) ∧ HasFiniteFlow q ∧ (∀ e : Edge G, edgeFlow q e ≤ i e) ∧
        ¬ IsWardropEquilibrium (gradWithin H) q := by
  let G : Digraph (Fin 3) := ⟨fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2)⟩
  let e₀₁ : Edge G := Edge.mk' (Or.inl ⟨rfl, rfl⟩)
  let e₁₂ : Edge G := Edge.mk' (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let e₀₂ : Edge G := Edge.mk' (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let i : Edge G → ℝ := fun e ↦ if e.src = 0 ∧ e.dst = 2 then 2 else 1
  let u : Fin 3 → ℝ := fun x ↦ (x : ℝ); let q : Walk G → ℝ := basisVec (Walk.single e₀₂)
  have hi_orth : i ∈ orthant (Edge G) := fun e ↦ by dsimp only [i]; split_ifs <;> norm_num
  have hmin : ∀ e : Edge G, min (i e) (gradWithin (quadPot G) i e - gradNode u e) = 0 := fun e ↦ by
    rw [gradWithin_quadPot G hi_orth e, gradNode_def]
    rcases e.adj with ⟨s, d⟩ | ⟨s, d⟩ | ⟨s, d⟩
    · rcases (Edge.ext s d : e = e₀₁) with rfl; simp [i, u, e₀₁]
    · rcases (Edge.ext s d : e = e₁₂) with rfl; simp [i, u, e₁₂]; norm_num
    · rcases (Edge.ext s d : e = e₀₂) with rfl; simp [i, u, e₀₂]
  have hq_prob : q ∈ ProbDistSet (Walk G) := basisVec_mem_probDistSet _
  have hfo : edgeFlow q ∈ orthant (Edge G) := fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq_prob) e
  have h012 : (Walk.single e₀₁).dst = (Walk.single e₁₂).src := rfl
  have h12 : e₀₁ ≠ e₀₂ := fun h ↦ by simpa [e₀₁, e₀₂] using congrArg Edge.dst h
  have h22 : e₁₂ ≠ e₀₂ := fun h ↦ by simpa [e₁₂, e₀₂] using congrArg Edge.src h
  refine ⟨Fin 3, inferInstance, G, quadPot G, i, u, q, contDiffOn_quadPot G, convexOn_quadPot G,
    fun j hj e ↦ (gradWithin_quadPot G hj e) ▸ hj e, hi_orth, hmin, hq_prob,
    hasFiniteFlow_basisVec_walk, fun e ↦ by
      rw [edgeFlow_single_walk]; by_cases he : e = e₀₂
      · rw [he, Walk.edgeCount_single_self]; simp [i, e₀₂]
      · rw [Walk.edgeCount_single_of_ne (Ne.symm he)]; exact le_trans (by norm_num) (hi_orth e),
    not_isWardrop_triangle h012 rfl rfl
      (by rw [walkLengthENN_single, toENNReal_apply, gradWithin_quadPot G hfo e₀₂,
        edgeFlow_single_walk, Walk.edgeCount_single_self]; norm_num)
      (by rw [walkLengthENN_comp, walkLengthENN_single, walkLengthENN_single, toENNReal_apply,
        toENNReal_apply, gradWithin_quadPot G hfo e₀₁, gradWithin_quadPot G hfo e₁₂]
          simp [q, edgeFlow_single_walk, Walk.edgeCount_single_of_ne h12.symm,
            Walk.edgeCount_single_of_ne h22.symm])⟩

/-- Nonconvex counterexample to literal `cor:beckeq_to_wareq`: even when `H` is `C¹` with
`0 ≤ gradWithin H`, `i[q] ≤ i`, and `divFlow (edgeFlow q) = divFlow i`, nonconvexity of `H`
allows `q` to fail to be a Wardrop equilibrium for `gradWithin H`. -/
theorem cor_beckeq_to_wareq_nonconvex_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (H : (Edge G → ℝ) → ℝ)
      (i : Edge G → ℝ) (u : V → ℝ) (q : Walk G → ℝ),
      ContDiffOn ℝ 1 H (orthant (Edge G)) ∧
        (∀ j ∈ orthant (Edge G), ∀ e : Edge G, 0 ≤ gradWithin H j e) ∧
        i ∈ orthant (Edge G) ∧ (∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) ∧
        q ∈ ProbDistSet (Walk G) ∧ HasFiniteFlow q ∧ (∀ e : Edge G, edgeFlow q e ≤ i e) ∧
        divFlow (edgeFlow q) = divFlow i ∧ ¬ IsWardropEquilibrium (gradWithin H) q := by
  let G : Digraph (Fin 3) :=
    ⟨fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)⟩
  let e₀₁ : Edge G := Edge.mk' (Or.inl ⟨rfl, rfl⟩)
  let e₁₀ : Edge G := Edge.mk' (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let e₀₂ : Edge G := Edge.mk' (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  let e₁₂ : Edge G := Edge.mk' (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  let H : (Edge G → ℝ) → ℝ := fun j ↦ j e₀₂ + 2 * j e₀₁ * j e₁₂
  let p (e : Edge G) : (Edge G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  let d {a b : Edge G} (h : (a.src, a.dst) ≠ (b.src, b.dst)) : a ≠ b := fun he ↦ h (by rw [he])
  have h21 : e₀₂ ≠ e₀₁ := d (by decide); have h23 : e₀₂ ≠ e₁₂ := d (by decide)
  have h13 : e₀₁ ≠ e₁₂ := d (by decide); have h01 : e₀₁ ≠ e₁₀ := d (by decide)
  have h02 : e₀₂ ≠ e₁₀ := d (by decide); have h03 : e₁₂ ≠ e₁₀ := d (by decide)
  have he_cases : ∀ e : Edge G, e = e₀₁ ∨ e = e₁₀ ∨ e = e₀₂ ∨ e = e₁₂ := fun e ↦ by
    rcases e.adj with ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ <;> [exact .inl (Edge.ext s h);
      exact .inr (.inl (Edge.ext s h)); exact .inr (.inr (.inl (Edge.ext s h)));
      exact .inr (.inr (.inr (Edge.ext s h)))]
  have hgrad : ∀ {j : Edge G → ℝ}, j ∈ orthant (Edge G) → ∀ e : Edge G,
      gradWithin H j e = if e = e₀₂ then 1 else if e = e₀₁ then 2 * j e₁₂
        else if e = e₁₂ then 2 * j e₀₁ else 0 := fun {j} hj e ↦ by
    have hfd : HasFDerivAt H (p e₀₂ + ((2 * j e₀₁) • p e₁₂ + j e₁₂ • ((2 : ℝ) • p e₀₁))) j :=
      (p e₀₂).hasFDerivAt.add (((p e₀₁).hasFDerivAt.const_mul 2).mul (p e₁₂).hasFDerivAt)
    rw [gradWithin_apply, partialDerivWithin_def, hfd.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_orthant (Edge G) j hj)]
    simp only [p, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, basisVec_def,
      Pi.single_apply]
    rcases he_cases e with rfl | rfl | rfl | rfl <;>
      simp [h21, h21.symm, h23, h23.symm, h13, h13.symm, h01, h01.symm, h02, h02.symm, h03,
        h03.symm]; ring
  let i : Edge G → ℝ := fun e ↦ if e.src = 1 ∧ e.dst = 2 then 0 else 1
  let u : Fin 3 → ℝ := fun x ↦ if x = 2 then 1 else 0; let q := basisVec (Walk.single e₀₂)
  have hi_orth : i ∈ orthant (Edge G) := fun e ↦ by dsimp only [i]; split_ifs <;> norm_num
  have hq_prob : q ∈ ProbDistSet (Walk G) := basisVec_mem_probDistSet _
  have hfo : edgeFlow q ∈ orthant (Edge G) := fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq_prob) e
  have hdiv_eq : divFlow (edgeFlow q) = divFlow i := by
    have hdiff : i - edgeFlow q = basisVec e₀₁ + basisVec e₁₀ := by
      ext e; rw [Pi.sub_apply, Pi.add_apply, edgeFlow_single_walk]
      rcases he_cases e with rfl | rfl | rfl | rfl <;>
        simp [i, e₀₁, e₁₀, e₀₂, e₁₂, h21, h23, h13.symm, h01, h01.symm, h02, h03]
    have hdiv0 : divFlow (basisVec e₀₁ + basisVec e₁₀) = 0 := by
      ext x; rw [divFlow_add, Pi.add_apply, divFlow_basisVec_eq, divFlow_basisVec_eq]
      fin_cases x <;> simp [e₀₁, e₁₀]
    exact (sub_eq_zero.1 (by rw [← divFlow_sub, hdiff, hdiv0])).symm
  have h012 : (Walk.single e₀₁).dst = (Walk.single e₁₂).src := rfl
  refine ⟨Fin 3, inferInstance, G, H, i, u, q,
    ((p e₀₂).contDiff.add ((contDiff_const.mul (p e₀₁).contDiff).mul (p e₁₂).contDiff)).contDiffOn,
    fun j hj e ↦ by rw [hgrad hj e]; split_ifs <;> linarith [hj e₀₁, hj e₁₂], hi_orth,
    fun e ↦ by rw [hgrad hi_orth e, gradNode_def]; rcases he_cases e with rfl | rfl | rfl | rfl <;>
      simp [i, u, e₀₁, e₁₀, e₀₂, e₁₂, h21.symm, h23.symm, h13.symm, h01.symm, h02.symm, h03.symm],
    hq_prob, hasFiniteFlow_basisVec_walk, fun e ↦ by
      rw [edgeFlow_single_walk]; by_cases he : e = e₀₂
      · rw [he, Walk.edgeCount_single_self]; simp [i, e₀₂]
      · rw [Walk.edgeCount_single_of_ne (Ne.symm he)]; simpa using hi_orth e,
    hdiv_eq, not_isWardrop_triangle h012 rfl rfl
      (by rw [walkLengthENN_single, toENNReal_apply, hgrad hfo e₀₂]; simp)
      (by rw [walkLengthENN_comp, walkLengthENN_single, walkLengthENN_single, toENNReal_apply,
        toENNReal_apply, hgrad hfo e₀₁, hgrad hfo e₁₂]; simp [q, edgeFlow_single_walk,
          Walk.edgeCount_single_of_ne h21, Walk.edgeCount_single_of_ne h23,
          h21.symm, h23.symm, h13.symm])⟩

/-- Sharp repair 1 of `cor:beckeq_to_wareq`: any finite-flow distribution `q` with `edgeFlow q ≤ i`
is supported on geodesics of the reference cost `gradWithin H i`. -/
theorem isGeodesic_support_of_constitutive_le {H : (Edge G → ℝ) → ℝ} {i : Edge G → ℝ}
    (hgrad : ∀ e : Edge G, 0 ≤ gradWithin H i e) {u : V → ℝ}
    (hmin : ∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0)
    {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) (hfin : HasFiniteFlow q)
    (hle : ∀ e : Edge G, edgeFlow q e ≤ i e) :
    ∀ w : Walk G, 0 < q w → IsGeodesic (toENNReal (gradWithin H i)) w := fun w hw ↦
  (isGeodesic_of_constitutive hgrad hmin fun e he ↦ (mul_pos (Nat.cast_pos.2
    ((Walk.edgeCount_pos_iff_memEdge e w).2 he)) hw).trans_le <|
      ((hfin e).le_tsum w fun w' _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (ProbDistSet.nonneg hq w')).trans (by rw [← edgeFlow_def]; exact hle e)).1

/-- Sharp repair 2 of `cor:beckeq_to_wareq`: if `q` has finite flow, `edgeFlow q ≤ i`, and
`gradWithin H (edgeFlow q) = gradWithin H i`, then `q` is a Wardrop equilibrium for
`gradWithin H`. -/
theorem isWardropEquilibrium_of_constitutive_eq_cost {H : (Edge G → ℝ) → ℝ} {i : Edge G → ℝ}
    (hgrad : ∀ e : Edge G, 0 ≤ gradWithin H i e) {u : V → ℝ}
    (hmin : ∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0)
    {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) (hfin : HasFiniteFlow q)
    (hle : ∀ e : Edge G, edgeFlow q e ≤ i e)
    (hcost : gradWithin H (edgeFlow q) = gradWithin H i) :
    IsWardropEquilibrium (gradWithin H) q :=
  (isWardropEquilibrium_iff _ q).2
    ⟨hq, hfin, fun w hw ↦ hcost ▸ isGeodesic_support_of_constitutive_le hgrad hmin hq hfin hle w hw⟩

/-- Sharp repair 3 of `cor:beckeq_to_wareq`: when `H` is convex and `C¹` with
`0 ≤ gradWithin H` on `orthant (Edge G)`, if `(i, u)` solves the constitutive relation and
`q ∈ ProbDistSet (Walk G)` satisfies `HasFiniteFlow q`, `edgeFlow q ≤ i`, and
`divFlow (edgeFlow q) = divFlow i`, then `q ∈ WardropEquilibria G (PiDiv {divFlow i})
(gradWithin H)` (and in particular `IsWardropEquilibrium (gradWithin H) q`). -/
theorem mem_wardropEquilibria_of_constitutive_convex [Fintype V] {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) (hconv : ConvexOn ℝ (orthant (Edge G)) H)
    (hgrad : ∀ j ∈ orthant (Edge G), ∀ e : Edge G, 0 ≤ gradWithin H j e)
    {i : Edge G → ℝ} {u : V → ℝ}
    (hmin : ∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0)
    {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) (hfin : HasFiniteFlow q)
    (hle : ∀ e : Edge G, edgeFlow q e ≤ i e) (hdiv : divFlow (edgeFlow q) = divFlow i) :
    q ∈ WardropEquilibria G (PiDiv {divFlow i}) (gradWithin H) ∧
      IsWardropEquilibrium (gradWithin H) q := by
  have hi_bp := beckmann_long_term_sufficiency_of_convex (divFlow i) hH hconv u hmin rfl
  have hmono : ∀ j ∈ orthant (Edge G), ∀ k ∈ orthant (Edge G), (∀ e, j e ≤ k e) → H j ≤ H k :=
    fun j hj k hk hjk ↦ monotoneOn_of_fderivWithin_nonneg
      (by rw [← orthant_def (Edge G)]; exact hH.differentiableOn one_ne_zero)
      (fun x hx v hv ↦ by
        rw [← orthant_def (Edge G)] at hx hv ⊢; rw [fderivWithin_orthant_apply]
        exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hgrad x hx e) (hv e))
      (by rwa [← orthant_def (Edge G)]) (by rwa [← orthant_def (Edge G)]) hjk
  have hwe := argmin_beckmann_subset_wardrop (convex_piDiv (convex_singleton (divFlow i)))
    (piDiv_subset_probDistSet {divFlow i}) ((isPotentialFor_iff _ _).2 ⟨hH, fun _ _ ↦ rfl⟩)
    hgrad ((mem_feasibleProfiles_piDiv_iff hq hfin).2 hdiv) hfin fun q' ⟨hq', hfin'⟩ ↦
      have hq'p := (mem_feasibleProfiles_iff.1 hq').1
      (hmono (edgeFlow q) (fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq) e) i
        (mem_beckmannMinimizers_iff.1 hi_bp).1 hle).trans ((mem_beckmannMinimizers_iff.1
          hi_bp).2.2 ⟨fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq'p) e,
            (mem_feasibleProfiles_piDiv_iff hq'p hfin').1 hq'⟩)
  exact ⟨hwe, (mem_wardropEquilibria_iff G (PiDiv {divFlow i}) (gradWithin H) q).1 hwe |>.2.1⟩

end PontryaginAndWardrop

/-! ### 5. Diameters and Finite Propagation (Section 3.4) -/

section DiametersAndFinitePropagation
variable {V : Type*} {G : Digraph V}

/-- Inner diameter of an edge subset `A ⊆ Edge G` with respect to edge weights `ξ : Edge G → ℝ≥0∞`,
defined as the supremum of `walkLengthENN ξ w` over all `ξ`-geodesic walks with edges in `A`. -/
noncomputable def inDiam (ξ : Edge G → ℝ≥0∞) (A : Set (Edge G)) : ℝ≥0∞ :=
  sSup (walkLengthENN ξ '' {w : Walk G | w.edgesSubset A ∧ IsGeodesic ξ w})
theorem inDiam_def (ξ : Edge G → ℝ≥0∞) (A : Set (Edge G)) :
    inDiam ξ A = sSup (walkLengthENN ξ '' {w : Walk G | w.edgesSubset A ∧ IsGeodesic ξ w}) := rfl

/-- Directed pairwise diameter from `A` to `B` with respect to `ξ : Edge G → ℝ≥0∞`, defined as
the supremum of `edistWeight ξ x y` over `(x, y) ∈ A ×ˢ B`. -/
noncomputable def pairDiam (ξ : Edge G → ℝ≥0∞) (A B : Set V) : ℝ≥0∞ :=
  sSup ((fun p : V × V ↦ edistWeight ξ p.1 p.2) '' (A ×ˢ B))
theorem pairDiam_def (ξ : Edge G → ℝ≥0∞) (A B : Set V) :
    pairDiam ξ A B = sSup ((fun p : V × V ↦ edistWeight ξ p.1 p.2) '' (A ×ˢ B)) := rfl

/-- Unit edge metric `ξ ≡ 1` (hop length) on `Edge G`. -/
def unitWeight : Edge G → ℝ≥0∞ := fun _ ↦ 1
theorem unitWeight_def : (unitWeight (G := G)) = fun _ ↦ 1 := rfl
@[simp, grind =] theorem unitWeight_apply (e : Edge G) : unitWeight e = 1 := rfl

theorem walkLengthENN_le_inDiam {ξ : Edge G → ℝ≥0∞} {A : Set (Edge G)} {w : Walk G}
    (hwA : w.edgesSubset A) (hgeo : IsGeodesic ξ w) : walkLengthENN ξ w ≤ inDiam ξ A :=
  le_sSup ⟨w, ⟨hwA, hgeo⟩, rfl⟩
theorem inDiam_le_iff {ξ : Edge G → ℝ≥0∞} {A : Set (Edge G)} {c : ℝ≥0∞} :
    inDiam ξ A ≤ c ↔ ∀ w : Walk G, w.edgesSubset A → IsGeodesic ξ w → walkLengthENN ξ w ≤ c :=
  ⟨fun h w hwA hg ↦ (sSup_le_iff.1 h) _ ⟨w, ⟨hwA, hg⟩, rfl⟩,
    fun h ↦ sSup_le fun _ ⟨w, ⟨hwA, hg⟩, hw⟩ ↦ hw ▸ h w hwA hg⟩
theorem inDiam_mono_subset (ξ : Edge G → ℝ≥0∞) {A₁ A₂ : Set (Edge G)} (hsub : A₁ ⊆ A₂) :
    inDiam ξ A₁ ≤ inDiam ξ A₂ :=
  inDiam_le_iff.2 fun _ hw hg ↦ walkLengthENN_le_inDiam (fun e he ↦ hsub (hw e he)) hg
theorem edistWeight_le_pairDiam {ξ : Edge G → ℝ≥0∞} {A B : Set V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) : edistWeight ξ x y ≤ pairDiam ξ A B :=
  le_sSup ⟨(x, y), ⟨hx, hy⟩, rfl⟩
theorem pairDiam_le_iff {ξ : Edge G → ℝ≥0∞} {A B : Set V} {c : ℝ≥0∞} :
    pairDiam ξ A B ≤ c ↔ ∀ x ∈ A, ∀ y ∈ B, edistWeight ξ x y ≤ c :=
  ⟨fun h x hx y hy ↦ (sSup_le_iff.1 h) _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩,
    fun h ↦ sSup_le fun _ ⟨⟨x, y⟩, ⟨hx, hy⟩, hp⟩ ↦ hp ▸ h x hx y hy⟩
theorem pairDiam_mono_subset (ξ : Edge G → ℝ≥0∞) {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : pairDiam ξ A₁ B₁ ≤ pairDiam ξ A₂ B₂ :=
  pairDiam_le_iff.2 fun _ hx _ hy ↦ edistWeight_le_pairDiam (hA hx) (hB hy)
theorem walkLengthENN_unitWeight (w : Walk G) :
    walkLengthENN (unitWeight (G := G)) w = (w.length : ℝ≥0∞) := by
  induction w using Walk.induction <;> simp [walkLengthENN_cons, Nat.cast_add, *]
theorem mul_walkLengthENN_unitWeight_le {ξ : Edge G → ℝ≥0∞} {m : ℝ≥0∞}
    (hm : ∀ e : Edge G, m ≤ ξ e) (w : Walk G) :
    m * walkLengthENN unitWeight w ≤ walkLengthENN ξ w := by
  induction w using Walk.induction with
  | nil _ => simp
  | cons _ e _ ih => simpa [walkLengthENN_cons, mul_add] using add_le_add ih (hm e)
theorem walkLengthENN_le_mul_unitWeight {ξ : Edge G → ℝ≥0∞} {M : ℝ≥0∞}
    (hM : ∀ e : Edge G, ξ e ≤ M) (w : Walk G) :
    walkLengthENN ξ w ≤ M * walkLengthENN unitWeight w := by
  induction w using Walk.induction with
  | nil _ => simp
  | cons _ e _ ih => simpa [walkLengthENN_cons, mul_add] using add_le_add ih (hM e)

private lemma pairDiam_le_mul_unitWeight [Finite V] {ξ : Edge G → ℝ≥0∞} {M : ℝ≥0∞}
    (hM0 : M ≠ 0) (hM : ∀ e : Edge G, ξ e ≤ M) (A B : Set V) :
    pairDiam ξ A B ≤ M * pairDiam (unitWeight (G := G)) A B :=
  pairDiam_le_iff.2 fun x hx y hy ↦ by
    by_cases hw : ∃ w : Walk G, w.src = x ∧ w.dst = y
    · obtain ⟨w, hs, hd, hlen⟩ := exists_simple_geodesic_of_nonempty_walk unitWeight hw
      exact (edistWeight_le_walkLengthENN ξ hs hd).trans ((walkLengthENN_le_mul_unitWeight hM
        w.1).trans (hlen ▸ mul_le_mul_right (edistWeight_le_pairDiam hx hy) M))
    · have htop : edistWeight (unitWeight (G := G)) x y = ⊤ := by_contra fun hne ↦
        hw ((edistWeight_ne_top_iff_nonempty_walk (fun _ ↦ by simp) x y).1 hne)
      rw [top_le_iff.1 (htop.symm.le.trans (edistWeight_le_pairDiam hx hy)), ENNReal.mul_top hM0]
      exact le_top
private lemma walk_first_edge_of_length_pos {w : Walk G} (hlen : 1 ≤ w.length) :
    ∃ e : Edge G, e.src = w.src ∧ w.memEdge e := by
  induction w using Walk.induction with
  | nil _ => simp at hlen
  | cons w e h ih =>
    by_cases hw0 : w.length = 0
    · exact ⟨e, by rw [Walk.src_cons, ← h, Walk.eq_nil_of_length_zero hw0, Walk.dst_nil,
        Walk.src_nil], (Walk.memEdge_cons w e e h).2 (Or.inr rfl)⟩
    · obtain ⟨e₀, hs, hm⟩ := ih (Nat.pos_of_ne_zero hw0)
      exact ⟨e₀, hs, (Walk.memEdge_cons w e₀ e h).2 (Or.inl hm)⟩
private lemma walk_last_edge_of_length_pos {w : Walk G} (hlen : 1 ≤ w.length) :
    ∃ e : Edge G, e.dst = w.dst ∧ w.memEdge e := by
  induction w using Walk.induction with
  | nil _ => simp at hlen
  | cons w e h _ => exact ⟨e, rfl, (Walk.memEdge_cons w e e h).2 (Or.inr rfl)⟩
private lemma inDiam_eq_zero_of_isEmpty (ξ : Edge G → ℝ≥0∞) (A : Set (Edge G))
    [hE : IsEmpty (Edge G)] : inDiam ξ A = 0 := le_antisymm (inDiam_le_iff.2 fun w _ _ ↦ by
  rw [Walk.eq_nil_of_length_zero (w := w) (by_contra fun h ↦ hE.false
    (walk_first_edge_of_length_pos (Nat.pos_of_ne_zero h)).choose), walkLengthENN_nil]) zero_le
private lemma divFlow_sub_smul_src [Fintype V] (i : Edge G → ℝ) {e₀ : Edge G} (c : ℝ)
    (hne : e₀.src ≠ e₀.dst) : divFlow (i - c • basisVec e₀) e₀.src = divFlow i e₀.src - c := by
  classical rw [divFlow_sub, divFlow_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    divFlow_basisVec_eq]; simp [hne.symm]
private lemma divFlow_sub_smul_dst [Fintype V] (i : Edge G → ℝ) {e₀ : Edge G} (c : ℝ)
    (hne : e₀.src ≠ e₀.dst) : divFlow (i - c • basisVec e₀) e₀.dst = divFlow i e₀.dst + c := by
  classical rw [divFlow_sub, divFlow_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    divFlow_basisVec_eq]; simp [hne]
private lemma divFlow_sub_smul_ne [Fintype V] (i : Edge G → ℝ) {e₀ : Edge G} (c : ℝ) {z : V}
    (hs : e₀.src ≠ z) (hd : e₀.dst ≠ z) : divFlow (i - c • basisVec e₀) z = divFlow i z := by
  classical rw [divFlow_sub, divFlow_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    divFlow_basisVec_eq]; simp [hs, hd]
private lemma sub_basisVec_pos {i : Edge G → ℝ} (hi : ∀ e, 0 ≤ i e) {e₀ : Edge G} {c : ℝ}
    (hc0 : 0 ≤ c) (hci : c ≤ i e₀) :
    (∀ e, 0 ≤ (i - c • basisVec e₀) e) ∧ (∀ e, 0 < (i - c • basisVec e₀) e → 0 < i e) :=
  ⟨fun e ↦ by
     by_cases h : e = e₀
     · subst h; simpa [sub_nonneg] using hci
     · simpa [h] using hi e,
   fun e he ↦ by dsimp at he; linarith [mul_nonneg hc0 (basisVec_nonneg e₀ e)]⟩
private lemma length_eq_zero_of_constitutive_src_eq_dst [Finite V] {i ξ : Edge G → ℝ}
    (hξ : ∀ e : Edge G, 0 < ξ e) {u : V → ℝ}
    (hmin : ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0)
    {w : Walk G} (hw : ∀ e : Edge G, w.memEdge e → 0 < i e) (hsd : w.src = w.dst) :
    w.length = 0 := by
  have := Fintype.ofFinite V; by_contra hne
  obtain ⟨e, _, he⟩ := walk_first_edge_of_length_pos (Nat.pos_of_ne_zero hne)
  have hgrad := (isGeodesic_of_constitutive (fun e' ↦ (hξ e').le) hmin hw).2.2
  rw [hsd, sub_self, walkLength_eq_sum_edgeCount] at hgrad
  have hle := (le_mul_of_one_le_left (hξ e).le (Nat.one_le_cast.2
    ((Walk.edgeCount_pos_iff_memEdge e w).2 he))).trans <| Finset.single_le_sum
      (f := fun e' : Edge G ↦ (Walk.edgeCount e' w : ℝ) * ξ e')
      (fun e' _ ↦ mul_nonneg (Nat.cast_nonneg _) (hξ e').le) (Finset.mem_univ e)
  linarith [hξ e]
private lemma sum_ite_pos_of_memEdge [Fintype V] {i : Edge G → ℝ} (hi : ∀ e, 0 ≤ i e)
    {P : Edge G → Prop} [DecidablePred P] {e₀ : Edge G} (he₀ : 0 < i e₀) (hp : P e₀) :
    0 < ∑ e : Edge G, if P e then i e else 0 := he₀.trans_le <| by
  simpa [hp] using Finset.single_le_sum (f := fun e : Edge G ↦ if P e then i e else 0)
    (fun e _ ↦ by split_ifs <;> [exact hi e; exact le_rfl]) (Finset.mem_univ e₀)
private lemma extend_fwd_pos_walk [Fintype V] {i : Edge G → ℝ} (hi : ∀ e : Edge G, 0 ≤ i e)
    (hnoloop : ∀ w : Walk G, (∀ e, w.memEdge e → 0 < i e) → w.src = w.dst → w.length = 0)
    {w : Walk G} (hw : ∀ e : Edge G, w.memEdge e → 0 < i e) (hlen : 1 ≤ w.length) :
    ∃ wFwd : Walk G, wFwd.src = w.dst ∧ divFlow i wFwd.dst < 0 ∧
      ∀ e : Edge G, wFwd.memEdge e → 0 < i e := by
  classical
  rcases lt_trichotomy (divFlow i w.dst) 0 with hneg | h0 | hpos
  · exact ⟨Walk.nil w.dst, rfl, hneg, fun _ h ↦ absurd h (Walk.not_memEdge_nil _ _)⟩
  · obtain ⟨e_in, hedst, he_mem⟩ := walk_last_edge_of_length_pos hlen
    have hin := sum_ite_pos_of_memEdge (P := (·.dst = w.dst)) hi (hw e_in he_mem) hedst
    obtain ⟨e_out, _, he_out⟩ := Finset.exists_lt_of_sum_lt (show (∑ _ : Edge G, (0 : ℝ)) <
      ∑ e : Edge G, if e.src = w.dst then i e else 0 by rw [divFlow_def] at h0; simp; linarith)
    split_ifs at he_out with hes
    · have hed_ne : e_out.dst ≠ w.dst := fun h ↦ by
        simpa using hnoloop (Walk.single e_out)
          (fun e he ↦ ((Walk.memEdge_single e e_out).1 he) ▸ he_out) (hes.trans h.symm)
      by_cases hd : divFlow i e_out.dst < 0
      · exact ⟨Walk.single e_out, hes, hd,
          fun e he ↦ ((Walk.memEdge_single e e_out).1 he) ▸ he_out⟩
      · obtain ⟨hj_nn, hj_imp⟩ := sub_basisVec_pos hi (half_pos he_out).le (half_le_self he_out.le)
        obtain ⟨u', hu's, hu'd, hu'm⟩ := exists_pos_walk_of_divFlow_pos hj_nn (by
          rw [divFlow_sub_smul_dst i _ (hes.symm ▸ hed_ne.symm)]; linarith [not_lt.1 hd])
        let wFwd := (Walk.single e_out).comp u' (by simpa [Walk.dst_single] using hu's.symm)
        have hm : ∀ e, wFwd.memEdge e → 0 < i e := fun e he ↦
          ((Walk.memEdge_comp _ _ _ _).1 he).elim
            (fun h1 ↦ ((Walk.memEdge_single e e_out).1 h1) ▸ he_out) (fun h2 ↦ hj_imp e (hu'm e h2))
        have hne1 : u'.dst ≠ w.dst := fun h ↦ by
          simpa [wFwd] using hnoloop wFwd hm (by simp [wFwd, hes, h])
        have hne_d : e_out.dst ≠ u'.dst := fun h ↦ by
          have hd' := h ▸ hu'd; rw [divFlow_sub_smul_dst i _ (hes.symm ▸ hed_ne.symm)] at hd'
          linarith [not_lt.1 hd]
        exact ⟨wFwd, hes, (divFlow_sub_smul_ne i _ (hes.symm ▸ hne1.symm) hne_d) ▸ hu'd, hm⟩
    · exact absurd he_out (lt_irrefl 0)
  · exact exists_pos_walk_of_divFlow_pos hi hpos

private lemma extend_bwd_pos_walk [Fintype V] {i : Edge G → ℝ} (hi : ∀ e : Edge G, 0 ≤ i e)
    (hnoloop : ∀ w : Walk G, (∀ e, w.memEdge e → 0 < i e) → w.src = w.dst → w.length = 0)
    {w : Walk G} (hw : ∀ e : Edge G, w.memEdge e → 0 < i e) (hlen : 1 ≤ w.length) :
    ∃ wBack : Walk G, 0 < divFlow i wBack.src ∧ wBack.dst = w.src ∧
      ∀ e : Edge G, wBack.memEdge e → 0 < i e := by
  classical
  rcases lt_trichotomy (divFlow i w.src) 0 with hneg | h0 | hpos
  · exact exists_pos_walk_of_divFlow_neg hi hneg
  · obtain ⟨e_out, hesrc, he_mem⟩ := walk_first_edge_of_length_pos hlen
    have hout := sum_ite_pos_of_memEdge (P := (·.src = w.src)) hi (hw e_out he_mem) hesrc
    obtain ⟨e_in, _, he_in⟩ := Finset.exists_lt_of_sum_lt (show (∑ _ : Edge G, (0 : ℝ)) <
      ∑ e : Edge G, if e.dst = w.src then i e else 0 by rw [divFlow_def] at h0; simp; linarith)
    split_ifs at he_in with hed
    · have hes_ne : e_in.src ≠ w.src := fun h ↦ by
        simpa using hnoloop (Walk.single e_in)
          (fun e he ↦ ((Walk.memEdge_single e e_in).1 he) ▸ he_in) (h.trans hed.symm)
      by_cases hs : 0 < divFlow i e_in.src
      · exact ⟨Walk.single e_in, hs, hed,
          fun e he ↦ ((Walk.memEdge_single e e_in).1 he) ▸ he_in⟩
      · obtain ⟨hj_nn, hj_imp⟩ := sub_basisVec_pos hi (half_pos he_in).le (half_le_self he_in.le)
        obtain ⟨u', hu's, hu'd, hu'm⟩ := exists_pos_walk_of_divFlow_neg hj_nn (by
          rw [divFlow_sub_smul_src i _ (hed.symm ▸ hes_ne)]; linarith [not_lt.1 hs])
        let wBack := u'.comp (Walk.single e_in) (by simpa [Walk.src_single] using hu'd)
        have hm : ∀ e, wBack.memEdge e → 0 < i e := fun e he ↦
          ((Walk.memEdge_comp _ _ _ _).1 he).elim
            (fun h1 ↦ hj_imp e (hu'm e h1)) (fun h2 ↦ ((Walk.memEdge_single e e_in).1 h2) ▸ he_in)
        have hne1 : u'.src ≠ w.src := fun h ↦ by
          simpa [wBack] using hnoloop wBack hm (by simp [wBack, hed, h])
        have hne_s : e_in.src ≠ u'.src := fun h ↦ by
          have hs' := h ▸ hu's; rw [divFlow_sub_smul_src i _ (hed.symm ▸ hes_ne)] at hs'
          linarith [not_lt.1 hs]
        exact ⟨wBack, (divFlow_sub_smul_ne i _ hne_s (hed.symm ▸ hne1.symm)) ▸ hu's, hed, hm⟩
    · exact absurd he_in (lt_irrefl 0)
  · exact ⟨Walk.nil w.src, hpos, rfl, fun _ h ↦ absurd h (Walk.not_memEdge_nil _ _)⟩

/-- Inner-diameter bound (`cor:4`): whenever `0 < ξ e` on all edges and
`min (i e) (ξ e - gradNode u e) = 0`, every `(toENNReal ξ)`-geodesic in `{0 < i}` has length at
most `pairDiam (toENNReal ξ) {0 < divFlow i} {divFlow i < 0}`. -/
theorem inDiam_le_pairDiam_of_constitutive [Fintype V] {i ξ : Edge G → ℝ}
    (hξ : ∀ e : Edge G, 0 < ξ e) {u : V → ℝ}
    (hmin : ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0) :
    inDiam (toENNReal ξ) {e : Edge G | 0 < i e} ≤
      pairDiam (toENNReal ξ) {x : V | 0 < divFlow i x} {y : V | divFlow i y < 0} := by
  refine inDiam_le_iff.2 fun w hwA _ ↦ ?_
  by_cases hw0 : w.length = 0
  · rw [Walk.eq_nil_of_length_zero hw0, walkLengthENN_nil]; exact zero_le
  · have hi : ∀ e : Edge G, 0 ≤ i e := fun e ↦ (hmin e) ▸ min_le_left _ _
    have hnl : ∀ w : Walk G, (∀ e, w.memEdge e → 0 < i e) → w.src = w.dst → w.length = 0 :=
      fun _ hl hsd ↦ length_eq_zero_of_constitutive_src_eq_dst hξ hmin hl hsd
    have hwm := (Walk.edgesSubset_iff_memEdge _ _).1 hwA
    obtain ⟨wB, hBs, hBd, hBm⟩ := extend_bwd_pos_walk hi hnl hwm (Nat.pos_of_ne_zero hw0)
    obtain ⟨wF, hFs, hFd, hFm⟩ := extend_fwd_pos_walk hi hnl hwm (Nat.pos_of_ne_zero hw0)
    let wBar : Walk G := (wB.comp w hBd).comp wF (by simpa using hFs.symm)
    have hm : ∀ e, wBar.memEdge e → 0 < i e := fun e he ↦ ((Walk.memEdge_comp _ _ _ _).1 he).elim
      (fun h12 ↦ ((Walk.memEdge_comp _ _ _ _).1 h12).elim (hBm e) (hwm e)) (hFm e)
    have hbar : walkLengthENN (toENNReal ξ) wBar = edistWeight (toENNReal ξ) wB.src wF.dst :=
      (isGeodesic_iff _ wBar).1 (isGeodesic_of_constitutive (fun e ↦ (hξ e).le) hmin hm).1
    refine le_trans ?_ (hbar ▸ edistWeight_le_pairDiam hBs hFd)
    dsimp only [wBar]; rw [walkLengthENN_comp, walkLengthENN_comp]
    exact le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le)

/-- Unit-metric inner diameter bound (`rmk:1`): if `0 < m ≤ ξ e ≤ M` for all edges `e` and
`min (i e) (ξ e - gradNode u e) = 0`, then `inDiam unitWeight {0 < i} ≤ ENNReal.ofReal (M / m) *
pairDiam unitWeight {0 < div i} {div i < 0}`. -/
theorem inDiam_unit_le_ratio_mul_pairDiam [Fintype V] {i ξ : Edge G → ℝ}
    {m M : ℝ} (hm : 0 < m) (hξ_low : ∀ e : Edge G, m ≤ ξ e) (hξ_up : ∀ e : Edge G, ξ e ≤ M)
    {u : V → ℝ} (hmin : ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0) :
    inDiam unitWeight {e : Edge G | 0 < i e} ≤
      ENNReal.ofReal (M / m) *
        pairDiam (unitWeight (G := G)) {x : V | 0 < divFlow i x} {y : V | divFlow i y < 0} := by
  by_cases hE : IsEmpty (Edge G)
  · rw [inDiam_eq_zero_of_isEmpty]; exact zero_le
  · obtain ⟨e₀⟩ := not_isEmpty_iff.1 hE
    have hM_pos : 0 < M := lt_of_lt_of_le hm ((hξ_low e₀).trans (hξ_up e₀))
    have hξ_pos : ∀ e : Edge G, 0 < ξ e := fun e ↦ lt_of_lt_of_le hm (hξ_low e)
    refine inDiam_le_iff.2 fun w hwA _ ↦ ?_
    have hgeo := (isGeodesic_of_constitutive (fun e ↦ (hξ_pos e).le) hmin
      ((Walk.edgesSubset_iff_memEdge _ _).1 hwA)).1
    have hchain := (mul_walkLengthENN_unitWeight_le (ENNReal.ofReal_le_ofReal <| hξ_low ·) w).trans
      ((walkLengthENN_le_inDiam hwA hgeo).trans ((inDiam_le_pairDiam_of_constitutive hξ_pos
        hmin).trans (pairDiam_le_mul_unitWeight (G := G) (ENNReal.ofReal_pos.2 hM_pos).ne'
          (ENNReal.ofReal_le_ofReal <| hξ_up ·) _ _)))
    rw [ENNReal.ofReal_div_of_pos hm, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hm).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hchain

private lemma eq_zero_of_divFlow_eq_zero_of_no_pos_loop [Fintype V] {j : Edge G → ℝ}
    (hj : ∀ e : Edge G, 0 ≤ j e) (hdiv : divFlow j = 0)
    (hnoloop : ∀ l : Walk G, (∀ e, l.memEdge e → 0 < j e) → l.src = l.dst → l.length = 0) :
    j = 0 := by
  ext e₀; by_contra hne; have hj_pos : 0 < j e₀ := lt_of_le_of_ne (hj e₀) (Ne.symm hne)
  by_cases he₀ : e₀.src = e₀.dst
  · simpa using hnoloop (Walk.single e₀) (fun e he ↦ ((Walk.memEdge_single e e₀).1 he) ▸ hj_pos) he₀
  · obtain ⟨hj'_nn, hj'_imp⟩ := sub_basisVec_pos hj hj_pos.le le_rfl
    have hj'_dst : 0 < divFlow (j - j e₀ • basisVec e₀) e₀.dst := by
      rw [divFlow_sub_smul_dst j _ he₀, hdiv]; simpa
    obtain ⟨w', hw's, hw'd, hw'm⟩ := exists_pos_walk_of_divFlow_pos hj'_nn hj'_dst
    have hw'_dst_eq : w'.dst = e₀.src := by_contra fun hs ↦ by
      have hdiv' := divFlow_sub_smul_ne j (j e₀) (Ne.symm hs) fun h ↦ by linarith [h ▸ hw'd]
      simp only [hdiv, Pi.zero_apply] at hdiv'; linarith
    let wLoop : Walk G := (Walk.single e₀).comp w' (by simpa [Walk.dst_single] using hw's.symm)
    simpa [wLoop] using hnoloop wLoop (fun e he ↦ ((Walk.memEdge_comp _ _ _ _).1 he).elim
      (fun h1 ↦ ((Walk.memEdge_single e e₀).1 h1) ▸ hj_pos) (fun h2 ↦ hj'_imp e (hw'm e h2)))
      (by simp [wLoop, hw'_dst_eq])

/-- Finite propagation for the long-term Beckmann constitutive system (`thm:fin_prop`): for any
`C¹` potential `H` on `orthant (Edge G)` with `0 < m ≤ gradWithin H`, there exists a constant
`C > 0` depending only on `G` and `H` such that every constitutive solution `(i, u)` with
`divFlow i = μ - ν` (`μ, ν ∈ ProbDistSet V` with disjoint supports) satisfies
`inDiam unitWeight {0 < i} ≤ ENNReal.ofReal C * pairDiam unitWeight {0 < μ} {0 < ν}`. -/
theorem finite_propagation_long_term [Fintype V] {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    {m : ℝ} (hm : 0 < m) (hgrad : ∀ i ∈ orthant (Edge G), ∀ e : Edge G, m ≤ gradWithin H i e) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (μ ν : V → ℝ), μ ∈ ProbDistSet V → ν ∈ ProbDistSet V →
        (∀ x : V, μ x = 0 ∨ ν x = 0) →
        ∀ (i : Edge G → ℝ) (u : V → ℝ),
          (∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0) → divFlow i = μ - ν →
          inDiam unitWeight {e : Edge G | 0 < i e} ≤
            ENNReal.ofReal C *
              pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} := by
  classical
  by_cases hE : IsEmpty (Edge G)
  · exact ⟨1, one_pos, fun _ _ _ _ _ i _ _ _ ↦ by rw [inDiam_eq_zero_of_isEmpty]; exact zero_le⟩
  · have hE_ne : (Finset.univ : Finset (Edge G)).Nonempty :=
      ⟨Classical.choice (not_isEmpty_iff.1 hE), Finset.mem_univ _⟩
    let K : Set (Edge G → ℝ) := Set.univ.pi fun _ : Edge G ↦ Set.Icc (0 : ℝ) 1
    have hDf := hH.continuousOn_fderivWithin (uniqueDiffOn_orthant (Edge G)) le_rfl
    have hmax_e : ∀ e : Edge G, ∃ M_e : ℝ, ∀ j ∈ K, gradWithin H j e ≤ M_e := fun e ↦ by
      obtain ⟨j₀, _, hj₀⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn
        ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ ((ContinuousLinearMap.apply ℝ ℝ
          (basisVec e)).continuous.comp_continuousOn
            (hDf.mono fun _ hj e' ↦ (hj e' (Set.mem_univ e')).1))
      exact ⟨gradWithin H j₀ e, fun _ hj ↦ hj₀ hj⟩
    choose M_e hM_e using hmax_e; let M : ℝ := max m (Finset.univ.sup' hE_ne M_e)
    have hM_bd : ∀ j ∈ K, ∀ e : Edge G, gradWithin H j e ≤ M := fun j hj e ↦
      (hM_e e j hj).trans ((Finset.le_sup' M_e (Finset.mem_univ e)).trans (le_max_right _ _))
    refine ⟨M / m, div_pos (hm.trans_le (le_max_left _ _)) hm,
      fun μ ν hμ hν hdisj i u hmin hdiv ↦ ?_⟩
    have hi_orth : i ∈ orthant (Edge G) := fun e ↦ (hmin e) ▸ min_le_left _ _
    have hpos_eq : (divFlow i)⁺ = μ := funext fun x ↦ by rcases hdisj x with h0 | h0 <;>
      simp [hdiv, h0, ProbDistSet.nonneg hν x, ProbDistSet.nonneg hμ x]
    have hneg_eq : (divFlow i)⁻ = ν := funext fun x ↦ by rcases hdisj x with h0 | h0 <;>
      simp [hdiv, h0, ProbDistSet.nonneg hν x, ProbDistSet.nonneg hμ x]
    obtain ⟨q, hq_feas, hq_simp, hq_fin, hq_le⟩ :=
      smirnov_decomposition hi_orth (hpos_eq ▸ hμ) (hneg_eq ▸ hν)
    have hi_eq_flow : i = edgeFlow q := sub_eq_zero.1 <| eq_zero_of_divFlow_eq_zero_of_no_pos_loop
      (j := i - edgeFlow q) (fun e ↦ sub_nonneg.2 (hq_le e))
      (by rw [divFlow_sub, divFlow_edgeFlow hq_feas.1 hq_fin, hq_feas.2.2.1, hq_feas.2.2.2,
        posPart_sub_negPart, sub_self]) fun l hl hsd ↦ length_eq_zero_of_constitutive_src_eq_dst
          (fun e ↦ hm.trans_le (hgrad i hi_orth e)) hmin (fun e he ↦ by
            have hle := hl e he; rw [Pi.sub_apply] at hle
            linarith [edgeFlow_nonneg (ProbDistSet.nonneg hq_feas.1) e]) hsd
    have hi_K : i ∈ K := fun e _ ↦ ⟨hi_orth e, by
      rw [hi_eq_flow, edgeFlow_def, ← ProbDistSet.tsum_eq_one hq_feas.1]
      refine (hq_fin e).tsum_le_tsum (fun w ↦ ?_) (ProbDistSet.summable hq_feas.1)
      by_cases hw : 0 < q w
      · exact mul_le_of_le_one_left (ProbDistSet.nonneg hq_feas.1 w)
          (by exact_mod_cast Walk.edgeCount_le_one_of_isSimple (hq_simp w hw) e)
      · rw [le_antisymm (not_lt.1 hw) (ProbDistSet.nonneg hq_feas.1 w), mul_zero]⟩
    have hbound := inDiam_unit_le_ratio_mul_pairDiam hm (hgrad i hi_orth) (hM_bd i hi_K) hmin
    rwa [show {x : V | 0 < divFlow i x} = {x : V | 0 < μ x} from Set.ext fun x ↦ by
        simp [← hpos_eq, posPart_def], show {y : V | divFlow i y < 0} = {y : V | 0 < ν y} from
        Set.ext fun y ↦ by simp [← hneg_eq, negPart_def]] at hbound

/-- Explicit cardinality-bound form of `cor:fin_prop`: for any nonempty disjoint
`Sneg, Spos : Set V` on a finite digraph `G` and any edge subset `A : Set (Edge G)` (in
particular `A = {e | 0 < i e}`),
`inDiam unitWeight A ≤ Fintype.card V * pairDiam unitWeight Sneg Spos`. -/
theorem finite_propagation_beckmann_card [Fintype V] (G : Digraph V)
    {Sneg Spos : Set V} (hSneg : Sneg.Nonempty) (hSpos : Spos.Nonempty) (hdisj : Disjoint Sneg Spos)
    (A : Set (Edge G)) :
    inDiam unitWeight A ≤ (Fintype.card V : ℝ≥0∞) * pairDiam (unitWeight (G := G)) Sneg Spos := by
  obtain ⟨x, hx⟩ := hSneg; obtain ⟨y, hy⟩ := hSpos
  have h1_le_pd : (1 : ℝ≥0∞) ≤ pairDiam (unitWeight (G := G)) Sneg Spos := by
    refine le_trans ?_ (edistWeight_le_pairDiam hx hy)
    rw [edistWeight_def]; refine le_iInf fun w ↦ ?_; rw [walkLengthENN_unitWeight]
    exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ Set.disjoint_iff_forall_ne.1 hdisj hx hy <| by
      have hn := Walk.eq_nil_of_length_zero h0
      exact w.2.1.symm.trans ((congrArg Walk.src hn).trans
        (by rw [Walk.src_nil, ← Walk.dst_nil w.1.src, ← hn, w.2.2]))
  exact (inDiam_le_iff.2 fun w _ hgeo ↦ by
    have hle := hgeo.le_walkLengthENN (u := (w.eraseLoops : Walk G))
      (Walk.eraseLoops_src w) (Walk.eraseLoops_dst w)
    have hnd : (w.eraseLoops : Walk G).walk.vertices.Nodup :=
      (TauCeti.ArrowWalk.isPath_def _).1 ((Walk.isSimple_def _).1 w.eraseLoops.2)
    have hlen_v : (w.eraseLoops : Walk G).walk.vertices.length =
        (w.eraseLoops : Walk G).length + 1 := by
      rw [Walk.walk_def, Walk.length_def]; exact @Quiver.Path.vertices_length V ⟨G.AdjHom⟩ _ _ _
    simp only [walkLengthENN_unitWeight] at hle ⊢
    exact hle.trans (Nat.cast_le.2 (by have := hnd.length_le_card; omega))).trans
      (le_trans (mul_one _).symm.le (mul_le_mul_right h1_le_pd _))

/-- Finite propagation for general Beckmann minimizers (`cor:fin_prop`, `main.tex` lines
1108–1113): for nonempty disjoint `Sneg, Spos : Set V` and
`M ⊆ {f | {0 < f⁺} ⊆ Sneg ∧ {0 < f⁻} ⊆ Spos}`, every `i ∈ BeckmannMinimizers G M H` satisfies
`inDiam unitWeight {0 < i} ≤ ENNReal.ofReal C * pairDiam unitWeight Sneg Spos` for a uniform
`C > 0` depending only on `G` and `H`. -/
theorem finite_propagation_beckmann [Fintype V] {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) {m : ℝ} (hm : 0 < m)
    (hgrad : ∀ i ∈ orthant (Edge G), ∀ e : Edge G, m ≤ gradWithin H i e) : ∃ C : ℝ, 0 < C ∧
      ∀ (Sneg Spos : Set V), Sneg.Nonempty → Spos.Nonempty → Disjoint Sneg Spos →
        ∀ (M : Set (V → ℝ)),
          M ⊆ {f : V → ℝ | {x : V | 0 < f⁺ x} ⊆ Sneg ∧ {y : V | 0 < f⁻ y} ⊆ Spos} →
          ∀ i ∈ BeckmannMinimizers G M H,
            inDiam unitWeight {e : Edge G | 0 < i e} ≤
              ENNReal.ofReal C * pairDiam (unitWeight (G := G)) Sneg Spos := by
  obtain ⟨C₀, hC₀, hfp⟩ := finite_propagation_long_term hH hm hgrad
  refine ⟨max C₀ (Fintype.card V : ℝ), lt_of_lt_of_le hC₀ (le_max_left _ _),
    fun Sneg Spos hSneg hSpos hdisj M hM_supp i hi ↦ ?_⟩
  by_cases hM_prob : M ⊆ {f : V → ℝ | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V}
  · rw [mem_beckmannMinimizers_iff] at hi; let f₀ := divFlow i
    obtain ⟨u, hmin, _⟩ := beckmann_long_term_necessity f₀ hH <| mem_beckmannMinimizers_iff.2
      ⟨hi.1, rfl, fun j ⟨hj_orth, hj_eq⟩ ↦
        hi.2.2 ⟨hj_orth, (Set.mem_singleton_iff.1 hj_eq) ▸ hi.2.1⟩⟩
    have hdisj_f (x : V) : (f₀⁺) x = 0 ∨ (f₀⁻) x = 0 := (le_total (f₀ x) 0).imp
      (fun h ↦ by simp [posPart_eq_zero.2 h]) (fun h ↦ by simp [negPart_eq_zero.2 h])
    exact (hfp (f₀⁺) (f₀⁻) (hM_prob hi.2.1).1 (hM_prob hi.2.1).2 hdisj_f i u hmin
      (posPart_sub_negPart f₀).symm).trans <|
        mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left C₀ _))
          (pairDiam_mono_subset (unitWeight (G := G)) (hM_supp hi.2.1).1 (hM_supp hi.2.1).2)
          (by positivity) (by positivity)
  · refine (finite_propagation_beckmann_card G hSneg hSpos hdisj {e : Edge G | 0 < i e}).trans ?_
    have hcard : (Fintype.card V : ℝ≥0∞) ≤ ENNReal.ofReal (max C₀ (Fintype.card V : ℝ)) := by
      rw [← ENNReal.ofReal_natCast (Fintype.card V)]
      exact ENNReal.ofReal_le_ofReal (le_max_right C₀ _)
    exact mul_le_mul_left hcard _

end DiametersAndFinitePropagation

end Papers.arxiv_2503_21039
