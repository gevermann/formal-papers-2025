module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Distributed Resource Allocation Problem, Lagrangians, and Standing Assumptions A1–A3

This module formalizes the problem formulation, Lagrangians, primal-dual gradient map, synchronous
primal-dual algorithm (`Sync-PD`), and standing Assumptions A1–A3 of Qiang Li, Michal Yemini, and
Hoi-To Wai, *Asynchronous and Stochastic Distributed Resource Allocation* (`arXiv:2509.01172v1`),
Sections 1–3.

## Main declarations

* `PrimalVec`, `DualVec`, `PrimalDualVec`,
  `primalDualSet`: canonical $L^2$ Euclidean primal, dual, and joint primal-dual
  carriers and product feasible sets.
* `avgPrimal`, `gVec`, `jacMul`: averaged decision vector,
  constraint vector, and Jacobian action $(J \bm{g}(x))\lambda$.
* `IsFeasibleResourceAlloc`, `IsOptimalResourceAlloc`,
  `stocLoss`, `origLagrangian`, `regLagrangian`,
  `gradPrimalL`, `gradDualL`, `primalDualGradMap`,
  `syncPDStep`: Equations `(Q:orignal)`, `(eq:stoc_loss)`, `(eq:lag_orig)`,
  `(def:lagrange)`, `(Q:min-max)`, `(eq:pd_syn)`, and primal-dual gradient map $\Phi$.
* `hasGradientAt_regLagrangian_primal`,
  `hasGradientAt_regLagrangian_dual`: Fréchet gradient identities for $\mathcal{L}$.
* `IsBoundedResourceAlloc`, `IsSmoothStronglyConvexLocalObj`,
  `IsConvexSmoothResourceCons`: Assumptions A1 (`assu:compact_set`), A2 (`assu:obj`),
  and A3 (`assu:cons`).

## Source correspondence

* `\label{Q:orignal}` (`main_cdc.tex` ll. 105–113): `IsFeasibleResourceAlloc`,
  `IsOptimalResourceAlloc`.
* `\label{eq:stoc_loss}` (l. 119): `stocLoss`.
* `\label{eq:lag_orig}`, `\label{def:lagrange}`, `\label{Q:min-max}` (ll. 236–252):
  `origLagrangian`, `regLagrangian`, `IsSaddlePointOn`.
* `\label{eq:pd_syn}` (ll. 256–268): `gradPrimalL`, `gradDualL`,
  `syncPDStep`, `primalDualGradMap`.
* `\label{assu:compact_set}`, `\label{assu:obj}`, `\label{assu:cons}` (ll. 497–530):
  `IsBoundedResourceAlloc`, `IsSmoothStronglyConvexLocalObj`,
  `IsConvexSmoothResourceCons`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Canonical Euclidean Primal, Dual, and Joint Carriers -/

/-- Joint primal decision vector space `∏ᵢ₌₁ⁿ ℝᵈ` endowed with the `ℓ²` inner product. -/
abbrev PrimalVec (n d : ℕ) := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))

/-- Dual multiplier space `ℝᵐ` endowed with the Euclidean inner product. -/
abbrev DualVec (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Joint primal-dual space `ℝⁿᵈ × ℝᵐ` endowed with the `L²` product inner product. -/
abbrev PrimalDualVec (n d m : ℕ) := WithLp 2 (PrimalVec n d × DualVec m)

section FeasibleSets

variable {n d m : ℕ}

/-- Joint primal-dual feasible set `(∏ᵢ Cᵢ) × Λ` inside `PrimalDualVec n d m`. -/
def primalDualSet (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) :
    Set (PrimalDualVec n d m) :=
  {w | w.fst ∈ productSet C ∧ w.snd ∈ Λ}

/-- Definitional unfolding of `primalDualSet`. -/
theorem primalDualSet_def (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) :
    primalDualSet C Λ = {w : PrimalDualVec n d m | w.fst ∈ productSet C ∧ w.snd ∈ Λ} := rfl

/-- Membership characterization for `primalDualSet`. -/
@[simp, grind =]
theorem mem_primalDualSet_iff {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    {w : PrimalDualVec n d m} :
    w ∈ primalDualSet C Λ ↔ (∀ i, w.fst i ∈ C i) ∧ w.snd ∈ Λ := Iff.rfl

/-- Nonemptiness of `primalDualSet C Λ`. -/
theorem nonempty_primalDualSet {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    (hC : ∀ i, (C i).Nonempty) (hΛ : Λ.Nonempty) : (primalDualSet C Λ).Nonempty := by
  obtain ⟨lam, hlam⟩ := hΛ
  exact ⟨WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ (hC i).some), lam),
    fun i ↦ (hC i).some_mem, hlam⟩

/-- Convexity of `primalDualSet C Λ`. -/
theorem convex_primalDualSet {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    (hC : ∀ i, Convex ℝ (C i)) (hΛ : Convex ℝ Λ) : Convex ℝ (primalDualSet C Λ) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨fun i ↦ hC i (hx.1 i) (hy.1 i) ha hb hab,
    hΛ hx.2 hy.2 ha hb hab⟩

/-- Closedness of `primalDualSet C Λ`. -/
theorem isClosed_primalDualSet {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    (hC : ∀ i, IsClosed (C i)) (hΛ : IsClosed Λ) : IsClosed (primalDualSet C Λ) := by
  have heq : primalDualSet C Λ =
      WithLp.ofLp ⁻¹' (productSet C ×ˢ Λ) := rfl
  rw [heq]
  exact ((isClosed_productSet hC).prod hΛ).preimage (WithLp.prod_continuous_ofLp 2 _ _)

/-- Completeness of `primalDualSet C Λ`. -/
theorem isComplete_primalDualSet {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    (hC : ∀ i, IsClosed (C i)) (hΛ : IsClosed Λ) : IsComplete (primalDualSet C Λ) :=
  (isClosed_primalDualSet hC hΛ).isComplete

/-- Metric projection onto `primalDualSet C Λ` splits coordinatewise into `metricProj (C i)` and
`metricProj Λ`. -/
theorem metricProj_primalDualSet {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ) (w : PrimalDualVec n d m) :
    metricProj (primalDualSet C Λ) w =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ metricProj (C i) (w.fst i)),
        metricProj Λ w.snd) := by
  let p : PrimalDualVec n d m :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ metricProj (C i) (w.fst i)), metricProj Λ w.snd)
  symm
  rw [eq_metricProj_iff (nonempty_primalDualSet hC_ne hΛ_ne)
    (isClosed_primalDualSet hC_cl hΛ_cl) (convex_primalDualSet hC_cv hΛ_cv)]
  refine ⟨⟨fun i ↦ metricProj_mem (hC_ne i) (hC_cl i) (hC_cv i) (w.fst i),
      metricProj_mem hΛ_ne hΛ_cl hΛ_cv w.snd⟩, fun y hy ↦ ?_⟩
  rw [WithLp.prod_inner_apply]
  have h1 : ⟪(w - p).ofLp.1, (y - p).ofLp.1⟫_ℝ ≤ 0 := by
    change ⟪w.fst - p.fst, y.fst - p.fst⟫_ℝ ≤ 0
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos fun i _ ↦
      inner_sub_metricProj_le_zero (hC_ne i) (hC_cl i) (hC_cv i) (w.fst i) (hy.1 i)
  have h2 : ⟪(w - p).ofLp.2, (y - p).ofLp.2⟫_ℝ ≤ 0 := by
    change ⟪w.snd - p.snd, y.snd - p.snd⟫_ℝ ≤ 0
    exact inner_sub_metricProj_le_zero hΛ_ne hΛ_cl hΛ_cv w.snd hy.2
  linarith

end FeasibleSets

/-! ### Averaged Vector, Constraint Map, and Jacobian Action -/

section AveragedAndConstraints

variable {n d m : ℕ}

/-- Averaged local decision vector `\bar{θ} = (1 / n) ∑ᵢ θᵢ`. -/
noncomputable def avgPrimal (θ : PrimalVec n d) : EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, θ i

/-- Definitional unfolding of `avgPrimal`. -/
theorem avgPrimal_def (θ : PrimalVec n d) :
    avgPrimal θ = ((n : ℝ)⁻¹) • ∑ i : Fin n, θ i := rfl

/-- Additivity of `avgPrimal`. -/
@[simp, grind =]
theorem avgPrimal_add (θ₁ θ₂ : PrimalVec n d) :
    avgPrimal (θ₁ + θ₂) = avgPrimal θ₁ + avgPrimal θ₂ := by
  simp only [avgPrimal_def, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

/-- Distributivity of `avgPrimal` over subtraction. -/
@[simp, grind =]
theorem avgPrimal_sub (θ₁ θ₂ : PrimalVec n d) :
    avgPrimal (θ₁ - θ₂) = avgPrimal θ₁ - avgPrimal θ₂ := by
  simp only [avgPrimal_def, PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- Equivariance of `avgPrimal` under scalar multiplication. -/
@[simp, grind =]
theorem avgPrimal_smul (c : ℝ) (θ : PrimalVec n d) :
    avgPrimal (c • θ) = c • avgPrimal θ := by
  simp only [avgPrimal_def, PiLp.smul_apply, ← Finset.smul_sum, smul_comm c ((n : ℝ)⁻¹)]

/-- If `0 < n` and each `θ i ∈ C i`, then `avgPrimal θ ∈ convexHull ℝ (⋃ i, C i)`. -/
theorem avgPrimal_mem_convexHull (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {θ : PrimalVec n d}
    (hθ : ∀ i, θ i ∈ C i) :
    avgPrimal θ ∈ convexHull ℝ (⋃ i : Fin n, C i) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avgPrimal_def, Finset.smul_sum]
  exact (convex_convexHull ℝ (⋃ i : Fin n, C i)).sum_mem
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
    fun i _ ↦ subset_convexHull ℝ (⋃ r : Fin n, C r) (Set.mem_iUnion.mpr ⟨i, hθ i⟩)

/-- Contraction estimate `‖avgPrimal θ₁ - avgPrimal θ₂‖ ≤ (1 / √n) * ‖θ₁ - θ₂‖` for `0 < n`. -/
theorem norm_avgPrimal_sub_le (hn : 0 < n) (θ₁ θ₂ : PrimalVec n d) :
    ‖avgPrimal θ₁ - avgPrimal θ₂‖ ≤ (1 / Real.sqrt n) * ‖θ₁ - θ₂‖ := by
  rw [← avgPrimal_sub, avgPrimal_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hsum : ‖∑ i : Fin n, (θ₁ - θ₂) i‖ ≤ ∑ i : Fin n, ‖(θ₁ - θ₂) i‖ := norm_sum_le _ _
  have hcs : ∑ i : Fin n, ‖(θ₁ - θ₂) i‖ ≤ Real.sqrt n * ‖θ₁ - θ₂‖ := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖(θ₁ - θ₂) i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    rw [PiLp.norm_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hinv_sqrt : (n : ℝ)⁻¹ * Real.sqrt n = 1 / Real.sqrt n := by
    have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n ^ 2)⁻¹ * Real.sqrt n := by rw [hsq]
      _ = 1 / Real.sqrt n := by field_simp [hpos.ne']
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (θ₁ - θ₂) i‖
      ≤ (n : ℝ)⁻¹ * (Real.sqrt n * ‖θ₁ - θ₂‖) := by gcongr; exact hsum.trans hcs
    _ = ((n : ℝ)⁻¹ * Real.sqrt n) * ‖θ₁ - θ₂‖ := by ring
    _ = (1 / Real.sqrt n) * ‖θ₁ - θ₂‖ := by rw [hinv_sqrt]

/-- Weaker norm bound `‖avgPrimal θ₁ - avgPrimal θ₂‖ ≤ ‖θ₁ - θ₂‖` for `0 < n`. -/
theorem norm_avgPrimal_sub_le_norm (hn : 0 < n) (θ₁ θ₂ : PrimalVec n d) :
    ‖avgPrimal θ₁ - avgPrimal θ₂‖ ≤ ‖θ₁ - θ₂‖ := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hdiv : 1 / Real.sqrt n ≤ 1 := div_le_one_of_le₀ h1 (Real.sqrt_nonneg n)
  exact (norm_avgPrimal_sub_le hn θ₁ θ₂).trans
    (mul_le_of_le_one_left (norm_nonneg _) hdiv)

/-- Vector-valued coupling constraint map `g(x) = [g₁(x), ..., gₘ(x)]` in `DualVec m`. -/
def gVec (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : DualVec m :=
  WithLp.toLp 2 (fun j ↦ g j x)

/-- Definitional unfolding of `gVec`. -/
theorem gVec_def (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gVec g x = WithLp.toLp 2 (fun j ↦ g j x) := rfl

/-- Coordinatewise evaluation of `gVec`. -/
@[simp, grind =]
theorem gVec_apply (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin m) : gVec g x j = g j x := rfl

/-- Euclidean Lipschitz bound on `gVec g` over a convex set `S` when each `‖∇gⱼ‖ ≤ M`. -/
theorem norm_gVec_sub_le {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 ≤ M)
    (hg_grad : ∀ j, ∀ x ∈ S, HasGradientAt (g j) (gradg j x) x)
    (hg_bd : ∀ x ∈ S, ∀ j, ‖gradg j x‖ ≤ M)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) :
    ‖gVec g x - gVec g y‖ ≤ Real.sqrt m * M * ‖x - y‖ := by
  have hcomp : ∀ j : Fin m, ‖g j x - g j y‖ ≤ M * ‖x - y‖ := fun j ↦ by
    have hderiv : ∀ z ∈ S, HasFDerivWithinAt (g j) (InnerProductSpace.toDual ℝ _ (gradg j z)) S z :=
      fun z hz ↦ (hg_grad j z hz).hasFDerivAt.hasFDerivWithinAt
    have hnorm : ∀ z ∈ S, ‖InnerProductSpace.toDual ℝ _ (gradg j z)‖ ≤ M := fun z hz ↦ by
      rw [LinearIsometryEquiv.norm_map]; exact hg_bd z hz j
    exact hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hnorm hy hx
  have hsq : ‖gVec g x - gVec g y‖ ^ 2 ≤ (Real.sqrt m * M * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin m, ‖(gVec g x - gVec g y) j‖ ^ 2
        ≤ ∑ _j : Fin m, (M * ‖x - y‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          change ‖g j x - g j y‖ ^ 2 ≤ (M * ‖x - y‖) ^ 2
          exact pow_le_pow_left₀ (norm_nonneg _) (hcomp j) 2
      _ = (m : ℝ) * (M * ‖x - y‖) ^ 2 := by simp [nsmul_eq_mul]
      _ = (Real.sqrt m * M * ‖x - y‖) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Jacobian-vector product `(J g(x)) λ = ∑ⱼ λⱼ ∇gⱼ(x)` in `EuclideanSpace ℝ (Fin d)`. -/
def jacMul (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (lam : DualVec m) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin m, lam j • gradg j x

/-- Definitional unfolding of `jacMul`. -/
theorem jacMul_def (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (lam : DualVec m) :
    jacMul gradg x lam = ∑ j : Fin m, lam j • gradg j x := rfl

/-- Linearity of `jacMul` in the dual vector under subtraction. -/
@[simp, grind =]
theorem jacMul_sub_dual (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ : DualVec m) :
    jacMul gradg x lam₁ - jacMul gradg x lam₂ = jacMul gradg x (lam₁ - lam₂) := by
  simp only [jacMul_def, ← Finset.sum_sub_distrib, PiLp.sub_apply, sub_smul]

/-- Operator-norm bound `‖(J g(x)) λ‖ ≤ √m * M * ‖λ‖` when `∀ j, ‖∇gⱼ(x)‖ ≤ M`. -/
theorem norm_jacMul_le {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {M : ℝ} (hbd : ∀ j, ‖gradg j x‖ ≤ M) (lam : DualVec m) :
    ‖jacMul gradg x lam‖ ≤ Real.sqrt m * M * ‖lam‖ := by
  by_cases hm : m = 0
  · subst hm; simp [jacMul_def]
  · rw [jacMul_def]
    have hM' : 0 ≤ M := (norm_nonneg _).trans (hbd ⟨0, Nat.pos_of_ne_zero hm⟩)
    have h1 : ‖∑ j : Fin m, lam j • gradg j x‖ ≤ ∑ j : Fin m, ‖lam j • gradg j x‖ :=
      norm_sum_le _ _
    have h2 : ∑ j : Fin m, ‖lam j • gradg j x‖ ≤ ∑ j : Fin m, |lam j| * M := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbd j) (abs_nonneg _)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |lam j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have h3 : ∑ j : Fin m, |lam j| * M ≤ Real.sqrt m * M * ‖lam‖ := by
      rw [PiLp.norm_eq_of_L2]
      calc ∑ j : Fin m, |lam j| * M
          = (∑ j : Fin m, |lam j|) * M := (Finset.sum_mul _ _ M).symm
        _ ≤ (Real.sqrt m * √(∑ j : Fin m, ‖lam j‖ ^ 2)) * M := by
            gcongr; simpa only [Real.norm_eq_abs, sq_abs] using hcs
        _ = Real.sqrt m * M * √(∑ j : Fin m, ‖lam j‖ ^ 2) := by ring
    exact (h1.trans h2).trans h3

/-- Smoothness difference bound `‖(J g(x) - J g(y)) λ‖ ≤ L_g * ‖λ‖ * ‖x - y‖` where
`L_g = √(∑ⱼ Lⱼ²)`. -/
theorem norm_jacMul_sub_le {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x y : EuclideanSpace ℝ (Fin d)} {L_j : Fin m → ℝ}
    (hlip : ∀ j, ‖gradg j x - gradg j y‖ ≤ L_j j * ‖x - y‖) (lam : DualVec m) :
    ‖jacMul gradg x lam - jacMul gradg y lam‖ ≤
      Real.sqrt (∑ j : Fin m, L_j j ^ 2) * ‖lam‖ * ‖x - y‖ := by
  rw [jacMul_def, jacMul_def, ← Finset.sum_sub_distrib]
  have h1 : ‖∑ j : Fin m, (lam j • gradg j x - lam j • gradg j y)‖ ≤
      ∑ j : Fin m, |lam j| * (L_j j * ‖x - y‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hlip j) (abs_nonneg _)
  have h2 : ∑ j : Fin m, |lam j| * L_j j ≤ Real.sqrt (∑ j : Fin m, L_j j ^ 2) * ‖lam‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
      (fun j ↦ L_j j) (fun j ↦ |lam j|)
    rw [PiLp.norm_eq_of_L2]
    calc ∑ j : Fin m, |lam j| * L_j j
        = ∑ j : Fin m, L_j j * |lam j| := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ ≤ √(∑ j : Fin m, L_j j ^ 2) * √(∑ j : Fin m, |lam j| ^ 2) := hcs
      _ = √(∑ j : Fin m, L_j j ^ 2) * √(∑ j : Fin m, ‖lam j‖ ^ 2) := by
          simp only [Real.norm_eq_abs, sq_abs]
  calc ‖∑ j : Fin m, (lam j • gradg j x - lam j • gradg j y)‖
      ≤ ∑ j : Fin m, |lam j| * (L_j j * ‖x - y‖) := h1
    _ = (∑ j : Fin m, |lam j| * L_j j) * ‖x - y‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (Real.sqrt (∑ j : Fin m, L_j j ^ 2) * ‖lam‖) * ‖x - y‖ := by
        gcongr

end AveragedAndConstraints

/-! ### Original Problem, Stochastic Loss, Lagrangians, and Sync-PD -/

section ProblemAndLagrangian

variable {n d m : ℕ}

/-- Feasibility for the general distributed resource allocation problem `(Q:orignal)`. -/
def IsFeasibleResourceAlloc (A : Fin m → Fin n → ℝ)
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (θ : PrimalVec n d) : Prop :=
  (∀ i, θ i ∈ C i) ∧ ∀ j, g j (∑ i : Fin n, A j i • θ i) ≤ 0

/-- Definitional unfolding of `IsFeasibleResourceAlloc`. -/
theorem isFeasibleResourceAlloc_def (A : Fin m → Fin n → ℝ)
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (θ : PrimalVec n d) :
    IsFeasibleResourceAlloc A C g θ =
      ((∀ i, θ i ∈ C i) ∧ ∀ j, g j (∑ i : Fin n, A j i • θ i) ≤ 0) := rfl

/-- When `A j i = 1 / n`, feasibility reduces to constraint satisfaction on `avgPrimal θ`. -/
@[simp, grind =]
theorem isFeasibleResourceAlloc_avg_iff (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (θ : PrimalVec n d) :
    IsFeasibleResourceAlloc (fun _ _ ↦ (n : ℝ)⁻¹) C g θ ↔
      (∀ i, θ i ∈ C i) ∧ ∀ j, g j (avgPrimal θ) ≤ 0 := by
  simp only [IsFeasibleResourceAlloc, avgPrimal_def, Finset.smul_sum]

/-- Global optimality for the distributed resource allocation problem `(Q:orignal)`. -/
def IsOptimalResourceAlloc (A : Fin m → Fin n → ℝ)
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (θStar : PrimalVec n d) : Prop :=
  IsFeasibleResourceAlloc A C g θStar ∧
    ∀ θ, IsFeasibleResourceAlloc A C g θ → (∑ i : Fin n, f i (θStar i)) ≤ ∑ i : Fin n, f i (θ i)

/-- Expected local stochastic loss `fᵢ(θᵢ) = 𝔼_{Zᵢ ~ 𝒟ᵢ}[ℓᵢ(θᵢ; Zᵢ)]` from `(eq:stoc_loss)`. -/
noncomputable def stocLoss {ZSpace : Type*} [MeasurableSpace ZSpace]
    (ℓ : EuclideanSpace ℝ (Fin d) → ZSpace → ℝ) (𝒟 : MeasureTheory.Measure ZSpace)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ℓ x z ∂𝒟

/-- Definitional unfolding of `stocLoss`. -/
theorem stocLoss_def {ZSpace : Type*} [MeasurableSpace ZSpace]
    (ℓ : EuclideanSpace ℝ (Fin d) → ZSpace → ℝ) (𝒟 : MeasureTheory.Measure ZSpace)
    (x : EuclideanSpace ℝ (Fin d)) :
    stocLoss ℓ 𝒟 x = ∫ z, ℓ x z ∂𝒟 := rfl

/-- Unregularized Lagrangian `∑ᵢ fᵢ(θᵢ) + λᵀ g(\bar{θ})` from `(eq:lag_orig)`. -/
noncomputable def origLagrangian (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) : ℝ :=
  (∑ i : Fin n, f i (θ i)) + ⟪lam, gVec g (avgPrimal θ)⟫_ℝ

/-- Definitional unfolding of `origLagrangian`. -/
theorem origLagrangian_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) :
    origLagrangian f g θ lam = (∑ i : Fin n, f i (θ i)) + ⟪lam, gVec g (avgPrimal θ)⟫_ℝ := rfl

/-- Tikhonov-regularized Lagrangian `ℒ(θ, λ) = ∑ᵢ fᵢ(θᵢ) + λᵀ g(\bar{θ}) - (υ/2)‖λ‖²` from
`(def:lagrange)`. -/
noncomputable def regLagrangian (υ : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) : ℝ :=
  origLagrangian f g θ lam - (υ / 2) * ‖lam‖ ^ 2

/-- Definitional unfolding of `regLagrangian`. -/
theorem regLagrangian_def (υ : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) :
    regLagrangian υ f g θ lam =
      (∑ i : Fin n, f i (θ i)) + ⟪lam, gVec g (avgPrimal θ)⟫_ℝ - (υ / 2) * ‖lam‖ ^ 2 := rfl

/-- Primal partial gradient `∇_{θᵢ} ℒ(θ, λ) = ∇fᵢ(θᵢ) + (1/n)(J g(\bar{θ})) λ`. -/
noncomputable def gradPrimalL (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : PrimalVec n d) (lam : DualVec m) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  gradf i (θ i) + ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam

/-- Definitional unfolding of `gradPrimalL`. -/
theorem gradPrimalL_def (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : PrimalVec n d) (lam : DualVec m) (i : Fin n) :
    gradPrimalL gradf gradg θ lam i =
      gradf i (θ i) + ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam := rfl

/-- Dual gradient `∇_λ ℒ(θ, λ) = g(\bar{θ}) - υ λ`. -/
noncomputable def gradDualL (υ : ℝ) (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) : DualVec m :=
  gVec g (avgPrimal θ) - υ • lam

/-- Definitional unfolding of `gradDualL`. -/
theorem gradDualL_def (υ : ℝ) (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) :
    gradDualL υ g θ lam = gVec g (avgPrimal θ) - υ • lam := rfl

/-- Primal-dual gradient map `Φ(θ, λ) = (∇_θ ℒ(θ, λ), -∇_λ ℒ(θ, λ))` in
`PrimalDualVec n d m`. -/
noncomputable def primalDualGradMap (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : PrimalDualVec n d m) : PrimalDualVec n d m :=
  WithLp.toLp 2 (WithLp.toLp 2 (gradPrimalL gradf gradg w.fst w.snd),
    -gradDualL υ g w.fst w.snd)

/-- Definitional unfolding of `primalDualGradMap`. -/
theorem primalDualGradMap_def (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : PrimalDualVec n d m) :
    primalDualGradMap υ gradf gradg g w =
      WithLp.toLp 2 (WithLp.toLp 2 (gradPrimalL gradf gradg w.fst w.snd),
        -gradDualL υ g w.fst w.snd) := rfl

/-- Primal evaluation of `primalDualGradMap`. -/
@[simp, grind =]
theorem primalDualGradMap_fst (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : PrimalDualVec n d m) (i : Fin n) :
    (primalDualGradMap υ gradf gradg g w).fst i = gradPrimalL gradf gradg w.fst w.snd i := rfl

/-- Dual evaluation of `primalDualGradMap`. -/
@[simp, grind =]
theorem primalDualGradMap_snd (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : PrimalDualVec n d m) :
    (primalDualGradMap υ gradf gradg g w).snd = -gradDualL υ g w.fst w.snd := rfl

/-- One synchronous primal-dual (`Sync-PD`) step from `(eq:pd_syn)`. -/
noncomputable def syncPDStep (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m))
    (υ : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (w : PrimalDualVec n d m) :
    PrimalDualVec n d m :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ metricProj (C i)
      (w.fst i - γ • gradPrimalL gradf gradg w.fst w.snd i)),
    metricProj Λ (w.snd + γ • gradDualL υ g w.fst w.snd))

/-- Definitional unfolding of `syncPDStep`. -/
theorem syncPDStep_def (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m))
    (υ : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (w : PrimalDualVec n d m) :
    syncPDStep C Λ υ gradf gradg g γ w =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ metricProj (C i)
          (w.fst i - γ • gradPrimalL gradf gradg w.fst w.snd i)),
        metricProj Λ (w.snd + γ • gradDualL υ g w.fst w.snd)) := rfl

/-- Under `metricProj_primalDualSet`, `syncPDStep` equals projected forward-backward along
`primalDualGradMap`. -/
theorem syncPDStep_eq_metricProj_sub (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (DualVec m)) (υ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (w : PrimalDualVec n d m)
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ) :
    syncPDStep C Λ υ gradf gradg g γ w =
      metricProj (primalDualSet C Λ) (w - γ • primalDualGradMap υ gradf gradg g w) := by
  rw [metricProj_primalDualSet hC_ne hC_cl hC_cv hΛ_ne hΛ_cl hΛ_cv]
  simp only [syncPDStep_def, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd,
    PiLp.sub_apply, PiLp.smul_apply, primalDualGradMap_fst, primalDualGradMap_snd,
    smul_neg, sub_neg_eq_add]

/-- Fréchet gradient of `y ↦ regLagrangian υ f g (update θ i y) λ` at `θ i`. -/
theorem hasGradientAt_regLagrangian_primal
    {υ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : PrimalVec n d} {lam : DualVec m} {i : Fin n}
    (hf : HasGradientAt (f i) (gradf i (θ i)) (θ i))
    (hg : ∀ j, HasGradientAt (g j) (gradg j (avgPrimal θ)) (avgPrimal θ)) :
    HasGradientAt (fun y ↦ regLagrangian υ f g
        (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)) lam)
      (gradPrimalL gradf gradg θ lam i) (θ i) := by
  classical
  have hsum : HasGradientAt
      (fun y ↦ ∑ r : Fin n, f r (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y) r))
      (gradf i (θ i)) (θ i) := by
    have heq : (fun y ↦ ∑ r : Fin n, f r (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y) r)) =
        fun y ↦ f i y + ∑ r ∈ Finset.univ.erase i, f r (θ r) := by
      ext y
      rw [← Finset.add_sum_erase Finset.univ
        (fun r ↦ f r (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y) r))
        (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [heq]
    exact hf.add_const _
  have havg_fderiv : HasFDerivAt
      (fun y ↦ avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)))
      (((n : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (θ i) := by
    let c₀ : EuclideanSpace ℝ (Fin d) :=
      ((n : ℝ)⁻¹) • ∑ r ∈ Finset.univ.erase i, θ r
    have heq : (fun y ↦ avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y))) =
        fun y ↦ ((n : ℝ)⁻¹) • y + c₀ := by
      funext y
      simp only [avgPrimal_def]
      have hsum_upd : ∑ r : Fin n,
          (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)) r =
          y + ∑ r ∈ Finset.univ.erase i, θ r := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun r ↦ (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)) r)
          (Finset.mem_univ i)]
        change Function.update (WithLp.ofLp θ) i y i +
            ∑ r ∈ Finset.univ.erase i, Function.update (WithLp.ofLp θ) i y r =
          y + ∑ r ∈ Finset.univ.erase i, θ r
        rw [Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun r hr ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      rw [hsum_upd, smul_add]
    rw [heq]
    have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ)⁻¹) • y)
        (((n : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (θ i) :=
      (hasFDerivAt_id (θ i)).const_smul ((n : ℝ)⁻¹)
    simpa using hid.add_const c₀
  have hcpl_item : ∀ j : Fin m, HasFDerivAt
      (fun y ↦ lam j * g j (avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y))))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (((n : ℝ)⁻¹) • (lam j • gradg j (avgPrimal θ)))) (θ i) := fun j ↦ by
    have hcomp_grad : HasFDerivAt
        (fun y ↦ g j (avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y))))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradg j (avgPrimal θ))).comp
          (((n : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) (θ i) := by
      have hupd : WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i (θ i)) = θ :=
        PiLp.ext fun r ↦ by
          change Function.update (WithLp.ofLp θ) i (θ i) r = θ r
          by_cases hr : r = i
          · subst hr; exact Function.update_self _ _ _
          · exact Function.update_of_ne hr (θ i) (WithLp.ofLp θ)
      have hga : HasFDerivAt (g j)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradg j (avgPrimal θ)))
          (avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i (θ i)))) := by
        rw [hupd]
        exact (hg j).hasFDerivAt
      exact hga.comp (θ i) havg_fderiv
    have hconst := hcomp_grad.const_mul (lam j)
    refine hconst.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, real_inner_smul_right, real_inner_smul_left]
    ring
  have hcpl : HasGradientAt
      (fun y ↦ ⟪lam, gVec g (avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)))⟫_ℝ)
      (((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam) (θ i) := by
    have heq : (fun y ↦ ⟪lam, gVec g (avgPrimal (WithLp.toLp 2
        (Function.update (WithLp.ofLp θ) i y)))⟫_ℝ) =
        fun y ↦ ∑ j : Fin m,
          lam j * g j (avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y))) := by
      ext y
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [heq, hasGradientAt_iff_hasFDerivAt, jacMul_def, Finset.smul_sum, map_sum]
    exact HasFDerivAt.fun_sum fun j _ ↦ hcpl_item j
  have hfinal : HasGradientAt
      (fun y ↦ (∑ r : Fin n, f r (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y) r)) +
        ⟪lam, gVec g (avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)))⟫_ℝ -
        (υ / 2) * ‖lam‖ ^ 2)
      (gradf i (θ i) + ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam) (θ i) := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hsum.hasFDerivAt.fun_add hcpl.hasFDerivAt).sub_const ((υ / 2) * ‖lam‖ ^ 2)
  have hfn : (fun y ↦ regLagrangian υ f g
      (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)) lam) =
      fun y ↦ (∑ r : Fin n, f r (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y) r)) +
        ⟪lam, gVec g (avgPrimal (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)))⟫_ℝ -
        (υ / 2) * ‖lam‖ ^ 2 := by
    funext y; rfl
  rw [hfn, gradPrimalL_def]
  exact hfinal

/-- Fréchet gradient of `λ ↦ regLagrangian υ f g θ λ` at `λ`. -/
theorem hasGradientAt_regLagrangian_dual
    (υ : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (θ : PrimalVec n d) (lam : DualVec m) :
    HasGradientAt (fun μ ↦ regLagrangian υ f g θ μ) (gradDualL υ g θ lam) lam := by
  have h1 : HasGradientAt (fun μ : DualVec m ↦ ⟪μ, gVec g (avgPrimal θ)⟫_ℝ)
      (gVec g (avgPrimal θ)) lam := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hl : (fun μ : DualVec m ↦ ⟪μ, gVec g (avgPrimal θ)⟫_ℝ) =
        InnerProductSpace.toDual ℝ (DualVec m) (gVec g (avgPrimal θ)) := by
      ext μ; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hl]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 : HasGradientAt (fun μ : DualVec m ↦ (υ / 2) * ‖μ‖ ^ 2) (υ • lam) lam := by
    have hnorm := (hasStrictFDerivAt_norm_sq lam).hasFDerivAt
    have hsc := hnorm.const_mul (υ / 2)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hsc.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  have h3 : HasGradientAt
      (fun μ ↦ (∑ i : Fin n, f i (θ i) + ⟪μ, gVec g (avgPrimal θ)⟫_ℝ) - (υ / 2) * ‖μ‖ ^ 2)
      (gVec g (avgPrimal θ) - υ • lam) lam := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (h1.hasFDerivAt.const_add (∑ i : Fin n, f i (θ i))).fun_sub h2.hasFDerivAt
  have hfn : (fun μ ↦ regLagrangian υ f g θ μ) =
      fun μ ↦ (∑ i : Fin n, f i (θ i) + ⟪μ, gVec g (avgPrimal θ)⟫_ℝ) - (υ / 2) * ‖μ‖ ^ 2 := by
    funext μ; rfl
  rw [hfn, gradDualL_def]
  exact h3

end ProblemAndLagrangian

/-! ### Standing Assumptions A1–A3 (`assu:compact_set`, `assu:obj`, `assu:cons`) -/

section AssumptionsA1ToA3

/-- Assumption A1 (`\label{assu:compact_set}`): diameter `D` on `∏ᵢ Cᵢ` and `Λ`, and uniform
gradient bound `M` on `∇gⱼ(\bar{θ})`, `∇_{θᵢ} L(θ, λ; z)`, and `∇_λ L(θ, λ; z)` over
`z ∈ supp(𝒟)^n`. -/
def IsBoundedResourceAlloc {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m))
    (𝒟 : ∀ i, MeasureTheory.Measure (ZSpace i))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (υ D M : ℝ) : Prop :=
  0 < D ∧ 0 < M ∧
  (∀ θ ∈ productSet C, ∀ θ' ∈ productSet C, ‖θ - θ'‖ ≤ D) ∧
  (∀ lam ∈ Λ, ∀ lam' ∈ Λ, ‖lam - lam'‖ ≤ D) ∧
  (∀ θ ∈ productSet C, ∀ j, ‖gradg j (avgPrimal θ)‖ ≤ M) ∧
  (∀ θ ∈ productSet C, ∀ lam ∈ Λ, ∀ z : ∀ i, ZSpace i,
    (∀ i, z i ∈ (𝒟 i).support) →
    (∀ i, ‖gradℓ i (θ i) (z i) + ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam‖ ≤ M) ∧
    ‖gVec g (avgPrimal θ) - υ • lam‖ ≤ M)

/-- Assumption A2 (`\label{assu:obj}`): each local cost `fᵢ` is `Lᵢ`-smooth and `μᵢ`-strongly
convex on `Cᵢ` with `μᵢ > 0`. -/
def IsSmoothStronglyConvexLocalObj {n d : ℕ}
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_f μ_f : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ L_f i ∧ 0 < μ_f i ∧
    (∀ x ∈ C i, HasGradientAt (f i) (gradf i x) x) ∧
    (∀ x ∈ C i, ∀ y ∈ C i, ‖gradf i x - gradf i y‖ ≤ L_f i * ‖x - y‖) ∧
    (∀ x ∈ C i, ∀ y ∈ C i,
      f i x + ⟪gradf i x, y - x⟫_ℝ + (μ_f i / 2) * ‖y - x‖ ^ 2 ≤ f i y)

/-- Helper deriving `IsSmoothStronglyConvexLocalObj` from `StrongConvexOn`. -/
theorem isSmoothStronglyConvexLocalObj_of_strongConvexOn {n d : ℕ}
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hpos : ∀ i, 0 ≤ L_f i ∧ 0 < μ_f i)
    (hgrad : ∀ i, ∀ x ∈ C i, HasGradientAt (f i) (gradf i x) x)
    (hsmooth : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ‖gradf i x - gradf i y‖ ≤ L_f i * ‖x - y‖)
    (hsc : ∀ i, StrongConvexOn (C i) (μ_f i) (f i)) :
    IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f := fun i ↦
  ⟨(hpos i).1, (hpos i).2, hgrad i, hsmooth i, fun x hx y hy ↦ by
    have h1 := (hsc i).add_add_le_of_hasFDerivWithinAt hx hy
      (hgrad i x hx).hasFDerivAt.hasFDerivWithinAt
    simpa only [InnerProductSpace.toDual_apply_apply] using h1⟩

/-- Assumption A3 (`\label{assu:cons}`): each coupling constraint `gⱼ` is convex and `Lⱼ`-smooth on
`conv(⋃ᵢ Cᵢ)`. -/
def IsConvexSmoothResourceCons {n d m : ℕ}
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_g : Fin m → ℝ) : Prop :=
  ∀ j, 0 ≤ L_g j ∧
    ConvexOn ℝ (convexHull ℝ (⋃ i : Fin n, C i)) (g j) ∧
    (∀ x ∈ convexHull ℝ (⋃ i : Fin n, C i), HasGradientAt (g j) (gradg j x) x) ∧
    (∀ x ∈ convexHull ℝ (⋃ i : Fin n, C i), ∀ y ∈ convexHull ℝ (⋃ i : Fin n, C i),
      ‖gradg j x - gradg j y‖ ≤ L_g j * ‖x - y‖)

end AssumptionsA1ToA3

end Papers.arxiv_2509_01172
