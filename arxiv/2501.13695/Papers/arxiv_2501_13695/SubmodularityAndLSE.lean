module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2501_13695.ConesAndAmann
public import Papers.arxiv_2501_13695.MultivariateDiff
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lattice Submodularity, Topkis' Characterization Theorem, and Log-Sum-Exp (Section 3)

Formalization of Section 3 (together with the submodularity repairs for the Section 2 examples)
of Constantin P. Niculescu, *Old and New on Strongly Subadditive/Superadditive Functions*
(`arXiv:2501.13695`), under standard Lean axioms, including:

- Lattice submodularity and supermodularity on subsets and cones (`IsSubmodularOn`,
  `IsSupermodularOn`), linked to `TauCeti.IsSubmodular` on `Set.univ`.
- Theorem 5 (Topkis' characterization theorem on `ℝ_+^N` and `ℝ^N`): characterization of
  submodularity and supermodularity via the sign of mixed second-order partial derivatives.
- Submodularity on `ℝ^N` and `ℝ_+^N` for pairwise difference sums of `C^2` convex functions
  (`pairDiffSum_isSubmodularOn_univ`, `pairDiffSum_isSubmodularOn_piNonneg`) and for Jensen gaps
  of `C^2` concave functions (`jensenGap_isSubmodularOn_univ`,
  `jensenGap_isSubmodularOn_piNonneg`), deduced from Topkis' theorem and the off-diagonal Hessian
  bounds in `MultivariateDiff`.
- Corollary 5: every strongly subadditive (respectively strongly
  superadditive) function on `ℝ_+^N` or `ℝ^N` is submodular (respectively supermodular).
- The log-sum-exp function `lse`: proof of submodularity via Topkis' theorem, a valid `2`-variable
  witness (`lse_two_secondDiffOp_pos`) showing `lse` is not strongly subadditive, and a proof
  (`lse_two_paper_triple_secondDiffOp_neg`) that the paper's stated triple `x = (1, 0)`,
  `y = (0, 1)`, `z = (1, 1)` actually gives a strictly negative second-order difference.
- Remark 4: comonotonicity, Chebyshev's algebraic sum inequality,
  and comonotonic strong superadditivity of `lse`.
-/

@[expose] public section

namespace Papers.arxiv_2501_13695

open Filter Set Topology

/-! ### 1. Lattice Submodularity and Supermodularity on Sets and Cones -/

section LatticeSubmodularity

variable {E : Type*} [Lattice E]

/-- A real-valued function `Φ` on a lattice `E` is **submodular** on `S : Set E` if
`Φ (x ⊔ y) + Φ (x ⊓ y) ≤ Φ x + Φ y` for all `x, y ∈ S`. -/
def IsSubmodularOn (S : Set E) (Φ : E → ℝ) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → Φ (x ⊔ y) + Φ (x ⊓ y) ≤ Φ x + Φ y

/-- A real-valued function `Φ` on a lattice `E` is **supermodular** on `S : Set E` if
`Φ x + Φ y ≤ Φ (x ⊔ y) + Φ (x ⊓ y)` for all `x, y ∈ S`. -/
def IsSupermodularOn (S : Set E) (Φ : E → ℝ) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → Φ x + Φ y ≤ Φ (x ⊔ y) + Φ (x ⊓ y)

/-- Definitional expansion of `IsSubmodularOn`. -/
theorem isSubmodularOn_def (S : Set E) (Φ : E → ℝ) :
    IsSubmodularOn S Φ ↔ ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → Φ (x ⊔ y) + Φ (x ⊓ y) ≤ Φ x + Φ y :=
  Iff.rfl

/-- Definitional expansion of `IsSupermodularOn`. -/
theorem isSupermodularOn_def (S : Set E) (Φ : E → ℝ) :
    IsSupermodularOn S Φ ↔ ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → Φ x + Φ y ≤ Φ (x ⊔ y) + Φ (x ⊓ y) :=
  Iff.rfl

/-- Submodularity on `Set.univ` coincides with `TauCeti.IsSubmodular`. -/
theorem isSubmodularOn_univ_iff (Φ : E → ℝ) :
    IsSubmodularOn Set.univ Φ ↔ TauCeti.IsSubmodular Φ := by
  rw [TauCeti.isSubmodular_def]
  exact ⟨fun h x y ↦ h (mem_univ x) (mem_univ y), fun h x y _ _ ↦ h x y⟩

/-- `Φ` is supermodular on `S` if and only if `-Φ` is submodular on `S`. -/
theorem isSupermodularOn_iff_neg (S : Set E) (Φ : E → ℝ) :
    IsSupermodularOn S Φ ↔ IsSubmodularOn S (-Φ) := by
  refine ⟨fun h x y hx hy ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · simp only [Pi.neg_apply]; linarith [h hx hy]
  · have hxy := h hx hy; simp only [Pi.neg_apply] at hxy; linarith

/-- `Φ` is submodular on `S` if and only if `-Φ` is supermodular on `S`. -/
theorem isSubmodularOn_iff_neg (S : Set E) (Φ : E → ℝ) :
    IsSubmodularOn S Φ ↔ IsSupermodularOn S (-Φ) := by
  rw [isSupermodularOn_iff_neg, neg_neg]

/-- Submodularity restricts to subsets. -/
theorem IsSubmodularOn.mono {S T : Set E} {Φ : E → ℝ} (h : IsSubmodularOn T Φ) (hST : S ⊆ T) :
    IsSubmodularOn S Φ :=
  fun _ _ hx hy ↦ h (hST hx) (hST hy)

/-- Supermodularity restricts to subsets. -/
theorem IsSupermodularOn.mono {S T : Set E} {Φ : E → ℝ} (h : IsSupermodularOn T Φ) (hST : S ⊆ T) :
    IsSupermodularOn S Φ :=
  fun _ _ hx hy ↦ h (hST hx) (hST hy)

/-- The pointwise sum of two submodular functions on `S` is submodular on `S`. -/
theorem IsSubmodularOn.add {S : Set E} {Φ Ψ : E → ℝ}
    (hΦ : IsSubmodularOn S Φ) (hΨ : IsSubmodularOn S Ψ) :
    IsSubmodularOn S (Φ + Ψ) := by
  intro x y hx hy; simp only [Pi.add_apply]; linarith [hΦ hx hy, hΨ hx hy]

/-- The pointwise sum of two supermodular functions on `S` is supermodular on `S`. -/
theorem IsSupermodularOn.add {S : Set E} {Φ Ψ : E → ℝ}
    (hΦ : IsSupermodularOn S Φ) (hΨ : IsSupermodularOn S Ψ) :
    IsSupermodularOn S (Φ + Ψ) := by
  intro x y hx hy; simp only [Pi.add_apply]; linarith [hΦ hx hy, hΨ hx hy]

end LatticeSubmodularity

section EuclideanCones

/-- The nonnegative orthant `ℝ_+^n = {x ∈ ℝ^n | ∀ i, 0 ≤ x i}`. -/
def piNonnegSet (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

@[simp]
theorem mem_piNonnegSet {n : ℕ} {x : Fin n → ℝ} : x ∈ piNonnegSet n ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The topological interior of `ℝ_+^n` is `ℝ_{++}^n`. -/
@[simp]
theorem interior_piNonnegSet (n : ℕ) : interior (piNonnegSet n) = piPosSet n := by
  have heq : piNonnegSet n = Set.univ.pi fun _ : Fin n ↦ Ici (0 : ℝ) := by ext x; simp [Pi.le_def]
  rw [heq, interior_pi_set finite_univ]; ext x; simp

end EuclideanCones

/-! ### 2. Topkis' Characterization Theorem (Theorem 5) -/

section TopkisTheorem

private theorem secondDiffOp_zero_left {E : Type*} [AddCommGroup E] (w : E) (Φ : E → ℝ) (z : E) :
    secondDiffOp 0 w Φ z = 0 := by rw [secondDiffOp_eq, zero_add, zero_add]; ring

private theorem secondDiffOp_zero_right {E : Type*} [AddCommGroup E] (u : E) (Φ : E → ℝ) (z : E) :
    secondDiffOp u 0 Φ z = 0 := by rw [secondDiffOp_eq, add_zero, zero_add]; ring

private theorem secondDiffOp_add_left {E : Type*} [AddCommGroup E]
    (u₁ u₂ w : E) (Φ : E → ℝ) (z : E) :
    secondDiffOp (u₁ + u₂) w Φ z = secondDiffOp u₁ w Φ (z + u₂) + secondDiffOp u₂ w Φ z := by
  rw [secondDiffOp_eq, secondDiffOp_eq, secondDiffOp_eq]
  have h1 : u₁ + u₂ + w + z = u₁ + w + (z + u₂) := by abel
  have h2 : u₁ + u₂ + z = u₁ + (z + u₂) := by abel
  have h3 : w + (z + u₂) = u₂ + w + z := by abel
  rw [h1, h2, h3, add_comm z u₂]; ring

private theorem secondDiffOp_add_right {E : Type*} [AddCommGroup E]
    (u w₁ w₂ : E) (Φ : E → ℝ) (z : E) :
    secondDiffOp u (w₁ + w₂) Φ z = secondDiffOp u w₁ Φ (z + w₂) + secondDiffOp u w₂ Φ z := by
  rw [secondDiffOp_eq, secondDiffOp_eq, secondDiffOp_eq]
  have h1 : u + (w₁ + w₂) + z = u + w₁ + (z + w₂) := by abel
  have h2 : w₁ + w₂ + z = w₁ + (z + w₂) := by abel
  have h3 : u + (z + w₂) = u + w₂ + z := by abel
  rw [h1, h2, h3, add_comm z w₂]; ring

private theorem sup_add_inf_eq {n : ℕ} (x y : Fin n → ℝ) : (x ⊔ y) + (x ⊓ y) = x + y := by
  ext k; simp only [Pi.add_apply, Pi.sup_apply, Pi.inf_apply]
  rcases le_total (x k) (y k) with h | h <;> simp [h, add_comm]

private theorem secondDiffOp_sup_inf {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    secondDiffOp (x ⊔ y - x) (x - x ⊓ y) Φ (x ⊓ y) = Φ (x ⊔ y) - Φ x - Φ y + Φ (x ⊓ y) := by
  rw [secondDiffOp_eq]
  have h1 : (x ⊔ y - x) + (x - x ⊓ y) + (x ⊓ y) = x ⊔ y := by abel
  have h2 : (x ⊔ y - x) + (x ⊓ y) = y := by
    calc (x ⊔ y - x) + (x ⊓ y) = ((x ⊔ y) + (x ⊓ y)) - x := by abel
      _ = (x + y) - x := by rw [sup_add_inf_eq x y]
      _ = y := add_sub_cancel_left x y
  rw [h1, h2, sub_add_cancel]; ring

private theorem disjoint_support_sup_inf {n : ℕ} (x y : Fin n → ℝ) (k : Fin n) :
    (x ⊔ y - x) k = 0 ∨ (x - x ⊓ y) k = 0 := by
  simp only [Pi.sub_apply, Pi.sup_apply, Pi.inf_apply]
  rcases le_total (x k) (y k) with hxy | hyx
  · right; rw [inf_eq_left.mpr hxy, sub_self]
  · left; rw [sup_eq_left.mpr hyx, sub_self]

private theorem sup_single_perturbation {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    (x + h • Pi.single i 1) ⊔ (x + k • Pi.single j 1) =
      x + h • Pi.single i 1 + k • Pi.single j 1 := by
  ext m; simp only [Pi.sup_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hmi : m = i
  · subst hmi; simp [Pi.single_eq_same, Pi.single_eq_of_ne hij, hh]
  · by_cases hmj : m = j
    · subst hmj; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), hk]
    · simp [Pi.single_eq_of_ne hmi, Pi.single_eq_of_ne hmj]

private theorem inf_single_perturbation {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    (x + h • Pi.single i 1) ⊓ (x + k • Pi.single j 1) = x := by
  ext m; simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hmi : m = i
  · subst hmi; simp [Pi.single_eq_same, Pi.single_eq_of_ne hij, hh]
  · by_cases hmj : m = j
    · subst hmj; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), hk]
    · simp [Pi.single_eq_of_ne hmi, Pi.single_eq_of_ne hmj]

private theorem differentiableAt_fderiv_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {Φ : E → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    {x : E} (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
  ((hΦ.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds hx)

private theorem iteratedFDeriv_two_apply_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {Φ : E → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    {x : E} (hx : x ∈ U) (v w : E) :
    iteratedFDeriv ℝ 2 Φ x ![v, w] = fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v := by
  have heq1 : iteratedFDeriv ℝ 1 Φ =
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘
        fderiv ℝ Φ := by
    ext y m; simp [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
  have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 Φ) x := by
    rw [heq1]
    exact (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.differentiableAt.comp x (differentiableAt_fderiv_of_contDiffOn hU hΦ hx)
  rw [hdiff1.iteratedFDeriv_succ_apply_left']
  have hfun : (fun y ↦ iteratedFDeriv ℝ 1 Φ y (Fin.tail ![v, w])) =
      fun y ↦ fderiv ℝ Φ y w := by ext y; rw [iteratedFDeriv_one_apply]; rfl
  rw [hfun]; rfl

private theorem tendsto_add_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have h1 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • v)) :=
    tendsto_const_nhds.add (tendsto_id.smul_const v)
  rw [zero_smul, add_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

private theorem tendsto_line_slope_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {y : E} (hg : DifferentiableAt ℝ g y) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (g (y + t • v) - g y)) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g y v)) := by
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h0 : y + (0 : ℝ) • v = y := by simp
  have hhas : HasDerivAt (fun s : ℝ ↦ g (y + s • v)) (fderiv ℝ g y v) 0 := by
    have hf : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • v) := by
      simpa only [h0] using hg.hasFDerivAt
    simpa [Function.comp_def] using hf.comp_hasDerivAt (0 : ℝ) hline
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
    (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt (mem_Ioi.mp ht)))
  have hslope_eq : slope (fun s : ℝ ↦ g (y + s • v)) 0 =
      fun t : ℝ ↦ t⁻¹ * (g (y + t • v) - g y) := by ext t; simp [slope, smul_eq_mul]
  rwa [hslope_eq] at hslope

private theorem rect_secondDiffOp_nonneg_of_mixed_deriv_nonneg {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hU_up : ∀ z ∈ U, ∀ w : Fin n → ℝ, (∀ k, 0 ≤ w k) → z + w ∈ U)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    (hderiv : ∀ x ∈ U, ∀ i j : Fin n, i ≠ j →
      0 ≤ iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1])
    {z : Fin n → ℝ} (hz : z ∈ U) {i j : Fin n} (hij : i ≠ j)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ secondDiffOp (α • Pi.single i 1) (β • Pi.single j 1) Φ z := by
  let ei : Fin n → ℝ := Pi.single i 1
  let ej : Fin n → ℝ := Pi.single j 1
  have hmem : ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → z + r • ei + t • ej ∈ U := by
    intro r t hr ht
    have hw : ∀ k, 0 ≤ (r • ei + t • ej) k := fun k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ei, ej]
      refine add_nonneg (mul_nonneg hr ?_) (mul_nonneg ht ?_)
      · by_cases hki : k = i <;> simp [hki]
      · by_cases hkj : k = j <;> simp [hkj]
    have heq : z + r • ei + t • ej = z + (r • ei + t • ej) := by abel
    rw [heq]; exact hU_up z hz _ hw
  have hΦ_diff : DifferentiableOn ℝ Φ U := hΦ.differentiableOn (by norm_num)
  let ψ : ℝ → ℝ := fun t ↦ Φ (z + α • ei + t • ej) - Φ (z + t • ej)
  have hψ_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt ψ (fderiv ℝ Φ (z + α • ei + t • ej) ej - fderiv ℝ Φ (z + t • ej) ej) t := by
    intro t ht
    have hd1 := hΦ_diff.differentiableAt (hU.mem_nhds (hmem α t hα ht))
    have hd2 : DifferentiableAt ℝ Φ (z + t • ej) := by
      have hz0 : z + (0 : ℝ) • ei + t • ej = z + t • ej := by simp
      exact hΦ_diff.differentiableAt (hU.mem_nhds (hz0 ▸ hmem 0 t le_rfl ht))
    have hl1 : HasDerivAt (fun s : ℝ ↦ z + α • ei + s • ej) ej t := by
      simpa using ((hasDerivAt_id t).smul_const ej).const_add (z + α • ei)
    have hl2 : HasDerivAt (fun s : ℝ ↦ z + s • ej) ej t := by
      simpa using ((hasDerivAt_id t).smul_const ej).const_add z
    exact (hd1.hasFDerivAt.comp_hasDerivAt t hl1).sub (hd2.hasFDerivAt.comp_hasDerivAt t hl2)
  have hψ_mono : MonotoneOn ψ (Icc 0 β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 β)
      (fun t ht ↦ (hψ_deriv t ht.1).differentiableAt.differentiableWithinAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := (interior_subset ht).1
    rw [(hψ_deriv t ht0).deriv]
    let η : ℝ → ℝ := fun r ↦ fderiv ℝ Φ (z + r • ei + t • ej) ej
    have hη_deriv : ∀ r : ℝ, 0 ≤ r →
        HasDerivAt η (iteratedFDeriv ℝ 2 Φ (z + r • ei + t • ej) ![ei, ej]) r := by
      intro r hr
      have hdiff_g := (differentiableAt_fderiv_of_contDiffOn hU hΦ
        (hmem r t hr ht0)).clm_apply (differentiableAt_const ej)
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • ei + t • ej) ei r := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (z + t • ej) + s • ei) ei r := by
          simpa using ((hasDerivAt_id r).smul_const ei).const_add (z + t • ej)
        convert h1 using 1; ext s; simp only [Pi.add_apply]; ring
      rw [iteratedFDeriv_two_apply_of_contDiffOn hU hΦ (hmem r t hr ht0)]
      simpa [Function.comp_def] using hdiff_g.hasFDerivAt.comp_hasDerivAt r hline
    have hη_mono : MonotoneOn η (Icc 0 α) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
        (fun r hr ↦ (hη_deriv r hr.1).differentiableAt.differentiableWithinAt.continuousWithinAt)
        (fun r hr ↦ (hη_deriv r (interior_subset hr).1).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ ?_)
      have hr0 : 0 ≤ r := (interior_subset hr).1
      rw [(hη_deriv r hr0).deriv]; exact hderiv _ (hmem r t hr0 ht0) i j hij
    have h0α := hη_mono ⟨le_rfl, hα⟩ ⟨hα, le_rfl⟩ hα
    have hη0 : η 0 = fderiv ℝ Φ (z + t • ej) ej := by simp [η]
    linarith
  have h0β := hψ_mono ⟨le_rfl, hβ⟩ ⟨hβ, le_rfl⟩ hβ
  have hψ0 : ψ 0 = Φ (z + α • ei) - Φ z := by simp [ψ]
  rw [secondDiffOp_eq]
  have h1 : α • Pi.single i 1 + β • Pi.single j 1 + z = z + α • ei + β • ej := by
    dsimp [ei, ej]; abel
  have h2 : α • Pi.single i 1 + z = z + α • ei := by dsimp [ei]; abel
  have h3 : β • Pi.single j 1 + z = z + β • ej := by dsimp [ej]; abel
  rw [h1, h2, h3]; linarith

private def prefixVec {n : ℕ} (v : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  fun k ↦ if k.val < m then v k else 0

private theorem prefixVec_zero {n : ℕ} (v : Fin n → ℝ) : prefixVec v 0 = 0 := by
  ext k; simp [prefixVec]

private theorem prefixVec_self {n : ℕ} (v : Fin n → ℝ) : prefixVec v n = v := by
  ext k; simp [prefixVec, k.isLt]

private theorem prefixVec_succ {n : ℕ} (v : Fin n → ℝ) (m : ℕ) :
    prefixVec v (m + 1) =
      prefixVec v m + if hm : m < n then v ⟨m, hm⟩ • Pi.single ⟨m, hm⟩ 1 else 0 := by
  ext k; simp only [prefixVec, Pi.add_apply]
  by_cases hkm : k.val < m
  · have hkm1 : k.val < m + 1 := by omega
    simp only [hkm1, hkm, ↓reduceIte]
    split_ifs with hm
    · have hne : k ≠ ⟨m, hm⟩ := fun h ↦ by simp [h] at hkm
      simp [Pi.single_eq_of_ne hne]
    · simp
  · by_cases hkeq : k.val = m
    · have hm : m < n := by omega
      have hk : k = ⟨m, hm⟩ := Fin.ext hkeq
      subst hk; simp [hm]
    · have hkm1 : ¬ k.val < m + 1 := by omega
      simp only [hkm1, hkm, ↓reduceIte]
      split_ifs with hm
      · have hne : k ≠ ⟨m, hm⟩ := fun h ↦ by simp [h] at hkeq
        simp [Pi.single_eq_of_ne hne]
      · simp

private theorem disjoint_secondDiffOp_nonneg_of_mixed_deriv_nonneg {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hU_up : ∀ z ∈ U, ∀ w : Fin n → ℝ, (∀ k, 0 ≤ w k) → z + w ∈ U)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    (hderiv : ∀ x ∈ U, ∀ i j : Fin n, i ≠ j →
      0 ≤ iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1])
    {z a b : Fin n → ℝ} (hz : z ∈ U)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hdisj : ∀ k, a k = 0 ∨ b k = 0) :
    0 ≤ secondDiffOp a b Φ z := by
  have hstep_single : ∀ (i j : Fin n) (w : Fin n → ℝ), (∀ k, 0 ≤ w k) →
      0 ≤ secondDiffOp (a i • Pi.single i 1) (b j • Pi.single j 1) Φ (z + w) := by
    intro i j w hw
    by_cases hij : i = j
    · subst hij
      rcases hdisj i with hai | hbi
      · rw [hai, zero_smul, secondDiffOp_zero_left]
      · rw [hbi, zero_smul, secondDiffOp_zero_right]
    · exact rect_secondDiffOp_nonneg_of_mixed_deriv_nonneg hU hU_up hΦ hderiv
        (hU_up z hz w hw) hij (ha i) (hb j)
  have hstep_left : ∀ (m : ℕ) (j : Fin n) (w : Fin n → ℝ), (∀ k, 0 ≤ w k) →
      0 ≤ secondDiffOp (prefixVec a m) (b j • Pi.single j 1) Φ (z + w) := by
    intro m; induction m with
    | zero => intro j w _; rw [prefixVec_zero, secondDiffOp_zero_left]
    | succ m ih =>
      intro j w hw; rw [prefixVec_succ, secondDiffOp_add_left]; split_ifs with hm
      · let step : Fin n → ℝ := a ⟨m, hm⟩ • Pi.single ⟨m, hm⟩ 1
        have hw' : ∀ k, 0 ≤ (w + step) k := fun k ↦ by
          simp only [step, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hkm : k = ⟨m, hm⟩
          · subst hkm; simp only [Pi.single_eq_same, mul_one]; exact add_nonneg (hw _) (ha _)
          · simp [Pi.single_eq_of_ne hkm, hw k]
        have hadd : z + w + step = z + (w + step) := by abel
        change 0 ≤ secondDiffOp (prefixVec a m) (b j • Pi.single j 1) Φ (z + w + step) +
          secondDiffOp step (b j • Pi.single j 1) Φ (z + w)
        rw [hadd]; exact add_nonneg (ih j _ hw') (hstep_single ⟨m, hm⟩ j w hw)
      · simp only [add_zero, secondDiffOp_zero_left]; exact ih j w hw
  have hstep_both : ∀ (k : ℕ) (w : Fin n → ℝ), (∀ m, 0 ≤ w m) →
      0 ≤ secondDiffOp a (prefixVec b k) Φ (z + w) := by
    intro k; induction k with
    | zero => intro w _; rw [prefixVec_zero, secondDiffOp_zero_right]
    | succ k ih =>
      intro w hw; rw [prefixVec_succ, secondDiffOp_add_right]; split_ifs with hk
      · let step : Fin n → ℝ := b ⟨k, hk⟩ • Pi.single ⟨k, hk⟩ 1
        have hw' : ∀ m, 0 ≤ (w + step) m := fun m ↦ by
          simp only [step, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hmk : m = ⟨k, hk⟩
          · subst hmk; simp only [Pi.single_eq_same, mul_one]; exact add_nonneg (hw _) (hb _)
          · simp [Pi.single_eq_of_ne hmk, hw m]
        have hadd : z + w + step = z + (w + step) := by abel
        have h1 := hstep_left n ⟨k, hk⟩ w hw
        rw [prefixVec_self] at h1
        change 0 ≤ secondDiffOp a (prefixVec b k) Φ (z + w + step) +
          secondDiffOp a step Φ (z + w)
        rw [hadd]; exact add_nonneg (ih _ hw') h1
      · simp only [add_zero, secondDiffOp_zero_right]; exact ih w hw
  simpa only [prefixVec_self, add_zero] using hstep_both n 0 (fun _ ↦ le_rfl)

/-- **Topkis' characterization theorem (Theorem 5)**: let `S ⊆ ℝ^N` be either the nonnegative
orthant `ℝ_+^N` or the whole space `ℝ^N`, and suppose `Φ : ℝ^N → ℝ` is continuous on `S` and
twice continuously differentiable on `interior S`. Then `Φ` is supermodular on `S` if and only if
all mixed second-order partial derivatives `∂²Φ / (∂x_i ∂x_j)` (`i ≠ j`) are nonnegative on
`interior S`. -/
theorem topkis_isSupermodularOn_iff {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : S = piNonnegSet n ∨ S = Set.univ)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ_cont : ContinuousOn Φ S)
    (hΦ_diff : ContDiffOn ℝ 2 Φ (interior S)) :
    IsSupermodularOn S Φ ↔
      ∀ x ∈ interior S, ∀ i j : Fin n, i ≠ j →
        0 ≤ iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] := by
  have hU_open : IsOpen (interior S) := isOpen_interior
  have hU_up : ∀ z ∈ interior S, ∀ w : Fin n → ℝ, (∀ k, 0 ≤ w k) → z + w ∈ interior S := by
    intro z hz w hw
    rcases hS with rfl | rfl
    · rw [interior_piNonnegSet, mem_piPosSet] at hz ⊢
      exact fun k ↦ add_pos_of_pos_of_nonneg (hz k) (hw k)
    · simp
  constructor
  · intro hsup x hx i j hij
    let ei : Fin n → ℝ := Pi.single i 1
    let ej : Fin n → ℝ := Pi.single j 1
    have hdiff_line : ∀ y ∈ interior S, ∀ v : Fin n → ℝ,
        Tendsto (fun t : ℝ ↦ t⁻¹ * (Φ (y + t • v) - Φ y)) (𝓝[>] (0 : ℝ))
          (𝓝 (fderiv ℝ Φ y v)) := fun y hy v ↦
      tendsto_line_slope_right
        ((hΦ_diff.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hy)) v
    have hstep1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ fderiv ℝ Φ (x + h • ei) ej - fderiv ℝ Φ x ej := by
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_add_smul_right x ei).eventually (hU_open.mem_nhds hx)] with h hh hxh
      have hh0 : 0 < h := mem_Ioi.mp hh
      refine ge_of_tendsto ((hdiff_line (x + h • ei) hxh ej).sub (hdiff_line x hx ej)) ?_
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_add_smul_right x ej).eventually (hU_open.mem_nhds hx)] with k hk hxk
      have hk0 : 0 < k := mem_Ioi.mp hk
      have hmod := hsup (interior_subset hxh) (interior_subset hxk)
      rw [sup_single_perturbation hij hh0.le hk0.le,
        inf_single_perturbation hij hh0.le hk0.le] at hmod
      have hmul := mul_nonneg (inv_nonneg.mpr hk0.le) (by linarith :
        0 ≤ (Φ (x + h • ei + k • ej) - Φ (x + h • ei)) - (Φ (x + k • ej) - Φ x))
      linarith
    have hdiff_g := (differentiableAt_fderiv_of_contDiffOn hU_open hΦ_diff hx).clm_apply
      (differentiableAt_const ej)
    rw [iteratedFDeriv_two_apply_of_contDiffOn hU_open hΦ_diff hx]
    refine ge_of_tendsto (tendsto_line_slope_right hdiff_g ei) ?_
    filter_upwards [self_mem_nhdsWithin, hstep1] with h hh hdiff_nonneg
    exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp hh).le) hdiff_nonneg
  · intro hderiv x y hx hy
    have hS_conv : Convex ℝ S := by
      rcases hS with rfl | rfl
      · exact (piNonnegCone n).convex
      · exact convex_univ
    have hx₀ : (fun _ : Fin n ↦ (1 : ℝ)) ∈ interior S := by
      rcases hS with rfl | rfl
      · rw [interior_piNonnegSet, mem_piPosSet]; exact fun _ ↦ zero_lt_one
      · simp
    let x₀ : Fin n → ℝ := fun _ ↦ 1
    let z := x ⊓ y; let a := x ⊔ y - x; let b := x - x ⊓ y
    have hz_mem : z ∈ S := by
      rcases hS with rfl | rfl
      · exact fun k ↦ le_min (hx k) (hy k)
      · trivial
    have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ sub_nonneg.mpr (le_sup_left : x k ≤ (x ⊔ y) k)
    have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦ sub_nonneg.mpr (inf_le_left : (x ⊓ y) k ≤ x k)
    let zt : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • x₀ + t • z
    have hzt_mem : ∀ t ∈ Icc (0 : ℝ) 1, zt t ∈ S := fun t ht ↦
      hS_conv (interior_subset hx₀) hz_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hzt_int : ∀ t ∈ Ico (0 : ℝ) 1, zt t ∈ interior S := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa [zt] using hx₀
      · exact hS_conv.openSegment_interior_self_subset_interior hx₀ hz_mem
          ⟨1 - t, t, sub_pos.mpr ht.2, ht_pos, sub_add_cancel 1 t, rfl⟩
    have hS_up : ∀ u ∈ S, ∀ w : Fin n → ℝ, (∀ k, 0 ≤ w k) → u + w ∈ S := by
      rcases hS with rfl | rfl
      · exact fun u hu w hw k ↦ add_nonneg (hu k) (hw k)
      · intro _ _ _ _; trivial
    have hzt_tendsto : Tendsto zt (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      have h1 : Tendsto zt (𝓝 (1 : ℝ)) (𝓝 (zt 1)) :=
        ((tendsto_const_nhds.sub tendsto_id).smul_const x₀).add (tendsto_id.smul_const z)
      have hz1 : zt 1 = z := by simp [zt]
      rw [hz1] at h1; exact h1.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ secondDiffOp a b Φ (zt t))
        (𝓝[<] (1 : ℝ)) (𝓝 (secondDiffOp a b Φ z)) := by
      simp only [secondDiffOp_eq]
      have h_add : ∀ w : Fin n → ℝ, (∀ k, 0 ≤ w k) →
          Tendsto (fun t : ℝ ↦ Φ (w + zt t)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (w + z))) := by
        intro w hw
        have h_comm : (fun t : ℝ ↦ Φ (w + zt t)) = fun t : ℝ ↦ Φ (zt t + w) := by
          ext t; rw [add_comm]
        rw [h_comm, add_comm w z]
        refine (hΦ_cont.continuousWithinAt (hS_up z hz_mem w hw)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hzt_tendsto.add (tendsto_const_nhds (x := w)), ?_⟩)
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact hS_up (zt t) (hzt_mem t (Ioo_subset_Icc_self ht)) w hw
      have h_z : Tendsto (fun t : ℝ ↦ Φ (zt t)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ z)) := by
        simpa using h_add 0 (fun _ ↦ le_rfl)
      exact (((h_add (a + b) (fun k ↦ add_nonneg (ha_nonneg k) (hb_nonneg k))).sub
        (h_add a ha_nonneg)).sub (h_add b hb_nonneg)).add h_z
    have hsec : 0 ≤ secondDiffOp a b Φ z := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact disjoint_secondDiffOp_nonneg_of_mixed_deriv_nonneg hU_open hU_up hΦ_diff hderiv
        (hzt_int t (Ioo_subset_Ico_self ht)) ha_nonneg hb_nonneg (disjoint_support_sup_inf x y)
    linarith [secondDiffOp_sup_inf Φ x y]

/-- **Dual Topkis characterization (Theorem 5, submodular case)**: under the hypotheses of
`topkis_isSupermodularOn_iff`, `Φ` is submodular on `S` if and only if all mixed second-order
partial derivatives `∂²Φ / (∂x_i ∂x_j)` (`i ≠ j`) are nonpositive on `interior S`. -/
theorem topkis_isSubmodularOn_iff {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : S = piNonnegSet n ∨ S = Set.univ)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ_cont : ContinuousOn Φ S)
    (hΦ_diff : ContDiffOn ℝ 2 Φ (interior S)) :
    IsSubmodularOn S Φ ↔
      ∀ x ∈ interior S, ∀ i j : Fin n, i ≠ j →
        iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] ≤ 0 := by
  rw [isSubmodularOn_iff_neg, topkis_isSupermodularOn_iff hS hΦ_cont.neg hΦ_diff.neg]
  refine forall₂_congr fun x _ ↦ forall₃_congr fun i j _ ↦ ?_
  simp only [iteratedFDeriv_neg, Pi.neg_apply, neg_apply, Left.nonneg_neg_iff]

/-- Topkis' characterization theorem on `ℝ_+^N` (supermodular case). -/
theorem topkis_piNonnegSet_isSupermodularOn_iff {n : ℕ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ_cont : ContinuousOn Φ (piNonnegSet n)) (hΦ_diff : ContDiffOn ℝ 2 Φ (piPosSet n)) :
    IsSupermodularOn (piNonnegSet n) Φ ↔
      ∀ x ∈ piPosSet n, ∀ i j : Fin n, i ≠ j →
        0 ≤ iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] := by
  have h := topkis_isSupermodularOn_iff (Or.inl rfl) hΦ_cont (by rwa [interior_piNonnegSet])
  rwa [interior_piNonnegSet] at h

/-- Topkis' characterization theorem on `ℝ_+^N` (submodular case). -/
theorem topkis_piNonnegSet_isSubmodularOn_iff {n : ℕ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ_cont : ContinuousOn Φ (piNonnegSet n)) (hΦ_diff : ContDiffOn ℝ 2 Φ (piPosSet n)) :
    IsSubmodularOn (piNonnegSet n) Φ ↔
      ∀ x ∈ piPosSet n, ∀ i j : Fin n, i ≠ j →
        iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] ≤ 0 := by
  have h := topkis_isSubmodularOn_iff (Or.inl rfl) hΦ_cont (by rwa [interior_piNonnegSet])
  rwa [interior_piNonnegSet] at h

/-- Topkis' characterization theorem on `ℝ^N` (supermodular case). -/
theorem topkis_univ_isSupermodularOn_iff {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} (hΦ_diff : ContDiff ℝ 2 Φ) :
    IsSupermodularOn Set.univ Φ ↔
      ∀ (x : Fin n → ℝ) (i j : Fin n), i ≠ j →
        0 ≤ iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] := by
  have h := topkis_isSupermodularOn_iff (Or.inr rfl) hΦ_diff.continuous.continuousOn
    (by rw [interior_univ]; exact hΦ_diff.contDiffOn)
  simpa only [interior_univ, mem_univ, forall_true_left] using h

/-- Topkis' characterization theorem on `ℝ^N` (submodular case). -/
theorem topkis_univ_isSubmodularOn_iff {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} (hΦ_diff : ContDiff ℝ 2 Φ) :
    IsSubmodularOn Set.univ Φ ↔
      ∀ (x : Fin n → ℝ) (i j : Fin n), i ≠ j →
        iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] ≤ 0 := by
  have h := topkis_isSubmodularOn_iff (Or.inr rfl) hΦ_diff.continuous.continuousOn
    (by rw [interior_univ]; exact hΦ_diff.contDiffOn)
  simpa only [interior_univ, mem_univ, forall_true_left] using h

end TopkisTheorem

/-! ### 2b. Submodularity of Pairwise Difference Sums and Jensen Gaps -/

section SubmodularityExamples

/-- Pairwise difference sum `Φ(y) = ∑_{i < j} f_{i,j}(y_i - y_j)` with each `f_{i,j} ∈ C^2(ℝ)`
convex is submodular on `ℝ^N`. -/
theorem pairDiffSum_isSubmodularOn_univ {n : ℕ} (f : Fin n → Fin n → ℝ → ℝ)
    (hfC2 : ∀ i j, ContDiff ℝ 2 (f i j))
    (hfConv : ∀ i j, ConvexOn ℝ Set.univ (f i j)) :
    IsSubmodularOn Set.univ
      (fun y : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j (y i - y j)) := by
  have hC2 : ContDiff ℝ 2
      (fun y : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j (y i - y j)) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hfC2 i j).comp ((contDiff_pi.mp contDiff_id i).sub (contDiff_pi.mp contDiff_id j))
  exact (topkis_univ_isSubmodularOn_iff hC2).mpr fun x _ _ hab ↦
    pairDiffSum_offDiag_iteratedFDeriv_nonpos f hfC2 hfConv x hab

/-- Pairwise difference sum `Φ(y) = ∑_{i < j} f_{i,j}(y_i - y_j)` with each `f_{i,j} ∈ C^2(ℝ)`
convex is submodular on `ℝ_+^N`. -/
theorem pairDiffSum_isSubmodularOn_piNonneg {n : ℕ} (f : Fin n → Fin n → ℝ → ℝ)
    (hfC2 : ∀ i j, ContDiff ℝ 2 (f i j))
    (hfConv : ∀ i j, ConvexOn ℝ Set.univ (f i j)) :
    IsSubmodularOn (piNonnegSet n)
      (fun y : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j (y i - y j)) :=
  (pairDiffSum_isSubmodularOn_univ f hfC2 hfConv).mono (subset_univ _)

/-- The Jensen gap `Ψ(y) = f(∑_i w_i y_i) - ∑_i w_i f(y_i)` with `f ∈ C^2(ℝ)` concave and
nonnegative weights `w_i ≥ 0` is submodular on `ℝ^N`. -/
theorem jensenGap_isSubmodularOn_univ {n : ℕ} {f : ℝ → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfConc : ConcaveOn ℝ Set.univ f) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsSubmodularOn Set.univ
      (fun y : Fin n → ℝ ↦ f (∑ i : Fin n, w i * y i) - ∑ i : Fin n, w i * f (y i)) := by
  have hC2 : ContDiff ℝ 2
      (fun y : Fin n → ℝ ↦ f (∑ i : Fin n, w i * y i) - ∑ i : Fin n, w i * f (y i)) :=
    (hfC2.comp (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_pi.mp contDiff_id i))).sub
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (hfC2.comp (contDiff_pi.mp contDiff_id i)))
  exact (topkis_univ_isSubmodularOn_iff hC2).mpr fun x _ _ hab ↦
    jensenGap_offDiag_iteratedFDeriv_nonpos hfC2 hfConc hw x hab

/-- The Jensen gap `Ψ(y) = f(∑_i w_i y_i) - ∑_i w_i f(y_i)` with `f ∈ C^2(ℝ)` concave and
nonnegative weights `w_i ≥ 0` is submodular on `ℝ_+^N`. -/
theorem jensenGap_isSubmodularOn_piNonneg {n : ℕ} {f : ℝ → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfConc : ConcaveOn ℝ Set.univ f) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsSubmodularOn (piNonnegSet n)
      (fun y : Fin n → ℝ ↦ f (∑ i : Fin n, w i * y i) - ∑ i : Fin n, w i * f (y i)) :=
  (jensenGap_isSubmodularOn_univ hfC2 hfConc hw).mono (subset_univ _)

end SubmodularityExamples

/-! ### 3. Corollary 5: Strong Subadditivity and Submodularity -/

section CorollaryFive

/-- **Corollary 5 (`\label{cor_str_submod}`, on `ℝ_+^N`, subadditive)**: every strongly
subadditive function on `ℝ_+^N` (in particular, in `C(ℝ_+^N) ∩ C^2(ℝ_{++}^N)`) is submodular on
`ℝ_+^N`. -/
theorem isSubmodularOn_piNonnegSet_of_isStronglySubadditiveOn {n : ℕ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : IsStronglySubadditiveOn (piNonnegCone n) Φ) :
    IsSubmodularOn (piNonnegSet n) Φ := by
  intro x y hx hy
  have ha : x ⊔ y - x ∈ piNonnegCone n := fun k ↦ sub_nonneg.mpr (le_sup_left : x k ≤ (x ⊔ y) k)
  have hb : x - x ⊓ y ∈ piNonnegCone n := fun k ↦ sub_nonneg.mpr (inf_le_left : (x ⊓ y) k ≤ x k)
  have hz : x ⊓ y ∈ piNonnegCone n := fun k ↦ le_min (hx k) (hy k)
  have h2 := ((isStronglySubadditiveOn_iff_secondDiffOp_nonpos
    (piNonnegCone n) Φ).mp hΦ).2 ha hb hz
  rw [secondDiffOp_sup_inf] at h2; linarith

/-- **Corollary 5 (`\label{cor_str_submod}`, on `ℝ_+^N`, superadditive)**: every strongly
superadditive function on `ℝ_+^N` (in particular, in `C(ℝ_+^N) ∩ C^2(ℝ_{++}^N)`) is supermodular
on `ℝ_+^N`. -/
theorem isSupermodularOn_piNonnegSet_of_isStronglySuperadditiveOn {n : ℕ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : IsStronglySuperadditiveOn (piNonnegCone n) Φ) :
    IsSupermodularOn (piNonnegSet n) Φ := by
  rw [isSupermodularOn_iff_neg]
  exact isSubmodularOn_piNonnegSet_of_isStronglySubadditiveOn
    ((isStronglySuperadditiveOn_iff_neg (piNonnegCone n) Φ).mp hΦ)

/-- **Corollary 5 (`\label{cor_str_submod}`, on `ℝ^N`, subadditive)**: every strongly subadditive
function on `ℝ^N` (in particular, in `C^2(ℝ^N)`) is submodular on `ℝ^N`. -/
theorem isSubmodularOn_univ_of_isStronglySubadditiveOn {n : ℕ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : IsStronglySubadditiveOn (⊤ : ConvexCone ℝ (Fin n → ℝ)) Φ) :
    IsSubmodularOn Set.univ Φ := by
  intro x y _ _
  have h2 := (isStronglySubadditiveOn_iff_secondDiffOp_nonpos
    (⊤ : ConvexCone ℝ (Fin n → ℝ)) Φ).mp hΦ
  have h3 := h2.2 (x := x ⊔ y - x) (y := x - x ⊓ y) (z := x ⊓ y)
    (Submodule.mem_top (R := ℝ)) (Submodule.mem_top (R := ℝ)) (Submodule.mem_top (R := ℝ))
  rw [secondDiffOp_sup_inf] at h3; linarith

/-- **Corollary 5 (`\label{cor_str_submod}`, on `ℝ^N`, superadditive)**: every strongly
superadditive function on `ℝ^N` (in particular, in `C^2(ℝ^N)`) is supermodular on `ℝ^N`. -/
theorem isSupermodularOn_univ_of_isStronglySuperadditiveOn {n : ℕ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : IsStronglySuperadditiveOn (⊤ : ConvexCone ℝ (Fin n → ℝ)) Φ) :
    IsSupermodularOn Set.univ Φ := by
  rw [isSupermodularOn_iff_neg]
  exact isSubmodularOn_univ_of_isStronglySubadditiveOn
    ((isStronglySuperadditiveOn_iff_neg (⊤ : ConvexCone ℝ (Fin n → ℝ)) Φ).mp hΦ)

end CorollaryFive

/-! ### 4. The Log-Sum-Exp Function (`lse`): Submodularity vs. Strong Subadditivity -/

section LogSumExp

/-- The log-sum-exp function `LSE(x) = log ((1 / N) * ∑_{k=1}^N exp(x_k))` on `ℝ^N`. -/
noncomputable def lse (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.log ((1 / (n : ℝ)) * ∑ k : Fin n, Real.exp (x k))

/-- `LSE(0) = 0` whenever `N > 0`. -/
@[simp]
theorem lse_zero {n : ℕ} (hn : 0 < n) : lse n 0 = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp [lse, inv_mul_cancel₀ hn_pos.ne']

private theorem sum_exp_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    0 < ∑ k : Fin n, Real.exp (x k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun k _ ↦ Real.exp_pos (x k)) Finset.univ_nonempty

private theorem avg_exp_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    0 < (1 / (n : ℝ)) * ∑ k : Fin n, Real.exp (x k) :=
  mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn)) (sum_exp_pos hn x)

/-- `lse n` is smooth (`C^∞`) on `ℝ^N` for `N > 0`. -/
theorem lse_contDiff {n : ℕ} (hn : 0 < n) : ContDiff ℝ ⊤ (lse n) := by
  have hsum : ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, Real.exp (x k)) :=
    contDiff_const.mul (ContDiff.sum fun (k : Fin n) _ ↦
      Real.contDiff_exp.comp (contDiff_pi.mp contDiff_id k))
  exact hsum.log fun x ↦ (avg_exp_pos hn x).ne'

private theorem hasFDerivAt_exp_coord {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ Real.exp (y k))
      ((Real.exp (x k)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)) x := by
  have hproj : HasFDerivAt (fun y : Fin n → ℝ ↦ y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) x :=
    ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (x k)).comp_hasFDerivAt x hproj

private theorem hasFDerivAt_sum_exp {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ k : Fin n, Real.exp (y k))
      (∑ k : Fin n, (Real.exp (x k)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)) x := by
  have h := HasFDerivAt.sum (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ)
    fun (k : Fin n) (_ : k ∈ Finset.univ) ↦ hasFDerivAt_exp_coord x k
  convert h using 1; ext y; simp [Finset.sum_apply]

/-- First Fréchet derivative of `lse n`:
`d(LSE)(x)(v) = (∑_k exp(x_k) v_k) / (∑_k exp(x_k))`. -/
theorem fderiv_lse_apply {n : ℕ} (hn : 0 < n) (x v : Fin n → ℝ) :
    fderiv ℝ (lse n) x v = (∑ k : Fin n, Real.exp (x k) * v k) / ∑ k : Fin n, Real.exp (x k) := by
  let g : (Fin n → ℝ) → ℝ := fun y ↦ (1 / (n : ℝ)) * ∑ k : Fin n, Real.exp (y k)
  have hlog : HasFDerivAt (lse n) ((g x)⁻¹ • _) x :=
    ((hasFDerivAt_sum_exp x).const_smul (1 / (n : ℝ))).log (avg_exp_pos hn x).ne'
  rw [hlog.fderiv]
  simp only [g, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [(Nat.cast_pos.mpr hn).ne', (sum_exp_pos hn x).ne']

/-- Mixed second-order partial derivatives of `lse n` (`i ≠ j`):
`∂²(LSE) / (∂x_i ∂x_j) (x) = - exp(x_i) exp(x_j) / (∑_k exp(x_k))^2`. -/
theorem iteratedFDeriv_two_lse_single {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    iteratedFDeriv ℝ 2 (lse n) x ![Pi.single i 1, Pi.single j 1] =
      -(Real.exp (x i) * Real.exp (x j)) / (∑ k : Fin n, Real.exp (x k)) ^ 2 := by
  have hcont : ContDiffOn ℝ 2 (lse n) Set.univ := ((lse_contDiff hn).of_le le_top).contDiffOn
  rw [iteratedFDeriv_two_apply_of_contDiffOn isOpen_univ hcont (mem_univ x)]
  have hfderiv_ej : (fun y ↦ fderiv ℝ (lse n) y (Pi.single j 1)) =
      fun y ↦ Real.exp (y j) * (∑ k : Fin n, Real.exp (y k))⁻¹ := by
    ext y; rw [fderiv_lse_apply hn y (Pi.single j 1), ← div_eq_mul_inv]; congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hfderiv_ej]
  have hS_pos : 0 < ∑ k : Fin n, Real.exp (x k) := sum_exp_pos hn x
  have hinv_fderiv : HasFDerivAt (fun y : Fin n → ℝ ↦ (∑ k : Fin n, Real.exp (y k))⁻¹)
      ((-((∑ k : Fin n, Real.exp (x k)) ^ 2)⁻¹) •
        ∑ k : Fin n, (Real.exp (x k)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_inv hS_pos.ne').comp_hasFDerivAt x (hasFDerivAt_sum_exp x)
  have hprod : HasFDerivAt
      (fun y : Fin n → ℝ ↦ Real.exp (y j) * (∑ k : Fin n, Real.exp (y k))⁻¹) _ x :=
    (hasFDerivAt_exp_coord x j).mul hinv_fderiv
  rw [hprod.fderiv]
  have hji_zero : Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) (Ne.symm hij) (1 : ℝ)
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    hji_zero, mul_zero, add_zero]
  have hsum_ei :
      (∑ k : Fin n, Real.exp (x k) * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) k) =
        Real.exp (x i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum_ei]; ring

/-- `lse n` is submodular on `ℝ^N` for every `N > 0`. -/
theorem lse_isSubmodularOn_univ {n : ℕ} (hn : 0 < n) : IsSubmodularOn Set.univ (lse n) := by
  rw [topkis_univ_isSubmodularOn_iff ((lse_contDiff hn).of_le le_top)]
  intro x i j hij; rw [iteratedFDeriv_two_lse_single hn x hij]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (sq_nonneg _)

/-- `lse n` is submodular on `ℝ_+^N` for every `N > 0`. -/
theorem lse_isSubmodularOn_piNonneg {n : ℕ} (hn : 0 < n) : IsSubmodularOn (piNonnegSet n) (lse n) :=
  (lse_isSubmodularOn_univ hn).mono (subset_univ _)

/-- Explicit `2`-variable counterexample showing `lse 2` has strictly positive second-order
forward difference at `x = (1, 0)`, `y = (1, 0)`, `z = (0, 0)` (all in `ℝ_+^2`):
`Δ_x Δ_y LSE(z) = log ((2 (e^2 + 1)) / (e + 1)^2) > 0` because `(e - 1)^2 > 0`. -/
theorem lse_two_secondDiffOp_pos :
    0 < secondDiffOp (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) (lse 2) (![0, 0] : Fin 2 → ℝ) := by
  rw [secondDiffOp_eq]
  have hxyz : (![1, 0] : Fin 2 → ℝ) + ![1, 0] + ![0, 0] = ![2, 0] := by
    ext i; fin_cases i <;> norm_num
  have hxz : (![1, 0] : Fin 2 → ℝ) + ![0, 0] = ![1, 0] := by
    ext i; fin_cases i <;> norm_num
  rw [hxyz, hxz]
  simp only [lse, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
  norm_num only [Real.log_one, sub_zero, add_zero]
  have hc : 0 < (1 / 2 : ℝ) * (Real.exp 1 + 1) := by positivity
  have hsub : Real.log ((1 / 2 : ℝ) * (Real.exp 2 + 1)) -
      Real.log ((1 / 2 : ℝ) * (Real.exp 1 + 1)) -
      Real.log ((1 / 2 : ℝ) * (Real.exp 1 + 1)) =
      Real.log ((1 / 2 : ℝ) * (Real.exp 2 + 1)) -
      Real.log (((1 / 2 : ℝ) * (Real.exp 1 + 1)) * ((1 / 2 : ℝ) * (Real.exp 1 + 1))) := by
    rw [Real.log_mul hc.ne' hc.ne']; ring
  rw [hsub, sub_pos]
  refine Real.log_lt_log (mul_pos hc hc) ?_
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hexp2]
  nlinarith [sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))]

/-- For the triple `x = (1, 0)`, `y = (0, 1)`, `z = (1, 1)` on `ℝ^2`, `x + y + z = (2, 2)`,
`x + z = (2, 1)`, and `y + z = (1, 2)`, so the second-order forward difference of `lse 2` is
strictly negative (`log (4 e / (e + 1)^2) < 0`). -/
theorem lse_two_paper_triple_secondDiffOp_neg :
    secondDiffOp (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) (lse 2) (![1, 1] : Fin 2 → ℝ) < 0 := by
  rw [secondDiffOp_eq]
  have hxyz : (![1, 0] : Fin 2 → ℝ) + ![0, 1] + ![1, 1] = ![2, 2] := by
    ext i; fin_cases i <;> norm_num
  have hxz : (![1, 0] : Fin 2 → ℝ) + ![1, 1] = ![2, 1] := by
    ext i; fin_cases i <;> norm_num
  have hyz : (![0, 1] : Fin 2 → ℝ) + ![1, 1] = ![1, 2] := by
    ext i; fin_cases i <;> norm_num
  rw [hxyz, hxz, hyz]
  simp only [lse, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num only
  have h2 : (1 / 2 : ℝ) * (Real.exp 2 + Real.exp 2) = Real.exp 2 := by ring
  have h1 : (1 / 2 : ℝ) * (Real.exp 1 + Real.exp 1) = Real.exp 1 := by ring
  have hcomm : Real.exp 1 + Real.exp 2 = Real.exp 2 + Real.exp 1 := add_comm _ _
  rw [h2, h1, hcomm]
  have hc : 0 < (1 / 2 : ℝ) * (Real.exp 2 + Real.exp 1) := by positivity
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hsub : Real.log (Real.exp 2) - Real.log ((1 / 2 : ℝ) * (Real.exp 2 + Real.exp 1)) -
      Real.log ((1 / 2 : ℝ) * (Real.exp 2 + Real.exp 1)) + Real.log (Real.exp 1) =
      Real.log (Real.exp 2 * Real.exp 1) -
      Real.log (((1 / 2 : ℝ) * (Real.exp 2 + Real.exp 1)) *
        ((1 / 2 : ℝ) * (Real.exp 2 + Real.exp 1))) := by
    rw [Real.log_mul he2.ne' he1.ne', Real.log_mul hc.ne' hc.ne']; ring
  rw [hsub, sub_neg]
  refine Real.log_lt_log (mul_pos he2 he1) ?_
  nlinarith [sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr one_lt_two))]

/-- `lse 2` is not strongly subadditive on `ℝ_+^2`. -/
theorem not_lse_isStronglySubadditiveOn_piNonneg :
    ¬ IsStronglySubadditiveOn (piNonnegCone 2) (lse 2) := by
  intro h
  have hx : (![1, 0] : Fin 2 → ℝ) ∈ piNonnegCone 2 := by intro i; fin_cases i <;> norm_num
  have hz : (![0, 0] : Fin 2 → ℝ) ∈ piNonnegCone 2 := by intro i; fin_cases i <;> norm_num
  have h2 := ((isStronglySubadditiveOn_iff_secondDiffOp_nonpos
    (piNonnegCone 2) (lse 2)).mp h).2 hx hx hz
  linarith [lse_two_secondDiffOp_pos]

/-- `lse 2` is not strongly subadditive on `ℝ^2`. -/
theorem not_lse_isStronglySubadditiveOn_univ :
    ¬ IsStronglySubadditiveOn (⊤ : ConvexCone ℝ (Fin 2 → ℝ)) (lse 2) := by
  intro h
  have h2 := (isStronglySubadditiveOn_iff_secondDiffOp_nonpos
    (⊤ : ConvexCone ℝ (Fin 2 → ℝ)) (lse 2)).mp h
  have h3 := h2.2 (x := ![1, 0]) (y := ![1, 0]) (z := ![0, 0])
    (Submodule.mem_top (R := ℝ)) (Submodule.mem_top (R := ℝ)) (Submodule.mem_top (R := ℝ))
  linarith [lse_two_secondDiffOp_pos]

end LogSumExp

/-! ### 5. Comonotonicity, Chebyshev's Inequality, and Comonotonic Strong Superadditivity -/

section Comonotonicity

/-- Two real-valued families `u, v : ι → ℝ` are **comonotonic** if
`(u i - u j) * (v i - v j) ≥ 0` for all indices `i, j : ι`. -/
def AreComonotonic {ι : Type*} (u v : ι → ℝ) : Prop :=
  ∀ i j : ι, 0 ≤ (u i - u j) * (v i - v j)

/-- Definitional expansion of `AreComonotonic`. -/
theorem areComonotonic_def {ι : Type*} (u v : ι → ℝ) :
    AreComonotonic u v ↔ ∀ i j : ι, 0 ≤ (u i - u j) * (v i - v j) := Iff.rfl

/-- Comonotonicity is symmetric. -/
theorem AreComonotonic.symm {ι : Type*} {u v : ι → ℝ} (h : AreComonotonic u v) :
    AreComonotonic v u := fun i j ↦ by rw [mul_comm]; exact h i j

/-- Post-composition with monotone functions preserves comonotonicity. -/
theorem AreComonotonic.comp_monotone {ι : Type*} {u v : ι → ℝ} (h : AreComonotonic u v)
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    AreComonotonic (f ∘ u) (g ∘ v) := by
  intro i j; simp only [Function.comp_apply]
  rcases le_total (u i) (u j) with hu | hu
  · rcases eq_or_lt_of_le hu with heq | hlt
    · simp [heq]
    · have hv : v i ≤ v j := by
        by_contra hlt_v; push Not at hlt_v
        linarith [h i j, mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hlt_v)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hu)) (sub_nonpos.mpr (hg hv))
  · rcases eq_or_lt_of_le hu with heq | hlt
    · simp [heq]
    · have hv : v j ≤ v i := by
        by_contra hlt_v; push Not at hlt_v
        linarith [h i j, mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hlt_v)]
      exact mul_nonneg (sub_nonneg.mpr (hf hu)) (sub_nonneg.mpr (hg hv))

/-- Two monotone functions on a linearly ordered index type are comonotonic. -/
theorem monotone_areComonotonic {ι : Type*} [LinearOrder ι] {u v : ι → ℝ}
    (hu : Monotone u) (hv : Monotone v) : AreComonotonic u v := by
  intro i j; rcases le_total i j with hij | hji
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu hij)) (sub_nonpos.mpr (hv hij))
  · exact mul_nonneg (sub_nonneg.mpr (hu hji)) (sub_nonneg.mpr (hv hji))

/-- Two antitone functions on a linearly ordered index type are comonotonic. -/
theorem antitone_areComonotonic {ι : Type*} [LinearOrder ι] {u v : ι → ℝ}
    (hu : Antitone u) (hv : Antitone v) : AreComonotonic u v := by
  intro i j; rcases le_total i j with hij | hji
  · exact mul_nonneg (sub_nonneg.mpr (hu hij)) (sub_nonneg.mpr (hv hij))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu hji)) (sub_nonpos.mpr (hv hji))

/-- **Chebyshev's algebraic sum inequality**: for comonotonic vectors `u, v : ι → ℝ` and
nonnegative weights `p : ι → ℝ` summing to `1`,
`(∑ i, u i * p i) * (∑ i, v i * p i) ≤ ∑ i, u i * v i * p i`. -/
theorem chebyshev_sum_ineq {ι : Type*} [Fintype ι] {u v p : ι → ℝ}
    (huv : AreComonotonic u v) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1) :
    (∑ i : ι, u i * p i) * (∑ i : ι, v i * p i) ≤ ∑ i : ι, u i * v i * p i := by
  have hdouble_nonneg :
      0 ≤ ∑ i : ι, ∑ j : ι, p i * p j * ((u i - u j) * (v i - v j)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hp_nonneg i) (hp_nonneg j)) (huv i j)
  have hdouble_eq :
      (∑ i : ι, ∑ j : ι, p i * p j * ((u i - u j) * (v i - v j))) =
        2 * ((∑ i : ι, u i * v i * p i) - (∑ i : ι, u i * p i) * (∑ i : ι, v i * p i)) := by
    have hterm : ∀ i j : ι,
        p i * p j * ((u i - u j) * (v i - v j)) =
          (u i * v i * p i) * p j - (u i * p i) * (v j * p j) -
            (v i * p i) * (u j * p j) + p i * (u j * v j * p j) := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp_sum]; ring
  linarith

private theorem sum_mul_div_eq {n : ℕ} (a b : Fin n → ℝ) (Z : ℝ) :
    (∑ k : Fin n, a k * (b k / Z)) = (∑ k : Fin n, a k * b k) / Z := by
  simp only [div_eq_mul_inv]
  have hmul : (∑ k : Fin n, a k * (b k * Z⁻¹)) = ∑ k : Fin n, (a k * b k) * Z⁻¹ :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmul, ← Finset.sum_mul]

/-- **Remark 4 (`\label{rem_com_str_superad}`, difference-operator form)**: for every `N > 0`
and all `x, y, z ∈ ℝ^N` with `x` and `y` comonotonic, `Δ_x Δ_y LSE(z) ≥ 0`. -/
theorem lse_comonotonic_secondDiffOp_nonneg {n : ℕ} (hn : 0 < n)
    {x y z : Fin n → ℝ} (hxy : AreComonotonic x y) :
    0 ≤ secondDiffOp x y (lse n) z := by
  let Z : ℝ := ∑ k : Fin n, Real.exp (z k)
  have hZ_pos : 0 < Z := sum_exp_pos hn z
  let u : Fin n → ℝ := fun k ↦ Real.exp (x k)
  let v : Fin n → ℝ := fun k ↦ Real.exp (y k)
  let p : Fin n → ℝ := fun k ↦ Real.exp (z k) / Z
  have hp_sum : ∑ k : Fin n, p k = 1 := by
    simp only [p, div_eq_mul_inv]; rw [← Finset.sum_mul]; exact mul_inv_cancel₀ hZ_pos.ne'
  have huv : AreComonotonic u v := hxy.comp_monotone Real.exp_monotone Real.exp_monotone
  have hp_nonneg : ∀ k : Fin n, 0 ≤ p k := fun k ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hcheb : (∑ k : Fin n, u k * p k) * (∑ k : Fin n, v k * p k) ≤
      ∑ k : Fin n, u k * v k * p k := chebyshev_sum_ineq huv hp_nonneg hp_sum
  have hu_sum : (∑ k : Fin n, u k * p k) = (∑ k : Fin n, Real.exp (x k + z k)) / Z := by
    rw [sum_mul_div_eq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (Real.exp_add (x k) (z k)).symm
  have hv_sum : (∑ k : Fin n, v k * p k) = (∑ k : Fin n, Real.exp (y k + z k)) / Z := by
    rw [sum_mul_div_eq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (Real.exp_add (y k) (z k)).symm
  have huv_sum : (∑ k : Fin n, u k * v k * p k) =
      (∑ k : Fin n, Real.exp (x k + y k + z k)) / Z := by
    rw [sum_mul_div_eq]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u, v, Real.exp_add]
  rw [hu_sum, hv_sum, huv_sum, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ_pos hZ_pos) hZ_pos]
    at hcheb
  have hprod :
      (∑ k : Fin n, Real.exp (x k + z k)) * (∑ k : Fin n, Real.exp (y k + z k)) ≤
        (∑ k : Fin n, Real.exp (x k + y k + z k)) * Z := by nlinarith
  let c : ℝ := 1 / (n : ℝ)
  have hc_pos : 0 < c := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hprod_avg :
      (c * ∑ k : Fin n, Real.exp (x k + z k)) * (c * ∑ k : Fin n, Real.exp (y k + z k)) ≤
        (c * ∑ k : Fin n, Real.exp (x k + y k + z k)) * (c * Z) := by
    calc (c * ∑ k : Fin n, Real.exp (x k + z k)) * (c * ∑ k : Fin n, Real.exp (y k + z k))
        = (c * c) * ((∑ k : Fin n, Real.exp (x k + z k)) *
            (∑ k : Fin n, Real.exp (y k + z k))) := by ring
      _ ≤ (c * c) * ((∑ k : Fin n, Real.exp (x k + y k + z k)) * Z) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg hc_pos.le hc_pos.le)
      _ = (c * ∑ k : Fin n, Real.exp (x k + y k + z k)) * (c * Z) := by ring
  have hxyz_pos : 0 < c * ∑ k : Fin n, Real.exp (x k + y k + z k) := by
    simpa only [Pi.add_apply] using avg_exp_pos hn (x + y + z)
  have hlog := Real.log_le_log (mul_pos (avg_exp_pos hn (x + z)) (avg_exp_pos hn (y + z))) hprod_avg
  rw [Real.log_mul (avg_exp_pos hn (x + z)).ne' (avg_exp_pos hn (y + z)).ne',
    Real.log_mul hxyz_pos.ne' (mul_pos hc_pos hZ_pos).ne'] at hlog
  simp only [Pi.add_apply] at hlog
  change Real.log (c * ∑ k : Fin n, Real.exp (x k + z k)) +
      Real.log (c * ∑ k : Fin n, Real.exp (y k + z k)) ≤
    Real.log (c * ∑ k : Fin n, Real.exp (x k + y k + z k)) + Real.log (c * Z) at hlog
  rw [secondDiffOp_eq]; simp only [lse, Pi.add_apply]
  change 0 ≤ Real.log (c * ∑ k : Fin n, Real.exp (x k + y k + z k)) -
    Real.log (c * ∑ k : Fin n, Real.exp (x k + z k)) -
    Real.log (c * ∑ k : Fin n, Real.exp (y k + z k)) + Real.log (c * Z)
  linarith

/-- **Remark 4**: if `x, y ∈ ℝ^N` are comonotonic, then `lse n`
satisfies the strong superadditivity inequality
`LSE(x + z) + LSE(y + z) ≤ LSE(x + y + z) + LSE(z)` for every `z ∈ ℝ^N`. -/
theorem lse_comonotonic_strong_superadditivity {n : ℕ} (hn : 0 < n)
    {x y : Fin n → ℝ} (hxy : AreComonotonic x y) (z : Fin n → ℝ) :
    lse n (x + z) + lse n (y + z) ≤ lse n (x + y + z) + lse n z := by
  have h := lse_comonotonic_secondDiffOp_nonneg hn (z := z) hxy
  rw [secondDiffOp_eq] at h; linarith

end Comonotonicity

end Papers.arxiv_2501_13695
