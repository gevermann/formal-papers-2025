module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Tao Liu, Xuyang Wu,
   "Primal-Dual Bundle Methods for Linear Equality-Constrained Problems", arXiv:2511.14069 (v1),
   https://arxiv.org/abs/2511.14069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14069.Models

/-!
# Surrogate Model Error Bounds, Model Validity, and Dual Subgradient Range Inclusion

Function-value and subgradient approximation bounds for smooth convex functions approximated by
primal bundle models, verification of the standing primal and dual model assumptions across all
candidate Polyak, cutting-plane, Polyak cutting-plane, and two-cut surrogate models, and inclusion
of negated dual model subdifferentials in `range(A)` for `arXiv:2511.14069v1` (*Primal-Dual Bundle
Methods for Linear Equality-Constrained Problems* by Zhuoqing Zheng, Tao Liu, and Xuyang Wu),
verified under standard Lean axioms.

## Main declarations

* **Primal surrogate approximation bounds**:
  `primalModel_smooth_upper_bound`, `primalModel_subgrad_error_bound`, `lemma_smooth_f_hatf`,
  `ProblemAssumption.smooth_f_hatf`.
* **Verification of standing primal and dual model assumptions**:
  `primalModelAssumption_self`, `primalModelAssumption_polyak`,
  `primalModelAssumption_cuttingPlane`, `primalModelAssumption_polyakCuttingPlane`,
  `primalModelAssumption_twoCut`, `dualModelDAAssumption_approxDualCut`,
  `dualModelDAAssumption_polyak`, `dualModelDAAssumption_cuttingPlane`,
  `dualModelDAAssumption_polyakCuttingPlane`, `dualModelDAAssumption_twoCut`,
  `dualModelMMAssumption_approxAugDualCut`, `dualModelMMAssumption_polyak`,
  `dualModelMMAssumption_cuttingPlane`, `dualModelMMAssumption_polyakCuttingPlane`,
  `dualModelMMAssumption_twoCut`.
* **Negated dual model subdifferential range inclusion**:
  `dualSubgradInRange_approxDualCut`, `dualSubgradInRange_polyakDualModel`,
  `dualSubgradInRange_cuttingPlaneDualModel`, `dualSubgradInRange_polyakCuttingPlaneDualModel`,
  `dualSubgradInRange_twoCutDualModel`, `dualSubgradInRange_approxAugDualCut`,
  `dualSubgradInRange_polyakAugDualModel`, `dualSubgradInRange_cuttingPlaneAugDualModel`,
  `dualSubgradInRange_polyakCuttingPlaneAugDualModel`, `dualSubgradInRange_twoCutAugDualModel`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.14069v1`):

* Section 3.1 Lemma 3.2 and Appendix A.3:
  `primalModel_smooth_upper_bound`, `primalModel_subgrad_error_bound`, `lemma_smooth_f_hatf`,
  `ProblemAssumption.smooth_f_hatf`.
* Section 3.1 Lemma 3.3 and Appendix A.4: `primalModelAssumption_*`, `dualModelDAAssumption_*`,
  `dualModelMMAssumption_*`.
* Section 3.1 Lemma 3.4 and Appendix A.5: `dualSubgradInRange_*`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_14069

open Set
open scoped RealInnerProductSpace Matrix

/-! ### 1. Smoothness and subgradient error bounds for primal surrogate models -/

section SmoothModelBounds

variable {m n : ℕ}

/-- Smooth upper bound `f x ≤ fHat x + (β / 2) ‖x - xk‖²` for any primal surrogate model `fHat`
majorizing the first-order cut of a `β`-smooth function `f` at `xk`. -/
theorem primalModel_smooth_upper_bound {β : ℝ} {f fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} (hs : IsBetaSmooth β f)
    (hm : PrimalModelAssumption f xk fHat) (x : EuclideanSpace ℝ (Fin n)) :
    f x ≤ fHat x + β / 2 * ‖x - xk‖ ^ 2 := by
  have hsm := hs.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq xk x
  have hcut := (primalModelAssumption_iff.mp hm).2.1 x
  rw [linearPrimalCut_apply] at hcut
  linarith

/-- Subgradient approximation error bound `‖gHat - gradient f x‖ ≤ β ‖x - xk‖` for any subgradient
`gHat ∈ ∂fHat(x)` of a primal surrogate model `fHat` of a `β`-smooth function `f`. -/
theorem primalModel_subgrad_error_bound {β : ℝ} {f fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} (hs : IsBetaSmooth β f)
    (hm : PrimalModelAssumption f xk fHat) (x gHat : EuclideanSpace ℝ (Fin n))
    (hg : gHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (fHat z : EReal)) x) :
    ‖gHat - gradient f x‖ ≤ β * ‖x - xk‖ := by
  by_contra! hlt
  have hβ : 0 < β := (isBetaSmooth_iff.mp hs).1
  have hminor : ∀ z, fHat z ≤ f z := (primalModelAssumption_iff.mp hm).2.2
  let d : EuclideanSpace ℝ (Fin n) := gHat - gradient f x
  let y : EuclideanSpace ℝ (Fin n) := x + β⁻¹ • d
  have hyx : y - x = β⁻¹ • d := add_sub_cancel_left x (β⁻¹ • d)
  have hsub := (TauCeti.mem_subdifferential_coe_iff _ fHat).mp hg y
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  have hub : f x ≤ fHat x + β / 2 * ‖x - xk‖ ^ 2 := primalModel_smooth_upper_bound hs hm x
  have hsplit : ⟪gHat, y - x⟫ = ⟪gradient f x, y - x⟫ + ⟪d, y - x⟫ := by
    have hd : ⟪d, y - x⟫ = ⟪gHat, y - x⟫ - ⟪gradient f x, y - x⟫ := inner_sub_left _ _ _
    linarith
  have hd_inner : ⟪d, y - x⟫ = β⁻¹ * ‖d‖ ^ 2 := by
    rw [hyx, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hyx_norm_sq : β / 2 * ‖y - x‖ ^ 2 = 1 / (2 * β) * ‖d‖ ^ 2 := by
    rw [hyx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
    have hβ_ne : β ≠ 0 := hβ.ne'
    field_simp
  have hhalf_eq : ⟪d, y - x⟫ = 1 / (2 * β) * ‖d‖ ^ 2 + β / 2 * ‖y - x‖ ^ 2 := by
    rw [hd_inner, hyx_norm_sq]
    have hβ_ne : β ≠ 0 := hβ.ne'
    field_simp
    ring
  have hsq_lt : (β * ‖x - xk‖) ^ 2 < ‖d‖ ^ 2 := by
    have hnonneg : 0 ≤ β * ‖x - xk‖ := mul_nonneg hβ.le (norm_nonneg _)
    nlinarith [hlt]
  have hstrict : β / 2 * ‖x - xk‖ ^ 2 < 1 / (2 * β) * ‖d‖ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hsq_lt (by positivity : 0 < 1 / (2 * β))
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hlhs : 1 / (2 * β) * (β * ‖x - xk‖) ^ 2 = β / 2 * ‖x - xk‖ ^ 2 := by field_simp
    linarith
  have hfy := hs.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y
  linarith [hminor y]

/-- Combined function-value and subgradient approximation bounds for a primal surrogate model
`fHat` of a `β`-smooth function `f`. -/
theorem lemma_smooth_f_hatf {β : ℝ} {f fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} (hs : IsBetaSmooth β f)
    (hm : PrimalModelAssumption f xk fHat) :
    (∀ x, f x ≤ fHat x + β / 2 * ‖x - xk‖ ^ 2) ∧
      ∀ x gHat, gHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fHat z : EReal)) x → ‖gHat - gradient f x‖ ≤ β * ‖x - xk‖ :=
  ⟨primalModel_smooth_upper_bound hs hm, primalModel_subgrad_error_bound hs hm⟩

/-- Combined function-value and subgradient approximation bounds under `ProblemAssumption` and
`PrimalModelAssumption`. -/
theorem ProblemAssumption.smooth_f_hatf {f fHat : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar xk : EuclideanSpace ℝ (Fin n)}
    (hp : ProblemAssumption f β h A b xStar) (hm : PrimalModelAssumption f xk fHat) :
    (∀ x, f x ≤ fHat x + β / 2 * ‖x - xk‖ ^ 2) ∧
      ∀ x gHat, gHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fHat z : EReal)) x → ‖gHat - gradient f x‖ ≤ β * ‖x - xk‖ :=
  lemma_smooth_f_hatf (problemAssumption_iff.mp hp).2.1 hm

end SmoothModelBounds

/-! ### 2. Envelope helpers and `ρ = 0` reduction between augmented and standard dual models -/

section EnvelopeHelpers

variable {m n d : ℕ}

private lemma neg_min_eq_max (a b : ℝ) : -min a b = max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h)]

private lemma single_affine_eq_maxAffineFun (c : ℝ) (g z : EuclideanSpace ℝ (Fin d)) :
    (fun w ↦ c + ⟪g, w - z⟫) =
      TauCeti.maxAffineFun ({()} : Finset Unit) (Finset.singleton_nonempty ())
        (fun _ ↦ c) (fun _ ↦ g) (fun _ ↦ z) := by
  ext w
  exact (TauCeti.maxAffineFun_singleton () (fun _ ↦ c) (fun _ ↦ g) (fun _ ↦ z) w).symm

private lemma max_affine_eq_maxAffineFun (c₁ c₂ : ℝ) (g₁ z₁ g₂ z₂ : EuclideanSpace ℝ (Fin d)) :
    (fun w ↦ max (c₁ + ⟪g₁, w - z₁⟫) (c₂ + ⟪g₂, w - z₂⟫)) =
      TauCeti.maxAffineFun ({false, true} : Finset Bool) (Finset.insert_nonempty false {true})
        (fun b ↦ if b then c₂ else c₁) (fun b ↦ if b then g₂ else g₁)
        (fun b ↦ if b then z₂ else z₁) := by
  ext w
  refine le_antisymm (max_le ?_ ?_) ?_
  · simpa using TauCeti.le_maxAffineFun (Finset.insert_nonempty false {true})
      (fun b ↦ if b then c₂ else c₁) (fun b ↦ if b then g₂ else g₁)
      (fun b ↦ if b then z₂ else z₁) (Finset.mem_insert_self false {true}) w
  · simpa using TauCeti.le_maxAffineFun (Finset.insert_nonempty false {true})
      (fun b ↦ if b then c₂ else c₁) (fun b ↦ if b then g₂ else g₁)
      (fun b ↦ if b then z₂ else z₁)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self true)) w
  · rw [TauCeti.maxAffineFun_le_iff]
    rintro (_ | _) _
    · exact le_max_left _ _
    · exact le_max_right _ _

private lemma max_const_maxAffineFun_eq_maxAffineFun {S : Finset ℕ} (hne : S.Nonempty)
    (c₀ : ℝ) (θ : ℕ → ℝ) (ξ X : ℕ → EuclideanSpace ℝ (Fin d)) :
    (fun w ↦ max c₀ (TauCeti.maxAffineFun S hne θ ξ X w)) =
      TauCeti.maxAffineFun (insert none (S.image some))
        (Finset.insert_nonempty none (S.image some))
        (fun | none => c₀ | some t => θ t) (fun | none => 0 | some t => ξ t)
        (fun | none => 0 | some t => X t) := by
  let S' : Finset (Option ℕ) := insert none (S.image some)
  let hne' : S'.Nonempty := Finset.insert_nonempty none (S.image some)
  let θ' : Option ℕ → ℝ := fun | none => c₀ | some t => θ t
  let ξ' : Option ℕ → EuclideanSpace ℝ (Fin d) := fun | none => 0 | some t => ξ t
  let X' : Option ℕ → EuclideanSpace ℝ (Fin d) := fun | none => 0 | some t => X t
  ext w
  refine le_antisymm (max_le ?_ ?_) ?_
  · simpa [S', θ', ξ', X'] using
      TauCeti.le_maxAffineFun hne' θ' ξ' X' (Finset.mem_insert_self none _) w
  · rw [TauCeti.maxAffineFun_le_iff]
    intro t ht
    simpa [S', θ', ξ', X'] using TauCeti.le_maxAffineFun hne' θ' ξ' X'
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some ht)) w
  · rw [TauCeti.maxAffineFun_le_iff]
    rintro (_ | t) hmem
    · simp
    · simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Option.some.injEq, exists_eq_right] at hmem
      exact (TauCeti.le_maxAffineFun hne θ ξ X hmem w).trans (le_max_right _ _)

private lemma convexOn_single_affine (c : ℝ) (g z : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun w ↦ c + ⟪g, w - z⟫) := by
  rw [single_affine_eq_maxAffineFun]
  exact TauCeti.convexOn_maxAffineFun (Finset.singleton_nonempty ()) _ _ _

private lemma convexOn_max_affine (c₁ c₂ : ℝ) (g₁ z₁ g₂ z₂ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun w ↦ max (c₁ + ⟪g₁, w - z₁⟫) (c₂ + ⟪g₂, w - z₂⟫)) := by
  rw [max_affine_eq_maxAffineFun]
  exact TauCeti.convexOn_maxAffineFun (Finset.insert_nonempty false {true}) _ _ _

private lemma concaveOn_of_neg_eq_maxAffineFun {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (θ : ι → ℝ) (ξ X : ι → EuclideanSpace ℝ (Fin d))
    (hq : ∀ w, -q w = TauCeti.maxAffineFun s hne θ ξ X w) :
    ConcaveOn ℝ Set.univ q := by
  have hconv : ConvexOn ℝ Set.univ (fun w ↦ -q w) := by
    rw [funext hq]; exact TauCeti.convexOn_maxAffineFun hne θ ξ X
  have hneg : -(fun w ↦ -q w) = q := by ext w; exact neg_neg (q w)
  exact hneg ▸ hconv.neg

private lemma dualSubgradInRange_of_neg_eq_maxAffineFun {A : Matrix (Fin m) (Fin n) ℝ}
    {ι : Type*} {s : Finset ι} (hne : s.Nonempty) {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (θ : ι → ℝ) (ξ X : ι → EuclideanSpace ℝ (Fin m))
    (hq : ∀ w, -q w = TauCeti.maxAffineFun s hne θ ξ X w)
    (hξ : ∀ j ∈ s, ξ j ∈ LinearMap.range A.toEuclideanLin) :
    DualSubgradInRangeAssumption A q := by
  rw [dualSubgradInRangeAssumption_iff]
  intro v
  have hfun : (fun w ↦ (-q w : EReal)) =
      fun w ↦ (TauCeti.maxAffineFun s hne θ ξ X w : EReal) := by
    ext w; rw [← EReal.coe_neg, hq w]
  rw [hfun, TauCeti.subdifferential_coe_maxAffineFun_eq_convexHull]
  refine convexHull_min ?_ (LinearMap.range A.toEuclideanLin).convex
  rintro _ ⟨j, hj, rfl⟩
  exact hξ j (TauCeti.activeMaxAffineSet_subset hne θ ξ X v hj)

private lemma neg_min_affine_eq_maxAffineFun (c₁ c₂ : ℝ)
    (g₁ z₁ g₂ z₂ : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    -min (c₁ + ⟪g₁, w - z₁⟫) (c₂ + ⟪g₂, w - z₂⟫) =
      TauCeti.maxAffineFun ({false, true} : Finset Bool) (Finset.insert_nonempty false {true})
        (fun b ↦ if b then -c₂ else -c₁) (fun b ↦ if b then -g₂ else -g₁)
        (fun b ↦ if b then z₂ else z₁) w := by
  have h := congr_fun (max_affine_eq_maxAffineFun (-c₁) (-c₂) (-g₁) z₁ (-g₂) z₂) w
  rw [neg_min_eq_max, neg_add, neg_add, ← inner_neg_left, ← inner_neg_left, h]

private lemma linearPrimalCut_le_self {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (z x : EuclideanSpace ℝ (Fin n)) :
    linearPrimalCut f z x ≤ f x := by
  rw [linearPrimalCut_apply]
  have hg := (hdiff z).hasGradientAt.hasFDerivAt
  have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f z) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = innerSL ℝ (gradient f z) := by ext y; simp
  rw [heq] at hg
  exact hconv.add_inner_le_of_hasFDerivAt hg x

private lemma le_add_inner_of_neg_mem_subdifferential {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {vk gq v : EuclideanSpace ℝ (Fin d)}
    (hg : -gq ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun w ↦ (-q w : EReal)) vk) :
    q v ≤ q vk + ⟪gq, v - vk⟫ := by
  have hg' : -gq ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun w ↦ ((-q w : ℝ) : EReal)) vk := by simpa only [EReal.coe_neg] using hg
  have hsub := (TauCeti.mem_subdifferential_coe_iff _ (fun w ↦ -q w)).mp hg' v
  rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left] at hsub
  linarith

private lemma approxAugDualCut_zero_rho (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    approxAugDualCut f h A b 0 xNext = approxDualCut f h A b xNext := by
  ext v; rw [approxAugDualCut_apply, approxDualCut_apply, realAugLagrangian_zero_rho]

private lemma polyakAugDualModel_zero_rho (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) :
    polyakAugDualModel f h A b 0 u_q xNext = polyakDualModel f h A b u_q xNext := by
  ext v; rw [polyakAugDualModel_apply, polyakDualModel_apply, approxAugDualCut_zero_rho]

private lemma cuttingPlaneAugDualModel_zero_rho (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) :
    cuttingPlaneAugDualModel f h A b 0 xSeq S hne =
      cuttingPlaneDualModel f h A b xSeq S hne := by
  ext v
  simp only [cuttingPlaneAugDualModel_eq_inf', cuttingPlaneDualModel_eq_inf',
    approxAugDualCut_zero_rho]

private lemma polyakCuttingPlaneAugDualModel_zero_rho (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u_q : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) :
    polyakCuttingPlaneAugDualModel f h A b 0 u_q xSeq S hne =
      polyakCuttingPlaneDualModel f h A b u_q xSeq S hne := by
  ext v
  rw [polyakCuttingPlaneAugDualModel_apply, polyakCuttingPlaneDualModel_apply,
    cuttingPlaneAugDualModel_zero_rho]

private lemma twoCutAugDualModel_zero_rho (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    twoCutAugDualModel f h A b 0 xSeq vSeq gqHatSeq k =
      twoCutDualModel f h A b xSeq vSeq gqHatSeq k := by
  induction k with
  | zero => rw [twoCutAugDualModel_zero, twoCutDualModel_zero, approxAugDualCut_zero_rho]
  | succ k ih =>
    ext v
    rw [twoCutAugDualModel_succ, twoCutDualModel_succ, twoCutAugDualStep_apply,
      twoCutDualStep_apply, ih, approxAugDualCut_zero_rho]

private lemma dualModelMMAssumption_zero_rho_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n))
    (qHat : EuclideanSpace ℝ (Fin m) → ℝ) :
    DualModelMMAssumption f h A b 0 xNext qHat ↔
      DualModelDAAssumption f h A b xNext qHat := by
  simp only [dualModelMMAssumption_iff, dualModelDAAssumption_iff, augLagrangian_zero_rho,
    augDualFunc_zero_rho]

private lemma neg_approxAugDualCut_eq_maxAffineFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    -approxAugDualCut f h A b ρ xNext v =
      TauCeti.maxAffineFun ({()} : Finset Unit) (Finset.singleton_nonempty ())
        (fun _ ↦ -realAugLagrangian f h A b ρ xNext 0)
        (fun _ ↦ -(A.toEuclideanLin xNext - b)) (fun _ ↦ 0) v := by
  rw [← approxAugDualCut_eq_taylor f h A b ρ xNext 0 v, neg_add, ← inner_neg_left]
  exact congr_fun (single_affine_eq_maxAffineFun _ _ _) v

private lemma neg_polyakAugDualModel_eq_maxAffineFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    -polyakAugDualModel f h A b ρ u_q xNext v =
      TauCeti.maxAffineFun ({false, true} : Finset Bool) (Finset.insert_nonempty false {true})
        (fun c ↦ if c then -u_q else -realAugLagrangian f h A b ρ xNext 0)
        (fun c ↦ if c then -0 else -(A.toEuclideanLin xNext - b))
        (fun c ↦ if c then 0 else 0) v := by
  rw [polyakAugDualModel_apply, ← approxAugDualCut_eq_taylor f h A b ρ xNext 0 v]
  simpa using neg_min_affine_eq_maxAffineFun (realAugLagrangian f h A b ρ xNext 0) u_q
    (A.toEuclideanLin xNext - b) 0 0 0 v

private lemma neg_polyakCuttingPlaneAugDualModel_eq_maxAffineFun
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ρ u_q : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {S : Finset ℕ} (hne : S.Nonempty)
    (v : EuclideanSpace ℝ (Fin m)) :
    -polyakCuttingPlaneAugDualModel f h A b ρ u_q xSeq S hne v =
      TauCeti.maxAffineFun (insert none (S.image some))
        (Finset.insert_nonempty none (S.image some))
        (fun | none => -u_q | some t => -approxAugDualCut f h A b ρ (xSeq (t + 1)) 0)
        (fun | none => 0 | some t => -(A.toEuclideanLin (xSeq (t + 1)) - b))
        (fun | none => 0 | some _ => 0) v := by
  rw [polyakCuttingPlaneAugDualModel_apply, neg_min_eq_max,
    congr_fun (neg_cuttingPlaneAugDualModel_eq_maxAffineFun f h A b ρ xSeq S hne) v]
  exact congr_fun (max_const_maxAffineFun_eq_maxAffineFun hne (-u_q) _ _ _) v

private lemma neg_twoCutAugDualStep_eq_maxAffineFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (prevModel : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk gqHat v : EuclideanSpace ℝ (Fin m)) :
    -twoCutAugDualStep f h A b ρ prevModel xNext vk gqHat v =
      TauCeti.maxAffineFun ({false, true} : Finset Bool) (Finset.insert_nonempty false {true})
        (fun c ↦ if c then -realAugLagrangian f h A b ρ xNext 0 else -prevModel vk)
        (fun c ↦ if c then -(A.toEuclideanLin xNext - b) else -gqHat)
        (fun c ↦ if c then 0 else vk) v := by
  rw [twoCutAugDualStep_apply, ← approxAugDualCut_eq_taylor f h A b ρ xNext 0 v]
  exact neg_min_affine_eq_maxAffineFun (prevModel vk) (realAugLagrangian f h A b ρ xNext 0)
    gqHat vk (A.toEuclideanLin xNext - b) 0 v

end EnvelopeHelpers

/-! ### 3. Verification of standing primal and dual model assumptions -/

section ModelAssumptions

variable {m n : ℕ}

/-- The exact objective `fHat = f` satisfies `PrimalModelAssumption` at any point `xk` when `f` is
convex and differentiable. -/
theorem primalModelAssumption_self {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (xk : EuclideanSpace ℝ (Fin n)) :
    PrimalModelAssumption f xk f := by
  rw [primalModelAssumption_iff]
  exact ⟨hconv, linearPrimalCut_le_self hconv hdiff xk, fun _ ↦ le_rfl⟩

/-- The Polyak primal model satisfies `PrimalModelAssumption` whenever `ℓ_f` minorizes `f`. -/
theorem primalModelAssumption_polyak {f : EuclideanSpace ℝ (Fin n) → ℝ} {ℓ_f : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hℓ : ∀ x, ℓ_f ≤ f x) (xk : EuclideanSpace ℝ (Fin n)) :
    PrimalModelAssumption f xk (polyakPrimalModel f ℓ_f xk) := by
  rw [primalModelAssumption_iff]
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have heq : polyakPrimalModel f ℓ_f xk =
        fun x ↦ max (f xk + ⟪gradient f xk, x - xk⟫) (ℓ_f + ⟪0, x - 0⟫) := by
      ext x; simp [polyakPrimalModel_apply]
    rw [heq]; exact convexOn_max_affine (f xk) ℓ_f (gradient f xk) xk 0 0
  · rw [polyakPrimalModel_apply]; exact le_max_left _ _
  · rw [polyakPrimalModel_apply]; exact max_le (linearPrimalCut_le_self hconv hdiff xk x) (hℓ x)

/-- The cutting-plane primal model over `S` satisfies `PrimalModelAssumption` at `xSeq k` whenever
`k ∈ S`. -/
theorem primalModelAssumption_cuttingPlane {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {S : Finset ℕ} (hne : S.Nonempty)
    {k : ℕ} (hk : k ∈ S) :
    PrimalModelAssumption f (xSeq k) (cuttingPlanePrimalModel f xSeq S hne) := by
  rw [primalModelAssumption_iff]
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [cuttingPlanePrimalModel_def]; exact TauCeti.convexOn_maxAffineFun hne _ _ _
  · rw [cuttingPlanePrimalModel_eq_sup']
    exact Finset.le_sup' (fun t ↦ linearPrimalCut f (xSeq t) x) hk
  · rw [cuttingPlanePrimalModel_eq_sup']
    exact Finset.sup'_le hne _ fun t _ ↦ linearPrimalCut_le_self hconv hdiff (xSeq t) x

/-- The Polyak cutting-plane primal model over `S` satisfies `PrimalModelAssumption` at `xSeq k`
whenever `ℓ_f` minorizes `f` and `k ∈ S`. -/
theorem primalModelAssumption_polyakCuttingPlane {f : EuclideanSpace ℝ (Fin n) → ℝ} {ℓ_f : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hℓ : ∀ x, ℓ_f ≤ f x) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {S : Finset ℕ}
    (hne : S.Nonempty) {k : ℕ} (hk : k ∈ S) :
    PrimalModelAssumption f (xSeq k) (polyakCuttingPlanePrimalModel f ℓ_f xSeq S hne) := by
  have hcp := primalModelAssumption_iff.mp
    (primalModelAssumption_cuttingPlane hconv hdiff xSeq hne hk)
  rw [primalModelAssumption_iff]
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have heq : polyakCuttingPlanePrimalModel f ℓ_f xSeq S hne = fun x ↦
        max ℓ_f (TauCeti.maxAffineFun S hne (fun t ↦ f (xSeq t))
          (fun t ↦ gradient f (xSeq t)) xSeq x) := by
      ext x; rw [polyakCuttingPlanePrimalModel_apply, cuttingPlanePrimalModel_apply]
    rw [heq, max_const_maxAffineFun_eq_maxAffineFun]
    exact TauCeti.convexOn_maxAffineFun (Finset.insert_nonempty none _) _ _ _
  · rw [polyakCuttingPlanePrimalModel_apply]; exact (hcp.2.1 x).trans (le_max_right _ _)
  · rw [polyakCuttingPlanePrimalModel_apply]; exact max_le (hℓ x) (hcp.2.2 x)

/-- The recursive two-cut primal model satisfies `PrimalModelAssumption` at every iteration `k`
when each aggregate slope `gHatSeq (j + 1)` is a subgradient of the previous model at
`xSeq (j + 1)`. -/
theorem primalModelAssumption_twoCut {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xSeq gHatSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hg : ∀ j, gHatSeq (j + 1) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (twoCutPrimalModel f xSeq gHatSeq j z : EReal)) (xSeq (j + 1))) (k : ℕ) :
    PrimalModelAssumption f (xSeq k) (twoCutPrimalModel f xSeq gHatSeq k) := by
  induction k with
  | zero =>
    rw [twoCutPrimalModel_zero, primalModelAssumption_iff]
    exact ⟨by rw [linearPrimalCut_def]; exact convexOn_single_affine _ _ _, fun _ ↦ le_rfl,
      linearPrimalCut_le_self hconv hdiff (xSeq 0)⟩
  | succ k ih =>
    have hprev_le := (primalModelAssumption_iff.mp ih).2.2
    rw [twoCutPrimalModel_succ, primalModelAssumption_iff]
    refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · have heq : twoCutPrimalStep f (twoCutPrimalModel f xSeq gHatSeq k)
          (xSeq (k + 1)) (gHatSeq (k + 1)) = fun x ↦
            max (twoCutPrimalModel f xSeq gHatSeq k (xSeq (k + 1)) +
              ⟪gHatSeq (k + 1), x - xSeq (k + 1)⟫)
              (f (xSeq (k + 1)) + ⟪gradient f (xSeq (k + 1)), x - xSeq (k + 1)⟫) := by
        ext x; simp [twoCutPrimalStep_apply]
      rw [heq]; exact convexOn_max_affine _ _ _ _ _ _
    · rw [twoCutPrimalStep_apply]; exact le_max_right _ _
    · rw [twoCutPrimalStep_apply]
      have hsub := (TauCeti.mem_subdifferential_coe_iff _
        (twoCutPrimalModel f xSeq gHatSeq k)).mp (hg k) x
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      exact max_le (hsub.trans (hprev_le x)) (linearPrimalCut_le_self hconv hdiff (xSeq (k + 1)) x)

/-- The single-cut augmented dual model `approxAugDualCut` satisfies `DualModelMMAssumption`
whenever `h xNext` is finite. -/
theorem dualModelMMAssumption_approxAugDualCut (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) {xNext : EuclideanSpace ℝ (Fin n)}
    (hbot : h xNext ≠ ⊥) (htop : h xNext ≠ ⊤) :
    DualModelMMAssumption f h A b ρ xNext (approxAugDualCut f h A b ρ xNext) := by
  rw [dualModelMMAssumption_iff]
  refine ⟨concaveOn_of_neg_eq_maxAffineFun (Finset.singleton_nonempty ()) _ _ _
      (neg_approxAugDualCut_eq_maxAffineFun f h A b ρ xNext), fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [approxAugDualCut_apply, augLagrangian_eq_coe_realAugLagrangian hbot htop]
  · rw [approxAugDualCut_apply, ← augLagrangian_eq_coe_realAugLagrangian hbot htop]
    exact augDualFunc_le_augLagrangian f h A b ρ xNext v

/-- The Polyak augmented dual model satisfies `DualModelMMAssumption` whenever `h xNext` is finite
and `u_q` majorizes `augDualFunc`. -/
theorem dualModelMMAssumption_polyak {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (ρ : ℝ) {u_q : ℝ} {xNext : EuclideanSpace ℝ (Fin n)}
    (hbot : h xNext ≠ ⊥) (htop : h xNext ≠ ⊤) (hu : ∀ v, augDualFunc f h A b ρ v ≤ (u_q : EReal)) :
    DualModelMMAssumption f h A b ρ xNext (polyakAugDualModel f h A b ρ u_q xNext) := by
  have hbase := dualModelMMAssumption_iff.mp
    (dualModelMMAssumption_approxAugDualCut f A b ρ hbot htop)
  rw [dualModelMMAssumption_iff]
  refine ⟨concaveOn_of_neg_eq_maxAffineFun (Finset.insert_nonempty false {true}) _ _ _
      (neg_polyakAugDualModel_eq_maxAffineFun f h A b ρ u_q xNext), fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [polyakAugDualModel_apply]
    exact (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans (hbase.2.1 v)
  · rw [polyakAugDualModel_apply]
    rcases le_total (approxAugDualCut f h A b ρ xNext v) u_q with hle | hle
    · rw [min_eq_left hle]; exact hbase.2.2 v
    · rw [min_eq_right hle]; exact hu v

/-- The cutting-plane augmented dual model over `S` satisfies `DualModelMMAssumption` at
`xSeq (k + 1)` whenever `k ∈ S` and `h (xSeq (t + 1))` is finite for all `t ∈ S`. -/
theorem dualModelMMAssumption_cuttingPlane (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : Finset ℕ} (hne : S.Nonempty) (hdom : ∀ t ∈ S, h (xSeq (t + 1)) ≠ ⊥ ∧ h (xSeq (t + 1)) ≠ ⊤)
    {k : ℕ} (hk : k ∈ S) :
    DualModelMMAssumption f h A b ρ (xSeq (k + 1))
      (cuttingPlaneAugDualModel f h A b ρ xSeq S hne) := by
  rw [dualModelMMAssumption_iff]
  refine ⟨concaveOn_of_neg_eq_maxAffineFun hne _ _ _
      (congr_fun (neg_cuttingPlaneAugDualModel_eq_maxAffineFun f h A b ρ xSeq S hne)),
      fun v ↦ ?_, fun v ↦ ?_⟩
  · have hle : cuttingPlaneAugDualModel f h A b ρ xSeq S hne v ≤
        approxAugDualCut f h A b ρ (xSeq (k + 1)) v := by
      rw [cuttingPlaneAugDualModel_eq_inf']; exact Finset.inf'_le _ hk
    exact (EReal.coe_le_coe_iff.mpr hle).trans ((dualModelMMAssumption_iff.mp
      (dualModelMMAssumption_approxAugDualCut f A b ρ (hdom k hk).1 (hdom k hk).2)).2.1 v)
  · rw [cuttingPlaneAugDualModel_eq_inf']
    obtain ⟨t, ht, hmin⟩ :=
      Finset.exists_mem_eq_inf' hne (fun t ↦ approxAugDualCut f h A b ρ (xSeq (t + 1)) v)
    rw [hmin]; exact (dualModelMMAssumption_iff.mp
      (dualModelMMAssumption_approxAugDualCut f A b ρ (hdom t ht).1 (hdom t ht).2)).2.2 v

/-- The Polyak cutting-plane augmented dual model over `S` satisfies `DualModelMMAssumption` at
`xSeq (k + 1)` whenever `u_q` majorizes `augDualFunc`, `k ∈ S`, and `h (xSeq (t + 1))` is finite
for all `t ∈ S`. -/
theorem dualModelMMAssumption_polyakCuttingPlane {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (ρ : ℝ) {u_q : ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : Finset ℕ} (hne : S.Nonempty) (hu : ∀ v, augDualFunc f h A b ρ v ≤ (u_q : EReal))
    (hdom : ∀ t ∈ S, h (xSeq (t + 1)) ≠ ⊥ ∧ h (xSeq (t + 1)) ≠ ⊤) {k : ℕ} (hk : k ∈ S) :
    DualModelMMAssumption f h A b ρ (xSeq (k + 1))
      (polyakCuttingPlaneAugDualModel f h A b ρ u_q xSeq S hne) := by
  have hcp := dualModelMMAssumption_iff.mp (dualModelMMAssumption_cuttingPlane f A b ρ hne hdom hk)
  rw [dualModelMMAssumption_iff]
  refine ⟨concaveOn_of_neg_eq_maxAffineFun (Finset.insert_nonempty none _) _ _ _
      (neg_polyakCuttingPlaneAugDualModel_eq_maxAffineFun f h A b ρ u_q xSeq hne),
      fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [polyakCuttingPlaneAugDualModel_apply]
    exact (EReal.coe_le_coe_iff.mpr (min_le_right _ _)).trans (hcp.2.1 v)
  · rw [polyakCuttingPlaneAugDualModel_apply]
    rcases le_total u_q (cuttingPlaneAugDualModel f h A b ρ xSeq S hne v) with hle | hle
    · rw [min_eq_left hle]; exact hu v
    · rw [min_eq_right hle]; exact hcp.2.2 v

/-- The recursive two-cut augmented dual model satisfies `DualModelMMAssumption` at every iteration
`k` when `h (xSeq (k + 1))` is finite for all `k` and each `-gqHatSeq (j + 1)` belongs to the
subdifferential of the negated previous model at `vSeq (j + 1)`. -/
theorem dualModelMMAssumption_twoCut {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (ρ : ℝ) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hdom : ∀ k, h (xSeq (k + 1)) ≠ ⊥ ∧ h (xSeq (k + 1)) ≠ ⊤)
    (hg : ∀ j, -gqHatSeq (j + 1) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun w ↦ (-twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq j w : EReal)) (vSeq (j + 1)))
    (k : ℕ) :
    DualModelMMAssumption f h A b ρ (xSeq (k + 1))
      (twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq k) := by
  induction k with
  | zero =>
    rw [twoCutAugDualModel_zero]
    exact dualModelMMAssumption_approxAugDualCut f A b ρ (hdom 0).1 (hdom 0).2
  | succ k ih =>
    have hprev_ge := (dualModelMMAssumption_iff.mp ih).2.2
    have hcut := dualModelMMAssumption_iff.mp
      (dualModelMMAssumption_approxAugDualCut f A b ρ (hdom (k + 1)).1 (hdom (k + 1)).2)
    rw [twoCutAugDualModel_succ, dualModelMMAssumption_iff]
    refine ⟨concaveOn_of_neg_eq_maxAffineFun (Finset.insert_nonempty false {true}) _ _ _
        (neg_twoCutAugDualStep_eq_maxAffineFun f h A b ρ _ _ _ _), fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [twoCutAugDualStep_apply]
      exact (EReal.coe_le_coe_iff.mpr (min_le_right _ _)).trans (hcut.2.1 v)
    · rw [twoCutAugDualStep_apply]
      have hlin := le_add_inner_of_neg_mem_subdifferential (hg k) (v := v)
      rcases le_total
          (twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq k (vSeq (k + 1)) +
            ⟪gqHatSeq (k + 1), v - vSeq (k + 1)⟫)
          (approxAugDualCut f h A b ρ (xSeq (k + 2)) v) with hle | hle
      · rw [min_eq_left hle]; exact (hprev_ge v).trans (EReal.coe_le_coe_iff.mpr hlin)
      · rw [min_eq_right hle]; exact hcut.2.2 v

/-- The single-cut dual model `approxDualCut` satisfies `DualModelDAAssumption` whenever `h xNext`
is finite. -/
theorem dualModelDAAssumption_approxDualCut (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {xNext : EuclideanSpace ℝ (Fin n)}
    (hbot : h xNext ≠ ⊥) (htop : h xNext ≠ ⊤) :
    DualModelDAAssumption f h A b xNext (approxDualCut f h A b xNext) := by
  rw [← dualModelMMAssumption_zero_rho_iff, ← approxAugDualCut_zero_rho]
  exact dualModelMMAssumption_approxAugDualCut f A b 0 hbot htop

/-- The Polyak dual model satisfies `DualModelDAAssumption` whenever `h xNext` is finite and `u_q`
majorizes `dualFunc`. -/
theorem dualModelDAAssumption_polyak {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u_q : ℝ} {xNext : EuclideanSpace ℝ (Fin n)}
    (hbot : h xNext ≠ ⊥) (htop : h xNext ≠ ⊤)
    (hu : ∀ v, dualFunc f h A b v ≤ (u_q : EReal)) :
    DualModelDAAssumption f h A b xNext (polyakDualModel f h A b u_q xNext) := by
  rw [← dualModelMMAssumption_zero_rho_iff, ← polyakAugDualModel_zero_rho]
  exact dualModelMMAssumption_polyak 0 hbot htop (by simpa using hu)

/-- The cutting-plane dual model over `S` satisfies `DualModelDAAssumption` at `xSeq (k + 1)`
whenever `k ∈ S` and `h (xSeq (t + 1))` is finite for all `t ∈ S`. -/
theorem dualModelDAAssumption_cuttingPlane (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : Finset ℕ} (hne : S.Nonempty)
    (hdom : ∀ t ∈ S, h (xSeq (t + 1)) ≠ ⊥ ∧ h (xSeq (t + 1)) ≠ ⊤) {k : ℕ} (hk : k ∈ S) :
    DualModelDAAssumption f h A b (xSeq (k + 1)) (cuttingPlaneDualModel f h A b xSeq S hne) := by
  rw [← dualModelMMAssumption_zero_rho_iff, ← cuttingPlaneAugDualModel_zero_rho]
  exact dualModelMMAssumption_cuttingPlane f A b 0 hne hdom hk

/-- The Polyak cutting-plane dual model over `S` satisfies `DualModelDAAssumption` at
`xSeq (k + 1)` whenever `u_q` majorizes `dualFunc`, `k ∈ S`, and `h (xSeq (t + 1))` is finite for
all `t ∈ S`. -/
theorem dualModelDAAssumption_polyakCuttingPlane {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u_q : ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : Finset ℕ} (hne : S.Nonempty) (hu : ∀ v, dualFunc f h A b v ≤ (u_q : EReal))
    (hdom : ∀ t ∈ S, h (xSeq (t + 1)) ≠ ⊥ ∧ h (xSeq (t + 1)) ≠ ⊤) {k : ℕ} (hk : k ∈ S) :
    DualModelDAAssumption f h A b (xSeq (k + 1))
      (polyakCuttingPlaneDualModel f h A b u_q xSeq S hne) := by
  rw [← dualModelMMAssumption_zero_rho_iff, ← polyakCuttingPlaneAugDualModel_zero_rho]
  exact dualModelMMAssumption_polyakCuttingPlane 0 hne (by simpa using hu) hdom hk

/-- The recursive two-cut dual model satisfies `DualModelDAAssumption` at every iteration `k` when
`h (xSeq (k + 1))` is finite for all `k` and each `-gqHatSeq (j + 1)` belongs to the
subdifferential of the negated previous model at `vSeq (j + 1)`. -/
theorem dualModelDAAssumption_twoCut {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hdom : ∀ k, h (xSeq (k + 1)) ≠ ⊥ ∧ h (xSeq (k + 1)) ≠ ⊤)
    (hg : ∀ j, -gqHatSeq (j + 1) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun w ↦ (-twoCutDualModel f h A b xSeq vSeq gqHatSeq j w : EReal)) (vSeq (j + 1)))
    (k : ℕ) :
    DualModelDAAssumption f h A b (xSeq (k + 1))
      (twoCutDualModel f h A b xSeq vSeq gqHatSeq k) := by
  rw [← dualModelMMAssumption_zero_rho_iff, ← twoCutAugDualModel_zero_rho]
  refine dualModelMMAssumption_twoCut 0 hdom (fun j ↦ ?_) k
  simpa only [twoCutAugDualModel_zero_rho] using hg j

end ModelAssumptions

/-! ### 4. Inclusion of negated dual model subdifferentials in `range(A)` -/

section SubgradInRange

variable {m n : ℕ}

private lemma neg_residual_mem_range {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    -(A.toEuclideanLin x - b) ∈ LinearMap.range A.toEuclideanLin := by
  obtain ⟨xStar, hxStar⟩ := hfeas
  exact ⟨xStar - x, by rw [map_sub, isFeasible_iff.mp hxStar, neg_sub]⟩

/-- Under primal feasibility, `approxAugDualCut` satisfies `DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_approxAugDualCut (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) :
    DualSubgradInRangeAssumption A (approxAugDualCut f h A b ρ xNext) :=
  dualSubgradInRange_of_neg_eq_maxAffineFun (Finset.singleton_nonempty ()) _ _ _
    (neg_approxAugDualCut_eq_maxAffineFun f h A b ρ xNext) fun _ _ ↦
      neg_residual_mem_range hfeas xNext

/-- Under primal feasibility, `polyakAugDualModel` satisfies `DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_polyakAugDualModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (ρ u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) :
    DualSubgradInRangeAssumption A (polyakAugDualModel f h A b ρ u_q xNext) := by
  refine dualSubgradInRange_of_neg_eq_maxAffineFun (Finset.insert_nonempty false {true}) _ _ _
    (neg_polyakAugDualModel_eq_maxAffineFun f h A b ρ u_q xNext) ?_
  rintro (_ | _) _; · exact neg_residual_mem_range hfeas xNext
  · simp

/-- Under primal feasibility, `cuttingPlaneAugDualModel` satisfies
`DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_cuttingPlaneAugDualModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar) (ρ : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty) :
    DualSubgradInRangeAssumption A (cuttingPlaneAugDualModel f h A b ρ xSeq S hne) :=
  dualSubgradInRange_of_neg_eq_maxAffineFun hne _ _ _
    (congr_fun (neg_cuttingPlaneAugDualModel_eq_maxAffineFun f h A b ρ xSeq S hne)) fun t _ ↦
      neg_residual_mem_range hfeas (xSeq (t + 1))

/-- Under primal feasibility, `polyakCuttingPlaneAugDualModel` satisfies
`DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_polyakCuttingPlaneAugDualModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar) (ρ u_q : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty) :
    DualSubgradInRangeAssumption A (polyakCuttingPlaneAugDualModel f h A b ρ u_q xSeq S hne) := by
  refine dualSubgradInRange_of_neg_eq_maxAffineFun (Finset.insert_nonempty none _) _ _ _
    (neg_polyakCuttingPlaneAugDualModel_eq_maxAffineFun f h A b ρ u_q xSeq hne) ?_
  rintro (_ | t) _; · exact Submodule.zero_mem _
  · exact neg_residual_mem_range hfeas (xSeq (t + 1))

/-- Under primal feasibility, the recursive two-cut augmented dual model satisfies
`DualSubgradInRangeAssumption` at every iteration `k` whenever each `-gqHatSeq (j + 1)` belongs to
the subdifferential of the negated previous model at `vSeq (j + 1)`. -/
theorem dualSubgradInRange_twoCutAugDualModel {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (hg : ∀ j, -gqHatSeq (j + 1) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun w ↦ (-twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq j w : EReal)) (vSeq (j + 1)))
    (k : ℕ) :
    DualSubgradInRangeAssumption A (twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq k) := by
  induction k with
  | zero => rw [twoCutAugDualModel_zero]; exact dualSubgradInRange_approxAugDualCut f h hfeas ρ _
  | succ k ih =>
    have hg_mem := (dualSubgradInRangeAssumption_iff.mp ih (vSeq (k + 1))) (hg k)
    rw [twoCutAugDualModel_succ]
    refine dualSubgradInRange_of_neg_eq_maxAffineFun (Finset.insert_nonempty false {true}) _ _ _
      (neg_twoCutAugDualStep_eq_maxAffineFun f h A b ρ _ _ _ _) ?_
    rintro (_ | _) _; · exact hg_mem
    · exact neg_residual_mem_range hfeas (xSeq (k + 2))

/-- Under primal feasibility, `approxDualCut` satisfies `DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_approxDualCut (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (xNext : EuclideanSpace ℝ (Fin n)) :
    DualSubgradInRangeAssumption A (approxDualCut f h A b xNext) := by
  rw [← approxAugDualCut_zero_rho]; exact dualSubgradInRange_approxAugDualCut f h hfeas 0 xNext

/-- Under primal feasibility, `polyakDualModel` satisfies `DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_polyakDualModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) :
    DualSubgradInRangeAssumption A (polyakDualModel f h A b u_q xNext) := by
  rw [← polyakAugDualModel_zero_rho]
  exact dualSubgradInRange_polyakAugDualModel f h hfeas 0 u_q xNext

/-- Under primal feasibility, `cuttingPlaneDualModel` satisfies `DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_cuttingPlaneDualModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty) :
    DualSubgradInRangeAssumption A (cuttingPlaneDualModel f h A b xSeq S hne) := by
  rw [← cuttingPlaneAugDualModel_zero_rho]
  exact dualSubgradInRange_cuttingPlaneAugDualModel f h hfeas 0 xSeq S hne

/-- Under primal feasibility, `polyakCuttingPlaneDualModel` satisfies
`DualSubgradInRangeAssumption`. -/
theorem dualSubgradInRange_polyakCuttingPlaneDualModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar) (u_q : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty) :
    DualSubgradInRangeAssumption A (polyakCuttingPlaneDualModel f h A b u_q xSeq S hne) := by
  rw [← polyakCuttingPlaneAugDualModel_zero_rho]
  exact dualSubgradInRange_polyakCuttingPlaneAugDualModel f h hfeas 0 u_q xSeq S hne

/-- Under primal feasibility, the recursive two-cut dual model satisfies
`DualSubgradInRangeAssumption` at every iteration `k` whenever each `-gqHatSeq (j + 1)` belongs to
the subdifferential of the negated previous model at `vSeq (j + 1)`. -/
theorem dualSubgradInRange_twoCutDualModel {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)} (hfeas : ∃ xStar, IsFeasible A b xStar)
    (hg : ∀ j, -gqHatSeq (j + 1) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun w ↦ (-twoCutDualModel f h A b xSeq vSeq gqHatSeq j w : EReal)) (vSeq (j + 1))) (k : ℕ) :
    DualSubgradInRangeAssumption A (twoCutDualModel f h A b xSeq vSeq gqHatSeq k) := by
  rw [← twoCutAugDualModel_zero_rho]
  exact dualSubgradInRange_twoCutAugDualModel hfeas
    (fun j ↦ by simpa only [twoCutAugDualModel_zero_rho] using hg j) k

end SubgradInRange

end Papers.arxiv_2511_14069
