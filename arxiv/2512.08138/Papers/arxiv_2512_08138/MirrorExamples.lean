module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2512_08138.MirrorMaps

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Mainstay Regularizers and Mirror Map Examples (`arXiv:2512.08138v1`)

This module instantiates the regularizer and mirror-map framework of
`Papers.«arxiv-2512.08138».MirrorMaps` on the mainstay geometries of Lotidis, Mertikopoulos,
Bambos, and Blanchet, *Robust equilibria in continuous games: From strategic to dynamic robustness*
(`arXiv:2512.08138v1`, Section 2.2), proved completely under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2512.08138».euclideanReg`, `euclideanRegularizer`,
  `mirrorMap_euclideanRegularizer`, `isMinOn_norm_sub_mirrorMap_euclideanRegularizer`,
  `isNonSteep_euclideanReg`: the quadratic regularizer `‖x‖ ^ 2 / 2`, its identification with the
  Euclidean metric projection `GameTheory.hilbertProjection`, and its non-steepness (`proxDom = X`).
* `Papers.«arxiv-2512.08138».simplexSet`, `intrinsicInterior_simplexSet`, `entropicReg`,
  `entropicRegularizer`, `logitMap`, `mirrorMap_entropicRegularizer`, `proxDom_entropicReg`,
  `isSteep_entropicReg`: the probability simplex in `EuclideanSpace ℝ A`, `1`-strong convexity of
  Gibbs negative entropy `∑ a, x a * log (x a)`, the logit / exponential-weights mirror map, and
  steepness (`proxDom = intrinsicInterior ℝ (simplexSet A)`).
* `Papers.«arxiv-2512.08138».strongConvexOn_Icc_mul_log`, `unitIntervalEntropicRegularizer`,
  `mirrorMap_unitIntervalEntropicRegularizer`, `strongConvexOn_Icc_neg_two_mul_sqrt`,
  `unitIntervalSqrtRegularizer`, `mirrorMap_unitIntervalSqrtRegularizer`: closed-form regularizers
  and mirror maps for `x * log x` (`1`-strongly convex) and `-2 * √x` (`(1 / 2)`-strongly convex)
  on `[0, 1]`.

## Source correspondence

* `ex:euclidean` (`Body/Prelims.tex:140-147`): `euclideanReg`, `euclideanRegularizer`,
  `mirrorMap_euclideanRegularizer`, `isMinOn_norm_sub_mirrorMap_euclideanRegularizer`,
  `isNonSteep_euclideanReg`.
* `ex:logit` (`Body/Prelims.tex:148-158`): `simplexSet`, `entropicReg`, `entropicRegularizer`,
  `logitMap`, `mirrorMap_entropicRegularizer`, `proxDom_entropicReg`, `isSteep_entropicReg`.
* Unit-interval entropic and square-root regularizers (`Body/Prelims.tex:120-158`, Section 5 /
  Appendix D examples): `unitIntervalEntropicRegularizer`,
  `mirrorMap_unitIntervalEntropicRegularizer`, `unitIntervalSqrtRegularizer`,
  `mirrorMap_unitIntervalSqrtRegularizer`.

## Formalization notes

None.
-/

public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2512_08138

/-! ### Euclidean regularizer and Euclidean projection -/

section EuclideanExample

section Normed

variable {F : Type*} [NormedAddCommGroup F]

/-- Quadratic Euclidean regularizer `euclideanReg x = ‖x‖ ^ 2 / 2`. -/
noncomputable def euclideanReg (x : F) : ℝ :=
  ‖x‖ ^ 2 / 2

/-- Definitional unfolding of `euclideanReg`. -/
theorem euclideanReg_def (x : F) : euclideanReg x = ‖x‖ ^ 2 / 2 := by
  rfl

/-- Simp evaluation of `euclideanReg`. -/
@[simp]
theorem euclideanReg_apply (x : F) : euclideanReg x = ‖x‖ ^ 2 / 2 := by
  rfl

/-- Global continuity of `euclideanReg`. -/
@[fun_prop]
theorem continuous_euclideanReg : Continuous (euclideanReg (F := F)) :=
  (continuous_norm.pow 2).div_const 2

end Normed

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `euclideanReg` is `1`-strongly convex on every convex set `X ⊆ F`. -/
theorem strongConvexOn_euclideanReg {X : Set F} (hX_conv : Convex ℝ X) :
    StrongConvexOn X 1 (euclideanReg (F := F)) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : F ↦ euclideanReg x - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    simp
    ring
  rw [heq]
  exact convexOn_const 0 hX_conv

/-- Every `x ∈ X` is a constrained subgradient of `euclideanReg` at itself:
`x ∈ regSubdiff X euclideanReg x`. -/
theorem self_mem_regSubdiff_euclideanReg {X : Set F} {x : F} (hx : x ∈ X) :
    x ∈ regSubdiff X euclideanReg x := by
  rw [mem_regSubdiff_iff]
  refine ⟨hx, fun x' _ ↦ ?_⟩
  simp only [euclideanReg_apply]
  have hsq : 0 ≤ ‖x' - x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm x x'] at hsq
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- `proxDom X euclideanReg = X` for every set `X ⊆ F`. -/
@[simp]
theorem proxDom_euclideanReg (X : Set F) : proxDom X (euclideanReg (F := F)) = X :=
  Set.Subset.antisymm (proxDom_subset X euclideanReg) fun x hx ↦
    mem_proxDom_iff.mpr ⟨hx, x, self_mem_regSubdiff_euclideanReg hx⟩

/-- The quadratic regularizer `euclideanReg` is non-steep (`IsNonSteep X euclideanReg`). -/
theorem isNonSteep_euclideanReg (X : Set F) : IsNonSteep X (euclideanReg (F := F)) :=
  isNonSteep_iff.mpr (proxDom_euclideanReg X)

/-- Bundled `Regularizer F X` for `euclideanReg` on any nonempty compact convex `X ⊆ F`. -/
noncomputable def euclideanRegularizer {X : Set F} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) : Regularizer F X where
  toFun := euclideanReg
  modulus := 1
  modulus_pos := zero_lt_one
  nonempty := hX_ne
  isCompact := hX_comp
  continuousOn := continuous_euclideanReg.continuousOn
  strongConvexOn := strongConvexOn_euclideanReg hX_conv

/-- Evaluation of `euclideanRegularizer`. -/
@[simp]
theorem euclideanRegularizer_apply {X : Set F} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (x : F) :
    euclideanRegularizer hX_ne hX_comp hX_conv x = ‖x‖ ^ 2 / 2 := by
  rfl

/-- The mirror map induced by `euclideanRegularizer` coincides with the Euclidean metric projection
`GameTheory.hilbertProjection`. -/
theorem mirrorMap_euclideanRegularizer {X : Set F} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (y : F) :
    (euclideanRegularizer hX_ne hX_comp hX_conv).mirrorMap y =
      GameTheory.hilbertProjection X hX_ne hX_comp.isComplete hX_conv y := by
  symm
  rw [(euclideanRegularizer hX_ne hX_comp hX_conv).mirrorMap_eq_iff_mem_regSubdiff,
    mem_regSubdiff_iff]
  set p := GameTheory.hilbertProjection X hX_ne hX_comp.isComplete hX_conv y
  refine ⟨GameTheory.hilbertProjection_mem X hX_ne hX_comp.isComplete hX_conv y, fun x' hx' ↦ ?_⟩
  have hvi : ⟪y - p, x' - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hX_ne hX_comp.isComplete hX_conv y hx'
  have hsq : 0 ≤ ‖x' - p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  rw [inner_sub_left] at hvi
  have hp : ⟪p, x' - p⟫_ℝ = ⟪x', p⟫_ℝ - ‖p‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  simp only [euclideanRegularizer_apply]
  linarith

/-- Distance-minimization characterization (`argmin_{x ∈ X} ‖y - x‖`) of the Euclidean mirror
map. -/
theorem isMinOn_norm_sub_mirrorMap_euclideanRegularizer {X : Set F} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (y : F) :
    IsMinOn (fun x ↦ ‖y - x‖) X ((euclideanRegularizer hX_ne hX_comp hX_conv).mirrorMap y) := by
  rw [mirrorMap_euclideanRegularizer, isMinOn_iff]
  intro x hx
  rw [GameTheory.norm_sub_hilbertProjection_eq_iInf]
  have hbdd : BddBelow (Set.range fun w : ↥X ↦ ‖y - w.1‖) :=
    ⟨0, Set.forall_mem_range.mpr fun w ↦ norm_nonneg _⟩
  exact ciInf_le hbdd ⟨x, hx⟩

end EuclideanExample

/-! ### Entropic regularizer and logit map on the simplex -/

section SimplexEntropicExample

private lemma continuous_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma convexOn_sum_finset {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {ι : Type*} (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc ∑ i ∈ t, f i (a • x + b • y)
      ≤ ∑ i ∈ t, (a * f i x + b * f i y) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simpa [smul_eq_mul] using (hf i hi).2 hx hy ha hb hab
    _ = a • ∑ i ∈ t, f i x + b • ∑ i ∈ t, f i y := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]

/-- `1`-strong convexity of `t ↦ t * Real.log t` on the unit interval `Set.Icc (0 : ℝ) 1`. -/
theorem strongConvexOn_Icc_mul_log :
    StrongConvexOn (Set.Icc (0 : ℝ) 1) 1 (fun t : ℝ ↦ t * Real.log t) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun t : ℝ ↦ t * Real.log t - 1 / (2 : ℝ) * ‖t‖ ^ 2) =
        fun t : ℝ ↦ t * Real.log t - (1 / 2 : ℝ) * t ^ 2 := by
    ext t
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  set g : ℝ → ℝ := fun t ↦ t * Real.log t - (1 / 2 : ℝ) * t ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (Real.continuous_mul_log.sub (continuous_const.mul (continuous_pow 2))).continuousOn
  have hg_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt g (Real.log t + 1 - t) t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    exact (Real.hasDerivAt_mul_log ht).sub hpow
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro t ht
    exact (hg_deriv t ht.1.ne').differentiableAt.differentiableWithinAt
  have hg_deriv2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv g) (t⁻¹ - 1) t := by
    intro t ht
    have hev : deriv g =ᶠ[𝓝 t] fun s ↦ Real.log s + 1 - s := by
      filter_upwards [eventually_ne_nhds ht.1.ne'] with s hs
      exact (hg_deriv s hs).deriv
    exact (((Real.hasDerivAt_log ht.1.ne').add_const 1).sub
      (hasDerivAt_id t)).congr_of_eventuallyEq hev
  have hg_diff2 : DifferentiableOn ℝ (deriv g) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro t ht
    exact (hg_deriv2 t ht).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hg_cont hg_diff hg_diff2 ?_
  rw [interior_Icc]
  intro t ht
  change 0 ≤ deriv (deriv g) t
  rw [(hg_deriv2 t ht).deriv]
  have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2.le
  linarith

/-- Probability simplex `simplexSet A = {x : EuclideanSpace ℝ A | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}`
in `EuclideanSpace ℝ A`. -/
def simplexSet (A : Type*) [Fintype A] : Set (EuclideanSpace ℝ A) :=
  {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

/-- Definitional unfolding of `simplexSet`. -/
theorem simplexSet_def (A : Type*) [Fintype A] :
    simplexSet A = {x : EuclideanSpace ℝ A | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1} := by
  rfl

variable {A : Type*} [Fintype A]

/-- Membership characterization for `simplexSet A`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {x : EuclideanSpace ℝ A} :
    x ∈ simplexSet A ↔ (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 := by
  rfl

/-- Every coordinate of `x ∈ simplexSet A` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_simplexSet {x : EuclideanSpace ℝ A} (hx : x ∈ simplexSet A) (a : A) :
    x a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.1 a, hx.2 ▸ Finset.single_le_sum (fun b _ ↦ hx.1 b) (Finset.mem_univ a)⟩

/-- `simplexSet A` is nonempty whenever `A` is nonempty. -/
theorem simplexSet_nonempty [Nonempty A] : (simplexSet A).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹), fun _ ↦ by positivity, ?_⟩
  have hpos : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos

/-- Convexity of `simplexSet A`. -/
theorem convex_simplexSet : Convex ℝ (simplexSet A) := by
  intro x hx y hy c d hc hd hcd
  refine ⟨fun a ↦ add_nonneg (mul_nonneg hc (hx.1 a)) (mul_nonneg hd (hy.1 a)), ?_⟩
  calc ∑ a, (c • x + d • y) a = c * ∑ a, x a + d * ∑ a, y a := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 := by rw [hx.2, hy.2]; linarith

/-- Closedness of `simplexSet A`. -/
theorem isClosed_simplexSet : IsClosed (simplexSet A) := by
  have hcoord : ∀ a : A, Continuous (fun x : EuclideanSpace ℝ A ↦ x a) :=
    fun a ↦ (continuous_apply a).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).continuous
  have heq : simplexSet A =
      (⋂ a : A, {x : EuclideanSpace ℝ A | 0 ≤ x a}) ∩ {x : EuclideanSpace ℝ A | ∑ a, x a = 1} := by
    ext x
    simp [simplexSet_def]
  rw [heq]
  exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (hcoord a)).inter
    (isClosed_eq (continuous_sum_finset _ fun a _ ↦ hcoord a) continuous_const)

/-- Compactness of `simplexSet A` in `EuclideanSpace ℝ A`. -/
theorem isCompact_simplexSet : IsCompact (simplexSet A) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ A) 1).of_isClosed_subset isClosed_simplexSet ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ a, ‖x a‖ ^ 2 = ∑ a, (x a) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ a, x a := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have ha := mem_Icc_of_mem_simplexSet hx a
          nlinarith [ha.1, ha.2]
      _ = 1 := hx.2
  nlinarith [norm_nonneg x]

/-- Relative interior of `simplexSet A`: `intrinsicInterior ℝ (simplexSet A)` consists of all
strictly positive probability distributions `{x ∈ simplexSet A | ∀ a, 0 < x a}`. -/
theorem intrinsicInterior_simplexSet :
    intrinsicInterior ℝ (simplexSet A) = {x ∈ simplexSet A | ∀ a, 0 < x a} := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · have hemp : simplexSet A = ∅ := by
      ext x
      simp [simplexSet_def]
    simp [hemp]
  · have hcoord : ∀ a : A, Continuous (fun x : EuclideanSpace ℝ A ↦ x a) :=
      fun a ↦ (continuous_apply a).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).continuous
    let f : EuclideanSpace ℝ A →ₗ[ℝ] ℝ :=
      ∑ a : A, (LinearMap.proj a).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).toLinearMap
    have hf_apply : ∀ y : EuclideanSpace ℝ A, f y = ∑ a, y a := by
      intro y
      simp [f, LinearMap.sum_apply]
    have haff : (affineSpan ℝ (simplexSet A) : Set (EuclideanSpace ℝ A)) =
        {y : EuclideanSpace ℝ A | ∑ a, y a = 1} := by
      refine Set.Subset.antisymm ?_ ?_
      · let x₀ := (simplexSet_nonempty (A := A)).some
        have hx₀ : f x₀ = 1 := by
          rw [hf_apply]
          exact (simplexSet_nonempty (A := A)).some_mem.2
        let H : AffineSubspace ℝ (EuclideanSpace ℝ A) := AffineSubspace.mk' x₀ f.ker
        have hH : (H : Set (EuclideanSpace ℝ A)) = {y | ∑ a, y a = 1} := by
          ext y
          change y -ᵥ x₀ ∈ f.ker ↔ ∑ a, y a = 1
          rw [vsub_eq_sub, LinearMap.mem_ker, map_sub, hx₀, hf_apply, sub_eq_zero]
        rw [← hH]
        exact SetLike.coe_subset_coe.mpr (affineSpan_le.mpr (by rw [hH]; exact fun _ hx ↦ hx.2))
      · intro y hy
        have hysum : ∑ a, y.ofLp a = 1 := hy
        let p : A → EuclideanSpace ℝ A := fun a ↦ PiLp.single 2 a (1 : ℝ)
        have hp : Set.range p ⊆ simplexSet A := by
          rintro _ ⟨a, rfl⟩
          refine ⟨fun b ↦ ?_, ?_⟩
          · simp only [p, PiLp.single_apply]
            split_ifs <;> norm_num
          · simp [p, PiLp.single_apply]
        have hcomb : Finset.univ.affineCombination ℝ p y.ofLp = y := by
          rw [Finset.affineCombination_eq_linear_combination Finset.univ p y.ofLp hysum]
          ext b
          change (∑ a, y.ofLp a • p a) b = y b
          simp [p, Pi.single_apply]
        rw [← hcomb]
        exact affineSpan_mono ℝ hp (affineCombination_mem_affineSpan hysum p)
    ext x
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    change (x ∈ (affineSpan ℝ (simplexSet A) : Set (EuclideanSpace ℝ A)) ∧
        ∀ᶠ y in 𝓝 x, y ∈ (affineSpan ℝ (simplexSet A) : Set (EuclideanSpace ℝ A)) →
          y ∈ simplexSet A) ↔
      x ∈ simplexSet A ∧ ∀ a, 0 < x a
    rw [haff]
    refine ⟨fun ⟨hxsum, hev⟩ ↦ ?_, fun ⟨hx, hpos⟩ ↦ ⟨hx.2, ?_⟩⟩
    · have hxmem : x ∈ simplexSet A := hev.self_of_nhds hxsum
      refine ⟨hxmem, fun a₀ ↦ (hxmem.1 a₀).lt_of_ne' fun ha₀ ↦ ?_⟩
      have hex : ∃ b : A, 0 < x b := by
        by_contra! hall
        have hle : ∑ b, x b ≤ 0 := Finset.sum_nonpos fun b _ ↦ hall b
        linarith [hxmem.2]
      obtain ⟨b, hxb⟩ := hex
      have hba : b ≠ a₀ := fun h ↦ by linarith [h ▸ hxb]
      let dir : EuclideanSpace ℝ A :=
        PiLp.single 2 b (1 : ℝ) - PiLp.single 2 a₀ (1 : ℝ)
      have hcont_fun : Continuous (fun ε : ℝ ↦ x + ε • dir) := by fun_prop
      have hcont : Filter.Tendsto (fun ε : ℝ ↦ x + ε • dir) (𝓝 0) (𝓝 x) := by
        simpa using hcont_fun.tendsto 0
      obtain ⟨ε, hε_mem, hε_pos⟩ :=
        (((hcont.eventually hev).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      have hsum_dir : ∑ a, (x + ε • dir) a = 1 := by
        calc ∑ a, (x + ε • dir) a = ∑ a, x a + ε * ∑ a, dir a := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 1 := by
              simp [dir, Finset.sum_sub_distrib, PiLp.single_apply, hxmem.2]
      have hy_mem : x + ε • dir ∈ simplexSet A := hε_mem hsum_dir
      have hy_coord : 0 ≤ (x + ε • dir) a₀ := hy_mem.1 a₀
      have hval : (x + ε • dir) a₀ = -ε := by
        simp [dir, ha₀, hba.symm]
      linarith [Set.mem_Ioi.mp hε_pos]
    · have hev_pos : ∀ᶠ y in 𝓝 x, ∀ a, 0 < y a :=
        Filter.eventually_all.mpr fun a ↦ (hcoord a).continuousAt.eventually (lt_mem_nhds (hpos a))
      filter_upwards [hev_pos] with y hy hysum
      exact ⟨fun a ↦ (hy a).le, hysum⟩

/-- Entropic regularizer `entropicReg x = ∑ a, x a * Real.log (x a)` on `EuclideanSpace ℝ A`. -/
noncomputable def entropicReg (x : EuclideanSpace ℝ A) : ℝ :=
  ∑ a, x a * Real.log (x a)

/-- Definitional unfolding of `entropicReg`. -/
theorem entropicReg_def (x : EuclideanSpace ℝ A) :
    entropicReg x = ∑ a, x a * Real.log (x a) := by
  rfl

/-- Simp evaluation of `entropicReg`. -/
@[simp]
theorem entropicReg_apply (x : EuclideanSpace ℝ A) :
    entropicReg x = ∑ a, x a * Real.log (x a) := by
  rfl

/-- Global continuity of `entropicReg`. -/
@[fun_prop]
theorem continuous_entropicReg : Continuous (entropicReg (A := A)) :=
  continuous_sum_finset _ fun a _ ↦
    Real.continuous_mul_log.comp
      ((continuous_apply a).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).continuous)

/-- `1`-strong convexity of `entropicReg` on `simplexSet A`. -/
theorem strongConvexOn_entropicReg :
    StrongConvexOn (simplexSet A) 1 (entropicReg (A := A)) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun x : EuclideanSpace ℝ A ↦ entropicReg x - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ A ↦ ∑ a, (x a * Real.log (x a) - 1 / (2 : ℝ) * ‖x a‖ ^ 2) := by
    ext x
    rw [entropicReg_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [heq]
  have h1d := strongConvexOn_iff_convex.mp strongConvexOn_Icc_mul_log
  refine convexOn_sum_finset convex_simplexSet Finset.univ fun a _ ↦ ?_
  let proj : EuclideanSpace ℝ A →ₗ[ℝ] ℝ :=
    (LinearMap.proj a).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).toLinearMap
  have hcomp : ConvexOn ℝ (proj ⁻¹' Set.Icc 0 1)
      ((fun t : ℝ ↦ t * Real.log t - 1 / (2 : ℝ) * ‖t‖ ^ 2) ∘ proj) :=
    h1d.comp_linearMap proj
  exact hcomp.subset (fun x hx ↦ mem_Icc_of_mem_simplexSet hx a) convex_simplexSet

/-- Bundled `Regularizer` for `entropicReg` on `simplexSet A` for `[Nonempty A]`. -/
noncomputable def entropicRegularizer [Nonempty A] :
    Regularizer (EuclideanSpace ℝ A) (simplexSet A) where
  toFun := entropicReg
  modulus := 1
  modulus_pos := zero_lt_one
  nonempty := simplexSet_nonempty
  isCompact := isCompact_simplexSet
  continuousOn := continuous_entropicReg.continuousOn
  strongConvexOn := strongConvexOn_entropicReg

/-- Evaluation of `entropicRegularizer`. -/
@[simp]
theorem entropicRegularizer_apply [Nonempty A] (x : EuclideanSpace ℝ A) :
    entropicRegularizer x = ∑ a, x a * Real.log (x a) := by
  rfl

/-- Logit (exponential-weights) choice map `logitMap y a = exp (y a) / ∑ b, exp (y b)`. -/
noncomputable def logitMap (y : EuclideanSpace ℝ A) : EuclideanSpace ℝ A :=
  WithLp.toLp 2 fun a ↦ Real.exp (y a) / ∑ b, Real.exp (y b)

/-- Definitional unfolding of `logitMap`. -/
theorem logitMap_def (y : EuclideanSpace ℝ A) :
    logitMap y = WithLp.toLp 2 (fun a ↦ Real.exp (y a) / ∑ b, Real.exp (y b)) := by
  rfl

/-- Coordinate evaluation of `logitMap`. -/
@[simp]
theorem logitMap_apply (y : EuclideanSpace ℝ A) (a : A) :
    logitMap y a = Real.exp (y a) / ∑ b, Real.exp (y b) := by
  rfl

/-- Strict positivity of every coordinate of `logitMap y` when `A` is nonempty. -/
theorem logitMap_pos [Nonempty A] (y : EuclideanSpace ℝ A) (a : A) : 0 < logitMap y a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun b _ ↦ Real.exp_pos (y b)) Finset.univ_nonempty)

/-- `logitMap y` belongs to `simplexSet A` when `A` is nonempty. -/
theorem logitMap_mem_simplexSet [Nonempty A] (y : EuclideanSpace ℝ A) :
    logitMap y ∈ simplexSet A := by
  have hZ : 0 < ∑ b, Real.exp (y b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos (y b)) Finset.univ_nonempty
  refine ⟨fun a ↦ (logitMap_pos y a).le, ?_⟩
  simp only [logitMap_apply, ← Finset.sum_div]
  exact div_self hZ.ne'

private lemma sub_le_mul_log_sub {u p : ℝ} (hu : 0 ≤ u) (hp : 0 < p) :
    u - p ≤ u * Real.log u - u * Real.log p := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · linarith
  · have h1 := Real.self_sub_one_le_mul_log (div_nonneg hu_pos.le hp.le)
    have hmul := mul_le_mul_of_nonneg_left h1 hp.le
    have hdiv : p * (u / p - 1) = u - p := by field_simp [hp.ne']
    have hlog : p * (u / p * Real.log (u / p)) = u * Real.log u - u * Real.log p := by
      rw [Real.log_div hu_pos.ne' hp.ne']
      field_simp [hp.ne']
    linarith

/-- The mirror map of `entropicRegularizer` on `simplexSet A` is the logit map `logitMap`. -/
theorem mirrorMap_entropicRegularizer [Nonempty A] (y : EuclideanSpace ℝ A) :
    entropicRegularizer.mirrorMap y = logitMap y := by
  symm
  rw [entropicRegularizer.mirrorMap_eq_iff_mem_regSubdiff, mem_regSubdiff_iff]
  set p := logitMap y
  have hp_mem : p ∈ simplexSet A := logitMap_mem_simplexSet y
  have hZ : 0 < ∑ b, Real.exp (y b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos (y b)) Finset.univ_nonempty
  refine ⟨hp_mem, fun x hx ↦ ?_⟩
  have hlog_p : ∀ a : A, Real.log (p a) = y a - Real.log (∑ b, Real.exp (y b)) := fun a ↦ by
    simp only [p, logitMap_apply]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hkl : ∑ a, x a * Real.log (p a) ≤ ∑ a, x a * Real.log (x a) := by
    have hsum : ∑ a, (x a - p a) ≤ ∑ a, (x a * Real.log (x a) - x a * Real.log (p a)) :=
      Finset.sum_le_sum fun a _ ↦ sub_le_mul_log_sub (hx.1 a) (logitMap_pos y a)
    simp only [Finset.sum_sub_distrib, hx.2, hp_mem.2, sub_self] at hsum
    linarith
  have hlhs :
      entropicReg p + ⟪y, x - p⟫_ℝ = ∑ a, x a * Real.log (p a) := by
    simp only [entropicReg_def, PiLp.inner_apply, hlog_p]
    have hp_sum : ∑ a, p a * (y a - Real.log (∑ b, Real.exp (y b))) =
        (∑ a, p a * y a) - (∑ a, p a) * Real.log (∑ b, Real.exp (y b)) := by
      simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have hx_sum : ∑ a, x a * (y a - Real.log (∑ b, Real.exp (y b))) =
        (∑ a, x a * y a) - (∑ a, x a) * Real.log (∑ b, Real.exp (y b)) := by
      simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have hinner : ∑ a, ⟪y a, (x - p) a⟫_ℝ = (∑ a, x a * y a) - ∑ a, p a * y a := by
      calc ∑ a, ⟪y a, (x - p) a⟫_ℝ = ∑ a, (x a * y a - p a * y a) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [RCLike.inner_apply, conj_trivial]
            change (x a - p a) * y a = x a * y a - p a * y a
            ring
        _ = (∑ a, x a * y a) - ∑ a, p a * y a := Finset.sum_sub_distrib _ _
    rw [hp_sum, hx_sum, hinner, hp_mem.2, hx.2]
    ring
  change entropicReg p + ⟪y, x - p⟫_ℝ ≤ entropicReg x
  rw [hlhs]
  exact hkl

/-- The domain of subdifferentiability of `entropicReg` on `simplexSet A` is the set of strictly
positive probability vectors `{x ∈ simplexSet A | ∀ a, 0 < x a}`. -/
theorem proxDom_entropicReg :
    proxDom (simplexSet A) (entropicReg (A := A)) = {x ∈ simplexSet A | ∀ a, 0 < x a} := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have hemp : simplexSet A = ∅ := by ext x; simp [simplexSet_def]
    rw [hemp, proxDom_def]
    simp
  · change proxDom (simplexSet A) (entropicRegularizer (A := A)) = _
    rw [← entropicRegularizer.range_mirrorMap_eq_proxDom]
    ext x
    simp only [Set.mem_range, mirrorMap_entropicRegularizer, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hx, hpos⟩ ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨logitMap_mem_simplexSet y, logitMap_pos y⟩
    · refine ⟨WithLp.toLp 2 (fun a ↦ Real.log (x a)), ?_⟩
      ext a
      have hexp : ∑ b, Real.exp (Real.log (x b)) = 1 := by
        calc ∑ b, Real.exp (Real.log (x b)) = ∑ b, x b :=
              Finset.sum_congr rfl fun b _ ↦ Real.exp_log (hpos b)
          _ = 1 := hx.2
      change Real.exp (Real.log (x a)) / ∑ b, Real.exp (Real.log (x b)) = x a
      rw [Real.exp_log (hpos a), hexp, div_one]

/-- Steepness of the entropic regularizer on the probability simplex:
`IsSteep (simplexSet A) entropicReg`. -/
theorem isSteep_entropicReg : IsSteep (simplexSet A) (entropicReg (A := A)) := by
  rw [isSteep_iff, proxDom_entropicReg, intrinsicInterior_simplexSet]

end SimplexEntropicExample

/-! ### Unit-interval regularizers (`x * log x` and `-2 * √x` on `[0, 1]`) -/

section UnitIntervalExamples

/-- Bundled `Regularizer ℝ (Set.Icc 0 1)` for `x ↦ x * Real.log x` on `[0, 1]`. -/
noncomputable def unitIntervalEntropicRegularizer : Regularizer ℝ (Set.Icc (0 : ℝ) 1) where
  toFun x := x * Real.log x
  modulus := 1
  modulus_pos := zero_lt_one
  nonempty := ⟨0, by norm_num⟩
  isCompact := isCompact_Icc
  continuousOn := Real.continuous_mul_log.continuousOn
  strongConvexOn := strongConvexOn_Icc_mul_log

/-- Evaluation of `unitIntervalEntropicRegularizer`. -/
@[simp]
theorem unitIntervalEntropicRegularizer_apply (x : ℝ) :
    unitIntervalEntropicRegularizer x = x * Real.log x := by
  rfl

/-- Closed-form mirror map for `x ↦ x * Real.log x` on `[0, 1]`:
`Q(y) = if y ≤ 1 then Real.exp (y - 1) else 1`. -/
theorem mirrorMap_unitIntervalEntropicRegularizer (y : ℝ) :
    unitIntervalEntropicRegularizer.mirrorMap y =
      if y ≤ 1 then Real.exp (y - 1) else 1 := by
  symm
  rw [unitIntervalEntropicRegularizer.mirrorMap_eq_iff_mem_regSubdiff, mem_regSubdiff_iff]
  split_ifs with hy
  · set p := Real.exp (y - 1)
    have hp_pos : 0 < p := Real.exp_pos _
    have hp_le : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨⟨hp_pos.le, hp_le⟩, fun x hx ↦ ?_⟩
    have hsub := sub_le_mul_log_sub hx.1 hp_pos
    have hlogp : Real.log p = y - 1 := Real.log_exp _
    simp only [unitIntervalEntropicRegularizer_apply, RCLike.inner_apply, conj_trivial]
    rw [hlogp] at hsub ⊢
    nlinarith
  · push Not at hy
    refine ⟨⟨by norm_num, le_rfl⟩, fun x hx ↦ ?_⟩
    have h1 := Real.self_sub_one_le_mul_log hx.1
    simp only [unitIntervalEntropicRegularizer_apply, Real.log_one, mul_zero, zero_add,
      RCLike.inner_apply, conj_trivial]
    have hx1 : x - 1 ≤ 0 := by linarith [hx.2]
    nlinarith

/-- `(1 / 2)`-strong convexity of `x ↦ -2 * Real.sqrt x` on `[0, 1]`. -/
theorem strongConvexOn_Icc_neg_two_mul_sqrt :
    StrongConvexOn (Set.Icc (0 : ℝ) 1) (1 / 2) (fun x : ℝ ↦ -2 * Real.sqrt x) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun x : ℝ ↦ -2 * Real.sqrt x - (1 / 2 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun x : ℝ ↦ -2 * Real.sqrt x - (1 / 4 : ℝ) * x ^ 2 := by
    ext x
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  set g : ℝ → ℝ := fun x ↦ -2 * Real.sqrt x - (1 / 4 : ℝ) * x ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_const.mul Real.continuous_sqrt).sub
      (continuous_const.mul (continuous_pow 2))).continuousOn
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (-(Real.sqrt x)⁻¹ - (1 / 2 : ℝ) * x) x := by
    intro x hx
    have hsqrt : HasDerivAt (fun s : ℝ ↦ -2 * Real.sqrt s) (-(Real.sqrt x)⁻¹) x := by
      convert (Real.hasDerivAt_sqrt hx.ne').const_mul (-2 : ℝ) using 1
      rw [one_div, mul_inv]
      ring
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ) using 1
      ring
    exact hsqrt.sub hpow
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro x hx
    exact (hg_deriv x hx.1).differentiableAt.differentiableWithinAt
  have hg_deriv2 :
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (deriv g) ((2 * x * Real.sqrt x)⁻¹ - 1 / 2) x := by
    intro x hx
    have hev : deriv g =ᶠ[𝓝 x] fun s ↦ -(Real.sqrt s)⁻¹ - (1 / 2 : ℝ) * s := by
      filter_upwards [lt_mem_nhds hx.1] with s hs
      exact (hg_deriv s hs).deriv
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hd_inv : HasDerivAt (fun s : ℝ ↦ -(Real.sqrt s)⁻¹) ((2 * x * Real.sqrt x)⁻¹) x := by
      convert ((Real.hasDerivAt_sqrt hx.1.ne').inv hs_pos.ne').neg using 1
      rw [Real.sq_sqrt hx.1.le]
      ring
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    exact (hd_inv.sub hd_lin).congr_of_eventuallyEq hev
  have hg_diff2 : DifferentiableOn ℝ (deriv g) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro x hx
    exact (hg_deriv2 x hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hg_cont hg_diff hg_diff2 ?_
  rw [interior_Icc]
  intro x hx
  change 0 ≤ deriv (deriv g) x
  rw [(hg_deriv2 x hx).deriv]
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hs_lt : Real.sqrt x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  have hprod_pos : 0 < 2 * x * Real.sqrt x := mul_pos (mul_pos two_pos hx.1) hs_pos
  have hprod_lt : 2 * x * Real.sqrt x ≤ 2 := by nlinarith [hx.1, hx.2, hs_pos, hs_lt]
  have hge : (2 : ℝ)⁻¹ ≤ (2 * x * Real.sqrt x)⁻¹ :=
    inv_anti₀ hprod_pos hprod_lt
  linarith

/-- Bundled `Regularizer ℝ (Set.Icc 0 1)` for `x ↦ -2 * Real.sqrt x` on `[0, 1]`. -/
noncomputable def unitIntervalSqrtRegularizer : Regularizer ℝ (Set.Icc (0 : ℝ) 1) where
  toFun x := -2 * Real.sqrt x
  modulus := 1 / 2
  modulus_pos := by norm_num
  nonempty := ⟨0, by norm_num⟩
  isCompact := isCompact_Icc
  continuousOn := (continuous_const.mul Real.continuous_sqrt).continuousOn
  strongConvexOn := strongConvexOn_Icc_neg_two_mul_sqrt

/-- Evaluation of `unitIntervalSqrtRegularizer`. -/
@[simp]
theorem unitIntervalSqrtRegularizer_apply (x : ℝ) :
    unitIntervalSqrtRegularizer x = -2 * Real.sqrt x := by
  rfl

/-- Closed-form mirror map for `x ↦ -2 * Real.sqrt x` on `[0, 1]`:
`Q(y) = if y ≤ -1 then (-y)⁻¹ ^ 2 else 1`. -/
theorem mirrorMap_unitIntervalSqrtRegularizer (y : ℝ) :
    unitIntervalSqrtRegularizer.mirrorMap y =
      if y ≤ -1 then (-y)⁻¹ ^ 2 else 1 := by
  symm
  rw [unitIntervalSqrtRegularizer.mirrorMap_eq_iff_mem_regSubdiff, mem_regSubdiff_iff]
  split_ifs with hy
  · have hny_ge : 1 ≤ -y := by linarith
    have hny_pos : 0 < -y := by linarith
    have hy_ne : y ≠ 0 := by linarith
    have hinv_pos : 0 < (-y)⁻¹ := inv_pos.mpr hny_pos
    have hinv_le : (-y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hny_ge
    refine ⟨⟨sq_nonneg _, by nlinarith⟩, fun x hx ↦ ?_⟩
    have hsqrt_p : Real.sqrt ((-y)⁻¹ ^ 2) = (-y)⁻¹ := Real.sqrt_sq hinv_pos.le
    have hsq : 0 ≤ (Real.sqrt x - (-y)⁻¹) ^ 2 := sq_nonneg _
    have hsq_x : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1
    simp only [unitIntervalSqrtRegularizer_apply, hsqrt_p, RCLike.inner_apply, conj_trivial]
    have hident : (x - (-y)⁻¹ ^ 2) * y = -((-y) * x) + (-y)⁻¹ := by
      field_simp [hy_ne]
      ring
    have hmul : 0 ≤ (-y) * (Real.sqrt x - (-y)⁻¹) ^ 2 := mul_nonneg hny_pos.le hsq
    have hexp : (-y) * (Real.sqrt x - (-y)⁻¹) ^ 2 = (-y) * x - 2 * Real.sqrt x + (-y)⁻¹ := by
      calc (-y) * (Real.sqrt x - (-y)⁻¹) ^ 2
          = (-y) * (Real.sqrt x ^ 2 - 2 * Real.sqrt x * (-y)⁻¹ + (-y)⁻¹ ^ 2) := by ring
        _ = (-y) * (x - 2 * Real.sqrt x * (-y)⁻¹ + (-y)⁻¹ ^ 2) := by rw [hsq_x]
        _ = (-y) * x - 2 * Real.sqrt x + (-y)⁻¹ := by
            field_simp [hy_ne]
            ring
    linarith
  · push Not at hy
    refine ⟨⟨by norm_num, le_rfl⟩, fun x hx ↦ ?_⟩
    have hsq : 0 ≤ (Real.sqrt x - 1) ^ 2 := sq_nonneg _
    have hsq_x : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1
    have hx1 : x - 1 ≤ 0 := by linarith [hx.2]
    simp only [unitIntervalSqrtRegularizer_apply, Real.sqrt_one, mul_one,
      RCLike.inner_apply, conj_trivial]
    nlinarith

end UnitIntervalExamples

end Papers.arxiv_2512_08138
