module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Duan, Yi Guo, Jack Yang, Ming Yin,
   "Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping",
   arXiv:2505.04815 (v1), https://arxiv.org/abs/2505.04815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04815.Defs
public import Papers.arxiv_2505_04815.SymmetryAndCross
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Induced Non-Injective Cross Maps, Fundamental-Domain Segmentation, and Joint Witness

Formalization of the main non-injectivity proposition for order-two rotation-symmetric dynamical
systems, fundamental-domain segmentation for convergent cross mapping, score aggregation, and a
concrete three-dimensional warped-circle flow witness under standard Lean axioms.

## Main declarations

* `inducedAttractorHomeomorph`, `inducedCrossMap`: canonical induced homeomorphism and cross-map
  between reconstructed shadow manifolds.
* `proposition1_induced_map`, `proposition1_delay_induced_map`, `proposition1_two_to_one_fibers`:
  continuity, surjectivity, non-injectivity (and absence of a left-inverse homeomorphism), diagram
  commutativity, and exact two-to-one fiber characterization for axial-rotation-equivariant flows.
* `timeSetPrimary`, `timeSetReflected`, `disjoint_timeSetPrimary_timeSetReflected`,
  `union_timeSetPrimary_timeSetReflected_eq_univ`: primary and reflected time-index partition sets.
* `isFundamentalDomain_image_of_oddParity`, `isFundamentalDomain_pullback_of_oddParity`,
  `bijOn_evenParity_of_twoToOne_fundamentalDomain`, `sccm_segmented_bijection`,
  `sccm_segmented_homeomorph`: pullback of inversion-symmetric fundamental domains and recovery of
  bijective and homeomorphic cross-maps on each segmented branch.
* `sccmCombineScore`, `sccmRequiresSegmentation`: score averaging and symmetry-detection criterion.
* `warpedCircleFlow`, `warpedCircle`, `warpedCircleHalf`, `proposition1_and_sccm_joint_witness`:
  smooth three-dimensional equivariant flow simultaneously instantiating the main proposition and
  fundamental-domain segmentation theorems.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace Papers.arxiv_2505_04815

/-! ### 1. Induced Cross-Maps and Non-Injectivity under Axial Half-Turn Symmetry -/

section MainProposition

section InducedMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The induced homeomorphism `F_xi⁻¹ ⬝ f' : M_xi ≃ₜ A_xn` transporting points from the odd-parity
shadow manifold to the invariant-variable attractor via the bidirectional coupling `f'`. -/
def inducedAttractorHomeomorph {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) : M_xi ≃ₜ A_xn :=
  F_xi.symm.trans f'

theorem inducedAttractorHomeomorph_def {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) :
    inducedAttractorHomeomorph f' F_xi = F_xi.symm.trans f' := (rfl)

@[simp]
theorem inducedAttractorHomeomorph_apply {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) (y : M_xi) :
    inducedAttractorHomeomorph f' F_xi y = f' (F_xi.symm y) := (rfl)

theorem inducedAttractorHomeomorph_apply_self {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) (x : A_xixn) :
    inducedAttractorHomeomorph f' F_xi (F_xi x) = f' x := by simp

/-- The induced cross-map `F_xn ∘ f' ∘ F_xi⁻¹` from the shadow manifold `M_xi` onto the image
`F_xn '' A_xn`. -/
def inducedCrossMap {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) (F_xn : X → Y) :
    M_xi → ↥(F_xn '' A_xn) :=
  fun y ↦
    ⟨F_xn (inducedAttractorHomeomorph f' F_xi y).1,
      ⟨(inducedAttractorHomeomorph f' F_xi y).1,
        (inducedAttractorHomeomorph f' F_xi y).2, rfl⟩⟩

theorem inducedCrossMap_def {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) (F_xn : X → Y) :
    inducedCrossMap f' F_xi F_xn = fun y ↦
      ⟨F_xn (inducedAttractorHomeomorph f' F_xi y).1,
        ⟨(inducedAttractorHomeomorph f' F_xi y).1,
          (inducedAttractorHomeomorph f' F_xi y).2, rfl⟩⟩ := (rfl)

@[simp]
theorem inducedCrossMap_coe_apply {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) (F_xn : X → Y) (y : M_xi) :
    (inducedCrossMap f' F_xi F_xn y : Y) = F_xn (inducedAttractorHomeomorph f' F_xi y).1 := (rfl)

theorem inducedCrossMap_coe_apply_self {A_xixn A_xn : Set X} {M_xi : Set Y}
    (f' : A_xixn ≃ₜ A_xn) (F_xi : A_xixn ≃ₜ M_xi) (F_xn : X → Y) (x : A_xixn) :
    (inducedCrossMap f' F_xi F_xn (F_xi x) : Y) = F_xn (f' x).1 := by simp

private theorem inducedCrossMap_properties {A_xixn A_xn : Set X}
    (F_xi_raw F_xn_raw : X → Y) (f' : A_xixn ≃ₜ A_xn)
    (F_xi : A_xixn ≃ₜ ↥(F_xi_raw '' A_xixn))
    (hF_xi : ∀ x : A_xixn, (F_xi x : Y) = F_xi_raw x.1)
    (hcont_xn : ContinuousOn F_xn_raw A_xn)
    (hnotinj_xn : ¬ Set.InjOn F_xn_raw A_xn) :
    let f_tilde := inducedAttractorHomeomorph f' F_xi
    let π := inducedCrossMap f' F_xi F_xn_raw
    Continuous π ∧
    Function.Surjective π ∧
    ¬ Function.Injective π ∧
    (¬ ∃ H : ↥(F_xn_raw '' A_xn) ≃ₜ ↥(F_xi_raw '' A_xixn), ∀ y, H (π y) = y) ∧
    (∀ x : A_xixn, f_tilde (F_xi x) = f' x) ∧
    (∀ x : A_xixn, (π (F_xi x) : Y) = F_xn_raw (f' x).1) ∧
    (∀ x : A_xixn, (π ⟨F_xi_raw x.1, ⟨x.1, x.2, rfl⟩⟩ : Y) = F_xn_raw (f' x).1) := by
  have hcont : Continuous (inducedCrossMap f' F_xi F_xn_raw) := by
    rw [inducedCrossMap_def]
    have hres : Continuous (A_xn.domRestrict F_xn_raw) :=
      continuousOn_iff_continuous_domRestrict.mp hcont_xn
    exact Continuous.subtype_mk (hres.comp (inducedAttractorHomeomorph f' F_xi).continuous) _
  have hsurj : Function.Surjective (inducedCrossMap f' F_xi F_xn_raw) := by
    rintro ⟨z, a, ha, rfl⟩
    exact ⟨(inducedAttractorHomeomorph f' F_xi).symm ⟨a, ha⟩, Subtype.ext (by simp)⟩
  have hnotinj : ¬ Function.Injective (inducedCrossMap f' F_xi F_xn_raw) := by
    intro hinj
    apply hnotinj_xn
    intro a ha b hb hab
    let y₁ := (inducedAttractorHomeomorph f' F_xi).symm ⟨a, ha⟩
    let y₂ := (inducedAttractorHomeomorph f' F_xi).symm ⟨b, hb⟩
    have hπ : inducedCrossMap f' F_xi F_xn_raw y₁ = inducedCrossMap f' F_xi F_xn_raw y₂ :=
      Subtype.ext (by simpa [y₁, y₂] using hab)
    have hsub : (⟨a, ha⟩ : A_xn) = ⟨b, hb⟩ :=
      (inducedAttractorHomeomorph f' F_xi).symm.injective (hinj hπ)
    exact congr_arg Subtype.val hsub
  have hnoinv : ¬ ∃ H : ↥(F_xn_raw '' A_xn) ≃ₜ ↥(F_xi_raw '' A_xixn),
      ∀ y, H (inducedCrossMap f' F_xi F_xn_raw y) = y := by
    rintro ⟨H, hH⟩
    exact hnotinj fun y₁ y₂ hy ↦ by rw [← hH y₁, ← hH y₂, hy]
  refine ⟨hcont, hsurj, hnotinj, hnoinv,
    fun x ↦ inducedAttractorHomeomorph_apply_self f' F_xi x,
    fun x ↦ inducedCrossMap_coe_apply_self f' F_xi _ x, fun x ↦ ?_⟩
  have hsub : (⟨F_xi_raw x.1, ⟨x.1, x.2, rfl⟩⟩ : ↥(F_xi_raw '' A_xixn)) = F_xi x :=
    Subtype.ext (hF_xi x).symm
  rw [hsub]
  exact inducedCrossMap_coe_apply_self f' F_xi _ x

end InducedMaps

/-- For an axial-rotation-equivariant flow on `ℝ^{n+1}`, the induced cross-map from a
non-invariant shadow manifold `M_{x_i}` to the invariant-variable shadow manifold `M_{x_n}` is
continuous and surjective, satisfies the commutative diagram with `f'` and `F_{x_i}`, and fails
to be injective (so no inverse homeomorphism from `M_{x_n}` back to `M_{x_i}` exists). -/
theorem proposition1_induced_map {n : ℕ} (ψ : Flow ℝ (Fin (n + 1) → ℝ))
    (hψ : IsFlowEquivariant (rotPiLast n) ψ)
    (A_xixn A_xn : Set (Fin (n + 1) → ℝ))
    (hA_xn : rotPiLast n '' A_xn ⊆ A_xn)
    (hfix : ∃ x ∈ A_xn, rotPiLast n x ≠ x)
    (i : Fin n)
    (f' : A_xixn ≃ₜ A_xn)
    (F_xi : A_xixn ≃ₜ ↥(flowDiffMap ψ (fun p ↦ p i.castSucc) (n + 1) '' A_xixn))
    (hF_xi : ∀ x : A_xixn, (F_xi x : Fin (n + 1) → ℝ) =
      flowDiffMap ψ (fun p ↦ p i.castSucc) (n + 1) x.1)
    (hcont_xn : ContinuousOn (flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1)) A_xn) :
    let f_tilde := inducedAttractorHomeomorph f' F_xi
    let π := inducedCrossMap f' F_xi (flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1))
    Continuous π ∧
    Function.Surjective π ∧
    ¬ Function.Injective π ∧
    (¬ ∃ H : ↥(flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1) '' A_xn) ≃ₜ
        ↥(flowDiffMap ψ (fun p ↦ p i.castSucc) (n + 1) '' A_xixn), ∀ y, H (π y) = y) ∧
    (∀ x : A_xixn, f_tilde (F_xi x) = f' x) ∧
    (∀ x : A_xixn, (π (F_xi x) : Fin (n + 1) → ℝ) =
      flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1) (f' x).1) ∧
    (∀ x : A_xixn, (π ⟨flowDiffMap ψ (fun p ↦ p i.castSucc) (n + 1) x.1, ⟨x.1, x.2, rfl⟩⟩ :
      Fin (n + 1) → ℝ) = flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1) (f' x).1) :=
  inducedCrossMap_properties _ _ f' F_xi hF_xi hcont_xn
    (not_injOn_flowDiffMap_of_evenParity hψ (hasEvenParity_rotPiLast_last n) hA_xn hfix (n + 1))

/-- Delay-coordinate counterpart of the induced cross-map theorem for an axial-rotation-equivariant
flow on `ℝ^{n+1}`. Continuity of the delay-coordinate map is automatic from flow continuity. -/
theorem proposition1_delay_induced_map {n : ℕ} (ψ : Flow ℝ (Fin (n + 1) → ℝ))
    (hψ : IsFlowEquivariant (rotPiLast n) ψ)
    (A_xixn A_xn : Set (Fin (n + 1) → ℝ))
    (hA_xn : rotPiLast n '' A_xn ⊆ A_xn)
    (hfix : ∃ x ∈ A_xn, rotPiLast n x ≠ x)
    (i : Fin n) (τ : ℝ)
    (f' : A_xixn ≃ₜ A_xn)
    (F_xi : A_xixn ≃ₜ ↥(delayMap ψ (fun p ↦ p i.castSucc) τ (n + 1) '' A_xixn))
    (hF_xi : ∀ x : A_xixn, (F_xi x : Fin (n + 1) → ℝ) =
      delayMap ψ (fun p ↦ p i.castSucc) τ (n + 1) x.1) :
    let f_tilde := inducedAttractorHomeomorph f' F_xi
    let π := inducedCrossMap f' F_xi (delayMap ψ (fun p ↦ p (Fin.last n)) τ (n + 1))
    Continuous π ∧
    Function.Surjective π ∧
    ¬ Function.Injective π ∧
    (¬ ∃ H : ↥(delayMap ψ (fun p ↦ p (Fin.last n)) τ (n + 1) '' A_xn) ≃ₜ
        ↥(delayMap ψ (fun p ↦ p i.castSucc) τ (n + 1) '' A_xixn), ∀ y, H (π y) = y) ∧
    (∀ x : A_xixn, f_tilde (F_xi x) = f' x) ∧
    (∀ x : A_xixn, (π (F_xi x) : Fin (n + 1) → ℝ) =
      delayMap ψ (fun p ↦ p (Fin.last n)) τ (n + 1) (f' x).1) ∧
    (∀ x : A_xixn, (π ⟨delayMap ψ (fun p ↦ p i.castSucc) τ (n + 1) x.1, ⟨x.1, x.2, rfl⟩⟩ :
      Fin (n + 1) → ℝ) = delayMap ψ (fun p ↦ p (Fin.last n)) τ (n + 1) (f' x).1) :=
  inducedCrossMap_properties _ _ f' F_xi hF_xi
    (continuous_delayMap ψ (continuous_apply (Fin.last n)) τ (n + 1)).continuousOn
    (not_injOn_delayMap_of_evenParity hψ (hasEvenParity_rotPiLast_last n) hA_xn hfix τ (n + 1))

private theorem twoToOne_of_even_injOn_fundamentalDomain {X Y : Type*}
    {g : X → X} {A D : Set X} {F : X → Y}
    (hg : Function.Involutive g) (hD : IsFundamentalDomain g A D)
    (heven : ∀ x, F (g x) = F x) (hinjD : Set.InjOn F D)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    F x = F y ↔ y = x ∨ y = g x := by
  constructor
  · intro hxy
    rcases hD.mem_or_mem hx with hxD | ⟨c, hcD, rfl⟩
    · rcases hD.mem_or_mem hy with hyD | ⟨d, hdD, rfl⟩
      · exact Or.inl (hinjD hxD hyD hxy).symm
      · rw [heven d] at hxy; exact Or.inr (congr_arg g (hinjD hxD hdD hxy).symm)
    · rcases hD.mem_or_mem hy with hyD | ⟨d, hdD, rfl⟩
      · rw [heven c] at hxy; exact Or.inr (by rw [hg c, hinjD hcD hyD hxy])
      · rw [heven c, heven d] at hxy; exact Or.inl (congr_arg g (hinjD hcD hdD hxy).symm)
  · rintro (rfl | rfl)
    · rfl
    · exact (heven x).symm

/-- When the invariant-coordinate differential map is injective on a fundamental domain `D` of
`A_xn` under `rotPiLast n`, it has exact two-to-one symmetry fibers on `A_xn`. -/
theorem proposition1_two_to_one_fibers {n : ℕ} (ψ : Flow ℝ (Fin (n + 1) → ℝ))
    (hψ : IsFlowEquivariant (rotPiLast n) ψ)
    {A_xn D : Set (Fin (n + 1) → ℝ)}
    (hD : IsFundamentalDomain (rotPiLast n) A_xn D)
    (hinjD : Set.InjOn (flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1)) D)
    {x y : Fin (n + 1) → ℝ} (hx : x ∈ A_xn) (hy : y ∈ A_xn) :
    flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1) x =
      flowDiffMap ψ (fun p ↦ p (Fin.last n)) (n + 1) y ↔
      y = x ∨ y = rotPiLast n x :=
  twoToOne_of_even_injOn_fundamentalDomain (rotPiLast_involutive n) hD (fun z ↦ by
    rw [flowDiffMap_apply_of_parity hψ (hasEvenParity_rotPiLast_last n).hasParity (n + 1) z,
      one_smul]) hinjD hx hy

/-- Delay-coordinate counterpart of the exact two-to-one fiber characterization on `A_xn`. -/
theorem proposition1_delay_two_to_one_fibers {n : ℕ} (ψ : Flow ℝ (Fin (n + 1) → ℝ))
    (hψ : IsFlowEquivariant (rotPiLast n) ψ) (τ : ℝ)
    {A_xn D : Set (Fin (n + 1) → ℝ)}
    (hD : IsFundamentalDomain (rotPiLast n) A_xn D)
    (hinjD : Set.InjOn (delayMap ψ (fun p ↦ p (Fin.last n)) τ (n + 1)) D)
    {x y : Fin (n + 1) → ℝ} (hx : x ∈ A_xn) (hy : y ∈ A_xn) :
    delayMap ψ (fun p ↦ p (Fin.last n)) τ (n + 1) x =
      delayMap ψ (fun p ↦ p (Fin.last n)) τ (n + 1) y ↔
      y = x ∨ y = rotPiLast n x :=
  twoToOne_of_even_injOn_fundamentalDomain (rotPiLast_involutive n) hD (fun z ↦ by
    rw [delayMap_apply_of_parity hψ (hasEvenParity_rotPiLast_last n).hasParity τ (n + 1) z,
      one_smul]) hinjD hx hy

end MainProposition

/-! ### 2. Fundamental-Domain Segmentation and Score Aggregation -/

section Segmentation

/-- Primary time-index set consisting of times at which a trajectory lies in a fundamental domain
`D`. -/
def timeSetPrimary {T X : Type*} (traj : T → X) (D : Set X) : Set T :=
  {t | traj t ∈ D}

theorem timeSetPrimary_def {T X : Type*} (traj : T → X) (D : Set X) :
    timeSetPrimary traj D = {t | traj t ∈ D} := (rfl)

@[simp]
theorem mem_timeSetPrimary_iff {T X : Type*} (traj : T → X) (D : Set X) (t : T) :
    t ∈ timeSetPrimary traj D ↔ traj t ∈ D := Iff.rfl

/-- Reflected time-index set consisting of times at which a trajectory lies in the symmetry image
`g '' D` of a fundamental domain `D`. -/
def timeSetReflected {T X : Type*} (traj : T → X) (g : X → X) (D : Set X) : Set T :=
  {t | traj t ∈ g '' D}

theorem timeSetReflected_def {T X : Type*} (traj : T → X) (g : X → X) (D : Set X) :
    timeSetReflected traj g D = {t | traj t ∈ g '' D} := (rfl)

@[simp]
theorem mem_timeSetReflected_iff {T X : Type*} (traj : T → X) (g : X → X) (D : Set X) (t : T) :
    t ∈ timeSetReflected traj g D ↔ traj t ∈ g '' D := Iff.rfl

/-- The primary and reflected time-index sets induced by a fundamental domain are disjoint. -/
theorem disjoint_timeSetPrimary_timeSetReflected {T X : Type*} {traj : T → X}
    {g : X → X} {A D : Set X} (hD : IsFundamentalDomain g A D) :
    Disjoint (timeSetPrimary traj D) (timeSetReflected traj g D) :=
  Set.disjoint_left.mpr fun _ ht1 ht2 ↦ hD.not_mem_image_of_mem ht1 ht2

/-- For any trajectory staying in `A`, the primary and reflected time-index sets cover all times. -/
theorem union_timeSetPrimary_timeSetReflected_eq_univ {T X : Type*} {traj : T → X}
    {g : X → X} {A D : Set X} (hD : IsFundamentalDomain g A D) (htraj : ∀ t, traj t ∈ A) :
    timeSetPrimary traj D ∪ timeSetReflected traj g D = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun t ↦ hD.mem_or_mem (htraj t)

/-- Any set admitting a two-fold fundamental domain under an involution `g` is `g`-invariant. -/
theorem IsFundamentalDomain.image_eq_self {X : Type*} {g : X → X} {A D : Set X}
    (hg : Function.Involutive g) (hD : IsFundamentalDomain g A D) : g '' A = A := by
  have himg : g '' (g '' D) = D := by rw [← Set.image_comp, hg.comp_self, Set.image_id]
  rw [← hD.union_eq, Set.image_union, himg, Set.union_comm]

/-- Pushing a fundamental domain forward through an injective odd-parity reconstruction yields an
inversion fundamental domain of the reconstructed shadow manifold. -/
theorem isFundamentalDomain_image_of_oddParity {X : Type*} {m : ℕ}
    {g : X → X} {A D : Set X} {F_x : X → Fin m → ℝ}
    (hinj : Set.InjOn F_x A) (hodd : ∀ a ∈ A, F_x (g a) = -F_x a)
    (hD : IsFundamentalDomain g A D) :
    IsFundamentalDomain (inversionMap m) (F_x '' A) (F_x '' D) := by
  have himg : inversionMap m '' (F_x '' D) = F_x '' (g '' D) := by
    ext y
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨g d, ⟨d, hd, rfl⟩, by rw [inversionMap_apply, hodd d (hD.subset hd)]⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨F_x d, ⟨d, hd, rfl⟩, by rw [inversionMap_apply, hodd d (hD.subset hd)]⟩
  rw [isFundamentalDomain_iff]
  refine ⟨Set.image_mono hD.subset, himg ▸ Set.image_mono hD.image_subset, ?_,
    by rw [himg, ← Set.image_union, hD.union_eq]⟩
  rw [himg]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact hD.not_mem_image_of_mem ha (hinj (hD.image_subset hb) (hD.subset ha) hab ▸ hb)

/-- Pulling an inversion fundamental domain `D_P` back along an odd-parity bijection `F_x`
recovers a `g`-fundamental domain `D = A ∩ F_x⁻¹(D_P)` whose primary and reflected trajectory
time sets agree with membership of `F_x(traj t)` in `D_P` and `P(D_P)`. -/
theorem isFundamentalDomain_pullback_of_oddParity {X : Type*} {m : ℕ}
    {g : X → X} {A : Set X} {F_x : X → Fin m → ℝ} {M_x D_P : Set (Fin m → ℝ)}
    (hg : Function.Involutive g) (hA : g '' A = A)
    (hbij : Set.BijOn F_x A M_x) (hodd : ∀ a ∈ A, F_x (g a) = -F_x a)
    (hDP : IsFundamentalDomain (inversionMap m) M_x D_P) :
    let D : Set X := A ∩ F_x ⁻¹' D_P
    IsFundamentalDomain g A D ∧
    F_x '' D = D_P ∧
    F_x '' (g '' D) = inversionMap m '' D_P ∧
    ∀ {T : Type*} (traj : T → X), (∀ t, traj t ∈ A) →
      {t | F_x (traj t) ∈ D_P} = timeSetPrimary traj D ∧
      {t | F_x (traj t) ∈ inversionMap m '' D_P} = timeSetReflected traj g D := by
  intro D
  have hgA : ∀ a ∈ A, g a ∈ A := fun a ha ↦ hA ▸ ⟨a, ha, rfl⟩
  have hgD : g '' D = A ∩ F_x ⁻¹' (inversionMap m '' D_P) := by
    ext y
    constructor
    · rintro ⟨a, ⟨haA, haDP⟩, rfl⟩
      refine ⟨hgA a haA, ?_⟩
      change F_x (g a) ∈ inversionMap m '' D_P
      rw [hodd a haA]
      exact ⟨F_x a, haDP, inversionMap_apply m (F_x a)⟩
    · rintro ⟨hyA, ⟨z, hzDP, hzy⟩⟩
      refine ⟨g y, ⟨hgA y hyA, ?_⟩, hg y⟩
      change F_x (g y) ∈ D_P
      rw [hodd y hyA, ← hzy, inversionMap_apply, neg_neg]
      exact hzDP
  have hD_fd : IsFundamentalDomain g A D := by
    rw [isFundamentalDomain_iff]
    refine ⟨Set.inter_subset_left, hgD ▸ Set.inter_subset_left, ?_, ?_⟩
    · rw [hgD]; exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hDP.not_mem_image_of_mem h1.2 h2.2
    · rw [hgD]
      refine Subset.antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
        fun a haA ↦ (hDP.mem_or_mem (hbij.mapsTo haA)).imp (fun h ↦ ⟨haA, h⟩) (fun h ↦ ⟨haA, h⟩)
  have hFD : F_x '' D = D_P := by
    ext y; refine ⟨fun ⟨_, ⟨_, h⟩, hr⟩ ↦ hr ▸ h, fun hy ↦ ?_⟩
    rcases hbij.surjOn (hDP.subset hy) with ⟨a, haA, rfl⟩; exact ⟨a, ⟨haA, hy⟩, rfl⟩
  have hFgD : F_x '' (g '' D) = inversionMap m '' D_P := by
    rw [hgD]; ext y; refine ⟨fun ⟨_, ⟨_, h⟩, hr⟩ ↦ hr ▸ h, fun hy ↦ ?_⟩
    rcases hbij.surjOn (hDP.image_subset hy) with ⟨a, haA, rfl⟩; exact ⟨a, ⟨haA, hy⟩, rfl⟩
  refine ⟨hD_fd, hFD, hFgD, fun traj htraj ↦ ⟨?_, ?_⟩⟩
  · ext t
    simp only [Set.mem_ofPred_eq, mem_timeSetPrimary_iff, D, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨htraj t, h⟩, fun h ↦ h.2⟩
  · ext t
    simp only [Set.mem_ofPred_eq, mem_timeSetReflected_iff, hgD, Set.mem_inter_iff,
      Set.mem_preimage]
    exact ⟨fun h ↦ ⟨htraj t, h⟩, fun h ↦ h.2⟩

private theorem bijOn_evenParity_single_fundamentalDomain {X Y : Type*}
    {g : X → X} {A D : Set X} {F_z : X → Y}
    (hD : IsFundamentalDomain g A D)
    (heven : ∀ a ∈ A, F_z (g a) = F_z a)
    (htwo : ∀ a ∈ A, ∀ b ∈ A, F_z a = F_z b → b = a ∨ b = g a) :
    Set.BijOn F_z D (F_z '' A) := by
  refine ⟨fun a ha ↦ ⟨a, hD.subset ha, rfl⟩, ?_, ?_⟩
  · intro a ha b hb hab
    rcases htwo a (hD.subset ha) b (hD.subset hb) hab with hba | hba
    · exact hba.symm
    · exact absurd (hba ▸ ⟨a, ha, rfl⟩ : b ∈ g '' D) (hD.not_mem_image_of_mem hb)
  · rintro _ ⟨a, haA, rfl⟩
    rcases hD.mem_or_mem haA with haD | ⟨d, hdD, rfl⟩
    · exact ⟨a, haD, rfl⟩
    · exact ⟨d, hdD, (heven d (hD.subset hdD)).symm⟩

/-- An exact two-to-one even-parity reconstruction map restricts to a bijection onto its full
shadow image on both a fundamental domain `D` and its reflected counterpart `g '' D`. -/
theorem bijOn_evenParity_of_twoToOne_fundamentalDomain {X Y : Type*}
    {g : X → X} {A D : Set X} {F_z : X → Y}
    (hg : Function.Involutive g) (hD : IsFundamentalDomain g A D)
    (heven : ∀ a ∈ A, F_z (g a) = F_z a)
    (htwo : ∀ a ∈ A, ∀ b ∈ A, F_z a = F_z b → b = a ∨ b = g a) :
    Set.BijOn F_z D (F_z '' A) ∧ Set.BijOn F_z (g '' D) (F_z '' A) :=
  ⟨bijOn_evenParity_single_fundamentalDomain hD heven htwo,
    bijOn_evenParity_single_fundamentalDomain (hD.image_isFundamentalDomain hg) heven htwo⟩

private theorem bijective_crossMap_on_branch {X Y : Type*} {m : ℕ}
    {A S_A : Set X} {F_x : X → Fin m → ℝ} {F_z : X → Y}
    {M_x S_x : Set (Fin m → ℝ)}
    (hSA : S_A ⊆ A) (hSx : S_x ⊆ M_x)
    (hbij_x : Set.BijOn F_x A M_x)
    (himg : F_x '' S_A = S_x)
    (hbij_z : Set.BijOn F_z S_A (F_z '' A))
    (π : ↥M_x → ↥(F_z '' A))
    (hπ : ∀ a (ha : a ∈ A), (π ⟨F_x a, hbij_x.mapsTo ha⟩ : Y) = F_z a) :
    Function.Bijective (fun y : S_x ↦ π ⟨y.1, hSx y.2⟩) := by
  constructor
  · intro y₁ y₂ hy
    have hy₁ : y₁.1 ∈ F_x '' S_A := himg.symm ▸ y₁.2
    have hy₂ : y₂.1 ∈ F_x '' S_A := himg.symm ▸ y₂.2
    rcases hy₁ with ⟨a₁, ha₁, hFa₁⟩
    rcases hy₂ with ⟨a₂, ha₂, hFa₂⟩
    have h1 : (π ⟨y₁.1, hSx y₁.2⟩ : Y) = F_z a₁ := by
      have hsub : (⟨y₁.1, hSx y₁.2⟩ : M_x) = ⟨F_x a₁, hbij_x.mapsTo (hSA ha₁)⟩ :=
        Subtype.ext hFa₁.symm
      rw [hsub, hπ a₁ (hSA ha₁)]
    have h2 : (π ⟨y₂.1, hSx y₂.2⟩ : Y) = F_z a₂ := by
      have hsub : (⟨y₂.1, hSx y₂.2⟩ : M_x) = ⟨F_x a₂, hbij_x.mapsTo (hSA ha₂)⟩ :=
        Subtype.ext hFa₂.symm
      rw [hsub, hπ a₂ (hSA ha₂)]
    have hy' : (π ⟨y₁.1, hSx y₁.2⟩ : Y) = (π ⟨y₂.1, hSx y₂.2⟩ : Y) := congrArg Subtype.val hy
    have haeq : a₁ = a₂ := hbij_z.injOn ha₁ ha₂ (by rw [← h1, ← h2, hy'])
    exact Subtype.ext (by rw [← hFa₁, ← hFa₂, haeq])
  · intro z
    rcases hbij_z.surjOn z.2 with ⟨a, ha, hza⟩
    refine ⟨⟨F_x a, himg ▸ ⟨a, ha, rfl⟩⟩, Subtype.ext ?_⟩
    simpa [hza] using hπ a (hSA ha)

/-- Segmenting an inversion-symmetric odd-parity shadow manifold `M_x` into a fundamental domain
`D_P` and its reflection `P(D_P)` restores bijectivity of the cross-map onto the exact two-to-one
even-parity shadow manifold `M_z` on each branch. -/
theorem sccm_segmented_bijection {X Y : Type*} {m : ℕ}
    {g : X → X} {A : Set X} {F_x : X → Fin m → ℝ} {F_z : X → Y}
    {M_x D_P : Set (Fin m → ℝ)}
    (hg : Function.Involutive g) (hA : g '' A = A)
    (hbij_x : Set.BijOn F_x A M_x) (hodd : ∀ a ∈ A, F_x (g a) = -F_x a)
    (hDP : IsFundamentalDomain (inversionMap m) M_x D_P)
    (heven : ∀ a ∈ A, F_z (g a) = F_z a)
    (htwo : ∀ a ∈ A, ∀ b ∈ A, F_z a = F_z b → b = a ∨ b = g a)
    (π : ↥M_x → ↥(F_z '' A))
    (hπ : ∀ a (ha : a ∈ A), (π ⟨F_x a, hbij_x.mapsTo ha⟩ : Y) = F_z a) :
    Function.Bijective (fun y : D_P ↦ π ⟨y.1, hDP.subset y.2⟩) ∧
    Function.Bijective (fun y : ↥(inversionMap m '' D_P) ↦ π ⟨y.1, hDP.image_subset y.2⟩) := by
  rcases isFundamentalDomain_pullback_of_oddParity.{_, 0} hg hA hbij_x hodd hDP with
    ⟨hD, hFD, hFgD, _⟩
  rcases bijOn_evenParity_of_twoToOne_fundamentalDomain hg hD heven htwo with ⟨hbij_zD, hbij_zgD⟩
  exact ⟨bijective_crossMap_on_branch hD.subset hDP.subset hbij_x hFD hbij_zD π hπ,
    bijective_crossMap_on_branch hD.image_subset hDP.image_subset hbij_x hFgD hbij_zgD π hπ⟩

/-- When the inversion fundamental domain `D_P` is compact and the cross-map is continuous into a
Hausdorff shadow manifold, both segmented branches are homeomorphisms onto `M_z`. -/
theorem sccm_segmented_homeomorph {X Y : Type*} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    {g : X → X} {A : Set X} {F_x : X → Fin m → ℝ} {F_z : X → Y}
    {M_x D_P : Set (Fin m → ℝ)}
    (hg : Function.Involutive g) (hA : g '' A = A)
    (hbij_x : Set.BijOn F_x A M_x) (hodd : ∀ a ∈ A, F_x (g a) = -F_x a)
    (hDP : IsFundamentalDomain (inversionMap m) M_x D_P)
    (heven : ∀ a ∈ A, F_z (g a) = F_z a)
    (htwo : ∀ a ∈ A, ∀ b ∈ A, F_z a = F_z b → b = a ∨ b = g a)
    (π : ↥M_x → ↥(F_z '' A))
    (hπ : ∀ a (ha : a ∈ A), (π ⟨F_x a, hbij_x.mapsTo ha⟩ : Y) = F_z a)
    (hDP_compact : IsCompact D_P) (hπ_cont : Continuous π) :
    ∃ (H₁ : ↥D_P ≃ₜ ↥(F_z '' A)) (H₂ : ↥(inversionMap m '' D_P) ≃ₜ ↥(F_z '' A)),
      (∀ y : D_P, H₁ y = π ⟨y.1, hDP.subset y.2⟩) ∧
      (∀ y : ↥(inversionMap m '' D_P), H₂ y = π ⟨y.1, hDP.image_subset y.2⟩) := by
  rcases sccm_segmented_bijection hg hA hbij_x hodd hDP heven htwo π hπ with ⟨hbij₁, hbij₂⟩
  have : CompactSpace D_P := isCompact_iff_compactSpace.mp hDP_compact
  have : CompactSpace ↥(inversionMap m '' D_P) :=
    isCompact_iff_compactSpace.mp (hDP_compact.image (inversionMap m).continuous)
  let e₁ : ↥D_P ≃ ↥(F_z '' A) := Equiv.ofBijective _ hbij₁
  let e₂ : ↥(inversionMap m '' D_P) ≃ ↥(F_z '' A) := Equiv.ofBijective _ hbij₂
  have hcont₁ : Continuous e₁ :=
    hπ_cont.comp (continuous_subtype_val.subtype_mk fun y ↦ hDP.subset y.2)
  have hcont₂ : Continuous e₂ :=
    hπ_cont.comp (continuous_subtype_val.subtype_mk fun y ↦ hDP.image_subset y.2)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e₁) hcont₁,
    Continuous.homeoOfEquivCompactToT2 (f := e₂) hcont₂, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Average score aggregation combining the two segmented branch correlation scores. -/
noncomputable def sccmCombineScore (ρ₁ ρ₂ : ℝ) : ℝ :=
  (ρ₁ + ρ₂) / 2

theorem sccmCombineScore_def : sccmCombineScore = fun ρ₁ ρ₂ ↦ (ρ₁ + ρ₂) / 2 := (rfl)

@[simp]
theorem sccmCombineScore_apply (ρ₁ ρ₂ : ℝ) : sccmCombineScore ρ₁ ρ₂ = (ρ₁ + ρ₂) / 2 := (rfl)

theorem sccmCombineScore_comm (ρ₁ ρ₂ : ℝ) :
    sccmCombineScore ρ₁ ρ₂ = sccmCombineScore ρ₂ ρ₁ := by
  rw [sccmCombineScore_apply, sccmCombineScore_apply, add_comm]

theorem sccmCombineScore_self (ρ : ℝ) : sccmCombineScore ρ ρ = ρ := by
  rw [sccmCombineScore_apply]; ring

theorem sccmCombineScore_mem_Icc {a b ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ ∈ Set.Icc a b) (h₂ : ρ₂ ∈ Set.Icc a b) :
    sccmCombineScore ρ₁ ρ₂ ∈ Set.Icc a b := by
  rw [sccmCombineScore_apply, Set.mem_Icc]
  exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

theorem sccmCombineScore_eq_one_iff {ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ ≤ 1) (h₂ : ρ₂ ≤ 1) :
    sccmCombineScore ρ₁ ρ₂ = 1 ↔ ρ₁ = 1 ∧ ρ₂ = 1 := by
  rw [sccmCombineScore_apply]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num⟩

/-- Decision predicate triggering fundamental-domain segmentation: one shadow manifold is
inversion-symmetric while the other is not. -/
def sccmRequiresSegmentation {m : ℕ} (Mx Mz : Set (Fin m → ℝ)) : Prop :=
  IsInversionSymmetric Mx ∧ ¬ IsInversionSymmetric Mz

theorem sccmRequiresSegmentation_def {m : ℕ} (Mx Mz : Set (Fin m → ℝ)) :
    sccmRequiresSegmentation Mx Mz ↔ IsInversionSymmetric Mx ∧ ¬ IsInversionSymmetric Mz :=
  Iff.rfl

@[simp]
theorem sccmRequiresSegmentation_iff {m : ℕ} (Mx Mz : Set (Fin m → ℝ)) :
    sccmRequiresSegmentation Mx Mz ↔ IsInversionSymmetric Mx ∧ ¬ IsInversionSymmetric Mz :=
  Iff.rfl

end Segmentation

/-! ### 3. Concrete Three-Dimensional Warped-Circle Joint Non-Vacuity Witness -/

section WarpedCircleWitness

/-- Smooth three-dimensional flow rotating `(x, y)` uniformly while keeping `z - (x² - y²)`
constant, preserving the axial half-turn `rotPiZ` and the warped circle `warpedCircle`. -/
noncomputable def warpedCircleFlow : Flow ℝ (Fin 3 → ℝ) where
  toFun t p :=
    ![p 0 * Real.cos t - p 1 * Real.sin t,
      p 0 * Real.sin t + p 1 * Real.cos t,
      p 2 - (p 0 ^ 2 - p 1 ^ 2) +
        ((p 0 * Real.cos t - p 1 * Real.sin t) ^ 2 -
          (p 0 * Real.sin t + p 1 * Real.cos t) ^ 2)]
  cont' := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> dsimp [Function.uncurry] <;> fun_prop
  map_add' t s p := by
    ext i
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  map_zero' p := by
    ext i
    fin_cases i <;> simp

theorem warpedCircleFlow_apply (t : ℝ) (p : Fin 3 → ℝ) :
    warpedCircleFlow t p =
      ![p 0 * Real.cos t - p 1 * Real.sin t,
        p 0 * Real.sin t + p 1 * Real.cos t,
        p 2 - (p 0 ^ 2 - p 1 ^ 2) +
          ((p 0 * Real.cos t - p 1 * Real.sin t) ^ 2 -
            (p 0 * Real.sin t + p 1 * Real.cos t) ^ 2)] := (rfl)

/-- The warped-circle flow is equivariant under the three-dimensional axial half-turn `rotPiZ`. -/
theorem warpedCircleFlow_equivariant : IsFlowEquivariant rotPiZ warpedCircleFlow := by
  rw [isFlowEquivariant_iff]
  intro t p; ext i; fin_cases i <;> simp [warpedCircleFlow_apply, rotPiZ_apply] <;> ring

/-- Compact invariant warped circle in `ℝ³` given by `x² + y² = 1` and `z = 1 + x² - y²`. -/
def warpedCircle : Set (Fin 3 → ℝ) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 1 + p 0 ^ 2 - p 1 ^ 2}

theorem warpedCircle_def :
    warpedCircle = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 1 + p 0 ^ 2 - p 1 ^ 2} := (rfl)

@[simp]
theorem mem_warpedCircle_iff (p : Fin 3 → ℝ) :
    p ∈ warpedCircle ↔ p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 1 + p 0 ^ 2 - p 1 ^ 2 := Iff.rfl

/-- Half-open semicircle forming a fundamental domain of `warpedCircle` under `rotPiZ`. -/
def warpedCircleHalf : Set (Fin 3 → ℝ) :=
  {p ∈ warpedCircle | 0 < p 0 ∨ (p 0 = 0 ∧ 0 < p 1)}

theorem warpedCircleHalf_def :
    warpedCircleHalf = {p ∈ warpedCircle | 0 < p 0 ∨ (p 0 = 0 ∧ 0 < p 1)} := (rfl)

@[simp]
theorem mem_warpedCircleHalf_iff (p : Fin 3 → ℝ) :
    p ∈ warpedCircleHalf ↔ p ∈ warpedCircle ∧ (0 < p 0 ∨ (p 0 = 0 ∧ 0 < p 1)) := Iff.rfl

theorem rotPiZ_image_warpedCircle : rotPiZ '' warpedCircle = warpedCircle := by
  rw [rotPiZ_def]
  refine rotPiLast_image_eq_of_subset ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← rotPiZ_def, mem_warpedCircle_iff, rotPiZ_apply]
  rw [mem_warpedCircle_iff] at hp
  exact ⟨by simpa using hp.1, by simpa using hp.2⟩

theorem rotPiZ_ne_self_of_mem_warpedCircle {p : Fin 3 → ℝ} (hp : p ∈ warpedCircle) :
    rotPiZ p ≠ p := by
  intro heq
  have h0 : -p 0 = p 0 := by simpa [rotPiZ_apply] using congr_fun heq 0
  have h1 : -p 1 = p 1 := by simpa [rotPiZ_apply] using congr_fun heq 1
  rw [mem_warpedCircle_iff] at hp
  nlinarith

theorem isFundamentalDomain_warpedCircleHalf :
    IsFundamentalDomain rotPiZ warpedCircle warpedCircleHalf := by
  have hsub : warpedCircleHalf ⊆ warpedCircle := fun p hp ↦ hp.1
  have himg_sub : rotPiZ '' warpedCircleHalf ⊆ warpedCircle :=
    rotPiZ_image_warpedCircle ▸ Set.image_mono hsub
  rw [isFundamentalDomain_iff]
  refine ⟨hsub, himg_sub, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro p hp ⟨q, hq, rfl⟩
    rw [mem_warpedCircleHalf_iff] at hp hq
    simp only [rotPiZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    rcases hp.2 with h1 | ⟨h1, h2⟩ <;> rcases hq.2 with h3 | ⟨h3, h4⟩ <;> linarith
  · refine Subset.antisymm (Set.union_subset hsub himg_sub) fun p hp ↦ ?_
    have hrp : rotPiZ p ∈ warpedCircle := rotPiZ_image_warpedCircle ▸ ⟨p, hp, rfl⟩
    rcases lt_trichotomy (p 0) 0 with hneg | hzero | hpos
    · exact Or.inr ⟨rotPiZ p, ⟨hrp, Or.inl (by simp [rotPiZ_apply]; linarith)⟩, rotPiZ_involutive p⟩
    · have hp1_ne : p 1 ≠ 0 := by rw [mem_warpedCircle_iff] at hp; intro h1; nlinarith
      rcases lt_or_gt_of_ne hp1_ne with h1neg | h1pos
      · exact Or.inr ⟨rotPiZ p, ⟨hrp, Or.inr ⟨by simp [rotPiZ_apply, hzero],
          by simp [rotPiZ_apply]; linarith⟩⟩, rotPiZ_involutive p⟩
      · exact Or.inl ⟨hp, Or.inr ⟨hzero, h1pos⟩⟩
    · exact Or.inl ⟨hp, Or.inl hpos⟩

theorem isForwardInvariant_warpedCircle :
    IsForwardInvariant warpedCircleFlow warpedCircle := by
  intro t _ p hp
  rw [mem_warpedCircle_iff] at hp ⊢
  simp only [warpedCircleFlow_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  exact ⟨by nlinarith [hp.1, htrig], by linarith [hp.2]⟩

theorem isCompact_warpedCircle : IsCompact warpedCircle := by
  have hclosed : IsClosed warpedCircle := by
    have h1 : IsClosed {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {p : Fin 3 → ℝ | p 2 = 1 + p 0 ^ 2 - p 1 ^ 2} :=
      isClosed_eq (continuous_apply 2) (by fun_prop)
    simpa [warpedCircle_def, Set.ofPred_and] using h1.inter h2
  have hbounded : Bornology.IsBounded warpedCircle := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
    refine ⟨2, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    rw [mem_warpedCircle_iff] at hp
    intro i
    fin_cases i <;> dsimp <;> rw [abs_le] <;>
      exact ⟨by nlinarith [hp.1, hp.2], by nlinarith [hp.1, hp.2]⟩
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

private theorem hasDerivAt_rotX (p : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ p 0 * Real.cos s - p 1 * Real.sin s)
      (-(p 0 * Real.sin t + p 1 * Real.cos t)) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul (p 0)).sub
    ((Real.hasDerivAt_sin t).const_mul (p 1))
  convert h using 1; ring

private theorem hasDerivAt_rotY (p : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ p 0 * Real.sin s + p 1 * Real.cos s)
      (p 0 * Real.cos t - p 1 * Real.sin t) t := by
  have h := ((Real.hasDerivAt_sin t).const_mul (p 0)).add
    ((Real.hasDerivAt_cos t).const_mul (p 1))
  convert h using 1; ring

/-- Closed-form differential coordinate map of the odd-parity observable `x` along
`warpedCircleFlow`. -/
theorem flowDiffMap_warpedCircleFlow_x (p : Fin 3 → ℝ) :
    flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 p = ![p 0, -p 1, -p 0] := by
  have hfun : (fun s ↦ (warpedCircleFlow s p) 0) =
      fun s ↦ p 0 * Real.cos s - p 1 * Real.sin s := by
    funext s; simp [warpedCircleFlow_apply]
  have hd1 : deriv (fun s ↦ p 0 * Real.cos s - p 1 * Real.sin s) =
      fun s ↦ -(p 0 * Real.sin s + p 1 * Real.cos s) :=
    funext fun s ↦ (hasDerivAt_rotX p s).deriv
  have hd2 : deriv (fun s ↦ -(p 0 * Real.sin s + p 1 * Real.cos s)) 0 = -p 0 := by
    have h := (hasDerivAt_rotY p 0).fun_neg.deriv
    simpa only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] using h
  ext k
  rw [flowDiffMap_apply, hfun]
  fin_cases k <;> dsimp
  · simp [iteratedDeriv_zero]
  · rw [iteratedDeriv_one, hd1]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]

/-- Concrete embedding homeomorphism realizing the `x`-differential coordinate map on
`warpedCircle`. -/
noncomputable def warpedCircleFxHomeo :
    warpedCircle ≃ₜ ↥(flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircle) where
  toFun p := ⟨flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 p.1, ⟨p.1, p.2, rfl⟩⟩
  invFun y :=
    ⟨![y.1 0, -y.1 1, 1 + y.1 0 ^ 2 - y.1 1 ^ 2], by
      rcases y.2 with ⟨p, hp, hpy⟩
      rw [mem_warpedCircle_iff] at hp ⊢
      rw [← hpy, flowDiffMap_warpedCircleFlow_x]
      simp [hp.1]⟩
  left_inv p := by
    apply Subtype.ext
    have hp := (mem_warpedCircle_iff p.1).mp p.2
    ext i
    dsimp only
    rw [flowDiffMap_warpedCircleFlow_x]
    fin_cases i <;> simp [hp.2]
  right_inv y := by
    apply Subtype.ext
    rcases y.2 with ⟨p, _, hpy⟩
    dsimp only
    rw [flowDiffMap_warpedCircleFlow_x, ← hpy, flowDiffMap_warpedCircleFlow_x]
    ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hfun : (fun p : warpedCircle ↦ flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 p.1) =
        fun p : warpedCircle ↦ ![p.1 0, -p.1 1, -p.1 0] :=
      funext fun p ↦ flowDiffMap_warpedCircleFlow_x p.1
    rw [hfun]
    have hc0 : Continuous (fun p : warpedCircle ↦ p.1 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have hc1 : Continuous (fun p : warpedCircle ↦ p.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1.neg
    · exact hc0.neg
  continuous_invFun := by
    have hc0 : Continuous (fun y : ↥(flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircle) ↦
        y.1 0) := (continuous_apply 0).comp continuous_subtype_val
    have hc1 : Continuous (fun y : ↥(flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircle) ↦
        y.1 1) := (continuous_apply 1).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact hc0
    · exact hc1.neg
    · exact (continuous_const.add (hc0.pow 2)).sub (hc1.pow 2)

theorem warpedCircleFxHomeo_apply (p : warpedCircle) :
    (warpedCircleFxHomeo p : Fin 3 → ℝ) = flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 p.1 := (rfl)

theorem isInversionSymmetric_warpedCircle_Mx :
    IsInversionSymmetric (flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircle) :=
  isInversionSymmetric_image_flowDiffMap_of_oddParity warpedCircleFlow_equivariant
    hasOddParity_rotPiZ_x rotPiZ_image_warpedCircle 3

/-- Closed-form differential coordinate map of the even-parity observable `z` along
`warpedCircleFlow` everywhere in `ℝ³`. -/
theorem flowDiffMap_warpedCircleFlow_z_all (p : Fin 3 → ℝ) :
    flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 p =
      ![p 2, -4 * p 0 * p 1, -4 * (p 0 ^ 2 - p 1 ^ 2)] := by
  let u : ℝ → ℝ := fun s ↦ p 0 * Real.cos s - p 1 * Real.sin s
  let v : ℝ → ℝ := fun s ↦ p 0 * Real.sin s + p 1 * Real.cos s
  let g : ℝ → ℝ := fun s ↦ p 2 - (p 0 ^ 2 - p 1 ^ 2) + (u s ^ 2 - v s ^ 2)
  have hfun : (fun s ↦ (warpedCircleFlow s p) 2) = g := by
    funext s; simp [warpedCircleFlow_apply, g, u, v]
  have hdg : ∀ s, HasDerivAt g (-4 * u s * v s) s := fun s ↦ by
    have h := (hasDerivAt_const s (p 2 - (p 0 ^ 2 - p 1 ^ 2))).add
      (((hasDerivAt_rotX p s).pow 2).sub ((hasDerivAt_rotY p s).pow 2))
    convert h using 1; ring
  have hd1 : deriv g = fun s ↦ -4 * u s * v s := funext fun s ↦ (hdg s).deriv
  have hd2 : deriv (fun s ↦ -4 * u s * v s) 0 = -4 * (p 0 ^ 2 - p 1 ^ 2) := by
    have h : HasDerivAt (fun s ↦ -4 * u s * v s) (-4 * (p 0 ^ 2 - p 1 ^ 2)) 0 := by
      have hm := ((hasDerivAt_rotX p 0).mul (hasDerivAt_rotY p 0)).const_mul (-4 : ℝ)
      convert hm using 1
      · funext s; simp [u, v]; ring
      · simp [Real.cos_zero, Real.sin_zero]; ring
    exact h.deriv
  ext k
  rw [flowDiffMap_apply, hfun]
  fin_cases k <;> dsimp
  · simp only [iteratedDeriv_zero, g, u, v, Real.cos_zero, Real.sin_zero]
    ring
  · rw [iteratedDeriv_one, hd1]; simp [u, v]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]

/-- Closed-form differential coordinate map of `z` on `warpedCircle`. -/
theorem flowDiffMap_warpedCircleFlow_z {p : Fin 3 → ℝ} (hp : p ∈ warpedCircle) :
    flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 p =
      ![1 + p 0 ^ 2 - p 1 ^ 2, -4 * p 0 * p 1, -4 * (p 0 ^ 2 - p 1 ^ 2)] := by
  rw [flowDiffMap_warpedCircleFlow_z_all, ((mem_warpedCircle_iff p).mp hp).2]

theorem continuousOn_flowDiffMap_warpedCircleFlow_z :
    ContinuousOn (flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3) warpedCircle := by
  have hfun : flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 =
      fun p ↦ ![p 2, -4 * p 0 * p 1, -4 * (p 0 ^ 2 - p 1 ^ 2)] :=
    funext flowDiffMap_warpedCircleFlow_z_all
  rw [hfun]
  refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

private theorem warpedCircle_z_eq_or_rotPiZ {p q : Fin 3 → ℝ}
    (hp : p ∈ warpedCircle) (hq : q ∈ warpedCircle)
    (heq : flowDiffMap warpedCircleFlow (fun r ↦ r 2) 3 p =
      flowDiffMap warpedCircleFlow (fun r ↦ r 2) 3 q) :
    q = p ∨ q = rotPiZ p := by
  rw [flowDiffMap_warpedCircleFlow_z hp, flowDiffMap_warpedCircleFlow_z hq] at heq
  have h0 : 1 + p 0 ^ 2 - p 1 ^ 2 = 1 + q 0 ^ 2 - q 1 ^ 2 := by simpa using congr_fun heq 0
  have h1 : -4 * p 0 * p 1 = -4 * q 0 * q 1 := by simpa using congr_fun heq 1
  rw [mem_warpedCircle_iff] at hp hq
  have hp0sq : p 0 ^ 2 = q 0 ^ 2 := by linarith [hp.1, hq.1, h0]
  have hp1sq : p 1 ^ 2 = q 1 ^ 2 := by linarith [hp.1, hq.1, h0]
  have hprod : p 0 * p 1 = q 0 * q 1 := by linarith [h1]
  have hq2 : q 2 = p 2 := by linarith [hp.2, hq.2, h0]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp0sq with h0p | h0n <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp1sq with h1p | h1n
  · left; ext i; fin_cases i <;> simp [h0p, h1p, hq2]
  · have hmul0 : p 0 * p 1 = 0 := by rw [h0p, h1n] at hprod; linarith
    rcases mul_eq_zero.mp hmul0 with hp0 | hp1
    · have hq0 : q 0 = 0 := by linarith
      right; ext i; fin_cases i <;> simp [rotPiZ_apply, hq0, hp0, h1n, hq2]
    · have hq1 : q 1 = 0 := by linarith
      left; ext i; fin_cases i <;> simp [h0p, hq1, hp1, hq2]
  · have hmul0 : p 0 * p 1 = 0 := by rw [h0n, h1p] at hprod; linarith
    rcases mul_eq_zero.mp hmul0 with hp0 | hp1
    · have hq0 : q 0 = 0 := by linarith
      left; ext i; fin_cases i <;> simp [hq0, hp0, h1p, hq2]
    · have hq1 : q 1 = 0 := by linarith
      right; ext i; fin_cases i <;> simp [rotPiZ_apply, h0n, hq1, hp1, hq2]
  · right; ext i; fin_cases i <;> simp [rotPiZ_apply, h0n, h1n, hq2]

theorem injOn_flowDiffMap_warpedCircleFlow_z_half :
    Set.InjOn (flowDiffMap warpedCircleFlow (fun r ↦ r 2) 3) warpedCircleHalf := by
  intro p hp q hq heq
  rcases warpedCircle_z_eq_or_rotPiZ hp.1 hq.1 heq with rfl | hrot
  · rfl
  · exact absurd (hrot ▸ ⟨p, hp, rfl⟩ : q ∈ rotPiZ '' warpedCircleHalf)
      (isFundamentalDomain_warpedCircleHalf.not_mem_image_of_mem hq)

theorem twoToOne_flowDiffMap_warpedCircleFlow_z {p q : Fin 3 → ℝ}
    (hp : p ∈ warpedCircle) (hq : q ∈ warpedCircle) :
    flowDiffMap warpedCircleFlow (fun r ↦ r 2) 3 p =
      flowDiffMap warpedCircleFlow (fun r ↦ r 2) 3 q ↔
      q = p ∨ q = rotPiZ p := by
  have hψ2 : IsFlowEquivariant (rotPiLast 2) warpedCircleFlow :=
    rotPiZ_def ▸ warpedCircleFlow_equivariant
  have hD2 : IsFundamentalDomain (rotPiLast 2) warpedCircle warpedCircleHalf :=
    rotPiZ_def ▸ isFundamentalDomain_warpedCircleHalf
  simpa [← rotPiZ_def] using
    proposition1_two_to_one_fibers warpedCircleFlow hψ2 hD2
      injOn_flowDiffMap_warpedCircleFlow_z_half hp hq

theorem not_isInversionSymmetric_warpedCircle_Mz :
    ¬ IsInversionSymmetric (flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 '' warpedCircle) := by
  rw [isInversionSymmetric_iff]
  intro hsym
  have hp0 : (![1, 0, 2] : Fin 3 → ℝ) ∈ warpedCircle := by rw [mem_warpedCircle_iff]; norm_num
  have hmem : (![2, 0, -4] : Fin 3 → ℝ) ∈
      flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 '' warpedCircle := by
    refine ⟨![1, 0, 2], hp0, ?_⟩
    rw [flowDiffMap_warpedCircleFlow_z hp0]; ext i; fin_cases i <;> norm_num
  rcases (hsym _).mp hmem with ⟨q, hq, hqz⟩
  rw [flowDiffMap_warpedCircleFlow_z hq] at hqz
  have h0 : 1 + q 0 ^ 2 - q 1 ^ 2 = -2 := by simpa using congr_fun hqz 0
  rw [mem_warpedCircle_iff] at hq
  nlinarith [hq.1, h0]

theorem isFundamentalDomain_warpedCircle_DP :
    IsFundamentalDomain (inversionMap 3)
      (flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircle)
      (flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircleHalf) := by
  have hinj : Set.InjOn (flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3) warpedCircle :=
    fun p hp q hq heq ↦
      congr_arg Subtype.val
        (warpedCircleFxHomeo.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) (Subtype.ext heq))
  have hodd : ∀ p ∈ warpedCircle,
      flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 (rotPiZ p) =
        -flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 p := fun p _ ↦ by
    rw [flowDiffMap_apply_of_parity warpedCircleFlow_equivariant
      hasOddParity_rotPiZ_x.hasParity 3 p, neg_one_smul]
  exact isFundamentalDomain_image_of_oddParity hinj hodd isFundamentalDomain_warpedCircleHalf

/-- Joint intended-domain witness simultaneously instantiating `proposition1_induced_map`,
`sccm_segmented_bijection`, and `sccmRequiresSegmentation` on the smooth three-dimensional
warped-circle flow. -/
theorem proposition1_and_sccm_joint_witness :
    let M_x := flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircle
    let M_z := flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 '' warpedCircle
    let D_P := flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircleHalf
    let π := inducedCrossMap (Homeomorph.refl warpedCircle) warpedCircleFxHomeo
      (flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3)
    Continuous π ∧
    Function.Surjective π ∧
    ¬ Function.Injective π ∧
    (¬ ∃ H : ↥M_z ≃ₜ ↥M_x, ∀ y, H (π y) = y) ∧
    Function.Bijective (fun y : D_P ↦ π ⟨y.1, isFundamentalDomain_warpedCircle_DP.subset y.2⟩) ∧
    Function.Bijective (fun y : ↥(inversionMap 3 '' D_P) ↦
      π ⟨y.1, isFundamentalDomain_warpedCircle_DP.image_subset y.2⟩) ∧
    sccmRequiresSegmentation M_x M_z := by
  have hψ2 : IsFlowEquivariant (rotPiLast 2) warpedCircleFlow :=
    rotPiZ_def ▸ warpedCircleFlow_equivariant
  have hA2 : rotPiLast 2 '' warpedCircle ⊆ warpedCircle := by
    rw [← rotPiZ_def, rotPiZ_image_warpedCircle]
  have hp0 : (![1, 0, 2] : Fin 3 → ℝ) ∈ warpedCircle := by rw [mem_warpedCircle_iff]; norm_num
  have hfix2 : ∃ x ∈ warpedCircle, rotPiLast 2 x ≠ x :=
    ⟨![1, 0, 2], hp0, rotPiZ_def ▸ rotPiZ_ne_self_of_mem_warpedCircle hp0⟩
  have hprop1 := proposition1_induced_map warpedCircleFlow hψ2 warpedCircle warpedCircle
    hA2 hfix2 (0 : Fin 2) (Homeomorph.refl warpedCircle) warpedCircleFxHomeo
    warpedCircleFxHomeo_apply continuousOn_flowDiffMap_warpedCircleFlow_z
  have hbij_x : Set.BijOn (flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3) warpedCircle
      (flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 '' warpedCircle) :=
    ⟨Set.mapsTo_image _ _, fun p hp q hq heq ↦
      congr_arg Subtype.val
        (warpedCircleFxHomeo.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) (Subtype.ext heq)),
      Set.surjOn_image _ _⟩
  have hodd : ∀ p ∈ warpedCircle,
      flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 (rotPiZ p) =
        -flowDiffMap warpedCircleFlow (fun q ↦ q 0) 3 p := fun p _ ↦ by
    rw [flowDiffMap_apply_of_parity warpedCircleFlow_equivariant
      hasOddParity_rotPiZ_x.hasParity 3 p, neg_one_smul]
  have heven : ∀ p ∈ warpedCircle,
      flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 (rotPiZ p) =
        flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3 p := fun p _ ↦ by
    rw [flowDiffMap_apply_of_parity warpedCircleFlow_equivariant
      hasEvenParity_rotPiZ_z.hasParity 3 p, one_smul]
  have hsccm := sccm_segmented_bijection rotPiZ_involutive rotPiZ_image_warpedCircle
    hbij_x hodd isFundamentalDomain_warpedCircle_DP heven
    (fun p hp q hq heq ↦ (twoToOne_flowDiffMap_warpedCircleFlow_z hp hq).mp heq)
    (inducedCrossMap (Homeomorph.refl warpedCircle) warpedCircleFxHomeo
      (flowDiffMap warpedCircleFlow (fun q ↦ q 2) 3))
    (fun p hp ↦ by simpa using hprop1.2.2.2.2.2.2 ⟨p, hp⟩)
  exact ⟨hprop1.1, hprop1.2.1, hprop1.2.2.1, hprop1.2.2.2.1, hsccm.1, hsccm.2,
    ⟨isInversionSymmetric_warpedCircle_Mx, not_isInversionSymmetric_warpedCircle_Mz⟩⟩

end WarpedCircleWitness

end Papers.arxiv_2505_04815
