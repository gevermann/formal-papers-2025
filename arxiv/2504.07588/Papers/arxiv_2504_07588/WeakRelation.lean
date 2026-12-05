module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Jordan Decomposition for
   WBV-functions in Ordered Normed Spaces", arXiv:2504.07588, https://arxiv.org/abs/2504.07588.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07588.OrderedSpaces
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Functions of Weakly Bounded Variation and Weak Relations

This module formalizes Definition 2.7 (`[VS17, Definition 1.4]`) and the weak-relation theory of
Section 3 (Definition 3.10 through Proposition 3.15) of Amit Kumar,
*Jordan Decomposition for WBV-functions in Ordered Normed Spaces* (`arXiv:2504.07588`).

## Main declarations
- `IsWBVOnOrderInterval`: functions of weakly bounded variation on a cone order interval
  `ConeOrderInterval C a b` in an ordered real vector space `(Y, C)`.
- `IsWBV`: functions of weakly bounded variation on a real closed interval `Set.Icc a b`.
- `WeakRel`: the weak relation $f_1 \sim_{x^*} f_2$ induced on functions $[a, b] \to \mathbb{X}$ by
  a nonzero bounded linear functional $x^* \in \mathbb{X}^* \setminus \{0\}$ (Definition 3.10).
- `weakRel_tfae`: five-way characterization of $f_1 \sim_{x^*} f_2$ via self-orthogonality in
  $\mathbb{R}$, range inclusion, span inclusion, and closed-span inclusion in $\ker x^*$
  (Proposition 3.11).
- `closure_span_range_sub_ne_univ_of_weakRel`, `exists_weakRel_of_closure_span_range_sub_ne_univ`,
  and `exists_weakRel_iff_closure_span_range_sub_ne_univ`: Hahn–Banach characterization of weak
  relatedness via properness of $\overline{\mathrm{Span}(\mathrm{Range}(f_1 - f_2))}$
  (Corollary 3.12).
- `not_weakRel_of_dense_span_range_sub`: density of
  $\mathrm{Span}(\mathrm{Range}(f_1 - f_2))$ precludes weak relatedness by any $x^* \ne 0$
  (Corollary 3.13).
- `eqOn_Icc_of_forall_weakRel`: weak relatedness by every $x^* \in \mathbb{X}^* \setminus \{0\}$
  implies pointwise equality on $[a, b]$ (Proposition 3.14).
- `weakRel_equivalence`: for fixed $x^* \ne 0$, $\sim_{x^*}$ is an equivalence relation
  (Proposition 3.15).

## Source correspondence
- `main.tex`, Definition 2.7 (`[VS17, Definition 1.4]`),
  Definition 3.10, Proposition 3.11, Corollary 3.12,
  Corollary 3.13, Proposition 3.14, Proposition 3.15.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2504_07588

section WBV

open scoped ENNReal

/-- The preorder on a real vector space `Y` induced by a pointed cone `C` via `ConeLe C`. -/
@[instance_reducible, expose]
def conePreorder {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (C : PointedCone ℝ Y) :
    Preorder Y where
  le := ConeLe C
  le_refl := coneLe_refl C
  le_trans _ _ _ := coneLe_trans

@[simp]
theorem conePreorder_le_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (C : PointedCone ℝ Y)
    (x y : Y) : (conePreorder C).le x y ↔ ConeLe C x y :=
  Iff.rfl

/-- The preorder on the order interval `ConeOrderInterval C a b` induced by `ConeLe C`. -/
@[instance_reducible, expose]
def coneOrderIntervalPreorder {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : PointedCone ℝ Y) (a b : Y) : Preorder (ConeOrderInterval C a b) where
  le x y := ConeLe C x.1 y.1
  le_refl x := coneLe_refl C x.1
  le_trans _ _ _ := coneLe_trans

@[simp]
theorem coneOrderIntervalPreorder_le_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : PointedCone ℝ Y) (a b : Y) (x y : ConeOrderInterval C a b) :
    (coneOrderIntervalPreorder C a b).le x y ↔ ConeLe C x.1 y.1 :=
  Iff.rfl

/-- Extended total variation of `g : Y → ℝ` on the order interval `ConeOrderInterval C a b`
with respect to the cone preorder `coneOrderIntervalPreorder C a b` induced by `ConeLe C`. -/
noncomputable def coneIntervalEVariation {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : PointedCone ℝ Y) (a b : Y) (g : Y → ℝ) : ℝ≥0∞ :=
  let _ := coneOrderIntervalPreorder C a b
  ⨆ p : ℕ × { u : ℕ → ConeOrderInterval C a b // Monotone u },
    ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i))

theorem coneIntervalEVariation_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : PointedCone ℝ Y) (a b : Y) (g : Y → ℝ) :
    coneIntervalEVariation C a b g =
      let _ := coneOrderIntervalPreorder C a b
      ⨆ p : ℕ × { u : ℕ → ConeOrderInterval C a b // Monotone u },
        ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) := by
  unfold coneIntervalEVariation
  rfl

/-- Definition 2.7 (`[VS17, Definition 1.4]`): `f : Y → X` is of weakly bounded variation
(a WBV-function) on the cone order interval `ConeOrderInterval C a b` if `x* ∘ f` has finite
total variation on `ConeOrderInterval C a b` (with respect to the cone order induced by `ConeLe C`)
for every bounded linear functional `x* : StrongDual ℝ X`. -/
def IsWBVOnOrderInterval {Y X : Type*} [AddCommGroup Y] [Module ℝ Y] (C : PointedCone ℝ Y)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : Y) (f : Y → X) : Prop :=
  ∀ xstar : StrongDual ℝ X, coneIntervalEVariation C a b (fun t ↦ xstar (f t)) ≠ ∞

@[simp]
theorem isWBVOnOrderInterval_iff {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : PointedCone ℝ Y) [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : Y) (f : Y → X) :
    IsWBVOnOrderInterval C a b f ↔
      ∀ xstar : StrongDual ℝ X, coneIntervalEVariation C a b (fun t ↦ xstar (f t)) ≠ ∞ :=
  Iff.rfl

/-- Constant functions have weakly bounded variation on any cone order interval. -/
theorem isWBVOnOrderInterval_const {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : PointedCone ℝ Y) [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : Y) (c : X) :
    IsWBVOnOrderInterval C a b (fun _ ↦ c) := by
  intro xstar
  rw [coneIntervalEVariation_def]
  have hzero :
      (let _ := coneOrderIntervalPreorder C a b
      ⨆ p : ℕ × { u : ℕ → ConeOrderInterval C a b // Monotone u },
        ∑ i ∈ Finset.range p.1, edist (xstar c) (xstar c)) = 0 := by
    simp
  rw [hzero]
  exact ENNReal.zero_ne_top

/-- Definition 2.7 (`[VS17, Definition 1.4]`) specialized to a real closed interval `Set.Icc a b`:
`f : ℝ → X` is of weakly bounded variation on `[a, b]` if `x* ∘ f` has bounded variation on
`Set.Icc a b` for every bounded linear functional `x* : StrongDual ℝ X`. -/
def IsWBV {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : ℝ) (f : ℝ → X) : Prop :=
  ∀ xstar : StrongDual ℝ X, BoundedVariationOn (fun t ↦ xstar (f t)) (Set.Icc a b)

@[simp]
theorem isWBV_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : ℝ) (f : ℝ → X) :
    IsWBV a b f ↔
      ∀ xstar : StrongDual ℝ X, BoundedVariationOn (fun t ↦ xstar (f t)) (Set.Icc a b) :=
  Iff.rfl

/-- Constant functions have weakly bounded variation on `[a, b]`. -/
theorem isWBV_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : ℝ) (c : X) :
    IsWBV a b (fun _ ↦ c) := by
  intro xstar
  rw [BoundedVariationOn, eVariationOn]
  have hzero :
      (⨆ p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Set.Icc a b },
        ∑ i ∈ Finset.range p.1, edist (xstar c) (xstar c)) = 0 := by
    simp
  rw [hzero]
  exact ENNReal.zero_ne_top

/-- Monotonicity of `IsWBV` under subintervals. -/
theorem IsWBV.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b c d : ℝ}
    {f : ℝ → X} (hf : IsWBV a b f) (hsub : Set.Icc c d ⊆ Set.Icc a b) : IsWBV c d f :=
  fun xstar ↦ (hf xstar).mono hsub

end WBV

section WeakRelation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Definition 3.10: two functions `f₁, f₂ : ℝ → X` are weakly related by a nonzero
bounded linear functional `xstar : StrongDual ℝ X` on `[a, b]` (denoted `f₁ ~_{x*} f₂`) if
`xstar (f₁ t - f₂ t) = 0` for all `t ∈ Set.Icc a b`. -/
def WeakRel (xstar : StrongDual ℝ X) (_hxstar : xstar ≠ 0) (a b : ℝ) (f₁ f₂ : ℝ → X) : Prop :=
  ∀ t ∈ Set.Icc a b, xstar (f₁ t - f₂ t) = 0

theorem weakRel_def (xstar : StrongDual ℝ X) (hxstar : xstar ≠ 0) (a b : ℝ) (f₁ f₂ : ℝ → X) :
    WeakRel xstar hxstar a b f₁ f₂ = ∀ t ∈ Set.Icc a b, xstar (f₁ t - f₂ t) = 0 := by
  unfold WeakRel
  rfl

@[simp]
theorem weakRel_self (xstar : StrongDual ℝ X) (hxstar : xstar ≠ 0) (a b : ℝ) (f : ℝ → X) :
    WeakRel xstar hxstar a b f f := by
  intro t _
  simp

/-- Equivalent formulation of `WeakRel` in Definition 3.10: `xstar (f₁ t) = xstar (f₂ t)` for
all `t ∈ Set.Icc a b`. -/
theorem weakRel_iff_eq {xstar : StrongDual ℝ X} {hxstar : xstar ≠ 0} {a b : ℝ} {f₁ f₂ : ℝ → X} :
    WeakRel xstar hxstar a b f₁ f₂ ↔ ∀ t ∈ Set.Icc a b, xstar (f₁ t) = xstar (f₂ t) := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hsub := h t ht
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  · rw [map_sub, h t ht, sub_self]

/-- Symmetry of the weak relation (remark following Definition 3.10). -/
theorem weakRel_symm {xstar : StrongDual ℝ X} {hxstar : xstar ≠ 0} {a b : ℝ} {f₁ f₂ : ℝ → X}
    (h : WeakRel xstar hxstar a b f₁ f₂) : WeakRel xstar hxstar a b f₂ f₁ := by
  rw [weakRel_iff_eq] at h ⊢
  exact fun t ht ↦ (h t ht).symm

/-- Transitivity of the weak relation. -/
theorem weakRel_trans {xstar : StrongDual ℝ X} {hxstar : xstar ≠ 0} {a b : ℝ}
    {f₁ f₂ f₃ : ℝ → X} (h₁₂ : WeakRel xstar hxstar a b f₁ f₂)
    (h₂₃ : WeakRel xstar hxstar a b f₂ f₃) : WeakRel xstar hxstar a b f₁ f₃ := by
  rw [weakRel_iff_eq] at h₁₂ h₂₃ ⊢
  exact fun t ht ↦ (h₁₂ t ht).trans (h₂₃ t ht)

/-- Weakly related functions have identical scalar projections under `xstar` on `[a, b]`, so
bounded variation of `xstar ∘ f₁` is equivalent to bounded variation of `xstar ∘ f₂`. -/
theorem boundedVariationOn_iff_of_weakRel {xstar : StrongDual ℝ X} {hxstar : xstar ≠ 0} {a b : ℝ}
    {f₁ f₂ : ℝ → X} (h : WeakRel xstar hxstar a b f₁ f₂) :
    BoundedVariationOn (fun t ↦ xstar (f₁ t)) (Set.Icc a b) ↔
      BoundedVariationOn (fun t ↦ xstar (f₂ t)) (Set.Icc a b) := by
  have heq : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc a b → edist (xstar (f₁ t)) (xstar (f₂ t)) = 0 := by
    intro t ht
    rw [edist_eq_zero]
    exact (weakRel_iff_eq.mp h) t ht
  simp only [BoundedVariationOn, eVariationOn.eq_of_edist_zero_on heq]

private theorem eq_zero_iff_orthogonal_self {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : AbsolutelyOrderedSpace Y) (y : Y) : y = 0 ↔ A.Orthogonal y y := by
  rw [A.orthogonal_iff, sub_self, A.abs_zero]
  constructor
  · rintro rfl
    simp
  · intro horth
    have h2 : (2 : ℝ) • A.abs y = 0 := by
      rw [two_smul]
      exact horth.symm
    have habs : A.abs y = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hpos : y ∈ A.cone := by
      have h := A.abs_add_mem_cone y
      rwa [habs, zero_add] at h
    have hneg : -y ∈ A.cone := by
      have h := A.abs_sub_mem_cone y
      rwa [habs, zero_sub] at h
    exact A.eq_zero_of_mem_of_neg_mem hpos hneg

/-- Proposition 3.11: five-way equivalence characterizing when `f₁` and `f₂` are
weakly related by `xstar ≠ 0` on `[a, b]`. -/
theorem weakRel_tfae (xstar : StrongDual ℝ X) (hxstar : xstar ≠ 0) (a b : ℝ) (f₁ f₂ : ℝ → X) :
    List.TFAE
      [ WeakRel xstar hxstar a b f₁ f₂,
        ∀ t ∈ Set.Icc a b,
          (AbsolutelyOrderedSpace.ofVectorLattice (X := ℝ)).Orthogonal
            (xstar ((f₁ - f₂) t)) (xstar ((f₁ - f₂) t)),
        (fun t ↦ (f₁ - f₂) t) '' Set.Icc a b ⊆ (LinearMap.ker (xstar : X →ₗ[ℝ] ℝ) : Set X),
        (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) ⊆
          (LinearMap.ker (xstar : X →ₗ[ℝ] ℝ) : Set X),
        closure (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) ⊆
          (LinearMap.ker (xstar : X →ₗ[ℝ] ℝ) : Set X) ] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
    · exact (eq_zero_iff_orthogonal_self _ _).mp (h t ht)
    · exact (eq_zero_iff_orthogonal_self _ _).mpr (h t ht)
  tfae_have 1 ↔ 3 := by
    rw [Set.image_subset_iff]
    rfl
  tfae_have 3 ↔ 4 := by
    refine ⟨fun h ↦ Submodule.span_le.mpr h, fun h ↦ Set.Subset.trans Submodule.subset_span h⟩
  tfae_have 4 ↔ 5 := by
    have hclosed : IsClosed (LinearMap.ker (xstar : X →ₗ[ℝ] ℝ) : Set X) :=
      isClosed_eq xstar.continuous continuous_const
    exact ⟨fun h ↦ hclosed.closure_subset_iff.mpr h,
      fun h ↦ Set.Subset.trans subset_closure h⟩
  tfae_finish

/-- Corollary 3.12 (`\label{16}`, forward direction): if `f₁` and `f₂` are weakly related by
some nonzero functional `xstar : StrongDual ℝ X`, then the closed linear span of
`Range (f₁ - f₂)` on `[a, b]` is not the whole space `X`. -/
theorem closure_span_range_sub_ne_univ_of_weakRel {xstar : StrongDual ℝ X} (hxstar : xstar ≠ 0)
    {a b : ℝ} {f₁ f₂ : ℝ → X} (h : WeakRel xstar hxstar a b f₁ f₂) :
    closure (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) ≠ Set.univ := by
  have hsub :
      closure (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) ⊆
        (LinearMap.ker (xstar : X →ₗ[ℝ] ℝ) : Set X) :=
    ((weakRel_tfae xstar hxstar a b f₁ f₂).out 1 5).mp h
  intro huniv
  apply hxstar
  ext x
  have hx : x ∈ (LinearMap.ker (xstar : X →ₗ[ℝ] ℝ) : Set X) := hsub (huniv ▸ Set.mem_univ x)
  simpa using hx

/-- Corollary 3.12 (`\label{16}`, converse): if the closed linear span of `Range (f₁ - f₂)` on
`[a, b]` is a proper subset of `X`, then there exists a nonzero functional `ystar : StrongDual ℝ X`
such that `f₁` and `f₂` are weakly related by `ystar`. -/
theorem exists_weakRel_of_closure_span_range_sub_ne_univ {a b : ℝ} {f₁ f₂ : ℝ → X}
    (h : closure (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) ≠ Set.univ) :
    ∃ (ystar : StrongDual ℝ X) (hystar : ystar ≠ 0), WeakRel ystar hystar a b f₁ f₂ := by
  let S : Submodule ℝ X := Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b)
  let Y : Submodule ℝ X := S.topologicalClosure
  have hY_coe :
      (Y : Set X) = closure (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) :=
    Submodule.topologicalClosure_coe S
  have hY_ne : (Y : Set X) ≠ Set.univ := hY_coe ▸ h
  have hex : ∃ x₀ : X, x₀ ∉ (Y : Set X) := by
    by_contra hforall
    push Not at hforall
    exact hY_ne (Set.eq_univ_of_forall hforall)
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨ystar, u, hy_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point Y.convex S.isClosed_topologicalClosure hx₀
  have hu_pos : 0 < u := by
    have h0 := hy_lt 0 Y.zero_mem
    simpa using h0
  have hystar_ne : ystar ≠ 0 := by
    intro h0
    rw [h0] at hu_lt
    simp at hu_lt
    linarith
  have hsub :
      closure (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) ⊆
        (LinearMap.ker (ystar : X →ₗ[ℝ] ℝ) : Set X) := by
    rw [← hY_coe]
    intro y hy
    change ystar y = 0
    by_contra hy_ne
    let r : ℝ := (u + 1) / ystar y
    have hry_mem : r • y ∈ (Y : Set X) := Y.smul_mem r hy
    have hry_lt : ystar (r • y) < u := hy_lt (r • y) hry_mem
    rw [map_smul, smul_eq_mul] at hry_lt
    have hmul : r * ystar y = u + 1 := div_mul_cancel₀ (u + 1) hy_ne
    linarith
  exact ⟨ystar, hystar_ne, ((weakRel_tfae ystar hystar_ne a b f₁ f₂).out 5 1).mp hsub⟩

/-- Corollary 3.12 (`\label{16}`, combined equivalence): `f₁` and `f₂` are weakly related by some
nonzero bounded linear functional if and only if the closed linear span of `Range (f₁ - f₂)` on
`[a, b]` is not all of `X`. -/
theorem exists_weakRel_iff_closure_span_range_sub_ne_univ {a b : ℝ} {f₁ f₂ : ℝ → X} :
    (∃ (xstar : StrongDual ℝ X) (hxstar : xstar ≠ 0), WeakRel xstar hxstar a b f₁ f₂) ↔
      closure (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X) ≠ Set.univ :=
  ⟨fun ⟨_, hxstar, h⟩ ↦ closure_span_range_sub_ne_univ_of_weakRel hxstar h,
    exists_weakRel_of_closure_span_range_sub_ne_univ⟩

/-- Corollary 3.13: if `Span (Range (f₁ - f₂))` on `[a, b]` is dense in `X`, then `f₁` and `f₂`
are not weakly related by any nonzero bounded linear functional `xstar : StrongDual ℝ X`. -/
theorem not_weakRel_of_dense_span_range_sub {a b : ℝ} {f₁ f₂ : ℝ → X}
    (hdense : Dense (Submodule.span ℝ ((fun t ↦ (f₁ - f₂) t) '' Set.Icc a b) : Set X))
    (xstar : StrongDual ℝ X) (hxstar : xstar ≠ 0) :
    ¬ WeakRel xstar hxstar a b f₁ f₂ := fun hrel ↦
  closure_span_range_sub_ne_univ_of_weakRel hxstar hrel hdense.closure_eq

/-- Proposition 3.14: if `f₁` and `f₂` are weakly related by every nonzero bounded
linear functional `xstar : StrongDual ℝ X`, then `f₁` and `f₂` coincide on `[a, b]`. -/
theorem eqOn_Icc_of_forall_weakRel {a b : ℝ} {f₁ f₂ : ℝ → X}
    (h : ∀ (xstar : StrongDual ℝ X) (hxstar : xstar ≠ 0), WeakRel xstar hxstar a b f₁ f₂) :
    ∀ t ∈ Set.Icc a b, f₁ t = f₂ t := by
  intro t ht
  by_contra hne
  have hv_norm : ‖f₁ t - f₂ t‖ ≠ 0 := mt norm_eq_zero.mp (sub_ne_zero.mpr hne)
  obtain ⟨xstar, hxstar_norm, hxstar_apply⟩ := exists_dual_vector (𝕜 := ℝ) (f₁ t - f₂ t) hv_norm
  have hxstar_ne : xstar ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hxstar_norm
    exact zero_ne_one hxstar_norm
  have hzero : xstar (f₁ t - f₂ t) = 0 := h xstar hxstar_ne t ht
  rw [hxstar_apply] at hzero
  exact hv_norm hzero

/-- Proposition 3.15: for a fixed nonzero functional `xstar : StrongDual ℝ X`,
the weak relation `WeakRel xstar hxstar a b` is an equivalence relation on functions `ℝ → X`. -/
theorem weakRel_equivalence (xstar : StrongDual ℝ X) (hxstar : xstar ≠ 0) (a b : ℝ) :
    Equivalence (WeakRel xstar hxstar a b) where
  refl := weakRel_self xstar hxstar a b
  symm := weakRel_symm
  trans := weakRel_trans

end WeakRelation

end Papers.arxiv_2504_07588

end
