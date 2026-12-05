module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15425.PositiveFunctionals

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Complex Positive Discretization, Tchakaloff Deduction, and Node Suitability

Extension of positive discretizability from real to `𝕜`-linear functionals (`𝕜 ∈ {ℝ, ℂ}`) via
real-preserving functionals and nonnegative cones `ker₊(Re ∘ Λ_S)`, deduction of the second proof
of Bisgaard–Tchakaloff quadrature, and three-way characterizations of finite node sets suitable
for exact `𝕜`-, `ℝ`-, and `ℝ≥0`-weighted discretization in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.realPartFunctional_discretization_iff`,
  `isPositivelyDiscretizable_iff_realPreserving_and_realPart`: equivalence between positive
  discretizability of `L : V →ₗ[𝕜] 𝕜` and of its associated `realPartFunctional` on `reSubspace V`
  with identical nodes and weights.
* `Papers.arxiv_2511_15425.restrictLinearMap`, `reRestrictLinearMap`, `reFunctional`,
  `reFunctionalVec`, `kerNonneg`, `kerNonnegScalar`, `ker_subset_of_kerNonneg_subset`,
  `ker_re_subset_of_kerNonneg_re_subset`: restriction maps, real-part functionals, nonnegative
  cones `ker₊(R)`, and `ker₊(Re ∘ Λ_S) ⊆ ker₊(Re ∘ L) → ker(Re ∘ Λ_S) ≤ ker(Re ∘ L)`.
* `Papers.arxiv_2511_15425.exists_pos_discretization_le_effDim`,
  `exists_pos_discretization_effDim`, `isPositivelyDiscretizable_iff_exists_set`,
  `exists_tchakaloff_via_positiveFunctionals`: complex positive-discretizability theorem with
  `effDim V` node bound and the functional-analytic proof of Bisgaard–Tchakaloff quadrature.
* `Papers.arxiv_2511_15425.IsSuitableNodes`, `IsRealSuitableNodes`, `IsNonnegSuitableNodes`,
  `isSuitableNodes_iff_mem_linHull`, `isSuitableNodes_iff_ker_subset`,
  `isSuitableNodes_threeWay`, `isRealSuitableNodes_iff_mem_linHull`,
  `isRealSuitableNodes_iff_ker_re_subset`, `isRealSuitableNodes_threeWay`,
  `isNonnegSuitableNodes_iff_mem_coneHull`, `isNonnegSuitableNodes_iff_eq_zero_or_exists_subset`,
  `isNonnegSuitableNodes_threeWay`: three-way node-set suitability equivalences in `𝕜`, `ℝ`, and
  `ℝ≥0`.

## Source correspondence

* `arXiv:2511.15425v1`, Section 3 (`lem:pos_functionals_2`, `lem3`, `thm:pos_functionals_2`):
  `realPartFunctional_discretization_iff`,
  `isPositivelyDiscretizable_iff_realPreserving_and_realPart`, `restrictLinearMap`,
  `reRestrictLinearMap`, `reFunctional`, `reFunctionalVec`, `kerNonneg`, `kerNonnegScalar`,
  `ker_re_subset_of_kerNonneg_re_subset`, `exists_pos_discretization_le_effDim`,
  `exists_pos_discretization_effDim`, `isPositivelyDiscretizable_iff_exists_set`.
* `arXiv:2511.15425v1`, Section 3 (second proof of `thm:tchak` via `thm:pos_functionals_2`):
  `exists_tchakaloff_via_positiveFunctionals`.
* `arXiv:2511.15425v1`, Section 3 (`prop:Nopt`, `cond:cone_inclusion`): `IsSuitableNodes`,
  `IsRealSuitableNodes`, `IsNonnegSuitableNodes`, `isSuitableNodes_iff_mem_linHull`,
  `isSuitableNodes_iff_ker_subset`, `isSuitableNodes_threeWay`,
  `isRealSuitableNodes_iff_mem_linHull`, `isRealSuitableNodes_iff_ker_re_subset`,
  `isRealSuitableNodes_threeWay`, `isNonnegSuitableNodes_iff_mem_coneHull`,
  `isNonnegSuitableNodes_iff_eq_zero_or_exists_subset`, `isNonnegSuitableNodes_threeWay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators NNReal

/-! ### 1. Complex Positive Discretizability and Second Proof of Tchakaloff Quadrature -/

section ComplexPositiveDiscretization

private lemma coe_real_smul_sub {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (r : ℝ) (f : V) : r • f = (r : 𝕜) • f :=
  Subtype.ext (by ext ω; simp [RCLike.real_smul_eq_coe_mul])

/-- A real-preserving functional `L` and its associated `realPartFunctional L hL` share the exact
same real-weighted discretization nodes and weights. -/
theorem realPartFunctional_discretization_iff {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} (L : V →ₗ[𝕜] 𝕜) (hL : IsRealPreserving L)
    {N : ℕ} (x : Fin N → Ω) (w : Fin N → ℝ) :
    (∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j)) ↔
      ∀ g : reSubspace V, realPartFunctional L hL g = ∑ j, w j * (g : Ω → ℝ) (x j) := by
  constructor
  · intro hdisc g; obtain ⟨f, hf, hfg⟩ := mem_reSubspace_iff.mp g.2
    rw [show g = ⟨reFun (⟨f, hf⟩ : V).1, reFun_mem_reSubspace hf⟩ from Subtype.ext hfg.symm,
      realPartFunctional_re, hdisc ⟨f, hf⟩, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.mul_re, reFun_apply]
  · intro hdisc f; apply RCLike.ext
    · rw [← realPartFunctional_re L hL f, hdisc ⟨reFun f.1, reFun_mem_reSubspace f.2⟩, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.mul_re, reFun_apply]
    · rw [← realPartFunctional_im L hL f, hdisc ⟨imFun f.1, imFun_mem_reSubspace f.2⟩, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.mul_im, imFun_apply]

/-- A `𝕜`-linear functional `L : V →ₗ[𝕜] 𝕜` is positively discretizable iff it is real-preserving
and `realPartFunctional L h` is positively discretizable. -/
theorem isPositivelyDiscretizable_iff_realPreserving_and_realPart {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} (L : V →ₗ[𝕜] 𝕜) :
    IsPositivelyDiscretizable L ↔
      ∃ h : IsRealPreserving L, IsPositivelyDiscretizable (realPartFunctional L h) := by
  constructor
  · intro hLdisc
    obtain ⟨N, x, w, hw, hdisc⟩ := (isPositivelyDiscretizable_iff L).mp hLdisc
    have hreal : IsRealPreserving L := (isRealPreserving_iff L).mpr fun f hf ↦ by
      rw [hdisc f, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [RCLike.mul_im, hf (x j)]
    refine ⟨hreal, (isPositivelyDiscretizable_iff (realPartFunctional L hreal)).mpr
      ⟨N, x, w, hw, fun g ↦ ?_⟩⟩
    simpa using (realPartFunctional_discretization_iff L hreal x w).mp hdisc g
  · rintro ⟨hreal, hLre⟩
    obtain ⟨N, x, w, hw, hdisc⟩ := (isPositivelyDiscretizable_iff _).mp hLre
    refine (isPositivelyDiscretizable_iff L).mpr ⟨N, x, w, hw, ?_⟩
    exact (realPartFunctional_discretization_iff L hreal x w).mpr fun g ↦ by simpa using hdisc g

/-- Restriction linear map `Λ_S : V →ₗ[𝕜] (S → 𝕜)` sending `f ∈ V` to `f|_S`. -/
def restrictLinearMap {Ω 𝕜 : Type*} [Semiring 𝕜] (S : Set Ω)
    (V : Submodule 𝕜 (Ω → 𝕜)) : V →ₗ[𝕜] (S → 𝕜) where
  toFun f x := (f : Ω → 𝕜) x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictLinearMap_def {Ω 𝕜 : Type*} [Semiring 𝕜] (S : Set Ω)
    (V : Submodule 𝕜 (Ω → 𝕜)) (f : V) :
    restrictLinearMap S V f = fun x : S ↦ (f : Ω → 𝕜) x.1 := by rw [restrictLinearMap]; rfl

@[simp, grind =]
theorem restrictLinearMap_apply {Ω 𝕜 : Type*} [Semiring 𝕜] (S : Set Ω)
    (V : Submodule 𝕜 (Ω → 𝕜)) (f : V) (x : S) :
    restrictLinearMap S V f x = (f : Ω → 𝕜) x.1 := by rw [restrictLinearMap]; rfl

/-- Real-part restriction map `Re ∘ Λ_S : V →ₗ[ℝ] (S → ℝ)`. -/
noncomputable def reRestrictLinearMap {Ω 𝕜 : Type*} [RCLike 𝕜] (S : Set Ω)
    (V : Submodule 𝕜 (Ω → 𝕜)) : V →ₗ[ℝ] (S → ℝ) where
  toFun f x := RCLike.re ((f : Ω → 𝕜) x.1)
  map_add' f g := by ext x; simp
  map_smul' r f := by ext x; simp [RCLike.smul_re]

theorem reRestrictLinearMap_def {Ω 𝕜 : Type*} [RCLike 𝕜] (S : Set Ω)
    (V : Submodule 𝕜 (Ω → 𝕜)) (f : V) :
    reRestrictLinearMap S V f = fun x : S ↦ RCLike.re ((f : Ω → 𝕜) x.1) := by
  rw [reRestrictLinearMap]; rfl

@[simp, grind =]
theorem reRestrictLinearMap_apply {Ω 𝕜 : Type*} [RCLike 𝕜] (S : Set Ω)
    (V : Submodule 𝕜 (Ω → 𝕜)) (f : V) (x : S) :
    reRestrictLinearMap S V f x = RCLike.re ((f : Ω → 𝕜) x.1) := by
  rw [reRestrictLinearMap]; rfl

/-- Real part `Re ∘ L : V →ₗ[ℝ] ℝ` of a `𝕜`-linear functional `L : V →ₗ[𝕜] 𝕜`. -/
noncomputable def reFunctional {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : V →ₗ[ℝ] ℝ where
  toFun f := RCLike.re (L f)
  map_add' f g := by simp
  map_smul' r f := by rw [RingHom.id_apply, coe_real_smul_sub, L.map_smul, smul_eq_mul]; simp

theorem reFunctional_def {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : (reFunctional L : V → ℝ) = fun f ↦ RCLike.re (L f) := by
  rw [reFunctional]; rfl

@[simp, grind =]
theorem reFunctional_apply {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (f : V) : reFunctional L f = RCLike.re (L f) := by rw [reFunctional]; rfl

/-- `Unit`-indexed version `Re ∘ L : V →ₗ[ℝ] (Unit → ℝ)` for uniform `kerNonneg` statements. -/
noncomputable def reFunctionalVec {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : V →ₗ[ℝ] (Unit → ℝ) where
  toFun f _ := RCLike.re (L f)
  map_add' f g := by ext; simp
  map_smul' r f := by ext; rw [coe_real_smul_sub, L.map_smul, smul_eq_mul]; simp

theorem reFunctionalVec_def {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : (reFunctionalVec L : V → Unit → ℝ) = fun f _ ↦ RCLike.re (L f) := by
  rw [reFunctionalVec]; rfl

@[simp, grind =]
theorem reFunctionalVec_apply {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (f : V) (u : Unit) : reFunctionalVec L f u = RCLike.re (L f) := by
  rw [reFunctionalVec]; rfl

/-- Nonnegative cone `ker₊(R) = {f ∈ W | ∀ i, 0 ≤ R f i}` of an `ℝ`-linear map
`W →ₗ[ℝ] (I → ℝ)`. -/
def kerNonneg {W : Type*} [AddCommGroup W] [Module ℝ W] {I : Type*}
    (R : W →ₗ[ℝ] (I → ℝ)) : Set W := {f : W | ∀ i, 0 ≤ R f i}

theorem kerNonneg_def {W : Type*} [AddCommGroup W] [Module ℝ W] {I : Type*}
    (R : W →ₗ[ℝ] (I → ℝ)) : kerNonneg R = {f : W | ∀ i, 0 ≤ R f i} := by rw [kerNonneg]

@[simp, grind =]
theorem mem_kerNonneg_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {I : Type*}
    (R : W →ₗ[ℝ] (I → ℝ)) {f : W} : f ∈ kerNonneg R ↔ ∀ i, 0 ≤ R f i := by rw [kerNonneg]; rfl

/-- Scalar nonnegative cone `{f ∈ W | 0 ≤ R f}` of a real functional `R : W →ₗ[ℝ] ℝ`. -/
def kerNonnegScalar {W : Type*} [AddCommGroup W] [Module ℝ W] (R : W →ₗ[ℝ] ℝ) : Set W :=
  {f : W | 0 ≤ R f}

theorem kerNonnegScalar_def {W : Type*} [AddCommGroup W] [Module ℝ W] (R : W →ₗ[ℝ] ℝ) :
    kerNonnegScalar R = {f : W | 0 ≤ R f} := by rw [kerNonnegScalar]

@[simp, grind =]
theorem mem_kerNonnegScalar_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (R : W →ₗ[ℝ] ℝ) {f : W} : f ∈ kerNonnegScalar R ↔ 0 ≤ R f := by rw [kerNonnegScalar]; rfl

/-- Membership in `kerNonneg (reFunctionalVec L)` reduces to `0 ≤ RCLike.re (L f)`. -/
theorem mem_kerNonneg_reFunctionalVec_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) {f : V} : f ∈ kerNonneg (reFunctionalVec L) ↔ 0 ≤ RCLike.re (L f) := by simp

@[simp, grind =]
theorem ker_reFunctionalVec_eq {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) : LinearMap.ker (reFunctionalVec L) = LinearMap.ker (reFunctional L) := by
  ext f; simp [LinearMap.mem_ker, funext_iff]

/-- General implication `ker₊(R₁) ⊆ ker₊(R₂) → ker(R₁) ≤ ker(R₂)` for `ℝ`-linear maps into
function spaces. -/
theorem ker_subset_of_kerNonneg_subset {W : Type*} [AddCommGroup W] [Module ℝ W]
    {I J : Type*} (R₁ : W →ₗ[ℝ] (I → ℝ)) (R₂ : W →ₗ[ℝ] (J → ℝ))
    (hsub : kerNonneg R₁ ⊆ kerNonneg R₂) : LinearMap.ker R₁ ≤ LinearMap.ker R₂ := by
  intro f hf; rw [LinearMap.mem_ker] at hf ⊢
  have h2_pos : f ∈ kerNonneg R₂ := hsub ((mem_kerNonneg_iff R₁).mpr fun i ↦ by simp [hf])
  have h2_neg : -f ∈ kerNonneg R₂ := hsub ((mem_kerNonneg_iff R₁).mpr fun i ↦ by simp [hf])
  ext j
  have hp := (mem_kerNonneg_iff R₂).mp h2_pos j
  have hn := (mem_kerNonneg_iff R₂).mp h2_neg j
  simp only [map_neg, Pi.neg_apply, Pi.zero_apply] at hn ⊢
  linarith

/-- Condition `ker₊(Re ∘ Λ_S) ⊆ ker₊(Re ∘ L)` implies `ker(Re ∘ Λ_S) ≤ ker(Re ∘ L)`. -/
theorem ker_re_subset_of_kerNonneg_re_subset {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} (S : Set Ω) (L : V →ₗ[𝕜] 𝕜)
    (hsub : kerNonneg (reRestrictLinearMap S V) ⊆ kerNonneg (reFunctionalVec L)) :
    LinearMap.ker (reRestrictLinearMap S V) ≤ LinearMap.ker (reFunctional L) := by
  rw [← ker_reFunctionalVec_eq L]; exact ker_subset_of_kerNonneg_subset _ _ hsub

private lemma pad_pos_discretization {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    {L : V →ₗ[𝕜] 𝕜}
    {k : ℕ} (hk : k ≤ effDim V) (x : Fin k → Ω) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hdisc : ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j)) :
    ∃ (x' : Fin (effDim V) → Ω) (w' : Fin (effDim V) → ℝ),
      (∀ j, 0 ≤ w' j) ∧ ∀ f : V, L f = ∑ j, (w' j : 𝕜) * (f : Ω → 𝕜) (x' j) := by
  by_cases hN0 : effDim V = 0
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero (hk.trans_eq hN0); subst hk0
    exact ⟨Fin.elim0 ∘ Fin.cast hN0, Fin.elim0 ∘ Fin.cast hN0, fun j ↦ (Fin.cast hN0 j).elim0,
      fun f ↦ by simpa [hN0] using hdisc f⟩
  · have hΩ : Nonempty Ω := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have hre_bot : reSubspace V = ⊥ := by ext g; simp [Subsingleton.elim g 0]
      exact hN0 (by rw [effDim_def, hre_bot, finrank_bot])
    obtain ⟨ω₀⟩ := hΩ
    let x' : Fin (effDim V) → Ω := fun j ↦ if h : j.1 < k then x ⟨j.1, h⟩ else ω₀
    let w' : Fin (effDim V) → ℝ := fun j ↦ if h : j.1 < k then w ⟨j.1, h⟩ else 0
    refine ⟨x', w', fun j ↦ by dsimp [w']; split_ifs; exacts [hw _, le_rfl], fun f ↦ ?_⟩
    rw [hdisc f]
    let S : Finset (Fin (effDim V)) := Finset.univ.filter fun j : Fin (effDim V) ↦ j.1 < k
    have hsub : (∑ j : Fin (effDim V), (w' j : 𝕜) * (f : Ω → 𝕜) (x' j)) =
        ∑ j ∈ S, (w' j : 𝕜) * (f : Ω → 𝕜) (x' j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      have hnot : ¬j.1 < k := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [w', hnot]
    rw [hsub]
    refine Finset.sum_bij'
      (fun (i : Fin k) _ ↦ (⟨i.1, i.2.trans_le hk⟩ : Fin (effDim V)))
      (fun (j : Fin (effDim V)) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun i _ ↦ by simp [w', x']

/-- Every positively discretizable `𝕜`-linear functional on a finite-dimensional `V` admits a
positive discretization with at most `effDim V` nodes. -/
theorem exists_pos_discretization_le_effDim {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} [FiniteDimensional 𝕜 V]
    {L : V →ₗ[𝕜] 𝕜} (hL : IsPositivelyDiscretizable L) :
    ∃ (k : ℕ) (_ : k ≤ effDim V) (x : Fin k → Ω) (w : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by
  obtain ⟨hreal, hdisc_re⟩ := (isPositivelyDiscretizable_iff_realPreserving_and_realPart L).mp hL
  obtain ⟨k, hk, x, w, hw, hdisc⟩ := exists_pos_discretization_le_finrank_real hdisc_re
  rw [← effDim_def V] at hk
  exact ⟨k, hk, x, w, hw, (realPartFunctional_discretization_iff L hreal x w).mpr hdisc⟩

/-- Every positively discretizable `𝕜`-linear functional on a finite-dimensional `V` admits a
positive discretization with `effDim V` nodes. -/
theorem exists_pos_discretization_effDim {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} [FiniteDimensional 𝕜 V]
    {L : V →ₗ[𝕜] 𝕜} (hL : IsPositivelyDiscretizable L) :
    ∃ (x : Fin (effDim V) → Ω) (w : Fin (effDim V) → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f : V, L f = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by
  obtain ⟨k, hk, x, w, hw, hdisc⟩ := exists_pos_discretization_le_effDim hL
  exact pad_pos_discretization hk x w hw hdisc

/-- A nontrivial `𝕜`-linear functional `L : V →ₗ[𝕜] 𝕜` on a finite-dimensional space `V` is
positively discretizable iff there exists a nonempty `S ⊆ Ω` satisfying the nonnegative and kernel
inclusions for `Re ∘ Λ_S` and `Re ∘ L`. -/
theorem isPositivelyDiscretizable_iff_exists_set {Ω 𝕜 : Type*} [RCLike 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} [FiniteDimensional 𝕜 V] {L : V →ₗ[𝕜] 𝕜} (hL : L ≠ 0) :
    IsPositivelyDiscretizable L ↔
      ∃ S : Set Ω, S.Nonempty ∧
        kerNonneg (reRestrictLinearMap S V) ⊆ kerNonneg (reFunctionalVec L) ∧
        kerNonneg (reRestrictLinearMap S V) ∩ (LinearMap.ker (reFunctional L) : Set V) ⊆
          (LinearMap.ker (reRestrictLinearMap S V) : Set V) := by
  have ne_of_re : ∀ hreal : IsRealPreserving L, realPartFunctional L hreal ≠ 0 :=
    fun hreal h0 ↦ hL (LinearMap.ext fun f ↦ RCLike.ext
      (by rw [← realPartFunctional_re L hreal f, h0]; simp)
      (by rw [← realPartFunctional_im L hreal f, h0]; simp))
  constructor
  · intro hdisc
    obtain ⟨hreal, hdisc_re⟩ :=
      (isPositivelyDiscretizable_iff_realPreserving_and_realPart L).mp hdisc
    obtain ⟨S, hS, hS_pos, hS_ker⟩ :=
      (isPositivelyDiscretizable_iff_exists_set_real (ne_of_re hreal)).mp hdisc_re
    refine ⟨S, hS, fun f hf ↦ ?_, fun f ⟨hf_nn, hf_ker⟩ ↦ ?_⟩
    · rw [mem_kerNonneg_reFunctionalVec_iff, ← realPartFunctional_re L hreal f]
      refine (isSetPositiveFunctional_iff S _).mp hS_pos ⟨reFun f.1, reFun_mem_reSubspace f.2⟩ ?_
      exact (isSetPositiveFun_iff S _).mpr fun ω hω ↦ by
        simpa [reFun_apply] using (mem_kerNonneg_iff _).mp hf ⟨ω, hω⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; ext ⟨ω, hω⟩
      have hker_t : (⟨reFun f.1, reFun_mem_reSubspace f.2⟩ : reSubspace V) ∈
          LinearMap.ker (realPartFunctional L hreal) := by
        rw [LinearMap.mem_ker, realPartFunctional_re]; exact LinearMap.mem_ker.mp hf_ker
      have hf_pos : IsSetPositiveFun S (reFun f.1) :=
        (isSetPositiveFun_iff S _).mpr fun x hx ↦ by
          simpa [reFun_apply] using (mem_kerNonneg_iff _).mp hf_nn ⟨x, hx⟩
      simpa [reFun_apply] using hS_ker _ hker_t hf_pos ω hω
  · rintro ⟨S, hS, h_inc1, h_inc2⟩
    have hker_sub := ker_re_subset_of_kerNonneg_re_subset S L h_inc1
    have hreal : IsRealPreserving L := (isRealPreserving_iff_im_preserved L).mpr fun f hf ↦
      LinearMap.mem_ker.mp (hker_sub (LinearMap.mem_ker.mpr (by ext ⟨ω, _⟩; exact hf ω)))
    refine (isPositivelyDiscretizable_iff_realPreserving_and_realPart L).mpr ⟨hreal,
      (isPositivelyDiscretizable_iff_exists_set_real (ne_of_re hreal)).mpr
        ⟨S, hS, (isSetPositiveFunctional_iff S _).mpr ?_, ?_⟩⟩
    · intro g hg; obtain ⟨f, hf, hfg⟩ := mem_reSubspace_iff.mp g.2
      rw [show g = ⟨reFun (⟨f, hf⟩ : V).1, reFun_mem_reSubspace hf⟩ from Subtype.ext hfg.symm,
        realPartFunctional_re]
      refine (mem_kerNonneg_reFunctionalVec_iff L).mp (h_inc1 ?_)
      exact (mem_kerNonneg_iff _).mpr fun ⟨ω, hω⟩ ↦ by
        simpa [← hfg] using (isSetPositiveFun_iff S _).mp hg ω hω
    · intro g hg_ker hg_pos ω hω; obtain ⟨f, hf, hfg⟩ := mem_reSubspace_iff.mp g.2
      have hg_eq : g = ⟨reFun (⟨f, hf⟩ : V).1, reFun_mem_reSubspace hf⟩ := Subtype.ext hfg.symm
      have hf_ker : ⟨f, hf⟩ ∈ LinearMap.ker (reFunctional L) := by
        rw [LinearMap.mem_ker, reFunctional_apply, ← realPartFunctional_re L hreal ⟨f, hf⟩, ← hg_eq]
        exact LinearMap.mem_ker.mp hg_ker
      have hf_nn : ⟨f, hf⟩ ∈ kerNonneg (reRestrictLinearMap S V) :=
        (mem_kerNonneg_iff _).mpr fun ⟨x, hx⟩ ↦ by
          simpa [← hfg] using (isSetPositiveFun_iff S _).mp hg_pos x hx
      have hres := congr_fun (LinearMap.mem_ker.mp (h_inc2 ⟨hf_nn, hf_ker⟩)) ⟨ω, hω⟩
      simpa [← hfg] using hres

/-- **Second proof of Bisgaard–Tchakaloff quadrature**: for any positive measure space `(Ω, μ)`
and finite-dimensional `𝕜`-subspace `V` of `μ`-integrable functions `Ω → 𝕜`, there exist
`N = effDim V` nodes in `Ω` and nonnegative weights reproducing `∫ f dμ` on `V`. -/
theorem exists_tchakaloff_via_positiveFunctionals {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hInt : ∀ f ∈ V, Integrable f μ) :
    ∃ (x : Fin (effDim V) → Ω) (w : Fin (effDim V) → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f : V, ∫ ω, (f : Ω → 𝕜) ω ∂μ = ∑ j, (w j : 𝕜) * (f : Ω → 𝕜) (x j) := by
  let L_int : V →ₗ[𝕜] 𝕜 :=
    { toFun := fun f ↦ ∫ ω, (f : Ω → 𝕜) ω ∂μ
      map_add' := fun f g ↦ integral_add (hInt f.1 f.2) (hInt g.1 g.2)
      map_smul' := fun c f ↦ integral_smul c (f : Ω → 𝕜) }
  by_cases hL0 : L_int = 0
  · refine pad_pos_discretization (L := L_int) (Nat.zero_le (effDim V)) Fin.elim0 Fin.elim0
      (fun j ↦ j.elim0) fun f ↦ ?_
    simpa [L_int] using LinearMap.ext_iff.mp hL0 f
  · let W₀ : Submodule ℝ (reSubspace V) :=
      { carrier := {g : reSubspace V | (g : Ω → ℝ) =ᵐ[μ] 0}
        zero_mem' := show ((0 : reSubspace V) : Ω → ℝ) =ᵐ[μ] 0 from
          Filter.Eventually.of_forall fun _ ↦ rfl
        add_mem' := fun {g h} hg hh ↦ by
          change (g.1 + h.1 : Ω → ℝ) =ᵐ[μ] 0; filter_upwards [hg, hh] with ω h1 h2; simp [h1, h2]
        smul_mem' := fun c {g} hg ↦ by
          change (c • g.1 : Ω → ℝ) =ᵐ[μ] 0; filter_upwards [hg] with ω h1; simp [h1] }
    let b₀ := Module.finBasis ℝ W₀
    let Nset : Set Ω := {ω : Ω | ∃ g ∈ reSubspace V, g =ᵐ[μ] 0 ∧ g ω ≠ 0}
    have hN_sub : Nset ⊆ ⋃ i, {ω : Ω | ((b₀ i : reSubspace V) : Ω → ℝ) ω ≠ 0} := by
      rintro ω ⟨g, hg_mem, hg_ae, hg_ne⟩
      let gw : W₀ := ⟨⟨g, hg_mem⟩, hg_ae⟩
      by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
      have hgw : gw = ∑ i, b₀.repr gw i • b₀ i := (b₀.sum_repr gw).symm
      have hval := congr_fun (congrArg (fun u : W₀ ↦ ((u : reSubspace V) : Ω → ℝ)) hgw) ω
      simp only [gw, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hnot, mul_zero, Finset.sum_const_zero] at hval
      exact hg_ne hval
    have hN_null : μ Nset = 0 :=
      measure_mono_null hN_sub (measure_iUnion_null fun i ↦ mem_ae_iff.mp (b₀ i).2)
    have hS_ne : Nsetᶜ.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
      have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (hempty ▸ hN_null)
      apply hL0; ext f; simp [L_int, hμ0]
    have hre_int : ∀ f : V, RCLike.re (L_int f) = ∫ ω, RCLike.re ((f : Ω → 𝕜) ω) ∂μ := fun f ↦
      (RCLike.reCLM.integral_comp_comm (hInt f.1 f.2)).symm
    refine exists_pos_discretization_effDim
      ((isPositivelyDiscretizable_iff_exists_set hL0).mpr ⟨Nsetᶜ, hS_ne, ?_, ?_⟩)
    · intro f hf; rw [mem_kerNonneg_reFunctionalVec_iff, hre_int f]
      refine integral_nonneg_of_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
        using (mem_kerNonneg_iff _).mp hf ⟨ω, hω⟩
    · rintro f ⟨hf_nn, hf_ker⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ RCLike.re ((f : Ω → 𝕜) ω) := by
        filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
          using (mem_kerNonneg_iff _).mp hf_nn ⟨ω, hω⟩
      have hae0 : reFun f.1 =ᵐ[μ] 0 := by
        have hint0 : ∫ ω, RCLike.re ((f : Ω → 𝕜) ω) ∂μ = 0 :=
          (hre_int f).symm.trans (LinearMap.mem_ker.mp hf_ker)
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hae_nn
          (RCLike.reCLM.integrable_comp (hInt f.1 f.2))).mp hint0] with ω hω
        simpa [reFun_apply] using hω
      ext ⟨ω, hω⟩; by_contra hne
      exact hω ⟨reFun f.1, reFun_mem_reSubspace f.2, hae0, by simpa [reFun_apply] using hne⟩

end ComplexPositiveDiscretization

/-! ### 2. Suitability Characterizations of Finite Node Sets -/

section NodeSuitability

/-- A finite node set `P : Finset Ω` is suitable for exact discretization of `L : V →ₗ[𝕜] 𝕜` with
weights in `𝕜` if `L f = ∑ x ∈ P, w x * f x` for some `w : Ω → 𝕜`. -/
def IsSuitableNodes {Ω 𝕜 : Type*} [Semiring 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) : Prop :=
  ∃ w : Ω → 𝕜, ∀ f : V, L f = ∑ x ∈ P, w x * (f : Ω → 𝕜) x

theorem isSuitableNodes_def {Ω 𝕜 : Type*} [Semiring 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsSuitableNodes L P ↔ ∃ w : Ω → 𝕜, ∀ f : V, L f = ∑ x ∈ P, w x * (f : Ω → 𝕜) x := by
  rw [IsSuitableNodes]

@[simp, grind =]
theorem isSuitableNodes_iff {Ω 𝕜 : Type*} [Semiring 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsSuitableNodes L P ↔ ∃ w : Ω → 𝕜, ∀ f : V, L f = ∑ x ∈ P, w x * (f : Ω → 𝕜) x := by
  rw [isSuitableNodes_def]

/-- A finite node set `P : Finset Ω` is suitable for exact discretization of `L : V →ₗ[𝕜] 𝕜` with
real weights if `L f = ∑ x ∈ P, (w x : 𝕜) * f x` for some `w : Ω → ℝ`. -/
def IsRealSuitableNodes {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) : Prop :=
  ∃ w : Ω → ℝ, ∀ f : V, L f = ∑ x ∈ P, (w x : 𝕜) * (f : Ω → 𝕜) x

theorem isRealSuitableNodes_def {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsRealSuitableNodes L P ↔ ∃ w : Ω → ℝ, ∀ f : V, L f = ∑ x ∈ P, (w x : 𝕜) * (f : Ω → 𝕜) x := by
  rw [IsRealSuitableNodes]

@[simp, grind =]
theorem isRealSuitableNodes_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsRealSuitableNodes L P ↔ ∃ w : Ω → ℝ, ∀ f : V, L f = ∑ x ∈ P, (w x : 𝕜) * (f : Ω → 𝕜) x := by
  rw [isRealSuitableNodes_def]

/-- A finite node set `P : Finset Ω` is suitable for exact discretization of `L : V →ₗ[𝕜] 𝕜` with
nonnegative weights if `L f = ∑ x ∈ P, (w x : 𝕜) * f x` for some `w : Ω → ℝ` nonnegative on `P`. -/
def IsNonnegSuitableNodes {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) : Prop :=
  ∃ w : Ω → ℝ, (∀ x ∈ P, 0 ≤ w x) ∧ ∀ f : V, L f = ∑ x ∈ P, (w x : 𝕜) * (f : Ω → 𝕜) x

theorem isNonnegSuitableNodes_def {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsNonnegSuitableNodes L P ↔ ∃ w : Ω → ℝ, (∀ x ∈ P, 0 ≤ w x) ∧
      ∀ f : V, L f = ∑ x ∈ P, (w x : 𝕜) * (f : Ω → 𝕜) x := by rw [IsNonnegSuitableNodes]

@[simp, grind =]
theorem isNonnegSuitableNodes_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    (L : V →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsNonnegSuitableNodes L P ↔ ∃ w : Ω → ℝ, (∀ x ∈ P, 0 ≤ w x) ∧
      ∀ f : V, L f = ∑ x ∈ P, (w x : 𝕜) * (f : Ω → 𝕜) x := by rw [isNonnegSuitableNodes_def]

private lemma eq_of_eqOn_span_range {Ω 𝕜 : Type*} [Semiring 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (T₁ T₂ : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜)
    (h : ∀ i : Fin n, T₁ ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩ =
      T₂ ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩) : T₁ = T₂ := by
  ext ⟨f, hf⟩
  induction hf using Submodule.span_induction with
  | mem _ hg => rcases hg with ⟨i, rfl⟩; exact h i
  | zero => change T₁ 0 = T₂ 0; simp
  | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    change T₁ (⟨g₁, hg₁⟩ + ⟨g₂, hg₂⟩) = T₂ (⟨g₁, hg₁⟩ + ⟨g₂, hg₂⟩)
    rw [map_add, map_add, ih₁, ih₂]
  | smul c g hg ih =>
    change T₁ (c • ⟨g, hg⟩) = T₂ (c • ⟨g, hg⟩); rw [map_smul, map_smul, ih]

private def evalFinsetLinearMap {Ω 𝕜 : Type*} [CommSemiring 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) (P : Finset Ω) (w : Ω → 𝕜) : V →ₗ[𝕜] 𝕜 where
  toFun f := ∑ x ∈ P, w x * (f : Ω → 𝕜) x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def evalFinsetRealLinearMap {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) (P : Finset Ω) (w : Ω → ℝ) : V →ₗ[𝕜] 𝕜 where
  toFun f := ∑ x ∈ P, (w x : 𝕜) * (f : Ω → 𝕜) x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma factor_through_finset_eval {Ω F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] (P : Finset Ω) (R : W →ₗ[F] (↥(P : Set Ω) → F)) (T : W →ₗ[F] F)
    (hker : LinearMap.ker R ≤ LinearMap.ker T) :
    ∃ w : Ω → F, ∀ f : W, T f = ∑ x : ↥(P : Set Ω), w x.1 * R f x := by
  classical
  let ψ₀ : LinearMap.range R →ₗ[F] F :=
    ((LinearMap.ker R).liftQ T hker).comp R.quotKerEquivRange.symm.toLinearMap
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range R)
  let ψ : (↥(P : Set Ω) → F) →ₗ[F] F := ψ₀.comp ((LinearMap.range R).projectionOnto U hU)
  have hψ : ∀ f : W, ψ (R f) = T f := fun f ↦ by
    change ψ₀ ((LinearMap.range R).projectionOnto U hU (R.rangeRestrict f)) = T f
    rw [Submodule.projectionOnto_apply_left hU (R.rangeRestrict f)]
    have hq : R.quotKerEquivRange.symm (R.rangeRestrict f) = Submodule.Quotient.mk f := by
      apply R.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext; rfl
    change (LinearMap.ker R).liftQ T hker (R.quotKerEquivRange.symm (R.rangeRestrict f)) = T f
    rw [hq]; rfl
  let w : Ω → F := fun x ↦ if hx : x ∈ P then ψ (Pi.single ⟨x, Finset.mem_coe.mpr hx⟩ 1) else 0
  refine ⟨w, fun f ↦ ?_⟩
  rw [← hψ f]
  have hRf : R f = ∑ x : ↥(P : Set Ω), R f x • Pi.single x (1 : F) := by
    ext y; simp [Pi.single_apply]
  conv_lhs => rw [hRf, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [w, Finset.mem_coe.mp x.2, smul_eq_mul, mul_comm]

private lemma mem_span_finset_image_iff {Ω F M : Type*} [Semiring F] [AddCommMonoid M]
    [Module F M] (P : Finset Ω) (v : Ω → M) (y : M) :
    y ∈ Submodule.span F (v '' (P : Set Ω)) ↔ ∃ w : Ω → F, y = ∑ x ∈ P, w x • v x := by
  classical
  constructor
  · intro hy
    have himg : v '' (P : Set Ω) = Set.range (fun x : P ↦ v x.1) := by ext z; simp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (himg ▸ hy)
    refine ⟨fun x ↦ if hx : x ∈ P then c ⟨x, hx⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_attach (s := P)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp
  · rintro ⟨w, rfl⟩
    exact Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- Node set `P` is `𝕜`-suitable for `L` iff `φL ∈ linHull 𝕜 (φVec '' P)`. -/
theorem isSuitableNodes_iff_mem_linHull {Ω 𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    IsSuitableNodes L P ↔ φL ∈ linHull 𝕜 (φVec '' (P : Set Ω)) := by
  let V := Submodule.span 𝕜 (Set.range φ)
  let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
  change IsSuitableNodes L P ↔ φL ∈ linHull 𝕜 (φVec '' (P : Set Ω))
  rw [isSuitableNodes_iff, mem_linHull_iff, mem_span_finset_image_iff]
  constructor
  · rintro ⟨w, hdisc⟩
    exact ⟨w, funext fun i ↦ by
      simpa [φL, φVec, Finset.sum_apply, smul_eq_mul] using
        hdisc ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun f ↦ LinearMap.ext_iff.mp (eq_of_eqOn_span_range φ L
      (evalFinsetLinearMap V P w) fun i ↦ ?_) f⟩
    simpa [evalFinsetLinearMap, φL, φVec, Finset.sum_apply, smul_eq_mul] using congr_fun hw i

/-- Node set `P` is `𝕜`-suitable for `L` iff `ker Λ_P ≤ ker L`. -/
theorem isSuitableNodes_iff_ker_subset {Ω 𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsSuitableNodes L P ↔
      LinearMap.ker (restrictLinearMap (P : Set Ω) (Submodule.span 𝕜 (Set.range φ))) ≤
        LinearMap.ker L := by
  let V := Submodule.span 𝕜 (Set.range φ)
  let R := restrictLinearMap (P : Set Ω) V
  rw [isSuitableNodes_iff]
  constructor
  · rintro ⟨w, hdisc⟩ f hf; rw [LinearMap.mem_ker] at hf ⊢; rw [hdisc f]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hfx := congr_fun hf ⟨x, hx⟩
      simp only [restrictLinearMap_apply, Pi.zero_apply] at hfx
      simp [hfx]
  · intro hker; obtain ⟨w, hw⟩ := factor_through_finset_eval P R L hker
    refine ⟨w, fun f ↦ (hw f).trans ?_⟩
    rw [← Finset.sum_attach (s := P)]
    exact Finset.sum_bij (fun x _ ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext (congrArg Subtype.val h))
      (fun b _ ↦ ⟨⟨b.1, Finset.mem_coe.mp b.2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl

/-- Three-way characterization of `𝕜`-suitability of `P : Finset Ω`. -/
theorem isSuitableNodes_threeWay {Ω 𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    (IsSuitableNodes L P ↔ φL ∈ linHull 𝕜 (φVec '' (P : Set Ω))) ∧
      (φL ∈ linHull 𝕜 (φVec '' (P : Set Ω)) ↔
        LinearMap.ker (restrictLinearMap (P : Set Ω) (Submodule.span 𝕜 (Set.range φ))) ≤
          LinearMap.ker L) :=
  ⟨isSuitableNodes_iff_mem_linHull φ L P,
    (isSuitableNodes_iff_mem_linHull φ L P).symm.trans (isSuitableNodes_iff_ker_subset φ L P)⟩

/-- Node set `P` is `ℝ`-suitable for `L` iff `φL ∈ linHull ℝ (φVec '' P)`. -/
theorem isRealSuitableNodes_iff_mem_linHull {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    IsRealSuitableNodes L P ↔ φL ∈ linHull ℝ (φVec '' (P : Set Ω)) := by
  let V := Submodule.span 𝕜 (Set.range φ)
  let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
  change IsRealSuitableNodes L P ↔ φL ∈ linHull ℝ (φVec '' (P : Set Ω))
  rw [isRealSuitableNodes_iff, mem_linHull_iff, mem_span_finset_image_iff]
  constructor
  · rintro ⟨w, hdisc⟩
    exact ⟨w, funext fun i ↦ by
      simpa [φL, φVec, Finset.sum_apply, RCLike.real_smul_eq_coe_mul] using
        hdisc ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun f ↦ LinearMap.ext_iff.mp (eq_of_eqOn_span_range φ L
      (evalFinsetRealLinearMap V P w) fun i ↦ ?_) f⟩
    simpa [evalFinsetRealLinearMap, φL, φVec, Finset.sum_apply,
      RCLike.real_smul_eq_coe_mul] using congr_fun hw i

/-- Node set `P` is `ℝ`-suitable for `L` iff `ker(Re ∘ Λ_P) ≤ ker(Re ∘ L)`. -/
theorem isRealSuitableNodes_iff_ker_re_subset {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsRealSuitableNodes L P ↔
      LinearMap.ker (reRestrictLinearMap (P : Set Ω) (Submodule.span 𝕜 (Set.range φ))) ≤
        LinearMap.ker (reFunctional L) := by
  let V := Submodule.span 𝕜 (Set.range φ)
  let R := reRestrictLinearMap (P : Set Ω) V
  let T := reFunctional L
  rw [isRealSuitableNodes_iff]
  constructor
  · rintro ⟨w, hdisc⟩ f hf
    rw [LinearMap.mem_ker] at hf ⊢
    rw [reFunctional_apply, hdisc f, map_sum]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hfx := congr_fun hf ⟨x, hx⟩
      simp only [reRestrictLinearMap_apply, Pi.zero_apply] at hfx
      simp [RCLike.mul_re, hfx]
  · intro hker; obtain ⟨w, hw⟩ := factor_through_finset_eval P R T hker
    have hre : ∀ f : V, RCLike.re (L f) = ∑ x ∈ P, w x * RCLike.re ((f : Ω → 𝕜) x) := fun f ↦ by
      have h1 := hw f; simp only [T, reFunctional_apply] at h1
      rw [h1, ← Finset.sum_attach (s := P)]
      exact Finset.sum_bij (fun x _ ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Subtype.ext (congrArg Subtype.val h))
        (fun b _ ↦ ⟨⟨b.1, Finset.mem_coe.mp b.2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    refine ⟨w, fun f ↦ RCLike.ext (by rw [hre f, map_sum]; simp [RCLike.mul_re]) ?_⟩
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
    · rw [RCLike.im_eq_zero hI0, map_sum]
      exact (Finset.sum_eq_zero fun _ _ ↦ RCLike.im_eq_zero hI0 _).symm
    · have him : RCLike.im (L f) = ∑ x ∈ P, w x * RCLike.im ((f : Ω → 𝕜) x) := by
        simpa [map_smul, smul_eq_mul, RCLike.mul_re, hI1] using hre (-(RCLike.I : 𝕜) • f)
      rw [him, map_sum]; simp [RCLike.mul_im]

/-- Three-way characterization of `ℝ`-suitability of `P : Finset Ω`. -/
theorem isRealSuitableNodes_threeWay {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    (IsRealSuitableNodes L P ↔ φL ∈ linHull ℝ (φVec '' (P : Set Ω))) ∧
      (φL ∈ linHull ℝ (φVec '' (P : Set Ω)) ↔
        LinearMap.ker (reRestrictLinearMap (P : Set Ω) (Submodule.span 𝕜 (Set.range φ))) ≤
          LinearMap.ker (reFunctional L)) :=
  ⟨isRealSuitableNodes_iff_mem_linHull φ L P,
    (isRealSuitableNodes_iff_mem_linHull φ L P).symm.trans
      (isRealSuitableNodes_iff_ker_re_subset φ L P)⟩

/-- Node set `P` is `ℝ≥0`-suitable for `L` iff `φL ∈ coneHull (φVec '' P)`. -/
theorem isNonnegSuitableNodes_iff_mem_coneHull {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    IsNonnegSuitableNodes L P ↔ φL ∈ coneHull (φVec '' (P : Set Ω)) := by
  classical
  let V := Submodule.span 𝕜 (Set.range φ)
  let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
  change IsNonnegSuitableNodes L P ↔ φL ∈ coneHull (φVec '' (P : Set Ω))
  rw [isNonnegSuitableNodes_iff]
  constructor
  · rintro ⟨w, hw, hdisc⟩; rw [mem_coneHull_iff]
    have hvec : φL = ∑ x ∈ P, w x • φVec x := by
      ext i; simpa [φL, φVec, Finset.sum_apply, RCLike.real_smul_eq_coe_mul] using
        hdisc ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
    rw [hvec, ← Finset.sum_attach (s := P)]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    change (⟨w x.1, hw x.1 x.2⟩ : ℝ≥0) • φVec x.1 ∈ PointedCone.hull ℝ (φVec '' (P : Set Ω))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
  · intro hmem
    by_cases hP : P.Nonempty
    · have hne_img : (φVec '' (P : Set Ω)).Nonempty := (Finset.coe_nonempty.mpr hP).image φVec
      obtain ⟨N, -, w₀, v, hw₀, hv, hsum⟩ :=
        (mem_coneHull_iff_exists_sum_fin hne_img).mp hmem
      choose pts hptsP hptsV using hv
      let w : Ω → ℝ := fun x ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ pts j = x), w₀ j
      have hvec : φL = ∑ x ∈ P, w x • φVec x := by
        rw [← hsum, show (∑ j : Fin N, w₀ j • v j) = ∑ j : Fin N, w₀ j • φVec (pts j) from
          Finset.sum_congr rfl fun j _ ↦ by rw [hptsV j],
          ← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_coe.mp (hptsP j))
            (fun j ↦ w₀ j • φVec (pts j))]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
            ← Finset.sum_smul]
      refine ⟨w, fun x _ ↦ Finset.sum_nonneg fun j _ ↦ hw₀ j, fun f ↦
        LinearMap.ext_iff.mp
          (eq_of_eqOn_span_range φ L (evalFinsetRealLinearMap V P w) fun i ↦ ?_) f⟩
      simpa [evalFinsetRealLinearMap, φL, φVec, Finset.sum_apply, RCLike.real_smul_eq_coe_mul]
        using congr_fun hvec i
    · rw [Finset.not_nonempty_iff_eq_empty] at hP; subst hP
      have hφL0 : φL = 0 := by
        have hsub : (PointedCone.hull ℝ (∅ : Set (Fin n → 𝕜)) : Set (Fin n → 𝕜)) ⊆
            (Submodule.span ℝ (∅ : Set (Fin n → 𝕜)) : Set (Fin n → 𝕜)) :=
          PointedCone.hull_le_span ℝ ∅
        rw [coneHull_def, Finset.coe_empty, Set.image_empty] at hmem
        simpa using hsub hmem
      exact ⟨0, fun _ hm ↦ False.elim (Finset.notMem_empty _ hm), fun f ↦ by
        simp [eq_of_eqOn_span_range φ L 0 fun i ↦ congr_fun hφL0 i]⟩

private lemma finrank_range_reRestrict_eq_card_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (Q : Finset Ω) :
    let V := Submodule.span 𝕜 (Set.range φ)
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    Q.card = Module.finrank ℝ (LinearMap.range (reRestrictLinearMap (Q : Set Ω) V)) ↔
      LinearIndependent ℝ (fun x : Q ↦ φVec x.1) := by
  classical
  let V := Submodule.span 𝕜 (Set.range φ)
  let R := reRestrictLinearMap (Q : Set Ω) V
  let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
  have htop_iff : Q.card = Module.finrank ℝ (LinearMap.range R) ↔ LinearMap.range R = ⊤ := by
    have hdim : Module.finrank ℝ (↥(Q : Set Ω) → ℝ) = Q.card := by simp
    exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.symm.trans hdim.symm),
      fun h ↦ by rw [h, finrank_top, hdim]⟩
  have hcol_iff : ∀ c : ↥(Q : Set Ω) → ℝ,
      (∀ f : V, ∑ x : ↥(Q : Set Ω), c x * R f x = 0) ↔
        ∑ x : ↥(Q : Set Ω), c x • φVec x.1 = 0 :=
    fun c ↦ by
      constructor
      · intro hc; ext i
        have hi_re : ∑ x : ↥(Q : Set Ω), c x * RCLike.re (φ i x.1) = 0 := by
          rw [← hc ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        have hi_im : ∑ x : ↥(Q : Set Ω), c x * RCLike.im (φ i x.1) = 0 := by
          rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
          · exact Finset.sum_eq_zero fun x _ ↦ by simp [RCLike.im_eq_zero hI0]
          · have h := hc (-(RCLike.I : 𝕜) • ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩)
            rw [← h]
            refine Finset.sum_congr rfl fun x _ ↦ congrArg (c x * ·) ?_
            change RCLike.im (φ i x.1) = RCLike.re ((-(RCLike.I : 𝕜)) * φ i x.1)
            simp [RCLike.mul_re, hI1]
        apply RCLike.ext
        · rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero, ← hi_re]
          exact Finset.sum_congr rfl fun x _ ↦ by
            simp [φVec, RCLike.real_smul_eq_coe_mul, RCLike.mul_re]
        · rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero, ← hi_im]
          exact Finset.sum_congr rfl fun x _ ↦ by
            simp [φVec, RCLike.real_smul_eq_coe_mul, RCLike.mul_im]
      · intro hsum f
        let T : V →ₗ[𝕜] 𝕜 :=
          { toFun := fun g ↦ ∑ x : ↥(Q : Set Ω), (c x : 𝕜) * (g : Ω → 𝕜) x.1
            map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun a g ↦ by
              simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring }
        have hT0 : T = 0 := eq_of_eqOn_span_range φ T 0 fun i ↦ by
          have hi := congr_fun hsum i
          rw [Finset.sum_apply, Pi.zero_apply] at hi
          rw [LinearMap.zero_apply, ← hi]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [φVec, RCLike.real_smul_eq_coe_mul]
        have hf0 : RCLike.re (∑ x : ↥(Q : Set Ω), (c x : 𝕜) * (f : Ω → 𝕜) x.1) = 0 := by
          change RCLike.re (T f) = 0
          rw [hT0]; simp
        rw [map_sum] at hf0
        rw [← hf0]
        exact (Finset.sum_congr rfl fun x _ ↦ by
          change RCLike.re ((c x : 𝕜) * (f : Ω → 𝕜) x.1) = c x * RCLike.re ((f : Ω → 𝕜) x.1)
          simp [RCLike.mul_re]).symm
  have hequiv : (LinearIndependent ℝ fun x : Q ↦ φVec x.1) ↔
      LinearIndependent ℝ fun x : ↥(Q : Set Ω) ↦ φVec x.1 :=
    linearIndependent_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm)
      (f := fun x : ↥(Q : Set Ω) ↦ φVec x.1)
  change Q.card = Module.finrank ℝ (LinearMap.range R) ↔ LinearIndependent ℝ (fun x : Q ↦ φVec x.1)
  rw [htop_iff, hequiv, Fintype.linearIndependent_iff]
  constructor
  · intro htop c hc x
    obtain ⟨f, hf⟩ := (htop.symm ▸ Submodule.mem_top :
      Pi.single x (1 : ℝ) ∈ LinearMap.range R)
    simpa [hf, Pi.single_apply] using (hcol_iff c).mpr hc f
  · intro hli; by_contra hne_top
    have hann : (LinearMap.range R).dualAnnihilator ≠ ⊥ := by
      rwa [ne_eq, Submodule.dualAnnihilator_eq_bot_iff]
    obtain ⟨ψ, hψ_mem, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
    let c : ↥(Q : Set Ω) → ℝ := fun x ↦ ψ (Pi.single x 1)
    have hc0 := hli c <| (hcol_iff c).mp fun f ↦ by
      have hzero := (Submodule.mem_dualAnnihilator ψ).mp hψ_mem (R f) ⟨f, rfl⟩
      have hRf : R f = ∑ x : ↥(Q : Set Ω), R f x • Pi.single x (1 : ℝ) := by
        ext y; simp [Pi.single_apply]
      rw [hRf, map_sum] at hzero
      rw [← hzero]; exact Finset.sum_congr rfl fun x _ ↦ by simp [c, smul_eq_mul, mul_comm]
    apply hψ_ne; apply LinearMap.ext; intro v
    have hv : v = ∑ x : ↥(Q : Set Ω), v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Pi.single_apply]
    rw [hv, map_sum]; exact Finset.sum_eq_zero fun x _ ↦ by simp [c, hc0 x]

private lemma caratheodory_finset_reduce {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (P : Finset Ω) (φL : Fin n → 𝕜) :
    ∀ k : ℕ, ∀ Q : Finset Ω, Q ⊆ P → Q.card = k →
      (∃ w : Ω → ℝ, (∀ x ∈ Q, 0 ≤ w x) ∧ φL = ∑ x ∈ Q, w x • (fun i ↦ φ i x)) →
      ∃ Q' ⊆ Q, LinearIndependent ℝ (fun x : Q' ↦ fun i ↦ φ i x.1) ∧
        ∃ w' : Ω → ℝ, (∀ x ∈ Q', 0 ≤ w' x) ∧ φL = ∑ x ∈ Q', w' x • (fun i ↦ φ i x) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Q _ hk ⟨w, hw, hsum⟩
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    by_cases hli : LinearIndependent ℝ (fun x : Q ↦ φVec x.1)
    · exact ⟨Q, Finset.Subset.rfl, hli, w, hw, hsum⟩
    · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
      obtain ⟨g, hg_sum, i₀, hi₀_ne⟩ := hli
      obtain ⟨g', hg'_sum, j₀, hj₀_pos⟩ :
          ∃ g' : Q → ℝ, ∑ x : Q, g' x • φVec x.1 = 0 ∧ ∃ j₀ : Q, 0 < g' j₀ :=
        (lt_or_gt_of_ne hi₀_ne).elim
          (fun h ↦ ⟨-g, by simp_rw [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg_sum,
            neg_zero], i₀, neg_pos.mpr h⟩)
          fun h ↦ ⟨g, hg_sum, i₀, h⟩
      let gΩ : Ω → ℝ := fun x ↦ if hx : x ∈ Q then g' ⟨x, hx⟩ else 0
      have hgΩ_sum : ∑ x ∈ Q, gΩ x • φVec x = 0 := by
        rw [← Finset.sum_attach (s := Q)]
        exact (Finset.sum_congr rfl fun x _ ↦ by simp [gΩ, x.2]).trans hg'_sum
      obtain ⟨y, hy_pos, hy_min⟩ := ({x ∈ Q | 0 < gΩ x}).exists_min_image
        (fun x ↦ w x / gΩ x) ⟨j₀.1, Finset.mem_filter.mpr ⟨j₀.2, by simp [gΩ, j₀.2, hj₀_pos]⟩⟩
      have hy_Q := (Finset.mem_filter.mp hy_pos).1
      have hgy_pos := (Finset.mem_filter.mp hy_pos).2
      let α : ℝ := w y / gΩ y
      let w₁ : Ω → ℝ := fun x ↦ w x - α * gΩ x
      have hw₁_y : w₁ y = 0 := by simp [w₁, α, div_mul_cancel₀ _ hgy_pos.ne']
      have hw₁_nn : ∀ x ∈ Q.erase y, 0 ≤ w₁ x := fun x hx ↦ by
        have hxQ := Finset.mem_of_mem_erase hx; dsimp [w₁]
        by_cases hgx : 0 < gΩ x
        · linarith [(le_div_iff₀ hgx).mp (hy_min x (Finset.mem_filter.mpr ⟨hxQ, hgx⟩))]
        · push Not at hgx; linarith [hw x hxQ, mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (hw y hy_Q) hgy_pos.le) hgx]
      have hsum₁ : φL = ∑ x ∈ Q.erase y, w₁ x • φVec x := by
        calc
          φL = ∑ x ∈ Q, w x • φVec x - α • ∑ x ∈ Q, gΩ x • φVec x := by
            rw [hsum, hgΩ_sum, smul_zero, sub_zero]
          _ = ∑ x ∈ Q, w₁ x • φVec x := by
            simp_rw [w₁, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
          _ = ∑ x ∈ Q.erase y, w₁ x • φVec x :=
            (Finset.sum_erase Q (f := fun x ↦ w₁ x • φVec x) (by rw [hw₁_y, zero_smul])).symm
      obtain ⟨Q', hQ'sub, hQ'li, w', hw', hsum'⟩ := ih (Q.erase y).card
        (hk ▸ Finset.card_erase_lt_of_mem hy_Q) (Q.erase y)
        ((Finset.erase_subset y Q).trans ‹_›) rfl ⟨w₁, hw₁_nn, hsum₁⟩
      exact ⟨Q', hQ'sub.trans (Finset.erase_subset y Q), hQ'li, w', hw', hsum'⟩

/-- Node set `P` is `ℝ≥0`-suitable for `L` iff `L = 0` or there exists `Q ⊆ P` with
`|Q| = rank (Re ∘ Λ_Q)` and `ker₊(Re ∘ Λ_Q) ⊆ ker₊(Re ∘ L)`. -/
theorem isNonnegSuitableNodes_iff_eq_zero_or_exists_subset {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    IsNonnegSuitableNodes L P ↔
      L = 0 ∨ ∃ Q ⊆ P,
        Q.card = Module.finrank ℝ
          (LinearMap.range (reRestrictLinearMap (Q : Set Ω) (Submodule.span 𝕜 (Set.range φ)))) ∧
        kerNonneg (reRestrictLinearMap (Q : Set Ω) (Submodule.span 𝕜 (Set.range φ))) ⊆
          kerNonneg (reFunctionalVec L) := by
  let V := Submodule.span 𝕜 (Set.range φ)
  let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
  constructor
  · intro hsuit
    by_cases hL0 : L = 0; · exact Or.inl hL0
    · right; obtain ⟨w, hw, hdisc⟩ := (isNonnegSuitableNodes_iff L P).mp hsuit
      have hvec : φL = ∑ x ∈ P, w x • φVec x := by
        ext i; simpa [φL, φVec, Finset.sum_apply, RCLike.real_smul_eq_coe_mul] using
          hdisc ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
      obtain ⟨Q, hQP, hQli, w', hw', hsum'⟩ :=
        caratheodory_finset_reduce φ P φL P.card P Finset.Subset.rfl rfl ⟨w, hw, hvec⟩
      have hL_eq : L = evalFinsetRealLinearMap V Q w' :=
        eq_of_eqOn_span_range φ L (evalFinsetRealLinearMap V Q w') fun i ↦ by
          simpa [evalFinsetRealLinearMap, φL, φVec, Finset.sum_apply, RCLike.real_smul_eq_coe_mul]
            using congr_fun hsum' i
      refine ⟨Q, hQP, (finrank_range_reRestrict_eq_card_iff φ Q).mpr hQli, fun f hf ↦ ?_⟩
      rw [mem_kerNonneg_reFunctionalVec_iff, hL_eq]
      change 0 ≤ RCLike.re (∑ x ∈ Q, (w' x : 𝕜) * (f : Ω → 𝕜) x)
      rw [map_sum]
      exact Finset.sum_nonneg fun x hx ↦ by
        have hfx : 0 ≤ RCLike.re ((f : Ω → 𝕜) x) :=
          (mem_kerNonneg_iff _).mp hf ⟨x, Finset.mem_coe.mpr hx⟩
        rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg (hw' x hx) hfx
  · rintro (rfl | ⟨Q, hQP, hcard_eq, hinc⟩)
    · exact (isNonnegSuitableNodes_iff 0 P).mpr ⟨0, fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩
    · have hreal_Q := (isRealSuitableNodes_iff_ker_re_subset φ L Q).mpr
        (ker_re_subset_of_kerNonneg_re_subset (Q : Set Ω) L hinc)
      obtain ⟨w, hdisc_Q⟩ := (isRealSuitableNodes_iff L Q).mp hreal_Q
      let R := reRestrictLinearMap (Q : Set Ω) V
      have htop : LinearMap.range R = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hcard_eq.symm.trans (by simp))
      have hw_nn : ∀ x ∈ Q, 0 ≤ w x := fun x hx ↦ by
        classical
        obtain ⟨g, hg⟩ := (htop.symm ▸ Submodule.mem_top :
          Pi.single (⟨x, Finset.mem_coe.mpr hx⟩ : ↥(Q : Set Ω)) (1 : ℝ) ∈ LinearMap.range R)
        have hLg_nn := (mem_kerNonneg_reFunctionalVec_iff L).mp
          (hinc ((mem_kerNonneg_iff _).mpr fun y ↦ by
            rw [hg, Pi.single_apply]; split_ifs <;> norm_num))
        have hLg_eq : RCLike.re (L g) = w x := by
          rw [hdisc_Q g, map_sum, ← Finset.sum_attach (s := Q)]
          have hc : ∑ y ∈ Q.attach, RCLike.re ((w y.1 : 𝕜) * (g : Ω → 𝕜) y.1) =
              ∑ y : ↥(Q : Set Ω), w y.1 * R g y :=
            Finset.sum_bij (fun y _ ↦ ⟨y.1, Finset.mem_coe.mpr y.2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
              (fun b _ ↦ ⟨⟨b.1, Finset.mem_coe.mp b.2⟩, Finset.mem_univ _, rfl⟩)
              fun y _ ↦ by
                simp only [R, reRestrictLinearMap_apply, RCLike.mul_re, RCLike.ofReal_re,
                  RCLike.ofReal_im, zero_mul, sub_zero]
          rw [hc, hg]; simp [Pi.single_apply]
        linarith
      classical
      let wP : Ω → ℝ := fun x ↦ if x ∈ Q then w x else 0
      refine (isNonnegSuitableNodes_iff L P).mpr
        ⟨wP, fun x _ ↦ by dsimp [wP]; split_ifs with hx; exacts [hw_nn x hx, le_rfl],
          fun f ↦ ?_⟩
      rw [hdisc_Q f, ← Finset.sum_subset hQP (fun x _ hxQ ↦ by simp [wP, hxQ])]
      exact (Finset.sum_congr rfl fun x hx ↦ by simp [wP, hx]).symm

/-- Three-way characterization of `ℝ≥0`-suitability of `P : Finset Ω`. -/
theorem isNonnegSuitableNodes_threeWay {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (L : Submodule.span 𝕜 (Set.range φ) →ₗ[𝕜] 𝕜) (P : Finset Ω) :
    let φL : Fin n → 𝕜 := fun i ↦ L ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
    let φVec : Ω → Fin n → 𝕜 := fun ω i ↦ φ i ω
    (IsNonnegSuitableNodes L P ↔ φL ∈ coneHull (φVec '' (P : Set Ω))) ∧
      (φL ∈ coneHull (φVec '' (P : Set Ω)) ↔
        L = 0 ∨ ∃ Q ⊆ P,
          Q.card = Module.finrank ℝ
            (LinearMap.range (reRestrictLinearMap (Q : Set Ω) (Submodule.span 𝕜 (Set.range φ)))) ∧
          kerNonneg (reRestrictLinearMap (Q : Set Ω) (Submodule.span 𝕜 (Set.range φ))) ⊆
            kerNonneg (reFunctionalVec L)) :=
  ⟨isNonnegSuitableNodes_iff_mem_coneHull φ L P,
    (isNonnegSuitableNodes_iff_mem_coneHull φ L P).symm.trans
      (isNonnegSuitableNodes_iff_eq_zero_or_exists_subset φ L P)⟩

end NodeSuitability

end Papers.arxiv_2511_15425
