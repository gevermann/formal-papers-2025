module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.Polyhedral
public import Papers.arxiv_2504_03542.PolytopeNorms
public import Papers.arxiv_2504_03542.RealSubspaces

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Analysis.PolyhedralBanach.UnitBall
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real Forms of Complex Polytope Spaces and Lemma `lemreal`

Formalization of the polyhedrality and real-dominance machinery from Section 4b
(`2StrongUniquenessJATSource.tex`, lines 581–599 and real-form extractions used in lines 603–668
and 843–897) of Kobos and Lewicki:
- Real polyhedrality of `realSpan b` when the complex norm is given by real vertices or real
  facets (`isPolyhedral_realSpan_of_isVertexSystem`, `isPolyhedral_realSpan_of_isFacetSystem`);
- Real dual and real primal norming finite families (`exists_dual_real_norming_of_isVertexSystem`,
  `exists_primal_real_norming_of_isFacetSystem`);
- Lemma `lemreal`: `‖x‖ ≤ ‖x + i y‖` for real `x, y ∈ realSpan b` (`lemreal_of_isVertexSystem`,
  `lemreal_of_isFacetSystem`), plus coordinate-part contractions (`norm_realPartOf_le_of_*`,
  `norm_imagPartOf_le_of_*`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset
open scoped ComplexOrder

public section

/-! ### Private real-form helpers -/

private lemma finiteDimensional_real_of_basis {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) : FiniteDimensional ℝ X := by
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  exact Module.Finite.trans ℂ X

private lemma repr_smul_real {ι X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (r : ℝ) (x : X) (i : ι) :
    b.repr (r • x) i = (r : ℂ) * b.repr x i := by
  rw [← algebraMap_smul ℂ r x, map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl

private lemma realPartOf_sum_smul {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ}
    (a : Fin N → ℂ) {u : Fin N → X} (hu : ∀ j : Fin N, u j ∈ realSpan b) :
    realPartOf b (∑ j : Fin N, a j • u j) = ∑ j : Fin N, (a j).re • u j := by
  change realPartOfLinearMap b (∑ j : Fin N, a j • u j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ realPartOf_smul_of_mem_realSpan b (a j) (hu j)

private noncomputable def restrictRealCLM {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) (f : StrongDual ℂ X) :
    StrongDual ℝ (realSpan b) where
  toFun x := (f x.1).re
  map_add' x y := by simp
  map_smul' r x := by
    have h : ((r • x : realSpan b) : X) = (r : ℂ) • x.1 := (algebraMap_smul ℂ r x.1).symm
    change (f ((r • x : realSpan b) : X)).re = r * (f x.1).re
    rw [h, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  cont := Complex.continuous_re.comp (f.continuous.comp continuous_subtype_val)

private noncomputable def extendRealCLM {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) (φ : StrongDual ℝ (realSpan b)) :
    StrongDual ℂ X :=
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  let L : X →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦
        (φ ⟨realPartOf b x, realPartOf_mem_realSpan b x⟩ : ℂ) +
          Complex.I * (φ ⟨imagPartOf b x, imagPartOf_mem_realSpan b x⟩ : ℂ)
      map_add' := fun x y ↦ by
        have hre : (⟨realPartOf b (x + y), realPartOf_mem_realSpan b _⟩ : realSpan b) =
            ⟨realPartOf b x, realPartOf_mem_realSpan b _⟩ +
              ⟨realPartOf b y, realPartOf_mem_realSpan b _⟩ := Subtype.ext (realPartOf_add b x y)
        have him : (⟨imagPartOf b (x + y), imagPartOf_mem_realSpan b _⟩ : realSpan b) =
            ⟨imagPartOf b x, imagPartOf_mem_realSpan b _⟩ +
              ⟨imagPartOf b y, imagPartOf_mem_realSpan b _⟩ := Subtype.ext <| by
          apply b.repr.injective; ext i; simp
        rw [hre, him, map_add, map_add]; push_cast; ring
      map_smul' := fun c x ↦ by
        have hre : (⟨realPartOf b (c • x), realPartOf_mem_realSpan b _⟩ : realSpan b) =
            c.re • ⟨realPartOf b x, realPartOf_mem_realSpan b _⟩ -
              c.im • ⟨imagPartOf b x, imagPartOf_mem_realSpan b _⟩ := Subtype.ext <| by
          apply b.repr.injective; ext i
          change b.repr (realPartOf b (c • x)) i =
            b.repr (c.re • realPartOf b x - c.im • imagPartOf b x) i
          rw [repr_realPartOf, map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_smul_real,
            repr_smul_real, repr_realPartOf, repr_imagPartOf, map_smul, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, Complex.mul_re]
          push_cast; ring
        have him : (⟨imagPartOf b (c • x), imagPartOf_mem_realSpan b _⟩ : realSpan b) =
            c.re • ⟨imagPartOf b x, imagPartOf_mem_realSpan b _⟩ +
              c.im • ⟨realPartOf b x, realPartOf_mem_realSpan b _⟩ := Subtype.ext <| by
          apply b.repr.injective; ext i
          change b.repr (imagPartOf b (c • x)) i =
            b.repr (c.re • imagPartOf b x + c.im • realPartOf b x) i
          rw [repr_imagPartOf, map_add, Finsupp.coe_add, Pi.add_apply, repr_smul_real,
            repr_smul_real, repr_imagPartOf, repr_realPartOf, map_smul, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, Complex.mul_im]
          push_cast; ring
        change (φ ⟨realPartOf b (c • x), _⟩ : ℂ) + Complex.I * (φ ⟨imagPartOf b (c • x), _⟩ : ℂ) =
          c * ((φ ⟨realPartOf b x, _⟩ : ℂ) + Complex.I * (φ ⟨imagPartOf b x, _⟩ : ℂ))
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
        conv_rhs => rw [← Complex.re_add_im c]
        ring_nf; rw [Complex.I_sq]; ring }
  L.toContinuousLinearMap

private lemma extendRealCLM_apply_real {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) (φ : StrongDual ℝ (realSpan b))
    {x : X} (hx : x ∈ realSpan b) :
    extendRealCLM b φ x = (φ ⟨x, hx⟩ : ℂ) := by
  have him : imagPartOf b x = 0 := by
    apply b.repr.injective; ext i; simp [(mem_realSpan_iff b).mp hx i]
  have hre : realPartOf b x = x := (realPartOf_eq_self_iff b).mpr hx
  change (φ ⟨realPartOf b x, realPartOf_mem_realSpan b x⟩ : ℂ) +
      Complex.I * (φ ⟨imagPartOf b x, imagPartOf_mem_realSpan b x⟩ : ℂ) = (φ ⟨x, hx⟩ : ℂ)
  rw [show (⟨realPartOf b x, realPartOf_mem_realSpan b x⟩ : realSpan b) = ⟨x, hx⟩ from
      Subtype.ext hre,
    show (⟨imagPartOf b x, imagPartOf_mem_realSpan b x⟩ : realSpan b) = 0 from Subtype.ext him,
    map_zero, Complex.ofReal_zero, mul_zero, add_zero]

private lemma extendRealCLM_isReal {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) (φ : StrongDual ℝ (realSpan b)) :
    IsRealFunctionalOf b (extendRealCLM b φ).toLinearMap := fun x hx ↦ by
  change (extendRealCLM b φ x).im = 0
  rw [extendRealCLM_apply_real b φ hx, Complex.ofReal_im]

private noncomputable def extendRealCLMLinear {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) :
    StrongDual ℝ (realSpan b) →ₗ[ℝ] StrongDual ℂ X where
  toFun := extendRealCLM b
  map_add' φ ψ := ContinuousLinearMap.ext fun x ↦ by
    change (φ ⟨realPartOf b x, _⟩ + ψ ⟨realPartOf b x, _⟩ : ℝ) +
        Complex.I * (φ ⟨imagPartOf b x, _⟩ + ψ ⟨imagPartOf b x, _⟩ : ℝ) =
      ((φ ⟨realPartOf b x, _⟩ : ℂ) + Complex.I * (φ ⟨imagPartOf b x, _⟩ : ℂ)) +
      ((ψ ⟨realPartOf b x, _⟩ : ℂ) + Complex.I * (ψ ⟨imagPartOf b x, _⟩ : ℂ))
    push_cast; ring
  map_smul' r φ := ContinuousLinearMap.ext fun x ↦ by
    change ((r * φ ⟨realPartOf b x, _⟩ : ℝ) : ℂ) +
        Complex.I * ((r * φ ⟨imagPartOf b x, _⟩ : ℝ) : ℂ) =
      (r : ℂ) * ((φ ⟨realPartOf b x, _⟩ : ℂ) + Complex.I * (φ ⟨imagPartOf b x, _⟩ : ℂ))
    push_cast; ring

private lemma extendRealCLMLinear_restrict {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {g : StrongDual ℂ X}
    (hg : IsRealFunctionalOf b g.toLinearMap) :
    extendRealCLMLinear b (restrictRealCLM b g) = g :=
  ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun (b.ext fun i ↦ by
    have hbi : b i ∈ realSpan b := Submodule.subset_span ⟨i, rfl⟩
    change extendRealCLM b (restrictRealCLM b g) (b i) = g (b i)
    rw [extendRealCLM_apply_real b _ hbi]
    exact Complex.ext rfl (hg _ hbi).symm) x

private lemma restrictRealCLM_norm_le {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) (f : StrongDual ℂ X) :
    ‖restrictRealCLM b f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦
    (Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm (f x.1)).trans (f.le_opNorm x.1))

/-! ### Polyhedrality of the real form and real norming extractions -/

/-- If `u : Fin N → X` is a vertex system with `u j ∈ realSpan b` for all `j`, then `realSpan b`
is a real polyhedral Banach space. -/
theorem isPolyhedral_realSpan_of_isVertexSystem {ι X : Type*} [Finite ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X}
    (hu : IsVertexSystem u) (hu_real : ∀ j : Fin N, u j ∈ realSpan b) :
    NormedSpace.IsPolyhedral (realSpan b) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let uR : Fin N → realSpan b := fun j ↦ ⟨u j, hu_real j⟩
  let S : Finset (realSpan b) := Finset.univ.image uR ∪ Finset.univ.image (-uR)
  have hB_eq : Metric.closedBall (0 : realSpan b) 1 = convexHull ℝ (S : Set (realSpan b)) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ (convex_closedBall 0 1))
    · have hx_ball : x.1 ∈ Metric.closedBall (0 : X) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [isVertexSystem_iff.mp hu] at hx_ball
      obtain ⟨a, ha_sum, ha_eq⟩ := (mem_absConvexHull_range_iff hu.pos u x.1).mp hx_ball
      let r : Fin N → ℝ := fun j ↦ (a j).re
      have hx_re : x = ∑ j : Fin N, r j • uR j := Subtype.ext <| by
        have hpart : realPartOf b x.1 = ∑ j : Fin N, r j • u j := by
          rw [ha_eq]; exact realPartOf_sum_smul b a hu_real
        rw [← (realPartOf_eq_self_iff b).mpr x.2, hpart, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun j _ ↦ rfl
      have hr_sum : ∑ j : Fin N, |r j| ≤ 1 :=
        (Finset.sum_le_sum fun j _ ↦ Complex.abs_re_le_norm (a j)).trans ha_sum
      let p : Fin N → ℝ := fun j ↦ max (r j) 0
      let q : Fin N → ℝ := fun j ↦ max (-r j) 0
      let j₀ : Fin N := ⟨0, hu.pos⟩
      let s : ℝ := 1 - ∑ j : Fin N, |r j|
      have hs_nn : 0 ≤ s := sub_nonneg.mpr hr_sum
      let w : Fin N ⊕ Fin N → ℝ
        | Sum.inl j => p j + if j = j₀ then s / 2 else 0
        | Sum.inr j => q j + if j = j₀ then s / 2 else 0
      let z : Fin N ⊕ Fin N → realSpan b
        | Sum.inl j => uR j
        | Sum.inr j => -uR j
      refine (mem_convexHull_iff_exists_fintype (R := ℝ)).mpr ⟨Fin N ⊕ Fin N, inferInstance, w, z,
        fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
      · rcases i with j | j <;> dsimp [w]
        · exact add_nonneg (le_max_right _ _) (by split_ifs <;> positivity)
        · exact add_nonneg (le_max_right _ _) (by split_ifs <;> positivity)
      · rw [Fintype.sum_sum_type]
        have hpq : ∀ j : Fin N, p j + q j = |r j| := fun j ↦ by
          dsimp [p, q]; rcases le_total 0 (r j) with h | h
          · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
          · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
        calc (∑ j : Fin N, (p j + if j = j₀ then s / 2 else 0)) +
              ∑ j : Fin N, (q j + if j = j₀ then s / 2 else 0)
            = ∑ j : Fin N, (p j + q j) + (s / 2 + s / 2) := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                ring
          _ = 1 := by simp_rw [hpq]; dsimp [s]; ring
      · rcases i with j | j <;> simp only [z, S, Finset.coe_union, Finset.coe_image,
            Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_range]
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rw [Fintype.sum_sum_type, hx_re, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_neg, add_smul, add_smul, ← sub_eq_add_neg]
        have hpq : p j - q j = r j := by
          dsimp [p, q]; rcases le_total 0 (r j) with h | h <;> simp [h]
        rw [show (p j • uR j + (if j = j₀ then s / 2 else 0) • uR j) -
              (q j • uR j + (if j = j₀ then s / 2 else 0) • uR j) =
            (p j - q j) • uR j by module, hpq]
    · rintro y hy
      simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range] at hy
      rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_isVertexSystem hu j
  rw [NormedSpace.isPolyhedral_iff, hB_eq]
  exact (Convex.isPolytope_convexHull_finset S).extremePoints_finite

/-- If `f : Fin M → StrongDual ℂ X` is a facet system of real functionals relative to `b`, then
`realSpan b` is a real polyhedral Banach space. -/
theorem isPolyhedral_realSpan_of_isFacetSystem {ι X : Type*} [Finite ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ}
    {f : Fin M → StrongDual ℂ X} (hf : IsFacetSystem f)
    (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap) :
    NormedSpace.IsPolyhedral (realSpan b) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℝ (realSpan b) :=
    let _ := finiteDimensional_real_of_basis b; inferInstance
  have : ProperSpace (realSpan b) := FiniteDimensional.proper_rclike ℝ (realSpan b)
  let fR : Fin M ⊕ Fin M → StrongDual ℝ (realSpan b)
    | Sum.inl k => restrictRealCLM b (f k)
    | Sum.inr k => -restrictRealCLM b (f k)
  let e : Fin M ⊕ Fin M ≃ Fin (M + M) := finSumFinEquiv
  let l : Fin (M + M) → StrongDual ℝ (realSpan b) := fun i ↦ fR (e.symm i)
  have hB_half : Metric.closedBall (0 : realSpan b) 1 =
      ⋂ i : Fin (M + M), (l i).supportingHalfspace 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_iInter,
      ContinuousLinearMap.mem_supportingHalfspace_iff]
    constructor
    · intro hx i
      rcases hk : e.symm i with k | k
      · dsimp [l]; rw [hk]
        exact (Complex.re_le_norm _).trans ((hf.1 k x.1).trans hx)
      · dsimp [l]; rw [hk]
        change -(f k x.1).re ≤ 1
        exact (neg_le_abs _).trans
          ((Complex.abs_re_le_norm (f k x.1)).trans ((hf.1 k x.1).trans hx))
    · intro hi
      obtain ⟨k, hk⟩ := hf.2 x.1
      have him : (f k x.1).im = 0 := hf_real k x.1 x.2
      have hnorm : ‖f k x.1‖ = |(f k x.1).re| := by
        have heq : f k x.1 = ((f k x.1).re : ℂ) := Complex.ext rfl (by simp [him])
        conv_lhs => rw [heq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hpos : (f k x.1).re ≤ 1 := by
        have h := hi (e (Sum.inl k)); dsimp [l] at h; rwa [e.symm_apply_apply] at h
      have hneg : -(f k x.1).re ≤ 1 := by
        have h := hi (e (Sum.inr k)); dsimp [l] at h; rwa [e.symm_apply_apply] at h
      exact hk.trans (hnorm ▸ abs_le.mpr ⟨by linarith, hpos⟩)
  have hcp : Convex.IsCompactPolyhedron (Metric.closedBall (0 : realSpan b) 1) :=
    Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨⟨0, mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
        M + M, l, fun _ ↦ 1, hB_half⟩
  rw [NormedSpace.isPolyhedral_iff]
  exact ((Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp).2).extremePoints_finite

/-- Real dual norming extraction for a complex vertex system with real vertices: produces finitely
many norm-at-most-one real functionals attaining the norm of every `v ∈ realSpan b`. -/
theorem exists_dual_real_norming_of_isVertexSystem {ι X : Type*} [Finite ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X}
    (hu : IsVertexSystem u) (hu_real : ∀ j : Fin N, u j ∈ realSpan b) :
    ∃ (M : ℕ) (f : Fin M → StrongDual ℂ X),
      0 < M ∧
      (∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap) ∧
      (∀ k : Fin M, ‖f k‖ ≤ 1) ∧
      ∀ v ∈ realSpan b, ∃ k : Fin M, ‖f k v‖ = ‖v‖ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℝ (realSpan b) :=
    let _ := finiteDimensional_real_of_basis b; inferInstance
  have hpoly : NormedSpace.IsPolyhedral (realSpan b) :=
    isPolyhedral_realSpan_of_isVertexSystem b hu hu_real
  have hdual_poly : NormedSpace.IsPolyhedral (StrongDual ℝ (realSpan b)) := hpoly.dual
  let E : Set (StrongDual ℝ (realSpan b)) :=
    (Metric.closedBall (0 : StrongDual ℝ (realSpan b)) 1).extremePoints ℝ
  have hE_fin : E.Finite := NormedSpace.isPolyhedral_iff.mp hdual_poly
  have hball_eq : convexHull ℝ E = Metric.closedBall (0 : StrongDual ℝ (realSpan b)) 1 :=
    hdual_poly.convexHull_extremePoints_closedBall
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hball_eq
    have h0 : (0 : StrongDual ℝ (realSpan b)) ∈ ∅ :=
      hball_eq.symm ▸ mem_closedBall_self zero_le_one
    exact h0
  let F : Finset (StrongDual ℝ (realSpan b)) := hE_fin.toFinset
  have hF_pos : 0 < F.card :=
    Finset.card_pos.mpr ⟨hE_ne.some, hE_fin.mem_toFinset.mpr hE_ne.some_mem⟩
  let e := F.equivFin
  let φ : Fin F.card → StrongDual ℝ (realSpan b) := fun k ↦ (e.symm k).1
  let f : Fin F.card → StrongDual ℂ X := fun k ↦ extendRealCLM b (φ k)
  refine ⟨F.card, f, hF_pos, fun k ↦ extendRealCLM_isReal b (φ k), fun k ↦ ?_, fun v hv ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0, mul_zero, norm_le_zero_iff]
      obtain ⟨a, ha_eq, ha_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu x
      have ha0 : ∀ j, a j = 0 := fun j ↦ norm_eq_zero.mp <|
        le_antisymm ((Finset.single_le_sum (fun i _ ↦ norm_nonneg (a i)) (Finset.mem_univ j)).trans
          (ha_norm.symm.trans hx0).le) (norm_nonneg _)
      rw [ha_eq, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ha0 j, zero_smul, map_zero]
    · have hunit : (‖x‖⁻¹ : ℂ) • x ∈ absConvexHull ℂ (Set.range u) := by
        rw [← isVertexSystem_iff.mp hu]
        simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx0]
      obtain ⟨a, ha_sum, ha_eq⟩ := (mem_absConvexHull_range_iff hu.pos u _).mp hunit
      have hφ_le : ‖φ k‖ ≤ 1 := by
        have hmem : φ k ∈ Metric.closedBall (0 : StrongDual ℝ (realSpan b)) 1 :=
          extremePoints_subset (hE_fin.mem_toFinset.mp (e.symm k).2)
        simpa using hmem
      have hfx_unit : ‖f k ((‖x‖⁻¹ : ℂ) • x)‖ ≤ 1 := by
        rw [ha_eq, map_sum]
        calc ‖∑ j : Fin N, f k (a j • u j)‖ ≤ ∑ j : Fin N, ‖a j * f k (u j)‖ := by
              simpa [map_smul, smul_eq_mul] using
                norm_sum_le (Finset.univ : Finset (Fin N)) fun j ↦ a j * f k (u j)
          _ ≤ ∑ j : Fin N, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [show f k (u j) = ((φ k ⟨u j, hu_real j⟩ : ℝ) : ℂ) from
                extendRealCLM_apply_real b (φ k) (hu_real j), Complex.norm_real]
              calc ‖φ k ⟨u j, hu_real j⟩‖ ≤ ‖φ k‖ * ‖(⟨u j, hu_real j⟩ : realSpan b)‖ :=
                    (φ k).le_opNorm _
                _ ≤ 1 * 1 := mul_le_mul hφ_le (norm_le_one_of_isVertexSystem hu j)
                    (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ ≤ 1 := by simpa using ha_sum
      rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, norm_norm] at hfx_unit
      rw [one_mul]
      exact ((inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0))).mp
        hfx_unit).trans_eq (mul_one _)
  · by_cases hv0 : v = 0
    · exact ⟨⟨0, hF_pos⟩, by simp [hv0]⟩
    · let vR : realSpan b := ⟨v, hv⟩
      have hvR_ne : vR ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
      obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector ℝ vR (norm_ne_zero_iff.mpr hvR_ne)
      have hψ_ball : ψ ∈ convexHull ℝ E := by
        rw [hball_eq]; simpa [Metric.mem_closedBall, dist_zero_right] using hψ_norm.le
      have hsub_eq : (fun k : Fin F.card ↦ φ k) '' Set.univ = E := by
        ext η; simp only [Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ hE_fin.mem_toFinset.mp (e.symm k).2,
          fun hη ↦ ⟨e ⟨η, hE_fin.mem_toFinset.mpr hη⟩, by simp [φ]⟩⟩
      have hφ_le1 : ∀ k : Fin F.card, ‖f k v‖ ≤ ‖v‖ := fun k ↦ by
        have hmem : φ k ∈ Metric.closedBall (0 : StrongDual ℝ (realSpan b)) 1 :=
          extremePoints_subset (hE_fin.mem_toFinset.mp (e.symm k).2)
        have hφk : ‖φ k‖ ≤ 1 := by simpa using hmem
        rw [show f k v = ((φ k vR : ℝ) : ℂ) from extendRealCLM_apply_real b (φ k) hv,
          Complex.norm_real]
        exact ((φ k).le_opNorm vR).trans (mul_le_of_le_one_left (norm_nonneg vR) hφk)
      by_contra! hstrict
      have hlt_all : E ⊆ {η : StrongDual ℝ (realSpan b) | η vR < ‖v‖} := fun η hη ↦ by
        rw [← hsub_eq] at hη; rcases hη with ⟨k, _, rfl⟩
        have hfk_lt : ‖f k v‖ < ‖v‖ := lt_of_le_of_ne (hφ_le1 k) (hstrict k)
        have hnorm_eq : ‖φ k vR‖ = ‖f k v‖ := by
          rw [show f k v = ((φ k vR : ℝ) : ℂ) from extendRealCLM_apply_real b (φ k) hv,
            Complex.norm_real]
        exact (Real.le_norm_self _).trans_lt (hnorm_eq ▸ hfk_lt)
      have hS_conv : Convex ℝ {η : StrongDual ℝ (realSpan b) | η vR < ‖v‖} :=
        (convex_Iio ‖v‖).linear_preimage
          { toFun := fun η : StrongDual ℝ (realSpan b) ↦ η vR
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      have hψ_lt : ψ vR < ‖v‖ := convexHull_min hlt_all hS_conv hψ_ball
      have hψv : ψ vR = ‖v‖ := by simpa using hψ_val
      linarith

/-- Real primal norming extraction for a complex facet system of real functionals: produces
finitely many unit-ball real vectors attaining the operator norm of every real functional. -/
theorem exists_primal_real_norming_of_isFacetSystem {ι X : Type*} [Finite ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ}
    {f : Fin M → StrongDual ℂ X} (hf : IsFacetSystem f)
    (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap) :
    ∃ (N : ℕ) (u : Fin N → X),
      0 < N ∧
      (∀ j : Fin N, u j ∈ realSpan b) ∧
      (∀ j : Fin N, ‖u j‖ ≤ 1) ∧
      ∀ g : StrongDual ℂ X, IsRealFunctionalOf b g.toLinearMap →
        ∃ j : Fin N, ‖g (u j)‖ = ‖g‖ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℝ (realSpan b) :=
    let _ := finiteDimensional_real_of_basis b; inferInstance
  have hpoly : NormedSpace.IsPolyhedral (realSpan b) :=
    isPolyhedral_realSpan_of_isFacetSystem b hf hf_real
  let E : Set (realSpan b) := (Metric.closedBall (0 : realSpan b) 1).extremePoints ℝ
  have hE_fin : E.Finite := NormedSpace.isPolyhedral_iff.mp hpoly
  have hball_eq : convexHull ℝ E = Metric.closedBall (0 : realSpan b) 1 :=
    hpoly.convexHull_extremePoints_closedBall
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hball_eq
    exact absurd (hball_eq.symm ▸ mem_closedBall_self zero_le_one) (by simp)
  let U : Finset (realSpan b) := hE_fin.toFinset
  have hU_pos : 0 < U.card :=
    Finset.card_pos.mpr ⟨hE_ne.some, hE_fin.mem_toFinset.mpr hE_ne.some_mem⟩
  let e := U.equivFin
  let uR : Fin U.card → realSpan b := fun j ↦ (e.symm j).1
  let u : Fin U.card → X := fun j ↦ (uR j).1
  have hu_le : ∀ j : Fin U.card, ‖u j‖ ≤ 1 := fun j ↦ by
    have hmem : uR j ∈ Metric.closedBall (0 : realSpan b) 1 :=
      extremePoints_subset (hE_fin.mem_toFinset.mp (e.symm j).2)
    simpa [u] using hmem
  let fR : Fin M → StrongDual ℝ (realSpan b) := fun k ↦ restrictRealCLM b (f k)
  let Sf : Set (StrongDual ℝ (realSpan b)) := Set.range fR ∪ Set.range (-fR)
  let Kf : Set (StrongDual ℝ (realSpan b)) := convexHull ℝ Sf
  have hSf_fin : Sf.Finite := (Set.finite_range fR).union (Set.finite_range (-fR))
  have hKf_comp : IsCompact Kf := hSf_fin.isCompact_convexHull ℝ
  have hnorm_dual_le : ∀ φ : StrongDual ℝ (realSpan b), ‖φ‖ ≤ 1 → φ ∈ Kf := by
    intro φ hφ_le
    by_contra hφ_not
    obtain ⟨Φ, c, hΦ_lt, hΦ_gt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ Sf) hKf_comp.isClosed hφ_not
    have : FiniteDimensional ℝ (StrongDual ℝ (realSpan b)) :=
      Module.Finite.equiv (LinearMap.toContinuousLinearMap :
        Module.Dual ℝ (realSpan b) ≃ₗ[ℝ] StrongDual ℝ (realSpan b))
    let inc := NormedSpace.inclusionInDoubleDualLi ℝ (E := realSpan b)
    have hfin_eq : Module.finrank ℝ (realSpan b) =
        Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ (realSpan b))) := by
      rw [LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap :
          Module.Dual ℝ (StrongDual ℝ (realSpan b)) ≃ₗ[ℝ]
            StrongDual ℝ (StrongDual ℝ (realSpan b))).symm,
        Subspace.dual_finrank_eq,
        LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap :
          Module.Dual ℝ (realSpan b) ≃ₗ[ℝ] StrongDual ℝ (realSpan b)).symm,
        Subspace.dual_finrank_eq]
    let evalEquiv := inc.toLinearIsometryEquiv hfin_eq
    let v : realSpan b := evalEquiv.symm Φ
    have hv_apply : ∀ ψ : StrongDual ℝ (realSpan b), ψ v = Φ ψ := fun ψ ↦
      congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ (realSpan b)) ↦ Ψ ψ)
        (evalEquiv.apply_symm_apply Φ)
    have hfk_abs : ∀ k : Fin M, |fR k v| < c := fun k ↦ by
      rw [abs_lt]; constructor
      · have hneg := hΦ_lt (-fR k) (subset_convexHull ℝ Sf (Or.inr ⟨k, rfl⟩))
        rw [← hv_apply, neg_apply] at hneg; linarith
      · have hpos := hΦ_lt (fR k) (subset_convexHull ℝ Sf (Or.inl ⟨k, rfl⟩))
        rw [← hv_apply] at hpos; linarith
    have hc_pos : 0 < c := by
      obtain ⟨k₀⟩ := Fin.pos_iff_nonempty.mp hf.pos
      exact (abs_nonneg _).trans_lt (hfk_abs k₀)
    let v₁ : realSpan b := (c⁻¹ : ℝ) • v
    have hv₁_norm : ‖v₁‖ ≤ 1 := by
      obtain ⟨k₀, hk₀⟩ := hf.2 v₁.1
      have him : (f k₀ v₁.1).im = 0 := hf_real k₀ v₁.1 v₁.2
      have hfnorm : ‖f k₀ v₁.1‖ = |fR k₀ v₁| := by
        change _ = |(f k₀ v₁.1).re|
        have heq : f k₀ v₁.1 = ((f k₀ v₁.1).re : ℂ) := Complex.ext rfl (by simp [him])
        conv_lhs => rw [heq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have habs : |fR k₀ v₁| ≤ 1 := by
        have hsmul : fR k₀ v₁ = c⁻¹ * fR k₀ v := (fR k₀).map_smul c⁻¹ v
        rw [hsmul, abs_mul, abs_inv, abs_of_pos hc_pos]
        exact ((inv_mul_le_iff₀ hc_pos).mpr ((hfk_abs k₀).le.trans_eq (mul_one c).symm))
      exact hk₀.trans (hfnorm ▸ habs)
    have hφv₁ : 1 < φ v₁ := by
      have hgt : c < φ v := by rwa [hv_apply]
      change 1 < φ (c⁻¹ • v)
      rw [map_smul, smul_eq_mul, inv_mul_eq_div, one_lt_div hc_pos]
      exact hgt
    have hle : φ v₁ ≤ 1 :=
      (Real.le_norm_self _).trans
        ((φ.le_opNorm v₁).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ_le).trans hv₁_norm))
    linarith
  refine ⟨U.card, u, hU_pos, fun j ↦ (uR j).2, hu_le, fun g hg ↦ ?_⟩
  by_cases hg0 : g = 0
  · exact ⟨⟨0, hU_pos⟩, by simp [hg0]⟩
  · have hgR_le_g : ‖restrictRealCLM b g‖ ≤ ‖g‖ := restrictRealCLM_norm_le b g
    have hg_le_gR : ‖g‖ ≤ ‖restrictRealCLM b g‖ := by
      by_cases hgR0 : ‖restrictRealCLM b g‖ = 0
      · have h0 : restrictRealCLM b g = 0 := norm_eq_zero.mp hgR0
        have hg_zero : g = 0 := ContinuousLinearMap.ext fun x ↦
          LinearMap.congr_fun (b.ext fun i ↦ by
            have hbi : b i ∈ realSpan b := Submodule.subset_span ⟨i, rfl⟩
            have hre := congrArg (fun φ : StrongDual ℝ (realSpan b) ↦ φ ⟨b i, hbi⟩) h0
            change (g (b i)).re = 0 at hre
            have him : (g (b i)).im = 0 := hg _ hbi
            exact Complex.ext hre him) x
        simp [hg_zero]
      · have hgR_pos : 0 < ‖restrictRealCLM b g‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgR0)
        let φ : StrongDual ℝ (realSpan b) := (‖restrictRealCLM b g‖⁻¹ : ℝ) • restrictRealCLM b g
        have hφ_norm : ‖φ‖ ≤ 1 := by
          dsimp [φ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgR_pos.le),
            inv_mul_cancel₀ hgR_pos.ne']
        have hφ_mem : φ ∈ Kf := hnorm_dual_le φ hφ_norm
        let Eext := extendRealCLMLinear b
        have himg : Eext '' Sf ⊆ {h : StrongDual ℂ X | ‖h‖ ≤ 1} := by
          rintro _ ⟨ψ, hψ, rfl⟩
          simp only [Set.mem_ofPred_eq]
          rcases hψ with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show Eext (fR k) = f k from extendRealCLMLinear_restrict b (hf_real k)]
            exact hf.norm_le_one k
          · change ‖Eext (-fR k)‖ ≤ 1
            rw [map_neg, extendRealCLMLinear_restrict b (hf_real k), norm_neg]
            exact hf.norm_le_one k
        have hconv_B : Convex ℝ {h : StrongDual ℂ X | ‖h‖ ≤ 1} := by
          simpa [Metric.closedBall, dist_zero_right] using
            (convex_closedBall (0 : StrongDual ℂ X) 1)
        have hEφ_le : ‖Eext φ‖ ≤ 1 :=
          (convexHull_min himg hconv_B) (Eext.image_convexHull Sf ▸ ⟨φ, hφ_mem, rfl⟩)
        have hEφ_eq : Eext φ = (‖restrictRealCLM b g‖⁻¹ : ℂ) • g := by
          dsimp [φ]
          rw [map_smul, show Eext (restrictRealCLM b g) = g from extendRealCLMLinear_restrict b hg]
          ext x
          change (‖restrictRealCLM b g‖⁻¹ : ℝ) • g x = (‖restrictRealCLM b g‖⁻¹ : ℂ) • g x
          rw [← Complex.ofReal_inv, ← Complex.coe_algebraMap, algebraMap_smul]
        rw [hEφ_eq, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hgR_pos.le] at hEφ_le
        exact (inv_mul_le_iff₀ hgR_pos).mp hEφ_le |>.trans_eq (mul_one _)
    have hgR_eq : ‖restrictRealCLM b g‖ = ‖g‖ := le_antisymm hgR_le_g hg_le_gR
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let gR : StrongDual ℝ (realSpan b) := restrictRealCLM b g
    have hg_le_all : ∀ j : Fin U.card, ‖g (u j)‖ ≤ ‖g‖ := fun j ↦
      (g.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg g) (hu_le j))
    by_contra! hstrict
    let Mmax : ℝ := Finset.univ.sup' ⟨⟨0, hU_pos⟩, Finset.mem_univ _⟩ fun j ↦ |gR (uR j)|
    have hM_lt : Mmax < ‖g‖ := by
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup'
        (⟨⟨0, hU_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin U.card)).Nonempty)
        fun j ↦ |gR (uR j)|
      dsimp [Mmax]; rw [hj₀]
      have hnorm : |gR (uR j₀)| = ‖g (u j₀)‖ := by
        change |(g (uR j₀).1).re| = ‖g (uR j₀).1‖
        have him : (g (uR j₀).1).im = 0 := hg _ (uR j₀).2
        have heq : g (uR j₀).1 = ((g (uR j₀).1).re : ℂ) :=
          Complex.ext rfl (by simp [him])
        conv_rhs => rw [heq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      exact hnorm ▸ lt_of_le_of_ne (hg_le_all j₀) (hstrict j₀)
    have hM_bound : ∀ v ∈ E, ‖gR v‖ ≤ Mmax := fun v hv ↦ by
      have himg : Set.range uR = E := by
        ext w; simp only [Set.mem_range, uR]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hE_fin.mem_toFinset.mp (e.symm j).2,
          fun hw ↦ ⟨e ⟨w, hE_fin.mem_toFinset.mpr hw⟩, by simp⟩⟩
      rw [← himg] at hv; rcases hv with ⟨j, rfl⟩
      simpa [Real.norm_eq_abs] using Finset.le_sup' (fun i ↦ |gR (uR i)|) (Finset.mem_univ j)
    have hM_nn : 0 ≤ Mmax :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |gR (uR i)|) (Finset.mem_univ ⟨0, hU_pos⟩))
    have hconv_sub : Metric.closedBall (0 : realSpan b) 1 ⊆ {v : realSpan b | ‖gR v‖ ≤ Mmax} := by
      rw [← hball_eq]
      refine convexHull_min hM_bound fun a ha c hc p q hp hq hpq ↦ ?_
      change ‖gR (p • a + q • c)‖ ≤ Mmax
      calc ‖gR (p • a + q • c)‖ = ‖p * gR a + q * gR c‖ := by simp [map_add, map_smul]
        _ ≤ ‖p * gR a‖ + ‖q * gR c‖ := norm_add_le _ _
        _ = p * ‖gR a‖ + q * ‖gR c‖ := by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
        _ ≤ p * Mmax + q * Mmax := add_le_add (mul_le_mul_of_nonneg_left ha hp)
            (mul_le_mul_of_nonneg_left hc hq)
        _ = Mmax := by linear_combination Mmax * hpq
    have hgR_le_M : ‖gR‖ ≤ Mmax := ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v ↦ by
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hmem : (‖v‖⁻¹ : ℝ) • v ∈ Metric.closedBall (0 : realSpan b) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
            Real.norm_of_nonneg hv_pos.le]
          change ‖v‖⁻¹ * ‖v‖ ≤ 1
          rw [inv_mul_cancel₀ hv_pos.ne']
        have hle := hconv_sub hmem
        simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, norm_mul, Real.norm_of_nonneg
          (inv_nonneg.mpr hv_pos.le), inv_mul_le_iff₀ hv_pos] at hle
        exact hle.trans_eq (mul_comm _ _)
    linarith

/-! ### Lemma `lemreal`: Real dominance in real-vertex and real-facet norms -/

/-- **Lemma `lemreal`** (vertex case): if `u : Fin N → X` is a vertex system with `u j ∈ realSpan b`
for all `j`, then `‖x‖ ≤ ‖x + Complex.I • y‖` for any `x, y ∈ realSpan b`. -/
theorem lemreal_of_isVertexSystem {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u)
    (hu_real : ∀ j : Fin N, u j ∈ realSpan b) {x y : X} (hx : x ∈ realSpan b)
    (hy : y ∈ realSpan b) : ‖x‖ ≤ ‖x + Complex.I • y‖ := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨a, ha_eq, ha_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu (x + Complex.I • y)
  have hx_eq : x = ∑ j : Fin N, (a j).re • u j := by
    have hlhs : realPartOf b (x + Complex.I • y) = x := by
      rw [realPartOf_add, (realPartOf_eq_self_iff b).mpr hx,
        realPartOf_I_smul_of_mem_realSpan b hy, add_zero]
    rw [← hlhs, ha_eq]
    exact realPartOf_sum_smul b a hu_real
  have hx_rep : x = ∑ j : Fin N, ((a j).re : ℂ) • u j := by
    rw [hx_eq]; refine Finset.sum_congr rfl fun j _ ↦ (algebraMap_smul ℂ (a j).re (u j)).symm
  calc ‖x‖ ≤ ∑ j : Fin N, ‖((a j).re : ℂ)‖ :=
        hx_rep ▸ norm_le_sum_of_isVertexSystem hu (fun j ↦ ((a j).re : ℂ))
    _ = ∑ j : Fin N, |(a j).re| := by simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin N, ‖a j‖ := Finset.sum_le_sum fun j _ ↦ Complex.abs_re_le_norm (a j)
    _ = ‖x + Complex.I • y‖ := ha_norm.symm

/-- **Lemma `lemreal`** (facet case): if `f : Fin M → StrongDual ℂ X` is a facet system of real
functionals relative to `b`, then `‖x‖ ≤ ‖x + Complex.I • y‖` for any `x, y ∈ realSpan b`. -/
theorem lemreal_of_isFacetSystem {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ} {f : Fin M → StrongDual ℂ X}
    (hf : IsFacetSystem f) (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap)
    {x y : X} (hx : x ∈ realSpan b) (hy : y ∈ realSpan b) :
    ‖x‖ ≤ ‖x + Complex.I • y‖ := by
  obtain ⟨k, hk⟩ := hf.2 x
  have him_x : (f k x).im = 0 := hf_real k x hx
  have him_y : (f k y).im = 0 := hf_real k y hy
  have hfxy : ‖f k (x + Complex.I • y)‖ ^ 2 = (f k x).re ^ 2 + (f k y).re ^ 2 := by
    rw [map_add, map_smul, smul_eq_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [him_x, him_y]; ring
  have hfx_sq : ‖f k x‖ ^ 2 ≤ ‖f k (x + Complex.I • y)‖ ^ 2 := by
    rw [hfxy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him_x]
    nlinarith [sq_nonneg (f k y).re]
  have hfx_le : ‖f k x‖ ≤ ‖f k (x + Complex.I • y)‖ :=
    by nlinarith [norm_nonneg (f k x), norm_nonneg (f k (x + Complex.I • y))]
  exact hk.trans (hfx_le.trans (hf.1 k _))

/-- Coordinate real part norm contraction in complex polytope norms with real vertices. -/
theorem norm_realPartOf_le_of_isVertexSystem {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u)
    (hu_real : ∀ j : Fin N, u j ∈ realSpan b) (z : X) :
    ‖realPartOf b z‖ ≤ ‖z‖ := by
  simpa only [realPartOf_add_I_smul_imagPartOf] using lemreal_of_isVertexSystem b hu hu_real
    (realPartOf_mem_realSpan b z) (imagPartOf_mem_realSpan b z)

/-- Coordinate imaginary part norm contraction in complex polytope norms with real vertices. -/
theorem norm_imagPartOf_le_of_isVertexSystem {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u)
    (hu_real : ∀ j : Fin N, u j ∈ realSpan b) (z : X) :
    ‖imagPartOf b z‖ ≤ ‖z‖ := by
  have hneg : (-Complex.I) • z = imagPartOf b z + Complex.I • (-realPartOf b z) := by
    have hz := realPartOf_add_I_smul_imagPartOf b z
    calc (-Complex.I) • z
        = (-Complex.I) • (realPartOf b z + Complex.I • imagPartOf b z) := by rw [hz]
      _ = imagPartOf b z + Complex.I • (-realPartOf b z) := by
          rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg,
            ← neg_smul, add_comm]
  calc ‖imagPartOf b z‖ ≤ ‖imagPartOf b z + Complex.I • (-realPartOf b z)‖ :=
        lemreal_of_isVertexSystem b hu hu_real (imagPartOf_mem_realSpan b z)
          ((realSpan b).neg_mem (realPartOf_mem_realSpan b z))
    _ = ‖(-Complex.I) • z‖ := by rw [hneg]
    _ = ‖z‖ := by simp [norm_smul]

/-- Coordinate real part norm contraction in adjoint complex polytope norms with real facets. -/
theorem norm_realPartOf_le_of_isFacetSystem {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ} {f : Fin M → StrongDual ℂ X}
    (hf : IsFacetSystem f) (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap)
    (z : X) :
    ‖realPartOf b z‖ ≤ ‖z‖ := by
  simpa only [realPartOf_add_I_smul_imagPartOf] using lemreal_of_isFacetSystem b hf hf_real
    (realPartOf_mem_realSpan b z) (imagPartOf_mem_realSpan b z)

/-- Coordinate imaginary-part norm contraction in adjoint complex polytope norms with real
facets. -/
theorem norm_imagPartOf_le_of_isFacetSystem {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ} {f : Fin M → StrongDual ℂ X}
    (hf : IsFacetSystem f) (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap)
    (z : X) :
    ‖imagPartOf b z‖ ≤ ‖z‖ := by
  have hneg : (-Complex.I) • z = imagPartOf b z + Complex.I • (-realPartOf b z) := by
    have hz := realPartOf_add_I_smul_imagPartOf b z
    calc (-Complex.I) • z
        = (-Complex.I) • (realPartOf b z + Complex.I • imagPartOf b z) := by rw [hz]
      _ = imagPartOf b z + Complex.I • (-realPartOf b z) := by
          rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg,
            ← neg_smul, add_comm]
  calc ‖imagPartOf b z‖ ≤ ‖imagPartOf b z + Complex.I • (-realPartOf b z)‖ :=
        lemreal_of_isFacetSystem b hf hf_real (imagPartOf_mem_realSpan b z)
          ((realSpan b).neg_mem (realPartOf_mem_realSpan b z))
    _ = ‖(-Complex.I) • z‖ := by rw [hneg]
    _ = ‖z‖ := by simp [norm_smul]

end

end Papers.arxiv_2504_03542
