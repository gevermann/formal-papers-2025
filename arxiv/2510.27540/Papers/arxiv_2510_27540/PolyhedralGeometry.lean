module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Polyhedral Projections, PLQ Regularity, and Frank--Wolfe Attainment

Polyhedral geometry and convex-analytic foundations for Section 4.2 of *Linear Convergence and
Error Bounds for Optimization Without Strong Convexity* (`arXiv:2510.27540v1`):

- Fourier--Motzkin projection (`isConvexPolyhedron_prod_fst`, `isConvexPolyhedron_prod_fst_pi`),
  products (`isConvexPolyhedron_prod`), affine/linear images
  (`isConvexPolyhedron_image_affineMap_of_finiteDimensional`,
  `isConvexPolyhedron_image_affineMap`, `isConvexPolyhedron_image_linearMap`), and Minkowski sums
  (`isConvexPolyhedron_add`).
- Polyhedral equality and symmetric matrix helpers (`isConvexPolyhedron_setOf_forall_eq`,
  `isConvexPolyhedron_setOf_forall_eq_euc`, `inner_toEuclideanLin_symm`,
  `starProjection_adjoint`, `isSymm_toEuclideanCLM_symm`,
  `dotProduct_mulVec_eq_inner_toEuclideanLin`).
- Lower semicontinuity, $\Gamma_0$ membership, and PSD normalization (`IsPLQFunction.ne_bot`,
  `IsPLQFunction.lowerSemicontinuous`, `IsPLQFunction.inGamma0`, `IsPLFunction.lowerSemicontinuous`,
  `IsPLFunction.inGamma0`, `exists_isPLQFunction_posSemidef_rep`).
- Frank--Wolfe quadratic attainment (`exists_isMinOn_quadratic_of_bddBelow_polyhedron`) and
  subgradient attainment (`exists_mem_subdifferential_of_fenchelConjugate_ne_top`).

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), Section 4.2
  (`\label{sec:algs}`, Proof of `\label{prop:linconv}`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### Fourier--Motzkin Projection and Affine Images of Convex Polyhedra -/

private noncomputable def evalZeroAffine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (g : E × ℝ →ᴬ[ℝ] ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := g (x, 0)
  linear := g.toAffineMap.linear.comp (LinearMap.inl ℝ E ℝ)
  map_vadd' x v := by
    simpa [vadd_eq_add] using g.toAffineMap.map_vadd (x, (0 : ℝ)) (v, (0 : ℝ))
  cont := g.continuous.comp (continuous_id.prodMk continuous_const)

private lemma continuousAffineMap_prod_decomp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (g : E × ℝ →ᴬ[ℝ] ℝ) (x : E) (t : ℝ) :
    g (x, t) = evalZeroAffine g x + (g (0, 1) - g (0, 0)) * t := by
  have hv1 := g.toAffineMap.map_vadd (x, (0 : ℝ)) ((0 : E), t)
  have hv2 := g.toAffineMap.map_vadd ((0 : E), (0 : ℝ)) ((0 : E), (1 : ℝ))
  have h3 : g.toAffineMap.linear ((0 : E), t) = t * g.toAffineMap.linear ((0 : E), (1 : ℝ)) := by
    simpa [smul_eq_mul] using g.toAffineMap.linear.map_smul t ((0 : E), (1 : ℝ))
  simp only [vadd_eq_add, Prod.mk_add_mk, zero_add, add_zero] at hv1 hv2
  change g (x, t) = g.toAffineMap.linear ((0 : E), t) + g (x, 0) at hv1
  change g (0, 1) = g.toAffineMap.linear ((0 : E), (1 : ℝ)) + g (0, 0) at hv2
  have hlin : g.toAffineMap.linear ((0 : E), (1 : ℝ)) = g (0, 1) - g (0, 0) := by linarith
  change g (x, t) = g (x, 0) + (g (0, 1) - g (0, 0)) * t
  rw [hv1, h3, hlin]; ring

/-- One-step Fourier--Motzkin elimination: projecting a convex polyhedron in `E × ℝ` onto the
first coordinate produces a convex polyhedron in `E`. -/
theorem isConvexPolyhedron_prod_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P : Set (E × ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (Prod.fst '' P) := by
  classical
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let g₀ : Fin k → (E →ᴬ[ℝ] ℝ) := fun i ↦ evalZeroAffine (g i)
  let a : Fin k → ℝ := fun i ↦ g i (0, 1) - g i (0, 0)
  have hdec (i : Fin k) (x : E) (t : ℝ) : g i (x, t) = g₀ i x + a i * t :=
    continuousAffineMap_prod_decomp (g i) x t
  let ι := {i : Fin k // a i = 0} ⊕ ({i : Fin k // 0 < a i} × {j : Fin k // a j < 0})
  let h : ι → (E →ᴬ[ℝ] ℝ) := Sum.elim (fun i ↦ g₀ i.1)
    (fun p ↦ (a p.1.1) • g₀ p.2.1 + (-a p.2.1) • g₀ p.1.1)
  have heq : Prod.fst '' {p : E × ℝ | ∀ i, g i p ≤ 0} = {x : E | ∀ idx : ι, h idx x ≤ 0} := by
    ext x
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩ (i | p)
      · have hti := ht i.1; rw [hdec, i.2, zero_mul, add_zero] at hti; exact hti
      · have hti := ht p.1.1; have htj := ht p.2.1; rw [hdec] at hti htj
        simp only [h, Sum.elim_inr, ContinuousAffineMap.add_apply, ContinuousAffineMap.smul_apply,
          smul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_left hti (neg_nonneg.mpr p.2.2.le),
          mul_le_mul_of_nonneg_left htj p.1.2.le]
    · intro hcond
      have h0 (i : Fin k) (hi : a i = 0) : g₀ i x ≤ 0 := by simpa [h] using hcond (Sum.inl ⟨i, hi⟩)
      have hpair (i : Fin k) (hi : 0 < a i) (j : Fin k) (hj : a j < 0) :
          a i * g₀ j x + (-a j) * g₀ i x ≤ 0 := by
        simpa [h] using hcond (Sum.inr ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      let Ineg : Finset (Fin k) := Finset.univ.filter fun i ↦ a i < 0
      let Ipos : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < a i
      have hex_t : ∃ t : ℝ, ∀ i : Fin k, g₀ i x + a i * t ≤ 0 := by
        by_cases hneg : Ineg.Nonempty
        · refine ⟨Ineg.sup' hneg (fun i ↦ g₀ i x / (-a i)), fun i ↦ ?_⟩
          rcases lt_trichotomy (a i) 0 with hai | hai | hai
          · have hi : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
            have hm := mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j ↦ g₀ j x / (-a j)) hi) (neg_pos.mpr hai).le
            rw [mul_div_cancel₀ _ (neg_pos.mpr hai).ne'] at hm; linarith
          · simpa [hai] using h0 i hai
          · have hsup : Ineg.sup' hneg (fun j ↦ g₀ j x / (-a j)) ≤ (-g₀ i x) / a i := by
              refine Finset.sup'_le hneg _ fun j hj ↦ ?_
              have haj : a j < 0 := (Finset.mem_filter.mp hj).2
              rw [div_le_div_iff₀ (neg_pos.mpr haj) hai]; linarith [hpair i hai j haj]
            have hm := mul_le_mul_of_nonneg_left hsup hai.le
            rw [mul_div_cancel₀ _ hai.ne'] at hm; linarith
        · by_cases hpos : Ipos.Nonempty
          · refine ⟨Ipos.inf' hpos (fun i ↦ (-g₀ i x) / a i), fun i ↦ ?_⟩
            rcases lt_trichotomy (a i) 0 with hai | hai | hai
            · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩⟩ hneg
            · simpa [hai] using h0 i hai
            · have hi : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
              have hm := mul_le_mul_of_nonneg_left
                (Finset.inf'_le (fun j ↦ (-g₀ j x) / a j) hi) hai.le
              rw [mul_div_cancel₀ _ hai.ne'] at hm; linarith
          · refine ⟨0, fun i ↦ ?_⟩
            rcases lt_trichotomy (a i) 0 with hai | hai | hai
            · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩⟩ hneg
            · simpa [hai] using h0 i hai
            · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩⟩ hpos
      obtain ⟨t, ht⟩ := hex_t
      exact ⟨t, fun i ↦ (hdec i x t).symm ▸ ht i⟩
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall h

private noncomputable def prodPiConsEquiv (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (m : ℕ) :
    ((E × (Fin m → ℝ)) × ℝ) ≃L[ℝ] E × (Fin (m + 1) → ℝ) where
  toFun p := (p.1.1, Fin.cons p.2 p.1.2)
  invFun q := ((q.1, Fin.tail q.2), q.2 0)
  map_add' _ _ := by
    ext i <;> [rfl; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp]
  map_smul' _ _ := by
    ext i <;> [rfl; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp]
  left_inv p := by rcases p with ⟨⟨u, v⟩, t⟩; simp [Fin.tail_cons]
  right_inv q := by rcases q with ⟨u, w⟩; simp [Fin.cons_self_tail]
  continuous_toFun :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ Fin.cases continuous_snd
      (fun j ↦ (continuous_apply j).comp (continuous_snd.comp continuous_fst)) i)
  continuous_invFun :=
    (continuous_fst.prodMk (continuous_pi fun j ↦
      (continuous_apply j.succ).comp continuous_snd)).prodMk
      ((continuous_apply 0).comp continuous_snd)

/-- Multi-step Fourier--Motzkin elimination: projecting a convex polyhedron in `E × (Fin m → ℝ)`
onto `E` yields a convex polyhedron. -/
theorem isConvexPolyhedron_prod_fst_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (m : ℕ) {P : Set (E × (Fin m → ℝ))}
    (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (Prod.fst '' P) := by
  induction m with
  | zero =>
    let ι : E →ᴬ[ℝ] E × (Fin 0 → ℝ) :=
      { toFun := fun x ↦ (x, 0), linear := LinearMap.inl ℝ E (Fin 0 → ℝ),
        map_vadd' := fun _ _ ↦ Prod.ext (by simp) (Subsingleton.elim _ _),
        cont := continuous_id.prodMk continuous_const }
    have heq : Prod.fst '' P = ι ⁻¹' P := by
      ext x
      simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_preimage,
        ι, ContinuousAffineMap.coe_mk, AffineMap.coe_mk]
      exact ⟨fun ⟨w, hw⟩ ↦ by rwa [Subsingleton.elim 0 w], fun hx ↦ ⟨0, hx⟩⟩
    rw [heq]; exact hP.preimage ι
  | succ m ih =>
    let eA : ((E × (Fin m → ℝ)) × ℝ) →ᴬ[ℝ] E × (Fin (m + 1) → ℝ) :=
      (prodPiConsEquiv E m).toContinuousLinearMap.toContinuousAffineMap
    have hQ₁ := isConvexPolyhedron_prod_fst (hP.preimage eA)
    have heq : Prod.fst '' (Prod.fst '' (eA ⁻¹' P)) = Prod.fst '' P := by
      ext x
      simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_preimage,
        eA, ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearEquiv.coe_coe,
        prodPiConsEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
      exact ⟨fun ⟨v, t, hv⟩ ↦ ⟨Fin.cons t v, hv⟩,
        fun ⟨w, hw⟩ ↦ ⟨Fin.tail w, w 0, by simpa [Fin.cons_self_tail] using hw⟩⟩
    rw [← heq]; exact ih hQ₁

/-- The Cartesian product of two convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {P₁ : Set E} {P₂ : Set F}
    (hP₁ : TauCeti.IsConvexPolyhedron P₁) (hP₂ : TauCeti.IsConvexPolyhedron P₂) :
    TauCeti.IsConvexPolyhedron (P₁ ×ˢ P₂) :=
  (hP₁.preimage (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap).inter
    (hP₂.preimage (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap)

/-- The set `{x : E | ∀ i, p i → f i x = 0}` cut out by finitely many conditional affine equalities
is a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_forall_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Finite ι] (p : ι → Prop) (f : ι → (E →ᴬ[ℝ] ℝ)) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i, p i → f i x = 0} := by
  classical
  let g : ι × Bool → (E →ᴬ[ℝ] ℝ) := fun q ↦
    if p q.1 then (if q.2 then f q.1 else -f q.1) else 0
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x; simp only [Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : p i
  · simp only [g, hi, ↓reduceIte, Bool.false_eq_true, ContinuousAffineMap.neg_apply, neg_nonpos]
    exact ⟨fun h ↦ ⟨(h trivial).ge, (h trivial).le⟩, fun ⟨h1, h2⟩ _ ↦ le_antisymm h2 h1⟩
  · simp [g, hi]

/-- The set `{x : E | ∀ i, p i → f i x = 0}` cut out by finitely many conditional vector affine
equalities into `Euc n` is a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_forall_eq_euc {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Finite ι] {n : ℕ} (p : ι → Prop)
    (f : ι → (E →ᴬ[ℝ] Euc n)) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i, p i → f i x = 0} := by
  have heq : {x : E | ∀ i, p i → f i x = 0} =
      {x : E | ∀ q : ι × Fin n, p q.1 →
        ((EuclideanSpace.proj q.2).toContinuousAffineMap.comp (f q.1)) x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, PiLp.ext_iff, ContinuousAffineMap.coe_comp,
      ContinuousLinearMap.coe_toContinuousAffineMap, EuclideanSpace.coe_proj,
      Function.comp_apply, Prod.forall]
    exact ⟨fun h a b ha ↦ h a ha b, fun h a ha b ↦ h a b ha⟩
  rw [heq]; exact isConvexPolyhedron_setOf_forall_eq (fun q : ι × Fin n ↦ p q.1) _

/-- The image of a convex polyhedron under a continuous affine map between finite-dimensional
real normed spaces is a convex polyhedron. -/
theorem isConvexPolyhedron_image_affineMap_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ᴬ[ℝ] F) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (T '' P) := by
  let eE := (Module.finBasis ℝ E).equivFunL; let eF := (Module.finBasis ℝ F).equivFunL
  let p₁ : F × (Fin (Module.finrank ℝ E) → ℝ) →ᴬ[ℝ] F :=
    (ContinuousLinearMap.fst ℝ F _).toContinuousAffineMap
  let p₂ : F × (Fin (Module.finrank ℝ E) → ℝ) →ᴬ[ℝ] E :=
    (eE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ F _)).toContinuousAffineMap
  let diffMap := eF.toContinuousLinearMap.toContinuousAffineMap.comp (T.comp p₂ - p₁)
  let eqSet : Set (F × (Fin (Module.finrank ℝ E) → ℝ)) :=
    {q | ∀ j : Fin (Module.finrank ℝ F), True →
      ((ContinuousLinearMap.proj j).toContinuousAffineMap.comp diffMap) q = 0}
  have heqSet : eqSet = {q | T (eE.symm q.2) = q.1} := by
    ext q; simp only [eqSet, Set.mem_ofPred_eq, true_implies]; constructor
    · intro h; apply eF.injective; rw [← sub_eq_zero, ← map_sub]; ext j
      simpa [diffMap, p₁, p₂] using h j
    · intro h j; simp [diffMap, p₁, p₂, h]
  have him : Prod.fst '' ((p₂ ⁻¹' P) ∩ eqSet) = T '' P := by
    ext y; rw [heqSet]
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Prod.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨w, hwP, hwT⟩ ↦ ⟨eE.symm w, hwP, hwT⟩,
      fun ⟨x, hxP, hxT⟩ ↦ ⟨eE x, by simpa [p₂] using hxP, by simpa [p₂] using hxT⟩⟩
  rw [← him]
  exact isConvexPolyhedron_prod_fst_pi (Module.finrank ℝ E)
    ((hP.preimage p₂).inter (isConvexPolyhedron_setOf_forall_eq (fun _ ↦ True) _))

/-- The image of a convex polyhedron in `Euc m` under a continuous affine map `T : Euc m →ᴬ[ℝ]
Euc n` is a convex polyhedron in `Euc n`. -/
theorem isConvexPolyhedron_image_affineMap {m n : ℕ} (T : Euc m →ᴬ[ℝ] Euc n) {P : Set (Euc m)}
    (hP : TauCeti.IsConvexPolyhedron P) : TauCeti.IsConvexPolyhedron (T '' P) :=
  isConvexPolyhedron_image_affineMap_of_finiteDimensional T hP

/-- The image of a convex polyhedron in `Euc m` under a continuous linear map `T : Euc m →L[ℝ]
Euc n` is a convex polyhedron in `Euc n`. -/
theorem isConvexPolyhedron_image_linearMap {m n : ℕ} (T : Euc m →L[ℝ] Euc n) {P : Set (Euc m)}
    (hP : TauCeti.IsConvexPolyhedron P) : TauCeti.IsConvexPolyhedron (T '' P) :=
  isConvexPolyhedron_image_affineMap T.toContinuousAffineMap hP

/-- The Minkowski sum of two convex polyhedra in a finite-dimensional real normed space is a convex
polyhedron. -/
theorem isConvexPolyhedron_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P₁ P₂ : Set E} (hP₁ : TauCeti.IsConvexPolyhedron P₁)
    (hP₂ : TauCeti.IsConvexPolyhedron P₂) : TauCeti.IsConvexPolyhedron (P₁ + P₂) := by
  let addMap : E × E →ᴬ[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).toContinuousAffineMap
  rw [show P₁ + P₂ = addMap '' (P₁ ×ˢ P₂) by ext z; simp [addMap, Set.mem_add]]
  exact isConvexPolyhedron_image_affineMap_of_finiteDimensional addMap
    (isConvexPolyhedron_prod hP₁ hP₂)

/-! ### Lower Semicontinuity, $\Gamma_0$, and PSD Normalization of PLQ Functions -/

/-- Every PLQ function never takes the value `⊥`. -/
theorem IsPLQFunction.ne_bot {n : ℕ} {f : Euc n → EReal} (hf : IsPLQFunction f) (x : Euc n) :
    f x ≠ ⊥ := hf.1 x

/-- Every piecewise linear-quadratic function is lower semicontinuous. -/
theorem IsPLQFunction.lowerSemicontinuous {n : ℕ} {f : Euc n → EReal} (hf : IsPLQFunction f) :
    LowerSemicontinuous f := by
  rcases hf with ⟨hbot, k, P, Q, c, b, hP, hdom, heval⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  rcases eq_or_ne a ⊤ with rfl | htop
  · convert isClosed_univ using 1; ext x; simp
  rcases eq_or_ne a ⊥ with rfl | hbot_a
  · convert isClosed_empty using 1; ext x; simp [hbot x]
  let r : ℝ := a.toReal
  have ha : a = (r : EReal) := (EReal.coe_toReal htop hbot_a).symm
  have heq : f ⁻¹' Set.Iic a = ⋃ i : Fin k, P i ∩
      {x : Euc n | (1 / 2 : ℝ) * ⟪x, (Q i).toEuclideanLin x⟫_ℝ + ⟪c i, x⟫_ℝ + b i ≤ r} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, ha, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hle
      have hx_dom : x ∈ {y : Euc n | f y ≠ ⊤} := ne_top_of_le_ne_top (EReal.coe_ne_top r) hle
      rw [hdom, Set.mem_iUnion] at hx_dom; obtain ⟨i, hxi⟩ := hx_dom
      exact ⟨i, hxi, by rwa [heval i x hxi, EReal.coe_le_coe_iff] at hle⟩
    · rintro ⟨i, hxi, hle⟩; rwa [heval i x hxi, EReal.coe_le_coe_iff]
  rw [heq]
  refine isClosed_iUnion_of_finite fun i ↦
    (hP i).2.1.isClosed.inter (isClosed_le ?_ continuous_const)
  exact ((continuous_const.mul (continuous_id.inner
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i)).continuous.comp continuous_id))).add
    (continuous_const.inner continuous_id)).add continuous_const

/-- A proper convex PLQ function belongs to $\Gamma_0(\mathbb{R}^n)$. -/
theorem IsPLQFunction.inGamma0 {n : ℕ} {f : Euc n → EReal} (hf : IsPLQFunction f)
    (hne : ∃ x : Euc n, f x ≠ ⊤)
    (hconv : Convex ℝ {p : Euc n × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    VariationalAnalysis.InGamma0 f := ⟨⟨hf.1, hne⟩, hf.lowerSemicontinuous, hconv⟩

/-- Every piecewise linear function is lower semicontinuous. -/
theorem IsPLFunction.lowerSemicontinuous {n : ℕ} {f : Euc n → EReal} (hf : IsPLFunction f) :
    LowerSemicontinuous f := hf.isPLQFunction.lowerSemicontinuous

/-- A proper convex PL function belongs to $\Gamma_0(\mathbb{R}^n)$. -/
theorem IsPLFunction.inGamma0 {n : ℕ} {f : Euc n → EReal} (hf : IsPLFunction f)
    (hne : ∃ x : Euc n, f x ≠ ⊤)
    (hconv : Convex ℝ {p : Euc n × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    VariationalAnalysis.InGamma0 f := hf.isPLQFunction.inGamma0 hne hconv

/-- Symmetry of `⟪u, Q.toEuclideanLin v⟫_ℝ` for symmetric real matrices `Q`. -/
theorem inner_toEuclideanLin_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (u v : Euc n) : ⟪u, Q.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin u, v⟫_ℝ := by
  have hclm : (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Q := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq]
  calc ⟪u, Q.toEuclideanLin v⟫_ℝ
      = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) Q).adjoint u, v⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left, Matrix.toEuclideanCLM_apply]
    _ = ⟪Q.toEuclideanLin u, v⟫_ℝ := by rw [hclm, Matrix.toEuclideanCLM_apply]

/-- Orthogonal projection onto a submodule is self-adjoint. -/
theorem starProjection_adjoint {n : ℕ} (W : Submodule ℝ (Euc n)) :
    (W.starProjection).adjoint = W.starProjection :=
  ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (W.inner_starProjection_left_eq_right u v).symm

/-- A self-adjoint continuous linear operator on `Euc n` corresponds to a symmetric matrix. -/
theorem isSymm_toEuclideanCLM_symm {n : ℕ} (T : Euc n →L[ℝ] Euc n) (hT : T.adjoint = T) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T).IsSymm := by
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T)ᵀ = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have happ : Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T) = T := by
    simp
  rw [← Matrix.adjoint_toEuclideanCLM, happ, hT]

/-- Coordinate quadratic form `star x ⬝ᵥ (M *ᵥ x)` equals `⟪toLp 2 x, M.toEuclideanLin (toLp 2 x)⟫`.
-/
theorem dotProduct_mulVec_eq_inner_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
  simp only [star_trivial, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, dotProduct, Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- A convex PLQ function admits a representation in which every piece matrix `Q i` is positive
semidefinite. -/
theorem exists_isPLQFunction_posSemidef_rep {n : ℕ} {f : Euc n → EReal} (hf : IsPLQFunction f)
    (hconv : Convex ℝ {p : Euc n × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    ∃ (k : ℕ) (P : Fin k → Set (Euc n)) (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
      (c : Fin k → Euc n) (b : Fin k → ℝ),
      (∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i) ∧ (Q i).PosSemidef) ∧
      {x : Euc n | f x ≠ ⊤} = (⋃ i : Fin k, P i) ∧
      ∀ i : Fin k, ∀ x ∈ P i,
        f x = (((1 / 2 : ℝ) * ⟪x, (Q i).toEuclideanLin x⟫_ℝ + ⟪c i, x⟫_ℝ + b i : ℝ) : EReal) := by
  rcases hf with ⟨hbot, k, P, Q, c, b, hP, hdom, heval⟩
  have htoReal_conv := TauCeti.convexOn_toReal hconv hbot
  have hpiece : ∀ i : Fin k, ∃ (Qi : Matrix (Fin n) (Fin n) ℝ) (ci : Euc n) (bi : ℝ),
      Qi.PosSemidef ∧ ∀ x ∈ P i,
        ((1 / 2 : ℝ) * ⟪x, Qi.toEuclideanLin x⟫_ℝ + ⟪ci, x⟫_ℝ + bi) =
          (1 / 2 : ℝ) * ⟪x, (Q i).toEuclideanLin x⟫_ℝ + ⟪c i, x⟫_ℝ + b i := by
    intro i
    obtain ⟨z₀, hz₀⟩ := (hP i).1.intrinsicInterior (hP i).2.1.convex
    have hz₀P : z₀ ∈ P i := intrinsicInterior_subset hz₀
    let V : Submodule ℝ (Euc n) := (affineSpan ℝ (P i)).direction
    have hdir_nonneg : ∀ d ∈ V, 0 ≤ ⟪d, (Q i).toEuclideanLin d⟫_ℝ := by
      intro d hd
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz₀ hd)
      let t : ℝ := δ / 2; have ht_pos : 0 < t := by positivity
      have hp : z₀ + t • d ∈ P i :=
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ)
      have hm : z₀ - t • d ∈ P i := by
        rw [sub_eq_add_neg, ← neg_smul]; exact hball
          (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]; exact half_lt_self hδ)
      have hsub : P i ⊆ {x : Euc n | f x ≠ ⊤} := fun x hx ↦ hdom ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
      have hmid := htoReal_conv.2 (hsub hp) (hsub hm) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      dsimp only at hmid
      rw [show (1 / 2 : ℝ) • (z₀ + t • d) + (1 / 2 : ℝ) • (z₀ - t • d) = z₀ by module,
        heval i z₀ hz₀P, heval i _ hp, heval i _ hm] at hmid
      simp only [EReal.toReal_coe, smul_eq_mul, map_add, map_sub, map_smul, inner_add_left,
        inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right] at hmid
      exact nonneg_of_mul_nonneg_right
        (by linarith : 0 ≤ (1 / 2 : ℝ) * t ^ 2 * ⟪d, (Q i).toEuclideanLin d⟫_ℝ) (by positivity)
    let π : Euc n →L[ℝ] Euc n := V.starProjection
    let Pmat : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm π
    have hPmat_ap (x : Euc n) : Pmat.toEuclideanLin x = π x := by
      rw [← Matrix.toEuclideanCLM_apply]; simp [Pmat]
    let Qi : Matrix (Fin n) (Fin n) ℝ := Pmatᵀ * Q i * Pmat
    have hQi_symm : Qi.IsSymm := by
      simp only [Qi, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
        (hP i).2.2.eq, Matrix.mul_assoc]
    have hQi_psd : Qi.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQi_symm fun v ↦ ?_
      rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
      let x := WithLp.toLp 2 v
      change 0 ≤ ⟪x, (Pmatᵀ * Q i * Pmat).toEuclideanLin x⟫_ℝ
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial Pmat,
        ← Matrix.inner_toEuclideanLin_toEuclideanLin Pmat (Q i) x, hPmat_ap]
      exact hdir_nonneg (π x) (V.starProjection_apply_mem x)
    let w₀ : Euc n := z₀ - π z₀
    let ci : Euc n := π ((Q i).toEuclideanLin w₀ + c i)
    let bi : ℝ := (1 / 2 : ℝ) * ⟪w₀, (Q i).toEuclideanLin w₀⟫_ℝ + ⟪c i, w₀⟫_ℝ + b i
    refine ⟨Qi, ci, bi, hQi_psd, fun x hxP ↦ ?_⟩
    have hx_sub : x - z₀ ∈ V := by
      rw [show V = vectorSpan ℝ (P i) from direction_affineSpan ℝ (P i)]
      exact vsub_mem_vectorSpan ℝ hxP hz₀P
    have hpx : π x - π z₀ = x - z₀ := by
      simpa [map_sub] using V.starProjection_eq_self_iff.mpr hx_sub
    have hx_eq : x = π x + w₀ := by
      calc x = (x - z₀) + z₀ := by abel
        _ = (π x - π z₀) + z₀ := by rw [← hpx]
        _ = π x + w₀ := by dsimp only [w₀]; abel
    have hq_quad : ⟪x, Qi.toEuclideanLin x⟫_ℝ = ⟪π x, (Q i).toEuclideanLin (π x)⟫_ℝ := by
      dsimp [Qi]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial Pmat,
        ← Matrix.inner_toEuclideanLin_toEuclideanLin Pmat (Q i) x, hPmat_ap]
    have hc_quad : ⟪ci, x⟫_ℝ = ⟪(Q i).toEuclideanLin w₀ + c i, π x⟫_ℝ :=
      V.inner_starProjection_left_eq_right _ x
    have hxw_sym : ⟪π x, (Q i).toEuclideanLin w₀⟫_ℝ = ⟪w₀, (Q i).toEuclideanLin (π x)⟫_ℝ := by
      rw [inner_toEuclideanLin_symm (hP i).2.2, real_inner_comm]
    rw [hq_quad, hc_quad]
    conv_rhs => rw [hx_eq]
    simp only [map_add, inner_add_left, inner_add_right]
    dsimp only [bi]
    linarith [hxw_sym, real_inner_comm ((Q i).toEuclideanLin w₀) (π x),
      real_inner_comm (c i) (π x)]
  choose Qi ci bi hQi_psd heq_piece using hpiece
  exact ⟨k, P, Qi, ci, bi, fun i ↦ ⟨(hP i).1, (hP i).2.1, hQi_psd i⟩, hdom,
    fun i x hx ↦ by rw [heval i x hx, heq_piece i x hx]⟩

/-! ### Frank--Wolfe Quadratic Attainment on Polyhedra -/

open scoped MatrixOrder in
/-- **Frank--Wolfe theorem**: a convex quadratic function bounded below on a nonempty convex
polyhedron attains its minimum on the polyhedron. -/
theorem exists_isMinOn_quadratic_of_bddBelow_polyhedron {n : ℕ} {P : Set (Euc n)}
    (hne : P.Nonempty) (hP : TauCeti.IsConvexPolyhedron P)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : Euc n)
    (hbdd : ∃ M : ℝ, ∀ x ∈ P, M ≤ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ) :
    ∃ xStar ∈ P, IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
      P xStar := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨A, rfl⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hQ)
  let R := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hR_norm (x : Euc n) : ‖R x‖ ^ 2 = ⟪x, (Aᴴ * A).toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply]
    simpa [Matrix.one_mul] using Matrix.inner_toEuclideanLin_toEuclideanLin A 1 x
  let T : Euc n →L[ℝ] (Euc n × ℝ) := R.prod (innerSL ℝ c)
  let S : Set (Euc n × ℝ) := T '' P
  have hS_ne : S.Nonempty := hne.image T
  have hS_poly :=
    isConvexPolyhedron_image_affineMap_of_finiteDimensional T.toContinuousAffineMap hP
  let φ : Euc n × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + p.2
  have hφ_T (x : Euc n) : φ (T x) = (1 / 2 : ℝ) * ⟪x, (Aᴴ * A).toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ := by
    simp [φ, T, hR_norm]
  have hM_S : ∀ p ∈ S, M ≤ φ p := by rintro _ ⟨x, hxP, rfl⟩; rw [hφ_T]; exact hM x hxP
  let m : ℝ := sInf (φ '' S); let S₁ : Set (Euc n × ℝ) := S ∩ {p | φ p ≤ m + 1}
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨_, ⟨p, hpS, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hS_ne.image φ) (by linarith : m < m + 1)
    exact ⟨p, hpS, hlt.le⟩
  have hφ_cont : Continuous φ :=
    (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)).add continuous_snd
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    simp only [φ, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have htri : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hnn : (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 :=
      by nlinarith [sq_nonneg (‖p.1‖ - ‖q.1‖), mul_nonneg ha hb,
        show a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 =
          a * b * (‖p.1‖ - ‖q.1‖) ^ 2 by
          linear_combination (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2) * hab.symm]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, hnn]
  have hS₁_closed : IsClosed S₁ := hS_poly.isClosed.inter (isClosed_le hφ_cont continuous_const)
  have hS₁_conv : Convex ℝ S₁ := hS_poly.convex.inter (by simpa using hφ_conv.convex_le (m + 1))
  have hS₁_bdd : Bornology.IsBounded S₁ := by
    by_contra hunbdd
    have hex_y : ∀ k : ℕ, ∃ y ∈ S₁, (k + 1 : ℝ) ≤ ‖y‖ := fun k ↦ by
      by_contra hnot; push Not at hnot
      exact hunbdd (isBounded_iff_forall_norm_le.mpr ⟨k + 1, fun y hy ↦ (hnot y hy).le⟩)
    choose y hyS₁ hy_norm using hex_y
    let v : ℕ → Euc n × ℝ := fun k ↦ (‖y k‖)⁻¹ • y k
    have hv_mem (k : ℕ) : v k ∈ Metric.sphere (0 : Euc n × ℝ) 1 := by
      have hpos : 0 < ‖y k‖ := lt_of_lt_of_le (by positivity) (hy_norm k)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨d, hd_mem, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_sphere (0 : Euc n × ℝ) 1).tendsto_subseq hv_mem
    have hnorm_atTop : Tendsto (fun k ↦ ‖y (ψ k)‖) atTop atTop := tendsto_atTop_mono (fun k ↦ by
      have hψk : (k : ℝ) ≤ ψ k := by exact_mod_cast hψ_mono.id_le k
      linarith [hy_norm (ψ k)]) tendsto_natCast_atTop_atTop
    have hy_asymp :
        Tendsto (fun k ↦ y (ψ k)) atTop (AffineSpace.asymptoticNhds ℝ (Euc n × ℝ) d) := by
      rw [show (fun k ↦ y (ψ k)) = fun k ↦ ‖y (ψ k)‖ • v (ψ k) from funext fun k ↦ by
        have hpos : 0 < ‖y (ψ k)‖ := lt_of_lt_of_le (by positivity) (hy_norm (ψ k))
        simp [v, smul_smul, mul_inv_cancel₀ hpos.ne']]
      exact hnorm_atTop.atTop_smul_nhds_tendsto_asymptoticNhds hψ_lim
    have hd_rec : d ∈ Set.recessionCone ℝ S₁ := by
      rw [← SetLike.mem_coe, Convex.recessionCone_eq_asymptoticCone hS₁_conv hS₁_closed hS₁_ne]
      exact hy_asymp.frequently (Eventually.frequently (Eventually.of_forall fun k ↦ hyS₁ (ψ k)))
    obtain ⟨y₀, hy₀⟩ := hS₁_ne
    have hray (t : ℝ) (ht : 0 ≤ t) : M ≤ φ (y₀ + t • d) ∧ φ (y₀ + t • d) ≤ m + 1 := by
      have hm := Set.mem_recessionCone.mp hd_rec y₀ hy₀ t ht; exact ⟨hM_S _ hm.1, hm.2⟩
    have hn : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd_mem
    have hd1 : d.1 = 0 := by
      by_contra hd1_ne
      have hd1_sq : 0 < ‖d.1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd1_ne)
      have hd1_le : ‖d.1‖ ≤ 1 := (norm_fst_le d).trans_eq hn
      let t : ℝ := (2 / ‖d.1‖ ^ 2) * (|⟪y₀.1, d.1⟫_ℝ + d.2| + |m + 1 - φ y₀| + 1)
      have ht_nn : 0 ≤ t := by positivity
      have hle := (hray t ht_nn).2
      have hexp : φ (y₀ + t • d) =
          (1 / 2 : ℝ) * ‖d.1‖ ^ 2 * t ^ 2 + (⟪y₀.1, d.1⟫_ℝ + d.2) * t + φ y₀ := by
        simp only [φ, Prod.fst_add, Prod.snd_add]
        rw [Prod.smul_fst, Prod.smul_snd, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_nn,
          real_inner_smul_right, smul_eq_mul]; ring
      have hquad : (1 / 2 : ℝ) * ‖d.1‖ ^ 2 * t = |⟪y₀.1, d.1⟫_ℝ + d.2| + |m + 1 - φ y₀| + 1 := by
        dsimp [t]; field_simp [hd1_sq.ne']
      have h2 : 1 + |m + 1 - φ y₀| ≤ (1 / 2 : ℝ) * ‖d.1‖ ^ 2 * t + (⟪y₀.1, d.1⟫_ℝ + d.2) := by
        linarith [neg_abs_le (⟪y₀.1, d.1⟫_ℝ + d.2)]
      have hinv : 1 ≤ 2 / ‖d.1‖ ^ 2 := by
        rw [le_div_iff₀ hd1_sq]; nlinarith [hd1_le, norm_nonneg d.1]
      have h3 : 1 ≤ t := one_le_mul_of_one_le_of_one_le hinv
        (by linarith [abs_nonneg (⟪y₀.1, d.1⟫_ℝ + d.2), abs_nonneg (m + 1 - φ y₀)])
      have hprod := mul_le_mul h2 h3 (by positivity) (by linarith [abs_nonneg (m + 1 - φ y₀)])
      rw [mul_one] at hprod; rw [hexp] at hle; linarith [le_abs_self (m + 1 - φ y₀)]
    have hd2_abs : |d.2| = 1 := by simpa [Prod.norm_def, hd1] using hn
    let t : ℝ := |m + 1 - φ y₀| + |φ y₀ - M| + 1
    have hray_t := hray t (by positivity)
    have hval : φ (y₀ + t • d) = φ y₀ + t * d.2 := by
      simp only [φ, hd1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero, smul_eq_mul]; ring
    rw [hval] at hray_t
    rcases abs_eq zero_le_one |>.mp hd2_abs with hd2 | hd2 <;>
      [rw [hd2, mul_one] at hray_t; rw [hd2, mul_neg_one] at hray_t] <;>
      linarith [le_abs_self (m + 1 - φ y₀), abs_nonneg (φ y₀ - M), le_abs_self (φ y₀ - M),
        abs_nonneg (m + 1 - φ y₀)]
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    (isCompact_iff_isClosed_bounded.mpr ⟨hS₁_closed, hS₁_bdd⟩).exists_isMinOn
      hS₁_ne hφ_cont.continuousOn
  obtain ⟨xStar, hxStarP, hxStarT⟩ := hpStar_mem.1
  refine ⟨xStar, hxStarP, fun x hxP ↦ ?_⟩
  change (1 / 2 : ℝ) * ⟪xStar, (Aᴴ * A).toEuclideanLin xStar⟫_ℝ + ⟪c, xStar⟫_ℝ ≤
    (1 / 2 : ℝ) * ⟪x, (Aᴴ * A).toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ
  rw [← hφ_T xStar, ← hφ_T x, hxStarT]
  by_cases hx_mem : T x ∈ S₁
  · exact hpStar_min hx_mem
  · exact hpStar_mem.2.trans
      (by by_contra hle; push Not at hle; exact hx_mem ⟨⟨x, hxP, rfl⟩, hle⟩ : m + 1 < φ (T x)).le

/-- If `f ∈ Γ₀(ℝⁿ)` is PLQ and `f*(v) < +∞`, then `v` belongs to `∂f(x)` for some `x`. -/
theorem exists_mem_subdifferential_of_fenchelConjugate_ne_top {n : ℕ} {f : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f) {v : Euc n}
    (hv : TauCeti.fenchelConjugate (innerₗ (Euc n)) f v ≠ ⊤) :
    ∃ x : Euc n, v ∈ TauCeti.subdifferential (innerₗ (Euc n)) f x := by
  obtain ⟨k, P, Q, c, b, hP, hdom, heval⟩ :=
    exists_isPLQFunction_posSemidef_rep hf_plq hf_g0.convex_epigraph
  let r : ℝ := (TauCeti.fenchelConjugate (innerₗ (Euc n)) f v).toReal
  have hr : TauCeti.fenchelConjugate (innerₗ (Euc n)) f v = (r : EReal) :=
    (EReal.coe_toReal hv (hf_g0.fenchelConjugate.ne_bot v)).symm
  have hpiece_min : ∀ i : Fin k, ∃ xi ∈ P i, IsMinOn (fun x : Euc n ↦
      (1 / 2 : ℝ) * ⟪x, (Q i).toEuclideanLin x⟫_ℝ + ⟪c i - v, x⟫_ℝ) (P i) xi := fun i ↦ by
    refine exists_isMinOn_quadratic_of_bddBelow_polyhedron (hP i).1 (hP i).2.1 (hP i).2.2
      (c i - v) ⟨-r - b i, fun x hx ↦ ?_⟩
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc n)) f x v
    rw [heval i x hx, hr, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    rw [inner_sub_left]; linarith [real_inner_comm v x]
  choose x_i hx_iP hx_imin using hpiece_min
  obtain ⟨x₀, hx₀⟩ := hf_g0.exists_ne_top
  obtain ⟨i_init, _⟩ := Set.mem_iUnion.mp (by rwa [← hdom] : x₀ ∈ ⋃ i, P i)
  let val (i : Fin k) : ℝ :=
    (1 / 2 : ℝ) * ⟪x_i i, (Q i).toEuclideanLin (x_i i)⟫_ℝ + ⟪c i - v, x_i i⟫_ℝ + b i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ val ⟨i_init, Finset.mem_univ i_init⟩
  have hx₀_top : f (x_i i₀) ≠ ⊤ :=
    show x_i i₀ ∈ {x : Euc n | f x ≠ ⊤} from hdom ▸ Set.mem_iUnion.mpr ⟨i₀, hx_iP i₀⟩
  refine ⟨x_i i₀, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (Euc n))
    hf_g0.ne_bot hx₀_top).2 fun y hy ↦ ?_⟩
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (by rwa [← hdom] : y ∈ ⋃ i, P i)
  have h1 : val i₀ ≤ val j := hi₀ j (Finset.mem_univ j)
  have h2 : (1 / 2 : ℝ) * ⟪x_i j, (Q j).toEuclideanLin (x_i j)⟫_ℝ + ⟪c j - v, x_i j⟫_ℝ ≤
      (1 / 2 : ℝ) * ⟪y, (Q j).toEuclideanLin y⟫_ℝ + ⟪c j - v, y⟫_ℝ := hx_imin j hyj
  have hfx₀ : (f (x_i i₀)).toReal = (1 / 2 : ℝ) * ⟪x_i i₀, (Q i₀).toEuclideanLin (x_i i₀)⟫_ℝ +
      ⟪c i₀, x_i i₀⟫_ℝ + b i₀ := by rw [heval i₀ _ (hx_iP i₀), EReal.toReal_coe]
  have hfy : (f y).toReal = (1 / 2 : ℝ) * ⟪y, (Q j).toEuclideanLin y⟫_ℝ + ⟪c j, y⟫_ℝ + b j := by
    rw [heval j y hyj, EReal.toReal_coe]
  simp only [val, inner_sub_left] at h1 h2; simp only [innerₗ_apply_apply, inner_sub_left]
  linarith [real_inner_comm y v, real_inner_comm (x_i i₀) v]

end Papers.arxiv_2510_27540
