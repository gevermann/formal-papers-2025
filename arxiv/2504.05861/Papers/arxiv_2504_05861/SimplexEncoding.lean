module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_05861.SemiAlgebraic3Hop
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Section 2.3: Semi-Algebraic Encoding of `d`-Simplices & Polyhedra (`cor:3hop:simplices`)

This module provides:
1. A uniform description-complexity slice theorem (`exists_hasBoundedDescriptionComplexity_slices`):
   for any `TauCeti.IsSemialgebraic` relation `R ⊆ ℝ^D × ℝ^τ`, there exist uniform `(s, Δ)` such
   that every `y`-slice `{x ∈ ℝ^D | Sum.elim x y ∈ R}` has `HasBoundedDescriptionComplexity s Δ`.
2. A general `d`-dimensional simplex and `K`-simplex polyhedron encoding in `ℝ^{d(d+1)}` via
   Tarski–Seidenberg quantifier elimination (`TauCeti.HasSemialgebraicProjections ℝ`).
3. **Corollary 2.5 (general `d`)** (`cor:3hop:simplices`, `main.tex:460-467`): 3-hop spanners of
   size `O(n ^ (3/2 - 1 / O(d^2)))` for intersection graphs of `n` simplices or constant-complexity
   polyhedra in `ℝ^d`.

## Main definitions

* `geomPolyhedron`: a polyhedron decomposed into `K` geometric `d`-simplices in `ℝ^d`.

## Main results

* `exists_hasBoundedDescriptionComplexity_slices`: uniform `(s, Δ)` slice complexity from
  `TauCeti.IsSemialgebraic`.
* `exists_polyhedron_semialg_encoding`: semi-algebraic encoding of `K`-simplex polyhedron
  intersection in `ℝ^{d(d+1)}`.
* `cor_3hop_polyhedra_sharp`, `cor_3hop_polyhedra`, `cor_3hop_simplices`: general-dimension
  **Corollary 2.5** (`cor:3hop:simplices`, `main.tex:460-467`).
-/

namespace Papers.arxiv_2504_05861

public section

open SimpleGraph

/-! ### 1. Geometric Polyhedra and Convex-Hull Coordinate Characterization -/

/-- A geometric polyhedron in `ℝ^d` decomposed into `K` geometric `d`-simplices
(`main.tex:465`). -/
@[expose] def geomPolyhedron {d K : ℕ}
    (simplices : Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ k : Fin K, geomSimplex (simplices k)

lemma geomPolyhedron_eq_iUnion {d K : ℕ}
    (simplices : Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    geomPolyhedron simplices = ⋃ k : Fin K, geomSimplex (simplices k) := rfl

lemma mem_geomPolyhedron_iff {d K : ℕ}
    (simplices : Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ geomPolyhedron simplices ↔ ∃ k : Fin K, x ∈ geomSimplex (simplices k) :=
  Set.mem_iUnion

lemma geomPolyhedron_inter_nonempty_iff {d K : ℕ}
    (U V : Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (geomPolyhedron U ∩ geomPolyhedron V).Nonempty ↔
      ∃ a b : Fin K, (geomSimplex (U a) ∩ geomSimplex (V b)).Nonempty := by
  simp only [geomPolyhedron, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a, b, x, ha, hb⟩
  · rintro ⟨a, b, x, ha, hb⟩
    exact ⟨x, ⟨a, ha⟩, ⟨b, hb⟩⟩

/-- Coordinatewise convex-combination characterization of membership in the convex hull of a
finite family of points `v : Fin m → EuclideanSpace ℝ (Fin d)`. -/
lemma mem_convexHull_range_fin_iff {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ c : Fin d, ∑ i, w i * v i c = x c := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, w, hw_nn, hw_sum, haff⟩
    let w' : Fin m → ℝ := fun i ↦ if i ∈ s then w i else 0
    refine ⟨w', fun i ↦ ?_, ?_, fun c ↦ ?_⟩
    · dsimp only [w']
      split_ifs with hi
      · exact hw_nn i hi
      · exact le_rfl
    · calc ∑ i : Fin m, w' i = ∑ i ∈ s, w i := by simp [w']
        _ = 1 := hw_sum
    · have hlin : ∑ i ∈ s, w i • v i = x := by
        rw [← Finset.affineCombination_eq_linear_combination s v w hw_sum]
        exact haff
      have hcoord := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y c) hlin
      have hsum_eq : ∑ i : Fin m, w' i * v i c = ∑ i ∈ s, w i * v i c := by
        calc ∑ i : Fin m, w' i * v i c
            = ∑ i : Fin m, (if i ∈ s then w i * v i c else 0) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [w']; split_ifs <;> ring
          _ = ∑ i ∈ s, w i * v i c := by simp
      rw [hsum_eq, ← hcoord]
      simp [Finset.sum_apply, smul_eq_mul]
  · rintro ⟨w, hw_nn, hw_sum, hcoord⟩
    refine ⟨Finset.univ, w, fun i _ ↦ hw_nn i, hw_sum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ v w hw_sum]
    ext c
    simpa [Finset.sum_apply, smul_eq_mul] using hcoord c

lemma mem_geomSimplex_iff {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ geomSimplex v ↔
      ∃ w : Fin (d + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ c : Fin d, ∑ i, w i * v i c = x c :=
  mem_convexHull_range_fin_iff v x

/-! ### 2. Uniform Description Complexity for Slices of Semi-Algebraic Relations -/

private lemma totalDegree_pow_le_mul {σ : Type*} (p : MvPolynomial σ ℝ) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private lemma totalDegree_finset_prod_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)

private lemma totalDegree_eval₂_C_le {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (hg : ∀ v, (g v).totalDegree ≤ 1) (q : MvPolynomial σ ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C g q).totalDegree ≤ q.totalDegree := by
  rw [MvPolynomial.eval₂_eq]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  calc (MvPolynomial.C (q.coeff d) * d.prod fun v k ↦ g v ^ k).totalDegree
      ≤ (MvPolynomial.C (q.coeff d)).totalDegree +
          (d.prod fun v k ↦ g v ^ k).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (∏ v ∈ d.support, g v ^ d v).totalDegree := by
        rw [MvPolynomial.totalDegree_C, zero_add]; rfl
    _ ≤ ∑ v ∈ d.support, (g v ^ d v).totalDegree := totalDegree_finset_prod_le _ _
    _ ≤ ∑ v ∈ d.support, d v * (g v).totalDegree :=
        Finset.sum_le_sum fun v _ ↦ totalDegree_pow_le_mul _ _
    _ ≤ ∑ v ∈ d.support, d v * 1 :=
        Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left _ (hg v)
    _ = d.sum (fun _ k ↦ k) := by simp [Finsupp.sum]
    _ ≤ q.totalDegree := MvPolynomial.le_totalDegree hd

/-- Uniform description-complexity slice theorem: for any `TauCeti.IsSemialgebraic` relation
`R ⊆ ℝ^(Fin D ⊕ τ)`, there exist constants `(s, Δ)` depending ONLY on `R` such that for every
parameter vector `y : τ → ℝ`, the slice `{x : Fin D → ℝ | Sum.elim x y ∈ R}` has
`HasBoundedDescriptionComplexity s Δ`. -/
lemma exists_hasBoundedDescriptionComplexity_slices {D : ℕ} {τ : Type*}
    {R : Set (Fin D ⊕ τ → ℝ)} (hR : TauCeti.IsSemialgebraic R) :
    ∃ s Δ : ℕ, ∀ y : τ → ℝ,
      HasBoundedDescriptionComplexity s Δ {x : Fin D → ℝ | Sum.elim x y ∈ R} := by
  obtain ⟨s, P, Ψ, hR_eq⟩ := hR.exists_eq_setOf_sign_eval
  let Δ : ℕ := Finset.univ.sup fun j : Fin s ↦ (P j).totalDegree
  refine ⟨s, Δ, fun y ↦ ?_⟩
  let g : Fin D ⊕ τ → MvPolynomial (Fin D) ℝ :=
    Sum.elim MvPolynomial.X (fun e ↦ MvPolynomial.C (y e))
  have hg : ∀ v, (g v).totalDegree ≤ 1 := by
    rintro (i | e)
    · simp [g, MvPolynomial.totalDegree_X]
    · simp [g]
  let p : Fin s → MvPolynomial (Fin D) ℝ := fun j ↦ MvPolynomial.eval₂ MvPolynomial.C g (P j)
  refine ⟨p, Ψ, fun j ↦ (totalDegree_eval₂_C_le g hg (P j)).trans
    (Finset.le_sup (f := fun j : Fin s ↦ (P j).totalDegree) (Finset.mem_univ j)), ?_⟩
  ext x
  have heval : ∀ j : Fin s,
      MvPolynomial.eval x (p j) = MvPolynomial.eval (Sum.elim x y) (P j) := by
    intro j
    change MvPolynomial.eval₂Hom (RingHom.id ℝ) x (MvPolynomial.eval₂ MvPolynomial.C g (P j)) = _
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (MvPolynomial.eval₂Hom (RingHom.id ℝ) x).comp MvPolynomial.C = RingHom.id ℝ := by
      ext r; simp
    have hfun : (fun v ↦ MvPolynomial.eval₂Hom (RingHom.id ℝ) x (g v)) = Sum.elim x y := by
      funext v; rcases v with i | e <;> simp [g]
    rw [hcomp, hfun]
    rfl
  simp only [Set.mem_ofPred_eq, hR_eq, heval]

/-! ### 3. General `d`-Simplex & `K`-Simplex Polyhedron Encoding in `ℝ^{d(d+1)}` -/

/-- Encode a `d`-simplex `v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` as a point in
`ℝ^{d * (d + 1)}`. -/
@[expose] def simplexToVec {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (d * (d + 1)) → ℝ :=
  fun k ↦ v (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1

/-- Universal semi-algebraic intersection relation for pairs of `d`-simplices. -/
private def simplexInterRel (d : ℕ) :
    Set (Fin (d * (d + 1)) ⊕ (Fin (d + 1) × Fin d) → ℝ) :=
  {z | ∃ w : Fin (d + 1) ⊕ Fin (d + 1) → ℝ,
    (∀ i : Fin (d + 1), 0 ≤ w (Sum.inl i)) ∧
    (∀ j : Fin (d + 1), 0 ≤ w (Sum.inr j)) ∧
    (∑ i : Fin (d + 1), w (Sum.inl i) = 1) ∧
    (∑ j : Fin (d + 1), w (Sum.inr j) = 1) ∧
    ∀ c : Fin d,
      ∑ i : Fin (d + 1), w (Sum.inl i) * z (Sum.inl (finProdFinEquiv (c, i))) =
        ∑ j : Fin (d + 1), w (Sum.inr j) * z (Sum.inr (j, c))}

private lemma isSemialgebraic_simplexInterRel (d : ℕ) :
    TauCeti.IsSemialgebraic (simplexInterRel d) := by
  let σ := (Fin (d * (d + 1)) ⊕ (Fin (d + 1) × Fin d)) ⊕ (Fin (d + 1) ⊕ Fin (d + 1))
  let S_nnL : Set (σ → ℝ) :=
    ⋂ i : Fin (d + 1), {q | 0 ≤ MvPolynomial.eval q (MvPolynomial.X (Sum.inr (Sum.inl i)))}
  let S_nnR : Set (σ → ℝ) :=
    ⋂ j : Fin (d + 1), {q | 0 ≤ MvPolynomial.eval q (MvPolynomial.X (Sum.inr (Sum.inr j)))}
  let S_sumL : Set (σ → ℝ) :=
    {q | MvPolynomial.eval q (∑ i : Fin (d + 1), MvPolynomial.X (Sum.inr (Sum.inl i))) =
      MvPolynomial.eval q (1 : MvPolynomial σ ℝ)}
  let S_sumR : Set (σ → ℝ) :=
    {q | MvPolynomial.eval q (∑ j : Fin (d + 1), MvPolynomial.X (Sum.inr (Sum.inr j))) =
      MvPolynomial.eval q (1 : MvPolynomial σ ℝ)}
  let S_eq : Set (σ → ℝ) :=
    ⋂ c : Fin d,
      {q | MvPolynomial.eval q
          (∑ i : Fin (d + 1),
            MvPolynomial.X (Sum.inr (Sum.inl i)) *
              MvPolynomial.X (Sum.inl (Sum.inl (finProdFinEquiv (c, i))))) =
        MvPolynomial.eval q
          (∑ j : Fin (d + 1),
            MvPolynomial.X (Sum.inr (Sum.inr j)) *
              MvPolynomial.X (Sum.inl (Sum.inr (j, c))))}
  have hS : TauCeti.IsSemialgebraic (S_nnL ∩ S_nnR ∩ S_sumL ∩ S_sumR ∩ S_eq) :=
    ((((TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _)).inter
      (TauCeti.isSemialgebraic_eval_eq _ _)).inter
      (TauCeti.isSemialgebraic_eval_eq _ _)).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq _ _)
  have hproj := hS.setOf_exists_sumElim
  convert hproj using 1
  ext z
  simp only [simplexInterRel, S_nnL, S_nnR, S_sumL, S_sumR, S_eq, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_iInter, map_sum, map_mul, map_one, MvPolynomial.eval_X]
  tauto

private lemma simplexToVec_mem_simplexInterRel_iff {d : ℕ}
    (u v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Sum.elim (simplexToVec u) (fun p : Fin (d + 1) × Fin d ↦ v p.1 p.2) ∈ simplexInterRel d ↔
      (geomSimplex u ∩ geomSimplex v).Nonempty := by
  constructor
  · rintro ⟨w, hnnL, hnnR, hsumL, hsumR, hcoord⟩
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun c ↦ ∑ i : Fin (d + 1), w (Sum.inl i) * u i c
    refine ⟨x, ?_, ?_⟩
    · rw [mem_geomSimplex_iff]
      exact ⟨fun i ↦ w (Sum.inl i), hnnL, hsumL, fun c ↦ rfl⟩
    · rw [mem_geomSimplex_iff]
      refine ⟨fun j ↦ w (Sum.inr j), hnnR, hsumR, fun c ↦ ?_⟩
      have hc := hcoord c
      simp only [Sum.elim_inl, Sum.elim_inr, simplexToVec, Equiv.symm_apply_apply] at hc
      exact hc.symm
  · rintro ⟨x, hxu, hxv⟩
    rw [mem_geomSimplex_iff] at hxu hxv
    obtain ⟨wL, hnnL, hsumL, hcoL⟩ := hxu
    obtain ⟨wR, hnnR, hsumR, hcoR⟩ := hxv
    refine ⟨Sum.elim wL wR, hnnL, hnnR, hsumL, hsumR, fun c ↦ ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr, simplexToVec, Equiv.symm_apply_apply]
    exact (hcoL c).trans (hcoR c).symm

/-- General `d`-dimensional semi-algebraic encoding of `K`-simplex polyhedron intersection in
`ℝ^{d * (d + 1)}` (with `K^2` predicates, constant `(s, Δ)` depending only on `d`). -/
theorem exists_polyhedron_semialg_encoding (d K : ℕ) :
    ∃ (s Δ : ℕ)
      (P : Fin (K * K) → (Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) →
        (Fin (d * (d + 1)) → ℝ))
      (S : Fin (K * K) → (Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) →
        Set (Fin (d * (d + 1)) → ℝ))
      (Φ : (Fin (K * K) → Bool) → Bool),
      (∀ t V, HasBoundedDescriptionComplexity s Δ (S t V)) ∧
      ∀ U V,
        (geomPolyhedron U ∩ geomPolyhedron V).Nonempty ↔
          Φ (fun t ↦ @decide (P t U ∈ S t V) (Classical.propDecidable _)) = true := by
  classical
  obtain ⟨s, Δ, hslice⟩ :=
    exists_hasBoundedDescriptionComplexity_slices (isSemialgebraic_simplexInterRel d)
  let P : Fin (K * K) → (Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) →
      (Fin (d * (d + 1)) → ℝ) :=
    fun t U ↦ simplexToVec (U (finProdFinEquiv.symm t).1)
  let S : Fin (K * K) → (Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) →
      Set (Fin (d * (d + 1)) → ℝ) :=
    fun t V ↦
      {x : Fin (d * (d + 1)) → ℝ |
        Sum.elim x (fun p : Fin (d + 1) × Fin d ↦ V (finProdFinEquiv.symm t).2 p.1 p.2) ∈
          simplexInterRel d}
  let Φ : (Fin (K * K) → Bool) → Bool := fun vec ↦ decide (∃ t : Fin (K * K), vec t = true)
  refine ⟨s, Δ, P, S, Φ, fun t V ↦ hslice _, fun U V ↦ ?_⟩
  rw [geomPolyhedron_inter_nonempty_iff]
  simp only [Φ, decide_eq_true_eq]
  change (∃ a b : Fin K, (geomSimplex (U a) ∩ geomSimplex (V b)).Nonempty) ↔
    ∃ t : Fin (K * K),
      Sum.elim (simplexToVec (U (finProdFinEquiv.symm t).1))
        (fun p : Fin (d + 1) × Fin d ↦ V (finProdFinEquiv.symm t).2 p.1 p.2) ∈ simplexInterRel d
  simp_rw [simplexToVec_mem_simplexInterRel_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨finProdFinEquiv (a, b), ?_⟩
    simpa only [Equiv.symm_apply_apply] using hab
  · rintro ⟨t, ht⟩
    exact ⟨(finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2, ht⟩

/-! ### 4. Corollary 2.5 (General Dimension `d`, `main.tex:460-467`) -/

/-- Sharp general-dimension **Corollary 2.5** (`cor:3hop:simplices`, `main.tex:460-467`) for
`K`-simplex polyhedra in `ℝ^d` (`d ≥ 1`): for every `ε > 0`, the intersection graph of any `n`
`K`-simplex polyhedra admits a 3-hop spanner with
`O_{d,K,ε}(n ^ ((3 * (d * (d + 1)) - 2) / (2 * (d * (d + 1)) - 1) + ε))` edges. -/
theorem cor_3hop_polyhedra_sharp (d K : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (U : Fin n → Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)),
        ∃ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph fun i ↦ geomPolyhedron (U i)) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤
            C * (n : ℝ) ^
              ((3 * ((d * (d + 1) : ℕ) : ℝ) - 2) / (2 * ((d * (d + 1) : ℕ) : ℝ) - 1) + ε) := by
  classical
  have hD : 1 ≤ d * (d + 1) := by nlinarith
  obtain ⟨s, Δ, P, S, Φ, hS, henc⟩ := exists_polyhedron_semialg_encoding d K
  obtain ⟨C, hC, h3hop⟩ := thm_3hop (d * (d + 1)) s Δ (K * K) hD hε
  refine ⟨C, hC, fun n U ↦ ?_⟩
  obtain ⟨Hbip, hBspan, hBcard⟩ := h3hop n (fun t i ↦ P t (U i)) (fun t j ↦ S t (U j)) Φ
    (fun t j ↦ hS t (U j))
  obtain ⟨H, hHspan, hHcard⟩ := exists_hopSpanner_of_bipartite_double
    (intersectionGraph fun i ↦ geomPolyhedron (U i))
    (fun u v huv ↦ by
      rw [intersectionGraph_adj, and_iff_right huv, henc (U u) (U v)])
    hBspan
  exact ⟨H, hHspan, (Nat.cast_le.mpr hHcard).trans hBcard⟩

/-- Helper: every graph on `Fin n` in dimension `0` (where every `geomPolyhedron` is either empty
or `{0}`) has a 3-hop spanner with at most `n` edges. -/
private lemma cor_3hop_polyhedra_dim0 (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (U : Fin n → Fin K → Fin 1 → EuclideanSpace ℝ (Fin 0)),
        ∃ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph fun i ↦ geomPolyhedron (U i)) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / 4) := by
  classical
  refine ⟨1, by norm_num, fun n U ↦ ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨⊥, ?_, by simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]; positivity⟩
    rw [isHopSpanner_iff_walk]
    refine ⟨bot_le, fun u v huv ↦ ?_⟩
    rcases huv.2 with ⟨x, hx, _⟩
    simp [geomPolyhedron] at hx
  · -- Every `geomPolyhedron (U i)` is `{0}`, so `intersectionGraph` is `⊤` on `Fin n`!
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨⊥, ?_, by simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]; positivity⟩
      rw [isHopSpanner_iff_walk]
      exact ⟨bot_le, fun u _ _ ↦ Fin.elim0 u⟩
    · let u₀ : Fin n := ⟨0, hn⟩
      let G := intersectionGraph fun i ↦ geomPolyhedron (U i)
      let H : SimpleGraph (Fin n) :=
        { Adj := fun a b ↦ a ≠ b ∧ (a = u₀ ∨ b = u₀)
          symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
      have h0mem : ∀ i : Fin n, (0 : EuclideanSpace ℝ (Fin 0)) ∈ geomPolyhedron (U i) := by
        intro i
        refine Set.mem_iUnion.mpr ⟨⟨0, hK⟩, ?_⟩
        rw [mem_geomSimplex_iff]
        exact ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun c ↦ Fin.elim0 c⟩
      refine ⟨H, ?_, ?_⟩
      · rw [isHopSpanner_iff_walk]
        refine ⟨fun a b ⟨hne, _⟩ ↦ ⟨hne, ⟨0, h0mem a, h0mem b⟩⟩, fun a b ⟨hne, _⟩ ↦ ?_⟩
        by_cases ha : a = u₀
        · exact ⟨Walk.cons ⟨hne, Or.inl ha⟩ .nil, by simp⟩
        · by_cases hb : b = u₀
          · exact ⟨Walk.cons ⟨hne, Or.inr hb⟩ .nil, by simp⟩
          · exact ⟨Walk.cons ⟨ha, Or.inr rfl⟩ (Walk.cons ⟨Ne.symm hb, Or.inl rfl⟩ .nil), by simp⟩
      · have hsub : H.edgeSet ⊆
            ((Finset.univ : Finset (Fin n)).image (fun v ↦ s(u₀, v)) : Finset (Sym2 (Fin n))) := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
              true_and] at he ⊢
            rcases he.2 with rfl | rfl
            · exact ⟨b, rfl⟩
            · exact ⟨a, Sym2.eq_swap⟩
        have hcard : H.edgeSet.ncard ≤ n := by
          calc H.edgeSet.ncard
              ≤ (((Finset.univ : Finset (Fin n)).image (fun v ↦ s(u₀, v)) :
                  Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))).ncard :=
                Set.ncard_le_ncard hsub (Finset.finite_toSet _)
            _ = ((Finset.univ : Finset (Fin n)).image (fun v ↦ s(u₀, v))).card :=
                Set.ncard_coe_finset _
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
            _ = n := by simp
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        calc (H.edgeSet.ncard : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hcard
          _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / 4) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = 1 * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / 4) := (one_mul _).symm

/-- **Corollary 2.5 (general `d`, polyhedra)** (`cor:3hop:simplices`, `main.tex:460-467`):
for any constant dimension `d` and complexity `K`, the intersection graph of any `n` `K`-simplex
polyhedra in `ℝ^d` admits a 3-hop spanner with
`O(n ^ (3 / 2 - 1 / (8 * d^2 + 8 * d + 4)))` (`= O(n ^ (3/2 - 1 / O(d^2)))`) edges. -/
theorem cor_3hop_polyhedra (d K : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (U : Fin n → Fin K → Fin (d + 1) → EuclideanSpace ℝ (Fin d)),
        ∃ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph fun i ↦ geomPolyhedron (U i)) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤
            C * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (8 * (d : ℝ) ^ 2 + 8 * (d : ℝ) + 4)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using cor_3hop_polyhedra_dim0 K
  · let D : ℕ := d * (d + 1)
    have hD_pos : (0 : ℝ) < 2 * (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 2 ≤ d * (d + 1) by nlinarith)
      linarith
    have hden_pos : (0 : ℝ) < 8 * (d : ℝ) ^ 2 + 8 * (d : ℝ) + 4 := by positivity
    let ε : ℝ := 1 / (2 * (2 * (D : ℝ) - 1)) - 1 / (8 * (d : ℝ) ^ 2 + 8 * (d : ℝ) + 4)
    have hε : 0 < ε := by
      dsimp only [ε]
      rw [sub_pos, one_div_lt_one_div hden_pos (by positivity)]
      have hDR : (D : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by dsimp only [D]; push_cast; ring
      rw [hDR]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hexp :
        (3 * (D : ℝ) - 2) / (2 * (D : ℝ) - 1) + ε =
          (3 : ℝ) / 2 - 1 / (8 * (d : ℝ) ^ 2 + 8 * (d : ℝ) + 4) := by
      have h32 : (3 * (D : ℝ) - 2) / (2 * (D : ℝ) - 1) + 1 / (2 * (2 * (D : ℝ) - 1)) = 3 / 2 := by
        have h1 : (3 * (D : ℝ) - 2) / (2 * (D : ℝ) - 1) =
            (2 * (3 * (D : ℝ) - 2)) / (2 * (2 * (D : ℝ) - 1)) :=
          (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
        rw [h1, ← add_div, div_eq_div_iff (by positivity) (by norm_num)]
        ring
      dsimp only [ε]
      linarith
    obtain ⟨C, hC, hthm⟩ := cor_3hop_polyhedra_sharp d K hd hε
    refine ⟨C, hC, fun n U ↦ ?_⟩
    obtain ⟨H, hHspan, hHcard⟩ := hthm n U
    exact ⟨H, hHspan, by rwa [hexp] at hHcard⟩

/-- **Corollary 2.5 (general `d`, simplices)** (`cor:3hop:simplices`, `main.tex:460-467`):
for any constant dimension `d`, the intersection graph of any `n` `d`-simplices in `ℝ^d` admits
a 3-hop spanner with `O(n ^ (3 / 2 - 1 / (8 * d^2 + 8 * d + 4)))` edges. -/
theorem cor_3hop_simplices (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (S : Fin n → Fin (d + 1) → EuclideanSpace ℝ (Fin d)),
        ∃ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph fun i ↦ geomSimplex (S i)) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤
            C * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (8 * (d : ℝ) ^ 2 + 8 * (d : ℝ) + 4)) := by
  obtain ⟨C, hC, hpoly⟩ := cor_3hop_polyhedra d 1
  refine ⟨C, hC, fun n S ↦ ?_⟩
  have hEq : (fun i : Fin n ↦ geomPolyhedron (fun (_ : Fin 1) ↦ S i)) =
      (fun i : Fin n ↦ geomSimplex (S i)) := by
    funext i; ext x; simp [geomPolyhedron]
  obtain ⟨H, hHspan, hHcard⟩ := hpoly n (fun i _ ↦ S i)
  rw [hEq] at hHspan
  exact ⟨H, hHspan, hHcard⟩

end

end Papers.arxiv_2504_05861
