module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2508_21509.GraphDefs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.LocallyConstant.Basic
import Papers.arxiv_2508_21509.Perturbation

/-!
# Spectral Symmetries and Diagonal Similarities for Tree Sign Patterns

This module develops diagonal similarity arguments on tree sign patterns and proves the core
tree-pattern spectral, inertia, rank, and consistency theorems of `arXiv:2508.21509`:

* Bipartite sign-flip similarity on zero-diagonal tree patterns
  (`IsTreePattern.count_neg_complexEigs`, Corollary `c1`).
* Connectedness/perturbation sufficiency for unique inertia when no zero-real-part eigenvalue is
  repeated (`requiresUniqueInertia_of_tree_not_allowsRepeatedZeroReEig`, Theorem `l3.3ne`).
* Real symmetric diagonal similarity on symmetric tree patterns (loops permitted) and the
  Hall–Li–Wang [2001] characterization of unique inertia and rank
  (`symmetricTree_requiresUniqueInertia_iff`, Theorem 4.5 of [2001]).
* Complex diagonal similarity between a zero-diagonal tree sign pattern `P` and its edge-negated
  pattern `P_-` (`IsNegEdgePattern.complexEigs_eq_map_I`,
  `IsNegEdgePattern.count_I_mul_complexEigs`, Lemma `3.1`).
* Duality between unique inertia of `P` and consistency of `P_-`
  (`requiresUniqueInertia_iff_isConsistent_negEdge`, Theorem `th2.3`, and
  `requiresUniqueInertia_negEdge_iff_isConsistent`, Corollary `c2.2`).

## Source correspondence

Corresponds to Corollary `c1` (L323–325), Theorem `l3.3ne` (L335–346), cited Theorem 4.5 of
Hall–Li–Wang [2001] (L405–406), Lemma `3.1` (L597–609), Theorem `th2.3` (L630–637), and
Corollary `c2.2` (L645–647) of `arXiv:2508.21509`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix Polynomial Filter Topology

/-! ### 1. Complex Matrix Scaling, Diagonal Similarity, and Tree Path Products -/

section TreeSimilarityHelpers

variable {ι : Type*}

private lemma roots_charpoly_smul_complex [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    (c • M).charpoly.roots = M.charpoly.roots.map (c * ·) := by
  set p : ℂ[X] := M.charpoly
  have hpm : p.Monic := Matrix.charpoly_monic M
  have hp_split : p = (p.roots.map fun z ↦ X - C z).prod := by
    simpa [hpm.leadingCoeff] using Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits p)
  have hcard : p.roots.card = Fintype.card ι := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p),
      Matrix.charpoly_natDegree_eq_dim]
  let φ : ℂ[X] →+* ℂ[X] := Polynomial.eval₂RingHom C (C c⁻¹ * X)
  have hφ_X : φ X = C c⁻¹ * X := Polynomial.eval₂_X _ _
  have hφ_C : ∀ a : ℂ, φ (C a) = C a := fun a ↦ Polynomial.eval₂_C _ _
  have hcharmat : (c • M).charmatrix = C c • φ.mapMatrix M.charmatrix := by
    ext i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sub]
    split_ifs with hij
    · rw [hφ_X, hφ_C, mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul,
        map_mul]
    · rw [map_zero, hφ_C, mul_sub, mul_zero, map_mul]
  have hchar : (c • M).charpoly = C c ^ Fintype.card ι * φ p := by
    rw [Matrix.charpoly, hcharmat, Matrix.det_smul, ← RingHom.map_det φ M.charmatrix]
    rfl
  have hpoly_eq : (c • M).charpoly = ((p.roots.map (c * ·)).map fun w ↦ X - C w).prod := by
    have hsplit_map : φ p = (p.roots.map fun z ↦ φ (X - C z)).prod := by
      conv_lhs => rw [hp_split]
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    rw [hchar, hsplit_map, ← hcard, ← Multiset.prod_replicate,
      ← Multiset.map_const' p.roots (C c), ← Multiset.prod_map_mul, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    simp only [Function.comp_def, map_sub, hφ_X, hφ_C, mul_sub, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hc, map_one, one_mul]
  rw [hpoly_eq, Polynomial.roots_multiset_prod_X_sub_C]

private lemma charpoly_conj_diagonal {R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (d : ι → R) (d' : ι → R) (hd : ∀ i, d' i * d i = 1) (A : Matrix ι ι R) :
    (Matrix.diagonal d * A * Matrix.diagonal d').charpoly = A.charpoly := by
  have hmul : Matrix.diagonal d' * Matrix.diagonal d = (1 : Matrix ι ι R) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hd]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hmul, Matrix.one_mul]

private lemma signType_coe_mul' (a b : SignType) :
    ((a * b : SignType) : ℝ) = (a : ℝ) * (b : ℝ) := by
  rcases SignType.trichotomy a with rfl | rfl | rfl <;>
    rcases SignType.trichotomy b with rfl | rfl | rfl <;> simp

private lemma signType_coe_neg' (a : SignType) : ((-a : SignType) : ℝ) = -(a : ℝ) := by
  rcases SignType.trichotomy a with rfl | rfl | rfl <;> simp

private def walkProd {K : Type*} [Monoid K] {G : SimpleGraph ι} (w : ι → ι → K) :
    ∀ {u v : ι}, G.Walk u v → K
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => w u v * walkProd w p

private lemma walkProd_concat {K : Type*} [Monoid K] {G : SimpleGraph ι} (w : ι → ι → K)
    {u v z : ι} (p : G.Walk u v) (h : G.Adj v z) :
    walkProd w (p.concat h) = walkProd w p * w v z := by
  induction p with
  | nil => simp [walkProd, SimpleGraph.Walk.concat]
  | cons hadj p ih => simp [walkProd, ih, mul_assoc]

private lemma walkProd_ne_zero {K : Type*} [GroupWithZero K] {G : SimpleGraph ι}
    {w : ι → ι → K} (hw : ∀ x y, G.Adj x y → w x y ≠ 0) {u v : ι} (p : G.Walk u v) :
    walkProd w p ≠ 0 := by
  induction p with
  | nil => exact one_ne_zero
  | cons hadj p ih => exact mul_ne_zero (hw _ _ hadj) ih

private lemma walkProd_pos {G : SimpleGraph ι} {w : ι → ι → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) {u v : ι} (p : G.Walk u v) :
    0 < walkProd w p := by
  induction p with
  | nil => exact zero_lt_one
  | cons hadj p ih => exact mul_pos (hw _ _ hadj) ih

private noncomputable def treePath [DecidableEq ι] {G : SimpleGraph ι} (hT : G.IsTree) (r v : ι) :
    G.Walk r v :=
  (hT.connected r v).some.toPath.1

private lemma treePath_isPath [DecidableEq ι] {G : SimpleGraph ι} (hT : G.IsTree) (r v : ι) :
    (treePath hT r v).IsPath :=
  (hT.connected r v).some.toPath.2

private noncomputable def treeWeight [DecidableEq ι] {K : Type*} [Monoid K] {G : SimpleGraph ι}
    (hT : G.IsTree) (r : ι) (w : ι → ι → K) (v : ι) : K :=
  walkProd w (treePath hT r v)

private lemma treeWeight_adj [DecidableEq ι] {K : Type*} [Monoid K] {G : SimpleGraph ι}
    (hT : G.IsTree) (r : ι) (w : ι → ι → K) {u v : ι} (hadj : G.Adj u v) :
    treeWeight hT r w v = treeWeight hT r w u * w u v ∨
      treeWeight hT r w u = treeWeight hT r w v * w v u := by
  have hp := treePath_isPath hT r u
  have hq := treePath_isPath hT r v
  by_cases hu : u ∈ (treePath hT r v).support
  · left
    have heq := hT.isAcyclic.path_concat hp hq hadj hu
    simp only [treeWeight, heq, walkProd_concat]
  · right
    have hv := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hadj hu
    have heq := hT.isAcyclic.path_concat hq hp hadj.symm hv
    simp only [treeWeight, heq, walkProd_concat]

end TreeSimilarityHelpers

/-! ### 2. Bipartite Spectral Symmetry and Theorem `l3.3ne` -/

section TreeSpectralSymmetry

variable {ι : Type*}

/-- **Corollary `c1`**: For any zero-diagonal tree sign pattern `P` and any `B ∈ Q(P)`, the
complex eigenvalues of `B` are symmetric under `z ↦ -z` (preserving algebraic multiplicity). -/
theorem IsTreePattern.count_neg_complexEigs [Fintype ι] {P : Matrix ι ι SignType}
    (ht : IsTreePattern P) (hzd : HasZeroDiag P) {B : Matrix ι ι ℝ}
    (hB : B ∈ qualitativeClass P) (z : ℂ) :
    (complexEigs B).count (-z) = (complexEigs B).count z := by
  classical
  rcases isTreePattern_iff.1 ht with ⟨hcs, hT⟩
  let col : (underlyingGraph P).Coloring (Fin 2) := hT.coloringTwo
  let s : ι → ℝ := fun v ↦ if col v = 0 then 1 else -1
  have hs_sq : ∀ v, s v * s v = 1 := fun v ↦ by
    dsimp only [s]; split_ifs <;> norm_num
  have hconj : Matrix.diagonal s * B * Matrix.diagonal s = -B := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.neg_apply]
    by_cases hadj : (underlyingGraph P).Adj u v
    · have hne : col u ≠ col v := col.valid hadj
      have hprod : s u * s v = -1 := by
        dsimp only [s]
        have hu := (col u).isLt
        have hv := (col v).isLt
        have hval : (col u : ℕ) ≠ (col v : ℕ) := fun h ↦ hne (Fin.ext h)
        by_cases h0 : col u = 0
        · have hv1 : col v ≠ 0 := fun h ↦ hne (h0.trans h.symm)
          simp [h0, hv1]
        · have hv0 : col v = 0 := Fin.ext (by omega)
          simp [h0, hv0]
      calc s u * B u v * s v = (s u * s v) * B u v := by ring
        _ = -B u v := by rw [hprod]; ring
    · have hB0 : B u v = 0 := by
        rw [eq_zero_iff_of_mem_qualitativeClass hB]
        by_cases huv : u = v
        · subst huv; exact hasZeroDiag_iff.1 hzd u
        · by_contra hPne
          exact hadj ((hcs.underlyingGraph_adj_iff u v).2 ⟨huv, hPne⟩)
      simp [hB0]
  have hchar_neg : (-B).charpoly = B.charpoly := by
    rw [← hconj]
    exact charpoly_conj_diagonal s s hs_sq B
  have heigs_neg : complexEigs B = (complexEigs B).map (-·) := by
    have hneg_map : (-B).map (algebraMap ℝ ℂ) = (-1 : ℂ) • (B.map (algebraMap ℝ ℂ)) := by
      ext i j; simp
    have hroots := roots_charpoly_smul_complex (B.map (algebraMap ℝ ℂ)) (c := (-1 : ℂ))
      (by norm_num)
    rw [← hneg_map, Matrix.charpoly_map, hchar_neg, Matrix.charpoly_map] at hroots
    rw [complexEigs_def]
    conv_lhs => rw [hroots]
    exact Multiset.map_congr rfl fun w _ ↦ by ring
  conv_lhs => rw [heigs_neg]
  exact Multiset.count_map_eq_count' (fun w : ℂ ↦ -w) (complexEigs B) neg_injective z

/-- **Theorem `l3.3ne`**: If a zero-diagonal tree sign pattern `P` does not allow repeated
eigenvalues with zero real part, then `P` requires a unique inertia. -/
theorem requiresUniqueInertia_of_tree_not_allowsRepeatedZeroReEig [Fintype ι]
    {P : Matrix ι ι SignType} (ht : IsTreePattern P) (hzd : HasZeroDiag P)
    (h : ¬ AllowsRepeatedZeroReEig P) : RequiresUniqueInertia P := by
  rw [allowsRepeatedZeroReEig_iff] at h
  push Not at h
  rw [requiresUniqueInertia_iff]
  intro B₁ hB₁ B₂ hB₂
  let M : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • B₁ + t • B₂
  have hM_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, M t ∈ qualitativeClass P := fun t htI ↦
    convex_combination_mem_qualitativeClass hB₁ hB₂ htI.1 htI.2
  have hM_cont : ∀ t₀ i j, ContinuousAt (fun t ↦ M t i j) t₀ := fun t₀ i j ↦
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousAt
  have hloc : IsLocallyConstant (fun t : ↥(Set.Icc (0 : ℝ) 1) ↦ inertia (M t.1)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hev := eventually_inertia_eq_of_simple_zeroRe_and_neg_symm (M := M) (t₀ := t₀.1)
      (l := 𝓝[Set.Icc (0 : ℝ) 1] t₀.1) nhdsWithin_le_nhds (hM_cont t₀.1)
      (fun z hz ↦ by
        have hlt := h (M t₀.1) (hM_mem t₀.1 t₀.2) z hz
        omega)
      (eventually_nhdsWithin_of_forall fun t htI ↦
        ht.count_neg_complexEigs hzd (hM_mem t htI))
    rw [nhds_subtype_eq_comap]
    rw [Filter.eventually_comap]
    exact (eventually_nhdsWithin_iff.1 hev).mono fun t ht x hx ↦ hx ▸ ht (hx ▸ x.2)
  have : PreconnectedSpace ↥(Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
  have heq := hloc.apply_eq_of_preconnectedSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
    ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  simpa [M] using heq

end TreeSpectralSymmetry

/-! ### 3. Real Symmetric Diagonal Similarity and Hall–Li–Wang [2001] Theorem 4.5 -/

section SymmetricTree

variable {ι : Type*}

/-- Every matrix in the qualitative class of a symmetric tree sign pattern (loops allowed) is
diagonally similar via a positive diagonal matrix to a real symmetric matrix. -/
theorem symmetricTree_exists_pos_diag_similar_isHermitian [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} (hsym : IsSymmetricPattern P) (ht : (underlyingGraph P).IsTree)
    {B : Matrix ι ι ℝ} (hB : B ∈ qualitativeClass P) :
    ∃ d : ι → ℝ, (∀ v, 0 < d v) ∧
      (Matrix.diagonal (fun v ↦ (d v)⁻¹) * B * Matrix.diagonal d).IsHermitian := by
  have hcs : IsCombinatoriallySymmetric P := hsym.isCombinatoriallySymmetric
  let r : ι := ht.connected.nonempty.some
  let w : ι → ι → ℝ := fun x y ↦ Real.sqrt (B y x / B x y)
  have hdiv_pos : ∀ x y, (underlyingGraph P).Adj x y → 0 < B y x / B x y := by
    intro x y hadj
    have hPne : P x y ≠ 0 := (underlyingGraph_adj_iff P x y).1 hadj |>.2.1
    have hPeq : P y x = P x y := isSymmetricPattern_iff.1 hsym x y
    rcases SignType.trichotomy (P x y) with hneg | hzero | hpos
    · have h1 : B x y < 0 := (neg_iff_of_mem_qualitativeClass hB x y).2 hneg
      have h2 : B y x < 0 := (neg_iff_of_mem_qualitativeClass hB y x).2 (hPeq.trans hneg)
      exact div_pos_of_neg_of_neg h2 h1
    · exact absurd hzero hPne
    · have h1 : 0 < B x y := (pos_iff_of_mem_qualitativeClass hB x y).2 hpos
      have h2 : 0 < B y x := (pos_iff_of_mem_qualitativeClass hB y x).2 (hPeq.trans hpos)
      exact div_pos h2 h1
  let d : ι → ℝ := treeWeight ht r w
  have hd_pos : ∀ v, 0 < d v := fun v ↦
    walkProd_pos (fun x y hadj ↦ Real.sqrt_pos.2 (hdiv_pos x y hadj)) (treePath ht r v)
  refine ⟨d, hd_pos, ?_⟩
  change (Matrix.diagonal (fun v ↦ (d v)⁻¹) * B * Matrix.diagonal d)ᴴ =
    Matrix.diagonal (fun v ↦ (d v)⁻¹) * B * Matrix.diagonal d
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases hadj : (underlyingGraph P).Adj u v
  · have hadj' := (underlyingGraph_adj_iff P u v).1 hadj
    have hBuv : B u v ≠ 0 := (ne_zero_iff_of_mem_qualitativeClass hB u v).2 hadj'.2.1
    have hBvu : B v u ≠ 0 := (ne_zero_iff_of_mem_qualitativeClass hB v u).2 hadj'.2.2
    have hdu : d u ≠ 0 := (hd_pos u).ne'
    have hdv : d v ≠ 0 := (hd_pos v).ne'
    rcases treeWeight_adj ht r w hadj with hstep | hstep
    · have hsq : (Real.sqrt (B v u / B u v)) ^ 2 = B v u / B u v :=
        Real.sq_sqrt (hdiv_pos u v hadj).le
      have hsqrt_ne : Real.sqrt (B v u / B u v) ≠ 0 :=
        (Real.sqrt_pos.2 (hdiv_pos u v hadj)).ne'
      change (d v)⁻¹ * B v u * d u = (d u)⁻¹ * B u v * d v
      rw [show d v = d u * Real.sqrt (B v u / B u v) from hstep]
      field_simp [hdu, hBuv, hsqrt_ne]
      calc B v u = B u v * (B v u / B u v) := by field_simp [hBuv]
        _ = B u v * (Real.sqrt (B v u / B u v)) ^ 2 := by rw [hsq]
    · have hsq : (Real.sqrt (B u v / B v u)) ^ 2 = B u v / B v u :=
        Real.sq_sqrt (hdiv_pos v u hadj.symm).le
      have hsqrt_ne : Real.sqrt (B u v / B v u) ≠ 0 :=
        (Real.sqrt_pos.2 (hdiv_pos v u hadj.symm)).ne'
      change (d v)⁻¹ * B v u * d u = (d u)⁻¹ * B u v * d v
      rw [show d u = d v * Real.sqrt (B u v / B v u) from hstep]
      field_simp [hdv, hBvu, hsqrt_ne]
      calc B v u * (Real.sqrt (B u v / B v u)) ^ 2 = B v u * (B u v / B v u) := by rw [hsq]
        _ = B u v := by field_simp [hBvu]
  · by_cases huv : u = v
    · subst huv; rfl
    · have hPuv : P u v = 0 := by
        by_contra hne; exact hadj ((hcs.underlyingGraph_adj_iff u v).2 ⟨huv, hne⟩)
      have hPvu : P v u = 0 := (isSymmetricPattern_iff.1 hsym u v).trans hPuv
      have hBuv : B u v = 0 := (eq_zero_iff_of_mem_qualitativeClass hB u v).2 hPuv
      have hBvu : B v u = 0 := (eq_zero_iff_of_mem_qualitativeClass hB v u).2 hPvu
      simp [hBuv, hBvu]

/-- Every matrix `B` in the qualitative class of a symmetric tree sign pattern has only real
eigenvalues, so `eigZeroReCount B = eigZeroCount B` and `B.rank = Fintype.card ι - eigZeroCount B`.
-/
theorem symmetricTree_spectral_and_rank [Fintype ι] {P : Matrix ι ι SignType}
    (hsym : IsSymmetricPattern P) (ht : (underlyingGraph P).IsTree) {B : Matrix ι ι ℝ}
    (hB : B ∈ qualitativeClass P) :
    (∀ z ∈ complexEigs B, z.im = 0) ∧
      eigZeroReCount B = eigZeroCount B ∧
      B.rank = Fintype.card ι - eigZeroCount B := by
  classical
  obtain ⟨d, hd_pos, hS⟩ := symmetricTree_exists_pos_diag_similar_isHermitian hsym ht hB
  set S : Matrix ι ι ℝ := Matrix.diagonal (fun v ↦ (d v)⁻¹) * B * Matrix.diagonal d
  have hchar : S.charpoly = B.charpoly :=
    charpoly_conj_diagonal (fun v ↦ (d v)⁻¹) d (fun v ↦ mul_inv_cancel₀ (hd_pos v).ne') B
  have heigs : complexEigs B = Finset.univ.val.map fun i : ι ↦ (hS.eigenvalues i : ℂ) := by
    rw [complexEigs_def, ← hchar, hS.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap,
      RCLike.ofReal_real_eq_id, id_eq]
    have hprod_eq : (∏ i : ι, (X - C (hS.eigenvalues i : ℂ))) =
        ((Finset.univ.val.map fun i : ι ↦ (hS.eigenvalues i : ℂ)).map
          fun a : ℂ ↦ X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [hprod_eq, Polynomial.roots_multiset_prod_X_sub_C]
  have hall_real : ∀ z ∈ complexEigs B, z.im = 0 := by
    intro z hz
    rw [heigs, Multiset.mem_map] at hz
    obtain ⟨i, -, rfl⟩ := hz
    exact Complex.ofReal_im _
  have hzre_eq : eigZeroReCount B = eigZeroCount B := by
    rw [eigZeroReCount_def, eigZeroCount_def, Multiset.countP_eq_card_filter,
      Multiset.count_eq_card_filter_eq]
    congr 1
    refine Multiset.filter_congr fun z hz ↦ ?_
    have him := hall_real z hz
    constructor
    · intro hre; exact (Complex.ext hre him).symm
    · intro h0; subst h0; simp
  have hdet_d : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun v _ ↦ (hd_pos v).ne'
  have hdet_dinv : (Matrix.diagonal fun v ↦ (d v)⁻¹).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun v _ ↦ inv_ne_zero (hd_pos v).ne'
  have hrank_eq : B.rank = S.rank := by
    change B.rank = (Matrix.diagonal (fun v ↦ (d v)⁻¹) * B * Matrix.diagonal d).rank
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdet_d,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet_dinv]
  have hzero_card :
      eigZeroCount B = (Finset.univ.filter fun i : ι ↦ hS.eigenvalues i = 0).card := by
    rw [eigZeroCount_def, heigs, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
      Multiset.card_map]
    change (Finset.univ.filter fun i : ι ↦ (0 : ℂ) = (hS.eigenvalues i : ℂ)).card = _
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ Complex.ofReal_eq_zero.1 h.symm, fun h ↦ by rw [h, Complex.ofReal_zero]⟩
  have hrank : B.rank = Fintype.card ι - eigZeroCount B := by
    rw [hrank_eq, hS.rank_eq_card_non_zero_eigs, hzero_card, Fintype.card_subtype]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i : ι ↦ hS.eigenvalues i = 0)
    have hne_eq : (Finset.univ.filter fun i : ι ↦ hS.eigenvalues i ≠ 0) =
        (Finset.univ.filter fun i : ι ↦ ¬ hS.eigenvalues i = 0) := rfl
    rw [Finset.card_univ] at hsum
    rw [hne_eq]
    omega
  exact ⟨hall_real, hzre_eq, hrank⟩

private lemma eigZeroCount_eq_sub_maxCompositeCycleLen_of_principalMinorSum_ne_zero
    [Fintype ι] [DecidableEq ι] {P : Matrix ι ι SignType} {B : Matrix ι ι ℝ}
    (hB : B ∈ qualitativeClass P) (hne : B.principalMinorSum (maxCompositeCycleLen P) ≠ 0) :
    eigZeroCount B = Fintype.card ι - maxCompositeCycleLen P := by
  classical
  set n := Fintype.card ι
  set m := maxCompositeCycleLen P
  have hm_le : m ≤ n := maxCompositeCycleLen_le_card P
  refine le_antisymm ?_ (eigZeroCount_ge_sub_maxCompositeCycleLen hB)
  by_contra hlt
  push Not at hlt
  have hpm : (B.charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (Matrix.charpoly_monic B).map (algebraMap ℝ ℂ)
  have hdvd : (X : ℂ[X]) ^ (n - m + 1) ∣ B.charpoly.map (algebraMap ℝ ℂ) := by
    have hmult : n - m + 1 ≤ (B.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 0 := by
      rw [← Polynomial.count_roots, ← complexEigs_def, ← eigZeroCount_def]
      exact Nat.succ_le_of_lt hlt
    simpa using (Polynomial.le_rootMultiplicity_iff hpm.ne_zero).1 hmult
  have hc := (Polynomial.X_pow_dvd_iff.1 hdvd) (n - m) (Nat.lt_succ_self _)
  rw [Polynomial.coeff_map,
    Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum B hm_le] at hc
  exact hne (by simpa using hc)

private lemma subsingleton_of_tree_maxCompositeCycleLen_le_one [Fintype ι]
    {P : Matrix ι ι SignType} (ht : (underlyingGraph P).IsTree)
    (hm : maxCompositeCycleLen P ≤ 1) : Subsingleton ι := by
  classical
  refine ⟨fun u v ↦ ?_⟩
  by_contra huv
  obtain ⟨p⟩ := ht.connected u v
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ =>
    have hadj' := (underlyingGraph_adj_iff P u w).1 hadj
    let S : Finset ι := {u, w}
    have hcard : S.card = 2 := Finset.card_pair hadj'.1
    let σ : Equiv.Perm S := Equiv.swap ⟨u, Finset.mem_insert_self u {w}⟩
      ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
    have hcyc : IsCompositeCycle P S σ := by
      rw [isCompositeCycle_iff]
      intro x
      rcases Finset.mem_insert.1 x.2 with hx | hx
      · have hx' : x = ⟨u, Finset.mem_insert_self u {w}⟩ := Subtype.ext hx
        rw [hx']
        simpa [σ] using hadj'.2.1
      · have hx' : x = ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩ :=
          Subtype.ext (Finset.mem_singleton.1 hx)
        rw [hx']
        simpa [σ] using hadj'.2.2
    have hle := card_le_maxCompositeCycleLen hcyc
    omega

/-- **Cited Theorem 4.5 of Hall–Li–Wang [2001]**: A symmetric tree sign pattern `P` (loops
permitted) with maximum composite cycle length `m ≥ 1` requires a unique inertia iff all composite
cycles of length `m` have the same sign, and in that case every matrix `B ∈ Q(P)` has rank `m`. -/
theorem symmetricTree_requiresUniqueInertia_iff [Fintype ι]
    {P : Matrix ι ι SignType} (hsym : IsSymmetricPattern P)
    (ht : (underlyingGraph P).IsTree) (hm : 1 ≤ maxCompositeCycleLen P) :
    (RequiresUniqueInertia P ↔
      ∀ (S₁ S₂ : Finset ι) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂),
        IsCompositeCycle P S₁ σ₁ → IsCompositeCycle P S₂ σ₂ →
        S₁.card = maxCompositeCycleLen P → S₂.card = maxCompositeCycleLen P →
        compositeCycleSign P S₁ σ₁ = compositeCycleSign P S₂ σ₂) ∧
    (RequiresUniqueInertia P → ∀ B ∈ qualitativeClass P, B.rank = maxCompositeCycleLen P) := by
  classical
  set m := maxCompositeCycleLen P
  have hm_le : m ≤ Fintype.card ι := maxCompositeCycleLen_le_card P
  have hSame_imp :
      (∀ (S₁ S₂ : Finset ι) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂),
        IsCompositeCycle P S₁ σ₁ → IsCompositeCycle P S₂ σ₂ →
        S₁.card = m → S₂.card = m →
        compositeCycleSign P S₁ σ₁ = compositeCycleSign P S₂ σ₂) →
      ∀ B ∈ qualitativeClass P,
        eigZeroReCount B = Fintype.card ι - m ∧ B.rank = m := by
    intro hSame B hB
    obtain ⟨S₀, σ₀, hS₀, hS₀_card⟩ := exists_maxCompositeCycle P
    set s₀ : SignType := compositeCycleSign P S₀ σ₀
    have hs₀_ne : s₀ ≠ 0 := compositeCycleSign_ne_zero hS₀
    have hpm_ne : B.principalMinorSum m ≠ 0 := by
      rw [principalMinorSum_eq_sum_compositeCycles hB m]
      have hfactor :
          (∑ S ∈ Finset.univ.powersetCard m, ∑ σ : Equiv.Perm S,
            if IsCompositeCycle P S σ then
              (compositeCycleSign P S σ : ℝ) * ∏ x : S, |B x.1 (σ x).1|
            else 0) =
          (s₀ : ℝ) * ∑ S ∈ Finset.univ.powersetCard m, ∑ σ : Equiv.Perm S,
            if IsCompositeCycle P S σ then ∏ x : S, |B x.1 (σ x).1| else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs with hcyc
        · rw [hSame S S₀ σ σ₀ hcyc hS₀ (Finset.mem_powersetCard.1 hS).2 hS₀_card]
        · rw [mul_zero]
      rw [hfactor]
      have hs₀_real_ne : (s₀ : ℝ) ≠ 0 := by
        rcases SignType.trichotomy s₀ with h | h | h
        · rw [h]; norm_num
        · exact absurd h hs₀_ne
        · rw [h]; norm_num
      refine mul_ne_zero hs₀_real_ne (ne_of_gt ?_)
      have hnonneg : ∀ S ∈ Finset.univ.powersetCard m,
          0 ≤ ∑ σ : Equiv.Perm S,
            if IsCompositeCycle P S σ then ∏ x : S, |B x.1 (σ x).1| else 0 := fun S _ ↦
        Finset.sum_nonneg fun σ _ ↦ by
          split_ifs
          · exact Finset.prod_nonneg fun x _ ↦ abs_nonneg _
          · exact le_rfl
      have hS₀_mem : S₀ ∈ Finset.univ.powersetCard m :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ S₀, hS₀_card⟩
      have hS₀_pos : 0 < ∑ σ : Equiv.Perm S₀,
          if IsCompositeCycle P S₀ σ then ∏ x : S₀, |B x.1 (σ x).1| else 0 := by
        have hterm_pos : 0 < if IsCompositeCycle P S₀ σ₀ then
            ∏ x : S₀, |B x.1 (σ₀ x).1| else 0 := by
          rw [ite_eq_left_iff.2 fun h ↦ absurd hS₀ h]
          exact Finset.prod_pos fun x _ ↦
            abs_pos.2 ((ne_zero_iff_of_mem_qualitativeClass hB x.1 (σ₀ x).1).2
              (isCompositeCycle_iff.1 hS₀ x))
        exact lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun σ : Equiv.Perm S₀ ↦
            if IsCompositeCycle P S₀ σ then ∏ x : S₀, |B x.1 (σ x).1| else 0)
            (fun σ _ ↦ by
              split_ifs
              · exact Finset.prod_nonneg fun x _ ↦ abs_nonneg _
              · exact le_rfl)
            (Finset.mem_univ σ₀))
      exact lt_of_lt_of_le hS₀_pos (Finset.single_le_sum hnonneg hS₀_mem)
    have hzc := eigZeroCount_eq_sub_maxCompositeCycleLen_of_principalMinorSum_ne_zero hB hpm_ne
    obtain ⟨-, hzre, hrank⟩ := symmetricTree_spectral_and_rank hsym ht hB
    exact ⟨hzre.trans hzc, by rw [hrank, hzc]; omega⟩
  have hReq_imp :
      RequiresUniqueInertia P →
      ∀ (S₁ S₂ : Finset ι) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂),
        IsCompositeCycle P S₁ σ₁ → IsCompositeCycle P S₂ σ₂ →
        S₁.card = m → S₂.card = m →
        compositeCycleSign P S₁ σ₁ = compositeCycleSign P S₂ σ₂ := by
    intro hreq S₁ S₂ σ₁ σ₂ h₁ h₂ hc₁ hc₂
    by_cases hm2 : 2 ≤ m
    · by_contra hne
      have hopp : compositeCycleSign P S₁ σ₁ = -compositeCycleSign P S₂ σ₂ := by
        have hne₁ := compositeCycleSign_ne_zero h₁
        have hne₂ := compositeCycleSign_ne_zero h₂
        rcases SignType.trichotomy (compositeCycleSign P S₁ σ₁) with h | h | h
        · rcases SignType.trichotomy (compositeCycleSign P S₂ σ₂) with h' | h' | h'
          · exact absurd (h.trans h'.symm) hne
          · exact absurd h' hne₂
          · rw [h, h']
        · exact absurd h hne₁
        · rcases SignType.trichotomy (compositeCycleSign P S₂ σ₂) with h' | h' | h'
          · rw [h, h']; decide
          · exact absurd h' hne₂
          · exact absurd (h.trans h'.symm) hne
      exact not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle hm2 h₁ h₂ hc₁ hc₂ hopp hreq
    · have hm1 : m ≤ 1 := by omega
      have : Subsingleton ι := subsingleton_of_tree_maxCompositeCycleLen_le_one ht hm1
      have hS_eq : S₁ = S₂ := by
        obtain ⟨x₁, hx₁⟩ := Finset.card_pos.1 (by omega : 0 < S₁.card)
        obtain ⟨x₂, hx₂⟩ := Finset.card_pos.1 (by omega : 0 < S₂.card)
        ext y
        constructor
        · intro _; exact Subsingleton.elim x₂ y ▸ hx₂
        · intro _; exact Subsingleton.elim x₁ y ▸ hx₁
      subst hS_eq
      have hσ_eq : σ₁ = σ₂ := Equiv.ext fun x ↦ Subsingleton.elim _ _
      rw [hσ_eq]
  have hiff : RequiresUniqueInertia P ↔
      ∀ (S₁ S₂ : Finset ι) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂),
        IsCompositeCycle P S₁ σ₁ → IsCompositeCycle P S₂ σ₂ →
        S₁.card = m → S₂.card = m →
        compositeCycleSign P S₁ σ₁ = compositeCycleSign P S₂ σ₂ :=
    ⟨hReq_imp, fun hSame ↦ requiresUniqueInertia_iff_const_eigZeroReCount.2 fun A hA B hB ↦
      (hSame_imp hSame A hA).1.trans (hSame_imp hSame B hB).1.symm⟩
  exact ⟨hiff, fun hreq B hB ↦ (hSame_imp (hiff.1 hreq) B hB).2⟩

end SymmetricTree

/-! ### 4. Complex Diagonal Similarity (`P` vs `P_-`), Lemma `3.1`, `th2.3`, and `c2.2` -/

section NegEdgeDuality

variable {ι : Type*}

/-- **Lemma `3.1` (multiset form)**: If `P` is a tree sign pattern with zero diagonal and `P_neg`
is its negated-edge-sign pattern `P_-`, then for any `B ∈ Q(P)` and `B_neg ∈ Q(P_neg)` with
entrywise equal magnitudes, `complexEigs B_neg = (complexEigs B).map (Complex.I * ·)`. -/
theorem IsNegEdgePattern.complexEigs_eq_map_I [Fintype ι] {P P_neg : Matrix ι ι SignType}
    (ht : IsTreePattern P) (hneg : IsNegEdgePattern P P_neg) {B B_neg : Matrix ι ι ℝ}
    (hB : B ∈ qualitativeClass P) (hBneg : B_neg ∈ qualitativeClass P_neg)
    (habs : ∀ i j, |B i j| = |B_neg i j|) :
    complexEigs B_neg = (complexEigs B).map (Complex.I * ·) := by
  classical
  rcases isTreePattern_iff.1 ht with ⟨hcs, hT⟩
  rcases isNegEdgePattern_iff.1 hneg with ⟨-, hcs_neg, hzd, hzd_neg, hgraph, hedge_sign⟩
  let r : ι := hT.connected.nonempty.some
  let w : ι → ι → ℂ := fun x y ↦ (B_neg x y : ℂ) / (Complex.I * (B x y : ℂ))
  have hw_ne : ∀ x y, (underlyingGraph P).Adj x y → w x y ≠ 0 := by
    intro x y hadj
    have hPne : P x y ≠ 0 := (underlyingGraph_adj_iff P x y).1 hadj |>.2.1
    have hPneg_ne : P_neg x y ≠ 0 :=
      (underlyingGraph_adj_iff P_neg x y).1 (hgraph.symm ▸ hadj) |>.2.1
    have hBne : (B x y : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 ((ne_zero_iff_of_mem_qualitativeClass hB x y).2 hPne)
    have hBneg_ne : (B_neg x y : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 ((ne_zero_iff_of_mem_qualitativeClass hBneg x y).2 hPneg_ne)
    exact div_ne_zero hBneg_ne (mul_ne_zero Complex.I_ne_zero hBne)
  let d : ι → ℂ := treeWeight hT r w
  have hd_ne : ∀ v, d v ≠ 0 := fun v ↦ walkProd_ne_zero hw_ne (treePath hT r v)
  have hedge_prod : ∀ u v, (underlyingGraph P).Adj u v →
      (B_neg u v : ℂ) * (B_neg v u : ℂ) =
        (Complex.I * (B u v : ℂ)) * (Complex.I * (B v u : ℂ)) := by
    intro u v hadj
    have hreal : B_neg u v * B_neg v u = -(B u v * B v u) := by
      rw [entry_eq_sign_mul_abs hBneg u v, entry_eq_sign_mul_abs hBneg v u,
        entry_eq_sign_mul_abs hB u v, entry_eq_sign_mul_abs hB v u, ← habs u v, ← habs v u]
      have hmul_sign : (P_neg u v : ℝ) * (P_neg v u : ℝ) = -((P u v : ℝ) * (P v u : ℝ)) := by
        rw [← signType_coe_mul', ← signType_coe_mul', ← edgeSign_def, ← edgeSign_def,
          hedge_sign u v hadj, signType_coe_neg']
      calc (P_neg u v : ℝ) * |B u v| * ((P_neg v u : ℝ) * |B v u|)
          = ((P_neg u v : ℝ) * (P_neg v u : ℝ)) * (|B u v| * |B v u|) := by ring
        _ = -((P u v : ℝ) * (P v u : ℝ)) * (|B u v| * |B v u|) := by rw [hmul_sign]
        _ = -((P u v : ℝ) * |B u v| * ((P v u : ℝ) * |B v u|)) := by ring
    have hcomplex : (B_neg u v : ℂ) * (B_neg v u : ℂ) = -((B u v : ℂ) * (B v u : ℂ)) := by
      exact_mod_cast hreal
    rw [hcomplex]
    calc -((B u v : ℂ) * (B v u : ℂ))
        = (Complex.I ^ 2) * ((B u v : ℂ) * (B v u : ℂ)) := by rw [Complex.I_sq]; ring
      _ = (Complex.I * (B u v : ℂ)) * (Complex.I * (B v u : ℂ)) := by ring
  have hconj : Matrix.diagonal d * (B_neg.map (algebraMap ℝ ℂ)) *
      Matrix.diagonal (fun v ↦ (d v)⁻¹) = Complex.I • (B.map (algebraMap ℝ ℂ)) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.coe_algebraMap]
    by_cases hadj : (underlyingGraph P).Adj u v
    · have hadj' := (underlyingGraph_adj_iff P u v).1 hadj
      have hBuv : (B u v : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 ((ne_zero_iff_of_mem_qualitativeClass hB u v).2 hadj'.2.1)
      have hBvu : (B v u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 ((ne_zero_iff_of_mem_qualitativeClass hB v u).2 hadj'.2.2)
      have hIuv : Complex.I * (B u v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hBuv
      have hIvu : Complex.I * (B v u : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hBvu
      rcases treeWeight_adj hT r w hadj with hstep | hstep
      · have hd_step : d v = d u * ((B_neg u v : ℂ) / (Complex.I * (B u v : ℂ))) := hstep
        have hdu : d u ≠ 0 := hd_ne u
        rw [hd_step]
        have hPneg_uv : P_neg u v ≠ 0 :=
          (underlyingGraph_adj_iff P_neg u v).1 (hgraph.symm ▸ hadj) |>.2.1
        have hBneg_uv : (B_neg u v : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2
            ((ne_zero_iff_of_mem_qualitativeClass hBneg u v).2 hPneg_uv)
        field_simp [hdu, hBneg_uv, hIuv]
      · have hd_step : d u = d v * ((B_neg v u : ℂ) / (Complex.I * (B v u : ℂ))) := hstep
        have hdv : d v ≠ 0 := hd_ne v
        rw [hd_step]
        have hprod := hedge_prod u v hadj
        calc d v * ((B_neg v u : ℂ) / (Complex.I * (B v u : ℂ))) * (B_neg u v : ℂ) * (d v)⁻¹
            = (d v * (d v)⁻¹) * (((B_neg u v : ℂ) * (B_neg v u : ℂ)) /
                (Complex.I * (B v u : ℂ))) := by ring
          _ = 1 * (((Complex.I * (B u v : ℂ)) * (Complex.I * (B v u : ℂ))) /
                (Complex.I * (B v u : ℂ))) := by rw [mul_inv_cancel₀ hdv, hprod]
          _ = Complex.I * (B u v : ℂ) := by rw [one_mul, mul_div_cancel_right₀ _ hIvu]
    · by_cases huv : u = v
      · subst huv
        have hB0 : B u u = 0 := (eq_zero_iff_of_mem_qualitativeClass hB u u).2
          (hasZeroDiag_iff.1 hzd u)
        have hBneg0 : B_neg u u = 0 := (eq_zero_iff_of_mem_qualitativeClass hBneg u u).2
          (hasZeroDiag_iff.1 hzd_neg u)
        simp [hB0, hBneg0]
      · have hP0 : P u v = 0 := by
          by_contra hne; exact hadj ((hcs.underlyingGraph_adj_iff u v).2 ⟨huv, hne⟩)
        have hPneg0 : P_neg u v = 0 := by
          by_contra hne
          have hadj_neg : (underlyingGraph P_neg).Adj u v :=
            (hcs_neg.underlyingGraph_adj_iff u v).2 ⟨huv, hne⟩
          exact hadj (hgraph ▸ hadj_neg)
        have hB0 : B u v = 0 := (eq_zero_iff_of_mem_qualitativeClass hB u v).2 hP0
        have hBneg0 : B_neg u v = 0 := (eq_zero_iff_of_mem_qualitativeClass hBneg u v).2 hPneg0
        simp [hB0, hBneg0]
  have hchar : (B_neg.map (algebraMap ℝ ℂ)).charpoly =
      (Complex.I • (B.map (algebraMap ℝ ℂ))).charpoly := by
    rw [← hconj]
    exact (charpoly_conj_diagonal d (fun v ↦ (d v)⁻¹) (fun v ↦ inv_mul_cancel₀ (hd_ne v))
      (B_neg.map (algebraMap ℝ ℂ))).symm
  rw [complexEigs_def, complexEigs_def, ← Matrix.charpoly_map, ← Matrix.charpoly_map, hchar]
  exact roots_charpoly_smul_complex (B.map (algebraMap ℝ ℂ)) Complex.I_ne_zero

/-- **Lemma `3.1`**: Under the hypotheses of `IsNegEdgePattern.complexEigs_eq_map_I`, `I * z` is
an eigenvalue of `B_neg` with the same algebraic multiplicity as `z` for `B`. -/
theorem IsNegEdgePattern.count_I_mul_complexEigs [Fintype ι] {P P_neg : Matrix ι ι SignType}
    (ht : IsTreePattern P) (hneg : IsNegEdgePattern P P_neg) {B B_neg : Matrix ι ι ℝ}
    (hB : B ∈ qualitativeClass P) (hBneg : B_neg ∈ qualitativeClass P_neg)
    (habs : ∀ i j, |B i j| = |B_neg i j|) (z : ℂ) :
    (complexEigs B_neg).count (Complex.I * z) = (complexEigs B).count z := by
  rw [hneg.complexEigs_eq_map_I ht hB hBneg habs]
  exact Multiset.count_map_eq_count' (Complex.I * ·) (complexEigs B)
    (mul_right_injective₀ Complex.I_ne_zero) z

private lemma isNegEdgePattern_ne_zero_iff {P P_neg : Matrix ι ι SignType}
    (hneg : IsNegEdgePattern P P_neg) (i j : ι) : P_neg i j ≠ 0 ↔ P i j ≠ 0 := by
  rcases isNegEdgePattern_iff.1 hneg with ⟨hcs, hcs_neg, hzd, hzd_neg, hgraph, -⟩
  by_cases hij : i = j
  · subst hij
    simp [hasZeroDiag_iff.1 hzd i, hasZeroDiag_iff.1 hzd_neg i]
  · have h1 := hcs.underlyingGraph_adj_iff i j
    have h2 := hcs_neg.underlyingGraph_adj_iff i j
    rw [hgraph] at h2
    tauto

private lemma exists_companion_of_isNegEdgePattern {P P_neg : Matrix ι ι SignType}
    (hneg : IsNegEdgePattern P P_neg) {B : Matrix ι ι ℝ} (hB : B ∈ qualitativeClass P) :
    ∃ B_neg ∈ qualitativeClass P_neg, ∀ i j, |B i j| = |B_neg i j| := by
  let B_neg : Matrix ι ι ℝ := Matrix.of fun i j ↦ (P_neg i j : ℝ) * |B i j|
  refine ⟨B_neg, ?_, fun i j ↦ ?_⟩
  · rw [mem_qualitativeClass_iff]
    intro i j
    change SignType.sign ((P_neg i j : ℝ) * |B i j|) = P_neg i j
    rcases SignType.trichotomy (P_neg i j) with h | h | h
    · have hPne : P i j ≠ 0 :=
        (isNegEdgePattern_ne_zero_iff hneg i j).1 (by rw [h]; decide)
      have habs_pos : 0 < |B i j| :=
        abs_pos.2 ((ne_zero_iff_of_mem_qualitativeClass hB i j).2 hPne)
      rw [h, SignType.coe_neg_one, neg_one_mul, sign_neg (neg_lt_zero.2 habs_pos)]
    · rw [h, SignType.coe_zero, zero_mul, sign_zero]
    · have hPne : P i j ≠ 0 :=
        (isNegEdgePattern_ne_zero_iff hneg i j).1 (by rw [h]; decide)
      have habs_pos : 0 < |B i j| :=
        abs_pos.2 ((ne_zero_iff_of_mem_qualitativeClass hB i j).2 hPne)
      rw [h, SignType.coe_one, one_mul, sign_pos habs_pos]
  · change |B i j| = abs ((P_neg i j : ℝ) * |B i j|)
    rcases SignType.trichotomy (P_neg i j) with h | h | h
    · rw [h, SignType.coe_neg_one, neg_one_mul, abs_neg, abs_abs]
    · have hP0 : P i j = 0 := by
        by_contra hne
        exact ((isNegEdgePattern_ne_zero_iff hneg i j).2 hne) h
      have hB0 : B i j = 0 := (eq_zero_iff_of_mem_qualitativeClass hB i j).2 hP0
      rw [h, hB0]; simp
    · rw [h, SignType.coe_one, one_mul, abs_abs]

private lemma eigRealCount_eq_eigZeroReCount_of_isNegEdgePattern [Fintype ι]
    {P P_neg : Matrix ι ι SignType} (ht : IsTreePattern P) (hneg : IsNegEdgePattern P P_neg)
    {B B_neg : Matrix ι ι ℝ} (hB : B ∈ qualitativeClass P) (hBneg : B_neg ∈ qualitativeClass P_neg)
    (habs : ∀ i j, |B i j| = |B_neg i j|) :
    eigRealCount B_neg = eigZeroReCount B := by
  classical
  rw [eigRealCount_def, eigZeroReCount_def, hneg.complexEigs_eq_map_I ht hB hBneg habs,
    Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 1
  refine Multiset.filter_congr fun z _ ↦ ?_
  simp

/-- **Theorem `th2.3`**: For a zero-diagonal tree sign pattern `P` and its negated-edge-sign
pattern `P_neg`, `P` requires a unique inertia iff `P_neg` is consistent. -/
theorem requiresUniqueInertia_iff_isConsistent_negEdge [Fintype ι]
    {P P_neg : Matrix ι ι SignType} (ht : IsTreePattern P) (hneg : IsNegEdgePattern P P_neg) :
    RequiresUniqueInertia P ↔ IsConsistent P_neg := by
  rw [requiresUniqueInertia_iff_const_eigZeroReCount, isConsistent_iff_eigRealCount_const]
  constructor
  · intro h A₁ hA₁ A₂ hA₂
    obtain ⟨B₁, hB₁, habs₁⟩ := exists_companion_of_isNegEdgePattern hneg.symm hA₁
    obtain ⟨B₂, hB₂, habs₂⟩ := exists_companion_of_isNegEdgePattern hneg.symm hA₂
    rw [eigRealCount_eq_eigZeroReCount_of_isNegEdgePattern ht hneg hB₁ hA₁
        (fun i j ↦ (habs₁ i j).symm),
      eigRealCount_eq_eigZeroReCount_of_isNegEdgePattern ht hneg hB₂ hA₂
        (fun i j ↦ (habs₂ i j).symm)]
    exact h B₁ hB₁ B₂ hB₂
  · intro h B₁ hB₁ B₂ hB₂
    obtain ⟨A₁, hA₁, habs₁⟩ := exists_companion_of_isNegEdgePattern hneg hB₁
    obtain ⟨A₂, hA₂, habs₂⟩ := exists_companion_of_isNegEdgePattern hneg hB₂
    rw [← eigRealCount_eq_eigZeroReCount_of_isNegEdgePattern ht hneg hB₁ hA₁ habs₁,
      ← eigRealCount_eq_eigZeroReCount_of_isNegEdgePattern ht hneg hB₂ hA₂ habs₂]
    exact h A₁ hA₁ A₂ hA₂

/-- **Corollary `c2.2`**: For a zero-diagonal tree sign pattern `P` and its negated-edge-sign
pattern `P_neg`, `P_neg` requires a unique inertia iff `P` is consistent. -/
theorem requiresUniqueInertia_negEdge_iff_isConsistent [Fintype ι]
    {P P_neg : Matrix ι ι SignType} (ht : IsTreePattern P) (hneg : IsNegEdgePattern P P_neg) :
    RequiresUniqueInertia P_neg ↔ IsConsistent P := by
  rcases isTreePattern_iff.1 ht with ⟨-, hT⟩
  rcases isNegEdgePattern_iff.1 hneg with ⟨-, hcs_neg, -, -, hgraph, -⟩
  have ht_neg : IsTreePattern P_neg := isTreePattern_iff.2 ⟨hcs_neg, hgraph.symm ▸ hT⟩
  exact requiresUniqueInertia_iff_isConsistent_negEdge ht_neg hneg.symm

end NegEdgeDuality

end Papers.arxiv_2508_21509
