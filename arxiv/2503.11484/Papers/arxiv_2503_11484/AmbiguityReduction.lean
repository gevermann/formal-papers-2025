module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Sebastian Denzler,
   Frauke Liers, Sebastian Pokutta, Kartikey Sharma, "Scenario Reduction for Distributionally
   Robust Optimization", arXiv:2503.11484, https://arxiv.org/abs/2503.11484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11484.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Optimization.Conic.SProcedure

/-!
# Dimension Reduction of Box and Ellipsoidal Ambiguity Sets

This module formalizes Section 4 (*Dimension Reduction of Ambiguity Sets*) and the Appendix A
ellipsoid-image and operator-norm proofs of Kevin-Martin Aigner, Sebastian Denzler, Frauke Liers,
Sebastian Pokutta, and Kartikey Sharma, *Scenario Reduction for Distributionally Robust
Optimization* (`arXiv:2503.11484`), under standard Lean axioms:

1. **Cluster assignment matrix and full row rank**: binary incidence matrix `clusterMatrix`, bridge
   to `aggDiscreteProb` and `reducedDiscreteAmbiguitySet`, mass conservation, surjectivity of
   `(clusterMatrix part).mulVecLin`, injectivity of `(clusterMatrix part)ᵀ.mulVecLin`, and
   `(clusterMatrix part).rank = Fintype.card J` for nonempty cluster partitions.
2. **Interval (box) ambiguity reduction**: exact linear-image identity
   `reducedDiscreteAmbiguitySet (boxAmbiguitySet l u) part =
   boxAmbiguitySet (clusterMatrix part *ᵥ l) (clusterMatrix part *ᵥ u)`.
3. **Row-space projection and $\ell^2$ operator-norm bound**: positive definiteness of `A * Aᵀ`,
   symmetry and idempotence of `rowProjMatrix A = Aᵀ * (A * Aᵀ)⁻¹ * A`, Euclidean contraction, and
   `‖Aᵀ * (A * Aᵀ)⁻¹ * A‖ ≤ 1` (with `= 1` when `[Nonempty m]`).
4. **Linear images of spheres and ellipsoids**: `coordEllipsoid`, bridge to
   `Matrix.quadraticEllipsoid`, ball image `coordEllipsoid 0 (A * Aᵀ) ε`, positive definiteness of
   `A * S * Aᵀ`, and ellipsoid image `coordEllipsoid (A *ᵥ x₀) (A * S * Aᵀ) ε`.
5. **Simplex-intersected ellipsoidal ambiguity reduction**: `ellipsoidalAmbiguitySet`, universal
   outer inclusion, exact equality under nonnegative minimum-$S^{-1}$-norm preimages (including the
   small-radius bound $S_{ii} r^2 \le (p^0_i)^2$), and an explicit rational counterexample on
   `Fin 3` $\to$ `Fin 2`.

## Main declarations

- `Papers.arxiv_2503_11484.clusterMatrix`,
  `Papers.arxiv_2503_11484.clusterMatrix_mulVec_eq_aggDiscreteProb`,
  `Papers.arxiv_2503_11484.reducedDiscreteAmbiguitySet_eq_image_clusterMatrix`,
  `Papers.arxiv_2503_11484.sum_clusterMatrix_mulVec`,
  `Papers.arxiv_2503_11484.surjective_clusterMatrix_mulVecLin`,
  `Papers.arxiv_2503_11484.injective_transpose_clusterMatrix_mulVecLin`,
  `Papers.arxiv_2503_11484.rank_clusterMatrix_eq_card`.
- `Papers.arxiv_2503_11484.reducedDiscreteAmbiguitySet_boxAmbiguitySet`.
- `Papers.arxiv_2503_11484.posDef_mul_transpose_of_surjective`,
  `Papers.arxiv_2503_11484.rowProjMatrix`,
  `Papers.arxiv_2503_11484.l2_opNorm_rowProjMatrix_le_one`,
  `Papers.arxiv_2503_11484.l2_opNorm_transpose_mul_inv_mul_le_one`,
  `Papers.arxiv_2503_11484.l2_opNorm_rowProjMatrix_eq_one`.
- `Papers.arxiv_2503_11484.coordEllipsoid`,
  `Papers.arxiv_2503_11484.mem_coordEllipsoid_one_iff_mem_quadraticEllipsoid`,
  `Papers.arxiv_2503_11484.image_sphere_eq_coordEllipsoid`,
  `Papers.arxiv_2503_11484.posDef_conj_of_surjective`,
  `Papers.arxiv_2503_11484.image_coordEllipsoid_eq`.
- `Papers.arxiv_2503_11484.ellipsoidalAmbiguitySet`,
  `Papers.arxiv_2503_11484.reducedDiscreteAmbiguitySet_ellipsoidal_subset`,
  `Papers.arxiv_2503_11484.reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_nonneg_preimage`,
  `Papers.arxiv_2503_11484.reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_radius_sq_le`,
  `Papers.arxiv_2503_11484.exists_ellipsoidalAmbiguitySet_strict_subset`.

## Source correspondence

- `4_Ambuiguityreduction.tex`: lines 7–13, `\label{Eq:reduced_ambiguity}` (`clusterMatrix`,
  `surjective_clusterMatrix_mulVecLin`, `rank_clusterMatrix_eq_card`); lines 45–68,
  `\label{def:reduced_ambiguity_set}`
  (`reducedDiscreteAmbiguitySet_boxAmbiguitySet`); lines 80–92, `\label{Sec:ellipsoidal}`
  (`ellipsoidalAmbiguitySet`, `reducedDiscreteAmbiguitySet_ellipsoidal_subset`,
  `reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_nonneg_preimage`,
  `exists_ellipsoidalAmbiguitySet_strict_subset`).
- `8_Appendix.tex`: lines 414–433 (`\lemredellips*`); lines 436–573,
  `\label{lemma:ellipsoid_transformation}` (`coordEllipsoid`, `image_sphere_eq_coordEllipsoid`,
  `image_coordEllipsoid_eq`); lines 575–606, `\label{lemma:norm_bound}` (`rowProjMatrix`,
  `l2_opNorm_rowProjMatrix_le_one`, `l2_opNorm_transpose_mul_inv_mul_le_one`).

## Formalization Notes

- `4_Ambuiguityreduction.tex` lines 86–92 (`\lemredellips`) and `8_Appendix.tex` lines 414–433 in
  `arXiv:2503.11484`: combining $A(\Omega) = \tilde{\Omega}$ with $\sum_j (Ap)_j = \sum_i p_i$
  establishes $A(\Delta_{|\mathcal{S}|} \cap \Omega) \subseteq \Delta_K \cap \tilde{\Omega}$
  (`reducedDiscreteAmbiguitySet_ellipsoidal_subset`), and equality holds whenever the
  minimum-$\Sigma^{-1}$-norm preimage stays nonnegative
  (`reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_nonneg_preimage`, e.g. when
  $\Sigma_{ii} r^2 \le (p^0_i)^2$), whereas strict inclusion can occur when $\Omega$ crosses the
  boundary of $\mathbb{R}^{|\mathcal{S}|}_+$ (`exists_ellipsoidalAmbiguitySet_strict_subset`).
-/

@[expose] public section

open Function Matrix ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_11484

/-! ### 1. Cluster Assignment Matrix and Full Row Rank -/

section ClusterMatrix

variable {κ J : Type*}

/-- Binary cluster-assignment matrix $A \in \{0, 1\}^{K \times |\mathcal{S}|}$ with entry
$A_{j, i} = \mathbf{1}_{i \in \mathcal{S}_j}$. -/
noncomputable def clusterMatrix (part : J → Set κ) : Matrix J κ ℝ :=
  Matrix.of fun j i ↦ (part j).indicator 1 i

/-- Definitional expansion of `clusterMatrix`. -/
lemma clusterMatrix_def (part : J → Set κ) :
    clusterMatrix part = Matrix.of fun j i ↦ (part j).indicator 1 i := rfl

/-- Coordinate evaluation of `clusterMatrix`. -/
@[simp, grind =]
lemma clusterMatrix_apply (part : J → Set κ) (j : J) (i : κ) :
    clusterMatrix part j i = (part j).indicator 1 i := rfl

/-- Every entry of `clusterMatrix part` lies in $\{0, 1\}$. -/
theorem clusterMatrix_apply_mem_pair (part : J → Set κ) (j : J) (i : κ) :
    clusterMatrix part j i ∈ ({0, 1} : Set ℝ) := by
  by_cases hi : i ∈ part j <;> simp [hi]

/-- Multiplying `p` by `clusterMatrix part` computes `aggDiscreteProb part p`. -/
theorem clusterMatrix_mulVec_eq_aggDiscreteProb [Fintype κ] (part : J → Set κ) (p : κ → ℝ) :
    clusterMatrix part *ᵥ p = aggDiscreteProb part p := by
  ext j
  rw [aggDiscreteProb_apply]
  simp only [Matrix.mulVec, dotProduct, clusterMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ part j <;> simp [hi]

/-- Matrix-image representation $\tilde{\mathcal{P}} = \{A p : p \in \mathcal{P}\}$ of the reduced
discrete ambiguity set. -/
theorem reducedDiscreteAmbiguitySet_eq_image_clusterMatrix [Fintype κ]
    (P : Set (κ → ℝ)) (part : J → Set κ) :
    reducedDiscreteAmbiguitySet P part = (fun p ↦ clusterMatrix part *ᵥ p) '' P := by
  rw [reducedDiscreteAmbiguitySet_def]
  ext pTilde
  simp only [Set.mem_image, clusterMatrix_mulVec_eq_aggDiscreteProb]

private lemma existsUnique_cluster_of_isIndexedPartition_univ
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part) (i : κ) :
    ∃! j : J, i ∈ part j := by
  rw [isIndexedPartition_iff] at hpart
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hpart.1.symm ▸ Set.mem_univ i)
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  by_contra hjne
  exact Set.disjoint_left.mp (hpart.2 (Ne.symm hjne)) hj₀ hj

/-- Across an indexed partition of `Set.univ`, `clusterMatrix part *ᵥ p` preserves total mass. -/
theorem sum_clusterMatrix_mulVec [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part) (p : κ → ℝ) :
    ∑ j : J, (clusterMatrix part *ᵥ p) j = ∑ i : κ, p i := by
  simp_rw [clusterMatrix_mulVec_eq_aggDiscreteProb, aggDiscreteProb_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨j₀, hj₀, hunique⟩ := existsUnique_cluster_of_isIndexedPartition_univ hpart i
  rw [Finset.sum_eq_single j₀]
  · simp [Set.indicator_of_mem hj₀]
  · intro j _ hjne; simp [Set.indicator_of_notMem (fun hj ↦ hjne (hunique j hj))]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- When `part` partitions `Set.univ` into nonempty clusters, `(clusterMatrix part).mulVecLin` is
surjective (full row rank). -/
theorem surjective_clusterMatrix_mulVecLin [Fintype κ]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    (hne : ∀ j : J, (part j).Nonempty) :
    Function.Surjective (clusterMatrix part).mulVecLin := by
  classical
  rw [isIndexedPartition_iff] at hpart
  let rep : J → κ := fun j ↦ (hne j).some
  have hrep_mem : ∀ j : J, rep j ∈ part j := fun j ↦ (hne j).some_mem
  have hrep_inj : Function.Injective rep := fun j₁ j₂ heq ↦ by
    by_contra hjne
    exact Set.disjoint_left.mp (hpart.2 hjne) (hrep_mem j₁) (heq ▸ hrep_mem j₂)
  intro y
  let p : κ → ℝ := fun i ↦ if h : ∃ j : J, i = rep j then y h.choose else 0
  refine ⟨p, funext fun j ↦ ?_⟩
  rw [Matrix.mulVecLin_apply, clusterMatrix_mulVec_eq_aggDiscreteProb, aggDiscreteProb_apply]
  have hterm : ∀ i : κ, (part j).indicator p i = if i = rep j then y j else 0 := fun i ↦ by
    by_cases hij : i = rep j
    · subst hij
      have hex : ∃ j' : J, rep j = rep j' := ⟨j, rfl⟩
      simp [Set.indicator_of_mem (hrep_mem j), p, hex, hrep_inj hex.choose_spec.symm]
    · by_cases himem : i ∈ part j
      · have hno : ¬∃ j' : J, i = rep j' := by
          rintro ⟨j', rfl⟩
          exact hij (congrArg rep (by
            by_contra hne'
            exact Set.disjoint_left.mp (hpart.2 hne') (hrep_mem j') himem))
        simp [Set.indicator_of_mem himem, p, hno, hij]
      · simp [Set.indicator_of_notMem himem, hij]
  simp [hterm]

/-- When `part` partitions `Set.univ` into nonempty clusters, `(clusterMatrix part)ᵀ.mulVecLin` is
injective (linearly independent rows). -/
theorem injective_transpose_clusterMatrix_mulVecLin [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    (hne : ∀ j : J, (part j).Nonempty) :
    Function.Injective (clusterMatrix part)ᵀ.mulVecLin := by
  rw [isIndexedPartition_iff] at hpart
  intro y₁ y₂ hy
  ext j
  let i₀ : κ := (hne j).some
  have hi₀ : i₀ ∈ part j := (hne j).some_mem
  have eval_at : ∀ y : J → ℝ, ((clusterMatrix part)ᵀ *ᵥ y) i₀ = y j := fun y ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, clusterMatrix_apply]
    rw [Finset.sum_eq_single j]
    · simp [Set.indicator_of_mem hi₀]
    · intro j' _ hjne
      simp [Set.indicator_of_notMem
        (fun hj' ↦ Set.disjoint_left.mp (hpart.2 (Ne.symm hjne)) hi₀ hj')]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hcongr : ((clusterMatrix part)ᵀ *ᵥ y₁) i₀ = ((clusterMatrix part)ᵀ *ᵥ y₂) i₀ := by
    rw [← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, hy]
  rwa [eval_at y₁, eval_at y₂] at hcongr

/-- For an indexed partition of `Set.univ` into nonempty clusters, `clusterMatrix part` has full
row rank `(clusterMatrix part).rank = Fintype.card J`. -/
theorem rank_clusterMatrix_eq_card [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    (hne : ∀ j : J, (part j).Nonempty) :
    (clusterMatrix part).rank = Fintype.card J := by
  classical
  have hsurj := surjective_clusterMatrix_mulVecLin hpart hne
  let B : Matrix κ J ℝ := Matrix.of fun i j ↦ (hsurj (Pi.single j 1)).choose i
  have hAB : clusterMatrix part * B = 1 := by
    ext j₁ j₂
    simpa only [Matrix.mul_apply, B, Matrix.of_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congrFun (hsurj (Pi.single j₂ 1)).choose_spec j₁
  refine le_antisymm (Matrix.rank_le_card_height (clusterMatrix part)) ?_
  calc Fintype.card J = (1 : Matrix J J ℝ).rank := Matrix.rank_one.symm
    _ = (clusterMatrix part * B).rank := by rw [hAB]
    _ ≤ (clusterMatrix part).rank := Matrix.rank_mul_le_left (clusterMatrix part) B

end ClusterMatrix

/-! ### 2. Interval (Box) Ambiguity Set Reduction -/

/-- Exact dimension reduction for confidence-interval (box) ambiguity sets. -/
theorem reducedDiscreteAmbiguitySet_boxAmbiguitySet {κ J : Type*} [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {l u : κ → ℝ} (hl0 : 0 ≤ l) (hlu : l ≤ u) :
    reducedDiscreteAmbiguitySet (boxAmbiguitySet l u) part =
      boxAmbiguitySet (clusterMatrix part *ᵥ l) (clusterMatrix part *ᵥ u) := by
  classical
  let A := clusterMatrix part
  have mono_mul : ∀ {v w : κ → ℝ}, v ≤ w → A *ᵥ v ≤ A *ᵥ w := fun hvw j ↦ by
    dsimp only [A]
    rw [clusterMatrix_mulVec_eq_aggDiscreteProb, clusterMatrix_mulVec_eq_aggDiscreteProb,
      aggDiscreteProb_apply, aggDiscreteProb_apply]
    exact Finset.sum_le_sum fun i _ ↦ by by_cases hi : i ∈ part j <;> simp [hi, hvw i]
  ext pTilde
  rw [mem_reducedDiscreteAmbiguitySet_iff, mem_boxAmbiguitySet_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_boxAmbiguitySet_iff] at hp
    refine ⟨isProbDist_aggDiscreteProb hpart hp.1, ?_, ?_⟩ <;>
      rw [← clusterMatrix_mulVec_eq_aggDiscreteProb]
    · exact mono_mul hp.2.1
    · exact mono_mul hp.2.2
  · rintro ⟨hpTilde_prob, hL_le, hU_ge⟩
    let L : J → ℝ := A *ᵥ l
    let U : J → ℝ := A *ᵥ u
    let t : J → ℝ := fun j ↦ if U j = L j then 0 else (pTilde j - L j) / (U j - L j)
    have ht_mem : ∀ j : J, t j ∈ Set.Icc (0 : ℝ) 1 ∧ L j + t j * (U j - L j) = pTilde j := by
      intro j; dsimp only [t]; split_ifs with hEq
      · have hpL : pTilde j = L j := le_antisymm (hEq ▸ hU_ge j) (hL_le j)
        exact ⟨⟨le_rfl, zero_le_one⟩, by linarith⟩
      · have hne : U j - L j ≠ 0 := sub_ne_zero.mpr hEq
        have hpos : 0 < U j - L j := lt_of_le_of_ne (sub_nonneg.mpr (mono_mul hlu j)) hne.symm
        exact ⟨⟨div_nonneg (sub_nonneg.mpr (hL_le j)) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right (hU_ge j) (L j))⟩,
          by rw [div_mul_cancel₀ _ hne, add_sub_cancel]⟩
    let idx : κ → J := fun i ↦ (existsUnique_cluster_of_isIndexedPartition_univ hpart i).choose
    have hidx_eq : ∀ (i : κ) (j : J), i ∈ part j → idx i = j := fun i j hij ↦
      ((existsUnique_cluster_of_isIndexedPartition_univ hpart i).choose_spec.2 j hij).symm
    let p : κ → ℝ := fun i ↦ l i + t (idx i) * (u i - l i)
    have hlp : l ≤ p := fun i ↦
      le_add_of_nonneg_right (mul_nonneg (ht_mem (idx i)).1.1 (sub_nonneg.mpr (hlu i)))
    have hpu : p ≤ u := fun i ↦ by
      have hmul := mul_le_mul_of_nonneg_right (ht_mem (idx i)).1.2 (sub_nonneg.mpr (hlu i))
      dsimp only [p]; linarith
    have hagg : aggDiscreteProb part p = pTilde := by
      ext j; rw [aggDiscreteProb_apply]
      have hind : ∀ i : κ, (part j).indicator p i =
          (part j).indicator l i + t j * ((part j).indicator u i - (part j).indicator l i) := by
        intro i; by_cases hi : i ∈ part j
        · simp [Set.indicator_of_mem hi, p, hidx_eq i j hi]
        · simp [Set.indicator_of_notMem hi]
      simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← aggDiscreteProb_apply, ← clusterMatrix_mulVec_eq_aggDiscreteProb]
      exact (ht_mem j).2
    have hp_prob : IsProbDist p := isProbDist_iff.mpr ⟨fun i ↦ (hl0 i).trans (hlp i), by
      rw [← sum_clusterMatrix_mulVec hpart p, clusterMatrix_mulVec_eq_aggDiscreteProb, hagg]
      exact hpTilde_prob.sum_eq_one⟩
    exact ⟨p, mem_boxAmbiguitySet_iff.mpr ⟨hp_prob, hlp, hpu⟩, hagg⟩

/-! ### 3. Row-Space Orthogonal Projection and $\ell^2$ Operator-Norm Bound -/

section RowProjectionNorm

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (w : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma mulVec_transpose_ne_zero_of_surjective {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : Function.Surjective A.mulVecLin) {y : m → ℝ} (hy : y ≠ 0) :
    Aᵀ *ᵥ y ≠ 0 := by
  obtain ⟨z, hz⟩ := hA y
  rw [Matrix.mulVecLin_apply] at hz
  intro hzero
  have hdot : y ⬝ᵥ y = 0 := by
    calc y ⬝ᵥ y = (A *ᵥ z) ⬝ᵥ y := by rw [hz]
      _ = z ⬝ᵥ (Aᵀ *ᵥ y) := mulVec_dotProduct_eq A z y
      _ = 0 := by rw [hzero, dotProduct_zero]
  apply hy; ext i
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ y j * y j := fun j _ ↦ mul_self_nonneg (y j)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot i (Finset.mem_univ i))

/-- If `A : Matrix m n ℝ` has full row rank, then `A * Aᵀ` is symmetric positive definite. -/
theorem posDef_mul_transpose_of_surjective {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hA : Function.Surjective A.mulVecLin) :
    (A * Aᵀ).PosDef := by
  cases nonempty_fintype m
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose], fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hrew : x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_eq]
  rw [hrew]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (mulVec_transpose_ne_zero_of_surjective hA hx)
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

section DecidableRow

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Orthogonal projection matrix $A^\top (A A^\top)^{-1} A$ onto the row space of `A`. -/
noncomputable def rowProjMatrix (A : Matrix m n ℝ) : Matrix n n ℝ :=
  Aᵀ * (A * Aᵀ)⁻¹ * A

/-- Definitional expansion of `rowProjMatrix`. -/
lemma rowProjMatrix_def (A : Matrix m n ℝ) : rowProjMatrix A = Aᵀ * (A * Aᵀ)⁻¹ * A := rfl

/-- Symmetry of `rowProjMatrix A` for every matrix `A`. -/
@[simp, grind =]
theorem rowProjMatrix_transpose (A : Matrix m n ℝ) : (rowProjMatrix A)ᵀ = rowProjMatrix A := by
  rw [rowProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- For full-row-rank `A`, `A * rowProjMatrix A = A`. -/
theorem mul_rowProjMatrix {A : Matrix m n ℝ} (hA : Function.Surjective A.mulVecLin) :
    A * rowProjMatrix A = A := by
  let _ : Invertible (A * Aᵀ) := (posDef_mul_transpose_of_surjective hA).isUnit.invertible
  rw [rowProjMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show A * Aᵀ * (A * Aᵀ)⁻¹ = 1 from Matrix.mul_inv_of_invertible (A * Aᵀ), Matrix.one_mul]

/-- For full-row-rank `A`, `rowProjMatrix A` is idempotent. -/
theorem rowProjMatrix_mul_self {A : Matrix m n ℝ} (hA : Function.Surjective A.mulVecLin) :
    rowProjMatrix A * rowProjMatrix A = rowProjMatrix A := by
  calc rowProjMatrix A * rowProjMatrix A
      = Aᵀ * (A * Aᵀ)⁻¹ * (A * rowProjMatrix A) := by
          rw [rowProjMatrix_def]; simp only [Matrix.mul_assoc]
    _ = rowProjMatrix A := by rw [mul_rowProjMatrix hA, rowProjMatrix_def]

/-- Orthogonal projection contraction `‖(rowProjMatrix A).toEuclideanLin x‖ ≤ ‖x‖`. -/
theorem norm_toEuclideanLin_rowProjMatrix_le [DecidableEq n] {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) (x : EuclideanSpace ℝ n) :
    ‖(rowProjMatrix A).toEuclideanLin x‖ ≤ ‖x‖ := by
  let P := rowProjMatrix A
  let u : EuclideanSpace ℝ n := P.toEuclideanLin x
  let v : EuclideanSpace ℝ n := x - u
  have hPP : Pᵀ * P = P := by rw [rowProjMatrix_transpose, rowProjMatrix_mul_self hA]
  have hinner : ⟪u, u⟫_ℝ = x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
    rw [real_inner_self_eq_norm_sq, ← Matrix.inner_transpose_mul_self_toEuclideanLin P x, hPP,
      Matrix.inner_toEuclideanLin_eq_dotProduct]
  have horth : ⟪u, v⟫_ℝ = 0 := by
    change ⟪P.toEuclideanLin x, x - u⟫_ℝ = 0
    rw [inner_sub_right, real_inner_comm x (P.toEuclideanLin x),
      Matrix.inner_toEuclideanLin_eq_dotProduct, hinner, sub_self]
  have hpyth : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [← add_sub_cancel u x, norm_add_sq_real u v, horth, mul_zero, add_zero]
  have habs := sq_le_sq.mp (by linarith [sq_nonneg ‖v‖] : ‖u‖ ^ 2 ≤ ‖x‖ ^ 2)
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg x)] at habs

/-- Euclidean $\ell^2$ operator-norm bound `‖rowProjMatrix A‖ ≤ 1`. -/
theorem l2_opNorm_rowProjMatrix_le_one [DecidableEq n] {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) :
    ‖rowProjMatrix A‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_toEuclideanLin_rowProjMatrix_le hA x

/-- Explicit matrix formula `‖Aᵀ * (A * Aᵀ)⁻¹ * A‖ ≤ 1` for full-row-rank `A`. -/
theorem l2_opNorm_transpose_mul_inv_mul_le_one [DecidableEq n] {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) :
    ‖Aᵀ * (A * Aᵀ)⁻¹ * A‖ ≤ 1 :=
  l2_opNorm_rowProjMatrix_le_one hA

/-- When `m` is nonempty and `A` has full row rank, `‖rowProjMatrix A‖ = 1`. -/
theorem l2_opNorm_rowProjMatrix_eq_one [DecidableEq n] [Nonempty m] {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) :
    ‖rowProjMatrix A‖ = 1 := by
  refine le_antisymm (l2_opNorm_rowProjMatrix_le_one hA) ?_
  let _ : Invertible (A * Aᵀ) := (posDef_mul_transpose_of_surjective hA).isUnit.invertible
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let e : m → ℝ := (Pi.single i₀ (1 : ℝ) : m → ℝ)
  have he_ne : e ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 i₀; simp [e] at h1
  let y : n → ℝ := Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ e)
  have hAy : A *ᵥ y = e := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ he_ne (by rw [← hAy, hy0, Matrix.mulVec_zero])
  have hPy : rowProjMatrix A *ᵥ y = y := by
    rw [rowProjMatrix_def, ← Matrix.mulVec_mulVec, hAy, ← Matrix.mulVec_mulVec]
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 y
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun hx0 ↦ hy_ne (congrArg WithLp.ofLp hx0))
  have hTx : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (rowProjMatrix A)) x = x := by
    ext j; exact congrFun hPy j
  have hle := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (rowProjMatrix A)).le_opNorm x
  rw [hTx, Matrix.l2_opNorm_toEuclideanCLM] at hle
  exact (le_mul_iff_one_le_left hx_pos).mp hle

end DecidableRow

end RowProjectionNorm

/-! ### 4. Full-Row-Rank Linear Images of Spheres and Ellipsoids -/

section EllipsoidTransformation

/-- Coordinate ellipsoid $\{x \in \mathbb{R}^n : (x - x_0)^\top S^{-1} (x - x_0) \le r^2\}$
centered at `x₀` with shape matrix `S` and radius parameter `r`. -/
noncomputable def coordEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    (x₀ : n → ℝ) (S : Matrix n n ℝ) (r : ℝ) : Set (n → ℝ) :=
  {x | (x - x₀) ⬝ᵥ S⁻¹ *ᵥ (x - x₀) ≤ r ^ 2}

/-- Definitional expansion of `coordEllipsoid`. -/
lemma coordEllipsoid_def {n : Type*} [Fintype n] [DecidableEq n]
    (x₀ : n → ℝ) (S : Matrix n n ℝ) (r : ℝ) :
    coordEllipsoid x₀ S r = {x | (x - x₀) ⬝ᵥ S⁻¹ *ᵥ (x - x₀) ≤ r ^ 2} := rfl

/-- Membership characterization for `coordEllipsoid`. -/
@[simp, grind =]
lemma mem_coordEllipsoid_iff {n : Type*} [Fintype n] [DecidableEq n]
    {x₀ x : n → ℝ} {S : Matrix n n ℝ} {r : ℝ} :
    x ∈ coordEllipsoid x₀ S r ↔ (x - x₀) ⬝ᵥ S⁻¹ *ᵥ (x - x₀) ≤ r ^ 2 := Iff.rfl

/-- Unit-radius bridge between `coordEllipsoid` and `Matrix.quadraticEllipsoid`. -/
theorem mem_coordEllipsoid_one_iff_mem_quadraticEllipsoid {n : Type*} [Fintype n] [DecidableEq n]
    {x₀ x : n → ℝ} {S : Matrix n n ℝ} :
    x ∈ coordEllipsoid x₀ S 1 ↔
      WithLp.toLp 2 x ∈ Matrix.quadraticEllipsoid (WithLp.toLp 2 x₀) S := by
  rw [mem_coordEllipsoid_iff, one_pow, Matrix.mem_quadraticEllipsoid_iff_dotProduct]; rfl

/-- Image of a centered Euclidean ball $\{x : x^\top x \le \varepsilon^2\}$ under a full-row-rank
matrix `A` is `coordEllipsoid 0 (A * Aᵀ) ε`. -/
theorem image_sphere_eq_coordEllipsoid {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℝ} (hA : Function.Surjective A.mulVecLin) (ε : ℝ) :
    (fun x ↦ A *ᵥ x) '' {x : n → ℝ | x ⬝ᵥ x ≤ ε ^ 2} = coordEllipsoid 0 (A * Aᵀ) ε := by
  classical
  let _ : Invertible (A * Aᵀ) := (posDef_mul_transpose_of_surjective hA).isUnit.invertible
  ext y
  rw [Set.mem_image, mem_coordEllipsoid_iff, sub_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hrew : (A *ᵥ x) ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ x)) = x ⬝ᵥ (rowProjMatrix A *ᵥ x) := by
      rw [mulVec_dotProduct_eq, rowProjMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hu_sq : ‖u‖ * ‖u‖ = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_mul_norm]
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    have hcs : x ⬝ᵥ (rowProjMatrix A *ᵥ x) ≤ x ⬝ᵥ x := by
      rw [← Matrix.inner_toEuclideanLin_eq_dotProduct (rowProjMatrix A) u u, ← hu_sq]
      exact (real_inner_le_norm u _).trans
        (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_rowProjMatrix_le hA u) (norm_nonneg u))
    exact (hrew ▸ hcs).trans hx
  · intro hy
    let x : n → ℝ := Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y)
    have hAx : A *ᵥ x = y := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
        Matrix.one_mulVec]
    refine ⟨x, ?_, hAx⟩
    have hsymm : ((A * Aᵀ)⁻¹)ᵀ = (A * Aᵀ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hxx : x ⬝ᵥ x = y ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ y) := by
      dsimp only [x]
      rw [mulVec_dotProduct_eq, Matrix.transpose_transpose, hAx, mulVec_dotProduct_eq, hsymm]
    exact hxx.le.trans hy

/-- Congruence of a positive-definite matrix `S` by a full-row-rank matrix `A` produces a
positive-definite matrix `A * S * Aᵀ`. -/
theorem posDef_conj_of_surjective {m n : Type*} [Finite m] [Fintype n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) :
    (A * S * Aᵀ).PosDef := by
  cases nonempty_fintype m
  have hSsymm : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hSsymm, Matrix.mul_assoc], fun y hy ↦ ?_⟩
  simp only [star_trivial]
  have hrew : y ⬝ᵥ ((A * S * Aᵀ) *ᵥ y) = star (Aᵀ *ᵥ y) ⬝ᵥ (S *ᵥ (Aᵀ *ᵥ y)) := by
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]
  rw [hrew]
  exact hS.dotProduct_mulVec_pos (mulVec_transpose_ne_zero_of_surjective hA hy)

private lemma mulVec_minNorm_step {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) (v : m → ℝ) :
    A *ᵥ (S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v))) = v := by
  let _ : Invertible (A * S * Aᵀ) := (posDef_conj_of_surjective hS hA).isUnit.invertible
  calc A *ᵥ (S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v)))
      = ((A * S * Aᵀ) * (A * S * Aᵀ)⁻¹) *ᵥ v := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (1 : Matrix m m ℝ) *ᵥ v := by rw [Matrix.mul_inv_of_invertible]
    _ = v := Matrix.one_mulVec v

private lemma quadForm_minNorm_step {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) (v : m → ℝ) :
    let w := S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v))
    w ⬝ᵥ (S⁻¹ *ᵥ w) = v ⬝ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v) := by
  let _ : Invertible S := hS.isUnit.invertible
  intro w
  have hSinvw : S⁻¹ *ᵥ w = Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v) := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  rw [hSinvw, dotProduct_comm, mulVec_dotProduct_eq, Matrix.transpose_transpose,
    mulVec_minNorm_step hS hA v, dotProduct_comm]

private lemma quadForm_conj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix m n ℝ}
    (hA : Function.Surjective A.mulVecLin) (u : n → ℝ) :
    (A *ᵥ u) ⬝ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (S⁻¹ *ᵥ u) := by
  let _ : Invertible S := hS.isUnit.invertible
  have hSinv_pd : S⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hSinv_pd.isHermitian).eq
  let v : m → ℝ := A *ᵥ u
  let w : n → ℝ := S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v))
  have hSinvw : S⁻¹ *ᵥ w = Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v) := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have huw : u ⬝ᵥ (S⁻¹ *ᵥ w) = v ⬝ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v) := by
    rw [hSinvw, dotProduct_comm, mulVec_dotProduct_eq, Matrix.transpose_transpose, dotProduct_comm]
  have hwu : w ⬝ᵥ (S⁻¹ *ᵥ u) = v ⬝ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v) := by
    rw [dotProduct_comm, mulVec_dotProduct_eq, hSinv_symm, huw]
  have hww : w ⬝ᵥ (S⁻¹ *ᵥ w) = v ⬝ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v) := quadForm_minNorm_step hS hA v
  have hnonneg : 0 ≤ (u - w) ⬝ᵥ (S⁻¹ *ᵥ (u - w)) := by
    simpa only [star_trivial] using hSinv_pd.posSemidef.dotProduct_mulVec_nonneg (u - w)
  have hexp : (u - w) ⬝ᵥ (S⁻¹ *ᵥ (u - w)) =
      u ⬝ᵥ (S⁻¹ *ᵥ u) - v ⬝ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ v) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, huw, hwu, hww]; ring
  linarith

/-- Image of a general positive-definite ellipsoid `coordEllipsoid x₀ S ε` under a full-row-rank
matrix `A` is `coordEllipsoid (A *ᵥ x₀) (A * S * Aᵀ) ε`. -/
theorem image_coordEllipsoid_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosDef)
    {A : Matrix m n ℝ} (hA : Function.Surjective A.mulVecLin) (x₀ : n → ℝ) (ε : ℝ) :
    (fun x ↦ A *ᵥ x) '' coordEllipsoid x₀ S ε = coordEllipsoid (A *ᵥ x₀) (A * S * Aᵀ) ε := by
  ext y
  rw [Set.mem_image, mem_coordEllipsoid_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_coordEllipsoid_iff] at hx; rw [← Matrix.mulVec_sub]
    exact (quadForm_conj_le hS hA (x - x₀)).trans hx
  · intro hy
    refine ⟨x₀ + S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ (y - A *ᵥ x₀))), ?_, ?_⟩
    · rw [mem_coordEllipsoid_iff, add_sub_cancel_left]
      exact (quadForm_minNorm_step hS hA (y - A *ᵥ x₀)).le.trans hy
    · rw [Matrix.mulVec_add, mulVec_minNorm_step hS hA (y - A *ᵥ x₀), add_sub_cancel]

end EllipsoidTransformation

/-! ### 5. Ellipsoidal Ambiguity Reduction, Exactness Conditions, and Counterexample -/

section EllipsoidalReduction

/-- Ellipsoidal ambiguity set on the probability simplex
$\mathcal{P} = \{p \in [0, 1]^{|\mathcal{S}|} : (p - p^0)^\top \Sigma^{-1} (p - p^0) \le r^2,\
\sum_i p_i = 1\}$. -/
noncomputable def ellipsoidalAmbiguitySet {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p₀ : κ → ℝ) (S : Matrix κ κ ℝ) (r : ℝ) : Set (κ → ℝ) :=
  {p | IsProbDist p ∧ (p - p₀) ⬝ᵥ S⁻¹ *ᵥ (p - p₀) ≤ r ^ 2}

/-- Definitional expansion of `ellipsoidalAmbiguitySet`. -/
lemma ellipsoidalAmbiguitySet_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p₀ : κ → ℝ) (S : Matrix κ κ ℝ) (r : ℝ) :
    ellipsoidalAmbiguitySet p₀ S r =
      {p | IsProbDist p ∧ (p - p₀) ⬝ᵥ S⁻¹ *ᵥ (p - p₀) ≤ r ^ 2} := rfl

/-- Membership characterization for `ellipsoidalAmbiguitySet`. -/
@[simp, grind =]
lemma mem_ellipsoidalAmbiguitySet_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p₀ p : κ → ℝ} {S : Matrix κ κ ℝ} {r : ℝ} :
    p ∈ ellipsoidalAmbiguitySet p₀ S r ↔
      IsProbDist p ∧ (p - p₀) ⬝ᵥ S⁻¹ *ᵥ (p - p₀) ≤ r ^ 2 := Iff.rfl

/-- Explicit $[0, 1]^{|\mathcal{S}|}$ coordinate characterization of `ellipsoidalAmbiguitySet`. -/
theorem mem_ellipsoidalAmbiguitySet_iff_mem_Icc {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p₀ p : κ → ℝ} {S : Matrix κ κ ℝ} {r : ℝ} :
    p ∈ ellipsoidalAmbiguitySet p₀ S r ↔
      (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧
        (p - p₀) ⬝ᵥ S⁻¹ *ᵥ (p - p₀) ≤ r ^ 2 ∧ ∑ i, p i = 1 := by
  rw [mem_ellipsoidalAmbiguitySet_iff]
  exact ⟨fun ⟨hp, hq⟩ ↦ ⟨fun i ↦ hp.mem_Icc i, hq, hp.sum_eq_one⟩,
    fun ⟨hIcc, hq, hsum⟩ ↦ ⟨isProbDist_iff.mpr ⟨fun i ↦ (hIcc i).1, hsum⟩, hq⟩⟩

section GeneralPartition

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq κ] [DecidableEq J]

/-- Universal outer-approximation inclusion for ellipsoidal ambiguity reduction. -/
theorem reducedDiscreteAmbiguitySet_ellipsoidal_subset {part : J → Set κ}
    (hpart : IsIndexedPartition Set.univ part) (hne : ∀ j : J, (part j).Nonempty)
    {S : Matrix κ κ ℝ} (hS : S.PosDef) (p₀ : κ → ℝ) (r : ℝ) :
    reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part ⊆
      ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
        (clusterMatrix part * S * (clusterMatrix part)ᵀ) r := by
  rintro pTilde ⟨p, hp, rfl⟩
  rw [mem_ellipsoidalAmbiguitySet_iff] at hp ⊢
  refine ⟨isProbDist_aggDiscreteProb hpart hp.1, ?_⟩
  rw [← clusterMatrix_mulVec_eq_aggDiscreteProb]
  have hmem : clusterMatrix part *ᵥ p ∈
      (fun x ↦ clusterMatrix part *ᵥ x) '' coordEllipsoid p₀ S r := ⟨p, hp.2, rfl⟩
  rwa [image_coordEllipsoid_eq hS (surjective_clusterMatrix_mulVecLin hpart hne) p₀ r,
    mem_coordEllipsoid_iff] at hmem

/-- Exact equality for ellipsoidal ambiguity reduction when the minimum-$S^{-1}$-norm preimage
$p^0 + S A^\top (A S A^\top)^{-1} (\tilde{p} - A p^0)$ is coordinatewise nonnegative for every
$\tilde{p}$ in the reduced ellipsoidal simplex set. -/
theorem reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_nonneg_preimage {part : J → Set κ}
    (hpart : IsIndexedPartition Set.univ part) (hne : ∀ j : J, (part j).Nonempty)
    {S : Matrix κ κ ℝ} (hS : S.PosDef) {p₀ : κ → ℝ} {r : ℝ}
    (hnonneg : ∀ pTilde ∈ ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
      (clusterMatrix part * S * (clusterMatrix part)ᵀ) r,
      0 ≤ p₀ + S *ᵥ ((clusterMatrix part)ᵀ *ᵥ
        ((clusterMatrix part * S * (clusterMatrix part)ᵀ)⁻¹ *ᵥ
          (pTilde - clusterMatrix part *ᵥ p₀)))) :
    reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part =
      ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
        (clusterMatrix part * S * (clusterMatrix part)ᵀ) r := by
  refine Subset.antisymm (reducedDiscreteAmbiguitySet_ellipsoidal_subset hpart hne hS p₀ r) ?_
  intro pTilde hpTilde
  let A := clusterMatrix part
  have hAsurj := surjective_clusterMatrix_mulVecLin hpart hne
  let p : κ → ℝ := p₀ + S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ (pTilde - A *ᵥ p₀)))
  have hp0 : 0 ≤ p := hnonneg pTilde hpTilde
  rw [mem_ellipsoidalAmbiguitySet_iff] at hpTilde
  have hAp : A *ᵥ p = pTilde := by
    dsimp only [p]
    rw [Matrix.mulVec_add, mulVec_minNorm_step hS hAsurj (pTilde - A *ᵥ p₀), add_sub_cancel]
  have hsum : ∑ i : κ, p i = 1 := by
    rw [← sum_clusterMatrix_mulVec hpart p]
    change ∑ j : J, (A *ᵥ p) j = 1
    rw [hAp, hpTilde.1.sum_eq_one]
  have hp_ell : (p - p₀) ⬝ᵥ S⁻¹ *ᵥ (p - p₀) ≤ r ^ 2 := by
    dsimp only [p]; rw [add_sub_cancel_left]
    exact (quadForm_minNorm_step hS hAsurj (pTilde - A *ᵥ p₀)).le.trans hpTilde.2
  refine mem_reducedDiscreteAmbiguitySet_iff.mpr
    ⟨p, mem_ellipsoidalAmbiguitySet_iff.mpr ⟨isProbDist_iff.mpr ⟨hp0, hsum⟩, hp_ell⟩, ?_⟩
  rwa [← clusterMatrix_mulVec_eq_aggDiscreteProb]

private lemma sq_apply_le_diag_mul_quadForm_inv {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (u : κ → ℝ) (i : κ) :
    (u i) ^ 2 ≤ S i i * (u ⬝ᵥ S⁻¹ *ᵥ u) := by
  let _ : Invertible S := hS.isUnit.invertible
  have hSinv_pd : S⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hSinv_pd.isHermitian).eq
  let e : κ → ℝ := (Pi.single i (1 : ℝ) : κ → ℝ)
  have he_ne : e ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 i; simp [e] at h1
  have hdiag_pos : 0 < S i i := by simpa [e] using hS.dotProduct_mulVec_pos he_ne
  let w : κ → ℝ := S *ᵥ e
  have hSinvw : S⁻¹ *ᵥ w = e := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have huw : u ⬝ᵥ (S⁻¹ *ᵥ w) = u i := by rw [hSinvw]; simp [e]
  have hwu : w ⬝ᵥ (S⁻¹ *ᵥ u) = u i := by rw [dotProduct_comm, mulVec_dotProduct_eq, hSinv_symm, huw]
  have hww : w ⬝ᵥ (S⁻¹ *ᵥ w) = S i i := by rw [hSinvw]; simp [w, e]
  let t : ℝ := u i / S i i
  have hnonneg : 0 ≤ (u - t • w) ⬝ᵥ (S⁻¹ *ᵥ (u - t • w)) := by
    simpa only [star_trivial] using hSinv_pd.posSemidef.dotProduct_mulVec_nonneg (u - t • w)
  have hexp : (u - t • w) ⬝ᵥ (S⁻¹ *ᵥ (u - t • w)) =
      u ⬝ᵥ (S⁻¹ *ᵥ u) - 2 * t * u i + t ^ 2 * S i i := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, huw, hwu, hww]; ring
  have hmul := mul_nonneg hdiag_pos.le (hexp ▸ hnonneg)
  have hident : S i i * (u ⬝ᵥ (S⁻¹ *ᵥ u) - 2 * t * u i + t ^ 2 * S i i) =
      S i i * (u ⬝ᵥ (S⁻¹ *ᵥ u)) - (u i) ^ 2 := by dsimp only [t]; field_simp [hdiag_pos.ne']; ring
  linarith

/-- Explicit small-radius sufficient condition for exact ellipsoidal ambiguity reduction: if
$0 \le p^0$ and $S_{ii} r^2 \le (p^0_i)^2$ for every scenario $i$, exact equality holds. -/
theorem reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_radius_sq_le {part : J → Set κ}
    (hpart : IsIndexedPartition Set.univ part) (hne : ∀ j : J, (part j).Nonempty)
    {S : Matrix κ κ ℝ} (hS : S.PosDef) {p₀ : κ → ℝ} (hp₀ : 0 ≤ p₀) {r : ℝ}
    (hr : ∀ i : κ, S i i * r ^ 2 ≤ (p₀ i) ^ 2) :
    reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part =
      ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
        (clusterMatrix part * S * (clusterMatrix part)ᵀ) r := by
  refine reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_nonneg_preimage hpart hne hS ?_
  intro pTilde hpTilde i
  let A := clusterMatrix part
  have hAsurj := surjective_clusterMatrix_mulVecLin hpart hne
  let p : κ → ℝ := p₀ + S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ (pTilde - A *ᵥ p₀)))
  change 0 ≤ p i
  rw [mem_ellipsoidalAmbiguitySet_iff] at hpTilde
  have hp_ell : (p - p₀) ⬝ᵥ S⁻¹ *ᵥ (p - p₀) ≤ r ^ 2 := by
    dsimp only [p]; rw [add_sub_cancel_left]
    exact (quadForm_minNorm_step hS hAsurj (pTilde - A *ᵥ p₀)).le.trans hpTilde.2
  have hdiag_nn : 0 ≤ S i i := by
    simpa using hS.posSemidef.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) : κ → ℝ)
  have hsq : (p i - p₀ i) ^ 2 ≤ (p₀ i) ^ 2 :=
    (sq_apply_le_diag_mul_quadForm_inv hS (p - p₀) i).trans
      ((mul_le_mul_of_nonneg_left hp_ell hdiag_nn).trans (hr i))
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (hp₀ i : 0 ≤ p₀ i)] at habs
  linarith [(abs_le.mp habs).1]

end GeneralPartition

/-- Explicit rational counterexample showing strict outer inclusion for ellipsoidal ambiguity
reduction when the ambient ellipsoid extends outside $\mathbb{R}^{|\mathcal{S}|}_+$:
on `κ = Fin 3`, `J = Fin 2`,
partition $\{\{0, 1\}, \{2\}\}$, $S = I_3$, $p^0 = (1/10, 5/10, 4/10)$, and $r = 3/4$, both
$\tilde{p} = (0, 1)$ ($27/50 \le 9/16 < 31/50$) and strictly positive $\tilde{p}' = (1/100, 99/100)$
belong to `ellipsoidalAmbiguitySet (A *ᵥ p₀) (A * S * Aᵀ) r` while neither lies in
`reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part`. -/
theorem exists_ellipsoidalAmbiguitySet_strict_subset :
    ∃ (part : Fin 2 → Set (Fin 3)) (p₀ : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
      (r : ℝ) (pTilde pTildePos : Fin 2 → ℝ),
      IsIndexedPartition Set.univ part ∧ (∀ j, (part j).Nonempty) ∧ S.PosDef ∧
      IsProbDist p₀ ∧ IsStrictlyPosVec p₀ ∧ 0 < r ∧
      pTilde ∈ ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
        (clusterMatrix part * S * (clusterMatrix part)ᵀ) r ∧
      pTilde ∉ reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part ∧
      IsStrictlyPosVec pTildePos ∧
      pTildePos ∈ ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
        (clusterMatrix part * S * (clusterMatrix part)ᵀ) r ∧
      pTildePos ∉ reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part ∧
      reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part ⊂
        ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
          (clusterMatrix part * S * (clusterMatrix part)ᵀ) r := by
  let part : Fin 2 → Set (Fin 3) := ![({0, 1} : Set (Fin 3)), ({2} : Set (Fin 3))]
  let p₀ : Fin 3 → ℝ := ![1 / 10, 5 / 10, 4 / 10]
  let S : Matrix (Fin 3) (Fin 3) ℝ := 1
  let r : ℝ := 3 / 4
  let pTilde : Fin 2 → ℝ := ![0, 1]
  let pTildePos : Fin 2 → ℝ := ![1 / 100, 99 / 100]
  have hpart : IsIndexedPartition Set.univ part := by
    rw [isIndexedPartition_iff]
    refine ⟨?_, fun j₁ j₂ hjne ↦ Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_⟩
    · ext i; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases i <;> [exact ⟨0, by simp [part]⟩; exact ⟨0, by simp [part]⟩;
        exact ⟨1, by simp [part]⟩]
    · fin_cases j₁ <;> fin_cases j₂
      · exact hjne rfl
      · fin_cases i <;> simp [part] at hi₁ hi₂
      · fin_cases i <;> simp [part] at hi₁ hi₂
      · exact hjne rfl
  have hne : ∀ j : Fin 2, (part j).Nonempty := fun j ↦ by
    fin_cases j <;> [exact ⟨0, by simp [part]⟩; exact ⟨2, by simp [part]⟩]
  have hS : S.PosDef := Matrix.PosDef.one
  have hp₀_pos : IsStrictlyPosVec p₀ :=
    isStrictlyPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [p₀]
  have hp₀_prob : IsProbDist p₀ :=
    isProbDist_iff.mpr ⟨fun i ↦ (hp₀_pos i).le, by norm_num [Fin.sum_univ_three, p₀]⟩
  have hInd_val : ∀ j i, (part j).indicator (1 : Fin 3 → ℝ) i =
      if (j = 0 ∧ (i = 0 ∨ i = 1)) ∨ (j = 1 ∧ i = 2) then 1 else 0 := by
    intro j i; fin_cases j <;> fin_cases i <;> simp [part]
  have hAp₀ : clusterMatrix part *ᵥ p₀ = ![3 / 5, 2 / 5] := by
    ext j
    fin_cases j <;>
      norm_num [clusterMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hInd_val, p₀]
  have hStilde : clusterMatrix part * S * (clusterMatrix part)ᵀ = Matrix.diagonal ![2, 1] := by
    ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num [S, clusterMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, hInd_val]
  have hStilde_inv : (Matrix.diagonal ![(2 : ℝ), 1])⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    refine Matrix.inv_eq_right_inv (Matrix.ext fun j₁ j₂ ↦ ?_)
    fin_cases j₁ <;> fin_cases j₂ <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have notMem_of_le : ∀ q : Fin 2 → ℝ, q 0 ≤ 1 / 100 → 99 / 100 ≤ q 1 →
      q ∉ reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part := by
    rintro q hq0 hq1 ⟨p, hp, hagg⟩
    rw [mem_ellipsoidalAmbiguitySet_iff] at hp
    have hp0_nn : 0 ≤ p 0 := hp.1.nonneg 0
    have hagg0 : p 0 + p 1 = q 0 := by
      simpa [aggDiscreteProb_apply, Fin.sum_univ_three, part] using congrFun hagg 0
    have hagg1 : p 2 = q 1 := by
      simpa [aggDiscreteProb_apply, Fin.sum_univ_three, part] using congrFun hagg 1
    have hquad := hp.2
    have hSinv : S⁻¹ = 1 := inv_one
    rw [hSinv, Matrix.one_mulVec] at hquad
    norm_num [dotProduct, Fin.sum_univ_three, p₀, r] at hquad
    nlinarith [sq_nonneg (p 0 - 1 / 10)]
  have hpTilde_mem : pTilde ∈ ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
      (clusterMatrix part * S * (clusterMatrix part)ᵀ) r := by
    rw [mem_ellipsoidalAmbiguitySet_iff, hAp₀, hStilde, hStilde_inv, isProbDist_iff]
    refine ⟨⟨fun j ↦ by fin_cases j <;> norm_num [pTilde], by norm_num [Fin.sum_univ_two, pTilde]⟩,
      ?_⟩
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pTilde, r]
  have hpTilde_notMem :
      pTilde ∉ reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part :=
    notMem_of_le pTilde (by norm_num [pTilde]) (by norm_num [pTilde])
  have hpTildePos_pos : IsStrictlyPosVec pTildePos :=
    isStrictlyPosVec_iff.mpr fun j ↦ by fin_cases j <;> norm_num [pTildePos]
  have hpTildePos_mem : pTildePos ∈ ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
      (clusterMatrix part * S * (clusterMatrix part)ᵀ) r := by
    rw [mem_ellipsoidalAmbiguitySet_iff, hAp₀, hStilde, hStilde_inv, isProbDist_iff]
    refine ⟨⟨fun j ↦ (hpTildePos_pos j).le, by norm_num [Fin.sum_univ_two, pTildePos]⟩, ?_⟩
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pTildePos, r]
  have hpTildePos_notMem :
      pTildePos ∉ reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part :=
    notMem_of_le pTildePos (by norm_num [pTildePos]) (by norm_num [pTildePos])
  have hssub : reducedDiscreteAmbiguitySet (ellipsoidalAmbiguitySet p₀ S r) part ⊂
      ellipsoidalAmbiguitySet (clusterMatrix part *ᵥ p₀)
        (clusterMatrix part * S * (clusterMatrix part)ᵀ) r :=
    Set.ssubset_iff_subset_ne.mpr
      ⟨reducedDiscreteAmbiguitySet_ellipsoidal_subset hpart hne hS p₀ r,
        fun hEq ↦ hpTilde_notMem (hEq ▸ hpTilde_mem)⟩
  exact ⟨part, p₀, S, r, pTilde, pTildePos, hpart, hne, hS, hp₀_prob, hp₀_pos, by norm_num [r],
    hpTilde_mem, hpTilde_notMem, hpTildePos_pos, hpTildePos_mem, hpTildePos_notMem, hssub⟩

end EllipsoidalReduction

end Papers.arxiv_2503_11484
