module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import PaperLib.Optimization.Conic.CopositiveSchur

/-!
# Exact Semidefinite Lifting of PSD-Bordered Copositive Matrices

This module formalizes Appendix B (Proposition 14) of
`arXiv:2504.16330v1`, proving via Frobenius conic duality that copositive matrices on `Unit ⊕ n`
with positive semidefinite `Sum.inr`-principal submatrix admit an exact semidefinite lifting using
`n` auxiliary border variables:

1. **Auxiliary proper cones and Minkowski-sum closedness**: `psdSubmatrixCone` ($\mathcal{R}_L$),
   `nonnegBorderCone` ($\mathcal{R}_R$), `copositivePsdSubmatrixCone` ($\mathcal{C}_L$), and
   `psdAddNonnegBorderCone` ($\mathcal{C}_R$) in `Matrix.SymmFrobenius (Unit ⊕ n)`, together with
   trace boundedness and sequential compactness establishing closedness of $\mathcal{C}_R$.
2. **Exact cone identity via Frobenius bipolarity**: dual-cone inclusion
   `innerDual_psdAddNonnegBorderCone_le_innerDual_copositivePsdSubmatrixCone` ($\mathcal{C}_R^* \le
   \mathcal{C}_L^*$) and the resulting exact cone identity
   `copositivePsdSubmatrixCone_eq_psdAddNonnegBorderCone` ($\mathcal{C}_L = \mathcal{C}_R$).
3. **Pointwise exact SDP liftings**: `sdp_exactness` (`prop:sdp-exactness`) and negated-border
   specialization `isCopositive_borderBlock_neg_iff_exists_ge_posSemidef`.
4. **Sharpness and non-vacuity `Fin 2` witnesses**: failure of SDP lifting when `X.PosSemidef` is
   relaxed to `X.IsSymmCopositive`
   (`exists_isCopositive_borderBlock_not_exists_le_posSemidef_fin_two`) and strict necessity of the
   auxiliary variable `y ≤ x` for PSD-bordered copositive matrices
   (`exists_isCopositive_borderBlock_not_posSemidef_of_posSemidef_fin_two`).

## Main declarations

* `Papers.arxiv_2504_16330.psdSubmatrixCone`, `Papers.arxiv_2504_16330.nonnegBorderCone`,
  `Papers.arxiv_2504_16330.copositivePsdSubmatrixCone`,
  `Papers.arxiv_2504_16330.psdAddNonnegBorderCone`,
  `Papers.arxiv_2504_16330.copositivePsdSubmatrixCone_eq_psdAddNonnegBorderCone`.
* `Papers.arxiv_2504_16330.sdp_exactness`,
  `Papers.arxiv_2504_16330.isCopositive_borderBlock_neg_iff_exists_ge_posSemidef`.
* `Papers.arxiv_2504_16330.exists_isCopositive_borderBlock_not_exists_le_posSemidef_fin_two`,
  `Papers.arxiv_2504_16330.exists_isCopositive_borderBlock_not_posSemidef_of_posSemidef_fin_two`.

## Source correspondence

Corresponds to `arXiv:2504.16330v1` (`main.tex`), Appendix B
(`\label{prop:sdp-exactness}`, lines 1368–1420).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix ProperCone
open scoped Pointwise

namespace Papers.arxiv_2504_16330

/-! ### Auxiliary proper cones and conic-duality proof of exact SDP lifting -/

section LiftingCones

/-- The closed convex cone $\mathcal{R}_L$ in `Matrix.SymmFrobenius (Unit ⊕ n)` of symmetric
matrices whose `Sum.inr`-principal `n × n` submatrix is positive semidefinite. -/
noncomputable def psdSubmatrixCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius (Unit ⊕ n)) where
  carrier := {M | (M.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.submatrix_add] at hA hB ⊢
    exact hA.add hB
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, Matrix.submatrix_zero]
    exact Matrix.PosSemidef.zero
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    change (((c : ℝ) • A).toMatrix.submatrix Sum.inr Sum.inr).PosSemidef
    rw [map_smul, Matrix.submatrix_smul]
    exact hA.smul c.2
  isClosed' := by
    have hcont : Continuous fun M : Matrix.SymmFrobenius (Unit ⊕ n) ↦
        M.toMatrix.submatrix Sum.inr Sum.inr := by
      have hlin : Continuous fun A : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ ↦
          A.submatrix Sum.inr Sum.inr :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply (Sum.inr j)).comp (continuous_apply (Sum.inr i))
      exact hlin.comp Matrix.SymmFrobenius.continuous_toMatrix
    exact isClosed_setOfPred_posSemidef.preimage hcont

/-- Definitional carrier equality for `psdSubmatrixCone n`. -/
lemma psdSubmatrixCone_def (n : Type*) [Fintype n] :
    (psdSubmatrixCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) =
      {M | (M.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef} := rfl

/-- Membership in `psdSubmatrixCone n` means positive semidefiniteness of the `Sum.inr`-principal
submatrix `M.toMatrix.submatrix Sum.inr Sum.inr`. -/
@[simp, grind =] lemma mem_psdSubmatrixCone_iff {n : Type*} [Fintype n]
    {M : Matrix.SymmFrobenius (Unit ⊕ n)} :
    M ∈ psdSubmatrixCone n ↔ (M.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef := .rfl

/-- The closed convex cone $\mathcal{R}_R$ in `Matrix.SymmFrobenius (Unit ⊕ n)` of symmetric
matrices of the form `[[0, uᵀ], [u, 0]]` with `u ≥ 0` entrywise. -/
noncomputable def nonnegBorderCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius (Unit ⊕ n)) where
  carrier := {M | M.toMatrix (.inl ()) (.inl ()) = 0 ∧
    (∀ i j, M.toMatrix (.inr i) (.inr j) = 0) ∧
    (∀ i, 0 ≤ M.toMatrix (.inr i) (.inl ()))}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at hA hB ⊢
    exact ⟨by rw [hA.1, hB.1, add_zero], fun i j ↦ by rw [hA.2.1 i j, hB.2.1 i j, add_zero],
      fun i ↦ add_nonneg (hA.2.2 i) (hB.2.2 i)⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, Matrix.zero_apply]
    exact ⟨trivial, fun _ _ ↦ trivial, fun _ ↦ le_rfl⟩
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    change ((c : ℝ) • A).toMatrix (Sum.inl ()) (Sum.inl ()) = 0 ∧
      (∀ i j, ((c : ℝ) • A).toMatrix (Sum.inr i) (Sum.inr j) = 0) ∧
      (∀ i, 0 ≤ ((c : ℝ) • A).toMatrix (Sum.inr i) (Sum.inl ()))
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
    exact ⟨by rw [hA.1, mul_zero], fun i j ↦ by rw [hA.2.1 i j, mul_zero],
      fun i ↦ mul_nonneg c.2 (hA.2.2 i)⟩
  isClosed' := by
    have h1 : IsClosed {M : Matrix.SymmFrobenius (Unit ⊕ n) |
        M.toMatrix (Sum.inl ()) (Sum.inl ()) = 0} :=
      isClosed_singleton.preimage
        (Matrix.SymmFrobenius.continuous_toMatrix_apply (Sum.inl ()) (Sum.inl ()))
    have h2 : IsClosed {M : Matrix.SymmFrobenius (Unit ⊕ n) |
        ∀ i j, M.toMatrix (.inr i) (.inr j) = 0} := by
      have heq : {M : Matrix.SymmFrobenius (Unit ⊕ n) |
            ∀ i j, M.toMatrix (.inr i) (.inr j) = 0} =
          ⋂ i : n, ⋂ j : n, {M | M.toMatrix (.inr i) (.inr j) = 0} := by
        ext M; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_singleton.preimage
          (Matrix.SymmFrobenius.continuous_toMatrix_apply (Sum.inr i) (Sum.inr j))
    have h3 : IsClosed {M : Matrix.SymmFrobenius (Unit ⊕ n) |
        ∀ i, 0 ≤ M.toMatrix (.inr i) (.inl ())} := by
      have heq : {M : Matrix.SymmFrobenius (Unit ⊕ n) |
            ∀ i, 0 ≤ M.toMatrix (.inr i) (.inl ())} =
          ⋂ i : n, {M | 0 ≤ M.toMatrix (.inr i) (.inl ())} := by
        ext M; simp
      rw [heq]
      exact isClosed_iInter fun i ↦
        isClosed_Ici.preimage
          (Matrix.SymmFrobenius.continuous_toMatrix_apply (Sum.inr i) (Sum.inl ()))
    simpa only [Set.ofPred_and] using h1.inter (h2.inter h3)

/-- Definitional carrier equality for `nonnegBorderCone n`. -/
lemma nonnegBorderCone_def (n : Type*) [Fintype n] :
    (nonnegBorderCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) =
      {M | M.toMatrix (.inl ()) (.inl ()) = 0 ∧
        (∀ i j, M.toMatrix (.inr i) (.inr j) = 0) ∧
        (∀ i, 0 ≤ M.toMatrix (.inr i) (.inl ()))} := rfl

/-- Membership in `nonnegBorderCone n` means vanishing of the `(inl, inl)` and `(inr, inr)` blocks
together with entrywise nonnegativity of the `(inr, inl)` border. -/
@[simp, grind =] lemma mem_nonnegBorderCone_iff {n : Type*} [Fintype n]
    {M : Matrix.SymmFrobenius (Unit ⊕ n)} :
    M ∈ nonnegBorderCone n ↔ M.toMatrix (.inl ()) (.inl ()) = 0 ∧
      (∀ i j, M.toMatrix (.inr i) (.inr j) = 0) ∧
      (∀ i, 0 ≤ M.toMatrix (.inr i) (.inl ())) := .rfl

/-- The intersection cone $\mathcal{C}_L = \mathcal{C}_+^{\mathrm{Unit} \oplus n} \cap
\mathcal{R}_L$ of copositive symmetric matrices on `Unit ⊕ n` with positive semidefinite
`Sum.inr`-principal submatrix. -/
noncomputable def copositivePsdSubmatrixCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius (Unit ⊕ n)) :=
  copositiveCone (Unit ⊕ n) ⊓ psdSubmatrixCone n

/-- Definitional equality for `copositivePsdSubmatrixCone n`. -/
lemma copositivePsdSubmatrixCone_def (n : Type*) [Fintype n] :
    copositivePsdSubmatrixCone n = copositiveCone (Unit ⊕ n) ⊓ psdSubmatrixCone n := rfl

/-- Membership in `copositivePsdSubmatrixCone n` means `M.toMatrix` is copositive and its
`Sum.inr`-principal submatrix is positive semidefinite. -/
@[simp, grind =] lemma mem_copositivePsdSubmatrixCone_iff {n : Type*} [Fintype n]
    {M : Matrix.SymmFrobenius (Unit ⊕ n)} :
    M ∈ copositivePsdSubmatrixCone n ↔
      M.toMatrix.IsCopositive ∧ (M.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef := .rfl

private lemma posSemidef_entry_sq_le_diag_mul_diag {α : Type*}
    {A : Matrix α α ℝ} (hA : A.PosSemidef) (a b : α) :
    (A a b) ^ 2 ≤ A a a * A b b := by
  have hsub : (A.submatrix ![a, b] ![a, b]).PosSemidef := hA.submatrix ![a, b]
  have hdet : 0 ≤ (A.submatrix ![a, b] ![a, b]).det := hsub.det_nonneg
  have hsymm : A b a = A a b :=
    (congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) b) a).symm
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at hdet
  linarith [sq (A a b)]

private lemma norm_le_trace_of_mem_psdCone {α : Type*} [Fintype α]
    {S : Matrix.SymmFrobenius α} (hS : S ∈ psdCone α) :
    ‖S‖ ≤ S.toMatrix.trace := by
  have htr_nn : 0 ≤ S.toMatrix.trace := (mem_psdCone_iff.mp hS).trace_nonneg
  have hsq : ‖S‖ ^ 2 ≤ S.toMatrix.trace ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.trace]
    calc ∑ i : α, ∑ j : α, S.toMatrix i j ^ 2
      _ ≤ ∑ i : α, ∑ j : α, S.toMatrix i i * S.toMatrix j j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            posSemidef_entry_sq_le_diag_mul_diag (mem_psdCone_iff.mp hS) i j
      _ = (∑ i : α, S.toMatrix.diag i) * (∑ j : α, S.toMatrix.diag j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : α, S.toMatrix.diag i) ^ 2 := (sq _).symm
  exact (sq_le_sq₀ (norm_nonneg S) htr_nn).mp hsq

private lemma isClosed_psdAddNonnegBorder (n : Type*) [Fintype n] :
    IsClosed ((psdCone (Unit ⊕ n) : Set (Matrix.SymmFrobenius (Unit ⊕ n))) +
      (nonnegBorderCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Mseq M hmem hlim
  have hdecomp : ∀ k : ℕ, ∃ S ∈ psdCone (Unit ⊕ n), ∃ R ∈ nonnegBorderCone n,
      S + R = Mseq k := fun k ↦ Set.mem_add.mp (hmem k)
  choose S hS R hR hSR using hdecomp
  have hR_tr : ∀ k : ℕ, (R k).toMatrix.trace = 0 := fun k ↦ by
    rw [Matrix.trace, Fintype.sum_sum_type]
    have hinl : ∑ u : Unit, (R k).toMatrix.diag (.inl u) = 0 := by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.diag_apply]
      exact (mem_nonnegBorderCone_iff.mp (hR k)).1
    have hinr : ∑ i : n, (R k).toMatrix.diag (.inr i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (mem_nonnegBorderCone_iff.mp (hR k)).2.1 i i
    rw [hinl, hinr, add_zero]
  have hS_tr : ∀ k : ℕ, (S k).toMatrix.trace = (Mseq k).toMatrix.trace := fun k ↦ by
    rw [← hSR k, map_add, Matrix.trace_add, hR_tr k, add_zero]
  have htr_cont : Continuous fun Z : Matrix.SymmFrobenius (Unit ⊕ n) ↦ Z.toMatrix.trace := by
    let trL : Matrix.SymmFrobenius (Unit ⊕ n) →ₗ[ℝ] ℝ :=
      (Matrix.traceLinearMap (Unit ⊕ n) ℝ ℝ).comp Matrix.SymmFrobenius.toMatrix
    exact LinearMap.continuous_of_finiteDimensional trL
  have htr_lim : Filter.Tendsto (fun k ↦ (Mseq k).toMatrix.trace) Filter.atTop
      (nhds M.toMatrix.trace) := (htr_cont.tendsto M).comp hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htr_lim 1 zero_lt_one
  let B : ℝ := max (|M.toMatrix.trace| + 1)
    (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun k ↦ (Mseq k).toMatrix.trace)
  have hS_ball : ∀ k : ℕ, S k ∈ Metric.closedBall (0 : Matrix.SymmFrobenius (Unit ⊕ n)) B := by
    intro k
    rw [mem_closedBall_zero_iff]
    refine (norm_le_trace_of_mem_psdCone (hS k)).trans ?_
    rw [hS_tr k]
    by_cases hk : k ≤ N
    · exact le_trans (Finset.le_sup' (fun m ↦ (Mseq m).toMatrix.trace)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (le_max_right _ _)
    · push Not at hk
      have hdist : dist ((Mseq k).toMatrix.trace) M.toMatrix.trace < 1 := hN k hk.le
      rw [Real.dist_eq] at hdist
      have hle : (Mseq k).toMatrix.trace ≤ |M.toMatrix.trace| + 1 := by
        linarith [(abs_lt.mp hdist).2, le_abs_self M.toMatrix.trace]
      exact le_trans hle (le_max_left _ _)
  obtain ⟨S₀, _, φ, hφ_mono, hS_lim⟩ :=
    (isCompact_closedBall (0 : Matrix.SymmFrobenius (Unit ⊕ n)) B).tendsto_subseq hS_ball
  have hS₀_mem : S₀ ∈ psdCone (Unit ⊕ n) :=
    (psdCone (Unit ⊕ n)).isClosed.mem_of_tendsto hS_lim
      (Filter.Eventually.of_forall fun k ↦ hS (φ k))
  have hR_lim : Filter.Tendsto (fun k ↦ R (φ k)) Filter.atTop (nhds (M - S₀)) := by
    have hReq : ∀ k, R (φ k) = Mseq (φ k) - S (φ k) := fun k ↦ by
      rw [← hSR (φ k), add_sub_cancel_left]
    simp_rw [hReq]
    exact (hlim.comp hφ_mono.tendsto_atTop).sub hS_lim
  have hR₀_mem : M - S₀ ∈ nonnegBorderCone n :=
    (nonnegBorderCone n).isClosed.mem_of_tendsto hR_lim
      (Filter.Eventually.of_forall fun k ↦ hR (φ k))
  exact Set.mem_add.mpr ⟨S₀, hS₀_mem, M - S₀, hR₀_mem, add_sub_cancel S₀ M⟩

/-- The Minkowski sum cone $\mathcal{C}_R = \mathbb{S}_+^{\mathrm{Unit} \oplus n} +
\mathcal{R}_R$ in `Matrix.SymmFrobenius (Unit ⊕ n)`. -/
noncomputable def psdAddNonnegBorderCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius (Unit ⊕ n)) where
  carrier := (psdCone (Unit ⊕ n) : Set (Matrix.SymmFrobenius (Unit ⊕ n))) +
    (nonnegBorderCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n)))
  add_mem' {A B} hA hB := by
    obtain ⟨S₁, hS₁, R₁, hR₁, rfl⟩ := Set.mem_add.mp hA
    obtain ⟨S₂, hS₂, R₂, hR₂, rfl⟩ := Set.mem_add.mp hB
    exact Set.mem_add.mpr ⟨S₁ + S₂, (psdCone (Unit ⊕ n)).add_mem hS₁ hS₂,
      R₁ + R₂, (nonnegBorderCone n).add_mem hR₁ hR₂, by abel⟩
  zero_mem' :=
    Set.mem_add.mpr ⟨0, (psdCone (Unit ⊕ n)).zero_mem, 0, (nonnegBorderCone n).zero_mem, zero_add 0⟩
  smul_mem' c {A} hA := by
    obtain ⟨S, hS, R, hR, rfl⟩ := Set.mem_add.mp hA
    change (c : ℝ) • (S + R) ∈ _
    rw [smul_add]
    exact Set.mem_add.mpr ⟨(c : ℝ) • S, (psdCone (Unit ⊕ n)).smul_mem hS c.2,
      (c : ℝ) • R, (nonnegBorderCone n).smul_mem hR c.2, rfl⟩
  isClosed' := by exact isClosed_psdAddNonnegBorder n

/-- Definitional carrier equality for `psdAddNonnegBorderCone n`. -/
lemma psdAddNonnegBorderCone_def (n : Type*) [Fintype n] :
    (psdAddNonnegBorderCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) =
      (psdCone (Unit ⊕ n) : Set (Matrix.SymmFrobenius (Unit ⊕ n))) +
        (nonnegBorderCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) := rfl

/-- Membership in `psdAddNonnegBorderCone n` means `M = S + R` with `S ∈ psdCone` and
`R ∈ nonnegBorderCone`. -/
@[simp, grind =] lemma mem_psdAddNonnegBorderCone_iff {n : Type*} [Fintype n]
    {M : Matrix.SymmFrobenius (Unit ⊕ n)} :
    M ∈ psdAddNonnegBorderCone n ↔
      ∃ S ∈ psdCone (Unit ⊕ n), ∃ R ∈ nonnegBorderCone n, S + R = M :=
  Set.mem_add

/-- Easy cone inclusion $\mathcal{C}_R \le \mathcal{C}_L$: every element of
`psdCone (Unit ⊕ n) + nonnegBorderCone n` lies in `copositivePsdSubmatrixCone n`. -/
theorem psdAddNonnegBorderCone_le_copositivePsdSubmatrixCone (n : Type*) [Fintype n] :
    psdAddNonnegBorderCone n ≤ copositivePsdSubmatrixCone n := by
  intro M hM
  obtain ⟨S, hS, R, hR, rfl⟩ := mem_psdAddNonnegBorderCone_iff.mp hM
  obtain ⟨hR0, hRinr, hRb⟩ := mem_nonnegBorderCone_iff.mp hR
  have hScop : S ∈ copositiveCone (Unit ⊕ n) := psdCone_le_copositiveCone (Unit ⊕ n) hS
  have hRcop : R ∈ copositiveCone (Unit ⊕ n) := by
    refine mem_copositiveCone_of_nonneg_entries fun a b ↦ ?_
    rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
    · exact hR0.ge
    · rw [R.toMatrix_apply_comm (.inl ()) (.inr j)]
      exact hRb j
    · exact hRb i
    · exact (hRinr i j).ge
  have hSub : ((S + R).toMatrix.submatrix Sum.inr Sum.inr).PosSemidef := by
    have heq : (S + R).toMatrix.submatrix Sum.inr Sum.inr =
        S.toMatrix.submatrix Sum.inr Sum.inr := by
      ext i j
      simp only [map_add, Matrix.submatrix_apply, Matrix.add_apply, hRinr i j, add_zero]
    rw [heq]
    exact (mem_psdCone_iff.mp hS).submatrix Sum.inr
  exact mem_copositivePsdSubmatrixCone_iff.mpr
    ⟨(copositiveCone (Unit ⊕ n)).add_mem hScop hRcop, hSub⟩

private lemma inner_nonneg_of_zero_border {n : Type*} [Fintype n]
    {M H : Matrix.SymmFrobenius (Unit ⊕ n)}
    (hM : (M.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef)
    (hH0 : H.toMatrix (.inl ()) (.inl ()) = 0)
    (hHv : ∀ i, H.toMatrix (.inr i) (.inl ()) = 0)
    (hHpsd : (H.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef) :
    0 ≤ inner ℝ M H := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fintype.sum_sum_type]
  have h_inl : ∑ u : Unit, ∑ b : Unit ⊕ n,
      M.toMatrix (.inl u) b * H.toMatrix (.inl u) b = 0 := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Fintype.sum_sum_type, hH0, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [H.toMatrix_apply_comm (.inl ()) (.inr j), hHv j, mul_zero]
  have h_inr : ∑ i : n, ∑ b : Unit ⊕ n, M.toMatrix (.inr i) b * H.toMatrix (.inr i) b =
      ∑ i : n, ∑ j : n, M.toMatrix (.inr i) (.inr j) * H.toMatrix (.inr i) (.inr j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hHv i, mul_zero,
      zero_add]
  rw [h_inl, zero_add, h_inr]
  have hMsym : (M.toMatrix.submatrix Sum.inr Sum.inr).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hHsym : (H.toMatrix.submatrix Sum.inr Sum.inr).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hHpsd.isHermitian
  let Ms : Matrix.SymmFrobenius n :=
    Matrix.SymmFrobenius.ofIsSymm (M.toMatrix.submatrix Sum.inr Sum.inr) hMsym
  let Hs : Matrix.SymmFrobenius n :=
    Matrix.SymmFrobenius.ofIsSymm (H.toMatrix.submatrix Sum.inr Sum.inr) hHsym
  have heq : ∑ i : n, ∑ j : n, M.toMatrix (.inr i) (.inr j) * H.toMatrix (.inr i) (.inr j) =
      inner ℝ Ms Hs := by
    rw [Matrix.SymmFrobenius.inner_eq_sum]
    rfl
  rw [heq, Matrix.SymmFrobenius.inner_eq_trace_mul]
  exact hM.trace_mul_nonneg hHpsd

/-- Dual cone inclusion $\mathcal{C}_R^* \le \mathcal{C}_L^*$: every element of
`ProperCone.innerDual (psdAddNonnegBorderCone n : Set _)` belongs to
`ProperCone.innerDual (copositivePsdSubmatrixCone n : Set _)`. -/
theorem innerDual_psdAddNonnegBorderCone_le_innerDual_copositivePsdSubmatrixCone
    (n : Type*) [Fintype n] :
    ProperCone.innerDual
        (psdAddNonnegBorderCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) ≤
      ProperCone.innerDual
        (copositivePsdSubmatrixCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) := by
  classical
  intro H hH
  rw [mem_innerDual] at hH ⊢
  have hH_psd : H ∈ psdCone (Unit ⊕ n) := by
    rw [← innerDual_psdCone (Unit ⊕ n), mem_innerDual]
    intro S hS
    exact hH (mem_psdAddNonnegBorderCone_iff.mpr
      ⟨S, hS, 0, (nonnegBorderCone n).zero_mem, add_zero S⟩)
  have hHpsd : H.toMatrix.PosSemidef := mem_psdCone_iff.mp hH_psd
  have hHv_nn : ∀ i : n, 0 ≤ H.toMatrix (.inr i) (.inl ()) := fun i ↦ by
    let E : Matrix.SymmFrobenius (Unit ⊕ n) :=
      Matrix.SymmFrobenius.symmSingle (.inr i) (.inl ())
    have hE_mem : E ∈ nonnegBorderCone n := by
      refine mem_nonnegBorderCone_iff.mpr ⟨?_, fun j k ↦ ?_, fun j ↦ ?_⟩
      · exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne
          (.inl Sum.inl_ne_inr) (.inr Sum.inl_ne_inr)
      · exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne
          (.inr Sum.inr_ne_inl) (.inl Sum.inr_ne_inl)
      · rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        split_ifs <;> norm_num
    have hpair : 0 ≤ inner ℝ E H :=
      hH (mem_psdAddNonnegBorderCone_iff.mpr
        ⟨0, (psdCone (Unit ⊕ n)).zero_mem, E, hE_mem, zero_add E⟩)
    rw [Matrix.SymmFrobenius.inner_symmSingle_left_of_ne Sum.inr_ne_inl] at hpair
    linarith
  intro M hM
  obtain ⟨hM_cop, hM_psd⟩ := mem_copositivePsdSubmatrixCone_iff.mp hM
  let α : ℝ := H.toMatrix (.inl ()) (.inl ())
  have hα_nn : 0 ≤ α := hHpsd.diag_nonneg
  rcases hα_nn.eq_or_lt with hα0 | hα_pos
  · have hHv0 : ∀ i : n, H.toMatrix (.inr i) (.inl ()) = 0 := fun i ↦ by
      have hle := posSemidef_entry_sq_le_diag_mul_diag hHpsd (.inr i) (.inl ())
      change (H.toMatrix (.inr i) (.inl ())) ^ 2 ≤ H.toMatrix (.inr i) (.inr i) * α at hle
      rw [← hα0, mul_zero] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    exact inner_nonneg_of_zero_border hM_psd hα0.symm hHv0 (hHpsd.submatrix Sum.inr)
  · let v : n → ℝ := fun i ↦ H.toMatrix (.inr i) (.inl ())
    let B : Matrix n n ℝ := H.toMatrix.submatrix Sum.inr Sum.inr
    have hHeq : H.toMatrix = Matrix.borderBlock α v B :=
      Matrix.eq_borderBlock_of_isSymm H.isSymm_toMatrix
    have hB_schur : (B - α⁻¹ • Matrix.vecMulVec v v).PosSemidef :=
      (Matrix.posSemidef_borderBlock_of_pos_iff hα_pos v B).mp (hHeq ▸ hHpsd)
    let w : EuclideanSpace ℝ (Unit ⊕ n) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ √α) (fun i ↦ v i / √α))
    let H₁ : Matrix.SymmFrobenius (Unit ⊕ n) := Matrix.SymmFrobenius.outerSelf w
    let H₂ : Matrix.SymmFrobenius (Unit ⊕ n) := H - H₁
    have hw_nn : ∀ c : Unit ⊕ n, 0 ≤ w.ofLp c := fun c ↦ by
      rcases c with u | i
      · exact Real.sqrt_nonneg α
      · exact div_nonneg (hHv_nn i) (Real.sqrt_nonneg α)
    have hH₁_cp : H₁ ∈ completelyPositiveCone (Unit ⊕ n) :=
      outerSelf_mem_completelyPositiveCone hw_nn
    have h1 : 0 ≤ inner ℝ M H₁ := by
      have hH₁_dual : H₁ ∈ ProperCone.innerDual
          (copositiveCone (Unit ⊕ n) : Set (Matrix.SymmFrobenius (Unit ⊕ n))) := by
        rw [innerDual_copositiveCone (Unit ⊕ n)]
        exact hH₁_cp
      exact (mem_innerDual.mp hH₁_dual) (mem_copositiveCone_iff.mpr hM_cop)
    have hH₂_0 : H₂.toMatrix (.inl ()) (.inl ()) = 0 := by
      simp only [H₂, H₁, map_sub, Matrix.sub_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        w, Sum.elim_inl, Real.mul_self_sqrt hα_pos.le]
      exact sub_self α
    have hH₂_v : ∀ i : n, H₂.toMatrix (.inr i) (.inl ()) = 0 := fun i ↦ by
      simp only [H₂, H₁, map_sub, Matrix.sub_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        w, Sum.elim_inr, Sum.elim_inl, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hα_pos)]
      exact sub_self (v i)
    have hH₂_sub : H₂.toMatrix.submatrix Sum.inr Sum.inr = B - α⁻¹ • Matrix.vecMulVec v v := by
      ext i j
      simp only [H₂, H₁, B, v, map_sub, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, w, Sum.elim_inr,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      have hsqrt : √α * √α = α := Real.mul_self_sqrt hα_pos.le
      have hterm : (v i / √α) * (v j / √α) = α⁻¹ * (v i * v j) := by
        calc (v i / √α) * (v j / √α)
          _ = (v i * v j) / (√α * √α) := by ring
          _ = (v i * v j) / α := by rw [hsqrt]
          _ = α⁻¹ * (v i * v j) := by rw [div_eq_inv_mul]
      rw [hterm]
    have hH₂_psd : (H₂.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef := by
      rw [hH₂_sub]
      exact hB_schur
    have h2 : 0 ≤ inner ℝ M H₂ := inner_nonneg_of_zero_border hM_psd hH₂_0 hH₂_v hH₂_psd
    have hsplit : H = H₁ + H₂ := by simp [H₂]
    rw [hsplit, inner_add_right]
    exact add_nonneg h1 h2

/-- **Exact cone identity for PSD-bordered copositive matrices**:
`copositivePsdSubmatrixCone n = psdAddNonnegBorderCone n` in `Matrix.SymmFrobenius (Unit ⊕ n)`. -/
theorem copositivePsdSubmatrixCone_eq_psdAddNonnegBorderCone (n : Type*) [Fintype n] :
    copositivePsdSubmatrixCone n = psdAddNonnegBorderCone n := by
  refine le_antisymm ?_ (psdAddNonnegBorderCone_le_copositivePsdSubmatrixCone n)
  have hdual : ProperCone.innerDual
      (ProperCone.innerDual
        (copositivePsdSubmatrixCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) :
          Set (Matrix.SymmFrobenius (Unit ⊕ n))) ≤
      ProperCone.innerDual
      (ProperCone.innerDual
        (psdAddNonnegBorderCone n : Set (Matrix.SymmFrobenius (Unit ⊕ n))) :
          Set (Matrix.SymmFrobenius (Unit ⊕ n))) :=
    ProperCone.innerDual_le_innerDual
      (innerDual_psdAddNonnegBorderCone_le_innerDual_copositivePsdSubmatrixCone n)
  simpa only [ProperCone.innerDual_innerDual] using hdual

end LiftingCones

/-! ### Exact SDP lifting of PSD-bordered copositive matrices -/

section SdpLifting
variable {n : Type*} [Fintype n]

/-- Exact semidefinite lifting of PSD-bordered symmetric copositive matrices: for positive
semidefinite `X`, `Matrix.borderBlock t x X` is symmetric copositive if and only if there exists
`y : n → ℝ` with `∀ i, y i ≤ x i` such that `Matrix.borderBlock t y X` is positive semidefinite. -/
theorem sdp_exactness {t : ℝ} {x : n → ℝ} {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (Matrix.borderBlock t x X).IsSymmCopositive ↔
      ∃ y : n → ℝ, (∀ i, y i ≤ x i) ∧ (Matrix.borderBlock t y X).PosSemidef := by
  have hXsym : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
  let M : Matrix.SymmFrobenius (Unit ⊕ n) :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.borderBlock t x X)
      ((Matrix.isSymm_borderBlock_iff t x X).mpr hXsym)
  have hM_sub : (M.toMatrix.submatrix Sum.inr Sum.inr).PosSemidef := by
    simpa only [M, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.borderBlock_submatrix_inr] using hX
  have hM_iff : (Matrix.borderBlock t x X).IsSymmCopositive ↔
      M ∈ copositivePsdSubmatrixCone n := by
    rw [mem_copositivePsdSubmatrixCone_iff]
    exact ⟨fun hcop ↦ ⟨hcop.2, hM_sub⟩,
      fun h ↦ ⟨(Matrix.isSymm_borderBlock_iff t x X).mpr hXsym, h.1⟩⟩
  rw [hM_iff, copositivePsdSubmatrixCone_eq_psdAddNonnegBorderCone n,
    mem_psdAddNonnegBorderCone_iff]
  refine ⟨fun ⟨S, hS, R, hR, hSR⟩ ↦ ?_, fun ⟨y, hy, hSy⟩ ↦ ?_⟩
  · obtain ⟨hR0, hRinr, hRb⟩ := mem_nonnegBorderCone_iff.mp hR
    let y : n → ℝ := fun i ↦ S.toMatrix (.inr i) (.inl ())
    have hy_le : ∀ i, y i ≤ x i := fun i ↦ by
      have hi : S.toMatrix (.inr i) (.inl ()) + R.toMatrix (.inr i) (.inl ()) = x i := by
        have hcon := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hSR) (.inr i))
          (.inl ())
        simpa [M] using hcon
      linarith [hRb i]
    have hS0 : S.toMatrix (.inl ()) (.inl ()) = t := by
      have hcon := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hSR) (.inl ()))
        (.inl ())
      simp only [map_add, Matrix.add_apply, hR0, add_zero, M,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.borderBlock_inl_inl] at hcon
      exact hcon
    have hSinr : S.toMatrix.submatrix Sum.inr Sum.inr = X := by
      ext i j
      have hcon := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hSR) (.inr i))
        (.inr j)
      simp only [map_add, Matrix.add_apply, hRinr i j, add_zero, M,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.borderBlock_inr_inr] at hcon
      exact hcon
    have hSeq : S.toMatrix = Matrix.borderBlock t y X := by
      rw [Matrix.eq_borderBlock_of_isSymm S.isSymm_toMatrix, hS0, hSinr]
    exact ⟨y, hy_le, hSeq ▸ ProperCone.mem_psdCone_iff.mp hS⟩
  · let S : Matrix.SymmFrobenius (Unit ⊕ n) :=
      Matrix.SymmFrobenius.ofIsSymm (Matrix.borderBlock t y X)
        ((Matrix.isSymm_borderBlock_iff t y X).mpr hXsym)
    let R : Matrix.SymmFrobenius (Unit ⊕ n) :=
      Matrix.SymmFrobenius.ofIsSymm (Matrix.borderBlock 0 (x - y) 0)
        ((Matrix.isSymm_borderBlock_iff 0 (x - y) 0).mpr Matrix.isSymm_zero)
    have hS_mem : S ∈ ProperCone.psdCone (Unit ⊕ n) := ProperCone.mem_psdCone_iff.mpr hSy
    have hR_mem : R ∈ nonnegBorderCone n := by
      refine mem_nonnegBorderCone_iff.mpr ⟨rfl, fun _ _ ↦ rfl, fun i ↦ ?_⟩
      simpa [R] using sub_nonneg.mpr (hy i)
    refine ⟨S, hS_mem, R, hR_mem, ?_⟩
    ext a b
    rcases a with u₁ | i <;> rcases b with u₂ | j <;> simp [S, R, M]

/-- Mirrored exact SDP lifting for negated borders: for positive semidefinite `X`,
`Matrix.borderBlock t (-x) X` is symmetric copositive if and only if there exists `g : n → ℝ` with
`∀ i, x i ≤ g i` such that `Matrix.borderBlock t (-g) X` is positive semidefinite. -/
theorem isCopositive_borderBlock_neg_iff_exists_ge_posSemidef {t : ℝ} {x : n → ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (Matrix.borderBlock t (-x) X).IsSymmCopositive ↔
      ∃ g : n → ℝ, (∀ i, x i ≤ g i) ∧ (Matrix.borderBlock t (-g) X).PosSemidef := by
  rw [sdp_exactness hX]
  refine ⟨fun ⟨y, hy, hpsd⟩ ↦ ⟨-y, fun i ↦ le_neg.mp (hy i), by simpa using hpsd⟩,
    fun ⟨g, hg, hpsd⟩ ↦ ⟨-g, fun i ↦ neg_le_neg (hg i), hpsd⟩⟩

end SdpLifting

/-! ### Sharpness and non-vacuity `Fin 2` witnesses -/

section Witnesses

/-- Sharpness of the positive-semidefinite hypothesis `X.PosSemidef` in `sdp_exactness`: taking `X`
to be the `2 × 2` off-diagonal ones matrix (which is symmetric copositive but not positive
semidefinite), `t = 0`, and `x = 0`, `Matrix.borderBlock 0 0 X` is symmetric copositive, yet no
`y ≤ 0` makes `Matrix.borderBlock 0 y X` positive semidefinite. -/
theorem exists_isCopositive_borderBlock_not_exists_le_posSemidef_fin_two :
    ∃ (t : ℝ) (x : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
      X.IsSymmCopositive ∧ (Matrix.borderBlock t x X).IsSymmCopositive ∧
        ¬ ∃ y : Fin 2 → ℝ, (∀ i, y i ≤ x i) ∧ (Matrix.borderBlock t y X).PosSemidef := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
  have hXsym : X.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hXnn : ∀ i j, 0 ≤ X i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [X]
  have hXcop : X.IsSymmCopositive := Matrix.isSymmCopositive_of_entrywise_nonneg hXsym hXnn
  have hMcop : (Matrix.borderBlock 0 (0 : Fin 2 → ℝ) X).IsSymmCopositive :=
    Matrix.isSymmCopositive_borderBlock_zero_iff.mpr ⟨hXcop, fun _ ↦ le_rfl⟩
  refine ⟨0, 0, X, hXcop, hMcop, ?_⟩
  rintro ⟨y, -, hy_psd⟩
  let w : Unit ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) ![1, -1]
  have h0 := hy_psd.dotProduct_mulVec_nonneg w
  rw [star_trivial, Matrix.dotProduct_borderBlock_mulVec] at h0
  have hd_comp : w ∘ Sum.inr = (![1, -1] : Fin 2 → ℝ) := rfl
  rw [hd_comp] at h0
  have hval : dotProduct (![1, -1] : Fin 2 → ℝ) (X *ᵥ ![1, -1]) = -2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  simp only [w, Sum.elim_inl] at h0
  linarith

/-- Non-vacuity witness on `Fin 2`: a `3 × 3` bordered matrix `Matrix.borderBlock 1 ![2, 0] 1` with
positive semidefinite `X = 1` that is symmetric copositive (via `y = 0 ≤ ![2, 0]`) without itself
being positive semidefinite. -/
theorem exists_isCopositive_borderBlock_not_posSemidef_of_posSemidef_fin_two :
    ∃ (t : ℝ) (x : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
      X.PosSemidef ∧ (Matrix.borderBlock t x X).IsSymmCopositive ∧
        ¬ (Matrix.borderBlock t x X).PosSemidef := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : Fin 2 → ℝ := ![2, 0]
  have hXpsd : X.PosSemidef := Matrix.PosSemidef.one
  have hMcop : (Matrix.borderBlock 1 x X).IsSymmCopositive := by
    refine (sdp_exactness hXpsd).mpr ⟨0, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x]
    · rw [Matrix.posSemidef_borderBlock_one_iff]
      simpa [X] using hXpsd
  refine ⟨1, x, X, hXpsd, hMcop, fun hMpsd ↦ ?_⟩
  let w : Unit ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) ![-1, 0]
  have h0 := hMpsd.dotProduct_mulVec_nonneg w
  rw [star_trivial, Matrix.dotProduct_borderBlock_mulVec] at h0
  have hd_comp : w ∘ Sum.inr = (![-1, 0] : Fin 2 → ℝ) := rfl
  rw [hd_comp] at h0
  have hbx : dotProduct x ![-1, 0] = -2 := by
    simp only [dotProduct, Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hdX : dotProduct ![-1, 0] (X *ᵥ ![-1, 0]) = 1 := by
    simp only [X, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  simp only [w, Sum.elim_inl, hbx, hdX] at h0
  linarith

end Witnesses

end Papers.arxiv_2504_16330
