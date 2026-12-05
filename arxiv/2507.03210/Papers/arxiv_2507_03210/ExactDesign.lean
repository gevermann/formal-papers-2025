module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Ahipasaoglu, Stefano Cipolla, Jacek
   Gondzio, "A column generation approach to exact experimental design", arXiv:2507.03210,
   https://arxiv.org/abs/2507.03210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03210.Defs

/-!
# Columns, Fisher Information Matrices, and Exact $D$-Optimal Experimental Design

Formalizes, under standard Lean axioms, the foundational column/Fisher matrix infrastructure and
exact $D$-optimal experimental design problem `(ED)` from `Exact_D_Optimal_Revision.tex`
(Section 1.1 and Algorithm 1 Line 2 / Algorithm 2 Line 4 initialization):

- **Section 1**: Column, design-matrix, Fisher-matrix, zero-extension, and noise-scaled Fisher
  information API; spanning characterizations (`rank_eq_iff_span_col_eq_top`,
  `fisherMatrix_posDef_iff_span_support_eq_top`); and full-rank `n`-column core subset
  initialization (`exists_coreSubset_of_rank_eq`, `initCoreSubset`).
- **Section 2**: Real and extended-real log-determinant objectives (`primalObj`, `primalObjEReal`),
  size-$N$ exact feasibility `IsExactFeasible` (`0 < N` and count bijection), exact $D$-optimality
  `IsExactDOptimal`, and existence `exists_isExactDOptimal` for $\mathrm{rank}(X) = n \le N$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_03210

variable {n : ℕ} {κ : Type*}

/-! ### 1. Columns, Fisher Matrix $X U X^{\top}$, Spanning Criteria, and Core Initialization -/

section ColumnsAndFisher

@[simp] theorem col_submatrix_subtype (X : Matrix (Fin n) κ ℝ) (S : Finset κ) (i : S) :
    col (X.submatrix id Subtype.val) i = col X i.1 := rfl
@[simp] theorem col_designMatrix (x : κ → Fin n → ℝ) : col (designMatrix x) = x := rfl
@[simp] theorem designMatrix_col (X : Matrix (Fin n) κ ℝ) :
    designMatrix (col X) = X := by ext j i; rfl

section Fisher
variable [Fintype κ] [DecidableEq κ]

/-- Decomposition of `X * diag(u) * Xᵀ` as `∑ i, u_i x_i x_iᵀ`. -/
theorem fisherMatrix_eq_sum_elemInfoMatrix (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) :
    fisherMatrix X u = ∑ i : κ, u i • ProbabilityTheory.elemInfoMatrix (col X i) := by
  ext j k
  have hdiag : ∀ i : κ, (X * Matrix.diagonal u) j i = X j i * u i := fun i ↦ by simp
  simp only [fisherMatrix_def, Matrix.mul_apply, hdiag, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ProbabilityTheory.elemInfoMatrix_apply, col_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem fisherMatrix_zero (X : Matrix (Fin n) κ ℝ) :
    fisherMatrix X 0 = 0 := by simp [fisherMatrix_def]
theorem fisherMatrix_smul (c : ℝ) (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) :
    fisherMatrix X (c • u) = c • fisherMatrix X u := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix, fisherMatrix_eq_sum_elemInfoMatrix, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
theorem fisherMatrix_add (X : Matrix (Fin n) κ ℝ) (u v : κ → ℝ) :
    fisherMatrix X (u + v) = fisherMatrix X u + fisherMatrix X v := by
  simp only [fisherMatrix_eq_sum_elemInfoMatrix, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem fisherMatrix_sub (X : Matrix (Fin n) κ ℝ) (u v : κ → ℝ) :
    fisherMatrix X (u - v) = fisherMatrix X u - fisherMatrix X v := by
  rw [sub_eq_add_neg, fisherMatrix_add, show -v = (-1 : ℝ) • v by ext; simp,
    fisherMatrix_smul, neg_one_smul, ← sub_eq_add_neg]
@[simp] theorem fisherMatrix_single (X : Matrix (Fin n) κ ℝ) (i : κ) (c : ℝ) :
    fisherMatrix X (Pi.single i c) = c • ProbabilityTheory.elemInfoMatrix (col X i) := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact (hi (Finset.mem_univ i)).elim
theorem fisherMatrix_transpose (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) :
    (fisherMatrix X u)ᵀ = fisherMatrix X u := by
  simp [fisherMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
theorem fisherMatrix_isHermitian (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) :
    (fisherMatrix X u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact fisherMatrix_transpose X u
theorem fisherMatrix_posSemidef {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ} (hu : ∀ i : κ, 0 ≤ u i) :
    (fisherMatrix X u).PosSemidef := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix]
  exact Matrix.posSemidef_sum Finset.univ fun i _ ↦
    (ProbabilityTheory.elemInfoMatrix_posSemidef (col X i)).smul (hu i)
theorem dotProduct_fisherMatrix_mulVec (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) (w : Fin n → ℝ) :
    w ⬝ᵥ (fisherMatrix X u *ᵥ w) = ∑ i : κ, u i * (w ⬝ᵥ col X i) ^ 2 := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ProbabilityTheory.dotProduct_elemInfoMatrix_mulVec]
theorem trace_mul_fisherMatrix (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ)
    (u : κ → ℝ) : (A * fisherMatrix X u).trace = ∑ i : κ, u i * (col X i ⬝ᵥ (A *ᵥ col X i)) := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ProbabilityTheory.trace_mul_elemInfoMatrix]
theorem trace_fisherMatrix_mul (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (fisherMatrix X u * A).trace = ∑ i : κ, u i * (col X i ⬝ᵥ (A *ᵥ col X i)) := by
  rw [Matrix.trace_mul_comm, trace_mul_fisherMatrix]

end Fisher

@[simp, grind =] theorem zeroExtend_apply_mem [DecidableEq κ] (S : Finset κ) (u_bar : S → ℝ)
    {i : κ} (hi : i ∈ S) : zeroExtend S u_bar i = u_bar ⟨i, hi⟩ := by simp [zeroExtend_def, hi]
@[simp, grind =] theorem zeroExtend_apply_notMem [DecidableEq κ] (S : Finset κ) (u_bar : S → ℝ)
    {i : κ} (hi : i ∉ S) : zeroExtend S u_bar i = 0 := by simp [zeroExtend_def, hi]

theorem sum_zeroExtend [Fintype κ] [DecidableEq κ] (S : Finset κ) (u_bar : S → ℝ) :
    ∑ i : κ, zeroExtend S u_bar i = ∑ i : S, u_bar i := by
  rw [← (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
    zeroExtend_apply_notMem S u_bar hi), ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ ↦ zeroExtend_apply_mem S u_bar i.2

theorem fisherMatrix_zeroExtend [Fintype κ] [DecidableEq κ] (X : Matrix (Fin n) κ ℝ)
    (S : Finset κ) (u_bar : S → ℝ) :
    fisherMatrix X (zeroExtend S u_bar) = fisherMatrix (X.submatrix id Subtype.val) u_bar := by
  rw [fisherMatrix_eq_sum_elemInfoMatrix, fisherMatrix_eq_sum_elemInfoMatrix,
    ← (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hi]),
    ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma range_mulVecLin_eq_span_col [Fintype κ] (X : Matrix (Fin n) κ ℝ) :
    LinearMap.range X.mulVecLin = Submodule.span ℝ (Set.range (col X)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    rw [show X.mulVecLin v = ∑ i : κ, v i • col X i by
      ext j; simp [Matrix.mulVec, dotProduct, col_apply, Finset.sum_apply, mul_comm]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩; refine ⟨Pi.single i 1, ?_⟩
    ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `X : Matrix (Fin n) κ ℝ` has full row rank `n` iff its columns span `Fin n → ℝ`. -/
theorem rank_eq_iff_span_col_eq_top [Fintype κ] (X : Matrix (Fin n) κ ℝ) :
    X.rank = n ↔ Submodule.span ℝ (Set.range (col X)) = ⊤ := by
  rw [Matrix.rank, range_mulVecLin_eq_span_col]
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  exact ⟨fun hr ↦ Submodule.eq_top_of_finrank_eq (hr.trans hfin.symm),
    fun htop ↦ by rw [htop, finrank_top, hfin]⟩

/-- For nonnegative weights `u`, `fisherMatrix X u` is positive definite iff the columns on the
positive support `{i : κ | 0 < u i}` span `Fin n → ℝ`. -/
theorem fisherMatrix_posDef_iff_span_support_eq_top [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) {u : κ → ℝ} (hu : ∀ i : κ, 0 ≤ u i) :
    (fisherMatrix X u).PosDef ↔ Submodule.span ℝ (col X '' {i : κ | 0 < u i}) = ⊤ := by
  by_cases hex : ∃ i₀ : κ, 0 < u i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    let s : ℝ := ∑ i : κ, u i
    have hs_pos : 0 < s :=
      lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ i₀))
    let ξ : ProbabilityTheory.DiscreteDesign κ :=
      { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ u i / s)
        nonneg := fun i ↦ div_nonneg (hu i) hs_pos.le
        sum_weights := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change ∑ i : κ, u i / s = 1; rw [← Finset.sum_div, div_self hs_pos.ne'] }
    have hsupp : (ξ.support : Set κ) = {i : κ | 0 < u i} := by
      ext i; rw [Finset.mem_coe, ProbabilityTheory.DiscreteDesign.mem_support_iff]
      change u i / s ≠ 0 ↔ 0 < u i; rw [div_ne_zero_iff]
      exact ⟨fun ⟨hne, _⟩ ↦ lt_of_le_of_ne (hu i) hne.symm, fun hi ↦ ⟨hi.ne', hs_pos.ne'⟩⟩
    have hM : fisherMatrix X u = s • ProbabilityTheory.infoMatrix (col X) ξ := by
      rw [ProbabilityTheory.infoMatrix_eq_sum_of_support_subset (col X) ξ (Finset.subset_univ _),
        fisherMatrix_eq_sum_elemInfoMatrix, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change u i • _ = s • (u i / s) • _; rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
    have hpos_iff :
        (fisherMatrix X u).PosDef ↔ (ProbabilityTheory.infoMatrix (col X) ξ).PosDef := by
      rw [hM]
      refine ⟨fun h ↦ ?_, fun h ↦ h.smul hs_pos⟩
      simpa [smul_smul, inv_mul_cancel₀ hs_pos.ne'] using h.smul (inv_pos.mpr hs_pos)
    rw [hpos_iff, ProbabilityTheory.infoMatrix_posDef_iff_span_eq_top, hsupp]
  · push Not at hex
    have hu0 : u = 0 := funext fun i ↦ le_antisymm (hex i) (hu i)
    subst hu0
    have hemp : {i : κ | 0 < (0 : κ → ℝ) i} = ∅ := by ext i; simp
    rw [fisherMatrix_zero, hemp, Set.image_empty, Submodule.span_empty]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ ⟨Matrix.isHermitian_zero, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩⟩
    · refine ⟨fun hpd ↦ ?_, fun hbot ↦ ?_⟩
      · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have hdet := hpd.det_pos; rw [Matrix.det_zero] at hdet; exact (lt_irrefl 0 hdet).elim
      · have hfin : Module.finrank ℝ (Fin n → ℝ) = 0 := by
          rw [← finrank_top ℝ (Fin n → ℝ), ← hbot, finrank_bot]
        simp only [Module.finrank_fin_fun] at hfin; omega

theorem fisherMatrix_posDef_imp_rank_eq [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {u : κ → ℝ} (hu : ∀ i : κ, 0 ≤ u i) (hpd : (fisherMatrix X u).PosDef) : X.rank = n := by
  rw [rank_eq_iff_span_col_eq_top, eq_top_iff,
    ← (fisherMatrix_posDef_iff_span_support_eq_top X hu).mp hpd]
  exact Submodule.span_mono (Set.image_subset_range (col X) _)

/-- Existence of a full-rank `n`-column core subset `M₀ : Finset κ` whenever `X.rank = n`
(used to initialize Algorithms 1 and 2). -/
theorem exists_coreSubset_of_rank_eq [Fintype κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    ∃ M₀ : Finset κ, M₀.card = n ∧ (submatrixCols (M_bar := M₀) X).rank = n := by
  classical
  have hspan : Submodule.span ℝ (Set.range (col X)) = ⊤ := (rank_eq_iff_span_col_eq_top X).mp hX
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range (col X))
  have hs_top : Submodule.span ℝ (Set.range ((↑) : s → Fin n → ℝ)) = ⊤ := by
    simpa [Subtype.range_coe] using hs_span.trans hspan
  let b : Module.Basis s ℝ (Fin n → ℝ) := Module.Basis.mk hs_li (le_of_eq hs_top.symm)
  have _ : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq
    (by simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis b).symm)).symm
  choose idx hidx using fun r : Fin n ↦ hs_sub (e r).2
  have hidx_inj : Function.Injective idx := fun r₁ r₂ heq ↦
    e.injective (Subtype.ext (by rw [← hidx r₁, ← hidx r₂, heq]))
  refine ⟨Finset.univ.image idx,
    by rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin], ?_⟩
  rw [rank_eq_iff_span_col_eq_top, eq_top_iff, ← hs_top]
  refine Submodule.span_mono ?_; rintro _ ⟨w, rfl⟩
  exact ⟨⟨idx (e.symm w), Finset.mem_image_of_mem idx (Finset.mem_univ _)⟩,
    by simpa [submatrixCols_def] using hidx (e.symm w)⟩

/-- Canonical `n`-element full-rank core subset `M₀ ⊆ univ` extracted from `X.rank = n`. -/
noncomputable def initCoreSubset [Fintype κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    Finset κ := Classical.choose (exists_coreSubset_of_rank_eq hX)
theorem initCoreSubset_def [Fintype κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    initCoreSubset hX = Classical.choose (exists_coreSubset_of_rank_eq hX) := by
  unfold initCoreSubset; rfl
theorem initCoreSubset_card [Fintype κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    (initCoreSubset hX).card = n :=
  (Classical.choose_spec (exists_coreSubset_of_rank_eq hX)).1
theorem initCoreSubset_rank [Fintype κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    (submatrixCols (M_bar := initCoreSubset hX) X).rank = n :=
  (Classical.choose_spec (exists_coreSubset_of_rank_eq hX)).2

theorem eedFisherInfoMatrix_eq_sum [Fintype κ] [DecidableEq κ] (X : Matrix (Fin n) κ ℝ)
    {N : ℕ} (hN : 0 < N) (σ : ℝ) (counts : κ → ℕ) :
    eedFisherInfoMatrix X N σ counts =
      (1 / σ ^ 2) • ∑ i : κ, (counts i : ℝ) • ProbabilityTheory.elemInfoMatrix (col X i) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [eedFisherInfoMatrix_def, fisherMatrix_eq_sum_elemInfoMatrix, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1
  by_cases hσ : σ = 0
  · simp [hσ]
  · field_simp [hN0, hσ]
theorem eedFisherInfoMatrix_posDef [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : σ ≠ 0) {counts : κ → ℕ}
    (hpd : (fisherMatrix X (fun i ↦ (counts i : ℝ) / (N : ℝ))).PosDef) :
    (eedFisherInfoMatrix X N σ counts).PosDef := by
  rw [eedFisherInfoMatrix_def]
  exact hpd.smul (div_pos (Nat.cast_pos.mpr hN) (sq_pos_of_ne_zero hσ))

end ColumnsAndFisher

/-! ### 2. Exact Experimental Design and Problem `(ED)` -/

section ExactDesign

section Obj
variable [Fintype κ] [DecidableEq κ]

theorem primalObj_zeroExtend (X : Matrix (Fin n) κ ℝ) (S : Finset κ) (u_bar : S → ℝ) :
    primalObj X (zeroExtend S u_bar) = primalObj (X.submatrix id Subtype.val) u_bar := by
  rw [primalObj_def, primalObj_def, fisherMatrix_zeroExtend]
theorem primalObj_le_primalObj_iff {X : Matrix (Fin n) κ ℝ} {u v : κ → ℝ}
    (hu : (fisherMatrix X u).PosDef) (hv : (fisherMatrix X v).PosDef) :
    primalObj X u ≤ primalObj X v ↔ (fisherMatrix X u).det ≤ (fisherMatrix X v).det := by
  rw [primalObj_def, primalObj_def]; exact Real.log_le_log_iff hu.det_pos hv.det_pos
theorem primalObj_lt_primalObj_iff {X : Matrix (Fin n) κ ℝ} {u v : κ → ℝ}
    (hu : (fisherMatrix X u).PosDef) (hv : (fisherMatrix X v).PosDef) :
    primalObj X u < primalObj X v ↔ (fisherMatrix X u).det < (fisherMatrix X v).det := by
  rw [primalObj_def, primalObj_def]; exact Real.log_lt_log_iff hu.det_pos hv.det_pos
theorem primalObj_eq_primalObj_iff {X : Matrix (Fin n) κ ℝ} {u v : κ → ℝ}
    (hu : (fisherMatrix X u).PosDef) (hv : (fisherMatrix X v).PosDef) :
    primalObj X u = primalObj X v ↔ (fisherMatrix X u).det = (fisherMatrix X v).det :=
  ⟨fun h ↦ le_antisymm ((primalObj_le_primalObj_iff hu hv).mp h.le)
      ((primalObj_le_primalObj_iff hv hu).mp h.ge),
    fun h ↦ by rw [primalObj_def, primalObj_def, h]⟩

@[simp] theorem primalObjEReal_of_posDef {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    (hM : (fisherMatrix X u).PosDef) : primalObjEReal X u = (primalObj X u : EReal) := by
  rw [primalObjEReal_def, Matrix.negLogDetEReal_of_posDef hM, ← EReal.coe_neg, neg_neg,
    primalObj_def]
@[simp] theorem primalObjEReal_of_not_posDef {X : Matrix (Fin n) κ ℝ} {u : κ → ℝ}
    (hM : ¬ (fisherMatrix X u).PosDef) : primalObjEReal X u = ⊥ := by
  rw [primalObjEReal_def, Matrix.negLogDetEReal_of_not_posDef hM, EReal.neg_top]

end Obj

theorem isExactFeasible_def [Fintype κ] (N : ℕ) (u : κ → ℝ) :
    IsExactFeasible N u ↔
      0 < N ∧ (∑ i : κ, u i = 1) ∧ (∀ i : κ, 0 ≤ u i) ∧
        (∀ i : κ, ∃ z : ℤ, u i * (N : ℝ) = (z : ℝ)) := isExactFeasible_iff N u
theorem IsExactFeasible.pos [Fintype κ] {N : ℕ} {u : κ → ℝ} (h : IsExactFeasible N u) :
    0 < N := ((isExactFeasible_iff N u).mp h).1
theorem IsExactFeasible.sum_eq_one [Fintype κ] {N : ℕ} {u : κ → ℝ}
    (h : IsExactFeasible N u) : ∑ i : κ, u i = 1 := ((isExactFeasible_iff N u).mp h).2.1
theorem IsExactFeasible.nonneg [Fintype κ] {N : ℕ} {u : κ → ℝ} (h : IsExactFeasible N u)
    (i : κ) : 0 ≤ u i := ((isExactFeasible_iff N u).mp h).2.2.1 i
theorem IsExactFeasible.exists_int_mul [Fintype κ] {N : ℕ} {u : κ → ℝ}
    (h : IsExactFeasible N u) (i : κ) : ∃ z : ℤ, u i * (N : ℝ) = (z : ℝ) :=
  ((isExactFeasible_iff N u).mp h).2.2.2 i

/-- For `0 < N`, `u` is exact-design feasible of size `N` iff `u_i = counts_i / N` for
natural-number experiment counts summing to `N`. -/
theorem isExactFeasible_iff_exists_nat_counts [Fintype κ] {N : ℕ} (hN : 0 < N) (u : κ → ℝ) :
    IsExactFeasible N u ↔
      ∃ counts : κ → ℕ, (∑ i : κ, counts i = N) ∧ ∀ i : κ, u i = (counts i : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [isExactFeasible_iff]
  constructor
  · rintro ⟨_, hsum, hnn, hint⟩
    choose z hz using hint
    have hz_nn : ∀ i : κ, 0 ≤ z i := fun i ↦ by
      exact_mod_cast (by rw [← hz i]; exact mul_nonneg (hnn i) hN_pos.le : (0 : ℝ) ≤ (z i : ℝ))
    let counts : κ → ℕ := fun i ↦ (z i).toNat
    have hc_eq : ∀ i : κ, (counts i : ℝ) = u i * (N : ℝ) := fun i ↦
      (by exact_mod_cast Int.toNat_of_nonneg (hz_nn i) : (counts i : ℝ) = (z i : ℝ)).trans
        (hz i).symm
    refine ⟨counts, ?_, fun i ↦ by rw [hc_eq i, mul_div_cancel_right₀ _ hN_pos.ne']⟩
    exact_mod_cast (show (∑ i : κ, (counts i : ℝ)) = (N : ℝ) by
      simp_rw [hc_eq]; rw [← Finset.sum_mul, hsum, one_mul])
  · rintro ⟨counts, hcsum, hu⟩
    refine ⟨hN, ?_, fun i ↦ ?_, fun i ↦ ⟨counts i, ?_⟩⟩
    · simp_rw [hu]; rw [← Finset.sum_div, ← Nat.cast_sum, hcsum, div_self hN_pos.ne']
    · rw [hu]; exact div_nonneg (Nat.cast_nonneg _) hN_pos.le
    · rw [hu, div_mul_cancel₀ _ hN_pos.ne']; norm_cast

theorem IsExactFeasible.exists_nat_counts [Fintype κ] {N : ℕ} {u : κ → ℝ}
    (h : IsExactFeasible N u) :
    ∃ counts : κ → ℕ, (∑ i : κ, counts i = N) ∧ ∀ i : κ, u i = (counts i : ℝ) / (N : ℝ) :=
  (isExactFeasible_iff_exists_nat_counts h.pos u).mp h
theorem isExactFeasible_of_counts [Fintype κ] {N : ℕ} (hN : 0 < N) {counts : κ → ℕ}
    (hsum : ∑ i : κ, counts i = N) : IsExactFeasible N (fun i ↦ (counts i : ℝ) / (N : ℝ)) :=
  (isExactFeasible_iff_exists_nat_counts hN _).mpr ⟨counts, hsum, fun _ ↦ rfl⟩

section ExactOpt
variable [Fintype κ] [DecidableEq κ]

theorem isExactDOptimal_def (X : Matrix (Fin n) κ ℝ) (N : ℕ) (u_star : κ → ℝ) :
    IsExactDOptimal X N u_star ↔
      IsExactFeasible N u_star ∧ (fisherMatrix X u_star).PosDef ∧
        ∀ u : κ → ℝ, IsExactFeasible N u → (fisherMatrix X u).PosDef →
          primalObj X u ≤ primalObj X u_star := isExactDOptimal_iff X N u_star
theorem IsExactDOptimal.isExactFeasible {X : Matrix (Fin n) κ ℝ} {N : ℕ} {u_star : κ → ℝ}
    (h : IsExactDOptimal X N u_star) : IsExactFeasible N u_star :=
  ((isExactDOptimal_iff X N u_star).mp h).1
theorem IsExactDOptimal.posDef {X : Matrix (Fin n) κ ℝ} {N : ℕ} {u_star : κ → ℝ}
    (h : IsExactDOptimal X N u_star) : (fisherMatrix X u_star).PosDef :=
  ((isExactDOptimal_iff X N u_star).mp h).2.1
theorem IsExactDOptimal.primalObj_le {X : Matrix (Fin n) κ ℝ} {N : ℕ} {u_star u : κ → ℝ}
    (h : IsExactDOptimal X N u_star) (hu : IsExactFeasible N u)
    (hpd : (fisherMatrix X u).PosDef) : primalObj X u ≤ primalObj X u_star :=
  ((isExactDOptimal_iff X N u_star).mp h).2.2 u hu hpd

theorem isExactDOptimal_iff_det_le (X : Matrix (Fin n) κ ℝ) (N : ℕ) (u_star : κ → ℝ) :
    IsExactDOptimal X N u_star ↔
      IsExactFeasible N u_star ∧ (fisherMatrix X u_star).PosDef ∧
        ∀ u : κ → ℝ, IsExactFeasible N u →
          (fisherMatrix X u).det ≤ (fisherMatrix X u_star).det := by
  rw [isExactDOptimal_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hpd_star ↦
    ⟨fun h u hu ↦ ?_, fun h u hu hpd ↦ (primalObj_le_primalObj_iff hpd hpd_star).mpr (h u hu)⟩
  by_cases hpd : (fisherMatrix X u).PosDef
  · exact (primalObj_le_primalObj_iff hpd hpd_star).mp (h u hu hpd)
  · have hdet0 : (fisherMatrix X u).det = 0 := by
      by_contra hne
      exact hpd ((fisherMatrix_posSemidef hu.nonneg).posDef_iff_det_ne_zero.mpr hne)
    rw [hdet0]; exact hpd_star.det_pos.le

theorem IsExactDOptimal.det_le {X : Matrix (Fin n) κ ℝ} {N : ℕ} {u_star u : κ → ℝ}
    (h : IsExactDOptimal X N u_star) (hu : IsExactFeasible N u) :
    (fisherMatrix X u).det ≤ (fisherMatrix X u_star).det :=
  ((isExactDOptimal_iff_det_le X N u_star).mp h).2.2 u hu

/-- Existence of an exact $D$-optimal design whenever `n ≥ 1`, `X` has full row rank `n`, and the
experiment budget satisfies `n ≤ N`. -/
theorem exists_isExactDOptimal [NeZero n] (X : Matrix (Fin n) κ ℝ) {N : ℕ} (hX : X.rank = n)
    (hN : n ≤ N) : ∃ u_star : κ → ℝ, IsExactDOptimal X N u_star := by
  have hN_pos : 0 < N := lt_of_lt_of_le (NeZero.pos n) hN
  let M₀ := initCoreSubset hX
  have hM₀_card : M₀.card = n := initCoreSubset_card hX
  obtain ⟨i₀, _⟩ : M₀.Nonempty := Finset.card_pos.mp (hM₀_card.symm ▸ NeZero.pos n)
  let c₀ : κ → ℕ := fun k ↦ (if k ∈ M₀ then 1 else 0) + (if k = i₀ then N - n else 0)
  have hc₀_sum : ∑ k : κ, c₀ k = N := by
    simp only [c₀, Finset.sum_add_distrib, ← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hM₀_card, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
  let u₀ : κ → ℝ := fun k ↦ (c₀ k : ℝ) / (N : ℝ)
  have hu₀_feas : IsExactFeasible N u₀ := isExactFeasible_of_counts hN_pos hc₀_sum
  have hu₀_pd : (fisherMatrix X u₀).PosDef := by
    rw [fisherMatrix_posDef_iff_span_support_eq_top X hu₀_feas.nonneg, eq_top_iff,
      ← (rank_eq_iff_span_col_eq_top _).mp (initCoreSubset_rank hX)]
    refine Submodule.span_mono ?_; rintro _ ⟨j, rfl⟩
    have hj : j.1 ∈ M₀ := j.2
    exact ⟨j.1, show 0 < u₀ j.1 from
      div_pos (Nat.cast_pos.mpr (by simp [c₀, hj])) (Nat.cast_pos.mpr hN_pos), rfl⟩
  let φ : (κ → Fin (N + 1)) → (κ → ℝ) := fun c k ↦ ((c k : ℕ) : ℝ) / (N : ℝ)
  have hfin : {u : κ → ℝ | IsExactFeasible N u}.Finite := by
    refine (Set.finite_range φ).subset fun u hu ↦ ?_
    obtain ⟨counts, hcsum, huc⟩ := hu.exists_nat_counts
    exact ⟨fun k ↦ ⟨counts k, Nat.lt_succ_of_le (hcsum ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))⟩,
      funext fun k ↦ (huc k).symm⟩
  let F : Finset (κ → ℝ) := hfin.toFinset
  have hu₀_mem : u₀ ∈ F := hfin.mem_toFinset.mpr hu₀_feas
  obtain ⟨u_star, hu_star_F, hu_star_max⟩ :=
    F.exists_max_image (fun u ↦ (fisherMatrix X u).det) ⟨u₀, hu₀_mem⟩
  have hu_star_feas : IsExactFeasible N u_star := hfin.mem_toFinset.mp hu_star_F
  have hu_star_pd : (fisherMatrix X u_star).PosDef :=
    (fisherMatrix_posSemidef hu_star_feas.nonneg).posDef_iff_det_ne_zero.mpr
      (lt_of_lt_of_le hu₀_pd.det_pos (hu_star_max u₀ hu₀_mem)).ne'
  exact ⟨u_star, (isExactDOptimal_iff_det_le X N u_star).mpr ⟨hu_star_feas, hu_star_pd,
    fun u hu ↦ hu_star_max u (hfin.mem_toFinset.mpr hu)⟩⟩

end ExactOpt

/-- Specialization of `exists_isExactDOptimal` to `κ = Fin m`. -/
theorem exists_isExactDOptimal_fin {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ)
    {N : ℕ} (hX : X.rank = n) (hN : n ≤ N) :
    ∃ u_star : Fin m → ℝ, IsExactDOptimal X N u_star := exists_isExactDOptimal X hX hN

end ExactDesign

end Papers.arxiv_2507_03210
