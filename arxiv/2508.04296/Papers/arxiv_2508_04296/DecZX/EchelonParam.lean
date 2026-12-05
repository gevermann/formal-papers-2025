module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.DecZX.BlockAffine
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Column-Reduced Echelon Form, Canonical Complement, and Proposition 15

This module formalizes the linear-algebraic parametrization of affinely supported nonnegative
vectors over `𝔽₂` (Proposition 15, `prop:paramaff`, `main.tex:459-461`), together with compiling
counterexamples showing why three minor statements in `main.tex` require standard `𝔽₂`-specific
formulation:

1. Over `𝔽₂`, the dot-product orthogonal complement `Im(A)⊥` need not be a direct-sum complement
   of `Im(A)` (`orthComplement_not_directSum_zmod2`), so we use the canonical non-pivot coordinate
   complement `IsCanonicalComplement A`.
2. Right `GL_k(𝔽₂)`-action puts an injective `n × k` matrix `A` into column-reduced echelon form
   `Aᵀ.IsReducedRowEchelon` (`IsColumnReducedEchelon A`), not row-reduced echelon form
   (`rref_injective_cannot_span_diag`).
3. The zero state `scaleDiag 0 (rZeroState n)` is representable with empty affine support
   (`zero_state_representable_empty_support`).

## Main definitions

- `Papers.arxiv_2508_04296.DecZX.IsColumnReducedEchelon`: column-reduced echelon form
  (`Aᵀ.IsReducedRowEchelon`).
- `Papers.arxiv_2508_04296.DecZX.IsCanonicalComplement`: non-pivot coordinate complement of an
  injective matrix in column-reduced echelon form.

## Main results

- `Papers.arxiv_2508_04296.DecZX.orthComplement_not_directSum_zmod2`: witness that `Im(A)⊥` is
  not a direct-sum complement over `𝔽₂`.
- `Papers.arxiv_2508_04296.DecZX.rref_injective_cannot_span_diag`: witness that `2 × 1` RREF
  cannot span `span {(1, 1)}`.
- `Papers.arxiv_2508_04296.DecZX.zero_state_representable_empty_support`: empty affine support
  is representable in `DecZX`.
- `Papers.arxiv_2508_04296.DecZX.exists_isUnit_mul_cref`: right `GL_k(𝔽₂)` reduction of any
  injective matrix to column-reduced echelon form.
- `Papers.arxiv_2508_04296.DecZX.cref_unique_of_range_eq`: uniqueness of injective CREF matrices
  with a given image.
- `Papers.arxiv_2508_04296.DecZX.exists_unique_canonicalComplement_decomp`: unique decomposition
  of any `x : QubitBasis n` as `x' + A.mulVec y` with `IsCanonicalComplement A x'`.
- `Papers.arxiv_2508_04296.DecZX.prop_paramaff`: Proposition 15 (`prop:paramaff`) for all nonzero
  affinely supported vectors.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped NNReal Matrix

namespace DecZX

/-! ### Case-1 counterexamples over `𝔽₂` (`## Formalization Notes`) -/

/-- Over `𝔽₂²`, the subspace `E = span {(1, 1)}` is self-orthogonal (`E = E⊥`), so `E ∩ E⊥ ≠ {0}`
and the coset `(1, 0) + E` contains no element of `E⊥`. -/
theorem orthComplement_not_directSum_zmod2 :
    let E : Submodule (ZMod 2) (QubitBasis 2) := Submodule.span (ZMod 2) {![(1 : ZMod 2), 1]}
    (∃ v : QubitBasis 2, v ≠ 0 ∧ v ∈ E ∧ ∀ w ∈ E, dotProduct v w = 0) ∧
    (∃ x : QubitBasis 2, ∀ y ∈ E, ¬ ∀ w ∈ E, dotProduct (x + y) w = 0) := by
  intro E
  have hmem : ![(1 : ZMod 2), 1] ∈ E := Submodule.subset_span (Set.mem_singleton _)
  have hmem_iff : ∀ w : QubitBasis 2, w ∈ E ↔ w = 0 ∨ w = ![(1 : ZMod 2), 1] := by
    intro w
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  constructor
  · refine ⟨![(1 : ZMod 2), 1], ?_, hmem, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro w hw
      rcases (hmem_iff w).mp hw with rfl | rfl <;> decide
  · refine ⟨![(1 : ZMod 2), 0], ?_⟩
    intro y hy hall
    have hdot := hall ![(1 : ZMod 2), 1] hmem
    rcases (hmem_iff y).mp hy with rfl | rfl <;> revert hdot <;> decide

/-- Over `𝔽₂²`, no injective `2 × 1` matrix in row-reduced echelon form has column space
`span {(1, 1)}`, whereas `A = ![![1], ![1]]` is injective and in column-reduced echelon form
(`Aᵀ.IsReducedRowEchelon`). -/
theorem rref_injective_cannot_span_diag :
    (¬ ∃ A : Matrix (Fin 2) (Fin 1) (ZMod 2),
        Function.Injective A.mulVec ∧ A.IsReducedRowEchelon ∧
        Set.range A.mulVec = (Submodule.span (ZMod 2) {![(1 : ZMod 2), 1]} : Set (QubitBasis 2))) ∧
    (let A : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of ![![1], ![1]];
      Function.Injective A.mulVec ∧ Aᵀ.IsReducedRowEchelon ∧
      Set.range A.mulVec =
        (Submodule.span (ZMod 2) {![(1 : ZMod 2), 1]} : Set (QubitBasis 2))) := by
  constructor
  · rintro ⟨A, _, hrref, hrange⟩
    have hmem : ![(1 : ZMod 2), 1] ∈ Set.range A.mulVec := by
      rw [hrange]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨y, hy⟩ := hmem
    have hy0 : y 0 = 1 := by
      rcases zmod2_eq_zero_or_one (y 0) with h | h
      · have h0 : A.mulVec y 0 = 0 := by simp [Matrix.mulVec, dotProduct, h]
        rw [hy] at h0; exact absurd h0 (by decide)
      · exact h
    have hA00 : A 0 0 = 1 := by
      have h0 := congrFun hy 0
      simpa [Matrix.mulVec, dotProduct, hy0] using h0
    have hA10 : A 1 0 = 1 := by
      have h1 := congrFun hy 1
      simpa [Matrix.mulVec, dotProduct, hy0] using h1
    have hlead1 : A.IsLeadingEntry (1 : Fin 2) (0 : Fin 1) :=
      ⟨fun c hc ↦ absurd hc (by omega), by rw [hA10]; decide⟩
    have hzero := hrref.eq_zero (show (0 : Fin 2) < 1 by decide) hlead1
    rw [hA00] at hzero
    exact absurd hzero (by decide)
  · dsimp only
    let A : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of ![![1], ![1]]
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      funext j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have h0 := congrFun huv 0
      simpa [A, Matrix.mulVec, dotProduct] using h0
    · refine ⟨?_, ?_, ?_⟩
      · intro i₁ i₂ hlt
        exact absurd hlt (by omega)
      · intro i c _
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        fin_cases c <;> simp
      · intro i₁ i₂ c hlt
        exact absurd hlt (by omega)
    · ext w
      simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨y 0, ?_⟩
        funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      · rintro ⟨c, rfl⟩
        refine ⟨fun _ ↦ c, ?_⟩
        funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The zero state `scaleDiag 0 (rZeroState n)` has interpretation `0` and empty affine support. -/
theorem zero_state_representable_empty_support (n : ℕ) :
    (scaleDiag 0 (rZeroState n)).interp = 0 ∧
    matSupport (scaleDiag 0 (rZeroState n)).interp = ∅ ∧
    HasAffineSupport (scaleDiag 0 (rZeroState n)).interp := by
  have hi : (scaleDiag 0 (rZeroState n)).interp = 0 := by
    rw [interp_scaleDiag, zero_smul]
  refine ⟨hi, ?_, ?_⟩
  · rw [hi]; ext p
    simp only [Set.mem_empty_iff_false, iff_false, mem_matSupport, Matrix.zero_apply, not_not]
  · rw [hi]; exact hasAffineSupport_zero n 0

/-! ### Column-reduced echelon form and canonical non-pivot coordinate complement -/

/-- Column-reduced echelon form for an `n × k` matrix `A` over `𝔽₂`: its transpose `Aᵀ` is in
reduced row echelon form. -/
def IsColumnReducedEchelon {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) : Prop :=
  Aᵀ.IsReducedRowEchelon

theorem isColumnReducedEchelon_iff {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) :
    IsColumnReducedEchelon A ↔ Aᵀ.IsReducedRowEchelon := Iff.rfl

/-- Canonical coordinate complement of an `n × k` matrix `A` over `𝔽₂`: vectors whose entries
vanish at every pivot coordinate `i` of `Aᵀ`. -/
def IsCanonicalComplement {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) : Prop :=
  ∀ (j : Fin k) (i : Fin n), Aᵀ.IsLeadingEntry j i → x i = 0

theorem isCanonicalComplement_iff {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) :
    IsCanonicalComplement A x ↔ ∀ (j : Fin k) (i : Fin n), Aᵀ.IsLeadingEntry j i → x i = 0 :=
  Iff.rfl

/-! ### Fundamental properties of injective matrices and CREF over `𝔽₂` -/

theorem injective_mulVec_iff_linearIndependent_transpose_row {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) (ZMod 2)) :
    Function.Injective A.mulVec ↔ LinearIndependent (ZMod 2) Aᵀ.row := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg j
    have hmul : A.mulVec g = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      have hi := congrFun hg i
      simpa [Matrix.mulVec, dotProduct, Matrix.row_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm] using hi
    exact congrFun (hinj hmul) j
  · intro hli u v huv
    have hdiff : ∑ j : Fin k, (u j - v j) • Aᵀ.row j = 0 := by
      funext i
      have hi := congrFun huv i
      simp only [Matrix.mulVec, dotProduct] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.transpose_apply,
        smul_eq_mul, Pi.zero_apply]
      have hsub : ∑ j : Fin k, (u j - v j) * A i j =
          (∑ j : Fin k, A i j * u j) - ∑ j : Fin k, A i j * v j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsub, hi, sub_self]
    funext j
    exact sub_eq_zero.mp (hli (fun t ↦ u t - v t) hdiff j)

theorem range_mulVec_eq_span_transpose_row {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) :
    Set.range A.mulVec = (Submodule.span (ZMod 2) (Set.range Aᵀ.row) : Set (QubitBasis n)) := by
  ext v
  simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem exists_pivot_of_injective {n k : ℕ} {A : Matrix (Fin n) (Fin k) (ZMod 2)}
    (hA : Function.Injective A.mulVec) (j : Fin k) :
    ∃! i : Fin n, Aᵀ.IsLeadingEntry j i := by
  have hli := (injective_mulVec_iff_linearIndependent_transpose_row A).mp hA
  have hne : Aᵀ j ≠ 0 := hli.ne_zero j
  obtain ⟨i, hi⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp hne
  exact ⟨i, hi, fun i' hi' ↦ hi'.unique hi⟩

theorem mulVec_pivot_eq {n k : ℕ} {A : Matrix (Fin n) (Fin k) (ZMod 2)}
    (hcref : IsColumnReducedEchelon A) {j : Fin k} {i : Fin n}
    (hlead : Aᵀ.IsLeadingEntry j i) (y : QubitBasis k) :
    A.mulVec y i = y j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · have h1 : A i j = 1 := hcref.eq_one hlead
    rw [h1, one_mul]
  · intro t _ htj
    have h0 : A i t = 0 := hcref.eq_zero_of_ne_of_isLeadingEntry htj hlead
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem exists_unique_canonicalComplement_decomp {n k : ℕ} {A : Matrix (Fin n) (Fin k) (ZMod 2)}
    (hinj : Function.Injective A.mulVec) (hcref : IsColumnReducedEchelon A) (x : QubitBasis n) :
    ∃! p : QubitBasis n × QubitBasis k,
      IsCanonicalComplement A p.1 ∧ x = p.1 + A.mulVec p.2 := by
  choose piv hpiv hpiv_uniq using fun j ↦ exists_pivot_of_injective hinj j
  let y₀ : QubitBasis k := fun j ↦ x (piv j)
  let x₀ : QubitBasis n := x + A.mulVec y₀
  have hcomp₀ : IsCanonicalComplement A x₀ := by
    intro j i hlead
    have hi : i = piv j := hpiv_uniq j i hlead
    subst hi
    simp only [x₀, Pi.add_apply, mulVec_pivot_eq hcref (hpiv j) y₀, y₀]
    rcases zmod2_eq_zero_or_one (x (piv j)) with h | h <;> rw [h] <;> decide
  have hsum₀ : x = x₀ + A.mulVec y₀ := by
    funext i
    simp only [x₀, Pi.add_apply, add_assoc]
    have hz : A.mulVec y₀ i + A.mulVec y₀ i = 0 := by
      rcases zmod2_eq_zero_or_one (A.mulVec y₀ i) with h | h <;> rw [h] <;> decide
    rw [hz, add_zero]
  refine ⟨(x₀, y₀), ⟨hcomp₀, hsum₀⟩, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨hcomp₁, hsum₁⟩
  have hy_eq : y₁ = y₀ := by
    funext j
    have h1 := congrFun hsum₁ (piv j)
    rw [Pi.add_apply, hcomp₁ j (piv j) (hpiv j), zero_add,
      mulVec_pivot_eq hcref (hpiv j) y₁] at h1
    exact h1.symm
  have hx_eq : x₁ = x₀ := by
    funext i
    have h1 := congrFun hsum₁ i
    have h2 := congrFun hsum₀ i
    rw [hy_eq] at h1
    exact add_right_cancel (h1.symm.trans h2)
  exact Prod.ext hx_eq hy_eq

theorem exists_isUnit_mul_of_range_eq {n k : ℕ}
    {A B : Matrix (Fin n) (Fin k) (ZMod 2)}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    (hrange : Set.range A.mulVec = Set.range B.mulVec) :
    ∃ U : Matrix (Fin k) (Fin k) (ZMod 2), IsUnit U ∧ A * U = B := by
  have hcolB : ∀ j : Fin k, ∃ u : QubitBasis k, A.mulVec u = B.col j := by
    intro j
    have hmem : B.col j ∈ Set.range A.mulVec := by
      rw [hrange]
      refine ⟨Pi.single j 1, ?_⟩
      funext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
    exact hmem
  have hcolA : ∀ j : Fin k, ∃ v : QubitBasis k, B.mulVec v = A.col j := by
    intro j
    have hmem : A.col j ∈ Set.range B.mulVec := by
      rw [← hrange]
      refine ⟨Pi.single j 1, ?_⟩
      funext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
    exact hmem
  choose u hu using hcolB
  choose v hv using hcolA
  let U : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun r c ↦ u c r
  let V : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun r c ↦ v c r
  have hAU : A * U = B := by
    ext i j
    have hi := congrFun (hu j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, Matrix.col_apply] using hi
  have hBV : B * V = A := by
    ext i j
    have hi := congrFun (hv j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, Matrix.col_apply] using hi
  have hUV : U * V = 1 := by
    have hmul : A * (U * V) = A * (1 : Matrix (Fin k) (Fin k) (ZMod 2)) := by
      rw [← Matrix.mul_assoc, hAU, hBV, Matrix.mul_one]
    ext r c
    have hc : A.mulVec ((U * V).col c) =
        A.mulVec ((1 : Matrix (Fin k) (Fin k) (ZMod 2)).col c) := by
      funext i
      have hi := congrFun (congrFun hmul i) c
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hi
    exact congrFun (hA hc) r
  have hVU : V * U = 1 := by
    have hmul : B * (V * U) = B * (1 : Matrix (Fin k) (Fin k) (ZMod 2)) := by
      rw [← Matrix.mul_assoc, hBV, hAU, Matrix.mul_one]
    ext r c
    have hc : B.mulVec ((V * U).col c) =
        B.mulVec ((1 : Matrix (Fin k) (Fin k) (ZMod 2)).col c) := by
      funext i
      have hi := congrFun (congrFun hmul i) c
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hi
    exact congrFun (hB hc) r
  exact ⟨U, ⟨⟨U, V, hUV, hVU⟩, rfl⟩, hAU⟩

/-- Reduction of any injective `n × k` matrix over `𝔽₂` to column-reduced echelon form by right
multiplication with an invertible `k × k` matrix (`GL_k(𝔽₂)`). -/
theorem exists_isUnit_mul_cref {n k : ℕ} {A : Matrix (Fin n) (Fin k) (ZMod 2)}
    (hA : Function.Injective A.mulVec) :
    ∃ (R : Matrix (Fin n) (Fin k) (ZMod 2)) (U : Matrix (Fin k) (Fin k) (ZMod 2)),
      Function.Injective R.mulVec ∧ IsColumnReducedEchelon R ∧ IsUnit U ∧ A * U = R := by
  have hli : LinearIndependent (ZMod 2) Aᵀ.row :=
    (injective_mulVec_iff_linearIndependent_transpose_row A).mp hA
  have hlen : (TauCeti.rowReduce (List.ofFn Aᵀ)).length = k := by
    rw [TauCeti.length_rowReduce_ofFn, hli.rank_matrix, Fintype.card_fin]
  let R0 : Matrix (Fin (TauCeti.rowReduce (List.ofFn Aᵀ)).length) (Fin n) (ZMod 2) :=
    TauCeti.rowReduceMatrix (List.ofFn Aᵀ)
  let Rt : Matrix (Fin k) (Fin n) (ZMod 2) := R0.reindex (finCongr hlen) (Equiv.refl _)
  let R : Matrix (Fin n) (Fin k) (ZMod 2) := Rtᵀ
  have hR_cref : IsColumnReducedEchelon R := by
    unfold IsColumnReducedEchelon
    have hRt : Rᵀ = Rt := Matrix.transpose_transpose Rt
    rw [hRt]
    have h0 := TauCeti.isReducedRowEchelon_rowReduceMatrix (L := List.ofFn Aᵀ)
    have hlead_iff : ∀ (j : Fin k) (c : Fin n),
        Rt.IsLeadingEntry j c ↔ R0.IsLeadingEntry ((finCongr hlen).symm j) c := by
      intro j c
      simp [Matrix.IsLeadingEntry, Rt]
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hlt c₂ h1
      have hlt' : (finCongr hlen).symm i₁ < (finCongr hlen).symm i₂ := hlt
      exact h0.isRowEchelon hlt' h1
    · intro i c hc
      exact h0.eq_one ((hlead_iff i c).mp hc)
    · intro i₁ i₂ c hlt hc
      have hlt' : (finCongr hlen).symm i₁ < (finCongr hlen).symm i₂ := hlt
      exact h0.eq_zero hlt' ((hlead_iff i₂ c).mp hc)
  have hspan_eq : Submodule.span (ZMod 2) (Set.range Rᵀ.row) =
      Submodule.span (ZMod 2) (Set.range Aᵀ.row) := by
    have hRt : Rᵀ = Rt := Matrix.transpose_transpose Rt
    rw [hRt]
    have hrange_Rt : Set.range Rt.row = Set.range R0.row := by
      ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨(finCongr hlen).symm j, by funext c; simp [Rt]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨finCongr hlen j, by funext c; simp [Rt]⟩
    have hrange_A : Set.range Aᵀ.row = {v | v ∈ List.ofFn Aᵀ} := by
      ext v
      change (∃ j : Fin k, Aᵀ j = v) ↔ v ∈ List.ofFn (fun j : Fin k ↦ Aᵀ j)
      simp only [List.mem_iff_getElem, List.length_ofFn, List.getElem_ofFn]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.isLt, hj⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
    rw [hrange_Rt, TauCeti.range_row_rowReduceMatrix, TauCeti.span_rowReduce, ← hrange_A]
  have hrange_eq : Set.range A.mulVec = Set.range R.mulVec := by
    rw [range_mulVec_eq_span_transpose_row A, range_mulVec_eq_span_transpose_row R, hspan_eq]
  have hR_inj : Function.Injective R.mulVec := by
    let eRA : Set.range R.mulVec ≃ Set.range A.mulVec :=
      ⟨fun ⟨v, hv⟩ ↦ ⟨v, hrange_eq ▸ hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, hrange_eq.symm ▸ hv⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard : Fintype.card (Set.range R.mulVec) = Fintype.card (QubitBasis k) :=
      (Fintype.card_congr eRA).trans (Fintype.card_congr (Equiv.ofInjective A.mulVec hA).symm)
    have hsurj : Function.Surjective
        (fun y : QubitBasis k ↦ (⟨R.mulVec y, ⟨y, rfl⟩⟩ : Set.range R.mulVec)) := by
      rintro ⟨v, y, rfl⟩; exact ⟨y, rfl⟩
    have hinj' : Function.Injective
        (fun y : QubitBasis k ↦ (⟨R.mulVec y, ⟨y, rfl⟩⟩ : Set.range R.mulVec)) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard.symm⟩ |>.1
    intro u v huv
    exact hinj' (Subtype.ext huv)
  obtain ⟨U, hU, hAU⟩ := exists_isUnit_mul_of_range_eq hA hR_inj hrange_eq
  exact ⟨R, U, hR_inj, hR_cref, hU, hAU⟩

/-- Existence of an injective CREF generator matrix for any linear subspace `E ≤ 𝔽₂ⁿ`. -/
theorem exists_cref_for_submodule {n : ℕ} (E : Submodule (ZMod 2) (QubitBasis n)) :
    ∃ (k : ℕ) (A : Matrix (Fin n) (Fin k) (ZMod 2)),
      Function.Injective A.mulVec ∧ IsColumnReducedEchelon A ∧
      Set.range A.mulVec = (E : Set (QubitBasis n)) := by
  let b := Module.finBasis (ZMod 2) E
  let k := Module.finrank (ZMod 2) E
  let A₀ : Matrix (Fin n) (Fin k) (ZMod 2) := Matrix.of fun i j ↦ (b j : QubitBasis n) i
  have hA₀_inj : Function.Injective A₀.mulVec := by
    rw [injective_mulVec_iff_linearIndependent_transpose_row, Fintype.linearIndependent_iff]
    intro g hg j
    have hsum : ∑ t : Fin k, g t • b t = 0 := by
      apply Subtype.ext
      funext i
      have hi := congrFun hg i
      simpa [A₀, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul] using hi
    exact Fintype.linearIndependent_iff.mp b.linearIndependent g hsum j
  have hA₀_range : Set.range A₀.mulVec = (E : Set (QubitBasis n)) := by
    ext v
    simp only [Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨y, rfl⟩
      have heq : A₀.mulVec y = ((∑ j : Fin k, y j • b j : E) : QubitBasis n) := by
        funext i
        simp [A₀, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [heq]
      exact (∑ j : Fin k, y j • b j : E).property
    · intro hv
      let e : E := ⟨v, hv⟩
      refine ⟨fun j ↦ b.repr e j, ?_⟩
      have he : ((∑ j : Fin k, (b.repr e j) • b j : E) : QubitBasis n) = v :=
        congrArg Subtype.val (b.sum_repr e)
      funext i
      have hi := congrFun he i
      simpa only [A₀, Matrix.of_apply, Matrix.mulVec, dotProduct, Submodule.coe_sum,
        Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  obtain ⟨R, U, hR_inj, hR_cref, hU, hAU⟩ := exists_isUnit_mul_cref hA₀_inj
  have hR_range : Set.range R.mulVec = (E : Set (QubitBasis n)) := by
    rw [← hA₀_range, ← hAU]
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨U.mulVec y, by rw [Matrix.mulVec_mulVec]⟩
    · rintro ⟨y, rfl⟩
      have hd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
      refine ⟨U⁻¹.mulVec y, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hd, Matrix.mul_one]
  exact ⟨k, R, hR_inj, hR_cref, hR_range⟩

private theorem pivot_lt_of_isRowEchelon {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hre : M.IsRowEchelon) {i₁ i₂ : Fin m} (hlt : i₁ < i₂) {c₁ c₂ : Fin n}
    (h1 : M.IsLeadingEntry i₁ c₁) (h2 : M.IsLeadingEntry i₂ c₂) : c₁ < c₂ := by
  by_contra hnot
  have hle : c₂ ≤ c₁ := le_of_not_gt hnot
  exact h2.2 (hre hlt fun j hj ↦ h1.1 j (lt_of_lt_of_le hj hle))

private theorem strictMono_eq_of_range_eq {k n : ℕ} {f g : Fin k → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) : f = g := by
  have hlt_all : ∀ m (j : Fin k), j.val = m → f j = g j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj
      have hfm : f j ∈ Set.range g := by rw [← hrange]; exact ⟨j, rfl⟩
      obtain ⟨j₂, hj₂⟩ := hfm
      have hgm : g j ∈ Set.range f := by rw [hrange]; exact ⟨j, rfl⟩
      obtain ⟨j₁, hj₁⟩ := hgm
      have hle1 : j ≤ j₂ := by
        by_contra hnot
        have hlt : j₂ < j := lt_of_not_ge hnot
        have hEq := ih j₂.val (by omega) j₂ rfl
        have : f j₂ = f j := hEq.trans hj₂
        exact ne_of_lt hlt (hf.injective this)
      have hle2 : j ≤ j₁ := by
        by_contra hnot
        have hlt : j₁ < j := lt_of_not_ge hnot
        have hEq := ih j₁.val (by omega) j₁ rfl
        have : g j₁ = g j := hEq.symm.trans hj₁
        exact ne_of_lt hlt (hg.injective this)
      have h1 : g j ≤ f j := by rw [← hj₂]; exact hg.monotone hle1
      have h2 : f j ≤ g j := by rw [← hj₁]; exact hf.monotone hle2
      exact le_antisymm h2 h1
  funext j
  exact hlt_all j.val j rfl

/-- Uniqueness of injective matrices in column-reduced echelon form with the same column space. -/
theorem cref_unique_of_range_eq {n k₁ k₂ : ℕ}
    {A₁ : Matrix (Fin n) (Fin k₁) (ZMod 2)} {A₂ : Matrix (Fin n) (Fin k₂) (ZMod 2)}
    (h1_inj : Function.Injective A₁.mulVec) (h1_cref : IsColumnReducedEchelon A₁)
    (h2_inj : Function.Injective A₂.mulVec) (h2_cref : IsColumnReducedEchelon A₂)
    (hrange : Set.range A₁.mulVec = Set.range A₂.mulVec) :
    ∃ hk : k₁ = k₂, A₁ = A₂.reindex (Equiv.refl _) (finCongr hk.symm) := by
  have hk : k₁ = k₂ := by
    have h1 : Fintype.card (Set.range A₁.mulVec) = 2 ^ k₁ := by
      rw [Fintype.card_congr (Equiv.ofInjective A₁.mulVec h1_inj).symm]
      simp
    have h2 : Fintype.card (Set.range A₂.mulVec) = 2 ^ k₂ := by
      rw [Fintype.card_congr (Equiv.ofInjective A₂.mulVec h2_inj).symm]
      simp
    let e12 : Set.range A₁.mulVec ≃ Set.range A₂.mulVec :=
      ⟨fun ⟨v, hv⟩ ↦ ⟨v, hrange ▸ hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, hrange.symm ▸ hv⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h12 : Fintype.card (Set.range A₁.mulVec) = Fintype.card (Set.range A₂.mulVec) :=
      Fintype.card_congr e12
    have heq : 2 ^ k₁ = 2 ^ k₂ := by rw [← h1, h12, h2]
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
  subst hk
  refine ⟨rfl, ?_⟩
  rw [show A₂.reindex (Equiv.refl _) (finCongr (rfl : k₁ = k₁)) = A₂ by ext i j; simp]
  choose p₁ hp₁ _ using fun j ↦ exists_pivot_of_injective h1_inj j
  choose p₂ hp₂ _ using fun j ↦ exists_pivot_of_injective h2_inj j
  have hp₁_mono : StrictMono p₁ := fun j₁ j₂ hlt ↦
    pivot_lt_of_isRowEchelon h1_cref.isRowEchelon hlt (hp₁ j₁) (hp₁ j₂)
  have hp₂_mono : StrictMono p₂ := fun j₁ j₂ hlt ↦
    pivot_lt_of_isRowEchelon h2_cref.isRowEchelon hlt (hp₂ j₁) (hp₂ j₂)
  have hsub : ∀ {B₁ B₂ : Matrix (Fin n) (Fin k₁) (ZMod 2)}
      (hb1_inj : Function.Injective B₁.mulVec) (hb1_cref : IsColumnReducedEchelon B₁)
      (hb2_inj : Function.Injective B₂.mulVec) (hb2_cref : IsColumnReducedEchelon B₂)
      (q₁ q₂ : Fin k₁ → Fin n)
      (hq₁ : ∀ j, B₁ᵀ.IsLeadingEntry j (q₁ j)) (hq₂ : ∀ j, B₂ᵀ.IsLeadingEntry j (q₂ j))
      (hr : Set.range B₁.mulVec = Set.range B₂.mulVec),
      Set.range q₁ ⊆ Set.range q₂ := by
    intro B₁ B₂ _ _ _ hb2_cref q₁ q₂ hq₁ hq₂ hr
    have hq₂_mono : StrictMono q₂ := fun j₁ j₂ hlt ↦
      pivot_lt_of_isRowEchelon hb2_cref.isRowEchelon hlt (hq₂ j₁) (hq₂ j₂)
    rintro _ ⟨j, rfl⟩
    have hcol_mem : B₁.col j ∈ Set.range B₂.mulVec := by
      rw [← hr]
      refine ⟨Pi.single j 1, ?_⟩
      funext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
    obtain ⟨c, hc⟩ := hcol_mem
    have hc_ne : ∃ t : Fin k₁, c t ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : B₁.col j = 0 := by
        rw [← hc]; funext i; simp [Matrix.mulVec, dotProduct, hall]
      exact (hq₁ j).2 (by simpa [Matrix.col_apply] using congrFun h0 (q₁ j))
    let s : Finset (Fin k₁) := Finset.univ.filter (fun t ↦ c t ≠ 0)
    have hs_ne : s.Nonempty := by
      obtain ⟨t, ht⟩ := hc_ne; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let t₀ := s.min' hs_ne
    have ht₀_mem : t₀ ∈ s := Finset.min'_mem s hs_ne
    have hct₀ : c t₀ ≠ 0 := (Finset.mem_filter.mp ht₀_mem).2
    have hlead_t₀ : B₁ᵀ.IsLeadingEntry j (q₂ t₀) := by
      constructor
      · intro i hi
        have hv := congrFun hc i
        have hzero : B₂.mulVec c i = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          by_cases hct : c t = 0
          · simp [hct]
          · have hle : t₀ ≤ t := Finset.min'_le s t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hct⟩)
            have hlt_i : i < q₂ t := lt_of_lt_of_le hi (hq₂_mono.monotone hle)
            have hB0 : B₂ i t = 0 := (hq₂ t).1 i hlt_i
            simp [hB0]
        change B₁.col j i = 0
        rw [← hv]
        exact hzero
      · have hv := congrFun hc (q₂ t₀)
        rw [mulVec_pivot_eq hb2_cref (hq₂ t₀) c] at hv
        change B₁.col j (q₂ t₀) ≠ 0
        rw [← hv]
        exact hct₀
    exact ⟨t₀, ((hq₁ j).unique hlead_t₀).symm⟩
  have hp_range : Set.range p₁ = Set.range p₂ :=
    Set.Subset.antisymm
      (hsub h1_inj h1_cref h2_inj h2_cref p₁ p₂ hp₁ hp₂ hrange)
      (hsub h2_inj h2_cref h1_inj h1_cref p₂ p₁ hp₂ hp₁ hrange.symm)
  have hp_eq : p₁ = p₂ := strictMono_eq_of_range_eq hp₁_mono hp₂_mono hp_range
  ext i j
  have hcol_mem : A₁.col j ∈ Set.range A₂.mulVec := by
    rw [← hrange]
    refine ⟨Pi.single j 1, ?_⟩
    funext r; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  obtain ⟨c, hc⟩ := hcol_mem
  have hc_eq : c = Pi.single j 1 := by
    funext t
    have hv := congrFun hc (p₂ t)
    rw [mulVec_pivot_eq h2_cref (hp₂ t) c, ← hp_eq] at hv
    by_cases ht : t = j
    · subst ht
      have h1 : A₁ (p₁ t) t = 1 := h1_cref.eq_one (hp₁ t)
      simpa [Matrix.col_apply, h1] using hv
    · have h0 : A₁ (p₁ t) j = 0 := h1_cref.eq_zero_of_ne_of_isLeadingEntry (Ne.symm ht) (hp₁ t)
      rw [Pi.single_eq_of_ne ht]
      simpa [Matrix.col_apply, h0] using hv
  rw [hc_eq] at hc
  have hi := congrFun hc i
  simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply] using hi.symm

/-! ### Proposition 15 (`prop:paramaff`, `main.tex:459-461`) -/

/-- Proposition 15 (`prop:paramaff`, `main.tex:459-461`, over `𝔽₂` using column-reduced echelon
form and the canonical non-pivot coordinate complement): every nonzero vector `v : 𝔽₂ⁿ → ℝ≥0` with
affine support admits a unique parametrization `(k, A, x, u)` with `A ∈ M_{n × k}(𝔽₂)` injective in
column-reduced echelon form, `x` in the canonical non-pivot complement `IsCanonicalComplement A x`,
and `u : 𝔽₂^k → ℝ≥0` of full support (`∀ y, 0 < u y`) such that
`v z = ∑ y, if z = A y + x then u y else 0`. -/
theorem prop_paramaff {n : ℕ} {v : QubitBasis n → ℝ≥0}
    (hv_ne : v ≠ 0)
    (haff : ∃ E : AffineSubspace (ZMod 2) (QubitBasis n),
      vecSupport v = (E : Set (QubitBasis n))) :
    (∃ (k : ℕ) (A : Matrix (Fin n) (Fin k) (ZMod 2)) (x : QubitBasis n) (u : QubitBasis k → ℝ≥0),
      Function.Injective A.mulVec ∧ IsColumnReducedEchelon A ∧ IsCanonicalComplement A x ∧
      (∀ y, 0 < u y) ∧ ∀ z, v z = ∑ y : QubitBasis k, if z = A.mulVec y + x then u y else 0) ∧
    (∀ {k₁ k₂ : ℕ}
      {A₁ : Matrix (Fin n) (Fin k₁) (ZMod 2)} {A₂ : Matrix (Fin n) (Fin k₂) (ZMod 2)}
      {x₁ x₂ : QubitBasis n} {u₁ : QubitBasis k₁ → ℝ≥0} {u₂ : QubitBasis k₂ → ℝ≥0},
      Function.Injective A₁.mulVec → IsColumnReducedEchelon A₁ → IsCanonicalComplement A₁ x₁ →
      (∀ y, 0 < u₁ y) → (∀ z, v z = ∑ y, if z = A₁.mulVec y + x₁ then u₁ y else 0) →
      Function.Injective A₂.mulVec → IsColumnReducedEchelon A₂ → IsCanonicalComplement A₂ x₂ →
      (∀ y, 0 < u₂ y) → (∀ z, v z = ∑ y, if z = A₂.mulVec y + x₂ then u₂ y else 0) →
      ∃ hk : k₁ = k₂,
        A₁ = A₂.reindex (Equiv.refl _) (finCongr hk.symm) ∧
        x₁ = x₂ ∧
        ∀ y, u₁ y = u₂ (castBasis hk y)) := by
  constructor
  · obtain ⟨E, hE⟩ := haff
    have hE_ne : (E : Set (QubitBasis n)).Nonempty := by
      rw [← hE]
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hv_ne
      funext z
      by_contra hnz
      have hz : z ∈ vecSupport v := (mem_vecSupport v z).mpr hnz
      rw [hempty] at hz
      exact hz
    obtain ⟨z₀, hz₀⟩ := hE_ne
    obtain ⟨k, A, hA_inj, hA_cref, hA_range⟩ := exists_cref_for_submodule E.direction
    obtain ⟨⟨x, y₀⟩, ⟨hx_comp, hz₀_eq⟩, _⟩ :=
      exists_unique_canonicalComplement_decomp hA_inj hA_cref z₀
    have hE_eq : ∀ z, z ∈ (E : Set (QubitBasis n)) ↔ ∃ y : QubitBasis k, z = A.mulVec y + x := by
      intro z
      have hdir : z ∈ (E : Set (QubitBasis n)) ↔ z - z₀ ∈ E.direction := by
        constructor
        · intro hz; exact AffineSubspace.vsub_mem_direction hz hz₀
        · intro hsub
          have h := AffineSubspace.vadd_mem_of_mem_direction hsub hz₀
          simpa [vadd_eq_add, sub_add_cancel] using h
      rw [hdir, ← SetLike.mem_coe, ← hA_range, Set.mem_range]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y + y₀, ?_⟩
        funext i
        have h1 := congrFun hy i
        have h2 := congrFun hz₀_eq i
        have h3 : (A.mulVec (y + y₀)) i = A.mulVec y i + A.mulVec y₀ i := by
          rw [Matrix.mulVec_add]; rfl
        have hsub : z i - z₀ i = z i + z₀ i := by
          rcases zmod2_eq_zero_or_one (z i) with ha | ha <;>
            rcases zmod2_eq_zero_or_one (z₀ i) with hb | hb <;> rw [ha, hb] <;> decide
        have hadd2 : A.mulVec y₀ i + A.mulVec y₀ i = 0 := by
          rcases zmod2_eq_zero_or_one (A.mulVec y₀ i) with ha | ha <;> rw [ha] <;> decide
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
        rw [h3]
        calc z i = (z i - z₀ i) + z₀ i := (sub_add_cancel _ _).symm
          _ = A.mulVec y i + (x i + A.mulVec y₀ i) := by rw [← h1, h2]
          _ = A.mulVec y i + A.mulVec y₀ i + x i := by ring
      · rintro ⟨y, rfl⟩
        refine ⟨y + y₀, ?_⟩
        funext i
        have h2 := congrFun hz₀_eq i
        have h3 : (A.mulVec (y + y₀)) i = A.mulVec y i + A.mulVec y₀ i := by
          rw [Matrix.mulVec_add]; rfl
        simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
        rw [h3, h2]
        have hneg : -A.mulVec y₀ i = A.mulVec y₀ i := by
          rcases zmod2_eq_zero_or_one (A.mulVec y₀ i) with ha | ha <;> rw [ha] <;> decide
        calc A.mulVec y i + A.mulVec y₀ i
            = A.mulVec y i - A.mulVec y₀ i := by rw [sub_eq_add_neg, hneg]
          _ = (A.mulVec y i + x i) - (x i + A.mulVec y₀ i) := by ring
    let u : QubitBasis k → ℝ≥0 := fun y ↦ v (A.mulVec y + x)
    have hu_pos : ∀ y, 0 < u y := by
      intro y
      have hmem : A.mulVec y + x ∈ vecSupport v := by
        rw [hE, hE_eq]; exact ⟨y, rfl⟩
      exact pos_iff_ne_zero.mpr ((mem_vecSupport v _).mp hmem)
    refine ⟨k, A, x, u, hA_inj, hA_cref, hx_comp, hu_pos, ?_⟩
    intro z
    by_cases hz : ∃ y, z = A.mulVec y + x
    · obtain ⟨y, rfl⟩ := hz
      rw [Finset.sum_eq_single y]
      · simp [u]
      · intro y' _ hy'
        have hne : A.mulVec y + x ≠ A.mulVec y' + x := fun heq ↦
          hy' (hA_inj (add_right_cancel heq)).symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · push Not at hz
      have hv0 : v z = 0 := by
        by_contra hnz
        have hmem : z ∈ (E : Set (QubitBasis n)) := by
          rw [← hE]; exact (mem_vecSupport v z).mpr hnz
        obtain ⟨y, hy⟩ := (hE_eq z).mp hmem
        exact hz y hy
      rw [hv0]
      symm
      exact Finset.sum_eq_zero fun y _ ↦ by simp [hz y]
  · intro k₁ k₂ A₁ A₂ x₁ x₂ u₁ u₂ h1_inj h1_cref h1_comp hu₁ hv₁
      h2_inj h2_cref h2_comp hu₂ hv₂
    have hsupp : ∀ {k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) (x : QubitBasis n)
        (u : QubitBasis k → ℝ≥0), Function.Injective A.mulVec → (∀ y, 0 < u y) →
        (∀ z, v z = ∑ y, if z = A.mulVec y + x then u y else 0) →
        ∀ z, v z ≠ 0 ↔ ∃ y, z = A.mulVec y + x := by
      intro k A x u hinj hu hv z
      rw [hv z]
      constructor
      · intro hne
        by_contra hall; push Not at hall
        exact hne (Finset.sum_eq_zero fun y _ ↦ by simp [hall y])
      · rintro ⟨y, rfl⟩
        rw [Finset.sum_eq_single y]
        · simpa using ne_of_gt (hu y)
        · intro y' _ hy'
          have hne : A.mulVec y + x ≠ A.mulVec y' + x := fun heq ↦
            hy' (hinj (add_right_cancel heq)).symm
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hcoset : ∀ z, (∃ y, z = A₁.mulVec y + x₁) ↔ (∃ y, z = A₂.mulVec y + x₂) := fun z ↦
      (hsupp A₁ x₁ u₁ h1_inj hu₁ hv₁ z).symm.trans (hsupp A₂ x₂ u₂ h2_inj hu₂ hv₂ z)
    have hx₁_in : ∃ y, x₁ = A₂.mulVec y + x₂ := (hcoset x₁).mp ⟨0, by simp⟩
    have hx₂_in : ∃ y, x₂ = A₁.mulVec y + x₁ := (hcoset x₂).mpr ⟨0, by simp⟩
    obtain ⟨y₁₂, hy₁₂⟩ := hx₁_in
    obtain ⟨y₂₁, hy₂₁⟩ := hx₂_in
    have hrange : Set.range A₁.mulVec = Set.range A₂.mulVec := by
      ext w
      simp only [Set.mem_range]
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨y', hy'⟩ := (hcoset (A₁.mulVec y + x₁)).mp ⟨y, rfl⟩
        refine ⟨y' + y₁₂, ?_⟩
        funext i
        have h1 := congrFun hy' i
        have h2 := congrFun hy₁₂ i
        simp only [Matrix.mulVec_add, Pi.add_apply] at h1 h2 ⊢
        have hx2 : x₂ i + x₂ i = 0 := by
          rcases zmod2_eq_zero_or_one (x₂ i) with ha | ha <;> rw [ha] <;> decide
        calc A₂.mulVec y' i + A₂.mulVec y₁₂ i
            = (A₂.mulVec y' i + x₂ i) + (A₂.mulVec y₁₂ i + x₂ i) := by
              calc A₂.mulVec y' i + A₂.mulVec y₁₂ i
                  = A₂.mulVec y' i + A₂.mulVec y₁₂ i + (x₂ i + x₂ i) := by rw [hx2, add_zero]
                _ = (A₂.mulVec y' i + x₂ i) + (A₂.mulVec y₁₂ i + x₂ i) := by ring
          _ = (A₁.mulVec y i + x₁ i) + x₁ i := by rw [← h1, ← h2]
          _ = A₁.mulVec y i := by
              rw [add_assoc]
              have hx1 : x₁ i + x₁ i = 0 := by
                rcases zmod2_eq_zero_or_one (x₁ i) with ha | ha <;> rw [ha] <;> decide
              rw [hx1, add_zero]
      · rintro ⟨y, rfl⟩
        obtain ⟨y', hy'⟩ := (hcoset (A₂.mulVec y + x₂)).mpr ⟨y, rfl⟩
        refine ⟨y' + y₂₁, ?_⟩
        funext i
        have h1 := congrFun hy' i
        have h2 := congrFun hy₂₁ i
        simp only [Matrix.mulVec_add, Pi.add_apply] at h1 h2 ⊢
        have hx1 : x₁ i + x₁ i = 0 := by
          rcases zmod2_eq_zero_or_one (x₁ i) with ha | ha <;> rw [ha] <;> decide
        calc A₁.mulVec y' i + A₁.mulVec y₂₁ i
            = (A₁.mulVec y' i + x₁ i) + (A₁.mulVec y₂₁ i + x₁ i) := by
              calc A₁.mulVec y' i + A₁.mulVec y₂₁ i
                  = A₁.mulVec y' i + A₁.mulVec y₂₁ i + (x₁ i + x₁ i) := by rw [hx1, add_zero]
                _ = (A₁.mulVec y' i + x₁ i) + (A₁.mulVec y₂₁ i + x₁ i) := by ring
          _ = (A₂.mulVec y i + x₂ i) + x₂ i := by rw [← h1, ← h2]
          _ = A₂.mulVec y i := by
              rw [add_assoc]
              have hx2 : x₂ i + x₂ i = 0 := by
                rcases zmod2_eq_zero_or_one (x₂ i) with ha | ha <;> rw [ha] <;> decide
              rw [hx2, add_zero]
    obtain ⟨hk, hA_eq⟩ := cref_unique_of_range_eq h1_inj h1_cref h2_inj h2_cref hrange
    subst hk
    rw [show A₂.reindex (Equiv.refl _) (finCongr (rfl : k₁ = k₁)) = A₂ by ext i j; simp] at hA_eq
    subst hA_eq
    have hx_eq : x₁ = x₂ := by
      have hpair := (exists_unique_canonicalComplement_decomp h1_inj h1_cref x₂).unique
        (y₁ := (x₂, 0)) (y₂ := (x₁, y₂₁)) ⟨h2_comp, by simp⟩ ⟨h1_comp, by rw [hy₂₁, add_comm]⟩
      exact (congrArg Prod.fst hpair).symm
    subst hx_eq
    refine ⟨rfl, rfl, rfl, fun y ↦ ?_⟩
    have hv_eq := (hv₁ (A₁.mulVec y + x₁)).symm.trans (hv₂ (A₁.mulVec y + x₁))
    have hL : (∑ y' : QubitBasis k₁, if A₁.mulVec y + x₁ = A₁.mulVec y' + x₁ then u₁ y' else 0) =
        u₁ y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'
        have hne : A₁.mulVec y + x₁ ≠ A₁.mulVec y' + x₁ := fun heq ↦
          hy' (h1_inj (add_right_cancel heq)).symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : (∑ y' : QubitBasis k₁, if A₁.mulVec y + x₁ = A₁.mulVec y' + x₁ then u₂ y' else 0) =
        u₂ y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'
        have hne : A₁.mulVec y + x₁ ≠ A₁.mulVec y' + x₁ := fun heq ↦
          hy' (h1_inj (add_right_cancel heq)).symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR] at hv_eq
    simpa [castBasis_rfl] using hv_eq

end DecZX
end Papers.arxiv_2508_04296
