module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Melvin Kallmayer, Leo
   Wennmann, "A Simple Algorithm for Trimmed Multipoint Evaluation", arXiv:2507.00196,
   https://arxiv.org/abs/2507.00196. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2507_00196.ExtendedBinomial
public import Papers.arxiv_2507_00196.FieldQuery
public import Papers.arxiv_2507_00196.TrimmedEvaluation
public import Papers.arxiv_2507_00196.VandermondeLU
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trimmed Interpolation (`Algorithm 2`, `Theorem 2`, `Lemma 4`) and Non-Vacuity Witnesses

Formalization of Algorithm 2 (`algo:TrimmedInt`), Lemma `lem:TICorrectness`, the matching
running-time analysis (`main.tex:574`), and Theorem `thm:trimmed-int` from Section 3.3 of
*A Simple Algorithm for Trimmed Multipoint Evaluation* (`arXiv:2507.00196`), together with
uniqueness, evaluation/interpolation inverse identities, and concrete non-degenerate witnesses
over `ℚ` and `ZMod 5`.

## Main definitions

* `Papers.arxiv_2507_00196.trimmedIntProg`: recursive trimmed interpolation algorithm
  (`algo:TrimmedInt`) in `FreeM (FieldQuery F)` requiring only `[Zero F] [One F]`.
* `Papers.arxiv_2507_00196.intPolyFactor`: explicit cubic polynomial factor
  `11 * (d + 1) ^ 3 + 4 * (d + 1)` bounding non-recursive field operations per grid point.

## Main results

* `Papers.arxiv_2507_00196.trimmedIntProg_congr`: `trimmedIntProg` reads only the
  $\binom{n}{\le D}_d$ evaluations indexed by `trimmedIndices n D d`.
* `Papers.arxiv_2507_00196.eq_of_eval_trimmedGrid_eq`: uniqueness of a trimmed polynomial
  determined by its evaluations on a trimmed grid.
* `Papers.arxiv_2507_00196.trimmedIntProg_correct` and `trimmedIntProg_noDivZero`:
  Lemma `lem:TICorrectness` (`main.tex:544-572`) and division-by-zero safety.
* `Papers.arxiv_2507_00196.trimmedIntProg_countQueries_le`:
  running-time bound (`main.tex:574`) under every oracle.
* `Papers.arxiv_2507_00196.trimmed_interpolation`:
  Theorem `thm:trimmed-int` (`main.tex:535-539`).
* `Papers.arxiv_2507_00196.trimmed_eval_int_witness_rat` and `trimmed_eval_int_witness_zmod`:
  non-degenerate joint-hypothesis witnesses (`n = 2, d = 2, D = 2`) over `ℚ` and `ZMod p`.
-/

public section

namespace Papers.arxiv_2507_00196

universe u

open Cslib Finset

/-! ### Algorithm 2: `TrimmedInterpolation` -/

/-- **Algorithm 2 (`TrimmedInterpolation`, `algo:TrimmedInt`, `main.tex:464-529`)** in the
unit-cost field-operation model `FreeM (FieldQuery F)`. Takes raw grid coordinates `z` and
evaluations `α`, and computes the coefficient array of the unique trimmed interpolating
polynomial on `trimmedList n D d`. -/
@[expose] def trimmedIntProg {F : Type u} [Zero F] [One F] :
    (n d : ℕ) → (D : ℤ) →
    (Fin n → Fin (d + 1) → F) →
    ((Fin n → Fin (d + 1)) → F) →
    FreeM (FieldQuery F) ((Fin n → Fin (d + 1)) → F)
  | 0, _, D, _, α =>
    if 0 ≤ D then pure fun _ ↦ α Fin.elim0 else pure fun _ ↦ 0
  | n + 1, d, D, z, α =>
    if D < 0 then
      pure fun _ ↦ 0
    else do
      -- Line 2: Compute UL decomposition V(z_{n,0}, ..., z_{n,d})⁻¹ = U * L
      let ul ← vandermondeInvULProg d (z (Fin.last n))
      let U := ul.1
      let L := ul.2
      -- Lines 3–4: Compute β_{(ℓ', j)} = ∑_{m=0}^j L_{j,m} α_{(ℓ', m)}
      let β ← tabulateFin (d + 1) fun j ↦
        tabulateList (trimmedList n (D - (j : ℕ)) d) fun ℓ' ↦
          dotFilterProg (d + 1)
            (fun m ↦ decide (m ≤ j))
            (fun m ↦ L j m)
            (fun m ↦ α (Fin.snoc ℓ' m))
      -- Lines 5–6: Recursively interpolate Q_j of total degree ≤ D - j
      let q ← tabulateFin (d + 1) fun j ↦
        trimmedIntProg n d (D - (j : ℕ)) (Fin.init z) (β j)
      -- Lines 7–8: Compute P_i = ∑_{m=i}^d U_{i,m} Q_m and assemble P = ∑ P_i X_n^i
      tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
        let ℓ' := Fin.init ℓ
        let i := ℓ (Fin.last n)
        dotFilterProg (d + 1)
          (fun m ↦ decide (i ≤ m ∧ (indexWeight ℓ' : ℤ) + (m : ℕ) ≤ D))
          (fun m ↦ U i m)
          (fun m ↦ q m ℓ')

/-- Explicit polynomial factor $M_{\mathrm{int}}(d) = 11(d+1)^3 + 4(d+1)$ in the
$O^*\!\left(\binom{n}{\le D}_d\right)$ field-operation bound for `trimmedIntProg`. -/
@[expose] def intPolyFactor (d : ℕ) : ℕ :=
  11 * (d + 1) ^ 3 + 4 * (d + 1)

/-- `trimmedIntProg` depends only on the evaluations `α` at `trimmedIndices n D d`. -/
theorem trimmedIntProg_congr {F : Type u} [Zero F] [One F] :
    ∀ (n d : ℕ) (D : ℤ) (z : Fin n → Fin (d + 1) → F)
      {α₁ α₂ : (Fin n → Fin (d + 1)) → F},
      (∀ ℓ ∈ trimmedIndices n D d, α₁ ℓ = α₂ ℓ) →
      trimmedIntProg n d D z α₁ = trimmedIntProg n d D z α₂
  | 0, d, D, z, α₁, α₂, h => by
    dsimp only [trimmedIntProg]
    split_ifs with hD
    · congr 1
      funext _
      exact h Fin.elim0 (by simp [hD])
    · rfl
  | n + 1, d, D, z, α₁, α₂, h => by
    dsimp only [trimmedIntProg]
    split_ifs with hD
    · rfl
    · congr 1
      funext ul
      congr 1
      · congr 1
        funext j
        refine tabulateList_congr _ fun ℓ' hℓ' ↦ ?_
        rw [mem_trimmedList] at hℓ'
        refine dotFilterProg_congr (d + 1) _ (fun _ _ ↦ rfl) fun m hm ↦ ?_
        simp only [decide_eq_true_eq] at hm
        have hmle : (m : ℕ) ≤ (j : ℕ) := hm
        exact h (Fin.snoc ℓ' m) (by rw [mem_trimmedIndices, indexWeight_snoc]; omega)

/-! ### Uniqueness of trimmed polynomial interpolation -/

private theorem ofTrimmedCoeffs_eq_zero_of_eval_zero {F : Type u} [Field F] :
    ∀ (n d : ℕ) (D : ℤ) (Z : Grid F n d) (c : (Fin n → Fin (d + 1)) → F),
      (∀ ℓ ∈ trimmedIndices n D d,
        MvPolynomial.eval (Z.evalPoint ℓ) (ofTrimmedCoeffs D c) = 0) →
      ofTrimmedCoeffs D c = 0
  | 0, d, D, Z, c, h => by
    by_cases hD : 0 ≤ D
    · have hmem : Fin.elim0 ∈ trimmedIndices 0 D d := by simp [hD]
      have h0 := h Fin.elim0 hmem
      rw [ofTrimmedCoeffs_zero_eq_C hD c] at h0 ⊢
      simp only [MvPolynomial.eval_C] at h0
      simp [h0]
    · exact ofTrimmedCoeffs_eq_zero_of_neg (not_le.mp hD) c
  | n + 1, d, D, Z, c, h => by
    by_cases hD : D < 0
    · exact ofTrimmedCoeffs_eq_zero_of_neg hD c
    · push Not at hD
      have hlu := eval_vandermondeLUProg Z.lastCoord_injective
      set L := ((vandermondeLUProg d Z.lastCoord).eval FieldQuery.honest).1
      set U := ((vandermondeLUProg d Z.lastCoord).eval FieldQuery.honest).2
      have hL_lower : L.IsLowerTriangular := hlu.1
      have hL_diag : ∀ i, L i i = 1 := hlu.2.1
      have hU_upper : U.IsUpperTriangular := hlu.2.2.1
      have hU_diag : ∀ i, U i i ≠ 0 := hlu.2.2.2.1
      have hLU_eq : L * U = Matrix.vandermonde Z.lastCoord := hlu.2.2.2.2.1
      have hUinv := eval_invUpperTriProg hU_upper hU_diag
      set Uinv := (invUpperTriProg (d + 1) U).eval FieldQuery.honest
      let Q : Fin (d + 1) → MvPolynomial (Fin n) F := fun j ↦
        ∑ i : Fin (d + 1), MvPolynomial.C (U j i) * sliceLastPoly D c i
      let qCoeff : Fin (d + 1) → (Fin n → Fin (d + 1)) → F := fun j ℓ' ↦
        ∑ i : Fin (d + 1),
          if j ≤ i ∧ (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D then U j i * c (Fin.snoc ℓ' i) else 0
      have hQeq : ∀ j : Fin (d + 1), ofTrimmedCoeffs (D - (j : ℕ)) (qCoeff j) = Q j :=
        fun j ↦ ofTrimmedCoeffs_upperMul D hU_upper c j
      -- Show `eval (Z.init.evalPoint ℓ') (Q j) = 0` for all `j` and
      -- `ℓ' ∈ trimmedIndices n (D - j) d` by strong induction on `j.val`.
      have hQeval : ∀ (k : ℕ) (j : Fin (d + 1)), (j : ℕ) = k →
          ∀ ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d,
            MvPolynomial.eval (Z.init.evalPoint ℓ') (Q j) = 0 := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro j hjk ℓ' hℓ'
          have hsnoc : Fin.snoc ℓ' j ∈ trimmedIndices (n + 1) D d := by
            rw [mem_trimmedIndices] at hℓ' ⊢
            rw [indexWeight_snoc]
            omega
          have hP0 := h (Fin.snoc ℓ' j) hsnoc
          rw [Grid.evalPoint_snoc, eval_ofTrimmedCoeffs_snoc] at hP0
          have hLU_sum :
              ∑ i : Fin (d + 1), L j i * MvPolynomial.eval (Z.init.evalPoint ℓ') (Q i) = 0 := by
            calc ∑ i : Fin (d + 1), L j i * MvPolynomial.eval (Z.init.evalPoint ℓ') (Q i)
                = ∑ i : Fin (d + 1), L j i *
                    ∑ m : Fin (d + 1), U i m *
                      MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    simp [Q, map_sum, map_mul]
              _ = ∑ m : Fin (d + 1), (∑ i : Fin (d + 1), L j i * U i m) *
                    MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) := by
                    simp_rw [Finset.mul_sum, ← mul_assoc]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_mul]
              _ = ∑ m : Fin (d + 1),
                    MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) *
                      Z.lastCoord j ^ (m : ℕ) := by
                    refine Finset.sum_congr rfl fun m _ ↦ by
                      rw [← Matrix.mul_apply, hLU_eq, Matrix.vandermonde_apply, mul_comm]
              _ = 0 := hP0
          have hsingle :
              ∑ i : Fin (d + 1), L j i * MvPolynomial.eval (Z.init.evalPoint ℓ') (Q i) =
                L j j * MvPolynomial.eval (Z.init.evalPoint ℓ') (Q j) := by
            rw [Finset.sum_eq_single j]
            · intro i _ hij
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · have hℓ'i : ℓ' ∈ trimmedIndices n (D - (i : ℕ)) d := by
                  rw [mem_trimmedIndices] at hℓ' ⊢
                  have : (i : ℕ) < (j : ℕ) := hlt
                  omega
                have hQi0 := ih (i : ℕ) (by omega) i rfl ℓ' hℓ'i
                rw [hQi0, mul_zero]
              · have hL0 : L j i = 0 := hL_lower hgt
                rw [hL0, zero_mul]
            · intro habs; exact absurd (Finset.mem_univ j) habs
          rw [hsingle, hL_diag j, one_mul] at hLU_sum
          exact hLU_sum
      -- By induction hypothesis on `n`, every `Q j = 0`.
      have hQzero : ∀ j : Fin (d + 1), Q j = 0 := fun j ↦ by
        rw [← hQeq j]
        exact ofTrimmedCoeffs_eq_zero_of_eval_zero n d (D - (j : ℕ)) Z.init (qCoeff j)
          fun ℓ' hℓ' ↦ by rw [hQeq j]; exact hQeval (j : ℕ) j rfl ℓ' hℓ'
      -- Therefore every coefficient `c ℓ` for `ℓ ∈ trimmedIndices (n + 1) D d` vanishes.
      suffices hc0 : ∀ ℓ ∈ trimmedIndices (n + 1) D d, c ℓ = 0 by
        exact ofTrimmedCoeffs_eq_zero_of_all_zero D hc0
      intro ℓ hℓ
      set ℓ' := Fin.init ℓ
      set i₀ := ℓ (Fin.last n)
      let v : Fin (d + 1) → F := fun i ↦
        if (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D then c (Fin.snoc ℓ' i) else 0
      have hUv : ∀ j : Fin (d + 1), ∑ i : Fin (d + 1), U j i * v i = 0 := by
        intro j
        by_cases hℓ'j : ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d
        · have hcoeff : (Q j).coeff (toFinsupp ℓ') = 0 := by rw [hQzero j]; simp
          rw [← hQeq j, coeff_ofTrimmedCoeffs, ite_eq_left hℓ'j] at hcoeff
          rw [← hcoeff]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [v]
          by_cases hji : j ≤ i
          · by_cases hsum : (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D
            · rw [ite_eq_left hsum, ite_eq_left ⟨hji, hsum⟩]
            · rw [ite_eq_right hsum, mul_zero, ite_eq_right (fun h ↦ hsum h.2)]
          · have hU0 : U j i = 0 := hU_upper (lt_of_not_ge hji)
            rw [hU0, zero_mul, ite_eq_right (fun h ↦ hji h.1)]
        · rw [mem_trimmedIndices] at hℓ'j
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hji : j ≤ i
          · have hgt : ¬(indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D := by
              have : (j : ℕ) ≤ (i : ℕ) := hji
              omega
            simp [v, hgt]
          · have hU0 : U j i = 0 := hU_upper (lt_of_not_ge hji)
            rw [hU0, zero_mul]
      have hv0 : v i₀ = 0 := by
        calc v i₀ = ∑ i : Fin (d + 1), (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) i₀ i * v i := by
              rw [Finset.sum_eq_single i₀]
              · simp [Matrix.one_apply_eq]
              · intro i _ hi; simp [Matrix.one_apply_ne hi.symm]
              · intro habs; exact absurd (Finset.mem_univ i₀) habs
          _ = ∑ i : Fin (d + 1), (∑ j : Fin (d + 1), Uinv i₀ j * U j i) * v i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Matrix.mul_apply, hUinv.2.2.2]
          _ = ∑ j : Fin (d + 1), Uinv i₀ j * (∑ i : Fin (d + 1), U j i * v i) := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
          _ = 0 := by simp [hUv]
      have hsnoc_mem : (indexWeight ℓ' : ℤ) + (i₀ : ℕ) ≤ D := by
        rw [mem_trimmedIndices] at hℓ
        have hw : indexWeight ℓ = indexWeight ℓ' + (i₀ : ℕ) := by
          simpa [ℓ', i₀, Fin.snoc_init_self] using indexWeight_snoc ℓ' i₀
        omega
      simpa [v, hsnoc_mem, ℓ', i₀, Fin.snoc_init_self] using hv0

/-- **Uniqueness of trimmed interpolation**: two `n`-variate polynomials of individual degree `≤ d`
and total degree `≤ D` that agree on all points `Z_ℓ` (`ℓ ∈ trimmedIndices n D d`) are equal. -/
theorem eq_of_eval_trimmedGrid_eq {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) {P₁ P₂ : MvPolynomial (Fin n) F}
    (hP₁ : IsTrimmedPoly P₁ d D) (hP₂ : IsTrimmedPoly P₂ d D)
    (heq : ∀ ℓ ∈ trimmedIndices n (D : ℤ) d,
      MvPolynomial.eval (Z.evalPoint ℓ) P₁ = MvPolynomial.eval (Z.evalPoint ℓ) P₂) :
    P₁ = P₂ := by
  have hsub : IsTrimmedPoly (P₁ - P₂) d D := isTrimmedPoly_sub hP₁ hP₂
  have hzero : ofTrimmedCoeffs (D : ℤ) (toTrimmedCoeffs d (P₁ - P₂)) = 0 := by
    refine ofTrimmedCoeffs_eq_zero_of_eval_zero n d (D : ℤ) Z (toTrimmedCoeffs d (P₁ - P₂))
      fun ℓ hℓ ↦ ?_
    rw [ofTrimmedCoeffs_toTrimmedCoeffs hsub, map_sub, heq ℓ hℓ, sub_self]
  rw [ofTrimmedCoeffs_toTrimmedCoeffs hsub] at hzero
  exact sub_eq_zero.mp hzero

/-! ### Correctness of `TrimmedInterpolation` (`lem:TICorrectness`) -/

/-- Auxiliary correctness and division-by-zero safety of `trimmedIntProg` for all `D : ℤ`. -/
theorem trimmedIntProg_eval_and_noDivZero {F : Type u} [Field F] :
    ∀ (n d : ℕ) (D : ℤ) (Z : Grid F n d) (α : (Fin n → Fin (d + 1)) → F),
      (∀ ℓ ∈ trimmedIndices n D d,
        MvPolynomial.eval (Z.evalPoint ℓ)
          (ofTrimmedCoeffs D ((trimmedIntProg n d D Z.coord α).eval FieldQuery.honest)) = α ℓ) ∧
      NoDivZero FieldQuery.honest (trimmedIntProg n d D Z.coord α)
  | 0, d, D, Z, α => by
    dsimp only [trimmedIntProg]
    split_ifs with hD
    · refine ⟨fun ℓ _ ↦ ?_, noDivZero_pure FieldQuery.honest _⟩
      have hℓ : ℓ = Fin.elim0 := funext fun i ↦ i.elim0
      subst hℓ
      have hset : trimmedIndices 0 D d = {Fin.elim0} := by
        ext x
        have hx : x = Fin.elim0 := funext fun i ↦ i.elim0
        subst hx
        simp [hD]
      simp [eval_ofTrimmedCoeffs, hset]
    · refine ⟨fun ℓ hℓ ↦ ?_, noDivZero_pure FieldQuery.honest _⟩
      rw [trimmedIndices_eq_empty_of_neg (not_le.mp hD)] at hℓ
      simp at hℓ
  | n + 1, d, D, Z, α => by
    dsimp only [trimmedIntProg]
    split_ifs with hD
    · refine ⟨fun ℓ hℓ ↦ ?_, noDivZero_pure FieldQuery.honest _⟩
      rw [trimmedIndices_eq_empty_of_neg hD] at hℓ
      simp at hℓ
    · have hul := eval_vandermondeInvULProg Z.lastCoord_injective
      set U := ((vandermondeInvULProg d Z.lastCoord).eval FieldQuery.honest).1
      set L := ((vandermondeInvULProg d Z.lastCoord).eval FieldQuery.honest).2
      have hU_upper : U.IsUpperTriangular := hul.1
      have hL_lower : L.IsLowerTriangular := hul.2.2.1
      obtain ⟨Linv, hLinv_lower, _, hLinvL, _, hVU⟩ := hul.2.2.2.2.2.2.1
      set βProg : Fin (d + 1) → FreeM (FieldQuery F) ((Fin n → Fin (d + 1)) → F) := fun j ↦
        tabulateList (trimmedList n (D - (j : ℕ)) d) fun ℓ' ↦
          dotFilterProg (d + 1)
            (fun m ↦ decide (m ≤ j))
            (fun m ↦ L j m)
            (fun m ↦ α (Fin.snoc ℓ' m))
      set β : Fin (d + 1) → (Fin n → Fin (d + 1)) → F :=
        (tabulateFin (d + 1) βProg).eval FieldQuery.honest
      have hβ_mem : ∀ (j : Fin (d + 1)) (ℓ' : Fin n → Fin (d + 1)),
          ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d →
          β j ℓ' = ∑ r : Fin (d + 1), L j r * α (Fin.snoc ℓ' r) := by
        intro j ℓ' hℓ'
        have hmem : ℓ' ∈ trimmedList n (D - (j : ℕ)) d :=
          mem_trimmedList_iff_mem_trimmedIndices.mpr hℓ'
        simp only [β, βProg, eval_tabulateFin, eval_tabulateList_of_mem _ _ _ hmem,
          eval_dotFilterProg]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hrj : r ≤ j
        · rw [ite_eq_left (decide_eq_true hrj)]
        · rw [ite_eq_right (by simpa using hrj)]
          have hL0 : L j r = 0 := hL_lower (lt_of_not_ge hrj)
          rw [hL0, zero_mul]
      have hih : ∀ j : Fin (d + 1),
          (∀ ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d,
            MvPolynomial.eval (Z.init.evalPoint ℓ')
              (ofTrimmedCoeffs (D - (j : ℕ))
                ((trimmedIntProg n d (D - (j : ℕ)) Z.init.coord (β j)).eval FieldQuery.honest)) =
              β j ℓ') ∧
          NoDivZero FieldQuery.honest
            (trimmedIntProg n d (D - (j : ℕ)) Z.init.coord (β j)) := fun j ↦
        trimmedIntProg_eval_and_noDivZero n d (D - (j : ℕ)) Z.init (β j)
      set q : Fin (d + 1) → (Fin n → Fin (d + 1)) → F :=
        (tabulateFin (d + 1) fun j ↦
          trimmedIntProg n d (D - (j : ℕ)) Z.init.coord (β j)).eval FieldQuery.honest
      set c := (tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
        dotFilterProg (d + 1)
          (fun m ↦ decide (ℓ (Fin.last n) ≤ m ∧
            (indexWeight (Fin.init ℓ) : ℤ) + (m : ℕ) ≤ D))
          (fun m ↦ U (ℓ (Fin.last n)) m)
          (fun m ↦ q m (Fin.init ℓ))).eval FieldQuery.honest
      have hc_eq_eval :
          (do
            let ul ← vandermondeInvULProg d (Z.coord (Fin.last n))
            let β' ← tabulateFin (d + 1) fun j ↦
              tabulateList (trimmedList n (D - (j : ℕ)) d) fun ℓ' ↦
                dotFilterProg (d + 1) (fun m ↦ decide (m ≤ j)) (fun m ↦ ul.2 j m)
                  (fun m ↦ α (Fin.snoc ℓ' m))
            let q' ← tabulateFin (d + 1) fun j ↦
              trimmedIntProg n d (D - (j : ℕ)) (Fin.init Z.coord) (β' j)
            tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
              dotFilterProg (d + 1)
                (fun m ↦ decide (ℓ (Fin.last n) ≤ m ∧
                  (indexWeight (Fin.init ℓ) : ℤ) + (m : ℕ) ≤ D))
                (fun m ↦ ul.1 (ℓ (Fin.last n)) m)
                (fun m ↦ q' m (Fin.init ℓ))).eval FieldQuery.honest = c := by
        simp only [FreeM.eval_bind]
        rfl
      -- Identify each slice `sliceLastPoly D c i = ∑ m, U_{i,m} Q_m`.
      have hslice : ∀ i : Fin (d + 1),
          sliceLastPoly D c i =
            ∑ m : Fin (d + 1),
              MvPolynomial.C (U i m) * ofTrimmedCoeffs (D - (m : ℕ)) (q m) := by
        intro i
        have hcongr : sliceLastPoly D c i =
            ofTrimmedCoeffs (D - (i : ℕ)) fun ℓ' ↦
              ∑ m : Fin (d + 1),
                if i ≤ m ∧ (indexWeight ℓ' : ℤ) + (m : ℕ) ≤ D then U i m * q m ℓ' else 0 := by
          rw [sliceLastPoly_eq_ofTrimmedCoeffs]
          refine ofTrimmedCoeffs_congr (D - (i : ℕ)) fun ℓ' hℓ' ↦ ?_
          have hsnoc : Fin.snoc ℓ' i ∈ trimmedList (n + 1) D d := by
            rw [mem_trimmedList, indexWeight_snoc]
            rw [mem_trimmedIndices] at hℓ'
            omega
          simp only [c, eval_tabulateList_of_mem _ _ _ hsnoc, eval_dotFilterProg,
            Fin.init_snoc, Fin.snoc_last, decide_eq_true_eq]
        rw [hcongr]
        classical
        ext mon
        rw [MvPolynomial.coeff_sum]
        by_cases hmon : (∀ r : Fin n, mon r ≤ d) ∧ ((∑ r : Fin n, mon r : ℕ) : ℤ) ≤ D - (i : ℕ)
        · let ℓ' : Fin n → Fin (d + 1) := fun r ↦ ⟨mon r, Nat.lt_succ_of_le (hmon.1 r)⟩
          have hmeq : toFinsupp ℓ' = mon := by ext r; simp [ℓ']
          have hℓ'mem : ℓ' ∈ trimmedIndices n (D - (i : ℕ)) d := by
            rw [mem_trimmedIndices]; exact hmon.2
          rw [← hmeq, coeff_ofTrimmedCoeffs, ite_eq_left hℓ'mem]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [MvPolynomial.coeff_C_mul, coeff_ofTrimmedCoeffs]
          simp only [mem_trimmedIndices]
          by_cases him : i ≤ m
          · by_cases hsum : (indexWeight ℓ' : ℤ) + (m : ℕ) ≤ D
            · have hle : (indexWeight ℓ' : ℤ) ≤ D - (m : ℕ) := by omega
              rw [ite_eq_left ⟨him, hsum⟩, ite_eq_left hle]
            · have hgt : ¬(indexWeight ℓ' : ℤ) ≤ D - (m : ℕ) := by omega
              rw [ite_eq_right (fun h ↦ hsum h.2), ite_eq_right hgt, mul_zero]
          · have hU0 : U i m = 0 := hU_upper (lt_of_not_ge him)
            rw [ite_eq_right (fun h ↦ him h.1), hU0, zero_mul]
        · rw [coeff_ofTrimmedCoeffs_eq_zero (D - (i : ℕ)) _ hmon, Eq.comm, Finset.sum_eq_zero]
          intro m _
          rw [MvPolynomial.coeff_C_mul]
          by_cases him : i ≤ m
          · have hmon' : ¬((∀ r : Fin n, mon r ≤ d) ∧
                ((∑ r : Fin n, mon r : ℕ) : ℤ) ≤ D - (m : ℕ)) := by
              intro h
              apply hmon
              have him' : (i : ℕ) ≤ (m : ℕ) := him
              exact ⟨h.1, by omega⟩
            rw [coeff_ofTrimmedCoeffs_eq_zero _ _ hmon', mul_zero]
          · have hU0 : U i m = 0 := hU_upper (lt_of_not_ge him)
            rw [hU0, zero_mul]
      refine ⟨fun ℓ hℓ ↦ ?_, ?_⟩
      · rw [hc_eq_eval]
        set ℓ' := Fin.init ℓ
        set j := ℓ (Fin.last n)
        have hℓsnoc : Fin.snoc ℓ' j = ℓ := Fin.snoc_init_self ℓ
        have hwt : (indexWeight ℓ' : ℤ) + (j : ℕ) ≤ D := by
          rw [mem_trimmedIndices] at hℓ
          have hw : indexWeight ℓ = indexWeight ℓ' + (j : ℕ) := by
            simpa [hℓsnoc] using indexWeight_snoc ℓ' j
          omega
        -- Follow `main.tex:559-570` step by step.
        calc MvPolynomial.eval (Z.evalPoint ℓ) (ofTrimmedCoeffs D c)
            = MvPolynomial.eval (Fin.snoc (Z.init.evalPoint ℓ') (Z.lastCoord j))
                (ofTrimmedCoeffs D c) := by
                rw [← Grid.evalPoint_snoc, hℓsnoc]
          _ = ∑ i : Fin (d + 1),
                MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c i) *
                  Z.lastCoord j ^ (i : ℕ) := eval_ofTrimmedCoeffs_snoc D c _ _
          _ = ∑ i : Fin (d + 1), (Matrix.vandermonde Z.lastCoord) j i *
                ∑ m : Fin (d + 1), U i m *
                  MvPolynomial.eval (Z.init.evalPoint ℓ')
                    (ofTrimmedCoeffs (D - (m : ℕ)) (q m)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hslice i, Matrix.vandermonde_apply, mul_comm]
                simp [map_sum, map_mul]
          _ = ∑ m : Fin (d + 1),
                (∑ i : Fin (d + 1), (Matrix.vandermonde Z.lastCoord) j i * U i m) *
                  MvPolynomial.eval (Z.init.evalPoint ℓ')
                    (ofTrimmedCoeffs (D - (m : ℕ)) (q m)) := by
                simp_rw [Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_mul]
          _ = ∑ m : Fin (d + 1), Linv j m *
                MvPolynomial.eval (Z.init.evalPoint ℓ')
                  (ofTrimmedCoeffs (D - (m : ℕ)) (q m)) := by
                refine Finset.sum_congr rfl fun m _ ↦ by rw [← Matrix.mul_apply, hVU]
          _ = ∑ m : Fin (d + 1), Linv j m *
                ∑ r : Fin (d + 1), L m r * α (Fin.snoc ℓ' r) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                by_cases hmj : m ≤ j
                · have hℓ'm : ℓ' ∈ trimmedIndices n (D - (m : ℕ)) d := by
                    rw [mem_trimmedIndices]
                    have : (m : ℕ) ≤ (j : ℕ) := hmj
                    omega
                  have hqm : MvPolynomial.eval (Z.init.evalPoint ℓ')
                      (ofTrimmedCoeffs (D - (m : ℕ)) (q m)) = β m ℓ' := by
                    simpa [q, eval_tabulateFin] using (hih m).1 ℓ' hℓ'm
                  rw [hqm, hβ_mem m ℓ' hℓ'm]
                · have hLinv0 : Linv j m = 0 := hLinv_lower (lt_of_not_ge hmj)
                  rw [hLinv0, zero_mul, zero_mul]
          _ = ∑ r : Fin (d + 1), (∑ m : Fin (d + 1), Linv j m * L m r) * α (Fin.snoc ℓ' r) := by
                simp_rw [Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]
          _ = ∑ r : Fin (d + 1),
                (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) j r * α (Fin.snoc ℓ' r) := by
                refine Finset.sum_congr rfl fun r _ ↦ by rw [← Matrix.mul_apply, hLinvL]
          _ = α (Fin.snoc ℓ' j) := by
                rw [Finset.sum_eq_single j]
                · simp [Matrix.one_apply_eq]
                · intro r _ hr; simp [Matrix.one_apply_ne hr.symm]
                · intro habs; exact absurd (Finset.mem_univ j) habs
          _ = α ℓ := by rw [hℓsnoc]
      · refine noDivZero_bind FieldQuery.honest hul.2.2.2.2.2.2.2 ?_
        refine noDivZero_bind FieldQuery.honest
          (noDivZero_tabulateFin FieldQuery.honest (d + 1) _ fun j ↦
            noDivZero_tabulateList FieldQuery.honest _ _ fun ℓ' _ ↦
              noDivZero_dotFilterProg FieldQuery.honest _ _ _ _) ?_
        refine noDivZero_bind FieldQuery.honest
          (noDivZero_tabulateFin FieldQuery.honest (d + 1) _ fun j ↦ (hih j).2) ?_
        exact noDivZero_tabulateList FieldQuery.honest _ _ fun ℓ _ ↦
          noDivZero_dotFilterProg FieldQuery.honest _ _ _ _

/-- **Lemma `lem:TICorrectness` (`main.tex:544-572`)**: given evaluations `α` on
`trimmedIndices n D d` and a grid `Z`, `trimmedIntProg` outputs the coefficients of the unique
`n`-variate polynomial `P` with individual degree `≤ d` and total degree `≤ D` such that
`P(Z_ℓ) = α ℓ` for all `ℓ ∈ trimmedIndices n D d`. -/
theorem trimmedIntProg_correct {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) (α : (Fin n → Fin (d + 1)) → F) :
    let P := ofTrimmedCoeffs (D : ℤ)
      ((trimmedIntProg n d (D : ℤ) Z.coord α).eval FieldQuery.honest)
    IsTrimmedPoly P d D ∧
      (∀ ℓ ∈ trimmedIndices n (D : ℤ) d, MvPolynomial.eval (Z.evalPoint ℓ) P = α ℓ) ∧
      (∀ Q : MvPolynomial (Fin n) F, IsTrimmedPoly Q d D →
        (∀ ℓ ∈ trimmedIndices n (D : ℤ) d, MvPolynomial.eval (Z.evalPoint ℓ) Q = α ℓ) →
        Q = P) := by
  intro P
  have hP : IsTrimmedPoly P d D := ofTrimmedCoeffs_isTrimmedPoly _
  have heval : ∀ ℓ ∈ trimmedIndices n (D : ℤ) d, MvPolynomial.eval (Z.evalPoint ℓ) P = α ℓ :=
    (trimmedIntProg_eval_and_noDivZero n d (D : ℤ) Z α).1
  refine ⟨hP, heval, fun Q hQ hQeval ↦
    eq_of_eval_trimmedGrid_eq Z hQ hP fun ℓ hℓ ↦ (hQeval ℓ hℓ).trans (heval ℓ hℓ).symm⟩

/-- `trimmedIntProg` never divides by zero on any valid grid `Z`. -/
theorem trimmedIntProg_noDivZero {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) (α : (Fin n → Fin (d + 1)) → F) :
    NoDivZero FieldQuery.honest (trimmedIntProg n d (D : ℤ) Z.coord α) :=
  (trimmedIntProg_eval_and_noDivZero n d (D : ℤ) Z α).2

/-! ### Running Time of `TrimmedInterpolation` (`main.tex:574`) -/

/-- **Running Time of `TrimmedInterpolation` (`main.tex:574`)**: under every field-operation
oracle, `trimmedIntProg` performs at most `extendedBinomLe n D d * intPolyFactor d * n` field
operations, i.e., $O^*\!\left(\binom{n}{\le D}_d\right)$ field operations. -/
theorem trimmedIntProg_countQueries_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) :
    ∀ (n d : ℕ) (D : ℤ) (z : Fin n → Fin (d + 1) → F) (α : (Fin n → Fin (d + 1)) → F),
      (trimmedIntProg n d D z α).countQueries oracle ≤
        extendedBinomLe n D d * intPolyFactor d * n
  | 0, d, D, z, α => by
    dsimp only [trimmedIntProg]
    split_ifs <;> simp
  | n + 1, d, D, z, α => by
    dsimp only [trimmedIntProg]
    split_ifs with hD
    · simp
    · push Not at hD
      simp only [FreeM.countQueries_bind, countQueries_tabulateFin]
      set ul := (vandermondeInvULProg d (z (Fin.last n))).eval oracle
      set βProg : Fin (d + 1) → FreeM (FieldQuery F) ((Fin n → Fin (d + 1)) → F) := fun j ↦
        tabulateList (trimmedList n (D - (j : ℕ)) d) fun ℓ' ↦
          dotFilterProg (d + 1)
            (fun m ↦ decide (m ≤ j))
            (fun m ↦ ul.2 j m)
            (fun m ↦ α (Fin.snoc ℓ' m))
      set β := (tabulateFin (d + 1) βProg).eval oracle
      set q := (tabulateFin (d + 1) fun j ↦
        trimmedIntProg n d (D - (j : ℕ)) (Fin.init z) (β j)).eval oracle
      have hul := countQueries_vandermondeInvULProg_le oracle d (z (Fin.last n))
      have hβ :
          ∑ j : Fin (d + 1), (βProg j).countQueries oracle ≤
            extendedBinomLe (n + 1) D d * (2 * (d + 1)) := by
        calc ∑ j : Fin (d + 1), (βProg j).countQueries oracle
            ≤ ∑ j : Fin (d + 1), (trimmedList n (D - (j : ℕ)) d).length * (2 * (d + 1)) :=
              Finset.sum_le_sum fun j _ ↦ countQueries_tabulateList_le oracle _ _ (2 * (d + 1))
                fun ℓ' _ ↦ countQueries_dotFilterProg_le oracle (d + 1) _ _ _
          _ = (∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d) * (2 * (d + 1)) := by
              simp_rw [length_trimmedList, ← Finset.sum_mul]
          _ = extendedBinomLe (n + 1) D d * (2 * (d + 1)) := by
              rw [← extendedBinomLe_succ]
      have hrec :
          ∑ j : Fin (d + 1),
            (trimmedIntProg n d (D - (j : ℕ)) (Fin.init z) (β j)).countQueries oracle ≤
              extendedBinomLe (n + 1) D d * intPolyFactor d * n := by
        calc ∑ j : Fin (d + 1),
              (trimmedIntProg n d (D - (j : ℕ)) (Fin.init z) (β j)).countQueries oracle
            ≤ ∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d * intPolyFactor d * n :=
              Finset.sum_le_sum fun j _ ↦
                trimmedIntProg_countQueries_le oracle n d (D - (j : ℕ)) (Fin.init z) (β j)
          _ = (∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d) * intPolyFactor d * n := by
              rw [Finset.sum_mul, Finset.sum_mul]
          _ = extendedBinomLe (n + 1) D d * intPolyFactor d * n := by
              rw [← extendedBinomLe_succ]
      have hfin :
          (tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
            dotFilterProg (d + 1)
              (fun m ↦ decide (ℓ (Fin.last n) ≤ m ∧
                (indexWeight (Fin.init ℓ) : ℤ) + (m : ℕ) ≤ D))
              (fun m ↦ ul.1 (ℓ (Fin.last n)) m)
              (fun m ↦ q m (Fin.init ℓ))).countQueries oracle ≤
            extendedBinomLe (n + 1) D d * (2 * (d + 1)) := by
        simpa [length_trimmedList] using countQueries_tabulateList_le oracle
          (trimmedList (n + 1) D d) _ (2 * (d + 1)) fun ℓ _ ↦
            countQueries_dotFilterProg_le oracle (d + 1) _ _ _
      have hone : 1 ≤ extendedBinomLe (n + 1) D d := one_le_extendedBinomLe hD
      have hul_scaled :
          11 * (d + 1) ^ 3 ≤ extendedBinomLe (n + 1) D d * (11 * (d + 1) ^ 3) := by
        calc 11 * (d + 1) ^ 3 = 1 * (11 * (d + 1) ^ 3) := (one_mul _).symm
          _ ≤ extendedBinomLe (n + 1) D d * (11 * (d + 1) ^ 3) := Nat.mul_le_mul_right _ hone
      have hgoal :
          extendedBinomLe (n + 1) D d * (11 * (d + 1) ^ 3) +
            extendedBinomLe (n + 1) D d * (2 * (d + 1)) +
            (extendedBinomLe (n + 1) D d * intPolyFactor d * n +
              extendedBinomLe (n + 1) D d * (2 * (d + 1))) =
          extendedBinomLe (n + 1) D d * intPolyFactor d * (n + 1) := by
        simp only [intPolyFactor]
        ring
      change (vandermondeInvULProg d (z (Fin.last n))).countQueries oracle +
          ((∑ j : Fin (d + 1), (βProg j).countQueries oracle) +
            ((∑ j : Fin (d + 1),
                (trimmedIntProg n d (D - (j : ℕ)) (Fin.init z) (β j)).countQueries oracle) +
              (tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
                dotFilterProg (d + 1)
                  (fun m ↦ decide (ℓ (Fin.last n) ≤ m ∧
                    (indexWeight (Fin.init ℓ) : ℤ) + (m : ℕ) ≤ D))
                  (fun m ↦ ul.1 (ℓ (Fin.last n)) m)
                  (fun m ↦ q m (Fin.init ℓ))).countQueries oracle)) ≤ _
      omega

/-- **Theorem `thm:trimmed-int` (Trimmed Interpolation, `main.tex:535-539`)**:
given evaluations `α` on `trimmedIndices n D d` and a grid `Z`, `trimmedIntProg` computes
the unique `n`-variate polynomial `P` with individual degree `≤ d` and total degree `≤ D`
satisfying `P(Z_ℓ) = α ℓ` for all `ℓ ∈ trimmedIndices n D d`, performs no division by zero,
and uses at most `extendedBinomLe n (D : ℤ) d * intPolyFactor d * n` field operations. -/
theorem trimmed_interpolation {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) (α : (Fin n → Fin (d + 1)) → F) :
    let prog := trimmedIntProg n d (D : ℤ) Z.coord α
    let P := ofTrimmedCoeffs (D : ℤ) (prog.eval FieldQuery.honest)
    IsTrimmedPoly P d D ∧
      (∀ ℓ ∈ trimmedIndices n (D : ℤ) d, MvPolynomial.eval (Z.evalPoint ℓ) P = α ℓ) ∧
      (∀ Q : MvPolynomial (Fin n) F, IsTrimmedPoly Q d D →
        (∀ ℓ ∈ trimmedIndices n (D : ℤ) d, MvPolynomial.eval (Z.evalPoint ℓ) Q = α ℓ) →
        Q = P) ∧
      NoDivZero FieldQuery.honest prog ∧
      prog.countQueries FieldQuery.honest ≤
        extendedBinomLe n (D : ℤ) d * intPolyFactor d * n :=
  let hcor := trimmedIntProg_correct Z α
  ⟨hcor.1, hcor.2.1, hcor.2.2,
   trimmedIntProg_noDivZero Z α,
   trimmedIntProg_countQueries_le FieldQuery.honest n d (D : ℤ) Z.coord α⟩

/-- Interpolating the output of `trimmedEvalProg` recovers the exact polynomial `P`. -/
theorem trimmedInt_trimmedEval {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) :
    ofTrimmedCoeffs (D : ℤ)
      ((trimmedIntProg n d (D : ℤ) Z.coord
        ((trimmedEvalProg n d (D : ℤ) Z.coord (toTrimmedCoeffs d P)).eval FieldQuery.honest)).eval
        FieldQuery.honest) = P := by
  have hcor := trimmedIntProg_correct (D := D) Z
    ((trimmedEvalProg n d (D : ℤ) Z.coord (toTrimmedCoeffs d P)).eval FieldQuery.honest)
  exact (hcor.2.2 P hP fun ℓ hℓ ↦ (trimmedEvalProg_correct Z hP hℓ).symm).symm

/-- Evaluating the polynomial interpolated by `trimmedIntProg` recovers `α` on every trimmed
grid point. -/
theorem trimmedEval_trimmedInt {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) (α : (Fin n → Fin (d + 1)) → F)
    {ℓ : Fin n → Fin (d + 1)} (hℓ : ℓ ∈ trimmedIndices n (D : ℤ) d) :
    (trimmedEvalProg n d (D : ℤ) Z.coord
      (toTrimmedCoeffs d (ofTrimmedCoeffs (D : ℤ)
        ((trimmedIntProg n d (D : ℤ) Z.coord α).eval FieldQuery.honest)))).eval
      FieldQuery.honest ℓ = α ℓ := by
  have hcor := trimmedIntProg_correct (D := D) Z α
  rw [trimmedEvalProg_correct Z hcor.1 hℓ]
  exact hcor.2.1 ℓ hℓ

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

/-- Non-degenerate joint-hypothesis witness over `ℚ` with `n = 2`, `d = 2`, `D = 2`:
both `trimmed_multipoint_evaluation` and `trimmed_interpolation` are jointly inhabited on a
bivariate quadratic polynomial with distinct grid coordinates and $\binom{2}{\le 2}_2 = 6$. -/
theorem trimmed_eval_int_witness_rat :
    ∃ (Z : Grid ℚ 2 2) (P : MvPolynomial (Fin 2) ℚ),
      IsTrimmedPoly P 2 2 ∧
      P ≠ 0 ∧
      extendedBinomLe 2 2 2 = 6 ∧
      (∀ ℓ ∈ trimmedIndices 2 2 2,
        (trimmedEvalProg 2 2 2 Z.coord (toTrimmedCoeffs 2 P)).eval FieldQuery.honest ℓ =
          MvPolynomial.eval (Z.evalPoint ℓ) P) ∧
      ofTrimmedCoeffs 2
        ((trimmedIntProg 2 2 2 Z.coord
          ((trimmedEvalProg 2 2 2 Z.coord (toTrimmedCoeffs 2 P)).eval FieldQuery.honest)).eval
          FieldQuery.honest) = P := by
  let Z : Grid ℚ 2 2 :=
    { coord := fun i j ↦ (i : ℚ) + 2 * (j : ℚ)
      injective := fun i a b hab ↦ by
        have h : (a : ℚ) = (b : ℚ) := by linarith
        exact Fin.ext (Nat.cast_injective h) }
  let c : (Fin 2 → Fin 3) → ℚ := fun ℓ ↦ ((ℓ 0 : ℕ) : ℚ) + 2 * ((ℓ 1 : ℕ) : ℚ) + 1
  let P : MvPolynomial (Fin 2) ℚ := ofTrimmedCoeffs (2 : ℤ) c
  have hP : IsTrimmedPoly P 2 2 := ofTrimmedCoeffs_isTrimmedPoly c
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) ℚ ↦
      q.coeff (toFinsupp (fun _ : Fin 2 ↦ (0 : Fin 3)))) h0
    rw [coeff_ofTrimmedCoeffs, ite_eq_left (zero_mem_trimmedIndices (by norm_num))] at hcoeff
    norm_num [c] at hcoeff
  have hcard : extendedBinomLe 2 2 2 = 6 := by
    rw [← length_trimmedList]
    decide
  exact ⟨Z, P, hP, hPne, hcard,
    fun ℓ hℓ ↦ trimmedEvalProg_correct Z hP hℓ,
    trimmedInt_trimmedEval Z hP⟩

/-- Non-degenerate finite-field witness over `ZMod p` for any prime `p ≥ 3` with
`n = 2`, `d = 2`, `D = 2`. -/
theorem trimmed_eval_int_witness_zmod (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ (Z : Grid (ZMod p) 2 2) (P : MvPolynomial (Fin 2) (ZMod p)),
      IsTrimmedPoly P 2 2 ∧
      P ≠ 0 ∧
      NoDivZero FieldQuery.honest
        (trimmedEvalProg 2 2 2 Z.coord (toTrimmedCoeffs 2 P)) ∧
      (∀ ℓ ∈ trimmedIndices 2 2 2,
        (trimmedEvalProg 2 2 2 Z.coord (toTrimmedCoeffs 2 P)).eval FieldQuery.honest ℓ =
          MvPolynomial.eval (Z.evalPoint ℓ) P) := by
  let Z : Grid (ZMod p) 2 2 :=
    { coord := fun _ j ↦ (j : ZMod p)
      injective := fun _ a b hab ↦ by
        have h : a.val % p = b.val % p := by
          have := congrArg ZMod.val hab
          simpa [ZMod.val_natCast] using this
        have ha : a.val < p := by omega
        have hb : b.val < p := by omega
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
        exact Fin.ext h }
  let c : (Fin 2 → Fin 3) → ZMod p := fun _ ↦ 1
  let P : MvPolynomial (Fin 2) (ZMod p) := ofTrimmedCoeffs (2 : ℤ) c
  have hP : IsTrimmedPoly P 2 2 := ofTrimmedCoeffs_isTrimmedPoly c
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) ↦
      q.coeff (toFinsupp (fun _ : Fin 2 ↦ (0 : Fin 3)))) h0
    rw [coeff_ofTrimmedCoeffs, ite_eq_left (zero_mem_trimmedIndices (by norm_num))] at hcoeff
    simp [c] at hcoeff
  exact ⟨Z, P, hP, hPne,
    trimmedEvalProg_noDivZero Z (toTrimmedCoeffs 2 P),
    fun ℓ hℓ ↦ trimmedEvalProg_correct Z hP hℓ⟩

end Papers.arxiv_2507_00196
