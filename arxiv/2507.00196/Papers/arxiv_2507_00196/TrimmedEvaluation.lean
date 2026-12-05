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

public import Papers.arxiv_2507_00196.ExtendedBinomial
public import Papers.arxiv_2507_00196.FieldQuery
public import Papers.arxiv_2507_00196.VandermondeLU
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Trimmed Multipoint Evaluation (`Algorithm 1`, `Theorem 1`, `Lemmas 2–3`)

Formalization of Algorithm 1 (`algo:TrimmedEval`), Lemma `lem:TECorrectness`, Lemma
`lem:TERunningTime`, and Theorem `thm:trimmed-eval` from Section 3.2 of
*A Simple Algorithm for Trimmed Multipoint Evaluation* (`arXiv:2507.00196`).

## Main definitions

* `Papers.arxiv_2507_00196.trimmedEvalProg`: recursive trimmed multipoint evaluation algorithm
  (`algo:TrimmedEval`) in `FreeM (FieldQuery F)` requiring only `[Zero F] [One F]`.
* `Papers.arxiv_2507_00196.evalPolyFactor`: explicit cubic polynomial factor
  `4 * (d + 1) ^ 3 + 4 * (d + 1)` bounding non-recursive field operations per output point.

## Main results

* `Papers.arxiv_2507_00196.trimmedEvalProg_congr`: `trimmedEvalProg` reads only the
  $\binom{n}{\le D}_d$ coefficients indexed by `trimmedIndices n D d`.
* `Papers.arxiv_2507_00196.trimmedEvalProg_correct` and `trimmedEvalProg_noDivZero`:
  Lemma `lem:TECorrectness` (`main.tex:399-432`) and division-by-zero safety.
* `Papers.arxiv_2507_00196.trimmedEvalProg_countQueries_le`:
  Lemma `lem:TERunningTime` (`main.tex:436-460`): at most
  `extendedBinomLe n D d * evalPolyFactor d * n` field operations under every oracle.
* `Papers.arxiv_2507_00196.trimmed_multipoint_evaluation`:
  Theorem `thm:trimmed-eval` (`main.tex:390-394`).
-/

public section

namespace Papers.arxiv_2507_00196

universe u

open Cslib Finset

/-! ### Algorithm 1: `TrimmedEvaluation` -/

/-- **Algorithm 1 (`TrimmedEvaluation`, `algo:TrimmedEval`, `main.tex:302-370`)** in the
unit-cost field-operation model `FreeM (FieldQuery F)`. Takes raw grid coordinates `z` and a
coefficient array `c`, and evaluates the trimmed polynomial on all points of `trimmedList n D d`. -/
@[expose] def trimmedEvalProg {F : Type u} [Zero F] [One F] :
    (n d : ℕ) → (D : ℤ) →
    (Fin n → Fin (d + 1) → F) →
    ((Fin n → Fin (d + 1)) → F) →
    FreeM (FieldQuery F) ((Fin n → Fin (d + 1)) → F)
  | 0, _, D, _, c =>
    if 0 ≤ D then pure fun _ ↦ c Fin.elim0 else pure fun _ ↦ 0
  | n + 1, d, D, z, c =>
    if D < 0 then
      pure fun _ ↦ 0
    else do
      -- Line 4: Compute LU decomposition V(z_{n,0}, ..., z_{n,d}) = L * U
      let lu ← vandermondeLUProg d (z (Fin.last n))
      let L := lu.1
      let U := lu.2
      -- Line 5: Compute Q_j = ∑_{i=j}^d U_{j,i} P_i on trimmedIndices n (D - j) d
      let q ← tabulateFin (d + 1) fun j ↦
        tabulateList (trimmedList n (D - (j : ℕ)) d) fun ℓ' ↦
          dotFilterProg (d + 1)
            (fun i ↦ decide (j ≤ i ∧ (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D))
            (fun i ↦ U j i)
            (fun i ↦ c (Fin.snoc ℓ' i))
      -- Lines 6–7: Recursively evaluate Q_j on trimmedIndices n (D - j) d
      let qEval ← tabulateFin (d + 1) fun j ↦
        trimmedEvalProg n d (D - (j : ℕ)) (Fin.init z) (q j)
      -- Lines 8–9: Recover P(Z_{(ℓ', j)}) = ∑_{i=0}^j L_{j,i} Q_i(Z_{ℓ'})
      tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
        let ℓ' := Fin.init ℓ
        let j := ℓ (Fin.last n)
        dotFilterProg (d + 1)
          (fun i ↦ decide (i ≤ j))
          (fun i ↦ L j i)
          (fun i ↦ qEval i ℓ')

/-- Explicit polynomial factor $M_{\mathrm{eval}}(d) = 4(d+1)^3 + 4(d+1)$ in the
$O^*\!\left(\binom{n}{\le D}_d\right)$ field-operation bound for `trimmedEvalProg`. -/
@[expose] def evalPolyFactor (d : ℕ) : ℕ :=
  4 * (d + 1) ^ 3 + 4 * (d + 1)

/-- `trimmedEvalProg` depends only on the coefficients of `c` at `trimmedIndices n D d`. -/
theorem trimmedEvalProg_congr {F : Type u} [Zero F] [One F] :
    ∀ (n d : ℕ) (D : ℤ) (z : Fin n → Fin (d + 1) → F)
      {c₁ c₂ : (Fin n → Fin (d + 1)) → F},
      (∀ ℓ ∈ trimmedIndices n D d, c₁ ℓ = c₂ ℓ) →
      trimmedEvalProg n d D z c₁ = trimmedEvalProg n d D z c₂
  | 0, d, D, z, c₁, c₂, h => by
    dsimp only [trimmedEvalProg]
    split_ifs with hD
    · congr 1
      funext _
      exact h Fin.elim0 (by simp [hD])
    · rfl
  | n + 1, d, D, z, c₁, c₂, h => by
    dsimp only [trimmedEvalProg]
    split_ifs with hD
    · rfl
    · congr 1
      funext lu
      congr 1
      · congr 1
        funext j
        congr 1
        funext ℓ'
        refine dotFilterProg_congr (d + 1) _ (fun _ _ ↦ rfl) fun i hi ↦ ?_
        simp only [decide_eq_true_eq] at hi
        exact h (Fin.snoc ℓ' i) (by rw [mem_trimmedIndices, indexWeight_snoc]; omega)

/-! ### Correctness of `TrimmedEvaluation` (`lem:TECorrectness`) -/

/-- Upper-triangular combination identity: for any upper-triangular `U`, the polynomial with
trimmed coefficients `q j ℓ' = ∑_{i ≥ j, |ℓ'| + i ≤ D} U_{j,i} c(ℓ', i)` equals
$\sum_{i=0}^{d} U_{j,i} P_i$. -/
theorem ofTrimmedCoeffs_upperMul {F : Type u} [CommRing F] {n d : ℕ} (D : ℤ)
    {U : Matrix (Fin (d + 1)) (Fin (d + 1)) F} (hU : U.IsUpperTriangular)
    (c : (Fin (n + 1) → Fin (d + 1)) → F) (j : Fin (d + 1)) :
    ofTrimmedCoeffs (D - (j : ℕ))
        (fun ℓ' ↦ ∑ i : Fin (d + 1),
          if j ≤ i ∧ (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D then U j i * c (Fin.snoc ℓ' i) else 0) =
      ∑ i : Fin (d + 1), MvPolynomial.C (U j i) * sliceLastPoly D c i := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : (∀ r : Fin n, m r ≤ d) ∧ ((∑ r : Fin n, m r : ℕ) : ℤ) ≤ D - (j : ℕ)
  · let ℓ' : Fin n → Fin (d + 1) := fun r ↦ ⟨m r, Nat.lt_succ_of_le (hm.1 r)⟩
    have hmeq : toFinsupp ℓ' = m := by
      ext r
      simp [ℓ']
    have hℓ'mem : ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d := by
      rw [mem_trimmedIndices]
      exact hm.2
    rw [← hmeq, coeff_ofTrimmedCoeffs, ite_eq_left hℓ'mem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, sliceLastPoly_eq_ofTrimmedCoeffs, coeff_ofTrimmedCoeffs]
    simp only [mem_trimmedIndices]
    by_cases hji : j ≤ i
    · by_cases hsum : (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D
      · have hle : (indexWeight ℓ' : ℤ) ≤ D - (i : ℕ) := by omega
        rw [ite_eq_left ⟨hji, hsum⟩, ite_eq_left hle]
      · have hgt : ¬(indexWeight ℓ' : ℤ) ≤ D - (i : ℕ) := by omega
        rw [ite_eq_right (fun h ↦ hsum h.2), ite_eq_right hgt, mul_zero]
    · have hij : i < j := lt_of_not_ge hji
      have hU0 : U j i = 0 := hU hij
      rw [ite_eq_right (fun h ↦ hji h.1), hU0, zero_mul]
  · rw [coeff_ofTrimmedCoeffs_eq_zero (D - (j : ℕ)) _ hm, Eq.comm, Finset.sum_eq_zero]
    intro i _
    rw [MvPolynomial.coeff_C_mul, sliceLastPoly_eq_ofTrimmedCoeffs]
    by_cases hji : j ≤ i
    · have hm' : ¬((∀ r : Fin n, m r ≤ d) ∧ ((∑ r : Fin n, m r : ℕ) : ℤ) ≤ D - (i : ℕ)) := by
        intro h
        apply hm
        have hji' : (j : ℕ) ≤ (i : ℕ) := hji
        exact ⟨h.1, by omega⟩
      rw [coeff_ofTrimmedCoeffs_eq_zero _ _ hm', mul_zero]
    · have hU0 : U j i = 0 := hU (lt_of_not_ge hji)
      rw [hU0, zero_mul]

/-- Auxiliary correctness and division-by-zero safety of `trimmedEvalProg` for all `D : ℤ`
and arbitrary coefficient arrays `c`. -/
theorem trimmedEvalProg_eval_and_noDivZero {F : Type u} [Field F] :
    ∀ (n d : ℕ) (D : ℤ) (Z : Grid F n d) (c : (Fin n → Fin (d + 1)) → F),
      (∀ ℓ ∈ trimmedIndices n D d,
        (trimmedEvalProg n d D Z.coord c).eval FieldQuery.honest ℓ =
          MvPolynomial.eval (Z.evalPoint ℓ) (ofTrimmedCoeffs D c)) ∧
      NoDivZero FieldQuery.honest (trimmedEvalProg n d D Z.coord c)
  | 0, d, D, Z, c => by
    dsimp only [trimmedEvalProg]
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
  | n + 1, d, D, Z, c => by
    dsimp only [trimmedEvalProg]
    split_ifs with hD
    · refine ⟨fun ℓ hℓ ↦ ?_, noDivZero_pure FieldQuery.honest _⟩
      rw [trimmedIndices_eq_empty_of_neg hD] at hℓ
      simp at hℓ
    · have hlu := eval_vandermondeLUProg Z.lastCoord_injective
      set L := ((vandermondeLUProg d Z.lastCoord).eval FieldQuery.honest).1
      set U := ((vandermondeLUProg d Z.lastCoord).eval FieldQuery.honest).2
      have hL_lower : L.IsLowerTriangular := hlu.1
      have hU_upper : U.IsUpperTriangular := hlu.2.2.1
      have hLU_eq : L * U = Matrix.vandermonde Z.lastCoord := hlu.2.2.2.2.1
      set qProg : Fin (d + 1) → FreeM (FieldQuery F) ((Fin n → Fin (d + 1)) → F) := fun j ↦
        tabulateList (trimmedList n (D - (j : ℕ)) d) fun ℓ' ↦
          dotFilterProg (d + 1)
            (fun i ↦ decide (j ≤ i ∧ (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D))
            (fun i ↦ U j i)
            (fun i ↦ c (Fin.snoc ℓ' i))
      set q : Fin (d + 1) → (Fin n → Fin (d + 1)) → F :=
        (tabulateFin (d + 1) qProg).eval FieldQuery.honest
      have hq_mem : ∀ (j : Fin (d + 1)) (ℓ' : Fin n → Fin (d + 1)),
          ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d →
          q j ℓ' = ∑ i : Fin (d + 1),
            if j ≤ i ∧ (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D then U j i * c (Fin.snoc ℓ' i)
            else 0 := by
        intro j ℓ' hℓ'
        have hmem : ℓ' ∈ trimmedList n (D - (j : ℕ)) d :=
          mem_trimmedList_iff_mem_trimmedIndices.mpr hℓ'
        simp only [q, qProg, eval_tabulateFin, eval_tabulateList_of_mem _ _ _ hmem,
          eval_dotFilterProg, decide_eq_true_eq]
      have hQpoly : ∀ j : Fin (d + 1),
          ofTrimmedCoeffs (D - (j : ℕ)) (q j) =
            ∑ i : Fin (d + 1), MvPolynomial.C (U j i) * sliceLastPoly D c i := fun j ↦ by
        rw [ofTrimmedCoeffs_congr (D - (j : ℕ)) (fun ℓ' hℓ' ↦ hq_mem j ℓ' hℓ')]
        exact ofTrimmedCoeffs_upperMul D hU_upper c j
      have hih : ∀ j : Fin (d + 1),
          (∀ ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d,
            (trimmedEvalProg n d (D - (j : ℕ)) Z.init.coord (q j)).eval FieldQuery.honest ℓ' =
              MvPolynomial.eval (Z.init.evalPoint ℓ') (ofTrimmedCoeffs (D - (j : ℕ)) (q j))) ∧
          NoDivZero FieldQuery.honest
            (trimmedEvalProg n d (D - (j : ℕ)) Z.init.coord (q j)) := fun j ↦
        trimmedEvalProg_eval_and_noDivZero n d (D - (j : ℕ)) Z.init (q j)
      set qEval : Fin (d + 1) → (Fin n → Fin (d + 1)) → F :=
        (tabulateFin (d + 1) fun j ↦
          trimmedEvalProg n d (D - (j : ℕ)) Z.init.coord (q j)).eval FieldQuery.honest
      have hqEval_eq : ∀ (j : Fin (d + 1)) (ℓ' : Fin n → Fin (d + 1)),
          ℓ' ∈ trimmedIndices n (D - (j : ℕ)) d →
          qEval j ℓ' =
            ∑ m : Fin (d + 1), U j m *
              MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) := by
        intro j ℓ' hℓ'
        simp only [qEval, eval_tabulateFin, (hih j).1 ℓ' hℓ', hQpoly j, map_sum, map_mul,
          MvPolynomial.eval_C]
      refine ⟨fun ℓ hℓ ↦ ?_, ?_⟩
      · have hℓlist : ℓ ∈ trimmedList (n + 1) D d :=
          mem_trimmedList_iff_mem_trimmedIndices.mpr hℓ
        have hlast_eq : Z.coord (Fin.last n) = Z.lastCoord := rfl
        have hinit_eq : Fin.init Z.coord = Z.init.coord := rfl
        simp only [FreeM.eval_bind, hlast_eq, hinit_eq]
        change (tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
          dotFilterProg (d + 1) (fun i ↦ decide (i ≤ ℓ (Fin.last n)))
            (fun i ↦ L (ℓ (Fin.last n)) i) (fun i ↦ qEval i (Fin.init ℓ))).eval
            FieldQuery.honest ℓ = MvPolynomial.eval (Z.evalPoint ℓ) (ofTrimmedCoeffs D c)
        rw [eval_tabulateList_of_mem _ _ _ hℓlist, eval_dotFilterProg]
        set ℓ' := Fin.init ℓ
        set j := ℓ (Fin.last n)
        have hℓsnoc : Fin.snoc ℓ' j = ℓ := Fin.snoc_init_self ℓ
        have hwt : (indexWeight ℓ' : ℤ) + (j : ℕ) ≤ D := by
          rw [mem_trimmedIndices] at hℓ
          have hw : indexWeight ℓ = indexWeight ℓ' + (j : ℕ) := by
            simpa [hℓsnoc] using indexWeight_snoc ℓ' j
          omega
        -- Step 1: Drop the `i ≤ j` guard using lower-triangularity of `L` and substitute `qEval`.
        have hstep1 :
            (∑ i : Fin (d + 1), if decide (i ≤ j) then L j i * qEval i ℓ' else 0) =
              ∑ i : Fin (d + 1), L j i *
                ∑ m : Fin (d + 1), U i m *
                  MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i ≤ j
          · rw [ite_eq_left (decide_eq_true hij)]
            have hℓ'i : ℓ' ∈ trimmedIndices n (D - (i : ℕ)) d := by
              rw [mem_trimmedIndices]
              have : (i : ℕ) ≤ (j : ℕ) := hij
              omega
            rw [hqEval_eq i ℓ' hℓ'i]
          · rw [ite_eq_right (by simpa using hij)]
            have hL0 : L j i = 0 := hL_lower (lt_of_not_ge hij)
            rw [hL0, zero_mul]
        -- Step 2: Swap sums and use `L * U = Matrix.vandermonde Z.lastCoord`.
        rw [hstep1]
        calc ∑ i : Fin (d + 1), L j i *
                ∑ m : Fin (d + 1), U i m *
                  MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m)
            = ∑ i : Fin (d + 1), ∑ m : Fin (d + 1),
                (L j i * U i m) *
                  MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ∑ m : Fin (d + 1), (∑ i : Fin (d + 1), L j i * U i m) *
                MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_mul]
          _ = ∑ m : Fin (d + 1), (Matrix.vandermonde Z.lastCoord) j m *
                MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [← Matrix.mul_apply, hLU_eq]
          _ = ∑ m : Fin (d + 1),
                MvPolynomial.eval (Z.init.evalPoint ℓ') (sliceLastPoly D c m) *
                  Z.lastCoord j ^ (m : ℕ) := by
                refine Finset.sum_congr rfl fun m _ ↦ by
                  rw [Matrix.vandermonde_apply, mul_comm]
          _ = MvPolynomial.eval (Fin.snoc (Z.init.evalPoint ℓ') (Z.lastCoord j))
                (ofTrimmedCoeffs D c) := (eval_ofTrimmedCoeffs_snoc D c _ _).symm
          _ = MvPolynomial.eval (Z.evalPoint ℓ) (ofTrimmedCoeffs D c) := by
                rw [← Grid.evalPoint_snoc, hℓsnoc]
      · refine noDivZero_bind FieldQuery.honest hlu.2.2.2.2.2 ?_
        refine noDivZero_bind FieldQuery.honest
          (noDivZero_tabulateFin FieldQuery.honest (d + 1) _ fun j ↦
            noDivZero_tabulateList FieldQuery.honest _ _ fun ℓ' _ ↦
              noDivZero_dotFilterProg FieldQuery.honest _ _ _ _) ?_
        refine noDivZero_bind FieldQuery.honest
          (noDivZero_tabulateFin FieldQuery.honest (d + 1) _ fun j ↦ (hih j).2) ?_
        exact noDivZero_tabulateList FieldQuery.honest _ _ fun ℓ _ ↦
          noDivZero_dotFilterProg FieldQuery.honest _ _ _ _

/-- **Lemma `lem:TECorrectness` (`main.tex:399-432`)**: for any `n`-variate polynomial `P`
with individual degree `≤ d` and total degree `≤ D` and any grid `Z`, `trimmedEvalProg`
correctly computes `P(Z_ℓ)` for all `ℓ ∈ trimmedIndices n D d`. -/
theorem trimmedEvalProg_correct {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D)
    {ℓ : Fin n → Fin (d + 1)} (hℓ : ℓ ∈ trimmedIndices n (D : ℤ) d) :
    (trimmedEvalProg n d (D : ℤ) Z.coord (toTrimmedCoeffs d P)).eval FieldQuery.honest ℓ =
      MvPolynomial.eval (Z.evalPoint ℓ) P := by
  rw [(trimmedEvalProg_eval_and_noDivZero n d (D : ℤ) Z (toTrimmedCoeffs d P)).1 ℓ hℓ,
    ofTrimmedCoeffs_toTrimmedCoeffs hP]

/-- `trimmedEvalProg` never divides by zero on any valid grid `Z`. -/
theorem trimmedEvalProg_noDivZero {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) (c : (Fin n → Fin (d + 1)) → F) :
    NoDivZero FieldQuery.honest (trimmedEvalProg n d (D : ℤ) Z.coord c) :=
  (trimmedEvalProg_eval_and_noDivZero n d (D : ℤ) Z c).2

/-! ### Running Time of `TrimmedEvaluation` (`lem:TERunningTime`) -/

/-- **Lemma `lem:TERunningTime` (`main.tex:436-460`)**: under every field-operation oracle,
`trimmedEvalProg` performs at most `extendedBinomLe n D d * evalPolyFactor d * n` field
operations, i.e., $O^*\!\left(\binom{n}{\le D}_d\right)$ field operations. -/
theorem trimmedEvalProg_countQueries_le {F : Type u} [Zero F] [One F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) :
    ∀ (n d : ℕ) (D : ℤ) (z : Fin n → Fin (d + 1) → F) (c : (Fin n → Fin (d + 1)) → F),
      (trimmedEvalProg n d D z c).countQueries oracle ≤
        extendedBinomLe n D d * evalPolyFactor d * n
  | 0, d, D, z, c => by
    dsimp only [trimmedEvalProg]
    split_ifs <;> simp
  | n + 1, d, D, z, c => by
    dsimp only [trimmedEvalProg]
    split_ifs with hD
    · simp
    · push Not at hD
      simp only [FreeM.countQueries_bind, countQueries_tabulateFin]
      set lu := (vandermondeLUProg d (z (Fin.last n))).eval oracle
      set qProg : Fin (d + 1) → FreeM (FieldQuery F) ((Fin n → Fin (d + 1)) → F) := fun j ↦
        tabulateList (trimmedList n (D - (j : ℕ)) d) fun ℓ' ↦
          dotFilterProg (d + 1)
            (fun i ↦ decide (j ≤ i ∧ (indexWeight ℓ' : ℤ) + (i : ℕ) ≤ D))
            (fun i ↦ lu.2 j i)
            (fun i ↦ c (Fin.snoc ℓ' i))
      set q := (tabulateFin (d + 1) qProg).eval oracle
      set qEval := (tabulateFin (d + 1) fun j ↦
        trimmedEvalProg n d (D - (j : ℕ)) (Fin.init z) (q j)).eval oracle
      have hlu := countQueries_vandermondeLUProg_le oracle d (z (Fin.last n))
      have hq :
          ∑ j : Fin (d + 1), (qProg j).countQueries oracle ≤
            extendedBinomLe (n + 1) D d * (2 * (d + 1)) := by
        calc ∑ j : Fin (d + 1), (qProg j).countQueries oracle
            ≤ ∑ j : Fin (d + 1), (trimmedList n (D - (j : ℕ)) d).length * (2 * (d + 1)) :=
              Finset.sum_le_sum fun j _ ↦ countQueries_tabulateList_le oracle _ _ (2 * (d + 1))
                fun ℓ' _ ↦ countQueries_dotFilterProg_le oracle (d + 1) _ _ _
          _ = (∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d) * (2 * (d + 1)) := by
              simp_rw [length_trimmedList, ← Finset.sum_mul]
          _ = extendedBinomLe (n + 1) D d * (2 * (d + 1)) := by
              rw [← extendedBinomLe_succ]
      have hrec :
          ∑ j : Fin (d + 1),
            (trimmedEvalProg n d (D - (j : ℕ)) (Fin.init z) (q j)).countQueries oracle ≤
              extendedBinomLe (n + 1) D d * evalPolyFactor d * n := by
        calc ∑ j : Fin (d + 1),
              (trimmedEvalProg n d (D - (j : ℕ)) (Fin.init z) (q j)).countQueries oracle
            ≤ ∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d * evalPolyFactor d * n :=
              Finset.sum_le_sum fun j _ ↦
                trimmedEvalProg_countQueries_le oracle n d (D - (j : ℕ)) (Fin.init z) (q j)
          _ = (∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d) * evalPolyFactor d * n := by
              rw [Finset.sum_mul, Finset.sum_mul]
          _ = extendedBinomLe (n + 1) D d * evalPolyFactor d * n := by
              rw [← extendedBinomLe_succ]
      have hfin :
          (tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
            dotFilterProg (d + 1) (fun i ↦ decide (i ≤ ℓ (Fin.last n)))
              (fun i ↦ lu.1 (ℓ (Fin.last n)) i)
              (fun i ↦ qEval i (Fin.init ℓ))).countQueries oracle ≤
            extendedBinomLe (n + 1) D d * (2 * (d + 1)) := by
        simpa [length_trimmedList] using countQueries_tabulateList_le oracle
          (trimmedList (n + 1) D d) _ (2 * (d + 1)) fun ℓ _ ↦
            countQueries_dotFilterProg_le oracle (d + 1) _ _ _
      have hone : 1 ≤ extendedBinomLe (n + 1) D d := one_le_extendedBinomLe hD
      have hlu_scaled : 4 * (d + 1) ^ 3 ≤ extendedBinomLe (n + 1) D d * (4 * (d + 1) ^ 3) := by
        calc 4 * (d + 1) ^ 3 = 1 * (4 * (d + 1) ^ 3) := (one_mul _).symm
          _ ≤ extendedBinomLe (n + 1) D d * (4 * (d + 1) ^ 3) := Nat.mul_le_mul_right _ hone
      have hgoal :
          extendedBinomLe (n + 1) D d * (4 * (d + 1) ^ 3) +
            extendedBinomLe (n + 1) D d * (2 * (d + 1)) +
            (extendedBinomLe (n + 1) D d * evalPolyFactor d * n +
              extendedBinomLe (n + 1) D d * (2 * (d + 1))) =
          extendedBinomLe (n + 1) D d * evalPolyFactor d * (n + 1) := by
        simp only [evalPolyFactor]
        ring
      change (vandermondeLUProg d (z (Fin.last n))).countQueries oracle +
          ((∑ j : Fin (d + 1), (qProg j).countQueries oracle) +
            ((∑ j : Fin (d + 1),
                (trimmedEvalProg n d (D - (j : ℕ)) (Fin.init z) (q j)).countQueries oracle) +
              (tabulateList (trimmedList (n + 1) D d) fun ℓ ↦
                dotFilterProg (d + 1) (fun i ↦ decide (i ≤ ℓ (Fin.last n)))
                  (fun i ↦ lu.1 (ℓ (Fin.last n)) i)
                  (fun i ↦ qEval i (Fin.init ℓ))).countQueries oracle)) ≤ _
      omega

/-- **Theorem `thm:trimmed-eval` (Trimmed Multipoint Evaluation, `main.tex:390-394`)**:
given an `n`-variate polynomial `P` over `F` with individual degree `≤ d` and total degree `≤ D`
and a grid `Z`, `trimmedEvalProg` evaluates `P(Z_ℓ)` for all `ℓ ∈ trimmedIndices n D d`,
performs no division by zero, and uses at most
`extendedBinomLe n (D : ℤ) d * evalPolyFactor d * n` field operations. -/
theorem trimmed_multipoint_evaluation {F : Type u} [Field F] {n d D : ℕ}
    (Z : Grid F n d) {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) :
    let prog := trimmedEvalProg n d (D : ℤ) Z.coord (toTrimmedCoeffs d P)
    (∀ ℓ ∈ trimmedIndices n (D : ℤ) d,
      prog.eval FieldQuery.honest ℓ = MvPolynomial.eval (Z.evalPoint ℓ) P) ∧
    NoDivZero FieldQuery.honest prog ∧
    prog.countQueries FieldQuery.honest ≤
      extendedBinomLe n (D : ℤ) d * evalPolyFactor d * n :=
  ⟨fun _ hℓ ↦ trimmedEvalProg_correct Z hP hℓ,
   trimmedEvalProg_noDivZero Z (toTrimmedCoeffs d P),
   trimmedEvalProg_countQueries_le FieldQuery.honest n d (D : ℤ) Z.coord (toTrimmedCoeffs d P)⟩

end Papers.arxiv_2507_00196
