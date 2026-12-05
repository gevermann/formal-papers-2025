module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15672.LinearHermiteChebyshev

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Refutations for Linear Hermite–Chebyshev Approximations (Section 3.1)

Formal refutations of the literal necessity clauses of Theorem 5 (lines 923–927)
and Corollary 5 (lines 938–941) in Starovoitov, Kruglikov, and Osnach (`arXiv:2507.15672`),
proved under standard Lean axioms.

1. **Theorem 5 literal necessity and Eq. (38) (`t6CounterexCheb`, `f(x) = 1 + 2 T_2(x)`)**:
   at `n = 0`, `mVec = ![1]`, `chebHMatrix` has full rank `1`, so Problem `A^{ch}` has a unique
   solution (`t6Counterex_hasUniqueChebHermitePade`), yet `chebOddMatrix = [0]` so `toTrigSeries` is
   not weakly normal (`t6Counterex_not_isWeaklyNormal`) and the Eq. (38) determinant vanishes
   identically (`t6Counterex_chebTrigQPoly_eq_zero`), refuting both `not_t6_necessity` and
   `not_t6_eq47_of_unique`. The sharp criterion `hasUniqueChebHermitePade_iff_rank_chebHMatrix`
   and direct solution `(chebPPoly, chebQPoly)` are in `LinearHermiteChebyshev`.
2. **Corollary 5 literal necessity (`cor5CounterexSeries`)**: recursively constructs an absolutely
   convergent Chebyshev series (`Summable |a_l|`) with `h_0 = 1, h_1 = 0, h_2 = 1` and
   `h_p ∈ (0, 2^{-p}]` avoiding all finitely many determinant roots at `n + 2m = p ≥ 3`, so
   `chebHMatrix` has full rank for every `(n, mVec)` (`forall_hasUniqueChebHermitePade_cor5`),
   while `chebOddMatrix` vanishes at `(0, ![1])` (`not_isWeaklyPerfect_cor5`), refuting
   `not_cor5_necessity`.
-/

public section

open scoped Matrix Polynomial LaurentPolynomial BigOperators ComplexConjugate

namespace Papers.arxiv_2507_15672

open PowerSeries (multiIndexOrder hermiteNumDeg hermiteRowEquiv
  multiIndexOrder_def hermiteNumDeg_def)

section T6Counterexample

/-- Finite Chebyshev series `f(x) = 1 + 2 T_2(x)` (`h_0 = h_2 = 1`, all other `h_p = 0`). -/
noncomputable def t6CounterexCheb : ChebSeries where
  a0 := 2
  a l := if l = 2 then 2 else 0

theorem t6CounterexCheb_def :
    t6CounterexCheb = ⟨2, fun l ↦ if l = 2 then 2 else 0⟩ := by rfl

/-- `k = 1` Chebyshev system for the Theorem 5 counterexample. -/
noncomputable def t6CounterexSeries : Fin 1 → ChebSeries := fun _ ↦ t6CounterexCheb

theorem t6CounterexSeries_def :
    t6CounterexSeries = fun _ : Fin 1 ↦ t6CounterexCheb := by rfl

theorem t6CounterexCheb_hcoeff (p : ℤ) :
    t6CounterexCheb.hcoeff p = if p = 0 ∨ p = 2 ∨ p = -2 then 1 else 0 := by
  rw [ChebSeries.hcoeff_def, t6CounterexCheb_def]
  by_cases hp0 : p = 0
  · subst hp0; norm_num
  · by_cases hp2 : p.natAbs = 2
    · have hp_or : p = 2 ∨ p = -2 := by omega
      rcases hp_or with rfl | rfl <;> norm_num
    · have hp2' : p ≠ 2 := by omega
      have hpm2' : p ≠ -2 := by omega
      simp [hp0, hp2, hp2', hpm2']

/-- `t6CounterexCheb` has finitely supported coefficients and converges on `[-1, 1]`. -/
theorem t6CounterexCheb_abs_summable_and_converges :
    Summable (fun l : ℕ ↦ |t6CounterexCheb.a l|) ∧
      ∃ fn : ℝ → ℝ, t6CounterexCheb.ConvergesTo fn := by
  have habs : Summable (fun l : ℕ ↦ |t6CounterexCheb.a l|) := by
    refine (hasSum_sum_of_ne_finset_zero (s := ({2} : Finset ℕ)) fun l hl ↦ ?_).summable
    rw [Finset.mem_singleton] at hl
    simp [t6CounterexCheb_def, hl]
  exact ⟨habs, _, t6CounterexCheb.convergesTo_of_abs_summable habs⟩

theorem t6Counterex_rank_chebHMatrix :
    (chebHMatrix t6CounterexSeries 0 ![1]).rank = 1 := by
  have hm : multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by simp [multiIndexOrder_def]
  have hn0 : hermiteNumDeg 0 (![1] : Fin 1 → ℕ) 0 = 0 := by simp [hermiteNumDeg_def, hm]
  let rIdx : Fin 1 ↪ Fin (multiIndexOrder (![1] : Fin 1 → ℕ)) :=
    ⟨fun _ ↦ ⟨0, by rw [hm]; omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩
  let cIdx : Fin 1 ↪ Fin (multiIndexOrder (![1] : Fin 1 → ℕ) + 1) :=
    ⟨fun _ ↦ ⟨1, by rw [hm]; omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩
  have hdet : ((chebHMatrix t6CounterexSeries 0 ![1]).submatrix rIdx cIdx).det ≠ 0 := by
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, chebHMatrix_apply_eq_add]
    dsimp only [rIdx, cIdx, Function.Embedding.coeFn_mk]
    set idx := (hermiteRowEquiv (![1] : Fin 1 → ℕ)).symm ⟨0, by rw [hm]; omega⟩
    have hj : idx.1 = 0 := Fin.eq_zero idx.1
    have hlt : idx.2.1 < 1 := by simpa [hj] using idx.2.2
    have hr : idx.2.1 = 0 := by omega
    have hl : (hermiteNumDeg 0 (![1] : Fin 1 → ℕ) idx.1 : ℤ) + 1 + (idx.2.1 : ℤ) = 1 := by
      rw [hr, hj, hn0]; norm_num
    change ((t6CounterexSeries idx.1).hcoeff ((hermiteNumDeg 0 ![1] idx.1 : ℤ) + 1 +
        (idx.2.1 : ℤ) - 1) : ℂ) +
      ((t6CounterexSeries idx.1).hcoeff ((hermiteNumDeg 0 ![1] idx.1 : ℤ) + 1 +
        (idx.2.1 : ℤ) + 1) : ℂ) ≠ 0
    rw [hl, hj, t6CounterexSeries_def]; dsimp only
    rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring,
      t6CounterexCheb_hcoeff, t6CounterexCheb_hcoeff]
    norm_num
  have hge : 1 ≤ (chebHMatrix t6CounterexSeries 0 ![1]).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rIdx, cIdx, hdet⟩
  have hle : (chebHMatrix t6CounterexSeries 0 ![1]).rank ≤ 1 := by
    simpa [hm] using (chebHMatrix t6CounterexSeries 0 ![1]).rank_le_height
  exact le_antisymm hle hge

/-- Problem `A^{ch}` has a unique solution for `t6CounterexSeries` at `(0, ![1])`. -/
theorem t6Counterex_hasUniqueChebHermitePade :
    HasUniqueChebHermitePade t6CounterexSeries 0 ![1] := by
  rw [hasUniqueChebHermitePade_iff_rank_chebHMatrix, t6Counterex_rank_chebHMatrix]
  simp [multiIndexOrder_def]

/-- `det chebOddMatrix = 0`, so `(0, ![1])` is NOT weakly normal for `t6CounterexSeries`. -/
theorem t6Counterex_not_isWeaklyNormal :
    ¬ IsWeaklyNormal (fun j ↦ (t6CounterexSeries j).toTrigSeries.fourierCoeff) 0 ![1] := by
  have hm : multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by simp [multiIndexOrder_def]
  have hn0 : hermiteNumDeg 0 (![1] : Fin 1 → ℕ) 0 = 0 := by simp [hermiteNumDeg_def, hm]
  have hodd : (chebOddMatrix t6CounterexSeries 0 ![1]).det = 0 := by
    let e : Fin (multiIndexOrder (![1] : Fin 1 → ℕ)) ≃ Fin 1 := finCongr hm
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_one, Matrix.reindex_apply,
      Matrix.submatrix_apply, chebOddMatrix_apply]
    set idx := (hermiteRowEquiv (![1] : Fin 1 → ℕ)).symm (e.symm 0)
    have hj : idx.1 = 0 := Fin.eq_zero idx.1
    have hlt : idx.2.1 < 1 := by simpa [hj] using idx.2.2
    have hr : idx.2.1 = 0 := by omega
    have hq : (e.symm (0 : Fin 1)).1 = 0 := by simp [e]
    have hl : (hermiteNumDeg 0 (![1] : Fin 1 → ℕ) idx.1 : ℤ) + 1 + (idx.2.1 : ℤ) = 1 := by
      rw [hr, hj, hn0]; norm_num
    change ((t6CounterexSeries idx.1).hcoeff ((hermiteNumDeg 0 ![1] idx.1 : ℤ) + 1 +
        (idx.2.1 : ℤ) - ((e.symm 0).1 + 1 : ℤ)) : ℂ) -
      ((t6CounterexSeries idx.1).hcoeff ((hermiteNumDeg 0 ![1] idx.1 : ℤ) + 1 +
        (idx.2.1 : ℤ) + ((e.symm 0).1 + 1 : ℤ)) : ℂ) = 0
    rw [hl, hq, hj, t6CounterexSeries_def]; dsimp only
    rw [show (1 : ℤ) - ((0 : ℕ) + 1 : ℤ) = 0 by ring,
      show (1 : ℤ) + ((0 : ℕ) + 1 : ℤ) = 2 by ring,
      t6CounterexCheb_hcoeff, t6CounterexCheb_hcoeff]
    norm_num
  intro hwn
  exact ((isWeaklyNormal_toTrigSeries_iff t6CounterexSeries 0 ![1]).mp hwn).2.2 hodd

/-- Eq. (38) (`chebTrigQPoly` and `chebTrigQPolyReal`) vanishes identically for
`t6CounterexSeries` at `(0, ![1])`, because the two rows of `trigHMatrix` are equal. -/
theorem t6Counterex_chebTrigQPoly_eq_zero :
    chebTrigQPoly t6CounterexSeries 0 ![1] = 0 ∧
      chebTrigQPolyReal t6CounterexSeries 0 ![1] = 0 := by
  have hm : multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by simp [multiIndexOrder_def]
  have hn0 : hermiteNumDeg 0 (![1] : Fin 1 → ℕ) 0 = 0 := by simp [hermiteNumDeg_def, hm]
  set c := fun j ↦ (t6CounterexSeries j).toTrigSeries.fourierCoeff
  have hrow_eq : ∀ col : Fin (2 * multiIndexOrder (![1] : Fin 1 → ℕ) + 1),
      trigHMatrix c 0 ![1] ⟨0, by rw [hm]; omega⟩ col =
        trigHMatrix c 0 ![1] ⟨1, by rw [hm]; omega⟩ col := fun col ↦ by
    set r0 := trigRowEquiv (![1] : Fin 1 → ℕ) ⟨0, by rw [hm]; omega⟩
    set r1 := trigRowEquiv (![1] : Fin 1 → ℕ) ⟨1, by rw [hm]; omega⟩
    have hr0_b : r0.1 = true := trigRowEquiv_fst_lt (![1] : Fin 1 → ℕ) (by simp [hm])
    have hr1_b : r1.1 = false := trigRowEquiv_fst_ge (![1] : Fin 1 → ℕ) (by simp [hm])
    have hr0_j : r0.2.1 = 0 := Fin.eq_zero r0.2.1
    have hr1_j : r1.2.1 = 0 := Fin.eq_zero r1.2.1
    have hr0_r : r0.2.2.1 = 0 := by
      have hlt : r0.2.2.1 < 1 := by simpa [hr0_j] using r0.2.2.2
      omega
    have hr1_r : r1.2.2.1 = 0 := by
      have hlt : r1.2.2.1 < 1 := by simpa [hr1_j] using r1.2.2.2
      omega
    have hnd0 : hermiteNumDeg 0 (![1] : Fin 1 → ℕ) r0.2.1 = 0 := by simpa [hr0_j] using hn0
    have hnd1 : hermiteNumDeg 0 (![1] : Fin 1 → ℕ) r1.2.1 = 0 := by simpa [hr1_j] using hn0
    simp only [trigHMatrix_apply]
    change c r0.2.1 (trigRowShift 0 ![1] r0 - trigColExp _ col) =
      c r1.2.1 (trigRowShift 0 ![1] r1 - trigColExp _ col)
    rw [Fin.eq_zero r0.2.1, Fin.eq_zero r1.2.1, trigRowShift_def, trigRowShift_def, hr0_b, hr1_b,
      hnd0, hnd1, hr0_r, hr1_r]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, Nat.cast_zero, zero_add]
    dsimp [c]; rw [t6CounterexSeries_def]; dsimp only
    rw [ChebSeries.fourierCoeff_toTrigSeries, ChebSeries.fourierCoeff_toTrigSeries,
      t6CounterexCheb_hcoeff, t6CounterexCheb_hcoeff]
    rcases (by omega : col.1 = 0 ∨ col.1 = 1 ∨ col.1 = 2) with h | h | h <;>
      simp [trigColExp_def, hm, h]
  have hQ0 : trigQPoly c 0 ![1] = 0 := by
    rw [trigQPoly_eq_laurentOfKerVec, laurentOfKerVec_def]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have hcof0 : trigCofactor c 0 ![1] col = 0 := by
      rw [trigCofactor_def]
      have hdet0 : Matrix.det (fun (i₀ : Fin (2 * multiIndexOrder (![1] : Fin 1 → ℕ)))
          (c₀ : Fin (2 * multiIndexOrder (![1] : Fin 1 → ℕ))) ↦
          trigHMatrix c 0 ![1] i₀ (col.succAbove c₀)) = 0 :=
        Matrix.det_zero_of_row_eq (i := ⟨0, by rw [hm]; omega⟩) (j := ⟨1, by rw [hm]; omega⟩)
          (by simp [Fin.ext_iff]) (funext fun c₀ ↦ hrow_eq (col.succAbove c₀))
      rw [hdet0, mul_zero]
    rw [hcof0, map_zero, zero_mul]
  have hC0 : chebTrigQPoly t6CounterexSeries 0 ![1] = 0 := by
    rw [chebTrigQPoly_def, evenLaurentToCheb_def, hQ0]
    simp
  have hR0 : chebTrigQPolyReal t6CounterexSeries 0 ![1] = 0 := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
    rw [← chebTrigQPoly_eq_map, hC0, Polynomial.map_zero]
  exact ⟨hC0, hR0⟩

/-- **Literal refutation of Theorem 5 necessity (L924–925)**: uniqueness of
Problem `A^{ch}` does NOT imply weak normality of `toTrigSeries`. -/
theorem not_t6_necessity :
    ¬ ∀ (f : Fin 1 → ChebSeries) (n : ℕ) (mVec : Fin 1 → ℕ), mVec ≠ 0 →
      HasUniqueChebHermitePade f n mVec →
      IsWeaklyNormal (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec := fun h ↦
  t6Counterex_not_isWeaklyNormal <|
    h t6CounterexSeries 0 ![1] (fun h0 ↦ by simpa using congrFun h0 0)
      t6Counterex_hasUniqueChebHermitePade

/-- **Literal refutation of Theorem 5 Eq. (38) under uniqueness (L926–927)**:
when Problem `A^{ch}` has a unique solution without weak normality, Eq. (38) can vanish
identically and fail to yield a solution. -/
theorem not_t6_eq47_of_unique :
    ¬ ∀ (f : Fin 1 → ChebSeries) (n : ℕ) (mVec : Fin 1 → ℕ), mVec ≠ 0 →
      HasUniqueChebHermitePade f n mVec →
      ∃ μ : ℂ, μ ≠ 0 ∧
        IsChebHermitePadeApprox f n mVec
          (fun j ↦ Polynomial.C μ * chebTrigPPoly f n mVec j)
          (Polynomial.C μ * chebTrigQPoly f n mVec) := by
  intro h
  rcases h t6CounterexSeries 0 ![1] (fun h0 ↦ by simpa using congrFun h0 0)
    t6Counterex_hasUniqueChebHermitePade with ⟨μ, _, happrox⟩
  rw [t6Counterex_chebTrigQPoly_eq_zero.1, mul_zero] at happrox
  exact ((isChebHermitePadeApprox_iff _ _ _ _ _).mp happrox).1 rfl

end T6Counterexample

section Cor5Counterexample

/-- Bottom-right-deleted `m × m` submatrix of `chebHMatrix` for `k = 1`, `mVec = ![m]`,
constructed directly from `seq : ℕ → ℝ` (`entry (r, c) = seq |n + r - c| + seq (n + r + c + 2)`).
-/
noncomputable def chebMinorMatrix (seq : ℕ → ℝ) (n m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun r c ↦ seq (Int.natAbs ((n : ℤ) + (r.1 : ℤ) - (c.1 : ℤ))) + seq (n + r.1 + c.1 + 2)

theorem chebMinorMatrix_def (seq : ℕ → ℝ) (n m : ℕ) :
    chebMinorMatrix seq n m = fun r c : Fin m ↦
      seq (Int.natAbs ((n : ℤ) + (r.1 : ℤ) - (c.1 : ℤ))) + seq (n + r.1 + c.1 + 2) := by rfl

@[simp] theorem chebMinorMatrix_apply (seq : ℕ → ℝ) (n m : ℕ) (r c : Fin m) :
    chebMinorMatrix seq n m r c =
      seq (Int.natAbs ((n : ℤ) + (r.1 : ℤ) - (c.1 : ℤ))) + seq (n + r.1 + c.1 + 2) := by rfl

private lemma chebMinorMatrix_congr {seq₁ seq₂ : ℕ → ℝ} (n m : ℕ)
    (h : ∀ q ≤ n + 2 * m, seq₁ q = seq₂ q) :
    chebMinorMatrix seq₁ n m = chebMinorMatrix seq₂ n m := by
  ext r c
  rw [chebMinorMatrix_apply, chebMinorMatrix_apply]
  have hr : r.1 < m := r.2
  have hc : c.1 < m := c.2
  have h1 : Int.natAbs ((n : ℤ) + (r.1 : ℤ) - (c.1 : ℤ)) ≤ n + 2 * m := by omega
  have h2 : n + r.1 + c.1 + 2 ≤ n + 2 * m := by omega
  rw [h _ h1, h _ h2]

private lemma det_chebMinorMatrix_update (seq : ℕ → ℝ) (n d : ℕ) (x : ℝ)
    (hzero : seq (n + 2 * (d + 1)) = 0) :
    let p := n + 2 * (d + 1)
    let seq' : ℕ → ℝ := fun q ↦ if q = p then x else seq q
    (chebMinorMatrix seq' n (d + 1)).det =
      (chebMinorMatrix seq n (d + 1)).det + x * (chebMinorMatrix seq n d).det := by
  intro p seq'
  let A := chebMinorMatrix seq n (d + 1)
  let eLast : Fin (d + 1) → ℝ := fun c ↦ if c = Fin.last d then 1 else 0
  have hupd : chebMinorMatrix seq' n (d + 1) =
      A.updateRow (Fin.last d) (A (Fin.last d) + x • eLast) := by
    ext r c
    rw [Matrix.updateRow_apply]
    by_cases hr : r = Fin.last d
    · subst hr
      simp only [ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eLast]
      dsimp only [A]
      rw [chebMinorMatrix_apply, chebMinorMatrix_apply, Fin.val_last]
      have h1 : Int.natAbs ((n : ℤ) + (d : ℤ) - (c.1 : ℤ)) ≠ p := by
        have hc : c.1 ≤ d := Nat.lt_succ_iff.mp c.2
        dsimp [p]; omega
      simp only [seq', h1, ite_false]
      by_cases hc : c = Fin.last d
      · subst hc
        have hp : n + d + (Fin.last d).1 + 2 = p := by simp [p]; ring
        rw [hp, hzero]; simp
      · have hne : n + d + c.1 + 2 ≠ p := by
          have hc' : c.1 < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp c.2)
            (fun h ↦ hc (Fin.ext h))
          dsimp [p]; omega
        simp [hc, hne]
    · simp only [hr, ite_false]
      dsimp only [A]
      rw [chebMinorMatrix_apply, chebMinorMatrix_apply]
      have hr' : r.1 < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2) (fun h ↦ hr (Fin.ext h))
      have hc' : c.1 ≤ d := Nat.lt_succ_iff.mp c.2
      have h1 : Int.natAbs ((n : ℤ) + (r.1 : ℤ) - (c.1 : ℤ)) ≠ p := by dsimp [p]; omega
      have h2 : n + r.1 + c.1 + 2 ≠ p := by dsimp [p]; omega
      simp [seq', h1, h2]
  rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  congr 2
  rw [Matrix.det_succ_row _ (Fin.last d)]
  rw [Finset.sum_eq_single (Fin.last d)]
  · have hpow : (-1 : ℝ) ^ (((Fin.last d : Fin (d + 1)) : ℕ) +
        ((Fin.last d : Fin (d + 1)) : ℕ)) = 1 := by
      simp [← two_mul, pow_mul]
    have hsub : ((A.updateRow (Fin.last d) eLast).submatrix (Fin.last d).succAbove
        (Fin.last d).succAbove) = chebMinorMatrix seq n d := by
      ext r c
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne (Fin.last d) r)]
      dsimp only [A]
      rw [chebMinorMatrix_apply, chebMinorMatrix_apply, Fin.succAbove_last, Fin.val_castSucc,
        Fin.val_castSucc]
    rw [hpow, hsub]
    simp [eLast]
  · intro j _ hne
    simp [eLast, hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private noncomputable def prevExt (p : ℕ) (prev : ∀ q, q < p → ℝ) (q : ℕ) : ℝ :=
  if hq : q < p then prev q hq else 0

private lemma prevExt_eq {p q : ℕ} (prev : ∀ q', q' < p → ℝ) (hq : q < p) :
    prevExt p prev q = prev q hq := by simp [prevExt, hq]

private lemma prevExt_self (p : ℕ) (prev : ∀ q, q < p → ℝ) : prevExt p prev p = 0 := by
  simp [prevExt]

private noncomputable def badSet (p : ℕ) (prev : ∀ q, q < p → ℝ) : Finset ℝ :=
  (Finset.Icc 1 (p / 2)).image fun m ↦
    -(chebMinorMatrix (prevExt p prev) (p - 2 * m) m).det /
      (chebMinorMatrix (prevExt p prev) (p - 2 * m) (m - 1)).det

private noncomputable def chooseNextH (p : ℕ) (prev : ∀ q, q < p → ℝ) : ℝ :=
  Classical.choose
    (((Set.Ioc_infinite (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ p)).sdiff
      (badSet p prev).finite_toSet).nonempty)

private lemma chooseNextH_spec (p : ℕ) (prev : ∀ q, q < p → ℝ) :
    chooseNextH p prev ∈ Set.Ioc (0 : ℝ) ((1 / 2 : ℝ) ^ p) ∧
      chooseNextH p prev ∉ badSet p prev := by
  have h := Classical.choose_spec
    (((Set.Ioc_infinite (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ p)).sdiff
      (badSet p prev).finite_toSet).nonempty)
  exact ⟨h.1, fun hm ↦ h.2 hm⟩

/-- Recursive half-coefficient sequence `h_p` for the Corollary 5 counterexample:
`h_0 = 1, h_1 = 0, h_2 = 1`, and for `p ≥ 3`, `h_p ∈ (0, 2^{-p}]` avoids all determinant
roots of `chebMinorMatrix` with `n + 2m = p`. -/
noncomputable def cor5H : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun p recFn ↦
    if p = 0 then 1
    else if p = 1 then 0
    else if p = 2 then 1
    else chooseNextH p recFn

theorem cor5H_zero : cor5H 0 = 1 := by rw [cor5H, WellFounded.fix_eq]; simp
theorem cor5H_one : cor5H 1 = 0 := by rw [cor5H, WellFounded.fix_eq]; simp
theorem cor5H_two : cor5H 2 = 1 := by rw [cor5H, WellFounded.fix_eq]; simp

theorem cor5H_mem_Ioc {p : ℕ} (hp : 3 ≤ p) : cor5H p ∈ Set.Ioc (0 : ℝ) ((1 / 2 : ℝ) ^ p) := by
  rw [cor5H, WellFounded.fix_eq]
  have h0 : p ≠ 0 := by omega
  have h1 : p ≠ 1 := by omega
  have h2 : p ≠ 2 := by omega
  simp only [h0, h1, h2, ↓reduceIte]
  exact (chooseNextH_spec p (fun q _ ↦ cor5H q)).1

private lemma cor5H_not_mem_badSet {p : ℕ} (hp : 3 ≤ p) :
    cor5H p ∉ badSet p (fun q _ ↦ cor5H q) := by
  rw [cor5H, WellFounded.fix_eq]
  have h0 : p ≠ 0 := by omega
  have h1 : p ≠ 1 := by omega
  have h2 : p ≠ 2 := by omega
  simp only [h0, h1, h2, ↓reduceIte]
  exact (chooseNextH_spec p (fun q _ ↦ cor5H q)).2

/-- All minor determinants `chebMinorMatrix cor5H n m` (`1 ≤ m`) are nonzero. -/
theorem det_chebMinorMatrix_cor5H_ne_zero :
    ∀ (p : ℕ), 2 ≤ p → ∀ (n m : ℕ), 1 ≤ m → n + 2 * m = p →
      (chebMinorMatrix cor5H n m).det ≠ 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp n m hm hnm
    rcases (by omega : p = 2 ∨ 3 ≤ p) with rfl | hp3
    · have hn0 : n = 0 := by omega
      have hm1 : m = 1 := by omega
      subst hn0 hm1
      rw [Matrix.det_fin_one, chebMinorMatrix_apply]
      simp [cor5H_zero, cor5H_two]
    · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
      have hd_det : (chebMinorMatrix cor5H n d).det ≠ 0 := by
        cases d with
        | zero => simp [Matrix.det_isEmpty]
        | succ d' =>
          exact ih (n + 2 * (d' + 1)) (by omega) (by omega) n (d' + 1) (by omega) rfl
      let prev : ∀ q, q < p → ℝ := fun q _ ↦ cor5H q
      have hcongr_d : chebMinorMatrix (prevExt p prev) n d = chebMinorMatrix cor5H n d :=
        chebMinorMatrix_congr n d fun q hq ↦ prevExt_eq prev (by omega)
      have hcongr_upd : chebMinorMatrix (fun q ↦ if q = p then cor5H p else prevExt p prev q)
          n (d + 1) = chebMinorMatrix cor5H n (d + 1) := by
        refine chebMinorMatrix_congr n (d + 1) fun q hq ↦ ?_
        by_cases hqp : q = p
        · simp [hqp]
        · have hqp' : q < p := by omega
          simp [hqp, prevExt_eq prev hqp', prev]
      have hn_eq : n = p - 2 * (d + 1) := by omega
      have hupd := det_chebMinorMatrix_update (prevExt p prev) n d (cor5H p)
        (by rw [hnm]; exact prevExt_self p prev)
      dsimp only at hupd
      rw [hnm, hcongr_upd, hcongr_d] at hupd
      rw [hupd]
      intro h0
      have hbad : cor5H p = -(chebMinorMatrix (prevExt p prev) n (d + 1)).det /
          (chebMinorMatrix cor5H n d).det := by
        have heq : cor5H p * (chebMinorMatrix cor5H n d).det =
            -(chebMinorMatrix (prevExt p prev) n (d + 1)).det := by linarith
        field_simp [hd_det]; linarith
      rw [← hcongr_d, hn_eq] at hbad
      have hm_mem : d + 1 ∈ Finset.Icc 1 (p / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact cor5H_not_mem_badSet hp3
        (Finset.mem_image.mpr ⟨d + 1, hm_mem, by simpa [prev] using hbad.symm⟩)

/-- `k = 1` Chebyshev series system built from `cor5H`. -/
noncomputable def cor5CounterexCheb : ChebSeries where
  a0 := 2 * cor5H 0
  a l := 2 * cor5H l

theorem cor5CounterexCheb_def :
    cor5CounterexCheb = ⟨2 * cor5H 0, fun l ↦ 2 * cor5H l⟩ := by rfl

/-- `k = 1` Chebyshev system for the Corollary 5 counterexample. -/
noncomputable def cor5CounterexSeries : Fin 1 → ChebSeries := fun _ ↦ cor5CounterexCheb

theorem cor5CounterexSeries_def :
    cor5CounterexSeries = fun _ : Fin 1 ↦ cor5CounterexCheb := by rfl

theorem cor5CounterexCheb_hcoeff (p : ℤ) : cor5CounterexCheb.hcoeff p = cor5H p.natAbs := by
  rw [ChebSeries.hcoeff_def, cor5CounterexCheb_def]
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp]

/-- `cor5CounterexCheb` has absolutely summable coefficients (`Summable |a_l|`) and converges
everywhere on `[-1, 1]`. -/
theorem cor5CounterexCheb_abs_summable_and_converges :
    Summable (fun l : ℕ ↦ |cor5CounterexCheb.a l|) ∧
      ∃ fn : ℝ → ℝ, cor5CounterexCheb.ConvergesTo fn := by
  have hgeom : Summable (fun l : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ l) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have htail : Summable (fun l : ℕ ↦ |cor5CounterexCheb.a (l + 3)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun l ↦ ?_)
      (hgeom.comp_injective (add_left_injective 3))
    have hmem := cor5H_mem_Ioc (p := l + 3) (by omega)
    rw [cor5CounterexCheb_def]; dsimp only [Function.comp_apply]
    rw [abs_of_pos (mul_pos (by norm_num) hmem.1)]
    exact mul_le_mul_of_nonneg_left hmem.2 (by norm_num)
  have habs : Summable (fun l : ℕ ↦ |cor5CounterexCheb.a l|) :=
    (summable_nat_add_iff 3).mp htail
  exact ⟨habs, _, cor5CounterexCheb.convergesTo_of_abs_summable habs⟩

/-- Problem `A^{ch}` has a unique solution for `cor5CounterexSeries` at EVERY `(n, mVec)`. -/
theorem forall_hasUniqueChebHermitePade_cor5 :
    ∀ (n : ℕ) (mVec : Fin 1 → ℕ), HasUniqueChebHermitePade cor5CounterexSeries n mVec := by
  rw [forall_hasUniqueChebHermitePade_iff_forall_rank_chebHMatrix]
  intro n mVec
  set m := mVec 0
  have hm : multiIndexOrder mVec = m := by simp [multiIndexOrder_def, m]
  by_cases hm0 : m = 0
  · conv_rhs => rw [hm, hm0]
    exact Nat.eq_zero_of_le_zero
      ((chebHMatrix cor5CounterexSeries n mVec).rank_le_height.trans_eq (hm.trans hm0))
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hn0 : hermiteNumDeg n mVec 0 = n := by simp [hermiteNumDeg_def, hm, m]
    let rFun : Fin m → Fin (multiIndexOrder mVec) := fun r ↦
      hermiteRowEquiv mVec ⟨0, ⟨r.1, by simp [m, r.2]⟩⟩
    have hr_inj : Function.Injective rFun := fun r₁ r₂ h ↦ by
      have h1 := (hermiteRowEquiv mVec).injective h
      exact Fin.ext (by simpa using congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h1).2))
    let cFun : Fin m → Fin (multiIndexOrder mVec + 1) := fun c ↦
      ⟨c.1 + 1, by rw [hm]; omega⟩
    have hc_inj : Function.Injective cFun := fun c₁ c₂ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [cFun] at this; omega)
    have hsub : ((chebHMatrix cor5CounterexSeries n mVec).submatrix
        (⟨rFun, hr_inj⟩ : Fin m ↪ _) (⟨cFun, hc_inj⟩ : Fin m ↪ _)) =
        RingHom.mapMatrix Complex.ofRealHom (chebMinorMatrix cor5H n m) := by
      ext r c
      rw [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, chebHMatrix_apply_eq_add, chebMinorMatrix_apply]
      dsimp only [Function.Embedding.coeFn_mk, rFun, cFun]
      rw [(hermiteRowEquiv mVec).symm_apply_apply]
      dsimp only
      rw [hn0, cor5CounterexSeries_def]; dsimp only
      rw [cor5CounterexCheb_hcoeff, cor5CounterexCheb_hcoeff, Complex.ofReal_add]
      congr 2 <;> congr 1
      · have harg : ((n : ℤ) + 1 + (r.1 : ℤ) - ((c.1 + 1 : ℕ) : ℤ)) =
            (n : ℤ) + (r.1 : ℤ) - (c.1 : ℤ) := by push_cast; ring
        rw [harg]
      · have harg : ((n : ℤ) + 1 + (r.1 : ℤ) + ((c.1 + 1 : ℕ) : ℤ)) =
            ((n + r.1 + c.1 + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [harg, Int.natAbs_natCast]
    have hdetR : (chebMinorMatrix cor5H n m).det ≠ 0 :=
      det_chebMinorMatrix_cor5H_ne_zero (n + 2 * m) (by omega) n m hm1 rfl
    have hdetC : ((chebHMatrix cor5CounterexSeries n mVec).submatrix
        (⟨rFun, hr_inj⟩ : Fin m ↪ _) (⟨cFun, hc_inj⟩ : Fin m ↪ _)).det ≠ 0 := by
      rw [hsub, ← RingHom.map_det]
      exact Complex.ofRealHom.injective.ne hdetR
    have hge : m ≤ (chebHMatrix cor5CounterexSeries n mVec).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨⟨rFun, hr_inj⟩, ⟨cFun, hc_inj⟩, hdetC⟩
    have hle : (chebHMatrix cor5CounterexSeries n mVec).rank ≤ m := by
      simpa [hm] using (chebHMatrix cor5CounterexSeries n mVec).rank_le_height
    exact (le_antisymm hle hge).trans hm.symm

/-- `cor5CounterexSeries` is NOT weakly perfect: `det chebOddMatrix = h_0 - h_2 = 0` at
`(0, ![1])`. -/
theorem not_isWeaklyPerfect_cor5 :
    ¬ IsWeaklyPerfect (fun j ↦ (cor5CounterexSeries j).toTrigSeries.fourierCoeff) := by
  have hm : multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by simp [multiIndexOrder_def]
  have hn0 : hermiteNumDeg 0 (![1] : Fin 1 → ℕ) 0 = 0 := by simp [hermiteNumDeg_def, hm]
  have hodd : (chebOddMatrix cor5CounterexSeries 0 ![1]).det = 0 := by
    let e : Fin (multiIndexOrder (![1] : Fin 1 → ℕ)) ≃ Fin 1 := finCongr hm
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_one, Matrix.reindex_apply,
      Matrix.submatrix_apply, chebOddMatrix_apply]
    set idx := (hermiteRowEquiv (![1] : Fin 1 → ℕ)).symm (e.symm 0)
    have hj : idx.1 = 0 := Fin.eq_zero idx.1
    have hlt : idx.2.1 < 1 := by simpa [hj] using idx.2.2
    have hr : idx.2.1 = 0 := by omega
    have hq : (e.symm (0 : Fin 1)).1 = 0 := by simp [e]
    have hl : (hermiteNumDeg 0 (![1] : Fin 1 → ℕ) idx.1 : ℤ) + 1 + (idx.2.1 : ℤ) = 1 := by
      rw [hr, hj, hn0]; norm_num
    change ((cor5CounterexSeries idx.1).hcoeff ((hermiteNumDeg 0 ![1] idx.1 : ℤ) + 1 +
        (idx.2.1 : ℤ) - ((e.symm 0).1 + 1 : ℤ)) : ℂ) -
      ((cor5CounterexSeries idx.1).hcoeff ((hermiteNumDeg 0 ![1] idx.1 : ℤ) + 1 +
        (idx.2.1 : ℤ) + ((e.symm 0).1 + 1 : ℤ)) : ℂ) = 0
    rw [hl, hq, hj, cor5CounterexSeries_def]; dsimp only
    rw [show (1 : ℤ) - ((0 : ℕ) + 1 : ℤ) = 0 by ring,
      show (1 : ℤ) + ((0 : ℕ) + 1 : ℤ) = 2 by ring,
      cor5CounterexCheb_hcoeff, cor5CounterexCheb_hcoeff]
    simp [cor5H_zero, cor5H_two]
  intro hwp
  have hwn := (isWeaklyPerfect_iff _).mp hwp 0 ![1] (fun h0 ↦ by simpa using congrFun h0 0)
  exact ((isWeaklyNormal_toTrigSeries_iff cor5CounterexSeries 0 ![1]).mp hwn).2.2 hodd

/-- **Literal refutation of Corollary 5 necessity (L938–941)**: universal uniqueness of
Problem `A^{ch}` across all multi-indices does NOT imply weak perfection of `toTrigSeries`. -/
theorem not_cor5_necessity :
    ¬ ∀ f : Fin 1 → ChebSeries,
      (∀ (n : ℕ) (mVec : Fin 1 → ℕ), HasUniqueChebHermitePade f n mVec) →
      IsWeaklyPerfect (fun j ↦ (f j).toTrigSeries.fourierCoeff) := fun h ↦
  not_isWeaklyPerfect_cor5 (h cor5CounterexSeries forall_hasUniqueChebHermitePade_cor5)

end Cor5Counterexample

end Papers.arxiv_2507_15672
