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

public import Papers.arxiv_2507_15672.TrigonometricHermitePadeDefs

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Trigonometric Hermite–Padé Approximations: Main Theorems (Sections 2.1–2.2)

Formalization of unconditional existence, Theorem 3 (criterion, explicit
determinantal representations Eqs. (17)–(19) including the convergent analytic
residual expansion), Remarks 2–4, Corollaries 2 and 3, and a concrete
non-vacuity witness for trigonometric Hermite–Padé approximations in Starovoitov, Kruglikov, and
Osnach (`arXiv:2507.15672`).

## Main declarations

* `laurentOfKerVec`, `exists_isTrigHermitePadeApprox`: kernel-vector Laurent construction and
  unconditional existence of solutions to Problem `A^t`.
* `trigQPoly_eq_laurentOfKerVec`, `trigDegLE_trigQPoly`, `trigDegLE_trigPPoly`,
  `trigRemDet_eq_trigMulCoeff`, `trigCofactor_mem_ker`,
  `trigMulCoeff_trigQPoly_sub_trigPPoly_eq_zero`,
  `trigMulCoeff_trigQPoly_sub_trigPPoly_eq_trigRemDet`, `evalTrig_trigQPoly_eq_trigDDet`,
  `trigQPoly_coeff_zero_eq_trigDeltaDet`: algebraic and determinantal identities for `Q^t`,
  `P^t_j`, and `d^j_l`.
* `isTrigHermitePadeApprox_trigPPoly_trigQPoly_of_isWeaklyNormal`,
  `trigHermitePade_eq_smul_trigPPoly_trigQPoly_of_isWeaklyNormal`,
  `hasUniqueTrigHermitePade_iff_isWeaklyNormal`, `hasSum_evalTrig_trigQPoly_sub_trigPPoly`:
  Theorem 3, uniqueness criterion, and analytic residual expansion (Eq. (19)).
* `isWeaklyNormal_of_trigDeltaDet_ne_zero`, `trigQPoly_congr_of_mVec_eq_zero`,
  `hasUniqueTrigHermitePade_zero`, `trigCofactor_rev_of_isHermitian`,
  `trigRemDet_neg_of_isHermitian`, `isHermitianCoeff_trigQPoly`, `isHermitianCoeff_trigPPoly`,
  `exists_realTrigPoly_hermitePade_of_isWeaklyNormal`,
  `forall_hasUniqueTrigHermitePade_ne_zero_iff_isWeaklyPerfect`,
  `forall_hasUniqueTrigHermitePade_iff_isWeaklyPerfect`,
  `hasUniqueTrigHermitePade_witness_cos`: Remarks 2–4, Corollaries 2–3,
  and non-vacuity witness.
-/

public section

open scoped Matrix Polynomial LaurentPolynomial BigOperators ComplexConjugate

namespace Papers.arxiv_2507_15672

section MainTheorems

private lemma coeff_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ℂ[T;T⁻¹]) (p : ℤ) :
    (∑ i ∈ s, g i).coeff p = ∑ i ∈ s, (g i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Construct the symmetric Laurent polynomial `∑ col, v col * T^(col - m)` from a vector
`v : Fin (2 * m + 1) → ℂ`. -/
noncomputable def laurentOfKerVec (m : ℕ) (v : Fin (2 * m + 1) → ℂ) : ℂ[T;T⁻¹] :=
  ∑ col : Fin (2 * m + 1), LaurentPolynomial.C (v col) * LaurentPolynomial.T (trigColExp m col)

theorem laurentOfKerVec_def (m : ℕ) (v : Fin (2 * m + 1) → ℂ) :
    laurentOfKerVec m v = ∑ col : Fin (2 * m + 1),
      LaurentPolynomial.C (v col) * LaurentPolynomial.T (trigColExp m col) := by rfl

/-- `laurentOfKerVec m v` has trigonometric degree at most `m`. -/
theorem trigDegLE_laurentOfKerVec (m : ℕ) (v : Fin (2 * m + 1) → ℂ) :
    TrigDegLE (laurentOfKerVec m v) m := by
  rw [trigDegLE_iff]
  intro p hp; rw [laurentOfKerVec, coeff_sum_apply]
  refine Finset.sum_eq_zero fun col _ ↦ ?_
  have hle := trigColExp_abs_le m col
  have hne : trigColExp m col ≠ p := fun h ↦ by subst h; omega
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

@[simp] theorem coeff_laurentOfKerVec (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (col : Fin (2 * m + 1)) :
    (laurentOfKerVec m v).coeff (trigColExp m col) = v col := by
  rw [laurentOfKerVec, coeff_sum_apply, Finset.sum_eq_single col]
  · simp [LaurentPolynomial.coeff_C_mul]
  · intro col' _ hne
    have hne' : trigColExp m col' ≠ trigColExp m col := fun heq ↦ hne (by
      ext; simp only [trigColExp_def] at heq; omega)
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Convolution of `laurentOfKerVec m v` with `d : ℤ → ℂ`. -/
theorem trigMulCoeff_laurentOfKerVec (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (d : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff (laurentOfKerVec m v) d l =
      ∑ col : Fin (2 * m + 1), v col * d (l - trigColExp m col) := by
  have hsub : (laurentOfKerVec m v).coeff.support ⊆
      Finset.image (trigColExp m) (Finset.univ : Finset (Fin (2 * m + 1))) := by
    intro p hp; rw [Finset.mem_image]
    have hle : |p| ≤ (m : ℤ) := by
      by_contra hgt
      exact Finsupp.mem_support_iff.mp hp
        ((trigDegLE_iff _ _).mp (trigDegLE_laurentOfKerVec m v) p (not_le.mp hgt))
    have hp' := abs_le.mp hle
    exact ⟨⟨(p + (m : ℤ)).toNat, by omega⟩, Finset.mem_univ _,
      by simp only [trigColExp_def]; omega⟩
  rw [trigMulCoeff_def, ← laurentPair_def, laurentPair_eq_sum_of_subset hsub, Finset.sum_image]
  · exact Finset.sum_congr rfl fun col _ ↦ by rw [coeff_laurentOfKerVec]
  · intro a _ b _ heq; ext; simp only [trigColExp_def] at heq; omega

private lemma mem_ker_trigHMatrix_iff {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (v : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → ℂ) :
    v ∈ LinearMap.ker (trigHMatrix c n mVec).mulVecLin ↔
      ∀ j : Fin k, ∀ l : ℤ, (PowerSeries.hermiteNumDeg n mVec j : ℤ) < |l| →
        |l| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ) →
        trigMulCoeff (laurentOfKerVec (PowerSeries.multiIndexOrder mVec) v) (c j) l = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  constructor
  · intro hv j l hlt hle
    rcases exists_trigRowIndex_of_shift n mVec j hlt hle with ⟨r, hrj, hrshift⟩
    have hi := hv ((trigRowEquiv mVec).symm r)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
      trigHMatrix_apply, (trigRowEquiv mVec).apply_symm_apply, hrj, hrshift] at hi
    rw [trigMulCoeff_laurentOfKerVec]; simpa [mul_comm] using hi
  · intro hvan i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, trigHMatrix_apply]
    have hb := trigRowShift_bounds n mVec (trigRowEquiv mVec i)
    have h := hvan (trigRowEquiv mVec i).2.1 (trigRowShift n mVec (trigRowEquiv mVec i)) hb.1 hb.2
    rw [trigMulCoeff_laurentOfKerVec] at h; simpa [mul_comm] using h

private lemma isTrigHermitePadeApprox_of_mem_ker {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    (mVec : Fin k → ℕ) (v : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → ℂ)
    (hv0 : v ≠ 0) (hvker : v ∈ LinearMap.ker (trigHMatrix c n mVec).mulVecLin) :
    IsTrigHermitePadeApprox c n mVec
      (fun j ↦ laurentOfFun (PowerSeries.hermiteNumDeg n mVec j)
        (trigMulCoeff (laurentOfKerVec (PowerSeries.multiIndexOrder mVec) v) (c j)))
      (laurentOfKerVec (PowerSeries.multiIndexOrder mVec) v) := by
  rw [isTrigHermitePadeApprox_iff]
  refine ⟨?_, trigDegLE_laurentOfKerVec _ v,
    fun j ↦ trigDegLE_laurentOfFun (PowerSeries.hermiteNumDeg n mVec j) _, fun j l hl ↦ ?_⟩
  · intro hQ0; apply hv0; ext col
    rw [← coeff_laurentOfKerVec (PowerSeries.multiIndexOrder mVec) v col, hQ0]; simp
  · by_cases hlj : |l| ≤ (PowerSeries.hermiteNumDeg n mVec j : ℤ)
    · rw [coeff_laurentOfFun _ _ hlj, sub_self]
    · rw [(trigDegLE_iff _ _).mp (trigDegLE_laurentOfFun _ _) l (not_le.mp hlj), sub_zero]
      exact (mem_ker_trigHMatrix_iff c n mVec v).mp hvker j l (not_le.mp hlj) hl

/-- Unconditional existence of a nontrivial solution to Problem `A^t` for every `(n, mVec)`. -/
theorem exists_isTrigHermitePadeApprox {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    ∃ (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]), IsTrigHermitePadeApprox c n mVec P Q := by
  let L := (trigHMatrix c n mVec).mulVecLin
  have hker_ne : L.ker ≠ ⊥ := by
    intro hbot
    have hbal := L.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hbal
    have hle : Module.finrank ℂ (LinearMap.range L) ≤ 2 * PowerSeries.multiIndexOrder mVec :=
      (trigHMatrix c n mVec).rank_le_height
    omega
  obtain ⟨v, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨_, _, isTrigHermitePadeApprox_of_mem_ker c n mVec v hv0 hvker⟩

/-- Determinantal polynomial `trigQPoly c n mVec` equals `laurentOfKerVec` of `trigCofactor`. -/
theorem trigQPoly_eq_laurentOfKerVec {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    trigQPoly c n mVec =
      laurentOfKerVec (PowerSeries.multiIndexOrder mVec) (trigCofactor c n mVec) := by
  rw [trigQPoly_def, det_trigDBordered, laurentOfKerVec_def]

/-- Degree bound `TrigDegLE (trigQPoly c n mVec) m`. -/
theorem trigDegLE_trigQPoly {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    TrigDegLE (trigQPoly c n mVec) (PowerSeries.multiIndexOrder mVec) := by
  rw [trigQPoly_eq_laurentOfKerVec]; exact trigDegLE_laurentOfKerVec _ _

/-- Degree bound `TrigDegLE (trigPPoly c n mVec j) (hermiteNumDeg n mVec j)`. -/
theorem trigDegLE_trigPPoly {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : TrigDegLE (trigPPoly c n mVec j) (PowerSeries.hermiteNumDeg n mVec j) := by
  rw [trigPPoly_def]; exact trigDegLE_laurentOfFun _ _

/-- Remainder determinant `trigRemDet` equals the convolution coefficient `trigMulCoeff` of
`trigQPoly`. -/
theorem trigRemDet_eq_trigMulCoeff {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℤ) :
    trigRemDet c n mVec j l = trigMulCoeff (trigQPoly c n mVec) (c j) l := by
  rw [trigRemDet_def, det_trigDBordered, trigQPoly_eq_laurentOfKerVec,
    trigMulCoeff_laurentOfKerVec]
  rfl

private lemma trigPPoly_eq_laurentOfFun_trigMul {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    trigPPoly c n mVec j = laurentOfFun (PowerSeries.hermiteNumDeg n mVec j)
      (trigMulCoeff (trigQPoly c n mVec) (c j)) := by
  rw [trigPPoly_def]; congr 1; funext l; exact trigRemDet_eq_trigMulCoeff c n mVec j l

/-- The cofactor vector `trigCofactor c n mVec` always lies in `ker (trigHMatrix c n mVec)`. -/
theorem trigCofactor_mem_ker {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    trigCofactor c n mVec ∈ LinearMap.ker (trigHMatrix c n mVec).mulVecLin := by
  rw [LinearMap.mem_ker, funext_iff]; intro i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hdet := (det_trigDBordered (RingHom.id ℂ) c n mVec
    (fun col ↦ trigHMatrix c n mVec i col)).symm
  have hzero : (trigDBordered (RingHom.id ℂ) c n mVec
      (fun col ↦ trigHMatrix c n mVec i col)).det = 0 :=
    Matrix.det_zero_of_row_eq (i := trigMiddleIdx (PowerSeries.multiIndexOrder mVec))
      (j := (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).succAbove i)
      (Fin.succAbove_ne _ i).symm (by ext col; simp)
  simp only [RingHom.id_apply] at hdet
  rw [hzero] at hdet
  rw [← hdet]; exact Finset.sum_congr rfl fun col _ ↦ mul_comm _ _

/-- Coefficient identity (Eq. (18)): for `|l| ≤ n + m`, the residual vanishes. -/
theorem trigMulCoeff_trigQPoly_sub_trigPPoly_eq_zero {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) {l : ℤ}
    (hl : |l| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ)) :
    trigMulCoeff (trigQPoly c n mVec) (c j) l - (trigPPoly c n mVec j).coeff l = 0 := by
  rw [trigPPoly_eq_laurentOfFun_trigMul]
  by_cases hlj : |l| ≤ (PowerSeries.hermiteNumDeg n mVec j : ℤ)
  · rw [coeff_laurentOfFun _ _ hlj, sub_self]
  · rw [(trigDegLE_iff _ _).mp (trigDegLE_laurentOfFun _ _) l (not_le.mp hlj), sub_zero,
      trigQPoly_eq_laurentOfKerVec]
    exact (mem_ker_trigHMatrix_iff c n mVec _).mp (trigCofactor_mem_ker c n mVec) j l
      (not_le.mp hlj) hl

/-- Remainder identity (Eq. (19)): for `|l| > n + m`, the residual coeff is `d^j_l`. -/
theorem trigMulCoeff_trigQPoly_sub_trigPPoly_eq_trigRemDet {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) {l : ℤ}
    (hl : (n + PowerSeries.multiIndexOrder mVec : ℤ) < |l|) :
    trigMulCoeff (trigQPoly c n mVec) (c j) l - (trigPPoly c n mVec j).coeff l =
      trigRemDet c n mVec j l := by
  have hgt : (PowerSeries.hermiteNumDeg n mVec j : ℤ) < |l| := by
    rw [PowerSeries.hermiteNumDeg_def]
    exact lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.sub_le _ _)) hl
  rw [(trigDegLE_iff _ _).mp (trigDegLE_trigPPoly c n mVec j) l hgt, sub_zero,
    trigRemDet_eq_trigMulCoeff]

/-- Evaluating `trigQPoly` via `evalTrig` recovers the determinant `trigDDet`. -/
theorem evalTrig_trigQPoly_eq_trigDDet {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (x : ℝ) : evalTrig (trigQPoly c n mVec) x = trigDDet c n mVec x := by
  rw [trigQPoly_eq_laurentOfKerVec, trigDDet_def, det_trigDBordered, laurentOfKerVec_def]
  simp only [RingHom.id_apply]
  have heval : ∀ s : Finset (Fin (2 * PowerSeries.multiIndexOrder mVec + 1)),
      evalTrig (∑ col ∈ s, LaurentPolynomial.C (trigCofactor c n mVec col) *
        LaurentPolynomial.T (trigColExp (PowerSeries.multiIndexOrder mVec) col)) x =
      ∑ col ∈ s, evalTrig (LaurentPolynomial.C (trigCofactor c n mVec col) *
        LaurentPolynomial.T (trigColExp (PowerSeries.multiIndexOrder mVec) col)) x := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [heval]; exact Finset.sum_congr rfl fun col _ ↦ evalTrig_C_mul_T _ _ x

/-- Constant coefficient of `trigQPoly` equals `trigDeltaDet`. -/
theorem trigQPoly_coeff_zero_eq_trigDeltaDet {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    (mVec : Fin k → ℕ) : (trigQPoly c n mVec).coeff 0 = trigDeltaDet c n mVec := by
  rw [trigQPoly_eq_laurentOfKerVec,
    ← trigColExp_trigMiddleIdx (PowerSeries.multiIndexOrder mVec),
    coeff_laurentOfKerVec, trigCofactor_def, trigDeltaDet_def, trigDeltaMatrix_def]
  have hsign : (-1 : ℂ) ^ (PowerSeries.multiIndexOrder mVec +
      (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).1) = 1 := by
    rw [trigMiddleIdx_def]; dsimp; rw [← two_mul, pow_mul]; norm_num
  rw [hsign, one_mul]

private lemma exists_cofactor_ne_zero_of_rank_eq {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    (mVec : Fin k → ℕ)
    (hrank : (trigHMatrix c n mVec).rank = 2 * PowerSeries.multiIndexOrder mVec) :
    ∃ s : Fin (2 * PowerSeries.multiIndexOrder mVec + 1), trigCofactor c n mVec s ≠ 0 := by
  set m := PowerSeries.multiIndexOrder mVec; set A := trigHMatrix c n mVec
  obtain ⟨rIdx, cIdx, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank.ge
  let σr : Fin (2 * m) ≃ Fin (2 * m) :=
    Equiv.ofBijective rIdx ((Fintype.bijective_iff_injective_and_card rIdx).mpr
      ⟨rIdx.injective, rfl⟩)
  have hcard : (Finset.univ.map cIdx)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
  have hrange : Set.range cIdx = Set.range s.succAbove := by
    have hmap : Finset.univ.map cIdx = Finset.univ.map s.succAboveEmb := by
      have hsub : Finset.univ.map s.succAboveEmb ⊆ Finset.univ.map cIdx := by
        intro x hx
        rw [← compl_compl (Finset.univ.map cIdx), hs, Finset.mem_compl, Finset.mem_singleton]
        obtain ⟨k₀, -, rfl⟩ := Finset.mem_map.mp hx; exact Fin.succAbove_ne s k₀
      exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
    simpa [Finset.coe_map] using
      congrArg (fun t : Finset (Fin (2 * m + 1)) ↦ (t : Set (Fin (2 * m + 1)))) hmap
  let ec : Fin (2 * m) ≃ Set.range cIdx := Equiv.ofInjective cIdx cIdx.injective
  let es : Fin (2 * m) ≃ Set.range s.succAbove :=
    Equiv.ofInjective s.succAbove (Fin.strictMono_succAbove s).injective
  let esub : Set.range cIdx ≃ Set.range s.succAbove :=
    ⟨fun y ↦ ⟨y.1, hrange ▸ y.2⟩, fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σc : Fin (2 * m) ≃ Fin (2 * m) := ec.trans (esub.trans es.symm)
  have hc_eq : (cIdx : Fin (2 * m) → Fin (2 * m + 1)) = s.succAbove ∘ σc := funext fun x ↦ by
    change cIdx x = (Subtype.val : Set.range s.succAbove → Fin (2 * m + 1))
      (es (es.symm (esub (ec x))))
    rw [es.apply_symm_apply]; rfl
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun i₀ c₀ ↦ A i₀ (s.succAbove c₀)
  have hsub : A.submatrix rIdx cIdx = M.submatrix σr σc := by
    ext i₀ c₀; dsimp [M, σr]; rw [hc_eq]; rfl
  have hMdet : M.det ≠ 0 := fun h0 ↦
    (Matrix.det_eq_zero_iff_rank_lt_card.mp h0).ne
      (by rw [← Matrix.rank_submatrix M σr σc, ← hsub, Matrix.rank_of_det_ne_zero hdet])
  exact ⟨s, by rw [trigCofactor_def]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hMdet⟩

/-- Theorem 3 (explicit determinantal solution): when `(n, mVec)` is weakly normal,
`(trigPPoly c n mVec, trigQPoly c n mVec)` solves Problem `A^t`. -/
theorem isTrigHermitePadeApprox_trigPPoly_trigQPoly_of_isWeaklyNormal {k : ℕ}
    {c : Fin k → ℤ → ℂ} {n : ℕ} {mVec : Fin k → ℕ} (hwn : IsWeaklyNormal c n mVec) :
    trigQPoly c n mVec ≠ 0 ∧
      IsTrigHermitePadeApprox c n mVec (trigPPoly c n mVec) (trigQPoly c n mVec) := by
  rw [isWeaklyNormal_iff] at hwn
  obtain ⟨s, hs⟩ := exists_cofactor_ne_zero_of_rank_eq c n mVec hwn.2
  have hsol := isTrigHermitePadeApprox_of_mem_ker c n mVec (trigCofactor c n mVec)
    (fun h0 ↦ hs (congrFun h0 s)) (trigCofactor_mem_ker c n mVec)
  rw [← trigQPoly_eq_laurentOfKerVec] at hsol
  have hP : (fun j ↦ laurentOfFun (PowerSeries.hermiteNumDeg n mVec j)
      (trigMulCoeff (trigQPoly c n mVec) (c j))) = trigPPoly c n mVec :=
    funext fun j ↦ (trigPPoly_eq_laurentOfFun_trigMul c n mVec j).symm
  rw [hP] at hsol
  exact ⟨(isTrigHermitePadeApprox_iff _ _ _ _ _).mp hsol |>.1, hsol⟩

/-- Theorem 3 (uniqueness): when `(n, mVec)` is weakly normal, every solution
`(P, Q)` to Problem `A^t` is a nonzero complex multiple of `(trigPPoly, trigQPoly)`. -/
theorem trigHermitePade_eq_smul_trigPPoly_trigQPoly_of_isWeaklyNormal {k : ℕ}
    {c : Fin k → ℤ → ℂ} {n : ℕ} {mVec : Fin k → ℕ} (hwn : IsWeaklyNormal c n mVec)
    {P : Fin k → ℂ[T;T⁻¹]} {Q : ℂ[T;T⁻¹]} (hPQ : IsTrigHermitePadeApprox c n mVec P Q) :
    ∃ μ : ℂ, μ ≠ 0 ∧ Q = LaurentPolynomial.C μ * trigQPoly c n mVec ∧
      ∀ j : Fin k, P j = LaurentPolynomial.C μ * trigPPoly c n mVec j := by
  rw [isWeaklyNormal_iff] at hwn
  rw [isTrigHermitePadeApprox_iff] at hPQ
  set m := PowerSeries.multiIndexOrder mVec; let u := trigCofactor c n mVec
  obtain ⟨s, hs⟩ := exists_cofactor_ne_zero_of_rank_eq c n mVec hwn.2
  have hu0 : u ≠ 0 := fun h0 ↦ hs (congrFun h0 s)
  let L := (trigHMatrix c n mVec).mulVecLin
  have hker_dim : Module.finrank ℂ L.ker = 1 := by
    have hbal := L.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
    have hr : Module.finrank ℂ (LinearMap.range L) = 2 * m := hwn.2; omega
  have hspan_eq : Submodule.span ℂ ({u} : Set (Fin (2 * m + 1) → ℂ)) = L.ker :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (trigCofactor_mem_ker c n mVec)))
      (by rw [finrank_span_singleton hu0, hker_dim])
  let v : Fin (2 * m + 1) → ℂ := fun col ↦ Q.coeff (trigColExp m col)
  have hv_mem : v ∈ L.ker := by
    rw [mem_ker_trigHMatrix_iff]; intro j l hlt hle
    have hQeq : laurentOfKerVec m v = Q :=
      eq_of_trigDegLE_of_coeff_eq (trigDegLE_laurentOfKerVec m v) hPQ.2.1 fun p hp ↦ by
        have hp' := abs_le.mp hp
        let col : Fin (2 * m + 1) := ⟨(p + (m : ℤ)).toNat, by omega⟩
        have hc : trigColExp m col = p := by simp [col, trigColExp_def]; omega
        rw [← hc, coeff_laurentOfKerVec]
    rw [hQeq]
    calc trigMulCoeff Q (c j) l
        = trigMulCoeff Q (c j) l - (P j).coeff l := by
          rw [(trigDegLE_iff _ _).mp (hPQ.2.2.1 j) l hlt, sub_zero]
      _ = 0 := hPQ.2.2.2 j l hle
  rw [← hspan_eq, Submodule.mem_span_singleton] at hv_mem
  rcases hv_mem with ⟨μ, hμv⟩
  have hQ_eq : Q = LaurentPolynomial.C μ * trigQPoly c n mVec :=
    eq_of_trigDegLE_of_coeff_eq hPQ.2.1 (trigDegLE_C_mul μ (trigDegLE_trigQPoly c n mVec))
      fun p hp ↦ by
        have hp' := abs_le.mp hp
        let col : Fin (2 * m + 1) := ⟨(p + (m : ℤ)).toNat, by omega⟩
        have hc : trigColExp m col = p := by simp [col, trigColExp_def]; omega
        rw [← hc, LaurentPolynomial.coeff_C_mul, trigQPoly_eq_laurentOfKerVec,
          coeff_laurentOfKerVec]
        exact (congrFun hμv col).symm
  have hμ0 : μ ≠ 0 := fun h0 ↦ hPQ.1 (by rw [hQ_eq, h0, map_zero, zero_mul])
  have hP_eq : ∀ j : Fin k, P j = LaurentPolynomial.C μ * trigPPoly c n mVec j := fun j ↦
    eq_of_trigDegLE_of_coeff_eq (hPQ.2.2.1 j) (trigDegLE_C_mul μ (trigDegLE_trigPPoly c n mVec j))
      fun p hp ↦ by
        have hp' : |p| ≤ (n + m : ℤ) := by
          have := Nat.sub_le (n + m) (mVec j)
          rw [PowerSeries.hermiteNumDeg_def] at hp; omega
        have h1 := sub_eq_zero.mp (hPQ.2.2.2 j p hp')
        have h2 := sub_eq_zero.mp (trigMulCoeff_trigQPoly_sub_trigPPoly_eq_zero c n mVec j hp')
        rw [LaurentPolynomial.coeff_C_mul, ← h1, ← h2, hQ_eq, trigMulCoeff_C_mul]
  exact ⟨μ, hμ0, hQ_eq, hP_eq⟩

/-- Theorem 3 (criterion): for `mVec ≠ 0`, Problem `A^t` has a unique solution iff
`(n, mVec)` is weakly normal for `c`. -/
theorem hasUniqueTrigHermitePade_iff_isWeaklyNormal {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    {mVec : Fin k → ℕ} (hm0 : mVec ≠ 0) :
    HasUniqueTrigHermitePade c n mVec ↔ IsWeaklyNormal c n mVec := by
  constructor
  · intro huniq
    rw [isWeaklyNormal_iff]; refine ⟨hm0, ?_⟩
    set m := PowerSeries.multiIndexOrder mVec; by_contra hne
    have hlt : (trigHMatrix c n mVec).rank < 2 * m :=
      lt_of_le_of_ne (trigHMatrix c n mVec).rank_le_height hne
    let L := (trigHMatrix c n mVec).mulVecLin
    have hbal := L.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
    have hker_ge : 2 ≤ Module.finrank ℂ L.ker := by
      change Module.finrank ℂ (LinearMap.range L) < 2 * m at hlt; omega
    rw [hasUniqueTrigHermitePade_iff] at huniq
    rcases huniq with ⟨Q₀, P₀, _, hAll⟩
    let u₀ : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → ℂ :=
      fun col ↦ Q₀.coeff (trigColExp m col)
    have hnot_le : ¬ L.ker ≤ Submodule.span ℂ
        ({u₀} : Set (Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → ℂ)) := fun hsub ↦ by
      have hf := Submodule.finrank_mono hsub
      have hsp : Module.finrank ℂ (Submodule.span ℂ
          ({u₀} : Set (Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → ℂ))) ≤ 1 := by
        by_cases hu : u₀ = 0
        · rw [hu, Submodule.span_eq_bot.mpr (by simp), finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton hu]
      have hcontra := hker_ge.trans (hf.trans hsp)
      omega
    obtain ⟨v, hvker, hvnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hv0 : v ≠ 0 := fun h0 ↦ hvnot (h0 ▸ Submodule.zero_mem _)
    obtain ⟨μ, _, hQeq, _⟩ := hAll _ _ (isTrigHermitePadeApprox_of_mem_ker c n mVec v hv0 hvker)
    apply hvnot; rw [Submodule.mem_span_singleton]; refine ⟨μ, ?_⟩; ext col
    have hc := congrArg (fun r : ℂ[T;T⁻¹] ↦ r.coeff (trigColExp m col)) hQeq
    rw [coeff_laurentOfKerVec, LaurentPolynomial.coeff_C_mul] at hc; simpa [u₀] using hc.symm
  · intro hwn
    obtain ⟨_, hsol⟩ := isTrigHermitePadeApprox_trigPPoly_trigQPoly_of_isWeaklyNormal hwn
    rw [hasUniqueTrigHermitePade_iff]
    exact ⟨trigQPoly c n mVec, trigPPoly c n mVec, hsol,
      fun Q' P' hPQ' ↦ trigHermitePade_eq_smul_trigPPoly_trigQPoly_of_isWeaklyNormal hwn hPQ'⟩

/-- Analytic residual expansion (Eq. (19)): under pointwise convergence and absolute
summability of `f j`, `evalTrig (trigQPoly c n mVec) x * fn j x - evalTrig (trigPPoly c n mVec j) x`
is the `HasSum` of the tail series over `n + m + 1 ≤ p`. -/
theorem hasSum_evalTrig_trigQPoly_sub_trigPPoly {k : ℕ} (f : Fin k → TrigSeries)
    {fn : Fin k → ℝ → ℝ} (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k)
    (hconv : (f j).ConvergesTo (fn j))
    (habs : Summable (fun l : ℕ ↦ |(f j).a l| + |(f j).b l|)) (x : ℝ) :
    let c := fun i ↦ (f i).fourierCoeff
    let m := PowerSeries.multiIndexOrder mVec
    HasSum (fun p : {p : ℕ // n + m + 1 ≤ p} ↦
        trigRemDet c n mVec j (p.1 : ℤ) *
          Complex.exp ((p.1 : ℂ) * (x : ℂ) * Complex.I) +
        trigRemDet c n mVec j (-(p.1 : ℤ)) *
          Complex.exp (-(p.1 : ℂ) * (x : ℂ) * Complex.I))
      (evalTrig (trigQPoly c n mVec) x * (fn j x : ℂ) -
        evalTrig (trigPPoly c n mVec j) x) := by
  intro c m
  let g : ℤ → ℂ := fun l ↦
    trigMulCoeff (trigQPoly c n mVec) (c j) l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)
  let s : Finset ℤ := Finset.Icc (-(n + m : ℤ)) (n + m : ℤ)
  have hfull : HasSum g (evalTrig (trigQPoly c n mVec) x * (fn j x : ℂ)) :=
    hasSum_trigMulCoeff_of_convergesTo (trigQPoly c n mVec) (f j) hconv habs x
  have hdegP : TrigDegLE (trigPPoly c n mVec j) (n + m) := by
    rw [trigDegLE_iff]; intro l hl
    have hlt : (PowerSeries.hermiteNumDeg n mVec j : ℤ) < |l| := by
      rw [PowerSeries.hermiteNumDeg_def]
      exact lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.sub_le _ _)) hl
    exact (trigDegLE_iff _ _).mp (trigDegLE_trigPPoly c n mVec j) l hlt
  have hs : Finset.Icc (-((n + m : ℕ) : ℤ)) ((n + m : ℕ) : ℤ) = s := by simp [s]
  have hPsum : evalTrig (trigPPoly c n mVec j) x = ∑ l ∈ s, g l := by
    rw [evalTrig_eq_sum_Icc hdegP x, hs]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have habsl : |l| ≤ (n + m : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hl)
    rw [← sub_eq_zero.mp (trigMulCoeff_trigQPoly_sub_trigPPoly_eq_zero c n mVec j habsl)]
  have hcompl : HasSum (fun l : ↥(sᶜ : Set ℤ) ↦ g l.1)
      (evalTrig (trigQPoly c n mVec) x * (fn j x : ℂ) - evalTrig (trigPPoly c n mVec j) x) := by
    refine (Finset.hasSum_compl_iff s).mpr ?_
    simpa [hPsum] using hfull
  have hm1 : ∀ p : {p : ℕ // n + m + 1 ≤ p}, (p.1 : ℤ) ∈ (sᶜ : Set ℤ) := fun p ↦ by
    simp only [Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]; omega
  have hm2 : ∀ p : {p : ℕ // n + m + 1 ≤ p}, -(p.1 : ℤ) ∈ (sᶜ : Set ℤ) := fun p ↦ by
    simp only [Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]; omega
  have hi1 : ∀ l ∈ (sᶜ : Set ℤ), 0 ≤ l → n + m + 1 ≤ l.toNat := fun l hl _ ↦ by
    simp only [Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc,
      not_and_or, not_le] at hl
    omega
  have hi2 : ∀ l ∈ (sᶜ : Set ℤ), ¬ 0 ≤ l → n + m + 1 ≤ l.natAbs := fun l hl _ ↦ by
    simp only [Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc,
      not_and_or, not_le] at hl
    omega
  let e : ({p : ℕ // n + m + 1 ≤ p} ⊕ {p : ℕ // n + m + 1 ≤ p}) ≃ ↥(sᶜ : Set ℤ) :=
    { toFun := Sum.elim (fun p ↦ ⟨(p.1 : ℤ), hm1 p⟩) (fun p ↦ ⟨-(p.1 : ℤ), hm2 p⟩)
      invFun := fun l ↦
        if hl : 0 ≤ l.1 then Sum.inl ⟨l.1.toNat, hi1 l.1 l.2 hl⟩
        else Sum.inr ⟨l.1.natAbs, hi2 l.1 l.2 hl⟩
      left_inv := by
        rintro (p | p)
        · dsimp
        · dsimp; split_ifs with hl
          · have := p.2; omega
          · exact congrArg Sum.inr (Subtype.ext (by dsimp; omega))
      right_inv := fun l ↦ by
        dsimp
        split_ifs with hl
        · ext; dsimp; omega
        · ext; dsimp; omega }
  have helim : HasSum (fun y ↦ g (e y).1)
      (evalTrig (trigQPoly c n mVec) x * (fn j x : ℂ) - evalTrig (trigPPoly c n mVec j) x) :=
    e.hasSum_iff.mpr hcompl
  have hu : Summable (fun p : {p : ℕ // n + m + 1 ≤ p} ↦ g (e (Sum.inl p)).1) :=
    helim.summable.comp_injective Sum.inl_injective
  have hv : Summable (fun p : {p : ℕ // n + m + 1 ≤ p} ↦ g (e (Sum.inr p)).1) :=
    helim.summable.comp_injective Sum.inr_injective
  have hsum_eq : (∑' p : {p : ℕ // n + m + 1 ≤ p}, g (e (Sum.inl p)).1) +
      (∑' p : {p : ℕ // n + m + 1 ≤ p}, g (e (Sum.inr p)).1) =
      evalTrig (trigQPoly c n mVec) x * (fn j x : ℂ) - evalTrig (trigPPoly c n mVec j) x :=
    (HasSum.sum hu.hasSum hv.hasSum).unique helim
  have hadd := hsum_eq ▸ (hu.hasSum.add hv.hasSum)
  refine hadd.congr_fun fun p ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, g, trigRemDet_eq_trigMulCoeff,
    Int.cast_neg, Int.cast_natCast, neg_mul]

/-- If `trigDeltaDet c n mVec ≠ 0`, then `(n, mVec)` is weakly normal (`[Star-Lab]`). -/
theorem isWeaklyNormal_of_trigDeltaDet_ne_zero {k : ℕ} {c : Fin k → ℤ → ℂ} {n : ℕ}
    {mVec : Fin k → ℕ} (hm0 : mVec ≠ 0) (hdet : trigDeltaDet c n mVec ≠ 0) :
    IsWeaklyNormal c n mVec := by
  rw [isWeaklyNormal_iff]
  refine ⟨hm0, le_antisymm (trigHMatrix c n mVec).rank_le_height ?_⟩
  have hsub : (trigDeltaMatrix c n mVec).rank = 2 * PowerSeries.multiIndexOrder mVec := by
    rw [trigDeltaDet_def] at hdet
    simpa using Matrix.rank_of_det_ne_zero hdet
  rw [trigDeltaMatrix_def] at hsub
  exact (le_of_eq hsub.symm).trans (Matrix.rank_submatrix_le (trigHMatrix c n mVec) id
    (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).succAbove)

/-- Remark 2: when `mVec j₀ = 0`, changing `c j₀` does not change `trigHMatrix`,
`trigQPoly`, `trigDeltaDet`, or `IsWeaklyNormal`. -/
theorem trigQPoly_congr_of_mVec_eq_zero {k : ℕ} {c₁ c₂ : Fin k → ℤ → ℂ} (n : ℕ)
    {mVec : Fin k → ℕ} (hagree : ∀ j : Fin k, mVec j ≠ 0 → c₁ j = c₂ j) :
    trigHMatrix c₁ n mVec = trigHMatrix c₂ n mVec ∧
      trigQPoly c₁ n mVec = trigQPoly c₂ n mVec ∧
      trigDeltaDet c₁ n mVec = trigDeltaDet c₂ n mVec ∧
      (IsWeaklyNormal c₁ n mVec ↔ IsWeaklyNormal c₂ n mVec) := by
  have hH : trigHMatrix c₁ n mVec = trigHMatrix c₂ n mVec := by
    ext i col; simp only [trigHMatrix_apply]
    have hpos : (trigRowEquiv mVec i).2.2.1 < mVec (trigRowEquiv mVec i).2.1 :=
      (trigRowEquiv mVec i).2.2.2
    rw [hagree _ (by omega)]
  refine ⟨hH, ?_, ?_, ?_⟩
  · simp only [trigQPoly_def, trigDBordered_def, hH]
  · simp only [trigDeltaDet_def, trigDeltaMatrix_def, hH]
  · simp [isWeaklyNormal_iff, hH]

/-- Remark 3: when `mVec = 0`, Problem `A^t` always has a unique solution,
given up to a nonzero scalar factor by `Q = 1` and the `n`-th partial Fourier sums. -/
theorem hasUniqueTrigHermitePade_zero {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) :
    HasUniqueTrigHermitePade c n (0 : Fin k → ℕ) := by
  have hm0 : PowerSeries.multiIndexOrder (0 : Fin k → ℕ) = 0 := by
    simp [PowerSeries.multiIndexOrder_def]
  have hnj : ∀ j : Fin k, PowerSeries.hermiteNumDeg n (0 : Fin k → ℕ) j = n := fun j ↦ by
    simp [PowerSeries.hermiteNumDeg_def, hm0]
  let P₀ : Fin k → ℂ[T;T⁻¹] := fun j ↦ laurentOfFun n (c j)
  have hsol : IsTrigHermitePadeApprox c n (0 : Fin k → ℕ) P₀ 1 := by
    rw [isTrigHermitePadeApprox_iff]
    refine ⟨one_ne_zero, by rw [hm0]; exact trigDegLE_C 1 0,
      fun j ↦ by rw [hnj j]; exact trigDegLE_laurentOfFun n (c j), fun j l hl ↦ ?_⟩
    simp only [hm0] at hl
    rw [coeff_laurentOfFun n (c j) hl, trigMulCoeff_def, ← laurentPair_def]
    simp
  rw [hasUniqueTrigHermitePade_iff]
  refine ⟨1, P₀, hsol, fun Q' P' hPQ' ↦ ?_⟩
  rw [isTrigHermitePadeApprox_iff, hm0] at hPQ'
  rw [isTrigHermitePadeApprox_iff] at hsol
  have hQ0' : Q'.coeff 0 ≠ 0 := fun hc0 ↦ hPQ'.1 <| by
    ext p; by_cases hp : p = 0
    · subst hp; exact hc0
    · exact (trigDegLE_iff _ _).mp hPQ'.2.1 p (by simpa using abs_pos.mpr hp)
  have hQeq : Q' = LaurentPolynomial.C (Q'.coeff 0) * 1 :=
    eq_of_trigDegLE_of_coeff_eq hPQ'.2.1 (by simpa using trigDegLE_C (Q'.coeff 0) 0) fun q hq ↦ by
      have hq0 : q = 0 := by have := abs_le.mp hq; omega
      subst hq0; simp
  refine ⟨Q'.coeff 0, hQ0', hQeq, fun j ↦ ?_⟩
  refine eq_of_trigDegLE_of_coeff_eq (hPQ'.2.2.1 j)
    (trigDegLE_C_mul _ (by rw [hnj j]; exact trigDegLE_laurentOfFun n (c j))) fun p hp ↦ ?_
  rw [hnj j] at hp
  have hp1 : |p| ≤ (n + (0 : ℕ) : ℤ) := by simpa using hp
  have hp2 : |p| ≤ (n + PowerSeries.multiIndexOrder (0 : Fin k → ℕ) : ℤ) := by
    rw [hm0]; exact hp1
  have h1 := sub_eq_zero.mp (hPQ'.2.2.2 j p hp1)
  have h2 := sub_eq_zero.mp (hsol.2.2.2 j p hp2)
  rw [LaurentPolynomial.coeff_C_mul, ← h1, ← h2]
  conv_lhs => rw [hQeq, trigMulCoeff_C_mul]

/-- Hermitian symmetry of the cofactor vector (`trigCofactor`) under `Fin.rev`. -/
theorem trigCofactor_rev_of_isHermitian {k : ℕ} {c : Fin k → ℤ → ℂ}
    (hc : ∀ j : Fin k, IsHermitianCoeff (c j)) (n : ℕ) (mVec : Fin k → ℕ)
    (col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) :
    trigCofactor c n mVec (Fin.rev col) = starRingEnd ℂ (trigCofactor c n mVec col) := by
  let m := PowerSeries.multiIndexOrder mVec
  let M : Fin (2 * m + 1) → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := fun col₀ ↦
    trigDBordered (RingHom.id ℂ) c n mVec (fun j ↦ if j = col₀ then 1 else 0)
  have hdetM : ∀ col₀ : Fin (2 * m + 1), (M col₀).det = trigCofactor c n mVec col₀ :=
    fun col₀ ↦ by dsimp only [M]; rw [det_trigDBordered]; simp
  rw [← hdetM (Fin.rev col), ← hdetM col]
  let σ : Fin (2 * m + 1) ≃ Fin (2 * m + 1) := Fin.revPerm
  have hre : (M (Fin.rev col)).reindex σ σ = RingHom.mapMatrix (starRingEnd ℂ) (M col) := by
    ext i j
    simp only [Matrix.reindex_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    change (M (Fin.rev col)) (Fin.rev i) (Fin.rev j) = starRingEnd ℂ ((M col) i j)
    refine Fin.succAboveCases (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)) ?_ ?_ i
    · simp only [M, trigMiddleIdx_rev, trigDBordered_middle]
      split_ifs with h1 h2 h2
      · simp
      · exfalso; apply h2; ext; simp at h1 ⊢; omega
      · exfalso; apply h1; subst h2; rfl
      · simp
    · intro i₀
      rw [succAbove_trigMiddleIdx_rev (PowerSeries.multiIndexOrder mVec) i₀]
      simp only [M, trigDBordered_succAbove, RingHom.id_apply]
      exact trigHMatrix_rev_rev hc n mVec i₀ j
  rw [← Matrix.det_reindex_self σ (M (Fin.rev col)), hre, ← RingHom.map_det]

/-- Hermitian symmetry of the remainder determinant `trigRemDet` under `l ↦ -l`. -/
theorem trigRemDet_neg_of_isHermitian {k : ℕ} {c : Fin k → ℤ → ℂ}
    (hc : ∀ j : Fin k, IsHermitianCoeff (c j)) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℤ) :
    trigRemDet c n mVec j (-l) = starRingEnd ℂ (trigRemDet c n mVec j l) := by
  let m := PowerSeries.multiIndexOrder mVec
  let σ : Fin (2 * m + 1) ≃ Fin (2 * m + 1) := Fin.revPerm
  let M : ℤ → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := fun l₀ ↦
    trigDBordered (RingHom.id ℂ) c n mVec (fun col ↦ c j (l₀ - trigColExp m col))
  have hre : (M (-l)).reindex σ σ = RingHom.mapMatrix (starRingEnd ℂ) (M l) := by
    ext a b
    simp only [Matrix.reindex_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    change (M (-l)) (Fin.rev a) (Fin.rev b) = starRingEnd ℂ ((M l) a b)
    refine Fin.succAboveCases (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)) ?_ ?_ a
    · simp only [M, trigMiddleIdx_rev, trigDBordered_middle, trigColExp_rev]
      rw [show -l - -trigColExp m b = -(l - trigColExp m b) by ring]
      exact (isHermitianCoeff_iff _).mp (hc j) _
    · intro i₀
      rw [succAbove_trigMiddleIdx_rev (PowerSeries.multiIndexOrder mVec) i₀]
      simp only [M, trigDBordered_succAbove, RingHom.id_apply]
      exact trigHMatrix_rev_rev hc n mVec i₀ b
  rw [trigRemDet_def, trigRemDet_def]
  change (M (-l)).det = starRingEnd ℂ (M l).det
  rw [← Matrix.det_reindex_self σ (M (-l)), hre, ← RingHom.map_det]

/-- `trigQPoly` has Hermitian Fourier coefficients when all `c j` are Hermitian. -/
theorem isHermitianCoeff_trigQPoly {k : ℕ} {c : Fin k → ℤ → ℂ}
    (hc : ∀ j : Fin k, IsHermitianCoeff (c j)) (n : ℕ) (mVec : Fin k → ℕ) :
    IsHermitianCoeff (trigQPoly c n mVec).coeff := by
  rw [isHermitianCoeff_iff]
  set m := PowerSeries.multiIndexOrder mVec; intro p
  by_cases hp : |p| ≤ (m : ℤ)
  · have hp' := abs_le.mp hp
    let col : Fin (2 * m + 1) := ⟨(p + (m : ℤ)).toNat, by omega⟩
    have hcol : trigColExp m col = p := by simp [col, trigColExp_def]; omega
    have hcol' : trigColExp m col.rev = -p := by rw [trigColExp_rev, hcol]
    rw [trigQPoly_eq_laurentOfKerVec, ← hcol', ← hcol,
      coeff_laurentOfKerVec, coeff_laurentOfKerVec]
    exact trigCofactor_rev_of_isHermitian hc n mVec col
  · have hlt : (m : ℤ) < |p| := not_le.mp hp
    have hlt' : (m : ℤ) < |-p| := by simpa [abs_neg] using hlt
    rw [(trigDegLE_iff _ _).mp (trigDegLE_trigQPoly c n mVec) (-p) hlt',
      (trigDegLE_iff _ _).mp (trigDegLE_trigQPoly c n mVec) p hlt, map_zero]

/-- `trigPPoly` has Hermitian Fourier coefficients when all `c j` are Hermitian. -/
theorem isHermitianCoeff_trigPPoly {k : ℕ} {c : Fin k → ℤ → ℂ}
    (hc : ∀ j : Fin k, IsHermitianCoeff (c j)) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    IsHermitianCoeff (trigPPoly c n mVec j).coeff := by
  rw [isHermitianCoeff_iff]
  intro p; rw [trigPPoly_def]
  by_cases hp : |p| ≤ (PowerSeries.hermiteNumDeg n mVec j : ℤ)
  · have hnp : |-p| ≤ (PowerSeries.hermiteNumDeg n mVec j : ℤ) := by simpa [abs_neg] using hp
    rw [coeff_laurentOfFun _ _ hnp, coeff_laurentOfFun _ _ hp]
    exact trigRemDet_neg_of_isHermitian hc n mVec j p
  · have hlt : (PowerSeries.hermiteNumDeg n mVec j : ℤ) < |p| := not_le.mp hp
    have hlt' : (PowerSeries.hermiteNumDeg n mVec j : ℤ) < |-p| := by simpa [abs_neg] using hlt
    rw [(trigDegLE_iff _ _).mp (trigDegLE_laurentOfFun _ _) (-p) hlt',
      (trigDegLE_iff _ _).mp (trigDegLE_laurentOfFun _ _) p hlt, map_zero]

/-- Corollary 2: for a real trigonometric series system `f : Fin k → TrigSeries` and weakly
normal multi-index `(n, mVec)`, `(trigPPoly, trigQPoly)` are real trigonometric polynomials
represented by `Real.TrigPoly`, and every solution is a nonzero complex multiple of them. -/
theorem exists_realTrigPoly_hermitePade_of_isWeaklyNormal {k : ℕ} (f : Fin k → TrigSeries)
    (n : ℕ) (mVec : Fin k → ℕ) (hwn : IsWeaklyNormal (fun j ↦ (f j).fourierCoeff) n mVec) :
    let c := fun j ↦ (f j).fourierCoeff
    let Qℝ := toRealTrigPoly (trigQPoly c n mVec) (PowerSeries.multiIndexOrder mVec)
    let Pℝ := fun j ↦ toRealTrigPoly (trigPPoly c n mVec j) (PowerSeries.hermiteNumDeg n mVec j)
    IsTrigHermitePadeApprox c n mVec (trigPPoly c n mVec) (trigQPoly c n mVec) ∧
      (∀ x : ℝ, evalTrig (trigQPoly c n mVec) x = (Qℝ.eval x : ℂ)) ∧
      (∀ (j : Fin k) (x : ℝ), evalTrig (trigPPoly c n mVec j) x = ((Pℝ j).eval x : ℂ)) ∧
      ∀ (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]), IsTrigHermitePadeApprox c n mVec P Q →
        ∃ μ : ℂ, μ ≠ 0 ∧ Q = LaurentPolynomial.C μ * trigQPoly c n mVec ∧
          ∀ j : Fin k, P j = LaurentPolynomial.C μ * trigPPoly c n mVec j := by
  intro c Qℝ Pℝ
  have hc : ∀ j : Fin k, IsHermitianCoeff (c j) := fun j ↦ (f j).isHermitianCoeff_fourierCoeff
  exact ⟨(isTrigHermitePadeApprox_trigPPoly_trigQPoly_of_isWeaklyNormal hwn).2,
    fun x ↦ (eval_toRealTrigPoly (trigQPoly c n mVec) (trigDegLE_trigQPoly c n mVec)
      (isHermitianCoeff_trigQPoly hc n mVec) x).symm,
    fun j x ↦ (eval_toRealTrigPoly (trigPPoly c n mVec j) (trigDegLE_trigPPoly c n mVec j)
      (isHermitianCoeff_trigPPoly hc n mVec j) x).symm,
    fun P Q hPQ ↦ trigHermitePade_eq_smul_trigPPoly_trigQPoly_of_isWeaklyNormal hwn hPQ⟩

/-- Corollary 3 (`mVec ≠ 0` form): Problem `A^t` has a unique solution for every `(n, mVec)` with
`mVec ≠ 0` iff `c` is weakly perfect. -/
theorem forall_hasUniqueTrigHermitePade_ne_zero_iff_isWeaklyPerfect {k : ℕ} (c : Fin k → ℤ → ℂ) :
    (∀ (n : ℕ) (mVec : Fin k → ℕ), mVec ≠ 0 → HasUniqueTrigHermitePade c n mVec) ↔
      IsWeaklyPerfect c := by
  simp only [isWeaklyPerfect_iff]
  exact ⟨fun h n mVec hm0 ↦ (hasUniqueTrigHermitePade_iff_isWeaklyNormal c n hm0).mp (h n mVec hm0),
    fun h n mVec hm0 ↦ (hasUniqueTrigHermitePade_iff_isWeaklyNormal c n hm0).mpr (h n mVec hm0)⟩

/-- Corollary 3 (unrestricted form via `\label{re3}`): Problem `A^t` has a unique solution for
every `(n, mVec)` iff `c` is weakly perfect. -/
theorem forall_hasUniqueTrigHermitePade_iff_isWeaklyPerfect {k : ℕ} (c : Fin k → ℤ → ℂ) :
    (∀ (n : ℕ) (mVec : Fin k → ℕ), HasUniqueTrigHermitePade c n mVec) ↔ IsWeaklyPerfect c := by
  rw [← forall_hasUniqueTrigHermitePade_ne_zero_iff_isWeaklyPerfect]
  refine ⟨fun h n mVec _ ↦ h n mVec, fun h n mVec ↦ ?_⟩
  by_cases hm0 : mVec = 0
  · subst hm0; exact hasUniqueTrigHermitePade_zero c n
  · exact h n mVec hm0

end MainTheorems

section Witness

/-- Concrete weakly normal witness: for `k = 1`, `n = 0`, `mVec = ![1]`, and `1/2 + cos x`,
`Δ^1(0, (1)) = -1/4 ≠ 0`, so `(0, ![1])` is weakly normal and Problem `A^t` is unique. -/
theorem hasUniqueTrigHermitePade_witness_cos :
    let f : TrigSeries := ⟨1, fun l ↦ if l = 1 then 1 else 0, fun _ ↦ 0⟩
    let c : Fin 1 → ℤ → ℂ := fun _ ↦ f.fourierCoeff
    trigDeltaDet c 0 ![1] = -(1 / 4 : ℂ) ∧
      IsWeaklyNormal c 0 ![1] ∧ HasUniqueTrigHermitePade c 0 ![1] := by
  intro f c
  have h0 : c 0 0 = (1 / 2 : ℂ) := by simp [c, f]
  have h2 : c 0 2 = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      show c 0 ((2 : ℕ) : ℤ) = f.fourierCoeff (2 : ℕ) by rfl,
      f.fourierCoeff_ofNat_pos (by decide)]; simp [f]
  have hm2 : c 0 (-2) = 0 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl,
      show c 0 (-((2 : ℕ) : ℤ)) = f.fourierCoeff (-((2 : ℕ) : ℤ)) by rfl,
      f.fourierCoeff_neg_ofNat_pos (by decide)]; simp [f]
  have hm : PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by
    simp [PowerSeries.multiIndexOrder_def]
  have hn0 : PowerSeries.hermiteNumDeg 0 (![1] : Fin 1 → ℕ) 0 = 0 := by
    simp [PowerSeries.hermiteNumDeg_def, hm]
  let e2 : Fin 2 ≃ Fin (2 * PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ)) :=
    finCongr (by rw [hm])
  have hdel : trigDeltaDet c 0 ![1] = -(1 / 4 : ℂ) := by
    rw [trigDeltaDet_def, ← Matrix.det_reindex_self e2.symm, Matrix.det_fin_two]
    have hrow : ∀ i : Fin (2 * PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ)),
        (trigRowEquiv (![1] : Fin 1 → ℕ) i).2.1 = 0 ∧
        ((trigRowEquiv (![1] : Fin 1 → ℕ) i).2.2.1 = 0) := fun i ↦ by
      set r := trigRowEquiv (![1] : Fin 1 → ℕ) i
      have hj : r.2.1 = 0 := Fin.eq_zero r.2.1
      have hr : r.2.2.1 < 1 := by simpa [hj] using r.2.2.2
      exact ⟨hj, by omega⟩
    have hsh0 : trigRowShift 0 (![1] : Fin 1 → ℕ)
        (trigRowEquiv (![1] : Fin 1 → ℕ) (e2 0)) = 1 := by
      have hr := hrow (e2 0)
      have hb : (trigRowEquiv (![1] : Fin 1 → ℕ) (e2 0)).1 = true :=
        trigRowEquiv_fst_lt _ (by simp [e2, hm])
      simp [trigRowShift_def, hb, hr.1, hr.2, hn0]
    have hsh1 : trigRowShift 0 (![1] : Fin 1 → ℕ)
        (trigRowEquiv (![1] : Fin 1 → ℕ) (e2 1)) = -1 := by
      have hr := hrow (e2 1)
      have hb : (trigRowEquiv (![1] : Fin 1 → ℕ) (e2 1)).1 = false :=
        trigRowEquiv_fst_ge _ (by simp [e2, hm])
      simp [trigRowShift_def, hb, hr.1, hr.2, hn0]
    have hce0 : trigColExp (PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ))
        ((trigMiddleIdx (PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ))).succAbove (e2 0)) =
        -1 := by
      simp only [trigColExp_def, trigMiddleIdx_def, Fin.succAbove, e2, finCongr_apply]
      split_ifs with h
      · simp [hm]
      · exfalso; simp [Fin.lt_def, hm] at h
    have hce1 : trigColExp (PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ))
        ((trigMiddleIdx (PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ))).succAbove (e2 1)) =
        1 := by
      simp only [trigColExp_def, trigMiddleIdx_def, Fin.succAbove, e2, finCongr_apply]
      split_ifs with h
      · exfalso; simp [Fin.lt_def, hm] at h
      · simp [hm]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      trigDeltaMatrix_apply, trigHMatrix_apply, (hrow (e2 0)).1, (hrow (e2 1)).1,
      hsh0, hsh1, hce0, hce1]
    norm_num [h0, h2, hm2]
  have hm0 : (![1] : Fin 1 → ℕ) ≠ 0 := fun h0' ↦ by simpa using congrFun h0' 0
  have hwn := isWeaklyNormal_of_trigDeltaDet_ne_zero hm0 (by rw [hdel]; norm_num)
  exact ⟨hdel, hwn, (hasUniqueTrigHermitePade_iff_isWeaklyNormal c 0 hm0).mpr hwn⟩

/-- Section 2.2 prose (`L650–651`): for Example 2 (`n = 2, mVec = ![1]`), `(2, ![1])` is not
weakly normal and the determinantal formula `\label{eq3.6}` yields `trigQPoly = 0` identically. -/
theorem trigQPoly_example2_eq_zero :
    ¬ IsWeaklyNormal example2Coeff 2 ![1] ∧
      trigQPoly example2Coeff 2 ![1] = 0 := by
  refine ⟨fun hwn ↦ not_hasUniqueTrigHermitePade_example2
    ((hasUniqueTrigHermitePade_iff_isWeaklyNormal example2Coeff 2
      (fun h0 ↦ by simpa using congrFun h0 0)).mpr hwn), ?_⟩
  have hm : PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by
    simp [PowerSeries.multiIndexOrder_def]
  have hn0 : PowerSeries.hermiteNumDeg 2 (![1] : Fin 1 → ℕ) 0 = 2 := by
    simp [PowerSeries.hermiteNumDeg_def, hm]
  have hev : ∀ p : ℤ, example2Coeff 0 (-p) = example2Coeff 0 p := fun p ↦ by
    rw [example2Coeff_def]; dsimp only; rw [TrigSeries.fourierCoeff_neg, Complex.conj_eq_iff_im]
    rw [TrigSeries.fourierCoeff_def, example2TrigSeries_def]; split_ifs <;> simp
  have hc24 : example2Coeff 0 2 = 1 ∧ example2Coeff 0 3 = 2 ∧ example2Coeff 0 4 = 1 := by
    rw [example2Coeff_def]; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
        TrigSeries.fourierCoeff_ofNat_pos _ (by decide), example2TrigSeries_def]; norm_num
    · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
        TrigSeries.fourierCoeff_ofNat_pos _ (by decide), example2TrigSeries_def]; norm_num
    · rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
        TrigSeries.fourierCoeff_ofNat_pos _ (by decide), example2TrigSeries_def]; norm_num
  have hrow_eq : ∀ col : Fin (2 * PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ) + 1),
      trigHMatrix example2Coeff 2 ![1] ⟨0, by rw [hm]; omega⟩ col =
        trigHMatrix example2Coeff 2 ![1] ⟨1, by rw [hm]; omega⟩ col := fun col ↦ by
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
    have hnd0 : PowerSeries.hermiteNumDeg 2 (![1] : Fin 1 → ℕ) r0.2.1 = 2 := by
      simpa [hr0_j] using hn0
    have hnd1 : PowerSeries.hermiteNumDeg 2 (![1] : Fin 1 → ℕ) r1.2.1 = 2 := by
      simpa [hr1_j] using hn0
    simp only [trigHMatrix_apply]
    change example2Coeff r0.2.1 (trigRowShift 2 ![1] r0 - trigColExp _ col) =
      example2Coeff r1.2.1 (trigRowShift 2 ![1] r1 - trigColExp _ col)
    rw [Fin.eq_zero r0.2.1, Fin.eq_zero r1.2.1, trigRowShift_def, trigRowShift_def, hr0_b, hr1_b,
      hnd0, hnd1, hr0_r, hr1_r]
    simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_zero, add_zero, Nat.cast_ofNat]
    rcases (by omega : col.1 = 0 ∨ col.1 = 1 ∨ col.1 = 2) with h | h | h
    · have hce : trigColExp (PowerSeries.multiIndexOrder ![1]) col = -1 := by
        simp [trigColExp_def, hm, h]
      rw [hce]; norm_num; rw [hev 2]; norm_num [hc24.1, hc24.2.2]
    · have hce : trigColExp (PowerSeries.multiIndexOrder ![1]) col = 0 := by
        simp [trigColExp_def, hm, h]
      rw [hce]; norm_num; rw [hev 3]
    · have hce : trigColExp (PowerSeries.multiIndexOrder ![1]) col = 1 := by
        simp [trigColExp_def, hm, h]
      rw [hce]; norm_num; rw [hev 4]; norm_num [hc24.1, hc24.2.2]
  rw [trigQPoly_eq_laurentOfKerVec, laurentOfKerVec_def]
  refine Finset.sum_eq_zero fun col _ ↦ ?_
  have hcof0 : trigCofactor example2Coeff 2 ![1] col = 0 := by
    rw [trigCofactor_def]
    have hdet0 : Matrix.det (fun (i₀ : Fin (2 * PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ)))
        (c₀ : Fin (2 * PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ))) ↦
        trigHMatrix example2Coeff 2 ![1] i₀ (col.succAbove c₀)) = 0 :=
      Matrix.det_zero_of_row_eq (i := ⟨0, by rw [hm]; omega⟩) (j := ⟨1, by rw [hm]; omega⟩)
        (by simp [Fin.ext_iff]) (funext fun c₀ ↦ hrow_eq (col.succAbove c₀))
    rw [hdet0, mul_zero]
  rw [hcof0, map_zero, zero_mul]

end Witness

end Papers.arxiv_2507_15672
