module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Robert Weismantel, "A
   Threshold Number for the Shortest Vector Problem in the Infinity Norm", arXiv:2508.02249
   (v4), https://arxiv.org/abs/2508.02249v4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02249.AlgorithmPivot
public import Papers.arxiv_2508_02249.Defs
public import Papers.arxiv_2508_02249.SubdeterminantsAndGroup
public import Papers.arxiv_2508_02249.ThresholdTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time $\ell_\infty$ Shortest Vector Algorithm for High-Dimensional Lattices

Formalization of Section 5 of Kuhlmann and Weismantel
(`arXiv:2508.02249v4`, lines 124–128 and 607–764): Algorithm `\label{algorithm_main}` and Theorem
`\label{thm_svp_algorithm}`. Given full-column-rank $A \in \mathbb{Z}^{m \times n}$, $\Delta \ge 1$,
and $n \ge \Delta$, the algorithm maintains a basis $I \subseteq [m]$ ($|I| = n$) and a row-signed
copy $W$ of $A$, either returning $A_I$ with $|\det A_I| > \Delta$, pivoting on $|C_{k,p}| > 1$ to
increase $|\det A_I|$, returning a Camion-basis short vector $z \in \mathbb{Z}^n \setminus \{0\}$
with $\|A z\|_\infty = 1$, or executing a Fukuda–Musitelli pivot on $C_{k,j} \in \{1, -1\}$ (with
row negation when $\mathrm{rowsum}(C_{k,\cdot}) = 1$) to strictly increase the tableau sum at
constant $|\det A_I|$.

All declarations live in `namespace Papers.arxiv_2508_02249` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_02249.svpAlgorithm`: Algorithm `\label{algorithm_main}`.
- `Papers.arxiv_2508_02249.thm_svp_algorithm`: Theorem `\label{thm_svp_algorithm}`.
- `Papers.arxiv_2508_02249.exists_short_vector_or_large_det`: existential corollary.
- `Papers.arxiv_2508_02249.svpAlgorithm_shortVector_of_isDeltaModular`: $\Delta$-modular case.
- `Papers.arxiv_2508_02249.nondegenerate_algorithm_witness`: concrete non-degenerate $3 \times 2$
  joint-hypothesis witness for $\Delta = 2$.
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Row-signing invariants and signed determinant helpers -/

private def IsRowSigned {m n : ℕ} (A W : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ s : Fin m → ℤ, (∀ i : Fin m, s i = 1 ∨ s i = -1) ∧ W = Matrix.of fun i c ↦ s i * A i c

private lemma isRowSigned_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : IsRowSigned A A :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by ext i c; simp⟩

private lemma isRowSigned_trans {m n : ℕ} {A W₁ W₂ : Matrix (Fin m) (Fin n) ℤ}
    (h1 : IsRowSigned A W₁) (h2 : IsRowSigned W₁ W₂) : IsRowSigned A W₂ := by
  obtain ⟨s1, hs1, rfl⟩ := h1; obtain ⟨s2, hs2, rfl⟩ := h2
  refine ⟨fun i ↦ s2 i * s1 i, fun i ↦ ?_, by ext i c; simp [mul_assoc]⟩
  rcases hs2 i with h2i | h2i <;> rcases hs1 i with h1i | h1i <;> simp [h1i, h2i]

private lemma isRowSigned_negRow {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (r : Fin m) :
    IsRowSigned W (negRow W r) :=
  ⟨fun i ↦ if i = r then -1 else 1, fun i ↦ by by_cases h : i = r <;> simp [h],
    by ext i c; by_cases h : i = r <;> simp [h]⟩

private lemma det_natAbs_signRows_eq {m n : ℕ} {A W : Matrix (Fin m) (Fin n) ℤ}
    (hW : IsRowSigned A W) (rB : Fin n → Fin m) :
    (W.submatrix rB id).det.natAbs = (A.submatrix rB id).det.natAbs := by
  obtain ⟨s, hs, rfl⟩ := hW
  have hmul : (Matrix.of fun i c ↦ s i * A i c).submatrix rB id =
      Matrix.diagonal (fun t ↦ s (rB t)) * A.submatrix rB id := by
    ext t c; simp [Matrix.diagonal_mul]
  have hprod : (∏ t : Fin n, s (rB t)).natAbs = 1 :=
    Finset.prod_induction _ (fun x : ℤ ↦ x.natAbs = 1)
      (fun _ _ ha hb ↦ by rw [Int.natAbs_mul, ha, hb]) rfl fun t _ ↦ by
        rcases hs (rB t) with h | h <;> simp [h]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul, hprod, one_mul]

private def ValidSvpState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (W : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (A.submatrix (basisRowEmb I hI) id).det ≠ 0 ∧ IsRowSigned A W

private lemma ValidSvpState.w_det_ne_zero {m n : ℕ} {A W : Matrix (Fin m) (Fin n) ℤ}
    {I : Finset (Fin m)} {hI : I.card = n} (h : ValidSvpState A I hI W) :
    (W.submatrix (basisRowEmb I hI) id).det ≠ 0 := by
  rw [← Int.natAbs_ne_zero, det_natAbs_signRows_eq h.2]; exact Int.natAbs_ne_zero.mpr h.1

private lemma ValidSvpState.flip {m n : ℕ} {A W : Matrix (Fin m) (Fin n) ℤ}
    {I : Finset (Fin m)} {hI : I.card = n} (h : ValidSvpState A I hI W) :
    ValidSvpState A I hI (flipNegCols W I hI) := by
  obtain ⟨s, hs, _, hW⟩ := flipNegCols_row_sign W I hI
  exact ⟨h.1, isRowSigned_trans h.2 ⟨s, hs, hW⟩⟩

/-! ### Tableau sum bounds and row-negation identity -/

private lemma tableauTotalSum_eq_sum_colSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) :
    tableauTotalSum W I hI = ∑ u ∈ I, tableauColSum W I hI u := by
  simp only [tableauTotalSum_def, tableauColSum_def]; exact Finset.sum_comm

private lemma tableauTotalSum_negRow_of_mem {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    {I : Finset (Fin m)} (hI : I.card = n) {k : Fin m} (hk : k ∈ I) :
    tableauTotalSum (negRow W k) I hI = tableauTotalSum W I hI - 2 * tableauColSum W I hI k := by
  have hcol_k : tableauColSum (negRow W k) I hI k = -tableauColSum W I hI k := by
    simp only [tableauColSum_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [rowCoeff_negRow_of_mem W hI hk (Finset.mem_sdiff.mp hi).2 k,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hcol_ne : ∀ u ∈ I.erase k, tableauColSum (negRow W k) I hI u = tableauColSum W I hI u := by
    intro u hu; simp only [tableauColSum_def]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [rowCoeff_negRow_of_mem W hI hk (Finset.mem_sdiff.mp hi).2 u,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hu).1]
  rw [tableauTotalSum_eq_sum_colSum (negRow W k) I hI, tableauTotalSum_eq_sum_colSum W I hI,
    ← Finset.add_sum_erase I _ hk, ← Finset.add_sum_erase I _ hk, hcol_k,
    Finset.sum_congr rfl hcol_ne]; ring

private lemma tableauTotalSum_nonneg_of_flipNegCols {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) :
    0 ≤ tableauTotalSum (flipNegCols W I hI) I hI := by
  rw [tableauTotalSum_eq_sum_colSum]
  exact Finset.sum_nonneg fun u hu ↦ flipNegCols_colSum_nonneg W I hI u hu

private lemma tableauTotalSum_le_of_abs_le_one {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n)
    (hle : ∀ i ∉ I, ∀ u ∈ I, |rowCoeff W I hI i u| ≤ 1) :
    tableauTotalSum W I hI ≤ (((m - n) * n : ℕ) : ℚ) := by
  rw [tableauTotalSum_def]
  calc ∑ i ∈ Finset.univ \ I, ∑ u ∈ I, rowCoeff W I hI i u
      ≤ ∑ _i ∈ Finset.univ \ I, ∑ _u ∈ I, (1 : ℚ) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun u hu ↦
          (abs_le.mp (hle i (Finset.mem_sdiff.mp hi).2 u hu)).2
    _ = (((m - n) * n : ℕ) : ℚ) := by simp [Finset.sum_const, nonbasisCard I hI, hI]

private lemma scaledTotalSum_cast {m n : ℕ} {A W : Matrix (Fin m) (Fin n) ℤ}
    {I : Finset (Fin m)} {hI : I.card = n} (hValid : ValidSvpState A I hI W) :
    let D := (A.submatrix (basisRowEmb I hI) id).det.natAbs
    ((((D : ℚ) * tableauTotalSum (flipNegCols W I hI) I hI).num.toNat : ℕ) : ℚ) =
      (D : ℚ) * tableauTotalSum (flipNegCols W I hI) I hI := by
  intro D
  obtain ⟨z, hz⟩ := det_mul_tableauTotalSum_mem_int _ hI hValid.flip.w_det_ne_zero
  rw [det_natAbs_signRows_eq hValid.flip.2] at hz
  have hz_nonneg : 0 ≤ z := by
    have hq : (0 : ℚ) ≤ (z : ℚ) :=
      hz ▸ mul_nonneg (Nat.cast_nonneg D) (tableauTotalSum_nonneg_of_flipNegCols W I hI)
    exact_mod_cast hq
  rw [hz, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hz_nonneg]

/-! ### Camion-basis short-vector extraction for Steps 13–19 -/

private lemma cast_det_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
  rw [show B.map (Int.cast : ℤ → ℚ) = B.map (Int.castRingHom ℚ) from by ext r c; rfl]
  exact ((Int.castRingHom ℚ).map_det B).symm

private lemma signRows_inv_eq {m n : ℕ} {A W₁ : Matrix (Fin m) (Fin n) ℤ}
    {rB : Fin n → Fin m} (hB_ne : (A.submatrix rB id).det ≠ 0)
    {s : Fin m → ℤ} (hs : ∀ i : Fin m, s i = 1 ∨ s i = -1)
    (hW₁ : W₁ = Matrix.of fun i c ↦ s i * A i c) :
    ((W₁.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹ =
      ((A.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹ *
        Matrix.diagonal (fun t : Fin n ↦ (s (rB t) : ℚ)) := by
  let Bq : Matrix (Fin n) (Fin n) ℚ := (A.submatrix rB id).map Int.cast
  let W₁Bq : Matrix (Fin n) (Fin n) ℚ := (W₁.submatrix rB id).map Int.cast
  let Dσq : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun t : Fin n ↦ (s (rB t) : ℚ))
  have hW₁Bq_eq : W₁Bq = Dσq * Bq := by ext t c; simp [W₁Bq, Bq, Dσq, hW₁, Matrix.diagonal_mul]
  have hDσ_sq : Dσq * Dσq = 1 := by
    ext t c; by_cases htc : t = c
    · subst htc; rcases hs (rB t) with h | h <;> simp [Dσq, h]
    · simp [Dσq, htc]
  have hBq_unit : IsUnit Bq.det := isUnit_iff_ne_zero.mpr (by
    rw [cast_det_eq]; exact Int.cast_ne_zero.mpr hB_ne)
  have hW₁Bq_unit : IsUnit W₁Bq.det := isUnit_iff_ne_zero.mpr (by
    rw [cast_det_eq]; exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by
      rw [det_natAbs_signRows_eq ⟨s, hs, hW₁⟩]; exact Int.natAbs_ne_zero.mpr hB_ne)))
  have hright : W₁Bq * (Bq⁻¹ * Dσq) = 1 := by
    calc W₁Bq * (Bq⁻¹ * Dσq) = Dσq * ((Bq * Bq⁻¹) * Dσq) := by
          rw [hW₁Bq_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Bq hBq_unit, Matrix.one_mul, hDσ_sq]
  calc W₁Bq⁻¹ = (W₁Bq⁻¹ * W₁Bq) * (Bq⁻¹ * Dσq) := by rw [Matrix.mul_assoc, hright, Matrix.mul_one]
    _ = Bq⁻¹ * Dσq := by rw [Matrix.nonsing_inv_mul W₁Bq hW₁Bq_unit, Matrix.one_mul]

private lemma camion_tableau_bounds {m n : ℕ} {A W : Matrix (Fin m) (Fin n) ℤ}
    {I : Finset (Fin m)} {hI : I.card = n} (hValid : ValidSvpState A I hI W)
    (hEntry : ¬ ∃ k ∉ I, ∃ p ∈ I, 1 < |rowCoeff W I hI k p|)
    (hNoCross : ¬ ∃ k ∉ I, ∃ p ∈ I, ∃ q ∈ I,
      rowCoeff (flipNegCols W I hI) I hI k p = 1 ∧
        rowCoeff (flipNegCols W I hI) I hI k q = -1) :
    let W₁ := flipNegCols W I hI; let rB := basisRowEmb I hI
    let Aq : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
    let Bq : Matrix (Fin n) (Fin n) ℚ := (A.submatrix rB id).map Int.cast
    let W₁Bq : Matrix (Fin n) (Fin n) ℚ := (W₁.submatrix rB id).map Int.cast
    let C : Matrix (Fin m) (Fin n) ℚ := Aq * W₁Bq⁻¹
    (∀ (i : Fin m) (t : Fin n), |C i t| ≤ 1) ∧
    (∀ (i : Fin m) (t : Fin n), -(1 : ℚ) ≤ (Aq * Bq⁻¹) i t ∧ (Aq * Bq⁻¹) i t ≤ 1) ∧
    (∀ k : Fin m, ¬ ((∃ p : Fin n, C k p = 1) ∧ (∃ q : Fin n, C k q = -1))) := by
  intro W₁ rB Aq Bq W₁Bq C
  obtain ⟨s, hs, hW₁⟩ := hValid.flip.2
  have hinv : W₁Bq⁻¹ = Bq⁻¹ * Matrix.diagonal (fun t : Fin n ↦ (s (rB t) : ℚ)) :=
    signRows_inv_eq hValid.1 hs hW₁
  have hC_eq : ∀ (i : Fin m) (t : Fin n),
      C i t = (s i : ℚ) * rowCoeff W₁ I hI i (rB t) := fun i t ↦ by
    have hrow : rowCoeff W₁ I hI i (rB t) = (s i : ℚ) * C i t := by
      rw [rowCoeff_basisRowEmb]
      simp only [C, Aq, W₁Bq, rB, Matrix.mul_apply, Matrix.map_apply]
      rw [show W₁ = Matrix.of fun i c ↦ s i * A i c from hW₁]
      simp only [Matrix.of_apply, Int.cast_mul, Finset.mul_sum, mul_assoc]
    rw [hrow, ← mul_assoc]; rcases hs i with h | h <;> simp [h]
  have habs_s : ∀ i : Fin m, |(s i : ℚ)| = 1 := fun i ↦ by rcases hs i with h | h <;> simp [h]
  have hC_abs : ∀ (i : Fin m) (t : Fin n), |C i t| ≤ 1 := fun i t ↦ by
    rw [hC_eq, abs_mul, habs_s, one_mul]
    by_cases hi : i ∈ I
    · rw [rowCoeff_mem_left W₁ hI hValid.flip.w_det_ne_zero hi (basisRowEmb_mem I hI t)]
      split_ifs <;> norm_num
    · rw [flipNegCols_rowCoeff_abs W I hI i hi (rB t) (basisRowEmb_mem I hI t)]
      by_contra hgt; exact hEntry ⟨i, hi, rB t, basisRowEmb_mem I hI t, lt_of_not_ge hgt⟩
  have hAB_abs : ∀ (i : Fin m) (t : Fin n), -(1 : ℚ) ≤ (Aq * Bq⁻¹) i t ∧ (Aq * Bq⁻¹) i t ≤ 1 := by
    intro i t
    have hD_sq : Matrix.diagonal (fun u : Fin n ↦ (s (rB u) : ℚ)) *
        Matrix.diagonal (fun u : Fin n ↦ (s (rB u) : ℚ)) = 1 := by
      ext u v; by_cases huv : u = v
      · subst huv; rcases hs (rB u) with h | h <;> simp [h]
      · simp [huv]
    have hAB_eq : (Aq * Bq⁻¹) i t = C i t * (s (rB t) : ℚ) := by
      rw [← show C * Matrix.diagonal (fun u : Fin n ↦ (s (rB u) : ℚ)) = Aq * Bq⁻¹ by
        simp only [C, hinv, Matrix.mul_assoc, hD_sq, Matrix.mul_one], Matrix.mul_diagonal]
    exact abs_le.mp (by rw [hAB_eq, abs_mul, habs_s, mul_one]; exact hC_abs i t)
  have hC_noCross : ∀ k : Fin m, ¬ ((∃ p : Fin n, C k p = 1) ∧ (∃ q : Fin n, C k q = -1)) := by
    rintro k ⟨⟨p, hp⟩, ⟨q, hq⟩⟩; rw [hC_eq] at hp hq
    by_cases hk : k ∈ I
    · rw [rowCoeff_mem_left W₁ hI hValid.flip.w_det_ne_zero hk (basisRowEmb_mem I hI p)] at hp
      rw [rowCoeff_mem_left W₁ hI hValid.flip.w_det_ne_zero hk (basisRowEmb_mem I hI q)] at hq
      rcases hs k with hsk | hsk
      · simp only [hsk, Int.cast_one, one_mul] at hq; split_ifs at hq <;> norm_num at hq
      · simp only [hsk, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hp
        split_ifs at hp <;> norm_num at hp
    · rcases hs k with hsk | hsk
      · simp only [hsk, Int.cast_one, one_mul] at hp hq
        exact hNoCross ⟨k, hk, rB p, basisRowEmb_mem I hI p, rB q, basisRowEmb_mem I hI q, hp, hq⟩
      · simp only [hsk, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hp hq
        exact hNoCross ⟨k, hk, rB q, basisRowEmb_mem I hI q, rB p, basisRowEmb_mem I hI p,
          by linarith, by linarith⟩
  exact ⟨hC_abs, hAB_abs, hC_noCross⟩

private lemma shortVector_of_intCol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hA : HasFullColRank A) (hB : B.det ≠ 0)
    (hC_abs : ∀ (k : Fin m) (t : Fin n),
      |(A.map (Int.cast : ℤ → ℚ) * (B.map (Int.cast : ℤ → ℚ))⁻¹) k t| ≤ 1)
    {j : Fin n} (hj : isIntVec ((B.map (Int.cast : ℤ → ℚ))⁻¹.col j)) :
    let z := toIntVec ((B.map (Int.cast : ℤ → ℚ))⁻¹.col j)
    z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 := by
  intro z; let Bq : Matrix (Fin n) (Fin n) ℚ := B.map Int.cast
  have hu : (Pi.single j (1 : ℤ) : Fin n → ℤ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 j; simp at this
  have hz_eq : Bq⁻¹ *ᵥ (fun t ↦ (((Pi.single j (1 : ℤ) : Fin n → ℤ) t : ℤ) : ℚ)) =
      fun t ↦ (z t : ℚ) := by rw [inv_mulVec_single_one Bq⁻¹ j]; exact (intCast_toIntVec hj).symm
  have hz_ne : z ≠ 0 := inv_mulVec_int_ne_zero hB hu hz_eq
  refine ⟨hz_ne, intVecInfNorm_eq_one_of_ne_zero (hA.mulVec_ne_zero hz_ne)
    (intVecInfNorm_le_one_iff.mpr fun k ↦ ?_)⟩
  have hmul := congrFun (mulVec_eq_mul_inv_mulVec A hz_eq) k
  rw [inv_mulVec_single_one] at hmul
  have habs : |((A *ᵥ z) k : ℚ)| ≤ 1 := by rw [hmul]; exact hC_abs k j
  exact ⟨by exact_mod_cast (abs_le.mp habs).1, by exact_mod_cast (abs_le.mp habs).2⟩

private lemma shortVector_of_intPair {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hA : HasFullColRank A) (hB : B.det ≠ 0)
    (hC_abs : ∀ (k : Fin m) (t : Fin n),
      |(A.map (Int.cast : ℤ → ℚ) * (B.map (Int.cast : ℤ → ℚ))⁻¹) k t| ≤ 1)
    (hC_noCross : ∀ k : Fin m, ¬ (
      (∃ p : Fin n, (A.map (Int.cast : ℤ → ℚ) * (B.map (Int.cast : ℤ → ℚ))⁻¹) k p = 1) ∧
      (∃ q : Fin n, (A.map (Int.cast : ℤ → ℚ) * (B.map (Int.cast : ℤ → ℚ))⁻¹) k q = -1)))
    {i j : Fin n} (hij : i ≠ j)
    (hp : isIntVec ((B.map (Int.cast : ℤ → ℚ))⁻¹.col i - (B.map (Int.cast : ℤ → ℚ))⁻¹.col j)) :
    let z := toIntVec ((B.map (Int.cast : ℤ → ℚ))⁻¹.col i - (B.map (Int.cast : ℤ → ℚ))⁻¹.col j)
    z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 := by
  intro z; let Bq : Matrix (Fin n) (Fin n) ℚ := B.map Int.cast
  let C : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast * Bq⁻¹
  let u : Fin n → ℤ := Pi.single i 1 - Pi.single j 1
  have hu : u ≠ 0 := fun h0 ↦ by have := congrFun h0 i; simp [u, hij] at this
  have hu_cast : (fun t : Fin n ↦ (u t : ℚ)) =
      (fun t ↦ (((Pi.single i (1 : ℤ) : Fin n → ℤ) t : ℤ) : ℚ)) -
      (fun t ↦ (((Pi.single j (1 : ℤ) : Fin n → ℤ) t : ℤ) : ℚ)) := by ext t; simp [u]
  have hz_eq : Bq⁻¹ *ᵥ (fun t ↦ (u t : ℚ)) = fun t ↦ (z t : ℚ) := by
    rw [hu_cast, Matrix.mulVec_sub, inv_mulVec_single_one, inv_mulVec_single_one]
    exact (intCast_toIntVec hp).symm
  have hz_ne : z ≠ 0 := inv_mulVec_int_ne_zero hB hu hz_eq
  refine ⟨hz_ne, intVecInfNorm_eq_one_of_ne_zero (hA.mulVec_ne_zero hz_ne)
    (intVecInfNorm_le_one_iff.mpr fun k ↦ ?_)⟩
  have hmul := congrFun (mulVec_eq_mul_inv_mulVec A hz_eq) k
  rw [hu_cast, Matrix.mulVec_sub, inv_mulVec_single_one, inv_mulVec_single_one] at hmul
  change ((A *ᵥ z) k : ℚ) = C k i - C k j at hmul
  have hci := abs_le.mp (hC_abs k i); have hcj := abs_le.mp (hC_abs k j)
  have h2 : -(2 : ℤ) ≤ (A *ᵥ z) k ∧ (A *ᵥ z) k ≤ 2 :=
    ⟨by exact_mod_cast (show -(2 : ℚ) ≤ ((A *ᵥ z) k : ℚ) by linarith),
     by exact_mod_cast (show ((A *ᵥ z) k : ℚ) ≤ 2 by linarith)⟩
  have hne2 : (A *ᵥ z) k ≠ 2 := fun heq ↦ by
    rw [heq, Int.cast_ofNat] at hmul; exact hC_noCross k ⟨⟨i, by linarith⟩, ⟨j, by linarith⟩⟩
  have hne_neg2 : (A *ᵥ z) k ≠ -2 := fun heq ↦ by
    rw [heq, Int.cast_neg, Int.cast_ofNat] at hmul
    exact hC_noCross k ⟨⟨j, by linarith⟩, ⟨i, by linarith⟩⟩
  omega

/-! ### Single-step transition, potential function, and termination proof -/

private inductive SvpStepOutcome (m n : ℕ) where
  | done (output : SvpAlgorithmOutput m n) : SvpStepOutcome m n
  | next (I' : Finset (Fin m)) (hI' : I'.card = n) (W' : Matrix (Fin m) (Fin n) ℤ) :
      SvpStepOutcome m n

private structure SvpStepResult (m n : ℕ) where
  outcome : SvpStepOutcome m n
  ops : ℕ

private noncomputable def svpStep {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (W : Matrix (Fin m) (Fin n) ℤ) :
    SvpStepResult m n := by
  classical
  if hLarge : Δ < (A.submatrix (basisRowEmb I hI) id).det.natAbs then
    exact ⟨.done (.largeSubmatrix (basisRowEmb I hI)), 1 + (m - n) * n⟩
  else if hEntry : ∃ k ∉ I, ∃ p ∈ I, 1 < |rowCoeff W I hI k p| then
    let k := hEntry.choose; let hk : k ∉ I := hEntry.choose_spec.1
    let p := hEntry.choose_spec.2.choose; let hp : p ∈ I := hEntry.choose_spec.2.choose_spec.1
    exact ⟨.next (insert k (I.erase p)) (swapBasisCard hI hp hk) W, 1 + (m - n) * n⟩
  else
    let W₁ := flipNegCols W I hI
    let B₁inv : Matrix (Fin n) (Fin n) ℚ :=
      ((W₁.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ))⁻¹
    if hNoCross : ¬ ∃ k ∉ I, ∃ p ∈ I, ∃ q ∈ I,
        rowCoeff W₁ I hI k p = 1 ∧ rowCoeff W₁ I hI k q = -1 then
      if hCol : ∃ j : Fin n, isIntVec (B₁inv.col j) then
        exact ⟨.done (.shortVector (toIntVec (B₁inv.col hCol.choose))), m * n ^ 2⟩
      else if hPair : ∃ i j : Fin n, i ≠ j ∧ isIntVec (B₁inv.col i - B₁inv.col j) then
        exact ⟨.done (.shortVector (toIntVec
          (B₁inv.col hPair.choose - B₁inv.col hPair.choose_spec.choose))), m * n ^ 2⟩
      else exact ⟨.done (.largeSubmatrix (basisRowEmb I hI)), m * n ^ 2⟩
    else
      have hCross : ∃ k ∉ I, ∃ p ∈ I, ∃ q ∈ I,
          rowCoeff W₁ I hI k p = 1 ∧ rowCoeff W₁ I hI k q = -1 := not_not.mp hNoCross
      let k := hCross.choose; let hk : k ∉ I := hCross.choose_spec.1
      let p := hCross.choose_spec.2.choose; let hp : p ∈ I := hCross.choose_spec.2.choose_spec.1
      let q := hCross.choose_spec.2.choose_spec.2.choose
      let hq : q ∈ I := hCross.choose_spec.2.choose_spec.2.choose_spec.1
      let j := if tableauRowSum W₁ I hI k < 1 then p else q
      have hj : j ∈ I := by dsimp only [j]; split_ifs <;> assumption
      let W' := if tableauRowSum W₁ I hI k = 1 then negRow W₁ k else W₁
      exact ⟨.next (insert k (I.erase j)) (swapBasisCard hI hj hk) W', 1 + (m - n) * n⟩

private noncomputable def svpPotential {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (W : Matrix (Fin m) (Fin n) ℤ) : ℕ := by
  classical
  let D := (A.submatrix (basisRowEmb I hI) id).det.natAbs
  let maxS := Δ * (m - n) * n
  if _ : Δ < D then exact 0
  else if _ : ∃ k ∉ I, ∃ p ∈ I, 1 < |rowCoeff W I hI k p| then exact (Δ - D) * (maxS + 2) + 1
  else
    let k₁₁ := ((D : ℚ) * tableauTotalSum (flipNegCols W I hI) I hI).num.toNat
    exact (Δ - D) * (maxS + 2) + 2 + (maxS - k₁₁)

private lemma svpPotential_le_init {m n Δ : ℕ} (hΔ : 1 ≤ Δ)
    {A W : Matrix (Fin m) (Fin n) ℤ} {I : Finset (Fin m)} {hI : I.card = n}
    (hValid : ValidSvpState A I hI W) :
    svpPotential Δ A I hI W ≤ Δ * (Δ * (m - n) * n + 2) := by
  classical
  dsimp only [svpPotential]
  set D := (A.submatrix (basisRowEmb I hI) id).det.natAbs; set maxS := Δ * (m - n) * n
  have hD : 1 ≤ D := Int.natAbs_pos.mpr hValid.1
  have hbound : (Δ - D) * (maxS + 2) + (maxS + 2) ≤ Δ * (maxS + 2) := by
    have h2 : (Δ - D) * (maxS + 2) ≤ (Δ - 1) * (maxS + 2) := Nat.mul_le_mul_right _ (by omega)
    have h3 : (Δ - 1) * (maxS + 2) + (maxS + 2) = Δ * (maxS + 2) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hΔ]
    omega
  split_ifs <;> omega

private lemma svpPotential_lt_of_det_lt {m n Δ : ℕ} {A W W' : Matrix (Fin m) (Fin n) ℤ}
    {I I' : Finset (Fin m)} {hI : I.card = n} {hI' : I'.card = n}
    (hD_le : (A.submatrix (basisRowEmb I hI) id).det.natAbs ≤ Δ)
    (hEntry : ∃ k ∉ I, ∃ p ∈ I, 1 < |rowCoeff W I hI k p|)
    (hD_lt : (A.submatrix (basisRowEmb I hI) id).det.natAbs <
      (A.submatrix (basisRowEmb I' hI') id).det.natAbs) :
    svpPotential Δ A I' hI' W' < svpPotential Δ A I hI W := by
  classical
  dsimp only [svpPotential]
  set D := (A.submatrix (basisRowEmb I hI) id).det.natAbs
  set D' := (A.submatrix (basisRowEmb I' hI') id).det.natAbs; set maxS := Δ * (m - n) * n
  simp only [not_lt.mpr hD_le, hEntry, ↓reduceDIte]
  by_cases hL' : Δ < D'
  · simp only [hL', ↓reduceDIte]; omega
  · simp only [hL', ↓reduceDIte]
    have hmul : (Δ - D' + 1) * (maxS + 2) ≤ (Δ - D) * (maxS + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    by_cases hE' : ∃ k ∉ I', ∃ p ∈ I', 1 < |rowCoeff W' I' hI' k p| <;>
      simp only [hE', ↓reduceDIte] <;> omega

private lemma svpPotential_lt_of_totalSum_lt {m n Δ : ℕ} {A W W' : Matrix (Fin m) (Fin n) ℤ}
    {I I' : Finset (Fin m)} {hI : I.card = n} {hI' : I'.card = n}
    (hValid : ValidSvpState A I hI W) (hValid' : ValidSvpState A I' hI' W')
    (hD_le : (A.submatrix (basisRowEmb I hI) id).det.natAbs ≤ Δ)
    (hD_eq : (A.submatrix (basisRowEmb I' hI') id).det.natAbs =
      (A.submatrix (basisRowEmb I hI) id).det.natAbs)
    (hNoEntry : ¬ ∃ k ∉ I, ∃ p ∈ I, 1 < |rowCoeff W I hI k p|)
    (hSum_lt : tableauTotalSum (flipNegCols W I hI) I hI < tableauTotalSum W' I' hI') :
    svpPotential Δ A I' hI' W' < svpPotential Δ A I hI W := by
  classical
  dsimp only [svpPotential]
  set D := (A.submatrix (basisRowEmb I hI) id).det.natAbs
  set D' := (A.submatrix (basisRowEmb I' hI') id).det.natAbs; set maxS := Δ * (m - n) * n
  simp only [not_lt.mpr hD_le, not_lt.mpr (hD_eq ▸ hD_le), hNoEntry, ↓reduceDIte]
  by_cases hE' : ∃ k ∉ I', ∃ p ∈ I', 1 < |rowCoeff W' I' hI' k p|
  · simp only [hE', ↓reduceDIte, hD_eq]; omega
  · simp only [hE', ↓reduceDIte]
    set W'₁ := flipNegCols W' I' hI'
    set k₁₁ := ((D : ℚ) * tableauTotalSum (flipNegCols W I hI) I hI).num.toNat
    set k'₁₁ := ((D' : ℚ) * tableauTotalSum W'₁ I' hI').num.toNat
    have h1 : (k₁₁ : ℚ) = (D : ℚ) * tableauTotalSum (flipNegCols W I hI) I hI :=
      scaledTotalSum_cast hValid
    have h2 : (k'₁₁ : ℚ) = (D' : ℚ) * tableauTotalSum W'₁ I' hI' := scaledTotalSum_cast hValid'
    have hk_lt : k₁₁ < k'₁₁ := by
      have hlt_q : (k₁₁ : ℚ) < (k'₁₁ : ℚ) := by
        rw [h1, h2, hD_eq]
        exact mul_lt_mul_of_pos_left
          (lt_of_lt_of_le hSum_lt (flipNegCols_totalSum_ge W' I' hI'))
          (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hValid.1))
      exact_mod_cast hlt_q
    have hk'_le : k'₁₁ ≤ maxS := by
      have htot := tableauTotalSum_le_of_abs_le_one W'₁ I' hI' fun i hi u hu ↦ by
        rw [flipNegCols_rowCoeff_abs W' I' hI' i hi u hu]
        by_contra hgt; exact hE' ⟨i, hi, u, hu, lt_of_not_ge hgt⟩
      have hle_q : (k'₁₁ : ℚ) ≤ (maxS : ℚ) := by
        rw [h2]
        calc (D' : ℚ) * tableauTotalSum W'₁ I' hI'
            ≤ (Δ : ℚ) * (((m - n) * n : ℕ) : ℚ) :=
              mul_le_mul (by exact_mod_cast (hD_eq ▸ hD_le)) htot
                (tableauTotalSum_nonneg_of_flipNegCols W' I' hI') (Nat.cast_nonneg Δ)
          _ = (maxS : ℚ) := by push_cast [maxS]; ring
      exact_mod_cast hle_q
    rw [hD_eq]; omega

private lemma fukuda_musitelli_step_strict_inc {m n : ℕ} {W₁ : Matrix (Fin m) (Fin n) ℤ}
    {I : Finset (Fin m)} {hI : I.card = n}
    (hdet₁ : (W₁.submatrix (basisRowEmb I hI) id).det ≠ 0)
    (hColNonneg : ∀ u ∈ I, 0 ≤ tableauColSum W₁ I hI u)
    {k p q : Fin m} (hk : k ∉ I) (hp : p ∈ I) (hq : q ∈ I)
    (hkp : rowCoeff W₁ I hI k p = 1) (hkq : rowCoeff W₁ I hI k q = -1) :
    let j := if tableauRowSum W₁ I hI k < 1 then p else q
    let hj : j ∈ I := by dsimp only [j]; split_ifs <;> assumption
    let I' := insert k (I.erase j); let hI' := swapBasisCard hI hj hk
    let W' := if tableauRowSum W₁ I hI k = 1 then negRow W₁ k else W₁
    (W₁.submatrix (basisRowEmb I' hI') id).det.natAbs =
      (W₁.submatrix (basisRowEmb I hI) id).det.natAbs ∧
    tableauTotalSum W₁ I hI < tableauTotalSum W' I' hI' := by
  intro j hj I' hI' W'
  have hkj_abs : |rowCoeff W₁ I hI k j| = 1 := by dsimp only [j]; split_ifs <;> simp [hkp, hkq]
  have hkj_ne : rowCoeff W₁ I hI k j ≠ 0 := fun h0 ↦ by simp [h0] at hkj_abs
  have hdet_eq : (W₁.submatrix (basisRowEmb I' hI') id).det.natAbs =
      (W₁.submatrix (basisRowEmb I hI) id).det.natAbs := by
    have heq := natAbs_det_swap_eq W₁ hI hdet₁ hj hk hI'
    rw [hkj_abs, one_mul] at heq; exact_mod_cast heq
  refine ⟨hdet_eq, ?_⟩
  have hdiff := tableauTotalSum_pivot_sub W₁ hI hdet₁ hj hk hkj_ne hI'
  rcases lt_trichotomy (tableauRowSum W₁ I hI k) 1 with hlt | heq1 | hgt
  · have hj_eq : j = p := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hcol := hColNonneg p hp
    rw [show rowCoeff W₁ I hI k j = 1 by rw [hj_eq, hkp], div_one,
      show tableauColSum W₁ I hI j = tableauColSum W₁ I hI p by rw [hj_eq]] at hdiff
    rw [show W' = W₁ from ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)]; nlinarith
  · have hj_eq : j = q := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_eq heq1.symm))
    have htot_eq : tableauTotalSum W₁ I' hI' = tableauTotalSum W₁ I hI := by
      rw [heq1, sub_self, zero_div, zero_mul] at hdiff; linarith
    have hcol_new := tableauColSum_pivot_newCol W₁ hI hdet₁ hj hk hkj_ne hI'
    have hcol_q := hColNonneg q hq
    have hsum_er : ∑ i ∈ (Finset.univ \ I).erase k, rowCoeff W₁ I hI i q =
        tableauColSum W₁ I hI q - rowCoeff W₁ I hI k q := by
      rw [tableauColSum_def, ← Finset.add_sum_erase (Finset.univ \ I) _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)]; ring
    have hcol_k_le : tableauColSum W₁ I' hI' k ≤ -2 := by
      rw [show rowCoeff W₁ I hI k j = -1 by rw [hj_eq, hkq],
        show ∑ i ∈ (Finset.univ \ I).erase k, rowCoeff W₁ I hI i j =
          ∑ i ∈ (Finset.univ \ I).erase k, rowCoeff W₁ I hI i q by rw [hj_eq]] at hcol_new
      rw [hcol_new, hsum_er, hkq]; linarith
    rw [show W' = negRow W₁ k from ite_eq_left_iff.mpr fun h ↦ absurd heq1 h,
      tableauTotalSum_negRow_of_mem W₁ hI' (Finset.mem_insert_self k _), htot_eq]; linarith
  · have hj_eq : j = q := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt))
    have hcol := hColNonneg q hq
    rw [show rowCoeff W₁ I hI k j = -1 by rw [hj_eq, hkq],
      show tableauColSum W₁ I hI j = tableauColSum W₁ I hI q by rw [hj_eq]] at hdiff
    rw [show W' = W₁ from ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt)]; nlinarith

private lemma one_add_sub_mul_le {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    1 + (m - n) * n ≤ m * n ^ 2 := by
  have h1 : 1 + (m - n) * n ≤ m * n :=
    calc 1 + (m - n) * n ≤ n + (m - n) * n := Nat.add_le_add_right hn1 _
      _ = (1 + (m - n)) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
  calc 1 + (m - n) * n ≤ m * n := h1
    _ = m * n * 1 := (Nat.mul_one _).symm
    _ ≤ m * n * n := Nat.mul_le_mul_left _ hn1
    _ = m * n ^ 2 := by ring

private lemma svpStep_spec {m n Δ : ℕ} (hΔ : 1 ≤ Δ) {A W : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) (hn : Δ ≤ n) {I : Finset (Fin m)} {hI : I.card = n}
    (hValid : ValidSvpState A I hI W) :
    let step := svpStep Δ A I hI W
    match step.outcome with
    | .done (.shortVector z) => z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 ∧ step.ops ≤ m * n ^ 2
    | .done (.largeSubmatrix rB) => Δ < (A.submatrix rB id).det.natAbs ∧ step.ops ≤ m * n ^ 2
    | .next I' hI' W' =>
        ValidSvpState A I' hI' W' ∧ step.ops = 1 + (m - n) * n ∧
          svpPotential Δ A I' hI' W' < svpPotential Δ A I hI W := by
  classical
  have hstep_ops : 1 + (m - n) * n ≤ m * n ^ 2 := one_add_sub_mul_le (le_trans hΔ hn) hA.le_rows
  dsimp only [svpStep]
  by_cases hLarge : Δ < (A.submatrix (basisRowEmb I hI) id).det.natAbs
  · rw [dite_eq_left_of_eq_true (eq_true hLarge)]; exact ⟨hLarge, hstep_ops⟩
  rw [dite_eq_right_of_eq_false (eq_false hLarge)]
  by_cases hEntry : ∃ k ∉ I, ∃ p ∈ I, 1 < |rowCoeff W I hI k p|
  · rw [dite_eq_left_of_eq_true (eq_true hEntry)]
    set k := hEntry.choose; set hk : k ∉ I := hEntry.choose_spec.1
    set p := hEntry.choose_spec.2.choose; set hp : p ∈ I := hEntry.choose_spec.2.choose_spec.1
    set hkp : 1 < |rowCoeff W I hI k p| := hEntry.choose_spec.2.choose_spec.2
    set I' := insert k (I.erase p); set hI' := swapBasisCard hI hp hk
    have hD_eq : ((A.submatrix (basisRowEmb I' hI') id).det.natAbs : ℚ) =
        |rowCoeff W I hI k p| * ((A.submatrix (basisRowEmb I hI) id).det.natAbs : ℚ) := by
      have h := natAbs_det_swap_eq W hI hValid.w_det_ne_zero hp hk hI'
      rwa [det_natAbs_signRows_eq hValid.2, det_natAbs_signRows_eq hValid.2] at h
    have hD_pos_nat := Int.natAbs_pos.mpr hValid.1
    have hD_pos : (0 : ℚ) < ((A.submatrix (basisRowEmb I hI) id).det.natAbs : ℚ) :=
      Nat.cast_pos.mpr hD_pos_nat
    have hD_lt : (A.submatrix (basisRowEmb I hI) id).det.natAbs <
        (A.submatrix (basisRowEmb I' hI') id).det.natAbs := by
      exact_mod_cast (show ((A.submatrix (basisRowEmb I hI) id).det.natAbs : ℚ) <
        ((A.submatrix (basisRowEmb I' hI') id).det.natAbs : ℚ) by rw [hD_eq]; nlinarith)
    exact ⟨⟨Int.natAbs_ne_zero.mp (Nat.ne_of_gt (lt_trans hD_pos_nat hD_lt)), hValid.2⟩, rfl,
      svpPotential_lt_of_det_lt (not_lt.mp hLarge) hEntry hD_lt⟩
  rw [dite_eq_right_of_eq_false (eq_false hEntry)]
  set W₁ := flipNegCols W I hI
  set B₁inv : Matrix (Fin n) (Fin n) ℚ :=
    ((W₁.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ))⁻¹
  by_cases hNoCross : ¬ ∃ k ∉ I, ∃ p ∈ I, ∃ q ∈ I,
      rowCoeff W₁ I hI k p = 1 ∧ rowCoeff W₁ I hI k q = -1
  · rw [dite_eq_left_of_eq_true (eq_true hNoCross)]
    obtain ⟨hC_abs, hAB_abs, hC_noCross⟩ := camion_tableau_bounds hValid hEntry hNoCross
    by_cases hCol : ∃ j : Fin n, isIntVec (B₁inv.col j)
    · rw [dite_eq_left_of_eq_true (eq_true hCol)]
      obtain ⟨hz, hnorm⟩ :=
        shortVector_of_intCol hA hValid.flip.w_det_ne_zero hC_abs hCol.choose_spec
      exact ⟨hz, hnorm, le_rfl⟩
    rw [dite_eq_right_of_eq_false (eq_false hCol)]
    by_cases hPair : ∃ i j : Fin n, i ≠ j ∧ isIntVec (B₁inv.col i - B₁inv.col j)
    · rw [dite_eq_left_of_eq_true (eq_true hPair)]
      obtain ⟨hz, hnorm⟩ := shortVector_of_intPair hA hValid.flip.w_det_ne_zero hC_abs hC_noCross
        hPair.choose_spec.choose_spec.1 hPair.choose_spec.choose_spec.2
      exact ⟨hz, hnorm, le_rfl⟩
    · exfalso
      obtain ⟨s, hs, hW₁⟩ := hValid.flip.2
      have hinv := signRows_inv_eq hValid.1 hs hW₁
      have hcam := exists_int_col_or_pair_of_camion_bound hA hn (basisRowEmb I hI)
        hValid.1 (not_lt.mp hLarge) (fun t ↦ s (basisRowEmb I hI t))
        (fun t ↦ hs (basisRowEmb I hI t)) hAB_abs (by rw [← hinv]; exact hC_noCross)
      rcases hcam with ⟨j, z, hz, _, _⟩ | ⟨i, j, z, hij, hz, _, _⟩
      · exact hCol ⟨j, isIntVec_iff.mpr ⟨z, by rw [show B₁inv = _ from hinv, ← hz]⟩⟩
      · exact hPair ⟨i, j, hij, isIntVec_iff.mpr ⟨z, by rw [show B₁inv = _ from hinv, ← hz]⟩⟩
  · rw [dite_eq_right_of_eq_false (eq_false hNoCross)]
    have hCross : ∃ k ∉ I, ∃ p ∈ I, ∃ q ∈ I,
        rowCoeff W₁ I hI k p = 1 ∧ rowCoeff W₁ I hI k q = -1 := not_not.mp hNoCross
    set k := hCross.choose; set hk : k ∉ I := hCross.choose_spec.1
    set p := hCross.choose_spec.2.choose; set hp : p ∈ I := hCross.choose_spec.2.choose_spec.1
    set q := hCross.choose_spec.2.choose_spec.2.choose
    set hq : q ∈ I := hCross.choose_spec.2.choose_spec.2.choose_spec.1
    set hkp : rowCoeff W₁ I hI k p = 1 := hCross.choose_spec.2.choose_spec.2.choose_spec.2.1
    set hkq : rowCoeff W₁ I hI k q = -1 := hCross.choose_spec.2.choose_spec.2.choose_spec.2.2
    set j := if tableauRowSum W₁ I hI k < 1 then p else q
    have hj : j ∈ I := by dsimp only [j]; split_ifs <;> assumption
    set I' := insert k (I.erase j); set hI' := swapBasisCard hI hj hk
    set W' := if tableauRowSum W₁ I hI k = 1 then negRow W₁ k else W₁
    obtain ⟨hdet_eq_W₁, hsum_lt⟩ := fukuda_musitelli_step_strict_inc hValid.flip.w_det_ne_zero
      (flipNegCols_colSum_nonneg W I hI) hk hp hq hkp hkq
    have hD_eq : (A.submatrix (basisRowEmb I' hI') id).det.natAbs =
        (A.submatrix (basisRowEmb I hI) id).det.natAbs := by
      rwa [det_natAbs_signRows_eq hValid.flip.2, det_natAbs_signRows_eq hValid.flip.2] at hdet_eq_W₁
    have hSign' : IsRowSigned A W' := by
      dsimp only [W']; split_ifs
      · exact isRowSigned_trans hValid.flip.2 (isRowSigned_negRow W₁ k)
      · exact hValid.flip.2
    have hValid' : ValidSvpState A I' hI' W' :=
      ⟨Int.natAbs_ne_zero.mp (by rw [hD_eq]; exact Int.natAbs_ne_zero.mpr hValid.1), hSign'⟩
    exact ⟨hValid', rfl,
      svpPotential_lt_of_totalSum_lt hValid hValid' (not_lt.mp hLarge) hD_eq hEntry hsum_lt⟩

/-! ### Bounded loop, main algorithm, and Theorem `\label{thm_svp_algorithm}` -/

private noncomputable def svpAlgorithmLoop {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ℕ → (I : Finset (Fin m)) → (I.card = n) → Matrix (Fin m) (Fin n) ℤ →
      SvpAlgorithmResult m n
  | 0, I, hI, _ =>
      { output := .largeSubmatrix (basisRowEmb I hI), iterations := 0, arithOps := 0 }
  | fuel + 1, I, hI, W =>
      let step := svpStep Δ A I hI W
      match step.outcome with
      | .done out => { output := out, iterations := 0, arithOps := step.ops }
      | .next I' hI' W' =>
          let rest := svpAlgorithmLoop Δ A fuel I' hI' W'
          { output := rest.output, iterations := rest.iterations + 1,
            arithOps := step.ops + rest.arithOps }

private lemma svpAlgorithmLoop_spec {m n Δ : ℕ} (hΔ : 1 ≤ Δ) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) (hn : Δ ≤ n) :
    ∀ (fuel : ℕ) (I : Finset (Fin m)) (hI : I.card = n) (W : Matrix (Fin m) (Fin n) ℤ),
      ValidSvpState A I hI W → svpPotential Δ A I hI W < fuel →
      let res := svpAlgorithmLoop Δ A fuel I hI W
      (match res.output with
        | .shortVector z => z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1
        | .largeSubmatrix rB => Δ < (A.submatrix rB id).det.natAbs) ∧
      res.iterations ≤ svpPotential Δ A I hI W ∧
      res.arithOps ≤ res.iterations * (1 + (m - n) * n) + m * n ^ 2 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro I hI W hValid hfuel; dsimp only [svpAlgorithmLoop]
    have hspec := svpStep_spec hΔ hA hn hValid; dsimp only at hspec
    cases hstep : (svpStep Δ A I hI W).outcome with
    | done out =>
      dsimp only; rw [hstep] at hspec
      cases out with
      | shortVector z => exact ⟨⟨hspec.1, hspec.2.1⟩, Nat.zero_le _, by simpa using hspec.2.2⟩
      | largeSubmatrix rB => exact ⟨hspec.1, Nat.zero_le _, by simpa using hspec.2⟩
    | next I' hI' W' =>
      dsimp only; rw [hstep] at hspec
      obtain ⟨hValid', hops, hpot⟩ := hspec
      obtain ⟨hout, hiter, hrest⟩ := ih I' hI' W' hValid' (by omega)
      refine ⟨hout, by omega, ?_⟩
      calc (svpStep Δ A I hI W).ops + (svpAlgorithmLoop Δ A fuel I' hI' W').arithOps
          ≤ (1 + (m - n) * n) + ((svpAlgorithmLoop Δ A fuel I' hI' W').iterations *
              (1 + (m - n) * n) + m * n ^ 2) := by rw [hops]; exact Nat.add_le_add_left hrest _
        _ = ((svpAlgorithmLoop Δ A fuel I' hI' W').iterations + 1) * (1 + (m - n) * n) +
              m * n ^ 2 := by ring

private lemma init_basis_from_submatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {rB₀ : Fin n → Fin m} (hB₀ : (A.submatrix rB₀ id).det ≠ 0) :
    let I₀ := Finset.univ.image rB₀
    ∃ hI₀ : I₀.card = n, (A.submatrix (basisRowEmb I₀ hI₀) id).det ≠ 0 := by
  intro I₀
  have hinj : Function.Injective rB₀ := fun a b hab ↦ by
    by_contra hne; exact hB₀ (Matrix.det_zero_of_row_eq hne (by ext c; simp [hab]))
  have hI₀ : I₀.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hI₀, ?_⟩
  let f : Fin n → I₀ := fun t ↦ ⟨rB₀ t, Finset.mem_image_of_mem rB₀ (Finset.mem_univ t)⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab),
      by rw [Fintype.card_fin, Fintype.card_coe]; exact hI₀.symm⟩)
  let σ := (I₀.orderIsoOfFin hI₀).toEquiv.trans e.symm
  have hsub : A.submatrix (basisRowEmb I₀ hI₀) id = (A.submatrix rB₀ id).submatrix σ id := by
    ext t c; simp only [Matrix.submatrix_apply, id_eq, basisRowEmb_apply]
    rw [show rB₀ (σ t) = (I₀.orderIsoOfFin hI₀ t).1 from
      congrArg Subtype.val (e.apply_symm_apply ((I₀.orderIsoOfFin hI₀).toEquiv t))]
  rw [hsub, Matrix.det_permute]; exact mul_ne_zero (Units.ne_zero _) hB₀

private lemma total_ops_bound {m n Δ iter : ℕ} (hΔ : 1 ≤ Δ) (hn : Δ ≤ n) (hnm : n ≤ m)
    (hiter : iter ≤ Δ * (Δ * (m - n) * n + 2)) :
    m * n ^ 2 + (iter * (1 + (m - n) * n) + m * n ^ 2) ≤ 10 * (m ^ 2 * n ^ 2 * Δ ^ 2) := by
  have hn1 : 1 ≤ n := le_trans hΔ hn; have hm1 : 1 ≤ m := le_trans hn1 hnm
  have hstep : 1 + (m - n) * n ≤ m * n :=
    calc 1 + (m - n) * n ≤ n + (m - n) * n := Nat.add_le_add_right hn1 _
      _ = (1 + (m - n)) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
  have hiter_le : iter ≤ 3 * (m * n * Δ ^ 2) := by
    have h1 : Δ * (Δ * (m - n) * n) ≤ m * n * Δ ^ 2 :=
      calc Δ * (Δ * (m - n) * n) = (m - n) * n * Δ ^ 2 := by ring
        _ ≤ m * n * Δ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le m n))
    have h2 : Δ * 2 ≤ 2 * (m * n * Δ ^ 2) := by
      have hmn1 : 1 ≤ m * n := Nat.mul_pos hm1 hn1; have hΔ2 : Δ ≤ Δ ^ 2 := by nlinarith
      nlinarith
    calc iter ≤ Δ * (Δ * (m - n) * n) + Δ * 2 := by linarith
      _ ≤ 3 * (m * n * Δ ^ 2) := by omega
  have hmul : iter * (1 + (m - n) * n) ≤ 3 * (m ^ 2 * n ^ 2 * Δ ^ 2) :=
    calc iter * (1 + (m - n) * n) ≤ (3 * (m * n * Δ ^ 2)) * (m * n) :=
          Nat.mul_le_mul hiter_le hstep
      _ = 3 * (m ^ 2 * n ^ 2 * Δ ^ 2) := by ring
  have hinit : m * n ^ 2 ≤ m ^ 2 * n ^ 2 * Δ ^ 2 :=
    calc m * n ^ 2 = 1 * (m * n ^ 2) := (one_mul _).symm
      _ ≤ m * (m * n ^ 2) := Nat.mul_le_mul_right _ hm1
      _ = m ^ 2 * n ^ 2 * 1 := by ring
      _ ≤ m ^ 2 * n ^ 2 * Δ ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  omega

/-- Algorithm `\label{algorithm_main}`: selects an initial invertible $n \times n$ submatrix
$A_{I_0}$ (cost $m n^2$) and runs the bounded pivot-and-sign-flip loop with fuel
$\Delta (\Delta (m - n) n + 2) + 1$. -/
noncomputable def svpAlgorithm {m n : ℕ} (Δ : ℕ) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) (_hn : Δ ≤ n) : SvpAlgorithmResult m n :=
  let rB₀ := hA.exists_submatrix_det_ne_zero.choose
  let I₀ := Finset.univ.image rB₀
  let hI₀ := (init_basis_from_submatrix hA.exists_submatrix_det_ne_zero.choose_spec).choose
  let loopRes := svpAlgorithmLoop Δ A (Δ * (Δ * (m - n) * n + 2) + 1) I₀ hI₀ A
  { output := loopRes.output, iterations := loopRes.iterations,
    arithOps := m * n ^ 2 + loopRes.arithOps }

/-- Theorem `\label{thm_svp_algorithm}`: for every $\Delta \ge 1$, full-column-rank integer matrix
$A \in \mathbb{Z}^{m \times n}$, and $n \ge \Delta$, `svpAlgorithm` terminates in at most
$\Delta (\Delta (m - n) n + 2)$ pivot iterations and at most $10 m^2 n^2 \Delta^2$ arithmetic
operations, returning either $z \in \mathbb{Z}^n \setminus \{0\}$ with $\|A z\|_\infty = 1$ or a
full-rank $n \times n$ submatrix of $A$ with $|\det| > \Delta$. -/
theorem thm_svp_algorithm {m n Δ : ℕ} (hΔ : 1 ≤ Δ)
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullColRank A) (hn : Δ ≤ n) :
    let res := svpAlgorithm Δ hA hn
    (match res.output with
      | .shortVector z => z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1
      | .largeSubmatrix rB => Δ < (A.submatrix rB id).det.natAbs) ∧
    res.iterations ≤ Δ * (Δ * (m - n) * n + 2) ∧
    res.arithOps ≤ 10 * (m ^ 2 * n ^ 2 * Δ ^ 2) := by
  dsimp only [svpAlgorithm]
  let rB₀ := hA.exists_submatrix_det_ne_zero.choose
  let hB₀ := hA.exists_submatrix_det_ne_zero.choose_spec
  let I₀ := Finset.univ.image rB₀; let hI₀ := (init_basis_from_submatrix hB₀).choose
  have hValid₀ : ValidSvpState A I₀ hI₀ A :=
    ⟨(init_basis_from_submatrix hB₀).choose_spec, isRowSigned_refl A⟩
  have hpot₀ := svpPotential_le_init hΔ hValid₀
  obtain ⟨hout, hiter, hops⟩ :=
    svpAlgorithmLoop_spec hΔ hA hn (Δ * (Δ * (m - n) * n + 2) + 1) I₀ hI₀ A hValid₀ (by omega)
  have hiter_le :
      (svpAlgorithmLoop Δ A (Δ * (Δ * (m - n) * n + 2) + 1) I₀ hI₀ A).iterations ≤
        Δ * (Δ * (m - n) * n + 2) := le_trans hiter hpot₀
  exact ⟨hout, hiter_le, le_trans (Nat.add_le_add_left hops _)
    (total_ops_bound hΔ hn hA.le_rows hiter_le)⟩

/-- Existential corollary of Theorem `\label{thm_svp_algorithm}`: every full-column-rank matrix
$A \in \mathbb{Z}^{m \times n}$ with $n \ge \Delta \ge 1$ either admits a nonzero integer vector
$z$ with $\|A z\|_\infty = 1$ or contains an $n \times n$ submatrix with determinant exceeding
$\Delta$ in absolute value. -/
theorem exists_short_vector_or_large_det {m n Δ : ℕ} (hΔ : 1 ≤ Δ)
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullColRank A) (hn : Δ ≤ n) :
    (∃ z : Fin n → ℤ, z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1) ∨
      (∃ rB : Fin n → Fin m, Δ < (A.submatrix rB id).det.natAbs) := by
  have hout := (thm_svp_algorithm hΔ hA hn).1
  cases h : (svpAlgorithm Δ hA hn).output with
  | shortVector z => rw [h] at hout; exact Or.inl ⟨z, hout⟩
  | largeSubmatrix rB => rw [h] at hout; exact Or.inr ⟨rB, hout⟩

/-- When $A$ is $\Delta$-modular and $n \ge \Delta$, the large-submatrix branch of Algorithm
`\label{algorithm_main}` cannot occur, so `svpAlgorithm` is guaranteed to return a shortest
lattice vector `z ≠ 0` with `‖A z‖_∞ = 1`. -/
theorem svpAlgorithm_shortVector_of_isDeltaModular {m n Δ : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : IsDeltaModular Δ A) (hn : Δ ≤ n) :
    ∃ z : Fin n → ℤ,
      (svpAlgorithm Δ (isDeltaModular_iff.mp hA).1 hn).output = .shortVector z ∧
        z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 := by
  have hout := (thm_svp_algorithm hA.one_le (isDeltaModular_iff.mp hA).1 hn).1
  cases h : (svpAlgorithm Δ (isDeltaModular_iff.mp hA).1 hn).output with
  | shortVector z => rw [h] at hout; exact ⟨z, rfl, hout⟩
  | largeSubmatrix rB => rw [h] at hout; have hle := (isDeltaModular_iff.mp hA).2.1 rB; omega

/-- Concrete non-degenerate joint-hypothesis witness for Theorem `\label{thm_svp_algorithm}` and
`svpAlgorithm_shortVector_of_isDeltaModular` on a $3 \times 2$ $2$-modular integer matrix with
$\Delta = 2$ and $n = 2 \ge \Delta$. -/
theorem nondegenerate_algorithm_witness :
    let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![2, 1], ![0, 1], ![1, 1]]
    IsDeltaModular 2 A ∧
      ∃ (hA : HasFullColRank A) (z : Fin 2 → ℤ),
        let res := svpAlgorithm 2 hA le_rfl
        res.output = .shortVector z ∧
          z ≠ 0 ∧
          intVecInfNorm (A *ᵥ z) = 1 ∧
          res.iterations ≤ 12 ∧
          res.arithOps ≤ 1440 := by
  intro A
  have hMod : IsDeltaModular 2 A := nondegenerate_svp_witness.1
  obtain ⟨z, hz_out, hz_ne, hz_norm⟩ := svpAlgorithm_shortVector_of_isDeltaModular hMod le_rfl
  obtain ⟨_, hiter, hops⟩ :=
    thm_svp_algorithm hMod.one_le (isDeltaModular_iff.mp hMod).1 le_rfl
  exact ⟨hMod, (isDeltaModular_iff.mp hMod).1, z, hz_out, hz_ne, hz_norm,
    le_trans hiter (by decide), le_trans hops (by decide)⟩

end Papers.arxiv_2508_02249
