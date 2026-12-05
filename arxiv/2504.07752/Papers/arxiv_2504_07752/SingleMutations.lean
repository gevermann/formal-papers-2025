module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.ContinuousMotion
public import Papers.arxiv_2504_07752.EulerDehnSommerville

import PaperLib.Combinatorics.OrientedMatroid.Chirotope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single Mutations and Simplicial Mutation Cells

Formalization of single mutations between vector configurations in general position, antipodal
simplicial mutation cell predicates $\sigma, -\sigma, \tau, -\tau$, Cramer sign factorization via
three-term Plücker relations, and existence of mutation cells from Streltsova–Wagner
(`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `IsSingleMutation`, `isSingleMutation_def`, `IsSingleMutation.symm`: single-mutation relation
  between configurations differing in the sign of a unique $r \times r$ minor determinant $R$.
- `simplicialCellPred`, `simplicialCellPred_def`, `simplicialCellPred_neg_neg`, `flipOn`,
  `flipOn_def`, `flipOn_apply`, `flipOn_self`, `flipOn_neg`: simplicial cell sign predicate and
  coordinate flip across $R$.
- `IsMutationCell`, `isMutationCell_def`, `IsMutationCell.neg`, `IsMutationCell.symm_flip`,
  `exists_isMutationCell`: mutation cell signatures and existence for every single mutation
  (`sec:g-pair`, `1 ≤ r ≤ n`).
- `cramerCoeff`, `cramerCoeff_def`, `sum_cramerCoeff_smul`, `cramerCoeff_ne_zero`,
  `sign_cramerCoeff_eq_neg_of_isSingleMutation`, `sign_cramerCoeff_of_isMutationCell`: Cramer
  expansion coefficients and sign factorization on a mutation cell.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 3.1 (`sec:g-pair`, L558–565): `IsSingleMutation`, `IsMutationCell`,
  `exists_isMutationCell`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Single Mutations, Simplicial Cells, and Mutation Cell Predicates -/

section SingleMutationDefs

/-- Two configurations `V, W : Fin n → Fin r → ℝ` differ by a **single mutation** at the
`r`-element subset `R : Finset (Fin n)` (`hR : R.card = r`) if both are in general position,
`minorDet W R hR` has opposite sign to `minorDet V R hR`, and every other `r`-subset `R' ≠ R` has
the same minor sign in `V` and `W`. -/
def IsSingleMutation {n r : ℕ} (V W : Fin n → Fin r → ℝ) (R : Finset (Fin n))
    (hR : R.card = r) : Prop :=
  TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W ∧
    SignType.sign (minorDet W R hR) = -SignType.sign (minorDet V R hR) ∧
    ∀ (R' : Finset (Fin n)) (hR' : R'.card = r), R' ≠ R →
      SignType.sign (minorDet W R' hR') = SignType.sign (minorDet V R' hR')

lemma isSingleMutation_def {n r : ℕ} (V W : Fin n → Fin r → ℝ) (R : Finset (Fin n))
    (hR : R.card = r) :
    IsSingleMutation V W R hR ↔
      TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W ∧
        SignType.sign (minorDet W R hR) = -SignType.sign (minorDet V R hR) ∧
        ∀ (R' : Finset (Fin n)) (hR' : R'.card = r), R' ≠ R →
          SignType.sign (minorDet W R' hR') = SignType.sign (minorDet V R' hR') := by rfl

/-- Symmetry of the single-mutation relation. -/
theorem IsSingleMutation.symm {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {R : Finset (Fin n)} {hR : R.card = r} (h : IsSingleMutation V W R hR) :
    IsSingleMutation W V R hR :=
  ⟨h.2.1, h.1, by rw [h.2.2.1, neg_neg], fun R' hR' hne ↦ (h.2.2.2 R' hR' hne).symm⟩

/-- Predicate characterizing faces `F : Fin n → SignType` contained in the simplicial cell
determined by `R` and signature `Y`. -/
def simplicialCellPred {n : ℕ} (R : Finset (Fin n)) (Y F : Fin n → SignType) : Prop :=
  (∀ i ∈ R, F i = Y i ∨ F i = 0) ∧ (∃ i ∈ R, F i ≠ 0) ∧ (∀ i ∉ R, F i = Y i)

lemma simplicialCellPred_def {n : ℕ} (R : Finset (Fin n)) (Y F : Fin n → SignType) :
    simplicialCellPred R Y F ↔
      (∀ i ∈ R, F i = Y i ∨ F i = 0) ∧ (∃ i ∈ R, F i ≠ 0) ∧ (∀ i ∉ R, F i = Y i) := by
  rfl

/-- Flip a sign vector `Y` on coordinates `i ∈ R` and preserve it on `i ∉ R`. -/
def flipOn {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) : Fin n → SignType :=
  fun i ↦ if i ∈ R then -Y i else Y i

lemma flipOn_def {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) :
    flipOn R Y = fun i ↦ if i ∈ R then -Y i else Y i := by rfl

@[simp, grind =]
lemma flipOn_apply {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) (i : Fin n) :
    flipOn R Y i = if i ∈ R then -Y i else Y i := by rfl

@[simp]
lemma flipOn_self {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) :
    flipOn R (flipOn R Y) = Y := by
  ext i; by_cases hi : i ∈ R <;> simp [hi]

lemma flipOn_neg {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) :
    flipOn R (-Y) = -flipOn R Y := by
  ext i; by_cases hi : i ∈ R <;> simp [hi]

/-- Signature `Y : Fin n → SignType` of a simplicial mutation cell `τ` of `W` (and corresponding
flipped cell `σ` of `V`) across `R`. -/
def IsMutationCell {n r : ℕ} (V W : Fin n → Fin r → ℝ) (R : Finset (Fin n))
    (Y : Fin n → SignType) : Prop :=
  (∀ i : Fin n, Y i ≠ 0) ∧
    (∀ F : Fin n → SignType,
      (∀ i ∈ R, F i = Y i ∨ F i = 0) → (∃ i ∈ R, F i ≠ 0) → (∀ i ∉ R, F i = Y i) →
        F ∈ dissectionPatterns W) ∧
    (∀ F : Fin n → SignType,
      (∀ i ∈ R, F i = -Y i ∨ F i = 0) → (∃ i ∈ R, F i ≠ 0) → (∀ i ∉ R, F i = Y i) →
        F ∈ dissectionPatterns V)

lemma isMutationCell_def {n r : ℕ} (V W : Fin n → Fin r → ℝ) (R : Finset (Fin n))
    (Y : Fin n → SignType) :
    IsMutationCell V W R Y ↔
      (∀ i : Fin n, Y i ≠ 0) ∧
        (∀ F : Fin n → SignType,
          (∀ i ∈ R, F i = Y i ∨ F i = 0) → (∃ i ∈ R, F i ≠ 0) → (∀ i ∉ R, F i = Y i) →
            F ∈ dissectionPatterns W) ∧
        (∀ F : Fin n → SignType,
          (∀ i ∈ R, F i = -Y i ∨ F i = 0) → (∃ i ∈ R, F i ≠ 0) → (∀ i ∉ R, F i = Y i) →
            F ∈ dissectionPatterns V) := by rfl

lemma simplicialCellPred_neg_neg {n : ℕ} (R : Finset (Fin n)) (Y F : Fin n → SignType) :
    simplicialCellPred R Y (-F) ↔ simplicialCellPred R (-Y) F := by
  simp only [simplicialCellPred_def, Pi.neg_apply]
  constructor <;> rintro ⟨h1, ⟨i, hi, hne⟩, h2⟩
  · refine ⟨fun j hj ↦ ?_, ⟨i, hi, fun h0 ↦ hne (by simp [h0])⟩, fun j hj ↦ ?_⟩
    · rcases h1 j hj with h | h
      · left; exact neg_eq_iff_eq_neg.mp h
      · right; simpa using congrArg (-·) h
    · exact neg_eq_iff_eq_neg.mp (h2 j hj)
  · refine ⟨fun j hj ↦ ?_, ⟨i, hi, fun h0 ↦ hne (by simpa using congrArg (-·) h0)⟩,
      fun j hj ↦ ?_⟩
    · rcases h1 j hj with h | h
      · left; exact neg_eq_iff_eq_neg.mpr h
      · right; simp [h]
    · exact neg_eq_iff_eq_neg.mpr (h2 j hj)

/-- Antipodal symmetry: if `Y` is a mutation cell for `V → W` on `R`, then so is `-Y`. -/
theorem IsMutationCell.neg {n r : ℕ} {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {Y : Fin n → SignType} (h : IsMutationCell V W R Y) : IsMutationCell V W R (-Y) := by
  refine ⟨fun i h0 ↦ h.1 i (by simpa using congrArg (-·) h0), fun F h1 h2 h3 ↦ ?_,
    fun F h1 h2 h3 ↦ ?_⟩
  · have hpred : simplicialCellPred R Y (-F) :=
      (simplicialCellPred_neg_neg R Y F).mpr ⟨h1, h2, h3⟩
    exact (neg_mem_dissectionPatterns_iff W F).mp (h.2.1 (-F) hpred.1 hpred.2.1 hpred.2.2)
  · have hpred' : (∀ i ∈ R, (-F) i = -Y i ∨ (-F) i = 0) ∧ (∃ i ∈ R, (-F) i ≠ 0) ∧
        (∀ i ∉ R, (-F) i = Y i) := by
      refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
      · rcases h1 i hi with h | h
        · left; simp [h]
        · right; simp [h]
      · obtain ⟨i, hiR, hi_ne⟩ := h2
        exact ⟨i, hiR, fun h0 ↦ hi_ne (by simpa using congrArg (-·) h0)⟩
      · have := h3 i hi
        simp only [Pi.neg_apply]
        exact neg_eq_iff_eq_neg.mpr this
    exact (neg_mem_dissectionPatterns_iff V F).mp (h.2.2 (-F) hpred'.1 hpred'.2.1 hpred'.2.2)

/-- Reversal symmetry: if `Y` is a mutation cell for `V → W` on `R`, then `flipOn R Y` is a
mutation cell for `W → V` on `R`. -/
theorem IsMutationCell.symm_flip {n r : ℕ} {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {Y : Fin n → SignType} (h : IsMutationCell V W R Y) :
    IsMutationCell W V R (flipOn R Y) := by
  refine ⟨fun i ↦ ?_, fun F h1 h2 h3 ↦ ?_, fun F h1 h2 h3 ↦ ?_⟩
  · by_cases hi : i ∈ R <;> simp [hi, h.1 i]
  · exact h.2.2 F (fun i hi ↦ by simpa [hi] using h1 i hi) h2
      (fun i hi ↦ by simpa [hi] using h3 i hi)
  · exact h.2.1 F (fun i hi ↦ by simpa [hi] using h1 i hi) h2
      (fun i hi ↦ by simpa [hi] using h3 i hi)

end SingleMutationDefs

/-! ### 2. Cramer Coefficients, Three-Term Plücker Factorization, and Existence -/

section MutationCellExistence

/-- `a`-th Cramer expansion coefficient of `V k` in the basis `{V i | i ∈ R}` (`R.card = r`). -/
noncomputable def cramerCoeff {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) (a : Fin r) (k : Fin n) : ℝ :=
  ((OrientedMatroid.orderedSubmatrix (configMatrix V) R hR).updateCol a (V k)).det /
    minorDet V R hR

lemma cramerCoeff_def {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) (a : Fin r) (k : Fin n) :
    cramerCoeff V R hR a k =
      ((OrientedMatroid.orderedSubmatrix (configMatrix V) R hR).updateCol a (V k)).det /
        minorDet V R hR := by rfl

lemma sum_cramerCoeff_smul {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) {R : Finset (Fin n)} (hR : R.card = r) (k : Fin n) :
    ∑ a : Fin r, cramerCoeff V R hR a k • V (R.orderEmbOfFin hR a) = V k := by
  let N := OrientedMatroid.orderedSubmatrix (configMatrix V) R hR
  have hdet_ne : minorDet V R hR ≠ 0 := (inGeneralPosition_iff_minorDet_ne_zero V).mp hV R hR
  have hcramer : ∑ a : Fin r, (N.updateCol a (V k)).det • V (R.orderEmbOfFin hR a) =
      minorDet V R hR • V k := by
    ext j
    have hmul := congrFun (Matrix.mulVec_cramer N (V k)) j
    rw [det_orderedSubmatrix_configMatrix] at hmul
    simpa [N, Matrix.mulVec, dotProduct, Matrix.cramer_apply,
      OrientedMatroid.orderedSubmatrix_apply, Finset.sum_apply, smul_eq_mul, mul_comm] using hmul
  calc ∑ a : Fin r, cramerCoeff V R hR a k • V (R.orderEmbOfFin hR a)
      = (minorDet V R hR)⁻¹ •
          ∑ a : Fin r, (N.updateCol a (V k)).det • V (R.orderEmbOfFin hR a) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [cramerCoeff, div_eq_inv_mul, smul_smul]
    _ = (minorDet V R hR)⁻¹ • (minorDet V R hR • V k) := by rw [hcramer]
    _ = V k := by rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]

lemma cramerCoeff_ne_zero {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) {R : Finset (Fin n)} (hR : R.card = r)
    (a : Fin r) {k : Fin n} (hk : k ∉ R) :
    cramerCoeff V R hR a k ≠ 0 := by
  rw [cramerCoeff, updateCol_orderedSubmatrix_eq_submatrix]
  have hinj := injective_update_orderEmbOfFin hR a hk
  obtain ⟨hR', _, _, hdet⟩ := exists_perm_det_submatrix_eq_minorDet hinj
  have hnum : ((configMatrix V).submatrix id (Function.update (R.orderEmbOfFin hR) a k)).det ≠
      0 := by
    rw [hdet V]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
      ((inGeneralPosition_iff_minorDet_ne_zero V).mp hV _ hR')
  exact div_ne_zero hnum ((inGeneralPosition_iff_minorDet_ne_zero V).mp hV R hR)

private lemma sign_inv_real (y : ℝ) : SignType.sign y⁻¹ = SignType.sign y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [sign_neg hy, sign_neg (inv_lt_zero.mpr hy)]
  · simp
  · rw [sign_pos hy, sign_pos (inv_pos.mpr hy)]

private lemma sign_div_real (x y : ℝ) :
    SignType.sign (x / y) = SignType.sign x * SignType.sign y := by
  rw [div_eq_mul_inv, sign_mul, sign_inv_real]

lemma sign_cramerCoeff_eq_neg_of_isSingleMutation {n r : ℕ}
    {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V W R hR) (a : Fin r) {k : Fin n} (hk : k ∉ R) :
    SignType.sign (cramerCoeff W R hR a k) = -SignType.sign (cramerCoeff V R hR a k) := by
  rw [cramerCoeff, cramerCoeff, sign_div_real, sign_div_real,
    updateCol_orderedSubmatrix_eq_submatrix, updateCol_orderedSubmatrix_eq_submatrix]
  have hinj := injective_update_orderEmbOfFin hR a hk
  have hne := image_update_orderEmbOfFin_ne hR a hk
  have hnum := sign_det_submatrix_eq_of_minorSign_eq hinj fun hR' ↦ hmut.2.2.2 _ hR' hne
  rw [hnum, hmut.2.2.1, mul_neg]

private lemma det_submatrix_comp_perm {n r : ℕ} (M : Fin n → Fin r → ℝ) (g : Fin r → Fin n)
    (τ : Equiv.Perm (Fin r)) :
    ((configMatrix M).submatrix id (g ∘ ⇑τ)).det =
      (Equiv.Perm.sign τ : ℝ) * ((configMatrix M).submatrix id g).det := by
  have htr : ((configMatrix M).submatrix id (g ∘ ⇑τ))ᵀ =
      ((configMatrix M).submatrix id g)ᵀ.submatrix τ id := by
    ext p q; rfl
  rw [← Matrix.det_transpose, htr, Matrix.det_permute, Matrix.det_transpose]

private lemma signType_mul_cancel_sq {a b d : SignType} (hd : d * d = 1) :
    a * b = (a * d) * (b * d) := by
  calc a * b = a * (b * (d * d)) := by rw [hd, mul_one]
    _ = (a * d) * (b * d) := by ac_rfl

private lemma sign_eq_of_plucker_pair {a1 b1 c1 a2 b2 c2 : ℝ}
    (heq1 : a1 = b1 + c1) (heq2 : a2 = b2 + c2)
    (ha1 : a1 ≠ 0) (hc1 : c1 ≠ 0)
    (hsa : SignType.sign a1 = SignType.sign a2) (hsc : SignType.sign c1 = SignType.sign c2)
    (hsb : SignType.sign b1 = -SignType.sign b2) :
    SignType.sign a1 = SignType.sign c1 := by
  by_contra hne
  rcases lt_or_gt_of_ne ha1 with ha1n | ha1p <;>
    rcases lt_or_gt_of_ne hc1 with hc1n | hc1p
  · rw [sign_neg ha1n, sign_neg hc1n] at hne; exact hne rfl
  · rw [sign_neg ha1n] at hsa
    rw [sign_pos hc1p] at hsc
    have ha2n : a2 < 0 := sign_eq_neg_one_iff.mp hsa.symm
    have hc2p : 0 < c2 := sign_eq_one_iff.mp hsc.symm
    have hb1n : b1 < 0 := by linarith
    have hb2n : b2 < 0 := by linarith
    rw [sign_neg hb1n, sign_neg hb2n] at hsb
    revert hsb; decide
  · rw [sign_pos ha1p] at hsa
    rw [sign_neg hc1n] at hsc
    have ha2p : 0 < a2 := sign_eq_one_iff.mp hsa.symm
    have hc2n : c2 < 0 := sign_eq_neg_one_iff.mp hsc.symm
    have hb1p : 0 < b1 := by linarith
    have hb2p : 0 < b2 := by linarith
    rw [sign_pos hb1p, sign_pos hb2p] at hsb
    revert hsb; decide
  · rw [sign_pos ha1p, sign_pos hc1p] at hne; exact hne rfl

private lemma cramerCoeff_sign_cross_eq {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) {R : Finset (Fin n)} {hR : R.card = r} (hmut : IsSingleMutation V W R hR)
    (a b : Fin r) {k l : Fin n} (hk : k ∉ R) (hl : l ∉ R) :
    SignType.sign (cramerCoeff W R hR a l) * SignType.sign (cramerCoeff W R hR b k) =
      SignType.sign (cramerCoeff W R hR a k) * SignType.sign (cramerCoeff W R hR b l) := by
  by_cases hab : a = b
  · subst hab; rw [mul_comm]
  by_cases hkl : k = l
  · subst hkl; rw [mul_comm]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    exact hab (Fin.ext (by omega))
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let σ₁ : Equiv.Perm (Fin r) := Equiv.swap i₀ a
  let σ₂ : Equiv.Perm (Fin r) := Equiv.swap i₁ (σ₁.symm b)
  let π : Equiv.Perm (Fin r) := σ₁ * σ₂
  have hσ₁i₀ : σ₁ i₀ = a := Equiv.swap_apply_left i₀ a
  have hσ₁b_ne : σ₁.symm b ≠ i₀ := fun h ↦ hab (by rw [← hσ₁i₀, ← h, Equiv.apply_symm_apply])
  have hπ0 : π i₀ = a := by
    change σ₁ (σ₂ i₀) = a
    rw [Equiv.swap_apply_of_ne_of_ne h01 hσ₁b_ne.symm, hσ₁i₀]
  have hπ1 : π i₁ = b := by
    change σ₁ (σ₂ i₁) = b
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let π' : Equiv.Perm (Fin r) := π * Equiv.swap i₀ i₁
  have hπ'0 : π' i₀ = b := by
    change π (Equiv.swap i₀ i₁ i₀) = b
    rw [Equiv.swap_apply_left, hπ1]
  have hπ'1 : π' i₁ = a := by
    change π (Equiv.swap i₀ i₁ i₁) = a
    rw [Equiv.swap_apply_right, hπ0]
  let e : Fin r → Fin n := R.orderEmbOfFin hR
  let γ : Fin (r - 2) → Fin n := fun m ↦ e (π ⟨m.1 + 2, by omega⟩)
  have h_eq_base : OrientedMatroid.prependTwo (e a) (e b) γ = e ∘ ⇑π := by
    ext q
    rw [OrientedMatroid.prependTwo_def]
    split_ifs with hq0 hq1
    · have hqi : q = i₀ := Fin.ext hq0
      rw [hqi, Function.comp_apply, hπ0]
    · have hqi : q = i₁ := Fin.ext hq1
      rw [hqi, Function.comp_apply, hπ1]
    · have hq2 : 2 ≤ q.val := by
        have h0 : q.val ≠ 0 := hq0
        have h1 : q.val ≠ 1 := hq1
        omega
      simp only [γ, Function.comp_apply]
      exact congrArg Fin.val (congrArg e (congrArg ⇑π (Fin.ext (Nat.sub_add_cancel hq2))))
  have h_eq_ak : OrientedMatroid.prependTwo (e a) k γ = Function.update e b k ∘ ⇑π := by
    ext q
    rw [OrientedMatroid.prependTwo_def]
    split_ifs with hq0 hq1
    · have hqi : q = i₀ := Fin.ext hq0
      rw [hqi, Function.comp_apply, hπ0, Function.update_of_ne hab]
    · have hqi : q = i₁ := Fin.ext hq1
      rw [hqi, Function.comp_apply, hπ1, Function.update_self]
    · have hqne : q ≠ i₁ := fun h ↦ hq1 (congrArg Fin.val h)
      have hπne : π q ≠ b := fun h ↦ hqne (π.injective (h.trans hπ1.symm))
      have hq2 : 2 ≤ q.val := by
        have h0 : q.val ≠ 0 := hq0
        have h1 : q.val ≠ 1 := hq1
        omega
      simp only [γ, Function.comp_apply, Function.update_of_ne hπne]
      exact congrArg Fin.val (congrArg e (congrArg ⇑π (Fin.ext (Nat.sub_add_cancel hq2))))
  have h_eq_al : OrientedMatroid.prependTwo (e a) l γ = Function.update e b l ∘ ⇑π := by
    ext q
    rw [OrientedMatroid.prependTwo_def]
    split_ifs with hq0 hq1
    · have hqi : q = i₀ := Fin.ext hq0
      rw [hqi, Function.comp_apply, hπ0, Function.update_of_ne hab]
    · have hqi : q = i₁ := Fin.ext hq1
      rw [hqi, Function.comp_apply, hπ1, Function.update_self]
    · have hqne : q ≠ i₁ := fun h ↦ hq1 (congrArg Fin.val h)
      have hπne : π q ≠ b := fun h ↦ hqne (π.injective (h.trans hπ1.symm))
      have hq2 : 2 ≤ q.val := by
        have h0 : q.val ≠ 0 := hq0
        have h1 : q.val ≠ 1 := hq1
        omega
      simp only [γ, Function.comp_apply, Function.update_of_ne hπne]
      exact congrArg Fin.val (congrArg e (congrArg ⇑π (Fin.ext (Nat.sub_add_cancel hq2))))
  have h_eq_bk : OrientedMatroid.prependTwo (e b) k γ = Function.update e a k ∘ ⇑π' := by
    ext q
    rw [OrientedMatroid.prependTwo_def]
    split_ifs with hq0 hq1
    · have hqi : q = i₀ := Fin.ext hq0
      rw [hqi, Function.comp_apply, hπ'0, Function.update_of_ne (Ne.symm hab)]
    · have hqi : q = i₁ := Fin.ext hq1
      rw [hqi, Function.comp_apply, hπ'1, Function.update_self]
    · have hqne0 : q ≠ i₀ := fun h ↦ hq0 (congrArg Fin.val h)
      have hqne1 : q ≠ i₁ := fun h ↦ hq1 (congrArg Fin.val h)
      have hπ'q : π' q = π q := by
        change π (Equiv.swap i₀ i₁ q) = π q
        rw [Equiv.swap_apply_of_ne_of_ne hqne0 hqne1]
      have hπne : π q ≠ a := fun h ↦ hqne1 (π'.injective ((hπ'q.trans h).trans hπ'1.symm))
      have hq2 : 2 ≤ q.val := by
        have h0 : q.val ≠ 0 := hq0
        have h1 : q.val ≠ 1 := hq1
        omega
      rw [Function.comp_apply, hπ'q, Function.update_of_ne hπne]
      dsimp only [γ]
      exact congrArg Fin.val (congrArg e (congrArg ⇑π (Fin.ext (Nat.sub_add_cancel hq2))))
  have h_eq_bl : OrientedMatroid.prependTwo (e b) l γ = Function.update e a l ∘ ⇑π' := by
    ext q
    rw [OrientedMatroid.prependTwo_def]
    split_ifs with hq0 hq1
    · have hqi : q = i₀ := Fin.ext hq0
      rw [hqi, Function.comp_apply, hπ'0, Function.update_of_ne (Ne.symm hab)]
    · have hqi : q = i₁ := Fin.ext hq1
      rw [hqi, Function.comp_apply, hπ'1, Function.update_self]
    · have hqne0 : q ≠ i₀ := fun h ↦ hq0 (congrArg Fin.val h)
      have hqne1 : q ≠ i₁ := fun h ↦ hq1 (congrArg Fin.val h)
      have hπ'q : π' q = π q := by
        change π (Equiv.swap i₀ i₁ q) = π q
        rw [Equiv.swap_apply_of_ne_of_ne hqne0 hqne1]
      have hπne : π q ≠ a := fun h ↦ hqne1 (π'.injective ((hπ'q.trans h).trans hπ'1.symm))
      have hq2 : 2 ≤ q.val := by
        have h0 : q.val ≠ 0 := hq0
        have h1 : q.val ≠ 1 := hq1
        omega
      rw [Function.comp_apply, hπ'q, Function.update_of_ne hπne]
      dsimp only [γ]
      exact congrArg Fin.val (congrArg e (congrArg ⇑π (Fin.ext (Nat.sub_add_cancel hq2))))
  have hkl_inj : Function.Injective (OrientedMatroid.prependTwo k l γ) := by
    intro p q hpq
    have hγ_mem : ∀ m : Fin (r - 2), γ m ∈ R := fun m ↦ Finset.orderEmbOfFin_mem R hR _
    have hγ_inj : Function.Injective γ := fun m₁ m₂ hm ↦ by
      have hinj := π.injective ((R.orderEmbOfFin hR).injective hm)
      ext; exact Nat.add_right_cancel (congrArg Fin.val hinj)
    rw [OrientedMatroid.prependTwo_def, OrientedMatroid.prependTwo_def] at hpq
    by_cases hp0 : p.val = 0
    · rw [dite_eq_left hp0] at hpq
      by_cases hq0 : q.val = 0
      · exact Fin.ext (hp0.trans hq0.symm)
      · rw [dite_eq_right hq0] at hpq
        by_cases hq1 : q.val = 1
        · rw [dite_eq_left hq1] at hpq; exact (hkl hpq).elim
        · rw [dite_eq_right hq1] at hpq; exact (hk (hpq ▸ hγ_mem _)).elim
    · rw [dite_eq_right hp0] at hpq
      by_cases hp1 : p.val = 1
      · rw [dite_eq_left hp1] at hpq
        by_cases hq0 : q.val = 0
        · rw [dite_eq_left hq0] at hpq; exact (hkl hpq.symm).elim
        · rw [dite_eq_right hq0] at hpq
          by_cases hq1 : q.val = 1
          · exact Fin.ext (hp1.trans hq1.symm)
          · rw [dite_eq_right hq1] at hpq; exact (hl (hpq ▸ hγ_mem _)).elim
      · rw [dite_eq_right hp1] at hpq
        by_cases hq0 : q.val = 0
        · rw [dite_eq_left hq0] at hpq; exact (hk (hpq.symm ▸ hγ_mem _)).elim
        · rw [dite_eq_right hq0] at hpq
          by_cases hq1 : q.val = 1
          · rw [dite_eq_left hq1] at hpq; exact (hl (hpq.symm ▸ hγ_mem _)).elim
          · rw [dite_eq_right hq1] at hpq
            have hm := hγ_inj hpq
            have hval := congrArg Fin.val hm
            have hp2 : 2 ≤ p.val := by omega
            have hq2 : 2 ≤ q.val := by omega
            have hsub : p.val - 2 = q.val - 2 := hval
            exact Fin.ext (by omega)
  have hkl_neR : Finset.univ.image (OrientedMatroid.prependTwo k l γ) ≠ R := by
    intro heq
    have hk_mem : k ∈ Finset.univ.image (OrientedMatroid.prependTwo k l γ) :=
      Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, OrientedMatroid.prependTwo_zero hr2 k l γ⟩
    exact hk (heq ▸ hk_mem)
  let D : (Fin n → Fin r → ℝ) → Fin n → Fin n → ℝ := fun M x y ↦
    ((configMatrix M).submatrix id (OrientedMatroid.prependTwo x y γ)).det
  have hpl_W : D W (e a) k * D W (e b) l =
      D W (e a) (e b) * D W k l + D W (e a) l * D W (e b) k :=
    OrientedMatroid.plucker_three_term_det hr2 (configMatrix W) (e a) (e b) k l γ
  have hpl_V : D V (e a) k * D V (e b) l =
      D V (e a) (e b) * D V k l + D V (e a) l * D V (e b) k :=
    OrientedMatroid.plucker_three_term_det hr2 (configMatrix V) (e a) (e b) k l γ
  have hne_det : ∀ {M : Fin n → Fin r → ℝ}, TauCeti.InGeneralPosition M →
      ∀ {f : Fin r → Fin n}, Function.Injective f →
        ((configMatrix M).submatrix id f).det ≠ 0 := by
    intro M hM f hf
    obtain ⟨hR', _, _, hdet⟩ := exists_perm_det_submatrix_eq_minorDet hf
    rw [hdet _]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
      ((inGeneralPosition_iff_minorDet_ne_zero _).mp hM _ hR')
  have hs_ak : SignType.sign (D W (e a) k) = SignType.sign (D V (e a) k) := by
    dsimp only [D]; rw [h_eq_ak, det_submatrix_comp_perm, det_submatrix_comp_perm, sign_mul,
      sign_mul, sign_det_submatrix_eq_of_minorSign_eq (injective_update_orderEmbOfFin hR b hk)
        fun hR' ↦ hmut.2.2.2 _ hR' (image_update_orderEmbOfFin_ne hR b hk)]
  have hs_al : SignType.sign (D W (e a) l) = SignType.sign (D V (e a) l) := by
    dsimp only [D]; rw [h_eq_al, det_submatrix_comp_perm, det_submatrix_comp_perm, sign_mul,
      sign_mul, sign_det_submatrix_eq_of_minorSign_eq (injective_update_orderEmbOfFin hR b hl)
        fun hR' ↦ hmut.2.2.2 _ hR' (image_update_orderEmbOfFin_ne hR b hl)]
  have hs_bk : SignType.sign (D W (e b) k) = SignType.sign (D V (e b) k) := by
    dsimp only [D]; rw [h_eq_bk, det_submatrix_comp_perm, det_submatrix_comp_perm, sign_mul,
      sign_mul, sign_det_submatrix_eq_of_minorSign_eq (injective_update_orderEmbOfFin hR a hk)
        fun hR' ↦ hmut.2.2.2 _ hR' (image_update_orderEmbOfFin_ne hR a hk)]
  have hs_bl : SignType.sign (D W (e b) l) = SignType.sign (D V (e b) l) := by
    dsimp only [D]; rw [h_eq_bl, det_submatrix_comp_perm, det_submatrix_comp_perm, sign_mul,
      sign_mul, sign_det_submatrix_eq_of_minorSign_eq (injective_update_orderEmbOfFin hR a hl)
        fun hR' ↦ hmut.2.2.2 _ hR' (image_update_orderEmbOfFin_ne hR a hl)]
  have hs_kl : SignType.sign (D W k l) = SignType.sign (D V k l) :=
    sign_det_submatrix_eq_of_minorSign_eq hkl_inj fun hR' ↦ hmut.2.2.2 _ hR' hkl_neR
  have hs_ab : SignType.sign (D W (e a) (e b)) = -SignType.sign (D V (e a) (e b)) := by
    dsimp only [D]
    rw [h_eq_base, det_submatrix_comp_perm, det_submatrix_comp_perm, sign_mul, sign_mul]
    have hRimg : Finset.univ.image e = R := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, e]
      exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ Finset.orderEmbOfFin_mem R hR q, fun hx ↦
        ⟨(R.orderIsoOfFin hR).symm ⟨x, hx⟩,
          congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨x, hx⟩)⟩⟩
    have hneg_e : SignType.sign ((configMatrix W).submatrix id e).det =
        -SignType.sign ((configMatrix V).submatrix id e).det := by
      refine sign_det_submatrix_neg_of_minorSign_neg (R.orderEmbOfFin hR).injective fun hR' ↦ ?_
      simp_rw [hRimg]
      exact hmut.2.2.1
    rw [hneg_e, mul_neg]
  have hne_W_ak : D W (e a) k ≠ 0 := by
    dsimp only [D]; rw [h_eq_ak]
    exact hne_det hmut.2.1 ((injective_update_orderEmbOfFin hR b hk).comp π.injective)
  have hne_W_bl : D W (e b) l ≠ 0 := by
    dsimp only [D]; rw [h_eq_bl]
    exact hne_det hmut.2.1 ((injective_update_orderEmbOfFin hR a hl).comp π'.injective)
  have hne_W_al : D W (e a) l ≠ 0 := by
    dsimp only [D]; rw [h_eq_al]
    exact hne_det hmut.2.1 ((injective_update_orderEmbOfFin hR b hl).comp π.injective)
  have hne_W_bk : D W (e b) k ≠ 0 := by
    dsimp only [D]; rw [h_eq_bk]
    exact hne_det hmut.2.1 ((injective_update_orderEmbOfFin hR a hk).comp π'.injective)
  have hsign_eq := sign_eq_of_plucker_pair hpl_W hpl_V
    (mul_ne_zero hne_W_ak hne_W_bl) (mul_ne_zero hne_W_al hne_W_bk)
    (by rw [sign_mul, sign_mul, hs_ak, hs_bl])
    (by rw [sign_mul, sign_mul, hs_al, hs_bk])
    (by rw [sign_mul, sign_mul, hs_ab, hs_kl, neg_mul])
  let sπ : SignType := SignType.sign ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign π' : ℝ))
  have hsπ_ne : sπ ≠ 0 := sign_ne_zero.mpr (mul_ne_zero
    (Int.cast_ne_zero.mpr (Units.ne_zero _)) (Int.cast_ne_zero.mpr (Units.ne_zero _)))
  have hs_LHS : SignType.sign (D W (e a) k * D W (e b) l) =
      sπ * (SignType.sign (cramerCoeff W R hR b k) * SignType.sign (cramerCoeff W R hR a l)) := by
    have h1 : D W (e a) k * D W (e b) l =
        ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign π' : ℝ)) *
          (((OrientedMatroid.orderedSubmatrix (configMatrix W) R hR).updateCol b (W k)).det *
            ((OrientedMatroid.orderedSubmatrix (configMatrix W) R hR).updateCol a (W l)).det) := by
      dsimp only [D]
      rw [h_eq_ak, h_eq_bl, det_submatrix_comp_perm, det_submatrix_comp_perm,
        updateCol_orderedSubmatrix_eq_submatrix, updateCol_orderedSubmatrix_eq_submatrix]
      ring
    have hdetW : minorDet W R hR ≠ 0 := (inGeneralPosition_iff_minorDet_ne_zero W).mp hmut.2.1 R hR
    have hsq : SignType.sign (minorDet W R hR) * SignType.sign (minorDet W R hR) = 1 :=
      sign_sq_eq_one (sign_ne_zero.mpr hdetW)
    rw [h1, sign_mul]
    dsimp only [sπ]
    congr 1
    rw [sign_mul, cramerCoeff, cramerCoeff, sign_div_real, sign_div_real]
    exact signType_mul_cancel_sq hsq
  have hs_RHS : SignType.sign (D W (e a) l * D W (e b) k) =
      sπ * (SignType.sign (cramerCoeff W R hR b l) * SignType.sign (cramerCoeff W R hR a k)) := by
    have h1 : D W (e a) l * D W (e b) k =
        ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign π' : ℝ)) *
          (((OrientedMatroid.orderedSubmatrix (configMatrix W) R hR).updateCol b (W l)).det *
            ((OrientedMatroid.orderedSubmatrix (configMatrix W) R hR).updateCol a (W k)).det) := by
      dsimp only [D]
      rw [h_eq_al, h_eq_bk, det_submatrix_comp_perm, det_submatrix_comp_perm,
        updateCol_orderedSubmatrix_eq_submatrix, updateCol_orderedSubmatrix_eq_submatrix]
      ring
    have hdetW : minorDet W R hR ≠ 0 := (inGeneralPosition_iff_minorDet_ne_zero W).mp hmut.2.1 R hR
    have hsq : SignType.sign (minorDet W R hR) * SignType.sign (minorDet W R hR) = 1 :=
      sign_sq_eq_one (sign_ne_zero.mpr hdetW)
    rw [h1, sign_mul]
    dsimp only [sπ]
    congr 1
    rw [sign_mul, cramerCoeff, cramerCoeff, sign_div_real, sign_div_real]
    exact signType_mul_cancel_sq hsq
  rw [hs_LHS, hs_RHS] at hsign_eq
  have hmul := congrArg (sπ * ·) hsign_eq
  simp only [← mul_assoc, sign_sq_eq_one hsπ_ne, one_mul] at hmul
  simpa [mul_comm] using hmul

lemma sign_sum_of_same_sign {ι : Type*} (s : Finset ι) {f : ι → ℝ} {ε : SignType}
    (hε : ε ≠ 0) (hf : ∀ x ∈ s, f x = 0 ∨ SignType.sign (f x) = ε)
    (hne : ∃ x ∈ s, f x ≠ 0) :
    SignType.sign (∑ x ∈ s, f x) = ε := by
  cases hε_val : ε with
  | zero => exact (hε hε_val).elim
  | pos =>
    have hnn : ∀ x ∈ s, 0 ≤ f x := fun x hx ↦ by
      rcases hf x hx with hz | hs
      · rw [hz]
      · rw [hε_val] at hs; exact le_of_lt (sign_eq_one_iff.mp hs)
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
    have hpos : 0 < f x₀ := by
      rcases hf x₀ hx₀ with hz | hs
      · exact (hx₀_ne hz).elim
      · rw [hε_val] at hs; exact sign_eq_one_iff.mp hs
    exact sign_pos (Finset.sum_pos' hnn ⟨x₀, hx₀, hpos⟩)
  | neg =>
    have hnp : ∀ x ∈ s, 0 ≤ -f x := fun x hx ↦ by
      rcases hf x hx with hz | hs
      · rw [hz, neg_zero]
      · rw [hε_val] at hs; linarith [sign_eq_neg_one_iff.mp hs]
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
    have hpos : 0 < -f x₀ := by
      rcases hf x₀ hx₀ with hz | hs
      · exact (hx₀_ne hz).elim
      · rw [hε_val] at hs; linarith [sign_eq_neg_one_iff.mp hs]
    have hsum : 0 < ∑ x ∈ s, -f x := Finset.sum_pos' hnp ⟨x₀, hx₀, hpos⟩
    rw [Finset.sum_neg_distrib] at hsum
    exact sign_neg (by linarith)

private def signReal (s : SignType) : ℝ :=
  match s with
  | 0 => 0
  | 1 => 1
  | -1 => -1

private lemma sign_signReal (s : SignType) : SignType.sign (signReal s) = s := by
  cases s <;> simp [signReal]

private lemma signReal_eq_zero_iff (s : SignType) : signReal s = 0 ↔ s = 0 := by
  cases s <;> simp [signReal]

private lemma mem_dissectionPatterns_of_simplicialCell_factored {n r : ℕ}
    {V : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    {R : Finset (Fin n)} (hR : R.card = r) {Z : Fin n → SignType} (hZ0 : ∀ i, Z i ≠ 0)
    (hfac : ∀ a : Fin r, ∀ k ∉ R,
      SignType.sign (cramerCoeff V R hR a k) = Z (R.orderEmbOfFin hR a) * Z k)
    {F : Fin n → SignType} (hcell : simplicialCellPred R Z F) :
    F ∈ dissectionPatterns V := by
  let N := OrientedMatroid.orderedSubmatrix (configMatrix V) R hR
  have hdet_ne : N.det ≠ 0 := by
    rw [det_orderedSubmatrix_configMatrix]
    exact (inGeneralPosition_iff_minorDet_ne_zero V).mp hV R hR
  have hunit : IsUnit Nᵀ.det :=
    isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hdet_ne)
  let t : Fin r → ℝ := fun a ↦ signReal (F (R.orderEmbOfFin hR a))
  let u : Fin r → ℝ := (Nᵀ)⁻¹ *ᵥ t
  have hNu : Nᵀ *ᵥ u = t := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hu_dot : ∀ a : Fin r, u ⬝ᵥ V (R.orderEmbOfFin hR a) = t a := fun a ↦ by
    have h1 := congrFun hNu a
    simpa [N, Matrix.mulVec, dotProduct_comm, OrientedMatroid.orderedSubmatrix_apply] using h1
  obtain ⟨i₀, hi₀R, hi₀_ne⟩ := hcell.2.1
  let a₀ : Fin r := (R.orderIsoOfFin hR).symm ⟨i₀, hi₀R⟩
  have ha₀_emb : R.orderEmbOfFin hR a₀ = i₀ :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨i₀, hi₀R⟩)
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have ht0 : t a₀ = 0 := by simpa [h0] using (hu_dot a₀).symm
    exact hi₀_ne (by rw [← ha₀_emb]; exact (signReal_eq_zero_iff _).mp ht0)
  refine (mem_dissectionPatterns_iff V F).mpr ⟨u, hu0, fun i ↦ ?_⟩
  by_cases hiR : i ∈ R
  · let a : Fin r := (R.orderIsoOfFin hR).symm ⟨i, hiR⟩
    have ha_emb : R.orderEmbOfFin hR a = i :=
      congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨i, hiR⟩)
    rw [← ha_emb, hu_dot a]
    exact (sign_signReal _).symm
  · have hVk := sum_cramerCoeff_smul hV hR i
    have hdot_k : u ⬝ᵥ V i = ∑ a : Fin r, cramerCoeff V R hR a i * t a := by
      conv_lhs => rw [← hVk]
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, hu_dot a, smul_eq_mul]
    rw [hcell.2.2 i hiR, hdot_k]
    symm
    refine sign_sum_of_same_sign Finset.univ (hZ0 i) (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · have ha_mem : R.orderEmbOfFin hR a ∈ R := Finset.orderEmbOfFin_mem R hR a
      rcases hcell.1 _ ha_mem with hFZ | hF0
      · right
        rw [sign_mul, hfac a i hiR, show SignType.sign (t a) = Z (R.orderEmbOfFin hR a) from by
          rw [← hFZ]; exact sign_signReal _]
        have hsq : Z (R.orderEmbOfFin hR a) * Z (R.orderEmbOfFin hR a) = 1 :=
          sign_sq_eq_one (hZ0 _)
        calc Z (R.orderEmbOfFin hR a) * Z i * Z (R.orderEmbOfFin hR a)
            = Z (R.orderEmbOfFin hR a) * (Z i * Z (R.orderEmbOfFin hR a)) := mul_assoc _ _ _
          _ = Z (R.orderEmbOfFin hR a) * (Z (R.orderEmbOfFin hR a) * Z i) := by
              rw [mul_comm (Z i) _]
          _ = (Z (R.orderEmbOfFin hR a) * Z (R.orderEmbOfFin hR a)) * Z i :=
              (mul_assoc _ _ _).symm
          _ = Z i := by rw [hsq, one_mul]
      · left; simp [t, hF0, signReal]
    · exact mul_ne_zero (cramerCoeff_ne_zero hV hR a₀ hiR)
        (fun h0 ↦ hi₀_ne (by rw [← ha₀_emb]; exact (signReal_eq_zero_iff _).mp h0))

lemma sign_cramerCoeff_of_isMutationCell {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {R : Finset (Fin n)} {hR : R.card = r} (hmut : IsSingleMutation V W R hR)
    {Y : Fin n → SignType} (hY : IsMutationCell V W R Y)
    (a : Fin r) {k : Fin n} (hk : k ∉ R) :
    SignType.sign (cramerCoeff W R hR a k) = Y (R.orderEmbOfFin hR a) * Y k ∧
      SignType.sign (cramerCoeff V R hR a k) = -(Y (R.orderEmbOfFin hR a) * Y k) := by
  let ia : Fin n := R.orderEmbOfFin hR a
  have hia_mem : ia ∈ R := Finset.orderEmbOfFin_mem R hR a
  let F : Fin n → SignType := fun i ↦ if i ∈ R then (if i = ia then Y ia else 0) else Y i
  have hF_mem : F ∈ dissectionPatterns W := by
    refine hY.2.1 F (fun i hi ↦ ?_) ⟨ia, hia_mem, ?_⟩
      (fun i hi ↦ by simp [F, hi])
    · by_cases hia : i = ia
      · subst hia; simp [F, hi]
      · simp [F, hi, hia]
    · simp [F, hia_mem, hY.1 ia]
  obtain ⟨u, _, hFu⟩ := (mem_dissectionPatterns_iff W F).mp hF_mem
  have hWk := sum_cramerCoeff_smul hmut.2.1 hR k
  have hdot_k : u ⬝ᵥ W k = cramerCoeff W R hR a k * (u ⬝ᵥ W ia) := by
    conv_lhs => rw [← hWk]
    rw [dotProduct_sum]
    calc ∑ b : Fin r, u ⬝ᵥ (cramerCoeff W R hR b k • W (R.orderEmbOfFin hR b))
        = ∑ b : Fin r, if b = a then cramerCoeff W R hR a k * (u ⬝ᵥ W ia) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul]
          by_cases hba : b = a
          · subst hba; simp [ia]
          · have hne_idx : R.orderEmbOfFin hR b ≠ ia :=
              fun h ↦ hba ((R.orderEmbOfFin hR).injective h)
            have hFb : F (R.orderEmbOfFin hR b) = 0 := by
              simp [F, Finset.orderEmbOfFin_mem R hR b, hne_idx]
            have hu0 : u ⬝ᵥ W (R.orderEmbOfFin hR b) = 0 :=
              sign_eq_zero_iff.mp ((hFu _).symm.trans hFb)
            simp [hba, hu0]
      _ = cramerCoeff W R hR a k * (u ⬝ᵥ W ia) := by simp
  have hsign_k : Y k = SignType.sign (cramerCoeff W R hR a k) * Y ia := by
    have hFk : F k = Y k := by simp [F, hk]
    have hFia : F ia = Y ia := by simp [F, hia_mem]
    rw [← hFk, hFu k, hdot_k, sign_mul, ← hFu ia, hFia]
  have hW_eq : SignType.sign (cramerCoeff W R hR a k) = Y ia * Y k := by
    have hmul := congrArg (· * Y ia) hsign_k
    have hsq : Y ia * Y ia = 1 := sign_sq_eq_one (hY.1 ia)
    calc SignType.sign (cramerCoeff W R hR a k)
        = SignType.sign (cramerCoeff W R hR a k) * (Y ia * Y ia) := by rw [hsq, mul_one]
      _ = (SignType.sign (cramerCoeff W R hR a k) * Y ia) * Y ia := (mul_assoc _ _ _).symm
      _ = Y k * Y ia := hmul.symm
      _ = Y ia * Y k := mul_comm _ _
  refine ⟨hW_eq, ?_⟩
  rw [sign_cramerCoeff_eq_neg_of_isSingleMutation hmut.symm a hk, hW_eq]

/-- Every single mutation `IsSingleMutation V W R hR` (`1 ≤ r ≤ n`) admits a mutation cell `Y`
satisfying `IsMutationCell V W R Y`. -/
theorem exists_isMutationCell {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V W R hR) :
    ∃ Y : Fin n → SignType, IsMutationCell V W R Y := by
  classical
  rcases eq_or_lt_of_le hrn with rfl | hr_lt
  · refine ⟨fun _ ↦ 1, fun _ ↦ by simp, fun F _ ⟨i, _, hi⟩ _ ↦ ?_,
        fun F _ ⟨i, _, hi⟩ _ ↦ ?_⟩
    · exact (mem_dissectionPatterns_of_card_eq hmut.2.1 F).mpr (Function.ne_iff.mpr ⟨i, hi⟩)
    · exact (mem_dissectionPatterns_of_card_eq hmut.1 F).mpr (Function.ne_iff.mpr ⟨i, hi⟩)
  · have hRc_ne : Rᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hR]; omega
    obtain ⟨k₀, hk₀c⟩ := hRc_ne
    have hk₀ : k₀ ∉ R := Finset.mem_compl.mp hk₀c
    let a₀ : Fin r := ⟨0, hr⟩
    let σ : Fin r → SignType := fun a ↦ SignType.sign (cramerCoeff W R hR a k₀)
    let η : Fin n → SignType := fun k ↦
      if k ∈ R then 1 else σ a₀ * SignType.sign (cramerCoeff W R hR a₀ k)
    let Y : Fin n → SignType := fun i ↦
      if hi : i ∈ R then σ ((R.orderIsoOfFin hR).symm ⟨i, hi⟩) else η i
    have hY0 : ∀ i : Fin n, Y i ≠ 0 := fun i ↦ by
      by_cases hi : i ∈ R
      · simp only [Y, hi, ↓reduceDIte]
        exact sign_ne_zero.mpr (cramerCoeff_ne_zero hmut.2.1 hR _ hk₀)
      · simp only [Y, hi, ↓reduceDIte, η, ↓reduceIte]
        exact mul_ne_zero (sign_ne_zero.mpr (cramerCoeff_ne_zero hmut.2.1 hR a₀ hk₀))
          (sign_ne_zero.mpr (cramerCoeff_ne_zero hmut.2.1 hR a₀ hi))
    have hfacW : ∀ a : Fin r, ∀ k ∉ R,
        SignType.sign (cramerCoeff W R hR a k) = Y (R.orderEmbOfFin hR a) * Y k := by
      intro a k hk
      have ha_mem : R.orderEmbOfFin hR a ∈ R := Finset.orderEmbOfFin_mem R hR a
      have hYa : Y (R.orderEmbOfFin hR a) = σ a := by
        simp only [Y, ha_mem, ↓reduceDIte]
        congr 1
        exact (R.orderIsoOfFin hR).symm_apply_apply a
      have hYk : Y k = σ a₀ * SignType.sign (cramerCoeff W R hR a₀ k) := by
        simp [Y, hk, η]
      have hcross := cramerCoeff_sign_cross_eq hr hmut a a₀ hk hk₀
      have hsq : σ a₀ * σ a₀ = 1 :=
        sign_sq_eq_one (sign_ne_zero.mpr (cramerCoeff_ne_zero hmut.2.1 hR a₀ hk₀))
      rw [hYa, hYk]
      calc SignType.sign (cramerCoeff W R hR a k)
          = (σ a₀ * σ a₀) * SignType.sign (cramerCoeff W R hR a k) := by rw [hsq, one_mul]
        _ = σ a₀ * (SignType.sign (cramerCoeff W R hR a k) * σ a₀) := by
              dsimp only [σ]; ac_rfl
        _ = σ a₀ * (σ a * SignType.sign (cramerCoeff W R hR a₀ k)) := by
              dsimp only [σ]; rw [← hcross]
        _ = σ a * (σ a₀ * SignType.sign (cramerCoeff W R hR a₀ k)) := by ac_rfl
    have hfacV : ∀ a : Fin r, ∀ k ∉ R,
        SignType.sign (cramerCoeff V R hR a k) =
          flipOn R Y (R.orderEmbOfFin hR a) * flipOn R Y k := by
      intro a k hk
      rw [sign_cramerCoeff_eq_neg_of_isSingleMutation hmut.symm a hk, hfacW a k hk]
      simp [Finset.orderEmbOfFin_mem R hR a, hk, neg_mul]
    have hflip0 : ∀ i, flipOn R Y i ≠ 0 := fun i ↦ by
      by_cases hi : i ∈ R <;> simp [hi, hY0 i]
    refine ⟨Y, hY0, fun F h1 h2 h3 ↦ ?_, fun F h1 h2 h3 ↦ ?_⟩
    · exact mem_dissectionPatterns_of_simplicialCell_factored hmut.2.1 hR hY0
        hfacW ⟨h1, h2, h3⟩
    · exact mem_dissectionPatterns_of_simplicialCell_factored hmut.1 hR hflip0
        hfacV ⟨fun i hi ↦ by simpa [hi] using h1 i hi, h2, fun i hi ↦ by simpa [hi] using h3 i hi⟩

end MutationCellExistence

end Papers.arxiv_2504_07752
end
