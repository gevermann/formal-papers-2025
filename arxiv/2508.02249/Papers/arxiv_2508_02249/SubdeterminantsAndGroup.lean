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

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2508_02249.Defs

/-!
# Subdeterminants of $A B^{-1}$

This module formalizes Lemma `\label{lemma_submatrix_determinants}` in Section 3 of Kuhlmann and
Weismantel (`arXiv:2508.02249v4`), establishing
the determinant identity for submatrices and single entries of $A B^{-1}$ over arbitrary fields
and over $\mathbb{Z}/\mathbb{Q}$, together with the $[-1, 1]^{m \times n}$ entrywise bound when
$A$ is $\Delta$-modular and $|\det B| = \Delta$.

## Main declarations

- `Papers.arxiv_2508_02249.updateRowIdx`: row-index replacement map substituting selected row
  positions `cJ t` of `rB` by `rI t`.
- `Papers.arxiv_2508_02249.det_submatrix_mul_inv_eq_div_field`,
  `Papers.arxiv_2508_02249.entry_mul_inv_eq_field`: general field versions of the determinant
  and single-entry formulas for $A B^{-1}$.
- `Papers.arxiv_2508_02249.det_submatrix_mul_inv_eq_div`,
  `Papers.arxiv_2508_02249.abs_det_updateRows_mul_inv`,
  `Papers.arxiv_2508_02249.entry_mul_inv_eq`,
  `Papers.arxiv_2508_02249.abs_entry_mul_inv_eq`: exact and absolute-value determinant
  identities for integer matrices $A \in \mathbb{Z}^{m \times n}$ over $\mathbb{Q}$.
- `Papers.arxiv_2508_02249.lemma_submatrix_determinants`,
  `Papers.arxiv_2508_02249.abs_entry_mul_inv_le_one`: Lemma `\label{lemma_submatrix_determinants}`
  for $I \subseteq [m]$ with $|I| = n$ and the resulting $[-1, 1]^{m \times n}$ bound when $A$
  is $\Delta$-modular and $|\det A_I| = \Delta$.

## Source correspondence

Corresponds to Lemma `\label{lemma_submatrix_determinants}` in Section 3 of `shortest_vector.tex`
(`arXiv:2508.02249v4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Row replacement and submatrix determinants of $A B^{-1}$ -/

/-- Replaces each position `cJ t` of a base row selection `rB : Fin n → Fin m` by the replacement
row index `rI t`, leaving every position outside the range of `cJ` equal to `rB j`. -/
def updateRowIdx {m n k : ℕ} (rB : Fin n → Fin m) (cJ : Fin k → Fin n) (rI : Fin k → Fin m) :
    Fin n → Fin m :=
  fun j ↦
    if h : ∃ t : Fin k, cJ t = j then
      rI (Fin.find (fun t : Fin k ↦ cJ t = j) h)
    else
      rB j

/-- Definitional unfolding of `updateRowIdx`. -/
lemma updateRowIdx_def {m n k : ℕ} (rB : Fin n → Fin m) (cJ : Fin k → Fin n)
    (rI : Fin k → Fin m) (j : Fin n) :
    updateRowIdx rB cJ rI j =
      if h : ∃ t : Fin k, cJ t = j then
        rI (Fin.find (fun t : Fin k ↦ cJ t = j) h)
      else
        rB j := by
  rfl

/-- At an index `cJ t` in the range of an injective `cJ`, `updateRowIdx rB cJ rI` evaluates to
`rI t`. -/
lemma updateRowIdx_apply_eq {m n k : ℕ} (rB : Fin n → Fin m) {cJ : Fin k → Fin n}
    (hcJ : Function.Injective cJ) (rI : Fin k → Fin m) (t : Fin k) :
    updateRowIdx rB cJ rI (cJ t) = rI t := by
  rw [updateRowIdx_def]
  split_ifs with hex
  · congr 1
    exact hcJ (Fin.find_spec (p := fun s : Fin k ↦ cJ s = cJ t) hex)
  · exact absurd ⟨t, rfl⟩ hex

/-- Outside the range of `cJ`, `updateRowIdx rB cJ rI` agrees with `rB`. -/
lemma updateRowIdx_apply_of_not_mem {m n k : ℕ} (rB : Fin n → Fin m) (cJ : Fin k → Fin n)
    (rI : Fin k → Fin m) {j : Fin n} (hj : ∀ t : Fin k, cJ t ≠ j) :
    updateRowIdx rB cJ rI j = rB j := by
  rw [updateRowIdx_def]
  split_ifs with hex
  · rcases hex with ⟨t, ht⟩
    exact absurd ht (hj t)
  · rfl

/-- Equivalence decomposing `Fin n` into the range of an injective `cJ : Fin k → Fin n` and its
complement `{j : Fin n // ∀ t : Fin k, cJ t ≠ j}`. -/
private def splitRangeEquiv {n k : ℕ} (cJ : Fin k → Fin n) (hcJ : Function.Injective cJ) :
    Fin k ⊕ {j : Fin n // ∀ t : Fin k, cJ t ≠ j} ≃ Fin n where
  toFun := Sum.elim cJ Subtype.val
  invFun j :=
    if h : ∃ t : Fin k, cJ t = j then
      Sum.inl (Fin.find (fun t : Fin k ↦ cJ t = j) h)
    else
      Sum.inr ⟨j, fun t ht ↦ h ⟨t, ht⟩⟩
  left_inv x := by
    cases x with
    | inl t =>
      dsimp only [Sum.elim_inl]
      split_ifs with hex
      · congr 1
        exact hcJ (Fin.find_spec (p := fun s : Fin k ↦ cJ s = cJ t) hex)
      · exact absurd ⟨t, rfl⟩ hex
    | inr j =>
      dsimp only [Sum.elim_inr]
      split_ifs with hex
      · rcases hex with ⟨s, hs⟩
        exact absurd hs (j.2 s)
      · rfl
  right_inv j := by
    dsimp only
    split_ifs with h
    · exact Fin.find_spec (p := fun t : Fin k ↦ cJ t = j) h
    · rfl

/-- General field version of the determinant identity for a square submatrix of $A B^{-1}$:
replacing the rows of `B = A.submatrix rB id` indexed by an injective `cJ : Fin k → Fin n` with
the rows `rI : Fin k → Fin m` of `A` gives
$\det((A B^{-1})_{rI, cJ}) = \det(A_{\mathrm{updateRowIdx}(r_B, c_J, r_I)}) / \det B$. -/
theorem det_submatrix_mul_inv_eq_div_field {m n k : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (rB : Fin n → Fin m) (hB : (A.submatrix rB id).det ≠ 0)
    (rI : Fin k → Fin m) (cJ : Fin k → Fin n) (hcJ : Function.Injective cJ) :
    ((A * (A.submatrix rB id)⁻¹).submatrix rI cJ).det =
      (A.submatrix (updateRowIdx rB cJ rI) id).det / (A.submatrix rB id).det := by
  let B : Matrix (Fin n) (Fin n) K := A.submatrix rB id
  let P : Matrix (Fin n) (Fin n) K := A.submatrix (updateRowIdx rB cJ rI) id
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
  have hP_entry : ∀ (j l : Fin n),
      (P * B⁻¹) j l = (A * B⁻¹) (updateRowIdx rB cJ rI j) l := fun j l ↦ by
    simp [P, Matrix.mul_apply]
  have hB_entry : ∀ (j l : Fin n), (A * B⁻¹) (rB j) l = (1 : Matrix (Fin n) (Fin n) K) j l := by
    intro j l
    have hmul := congrFun (congrFun hBBinv j) l
    simpa [B, Matrix.mul_apply] using hmul
  let e := splitRangeEquiv cJ hcJ
  let S := {j : Fin n // ∀ t : Fin k, cJ t ≠ j}
  have hblock : (P * B⁻¹).submatrix e e =
      Matrix.fromBlocks ((A * B⁻¹).submatrix rI cJ)
        ((A * B⁻¹).submatrix rI (Subtype.val : S → Fin n))
        (0 : Matrix S (Fin k) K)
        (1 : Matrix S S K) := by
    ext x y
    cases x with
    | inl t₁ =>
      cases y with
      | inl t₂ =>
        simp [e, splitRangeEquiv, hP_entry, updateRowIdx_apply_eq rB hcJ rI t₁]
      | inr j₂ =>
        simp [e, splitRangeEquiv, hP_entry, updateRowIdx_apply_eq rB hcJ rI t₁]
    | inr j₁ =>
      cases y with
      | inl t₂ =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e,
          splitRangeEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hP_entry,
          updateRowIdx_apply_of_not_mem rB cJ rI j₁.2, hB_entry]
        exact Matrix.one_apply_ne (Ne.symm (j₁.2 t₂))
      | inr j₂ =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, splitRangeEquiv,
          Equiv.coe_fn_mk, Sum.elim_inr, hP_entry,
          updateRowIdx_apply_of_not_mem rB cJ rI j₁.2, hB_entry]
        by_cases hjj : j₁ = j₂
        · subst hjj; simp
        · have hne : j₁.1 ≠ j₂.1 := fun hval ↦ hjj (Subtype.ext hval)
          rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hjj]
  have hdet_sub : ((A * B⁻¹).submatrix rI cJ).det = (P * B⁻¹).det := by
    calc
      ((A * B⁻¹).submatrix rI cJ).det
        = ((A * B⁻¹).submatrix rI cJ).det * (1 : Matrix S S K).det := by
          rw [Matrix.det_one, mul_one]
      _ = ((P * B⁻¹).submatrix e e).det := by
          rw [hblock, Matrix.det_fromBlocks_zero₂₁]
      _ = (P * B⁻¹).det := Matrix.det_submatrix_equiv_self e (P * B⁻¹)
  change ((A * B⁻¹).submatrix rI cJ).det = P.det / B.det
  rw [hdet_sub, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]

/-- Single-entry formula over an arbitrary field `K`:
$(A B^{-1})_{i, j} = \det(B\text{ with row }j\text{ replaced by }A_i) / \det B$. -/
theorem entry_mul_inv_eq_field {m n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (rB : Fin n → Fin m) (hB : (A.submatrix rB id).det ≠ 0)
    (i : Fin m) (j : Fin n) :
    (A * (A.submatrix rB id)⁻¹) i j =
      ((A.submatrix rB id).updateRow j (A i)).det / (A.submatrix rB id).det := by
  have hcJ : Function.Injective (![j] : Fin 1 → Fin n) := fun a b _ ↦ Subsingleton.elim a b
  have h1 := det_submatrix_mul_inv_eq_div_field A rB hB ![i] ![j] hcJ
  have hlhs : ((A * (A.submatrix rB id)⁻¹).submatrix ![i] ![j]).det =
      (A * (A.submatrix rB id)⁻¹) i j := by
    rw [Matrix.det_fin_one]
    simp
  have hmat : A.submatrix (updateRowIdx rB ![j] ![i]) id =
      (A.submatrix rB id).updateRow j (A i) := by
    ext r c
    by_cases hr : r = j
    · subst hr
      have hupd := updateRowIdx_apply_eq rB hcJ ![i] (0 : Fin 1)
      simp only [Matrix.cons_val_zero] at hupd
      simp [Matrix.updateRow_self, hupd]
    · have hnot : ∀ t : Fin 1, (![j] : Fin 1 → Fin n) t ≠ r := fun t ↦ by
        fin_cases t
        exact Ne.symm hr
      rw [Matrix.submatrix_apply, id_eq, updateRowIdx_apply_of_not_mem rB ![j] ![i] hnot,
        Matrix.updateRow_ne hr]
      rfl
  rw [hlhs, hmat] at h1
  exact h1

/-- Exact signed determinant formula for a submatrix of $A B^{-1}$ with integer matrix $A$. -/
theorem det_submatrix_mul_inv_eq_div {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rB : Fin n → Fin m) (hB : (A.submatrix rB id).det ≠ 0)
    (rI : Fin k → Fin m) (cJ : Fin k → Fin n) (hcJ : Function.Injective cJ) :
    (((A.map (Int.cast : ℤ → ℚ)) * ((A.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹).submatrix
        rI cJ).det =
      ((A.submatrix (updateRowIdx rB cJ rI) id).det : ℚ) /
        ((A.submatrix rB id).det : ℚ) := by
  let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hB_q : (Aq.submatrix rB id).det ≠ 0 := by
    have hcast : (Aq.submatrix rB id).det = ((A.submatrix rB id).det : ℚ) := by
      have hsub : Aq.submatrix rB id = (A.submatrix rB id).map (Int.castRingHom ℚ) := by
        ext i j; rfl
      rw [hsub]
      exact ((Int.castRingHom ℚ).map_det (A.submatrix rB id)).symm
    rw [hcast]
    exact Int.cast_ne_zero.mpr hB
  have h := det_submatrix_mul_inv_eq_div_field Aq rB hB_q rI cJ hcJ
  have hsubB : Aq.submatrix rB id = (A.submatrix rB id).map (Int.cast : ℤ → ℚ) := by
    ext i j; rfl
  have hsubP : Aq.submatrix (updateRowIdx rB cJ rI) id =
      (A.submatrix (updateRowIdx rB cJ rI) id).map (Int.castRingHom ℚ) := by
    ext i j; rfl
  have hdetB : (Aq.submatrix rB id).det = ((A.submatrix rB id).det : ℚ) := by
    rw [hsubB]
    exact ((Int.castRingHom ℚ).map_det (A.submatrix rB id)).symm
  have hdetP : (Aq.submatrix (updateRowIdx rB cJ rI) id).det =
      ((A.submatrix (updateRowIdx rB cJ rI) id).det : ℚ) := by
    rw [hsubP]
    exact ((Int.castRingHom ℚ).map_det (A.submatrix (updateRowIdx rB cJ rI) id)).symm
  rw [hdetB, hdetP] at h
  simpa [Aq, hsubB] using h

/-- Row-replacement absolute-value determinant identity for submatrices of $A B^{-1}$. -/
theorem abs_det_updateRows_mul_inv {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rB : Fin n → Fin m) (hB : (A.submatrix rB id).det ≠ 0)
    (rI : Fin k → Fin m) (cJ : Fin k → Fin n) (hcJ : Function.Injective cJ) :
    |(((A.map (Int.cast : ℤ → ℚ)) * ((A.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹).submatrix
        rI cJ).det| =
      |((A.submatrix (updateRowIdx rB cJ rI) id).det : ℚ)| /
        |((A.submatrix rB id).det : ℚ)| := by
  rw [det_submatrix_mul_inv_eq_div A rB hB rI cJ hcJ, abs_div]

/-- Exact $1 \times 1$ specialization:
$(A B^{-1})_{i, j} = \det(B\text{ with row }j\text{ replaced by }A_i) / \det B$. -/
theorem entry_mul_inv_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rB : Fin n → Fin m) (hB : (A.submatrix rB id).det ≠ 0) (i : Fin m) (j : Fin n) :
    ((A.map (Int.cast : ℤ → ℚ)) * ((A.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹) i j =
      (((A.submatrix rB id).updateRow j (A i)).det : ℚ) / ((A.submatrix rB id).det : ℚ) := by
  let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hB_q : (Aq.submatrix rB id).det ≠ 0 := by
    have hcast : (Aq.submatrix rB id).det = ((A.submatrix rB id).det : ℚ) := by
      have hsub : Aq.submatrix rB id = (A.submatrix rB id).map (Int.castRingHom ℚ) := by
        ext r c; rfl
      rw [hsub]
      exact ((Int.castRingHom ℚ).map_det (A.submatrix rB id)).symm
    rw [hcast]
    exact Int.cast_ne_zero.mpr hB
  have h := entry_mul_inv_eq_field Aq rB hB_q i j
  have hsubB : Aq.submatrix rB id = (A.submatrix rB id).map (Int.cast : ℤ → ℚ) := by
    ext r c; rfl
  have hupd : (Aq.submatrix rB id).updateRow j (Aq i) =
      ((A.submatrix rB id).updateRow j (A i)).map (Int.castRingHom ℚ) := by
    ext r c
    by_cases hr : r = j
    · subst hr; simp [Aq]
    · simp [hr, Aq]
  have hdetB : (Aq.submatrix rB id).det = ((A.submatrix rB id).det : ℚ) := by
    rw [hsubB]
    exact ((Int.castRingHom ℚ).map_det (A.submatrix rB id)).symm
  have hdetUpd : ((Aq.submatrix rB id).updateRow j (Aq i)).det =
      (((A.submatrix rB id).updateRow j (A i)).det : ℚ) := by
    rw [hupd]
    exact ((Int.castRingHom ℚ).map_det ((A.submatrix rB id).updateRow j (A i))).symm
  rw [hdetB, hdetUpd] at h
  simpa [Aq, hsubB] using h

/-- Absolute-value $1 \times 1$ formula:
$|(A B^{-1})_{i, j}| = |\det(B\text{ with row }j\text{ replaced by }A_i)| / |\det B|$. -/
theorem abs_entry_mul_inv_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rB : Fin n → Fin m) (hB : (A.submatrix rB id).det ≠ 0) (i : Fin m) (j : Fin n) :
    |((A.map (Int.cast : ℤ → ℚ)) * ((A.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹) i j| =
      |(((A.submatrix rB id).updateRow j (A i)).det : ℚ)| / |((A.submatrix rB id).det : ℚ)| := by
  rw [entry_mul_inv_eq A rB hB i j, abs_div]

/-- Entrywise bound: when $A$ is $\Delta$-modular and $|\det B| = \Delta$, every entry of
$A B^{-1}$ satisfies $|(A B^{-1})_{i, j}| \le 1$. -/
theorem abs_entry_mul_inv_le_one {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) {rB : Fin n → Fin m}
    (hB : (A.submatrix rB id).det.natAbs = Δ) (i : Fin m) (j : Fin n) :
    |((A.map (Int.cast : ℤ → ℚ)) * ((A.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹) i j| ≤ 1 := by
  have hΔ_pos : 0 < Δ := hA.one_le
  have hB_ne : (A.submatrix rB id).det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hB
    omega
  rw [abs_entry_mul_inv_eq A rB hB_ne i j]
  have hmat : (A.submatrix rB id).updateRow j (A i) = A.submatrix (Function.update rB j i) id := by
    ext r c
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp [hr]
  rw [hmat]
  have hnum_le : |((A.submatrix (Function.update rB j i) id).det : ℚ)| ≤ (Δ : ℚ) := by
    have hle : (A.submatrix (Function.update rB j i) id).det.natAbs ≤ Δ :=
      (isDeltaModular_iff.mp hA).2.1 (Function.update rB j i)
    have habs : |((A.submatrix (Function.update rB j i) id).det : ℚ)| =
        ((A.submatrix (Function.update rB j i) id).det.natAbs : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs]
    exact_mod_cast hle
  have hden_eq : |((A.submatrix rB id).det : ℚ)| = (Δ : ℚ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, hB]
  have hΔ_pos_q : (0 : ℚ) < (Δ : ℚ) := by exact_mod_cast hΔ_pos
  rw [hden_eq]
  exact (div_le_one hΔ_pos_q).mpr hnum_le

/-- **Lemma `\label{lemma_submatrix_determinants}`** (`arXiv:2508.02249v4`, Section 3):
Let $A \in \mathbb{Z}^{m \times n}$ have full column rank, $I \subseteq [m]$ with $|I| = n$ and
$\det A_I \ne 0$ (where $A_I$ orders the rows $i_1 < \cdots < i_n$ of $I$). Then for every
$i \in [m]$ and $j \in [n]$,
$$|(A A_I^{-1})_{i, j}| =
  \frac{|\det(a_{i_1}, \ldots, a_{i_{j-1}}, a_i, a_{i_{j+1}}, \ldots, a_{i_n})|}{|\det A_I|}.$$
Moreover, if $A$ is $\Delta$-modular and $|\det A_I| = \Delta$, then
$A A_I^{-1} \in [-1, 1]^{m \times n}$. -/
theorem lemma_submatrix_determinants {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (_hA : HasFullColRank A) {I : Finset (Fin m)} (hI : I.card = n)
    (hAI : (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det ≠ 0) :
    let rI : Fin n → Fin m := fun t ↦ (I.orderIsoOfFin hI t).1
    let B : Matrix (Fin n) (Fin n) ℤ := A.submatrix rI id
    let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
    let Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
    (∀ (i : Fin m) (j : Fin n),
      |(Aq * Bq⁻¹) i j| =
        |((A.submatrix (Function.update rI j i) id).det : ℚ)| / |(B.det : ℚ)|) ∧
    (∀ Δ : ℕ, IsDeltaModular Δ A → B.det.natAbs = Δ →
      ∀ (i : Fin m) (j : Fin n), -(1 : ℚ) ≤ (Aq * Bq⁻¹) i j ∧ (Aq * Bq⁻¹) i j ≤ 1) := by
  intro rI B Aq Bq
  refine ⟨fun i j ↦ ?_, fun Δ hA_mod hB_det i j ↦ ?_⟩
  · have hmat : B.updateRow j (A i) = A.submatrix (Function.update rI j i) id := by
      ext r c
      by_cases hr : r = j
      · subst hr; simp [B, Matrix.updateRow_self]
      · simp [B, hr]
    rw [abs_entry_mul_inv_eq A rI hAI i j, hmat]
  · exact abs_le.mp (abs_entry_mul_inv_le_one hA_mod hB_det i j)

end Papers.arxiv_2508_02249
