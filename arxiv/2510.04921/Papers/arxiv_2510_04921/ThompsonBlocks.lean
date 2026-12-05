module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.ThompsonCompanion

/-!
# Block Merging Lemmas for Thompson's Commutator Theorem over `𝔽₂`

This module proves the two block-merging lemmas needed to assemble Thompson's commutator theorem
over `𝔽₂`:
* `matIsCommutator_Ca_oplus_X_add_one_pow`: `C(X² + 1) ⊕ C((X + 1)^a)` is a commutator for `a ≥ 2`.
* `companion_mul_conj_fromBlocks`: CRT companion merging for coprime monic polynomials.
-/

public section

namespace Papers.arxiv_2510_04921

open Polynomial Matrix

/-! ### Permutation matrices and disjoint-transvection involutions -/

/-- Permutation matrix `(i, j) ↦ 1` iff `i = σ j`. -/
private def permMat {n : ℕ} (σ : Fin n ≃ Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if i = σ j then 1 else 0

private theorem permMat_mul_symm {n : ℕ} (σ : Fin n ≃ Fin n) :
    permMat σ * permMat σ.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [permMat]
  · intro r _ hr
    have hne : i ≠ σ r := fun h => hr (by simp [h])
    simp [permMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Permutation matrix as an element of `GL (Fin n) (ZMod 2)`. -/
private def permGL {n : ℕ} (σ : Fin n ≃ Fin n) : GL (Fin n) (ZMod 2) where
  val := permMat σ
  inv := permMat σ.symm
  val_inv := permMat_mul_symm σ
  inv_val := by simpa using permMat_mul_symm σ.symm

private theorem permGL_conj {n : ℕ} (σ : Fin n ≃ Fin n) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (permGL σ).val * M * ((permGL σ)⁻¹ : GL (Fin n) (ZMod 2)).val = Matrix.reindex σ σ M := by
  ext i j
  change (permMat σ * M * permMat σ.symm) i j = M (σ.symm i) (σ.symm j)
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp only [permMat, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro r _ hr
      have hne : i ≠ σ r := fun h => hr (by simp [h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    simp [permMat, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix `I + ∑_{p i j} E_{i,j}` over `ZMod 2`. -/
private def transvMat {n : ℕ} (p : Fin n → Fin n → Prop) [DecidableRel p] :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if i = j ∨ p i j then 1 else 0

private theorem transvMat_mul_self {n : ℕ} (p : Fin n → Fin n → Prop) [DecidableRel p]
    (_hirr : ∀ i j, p i j → i ≠ j) (hdisj : ∀ i j k, p i j → ¬p j k) :
    transvMat p * transvMat p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp [transvMat]
    · intro r _ hr
      by_cases hpir : p i r
      · have hnr : ¬p r i := hdisj i r i hpir
        simp [transvMat, hr, hnr]
      · simp [transvMat, hr.symm, hpir]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hij]
    have hsub : ∑ r : Fin n, transvMat p i r * transvMat p r j =
        ∑ r ∈ ({i, j} : Finset (Fin n)), transvMat p i r * transvMat p r j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      have hri : r ≠ i := fun h => hr (by simp [h])
      have hrj : r ≠ j := fun h => hr (by simp [h])
      by_cases hpir : p i r
      · have hnrj : ¬p r j := hdisj i r j hpir
        simp [transvMat, hrj, hnrj]
      · simp [transvMat, hri.symm, hpir]
    rw [hsub, Finset.sum_pair hij]
    have hii : transvMat p i i = 1 := by simp [transvMat]
    have hjj : transvMat p j j = 1 := by simp [transvMat]
    rw [hii, hjj, one_mul, mul_one, zmod2_add_self]

/-- Involutive `GL` element constructed from a disjoint family of transvections. -/
private def transvGL {n : ℕ} (p : Fin n → Fin n → Prop) [DecidableRel p]
    (hirr : ∀ i j, p i j → i ≠ j) (hdisj : ∀ i j k, p i j → ¬p j k) :
    GL (Fin n) (ZMod 2) where
  val := transvMat p
  inv := transvMat p
  val_inv := transvMat_mul_self p hirr hdisj
  inv_val := transvMat_mul_self p hirr hdisj

private theorem matIsCommutator_transv_mul_of_perm {n : ℕ}
    (pX pY : Fin n → Fin n → Prop) [DecidableRel pX] [DecidableRel pY]
    (hXirr : ∀ i j, pX i j → i ≠ j) (hXdisj : ∀ i j k, pX i j → ¬pX j k)
    (hYirr : ∀ i j, pY i j → i ≠ j) (hYdisj : ∀ i j k, pY i j → ¬pY j k)
    (σ : Fin n ≃ Fin n) (hσ : ∀ i j, pX i j ↔ pY (σ.symm i) (σ.symm j)) :
    MatIsCommutator (transvMat pX * transvMat pY) := by
  let Xgl := transvGL pX hXirr hXdisj
  let Ygl := transvGL pY hYirr hYdisj
  have hYinv : Ygl⁻¹ = Ygl := by apply Units.ext; rfl
  have hconj : permGL σ * Ygl⁻¹ * (permGL σ)⁻¹ = Xgl := by
    apply Units.ext
    rw [hYinv]
    simp only [Units.val_mul]
    rw [permGL_conj]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Xgl, Ygl, transvGL, transvMat,
      Equiv.apply_eq_iff_eq, hσ]
  have hc := isCommutator_of_mul_conj_inv Xgl Ygl (permGL σ) hconj
  rw [isCommutator_iff_mat] at hc
  exact hc

/-! ### `C(X² + 1) ⊕ C((X + 1)^a)` is a commutator for all `a ≥ 2` -/

theorem poly_X_add_one_sq :
    ((X : (ZMod 2)[X]) + 1) ^ 2 = X ^ 2 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = 1 + 1 by norm_num]; exact poly_zmod2_add_self 1
  calc (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 2 * X + 1 := by ring
    _ = X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]

private theorem jordanOne_two_conj_Ca :
    ∃ P : GL (Fin 2) (ZMod 2),
      P.val * jordanOne 2 * (P⁻¹ : GL (Fin 2) (ZMod 2)).val =
        companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1) := by
  have hJ2 : jordanOne 2 = !![(1 : ZMod 2), 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanOne_apply]
  have hCa : companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1) = !![(0 : ZMod 2), 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [companionMat_apply, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  refine ⟨⟨!![1, 1; 1, 0], !![0, 1; 1, 1], by decide, by decide⟩, ?_⟩
  rw [hJ2, hCa]; decide

private theorem matIsCommutator_Ca_oplus_X_add_one_pow_of_block {a : ℕ} (ha : 1 ≤ a)
    (B : Matrix (Fin a) (Fin a) (ZMod 2))
    (hBut : B.IsUpperTriangular)
    (hBdiag : ∀ i : Fin a, B i i = 1)
    (hBsup : ∀ i j : Fin a, j.val = i.val + 1 → B i j = 1)
    (hcomm : MatIsCommutator (fromBlocksFin' (jordanOne 2) 0 0 B)) :
    MatIsCommutator
      (fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
        (companionMat a ((X + 1 : (ZMod 2)[X]) ^ a))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rcases jordanOne_two_conj_Ca with ⟨P₁, hP₁⟩
  rcases upperUnitri_conj_companion_X_add_one_pow B hBut hBdiag hBsup with ⟨P₂, hP₂⟩
  refine matIsCommutator_of_conj (blockDiagGL' P₁ P₂)⁻¹ ?_ hcomm
  rw [inv_inv, blockDiagGL'_inv]
  simp only [blockDiagGL'_val, fromBlocksFin'_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  rw [gl_conj_cancel P₁ hP₁, gl_conj_cancel P₂ hP₂]

/-- Even case `a = 2(k + 1)`: `C(X² + 1) ⊕ C((X + 1)^{2(k+1)})` is a commutator. -/
private theorem matIsCommutator_Ca_oplus_X_add_one_pow_even (k : ℕ) :
    MatIsCommutator
      (fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
        (companionMat (2 * (k + 1)) ((X + 1 : (ZMod 2)[X]) ^ (2 * (k + 1))))) := by
  let n := 2 + 2 * (k + 1)
  let pX : Fin n → Fin n → Prop := fun i j => 2 ≤ i.val ∧ i.val % 2 = 0 ∧ j.val = i.val + 1
  let pY : Fin n → Fin n → Prop := fun i j =>
    (i.val = 0 ∧ j.val = 1) ∨ (3 ≤ i.val ∧ i.val % 2 = 1 ∧ j.val = i.val + 1)
  have hXirr : ∀ i j : Fin n, pX i j → i ≠ j := by
    intro i j h heq; subst heq; omega
  have hXdisj : ∀ i j r : Fin n, pX i j → ¬pX j r := by
    intro i j r hij hjr; dsimp only [pX] at hij hjr; omega
  have hYirr : ∀ i j : Fin n, pY i j → i ≠ j := by
    intro i j h heq; subst heq; rcases h with h | h <;> omega
  have hYdisj : ∀ i j r : Fin n, pY i j → ¬pY j r := by
    intro i j r hij hjr
    rcases hij with hij | hij <;> rcases hjr with hjr | hjr <;> omega
  let toFun : Fin n → Fin n := fun i =>
    if i.val = 0 then ⟨2, by omega⟩
    else if i.val = 1 then ⟨3, by omega⟩
    else if i.val = 2 then ⟨0, by omega⟩
    else if hlast : i.val = n - 1 then ⟨1, by omega⟩
    else ⟨i.val + 1, by omega⟩
  let invFun : Fin n → Fin n := fun i =>
    if i.val = 0 then ⟨2, by omega⟩
    else if i.val = 1 then ⟨n - 1, by omega⟩
    else if i.val = 2 then ⟨0, by omega⟩
    else if i.val = 3 then ⟨1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  have hto_val : ∀ i : Fin n, (toFun i).val =
      if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 2 then 0
      else if i.val = n - 1 then 1 else i.val + 1 := by
    intro i; dsimp only [toFun]; split_ifs <;> rfl
  have hinv_val : ∀ i : Fin n, (invFun i).val =
      if i.val = 0 then 2 else if i.val = 1 then n - 1 else if i.val = 2 then 0
      else if i.val = 3 then 1 else i.val - 1 := by
    intro i; dsimp only [invFun]; split_ifs <;> rfl
  let σ : Fin n ≃ Fin n :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i => by
        apply Fin.ext
        have hi : i.val < n := i.isLt
        have h1 := hto_val i
        have h2 := hinv_val (toFun i)
        dsimp only [n] at hi h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;> omega
      right_inv := fun i => by
        apply Fin.ext
        have hi : i.val < n := i.isLt
        have h1 := hinv_val i
        have h2 := hto_val (invFun i)
        dsimp only [n] at hi h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;> omega }
  have hσ : ∀ i j : Fin n, pX i j ↔ pY (σ.symm i) (σ.symm j) := by
    intro i j
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    have h1 := hinv_val i
    have h2 := hinv_val j
    change pX i j ↔ pY (invFun i) (invFun j)
    dsimp only [pX, pY, n] at *
    split_ifs at h1 <;> split_ifs at h2 <;> constructor <;> intro h <;> omega
  have hcomm_XY : MatIsCommutator (transvMat pX * transvMat pY) :=
    matIsCommutator_transv_mul_of_perm pX pY hXirr hXdisj hYirr hYdisj σ hσ
  let B : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) (ZMod 2) :=
    fun a b => (transvMat pX * transvMat pY) ⟨2 + a.val, by omega⟩ ⟨2 + b.val, by omega⟩
  have hXY_eq : transvMat pX * transvMat pY = fromBlocksFin' (jordanOne 2) 0 0 B := by
    ext i j
    rw [fromBlocksFin'_apply]
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      have hia : i.val = a.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hi)
      have hXrow : ∀ r : Fin n, transvMat pX i r = if i = r then 1 else 0 := by
        intro r; simp only [transvMat, pX]; have : ¬(2 ≤ i.val) := by omega
        simp [this]
      have hXYi : (transvMat pX * transvMat pY) i j = transvMat pY i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [hXrow i, ite_eq_left rfl, one_mul]
        · intro r _ hr; rw [hXrow r, ite_eq_right hr.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hXYi]
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hjb : j.val = b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        simp only [Matrix.fromBlocks_apply₁₁, transvMat, pY, jordanOne_apply]
        have hiff : (i = j ∨ (i.val = 0 ∧ j.val = 1) ∨
            (3 ≤ i.val ∧ i.val % 2 = 1 ∧ j.val = i.val + 1)) ↔
            (a = b ∨ b.val = a.val + 1) := by
          constructor
          · rintro (rfl | ⟨h0, h1⟩ | ⟨h3, _, _⟩)
            · left; exact Fin.ext (by omega)
            · right; omega
            · omega
          · rintro (rfl | h)
            · left; exact Fin.ext (by omega)
            · right; left; omega
        simp only [hiff]
      | inr b =>
        have hjb : j.val = 2 + b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, transvMat, pY]
        have hne : ¬(i = j ∨ (i.val = 0 ∧ j.val = 1) ∨
            (3 ≤ i.val ∧ i.val % 2 = 1 ∧ j.val = i.val + 1)) := by
          rintro (rfl | ⟨_, h1⟩ | ⟨h3, _, _⟩) <;> omega
        rw [ite_eq_right hne]
    | inr a =>
      have hia : i.val = 2 + a.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hi)
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hjb : j.val = b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro r _
        by_cases hXr : transvMat pX i r = 0
        · rw [hXr, zero_mul]
        · have hrge2 : 2 ≤ r.val := by
            simp only [transvMat, pX] at hXr
            split_ifs at hXr with h
            · rcases h with rfl | h <;> omega
            · exact absurd rfl hXr
          have hYrj : transvMat pY r j = 0 := by
            simp only [transvMat, pY]
            have hne : ¬(r = j ∨ (r.val = 0 ∧ j.val = 1) ∨
                (3 ≤ r.val ∧ r.val % 2 = 1 ∧ j.val = r.val + 1)) := by
              rintro (rfl | ⟨h0, _⟩ | ⟨_, _, hjr⟩) <;> omega
            rw [ite_eq_right hne]
          rw [hYrj, mul_zero]
      | inr b =>
        have hjb : j.val = 2 + b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        change (transvMat pX * transvMat pY) i j = B a b
        dsimp only [B]
        rw [show i = ⟨2 + a.val, by omega⟩ from Fin.ext (by dsimp; omega),
          show j = ⟨2 + b.val, by omega⟩ from Fin.ext (by dsimp; omega)]
  have hBut : B.IsUpperTriangular := by
    intro a b hab
    dsimp only [B]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro r _
    by_cases hXr : transvMat pX ⟨2 + a.val, by omega⟩ r = 0
    · rw [hXr, zero_mul]
    · have hle1 : 2 + a.val ≤ r.val := by
        simp only [transvMat, pX] at hXr
        split_ifs at hXr with h
        · rcases h with h | h
          · have := congrArg Fin.val h; dsimp at this; omega
          · omega
        · exact absurd rfl hXr
      have hYr : transvMat pY r ⟨2 + b.val, by omega⟩ = 0 := by
        simp only [transvMat, pY]
        have hlt : b.val < a.val := hab
        have hne : ¬(r = ⟨2 + b.val, by omega⟩ ∨ (r.val = 0 ∧ 2 + b.val = 1) ∨
            (3 ≤ r.val ∧ r.val % 2 = 1 ∧ 2 + b.val = r.val + 1)) := by
          rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
          · have := congrArg Fin.val h; dsimp at this; omega
          · omega
          · omega
        rw [ite_eq_right hne]
      rw [hYr, mul_zero]
  have hBdiag : ∀ a : Fin (2 * (k + 1)), B a a = 1 := by
    intro a
    dsimp only [B]
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨2 + a.val, by omega⟩ : Fin n)]
    · simp [transvMat]
    · intro r _ hr
      by_cases hXr : transvMat pX ⟨2 + a.val, by omega⟩ r = 0
      · rw [hXr, zero_mul]
      · have hgt : 2 + a.val < r.val := by
          simp only [transvMat, pX] at hXr
          split_ifs at hXr with h
          · rcases h with h | h
            · exact absurd h.symm hr
            · omega
          · exact absurd rfl hXr
        have hYr : transvMat pY r ⟨2 + a.val, by omega⟩ = 0 := by
          simp only [transvMat, pY]
          have hne : ¬(r = ⟨2 + a.val, by omega⟩ ∨ (r.val = 0 ∧ 2 + a.val = 1) ∨
              (3 ≤ r.val ∧ r.val % 2 = 1 ∧ 2 + a.val = r.val + 1)) := by
            rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
            · exact hr h
            · omega
            · omega
          rw [ite_eq_right hne]
        rw [hYr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBsup : ∀ a b : Fin (2 * (k + 1)), b.val = a.val + 1 → B a b = 1 := by
    intro a b hab
    dsimp only [B]
    rw [Matrix.mul_apply]
    let ia : Fin n := ⟨2 + a.val, by omega⟩
    let ib : Fin n := ⟨2 + b.val, by omega⟩
    have hne : ia ≠ ib := by intro h; have := congrArg Fin.val h; dsimp [ia, ib] at this; omega
    by_cases heven : a.val % 2 = 0
    · rw [Finset.sum_eq_single ib]
      · have hXab : transvMat pX ia ib = 1 := by
          simp only [transvMat, pX, ia, ib]; rw [ite_eq_left (Or.inr (by omega))]
        have hYbb : transvMat pY ib ib = 1 := by simp [transvMat]
        rw [hXab, hYbb, one_mul]
      · intro r _ hr
        by_cases hri : r = ia
        · subst hri
          have hYab : transvMat pY ia ib = 0 := by
            simp only [transvMat, pY, ia, ib]
            have hf : ¬(ia = ib ∨ (2 + a.val = 0 ∧ 2 + b.val = 1) ∨
                (3 ≤ 2 + a.val ∧ (2 + a.val) % 2 = 1 ∧ 2 + b.val = 2 + a.val + 1)) := by
              rintro (h | ⟨h, _⟩ | ⟨_, h, _⟩)
              · exact hne h
              · omega
              · omega
            rw [ite_eq_right hf]
          rw [hYab, mul_zero]
        · have hXir : transvMat pX ia r = 0 := by
            simp only [transvMat, pX, ia]
            have hf : ¬(ia = r ∨
                (2 ≤ 2 + a.val ∧ (2 + a.val) % 2 = 0 ∧ r.val = 2 + a.val + 1)) := by
              rintro (h | ⟨_, _, h⟩)
              · exact hri h.symm
              · exact hr (Fin.ext (by dsimp [ib]; omega))
            rw [ite_eq_right hf]
          rw [hXir, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ia]
      · have hXaa : transvMat pX ia ia = 1 := by simp [transvMat]
        have hYab : transvMat pY ia ib = 1 := by
          simp only [transvMat, pY, ia, ib]
          rw [ite_eq_left (Or.inr (Or.inr (by omega)))]
        rw [hXaa, hYab, one_mul]
      · intro r _ hr
        have hXir : transvMat pX ia r = 0 := by
          simp only [transvMat, pX, ia]
          have hf : ¬(ia = r ∨ (2 ≤ 2 + a.val ∧ (2 + a.val) % 2 = 0 ∧ r.val = 2 + a.val + 1)) := by
            rintro (h | ⟨_, h, _⟩)
            · exact hr h.symm
            · omega
          rw [ite_eq_right hf]
        rw [hXir, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hXY_eq] at hcomm_XY
  exact matIsCommutator_Ca_oplus_X_add_one_pow_of_block (by omega) B hBut hBdiag hBsup hcomm_XY

/-- Odd case `a = 2k + 3`: `C(X² + 1) ⊕ C((X + 1)^{2k+3})` is a commutator. -/
private theorem matIsCommutator_Ca_oplus_X_add_one_pow_odd (k : ℕ) :
    MatIsCommutator
      (fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
        (companionMat (2 * k + 3) ((X + 1 : (ZMod 2)[X]) ^ (2 * k + 3)))) := by
  let n := 2 + (2 * k + 3)
  let pX : Fin n → Fin n → Prop := fun i j =>
    (i.val = 0 ∧ j.val = 1) ∨ (2 ≤ i.val ∧ i.val % 2 = 0 ∧ j.val = i.val + 1)
  let pY : Fin n → Fin n → Prop := fun i j =>
    (i.val = 2 ∧ j.val = 1) ∨ (3 ≤ i.val ∧ i.val % 2 = 1 ∧ j.val = i.val + 1)
  have hXirr : ∀ i j : Fin n, pX i j → i ≠ j := by
    intro i j h heq; subst heq; rcases h with h | h <;> omega
  have hXdisj : ∀ i j r : Fin n, pX i j → ¬pX j r := by
    intro i j r hij hjr; rcases hij with hij | hij <;> rcases hjr with hjr | hjr <;> omega
  have hYirr : ∀ i j : Fin n, pY i j → i ≠ j := by
    intro i j h heq; subst heq; rcases h with h | h <;> omega
  have hYdisj : ∀ i j r : Fin n, pY i j → ¬pY j r := by
    intro i j r hij hjr; rcases hij with hij | hij <;> rcases hjr with hjr | hjr <;> omega
  let toFun : Fin n → Fin n := fun i =>
    if i.val = 0 then ⟨n - 1, by omega⟩
    else if i.val = 1 then ⟨1, by omega⟩
    else if i.val = 2 then ⟨0, by omega⟩
    else ⟨i.val - 1, by omega⟩
  let invFun : Fin n → Fin n := fun i =>
    if i.val = 0 then ⟨2, by omega⟩
    else if i.val = 1 then ⟨1, by omega⟩
    else if hlast : i.val = n - 1 then ⟨0, by omega⟩
    else ⟨i.val + 1, by omega⟩
  have hto_val : ∀ i : Fin n, (toFun i).val =
      if i.val = 0 then n - 1 else if i.val = 1 then 1 else if i.val = 2 then 0
      else i.val - 1 := by
    intro i; dsimp only [toFun]; split_ifs <;> rfl
  have hinv_val : ∀ i : Fin n, (invFun i).val =
      if i.val = 0 then 2 else if i.val = 1 then 1 else if i.val = n - 1 then 0
      else i.val + 1 := by
    intro i; dsimp only [invFun]; split_ifs <;> rfl
  let σ : Fin n ≃ Fin n :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i => by
        apply Fin.ext
        have hi : i.val < n := i.isLt
        have h1 := hto_val i
        have h2 := hinv_val (toFun i)
        dsimp only [n] at hi h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;> omega
      right_inv := fun i => by
        apply Fin.ext
        have hi : i.val < n := i.isLt
        have h1 := hinv_val i
        have h2 := hto_val (invFun i)
        dsimp only [n] at hi h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;> omega }
  have hσ : ∀ i j : Fin n, pX i j ↔ pY (σ.symm i) (σ.symm j) := by
    intro i j
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    have h1 := hinv_val i
    have h2 := hinv_val j
    change pX i j ↔ pY (invFun i) (invFun j)
    dsimp only [pX, pY, n] at *
    split_ifs at h1 <;> split_ifs at h2 <;> constructor <;> intro h <;> omega
  have hcomm_XY : MatIsCommutator (transvMat pX * transvMat pY) :=
    matIsCommutator_transv_mul_of_perm pX pY hXirr hXdisj hYirr hYdisj σ hσ
  let pE : Fin n → Fin n → Prop := fun i j => i.val = 2 ∧ j.val = 0
  have hEirr : ∀ i j : Fin n, pE i j → i ≠ j := by
    intro i j ⟨h2, h0⟩ heq; subst heq; omega
  have hEdisj : ∀ i j r : Fin n, pE i j → ¬pE j r := by
    intro i j r ⟨_, h0⟩ ⟨h2, _⟩; omega
  let Egl := transvGL pE hEirr hEdisj
  let M := transvMat pX * transvMat pY
  let Q := Egl.val * M * (Egl⁻¹ : GL (Fin n) (ZMod 2)).val
  have hcomm_Q : MatIsCommutator Q := by
    refine matIsCommutator_of_conj Egl⁻¹ ?_ hcomm_XY
    rw [inv_inv]
    exact gl_conj_cancel Egl rfl
  have hM_row0 : ∀ j : Fin n, M ⟨0, by omega⟩ j = if j.val = 0 ∨ j.val = 1 then 1 else 0 := by
    intro j
    dsimp only [M]; rw [Matrix.mul_apply]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi0v : i0.val = 0 := rfl
    have hi1v : i1.val = 1 := rfl
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; omega
    have hsub : ∑ r : Fin n, transvMat pX i0 r * transvMat pY r j =
        ∑ r ∈ ({i0, i1} : Finset (Fin n)), transvMat pX i0 r * transvMat pY r j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      have hr0 : r ≠ i0 := fun h => hr (by simp [h])
      have hr1 : r ≠ i1 := fun h => hr (by simp [h])
      have hf : ¬(i0 = r ∨ pX i0 r) := by
        rintro (h | ⟨_, h1⟩ | ⟨h2, _, _⟩)
        · exact hr0 h.symm
        · exact hr1 (Fin.ext (by omega))
        · omega
      rw [transvMat, ite_eq_right hf, zero_mul]
    rw [hsub, Finset.sum_pair h01]
    have hX0 : transvMat pX i0 i0 = 1 := by rw [transvMat, ite_eq_left (Or.inl rfl)]
    have hX1 : transvMat pX i0 i1 = 1 := by
      rw [transvMat, ite_eq_left (Or.inr (Or.inl ⟨hi0v, hi1v⟩))]
    have hY0 : transvMat pY i0 j = if j.val = 0 then 1 else 0 := by
      rw [transvMat]
      have hiff : (i0 = j ∨ pY i0 j) ↔ j.val = 0 := by
        dsimp only [pY]; constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _, _⟩)
          · have := congrArg Fin.val h; omega
          · omega
          · omega
        · intro h; left; exact Fin.ext (by omega)
      exact if_congr hiff rfl rfl
    have hY1 : transvMat pY i1 j = if j.val = 1 then 1 else 0 := by
      rw [transvMat]
      have hiff : (i1 = j ∨ pY i1 j) ↔ j.val = 1 := by
        dsimp only [pY]; constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _, _⟩)
          · have := congrArg Fin.val h; omega
          · omega
          · omega
        · intro h; left; exact Fin.ext (by omega)
      exact if_congr hiff rfl rfl
    rw [hX0, hX1, one_mul, one_mul, hY0, hY1]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · by_cases hj1 : j.val = 1 <;> simp [hj0, hj1]
  have hM_row1 : ∀ j : Fin n, M ⟨1, by omega⟩ j = if j.val = 1 then 1 else 0 := by
    intro j
    dsimp only [M]; rw [Matrix.mul_apply]
    let i1 : Fin n := ⟨1, by omega⟩
    have hi1v : i1.val = 1 := rfl
    rw [Finset.sum_eq_single i1]
    · have hX1 : transvMat pX i1 i1 = 1 := by rw [transvMat, ite_eq_left (Or.inl rfl)]
      rw [hX1, one_mul, transvMat]
      have hiff : (i1 = j ∨ pY i1 j) ↔ j.val = 1 := by
        dsimp only [pY]; constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _, _⟩)
          · have := congrArg Fin.val h; omega
          · omega
          · omega
        · intro h; left; exact Fin.ext (by omega)
      exact if_congr hiff rfl rfl
    · intro r _ hr
      have hf : ¬(i1 = r ∨ pX i1 r) := by
        rintro (h | ⟨h0, _⟩ | ⟨h2, _, _⟩)
        · exact hr h.symm
        · omega
        · omega
      rw [transvMat, ite_eq_right hf, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM_row2 : ∀ j : Fin n, M ⟨2, by omega⟩ j =
      if j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 then 1 else 0 := by
    intro j
    dsimp only [M]; rw [Matrix.mul_apply]
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    have hi2v : i2.val = 2 := rfl
    have hi3v : i3.val = 3 := rfl
    have h23 : i2 ≠ i3 := by intro h; have := congrArg Fin.val h; omega
    have hsub : ∑ r : Fin n, transvMat pX i2 r * transvMat pY r j =
        ∑ r ∈ ({i2, i3} : Finset (Fin n)), transvMat pX i2 r * transvMat pY r j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      have hr2 : r ≠ i2 := fun h => hr (by simp [h])
      have hr3 : r ≠ i3 := fun h => hr (by simp [h])
      have hf : ¬(i2 = r ∨ pX i2 r) := by
        rintro (h | ⟨h0, _⟩ | ⟨_, _, h3⟩)
        · exact hr2 h.symm
        · omega
        · exact hr3 (Fin.ext (by omega))
      rw [transvMat, ite_eq_right hf, zero_mul]
    rw [hsub, Finset.sum_pair h23]
    have hX2 : transvMat pX i2 i2 = 1 := by rw [transvMat, ite_eq_left (Or.inl rfl)]
    have hX3 : transvMat pX i2 i3 = 1 := by
      rw [transvMat, ite_eq_left (Or.inr (Or.inr (by omega)))]
    have hY2 : transvMat pY i2 j = if j.val = 1 ∨ j.val = 2 then 1 else 0 := by
      rw [transvMat]
      have hiff : (i2 = j ∨ pY i2 j) ↔ (j.val = 1 ∨ j.val = 2) := by
        dsimp only [pY]; constructor
        · rintro (h | ⟨_, h⟩ | ⟨h, _, _⟩)
          · right; have := congrArg Fin.val h; omega
          · left; omega
          · omega
        · rintro (h | h)
          · right; left; exact ⟨hi2v, h⟩
          · left; exact Fin.ext (by omega)
      exact if_congr hiff rfl rfl
    have hY3 : transvMat pY i3 j = if j.val = 3 ∨ j.val = 4 then 1 else 0 := by
      rw [transvMat]
      have hiff : (i3 = j ∨ pY i3 j) ↔ (j.val = 3 ∨ j.val = 4) := by
        dsimp only [pY]; constructor
        · rintro (h | ⟨h, _⟩ | ⟨_, _, h⟩)
          · left; have := congrArg Fin.val h; omega
          · omega
          · right; omega
        · rintro (h | h)
          · left; exact Fin.ext (by omega)
          · right; right; omega
      exact if_congr hiff rfl rfl
    rw [hX2, hX3, one_mul, one_mul, hY2, hY3]
    by_cases h1 : j.val = 1
    · simp [h1]
    · by_cases h2 : j.val = 2
      · simp [h2]
      · by_cases h3 : j.val = 3
        · simp [h3]
        · by_cases h4 : j.val = 4 <;> simp [h1, h2, h3, h4]
  have hM_ge3_lt : ∀ i j : Fin n, 3 ≤ i.val → j.val < i.val → M i j = 0 := by
    intro i j hi3 hij
    dsimp only [M]; rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro r _
    by_cases hXr : transvMat pX i r = 0
    · rw [hXr, zero_mul]
    · have hle : i.val ≤ r.val := by
        simp only [transvMat, pX] at hXr
        split_ifs at hXr with h
        · rcases h with rfl | ⟨h0, _⟩ | ⟨_, _, hr⟩ <;> omega
        · exact absurd rfl hXr
      have hYr : transvMat pY r j = 0 := by
        simp only [transvMat, pY]
        have hf : ¬(r = j ∨ (r.val = 2 ∧ j.val = 1) ∨
            (3 ≤ r.val ∧ r.val % 2 = 1 ∧ j.val = r.val + 1)) := by
          rintro (rfl | ⟨h2, _⟩ | ⟨_, _, hjr⟩) <;> omega
        rw [ite_eq_right hf]
      rw [hYr, mul_zero]
  -- Explicit formula for `Q = E * M * E`
  have hQ_apply : ∀ i j : Fin n, Q i j =
      M i j + (if i.val = 2 then M ⟨0, by omega⟩ j else 0) +
      (if j.val = 0 then M i ⟨2, by omega⟩ +
        (if i.val = 2 then M ⟨0, by omega⟩ ⟨2, by omega⟩ else 0) else 0) := by
    intro i j
    change (transvMat pE * M * transvMat pE) i j = _
    have hEM : ∀ r c : Fin n, (transvMat pE * M) r c =
        M r c + (if r.val = 2 then M ⟨0, by omega⟩ c else 0) := by
      intro r c
      rw [Matrix.mul_apply]
      by_cases hr2 : r.val = 2
      · let i0 : Fin n := ⟨0, by omega⟩
        have hr0 : r ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
        have hsub : ∑ s : Fin n, transvMat pE r s * M s c =
            ∑ s ∈ ({r, i0} : Finset (Fin n)), transvMat pE r s * M s c := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          have hsr : s ≠ r := fun h => hs (by simp [h])
          have hs0 : s ≠ i0 := fun h => hs (by simp [h])
          have hf : ¬(r = s ∨ pE r s) := by
            rintro (h | ⟨_, h0⟩)
            · exact hsr h.symm
            · exact hs0 (Fin.ext (by dsimp [i0]; omega))
          simp [transvMat, hf]
        rw [hsub, Finset.sum_pair hr0]
        have h1 : transvMat pE r r = 1 := by simp [transvMat]
        have h2 : transvMat pE r i0 = 1 := by simp [transvMat, pE, hr2, i0]
        rw [h1, h2, one_mul, one_mul, ite_eq_left hr2]
      · rw [Finset.sum_eq_single r]
        · simp [transvMat, hr2]
        · intro s _ hs
          have hf : ¬(r = s ∨ pE r s) := by
            rintro (h | ⟨h2, _⟩)
            · exact hs h.symm
            · exact hr2 h2
          simp [transvMat, hf]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.mul_apply]
    by_cases hj0 : j.val = 0
    · let i2 : Fin n := ⟨2, by omega⟩
      have hj2 : j ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega
      have hsub : ∑ s : Fin n, (transvMat pE * M) i s * transvMat pE s j =
          ∑ s ∈ ({j, i2} : Finset (Fin n)), (transvMat pE * M) i s * transvMat pE s j := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
        have hsj : s ≠ j := fun h => hs (by simp [h])
        have hs2 : s ≠ i2 := fun h => hs (by simp [h])
        have hf : ¬(s = j ∨ pE s j) := by
          rintro (h | ⟨h2, _⟩)
          · exact hsj h
          · exact hs2 (Fin.ext (by dsimp [i2]; omega))
        simp [transvMat, hf]
      rw [hsub, Finset.sum_pair hj2]
      have h1 : transvMat pE j j = 1 := by simp [transvMat]
      have h2 : transvMat pE i2 j = 1 := by
        rw [transvMat, ite_eq_left (Or.inr ⟨rfl, hj0⟩)]
      rw [h1, h2, mul_one, mul_one, hEM i j, hEM i i2, ite_eq_left hj0]
    · rw [Finset.sum_eq_single j]
      · simp [transvMat, hEM i j, hj0]
      · intro s _ hs
        have hf : ¬(s = j ∨ pE s j) := by
          rintro (h | ⟨_, h0⟩)
          · exact hs h
          · exact hj0 h0
        simp [transvMat, hf]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hM02 : M ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by rw [hM_row0]; simp
  have hQ_col2 : ∀ i : Fin n, i.val ≠ 2 → M i ⟨2, by omega⟩ = 0 := by
    intro i hi2
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hM02]
    · by_cases hi1 : i.val = 1
      · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this, hM_row1]; simp
      · exact hM_ge3_lt i ⟨2, by omega⟩ (by omega) (by dsimp; omega)
  have hQ_row2 : ∀ j : Fin n, Q ⟨2, by omega⟩ j =
      if j.val = 2 ∨ j.val = 3 ∨ j.val = 4 then 1 else 0 := by
    intro j
    rw [hQ_apply, ite_eq_left rfl, hM02, ite_eq_left rfl, add_zero, hM_row2, hM_row0]
    have hM22 : M ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by rw [hM_row2]; simp
    rw [hM22]
    by_cases hj0 : j.val = 0
    · simp [hj0, zmod2_add_self]
    · by_cases hj1 : j.val = 1
      · simp [hj1, zmod2_add_self]
      · by_cases hj2 : j.val = 2
        · simp [hj2]
        · by_cases hj3 : j.val = 3
          · simp [hj3]
          · by_cases hj4 : j.val = 4 <;> simp [hj0, hj1, hj2, hj3, hj4]
  have hQ_ne2 : ∀ i j : Fin n, i.val ≠ 2 → Q i j = M i j := by
    intro i j hi2
    rw [hQ_apply, ite_eq_right hi2, ite_eq_right hi2, hQ_col2 i hi2]
    simp
  let B : Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) (ZMod 2) :=
    fun a b => Q ⟨2 + a.val, by omega⟩ ⟨2 + b.val, by omega⟩
  have hQ_eq : Q = fromBlocksFin' (jordanOne 2) 0 0 B := by
    ext i j
    rw [fromBlocksFin'_apply]
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      have hia : i.val = a.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hi)
      rw [hQ_ne2 i j (by omega)]
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hjb : j.val = b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        simp only [Matrix.fromBlocks_apply₁₁, jordanOne_apply]
        fin_cases a
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simp [hia])
          rw [hi0, hM_row0]
          fin_cases b <;> simp [hjb]
        · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by simp [hia])
          rw [hi1, hM_row1]
          fin_cases b <;> simp [hjb]
      | inr b =>
        have hjb : j.val = 2 + b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        fin_cases a
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simp [hia])
          rw [hi0, hM_row0, ite_eq_right (by omega)]
        · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by simp [hia])
          rw [hi1, hM_row1, ite_eq_right (by omega)]
    | inr a =>
      have hia : i.val = 2 + a.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hi)
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hjb : j.val = b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        by_cases ha0 : a.val = 0
        · have hi2 : i = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi2, hQ_row2, ite_eq_right (by omega)]
        · rw [hQ_ne2 i j (by omega)]
          exact hM_ge3_lt i j (by omega) (by omega)
      | inr b =>
        have hjb : j.val = 2 + b.val := by
          simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hj)
        change Q i j = B a b
        dsimp only [B]
        rw [show i = ⟨2 + a.val, by omega⟩ from Fin.ext (by dsimp; omega),
          show j = ⟨2 + b.val, by omega⟩ from Fin.ext (by dsimp; omega)]
  have hBut : B.IsUpperTriangular := by
    intro a b hab
    dsimp only [B]
    have hlt : b.val < a.val := hab
    rw [hQ_ne2 _ _ (by dsimp; omega)]
    exact hM_ge3_lt _ _ (by dsimp; omega) (by dsimp; omega)
  have hBdiag : ∀ a : Fin (2 * k + 3), B a a = 1 := by
    intro a
    dsimp only [B]
    by_cases ha0 : a.val = 0
    · have : (⟨2 + a.val, by omega⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this, hQ_row2]; simp
    · rw [hQ_ne2 _ _ (by dsimp; omega)]
      dsimp only [M]; rw [Matrix.mul_apply]
      let ia : Fin n := ⟨2 + a.val, by omega⟩
      rw [Finset.sum_eq_single ia]
      · change transvMat pX ia ia * transvMat pY ia ia = 1; simp [transvMat]
      · intro r _ hr
        by_cases hXr : transvMat pX ia r = 0
        · rw [hXr, zero_mul]
        · have hgt : ia.val < r.val := by
            simp only [transvMat, pX] at hXr
            split_ifs at hXr with h
            · rcases h with h | ⟨h0, _⟩ | ⟨_, _, hr'⟩
              · exact absurd h.symm hr
              · dsimp [ia] at h0; omega
              · omega
            · exact absurd rfl hXr
          have hYr : transvMat pY r ia = 0 := by
            simp only [transvMat, pY]
            have hf : ¬(r = ia ∨ (r.val = 2 ∧ ia.val = 1) ∨
                (3 ≤ r.val ∧ r.val % 2 = 1 ∧ ia.val = r.val + 1)) := by
              rintro (h | ⟨_, h1⟩ | ⟨_, _, hr'⟩)
              · exact hr h
              · dsimp [ia] at h1; omega
              · omega
            rw [ite_eq_right hf]
          rw [hYr, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hBsup : ∀ a b : Fin (2 * k + 3), b.val = a.val + 1 → B a b = 1 := by
    intro a b hab
    dsimp only [B]
    by_cases ha0 : a.val = 0
    · have h1 : (⟨2 + a.val, by omega⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, hQ_row2]; simp [ha0, hab]
    · rw [hQ_ne2 _ _ (by dsimp; omega)]
      dsimp only [M]; rw [Matrix.mul_apply]
      let ia : Fin n := ⟨2 + a.val, by omega⟩
      let ib : Fin n := ⟨2 + b.val, by omega⟩
      have hne : ia ≠ ib := by intro h; have := congrArg Fin.val h; dsimp [ia, ib] at this; omega
      by_cases heven : a.val % 2 = 0
      · rw [Finset.sum_eq_single ib]
        · have hXab : transvMat pX ia ib = 1 := by
            simp only [transvMat, pX, ia, ib]; rw [ite_eq_left (Or.inr (Or.inr (by omega)))]
          have hYbb : transvMat pY ib ib = 1 := by simp [transvMat]
          rw [hXab, hYbb, one_mul]
        · intro r _ hr
          by_cases hri : r = ia
          · subst hri
            have hYab : transvMat pY ia ib = 0 := by
              simp only [transvMat, pY, ia, ib]
              have hf : ¬(ia = ib ∨ (2 + a.val = 2 ∧ 2 + b.val = 1) ∨
                  (3 ≤ 2 + a.val ∧ (2 + a.val) % 2 = 1 ∧ 2 + b.val = 2 + a.val + 1)) := by
                rintro (h | ⟨_, h⟩ | ⟨_, h, _⟩)
                · exact hne h
                · omega
                · omega
              rw [ite_eq_right hf]
            rw [hYab, mul_zero]
          · have hXir : transvMat pX ia r = 0 := by
              simp only [transvMat, pX, ia]
              have hf : ¬(ia = r ∨ (2 + a.val = 0 ∧ r.val = 1) ∨
                  (2 ≤ 2 + a.val ∧ (2 + a.val) % 2 = 0 ∧ r.val = 2 + a.val + 1)) := by
                rintro (h | ⟨h, _⟩ | ⟨_, _, h⟩)
                · exact hri h.symm
                · omega
                · exact hr (Fin.ext (by dsimp [ib]; omega))
              rw [ite_eq_right hf]
            rw [hXir, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single ia]
        · have hXaa : transvMat pX ia ia = 1 := by simp [transvMat]
          have hYab : transvMat pY ia ib = 1 := by
            simp only [transvMat, pY, ia, ib]
            rw [ite_eq_left (Or.inr (Or.inr (by omega)))]
          rw [hXaa, hYab, one_mul]
        · intro r _ hr
          have hXir : transvMat pX ia r = 0 := by
            simp only [transvMat, pX, ia]
            have hf : ¬(ia = r ∨ (2 + a.val = 0 ∧ r.val = 1) ∨
                (2 ≤ 2 + a.val ∧ (2 + a.val) % 2 = 0 ∧ r.val = 2 + a.val + 1)) := by
              rintro (h | ⟨h, _⟩ | ⟨_, h, _⟩)
              · exact hr h.symm
              · omega
              · omega
            rw [ite_eq_right hf]
          rw [hXir, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [hQ_eq] at hcomm_Q
  exact matIsCommutator_Ca_oplus_X_add_one_pow_of_block (by omega) B hBut hBdiag hBsup hcomm_Q

/-- For every `a ≥ 2`, `C(X² + 1) ⊕ C((X + 1)^a)` is a commutator. -/
theorem matIsCommutator_Ca_oplus_X_add_one_pow (a : ℕ) (ha : 2 ≤ a) :
    MatIsCommutator
      (fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
        (companionMat a ((X + 1 : (ZMod 2)[X]) ^ a))) := by
  by_cases heven : a % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, a = 2 * (k + 1) := ⟨a / 2 - 1, by omega⟩
    subst hk
    exact matIsCommutator_Ca_oplus_X_add_one_pow_even k
  · obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 3 := ⟨(a - 3) / 2, by omega⟩
    subst hk
    exact matIsCommutator_Ca_oplus_X_add_one_pow_odd k

/-! ### CRT companion merging for coprime monic polynomials -/

private theorem companionMat_mulVec_single {d : ℕ} (p : (ZMod 2)[X]) (j : Fin d)
    (hj : j.val + 1 < d) :
    companionMat d p *ᵥ Pi.single j (1 : ZMod 2) = Pi.single ⟨j.val + 1, hj⟩ 1 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [companionMat_apply, ite_eq_right (by omega), Pi.single_apply]
  have hiff : i.val = j.val + 1 ↔ i = ⟨j.val + 1, hj⟩ := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; exact congrArg Fin.val h
  simp only [hiff]

private theorem companionMat_aeval_single_zero {d : ℕ} (hd : 1 ≤ d) {p : (ZMod 2)[X]}
    (hp : p.Monic) (hdeg : p.natDegree = d) :
    (Polynomial.aeval (Matrix.toLin' (companionMat d p)) p)
      (Pi.single ⟨0, hd⟩ (1 : ZMod 2)) = 0 := by
  let L := Matrix.toLin' (companionMat d p)
  have hpow : ∀ r : ℕ, (hr : r < d) → (L ^ r) (Pi.single ⟨0, hd⟩ (1 : ZMod 2)) =
      Pi.single ⟨r, hr⟩ 1 := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
      exact companionMat_mulVec_single p ⟨r, by omega⟩ hr
  have hLd : (L ^ d) (Pi.single ⟨0, hd⟩ (1 : ZMod 2)) =
      ∑ i : Fin d, p.coeff i.val • Pi.single i (1 : ZMod 2) := by
    let dm1 : Fin d := ⟨d - 1, by omega⟩
    have hstep : (L ^ d) (Pi.single ⟨0, hd⟩ (1 : ZMod 2)) =
        L ((L ^ (d - 1)) (Pi.single ⟨0, hd⟩ (1 : ZMod 2))) := by
      rw [← mul_apply_eq_comp, ← pow_succ', show d - 1 + 1 = d by omega]
    rw [hstep, hpow (d - 1) (by omega)]
    ext i
    change (companionMat d p *ᵥ Pi.single dm1 (1 : ZMod 2)) i = _
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    rw [companionMat_apply, ite_eq_left (by dsimp [dm1]; omega), Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpoly : p = (X : (ZMod 2)[X]) ^ d + ∑ i : Fin d, C (p.coeff i.val) * X ^ i.val := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hmd : m = d
    · rw [hmd]
      have hsum : (∑ x : Fin d, if d = x.val then p.coeff x.val else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
      rw [hsum, add_zero, ite_eq_left rfl, ← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff]
    · by_cases hmlt : m < d
      · rw [ite_eq_right hmd, zero_add, Finset.sum_eq_single (⟨m, hmlt⟩ : Fin d)]
        · simp
        · intro x _ hx; exact ite_eq_right (fun h : m = x.val => hx (Fin.ext h.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hmgt : p.natDegree < m := by omega
        have hsum : (∑ x : Fin d, if m = x.val then p.coeff x.val else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
        rw [ite_eq_right hmd, hsum, add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hmgt]
  change (Polynomial.aeval L p) (Pi.single ⟨0, hd⟩ 1) = 0
  rw [hpoly, map_add, map_pow, Polynomial.aeval_X, map_sum, LinearMap.add_apply,
    LinearMap.sum_apply, hLd]
  have hsum : (∑ i : Fin d,
      (Polynomial.aeval L (C (p.coeff i.val) * X ^ i.val)) (Pi.single ⟨0, hd⟩ 1)) =
      ∑ i : Fin d, p.coeff i.val • Pi.single i (1 : ZMod 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp,
      hpow i.val i.isLt]
    rfl
  rw [hsum]
  ext i; simp [zmod2_add_self]

private theorem fromBlocksFin'_pow {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) (ZMod 2)) (B : Matrix (Fin b) (Fin b) (ZMod 2)) (r : ℕ) :
    (fromBlocksFin' A 0 0 B) ^ r = fromBlocksFin' (A ^ r) 0 0 (B ^ r) := by
  induction r with
  | zero => exact (fromBlocksFin'_one a b).symm
  | succ r ih =>
    rw [pow_succ, ih, fromBlocksFin'_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, pow_succ]

private theorem companionMat_dvd_of_aeval_single_zero {d : ℕ} (hd : 1 ≤ d) {p f : (ZMod 2)[X]}
    (hp : p.Monic) (hdeg : p.natDegree = d)
    (hf : (Polynomial.aeval (Matrix.toLin' (companionMat d p)) f) (Pi.single ⟨0, hd⟩ 1) = 0) :
    p ∣ f := by
  let L := Matrix.toLin' (companionMat d p)
  have hpow : ∀ r : ℕ, (hr : r < d) → (L ^ r) (Pi.single ⟨0, hd⟩ (1 : ZMod 2)) =
      Pi.single ⟨r, hr⟩ 1 := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
      exact companionMat_mulVec_single p ⟨r, by omega⟩ hr
  let rem := f %ₘ p
  have hdiv : f = rem + p * (f /ₘ p) := (Polynomial.modByMonic_add_div f p).symm
  have hrem_zero : (Polynomial.aeval L rem) (Pi.single ⟨0, hd⟩ 1) = 0 := by
    have h1 := hf
    rw [hdiv, map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp] at h1
    have hp0 : (Polynomial.aeval L p)
        ((Polynomial.aeval L (f /ₘ p)) (Pi.single ⟨0, hd⟩ 1)) = 0 := by
      have hcomm : Polynomial.aeval L p * Polynomial.aeval L (f /ₘ p) =
          Polynomial.aeval L (f /ₘ p) * Polynomial.aeval L p := by
        rw [← map_mul, ← map_mul, mul_comm]
      change (Polynomial.aeval L p * Polynomial.aeval L (f /ₘ p)) (Pi.single ⟨0, hd⟩ 1) = 0
      rw [hcomm, mul_apply_eq_comp, companionMat_aeval_single_zero hd hp hdeg, map_zero]
    rw [hp0, add_zero] at h1
    exact h1
  have hrem_eq : rem = 0 := by
    by_contra hne
    have hlt : rem.natDegree < d := by
      rw [← hdeg]
      exact Polynomial.natDegree_modByMonic_lt f hp
        (by intro h1; rw [h1] at hdeg; simp at hdeg; omega)
    have hrem_sum : rem = ∑ i : Fin d, C (rem.coeff i.val) * X ^ i.val := by
      ext m
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hmd : m < d
      · rw [Finset.sum_eq_single (⟨m, hmd⟩ : Fin d)]
        · simp
        · intro x _ hx; exact ite_eq_right (fun h : m = x.val => hx (Fin.ext h.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : rem.natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        symm; apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
    rw [hrem_sum, map_sum, LinearMap.sum_apply] at hrem_zero
    have hcoeff0 : ∀ i : Fin d, rem.coeff i.val = 0 := by
      intro i
      have hi := congrFun hrem_zero i
      rw [Finset.sum_apply, Pi.zero_apply] at hi
      have hterm : ∀ j : Fin d,
          (Polynomial.aeval L (C (rem.coeff j.val) * X ^ j.val)) (Pi.single ⟨0, hd⟩ 1) i =
            if i = j then rem.coeff j.val else 0 := by
        intro j
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp,
          hpow j.val j.isLt]
        change (rem.coeff j.val • Pi.single j (1 : ZMod 2)) i = _
        rw [Pi.smul_apply, Pi.single_apply]
        by_cases hij : i = j <;> simp [hij]
      simp_rw [hterm] at hi
      rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ _)] at hi
      exact hi
    apply hne
    rw [hrem_sum]
    apply Finset.sum_eq_zero; intro i _; rw [hcoeff0 i, map_zero, zero_mul]
  refine ⟨f /ₘ p, ?_⟩
  calc f = rem + p * (f /ₘ p) := hdiv
    _ = p * (f /ₘ p) := by rw [hrem_eq, zero_add]

/-- **CRT companion merging**: for coprime monic polynomials `p, q : (ZMod 2)[X]` of degrees
`≥ 1`, `companionMat p.natDegree p ⊕ companionMat q.natDegree q` is conjugate to
`companionMat (p.natDegree + q.natDegree) (p * q)`. -/
theorem companion_mul_conj_fromBlocks {p q : (ZMod 2)[X]} (hp : p.Monic) (hq : q.Monic)
    (hdp : 1 ≤ p.natDegree) (hdq : 1 ≤ q.natDegree) (hcop : IsCoprime p q) :
    ∃ P : GL (Fin (p.natDegree + q.natDegree)) (ZMod 2),
      P.val * fromBlocksFin' (companionMat p.natDegree p) 0 0 (companionMat q.natDegree q) *
        (P⁻¹ : GL _ _).val = companionMat (p.natDegree + q.natDegree) (p * q) := by
  let a := p.natDegree
  let b := q.natDegree
  let A := companionMat a p
  let B := companionMat b q
  let M := fromBlocksFin' A 0 0 B
  let L := Matrix.toLin' M
  let v0 : Fin (a + b) → ZMod 2 := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl x => (Pi.single ⟨0, hdp⟩ (1 : ZMod 2) : Fin a → ZMod 2) x
    | Sum.inr y => (Pi.single ⟨0, hdq⟩ (1 : ZMod 2) : Fin b → ZMod 2) y
  have hpow_lin : ∀ {m : ℕ} (X : Matrix (Fin m) (Fin m) (ZMod 2)) (r : ℕ),
      (Matrix.toLin' X ^ r) = Matrix.toLin' (X ^ r) := by
    intro m X r
    induction r with
    | zero => apply LinearMap.ext; intro v; simp
    | succ r ih =>
      apply LinearMap.ext; intro v
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      change X *ᵥ (X ^ r *ᵥ v) = (X * X ^ r) *ᵥ v
      rw [Matrix.mulVec_mulVec]
  have hfromBlocks_mulVec : ∀ (X : Matrix (Fin a) (Fin a) (ZMod 2))
      (Y : Matrix (Fin b) (Fin b) (ZMod 2)) (u : Fin a → ZMod 2) (w : Fin b → ZMod 2)
      (i : Fin (a + b)),
      (fromBlocksFin' X 0 0 Y *ᵥ fun j => match finSumFinEquiv.symm j with
        | Sum.inl x => u x | Sum.inr y => w y) i =
        match finSumFinEquiv.symm i with
        | Sum.inl x => (X *ᵥ u) x | Sum.inr y => (Y *ᵥ w) y := by
    intro X Y u w i
    rw [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv]
    rw [Fintype.sum_sum_type]
    cases hi : finSumFinEquiv.symm i with
    | inl x =>
      have h1 : ∑ y : Fin b, fromBlocksFin' X 0 0 Y i (finSumFinEquiv (Sum.inr y)) * w y = 0 := by
        apply Finset.sum_eq_zero; intro y _
        rw [fromBlocksFin'_apply, hi, Equiv.symm_apply_apply]; simp
      simp only [Equiv.symm_apply_apply]
      rw [h1, add_zero]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [fromBlocksFin'_apply, hi, Equiv.symm_apply_apply]; simp
    | inr y =>
      have h1 : ∑ x : Fin a, fromBlocksFin' X 0 0 Y i (finSumFinEquiv (Sum.inl x)) * u x = 0 := by
        apply Finset.sum_eq_zero; intro x _
        rw [fromBlocksFin'_apply, hi, Equiv.symm_apply_apply]; simp
      simp only [Equiv.symm_apply_apply]
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [fromBlocksFin'_apply, hi, Equiv.symm_apply_apply]; simp
  have haeval_v0 : ∀ (f : (ZMod 2)[X]) (i : Fin (a + b)),
      (Polynomial.aeval L f) v0 i =
        match finSumFinEquiv.symm i with
        | Sum.inl x => (Polynomial.aeval (Matrix.toLin' A) f) (Pi.single ⟨0, hdp⟩ 1) x
        | Sum.inr y => (Polynomial.aeval (Matrix.toLin' B) f) (Pi.single ⟨0, hdq⟩ 1) y := by
    intro f
    refine Polynomial.induction_on' f ?_ ?_
    · intro f₁ f₂ h₁ h₂ i
      rw [map_add, LinearMap.add_apply, Pi.add_apply, h₁ i, h₂ i]
      cases finSumFinEquiv.symm i <;> simp
    · intro r c i
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Pi.smul_apply,
        hpow_lin M r, show M ^ r = fromBlocksFin' (A ^ r) 0 0 (B ^ r) from fromBlocksFin'_pow A B r]
      change c • (fromBlocksFin' (A ^ r) 0 0 (B ^ r) *ᵥ v0) i = _
      rw [hfromBlocks_mulVec]
      cases finSumFinEquiv.symm i with
      | inl x =>
        dsimp only
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Pi.smul_apply,
          hpow_lin A r]; rfl
      | inr y =>
        dsimp only
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Pi.smul_apply,
          hpow_lin B r]; rfl
  let kry : Fin (a + b) → (Fin (a + b) → ZMod 2) := fun r => (L ^ r.val) v0
  have hlin_ind : LinearIndependent (ZMod 2) kry := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let f : (ZMod 2)[X] := ∑ r : Fin (a + b), C (c r) * X ^ r.val
    have hf0 : (Polynomial.aeval L f) v0 = 0 := by
      dsimp only [f]
      rw [map_sum, LinearMap.sum_apply]
      have hterm : ∀ r : Fin (a + b),
          (Polynomial.aeval L (C (c r) * X ^ r.val)) v0 = c r • kry r := by
        intro r
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp]; rfl
      simp_rw [hterm]
      exact hc
    have hpf : p ∣ f := by
      apply companionMat_dvd_of_aeval_single_zero hdp hp rfl
      ext x
      have h := congrFun hf0 (finSumFinEquiv (Sum.inl x))
      rw [haeval_v0, Equiv.symm_apply_apply] at h
      exact h
    have hqf : q ∣ f := by
      apply companionMat_dvd_of_aeval_single_zero hdq hq rfl
      ext y
      have h := congrFun hf0 (finSumFinEquiv (Sum.inr y))
      rw [haeval_v0, Equiv.symm_apply_apply] at h
      exact h
    have hpqf : p * q ∣ f := hcop.mul_dvd hpf hqf
    have hf_zero : f = 0 := by
      by_contra hne
      rcases hpqf with ⟨g, hg⟩
      have hgne : g ≠ 0 := fun h => hne (by rw [hg, h, mul_zero])
      have hmon : (p * q).Monic := hp.mul hq
      have hdeg_pq : (p * q).natDegree = a + b := hp.natDegree_mul hq
      have hle : a + b ≤ f.natDegree := by
        rw [hg, ← hdeg_pq, hmon.natDegree_mul' hgne]; omega
      have hlt : f.natDegree < a + b := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun r _ => ?_⟩
        dsimp only [Function.comp_apply]
        by_cases hcr : c r = 0
        · simp [hcr]; omega
        · rw [Polynomial.natDegree_C_mul_X_pow _ _ hcr]; exact r.isLt
      omega
    intro r
    have hcr := congrArg (fun g : (ZMod 2)[X] => g.coeff r.val) hf_zero
    rw [Polynomial.coeff_zero, coeff_finset_sum] at hcr
    simp only [Polynomial.coeff_C_mul_X_pow] at hcr
    rw [Finset.sum_eq_single r] at hcr
    · simpa using hcr
    · intro x _ hx; exact ite_eq_right (fun h : r.val = x.val => hx (Fin.ext h.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Build a basis from the injective linear map on a finite type.
  let φ : (Fin (a + b) → ZMod 2) →ₗ[ZMod 2] (Fin (a + b) → ZMod 2) :=
    (Fintype.linearCombination (ZMod 2) kry)
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    funext r
    exact Fintype.linearIndependent_iff.mp hlin_ind c hc r
  have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
  let e : (Fin (a + b) → ZMod 2) ≃ₗ[ZMod 2] (Fin (a + b) → ZMod 2) :=
    LinearEquiv.ofBijective φ hφ_bij
  let bas : Module.Basis (Fin (a + b)) (ZMod 2) (Fin (a + b) → ZMod 2) :=
    Module.Basis.ofEquivFun e.symm
  have hbas : ∀ r : Fin (a + b), bas r = kry r := by
    intro r
    apply e.symm.injective
    have h1 : e.symm (bas r) = Pi.single r 1 := by simp [bas]
    rw [h1]
    apply e.injective
    rw [e.apply_symm_apply]
    change φ (Pi.single r 1) = kry r
    simp [φ, Fintype.linearCombination_apply]
  obtain ⟨d, hd⟩ : ∃ d, a + b = d + 1 := ⟨a + b - 1, by omega⟩
  let σd : Fin (a + b) ≃ Fin (d + 1) := finCongr hd
  let bas' : Module.Basis (Fin (d + 1)) (ZMod 2) (Fin (a + b) → ZMod 2) := bas.reindex σd
  have hshift : ∀ j : Fin d, L (bas' j.castSucc) = bas' j.succ := by
    intro j
    simp only [bas', Module.Basis.reindex_apply, hbas, kry, σd, finCongr_symm, finCongr_apply]
    change L ((L ^ j.val) v0) = (L ^ (j.val + 1)) v0
    rw [pow_succ', mul_apply_eq_comp]
  have hann : (Polynomial.aeval L (p * q)) (bas' 0) = 0 := by
    have h0 : bas' 0 = v0 := by
      simp only [bas', Module.Basis.reindex_apply, hbas, kry, σd, finCongr_symm, finCongr_apply]
      change (L ^ 0) v0 = v0; simp
    rw [h0]
    ext i
    rw [haeval_v0]
    cases finSumFinEquiv.symm i with
    | inl x =>
      dsimp only
      rw [mul_comm, map_mul, mul_apply_eq_comp, companionMat_aeval_single_zero hdp hp rfl, map_zero]
      rfl
    | inr y =>
      dsimp only
      rw [map_mul, mul_apply_eq_comp, companionMat_aeval_single_zero hdq hq rfl, map_zero]
      rfl
  have hmat := toMatrix_eq_companionMat_of_krylov bas' L (hp.mul hq)
    ((hp.natDegree_mul hq).trans hd) hshift hann
  have hmat_orig : LinearMap.toMatrix bas bas L = companionMat (a + b) (p * q) := by
    ext i j
    have h1 := congrFun (congrFun hmat (σd i)) (σd j)
    rw [LinearMap.toMatrix_apply] at h1
    rw [LinearMap.toMatrix_apply]
    simp only [bas', Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      Equiv.symm_apply_apply] at h1
    rw [h1, companionMat_apply, companionMat_apply]
    simp only [σd, finCongr_apply, Fin.val_cast, hd]
  exact exists_gl_conj_of_basis M (companionMat (a + b) (p * q)) bas hmat_orig


end Papers.arxiv_2510_04921
