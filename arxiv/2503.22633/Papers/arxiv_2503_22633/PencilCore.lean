module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Papers.arxiv_2503_22633.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pencil Multiplication Restrictions and Dense Orbit of `pencilTensor c`

This module formalizes:
* `lemma_ranksab` (Lemma 3.6): `unitTensor3 (a + b - 1)` restricts to `polyMulTensor a b`.
* `lemma_ranks_pencil`: specialization to `pencilTensor c`.
* `dense_glOrbit3_pencilTensor` (Lemma 3.2, `b = c - 1`): `glOrbit3 (pencilTensor c)` is dense
  in `Tensor3 2 (c - 1) c`.
-/

public section

namespace Papers.arxiv_2503_22633

open Filter Metric Topology
open scoped Matrix

/-! ### Polynomial Multiplication Restriction (`lemma_ranksab`) -/

/-- `unitTensor3 (a + b - 1)` restricts to `polyMulTensor a b` (Lemma 3.6). -/
theorem lemma_ranksab (a b : ℕ) :
    RestrictsTo3 (unitTensor3 (a + b - 1)) (polyMulTensor a b) := by
  by_cases ha : a = 0
  · refine ⟨0, 0, 0, ?_⟩
    ext i j k
    exact Fin.elim0 (ha ▸ i)
  by_cases hb : b = 0
  · refine ⟨0, 0, 0, ?_⟩
    ext i j k
    exact Fin.elim0 (hb ▸ j)
  let m : ℕ := a + b - 1
  let v : Fin m → ℂ := fun r => (r : ℂ)
  have hv_inj : Function.Injective v := fun r₁ r₂ h => by
    ext
    exact Nat.cast_injective h
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde v
  have hV_det : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff (v := v)).mpr hv_inj
  let A : Matrix (Fin a) (Fin m) ℂ := Matrix.of fun i r => (r : ℂ) ^ (i : ℕ)
  let B : Matrix (Fin b) (Fin m) ℂ := Matrix.of fun j r => (r : ℂ) ^ (j : ℕ)
  let C : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k r => V⁻¹ k r
  refine ⟨A, B, C, ?_⟩
  ext i j k
  have hmap : map3 A B C (unitTensor3 m) i j k =
      ∑ r : Fin m, A i r * B j r * C k r := by
    simp only [map3_apply, unitTensor3_apply]
    trans ∑ i' : Fin m, ∑ j' : Fin m, (if i' = j' then A i i' * B j j' * C k j' else 0)
    · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_eq_single j']
      · by_cases hij : i' = j' <;> simp [hij]
      · intro k' _ hk'
        split_ifs with h
        · exact absurd h.2.symm hk'
        · simp
      · intro hj'; exact absurd (Finset.mem_univ j') hj'
    · refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_eq_single i']
      · simp
      · intro j' _ hj'; simp [hj'.symm]
      · intro hi'; exact absurd (Finset.mem_univ i') hi'
  rw [hmap]
  have hlt : (i : ℕ) + (j : ℕ) < m := by omega
  let d : Fin m := ⟨(i : ℕ) + (j : ℕ), hlt⟩
  have hsum : ∑ r : Fin m, A i r * B j r * C k r = (V⁻¹ * V) k d := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [A, B, C, V, Matrix.of_apply, Matrix.vandermonde_apply, v]
    rw [mul_assoc, mul_comm (V⁻¹ k r), ← mul_assoc, ← pow_add]
  rw [hsum, Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det), Matrix.one_apply]
  simp only [polyMulTensor_apply, d, Fin.ext_iff]
  by_cases h : (i : ℕ) + (j : ℕ) = (k : ℕ)
  · simp [h]
  · simp [h, show ¬ (k : ℕ) = (i : ℕ) + (j : ℕ) from fun h' => h h'.symm]

/-- Specialization of `lemma_ranksab` to `pencilTensor c`. -/
theorem lemma_ranks_pencil {c : ℕ} (hc : 1 ≤ c) :
    RestrictsTo3 (unitTensor3 c) (pencilTensor c) := by
  have hm : 2 + (c - 1) - 1 = c := by omega
  rcases lemma_ranksab 2 (c - 1) with ⟨A, B, C, hABC⟩
  let A' : Matrix (Fin 2) (Fin c) ℂ := fun i r => A i (Fin.cast hm.symm r)
  let B' : Matrix (Fin (c - 1)) (Fin c) ℂ := fun j r => B j (Fin.cast hm.symm r)
  let C' : Matrix (Fin c) (Fin c) ℂ := fun k r => C (Fin.cast hm.symm k) (Fin.cast hm.symm r)
  refine ⟨A', B', C', ?_⟩
  ext i j k
  have h1 := congrFun (congrFun (congrFun hABC i) j) (Fin.cast hm.symm k)
  rw [show pencilTensor c i j k = polyMulTensor 2 (c - 1) i j (Fin.cast hm.symm k) from rfl, ← h1]
  simp only [map3_apply]
  let e := (Fin.castOrderIso hm.symm).toEquiv
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [e, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, A', B', C', unitTensor3_apply,
    Fin.ext_iff, Fin.val_cast]

/-! ### Pencil Kernel Minors and Dense Orbit of `pencilTensor c` -/

/-- The `m × (m + 1)` linear matrix pencil `x₀ · T₀ + T₁` over `Polynomial ℂ`. -/
@[expose] noncomputable def pencilMatrix {m : ℕ} (T : Tensor3 2 m (m + 1)) :
    Matrix (Fin m) (Fin (m + 1)) (Polynomial ℂ) :=
  Matrix.of fun j k => Polynomial.C (T 0 j k) * Polynomial.X + Polynomial.C (T 1 j k)

theorem pencilMatrix_apply {m : ℕ} (T : Tensor3 2 m (m + 1)) (j : Fin m) (k : Fin (m + 1)) :
    pencilMatrix T j k = Polynomial.C (T 0 j k) * Polynomial.X + Polynomial.C (T 1 j k) := by
  rfl

/-- The `k`-th signed `m × m` minor of `pencilMatrix T`, forming a kernel vector. -/
@[expose] noncomputable def pencilMinorVec {m : ℕ} (T : Tensor3 2 m (m + 1)) (k : Fin (m + 1)) :
    Polynomial ℂ :=
  (-1 : Polynomial ℂ) ^ (k : ℕ) * ((pencilMatrix T).submatrix id k.succAbove).det

theorem pencilMinorVec_eq {m : ℕ} (T : Tensor3 2 m (m + 1)) (k : Fin (m + 1)) :
    pencilMinorVec T k =
      (-1 : Polynomial ℂ) ^ (k : ℕ) * ((pencilMatrix T).submatrix id k.succAbove).det := by rfl

private theorem pencilMatrix_mulVec_minorVec {m : ℕ} (T : Tensor3 2 m (m + 1)) :
    (pencilMatrix T) *ᵥ (pencilMinorVec T) = 0 := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ) :=
    Matrix.vecCons (pencilMatrix T j) (pencilMatrix T)
  have hrow : A 0 = A j.succ := rfl
  have hdet0 : A.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j).symm hrow
  have hexp := Matrix.det_succ_row_zero A
  rw [hdet0] at hexp
  trans ∑ k : Fin (m + 1),
      (-1 : Polynomial ℂ) ^ (k : ℕ) * A 0 k * (A.submatrix Fin.succ k.succAbove).det
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : A.submatrix Fin.succ k.succAbove = (pencilMatrix T).submatrix id k.succAbove := by
      ext r s; rfl
    rw [hsub]
    change pencilMatrix T j k * ((-1 : Polynomial ℂ) ^ (k : ℕ) *
        ((pencilMatrix T).submatrix id k.succAbove).det) =
      (-1 : Polynomial ℂ) ^ (k : ℕ) * A 0 k * ((pencilMatrix T).submatrix id k.succAbove).det
    have hA0 : A 0 k = pencilMatrix T j k := rfl
    rw [hA0]
    ring
  · exact hexp.symm

private theorem natDegree_pencilMinorVec_le {m : ℕ} (T : Tensor3 2 m (m + 1))
    (k : Fin (m + 1)) : (pencilMinorVec T k).natDegree ≤ m := by
  unfold pencilMinorVec
  have hdeg_entry : ∀ r s, ((pencilMatrix T).submatrix id k.succAbove r s).natDegree ≤ 1 := by
    intro r s
    simp only [Matrix.submatrix_apply, id_eq, pencilMatrix, Matrix.of_apply]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_mul_le).trans
        (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X]))
      (by rw [Polynomial.natDegree_C]; exact zero_le_one))
  have hdet_deg : ((pencilMatrix T).submatrix id k.succAbove).det.natDegree ≤ m := by
    rw [Matrix.det_apply']
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
    dsimp only [Function.comp_apply]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [show ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) = Polynomial.C (Equiv.Perm.sign σ : ℂ) from
      by simp, Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ r : Fin m, ((pencilMatrix T).submatrix id k.succAbove (σ r) r).natDegree
          ≤ ∑ _r : Fin m, 1 := Finset.sum_le_sum fun r _ => hdeg_entry (σ r) r
      _ = m := by simp
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hsign : ((-1 : Polynomial ℂ) ^ (k : ℕ)).natDegree = 0 := by
    rw [show (-1 : Polynomial ℂ) = Polynomial.C (-1) from by simp, ← map_pow,
      Polynomial.natDegree_C]
  rw [hsign, zero_add]
  exact hdet_deg

/-- The `(m + 1) × (m + 1)` matrix of polynomial coefficients of `pencilMinorVec T`. -/
@[expose] noncomputable def pencilCoeffMat {m : ℕ} (T : Tensor3 2 m (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun k d => (pencilMinorVec T k).coeff d.1

theorem pencilCoeffMat_apply {m : ℕ} (T : Tensor3 2 m (m + 1)) (k d : Fin (m + 1)) :
    pencilCoeffMat T k d = (pencilMinorVec T k).coeff d.1 := by rfl

theorem pencilMinorVec_eq_sum {m : ℕ} (T : Tensor3 2 m (m + 1)) (k : Fin (m + 1)) :
    pencilMinorVec T k =
      ∑ d : Fin (m + 1), Polynomial.C (pencilCoeffMat T k d) * Polynomial.X ^ (d : ℕ) := by
  dsimp only [pencilCoeffMat, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun d => Polynomial.C ((pencilMinorVec T k).coeff d) *
      Polynomial.X ^ d) (m + 1)]
  have hsum := Polynomial.as_sum_range' (pencilMinorVec T k) (m + 1)
    (Nat.lt_succ_of_le (natDegree_pencilMinorVec_le T k))
  simpa only [Polynomial.C_mul_X_pow_eq_monomial] using hsum

private theorem pencilMinorVec_pencilTensor {m : ℕ} (k : Fin (m + 1)) :
    pencilMinorVec (pencilTensor (m + 1)) k =
      (-1 : Polynomial ℂ) ^ (k : ℕ) * Polynomial.X ^ (k : ℕ) := by
  unfold pencilMinorVec
  congr 1
  let B := (pencilMatrix (pencilTensor (m + 1))).submatrix id k.succAbove
  change B.det = Polynomial.X ^ (k : ℕ)
  rw [← Matrix.det_transpose B, Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin m), σ ≠ 1 →
      ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) * ∏ r : Fin m, Bᵀ (σ r) r = 0 := by
    intro σ hσ
    suffices hprod : ∏ r : Fin m, B r (σ r) = 0 by
      have hT : (∏ r : Fin m, Bᵀ (σ r) r) = ∏ r : Fin m, B r (σ r) :=
        Finset.prod_congr rfl fun r _ => rfl
      rw [hT, hprod, mul_zero]
    by_contra hnz
    have hent : ∀ r : Fin m, B r (σ r) ≠ 0 :=
      fun r hr => hnz (Finset.prod_eq_zero (Finset.mem_univ r) hr)
    have hmem : ∀ r : Fin m, (k.succAbove (σ r) : ℕ) = (r : ℕ) ∨
        (k.succAbove (σ r) : ℕ) = (r : ℕ) + 1 := by
      intro r
      have hne := hent r
      simp only [B, Matrix.submatrix_apply, id_eq, pencilMatrix, Matrix.of_apply,
        pencilTensor_apply, Fin.val_zero, Fin.val_one, zero_add] at hne
      by_cases h0 : (r : ℕ) = (k.succAbove (σ r) : ℕ)
      · left; exact h0.symm
      · by_cases h1 : 1 + (r : ℕ) = (k.succAbove (σ r) : ℕ)
        · right; omega
        · exfalso; apply hne
          rw [ite_eq_right h0, ite_eq_right h1]
          simp
    have hbelow : ∀ r : Fin m, (r : ℕ) < (k : ℕ) → (σ r : ℕ) = (r : ℕ) := by
      intro r hr
      suffices ∀ t : ℕ, t < k.1 → t < m →
          ∀ r : Fin m, (r : ℕ) = k.1 - 1 - t → (σ r : ℕ) = (r : ℕ) by
        exact this (k.1 - 1 - r.1) (by omega) (by omega) r (by omega)
      intro t
      induction t with
      | zero =>
        intro ht _ r₀ hr₀
        have hm0 := hmem r₀
        rcases hm0 with h_eq | h_eq
        · rcases lt_or_ge (σ r₀ : ℕ) (k : ℕ) with hsk | hsk
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hsk])] at h_eq
            exact h_eq
          · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hsk])] at h_eq
            simp at h_eq; omega
        · exfalso
          apply Fin.succAbove_ne k (σ r₀)
          ext; omega
      | succ t ih =>
        intro ht _ r₀ hr₀
        let r₁ : Fin m := ⟨r₀.1 + 1, by omega⟩
        have hr1_val : (r₁ : ℕ) = r₀.1 + 1 := rfl
        have hσr₁ : (σ r₁ : ℕ) = (r₁ : ℕ) := ih (by omega) (by omega) r₁ (by omega)
        have hσr₁_sa : (k.succAbove (σ r₁) : ℕ) = r₀.1 + 1 := by
          have hsk1 : (σ r₁ : ℕ) < (k : ℕ) := by omega
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hsk1])]
          simp [hσr₁, hr1_val]
        have hm0 := hmem r₀
        rcases hm0 with h_eq | h_eq
        · rcases lt_or_ge (σ r₀ : ℕ) (k : ℕ) with hsk | hsk
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hsk])] at h_eq
            exact h_eq
          · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hsk])] at h_eq
            simp at h_eq; omega
        · exfalso
          have hinj : k.succAbove (σ r₀) = k.succAbove (σ r₁) := Fin.ext (by omega)
          have heq_r : r₀ = r₁ := σ.injective ((Fin.succAbove_right_injective).eq_iff.mp hinj)
          have hval : (r₀ : ℕ) = (r₁ : ℕ) := congrArg Fin.val heq_r
          omega
    have habove : ∀ r : Fin m, (k : ℕ) ≤ (r : ℕ) → (σ r : ℕ) = (r : ℕ) := by
      intro r hr
      suffices ∀ d : ℕ, k.1 + d < m → ∀ r : Fin m, (r : ℕ) = k.1 + d → (σ r : ℕ) = (r : ℕ) by
        exact this (r.1 - k.1) (by omega) r (by omega)
      intro d
      induction d with
      | zero =>
        intro _ r₀ hr₀
        have hm0 := hmem r₀
        rcases hm0 with h_eq | h_eq
        · exfalso
          apply Fin.succAbove_ne k (σ r₀)
          ext; omega
        · rcases lt_or_ge (σ r₀ : ℕ) (k : ℕ) with hsk | hsk
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hsk])] at h_eq
            simp at h_eq; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hsk])] at h_eq
            simp at h_eq; omega
      | succ d ih =>
        intro hd r₀ hr₀
        let r₁ : Fin m := ⟨k.1 + d, by omega⟩
        have hr1_val : (r₁ : ℕ) = k.1 + d := rfl
        have hσr₁ : (σ r₁ : ℕ) = (r₁ : ℕ) := ih (by omega) r₁ hr1_val
        have hσr₁_sa : (k.succAbove (σ r₁) : ℕ) = k.1 + d + 1 := by
          have hsk1 : (k : ℕ) ≤ (σ r₁ : ℕ) := by omega
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hsk1])]
          simp [hσr₁, hr1_val]
        have hm0 := hmem r₀
        rcases hm0 with h_eq | h_eq
        · exfalso
          have hinj : k.succAbove (σ r₀) = k.succAbove (σ r₁) := Fin.ext (by omega)
          have heq_r : r₀ = r₁ := σ.injective ((Fin.succAbove_right_injective).eq_iff.mp hinj)
          have hval : (r₀ : ℕ) = (r₁ : ℕ) := congrArg Fin.val heq_r
          omega
        · rcases lt_or_ge (σ r₀ : ℕ) (k : ℕ) with hsk | hsk
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hsk])] at h_eq
            simp at h_eq; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hsk])] at h_eq
            simp at h_eq; omega
    apply hσ
    ext r
    rcases lt_or_ge (r : ℕ) (k : ℕ) with hr | hr
    · exact hbelow r hr
    · exact habove r hr
  rw [Finset.sum_eq_single 1 (fun σ _ hσ => by simpa using hterm σ hσ)
    (fun h1 => absurd (Finset.mem_univ 1) h1)]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
    Matrix.transpose_apply]
  have hdiag : ∀ r : Fin m, B r r = if (r : ℕ) < (k : ℕ) then Polynomial.X else 1 := by
    intro r
    simp only [B, Matrix.submatrix_apply, id_eq, pencilMatrix, Matrix.of_apply, pencilTensor_apply]
    rcases lt_or_ge (r : ℕ) (k : ℕ) with hr | hr
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hr]), ite_eq_left hr]
      have h0 : (0 : ℕ) + (r : ℕ) = (r.castSucc : ℕ) := by simp
      simp [h0]
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hr]),
        ite_eq_right (not_lt.mpr hr)]
      have h1 : (1 : ℕ) + (r : ℕ) = (r.succ : ℕ) := by simp; omega
      simp [h1]
  calc
    ∏ r : Fin m, B r r
        = ∏ r : Fin m, (if (r : ℕ) < (k : ℕ) then Polynomial.X else 1) :=
          Finset.prod_congr rfl fun r _ => hdiag r
    _ = ∏ r ∈ (Finset.univ : Finset (Fin m)).filter (fun r : Fin m => (r : ℕ) < (k : ℕ)),
          Polynomial.X := by
          rw [Finset.prod_filter]
    _ = Polynomial.X ^ ((Finset.univ : Finset (Fin m)).filter
          (fun r : Fin m => (r : ℕ) < (k : ℕ))).card := Finset.prod_const Polynomial.X
    _ = Polynomial.X ^ (k : ℕ) := by
          congr 1
          have hk_le : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
          have hcard : ((Finset.univ : Finset (Fin m)).filter
              (fun r : Fin m => (r : ℕ) < (k : ℕ))) =
              (Finset.range (k : ℕ)).attach.map
                ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk_le⟩,
                  fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
            exact ⟨fun h => ⟨r.1, h, rfl⟩, fun ⟨a, ha, hae⟩ => hae ▸ ha⟩
          rw [hcard, Finset.card_map, Finset.card_attach, Finset.card_range]

private theorem pencilCoeffMat_pencilTensor {m : ℕ} :
    pencilCoeffMat (pencilTensor (m + 1)) =
      Matrix.diagonal (fun k : Fin (m + 1) => (-1 : ℂ) ^ (k : ℕ)) := by
  ext k d
  simp only [pencilCoeffMat, Matrix.of_apply, pencilMinorVec_pencilTensor, Matrix.diagonal_apply]
  have hsign : (-1 : Polynomial ℂ) ^ (k : ℕ) = Polynomial.C ((-1 : ℂ) ^ (k : ℕ)) := by simp
  rw [hsign, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; apply h₂; exact Fin.ext h₁.symm
  · exfalso; apply h₁; exact (congrArg Fin.val h₂).symm
  · rfl

theorem pencilCoeffMat_det_pencilTensor {m : ℕ} :
    (pencilCoeffMat (pencilTensor (m + 1))).det ≠ 0 := by
  rw [pencilCoeffMat_pencilTensor, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (by norm_num)

private theorem mem_glOrbit3_of_pencilCoeffMat_det_ne_zero {m : ℕ}
    {T : Tensor3 2 m (m + 1)} (hdet : (pencilCoeffMat T).det ≠ 0) :
    T ∈ glOrbit3 (pencilTensor (m + 1)) := by
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := pencilCoeffMat T
  let T₀ : Matrix (Fin m) (Fin (m + 1)) ℂ := Matrix.of fun j k => T 0 j k
  let T₁ : Matrix (Fin m) (Fin (m + 1)) ℂ := Matrix.of fun j k => T 1 j k
  have hrel : ∀ j : Fin m,
      (∀ d : Fin m, (T₀ * R) j d.castSucc + (T₁ * R) j d.succ = 0) ∧
      (T₁ * R) j 0 = 0 ∧ (T₀ * R) j (Fin.last m) = 0 := by
    intro j
    have hmul0 := congrFun (pencilMatrix_mulVec_minorVec T) j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hmul0
    have hexpand : ∑ k : Fin (m + 1), pencilMatrix T j k * pencilMinorVec T k =
        Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k 0) +
        (∑ d : Fin m, Polynomial.C (∑ k : Fin (m + 1),
          (T₀ j k * R k d.castSucc + T₁ j k * R k d.succ)) * Polynomial.X ^ (d.1 + 1)) +
        Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k (Fin.last m)) * Polynomial.X ^ (m + 1) := by
      have hsub : ∀ k : Fin (m + 1), pencilMatrix T j k * pencilMinorVec T k =
          ∑ d : Fin (m + 1), (Polynomial.C (T₀ j k * R k d) * Polynomial.X ^ (d.1 + 1) +
            Polynomial.C (T₁ j k * R k d) * Polynomial.X ^ d.1) := by
        intro k
        rw [pencilMinorVec_eq_sum]
        simp only [pencilMatrix, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        change (Polynomial.C (T₀ j k) * Polynomial.X + Polynomial.C (T₁ j k)) *
            (Polynomial.C (R k d) * Polynomial.X ^ (d : ℕ)) = _
        rw [add_mul, map_mul, map_mul]
        ring
      simp_rw [hsub, Finset.sum_add_distrib]
      have hS0 : (∑ k : Fin (m + 1), ∑ d : Fin (m + 1),
          Polynomial.C (T₀ j k * R k d) * Polynomial.X ^ (d.1 + 1)) =
          (∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k x.castSucc) *
            Polynomial.X ^ (x.1 + 1)) +
          Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k (Fin.last m)) *
            Polynomial.X ^ (m + 1) := by
        rw [Finset.sum_comm, Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc, ← Finset.sum_mul, ← map_sum]
      have hS1 : (∑ k : Fin (m + 1), ∑ d : Fin (m + 1),
          Polynomial.C (T₁ j k * R k d) * Polynomial.X ^ d.1) =
          Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k 0) +
          ∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k x.succ) *
            Polynomial.X ^ (x.1 + 1) := by
        rw [Finset.sum_comm, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, ← Finset.sum_mul, ← map_sum]
      rw [hS0, hS1]
      have ha : (∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k x.castSucc) *
          Polynomial.X ^ (x.1 + 1)) +
          (∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k x.succ) *
            Polynomial.X ^ (x.1 + 1)) =
          ∑ d : Fin m, Polynomial.C (∑ k : Fin (m + 1),
            (T₀ j k * R k d.castSucc + T₁ j k * R k d.succ)) * Polynomial.X ^ (d.1 + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← add_mul, ← map_add, ← Finset.sum_add_distrib]
      calc
        (∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k x.castSucc) *
            Polynomial.X ^ (x.1 + 1)) +
            Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k (Fin.last m)) *
              Polynomial.X ^ (m + 1) +
            (Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k 0) +
              ∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k x.succ) *
                Polynomial.X ^ (x.1 + 1))
            = Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k 0) +
                ((∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k x.castSucc) *
                    Polynomial.X ^ (x.1 + 1)) +
                  ∑ x : Fin m, Polynomial.C (∑ k : Fin (m + 1), T₁ j k * R k x.succ) *
                    Polynomial.X ^ (x.1 + 1)) +
                Polynomial.C (∑ k : Fin (m + 1), T₀ j k * R k (Fin.last m)) *
                  Polynomial.X ^ (m + 1) := by ring
        _ = _ := by rw [ha]; simp_rw [Finset.sum_add_distrib]
    rw [hexpand] at hmul0
    let coeffHom (n : ℕ) : Polynomial ℂ →+ ℂ :=
      ⟨⟨fun p => p.coeff n, Polynomial.coeff_zero n⟩, fun p q => Polynomial.coeff_add p q n⟩
    have hcoeff_sum : ∀ (f : Fin m → Polynomial ℂ) (n : ℕ),
        (∑ x : Fin m, f x).coeff n = ∑ x : Fin m, (f x).coeff n := fun f n =>
      map_sum (coeffHom n) f Finset.univ
    refine ⟨fun d => ?_, ?_, ?_⟩
    · have hc := congrArg (fun p : Polynomial ℂ => p.coeff (d.1 + 1)) hmul0
      rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right (Nat.succ_ne_zero d.1), zero_add, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by omega : d.1 + 1 ≠ m + 1), add_zero] at hc
      rw [hcoeff_sum] at hc
      have hsingle : ∀ d' : Fin m, (Polynomial.C (∑ k : Fin (m + 1),
          (T₀ j k * R k d'.castSucc + T₁ j k * R k d'.succ)) *
            Polynomial.X ^ (d'.1 + 1)).coeff (d.1 + 1) =
          if d' = d then ∑ k : Fin (m + 1), (T₀ j k * R k d'.castSucc + T₁ j k * R k d'.succ)
          else 0 := by
        intro d'
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h₁ h₂ h₂
        · rfl
        · exfalso; apply h₂; ext; omega
        · exfalso; apply h₁; simp [h₂]
        · rfl
      simp_rw [hsingle] at hc
      rw [Finset.sum_ite_eq'] at hc
      simp only [Finset.mem_univ, ite_true] at hc
      simpa only [Matrix.mul_apply, T₀, T₁, Matrix.of_apply, mul_add,
        Finset.sum_add_distrib] using hc
    · have hc := congrArg (fun p : Polynomial ℂ => p.coeff 0) hmul0
      rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by omega : 0 ≠ m + 1), add_zero] at hc
      rw [hcoeff_sum] at hc
      have h0sum : ∑ x : Fin m, (Polynomial.C (∑ k : Fin (m + 1),
          (T₀ j k * R k x.castSucc + T₁ j k * R k x.succ)) *
            Polynomial.X ^ (x.1 + 1)).coeff 0 = 0 := Finset.sum_eq_zero fun x _ => by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : 0 ≠ x.1 + 1)]
      rw [h0sum, add_zero] at hc
      simpa only [Matrix.mul_apply, T₁, Matrix.of_apply] using hc
    · have hc := congrArg (fun p : Polynomial ℂ => p.coeff (m + 1)) hmul0
      rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right (by omega : (m + 1) ≠ 0), zero_add, Polynomial.coeff_C_mul_X_pow,
        ite_eq_left rfl] at hc
      rw [hcoeff_sum] at hc
      have hmsum : ∑ x : Fin m, (Polynomial.C (∑ k : Fin (m + 1),
          (T₀ j k * R k x.castSucc + T₁ j k * R k x.succ)) *
            Polynomial.X ^ (x.1 + 1)).coeff (m + 1) = 0 := Finset.sum_eq_zero fun x _ => by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : m + 1 ≠ x.1 + 1)]
      rw [hmsum, zero_add] at hc
      simpa only [Matrix.mul_apply, T₀, Matrix.of_apply] using hc
  let U : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j d => (T₀ * R) j d.castSucc
  have hU_det : U.det ≠ 0 := by
    intro hU0
    have hUT0 : Uᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hU0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hUT0 with ⟨α, hα_ne, hα_mul⟩
    have hα_U : ∀ d : Fin m, ∑ j : Fin m, α j * (T₀ * R) j d.castSucc = 0 := by
      intro d
      have hd := congrFun hα_mul d
      simpa only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply, U,
        Matrix.of_apply, mul_comm] using hd
    have hα_T₀R : α ᵥ* (T₀ * R) = 0 := by
      ext d
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      refine Fin.lastCases ?_ (fun d' => hα_U d') d
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [(hrel j).2.2, mul_zero]
    have hα_T₁R : α ᵥ* (T₁ * R) = 0 := by
      ext d
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      refine Fin.cases ?_ (fun d' => ?_) d
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [(hrel j).2.1, mul_zero]
      · have hsum0 : ∑ j : Fin m, α j * ((T₀ * R) j d'.castSucc + (T₁ * R) j d'.succ) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [(hrel j).1 d', mul_zero]
        simp_rw [mul_add, Finset.sum_add_distrib, hα_U d', zero_add] at hsum0
        exact hsum0
    have hR_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hdet)
    have hα_T₀ : α ᵥ* T₀ = 0 := by
      calc α ᵥ* T₀ = α ᵥ* (T₀ * (R * R⁻¹)) := by rw [hR_inv, Matrix.mul_one]
        _ = (α ᵥ* (T₀ * R)) ᵥ* R⁻¹ := by rw [← Matrix.mul_assoc, Matrix.vecMul_vecMul]
        _ = 0 := by rw [hα_T₀R, Matrix.zero_vecMul]
    have hα_T₁ : α ᵥ* T₁ = 0 := by
      calc α ᵥ* T₁ = α ᵥ* (T₁ * (R * R⁻¹)) := by rw [hR_inv, Matrix.mul_one]
        _ = (α ᵥ* (T₁ * R)) ᵥ* R⁻¹ := by rw [← Matrix.mul_assoc, Matrix.vecMul_vecMul]
        _ = 0 := by rw [hα_T₁R, Matrix.zero_vecMul]
    have hα_M : ∀ k : Fin (m + 1), ∑ j : Fin m, Polynomial.C (α j) * pencilMatrix T j k = 0 := by
      intro k
      have h0k := congrFun hα_T₀ k
      have h1k := congrFun hα_T₁ k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, T₀, T₁, Matrix.of_apply] at h0k h1k
      simp only [pencilMatrix, Matrix.of_apply, mul_add, ← mul_assoc, ← map_mul,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, h0k, h1k, map_zero, zero_mul,
        add_zero]
    rcases Function.ne_iff.mp hα_ne with ⟨j₀, hj₀⟩
    have hv_zero : ∀ k : Fin (m + 1), pencilMinorVec T k = 0 := by
      intro k
      unfold pencilMinorVec
      suffices hdetM : ((pencilMatrix T).submatrix id k.succAbove).det = 0 by rw [hdetM, mul_zero]
      have hmul_det : Polynomial.C (α j₀) * ((pencilMatrix T).submatrix id k.succAbove).det =
        0 := by
        let M_upd := Matrix.updateRow ((pencilMatrix T).submatrix id k.succAbove) j₀
          (Polynomial.C (α j₀) • ((pencilMatrix T).submatrix id k.succAbove j₀))
        have hdet1 : M_upd.det = Polynomial.C (α j₀) *
            ((pencilMatrix T).submatrix id k.succAbove).det := by
          rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
        have hrow_eq : (∑ r : Fin m, (if r = j₀ then 1 else Polynomial.C (α r)) •
            M_upd r) = 0 := by
          funext s
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M_upd]
          trans ∑ r : Fin m, Polynomial.C (α r) * pencilMatrix T r (k.succAbove s)
          · refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r = j₀
            · subst hr; simp [Matrix.updateRow_self]
            · simp [hr]
          · exact hα_M (k.succAbove s)
        have hdet2 : M_upd.det = 0 := by
          have hlin : LinearIndependent (Polynomial ℂ) (fun r => M_upd r) → False := fun hli => by
            let c : Fin m →₀ Polynomial ℂ :=
              Finsupp.equivFunOnFinite.symm (fun r => if r = j₀ then 1 else Polynomial.C (α r))
            have hc_sum : (Finsupp.linearCombination (Polynomial ℂ) (fun r => M_upd r)) c = 0 := by
              rw [Finsupp.linearCombination_apply]
              rw [Finsupp.sum_fintype c (fun i a => a • M_upd i) (fun _ => zero_smul _ _)]
              exact hrow_eq
            have h0 := linearIndependent_iff.mp hli c hc_sum
            have hj₀_eq : c j₀ = 0 := congrArg (fun f => f j₀) h0
            change (if j₀ = j₀ then (1 : Polynomial ℂ) else Polynomial.C (α j₀)) = 0 at hj₀_eq
            simp at hj₀_eq
          by_contra hnz
          exact hlin (Matrix.linearIndependent_rows_of_det_ne_zero hnz)
        exact hdet1.symm.trans hdet2
      exact (mul_eq_zero.mp hmul_det).resolve_left (Polynomial.C_ne_zero.mpr hj₀)
    apply hdet
    have hR0 : R 0 = 0 := by
      ext d
      simp only [R, pencilCoeffMat, Matrix.of_apply, hv_zero 0, Polynomial.coeff_zero,
        Pi.zero_apply]
    exact Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun hR0)
  let A_mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hA_det : A_mat.det ≠ 0 := by simp [A_mat]
  let A_gl := Matrix.GeneralLinearGroup.mkOfDetNeZero A_mat hA_det
  let U_gl := Matrix.GeneralLinearGroup.mkOfDetNeZero U hU_det
  let Rt_gl := Matrix.GeneralLinearGroup.mkOfDetNeZero Rᵀ (by rw [Matrix.det_transpose]; exact hdet)
  let g : GL3 2 m (m + 1) := (A_gl, U_gl⁻¹, Rt_gl)
  have hact : glAction3 g T = pencilTensor (m + 1) := by
    have hA_coe : (A_gl : Matrix (Fin 2) (Fin 2) ℂ) = A_mat := rfl
    have hUinv_coe : ((U_gl⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) :
        Matrix (Fin m) (Fin m) ℂ) = U⁻¹ := by
      have hm : ((U_gl⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ) * (U_gl : Matrix (Fin m) (Fin m) ℂ) = 1 :=
        congrArg Units.val (inv_mul_cancel U_gl)
      exact (Matrix.inv_eq_left_inv hm).symm
    have hRt_coe : (Rt_gl : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = Rᵀ := rfl
    have hU_inv : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU_det)
    have hU_T0R : U⁻¹ * (T₀ * R) = Matrix.of fun (j : Fin m) (k : Fin (m + 1)) =>
        if (j : ℕ) = (k : ℕ) then 1 else 0 := by
      ext j k
      rw [Matrix.mul_apply]
      refine Fin.lastCases ?_ (fun d => ?_) k
      · simp_rw [fun r => (hrel r).2.2, mul_zero, Finset.sum_const_zero]
        rw [Matrix.of_apply, Fin.val_last, ite_eq_right (by omega)]
      · have hU_eq : ∀ r : Fin m, (T₀ * R) r d.castSucc = U r d := fun _ => rfl
        simp_rw [hU_eq]
        rw [← Matrix.mul_apply, hU_inv, Matrix.one_apply]
        simp [Fin.ext_iff]
    have hU_T1R : U⁻¹ * (T₁ * R) = Matrix.of fun (j : Fin m) (k : Fin (m + 1)) =>
        if 1 + (j : ℕ) = (k : ℕ) then -1 else 0 := by
      ext j k
      rw [Matrix.mul_apply]
      refine Fin.cases ?_ (fun d => ?_) k
      · simp_rw [fun r => (hrel r).2.1, mul_zero, Finset.sum_const_zero]
        simp
      · have hT1_eq : ∀ r : Fin m, (T₁ * R) r d.succ = - (T₀ * R) r d.castSucc := fun r =>
          eq_neg_of_add_eq_zero_right ((hrel r).1 d)
        simp_rw [hT1_eq, mul_neg, Finset.sum_neg_distrib]
        have hU_eq : ∀ r : Fin m, (T₀ * R) r d.castSucc = U r d := fun _ => rfl
        simp_rw [hU_eq]
        rw [← Matrix.mul_apply, hU_inv, Matrix.one_apply]
        simp only [Matrix.of_apply, Fin.val_succ, add_comm 1 (j : ℕ), add_left_inj]
        by_cases h : (j : ℕ) = (d : ℕ)
        · have hj : j = d := Fin.ext h
          simp [hj]
        · have hj : j ≠ d := fun h' => h (congrArg Fin.val h')
          simp [hj, h]
    ext i j k
    simp only [glAction3_apply, map3_apply, pencilTensor_apply]
    dsimp only [g]
    rw [hA_coe, hUinv_coe, hRt_coe]
    fin_cases i <;> dsimp only
    · have hA00 : ∀ h : 0 < 2, A_mat ⟨0, h⟩ 0 = 1 := fun _ => rfl
      have hA01 : ∀ h : 0 < 2, A_mat ⟨0, h⟩ 1 = 0 := fun _ => rfl
      simp only [Fin.sum_univ_two, hA00, hA01, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add]
      have h0 : (∑ i' : Fin m, ∑ j' : Fin (m + 1), U⁻¹ j i' * Rᵀ k j' * T 0 i' j') =
          (U⁻¹ * (T₀ * R)) j k := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp only [Matrix.transpose_apply, T₀, Matrix.of_apply]; ring
      rw [h0, hU_T0R]; simp
    · have hA10 : ∀ h : 1 < 2, A_mat ⟨1, h⟩ 0 = 0 := fun _ => rfl
      have hA11 : ∀ h : 1 < 2, A_mat ⟨1, h⟩ 1 = -1 := fun _ => rfl
      simp only [Fin.sum_univ_two, hA10, hA11, zero_mul, neg_mul, one_mul, Finset.sum_const_zero,
        zero_add]
      have h1 : (∑ i' : Fin m, ∑ j' : Fin (m + 1), -(U⁻¹ j i' * Rᵀ k j' * T 1 i' j')) =
          - (U⁻¹ * (T₁ * R)) j k := by
        simp_rw [Finset.sum_neg_distrib]
        rw [Matrix.mul_apply, neg_inj]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp only [Matrix.transpose_apply, T₁, Matrix.of_apply]; ring
      rw [h1, hU_T1R]
      simp only [Matrix.of_apply, neg_ite, neg_neg, neg_zero]
  refine ⟨g⁻¹, ?_⟩
  change glAction3 g⁻¹ (pencilTensor (m + 1)) = T
  rw [← hact, ← glAction3_mul, inv_mul_cancel, glAction3_one]

/-- The `GL`-orbit of `pencilTensor c` is dense in `Tensor3 2 (c - 1) c`
(Lemma 3.2, `b = c - 1`). -/
theorem dense_glOrbit3_pencilTensor (c : ℕ) : Dense (glOrbit3 (pencilTensor c)) := by
  by_cases hc0 : c = 0
  · subst hc0
    have : Subsingleton (Tensor3 2 (0 - 1) 0) :=
      ⟨fun a b => funext fun i => funext fun j => funext fun k => Fin.elim0 k⟩
    rw [Subsingleton.eq_univ_of_nonempty ⟨_, self_mem_glOrbit3 (pencilTensor 0)⟩]
    exact dense_univ
  by_cases hc1 : c = 1
  · subst hc1
    have : Subsingleton (Tensor3 2 (1 - 1) 1) :=
      ⟨fun a b => funext fun i => funext fun j => funext fun k => Fin.elim0 j⟩
    rw [Subsingleton.eq_univ_of_nonempty ⟨_, self_mem_glOrbit3 (pencilTensor 1)⟩]
    exact dense_univ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Metric.dense_iff]
  intro T₀ ε hε
  let M_poly : Matrix (Fin m) (Fin (m + 1)) (Polynomial (Polynomial ℂ)) :=
    Matrix.of fun j k =>
      Polynomial.C ((1 - Polynomial.X) * Polynomial.C (T₀ 0 j k) +
          Polynomial.X * Polynomial.C (pencilTensor m.succ 0 j k)) * Polynomial.X +
      Polynomial.C ((1 - Polynomial.X) * Polynomial.C (T₀ 1 j k) +
          Polynomial.X * Polynomial.C (pencilTensor m.succ 1 j k))
  let v_poly (k : Fin (m + 1)) : Polynomial (Polynomial ℂ) :=
    (-1 : Polynomial (Polynomial ℂ)) ^ (k : ℕ) * (M_poly.submatrix id k.succAbove).det
  let K_poly : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ) :=
    Matrix.of fun k d => (v_poly k).coeff d.1
  let p : Polynomial ℂ := K_poly.det
  have heval_T : ∀ t : ℂ,
      p.eval t = (pencilCoeffMat ((1 - t) • T₀ + t • pencilTensor m.succ)).det := by
    intro t
    let ev : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom t
    let evP : Polynomial (Polynomial ℂ) →+* Polynomial ℂ := Polynomial.mapRingHom ev
    have hevM : M_poly.map evP = pencilMatrix ((1 - t) • T₀ + t • pencilTensor m.succ) := by
      funext j k
      change Polynomial.map ev (M_poly j k) =
        pencilMatrix ((1 - t) • T₀ + t • pencilTensor m.succ) j k
      dsimp only [M_poly, pencilMatrix, Matrix.of_apply]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      simp only [ev, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hevv : ∀ k, evP (v_poly k) =
        pencilMinorVec ((1 - t) • T₀ + t • pencilTensor m.succ) k := by
      intro k
      unfold v_poly pencilMinorVec
      rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
      congr 1; congr 1; funext j s
      exact congrFun (congrFun hevM j) (k.succAbove s)
    have hevK : K_poly.map ev = pencilCoeffMat ((1 - t) • T₀ + t • pencilTensor m.succ) := by
      ext k d
      simp only [Matrix.map_apply, K_poly, Matrix.of_apply, pencilCoeffMat, ← hevv k]
      exact (Polynomial.coeff_map ev d.1).symm
    change ev K_poly.det = _
    rw [RingHom.map_det]
    change (K_poly.map ev).det = _
    rw [hevK]
  have hp1 : p.eval 1 ≠ 0 := by
    rw [heval_T 1]
    have h1 : (1 - (1 : ℂ)) • T₀ + (1 : ℂ) • pencilTensor m.succ = pencilTensor m.succ := by
      simp
    rw [h1]
    exact pencilCoeffMat_det_pencilTensor
  have hp_ne : p ≠ 0 := fun hp0 => hp1 (by rw [hp0, Polynomial.eval_zero])
  let δ : ℝ := min (ε / (2 * (‖pencilTensor m.succ - T₀‖ + 1))) (1 / 2)
  have hδ_pos : 0 < δ := lt_min
    (div_pos hε (by positivity))
    (by norm_num)
  have hinf : Set.Infinite {t : ℂ | t ∈ Metric.ball (0 : ℂ) δ ∧ p.eval t ≠ 0} := by
    have hball_inf : (Metric.ball (0 : ℂ) δ).Infinite := by
      let f : ℕ → ℂ := fun n => (((δ / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)
      have hf_inj : Function.Injective f := fun a b h => by
        have h1 : (δ / 2) / ((a : ℝ) + 1) = (δ / 2) / ((b : ℝ) + 1) :=
          Complex.ofReal_injective h
        have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have hb_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
        have hmul := (div_eq_div_iff ha_pos.ne' hb_pos.ne').mp h1
        have hlt := half_pos hδ_pos
        have hdiff : (δ / 2) * ((b : ℝ) - (a : ℝ)) = 0 := by linarith
        have hba : (b : ℝ) - (a : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_left hlt.ne'
        exact Nat.cast_injective (R := ℝ) (by linarith)
      refine (Set.infinite_range_of_injective hf_inj).mono ?_
      rintro _ ⟨n, rfl⟩
      dsimp only [f]
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_self (le_of_lt (half_pos hδ_pos))
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt (half_lt_self hδ_pos)
    refine (hball_inf.sdiff p.roots.toFinset.finite_toSet).mono ?_
    rintro t ⟨ht_ball, ht_not⟩
    exact ⟨ht_ball, fun hev => ht_not (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp_ne).mpr hev))⟩
  rcases hinf.nonempty with ⟨t, ht_ball, ht_ne⟩
  let T : Tensor3 2 (m.succ - 1) m.succ := (1 - t) • T₀ + t • pencilTensor m.succ
  have hT_mem : T ∈ glOrbit3 (pencilTensor m.succ) :=
    mem_glOrbit3_of_pencilCoeffMat_det_ne_zero (heval_T t ▸ ht_ne)
  have hT_dist : dist T T₀ < ε := by
    rw [dist_eq_norm]
    have hsub : T - T₀ = t • (pencilTensor m.succ - T₀) := by
      dsimp only [T]
      module
    rw [hsub, norm_smul]
    have htnorm : ‖t‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using ht_ball
    have hδ_le : δ ≤ ε / (2 * (‖pencilTensor m.succ - T₀‖ + 1)) := min_le_left _ _
    calc
      ‖t‖ * ‖pencilTensor m.succ - T₀‖
          ≤ ‖t‖ * (‖pencilTensor m.succ - T₀‖ + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg t)
      _ < δ * (‖pencilTensor m.succ - T₀‖ + 1) :=
            mul_lt_mul_of_pos_right htnorm (by positivity)
      _ ≤ (ε / (2 * (‖pencilTensor m.succ - T₀‖ + 1))) *
            (‖pencilTensor m.succ - T₀‖ + 1) :=
            mul_le_mul_of_nonneg_right hδ_le (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  exact ⟨T, by simpa [Metric.mem_ball, dist_comm] using hT_dist, hT_mem⟩

end Papers.arxiv_2503_22633
