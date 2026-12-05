module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15129.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral Upper-Triangular Conjugation in $\mathrm{SL}_n(\mathbb{Z})$

This module proves the constructive integral triangularization engine underlying the normal-form
reductions of `arXiv:2507.15129` (§2.1, §3.1, §6.1, and §9): every matrix
$M \in M_n(\mathbb{Z})$ whose characteristic polynomial splits completely over $\mathbb{Z}$ as
$\prod_{i=0}^{n-1} (X - \mu_i)$ is conjugate by some $P \in \mathrm{SL}_n(\mathbb{Z})$ to an
upper triangular matrix with diagonal entries $(\mu_0, \dots, \mu_{n-1})$ in that exact
prescribed order.

## Main declarations

* `Papers.arxiv_2507_15129.exists_sl_mulVec_eq_smul_single`: constructive Bézout row reduction in
  $\mathrm{SL}_{m+1}(\mathbb{Z})$ sending any nonzero integer vector to a nonzero scalar multiple
  of the first standard basis vector.
* `Papers.arxiv_2507_15129.exists_sl_conj_matrix_upperTriangular`: general
  $\mathrm{SL}_n(\mathbb{Z})$ upper-triangular conjugation theorem for integer matrices with
  completely split characteristic polynomial and prescribed diagonal ordering.
* `Papers.arxiv_2507_15129.exists_sl_conj_upperTriangular_of_charpoly_prod`: specialization to
  elements $A \in \mathrm{SL}_n(\mathbb{Z})$.

## Source correspondence

* `main.tex` lines 109--118, 233--236, 289--301, 434--444.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_15129

open Matrix Polynomial

/-! ### Constructive Bézout reduction in $\mathrm{SL}_n(\mathbb{Z})$ -/

private def bezoutMat2 (x y : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let g : ℤ := (Int.gcd x y : ℕ)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Int.gcdA x y
    | 0, 1 => Int.gcdB x y
    | 1, 0 => -(y / g)
    | 1, 1 => x / g

private theorem det_bezoutMat2 (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (bezoutMat2 x y).det = 1 := by
  let g : ℤ := (Int.gcd x y : ℕ)
  have hg_nat : Int.gcd x y ≠ 0 := by
    rcases hxy with hx | hy
    · exact Int.gcd_ne_zero_left hx
    · exact Int.gcd_ne_zero_right hy
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr hg_nat
  have hx_eq : g * (x / g) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have hy_eq : g * (y / g) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  have hbez : g = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
  have hmul : g * ((x / g) * Int.gcdA x y + (y / g) * Int.gcdB x y) = g * 1 := by
    calc
      g * ((x / g) * Int.gcdA x y + (y / g) * Int.gcdB x y)
          = (g * (x / g)) * Int.gcdA x y + (g * (y / g)) * Int.gcdB x y := by ring
      _ = x * Int.gcdA x y + y * Int.gcdB x y := by rw [hx_eq, hy_eq]
      _ = g * 1 := by linarith
  have hdet1 : (x / g) * Int.gcdA x y + (y / g) * Int.gcdB x y = 1 :=
    mul_left_cancel₀ hg hmul
  rw [Matrix.det_fin_two]
  dsimp [bezoutMat2]
  change Int.gcdA x y * (x / g) - Int.gcdB x y * -(y / g) = 1
  linarith

private def bezoutSL2 (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨bezoutMat2 x y, det_bezoutMat2 x y hxy⟩

private theorem bezoutSL2_mulVec (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) (v : Fin 2 → ℤ)
    (hv0 : v 0 = x) (hv1 : v 1 = y) :
    (bezoutSL2 x y hxy : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      ((Int.gcd x y : ℕ) : ℤ) • Pi.single 0 1 := by
  let g : ℤ := (Int.gcd x y : ℕ)
  have hx_eq : g * (x / g) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have hy_eq : g * (y / g) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  have hbez : g = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
  have hrow1 : -(y / g * x) + x / g * y = 0 := by
    calc
      -(y / g * x) + x / g * y = -(y / g * (g * (x / g))) + (x / g) * (g * (y / g)) := by
        nth_rw 1 [← hx_eq]
        nth_rw 2 [← hy_eq]
      _ = 0 := by ring
  ext ⟨i, hi⟩
  match i with
  | 0 =>
    simp [bezoutSL2, bezoutMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0, hv1]
    linarith
  | 1 =>
    simp only [bezoutSL2, bezoutMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0, hv1]
    simpa [g] using hrow1
  | _ + 2 => omega

private def liftTailMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of (Fin.cases
    (Fin.cases 1 (fun _ ↦ 0))
    (fun i ↦ Fin.cases 0 (fun j ↦ B i j)))

@[simp]
private theorem liftTailMat_zero_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    liftTailMat B 0 0 = 1 :=
  rfl

@[simp]
private theorem liftTailMat_zero_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    liftTailMat B 0 j.succ = 0 :=
  rfl

@[simp]
private theorem liftTailMat_succ_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    liftTailMat B i.succ 0 = 0 :=
  rfl

@[simp]
private theorem liftTailMat_succ_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    liftTailMat B i.succ j.succ = B i j :=
  rfl

private theorem liftTailMat_one (n : ℕ) :
    liftTailMat (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | k + 1, l + 1 =>
    simp [liftTailMat, Matrix.one_apply, Fin.ext_iff]

private theorem liftTailMat_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    liftTailMat A * liftTailMat B = liftTailMat (A * B) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  match i, j with
  | 0, 0 => simp [liftTailMat]
  | 0, _ + 1 => simp [liftTailMat]
  | _ + 1, 0 => simp [liftTailMat]
  | k + 1, l + 1 => simp [liftTailMat, Matrix.mul_apply]

private theorem det_liftTailMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (liftTailMat B).det = B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hhead : (liftTailMat B).submatrix Fin.succ (Fin.succAbove 0) = B := by
    ext i j
    simp [liftTailMat]
  have htail :
      ∑ j : Fin n, (-1 : ℤ) ^ (j.succ : ℕ) * liftTailMat B 0 j.succ *
          ((liftTailMat B).submatrix Fin.succ j.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    simp [liftTailMat]
  rw [hhead, htail]
  simp [liftTailMat]

private def liftTailSL {n : ℕ} (U : SpecialLinearGroup (Fin n) ℤ) :
    SpecialLinearGroup (Fin (n + 1)) ℤ :=
  ⟨liftTailMat U.val, by rw [det_liftTailMat, U.prop]⟩

private theorem coe_inv_liftTailSL {n : ℕ} (U : SpecialLinearGroup (Fin n) ℤ) :
    ((liftTailSL U)⁻¹ : SpecialLinearGroup (Fin (n + 1)) ℤ).val =
      liftTailMat (U⁻¹ : SpecialLinearGroup (Fin n) ℤ).val := by
  have hinv : (liftTailSL U)⁻¹ = liftTailSL U⁻¹ := by
    apply mul_left_cancel (a := liftTailSL U)
    rw [mul_inv_cancel]
    apply Subtype.ext
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
      liftTailMat U.val * liftTailMat (U⁻¹).val
    rw [liftTailMat_mul]
    have hmul : U.val * (U⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel U)
    rw [hmul, liftTailMat_one]
  exact congrArg Subtype.val hinv

private def head2Equiv (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))

private def liftHead2Mat (m : ℕ) (G : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  (Matrix.fromBlocks G 0 0 (1 : Matrix (Fin m) (Fin m) ℤ)).submatrix
    (head2Equiv m).symm (head2Equiv m).symm

private theorem det_liftHead2Mat (m : ℕ) (G : Matrix (Fin 2) (Fin 2) ℤ) :
    (liftHead2Mat m G).det = G.det := by
  unfold liftHead2Mat
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private def liftHead2SL (m : ℕ) (G : SpecialLinearGroup (Fin 2) ℤ) :
    SpecialLinearGroup (Fin (m + 2)) ℤ :=
  ⟨liftHead2Mat m G.val, by rw [det_liftHead2Mat, G.prop]⟩

/-- Constructive Bézout row reduction: for any nonzero vector $v \in \mathbb{Z}^{m+1}$, there is
$U \in \mathrm{SL}_{m+1}(\mathbb{Z})$ sending $v$ to a nonzero multiple of $e_0$. -/
theorem exists_sl_mulVec_eq_smul_single :
    ∀ {m : ℕ} (v : Fin (m + 1) → ℤ), v ≠ 0 →
      ∃ U : SpecialLinearGroup (Fin (m + 1)) ℤ, ∃ d : ℤ,
        d ≠ 0 ∧ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) *ᵥ v = d • Pi.single 0 1
  | 0, v, hv => by
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      rw [Fin.eq_zero i, h0]
      rfl
    refine ⟨1, v 0, hv0, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    simp
  | m + 1, v, hv => by
    let w : Fin (m + 1) → ℤ := fun i ↦ v i.succ
    by_cases hw : w = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext ⟨i, hi⟩
        match i with
        | 0 => exact h0
        | k + 1 => exact congrFun hw ⟨k, Nat.lt_of_succ_lt_succ hi⟩
      refine ⟨1, v 0, hv0, ?_⟩
      ext ⟨i, hi⟩
      match i with
      | 0 => simp
      | k + 1 =>
        have hwk : v ⟨k + 1, hi⟩ = 0 := congrFun hw ⟨k, Nat.lt_of_succ_lt_succ hi⟩
        simpa using hwk
    · obtain ⟨U', d', hd', hU'⟩ := exists_sl_mulVec_eq_smul_single w hw
      let v₁ : Fin (m + 2) → ℤ := (liftTailSL U' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) *ᵥ v
      have hv₁_zero : v₁ 0 = v 0 := by
        simp [v₁, liftTailSL, liftTailMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hv₁_succ : ∀ j : Fin (m + 1),
          v₁ j.succ = (d' • (Pi.single 0 1 : Fin (m + 1) → ℤ)) j := by
        intro j
        rw [← hU']
        simp [v₁, w, liftTailSL, liftTailMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hxy : v 0 ≠ 0 ∨ d' ≠ 0 := Or.inr hd'
      let G := bezoutSL2 (v 0) d' hxy
      let U := liftHead2SL m G * liftTailSL U'
      let g : ℤ := (Int.gcd (v 0) d' : ℕ)
      have hg : g ≠ 0 := Nat.cast_ne_zero.mpr (Int.gcd_ne_zero_right hd')
      refine ⟨U, g, hg, ?_⟩
      have hmul :
          (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) *ᵥ v =
            (liftHead2SL m G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) *ᵥ v₁ := by
        simp [U, v₁, Matrix.mulVec_mulVec]
      rw [hmul]
      let e := head2Equiv m
      have he_inl0 : e (Sum.inl 0) = 0 := by
        ext
        simp [e, head2Equiv, finSumFinEquiv]
      have he_inl1 : e (Sum.inl 1) = 1 := by
        ext
        simp [e, head2Equiv, finSumFinEquiv]
      have hv₁_one : v₁ 1 = d' := by
        have h1 := hv₁_succ 0
        simpa using h1
      have hv₁_ge2 : ∀ k : Fin m, v₁ (e (Sum.inr k)) = 0 := by
        intro ⟨k, hk⟩
        have hek : e (Sum.inr ⟨k, hk⟩) = ⟨k + 2, by omega⟩ := by
          ext
          simp [e, head2Equiv, finSumFinEquiv]
          omega
        rw [hek]
        have hsucc := hv₁_succ ⟨k + 1, by omega⟩
        simpa [Fin.succ] using hsucc
      have hGvec :=
        bezoutSL2_mulVec (v 0) d' hxy (fun i : Fin 2 ↦ v₁ (e (Sum.inl i)))
          (by rw [he_inl0, hv₁_zero]) (by rw [he_inl1, hv₁_one])
      ext idx
      obtain ⟨s, rfl⟩ := e.surjective idx
      rcases s with i2 | km
      · have hlhs :
            ((liftHead2SL m G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) *ᵥ v₁) (e (Sum.inl i2)) =
              ((G : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ fun j : Fin 2 ↦ v₁ (e (Sum.inl j))) i2 := by
          change ((Matrix.fromBlocks G.val 0 0 (1 : Matrix (Fin m) (Fin m) ℤ)).submatrix
            e.symm e.symm *ᵥ v₁) (e (Sum.inl i2)) = _
          rw [Matrix.mulVec, dotProduct, ← e.sum_comp]
          simp [Fintype.sum_sum_type, hv₁_ge2, Matrix.mulVec, dotProduct]
        rw [hlhs, hGvec]
        match i2 with
        | ⟨0, _⟩ =>
          change (g • (Pi.single 0 1 : Fin 2 → ℤ)) 0 =
            (g • (Pi.single 0 1 : Fin (m + 2) → ℤ)) (e (Sum.inl 0))
          rw [he_inl0]
          simp [g]
        | ⟨1, _⟩ =>
          change (g • (Pi.single 0 1 : Fin 2 → ℤ)) 1 =
            (g • (Pi.single 0 1 : Fin (m + 2) → ℤ)) (e (Sum.inl 1))
          rw [he_inl1]
          simp
        | ⟨_ + 2, hlt⟩ => omega
      · have hlhs :
            ((liftHead2SL m G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) *ᵥ v₁) (e (Sum.inr km)) =
              0 := by
          change ((Matrix.fromBlocks G.val 0 0 (1 : Matrix (Fin m) (Fin m) ℤ)).submatrix
            e.symm e.symm *ᵥ v₁) (e (Sum.inr km)) = 0
          rw [Matrix.mulVec, dotProduct, ← e.sum_comp]
          simp [Fintype.sum_sum_type, hv₁_ge2]
        have hne0 : e (Sum.inr km) ≠ 0 := by
          intro h0
          have hcontra := e.injective (h0.trans he_inl0.symm)
          exact Sum.inr_ne_inl hcontra
        rw [hlhs]
        simp [Pi.single_eq_of_ne hne0]

/-! ### Inductive upper-triangularization over $\mathrm{SL}_n(\mathbb{Z})$ -/

private theorem charpoly_sl_conj_mat {n : ℕ} (P : SpecialLinearGroup (Fin n) ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) :
    (P.val * M * (P⁻¹).val).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc]
  have hinv : (P⁻¹ : SpecialLinearGroup (Fin n) ℤ).val * P.val = 1 :=
    congrArg Subtype.val (inv_mul_cancel P)
  rw [hinv, one_mul]

/-- Every integer matrix $M \in M_n(\mathbb{Z})$ whose characteristic polynomial splits as
$\prod_{i : \mathrm{Fin}\, n} (X - C(\mu_i))$ is conjugate by some $P \in \mathrm{SL}_n(\mathbb{Z})$
to an upper triangular matrix with diagonal $\mu$. -/
theorem exists_sl_conj_matrix_upperTriangular :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (μ : Fin n → ℤ),
      M.charpoly = (∏ i : Fin n, (X - C (μ i))) →
      ∃ P : SpecialLinearGroup (Fin n) ℤ,
        (P.val * M * (P⁻¹).val).IsUpperTriangular ∧
          ∀ i : Fin n, (P.val * M * (P⁻¹).val) i i = μ i
  | 0, _, _, _ => by
    refine ⟨1, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | n + 1, M, μ, hchar => by
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.scalar (Fin (n + 1)) (μ 0) - M
    have hdetB : B.det = 0 := by
      rw [← Matrix.eval_charpoly M (μ 0), hchar, Fin.prod_univ_succ]
      simp
    obtain ⟨v, hv_ne, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetB
    have hMv : M *ᵥ v = μ 0 • v := by
      ext i
      have hi : μ 0 * v i - (M *ᵥ v) i = 0 := by
        simpa [B, Matrix.sub_mulVec] using congrFun hBv i
      change (M *ᵥ v) i = μ 0 * v i
      linarith
    obtain ⟨U₁, d, hd, hU₁v⟩ := exists_sl_mulVec_eq_smul_single v hv_ne
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := U₁.val * M * (U₁⁻¹).val
    have hM₁_e0 : M₁ *ᵥ Pi.single 0 1 = μ 0 • Pi.single 0 1 := by
      have hinvU₁ : (U₁⁻¹ : SpecialLinearGroup (Fin (n + 1)) ℤ).val * U₁.val = 1 :=
        congrArg Subtype.val (inv_mul_cancel U₁)
      have hscaled : d • (M₁ *ᵥ Pi.single 0 1) = d • (μ 0 • Pi.single 0 1) := by
        calc
          d • (M₁ *ᵥ Pi.single 0 1)
              = M₁ *ᵥ (d • Pi.single 0 1) := (Matrix.mulVec_smul M₁ d _).symm
          _ = M₁ *ᵥ (U₁.val *ᵥ v) := by rw [← hU₁v]
          _ = (U₁.val * M * ((U₁⁻¹).val * U₁.val)) *ᵥ v := by
            simp [M₁, Matrix.mulVec_mulVec, mul_assoc]
          _ = (U₁.val * M) *ᵥ v := by rw [hinvU₁, mul_one]
          _ = U₁.val *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = U₁.val *ᵥ (μ 0 • v) := by rw [hMv]
          _ = μ 0 • (U₁.val *ᵥ v) := Matrix.mulVec_smul U₁.val (μ 0) v
          _ = μ 0 • (d • Pi.single 0 1) := by rw [hU₁v]
          _ = d • (μ 0 • Pi.single 0 1) := smul_comm (μ 0) d _
      ext i
      exact mul_left_cancel₀ hd (congrFun hscaled i)
    have hM₁_00 : M₁ 0 0 = μ 0 := by
      have h0 := congrFun hM₁_e0 0
      simpa [Matrix.mulVec_single_one] using h0
    have hM₁_col0 : ∀ j : Fin n, M₁ j.succ 0 = 0 := by
      intro j
      have hj := congrFun hM₁_e0 j.succ
      simpa [Matrix.mulVec_single_one] using hj
    let M₂ : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ M₁ i.succ j.succ
    have hcharM₂ : M₂.charpoly = ∏ j : Fin n, (X - C (μ j.succ)) := by
      have hM₁_char : M₁.charpoly = (X - C (μ 0)) * M₂.charpoly := by
        rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hsub : M₁.charmatrix.submatrix (Fin.succAbove 0) Fin.succ = M₂.charmatrix := by
          ext i j : 2
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
            rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
          · have hij_succ : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective n h)
            simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
            rw [Matrix.charmatrix_apply_ne M₁ i.succ j.succ hij_succ,
              Matrix.charmatrix_apply_ne M₂ i j hij]
        have htail :
            ∑ j : Fin n, (-1 : ℤ[X]) ^ (j.succ : ℕ) * M₁.charmatrix j.succ 0 *
                (M₁.charmatrix.submatrix j.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero ?_
          intro j _
          have hj_ne : j.succ ≠ 0 := Fin.succ_ne_zero j
          have hentry : M₁.charmatrix j.succ 0 = 0 := by
            rw [Matrix.charmatrix_apply_ne M₁ j.succ 0 hj_ne, hM₁_col0 j, map_zero, neg_zero]
          rw [hentry]
          simp
        rw [hsub, htail, add_zero, Matrix.charmatrix_apply_eq, hM₁_00]
        simp [Matrix.charpoly]
      have hprod_eq :
          (X - C (μ 0)) * M₂.charpoly = (X - C (μ 0)) * ∏ j : Fin n, (X - C (μ j.succ)) := by
        rw [← hM₁_char, charpoly_sl_conj_mat U₁ M, hchar, Fin.prod_univ_succ]
      exact mul_left_cancel₀ (Polynomial.monic_X_sub_C (μ 0)).ne_zero hprod_eq
    obtain ⟨U₂, hU₂_tri, hU₂_diag⟩ :=
      exists_sl_conj_matrix_upperTriangular M₂ (fun j ↦ μ j.succ) hcharM₂
    let P : SpecialLinearGroup (Fin (n + 1)) ℤ := liftTailSL U₂ * U₁
    have hPmat :
        P.val * M * (P⁻¹).val =
          liftTailMat U₂.val * M₁ * liftTailMat (U₂⁻¹).val := by
      have hPinv : P⁻¹ = U₁⁻¹ * (liftTailSL U₂)⁻¹ := mul_inv_rev (liftTailSL U₂) U₁
      calc
        P.val * M * (P⁻¹).val
            = (liftTailMat U₂.val * U₁.val) * M *
                ((U₁⁻¹).val * ((liftTailSL U₂)⁻¹).val) := by
              rw [hPinv]
              rfl
        _ = liftTailMat U₂.val * (U₁.val * M * (U₁⁻¹).val) *
              liftTailMat (U₂⁻¹).val := by
          rw [coe_inv_liftTailSL]
          simp [mul_assoc]
    have hsucc_entry : ∀ i j : Fin n,
        (liftTailMat U₂.val * M₁ * liftTailMat (U₂⁻¹).val) i.succ j.succ =
          (U₂.val * M₂ * (U₂⁻¹).val) i j := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [liftTailMat_zero_succ, mul_zero, zero_add, liftTailMat_succ_succ]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro s _
      congr 1
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [liftTailMat_succ_zero, zero_mul, zero_add, liftTailMat_succ_succ]
      rfl
    refine ⟨P, ?_, ?_⟩
    · rw [hPmat]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change j < i at hij
      match i, j with
      | 0, _ => omega
      | k + 1, 0 =>
        have hk0 : (⟨k + 1, hi⟩ : Fin (n + 1)) = (⟨k, Nat.lt_of_succ_lt_succ hi⟩ : Fin n).succ :=
          rfl
        have hj0 : (⟨0, hj⟩ : Fin (n + 1)) = 0 := rfl
        rw [hk0, hj0, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [liftTailMat_zero_zero, mul_one, liftTailMat_succ_zero, mul_zero,
          Finset.sum_const_zero, add_zero]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [liftTailMat_succ_zero, zero_mul, zero_add, hM₁_col0, mul_zero,
          Finset.sum_const_zero]
      | k + 1, l + 1 =>
        have hlk : (⟨l, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) <
            ⟨k, Nat.lt_of_succ_lt_succ hi⟩ :=
          Nat.lt_of_succ_lt_succ hij
        exact (hsucc_entry ⟨k, Nat.lt_of_succ_lt_succ hi⟩
          ⟨l, Nat.lt_of_succ_lt_succ hj⟩).trans (hU₂_tri hlk)
    · rw [hPmat]
      intro ⟨i, hi⟩
      match i with
      | 0 =>
        have hi0 : (⟨0, hi⟩ : Fin (n + 1)) = 0 := rfl
        rw [hi0, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [liftTailMat_zero_zero, mul_one, liftTailMat_succ_zero, mul_zero,
          Finset.sum_const_zero, add_zero]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simpa using hM₁_00
      | k + 1 =>
        exact (hsucc_entry ⟨k, Nat.lt_of_succ_lt_succ hi⟩
          ⟨k, Nat.lt_of_succ_lt_succ hi⟩).trans (hU₂_diag ⟨k, Nat.lt_of_succ_lt_succ hi⟩)

/-- Specialization of `exists_sl_conj_matrix_upperTriangular` to elements
$A \in \mathrm{SL}_n(\mathbb{Z})$. -/
theorem exists_sl_conj_upperTriangular_of_charpoly_prod {n : ℕ}
    (A : SpecialLinearGroup (Fin n) ℤ) (μ : Fin n → ℤ)
    (hchar : (A : Matrix (Fin n) (Fin n) ℤ).charpoly = ∏ i : Fin n, (X - C (μ i))) :
    ∃ P : SpecialLinearGroup (Fin n) ℤ,
      (((P * A * P⁻¹ : SpecialLinearGroup (Fin n) ℤ) :
        Matrix (Fin n) (Fin n) ℤ)).IsUpperTriangular ∧
        ∀ i : Fin n,
          (((P * A * P⁻¹ : SpecialLinearGroup (Fin n) ℤ) :
            Matrix (Fin n) (Fin n) ℤ)) i i = μ i :=
  exists_sl_conj_matrix_upperTriangular A.val μ hchar

end Papers.arxiv_2507_15129
