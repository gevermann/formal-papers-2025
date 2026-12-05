module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.KTheoreticBethe
public import Papers.arxiv_2510_21653.QuantumKPieri
public import Papers.arxiv_2510_21653.SymmetricPolynomials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# K-Theoretic Off-Shell Bethe Vectors and Eigenvector Theorem

Formalization of the K-theoretic off-shell Bethe vectors $\Psi^{\mathrm{off}}(\mathbf{x})$, the
single-box double Grothendieck identity $1 - G_{(1)}(\mathbf{x}; \mathbf{u}) =
\prod x_j / \prod u_\ell$, and the on-shell eigenvector theorem for $M(z)^T$ (`Subsection 4.4`,
lines 1250–1262) of Xingyu Cheng, Reese Lance, Nikhil Nagabandi, and Andrey Smirnov,
*Quantum Difference Equations for Grassmannians* (`arXiv:2510.21653v1`). All results are proved
under standard Lean axioms.

## Main declarations

- **Alternant & single-box identity (`Subsection 4.4`, line 1250)**: `kAlternantMat`,
  `singleBoxDiagram`, `one_sub_kAlternantMat_det_div_single`,
  `one_sub_evalDoubleGrothendieck_single`.
- **Off-shell K-theoretic Bethe vector (`Subsection 4.4`, line 1253)**: `kOffShellBetheVector`,
  `kOffShellBetheVector_apply`, `kOffShellBetheVector_eq_det_div`.
- **Quantum multiplication matrix & on-shell eigenvector theorem (`Subsection 4.4`,
  lines 1250–1261)**: `kQuantumMultMat`, `qkMOperator_basisVec_apply`,
  `kQuantumMultMat_mulVec_basisVec`, `kQuantumMultMat_mulVec_eq_sum_qkMOperator_basisVec`,
  `kQuantumMultMat_transpose_mulVec_betheVector`, `qkMOperator_transpose_betheVector`,
  `exists_kBethe_eigenvector_witness`.

## Source correspondence

- `maindraft.tex`:
  - Section 4.4 (line 1250): `kAlternantMat`, `singleBoxDiagram`,
    `one_sub_kAlternantMat_det_div_single`, `one_sub_evalDoubleGrothendieck_single`.
  - Section 4.4 (lines 1253–1261): `kOffShellBetheVector`, `kOffShellBetheVector_apply`,
    `kOffShellBetheVector_eq_det_div`, `kQuantumMultMat`, `qkMOperator_basisVec_apply`,
    `kQuantumMultMat_mulVec_basisVec`, `kQuantumMultMat_mulVec_eq_sum_qkMOperator_basisVec`,
    `kQuantumMultMat_transpose_mulVec_betheVector`, `qkMOperator_transpose_betheVector`,
    `exists_kBethe_eigenvector_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_21653

open scoped Matrix

/-! ### Private permutation & determinant helpers -/

private lemma sign_finRotate_eq (k : ℕ) :
    Equiv.Perm.sign (finRotate k) = (-1 : ℤˣ) ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [← Fin.cycleRange_last, Fin.sign_cycleRange]; simp

private lemma det_updateRow_add_sum {K : Type*} [Field K] {k : ℕ} (M : Matrix (Fin k) (Fin k) K)
    (i₀ : Fin k) {ι : Type*} (s : Finset ι) (c : ι → K) (r : ι → Fin k)
    (hr : ∀ d ∈ s, r d ≠ i₀) :
    (M.updateRow i₀ (M i₀ + ∑ d ∈ s, c d • M (r d))).det = M.det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : r a ≠ i₀ := hr a (Finset.mem_insert_self a s)
    have hupd : M.updateRow i₀ (M i₀ + ∑ d ∈ insert a s, c d • M (r d)) =
        (M.updateRow i₀ (M i₀ + ∑ d ∈ s, c d • M (r d))).updateRow i₀
          ((M.updateRow i₀ (M i₀ + ∑ d ∈ s, c d • M (r d))) i₀ +
            c a • (M.updateRow i₀ (M i₀ + ∑ d ∈ s, c d • M (r d))) (r a)) := by
      ext i j; by_cases hi : i = i₀
      · subst hi; simp [Finset.sum_insert ha, ha_ne]; ring
      · simp [hi]
    rw [hupd, Matrix.det_updateRow_add_smul_self _ ha_ne.symm,
      ih fun d hd ↦ hr d (Finset.mem_insert_of_mem hd)]

/-! ### Subsection 4.4: Grothendieck Alternant and Single-Box Identity -/

/-- Explicit $k \times k$ Grothendieck alternant matrix with $(i, p)$ entry
$x_p^i (x_p \mid u)^{\lambda_i + k - 1 - i}$ (`Subsection 4.4`, eq. `(\ref{gdetformula})`),
identifying `kAlternantMat` with `grothendieckAlternantMat`. -/
abbrev kAlternantMat {K : Type*} [Field K] (k : ℕ) (x : Fin k → K) (u : ℕ → K)
    (lam : YoungDiagram) : Matrix (Fin k) (Fin k) K :=
  grothendieckAlternantMat k x u lam

/-- Single-box Young diagram `(1)` (`Subsection 4.4`, line 1250). -/
def singleBoxDiagram : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ 1) antitone_const

theorem singleBoxDiagram_def :
    singleBoxDiagram = YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ 1) antitone_const :=
  (rfl)

private lemma rowLen_singleBoxDiagram (i : ℕ) :
    singleBoxDiagram.rowLen i = if i = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simpa [singleBoxDiagram] using
      YoungDiagram.rowLen_ofRowLensFin (fun _ : Fin 1 ↦ 1) antitone_const ⟨0, by omega⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hip))]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (fun _ : Fin 1 ↦ 1) antitone_const hip

private lemma det_trailing_kFallingFact_eq_monomial {K : Type*} [Field K] {k : ℕ} (r : ℕ)
    (M : Matrix (Fin k) (Fin k) K) (x : Fin k → K) (u : ℕ → K)
    (hM : ∀ i : Fin k, r ≤ i.val → ∀ p : Fin k,
      M i p = (x p) ^ i.val * kFallingFact (x p) u (k - 1 - i.val)) :
    M.det = (Matrix.of fun i p : Fin k ↦ if r ≤ i.val then (x p) ^ i.val else M i p).det := by
  have hexp : ∀ m : ℕ, ∃ c : Fin m → K,
      ∀ y : K, kFallingFact y u m = 1 + ∑ d : Fin m, c d * y ^ (d.val + 1) := by
    intro m; induction m with
    | zero => exact ⟨fun d ↦ Fin.elim0 d, fun _ ↦ by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      let c' : Fin (m + 1) → K := fun d ↦
        (if hd : d.val < m then c ⟨d.val, hd⟩ else 0) -
          (if hd0 : d.val = 0 then (u m)⁻¹ else c ⟨d.val - 1, by omega⟩ * (u m)⁻¹)
      refine ⟨c', fun y ↦ ?_⟩
      have hsplit1 : (∑ d : Fin (m + 1),
          (if hd : d.val < m then c ⟨d.val, hd⟩ else 0) * y ^ (d.val + 1)) =
          ∑ d : Fin m, c d * y ^ (d.val + 1) := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
      have hsplit2 : (∑ d : Fin (m + 1),
          (if hd0 : d.val = 0 then (u m)⁻¹ else c ⟨d.val - 1, by omega⟩ * (u m)⁻¹) *
            y ^ (d.val + 1)) =
          (u m)⁻¹ * y + ∑ d : Fin m, c d * (u m)⁻¹ * y ^ (d.val + 2) := by
        rw [Fin.sum_univ_succ]; simp
      have hsum_c' : ∑ d : Fin (m + 1), c' d * y ^ (d.val + 1) =
          (∑ d : Fin m, c d * y ^ (d.val + 1)) -
            ((u m)⁻¹ * y + ∑ d : Fin m, c d * (u m)⁻¹ * y ^ (d.val + 2)) := by
        simp_rw [c', sub_mul, Finset.sum_sub_distrib, hsplit1, hsplit2]
      have hmul_sum : (∑ d : Fin m, c d * y ^ (d.val + 1)) * (y / u m) =
          ∑ d : Fin m, c d * (u m)⁻¹ * y ^ (d.val + 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [div_eq_mul_inv, pow_succ]; ring
      rw [kFallingFact_succ, hc y, hsum_c', mul_sub, mul_one, add_mul, hmul_sum]; ring
  have hind : ∀ m : ℕ, m ≤ k - r →
      M.det = (Matrix.of fun i p : Fin k ↦ if k - m ≤ i.val then (x p) ^ i.val else M i p).det := by
    intro m hm; induction m with
    | zero =>
      congr 1; ext i p; have hi := i.isLt
      simp
    | succ m ih =>
      rw [ih (Nat.le_of_succ_le hm)]
      let i₀ : Fin k := ⟨k - (m + 1), by omega⟩
      let M_prev := Matrix.of fun i p : Fin k ↦ if k - m ≤ i.val then (x p) ^ i.val else M i p
      obtain ⟨c, hc⟩ := hexp (k - 1 - i₀.val)
      have hrow_add : M_prev.updateRow i₀
          (M_prev i₀ + ∑ d : Fin (k - 1 - i₀.val),
            (-c d) • M_prev ⟨i₀.val + d.val + 1, by dsimp [i₀]; omega⟩) =
          Matrix.of fun i p : Fin k ↦ if k - (m + 1) ≤ i.val then (x p) ^ i.val else M i p := by
        ext i p; by_cases hi : i = i₀
        · subst hi
          simp only [M_prev, Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.of_apply, show ¬ k - m ≤ i₀.val by dsimp [i₀]; omega,
            show k - (m + 1) ≤ i₀.val by dsimp [i₀]; omega, ↓reduceIte,
            hM i₀ (by dsimp [i₀]; omega)]
          have htail : ∀ d : Fin (k - 1 - i₀.val),
              -c d * (if k - m ≤ i₀.val + d.val + 1 then (x p) ^ (i₀.val + d.val + 1)
                else M ⟨i₀.val + d.val + 1, by dsimp [i₀]; omega⟩ p) =
              -(c d * (x p) ^ (d.val + 1) * (x p) ^ i₀.val) := fun d ↦ by
            have hge : k - m ≤ i₀.val + d.val + 1 := by dsimp [i₀]; omega
            simp only [hge, ↓reduceIte, pow_add]; ring
          simp_rw [htail, Finset.sum_neg_distrib]
          rw [← Finset.sum_mul, hc (x p)]; ring
        · simp only [M_prev, Matrix.updateRow_ne hi, Matrix.of_apply]
          have hne : i.val ≠ k - (m + 1) := Fin.val_ne_of_ne hi
          by_cases h1 : k - m ≤ i.val
          · have h2 : k - (m + 1) ≤ i.val := by omega
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬ k - (m + 1) ≤ i.val := by omega
            simp only [h1, h2, ↓reduceIte]
      rw [← hrow_add]
      exact (det_updateRow_add_sum M_prev i₀ Finset.univ (fun d ↦ -c d)
        (fun d ↦ ⟨i₀.val + d.val + 1, by dsimp [i₀]; omega⟩)
        (fun d _ ↦ Fin.ne_of_val_ne (by dsimp [i₀]; omega))).symm
  have hmat_eq :
      (Matrix.of fun i p : Fin k ↦ if k - (k - r) ≤ i.val then (x p) ^ i.val else M i p) =
      Matrix.of fun i p : Fin k ↦ if r ≤ i.val then (x p) ^ i.val else M i p := by
    ext i p; simp only [Matrix.of_apply]
    by_cases h1 : r ≤ i.val
    · have h2 : k - (k - r) ≤ i.val := by omega
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ k - (k - r) ≤ i.val := by omega
      simp only [h1, h2, ↓reduceIte]
  rw [hind (k - r) le_rfl, hmat_eq]

/-- **Single-box Grothendieck bialternant ratio identity** (`Subsection 4.4`, line 1250):
for $1 \le k$ and injective $\mathbf{x}$,
$1 - \det M^G_{(1)}(\mathbf{x}; \mathbf{u}) / \prod_{i < j} (x_j - x_i) =
\prod_{j < k} x_j / \prod_{j < k} u_j$. -/
theorem one_sub_kAlternantMat_det_div_single {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) :
    1 - (kAlternantMat k x u singleBoxDiagram).det / vandermondeAsc k x =
      (∏ j : Fin k, x j) / (∏ j : Fin k, u j.val) := by
  have hvan : vandermondeAsc k x ≠ 0 := vandermondeAsc_ne_zero_of_injective hx
  have hexp_poly : ∀ m : ℕ, ∃ c : Fin m → K,
      ∀ y : K, kFallingFact y u m =
        (∑ d : Fin m, c d * y ^ d.val) +
          (-1 : K) ^ m * (∏ j ∈ Finset.range m, (u j)⁻¹) * y ^ m := by
    intro m; induction m with
    | zero => exact ⟨fun d ↦ Fin.elim0 d, fun _ ↦ by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      let lead : K := (-1 : K) ^ m * (∏ j ∈ Finset.range m, (u j)⁻¹)
      let c' : Fin (m + 1) → K := fun d ↦
        (if hd : d.val < m then c ⟨d.val, hd⟩ else lead) -
          (if hd0 : d.val = 0 then 0 else c ⟨d.val - 1, by omega⟩ * (u m)⁻¹)
      refine ⟨c', fun y ↦ ?_⟩
      have hsplit1 : (∑ d : Fin (m + 1),
          (if hd : d.val < m then c ⟨d.val, hd⟩ else lead) * y ^ d.val) =
          (∑ d : Fin m, c d * y ^ d.val) + lead * y ^ m := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
      have hsplit2 : (∑ d : Fin (m + 1),
          (if hd0 : d.val = 0 then 0 else c ⟨d.val - 1, by omega⟩ * (u m)⁻¹) * y ^ d.val) =
          ∑ d : Fin m, c d * (u m)⁻¹ * y ^ (d.val + 1) := by
        rw [Fin.sum_univ_succ]; simp
      have hsum_c' : ∑ d : Fin (m + 1), c' d * y ^ d.val =
          ((∑ d : Fin m, c d * y ^ d.val) + lead * y ^ m) -
            ∑ d : Fin m, c d * (u m)⁻¹ * y ^ (d.val + 1) := by
        simp_rw [c', sub_mul, Finset.sum_sub_distrib, hsplit1, hsplit2]
      have hmul_sum : (∑ d : Fin m, c d * y ^ d.val) * (y / u m) =
          ∑ d : Fin m, c d * (u m)⁻¹ * y ^ (d.val + 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [div_eq_mul_inv, pow_succ]; ring
      rw [kFallingFact_succ, hc y, hsum_c', Finset.prod_range_succ, pow_succ, mul_sub, mul_one,
        add_mul, hmul_sum]
      dsimp [lead]; rw [div_eq_mul_inv, pow_succ]; ring
  obtain ⟨c, hc⟩ := hexp_poly k
  have hkFalling_zero : ∀ m : ℕ, kFallingFact (0 : K) u m = 1 := fun m ↦ by
    induction m with
    | zero => exact kFallingFact_zero 0 u
    | succ m ih => rw [kFallingFact_succ, ih]; ring
  have hc0 : c ⟨0, hk⟩ = 1 := by
    have h0 := hc 0
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Fin.sum_univ_succ] at h0
    simp [hkFalling_zero] at h0
    exact h0.symm
  let i0 : Fin k := ⟨0, hk⟩
  have hdet1 := det_trailing_kFallingFact_eq_monomial 1
    (kAlternantMat k x u singleBoxDiagram) x u
    (fun i hi p ↦ by
      have hi0 : i.val ≠ 0 := by omega
      simp only [grothendieckAlternantMat_apply, rowLen_singleBoxDiagram, hi0, ↓reduceIte,
        Nat.zero_add])
  let M1 := Matrix.of fun i p : Fin k ↦
    if 1 ≤ i.val then (x p) ^ i.val else kAlternantMat k x u singleBoxDiagram i p
  have hrow_sub : M1.updateRow i0
      (M1 i0 + ∑ d : Fin (k - 1), (-c ⟨d.val + 1, by omega⟩) • M1 ⟨d.val + 1, by omega⟩) =
      Matrix.of fun i p : Fin k ↦
        if i = i0 then 1 + (-1 : K) ^ k * (∏ j : Fin k, (u j.val)⁻¹) * (x p) ^ k
        else (x p) ^ i.val := by
    ext i p; by_cases hi : i = i0
    · subst hi
      simp only [M1, Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.of_apply, ↓reduceIte, show ¬ 1 ≤ i0.val by simp [i0],
        grothendieckAlternantMat_apply, i0, rowLen_singleBoxDiagram, pow_zero, one_mul]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [Nat.succ_sub_one, show ∀ d : Fin k', 1 ≤ d.val + 1 from fun _ ↦ by omega,
        ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
      have hck := hc (x p)
      rw [Fin.sum_univ_succ, ← Fin.prod_univ_eq_prod_range (fun j ↦ (u j)⁻¹) k'.succ] at hck
      change kFallingFact (x p) u k'.succ =
        c ⟨0, hk⟩ * (x p) ^ 0 +
          (∑ x_1 : Fin k', c ⟨x_1.val + 1, by omega⟩ * (x p) ^ (x_1.val + 1)) +
          ((-1 : K) ^ k'.succ * ∏ j : Fin k'.succ, (u j.val)⁻¹) * (x p) ^ k'.succ at hck
      rw [hc0, pow_zero, mul_one] at hck
      rw [show 1 + k'.succ - 1 - 0 = k'.succ by omega, hck, add_assoc,
        add_comm (((-1 : K) ^ k'.succ * _) * _) _]
      rw [← add_assoc]; congr 1; exact add_neg_cancel_right (G := K) 1 _
    · have h1 : 1 ≤ i.val := by have := Fin.val_ne_of_ne hi; dsimp [i0] at this; omega
      simp [M1, hi, h1]
  have hdet_M1 : M1.det =
      (Matrix.of fun i p : Fin k ↦
        if i = i0 then 1 + (-1 : K) ^ k * (∏ j : Fin k, (u j.val)⁻¹) * (x p) ^ k
        else (x p) ^ i.val).det := by
    rw [← hrow_sub]
    exact (det_updateRow_add_sum M1 i0 Finset.univ
      (fun d : Fin (k - 1) ↦ -c ⟨d.val + 1, by omega⟩)
      (fun d : Fin (k - 1) ↦ ⟨d.val + 1, by omega⟩)
      (fun d _ ↦ Fin.ne_of_val_ne (by dsimp [i0]; omega))).symm
  let V := (Matrix.vandermonde x)ᵀ
  have hsplit_row0 : (Matrix.of fun i p : Fin k ↦
        if i = i0 then 1 + (-1 : K) ^ k * (∏ j : Fin k, (u j.val)⁻¹) * (x p) ^ k
        else (x p) ^ i.val) =
      V.updateRow i0
        (V i0 + ((-1 : K) ^ k * (∏ j : Fin k, (u j.val)⁻¹)) • fun p ↦ (x p) ^ k) := by
    ext i p; by_cases hi : i = i0
    · subst hi; simp [V, i0]
    · simp [V, hi]
  rw [hdet1]
  change 1 - M1.det / vandermondeAsc k x = _
  rw [hdet_M1, hsplit_row0, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self]
  have hV_det : V.det = vandermondeAsc k x := by
    rw [Matrix.det_transpose, ← vandermondeAsc_eq_det_vandermonde]
  rw [hV_det]
  have hrot_mat : V.updateRow i0 (fun p ↦ (x p) ^ k) =
      (V.submatrix (finRotate k).symm id) * Matrix.diagonal x := by
    ext i p
    simp only [V, Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, id_eq]
    by_cases hi : i = i0
    · subst hi
      have hrot : (finRotate k).symm i0 = ⟨k - 1, by omega⟩ := (finRotate k).injective (by
        rw [Equiv.apply_symm_apply]; ext
        simp [finRotate_apply, Fin.val_add, i0, show k - 1 + 1 = k by omega])
      simp only [Matrix.updateRow_self, hrot, show k - 1 + 1 = k by omega, ← pow_succ]
    · have hip : 1 ≤ i.val := by have := Fin.val_ne_of_ne hi; dsimp [i0] at this; omega
      have hrot : (finRotate k).symm i = ⟨i.val - 1, by omega⟩ := (finRotate k).injective (by
        rw [Equiv.apply_symm_apply]; ext
        simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt (show i.val - 1 + 1 < k by omega)]
        omega)
      simp only [Matrix.updateRow_ne hi, hrot, Matrix.transpose_apply,
        Matrix.vandermonde_apply, ← pow_succ, show i.val - 1 + 1 = i.val by omega]
  rw [hrot_mat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Equiv.Perm.sign_symm,
    sign_finRotate_eq, hV_det, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hpow : (-1 : K) ^ k * (-1 : K) ^ (k - 1) = -1 := by
    conv_lhs => lhs; rw [show k = (k - 1) + 1 by omega, pow_succ (-1 : K) (k - 1)]
    have hsq : (-1 : K) ^ (k - 1) * (-1 : K) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1 : K) * hsq
  have hprod_rew :
      ((-1 : K) ^ k * ∏ j : Fin k, (u j.val)⁻¹) *
        ((-1 : K) ^ (k - 1) * vandermondeAsc k x * ∏ i : Fin k, x i) =
      -((∏ i : Fin k, x i) * (∏ j : Fin k, (u j.val)⁻¹)) * vandermondeAsc k x := by
    calc ((-1 : K) ^ k * ∏ j : Fin k, (u j.val)⁻¹) *
          ((-1 : K) ^ (k - 1) * vandermondeAsc k x * ∏ i : Fin k, x i)
        = ((-1 : K) ^ k * (-1 : K) ^ (k - 1)) *
            ((∏ i : Fin k, x i) * (∏ j : Fin k, (u j.val)⁻¹)) * vandermondeAsc k x := by ring
      _ = -((∏ i : Fin k, x i) * (∏ j : Fin k, (u j.val)⁻¹)) * vandermondeAsc k x := by
          rw [hpow]; ring
  rw [hprod_rew, add_div, div_self hvan, mul_div_cancel_right₀ _ hvan, Finset.prod_inv_distrib,
    ← div_eq_mul_inv]
  ring

/-- **Single-box double Grothendieck identity** (`Subsection 4.4`, line 1250):
for $1 \le k$ and injective $\mathbf{x}$,
$1 - G_{(1)}(\mathbf{x}; \mathbf{u}) = \prod_{j < k} x_j / \prod_{j < k} u_j$. -/
theorem one_sub_evalDoubleGrothendieck_single {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) :
    1 - evalDoubleGrothendieck k singleBoxDiagram x u =
      (∏ j : Fin k, x j) / (∏ j : Fin k, u j.val) := by
  rw [evalDoubleGrothendieck_eq_det_div k singleBoxDiagram hx u]
  exact one_sub_kAlternantMat_det_div_single hk hx u

/-! ### Subsection 4.4: Off-Shell K-Theoretic Bethe Vectors and Eigenvector Theorem -/

private lemma kAlternantMat_extendFirstRow_det_eq_mul_stripFirstRowCol {K : Type*} [Field K]
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {x : Fin k → K}
    (hx0 : ∀ j : Fin k, x j ≠ 0) (u : ℕ → K) (z : K)
    (hbethe : KBetheEq k n x u z) (ν : YoungDiagram.BoxDiagram k (n - k))
    (hν0 : ν.1.rowLen 0 = n - k) :
    (kAlternantMat k x u (extendFirstRow k ν.1)).det =
      z * (kAlternantMat k x u (stripFirstRowCol ν.1)).det := by
  let zeroRows := Finset.univ.filter fun s : Fin k ↦ ν.1.rowLen s.val = 0
  let r₀ : ℕ := k - zeroRows.card
  have hr₀_le : r₀ ≤ k := Nat.sub_le _ _
  have hcard_ge_card : ∀ (m : ℕ) (hm : m ≤ k),
      (Finset.univ.filter fun t : Fin k ↦ m ≤ t.val).card = k - m := by
    intro m hm
    have hemb_inj : Function.Injective (fun j : Fin (k - m) ↦ (⟨m + j.val, by omega⟩ : Fin k)) :=
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    let emb : Fin (k - m) ↪ Fin k := ⟨fun j ↦ ⟨m + j.val, by omega⟩, hemb_inj⟩
    have heq : (Finset.univ.filter fun t : Fin k ↦ m ≤ t.val) = Finset.univ.map emb := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hmt ↦ ⟨⟨t.val - m, by omega⟩, Fin.ext (by dsimp [emb]; omega)⟩, ?_⟩
      rintro ⟨j, rfl⟩; dsimp [emb]; omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hr₀_iff : ∀ s : Fin k, r₀ ≤ s.val ↔ ν.1.rowLen s.val = 0 := by
    intro s
    have hsub : zeroRows = Finset.univ.filter fun t : Fin k ↦ r₀ ≤ t.val := by
      have hcard_eq :
          (Finset.univ.filter fun t : Fin k ↦ r₀ ≤ t.val).card = zeroRows.card := by
        have hle_k : zeroRows.card ≤ k :=
          (Finset.card_le_univ zeroRows).trans_eq (Fintype.card_fin k)
        rw [hcard_ge_card r₀ hr₀_le]; dsimp [r₀]; omega
      refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) hcard_eq.le
      have ht_zero : ν.1.rowLen t.val = 0 := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt; push Not at hlt
      have hsub_t : (Finset.univ.filter fun w : Fin k ↦ t.val ≤ w.val) ⊆ zeroRows :=
        fun w hw ↦ by
          have htw : t.val ≤ w.val := (Finset.mem_filter.mp hw).2
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _,
            Nat.eq_zero_of_le_zero ((ν.1.rowLen_anti t.val w.val htw).trans ht_zero.le)⟩
      have hcard_le := Finset.card_le_card hsub_t
      have ht_lt : t.val < k := t.isLt
      rw [hcard_ge_card t.val ht_lt.le] at hcard_le; dsimp [r₀] at hlt; omega
    have hmem : s ∈ zeroRows ↔ s ∈ Finset.univ.filter fun t : Fin k ↦ r₀ ≤ t.val := by rw [hsub]
    simp only [zeroRows, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.symm
  let N_ext := Matrix.of fun i p : Fin k ↦
    if max 1 r₀ ≤ i.val then (x p) ^ i.val
    else kAlternantMat k x u (extendFirstRow k ν.1) i p
  let N_str := Matrix.of fun i p : Fin k ↦
    if r₀ - 1 ≤ i.val then (x p) ^ i.val
    else kAlternantMat k x u (stripFirstRowCol ν.1) i p
  have hdet_ext : (kAlternantMat k x u (extendFirstRow k ν.1)).det = N_ext.det :=
    det_trailing_kFallingFact_eq_monomial (max 1 r₀) _ x u (fun i hi p ↦ by
      have hνi := (hr₀_iff i).mp (le_trans (le_max_right 1 r₀) hi)
      have hrow_ext : (extendFirstRow k ν.1).rowLen i.val = 0 := by
        rw [rowLen_extendFirstRow]; simp [i.isLt, show i.val ≠ 0 by omega, hνi]
      simp only [grothendieckAlternantMat_apply, hrow_ext, Nat.zero_add])
  have hdet_str : (kAlternantMat k x u (stripFirstRowCol ν.1)).det = N_str.det :=
    det_trailing_kFallingFact_eq_monomial (r₀ - 1) _ x u (fun i hi p ↦ by
      simp only [grothendieckAlternantMat_apply, rowLen_stripFirstRowCol]
      have hνi : ν.1.rowLen (i.val + 1) = 0 := if hik1 : i.val + 1 < k then
        (hr₀_iff ⟨i.val + 1, hik1⟩).mp (by dsimp only; omega)
      else YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (by omega))
      rw [hνi, Nat.zero_sub, Nat.zero_add])
  rw [hdet_ext, hdet_str]
  let P : K := ∏ q : Fin k, x q
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ hx0 q
  let colScale : Fin k → K := fun p ↦ (∏ q ∈ Finset.univ.filter (· ≠ p), x q)⁻¹
  let rowScale : Fin k → K := fun i ↦ if i.val = 0 then (-1 : K) ^ (k - 1) * z else P
  have hM_eq : N_ext = Matrix.diagonal rowScale * N_str.submatrix (finRotate k).symm id *
      Matrix.diagonal colScale := by
    ext i p
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.submatrix_apply, id_eq]
    have hcol_id : (∏ q ∈ Finset.univ.filter (· ≠ p), x q) * x p = P := by
      have herase : Finset.univ.filter (· ≠ p) = Finset.univ.erase p := by ext q; simp
      rw [herase, mul_comm, Finset.mul_prod_erase Finset.univ x (Finset.mem_univ p)]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hip
    · have hi_eq : i = ⟨0, hk1⟩ := Fin.ext hi0; subst hi_eq
      have hrot : (finRotate k).symm ⟨0, hk1⟩ = ⟨k - 1, by omega⟩ := (finRotate k).injective (by
        rw [Equiv.apply_symm_apply]; ext
        simp [finRotate_apply, Fin.val_add, show k - 1 + 1 = k by omega])
      have hcard : (Finset.univ.filter (· ≠ p)).card = k - 1 := by
        have herase : Finset.univ.filter (· ≠ p) = Finset.univ.erase p := by ext q; simp
        rw [herase, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
          Fintype.card_fin]
      simp only [rowScale, ↓reduceIte, hrot, colScale, N_ext, N_str, Matrix.of_apply,
        show ¬ max 1 r₀ ≤ 0 by omega, show r₀ - 1 ≤ k - 1 by omega,
        grothendieckAlternantMat_apply, rowLen_extendFirstRow, show 0 < k by omega, ↓reduceIte,
        hν0, pow_zero, one_mul]
      rw [show n - k + 1 + k - 1 - 0 = n by omega, ← (kBetheEq_iff k n x u z).mp hbethe p,
        Finset.prod_congr rfl (fun q _ ↦ show -x p / x q = (-1 : K) * (x p * (x q)⁻¹) by ring),
        Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_mul_distrib,
        Finset.prod_const, hcard, Finset.prod_inv_distrib]; ring
    · let i' : Fin k := ⟨i.val - 1, by omega⟩
      have hrot : (finRotate k).symm i = i' := (finRotate k).injective (by
        rw [Equiv.apply_symm_apply]; ext
        simp [finRotate_apply, Fin.val_add, i', Nat.mod_eq_of_lt (show i.val - 1 + 1 < k by omega)]
        omega)
      simp only [rowScale, Nat.ne_of_gt hip, ↓reduceIte, hrot, colScale]
      have hsucc : N_ext i p = x p * N_str i' p := by
        simp only [N_ext, N_str, Matrix.of_apply, i']
        by_cases hir : r₀ - 1 ≤ i.val - 1
        · have hir' : max 1 r₀ ≤ i.val := by omega
          simp only [hir', hir, ↓reduceIte]
          conv_lhs => rw [show i.val = (i.val - 1) + 1 by omega, pow_succ]
          ring
        · have hν_pos : 1 ≤ ν.1.rowLen i.val := by
            by_contra h0; exact hir (by have := (hr₀_iff i).mpr (by omega); omega)
          have hir' : ¬ max 1 r₀ ≤ i.val := by omega
          simp only [hir', hir, ↓reduceIte, grothendieckAlternantMat_apply, rowLen_extendFirstRow,
            ite_eq_left_iff.mpr (fun hn ↦ absurd i.isLt hn),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Nat.ne_of_gt hip)), rowLen_stripFirstRowCol,
            show i.val - 1 + 1 = i.val by omega,
            show ν.1.rowLen i.val - 1 + k - 1 - (i.val - 1) = ν.1.rowLen i.val + k - 1 - i.val
              by omega]
          rw [show (x p) ^ i.val = (x p) ^ ((i.val - 1) + 1) by congr 1; omega, pow_succ]
          ring
      rw [hsucc, ← hcol_id]
      have hcol_ne : (∏ q ∈ Finset.univ.filter (· ≠ p), x q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ ↦ hx0 q
      field_simp [hcol_ne]
  rw [hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_permute, Equiv.Perm.sign_symm, sign_finRotate_eq]
  have hrow_prod : (∏ i : Fin k, rowScale i) = (-1 : K) ^ (k - 1) * z * P ^ (k - 1) := by
    let i0 : Fin k := ⟨0, hk1⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : (∏ i ∈ Finset.univ.erase i0, rowScale i) = P ^ (k - 1) := by
      dsimp only [rowScale]
      rw [Finset.prod_congr rfl (fun i hi ↦
            ite_eq_right_iff.mpr
              (fun h0 ↦ absurd h0 (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)))),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
    simp [rowScale, i0, hrest]
  have hcol_prod : (∏ p : Fin k, colScale p) * P ^ (k - 1) = 1 := by
    have htot : (∏ p : Fin k, ∏ q ∈ Finset.univ.filter (· ≠ p), x q) * P = P ^ k := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun p _ ↦ by
        have herase : Finset.univ.filter (· ≠ p) = Finset.univ.erase p := by ext q; simp
        rw [herase, mul_comm, Finset.mul_prod_erase Finset.univ x (Finset.mem_univ p)]),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_all : (∏ p : Fin k, ∏ q ∈ Finset.univ.filter (· ≠ p), x q) = P ^ (k - 1) := by
      conv_rhs at htot => rw [show k = (k - 1) + 1 by omega, pow_succ]
      exact mul_right_cancel₀ hP_ne htot
    simp only [colScale, Finset.prod_inv_distrib, hprod_all]
    exact inv_mul_cancel₀ (pow_ne_zero _ hP_ne)
  rw [hrow_prod, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  calc ((-1 : K) ^ (k - 1) * z * P ^ (k - 1)) * ((-1 : K) ^ (k - 1) * N_str.det) *
        (∏ p : Fin k, colScale p)
      = ((-1 : K) ^ (k - 1) * (-1 : K) ^ (k - 1)) *
          ((∏ p : Fin k, colScale p) * P ^ (k - 1)) * (z * N_str.det) := by ring
    _ = z * N_str.det := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, hcol_prod, one_mul]

private def toggleFirstRow {k m : ℕ} (hk : 1 ≤ k) (lam : YoungDiagram.BoxDiagram k m)
    (hlam : lam.1.rowLen 0 < m) (ν : YoungDiagram.BoxDiagram k m)
    (hν : ν ∈ boxRookStrips k m lam) :
    YoungDiagram.BoxDiagram k m :=
  let f : Fin k → ℕ := fun i : Fin k ↦ if i.val = 0 then
    (if ν.1.rowLen 0 = lam.1.rowLen 0 then lam.1.rowLen 0 + 1 else lam.1.rowLen 0)
  else ν.1.rowLen i.val
  have hf : Antitone f := fun i j hij ↦ by
    dsimp only [f]; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte]
      have hpos : 1 ≤ j.val := by omega
      have hle := ν.1.rowLen_anti 1 j.val hpos
      have h0_rook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) 0
      simp only [zero_add] at h0_rook
      by_cases h0eq : ν.1.rowLen 0 = lam.1.rowLen 0
      · simp only [h0eq, ↓reduceIte]; omega
      · simp only [h0eq, ↓reduceIte]; omega
    · omega
    · simp only [hi, hj, ↓reduceIte]; exact ν.1.rowLen_anti i.val j.val hij
  ⟨YoungDiagram.ofRowLensFin f hf,
   YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le f hf, by
      have h0 := YoungDiagram.rowLen_ofRowLensFin f hf ⟨0, hk⟩
      dsimp only [f] at h0; rw [h0]; split_ifs <;> omega⟩⟩

private lemma rowLen_toggleFirstRow {k m : ℕ} (hk : 1 ≤ k) (lam : YoungDiagram.BoxDiagram k m)
    (hlam : lam.1.rowLen 0 < m) (ν : YoungDiagram.BoxDiagram k m)
    (hν : ν ∈ boxRookStrips k m lam) (i : ℕ) :
    (toggleFirstRow hk lam hlam ν hν).1.rowLen i =
      if i < k then
        (if i = 0 then
          (if ν.1.rowLen 0 = lam.1.rowLen 0 then lam.1.rowLen 0 + 1 else lam.1.rowLen 0)
        else ν.1.rowLen i)
      else 0 := by
  change (YoungDiagram.ofRowLensFin _ _).rowLen i = _
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hik⟩
  · simp only [hik, ↓reduceIte]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hik)

private lemma toggleFirstRow_mem {k m : ℕ} (hk : 1 ≤ k)
    {lam ν : YoungDiagram.BoxDiagram k m} (hlam : lam.1.rowLen 0 < m)
    (hν : ν ∈ boxRookStrips k m lam) :
    toggleFirstRow hk lam hlam ν hν ∈ boxRookStrips k m lam := by
  have hrook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν)
  rw [mem_boxRookStrips_iff, isRookStrip_iff]; intro i
  by_cases hi0 : i = 0
  · subst hi0; have h0 := hrook 0; have h1 := hrook 1; simp only [zero_add] at h0 ⊢
    rw [rowLen_toggleFirstRow, rowLen_toggleFirstRow]
    simp only [show 0 < k by omega, ↓reduceIte]
    by_cases hk2 : 1 < k
    · simp only [hk2, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; split_ifs <;> omega
    · simp only [hk2, ↓reduceIte]; split_ifs <;> omega
  · rw [rowLen_toggleFirstRow, rowLen_toggleFirstRow]
    by_cases hik : i < k
    · have hi := hrook i
      simp only [hik, hi0, ↓reduceIte]
      by_cases hik1 : i + 1 < k
      · simp only [hik1, show i + 1 ≠ 0 by omega, ↓reduceIte]; omega
      · simp only [hik1, ↓reduceIte]; omega
    · have hle : k ≤ i := Nat.not_lt.mp hik
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans hle)]
      simp only [hik, show ¬ i + 1 < k by omega, ↓reduceIte]; omega

private lemma toggleFirstRow_props {k m : ℕ} (hk : 1 ≤ k)
    {lam ν : YoungDiagram.BoxDiagram k m} (hlam : lam.1.rowLen 0 < m)
    (hν : ν ∈ boxRookStrips k m lam) :
    toggleFirstRow hk lam hlam ν hν ∈ boxRookStrips k m lam ∧
    toggleFirstRow hk lam hlam (toggleFirstRow hk lam hlam ν hν)
      (toggleFirstRow_mem hk hlam hν) = ν ∧
    stripFirstRowCol (toggleFirstRow hk lam hlam ν hν).1 = stripFirstRowCol ν.1 ∧
    (-1 : ℤ) ^ ((toggleFirstRow hk lam hlam ν hν).1.card - lam.1.card) =
      -((-1 : ℤ) ^ (ν.1.card - lam.1.card)) := by
  have hmem_t := toggleFirstRow_mem hk hlam hν
  have hrook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν)
  have hrook_t := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hmem_t)
  have hrow0 : ν.1.rowLen 0 = lam.1.rowLen 0 ∨ ν.1.rowLen 0 = lam.1.rowLen 0 + 1 := by
    have := hrook 0; omega
  refine ⟨hmem_t, ?_, ?_, ?_⟩
  · apply Subtype.ext; refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    simp only [rowLen_toggleFirstRow]
    by_cases hi0 : i = 0
    · subst hi0; simp only [show 0 < k by omega, ↓reduceIte]; rcases hrow0 with h | h <;> simp [h]
    · by_cases hik : i < k
      · simp [hik, hi0]
      · have hle : k ≤ i := Nat.not_lt.mp hik
        simp only [hik, ↓reduceIte]
        exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans hle)).symm
  · refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    simp only [rowLen_stripFirstRowCol, rowLen_toggleFirstRow]
    by_cases hik1 : i + 1 < k
    · simp [hik1]
    · have hle : k ≤ i + 1 := Nat.not_lt.mp hik1
      simp only [hik1, ↓reduceIte]
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans hle)]
  · have hcard_le : lam.1.card ≤ ν.1.card := by
      rw [YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
        YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le]
      exact Finset.sum_le_sum fun i _ ↦ (hrook i).1
    have hcard_t_le : lam.1.card ≤ (toggleFirstRow hk lam hlam ν hν).1.card := by
      rw [YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
        YoungDiagram.card_eq_sum_range_rowLen (toggleFirstRow hk lam hlam ν hν).1
          (toggleFirstRow hk lam hlam ν hν).colLen_zero_le]
      exact Finset.sum_le_sum fun i _ ↦ (hrook_t i).1
    have hc_ν := YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le
    have hc_t := YoungDiagram.card_eq_sum_range_rowLen (toggleFirstRow hk lam hlam ν hν).1
      (toggleFirstRow hk lam hlam ν hν).colLen_zero_le
    rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_range_one] at hc_ν hc_t
    have hrest : ∑ i ∈ Finset.Ico 1 k, (toggleFirstRow hk lam hlam ν hν).1.rowLen i =
        ∑ i ∈ Finset.Ico 1 k, ν.1.rowLen i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_Ico.mp hi; rw [rowLen_toggleFirstRow]
        simp [this.2, show i ≠ 0 by omega]
    rw [hrest, rowLen_toggleFirstRow] at hc_t
    simp only [show 0 < k by omega, ↓reduceIte] at hc_t
    rcases hrow0 with h | h
    · simp only [h, ↓reduceIte] at hc_t hc_ν
      have hdiff : (toggleFirstRow hk lam hlam ν hν).1.card - lam.1.card =
          (ν.1.card - lam.1.card) + 1 := by omega
      rw [hdiff, pow_succ]; ring
    · simp only [h, show ¬ lam.1.rowLen 0 + 1 = lam.1.rowLen 0 by omega, ↓reduceIte] at hc_t hc_ν
      have hdiff : ν.1.card - lam.1.card =
          ((toggleFirstRow hk lam hlam ν hν).1.card - lam.1.card) + 1 := by omega
      rw [hdiff, pow_succ]; ring

/-- Off-shell K-theoretic Bethe vector $\Psi^{\mathrm{off}}(\mathbf{x}) =
\sum_{\lambda \subseteq k \times (n - k)} G_\lambda(\mathbf{x}; \mathbf{u})\,\mathcal{O}_\lambda$
(`Subsection 4.4`, line 1253). -/
noncomputable def kOffShellBetheVector {K : Type*} [Field K] (k n : ℕ) (x : Fin k → K)
    (u : ℕ → K) (lam : YoungDiagram.BoxDiagram k (n - k)) : K :=
  evalDoubleGrothendieck k lam.1 x u

/-- Evaluates `kOffShellBetheVector` at `lam`. -/
@[simp] theorem kOffShellBetheVector_apply {K : Type*} [Field K] (k n : ℕ) (x : Fin k → K)
    (u : ℕ → K) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    kOffShellBetheVector k n x u lam = evalDoubleGrothendieck k lam.1 x u := by
  simp [kOffShellBetheVector]

/-- Expresses `kOffShellBetheVector` as the Grothendieck bialternant ratio when $\mathbf{x}$ is
injective (`Subsection 4.4`, eq. `(\ref{gdetformula})`). -/
theorem kOffShellBetheVector_eq_det_div {K : Type*} [Field K] (k n : ℕ)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    kOffShellBetheVector k n x u lam =
      (kAlternantMat k x u lam.1).det / vandermondeAsc k x :=
  evalDoubleGrothendieck_eq_det_div k lam.1 hx u

/-- Matrix of the K-theoretic quantum multiplication operator $M(z) = \mathcal{O}(-1) \star$
in the Schubert basis (`Subsection 4.4`, line 1253). -/
def kQuantumMultMat {K : Type*} [CommRing K] (k n : ℕ) (hk : k ≤ n) (u : ℕ → K) (z : K) :
    Matrix (YoungDiagram.BoxDiagram k (n - k)) (YoungDiagram.BoxDiagram k (n - k)) K :=
  Matrix.of fun η lam ↦
    ∑ ν ∈ boxRookStrips k (n - k) lam,
      (∏ i : Fin k, u (subsetEmb hk lam i : ℕ)) *
        ((-1 : K) ^ (ν.1.card - lam.1.card) *
          ((if η = ν then 1 else 0) - (if η.1 = stripFirstRowCol ν.1 then z else 0)))

/-- The `(η, lam)` matrix entry of `qkMOperator` in the Schubert basis `basisVec` equals
`kQuantumMultMat k n hkn u z η lam`. -/
theorem qkMOperator_basisVec_apply {K : Type*} [CommRing K] (k n : ℕ) (hkn : k ≤ n)
    (u : ℕ → K) (z : K) (lam η : YoungDiagram.BoxDiagram k (n - k)) :
    qkMOperator k n hkn u z (basisVec lam) η = kQuantumMultMat k n hkn u z η lam := by
  rw [qkMOperator_basisVec]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul,
    kQuantumMultMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 2
  have hiff : qkStripFirstRowCol ν = η ↔ η.1 = stripFirstRowCol ν.1 := by
    rw [Subtype.ext_iff, val_qkStripFirstRowCol, eq_comm]
  have hterm1 : basisVec (R := K) ν η = if η = ν then 1 else 0 := by
    by_cases h1 : η = ν
    · subst h1; simp only [basisVec_self, ↓reduceIte]
    · simp only [basisVec_of_ne h1, h1, ↓reduceIte]
  have hterm2 : basisVec (R := K) (qkStripFirstRowCol ν) η =
      if η.1 = stripFirstRowCol ν.1 then 1 else 0 := by
    by_cases h2 : η.1 = stripFirstRowCol ν.1
    · have h2' : qkStripFirstRowCol ν = η := hiff.mpr h2
      rw [h2', basisVec_self, ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    · have h2' : η ≠ qkStripFirstRowCol ν := fun h ↦ h2 (hiff.mp h.symm)
      rw [basisVec_of_ne h2', ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  rw [hterm1, hterm2]
  split_ifs <;> ring

/-- Action of `kQuantumMultMat k n hkn u z` on a Schubert basis vector `basisVec lam` agrees
with `qkMOperator`. -/
theorem kQuantumMultMat_mulVec_basisVec {K : Type*} [CommRing K] (k n : ℕ) (hkn : k ≤ n)
    (u : ℕ → K) (z : K) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (kQuantumMultMat k n hkn u z).mulVec (basisVec lam) =
      qkMOperator k n hkn u z (basisVec lam) := by
  ext η
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single lam]
  · simp [qkMOperator_basisVec_apply]
  · intro μ _ hμ; simp [basisVec_of_ne hμ]
  · intro hmem; exact absurd (Finset.mem_univ lam) hmem

/-- Multiplication by `kQuantumMultMat k n hkn u z` expands in the Schubert basis as the linear
combination of `qkMOperator` basis actions. -/
theorem kQuantumMultMat_mulVec_eq_sum_qkMOperator_basisVec {K : Type*} [CommRing K]
    (k n : ℕ) (hkn : k ≤ n) (u : ℕ → K) (z : K)
    (v : YoungDiagram.BoxDiagram k (n - k) → K) :
    (kQuantumMultMat k n hkn u z).mulVec v =
      ∑ lam : YoungDiagram.BoxDiagram k (n - k),
        v lam • qkMOperator k n hkn u z (basisVec lam) := by
  ext η
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    qkMOperator_basisVec_apply]
  refine Finset.sum_congr rfl fun lam _ ↦ mul_comm _ _

private lemma prod_mul_kAlternantMat_det_eq_sum_rookStrips {K : Type*} [Field K]
    (k : ℕ) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) (x : Fin k → K)
    {u : ℕ → K} (hu : ∀ m : ℕ, u m ≠ 0) :
    (∏ j : Fin k, x j) * (kAlternantMat k x u lam).det =
      (∏ i : Fin k, u (lam.rowLen (k - 1 - i.val) + i.val)) *
        ∑ ν ∈ rookStrips k lam,
          (-1 : K) ^ (ν.card - lam.card) * (kAlternantMat k x u ν).det := by
  have h := congrArg (· * vandermondeAsc k x)
    (prod_mul_evalDoubleGrothendieck_eq_sum_rookStrips k hlam x hu)
  simp only [mul_assoc, Finset.sum_mul, evalDoubleGrothendieck_mul_vandermondeAsc] at h
  exact h

/-- **On-shell K-theoretic Bethe eigenvector theorem** (`Subsection 4.4`, lines 1253–1261):
for $1 \le k \le n$ and injective nonzero $\mathbf{x}$ solving `KBetheEq k n x u z` with nonzero
$u_\ell$, `kOffShellBetheVector k n x u` is an eigenvector of `(kQuantumMultMat k n hkn u z)ᵀ`
with eigenvalue $\prod_{j : \mathrm{Fin}\,k} x_j$. -/
theorem kQuantumMultMat_transpose_mulVec_betheVector {K : Type*} [Field K] {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {x : Fin k → K} (hx : Function.Injective x)
    (hx0 : ∀ j : Fin k, x j ≠ 0) {u : ℕ → K} (hu : ∀ l : ℕ, u l ≠ 0) (z : K)
    (hbethe : KBetheEq k n x u z) :
    (kQuantumMultMat k n hkn u z)ᵀ.mulVec (kOffShellBetheVector k n x u) =
      (∏ j : Fin k, x j) • kOffShellBetheVector k n x u := by
  classical
  ext lam
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kQuantumMultMat, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, kOffShellBetheVector_eq_det_div k n hx u]
  rw [Finset.sum_comm]
  have hinner : ∀ ν ∈ boxRookStrips k (n - k) lam,
      (∑ η : YoungDiagram.BoxDiagram k (n - k),
        (∏ i : Fin k, u (subsetEmb hkn lam i : ℕ)) *
          ((-1 : K) ^ (ν.1.card - lam.1.card) *
            ((if η = ν then 1 else 0) - (if η.1 = stripFirstRowCol ν.1 then z else 0))) *
          ((kAlternantMat k x u η.1).det / vandermondeAsc k x)) =
      (∏ i : Fin k, u (subsetEmb hkn lam i : ℕ)) *
        ((-1 : K) ^ (ν.1.card - lam.1.card) *
          ((kAlternantMat k x u ν.1).det -
            z * (kAlternantMat k x u (stripFirstRowCol ν.1)).det)) * (vandermondeAsc k x)⁻¹ :=
    fun ν _ ↦ by
      let ν' : YoungDiagram.BoxDiagram k (n - k) :=
        ⟨stripFirstRowCol ν.1, fitsInBox_stripFirstRowCol ν.2⟩
      have hiff : ∀ η : YoungDiagram.BoxDiagram k (n - k),
          (η.1 = stripFirstRowCol ν.1) ↔ η = ν' := fun η ↦ (@Subtype.ext_iff _ _ η ν').symm
      simp_rw [hiff]
      simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  have hpieri := prod_mul_kAlternantMat_det_eq_sum_rookStrips k lam.colLen_zero_le x hu
  simp_rw [← coe_subsetEmb_apply hkn lam] at hpieri
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := rookStrips k lam.1)
    (p := fun σ : YoungDiagram ↦ σ.FitsInBox k (n - k))
    (f := fun σ : YoungDiagram ↦
      (-1 : K) ^ (σ.card - lam.1.card) * (kAlternantMat k x u σ).det)
  have hbox_part :
      (∑ σ ∈ (rookStrips k lam.1).filter (fun σ : YoungDiagram ↦ σ.FitsInBox k (n - k)),
        (-1 : K) ^ (σ.card - lam.1.card) * (kAlternantMat k x u σ).det) =
      ∑ ν ∈ boxRookStrips k (n - k) lam,
        (-1 : K) ^ (ν.1.card - lam.1.card) * (kAlternantMat k x u ν.1).det :=
    Finset.sum_bij' (fun σ hσ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩) (fun ν _ ↦ ν.1)
      (fun σ hσ ↦ mem_boxRookStrips_iff.mpr (mem_rookStrips_iff.mp (Finset.mem_filter.mp hσ).1).1)
      (fun ν hν ↦ Finset.mem_filter.mpr ⟨val_mem_rookStrips_of_mem_boxRookStrips hν, ν.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hout_part :
      (∑ σ ∈ (rookStrips k lam.1).filter (fun σ : YoungDiagram ↦ ¬ σ.FitsInBox k (n - k)),
        (-1 : K) ^ (σ.card - lam.1.card) * (kAlternantMat k x u σ).det) =
      ∑ ν ∈ boxRookStrips k (n - k) lam,
        (-1 : K) ^ (ν.1.card - lam.1.card) *
          (-(z * (kAlternantMat k x u (stripFirstRowCol ν.1)).det)) := by
    rcases (lam.rowLen_le 0).eq_or_lt with hlam0 | hlam0
    · let e := boxRookStripsEquivOutside hk1 lam hlam0
      have hfilt :
          (rookStrips k lam.1).filter (fun σ : YoungDiagram ↦ ¬ σ.FitsInBox k (n - k)) =
          Finset.filter (fun σ : YoungDiagram ↦ ¬ σ.FitsInBox k (n - k)) (rookStrips k lam.1) := by
        ext σ; simp
      have hcomp := Equiv.sum_comp e
        (fun σ ↦ (-1 : K) ^ (σ.1.card - lam.1.card) * (kAlternantMat k x u σ.1).det)
      rw [hfilt, ← Finset.sum_coe_sort]
      convert hcomp.symm.trans ?_
      conv_rhs => rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hν : ν.1 ∈ boxRookStrips k (n - k) lam := ν.2
      have hν0 : ν.1.1.rowLen 0 = n - k := by
        have h1 := (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) 0).1
        have h2 := ν.1.rowLen_le 0
        omega
      have hcard_le : lam.1.card ≤ ν.1.1.card :=
        Finset.card_le_card (mem_boxRookStrips_iff.mp hν).le
      change (-1 : K) ^ ((e ν : YoungDiagram).card - lam.1.card) *
          (kAlternantMat k x u (e ν : YoungDiagram)).det =
        (-1 : K) ^ (ν.1.1.card - lam.1.card) *
          (-(z * (kAlternantMat k x u (stripFirstRowCol ν.1.1)).det))
      rw [coe_boxRookStripsEquivOutside_apply, card_extendFirstRow hk1 ν.1.colLen_zero_le,
        show ν.1.1.card + 1 - lam.1.card = (ν.1.1.card - lam.1.card) + 1 by omega, pow_succ,
        kAlternantMat_extendFirstRow_det_eq_mul_stripFirstRowCol
          hk1 hkn hx0 u z hbethe ν.1 hν0]
      ring
    · have hemp :
          (rookStrips k lam.1).filter (fun σ : YoungDiagram ↦ ¬ σ.FitsInBox k (n - k)) = ∅ := by
        ext σ; simp only [Finset.mem_filter, mem_rookStrips_iff, YoungDiagram.fitsInBox_iff,
          Finset.notMem_empty, iff_false, not_and, not_le]
        intro hrook hcol
        have h0 := (isRookStrip_iff.mp hrook.1 0).2.1
        omega
      rw [hemp, Finset.sum_empty]; symm
      refine Finset.sum_involution (fun ν hν ↦ toggleFirstRow hk1 lam hlam0 ν hν)
        (fun ν hν ↦ ?_) (fun ν hν _ h_eq ↦ ?_)
        (fun ν hν ↦ (toggleFirstRow_props hk1 hlam0 hν).1)
        (fun ν hν ↦ (toggleFirstRow_props hk1 hlam0 hν).2.1)
      · obtain ⟨_, _, hstrip, hsign⟩ := toggleFirstRow_props hk1 hlam0 hν
        rw [hstrip]
        have hsignK := congrArg (Int.castRingHom K) hsign
        simp only [map_pow, map_neg, map_one] at hsignK
        rw [hsignK]; ring
      · obtain ⟨_, _, _, hsign⟩ := toggleFirstRow_props hk1 hlam0 hν
        have hcard := congrArg (fun μ : YoungDiagram.BoxDiagram k (n - k) ↦ μ.1.card) h_eq
        rw [hcard] at hsign
        have hzero : (-1 : ℤ) ^ (ν.1.card - lam.1.card) = 0 := by omega
        exact pow_ne_zero _ (by decide) hzero
  have hsum_eq :
      (∑ ν ∈ boxRookStrips k (n - k) lam, (-1 : K) ^ (ν.1.card - lam.1.card) *
        ((kAlternantMat k x u ν.1).det -
          z * (kAlternantMat k x u (stripFirstRowCol ν.1)).det)) =
      ∑ σ ∈ rookStrips k lam.1,
        (-1 : K) ^ (σ.card - lam.1.card) * (kAlternantMat k x u σ).det := by
    rw [← hsplit, hbox_part, hout_part, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hsum_eq, ← hpieri, ← div_eq_mul_inv]; ring

/-- **On-shell K-theoretic Bethe eigenvector theorem for `qkMOperator`** (`Subsection 4.4`,
lines 1253–1261): for $1 \le k \le n$ and injective nonzero $\mathbf{x}$ solving
`KBetheEq k n x u z` with nonzero $u_\ell$, `kOffShellBetheVector k n x u` is an eigenvector of
the transpose of `qkMOperator k n hkn u z` with eigenvalue $\prod_{j : \mathrm{Fin}\,k} x_j$. -/
theorem qkMOperator_transpose_betheVector {K : Type*} [Field K] {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {x : Fin k → K} (hx : Function.Injective x)
    (hx0 : ∀ j : Fin k, x j ≠ 0) {u : ℕ → K} (hu : ∀ l : ℕ, u l ≠ 0) (z : K)
    (hbethe : KBetheEq k n x u z) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    ∑ η : YoungDiagram.BoxDiagram k (n - k),
      qkMOperator k n hkn u z (basisVec lam) η * kOffShellBetheVector k n x u η =
    (∏ j : Fin k, x j) * kOffShellBetheVector k n x u lam := by
  have h := congrFun
    (kQuantumMultMat_transpose_mulVec_betheVector hk1 hkn hx hx0 hu z hbethe) lam
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa only [qkMOperator_basisVec_apply] using h

/-- Non-vacuity witness for the on-shell K-theoretic Bethe eigenvector theorem on
$\mathrm{Gr}(2, 4)$ (`Subsection 4.4`, lines 1253–1261). -/
theorem exists_kBethe_eigenvector_witness :
    ∃ (x : Fin 2 → ℂ) (u : ℕ → ℂ) (z : ℂ),
      Function.Injective x ∧
      (∀ j : Fin 2, x j ≠ 0) ∧
      (∀ l : ℕ, u l ≠ 0) ∧
      z ≠ 0 ∧
      KBetheEq 2 4 x u z ∧
      (kQuantumMultMat 2 4 (by omega) u z)ᵀ.mulVec (kOffShellBetheVector 2 4 x u) =
        (∏ j : Fin 2, x j) • kOffShellBetheVector 2 4 x u ∧
      ∀ lam : YoungDiagram.BoxDiagram 2 (4 - 2),
        ∑ η : YoungDiagram.BoxDiagram 2 (4 - 2),
          qkMOperator 2 4 (by omega) u z (basisVec lam) η * kOffShellBetheVector 2 4 x u η =
        (∏ j : Fin 2, x j) * kOffShellBetheVector 2 4 x u lam := by
  obtain ⟨x, u, z, hx, hx0, _, _, hu0, hz, _, hbethe⟩ := exists_kBetheEq_complex_saddlePoint_witness
  exact ⟨x, u, z, hx, hx0, hu0, hz, hbethe,
    kQuantumMultMat_transpose_mulVec_betheVector (by omega) (by omega) hx hx0 hu0 z hbethe,
    fun lam ↦ qkMOperator_transpose_betheVector (by omega) (by omega) hx hx0 hu0 z hbethe lam⟩

end Papers.arxiv_2510_21653
