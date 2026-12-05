module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhigang Jia, Meiyue Shao, Yanjun Shao, "On
   Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
   Problem", arXiv:2511.02232, https://arxiv.org/abs/2511.02232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02232.AedWindowStep

/-!
# Quaternion Aggressive Early Deflation (AED): Full Partitioning and Hessenberg Reduction

This module completes the formalization of the three-stage quaternion aggressive early deflation
(AED) procedure in Section 4.2 of Jia, Shao, and Shao (`arXiv:2511.02232`) in Lean with standard
axioms, building on `AedWindowStep`:

1. **Stage 2 — Full convergence testing, deflation, and bubble-up partition
   (`exists_aed_stageTwo_partition`)**: Starting from an AED spike-Schur matrix
   `H₁ : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]` (`IsAedSpikeSchurForm p w H₁`), iteratively
   testing the bottom spike entry `aedSpikeVec p (u + k) M_p ⟨u + k - 1, _⟩` against threshold
   `0 ≤ τ`:
   - if `deflateCrit` accepts truncation (`‖s_{u+k-1}‖ ≤ τ`), zeroing the bottom spike entry via
     `deflateBottomSpike` adds at most `τ` to the cumulative Frobenius backward error and moves the
     decoupled diagonal entry into the trailing deflated Schur block;
   - otherwise, bubbling the bottom diagonal entry up to the top-left of the active window via
     `exists_aed_bubbleUp_bottom` preserves unitary similarity, the leading `p × p` Hessenberg
     block, and the spike-Schur invariant while incrementing the undeflatable count `u` to `u + 1`.
   After `w` steps, the window is partitioned into `u` undeflatable and `d` deflated eigenvalues
   (`u + d = w`) with total Frobenius perturbation bounded by `d * τ`.
2. **Stage 3 — Hessenberg reduction of the undeflatable part (`exists_quaternion_aed`)**:
   Composing Stage 1 (`exists_aed_stageOne`), Stage 2 (`exists_aed_stageTwo_partition`), and
   unitary Hessenberg reduction (`exists_quatUpperHessenberg`) on the leading `(p + u) × (p + u)`
   undeflatable submatrix embedded via `embedLeadingUnitary (p + u) d Q_u` yields a unitary
   similarity matrix `Q_aed` and deflated matrix `H_aed` whose leading `(p + u) × (p + u)` block is
   upper Hessenberg, whose trailing `d × d` block is in `IsQuatSchurForm` with zero lower-left
   coupling block, and whose backward Frobenius error is bounded by `d * τ`.
3. **Joint intended-domain non-vacuity witness (`aedBenchmarkHessenberg`,
   `exists_nonHermitian_fin_three_aed`)**: Explicit verification of all hypotheses and conclusions
   of `exists_quaternion_aed` on a concrete $3 \times 3$ non-Hermitian unreduced upper Hessenberg
   quaternion matrix.

## Main declarations

* `Papers.arxiv_2511_02232.exists_aed_stageTwo_partition`: full Stage 2 undeflatable/deflated
  partitioning with cumulative Frobenius perturbation bound `d * τ`.
* `Papers.arxiv_2511_02232.exists_quaternion_aed`: end-to-end three-stage quaternion aggressive
  early deflation theorem.
* `Papers.arxiv_2511_02232.aedBenchmarkHessenberg`,
  `Papers.arxiv_2511_02232.exists_nonHermitian_fin_three_aed`: joint non-vacuity witness on a
  concrete $3 \times 3$ non-Hermitian unreduced upper Hessenberg matrix.

## Source correspondence

* `allinone.tex`, Section 4.2 (`\label{subsec:AED}`,
  lines 681–750):
  - Stage 2 loop, convergence test, deflation, and bubble-up via Algorithm 5 (lines 698–707):
    `exists_aed_stageTwo_partition`.
  - Stage 3, Hessenberg reduction of the undeflatable part and overall AED output (lines 709–712):
    `exists_quaternion_aed`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2511_02232

private theorem sum_fin_add_split (m d : ℕ) (f : Fin (m + d) → ℍ[ℝ]) :
    ∑ k : Fin (m + d), f k =
      (∑ i : Fin m, f (Fin.castAdd d i)) + (∑ j : Fin d, f (Fin.natAdd m j)) := by
  rw [← Fin.sum_univ_add]

private theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem norm_sq_eq_re_star_mul_self (q : ℍ[ℝ]) : ‖q‖ ^ 2 = (star q * q).re := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  simp

private theorem quatFrobNorm_mul_left_of_unitary {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (U * X).quatFrobNorm = X.quatFrobNorm := by
  have hU_l : Uᴴ * U = 1 := by
    have h := (Unitary.mem_iff.mp hU).1
    rwa [Matrix.star_eq_conjTranspose] at h
  refine (sq_eq_sq₀ (Matrix.quatFrobNorm_nonneg _) (Matrix.quatFrobNorm_nonneg _)).mp ?_
  rw [Matrix.quatFrobNorm_sq, Matrix.quatFrobNorm_sq]
  have hsum :
      (∑ j : Fin n, ∑ i : Fin n, ‖(U * X) i j‖ ^ 2) =
        ∑ j : Fin n, (∑ k : Fin n, ∑ l : Fin n,
          star (X k j) * (Uᴴ * U) k l * X l j).re := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [norm_sq_eq_re_star_mul_self, Matrix.mul_apply, star_sum, star_mul,
      Finset.sum_mul, Finset.mul_sum, ← re_sum, Matrix.conjTranspose_apply]
    congr 1
    rw [Finset.sum_comm (f := fun i x ↦ ∑ i_1, star (X i_1 j) * star (U i i_1) * (U i x * X x j)),
      Finset.sum_comm (f := fun k l ↦ ∑ i, star (X k j) * (star (U i k) * U i l) * X l j)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc]
  rw [Finset.sum_comm, hsum, Finset.sum_comm (f := fun i j ↦ ‖X i j‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hU_l, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_sq_eq_re_star_mul_self, re_sum]

private theorem quatFrobNorm_conj_of_unitary {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (Uᴴ * X * U).quatFrobNorm = X.quatFrobNorm := by
  have hUH : Uᴴ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  calc
    (Uᴴ * X * U).quatFrobNorm = ((Uᴴ * X * U)ᴴ).quatFrobNorm :=
      (Matrix.quatFrobNorm_conjTranspose _).symm
    _ = (Uᴴ * (Xᴴ * U)).quatFrobNorm := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (Xᴴ * U).quatFrobNorm := quatFrobNorm_mul_left_of_unitary hUH _
    _ = ((Xᴴ * U)ᴴ).quatFrobNorm := (Matrix.quatFrobNorm_conjTranspose _).symm
    _ = (Uᴴ * X).quatFrobNorm := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = X.quatFrobNorm := quatFrobNorm_mul_left_of_unitary hUH X

private theorem frobNorm_reindex_eq {m n : ℕ} (e : Fin m ≃ Fin n)
    (A : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    (Matrix.reindex e e A).quatFrobNorm = A.quatFrobNorm := by
  rw [Matrix.quatFrobNorm_def, Matrix.quatFrobNorm_def]
  congr 1
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e.symm]
  rfl

private theorem frobNorm_castAdd_block_eq (m d : ℕ)
    (A : Matrix (Fin (m + d)) (Fin (m + d)) ℍ[ℝ])
    (B : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (htop : ∀ (i j : Fin m), A (Fin.castAdd d i) (Fin.castAdd d j) = B i j)
    (hbot : ∀ (i : Fin d) (j : Fin (m + d)), A (Fin.natAdd m i) j = 0)
    (hright : ∀ (i : Fin m) (j : Fin d), A (Fin.castAdd d i) (Fin.natAdd m j) = 0) :
    A.quatFrobNorm = B.quatFrobNorm := by
  rw [Matrix.quatFrobNorm_def, Matrix.quatFrobNorm_def]
  congr 1
  simp only [Fin.sum_univ_add, hbot, hright, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, htop]

private theorem reindex_mul_self {m n : ℕ} (e : Fin m ≃ Fin n)
    (A B : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))).symm

private theorem reindex_mem_unitary {m n : ℕ} (e : Fin m ≃ Fin n)
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ])) :
    Matrix.reindex e e U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  have h1 : Matrix.reindex e e (1 : Matrix (Fin m) (Fin m) ℍ[ℝ]) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.reindex_apply, Matrix.one_apply]
  rw [Matrix.conjTranspose_reindex, ← reindex_mul_self, ← reindex_mul_self, hU.1, hU.2, h1]
  exact ⟨rfl, rfl⟩

private theorem conj_mul_apply {n : ℕ} (Q H : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i j : Fin n) :
    (Qᴴ * H * Q) i j = ∑ r : Fin n, ∑ s : Fin n, star (Q r i) * H r s * Q s j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem embedLeadingUnitary_conj_blocks (m d : ℕ)
    (Q : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (H : Matrix (Fin (m + d)) (Fin (m + d)) ℍ[ℝ]) :
    let Q_full := embedLeadingUnitary m d Q
    (Q_fullᴴ * H * Q_full).submatrix (Fin.castAdd d) (Fin.castAdd d) =
        Qᴴ * H.submatrix (Fin.castAdd d) (Fin.castAdd d) * Q ∧
      (Q_fullᴴ * H * Q_full).submatrix (Fin.natAdd m) (Fin.natAdd m) =
        H.submatrix (Fin.natAdd m) (Fin.natAdd m) ∧
      ((∀ (i : Fin d) (j : Fin m), H (Fin.natAdd m i) (Fin.castAdd d j) = 0) →
        ∀ (i : Fin d) (j : Fin m),
          (Q_fullᴴ * H * Q_full) (Fin.natAdd m i) (Fin.castAdd d j) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.submatrix_apply, conj_mul_apply]
    rw [sum_fin_add_split m d]
    simp only [embedLeadingUnitary_natAdd_castAdd, star_zero, zero_mul, Finset.sum_const_zero,
      add_zero, embedLeadingUnitary_castAdd_castAdd]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_fin_add_split m d]
    simp only [embedLeadingUnitary_natAdd_castAdd, mul_zero, Finset.sum_const_zero, add_zero,
      embedLeadingUnitary_castAdd_castAdd]
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.submatrix_apply, conj_mul_apply]
    rw [sum_fin_add_split m d]
    simp only [embedLeadingUnitary_castAdd_natAdd, star_zero, zero_mul, Finset.sum_const_zero,
      zero_add, embedLeadingUnitary_natAdd_natAdd, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [sum_fin_add_split m d]
      simp only [embedLeadingUnitary_castAdd_natAdd, mul_zero, Finset.sum_const_zero, zero_add,
        embedLeadingUnitary_natAdd_natAdd, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs; simp [hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro hzero i j
    simp only [conj_mul_apply]
    rw [sum_fin_add_split m d]
    simp only [embedLeadingUnitary_castAdd_natAdd, star_zero, zero_mul, Finset.sum_const_zero,
      zero_add, embedLeadingUnitary_natAdd_natAdd, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [sum_fin_add_split m d]
      simp only [embedLeadingUnitary_natAdd_castAdd, mul_zero, Finset.sum_const_zero, add_zero,
        embedLeadingUnitary_castAdd_castAdd]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hzero i r, zero_mul]
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem submatrix_castAdd_conj_of_fix (p w : ℕ)
    {Q H : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]}
    (hQ_fix : ∀ a b : Fin (p + w), a.val < p ∨ b.val < p → Q a b = if a = b then 1 else 0) :
    (Qᴴ * H * Q).submatrix (Fin.castAdd w) (Fin.castAdd w) =
      H.submatrix (Fin.castAdd w) (Fin.castAdd w) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, conj_mul_apply]
  rw [Finset.sum_eq_single (Fin.castAdd w i)]
  · rw [hQ_fix (Fin.castAdd w i) (Fin.castAdd w i) (Or.inl (by simp))]
    simp only [↓reduceIte, star_one, one_mul]
    rw [Finset.sum_eq_single (Fin.castAdd w j)]
    · rw [hQ_fix (Fin.castAdd w j) (Fin.castAdd w j) (Or.inl (by simp))]
      simp only [↓reduceIte, mul_one]
    · intro s _ hs
      rw [hQ_fix s (Fin.castAdd w j) (Or.inr (by simp)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r _ hr
    rw [hQ_fix r (Fin.castAdd w i) (Or.inr (by simp)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr), star_zero]
    simp only [zero_mul, Finset.sum_const_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### 1. Stage 2 full convergence testing, deflation, and bubble-up partition -/

/-- **Stage 2 of quaternion AED (iterative convergence test, deflation, and bubble-up)**:
given `H₁ : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]` in `IsAedSpikeSchurForm p w H₁` and a
deflation test `deflateCrit` bounded by threshold `τ`, iterating through all `w` eigenvalues of
the AED window produces a partition `u + d = w` into `u` undeflatable and `d` deflated
eigenvalues, a unitary similarity matrix `Q₂`, and a block-upper-triangular matrix `H₂_tilde`
whose leading `p × p` block is unchanged, whose trailing `d × d` block is in `IsQuatSchurForm`
with zero lower-left `d × (p + u)` coupling block, and whose backward Frobenius perturbation error
satisfies `‖H₂_tilde - Matrix.reindex e.symm e.symm (Q₂ᴴ * H₁ * Q₂)‖_F ≤ d * τ`. -/
theorem exists_aed_stageTwo_partition (p w : ℕ) {τ : ℝ}
    (deflateCrit : ∀ (k : ℕ) (_hk : 0 < k),
      Matrix (Fin (p + k)) (Fin (p + k)) ℍ[ℝ] → Bool)
    (hcrit : ∀ (k : ℕ) (hk : 0 < k) (M : Matrix (Fin (p + k)) (Fin (p + k)) ℍ[ℝ]),
      deflateCrit k hk M = true → ‖aedSpikeVec p k M ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩‖ ≤ τ)
    {H₁ : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]}
    (hH₁ : IsAedSpikeSchurForm p w H₁) :
    ∃ (u d : ℕ) (hud : u + d = w)
      (Q₂ : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ])
      (H₂_tilde : Matrix (Fin ((p + u) + d)) (Fin ((p + u) + d)) ℍ[ℝ]),
      let e : Fin ((p + u) + d) ≃ Fin (p + w) := finCongr (by omega)
      Q₂ ∈ unitary (Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) ∧
      (Q₂ᴴ * H₁ * Q₂).submatrix (Fin.castAdd w) (Fin.castAdd w) =
        H₁.submatrix (Fin.castAdd w) (Fin.castAdd w) ∧
      (H₂_tilde - Matrix.reindex e.symm e.symm (Q₂ᴴ * H₁ * Q₂)).quatFrobNorm ≤ (d : ℝ) * τ ∧
      IsQuatSchurForm (H₂_tilde.submatrix (Fin.natAdd (p + u)) (Fin.natAdd (p + u))) ∧
      ∀ (i : Fin d) (j : Fin (p + u)),
        H₂_tilde (Fin.natAdd (p + u) i) (Fin.castAdd d j) = 0 := by
  have hloop : ∀ (k u d : ℕ) (hud : u + d + k = w)
      (Q_acc : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ])
      (H_acc : Matrix (Fin ((p + u + k) + d)) (Fin ((p + u + k) + d)) ℍ[ℝ]),
      Q_acc ∈ unitary (Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) →
      (Q_accᴴ * H₁ * Q_acc).submatrix (Fin.castAdd w) (Fin.castAdd w) =
        H₁.submatrix (Fin.castAdd w) (Fin.castAdd w) →
      (H_acc - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
        (Q_accᴴ * H₁ * Q_acc)).quatFrobNorm ≤ (d : ℝ) * τ →
      IsAedSpikeSchurForm p (u + k)
        (Matrix.reindex (finCongr (Nat.add_assoc p u k)) (finCongr (Nat.add_assoc p u k))
          (H_acc.submatrix (Fin.castAdd d) (Fin.castAdd d))) →
      IsQuatSchurForm
        (H_acc.submatrix (Fin.natAdd (p + u + k)) (Fin.natAdd (p + u + k))) →
      (∀ (i : Fin d) (j : Fin (p + u + k)),
        H_acc (Fin.natAdd (p + u + k) i) (Fin.castAdd d j) = 0) →
      ∃ (u' d' : ℕ) (hud' : u' + d' = w)
        (Q₂ : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ])
        (H₂_tilde : Matrix (Fin ((p + u') + d')) (Fin ((p + u') + d')) ℍ[ℝ]),
        let e : Fin ((p + u') + d') ≃ Fin (p + w) := finCongr (by omega)
        Q₂ ∈ unitary (Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) ∧
        (Q₂ᴴ * H₁ * Q₂).submatrix (Fin.castAdd w) (Fin.castAdd w) =
          H₁.submatrix (Fin.castAdd w) (Fin.castAdd w) ∧
        (H₂_tilde - Matrix.reindex e.symm e.symm (Q₂ᴴ * H₁ * Q₂)).quatFrobNorm ≤ (d' : ℝ) * τ ∧
        IsQuatSchurForm (H₂_tilde.submatrix (Fin.natAdd (p + u')) (Fin.natAdd (p + u'))) ∧
        ∀ (i : Fin d') (j : Fin (p + u')),
          H₂_tilde (Fin.natAdd (p + u') i) (Fin.castAdd d' j) = 0 := by
    intro k
    induction k with
    | zero =>
      intro u d hud Q_acc H_acc hQ hlead herr _ hschur hzero
      refine ⟨u, d, by omega, Q_acc, H_acc, hQ, hlead, ?_, ?_, ?_⟩
      · simpa using herr
      · simpa using hschur
      · intro i j; exact hzero i j
    | succ k ih =>
      intro u d hud Q_acc H_acc hQ hlead herr hspike hschur hzero
      let M_act : Matrix (Fin ((p + u) + (k + 1))) (Fin ((p + u) + (k + 1))) ℍ[ℝ] :=
        H_acc.submatrix (Fin.castAdd d) (Fin.castAdd d)
      let e_act : Fin ((p + u) + (k + 1)) ≃ Fin (p + (u + (k + 1))) :=
        finCongr (Nat.add_assoc p u (k + 1))
      let M_p : Matrix (Fin (p + (u + (k + 1)))) (Fin (p + (u + (k + 1)))) ℍ[ℝ] :=
        Matrix.reindex e_act e_act M_act
      have hk_pos : 0 < u + (k + 1) := by omega
      by_cases htest : deflateCrit (u + (k + 1)) hk_pos M_p = true
      · -- Branch 1: Deflate the bottom spike entry at index `p + u + k`, increasing `d` to `d + 1`.
        let M_p' := deflateBottomSpike p (u + (k + 1)) hk_pos M_p
        let M_act' := Matrix.reindex e_act.symm e_act.symm M_p'
        let e_next : Fin ((p + u + k) + (d + 1)) ≃ Fin ((p + u + (k + 1)) + d) :=
          finCongr (by omega)
        let H_next : Matrix (Fin ((p + u + k) + (d + 1))) (Fin ((p + u + k) + (d + 1))) ℍ[ℝ] :=
          Matrix.of fun i j ↦
            if hi : i.val < p + u + (k + 1) then
              if hj : j.val < p + u + (k + 1) then
                M_act' ⟨i.val, hi⟩ ⟨j.val, hj⟩
              else
                H_acc (e_next i) (e_next j)
            else
              H_acc (e_next i) (e_next j)
        have hstep_norm :
            (H_next - Matrix.reindex e_next.symm e_next.symm H_acc).quatFrobNorm ≤ τ := by
          have hdiff_act :
              (H_next - Matrix.reindex e_next.symm e_next.symm H_acc).quatFrobNorm =
                (M_act' - M_act).quatFrobNorm := by
            rw [← frobNorm_reindex_eq e_next
              (H_next - Matrix.reindex e_next.symm e_next.symm H_acc)]
            refine frobNorm_castAdd_block_eq (p + u + (k + 1)) d _ (M_act' - M_act) ?_ ?_ ?_
            · intro a b
              have ha_lt : (e_next.symm (Fin.castAdd d a)).val < p + u + (k + 1) := by simp [e_next]
              have hb_lt : (e_next.symm (Fin.castAdd d b)).val < p + u + (k + 1) := by simp [e_next]
              have ha_eq : (⟨(e_next.symm (Fin.castAdd d a)).val, ha_lt⟩ :
                  Fin ((p + u) + (k + 1))) = a := by ext; simp [e_next]
              have hb_eq : (⟨(e_next.symm (Fin.castAdd d b)).val, hb_lt⟩ :
                  Fin ((p + u) + (k + 1))) = b := by ext; simp [e_next]
              dsimp only [H_next]
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
                Matrix.of_apply, ha_lt, hb_lt, ↓reduceDIte, ha_eq, hb_eq, Equiv.symm_symm,
                Equiv.apply_symm_apply]
              rfl
            · intro a j
              have hi_not : ¬ (e_next.symm (Fin.natAdd (p + u + (k + 1)) a)).val <
                  p + u + (k + 1) := by simp [e_next]
              simp [H_next, Matrix.reindex_apply, Matrix.sub_apply, hi_not]
            · intro a b
              have hi_lt : (e_next.symm (Fin.castAdd d a)).val < p + u + (k + 1) := by simp [e_next]
              have hj_not : ¬ (e_next.symm (Fin.natAdd (p + u + (k + 1)) b)).val <
                  p + u + (k + 1) := by simp [e_next]
              simp [H_next, Matrix.reindex_apply, Matrix.sub_apply, hi_lt, hj_not]
          have hre_diff : M_act' - M_act = Matrix.reindex e_act.symm e_act.symm (M_p' - M_p) := by
            refine Matrix.ext fun i j ↦ ?_
            simp [M_act', M_p, Matrix.sub_apply, Matrix.reindex_apply]
          have hsym_norm :
              (M_p' - M_p).quatFrobNorm =
                (M_p - deflateBottomSpike p (u + (k + 1)) hk_pos M_p).quatFrobNorm := by
            have hneg : M_p' - M_p = -(M_p - deflateBottomSpike p (u + (k + 1)) hk_pos M_p) := by
              simp [M_p', neg_sub]
            rw [hneg, Matrix.quatFrobNorm_neg]
          rw [hdiff_act, hre_diff, frobNorm_reindex_eq, hsym_norm,
            frobNorm_sub_deflateBottomSpike]
          exact hcrit (u + (k + 1)) hk_pos M_p htest
        have herr_next :
            (H_next - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
              (Q_accᴴ * H₁ * Q_acc)).quatFrobNorm ≤ ((d + 1 : ℕ) : ℝ) * τ := by
          have hsplit :
              H_next - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
                (Q_accᴴ * H₁ * Q_acc) =
              (H_next - Matrix.reindex e_next.symm e_next.symm H_acc) +
                Matrix.reindex e_next.symm e_next.symm
                  (H_acc - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
                    (Q_accᴴ * H₁ * Q_acc)) := by
            refine Matrix.ext fun i j ↦ ?_
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_symm]
            have he_eq : (finCongr (by omega : (p + u + k) + (d + 1) = p + w)) i =
                (finCongr (by omega : (p + u + (k + 1)) + d = p + w)) (e_next i) := by
              ext; simp [e_next]
            have he_eq' : (finCongr (by omega : (p + u + k) + (d + 1) = p + w)) j =
                (finCongr (by omega : (p + u + (k + 1)) + d = p + w)) (e_next j) := by
              ext; simp [e_next]
            rw [he_eq, he_eq', sub_add_sub_cancel]
          calc
            (H_next - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
                (Q_accᴴ * H₁ * Q_acc)).quatFrobNorm
              ≤ (H_next - Matrix.reindex e_next.symm e_next.symm H_acc).quatFrobNorm +
                  (Matrix.reindex e_next.symm e_next.symm
                    (H_acc - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
                      (Q_accᴴ * H₁ * Q_acc))).quatFrobNorm := by
                rw [hsplit]; exact Matrix.quatFrobNorm_add_le _ _
            _ ≤ τ + (d : ℝ) * τ := by
                rw [frobNorm_reindex_eq]
                exact add_le_add hstep_norm herr
            _ = ((d + 1 : ℕ) : ℝ) * τ := by push_cast; ring
        have hspike_next : IsAedSpikeSchurForm p (u + k)
            (Matrix.reindex (finCongr (Nat.add_assoc p u k)) (finCongr (Nat.add_assoc p u k))
              (H_next.submatrix (Fin.castAdd (d + 1)) (Fin.castAdd (d + 1)))) := by
          have hsub :
              Matrix.reindex (finCongr (Nat.add_assoc p u k)) (finCongr (Nat.add_assoc p u k))
                (H_next.submatrix (Fin.castAdd (d + 1)) (Fin.castAdd (d + 1))) =
              M_p'.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by
            refine Matrix.ext fun r c ↦ ?_
            have hr_lt : ((finCongr (Nat.add_assoc p u k)).symm r).val < p + u + (k + 1) := by
              simp; omega
            have hc_lt : ((finCongr (Nat.add_assoc p u k)).symm c).val < p + u + (k + 1) := by
              simp; omega
            simp only [H_next, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
              Fin.val_castAdd, hr_lt, hc_lt, ↓reduceDIte, M_act']
            congr 1
          rw [hsub]
          have hlead_def := (isAedSpikeSchurForm_iff _ _ _).mp
            (isAedSpikeSchurForm_leading_of_deflateBottomSpike hk_pos hspike)
          have hdim_sub : (u + (k + 1)) - 1 = u + k := by omega
          have hpdim : p + (u + k) = p + ((u + (k + 1)) - 1) := by omega
          have hcast_eq :
              (M_p'.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) :
                Matrix (Fin (p + (u + k))) (Fin (p + (u + k))) ℍ[ℝ]) =
              Matrix.reindex (finCongr hpdim) (finCongr hpdim)
                (M_p'.submatrix (Fin.castLE (by omega : p + ((u + (k + 1)) - 1) ≤
                  p + (u + (k + 1)))) (Fin.castLE (by omega))) := by
            refine Matrix.ext fun r c ↦ ?_
            simp only [Matrix.submatrix_apply, Matrix.reindex_apply]
            congr 1
          rw [hcast_eq, isAedSpikeSchurForm_iff]
          refine ⟨?_, ?_⟩
          · have hsub_w :
                (Matrix.reindex (finCongr hpdim) (finCongr hpdim)
                  (M_p'.submatrix (Fin.castLE (by omega : p + ((u + (k + 1)) - 1) ≤
                    p + (u + (k + 1)))) (Fin.castLE (by omega)))).submatrix
                  (Fin.natAdd p) (Fin.natAdd p) =
                Matrix.reindex (finCongr hdim_sub) (finCongr hdim_sub)
                  ((M_p'.submatrix (Fin.castLE (by omega : p + ((u + (k + 1)) - 1) ≤
                    p + (u + (k + 1)))) (Fin.castLE (by omega))).submatrix
                    (Fin.natAdd p) (Fin.natAdd p)) := by
              refine Matrix.ext fun r c ↦ ?_
              simp only [Matrix.submatrix_apply, Matrix.reindex_apply]
              congr 1
            rw [hsub_w, isQuatSchurForm_iff]
            exact ⟨fun r s hsr ↦ hlead_def.1.isUpperTriangular
                (by simp only [Fin.lt_def] at hsr ⊢; simpa using hsr),
              fun r ↦ hlead_def.1.isStandardComplex_diag _⟩
          · intro r c hc
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
            have h2 := hlead_def.2 ((finCongr hdim_sub).symm r) c hc
            simp only [Matrix.submatrix_apply] at h2
            convert h2 using 2 <;> ext <;> simp
        have hzero_next : ∀ (i : Fin (d + 1)) (j : Fin (p + u + k)),
            H_next (Fin.natAdd (p + u + k) i) (Fin.castAdd (d + 1) j) = 0 := by
          intro i j
          have hj_lt : (Fin.castAdd (d + 1) j).val < p + u + (k + 1) := by simp; omega
          by_cases hi0 : i.val = 0
          · have hi_lt : (Fin.natAdd (p + u + k) i).val < p + u + (k + 1) := by
              simp only [Fin.val_natAdd]; omega
            simp only [H_next, Matrix.of_apply, hi_lt, hj_lt, ↓reduceDIte, M_act',
              Matrix.reindex_apply, Equiv.symm_symm]
            have hr_last : e_act ⟨(Fin.natAdd (p + u + k) i).val, hi_lt⟩ =
                Fin.natAdd p ⟨(u + (k + 1)) - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := by
              ext; simp [e_act]; omega
            have hc_ne : e_act ⟨(Fin.castAdd (d + 1) j).val, hj_lt⟩ ≠
                Fin.natAdd p ⟨(u + (k + 1)) - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := by
              intro h
              have hv := congrArg Fin.val h
              simp only [e_act, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hv
              omega
            have h0 := deflateBottomSpike_last_row_zero hk_pos hspike hc_ne
            simpa only [Matrix.submatrix_apply, hr_last] using h0
          · have hi_not : ¬ (Fin.natAdd (p + u + k) i).val < p + u + (k + 1) := by
              simp only [Fin.val_natAdd]; omega
            simp only [H_next, Matrix.of_apply, hi_not, ↓reduceDIte]
            have hi_nat : e_next (Fin.natAdd (p + u + k) i) =
                Fin.natAdd (p + u + (k + 1)) ⟨i.val - 1, by omega⟩ := by
              ext; simp [e_next]; omega
            have hj_cast : e_next (Fin.castAdd (d + 1) j) =
                Fin.castAdd d ⟨j.val, by omega⟩ := by
              ext; simp [e_next]
            rw [hi_nat, hj_cast]
            exact hzero ⟨i.val - 1, by omega⟩ ⟨j.val, by omega⟩
        have hschur_next : IsQuatSchurForm
            (H_next.submatrix (Fin.natAdd (p + u + k)) (Fin.natAdd (p + u + k))) := by
          rw [isQuatSchurForm_iff]
          refine ⟨?_, ?_⟩
          · intro r s hsr
            have hsr' : s.val < r.val := hsr
            by_cases hs0 : s.val = 0
            · have hr_not : ¬ (Fin.natAdd (p + u + k) r).val < p + u + (k + 1) := by
                simp only [Fin.val_natAdd]; omega
              simp only [Matrix.submatrix_apply, H_next, Matrix.of_apply, hr_not, ↓reduceDIte]
              have hr_nat : e_next (Fin.natAdd (p + u + k) r) =
                  Fin.natAdd (p + u + (k + 1)) ⟨r.val - 1, by omega⟩ := by
                ext; simp [e_next]; omega
              have hs_cast : e_next (Fin.natAdd (p + u + k) s) =
                  Fin.castAdd d ⟨p + u + k, by omega⟩ := by
                ext; simp [e_next, hs0]
              rw [hr_nat, hs_cast]
              exact hzero ⟨r.val - 1, by omega⟩ ⟨p + u + k, by omega⟩
            · have hr_not : ¬ (Fin.natAdd (p + u + k) r).val < p + u + (k + 1) := by
                simp only [Fin.val_natAdd]; omega
              simp only [Matrix.submatrix_apply, H_next, Matrix.of_apply, hr_not, ↓reduceDIte]
              have hr_nat : e_next (Fin.natAdd (p + u + k) r) =
                  Fin.natAdd (p + u + (k + 1)) ⟨r.val - 1, by omega⟩ := by
                ext; simp [e_next]; omega
              have hs_nat : e_next (Fin.natAdd (p + u + k) s) =
                  Fin.natAdd (p + u + (k + 1)) ⟨s.val - 1, by omega⟩ := by
                ext; simp [e_next]; omega
              rw [hr_nat, hs_nat]
              exact hschur.isUpperTriangular
                (by simp only [Fin.lt_def, id_eq] at hsr' ⊢; omega)
          · intro r
            by_cases hr0 : r.val = 0
            · have hr_lt : (Fin.natAdd (p + u + k) r).val < p + u + (k + 1) := by
                simp only [Fin.val_natAdd]; omega
              simp only [Matrix.submatrix_apply, H_next, Matrix.of_apply, hr_lt, ↓reduceDIte,
                M_act', Matrix.reindex_apply, Equiv.symm_symm]
              have hr_last : e_act ⟨(Fin.natAdd (p + u + k) r).val, hr_lt⟩ =
                  Fin.natAdd p ⟨(u + (k + 1)) - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := by
                ext; simp [e_act]; omega
              have h0 := (mem_rightEigenvalues_last_of_deflateBottomSpike hk_pos hspike).1
              simpa only [Matrix.submatrix_apply, hr_last] using h0
            · have hr_not : ¬ (Fin.natAdd (p + u + k) r).val < p + u + (k + 1) := by
                simp only [Fin.val_natAdd]; omega
              simp only [Matrix.submatrix_apply, H_next, Matrix.of_apply, hr_not, ↓reduceDIte]
              have hr_nat : e_next (Fin.natAdd (p + u + k) r) =
                  Fin.natAdd (p + u + (k + 1)) ⟨r.val - 1, by omega⟩ := by
                ext; simp [e_next]; omega
              rw [hr_nat]
              exact hschur.isStandardComplex_diag ⟨r.val - 1, by omega⟩
        exact ih u (d + 1) (by omega) Q_acc H_next hQ hlead herr_next hspike_next hschur_next
          hzero_next
      · -- Branch 2: Bubble the undeflatable bottom entry `p + u + k` up to `p + u` via
        -- `exists_aed_bubbleUp_bottom` applied to the trailing `(k + 1) × (k + 1)` block,
        -- advancing `u` to `u + 1` and `k + 1` to `k`.
        have hspike' := (isAedSpikeSchurForm_iff _ _ _).mp hspike
        let M_clean : Matrix (Fin ((p + u) + (k + 1))) (Fin ((p + u) + (k + 1))) ℍ[ℝ] :=
          Matrix.of fun i j ↦
            if hi : p + u ≤ i.val then
              if hj : p + u ≤ j.val then M_act i j else 0
            else 0
        have hM_clean_spike : IsAedSpikeSchurForm (p + u) (k + 1) M_clean := by
          rw [isAedSpikeSchurForm_iff]
          refine ⟨?_, ?_⟩
          · have hsub : M_clean.submatrix (Fin.natAdd (p + u)) (Fin.natAdd (p + u)) =
                (M_p.submatrix (Fin.natAdd p) (Fin.natAdd p)).submatrix
                  (Fin.natAdd u) (Fin.natAdd u) := by
              refine Matrix.ext fun r s ↦ ?_
              have hr : p + u ≤ (Fin.natAdd (p + u) r).val := by simp
              have hs : p + u ≤ (Fin.natAdd (p + u) s).val := by simp
              simp only [M_clean, M_p, Matrix.submatrix_apply, Matrix.of_apply, hr, hs, ↓reduceDIte,
                Matrix.reindex_apply]
              congr 1 <;> (apply e_act.injective; ext; simp [e_act]; omega)
            rw [hsub]
            exact hspike'.1.submatrix_of_strictMono fun a b hab ↦ by
              simp only [Fin.lt_def, Fin.val_natAdd] at hab ⊢; omega
          · intro r c _
            simp [M_clean]
        obtain ⟨Q_bub, _, hQ_bub_u, hQ_bub_fix, _, hQ_bub_spike, _, _⟩ :=
          exists_aed_bubbleUp_bottom (p + u) k hM_clean_spike
        have hQ_bub_spike' := (isAedSpikeSchurForm_iff _ _ _).mp hQ_bub_spike
        have hQ_bub_trail :
            (Q_bubᴴ * M_act * Q_bub).submatrix (Fin.natAdd (p + u)) (Fin.natAdd (p + u)) =
            (Q_bubᴴ * M_clean * Q_bub).submatrix (Fin.natAdd (p + u)) (Fin.natAdd (p + u)) := by
          refine Matrix.ext fun r s ↦ ?_
          simp only [Matrix.submatrix_apply, conj_mul_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a.val < p + u
          · rw [hQ_bub_fix a _ (Or.inl ha), ite_eq_right_iff.mpr (by
              intro h; have hv := congrArg Fin.val h; simp at hv; omega), star_zero]
            simp only [zero_mul, Finset.sum_const_zero]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hb : b.val < p + u
            · rw [hQ_bub_fix b _ (Or.inl hb), ite_eq_right_iff.mpr (by
                intro h; have hv := congrArg Fin.val h; simp at hv; omega)]
              simp only [mul_zero]
            · have ha' : p + u ≤ a.val := by omega
              have hb' : p + u ≤ b.val := by omega
              simp [M_clean, ha', hb']
        have hQ_bub_act_schur : IsQuatSchurForm
            ((Q_bubᴴ * M_act * Q_bub).submatrix (Fin.natAdd (p + u)) (Fin.natAdd (p + u))) := by
          rw [hQ_bub_trail]; exact hQ_bub_spike'.1
        let Q_step_full := embedLeadingUnitary (p + u + (k + 1)) d Q_bub
        have hQ_step_u := embedLeadingUnitary_mem_unitary (p + u + (k + 1)) d hQ_bub_u
        let e₀ : Fin ((p + u + (k + 1)) + d) ≃ Fin (p + w) := finCongr (by omega)
        let Q_step : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ] :=
          Matrix.reindex e₀ e₀ Q_step_full
        have hQ_step_u' := reindex_mem_unitary e₀ hQ_step_u
        let H_bub := Q_step_fullᴴ * H_acc * Q_step_full
        obtain ⟨hH_bub_lead, hH_bub_schur, hH_bub_zero_imp⟩ :=
          embedLeadingUnitary_conj_blocks (p + u + (k + 1)) d Q_bub H_acc
        have herr_bub :
            (H_bub - Matrix.reindex e₀.symm e₀.symm
              ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step))).quatFrobNorm ≤ (d : ℝ) * τ := by
          have hre_conj :
              Matrix.reindex e₀.symm e₀.symm ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step)) =
                Q_step_fullᴴ * Matrix.reindex e₀.symm e₀.symm (Q_accᴴ * H₁ * Q_acc) *
                  Q_step_full := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [reindex_mul_self, reindex_mul_self, reindex_mul_self, reindex_mul_self]
            have hQ_re : Matrix.reindex e₀.symm e₀.symm Q_step = Q_step_full := by simp [Q_step]
            have hQH_re : Matrix.reindex e₀.symm e₀.symm Q_stepᴴ = Q_step_fullᴴ := by
              rw [← Matrix.conjTranspose_reindex, hQ_re]
            have hinner :
                Matrix.reindex e₀.symm e₀.symm Q_accᴴ *
                  (Matrix.reindex e₀.symm e₀.symm H₁ *
                    (Matrix.reindex e₀.symm e₀.symm Q_acc * Q_step_full)) =
                Matrix.reindex e₀.symm e₀.symm (Q_accᴴ * (H₁ * Q_acc)) * Q_step_full := by
              simp only [← Matrix.mul_assoc, ← reindex_mul_self]
            rw [hQ_re, hQH_re, hinner]
          have hdiff_conj :
              H_bub - Matrix.reindex e₀.symm e₀.symm ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step)) =
                Q_step_fullᴴ * (H_acc - Matrix.reindex e₀.symm e₀.symm (Q_accᴴ * H₁ * Q_acc)) *
                  Q_step_full := by
            rw [hre_conj]
            simp only [H_bub, Matrix.sub_mul, Matrix.mul_sub]
          rw [hdiff_conj, quatFrobNorm_conj_of_unitary hQ_step_u]
          exact herr
        have hQ_step_fix : ∀ a b : Fin (p + w),
            a.val < p ∨ b.val < p → Q_step a b = if a = b then 1 else 0 := by
          intro a b hab
          simp only [Q_step, Q_step_full, Matrix.reindex_apply, Matrix.submatrix_apply,
            embedLeadingUnitary_def, Matrix.of_apply]
          by_cases ha : (e₀.symm a).val < p + u + (k + 1)
          · by_cases hb : (e₀.symm b).val < p + u + (k + 1)
            · simp only [ha, hb, ↓reduceDIte]
              have hab' : (⟨(e₀.symm a).val, ha⟩ : Fin ((p + u) + (k + 1))).val < p + u ∨
                  (⟨(e₀.symm b).val, hb⟩ : Fin ((p + u) + (k + 1))).val < p + u := by
                simp [e₀] at hab ⊢; omega
              rw [hQ_bub_fix _ _ hab']
              simp [Fin.ext_iff, e₀]
            · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
              simp [ha, hb, hne]
          · by_cases hb : (e₀.symm b).val < p + u + (k + 1)
            · have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
              simp [ha, hb, hne]
            · have ha' : ¬ a.val < p + u + (k + 1) := by simpa [e₀] using ha
              have hb' : ¬ b.val < p + u + (k + 1) := by simpa [e₀] using hb
              simp [ha', hb', Fin.ext_iff, e₀]
        have hlead_bub :
            ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step)).submatrix (Fin.castAdd w) (Fin.castAdd w) =
              H₁.submatrix (Fin.castAdd w) (Fin.castAdd w) := by
          calc
            ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step)).submatrix (Fin.castAdd w) (Fin.castAdd w) =
                (Q_stepᴴ * (Q_accᴴ * H₁ * Q_acc) * Q_step).submatrix
                  (Fin.castAdd w) (Fin.castAdd w) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = (Q_accᴴ * H₁ * Q_acc).submatrix (Fin.castAdd w) (Fin.castAdd w) :=
              submatrix_castAdd_conj_of_fix p w hQ_step_fix
            _ = H₁.submatrix (Fin.castAdd w) (Fin.castAdd w) := hlead
        let e_step : Fin ((p + (u + 1) + k) + d) ≃ Fin ((p + u + (k + 1)) + d) :=
          finCongr (by omega)
        let H_next : Matrix (Fin ((p + (u + 1) + k) + d)) (Fin ((p + (u + 1) + k) + d)) ℍ[ℝ] :=
          Matrix.reindex e_step.symm e_step.symm H_bub
        have hspike_next : IsAedSpikeSchurForm p ((u + 1) + k)
            (Matrix.reindex (finCongr (Nat.add_assoc p (u + 1) k))
              (finCongr (Nat.add_assoc p (u + 1) k))
              (H_next.submatrix (Fin.castAdd d) (Fin.castAdd d))) := by
          let e_win : Fin ((p + u) + (k + 1)) ≃ Fin (p + ((u + 1) + k)) := finCongr (by omega)
          have hsub_rew :
              Matrix.reindex (finCongr (Nat.add_assoc p (u + 1) k))
                (finCongr (Nat.add_assoc p (u + 1) k))
                (H_next.submatrix (Fin.castAdd d) (Fin.castAdd d)) =
              Matrix.reindex e_win e_win (Q_bubᴴ * M_act * Q_bub) := by
            refine Matrix.ext fun r c ↦ ?_
            simp only [H_next, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
            have hr_eq : e_step (Fin.castAdd d ((finCongr (Nat.add_assoc p (u + 1) k)).symm r)) =
                Fin.castAdd d (e_win.symm r) := by ext; simp [e_step, e_win]
            have hc_eq : e_step (Fin.castAdd d ((finCongr (Nat.add_assoc p (u + 1) k)).symm c)) =
                Fin.castAdd d (e_win.symm c) := by ext; simp [e_step, e_win]
            rw [hr_eq, hc_eq]
            exact congr_fun₂ hH_bub_lead (e_win.symm r) (e_win.symm c)
          rw [hsub_rew, isAedSpikeSchurForm_iff]
          refine ⟨?_, ?_⟩
          · rw [isQuatSchurForm_iff]
            refine ⟨fun r s hsr ↦ ?_, fun r ↦ ?_⟩
            · simp only [Matrix.submatrix_apply, Matrix.reindex_apply]
              by_cases hr_lt : r.val < u
              · have hs_lt : s.val < u := by
                  simp only [Fin.lt_def, id_eq] at hsr
                  omega
                simp only [conj_mul_apply]
                rw [Finset.sum_eq_single (e_win.symm (Fin.natAdd p r))]
                · rw [hQ_bub_fix _ _ (Or.inr (by simp [e_win]; omega))]
                  simp only [↓reduceIte, star_one, one_mul]
                  rw [Finset.sum_eq_single (e_win.symm (Fin.natAdd p s))]
                  · rw [hQ_bub_fix _ _ (Or.inr (by simp [e_win]; omega))]
                    simp only [↓reduceIte, mul_one]
                    have h2 := hspike'.1.isUpperTriangular
                      (i := ⟨r.val, by omega⟩) (j := ⟨s.val, by omega⟩)
                      (by simp only [Fin.lt_def, id_eq] at hsr ⊢; omega)
                    simp only [M_act, Matrix.submatrix_apply, Matrix.reindex_apply] at h2 ⊢
                    convert h2 using 2 <;> (ext; simp [e_win])
                  · intro b _ hb
                    rw [hQ_bub_fix b _ (Or.inr (by simp [e_win]; omega)),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro a _ ha
                  rw [hQ_bub_fix a _ (Or.inr (by simp [e_win]; omega)),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h ha), star_zero]
                  simp only [zero_mul, Finset.sum_const_zero]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · have hr_nat : e_win.symm (Fin.natAdd p r) =
                    Fin.natAdd (p + u) ⟨r.val - u, by have := r.isLt; omega⟩ := by
                  ext; simp [e_win]; omega
                by_cases hs_lt : s.val < u
                · simp only [conj_mul_apply]
                  rw [Finset.sum_comm, Finset.sum_eq_single (e_win.symm (Fin.natAdd p s))]
                  · rw [hQ_bub_fix _ _ (Or.inr (by simp [e_win]; omega))]
                    simp only [↓reduceIte, mul_one]
                    refine Finset.sum_eq_zero fun a _ ↦ ?_
                    by_cases ha_lt : a.val < p + u
                    · rw [hQ_bub_fix a _ (Or.inl ha_lt),
                        ite_eq_right_iff.mpr (by
                          intro h; have hv := congrArg Fin.val h; simp [e_win] at hv; omega),
                        star_zero, zero_mul]
                    · have ha_ge : p + u ≤ a.val := by omega
                      have h2 := hspike'.1.isUpperTriangular
                        (i := ⟨a.val - p, by omega⟩) (j := ⟨s.val, by omega⟩)
                        (by simp only [Fin.lt_def, id_eq]; omega)
                      simp only [Matrix.submatrix_apply, Matrix.reindex_apply] at h2
                      have ha_eq : e_act.symm (Fin.natAdd p ⟨a.val - p, by omega⟩) = a := by
                        ext; simp [e_act]; omega
                      have hs_eq : e_act.symm (Fin.natAdd p ⟨s.val, by omega⟩) =
                          e_win.symm (Fin.natAdd p s) := by ext; simp [e_act, e_win]
                      rw [ha_eq, hs_eq] at h2
                      change M_act a (e_win.symm (Fin.natAdd p s)) = 0 at h2
                      rw [h2, mul_zero]
                  · intro b _ hb
                    rw [hQ_bub_fix b _ (Or.inr (by simp [e_win]; omega)),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
                    simp only [mul_zero, Finset.sum_const_zero]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · have hs_nat : e_win.symm (Fin.natAdd p s) =
                      Fin.natAdd (p + u) ⟨s.val - u, by have := s.isLt; omega⟩ := by
                    ext; simp [e_win]; omega
                  have hsr_sub :
                      (⟨s.val - u, by have := s.isLt; omega⟩ : Fin (k + 1)) <
                        ⟨r.val - u, by have := r.isLt; omega⟩ := by
                    simp only [Fin.lt_def, id_eq] at hsr ⊢
                    omega
                  rw [hr_nat, hs_nat]
                  exact hQ_bub_act_schur.isUpperTriangular hsr_sub
            · simp only [Matrix.submatrix_apply, Matrix.reindex_apply]
              by_cases hr_lt : r.val < u
              · simp only [conj_mul_apply]
                rw [Finset.sum_eq_single (e_win.symm (Fin.natAdd p r))]
                · rw [hQ_bub_fix _ _ (Or.inr (by simp [e_win]; omega))]
                  simp only [↓reduceIte, star_one, one_mul]
                  rw [Finset.sum_eq_single (e_win.symm (Fin.natAdd p r))]
                  · rw [hQ_bub_fix _ _ (Or.inr (by simp [e_win]; omega))]
                    simp only [↓reduceIte, mul_one]
                    have h2 := hspike'.1.isStandardComplex_diag ⟨r.val, by omega⟩
                    simp only [M_act, Matrix.submatrix_apply, Matrix.reindex_apply] at h2 ⊢
                    convert h2 using 1
                    congr 2
                  · intro b _ hb
                    rw [hQ_bub_fix b _ (Or.inr (by simp [e_win]; omega)),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro a _ ha
                  rw [hQ_bub_fix a _ (Or.inr (by simp [e_win]; omega)),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h ha), star_zero]
                  simp only [zero_mul, Finset.sum_const_zero]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · have hr_nat : e_win.symm (Fin.natAdd p r) =
                    Fin.natAdd (p + u) ⟨r.val - u, by have := r.isLt; omega⟩ := by
                  ext; simp [e_win]; omega
                rw [hr_nat]
                exact hQ_bub_act_schur.isStandardComplex_diag ⟨r.val - u, by have := r.isLt; omega⟩
          · intro r c hc
            have hr_ub : r.val < (u + 1) + k := r.isLt
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, conj_mul_apply]
            rw [Finset.sum_comm, Finset.sum_eq_single (e_win.symm (Fin.castAdd ((u + 1) + k) c))]
            · rw [hQ_bub_fix _ _ (Or.inr (by simp [e_win]; omega))]
              simp only [↓reduceIte, mul_one]
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              by_cases ha_lt : a.val < p
              · rw [hQ_bub_fix a _ (Or.inl (by omega)),
                  ite_eq_right_iff.mpr (by
                    intro h; have hv := congrArg Fin.val h; simp [e_win] at hv; omega),
                  star_zero, zero_mul]
              · have h2 := hspike'.2 ⟨a.val - p, by omega⟩ c hc
                simp only [Matrix.submatrix_apply, Matrix.reindex_apply] at h2
                have ha_eq : e_act.symm (Fin.natAdd p ⟨a.val - p, by omega⟩) = a := by
                  ext; simp [e_act]; omega
                have hc_eq : e_act.symm (Fin.castAdd (u + (k + 1)) c) =
                    e_win.symm (Fin.castAdd ((u + 1) + k) c) := by ext; simp [e_act, e_win]
                rw [ha_eq, hc_eq] at h2
                change M_act a (e_win.symm (Fin.castAdd ((u + 1) + k) c)) = 0 at h2
                rw [h2, mul_zero]
            · intro b _ hb
              rw [hQ_bub_fix b _ (Or.inr (by simp [e_win]; omega)),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
              simp only [mul_zero, Finset.sum_const_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
        have hschur_next : IsQuatSchurForm
            (H_next.submatrix (Fin.natAdd (p + (u + 1) + k)) (Fin.natAdd (p + (u + 1) + k))) := by
          have hsub :
              H_next.submatrix (Fin.natAdd (p + (u + 1) + k)) (Fin.natAdd (p + (u + 1) + k)) =
              H_bub.submatrix (Fin.natAdd (p + u + (k + 1))) (Fin.natAdd (p + u + (k + 1))) := by
            refine Matrix.ext fun r s ↦ ?_
            simp only [H_next, Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.symm_symm]
            congr 1 <;> ext <;> simp [e_step]
          rw [hsub, hH_bub_schur]; exact hschur
        have hzero_next : ∀ (i : Fin d) (j : Fin (p + (u + 1) + k)),
            H_next (Fin.natAdd (p + (u + 1) + k) i) (Fin.castAdd d j) = 0 := by
          intro i j
          simp only [H_next, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
          have hi_eq : e_step (Fin.natAdd (p + (u + 1) + k) i) =
              Fin.natAdd (p + u + (k + 1)) i := by ext; simp [e_step]
          have hj_eq : e_step (Fin.castAdd d j) =
              Fin.castAdd d ⟨j.val, by omega⟩ := by ext; simp [e_step]
          rw [hi_eq, hj_eq]
          exact hH_bub_zero_imp hzero i ⟨j.val, by omega⟩
        have herr_next :
            (H_next - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
              ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step))).quatFrobNorm ≤ (d : ℝ) * τ := by
          have hsub_re :
              H_next - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
                ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step)) =
              Matrix.reindex e_step.symm e_step.symm
                (H_bub - Matrix.reindex e₀.symm e₀.symm
                  ((Q_acc * Q_step)ᴴ * H₁ * (Q_acc * Q_step))) := by
            refine Matrix.ext fun i j ↦ ?_
            simp only [H_next, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_symm]
            have h1 : (finCongr (by omega : (p + (u + 1) + k) + d = p + w)) i =
                (finCongr (by omega : (p + u + (k + 1)) + d = p + w)) (e_step i) := by
              ext; simp [e_step]
            have h2 : (finCongr (by omega : (p + (u + 1) + k) + d = p + w)) j =
                (finCongr (by omega : (p + u + (k + 1)) + d = p + w)) (e_step j) := by
              ext; simp [e_step]
            rw [h1, h2]
          rw [hsub_re, frobNorm_reindex_eq]
          exact herr_bub
        exact ih (u + 1) d (by omega) (Q_acc * Q_step) H_next (mul_mem hQ hQ_step_u')
          hlead_bub herr_next hspike_next hschur_next hzero_next
  let e_init : Fin (p + w) ≃ Fin ((p + 0 + w) + 0) := finCongr (by omega)
  let H_init : Matrix (Fin ((p + 0 + w) + 0)) (Fin ((p + 0 + w) + 0)) ℍ[ℝ] :=
    Matrix.reindex e_init e_init H₁
  refine hloop w 0 0 (by omega) 1 H_init (one_mem _) (by simp) ?_ ?_ ?_ (fun i _ ↦ Fin.elim0 i)
  · have hzero_mat :
        H_init - Matrix.reindex (finCongr (by omega)).symm (finCongr (by omega)).symm
          ((1 : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ])ᴴ * H₁ * 1) = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      simp [H_init, e_init, Matrix.sub_apply, Matrix.reindex_apply]
    rw [hzero_mat, Matrix.quatFrobNorm_zero]
    simp
  · have hH₁' := (isAedSpikeSchurForm_iff _ _ _).mp hH₁
    let e_w : Fin (p + w) ≃ Fin (p + (0 + w)) := finCongr (by omega)
    have hinit_eq :
        Matrix.reindex (finCongr (Nat.add_assoc p 0 w)) (finCongr (Nat.add_assoc p 0 w))
          (H_init.submatrix (Fin.castAdd 0) (Fin.castAdd 0)) =
        Matrix.reindex e_w e_w H₁ := by
      refine Matrix.ext fun r c ↦ ?_
      simp only [H_init, e_init, e_w, Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
    rw [hinit_eq, isAedSpikeSchurForm_iff]
    refine ⟨?_, ?_⟩
    · have hsub : (Matrix.reindex e_w e_w H₁).submatrix (Fin.natAdd p) (Fin.natAdd p) =
          Matrix.reindex (finCongr (by omega : w = 0 + w)) (finCongr (by omega : w = 0 + w))
            (H₁.submatrix (Fin.natAdd p) (Fin.natAdd p)) := by
        refine Matrix.ext fun r s ↦ ?_
        simp only [Matrix.submatrix_apply, Matrix.reindex_apply, e_w]
        congr 1
      rw [hsub, isQuatSchurForm_iff]
      exact ⟨fun r s hsr ↦ hH₁'.1.isUpperTriangular
          (by simp only [Fin.lt_def] at hsr ⊢; simpa using hsr),
        fun r ↦ hH₁'.1.isStandardComplex_diag _⟩
    · intro r c hc
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      have hr_eq : e_w.symm (Fin.natAdd p r) = Fin.natAdd p ⟨r.val, by omega⟩ := by ext; simp [e_w]
      have hc_eq : e_w.symm (Fin.castAdd (0 + w) c) = Fin.castAdd w ⟨c.val, by omega⟩ := by
        ext; simp [e_w]
      rw [hr_eq, hc_eq]
      exact hH₁'.2 ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ (by simp; omega)
  · rw [isQuatSchurForm_iff]
    exact ⟨fun r _ _ ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩

/-! ### 2. End-to-end three-stage quaternion aggressive early deflation -/

/-- **End-to-end three-stage quaternion aggressive early deflation (AED) theorem**:
given an upper Hessenberg matrix `H : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]` and a deflation
criterion `deflateCrit` bounded by threshold `τ`, executing:
1. Stage 1: unitary Schur decomposition of the trailing `w × w` AED window (`Q₁`),
2. Stage 2: convergence testing, spike deflation, and adjacent-swap bubble-up (`Q₂`), and
3. Stage 3: unitary Hessenberg reduction of the `(p + u) × (p + u)` undeflatable submatrix (`Q₃`)
produces a unitary similarity matrix `Q_aed`, a partition `u + d = w` into `u` undeflatable and
`d` deflated eigenvalues, and a deflated matrix `H_aed` such that:
- the leading `(p + u) × (p + u)` undeflatable submatrix of `H_aed` is upper Hessenberg,
- the trailing `d × d` deflated submatrix of `H_aed` is in `IsQuatSchurForm`,
- the lower-left `d × (p + u)` submatrix of `H_aed` vanishes identically (so all `d` deflated
  diagonal entries are exact right eigenvalues of `H_aed`), and
- the backward Frobenius perturbation error satisfies
  `‖H_aed - Matrix.reindex e.symm e.symm (Q_aedᴴ * H * Q_aed)‖_F ≤ d * τ`. -/
theorem exists_quaternion_aed (p w : ℕ) {τ : ℝ}
    (deflateCrit : ∀ (k : ℕ) (_hk : 0 < k),
      Matrix (Fin (p + k)) (Fin (p + k)) ℍ[ℝ] → Bool)
    (hcrit : ∀ (k : ℕ) (hk : 0 < k) (M : Matrix (Fin (p + k)) (Fin (p + k)) ℍ[ℝ]),
      deflateCrit k hk M = true → ‖aedSpikeVec p k M ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩‖ ≤ τ)
    {H : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]}
    (hH : H.IsUpperHessenberg) :
    ∃ (u d : ℕ) (hud : u + d = w)
      (Q_aed : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ])
      (H_aed : Matrix (Fin ((p + u) + d)) (Fin ((p + u) + d)) ℍ[ℝ]),
      let e : Fin ((p + u) + d) ≃ Fin (p + w) := finCongr (by omega)
      Q_aed ∈ unitary (Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) ∧
      (H_aed.submatrix (Fin.castAdd d) (Fin.castAdd d)).IsUpperHessenberg ∧
      IsQuatSchurForm (H_aed.submatrix (Fin.natAdd (p + u)) (Fin.natAdd (p + u))) ∧
      (∀ (i : Fin d) (j : Fin (p + u)),
        H_aed (Fin.natAdd (p + u) i) (Fin.castAdd d j) = 0) ∧
      (H_aed - Matrix.reindex e.symm e.symm (Q_aedᴴ * H * Q_aed)).quatFrobNorm ≤ (d : ℝ) * τ := by
  obtain ⟨U_w, _, hQ₁_u, _, hH₁_spike, _⟩ := exists_aed_stageOne p w hH
  let Q₁ := embedTrailingUnitary p w U_w
  let H₁ := Q₁ᴴ * H * Q₁
  obtain ⟨u, d, hud, Q₂, H₂_tilde, hQ₂_u, _, herr₂, hschur₂, hzero₂⟩ :=
    exists_aed_stageTwo_partition p w deflateCrit hcrit hH₁_spike
  obtain ⟨Q_u, hQ_u, hHess_u, -⟩ :=
    exists_quatUpperHessenberg (H₂_tilde.submatrix (Fin.castAdd d) (Fin.castAdd d))
  let Q₃_full := embedLeadingUnitary (p + u) d Q_u
  have hQ₃_u := embedLeadingUnitary_mem_unitary (p + u) d hQ_u
  let e : Fin ((p + u) + d) ≃ Fin (p + w) := finCongr (by omega)
  let Q₃ : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ] := Matrix.reindex e e Q₃_full
  have hQ₃_u' := reindex_mem_unitary e hQ₃_u
  let Q_aed := Q₁ * Q₂ * Q₃
  let H_aed := Q₃_fullᴴ * H₂_tilde * Q₃_full
  obtain ⟨hH_aed_lead, hH_aed_trail, hH_aed_zero_imp⟩ :=
    embedLeadingUnitary_conj_blocks (p + u) d Q_u H₂_tilde
  refine ⟨u, d, hud, Q_aed, H_aed, mul_mem (mul_mem hQ₁_u hQ₂_u) hQ₃_u', ?_, ?_, ?_, ?_⟩
  · rw [hH_aed_lead]; exact hHess_u
  · rw [hH_aed_trail]; exact hschur₂
  · exact hH_aed_zero_imp hzero₂
  · have hre_conj :
        Matrix.reindex e.symm e.symm (Q_aedᴴ * H * Q_aed) =
          Q₃_fullᴴ * Matrix.reindex e.symm e.symm (Q₂ᴴ * H₁ * Q₂) * Q₃_full := by
      have hQ_assoc : Q_aedᴴ * H * Q_aed = Q₃ᴴ * (Q₂ᴴ * H₁ * Q₂) * Q₃ := by
        simp only [Q_aed, H₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hQ_assoc, reindex_mul_self, reindex_mul_self]
      have hQ₃_re : Matrix.reindex e.symm e.symm Q₃ = Q₃_full := by simp [Q₃]
      have hQ₃H_re : Matrix.reindex e.symm e.symm Q₃ᴴ = Q₃_fullᴴ := by
        rw [← Matrix.conjTranspose_reindex, hQ₃_re]
      rw [hQ₃_re, hQ₃H_re]
    have hdiff_conj :
        H_aed - Matrix.reindex e.symm e.symm (Q_aedᴴ * H * Q_aed) =
          Q₃_fullᴴ * (H₂_tilde - Matrix.reindex e.symm e.symm (Q₂ᴴ * H₁ * Q₂)) * Q₃_full := by
      rw [hre_conj]
      simp only [H_aed, Matrix.sub_mul, Matrix.mul_sub]
    rw [hdiff_conj, quatFrobNorm_conj_of_unitary hQ₃_u]
    exact herr₂

/-! ### 3. Joint intended-domain non-vacuity witness on a $3 \times 3$ unreduced Hessenberg -/

/-- Concrete $3 \times 3$ non-Hermitian unreduced upper Hessenberg quaternion matrix with small
coupling subdiagonal `H 1 0 = (1 / 100 : ℝ)` and non-Hermitian upper-triangular trailing
$2 \times 2$ AED window. -/
noncomputable def aedBenchmarkHessenberg : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![2, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩],
              ![⟨1 / 100, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩],
              ![0, 1, ⟨3, 1, 0, 0⟩]]

/-- `aedBenchmarkHessenberg` is non-Hermitian and unreduced upper Hessenberg, and satisfies all
hypotheses and conclusions of `exists_quaternion_aed` with `p = 1`, `w = 2`, and `τ = 1 / 10`. -/
theorem exists_nonHermitian_fin_three_aed :
    ¬ aedBenchmarkHessenberg.IsHermitian ∧
    IsUnreducedUpperHessenberg aedBenchmarkHessenberg ∧
    ∃ (u d : ℕ) (hud : u + d = 2)
      (Q_aed : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℍ[ℝ])
      (H_aed : Matrix (Fin ((1 + u) + d)) (Fin ((1 + u) + d)) ℍ[ℝ]),
      let e : Fin ((1 + u) + d) ≃ Fin (1 + 2) := finCongr (by omega)
      Q_aed ∈ unitary (Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℍ[ℝ]) ∧
      (H_aed.submatrix (Fin.castAdd d) (Fin.castAdd d)).IsUpperHessenberg ∧
      IsQuatSchurForm (H_aed.submatrix (Fin.natAdd (1 + u)) (Fin.natAdd (1 + u))) ∧
      (∀ (i : Fin d) (j : Fin (1 + u)),
        H_aed (Fin.natAdd (1 + u) i) (Fin.castAdd d j) = 0) ∧
      (H_aed - Matrix.reindex e.symm e.symm
        (Q_aedᴴ * aedBenchmarkHessenberg * Q_aed)).quatFrobNorm ≤ (d : ℝ) * (1 / 10 : ℝ) := by
  have hnotHerm : ¬ aedBenchmarkHessenberg.IsHermitian := fun hH ↦ by
    have h01 := congr_fun₂ hH 0 1
    have h10 : aedBenchmarkHessenberg 1 0 = ⟨1 / 100, 0, 0, 0⟩ := rfl
    have h01_val : aedBenchmarkHessenberg 0 1 = ⟨0, 0, 1, 0⟩ := rfl
    rw [Matrix.conjTranspose_apply, h10, h01_val] at h01
    have himJ := congrArg QuaternionAlgebra.imJ h01
    simp at himJ
  have hunred : IsUnreducedUpperHessenberg aedBenchmarkHessenberg := by
    rw [isUnreducedUpperHessenberg_iff, Matrix.isUpperHessenberg_fin_iff]
    refine ⟨fun i j hji ↦ ?_, fun k (hk : k + 1 < 3) ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hji; simp [aedBenchmarkHessenberg]
    · have hk2 : k < 2 := by omega
      interval_cases k
      · intro h0
        have hsub0 : aedBenchmarkHessenberg 1 0 = ⟨1 / 100, 0, 0, 0⟩ := rfl
        change aedBenchmarkHessenberg 1 0 = 0 at h0
        rw [hsub0] at h0
        have hre := congrArg QuaternionAlgebra.re h0
        simp at hre
      · intro h0
        have hsub1 : aedBenchmarkHessenberg 2 1 = 1 := rfl
        change aedBenchmarkHessenberg 2 1 = 0 at h0
        rw [hsub1] at h0
        exact one_ne_zero h0
  classical
  let crit : ∀ (k : ℕ) (_hk : 0 < k),
      Matrix (Fin (1 + k)) (Fin (1 + k)) ℍ[ℝ] → Bool :=
    fun k hk M ↦ decide (‖aedSpikeVec 1 k M ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩‖ ≤ (1 / 10 : ℝ))
  have hcrit : ∀ (k : ℕ) (hk : 0 < k) (M : Matrix (Fin (1 + k)) (Fin (1 + k)) ℍ[ℝ]),
      crit k hk M = true →
        ‖aedSpikeVec 1 k M ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩‖ ≤ (1 / 10 : ℝ) :=
    fun k hk M h ↦ of_decide_eq_true h
  exact ⟨hnotHerm, hunred, exists_quaternion_aed 1 2 crit hcrit
    ((isUnreducedUpperHessenberg_iff _).mp hunred).1⟩

end Papers.arxiv_2511_02232
