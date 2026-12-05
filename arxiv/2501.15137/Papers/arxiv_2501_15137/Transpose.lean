module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hang Liu, Yuan-Hong Tao, jing-Run Lan,
   Shao-Ming Fei, "Quantum Algorithms for Matrix Operations Based on Unitary Transformations and
   Ancillary State Measurements", arXiv:2501.15137, https://arxiv.org/abs/2501.15137. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15137.RowAdd
public import Papers.arxiv_2501_15137.RowSwapCircuit
public import Papers.arxiv_2501_15137.Trace

/-!
# Quantum Algorithm for Matrix Transpose, Zero-Padding Remark, and Joint Witnesses (Section 3.2)

Formalization of Section 3.2 ("Matrix Transpose" and its zero-padding Remark, `main.tex:585-632`)
of Yu-Hang Liu, Yuan-Hong Tao, Jing-Run Lan, and Shao-Ming Fei, *Quantum Algorithms for Matrix
Operations Based on Unitary Transformations and Ancillary State Measurements* (`arXiv:2501.15137`),
together with concrete non-degenerate joint witnesses across all four algorithms of the paper.

## Main definitions

* `transposeSwapDC`, `transposePhi0`, `transposePhi1`: Steps 1–2 of the matrix transpose algorithm.
* `transposeCodes`: explicit `3 * m`-CNOT circuit (`O(m)` complexity, `0` scratch ancillas).
* `padSquareMatrix`, `squareTransposeUnitary`, `squareTransposeCodes`: zero-padding of a
  `2^n × 2^m` matrix into a square `2^{max n m} × 2^{max n m}` matrix and direct `SWAP_{RC}`
  transposition (`3 * max n m` CNOT gates) formalizing the Remark (`main.tex:628-631`).
* `witnessMatrix4`, `witnessMatrix2x4`: non-degenerate complex unit-norm witness matrices.

## Main results

* `transpose_step2`, `transpose_measureProb`, `transpose_postMeasure`,
  `transpose_circuit_complexity`, `transpose_circuit_correct`: exact probability-`1` transposition
  in `3 * m` CNOT gates (`O(m)`).
* `isNormalizedMatrix_padSquareMatrix`, `squareTranspose_correct`, `squareTranspose_pad_correct`,
  `squareTranspose_circuit_complexity`, `squareTranspose_circuit_correct`: exact zero-padded
  `SWAP_{RC}` transposition in `3 * p` CNOT gates (`O(n)` for `n ≥ m`).
* `joint_algorithms_witness`: joint non-degenerate witness exercising all four algorithms.
-/

public section

namespace Papers.arxiv_2501_15137

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Section 3.2: Matrix Transpose (`main.tex:585-626`) -/

/-- Step 1 initial state `|Φ₀⟩ = |0^m⟩_D ⊗ |Ψ(S)⟩_{RC}` (`main.tex:606-607`), grouped as
`((D, R), C)` for direct measurement of register `C`. -/
noncomputable def transposePhi0 {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    EuclideanSpace ℂ ((BitString m × BitString n) × BitString m) :=
  stateEquiv (Equiv.prodAssoc (BitString m) (BitString n) (BitString m)).symm
    (prodState (ket (allZeros m)) (encodeMatrix S))

/-- `transposePhi0 S` reindexes directly to `|0^m⟩_D ⊗ |Ψ(S)⟩_{RC}` (`main.tex:606`). -/
theorem transposePhi0_eq {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    stateEquiv (Equiv.prodAssoc (BitString m) (BitString n) (BitString m)) (transposePhi0 S) =
      prodState (ket (allZeros m)) (encodeMatrix S) := by
  ext ⟨d, ⟨r, c⟩⟩
  simp [transposePhi0]

/-- Equivalence isolating `(D, C)` from `((D, R), C)` for `SWAP_{DC}`. -/
def transposeSwapEquiv (n m : ℕ) :
    ((BitString m × BitString n) × BitString m) ≃ BitString n × (BitString m × BitString m) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun q := ((q.2.1, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 2 unitary `SWAP_{DC}` exchanging the `m`-qubit registers `D` and `C` (`main.tex:613`). -/
noncomputable def transposeSwapDC (n m : ℕ) :
    Matrix.unitaryGroup ((BitString m × BitString n) × BitString m) ℂ :=
  reindexUnitary (transposeSwapEquiv n m) (kronUnitary 1 (swapRegUnitary (BitString m)))

/-- Step 2 state `|Φ₁⟩ = SWAP_{DC} |Φ₀⟩` (`main.tex:615-616`). -/
noncomputable def transposePhi1 {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    EuclideanSpace ℂ ((BitString m × BitString n) × BitString m) :=
  unitaryEquiv (transposeSwapDC n m) (transposePhi0 S)

/-- **Step 2 exact identity (Section 3.2, `main.tex:615-620`)**:
`SWAP_{DC} |Φ₀⟩ = |Ψ(Sᵀ)⟩_{DR} ⊗ |0^m⟩_C`. -/
theorem transpose_step2 {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    transposePhi1 S = prodState (encodeMatrix Sᵀ) (ket (allZeros m)) := by
  ext ⟨⟨d, r⟩, c⟩
  have he : transposeSwapEquiv n m ((d, r), c) = (r, (d, c)) := rfl
  rw [transposePhi1, transposeSwapDC, unitaryEquiv_reindexUnitary_apply, he,
    unitaryEquiv_oneKron_apply]
  have hs := unitaryEquiv_swapRegUnitary_apply
    (WithLp.toLp 2 fun x : BitString m × BitString m ↦
      (stateEquiv (transposeSwapEquiv n m) (transposePhi0 S)).ofLp (r, x))
    d c
  rw [show ((swapRegUnitary (BitString m) : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (transposeSwapEquiv n m) (transposePhi0 S)).ofLp (r, k')) (d, c) =
      (unitaryEquiv (swapRegUnitary (BitString m))
        (WithLp.toLp 2 fun x : BitString m × BitString m ↦
          (stateEquiv (transposeSwapEquiv n m) (transposePhi0 S)).ofLp (r, x))).ofLp (d, c)
      from rfl, hs]
  simp only [stateEquiv_apply, transposeSwapEquiv, Equiv.coe_fn_symm_mk, transposePhi0,
    Equiv.symm_symm, Equiv.prodAssoc_apply, prodState_apply, encodeMatrix_apply,
    Matrix.transpose_apply, ket_apply, mul_comm]

/-- `|Φ₁⟩` has unit norm whenever `S` is normalized. -/
theorem norm_transposePhi1 {n m : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hS : IsNormalizedMatrix S) :
    ‖transposePhi1 S‖ = 1 := by
  rw [transpose_step2 S, norm_prodState, norm_ket, mul_one]
  have hT : IsNormalizedMatrix Sᵀ := by
    rw [isNormalizedMatrix_iff, Finset.sum_comm]
    exact (isNormalizedMatrix_iff S).mp hS
  exact norm_encodeMatrix_eq_one hT

/-- **Matrix transpose measurement probability (`main.tex:623`)**: measuring register `C` in `|0^m⟩`
succeeds with exact probability `1`. -/
theorem transpose_measureProb {n m : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hS : IsNormalizedMatrix S) :
    ancillaMeasureProb (allZeros m) (transposePhi1 S) = 1 := by
  rw [ancillaMeasureProb_eq_norm_sq]
  have hcond : ancillaCondState (allZeros m) (transposePhi1 S) = encodeMatrix Sᵀ := by
    ext ⟨d, r⟩
    simp [ancillaCondState_apply, transpose_step2 S]
  rw [hcond, norm_sq_encodeMatrix, Finset.sum_comm]
  exact (isNormalizedMatrix_iff S).mp hS

/-- Marginal measurement distribution via `Cslib.Quantum.measure`: outcome `|0^m⟩_C` has
weight `1`. -/
theorem transpose_measure_map_snd {n m : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hS : IsNormalizedMatrix S) :
    (Cslib.Quantum.measure (transposePhi1 S) (norm_transposePhi1 hS)).map Prod.snd (allZeros m) =
      1 := by
  rw [measure_map_snd_apply, transpose_measureProb hS, ENNReal.ofReal_one]

/-- **Matrix transpose post-measurement state (`main.tex:616-620`)**: measuring `C` in `|0^m⟩`
leaves register `(D, R)` in the exact state `|Ψ(Sᵀ)⟩`. -/
theorem transpose_postMeasure {n m : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hS : IsNormalizedMatrix S) :
    ancillaPostMeasure (allZeros m) (transposePhi1 S) = encodeMatrix Sᵀ := by
  have hcond : ancillaCondState (allZeros m) (transposePhi1 S) = encodeMatrix Sᵀ := by
    ext ⟨d, r⟩
    simp [ancillaCondState_apply, transpose_step2 S]
  have hT : IsNormalizedMatrix Sᵀ := by
    rw [isNormalizedMatrix_iff, Finset.sum_comm]
    exact (isNormalizedMatrix_iff S).mp hS
  rw [ancillaPostMeasure_eq, hcond, norm_encodeMatrix_eq_one hT, inv_one, Complex.ofReal_one,
    one_smul]

/-- Total qubit count for the elementary transpose circuit: `D` (`m`), `R` (`n`), `C` (`m`). -/
abbrev transposeWidth (n m : ℕ) : ℕ := m + n + m

/-- Explicit elementary CNOT circuit for Section 3.2: `SWAP_{DC}` using `3 * m` CNOT gates
(`O(m)` complexity, `0` scratch ancillas). -/
def transposeCodes (n m : ℕ) : List GateCode :=
  swapRegCodes 0 (m + n) m

/-- Well-formedness and classicality of `transposeCodes n m`. -/
theorem isClassical_transposeCodes (n m : ℕ) :
    IsClassical (transposeWidth n m) (transposeCodes n m) :=
  isClassical_swapRegCodes 0 (m + n) m (Or.inl (by omega))
    (by dsimp only [transposeWidth]; omega) (by dsimp only [transposeWidth]; omega)

/-- The compiled transpose circuit uses exclusively gates in `elementaryGateSet` (CNOTs) and has
exact length `3 * m` (`O(m)`). -/
theorem transpose_circuit_complexity (n m : ℕ) :
    (Circuit.ofCodes (transposeWidth n m) (transposeCodes n m)).IsOver elementaryGateSet ∧
    (Circuit.ofCodes (transposeWidth n m) (transposeCodes n m)).length = 3 * m :=
  ⟨isOver_ofCodes _ _,
    (length_ofCodes_of_wellFormed fun g hg ↦ (isClassical_transposeCodes n m g hg).2).trans
      (length_swapRegCodes 0 (m + n) m)⟩

/-- Wire-layout equivalence packing `((D, R), C)` onto `BitString (m + n + m)`. -/
def transposeWireEquiv (n m : ℕ) :
    ((BitString m × BitString n) × BitString m) ≃ BitString (transposeWidth n m) where
  toFun s q :=
    if h1 : q.val < m then s.1.1 ⟨q.val, h1⟩
    else if h2 : q.val < m + n then s.1.2 ⟨q.val - m, by omega⟩
    else s.2 ⟨q.val - (m + n), by have hq : q.val < m + n + m := q.isLt; omega⟩
  invFun x :=
    ((fun i ↦ x ⟨i.val, by dsimp only [transposeWidth]; omega⟩,
      fun i ↦ x ⟨m + i.val, by dsimp only [transposeWidth]; omega⟩),
     fun i ↦ x ⟨m + n + i.val, by dsimp only [transposeWidth]; omega⟩)
  left_inv s := by
    rcases s with ⟨⟨d, r⟩, c⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i; exact dite_eq_left i.isLt
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv x := by
    funext q; dsimp only
    by_cases h1 : q.val < m
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]; by_cases h2 : q.val < m + n
      · rw [dite_eq_left h2]; congr 1; apply Fin.ext; dsimp; omega
      · rw [dite_eq_right h2]; congr 1; apply Fin.ext; dsimp; omega

private lemma eval_classical_apply_tp {W : ℕ} {gs : List GateCode} (hcl : IsClassical W gs)
    (ψ : Qubits W) (y : BitString W) :
    (Circuit.eval (Circuit.ofCodes W gs) ψ).ofLp y =
      ∑ x : BitString W, if y = classicalRun gs x then ψ.ofLp x else 0 := by
  conv_lhs => rw [(sum_smul_ket ψ).symm]
  simp only [map_sum, map_smul, Circuit.eval_ofCodes_ket hcl, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]

/-- **Full elementary circuit correctness for Section 3.2**: running the `3 * m`-CNOT circuit
`transposeCodes n m` on `stateEquiv (transposeWireEquiv n m) (transposePhi0 S)` reproduces
`transposePhi1 S = |Ψ(Sᵀ)⟩_{DR} ⊗ |0^m⟩_C` identically. -/
theorem transpose_circuit_correct {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    Circuit.eval (Circuit.ofCodes (transposeWidth n m) (transposeCodes n m))
        (stateEquiv (transposeWireEquiv n m) (transposePhi0 S)) =
      stateEquiv (transposeWireEquiv n m) (transposePhi1 S) := by
  have hcl := isClassical_transposeCodes n m
  have hrun : ∀ (d : BitString m) (r : BitString n) (c : BitString m),
      classicalRun (transposeCodes n m) (transposeWireEquiv n m ((d, r), c)) =
        transposeWireEquiv n m ((c, r), d) := fun d r c ↦ by
    refine funext_readBit fun q ↦ ?_
    rw [transposeCodes, readBit_classicalRun_swapRegCodes 0 (m + n) m (Or.inl (by omega))
      (by dsimp only [transposeWidth]; omega) (by dsimp only [transposeWidth]; omega)]
    by_cases hq : q < transposeWidth n m
    · conv_rhs => rw [readBit_of_lt _ hq]
      dsimp only [transposeWireEquiv, Equiv.coe_fn_mk]
      simp only [zero_le, zero_add, Nat.sub_zero, true_and]
      by_cases h1 : q < m
      · rw [dite_eq_left h1, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
          readBit_of_lt _ (by dsimp only [transposeWidth]; omega)]
        dsimp only [transposeWireEquiv, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [dite_eq_right h1]; by_cases h2 : q < m + n
        · rw [dite_eq_left h2, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (by omega), readBit_of_lt _ hq]
          dsimp only [transposeWireEquiv, Equiv.coe_fn_mk]
          rw [dite_eq_right h1, dite_eq_left h2]
        · have hsub : m + n ≤ q ∧ q < m + n + m := by dsimp only [transposeWidth] at hq; omega
          rw [dite_eq_right h2, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hsub).elim),
            readBit_of_lt _ (by dsimp only [transposeWidth]; omega)]
          dsimp only [transposeWireEquiv, Equiv.coe_fn_mk]
          rw [dite_eq_left (by omega)]
    · have hnot1 : ¬ (0 ≤ q ∧ q < 0 + m) := by dsimp only [transposeWidth] at hq; omega
      have hnot2 : ¬ (m + n ≤ q ∧ q < m + n + m) := by dsimp only [transposeWidth] at hq; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim),
        readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]
  rw [transpose_step2 S]
  ext x
  rw [eval_classical_apply_tp hcl, stateEquiv_apply, prodState_apply, encodeMatrix_apply,
    Matrix.transpose_apply, ket_apply]
  rcases hp : (transposeWireEquiv n m).symm x with ⟨⟨c, r⟩, d⟩
  have hx : x = transposeWireEquiv n m ((c, r), d) := by
    rw [← hp]; exact ((transposeWireEquiv n m).apply_symm_apply x).symm
  rw [Finset.sum_eq_single (transposeWireEquiv n m ((d, r), c))]
  · rw [hrun d r c, ← hx]
    simp only [↓reduceIte, stateEquiv_apply, Equiv.symm_apply_apply, transposePhi0,
      Equiv.symm_symm, Equiv.prodAssoc_apply, prodState_apply, encodeMatrix_apply, ket_apply,
      mul_comm]
  · intro z _ hz
    have hne : x ≠ classicalRun (transposeCodes n m) z := by
      intro hEq
      apply hz
      rcases hzp : (transposeWireEquiv n m).symm z with ⟨⟨zd, zr⟩, zc⟩
      have hz_eq : z = transposeWireEquiv n m ((zd, zr), zc) := by
        rw [← hzp]; exact ((transposeWireEquiv n m).apply_symm_apply z).symm
      rw [hz_eq, hrun zd zr zc, hx] at hEq
      have hinj := (transposeWireEquiv n m).injective hEq
      have hc' : c = zc := congrArg (fun u ↦ u.1.1) hinj
      have hr' : r = zr := congrArg (fun u ↦ u.1.2) hinj
      have hd' : d = zd := congrArg Prod.snd hinj
      subst hc' hr' hd'
      exact hz_eq
    simp [hne]
  · simp

/-! ### Section 3.2 Remark: Zero-padded square transposition via `SWAP_{RC}` (`main.tex:628-631`) -/

/-- Zero-padding of a `2^n × 2^m` matrix `S` into a square `2^{max n m} × 2^{max n m}` matrix
(`main.tex:628-631`). -/
def padSquareMatrix {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ max n m)) (Fin (2 ^ max n m)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 ^ n then
      if hj : j.val < 2 ^ m then S ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Entries of `(padSquareMatrix S)ᵀ` recover `Sᵀ` on the upper-left `2^m × 2^n` block and vanish
outside it. -/
theorem padSquareMatrix_transpose_apply {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (i j : Fin (2 ^ max n m)) :
    (padSquareMatrix S)ᵀ i j =
      if hi : i.val < 2 ^ m then
        if hj : j.val < 2 ^ n then Sᵀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 := by
  simp only [Matrix.transpose_apply, padSquareMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- Zero-padding preserves the squared Frobenius norm and hence `IsNormalizedMatrix`. -/
theorem isNormalizedMatrix_padSquareMatrix {n m : ℕ}
    {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ} (hS : IsNormalizedMatrix S) :
    IsNormalizedMatrix (padSquareMatrix S) := by
  rw [isNormalizedMatrix_iff]
  have hn : 2 ^ n ≤ 2 ^ max n m := Nat.pow_le_pow_right (by norm_num) (le_max_left n m)
  have hm : 2 ^ m ≤ 2 ^ max n m := Nat.pow_le_pow_right (by norm_num) (le_max_right n m)
  have hinner : ∀ i : Fin (2 ^ max n m),
      (∑ j : Fin (2 ^ max n m), ‖padSquareMatrix S i j‖ ^ 2) =
        if hi : i.val < 2 ^ n then ∑ j : Fin (2 ^ m), ‖S ⟨i.val, hi⟩ j‖ ^ 2 else 0 := fun i ↦ by
    by_cases hi : i.val < 2 ^ n
    · simp only [hi, ↓reduceDIte]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hm)) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [padSquareMatrix, hi, j.isLt]
      · intro j _ hnot
        have hge : ¬ j.val < 2 ^ m := fun hlt ↦
          hnot (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [padSquareMatrix, hi, hge]
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [padSquareMatrix, hi]
  simp_rw [hinner]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hn)) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hn h)]
    have hsum : (∑ i : Fin (2 ^ n),
        if hi : (Fin.castLE hn i).val < 2 ^ n then
          ∑ j : Fin (2 ^ m), ‖S ⟨(Fin.castLE hn i).val, hi⟩ j‖ ^ 2
        else 0) = ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), ‖S i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    rw [hsum]
    exact (isNormalizedMatrix_iff S).mp hS
  · intro i _ hnot
    have hge : ¬ i.val < 2 ^ n := fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

/-- Direct square-matrix transposition unitary `SWAP_{RC}` on `BitString p × BitString p`
(`main.tex:631`). -/
noncomputable def squareTransposeUnitary (p : ℕ) :
    Matrix.unitaryGroup (BitString p × BitString p) ℂ :=
  swapRegUnitary (BitString p)

/-- Applying `SWAP_{RC}` to `|Ψ(M)⟩` produces `|Ψ(Mᵀ)⟩` directly with probability `1` and zero
ancillas (`main.tex:631`). -/
theorem squareTranspose_correct {p : ℕ} (M : Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℂ) :
    unitaryEquiv (squareTransposeUnitary p) (encodeMatrix M) = encodeMatrix Mᵀ := by
  ext ⟨r, c⟩
  rw [squareTransposeUnitary, unitaryEquiv_swapRegUnitary_apply, encodeMatrix_apply,
    encodeMatrix_apply, Matrix.transpose_apply]

/-- Zero-padding `S` and applying `SWAP_{RC}` on `max n m`-qubit registers produces
`|Ψ((padSquareMatrix S)ᵀ)⟩` (`main.tex:628-631`). -/
theorem squareTranspose_pad_correct {n m : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    unitaryEquiv (squareTransposeUnitary (max n m)) (encodeMatrix (padSquareMatrix S)) =
      encodeMatrix (padSquareMatrix S)ᵀ :=
  squareTranspose_correct (padSquareMatrix S)

/-- Explicit elementary CNOT circuit for `SWAP_{RC}` on `2 * p` qubits: `3 * p` CNOT gates
(`O(p)`, i.e. `O(n)` for `n ≥ m` or square `2^n × 2^n` matrices). -/
def squareTransposeCodes (p : ℕ) : List GateCode :=
  swapRegCodes 0 p p

/-- Classicality and well-formedness of `squareTransposeCodes p`. -/
theorem isClassical_squareTransposeCodes (p : ℕ) :
    IsClassical (2 * p) (squareTransposeCodes p) :=
  isClassical_swapRegCodes 0 p p (Or.inl (by omega)) (by omega) (by omega)

/-- The `SWAP_{RC}` circuit uses only elementary CNOT gates and has exact length `3 * p`. -/
theorem squareTranspose_circuit_complexity (p : ℕ) :
    (Circuit.ofCodes (2 * p) (squareTransposeCodes p)).IsOver elementaryGateSet ∧
    (Circuit.ofCodes (2 * p) (squareTransposeCodes p)).length = 3 * p :=
  ⟨isOver_ofCodes _ _,
    (length_ofCodes_of_wellFormed fun g hg ↦ (isClassical_squareTransposeCodes p g hg).2).trans
      (length_swapRegCodes 0 p p)⟩

/-- Wire-layout equivalence packing `(R, C)` onto `BitString (2 * p)`. -/
def squareTransposeWireEquiv (p : ℕ) :
    (BitString p × BitString p) ≃ BitString (2 * p) where
  toFun s q :=
    if h : q.val < p then s.1 ⟨q.val, h⟩
    else s.2 ⟨q.val - p, by have := q.isLt; omega⟩
  invFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun i ↦ x ⟨p + i.val, by omega⟩)
  left_inv s := by
    rcases s with ⟨r, c⟩
    refine Prod.ext ?_ ?_
    · funext i; exact dite_eq_left i.isLt
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv x := by
    funext q; dsimp only
    by_cases h1 : q.val < p
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]; congr 1; apply Fin.ext; dsimp; omega

/-- **Full elementary circuit correctness for the Remark (`main.tex:628-631`)**: running the
`3 * p`-CNOT circuit `squareTransposeCodes p` on `|Ψ(M)⟩` yields `|Ψ(Mᵀ)⟩`. -/
theorem squareTranspose_circuit_correct {p : ℕ} (M : Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℂ) :
    Circuit.eval (Circuit.ofCodes (2 * p) (squareTransposeCodes p))
        (stateEquiv (squareTransposeWireEquiv p) (encodeMatrix M)) =
      stateEquiv (squareTransposeWireEquiv p) (encodeMatrix Mᵀ) := by
  have hcl := isClassical_squareTransposeCodes p
  have hrun : ∀ r c : BitString p,
      classicalRun (squareTransposeCodes p) (squareTransposeWireEquiv p (r, c)) =
        squareTransposeWireEquiv p (c, r) := fun r c ↦ by
    refine funext_readBit fun q ↦ ?_
    rw [squareTransposeCodes, readBit_classicalRun_swapRegCodes 0 p p (Or.inl (by omega))
      (by omega) (by omega)]
    by_cases hq : q < 2 * p
    · conv_rhs => rw [readBit_of_lt _ hq]
      dsimp only [squareTransposeWireEquiv, Equiv.coe_fn_mk]
      simp only [zero_le, zero_add, Nat.sub_zero, true_and]
      by_cases h1 : q < p
      · rw [dite_eq_left h1, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), readBit_of_lt _ (by omega)]
        dsimp only [squareTransposeWireEquiv, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega)]
        congr 1; apply Fin.ext; dsimp; omega
      · have hsub : p ≤ q ∧ q < p + p := by omega
        rw [dite_eq_right h1, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hsub).elim), readBit_of_lt _ (by omega)]
        dsimp only [squareTransposeWireEquiv, Equiv.coe_fn_mk]
        rw [dite_eq_left (by omega)]
    · have hnot1 : ¬ (0 ≤ q ∧ q < 0 + p) := by omega
      have hnot2 : ¬ (p ≤ q ∧ q < p + p) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim),
        readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]
  ext x
  rw [eval_classical_apply_tp hcl, stateEquiv_apply, encodeMatrix_apply, Matrix.transpose_apply]
  rcases hp : (squareTransposeWireEquiv p).symm x with ⟨c, r⟩
  have hx : x = squareTransposeWireEquiv p (c, r) := by
    rw [← hp]; exact ((squareTransposeWireEquiv p).apply_symm_apply x).symm
  rw [Finset.sum_eq_single (squareTransposeWireEquiv p (r, c))]
  · rw [hrun r c, ← hx]
    simp only [↓reduceIte, stateEquiv_apply, Equiv.symm_apply_apply, encodeMatrix_apply]
  · intro z _ hz
    have hne : x ≠ classicalRun (squareTransposeCodes p) z := by
      intro hEq
      apply hz
      rcases hzp : (squareTransposeWireEquiv p).symm z with ⟨zr, zc⟩
      have hz_eq : z = squareTransposeWireEquiv p (zr, zc) := by
        rw [← hzp]; exact ((squareTransposeWireEquiv p).apply_symm_apply z).symm
      rw [hz_eq, hrun zr zc, hx] at hEq
      have hinj := (squareTransposeWireEquiv p).injective hEq
      have hc' : c = zc := congrArg Prod.fst hinj
      have hr' : r = zr := congrArg Prod.snd hinj
      subst hc' hr'
      exact hz_eq
    simp [hne]
  · simp

/-! ### Non-degenerate concrete joint witnesses across all four algorithms -/

/-- Non-degenerate complex unit-norm `4 × 4` witness matrix (`n = 2`, `m = 2`, complex entry
`I / 2`, trace `1 ≠ 0`). -/
noncomputable def witnessMatrix4 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 1 => Complex.I / 2
    | 2, 0 => 1 / 2
    | 3, 3 => 1 / 2
    | _, _ => 0

/-- `witnessMatrix4` is normalized (`‖witnessMatrix4‖_F^2 = 1`). -/
theorem isNormalizedMatrix_witnessMatrix4 : IsNormalizedMatrix witnessMatrix4 := by
  rw [isNormalizedMatrix_iff]
  change ∑ i : Fin 4, ∑ j : Fin 4, ‖witnessMatrix4 i j‖ ^ 2 = 1
  simp only [Fin.sum_univ_four, witnessMatrix4, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num [Complex.norm_I]

/-- `witnessMatrix4` has nonzero trace `1`. -/
theorem trace_witnessMatrix4 : witnessMatrix4.trace = 1 := by
  change ∑ i : Fin 4, witnessMatrix4 i i = 1
  simp only [Fin.sum_univ_four, witnessMatrix4, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num

/-- Non-degenerate rectangular `2 × 4` complex unit-norm witness matrix (`n = 1`, `m = 2`). -/
noncomputable def witnessMatrix2x4 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 2)) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 3 => Complex.I / 2
    | 1, 1 => 1 / 2
    | 1, 2 => 1 / 2
    | _, _ => 0

/-- `witnessMatrix2x4` is normalized (`‖witnessMatrix2x4‖_F^2 = 1`). -/
theorem isNormalizedMatrix_witnessMatrix2x4 : IsNormalizedMatrix witnessMatrix2x4 := by
  rw [isNormalizedMatrix_iff]
  change ∑ i : Fin 2, ∑ j : Fin 4, ‖witnessMatrix2x4 i j‖ ^ 2 = 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, witnessMatrix2x4, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num [Complex.norm_I]

/-- Joint non-degenerate witness verifying the headline measurement probabilities and normalization
invariants across all four algorithms (Row Addition, Row Swapping, Trace Calculation, and Matrix
Transpose + Zero-Padded Remark). -/
theorem joint_algorithms_witness :
    ancillaMeasureProb (allZeros 2, false)
        (rowAddPhi5 witnessMatrix4 (0 : Fin (2 ^ 2)) (2 : Fin (2 ^ 2))) =
      rowAddNorm witnessMatrix4 (0 : Fin (2 ^ 2)) (2 : Fin (2 ^ 2)) ^ 2 / 8 ∧
    ancillaMeasureProb (allZeros 3, true)
        (rowSwapPhi5 witnessMatrix4 (0 : Fin (2 ^ 2)) (2 : Fin (2 ^ 2))) =
      1 / 24 ∧
    ancillaMeasureProb true (tracePhi4 witnessMatrix4) = 1 / 64 ∧
    ancillaMeasureProb (allZeros 2) (transposePhi1 witnessMatrix2x4) = 1 ∧
    IsNormalizedMatrix (padSquareMatrix witnessMatrix2x4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rowAdd_measureProb witnessMatrix4 (by decide)
  · exact rowSwap_measureProb isNormalizedMatrix_witnessMatrix4 (by decide)
  · rw [trace_measureProb, trace_witnessMatrix4]
    norm_num
  · exact transpose_measureProb isNormalizedMatrix_witnessMatrix2x4
  · exact isNormalizedMatrix_padSquareMatrix isNormalizedMatrix_witnessMatrix2x4

end Papers.arxiv_2501_15137
