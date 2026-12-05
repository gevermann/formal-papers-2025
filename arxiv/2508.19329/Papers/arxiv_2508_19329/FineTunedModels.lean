module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.MatrixPauliTools

/-!
# Fine-Tuned Single-Weyl and Single-Dirac Converse Models (`sec:NNthm`, `sec:finetuned`)

Formalization of the Section 2 cubic single-Weyl Bloch model (`weylSingleModel`) and the Section
4.1 fine-tuned single-Dirac Bloch Hamiltonian `H_FT` (`eq:finetuned`) together with their
`U(1)_UV` / time-reversal symmetric mass perturbations opening a full spectral gap.
-/

public section

namespace Papers.arxiv_2508_19329

open Matrix Complex
open scoped Kronecker

/-! ## 1. Fine-Tuned Lattice Mass `m_FT(k)` -/

/-- Lattice mass `m_FT(k) = 3 - cos k_x - cos k_y - cos k_z`. -/
noncomputable def mFT (k : Fin 3 → ℝ) : ℝ :=
  3 - Real.cos (k 0) - Real.cos (k 1) - Real.cos (k 2)

theorem mFT_def (k : Fin 3 → ℝ) :
    mFT k = 3 - Real.cos (k 0) - Real.cos (k 1) - Real.cos (k 2) := (rfl)

theorem mFT_nonneg (k : Fin 3 → ℝ) : 0 ≤ mFT k := by
  dsimp only [mFT]; linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1), Real.cos_le_one (k 2)]

theorem mFT_neg (k : Fin 3 → ℝ) : mFT (-k) = mFT k := by simp [mFT, Real.cos_neg]

theorem mFT_eq_zero_iff (k : Fin 3 → ℝ) :
    mFT k = 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) := by
  have h0 := Real.cos_le_one (k 0); have h1 := Real.cos_le_one (k 1)
  have h2 := Real.cos_le_one (k 2)
  refine ⟨fun hm i => (cos_eq_one_iff_int (k i)).mp ?_, fun hk => ?_⟩
  · dsimp only [mFT] at hm; fin_cases i <;> [change Real.cos (k 0) = 1; change Real.cos (k 1) = 1;
      change Real.cos (k 2) = 1] <;> linarith
  · simp [mFT, (cos_eq_one_iff_int (k 0)).mpr (hk 0), (cos_eq_one_iff_int (k 1)).mpr (hk 1),
      (cos_eq_one_iff_int (k 2)).mpr (hk 2)]; norm_num

theorem mFT_ge_two_of_nonGamma_isTRIM {k : Fin 3 → ℝ} (hk : IsTRIM 3 k)
    (hnot : ¬ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi)) : 2 ≤ mFT k := by
  push Not at hnot; obtain ⟨i, hi⟩ := hnot; obtain ⟨n, hn⟩ := (isTRIM_def 3 k).mp hk i
  have ⟨q, hq⟩ : ∃ q : ℤ, n = 2 * q + 1 := if h2 : n % 2 = 0 then False.elim (hi (n / 2) (by
    have hn2 : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
    rw [hn, hn2]; ring)) else ⟨(n - 1) / 2, by omega⟩
  have hci : Real.cos (k i) = -1 := by
    rw [hn, hq]; push_cast; rw [show (2 * (q : ℝ) + 1) * Real.pi =
      Real.pi + (q : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have h0 := Real.cos_le_one (k 0); have h1 := Real.cos_le_one (k 1)
  have h2 := Real.cos_le_one (k 2)
  simp only [mFT]; fin_cases i <;> [change Real.cos (k 0) = -1 at hci;
    change Real.cos (k 1) = -1 at hci; change Real.cos (k 2) = -1 at hci] <;> linarith

private theorem sin_sq_add_mFT_eq_zero_iff (c : ℝ) (hc : 0 < c) (k : Fin 3 → ℝ) :
    (Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2) * c + mFT k ^ 2 = 0 ↔
      ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) := by
  have hs0 : 0 ≤ (Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2) * c :=
    mul_nonneg (by positivity) hc.le
  refine ⟨fun h => (mFT_eq_zero_iff k).mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (mFT k)])),
    fun hk => ?_⟩
  have htr : IsTRIM 3 k := fun i => let ⟨m, hm⟩ := hk i; ⟨2 * m, by rw [hm]; push_cast; ring⟩
  rw [(sin_sq_sum_eq_zero_iff_isTRIM k).mpr htr, (mFT_eq_zero_iff k).mpr hk]; norm_num

/-! ## 2. Section 2 Fine-Tuned Single-Weyl Cubic Model -/

/-- `4 × 4` BdG Hamiltonian matrix of the `b` sector in the fine-tuned single-Weyl cubic model. -/
noncomputable def weylSingleBlockMat (k : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((Real.sin (k 0) : ℂ) • kron4 pauliI pauliX +
    (Real.sin (k 2) : ℂ) • kron4 pauliI pauliZ + (Real.sin (k 1) : ℂ) • kron4 pauliZ pauliY) +
    (mFT k : ℂ) • kron4 pauliX pauliY

theorem weylSingleBlockMat_def (k : Fin 3 → ℝ) :
    weylSingleBlockMat k =
      ((1 / 2 : ℝ) : ℂ) • ((Real.sin (k 0) : ℂ) • kron4 pauliI pauliX +
        (Real.sin (k 2) : ℂ) • kron4 pauliI pauliZ + (Real.sin (k 1) : ℂ) • kron4 pauliZ pauliY) +
        (mFT k : ℂ) • kron4 pauliX pauliY := (rfl)

/-- `4`-band `b`-sector BdG Bloch Hamiltonian of the fine-tuned single-Weyl cubic model. -/
noncomputable def weylSingleBlock : BlochHamiltonian 3 4 where
  toFun := weylSingleBlockMat
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => by
    simp only [weylSingleBlockMat, mFT]; fun_prop
  isHermitian k := (isHermitian_real_smul
    (((isHermitian_real_smul (kron4_isHermitian isHermitian_pauliI isHermitian_pauliX) _).add
      (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliI isHermitian_pauliZ) _)).add
      (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliZ isHermitian_pauliY) _))
    (1 / 2)).add (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliX isHermitian_pauliY) _)
  periodic k i := by
    simp only [weylSingleBlockMat, mFT, sin_add_two_pi_coord, cos_add_two_pi_coord]

@[simp] theorem weylSingleBlock_apply (k : Fin 3 → ℝ) :
    weylSingleBlock k = weylSingleBlockMat k := (rfl)

theorem weylSingleBlock_sq (k : Fin 3 → ℝ) :
    weylSingleBlock k ^ 2 = ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2) / 4 +
      mFT k ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hsum : weylSingleBlock k = ((Real.sin (k 0) / 2 : ℝ) : ℂ) • k4 0 1 +
      ((Real.sin (k 2) / 2 : ℝ) : ℂ) • k4 0 3 + ((Real.sin (k 1) / 2 : ℝ) : ℂ) • k4 3 2 +
      (mFT k : ℂ) • k4 1 2 := by
    rw [weylSingleBlock_apply, weylSingleBlockMat, k4_def, k4_def, k4_def, k4_def,
      pauli4_zero, pauli4_one, pauli4_two, pauli4_three]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; module
  rw [hsum, k4_sum4_sq 0 1 0 3 3 2 1 2 (by decide)]; congr 1; push_cast; ring

theorem weylSingleBlock_node_iff (k : Fin 3 → ℝ) :
    ¬ weylSingleBlock.HasGapAt k 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) := by
  rw [weylSingleBlock.not_hasGapAt_zero_iff_sq (weylSingleBlock_sq k)]
  simpa [div_eq_mul_inv] using sin_sq_add_mFT_eq_zero_iff (1 / 4) (by norm_num) k

private theorem trimInIco_not_two_pi_mul {b : Fin 3 → Bool} (hb : b ≠ fun _ => false) :
    ¬ ∀ i : Fin 3, ∃ m : ℤ, trimInIco b i = m * (2 * Real.pi) := by
  intro hall
  have hex : ∃ i : Fin 3, b i = true := by
    by_contra h
    push Not at h
    exact hb (funext fun i => Bool.eq_false_iff.mpr (h i))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨m, hm⟩ := hall i
  change (if b i then Real.pi else 0) = m * (2 * Real.pi) at hm
  simp only [hi, ↓reduceIte] at hm
  have hZ : (1 : ℤ) = 2 * m := by
    have hpi : ((1 : ℤ) : ℝ) * Real.pi = ((2 * m : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hpi
  omega

theorem weylSingleBlock_gapped_other_trims {b : Fin 3 → Bool} (hb : b ≠ fun _ => false) :
    weylSingleBlock.HasGapAt (trimInIco b) 0 := by
  by_contra h; exact trimInIco_not_two_pi_mul hb ((weylSingleBlock_node_iff _).mp h)

/-- Full `6`-band `(a, b)` Bloch Hamiltonian of the fine-tuned single-Weyl cubic model. -/
noncomputable def weylSingleModel : BlochHamiltonian 3 6 where
  toFun k := (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    (weylSingleBlock k)).reindex finSumFinEquiv finSumFinEquiv
  continuous_toFun := continuous_fromBlocks_reindex continuous_const weylSingleBlock.continuous
  isHermitian k := isHermitian_fromBlocks_one (weylSingleBlock.isHermitian k)
  periodic k i := by simp [weylSingleBlock.periodic_single]

@[simp] theorem weylSingleModel_apply (k : Fin 3 → ℝ) :
    weylSingleModel k = (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      (weylSingleBlock k)).reindex finSumFinEquiv finSumFinEquiv := (rfl)

/-- `U(1)_UV` unitary symmetry acting with charge `1` on `a` and `0` on `b`. -/
noncomputable def u1WeylSingle (θ : ℝ) : Matrix.unitaryGroup (Fin 6) ℂ :=
  ⟨(Matrix.fromBlocks (Complex.exp (I * θ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
    (1 : Matrix (Fin 4) (Fin 4) ℂ)).reindex finSumFinEquiv finSumFinEquiv, by
    have hexp : (starRingEnd ℂ) (Complex.exp (I * θ)) * Complex.exp (I * θ) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_reindex,
      ← coe_reindexAlgEquiv ℂ ℂ finSumFinEquiv, ← map_mul, fromBlocks_conjTranspose,
      fromBlocks_multiply]
    simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, mul_one, mul_smul_comm, smul_smul, RCLike.star_def,
      hexp, one_smul, fromBlocks_one, map_one]⟩

theorem u1WeylSingle_coe (θ : ℝ) :
    (u1WeylSingle θ : Matrix (Fin 6) (Fin 6) ℂ) =
      (Matrix.fromBlocks (Complex.exp (I * θ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
        (1 : Matrix (Fin 4) (Fin 4) ℂ)).reindex finSumFinEquiv finSumFinEquiv := (rfl)

theorem weylSingleModel_u1_comm (θ : ℝ) (k : Fin 3 → ℝ) :
    (u1WeylSingle θ : Matrix (Fin 6) (Fin 6) ℂ) * weylSingleModel k =
      weylSingleModel k * (u1WeylSingle θ : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [u1WeylSingle_coe, weylSingleModel_apply]
  change (reindexAlgEquiv ℂ ℂ finSumFinEquiv _) * (reindexAlgEquiv ℂ ℂ finSumFinEquiv _) =
    (reindexAlgEquiv ℂ ℂ finSumFinEquiv _) * (reindexAlgEquiv ℂ ℂ finSumFinEquiv _)
  rw [← map_mul, ← map_mul]; congr 1; simp [fromBlocks_multiply]

theorem weylSingleModel_node_iff (k : Fin 3 → ℝ) :
    ¬ weylSingleModel.HasGapAt k 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) := by
  rw [weylSingleModel.not_hasGapAt_zero_iff_det, weylSingleModel_apply,
    det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul,
    ← weylSingleBlock.not_hasGapAt_zero_iff_det k, weylSingleBlock_node_iff k]

theorem weylSingleModel_gapped_other_trims {b : Fin 3 → Bool} (hb : b ≠ fun _ => false) :
    weylSingleModel.HasGapAt (trimInIco b) 0 := by
  by_contra h; exact trimInIco_not_two_pi_mul hb ((weylSingleModel_node_iff _).mp h)

/-- `U(1)_UV`-symmetric mass perturbation `m(k) ↦ m(k) + ε` on `weylSingleModel`. -/
noncomputable def weylSingleModelPerturbed (ε : ℝ) : BlochHamiltonian 3 6 where
  toFun k := (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    (weylSingleBlock k + (ε : ℂ) • kron4 pauliX pauliY)).reindex finSumFinEquiv finSumFinEquiv
  continuous_toFun :=
    continuous_fromBlocks_reindex continuous_const (weylSingleBlock.continuous.add continuous_const)
  isHermitian k := isHermitian_fromBlocks_one ((weylSingleBlock.isHermitian k).add
    (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliX isHermitian_pauliY) ε))
  periodic k i := by simp [weylSingleBlock.periodic_single]

@[simp] theorem weylSingleModelPerturbed_apply (ε : ℝ) (k : Fin 3 → ℝ) :
    weylSingleModelPerturbed ε k = (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      (weylSingleBlock k + (ε : ℂ) • kron4 pauliX pauliY)).reindex
      finSumFinEquiv finSumFinEquiv := (rfl)

theorem weylSingleModelPerturbed_u1_comm (ε θ : ℝ) (k : Fin 3 → ℝ) :
    (u1WeylSingle θ : Matrix (Fin 6) (Fin 6) ℂ) * weylSingleModelPerturbed ε k =
      weylSingleModelPerturbed ε k * (u1WeylSingle θ : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [u1WeylSingle_coe, weylSingleModelPerturbed_apply]
  change (reindexAlgEquiv ℂ ℂ finSumFinEquiv _) * (reindexAlgEquiv ℂ ℂ finSumFinEquiv _) =
    (reindexAlgEquiv ℂ ℂ finSumFinEquiv _) * (reindexAlgEquiv ℂ ℂ finSumFinEquiv _)
  rw [← map_mul, ← map_mul]; congr 1; simp [fromBlocks_multiply]

theorem weylSingleModelPerturbed_gapped {ε : ℝ} (hε : 0 < ε) :
    (weylSingleModelPerturbed ε).IsGapped 0 := by
  rw [BlochHamiltonian.isGapped_iff_det_ne_zero]; intro k
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, weylSingleModelPerturbed_apply,
    det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]
  let B := weylSingleBlock k + (ε : ℂ) • kron4 pauliX pauliY
  have hB : B = ((Real.sin (k 0) / 2 : ℝ) : ℂ) • k4 0 1 +
      ((Real.sin (k 2) / 2 : ℝ) : ℂ) • k4 0 3 + ((Real.sin (k 1) / 2 : ℝ) : ℂ) • k4 3 2 +
      ((mFT k + ε : ℝ) : ℂ) • k4 1 2 := by
    dsimp only [B]; rw [weylSingleBlock_apply, weylSingleBlockMat, k4_def, k4_def, k4_def, k4_def,
      pauli4_zero, pauli4_one, pauli4_two, pauli4_three]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add]; module
  have hsq : B ^ 2 = ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2) / 4 +
      (mFT k + ε) ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [hB, k4_sum4_sq 0 1 0 3 3 2 1 2 (by decide)]; congr 1; push_cast; ring
  rw [ne_eq, det_eq_zero_iff_of_sq_eq_smul_one hsq]; have hm := mFT_nonneg k
  nlinarith [sq_nonneg (Real.sin (k 0)), sq_nonneg (Real.sin (k 1)), sq_nonneg (Real.sin (k 2)),
    sq_pos_of_pos (by linarith : 0 < mFT k + ε)]

/-! ## 3. Section 4.1 Fine-Tuned Single-Dirac Model `H_FT` -/

/-- Fine-tuned `4 × 4` Dirac matrix `H_FT(k)` in `Fin 2 × Fin 2` tensor coordinates. -/
noncomputable def hFTMat (k : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Real.sin (k 0) : ℂ) • (pauliZ ⊗ₖ pauliX) + (Real.sin (k 1) : ℂ) • (pauliZ ⊗ₖ pauliY) +
    (Real.sin (k 2) : ℂ) • (pauliZ ⊗ₖ pauliZ) + (mFT k : ℂ) • (pauliX ⊗ₖ pauliI)

theorem hFTMat_def (k : Fin 3 → ℝ) :
    hFTMat k = (Real.sin (k 0) : ℂ) • (pauliZ ⊗ₖ pauliX) +
      (Real.sin (k 1) : ℂ) • (pauliZ ⊗ₖ pauliY) + (Real.sin (k 2) : ℂ) • (pauliZ ⊗ₖ pauliZ) +
      (mFT k : ℂ) • (pauliX ⊗ₖ pauliI) := (rfl)

/-- Fine-tuned single-Dirac `4`-band Bloch Hamiltonian `H_FT` (`eq:finetuned`). -/
noncomputable def hFT : BlochHamiltonian 3 4 where
  toFun k := (hFTMat k).reindex finProdFinEquiv finProdFinEquiv
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => by
    simp only [Matrix.reindex_apply, hFTMat, mFT]; fun_prop
  isHermitian k := by
    rw [show (hFTMat k).reindex finProdFinEquiv finProdFinEquiv =
      (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliX + (Real.sin (k 1) : ℂ) • kron4 pauliZ pauliY +
        (Real.sin (k 2) : ℂ) • kron4 pauliZ pauliZ + (mFT k : ℂ) • kron4 pauliX pauliI from by
      ext i j; simp [hFTMat, kron4_def]]
    exact (((isHermitian_real_smul (kron4_isHermitian isHermitian_pauliZ isHermitian_pauliX) _).add
      (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliZ isHermitian_pauliY) _)).add
      (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliZ isHermitian_pauliZ) _)).add
      (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliX isHermitian_pauliI) _)
  periodic k i := by simp only [hFTMat, mFT, sin_add_two_pi_coord, cos_add_two_pi_coord]

@[simp] theorem hFT_apply (k : Fin 3 → ℝ) :
    hFT k = (hFTMat k).reindex finProdFinEquiv finProdFinEquiv := (rfl)

private theorem hFT_eq_k4 (k : Fin 3 → ℝ) :
    hFT k = (Real.sin (k 0) : ℂ) • k4 3 1 + (Real.sin (k 1) : ℂ) • k4 3 2 +
      (Real.sin (k 2) : ℂ) • k4 3 3 + (mFT k : ℂ) • k4 1 0 := by
  ext a b; simp [hFT_apply, hFTMat, k4_def, kron4_def]

theorem hFT_sq (k : Fin 3 → ℝ) :
    hFT k ^ 2 = ((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2 +
      mFT k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [hFT_eq_k4]; exact k4_sum4_sq 3 1 3 2 3 3 1 0 (by decide) _ _ _ _

theorem hFTMat_sq (k : Fin 3 → ℝ) :
    hFTMat k ^ 2 = ((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2 +
      mFT k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  simpa [map_pow, map_smul, map_one, hFT_apply] using congrArg
    (fun M : Matrix (Fin 4) (Fin 4) ℂ =>
      (reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := 2) (n := 2))).symm M) (hFT_sq k)

theorem hFT_hasTimeReversalSymm : HasTimeReversalSymm hFT utTR4 := by
  rw [hasTimeReversalSymm_def]; refine ⟨utTR4_sq, fun k => ?_⟩
  rw [hFT_eq_k4 k, hFT_eq_k4 (-k), map_star_add, map_star_add, map_star_add, map_star_real_smul,
    map_star_real_smul, map_star_real_smul, map_star_real_smul]
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, k4_tr]
  simp [Real.sin_neg, mFT_neg, neg_smul]

theorem hFT_node_iff (k : Fin 3 → ℝ) :
    ¬ hFT.HasGapAt k 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) := by
  rw [hFT.not_hasGapAt_zero_iff_sq (hFT_sq k)]
  simpa using sin_sq_add_mFT_eq_zero_iff 1 zero_lt_one k

theorem hFT_unique_node_Icc {k : Fin 3 → ℝ} (hk : ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) :
    ¬ hFT.HasGapAt k 0 ↔ k = 0 := by
  rw [hFT_node_iff k]
  refine ⟨fun h => funext fun i => ?_, fun h i => ⟨0, by simp [h]⟩⟩
  obtain ⟨m, hm⟩ := h i
  have hm_cos : Real.cos (k i) = 1 := by
    rw [hm, show (m : ℝ) * (2 * Real.pi) = 0 + m * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  exact eq_zero_of_cos_eq_one_of_mem_Icc (hk i) hm_cos

theorem hFT_gapped_other_trims {b : Fin 3 → Bool} (hb : b ≠ fun _ => false) :
    hFT.HasGapAt (trimInIco b) 0 := by
  by_contra h; exact trimInIco_not_two_pi_mul hb ((hFT_node_iff _).mp h)

/-- TR-preserving symmetric mass perturbation `H_FT(k) + ε (σˣ ⊗ 1)`. -/
noncomputable def hFTPerturbed (ε : ℝ) : BlochHamiltonian 3 4 where
  toFun k := hFT k + (ε : ℂ) • kron4 pauliX pauliI
  continuous_toFun := hFT.continuous.add continuous_const
  isHermitian k := (hFT.isHermitian k).add
    (isHermitian_real_smul (kron4_isHermitian isHermitian_pauliX isHermitian_pauliI) ε)
  periodic k i := by simp [hFT.periodic_single]

@[simp] theorem hFTPerturbed_apply (ε : ℝ) (k : Fin 3 → ℝ) :
    hFTPerturbed ε k = hFT k + (ε : ℂ) • kron4 pauliX pauliI := (rfl)

theorem hFTPerturbed_hasTimeReversalSymm (ε : ℝ) : HasTimeReversalSymm (hFTPerturbed ε) utTR4 := by
  rw [hasTimeReversalSymm_def]; refine ⟨utTR4_sq, fun k => ?_⟩
  rw [hFTPerturbed_apply, hFTPerturbed_apply, ← pauli4_one, ← pauli4_zero, ← k4_def,
    map_star_add, map_star_real_smul, mul_add, add_mul, hFT_hasTimeReversalSymm.2 k,
    mul_smul_comm, smul_mul_assoc, k4_tr]
  simp

theorem hFTPerturbed_gapped {ε : ℝ} (hε : 0 < ε) : (hFTPerturbed ε).IsGapped 0 := by
  intro k
  have hsum : hFTPerturbed ε k = (Real.sin (k 0) : ℂ) • k4 3 1 +
      (Real.sin (k 1) : ℂ) • k4 3 2 + (Real.sin (k 2) : ℂ) • k4 3 3 +
      ((mFT k + ε : ℝ) : ℂ) • k4 1 0 := by
    rw [hFTPerturbed_apply, hFT_eq_k4, ← pauli4_one, ← pauli4_zero, ← k4_def]
    push_cast; module
  have hsq : hFTPerturbed ε k ^ 2 = ((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
      Real.sin (k 2) ^ 2 + (mFT k + ε) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [hsum]; exact k4_sum4_sq 3 1 3 2 3 3 1 0 (by decide) _ _ _ _
  refine (hFTPerturbed ε).hasGapAt_zero_of_sq_ne ?_ hsq
  have hm := mFT_nonneg k
  have hpos : 0 < (mFT k + ε) ^ 2 := sq_pos_of_pos (by linarith)
  linarith [sq_nonneg (Real.sin (k 0)), sq_nonneg (Real.sin (k 1)), sq_nonneg (Real.sin (k 2))]

end Papers.arxiv_2508_19329
