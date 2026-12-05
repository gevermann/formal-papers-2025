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
public import Papers.arxiv_2508_19329.SmoothCutoffs

/-!
# Almost-Local Non-On-Site Dirac Models (`sec:nononsiteU(1)`)

Formalization of Section 4.2 (`sec:nononsiteU(1)`) of `arXiv:2508.19329v1` under standard Lean
axioms: `H_8DSM`, `H_8DSM^BdG`, the smoothly gapped single-node BdG models `H_1DSM^BdG`,
the non-compact generator `S₁`, the `C₂`-odd mass `M μ^z σ^x`, the quantized generator `S₂`,
and the modified rotation `C̃₂(k)` breaking `U(1)_V` normality.
-/

public section

namespace Papers.arxiv_2508_19329

open Complex Matrix
open scoped Kronecker Matrix

private theorem i_smul_mem_unitary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hH : A.IsHermitian) (hsq : (I • A) ^ 2 = -1) : I • A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul, hH.eq,
    Complex.star_def, Complex.conj_I, neg_smul, mul_neg, ← sq, hsq, neg_neg]

private theorem smul_k8_300_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (r : ℂ) • kron8 pauliZ pauliI pauliI ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h (finProd3Equiv (0, 0, 0))) (finProd3Equiv (0, 0, 0))
  change (r : ℂ) * (k8 3 0 0) (finProd3Equiv (0, 0, 0)) (finProd3Equiv (0, 0, 0)) = 0 at h0
  rw [k8_three_zero_zero_at_00, mul_one, Complex.ofReal_eq_zero] at h0; exact hr h0

/-! ## 1. Eight-Node Dirac Semimetal `H_8DSM` (`eq:8DSM`) -/

/-- `4`-band `8`-node Dirac semimetal `H_8DSM(k)` (`eq:8DSM`). -/
noncomputable def h8DSM : BlochHamiltonian 3 4 where
  toFun k := (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliX +
    (Real.sin (k 1) : ℂ) • kron4 pauliZ pauliZ + (Real.sin (k 2) : ℂ) • kron4 pauliZ pauliY
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  isHermitian k := ((kron4_isHermitian_real_smul isHermitian_pauliZ isHermitian_pauliX _).add
      (kron4_isHermitian_real_smul isHermitian_pauliZ isHermitian_pauliZ _)).add
    (kron4_isHermitian_real_smul isHermitian_pauliZ isHermitian_pauliY _)
  periodic k i := by simp only [sin_add_two_pi_coord]
@[simp] theorem h8DSM_apply (k : Fin 3 → ℝ) :
    h8DSM k = (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliX +
      (Real.sin (k 1) : ℂ) • kron4 pauliZ pauliZ +
      (Real.sin (k 2) : ℂ) • kron4 pauliZ pauliY := (rfl)
/-- `C₂ = i σ^z s^y` rotation unitary (`sec:nononsiteU(1)`). -/
def c2Rot4 : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨I • kron4 pauliZ pauliY, i_smul_mem_unitary
    (kron4_isHermitian isHermitian_pauliZ isHermitian_pauliY)
    (by rw [sq, smul_mul_smul_comm, kron4_mul, pauliZ_sq, pauliY_sq, kron4_one, I_mul_I,
      neg_one_smul])⟩
theorem c2Rot4_coe : (c2Rot4 : Matrix (Fin 4) (Fin 4) ℂ) = I • kron4 pauliZ pauliY := (rfl)
private theorem h8DSM_eq_k4 (q : Fin 3 → ℝ) : h8DSM q = (Real.sin (q 0) : ℂ) • k4 3 1 +
    (Real.sin (q 1) : ℂ) • k4 3 3 + (Real.sin (q 2) : ℂ) • k4 3 2 := rfl
theorem h8DSM_sq (k : Fin 3 → ℝ) :
    h8DSM k ^ 2 = ((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [h8DSM_eq_k4, k4_sum3_sq 3 1 3 3 3 2 (by decide)]
theorem h8DSM_node_iff (k : Fin 3 → ℝ) : ¬ h8DSM.HasGapAt k 0 ↔ IsTRIM 3 k := by
  rw [h8DSM.not_hasGapAt_zero_iff_sq (h8DSM_sq k), sin_sq_sum_eq_zero_iff_isTRIM]
theorem h8DSM_hasTimeReversalSymm : HasTimeReversalSymm h8DSM utTR4 := ⟨utTR4_sq, fun k => by
  rw [h8DSM_eq_k4 k, h8DSM_eq_k4 (-k), map_star_add, map_star_add, map_star_real_smul,
    map_star_real_smul, map_star_real_smul]
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, k4_tr]
  simp [Real.sin_neg, neg_smul]⟩
theorem h8DSM_c2_symm (k : Fin 3 → ℝ) :
    (c2Rot4 : Matrix (Fin 4) (Fin 4) ℂ) * h8DSM k * star (c2Rot4 : Matrix (Fin 4) (Fin 4) ℂ) =
      h8DSM ![-k 0, -k 1, k 2] := by
  have hc2s : star (c2Rot4 : Matrix (Fin 4) (Fin 4) ℂ) = (-I) • k4 3 2 := by
    rw [show (c2Rot4 : Matrix (Fin 4) (Fin 4) ℂ) = I • k4 3 2 from rfl, star_smul,
      Complex.star_def, Complex.conj_I, Matrix.star_eq_conjTranspose, (k4_isHermitian 3 2).eq]
  rw [h8DSM_eq_k4 k, h8DSM_eq_k4 ![-k 0, -k 1, k 2], hc2s,
    show (c2Rot4 : Matrix (Fin 4) (Fin 4) ℂ) = I • k4 3 2 from rfl, i_conj]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, k4_conj, p4CommSign_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_neg]; norm_num

/-! ## 2. Eight-Band BdG Embedding `H_8DSM^BdG` -/

/-- `8`-band BdG particle-hole operator `μ^x ⊗ 1 ⊗ 1`. -/
def nambuPHOp8 : Matrix (Fin 8) (Fin 8) ℂ := kron8 pauliX pauliI pauliI
theorem nambuPHOp8_def : nambuPHOp8 = kron8 pauliX pauliI pauliI := (rfl)
/-- `8`-band BdG `C₂` rotation unitary `i (1 ⊗ σ^z ⊗ s^y)`. -/
def c2BdG : Matrix.unitaryGroup (Fin 8) ℂ :=
  ⟨I • kron8 pauliI pauliZ pauliY, i_smul_mem_unitary
    (kron8_isHermitian isHermitian_pauliI isHermitian_pauliZ isHermitian_pauliY)
    (by rw [sq, smul_mul_smul_comm, kron8_mul, pauliI_sq, pauliZ_sq, pauliY_sq, kron8_one,
      I_mul_I, neg_one_smul])⟩
theorem c2BdG_coe : (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) = I • kron8 pauliI pauliZ pauliY := (rfl)
private theorem c2BdG_eq : (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) = I • k8 0 3 2 := rfl
private theorem c2BdG_star : star (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) = (-I) • k8 0 3 2 := by
  rw [c2BdG_eq, star_smul, Complex.star_def, Complex.conj_I, Matrix.star_eq_conjTranspose,
    (k8_isHermitian 0 3 2).eq]
/-- `8`-band BdG kinetic Bloch Hamiltonian `H_8DSM^BdG(k)`. -/
noncomputable def h8DSMBdG : BlochHamiltonian 3 8 where
  toFun k := ((1 / 2 : ℝ) : ℂ) • ((Real.sin (k 0) : ℂ) • kron8 pauliI pauliZ pauliX +
    (Real.sin (k 1) : ℂ) • kron8 pauliI pauliZ pauliZ +
    (Real.sin (k 2) : ℂ) • kron8 pauliZ pauliZ pauliY)
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  isHermitian k := isHermitian_real_smul (((kron8_isHermitian_real_smul
      isHermitian_pauliI isHermitian_pauliZ isHermitian_pauliX _).add
    (kron8_isHermitian_real_smul isHermitian_pauliI isHermitian_pauliZ isHermitian_pauliZ _)).add
    (kron8_isHermitian_real_smul isHermitian_pauliZ isHermitian_pauliZ isHermitian_pauliY _)) _
  periodic k i := by simp only [sin_add_two_pi_coord]
@[simp] theorem h8DSMBdG_apply (k : Fin 3 → ℝ) :
    h8DSMBdG k = ((1 / 2 : ℝ) : ℂ) • ((Real.sin (k 0) : ℂ) • kron8 pauliI pauliZ pauliX +
      (Real.sin (k 1) : ℂ) • kron8 pauliI pauliZ pauliZ +
      (Real.sin (k 2) : ℂ) • kron8 pauliZ pauliZ pauliY) := (rfl)
private theorem h8DSMBdG_eq_k8 (k : Fin 3 → ℝ) :
    h8DSMBdG k = ((Real.sin (k 0) / 2 : ℝ) : ℂ) • k8 0 3 1 +
      ((Real.sin (k 1) / 2 : ℝ) : ℂ) • k8 0 3 3 +
      ((Real.sin (k 2) / 2 : ℝ) : ℂ) • k8 3 3 2 := by
  change ((1 / 2 : ℝ) : ℂ) • ((Real.sin (k 0) : ℂ) • k8 0 3 1 + (Real.sin (k 1) : ℂ) • k8 0 3 3 +
    (Real.sin (k 2) : ℂ) • k8 3 3 2) = _; ext a b; simp [Complex.ofReal_div]; ring
private theorem h8DSMBdG_comm_k8 {a b c : Fin 4}
    (h1 : p4CommSign a 0 * p4CommSign b 3 * p4CommSign c 1 = 1)
    (h2 : p4CommSign a 0 * p4CommSign b 3 * p4CommSign c 3 = 1)
    (h3 : p4CommSign a 3 * p4CommSign b 3 * p4CommSign c 2 = 1) (k : Fin 3 → ℝ) :
    k8 a b c * h8DSMBdG k = h8DSMBdG k * k8 a b c := by
  rw [h8DSMBdG_eq_k8 k]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [k8_comm h1, k8_comm h2, k8_comm h3]
private theorem bdgModel_ph {a b c : Fin 4}
    (ha : p4TauPHSign a * p4StarSign b * p4StarSign c = -1) (m : (Fin 3 → ℝ) → ℝ)
    (hm : ∀ k, m (-k) = m k) (k : Fin 3 → ℝ) :
    nambuPHOp8 * (h8DSMBdG k + (m k : ℂ) • k8 a b c)ᵀ * nambuPHOp8 =
      -(h8DSMBdG (-k) + (m (-k) : ℂ) • k8 a b c) := by
  rw [h8DSMBdG_eq_k8 k, h8DSMBdG_eq_k8 (-k), show nambuPHOp8 = k8 1 0 0 from rfl]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add, mul_smul_comm,
    smul_mul_assoc, k8_ph]; rw [ha, hm k]
  ext i j; simp [Real.sin_neg]; ring
private theorem bdgModel_tr {a b c : Fin 4} (ht : p4StarSign a * p4StarSign b * p4TRSign c = 1)
    (m : (Fin 3 → ℝ) → ℝ) (hm : ∀ k, m (-k) = m k) (k : Fin 3 → ℝ) :
    (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) * (h8DSMBdG k + (m k : ℂ) • k8 a b c).map star *
      star (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) = h8DSMBdG (-k) + (m (-k) : ℂ) • k8 a b c := by
  rw [h8DSMBdG_eq_k8 k, h8DSMBdG_eq_k8 (-k), map_star_add, map_star_add, map_star_add,
    map_star_real_smul, map_star_real_smul, map_star_real_smul, map_star_real_smul]
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, k8_tr, ht, hm k]
  simp [Real.sin_neg, neg_div, neg_smul]
private theorem bdgModel_sq {a b c : Fin 4}
    (h1 : p4CommSign 0 a * p4CommSign 3 b * p4CommSign 1 c = -1)
    (h2 : p4CommSign 0 a * p4CommSign 3 b * p4CommSign 3 c = -1)
    (h3 : p4CommSign 3 a * p4CommSign 3 b * p4CommSign 2 c = -1) (m : ℝ) (k : Fin 3 → ℝ) :
    (h8DSMBdG k + (m : ℂ) • k8 a b c) ^ 2 =
      ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2) / 4 +
        m ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  rw [h8DSMBdG_eq_k8 k, k8_sum4_sq 0 3 1 0 3 3 3 3 2 a b c (by decide) (by decide) h1
    (by decide) h2 h3]; congr 1; push_cast; ring
theorem h8DSMBdG_ph_cond (k : Fin 3 → ℝ) :
    nambuPHOp8 * (h8DSMBdG k)ᵀ * nambuPHOp8 = -h8DSMBdG (-k) := by
  simpa using bdgModel_ph (a := 2) (b := 0) (c := 2) (by decide) (fun _ => 0) (fun _ => rfl) k
theorem h8DSMBdG_hasTimeReversalSymm : HasTimeReversalSymm h8DSMBdG utTR8 :=
  ⟨utTR8_sq, fun k => by
    simpa using bdgModel_tr (a := 2) (b := 0) (c := 2) (by decide) (fun _ => 0) (fun _ => rfl) k⟩
theorem h8DSMBdG_c2_symm (k : Fin 3 → ℝ) :
    (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) * h8DSMBdG k * star (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) =
      h8DSMBdG ![-k 0, -k 1, k 2] := by
  rw [h8DSMBdG_eq_k8 k, h8DSMBdG_eq_k8 ![-k 0, -k 1, k 2], c2BdG_star, c2BdG_eq, i_conj]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, k8_conj, p4CommSign_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_neg]
  norm_num; simp [neg_div, neg_smul]
theorem h8DSMBdG_sq (k : Fin 3 → ℝ) :
    h8DSMBdG k ^ 2 = ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
      Real.sin (k 2) ^ 2) / 4 : ℝ) : ℂ)) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  simpa using bdgModel_sq (a := 2) (b := 0) (c := 2) (by decide) (by decide) (by decide) 0 k

/-! ## 3. Single-Node BdG Bump Models and `H_1DSM^BdG` (`eq:almostlocalD`) -/

/-- Generic non-Γ TRIM mass perturbation of `h8DSMBdG` by `nonGammaTrimBump k • M`. -/
noncomputable def bdgBumpModel (M : Matrix (Fin 8) (Fin 8) ℂ) (hM : M.IsHermitian) :
    BlochHamiltonian 3 8 where
  toFun k := h8DSMBdG k + (nonGammaTrimBump k : ℂ) • M
  continuous_toFun := h8DSMBdG.continuous.add
    ((Complex.continuous_ofReal.comp nonGammaTrimBump_continuous).smul continuous_const)
  isHermitian k := (h8DSMBdG.isHermitian k).add (isHermitian_real_smul hM _)
  periodic k i := by simp [h8DSMBdG.periodic_single, nonGammaTrimBump_periodic]
@[simp] theorem bdgBumpModel_apply (M : Matrix (Fin 8) (Fin 8) ℂ) (hM : M.IsHermitian)
    (k : Fin 3 → ℝ) : bdgBumpModel M hM k = h8DSMBdG k + (nonGammaTrimBump k : ℂ) • M := (rfl)
private theorem bdgBump_node_iff {H : BlochHamiltonian 3 8}
    (hsq : ∀ k, H k ^ 2 = ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
      Real.sin (k 2) ^ 2) / 4 + nonGammaTrimBump k ^ 2 : ℝ) : ℂ)) •
      (1 : Matrix (Fin 8) (Fin 8) ℂ)) (k : Fin 3 → ℝ) :
    ¬ H.HasGapAt k 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) := by
  rw [H.not_hasGapAt_zero_iff_sq (hsq k)]; refine ⟨fun hsum => ?_, fun hk => ?_⟩
  · have hs : Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (nonGammaTrimBump k)]
    have hb : nonGammaTrimBump k = 0 := sq_eq_zero_iff.mp (by nlinarith)
    by_contra hnot; have h1 := nonGammaTrimBump_eq_one_of_nonGamma_isTRIM
      ((sin_sq_sum_eq_zero_iff_isTRIM k).mp hs) hnot; rw [hb] at h1; norm_num at h1
  · have htr : IsTRIM 3 k := fun i => let ⟨m, hm⟩ := hk i; ⟨2 * m, by rw [hm]; push_cast; ring⟩
    rw [(sin_sq_sum_eq_zero_iff_isTRIM k).mpr htr,
      nonGammaTrimBump_eq_zero_of_two_pi_lattice hk]; norm_num
private theorem bdgBump_gapped_other_trims {H : BlochHamiltonian 3 8}
    (hsq : ∀ k, H k ^ 2 = ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
      Real.sin (k 2) ^ 2) / 4 + nonGammaTrimBump k ^ 2 : ℝ) : ℂ)) •
      (1 : Matrix (Fin 8) (Fin 8) ℂ)) {k : Fin 3 → ℝ} (hk : IsTRIM 3 k)
    (hnot : ¬ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi)) : H.HasGapAt k 0 := by
  refine H.hasGapAt_zero_of_sq_ne ?_ (hsq k); rw [(sin_sq_sum_eq_zero_iff_isTRIM k).mpr hk,
    nonGammaTrimBump_eq_one_of_nonGamma_isTRIM hk hnot]; norm_num
private theorem two_pi_lattice_unique_Icc {k : Fin 3 → ℝ}
    (hk : ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) :
    (∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi)) ↔ k = 0 :=
  ⟨fun h => funext fun i => let ⟨m, hm⟩ := h i; eq_zero_of_cos_eq_one_of_mem_Icc (hk i) (by
    rw [hm, show (m : ℝ) * (2 * Real.pi) = 0 + m * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]), fun h i => ⟨0, by simp [h]⟩⟩

/-- Almost-local `8`-band BdG Hamiltonian `H_1DSM^BdG` (`eq:almostlocalD`). -/
noncomputable def h1DSMBdG : BlochHamiltonian 3 8 :=
  bdgBumpModel (kron8 pauliY pauliI pauliY)
    (kron8_isHermitian isHermitian_pauliY isHermitian_pauliI isHermitian_pauliY)
theorem h1DSMBdG_def : h1DSMBdG = bdgBumpModel (kron8 pauliY pauliI pauliY)
    (kron8_isHermitian isHermitian_pauliY isHermitian_pauliI isHermitian_pauliY) := (rfl)
private theorem h1DSMBdG_eq (k : Fin 3 → ℝ) :
    h1DSMBdG k = h8DSMBdG k + (nonGammaTrimBump k : ℂ) • k8 2 0 2 := rfl
theorem h1DSMBdG_ph_cond (k : Fin 3 → ℝ) :
    nambuPHOp8 * (h1DSMBdG k)ᵀ * nambuPHOp8 = -h1DSMBdG (-k) :=
  bdgModel_ph (a := 2) (b := 0) (c := 2) (by decide) nonGammaTrimBump nonGammaTrimBump_neg k
theorem h1DSMBdG_hasTimeReversalSymm : HasTimeReversalSymm h1DSMBdG utTR8 :=
  ⟨utTR8_sq, fun k => bdgModel_tr (a := 2) (b := 0) (c := 2) (by decide)
    nonGammaTrimBump nonGammaTrimBump_neg k⟩
theorem h1DSMBdG_c2_symm (k : Fin 3 → ℝ) :
    (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) * h1DSMBdG k * star (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) =
      h1DSMBdG ![-k 0, -k 1, k 2] := by
  rw [h1DSMBdG_eq, h1DSMBdG_eq, mul_add, add_mul, h8DSMBdG_c2_symm k, nonGammaTrimBump_rotXY]
  congr 1; rw [c2BdG_star, c2BdG_eq, i_conj, mul_smul_comm, smul_mul_assoc, k8_conj]
  simp [p4CommSign_def]
theorem h1DSMBdG_sq (k : Fin 3 → ℝ) :
    h1DSMBdG k ^ 2 = ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2) / 4 +
      nonGammaTrimBump k ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 8) (Fin 8) ℂ) :=
  bdgModel_sq (a := 2) (b := 0) (c := 2) (by decide) (by decide) (by decide) _ k
theorem h1DSMBdG_node_iff (k : Fin 3 → ℝ) :
    ¬ h1DSMBdG.HasGapAt k 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) :=
  bdgBump_node_iff h1DSMBdG_sq k
theorem h1DSMBdG_gapped_other_trims {k : Fin 3 → ℝ} (hk : IsTRIM 3 k)
    (hnot : ¬ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi)) : h1DSMBdG.HasGapAt k 0 :=
  bdgBump_gapped_other_trims h1DSMBdG_sq hk hnot
theorem h1DSMBdG_unique_node_Icc {k : Fin 3 → ℝ}
    (hk : ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) : ¬ h1DSMBdG.HasGapAt k 0 ↔ k = 0 :=
  (h1DSMBdG_node_iff k).trans (two_pi_lattice_unique_Icc hk)

/-! ## 4. Example 1: Non-Compact `S₁` and `C₂` Mass-Sign Flip (`example:1`) -/

/-- Almost-local non-compact symmetry generator `S₁(k) = B(k, π/2) μ^z` (`eqnbumpchiral`). -/
noncomputable def symS1 (k : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (bumpFn (Real.pi / 2) k : ℂ) • kron8 pauliZ pauliI pauliI
@[simp] theorem symS1_apply (k : Fin 3 → ℝ) :
    symS1 k = (bumpFn (Real.pi / 2) k : ℂ) • kron8 pauliZ pauliI pauliI := (rfl)
theorem symS1_comm_h1DSMBdG (k : Fin 3 → ℝ) : symS1 k * h1DSMBdG k = h1DSMBdG k * symS1 k := by
  by_cases hk : ∑ i : Fin 3, k i ^ 2 < (Real.pi / 2) ^ 2
  · rw [show symS1 k = (bumpFn (Real.pi / 2) k : ℂ) • k8 3 0 0 from rfl, h1DSMBdG_eq,
      nonGammaTrimBump_eq_zero_of_ball hk, Complex.ofReal_zero, zero_smul, add_zero,
      smul_mul_assoc, mul_smul_comm, h8DSMBdG_comm_k8 (by decide) (by decide) (by decide) k]
  · simp [symS1, bumpFn_zero_of_norm_ge k (Or.inr (not_lt.mp hk))]
theorem symS1_nonquantized : ∃ k : Fin 3 → ℝ, symS1 k ≠ 0 ∧ symS1 k ^ 2 ≠ 1 := by
  let k₁ : Fin 3 → ℝ := ![Real.pi / 4, 0, 0]
  have hb0 : 0 < bumpFn (Real.pi / 2) k₁ := bumpFn_pos_of_norm_lt (by positivity)
    (by simp [k₁, Fin.sum_univ_three]; nlinarith [Real.pi_pos])
  have hb1 : bumpFn (Real.pi / 2) k₁ < 1 := bumpFn_lt_one_of_ne_zero (by positivity)
    fun h => by have := congrFun h 0; simp [k₁, Real.pi_ne_zero] at this
  refine ⟨k₁, smul_k8_300_ne_zero hb0.ne', fun h => ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  rw [sq, symS1_apply, smul_mul_smul_comm, show kron8 pauliZ pauliI pauliI = k8 3 0 0 from rfl,
    k8_sq] at h0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  nlinarith [sq_nonneg (bumpFn (Real.pi / 2) k₁),
    show bumpFn (Real.pi / 2) k₁ * bumpFn (Real.pi / 2) k₁ = 1 from by exact_mod_cast h0]
theorem symS1_not_onSite : ∃ k₁ k₂ : Fin 3 → ℝ, symS1 k₁ ≠ symS1 k₂ := by
  refine ⟨0, ![Real.pi / 2, 0, 0], fun h => smul_k8_300_ne_zero one_ne_zero ?_⟩
  have hz : bumpFn (Real.pi / 2) ![Real.pi / 2, 0, 0] = 0 :=
    bumpFn_zero_of_norm_ge _ (Or.inr (by simp [Fin.sum_univ_three]))
  rw [symS1_apply, symS1_apply, bumpFn_at_zero (by positivity), hz] at h
  simpa only [Complex.ofReal_zero, zero_smul] using h

/-- `C₂`-breaking mass `M μ^z σ^x` flips sign under `C₂` and preserves `S₁`, `Θ` (`example:1`). -/
theorem h1DSMBdG_rotMass_c2_flips (M : ℝ) :
    ((c2BdG : Matrix (Fin 8) (Fin 8) ℂ) * ((M : ℂ) • kron8 pauliZ pauliX pauliI) *
        star (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) = (-M : ℂ) • kron8 pauliZ pauliX pauliI) ∧
    (∀ k : Fin 3 → ℝ, symS1 k * ((M : ℂ) • kron8 pauliZ pauliX pauliI) =
      ((M : ℂ) • kron8 pauliZ pauliX pauliI) * symS1 k) ∧
    ((utTR8 : Matrix (Fin 8) (Fin 8) ℂ) * ((M : ℂ) • kron8 pauliZ pauliX pauliI).map star *
        star (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) = (M : ℂ) • kron8 pauliZ pauliX pauliI) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [c2BdG_star, c2BdG_eq, i_conj, mul_smul_comm, smul_mul_assoc,
      show kron8 pauliZ pauliX pauliI = k8 3 1 0 from rfl, k8_conj]; simp [p4CommSign_def]
  · simp only [symS1_apply, smul_mul_smul_comm, mul_comm (bumpFn (Real.pi / 2) k : ℂ)]
    congr 1; exact k8_comm (a := 3) (b := 0) (c := 0) (a' := 3) (b' := 1) (c' := 0) (by decide)
  · rw [show kron8 pauliZ pauliX pauliI = k8 3 1 0 from rfl, k8_tr_smul]
    simp

/-! ## 5. Example 2: Quantized Non-Normal-Preserving `S₂` (`example:2`) -/

/-- Almost-local quantized symmetry generator `S₂(k)` (`eqnbumpchiral2`). -/
noncomputable def symS2 (ε : ℝ) (k : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  let g := transitionFn (Real.pi / 2 - ε) ε k
  (Real.sqrt (1 - g ^ 2) : ℂ) • kron8 pauliZ pauliI pauliI + (g : ℂ) • kron8 pauliY pauliX pauliY
@[simp] theorem symS2_apply (ε : ℝ) (k : Fin 3 → ℝ) : symS2 ε k =
    (Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) : ℂ) • kron8 pauliZ pauliI pauliI +
      (transitionFn (Real.pi / 2 - ε) ε k : ℂ) • kron8 pauliY pauliX pauliY := (rfl)
private theorem transition_sqrt_sq (ε : ℝ) (k : Fin 3 → ℝ) :
    Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) ^ 2 =
      1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2 := Real.sq_sqrt <| by
  have := transitionFn_nonneg (Real.pi / 2 - ε) ε k
  have := transitionFn_le_one (Real.pi / 2 - ε) ε k; nlinarith
private theorem sqrt_one_sub_sq_add_sq (ε : ℝ) (k : Fin 3 → ℝ) :
    ((Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) ^ 2 +
      transitionFn (Real.pi / 2 - ε) ε k ^ 2 : ℝ) : ℂ) = 1 := by
  rw [transition_sqrt_sq ε k, sub_add_cancel, Complex.ofReal_one]
theorem symS2_sq (ε : ℝ) (k : Fin 3 → ℝ) : symS2 ε k ^ 2 = 1 := by
  let g := transitionFn (Real.pi / 2 - ε) ε k
  rw [show symS2 ε k = (Real.sqrt (1 - g ^ 2) : ℂ) • k8 3 0 0 + (g : ℂ) • k8 2 1 2 from rfl,
    sum2_sq_of_clifford _ _ (k8_sq 3 0 0) (k8_sq 2 1 2) (k8_anticomm (by decide)),
    sqrt_one_sub_sq_add_sq, one_smul]
theorem symS2_comm_h1DSMBdG {ε : ℝ} (hε : 0 < ε) (k : Fin 3 → ℝ) :
    symS2 ε k * h1DSMBdG k = h1DSMBdG k * symS2 ε k := by
  let g := transitionFn (Real.pi / 2 - ε) ε k
  have hk212 : (g : ℂ) • k8 2 1 2 * h1DSMBdG k = h1DSMBdG k * ((g : ℂ) • k8 2 1 2) := by
    rw [smul_mul_assoc, mul_smul_comm, h1DSMBdG_eq, mul_add, add_mul,
      h8DSMBdG_comm_k8 (by decide) (by decide) (by decide), mul_smul_comm, smul_mul_assoc,
      k8_comm (a := 2) (b := 1) (c := 2) (a' := 2) (b' := 0) (c' := 2) (by decide)]
  have hk300 : (Real.sqrt (1 - g ^ 2) : ℂ) • k8 3 0 0 * h1DSMBdG k =
      h1DSMBdG k * ((Real.sqrt (1 - g ^ 2) : ℂ) • k8 3 0 0) := by
    by_cases hk : ∑ i : Fin 3, k i ^ 2 < (Real.pi / 2) ^ 2
    · rw [h1DSMBdG_eq, nonGammaTrimBump_eq_zero_of_ball hk, Complex.ofReal_zero, zero_smul,
        add_zero, smul_mul_assoc, mul_smul_comm,
        h8DSMBdG_comm_k8 (by decide) (by decide) (by decide)]
    · simp [show g = 1 from transitionFn_eq_one_of_ge hε
        (by linarith [Real.le_sqrt_of_sq_le (not_lt.mp hk)])]
  rw [show symS2 ε k = (Real.sqrt (1 - g ^ 2) : ℂ) • k8 3 0 0 + (g : ℂ) • k8 2 1 2 from rfl,
    add_mul, mul_add, hk300, hk212]
theorem symS2_add_c2_conj (ε : ℝ) (k : Fin 3 → ℝ) :
    symS2 ε k + (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) * symS2 ε k *
      star (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) =
      ((2 * Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) : ℝ) : ℂ) •
        kron8 pauliZ pauliI pauliI := by
  let g := transitionFn (Real.pi / 2 - ε) ε k
  rw [show symS2 ε k = (Real.sqrt (1 - g ^ 2) : ℂ) • k8 3 0 0 + (g : ℂ) • k8 2 1 2 from rfl,
    c2BdG_star, c2BdG_eq, i_conj]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, k8_conj]
  norm_num [p4CommSign_def]; rw [show kron8 pauliZ pauliI pauliI = k8 3 0 0 from rfl]; module
private theorem interior_k0_transition_bounds {ε : ℝ} (hε : 0 < ε) (hε2 : ε < Real.pi / 2) :
    let k₀ : Fin 3 → ℝ := ![Real.pi / 2 - ε / 2, 0, 0]
    let g := transitionFn (Real.pi / 2 - ε) ε k₀
    0 < g ∧ g < 1 ∧ 0 < Real.sqrt (1 - g ^ 2) ∧ Real.sqrt (1 - g ^ 2) < 1 := by
  intro k₀ g
  have hr : Real.sqrt (∑ i : Fin 3, k₀ i ^ 2) = Real.pi / 2 - ε / 2 := by
    simp [k₀, Fin.sum_univ_three, Real.sqrt_sq (by linarith : 0 ≤ Real.pi / 2 - ε / 2)]
  have hg0 : 0 < g := transitionFn_pos_of_gt hε (by rw [hr]; linarith)
  have hg1 : g < 1 := transitionFn_lt_one_of_lt (by rw [hr]; linarith)
  exact ⟨hg0, hg1, Real.sqrt_pos.mpr (by nlinarith),
    (Real.sqrt_lt' one_pos).mpr (by nlinarith [sq_pos_of_pos hg0])⟩
theorem symS2_add_c2_nonquantized {ε : ℝ} (hε : 0 < ε) (hε2 : ε < Real.pi / 2) :
    ∃ k : Fin 3 → ℝ,
      let M := symS2 ε k + (c2BdG : Matrix (Fin 8) (Fin 8) ℂ) * symS2 ε k *
        star (c2BdG : Matrix (Fin 8) (Fin 8) ℂ)
      M ≠ 0 ∧ M ^ 2 ≠ (4 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  let k₀ : Fin 3 → ℝ := ![Real.pi / 2 - ε / 2, 0, 0]
  obtain ⟨_, _, hc0, hc1⟩ := interior_k0_transition_bounds hε hε2
  let c := Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k₀ ^ 2)
  refine ⟨k₀, ?_, fun h4 => ?_⟩
  · rw [symS2_add_c2_conj]; exact smul_k8_300_ne_zero (by linarith)
  · have h0 := congrFun (congrFun h4 0) 0
    rw [symS2_add_c2_conj, sq, smul_mul_smul_comm,
      show kron8 pauliZ pauliI pauliI = k8 3 0 0 from rfl, k8_sq] at h0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
    nlinarith [show (2 * c) * (2 * c) = 4 from by exact_mod_cast h0]

/-! ## 6. Example 3: Modified Rotation `C̃₂(k)` and Non-Normal `U(1)_V` (`example:3`) -/

/-- Modified rotation matrix `C̃₂(k)` (`example:3`). -/
noncomputable def tildeC2Mat (ε : ℝ) (k : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  let g := transitionFn (Real.pi / 2 - ε) ε k
  I • ((Real.sqrt (1 - g ^ 2) : ℂ) • kron8 pauliI pauliZ pauliY +
    (g : ℂ) • kron8 pauliX pauliY pauliI)
@[simp] theorem tildeC2Mat_apply (ε : ℝ) (k : Fin 3 → ℝ) : tildeC2Mat ε k =
    I • ((Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) : ℂ) •
      kron8 pauliI pauliZ pauliY +
      (transitionFn (Real.pi / 2 - ε) ε k : ℂ) • kron8 pauliX pauliY pauliI) := (rfl)
private theorem tildeC2Gen_isHermitian (ε : ℝ) (k : Fin 3 → ℝ) :
    ((Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) : ℂ) • k8 0 3 2 +
      (transitionFn (Real.pi / 2 - ε) ε k : ℂ) • k8 1 2 0).IsHermitian :=
  (isHermitian_real_smul (k8_isHermitian 0 3 2) _).add
    (isHermitian_real_smul (k8_isHermitian 1 2 0) _)
theorem tildeC2Mat_sq (ε : ℝ) (k : Fin 3 → ℝ) : tildeC2Mat ε k ^ 2 = -1 := by
  let g := transitionFn (Real.pi / 2 - ε) ε k
  let A := (Real.sqrt (1 - g ^ 2) : ℂ) • k8 0 3 2 + (g : ℂ) • k8 1 2 0
  have hA : A ^ 2 = 1 := by rw [sum2_sq_of_clifford _ _ (k8_sq 0 3 2) (k8_sq 1 2 0)
    (k8_anticomm (by decide)), sqrt_one_sub_sq_add_sq, one_smul]
  rw [show tildeC2Mat ε k = I • A from rfl, sq, smul_mul_smul_comm, ← sq A, hA, I_mul_I,
    neg_one_smul]
/-- Unitary `C̃₂(k)` rotation operator (`example:3`). -/
noncomputable def tildeC2 (ε : ℝ) (k : Fin 3 → ℝ) : Matrix.unitaryGroup (Fin 8) ℂ :=
  ⟨tildeC2Mat ε k, i_smul_mem_unitary (tildeC2Gen_isHermitian ε k) (tildeC2Mat_sq ε k)⟩
theorem tildeC2_coe (ε : ℝ) (k : Fin 3 → ℝ) :
    (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) = tildeC2Mat ε k := (rfl)
theorem tildeC2_sq (ε : ℝ) (k : Fin 3 → ℝ) :
    (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) ^ 2 = -1 := tildeC2Mat_sq ε k
private theorem tildeC2_eq (ε : ℝ) (k : Fin 3 → ℝ) : (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) =
    I • ((Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) : ℂ) • k8 0 3 2 +
      (transitionFn (Real.pi / 2 - ε) ε k : ℂ) • k8 1 2 0) := rfl
private theorem tildeC2_star (ε : ℝ) (k : Fin 3 → ℝ) :
    star (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) =
      (-I) • ((Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) : ℂ) • k8 0 3 2 +
        (transitionFn (Real.pi / 2 - ε) ε k : ℂ) • k8 1 2 0) := by
  rw [tildeC2_eq, star_smul, Complex.star_def, Complex.conj_I, Matrix.star_eq_conjTranspose,
    (tildeC2Gen_isHermitian ε k).eq]

/-- Modified almost-local `8`-band BdG Hamiltonian with `C̃₂` (`eq:almostlocalDother`). -/
noncomputable def h1DSMBdGOther : BlochHamiltonian 3 8 :=
  bdgBumpModel (kron8 pauliZ pauliX pauliI)
    (kron8_isHermitian isHermitian_pauliZ isHermitian_pauliX isHermitian_pauliI)
theorem h1DSMBdGOther_def : h1DSMBdGOther = bdgBumpModel (kron8 pauliZ pauliX pauliI)
    (kron8_isHermitian isHermitian_pauliZ isHermitian_pauliX isHermitian_pauliI) := (rfl)
private theorem h1DSMBdGOther_eq (k : Fin 3 → ℝ) :
    h1DSMBdGOther k = h8DSMBdG k + (nonGammaTrimBump k : ℂ) • k8 3 1 0 := rfl
theorem h1DSMBdGOther_ph_cond (k : Fin 3 → ℝ) :
    nambuPHOp8 * (h1DSMBdGOther k)ᵀ * nambuPHOp8 = -h1DSMBdGOther (-k) :=
  bdgModel_ph (a := 3) (b := 1) (c := 0) (by decide) nonGammaTrimBump nonGammaTrimBump_neg k
theorem h1DSMBdGOther_hasTimeReversalSymm : HasTimeReversalSymm h1DSMBdGOther utTR8 :=
  ⟨utTR8_sq, fun k => bdgModel_tr (a := 3) (b := 1) (c := 0) (by decide)
    nonGammaTrimBump nonGammaTrimBump_neg k⟩
theorem h1DSMBdGOther_sq (k : Fin 3 → ℝ) :
    h1DSMBdGOther k ^ 2 = ((((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2) / 4 +
      nonGammaTrimBump k ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 8) (Fin 8) ℂ) :=
  bdgModel_sq (a := 3) (b := 1) (c := 0) (by decide) (by decide) (by decide) _ k
theorem h1DSMBdGOther_node_iff (k : Fin 3 → ℝ) :
    ¬ h1DSMBdGOther.HasGapAt k 0 ↔ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi) :=
  bdgBump_node_iff h1DSMBdGOther_sq k
theorem h1DSMBdGOther_gapped_other_trims {k : Fin 3 → ℝ} (hk : IsTRIM 3 k)
    (hnot : ¬ ∀ i : Fin 3, ∃ m : ℤ, k i = m * (2 * Real.pi)) : h1DSMBdGOther.HasGapAt k 0 :=
  bdgBump_gapped_other_trims h1DSMBdGOther_sq hk hnot
theorem h1DSMBdGOther_unique_node_Icc {k : Fin 3 → ℝ}
    (hk : ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) : ¬ h1DSMBdGOther.HasGapAt k 0 ↔ k = 0 :=
  (h1DSMBdGOther_node_iff k).trans (two_pi_lattice_unique_Icc hk)
theorem h1DSMBdGOther_tildeC2_symm {ε : ℝ} (hε : 0 < ε) (k : Fin 3 → ℝ) :
    (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) * h1DSMBdGOther k *
      star (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) = h1DSMBdGOther ![-k 0, -k 1, k 2] := by
  set g := transitionFn (Real.pi / 2 - ε) ε k; set c := Real.sqrt (1 - g ^ 2)
  set A := (c : ℂ) • k8 0 3 2 + (g : ℂ) • k8 1 2 0
  have hcs : c ^ 2 + g ^ 2 = 1 := by have := transition_sqrt_sq ε k; linarith
  have hc (a b d : Fin 4) (s : ℂ)
      (h1 : ((p4CommSign 0 a * p4CommSign 3 b * p4CommSign 2 d : ℤ) : ℂ) = s)
      (h2 : ((p4CommSign 1 a * p4CommSign 2 b * p4CommSign 0 d : ℤ) : ℂ) = s) :
      A * k8 a b d * A = s • k8 a b d := by
    rw [conj_anticomm_pair _ _ _ c g (k8_anticomm (by decide)) (k8_sq 0 3 2) (k8_sq 1 2 0)
      (by rw [k8_conj, h1]) (by rw [k8_conj, h2]), hcs, Complex.ofReal_one, one_mul]
  have h8kin : A * h8DSMBdG k * A = h8DSMBdG ![-k 0, -k 1, k 2] := by
    rw [h8DSMBdG_eq_k8 k, h8DSMBdG_eq_k8 ![-k 0, -k 1, k 2]]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      hc 0 3 1 (-1) (by norm_num [p4CommSign_def]) (by norm_num [p4CommSign_def]),
      hc 0 3 3 (-1) (by norm_num [p4CommSign_def]) (by norm_num [p4CommSign_def]),
      hc 3 3 2 1 (by norm_num [p4CommSign_def]) (by norm_num [p4CommSign_def])]
    simp [Real.sin_neg, neg_div, neg_smul]
  rw [tildeC2_star, tildeC2_eq, i_conj, h1DSMBdGOther_eq, h1DSMBdGOther_eq]
  change A * (h8DSMBdG k + (nonGammaTrimBump k : ℂ) • k8 3 1 0) * A = _
  by_cases hk : ∑ i : Fin 3, k i ^ 2 < (Real.pi / 2) ^ 2
  · have hb1 := nonGammaTrimBump_eq_zero_of_ball hk
    rw [hb1, (nonGammaTrimBump_rotXY k).trans hb1]; simp only [Complex.ofReal_zero, zero_smul,
      add_zero, h8kin]
  · have hg1 : g = 1 := transitionFn_eq_one_of_ge hε
      (by linarith [Real.le_sqrt_of_sq_le (not_lt.mp hk)])
    have hA1 : A = k8 1 2 0 := by simp [A, (by simp [c, hg1] : c = 0), hg1]
    rw [mul_add A, add_mul (A * h8DSMBdG k), h8kin, nonGammaTrimBump_rotXY,
      mul_smul_comm, smul_mul_assoc, hA1, k8_conj]; simp [p4CommSign_def]

/-- `U(1)_V` gauge rotation `e^{i θ μ^z}` on the `8`-band BdG Hilbert space. -/
noncomputable def u1VBdG (θ : ℝ) : Matrix.unitaryGroup (Fin 8) ℂ :=
  ⟨(Real.cos θ : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
    (I * Real.sin θ) • kron8 pauliZ pauliI pauliI, by
    have hZ2 : kron8 pauliZ pauliI pauliI * kron8 pauliZ pauliI pauliI = 1 := k8_sq 3 0 0
    have hI : (I * (Real.sin θ : ℂ)) * (I * (Real.sin θ : ℂ)) = -((Real.sin θ : ℂ) ^ 2) := by
      rw [mul_assoc, mul_left_comm (Real.sin θ : ℂ) I, ← mul_assoc, I_mul_I]; ring
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      (kron8_isHermitian isHermitian_pauliZ isHermitian_pauliI isHermitian_pauliI).eq,
      RCLike.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul, neg_smul,
      add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hZ2, hI, mul_neg]
    calc _ = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
            push_cast; module
      _ = 1 := by simp [Real.cos_sq_add_sin_sq]⟩
theorem u1VBdG_coe (θ : ℝ) : (u1VBdG θ : Matrix (Fin 8) (Fin 8) ℂ) =
    (Real.cos θ : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) +
      (I * Real.sin θ) • kron8 pauliZ pauliI pauliI := (rfl)
private theorem u1VBdG_eq (θ : ℝ) : (u1VBdG θ : Matrix (Fin 8) (Fin 8) ℂ) =
    (Real.cos θ : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) + (I * Real.sin θ) • k8 3 0 0 := rfl
theorem tildeC2_conj_muZ (ε : ℝ) (k : Fin 3 → ℝ) :
    (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) * kron8 pauliZ pauliI pauliI *
      star (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) =
      ((1 - 2 * transitionFn (Real.pi / 2 - ε) ε k ^ 2 : ℝ) : ℂ) • kron8 pauliZ pauliI pauliI +
        ((2 * Real.sqrt (1 - transitionFn (Real.pi / 2 - ε) ε k ^ 2) *
          transitionFn (Real.pi / 2 - ε) ε k : ℝ) : ℂ) • kron8 pauliY pauliX pauliY := by
  set g := transitionFn (Real.pi / 2 - ε) ε k; set c := Real.sqrt (1 - g ^ 2)
  have h11 : k8 0 3 2 * k8 3 0 0 * k8 0 3 2 = k8 3 0 0 := by rw [k8_conj]; simp [p4CommSign_def]
  have h22 : k8 1 2 0 * k8 3 0 0 * k8 1 2 0 = -k8 3 0 0 := by rw [k8_conj]; simp [p4CommSign_def]
  have h12 : k8 0 3 2 * k8 3 0 0 * k8 1 2 0 = k8 2 1 2 := by
    rw [show k8 0 3 2 = kron8 pauliI pauliZ pauliY from rfl,
      show k8 3 0 0 = kron8 pauliZ pauliI pauliI from rfl,
      show k8 1 2 0 = kron8 pauliX pauliY pauliI from rfl, kron8_mul, kron8_mul, pauliI_eq_one,
      one_mul, mul_one, mul_one, mul_one, pauliZ_mul_pauliX, pauliZ_mul_pauliY, ← neg_smul,
      kron8_smul_left, kron8_smul_mid, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  have h21 : k8 1 2 0 * k8 3 0 0 * k8 0 3 2 = k8 2 1 2 := by
    rw [← (k8_isHermitian 2 1 2).eq, ← h12]
    simp only [conjTranspose_mul, (k8_isHermitian _ _ _).eq, mul_assoc]
  change (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) * k8 3 0 0 * star _ =
    ((1 - 2 * g ^ 2 : ℝ) : ℂ) • k8 3 0 0 + ((2 * c * g : ℝ) : ℂ) • k8 2 1 2
  rw [tildeC2_star, tildeC2_eq, i_conj]; simp only [add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_smul, h11, h22, h12, h21, smul_neg]
  rw [← show (c : ℂ) * c - g * g = ((1 - 2 * g ^ 2 : ℝ) : ℂ) from by
        exact_mod_cast (by linarith [transition_sqrt_sq ε k] : c * c - g * g = 1 - 2 * g ^ 2),
      ← show (c : ℂ) * g + g * c = ((2 * c * g : ℝ) : ℂ) from by push_cast; ring]; module
theorem tildeC2_not_normalizing_u1V {ε : ℝ} (hε : 0 < ε) (hε2 : ε < Real.pi / 2) :
    ∃ k : Fin 3 → ℝ, ∀ φ : ℝ,
      (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) *
          (u1VBdG (Real.pi / 2) : Matrix (Fin 8) (Fin 8) ℂ) *
        star (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) ≠
        (u1VBdG φ : Matrix (Fin 8) (Fin 8) ℂ) := by
  let k₀ : Fin 3 → ℝ := ![Real.pi / 2 - ε / 2, 0, 0]
  obtain ⟨hg0, _, hc0, _⟩ := interior_k0_transition_bounds hε hε2
  let i₀ := finProd3Equiv (0, 0, 0); let i₇ := finProd3Equiv (1, 1, 1)
  refine ⟨k₀, fun φ h => ?_⟩
  rw [show (u1VBdG (Real.pi / 2) : Matrix (Fin 8) (Fin 8) ℂ) = I • kron8 pauliZ pauliI pauliI by
      rw [u1VBdG_coe, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp,
    mul_smul_comm, smul_mul_assoc, tildeC2_conj_muZ] at h
  have h07 := congrFun (congrFun h i₀) i₇
  have hne : i₀ ≠ i₇ := fun hc => by simp [i₀, i₇] at hc
  rw [show kron8 pauliZ pauliI pauliI = k8 3 0 0 from rfl,
    show kron8 pauliY pauliX pauliY = k8 2 1 2 from rfl, u1VBdG_eq] at h07
  dsimp only [i₀, i₇] at hne h07
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply_ne hne,
    k8_three_zero_zero_at_07, k8_two_one_two_at_07, mul_zero, zero_add, add_zero, mul_neg,
    mul_one, neg_eq_zero] at h07
  exact (mul_eq_zero.mp h07).elim I_ne_zero fun hcg => by
    have := Complex.ofReal_eq_zero.mp hcg; nlinarith

end Papers.arxiv_2508_19329
