module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19943.AntiJaynesCummings

/-!
# Physical-Seed SUSY Partners of the Jaynes-Cummings Hamiltonian

Formalizes Section 5.2 of `arXiv:2504.19943v2` (lines 1022–1223, Eqs. (5.19)–(5.34)):

* **Option 1** (seeds `Ψ₀⁻, Ψ₁⁺`, Eqs. (5.19)–(5.26)): intertwiner `L₃`, partner
  `\widetilde H_JC^{(-1)} = H_JC(√(δ² + λ²), λ) + I`, `ker(L₃) = span {Ψ₀⁻, Ψ₁⁺}`, injective `L₃⁺`,
  `L²` adjointness, and conserved symmetry `S₃ = L₃⁺ L₃`.
* **Option 2** (seeds `Ψ₀⁻, Ψ₁⁻`, Eqs. (5.27)–(5.34)): intertwiner `L₄`, partner
  `\widetilde H_aJC^{(-1)} = H_JC(-√(δ² + λ²), λ) + I`, `ker(L₄) = span {Ψ₀⁻, Ψ₁⁻}`,
  injective `L₄⁺`, symmetry `S₄ = L₄⁺ L₄`, and Erratum 3 counterexamples to Eq. (5.30).

## Main declarations

* `physK3`, `physPartner3SchwartzOp`,
  `physIntertwiner3Schwartz`, `physAdjointIntertwiner3Schwartz`,
  `physSeedMat3`, `phys3_darboux_intertwine`,
  `finrank_ker_physIntertwiner3Schwartz`, `physSymmetry3SchwartzOp`.
* `physK4`, `physPartner4SchwartzOp`,
  `physIntertwiner4Schwartz`, `physAdjointIntertwiner4Schwartz`,
  `physSeedMat4`, `phys4_darboux_intertwine`,
  `erratum_eq530_partner_eigenstate`,
  `erratum_eq530_partner_eigenstate_complex`,
  `finrank_ker_physIntertwiner4Schwartz`, `physSymmetry4SchwartzOp`,
  `physPartners_benchmark_3_fiveFourths`.

## Source correspondence

* Section 5.2 (`25_JC_13august_arxiv_V2.tex`, lines 1022–1223):
  * Option 1 (lines 1025–1110, Eqs. (5.19)–(5.26)): `physSeedMat3`, `physK3`,
    `physIntertwiner3Schwartz`, `physPartner3SchwartzOp`, `phys3_darboux_intertwine`,
    `physPartner3GroundSchwartz`, `physPartner3StateSchwartz`,
    `physIntertwiner3Schwartz_physGroundSchwartz`,
    `physIntertwiner3Schwartz_physStateSchwartz_zero_true`,
    `physIntertwiner3Schwartz_physStateSchwartz_succ`,
    `physAdjointIntertwiner3Schwartz_physPartner3StateSchwartz`,
    `finrank_ker_physIntertwiner3Schwartz`, `physSymmetry3SchwartzOp`,
    `physSymmetry3SchwartzOp_eq_linear_comb`, `jcSchwartzOp_comm_physSymmetry3`.
  * Option 2 (lines 1131–1222, Eqs. (5.27)–(5.34)): `physSeedMat4`, `physK4`,
    `physIntertwiner4Schwartz`, `physPartner4SchwartzOp`, `sigmaY_conj_ajcSchwartzOp_add_one`,
    `phys4_darboux_intertwine`, `physPartner4GroundSchwartz`, `physPartner4StateSchwartz`,
    `physPartner4PrintedStateSchwartz`, `erratum_eq530_partner_eigenstate`,
    `erratum_eq530_partner_eigenstate_complex`, `physIntertwiner4Schwartz_physGroundSchwartz`,
    `physIntertwiner4Schwartz_physStateSchwartz_zero_false`,
    `physIntertwiner4Schwartz_physStateSchwartz_succ`,
    `physAdjointIntertwiner4Schwartz_physPartner4StateSchwartz`,
    `finrank_ker_physIntertwiner4Schwartz`, `physSymmetry4SchwartzOp`,
    `physSymmetry4SchwartzOp_eq_linear_comb`, `jcSchwartzOp_comm_physSymmetry4`.
  * Figure 3 (`\label{f3}`, lines 900–904, 1094, 1203): `physPartners_benchmark_3_fiveFourths`.

## Formalization Notes

* Eq (5.30) (line 1162): the printed upper component carries `-\sqrt{\delta^2 - \lambda^2}`
  instead of `-\sqrt{\delta^2 + \lambda^2}`, failing the eigenvalue equation for every `λ ≠ 0`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 1. Parametric Lower-Triangular Intertwining Family -/

section ParametricFamily

/-- Parametric shifted partner Hamiltonian `H_JC(d', λ) + I` on `SpinorSchwartz`. -/
def physPartnerSchwartzOp (d' lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (d' : ℂ) (lam : ℂ) + ContinuousLinearMap.id ℂ SpinorSchwartz

/-- Parametric shifted partner Hamiltonian `H_JC(d', λ) + I` on `SpinorSmooth Ω`. -/
def physPartnerSmoothOp (Ω : Opens ℝ) (d' lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (d' : ℂ) (lam : ℂ) + ContinuousLinearMap.id ℂ (SpinorSmooth Ω)

/-- Parametric lower-triangular intertwiner `(a⁻, 0; K, a⁻)` on `SpinorSchwartz`. -/
def physLowerSchwartz (K : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 annihSchwartzCLM 0 ((K : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    annihSchwartzCLM)

/-- Parametric lower-triangular intertwiner `(a⁻, 0; K, a⁻)` on `SpinorSmooth Ω`. -/
def physLowerSmooth (Ω : Opens ℝ) (K : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (annihSmoothCLM Ω) 0 ((K : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
    (annihSmoothCLM Ω))

/-- Parametric upper-triangular adjoint intertwiner `(a⁺, K; 0, a⁺)` on `SpinorSchwartz`. -/
def physUpperSchwartz (K : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 creatSchwartzCLM ((K : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) 0
    creatSchwartzCLM)

/-- Parametric upper-triangular adjoint intertwiner `(a⁺, K; 0, a⁺)` on `SpinorSmooth Ω`. -/
def physUpperSmooth (Ω : Opens ℝ) (K : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (creatSmoothCLM Ω) ((K : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) 0
    (creatSmoothCLM Ω))

/-- Parametric symmetry `S(K) = (a⁺ a⁻ + K², K a⁻; K a⁺, a⁺ a⁻)` on `SpinorSchwartz`. -/
def physSymmSchwartz (K : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 (numberSchwartzCLM + (K ^ 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    ((K : ℂ) • annihSchwartzCLM) ((K : ℂ) • creatSchwartzCLM) numberSchwartzCLM)

@[simp] private lemma physPartnerSmoothOp_zero (Ω : Opens ℝ) (d' lam : ℝ) (u : SpinorSmooth Ω) :
    physPartnerSmoothOp Ω d' lam u 0 = antiNumberSmoothCLM Ω (u 0) + (d' : ℂ) • u 0 +
      (lam : ℂ) • annihSmoothCLM Ω (u 1) + u 0 := by simp [physPartnerSmoothOp]
@[simp] private lemma physPartnerSmoothOp_one (Ω : Opens ℝ) (d' lam : ℝ) (u : SpinorSmooth Ω) :
    physPartnerSmoothOp Ω d' lam u 1 = (lam : ℂ) • creatSmoothCLM Ω (u 0) +
      (numberSmoothCLM Ω (u 1) - (d' : ℂ) • u 1) + u 1 := by simp [physPartnerSmoothOp]
@[simp] private lemma physLowerSchwartz_zero (K : ℝ) (u : SpinorSchwartz) :
    physLowerSchwartz K u 0 = annihSchwartzCLM (u 0) := by
  simp [physLowerSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] private lemma physLowerSchwartz_one (K : ℝ) (u : SpinorSchwartz) :
    physLowerSchwartz K u 1 = (K : ℂ) • u 0 + annihSchwartzCLM (u 1) := by
  simp [physLowerSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] private lemma physLowerSmooth_zero (Ω : Opens ℝ) (K : ℝ) (u : SpinorSmooth Ω) :
    physLowerSmooth Ω K u 0 = annihSmoothCLM Ω (u 0) := by
  simp [physLowerSmooth, matOpCLM_apply, Fin.sum_univ_two]
@[simp] private lemma physLowerSmooth_one (Ω : Opens ℝ) (K : ℝ) (u : SpinorSmooth Ω) :
    physLowerSmooth Ω K u 1 = (K : ℂ) • u 0 + annihSmoothCLM Ω (u 1) := by
  simp [physLowerSmooth, matOpCLM_apply, Fin.sum_univ_two]
@[simp] private lemma physUpperSchwartz_zero (K : ℝ) (u : SpinorSchwartz) :
    physUpperSchwartz K u 0 = creatSchwartzCLM (u 0) + (K : ℂ) • u 1 := by
  simp [physUpperSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] private lemma physUpperSchwartz_one (K : ℝ) (u : SpinorSchwartz) :
    physUpperSchwartz K u 1 = creatSchwartzCLM (u 1) := by
  simp [physUpperSchwartz, matOpCLM_apply, Fin.sum_univ_two]
@[simp] private lemma physUpperSmooth_zero (Ω : Opens ℝ) (K : ℝ) (u : SpinorSmooth Ω) :
    physUpperSmooth Ω K u 0 = creatSmoothCLM Ω (u 0) + (K : ℂ) • u 1 := by
  simp [physUpperSmooth, matOpCLM_apply, Fin.sum_univ_two]
@[simp] private lemma physUpperSmooth_one (Ω : Opens ℝ) (K : ℝ) (u : SpinorSmooth Ω) :
    physUpperSmooth Ω K u 1 = creatSmoothCLM Ω (u 1) := by
  simp [physUpperSmooth, matOpCLM_apply, Fin.sum_univ_two]

private lemma toSpinorSmoothTopCLM_physPartnerSchwartzOp (d' lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (physPartnerSchwartzOp d' lam u) =
      physPartnerSmoothOp ⊤ d' lam (toSpinorSmoothTopCLM u) := by
  rw [physPartnerSchwartzOp, physPartnerSmoothOp, add_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, map_add,
    toSpinorSmoothTopCLM_jcSchwartzOp]
private lemma toSpinorSmoothTopCLM_physLowerSchwartz (K : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (physLowerSchwartz K u) =
      physLowerSmooth ⊤ K (toSpinorSmoothTopCLM u) := funext fun i ↦ by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [toSpinorSmoothTopCLM_apply, map_add]
private lemma toSpinorSmoothTopCLM_physUpperSchwartz (K : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (physUpperSchwartz K u) =
      physUpperSmooth ⊤ K (toSpinorSmoothTopCLM u) := funext fun i ↦ by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [toSpinorSmoothTopCLM_apply, map_add]

private lemma sqrt_sq_add_sq_gt_abs (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    |δ| < Real.sqrt (δ ^ 2 + lam ^ 2) :=
  (Real.lt_sqrt (abs_nonneg δ)).mpr (by rw [sq_abs]; linarith [sq_pos_of_ne_zero hlam])
private lemma add_sqrt_sq_add_sq_pos (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    0 < δ + Real.sqrt (δ ^ 2 + lam ^ 2) := by linarith [neg_le_abs δ, sqrt_sq_add_sq_gt_abs δ hlam]
private lemma sub_sqrt_sq_add_sq_neg (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    δ - Real.sqrt (δ ^ 2 + lam ^ 2) < 0 := by linarith [le_abs_self δ, sqrt_sq_add_sq_gt_abs δ hlam]

private lemma physK_mul_add {δ lam d' : ℝ} (hlam : lam ≠ 0) (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) :
    (δ - d') / lam * (δ + d') = -lam := by
  have hnum : (δ - d') * (δ + d') = -(lam ^ 2) := by linear_combination -hd'
  calc (δ - d') / lam * (δ + d') = ((δ - d') * (δ + d')) / lam := by ring
    _ = -(lam ^ 2) / lam := by rw [hnum]
    _ = -lam := by field_simp [hlam]

private lemma physK_quad_eq {δ lam d' : ℝ} (hlam : lam ≠ 0) (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) :
    lam * ((δ - d') / lam) ^ 2 - 2 * δ * ((δ - d') / lam) - lam = 0 := by
  have hnum : (δ - d') ^ 2 - 2 * δ * (δ - d') - lam ^ 2 = 0 := by linear_combination hd'
  calc lam * ((δ - d') / lam) ^ 2 - 2 * δ * ((δ - d') / lam) - lam
      = ((δ - d') ^ 2 - 2 * δ * (δ - d') - lam ^ 2) / lam := by field_simp [hlam]
    _ = 0 := by rw [hnum, zero_div]

private lemma physK_sq_eq {δ lam d' : ℝ} (hlam : lam ≠ 0) (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) :
    ((δ - d') / lam) ^ 2 = 1 + 2 * δ * ((δ - d') / lam) / lam := by
  have hq := physK_quad_eq hlam hd'; field_simp [hlam] at hq ⊢; linarith

private lemma physSeedMat_det_ne_zero (δ lam d' : ℝ) (hd : δ + d' ≠ 0) (x : (⊤ : Opens ℝ)) :
    (mat2 (0 : SmoothMap (⊤ : Opens ℝ) ℂ) (((δ + d' : ℝ) : ℂ) • hermiteSmooth 0)
      (hermiteSmooth 0) ((lam : ℂ) • hermiteSmooth 1)).det x ≠ 0 := by
  rw [det_mat2]; simp only [_root_.neg_apply, _root_.mul_apply, zero_mul, zero_sub, neg_ne_zero,
    _root_.smul_apply, smul_eq_mul, hermiteSmooth_apply, TauCeti.hermiteFunction_zero]
  have hpos : (0 : ℝ) < Real.exp (-(x.1 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd)
    (Complex.ofReal_ne_zero.mpr hpos.ne')) (Complex.ofReal_ne_zero.mpr hpos.ne')

private lemma derivSmoothCLM_const_phys (c : ℂ) :
    derivSmoothCLM (⊤ : Opens ℝ) (SmoothMap.const c) = 0 := by
  rw [derivSmoothCLM_def, SmoothMap.lineDerivCLM_const]

private lemma derivSmoothCLM_hermiteSmooth_zero_phys :
    derivSmoothCLM ⊤ (hermiteSmooth 0) = -(coordSmooth ⊤ * hermiteSmooth 0) := by
  have ha := annihSmoothCLM_hermiteSmooth 0
  rw [Nat.zero_sub, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul] at ha
  ext x; have hx := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u x) ha
  rw [annihSmoothCLM_apply, zero_apply] at hx
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
  rw [derivSmoothCLM_apply_eq_deriv, _root_.neg_apply, _root_.mul_apply, coordSmooth_apply]
  linear_combination (mul_eq_zero.mp hx).resolve_left hs2

private lemma derivSmoothCLM_hermiteSmooth_one_phys :
    derivSmoothCLM ⊤ (hermiteSmooth 1) =
      (Real.sqrt 2 : ℂ) • hermiteSmooth 0 - coordSmooth ⊤ * hermiteSmooth 1 := by
  have ha := annihSmoothCLM_hermiteSmooth 1
  simp only [Nat.sub_self, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul] at ha
  ext x; have hx := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u x) ha
  rw [annihSmoothCLM_apply] at hx
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [_root_.sub_apply, _root_.smul_apply, _root_.mul_apply, derivSmoothCLM_apply_eq_deriv,
    coordSmooth_apply, smul_eq_mul]
  have hx' := congrArg ((Real.sqrt 2 : ℂ) * ·) hx
  rw [← mul_assoc, mul_inv_cancel₀ hs2, one_mul] at hx'; linear_combination hx'

private lemma darbouxSuperpotential_physSeedMat (δ lam d' : ℝ) (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) (M : SmoothMat2 (⊤ : Opens ℝ))
    (hM : M = mat2 0 (((δ + d' : ℝ) : ℂ) • hermiteSmooth 0)
      (hermiteSmooth 0) ((lam : ℂ) • hermiteSmooth 1))
    (hdet : ∀ x : (⊤ : Opens ℝ), (M.det) x ≠ 0) :
    darbouxSuperpotential ⊤ M hdet = mat2 (-coordSmooth ⊤) 0
      (SmoothMap.const (-((Real.sqrt 2 : ℂ) * (((δ - d') / lam : ℝ) : ℂ)))) (-coordSmooth ⊤) := by
  let K : ℝ := (δ - d') / lam
  have hm : matDeriv ⊤ M = mat2 (-coordSmooth ⊤) 0
      (SmoothMap.const (-((Real.sqrt 2 : ℂ) * (K : ℂ)))) (-coordSmooth ⊤) * M := by
    rw [hM, mat2_mul]; apply mat2_ext
    · rw [matDeriv_apply, mat2_00, map_zero]; simp
    · simp only [matDeriv_apply, mat2_01, map_smul, derivSmoothCLM_hermiteSmooth_zero_phys,
        zero_mul, add_zero]
      ext x; simp only [_root_.smul_apply, _root_.neg_apply, _root_.mul_apply, smul_eq_mul]; ring
    · simp only [matDeriv_apply, mat2_10, derivSmoothCLM_hermiteSmooth_zero_phys,
        mul_zero, zero_add]; ext x; simp
    · simp only [matDeriv_apply, mat2_11, map_smul, derivSmoothCLM_hermiteSmooth_one_phys]
      ext x; simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply, _root_.mul_apply,
        _root_.neg_apply, SmoothMap.const_apply, smul_eq_mul]
      have hKC : (K : ℂ) * ((δ + d' : ℝ) : ℂ) = -(lam : ℂ) := by
        exact_mod_cast physK_mul_add hlam hd'
      linear_combination ((Real.sqrt 2 : ℂ) * hermiteSmooth 0 x) * hKC
  rw [darbouxSuperpotential_def, hm, Matrix.mul_assoc, mul_smoothMatInv M hdet, Matrix.mul_one]

private lemma phys_darboux_intertwine_gen (δ lam d' : ℝ) (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) (M : SmoothMat2 (⊤ : Opens ℝ))
    (hM : M = mat2 0 (((δ + d' : ℝ) : ℂ) • hermiteSmooth 0)
      (hermiteSmooth 0) ((lam : ℂ) • hermiteSmooth 1))
    (hcol0 : (fun j ↦ M j 0) = physGroundSmooth) (plus : Bool)
    (hcol1 : (fun j ↦ M j 1) = physStateSmooth δ lam 0 plus)
    (hd'_val : (if plus then Real.sqrt (δ ^ 2 + lam ^ 2) else -Real.sqrt (δ ^ 2 + lam ^ 2)) = d')
    (hdet : ∀ x : (⊤ : Opens ℝ), (M.det) x ≠ 0) :
    opActMat (physLowerSmooth ⊤ ((δ - d') / lam)) M = 0 ∧
      (physLowerSmooth ⊤ ((δ - d') / lam)).comp (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) =
        (physPartnerSmoothOp ⊤ d' lam).comp (physLowerSmooth ⊤ ((δ - d') / lam)) := by
  let K : ℝ := (δ - d') / lam
  have hjc1 : jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ) (fun j ↦ M j 1) =
      ((1 + d' : ℝ) : ℂ) • (fun j ↦ M j 1) := by
    rw [hcol1, jcSmoothOp_physStateSmooth, physEnergy_def]
    congr 2; push_cast; rw [← hd'_val]; cases plus <;> simp
  have hseed : opActMat (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) M =
      M * constSmoothMat ⊤ (mat2 (physGroundEnergy δ : ℂ) 0 0 ((1 + d' : ℝ) : ℂ)) := by
    ext i k x
    have hjc0 : jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ) (fun j ↦ M j 0) =
        (physGroundEnergy δ : ℂ) • (fun j ↦ M j 0) := by rw [hcol0, jcSmoothOp_physGroundSmooth]
    rw [opActMat_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [rw [hjc0]; rw [hjc1]] <;> simp [mul_comm]
  rw [jcSmoothOp_eq_darbouxBaseHamiltonian] at hseed
  have hdt := darboux_intertwine ((lam : ℂ) / (Real.sqrt 2 : ℂ))
    (jcPotential ⊤ (δ : ℂ) (lam : ℂ)) M
    (mat2 (physGroundEnergy δ : ℂ) 0 0 ((1 + d' : ℝ) : ℂ)) hdet hseed
  dsimp only at hdt
  let W : SmoothMat2 (⊤ : Opens ℝ) :=
    mat2 (-coordSmooth ⊤) 0 (SmoothMap.const (-((Real.sqrt 2 : ℂ) * (K : ℂ)))) (-coordSmooth ⊤)
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hinter : darbouxIntertwiner ⊤ W = physLowerSmooth ⊤ K := by
    ext1 u; refine funext fun i ↦ ?_; ext x; rw [darbouxIntertwiner_def]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [W, smul_apply, sub_apply, Pi.smul_apply, Pi.sub_apply, diagDerivOp_apply,
        mulSmoothMatOp_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11,
        _root_.add_apply, zero_apply, physLowerSmooth_zero, physLowerSmooth_one,
        annihSmoothCLM_apply, derivSmoothCLM_apply_eq_deriv, SmoothMap.mulLeftCLM_apply,
        SmoothMap.const_apply, _root_.neg_apply, coordSmooth_apply, smul_eq_mul, inv_eq_one_div]
    · ring
    · field_simp [hs2]; ring
  have hpot : jcPotential ⊤ (δ : ℂ) (lam : ℂ) +
      darbouxPotentialShift ⊤ ((lam : ℂ) / (Real.sqrt 2 : ℂ)) W =
      jcPotential ⊤ (d' : ℂ) (lam : ℂ) + constSmoothMat ⊤ 1 := by
    have hKC : (lam : ℂ) * (K : ℂ) = (δ : ℂ) - (d' : ℂ) := by
      exact_mod_cast mul_div_cancel₀ (δ - d') hlam
    ext i j x; rw [darbouxPotentialShift_def]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [W, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, matDeriv_apply, constSmoothMat_apply, gammaMat_def,
        mat2_00, mat2_01, mat2_10, mat2_11, _root_.add_apply, _root_.sub_apply, _root_.neg_apply,
        _root_.smul_apply, _root_.mul_apply, _root_.zero_apply, _root_.one_apply, map_neg,
        map_zero, zero_apply, derivSmoothCLM_coordSmooth, derivSmoothCLM_const_phys,
        SmoothMap.const_apply, smul_eq_mul, jcPotential_00, jcPotential_01, jcPotential_10,
        jcPotential_11, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
      first | (field_simp [hs2]; linear_combination -(2 * (Real.sqrt 2 : ℂ)) * hKC)
            | (field_simp [hs2]; linear_combination (2 * (Real.sqrt 2 : ℂ)) * hKC) | ring
  have hHt : physPartnerSmoothOp ⊤ d' lam = darbouxBaseHamiltonian ⊤ ((lam : ℂ) / (Real.sqrt 2 : ℂ))
      (jcPotential ⊤ (d' : ℂ) (lam : ℂ) + constSmoothMat ⊤ 1) := by
    rw [physPartnerSmoothOp, jcSmoothOp_eq_darbouxBaseHamiltonian, darbouxBaseHamiltonian_def,
      darbouxBaseHamiltonian_def, mulSmoothMatOp_add, add_assoc]
    congr 2; ext1 u; refine funext fun i ↦ ?_; ext x
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  rw [darbouxSuperpotential_physSeedMat δ lam d' hlam hd' M hM hdet, hinter, hpot,
    ← jcSmoothOp_eq_darbouxBaseHamiltonian, ← hHt] at hdt; exact hdt

private lemma annih_creat_smooth_apply (Ω : Opens ℝ) (f : SmoothMap Ω ℂ) :
    annihSmoothCLM Ω (creatSmoothCLM Ω f) = numberSmoothCLM Ω f + f := by
  have h := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T f)
    ((antiNumberSmoothCLM_def Ω).symm.trans (antiNumberSmoothCLM_eq_numberSmoothCLM_add_one Ω))
  simpa [ContinuousLinearMap.comp_apply] using h

private lemma creat_annih_smooth_apply (Ω : Opens ℝ) (f : SmoothMap Ω ℂ) :
    creatSmoothCLM Ω (annihSmoothCLM Ω f) = numberSmoothCLM Ω f := by
  rw [numberSmoothCLM_def, ContinuousLinearMap.comp_apply]

private lemma physLowerSmooth_comp_jcSmoothOp (Ω : Opens ℝ) {δ lam d' : ℝ}
    (hlam : lam ≠ 0) (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) :
    (physLowerSmooth Ω ((δ - d') / lam)).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
      (physPartnerSmoothOp Ω d' lam).comp (physLowerSmooth Ω ((δ - d') / lam)) := by
  let K : ℝ := (δ - d') / lam
  have hK1C : (lam : ℂ) * (K : ℂ) = (δ : ℂ) - (d' : ℂ) := by
    exact_mod_cast mul_div_cancel₀ (δ - d') hlam
  have hK2C : (lam : ℂ) * (K : ℂ) ^ 2 - 2 * (δ : ℂ) * (K : ℂ) - (lam : ℂ) = 0 := by
    exact_mod_cast physK_quad_eq hlam hd'
  have hcomm1 : ∀ f, annihSmoothCLM Ω (antiNumberSmoothCLM Ω f) =
      antiNumberSmoothCLM Ω (annihSmoothCLM Ω f) + annihSmoothCLM Ω f := fun f ↦ by
    simp only [antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, add_apply,
      ContinuousLinearMap.id_apply, map_add, ← creat_annih_smooth_apply, annih_creat_smooth_apply]
  have hcomm2 : ∀ f, annihSmoothCLM Ω (numberSmoothCLM Ω f) =
      numberSmoothCLM Ω (annihSmoothCLM Ω f) + annihSmoothCLM Ω f := fun f ↦ by
    rw [← creat_annih_smooth_apply, annih_creat_smooth_apply]
  ext1 u; refine funext fun i ↦ ?_; ext x; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ContinuousLinearMap.comp_apply, physLowerSmooth_zero, physLowerSmooth_one,
      physPartnerSmoothOp_zero, jcSmoothOp_apply_zero, map_add, map_smul, hcomm1 (u 0),
      _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination -(annihSmoothCLM Ω (u 0) x) * hK1C
  · simp only [ContinuousLinearMap.comp_apply, physLowerSmooth_zero, physLowerSmooth_one,
      physPartnerSmoothOp_one, jcSmoothOp_apply_zero, jcSmoothOp_apply_one, map_add, map_sub,
      map_smul, hcomm2 (u 1), annih_creat_smooth_apply, creat_annih_smooth_apply,
      antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, add_apply, ContinuousLinearMap.id_apply,
      _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [show (d' : ℂ) = (δ : ℂ) - (lam : ℂ) * (K : ℂ) by linear_combination hK1C]
    linear_combination -(u 0 x) * hK2C

private lemma jcSmoothOp_comp_physUpperSmooth (Ω : Opens ℝ) {δ lam d' : ℝ}
    (hlam : lam ≠ 0) (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) :
    (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)).comp (physUpperSmooth Ω ((δ - d') / lam)) =
      (physUpperSmooth Ω ((δ - d') / lam)).comp (physPartnerSmoothOp Ω d' lam) := by
  let K : ℝ := (δ - d') / lam
  have hK1C : (lam : ℂ) * (K : ℂ) = (δ : ℂ) - (d' : ℂ) := by
    exact_mod_cast mul_div_cancel₀ (δ - d') hlam
  have hK2C : (lam : ℂ) * (K : ℂ) ^ 2 - 2 * (δ : ℂ) * (K : ℂ) - (lam : ℂ) = 0 := by
    exact_mod_cast physK_quad_eq hlam hd'
  have hcomm1 : ∀ f, antiNumberSmoothCLM Ω (creatSmoothCLM Ω f) =
      creatSmoothCLM Ω (antiNumberSmoothCLM Ω f + f) := fun f ↦ by
    simp only [antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, add_apply,
      ContinuousLinearMap.id_apply, ← creat_annih_smooth_apply, annih_creat_smooth_apply, map_add]
  have hcomm2 : ∀ f, numberSmoothCLM Ω (creatSmoothCLM Ω f) =
      creatSmoothCLM Ω (numberSmoothCLM Ω f + f) := fun f ↦ by
    rw [← creat_annih_smooth_apply, annih_creat_smooth_apply, map_add]
  ext1 u; refine funext fun i ↦ ?_; ext x; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ContinuousLinearMap.comp_apply, physUpperSmooth_zero, physUpperSmooth_one,
      physPartnerSmoothOp_zero, physPartnerSmoothOp_one, jcSmoothOp_apply_zero, map_add, map_smul]
    rw [hcomm1 (u 0)]; simp only [map_add, annih_creat_smooth_apply, creat_annih_smooth_apply,
      antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, add_apply, ContinuousLinearMap.id_apply,
      _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [show (d' : ℂ) = (δ : ℂ) - (lam : ℂ) * (K : ℂ) by linear_combination hK1C]
    linear_combination -(u 1 x) * hK2C
  · simp only [ContinuousLinearMap.comp_apply, physUpperSmooth_zero, physUpperSmooth_one,
      physPartnerSmoothOp_one, jcSmoothOp_apply_one, map_add, map_sub, map_smul, hcomm2 (u 1),
      _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination (creatSmoothCLM Ω (u 1) x) * hK1C

private lemma physPartnerSchwartzOp_eq_matOpCLM_gen (d' lam : ℝ) : physPartnerSchwartzOp d' lam =
    matOpCLM (mat2 (antiNumberSchwartzCLM +
        ((1 + d' : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      ((lam : ℂ) • annihSchwartzCLM) ((lam : ℂ) • creatSchwartzCLM)
      (numberSchwartzCLM + ((1 - d' : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  ext1 u; refine funext fun i ↦ ?_; ext x
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [physPartnerSchwartzOp, add_apply, sub_apply, ContinuousLinearMap.id_apply,
      jcSchwartzOp_apply_zero, jcSchwartzOp_apply_one, matOpCLM_apply, Fin.sum_univ_two,
      mat2_00, mat2_01, mat2_10, mat2_11, smul_apply, Pi.add_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] <;> ring

private lemma physPartnerSchwartzOp_ground (d' lam E : ℝ) (hE : E = physGroundEnergy d' + 1) :
    physPartnerSchwartzOp d' lam (spinorVec 0 (hermiteSchwartzC 0)) =
      (E : ℂ) • spinorVec 0 (hermiteSchwartzC 0) := by
  rw [physPartnerSchwartzOp, add_apply, ContinuousLinearMap.id_apply, ← physGroundSchwartz_def,
    jcSchwartzOp_physGroundSchwartz, hE, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]

private lemma physPartnerSchwartzOp_state (d' lam E : ℝ) (k : ℕ) (plus : Bool)
    (hE : E = physEnergy d' lam k plus + 1) :
    physPartnerSchwartzOp d' lam (physStateSchwartz d' lam k plus) =
      (E : ℂ) • physStateSchwartz d' lam k plus := by
  rw [physPartnerSchwartzOp, add_apply, ContinuousLinearMap.id_apply,
    jcSchwartzOp_physStateSchwartz, hE, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]

private lemma rad_partner_eq {δ lam d' : ℝ} (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) (k : ℕ) :
    Real.sqrt (d' ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) =
      Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) := by congr 1; rw [hd']; push_cast; ring

private lemma physStateSchwartz_zero_true (δ lam : ℝ) : physStateSchwartz δ lam 0 true =
    spinorVec (((δ + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • hermiteSchwartzC 0)
      ((lam : ℂ) • hermiteSchwartzC 1) := by
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

private lemma physStateSchwartz_zero_false (δ lam : ℝ) : physStateSchwartz δ lam 0 false =
    spinorVec (((δ - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • hermiteSchwartzC 0)
      ((lam : ℂ) • hermiteSchwartzC 1) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [sub_eq_add_neg]

private lemma physLowerSchwartz_physGround (K : ℝ) :
    physLowerSchwartz K physGroundSchwartz = 0 := by
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

private lemma physLowerSchwartz_seed_null {δ lam d' : ℝ} (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) : physLowerSchwartz ((δ - d') / lam)
      (spinorVec (((δ + d' : ℝ) : ℂ) • hermiteSchwartzC 0) ((lam : ℂ) • hermiteSchwartzC 1)) =
      0 := by
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp
  · simp only [physLowerSchwartz_one, spinorVec_zero, spinorVec_one, map_smul,
      annihSchwartzCLM_hermiteSchwartzC, Nat.sub_self, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, one_smul, smul_smul, Pi.zero_apply]
    have hK : (((δ - d') / lam : ℝ) : ℂ) * ((δ + d' : ℝ) : ℂ) + (lam : ℂ) = 0 := by
      exact_mod_cast (by rw [physK_mul_add hlam hd']; ring : (δ - d') / lam * (δ + d') + lam = 0)
    rw [← add_smul, hK, zero_smul]

private lemma physLowerSchwartz_seed_other {δ lam d' : ℝ} (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) : physLowerSchwartz ((δ - d') / lam)
      (spinorVec (((δ - d' : ℝ) : ℂ) • hermiteSchwartzC 0) ((lam : ℂ) • hermiteSchwartzC 1)) =
      ((-2 * d' * ((δ - d') / lam) : ℝ) : ℂ) • spinorVec 0 (hermiteSchwartzC 0) := by
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp
  · simp only [physLowerSchwartz_one, spinorVec_zero, spinorVec_one, map_smul,
      annihSchwartzCLM_hermiteSchwartzC, Nat.sub_self, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, one_smul, smul_smul, Pi.smul_apply]
    rw [← add_smul]; congr 1; exact_mod_cast (by
      have hnum : (δ - d') ^ 2 + lam ^ 2 = -2 * d' * (δ - d') := by linear_combination -hd'
      calc (δ - d') / lam * (δ - d') + lam = ((δ - d') ^ 2 + lam ^ 2) / lam := by field_simp [hlam]
        _ = -2 * d' * ((δ - d') / lam) := by rw [hnum]; ring :
      (δ - d') / lam * (δ - d') + lam = -2 * d' * ((δ - d') / lam))

private lemma physUpperSchwartz_ground {δ lam d' : ℝ} (hlam : lam ≠ 0) :
    physUpperSchwartz ((δ - d') / lam) (spinorVec 0 (hermiteSchwartzC 0)) = ((lam⁻¹ : ℝ) : ℂ) •
      spinorVec (((δ - d' : ℝ) : ℂ) • hermiteSchwartzC 0) ((lam : ℂ) • hermiteSchwartzC 1) := by
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [physUpperSchwartz_zero, spinorVec_zero, spinorVec_one, map_zero, zero_add,
      Pi.smul_apply, smul_smul]; congr 1
    exact_mod_cast (by ring : (δ - d') / lam = lam⁻¹ * (δ - d'))
  · simp only [physUpperSchwartz_one, spinorVec_one, creatSchwartzCLM_hermiteSchwartzC,
      Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_smul, Pi.smul_apply,
      smul_smul, show ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 from by exact_mod_cast inv_mul_cancel₀ hlam]

private lemma physLowerSchwartz_physState_succ {δ lam d' : ℝ} (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) (k : ℕ) (plus : Bool) :
    let s : ℝ := if plus then 1 else -1
    let r : ℝ := Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2)
    physLowerSchwartz ((δ - d') / lam) (physStateSchwartz δ lam (k + 1) plus) =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ + s * r) / (d' + s * r) : ℝ) : ℂ) •
        physStateSchwartz d' lam k plus := by
  intro s r; have hs2 : s ^ 2 = 1 := by cases plus <;> simp [s]
  have hr2 : r ^ 2 = δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : (d' + s * r) * (s * r - d') = ((k + 1 : ℕ) : ℝ) * lam ^ 2 := by
    calc (d' + s * r) * (s * r - d') = s ^ 2 * r ^ 2 - d' ^ 2 := by ring
      _ = ((k + 1 : ℕ) : ℝ) * lam ^ 2 := by rw [hs2, hr2, hd']; push_cast; ring
  have hden : d' + s * r ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hdiff; linarith [mul_pos (by positivity : (0 : ℝ) <
      ((k + 1 : ℕ) : ℝ)) (sq_pos_of_ne_zero hlam)]
  have hk2 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsq2 : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [physLowerSchwartz_zero, physStateSchwartz_zero, map_smul,
      annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, Pi.smul_apply, smul_smul, hk2,
      rad_partner_eq hd' k]
    congr 1; have hrow0 : (δ + s * r) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
        Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ + s * r) / (d' + s * r) * (d' + s * r) := by
      field_simp [hden]
    have hrow0C := congrArg (fun t : ℝ ↦ (t : ℂ)) hrow0; push_cast [s, r] at hrow0C ⊢; exact hrow0C
  · simp only [physLowerSchwartz_one, physStateSchwartz_zero, physStateSchwartz_one, map_smul,
      annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, Pi.smul_apply, smul_smul, hk2]
    rw [← add_smul]; congr 1
    have hnum : (δ - d') * (δ + s * r) + ((k + 2 : ℕ) : ℝ) * lam ^ 2 =
        (s * r - d') * (δ + s * r) := by
      rw [show ((k + 2 : ℕ) : ℝ) * lam ^ 2 = r ^ 2 - δ ^ 2 by linarith [hr2]]
      linear_combination -(r ^ 2) * hs2
    have hrow1 : (δ - d') / lam * (δ + s * r) + Real.sqrt ((k + 2 : ℕ) : ℝ) * lam *
        Real.sqrt ((k + 2 : ℕ) : ℝ) = Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ + s * r) / (d' + s * r) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) * lam) := by
      apply mul_right_cancel₀ (mul_ne_zero hlam hden)
      calc ((δ - d') / lam * (δ + s * r) + Real.sqrt ((k + 2 : ℕ) : ℝ) * lam *
              Real.sqrt ((k + 2 : ℕ) : ℝ)) * (lam * (d' + s * r))
          = ((δ - d') * (δ + s * r) + ((k + 2 : ℕ) : ℝ) * lam ^ 2) * (d' + s * r) := by
              rw [mul_right_comm, hsq2]; field_simp [hlam]
        _ = (s * r - d') * (d' + s * r) * (δ + s * r) := by rw [hnum]; ring
        _ = ((k + 1 : ℕ) : ℝ) * lam ^ 2 * (δ + s * r) := by rw [mul_comm (s * r - d'), hdiff]
        _ = (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) * lam ^ 2 *
              (δ + s * r) := by rw [hsq1]
        _ = _ := by field_simp [hden]
    have hrow1C := congrArg (fun t : ℝ ↦ (t : ℂ)) hrow1; push_cast [s, r] at hrow1C ⊢; exact hrow1C

private lemma physUpperSchwartz_physPartnerState {δ lam d' : ℝ} (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) (k : ℕ) (plus : Bool) :
    physUpperSchwartz ((δ - d') / lam) (physStateSchwartz d' lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • physStateSchwartz δ lam (k + 1) plus := by
  have hk2 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  have hk1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [physUpperSchwartz_zero, physStateSchwartz_zero, physStateSchwartz_one, map_smul,
      creatSchwartzCLM_hermiteSchwartzC, Pi.smul_apply, smul_smul, rad_partner_eq hd' k, hk1, hk2]
    rw [← add_smul]; congr 1; exact_mod_cast (by
      have hk : (δ - d') / lam * (Real.sqrt ((k + 1 : ℕ) : ℝ) * lam) =
          (δ - d') * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [mul_left_comm, div_mul_cancel₀ _ hlam]; ring
      rw [hk]; ring :
      (d' + (if plus then (1 : ℝ) else -1) * Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2)) *
          Real.sqrt ((k + 1 : ℕ) : ℝ) + (δ - d') / lam * (Real.sqrt ((k + 1 : ℕ) : ℝ) * lam) =
        Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ + (if plus then (1 : ℝ) else -1) *
          Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2)))
  · simp only [physUpperSchwartz_one, physStateSchwartz_one, map_smul,
      creatSchwartzCLM_hermiteSchwartzC, Pi.smul_apply, smul_smul, hk2]
    congr 1; exact_mod_cast (by ring : Real.sqrt ((k + 1 : ℕ) : ℝ) * lam *
      Real.sqrt ((k + 2 : ℕ) : ℝ) = Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 2 : ℕ) : ℝ) * lam))

private lemma mem_ker_physLowerSchwartz_iff (K c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0)
    (hKc : K * c₁ + c₂ = 0) (u : SpinorSchwartz) :
    physLowerSchwartz K u = 0 ↔ u ∈ Submodule.span ℂ {physGroundSchwartz,
      spinorVec ((c₁ : ℂ) • hermiteSchwartzC 0) ((c₂ : ℂ) • hermiteSchwartzC 1)} := by
  have hKcC : (K : ℂ) * (c₁ : ℂ) + (c₂ : ℂ) = 0 := by exact_mod_cast hKc
  have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
  rw [Submodule.mem_span_pair]; constructor
  · intro hu; have h0 := congrFun hu 0; have h1 := congrFun hu 1
    simp only [physLowerSchwartz_zero, physLowerSchwartz_one, Pi.zero_apply] at h0 h1
    obtain ⟨α, hu0⟩ := eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero h0
    have hann1 : annihSchwartzCLM (u 1 + ((K : ℂ) * α) • hermiteSchwartzC 1) = 0 := by
      rw [map_add, map_smul, annihSchwartzCLM_hermiteSchwartzC, Nat.sub_self, Nat.cast_one,
        Real.sqrt_one, Complex.ofReal_one, one_smul, ← smul_smul, ← hu0, add_comm]; exact h1
    obtain ⟨β, hu1⟩ := eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero hann1
    refine ⟨β, α / (c₁ : ℂ), funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, physGroundSchwartz_zero, smul_zero, zero_add,
        spinorVec_zero, smul_smul, div_mul_cancel₀ _ hc₁C, hu0]
    · simp only [Pi.add_apply, Pi.smul_apply, physGroundSchwartz_one, spinorVec_one, smul_smul,
        eq_sub_of_add_eq hu1]
      rw [show α / (c₁ : ℂ) * (c₂ : ℂ) = -((K : ℂ) * α) by
        field_simp [hc₁C]; linear_combination α * hKcC, neg_smul, sub_eq_add_neg]
  · rintro ⟨a, b, rfl⟩; refine funext fun i ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp
    · simp only [physLowerSchwartz_one, Pi.add_apply, Pi.smul_apply, physGroundSchwartz_zero,
        physGroundSchwartz_one, spinorVec_zero, spinorVec_one, smul_zero, zero_add, map_add,
        map_smul, annihSchwartzCLM_hermiteSchwartzC, Nat.cast_zero, Real.sqrt_zero,
        Complex.ofReal_zero, zero_smul, Nat.sub_self, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, one_smul, smul_smul, Pi.zero_apply]
      rw [← add_smul, show (K : ℂ) * (b * (c₁ : ℂ)) + b * (c₂ : ℂ) = 0 by
        linear_combination b * hKcC, zero_smul]

private lemma finrank_ker_physLowerSchwartz (K c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0)
    (hKc : K * c₁ + c₂ = 0) :
    Module.finrank ℂ (LinearMap.ker (physLowerSchwartz K).toLinearMap) = 2 := by
  let s₂ : SpinorSchwartz :=
    spinorVec ((c₁ : ℂ) • hermiteSchwartzC 0) ((c₂ : ℂ) • hermiteSchwartzC 1)
  have hker : LinearMap.ker (physLowerSchwartz K).toLinearMap =
      Submodule.span ℂ {physGroundSchwartz, s₂} := by
    ext u; exact mem_ker_physLowerSchwartz_iff K c₁ c₂ hc₁ hKc u
  have hli : LinearIndependent ℂ ![physGroundSchwartz, s₂] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 := congrFun ha 0; have ha1 := congrFun ha 1
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, physGroundSchwartz_zero, physGroundSchwartz_one, s₂,
      spinorVec_zero, spinorVec_one, smul_zero, zero_add, smul_smul, Pi.zero_apply] at ha0 ha1
    have ha1v := (mul_eq_zero.mp ((smul_eq_zero.mp ha0).resolve_right
      (hermiteSchwartzC_ne_zero 0))).resolve_right (Complex.ofReal_ne_zero.mpr hc₁)
    rw [ha1v, zero_mul, zero_smul, add_zero, smul_eq_zero] at ha1
    intro i; fin_cases i
    · exact ha1.resolve_right (hermiteSchwartzC_ne_zero 0)
    · exact ha1v
  rw [hker, ← show Set.range ![physGroundSchwartz, s₂] = {physGroundSchwartz, s₂} from by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
    finrank_span_eq_card hli, Fintype.card_fin]

private lemma ker_physUpperSchwartz_eq_bot (K : ℝ) :
    LinearMap.ker (physUpperSchwartz K).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
  have h0 := congrFun hu 0; have h1 := congrFun hu 1
  simp only [ContinuousLinearMap.coe_coe, physUpperSchwartz_zero, physUpperSchwartz_one,
    Pi.zero_apply] at h0 h1
  have hu1 : u 1 = 0 := creatSchwartzCLM_injective (by simpa using h1)
  rw [hu1, smul_zero, add_zero] at h0
  have hu0 : u 0 = 0 := creatSchwartzCLM_injective (by simpa using h0)
  exact funext fun i ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption

private lemma inner_toSpinorLp_physLowerSchwartz (K : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (physLowerSchwartz K v)) =
      inner ℂ (toSpinorLpCLM (physUpperSchwartz K u)) (toSpinorLpCLM v) := by
  refine inner_toSpinorLp_matOpCLM
    (mat2 annihSchwartzCLM 0 ((K : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) annihSchwartzCLM)
    (mat2 creatSchwartzCLM ((K : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) 0 creatSchwartzCLM) ?_ u v
  intro i j f g; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact inner_toLp_annihSchwartzCLM f g
  · simp
  · simp only [mat2_10, mat2_01, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  · exact inner_toLp_annihSchwartzCLM f g

private lemma physUpperSchwartz_comp_physLowerSchwartz (K : ℝ) :
    (physUpperSchwartz K).comp (physLowerSchwartz K) = physSymmSchwartz K := by
  ext1 u; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ContinuousLinearMap.comp_apply, physUpperSchwartz_zero, physLowerSchwartz_zero,
      physLowerSchwartz_one, physSymmSchwartz, matOpCLM_apply, Fin.sum_univ_two, mat2_00, mat2_01,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, numberSchwartzCLM_def]
    ext x; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  · simp [physSymmSchwartz, numberSchwartzCLM_def, matOpCLM_apply, Fin.sum_univ_two]

private lemma physSymmSchwartz_eq_linear_comb {δ lam K : ℝ} (hlam : lam ≠ 0)
    (hKsq : K ^ 2 = 1 + 2 * δ * K / lam) :
    physSymmSchwartz K = excitationNumberSchwartzOp +
      ((K / lam : ℝ) : ℂ) • (jcSchwartzOp (δ : ℂ) (lam : ℂ) - excitationNumberSchwartzOp +
        (δ : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) := by
  have hKsqC : (K : ℂ) ^ 2 = 1 + 2 * (δ : ℂ) * (K : ℂ) / (lam : ℂ) := by exact_mod_cast hKsq
  have hKlam : ((K / lam : ℝ) : ℂ) * (lam : ℂ) = (K : ℂ) := by
    exact_mod_cast div_mul_cancel₀ K hlam
  ext1 u; refine funext fun i ↦ ?_; ext x; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [physSymmSchwartz, matOpCLM_apply, Fin.sum_univ_two, mat2_00, mat2_01, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, excitationNumberSchwartzOp_apply_zero,
      jcSchwartzOp_apply_zero, sub_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      antiNumberSchwartzCLM_eq_numberSchwartzCLM_add_one, smul_eq_mul, Complex.ofReal_div]
    rw [hKsqC]; field_simp [Complex.ofReal_ne_zero.mpr hlam]; ring
  · simp only [physSymmSchwartz, matOpCLM_apply, Fin.sum_univ_two, mat2_10, mat2_11, smul_apply,
      add_apply, sub_apply, ContinuousLinearMap.id_apply, excitationNumberSchwartzOp_apply_one,
      jcSchwartzOp_apply_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (creatSchwartzCLM (u 0) x) * hKlam.symm

private lemma jcSchwartzOp_comm_physSymmSchwartz {δ lam d' : ℝ}
    (hK : lam ≠ 0 → ((δ - d') / lam) ^ 2 = 1 + 2 * δ * ((δ - d') / lam) / lam) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (physSymmSchwartz ((δ - d') / lam)) =
      (physSymmSchwartz ((δ - d') / lam)).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) := by
  by_cases hlam : lam = 0
  · subst hlam; ext1 u; refine funext fun i ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [physSymmSchwartz, matOpCLM_apply, Fin.sum_univ_two,
        antiNumberSchwartzCLM_eq_numberSchwartzCLM_add_one]
  · rw [physSymmSchwartz_eq_linear_comb hlam (hK hlam)]
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      jcSchwartzOp_comm_excitationNumber (δ : ℂ) (lam : ℂ)]

private lemma inner_toSpinorLp_physSymmSchwartz (K : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (physSymmSchwartz K v)) =
      inner ℂ (toSpinorLpCLM (physSymmSchwartz K u)) (toSpinorLpCLM v) := by
  rw [← physUpperSchwartz_comp_physLowerSchwartz K]; simp only [ContinuousLinearMap.comp_apply]
  rw [← inner_conj_symm (toSpinorLpCLM u),
    ← inner_toSpinorLp_physLowerSchwartz K (physLowerSchwartz K v) u, inner_conj_symm,
    inner_toSpinorLp_physLowerSchwartz]

private lemma physLower_comp_jc_schwartz {δ lam d' : ℝ} (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) :
    (physLowerSchwartz ((δ - d') / lam)).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (physPartnerSchwartzOp d' lam).comp (physLowerSchwartz ((δ - d') / lam)) := by
  ext1 u; refine toSpinorSmoothTopCLM_injective ?_
  simpa only [ContinuousLinearMap.comp_apply, toSpinorSmoothTopCLM_physLowerSchwartz,
    toSpinorSmoothTopCLM_jcSchwartzOp, toSpinorSmoothTopCLM_physPartnerSchwartzOp] using
    congrArg (fun T : SpinorSmooth ⊤ →L[ℂ] SpinorSmooth ⊤ ↦ T (toSpinorSmoothTopCLM u))
      (physLowerSmooth_comp_jcSmoothOp ⊤ hlam hd')

private lemma jc_comp_physUpper_schwartz {δ lam d' : ℝ} (hlam : lam ≠ 0)
    (hd' : d' ^ 2 = δ ^ 2 + lam ^ 2) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (physUpperSchwartz ((δ - d') / lam)) =
      (physUpperSchwartz ((δ - d') / lam)).comp (physPartnerSchwartzOp d' lam) := by
  ext1 u; refine toSpinorSmoothTopCLM_injective ?_
  simpa only [ContinuousLinearMap.comp_apply, toSpinorSmoothTopCLM_jcSchwartzOp,
    toSpinorSmoothTopCLM_physUpperSchwartz, toSpinorSmoothTopCLM_physPartnerSchwartzOp] using
    congrArg (fun T : SpinorSmooth ⊤ →L[ℂ] SpinorSmooth ⊤ ↦ T (toSpinorSmoothTopCLM u))
      (jcSmoothOp_comp_physUpperSmooth ⊤ hlam hd')

end ParametricFamily

/-! ### 2. First Option: Physical Seeds `Ψ₀⁻` and `Ψ₁⁺` (Eqs. (5.19)–(5.26)) -/

section Option1

/-- First physical-seed triangular coupling constant `K₃ = (δ - √(δ² + λ²)) / λ`. -/
def physK3 (δ lam : ℝ) : ℝ := (δ - Real.sqrt (δ ^ 2 + lam ^ 2)) / lam
theorem physK3_def (δ lam : ℝ) : physK3 δ lam = (δ - Real.sqrt (δ ^ 2 + lam ^ 2)) / lam := rfl
/-- Defining product identity `K₃ λ = δ - √(δ² + λ²)` for `λ ≠ 0`. -/
theorem physK3_mul_lam (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physK3 δ lam * lam = δ - Real.sqrt (δ ^ 2 + lam ^ 2) := div_mul_cancel₀ _ hlam
/-- The coupling constant `physK3 δ lam` is nonzero for `λ ≠ 0`. -/
theorem physK3_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) : physK3 δ lam ≠ 0 :=
  div_ne_zero (sub_sqrt_sq_add_sq_neg δ hlam).ne hlam

/-- Positive-detuning physical-seed partner `\widetilde H_JC^{(-1)} = H_JC(√(δ² + λ²), λ) + I`. -/
def physPartner3SchwartzOp (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physPartnerSchwartzOp (Real.sqrt (δ ^ 2 + lam ^ 2)) lam
theorem physPartner3SchwartzOp_def (δ lam : ℝ) : physPartner3SchwartzOp δ lam =
    jcSchwartzOp (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) (lam : ℂ) +
      ContinuousLinearMap.id ℂ SpinorSchwartz := rfl
@[simp, grind =] theorem physPartner3SchwartzOp_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    physPartner3SchwartzOp δ lam u 0 = antiNumberSchwartzCLM (u 0) +
      (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) • u 0 + (lam : ℂ) • annihSchwartzCLM (u 1) + u 0 := by
  simp [physPartner3SchwartzOp, physPartnerSchwartzOp]
@[simp, grind =] theorem physPartner3SchwartzOp_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    physPartner3SchwartzOp δ lam u 1 = (lam : ℂ) • creatSchwartzCLM (u 0) +
      (numberSchwartzCLM (u 1) - (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) • u 1) + u 1 := by
  simp [physPartner3SchwartzOp, physPartnerSchwartzOp]
/-- Explicit `2 × 2` operator-matrix form of `\widetilde H_JC^{(-1)}` on `SpinorSchwartz`. -/
theorem physPartner3SchwartzOp_eq_matOpCLM (δ lam : ℝ) : physPartner3SchwartzOp δ lam = matOpCLM
    (mat2 (antiNumberSchwartzCLM +
        ((1 + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      ((lam : ℂ) • annihSchwartzCLM) ((lam : ℂ) • creatSchwartzCLM) (numberSchwartzCLM +
        ((1 - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) :=
  physPartnerSchwartzOp_eq_matOpCLM_gen _ lam
/-- Positive-detuning partner Hamiltonian `\widetilde H_JC^{(-1)}` on `SpinorSmooth Ω`. -/
def physPartner3SmoothOp (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  physPartnerSmoothOp Ω (Real.sqrt (δ ^ 2 + lam ^ 2)) lam
theorem physPartner3SmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) : physPartner3SmoothOp Ω δ lam =
    jcSmoothOp Ω (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) (lam : ℂ) +
      ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := rfl
@[simp] theorem toSpinorSmoothTopCLM_physPartner3SchwartzOp (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (physPartner3SchwartzOp δ lam u) =
      physPartner3SmoothOp ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_physPartnerSchwartzOp _ lam u
/-- Lower-triangular intertwining operator `L₃ = (a⁻, 0; K₃, a⁻)` on `SpinorSchwartz`. -/
def physIntertwiner3Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physLowerSchwartz (physK3 δ lam)
theorem physIntertwiner3Schwartz_def (δ lam : ℝ) : physIntertwiner3Schwartz δ lam = matOpCLM
    (mat2 annihSchwartzCLM 0 ((physK3 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      annihSchwartzCLM) := rfl
@[simp, grind =] theorem physIntertwiner3Schwartz_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    physIntertwiner3Schwartz δ lam u 0 = annihSchwartzCLM (u 0) := physLowerSchwartz_zero _ u
@[simp, grind =] theorem physIntertwiner3Schwartz_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    physIntertwiner3Schwartz δ lam u 1 = (physK3 δ lam : ℂ) • u 0 + annihSchwartzCLM (u 1) :=
  physLowerSchwartz_one _ u
/-- Lower-triangular intertwining operator `L₃ = (a⁻, 0; K₃, a⁻)` on `SpinorSmooth Ω`. -/
def physIntertwiner3Smooth (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  physLowerSmooth Ω (physK3 δ lam)
theorem physIntertwiner3Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) : physIntertwiner3Smooth Ω δ lam =
    matOpCLM (mat2 (annihSmoothCLM Ω) 0
      ((physK3 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) (annihSmoothCLM Ω)) := rfl
@[simp] theorem toSpinorSmoothTopCLM_physIntertwiner3Schwartz (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (physIntertwiner3Schwartz δ lam u) =
      physIntertwiner3Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_physLowerSchwartz _ u
/-- Formal adjoint intertwining operator `L₃⁺ = (a⁺, K₃; 0, a⁺)` on `SpinorSchwartz`. -/
def physAdjointIntertwiner3Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physUpperSchwartz (physK3 δ lam)
theorem physAdjointIntertwiner3Schwartz_def (δ lam : ℝ) : physAdjointIntertwiner3Schwartz δ lam =
    matOpCLM (mat2 creatSchwartzCLM ((physK3 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) 0
      creatSchwartzCLM) := rfl
@[simp, grind =] theorem physAdjointIntertwiner3Schwartz_apply_zero (δ lam : ℝ)
    (u : SpinorSchwartz) : physAdjointIntertwiner3Schwartz δ lam u 0 =
      creatSchwartzCLM (u 0) + (physK3 δ lam : ℂ) • u 1 := physUpperSchwartz_zero _ u
@[simp, grind =] theorem physAdjointIntertwiner3Schwartz_apply_one (δ lam : ℝ)
    (u : SpinorSchwartz) : physAdjointIntertwiner3Schwartz δ lam u 1 = creatSchwartzCLM (u 1) :=
  physUpperSchwartz_one _ u
/-- Formal adjoint intertwining operator `L₃⁺ = (a⁺, K₃; 0, a⁺)` on `SpinorSmooth Ω`. -/
def physAdjointIntertwiner3Smooth (Ω : Opens ℝ) (δ lam : ℝ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω := physUpperSmooth Ω (physK3 δ lam)
theorem physAdjointIntertwiner3Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) :
    physAdjointIntertwiner3Smooth Ω δ lam = matOpCLM (mat2 (creatSmoothCLM Ω)
      ((physK3 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) 0 (creatSmoothCLM Ω)) := rfl
@[simp] theorem toSpinorSmoothTopCLM_physAdjointIntertwiner3Schwartz (δ lam : ℝ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (physAdjointIntertwiner3Schwartz δ lam u) =
      physAdjointIntertwiner3Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_physUpperSchwartz _ u
/-- Physical seed matrix `M₃ = (Ψ₀⁻, Ψ₁⁺)` in `SmoothMat2 ⊤`. -/
def physSeedMat3 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) := mat2 (physGroundSmooth 0)
  (physStateSmooth δ lam 0 true 0) (physGroundSmooth 1) (physStateSmooth δ lam 0 true 1)
theorem physSeedMat3_def (δ lam : ℝ) : physSeedMat3 δ lam = mat2 (physGroundSmooth 0)
    (physStateSmooth δ lam 0 true 0) (physGroundSmooth 1) (physStateSmooth δ lam 0 true 1) := rfl
private lemma physSeedMat3_eq_mat2 (δ lam : ℝ) : physSeedMat3 δ lam = mat2 0
    (((δ + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • hermiteSmooth 0)
    (hermiteSmooth 0) ((lam : ℂ) • hermiteSmooth 1) := by
  rw [physSeedMat3_def]; apply mat2_ext <;> simp
/-- For every `δ : ℝ` and nonzero `λ ≠ 0`, `det M₃(x) ≠ 0` everywhere on `ℝ`. -/
theorem physSeedMat3_det_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : (⊤ : Opens ℝ)) :
    ((physSeedMat3 δ lam).det) x ≠ 0 := by
  rw [physSeedMat3_eq_mat2]
  exact physSeedMat_det_ne_zero δ lam _ (add_sqrt_sq_add_sq_pos δ hlam).ne' x
/-- Explicit superpotential `W₃ = (-x, 0; -√2 K₃, -x)` associated with `(Ψ₀⁻, Ψ₁⁺)`. -/
def physSuperpotential3 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (-coordSmooth ⊤) 0
    (SmoothMap.const (-((Real.sqrt 2 : ℂ) * (physK3 δ lam : ℂ)))) (-coordSmooth ⊤)
/-- `darbouxSuperpotential` evaluated on `physSeedMat3` equals `physSuperpotential3`. -/
theorem darbouxSuperpotential_physSeedMat3 (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    darbouxSuperpotential ⊤ (physSeedMat3 δ lam) (physSeedMat3_det_ne_zero δ hlam) =
      physSuperpotential3 δ lam :=
  darbouxSuperpotential_physSeedMat δ lam _ hlam (Real.sq_sqrt (by positivity))
    (physSeedMat3 δ lam) (physSeedMat3_eq_mat2 δ lam) (physSeedMat3_det_ne_zero δ hlam)
/-- Matrix Darboux intertwining `L₃ M₃ = 0` and `L₃ H_JC(δ, λ) = \widetilde H_JC^{(-1)} L₃`
on `SpinorSmooth ⊤`. -/
theorem phys3_darboux_intertwine (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    opActMat (physIntertwiner3Smooth ⊤ δ lam) (physSeedMat3 δ lam) = 0 ∧
      (physIntertwiner3Smooth ⊤ δ lam).comp (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) =
        (physPartner3SmoothOp ⊤ δ lam).comp (physIntertwiner3Smooth ⊤ δ lam) :=
  phys_darboux_intertwine_gen δ lam (Real.sqrt (δ ^ 2 + lam ^ 2)) hlam
    (Real.sq_sqrt (by positivity)) (physSeedMat3 δ lam) (physSeedMat3_eq_mat2 δ lam)
    (funext fun j ↦ by fin_cases j <;> rfl) true (funext fun j ↦ by fin_cases j <;> rfl) rfl
    (physSeedMat3_det_ne_zero δ hlam)
/-- `L₃ H_JC(δ, λ) = \widetilde H_JC^{(-1)} L₃` on `SpinorSmooth Ω` for every open `Ω ⊆ ℝ`. -/
theorem physIntertwiner3Smooth_comp_jcSmoothOp (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (physIntertwiner3Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
      (physPartner3SmoothOp Ω δ lam).comp (physIntertwiner3Smooth Ω δ lam) :=
  physLowerSmooth_comp_jcSmoothOp Ω hlam (Real.sq_sqrt (by positivity))
/-- `L₃ H_JC(δ, λ) = \widetilde H_JC^{(-1)} L₃` on `SpinorSchwartz`. -/
theorem physIntertwiner3Schwartz_comp_jcSchwartzOp (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (physIntertwiner3Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (physPartner3SchwartzOp δ lam).comp (physIntertwiner3Schwartz δ lam) :=
  physLower_comp_jc_schwartz hlam (Real.sq_sqrt (by positivity))
/-- Conjugate intertwining `H_JC(δ, λ) L₃⁺ = L₃⁺ \widetilde H_JC^{(-1)}` on `SpinorSmooth Ω`. -/
theorem jcSmoothOp_comp_physAdjointIntertwiner3Smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)).comp (physAdjointIntertwiner3Smooth Ω δ lam) =
      (physAdjointIntertwiner3Smooth Ω δ lam).comp (physPartner3SmoothOp Ω δ lam) :=
  jcSmoothOp_comp_physUpperSmooth Ω hlam (Real.sq_sqrt (by positivity))
/-- Conjugate intertwining `H_JC(δ, λ) L₃⁺ = L₃⁺ \widetilde H_JC^{(-1)}` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comp_physAdjointIntertwiner3Schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (physAdjointIntertwiner3Schwartz δ lam) =
      (physAdjointIntertwiner3Schwartz δ lam).comp (physPartner3SchwartzOp δ lam) :=
  jc_comp_physUpper_schwartz hlam (Real.sq_sqrt (by positivity))
/-- Ground-state energy `\widetildeε₀ = 1 - √(δ² + λ²)` of `\widetilde H_JC^{(-1)}`. -/
def physPartner3GroundEnergy (δ lam : ℝ) : ℝ := 1 - Real.sqrt (δ ^ 2 + lam ^ 2)
theorem physPartner3GroundEnergy_def (δ lam : ℝ) :
    physPartner3GroundEnergy δ lam = 1 - Real.sqrt (δ ^ 2 + lam ^ 2) := rfl
/-- The ground energy of `\widetilde H_JC^{(-1)}` equals the initial excited energy `ε₁⁻`. -/
theorem physPartner3GroundEnergy_eq_physEnergy (δ lam : ℝ) :
    physPartner3GroundEnergy δ lam = physEnergy δ lam 0 false := by
  rw [physPartner3GroundEnergy_def, physEnergy_def]; simp [sub_eq_add_neg]
/-- Ground-state spinor `\widetildeΨ₀ = (0, ψ₀)^T` of `\widetilde H_JC^{(-1)}`. -/
def physPartner3GroundSchwartz : SpinorSchwartz := spinorVec 0 (hermiteSchwartzC 0)
theorem physPartner3GroundSchwartz_def :
    physPartner3GroundSchwartz = spinorVec 0 (hermiteSchwartzC 0) := rfl
@[simp, grind =] theorem physPartner3GroundSchwartz_zero : physPartner3GroundSchwartz 0 = 0 := rfl
@[simp, grind =]
theorem physPartner3GroundSchwartz_one : physPartner3GroundSchwartz 1 = hermiteSchwartzC 0 := rfl
/-- The ground-state spinor `physPartner3GroundSchwartz` is nonzero. -/
theorem physPartner3GroundSchwartz_ne_zero : physPartner3GroundSchwartz ≠ 0 := by
  rw [physPartner3GroundSchwartz_def, ← physGroundSchwartz_def]; exact physGroundSchwartz_ne_zero
/-- Ground-state eigenvalue equation for `\widetilde H_JC^{(-1)}` on `\widetildeΨ₀`. -/
@[simp, grind =] theorem physPartner3SchwartzOp_physPartner3GroundSchwartz (δ lam : ℝ) :
    physPartner3SchwartzOp δ lam physPartner3GroundSchwartz =
      (physPartner3GroundEnergy δ lam : ℂ) • physPartner3GroundSchwartz :=
  physPartnerSchwartzOp_ground _ lam _
    (by rw [physPartner3GroundEnergy_def, physGroundEnergy_def]; ring)
/-- Partner excited energies `\widetildeε_{k+1}^± = (k + 2) ± √(δ² + (k + 2) λ²)`. -/
def physPartner3Energy (δ lam : ℝ) (k : ℕ) (plus : Bool) : ℝ :=
  ((k + 2 : ℕ) : ℝ) + (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2)
theorem physPartner3Energy_def (δ lam : ℝ) (k : ℕ) (plus : Bool) : physPartner3Energy δ lam k plus =
    ((k + 2 : ℕ) : ℝ) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) := rfl
/-- Shifted energy identity `physPartner3Energy δ lam k plus = physEnergy δ lam (k + 1) plus`. -/
theorem physPartner3Energy_eq_physEnergy (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner3Energy δ lam k plus = physEnergy δ lam (k + 1) plus := by
  rw [physPartner3Energy_def, physEnergy_def]
/-- Excited eigenstates `\widetildeΨ_{k+1}^±` of `\widetilde H_JC^{(-1)}` in `SpinorSchwartz`. -/
def physPartner3StateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec ((Real.sqrt (δ ^ 2 + lam ^ 2) + (if plus then 1 else -1) *
      Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1))
theorem physPartner3StateSchwartz_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner3StateSchwartz δ lam k plus = spinorVec
      ((Real.sqrt (δ ^ 2 + lam ^ 2) + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1)) := rfl
@[simp, grind =] theorem physPartner3StateSchwartz_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner3StateSchwartz δ lam k plus 0 = ((Real.sqrt (δ ^ 2 + lam ^ 2) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℝ) : ℂ) •
      hermiteSchwartzC k := rfl
@[simp, grind =] theorem physPartner3StateSchwartz_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner3StateSchwartz δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC (k + 1) := rfl
/-- Identification of `physPartner3StateSchwartz` with `physStateSchwartz` at `√(δ² + λ²)`. -/
theorem physPartner3StateSchwartz_eq_physStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner3StateSchwartz δ lam k plus =
      physStateSchwartz (Real.sqrt (δ ^ 2 + lam ^ 2)) lam k plus := by
  have hr := rad_partner_eq (Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + lam ^ 2)) k
  push_cast at hr; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases plus <;> simp [hr]
  · simp
/-- Every excited state `physPartner3StateSchwartz` is nonzero for `λ ≠ 0`. -/
theorem physPartner3StateSchwartz_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ)
    (plus : Bool) : physPartner3StateSchwartz δ lam k plus ≠ 0 := by
  rw [physPartner3StateSchwartz_eq_physStateSchwartz]; exact physStateSchwartz_ne_zero _ hlam k plus
/-- Excited eigenvalue equation
`\widetilde H_JC^{(-1)} \widetildeΨ_{k+1}^± = \widetildeε_{k+1}^± • \widetildeΨ_{k+1}^±`. -/
@[simp, grind =] theorem physPartner3SchwartzOp_physPartner3StateSchwartz (δ lam : ℝ) (k : ℕ)
    (plus : Bool) : physPartner3SchwartzOp δ lam (physPartner3StateSchwartz δ lam k plus) =
      (physPartner3Energy δ lam k plus : ℂ) • physPartner3StateSchwartz δ lam k plus := by
  rw [physPartner3SchwartzOp, physPartner3StateSchwartz_eq_physStateSchwartz]
  exact physPartnerSchwartzOp_state _ lam _ k plus (by
    rw [physPartner3Energy_def, physEnergy_def, rad_partner_eq (Real.sq_sqrt (by positivity)) k]
    push_cast; ring)

/-- The intertwiner `L₃` annihilates the initial ground state `Ψ₀⁻` on `SpinorSchwartz`. -/
@[simp] theorem physIntertwiner3Schwartz_physGroundSchwartz (δ lam : ℝ) :
    physIntertwiner3Schwartz δ lam physGroundSchwartz = 0 :=
  physLowerSchwartz_physGround (physK3 δ lam)

/-- The intertwiner `L₃` annihilates the seed excited state `Ψ₁⁺` for `λ ≠ 0`. -/
theorem physIntertwiner3Schwartz_physStateSchwartz_zero_true (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physIntertwiner3Schwartz δ lam (physStateSchwartz δ lam 0 true) = 0 := by
  rw [physStateSchwartz_zero_true]
  exact physLowerSchwartz_seed_null hlam (Real.sq_sqrt (by positivity))

/-- Action of `L₃` mapping `Ψ₁⁻` onto `(-2 √(δ² + λ²) K₃) • \widetildeΨ₀`. -/
theorem physIntertwiner3Schwartz_physStateSchwartz_zero_false (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physIntertwiner3Schwartz δ lam (physStateSchwartz δ lam 0 false) =
      ((-2 * Real.sqrt (δ ^ 2 + lam ^ 2) * physK3 δ lam : ℝ) : ℂ) •
        physPartner3GroundSchwartz := by
  rw [physStateSchwartz_zero_false, physPartner3GroundSchwartz_def]
  exact physLowerSchwartz_seed_other hlam (Real.sq_sqrt (by positivity))

/-- `L₃⁺ \widetildeΨ₀ = λ⁻¹ • Ψ₁⁻` for `λ ≠ 0`. -/
theorem physAdjointIntertwiner3Schwartz_physPartner3GroundSchwartz (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) : physAdjointIntertwiner3Schwartz δ lam physPartner3GroundSchwartz =
      ((lam⁻¹ : ℝ) : ℂ) • physStateSchwartz δ lam 0 false := by
  rw [physStateSchwartz_zero_false, physPartner3GroundSchwartz_def]
  exact physUpperSchwartz_ground hlam

/-- Forward action of `L₃` mapping `Ψ_{k+2}^±` onto a nonzero multiple of `\widetildeΨ_{k+1}^±`. -/
theorem physIntertwiner3Schwartz_physStateSchwartz_succ (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (k : ℕ) (plus : Bool) :
    let s : ℝ := if plus then 1 else -1
    let r : ℝ := Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2)
    physIntertwiner3Schwartz δ lam (physStateSchwartz δ lam (k + 1) plus) =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ + s * r) /
          (Real.sqrt (δ ^ 2 + lam ^ 2) + s * r) : ℝ) : ℂ) •
        physPartner3StateSchwartz δ lam k plus := by
  rw [physPartner3StateSchwartz_eq_physStateSchwartz]
  exact physLowerSchwartz_physState_succ hlam (Real.sq_sqrt (by positivity)) k plus

/-- Adjoint action of `L₃⁺` mapping `\widetildeΨ_{k+1}^±` onto a nonzero multiple of `Ψ_{k+2}^±`. -/
theorem physAdjointIntertwiner3Schwartz_physPartner3StateSchwartz (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (k : ℕ) (plus : Bool) :
    physAdjointIntertwiner3Schwartz δ lam (physPartner3StateSchwartz δ lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • physStateSchwartz δ lam (k + 1) plus := by
  rw [physPartner3StateSchwartz_eq_physStateSchwartz]
  exact physUpperSchwartz_physPartnerState hlam (Real.sq_sqrt (by positivity)) k plus

private lemma physK3_add_lam_eq (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physK3 δ lam * (δ + Real.sqrt (δ ^ 2 + lam ^ 2)) + lam = 0 := by
  rw [physK3_def, physK_mul_add hlam (Real.sq_sqrt (by positivity))]; ring

/-- Exact kernel characterization `ker(L₃) = span {Ψ₀⁻, Ψ₁⁺}` on `SpinorSchwartz` for `λ ≠ 0`. -/
theorem mem_ker_physIntertwiner3Schwartz_iff (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (u : SpinorSchwartz) : physIntertwiner3Schwartz δ lam u = 0 ↔
      u ∈ Submodule.span ℂ {physGroundSchwartz, physStateSchwartz δ lam 0 true} := by
  rw [physStateSchwartz_zero_true]
  exact mem_ker_physLowerSchwartz_iff (physK3 δ lam) (δ + Real.sqrt (δ ^ 2 + lam ^ 2)) lam
    (add_sqrt_sq_add_sq_pos δ hlam).ne' (physK3_add_lam_eq δ hlam) u

/-- `dim ker(L₃) = 2` on `SpinorSchwartz` for `λ ≠ 0` (two lost levels). -/
theorem finrank_ker_physIntertwiner3Schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (physIntertwiner3Schwartz δ lam).toLinearMap) = 2 :=
  finrank_ker_physLowerSchwartz (physK3 δ lam) (δ + Real.sqrt (δ ^ 2 + lam ^ 2)) lam
    (add_sqrt_sq_add_sq_pos δ hlam).ne' (physK3_add_lam_eq δ hlam)

/-- `L₃⁺` is injective on `SpinorSchwartz`: `ker(L₃⁺) = ⊥`. -/
theorem ker_physAdjointIntertwiner3Schwartz_eq_bot (δ lam : ℝ) :
    LinearMap.ker (physAdjointIntertwiner3Schwartz δ lam).toLinearMap = ⊥ :=
  ker_physUpperSchwartz_eq_bot (physK3 δ lam)

/-- True `L²(ℝ; ℂ)²` formal adjointness between `L₃` and `L₃⁺` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_physIntertwiner3 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (physIntertwiner3Schwartz δ lam v)) =
      inner ℂ (toSpinorLpCLM (physAdjointIntertwiner3Schwartz δ lam u)) (toSpinorLpCLM v) :=
  inner_toSpinorLp_physLowerSchwartz (physK3 δ lam) u v

/-- Conserved symmetry operator `S₃ = (a⁺a⁻ + K₃², K₃ a⁻; K₃ a⁺, a⁺a⁻)` on `SpinorSchwartz`. -/
def physSymmetry3SchwartzOp (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physSymmSchwartz (physK3 δ lam)
theorem physSymmetry3SchwartzOp_def (δ lam : ℝ) : physSymmetry3SchwartzOp δ lam = matOpCLM (mat2
    (numberSchwartzCLM + (physK3 δ lam ^ 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    ((physK3 δ lam : ℂ) • annihSchwartzCLM) ((physK3 δ lam : ℂ) • creatSchwartzCLM)
    numberSchwartzCLM) := rfl
@[simp, grind =] theorem physSymmetry3SchwartzOp_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    physSymmetry3SchwartzOp δ lam u 0 = numberSchwartzCLM (u 0) +
      (physK3 δ lam ^ 2 : ℂ) • u 0 + (physK3 δ lam : ℂ) • annihSchwartzCLM (u 1) := by
  rw [physSymmetry3SchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]; simp
@[simp, grind =] theorem physSymmetry3SchwartzOp_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    physSymmetry3SchwartzOp δ lam u 1 =
      (physK3 δ lam : ℂ) • creatSchwartzCLM (u 0) + numberSchwartzCLM (u 1) := by
  rw [physSymmetry3SchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]; simp

/-- Factorization `L₃⁺ L₃ = S₃` on `SpinorSchwartz`. -/
theorem physAdjointIntertwiner3Schwartz_comp_physIntertwiner3Schwartz (δ lam : ℝ) :
    (physAdjointIntertwiner3Schwartz δ lam).comp (physIntertwiner3Schwartz δ lam) =
      physSymmetry3SchwartzOp δ lam := physUpperSchwartz_comp_physLowerSchwartz (physK3 δ lam)

/-- Linear decomposition `S₃ = N_e + (K₃ / λ)(H_JC - N_e + δ)` on `SpinorSchwartz` for `λ ≠ 0`. -/
theorem physSymmetry3SchwartzOp_eq_linear_comb (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physSymmetry3SchwartzOp δ lam = excitationNumberSchwartzOp +
      ((physK3 δ lam / lam : ℝ) : ℂ) • (jcSchwartzOp (δ : ℂ) (lam : ℂ) -
        excitationNumberSchwartzOp + (δ : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) :=
  physSymmSchwartz_eq_linear_comb hlam (physK_sq_eq hlam (Real.sq_sqrt (by positivity)))

/-- Conservation law `[H_JC, S₃] = 0` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comm_physSymmetry3 (δ lam : ℝ) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (physSymmetry3SchwartzOp δ lam) =
      (physSymmetry3SchwartzOp δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) :=
  jcSchwartzOp_comm_physSymmSchwartz (fun hlam ↦ physK_sq_eq hlam (Real.sq_sqrt (by positivity)))

/-- `L²(ℝ; ℂ)²` formal self-adjointness of `S₃` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_physSymmetry3 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (physSymmetry3SchwartzOp δ lam v)) =
      inner ℂ (toSpinorLpCLM (physSymmetry3SchwartzOp δ lam u)) (toSpinorLpCLM v) :=
  inner_toSpinorLp_physSymmSchwartz (physK3 δ lam) u v

end Option1

/-! ### 3. Second Option: Physical Seeds `Ψ₀⁻` and `Ψ₁⁻` (Eqs. (5.27)–(5.34)) & Erratum 3 -/

section Option2

/-- Second physical-seed triangular coupling constant `K₄ = (δ + √(δ² + λ²)) / λ`. -/
def physK4 (δ lam : ℝ) : ℝ := (δ + Real.sqrt (δ ^ 2 + lam ^ 2)) / lam
theorem physK4_def (δ lam : ℝ) : physK4 δ lam = (δ + Real.sqrt (δ ^ 2 + lam ^ 2)) / lam := rfl
/-- Defining product identity `K₄ λ = δ + √(δ² + λ²)` for `λ ≠ 0`. -/
theorem physK4_mul_lam (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physK4 δ lam * lam = δ + Real.sqrt (δ ^ 2 + lam ^ 2) := div_mul_cancel₀ _ hlam
/-- The coupling constant `physK4 δ lam` is nonzero for `λ ≠ 0`. -/
theorem physK4_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) : physK4 δ lam ≠ 0 :=
  div_ne_zero (add_sqrt_sq_add_sq_pos δ hlam).ne' hlam
private lemma physK4_eq_sub_neg (δ lam : ℝ) :
    physK4 δ lam = (δ - -Real.sqrt (δ ^ 2 + lam ^ 2)) / lam := by rw [physK4_def, sub_neg_eq_add]
private lemma phys_neg_rad_sq (δ lam : ℝ) :
    (-Real.sqrt (δ ^ 2 + lam ^ 2)) ^ 2 = δ ^ 2 + lam ^ 2 := by
  rw [neg_sq]; exact Real.sq_sqrt (by positivity)

/-- Negative-detuning physical-seed partner `\widetilde H_aJC^{(-1)} = H_JC(-√(δ² + λ²), λ) + I`. -/
def physPartner4SchwartzOp (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physPartnerSchwartzOp (-Real.sqrt (δ ^ 2 + lam ^ 2)) lam
theorem physPartner4SchwartzOp_def (δ lam : ℝ) : physPartner4SchwartzOp δ lam =
    jcSchwartzOp (-Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) (lam : ℂ) +
      ContinuousLinearMap.id ℂ SpinorSchwartz := by
  rw [physPartner4SchwartzOp, physPartnerSchwartzOp, Complex.ofReal_neg]
@[simp, grind =] theorem physPartner4SchwartzOp_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    physPartner4SchwartzOp δ lam u 0 = antiNumberSchwartzCLM (u 0) +
      (-Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) • u 0 + (lam : ℂ) • annihSchwartzCLM (u 1) + u 0 := by
  rw [physPartner4SchwartzOp_def]; simp
@[simp, grind =] theorem physPartner4SchwartzOp_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    physPartner4SchwartzOp δ lam u 1 = (lam : ℂ) • creatSchwartzCLM (u 0) +
      (numberSchwartzCLM (u 1) - (-Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) • u 1) + u 1 := by
  rw [physPartner4SchwartzOp_def]; simp
/-- Explicit `2 × 2` operator-matrix form of `\widetilde H_aJC^{(-1)}` on `SpinorSchwartz`. -/
theorem physPartner4SchwartzOp_eq_matOpCLM (δ lam : ℝ) : physPartner4SchwartzOp δ lam = matOpCLM
    (mat2 (antiNumberSchwartzCLM +
        ((1 - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      ((lam : ℂ) • annihSchwartzCLM) ((lam : ℂ) • creatSchwartzCLM)
      (numberSchwartzCLM +
        ((1 + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  rw [physPartner4SchwartzOp]; simpa [sub_eq_add_neg] using
    physPartnerSchwartzOp_eq_matOpCLM_gen (-Real.sqrt (δ ^ 2 + lam ^ 2)) lam
/-- Unitary `σ_y`-equivalence: `σ_y (H_aJC(√(δ² + λ²), λ) + I) σ_y = \widetilde H_aJC^{(-1)}`. -/
theorem sigmaY_conj_ajcSchwartzOp_add_one (δ lam : ℝ) :
    let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
    (S.comp (ajcSchwartzOp (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) (lam : ℂ) +
        ContinuousLinearMap.id ℂ SpinorSchwartz)).comp S = physPartner4SchwartzOp δ lam := by
  intro S; have hS2 : S.comp S = ContinuousLinearMap.id ℂ SpinorSchwartz := by
    rw [show S = matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY) from rfl,
      matOpCLM_mul, ← liftConstMatOp_mul, sigmaY_sq, liftConstMatOp_one, matOpCLM_one]
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_id,
    sigmaY_conj_ajcSchwartzOp, hS2, physPartner4SchwartzOp_def]
/-- Negative-detuning partner Hamiltonian `\widetilde H_aJC^{(-1)}` on `SpinorSmooth Ω`. -/
def physPartner4SmoothOp (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  physPartnerSmoothOp Ω (-Real.sqrt (δ ^ 2 + lam ^ 2)) lam
theorem physPartner4SmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) : physPartner4SmoothOp Ω δ lam =
    jcSmoothOp Ω (-Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) (lam : ℂ) +
      ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by
  rw [physPartner4SmoothOp, physPartnerSmoothOp, Complex.ofReal_neg]
@[simp] theorem toSpinorSmoothTopCLM_physPartner4SchwartzOp (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (physPartner4SchwartzOp δ lam u) =
      physPartner4SmoothOp ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_physPartnerSchwartzOp _ lam u
/-- Lower-triangular intertwining operator `L₄ = (a⁻, 0; K₄, a⁻)` on `SpinorSchwartz`. -/
def physIntertwiner4Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physLowerSchwartz (physK4 δ lam)
theorem physIntertwiner4Schwartz_def (δ lam : ℝ) : physIntertwiner4Schwartz δ lam = matOpCLM
    (mat2 annihSchwartzCLM 0 ((physK4 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      annihSchwartzCLM) := rfl
@[simp, grind =] theorem physIntertwiner4Schwartz_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    physIntertwiner4Schwartz δ lam u 0 = annihSchwartzCLM (u 0) := physLowerSchwartz_zero _ u
@[simp, grind =] theorem physIntertwiner4Schwartz_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    physIntertwiner4Schwartz δ lam u 1 = (physK4 δ lam : ℂ) • u 0 + annihSchwartzCLM (u 1) :=
  physLowerSchwartz_one _ u
/-- Lower-triangular intertwining operator `L₄ = (a⁻, 0; K₄, a⁻)` on `SpinorSmooth Ω`. -/
def physIntertwiner4Smooth (Ω : Opens ℝ) (δ lam : ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  physLowerSmooth Ω (physK4 δ lam)
theorem physIntertwiner4Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) : physIntertwiner4Smooth Ω δ lam =
    matOpCLM (mat2 (annihSmoothCLM Ω) 0
      ((physK4 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) (annihSmoothCLM Ω)) := rfl
@[simp] theorem toSpinorSmoothTopCLM_physIntertwiner4Schwartz (δ lam : ℝ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (physIntertwiner4Schwartz δ lam u) =
      physIntertwiner4Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_physLowerSchwartz _ u
/-- Formal adjoint intertwining operator `L₄⁺ = (a⁺, K₄; 0, a⁺)` on `SpinorSchwartz`. -/
def physAdjointIntertwiner4Schwartz (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physUpperSchwartz (physK4 δ lam)
theorem physAdjointIntertwiner4Schwartz_def (δ lam : ℝ) : physAdjointIntertwiner4Schwartz δ lam =
    matOpCLM (mat2 creatSchwartzCLM ((physK4 δ lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) 0
      creatSchwartzCLM) := rfl
@[simp, grind =] theorem physAdjointIntertwiner4Schwartz_apply_zero (δ lam : ℝ)
    (u : SpinorSchwartz) : physAdjointIntertwiner4Schwartz δ lam u 0 =
      creatSchwartzCLM (u 0) + (physK4 δ lam : ℂ) • u 1 := physUpperSchwartz_zero _ u
@[simp, grind =] theorem physAdjointIntertwiner4Schwartz_apply_one (δ lam : ℝ)
    (u : SpinorSchwartz) : physAdjointIntertwiner4Schwartz δ lam u 1 = creatSchwartzCLM (u 1) :=
  physUpperSchwartz_one _ u
/-- Formal adjoint intertwining operator `L₄⁺ = (a⁺, K₄; 0, a⁺)` on `SpinorSmooth Ω`. -/
def physAdjointIntertwiner4Smooth (Ω : Opens ℝ) (δ lam : ℝ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω := physUpperSmooth Ω (physK4 δ lam)
theorem physAdjointIntertwiner4Smooth_def (Ω : Opens ℝ) (δ lam : ℝ) :
    physAdjointIntertwiner4Smooth Ω δ lam = matOpCLM (mat2 (creatSmoothCLM Ω)
      ((physK4 δ lam : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) 0 (creatSmoothCLM Ω)) := rfl
@[simp] theorem toSpinorSmoothTopCLM_physAdjointIntertwiner4Schwartz (δ lam : ℝ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (physAdjointIntertwiner4Schwartz δ lam u) =
      physAdjointIntertwiner4Smooth ⊤ δ lam (toSpinorSmoothTopCLM u) :=
  toSpinorSmoothTopCLM_physUpperSchwartz _ u
/-- Physical seed matrix `M₄ = (Ψ₀⁻, Ψ₁⁻)` in `SmoothMat2 ⊤`. -/
def physSeedMat4 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) := mat2 (physGroundSmooth 0)
  (physStateSmooth δ lam 0 false 0) (physGroundSmooth 1) (physStateSmooth δ lam 0 false 1)
theorem physSeedMat4_def (δ lam : ℝ) : physSeedMat4 δ lam = mat2 (physGroundSmooth 0)
    (physStateSmooth δ lam 0 false 0) (physGroundSmooth 1) (physStateSmooth δ lam 0 false 1) := rfl
private lemma physSeedMat4_eq_mat2 (δ lam : ℝ) : physSeedMat4 δ lam = mat2 0
    (((δ + -Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • hermiteSmooth 0)
    (hermiteSmooth 0) ((lam : ℂ) • hermiteSmooth 1) := by
  rw [physSeedMat4_def]; apply mat2_ext <;> simp
/-- For every `δ : ℝ` and nonzero `λ ≠ 0`, `det M₄(x) ≠ 0` everywhere on `ℝ`. -/
theorem physSeedMat4_det_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : (⊤ : Opens ℝ)) :
    ((physSeedMat4 δ lam).det) x ≠ 0 := by
  rw [physSeedMat4_eq_mat2]
  exact physSeedMat_det_ne_zero δ lam _ (sub_sqrt_sq_add_sq_neg δ hlam).ne x
/-- Explicit superpotential `W₄ = (-x, 0; -√2 K₄, -x)` associated with `(Ψ₀⁻, Ψ₁⁻)`. -/
def physSuperpotential4 (δ lam : ℝ) : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (-coordSmooth ⊤) 0
    (SmoothMap.const (-((Real.sqrt 2 : ℂ) * (physK4 δ lam : ℂ)))) (-coordSmooth ⊤)
/-- `darbouxSuperpotential` evaluated on `physSeedMat4` equals `physSuperpotential4`. -/
theorem darbouxSuperpotential_physSeedMat4 (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    darbouxSuperpotential ⊤ (physSeedMat4 δ lam) (physSeedMat4_det_ne_zero δ hlam) =
      physSuperpotential4 δ lam := by
  rw [physSuperpotential4, physK4_eq_sub_neg]
  exact darbouxSuperpotential_physSeedMat δ lam _ hlam (phys_neg_rad_sq δ lam)
    (physSeedMat4 δ lam) (physSeedMat4_eq_mat2 δ lam) (physSeedMat4_det_ne_zero δ hlam)
/-- Matrix Darboux intertwining `L₄ M₄ = 0` and `L₄ H_JC(δ, λ) = \widetilde H_aJC^{(-1)} L₄`
on `SpinorSmooth ⊤`. -/
theorem phys4_darboux_intertwine (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    opActMat (physIntertwiner4Smooth ⊤ δ lam) (physSeedMat4 δ lam) = 0 ∧
      (physIntertwiner4Smooth ⊤ δ lam).comp (jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ)) =
        (physPartner4SmoothOp ⊤ δ lam).comp (physIntertwiner4Smooth ⊤ δ lam) := by
  rw [physIntertwiner4Smooth, physK4_eq_sub_neg]
  exact phys_darboux_intertwine_gen δ lam (-Real.sqrt (δ ^ 2 + lam ^ 2)) hlam
    (phys_neg_rad_sq δ lam) (physSeedMat4 δ lam) (physSeedMat4_eq_mat2 δ lam)
    (funext fun j ↦ by fin_cases j <;> rfl) false (funext fun j ↦ by fin_cases j <;> rfl) rfl
    (physSeedMat4_det_ne_zero δ hlam)
/-- `L₄ H_JC(δ, λ) = \widetilde H_aJC^{(-1)} L₄` on `SpinorSmooth Ω` for every open `Ω ⊆ ℝ`. -/
theorem physIntertwiner4Smooth_comp_jcSmoothOp (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (physIntertwiner4Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
      (physPartner4SmoothOp Ω δ lam).comp (physIntertwiner4Smooth Ω δ lam) := by
  rw [physIntertwiner4Smooth, physK4_eq_sub_neg]
  exact physLowerSmooth_comp_jcSmoothOp Ω hlam (phys_neg_rad_sq δ lam)
/-- `L₄ H_JC(δ, λ) = \widetilde H_aJC^{(-1)} L₄` on `SpinorSchwartz`. -/
theorem physIntertwiner4Schwartz_comp_jcSchwartzOp (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (physIntertwiner4Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (physPartner4SchwartzOp δ lam).comp (physIntertwiner4Schwartz δ lam) := by
  rw [physIntertwiner4Schwartz, physK4_eq_sub_neg]
  exact physLower_comp_jc_schwartz hlam (phys_neg_rad_sq δ lam)
/-- Conjugate intertwining `H_JC(δ, λ) L₄⁺ = L₄⁺ \widetilde H_aJC^{(-1)}` on `SpinorSmooth Ω`. -/
theorem jcSmoothOp_comp_physAdjointIntertwiner4Smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)).comp (physAdjointIntertwiner4Smooth Ω δ lam) =
      (physAdjointIntertwiner4Smooth Ω δ lam).comp (physPartner4SmoothOp Ω δ lam) := by
  rw [physAdjointIntertwiner4Smooth, physK4_eq_sub_neg]
  exact jcSmoothOp_comp_physUpperSmooth Ω hlam (phys_neg_rad_sq δ lam)
/-- Conjugate intertwining `H_JC(δ, λ) L₄⁺ = L₄⁺ \widetilde H_aJC^{(-1)}` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comp_physAdjointIntertwiner4Schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (physAdjointIntertwiner4Schwartz δ lam) =
      (physAdjointIntertwiner4Schwartz δ lam).comp (physPartner4SchwartzOp δ lam) := by
  rw [physAdjointIntertwiner4Schwartz, physK4_eq_sub_neg]
  exact jc_comp_physUpper_schwartz hlam (phys_neg_rad_sq δ lam)
/-- Ground-state energy `\widetildeε₀ = 1 + √(δ² + λ²)` of `\widetilde H_aJC^{(-1)}`. -/
def physPartner4GroundEnergy (δ lam : ℝ) : ℝ := 1 + Real.sqrt (δ ^ 2 + lam ^ 2)
theorem physPartner4GroundEnergy_def (δ lam : ℝ) :
    physPartner4GroundEnergy δ lam = 1 + Real.sqrt (δ ^ 2 + lam ^ 2) := rfl
/-- The ground energy of `\widetilde H_aJC^{(-1)}` equals the initial excited energy `ε₁⁺`. -/
theorem physPartner4GroundEnergy_eq_physEnergy (δ lam : ℝ) :
    physPartner4GroundEnergy δ lam = physEnergy δ lam 0 true := by
  rw [physPartner4GroundEnergy_def, physEnergy_def]; simp
/-- Ground-state spinor `\widetildeΨ₀ = (0, ψ₀)^T` of `\widetilde H_aJC^{(-1)}`. -/
def physPartner4GroundSchwartz : SpinorSchwartz := spinorVec 0 (hermiteSchwartzC 0)
theorem physPartner4GroundSchwartz_def :
    physPartner4GroundSchwartz = spinorVec 0 (hermiteSchwartzC 0) := rfl
@[simp, grind =] theorem physPartner4GroundSchwartz_zero : physPartner4GroundSchwartz 0 = 0 := rfl
@[simp, grind =]
theorem physPartner4GroundSchwartz_one : physPartner4GroundSchwartz 1 = hermiteSchwartzC 0 := rfl
/-- The ground-state spinor `physPartner4GroundSchwartz` is nonzero. -/
theorem physPartner4GroundSchwartz_ne_zero : physPartner4GroundSchwartz ≠ 0 := by
  rw [physPartner4GroundSchwartz_def, ← physGroundSchwartz_def]; exact physGroundSchwartz_ne_zero
/-- Ground-state eigenvalue equation for `\widetilde H_aJC^{(-1)}` on `\widetildeΨ₀`. -/
@[simp, grind =] theorem physPartner4SchwartzOp_physPartner4GroundSchwartz (δ lam : ℝ) :
    physPartner4SchwartzOp δ lam physPartner4GroundSchwartz =
      (physPartner4GroundEnergy δ lam : ℂ) • physPartner4GroundSchwartz :=
  physPartnerSchwartzOp_ground _ lam _
    (by rw [physPartner4GroundEnergy_def, physGroundEnergy_def]; ring)
/-- Excited energies `\widetildeε_{k+1}^±` of `\widetilde H_aJC^{(-1)}`. -/
def physPartner4Energy (δ lam : ℝ) (k : ℕ) (plus : Bool) : ℝ :=
  ((k + 2 : ℕ) : ℝ) + (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2)
theorem physPartner4Energy_def (δ lam : ℝ) (k : ℕ) (plus : Bool) : physPartner4Energy δ lam k plus =
    ((k + 2 : ℕ) : ℝ) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) := rfl
/-- Shifted energy identity `physPartner4Energy δ lam k plus = physEnergy δ lam (k + 1) plus`. -/
theorem physPartner4Energy_eq_physEnergy (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner4Energy δ lam k plus = physEnergy δ lam (k + 1) plus := by
  rw [physPartner4Energy_def, physEnergy_def]
/-- Excited eigenstates `\widetildeΨ_{k+1}^±` of `\widetilde H_aJC^{(-1)}` in `SpinorSchwartz`. -/
def physPartner4StateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec ((-Real.sqrt (δ ^ 2 + lam ^ 2) + (if plus then 1 else -1) *
      Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1))
theorem physPartner4StateSchwartz_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner4StateSchwartz δ lam k plus = spinorVec
      ((-Real.sqrt (δ ^ 2 + lam ^ 2) + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1)) := rfl
@[simp, grind =] theorem physPartner4StateSchwartz_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner4StateSchwartz δ lam k plus 0 = ((-Real.sqrt (δ ^ 2 + lam ^ 2) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℝ) : ℂ) •
      hermiteSchwartzC k := rfl
@[simp, grind =] theorem physPartner4StateSchwartz_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner4StateSchwartz δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC (k + 1) := rfl
/-- Identification of `physPartner4StateSchwartz` with `physStateSchwartz` at `-√(δ² + λ²)`. -/
theorem physPartner4StateSchwartz_eq_physStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner4StateSchwartz δ lam k plus =
      physStateSchwartz (-Real.sqrt (δ ^ 2 + lam ^ 2)) lam k plus := by
  have hr := rad_partner_eq (Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + lam ^ 2)) k
  push_cast at hr; refine funext fun i ↦ ?_; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases plus <;> simp [hr]
  · simp
/-- Every excited state `physPartner4StateSchwartz` is nonzero for `λ ≠ 0`. -/
theorem physPartner4StateSchwartz_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ)
    (plus : Bool) : physPartner4StateSchwartz δ lam k plus ≠ 0 := by
  rw [physPartner4StateSchwartz_eq_physStateSchwartz]; exact physStateSchwartz_ne_zero _ hlam k plus
/-- Excited eigenvalue equation
`\widetilde H_aJC^{(-1)} \widetildeΨ_{k+1}^± = \widetildeε_{k+1}^± • \widetildeΨ_{k+1}^±`. -/
@[simp, grind =] theorem physPartner4SchwartzOp_physPartner4StateSchwartz (δ lam : ℝ) (k : ℕ)
    (plus : Bool) : physPartner4SchwartzOp δ lam (physPartner4StateSchwartz δ lam k plus) =
      (physPartner4Energy δ lam k plus : ℂ) • physPartner4StateSchwartz δ lam k plus := by
  rw [physPartner4SchwartzOp, physPartner4StateSchwartz_eq_physStateSchwartz]
  exact physPartnerSchwartzOp_state _ lam _ k plus (by
    rw [physPartner4Energy_def, physEnergy_def, rad_partner_eq (phys_neg_rad_sq δ lam) k]
    push_cast; ring)
/-- Complex-branch spinor ansatz `((-s ± √(δ² + (k + 2)λ²)) ψ_k, √(k + 1) λ ψ_{k+1})^T`. -/
def physPartner4BranchStateSchwartz (s : ℂ) (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec ((-s + (if plus then (1 : ℂ) else -1) *
      (Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℂ)) • hermiteSchwartzC k)
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1))
@[simp, grind =] theorem physPartner4BranchStateSchwartz_zero (s : ℂ) (δ lam : ℝ) (k : ℕ)
    (plus : Bool) : physPartner4BranchStateSchwartz s δ lam k plus 0 = (-s +
      (if plus then (1 : ℂ) else -1) * (Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) : ℂ)) •
      hermiteSchwartzC k := rfl
@[simp, grind =] theorem physPartner4BranchStateSchwartz_one (s : ℂ) (δ lam : ℝ) (k : ℕ)
    (plus : Bool) : physPartner4BranchStateSchwartz s δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC (k + 1) := rfl
/-- Spinor ansatz carrying the real-radical term `-√(δ² - λ²)` in the upper component. -/
def physPartner4PrintedStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  physPartner4BranchStateSchwartz (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) δ lam k plus
theorem physPartner4PrintedStateSchwartz_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physPartner4PrintedStateSchwartz δ lam k plus =
      physPartner4BranchStateSchwartz (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) δ lam k plus := rfl
private lemma physPartner4Branch_not_eigen {s : ℂ} {δ lam : ℝ} (hlam : lam ≠ 0) (k : ℕ)
    (plus : Bool) (hne : (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) ≠ s) :
    physPartner4SchwartzOp δ lam (physPartner4BranchStateSchwartz s δ lam k plus) ≠
      (physPartner4Energy δ lam k plus : ℂ) • physPartner4BranchStateSchwartz s δ lam k plus := by
  intro h; have h1 := congrFun (sub_eq_zero.mpr h) 1
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, physPartner4SchwartzOp_apply_one,
    physPartner4BranchStateSchwartz_zero, physPartner4BranchStateSchwartz_one,
    physPartner4Energy_def, map_smul, creatSchwartzCLM_hermiteSchwartzC,
    numberSchwartzCLM_hermiteSchwartzC, smul_smul, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by
      push_cast; ring] at h1
  rw [← sub_smul, ← add_smul, ← add_smul, ← sub_smul] at h1
  have hcoeff := (smul_eq_zero.mp h1).resolve_right (hermiteSchwartzC_ne_zero (k + 1))
  have heq : ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) *
      ((Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) - s) = 0 := by
    rw [← hcoeff]; cases plus <;> simp <;> ring
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hlam))))
/-- For every `δ : ℝ`, `λ ≠ 0`, `k : ℕ`, and `plus : Bool`, the spinor carrying `-√(δ² - λ²)`
fails the eigenvalue equation of `\widetilde H_aJC^{(-1)}`. -/
theorem erratum_eq530_partner_eigenstate (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ)
    (plus : Bool) : physPartner4SchwartzOp δ lam (physPartner4PrintedStateSchwartz δ lam k plus) ≠
      (physPartner4Energy δ lam k plus : ℂ) •
        physPartner4PrintedStateSchwartz δ lam k plus := by
  rw [physPartner4PrintedStateSchwartz_def]; refine physPartner4Branch_not_eigen hlam k plus ?_
  intro heq; have hreal := Complex.ofReal_injective heq
  have hlt : Real.sqrt (δ ^ 2 - lam ^ 2) < Real.sqrt (δ ^ 2 + lam ^ 2) := by
    by_cases hnonneg : 0 ≤ δ ^ 2 - lam ^ 2
    · exact Real.sqrt_lt_sqrt hnonneg (by linarith [sq_pos_of_ne_zero hlam])
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnonneg)]
      exact Real.sqrt_pos.mpr (by linarith [sq_nonneg δ, sq_pos_of_ne_zero hlam])
  exact hlt.ne' hreal
/-- For every `δ : ℝ`, `λ ≠ 0`, `k : ℕ`, `plus : Bool`, and `s : ℂ` with `s² = δ² - λ²`,
`physPartner4BranchStateSchwartz` fails the eigenvalue equation of `\widetilde H_aJC^{(-1)}`. -/
theorem erratum_eq530_partner_eigenstate_complex (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ)
    (plus : Bool) {s : ℂ} (hs : s ^ 2 = (δ : ℂ) ^ 2 - (lam : ℂ) ^ 2) :
    physPartner4SchwartzOp δ lam (physPartner4BranchStateSchwartz s δ lam k plus) ≠
      (physPartner4Energy δ lam k plus : ℂ) • physPartner4BranchStateSchwartz s δ lam k plus := by
  refine physPartner4Branch_not_eigen hlam k plus ?_; intro heq
  have hsq : (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) ^ 2 = s ^ 2 := congrArg (· ^ 2) heq
  have hr2 : (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) ^ 2 = (δ : ℂ) ^ 2 + (lam : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity)
  rw [hr2, hs] at hsq
  exact hlam (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hsq / 2)))
/-- The intertwiner `L₄` annihilates the initial ground state `Ψ₀⁻` on `SpinorSchwartz`. -/
@[simp] theorem physIntertwiner4Schwartz_physGroundSchwartz (δ lam : ℝ) :
    physIntertwiner4Schwartz δ lam physGroundSchwartz = 0 :=
  physLowerSchwartz_physGround (physK4 δ lam)
/-- The intertwiner `L₄` annihilates the seed excited state `Ψ₁⁻` for `λ ≠ 0`. -/
theorem physIntertwiner4Schwartz_physStateSchwartz_zero_false (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physIntertwiner4Schwartz δ lam (physStateSchwartz δ lam 0 false) = 0 := by
  rw [physStateSchwartz_zero_false, physIntertwiner4Schwartz, physK4_eq_sub_neg,
    sub_eq_add_neg δ (Real.sqrt (δ ^ 2 + lam ^ 2))]
  exact physLowerSchwartz_seed_null hlam (phys_neg_rad_sq δ lam)
/-- Action of `L₄` mapping `Ψ₁⁺` onto `(2 √(δ² + λ²) K₄) • \widetildeΨ₀`. -/
theorem physIntertwiner4Schwartz_physStateSchwartz_zero_true (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physIntertwiner4Schwartz δ lam (physStateSchwartz δ lam 0 true) =
      ((2 * Real.sqrt (δ ^ 2 + lam ^ 2) * physK4 δ lam : ℝ) : ℂ) •
        physPartner4GroundSchwartz := by
  rw [physStateSchwartz_zero_true, physIntertwiner4Schwartz, physK4_eq_sub_neg,
    physPartner4GroundSchwartz_def, ← sub_neg_eq_add δ (Real.sqrt (δ ^ 2 + lam ^ 2))]
  simpa only [neg_mul, mul_neg, neg_neg] using
    physLowerSchwartz_seed_other hlam (phys_neg_rad_sq δ lam)
/-- `L₄⁺ \widetildeΨ₀ = λ⁻¹ • Ψ₁⁺` for `λ ≠ 0`. -/
theorem physAdjointIntertwiner4Schwartz_physPartner4GroundSchwartz (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) : physAdjointIntertwiner4Schwartz δ lam physPartner4GroundSchwartz =
      ((lam⁻¹ : ℝ) : ℂ) • physStateSchwartz δ lam 0 true := by
  rw [physStateSchwartz_zero_true, physAdjointIntertwiner4Schwartz, physK4_eq_sub_neg,
    physPartner4GroundSchwartz_def, ← sub_neg_eq_add δ (Real.sqrt (δ ^ 2 + lam ^ 2))]
  exact physUpperSchwartz_ground hlam
/-- Forward action of `L₄` mapping `Ψ_{k+2}^±` onto a nonzero multiple of `\widetildeΨ_{k+1}^±`. -/
theorem physIntertwiner4Schwartz_physStateSchwartz_succ (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (k : ℕ) (plus : Bool) :
    let s : ℝ := if plus then 1 else -1
    let r : ℝ := Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2)
    physIntertwiner4Schwartz δ lam (physStateSchwartz δ lam (k + 1) plus) =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * (δ + s * r) /
          (-Real.sqrt (δ ^ 2 + lam ^ 2) + s * r) : ℝ) : ℂ) •
        physPartner4StateSchwartz δ lam k plus := by
  rw [physIntertwiner4Schwartz, physK4_eq_sub_neg, physPartner4StateSchwartz_eq_physStateSchwartz]
  exact physLowerSchwartz_physState_succ hlam (phys_neg_rad_sq δ lam) k plus
/-- Adjoint action of `L₄⁺` mapping `\widetildeΨ_{k+1}^±` onto a nonzero multiple of `Ψ_{k+2}^±`. -/
theorem physAdjointIntertwiner4Schwartz_physPartner4StateSchwartz (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (k : ℕ) (plus : Bool) :
    physAdjointIntertwiner4Schwartz δ lam (physPartner4StateSchwartz δ lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • physStateSchwartz δ lam (k + 1) plus := by
  rw [physAdjointIntertwiner4Schwartz, physK4_eq_sub_neg,
    physPartner4StateSchwartz_eq_physStateSchwartz]
  exact physUpperSchwartz_physPartnerState hlam (phys_neg_rad_sq δ lam) k plus
private lemma physK4_add_lam_eq (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physK4 δ lam * (δ - Real.sqrt (δ ^ 2 + lam ^ 2)) + lam = 0 := by
  have hm := physK_mul_add hlam (phys_neg_rad_sq δ lam)
  rw [sub_neg_eq_add, ← sub_eq_add_neg] at hm; rw [physK4_def, hm]; ring
/-- Exact kernel characterization `ker(L₄) = span {Ψ₀⁻, Ψ₁⁻}` on `SpinorSchwartz` for `λ ≠ 0`. -/
theorem mem_ker_physIntertwiner4Schwartz_iff (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (u : SpinorSchwartz) : physIntertwiner4Schwartz δ lam u = 0 ↔
      u ∈ Submodule.span ℂ {physGroundSchwartz, physStateSchwartz δ lam 0 false} := by
  rw [physStateSchwartz_zero_false]
  exact mem_ker_physLowerSchwartz_iff (physK4 δ lam) (δ - Real.sqrt (δ ^ 2 + lam ^ 2)) lam
    (sub_sqrt_sq_add_sq_neg δ hlam).ne (physK4_add_lam_eq δ hlam) u
/-- `dim ker(L₄) = 2` on `SpinorSchwartz` for `λ ≠ 0` (two lost levels). -/
theorem finrank_ker_physIntertwiner4Schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (physIntertwiner4Schwartz δ lam).toLinearMap) = 2 :=
  finrank_ker_physLowerSchwartz (physK4 δ lam) (δ - Real.sqrt (δ ^ 2 + lam ^ 2)) lam
    (sub_sqrt_sq_add_sq_neg δ hlam).ne (physK4_add_lam_eq δ hlam)
/-- `L₄⁺` is injective on `SpinorSchwartz`: `ker(L₄⁺) = ⊥`. -/
theorem ker_physAdjointIntertwiner4Schwartz_eq_bot (δ lam : ℝ) :
    LinearMap.ker (physAdjointIntertwiner4Schwartz δ lam).toLinearMap = ⊥ :=
  ker_physUpperSchwartz_eq_bot (physK4 δ lam)
/-- True `L²(ℝ; ℂ)²` formal adjointness between `L₄` and `L₄⁺` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_physIntertwiner4 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (physIntertwiner4Schwartz δ lam v)) =
      inner ℂ (toSpinorLpCLM (physAdjointIntertwiner4Schwartz δ lam u)) (toSpinorLpCLM v) :=
  inner_toSpinorLp_physLowerSchwartz (physK4 δ lam) u v
/-- Conserved symmetry operator `S₄ = (a⁺a⁻ + K₄², K₄ a⁻; K₄ a⁺, a⁺a⁻)` on `SpinorSchwartz`. -/
def physSymmetry4SchwartzOp (δ lam : ℝ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  physSymmSchwartz (physK4 δ lam)
theorem physSymmetry4SchwartzOp_def (δ lam : ℝ) : physSymmetry4SchwartzOp δ lam = matOpCLM (mat2
    (numberSchwartzCLM + (physK4 δ lam ^ 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    ((physK4 δ lam : ℂ) • annihSchwartzCLM) ((physK4 δ lam : ℂ) • creatSchwartzCLM)
    numberSchwartzCLM) := rfl
@[simp, grind =] theorem physSymmetry4SchwartzOp_apply_zero (δ lam : ℝ) (u : SpinorSchwartz) :
    physSymmetry4SchwartzOp δ lam u 0 = numberSchwartzCLM (u 0) +
      (physK4 δ lam ^ 2 : ℂ) • u 0 + (physK4 δ lam : ℂ) • annihSchwartzCLM (u 1) := by
  rw [physSymmetry4SchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]; simp
@[simp, grind =] theorem physSymmetry4SchwartzOp_apply_one (δ lam : ℝ) (u : SpinorSchwartz) :
    physSymmetry4SchwartzOp δ lam u 1 =
      (physK4 δ lam : ℂ) • creatSchwartzCLM (u 0) + numberSchwartzCLM (u 1) := by
  rw [physSymmetry4SchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]; simp
/-- Factorization `L₄⁺ L₄ = S₄` on `SpinorSchwartz`. -/
theorem physAdjointIntertwiner4Schwartz_comp_physIntertwiner4Schwartz (δ lam : ℝ) :
    (physAdjointIntertwiner4Schwartz δ lam).comp (physIntertwiner4Schwartz δ lam) =
      physSymmetry4SchwartzOp δ lam := physUpperSchwartz_comp_physLowerSchwartz (physK4 δ lam)
/-- Linear decomposition `S₄ = N_e + (K₄ / λ)(H_JC - N_e + δ)` on `SpinorSchwartz` for `λ ≠ 0`. -/
theorem physSymmetry4SchwartzOp_eq_linear_comb (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    physSymmetry4SchwartzOp δ lam = excitationNumberSchwartzOp +
      ((physK4 δ lam / lam : ℝ) : ℂ) • (jcSchwartzOp (δ : ℂ) (lam : ℂ) -
        excitationNumberSchwartzOp + (δ : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) := by
  rw [physSymmetry4SchwartzOp, physK4_eq_sub_neg]
  exact physSymmSchwartz_eq_linear_comb hlam (physK_sq_eq hlam (phys_neg_rad_sq δ lam))
/-- Conservation law `[H_JC, S₄] = 0` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comm_physSymmetry4 (δ lam : ℝ) :
    (jcSchwartzOp (δ : ℂ) (lam : ℂ)).comp (physSymmetry4SchwartzOp δ lam) =
      (physSymmetry4SchwartzOp δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) := by
  rw [physSymmetry4SchwartzOp, physK4_eq_sub_neg]
  exact jcSchwartzOp_comm_physSymmSchwartz (fun hlam ↦ physK_sq_eq hlam (phys_neg_rad_sq δ lam))
/-- `L²(ℝ; ℂ)²` formal self-adjointness of `S₄` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_physSymmetry4 (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (physSymmetry4SchwartzOp δ lam v)) =
      inner ℂ (toSpinorLpCLM (physSymmetry4SchwartzOp δ lam u)) (toSpinorLpCLM v) :=
  inner_toSpinorLp_physSymmSchwartz (physK4 δ lam) u v

end Option2

/-! ### 4. Non-Vacuous Benchmark Check at `(δ = 3, λ = 1.25)` (Fig. 3) -/

section Benchmark

/-- Concrete benchmark at `(δ = 3, λ = 5/4)` verifying coupling constants, partner ground energies,
nonzero seed determinants and states, two-dimensional kernels, and the `-√(δ² - λ²)` disproof. -/
theorem physPartners_benchmark_3_fiveFourths :
    let δ : ℝ := 3; let lam : ℝ := 1.25
    physK3 δ lam = -(1 / 5 : ℝ) ∧ physK4 δ lam = 5 ∧
      physPartner3GroundEnergy δ lam = -(9 / 4 : ℝ) ∧
      physPartner4GroundEnergy δ lam = (17 / 4 : ℝ) ∧
      (physSeedMat3 δ lam).det ⟨0, Set.mem_univ 0⟩ ≠ 0 ∧
      (physSeedMat4 δ lam).det ⟨0, Set.mem_univ 0⟩ ≠ 0 ∧
      physPartner3StateSchwartz δ lam 0 true ≠ 0 ∧
      physPartner4StateSchwartz δ lam 0 true ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (physIntertwiner3Schwartz δ lam).toLinearMap) = 2 ∧
      Module.finrank ℂ (LinearMap.ker (physIntertwiner4Schwartz δ lam).toLinearMap) = 2 ∧
      physPartner4SchwartzOp δ lam (physPartner4StateSchwartz δ lam 0 true) =
        (physPartner4Energy δ lam 0 true : ℂ) • physPartner4StateSchwartz δ lam 0 true ∧
      physPartner4SchwartzOp δ lam (physPartner4PrintedStateSchwartz δ lam 0 true) ≠
        (physPartner4Energy δ lam 0 true : ℂ) •
          physPartner4PrintedStateSchwartz δ lam 0 true := by
  intro δ lam; have hlam : lam ≠ 0 := by norm_num [lam]
  have hsqrt : Real.sqrt (δ ^ 2 + lam ^ 2) = (13 / 4 : ℝ) := by
    rw [show δ ^ 2 + lam ^ 2 = (13 / 4 : ℝ) ^ 2 by norm_num [δ, lam], Real.sqrt_sq (by norm_num)]
  exact ⟨by rw [physK3_def, hsqrt]; norm_num [δ, lam], by rw [physK4_def, hsqrt]; norm_num [δ, lam],
    by rw [physPartner3GroundEnergy_def, hsqrt]; norm_num,
    by rw [physPartner4GroundEnergy_def, hsqrt]; norm_num,
    physSeedMat3_det_ne_zero δ hlam _, physSeedMat4_det_ne_zero δ hlam _,
    physPartner3StateSchwartz_ne_zero δ hlam 0 true,
    physPartner4StateSchwartz_ne_zero δ hlam 0 true,
    finrank_ker_physIntertwiner3Schwartz δ hlam, finrank_ker_physIntertwiner4Schwartz δ hlam,
    physPartner4SchwartzOp_physPartner4StateSchwartz δ lam 0 true,
    erratum_eq530_partner_eigenstate δ hlam 0 true⟩

end Benchmark

end Papers.arxiv_2504_19943
