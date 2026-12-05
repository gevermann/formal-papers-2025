module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Projectivization
public import Papers.arxiv_2503_10182.ConeVal

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Rpow

/-!
# Coamoeba Formula, Homothety Lifts, and Asymptotic Phase Tropicalization

This module proves the explicit formula for the spherical coamoeba map $\varkappa^\circ$, the
equivariance identities $R_h \circ \varkappa = \varkappa \circ \tilde{R}_h$ and
$\varkappa^\circ \circ \tilde{R}_h = \varkappa^\circ$ for lifted homotheties on $PSL_2(\mathbb{C})$,
and the asymptotic phase tropicalization limit for $2 \times 2$ matrix families $A(t) = t^\alpha B +
o(t^\alpha)$ as $t \to \infty$ in $\mathbb{C}P^3$.

All proofs use only standard Lean axioms.

## Main declarations

* `coamoebaMap_eq_mk_add_realInvolutionMat`: explicit projective formula
  $\varkappa^\circ([A]_{\mathbb{C}^*}) = [A + (A^{\mathrm{adj}})^*]_{\mathbb{R}^*}$ for
  $\det A = 1$.
* `amoebaMap_homothetyLift`, `coamoebaMap_homothetyLift`: compatibility of $\tilde{R}_h$ with
  $\varkappa$ and $\varkappa^\circ$.
* `tendsto_homothetyLift_inv_log_of_det_one`: for $A(t) = t^\alpha B + o(t^\alpha)$ ($B \neq 0$)
  with $\det A(t) = 1$, $\tilde{R}_{(\log t)^{-1}}([A(t)]_{\mathbb{C}^*}) \to
  [e^\alpha B + e^{-\alpha} (B^{\mathrm{adj}})^*]_{\mathbb{C}^*}$ as $t \to \infty$.
* `tendsto_homothetyLift_inv_log_of_det_zero`: for $A(t) = t^\alpha B + o(t^\alpha)$ ($B \neq 0$)
  with $\det A(t) = 0$, $\tilde{R}_{(\log t)^{-1}}([A(t)]_{\mathbb{C}^*}) \to [B]_{\mathbb{C}^*}$.

## Source correspondence

* `GokovaShkolnikovPetrov.tex`, Lemma 1 (`\label{lem_sphcoam}`, lines 120–126):
  `coamoebaMap_eq_mk_add_realInvolutionMat`.
* `GokovaShkolnikovPetrov.tex`, Section 3 (lines 137–138):
  `amoebaMap_homothetyLift`, `coamoebaMap_homothetyLift`, `homothetyLift_coneToCP3_cyl`.
* `GokovaShkolnikovPetrov.tex`, Lemma 2 (`\label{lem_tropofpoint}`, lines 147–158):
  `tendsto_homothetyLift_inv_log_of_det_one`, `tendsto_homothetyLift_inv_log_of_det_zero`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_10182

open Matrix Filter Topology
open scoped ComplexConjugate LinearAlgebra.Projectivization MatrixOrder ComplexOrder

public section

/-! ### Explicit Spherical Coamoeba Formula -/

/-- For any $2 \times 2$ complex matrix $A$, $A + (A^{\mathrm{adj}})^*$ lies in
`QuaternionSubspace`. -/
theorem add_realInvolutionMat_mem_quaternionSubspace (A : Mat2 ℂ) :
    A + realInvolutionMat A ∈ QuaternionSubspace := by
  rw [mem_quaternionSubspace_iff, realInvolutionMat_add, realInvolutionMat_realInvolutionMat,
    add_comm]

/-- If $\det A = 1$, then $A + (A^{\mathrm{adj}})^* \neq 0$. -/
theorem add_realInvolutionMat_ne_zero {A : Mat2 ℂ} (hA : A.det = 1) :
    A + realInvolutionMat A ≠ 0 := by
  intro hsum
  have hu := polarUnit_eq_of_det_one hA
  rw [hsum, smul_zero] at hu
  exact ne_zero_of_det_one (polarUnit_mem_su2 hA).2 hu

/-- For $[A]_{\mathbb{C}^*} \in PSL_2(\mathbb{C})$ with $\det A = 1$, the spherical coamoeba map
equals $[A + (A^{\mathrm{adj}})^*]_{\mathbb{R}^*} \in PSU(2)$. -/
theorem coamoebaMap_eq_mk_add_realInvolutionMat {A : Mat2 ℂ} (hA : A.det = 1) :
    coamoebaMap ⟨Projectivization.mk ℂ A (ne_zero_of_det_one hA),
      (mem_psl2Set_mk_iff _).mpr (by rw [hA]; exact one_ne_zero)⟩ =
      Projectivization.mk ℝ ⟨A + realInvolutionMat A,
        add_realInvolutionMat_mem_quaternionSubspace A⟩
        (fun h => add_realInvolutionMat_ne_zero hA (congrArg Subtype.val h)) := by
  rw [coamoebaMap_mk hA]
  apply psu2ToCP3_injective
  rw [psu2ToCP3_su2ToPSU2, psu2ToCP3_mk, Projectivization.mk_eq_mk_iff]
  have htr_pos : 0 < (A * Aᴴ).trace.re := trace_mul_conjTranspose_re_pos (ne_zero_of_det_one hA)
  let s : ℝ := Real.sqrt ((A * Aᴴ).trace.re + 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  refine ⟨Units.mk0 (s : ℂ)⁻¹ (inv_ne_zero hs_ne), ?_⟩
  change (s : ℂ)⁻¹ • (A + realInvolutionMat A) = polarUnit A
  rw [polarUnit_eq_of_det_one hA]

/-! ### Rank-$1$ Orthogonal Projectors and Radial Powers -/

private theorem rankOne_proj_identities {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1) :
    let P₁ := B * Bᴴ
    let P₂ := realInvolutionMat B * (realInvolutionMat B)ᴴ
    P₁ + P₂ = 1 ∧ P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧ P₁ * P₂ = 0 ∧ P₂ * P₁ = 0 ∧
      P₁ * B = B ∧ P₁ * realInvolutionMat B = 0 ∧
      P₂ * B = 0 ∧ P₂ * realInvolutionMat B = realInvolutionMat B := by
  intro P₁ P₂
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by simpa [Matrix.det_fin_two] using hdet
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hf : B 0 0 * star (B 0 0) + B 0 1 * star (B 0 1) +
      B 1 0 * star (B 1 0) + B 1 1 * star (B 1 1) = 1 := by
    rw [hmul, hmul, hmul, hmul]
    have hf' : ((‖B 0 0‖ ^ 2 + ‖B 0 1‖ ^ 2 + (‖B 1 0‖ ^ 2 + ‖B 1 1‖ ^ 2) : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by simpa [frobNormSq_def, Fin.sum_univ_two] using hfrob)
    push_cast at hf' ⊢
    linear_combination hf'
  have hsum : P₁ + P₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P₁, P₂, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, realInvolutionMat_eq_of_entries, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, zero_ne_one, star_neg, star_star, neg_mul, mul_neg, neg_neg]
    · linear_combination hf
    · ring
    · ring
    · linear_combination hf
  have hP1B : P₁ * B = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination B 0 0 * hf - star (B 1 1) * hd
    · linear_combination B 0 1 * hf + star (B 1 0) * hd
    · linear_combination B 1 0 * hf + star (B 0 1) * hd
    · linear_combination B 1 1 * hf - star (B 0 0) * hd
  have hP1Bc : P₁ * realInvolutionMat B = 0 := by
    dsimp only [P₁]
    rw [realInvolutionMat_def, Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
      Matrix.adjugate_mul, hdet, zero_smul, Matrix.conjTranspose_zero, Matrix.mul_zero]
  have hP2B : P₂ * B = 0 := by
    have h1 : (P₁ + P₂) * B = B := by rw [hsum, Matrix.one_mul]
    rw [Matrix.add_mul, hP1B] at h1
    simpa using h1
  have hP2Bc : P₂ * realInvolutionMat B = realInvolutionMat B := by
    have h1 : (P₁ + P₂) * realInvolutionMat B = realInvolutionMat B := by
      rw [hsum, Matrix.one_mul]
    rw [Matrix.add_mul, hP1Bc, zero_add] at h1
    exact h1
  have hP1sq : P₁ * P₁ = P₁ := by
    dsimp only [P₁]; rw [← Matrix.mul_assoc, hP1B]
  have hP1P2 : P₁ * P₂ = 0 := by
    dsimp only [P₂]; rw [← Matrix.mul_assoc, hP1Bc, Matrix.zero_mul]
  have hP2P1 : P₂ * P₁ = 0 := by
    dsimp only [P₁]; rw [← Matrix.mul_assoc, hP2B, Matrix.zero_mul]
  have hP2sq : P₂ * P₂ = P₂ := by
    dsimp only [P₂]; rw [← Matrix.mul_assoc, hP2Bc]
  exact ⟨hsum, hP1sq, hP2sq, hP1P2, hP2P1, hP1B, hP1Bc, hP2B, hP2Bc⟩

private noncomputable def radialHerm (B : Mat2 ℂ) (r : ℝ) : Mat2 ℂ :=
  Real.exp r • (B * Bᴴ) + Real.exp (-r) • (realInvolutionMat B * (realInvolutionMat B)ᴴ)

private theorem radialHerm_zero {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1) :
    radialHerm B 0 = 1 := by
  unfold radialHerm
  simp only [neg_zero, Real.exp_zero, one_smul]
  exact (rankOne_proj_identities hdet hfrob).1

private theorem radialHerm_mul {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1)
    (r₁ r₂ : ℝ) : radialHerm B r₁ * radialHerm B r₂ = radialHerm B (r₁ + r₂) := by
  obtain ⟨_, h11, h22, h12, h21, _, _, _, _⟩ := rankOne_proj_identities hdet hfrob
  unfold radialHerm
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h11, h22, h12, h21, smul_zero, add_zero, zero_add]
  rw [← Real.exp_add, ← Real.exp_add,
    show r₂ + r₁ = r₁ + r₂ by ring, show -r₂ + -r₁ = -(r₁ + r₂) by ring]

private theorem radialHerm_mul_unit {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1)
    (r : ℝ) :
    radialHerm B r * (B + realInvolutionMat B) =
      Real.exp r • B + Real.exp (-r) • realInvolutionMat B := by
  obtain ⟨_, _, _, _, _, h1B, h1Bc, h2B, h2Bc⟩ := rankOne_proj_identities hdet hfrob
  unfold radialHerm
  simp [Matrix.add_mul, Matrix.mul_add, h1B, h1Bc, h2B, h2Bc]

private theorem unit_mem_su2_of_rankOne {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1) :
    B + realInvolutionMat B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  apply mem_su2_of_mem_quaternionSubspace_of_det_one
    (add_realInvolutionMat_mem_quaternionSubspace B)
  have hd := det_exp_add_exp_neg_realInvolutionMat hdet 0
  simpa [hfrob] using hd

private theorem radialHerm_isHermitian (B : Mat2 ℂ) (r : ℝ) : (radialHerm B r).IsHermitian := by
  unfold radialHerm
  have h1 : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  have h2 : (realInvolutionMat B * (realInvolutionMat B)ᴴ).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self (realInvolutionMat B)
  have hsr : ∀ (c : ℝ) {X : Mat2 ℂ}, X.IsHermitian → (c • X).IsHermitian := fun c {X} hX => by
    rw [Matrix.IsHermitian, show c • X = (c : ℂ) • X by ext i j; simp [Complex.real_smul],
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  exact (hsr _ h1).add (hsr _ h2)

private theorem radialHerm_det_one {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1)
    (r : ℝ) : (radialHerm B r).det = 1 := by
  have hprod := congrArg Matrix.det (radialHerm_mul_unit hdet hfrob r)
  have hu_det : (B + realInvolutionMat B).det = 1 := (unit_mem_su2_of_rankOne hdet hfrob).2
  rw [Matrix.det_mul, hu_det, mul_one,
    det_exp_add_exp_neg_realInvolutionMat hdet r, hfrob, Complex.ofReal_one] at hprod
  exact hprod

private theorem radialHerm_posDef {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1)
    (r : ℝ) : (radialHerm B r).PosDef := by
  have hsq : radialHerm B r = radialHerm B (r / 2) * (radialHerm B (r / 2))ᴴ := by
    rw [(radialHerm_isHermitian B (r / 2)).eq, radialHerm_mul hdet hfrob, add_halves]
  rw [hsq]
  exact mul_conjTranspose_posDef_of_det_one (radialHerm_det_one hdet hfrob (r / 2))

open scoped Matrix.Norms.L2Operator in
private theorem exp_proj_diff_eq_radialHerm {B : Mat2 ℂ} (hdet : B.det = 0)
    (hfrob : frobNormSq B = 1) (r : ℝ) :
    let _ : NormedAlgebra ℝ (Mat2 ℂ) := Matrix.l2OpNormedAlgebraReal
    NormedSpace.exp (r • (B * Bᴴ - realInvolutionMat B * (realInvolutionMat B)ᴴ)) =
      radialHerm B r := by
  let _ : NormedAlgebra ℝ (Mat2 ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨hsum, h11, h22, h12, h21, _, _, _, _⟩ := rankOne_proj_identities hdet hfrob
  set P₁ := B * Bᴴ
  set P₂ := realInvolutionMat B * (realInvolutionMat B)ᴴ
  have hpow : ∀ n : ℕ, (r • (P₁ - P₂)) ^ n = r ^ n • P₁ + (-r) ^ n • P₂ := by
    intro n
    induction n with
    | zero => simp [hsum]
    | succ n ih =>
      rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sub, h11, h12, h21, h22, sub_zero, zero_sub,
        smul_smul, smul_smul, smul_neg, ← neg_smul, pow_succ, pow_succ, mul_neg]
  have hs : ∀ x : ℝ, Summable (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * x ^ n) := fun x => by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial x
  have hexp_real : ∀ x : ℝ, (∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ * x ^ n) = Real.exp x := fun x => by
    rw [Real.exp_eq_exp_ℝ, congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) x]
    simp [smul_eq_mul]
  have h1 := (hs r).hasSum.smul_const P₁
  have h2 := (hs (-r)).hasSum.smul_const P₂
  rw [hexp_real r] at h1
  rw [hexp_real (-r)] at h2
  have h12sum := h1.add h2
  rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Mat2 ℂ)) (r • (P₁ - P₂))]
  have hterm : (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ • (r • (P₁ - P₂)) ^ n) =
      fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹ * r ^ n) • P₁ +
        ((Nat.factorial n : ℝ)⁻¹ * (-r) ^ n) • P₂ := by
    ext n
    rw [hpow n, smul_add, smul_smul, smul_smul]
  rw [hterm]
  exact h12sum.tsum_eq

open scoped Matrix.Norms.L2Operator in
private theorem radialHerm_rpow {B : Mat2 ℂ} (hdet : B.det = 0) (hfrob : frobNormSq B = 1)
    (r h : ℝ) : (radialHerm B r) ^ h = radialHerm B (h * r) := by
  let _ : NormedAlgebra ℝ (Mat2 ℂ) := Matrix.l2OpNormedAlgebraReal
  set X : Mat2 ℂ := B * Bᴴ - realInvolutionMat B * (realInvolutionMat B)ᴴ
  have hXherm : (r • X).IsHermitian := by
    have h1 : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
    have h2 : (realInvolutionMat B * (realInvolutionMat B)ᴴ).IsHermitian :=
      Matrix.isHermitian_mul_conjTranspose_self (realInvolutionMat B)
    have hsub : X.IsHermitian := h1.sub h2
    rw [Matrix.IsHermitian, show r • X = (r : ℂ) • X by ext i j; simp [Complex.real_smul],
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hsub.eq]
  have hexp_r : NormedSpace.exp (r • X) = radialHerm B r := exp_proj_diff_eq_radialHerm hdet hfrob r
  have hlog : cfc Real.log (radialHerm B r) = r • X := by
    rw [← hexp_r, hXherm.cfc_log_exp]
  rw [(radialHerm_posDef hdet hfrob r).rpow_eq_exp_smul_cfc_log h, hlog, smul_smul,
    exp_proj_diff_eq_radialHerm hdet hfrob (h * r)]

private theorem polar_of_radialHerm_mul_unit {B : Mat2 ℂ} (hdet : B.det = 0)
    (hfrob : frobNormSq B = 1) (r : ℝ) :
    let M := Real.exp r • B + Real.exp (-r) • realInvolutionMat B
    M.det = 1 ∧ polarHerm M = radialHerm B r ∧ polarUnit M = B + realInvolutionMat B := by
  intro M
  have hM_eq : M = radialHerm B r * (B + realInvolutionMat B) :=
    (radialHerm_mul_unit hdet hfrob r).symm
  have hU_su2 := unit_mem_su2_of_rankOne hdet hfrob
  have hU_unit : (B + realInvolutionMat B) * (B + realInvolutionMat B)ᴴ = 1 := by
    have hu := Matrix.specialUnitaryGroup_le_unitaryGroup hU_su2
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hu
  have hMdet : M.det = 1 := by
    rw [det_exp_add_exp_neg_realInvolutionMat hdet r, hfrob, Complex.ofReal_one]
  have hMMstar : M * Mᴴ = radialHerm B r * radialHerm B r := by
    calc M * Mᴴ
        = radialHerm B r * ((B + realInvolutionMat B) * (B + realInvolutionMat B)ᴴ) *
            (radialHerm B r)ᴴ := by
            rw [hM_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_assoc]
      _ = radialHerm B r * radialHerm B r := by
          rw [hU_unit, Matrix.mul_one, (radialHerm_isHermitian B r).eq]
  have hPherm : polarHerm M = radialHerm B r := by
    rw [polarHerm_def, ← CFC.sqrt_eq_rpow]
    exact CFC.sqrt_unique hMMstar.symm (radialHerm_posDef hdet hfrob r).posSemidef.nonneg
  have hPunit : polarUnit M = B + realInvolutionMat B := by
    have hdetP : IsUnit (polarHerm M).det := by
      rw [hPherm, radialHerm_det_one hdet hfrob r]; exact isUnit_one
    calc polarUnit M
        = (polarHerm M)⁻¹ * M := polarUnit_def M
      _ = (polarHerm M)⁻¹ * (radialHerm B r * (B + realInvolutionMat B)) := by rw [hM_eq]
      _ = (polarHerm M)⁻¹ * (polarHerm M * (B + realInvolutionMat B)) := by rw [hPherm]
      _ = B + realInvolutionMat B := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetP, Matrix.one_mul]
  exact ⟨hMdet, hPherm, hPunit⟩

private theorem sl2_cone_decomp {M : Mat2 ℂ} (hM : M.det = 1) (hgt : 2 < frobNormSq M) :
    let t := frobNormSq M / 2
    let y := t + Real.sqrt (t ^ 2 - 1)
    let τ := Real.log y / 2
    let d := Real.exp (2 * τ) - Real.exp (-2 * τ)
    let B := d⁻¹ • (Real.exp τ • M - Real.exp (-τ) • realInvolutionMat M)
    0 < τ ∧ 0 < d ∧ B.det = 0 ∧ frobNormSq B = 1 ∧
      M = Real.exp τ • B + Real.exp (-τ) • realInvolutionMat B := by
  intro t y τ d B
  have ht : 1 < t := by dsimp [t]; linarith
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hy : 1 < y := by
    have hsq : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr ht2
    dsimp [y]; linarith
  have hτ : 0 < τ := by
    have hlog : 0 < Real.log y := Real.log_pos hy
    dsimp [τ]; linarith
  have hexp2 : Real.exp (2 * τ) = y := by
    have : 2 * τ = Real.log y := by dsimp [τ]; ring
    rw [this, Real.exp_log (by linarith)]
  have hexpm2 : Real.exp (-2 * τ) = t - Real.sqrt (t ^ 2 - 1) := by
    have hprod : y * (t - Real.sqrt (t ^ 2 - 1)) = 1 := by
      dsimp [y]
      have hsq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt ht2.le
      nlinarith
    rw [show (-2 * τ : ℝ) = -(2 * τ) by ring, Real.exp_neg, hexp2,
      inv_eq_of_mul_eq_one_right hprod]
  have hsum : Real.exp (2 * τ) + Real.exp (-2 * τ) = frobNormSq M := by
    rw [hexp2, hexpm2]; dsimp [y, t]; ring
  have hd_pos : 0 < d := by
    dsimp [d]
    have : Real.exp (-2 * τ) < Real.exp (2 * τ) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  set B₀ : Mat2 ℂ := Real.exp τ • M - Real.exp (-τ) • realInvolutionMat M
  have hB0_det : B₀.det = 0 := by
    have hdet_sub : B₀.det = ((Real.exp (2 * τ) + Real.exp (-2 * τ) - frobNormSq M : ℝ) : ℂ) := by
      have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hM
      have hdet_c : star (M 0 0) * star (M 1 1) - star (M 0 1) * star (M 1 0) = 1 := by
        simpa [mul_comm] using congrArg star hdet'
      have he1 : (Real.exp τ : ℂ) * (Real.exp τ : ℂ) = (Real.exp (2 * τ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
      have he2 : (Real.exp (-τ) : ℂ) * (Real.exp (-τ) : ℂ) = (Real.exp (-2 * τ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      have he12 : (Real.exp τ : ℂ) * (Real.exp (-τ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [B₀, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
        realInvolutionMat_eq_of_entries, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, frobNormSq_def, Fin.sum_univ_two,
        Complex.ofReal_sub, Complex.ofReal_add]
      linear_combination
        (Real.exp τ : ℂ) ^ 2 * hdet' + (Real.exp (-τ) : ℂ) ^ 2 * hdet_c + he1 + he2 -
        (M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) + M 1 0 * star (M 1 0) +
          M 1 1 * star (M 1 1)) * he12 -
        hmul (M 0 0) - hmul (M 0 1) - hmul (M 1 0) - hmul (M 1 1)
    rw [hdet_sub, hsum, sub_self, Complex.ofReal_zero]
  have hcomb0 : Real.exp τ • B₀ + Real.exp (-τ) • realInvolutionMat B₀ = d • M := by
    dsimp [B₀, d]
    rw [sub_eq_add_neg (Real.exp τ • M), realInvolutionMat_add, realInvolutionMat_neg,
      realInvolutionMat_real_smul, realInvolutionMat_real_smul,
      realInvolutionMat_realInvolutionMat]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_sub]
    have he1 : (Real.exp τ : ℂ) * (Real.exp τ : ℂ) = (Real.exp (2 * τ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
    have he2 : (Real.exp (-τ) : ℂ) * (Real.exp (-τ) : ℂ) = (Real.exp (-2 * τ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
    linear_combination M i j * he1 - M i j * he2
  have hB_smul : B = ((d⁻¹ : ℝ) : ℂ) • B₀ := by ext i j; simp [B, B₀, Complex.real_smul]
  have hB_det : B.det = 0 := by rw [hB_smul, Matrix.det_smul, Fintype.card_fin, hB0_det, mul_zero]
  have hM_eq : Real.exp τ • B + Real.exp (-τ) • realInvolutionMat B = M := by
    change Real.exp τ • (d⁻¹ • B₀) + Real.exp (-τ) • realInvolutionMat (d⁻¹ • B₀) = M
    rw [realInvolutionMat_real_smul, smul_comm (Real.exp τ) d⁻¹, smul_comm (Real.exp (-τ)) d⁻¹,
      ← smul_add, hcomb0, inv_smul_smul₀ hd_pos.ne']
  have hB_frob : frobNormSq B = 1 := by
    have hd1 := congrArg Matrix.det hM_eq
    rw [det_exp_add_exp_neg_realInvolutionMat hB_det τ, hM] at hd1
    exact_mod_cast hd1
  exact ⟨hτ, hd_pos, hB_det, hB_frob, hM_eq.symm⟩

/-! ### Action of `homothetyLift` on the Cone Picture and Equivariance -/

/-- Action of `homothetyLift h` on a cylinder point in the cone picture. -/
theorem homothetyLift_coneToCP3_cyl (h : ℝ) (α : { α : ℝ // 0 < α }) {B : Mat2 ℂ}
    (hB : B ≠ 0) (hdet : B.det = 0) :
    homothetyLift h (coneToCP3 (.cyl α (circleBundleMk B hB hdet))) =
      Projectivization.mk ℂ
        (Real.exp (h * α.1) • B + Real.exp (-(h * α.1)) • realInvolutionMat B)
        (exp_add_exp_neg_realInvolutionMat_ne_zero hB hdet (h * α.1)) := by
  let k : ℝ := Real.sqrt (frobNormSq B)
  have hfpos : 0 < frobNormSq B := frobNormSq_pos hB
  have hkpos : 0 < k := Real.sqrt_pos.mpr hfpos
  let B₁ : Mat2 ℂ := k⁻¹ • B
  have hB1_smul : B₁ = ((k⁻¹ : ℝ) : ℂ) • B := by ext i j; simp [B₁, Complex.real_smul]
  have hB1_det : B₁.det = 0 := by rw [hB1_smul, Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]
  have hB1_frob : frobNormSq B₁ = 1 := by
    rw [hB1_smul, frobNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hkpos), inv_pow, Real.sq_sqrt hfpos.le, inv_mul_cancel₀ hfpos.ne']
  obtain ⟨hMdet, hPherm, hPunit⟩ := polar_of_radialHerm_mul_unit hB1_det hB1_frob α.1
  set M := Real.exp α.1 • B₁ + Real.exp (-α.1) • realInvolutionMat B₁
  have hcone : coneToCP3 (.cyl α (circleBundleMk B hB hdet)) =
      Projectivization.mk ℂ M (ne_zero_of_det_one hMdet) := by
    rw [coneToCP3_cyl_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (k : ℂ) (Complex.ofReal_ne_zero.mpr hkpos.ne'), ?_⟩
    dsimp only [M, B₁]
    rw [realInvolutionMat_real_smul, smul_comm (Real.exp α.1) k⁻¹,
      smul_comm (Real.exp (-α.1)) k⁻¹, ← smul_add]
    ext i j
    simp only [Units.smul_def, Units.val_mk0, Matrix.smul_apply, Complex.real_smul]
    change (k : ℂ) * ((k⁻¹ : ℝ) * _) = _
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hkpos.ne'),
      one_mul]
  rw [hcone, homothetyLift_mk_of_det_one hMdet h, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((k⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (inv_ne_zero hkpos.ne')), ?_⟩
  rw [hPherm, hPunit, radialHerm_rpow hB1_det hB1_frob α.1 h,
    radialHerm_mul_unit hB1_det hB1_frob (h * α.1)]
  dsimp only [B₁]
  rw [realInvolutionMat_real_smul, smul_comm (Real.exp (h * α.1)) k⁻¹,
    smul_comm (Real.exp (-(h * α.1))) k⁻¹, ← smul_add]
  ext i j
  simp [Units.smul_def, Complex.real_smul]

open scoped Matrix.Norms.L2Operator in
private theorem one_rpow_mat2 (h : ℝ) : (1 : Mat2 ℂ) ^ h = 1 := by
  let _ : NormedAlgebra ℝ (Mat2 ℂ) := Matrix.l2OpNormedAlgebraReal
  have hlog : cfc Real.log (1 : Mat2 ℂ) = 0 := by
    have hexp0 : NormedSpace.exp (0 : Mat2 ℂ) = 1 := NormedSpace.exp_zero
    rw [← hexp0, Matrix.isHermitian_zero.cfc_log_exp]
  rw [Matrix.PosDef.one.rpow_eq_exp_smul_cfc_log h, hlog, smul_zero, NormedSpace.exp_zero]

/-- `homothetyLift h` fixes `PSU(2)` pointwise. -/
@[simp]
theorem homothetyLift_psu2ToCP3 (h : ℝ) (u : PSU2) :
    homothetyLift h (psu2ToCP3 u) = psu2ToCP3 u := by
  obtain ⟨U, rfl⟩ := su2ToPSU2_surjective u
  rw [psu2ToCP3_su2ToPSU2, homothetyLift_mk_of_det_one U.2.2 h]
  congr 1
  rw [polarHerm_of_mem_su2 U, polarUnit_of_mem_su2 U, one_rpow_mat2 h, Matrix.one_mul]

/-- Compatibility of the lifted homothety $\tilde{R}_h$ with the hyperbolic amoeba map:
$\varkappa(\tilde{R}_h(x)) = R_h(\varkappa(x))$. -/
theorem amoebaMap_homothetyLift (h : ℝ) (x : PSL2C) :
    amoebaMap ⟨homothetyLift h x.1, homothetyLift_mem_psl2Set x.2 h⟩ =
      homothety h (amoebaMap x) := by
  obtain ⟨c, hc⟩ := coneToCP3_bijective.2 x.1
  cases c with
  | base q =>
    exfalso
    have hmem := x.2
    rw [← hc, coneToCP3_base, psl2Set_def] at hmem
    exact hmem q.2
  | tip u =>
    obtain ⟨U, rfl⟩ := su2ToPSU2_surjective u
    have hUdet : (U : Mat2 ℂ).det = 1 := U.2.2
    have hx : x = ⟨Projectivization.mk ℂ U.1 (ne_zero_of_det_one hUdet),
        (mem_psl2Set_mk_iff _).mpr (by rw [hUdet]; exact one_ne_zero)⟩ := by
      apply Subtype.ext
      rw [← hc, coneToCP3_tip, psu2ToCP3_su2ToPSU2]
    have hunit : (U : Mat2 ℂ) * (U : Mat2 ℂ)ᴴ = 1 := by
      have hu := Matrix.specialUnitaryGroup_le_unitaryGroup U.2
      simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hu
    have hlift : (⟨homothetyLift h x.1, homothetyLift_mem_psl2Set x.2 h⟩ : PSL2C) = x := by
      apply Subtype.ext
      dsimp only
      rw [← hc, coneToCP3_tip, homothetyLift_psu2ToCP3]
    rw [hlift, hx, amoebaMap_mk hUdet, hunit, homothety_def, one_rpow_mat2 h]
  | cyl α s =>
    set B₀ := s.1.rep
    have hfpos : 0 < frobNormSq B₀ := frobNormSq_pos s.1.rep_ne_zero
    let k : ℝ := Real.sqrt (frobNormSq B₀)
    have hkpos : 0 < k := Real.sqrt_pos.mpr hfpos
    let B : Mat2 ℂ := k⁻¹ • B₀
    have hB_smul : B = ((k⁻¹ : ℝ) : ℂ) • B₀ := by ext i j; simp [B, Complex.real_smul]
    have hB_det : B.det = 0 := by rw [hB_smul, Matrix.det_smul, Fintype.card_fin, s.2, mul_zero]
    have hB_frob : frobNormSq B = 1 := by
      rw [hB_smul, frobNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hkpos), inv_pow, Real.sq_sqrt hfpos.le, inv_mul_cancel₀ hfpos.ne']
    obtain ⟨hMdet, hPherm, hPunit⟩ := polar_of_radialHerm_mul_unit hB_det hB_frob α.1
    obtain ⟨hMh_det, _, _⟩ := polar_of_radialHerm_mul_unit hB_det hB_frob (h * α.1)
    set M := Real.exp α.1 • B + Real.exp (-α.1) • realInvolutionMat B
    set Mh := Real.exp (h * α.1) • B + Real.exp (-(h * α.1)) • realInvolutionMat B
    have hx_mk : x.1 = Projectivization.mk ℂ M (ne_zero_of_det_one hMdet) := by
      rw [← hc, ← circleBundleMk_rep s, coneToCP3_cyl_mk, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (k : ℂ) (Complex.ofReal_ne_zero.mpr hkpos.ne'), ?_⟩
      dsimp only [M, B]
      rw [realInvolutionMat_real_smul, smul_comm (Real.exp α.1) k⁻¹,
        smul_comm (Real.exp (-α.1)) k⁻¹, ← smul_add]
      ext i j
      simp only [Units.smul_def, Units.val_mk0, Matrix.smul_apply, Complex.real_smul]
      change (k : ℂ) * ((k⁻¹ : ℝ) * _) = _
      rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hkpos.ne'),
        one_mul]
    have hx_sub : x = ⟨Projectivization.mk ℂ M (ne_zero_of_det_one hMdet),
        (mem_psl2Set_mk_iff _).mpr (by rw [hMdet]; exact one_ne_zero)⟩ := Subtype.ext hx_mk
    have hlift_sub : (⟨homothetyLift h x.1, homothetyLift_mem_psl2Set x.2 h⟩ : PSL2C) =
        ⟨Projectivization.mk ℂ Mh (ne_zero_of_det_one hMh_det),
          (mem_psl2Set_mk_iff _).mpr (by rw [hMh_det]; exact one_ne_zero)⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hx_mk, homothetyLift_mk_of_det_one hMdet h]
      congr 1
      rw [hPherm, hPunit, radialHerm_rpow hB_det hB_frob α.1 h,
        radialHerm_mul_unit hB_det hB_frob (h * α.1)]
    have hMM : ∀ r : ℝ,
        (Real.exp r • B + Real.exp (-r) • realInvolutionMat B) *
          (Real.exp r • B + Real.exp (-r) • realInvolutionMat B)ᴴ = radialHerm B (2 * r) := by
      intro r
      have hU := unit_mem_su2_of_rankOne hB_det hB_frob
      have hUu : (B + realInvolutionMat B) * (B + realInvolutionMat B)ᴴ = 1 := by
        simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using
          Matrix.specialUnitaryGroup_le_unitaryGroup hU
      rw [← radialHerm_mul_unit hB_det hB_frob r, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (B + realInvolutionMat B), hUu, Matrix.one_mul,
        (radialHerm_isHermitian B r).eq, radialHerm_mul hB_det hB_frob r r, two_mul]
    rw [hlift_sub, hx_sub, amoebaMap_mk hMh_det, amoebaMap_mk hMdet, hMM (h * α.1), hMM α.1,
      homothety_def, radialHerm_rpow hB_det hB_frob (2 * α.1) h]
    congr 1
    ring

/-- Compatibility of the lifted homothety $\tilde{R}_h$ with the spherical coamoeba map:
$\varkappa^\circ(\tilde{R}_h(x)) = \varkappa^\circ(x)$. -/
@[simp]
theorem coamoebaMap_homothetyLift (h : ℝ) (x : PSL2C) :
    coamoebaMap ⟨homothetyLift h x.1, homothetyLift_mem_psl2Set x.2 h⟩ = coamoebaMap x := by
  obtain ⟨c, hc⟩ := coneToCP3_bijective.2 x.1
  cases c with
  | base q =>
    exfalso
    have hmem := x.2
    rw [← hc, coneToCP3_base, psl2Set_def] at hmem
    exact hmem q.2
  | tip u =>
    have hlift : (⟨homothetyLift h x.1, homothetyLift_mem_psl2Set x.2 h⟩ : PSL2C) = x := by
      apply Subtype.ext
      dsimp only
      rw [← hc, coneToCP3_tip, homothetyLift_psu2ToCP3]
    rw [hlift]
  | cyl α s =>
    set B₀ := s.1.rep
    have hfpos : 0 < frobNormSq B₀ := frobNormSq_pos s.1.rep_ne_zero
    let k : ℝ := Real.sqrt (frobNormSq B₀)
    have hkpos : 0 < k := Real.sqrt_pos.mpr hfpos
    let B : Mat2 ℂ := k⁻¹ • B₀
    have hB_smul : B = ((k⁻¹ : ℝ) : ℂ) • B₀ := by ext i j; simp [B, Complex.real_smul]
    have hB_det : B.det = 0 := by rw [hB_smul, Matrix.det_smul, Fintype.card_fin, s.2, mul_zero]
    have hB_frob : frobNormSq B = 1 := by
      rw [hB_smul, frobNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hkpos), inv_pow, Real.sq_sqrt hfpos.le, inv_mul_cancel₀ hfpos.ne']
    obtain ⟨hMdet, hPherm, hPunit⟩ := polar_of_radialHerm_mul_unit hB_det hB_frob α.1
    obtain ⟨hMh_det, _, hPh_unit⟩ := polar_of_radialHerm_mul_unit hB_det hB_frob (h * α.1)
    set M := Real.exp α.1 • B + Real.exp (-α.1) • realInvolutionMat B
    set Mh := Real.exp (h * α.1) • B + Real.exp (-(h * α.1)) • realInvolutionMat B
    have hx_mk : x.1 = Projectivization.mk ℂ M (ne_zero_of_det_one hMdet) := by
      rw [← hc, ← circleBundleMk_rep s, coneToCP3_cyl_mk, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (k : ℂ) (Complex.ofReal_ne_zero.mpr hkpos.ne'), ?_⟩
      dsimp only [M, B]
      rw [realInvolutionMat_real_smul, smul_comm (Real.exp α.1) k⁻¹,
        smul_comm (Real.exp (-α.1)) k⁻¹, ← smul_add]
      ext i j
      simp only [Units.smul_def, Units.val_mk0, Matrix.smul_apply, Complex.real_smul]
      change (k : ℂ) * ((k⁻¹ : ℝ) * _) = _
      rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hkpos.ne'),
        one_mul]
    have hx_sub : x = ⟨Projectivization.mk ℂ M (ne_zero_of_det_one hMdet),
        (mem_psl2Set_mk_iff _).mpr (by rw [hMdet]; exact one_ne_zero)⟩ := Subtype.ext hx_mk
    have hlift_sub : (⟨homothetyLift h x.1, homothetyLift_mem_psl2Set x.2 h⟩ : PSL2C) =
        ⟨Projectivization.mk ℂ Mh (ne_zero_of_det_one hMh_det),
          (mem_psl2Set_mk_iff _).mpr (by rw [hMh_det]; exact one_ne_zero)⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hx_mk, homothetyLift_mk_of_det_one hMdet h]
      congr 1
      rw [hPherm, hPunit, radialHerm_rpow hB_det hB_frob α.1 h,
        radialHerm_mul_unit hB_det hB_frob (h * α.1)]
    rw [hlift_sub, hx_sub, coamoebaMap_mk hMh_det, coamoebaMap_mk hMdet, su2ToPSU2_eq_iff]
    left
    dsimp only
    rw [hPh_unit, hPunit]

/-! ### Asymptotic Phase Tropicalization Limit (Lemma 2) -/

private theorem frobNormSq_ge_two_of_det_one {M : Mat2 ℂ} (hM : M.det = 1) :
    2 ≤ frobNormSq M := by
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hM
  have hre : (M 0 0 * M 1 1 - M 0 1 * M 1 0).re = 1 := by rw [hdet', Complex.one_re]
  have hle1 : (M 0 0 * M 1 1).re ≤ ‖M 0 0 * M 1 1‖ := Complex.re_le_norm _
  have hle2 : (- (M 0 1 * M 1 0)).re ≤ ‖M 0 1 * M 1 0‖ := by
    simpa [norm_neg] using Complex.re_le_norm (-(M 0 1 * M 1 0))
  rw [norm_mul] at hle1 hle2
  have hsq1 : 0 ≤ (‖M 0 0‖ - ‖M 1 1‖) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (‖M 0 1‖ - ‖M 1 0‖) ^ 2 := sq_nonneg _
  have hf : frobNormSq M = ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) := by
    simp [frobNormSq_def, Fin.sum_univ_two]
  rw [hf]
  simp only [Complex.sub_re, Complex.neg_re] at hre hle2
  nlinarith

private noncomputable def coneHeightFun (x : ℝ) : ℝ :=
  Real.log (max 1 (x / 2 + Real.sqrt (max 0 ((x / 2) ^ 2 - 1)))) / 2

private theorem continuous_coneHeightFun : Continuous coneHeightFun := by
  unfold coneHeightFun
  have hinner : Continuous (fun x : ℝ => max 1 (x / 2 + Real.sqrt (max 0 ((x / 2) ^ 2 - 1)))) :=
    continuous_const.max
      ((continuous_id.div_const 2).add
        (Real.continuous_sqrt.comp
          (continuous_const.max (((continuous_id.div_const 2).pow 2).sub continuous_const))))
  exact (hinner.log fun x => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').div_const 2

private theorem norm_polarHerm_rpow_sub_one_le {M : Mat2 ℂ} (hM : M.det = 1) (h : ℝ)
    (i j : Fin 2) :
    ‖((polarHerm M) ^ h - 1) i j‖ ≤
      |Real.exp (h * coneHeightFun (frobNormSq M)) - 1| +
        |Real.exp (-(h * coneHeightFun (frobNormSq M))) - 1| := by
  have hge := frobNormSq_ge_two_of_det_one hM
  by_cases heq : frobNormSq M = 2
  · have hfix : M ∈ QuaternionSubspace := by
      have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hM
      have hre : (M 0 0 * M 1 1 - M 0 1 * M 1 0).re = 1 := by rw [hdet', Complex.one_re]
      have hnorm_sub : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
        intro z w
        have h1 : ‖z - w‖ ^ 2 = ((z - w) * star (z - w)).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [h1]
        have hmul : ∀ u : ℂ, (u * star u).re = ‖u‖ ^ 2 := fun u => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hzw : (w * star z).re = (z * star w).re := by simp [mul_comm]
        have hexp : (z - w) * star (z - w) =
            z * star z + w * star w - (z * star w + w * star z) := by
          simp only [star_sub]; ring
        rw [hexp]; simp only [Complex.sub_re, Complex.add_re, hmul, hzw]; ring
      have hf0 : frobNormSq (M - realInvolutionMat M) = 0 := by
        simp only [frobNormSq_def, Fin.sum_univ_two, Matrix.sub_apply,
          realInvolutionMat_eq_of_entries, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq ⊢
        rw [hnorm_sub, hnorm_sub, hnorm_sub, hnorm_sub]
        simp only [star_neg, star_star, norm_neg, norm_star, mul_neg, Complex.neg_re,
          Complex.sub_re] at hre ⊢
        rw [mul_comm (M 1 1) (M 0 0), mul_comm (M 1 0) (M 0 1)]
        linarith
      rw [mem_quaternionSubspace_iff]
      exact (sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hf0)).symm
    let U : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      ⟨M, mem_su2_of_mem_quaternionSubspace_of_det_one hfix hM⟩
    change ‖((polarHerm (U : Mat2 ℂ)) ^ h - 1) i j‖ ≤ _
    rw [polarHerm_of_mem_su2 U, one_rpow_mat2 h, sub_self, Matrix.zero_apply, norm_zero]
    positivity
  · have hgt : 2 < frobNormSq M := lt_of_le_of_ne hge (Ne.symm heq)
    obtain ⟨hτ, hd_pos, hB_det, hB_frob, hM_eq⟩ := sl2_cone_decomp hM hgt
    set t := frobNormSq M / 2
    set y := t + Real.sqrt (t ^ 2 - 1)
    set τ := Real.log y / 2
    set d := Real.exp (2 * τ) - Real.exp (-2 * τ)
    set B := d⁻¹ • (Real.exp τ • M - Real.exp (-τ) • realInvolutionMat M)
    have hτ_eq : coneHeightFun (frobNormSq M) = τ := by
      unfold coneHeightFun
      have ht : 1 < t := by dsimp [t]; linarith
      have ht2 : 0 ≤ t ^ 2 - 1 := by nlinarith
      have hy : 1 ≤ y := by
        have : 0 ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_nonneg _
        dsimp [y]; linarith
      rw [max_eq_right ht2, max_eq_right hy]
    obtain ⟨_, hPherm, _⟩ := polar_of_radialHerm_mul_unit hB_det hB_frob τ
    have hPherm' : polarHerm M = radialHerm B τ := by rw [hM_eq]; exact hPherm
    rw [hPherm', radialHerm_rpow hB_det hB_frob τ h, hτ_eq]
    obtain ⟨hPsum, _, _, _, _, _, _, _, _⟩ := rankOne_proj_identities hB_det hB_frob
    have hdiff : radialHerm B (h * τ) - 1 =
        (Real.exp (h * τ) - 1) • (B * Bᴴ) +
          (Real.exp (-(h * τ)) - 1) • (realInvolutionMat B * (realInvolutionMat B)ᴴ) := by
      unfold radialHerm
      rw [← hPsum, sub_smul, sub_smul, one_smul, one_smul]
      abel
    have hentry_le : ∀ X : Mat2 ℂ, frobNormSq X = 1 → ‖(X * Xᴴ) i j‖ ≤ 1 := by
      intro X hXf
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      calc ‖X i 0 * star (X j 0) + X i 1 * star (X j 1)‖
          ≤ ‖X i 0 * star (X j 0)‖ + ‖X i 1 * star (X j 1)‖ := norm_add_le _ _
        _ = ‖X i 0‖ * ‖X j 0‖ + ‖X i 1‖ * ‖X j 1‖ := by simp
        _ ≤ (‖X i 0‖ ^ 2 + ‖X i 1‖ ^ 2) / 2 + (‖X j 0‖ ^ 2 + ‖X j 1‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖X i 0‖ - ‖X j 0‖), sq_nonneg (‖X i 1‖ - ‖X j 1‖)]
        _ ≤ 1 := by
            have hf : ‖X 0 0‖ ^ 2 + ‖X 0 1‖ ^ 2 + (‖X 1 0‖ ^ 2 + ‖X 1 1‖ ^ 2) = 1 := by
              simpa [frobNormSq_def, Fin.sum_univ_two] using hXf
            fin_cases i <;> fin_cases j <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
              linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 1 1‖]
    have h1le := hentry_le B hB_frob
    have h2le := hentry_le (realInvolutionMat B) (by rw [frobNormSq_realInvolutionMat, hB_frob])
    rw [hdiff]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    calc ‖((Real.exp (h * τ) - 1 : ℝ) : ℂ) * (B * Bᴴ) i j +
            ((Real.exp (-(h * τ)) - 1 : ℝ) : ℂ) *
              (realInvolutionMat B * (realInvolutionMat B)ᴴ) i j‖
        ≤ ‖((Real.exp (h * τ) - 1 : ℝ) : ℂ) * (B * Bᴴ) i j‖ +
            ‖((Real.exp (-(h * τ)) - 1 : ℝ) : ℂ) *
              (realInvolutionMat B * (realInvolutionMat B)ᴴ) i j‖ := norm_add_le _ _
      _ = |Real.exp (h * τ) - 1| * ‖(B * Bᴴ) i j‖ +
            |Real.exp (-(h * τ)) - 1| *
              ‖(realInvolutionMat B * (realInvolutionMat B)ᴴ) i j‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |Real.exp (h * τ) - 1| * 1 + |Real.exp (-(h * τ)) - 1| * 1 := by gcongr
      _ = |Real.exp (h * τ) - 1| + |Real.exp (-(h * τ)) - 1| := by ring

private theorem continuous_entry (i j : Fin 2) : Continuous (fun M : Mat2 ℂ => M i j) :=
  continuous_apply_apply i j

private theorem continuous_det_mat2 : Continuous (Matrix.det : Mat2 ℂ → ℂ) := by
  have h : (Matrix.det : Mat2 ℂ → ℂ) = fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    ext M; exact Matrix.det_fin_two M
  rw [h]
  exact ((continuous_entry 0 0).mul (continuous_entry 1 1)).sub
    ((continuous_entry 0 1).mul (continuous_entry 1 0))

private theorem continuous_frobNormSq : Continuous frobNormSq := by
  have h : frobNormSq = fun M : Mat2 ℂ =>
      ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) := by
    ext M; simp [frobNormSq_def, Fin.sum_univ_two]
  rw [h]
  exact ((((continuous_entry 0 0).norm.pow 2).add ((continuous_entry 0 1).norm.pow 2)).add
    (((continuous_entry 1 0).norm.pow 2).add ((continuous_entry 1 1).norm.pow 2)))

private theorem continuous_realInvolutionMat : Continuous realInvolutionMat := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp only [] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have h : (fun M : Mat2 ℂ => realInvolutionMat M 0 0) = fun M => star (M 1 1) := by
      ext M; simp [realInvolutionMat_eq_of_entries]
    rw [h]; exact continuous_star.comp (continuous_entry 1 1)
  · have h : (fun M : Mat2 ℂ => realInvolutionMat M 0 1) = fun M => -star (M 1 0) := by
      ext M; simp [realInvolutionMat_eq_of_entries]
    rw [h]; exact (continuous_star.comp (continuous_entry 1 0)).neg
  · have h : (fun M : Mat2 ℂ => realInvolutionMat M 1 0) = fun M => -star (M 0 1) := by
      ext M; simp [realInvolutionMat_eq_of_entries]
    rw [h]; exact (continuous_star.comp (continuous_entry 0 1)).neg
  · have h : (fun M : Mat2 ℂ => realInvolutionMat M 1 1) = fun M => star (M 0 0) := by
      ext M; simp [realInvolutionMat_eq_of_entries]
    rw [h]; exact continuous_star.comp (continuous_entry 0 0)

private theorem tendsto_mk_of_tendsto {f : ℝ → Mat2 ℂ} {M : Mat2 ℂ} (hf : ∀ t, f t ≠ 0)
    (hM : M ≠ 0) (htend : Tendsto f atTop (𝓝 M)) :
    Tendsto (fun t => Projectivization.mk ℂ (f t) (hf t)) atTop
      (𝓝 (Projectivization.mk ℂ M hM)) :=
  (Projectivization.continuous_mk'.tendsto ⟨M, hM⟩).comp (tendsto_subtype_rng.mpr htend)

/-- Dichotomy for an asymptotic family $A(t) = t^\alpha B + o(t^\alpha)$ with $\det A(t) = 1$:
either $\alpha = 0$ and $\det B = 1$, or $\alpha > 0$ and $\det B = 0$. -/
theorem asymptotic_det_one_dichotomy {A : ℝ → Mat2 ℂ} {B : Mat2 ℂ} {α : ℝ}
    (hdet : ∀ t, (A t).det = 1)
    (hlim : Tendsto (fun t : ℝ => (t ^ (-α)) • A t) atTop (𝓝 B)) :
    (α = 0 ∧ B.det = 1) ∨ (0 < α ∧ B.det = 0) := by
  have hdet_lim : Tendsto (fun t : ℝ => ((t ^ (-α)) • A t).det) atTop (𝓝 B.det) :=
    (continuous_det_mat2.tendsto B).comp hlim
  have hdet_ev : ∀ᶠ t : ℝ in atTop, ((t ^ (-α)) • A t).det = ((t ^ (-2 * α) : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsmul : (t ^ (-α)) • A t = ((t ^ (-α) : ℝ) : ℂ) • A t := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul, Matrix.det_smul, Fintype.card_fin, hdet t, mul_one, ← Complex.ofReal_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 2; ring
  have hdet_rpow : Tendsto (fun t : ℝ => ((t ^ (-2 * α) : ℝ) : ℂ)) atTop (𝓝 B.det) :=
    hdet_lim.congr' hdet_ev
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · exfalso
    have h1 : ∀ᶠ t : ℝ in atTop, (1 : ℂ) = ((t ^ (2 * α) : ℝ) : ℂ) * ((t ^ (-α)) • A t).det := by
      filter_upwards [hdet_ev, eventually_gt_atTop (0 : ℝ)] with t heq ht
      rw [heq, ← Complex.ofReal_mul, ← Real.rpow_add ht]
      simp
    have h0 : Tendsto (fun t : ℝ => ((t ^ (2 * α) : ℝ) : ℂ) * ((t ^ (-α)) • A t).det) atTop
        (𝓝 ((0 : ℂ) * B.det)) := by
      refine Tendsto.mul ?_ hdet_lim
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
      refine (Complex.continuous_ofReal.tendsto 0).comp ?_
      simpa [neg_neg] using tendsto_rpow_neg_atTop (y := -(2 * α)) (by linarith)
    rw [zero_mul] at h0
    exact one_ne_zero
      (tendsto_nhds_unique tendsto_const_nhds (h0.congr' (h1.mono fun _ h => h.symm)))
  · left
    refine ⟨rfl, tendsto_nhds_unique hdet_rpow ?_⟩
    simp
  · right
    refine ⟨hpos, tendsto_nhds_unique hdet_rpow ?_⟩
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
    refine (Complex.continuous_ofReal.tendsto 0).comp ?_
    simpa [neg_mul] using tendsto_rpow_neg_atTop (y := 2 * α) (by linarith)

/-- Nonvanishing of $e^\alpha B + e^{-\alpha} (B^{\mathrm{adj}})^*$ for an asymptotic
determinant-$1$ family $A(t) = t^\alpha B + o(t^\alpha)$ with $B \neq 0$. -/
theorem exp_add_exp_neg_ne_zero_of_asymptotic_det_one {A : ℝ → Mat2 ℂ} {B : Mat2 ℂ} {α : ℝ}
    (hB : B ≠ 0) (hdet : ∀ t, (A t).det = 1)
    (hlim : Tendsto (fun t : ℝ => (t ^ (-α)) • A t) atTop (𝓝 B)) :
    Real.exp α • B + Real.exp (-α) • realInvolutionMat B ≠ 0 := by
  rcases asymptotic_det_one_dichotomy hdet hlim with ⟨rfl, hd1⟩ | ⟨_, hd0⟩
  · simpa using add_realInvolutionMat_ne_zero hd1
  · exact exp_add_exp_neg_realInvolutionMat_ne_zero hB hd0 α

/-- The asymptotic phase tropicalization limit lies in $PSL_2(\mathbb{C})$. -/
theorem mk_exp_add_exp_neg_mem_psl2Set {A : ℝ → Mat2 ℂ} {B : Mat2 ℂ} {α : ℝ}
    (hB : B ≠ 0) (hdet : ∀ t, (A t).det = 1)
    (hlim : Tendsto (fun t : ℝ => (t ^ (-α)) • A t) atTop (𝓝 B)) :
    Projectivization.mk ℂ (Real.exp α • B + Real.exp (-α) • realInvolutionMat B)
      (exp_add_exp_neg_ne_zero_of_asymptotic_det_one hB hdet hlim) ∈ psl2Set ℂ := by
  rw [mem_psl2Set_mk_iff]
  rcases asymptotic_det_one_dichotomy hdet hlim with ⟨rfl, hd1⟩ | ⟨_, hd0⟩
  · simpa using det_ne_zero_of_mem_quaternionSubspace
      (add_realInvolutionMat_mem_quaternionSubspace B) (add_realInvolutionMat_ne_zero hd1)
  · rw [det_exp_add_exp_neg_realInvolutionMat hd0 α]
    exact Complex.ofReal_ne_zero.mpr (frobNormSq_pos hB).ne'

/-- For $A(t) = t^\alpha B + o(t^\alpha)$ as $t \to \infty$ ($B \neq 0$) with $\det A(t) = 1$,
$\tilde{R}_{(\log t)^{-1}}([A(t)]_{\mathbb{C}^*})$ converges in $\mathbb{C}P^3$ to
$[e^\alpha B + e^{-\alpha} (B^{\mathrm{adj}})^*]_{\mathbb{C}^*} \in PSL_2(\mathbb{C})$. -/
theorem tendsto_homothetyLift_inv_log_of_det_one {A : ℝ → Mat2 ℂ} {B : Mat2 ℂ} {α : ℝ}
    (hB : B ≠ 0) (hdet : ∀ t, (A t).det = 1)
    (hlim : Tendsto (fun t : ℝ => (t ^ (-α)) • A t) atTop (𝓝 B)) :
    Tendsto
      (fun t : ℝ => homothetyLift (Real.log t)⁻¹
        (Projectivization.mk ℂ (A t) (ne_zero_of_det_one (hdet t))))
      atTop
      (𝓝 (Projectivization.mk ℂ (Real.exp α • B + Real.exp (-α) • realInvolutionMat B)
        (exp_add_exp_neg_ne_zero_of_asymptotic_det_one hB hdet hlim))) := by
  have hinv_log : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  rcases asymptotic_det_one_dichotomy hdet hlim with ⟨rfl, hd1⟩ | ⟨hα_pos, hd0⟩
  · have hA_lim : Tendsto A atTop (𝓝 B) := by simpa using hlim
    have hPh_lim : Tendsto (fun t : ℝ => (polarHerm (A t)) ^ (Real.log t)⁻¹) atTop (𝓝 1) := by
      have hof : Continuous (fun p : Fin 2 → Fin 2 → ℂ => Matrix.of p) :=
        continuous_matrix fun i j => continuous_apply_apply i j
      have hentry : Tendsto
          (fun t : ℝ => fun i j : Fin 2 => ((polarHerm (A t)) ^ (Real.log t)⁻¹) i j)
          atTop (𝓝 (fun i j : Fin 2 => (1 : Mat2 ℂ) i j)) := by
        rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hfA : Tendsto (fun t : ℝ => frobNormSq (A t)) atTop (𝓝 (frobNormSq B)) :=
          (continuous_frobNormSq.tendsto B).comp hA_lim
        have hθ : Tendsto (fun t : ℝ => (Real.log t)⁻¹ * coneHeightFun (frobNormSq (A t)))
            atTop (𝓝 0) := by
          simpa using hinv_log.mul ((continuous_coneHeightFun.tendsto _).comp hfA)
        have hbound : Tendsto
            (fun t : ℝ => |Real.exp ((Real.log t)⁻¹ * coneHeightFun (frobNormSq (A t))) - 1| +
              |Real.exp (-((Real.log t)⁻¹ * coneHeightFun (frobNormSq (A t)))) - 1|)
            atTop (𝓝 0) := by
          have hc1 : Continuous (fun u : ℝ => |Real.exp u - 1| + |Real.exp (-u) - 1|) :=
            ((Real.continuous_exp.sub continuous_const).abs).add
              (((Real.continuous_exp.comp continuous_neg).sub continuous_const).abs)
          have h0 : |Real.exp (0 : ℝ) - 1| + |Real.exp (-(0 : ℝ)) - 1| = 0 := by simp
          change Tendsto ((fun u : ℝ => |Real.exp u - 1| + |Real.exp (-u) - 1|) ∘
            (fun t : ℝ => (Real.log t)⁻¹ * coneHeightFun (frobNormSq (A t)))) atTop (𝓝 0)
          rw [← h0]
          exact (hc1.tendsto 0).comp hθ
        filter_upwards [(Metric.tendsto_nhds.mp hbound) ε hε] with t ht
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht
        have hle := norm_polarHerm_rpow_sub_one_le (hdet t) (Real.log t)⁻¹ i j
        rw [dist_eq_norm, ← Matrix.sub_apply]
        exact lt_of_le_of_lt hle ht
      exact (hof.tendsto (fun i j => (1 : Mat2 ℂ) i j)).comp hentry
    have hU_lim : Tendsto (fun t : ℝ => polarUnit (A t)) atTop (𝓝 (polarUnit B)) := by
      have hfn : ∀ M : Mat2 ℂ, M.det = 1 →
          polarUnit M = (Real.sqrt (frobNormSq M + 2))⁻¹ • (M + realInvolutionMat M) := by
        intro M hM
        rw [polarUnit_eq_of_det_one hM, trace_mul_conjTranspose_eq_frobNormSq, Complex.ofReal_re]
        ext i j; simp [Complex.real_smul, mul_add]
      have hcont : Tendsto
          (fun t : ℝ => (Real.sqrt (frobNormSq (A t) + 2))⁻¹ • (A t + realInvolutionMat (A t)))
          atTop (𝓝 ((Real.sqrt (frobNormSq B + 2))⁻¹ • (B + realInvolutionMat B))) := by
        refine Tendsto.smul ?_ (hA_lim.add ((continuous_realInvolutionMat.tendsto B).comp hA_lim))
        refine Tendsto.inv₀ ?_ (Real.sqrt_pos.mpr (by linarith [frobNormSq_nonneg B])).ne'
        exact (Real.continuous_sqrt.tendsto _).comp
          (((continuous_frobNormSq.tendsto B).comp hA_lim).add tendsto_const_nhds)
      rw [← hfn B hd1] at hcont
      exact hcont.congr (fun t => (hfn (A t) (hdet t)).symm)
    have hmul_cont : Continuous (fun p : Mat2 ℂ × Mat2 ℂ => p.1 * p.2) := by
      refine continuous_matrix fun i j => ?_
      have h : (fun p : Mat2 ℂ × Mat2 ℂ => (p.1 * p.2) i j) =
          fun p => p.1 i 0 * p.2 0 j + p.1 i 1 * p.2 1 j := by
        ext p; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h]
      exact (((continuous_entry i 0).comp continuous_fst).mul
        ((continuous_entry 0 j).comp continuous_snd)).add
        (((continuous_entry i 1).comp continuous_fst).mul
          ((continuous_entry 1 j).comp continuous_snd))
    have hprod_lim : Tendsto
        (fun t : ℝ => (polarHerm (A t)) ^ (Real.log t)⁻¹ * polarUnit (A t))
        atTop (𝓝 (polarUnit B)) := by
      have hpair := (hmul_cont.tendsto ((1 : Mat2 ℂ), polarUnit B)).comp
        (hPh_lim.prodMk_nhds hU_lim)
      dsimp only [] at hpair
      rw [Matrix.one_mul] at hpair
      exact hpair
    have hmk_lim := tendsto_mk_of_tendsto
      (fun t => ne_zero_of_det_one (det_rpow_polarHerm_mul_polarUnit (hdet t) (Real.log t)⁻¹))
      (ne_zero_of_det_one (polarUnit_mem_su2 hd1).2) hprod_lim
    have htarget : Projectivization.mk ℂ (polarUnit B)
        (ne_zero_of_det_one (polarUnit_mem_su2 hd1).2) =
        Projectivization.mk ℂ (Real.exp (0 : ℝ) • B + Real.exp (-(0 : ℝ)) • realInvolutionMat B)
          (exp_add_exp_neg_ne_zero_of_asymptotic_det_one hB hdet hlim) := by
      rw [Projectivization.mk_eq_mk_iff]
      have hs : 0 < Real.sqrt ((B * Bᴴ).trace.re + 2) :=
        Real.sqrt_pos.mpr (by linarith [trace_mul_conjTranspose_re_pos hB])
      refine ⟨Units.mk0 (Real.sqrt ((B * Bᴴ).trace.re + 2) : ℂ)⁻¹
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')), ?_⟩
      simp [Units.smul_def, polarUnit_eq_of_det_one hd1]
    rw [← htarget]
    exact hmk_lim.congr (fun t => (homothetyLift_mk_of_det_one (hdet t) (Real.log t)⁻¹).symm)
  · set fB := frobNormSq B
    have hfB_pos : 0 < fB := frobNormSq_pos hB
    have hfB2_pos : 0 < fB / 2 := half_pos hfB_pos
    have hf_scaled : Tendsto (fun t : ℝ => frobNormSq ((t ^ (-α)) • A t)) atTop (𝓝 fB) :=
      (continuous_frobNormSq.tendsto B).comp hlim
    have hy_scaled : Tendsto
        (fun t : ℝ => frobNormSq ((t ^ (-α)) • A t) / 2 +
          Real.sqrt (max 0 ((frobNormSq ((t ^ (-α)) • A t) / 2) ^ 2 - t ^ (-4 * α))))
        atTop (𝓝 fB) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (-4 * α)) atTop (𝓝 0) := by
        simpa [neg_mul] using tendsto_rpow_neg_atTop (y := 4 * α) (by linarith)
      have h1 := ((hf_scaled.div_const 2).pow 2).sub h0
      have h2 := (Real.continuous_sqrt.tendsto (max 0 ((fB / 2) ^ 2 - 0))).comp
        (tendsto_const_nhds.max h1)
      have h3 := (hf_scaled.div_const 2).add h2
      have heq_fB : fB / 2 + Real.sqrt (max 0 ((fB / 2) ^ 2 - 0)) = fB := by
        rw [sub_zero, max_eq_right (sq_nonneg _), Real.sqrt_sq hfB2_pos.le]; ring
      rwa [heq_fB] at h3
    let yFun : ℝ → ℝ := fun t =>
      frobNormSq (A t) / 2 + Real.sqrt (max 0 ((frobNormSq (A t) / 2) ^ 2 - 1))
    let τFun : ℝ → ℝ := fun t => Real.log (max 1 (yFun t)) / 2
    have hfrob_unscaled : Tendsto (fun t : ℝ => frobNormSq (A t)) atTop atTop := by
      have hpos_ev : ∀ᶠ t : ℝ in atTop, fB / 2 ≤ frobNormSq ((t ^ (-α)) • A t) :=
        hf_scaled.eventually (Ici_mem_nhds (half_lt_self hfB_pos))
      rw [tendsto_atTop]
      intro M₀
      have hrpow_top : Tendsto (fun t : ℝ => (fB / 2) * t ^ (2 * α)) atTop atTop :=
        Tendsto.const_mul_atTop hfB2_pos (tendsto_rpow_atTop (by linarith))
      filter_upwards [hpos_ev, eventually_gt_atTop (0 : ℝ),
        (tendsto_atTop.mp hrpow_top) M₀] with t hge ht hM0
      have hscale : frobNormSq ((t ^ (-α)) • A t) = t ^ (-2 * α) * frobNormSq (A t) := by
        have hsm : (t ^ (-α)) • A t = ((t ^ (-α) : ℝ) : ℂ) • A t := by
          ext i j; simp [Complex.real_smul]
        rw [hsm, frobNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        ring_nf
      rw [hscale] at hge
      have ht2pos : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos ht _
      have hmul : t ^ (2 * α) * t ^ (-2 * α) = 1 := by
        rw [← Real.rpow_add ht]; simp
      calc M₀ ≤ (fB / 2) * t ^ (2 * α) := hM0
        _ ≤ (t ^ (-2 * α) * frobNormSq (A t)) * t ^ (2 * α) :=
            mul_le_mul_of_nonneg_right hge ht2pos.le
        _ = frobNormSq (A t) := by rw [mul_comm _ (t ^ (2 * α)), ← mul_assoc, hmul, one_mul]
    have hθ_lim : Tendsto (fun t : ℝ => (Real.log t)⁻¹ * τFun t) atTop (𝓝 α) := by
      have hy_ev : ∀ᶠ t : ℝ in atTop,
          (Real.log t)⁻¹ * τFun t =
            α + (Real.log t)⁻¹ * (Real.log (frobNormSq ((t ^ (-α)) • A t) / 2 +
              Real.sqrt (max 0 ((frobNormSq ((t ^ (-α)) • A t) / 2) ^ 2 - t ^ (-4 * α)))) / 2) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ),
          (tendsto_atTop.mp hfrob_unscaled) 3,
          hy_scaled.eventually (Ioi_mem_nhds (half_lt_self hfB_pos))] with t ht1 hf3 hys
        have ht0 : 0 < t := by linarith
        have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        have hys_ne : frobNormSq ((t ^ (-α)) • A t) / 2 +
            Real.sqrt (max 0 ((frobNormSq ((t ^ (-α)) • A t) / 2) ^ 2 - t ^ (-4 * α))) ≠ 0 :=
          (lt_trans hfB2_pos hys).ne'
        have hscale : frobNormSq ((t ^ (-α)) • A t) = t ^ (-2 * α) * frobNormSq (A t) := by
          have hsm : (t ^ (-α)) • A t = ((t ^ (-α) : ℝ) : ℂ) • A t := by
            ext i j; simp [Complex.real_smul]
          rw [hsm, frobNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos ht0 _), ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
          ring_nf
        have hy_gt1 : 1 < yFun t := by
          dsimp [yFun]
          have : 0 ≤ Real.sqrt (max 0 ((frobNormSq (A t) / 2) ^ 2 - 1)) := Real.sqrt_nonneg _
          linarith
        have hy_prod : yFun t = t ^ (2 * α) *
            (frobNormSq ((t ^ (-α)) • A t) / 2 +
              Real.sqrt (max 0 ((frobNormSq ((t ^ (-α)) • A t) / 2) ^ 2 - t ^ (-4 * α)))) := by
          dsimp [yFun]
          rw [hscale]
          have ht2pos : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos ht0 _
          have ht2m : t ^ (2 * α) * t ^ (-2 * α) = 1 := by rw [← Real.rpow_add ht0]; simp
          have ht4m : (t ^ (2 * α)) ^ 2 * t ^ (-4 * α) = 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; ring_nf; simp
          have hmax_eq : (t ^ (2 * α)) ^ 2 *
              max 0 ((t ^ (-2 * α) * frobNormSq (A t) / 2) ^ 2 - t ^ (-4 * α)) =
              max 0 ((frobNormSq (A t) / 2) ^ 2 - 1) := by
            rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
            congr 1
            have hsq_term : (t ^ (2 * α)) ^ 2 * (t ^ (-2 * α) * frobNormSq (A t) / 2) ^ 2 =
                (t ^ (2 * α) * t ^ (-2 * α)) ^ 2 * (frobNormSq (A t) / 2) ^ 2 := by ring
            rw [mul_sub, hsq_term, ht2m, one_pow, one_mul, ht4m]
          have hsqrt_eq : t ^ (2 * α) *
              Real.sqrt (max 0 ((t ^ (-2 * α) * frobNormSq (A t) / 2) ^ 2 - t ^ (-4 * α))) =
              Real.sqrt (max 0 ((frobNormSq (A t) / 2) ^ 2 - 1)) := by
            rw [← Real.sqrt_sq ht2pos.le, ← Real.sqrt_mul (sq_nonneg _), hmax_eq]
          rw [mul_add, ← hsqrt_eq]
          congr 1
          linear_combination (frobNormSq (A t) / 2) * ht2m.symm
        dsimp [τFun]
        rw [max_eq_right hy_gt1.le, hy_prod,
          Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' hys_ne,
          Real.log_rpow ht0]
        field_simp [hlog_ne]
      have hrhs : Tendsto
          (fun t : ℝ => α + (Real.log t)⁻¹ * (Real.log (frobNormSq ((t ^ (-α)) • A t) / 2 +
            Real.sqrt (max 0 ((frobNormSq ((t ^ (-α)) • A t) / 2) ^ 2 - t ^ (-4 * α)))) / 2))
          atTop (𝓝 α) := by
        have hlog_lim := ((Real.continuousAt_log hfB_pos.ne').tendsto.comp hy_scaled).div_const 2
        simpa using tendsto_const_nhds.add (hinv_log.mul hlog_lim)
      exact hrhs.congr' (hy_ev.mono fun _ h => h.symm)
    let Btilde : ℝ → Mat2 ℂ := fun t =>
      (t ^ (-α)) • A t - Real.exp (-2 * τFun t) • realInvolutionMat ((t ^ (-α)) • A t)
    have hBt_lim : Tendsto Btilde atTop (𝓝 B) := by
      have hexp_zero : Tendsto (fun t : ℝ => Real.exp (-2 * τFun t)) atTop (𝓝 0) := by
        have hτ_top : Tendsto τFun atTop atTop := by
          dsimp [τFun]
          refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) ?_
          refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun t => ?_)
            (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hfrob_unscaled))
          have hsq_nn : 0 ≤ Real.sqrt (max 0 ((frobNormSq (A t) / 2) ^ 2 - 1)) :=
            Real.sqrt_nonneg _
          calc frobNormSq (A t) / 2 ≤ yFun t := by dsimp [yFun]; linarith
            _ ≤ max 1 (yFun t) := le_max_right _ _
        have hneg_top : Tendsto (fun t : ℝ => -(2 * τFun t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hτ_top)
        exact (Real.tendsto_exp_atBot.comp hneg_top).congr
          (fun t => by dsimp only [Function.comp_apply]; rw [neg_mul])
      have hsub := hlim.sub (hexp_zero.smul ((continuous_realInvolutionMat.tendsto B).comp hlim))
      simpa [Btilde] using hsub
    let W : ℝ → Mat2 ℂ := fun t =>
      Real.exp ((Real.log t)⁻¹ * τFun t) • Btilde t +
        Real.exp (-((Real.log t)⁻¹ * τFun t)) • realInvolutionMat (Btilde t)
    have hW_lim : Tendsto W atTop
        (𝓝 (Real.exp α • B + Real.exp (-α) • realInvolutionMat B)) :=
      (((Real.continuous_exp.tendsto α).comp hθ_lim).smul hBt_lim).add
        (((Real.continuous_exp.tendsto (-α)).comp hθ_lim.neg).smul
          ((continuous_realInvolutionMat.tendsto B).comp hBt_lim))
    have hW_ne_ev : ∀ᶠ t : ℝ in atTop, W t ≠ 0 := by
      have hopen : IsOpen { X : Mat2 ℂ | X ≠ 0 } := isOpen_ne
      exact hW_lim.eventually (hopen.mem_nhds
        (exp_add_exp_neg_ne_zero_of_asymptotic_det_one hB hdet hlim))
    let Wsafe : ℝ → Mat2 ℂ := fun t => if W t = 0 then 1 else W t
    have hWsafe_ne : ∀ t, Wsafe t ≠ 0 := fun t => by
      dsimp [Wsafe]; split_ifs with h
      · exact one_ne_zero
      · exact h
    have hWsafe_lim : Tendsto Wsafe atTop
        (𝓝 (Real.exp α • B + Real.exp (-α) • realInvolutionMat B)) :=
      hW_lim.congr' (hW_ne_ev.mono fun t ht => by simp [Wsafe, ht])
    have hmk_W := tendsto_mk_of_tendsto hWsafe_ne
      (exp_add_exp_neg_ne_zero_of_asymptotic_det_one hB hdet hlim) hWsafe_lim
    refine hmk_W.congr' ?_
    filter_upwards [hW_ne_ev, eventually_gt_atTop (1 : ℝ),
      (tendsto_atTop.mp hfrob_unscaled) 3] with t hWt ht1 hf3
    have hgt2 : 2 < frobNormSq (A t) := by linarith
    obtain ⟨hτ_pos, hd_pos, hB_det, hB_frob, hAt_eq⟩ := sl2_cone_decomp (hdet t) hgt2
    set s0 := frobNormSq (A t) / 2
    set y0 := s0 + Real.sqrt (s0 ^ 2 - 1)
    set τ0 := Real.log y0 / 2
    set d0 := Real.exp (2 * τ0) - Real.exp (-2 * τ0)
    set B0 := d0⁻¹ • (Real.exp τ0 • A t - Real.exp (-τ0) • realInvolutionMat (A t))
    have hτ_eq : τFun t = τ0 := by
      dsimp [τFun, yFun, τ0, y0, s0]
      have hs0 : 1 < s0 := by dsimp [s0]; linarith
      have hs02 : 0 ≤ s0 ^ 2 - 1 := by nlinarith
      have hy0 : 1 ≤ s0 + Real.sqrt (s0 ^ 2 - 1) := by
        linarith [Real.sqrt_nonneg (s0 ^ 2 - 1)]
      rw [max_eq_right hs02, max_eq_right hy0]
    obtain ⟨_, hPherm, hPunit⟩ := polar_of_radialHerm_mul_unit hB_det hB_frob τ0
    have hPherm' : polarHerm (A t) = radialHerm B0 τ0 := by rw [hAt_eq]; exact hPherm
    have hPunit' : polarUnit (A t) = B0 + realInvolutionMat B0 := by rw [hAt_eq]; exact hPunit
    rw [homothetyLift_mk_of_det_one (hdet t) (Real.log t)⁻¹]
    have hWsafe_t : Wsafe t = W t := by simp [Wsafe, hWt]
    have ht0 : 0 < t := by linarith
    let c : ℝ := d0 * t ^ (-α) * Real.exp (-τ0)
    have hc_pos : 0 < c :=
      mul_pos (mul_pos hd_pos (Real.rpow_pos_of_pos ht0 _)) (Real.exp_pos _)
    have hBt_eq : Btilde t = c • B0 := by
      have h1 : c * d0⁻¹ * Real.exp τ0 = t ^ (-α) := by
        dsimp [c]
        have hexp0 : Real.exp (-τ0) * Real.exp τ0 = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc d0 * t ^ (-α) * Real.exp (-τ0) * d0⁻¹ * Real.exp τ0
            = (d0 * d0⁻¹) * t ^ (-α) * (Real.exp (-τ0) * Real.exp τ0) := by ring
          _ = t ^ (-α) := by rw [mul_inv_cancel₀ hd_pos.ne', hexp0]; ring
      have h2 : c * d0⁻¹ * Real.exp (-τ0) = Real.exp (-2 * τ0) * t ^ (-α) := by
        dsimp [c]
        have hexp2 : Real.exp (-τ0) * Real.exp (-τ0) = Real.exp (-2 * τ0) := by
          rw [← Real.exp_add]; ring_nf
        calc d0 * t ^ (-α) * Real.exp (-τ0) * d0⁻¹ * Real.exp (-τ0)
            = (d0 * d0⁻¹) * (Real.exp (-τ0) * Real.exp (-τ0)) * t ^ (-α) := by ring
          _ = Real.exp (-2 * τ0) * t ^ (-α) := by rw [mul_inv_cancel₀ hd_pos.ne', hexp2]; ring
      dsimp only [Btilde, B0]
      rw [hτ_eq, realInvolutionMat_real_smul, smul_sub, smul_sub,
        smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, h1, h2]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (c : ℂ) (Complex.ofReal_ne_zero.mpr hc_pos.ne'), ?_⟩
    rw [hPherm', hPunit', radialHerm_rpow hB_det hB_frob τ0 (Real.log t)⁻¹,
      radialHerm_mul_unit hB_det hB_frob ((Real.log t)⁻¹ * τ0), hWsafe_t]
    ext i j
    simp only [W, hτ_eq, hBt_eq, realInvolutionMat_real_smul, Units.smul_def, Units.val_mk0,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    ring

/-- For $A(t) = t^\alpha B + o(t^\alpha)$ as $t \to \infty$ ($B \neq 0$) with $\det A(t) = 0$ and
$A(t) \neq 0$, $\tilde{R}_{(\log t)^{-1}}([A(t)]_{\mathbb{C}^*})$ converges to
$[B]_{\mathbb{C}^*} \in Q(\mathbb{C})$. -/
theorem tendsto_homothetyLift_inv_log_of_det_zero {A : ℝ → Mat2 ℂ} {B : Mat2 ℂ} {α : ℝ}
    (hB : B ≠ 0) (hA : ∀ t, A t ≠ 0) (hdet : ∀ t, (A t).det = 0)
    (hlim : Tendsto (fun t : ℝ => (t ^ (-α)) • A t) atTop (𝓝 B)) :
    B.det = 0 ∧
      Tendsto
        (fun t : ℝ => homothetyLift (Real.log t)⁻¹ (Projectivization.mk ℂ (A t) (hA t)))
        atTop
        (𝓝 (Projectivization.mk ℂ B hB)) := by
  have hdetB : B.det = 0 := by
    have h1 : Tendsto (fun t : ℝ => ((t ^ (-α)) • A t).det) atTop (𝓝 B.det) :=
      (continuous_det_mat2.tendsto B).comp hlim
    have h0 : ∀ t : ℝ, ((t ^ (-α)) • A t).det = 0 := fun t => by
      have hsm : (t ^ (-α)) • A t = ((t ^ (-α) : ℝ) : ℂ) • A t := by
        ext i j; simp [Complex.real_smul]
      rw [hsm, Matrix.det_smul, Fintype.card_fin, hdet t, mul_zero]
    exact tendsto_nhds_unique h1 (by simp [h0])
  refine ⟨hdetB, ?_⟩
  let f : ℝ → Mat2 ℂ := fun t => if 0 < t then (t ^ (-α)) • A t else B
  have hf_ne : ∀ t, f t ≠ 0 := fun t => by
    dsimp [f]; split_ifs with ht
    · exact smul_ne_zero (Real.rpow_pos_of_pos ht _).ne' (hA t)
    · exact hB
  have hf_lim : Tendsto f atTop (𝓝 B) :=
    hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => by simp [f, ht])
  refine (tendsto_mk_of_tendsto hf_ne hB hf_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [homothetyLift_of_mem_quadric ((mem_quadric_mk_iff (hA t)).mpr (hdet t)),
    Projectivization.mk_eq_mk_iff]
  have hpow_ne : ((t ^ (-α) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
  refine ⟨Units.mk0 ((t ^ (-α) : ℝ) : ℂ) hpow_ne, ?_⟩
  have hft : f t = (t ^ (-α)) • A t := by simp [f, ht]
  rw [hft]
  ext i j
  simp [Units.smul_def, Complex.real_smul]

end

end Papers.arxiv_2503_10182
