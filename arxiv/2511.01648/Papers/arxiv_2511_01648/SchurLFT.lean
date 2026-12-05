module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import «Papers».arxiv_2511_01648.«Tetrablock»

/-!
# Matricial and Polydisc Schur Classes, Linear Fractional Maps, and the $SE$ Map

This module formalizes Section 2 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`), defining the matricial Schur class $\mathcal{S}_1(\mathbb{C}^k,
\mathbb{C}^k)$ and the polydisc Schur class $\mathcal{S}_d(\mathbb{C}, \mathbb{C})$, the
$3 \times 3$ and $2 \times 2$ linear fractional maps $\mathcal{G}_A$, the auxiliary maps
$\tilde{\gamma}$ and $\tilde{\eta}$, the exact two-point defect identity (both $2 \times 2$ and
$3 \times 3$), well-definedness of the $SE$ map (`seMap`), and the degenerate cases when the
$(2,1),(3,1)$ or $(1,2),(1,3)$ entries vanish or when $z_1 = z_2$.

## Main declarations

- **Schur classes**: `MatricialSchur`, `PolydiscSchur`, `PolydiscSchur.smulCircle`,
  `MatricialSchur.entry_differentiableOn`, `MatricialSchur.diagGauge3`.
- **Linear fractional maps & defect identities**: `lftDenominator2`, `lftValue2`, `lftGamma2`,
  `lftEta2`, `lftDefectIdentity2`, `lftDenominator3`, `lftMatrix22`, `lftValue3`, `lftGamma3`,
  `lftEta3`, `lftDefectIdentity3`, `lftValue3_norm_le_one`, `lftValue2_norm_le_one`.
- **The $SE$ map (Section 2)**: `seMap`, `seMap_def`, `seMap_apply`,
  `seMap_eq_neg_topLeft_of_col_zero`, `seMap_eq_neg_topLeft_of_row_zero`, `seMapDiag`,
  `seMap_diagGauge3`.

## Source correspondence

- `Rich_Structure-2.tex`, Section 1–2 (`\label{mathcalGG}`,
  `\label{gaa}`, `\label{ett}`, Definition 2.1, Proposition 2.2, Remark 2.3).
-/

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal NNReal
  InnerProductSpace

namespace Papers.arxiv_2511_01648

/-! ### 1. Matricial and Scalar Polydisc Schur Classes -/

/-- The matricial Schur class $\mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$ of holomorphic
matrix-valued maps $F : \mathbb{D} \to M_k(\mathbb{C})$ with Euclidean operator norm
$\|F(\lambda)\| \le 1$ for all $\lambda \in \mathbb{D}$. -/
structure MatricialSchur (k : ℕ) where
  /-- Underlying matrix-valued function on $\mathbb{C}$ (evaluated on $\mathbb{D}$). -/
  toFun : ℂ → Matrix (Fin k) (Fin k) ℂ
  /-- Holomorphy on the open unit disc $\mathbb{D}$. -/
  differentiableOn' : DifferentiableOn ℂ toFun unitDisc
  /-- Contractive operator-norm bound $\|F(\lambda)\| \le 1$ on $\mathbb{D}$. -/
  norm_le_one' : ∀ w ∈ unitDisc, ‖toFun w‖ ≤ 1

instance (k : ℕ) : CoeFun (MatricialSchur k) (fun _ ↦ ℂ → Matrix (Fin k) (Fin k) ℂ) :=
  ⟨MatricialSchur.toFun⟩

theorem MatricialSchur.coe_mk {k : ℕ} (f : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (hd : DifferentiableOn ℂ f unitDisc) (hb : ∀ w ∈ unitDisc, ‖f w‖ ≤ 1) :
    ((⟨f, hd, hb⟩ : MatricialSchur k) : ℂ → Matrix (Fin k) (Fin k) ℂ) = f := rfl

theorem MatricialSchur.differentiableOn {k : ℕ} (F : MatricialSchur k) :
    DifferentiableOn ℂ F unitDisc := F.differentiableOn'

theorem MatricialSchur.norm_le_one {k : ℕ} (F : MatricialSchur k) {w : ℂ} (hw : w ∈ unitDisc) :
    ‖F w‖ ≤ 1 := F.norm_le_one' w hw

/-- Every matrix entry $F_{ij}$ of $F \in \mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$ is
holomorphic on $\mathbb{D}$ and bounded in modulus by $1$. -/
theorem MatricialSchur.entry_differentiableOn {k : ℕ} (F : MatricialSchur k) (i j : Fin k) :
    DifferentiableOn ℂ (fun w ↦ F w i j) unitDisc := fun w hw ↦ by
  let evalIJ : Matrix (Fin k) (Fin k) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact evalIJ.differentiableAt.differentiableWithinAt.comp w (F.differentiableOn w hw)
    (mapsTo_univ _ _)

/-- Every matrix entry of $F(\lambda)$ has modulus at most $1$ on $\mathbb{D}$. -/
theorem MatricialSchur.norm_entry_le_one {k : ℕ} (F : MatricialSchur k) {w : ℂ}
    (hw : w ∈ unitDisc) (i j : Fin k) : ‖F w i j‖ ≤ 1 :=
  (Matrix.norm_apply_le_l2_opNorm (F w) i j).trans (F.norm_le_one hw)

/-- Left/right diagonal unimodular gauge transformation preserves $\mathcal{S}_1(\mathbb{C}^3,
\mathbb{C}^3)$. -/
def MatricialSchur.diagGauge3 (F : MatricialSchur 3) (η₁ η₂ η₃ : Circle) : MatricialSchur 3 where
  toFun := fun w ↦
    Matrix.diagonal ![(η₁ : ℂ), (η₂ : ℂ), (η₃ : ℂ)] * F w *
      Matrix.diagonal ![1, starRingEnd ℂ (η₂ : ℂ), starRingEnd ℂ (η₃ : ℂ)]
  differentiableOn' := by
    refine ((differentiableOn_const _).mul F.differentiableOn).mul (differentiableOn_const _)
  norm_le_one' := fun w hw ↦ by
    have hD1 : ‖(Matrix.diagonal ![(η₁ : ℂ), (η₂ : ℂ), (η₃ : ℂ)] :
        Matrix (Fin 3) (Fin 3) ℂ)‖ = 1 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [Circle.norm_coe]
      · exact le_trans (by simp [Circle.norm_coe])
          (norm_le_pi_norm ![(η₁ : ℂ), (η₂ : ℂ), (η₃ : ℂ)] 0)
    have hD2 : ‖(Matrix.diagonal ![1, starRingEnd ℂ (η₂ : ℂ), starRingEnd ℂ (η₃ : ℂ)] :
        Matrix (Fin 3) (Fin 3) ℂ)‖ = 1 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [Circle.norm_coe]
      · exact le_trans (by simp)
          (norm_le_pi_norm ![1, starRingEnd ℂ (η₂ : ℂ), starRingEnd ℂ (η₃ : ℂ)] 0)
    calc ‖Matrix.diagonal ![(η₁ : ℂ), (η₂ : ℂ), (η₃ : ℂ)] * F w *
          Matrix.diagonal ![1, starRingEnd ℂ (η₂ : ℂ), starRingEnd ℂ (η₃ : ℂ)]‖
        ≤ ‖Matrix.diagonal ![(η₁ : ℂ), (η₂ : ℂ), (η₃ : ℂ)] * F w‖ *
            ‖Matrix.diagonal ![1, starRingEnd ℂ (η₂ : ℂ), starRingEnd ℂ (η₃ : ℂ)]‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(Matrix.diagonal ![(η₁ : ℂ), (η₂ : ℂ), (η₃ : ℂ)] :
              Matrix (Fin 3) (Fin 3) ℂ)‖ * ‖F w‖) * 1 := by
            rw [hD2]
            exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) zero_le_one
      _ ≤ 1 := by
            rw [hD1, one_mul, mul_one]
            exact F.norm_le_one hw

/-- The polydisc Schur class $\mathcal{S}_d(\mathbb{C}, \mathbb{C})$ of holomorphic functions
$f : \mathbb{D}^d \to \mathbb{C}$ satisfying $\|f(z)\| \le 1$ on $\mathbb{D}^d$ (matching the
$\le 1$ convention of Sections 2–4; note Section 1 line 240 prints $\mathcal{O}(\mathbb{D}^3,
\mathbb{D})$). -/
structure PolydiscSchur (d : ℕ) where
  /-- Underlying function on $\mathbb{C}^d$ (evaluated on $\mathbb{D}^d$). -/
  toFun : (Fin d → ℂ) → ℂ
  /-- Holomorphy on the open unit polydisc $\mathbb{D}^d$. -/
  differentiableOn' : DifferentiableOn ℂ toFun (unitPolydisc d)
  /-- Contractive supremum-norm bound $\|f(z)\| \le 1$ on $\mathbb{D}^d$. -/
  norm_le_one' : ∀ z ∈ unitPolydisc d, ‖toFun z‖ ≤ 1

instance (d : ℕ) : CoeFun (PolydiscSchur d) (fun _ ↦ (Fin d → ℂ) → ℂ) :=
  ⟨PolydiscSchur.toFun⟩

theorem PolydiscSchur.coe_mk {d : ℕ} (f : (Fin d → ℂ) → ℂ)
    (hd : DifferentiableOn ℂ f (unitPolydisc d)) (hb : ∀ z ∈ unitPolydisc d, ‖f z‖ ≤ 1) :
    ((⟨f, hd, hb⟩ : PolydiscSchur d) : (Fin d → ℂ) → ℂ) = f := rfl

theorem PolydiscSchur.differentiableOn {d : ℕ} (f : PolydiscSchur d) :
    DifferentiableOn ℂ f (unitPolydisc d) := f.differentiableOn'

theorem PolydiscSchur.norm_le_one {d : ℕ} (f : PolydiscSchur d) {z : Fin d → ℂ}
    (hz : z ∈ unitPolydisc d) : ‖f z‖ ≤ 1 := f.norm_le_one' z hz

/-- Unimodular scalar multiplication preserves $\mathcal{S}_d(\mathbb{C}, \mathbb{C})$. -/
def PolydiscSchur.smulCircle {d : ℕ} (η : Circle) (f : PolydiscSchur d) : PolydiscSchur d where
  toFun := fun z ↦ (η : ℂ) * f z
  differentiableOn' := (differentiableOn_const _).mul f.differentiableOn
  norm_le_one' := fun z hz ↦ by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact f.norm_le_one hz

@[simp, grind =]
theorem PolydiscSchur.smulCircle_apply {d : ℕ} (η : Circle) (f : PolydiscSchur d)
    (z : Fin d → ℂ) : (f.smulCircle η) z = (η : ℂ) * f z := rfl

/-! ### 2. Linear Fractional Maps $\mathcal{G}_A$, Auxiliary Vectors, and Defect Identities -/

/-- The scalar denominator $1 - A_{11} z$ of the $2 \times 2$ linear fractional map
$\mathcal{G}_A(z)$. -/
def lftDenominator2 (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  1 - A 1 1 * z

theorem lftDenominator2_def (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    lftDenominator2 A z = 1 - A 1 1 * z := rfl

/-- The $2 \times 2$ linear fractional value
$\mathcal{G}_A(z) = A_{00} + \frac{A_{01} A_{10} z}{1 - A_{11} z}$. -/
def lftValue2 (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  A 0 0 + A 0 1 * z * (lftDenominator2 A z)⁻¹ * A 1 0

theorem lftValue2_def (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    lftValue2 A z = A 0 0 + A 0 1 * z * (lftDenominator2 A z)⁻¹ * A 1 0 := rfl

/-- Auxiliary scalar $\tilde{\gamma}_2(A, z) = (1 - A_{11} z)^{-1} A_{10}$ for $2 \times 2$
matrices. -/
def lftGamma2 (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (lftDenominator2 A z)⁻¹ * A 1 0

theorem lftGamma2_def (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    lftGamma2 A z = (lftDenominator2 A z)⁻¹ * A 1 0 := rfl

/-- Auxiliary vector $\tilde{\eta}_2(A, z) = (1, z \tilde{\gamma}_2(A, z))^T \in \mathbb{C}^2$. -/
def lftEta2 (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Fin 2 → ℂ :=
  ![1, z * lftGamma2 A z]

theorem lftEta2_def (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    lftEta2 A z = ![1, z * lftGamma2 A z] := rfl

private lemma dotProduct_star_vecMul_conjTranspose {n : ℕ} (x y : Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    dotProduct (star x ᵥ* Bᴴ) y = dotProduct (star (B *ᵥ x)) y := by
  congr 1
  rw [Matrix.star_mulVec]

/-- Exact two-point defect identity for $2 \times 2$ linear fractional maps:
$$1 - \overline{\mathcal{G}_B(w)} \mathcal{G}_A(z) =
(1 - \bar{w} z) \overline{\tilde{\gamma}_2(B, w)} \tilde{\gamma}_2(A, z) +
\tilde{\eta}_2(B, w)^* (I_2 - B^* A) \tilde{\eta}_2(A, z).$$ -/
theorem lftDefectIdentity2 (A B : Matrix (Fin 2) (Fin 2) ℂ) {z w : ℂ}
    (hz : lftDenominator2 A z ≠ 0) (hw : lftDenominator2 B w ≠ 0) :
    1 - starRingEnd ℂ (lftValue2 B w) * lftValue2 A z =
      (1 - starRingEnd ℂ w * z) * starRingEnd ℂ (lftGamma2 B w) * lftGamma2 A z +
        dotProduct (star (lftEta2 B w)) ((1 - Bᴴ * A) *ᵥ lftEta2 A z) := by
  have hmulVec (M : Matrix (Fin 2) (Fin 2) ℂ) {t : ℂ} (ht : lftDenominator2 M t ≠ 0) :
      M *ᵥ lftEta2 M t = ![lftValue2 M t, lftGamma2 M t] := by
    have ht' : 1 - M 1 1 * t ≠ 0 := ht
    have hrow1 : M 1 0 + M 1 1 * (t * lftGamma2 M t) = lftGamma2 M t := by
      simp only [lftGamma2, lftDenominator2]
      field_simp [ht']
      ring
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lftEta2, lftValue2, lftGamma2,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      change M 0 0 + M 0 1 * (t * ((lftDenominator2 M t)⁻¹ * M 1 0)) =
        M 0 0 + M 0 1 * t * (lftDenominator2 M t)⁻¹ * M 1 0
      ring
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lftEta2] using hrow1
  have hA0 := hmulVec A hz
  have hB0 := hmulVec B hw
  have hquad :
      dotProduct (star (lftEta2 B w)) ((1 - Bᴴ * A) *ᵥ lftEta2 A z) =
        dotProduct (star (lftEta2 B w)) (lftEta2 A z) -
          dotProduct (star (B *ᵥ lftEta2 B w)) (A *ᵥ lftEta2 A z) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, dotProduct_star_vecMul_conjTranspose]
  rw [hquad, hA0, hB0]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, lftEta2,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul, map_mul]
  ring

private lemma conj_mul_self_eq_ofReal_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]

private lemma dotProduct_star_self_re {n : ℕ} (v : Fin n → ℂ) :
    (dotProduct (star v) v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [RCLike.star_def] using conj_mul_self_eq_ofReal_sq (v i)
  rw [Pi.star_apply, h1, Complex.ofReal_re]

private lemma quadForm_defect_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : ‖A‖ ≤ 1)
    (v : Fin n → ℂ) : 0 ≤ (dotProduct (star v) ((1 - Aᴴ * A) *ᵥ v)).re := by
  have hnorm := hA
  rw [Matrix.cstar_norm_def] at hnorm
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hAu : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) u‖ ≤ ‖u‖ := by
    calc ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) u‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have hsq : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hAu 2
  have hu_sq : (‖u‖ ^ 2 : ℝ) = (dotProduct (star v) v).re := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct_star_self_re]
  have hAu_sq : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) u‖ ^ 2 =
      (dotProduct (star (A *ᵥ v)) (A *ᵥ v)).re := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct_star_self_re]
    simp [u]
  have hre : (dotProduct (star v) ((1 - Aᴴ * A) *ᵥ v)).re =
      ‖u‖ ^ 2 - ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) u‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, dotProduct_star_vecMul_conjTranspose, Complex.sub_re, hu_sq, hAu_sq]
  linarith

private lemma re_one_sub_conj_mul_self {z : ℂ} (hz : z ∈ unitDisc) :
    0 ≤ 1 - (starRingEnd ℂ z * z).re := by
  rw [conj_mul_self_eq_ofReal_sq, Complex.ofReal_re]
  have : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma re_defect_weight_mul (z g : ℂ) :
    ((1 - starRingEnd ℂ z * z) * starRingEnd ℂ g * g).re =
      (1 - (starRingEnd ℂ z * z).re) * ‖g‖ ^ 2 := by
  rw [mul_assoc, conj_mul_self_eq_ofReal_sq g, conj_mul_self_eq_ofReal_sq z]
  norm_cast

private lemma re_one_sub_normSq (w : ℂ) :
    (1 - starRingEnd ℂ w * w).re = 1 - ‖w‖ ^ 2 := by
  rw [conj_mul_self_eq_ofReal_sq w]
  norm_cast

/-- When $\|A\| \le 1$ and $\|z\| < 1$, the $2 \times 2$ LFT denominator $1 - A_{11} z$ is nonzero
and $\|\mathcal{G}_A(z)\| \le 1$. -/
theorem lftDenominator2_ne_zero_of_norm_le_one {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : ‖A‖ ≤ 1)
    {z : ℂ} (hz : z ∈ unitDisc) : lftDenominator2 A z ≠ 0 := by
  have h11 : ‖A 1 1‖ ≤ 1 := (Matrix.norm_apply_le_l2_opNorm A 1 1).trans hA
  have hlt : ‖A 1 1 * z‖ < 1 := by
    rw [norm_mul]
    calc ‖A 1 1‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right h11 (norm_nonneg z)
      _ < 1 := by simpa using mem_unitDisc_iff.mp hz
  intro h0
  have heq : A 1 1 * z = 1 := by
    rw [lftDenominator2] at h0
    linear_combination -h0
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

theorem lftValue2_norm_le_one {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : ‖A‖ ≤ 1)
    {z : ℂ} (hz : z ∈ unitDisc) : ‖lftValue2 A z‖ ≤ 1 := by
  have hden := lftDenominator2_ne_zero_of_norm_le_one hA hz
  have hid := lftDefectIdentity2 A A hden hden
  have h1z := re_one_sub_conj_mul_self hz
  have h2 := quadForm_defect_nonneg hA (lftEta2 A z)
  have h1re := congrArg Complex.re hid
  rw [re_one_sub_normSq, Complex.add_re, re_defect_weight_mul] at h1re
  have hnonneg : 0 ≤ 1 - ‖lftValue2 A z‖ ^ 2 := by
    rw [h1re]
    exact add_nonneg (mul_nonneg h1z (sq_nonneg _)) h2
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)

/-- The lower-right $2 \times 2$ block of a $3 \times 3$ matrix $A$. -/
def lftMatrix22 (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ A i.succ j.succ

theorem lftMatrix22_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    lftMatrix22 A = Matrix.of fun i j ↦ A i.succ j.succ := rfl

@[simp, grind =]
theorem lftMatrix22_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 2) :
    lftMatrix22 A i j = A i.succ j.succ := rfl

/-- When $\|A\| \le 1$ ($A \in M_3(\mathbb{C})$), its lower-right $2 \times 2$ block satisfies
$\|\mathrm{lftMatrix22}(A)\| \le 1$ and hence $\pi_{2,2}(\mathrm{lftMatrix22}(A)) \in
\Gamma_{E(2;2;1,1)}$. -/
theorem norm_lftMatrix22_le {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : ‖A‖ ≤ 1) :
    ‖lftMatrix22 A‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let w : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![0, v.ofLp 0, v.ofLp 1]
  have hw_norm : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [w, Fin.sum_univ_three, Fin.sum_univ_two]
  have hAw_norm : ‖(Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A) w‖ ≤ ‖w‖ := by
    have hA' := hA
    rw [Matrix.cstar_norm_def] at hA'
    calc ‖(Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A) w‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hA' (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hsub_le : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (lftMatrix22 A)) v‖ ^ 2 ≤
      ‖(Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A) w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, lftMatrix22, Matrix.of_apply, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add]
    have h1 : A 1 1 * v.ofLp 0 + A 1 2 * v.ofLp 1 =
        A (0 : Fin 2).succ (0 : Fin 2).succ * v.ofLp 0 +
          A (0 : Fin 2).succ (1 : Fin 2).succ * v.ofLp 1 := rfl
    have h2 : A 2 1 * v.ofLp 0 + A 2 2 * v.ofLp 1 =
        A (1 : Fin 2).succ (0 : Fin 2).succ * v.ofLp 0 +
          A (1 : Fin 2).succ (1 : Fin 2).succ * v.ofLp 1 := rfl
    rw [← h1, ← h2]
    linarith [sq_nonneg ‖A 0 1 * v.ofLp 0 + A 0 2 * v.ofLp 1‖]
  have hsq : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (lftMatrix22 A)) v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    hsub_le.trans ((pow_le_pow_left₀ (norm_nonneg _) hAw_norm 2).trans_eq (by rw [hw_norm]))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The determinant $\det(C(z_1, z_2, A)) = \det(I_2 - A_{22}\,\mathrm{diag}(z_1, z_2))$ for
$A \in M_3(\mathbb{C})$. -/
def lftDenominator3 (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : ℂ :=
  (1 - lftMatrix22 A * Matrix.diagonal ![z₁, z₂]).det

theorem lftDenominator3_def (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) :
    lftDenominator3 A z₁ z₂ = (1 - lftMatrix22 A * Matrix.diagonal ![z₁, z₂]).det := rfl

theorem lftDenominator3_eq (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) :
    lftDenominator3 A z₁ z₂ =
      1 - A 1 1 * z₁ - A 2 2 * z₂ + (A 1 1 * A 2 2 - A 1 2 * A 2 1) * z₁ * z₂ := by
  rw [lftDenominator3, det_one_sub_mul_diag2]
  simp [tetrablockMap, lftMatrix22, Matrix.det_fin_two]

/-- When $\|A\| \le 1$ ($A \in M_3(\mathbb{C})$) and $(z_1, z_2) \in \mathbb{D}^2$, the
$2 \times 2$ determinant $\det(C(z_1, z_2, A))$ is nonzero. -/
theorem lftDenominator3_ne_zero_of_norm_le_one {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : ‖A‖ ≤ 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ unitDisc) (hz₂ : z₂ ∈ unitDisc) :
    lftDenominator3 A z₁ z₂ ≠ 0 := by
  have h22 : lftMatrix22 A ∈ {B : Matrix (Fin 2) (Fin 2) ℂ |
      structuredSingularValue diagSubspace2 B ≤ 1} :=
    (structuredSingularValue_le_opNorm diagSubspace2 _).trans (norm_lftMatrix22_le hA)
  have htet : tetrablockMap (lftMatrix22 A) ∈ closedTetrablock := ⟨lftMatrix22 A, h22, rfl⟩
  rw [lftDenominator3, det_one_sub_mul_diag2]
  exact mem_closedTetrablock_iff.mp htet z₁ hz₁ z₂ hz₂

/-- The auxiliary vector $\tilde{\gamma}(A; z_1, z_2) =
(I_2 - A_{22}\,\mathrm{diag}(z_1, z_2))^{-1} (A_{10}, A_{20})^T \in \mathbb{C}^2$ written
explicitly via Cramer's rule (`Rich_Structure-2.tex` line 283). -/
def lftGamma3 (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : Fin 2 → ℂ :=
  ![((1 - A 2 2 * z₂) * A 1 0 + z₂ * A 1 2 * A 2 0) / lftDenominator3 A z₁ z₂,
    ((1 - A 1 1 * z₁) * A 2 0 + z₁ * A 2 1 * A 1 0) / lftDenominator3 A z₁ z₂]

theorem lftGamma3_def (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) :
    lftGamma3 A z₁ z₂ =
      ![((1 - A 2 2 * z₂) * A 1 0 + z₂ * A 1 2 * A 2 0) / lftDenominator3 A z₁ z₂,
        ((1 - A 1 1 * z₁) * A 2 0 + z₁ * A 2 1 * A 1 0) / lftDenominator3 A z₁ z₂] := rfl

/-- The auxiliary vector $\tilde{\eta}(A; z_1, z_2) = (1, z_1 \tilde{\gamma}_1,
z_2 \tilde{\gamma}_2)^T \in \mathbb{C}^3$ (`\label{ett}`). -/
def lftEta3 (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : Fin 3 → ℂ :=
  ![1, z₁ * lftGamma3 A z₁ z₂ 0, z₂ * lftGamma3 A z₁ z₂ 1]

theorem lftEta3_def (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) :
    lftEta3 A z₁ z₂ = ![1, z₁ * lftGamma3 A z₁ z₂ 0, z₂ * lftGamma3 A z₁ z₂ 1] := rfl

/-- The $3 \times 3$ linear fractional transformation $\mathcal{G}_A(z_1, z_2) =
A_{00} + A_{01} z_1 \tilde{\gamma}_1 + A_{02} z_2 \tilde{\gamma}_2$ (`\label{mathcalGG}`). -/
def lftValue3 (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) : ℂ :=
  A 0 0 + A 0 1 * (z₁ * lftGamma3 A z₁ z₂ 0) + A 0 2 * (z₂ * lftGamma3 A z₁ z₂ 1)

theorem lftValue3_def (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ : ℂ) :
    lftValue3 A z₁ z₂ =
      A 0 0 + A 0 1 * (z₁ * lftGamma3 A z₁ z₂ 0) + A 0 2 * (z₂ * lftGamma3 A z₁ z₂ 1) := rfl

private lemma mulVec_lftEta3 (A : Matrix (Fin 3) (Fin 3) ℂ) {z₁ z₂ : ℂ}
    (hd : lftDenominator3 A z₁ z₂ ≠ 0) :
    A *ᵥ lftEta3 A z₁ z₂ = ![lftValue3 A z₁ z₂, lftGamma3 A z₁ z₂ 0, lftGamma3 A z₁ z₂ 1] := by
  have hden_eq := lftDenominator3_eq A z₁ z₂
  have hr1 : A 1 0 + A 1 1 * (z₁ * lftGamma3 A z₁ z₂ 0) + A 1 2 * (z₂ * lftGamma3 A z₁ z₂ 1) =
      lftGamma3 A z₁ z₂ 0 := by
    simp only [lftGamma3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]
    linear_combination A 1 0 * hden_eq
  have hr2 : A 2 0 + A 2 1 * (z₁ * lftGamma3 A z₁ z₂ 0) + A 2 2 * (z₂ * lftGamma3 A z₁ z₂ 1) =
      lftGamma3 A z₁ z₂ 1 := by
    simp only [lftGamma3, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]
    linear_combination A 2 0 * hden_eq
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lftEta3, lftValue3]
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lftEta3, add_assoc] using hr1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lftEta3, add_assoc] using hr2

/-- Exact two-point defect identity for $3 \times 3$ linear fractional maps:
$$1 - \overline{\mathcal{G}_B(w_1, w_2)} \mathcal{G}_A(z_1, z_2) =
(1 - \bar{w}_1 z_1) \overline{\tilde{\gamma}_1(B; w_1, w_2)} \tilde{\gamma}_1(A; z_1, z_2) +
(1 - \bar{w}_2 z_2) \overline{\tilde{\gamma}_2(B; w_1, w_2)} \tilde{\gamma}_2(A; z_1, z_2) +
\tilde{\eta}(B; w_1, w_2)^* (I_3 - B^* A) \tilde{\eta}(A; z_1, z_2).$$ -/
theorem lftDefectIdentity3 (A B : Matrix (Fin 3) (Fin 3) ℂ) {z₁ z₂ w₁ w₂ : ℂ}
    (hz : lftDenominator3 A z₁ z₂ ≠ 0) (hw : lftDenominator3 B w₁ w₂ ≠ 0) :
    1 - starRingEnd ℂ (lftValue3 B w₁ w₂) * lftValue3 A z₁ z₂ =
      (1 - starRingEnd ℂ w₁ * z₁) * starRingEnd ℂ (lftGamma3 B w₁ w₂ 0) * lftGamma3 A z₁ z₂ 0 +
      (1 - starRingEnd ℂ w₂ * z₂) * starRingEnd ℂ (lftGamma3 B w₁ w₂ 1) * lftGamma3 A z₁ z₂ 1 +
        dotProduct (star (lftEta3 B w₁ w₂)) ((1 - Bᴴ * A) *ᵥ lftEta3 A z₁ z₂) := by
  have hquad :
      dotProduct (star (lftEta3 B w₁ w₂)) ((1 - Bᴴ * A) *ᵥ lftEta3 A z₁ z₂) =
        dotProduct (star (lftEta3 B w₁ w₂)) (lftEta3 A z₁ z₂) -
          dotProduct (star (B *ᵥ lftEta3 B w₁ w₂)) (A *ᵥ lftEta3 A z₁ z₂) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, dotProduct_star_vecMul_conjTranspose]
  rw [hquad, mulVec_lftEta3 A hz, mulVec_lftEta3 B hw]
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, RCLike.star_def, lftEta3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, one_mul, map_mul]
  ring

/-- When $\|A\| \le 1$ ($A \in M_3(\mathbb{C})$) and $(z_1, z_2) \in \mathbb{D}^2$,
$\|\mathcal{G}_A(z_1, z_2)\| \le 1$. -/
theorem lftValue3_norm_le_one {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : ‖A‖ ≤ 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ unitDisc) (hz₂ : z₂ ∈ unitDisc) :
    ‖lftValue3 A z₁ z₂‖ ≤ 1 := by
  have hden := lftDenominator3_ne_zero_of_norm_le_one hA hz₁ hz₂
  have hid := lftDefectIdentity3 A A hden hden
  have h1z₁ := re_one_sub_conj_mul_self hz₁
  have h1z₂ := re_one_sub_conj_mul_self hz₂
  have hquad_nonneg := quadForm_defect_nonneg hA (lftEta3 A z₁ z₂)
  have hre := congrArg Complex.re hid
  rw [re_one_sub_normSq, Complex.add_re, Complex.add_re, re_defect_weight_mul,
    re_defect_weight_mul] at hre
  have hnonneg : 0 ≤ 1 - ‖lftValue3 A z₁ z₂‖ ^ 2 := by
    rw [hre]
    exact add_nonneg (add_nonneg (mul_nonneg h1z₁ (sq_nonneg _)) (mul_nonneg h1z₂ (sq_nonneg _)))
      hquad_nonneg
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)

/-! ### 3. The $SE$ Map Between $\mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$ and
$\mathcal{S}_3(\mathbb{C}, \mathbb{C})$ (Section 2) -/

private lemma differentiableOn_polydisc_coord (k : Fin 3) :
    DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ p k) (unitPolydisc 3) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k).differentiableOn

private lemma differentiableOn_schur_entry_polydisc (F : MatricialSchur 3) (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ F (p 2) i j) (unitPolydisc 3) :=
  (F.entry_differentiableOn i j).comp (differentiableOn_polydisc_coord 2) fun _ hp ↦
    mem_unitDisc_iff.mpr (hp 2)

private lemma differentiableOn_lftDenominator3 (F : MatricialSchur 3) :
    DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ lftDenominator3 (F (p 2)) (p 0) (p 1))
      (unitPolydisc 3) := by
  have hp0 := differentiableOn_polydisc_coord 0
  have hp1 := differentiableOn_polydisc_coord 1
  have hent := differentiableOn_schur_entry_polydisc F
  have hcongr : Set.EqOn
      (fun p : Fin 3 → ℂ ↦ lftDenominator3 (F (p 2)) (p 0) (p 1))
      (fun p : Fin 3 → ℂ ↦ 1 - F (p 2) 1 1 * p 0 - F (p 2) 2 2 * p 1 +
        (F (p 2) 1 1 * F (p 2) 2 2 - F (p 2) 1 2 * F (p 2) 2 1) * p 0 * p 1)
      (unitPolydisc 3) := fun _ _ ↦ lftDenominator3_eq _ _ _
  refine (DifferentiableOn.congr ?_ hcongr)
  exact ((((differentiableOn_const 1).sub ((hent 1 1).mul hp0)).sub
    ((hent 2 2).mul hp1)).add (((((hent 1 1).mul (hent 2 2)).sub
    ((hent 1 2).mul (hent 2 1))).mul hp0).mul hp1))

/-- Holomorphy of $\tilde{\gamma}_1, \tilde{\gamma}_2$ on $\mathbb{D}^3$ for any
$F \in \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3)$. -/
theorem differentiableOn_lftGamma3 (F : MatricialSchur 3) (idx : Fin 2) :
    DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ lftGamma3 (F (p 2)) (p 0) (p 1) idx)
      (unitPolydisc 3) := by
  have hp0 := differentiableOn_polydisc_coord 0
  have hp1 := differentiableOn_polydisc_coord 1
  have hent := differentiableOn_schur_entry_polydisc F
  have hden := differentiableOn_lftDenominator3 F
  have hnz : ∀ p ∈ unitPolydisc 3, lftDenominator3 (F (p 2)) (p 0) (p 1) ≠ 0 := fun p hp ↦
    lftDenominator3_ne_zero_of_norm_le_one (F.norm_le_one (mem_unitDisc_iff.mpr (hp 2)))
      (mem_unitDisc_iff.mpr (hp 0)) (mem_unitDisc_iff.mpr (hp 1))
  have hinv : DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ (lftDenominator3 (F (p 2)) (p 0) (p 1))⁻¹)
      (unitPolydisc 3) := hden.inv hnz
  fin_cases idx
  · refine DifferentiableOn.congr (DifferentiableOn.mul ?_ hinv) fun _ _ ↦ (div_eq_mul_inv _ _).symm
    exact (((differentiableOn_const 1).sub ((hent 2 2).mul hp1)).mul (hent 1 0)).add
      ((hp1.mul (hent 1 2)).mul (hent 2 0))
  · refine DifferentiableOn.congr (DifferentiableOn.mul ?_ hinv) fun _ _ ↦ (div_eq_mul_inv _ _).symm
    exact (((differentiableOn_const 1).sub ((hent 1 1).mul hp0)).mul (hent 2 0)).add
      ((hp0.mul (hent 2 1)).mul (hent 1 0))

/-- Holomorphy of $\mathcal{G}_{F(\lambda)}(z_1, z_2)$ on $\mathbb{D}^3$. -/
theorem differentiableOn_lftValue3 (F : MatricialSchur 3) :
    DifferentiableOn ℂ (fun p : Fin 3 → ℂ ↦ lftValue3 (F (p 2)) (p 0) (p 1))
      (unitPolydisc 3) := by
  have hp0 := differentiableOn_polydisc_coord 0
  have hp1 := differentiableOn_polydisc_coord 1
  have hent := differentiableOn_schur_entry_polydisc F
  exact ((hent 0 0).add ((hent 0 1).mul (hp0.mul (differentiableOn_lftGamma3 F 0)))).add
    ((hent 0 2).mul (hp1.mul (differentiableOn_lftGamma3 F 1)))

/-- The $SE$ map $SE : \mathcal{S}_1(\mathbb{C}^3, \mathbb{C}^3) \to
\mathcal{S}_3(\mathbb{C}, \mathbb{C})$ defined by
$SE(F)(z_1, z_2, \lambda) = -\mathcal{G}_{F(\lambda)}(z_1, z_2)$ (Definition 2.1 and
Proposition 2.2). -/
def seMap (F : MatricialSchur 3) : PolydiscSchur 3 where
  toFun := fun p ↦ -lftValue3 (F (p 2)) (p 0) (p 1)
  differentiableOn' := (differentiableOn_lftValue3 F).neg
  norm_le_one' := fun p hp ↦ by
    rw [norm_neg]
    exact lftValue3_norm_le_one (F.norm_le_one (mem_unitDisc_iff.mpr (hp 2)))
      (mem_unitDisc_iff.mpr (hp 0)) (mem_unitDisc_iff.mpr (hp 1))

theorem seMap_def (F : MatricialSchur 3) (p : Fin 3 → ℂ) :
    seMap F p = -lftValue3 (F (p 2)) (p 0) (p 1) := rfl

@[simp, grind =]
theorem seMap_apply (F : MatricialSchur 3) (z₁ z₂ w : ℂ) :
    seMap F ![z₁, z₂, w] = -lftValue3 (F w) z₁ z₂ := rfl

/-- Degeneracy case of Remark 2.3 (column zero): if $F_{10}(w) = F_{20}(w) = 0$,
then $SE(F)(z_1, z_2, w) = -F_{00}(w)$. -/
theorem seMap_eq_neg_topLeft_of_col_zero (F : MatricialSchur 3) {w z₁ z₂ : ℂ}
    (h10 : F w 1 0 = 0) (h20 : F w 2 0 = 0) :
    seMap F ![z₁, z₂, w] = -F w 0 0 := by
  simp [seMap_apply, lftValue3, lftGamma3, h10, h20]

/-- Degeneracy case of Remark 2.3 (row zero): if $F_{01}(w) = F_{02}(w) = 0$,
then $SE(F)(z_1, z_2, w) = -F_{00}(w)$. -/
theorem seMap_eq_neg_topLeft_of_row_zero (F : MatricialSchur 3) {w z₁ z₂ : ℂ}
    (h01 : F w 0 1 = 0) (h02 : F w 0 2 = 0) :
    seMap F ![z₁, z₂, w] = -F w 0 0 := by
  simp [seMap_apply, lftValue3, h01, h02]

/-- Diagonal restriction $SE(F)(z, z, \lambda)$ yields a bivariate Schur function in
$\mathcal{S}_2(\mathbb{C}, \mathbb{C})$ (Remark 2.3). -/
def seMapDiag (F : MatricialSchur 3) : PolydiscSchur 2 where
  toFun := fun p ↦ seMap F ![p 0, p 0, p 1]
  differentiableOn' := by
    let incl : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
      ContinuousLinearMap.pi ![
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0,
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0,
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1]
    have hcomp : (fun p : Fin 2 → ℂ ↦ seMap F ![p 0, p 0, p 1]) = (seMap F) ∘ incl := by
      ext p
      have heq : incl p = ![p 0, p 0, p 1] := by
        ext k
        fin_cases k <;> rfl
      rw [Function.comp_apply, heq]
    rw [hcomp]
    refine (seMap F).differentiableOn.comp incl.differentiableOn fun p hp k ↦ ?_
    fin_cases k
    · exact hp 0
    · exact hp 0
    · exact hp 1
  norm_le_one' := fun p hp ↦ (seMap F).norm_le_one fun k ↦ by
    fin_cases k
    · exact hp 0
    · exact hp 0
    · exact hp 1

theorem seMapDiag_def (F : MatricialSchur 3) (p : Fin 2 → ℂ) :
    seMapDiag F p = seMap F ![p 0, p 0, p 1] := rfl

/-- Gauge covariance of `seMap`: multiplying on the left by $\mathrm{diag}(\eta_1, \eta_2, \eta_3)$
and on the right by $\mathrm{diag}(1, \bar{\eta}_2, \bar{\eta}_3)$ multiplies $SE(F)$ by
$\eta_1$ (used in Proposition 4.10). -/
theorem seMap_diagGauge3 (F : MatricialSchur 3) (η₁ η₂ η₃ : Circle) (z₁ z₂ w : ℂ) :
    seMap (F.diagGauge3 η₁ η₂ η₃) ![z₁, z₂, w] = (η₁ : ℂ) * seMap F ![z₁, z₂, w] := by
  have h2 : (η₂ : ℂ) * starRingEnd ℂ (η₂ : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; norm_num
  have h3 : (η₃ : ℂ) * starRingEnd ℂ (η₃ : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; norm_num
  have h2' : starRingEnd ℂ (η₂ : ℂ) * (η₂ : ℂ) = 1 := by rw [mul_comm, h2]
  have h3' : starRingEnd ℂ (η₃ : ℂ) * (η₃ : ℂ) = 1 := by rw [mul_comm, h3]
  have hden : lftDenominator3 (F.diagGauge3 η₁ η₂ η₃ w) z₁ z₂ = lftDenominator3 (F w) z₁ z₂ := by
    rw [lftDenominator3_eq, lftDenominator3_eq]
    simp only [MatricialSchur.diagGauge3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add]
    calc 1 - (η₂ : ℂ) * F w 1 1 * starRingEnd ℂ (η₂ : ℂ) * z₁ -
          (η₃ : ℂ) * F w 2 2 * starRingEnd ℂ (η₃ : ℂ) * z₂ +
          ((η₂ : ℂ) * F w 1 1 * starRingEnd ℂ (η₂ : ℂ) *
            ((η₃ : ℂ) * F w 2 2 * starRingEnd ℂ (η₃ : ℂ)) -
          (η₂ : ℂ) * F w 1 2 * starRingEnd ℂ (η₃ : ℂ) *
            ((η₃ : ℂ) * F w 2 1 * starRingEnd ℂ (η₂ : ℂ))) * z₁ * z₂
        = 1 - ((η₂ : ℂ) * starRingEnd ℂ (η₂ : ℂ)) * F w 1 1 * z₁ -
            ((η₃ : ℂ) * starRingEnd ℂ (η₃ : ℂ)) * F w 2 2 * z₂ +
            (((η₂ : ℂ) * starRingEnd ℂ (η₂ : ℂ)) * ((η₃ : ℂ) * starRingEnd ℂ (η₃ : ℂ)) *
              (F w 1 1 * F w 2 2 - F w 1 2 * F w 2 1)) * z₁ * z₂ := by ring
      _ = 1 - F w 1 1 * z₁ - F w 2 2 * z₂ + (F w 1 1 * F w 2 2 - F w 1 2 * F w 2 1) * z₁ * z₂ := by
            rw [h2, h3]; ring
  have hg0 : lftGamma3 (F.diagGauge3 η₁ η₂ η₃ w) z₁ z₂ 0 =
      (η₂ : ℂ) * lftGamma3 (F w) z₁ z₂ 0 := by
    change ((1 - F.diagGauge3 η₁ η₂ η₃ w 2 2 * z₂) * F.diagGauge3 η₁ η₂ η₃ w 1 0 +
        z₂ * F.diagGauge3 η₁ η₂ η₃ w 1 2 * F.diagGauge3 η₁ η₂ η₃ w 2 0) /
        lftDenominator3 (F.diagGauge3 η₁ η₂ η₃ w) z₁ z₂ = _
    rw [hden]
    simp only [lftGamma3, Matrix.cons_val_zero, MatricialSchur.diagGauge3, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    calc ((1 - (η₃ : ℂ) * F w 2 2 * starRingEnd ℂ (η₃ : ℂ) * z₂) * ((η₂ : ℂ) * F w 1 0) +
          z₂ * ((η₂ : ℂ) * F w 1 2 * starRingEnd ℂ (η₃ : ℂ)) * ((η₃ : ℂ) * F w 2 0)) /
          lftDenominator3 (F w) z₁ z₂
        = (η₂ : ℂ) * (((1 - ((η₃ : ℂ) * starRingEnd ℂ (η₃ : ℂ)) * F w 2 2 * z₂) * F w 1 0 +
            z₂ * F w 1 2 * (starRingEnd ℂ (η₃ : ℂ) * (η₃ : ℂ)) * F w 2 0) /
            lftDenominator3 (F w) z₁ z₂) := by ring
      _ = (η₂ : ℂ) * (((1 - F w 2 2 * z₂) * F w 1 0 + z₂ * F w 1 2 * F w 2 0) /
            lftDenominator3 (F w) z₁ z₂) := by rw [h3, h3']; ring
  have hg1 : lftGamma3 (F.diagGauge3 η₁ η₂ η₃ w) z₁ z₂ 1 =
      (η₃ : ℂ) * lftGamma3 (F w) z₁ z₂ 1 := by
    change ((1 - F.diagGauge3 η₁ η₂ η₃ w 1 1 * z₁) * F.diagGauge3 η₁ η₂ η₃ w 2 0 +
        z₁ * F.diagGauge3 η₁ η₂ η₃ w 2 1 * F.diagGauge3 η₁ η₂ η₃ w 1 0) /
        lftDenominator3 (F.diagGauge3 η₁ η₂ η₃ w) z₁ z₂ = _
    rw [hden]
    simp only [lftGamma3, Matrix.cons_val_one, MatricialSchur.diagGauge3, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    calc ((1 - (η₂ : ℂ) * F w 1 1 * starRingEnd ℂ (η₂ : ℂ) * z₁) * ((η₃ : ℂ) * F w 2 0) +
          z₁ * ((η₃ : ℂ) * F w 2 1 * starRingEnd ℂ (η₂ : ℂ)) * ((η₂ : ℂ) * F w 1 0)) /
          lftDenominator3 (F w) z₁ z₂
        = (η₃ : ℂ) * (((1 - ((η₂ : ℂ) * starRingEnd ℂ (η₂ : ℂ)) * F w 1 1 * z₁) * F w 2 0 +
            z₁ * F w 2 1 * (starRingEnd ℂ (η₂ : ℂ) * (η₂ : ℂ)) * F w 1 0) /
            lftDenominator3 (F w) z₁ z₂) := by ring
      _ = (η₃ : ℂ) * (((1 - F w 1 1 * z₁) * F w 2 0 + z₁ * F w 2 1 * F w 1 0) /
            lftDenominator3 (F w) z₁ z₂) := by rw [h2, h2']; ring
  simp only [seMap_apply, lftValue3, hg0, hg1]
  simp only [MatricialSchur.diagGauge3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  calc -((η₁ : ℂ) * F w 0 0 +
        (η₁ : ℂ) * F w 0 1 * starRingEnd ℂ (η₂ : ℂ) * (z₁ * ((η₂ : ℂ) * lftGamma3 (F w) z₁ z₂ 0)) +
        (η₁ : ℂ) * F w 0 2 * starRingEnd ℂ (η₃ : ℂ) * (z₂ * ((η₃ : ℂ) * lftGamma3 (F w) z₁ z₂ 1)))
      = (η₁ : ℂ) * -(F w 0 0 +
          F w 0 1 * (starRingEnd ℂ (η₂ : ℂ) * (η₂ : ℂ)) * (z₁ * lftGamma3 (F w) z₁ z₂ 0) +
          F w 0 2 * (starRingEnd ℂ (η₃ : ℂ) * (η₃ : ℂ)) * (z₂ * lftGamma3 (F w) z₁ z₂ 1)) := by ring
    _ = (η₁ : ℂ) * -(F w 0 0 + F w 0 1 * (z₁ * lftGamma3 (F w) z₁ z₂ 0) +
          F w 0 2 * (z₂ * lftGamma3 (F w) z₁ z₂ 1)) := by rw [h2', h3']; ring

end Papers.arxiv_2511_01648
