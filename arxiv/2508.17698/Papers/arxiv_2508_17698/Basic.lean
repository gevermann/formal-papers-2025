module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kojin, Shuhei Kuwahara, Michio Seto,
   "Indefinite structure of the Bergman kernel on the open unit disk", arXiv:2508.17698 (v1),
   https://arxiv.org/abs/2508.17698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order

/-!
# Indefinite Bergman Kernel Foundations on the Open Unit Disk

Defines the core algebraic, Hilbert-Krein, and birational-map primitives for formalizing
Kenta Kojin, Shuhei Kuwahara, and Michio Seto, *Indefinite structure of the Bergman kernel on the
open unit disk* (`arXiv:2508.17698v1`, `seto_20250822_arxiv.tex`):

- The reproducing kernel `bergmanKernelDisk` ($k(z, \lambda) = (1 - \overline{\lambda} z)^{-2}$),
  the nonlinear embedding `phiMap` ($\Phi(\lambda) = (\sqrt{2}\lambda, \lambda^2)^\top$), and the
  Pick kernel matrix `bergmanPickMatrix` ($M_\Phi(\lambda_1, \lambda_2; \mu_1, \mu_2)$).
- The indefinite inner product space
  $\mathcal{K} = (\mathbb{C}^2, \langle \cdot, \cdot \rangle_{\mathcal{K}})$ (`kInner`, linear
  in its first argument and conjugate-linear in its second), neutral vectors `IsKNeutral`, the
  $\sharp$-adjoint `kSharp` ($T^\sharp = J T^* J$), $\sharp$-unitary matrices `IsKSharpUnitary`,
  and $\mathcal{K}$-contractions `IsKContraction`.
- The hyperbolic ball `omegaBall` ($\Omega$), punctured slit domain `omegaSlit`
  ($\Omega_{\mathbf{a}}$), defect parameter `sParam` ($s_{\mathbf{a}}$), literal birational map
  `biratMap` ($\varphi_{\mathbf{a}}$), and Rudin's unified birational automorphism formula
  `rudinPhi`.

## Main declarations

* `kInner`, `IsKNeutral`, `kSharp`,
  `IsKSharpUnitary`, `IsKContraction`: indefinite inner
  product, adjoint, unitarity, and contraction predicates on $\mathbb{C}^2$.
* `bergmanKernelDisk`, `phiMap`,
  `one_sub_kInner_phiMap`,
  `bergmanKernelDisk_eq_inv_one_sub_kInner`,
  `bergmanPickMatrix`: Bergman kernel factorization and $2 \times 2$ Pick
  matrix $M_\Phi$.
* `omegaBall`, `omegaSlit`, `sParam`,
  `biratProj`, `biratMap`, `rudinPhi`,
  `rudinPhi_eq_biratMap`: hyperbolic unit ball and birational self-maps.

## Source correspondence

* Section 1 (`seto_20250822_arxiv.tex`, lines 142–184): `bergmanKernelDisk`, `phiMap`, `kInner`,
  `one_sub_kInner_phiMap`, `bergmanKernelDisk_eq_inv_one_sub_kInner`, `bergmanPickMatrix`.
* Section 3 (`seto_20250822_arxiv.tex`, lines 340–366): `omegaBall`, `IsKNeutral`, `biratProj`,
  `biratCompProj`, `sParam`, `biratMap`, `rudinPhi`, `omegaSlit`, `kSharp`, `IsKSharpUnitary`.
* Section 5 (`seto_20250822_arxiv.tex`, lines 617–619): `IsKContraction`.

## Formalization Notes

None for the definitions; see `BirationalMaps.lean`, `PickMatrices.lean`, and
`README.md#formalization-notes` for the
neutral-vector edge case in literal `biratMap` and the polar-hyperplane regularity condition in
`Example 5.2`.
-/

public section

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2508_17698

/-! ### Indefinite Space $\mathcal{K}$ -/

/-- Indefinite inner product on $\mathbb{C}^2$, given by
$\langle (z_1, z_2)^\top, (w_1, w_2)^\top \rangle_{\mathcal{K}} = z_1 \overline{w_1} -
z_2 \overline{w_2}$, linear in the first argument and conjugate-linear in the second. -/
def kInner (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * conj (v 0) - u 1 * conj (v 1)

/-- Definitional expansion of `kInner`. -/
theorem kInner_def (u v : Fin 2 → ℂ) :
    kInner u v = u 0 * conj (v 0) - u 1 * conj (v 1) := by
  rfl

@[simp, grind =]
theorem kInner_zero_left (v : Fin 2 → ℂ) : kInner 0 v = 0 := by
  simp only [kInner_def, Pi.zero_apply, zero_mul, sub_self]

@[simp, grind =]
theorem kInner_zero_right (u : Fin 2 → ℂ) : kInner u 0 = 0 := by
  simp only [kInner_def, Pi.zero_apply, map_zero, mul_zero, sub_self]

@[simp, grind =]
theorem kInner_neg_left (u v : Fin 2 → ℂ) : kInner (-u) v = -kInner u v := by
  simp only [kInner_def, Pi.neg_apply]
  ring

@[simp, grind =]
theorem kInner_neg_right (u v : Fin 2 → ℂ) : kInner u (-v) = -kInner u v := by
  simp only [kInner_def, Pi.neg_apply, map_neg]
  ring

/-- Additivity in the first argument of `kInner`. -/
theorem kInner_add_left (u₁ u₂ v : Fin 2 → ℂ) :
    kInner (u₁ + u₂) v = kInner u₁ v + kInner u₂ v := by
  simp only [kInner_def, Pi.add_apply]
  ring

/-- Additivity in the second argument of `kInner`. -/
theorem kInner_add_right (u v₁ v₂ : Fin 2 → ℂ) :
    kInner u (v₁ + v₂) = kInner u v₁ + kInner u v₂ := by
  simp only [kInner_def, Pi.add_apply, map_add]
  ring

/-- Subtraction in the first argument of `kInner`. -/
theorem kInner_sub_left (u₁ u₂ v : Fin 2 → ℂ) :
    kInner (u₁ - u₂) v = kInner u₁ v - kInner u₂ v := by
  simp only [kInner_def, Pi.sub_apply]
  ring

/-- Subtraction in the second argument of `kInner`. -/
theorem kInner_sub_right (u v₁ v₂ : Fin 2 → ℂ) :
    kInner u (v₁ - v₂) = kInner u v₁ - kInner u v₂ := by
  simp only [kInner_def, Pi.sub_apply, map_sub]
  ring

@[simp, grind =]
theorem kInner_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    kInner (c • u) v = c * kInner u v := by
  simp only [kInner_def, Pi.smul_apply, smul_eq_mul]
  ring

@[simp, grind =]
theorem kInner_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    kInner u (c • v) = conj c * kInner u v := by
  simp only [kInner_def, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- Conjugate symmetry of `kInner`: `conj (kInner u v) = kInner v u`. -/
theorem kInner_conj_symm (u v : Fin 2 → ℂ) : conj (kInner u v) = kInner v u := by
  simp only [kInner_def, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- On the diagonal, `kInner z z` equals the real value `‖z 0‖ ^ 2 - ‖z 1‖ ^ 2`. -/
theorem kInner_self_eq_ofReal (z : Fin 2 → ℂ) :
    kInner z z = ((‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [kInner_def, mul_conj, mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

@[simp, grind =]
theorem kInner_self_im (z : Fin 2 → ℂ) : (kInner z z).im = 0 := by
  rw [kInner_self_eq_ofReal, Complex.ofReal_im]

@[simp, grind =]
theorem kInner_self_re (z : Fin 2 → ℂ) : (kInner z z).re = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 := by
  rw [kInner_self_eq_ofReal, Complex.ofReal_re]

/-- `kInner z z` is the complexification of its real part. -/
theorem kInner_self_eq_coe_re (z : Fin 2 → ℂ) : kInner z z = ((kInner z z).re : ℂ) := by
  rw [kInner_self_re, kInner_self_eq_ofReal]

/-- `kInner` is jointly continuous on `(Fin 2 → ℂ) × (Fin 2 → ℂ)`. -/
theorem continuous_kInner : Continuous fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ kInner p.1 p.2 := by
  simp_rw [kInner_def]
  fun_prop

/-- Fundamental signature matrix $J = \mathrm{diag}(1, -1)$ realizing `kInner`. -/
def jMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional expansion of `jMatrix`. -/
theorem jMatrix_def :
    jMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0 := by
  rfl

@[simp, grind =]
theorem jMatrix_apply (i j : Fin 2) :
    jMatrix i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  rfl

/-- $J^2 = I$. -/
@[simp]
theorem jMatrix_mul_jMatrix : jMatrix * jMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- $J^* = J$. -/
@[simp]
theorem jMatrix_conjTranspose : jMatrixᴴ = jMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix quadratic realization of `kInner`: `kInner u v = u ⬝ᵥ jMatrix *ᵥ star v`. -/
theorem kInner_eq_dotProduct_jMatrix (u v : Fin 2 → ℂ) :
    kInner u v = u ⬝ᵥ (jMatrix *ᵥ star v) := by
  rw [kInner_def, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jMatrix_apply, Pi.star_apply,
    Complex.star_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero,
    neg_mul, zero_add]
  ring

/-- A vector $\mathbf{a} \in \mathcal{K}$ is neutral if
$\langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}} = 0$. -/
def IsKNeutral (a : Fin 2 → ℂ) : Prop :=
  kInner a a = 0

/-- Definitional characterization of `IsKNeutral`. -/
theorem isKNeutral_def (a : Fin 2 → ℂ) : IsKNeutral a ↔ kInner a a = 0 := by
  rfl

/-- Characterization of `IsKNeutral` by equality of coordinate norms squared. -/
theorem isKNeutral_iff (a : Fin 2 → ℂ) : IsKNeutral a ↔ ‖a 0‖ ^ 2 = ‖a 1‖ ^ 2 := by
  rw [isKNeutral_def, kInner_self_eq_ofReal, Complex.ofReal_eq_zero, sub_eq_zero]

/-- Characterization of `IsKNeutral` by vanishing real part of `kInner a a`. -/
theorem isKNeutral_iff_re (a : Fin 2 → ℂ) : IsKNeutral a ↔ (kInner a a).re = 0 := by
  conv_lhs => rw [isKNeutral_def, kInner_self_eq_coe_re, Complex.ofReal_eq_zero]

@[simp]
theorem isKNeutral_zero : IsKNeutral (0 : Fin 2 → ℂ) := by
  rw [isKNeutral_def, kInner_zero_left]

/-! ### $\mathcal{K}$-Adjoint, $\sharp$-Unitarity, and $\mathcal{K}$-Contractions -/

/-- The $\mathcal{K}$-adjoint $T^\sharp = J T^* J$ of a $2 \times 2$ complex matrix $T$. -/
def kSharp (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  jMatrix * Tᴴ * jMatrix

/-- Definitional expansion of `kSharp`. -/
theorem kSharp_def (T : Matrix (Fin 2) (Fin 2) ℂ) : kSharp T = jMatrix * Tᴴ * jMatrix := by
  rfl

@[simp, grind =]
theorem kSharp_apply_zero_zero (T : Matrix (Fin 2) (Fin 2) ℂ) :
    kSharp T 0 0 = conj (T 0 0) := by
  simp [kSharp_def, Matrix.mul_apply]

@[simp, grind =]
theorem kSharp_apply_zero_one (T : Matrix (Fin 2) (Fin 2) ℂ) :
    kSharp T 0 1 = -conj (T 1 0) := by
  simp [kSharp_def, Matrix.mul_apply]

@[simp, grind =]
theorem kSharp_apply_one_zero (T : Matrix (Fin 2) (Fin 2) ℂ) :
    kSharp T 1 0 = -conj (T 0 1) := by
  simp [kSharp_def, Matrix.mul_apply]

@[simp, grind =]
theorem kSharp_apply_one_one (T : Matrix (Fin 2) (Fin 2) ℂ) :
    kSharp T 1 1 = conj (T 1 1) := by
  simp [kSharp_def, Matrix.mul_apply]

@[simp]
theorem kSharp_kSharp (T : Matrix (Fin 2) (Fin 2) ℂ) : kSharp (kSharp T) = T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem kSharp_one : kSharp (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `kSharp` reverses matrix multiplication. -/
theorem kSharp_mul (S T : Matrix (Fin 2) (Fin 2) ℂ) :
    kSharp (S * T) = kSharp T * kSharp S := by
  rw [kSharp_def, Matrix.conjTranspose_mul, kSharp_def, kSharp_def]
  calc
    jMatrix * (Tᴴ * Sᴴ) * jMatrix
        = jMatrix * (Tᴴ * (1 * Sᴴ)) * jMatrix := by rw [Matrix.one_mul]
    _ = jMatrix * (Tᴴ * ((jMatrix * jMatrix) * Sᴴ)) * jMatrix := by rw [jMatrix_mul_jMatrix]
    _ = jMatrix * Tᴴ * jMatrix * (jMatrix * Sᴴ * jMatrix) := by simp only [Matrix.mul_assoc]

/-- `kSharp T` is the adjoint of `T` with respect to `kInner` (moving from left to right). -/
theorem kInner_mulVec_left (T : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    kInner (T *ᵥ u) v = kInner u (kSharp T *ᵥ v) := by
  simp only [kInner_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    kSharp_apply_zero_zero, kSharp_apply_zero_one, kSharp_apply_one_zero, kSharp_apply_one_one,
    map_add, map_neg, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- `kSharp T` is the adjoint of `T` with respect to `kInner` (moving from right to left). -/
theorem kInner_mulVec_right (T : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    kInner u (T *ᵥ v) = kInner (kSharp T *ᵥ u) v := by
  conv_lhs => rw [← kSharp_kSharp T]
  exact (kInner_mulVec_left (kSharp T) u v).symm

/-- A $2 \times 2$ complex matrix $T$ is $\sharp$-unitary if $T^\sharp = T^{-1}$, equivalently
$T T^\sharp = I$. -/
def IsKSharpUnitary (T : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  T * kSharp T = 1

/-- Unfolding characterization of `IsKSharpUnitary`. -/
theorem isKSharpUnitary_iff (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKSharpUnitary T ↔ T * kSharp T = 1 := by
  rfl

/-- Right/left inverse equivalence for $\sharp$-unitary $2 \times 2$ matrices. -/
theorem isKSharpUnitary_iff_kSharp_mul (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKSharpUnitary T ↔ kSharp T * T = 1 := by
  rw [isKSharpUnitary_iff, mul_eq_one_comm]

theorem IsKSharpUnitary.mul_kSharp {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKSharpUnitary T) :
    T * kSharp T = 1 :=
  (isKSharpUnitary_iff T).mp hT

theorem IsKSharpUnitary.kSharp_mul {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKSharpUnitary T) :
    kSharp T * T = 1 :=
  (isKSharpUnitary_iff_kSharp_mul T).mp hT

/-- `IsKSharpUnitary` is closed under taking `kSharp`. -/
theorem isKSharpUnitary_kSharp {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKSharpUnitary T) :
    IsKSharpUnitary (kSharp T) := by
  rw [isKSharpUnitary_iff, kSharp_kSharp]
  exact hT.kSharp_mul

/-- The identity matrix is $\sharp$-unitary. -/
theorem isKSharpUnitary_one : IsKSharpUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [isKSharpUnitary_iff, kSharp_one, mul_one]

/-- Products of $\sharp$-unitary matrices are $\sharp$-unitary. -/
theorem IsKSharpUnitary.mul {S T : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : IsKSharpUnitary S) (hT : IsKSharpUnitary T) : IsKSharpUnitary (S * T) := by
  rw [isKSharpUnitary_iff, Papers.arxiv_2508_17698.kSharp_mul S T]
  calc
    S * T * (kSharp T * kSharp S)
        = S * (T * kSharp T) * kSharp S := by
          simp only [Matrix.mul_assoc]
    _ = S * 1 * kSharp S := by rw [hT.mul_kSharp]
    _ = 1 := by rw [Matrix.mul_one, hS.mul_kSharp]

theorem IsKSharpUnitary.mulVec_kSharp_mulVec {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) (z : Fin 2 → ℂ) :
    T *ᵥ (kSharp T *ᵥ z) = z := by
  rw [Matrix.mulVec_mulVec, hT.mul_kSharp, Matrix.one_mulVec]

theorem IsKSharpUnitary.kSharp_mulVec_mulVec {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) (z : Fin 2 → ℂ) :
    kSharp T *ᵥ (T *ᵥ z) = z := by
  rw [Matrix.mulVec_mulVec, hT.kSharp_mul, Matrix.one_mulVec]

/-- A $\sharp$-unitary matrix preserves `kInner`. -/
theorem IsKSharpUnitary.kInner_map {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) (u v : Fin 2 → ℂ) :
    kInner (T *ᵥ u) (T *ᵥ v) = kInner u v := by
  rw [kInner_mulVec_left, hT.kSharp_mulVec_mulVec]

/-- Characterization of $\sharp$-unitarity via preservation of `kInner`. -/
theorem isKSharpUnitary_iff_kInner (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKSharpUnitary T ↔ ∀ u v : Fin 2 → ℂ, kInner (T *ᵥ u) (T *ᵥ v) = kInner u v := by
  refine ⟨fun hT ↦ hT.kInner_map, fun h ↦ ?_⟩
  rw [isKSharpUnitary_iff_kSharp_mul]
  ext i j
  have hcomp : kInner (Pi.single i (1 : ℂ)) (kSharp T *ᵥ (T *ᵥ Pi.single j 1)) =
      kInner (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) := by
    rw [← kInner_mulVec_left]
    exact h (Pi.single i 1) (Pi.single j 1)
  have hs : kSharp T *ᵥ (T *ᵥ Pi.single j (1 : ℂ)) = fun a ↦ (kSharp T * T) a j := by
    rw [Matrix.mulVec_mulVec]
    ext a
    simp [Matrix.mulVec_single]
  have hci : kInner (Pi.single i (1 : ℂ)) (fun a ↦ (kSharp T * T) a j) =
      (if i = 0 then 1 else -1) * conj ((kSharp T * T) i j) := by
    rw [kInner_def]
    fin_cases i <;> simp
  have hri : kInner (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) =
      if i = j then (if i = 0 then 1 else -1) else 0 := by
    rw [kInner_def]
    fin_cases i <;> fin_cases j <;> simp
  rw [hs, hci, hri] at hcomp
  have hconj := congrArg (starRingEnd ℂ) hcomp
  fin_cases i <;> fin_cases j <;>
    simpa [RingHomCompTriple.comp_apply, RingHom.id_apply] using hconj

/-- Polarization: `IsKSharpUnitary T` holds iff `T` preserves the diagonal quadratic form
`z ↦ kInner z z`. -/
theorem isKSharpUnitary_iff_kInner_self (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKSharpUnitary T ↔ ∀ z : Fin 2 → ℂ, kInner (T *ᵥ z) (T *ᵥ z) = kInner z z := by
  refine ⟨fun hT z ↦ hT.kInner_map z z, fun h ↦ ?_⟩
  rw [isKSharpUnitary_iff_kInner]
  intro u v
  have hadd := h (u + v)
  have hsub := h (u - v)
  have hI : kInner (T *ᵥ (u + Complex.I • v)) (T *ᵥ (u + Complex.I • v)) =
      kInner (u + Complex.I • v) (u + Complex.I • v) := h (u + Complex.I • v)
  have hJ : kInner (T *ᵥ (u - Complex.I • v)) (T *ᵥ (u - Complex.I • v)) =
      kInner (u - Complex.I • v) (u - Complex.I • v) := h (u - Complex.I • v)
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    kInner_add_left, kInner_add_right, kInner_sub_left, kInner_sub_right,
    kInner_smul_left, kInner_smul_right, h u, h v] at hadd hsub hI hJ
  have hRe : kInner (T *ᵥ u) (T *ᵥ v) + kInner (T *ᵥ v) (T *ᵥ u) =
      kInner u v + kInner v u := by
    linear_combination (hadd - hsub) / 2
  have hIm : Complex.I * (kInner (T *ᵥ v) (T *ᵥ u) - kInner (T *ᵥ u) (T *ᵥ v)) =
      Complex.I * (kInner v u - kInner u v) := by
    have hconjI : conj Complex.I = -Complex.I := by simp
    rw [hconjI] at hI hJ
    linear_combination (hI - hJ) / 2
  have hIm' : kInner (T *ᵥ v) (T *ᵥ u) - kInner (T *ᵥ u) (T *ᵥ v) =
      kInner v u - kInner u v :=
    mul_left_cancel₀ Complex.I_ne_zero hIm
  linear_combination (hRe - hIm') / 2

/-- A $2 \times 2$ matrix $T$ is a contraction on $\mathcal{K}$ if
$\langle T \mathbf{z}, T \mathbf{z} \rangle_{\mathcal{K}} \le
\langle \mathbf{z}, \mathbf{z} \rangle_{\mathcal{K}}$ for all $\mathbf{z} \in \mathcal{K}$. -/
def IsKContraction (T : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ z : Fin 2 → ℂ, (kInner (T *ᵥ z) (T *ᵥ z)).re ≤ (kInner z z).re

/-- Characterization of `IsKContraction`. -/
theorem isKContraction_iff (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKContraction T ↔ ∀ z : Fin 2 → ℂ, (kInner (T *ᵥ z) (T *ᵥ z)).re ≤ (kInner z z).re := by
  rfl

/-- Characterization of `IsKContraction` using `ComplexOrder`. -/
theorem isKContraction_iff_kInner_le (T : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKContraction T ↔ ∀ z : Fin 2 → ℂ, kInner (T *ᵥ z) (T *ᵥ z) ≤ kInner z z := by
  simp [isKContraction_iff, Complex.le_def]

/-- The identity matrix is a contraction on $\mathcal{K}$. -/
theorem isKContraction_one : IsKContraction (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun z ↦ by
  rw [Matrix.one_mulVec]

/-- Every $\sharp$-unitary matrix is a contraction on $\mathcal{K}$. -/
theorem IsKSharpUnitary.isKContraction {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) : IsKContraction T := fun z ↦ by
  rw [hT.kInner_map]

/-- Contractions on $\mathcal{K}$ are closed under matrix multiplication. -/
theorem IsKContraction.mul {S T : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : IsKContraction S) (hT : IsKContraction T) : IsKContraction (S * T) := fun z ↦ by
  rw [← Matrix.mulVec_mulVec]
  exact (hS (T *ᵥ z)).trans (hT z)

/-! ### Bergman Kernel, Nonlinear Transformation $\Phi$, and Pick Matrix $M_\Phi$ -/

/-- The Bergman kernel $k(z, \lambda) = (1 - \overline{\lambda} z)^{-2}$ on $\mathbb{D}$. -/
def bergmanKernelDisk (z lam : ℂ) : ℂ :=
  ((1 - conj lam * z) ^ 2)⁻¹

/-- Definitional expansion of `bergmanKernelDisk`. -/
theorem bergmanKernelDisk_def (z lam : ℂ) :
    bergmanKernelDisk z lam = ((1 - conj lam * z) ^ 2)⁻¹ := by
  rfl

/-- Diagonal evaluation of the Bergman kernel: $k(z, z) = (1 - |z|^2)^{-2}$. -/
theorem bergmanKernelDisk_self (z : ℂ) :
    bergmanKernelDisk z z = (((1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ := by
  rw [bergmanKernelDisk_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_pow]

/-- Real part positivity of `bergmanKernelDisk z z` for `z ∈ ball 0 1`. -/
theorem bergmanKernelDisk_self_re_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (bergmanKernelDisk z z).re := by
  have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < (1 - ‖z‖ ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [norm_nonneg z])
  rw [bergmanKernelDisk_self, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr h1z

/-- Hermitian symmetry of the Bergman kernel: `conj (k(z, w)) = k(w, z)`. -/
theorem bergmanKernelDisk_conj_symm (z w : ℂ) :
    conj (bergmanKernelDisk z w) = bergmanKernelDisk w z := by
  rw [bergmanKernelDisk_def, bergmanKernelDisk_def, map_inv₀, map_pow, map_sub, map_one, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (conj z) w]

/-- On the open unit disk, `1 - conj w * z` is nonzero. -/
theorem one_sub_conj_mul_ne_zero {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    1 - conj w * z ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have hlt : ‖conj w * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw]
  rw [← h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Nonvanishing of `bergmanKernelDisk z w` on `ball 0 1`. -/
theorem bergmanKernelDisk_ne_zero {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanKernelDisk z w ≠ 0 :=
  inv_ne_zero (pow_ne_zero 2 (one_sub_conj_mul_ne_zero hz hw))

/-- The nonlinear transformation $\Phi : \mathbb{D} \to \mathbb{C}^2$ sending
$\lambda \mapsto (\sqrt{2}\lambda, \lambda^2)^\top$. -/
def phiMap (lam : ℂ) : Fin 2 → ℂ :=
  ![((Real.sqrt 2 : ℝ) : ℂ) * lam, lam ^ 2]

/-- Definitional expansion of `phiMap`. -/
theorem phiMap_def (lam : ℂ) : phiMap lam = ![((Real.sqrt 2 : ℝ) : ℂ) * lam, lam ^ 2] := by
  rfl

@[simp, grind =]
theorem phiMap_apply_zero (lam : ℂ) : phiMap lam 0 = ((Real.sqrt 2 : ℝ) : ℂ) * lam := by
  rfl

@[simp, grind =]
theorem phiMap_apply_one (lam : ℂ) : phiMap lam 1 = lam ^ 2 := by
  rfl

@[simp, grind =]
theorem phiMap_zero : phiMap 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- `phiMap` is injective on `ℂ`. -/
theorem phiMap_injective : Function.Injective phiMap := by
  intro a b hab
  have h0 := congrFun hab 0
  simp only [phiMap_apply_zero] at h0
  have hsqrt : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  exact mul_left_cancel₀ hsqrt h0

/-- Algebraic factorization
$1 - \langle \Phi(\lambda), \Phi(\mu) \rangle_{\mathcal{K}} = (1 - \lambda \overline{\mu})^2$. -/
theorem one_sub_kInner_phiMap (lam mu : ℂ) :
    1 - kInner (phiMap lam) (phiMap mu) = (1 - lam * conj mu) ^ 2 := by
  rw [kInner_def, phiMap_apply_zero, phiMap_apply_zero, phiMap_apply_one, phiMap_apply_one,
    map_mul, map_pow, Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  calc
    1 - (((Real.sqrt 2 : ℝ) : ℂ) * lam * (((Real.sqrt 2 : ℝ) : ℂ) * conj mu) -
        lam ^ 2 * conj mu ^ 2)
        = 1 - (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * (lam * conj mu) +
          (lam * conj mu) ^ 2 := by ring
    _ = (1 - lam * conj mu) ^ 2 := by rw [hsqrt]; ring

/-- Diagonal identity
$1 - \langle \Phi(\lambda), \Phi(\lambda) \rangle_{\mathcal{K}} = (1 - |\lambda|^2)^2$. -/
theorem one_sub_kInner_phiMap_self (lam : ℂ) :
    1 - kInner (phiMap lam) (phiMap lam) = (((1 - ‖lam‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [one_sub_kInner_phiMap, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_pow]

/-- Nonvanishing of $1 - \langle \Phi(\lambda), \Phi(\mu) \rangle_{\mathcal{K}}$
on $\mathbb{D}$. -/
theorem one_sub_kInner_phiMap_ne_zero {lam mu : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hmu : mu ∈ ball (0 : ℂ) 1) :
    1 - kInner (phiMap lam) (phiMap mu) ≠ 0 := by
  rw [one_sub_kInner_phiMap, mul_comm]
  exact pow_ne_zero 2 (one_sub_conj_mul_ne_zero hlam hmu)

/-- Fundamental identity
$k(z, \lambda) = (1 - \langle \Phi(z), \Phi(\lambda) \rangle_{\mathcal{K}})^{-1}$. -/
theorem bergmanKernelDisk_eq_inv_one_sub_kInner (z lam : ℂ) :
    bergmanKernelDisk z lam = (1 - kInner (phiMap z) (phiMap lam))⁻¹ := by
  rw [bergmanKernelDisk_def, one_sub_kInner_phiMap, mul_comm (conj lam) z]

/-- The $2 \times 2$ generalized Pick matrix $M_\Phi(\lambda_1, \lambda_2; \mu_1, \mu_2)$ whose
$(i, j)$ entry is
$\frac{1 - \langle \Phi(\mu_i), \Phi(\mu_j) \rangle_{\mathcal{K}}}
{1 - \langle \Phi(\lambda_i), \Phi(\lambda_j) \rangle_{\mathcal{K}}}$. -/
def bergmanPickMatrix (lam₁ lam₂ mu₁ mu₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    let lam : Fin 2 → ℂ := ![lam₁, lam₂]
    let mu : Fin 2 → ℂ := ![mu₁, mu₂]
    (1 - kInner (phiMap (mu i)) (phiMap (mu j))) /
      (1 - kInner (phiMap (lam i)) (phiMap (lam j)))

/-- Definitional expansion of `bergmanPickMatrix`. -/
theorem bergmanPickMatrix_def (lam₁ lam₂ mu₁ mu₂ : ℂ) :
    bergmanPickMatrix lam₁ lam₂ mu₁ mu₂ =
      Matrix.of fun i j : Fin 2 ↦
        (1 - kInner (phiMap (![mu₁, mu₂] i)) (phiMap (![mu₁, mu₂] j))) /
          (1 - kInner (phiMap (![lam₁, lam₂] i)) (phiMap (![lam₁, lam₂] j))) := by
  rfl

@[simp, grind =]
theorem bergmanPickMatrix_apply_zero_zero (lam₁ lam₂ mu₁ mu₂ : ℂ) :
    bergmanPickMatrix lam₁ lam₂ mu₁ mu₂ 0 0 =
      (1 - kInner (phiMap mu₁) (phiMap mu₁)) / (1 - kInner (phiMap lam₁) (phiMap lam₁)) := by
  rfl

@[simp, grind =]
theorem bergmanPickMatrix_apply_zero_one (lam₁ lam₂ mu₁ mu₂ : ℂ) :
    bergmanPickMatrix lam₁ lam₂ mu₁ mu₂ 0 1 =
      (1 - kInner (phiMap mu₁) (phiMap mu₂)) / (1 - kInner (phiMap lam₁) (phiMap lam₂)) := by
  rfl

@[simp, grind =]
theorem bergmanPickMatrix_apply_one_zero (lam₁ lam₂ mu₁ mu₂ : ℂ) :
    bergmanPickMatrix lam₁ lam₂ mu₁ mu₂ 1 0 =
      (1 - kInner (phiMap mu₂) (phiMap mu₁)) / (1 - kInner (phiMap lam₂) (phiMap lam₁)) := by
  rfl

@[simp, grind =]
theorem bergmanPickMatrix_apply_one_one (lam₁ lam₂ mu₁ mu₂ : ℂ) :
    bergmanPickMatrix lam₁ lam₂ mu₁ mu₂ 1 1 =
      (1 - kInner (phiMap mu₂) (phiMap mu₂)) / (1 - kInner (phiMap lam₂) (phiMap lam₂)) := by
  rfl

/-- `bergmanPickMatrix` is Hermitian everywhere on `ℂ`. -/
theorem bergmanPickMatrix_isHermitian (lam₁ lam₂ mu₁ mu₂ : ℂ) :
    (bergmanPickMatrix lam₁ lam₂ mu₁ mu₂).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_def, bergmanPickMatrix_def, Matrix.of_apply,
    Matrix.of_apply, map_div₀, map_sub, map_sub, map_one, kInner_conj_symm, kInner_conj_symm]

/-! ### The Hyperbolic Ball $\Omega$, Slit Domain $\Omega_{\mathbf{a}}$, and Birational Maps -/

/-- The indefinite unit ball
$\Omega = \{\mathbf{z} \in \mathbb{C}^2 :
\langle \mathbf{z}, \mathbf{z} \rangle_{\mathcal{K}} < 1\}$. -/
def omegaBall : Set (Fin 2 → ℂ) :=
  {z | (kInner z z).re < 1}

/-- Membership characterization for `omegaBall`. -/
@[simp, grind =]
theorem mem_omegaBall_iff {z : Fin 2 → ℂ} : z ∈ omegaBall ↔ (kInner z z).re < 1 := by
  rfl

/-- Explicit coordinate characterization of `omegaBall`. -/
theorem mem_omegaBall_iff_norm {z : Fin 2 → ℂ} :
    z ∈ omegaBall ↔ ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 < 1 := by
  rw [mem_omegaBall_iff, kInner_self_re]

/-- `0` lies in `omegaBall`. -/
theorem zero_mem_omegaBall : (0 : Fin 2 → ℂ) ∈ omegaBall := by
  simp [mem_omegaBall_iff]

/-- `phiMap` maps the open unit disk `ball 0 1` into `omegaBall`. -/
theorem phiMap_mem_omegaBall {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    phiMap lam ∈ omegaBall := by
  have hlt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hpos : 0 < (1 - ‖lam‖ ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [norm_nonneg lam])
  have heq := congrArg Complex.re (one_sub_kInner_phiMap_self lam)
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at heq
  rw [mem_omegaBall_iff]
  linarith

/-- `omegaBall` is an open subset of `Fin 2 → ℂ`. -/
theorem isOpen_omegaBall : IsOpen omegaBall := by
  change IsOpen {z : Fin 2 → ℂ | (kInner z z).re < 1}
  exact isOpen_lt
    (Complex.continuous_re.comp (continuous_kInner.comp (continuous_id.prodMk continuous_id)))
    continuous_const

/-- The punctured slit domain
$\Omega_{\mathbf{a}} = \Omega \setminus \{\mathbf{z} \in \Omega :
\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} = 1\}$. -/
def omegaSlit (a : Fin 2 → ℂ) : Set (Fin 2 → ℂ) :=
  {z ∈ omegaBall | kInner z a ≠ 1}

/-- Membership characterization for `omegaSlit`. -/
@[simp, grind =]
theorem mem_omegaSlit_iff {a z : Fin 2 → ℂ} :
    z ∈ omegaSlit a ↔ z ∈ omegaBall ∧ kInner z a ≠ 1 := by
  rfl

theorem omegaSlit_subset_omegaBall (a : Fin 2 → ℂ) : omegaSlit a ⊆ omegaBall := fun _ hz ↦
  (mem_omegaSlit_iff.mp hz).1

theorem zero_mem_omegaSlit (a : Fin 2 → ℂ) : (0 : Fin 2 → ℂ) ∈ omegaSlit a := by
  simp [mem_omegaSlit_iff]

@[simp]
theorem omegaSlit_zero : omegaSlit (0 : Fin 2 → ℂ) = omegaBall := by
  ext z
  simp [mem_omegaSlit_iff]

/-- Every point `a ∈ omegaBall` belongs to its own slit domain `omegaSlit a`. -/
theorem self_mem_omegaSlit {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) : a ∈ omegaSlit a := by
  refine mem_omegaSlit_iff.mpr ⟨ha, fun h ↦ ?_⟩
  have hre : (kInner a a).re = 1 := by rw [h, Complex.one_re]
  exact (mem_omegaBall_iff.mp ha).ne hre

/-- `phiMap` maps the entire unit disk into `omegaSlit (phiMap w)` for any `w ∈ ball 0 1`. -/
theorem phiMap_mem_omegaSlit {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    phiMap z ∈ omegaSlit (phiMap w) := by
  refine mem_omegaSlit_iff.mpr ⟨phiMap_mem_omegaBall hz, fun h ↦ ?_⟩
  have h1 := one_sub_kInner_phiMap_ne_zero hz hw
  exact h1 (by rw [h, sub_self])

/-- `omegaSlit a` is open in `Fin 2 → ℂ`. -/
theorem isOpen_omegaSlit (a : Fin 2 → ℂ) : IsOpen (omegaSlit a) := by
  have h1 : IsOpen {z : Fin 2 → ℂ | kInner z a ≠ 1} :=
    isClosed_eq (continuous_kInner.comp (continuous_id.prodMk continuous_const)) continuous_const
      |>.isOpen_compl
  have hsub : omegaSlit a = omegaBall ∩ {z : Fin 2 → ℂ | kInner z a ≠ 1} := by
    ext z
    simp [mem_omegaSlit_iff]
  rw [hsub]
  exact isOpen_omegaBall.inter h1

/-- The defect square root
$s_{\mathbf{a}} = (1 - \langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}})^{1/2}$. -/
def sParam (a : Fin 2 → ℂ) : ℝ :=
  Real.sqrt (1 - (kInner a a).re)

/-- Definitional expansion of `sParam`. -/
theorem sParam_def (a : Fin 2 → ℂ) : sParam a = Real.sqrt (1 - (kInner a a).re) := by
  rfl

@[simp, grind =]
theorem sParam_zero : sParam (0 : Fin 2 → ℂ) = 1 := by
  simp [sParam_def]

theorem sParam_nonneg (a : Fin 2 → ℂ) : 0 ≤ sParam a :=
  Real.sqrt_nonneg _

theorem sParam_pos_of_mem_omegaBall {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) : 0 < sParam a :=
  Real.sqrt_pos.mpr (sub_pos.mpr (mem_omegaBall_iff.mp ha))

theorem sParam_sq_of_mem_omegaBall {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    sParam a ^ 2 = 1 - (kInner a a).re :=
  Real.sq_sqrt (sub_nonneg.mpr (mem_omegaBall_iff.mp ha).le)

theorem sParam_sq_complex_of_mem_omegaBall {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    (sParam a : ℂ) ^ 2 = 1 - kInner a a := by
  rw [← Complex.ofReal_pow, sParam_sq_of_mem_omegaBall ha, Complex.ofReal_sub, Complex.ofReal_one,
    ← kInner_self_eq_coe_re]

theorem one_add_sParam_ne_zero (a : Fin 2 → ℂ) : (1 : ℂ) + (sParam a : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  linarith [sParam_nonneg a]

/-- `kInner`-orthogonal projection
$P_{\mathbf{a}} \mathbf{z} = \frac{\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}
{\langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}}} \mathbf{a}$ for nonneutral $\mathbf{a}$,
and $P_{\mathbf{0}} \mathbf{z} = \mathbf{0}$ (extending by $0$ on nonzero neutral vectors). -/
def biratProj (a z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if kInner a a = 0 then 0 else (kInner z a / kInner a a) • a

/-- Definitional expansion of `biratProj`. -/
theorem biratProj_def (a z : Fin 2 → ℂ) :
    biratProj a z = if kInner a a = 0 then 0 else (kInner z a / kInner a a) • a := by
  rfl

theorem biratProj_zero (z : Fin 2 → ℂ) : biratProj 0 z = 0 := by
  simp [biratProj_def]

@[simp, grind =]
theorem biratProj_apply_of_neutral {a : Fin 2 → ℂ} (ha : IsKNeutral a) (z : Fin 2 → ℂ) :
    biratProj a z = 0 := by
  rw [biratProj_def, ite_eq_left_iff]
  intro h
  exact False.elim (h ((isKNeutral_def a).mp ha))

theorem biratProj_apply_of_not_neutral {a : Fin 2 → ℂ} (ha : ¬ IsKNeutral a) (z : Fin 2 → ℂ) :
    biratProj a z = (kInner z a / kInner a a) • a := by
  rw [biratProj_def, ite_eq_right_iff]
  intro h
  exact False.elim (ha ((isKNeutral_def a).mpr h))

/-- Complementary projection
$Q_{\mathbf{a}} \mathbf{z} = \mathbf{z} - P_{\mathbf{a}} \mathbf{z}$. -/
def biratCompProj (a z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  z - biratProj a z

/-- Definitional expansion of `biratCompProj`. -/
theorem biratCompProj_def (a z : Fin 2 → ℂ) : biratCompProj a z = z - biratProj a z := by
  rfl

@[simp, grind =]
theorem biratCompProj_zero (z : Fin 2 → ℂ) : biratCompProj 0 z = z := by
  simp [biratCompProj_def]

/-- Literal source birational map
$\varphi_{\mathbf{a}}(\mathbf{z}) = \frac{\mathbf{a} - P_{\mathbf{a}}\mathbf{z} -
s_{\mathbf{a}} Q_{\mathbf{a}}\mathbf{z}}{1 - \langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}$
with exceptional branch $\varphi_{\mathbf{0}}(\mathbf{z}) = -\mathbf{z}$. -/
def biratMap (a z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if a = 0 then -z
  else (1 - kInner z a)⁻¹ • (a - biratProj a z - (sParam a : ℂ) • biratCompProj a z)

/-- Definitional expansion of `biratMap`. -/
theorem biratMap_def (a z : Fin 2 → ℂ) :
    biratMap a z =
      if a = 0 then -z
      else (1 - kInner z a)⁻¹ • (a - biratProj a z - (sParam a : ℂ) • biratCompProj a z) := by
  rfl

@[simp, grind =]
theorem biratMap_zero (z : Fin 2 → ℂ) : biratMap 0 z = -z := by
  simp [biratMap_def]

theorem biratMap_of_ne_zero {a : Fin 2 → ℂ} (ha : a ≠ 0) (z : Fin 2 → ℂ) :
    biratMap a z =
      (1 - kInner z a)⁻¹ • (a - biratProj a z - (sParam a : ℂ) • biratCompProj a z) := by
  rw [biratMap_def, ite_eq_right_iff]
  intro h
  exact False.elim (ha h)

/-- Rudin's unified birational automorphism formula on $\Omega_{\mathbf{a}}$, valid without
exception at neutral vectors $\mathbf{a} \in \Omega$:
$\widehat{\varphi}_{\mathbf{a}}(\mathbf{z}) =
(1 - \langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}})^{-1}
(\mathbf{a} - \frac{\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}{1 + s_{\mathbf{a}}}
\mathbf{a} - s_{\mathbf{a}} \mathbf{z})$. -/
def rudinPhi (a z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (1 - kInner z a)⁻¹ • (a - (kInner z a / (1 + (sParam a : ℂ))) • a - (sParam a : ℂ) • z)

/-- Definitional expansion of `rudinPhi`. -/
theorem rudinPhi_def (a z : Fin 2 → ℂ) :
    rudinPhi a z =
      (1 - kInner z a)⁻¹ •
        (a - (kInner z a / (1 + (sParam a : ℂ))) • a - (sParam a : ℂ) • z) := by
  rfl

@[simp, grind =]
theorem rudinPhi_zero (z : Fin 2 → ℂ) : rudinPhi 0 z = -z := by
  simp [rudinPhi_def]

/-- Rudin's unified formula `rudinPhi` coincides identically with literal `biratMap` whenever
$\mathbf{a} \in \Omega$ is either $\mathbf{0}$ or nonneutral. -/
theorem rudinPhi_eq_biratMap {a : Fin 2 → ℂ} (ha : a ∈ omegaBall)
    (hna : ¬ IsKNeutral a ∨ a = 0) (z : Fin 2 → ℂ) :
    rudinPhi a z = biratMap a z := by
  rcases hna with hna | rfl
  · have ha0 : a ≠ 0 := by rintro rfl; exact hna isKNeutral_zero
    rw [rudinPhi_def, biratMap_of_ne_zero ha0, biratCompProj_def,
      biratProj_apply_of_not_neutral hna]
    have hkaa : kInner a a ≠ 0 := fun h ↦ hna ((isKNeutral_def a).mpr h)
    have h1s : (1 : ℂ) + (sParam a : ℂ) ≠ 0 := one_add_sParam_ne_zero a
    have hs := sParam_sq_complex_of_mem_omegaBall ha
    have hsq : kInner a a = (1 - (sParam a : ℂ)) * (1 + (sParam a : ℂ)) := by
      rw [show (1 - (sParam a : ℂ)) * (1 + (sParam a : ℂ)) = 1 - (sParam a : ℂ) ^ 2 by ring, hs]
      ring
    congr 1
    have hcoeff : kInner z a / (1 + (sParam a : ℂ)) =
        (1 - (sParam a : ℂ)) * (kInner z a / kInner a a) := by
      rw [hsq]
      field_simp [h1s, show (1 : ℂ) - (sParam a : ℂ) ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hsq; exact hkaa hsq]
    rw [hcoeff]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp

end Papers.arxiv_2508_17698

end
