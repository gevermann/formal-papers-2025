module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

/-!
# Rational Prefactors and Cube-Root-of-Unity $q$-Pochhammer Splitting

Formalization of the rational prefactors $C(z, y)$ and $D(z, y)$ and the primitive
cube-root-of-unity $q$-Pochhammer splitting foundations from George E. Andrews and Mohamed
El Bachraoui, *On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, arXiv:2502.01875v1).

## Main declarations

* Rational prefactors: `Papers.arxiv_2502_01875.qC` (`qC_def`), `Papers.arxiv_2502_01875.qD`
  (`qD_def`), and their symmetry, inversion, nonvanishing, cancellation, and partial-fraction
  identities (`Papers.arxiv_2502_01875.qC_swap`, `Papers.arxiv_2502_01875.qC_inv_left`,
  `Papers.arxiv_2502_01875.qC_inv_right`, `Papers.arxiv_2502_01875.qC_neg`,
  `Papers.arxiv_2502_01875.qC_self`, `Papers.arxiv_2502_01875.qC_inv_self`,
  `Papers.arxiv_2502_01875.qC_ne_zero`, `Papers.arxiv_2502_01875.qC_mul_sub`,
  `Papers.arxiv_2502_01875.qC_mul_sub_qC`, `Papers.arxiv_2502_01875.qD_comm`,
  `Papers.arxiv_2502_01875.qD_one_left`, `Papers.arxiv_2502_01875.qD_one_right`,
  `Papers.arxiv_2502_01875.qD_inv_left`, `Papers.arxiv_2502_01875.qD_inv_right`,
  `Papers.arxiv_2502_01875.qD_neg_one_left`, `Papers.arxiv_2502_01875.qD_neg_one_right`).
* Primitive cube root of unity and cubic splitting: `Papers.arxiv_2502_01875.omega3`
  (`omega3_def`), `Papers.arxiv_2502_01875.omega3_sq_add_add_one`,
  `Papers.arxiv_2502_01875.omega3_ne_zero`, `Papers.arxiv_2502_01875.omega3_cube`,
  `Papers.arxiv_2502_01875.omega3_inv`, `Papers.arxiv_2502_01875.omega3_add_inv`,
  `Papers.arxiv_2502_01875.one_sub_omega3_mul_one_sub_inv`,
  `Papers.arxiv_2502_01875.one_add_omega3_mul_one_add_inv`,
  `Papers.arxiv_2502_01875.norm_omega3`, `Papers.arxiv_2502_01875.neg_omega3_add_inv`,
  `Papers.arxiv_2502_01875.omega3_ne_one`, `Papers.arxiv_2502_01875.omega3_ne_neg_one`,
  `Papers.arxiv_2502_01875.omega3_ne_inv`, `Papers.arxiv_2502_01875.omega3_ne_neg_omega3`,
  `Papers.arxiv_2502_01875.qPochhammer_mul_cubeRoot`,
  `Papers.arxiv_2502_01875.qPochhammerInf_mul_cubeRoot`,
  `Papers.arxiv_2502_01875.qPochhammer_mul_omega3`,
  `Papers.arxiv_2502_01875.qPochhammer_mul_neg_omega3`,
  `Papers.arxiv_2502_01875.qPochhammerInf_mul_omega3`, and
  `Papers.arxiv_2502_01875.qPochhammerInf_mul_neg_omega3`.

## Source correspondence

* `main.tex`:
  - Section 1 (lines 107--111): `Papers.arxiv_2502_01875.qC`, `Papers.arxiv_2502_01875.qD`.
  - Section 1 (lines 256--258): `Papers.arxiv_2502_01875.omega3`,
    `Papers.arxiv_2502_01875.qPochhammer_mul_cubeRoot`,
    `Papers.arxiv_2502_01875.qPochhammerInf_mul_cubeRoot`,
    `Papers.arxiv_2502_01875.qPochhammer_mul_omega3`,
    `Papers.arxiv_2502_01875.qPochhammer_mul_neg_omega3`,
    `Papers.arxiv_2502_01875.qPochhammerInf_mul_omega3`,
    `Papers.arxiv_2502_01875.qPochhammerInf_mul_neg_omega3`.

## Formalization Notes

None in the formalized definitions and splitting identities.
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Rational prefactors `qC` and `qD` -/

section Prefactors

/-- The rational prefactor $C(z, y) = (z + z^{-1} - y - y^{-1})^{-1}$. -/
@[expose] noncomputable def qC (z y : ℂ) : ℂ := (z + z⁻¹ - y - y⁻¹)⁻¹

/-- The cleared leading factor $D(z, y) = (1 - y)(1 - y^{-1})(1 - z)(1 - z^{-1})$. -/
@[expose] noncomputable def qD (z y : ℂ) : ℂ := (1 - y) * (1 - y⁻¹) * (1 - z) * (1 - z⁻¹)

/-- Explicit defining formula for `Papers.arxiv_2502_01875.qC`. -/
theorem qC_def (z y : ℂ) : qC z y = (z + z⁻¹ - y - y⁻¹)⁻¹ := rfl

/-- Explicit defining formula for `Papers.arxiv_2502_01875.qD`. -/
theorem qD_def (z y : ℂ) : qD z y = (1 - y) * (1 - y⁻¹) * (1 - z) * (1 - z⁻¹) := rfl

/-- Antisymmetry $C(z, y) = -C(y, z)$. -/
theorem qC_swap (z y : ℂ) : qC z y = -qC y z := by
  rw [qC_def, qC_def, ← inv_neg]; congr 1; ring

/-- Inversion invariance in the first argument: $C(z^{-1}, y) = C(z, y)$. -/
theorem qC_inv_left (z y : ℂ) : qC z⁻¹ y = qC z y := by
  simp only [qC_def, inv_inv, add_comm z⁻¹ z]

/-- Inversion invariance in the second argument: $C(z, y^{-1}) = C(z, y)$. -/
theorem qC_inv_right (z y : ℂ) : qC z y⁻¹ = qC z y := by
  simp only [qC_def, inv_inv]; congr 1; ring

/-- Negation symmetry $C(-z, -y) = -C(z, y)$. -/
theorem qC_neg (z y : ℂ) : qC (-z) (-y) = -qC z y := by
  rw [qC_def, qC_def, ← inv_neg]
  congr 1; simp only [inv_neg]; ring

/-- Diagonal vanishing $C(z, z) = 0$. -/
@[simp, grind =]
theorem qC_self (z : ℂ) : qC z z = 0 := by simp [qC_def]

/-- Reciprocal-diagonal vanishing $C(z, z^{-1}) = 0$. -/
@[simp, grind =]
theorem qC_inv_self (z : ℂ) : qC z z⁻¹ = 0 := by rw [qC_inv_right, qC_self]

/-- Nonvanishing of $C(z, y)$ when $z + z^{-1} \ne y + y^{-1}$. -/
theorem qC_ne_zero {z y : ℂ} (h : z + z⁻¹ ≠ y + y⁻¹) : qC z y ≠ 0 := by
  rw [qC_def]; exact inv_ne_zero fun h0 ↦ h (by linear_combination h0)

/-- Multiplicative cancellation $C(z, y) (z + z^{-1} - y - y^{-1}) = 1$ when
$z + z^{-1} \ne y + y^{-1}$. -/
theorem qC_mul_sub {z y : ℂ} (h : z + z⁻¹ ≠ y + y⁻¹) :
    qC z y * (z + z⁻¹ - y - y⁻¹) = 1 := by
  rw [qC_def]; exact inv_mul_cancel₀ (fun h0 ↦ h (by linear_combination h0))

/-- Partial-fraction identity $C(z, y) (C(x, z) - C(x, y)) = C(x, z) C(x, y)$ when the three
arguments have distinct $w + w^{-1}$ values. -/
theorem qC_mul_sub_qC {x y z : ℂ} (hxy : x + x⁻¹ ≠ y + y⁻¹) (hxz : x + x⁻¹ ≠ z + z⁻¹)
    (hyz : z + z⁻¹ ≠ y + y⁻¹) :
    qC z y * (qC x z - qC x y) = qC x z * qC x y := by
  let A := z + z⁻¹ - y - y⁻¹
  let B := x + x⁻¹ - z - z⁻¹
  let C := x + x⁻¹ - y - y⁻¹
  have d1 : A ≠ 0 := fun h ↦ hyz (by linear_combination h)
  have d2 : B ≠ 0 := fun h ↦ hxz (by linear_combination h)
  have d3 : C ≠ 0 := fun h ↦ hxy (by linear_combination h)
  have hABC : C - B = A := by dsimp only [A, B, C]; ring
  change A⁻¹ * (B⁻¹ - C⁻¹) = B⁻¹ * C⁻¹
  field_simp [d1, d2, d3]
  linear_combination -hABC

/-- Symmetry $D(z, y) = D(y, z)$. -/
theorem qD_comm (z y : ℂ) : qD z y = qD y z := by simp only [qD_def]; ring

/-- Vanishing $D(1, y) = 0$. -/
@[simp, grind =]
theorem qD_one_left (y : ℂ) : qD 1 y = 0 := by simp [qD_def]

/-- Vanishing $D(z, 1) = 0$. -/
@[simp, grind =]
theorem qD_one_right (z : ℂ) : qD z 1 = 0 := by simp [qD_def]

/-- Inversion invariance in the first argument: $D(z^{-1}, y) = D(z, y)$. -/
theorem qD_inv_left (z y : ℂ) : qD z⁻¹ y = qD z y := by simp only [qD_def, inv_inv]; ring

/-- Inversion invariance in the second argument: $D(z, y^{-1}) = D(z, y)$. -/
theorem qD_inv_right (z y : ℂ) : qD z y⁻¹ = qD z y := by rw [qD_comm, qD_inv_left, qD_comm]

/-- Specialization $D(-1, y) = 4 (1 - y)(1 - y^{-1})$. -/
theorem qD_neg_one_left (y : ℂ) : qD (-1) y = 4 * (1 - y) * (1 - y⁻¹) := by
  simp only [qD_def]; norm_num; ring

/-- Specialization $D(z, -1) = 4 (1 - z)(1 - z^{-1})$. -/
theorem qD_neg_one_right (z : ℂ) : qD z (-1) = 4 * (1 - z) * (1 - z⁻¹) := by
  rw [qD_comm, qD_neg_one_left]

end Prefactors

/-! ### Primitive cube root of unity `omega3` and cubic `qPochhammer` splitting -/

section CubeRootOfUnity

/-- The standard primitive cube root of unity $\omega = (-1 + i \sqrt{3}) / 2$. -/
@[expose] noncomputable def omega3 : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

/-- Explicit formula for `Papers.arxiv_2502_01875.omega3`. -/
theorem omega3_def : omega3 = (-1 + Complex.I * Real.sqrt 3) / 2 := rfl

/-- Quadratic relation $\omega^2 + \omega + 1 = 0$ for `Papers.arxiv_2502_01875.omega3`. -/
theorem omega3_sq_add_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  rw [omega3_def]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ring_nf
  rw [Complex.I_sq, hsq]
  norm_num

/-- `Papers.arxiv_2502_01875.omega3` is nonzero. -/
theorem omega3_ne_zero : omega3 ≠ 0 := by
  intro h; have h0 := omega3_sq_add_add_one; rw [h] at h0; norm_num at h0

/-- Cube relation $\omega^3 = 1$ for `Papers.arxiv_2502_01875.omega3`. -/
theorem omega3_cube : omega3 ^ 3 = 1 := by
  linear_combination (omega3 - 1) * omega3_sq_add_add_one

/-- Inverse formula $\omega^{-1} = \omega^2$ for `Papers.arxiv_2502_01875.omega3`. -/
theorem omega3_inv : omega3⁻¹ = omega3 ^ 2 := by
  refine inv_eq_of_mul_eq_one_right ?_; rw [← pow_succ', omega3_cube]

/-- Sum of reciprocals $\omega + \omega^{-1} = -1$ for `Papers.arxiv_2502_01875.omega3`. -/
theorem omega3_add_inv : omega3 + omega3⁻¹ = -1 := by
  rw [omega3_inv]; linear_combination omega3_sq_add_add_one

/-- Factor identity $(1 - \omega)(1 - \omega^{-1}) = 3$. -/
theorem one_sub_omega3_mul_one_sub_inv : (1 - omega3) * (1 - omega3⁻¹) = 3 := by
  have h1 : omega3 * omega3⁻¹ = 1 := mul_inv_cancel₀ omega3_ne_zero
  linear_combination h1 - omega3_add_inv

/-- Factor identity $(1 + \omega)(1 + \omega^{-1}) = 1$. -/
theorem one_add_omega3_mul_one_add_inv : (1 + omega3) * (1 + omega3⁻¹) = 1 := by
  have h1 : omega3 * omega3⁻¹ = 1 := mul_inv_cancel₀ omega3_ne_zero
  linear_combination h1 + omega3_add_inv

/-- Unit modulus $\lVert \omega \rVert = 1$ for `Papers.arxiv_2502_01875.omega3`. -/
theorem norm_omega3 : ‖omega3‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg omega3) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
    omega3_def]
  have hre : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2).re = -1 / 2 := by simp
  have him : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2).im = Real.sqrt 3 / 2 := by simp
  rw [Complex.normSq_apply, hre, him]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- Sum of reciprocals $(-\omega) + (-\omega)^{-1} = 1$. -/
theorem neg_omega3_add_inv : (-omega3) + (-omega3)⁻¹ = 1 := by
  rw [inv_neg]; linear_combination -omega3_add_inv

/-- `Papers.arxiv_2502_01875.omega3` is distinct from `1`. -/
theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h; have h0 := omega3_sq_add_add_one; rw [h] at h0; norm_num at h0

/-- `Papers.arxiv_2502_01875.omega3` is distinct from `-1`. -/
theorem omega3_ne_neg_one : omega3 ≠ -1 := by
  intro h; have h0 := omega3_sq_add_add_one; rw [h] at h0; norm_num at h0

/-- `Papers.arxiv_2502_01875.omega3` is distinct from `omega3⁻¹`. -/
theorem omega3_ne_inv : omega3 ≠ omega3⁻¹ := by
  intro h
  have h0 := omega3_add_inv; rw [← h] at h0
  have h1 : omega3 = -1 / 2 := by linear_combination (1 / 2 : ℂ) * h0
  have h2 := omega3_sq_add_add_one; rw [h1] at h2; norm_num at h2

/-- `Papers.arxiv_2502_01875.omega3` is distinct from `-omega3`. -/
theorem omega3_ne_neg_omega3 : omega3 ≠ -omega3 := by
  intro h; apply omega3_ne_zero; linear_combination (1 / 2 : ℂ) * h

/-- Finite cubic $q$-Pochhammer splitting $(x^3; q^3)_n = (x, x\omega, x\omega^{-1}; q)_n$ over
any field `K` for any primitive cube root of unity $\omega$ ($\omega^2 + \omega + 1 = 0$). -/
theorem qPochhammer_mul_cubeRoot {K : Type*} [Field K] {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (x q : K) (n : ℕ) :
    qPochhammer (x ^ 3) (q ^ 3) n =
      qPochhammer x q n * qPochhammer (x * ω) q n * qPochhammer (x * ω⁻¹) q n := by
  have hinv : ω⁻¹ = -1 - ω := inv_eq_of_mul_eq_one_right (by linear_combination -hω)
  simp only [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [hinv, ← pow_mul, mul_comm 3 k, pow_mul, ← mul_pow]
  linear_combination (1 - x * q ^ k) * (x * q ^ k) ^ 2 * hω

/-- Infinite cubic $q$-Pochhammer splitting
$(x^3; q^3)_\infty = (x, x\omega, x\omega^{-1}; q)_\infty$ for $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem qPochhammerInf_mul_cubeRoot {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q ω : 𝕜}
    (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) (x : 𝕜) :
    qPochhammerInf (x ^ 3) (q ^ 3) =
      qPochhammerInf x q * qPochhammerInf (x * ω) q * qPochhammerInf (x * ω⁻¹) q := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact tendsto_nhds_unique (TauCeti.tendsto_qPochhammer hq3 (x ^ 3))
    ((((TauCeti.tendsto_qPochhammer hq x).mul (TauCeti.tendsto_qPochhammer hq (x * ω))).mul
      (TauCeti.tendsto_qPochhammer hq (x * ω⁻¹))).congr fun n ↦
        (qPochhammer_mul_cubeRoot hω x q n).symm)

/-- Specialization of `Papers.arxiv_2502_01875.qPochhammer_mul_cubeRoot` at
`Papers.arxiv_2502_01875.omega3`: $(x^3; q^3)_n = (x, x\omega, x\omega^{-1}; q)_n$. -/
theorem qPochhammer_mul_omega3 (x q : ℂ) (n : ℕ) :
    qPochhammer (x ^ 3) (q ^ 3) n =
      qPochhammer x q n * qPochhammer (x * omega3) q n * qPochhammer (x * omega3⁻¹) q n :=
  qPochhammer_mul_cubeRoot omega3_sq_add_add_one x q n

/-- Negative-argument specialization of `Papers.arxiv_2502_01875.qPochhammer_mul_omega3`:
$(-x^3; q^3)_n = (-x, x(-\omega), x(-\omega)^{-1}; q)_n$. -/
theorem qPochhammer_mul_neg_omega3 (x q : ℂ) (n : ℕ) :
    qPochhammer (-x ^ 3) (q ^ 3) n =
      qPochhammer (-x) q n * qPochhammer (x * (-omega3)) q n *
        qPochhammer (x * (-omega3)⁻¹) q n := by
  have h := qPochhammer_mul_omega3 (-x) q n
  rw [show (-x) ^ 3 = -x ^ 3 by ring, show (-x) * omega3 = x * (-omega3) by ring,
    show (-x) * omega3⁻¹ = x * (-omega3)⁻¹ by rw [inv_neg]; ring] at h
  exact h

/-- Infinite cubic $q$-Pochhammer splitting at `Papers.arxiv_2502_01875.omega3`:
$(x^3; q^3)_\infty = (x, x\omega, x\omega^{-1}; q)_\infty$ for $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_mul_omega3 (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (x ^ 3) (q ^ 3) =
      qPochhammerInf x q * qPochhammerInf (x * omega3) q * qPochhammerInf (x * omega3⁻¹) q :=
  qPochhammerInf_mul_cubeRoot hq omega3_sq_add_add_one x

/-- Negative-argument infinite cubic $q$-Pochhammer splitting at
`Papers.arxiv_2502_01875.omega3`:
$(-x^3; q^3)_\infty = (-x, x(-\omega), x(-\omega)^{-1}; q)_\infty$ for $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_mul_neg_omega3 (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-x ^ 3) (q ^ 3) =
      qPochhammerInf (-x) q * qPochhammerInf (x * (-omega3)) q *
        qPochhammerInf (x * (-omega3)⁻¹) q := by
  have h := qPochhammerInf_mul_omega3 (-x) hq
  rw [show (-x) ^ 3 = -x ^ 3 by ring, show (-x) * omega3 = x * (-omega3) by ring,
    show (-x) * omega3⁻¹ = x * (-omega3)⁻¹ by rw [inv_neg]; ring] at h
  exact h

end CubeRootOfUnity

end Papers.arxiv_2502_01875
