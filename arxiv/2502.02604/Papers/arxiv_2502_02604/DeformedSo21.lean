module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "A novel construction
   of Jacobi's elliptic functions from deformed Lie algebra", arXiv:2502.02604 (v1),
   https://arxiv.org/abs/2502.02604v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02604.Biorthogonal
public import Mathlib.Algebra.Lie.Matrix

/-!
# Deformed $\mathfrak{so}(2, 1)$ Matrix Algebra from Bi-Orthogonal Frames

Formalization of the deformed $\mathfrak{so}(2, 1)$ generators $T^{(\gamma)}_1, T^{(\gamma)}_2,
T^{(\gamma)}_3 \in M_2(\mathbb{C})$ constructed from the two-dimensional bi-orthogonal system
$\{\lvert \phi_j \rangle\}, \{\lvert \chi_k \rangle\}$, their deformed commutation relations, and
the matrix Casimir element in Sections 2 and 3 of `arXiv:2502.02604v1`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2502_02604.outerBraKet`: rank-one operator
  $\lvert \phi \rangle \langle \chi \rvert$ in $M_2(\mathbb{C})$.
- `Papers.arxiv_2502_02604.deformedGeneratorFromBiorthogonal`: Eq. (3) defining
  $T^{(\gamma)}_m$ from the bi-orthogonal vectors $\lvert \phi_j \rangle, \lvert \chi_k \rangle$.
- `Papers.arxiv_2502_02604.deformedGenerator`: explicit $2 \times 2$ complex matrix generators
  $T^{(\gamma)}_1, T^{(\gamma)}_2, T^{(\gamma)}_3$.
- `Papers.arxiv_2502_02604.deformedGeneratorFromBiorthogonal_eq`: equality between the
  bi-orthogonal outer-product definition and the explicit $2 \times 2$ matrices for
  $\gamma = \sin\vartheta$ whenever $\cos\vartheta \neq 0$.
- `Papers.arxiv_2502_02604.lieBracket_deformedGenerator` and
  `Papers.arxiv_2502_02604.lieBracket_deformedGenerator_leviCivita`: the deformed
  $\mathfrak{so}(2, 1)$ commutation relations $[T^{(\gamma)}_j, T^{(\gamma)}_k] =
  (-1)^{\delta_{l1}}(1 - \gamma^2 \delta_{l3}) \epsilon_{jkl} T^{(\gamma)}_l$.
- `Papers.arxiv_2502_02604.deformedCasimirMatrix`: the quadratic Casimir operator
  $\mathcal{C}_T = (T^{(\gamma)}_1)^2 - (T^{(\gamma)}_2)^2 - (1 - \gamma^2)(T^{(\gamma)}_3)^2$,
  evaluating to $-\frac{3(1 - \gamma^2)}{4} I_2$ and degenerating at $\gamma^2 = 1$.

## Source correspondence

- `main.tex` lines 154–172: `alphaCoeff`, `outerBraKet`,
  `deformedGeneratorFromBiorthogonal`, `deformedGenerator`,
  `deformedGeneratorFromBiorthogonal_eq`.
- `main.tex` lines 174–177:
  `leviCivita3`, `lieBracket_deformedGenerator`, `lieBracket_deformedGenerator_leviCivita`.
- `main.tex` lines 198, 200–202:
  `deformedCasimirMatrix`, `deformedCasimirMatrix_eq_smul_one`,
  `deformedCasimirMatrix_of_sq_eq_one`.

## Formalization Notes

- None for this module; see `README.md#formalization-notes` for Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2502_02604

open Complex Matrix
open scoped InnerProductSpace Matrix

/-- The rank-one operator $\lvert \phi \rangle \langle \chi \rvert \in M_2(\mathbb{C})$ with
$(a, b)$-entry $\phi_a \overline{\chi_b}$. -/
@[expose] def outerBraKet (φ χ : EuclideanSpace ℂ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ φ a * star (χ b)

@[simp]
theorem outerBraKet_apply (φ χ : EuclideanSpace ℂ (Fin 2)) (a b : Fin 2) :
    outerBraKet φ χ a b = φ a * star (χ b) := rfl

private lemma toEuclideanLin_apply_vec (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin A u = WithLp.toLp 2 (A *ᵥ WithLp.ofLp u) := rfl

/-- Action of $\lvert \phi \rangle \langle \chi \rvert$ on a vector $\lvert v \rangle \in
\mathbb{C}^2$ equals $\langle \chi \mid v \rangle \lvert \phi \rangle$. -/
theorem outerBraKet_toEuclideanLin_apply (φ χ v : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin (outerBraKet φ χ) v = ⟪χ, v⟫_ℂ • φ := by
  ext a
  rw [toEuclideanLin_apply_vec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [outerBraKet, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two,
    Pi.star_apply]
  ring

/-- Structure coefficients $\alpha^{(m)}_{jk}$ for $m \in \{0, 1, 2\}$ and $j, k \in \{0, 1\}$:
$\alpha^{(1)}_{jk} = -i(1 - \delta_{jk})$, $\alpha^{(2)}_{jk} = (-1)^j \delta_{jk}$, and
$\alpha^{(3)}_{jk} = i(-1)^j(1 - \delta_{jk})$. -/
@[expose] noncomputable def alphaCoeff (m : Fin 3) (j k : Fin 2) : ℂ :=
  match m with
  | 0 => (-I) * if j = k then 0 else 1
  | 1 => ((-1 : ℂ) ^ (j : ℕ)) * if j = k then 1 else 0
  | 2 => I * ((-1 : ℂ) ^ (j : ℕ)) * if j = k then 0 else 1

/-- Generator $T^{(\gamma)}_m$ defined from the bi-orthogonal vectors $\lvert \phi_j \rangle,
\lvert \chi_k \rangle$ by
$T^{(\gamma)}_m = \frac{1}{2} \sum_{j,k=1}^2 \frac{\alpha^{(m)}_{jk}}{\omega^{\delta_{m3}}}
\lvert \phi_j \rangle \langle \chi_k \rvert$
with $\omega = \cos\vartheta$. -/
noncomputable def deformedGeneratorFromBiorthogonal (θ : ℝ) (m : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ) / (if m = 2 then Complex.cos θ else 1)) •
    ∑ j : Fin 2, ∑ k : Fin 2, alphaCoeff m j k • outerBraKet (auerbachPhi θ j) (auerbachChi θ k)

/-- Explicit $2 \times 2$ complex matrix generators of the deformed $\mathfrak{so}(2, 1)$ algebra
parametrized by $\gamma \in \mathbb{C}$:
$T^{(\gamma)}_1 = \frac{1}{2}\begin{pmatrix} -i & \gamma \\ \gamma & i \end{pmatrix}$,
$T^{(\gamma)}_2 = \frac{1}{2}\begin{pmatrix} -i\gamma & 1 \\ 1 & i\gamma \end{pmatrix}$,
$T^{(\gamma)}_3 = \frac{1}{2}\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
@[expose] noncomputable def deformedGenerator (γ : ℂ) (m : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match m with
  | 0 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => -I / 2
      | 0, 1 => γ / 2
      | 1, 0 => γ / 2
      | 1, 1 => I / 2
  | 1 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => -I * γ / 2
      | 0, 1 => 1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => I * γ / 2
  | 2 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => 0
      | 0, 1 => -I / 2
      | 1, 0 => I / 2
      | 1, 1 => 0

private lemma inv_sqrt_two_mul_star_inv_sqrt_two :
    ((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
  simp only [star_def, map_inv₀, Complex.conj_ofReal]
  rw [← mul_inv]
  norm_cast
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma exp_sub_exp_neg_eq_two_mul_I_sin (θ : ℝ) :
    Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ) = 2 * I * Complex.sin ↑θ := by
  have h1 : I * (↑θ : ℂ) = ↑θ * I := mul_comm _ _
  have h2 : -I * (↑θ : ℂ) = (-↑θ) * I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma exp_add_exp_neg_eq_two_mul_cos (θ : ℝ) :
    Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ) = 2 * Complex.cos ↑θ := by
  have h1 : I * (↑θ : ℂ) = ↑θ * I := mul_comm _ _
  have h2 : -I * (↑θ : ℂ) = (-↑θ) * I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Whenever $\omega = \cos\vartheta \neq 0$, the outer-product generators built from
$\lvert \phi_j \rangle, \lvert \chi_k \rangle$ coincide entrywise with the explicit matrices
$T^{(\gamma)}_m$ at $\gamma = \sin\vartheta$. -/
theorem deformedGeneratorFromBiorthogonal_eq {θ : ℝ} (hω : Real.cos θ ≠ 0) (m : Fin 3) :
    deformedGeneratorFromBiorthogonal θ m = deformedGenerator (Complex.sin θ) m := by
  have hωC : (Complex.cos θ) ≠ 0 := by exact_mod_cast hω
  have hhalf := inv_sqrt_two_mul_star_inv_sqrt_two
  have hsin := exp_sub_exp_neg_eq_two_mul_I_sin θ
  have hcos := exp_add_exp_neg_eq_two_mul_cos θ
  have hI : I * I = -1 := Complex.I_mul_I
  have hθ_star : star (↑θ : ℂ) = ↑θ := by
    rw [star_def, Complex.conj_ofReal]
  have hzero_star : star (0 : ℂ) = 0 := star_zero ℂ
  have he_pos : Complex.exp (I * (↑θ * (1 / 2))) ^ 2 = Complex.exp (I * ↑θ) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have he_neg : Complex.exp (I * (↑θ * (-1 / 2))) ^ 2 = Complex.exp (-I * ↑θ) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have he_one : Complex.exp (I * (↑θ * (1 / 2))) * Complex.exp (I * (↑θ * (-1 / 2))) = 1 := by
    rw [← Complex.exp_add]
    have h0 : I * (↑θ * (1 / 2)) + I * (↑θ * (-1 / 2)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have he_one' : Complex.exp (I * (↑θ * (-1 / 2))) * Complex.exp (I * (↑θ * (1 / 2))) = 1 := by
    rw [mul_comm]
    exact he_one
  have hif : ∀ h : 2 < 3,
      (if (⟨2, h⟩ : Fin 3) = 2 then Complex.cos ↑θ else 1) = Complex.cos ↑θ := fun _ ↦ rfl
  ext a b
  fin_cases m <;> fin_cases a <;> fin_cases b <;>
    simp only [deformedGeneratorFromBiorthogonal, deformedGenerator, alphaCoeff, outerBraKet,
      auerbachPhi_apply, auerbachChi_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, Fin.reduceEq,
      smul_eq_mul, mul_zero, mul_one, div_one, star_mul']
  all_goals
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one,
      star_one, star_neg]
    simp only [star_def, ← Complex.exp_conj, map_mul, map_sub, map_neg, map_div₀, map_one,
      map_ofNat, Complex.conj_I, neg_neg]
    simp only [← star_def, hθ_star, hzero_star]
    ring_nf
  all_goals
    simp only [hhalf, mul_assoc, mul_left_comm ((Real.sqrt 2 : ℂ)⁻¹)]
  · calc
      _ = -(I * (1 / 2) *
          (Complex.exp (I * (↑θ * (-1 / 2))) * Complex.exp (I * (↑θ * (1 / 2))))) := by ring
      _ = I * (-1 / 2) := by rw [he_one']; ring
  · rw [he_pos, he_neg]
    calc
      _ = (-I / 4) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (-I / 4) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = -(I * I) * (Complex.sin ↑θ * (1 / 2)) := by ring
      _ = Complex.sin ↑θ * (1 / 2) := by rw [hI]; ring
  · rw [he_pos, he_neg]
    calc
      _ = (-I / 4) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (-I / 4) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = -(I * I) * (Complex.sin ↑θ * (1 / 2)) := by ring
      _ = Complex.sin ↑θ * (1 / 2) := by rw [hI]; ring
  · calc
      _ = I * (1 / 2) *
          (Complex.exp (I * (↑θ * (1 / 2))) * Complex.exp (I * (↑θ * (-1 / 2)))) := by ring
      _ = I * (1 / 2) := by rw [he_one]; ring
  · rw [he_pos, he_neg]
    calc
      _ = (-1 / 4 : ℂ) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (-1 / 4 : ℂ) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = I * (Complex.sin ↑θ * (-1 / 2)) := by ring
  · calc
      _ = (1 / 2 : ℂ) *
          (Complex.exp (I * (↑θ * (-1 / 2))) * Complex.exp (I * (↑θ * (1 / 2)))) := by ring
      _ = 1 / 2 := by rw [he_one']; ring
  · calc
      _ = (1 / 2 : ℂ) *
          (Complex.exp (I * (↑θ * (1 / 2))) * Complex.exp (I * (↑θ * (-1 / 2)))) := by ring
      _ = 1 / 2 := by rw [he_one]; ring
  · rw [he_pos, he_neg]
    calc
      _ = (1 / 4 : ℂ) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (1 / 4 : ℂ) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = I * (Complex.sin ↑θ * (1 / 2)) := by ring
  · rw [he_pos, he_neg, hif]
    calc
      _ = (-I / 4) * (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) / Complex.cos ↑θ := by ring
      _ = (-I / 4) * (2 * Complex.cos ↑θ) / Complex.cos ↑θ := by rw [hcos]
      _ = I * (-1 / 2) := by field_simp [hωC]; ring
  · rw [he_pos, he_neg, hif]
    calc
      _ = (I / 4) * (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) / Complex.cos ↑θ := by ring
      _ = (I / 4) * (2 * Complex.cos ↑θ) / Complex.cos ↑θ := by rw [hcos]
      _ = I * (1 / 2) := by field_simp [hωC]; ring

/-- Totally antisymmetric Levi-Civita symbol $\epsilon_{jkl}$ on $\mathrm{Fin}\,3$. -/
@[expose] noncomputable def leviCivita3 (j k l : Fin 3) : ℂ :=
  if (j = 0 ∧ k = 1 ∧ l = 2) ∨ (j = 1 ∧ k = 2 ∧ l = 0) ∨ (j = 2 ∧ k = 0 ∧ l = 1) then 1
  else if (j = 0 ∧ k = 2 ∧ l = 1) ∨ (j = 2 ∧ k = 1 ∧ l = 0) ∨ (j = 1 ∧ k = 0 ∧ l = 2) then -1
  else 0

/-- Componentwise deformed $\mathfrak{so}(2, 1)$ Lie brackets of $T^{(\gamma)}_1, T^{(\gamma)}_2,
T^{(\gamma)}_3$:
$[T^{(\gamma)}_1, T^{(\gamma)}_2] = (1 - \gamma^2) T^{(\gamma)}_3$,
$[T^{(\gamma)}_2, T^{(\gamma)}_3] = -T^{(\gamma)}_1$, and
$[T^{(\gamma)}_3, T^{(\gamma)}_1] = T^{(\gamma)}_2$. -/
theorem lieBracket_deformedGenerator (γ : ℂ) :
    ⁅deformedGenerator γ 0, deformedGenerator γ 1⁆ = (1 - γ ^ 2) • deformedGenerator γ 2 ∧
    ⁅deformedGenerator γ 1, deformedGenerator γ 2⁆ = -deformedGenerator γ 0 ∧
    ⁅deformedGenerator γ 2, deformedGenerator γ 0⁆ = deformedGenerator γ 1 := by
  have hI : I * I = -1 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Ring.lie_def, deformedGenerator, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul]
    · ring
    · ring
    · ring
    · ring
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Ring.lie_def, deformedGenerator, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    · ring
    · calc
        _ = (1 / 2 : ℂ) * (I * I) * γ := by ring
        _ = -(γ / 2) := by rw [hI]; ring
    · calc
        _ = (1 / 2 : ℂ) * (I * I) * γ := by ring
        _ = -(γ / 2) := by rw [hI]; ring
    · ring
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Ring.lie_def, deformedGenerator, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_two]
    · ring
    · calc
        _ = -(1 / 2 : ℂ) * (I * I) := by ring
        _ = 1 / 2 := by rw [hI]; ring
    · calc
        _ = -(1 / 2 : ℂ) * (I * I) := by ring
        _ = 1 / 2 := by rw [hI]; ring
    · ring

/-- Unified Levi-Civita form of the deformed $\mathfrak{so}(2, 1)$ commutation relations:
$[T^{(\gamma)}_j, T^{(\gamma)}_k] = \sum_{l=1}^3 (-1)^{\delta_{l1}}(1 - \gamma^2 \delta_{l3})
\epsilon_{jkl} T^{(\gamma)}_l$
for all $j, k \in \{0, 1, 2\}$. -/
theorem lieBracket_deformedGenerator_leviCivita (γ : ℂ) (j k : Fin 3) :
    ⁅deformedGenerator γ j, deformedGenerator γ k⁆ =
      ∑ l : Fin 3,
        (((-1 : ℂ) ^ (if l = 0 then 1 else 0)) *
          (1 - γ ^ 2 * (if l = 2 then 1 else 0)) *
          leviCivita3 j k l) • deformedGenerator γ l := by
  obtain ⟨h01, h12, h20⟩ := lieBracket_deformedGenerator γ
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.sum_univ_three, leviCivita3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, and_false, false_and,
      and_self, true_or, or_true, or_self, pow_zero, pow_one, mul_zero, mul_one, sub_zero,
      zero_smul, one_smul, neg_one_smul, add_zero, zero_add]
  · exact sub_self _
  · rw [h01]; module
  · rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, h20]; module
  · rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, h01]; module
  · exact sub_self _
  · exact h12
  · exact h20
  · rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, h12]; module
  · exact sub_self _

/-- Quadratic Casimir element of the deformed $\mathfrak{so}(2, 1)$ matrix representation:
$\mathcal{C}_T = (T^{(\gamma)}_1)^2 - (T^{(\gamma)}_2)^2 - (1 - \gamma^2)(T^{(\gamma)}_3)^2$. -/
noncomputable def deformedCasimirMatrix (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  deformedGenerator γ 0 ^ 2 - deformedGenerator γ 1 ^ 2 -
    (1 - γ ^ 2) • deformedGenerator γ 2 ^ 2

/-- In the $2 \times 2$ matrix representation, the Casimir element evaluates to the scalar matrix
$-\frac{3(1 - \gamma^2)}{4} I_2$. -/
theorem deformedCasimirMatrix_eq_smul_one (γ : ℂ) :
    deformedCasimirMatrix γ =
      (-(3 * (1 - γ ^ 2) / 4)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [deformedCasimirMatrix, deformedGenerator, sq, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, smul_eq_mul]
  · ring_nf
    rw [hI]
    ring
  · ring
  · ring
  · ring_nf
    rw [hI]
    ring

/-- The Casimir element $\mathcal{C}_T$ commutes with every generator $T^{(\gamma)}_m$. -/
theorem commute_deformedCasimirMatrix (γ : ℂ) (m : Fin 3) :
    Commute (deformedCasimirMatrix γ) (deformedGenerator γ m) := by
  rw [deformedCasimirMatrix_eq_smul_one]
  exact (Commute.one_left _).smul_left _

/-- At $|\gamma| = 1$ ($\gamma^2 = 1$), the deformed algebra loses semi-simplicity and the
Casimir element $\mathcal{C}_T$ vanishes identically. -/
theorem deformedCasimirMatrix_of_sq_eq_one {γ : ℂ} (hγ : γ ^ 2 = 1) :
    deformedCasimirMatrix γ = 0 := by
  rw [deformedCasimirMatrix_eq_smul_one, hγ]
  simp

end Papers.arxiv_2502_02604
