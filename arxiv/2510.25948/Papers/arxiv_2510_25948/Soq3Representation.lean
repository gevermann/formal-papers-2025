module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Papers.arxiv_2510_25948.QultrasphericalScalar

/-!
# $\mathfrak{so}_q(3)$ Representation at Roots of Unity

Algebraic representation of $\mathfrak{so}_q(3)$ at $q = e^{2i\omega}$ ($\omega = \pi/N$) on
$\mathbb{C}^{d+1}$ for Section 5 (*Discrete Chebyshev type polynomials*, `MVOP_algebrav4.tex`,
`lines 870–890`) of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix
valued orthogonal polynomials* (`arXiv:2510.25948v2`).

## Main declarations
- Symmetric $q$-commutator and Hilbert space: `qBracket`, `Soq3Space`, `soq3Ket`, `soq3Ket_inner`.
- Generators and shifted operator: `soq3K0`, `soq3K1`, `soq3K2`, `soq3P`, `soq3P_def`,
  ket actions `soq3K0_apply_ket`, `soq3K1_apply_ket`, `soq3P_apply_ket`, and self-adjointness
  `soq3K0_isSymmetric`, `soq3K1_isSymmetric`, `soq3P_isSymmetric`.
- Cyclic $\mathfrak{so}_q(3)$ relations and erratum witness: `qBracket_expand`,
  `soq3_bracket_K0_K1`, `soq3_bracket_K1_K2`, `soq3_bracket_K2_K0` (repaired), and
  `soq3_bracket_K0_K2_counterexample` (`[K₀, K₂]_{π/3} ≠ K₁`).

## Source correspondence
- `lines 870–889`: `qBracket`, `Soq3Space`, `soq3Ket`, `soq3K0`, `soq3K1`, `soq3K2`, `soq3P`,
  `soq3_bracket_K0_K1`, `soq3_bracket_K1_K2`, `soq3_bracket_K2_K0`.

## Formalization Notes
- `line 874`: the cyclic relation `[K₀, K₂]_ω = K₁` has reversed bracket order; the true cyclic
  identity is `[K₂, K₀]_ω = -K₁` (`soq3_bracket_K2_K0`), and `[K₀, K₂]_{π/3} ≠ K₁` at `N = 3`,
  `d = 2` (`soq3_bracket_K0_K2_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Complex Real
open scoped InnerProductSpace

/-! ### 1. $q$-Commutator and $\mathfrak{so}_q(3)$ Representation -/
section Soq3Algebra

/-- Symmetric `q`-commutator `[A, B]_ω = exp(iω/2) A B - exp(-iω/2) B A`. -/
noncomputable def qBracket {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : ℝ) (A B : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  Complex.exp (Complex.I * (ω : ℂ) / 2) • (A ∘ₗ B) -
    Complex.exp (-(Complex.I * (ω : ℂ) / 2)) • (B ∘ₗ A)

/-- Finite-dimensional Hilbert space `ℂ^{d+1}` carrying the `(d + 1)`-dim representation. -/
abbrev Soq3Space (d : ℕ) := EuclideanSpace ℂ (Fin (d + 1))

/-- Canonical orthonormal basis `|k⟩` (`0 ≤ k ≤ d`) of `Soq3Space d`. -/
noncomputable def soq3Ket (d : ℕ) : OrthonormalBasis (Fin (d + 1)) ℂ (Soq3Space d) :=
  EuclideanSpace.basisFun (Fin (d + 1)) ℂ

@[simp] theorem soq3Ket_inner (d : ℕ) (k : Fin (d + 1)) (v : Soq3Space d) :
    ⟪soq3Ket d k, v⟫_ℂ = v k := EuclideanSpace.basisFun_inner (Fin (d + 1)) ℂ v k

/-- Generator `K₀`: diagonal on `soq3Ket d` with eigenvalues `soq3Lambda N d k`. -/
noncomputable def soq3K0 (N d : ℕ) : Soq3Space d →ₗ[ℂ] Soq3Space d :=
  (soq3Ket d).toBasis.constr ℂ fun k ↦ (soq3Lambda N d k.1 : ℂ) • soq3Ket d k

/-- Generator `K₁`: symmetric tridiagonal shift on `soq3Ket d` with weights `soq3Rho N d`. -/
noncomputable def soq3K1 (N d : ℕ) : Soq3Space d →ₗ[ℂ] Soq3Space d :=
  (soq3Ket d).toBasis.constr ℂ fun k ↦
    (if hk : k.1 + 1 ≤ d then (soq3Rho N d (k.1 + 1) : ℂ) • soq3Ket d ⟨k.1 + 1, by omega⟩
      else 0) +
    (if hk0 : 0 < k.1 then (soq3Rho N d k.1 : ℂ) • soq3Ket d ⟨k.1 - 1, by omega⟩ else 0)

/-- Generator `K₂ = [K₀, K₁]_ω`. -/
noncomputable def soq3K2 (N d : ℕ) : Soq3Space d →ₗ[ℂ] Soq3Space d :=
  qBracket (soq3Omega N) (soq3K0 N d) (soq3K1 N d)

/-- Shifted operator `P = K₁ + b I`. -/
noncomputable def soq3P (N d : ℕ) (b : ℝ) : Soq3Space d →ₗ[ℂ] Soq3Space d :=
  soq3K1 N d + (b : ℂ) • LinearMap.id

/-- Equational definition of `soq3P`. -/
theorem soq3P_def (N d : ℕ) (b : ℝ) :
    soq3P N d b = soq3K1 N d + (b : ℂ) • LinearMap.id := rfl

@[simp] theorem soq3K0_apply_ket (N d : ℕ) (k : Fin (d + 1)) :
    soq3K0 N d (soq3Ket d k) = (soq3Lambda N d k.1 : ℂ) • soq3Ket d k :=
  (soq3Ket d).toBasis.constr_basis ℂ _ k

@[simp] theorem soq3K1_apply_ket (N d : ℕ) (k : Fin (d + 1)) :
    soq3K1 N d (soq3Ket d k) =
      (if hk : k.1 + 1 ≤ d then (soq3Rho N d (k.1 + 1) : ℂ) • soq3Ket d ⟨k.1 + 1, by omega⟩
        else 0) +
      (if hk0 : 0 < k.1 then (soq3Rho N d k.1 : ℂ) • soq3Ket d ⟨k.1 - 1, by omega⟩ else 0) :=
  (soq3Ket d).toBasis.constr_basis ℂ _ k

/-- Explicit tridiagonal action of `P = K₁ + b I` on canonical basis vectors `|k⟩`. -/
theorem soq3P_apply_ket (N d : ℕ) (b : ℝ) (k : Fin (d + 1)) :
    soq3P N d b (soq3Ket d k) =
      (if hk : k.1 + 1 ≤ d then (soq3Rho N d (k.1 + 1) : ℂ) • soq3Ket d ⟨k.1 + 1, by omega⟩
        else 0) + (b : ℂ) • soq3Ket d k +
      (if hk0 : 0 < k.1 then (soq3Rho N d k.1 : ℂ) • soq3Ket d ⟨k.1 - 1, by omega⟩ else 0) := by
  simp only [soq3P, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    soq3K1_apply_ket]; abel

/-- Criterion for self-adjointness on `Soq3Space d` via matrix entries in `soq3Ket d`. -/
theorem soq3_isSymmetric_of_ket {d : ℕ} (T : Soq3Space d →ₗ[ℂ] Soq3Space d)
    (hT : ∀ i j : Fin (d + 1),
      ⟪T (soq3Ket d i), soq3Ket d j⟫_ℂ = ⟪soq3Ket d i, T (soq3Ket d j)⟫_ℂ) : T.IsSymmetric := by
  intro x y; rw [← (soq3Ket d).sum_repr' x, ← (soq3Ket d).sum_repr' y]
  simp_rw [map_sum, LinearMap.map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hT i j]

/-- Self-adjointness of `K₀` on `Soq3Space d`. -/
theorem soq3K0_isSymmetric (N d : ℕ) : (soq3K0 N d).IsSymmetric := by
  refine soq3_isSymmetric_of_ket _ fun i j ↦ ?_
  simp only [soq3K0_apply_ket, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp (soq3Ket d).orthonormal i j, Complex.conj_ofReal]
  split_ifs with hij <;> simp [hij]

private lemma inner_ket_K1_ket (N d : ℕ) (i j : Fin (d + 1)) :
    ⟪soq3Ket d i, soq3K1 N d (soq3Ket d j)⟫_ℂ =
      ((if j.1 + 1 = i.1 then soq3Rho N d (j.1 + 1)
        else if i.1 + 1 = j.1 then soq3Rho N d j.1 else 0 : ℝ) : ℂ) := by
  have ho := orthonormal_iff_ite.mp (soq3Ket d).orthonormal
  have hi {P : Prop} [Decidable P] (c : ℝ) (f : P → Fin (d + 1)) :
      ⟪soq3Ket d i, if h : P then (c : ℂ) • soq3Ket d (f h) else 0⟫_ℂ =
        ((if h : P then if i = f h then c else 0 else 0 : ℝ) : ℂ) := by
    by_cases h : P <;> simp only [h, ↓reduceDIte, inner_zero_right, Complex.ofReal_zero]
    simp only [inner_smul_right, ho]; split_ifs <;> simp
  rw [soq3K1_apply_ket, inner_add_right, hi, hi, ← Complex.ofReal_add]; congr 1
  have t1 : (if hk : j.1 + 1 ≤ d then if i = ⟨j.1 + 1, by omega⟩ then soq3Rho N d (j.1 + 1)
      else 0 else 0) = if j.1 + 1 = i.1 then soq3Rho N d (j.1 + 1) else 0 := by
    by_cases hk : j.1 + 1 ≤ d
    · simp [hk, Fin.ext_iff, eq_comm]
    · simp [hk, show j.1 + 1 ≠ i.1 by omega]
  have t2 : (if hk0 : 0 < j.1 then if i = ⟨j.1 - 1, by omega⟩ then soq3Rho N d j.1
      else 0 else 0) = if i.1 + 1 = j.1 then soq3Rho N d j.1 else 0 := by
    by_cases hk0 : 0 < j.1
    · simp [hk0, Fin.ext_iff, show i.1 = j.1 - 1 ↔ i.1 + 1 = j.1 by omega]
    · simp [hk0, show i.1 + 1 ≠ j.1 by omega]
  rw [t1, t2]; by_cases h12 : j.1 + 1 = i.1 <;> simp [h12]; omega

/-- Self-adjointness of `K₁` on `Soq3Space d`. -/
theorem soq3K1_isSymmetric (N d : ℕ) : (soq3K1 N d).IsSymmetric := by
  refine soq3_isSymmetric_of_ket _ fun i j ↦ ?_
  rw [← inner_conj_symm _ (soq3Ket d j), inner_ket_K1_ket, inner_ket_K1_ket, Complex.conj_ofReal]
  congr 1; split_ifs <;> simp_all; omega

/-- Self-adjointness of `P = K₁ + b I` on `Soq3Space d`. -/
theorem soq3P_isSymmetric (N d : ℕ) (b : ℝ) : (soq3P N d b).IsSymmetric :=
  (soq3K1_isSymmetric N d).add (LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal b))

/-- Expansion of the nested `q`-commutators `[B, [A, B]_ω]_ω` and `[[A, B]_ω, A]_ω` into
Dolan–Grady trilinear forms. -/
theorem qBracket_expand {V : Type*} [AddCommGroup V] [Module ℂ V] (ω : ℝ) (A B : V →ₗ[ℂ] V) :
    (qBracket ω B (qBracket ω A B) = (2 * Real.cos ω : ℂ) • (B ∘ₗ A ∘ₗ B) - B ∘ₗ B ∘ₗ A -
      A ∘ₗ B ∘ₗ B) ∧ (qBracket ω (qBracket ω A B) A = (2 * Real.cos ω : ℂ) • (A ∘ₗ B ∘ₗ A) -
      B ∘ₗ A ∘ₗ A - A ∘ₗ A ∘ₗ B) := by
  have h12 : Complex.exp (I * (ω : ℂ) / 2) * Complex.exp (-(I * (ω : ℂ) / 2)) = 1 := by
    simp [← Complex.exp_add]
  have hcos : Complex.exp (I * (ω : ℂ) / 2) ^ 2 + Complex.exp (-(I * (ω : ℂ) / 2)) ^ 2 =
      (2 * Real.cos ω : ℂ) := by
    rw [sq, sq, ← Complex.exp_add, ← Complex.exp_add,
      show I * (ω : ℂ) / 2 + I * (ω : ℂ) / 2 = (ω : ℂ) * I by ring,
      show -(I * (ω : ℂ) / 2) + -(I * (ω : ℂ) / 2) = (-(ω : ℂ)) * I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  constructor <;> ext x <;>
    simp only [qBracket, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub,
      LinearMap.map_smul, smul_sub, smul_smul, h12, mul_comm _ (Complex.exp (I * _ / 2)), one_smul,
      ← sq] <;> rw [← hcos, add_smul] <;> abel

/-- Defining `q`-commutator relation `[K₀, K₁]_ω = K₂`. -/
theorem soq3_bracket_K0_K1 (N d : ℕ) :
    qBracket (soq3Omega N) (soq3K0 N d) (soq3K1 N d) = soq3K2 N d := rfl

/-- Cyclic `q`-commutator relation `[K₁, K₂]_ω = -K₀` (`line 874`). -/
theorem soq3_bracket_K1_K2 {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) :
    qBracket (soq3Omega N) (soq3K1 N d) (soq3K2 N d) = -soq3K0 N d := by
  refine (soq3Ket d).toBasis.ext fun j ↦ ?_; ext i
  simp only [OrthonormalBasis.coe_toBasis, ← soq3Ket_inner, soq3K2,
    (qBracket_expand (soq3Omega N) _ _).1, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, inner_sub_right, inner_smul_right, inner_neg_right]
  rw [← soq3K1_isSymmetric N d _ (soq3K0 N d _), ← soq3K1_isSymmetric N d _ (soq3K1 N d _),
    soq3K0_apply_ket, LinearMap.map_smul, inner_smul_right,
    ← soq3K0_isSymmetric N d (soq3Ket d i), soq3K0_apply_ket, inner_smul_left,
    Complex.conj_ofReal, ← soq3K1_isSymmetric N d (soq3Ket d i)]
  have hk0 (v : Soq3Space d) (k : Fin (d + 1)) :
      (soq3K0 N d v).ofLp k = (soq3Lambda N d k.1 : ℂ) * v.ofLp k := by
    rw [← soq3Ket_inner d k, ← soq3K0_isSymmetric N d, soq3K0_apply_ket, inner_smul_left,
      Complex.conj_ofReal, soq3Ket_inner]
  let c (m k : ℕ) : ℝ :=
    if m + 1 = k then soq3Rho N d (m + 1) else if k + 1 = m then soq3Rho N d m else 0
  have hu (m k : Fin (d + 1)) : (soq3K1 N d (soq3Ket d m)).ofLp k = (c m.1 k.1 : ℂ) := by
    rw [← soq3Ket_inner d k, inner_ket_K1_ket]
  have hsum : 2 * (Real.cos (soq3Omega N) : ℂ) *
      ⟪soq3K1 N d (soq3Ket d i), soq3K0 N d (soq3K1 N d (soq3Ket d j))⟫_ℂ -
      (soq3Lambda N d j.1 : ℂ) * ⟪soq3K1 N d (soq3Ket d i), soq3K1 N d (soq3Ket d j)⟫_ℂ -
      (soq3Lambda N d i.1 : ℂ) * ⟪soq3K1 N d (soq3Ket d i), soq3K1 N d (soq3Ket d j)⟫_ℂ =
      ((∑ k : Fin (d + 1), c i.1 k.1 * c j.1 k.1 * (2 * Real.cos (soq3Omega N) *
        soq3Lambda N d k.1 - soq3Lambda N d i.1 - soq3Lambda N d j.1) : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    simp only [hk0, hu, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
  rw [hsum, inner_smul_right, orthonormal_iff_ite.mp (soq3Ket d).orthonormal i j]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one, ← Complex.ofReal_neg]; congr 1
    have hsplit {f : Fin (d + 1) → ℝ} (hf : ∀ k : Fin (d + 1), k.1 ≠ i.1 + 1 → k.1 + 1 ≠ i.1 →
        f k = 0) : ∑ k : Fin (d + 1), f k = (if hi : i.1 + 1 ≤ d then f ⟨i.1 + 1, by omega⟩
          else 0) + (if hi0 : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) := by
      have heq (k : Fin (d + 1)) : f k =
          (if k.1 = i.1 + 1 then f k else 0) + (if k.1 + 1 = i.1 then f k else 0) := by
        by_cases h1 : k.1 = i.1 + 1
        · simp [h1, show i.1 + 1 + 1 ≠ i.1 by omega]
        · by_cases h2 : k.1 + 1 = i.1 <;> simp [h1, h2, hf k]
      rw [Finset.sum_congr rfl fun k _ ↦ heq k, Finset.sum_add_distrib]; congr 1
      · by_cases hi : i.1 + 1 ≤ d
        · rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩ (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (Fin.ext h) hk) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hi]
        · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi]
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      · by_cases hi0 : 0 < i.1
        · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩ (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (Fin.ext (by dsimp; omega)) hk) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [hi0, show i.1 - 1 + 1 = i.1 by omega]
        · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi0]
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hsplit fun k h1 h2 ↦ by simp [c, h1.symm, h2]]
    have ht1 : (if hi : i.1 + 1 ≤ d then c i.1 (i.1 + 1) ^ 2 * (2 * Real.cos (soq3Omega N) *
        soq3Lambda N d (i.1 + 1) - 2 * soq3Lambda N d i.1) else 0) = -(2 * soq3Rho N d (i.1 + 1)
          ^ 2 * Real.sin (soq3Omega N * ((i.1 : ℝ) + soq3Beta N d + 1))) := by
      by_cases hi : i.1 + 1 ≤ d
      · have hcd := soq3_cos_lambda_diff hN ((i.1 : ℝ) + soq3Beta N d) 1 (Or.inl rfl)
        simp only [hi, ↓reduceDIte, show c i.1 (i.1 + 1) = soq3Rho N d (i.1 + 1) by simp [c],
          soq3Lambda_def, Nat.cast_add, Nat.cast_one] at hcd ⊢
        rw [show (i.1 : ℝ) + 1 + soq3Beta N d = (i.1 : ℝ) + soq3Beta N d + 1 by ring]
        linear_combination 2 * soq3Rho N d (i.1 + 1) ^ 2 * hcd
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi, show i.1 = d by omega,
          soq3Rho_succ_top (by omega)]; ring
    have ht2 : (if hi0 : 0 < i.1 then c i.1 (i.1 - 1) ^ 2 * (2 * Real.cos (soq3Omega N) *
        soq3Lambda N d (i.1 - 1) - 2 * soq3Lambda N d i.1) else 0) = 2 * soq3Rho N d i.1 ^ 2 *
          Real.sin (soq3Omega N * ((i.1 : ℝ) + soq3Beta N d - 1)) := by
      by_cases hi0 : 0 < i.1
      · have hcd := soq3_cos_lambda_diff hN ((i.1 : ℝ) + soq3Beta N d) (-1) (Or.inr rfl)
        have hc2 : c i.1 (i.1 - 1) = soq3Rho N d i.1 := by
          simp [c, show i.1 + 1 ≠ i.1 - 1 by omega, show i.1 - 1 + 1 = i.1 by omega]
        simp only [hi0, ↓reduceDIte, hc2, soq3Lambda_def, Nat.cast_sub hi0, Nat.cast_one]
          at hcd ⊢
        rw [show (i.1 : ℝ) - 1 + soq3Beta N d = (i.1 : ℝ) + soq3Beta N d + -1 by ring,
          show (i.1 : ℝ) + soq3Beta N d - 1 = (i.1 : ℝ) + soq3Beta N d + -1 by ring]
        linear_combination 2 * soq3Rho N d i.1 ^ 2 * hcd
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hi0, show i.1 = 0 by omega, soq3Rho_zero]; ring
    simp only [sub_sub, ← two_mul, ← sq] at ht1 ht2 ⊢; rw [ht1, ht2]
    linear_combination soq3_diag_identity hN hdN (Nat.lt_succ_iff.mp i.isLt)
  · simp only [hij, ↓reduceIte, mul_zero, neg_zero, Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [c]; split_ifs with h1 h2 h3 h4 <;> try simp only [zero_mul, mul_zero]
    · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij
    · rw [show j.1 = i.1 + 2 by omega, show k.1 = i.1 + 1 by omega,
        show 2 * Real.cos (soq3Omega N) * soq3Lambda N d (i.1 + 1) - soq3Lambda N d i.1 -
          soq3Lambda N d (i.1 + 2) = 0 by linarith [soq3Lambda_three_term N d i.1], mul_zero]
    · rw [show i.1 = j.1 + 2 by omega, show k.1 = j.1 + 1 by omega,
        show 2 * Real.cos (soq3Omega N) * soq3Lambda N d (j.1 + 1) - soq3Lambda N d (j.1 + 2) -
          soq3Lambda N d j.1 = 0 by linarith [soq3Lambda_three_term N d j.1], mul_zero]
    · exact absurd (Fin.ext (by omega : i.1 = j.1)) hij

/-- Repaired cyclic relation (`line 874`): `[K₂, K₀]_ω = -K₁`. -/
theorem soq3_bracket_K2_K0 {N d : ℕ} (hN : 2 ≤ N) :
    qBracket (soq3Omega N) (soq3K2 N d) (soq3K0 N d) = -soq3K1 N d := by
  refine (soq3Ket d).toBasis.ext fun j ↦ ?_; ext i
  simp only [OrthonormalBasis.coe_toBasis, ← soq3Ket_inner, soq3K2,
    (qBracket_expand (soq3Omega N) _ _).2, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, inner_sub_right, inner_smul_right, inner_neg_right,
    soq3K0_apply_ket, LinearMap.map_smul]
  have hK0L (v : Soq3Space d) : ⟪soq3Ket d i, soq3K0 N d v⟫_ℂ =
      (soq3Lambda N d i.1 : ℂ) * ⟪soq3Ket d i, v⟫_ℂ := by
    rw [← soq3K0_isSymmetric N d, soq3K0_apply_ket, inner_smul_left, Complex.conj_ofReal]
  rw [hK0L, hK0L, hK0L, show 2 * (Real.cos (soq3Omega N) : ℂ) * ((soq3Lambda N d j.1 : ℂ) *
        ((soq3Lambda N d i.1 : ℂ) * ⟪soq3Ket d i, soq3K1 N d (soq3Ket d j)⟫_ℂ)) -
      (soq3Lambda N d j.1 : ℂ) * ((soq3Lambda N d j.1 : ℂ) *
        ⟪soq3Ket d i, soq3K1 N d (soq3Ket d j)⟫_ℂ) - (soq3Lambda N d i.1 : ℂ) *
      ((soq3Lambda N d i.1 : ℂ) * ⟪soq3Ket d i, soq3K1 N d (soq3Ket d j)⟫_ℂ) =
      ((2 * Real.cos (soq3Omega N) * soq3Lambda N d j.1 * soq3Lambda N d i.1 -
        soq3Lambda N d j.1 ^ 2 - soq3Lambda N d i.1 ^ 2 : ℝ) : ℂ) *
        ⟪soq3Ket d i, soq3K1 N d (soq3Ket d j)⟫_ℂ by push_cast; ring, inner_ket_K1_ket,
    ← Complex.ofReal_mul, ← Complex.ofReal_neg]; congr 1
  split_ifs with h1 h2
  · rw [← h1, soq3Lambda_adj_sq hN]; ring
  · rw [show 2 * Real.cos (soq3Omega N) * soq3Lambda N d j.1 * soq3Lambda N d i.1 -
      soq3Lambda N d j.1 ^ 2 - soq3Lambda N d i.1 ^ 2 = 2 * Real.cos (soq3Omega N) *
      soq3Lambda N d i.1 * soq3Lambda N d j.1 - soq3Lambda N d i.1 ^ 2 -
      soq3Lambda N d j.1 ^ 2 by ring, ← h2, soq3Lambda_adj_sq hN]; ring
  · ring

/-- Erratum counterexample for `line 874` `[K₀, K₂]_ω = K₁`: `[K₀, K₂]_{π/3} ≠ K₁`. -/
theorem soq3_bracket_K0_K2_counterexample :
    qBracket (Real.pi / 3) (soq3K0 3 2) (soq3K2 3 2) ≠ soq3K1 3 2 := by
  intro h; have hk := congrArg (fun T : Soq3Space 2 →ₗ[ℂ] Soq3Space 2 ↦
    ⟪soq3Ket 2 1, T (soq3Ket 2 0)⟫_ℂ) h
  have hl0 : soq3Lambda 3 2 0 = 1 := by
    rw [soq3Lambda_def, Nat.cast_zero, show soq3Omega 3 * (0 + soq3Beta 3 2) = Real.pi / 6 by
      simp only [soq3Omega_def, soq3Beta_def]; norm_num; ring, Real.cos_pi_div_six, soq3Omega_def,
      Nat.cast_ofNat, Real.sin_pi_div_three, div_self (by positivity)]
  have hl1 : soq3Lambda 3 2 1 = 0 := by
    rw [soq3Lambda_def, Nat.cast_one, show soq3Omega 3 * (1 + soq3Beta 3 2) = Real.pi / 2 by
      simp only [soq3Omega_def, soq3Beta_def]; norm_num; ring, Real.cos_pi_div_two, zero_div]
  have hK10 : soq3K1 3 2 (soq3Ket 2 0) = (soq3Rho 3 2 1 : ℂ) • soq3Ket 2 1 := by
    simp [soq3K1_apply_ket]
  have hK0K1 : soq3K0 3 2 (soq3Ket 2 1) = 0 := by simp [soq3K0_apply_ket, hl1]
  have hK0K0 : soq3K0 3 2 (soq3Ket 2 0) = soq3Ket 2 0 := by simp [soq3K0_apply_ket, hl0]
  have hK20 : soq3K2 3 2 (soq3Ket 2 0) =
      -(Complex.exp (-(I * (soq3Omega 3 : ℂ) / 2)) * (soq3Rho 3 2 1 : ℂ)) • soq3Ket 2 1 := by
    simp only [soq3K2, qBracket, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hK0K0, hK10, LinearMap.map_smul, hK0K1, smul_zero, zero_sub, neg_smul, smul_smul]
  rw [show (Real.pi / 3 : ℝ) = soq3Omega 3 from (soq3Omega_def 3).symm, qBracket,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, hK0K0, hK20, LinearMap.map_smul, hK0K1, smul_zero, smul_zero, zero_sub,
    hK10, inner_neg_right, inner_smul_right, inner_smul_right, inner_smul_right,
    orthonormal_iff_ite.mp (soq3Ket 2).orthonormal 1 1] at hk
  simp only [↓reduceIte, mul_one] at hk
  have hexp : Complex.exp (-(I * (soq3Omega 3 : ℂ) / 2)) *
      Complex.exp (-(I * (soq3Omega 3 : ℂ) / 2)) = 1 :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (soq3Rho_pos (N := 3) (d := 2) (k := 1)
      (by omega) (by omega) le_rfl (by omega)).ne') (by linear_combination hk)
  rw [← Complex.exp_add, show -(I * (soq3Omega 3 : ℂ) / 2) + -(I * (soq3Omega 3 : ℂ) / 2) =
    ((-(Real.pi / 3) : ℝ) : ℂ) * I by simp [soq3Omega_def]; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
  have him := congrArg Complex.im hexp; simp [Real.sin_pi_div_three] at him

end Soq3Algebra

end Papers.arxiv_2510_25948
