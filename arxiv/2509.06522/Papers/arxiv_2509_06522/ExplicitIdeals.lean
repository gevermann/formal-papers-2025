module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, and
Krishnarjun Krishnamoorthy, "Diophantine tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$",
arXiv:2509.06522 (v1), https://arxiv.org/abs/2509.06522v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_06522.Defs
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import TauCeti.NumberTheory.NumberField.Quadratic.Norm

/-!
# Explicit Integral Ideals for Coprime Diophantine Pairs

Explicit construction and absolute-norm computation of integral ideals in
$\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$ associated to coprime Diophantine pairs, together with a
concrete pair-dependence witness for triples, for the Lean 4 formalization of Kalyan Chakraborty,
Shubham Gupta, and Krishnarjun Krishnamoorthy, *"Diophantine tuples and Integral Ideals of
$\mathbb{Q}(\sqrt{d})$"* (`arXiv:2509.06522v1`).

## Main declarations (in `Papers.arxiv_2509_06522`)

- **Explicit candidate ideal (`QuadraticAlgebra`)**:
  - `QuadraticAlgebra.diophantinePairIdeal`, `QuadraticAlgebra.diophantinePairIdeal_def`:
    the integral ideal $\mathfrak{a}_i = \langle a_i, x + \sqrt{n}\rangle$ in
    $\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$.
  - `QuadraticAlgebra.natCast_mem_diophantinePairIdeal`,
    `QuadraticAlgebra.intCast_add_integralSqrt_mem_diophantinePairIdeal`,
    `QuadraticAlgebra.span_natCast_le_diophantinePairIdeal`,
    `QuadraticAlgebra.span_intCast_add_integralSqrt_le_diophantinePairIdeal`,
    `QuadraticAlgebra.absNorm_span_intCast_add_integralSqrt`: generator membership, principal-ideal
    inclusions, and the absolute norm $|x^2 - n|$ of $\langle x + \sqrt{n}\rangle$.
- **Norm divisibility and principal product (`QuadraticAlgebra`)**:
  - `QuadraticAlgebra.pos_of_mul_add_eq_sq`: automatic strict positivity $a_1 > 0$ and $a_2 > 0$
    from $a_1 a_2 + n = x^2$ when $n$ is not a square.
  - `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_sq`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_mul`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_left`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_right`: divisibility
    $\mathcal{N}(\mathfrak{a}_i) \mid a_i^2$, $\mathcal{N}(\mathfrak{a}_i) \mid a_1 a_2$, and
    hence $\mathcal{N}(\mathfrak{a}_i) \mid a_i$ for coprime $a_1, a_2$.
  - `QuadraticAlgebra.diophantinePairIdeal_mul_eq_span`: the product identity
    $\mathfrak{a}_1 \mathfrak{a}_2 = \langle x + \sqrt{n}\rangle$ for coprime $a_1, a_2$ with
    $a_1 a_2 + n = x^2$.
- **Exact norms and ideal-norm sets (`QuadraticAlgebra`, `Finset`)**:
  - `QuadraticAlgebra.absNorm_diophantinePairIdeal_left`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_right`,
    `QuadraticAlgebra.isPrincipal_diophantinePairIdeal_mul`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_and_isPrincipal_mul`: general non-square form
    giving $\mathcal{N}(\mathfrak{a}_1) = a_1$, $\mathcal{N}(\mathfrak{a}_2) = a_2$, and
    principality of $\mathfrak{a}_1 \mathfrak{a}_2$.
  - `QuadraticAlgebra.not_isSquare_of_squarefree_of_ne_one`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_of_squarefree`: specialization to squarefree
    integers $n \ne 1$.
  - `Finset.isIdealNormSet_pair_of_coprime`: every distinct coprime pair $\{a_1, a_2\}$ with
    $a_1 a_2 + n = x^2$ is an ideal-norm $D(n)$ Diophantine set.
- **Pair-dependence witness (`Finset`, `QuadraticAlgebra`)**:
  - `Finset.isDiophantineTuple_neg_three_one_four_seven`,
    `Finset.isDiophantineSet_neg_three_one_four_seven`,
    `QuadraticAlgebra.diophantinePairIdeal_pair_dependence_neg_three`: the pairwise-coprime
    $D(-3)$ Diophantine triple $\{1, 4, 7\}$ and proof that pairing $7$ with $1$ ($x = 2$) versus
    with $4$ ($x = 5$) yields two distinct integral ideals of norm $7$ in
    $\mathcal{O}_{\mathbb{Q}(\sqrt{-3})}$.

## Source correspondence

- Section 1.1 (`KSK.tex`, lines 126–135):
  - Theorem 2:
    `QuadraticAlgebra.diophantinePairIdeal`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_and_isPrincipal_mul`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_left`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_right`,
    `QuadraticAlgebra.isPrincipal_diophantinePairIdeal_mul`,
    `QuadraticAlgebra.not_isSquare_of_squarefree_of_ne_one`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_of_squarefree`,
    `Finset.isIdealNormSet_pair_of_coprime`
  - Remark 1 (`KSK.tex`, lines 133–135):
    `Finset.isDiophantineTuple_neg_three_one_four_seven`,
    `Finset.isDiophantineSet_neg_three_one_four_seven`,
    `QuadraticAlgebra.diophantinePairIdeal_pair_dependence_neg_three`
- Section 4 (`\label{ex_id}`, `KSK.tex`, lines 244–260):
  - Generator norm divisibility (`KSK.tex`, line 248):
    `QuadraticAlgebra.absNorm_span_intCast_add_integralSqrt`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_sq`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_mul`
  - Equation `(4.1)` (`\label{NAi}`, `KSK.tex`, lines 251–253):
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_left`,
    `QuadraticAlgebra.absNorm_diophantinePairIdeal_dvd_right`
  - Principal product identity (`KSK.tex`, lines 255–260):
    `QuadraticAlgebra.pos_of_mul_add_eq_sq`,
    `QuadraticAlgebra.diophantinePairIdeal_mul_eq_span`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_06522

public section

open _root_.NumberField _root_.QuadraticAlgebra
open scoped NumberField Papers.arxiv_2509_06522

/-! ### 1. Explicit candidate ideal $\mathfrak{a}_i = \langle a_i, x + \sqrt{n}\rangle$ -/

namespace QuadraticAlgebra

/-- For a non-square integer $n \in \mathbb{Z}$, a natural number $a \in \mathbb{N}$, and an
integer $x \in \mathbb{Z}$, `QuadraticAlgebra.diophantinePairIdeal n a x` is the explicit integral
ideal $\langle a, x + \sqrt{n}\rangle$ of $\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
noncomputable def diophantinePairIdeal (n : ℤ) [Fact (¬ IsSquare n)] (a : ℕ) (x : ℤ) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) :=
  Ideal.span {(a : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)),
    (x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
      NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))}

/-- Unfolding identity for `QuadraticAlgebra.diophantinePairIdeal`. -/
theorem diophantinePairIdeal_def (n : ℤ) [Fact (¬ IsSquare n)] (a : ℕ) (x : ℤ) :
    diophantinePairIdeal n a x =
      Ideal.span {(a : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)),
        (x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
          NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))} := by
  rfl

/-- The natural-number generator $a$ belongs to $\langle a, x + \sqrt{n}\rangle$. -/
@[simp]
theorem natCast_mem_diophantinePairIdeal {n : ℤ} [Fact (¬ IsSquare n)] (a : ℕ) (x : ℤ) :
    (a : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) ∈ diophantinePairIdeal n a x :=
  Ideal.subset_span (by simp)

/-- The quadratic generator $x + \sqrt{n}$ belongs to $\langle a, x + \sqrt{n}\rangle$. -/
@[simp]
theorem intCast_add_integralSqrt_mem_diophantinePairIdeal {n : ℤ} [Fact (¬ IsSquare n)] (a : ℕ)
    (x : ℤ) :
    (x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
        NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n)) ∈
      diophantinePairIdeal n a x :=
  Ideal.subset_span (by simp)

/-- The principal ideal $(a)$ is contained in $\langle a, x + \sqrt{n}\rangle$. -/
theorem span_natCast_le_diophantinePairIdeal {n : ℤ} [Fact (¬ IsSquare n)] (a : ℕ) (x : ℤ) :
    Ideal.span {(a : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0))} ≤ diophantinePairIdeal n a x := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact natCast_mem_diophantinePairIdeal a x

/-- The principal ideal $(x + \sqrt{n})$ is contained in $\langle a, x + \sqrt{n}\rangle$. -/
theorem span_intCast_add_integralSqrt_le_diophantinePairIdeal {n : ℤ} [Fact (¬ IsSquare n)]
    (a : ℕ) (x : ℤ) :
    Ideal.span {(x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
        NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))} ≤
      diophantinePairIdeal n a x := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact intCast_add_integralSqrt_mem_diophantinePairIdeal a x

private lemma absNorm_span_natCast_eq_sq {n : ℤ} [Fact (¬ IsSquare n)] (a : ℕ) :
    Ideal.absNorm (Ideal.span {(a : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0))}) = a ^ 2 := by
  let θ : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0) :=
    NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))
  have ha : (a : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) =
      ((a : ℤ) : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
        ((0 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) * θ := by
    simp
  rw [Ideal.absNorm_span_singleton, ha,
    TauCeti.NumberField.norm_int_add_mul_gen minpoly_integralSqrt_omega adjoin_integralSqrt_omega]
  simp [Int.natAbs_pow]

/-- The absolute norm of the principal ideal $(x + \sqrt{n})$ in
$\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$ equals $|x^2 - n|$. -/
theorem absNorm_span_intCast_add_integralSqrt {n x : ℤ} [Fact (¬ IsSquare n)] :
    Ideal.absNorm (Ideal.span {(x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
        NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))}) =
      (x ^ 2 - n).natAbs := by
  let θ : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0) :=
    NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))
  have hx : (x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) + θ =
      (x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
        ((1 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) * θ := by
    simp
  rw [Ideal.absNorm_span_singleton, hx,
    TauCeti.NumberField.norm_int_add_mul_gen minpoly_integralSqrt_omega adjoin_integralSqrt_omega]
  simp

/-! ### 2. Norm divisibility and principal ideal product -/

/-- If $n \in \mathbb{Z}$ is not a square and $a_1, a_2 \in \mathbb{N}$ satisfy
$a_1 a_2 + n = x^2$ for some $x \in \mathbb{Z}$, then both $a_1$ and $a_2$ are strictly
positive. -/
theorem pos_of_mul_add_eq_sq {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) : 0 < a₁ ∧ 0 < a₂ := by
  have hnsq : ¬ IsSquare n := Fact.out
  refine ⟨Nat.pos_of_ne_zero fun ha₁ ↦ ?_, Nat.pos_of_ne_zero fun ha₂ ↦ ?_⟩
  · subst ha₁
    exact hnsq ⟨x, by linear_combination h⟩
  · subst ha₂
    exact hnsq ⟨x, by linear_combination h⟩

/-- For any non-square $n \in \mathbb{Z}$, $a \in \mathbb{N}$, and $x \in \mathbb{Z}$, the absolute
norm of $\langle a, x + \sqrt{n}\rangle$ divides $a^2$. -/
theorem absNorm_diophantinePairIdeal_dvd_sq {n : ℤ} [Fact (¬ IsSquare n)] (a : ℕ) (x : ℤ) :
    Ideal.absNorm (diophantinePairIdeal n a x) ∣ a ^ 2 := by
  rw [← absNorm_span_natCast_eq_sq (n := n) a]
  exact Ideal.absNorm_dvd_absNorm_of_le (span_natCast_le_diophantinePairIdeal a x)

/-- If $n \in \mathbb{Z}$ is not a square and $a_1, a_2 \in \mathbb{N}$ satisfy
$a_1 a_2 + n = x^2$, then the absolute norms of both $\langle a_1, x + \sqrt{n}\rangle$ and
$\langle a_2, x + \sqrt{n}\rangle$ divide $a_1 a_2$. -/
theorem absNorm_diophantinePairIdeal_dvd_mul {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    Ideal.absNorm (diophantinePairIdeal n a₁ x) ∣ a₁ * a₂ ∧
      Ideal.absNorm (diophantinePairIdeal n a₂ x) ∣ a₁ * a₂ := by
  have hsub : (x ^ 2 - n).natAbs = a₁ * a₂ := by
    have heq : x ^ 2 - n = ((a₁ * a₂ : ℕ) : ℤ) := by
      push_cast
      linear_combination -h
    rw [heq, Int.natAbs_natCast]
  rw [← hsub, ← absNorm_span_intCast_add_integralSqrt]
  exact ⟨Ideal.absNorm_dvd_absNorm_of_le
      (span_intCast_add_integralSqrt_le_diophantinePairIdeal a₁ x),
    Ideal.absNorm_dvd_absNorm_of_le
      (span_intCast_add_integralSqrt_le_diophantinePairIdeal a₂ x)⟩

/-- If $n \in \mathbb{Z}$ is not a square and coprime natural numbers $a_1, a_2 \in \mathbb{N}$
satisfy $a_1 a_2 + n = x^2$, then the absolute norm of $\langle a_1, x + \sqrt{n}\rangle$ divides
$a_1$. -/
theorem absNorm_diophantinePairIdeal_dvd_left {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    Ideal.absNorm (diophantinePairIdeal n a₁ x) ∣ a₁ := by
  have hdvd_sq : Ideal.absNorm (diophantinePairIdeal n a₁ x) ∣ a₁ * a₁ := by
    simpa [sq] using absNorm_diophantinePairIdeal_dvd_sq (n := n) a₁ x
  have hdvd_mul : Ideal.absNorm (diophantinePairIdeal n a₁ x) ∣ a₁ * a₂ :=
    (absNorm_diophantinePairIdeal_dvd_mul h).1
  have hgcd : Nat.gcd (a₁ * a₁) (a₁ * a₂) = a₁ := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hdvd_gcd := Nat.dvd_gcd hdvd_sq hdvd_mul
  rwa [hgcd] at hdvd_gcd

/-- If $n \in \mathbb{Z}$ is not a square and coprime natural numbers $a_1, a_2 \in \mathbb{N}$
satisfy $a_1 a_2 + n = x^2$, then the absolute norm of $\langle a_2, x + \sqrt{n}\rangle$ divides
$a_2$. -/
theorem absNorm_diophantinePairIdeal_dvd_right {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    Ideal.absNorm (diophantinePairIdeal n a₂ x) ∣ a₂ :=
  absNorm_diophantinePairIdeal_dvd_left hcop.symm (by linear_combination h)

/-- For a non-square integer $n \in \mathbb{Z}$ and coprime natural numbers $a_1, a_2 \in
\mathbb{N}$ satisfying $a_1 a_2 + n = x^2$, the product of
$\mathfrak{a}_1 = \langle a_1, x + \sqrt{n}\rangle$ and
$\mathfrak{a}_2 = \langle a_2, x + \sqrt{n}\rangle$ equals the principal ideal
$\langle x + \sqrt{n}\rangle$. -/
theorem diophantinePairIdeal_mul_eq_span {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    diophantinePairIdeal n a₁ x * diophantinePairIdeal n a₂ x =
      Ideal.span {(x : 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)) +
        NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))} := by
  let R := 𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)
  let θ : R := NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := n))
  let α : R := (x : R) + θ
  apply le_antisymm
  · rw [diophantinePairIdeal_def, diophantinePairIdeal_def, Ideal.span_pair_mul_span_pair,
      Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hα : α ∈ Ideal.span {α} := Ideal.mem_span_singleton_self α
    rcases hz with rfl | rfl | rfl | rfl
    · have hθ_sq : θ ^ 2 = (n : R) :=
        (NumberField.integralSqrt_sq (omega_sq_eq_algebraMap_int (d := n))).trans
          (eq_intCast (algebraMap ℤ R) n)
      have hcast : (a₁ : R) * (a₂ : R) + (n : R) = (x : R) ^ 2 := by
        exact_mod_cast h
      have hprod : (a₁ : R) * (a₂ : R) = ((x : R) - θ) * α := by
        dsimp only [α]
        linear_combination hcast + hθ_sq
      rw [hprod]
      exact Ideal.mul_mem_left _ _ hα
    · exact Ideal.mul_mem_left _ _ hα
    · exact Ideal.mul_mem_right _ _ hα
    · exact Ideal.mul_mem_left _ _ hα
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have huvR : (u : R) * (a₁ : R) + (v : R) * (a₂ : R) = 1 := by
      exact_mod_cast huv
    have hα_eq : α = (u : R) * ((a₁ : R) * α) + (v : R) * (α * (a₂ : R)) := by
      linear_combination -α * huvR
    change α ∈ _
    rw [hα_eq]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ (u : R) ?_) (Ideal.mul_mem_left _ (v : R) ?_)
    · exact Ideal.mul_mem_mul (natCast_mem_diophantinePairIdeal a₁ x)
        (intCast_add_integralSqrt_mem_diophantinePairIdeal a₂ x)
    · exact Ideal.mul_mem_mul (intCast_add_integralSqrt_mem_diophantinePairIdeal a₁ x)
        (natCast_mem_diophantinePairIdeal a₂ x)

/-! ### 3. Exact ideal norms for coprime Diophantine pairs -/

/-- For any non-square integer $n \in \mathbb{Z}$ and coprime natural numbers $a_1, a_2 \in
\mathbb{N}$ satisfying $a_1 a_2 + n = x^2$ for $x \in \mathbb{Z}$, the explicit ideals
$\mathfrak{a}_i = \langle a_i, x + \sqrt{n}\rangle$ satisfy $\mathcal{N}(\mathfrak{a}_1) = a_1$ and
$\mathcal{N}(\mathfrak{a}_2) = a_2$, and $\mathfrak{a}_1 \mathfrak{a}_2$ is principal. -/
theorem absNorm_diophantinePairIdeal_and_isPrincipal_mul {n : ℤ} [Fact (¬ IsSquare n)]
    {a₁ a₂ : ℕ} {x : ℤ} (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    Ideal.absNorm (diophantinePairIdeal n a₁ x) = a₁ ∧
      Ideal.absNorm (diophantinePairIdeal n a₂ x) = a₂ ∧
      (diophantinePairIdeal n a₁ x * diophantinePairIdeal n a₂ x).IsPrincipal := by
  obtain ⟨ha₁, ha₂⟩ := pos_of_mul_add_eq_sq h
  have hle₁ : Ideal.absNorm (diophantinePairIdeal n a₁ x) ≤ a₁ :=
    Nat.le_of_dvd ha₁ (absNorm_diophantinePairIdeal_dvd_left hcop h)
  have hle₂ : Ideal.absNorm (diophantinePairIdeal n a₂ x) ≤ a₂ :=
    Nat.le_of_dvd ha₂ (absNorm_diophantinePairIdeal_dvd_right hcop h)
  have hsub : (x ^ 2 - n).natAbs = a₁ * a₂ := by
    have heq : x ^ 2 - n = ((a₁ * a₂ : ℕ) : ℤ) := by
      push_cast
      linear_combination -h
    rw [heq, Int.natAbs_natCast]
  have hprod : Ideal.absNorm (diophantinePairIdeal n a₁ x) *
      Ideal.absNorm (diophantinePairIdeal n a₂ x) = a₁ * a₂ := by
    rw [← map_mul, diophantinePairIdeal_mul_eq_span hcop h,
      absNorm_span_intCast_add_integralSqrt, hsub]
  refine ⟨by nlinarith, by nlinarith, ⟨_, diophantinePairIdeal_mul_eq_span hcop h⟩⟩

/-- Under the hypotheses $a_1, a_2$ coprime and $a_1 a_2 + n = x^2$ for non-square
$n \in \mathbb{Z}$, the explicit ideal $\mathfrak{a}_1 = \langle a_1, x + \sqrt{n}\rangle$ has
absolute norm $a_1$. -/
theorem absNorm_diophantinePairIdeal_left {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    Ideal.absNorm (diophantinePairIdeal n a₁ x) = a₁ :=
  (absNorm_diophantinePairIdeal_and_isPrincipal_mul hcop h).1

/-- Under the hypotheses $a_1, a_2$ coprime and $a_1 a_2 + n = x^2$ for non-square
$n \in \mathbb{Z}$, the explicit ideal $\mathfrak{a}_2 = \langle a_2, x + \sqrt{n}\rangle$ has
absolute norm $a_2$. -/
theorem absNorm_diophantinePairIdeal_right {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    Ideal.absNorm (diophantinePairIdeal n a₂ x) = a₂ :=
  (absNorm_diophantinePairIdeal_and_isPrincipal_mul hcop h).2.1

/-- Under the hypotheses $a_1, a_2$ coprime and $a_1 a_2 + n = x^2$ for non-square
$n \in \mathbb{Z}$, the product $\mathfrak{a}_1 \mathfrak{a}_2$ of the explicit ideals is a
principal integral ideal. -/
theorem isPrincipal_diophantinePairIdeal_mul {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    (diophantinePairIdeal n a₁ x * diophantinePairIdeal n a₂ x).IsPrincipal :=
  (absNorm_diophantinePairIdeal_and_isPrincipal_mul hcop h).2.2

/-- A squarefree integer $n \ne 1$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_of_squarefree_of_ne_one {n : ℤ} (hsf : Squarefree n) (hn1 : n ≠ 1) :
    ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  rcases Int.isUnit_iff.mp (hsf r dvd_rfl) with rfl | rfl <;> exact hn1 (by ring)

/-- For a squarefree integer $n \ne 1$ and coprime natural numbers $a_1, a_2 \in \mathbb{N}$
satisfying $a_1 a_2 + n = x^2$ for $x \in \mathbb{Z}$, the explicit ideals
$\mathfrak{a}_i = \langle a_i, x + \sqrt{n}\rangle$ have absolute norms $a_1$ and $a_2$
respectively, and their product $\mathfrak{a}_1 \mathfrak{a}_2$ is principal. -/
theorem absNorm_diophantinePairIdeal_of_squarefree {n : ℤ} (hsf : Squarefree n) (hn1 : n ≠ 1)
    {a₁ a₂ : ℕ} {x : ℤ} (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    let _ : Fact (¬ IsSquare n) := ⟨not_isSquare_of_squarefree_of_ne_one hsf hn1⟩
    Ideal.absNorm (diophantinePairIdeal n a₁ x) = a₁ ∧
      Ideal.absNorm (diophantinePairIdeal n a₂ x) = a₂ ∧
      (diophantinePairIdeal n a₁ x * diophantinePairIdeal n a₂ x).IsPrincipal := by
  let _ : Fact (¬ IsSquare n) := ⟨not_isSquare_of_squarefree_of_ne_one hsf hn1⟩
  exact absNorm_diophantinePairIdeal_and_isPrincipal_mul hcop h

end QuadraticAlgebra

namespace Finset

/-- If $n \in \mathbb{Z}$ is not a square and distinct coprime natural numbers $a_1 \ne a_2$
satisfy $a_1 a_2 + n = x^2$ for some $x \in \mathbb{Z}$, then $\{a_1, a_2\}$ is an ideal-norm
$D(n)$ Diophantine set. -/
theorem isIdealNormSet_pair_of_coprime {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hne : a₁ ≠ a₂) (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    IsIdealNormSet ({a₁, a₂} : Finset ℕ) n := by
  obtain ⟨ha₁, ha₂⟩ := QuadraticAlgebra.pos_of_mul_add_eq_sq h
  rw [isIdealNormSet_iff, PaperLib.Finset.isDiophantineSet_pair hne]
  refine ⟨⟨ha₁, ha₂, ⟨x, by rw [h, sq]⟩⟩, ?_⟩
  intro t ht
  rcases _root_.Finset.mem_insert.mp ht with rfl | ht
  · exact ⟨QuadraticAlgebra.diophantinePairIdeal n t x,
      QuadraticAlgebra.absNorm_diophantinePairIdeal_left hcop h⟩
  · rw [_root_.Finset.mem_singleton.mp ht]
    exact ⟨QuadraticAlgebra.diophantinePairIdeal n a₂ x,
      QuadraticAlgebra.absNorm_diophantinePairIdeal_right hcop h⟩

/-- Tuple form of Theorem 2: for a non-square integer $n \in \mathbb{Z}$
and distinct coprime natural numbers $a_1 \ne a_2$ satisfying $a_1 a_2 + n = x^2$ for $x \in
\mathbb{Z}$, the pair $\{a_1, a_2\}$ is an ideal-norm $D(n)$ Diophantine $2$-tuple in
$\mathbb{Q}(\sqrt{n})$. -/
theorem isIdealNormTuple_pair_of_coprime {n : ℤ} [Fact (¬ IsSquare n)] {a₁ a₂ : ℕ} {x : ℤ}
    (hne : a₁ ≠ a₂) (hcop : Nat.Coprime a₁ a₂) (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    IsIdealNormTuple ({a₁, a₂} : Finset ℕ) n 2 :=
  ⟨isIdealNormSet_pair_of_coprime hne hcop h, _root_.Finset.card_pair hne⟩

/-- Tuple form of Theorem 2 for a squarefree integer $n \ne 1$. -/
theorem isIdealNormTuple_pair_of_coprime_of_squarefree {n : ℤ} (hsf : Squarefree n) (hn1 : n ≠ 1)
    {a₁ a₂ : ℕ} {x : ℤ} (hne : a₁ ≠ a₂) (hcop : Nat.Coprime a₁ a₂)
    (h : (a₁ : ℤ) * (a₂ : ℤ) + n = x ^ 2) :
    let _ : Fact (¬ IsSquare n) :=
      ⟨QuadraticAlgebra.not_isSquare_of_squarefree_of_ne_one hsf hn1⟩
    IsIdealNormTuple ({a₁, a₂} : Finset ℕ) n 2 := by
  have : Fact (¬ IsSquare n) := ⟨QuadraticAlgebra.not_isSquare_of_squarefree_of_ne_one hsf hn1⟩
  exact isIdealNormTuple_pair_of_coprime hne hcop h

/-! ### 4. Pair-dependence witness for Diophantine triples -/

/-- The set $\{1, 4, 7\}$ is a $D(-3)$ Diophantine triple, since $1 \cdot 4 - 3 = 1^2$,
$1 \cdot 7 - 3 = 2^2$, and $4 \cdot 7 - 3 = 5^2$. -/
theorem isDiophantineTuple_neg_three_one_four_seven :
    ({1, 4, 7} : Finset ℕ).IsDiophantineTuple (-(3 : ℕ)) 3 := by
  rw [PaperLib.Finset.isDiophantineTuple_triple_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩⟩

/-- The set $\{1, 4, 7\}$ has cardinality $3$ and is a pairwise-coprime $D(-3)$ Diophantine triple,
since $1 \cdot 4 - 3 = 1^2$, $1 \cdot 7 - 3 = 2^2$, and $4 \cdot 7 - 3 = 5^2$. -/
theorem isDiophantineSet_neg_three_one_four_seven :
    ({1, 4, 7} : Finset ℕ).card = 3 ∧ ({1, 4, 7} : Finset ℕ).IsDiophantineSet (-(3 : ℕ)) :=
  ⟨isDiophantineTuple_neg_three_one_four_seven.card_eq,
    isDiophantineTuple_neg_three_one_four_seven.isDiophantineSet⟩

end Finset

namespace QuadraticAlgebra

/-- In the pairwise-coprime $D(-3)$ Diophantine triple $\{1, 4, 7\}$, pairing $a_1 = 7$ with
$a_2 = 1$ ($7 \cdot 1 - 3 = 2^2$) and with $a_3 = 4$ ($7 \cdot 4 - 3 = 5^2$) yields two integral
ideals $\langle 7, 2 + \sqrt{-3}\rangle$ and $\langle 7, 5 + \sqrt{-3}\rangle$ of
$\mathcal{O}_{\mathbb{Q}(\sqrt{-3})}$ that both have absolute norm $7$ yet are distinct ideals. -/
theorem diophantinePairIdeal_pair_dependence_neg_three :
    Ideal.absNorm (diophantinePairIdeal (-(3 : ℕ)) 7 2) = 7 ∧
      Ideal.absNorm (diophantinePairIdeal (-(3 : ℕ)) 7 5) = 7 ∧
      diophantinePairIdeal (-(3 : ℕ)) 7 2 ≠ diophantinePairIdeal (-(3 : ℕ)) 7 5 := by
  have h1 : Ideal.absNorm (diophantinePairIdeal (-(3 : ℕ)) 7 2) = 7 :=
    absNorm_diophantinePairIdeal_left (a₂ := 1) (by decide) (by norm_num)
  have h2 : Ideal.absNorm (diophantinePairIdeal (-(3 : ℕ)) 7 5) = 7 :=
    absNorm_diophantinePairIdeal_left (a₂ := 4) (by decide) (by norm_num)
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  let I := diophantinePairIdeal (-(3 : ℕ)) 7 2
  let θ : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0) :=
    NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := -(3 : ℕ)))
  have h2θ : ((2 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) + θ ∈ I :=
    intCast_add_integralSqrt_mem_diophantinePairIdeal 7 2
  have h5θ : ((5 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) + θ ∈ I := by
    dsimp only [I]
    rw [heq]
    exact intCast_add_integralSqrt_mem_diophantinePairIdeal 7 5
  have h7 : ((7 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) ∈ I :=
    natCast_mem_diophantinePairIdeal 7 2
  have hsub :
      (((5 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) + θ) -
          (((2 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) + θ) ∈ I :=
    I.sub_mem h5θ h2θ
  have hone_eq :
      (1 : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) =
        ((7 : ℕ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) -
          2 * ((((5 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) + θ) -
            (((2 : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) + θ)) := by
    simp only [Nat.cast_ofNat, Int.cast_ofNat]
    ring
  have hone : (1 : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)) ∈ I :=
    hone_eq ▸ I.sub_mem h7 (I.mul_mem_left 2 hsub)
  have htop : I = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    exact hone
  have hnorm_top : Ideal.absNorm I = 1 := by
    rw [htop, ← Ideal.one_eq_top, map_one]
  change Ideal.absNorm I = 7 at h1
  omega

end QuadraticAlgebra

end

end Papers.arxiv_2509_06522
