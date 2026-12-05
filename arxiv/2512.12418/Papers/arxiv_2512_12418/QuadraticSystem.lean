module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrés
   Pérez-Rodríguez, "A note on complete evolution algebras", arXiv:2512.12418,
   https://arxiv.org/abs/2512.12418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.QuadraticSystem
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 2: Quadratic Polynomial Systems over Invertible Matrices

Formalization of Section 2 of Xabier García-Martínez and Andrés
Pérez-Rodríguez, *A note on complete evolution algebras* (`arXiv:2512.12418v1`):

1. **Quadratic system `\eqref{sist_1}` (`SatisfiesSist1`)**:
   - `SatisfiesSist1 A x`: `∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j`.
2. **Homogenization, divisors, infinity locus, and Jacobian (`affinePoly`, `homogPoly`,
   `jacobianMatrix`)**:
   - `affinePoly A i` and `homogPoly A i`
     ($\widetilde{F}_i(x_1,\dots,x_n,t) = x_i^2 - t \sum_j a_{ij} x_j$).
   - `homogPoly_isHomogeneous`: $\widetilde{F}_i$ is homogeneous of total degree $2$.
   - `no_intersection_at_infinity`: at $t = 0$, $\widetilde{F}_i(x, 0) = 0$ forces $x = 0$.
   - `no_common_nonconstant_homogeneous_divisor`: for $n \ge 2$ over any integral domain, no
     homogeneous polynomial $g(x_1,\dots,x_n,t)$ of degree $d \ge 1$ divides all $\widetilde{F}_i$.
   - `jacobianMatrix_zero`, `jacobianMatrix_det_single_nonzero`, and
     `jacobianMatrix_det_single_nonzero_sign_witness`: non-singularity of the Jacobian matrix
     $J(x) = (\partial F_i / \partial x_j)$ at $x = 0$ and at solutions with at most one
     nonzero coordinate.
3. **Theorem 2.1 and Remark 2.2**:
   - `theorem_2_1_exists_nontrivial_sol`, `theorem_2_1_exists_two_nonzero_coords`,
     `theorem_2_1_dim_one_no_two_nonzero_coords`, and `theorem_2_1_nonvacuous_witness`: for
     every complex invertible $n \times n$ matrix $A$, `\eqref{sist_1}` admits a nontrivial
     solution ($n \ge 1$) and a solution with at least two nonzero coordinates ($n \ge 2$).
   - `remark_2_2_real_counterexample_matrix`, `remark_2_2_det_ne_zero`,
     `remark_2_2_only_real_solutions`, and `remark_2_2_no_two_nonzero_real`: over $\mathbb{R}$,
     an invertible $3 \times 3$ matrix whose only real solutions are $(0,0,0)$ and $(1,0,0)$.

## Main declarations

- `Papers.arxiv_2512_12418.SatisfiesSist1`
- `Papers.arxiv_2512_12418.affinePoly`, `Papers.arxiv_2512_12418.homogPoly`
- `Papers.arxiv_2512_12418.no_intersection_at_infinity`,
  `Papers.arxiv_2512_12418.no_common_nonconstant_homogeneous_divisor`
- `Papers.arxiv_2512_12418.jacobianMatrix`, `Papers.arxiv_2512_12418.jacobianMatrix_zero`,
  `Papers.arxiv_2512_12418.jacobianMatrix_det_single_nonzero`,
  `Papers.arxiv_2512_12418.jacobianMatrix_det_single_nonzero_sign_witness`
- `Papers.arxiv_2512_12418.theorem_2_1_exists_nontrivial_sol`,
  `Papers.arxiv_2512_12418.theorem_2_1_exists_two_nonzero_coords`,
  `Papers.arxiv_2512_12418.theorem_2_1_dim_one_no_two_nonzero_coords`,
  `Papers.arxiv_2512_12418.theorem_2_1_nonvacuous_witness`
- `Papers.arxiv_2512_12418.remark_2_2_real_counterexample_matrix`,
  `Papers.arxiv_2512_12418.remark_2_2_det_ne_zero`,
  `Papers.arxiv_2512_12418.remark_2_2_only_real_solutions`,
  `Papers.arxiv_2512_12418.remark_2_2_no_two_nonzero_real`

## Source correspondence

- `conjectures_evolution.tex`:
  - System `\eqref{sist_1}`: `SatisfiesSist1`, `satisfiesSist1_def`, `satisfiesSist1_iff`.
  - Homogenization & Jacobian (`L195-227`): `affinePoly`, `homogPoly`,
    `homogPoly_isHomogeneous`, `no_intersection_at_infinity`,
    `no_common_nonconstant_homogeneous_divisor`, `jacobianMatrix`, `jacobianMatrix_zero`,
    `jacobianMatrix_det_single_nonzero`, `jacobianMatrix_det_single_nonzero_sign_witness`.
  - Theorem 2.1 (`\label{th:sol_sist}`, `L190-193`): `theorem_2_1_exists_nontrivial_sol`,
    `theorem_2_1_exists_two_nonzero_coords`, `theorem_2_1_dim_one_no_two_nonzero_coords`,
    `theorem_2_1_nonvacuous_witness`.
  - Remark 2.2 (`L230-238`): `remark_2_2_real_counterexample_matrix`, `remark_2_2_det_ne_zero`,
    `remark_2_2_only_real_solutions`, `remark_2_2_no_two_nonzero_real`.

## Formalization notes

- In `conjectures_evolution.tex:223` (`arXiv:2512.12418v1`), the cofactor expansion at a
  single-nonzero-coordinate solution yields
  $\det J(x_1, 0, \dots, 0) = (-1)^{n-1} \det(A)$ (`jacobianMatrix_det_single_nonzero`),
  which equals $+\det(A)$ for odd $n$ (`jacobianMatrix_det_single_nonzero_sign_witness`).
- In Theorem 2.1 (`\label{th:sol_sist}`, `conjectures_evolution.tex:190-193`) and its proof
  (`L201`), existence of a solution with at least two nonzero coordinates and pairwise
  coprimality of $x_1^2, \dots, x_n^2$ require $n \ge 2$
  (`theorem_2_1_dim_one_no_two_nonzero_coords`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12418

open EvolutionAlgebra

/-! ### 1. Quadratic System (2.1), Homogenization, and Jacobian -/

section SystemAndHomogenization

/-- The quadratic polynomial system `\eqref{sist_1}`: $x_i^2 = \sum_{j=1}^n a_{ij} x_j$ for all
$i \in \{0, \dots, n - 1\}$. -/
def SatisfiesSist1 {n : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Prop :=
  ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j

theorem satisfiesSist1_def {n : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    SatisfiesSist1 A x = (∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j) := rfl

@[simp, grind =] theorem satisfiesSist1_iff {n : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    SatisfiesSist1 A x ↔ ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j := Iff.rfl

/-- The $i$-th affine polynomial $F_i(x_1, \dots, x_n) = x_i^2 - \sum_{j=1}^n a_{ij} x_j$
defining `\eqref{sist_1}`. -/
noncomputable def affinePoly {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : MvPolynomial (Fin n) K :=
  MvPolynomial.X i ^ 2 - ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j

/-- Evaluation of `affinePoly A i` at `x` vanishes for all `i` iff `SatisfiesSist1 A x`. -/
theorem eval_affinePoly_eq_zero_iff {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (∀ i : Fin n, MvPolynomial.eval x (affinePoly A i) = 0) ↔ SatisfiesSist1 A x := by
  simp [affinePoly, sub_eq_zero, SatisfiesSist1]

/-- The $i$-th homogenized polynomial
$\widetilde{F}_i(x_1, \dots, x_n, t) = x_i^2 - t \sum_{j=1}^n a_{ij} x_j$ in
$K[x_1, \dots, x_n, t]$, where `Fin.castSucc j` indexes $x_j$ and `Fin.last n` indexes $t$. -/
noncomputable def homogPoly {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.X (Fin.castSucc i) ^ 2 -
    MvPolynomial.X (Fin.last n) *
      ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X (Fin.castSucc j)

/-- Each homogenized polynomial $\widetilde{F}_i$ is homogeneous of total degree $2$. -/
theorem homogPoly_isHomogeneous {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (homogPoly A i).IsHomogeneous 2 := by
  have h1 :
      (MvPolynomial.X (Fin.castSucc i) ^ 2 : MvPolynomial (Fin (n + 1)) K).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X K (Fin.castSucc i)).pow 2
  have hsum : (∑ j : Fin n,
      MvPolynomial.C (A i j) * MvPolynomial.X (Fin.castSucc j) :
      MvPolynomial (Fin (n + 1)) K).IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ ↦ ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (A i j)).mul
      (MvPolynomial.isHomogeneous_X K (Fin.castSucc j))
  have h2 : (MvPolynomial.X (Fin.last n) *
      ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X (Fin.castSucc j) :
      MvPolynomial (Fin (n + 1)) K).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X K (Fin.last n)).mul hsum
  exact h1.sub h2

/-- Specializing $t = 0$ in $\widetilde{F}_i(x_1, \dots, x_n, t)$ yields $x_i^2$. -/
theorem homogPoly_eval_zero_t {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (x : Fin n → K) :
    MvPolynomial.eval (Fin.snoc x 0) (homogPoly A i) = x i ^ 2 := by
  simp [homogPoly]

/-- **No intersection points at infinity**: if $\widetilde{F}_i(x_1, \dots, x_n, 0) = 0$ for all
$i = 1, \dots, n$ over a reduced ring $K$, then $x = 0$. -/
theorem no_intersection_at_infinity {n : ℕ} {K : Type*} [CommRing K] [NoZeroDivisors K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (hinf : ∀ i : Fin n, MvPolynomial.eval (Fin.snoc x 0) (homogPoly A i) = 0) :
    x = 0 := by
  ext i
  have hi := hinf i
  rw [homogPoly_eval_zero_t, sq_eq_zero_iff] at hi
  exact hi

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (p : ι → Polynomial R) (d : ℕ) :
    (∑ m ∈ s, p m).coeff d = ∑ m ∈ s, (p m).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **No common non-constant homogeneous divisor**: for $n \ge 2$ over any integral domain $K$,
no homogeneous polynomial $g(x_1, \dots, x_n, t)$ of total degree $d \ge 1$ divides all
$\widetilde{F}_i$. -/
theorem no_common_nonconstant_homogeneous_divisor {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [CommRing K] [IsDomain K]
    (A : Matrix (Fin n) (Fin n) K) (g : MvPolynomial (Fin (n + 1)) K) {d : ℕ} (hd : 1 ≤ d)
    (hg : g.IsHomogeneous d) (hdiv : ∀ i : Fin n, g ∣ homogPoly A i) : False := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀]
  have hci_ne_last : Fin.castSucc i₀ ≠ Fin.last n := Fin.castSucc_ne_last i₀
  have hcj_ne_last : Fin.castSucc j₀ ≠ Fin.last n := Fin.castSucc_ne_last j₀
  have hci_ne_cj : Fin.castSucc i₀ ≠ Fin.castSucc j₀ := (Fin.castSucc_injective n).ne hij
  let fψ : Fin (n + 1) → Polynomial K := fun idx ↦
    if idx = Fin.castSucc i₀ then Polynomial.X else 0
  let ψ : MvPolynomial (Fin (n + 1)) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C fψ
  have hψ_F : ψ (homogPoly A i₀) = Polynomial.X ^ 2 := by
    simp [ψ, homogPoly, fψ, hci_ne_last.symm]
  have hψg_ne : ψ g ≠ 0 := by
    intro h0
    have hdvd : ψ g ∣ Polynomial.X ^ 2 := hψ_F ▸ map_dvd ψ (hdiv i₀)
    rw [h0, zero_dvd_iff] at hdvd
    exact pow_ne_zero 2 Polynomial.X_ne_zero hdvd
  let m₀ : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.castSucc i₀) d
  have hm₀_coeff : g.coeff m₀ ≠ 0 := by
    intro hcoeff0
    apply hψg_ne
    rw [g.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
    by_cases hother : ∃ idx : Fin (n + 1), idx ≠ Fin.castSucc i₀ ∧ m idx ≠ 0
    · obtain ⟨idx, hidx_ne, hmidx⟩ := hother
      have hprod0 : (∏ k ∈ m.support, fψ k ^ m k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmidx)
          (by simp [fψ, hidx_ne, zero_pow hmidx])
      rw [hprod0, mul_zero]
    · push Not at hother
      have hm_eq : m = m₀ := by
        have hdeg : m.sum (fun _ e ↦ e) = d := by
          simpa [Finsupp.weight_apply] using hg (MvPolynomial.mem_support_iff.mp hm)
        have hsum_single : m.sum (fun _ e ↦ e) = m (Fin.castSucc i₀) := by
          rw [Finsupp.sum]
          exact Finset.sum_eq_single (Fin.castSucc i₀)
            (fun k _ hk ↦ hother k hk)
            (fun hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot])
        ext k
        by_cases hk : k = Fin.castSucc i₀
        · subst hk; simp [m₀, ← hsum_single, hdeg]
        · simp [m₀, hk, hother k hk]
      subst hm_eq
      simp [hcoeff0]
  let fφ : Fin (n + 1) → Polynomial K := fun idx ↦
    if idx = Fin.castSucc i₀ then Polynomial.X
    else if idx = Fin.castSucc j₀ then 1
    else 0
  let φ : MvPolynomial (Fin (n + 1)) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C fφ
  have hφ_F : φ (homogPoly A j₀) = 1 := by
    simp [φ, homogPoly, fφ, hci_ne_cj.symm, hci_ne_last.symm, hcj_ne_last.symm]
  have hφg_unit : IsUnit (φ g) := isUnit_of_dvd_one (hφ_F ▸ map_dvd φ (hdiv j₀))
  have hφg_deg : (φ g).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hφg_unit
  have hφg_coeff_d : (φ g).coeff d = g.coeff m₀ := by
    conv_lhs => rw [g.as_sum, map_sum, coeff_finset_sum]
    rw [Finset.sum_eq_single
      (f := fun m ↦ (φ (MvPolynomial.monomial m (g.coeff m))).coeff d) m₀]
    · rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
      have hsupp_m₀ : m₀.support ⊆ {Fin.castSucc i₀} := Finsupp.support_single_subset
      have hprod : (∏ k ∈ m₀.support, fφ k ^ m₀ k) = Polynomial.X ^ d := by
        have h1 : (∏ k ∈ m₀.support, fφ k ^ m₀ k) =
            ∏ k ∈ ({Fin.castSucc i₀} : Finset (Fin (n + 1))), fφ k ^ m₀ k :=
          Finset.prod_subset hsupp_m₀ (fun k _ hk_not ↦ by
            simp [Finsupp.notMem_support_iff.mp hk_not])
        rw [h1, Finset.prod_singleton]
        simp [fφ, m₀]
      rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · intro m hm hm_ne
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
      by_cases hother : ∃ idx : Fin (n + 1),
          idx ≠ Fin.castSucc i₀ ∧ idx ≠ Fin.castSucc j₀ ∧ m idx ≠ 0
      · obtain ⟨idx, h1, h2, hmidx⟩ := hother
        have hprod0 : (∏ k ∈ m.support, fφ k ^ m k) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmidx)
            (by simp [fφ, h1, h2, zero_pow hmidx])
        rw [hprod0, mul_zero, Polynomial.coeff_zero]
      · push Not at hother
        have hdeg : m.sum (fun _ e ↦ e) = d := by
          simpa [Finsupp.weight_apply] using hg (MvPolynomial.mem_support_iff.mp hm)
        have hsupp_sub : m.support ⊆ {Fin.castSucc i₀, Fin.castSucc j₀} := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot
          push Not at hnot
          exact Finsupp.mem_support_iff.mp hk (hother k hnot.1 hnot.2)
        have hsum_two : m (Fin.castSucc i₀) + m (Fin.castSucc j₀) = d := by
          rw [← hdeg, Finsupp.sum]
          have h := Finset.sum_subset hsupp_sub (fun k _ hk_not ↦
            Finsupp.notMem_support_iff.mp hk_not)
          rw [h, Finset.sum_pair hci_ne_cj]
        have hprod : (∏ k ∈ m.support, fφ k ^ m k) = Polynomial.X ^ (m (Fin.castSucc i₀)) := by
          have h1 : (∏ k ∈ m.support, fφ k ^ m k) =
              ∏ k ∈ ({Fin.castSucc i₀, Fin.castSucc j₀} : Finset (Fin (n + 1))), fφ k ^ m k :=
            Finset.prod_subset hsupp_sub (fun k _ hk_not ↦ by
              simp [Finsupp.notMem_support_iff.mp hk_not])
          rw [h1, Finset.prod_pair hci_ne_cj]
          simp [fφ, hci_ne_cj.symm]
        rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hmi_ne : d ≠ m (Fin.castSucc i₀) := by
          intro heq
          apply hm_ne
          have hmj : m (Fin.castSucc j₀) = 0 := by omega
          ext k
          by_cases hk1 : k = Fin.castSucc i₀
          · subst hk1; simp [m₀, ← heq]
          · by_cases hk2 : k = Fin.castSucc j₀
            · subst hk2; simp [m₀, hk1, hmj]
            · simp [m₀, hk1, hother k hk1 hk2]
        simp [hmi_ne]
    · intro hm₀_not
      simp [MvPolynomial.notMem_support_iff.mp hm₀_not]
  have hd_le : d ≤ (φ g).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hφg_coeff_d ▸ hm₀_coeff)
  omega

/-- The Jacobian matrix $J(x_1, \dots, x_n) = (\partial F_i / \partial x_j)_{1 \le i, j \le n}$
of the affine system $F_i(x) = x_i^2 - \sum_{j=1}^n a_{ij} x_j$. -/
def jacobianMatrix {n : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (if i = j then 2 * x i else 0) - A i j

/-- At the origin $x = 0$, $J(0, \dots, 0) = -A$ and $\det J(0, \dots, 0) = (-1)^n \det A \neq 0$
whenever $A$ is invertible. -/
theorem jacobianMatrix_zero {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    jacobianMatrix A 0 = -A ∧ (jacobianMatrix A 0).det = (-1 : K) ^ n * A.det := by
  have hJ : jacobianMatrix A 0 = -A := by
    ext i j
    simp [jacobianMatrix]
  exact ⟨hJ, by rw [hJ, Matrix.det_neg, Fintype.card_fin]⟩

/-- At any solution $x$ of `\eqref{sist_1}` having a single nonzero coordinate $x_k \neq 0$,
we have $x_k = A_{kk} \neq 0$, $A_{ik} = 0$ for all $i \neq k$, and
$\det J(x) = (-1)^{n-1} \det A \neq 0$. -/
theorem jacobianMatrix_det_single_nonzero {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (hx : SatisfiesSist1 A x)
    (k : Fin n) (hxk : x k ≠ 0) (hothers : ∀ i : Fin n, i ≠ k → x i = 0) :
    x k = A k k ∧ (∀ i : Fin n, i ≠ k → A i k = 0) ∧
      (jacobianMatrix A x).det = (-1 : K) ^ (n - 1) * A.det := by
  classical
  have hsum : ∀ i : Fin n, ∑ j : Fin n, A i j * x j = A i k * x k := fun i ↦
    Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hothers j hjk, mul_zero])
      (fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim)
  have hxk_eq : x k = A k k := by
    have hkk := hx k
    rw [hsum k, sq] at hkk
    exact mul_right_cancel₀ hxk hkk
  have hAkk_ne : A k k ≠ 0 := hxk_eq ▸ hxk
  have hAik_zero : ∀ i : Fin n, i ≠ k → A i k = 0 := by
    intro i hik
    have hi : (0 : K) = A i k * A k k := by
      simpa [hothers i hik, hsum i, hxk_eq] using hx i
    exact (mul_eq_zero.mp hi.symm).resolve_right hAkk_ne
  have hJ : jacobianMatrix A x = (-A).updateCol k ((-1 : K) • fun i ↦ (-A) i k) := by
    ext i j
    by_cases hjk : j = k
    · rcases hjk with rfl
      simp only [jacobianMatrix, Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply,
        smul_eq_mul, Matrix.neg_apply, neg_mul, one_mul, neg_neg]
      by_cases hij : i = j
      · rcases hij with rfl
        rw [ite_eq_left rfl, hxk_eq]
        ring
      · rw [ite_eq_right hij, zero_sub, hAik_zero i hij, neg_zero]
    · simp only [jacobianMatrix, Matrix.of_apply, Matrix.updateCol_ne hjk, Matrix.neg_apply]
      by_cases hij : i = j
      · rcases hij with rfl
        rw [ite_eq_left rfl, hothers i hjk, mul_zero, zero_sub]
      · rw [ite_eq_right hij, zero_sub]
  have hself : (-A).updateCol k (fun i ↦ (-A) i k) = -A := by
    ext i j
    by_cases hjk : j = k
    · rcases hjk with rfl; simp
    · simp [hjk]
  have hdetJ : (jacobianMatrix A x).det = (-1 : K) ^ (n - 1) * A.det := by
    rw [hJ, Matrix.det_updateCol_smul, hself, Matrix.det_neg, Fintype.card_fin]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ k)
    have hpow : (-1 : K) * (-1 : K) ^ n = (-1 : K) ^ (n - 1) := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
      calc (-1 : K) * (-1 : K) ^ n
          = (-1 : K) * (-1 : K) ^ ((n - 1) + 1) := by rw [← hn_eq]
        _ = (-1 : K) ^ (n - 1) * ((-1 : K) * (-1 : K)) := by rw [pow_succ]; ring
        _ = (-1 : K) ^ (n - 1) := by norm_num
    calc (-1 : K) * ((-1 : K) ^ n * A.det)
        = ((-1 : K) * (-1 : K) ^ n) * A.det := by ring
      _ = (-1 : K) ^ (n - 1) * A.det := by rw [hpow]
  exact ⟨hxk_eq, hAik_zero, hdetJ⟩

end SystemAndHomogenization

/-! ### 2. Theorem 2.1 and Remark 2.2 -/

section Theorem21AndRemark22

/-- **Theorem 2.1 (`\label{th:sol_sist}`, first assertion)**: for every complex invertible
$n \times n$ matrix $A$ ($n \ge 1$), the system `\eqref{sist_1}` admits a non-trivial solution
$x \neq 0$. -/
theorem theorem_2_1_exists_nontrivial_sol {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ SatisfiesSist1 A x := by
  have hdet : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hA |>.ne_zero
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_sq_eq_mulVec hn A hdet
  exact ⟨x, hx0, hx⟩

/-- **Theorem 2.1 (`\label{th:sol_sist}`, second assertion)**: for every complex invertible
$n \times n$ matrix $A$ with $n \ge 2$, the system `\eqref{sist_1}` admits a solution in which at
least two coordinates are non-zero. -/
theorem theorem_2_1_exists_two_nonzero_coords {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) :
    ∃ x : Fin n → ℂ, SatisfiesSist1 A x ∧
      2 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card := by
  have hdet : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hA |>.ne_zero
  obtain ⟨x, hx, hcard⟩ := exists_card_support_ge_two_sq_eq_mulVec hn A hdet
  exact ⟨x, hx, hcard⟩

/-- **Remark 2.2**: the real $3 \times 3$ matrix
$A = \begin{pmatrix} 1 & -2 & -3 \\ 0 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}$. -/
def remark_2_2_real_counterexample_matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  realCounterexampleMatrix

/-- The matrix in Remark 2.2 is invertible over $\mathbb{R}$ ($\det A = -1 \neq 0$). -/
theorem remark_2_2_det_ne_zero :
    IsUnit remark_2_2_real_counterexample_matrix := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, remark_2_2_real_counterexample_matrix,
    det_realCounterexampleMatrix]
  norm_num

/-- Over $\mathbb{R}$, the only solutions of `\eqref{sist_1}` for the matrix in Remark 2.2 are
$(0, 0, 0)$ and $(1, 0, 0)$. -/
theorem remark_2_2_only_real_solutions (x : Fin 3 → ℝ) :
    SatisfiesSist1 remark_2_2_real_counterexample_matrix x ↔
      x = 0 ∨ x = ![1, 0, 0] := by
  refine ⟨realCounterexampleMatrix_solutions x, fun h ↦ ?_⟩
  rcases h with rfl | rfl <;> intro i <;> fin_cases i <;>
    simp [remark_2_2_real_counterexample_matrix, realCounterexampleMatrix_apply, Fin.sum_univ_three]

/-- Consequently, for the invertible real matrix in Remark 2.2, `\eqref{sist_1}` admits no real
solution with at least two non-zero coordinates. -/
theorem remark_2_2_no_two_nonzero_real :
    ¬ ∃ x : Fin 3 → ℝ, SatisfiesSist1 remark_2_2_real_counterexample_matrix x ∧
      2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ 0).card := by
  rintro ⟨x, hx, hcard⟩
  have hle := forall_card_support_le_one_realCounterexampleMatrix x hx
  omega

/-- Witness for the odd-$n$ sign in `jacobianMatrix_det_single_nonzero`: for $n = 3$, $A = I_3$,
and $x = (1, 0, 0)$, $A$ is invertible, `SatisfiesSist1 A x`, and $\det J(x) = +1 = +\det(A) \neq
-\det(A)$. -/
theorem jacobianMatrix_det_single_nonzero_sign_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ := 1
    let x : Fin 3 → ℂ := ![1, 0, 0]
    IsUnit A ∧ SatisfiesSist1 A x ∧ (jacobianMatrix A x).det = 1 ∧
      (jacobianMatrix A x).det ≠ -A.det := by
  intro A x
  have hunit : IsUnit A := isUnit_one
  have hsol : SatisfiesSist1 A x := by
    intro i
    fin_cases i <;> simp [A, x, Fin.sum_univ_three]
  have hdet := (jacobianMatrix_det_single_nonzero A x hsol 0 (by simp [x]) (fun i hi ↦ by
    fin_cases i
    · exact (hi rfl).elim
    · simp [x]
    · simp [x])).2.2
  have hdet1 : (jacobianMatrix A x).det = 1 := by
    rw [hdet]
    simp [A]
  refine ⟨hunit, hsol, hdet1, ?_⟩
  rw [hdet1]
  simp only [A, Matrix.det_one]
  norm_num

/-- Sharpness of $n \ge 2$ in the second assertion of Theorem 2.1: for
$n = 1$, $A = (1)$ is invertible over $\mathbb{C}$ while no vector in $\mathbb{C}^1$ has at
least two non-zero coordinates. -/
theorem theorem_2_1_dim_one_no_two_nonzero_coords :
    IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      ¬ ∃ x : Fin 1 → ℂ, SatisfiesSist1 (1 : Matrix (Fin 1) (Fin 1) ℂ) x ∧
        2 ≤ (Finset.univ.filter fun i : Fin 1 ↦ x i ≠ 0).card := by
  refine ⟨isUnit_one, ?_⟩
  rintro ⟨x, _, hcard⟩
  have hle := not_exists_card_support_ge_two_fin1_complex.2 x
  omega

/-- Non-degenerate $n = 2$ witness for Theorem 2.1: for $A = I_2$ and
$x = (1, 1)$, $A$ is invertible, `SatisfiesSist1 A x`, and $x$ has $2$ non-zero coordinates. -/
theorem theorem_2_1_nonvacuous_witness :
    IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      SatisfiesSist1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] ∧
      2 ≤ (Finset.univ.filter fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℂ) i ≠ 0).card := by
  refine ⟨isUnit_one, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [Matrix.one_apply]
  · have huniv :
        (Finset.univ.filter fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℂ) i ≠ 0) = Finset.univ := by
      ext i
      fin_cases i <;> simp
    rw [huniv, Finset.card_fin]

end Theorem21AndRemark22

end Papers.arxiv_2512_12418
