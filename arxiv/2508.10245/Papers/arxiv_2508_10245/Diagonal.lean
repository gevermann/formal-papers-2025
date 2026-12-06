module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Manuel Kauers, Doron
   Zeilberger, "The Challenge of Computing Geode Numbers", arXiv:2508.10245,
   https://arxiv.org/abs/2508.10245. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10245.ThreeDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Three-Dimensional Diagonal Geode Sequence (Theorem 3, Degree 35)

This module formalizes **Theorem 3** and the diagonal initial conditions of
Tewodros Amdeberhan, Manuel Kauers, and Doron Zeilberger,
*"The Challenge of Computing Geode Numbers"* (`arXiv:2508.10245`, `Cgeode.tex:174-189`):

1. **Diagonal sequence** `geode3Diag` ($G(n, n, n)$) with strict positivity and the initial
   conditions $G(0, 0, 0) = 1$, $G(1, 1, 1) = 319$, $G(2, 2, 2) = 669123$
   (`geode3Diag_zero`, `geode3Diag_one`, `geode3Diag_two`; `Cgeode.tex:187`).
2. **Univariate degree and leading-coefficient machinery** (`HasDegLead`, `lin1`, `lin1Shift`,
   `hornerPoly`) on `Polynomial ℚ`.
3. **First-order inhomogeneous diagonal recurrence** (`geode3Diag_inhom_step`):
   composing the three coordinate steps $(n, n, n) \to (n-1, n, n) \to (n-1, n-1, n) \to
   (n-1, n-1, n-1)$ yields
   $$D_{\mathrm{diag}}(n)\, G(n, n, n) =
     N_{\mathrm{diag}}(n)\, G(n - 1, n - 1, n - 1) +
     W_{\mathrm{diag}}(n)\, J(n)$$
   for all $n \ge 1$, where $\deg D_{\mathrm{diag}} = \deg N_{\mathrm{diag}} = 12$,
   $\deg W_{\mathrm{diag}} = 16$, $W_{\mathrm{diag}}(n) > 0$ for all $n \ge 1$, and
   $J(n) := \frac{9n (9n - 3)(9n - 5)!}{(6n + 2)!\, (n!)^3}$ satisfies a degree-$7/7$
   hypergeometric shift identity (`geode3DiagInhom_shift`).
4. **Theorem 3 (`theorem3_recurrence`, `theorem3`, `Cgeode.tex:176-188`)**:
   Eliminating $J(n)$ and $J(n - 1)$ gives explicit univariate polynomials
   `thm3Num1`, `thm3Num2`, `thm3Den : Polynomial ℚ` of exact degree `35`
   (`natDegree_thm3Den`, `natDegree_thm3Num1`, `natDegree_thm3Num2`) with strictly positive
   denominator on $n \ge 2$ (`eval_thm3Den_pos`) such that for all $n \ge 2$,
   $$G(n, n, n) =
     \frac{\text{thm3Num1}(n)}{\text{thm3Den}(n)}\, G(n - 1, n - 1, n - 1) +
     \frac{\text{thm3Num2}(n)}{\text{thm3Den}(n)}\, G(n - 2, n - 2, n - 2).$$
5. **Uniqueness from initial conditions** (`geode3Diag_unique_of_recurrence`,
   `Cgeode.tex:187-188`): any sequence $\{a_n\}$ with $a_1 = 319$, $a_2 = 669123$ satisfying
   this recurrence for $n \ge 3$ agrees with $G(n, n, n)$ for every $n \ge 1$.
-/

public section

namespace Papers.arxiv_2508_10245

open Polynomial

/-- The three-dimensional diagonal Geode sequence $G(n, n, n)$ (`Cgeode.tex:174-188`). -/
noncomputable def geode3Diag (n : ℕ) : ℚ :=
  geode3 n n n

theorem geode3Diag_def (n : ℕ) : geode3Diag n = geode3 n n n := by rfl

/-- Every diagonal Geode number $G(n, n, n)$ is strictly positive. -/
theorem geode3Diag_pos (n : ℕ) : 0 < geode3Diag n :=
  geode3_pos n n n

/-- Base value $G(0, 0, 0) = 1$. -/
@[simp]
theorem geode3Diag_zero : geode3Diag 0 = 1 :=
  geode3_zero_zero_zero

/-- First initial condition $G(1, 1, 1) = 319$ (`Cgeode.tex:187`). -/
theorem geode3Diag_one : geode3Diag 1 = 319 :=
  geode3_one_one_one

/-- Second initial condition $G(2, 2, 2) = 669123$ (`Cgeode.tex:187`). -/
theorem geode3Diag_two : geode3Diag 2 = 669123 :=
  geode3_two_two_two

/-!
## Univariate Degree and Leading-Coefficient Machinery
-/

private theorem coeff_mul_of_natDegree_le_uni (p q : Polynomial ℚ) (d₁ d₂ : ℕ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  rw [Polynomial.coeff_mul]
  have hmem : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) := by
    rw [Finset.mem_antidiagonal]
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero :
      ∑ x ∈ (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
        p.coeff x.1 * q.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ (d₁, d₂) := Finset.ne_of_mem_erase hx
    have hant : x.1 + x.2 = d₁ + d₂ :=
      Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
    by_cases h1 : d₁ < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : d₂ < x.2 := by
        have hnot : ¬(x.1 = d₁ ∧ x.2 = d₂) := by
          intro h; apply hne; ext <;> [exact h.1; exact h.2]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  rw [hzero, add_zero]

/-- Predicate asserting that `p : Polynomial ℚ` has `natDegree ≤ d` and degree-`d` coefficient
equal to `c`. -/
def HasDegLead (p : Polynomial ℚ) (d : ℕ) (c : ℚ) : Prop :=
  p.natDegree ≤ d ∧ p.coeff d = c

theorem HasDegLead.natDegree_eq {p : Polynomial ℚ} {d : ℕ} {c : ℚ}
    (h : HasDegLead p d c) (hc : c ≠ 0) : p.natDegree = d := by
  refine le_antisymm h.1 ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [h.2]
  exact hc

theorem HasDegLead.mul {p q : Polynomial ℚ} {d₁ d₂ : ℕ} {c₁ c₂ : ℚ}
    (hp : HasDegLead p d₁ c₁) (hq : HasDegLead q d₂ c₂) :
    HasDegLead (p * q) (d₁ + d₂) (c₁ * c₂) :=
  ⟨le_trans Polynomial.natDegree_mul_le (add_le_add hp.1 hq.1), by
    rw [coeff_mul_of_natDegree_le_uni _ _ d₁ d₂ hp.1 hq.1, hp.2, hq.2]⟩

theorem HasDegLead.add {p q : Polynomial ℚ} {d : ℕ} {c₁ c₂ : ℚ}
    (hp : HasDegLead p d c₁) (hq : HasDegLead q d c₂) :
    HasDegLead (p + q) d (c₁ + c₂) :=
  ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le hp.1 hq.1), by
    rw [Polynomial.coeff_add, hp.2, hq.2]⟩

theorem HasDegLead.neg {p : Polynomial ℚ} {d : ℕ} {c : ℚ}
    (hp : HasDegLead p d c) :
    HasDegLead (-p) d (-c) :=
  ⟨by rw [Polynomial.natDegree_neg]; exact hp.1, by rw [Polynomial.coeff_neg, hp.2]⟩

theorem hasDegLead_C (c : ℚ) : HasDegLead (Polynomial.C c) 0 c :=
  ⟨by rw [Polynomial.natDegree_C], by rw [Polynomial.coeff_C_zero]⟩

theorem HasDegLead.C_add_mul_linear {p t : Polynomial ℚ} {d : ℕ} {c₀ c : ℚ}
    (hp : HasDegLead p d c) (ht : HasDegLead t 1 1) :
    HasDegLead (Polynomial.C c₀ + t * p) (d + 1) c := by
  have htp : HasDegLead (t * p) (d + 1) c := by
    have h := ht.mul hp
    convert h using 1
    · omega
    · ring
  have hC : HasDegLead (Polynomial.C c₀) (d + 1) 0 :=
    ⟨by rw [Polynomial.natDegree_C]; omega,
      Polynomial.coeff_C_of_ne_zero (by omega)⟩
  have hsum := hC.add htp
  simpa using hsum

/-- Affine univariate linear form $a X + b$ in `Polynomial ℚ`. -/
noncomputable def lin1 (a b : ℚ) : Polynomial ℚ :=
  Polynomial.C a * Polynomial.X + Polynomial.C b

theorem lin1_def (a b : ℚ) :
    lin1 a b = Polynomial.C a * Polynomial.X + Polynomial.C b := by rfl

/-- Shifted affine univariate linear form $a (X + \delta) + b$ in `Polynomial ℚ`. -/
noncomputable def lin1Shift (a b δ : ℚ) : Polynomial ℚ :=
  lin1 a (b + a * δ)

theorem lin1Shift_def (a b δ : ℚ) :
    lin1Shift a b δ = lin1 a (b + a * δ) := by rfl

@[simp]
theorem eval_lin1 (a b x : ℚ) :
    Polynomial.eval x (lin1 a b) = a * x + b := by
  rw [lin1_def]
  simp

@[simp]
theorem eval_lin1Shift (a b δ x : ℚ) :
    Polynomial.eval x (lin1Shift a b δ) = a * (x + δ) + b := by
  rw [lin1Shift_def, eval_lin1]
  ring

theorem hasDegLead_lin1 (a b : ℚ) : HasDegLead (lin1 a b) 1 a := by
  rw [lin1_def]
  refine ⟨?_, ?_⟩
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    · rw [Polynomial.natDegree_C]; omega
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, Polynomial.coeff_C_of_ne_zero (by decide), add_zero]

theorem hasDegLead_lin1Shift (a b δ : ℚ) : HasDegLead (lin1Shift a b δ) 1 a :=
  hasDegLead_lin1 a (b + a * δ)

/-- Horner polynomial $\sum_{i=0}^d c_i t^i$ constructed from a coefficient list
`[c₀, c₁, ..., c_d]`. -/
noncomputable def hornerPoly : List ℚ → Polynomial ℚ → Polynomial ℚ
  | [], _ => 0
  | [c], _ => Polynomial.C c
  | c :: cs, t => Polynomial.C c + t * hornerPoly cs t

private theorem eval_hornerPoly (cs : List ℚ) (t : Polynomial ℚ) (x : ℚ) :
    Polynomial.eval x (hornerPoly cs t) =
      cs.foldr (fun c acc => c + Polynomial.eval x t * acc) 0 := by
  induction cs with
  | nil => simp [hornerPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [hornerPoly]
    | cons c' cs' =>
      simp only [hornerPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, ih,
        List.foldr_cons]

private theorem hasDegLead_hornerPoly (cs : List ℚ) (c : ℚ) (t : Polynomial ℚ)
    (ht : HasDegLead t 1 1) :
    HasDegLead (hornerPoly (cs ++ [c]) t) cs.length c := by
  induction cs with
  | nil =>
    simpa [hornerPoly] using hasDegLead_C c
  | cons a rest ih =>
    cases rest with
    | nil =>
      change HasDegLead (Polynomial.C a + t * Polynomial.C c) 1 c
      exact (hasDegLead_C c).C_add_mul_linear ht
    | cons b bs =>
      change HasDegLead (Polynomial.C a + t * hornerPoly ((b :: bs) ++ [c]) t)
        ((b :: bs).length + 1) c
      exact ih.C_add_mul_linear ht

/-!
## Diagonal 1-Step Inhomogeneous Recurrence (Degrees 12, 12, 16)
-/

/-- Scalar evaluation of the degree-12 diagonal denominator polynomial $D_{\mathrm{diag}}(x)$. -/
def diagDVal (x : ℚ) : ℚ :=
  189 * (9 * x + 4) * (7 * x + 3) * (7 * x + 2) * (9 * x + 2) * (9 * x + 1) * (7 * x + 1) *
    (9 * x - 1) * (7 * x - 3) * (9 * x - 2) * (7 * x - 1) * (7 * x - 2) * (9 * x - 4)

theorem diagDVal_def (x : ℚ) :
    diagDVal x =
      189 * (9 * x + 4) * (7 * x + 3) * (7 * x + 2) * (9 * x + 2) * (9 * x + 1) * (7 * x + 1) *
        (9 * x - 1) * (7 * x - 3) * (9 * x - 2) * (7 * x - 1) * (7 * x - 2) * (9 * x - 4) := by
  rfl

/-- Strict positivity of $D_{\mathrm{diag}}(x)$ for all $x \ge 1$. -/
theorem diagDVal_pos {x : ℚ} (hx : 1 ≤ x) : 0 < diagDVal x := by
  rw [diagDVal_def]
  have h1 : (0 : ℚ) < 9 * x + 4 := by linarith
  have h2 : (0 : ℚ) < 7 * x + 3 := by linarith
  have h3 : (0 : ℚ) < 7 * x + 2 := by linarith
  have h4 : (0 : ℚ) < 9 * x + 2 := by linarith
  have h5 : (0 : ℚ) < 9 * x + 1 := by linarith
  have h6 : (0 : ℚ) < 7 * x + 1 := by linarith
  have h7 : (0 : ℚ) < 9 * x - 1 := by linarith
  have h8 : (0 : ℚ) < 7 * x - 3 := by linarith
  have h9 : (0 : ℚ) < 9 * x - 2 := by linarith
  have h10 : (0 : ℚ) < 7 * x - 1 := by linarith
  have h11 : (0 : ℚ) < 7 * x - 2 := by linarith
  have h12 : (0 : ℚ) < 9 * x - 4 := by linarith
  positivity

/-- Scalar evaluation of the degree-12 diagonal numerator polynomial $N_{\mathrm{diag}}(x)$. -/
def diagNVal (x : ℚ) : ℚ :=
  -192 * (8 * x + 3) * (8 * x + 2) * (6 * x + 1) * (8 * x - 1) * (3 * x - 1) * (8 * x + 1) *
    (6 * x - 1) * (8 * x - 4) * (3 * x - 2) * (8 * x - 2) * (8 * x - 3) * (6 * x - 3)

theorem diagNVal_def (x : ℚ) :
    diagNVal x =
      -192 * (8 * x + 3) * (8 * x + 2) * (6 * x + 1) * (8 * x - 1) * (3 * x - 1) * (8 * x + 1) *
        (6 * x - 1) * (8 * x - 4) * (3 * x - 2) * (8 * x - 2) * (8 * x - 3) * (6 * x - 3) := by
  rfl

/-- Coefficient list $[c_0, c_1, \dots, c_{16}]$ of the degree-16 inhomogeneous weight polynomial
$W_{\mathrm{diag}}(x)$. -/
def diagWCoeffs : List ℚ :=
  [-6967296, 30237696, 1847738112, -8163145792, -187324485728, 850945416592,
   9158274876448, -43710493103060, -225435832155482, 1184068027925765,
   2607550423562559, -16933283295507591, -8569132706262609, 117786477838138047,
   -59615520795972819, -301839421005801657, 330529343477746815]

/-- Scalar evaluation of the degree-16 diagonal weight polynomial $W_{\mathrm{diag}}(x)$. -/
def diagWVal (x : ℚ) : ℚ :=
  diagWCoeffs.foldr (fun c acc => c + x * acc) 0

theorem diagWVal_eq (x : ℚ) :
    diagWVal x =
      -6967296 + 30237696 * x + 1847738112 * x ^ 2 - 8163145792 * x ^ 3 -
        187324485728 * x ^ 4 + 850945416592 * x ^ 5 + 9158274876448 * x ^ 6 -
        43710493103060 * x ^ 7 - 225435832155482 * x ^ 8 + 1184068027925765 * x ^ 9 +
        2607550423562559 * x ^ 10 - 16933283295507591 * x ^ 11 - 8569132706262609 * x ^ 12 +
        117786477838138047 * x ^ 13 - 59615520795972819 * x ^ 14 -
        301839421005801657 * x ^ 15 + 330529343477746815 * x ^ 16 := by
  unfold diagWVal diagWCoeffs
  simp only [List.foldr_cons, List.foldr_nil]
  ring

/-- Strict positivity of $W_{\mathrm{diag}}(x)$ for all $x \ge 1$: writing $m = x - 1 \ge 0$,
every Taylor coefficient of $W_{\mathrm{diag}}(m + 1)$ is strictly positive. -/
theorem diagWVal_pos {x : ℚ} (hx : 1 ≤ x) : 0 < diagWVal x := by
  set m : ℚ := x - 1
  have hm : 0 ≤ m := by linarith
  have hshift :
      diagWVal x =
        64890751242240000 + 1203070483276032000 * m + 10388702382194259200 * m ^ 2 +
          55465582351539874720 * m ^ 3 + 204944695843445393688 * m ^ 4 +
          555752194140532516716 * m ^ 5 + 1144168250237403259854 * m ^ 6 +
          1824419092523361070995 * m ^ 7 + 2277233822925765884875 * m ^ 8 +
          2232627166067750250152 * m ^ 9 + 1713717776309872455036 * m ^ 10 +
          1019108895463748828766 * m ^ 11 + 460324111258615454838 * m ^ 12 +
          152686462328623560996 * m ^ 13 + 35076314381446620126 * m ^ 14 +
          4986630074638147383 * m ^ 15 + 330529343477746815 * m ^ 16 := by
    rw [diagWVal_eq]
    dsimp [m]
    ring
  rw [hshift]
  positivity

/-- Scalar evaluation of the degree-7 numerator polynomial $P_{\mathrm{diag}}(x)$ of the
diagonal inhomogeneous shift ratio $J(n) / J(n - 1)$. -/
def diagPVal (x : ℚ) : ℚ :=
  9 * (9 * x - 5) * (3 * x - 2) * (9 * x - 7) * (9 * x - 8) *
    (9 * x - 10) * (9 * x - 11) * (9 * x - 13)

theorem diagPVal_def (x : ℚ) :
    diagPVal x =
      9 * (9 * x - 5) * (3 * x - 2) * (9 * x - 7) * (9 * x - 8) *
        (9 * x - 10) * (9 * x - 11) * (9 * x - 13) := by rfl

/-- Scalar evaluation of the degree-7 denominator polynomial $Q_{\mathrm{diag}}(x)$ of the
diagonal inhomogeneous shift ratio $J(n) / J(n - 1)$. -/
def diagQVal (x : ℚ) : ℚ :=
  4 * (6 * x + 2) * (6 * x + 1) * (6 * x - 1) * (2 * x - 1) * x ^ 3

theorem diagQVal_def (x : ℚ) :
    diagQVal x =
      4 * (6 * x + 2) * (6 * x + 1) * (6 * x - 1) * (2 * x - 1) * x ^ 3 := by rfl

/-- Strict positivity of $Q_{\mathrm{diag}}(x)$ for all $x \ge 1$. -/
theorem diagQVal_pos {x : ℚ} (hx : 1 ≤ x) : 0 < diagQVal x := by
  rw [diagQVal_def]
  have h1 : (0 : ℚ) < 6 * x + 2 := by linarith
  have h2 : (0 : ℚ) < 6 * x + 1 := by linarith
  have h3 : (0 : ℚ) < 6 * x - 1 := by linarith
  have h4 : (0 : ℚ) < 2 * x - 1 := by linarith
  have h5 : (0 : ℚ) < x := by linarith
  positivity

/-- The diagonal inhomogeneous hypergeometric sequence
$$J(n) := \frac{9n\, (9n - 3)\, (9n - 5)!}{(6n + 2)!\, (n!)^3}$$
for $n \ge 1$. -/
def geode3DiagInhom (n : ℕ) : ℚ :=
  (((9 * n : ℕ) : ℚ) * ((9 * n - 3 : ℕ) : ℚ) * (((9 * n - 5).factorial : ℕ) : ℚ)) /
    ((((6 * n + 2).factorial : ℕ) : ℚ) * ((n.factorial : ℕ) : ℚ) ^ 3)

theorem geode3DiagInhom_def (n : ℕ) :
    geode3DiagInhom n =
      (((9 * n : ℕ) : ℚ) * ((9 * n - 3 : ℕ) : ℚ) * (((9 * n - 5).factorial : ℕ) : ℚ)) /
        ((((6 * n + 2).factorial : ℕ) : ℚ) * ((n.factorial : ℕ) : ℚ) ^ 3) := by rfl

private theorem geode3Inhom1_diag (n : ℕ) (hn : 1 ≤ n) :
    geode3Inhom1 n n n =
      ((9 * (n : ℚ) + 2) * (9 * (n : ℚ) + 1) * (9 * (n : ℚ) - 1) *
        (9 * (n : ℚ) - 2) * (9 * (n : ℚ) - 4)) * geode3DiagInhom n := by
  rw [geode3Inhom1_def, geode3DiagInhom_def]
  set k : ℕ := 9 * n - 5
  have h9n : 2 * n + 3 * n + 4 * n + 2 = k + 7 := by omega
  have h6n : n + 2 * n + 3 * n + 2 = 6 * n + 2 := by omega
  have hkQ : (k : ℚ) = 9 * (n : ℚ) - 5 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 5 ≤ 9 * n)]; push_cast; ring
  have h9n3 : ((9 * n - 3 : ℕ) : ℚ) = 9 * (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 9 * n)]; push_cast; ring
  rw [h9n, h6n,
    Nat.factorial_succ (k + 6), Nat.factorial_succ (k + 5), Nat.factorial_succ (k + 4),
    Nat.factorial_succ (k + 3), Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1),
    Nat.factorial_succ k]
  have hden :
      ((((6 * n + 2).factorial : ℕ) : ℚ) * ((n.factorial : ℕ) : ℚ) ^ 3) ≠ 0 := by positivity
  push_cast
  rw [hkQ, h9n3]
  field_simp
  ring

private theorem geode3Inhom2_diag (n : ℕ) (hn : 1 ≤ n) :
    9 * geode3Inhom2 (n - 1) n n =
      ((n : ℚ) * (6 * (n : ℚ) + 2) * (9 * (n : ℚ) - 1) *
        (9 * (n : ℚ) - 2) * (9 * (n : ℚ) - 4)) * geode3DiagInhom n := by
  rw [geode3Inhom2_def, geode3Inhom1_def, geode3DiagInhom_def]
  set k : ℕ := 9 * n - 5
  have h9n : 2 * (n - 1) + 3 * n + 4 * n + 2 = k + 5 := by omega
  have h6n1 : n - 1 + 2 * n + 3 * n + 2 = 6 * n + 1 := by omega
  have h6n2 : 6 * n + 2 = (6 * n + 1) + 1 := by omega
  have hn1 : n = (n - 1) + 1 := by omega
  have hkQ : (k : ℚ) = 9 * (n : ℚ) - 5 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 5 ≤ 9 * n)]; push_cast; ring
  have h9n3 : ((9 * n - 3 : ℕ) : ℚ) = 9 * (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 9 * n)]; push_cast; ring
  rw [h9n, h6n1, h6n2,
    Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 3), Nat.factorial_succ (k + 2),
    Nat.factorial_succ (k + 1), Nat.factorial_succ k,
    Nat.factorial_succ (6 * n + 1)]
  have h1 : (((6 * n + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (((n - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h3 : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h4 : (6 * (n : ℚ) + 1 + 1) ≠ 0 := by positivity
  have h5 : (n : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hnm1 : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hnf : ((n.factorial : ℕ) : ℚ) = (n : ℚ) * (((n - 1).factorial : ℕ) : ℚ) := by
    conv_lhs => rw [hn1, Nat.factorial_succ (n - 1)]
    push_cast; rw [hnm1]; ring
  push_cast
  rw [hnf]
  have h5k : ((k : ℚ) + 5) ≠ 0 := by positivity
  field_simp
  rw [hkQ, h9n3]
  ring

private theorem geode3Inhom3_diag (n : ℕ) (hn : 1 ≤ n) :
    27 * (3 * (n : ℚ) - 1) * geode3Inhom3 (n - 1) (n - 1) n =
      ((6 * (n : ℚ) + 2) * (6 * (n : ℚ) + 1) * (6 * (n : ℚ)) * (n : ℚ)) *
        geode3DiagInhom n := by
  rw [geode3Inhom3_def, geode3Inhom1_def, geode3DiagInhom_def]
  set k : ℕ := 9 * n - 5
  set m : ℕ := 6 * n - 1
  have h9n2 : 2 * (n - 1) + 3 * (n - 1) + 4 * n + 2 = k + 2 := by omega
  have h9n1 : 2 * (n - 1) + 3 * (n - 1) + 4 * n + 1 = k + 1 := by omega
  have h6n_1 : n - 1 + 2 * (n - 1) + 3 * n + 2 = m := by omega
  have h6n2 : 6 * n + 2 = m + 3 := by omega
  have hn1 : n = (n - 1) + 1 := by omega
  have hkQ : (k : ℚ) = 9 * (n : ℚ) - 5 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 5 ≤ 9 * n)]; push_cast; ring
  have h9n3 : ((9 * n - 3 : ℕ) : ℚ) = 9 * (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 9 * n)]; push_cast; ring
  have hmQ : (m : ℚ) = 6 * (n : ℚ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ 6 * n)]; push_cast; ring
  have hnm1 : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [h9n2, h9n1, h6n_1, h6n2,
    Nat.factorial_succ (k + 1), Nat.factorial_succ k,
    Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  have hnf : ((n.factorial : ℕ) : ℚ) = (n : ℚ) * (((n - 1).factorial : ℕ) : ℚ) := by
    conv_lhs => rw [hn1, Nat.factorial_succ (n - 1)]
    push_cast; rw [hnm1]; ring
  have h1 : ((m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (((n - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hn1Q : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn_ne : (n : ℚ) ≠ 0 := by linarith
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hm3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  push_cast
  rw [hnf]
  field_simp
  rw [hkQ, h9n3, hmQ]
  ring

/-- Hypergeometric shift ratio for `geode3DiagInhom` under $n \to n - 1$:
$$Q_{\mathrm{diag}}(n)\, J(n) = P_{\mathrm{diag}}(n)\, J(n - 1)$$
for all $n \ge 2$. -/
theorem geode3DiagInhom_shift (n : ℕ) (hn : 2 ≤ n) :
    diagQVal n * geode3DiagInhom n = diagPVal n * geode3DiagInhom (n - 1) := by
  rw [diagQVal_def, diagPVal_def, geode3DiagInhom_def, geode3DiagInhom_def]
  set k : ℕ := 9 * (n - 1) - 5
  set m : ℕ := 6 * (n - 1) + 2
  have hk9 : 9 * n - 5 = k + 9 := by omega
  have hm6 : 6 * n + 2 = m + 6 := by omega
  have hn1 : n = (n - 1) + 1 := by omega
  have hkQ : (k : ℚ) = 9 * (n : ℚ) - 14 := by
    dsimp [k]
    have : 9 * (n - 1) - 5 = 9 * n - 14 := by omega
    rw [this, Nat.cast_sub (by omega : 14 ≤ 9 * n)]; push_cast; ring
  have hmQ : (m : ℚ) = 6 * (n : ℚ) - 4 := by
    dsimp [m]
    have : 6 * (n - 1) + 2 = 6 * n - 4 := by omega
    rw [this, Nat.cast_sub (by omega : 4 ≤ 6 * n)]; push_cast; ring
  have h9n3 : ((9 * n - 3 : ℕ) : ℚ) = 9 * (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 9 * n)]; push_cast; ring
  have h9m3 : ((9 * (n - 1) - 3 : ℕ) : ℚ) = 9 * (n : ℚ) - 12 := by
    have : 9 * (n - 1) - 3 = 9 * n - 12 := by omega
    rw [this, Nat.cast_sub (by omega : 12 ≤ 9 * n)]; push_cast; ring
  have hnm1 : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [hk9, hm6,
    Nat.factorial_succ (k + 8), Nat.factorial_succ (k + 7), Nat.factorial_succ (k + 6),
    Nat.factorial_succ (k + 5), Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 3),
    Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1), Nat.factorial_succ k,
    Nat.factorial_succ (m + 5), Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3),
    Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  have hnf : ((n.factorial : ℕ) : ℚ) = (n : ℚ) * (((n - 1).factorial : ℕ) : ℚ) := by
    conv_lhs => rw [hn1, Nat.factorial_succ (n - 1)]
    push_cast; rw [hnm1]; ring
  have h1 : ((m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (((n - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h9 : (n : ℚ) ≠ 0 := by linarith
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hm3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  have hm4 : ((m : ℚ) + 4) ≠ 0 := by positivity
  have hm5 : ((m : ℚ) + 5) ≠ 0 := by positivity
  have hm6ne : ((m : ℚ) + 6) ≠ 0 := by positivity
  push_cast
  rw [hnf]
  field_simp
  rw [hkQ, hmQ, h9n3, h9m3, hnm1]
  ring

private theorem diagWVal_identity (x : ℚ) :
    27 * (63 * x ^ 2 * (9 * x + 1) * (7 * x + 1) * (9 * x - 1) * (7 * x - 3) * (9 * x - 2) *
          (7 * x - 1) * (7 * x - 2) * (9 * x - 4) * (3 * x - 1)) *
        stepUVal x x x *
        ((9 * x + 2) * (9 * x + 1) * (9 * x - 1) * (9 * x - 2) * (9 * x - 4)) +
      3 * (-6 * (3 * x + 1) * (8 * x + 3) * (8 * x + 2) * (6 * x + 1) * (7 * x - 3) *
            (9 * x - 2) * (7 * x - 1) * (7 * x - 2) * (9 * x - 4) * (3 * x - 1)) *
        stepW2Val (x - 1) x x *
        (x * (6 * x + 2) * (9 * x - 1) * (9 * x - 2) * (9 * x - 4)) +
      (-96 * x ^ 2 * (3 * x + 1) * (8 * x + 3) * (8 * x + 2) * (6 * x + 1) * (8 * x - 1) *
            (8 * x + 1) * (6 * x - 1)) *
        stepW3Val (x - 1) (x - 1) x *
        ((6 * x + 2) * (6 * x + 1) * (6 * x) * x) =
      27 * (3 * x + 1) * x ^ 2 * (3 * x - 1) * diagWVal x := by
  simp only [diagWVal_eq, stepW3Val_def, stepW2Val_def, stepUVal_def, stepNVal_def]
  ring

/-- **First-order inhomogeneous diagonal recurrence**:
For all $n \ge 1$,
$$D_{\mathrm{diag}}(n)\, G(n, n, n) =
  N_{\mathrm{diag}}(n)\, G(n - 1, n - 1, n - 1) +
  W_{\mathrm{diag}}(n)\, J(n).$$ -/
theorem geode3Diag_inhom_step (n : ℕ) (hn : 1 ≤ n) :
    diagDVal n * geode3Diag n =
      diagNVal n * geode3Diag (n - 1) + diagWVal n * geode3DiagInhom n := by
  rw [geode3Diag_def, geode3Diag_def]
  have h1 := geode3_inhom_step_m1 n n n hn
  have h2 := geode3_inhom_step_m2 (n - 1) n n hn
  have h3 := geode3_inhom_step_m3 (n - 1) (n - 1) n hn
  have hI1 := geode3Inhom1_diag n hn
  have hI2 := geode3Inhom2_diag n hn
  have hI3 := geode3Inhom3_diag n hn
  have hW := diagWVal_identity (n : ℚ)
  have hnm1 : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hsum2a : ((n - 1 + n + n + 1 : ℕ) : ℚ) = 3 * (n : ℚ) := by
    rw [show n - 1 + n + n + 1 = 3 * n by omega]; push_cast; ring
  have hsum2b : ((n - 1 + n + n : ℕ) : ℚ) = 3 * (n : ℚ) - 1 := by
    rw [show n - 1 + n + n = 3 * n - 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have hB2 : ((2 * (n - 1) + 3 * n + 3 * n + 1 : ℕ) : ℚ) = 8 * (n : ℚ) - 1 := by
    rw [show 2 * (n - 1) + 3 * n + 3 * n + 1 = 8 * n - 1 by omega,
      Nat.cast_sub (by omega)]; push_cast; ring
  have hA3 : ((2 * (n - 1) + 2 * (n - 1) + 3 * n + 1 : ℕ) : ℚ) = 7 * (n : ℚ) - 3 := by
    rw [show 2 * (n - 1) + 2 * (n - 1) + 3 * n + 1 = 7 * n - 3 by omega,
      Nat.cast_sub (by omega)]; push_cast; ring
  have hsum3a : ((n - 1 + (n - 1) + n + 1 : ℕ) : ℚ) = 3 * (n : ℚ) - 1 := by
    rw [show n - 1 + (n - 1) + n + 1 = 3 * n - 1 by omega,
      Nat.cast_sub (by omega)]; push_cast; ring
  have hsum3b : ((n - 1 + (n - 1) + n : ℕ) : ℚ) = 3 * (n : ℚ) - 2 := by
    rw [show n - 1 + (n - 1) + n = 3 * n - 2 by omega,
      Nat.cast_sub (by omega)]; push_cast; ring
  have hB3 : ((2 * (n - 1) + 3 * (n - 1) + 3 * n + 1 : ℕ) : ℚ) = 8 * (n : ℚ) - 4 := by
    rw [show 2 * (n - 1) + 3 * (n - 1) + 3 * n + 1 = 8 * n - 4 by omega,
      Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsum2a, hsum2b, hB2, hnm1] at h2
  rw [hA3, hsum3a, hsum3b, hB3, hnm1] at h3
  set x : ℚ := (n : ℚ)
  have hx1 : (1 : ℚ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have hM : 27 * (3 * x + 1) * x ^ 2 * (3 * x - 1) ≠ 0 := by
    have ha : (0 : ℚ) < 3 * x + 1 := by linarith
    have hb : (0 : ℚ) < x := by linarith
    have hc : (0 : ℚ) < 3 * x - 1 := by linarith
    positivity
  apply mul_left_cancel₀ hM
  set C1 : ℚ :=
    63 * x ^ 2 * (9 * x + 1) * (7 * x + 1) * (9 * x - 1) * (7 * x - 3) * (9 * x - 2) *
      (7 * x - 1) * (7 * x - 2) * (9 * x - 4) * (3 * x - 1)
  set C2 : ℚ :=
    -6 * (3 * x + 1) * (8 * x + 3) * (8 * x + 2) * (6 * x + 1) * (7 * x - 3) * (9 * x - 2) *
      (7 * x - 1) * (7 * x - 2) * (9 * x - 4) * (3 * x - 1)
  set C3d : ℚ :=
    -96 * x ^ 2 * (3 * x + 1) * (8 * x + 3) * (8 * x + 2) * (6 * x + 1) * (8 * x - 1) *
      (8 * x + 1) * (6 * x - 1)
  have hD1 :
      27 * C1 * (((n + n + n + 1 : ℕ) : ℚ) * stepDVal x x x) =
        27 * (3 * x + 1) * x ^ 2 * (3 * x - 1) * diagDVal x := by
    rw [stepDVal_def, diagDVal_def]; dsimp [C1, x]; push_cast; ring
  have hN1D2 :
      27 * C1 * (((n + n + n + 1 : ℕ) : ℚ) * ((n + n + n : ℕ) : ℚ) * stepNVal x x x) =
        27 * C2 * (x * (3 * x) * stepDVal (x - 1) x x) := by
    rw [stepNVal_def, stepDVal_def]; dsimp [C1, C2, x]; push_cast; ring
  have hN2D3 :
      27 * C2 * (-((8 * x - 1) * (3 * x) * (3 * x - 1) * stepNVal (x - 1) x x)) =
        27 * (C3d * (3 * x - 1)) * ((7 * x - 3) * (3 * x - 1) * stepDVal (x - 1) (x - 1) x) := by
    rw [stepNVal_def, stepDVal_def]; dsimp [C2, C3d, x]; ring
  have hN3 :
      27 * (C3d * (3 * x - 1)) *
          (-((8 * x - 4) * (3 * x - 1) * (3 * x - 2) * stepNVal (x - 1) (x - 1) x)) =
        27 * (3 * x + 1) * x ^ 2 * (3 * x - 1) * diagNVal x := by
    rw [stepNVal_def, diagNVal_def]; dsimp [C3d, x]; ring
  linear_combination
    (27 * C1) * h1 + (27 * C2) * h2 + (27 * (C3d * (3 * x - 1))) * h3 +
    (27 * C1 * stepUVal x x x) * hI1 +
    (3 * C2 * stepW2Val (x - 1) x x) * hI2 +
    (C3d * stepW3Val (x - 1) (x - 1) x) * hI3 -
    geode3 n n n * hD1 +
    geode3 (n - 1) n n * hN1D2 +
    geode3 (n - 1) (n - 1) n * hN2D3 +
    geode3 (n - 1) (n - 1) (n - 1) * hN3 +
    geode3DiagInhom n * hW

/-!
## Theorem 3: Exact Degree-35 Pure Second-Order Diagonal Recurrence
-/

/-- Shifted degree-12 polynomial $D_{\mathrm{diag}}(X + \delta)$ in `Polynomial ℚ`. -/
noncomputable def diagDPoly (δ : ℚ) : Polynomial ℚ :=
  Polynomial.C 189 *
    lin1Shift 9 4 δ * lin1Shift 7 3 δ * lin1Shift 7 2 δ * lin1Shift 9 2 δ *
    lin1Shift 9 1 δ * lin1Shift 7 1 δ * lin1Shift 9 (-1) δ * lin1Shift 7 (-3) δ *
    lin1Shift 9 (-2) δ * lin1Shift 7 (-1) δ * lin1Shift 7 (-2) δ * lin1Shift 9 (-4) δ

@[simp]
theorem eval_diagDPoly (δ x : ℚ) :
    Polynomial.eval x (diagDPoly δ) = diagDVal (x + δ) := by
  unfold diagDPoly diagDVal
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_lin1Shift]
  ring

theorem hasDegLead_diagDPoly (δ : ℚ) : HasDegLead (diagDPoly δ) 12 11816941917501 := by
  unfold diagDPoly
  have h :=
    ((((((((((((hasDegLead_C 189).mul (hasDegLead_lin1Shift 9 4 δ)).mul
      (hasDegLead_lin1Shift 7 3 δ)).mul (hasDegLead_lin1Shift 7 2 δ)).mul
      (hasDegLead_lin1Shift 9 2 δ)).mul (hasDegLead_lin1Shift 9 1 δ)).mul
      (hasDegLead_lin1Shift 7 1 δ)).mul (hasDegLead_lin1Shift 9 (-1) δ)).mul
      (hasDegLead_lin1Shift 7 (-3) δ)).mul (hasDegLead_lin1Shift 9 (-2) δ)).mul
      (hasDegLead_lin1Shift 7 (-1) δ)).mul (hasDegLead_lin1Shift 7 (-2) δ)).mul
      (hasDegLead_lin1Shift 9 (-4) δ)
  convert h using 1; norm_num

/-- Shifted degree-12 polynomial $N_{\mathrm{diag}}(X + \delta)$ in `Polynomial ℚ`. -/
noncomputable def diagNPoly (δ : ℚ) : Polynomial ℚ :=
  Polynomial.C (-192) *
    lin1Shift 8 3 δ * lin1Shift 8 2 δ * lin1Shift 6 1 δ * lin1Shift 8 (-1) δ *
    lin1Shift 3 (-1) δ * lin1Shift 8 1 δ * lin1Shift 6 (-1) δ * lin1Shift 8 (-4) δ *
    lin1Shift 3 (-2) δ * lin1Shift 8 (-2) δ * lin1Shift 8 (-3) δ * lin1Shift 6 (-3) δ

@[simp]
theorem eval_diagNPoly (δ x : ℚ) :
    Polynomial.eval x (diagNPoly δ) = diagNVal (x + δ) := by
  unfold diagNPoly diagNVal
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_lin1Shift]
  ring

theorem hasDegLead_diagNPoly (δ : ℚ) : HasDegLead (diagNPoly δ) 12 (-782757789696) := by
  unfold diagNPoly
  have h :=
    ((((((((((((hasDegLead_C (-192)).mul (hasDegLead_lin1Shift 8 3 δ)).mul
      (hasDegLead_lin1Shift 8 2 δ)).mul (hasDegLead_lin1Shift 6 1 δ)).mul
      (hasDegLead_lin1Shift 8 (-1) δ)).mul (hasDegLead_lin1Shift 3 (-1) δ)).mul
      (hasDegLead_lin1Shift 8 1 δ)).mul (hasDegLead_lin1Shift 6 (-1) δ)).mul
      (hasDegLead_lin1Shift 8 (-4) δ)).mul (hasDegLead_lin1Shift 3 (-2) δ)).mul
      (hasDegLead_lin1Shift 8 (-2) δ)).mul (hasDegLead_lin1Shift 8 (-3) δ)).mul
      (hasDegLead_lin1Shift 6 (-3) δ)
  convert h using 1; norm_num

/-- Shifted degree-16 polynomial $W_{\mathrm{diag}}(X + \delta)$ in `Polynomial ℚ`. -/
noncomputable def diagWPoly (δ : ℚ) : Polynomial ℚ :=
  hornerPoly diagWCoeffs (lin1Shift 1 0 δ)

@[simp]
theorem eval_diagWPoly (δ x : ℚ) :
    Polynomial.eval x (diagWPoly δ) = diagWVal (x + δ) := by
  unfold diagWPoly diagWVal
  rw [eval_hornerPoly, eval_lin1Shift]
  simp

theorem hasDegLead_diagWPoly (δ : ℚ) : HasDegLead (diagWPoly δ) 16 330529343477746815 := by
  unfold diagWPoly
  have hsplit :
      diagWCoeffs =
        [-6967296, 30237696, 1847738112, -8163145792, -187324485728, 850945416592,
         9158274876448, -43710493103060, -225435832155482, 1184068027925765,
         2607550423562559, -16933283295507591, -8569132706262609, 117786477838138047,
         -59615520795972819, -301839421005801657] ++ [330529343477746815] := by
    rfl
  rw [hsplit]
  exact hasDegLead_hornerPoly _ 330529343477746815 (lin1Shift 1 0 δ) (hasDegLead_lin1Shift 1 0 δ)

/-- Degree-7 polynomial $P_{\mathrm{diag}}(X)$ in `Polynomial ℚ`. -/
noncomputable def diagPPoly : Polynomial ℚ :=
  Polynomial.C 9 *
    lin1 9 (-5) * lin1 3 (-2) * lin1 9 (-7) * lin1 9 (-8) *
    lin1 9 (-10) * lin1 9 (-11) * lin1 9 (-13)

@[simp]
theorem eval_diagPPoly (x : ℚ) : Polynomial.eval x diagPPoly = diagPVal x := by
  unfold diagPPoly diagPVal
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_lin1]
  ring

theorem hasDegLead_diagPPoly : HasDegLead diagPPoly 7 14348907 := by
  unfold diagPPoly
  have h :=
    (((((((hasDegLead_C 9).mul (hasDegLead_lin1 9 (-5))).mul
      (hasDegLead_lin1 3 (-2))).mul (hasDegLead_lin1 9 (-7))).mul
      (hasDegLead_lin1 9 (-8))).mul (hasDegLead_lin1 9 (-10))).mul
      (hasDegLead_lin1 9 (-11))).mul (hasDegLead_lin1 9 (-13))
  convert h using 1; norm_num

/-- Degree-7 polynomial $Q_{\mathrm{diag}}(X)$ in `Polynomial ℚ`. -/
noncomputable def diagQPoly : Polynomial ℚ :=
  Polynomial.C 4 *
    lin1 6 2 * lin1 6 1 * lin1 6 (-1) * lin1 2 (-1) *
    lin1 1 0 * lin1 1 0 * lin1 1 0

@[simp]
theorem eval_diagQPoly (x : ℚ) : Polynomial.eval x diagQPoly = diagQVal x := by
  unfold diagQPoly diagQVal
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_lin1]
  ring

theorem hasDegLead_diagQPoly : HasDegLead diagQPoly 7 1728 := by
  unfold diagQPoly
  have h :=
    (((((((hasDegLead_C 4).mul (hasDegLead_lin1 6 2)).mul
      (hasDegLead_lin1 6 1)).mul (hasDegLead_lin1 6 (-1))).mul
      (hasDegLead_lin1 2 (-1))).mul (hasDegLead_lin1 1 0)).mul
      (hasDegLead_lin1 1 0)).mul (hasDegLead_lin1 1 0)
  convert h using 1; norm_num

/-- **Theorem 3 (Common denominator polynomial, exact degree 35)** (`Cgeode.tex:176-181`). -/
noncomputable def thm3Den : Polynomial ℚ :=
  diagDPoly 0 * diagWPoly (-1) * diagQPoly

/-- **Theorem 3 (First numerator polynomial, exact degree 35)** (`Cgeode.tex:176-181`). -/
noncomputable def thm3Num1 : Polynomial ℚ :=
  diagNPoly 0 * diagWPoly (-1) * diagQPoly + diagWPoly 0 * diagDPoly (-1) * diagPPoly

/-- **Theorem 3 (Second numerator polynomial, exact degree 35)** (`Cgeode.tex:176-181`). -/
noncomputable def thm3Num2 : Polynomial ℚ :=
  -(diagWPoly 0 * diagNPoly (-1) * diagPPoly)

/-- The common denominator polynomial `thm3Den` of $f_1(n), f_2(n)$ has exact degree `35`
(`Cgeode.tex:176-177`). -/
theorem natDegree_thm3Den : thm3Den.natDegree = 35 := by
  have h : HasDegLead thm3Den 35 6749301981150038181834597040096320 := by
    unfold thm3Den
    have h0 :=
      ((hasDegLead_diagDPoly 0).mul (hasDegLead_diagWPoly (-1))).mul hasDegLead_diagQPoly
    convert h0 using 1; norm_num
  exact h.natDegree_eq (by norm_num)

/-- The numerator polynomial `thm3Num1` of $f_1(n)$ has exact degree `35`
(`Cgeode.tex:176-177`). -/
theorem natDegree_thm3Num1 : thm3Num1.natDegree = 35 := by
  have h : HasDegLead thm3Num1 35 56044174708023210244190945633080649985 := by
    unfold thm3Num1
    have h1 :=
      ((hasDegLead_diagNPoly 0).mul (hasDegLead_diagWPoly (-1))).mul hasDegLead_diagQPoly
    have h2 :=
      ((hasDegLead_diagWPoly 0).mul (hasDegLead_diagDPoly (-1))).mul hasDegLead_diagPPoly
    have h0 := h1.add h2
    convert h0 using 1; norm_num
  exact h.natDegree_eq (by norm_num)

/-- The numerator polynomial `thm3Num2` of $f_2(n)$ has exact degree `35`
(`Cgeode.tex:176-177`). -/
theorem natDegree_thm3Num2 : thm3Num2.natDegree = 35 := by
  have h : HasDegLead thm3Num2 35 3712412617250729121116845619470663680 := by
    unfold thm3Num2
    have h0 :=
      (((hasDegLead_diagWPoly 0).mul (hasDegLead_diagNPoly (-1))).mul hasDegLead_diagPPoly).neg
    convert h0 using 1; norm_num
  exact h.natDegree_eq (by norm_num)

/-- Strict positivity of the denominator `thm3Den` evaluated at every integer $n \ge 2$. -/
theorem eval_thm3Den_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < Polynomial.eval (n : ℚ) thm3Den := by
  unfold thm3Den
  simp only [Polynomial.eval_mul, eval_diagDPoly, eval_diagWPoly, eval_diagQPoly, add_zero]
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hD : 0 < diagDVal (n : ℚ) := diagDVal_pos (by linarith)
  have hW : 0 < diagWVal ((n : ℚ) + -1) := diagWVal_pos (by linarith)
  have hQ : 0 < diagQVal (n : ℚ) := diagQVal_pos (by linarith)
  positivity

/-- **Theorem 3 (Explicit degree-35 second-order diagonal recurrence)** (`Cgeode.tex:176-181`):
For all $n \ge 2$,
$$G(n, n, n) =
  \frac{\text{thm3Num1}(n)}{\text{thm3Den}(n)}\, G(n - 1, n - 1, n - 1) +
  \frac{\text{thm3Num2}(n)}{\text{thm3Den}(n)}\, G(n - 2, n - 2, n - 2).$$ -/
theorem theorem3_recurrence (n : ℕ) (hn : 2 ≤ n) :
    geode3Diag n =
      (Polynomial.eval (n : ℚ) thm3Num1 / Polynomial.eval (n : ℚ) thm3Den) *
        geode3Diag (n - 1) +
      (Polynomial.eval (n : ℚ) thm3Num2 / Polynomial.eval (n : ℚ) thm3Den) *
        geode3Diag (n - 2) := by
  have hden_ne : Polynomial.eval (n : ℚ) thm3Den ≠ 0 := ne_of_gt (eval_thm3Den_pos n hn)
  have hstep1 := geode3Diag_inhom_step n (by omega)
  have hstep2 := geode3Diag_inhom_step (n - 1) (by omega)
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub2] at hstep2
  have hshift := geode3DiagInhom_shift n hn
  have hnm1 : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) + -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [hnm1] at hstep2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]
  unfold thm3Den thm3Num1 thm3Num2
  simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
    eval_diagDPoly, eval_diagNPoly, eval_diagWPoly, eval_diagPPoly, eval_diagQPoly, add_zero]
  linear_combination
    (diagWVal ((n : ℚ) + -1) * diagQVal (n : ℚ)) * hstep1 -
    (diagWVal (n : ℚ) * diagPVal (n : ℚ)) * hstep2 +
    (diagWVal (n : ℚ) * diagWVal ((n : ℚ) + -1)) * hshift

/-- **Theorem 3 (Combined Headline Statement)** (`Cgeode.tex:176-188`):
There exist univariate polynomials $P_1, P_2, Q \in \mathbb{Q}[X]$ of exact degree `35` such
that for every $n \ge 2$, $Q(n) > 0$ and the diagonal three-dimensional Geode sequence
satisfies
$$G(n, n, n) = \frac{P_1(n)}{Q(n)}\, G(n - 1, n - 1, n - 1) +
  \frac{P_2(n)}{Q(n)}\, G(n - 2, n - 2, n - 2),$$
with initial conditions $G(1, 1, 1) = 319$ and $G(2, 2, 2) = 669123$. -/
theorem theorem3 :
    ∃ (P₁ P₂ Q : Polynomial ℚ),
      P₁.natDegree = 35 ∧ P₂.natDegree = 35 ∧ Q.natDegree = 35 ∧
      (∀ n : ℕ, 2 ≤ n →
        0 < Polynomial.eval (n : ℚ) Q ∧
        geode3Diag n =
          (Polynomial.eval (n : ℚ) P₁ / Polynomial.eval (n : ℚ) Q) * geode3Diag (n - 1) +
          (Polynomial.eval (n : ℚ) P₂ / Polynomial.eval (n : ℚ) Q) * geode3Diag (n - 2)) ∧
      geode3Diag 1 = 319 ∧ geode3Diag 2 = 669123 :=
  ⟨thm3Num1, thm3Num2, thm3Den,
    natDegree_thm3Num1, natDegree_thm3Num2, natDegree_thm3Den,
    fun n hn => ⟨eval_thm3Den_pos n hn, theorem3_recurrence n hn⟩,
    geode3Diag_one, geode3Diag_two⟩

/-- Uniqueness of the diagonal sequence $\{G(n, n, n)\}_{n \ge 1}$ from the initial conditions
$G(1, 1, 1) = 319$, $G(2, 2, 2) = 669123$ and the degree-35 second-order recurrence
(`Cgeode.tex:187-188`). -/
theorem geode3Diag_unique_of_recurrence (a : ℕ → ℚ)
    (ha1 : a 1 = 319) (ha2 : a 2 = 669123)
    (hrec : ∀ n : ℕ, 3 ≤ n →
      a n =
        (Polynomial.eval (n : ℚ) thm3Num1 / Polynomial.eval (n : ℚ) thm3Den) * a (n - 1) +
        (Polynomial.eval (n : ℚ) thm3Num2 / Polynomial.eval (n : ℚ) thm3Den) * a (n - 2)) :
    ∀ n : ℕ, 1 ≤ n → a n = geode3Diag n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hgt1
    · rw [ha1, geode3Diag_one]
    · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hgt2
      · rw [ha2, geode3Diag_two]
      · have hn3 : 3 ≤ n := by omega
        rw [hrec n hn3, theorem3_recurrence n (by omega),
          ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega)]

end Papers.arxiv_2508_10245
