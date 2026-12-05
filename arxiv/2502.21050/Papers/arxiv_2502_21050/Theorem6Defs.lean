module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Yingrui Zhang, "Hankel
   determinants for convolution powers of Motzkin numbers", arXiv:2502.21050,
   https://arxiv.org/abs/2502.21050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21050.SulankeXin
public import Papers.arxiv_2502_21050.Theorem1

/-!
# Shared Definitions and Linear-Fractional Recurrence Tools for Theorem 6 ($r = 7$)

This module sets up the polynomial factors, checkpoint power series, and list-based
linear-fractional recurrence lemmas used to prove Theorem 6 (`\label{example-F7}`,
`main.tex:259-315`) of Wang and Zhang, *Hankel determinants for convolution powers of Motzkin
numbers* (`arXiv:2502.21050v1`).

For $F(x, 7) = M(x)^7$, Sulanke–Xin's quadratic transformation $\tau$ generates a
shifted-periodic continued fraction of order $19$ and Hankel shift $21$ with three checkpoints
`sec2_F7_F1`, `sec2_F7_F8`, and `sec2_F7_F14`.
-/

namespace Papers.arxiv_2502_21050

open PowerSeries

public section

/-! ### 1. List-Based Polynomial Representation in $\mathbb{Q}⟦X⟧$ -/

/-- Evaluate a list of rational coefficients `[a₀, a₁, ..., a_d]` as the power series
$\sum_{i=0}^d a_i X^i \in \mathbb{Q}⟦X⟧$. -/
noncomputable def polyOfList : List ℚ → ℚ⟦X⟧
  | [] => 0
  | a :: as => PowerSeries.C a + PowerSeries.X * polyOfList as

@[simp]
theorem polyOfList_nil : polyOfList [] = 0 := by rfl

@[simp]
theorem polyOfList_cons (a : ℚ) (as : List ℚ) :
    polyOfList (a :: as) = PowerSeries.C a + PowerSeries.X * polyOfList as := by rfl

/-- Constant term of `polyOfList (a :: as)` is `a`. -/
theorem constantCoeff_polyOfList_cons (a : ℚ) (as : List ℚ) :
    PowerSeries.constantCoeff (polyOfList (a :: as)) = a := by
  simp [polyOfList]

/-- Congruence lemma for `polyOfList` on cons cells. -/
theorem polyOfList_cons_eq {a b : ℚ} {as bs : List ℚ} (h1 : a = b)
    (h2 : polyOfList as = polyOfList bs) :
    polyOfList (a :: as) = polyOfList (b :: bs) := by
  rw [polyOfList_cons, polyOfList_cons, h1, h2]

/-- A list whose entries all vanish evaluates to `0` under `polyOfList`. -/
theorem polyOfList_cons_zero_eq_zero {a : ℚ} {as : List ℚ} (h1 : a = 0)
    (h2 : polyOfList as = 0) :
    polyOfList (a :: as) = 0 := by
  rw [polyOfList_cons, h1, h2, map_zero, mul_zero, add_zero]

/-- A list whose entries all vanish has the same `polyOfList` as `[]`. -/
theorem polyOfList_cons_zero_eq_nil {a : ℚ} {as : List ℚ} (h1 : a = 0)
    (h2 : polyOfList as = polyOfList []) :
    polyOfList (a :: as) = polyOfList [] := by
  rw [polyOfList_nil] at h2 ⊢
  exact polyOfList_cons_zero_eq_zero h1 h2

/-- Coefficient-wise list addition. -/
def listAdd : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: listAdd as bs

@[simp] theorem listAdd_nil_left (bs : List ℚ) : listAdd [] bs = bs := by rfl
@[simp] theorem listAdd_nil_right (as : List ℚ) : listAdd as [] = as := by
  cases as <;> rfl
@[simp] theorem listAdd_cons (a b : ℚ) (as bs : List ℚ) :
    listAdd (a :: as) (b :: bs) = (a + b) :: listAdd as bs := by rfl

/-- Coefficient-wise list negation. -/
def listNeg : List ℚ → List ℚ
  | [] => []
  | a :: as => (-a) :: listNeg as

@[simp] theorem listNeg_nil : listNeg [] = [] := by rfl
@[simp] theorem listNeg_cons (a : ℚ) (as : List ℚ) :
    listNeg (a :: as) = (-a) :: listNeg as := by rfl

/-- Coefficient-wise list subtraction. -/
def listSub : List ℚ → List ℚ → List ℚ
  | [], bs => listNeg bs
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: listSub as bs

@[simp] theorem listSub_nil_left (bs : List ℚ) : listSub [] bs = listNeg bs := by rfl
@[simp] theorem listSub_nil_right (as : List ℚ) : listSub as [] = as := by
  cases as <;> rfl
@[simp] theorem listSub_cons (a b : ℚ) (as bs : List ℚ) :
    listSub (a :: as) (b :: bs) = (a - b) :: listSub as bs := by rfl

/-- Scalar multiplication of a coefficient list. -/
def listScale (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: as => (c * a) :: listScale c as

@[simp] theorem listScale_nil (c : ℚ) : listScale c [] = [] := by rfl
@[simp] theorem listScale_cons (c a : ℚ) (as : List ℚ) :
    listScale c (a :: as) = (c * a) :: listScale c as := by rfl

/-- Multiply a coefficient list by $X^k$ (prepend $k$ zeros). -/
def listShift : ℕ → List ℚ → List ℚ
  | 0, as => as
  | k + 1, as => 0 :: listShift k as

@[simp] theorem listShift_zero (as : List ℚ) : listShift 0 as = as := by rfl
@[simp] theorem listShift_succ (k : ℕ) (as : List ℚ) :
    listShift (k + 1) as = 0 :: listShift k as := by rfl

/-- Multiply a coefficient list by $1 + b X$. -/
def listMulLin (b : ℚ) (as : List ℚ) : List ℚ :=
  listAdd as (0 :: listScale b as)

@[simp] theorem listMulLin_eq (b : ℚ) (as : List ℚ) :
    listMulLin b as = listAdd as (0 :: listScale b as) := by rfl

/-- One backward Sulanke–Xin step on coefficient lists: $(1 + b X) P_1 - c X^2 P_2$. -/
def listStep (b c : ℚ) (P₁ P₂ : List ℚ) : List ℚ :=
  listSub (listMulLin b P₁) (listShift 2 (listScale c P₂))

@[simp] theorem listStep_eq (b c : ℚ) (P₁ P₂ : List ℚ) :
    listStep b c P₁ P₂ = listSub (listMulLin b P₁) (listShift 2 (listScale c P₂)) := by rfl

theorem polyOfList_add : ∀ (as bs : List ℚ),
    polyOfList (listAdd as bs) = polyOfList as + polyOfList bs
  | [], bs => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    simp only [listAdd_cons, polyOfList_cons, polyOfList_add as bs, map_add]
    ring

theorem polyOfList_neg : ∀ (as : List ℚ), polyOfList (listNeg as) = -polyOfList as
  | [] => by simp
  | a :: as => by
    simp only [listNeg_cons, polyOfList_cons, polyOfList_neg as, map_neg]
    ring

theorem polyOfList_sub : ∀ (as bs : List ℚ),
    polyOfList (listSub as bs) = polyOfList as - polyOfList bs
  | [], bs => by simp [polyOfList_neg]
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    simp only [listSub_cons, polyOfList_cons, polyOfList_sub as bs, map_sub]
    ring

theorem polyOfList_scale (c : ℚ) : ∀ (as : List ℚ),
    polyOfList (listScale c as) = PowerSeries.C c * polyOfList as
  | [] => by simp
  | a :: as => by
    simp only [listScale_cons, polyOfList_cons, polyOfList_scale c as, map_mul]
    ring

theorem polyOfList_shift : ∀ (k : ℕ) (as : List ℚ),
    polyOfList (listShift k as) = PowerSeries.X ^ k * polyOfList as
  | 0, as => by simp
  | k + 1, as => by
    simp only [listShift_succ, polyOfList_cons, map_zero, zero_add, polyOfList_shift k as]
    rw [pow_succ']
    ring

theorem polyOfList_mulLin (b : ℚ) (as : List ℚ) :
    polyOfList (listMulLin b as) = (1 + PowerSeries.C b * PowerSeries.X) * polyOfList as := by
  simp only [listMulLin_eq, polyOfList_add, polyOfList_cons, map_zero, zero_add,
    polyOfList_scale]
  ring

theorem polyOfList_step (b c : ℚ) (P₁ P₂ : List ℚ) :
    (1 + PowerSeries.C b * PowerSeries.X) * polyOfList P₁ -
      PowerSeries.X ^ 2 * (PowerSeries.C c * polyOfList P₂) =
    polyOfList (listStep b c P₁ P₂) := by
  rw [listStep_eq, polyOfList_sub, polyOfList_mulLin, polyOfList_shift, polyOfList_scale]

/-- Linear combination $P(x) + Q(x) F(x, 7) \in \mathbb{Q}⟦X⟧$ for coefficient lists `P Q`. -/
noncomputable def linF7 (P Q : List ℚ) : ℚ⟦X⟧ :=
  polyOfList P + polyOfList Q * motzkinPowSeries ℚ 7

theorem linF7_def (P Q : List ℚ) :
    linF7 P Q = polyOfList P + polyOfList Q * motzkinPowSeries ℚ 7 := by rfl

@[simp]
theorem linF7_one_nil : linF7 [1] [] = 1 := by
  simp [linF7, polyOfList]

theorem linF7_scale (c : ℚ) (P Q : List ℚ) :
    PowerSeries.C c * linF7 P Q = linF7 (listScale c P) (listScale c Q) := by
  rw [linF7_def, linF7_def, polyOfList_scale, polyOfList_scale]
  ring

/-- Core backward recurrence lemma on `linF7`: reduces a step
$(1 + b X) D_1 - X^2 (c D_2) = D_{\text{new}}$ directly to two coefficient-list equalities. -/
theorem linF7_step (b c : ℚ) (P₁ Q₁ P₂ Q₂ Pnew Qnew : List ℚ)
    (hP : polyOfList (listStep b c P₁ P₂) = polyOfList Pnew)
    (hQ : polyOfList (listStep b c Q₁ Q₂) = polyOfList Qnew) :
    (1 + PowerSeries.C b * PowerSeries.X) * linF7 P₁ Q₁ -
      PowerSeries.X ^ 2 * (PowerSeries.C c * linF7 P₂ Q₂) =
    linF7 Pnew Qnew := by
  rw [linF7_def, linF7_def, linF7_def, ← hP, ← hQ, ← polyOfList_step, ← polyOfList_step]
  ring

/-- Base reduction for a $d = 0$ segment end with $u_L = 1 - 7x$ and $G = P(x) + x^{12} F(x, 7)$:
multiplying by $F(x, 7)$ clears $F(x, 7)^2$ using the functional equation of $F(x, 7)$. -/
theorem mul_F7_base_d0 (P : List ℚ) :
    motzkinPowSeries ℚ 7 *
      ((1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) -
        PowerSeries.X ^ 2 * (polyOfList P + PowerSeries.X ^ 12 * motzkinPowSeries ℚ 7)) =
    linF7 [1] (listSub [0, 0, -14, 0, 21, -7, -7, 1] (listShift 2 P)) := by
  have hF7 := motzkinPowSeries_functional_eq_seven ℚ
  have hC7 : PowerSeries.C (7 : ℚ) = (7 : ℚ⟦X⟧) := map_ofNat _ 7
  have hC14 : PowerSeries.C (14 : ℚ) = (14 : ℚ⟦X⟧) := map_ofNat _ 14
  have hC21 : PowerSeries.C (21 : ℚ) = (21 : ℚ⟦X⟧) := map_ofNat _ 21
  have hCm7 : PowerSeries.C (-7 : ℚ) = (-7 : ℚ⟦X⟧) := by rw [← hC7, ← map_neg]
  have hCm14 : PowerSeries.C (-14 : ℚ) = (-14 : ℚ⟦X⟧) := by rw [← hC14, ← map_neg]
  rw [linF7_def, polyOfList_sub, polyOfList_shift]
  simp only [polyOfList_cons, polyOfList_nil, map_zero, map_one, mul_zero, add_zero, zero_add,
    hCm7, hCm14, hC21]
  linear_combination hF7

/-- Base reduction for the $d = 2$ segment end with $u_L = 1 - 7x + 14x^2$ and
$G = P(x) + x^{10} F(x, 7)$. -/
theorem mul_F7_base_d2 (P : List ℚ) :
    motzkinPowSeries ℚ 7 *
      (polyOfList [1, -7, 14] -
        PowerSeries.X ^ 4 * (polyOfList P + PowerSeries.X ^ 10 * motzkinPowSeries ℚ 7)) =
    linF7 [1] (listSub [0, 0, 0, 0, 21, -7, -7, 1] (listShift 4 P)) := by
  have hF7 := motzkinPowSeries_functional_eq_seven ℚ
  have hC7 : PowerSeries.C (7 : ℚ) = (7 : ℚ⟦X⟧) := map_ofNat _ 7
  have hC14 : PowerSeries.C (14 : ℚ) = (14 : ℚ⟦X⟧) := map_ofNat _ 14
  have hC21 : PowerSeries.C (21 : ℚ) = (21 : ℚ⟦X⟧) := map_ofNat _ 21
  have hCm7 : PowerSeries.C (-7 : ℚ) = (-7 : ℚ⟦X⟧) := by rw [← hC7, ← map_neg]
  rw [linF7_def, polyOfList_sub, polyOfList_shift]
  simp only [polyOfList_cons, polyOfList_nil, map_zero, map_one, mul_zero, add_zero, zero_add,
    hCm7, hC14, hC21]
  linear_combination hF7

/-! ### 2. The Thirteen Theorem-6 Polynomial Factors ($p = n + 1$) -/

/-- Segment-A degree-$4$ factor $A_1(p)$ (`main.tex:262-263`, at $n = p - 1$). -/
def F7_A1 (p : ℚ) : ℚ :=
  let n := p - 1
  374556 * n ^ 4 + 385532 * n ^ 3 + 127449 * n ^ 2 + 13363 * n + 60

/-- Segment-A degree-$6$ factor $A_2(p)$ (`main.tex:265-268`, at $n = p - 1$). -/
def F7_A2 (p : ℚ) : ℚ :=
  let n := p - 1
  29647548 * n ^ 6 + 54252996 * n ^ 5 + 27993259 * n ^ 4 + 2344748 * n ^ 3 -
    1393217 * n ^ 2 - 227934 * n - 1080

/-- Segment-A degree-$6$ factor $A_3(p)$ (`main.tex:270-272`, at $n = p - 1$). -/
def F7_A3 (p : ℚ) : ℚ :=
  let n := p - 1
  4235364 * n ^ 6 + 12706092 * n ^ 5 + 12161065 * n ^ 4 + 3145310 * n ^ 3 -
    906059 * n ^ 2 - 361032 * n + 3420

/-- Segment-A degree-$6$ factor $A_4(p)$ (`main.tex:273-276`, at $n = p - 1$). -/
def F7_A4 (p : ℚ) : ℚ :=
  let n := p - 1
  29647548 * n ^ 6 + 123632292 * n ^ 5 + 201441499 * n ^ 4 + 160049288 * n ^ 3 +
    61715353 * n ^ 2 + 9000600 * n - 123300

/-- Segment-A degree-$4$ factor $A_5(p)$ (`main.tex:277-278`, at $n = p - 1$). -/
def F7_A5 (p : ℚ) : ℚ :=
  let n := p - 1
  374556 * n ^ 4 + 1112692 * n ^ 3 + 1218189 * n ^ 2 + 583163 * n + 103170

/-- Segment-B degree-$4$ factor $B_1(p)$ (`main.tex:281-282`, at $n = p - 1$). -/
def F7_B1 (p : ℚ) : ℚ :=
  let n := p - 1
  749112 * n ^ 4 + 1850828 * n ^ 3 + 1698242 * n ^ 2 + 686273 * n + 103230

/-- Segment-B degree-$6$ factor $B_2(p)$ (`main.tex:285-287`, at $n = p - 1$). -/
def F7_B2 (p : ℚ) : ℚ :=
  let n := p - 1
  118590192 * n ^ 6 + 375938976 * n ^ 5 + 459474568 * n ^ 4 + 261223312 * n ^ 3 +
    59779951 * n ^ 2 - 1682814 * n - 1959840

/-- Segment-B degree-$6$ factor $B_3(p)$ (`main.tex:289-292`, at $n = p - 1$). -/
def F7_B3 (p : ℚ) : ℚ :=
  let n := p - 1
  16941456 * n ^ 6 + 84707280 * n ^ 5 + 148881208 * n ^ 4 + 115228792 * n ^ 3 +
    34672057 * n ^ 2 - 1047963 * n - 1697400

/-- Segment-B degree-$4$ factor $B_4(p)$ (`main.tex:294-295`, at $n = p - 1$). -/
def F7_B4 (p : ℚ) : ℚ :=
  let n := p - 1
  115248 * n ^ 4 + 460992 * n ^ 3 + 587608 * n ^ 2 + 288512 * n + 43695

/-- Segment-C degree-$4$ factor $C_4(p)$ (`main.tex:300-301`, at $n = p - 1$). -/
def F7_C4 (p : ℚ) : ℚ :=
  let n := p - 1
  115248 * n ^ 4 + 460992 * n ^ 3 + 587608 * n ^ 2 + 217952 * n - 26865

/-- Segment-C degree-$6$ factor $C_3(p)$ (`main.tex:302-305`, at $n = p - 1$). -/
def F7_C3 (p : ℚ) : ℚ :=
  let n := p - 1
  16941456 * n ^ 6 + 118590192 * n ^ 5 + 318295768 * n ^ 4 + 398162632 * n ^ 3 +
    205815337 * n ^ 2 - 2633505 * n - 27024030

/-- Segment-C degree-$6$ factor $C_2(p)$ (`main.tex:307-310`, at $n = p - 1$). -/
def F7_C2 (p : ℚ) : ℚ :=
  let n := p - 1
  118590192 * n ^ 6 + 1047143328 * n ^ 5 + 3815496328 * n ^ 4 + 7351444912 * n ^ 3 +
    7906357711 * n ^ 2 + 4503507834 * n + 1062057240

/-- Segment-C degree-$4$ factor $C_1(p)$ (`main.tex:312-313`, at $n = p - 1$). -/
def F7_C1 (p : ℚ) : ℚ :=
  let n := p - 1
  749112 * n ^ 4 + 4142068 * n ^ 3 + 8571962 * n ^ 2 + 7868343 * n + 2702820

theorem F7_A1_def (p : ℚ) :
    F7_A1 p = 374556 * (p - 1) ^ 4 + 385532 * (p - 1) ^ 3 + 127449 * (p - 1) ^ 2 +
      13363 * (p - 1) + 60 := by rfl

theorem F7_A2_def (p : ℚ) :
    F7_A2 p = 29647548 * (p - 1) ^ 6 + 54252996 * (p - 1) ^ 5 + 27993259 * (p - 1) ^ 4 +
      2344748 * (p - 1) ^ 3 - 1393217 * (p - 1) ^ 2 - 227934 * (p - 1) - 1080 := by rfl

theorem F7_A3_def (p : ℚ) :
    F7_A3 p = 4235364 * (p - 1) ^ 6 + 12706092 * (p - 1) ^ 5 + 12161065 * (p - 1) ^ 4 +
      3145310 * (p - 1) ^ 3 - 906059 * (p - 1) ^ 2 - 361032 * (p - 1) + 3420 := by rfl

theorem F7_A4_def (p : ℚ) :
    F7_A4 p = 29647548 * (p - 1) ^ 6 + 123632292 * (p - 1) ^ 5 + 201441499 * (p - 1) ^ 4 +
      160049288 * (p - 1) ^ 3 + 61715353 * (p - 1) ^ 2 + 9000600 * (p - 1) - 123300 := by rfl

theorem F7_A5_def (p : ℚ) :
    F7_A5 p = 374556 * (p - 1) ^ 4 + 1112692 * (p - 1) ^ 3 + 1218189 * (p - 1) ^ 2 +
      583163 * (p - 1) + 103170 := by rfl

theorem F7_B1_def (p : ℚ) :
    F7_B1 p = 749112 * (p - 1) ^ 4 + 1850828 * (p - 1) ^ 3 + 1698242 * (p - 1) ^ 2 +
      686273 * (p - 1) + 103230 := by rfl

theorem F7_B2_def (p : ℚ) :
    F7_B2 p = 118590192 * (p - 1) ^ 6 + 375938976 * (p - 1) ^ 5 + 459474568 * (p - 1) ^ 4 +
      261223312 * (p - 1) ^ 3 + 59779951 * (p - 1) ^ 2 - 1682814 * (p - 1) - 1959840 := by rfl

theorem F7_B3_def (p : ℚ) :
    F7_B3 p = 16941456 * (p - 1) ^ 6 + 84707280 * (p - 1) ^ 5 + 148881208 * (p - 1) ^ 4 +
      115228792 * (p - 1) ^ 3 + 34672057 * (p - 1) ^ 2 - 1047963 * (p - 1) - 1697400 := by rfl

theorem F7_B4_def (p : ℚ) :
    F7_B4 p = 115248 * (p - 1) ^ 4 + 460992 * (p - 1) ^ 3 + 587608 * (p - 1) ^ 2 +
      288512 * (p - 1) + 43695 := by rfl

theorem F7_C4_def (p : ℚ) :
    F7_C4 p = 115248 * (p - 1) ^ 4 + 460992 * (p - 1) ^ 3 + 587608 * (p - 1) ^ 2 +
      217952 * (p - 1) - 26865 := by rfl

theorem F7_C3_def (p : ℚ) :
    F7_C3 p = 16941456 * (p - 1) ^ 6 + 118590192 * (p - 1) ^ 5 + 318295768 * (p - 1) ^ 4 +
      398162632 * (p - 1) ^ 3 + 205815337 * (p - 1) ^ 2 - 2633505 * (p - 1) - 27024030 := by rfl

theorem F7_C2_def (p : ℚ) :
    F7_C2 p = 118590192 * (p - 1) ^ 6 + 1047143328 * (p - 1) ^ 5 + 3815496328 * (p - 1) ^ 4 +
      7351444912 * (p - 1) ^ 3 + 7906357711 * (p - 1) ^ 2 + 4503507834 * (p - 1) +
      1062057240 := by rfl

theorem F7_C1_def (p : ℚ) :
    F7_C1 p = 749112 * (p - 1) ^ 4 + 4142068 * (p - 1) ^ 3 + 8571962 * (p - 1) ^ 2 +
      7868343 * (p - 1) + 2702820 := by rfl

/-- All linear and polynomial denominators appearing in the $r = 7$ $\tau$-chain are nonzero at
every positive integer $p = k + 1$ ($k \in \mathbb{N}$). -/
theorem F7_polys_ne_zero {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    p ≠ 0 ∧ 2 * p - 1 ≠ 0 ∧
      F7_A1 p ≠ 0 ∧ F7_A2 p ≠ 0 ∧ F7_A3 p ≠ 0 ∧ F7_A4 p ≠ 0 ∧ F7_A5 p ≠ 0 ∧
      F7_B1 p ≠ 0 ∧ F7_B2 p ≠ 0 ∧ F7_B3 p ≠ 0 ∧ F7_B4 p ≠ 0 ∧
      F7_C4 p ≠ 0 ∧ F7_C3 p ≠ 0 ∧ F7_C2 p ≠ 0 ∧ F7_C1 p ≠ 0 := by
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hsub : p - 1 = (k : ℚ) := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [F7_A1_def, hsub]; positivity
  · rw [F7_A2_def, hsub]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 29647548 * ((m : ℚ) + 1) ^ 6 + 54252996 * ((m : ℚ) + 1) ^ 5 +
            27993259 * ((m : ℚ) + 1) ^ 4 + 2344748 * ((m : ℚ) + 1) ^ 3 -
            1393217 * ((m : ℚ) + 1) ^ 2 - 227934 * ((m : ℚ) + 1) - 1080 =
          29647548 * (m : ℚ) ^ 6 + 232138284 * (m : ℚ) ^ 5 + 743971459 * (m : ℚ) ^ 4 +
            1249798704 * (m : ℚ) ^ 3 + 1160843761 * (m : ℚ) ^ 2 +
            565143180 * (m : ℚ) + 112616320 := by ring
      push_cast; rw [hpos]; positivity
  · rw [F7_A3_def, hsub]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 4235364 * ((m : ℚ) + 1) ^ 6 + 12706092 * ((m : ℚ) + 1) ^ 5 +
            12161065 * ((m : ℚ) + 1) ^ 4 + 3145310 * ((m : ℚ) + 1) ^ 3 -
            906059 * ((m : ℚ) + 1) ^ 2 - 361032 * ((m : ℚ) + 1) + 3420 =
          4235364 * (m : ℚ) ^ 6 + 38118276 * (m : ℚ) ^ 5 + 139221985 * (m : ℚ) ^ 4 +
            263557770 * (m : ℚ) ^ 3 + 272087641 * (m : ℚ) ^ 2 +
            144849684 * (m : ℚ) + 30984160 := by ring
      push_cast; rw [hpos]; positivity
  · rw [F7_A4_def, hsub]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 29647548 * ((m : ℚ) + 1) ^ 6 + 123632292 * ((m : ℚ) + 1) ^ 5 +
            201441499 * ((m : ℚ) + 1) ^ 4 + 160049288 * ((m : ℚ) + 1) ^ 3 +
            61715353 * ((m : ℚ) + 1) ^ 2 + 9000600 * ((m : ℚ) + 1) - 123300 =
          29647548 * (m : ℚ) ^ 6 + 301517580 * (m : ℚ) ^ 5 + 1264316179 * (m : ℚ) ^ 4 +
            2795089164 * (m : ℚ) ^ 3 + 3431548351 * (m : ℚ) ^ 2 +
            2214391914 * (m : ℚ) + 585363280 := by ring
      push_cast; rw [hpos]; positivity
  · rw [F7_A5_def, hsub]; positivity
  · rw [F7_B1_def, hsub]; positivity
  · rw [F7_B2_def, hsub]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 118590192 * ((m : ℚ) + 1) ^ 6 + 375938976 * ((m : ℚ) + 1) ^ 5 +
            459474568 * ((m : ℚ) + 1) ^ 4 + 261223312 * ((m : ℚ) + 1) ^ 3 +
            59779951 * ((m : ℚ) + 1) ^ 2 - 1682814 * ((m : ℚ) + 1) - 1959840 =
          118590192 * (m : ℚ) ^ 6 + 1087480128 * (m : ℚ) ^ 5 + 4118022328 * (m : ℚ) ^ 4 +
            8230315184 * (m : ℚ) ^ 3 + 9138539935 * (m : ℚ) ^ 2 +
            5330681328 * (m : ℚ) + 1271364345 := by ring
      push_cast; rw [hpos]; positivity
  · rw [F7_B3_def, hsub]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 16941456 * ((m : ℚ) + 1) ^ 6 + 84707280 * ((m : ℚ) + 1) ^ 5 +
            148881208 * ((m : ℚ) + 1) ^ 4 + 115228792 * ((m : ℚ) + 1) ^ 3 +
            34672057 * ((m : ℚ) + 1) ^ 2 - 1047963 * ((m : ℚ) + 1) - 1697400 =
          16941456 * (m : ℚ) ^ 6 + 186356016 * (m : ℚ) ^ 5 + 826539448 * (m : ℚ) ^ 4 +
            1896655544 * (m : ℚ) ^ 3 + 2374840321 * (m : ℚ) ^ 2 +
            1534692495 * (m : ℚ) + 397685430 := by ring
      push_cast; rw [hpos]; positivity
  · rw [F7_B4_def, hsub]; positivity
  · rw [F7_C4_def, hsub]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 115248 * ((m : ℚ) + 1) ^ 4 + 460992 * ((m : ℚ) + 1) ^ 3 +
            587608 * ((m : ℚ) + 1) ^ 2 + 217952 * ((m : ℚ) + 1) - 26865 =
          115248 * (m : ℚ) ^ 4 + 921984 * (m : ℚ) ^ 3 + 2662072 * (m : ℚ) ^ 2 +
            3237136 * (m : ℚ) + 1354935 := by ring
      push_cast; rw [hpos]; positivity
  · rw [F7_C3_def, hsub]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 16941456 * ((m : ℚ) + 1) ^ 6 + 118590192 * ((m : ℚ) + 1) ^ 5 +
            318295768 * ((m : ℚ) + 1) ^ 4 + 398162632 * ((m : ℚ) + 1) ^ 3 +
            205815337 * ((m : ℚ) + 1) ^ 2 - 2633505 * ((m : ℚ) + 1) - 27024030 =
          16941456 * (m : ℚ) ^ 6 + 220238928 * (m : ℚ) ^ 5 + 1165368568 * (m : ℚ) ^ 4 +
            3196076744 * (m : ℚ) ^ 3 + 4750101601 * (m : ℚ) ^ 2 +
            3571267833 * (m : ℚ) + 1028147850 := by ring
      push_cast; rw [hpos]; positivity
  · rw [F7_C2_def, hsub]; positivity
  · rw [F7_C1_def, hsub]; positivity

/-! ### 3. The Three Checkpoint Series and Initial Step for $r = 7$ -/

/-- Polynomial coefficient list $P_1(p, x)$ of the first checkpoint $F_1^{(p)}(x) = P_1(p, x) +
x^{12} F(x, 7)$. -/
def F7_P1_list (p : ℚ) : List ℚ :=
  [ -873964 / 5 * p ^ 5 + 1819958 / 3 * p ^ 4 - 2484349 / 3 * p ^ 3 +
      3338321 / 6 * p ^ 2 - 5526521 / 30 * p + 24073,
    14406 * p ^ 4 - 122794 / 3 * p ^ 3 + 85113 / 2 * p ^ 2 - 115297 / 6 * p + 3185,
    -1372 * p ^ 3 + 2940 * p ^ 2 - 1967 * p + 420,
    98 * p ^ 2 - 161 * p + 56,
    -14 * p + 7,
    1 ]

theorem F7_P1_list_def (p : ℚ) :
    F7_P1_list p =
      [ -873964 / 5 * p ^ 5 + 1819958 / 3 * p ^ 4 - 2484349 / 3 * p ^ 3 +
          3338321 / 6 * p ^ 2 - 5526521 / 30 * p + 24073,
        14406 * p ^ 4 - 122794 / 3 * p ^ 3 + 85113 / 2 * p ^ 2 - 115297 / 6 * p + 3185,
        -1372 * p ^ 3 + 2940 * p ^ 2 - 1967 * p + 420,
        98 * p ^ 2 - 161 * p + 56,
        -14 * p + 7,
        1 ] := by rfl

/-- Polynomial coefficient list $P_8(p, x)$ of the second checkpoint $F_8^{(p)}(x) = P_8(p, x) +
x^{12} F(x, 7)$. -/
def F7_P8_list (p : ℚ) : List ℚ :=
  [ -873964 / 5 * p ^ 5 + 801934 / 3 * p ^ 4 - 448301 / 3 * p ^ 3 +
      215845 / 6 * p ^ 2 - 94381 / 30 * p,
    -14406 * p ^ 4 + 50078 / 3 * p ^ 3 - 12397 / 2 * p ^ 2 + 4361 / 6 * p,
    -1372 * p ^ 3 + 1176 * p ^ 2 - 203 * p,
    -98 * p ^ 2 + 35 * p,
    -14 * p ]

theorem F7_P8_list_def (p : ℚ) :
    F7_P8_list p =
      [ -873964 / 5 * p ^ 5 + 801934 / 3 * p ^ 4 - 448301 / 3 * p ^ 3 +
          215845 / 6 * p ^ 2 - 94381 / 30 * p,
        -14406 * p ^ 4 + 50078 / 3 * p ^ 3 - 12397 / 2 * p ^ 2 + 4361 / 6 * p,
        -1372 * p ^ 3 + 1176 * p ^ 2 - 203 * p,
        -98 * p ^ 2 + 35 * p,
        -14 * p ] := by rfl

/-- Polynomial coefficient list $P_{14}(p, x)$ of the third checkpoint $F_{14}^{(p)}(x) =
P_{14}(p, x) + x^{10} F(x, 7)$. -/
def F7_P14_list (p : ℚ) : List ℚ :=
  [ (-343 / 10 * p ^ 4 + 371 / 12 * p ^ 2 + 21 / 2 * p + 2953 / 3360) / p,
    (-91 / 12 * p ^ 2 - 7 / 2 * p - 17 / 48) / p,
    (-7 / 2 * p ^ 2 - 7 / 2 * p - 33 / 56) / p,
    (1 / 2 * p + 5 / 28) / p,
    (1 / 14) / p ]

theorem F7_P14_list_def (p : ℚ) :
    F7_P14_list p =
      [ (-343 / 10 * p ^ 4 + 371 / 12 * p ^ 2 + 21 / 2 * p + 2953 / 3360) / p,
        (-91 / 12 * p ^ 2 - 7 / 2 * p - 17 / 48) / p,
        (-7 / 2 * p ^ 2 - 7 / 2 * p - 33 / 56) / p,
        (1 / 2 * p + 5 / 28) / p,
        (1 / 14) / p ] := by rfl

/-- Checkpoint $F_1^{(p)}(x) = P_1(p, x) + x^{12} F(x, 7)$. -/
noncomputable def sec2_F7_F1 (p : ℚ) : ℚ⟦X⟧ :=
  polyOfList (F7_P1_list p) + PowerSeries.X ^ 12 * motzkinPowSeries ℚ 7

/-- Checkpoint $F_8^{(p)}(x) = P_8(p, x) + x^{12} F(x, 7)$. -/
noncomputable def sec2_F7_F8 (p : ℚ) : ℚ⟦X⟧ :=
  polyOfList (F7_P8_list p) + PowerSeries.X ^ 12 * motzkinPowSeries ℚ 7

/-- Checkpoint $F_{14}^{(p)}(x) = P_{14}(p, x) + x^{10} F(x, 7)$. -/
noncomputable def sec2_F7_F14 (p : ℚ) : ℚ⟦X⟧ :=
  polyOfList (F7_P14_list p) + PowerSeries.X ^ 10 * motzkinPowSeries ℚ 7

theorem sec2_F7_F1_def (p : ℚ) :
    sec2_F7_F1 p = polyOfList (F7_P1_list p) + PowerSeries.X ^ 12 * motzkinPowSeries ℚ 7 := by rfl

theorem sec2_F7_F8_def (p : ℚ) :
    sec2_F7_F8 p = polyOfList (F7_P8_list p) + PowerSeries.X ^ 12 * motzkinPowSeries ℚ 7 := by rfl

theorem sec2_F7_F14_def (p : ℚ) :
    sec2_F7_F14 p = polyOfList (F7_P14_list p) + PowerSeries.X ^ 10 * motzkinPowSeries ℚ 7 := by rfl

theorem sec2_F7_F1_eq_linF7 (p : ℚ) :
    sec2_F7_F1 p = linF7 (F7_P1_list p) (listShift 12 [1]) := by
  rw [sec2_F7_F1_def, linF7_def, polyOfList_shift]
  simp [polyOfList]

theorem sec2_F7_F8_eq_linF7 (p : ℚ) :
    sec2_F7_F8 p = linF7 (F7_P8_list p) (listShift 12 [1]) := by
  rw [sec2_F7_F8_def, linF7_def, polyOfList_shift]
  simp [polyOfList]

theorem sec2_F7_F14_eq_linF7 (p : ℚ) :
    sec2_F7_F14 p = linF7 (F7_P14_list p) (listShift 10 [1]) := by
  rw [sec2_F7_F14_def, linF7_def, polyOfList_shift]
  simp [polyOfList]

/-- Initial $\tau$-step for $r = 7$: $H_{m+1}(F(x, 7)) = H_m(F_1^{(1)})$. -/
theorem sec2_F7_eq_G0 (m : ℕ) :
    hankelDet (m + 1) (motzkinPowSeries ℚ 7) = hankelDet m (sec2_F7_F1 1) := by
  have hstep : motzkinPowSeries ℚ 7 =
      tauPrev 0 1 (1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) (sec2_F7_F1 1) := by
    have hF7 := motzkinPowSeries_functional_eq_seven ℚ
    have hmul : motzkinPowSeries ℚ 7 *
        (1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X -
          PowerSeries.X ^ (0 + 2) * sec2_F7_F1 1) =
        PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 0 := by
      rw [sec2_F7_F1_def]
      have hP1 : polyOfList (F7_P1_list 1) = polyOfList [-14, 0, 21, -7, -7, 1] := by
        dsimp [F7_P1_list]
        refine polyOfList_cons_eq (by norm_num) (polyOfList_cons_eq (by norm_num)
          (polyOfList_cons_eq (by norm_num) (polyOfList_cons_eq (by norm_num)
            (polyOfList_cons_eq (by norm_num) rfl))))
      rw [hP1]
      have hC7 : PowerSeries.C (7 : ℚ) = (7 : ℚ⟦X⟧) := map_ofNat _ 7
      have hC14 : PowerSeries.C (14 : ℚ) = (14 : ℚ⟦X⟧) := map_ofNat _ 14
      have hC21 : PowerSeries.C (21 : ℚ) = (21 : ℚ⟦X⟧) := map_ofNat _ 21
      have hCm7 : PowerSeries.C (-7 : ℚ) = (-7 : ℚ⟦X⟧) := by rw [← hC7, ← map_neg]
      have hCm14 : PowerSeries.C (-14 : ℚ) = (-14 : ℚ⟦X⟧) := by rw [← hC14, ← map_neg]
      simp only [polyOfList_cons, polyOfList_nil, map_zero, map_one, mul_zero, add_zero, zero_add,
        pow_zero, mul_one, hCm7, hCm14, hC21]
      linear_combination hF7
    have hraw := tauPrev_mul_denom 0 (1 : ℚ)
      (uL := 1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X)
      (G := sec2_F7_F1 1) (D_next := 1) (N_next := sec2_F7_F1 1) (by simp) (mul_one _)
    rw [mul_one, mul_one] at hraw
    exact eq_of_mul_eq_of_constantCoeff_eq_one (by simp) hmul hraw
  rw [hstep, hankelDet_tauPrev_d0, one_pow, one_mul]

end

end Papers.arxiv_2502_21050
