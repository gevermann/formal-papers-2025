module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kittipong Subwattanachai, "Formulas for the
   Generalized Frobenius Number of Triangular Numbers", arXiv:2501.08602,
   https://arxiv.org/abs/2501.08602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08602.Sequences
public import Papers.arxiv_2501_08602.ShiftLemmas

/-!
# Introductory Examples and General Triple Extension

This module formalizes the concrete introductory two-variable Frobenius examples and the closing
general-triple extension of Kittipong Subwattanachai, *"Formulas for the Generalized Frobenius
Number of Triangular Numbers"* (`arXiv:2501.08602`).

For arbitrary positive integers $A_1, A_2, A_3 \in \mathbb{Z}_{> 0}$ satisfying
$\gcd(A_1, \gcd(A_2, A_3)) = 1$ and $A_2 \mid A_1$, the general-triple theorems identify
$\mathrm{g}(A_1, A_2, A_3; s)$ with $\mathrm{g}(A_2, A_3; x_s) + y_s A_1$ in two regimes of the
ratio $R = A_2 A_3 / A_1$:

- **Even regime**: $2 < R$ (and $R < 2 + 1 / K_s^{\mathrm{ev}}$ when $s \ge 3$, i.e.
  $K_s^{\mathrm{ev}} \ge 1$), using $(x_s^{\mathrm{even}}, y_s^{\mathrm{even}})$.
- **Odd regime**: for $s \ge 1$, $1/2 < R < K_s^{\mathrm{od}} / (2 K_s^{\mathrm{od}} - 1)$
  (note that at $s = 1$, $K_1^{\mathrm{od}} = 1$ gives $1/2 < R < 1$), using
  $(x_s^{\mathrm{odd}}, y_s^{\mathrm{odd}})$; at $s = 0$, the identity holds unconditionally.

## Main declarations

- `Papers.arxiv_2501_08602.genFrobenius_one_two_zero`,
  `Papers.arxiv_2501_08602.genFrobenius_seven_eleven_zero`,
  `Papers.arxiv_2501_08602.mem_coinRepresentableSet_seven_eleven_of_gt`: concrete
  introductory two-variable Frobenius evaluations and representability above `59`.
- `Papers.arxiv_2501_08602.denumerant_vecThree_even_remark`,
  `Papers.arxiv_2501_08602.genFrobenius_vecThree_even_remark`,
  `Papers.arxiv_2501_08602.genFrobenius_vecThree_even_remark_real`: denumerant and
  generalized Frobenius formulas in the even-regime general-triple extension (both in `kEvenParam`
  and `Int.floor (Real.sqrt _)` form).
- `Papers.arxiv_2501_08602.denumerant_vecThree_odd_remark`,
  `Papers.arxiv_2501_08602.genFrobenius_vecThree_odd_remark`,
  `Papers.arxiv_2501_08602.genFrobenius_vecThree_odd_remark_real`: denumerant and generalized
  Frobenius formulas in the odd-regime general-triple extension (both in `kOddParam` and
  `Int.floor (Real.sqrt _)` form).
- `Papers.arxiv_2501_08602.kEvenParam_two_eq_zero`,
  `Papers.arxiv_2501_08602.intFloor_sqrt_three_sub_one_eq_zero`,
  `Papers.arxiv_2501_08602.remark_even_two_vacuous_of_upper`,
  `Papers.arxiv_2501_08602.remark_even_two_five_witness`: formalization of the `s = 2` upper
  threshold boundary (`K_2^{ev} = 0`), vacuity of the literal upper bound in totalized arithmetic,
  and the positive intended-domain witness `(2, 2, 5)` at `s = 2`.

## Source correspondence

- `main.tex` (`arXiv:2501.08602`):
  - Section 1 (`\mathtt{g}(1,2) = -1`, `\mathtt{g}(7,11) = 59`, integers `n > 59`):
    `genFrobenius_one_two_zero`, `genFrobenius_seven_eleven_zero`,
    `mem_coinRepresentableSet_seven_eleven_of_gt` (while `\mathrm{d}(\mathtt{g}(A, s); A) = s`
    for `|A| = 2` is already proved in `Nat.denumerant_pair_genFrobenius`).
  - Closing Remark 12 (`A_1, A_2, A_3`, even and odd regimes):
    `denumerant_vecThree_even_remark`, `genFrobenius_vecThree_even_remark`,
    `genFrobenius_vecThree_even_remark_real`, `denumerant_vecThree_odd_remark`,
    `genFrobenius_vecThree_odd_remark`, `genFrobenius_vecThree_odd_remark_real`.
    GENERALIZES: extends the hypotheses from $A_1, A_2, A_3 > 1$ and $s \ge 1$ to all
    $A_1, A_2, A_3 > 0$ and $s \ge 0$ (with the $R$-bounds guarded by $s \ge 3$ / $s \ge 1$
    where needed).

## Formalization Notes

- In `main.tex` (Remark 12, `arXiv:2501.08602`), the even
  regime states the upper condition $A_2 A_3 / A_1 < 2 + 1 / K_s^{\mathrm{ev}}$ whenever
  $k \ge 1$, i.e. $s \ge 2$. However, at $s = 2$ ($k = 1, i = 0$),
  $K_2^{\mathrm{ev}} = \lfloor \sqrt{3} \rfloor - 1 = 0$ (`kEvenParam_two_eq_zero`,
  `intFloor_sqrt_three_sub_one_eq_zero`), so $1 / K_2^{\mathrm{ev}}$ divides by zero (and in
  totalized rational arithmetic, $2 < R < 2 + 1 / 0$ is vacuous,
  `remark_even_two_vacuous_of_upper`). The upper bound applies only for $s \ge 3$ (equivalently
  $K_s^{\mathrm{ev}} \ge 1$); at $s = 2$, $2 < A_2 A_3 / A_1$ alone suffices, as witnessed by
  $(A_1, A_2, A_3) = (2, 2, 5)$ (`remark_even_two_five_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2501_08602

/-! ### 1. Introductory two-variable examples -/

/-- The classical Frobenius number of `(1, 2)` is `-1`. -/
theorem genFrobenius_one_two_zero : Nat.genFrobenius ![1, 2] 0 = -1 := by
  rw [Nat.genFrobenius_pair (by decide) (by decide) (by decide) 0]
  norm_num

/-- The classical Frobenius number of `(7, 11)` is `59`. -/
theorem genFrobenius_seven_eleven_zero : Nat.genFrobenius ![7, 11] 0 = 59 := by
  rw [Nat.genFrobenius_pair (by decide) (by decide) (by decide) 0]
  norm_num

/-- Every integer strictly greater than `59` is representable as a non-negative integer linear
combination of `7` and `11`. -/
theorem mem_coinRepresentableSet_seven_eleven_of_gt {n : ℤ} (hn : 59 < n) :
    n ∈ Nat.coinRepresentableSet ![7, 11] := by
  have ha : ∀ i : Fin 2, 0 < ![7, 11] i := fun i ↦ by fin_cases i <;> decide
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hgcd : Finset.univ.gcd ![7, 11] = 1 := by
    rw [univ_gcd_vecTwo]
    decide
  rw [Nat.mem_coinRepresentableSet_iff_pos_denumerant ha]
  have hn' : Nat.genFrobenius ![7, 11] 0 < n := by rwa [genFrobenius_seven_eleven_zero]
  exact Nat.lt_denumerant_of_genFrobenius_lt hcard ha hgcd hn'

/-! ### 2. Private arithmetic and summation helpers for general triples -/

private noncomputable def gPair (A₂ A₃ m : ℕ) : ℤ :=
  Nat.genFrobenius ![A₂, A₃] m

private noncomputable def dPair (A₂ A₃ : ℕ) (z : ℤ) : ℕ :=
  Nat.denumerant ![A₂, A₃] z

private noncomputable def dTriple (A₁ A₂ A₃ : ℕ) (z : ℤ) : ℕ :=
  Nat.denumerant ![A₁, A₂, A₃] z

private lemma coprime_of_dvd_of_gcd_eq_one {A₁ A₂ A₃ : ℕ}
    (hgcd : Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1) (hdvd : A₂ ∣ A₁) : Nat.Coprime A₂ A₃ := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rw [← hgcd]
  exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left A₂ A₃) hdvd) (dvd_refl _)

private lemma gPair_ge_neg_one {A₂ A₃ : ℕ} (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (m : ℕ) : -1 ≤ gPair A₂ A₃ m := by
  rw [gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop]
  have ha2 : (1 : ℤ) ≤ A₂ := mod_cast hA₂
  have ha3 : (1 : ℤ) ≤ A₃ := mod_cast hA₃
  have hm0 : (0 : ℤ) ≤ (m : ℤ) * (A₂ : ℤ) * (A₃ : ℤ) := by positivity
  nlinarith

private lemma gPair_nonneg_of_two_le_mul {A₂ A₃ : ℕ} (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hmul : 2 ≤ A₂ * A₃) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ gPair A₂ A₃ m := by
  rw [gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop]
  have ha2 : (1 : ℤ) ≤ A₂ := mod_cast hA₂
  have ha3 : (1 : ℤ) ≤ A₃ := mod_cast hA₃
  have hmulz : (2 : ℤ) ≤ (A₂ : ℤ) * A₃ := mod_cast hmul
  have hm1 : (1 : ℤ) ≤ m := mod_cast hm
  nlinarith

private lemma gPair_diff_eq {A₂ A₃ : ℕ} (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (A₁ p q : ℕ) (y : ℤ) :
    gPair A₂ A₃ q + y * (A₁ : ℤ) - gPair A₂ A₃ p =
      ((q : ℤ) - p) * ((A₂ : ℤ) * A₃) + y * (A₁ : ℤ) := by
  rw [gPair, gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, Nat.genFrobenius_pair hA₂ hA₃ hcop]
  ring

private lemma dPair_eq_of_bounds {A₁ A₂ A₃ : ℕ} (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) {p q : ℕ} (hp : 0 < p) (y : ℤ)
    (hlo : 0 < ((q : ℤ) - ((p - 1 : ℕ) : ℤ)) * ((A₂ : ℤ) * A₃) + y * (A₁ : ℤ))
    (hhi : 0 ≤ ((p : ℤ) - q) * ((A₂ : ℤ) * A₃) - y * (A₁ : ℤ)) :
    dPair A₂ A₃ (gPair A₂ A₃ q + y * (A₁ : ℤ)) = p := by
  rw [dPair, gPair]
  refine (denumerant_pair_add_mul_eq_of_pos_iff hA₂ hA₃ hcop (Or.inl hdvd) hp q y).mpr ⟨?_, ?_⟩
  · have hdiff := gPair_diff_eq hA₂ hA₃ hcop A₁ (p - 1) q y
    change gPair A₂ A₃ (p - 1) < gPair A₂ A₃ q + y * (A₁ : ℤ)
    linarith
  · have hdiff := gPair_diff_eq hA₂ hA₃ hcop A₁ q p (-y)
    change gPair A₂ A₃ q + y * (A₁ : ℤ) ≤ gPair A₂ A₃ p
    linarith

private lemma dPair_even_bounds {A₁ A₂ A₃ : ℕ} (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) {p q : ℕ} (hp : 0 < p) (y : ℤ)
    (hlo : 0 < ((q : ℤ) - ((p - 1 : ℕ) : ℤ)) * ((A₂ : ℤ) * A₃ - 2 * A₁) +
      (2 * ((q : ℤ) - ((p - 1 : ℕ) : ℤ)) + y) * (A₁ : ℤ))
    (hhi : 0 ≤ ((p : ℤ) - q) * ((A₂ : ℤ) * A₃ - 2 * A₁) +
      (2 * ((p : ℤ) - q) - y) * (A₁ : ℤ)) :
    dPair A₂ A₃ (gPair A₂ A₃ q + y * (A₁ : ℤ)) = p := by
  refine dPair_eq_of_bounds hA₂ hA₃ hcop hdvd hp y ?_ ?_ <;> linarith

private lemma dPair_odd_bounds {A₁ A₂ A₃ : ℕ} (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) {p q : ℕ} (hp : 0 < p) (y : ℤ)
    (hlo : 0 < ((q : ℤ) - ((p - 1 : ℕ) : ℤ) + 2 * y) * ((A₂ : ℤ) * A₃) -
      y * (2 * ((A₂ : ℤ) * A₃) - A₁))
    (hhi : 0 ≤ ((p : ℤ) - q - 2 * y) * ((A₂ : ℤ) * A₃) +
      y * (2 * ((A₂ : ℤ) * A₃) - A₁)) :
    dPair A₂ A₃ (gPair A₂ A₃ q + y * (A₁ : ℤ)) = p := by
  refine dPair_eq_of_bounds hA₂ hA₃ hcop hdvd hp y ?_ ?_ <;> linarith

private lemma dPair_add_mul_eq_zero_of_le {A₁ A₂ A₃ : ℕ} (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (q : ℕ) {y y' : ℤ}
    (hle : gPair A₂ A₃ q + y * (A₁ : ℤ) ≤ gPair A₂ A₃ 0) (hy : y' ≤ y) :
    dPair A₂ A₃ (gPair A₂ A₃ q + y' * (A₁ : ℤ)) = 0 := by
  rw [gPair, gPair] at hle
  rw [dPair, gPair, denumerant_pair_add_mul_eq_zero_iff hA₂ hA₃ hcop (Or.inl hdvd)]
  have hA1 : (0 : ℤ) ≤ A₁ := Nat.cast_nonneg _
  nlinarith

private lemma dTriple_add_mul_step {A₁ A₂ A₃ : ℕ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hA₃ : 0 < A₃) (hcop : Nat.Coprime A₂ A₃) (x : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ x + (y : ℤ) * A₁) =
      dPair A₂ A₃ (gPair A₂ A₃ x + (y : ℤ) * A₁) +
        dTriple A₁ A₂ A₃ (gPair A₂ A₃ x + ((y - 1 : ℕ) : ℤ) * A₁) := by
  have hx : -1 ≤ gPair A₂ A₃ x := gPair_ge_neg_one hA₂ hA₃ hcop x
  have hA1z : (1 : ℤ) ≤ A₁ := mod_cast hA₁
  have hyz : (1 : ℤ) ≤ y := mod_cast hy
  have hm : 0 ≤ gPair A₂ A₃ x + (y : ℤ) * A₁ := by nlinarith
  have hrew : gPair A₂ A₃ x + (y : ℤ) * A₁ - A₁ =
      gPair A₂ A₃ x + ((y - 1 : ℕ) : ℤ) * A₁ := by
    have hcast : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
    rw [hcast]
    ring
  rw [dTriple, dPair, dTriple, denumerant_vecThree_step_eq hA₁ hA₂ hA₃ hm, hrew]

private lemma dTriple_add_mul_step_two {A₁ A₂ A₃ : ℕ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hA₃ : 0 < A₃) (hcop : Nat.Coprime A₂ A₃) (x : ℕ) {y : ℕ} (hy : 2 ≤ y) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ x + (y : ℤ) * A₁) =
      dPair A₂ A₃ (gPair A₂ A₃ x + (y : ℤ) * A₁) +
        dPair A₂ A₃ (gPair A₂ A₃ x + ((y - 1 : ℕ) : ℤ) * A₁) +
        dTriple A₁ A₂ A₃ (gPair A₂ A₃ x + ((y - 2 : ℕ) : ℤ) * A₁) := by
  have h1 := dTriple_add_mul_step hA₁ hA₂ hA₃ hcop x (by omega : 1 ≤ y)
  have h2 := dTriple_add_mul_step hA₁ hA₂ hA₃ hcop x (by omega : 1 ≤ y - 1)
  have hsub : y - 1 - 1 = y - 2 := by omega
  rw [hsub] at h2
  rw [h1, h2]
  ring

private lemma dTriple_gPair_eq_sum_Iic {A₁ A₂ A₃ : ℕ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hA₃ : 0 < A₃) (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (q J : ℕ)
    (hq0 : 0 ≤ gPair A₂ A₃ q) (hJ : (J : ℤ) * A₁ ≤ gPair A₂ A₃ q)
    (htail : gPair A₂ A₃ q - ((J + 1 : ℕ) : ℤ) * A₁ ≤ gPair A₂ A₃ 0) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ q) =
      q + ∑ j ∈ Finset.Icc 1 J, dPair A₂ A₃ (gPair A₂ A₃ q - (j : ℤ) * A₁) := by
  have hJ_le : J ≤ (gPair A₂ A₃ q).toNat / A₁ := by
    refine (Nat.le_div_iff_mul_le hA₁).mpr ?_
    exact_mod_cast (by rw [Int.toNat_of_nonneg hq0]; exact hJ :
      ((J * A₁ : ℕ) : ℤ) ≤ (gPair A₂ A₃ q).toNat)
  have hsub : Finset.Iic J ⊆ Finset.Iic ((gPair A₂ A₃ q).toNat / A₁) := by
    intro j hj
    rw [Finset.mem_Iic] at hj ⊢
    exact hj.trans hJ_le
  have hzero : ∀ j ∈ Finset.Iic ((gPair A₂ A₃ q).toNat / A₁), j ∉ Finset.Iic J →
      dPair A₂ A₃ (gPair A₂ A₃ q - (j : ℤ) * A₁) = 0 := by
    intro j _ hj_not
    rw [Finset.mem_Iic] at hj_not
    have hj_ge : J + 1 ≤ j := Nat.lt_of_not_ge hj_not
    have hrew : gPair A₂ A₃ q - (j : ℤ) * A₁ = gPair A₂ A₃ q + (-(j : ℤ)) * A₁ := by ring
    have htail' : gPair A₂ A₃ q + (-((J + 1 : ℕ) : ℤ)) * A₁ ≤ gPair A₂ A₃ 0 := by linarith
    rw [hrew]
    exact dPair_add_mul_eq_zero_of_le hA₂ hA₃ hcop hdvd q htail' (by omega)
  have hIic : Finset.Iic J = insert 0 (Finset.Icc 1 J) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [dTriple, denumerant_vecThree_eq_sum hA₁ hA₂ hA₃ hq0]
  change ∑ j ∈ Finset.Iic ((gPair A₂ A₃ q).toNat / A₁),
      dPair A₂ A₃ (gPair A₂ A₃ q - (j : ℤ) * A₁) = _
  rw [← Finset.sum_subset hsub hzero, hIic, Finset.sum_insert (by simp),
    Nat.cast_zero, zero_mul, sub_zero, dPair, gPair,
    Nat.denumerant_pair_genFrobenius hA₂ hA₃ hcop]

private lemma sum_Icc_two_mul (k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * k), f j =
      ∑ l ∈ Finset.range k, (f (2 * l + 1) + f (2 * l + 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 1), ih, Finset.sum_range_succ]
    ring

private lemma sum_range_two_mul_sub (k : ℕ) :
    k + ∑ l ∈ Finset.range k, (k - l + (k - l)) = k * (k + 1) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcongr : ∑ l ∈ Finset.range k, ((k + 1 - l) + (k + 1 - l)) =
        ∑ l ∈ Finset.range k, (k - l + (k - l) + 2) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      omega
    have h1 : k + 1 - k = 1 := by omega
    rw [Finset.sum_range_succ, h1, hcongr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    nlinarith

private lemma sum_Icc_odd_desc (k : ℕ) :
    2 * k + ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 1) = k * (k + 1) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcongr : ∑ l ∈ Finset.Icc 1 k, (2 * (k + 1) - 2 * l + 1) =
        ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 1 + 2) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      omega
    have hcard : (Finset.Icc 1 k).card = k := by simp
    have hsub : 2 * (k + 1) - 2 * (k + 1) + 1 = 1 := by omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), hcongr, Finset.sum_add_distrib,
      Finset.sum_const, hcard, smul_eq_mul, hsub]
    nlinarith

private lemma sum_Icc_even_desc (k : ℕ) :
    2 * k + 1 + ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 2) = k * (k + 1) + (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcongr : ∑ l ∈ Finset.Icc 1 k, (2 * (k + 1) - 2 * l + 2) =
        ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 2 + 2) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      omega
    have hcard : (Finset.Icc 1 k).card = k := by simp
    have hsub : 2 * (k + 1) - 2 * (k + 1) + 2 = 2 := by omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), hcongr, Finset.sum_add_distrib,
      Finset.sum_const, hcard, smul_eq_mul, hsub]
    nlinarith

/-! ### 3. Even-regime general-triple extension -/

private lemma int_even_lo_of_rat {A₁ A₂ A₃ : ℕ} (hA₁ : 0 < A₁)
    (h_lo : 2 < (A₂ * A₃ : ℚ) / A₁) : 2 * (A₁ : ℤ) < (A₂ : ℤ) * A₃ := by
  have hA1q : (0 : ℚ) < A₁ := Nat.cast_pos.mpr hA₁
  have hq : 2 * (A₁ : ℚ) < (A₂ : ℚ) * A₃ := (lt_div_iff₀ hA1q).mp h_lo
  exact_mod_cast hq

private lemma int_even_hi_of_rat {A₁ A₂ A₃ K : ℕ} (hA₁ : 0 < A₁) (hK : 1 ≤ K)
    (h_hi : (A₂ * A₃ : ℚ) / A₁ < 2 + 1 / (K : ℚ)) :
    (K : ℤ) * ((A₂ : ℤ) * A₃ - 2 * A₁) < (A₁ : ℤ) := by
  have hA1q : (0 : ℚ) < A₁ := Nat.cast_pos.mpr hA₁
  have hKq : (0 : ℚ) < K := Nat.cast_pos.mpr (by omega)
  have h1 : (A₂ * A₃ : ℚ) < (2 + 1 / (K : ℚ)) * A₁ := (div_lt_iff₀ hA1q).mp h_hi
  have h2 : (K : ℚ) * (A₂ * A₃ : ℚ) < (K : ℚ) * ((2 + 1 / (K : ℚ)) * A₁) :=
    mul_lt_mul_of_pos_left h1 hKq
  have h3 : (K : ℚ) * ((2 + 1 / (K : ℚ)) * A₁) = (2 * (K : ℚ) + 1) * A₁ := by
    field_simp [hKq.ne']
  rw [h3] at h2
  have hz : (K : ℤ) * ((A₂ : ℤ) * A₃) < (2 * (K : ℤ) + 1) * A₁ := by exact_mod_cast h2
  linarith

private def evenOK (A₁ A₂ A₃ s : ℕ) : Prop :=
  2 * (A₁ : ℤ) < (A₂ : ℤ) * A₃ ∧
    (3 ≤ s → (kEvenParam s : ℤ) * ((A₂ : ℤ) * A₃ - 2 * A₁) < (A₁ : ℤ))

private lemma dTriple_even_mid_case {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (K : ℕ) (hK : 1 ≤ K)
    (hlo : 2 * (A₁ : ℤ) < (A₂ : ℤ) * A₃)
    (hhi : (K : ℤ) * ((A₂ : ℤ) * A₃ - 2 * A₁) < (A₁ : ℤ)) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ K) = K * (K + 1) + K := by
  have hmul : 2 ≤ A₂ * A₃ := by
    have : 2 * (A₁ : ℤ) + 1 ≤ (A₂ : ℤ) * A₃ := by omega
    have h1 : (1 : ℤ) ≤ A₁ := mod_cast hA₁
    exact_mod_cast (by linarith : (2 : ℤ) ≤ (A₂ : ℤ) * A₃)
  have hK0 : 0 ≤ gPair A₂ A₃ K := gPair_nonneg_of_two_le_mul hA₂ hA₃ hcop hmul hK
  have ha2 : (1 : ℤ) ≤ A₂ := mod_cast hA₂
  have ha3 : (1 : ℤ) ≤ A₃ := mod_cast hA₃
  have hprod : (0 : ℤ) ≤ ((A₂ : ℤ) - 1) * ((A₃ : ℤ) - 1) := by positivity
  have hJ : ((2 * K : ℕ) : ℤ) * A₁ ≤ gPair A₂ A₃ K := by
    rw [gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop]
    push_cast
    have hK1 : (1 : ℤ) ≤ K := mod_cast hK
    nlinarith
  have htail : gPair A₂ A₃ K - ((2 * K + 1 : ℕ) : ℤ) * A₁ ≤ gPair A₂ A₃ 0 := by
    rw [gPair, gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, Nat.genFrobenius_pair hA₂ hA₃ hcop]
    push_cast
    linarith
  rw [dTriple_gPair_eq_sum_Iic hA₁ hA₂ hA₃ hcop hdvd K (2 * K) hK0 hJ htail, sum_Icc_two_mul]
  set δ : ℤ := (A₂ : ℤ) * A₃ - 2 * A₁
  have hδ_pos : 0 < δ := by dsimp [δ]; omega
  have hcongr : ∑ l ∈ Finset.range K,
      (dPair A₂ A₃ (gPair A₂ A₃ K - ((2 * l + 1 : ℕ) : ℤ) * A₁) +
        dPair A₂ A₃ (gPair A₂ A₃ K - ((2 * l + 2 : ℕ) : ℤ) * A₁)) =
      ∑ l ∈ Finset.range K, (K - l + (K - l)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have hsub1 : gPair A₂ A₃ K - ((2 * l + 1 : ℕ) : ℤ) * A₁ =
        gPair A₂ A₃ K + (-((2 * l + 1 : ℕ) : ℤ)) * A₁ := by ring
    have hsub2 : gPair A₂ A₃ K - ((2 * l + 2 : ℕ) : ℤ) * A₁ =
        gPair A₂ A₃ K + (-((2 * l + 2 : ℕ) : ℤ)) * A₁ := by ring
    rw [hsub1, hsub2]
    have hbound_l : (l : ℤ) * δ < (A₁ : ℤ) :=
      (mul_le_mul_of_nonneg_right (by omega : (l : ℤ) ≤ K) hδ_pos.le).trans_lt hhi
    have hA1z : (0 : ℤ) < A₁ := mod_cast hA₁
    have h1 := dPair_even_bounds hA₂ hA₃ hcop hdvd (p := K - l) (q := K) (by omega)
      (-((2 * l + 1 : ℕ) : ℤ))
      (by have hc : (K : ℤ) - ((K - l - 1 : ℕ) : ℤ) = (l : ℤ) + 1 := by omega
          rw [hc, show 2 * ((l : ℤ) + 1) + (-((2 * l + 1 : ℕ) : ℤ)) = 1 by omega]
          change 0 < ((l : ℤ) + 1) * δ + 1 * (A₁ : ℤ)
          have hl0 : 0 ≤ ((l : ℤ) + 1) * δ := mul_nonneg (by omega) hδ_pos.le
          linarith only [hl0, hA1z])
      (by have hc : ((K - l : ℕ) : ℤ) - K = -(l : ℤ) := by omega
          rw [hc, show 2 * (-(l : ℤ)) - (-((2 * l + 1 : ℕ) : ℤ)) = 1 by omega]
          change 0 ≤ (-(l : ℤ)) * δ + 1 * (A₁ : ℤ)
          linarith only [hbound_l])
    have h2 := dPair_even_bounds hA₂ hA₃ hcop hdvd (p := K - l) (q := K) (by omega)
      (-((2 * l + 2 : ℕ) : ℤ))
      (by have hc : (K : ℤ) - ((K - l - 1 : ℕ) : ℤ) = (l : ℤ) + 1 := by omega
          rw [hc, show 2 * ((l : ℤ) + 1) + (-((2 * l + 2 : ℕ) : ℤ)) = 0 by omega]
          change 0 < ((l : ℤ) + 1) * δ + 0 * (A₁ : ℤ)
          nlinarith only [hδ_pos, Nat.cast_nonneg (α := ℤ) l])
      (by have hc : ((K - l : ℕ) : ℤ) - K = -(l : ℤ) := by omega
          rw [hc, show 2 * (-(l : ℤ)) - (-((2 * l + 2 : ℕ) : ℤ)) = 2 by omega]
          change 0 ≤ (-(l : ℤ)) * δ + 2 * (A₁ : ℤ)
          linarith only [hbound_l, hA1z])
    rw [h1, h2]
  rw [hcongr, sum_range_two_mul_sub]

private lemma dTriple_even_block_base {A₁ A₂ A₃ i : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (hi : i ≤ 1)
    (hok : evenOK A₁ A₂ A₃ i) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ (xEven i) + (yEven i : ℤ) * A₁) = i := by
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · simp only [xEven_zero, yEven_zero, Nat.cast_zero, zero_mul, add_zero]
    rcases lt_or_ge (gPair A₂ A₃ 0) 0 with hneg | hnonneg
    · exact Nat.denumerant_of_neg _ hneg
    · rw [dTriple, denumerant_vecThree_eq_sum hA₁ hA₂ hA₃ hnonneg]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hrew : gPair A₂ A₃ 0 - (j : ℤ) * A₁ = gPair A₂ A₃ 0 + (-(j : ℤ)) * A₁ := by ring
      change dPair A₂ A₃ (gPair A₂ A₃ 0 - (j : ℤ) * A₁) = 0
      rw [hrew]
      exact dPair_add_mul_eq_zero_of_le hA₂ hA₃ hcop hdvd 0 (y := 0) (by simp) (by omega)
  · have hx1 : xEven 1 = 0 := by
      simpa using xEven_add_block_eq (k := 0) (i := 1) (by decide)
    have hy1 : yEven 1 = 1 := by
      simpa using yEven_add_block_eq (k := 0) (i := 1) (by decide)
    rw [hx1, hy1, dTriple_add_mul_step hA₁ hA₂ hA₃ hcop 0 le_rfl,
      Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have hbase0 : dTriple A₁ A₂ A₃ (gPair A₂ A₃ 0) = 0 := by
      rcases lt_or_ge (gPair A₂ A₃ 0) 0 with hneg | hnonneg
      · exact Nat.denumerant_of_neg _ hneg
      · rw [dTriple, denumerant_vecThree_eq_sum hA₁ hA₂ hA₃ hnonneg]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hrew : gPair A₂ A₃ 0 - (j : ℤ) * A₁ = gPair A₂ A₃ 0 + (-(j : ℤ)) * A₁ := by ring
        change dPair A₂ A₃ (gPair A₂ A₃ 0 - (j : ℤ) * A₁) = 0
        rw [hrew]
        exact dPair_add_mul_eq_zero_of_le hA₂ hA₃ hcop hdvd 0 (y := 0) (by simp) (by omega)
    have hlo := hok.1
    have hd2 : dPair A₂ A₃ (gPair A₂ A₃ 0 + ((1 : ℕ) : ℤ) * A₁) = 1 :=
      dPair_eq_of_bounds hA₂ hA₃ hcop hdvd (p := 1) (q := 0) (by decide) 1
        (by push_cast; omega) (by push_cast; omega)
    rw [hd2, hbase0]

private lemma dTriple_even_block_succ {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) {k : ℕ}
    (ih : ∀ i ≤ 2 * k + 1, evenOK A₁ A₂ A₃ (k * (k + 1) + i) →
      dTriple A₁ A₂ A₃
          (gPair A₂ A₃ (xEven (k * (k + 1) + i)) +
            (yEven (k * (k + 1) + i) : ℤ) * A₁) =
        k * (k + 1) + i)
    {i : ℕ} (hi : i ≤ 2 * (k + 1) + 1) (hok : evenOK A₁ A₂ A₃ ((k + 1) * (k + 2) + i)) :
    dTriple A₁ A₂ A₃
        (gPair A₂ A₃ (xEven ((k + 1) * (k + 2) + i)) +
          (yEven ((k + 1) * (k + 2) + i) : ℤ) * A₁) =
      (k + 1) * (k + 2) + i := by
  have hkk : (k + 1) * (k + 2) = (k + 1) * ((k + 1) + 1) := rfl
  rw [hkk] at hok ⊢
  have hlo := hok.1
  have hA1z : (0 : ℤ) < A₁ := mod_cast hA₁
  set δ : ℤ := (A₂ : ℤ) * A₃ - 2 * A₁
  have hδ_pos : 0 < δ := by dsimp [δ]; omega
  rw [xEven_add_block_eq hi, yEven_add_block_eq hi]
  by_cases hik : i < k + 1
  · have hik_le : i ≤ k + 1 := hik.le
    rw [ite_eq_left hik_le, ite_eq_left hik_le]
    have hlt_k : ((k - i : ℕ) : ℤ) * δ < (A₁ : ℤ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hi0 : i = 0 := by omega
        subst hi0
        simpa using hA₁
      · have hs3 : 3 ≤ (k + 1) * ((k + 1) + 1) + i := by nlinarith only [hkpos]
        have hhi := hok.2 hs3
        rw [kEvenParam_add_block_eq hi, ite_eq_left hik, Nat.add_sub_cancel] at hhi
        change (k : ℤ) * δ < (A₁ : ℤ) at hhi
        exact (mul_le_mul_of_nonneg_right (by omega : ((k - i : ℕ) : ℤ) ≤ k)
          hδ_pos.le).trans_lt hhi
    have hstep := dTriple_add_mul_step_two hA₁ hA₂ hA₃ hcop i (by omega : 2 ≤ 2 * (k + 1 - i))
    have hrew1 : ((2 * (k + 1 - i) - 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) - 2 * i - 1 := by omega
    have hrew2 : 2 * (k + 1 - i) - 2 = 2 * (k - i) := by omega
    rw [hrew2] at hstep
    have h1 := dPair_even_bounds hA₂ hA₃ hcop hdvd (p := k + 1) (q := i) (by omega)
      (2 * (k + 1 - i) : ℕ)
      (by have hc : (i : ℤ) - ((k + 1 - 1 : ℕ) : ℤ) = -((k - i : ℕ) : ℤ) := by omega
          rw [hc, show 2 * (-((k - i : ℕ) : ℤ)) + ((2 * (k + 1 - i) : ℕ) : ℤ) = 2 by omega]
          change 0 < (-((k - i : ℕ) : ℤ)) * δ + 2 * (A₁ : ℤ)
          linarith only [hlt_k, hA1z])
      (by have hc : ((k + 1 : ℕ) : ℤ) - i = ((k + 1 - i : ℕ) : ℤ) := by omega
          rw [hc, show 2 * ((k + 1 - i : ℕ) : ℤ) - ((2 * (k + 1 - i) : ℕ) : ℤ) = 0 by omega]
          change 0 ≤ ((k + 1 - i : ℕ) : ℤ) * δ + 0 * (A₁ : ℤ)
          nlinarith only [hδ_pos, Nat.cast_nonneg (α := ℤ) (k + 1 - i)])
    have h2 := dPair_even_bounds hA₂ hA₃ hcop hdvd (p := k + 1) (q := i) (by omega)
      (2 * ((k + 1 : ℕ) : ℤ) - 2 * i - 1)
      (by have hc : (i : ℤ) - ((k + 1 - 1 : ℕ) : ℤ) = -((k - i : ℕ) : ℤ) := by omega
          rw [hc, show 2 * (-((k - i : ℕ) : ℤ)) +
              (2 * ((k + 1 : ℕ) : ℤ) - 2 * i - 1) = 1 by omega]
          change 0 < (-((k - i : ℕ) : ℤ)) * δ + 1 * (A₁ : ℤ)
          linarith only [hlt_k])
      (by have hc : ((k + 1 : ℕ) : ℤ) - i = ((k + 1 - i : ℕ) : ℤ) := by omega
          rw [hc, show 2 * ((k + 1 - i : ℕ) : ℤ) -
              (2 * ((k + 1 : ℕ) : ℤ) - 2 * i - 1) = 1 by omega]
          change 0 ≤ ((k + 1 - i : ℕ) : ℤ) * δ + 1 * (A₁ : ℤ)
          have hnn : 0 ≤ ((k + 1 - i : ℕ) : ℤ) * δ :=
            mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
          linarith only [hnn, hA1z])
    have hv_ok : evenOK A₁ A₂ A₃ (k * (k + 1) + i) := by
      refine ⟨hlo, fun hs3 ↦ ?_⟩
      have hs3_big : 3 ≤ (k + 1) * ((k + 1) + 1) + i := by
        have hk1 : 1 ≤ k + 1 := by omega
        nlinarith only [hs3, hk1]
      have hhi := hok.2 hs3_big
      rw [kEvenParam_add_block_eq hi, ite_eq_left hik, Nat.add_sub_cancel] at hhi
      rw [kEvenParam_add_block_eq (by omega : i ≤ 2 * k + 1)]
      have hle_k : (if i < k then k - 1 else k) ≤ k := by split_ifs <;> omega
      have hle_kz : ((if i < k then k - 1 else k : ℕ) : ℤ) ≤ k := by exact_mod_cast hle_k
      change ((if i < k then k - 1 else k : ℕ) : ℤ) * δ < (A₁ : ℤ)
      change (k : ℤ) * δ < (A₁ : ℤ) at hhi
      exact (mul_le_mul_of_nonneg_right hle_kz hδ_pos.le).trans_lt hhi
    have hih := ih i (by omega) hv_ok
    simp only [xEven_add_block_eq (by omega : i ≤ 2 * k + 1),
      yEven_add_block_eq (by omega : i ≤ 2 * k + 1), show i ≤ k by omega, ↓reduceIte] at hih
    rw [hstep, hrew1, h1, h2, hih]
    ring
  · have hge : k + 1 ≤ i := Nat.not_lt.mp hik
    have hs3 : 3 ≤ (k + 1) * ((k + 1) + 1) + i := by nlinarith only [hge]
    have hhi := hok.2 hs3
    rw [kEvenParam_add_block_eq hi, ite_eq_right hik] at hhi
    change ((k + 1 : ℕ) : ℤ) * δ < (A₁ : ℤ) at hhi
    rcases eq_or_lt_of_le hge with rfl | hgt
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, add_zero]
      exact dTriple_even_mid_case hA₁ hA₂ hA₃ hcop hdvd (k + 1) (by omega) hlo hhi
    · have hnot_le : ¬ (i ≤ k + 1) := by omega
      rw [ite_eq_right hnot_le, ite_eq_right hnot_le]
      rcases lt_or_eq_of_le hi with hlt_top | rfl
      · have hstep := dTriple_add_mul_step_two hA₁ hA₂ hA₃ hcop (i - (k + 1) - 1)
          (by omega : 2 ≤ 4 * (k + 1) + 3 - 2 * i)
        have hrew1 : ((4 * (k + 1) + 3 - 2 * i - 1 : ℕ) : ℤ) =
            4 * ((k + 1 : ℕ) : ℤ) - 2 * i + 2 := by omega
        have hrew2 : 4 * (k + 1) + 3 - 2 * i - 2 = 4 * k + 3 - 2 * (i - 1) := by omega
        rw [hrew2] at hstep
        have hlt_a : ((2 * (k + 1) + 1 - i : ℕ) : ℤ) * δ < (A₁ : ℤ) :=
          (mul_le_mul_of_nonneg_right
            (by omega : ((2 * (k + 1) + 1 - i : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ))
            hδ_pos.le).trans_lt hhi
        have hlt_b : ((2 * (k + 1) - i : ℕ) : ℤ) * δ < (A₁ : ℤ) :=
          (mul_le_mul_of_nonneg_right
            (by omega : ((2 * (k + 1) - i : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ))
            hδ_pos.le).trans_lt hhi
        have h1 := dPair_even_bounds hA₂ hA₃ hcop hdvd (p := k + 2) (q := i - (k + 1) - 1)
          (by omega) (4 * (k + 1) + 3 - 2 * i : ℕ)
          (by have hc : ((i - (k + 1) - 1 : ℕ) : ℤ) - ((k + 2 - 1 : ℕ) : ℤ) =
                -((2 * (k + 1) + 1 - i : ℕ) : ℤ) := by omega
              rw [hc, show 2 * (-((2 * (k + 1) + 1 - i : ℕ) : ℤ)) +
                ((4 * (k + 1) + 3 - 2 * i : ℕ) : ℤ) = 1 by omega]
              change 0 < (-((2 * (k + 1) + 1 - i : ℕ) : ℤ)) * δ + 1 * (A₁ : ℤ)
              linarith only [hlt_a])
          (by have hc : ((k + 2 : ℕ) : ℤ) - ((i - (k + 1) - 1 : ℕ) : ℤ) =
                ((2 * (k + 1) + 2 - i : ℕ) : ℤ) := by omega
              rw [hc, show 2 * ((2 * (k + 1) + 2 - i : ℕ) : ℤ) -
                ((4 * (k + 1) + 3 - 2 * i : ℕ) : ℤ) = 1 by omega]
              change 0 ≤ ((2 * (k + 1) + 2 - i : ℕ) : ℤ) * δ + 1 * (A₁ : ℤ)
              have hnn : 0 ≤ ((2 * (k + 1) + 2 - i : ℕ) : ℤ) * δ :=
                mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
              linarith only [hnn, hA1z])
        have h2 := dPair_even_bounds hA₂ hA₃ hcop hdvd (p := k + 1) (q := i - (k + 1) - 1)
          (by omega) (4 * ((k + 1 : ℕ) : ℤ) - 2 * i + 2)
          (by have hc : ((i - (k + 1) - 1 : ℕ) : ℤ) - ((k + 1 - 1 : ℕ) : ℤ) =
                -((2 * (k + 1) - i : ℕ) : ℤ) := by omega
              rw [hc, show 2 * (-((2 * (k + 1) - i : ℕ) : ℤ)) +
                (4 * ((k + 1 : ℕ) : ℤ) - 2 * i + 2) = 2 by omega]
              change 0 < (-((2 * (k + 1) - i : ℕ) : ℤ)) * δ + 2 * (A₁ : ℤ)
              linarith only [hlt_b, hA1z])
          (by have hc : ((k + 1 : ℕ) : ℤ) - ((i - (k + 1) - 1 : ℕ) : ℤ) =
                ((2 * (k + 1) + 1 - i : ℕ) : ℤ) := by omega
              rw [hc, show 2 * ((2 * (k + 1) + 1 - i : ℕ) : ℤ) -
                (4 * ((k + 1 : ℕ) : ℤ) - 2 * i + 2) = 0 by omega]
              change 0 ≤ ((2 * (k + 1) + 1 - i : ℕ) : ℤ) * δ + 0 * (A₁ : ℤ)
              nlinarith only [hδ_pos, Nat.cast_nonneg (α := ℤ) (2 * (k + 1) + 1 - i)])
        have hv_ok : evenOK A₁ A₂ A₃ (k * (k + 1) + (i - 1)) := by
          refine ⟨hlo, fun _ ↦ ?_⟩
          rw [kEvenParam_add_block_eq (by omega : i - 1 ≤ 2 * k + 1)]
          have hle_k : (if i - 1 < k then k - 1 else k) ≤ k + 1 := by split_ifs <;> omega
          have hle_kz : ((if i - 1 < k then k - 1 else k : ℕ) : ℤ) ≤ (k + 1 : ℕ) := by
            exact_mod_cast hle_k
          change ((if i - 1 < k then k - 1 else k : ℕ) : ℤ) * δ < (A₁ : ℤ)
          exact (mul_le_mul_of_nonneg_right hle_kz hδ_pos.le).trans_lt hhi
        have hih := ih (i - 1) (by omega) hv_ok
        have hnot_le' : ¬ (i - 1 ≤ k) := by omega
        have hsub_eq : i - 1 - k - 1 = i - (k + 1) - 1 := by omega
        simp only [xEven_add_block_eq (by omega : i - 1 ≤ 2 * k + 1),
          yEven_add_block_eq (by omega : i - 1 ≤ 2 * k + 1), hnot_le', ↓reduceIte, hsub_eq]
          at hih
        rw [hstep, hrew1, h1, h2, hih]
        zify [show 1 ≤ i by omega]
        ring
      · have hsub1 : 2 * (k + 1) + 1 - (k + 1) - 1 = k + 1 := by omega
        have hsub2 : 4 * (k + 1) + 3 - 2 * (2 * (k + 1) + 1) = 1 := by omega
        rw [hsub1, hsub2, dTriple_add_mul_step hA₁ hA₂ hA₃ hcop (k + 1) le_rfl,
          Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        have h1 : dPair A₂ A₃ (gPair A₂ A₃ (k + 1) + ((1 : ℕ) : ℤ) * A₁) = k + 2 :=
          dPair_even_bounds hA₂ hA₃ hcop hdvd (p := k + 2) (q := k + 1) (by omega) 1
            (by have hc : ((k + 1 : ℕ) : ℤ) - ((k + 2 - 1 : ℕ) : ℤ) = 0 := by omega
                rw [hc]; norm_num; exact hA₁)
            (by have hc : ((k + 2 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = 1 := by omega
                rw [hc]; change 0 ≤ 1 * δ + (2 * 1 - 1) * (A₁ : ℤ); linarith)
        rw [h1, dTriple_even_mid_case hA₁ hA₂ hA₃ hcop hdvd (k + 1) (by omega) hlo hhi]
        ring

private lemma dTriple_even_block_eval {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (k : ℕ) :
    ∀ i ≤ 2 * k + 1, evenOK A₁ A₂ A₃ (k * (k + 1) + i) →
      dTriple A₁ A₂ A₃
          (gPair A₂ A₃ (xEven (k * (k + 1) + i)) +
            (yEven (k * (k + 1) + i) : ℤ) * A₁) =
        k * (k + 1) + i := by
  induction k with
  | zero =>
    intro i hi hok
    rw [Nat.zero_mul, Nat.zero_add] at hok ⊢
    exact dTriple_even_block_base hA₁ hA₂ hA₃ hcop hdvd hi hok
  | succ k ih =>
    intro i hi hok
    exact dTriple_even_block_succ hA₁ hA₂ hA₃ hcop hdvd ih hi hok

/-- Denumerant evaluation in the even-regime general-triple extension: for positive `A₁, A₂, A₃`
with `Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1`, `A₂ ∣ A₁`, `2 < A₂ * A₃ / A₁`, and
`A₂ * A₃ / A₁ < 2 + 1 / kEvenParam s` when `3 ≤ s`, the 3-variable denumerant at
`g(A₂, A₃; xEven s) + yEven s * A₁` equals `s`. -/
theorem denumerant_vecThree_even_remark {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hgcd : Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1) (hdvd : A₂ ∣ A₁) (s : ℕ)
    (h_lo : 2 < (A₂ * A₃ : ℚ) / A₁)
    (h_hi : 3 ≤ s → (A₂ * A₃ : ℚ) / A₁ < 2 + 1 / (kEvenParam s : ℚ)) :
    Nat.denumerant ![A₁, A₂, A₃]
        (Nat.genFrobenius ![A₂, A₃] (xEven s) + (yEven s : ℤ) * A₁) = s := by
  have hcop := coprime_of_dvd_of_gcd_eq_one hgcd hdvd
  have hok : evenOK A₁ A₂ A₃ s := by
    refine ⟨int_even_lo_of_rat hA₁ h_lo, fun hs3 ↦ ?_⟩
    have hK : 1 ≤ kEvenParam s := by
      rw [kEvenParam_def]
      have hsq : 2 ≤ Nat.sqrt (s + 1) := Nat.le_sqrt.mpr (by omega)
      omega
    exact int_even_hi_of_rat hA₁ hK (h_hi hs3)
  have h := dTriple_even_block_eval hA₁ hA₂ hA₃ hcop hdvd (blockIdx s) (blockRem s)
    (blockRem_le s) (by rwa [blockIdx_add_blockRem])
  rwa [blockIdx_add_blockRem] at h

/-- General-triple generalized Frobenius formula in the even regime: for positive `A₁, A₂, A₃`
with `Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1`, `A₂ ∣ A₁`, `2 < A₂ * A₃ / A₁`, and
`A₂ * A₃ / A₁ < 2 + 1 / kEvenParam s` when `3 ≤ s`, we have
`Nat.genFrobenius ![A₁, A₂, A₃] s = Nat.genFrobenius ![A₂, A₃] (xEven s) + yEven s * A₁`. -/
theorem genFrobenius_vecThree_even_remark {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hgcd : Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1) (hdvd : A₂ ∣ A₁) (s : ℕ)
    (h_lo : 2 < (A₂ * A₃ : ℚ) / A₁)
    (h_hi : 3 ≤ s → (A₂ * A₃ : ℚ) / A₁ < 2 + 1 / (kEvenParam s : ℚ)) :
    Nat.genFrobenius ![A₁, A₂, A₃] s =
      Nat.genFrobenius ![A₂, A₃] (xEven s) + (yEven s : ℤ) * A₁ :=
  genFrobenius_vecThree_eq_of_denumerant_eq hA₁ hA₂ hA₃
    (coprime_of_dvd_of_gcd_eq_one hgcd hdvd) hdvd (xEven s) (yEven s) s
    (denumerant_vecThree_even_remark hA₁ hA₂ hA₃ hgcd hdvd s h_lo h_hi)

/-- Real floor-square-root formulation of `genFrobenius_vecThree_even_remark`, writing the
threshold constant directly as `Int.floor (Real.sqrt ((s : ℝ) + 1)) - 1`. -/
theorem genFrobenius_vecThree_even_remark_real {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hgcd : Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1) (hdvd : A₂ ∣ A₁) (s : ℕ)
    (h_lo : 2 < (A₂ * A₃ : ℚ) / A₁)
    (h_hi : 3 ≤ s → (A₂ * A₃ : ℚ) / A₁ <
      2 + 1 / ((Int.floor (Real.sqrt ((s : ℝ) + 1)) - 1 : ℤ) : ℚ)) :
    Nat.genFrobenius ![A₁, A₂, A₃] s =
      Nat.genFrobenius ![A₂, A₃] (xEven s) + (yEven s : ℤ) * A₁ := by
  refine genFrobenius_vecThree_even_remark hA₁ hA₂ hA₃ hgcd hdvd s h_lo fun hs3 ↦ ?_
  have hK := h_hi hs3
  rwa [intFloor_sqrt_add_one_sub_one s, Int.cast_natCast] at hK

/-! ### 4. Odd-regime general-triple extension -/

private lemma int_odd_lo_of_rat {A₁ A₂ A₃ : ℕ} (hA₁ : 0 < A₁)
    (h_lo : (1 / 2 : ℚ) < (A₂ * A₃ : ℚ) / A₁) : (A₁ : ℤ) < 2 * ((A₂ : ℤ) * A₃) := by
  have hA1q : (0 : ℚ) < A₁ := Nat.cast_pos.mpr hA₁
  have hq : (1 / 2 : ℚ) * A₁ < (A₂ : ℚ) * A₃ := (lt_div_iff₀ hA1q).mp h_lo
  have hq2 : (A₁ : ℚ) < 2 * ((A₂ : ℚ) * A₃) := by linarith
  exact_mod_cast hq2

private lemma int_odd_hi_of_rat {A₁ A₂ A₃ M : ℕ} (hA₁ : 0 < A₁) (hM : 1 ≤ M)
    (h_hi : (A₂ * A₃ : ℚ) / A₁ < (M : ℚ) / (2 * (M : ℚ) - 1)) :
    (M : ℤ) * (2 * ((A₂ : ℤ) * A₃) - A₁) < (A₂ : ℤ) * A₃ := by
  have hA1q : (0 : ℚ) < A₁ := Nat.cast_pos.mpr hA₁
  have hMq : (1 : ℚ) ≤ M := Nat.one_le_cast.mpr hM
  have hden : (0 : ℚ) < 2 * (M : ℚ) - 1 := by linarith
  have h1 : (A₂ * A₃ : ℚ) < ((M : ℚ) / (2 * (M : ℚ) - 1)) * A₁ := (div_lt_iff₀ hA1q).mp h_hi
  have h2 : (2 * (M : ℚ) - 1) * (A₂ * A₃ : ℚ) <
      (2 * (M : ℚ) - 1) * (((M : ℚ) / (2 * (M : ℚ) - 1)) * A₁) :=
    mul_lt_mul_of_pos_left h1 hden
  have h3 : (2 * (M : ℚ) - 1) * (((M : ℚ) / (2 * (M : ℚ) - 1)) * A₁) = (M : ℚ) * A₁ := by
    field_simp [hden.ne']
  rw [h3] at h2
  have hz : (2 * (M : ℤ) - 1) * ((A₂ : ℤ) * A₃) < (M : ℤ) * A₁ := by exact_mod_cast h2
  linarith

private def oddOK (A₁ A₂ A₃ s : ℕ) : Prop :=
  (1 ≤ s → (A₁ : ℤ) < 2 * ((A₂ : ℤ) * A₃)) ∧
    (1 ≤ s → (kOddParam s : ℤ) * (2 * ((A₂ : ℤ) * A₃) - A₁) < (A₂ : ℤ) * A₃)

private lemma dTriple_odd_mid_case {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (M : ℕ) (hM : 1 ≤ M)
    (hlo : (A₁ : ℤ) < 2 * ((A₂ : ℤ) * A₃))
    (hhi : (M : ℤ) * (2 * ((A₂ : ℤ) * A₃) - A₁) < (A₂ : ℤ) * A₃) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ (2 * M)) = M * (M + 1) + M := by
  set α : ℤ := (A₂ : ℤ) * A₃
  set δ : ℤ := 2 * α - A₁
  have hδ_pos : 1 ≤ δ := by dsimp [δ, α]; omega
  have hM1 : (1 : ℤ) ≤ M := mod_cast hM
  have hlt_A1 : α < A₁ := by nlinarith
  have ha2 : (1 : ℤ) ≤ A₂ := mod_cast hA₂
  have ha3 : (1 : ℤ) ≤ A₃ := mod_cast hA₃
  have hprod : (0 : ℤ) ≤ ((A₂ : ℤ) - 1) * ((A₃ : ℤ) - 1) := by positivity
  have hM0 : 0 ≤ gPair A₂ A₃ (2 * M) := by
    rw [gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, mul_assoc]
    change 0 ≤ (((2 * M : ℕ) : ℤ) + 1) * α - A₂ - A₃
    push_cast
    nlinarith
  have hJ : (M : ℤ) * A₁ ≤ gPair A₂ A₃ (2 * M) := by
    rw [gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, mul_assoc]
    change (M : ℤ) * A₁ ≤ (((2 * M : ℕ) : ℤ) + 1) * α - A₂ - A₃
    push_cast
    nlinarith
  have htail : gPair A₂ A₃ (2 * M) - ((M + 1 : ℕ) : ℤ) * A₁ ≤ gPair A₂ A₃ 0 := by
    rw [gPair, gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, Nat.genFrobenius_pair hA₂ hA₃ hcop,
      mul_assoc, mul_assoc]
    simp only [Nat.cast_zero, zero_add, one_mul]
    change (((2 * M : ℕ) : ℤ) + 1) * α - A₂ - A₃ - ((M + 1 : ℕ) : ℤ) * A₁ ≤ α - A₂ - A₃
    push_cast
    linarith
  rw [dTriple_gPair_eq_sum_Iic hA₁ hA₂ hA₃ hcop hdvd (2 * M) M hM0 hJ htail]
  have hcongr : ∑ l ∈ Finset.Icc 1 M,
      dPair A₂ A₃ (gPair A₂ A₃ (2 * M) - (l : ℤ) * A₁) =
      ∑ l ∈ Finset.Icc 1 M, (2 * M - 2 * l + 1) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hsub : gPair A₂ A₃ (2 * M) - (l : ℤ) * A₁ =
        gPair A₂ A₃ (2 * M) + (-(l : ℤ)) * A₁ := by ring
    rw [hsub]
    have hbound_l : (l : ℤ) * δ < α := by
      have hlM : (l : ℤ) ≤ M := by omega
      nlinarith
    exact dPair_odd_bounds hA₂ hA₃ hcop hdvd (p := 2 * M - 2 * l + 1) (q := 2 * M)
      (by omega) (-(l : ℤ))
      (by have hc : ((2 * M : ℕ) : ℤ) - ((2 * M - 2 * l + 1 - 1 : ℕ) : ℤ) +
              2 * (-(l : ℤ)) = 0 := by omega
          rw [hc]; change 0 < 0 * α - (-(l : ℤ)) * δ
          have hl1 : (1 : ℤ) ≤ l := mod_cast hl.1
          nlinarith)
      (by have hc : ((2 * M - 2 * l + 1 : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ) -
              2 * (-(l : ℤ)) = 1 := by omega
          rw [hc]; change 0 ≤ 1 * α + (-(l : ℤ)) * δ; linarith)
  rw [hcongr, sum_Icc_odd_desc]

private lemma dTriple_odd_top_case {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (M : ℕ) (hM : 1 ≤ M)
    (hlo : (A₁ : ℤ) < 2 * ((A₂ : ℤ) * A₃))
    (hhi : ((M + 1 : ℕ) : ℤ) * (2 * ((A₂ : ℤ) * A₃) - A₁) < (A₂ : ℤ) * A₃) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ (2 * M + 1)) = M * (M + 1) + (2 * M + 1) := by
  set α : ℤ := (A₂ : ℤ) * A₃
  set δ : ℤ := 2 * α - A₁
  have hδ_pos : 1 ≤ δ := by dsimp [δ, α]; omega
  have ha2 : (1 : ℤ) ≤ A₂ := mod_cast hA₂
  have ha3 : (1 : ℤ) ≤ A₃ := mod_cast hA₃
  have hprod : (0 : ℤ) ≤ ((A₂ : ℤ) - 1) * ((A₃ : ℤ) - 1) := by positivity
  have hM0 : 0 ≤ gPair A₂ A₃ (2 * M + 1) := by
    rw [gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, mul_assoc]
    change 0 ≤ (((2 * M + 1 : ℕ) : ℤ) + 1) * α - A₂ - A₃
    push_cast
    have hM1 : (1 : ℤ) ≤ M := mod_cast hM
    nlinarith
  have hJ : (M : ℤ) * A₁ ≤ gPair A₂ A₃ (2 * M + 1) := by
    rw [gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, mul_assoc]
    change (M : ℤ) * A₁ ≤ (((2 * M + 1 : ℕ) : ℤ) + 1) * α - A₂ - A₃
    push_cast
    have hM1 : (1 : ℤ) ≤ M := mod_cast hM
    nlinarith
  have htail : gPair A₂ A₃ (2 * M + 1) - ((M + 1 : ℕ) : ℤ) * A₁ ≤ gPair A₂ A₃ 0 := by
    rw [gPair, gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, Nat.genFrobenius_pair hA₂ hA₃ hcop,
      mul_assoc, mul_assoc]
    simp only [Nat.cast_zero, zero_add, one_mul]
    change (((2 * M + 1 : ℕ) : ℤ) + 1) * α - A₂ - A₃ - ((M + 1 : ℕ) : ℤ) * A₁ ≤ α - A₂ - A₃
    push_cast at hhi ⊢
    linarith
  rw [dTriple_gPair_eq_sum_Iic hA₁ hA₂ hA₃ hcop hdvd (2 * M + 1) M hM0 hJ htail]
  have hcongr : ∑ l ∈ Finset.Icc 1 M,
      dPair A₂ A₃ (gPair A₂ A₃ (2 * M + 1) - (l : ℤ) * A₁) =
      ∑ l ∈ Finset.Icc 1 M, (2 * M - 2 * l + 2) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hsub : gPair A₂ A₃ (2 * M + 1) - (l : ℤ) * A₁ =
        gPair A₂ A₃ (2 * M + 1) + (-(l : ℤ)) * A₁ := by ring
    rw [hsub]
    have hbound_l : (l : ℤ) * δ < α := by
      have hlM : (l : ℤ) ≤ (M + 1 : ℕ) := by omega
      nlinarith
    exact dPair_odd_bounds hA₂ hA₃ hcop hdvd (p := 2 * M - 2 * l + 2) (q := 2 * M + 1)
      (by omega) (-(l : ℤ))
      (by have hc : ((2 * M + 1 : ℕ) : ℤ) - ((2 * M - 2 * l + 2 - 1 : ℕ) : ℤ) +
              2 * (-(l : ℤ)) = 0 := by omega
          rw [hc]; change 0 < 0 * α - (-(l : ℤ)) * δ
          have hl1 : (1 : ℤ) ≤ l := mod_cast hl.1
          nlinarith)
      (by have hc : ((2 * M - 2 * l + 2 : ℕ) : ℤ) - ((2 * M + 1 : ℕ) : ℤ) -
              2 * (-(l : ℤ)) = 1 := by omega
          rw [hc]; change 0 ≤ 1 * α + (-(l : ℤ)) * δ; linarith)
  rw [hcongr, sum_Icc_even_desc]

private lemma dTriple_odd_block_base {A₁ A₂ A₃ i : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (hi : i ≤ 1)
    (hok : oddOK A₁ A₂ A₃ i) :
    dTriple A₁ A₂ A₃ (gPair A₂ A₃ (xOdd i) + (yOdd i : ℤ) * A₁) = i := by
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · simp only [xOdd_zero, yOdd_zero, Nat.cast_zero, zero_mul, add_zero]
    rcases lt_or_ge (gPair A₂ A₃ 0) 0 with hneg | hnonneg
    · exact Nat.denumerant_of_neg _ hneg
    · rw [dTriple, denumerant_vecThree_eq_sum hA₁ hA₂ hA₃ hnonneg]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hrew : gPair A₂ A₃ 0 - (j : ℤ) * A₁ = gPair A₂ A₃ 0 + (-(j : ℤ)) * A₁ := by ring
      change dPair A₂ A₃ (gPair A₂ A₃ 0 - (j : ℤ) * A₁) = 0
      rw [hrew]
      exact dPair_add_mul_eq_zero_of_le hA₂ hA₃ hcop hdvd 0 (y := 0) (by simp) (by omega)
  · have hx1 : xOdd 1 = 1 := by
      simpa using xOdd_add_block_eq (k := 0) (i := 1) (by decide)
    have hy1 : yOdd 1 = 0 := by
      simpa using yOdd_add_block_eq (k := 0) (i := 1) (by decide)
    have hk1 : kOddParam 1 = 1 := by
      simpa using kOddParam_add_block_eq (k := 0) (i := 1) (by decide)
    have hlo := hok.1 le_rfl
    have hhi := hok.2 le_rfl
    rw [hk1] at hhi
    simp only [Nat.cast_one, one_mul] at hhi
    have hlt_A1 : (A₂ : ℤ) * A₃ < A₁ := by linarith
    have hmul : 2 ≤ A₂ * A₃ := by
      have ha1 : (1 : ℤ) ≤ A₂ * A₃ := by exact_mod_cast Nat.mul_pos hA₂ hA₃
      have hne1 : (A₂ : ℤ) * A₃ ≠ 1 := by
        intro heq
        linarith
      exact_mod_cast (by linarith : (2 : ℤ) ≤ (A₂ : ℤ) * A₃)
    have h10 : 0 ≤ gPair A₂ A₃ 1 := gPair_nonneg_of_two_le_mul hA₂ hA₃ hcop hmul le_rfl
    have htail : gPair A₂ A₃ 1 - ((0 + 1 : ℕ) : ℤ) * A₁ ≤ gPair A₂ A₃ 0 := by
      rw [gPair, gPair, Nat.genFrobenius_pair hA₂ hA₃ hcop, Nat.genFrobenius_pair hA₂ hA₃ hcop]
      push_cast
      linarith
    rw [hx1, hy1, Nat.cast_zero, zero_mul, add_zero,
      dTriple_gPair_eq_sum_Iic hA₁ hA₂ hA₃ hcop hdvd 1 0 h10 (by simpa using h10) htail,
      Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty, add_zero]

private lemma dTriple_odd_block_succ {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) {k : ℕ}
    (ih : ∀ i ≤ 2 * k + 1, oddOK A₁ A₂ A₃ (k * (k + 1) + i) →
      dTriple A₁ A₂ A₃
          (gPair A₂ A₃ (xOdd (k * (k + 1) + i)) +
            (yOdd (k * (k + 1) + i) : ℤ) * A₁) =
        k * (k + 1) + i)
    {i : ℕ} (hi : i ≤ 2 * (k + 1) + 1) (hok : oddOK A₁ A₂ A₃ ((k + 1) * (k + 2) + i)) :
    dTriple A₁ A₂ A₃
        (gPair A₂ A₃ (xOdd ((k + 1) * (k + 2) + i)) +
          (yOdd ((k + 1) * (k + 2) + i) : ℤ) * A₁) =
      (k + 1) * (k + 2) + i := by
  have hkk : (k + 1) * (k + 2) = (k + 1) * ((k + 1) + 1) := rfl
  rw [hkk] at hok ⊢
  have hs1 : 1 ≤ (k + 1) * ((k + 1) + 1) + i := by nlinarith
  have hlo := hok.1 hs1
  have hhi_raw := hok.2 hs1
  set α : ℤ := (A₂ : ℤ) * A₃
  set δ : ℤ := 2 * α - A₁
  have hδ_pos : 0 ≤ δ := by dsimp [δ, α]; omega
  rw [xOdd_add_block_eq hi, yOdd_add_block_eq hi]
  by_cases hik : i < k + 1
  · have hik_le : i ≤ k + 1 := hik.le
    have hi2M : i ≤ 2 * (k + 1) := by omega
    rw [ite_eq_left hik_le, ite_eq_left hik_le]
    rw [kOddParam_add_block_eq hi, ite_eq_left hi2M] at hhi_raw
    change ((k + 1 : ℕ) : ℤ) * δ < α at hhi_raw
    have hlt_sub : ((k + 1 - i : ℕ) : ℤ) * δ < α := by
      have hle : ((k + 1 - i : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
      nlinarith
    rw [dTriple_add_mul_step hA₁ hA₂ hA₃ hcop (2 * i) (by omega : 1 ≤ k + 1 - i)]
    have h1 := dPair_odd_bounds hA₂ hA₃ hcop hdvd (p := 2 * (k + 1)) (q := 2 * i) (by omega)
      ((k + 1 - i : ℕ) : ℤ)
      (by have hc : ((2 * i : ℕ) : ℤ) - ((2 * (k + 1) - 1 : ℕ) : ℤ) +
              2 * ((k + 1 - i : ℕ) : ℤ) = 1 := by omega
          rw [hc]; change 0 < 1 * α - ((k + 1 - i : ℕ) : ℤ) * δ; linarith)
      (by have hc : ((2 * (k + 1) : ℕ) : ℤ) - ((2 * i : ℕ) : ℤ) -
              2 * ((k + 1 - i : ℕ) : ℤ) = 0 := by omega
          rw [hc]; change 0 ≤ 0 * α + ((k + 1 - i : ℕ) : ℤ) * δ; nlinarith)
    have hv_ok : oddOK A₁ A₂ A₃ (k * (k + 1) + i) := by
      refine ⟨fun _ ↦ hlo, fun _ ↦ ?_⟩
      rw [kOddParam_add_block_eq (by omega : i ≤ 2 * k + 1)]
      have hle_k : (if i ≤ 2 * k then k else k + 1) ≤ k + 1 := by split_ifs <;> omega
      have hle_kz : ((if i ≤ 2 * k then k else k + 1 : ℕ) : ℤ) ≤ (k + 1 : ℕ) := by
        exact_mod_cast hle_k
      change ((if i ≤ 2 * k then k else k + 1 : ℕ) : ℤ) * δ < α
      nlinarith
    have hih := ih i (by omega) hv_ok
    have hsub : k + 1 - i - 1 = k - i := by omega
    simp only [xOdd_add_block_eq (by omega : i ≤ 2 * k + 1),
      yOdd_add_block_eq (by omega : i ≤ 2 * k + 1), show i ≤ k by omega, ↓reduceIte] at hih
    rw [h1, hsub, hih]
    ring
  · have hge : k + 1 ≤ i := Nat.not_lt.mp hik
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have hi2M : k + 1 ≤ 2 * (k + 1) := by omega
      rw [kOddParam_add_block_eq hi, ite_eq_left hi2M] at hhi_raw
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      exact dTriple_odd_mid_case hA₁ hA₂ hA₃ hcop hdvd (k + 1) (by omega) hlo hhi_raw
    · have hnot_le : ¬ (i ≤ k + 1) := by omega
      rw [ite_eq_right hnot_le, ite_eq_right hnot_le]
      rcases lt_or_eq_of_le hi with hlt_top | rfl
      · have hi2M : i ≤ 2 * (k + 1) := by omega
        rw [kOddParam_add_block_eq hi, ite_eq_left hi2M] at hhi_raw
        change ((k + 1 : ℕ) : ℤ) * δ < α at hhi_raw
        have hlt_sub : ((2 * (k + 1) + 1 - i : ℕ) : ℤ) * δ < α := by
          have hle : ((2 * (k + 1) + 1 - i : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
          nlinarith
        rw [dTriple_add_mul_step hA₁ hA₂ hA₃ hcop (2 * (i - (k + 1)) - 1)
          (by omega : 1 ≤ 2 * (k + 1) + 1 - i)]
        have h1 := dPair_odd_bounds hA₂ hA₃ hcop hdvd (p := 2 * (k + 1) + 1)
          (q := 2 * (i - (k + 1)) - 1) (by omega) ((2 * (k + 1) + 1 - i : ℕ) : ℤ)
          (by have hc : ((2 * (i - (k + 1)) - 1 : ℕ) : ℤ) -
                  ((2 * (k + 1) + 1 - 1 : ℕ) : ℤ) +
                  2 * ((2 * (k + 1) + 1 - i : ℕ) : ℤ) = 1 := by omega
              rw [hc]; change 0 < 1 * α - ((2 * (k + 1) + 1 - i : ℕ) : ℤ) * δ; linarith)
          (by have hc : ((2 * (k + 1) + 1 : ℕ) : ℤ) - ((2 * (i - (k + 1)) - 1 : ℕ) : ℤ) -
                  2 * ((2 * (k + 1) + 1 - i : ℕ) : ℤ) = 0 := by omega
              rw [hc]; change 0 ≤ 0 * α + ((2 * (k + 1) + 1 - i : ℕ) : ℤ) * δ; nlinarith)
        have hv_ok : oddOK A₁ A₂ A₃ (k * (k + 1) + (i - 1)) := by
          refine ⟨fun _ ↦ hlo, fun _ ↦ ?_⟩
          rw [kOddParam_add_block_eq (by omega : i - 1 ≤ 2 * k + 1)]
          have hle_k : (if i - 1 ≤ 2 * k then k else k + 1) ≤ k + 1 := by split_ifs <;> omega
          have hle_kz : ((if i - 1 ≤ 2 * k then k else k + 1 : ℕ) : ℤ) ≤ (k + 1 : ℕ) := by
            exact_mod_cast hle_k
          change ((if i - 1 ≤ 2 * k then k else k + 1 : ℕ) : ℤ) * δ < α
          nlinarith
        have hih := ih (i - 1) (by omega) hv_ok
        have hnot_le' : ¬ (i - 1 ≤ k) := by omega
        have hx_eq : 2 * (i - 1 - k) - 1 = 2 * (i - (k + 1)) - 1 := by omega
        have hy_eq : 2 * (k + 1) + 1 - i - 1 = 2 * k + 1 - (i - 1) := by omega
        simp only [xOdd_add_block_eq (by omega : i - 1 ≤ 2 * k + 1),
          yOdd_add_block_eq (by omega : i - 1 ≤ 2 * k + 1), hnot_le', ↓reduceIte, hx_eq] at hih
        rw [h1, hy_eq, hih]
        zify [show 1 ≤ i by omega]
        ring
      · have hnot2M : ¬ (2 * (k + 1) + 1 ≤ 2 * (k + 1)) := by omega
        rw [kOddParam_add_block_eq hi, ite_eq_right hnot2M] at hhi_raw
        have hsub1 : 2 * (2 * (k + 1) + 1 - (k + 1)) - 1 = 2 * (k + 1) + 1 := by omega
        have hsub2 : 2 * (k + 1) + 1 - (2 * (k + 1) + 1) = 0 := by omega
        rw [hsub1, hsub2, Nat.cast_zero, zero_mul, add_zero]
        exact dTriple_odd_top_case hA₁ hA₂ hA₃ hcop hdvd (k + 1) (by omega) hlo hhi_raw

private lemma dTriple_odd_block_eval {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hcop : Nat.Coprime A₂ A₃) (hdvd : A₂ ∣ A₁) (k : ℕ) :
    ∀ i ≤ 2 * k + 1, oddOK A₁ A₂ A₃ (k * (k + 1) + i) →
      dTriple A₁ A₂ A₃
          (gPair A₂ A₃ (xOdd (k * (k + 1) + i)) +
            (yOdd (k * (k + 1) + i) : ℤ) * A₁) =
        k * (k + 1) + i := by
  induction k with
  | zero =>
    intro i hi hok
    rw [Nat.zero_mul, Nat.zero_add] at hok ⊢
    exact dTriple_odd_block_base hA₁ hA₂ hA₃ hcop hdvd hi hok
  | succ k ih =>
    intro i hi hok
    exact dTriple_odd_block_succ hA₁ hA₂ hA₃ hcop hdvd ih hi hok

/-- Denumerant evaluation in the odd-regime general-triple extension: for positive `A₁, A₂, A₃`
with `Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1`, `A₂ ∣ A₁`, and (when `1 ≤ s`)
`1 / 2 < A₂ * A₃ / A₁ < kOddParam s / (2 * kOddParam s - 1)`, the 3-variable denumerant at
`g(A₂, A₃; xOdd s) + yOdd s * A₁` equals `s`. -/
theorem denumerant_vecThree_odd_remark {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hgcd : Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1) (hdvd : A₂ ∣ A₁) (s : ℕ)
    (h_lo : 1 ≤ s → (1 / 2 : ℚ) < (A₂ * A₃ : ℚ) / A₁)
    (h_hi : 1 ≤ s → (A₂ * A₃ : ℚ) / A₁ <
      (kOddParam s : ℚ) / (2 * (kOddParam s : ℚ) - 1)) :
    Nat.denumerant ![A₁, A₂, A₃]
        (Nat.genFrobenius ![A₂, A₃] (xOdd s) + (yOdd s : ℤ) * A₁) = s := by
  have hcop := coprime_of_dvd_of_gcd_eq_one hgcd hdvd
  have hok : oddOK A₁ A₂ A₃ s := by
    refine ⟨fun hs1 ↦ int_odd_lo_of_rat hA₁ (h_lo hs1), fun hs1 ↦ ?_⟩
    have hM : 1 ≤ kOddParam s := by
      rw [kOddParam_def]
      have hsq : 3 ≤ Nat.sqrt (4 * s + 5) := Nat.le_sqrt.mpr (by omega)
      omega
    exact int_odd_hi_of_rat hA₁ hM (h_hi hs1)
  have h := dTriple_odd_block_eval hA₁ hA₂ hA₃ hcop hdvd (blockIdx s) (blockRem s)
    (blockRem_le s) (by rwa [blockIdx_add_blockRem])
  rwa [blockIdx_add_blockRem] at h

/-- General-triple generalized Frobenius formula in the odd regime: for positive `A₁, A₂, A₃`
with `Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1`, `A₂ ∣ A₁`, and (when `1 ≤ s`)
`1 / 2 < A₂ * A₃ / A₁ < kOddParam s / (2 * kOddParam s - 1)`, we have
`Nat.genFrobenius ![A₁, A₂, A₃] s = Nat.genFrobenius ![A₂, A₃] (xOdd s) + yOdd s * A₁`. -/
theorem genFrobenius_vecThree_odd_remark {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hgcd : Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1) (hdvd : A₂ ∣ A₁) (s : ℕ)
    (h_lo : 1 ≤ s → (1 / 2 : ℚ) < (A₂ * A₃ : ℚ) / A₁)
    (h_hi : 1 ≤ s → (A₂ * A₃ : ℚ) / A₁ <
      (kOddParam s : ℚ) / (2 * (kOddParam s : ℚ) - 1)) :
    Nat.genFrobenius ![A₁, A₂, A₃] s =
      Nat.genFrobenius ![A₂, A₃] (xOdd s) + (yOdd s : ℤ) * A₁ :=
  genFrobenius_vecThree_eq_of_denumerant_eq hA₁ hA₂ hA₃
    (coprime_of_dvd_of_gcd_eq_one hgcd hdvd) hdvd (xOdd s) (yOdd s) s
    (denumerant_vecThree_odd_remark hA₁ hA₂ hA₃ hgcd hdvd s h_lo h_hi)

/-- Real floor-square-root formulation of `genFrobenius_vecThree_odd_remark`, writing the
threshold constant directly as `Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2)`. -/
theorem genFrobenius_vecThree_odd_remark_real {A₁ A₂ A₃ : ℕ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hgcd : Nat.gcd A₁ (Nat.gcd A₂ A₃) = 1) (hdvd : A₂ ∣ A₁) (s : ℕ)
    (h_lo : 1 ≤ s → (1 / 2 : ℚ) < (A₂ * A₃ : ℚ) / A₁)
    (h_hi : 1 ≤ s → (A₂ * A₃ : ℚ) / A₁ <
      ((Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2) : ℤ) : ℚ) /
        (2 * ((Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2) : ℤ) : ℚ) - 1)) :
    Nat.genFrobenius ![A₁, A₂, A₃] s =
      Nat.genFrobenius ![A₂, A₃] (xOdd s) + (yOdd s : ℤ) * A₁ := by
  refine genFrobenius_vecThree_odd_remark hA₁ hA₂ hA₃ hgcd hdvd s h_lo fun hs1 ↦ ?_
  have hM := h_hi hs1
  rwa [intFloor_sqrt_four_add_five_sub_one_div_two s, Int.cast_natCast] at hM

/-! ### 5. Boundary analysis at `s = 2` for the even-regime threshold -/

/-- Evaluation `kEvenParam 2 = 0`. -/
theorem kEvenParam_two_eq_zero : kEvenParam 2 = 0 := by
  simpa using kEvenParam_add_block_eq (k := 1) (i := 0) (by decide)

/-- Real floor-square-root evaluation `Int.floor (Real.sqrt ((2 : ℝ) + 1)) - 1 = 0`. -/
theorem intFloor_sqrt_three_sub_one_eq_zero :
    Int.floor (Real.sqrt ((2 : ℝ) + 1)) - 1 = 0 := by
  have h := intFloor_sqrt_add_one_sub_one 2
  rw [kEvenParam_two_eq_zero] at h
  simpa using h

/-- At `s = 2`, the upper bound `R < 2 + 1 / (⌊√3⌋ - 1)` reduces in totalized rational
arithmetic to `R < 2`, contradicting `2 < R`. -/
theorem remark_even_two_vacuous_of_upper (R : ℚ) :
    ¬ (2 < R ∧ R < 2 + 1 / ((Int.floor (Real.sqrt ((2 : ℝ) + 1)) - 1 : ℤ) : ℚ)) := by
  rintro ⟨h1, h2⟩
  rw [intFloor_sqrt_three_sub_one_eq_zero] at h2
  norm_num at h2
  linarith

/-- Positive intended-domain witness `(A₁, A₂, A₃) = (2, 2, 5)` at `s = 2`: all entries exceed
`1`, `Nat.gcd 2 (Nat.gcd 2 5) = 1`, `2 ∣ 2`, `2 < (2 * 5 : ℚ) / 2`, and both sides of the
even-regime formula equal `7`. -/
theorem remark_even_two_five_witness :
    (1 < (2 : ℕ) ∧ 1 < (5 : ℕ)) ∧
      Nat.gcd 2 (Nat.gcd 2 5) = 1 ∧
      2 ∣ 2 ∧
      (2 : ℚ) < (2 * 5 : ℚ) / 2 ∧
      Nat.genFrobenius ![2, 2, 5] 2 = 7 ∧
      Nat.genFrobenius ![2, 5] (xEven 2) + (yEven 2 : ℤ) * 2 = 7 := by
  have hx2 : xEven 2 = 0 := by simpa using xEven_add_block_eq (k := 1) (i := 0) (by decide)
  have hy2 : yEven 2 = 2 := by simpa using yEven_add_block_eq (k := 1) (i := 0) (by decide)
  have hgf25 : Nat.genFrobenius ![2, 5] 0 = 3 := by
    rw [Nat.genFrobenius_pair (by decide) (by decide) (by decide) 0]
    norm_num
  have hgf225 : Nat.genFrobenius ![2, 2, 5] 2 = 7 := by
    rw [genFrobenius_vecThree_even_remark (A₁ := 2) (A₂ := 2) (A₃ := 5)
      (by decide) (by decide) (by decide) (by decide) (dvd_refl 2) 2 (by norm_num)
      (fun h ↦ absurd h (by decide)), hx2, hy2, hgf25]
    norm_num
  refine ⟨⟨by decide, by decide⟩, by decide, dvd_refl 2, by norm_num, hgf225, ?_⟩
  rw [hx2, hy2, hgf25]
  norm_num

end Papers.arxiv_2501_08602
