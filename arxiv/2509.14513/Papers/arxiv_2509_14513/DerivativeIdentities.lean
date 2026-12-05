module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Higher-Order Derivative Identities and Generalized Lucas Coefficients

This file formalizes the extended open intervals `(a, b) ⊆ ℝ` with endpoints `-∞ ≤ a < b ≤ ∞`
(`a, b : EReal`), the integer coefficients `t_{n, k}` (`lucasDerivCoeff`) and their connection
to the generalized Lucas polynomials `V_n(X, -1)` (`generalizedLucasNegOne`), Herden's
higher-order Leibniz-square identity (`sum_neg_one_pow_choose_mul_iteratedDeriv_sq`), and the
product-derivative identity expressing `2 f(x) f^{(n)}(x)` as a linear combination of derivatives
of squared intermediate derivatives (`two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff`).

## Main declarations

* `erealOpenInterval`, `erealOpens`: open intervals `(a, b) ⊆ ℝ` for
  extended real endpoints `a, b : EReal`, unifying `Set.univ`, `Set.Ioi`, `Set.Iio`, and `Set.Ioo`.
* `exists_Icc_subset_erealOpenInterval_of_tsupport`: extraction of a compact
  subinterval `[α, β] ⊆ (a, b)` strictly enclosing the topological support of a compactly supported
  function.
* `lucasDerivCoeff`: the integer coefficients `t_{n, k}` governing the expansion of
  `2 f f^{(n)}` in terms of `([f^{(k)}]^2)^{(n - 2k)}`.
* `lucasDerivCoeff_cast_eq_div_mul_choose`, `lucasDerivCoeff_succ_eq_sub`: the closed-form
  identity `t_{n, k} = (-1)^k (n / k) \binom{n - k - 1}{k - 1}` and recurrence
  `t_{n + 1, k} = t_{n, k} - t_{n - 1, k - 1}`.
* `generalizedLucasNegOne`, `coeff_generalizedLucasNegOne_sub_two_mul`: the
  generalized Lucas polynomials `V_n(X, -1)` (`V_0 = 2`, `V_1 = X`, `V_{n + 2} = X V_{n + 1} - V_n`)
  whose degree-`(n - 2k)` coefficient equals `t_{n, k}`.
* `sum_neg_one_pow_choose_mul_choose_eq_one`,
  `sum_neg_one_pow_choose_sub_mul_choose_eq_one`: the alternating binomial convolution
  identities underlying Herden's identity.
* `sum_neg_one_pow_choose_mul_iteratedDeriv_sq_of_contDiffAt`,
  `sum_neg_one_pow_choose_mul_iteratedDeriv_sq`: Herden's identity for higher-order
  derivatives of squares.
* `two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff_of_contDiffAt`,
  `two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff`: the fundamental identity expanding
  `2 f(x) f^{(n)}(x)` into derivatives of `[f^{(k)}]^2`.
* `sum_lucasDerivCoeff_iteratedDeriv_sq_exp_three`: concrete verification on `Real.exp` at
  order `n = 3`.

## Source correspondence

* `RS-Factorizations1D.tex`:
  * Eq. `\label{2.13}` (`lucasDerivCoeff`, `lucasDerivCoeff_cast_eq_div_mul_choose`,
    `lucasDerivCoeff_succ_eq_sub`)
  * Remark 2.2, lines 473–475 (`generalizedLucasNegOne`,
    `coeff_generalizedLucasNegOne_sub_two_mul`)
  * Lemma `\label{l2.4}`, Eqs. `\label{2.21}` and `\label{2.22}`
    (`sum_neg_one_pow_choose_mul_choose_eq_one`,
    `sum_neg_one_pow_choose_sub_mul_choose_eq_one`,
    `sum_neg_one_pow_choose_mul_iteratedDeriv_sq_of_contDiffAt`,
    `sum_neg_one_pow_choose_mul_iteratedDeriv_sq`)
  * Lemma `\label{l2.1}`, Eq. `\label{2.12}`
    (`two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff_of_contDiffAt`,
    `two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff`)
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2509_14513

open MeasureTheory Polynomial Real

/-- The open interval `(a, b) ⊆ ℝ` with extended real endpoints `a, b : EReal`, consisting of all
`x : ℝ` with `a < (x : EReal)` and `(x : EReal) < b`. -/
def erealOpenInterval (a b : EReal) : Set ℝ :=
  {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}

/-- Explicit set-builder characterization of `erealOpenInterval a b`. -/
theorem erealOpenInterval_def (a b : EReal) :
    erealOpenInterval a b = {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} :=
  rfl

/-- Membership in `erealOpenInterval a b` holds if and only if `a < (x : EReal)` and
`(x : EReal) < b`. -/
@[simp, grind =]
theorem mem_erealOpenInterval_iff {a b : EReal} {x : ℝ} :
    x ∈ erealOpenInterval a b ↔ a < (x : EReal) ∧ (x : EReal) < b :=
  Iff.rfl

/-- With endpoints `-∞` and `+∞`, `erealOpenInterval ⊥ ⊤` is the whole real line `Set.univ`. -/
@[simp]
theorem erealOpenInterval_bot_top : erealOpenInterval ⊥ ⊤ = Set.univ := by
  ext x
  simp [EReal.bot_lt_coe, EReal.coe_lt_top]

/-- With finite lower endpoint `a : ℝ` and upper endpoint `+∞`, `erealOpenInterval a ⊤` is the
upper open ray `Set.Ioi a`. -/
@[simp]
theorem erealOpenInterval_coe_top (a : ℝ) :
    erealOpenInterval (a : EReal) ⊤ = Set.Ioi a := by
  ext x
  simp [EReal.coe_lt_top]

/-- With lower endpoint `-∞` and finite upper endpoint `b : ℝ`, `erealOpenInterval ⊥ b` is the
lower open ray `Set.Iio b`. -/
@[simp]
theorem erealOpenInterval_bot_coe (b : ℝ) :
    erealOpenInterval ⊥ (b : EReal) = Set.Iio b := by
  ext x
  simp [EReal.bot_lt_coe]

/-- With finite real endpoints `a, b : ℝ`, `erealOpenInterval a b` is the bounded open interval
`Set.Ioo a b`. -/
@[simp]
theorem erealOpenInterval_coe_coe (a b : ℝ) :
    erealOpenInterval (a : EReal) (b : EReal) = Set.Ioo a b := by
  ext x
  simp

/-- Every extended open interval `erealOpenInterval a b` is an open subset of `ℝ`. -/
theorem isOpen_erealOpenInterval (a b : EReal) : IsOpen (erealOpenInterval a b) := by
  induction a using EReal.rec <;> induction b using EReal.rec
  · convert isOpen_empty
    ext x
    simp
  · simp [isOpen_Iio]
  · simp [isOpen_univ]
  · convert isOpen_empty
    ext x
    simp
  · simp [isOpen_Ioo]
  · simp [isOpen_Ioi]
  · convert isOpen_empty
    ext x
    simp
  · convert isOpen_empty
    ext x
    simp
  · convert isOpen_empty
    ext x
    simp

/-- Every extended open interval `erealOpenInterval a b` is Borel measurable in `ℝ`. -/
theorem measurableSet_erealOpenInterval (a b : EReal) :
    MeasurableSet (erealOpenInterval a b) :=
  (isOpen_erealOpenInterval a b).measurableSet

/-- The extended open interval `erealOpenInterval a b` is nonempty if and only if `a < b`. -/
@[simp]
theorem erealOpenInterval_nonempty_iff {a b : EReal} :
    (erealOpenInterval a b).Nonempty ↔ a < b := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    exact hx₁.trans hx₂
  · intro hab
    induction a using EReal.rec <;> induction b using EReal.rec
    · exact absurd hab (lt_irrefl _)
    · rename_i b₀
      exact ⟨b₀ - 1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact absurd hab (not_lt_bot)
    · rename_i a₀ b₀
      have hab₀ : a₀ < b₀ := EReal.coe_lt_coe_iff.mp hab
      exact ⟨(a₀ + b₀) / 2, by simp; constructor <;> linarith⟩
    · rename_i a₀
      exact ⟨a₀ + 1, by simp⟩
    · exact absurd hab not_top_lt
    · exact absurd hab not_top_lt
    · exact absurd hab not_top_lt

/-- The bundled open set in `ℝ` corresponding to `erealOpenInterval a b`. -/
def erealOpens (a b : EReal) : TopologicalSpace.Opens ℝ :=
  ⟨erealOpenInterval a b, isOpen_erealOpenInterval a b⟩

/-- Explicit structure representation of `erealOpens a b`. -/
theorem erealOpens_def (a b : EReal) :
    erealOpens a b = ⟨erealOpenInterval a b, isOpen_erealOpenInterval a b⟩ :=
  rfl

/-- Coercing `erealOpens a b` to `Set ℝ` recovers `erealOpenInterval a b`. -/
@[simp]
theorem coe_erealOpens (a b : EReal) :
    (erealOpens a b : Set ℝ) = erealOpenInterval a b :=
  rfl

/-- Membership in `erealOpens a b` holds if and only if `a < (x : EReal)` and
`(x : EReal) < b`. -/
@[simp]
theorem mem_erealOpens_iff {a b : EReal} {x : ℝ} :
    x ∈ erealOpens a b ↔ a < (x : EReal) ∧ (x : EReal) < b :=
  Iff.rfl

/-- For `a < b` in `EReal` and any compactly supported function `f : ℝ → E` whose topological
support lies inside `erealOpenInterval a b`, there exist real numbers `α < β` such that
`[α, β] ⊆ erealOpenInterval a b`, `tsupport f ⊆ (α, β)`, and `f` vanishes in a neighborhood of
every point outside `(α, β)`. -/
theorem exists_Icc_subset_erealOpenInterval_of_tsupport {E : Type*} [Zero E] {a b : EReal}
    (hab : a < b) {f : ℝ → E} (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    ∃ α β : ℝ, α < β ∧ Set.Icc α β ⊆ erealOpenInterval a b ∧ tsupport f ⊆ Set.Ioo α β ∧
      ∀ x, x ∉ Set.Ioo α β → f =ᶠ[𝓝 x] 0 := by
  obtain ⟨x₀, hx₀⟩ := erealOpenInterval_nonempty_iff.mpr hab
  let K : Set ℝ := insert x₀ (tsupport f)
  have hK_comp : IsCompact K := hsupp.isCompact.insert x₀
  have hK_ne : K.Nonempty := Set.insert_nonempty x₀ (tsupport f)
  have hK_sub : K ⊆ erealOpenInterval a b := Set.insert_subset hx₀ ht
  let m : ℝ := sInf K
  let M : ℝ := sSup K
  have hm_mem : m ∈ erealOpenInterval a b := hK_sub (hK_comp.sInf_mem hK_ne)
  have hM_mem : M ∈ erealOpenInterval a b := hK_sub (hK_comp.sSup_mem hK_ne)
  have hmM : m ≤ M := csInf_le hK_comp.bddBelow (hK_comp.sSup_mem hK_ne)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_erealOpenInterval a b) m hm_mem
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.isOpen_iff.mp (isOpen_erealOpenInterval a b) M hM_mem
  let α : ℝ := m - δ₁ / 2
  let β : ℝ := M + δ₂ / 2
  have hα_lt : α < m := sub_lt_self m (half_pos hδ₁_pos)
  have hM_lt : M < β := lt_add_of_pos_right M (half_pos hδ₂_pos)
  have hα_mem : α ∈ erealOpenInterval a b := by
    apply hδ₁
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : |m - δ₁ / 2 - m| = δ₁ / 2 := by
      rw [show m - δ₁ / 2 - m = -(δ₁ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ₁_pos)]
    linarith
  have hβ_mem : β ∈ erealOpenInterval a b := by
    apply hδ₂
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : |M + δ₂ / 2 - M| = δ₂ / 2 := by
      rw [show M + δ₂ / 2 - M = δ₂ / 2 by ring, abs_of_pos (half_pos hδ₂_pos)]
    linarith
  refine ⟨α, β, by linarith, ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_erealOpenInterval_iff] at hα_mem hβ_mem ⊢
    exact ⟨lt_of_lt_of_le hα_mem.1 (EReal.coe_le_coe_iff.mpr hy.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hy.2) hβ_mem.2⟩
  · intro y hy
    have hyK : y ∈ K := Set.mem_insert_of_mem x₀ hy
    have hmy : m ≤ y := csInf_le hK_comp.bddBelow hyK
    have hyM : y ≤ M := le_csSup hK_comp.bddAbove hyK
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    refine notMem_tsupport_iff_eventuallyEq.mp fun hxt ↦ hx ?_
    have hxK : x ∈ K := Set.mem_insert_of_mem x₀ hxt
    have hmx : m ≤ x := csInf_le hK_comp.bddBelow hxK
    have hxM : x ≤ M := le_csSup hK_comp.bddAbove hxK
    exact ⟨by linarith, by linarith⟩





/-! ### Generalized Lucas derivative coefficients `t_{n, k}` -/

/-- The integer coefficients `t_{n, k}` appearing in the expansion of `2 f(x) f^{(n)}(x)` into
derivatives of squared intermediate derivatives: `t_{0, 0} = 2`, `t_{n, 0} = 1` for `n ≥ 1`,
`t_{n, k} = (-1)^k (\binom{n - k}{k} + \binom{n - k - 1}{k - 1})` for `1 ≤ k ≤ n / 2`, and `0` for
`k > n / 2`. -/
def lucasDerivCoeff (n k : ℕ) : ℤ :=
  if k = 0 then (if n = 0 then 2 else 1)
  else if 2 * k ≤ n then
    (-1 : ℤ) ^ k * ((Nat.choose (n - k) k : ℤ) + (Nat.choose (n - k - 1) (k - 1) : ℤ))
  else 0

/-- Explicit piecewise unfolding of `lucasDerivCoeff n k`. -/
theorem lucasDerivCoeff_def (n k : ℕ) :
    lucasDerivCoeff n k =
      if k = 0 then (if n = 0 then 2 else 1)
      else if 2 * k ≤ n then
        (-1 : ℤ) ^ k * ((Nat.choose (n - k) k : ℤ) + (Nat.choose (n - k - 1) (k - 1) : ℤ))
      else 0 :=
  rfl

/-- At `n = 0` and `k = 0`, `lucasDerivCoeff 0 0 = 2`. -/
@[simp, grind =]
theorem lucasDerivCoeff_zero_zero : lucasDerivCoeff 0 0 = 2 :=
  rfl

/-- For every `n ≥ 1`, the leading coefficient `lucasDerivCoeff n 0` equals `1`. -/
@[simp, grind =]
theorem lucasDerivCoeff_zero_right {n : ℕ} (hn : 1 ≤ n) : lucasDerivCoeff n 0 = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp [lucasDerivCoeff_def, hn0]

/-- For `1 ≤ k ≤ n / 2`, `lucasDerivCoeff n k` is given by
`(-1)^k (\binom{n - k}{k} + \binom{n - k - 1}{k - 1})`. -/
theorem lucasDerivCoeff_of_pos_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n / 2) :
    lucasDerivCoeff n k =
      (-1 : ℤ) ^ k * ((Nat.choose (n - k) k : ℤ) + (Nat.choose (n - k - 1) (k - 1) : ℤ)) := by
  have hk0 : k ≠ 0 := by omega
  have h2k : 2 * k ≤ n := by omega
  simp [lucasDerivCoeff_def, hk0, h2k]

/-- Above `n / 2`, `lucasDerivCoeff n k` vanishes. -/
@[simp, grind =]
theorem lucasDerivCoeff_of_gt {n k : ℕ} (h : n / 2 < k) : lucasDerivCoeff n k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have h2k : ¬ 2 * k ≤ n := by omega
  simp [lucasDerivCoeff_def, hk0, h2k]

/-- Over any characteristic-zero field `R`, for `1 ≤ k ≤ n / 2`, the coefficient
`lucasDerivCoeff n k` satisfies `(t_{n, k} : R) = (-1)^k (n / k) \binom{n - k - 1}{k - 1}`. -/
theorem lucasDerivCoeff_cast_eq_div_mul_choose {R : Type*} [Field R] [CharZero R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n / 2) :
    (lucasDerivCoeff n k : R) =
      (-1 : R) ^ k * ((n : R) / (k : R)) * (Nat.choose (n - k - 1) (k - 1) : R) := by
  rw [lucasDerivCoeff_of_pos_of_le hk hkn]
  have h2k : 2 * k ≤ n := by omega
  set m : ℕ := n - k - 1
  set j : ℕ := k - 1
  have hnk : n - k = m + 1 := by omega
  have hkj : k = j + 1 := by omega
  have hsum : m + 1 + (j + 1) = n := by omega
  have hnat : k * (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) =
      n * Nat.choose (n - k - 1) (k - 1) := by
    rw [hnk, hkj]
    calc
      (j + 1) * (Nat.choose (m + 1) (j + 1) + Nat.choose m j)
        = Nat.choose (m + 1) (j + 1) * (j + 1) + (j + 1) * Nat.choose m j := by ring
      _ = (m + 1) * Nat.choose m j + (j + 1) * Nat.choose m j := by
          rw [← Nat.add_one_mul_choose_eq]
      _ = (m + 1 + (j + 1)) * Nat.choose m j := by ring
      _ = n * Nat.choose m j := by rw [hsum]
  have hk_ne : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat' : (Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1)) * k =
      n * Nat.choose (n - k - 1) (k - 1) := by
    rw [mul_comm, hnat]
  have hcast : ((Nat.choose (n - k) k : R) + (Nat.choose (n - k - 1) (k - 1) : R)) =
      ((n : R) / (k : R)) * (Nat.choose (n - k - 1) (k - 1) : R) := by
    rw [div_mul_eq_mul_div, eq_div_iff hk_ne]
    exact_mod_cast hnat'
  push_cast
  rw [hcast]
  ring

/-- For `n ≥ 1` and `k ≥ 1`, the coefficients `lucasDerivCoeff` satisfy the Pascal-type recurrence
`t_{n + 1, k} = t_{n, k} - t_{n - 1, k - 1}`. -/
theorem lucasDerivCoeff_succ_eq_sub {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    lucasDerivCoeff (n + 1) k = lucasDerivCoeff n k - lucasDerivCoeff (n - 1) (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · decide
    · have h1 : lucasDerivCoeff (n + 1) 1 = -(n + 1 : ℤ) := by
        rw [lucasDerivCoeff_of_pos_of_le le_rfl (by omega)]
        simp
      have h2 : lucasDerivCoeff n 1 = -(n : ℤ) := by
        rw [lucasDerivCoeff_of_pos_of_le le_rfl (by omega)]
        simp only [pow_one, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right]
        omega
      have h3 : lucasDerivCoeff (n - 1) 0 = 1 := lucasDerivCoeff_zero_right (by omega)
      rw [h1, h2, h3]
      omega
  · by_cases hle : 2 * k ≤ n
    · rw [lucasDerivCoeff_of_pos_of_le (by omega) (by omega),
        lucasDerivCoeff_of_pos_of_le (by omega) (by omega),
        lucasDerivCoeff_of_pos_of_le (by omega) (by omega)]
      set m : ℕ := n - k - 1
      set j : ℕ := k - 2
      have hnk1 : n + 1 - k = m + 2 := by omega
      have hnk2 : n + 1 - k - 1 = m + 1 := by omega
      have hnk3 : n - k = m + 1 := by omega
      have hnk5 : n - 1 - (k - 1) = m + 1 := by omega
      have hnk6 : n - 1 - (k - 1) - 1 = m := by omega
      have hkj1 : k = j + 2 := by omega
      have hkj2 : k - 1 = j + 1 := by omega
      have hkj3 : k - 1 - 1 = j := by omega
      rw [hnk2, hnk1, hnk3, hnk6, hnk5, hkj3, hkj2, hkj1]
      rw [Nat.choose_succ_succ (m + 1) (j + 1), Nat.choose_succ_succ m j]
      have hpow : (-1 : ℤ) ^ (j + 2) = -((-1 : ℤ) ^ (j + 1)) := by ring
      rw [hpow]
      push_cast
      ring
    · by_cases heq : 2 * k = n + 1
      · rw [lucasDerivCoeff_of_pos_of_le (by omega) (by omega),
          lucasDerivCoeff_of_gt (by omega),
          lucasDerivCoeff_of_pos_of_le (by omega) (by omega)]
        have h1 : n + 1 - k = k := by omega
        have h2 : n + 1 - k - 1 = k - 1 := by omega
        have h3 : n - 1 - (k - 1) = k - 1 := by omega
        have h4 : n - 1 - (k - 1) - 1 = k - 2 := by omega
        have h5 : k - 1 - 1 = k - 2 := by omega
        have hpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp [pow_succ]
        rw [h2, h1, h4, h3, h5, hpow]
        simp
      · rw [lucasDerivCoeff_of_gt (by omega), lucasDerivCoeff_of_gt (by omega),
          lucasDerivCoeff_of_gt (by omega)]
        rfl





/-! ### Generalized Lucas polynomials `V_n(X, -1)` -/

/-- The Bergum–Hoggatt generalized Lucas polynomial `V_n(X, -1) ∈ ℤ[X]`, defined recursively by
`V_0(X, -1) = 2`, `V_1(X, -1) = X`, and `V_{n + 2}(X, -1) = X V_{n + 1}(X, -1) - V_n(X, -1)`
(specializing `V_{n + 2}(X, y) = X V_{n + 1}(X, y) + y V_n(X, y)` at `y = -1`). -/
noncomputable def generalizedLucasNegOne : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * generalizedLucasNegOne (n + 1) - generalizedLucasNegOne n

/-- Recursive unfolding equation for `generalizedLucasNegOne`. -/
theorem generalizedLucasNegOne_def (n : ℕ) :
    generalizedLucasNegOne n = match n with
      | 0 => 2
      | 1 => Polynomial.X
      | n + 2 => Polynomial.X * generalizedLucasNegOne (n + 1) - generalizedLucasNegOne n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- At `n = 0`, `generalizedLucasNegOne 0 = 2`. -/
@[simp, grind =]
theorem generalizedLucasNegOne_zero : generalizedLucasNegOne 0 = 2 :=
  rfl

/-- At `n = 1`, `generalizedLucasNegOne 1 = X`. -/
@[simp, grind =]
theorem generalizedLucasNegOne_one : generalizedLucasNegOne 1 = Polynomial.X :=
  rfl

/-- Three-term recurrence `V_{n + 2}(X, -1) = X V_{n + 1}(X, -1) - V_n(X, -1)`. -/
@[simp, grind =]
theorem generalizedLucasNegOne_add_two (n : ℕ) :
    generalizedLucasNegOne (n + 2) =
      Polynomial.X * generalizedLucasNegOne (n + 1) - generalizedLucasNegOne n :=
  rfl

private lemma coeff_generalizedLucasNegOne_eq_zero_of_lt :
    ∀ {n d : ℕ}, n < d → (generalizedLucasNegOne n).coeff d = 0
  | 0, d, hd => by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [generalizedLucasNegOne_zero]
      exact coeff_ofNat_succ 2 m
  | 1, d, hd => by
      have hd1 : 1 ≠ d := by omega
      simp [coeff_X, hd1]
  | n + 2, d, hd => by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [generalizedLucasNegOne_add_two, coeff_sub, coeff_X_mul,
        coeff_generalizedLucasNegOne_eq_zero_of_lt (by omega),
        coeff_generalizedLucasNegOne_eq_zero_of_lt (by omega), sub_zero]

/-- For `0 ≤ k ≤ n / 2`, the coefficient of `X^{n - 2k}` in the generalized Lucas polynomial
`generalizedLucasNegOne n` coincides with `lucasDerivCoeff n k`. -/
theorem coeff_generalizedLucasNegOne_sub_two_mul {n k : ℕ} (hkn : k ≤ n / 2) :
    (generalizedLucasNegOne n).coeff (n - 2 * k) = lucasDerivCoeff n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp
  | one =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp
  | more n ih0 ih1 =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · simp only [mul_zero, Nat.sub_zero, generalizedLucasNegOne_add_two, coeff_sub]
        have h_top : (Polynomial.X * generalizedLucasNegOne (n + 1)).coeff (n + 2) =
            (generalizedLucasNegOne (n + 1)).coeff (n + 1) := coeff_X_mul _ (n + 1)
        have hih1 : (generalizedLucasNegOne (n + 1)).coeff (n + 1) =
            lucasDerivCoeff (n + 1) 0 := by
          simpa using ih1 (k := 0) (by omega)
        rw [h_top, hih1,
          coeff_generalizedLucasNegOne_eq_zero_of_lt (by omega), sub_zero,
          lucasDerivCoeff_zero_right (by omega), lucasDerivCoeff_zero_right (by omega)]
      · have hrec := lucasDerivCoeff_succ_eq_sub (n := n + 1) (k := k) (by omega) hk_pos
        simp only [Nat.add_sub_cancel] at hrec
        rw [hrec, generalizedLucasNegOne_add_two, coeff_sub]
        by_cases heq : 2 * k = n + 2
        · have hsub0 : n + 2 - 2 * k = 0 := by omega
          have hsub_prev : n - 2 * (k - 1) = 0 := by omega
          have hih0 : (generalizedLucasNegOne n).coeff 0 = lucasDerivCoeff n (k - 1) := by
            rw [← hsub_prev]
            exact @ih0 (k - 1) (by omega)
          have hgt : lucasDerivCoeff (n + 1) k = 0 :=
            lucasDerivCoeff_of_gt (by omega)
          rw [hsub0, coeff_X_mul_zero, hih0, hgt]
        · have hsub_succ : n + 2 - 2 * k = (n + 1 - 2 * k) + 1 := by omega
          have hsub_prev : n + 2 - 2 * k = n - 2 * (k - 1) := by omega
          have hX : (Polynomial.X * generalizedLucasNegOne (n + 1)).coeff (n + 2 - 2 * k) =
              (generalizedLucasNegOne (n + 1)).coeff (n + 1 - 2 * k) := by
            rw [hsub_succ, coeff_X_mul]
          rw [hX, @ih1 k (by omega), hsub_prev, @ih0 (k - 1) (by omega)]





/-! ### Alternating binomial identities and Herden's derivative identity -/

private lemma sum_range_succ_neg_one_pow_choose_mul_choose :
    ∀ {ℓ n : ℕ}, ℓ ≤ n →
      ∑ k ∈ Finset.range (ℓ + 1),
        (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) = 1
  | 0, n, _ => by simp
  | j + 1, n, hjn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hjm : j ≤ m := by omega
      suffices hstep :
          ∑ k ∈ Finset.range (j + 2),
              (-1 : ℤ) ^ k * (Nat.choose (j + 1) k : ℤ) * (Nat.choose (m + 1 - k) (j + 1) : ℤ) =
            ∑ k ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose (m - k) j : ℤ) by
        exact hstep.trans (sum_range_succ_neg_one_pow_choose_mul_choose hjm)
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub]
      have hsplit :
          ∑ i ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ (i + 1) * (Nat.choose (j + 1) (i + 1) : ℤ) *
                (Nat.choose (m - i) (j + 1) : ℤ) =
            (∑ i ∈ Finset.range (j + 1),
                (-1 : ℤ) ^ (i + 1) * (Nat.choose j i : ℤ) * (Nat.choose (m - i) (j + 1) : ℤ)) +
              ∑ i ∈ Finset.range j,
                (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) *
                  (Nat.choose (m - i) (j + 1) : ℤ) := by
        calc
          ∑ i ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ (i + 1) * (Nat.choose (j + 1) (i + 1) : ℤ) *
                (Nat.choose (m - i) (j + 1) : ℤ)
            = ∑ i ∈ Finset.range (j + 1),
                ((-1 : ℤ) ^ (i + 1) * (Nat.choose j i : ℤ) * (Nat.choose (m - i) (j + 1) : ℤ) +
                  (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) *
                    (Nat.choose (m - i) (j + 1) : ℤ)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Nat.choose_succ_succ j i]
              push_cast
              ring
          _ = (∑ i ∈ Finset.range (j + 1),
                (-1 : ℤ) ^ (i + 1) * (Nat.choose j i : ℤ) * (Nat.choose (m - i) (j + 1) : ℤ)) +
              ∑ i ∈ Finset.range (j + 1),
                (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) *
                  (Nat.choose (m - i) (j + 1) : ℤ) := Finset.sum_add_distrib
          _ = _ := by
              congr 1
              rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
                add_zero]
      rw [hsplit]
      have hcomb :
          (∑ i ∈ Finset.range j,
              (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) *
                (Nat.choose (m - i) (j + 1) : ℤ)) +
            (Nat.choose (m + 1) (j + 1) : ℤ) =
          ∑ k ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose (m + 1 - k) (j + 1) : ℤ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
      calc
        ((∑ i ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ (i + 1) * (Nat.choose j i : ℤ) * (Nat.choose (m - i) (j + 1) : ℤ)) +
          ∑ i ∈ Finset.range j,
            (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) *
              (Nat.choose (m - i) (j + 1) : ℤ)) +
          (Nat.choose (m + 1) (j + 1) : ℤ)
          = ((∑ i ∈ Finset.range j,
              (-1 : ℤ) ^ (i + 1) * (Nat.choose j (i + 1) : ℤ) *
                (Nat.choose (m - i) (j + 1) : ℤ)) +
              (Nat.choose (m + 1) (j + 1) : ℤ)) +
            ∑ k ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ (k + 1) * (Nat.choose j k : ℤ) * (Nat.choose (m - k) (j + 1) : ℤ) := by
            ring
        _ = (∑ k ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose (m + 1 - k) (j + 1) : ℤ)) +
            ∑ k ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ (k + 1) * (Nat.choose j k : ℤ) * (Nat.choose (m - k) (j + 1) : ℤ) := by
            rw [hcomb]
        _ = ∑ k ∈ Finset.range (j + 1),
              ((-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose (m + 1 - k) (j + 1) : ℤ) +
                (-1 : ℤ) ^ (k + 1) * (Nat.choose j k : ℤ) *
                  (Nat.choose (m - k) (j + 1) : ℤ)) := Finset.sum_add_distrib.symm
        _ = ∑ k ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose (m - k) j : ℤ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm : k ≤ m := by
              rw [Finset.mem_range] at hk
              omega
            have hsub : m + 1 - k = m - k + 1 := by omega
            rw [hsub, Nat.choose_succ_succ (m - k) j, pow_succ]
            push_cast
            ring

/-- For `0 ≤ ℓ ≤ n`, the alternating binomial sum
`∑_{k = 0}^{\lfloor n / 2 \rfloor} (-1)^k \binom{ℓ}{k} \binom{n - k}{ℓ}` equals `1`. -/
theorem sum_neg_one_pow_choose_mul_choose_eq_one {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ∑ k ∈ Finset.range (n / 2 + 1),
      (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) = 1 := by
  have h1 :
      ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) =
        ∑ k ∈ Finset.range (max (n / 2) ℓ + 1),
          (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk hnot
    by_cases hkℓ : ℓ < k
    · simp [Nat.choose_eq_zero_of_lt hkℓ]
    · have hnk : n - k < ℓ := by omega
      simp [Nat.choose_eq_zero_of_lt hnk]
  have h2 :
      ∑ k ∈ Finset.range (ℓ + 1),
          (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) =
        ∑ k ∈ Finset.range (max (n / 2) ℓ + 1),
          (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range] at hnot
    have hkℓ : ℓ < k := by omega
    simp [Nat.choose_eq_zero_of_lt hkℓ]
  rw [h1, ← h2]
  exact sum_range_succ_neg_one_pow_choose_mul_choose hℓ

/-- For `0 ≤ ℓ ≤ n`, the alternating binomial sum
`∑_{k = 0}^{\min(\lfloor n / 2 \rfloor, ℓ)} (-1)^k \binom{n - k}{k} \binom{n - 2k}{ℓ - k}` equals
`1`. -/
theorem sum_neg_one_pow_choose_sub_mul_choose_eq_one {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ∑ k ∈ Finset.range (min (n / 2) ℓ + 1),
      (-1 : ℤ) ^ k * (Nat.choose (n - k) k : ℤ) * (Nat.choose (n - 2 * k) (ℓ - k) : ℤ) = 1 := by
  have htrim :
      ∑ k ∈ Finset.range (min (n / 2) ℓ + 1),
          (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk hnot
    have hkℓ : ℓ < k := by omega
    simp [Nat.choose_eq_zero_of_lt hkℓ]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (htrim.trans (sum_neg_one_pow_choose_mul_choose_eq_one hℓ))
  rw [Finset.mem_range] at hk
  have hkℓ : k ≤ ℓ := by omega
  have hsub : n - k - k = n - 2 * k := by omega
  have hmul : Nat.choose (n - k) ℓ * Nat.choose ℓ k =
      Nat.choose (n - k) k * Nat.choose (n - 2 * k) (ℓ - k) := by
    rw [← hsub]
    exact Nat.choose_mul hkℓ
  have hmulZ : (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) =
      (Nat.choose (n - k) k : ℤ) * (Nat.choose (n - 2 * k) (ℓ - k) : ℤ) := by
    have hmul' : Nat.choose ℓ k * Nat.choose (n - k) ℓ =
        Nat.choose (n - k) k * Nat.choose (n - 2 * k) (ℓ - k) := by
      rw [mul_comm, hmul]
    exact_mod_cast hmul'
  calc
    (-1 : ℤ) ^ k * (Nat.choose (n - k) k : ℤ) * (Nat.choose (n - 2 * k) (ℓ - k) : ℤ)
      = (-1 : ℤ) ^ k * ((Nat.choose (n - k) k : ℤ) * (Nat.choose (n - 2 * k) (ℓ - k) : ℤ)) := by
        ring
    _ = (-1 : ℤ) ^ k * ((Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ)) := by rw [← hmulZ]
    _ = (-1 : ℤ) ^ k * (Nat.choose ℓ k : ℤ) * (Nat.choose (n - k) ℓ : ℤ) := by ring

private lemma contDiffAt_iteratedDeriv_of_le {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {x : ℝ}
    {n m k : ℕ} (hf : ContDiffAt ℝ n f x) (hmk : m + k ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv k f) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) 𝕜).symm.contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (by exact_mod_cast hmk))

private lemma iteratedDeriv_iteratedDeriv {𝕜 : Type*} [RCLike 𝕜] (m k : ℕ) (f : ℝ → 𝕜) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- **Herden's derivative identity (pointwise `ContDiffAt` version).** If `f : ℝ → 𝕜` is `C^n` at
`x : ℝ`, then
`∑_{k = 0}^{\lfloor n / 2 \rfloor} (-1)^k \binom{n - k}{k} ([f^{(k)}]^2)^{(n - 2k)}(x) =
∑_{ℓ = 0}^n f^{(n - ℓ)}(x) f^{(ℓ)}(x)`. -/
theorem sum_neg_one_pow_choose_mul_iteratedDeriv_sq_of_contDiffAt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} {x : ℝ} (hf : ContDiffAt ℝ n f x) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜)) *
          iteratedDeriv (n - 2 * k) (fun y ↦ (iteratedDeriv k f y) ^ 2) x =
      ∑ ℓ ∈ Finset.range (n + 1), iteratedDeriv (n - ℓ) f x * iteratedDeriv ℓ f x := by
  have hterm :
      ∀ k ∈ Finset.range (n / 2 + 1),
        iteratedDeriv (n - 2 * k) (fun y ↦ (iteratedDeriv k f y) ^ 2) x =
          ∑ ℓ ∈ Finset.range (n + 1),
            (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0) *
              (iteratedDeriv (n - ℓ) f x * iteratedDeriv ℓ f x) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkn : k ≤ n - k := by omega
    have hmk : (n - 2 * k) + k ≤ n := by
      rw [Nat.two_mul, ← Nat.sub_sub, Nat.sub_add_cancel hkn]
      exact Nat.sub_le n k
    have hk_cd := contDiffAt_iteratedDeriv_of_le (m := n - 2 * k) hf hmk
    have hsq : (fun y ↦ (iteratedDeriv k f y) ^ 2) =
        fun y ↦ iteratedDeriv k f y * iteratedDeriv k f y := by
      ext y
      exact sq _
    rw [hsq, iteratedDeriv_fun_mul hk_cd hk_cd]
    have hreindex :
        ∑ i ∈ Finset.range (n - 2 * k + 1),
            (Nat.choose (n - 2 * k) i : 𝕜) * iteratedDeriv i (iteratedDeriv k f) x *
              iteratedDeriv (n - 2 * k - i) (iteratedDeriv k f) x =
          ∑ i ∈ Finset.range (n - 2 * k + 1),
            (Nat.choose (n - 2 * k) i : 𝕜) *
              (iteratedDeriv (n - (i + k)) f x * iteratedDeriv (i + k) f x) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv]
      have hsub : n - 2 * k - i + k = n - (i + k) := by omega
      rw [hsub]
      ring
    rw [hreindex]
    have hIco :
        ∑ i ∈ Finset.range (n - 2 * k + 1),
            (Nat.choose (n - 2 * k) i : 𝕜) *
              (iteratedDeriv (n - (i + k)) f x * iteratedDeriv (i + k) f x) =
          ∑ ℓ ∈ Finset.Ico k (n - k + 1),
            (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0) *
              (iteratedDeriv (n - ℓ) f x * iteratedDeriv ℓ f x) := by
      have hlen : n - k + 1 - k = n - 2 * k + 1 := by omega
      rw [Finset.sum_Ico_eq_sum_range, hlen]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [add_comm k i]
    rw [hIco]
    refine Finset.sum_subset ?_ fun ℓ hℓ hnot ↦ ?_
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hℓ
      rw [Finset.mem_Ico] at hnot
      by_cases hkℓ : k ≤ ℓ
      · have hgt : n - 2 * k < ℓ - k := by omega
        simp [hkℓ, Nat.choose_eq_zero_of_lt hgt]
      · simp [hkℓ]
  calc
    ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜)) *
          iteratedDeriv (n - 2 * k) (fun y ↦ (iteratedDeriv k f y) ^ 2) x
      = ∑ k ∈ Finset.range (n / 2 + 1),
          ∑ ℓ ∈ Finset.range (n + 1),
            ((-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜) *
              (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0)) *
              (iteratedDeriv (n - ℓ) f x * iteratedDeriv ℓ f x) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hterm k hk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring
    _ = ∑ ℓ ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜) *
              (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0)) *
            (iteratedDeriv (n - ℓ) f x * iteratedDeriv ℓ f x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ ℓ ∈ Finset.range (n + 1), iteratedDeriv (n - ℓ) f x * iteratedDeriv ℓ f x := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_range] at hℓ
        have hcoeff :
            ∑ k ∈ Finset.range (n / 2 + 1),
                (-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜) *
                  (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0) = 1 := by
          have hsub_sum :
              ∑ k ∈ Finset.range (min (n / 2) ℓ + 1),
                  (-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜) *
                    (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0) =
                ∑ k ∈ Finset.range (n / 2 + 1),
                  (-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜) *
                    (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0) := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
            rw [Finset.mem_range] at hk hnot
            have hnotle : ¬ k ≤ ℓ := by omega
            simp [hnotle]
          rw [← hsub_sum]
          have hclean :
              ∑ k ∈ Finset.range (min (n / 2) ℓ + 1),
                  (-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜) *
                    (if k ≤ ℓ then (Nat.choose (n - 2 * k) (ℓ - k) : 𝕜) else 0) =
                ((∑ k ∈ Finset.range (min (n / 2) ℓ + 1),
                    (-1 : ℤ) ^ k * (Nat.choose (n - k) k : ℤ) *
                      (Nat.choose (n - 2 * k) (ℓ - k) : ℤ) : ℤ) : 𝕜) := by
            push_cast
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            have hkℓ : k ≤ ℓ := by omega
            simp [hkℓ]
          rw [hclean, sum_neg_one_pow_choose_sub_mul_choose_eq_one (by omega), Int.cast_one]
        rw [hcoeff, one_mul]

/-- **Herden's derivative identity on an extended open interval `(a, b)`.** If `f : ℝ → 𝕜` is `C^n`
on `erealOpenInterval a b` and `x ∈ erealOpenInterval a b`, then
`∑_{k = 0}^{\lfloor n / 2 \rfloor} (-1)^k \binom{n - k}{k} ([f^{(k)}]^2)^{(n - 2k)}(x) =
∑_{ℓ = 0}^n f^{(n - ℓ)}(x) f^{(ℓ)}(x)`. -/
theorem sum_neg_one_pow_choose_mul_iteratedDeriv_sq {a b : EReal} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} {x : ℝ} (hf : ContDiffOn ℝ n f (erealOpenInterval a b))
    (hx : x ∈ erealOpenInterval a b) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        ((-1 : 𝕜) ^ k * (Nat.choose (n - k) k : 𝕜)) *
          iteratedDeriv (n - 2 * k) (fun y ↦ (iteratedDeriv k f y) ^ 2) x =
      ∑ ℓ ∈ Finset.range (n + 1), iteratedDeriv (n - ℓ) f x * iteratedDeriv ℓ f x :=
  sum_neg_one_pow_choose_mul_iteratedDeriv_sq_of_contDiffAt
    (hf.contDiffAt ((isOpen_erealOpenInterval a b).mem_nhds hx))

/-! ### Expansion of `2 f(x) f^{(n)}(x)` via generalized Lucas coefficients -/

/-- **Higher-order product-derivative identity (pointwise `ContDiffAt` version).** If `f : ℝ → 𝕜`
is `C^n` at `x : ℝ`, then
`2 f(x) f^{(n)}(x) = ∑_{k = 0}^{\lfloor n / 2 \rfloor} t_{n, k} ([f^{(k)}]^2)^{(n - 2k)}(x)`,
where `t_{n, k} = lucasDerivCoeff n k`. -/
theorem two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff_of_contDiffAt {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {f : ℝ → 𝕜} {x : ℝ} (hf : ContDiffAt ℝ n f x) :
    2 * f x * iteratedDeriv n f x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (lucasDerivCoeff n k : 𝕜) *
          iteratedDeriv (n - 2 * k) (fun y ↦ (iteratedDeriv k f y) ^ 2) x := by
  rcases n with _ | _ | m
  · simp [sq]
    ring
  · have h1 := sum_neg_one_pow_choose_mul_iteratedDeriv_sq_of_contDiffAt hf
    rw [show (1 : ℕ) / 2 + 1 = 1 from rfl, Finset.sum_range_one] at h1 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      iteratedDeriv_zero, Nat.sub_self, lucasDerivCoeff_zero_right le_rfl, Int.cast_one] at h1 ⊢
    rw [h1]
    ring
  · have h_full := sum_neg_one_pow_choose_mul_iteratedDeriv_sq_of_contDiffAt hf
    have hf' : ContDiffAt ℝ m (iteratedDeriv 1 f) x :=
      contDiffAt_iteratedDeriv_of_le hf (by omega)
    have h_inner := sum_neg_one_pow_choose_mul_iteratedDeriv_sq_of_contDiffAt hf'
    have h_inner_lhs :
        ∑ j ∈ Finset.range (m / 2 + 1),
            ((-1 : 𝕜) ^ j * (Nat.choose (m - j) j : 𝕜)) *
              iteratedDeriv (m - 2 * j) (fun y ↦ (iteratedDeriv j (iteratedDeriv 1 f) y) ^ 2) x =
          ∑ j ∈ Finset.range (m / 2 + 1),
            ((-1 : 𝕜) ^ j * (Nat.choose (m - j) j : 𝕜)) *
              iteratedDeriv (m - 2 * j) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_iteratedDeriv]
    have h_inner_rhs :
        ∑ r ∈ Finset.range (m + 1),
            iteratedDeriv (m - r) (iteratedDeriv 1 f) x *
              iteratedDeriv r (iteratedDeriv 1 f) x =
          ∑ r ∈ Finset.range (m + 1),
            iteratedDeriv (m + 1 - r) f x * iteratedDeriv (r + 1) f x := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv]
      have hsub : m - r + 1 = m + 1 - r := by omega
      rw [hsub]
    rw [h_inner_lhs, h_inner_rhs] at h_inner
    have hrhs_diff :
        2 * f x * iteratedDeriv (m + 2) f x =
          (∑ ℓ ∈ Finset.range (m + 3), iteratedDeriv (m + 2 - ℓ) f x * iteratedDeriv ℓ f x) -
            ∑ r ∈ Finset.range (m + 1),
              iteratedDeriv (m + 1 - r) f x * iteratedDeriv (r + 1) f x := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.sub_self, iteratedDeriv_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hrhs_diff, ← h_full, ← h_inner]
    have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
    rw [hdiv, Finset.sum_range_succ' _ (m / 2 + 1), Finset.sum_range_succ' _ (m / 2 + 1)]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      mul_zero, lucasDerivCoeff_zero_right (by omega : 1 ≤ m + 2), Int.cast_one]
    have hcombine :
        ∀ j ∈ Finset.range (m / 2 + 1),
          ((-1 : 𝕜) ^ (j + 1) * (Nat.choose (m + 2 - (j + 1)) (j + 1) : 𝕜)) *
              iteratedDeriv (m + 2 - 2 * (j + 1)) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x -
            ((-1 : 𝕜) ^ j * (Nat.choose (m - j) j : 𝕜)) *
              iteratedDeriv (m - 2 * j) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x =
          (lucasDerivCoeff (m + 2) (j + 1) : 𝕜) *
            iteratedDeriv (m + 2 - 2 * (j + 1)) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hord : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
      have hsub1 : m + 2 - (j + 1) - 1 = m - j := by omega
      have hsub2 : j + 1 - 1 = j := by omega
      rw [lucasDerivCoeff_of_pos_of_le (by omega) (by omega), hord, hsub1, hsub2, pow_succ]
      push_cast
      ring
    calc
      ((∑ j ∈ Finset.range (m / 2 + 1),
            ((-1 : 𝕜) ^ (j + 1) * (Nat.choose (m + 2 - (j + 1)) (j + 1) : 𝕜)) *
              iteratedDeriv (m + 2 - 2 * (j + 1)) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x) +
          iteratedDeriv (m + 2) (fun y ↦ (iteratedDeriv 0 f y) ^ 2) x) -
        ∑ j ∈ Finset.range (m / 2 + 1),
          ((-1 : 𝕜) ^ j * (Nat.choose (m - j) j : 𝕜)) *
            iteratedDeriv (m - 2 * j) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x
        = (∑ j ∈ Finset.range (m / 2 + 1),
            (((-1 : 𝕜) ^ (j + 1) * (Nat.choose (m + 2 - (j + 1)) (j + 1) : 𝕜)) *
                iteratedDeriv (m + 2 - 2 * (j + 1)) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x -
              ((-1 : 𝕜) ^ j * (Nat.choose (m - j) j : 𝕜)) *
                iteratedDeriv (m - 2 * j) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x)) +
          iteratedDeriv (m + 2) (fun y ↦ (iteratedDeriv 0 f y) ^ 2) x := by
          rw [Finset.sum_sub_distrib]
          ring
      _ = (∑ j ∈ Finset.range (m / 2 + 1),
            (lucasDerivCoeff (m + 2) (j + 1) : 𝕜) *
              iteratedDeriv (m + 2 - 2 * (j + 1)) (fun y ↦ (iteratedDeriv (j + 1) f y) ^ 2) x) +
          iteratedDeriv (m + 2) (fun y ↦ (iteratedDeriv 0 f y) ^ 2) x := by
          rw [Finset.sum_congr rfl hcombine]

/-- **Higher-order product-derivative identity on an extended open interval `(a, b)`.** If
`f : ℝ → 𝕜` is `C^n` on `erealOpenInterval a b` and
`x ∈ erealOpenInterval a b`, then
`2 f(x) f^{(n)}(x) = ∑_{k = 0}^{\lfloor n / 2 \rfloor} t_{n, k} ([f^{(k)}]^2)^{(n - 2k)}(x)`. -/
theorem two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff {a b : EReal} {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {f : ℝ → 𝕜} {x : ℝ}
    (hf : ContDiffOn ℝ n f (erealOpenInterval a b))
    (hx : x ∈ erealOpenInterval a b) :
    2 * f x * iteratedDeriv n f x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (lucasDerivCoeff n k : 𝕜) *
          iteratedDeriv (n - 2 * k) (fun y ↦ (iteratedDeriv k f y) ^ 2) x :=
  two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff_of_contDiffAt
    (hf.contDiffAt ((isOpen_erealOpenInterval a b).mem_nhds hx))

/-- Concrete specialization of `two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff` to `Real.exp` at
order `n = 3` on `(-∞, ∞)`: the weighted derivative sum evaluates to `2 \exp(x)^2`. -/
theorem sum_lucasDerivCoeff_iteratedDeriv_sq_exp_three (x : ℝ) :
    ∑ k ∈ Finset.range (3 / 2 + 1),
        (lucasDerivCoeff 3 k : ℝ) *
          iteratedDeriv (3 - 2 * k) (fun y ↦ (iteratedDeriv k Real.exp y) ^ 2) x =
      2 * Real.exp x * Real.exp x := by
  have hx : x ∈ erealOpenInterval ⊥ ⊤ := by simp
  have hf : ContDiffOn ℝ 3 Real.exp (erealOpenInterval ⊥ ⊤) :=
    Real.contDiff_exp.contDiffOn
  have hexp : ∀ m : ℕ, iteratedDeriv m Real.exp = Real.exp := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  rw [← two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff hf hx, hexp 3]

end Papers.arxiv_2509_14513
