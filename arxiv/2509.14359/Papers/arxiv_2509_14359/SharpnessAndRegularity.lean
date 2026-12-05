module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.MainTheorem
public import Papers.arxiv_2509_14359.SharpnessCounterexample

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.Rat

/-!
# Boundary Remarks and Scheme Regularity for Multiplicity Sum $2n + 2$

This module formalizes the boundary remarks and regularity characterization of Hakopian and
Khachatryan (*On the extension of a class of Hermite multivariate interpolation problems*,
`arXiv:2509.14359`), and re-exports the sharpness counterexample (`\eqref{avel}`) from
`Papers.arxiv_2509_14359.SharpnessCounterexample`:

1. **Remark 1.23**: for any bivariate scheme with non-increasing
   multiplicities, $n_1 + n_2 \le n + 1$ and $\sum_{i=1}^s n_i \le 2n + 1$ imply that
   $\mathcal{N}^2$ is a $(\le)$-scheme
   (`Papers.arxiv_2509_14359.schemeCard_le_of_add_le_of_sum_le_two_mul_add_one`), whereas
   adding a fifth simple point of multiplicity $1$ to $\mathcal{N}_{2m-1}$ or $\mathcal{N}_{2m}$
   yields a non-increasing scheme satisfying $n_1 + n_2 \le n + 1$ and
   $\sum_{i=1}^5 n_i = 2n + 2$ that is not a $(\le)$-scheme
   (`Papers.arxiv_2509_14359.not_le_scheme_add_simple_odd`,
   `Papers.arxiv_2509_14359.not_le_scheme_add_simple_one`,
   `Papers.arxiv_2509_14359.not_le_scheme_add_simple_even`).
2. **Corollary 2.2 and non-regular example**: a bivariate $(\le)$-scheme
   $\mathcal{N}^2$ with non-increasing multiplicities summing to $2n + 2$ is regular if and only
   if $n_6 > 0$ (equivalently $s \ge 6$ when all multiplicities are positive) and
   $n_1 + n_2 \le n + 1$
   (`Papers.arxiv_2509_14359.isRegular_iff_six_pos_and_add_le_of_sum_eq_two_mul_add_two`,
   `Papers.arxiv_2509_14359.isRegular_iff_six_le_and_add_le_of_sum_eq_two_mul_add_two`), and
   $\{2, 2, 2, 2, 2; 4\}^2$ is not regular
   (`Papers.arxiv_2509_14359.not_isRegular_five_double_four`).

## Main declarations

* `Papers.arxiv_2509_14359.schemeCard_le_of_add_le_of_sum_le_two_mul_add_one`:
  `Remark \ref{rem:2n+2}` (first claim: automatic $(\le)$-scheme under $\sum n_i \le 2n + 1$).
* `Papers.arxiv_2509_14359.not_le_scheme_add_simple_odd`,
  `Papers.arxiv_2509_14359.not_le_scheme_add_simple_one`,
  `Papers.arxiv_2509_14359.not_le_scheme_add_simple_even`:
  `Remark \ref{rem:2n+2}` (counterexamples for $\sum n_i = 2n + 2$).
* `Papers.arxiv_2509_14359.isRegular_iff_six_pos_and_add_le_of_sum_eq_two_mul_add_two`,
  `Papers.arxiv_2509_14359.isRegular_iff_six_le_and_add_le_of_sum_eq_two_mul_add_two`:
  `Corollary \ref{cor:2n+2}` (general and positive-multiplicity forms).
* `Papers.arxiv_2509_14359.not_isRegular_five_double_four`: non-regularity of
  $\{2, 2, 2, 2, 2; 4\}^2$.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{rem:2n+2}` (Remark 1.23, lines 446–453) —
    `Papers.arxiv_2509_14359.schemeCard_le_of_add_le_of_sum_le_two_mul_add_one`,
    `Papers.arxiv_2509_14359.not_le_scheme_add_simple_odd`,
    `Papers.arxiv_2509_14359.not_le_scheme_add_simple_one`,
    `Papers.arxiv_2509_14359.not_le_scheme_add_simple_even`
  * `\eqref{avel}` (Counterexample, lines 685–706) — re-exported from
    `Papers.arxiv_2509_14359.SharpnessCounterexample`
  * `\label{cor:2n+2}` (Corollary 2.2, lines 708–715) —
    `Papers.arxiv_2509_14359.isRegular_iff_six_pos_and_add_le_of_sum_eq_two_mul_add_two`,
    `Papers.arxiv_2509_14359.isRegular_iff_six_le_and_add_le_of_sum_eq_two_mul_add_two`,
    `Papers.arxiv_2509_14359.not_isRegular_five_double_four`

## Formalization notes

In `Corollary \ref{cor:2n+2}`, the condition $s \ge 6$ assumes positive multiplicities; allowing
zero multiplicities generalizes it faithfully to $0 < n_6$
(`isRegular_iff_six_pos_and_add_le_of_sum_eq_two_mul_add_two`), from which the positive-multiplicity
form (`isRegular_iff_six_le_and_add_le_of_sum_eq_two_mul_add_two`) follows immediately. For
`Remark \ref{rem:2n+2}` at $m = 1$ ($n = 1$), the sorted five-point scheme $\{1, 1, 1, 1, 0; 1\}^2$
(`not_le_scheme_add_simple_one`) complements the positive $m \ge 2$ odd family. All results are
proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section Remark2n2

/-- **Remark 1.23 (`\label{rem:2n+2}`, first claim)**: for any bivariate scheme
$\mathcal{N} = \{n_1, \ldots, n_s; n\}^2$ with non-increasing multiplicities, the conditions
$n_1 + n_2 \le n + 1$ and $\sum_{i=1}^s n_i \le 2n + 1$ imply that $\mathcal{N}^2$ is a
$(\le)$-scheme. -/
theorem schemeCard_le_of_add_le_of_sum_le_two_mul_add_one {s n : ℕ} (m : Fin s → ℕ)
    (hm : Antitone m) (hm12 : schemeMult m 0 + schemeMult m 1 ≤ n + 1)
    (hsum : ∑ i, m i ≤ 2 * n + 1) :
    schemeCard 2 m ≤ (n + 2).choose 2 := by
  have hreg : IsRegular ℚ n m :=
    (isRegular_iff_add_le_of_sum_le_two_mul_add_one m hm hsum).mpr hm12
  obtain ⟨x, _, hind⟩ := hreg
  exact schemeCard_le_of_isNSolvable m x ((isNIndependent_iff_isNSolvable m x).mp hind)

/-- **Remark 1.23 (`\label{rem:2n+2}`, odd degree $m \ge 2$)**: adding a fifth simple point of
multiplicity `1` to $\mathcal{N}_{2m-1} = \{m, m, m, m - 1; 2m - 1\}^2$ ($m \ge 2$) gives a
non-increasing positive scheme satisfying $n_1 + n_2 \le n + 1$ and $\sum_{i=1}^5 n_i = 2n + 2$
that is not a $(\le)$-scheme. -/
theorem not_le_scheme_add_simple_odd {m : ℕ} (hm : 2 ≤ m) :
    let mult : Fin 5 → ℕ := ![m, m, m, m - 1, 1]
    Antitone mult ∧ (∀ i, 1 ≤ mult i) ∧
      schemeMult mult 0 + schemeMult mult 1 ≤ (2 * m - 1) + 1 ∧
      (∑ i : Fin 5, mult i) = 2 * (2 * m - 1) + 2 ∧
      ((2 * m - 1) + 2).choose 2 < schemeCard 2 mult := by
  dsimp only
  have hanti : Antitone (![m, m, m, m - 1, 1] : Fin 5 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  have hpos : ∀ i : Fin 5, 1 ≤ (![m, m, m, m - 1, 1] : Fin 5 → ℕ) i := by
    intro i; fin_cases i <;> simp <;> omega
  have htri (a : ℕ) : 2 * tri a = a * (a + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  have hm0 : schemeMult (![m, m, m, m - 1, 1] : Fin 5 → ℕ) 0 = m := rfl
  have hm1 : schemeMult (![m, m, m, m - 1, 1] : Fin 5 → ℕ) 1 = m := rfl
  rw [hm0, hm1]
  simp only [schemeCard_def, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, pointParamCount_two, ← tri_eq_choose]
  have h1 := htri m
  have h2 := htri (m - 1)
  have h3 := htri ((2 * m - 1) + 1)
  have htri1 : tri 1 = 1 := rfl
  have hm1_sub : (m - 1) + 1 = m := by omega
  have hm2_sub : (2 * m - 1) + 1 = 2 * m := by omega
  refine ⟨hanti, hpos, by omega, by omega, ?_⟩
  rw [hm1_sub] at h2
  rw [hm2_sub] at h3 ⊢
  nlinarith

/-- **Remark 1.23 (`\label{rem:2n+2}`, odd boundary case $m = 1$, $n = 1$)**: sorting the
multiplicities obtained by adding a simple point of multiplicity `1` to
$\mathcal{N}_1 = \{1, 1, 1, 0; 1\}^2$ gives $\{1, 1, 1, 1, 0; 1\}^2$, a non-increasing scheme
satisfying $n_1 + n_2 \le 1 + 1$ and $\sum_{i=1}^5 n_i = 2 \cdot 1 + 2$ that is not a
$(\le)$-scheme. -/
theorem not_le_scheme_add_simple_one :
    let mult : Fin 5 → ℕ := ![1, 1, 1, 1, 0]
    Antitone mult ∧
      schemeMult mult 0 + schemeMult mult 1 ≤ 1 + 1 ∧
      (∑ i : Fin 5, mult i) = 2 * 1 + 2 ∧
      (1 + 2).choose 2 < schemeCard 2 mult := by
  dsimp only
  have hanti : Antitone (![1, 1, 1, 1, 0] : Fin 5 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hanti, by decide, by simp [Fin.sum_univ_five], ?_⟩
  simp [schemeCard_def, Fin.sum_univ_five, pointParamCount_two, tri_def]

/-- **Remark 1.23 (`\label{rem:2n+2}`, even degree $m \ge 1$)**: adding a fifth simple point of
multiplicity `1` to $\mathcal{N}_{2m} = \{m + 1, m, m, m; 2m\}^2$ ($m \ge 1$) gives a
non-increasing positive scheme satisfying $n_1 + n_2 \le n + 1$ and $\sum_{i=1}^5 n_i = 2n + 2$
that is not a $(\le)$-scheme. -/
theorem not_le_scheme_add_simple_even {m : ℕ} (hm : 1 ≤ m) :
    let mult : Fin 5 → ℕ := ![m + 1, m, m, m, 1]
    Antitone mult ∧ (∀ i, 1 ≤ mult i) ∧
      schemeMult mult 0 + schemeMult mult 1 ≤ 2 * m + 1 ∧
      (∑ i : Fin 5, mult i) = 2 * (2 * m) + 2 ∧
      (2 * m + 2).choose 2 < schemeCard 2 mult := by
  dsimp only
  have hanti : Antitone (![m + 1, m, m, m, 1] : Fin 5 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hpos : ∀ i : Fin 5, 1 ≤ (![m + 1, m, m, m, 1] : Fin 5 → ℕ) i := by
    intro i; fin_cases i <;> simp <;> omega
  have htri (a : ℕ) : 2 * tri a = a * (a + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  have hm0 : schemeMult (![m + 1, m, m, m, 1] : Fin 5 → ℕ) 0 = m + 1 := rfl
  have hm1 : schemeMult (![m + 1, m, m, m, 1] : Fin 5 → ℕ) 1 = m := rfl
  rw [hm0, hm1]
  simp only [schemeCard_def, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, pointParamCount_two, ← tri_eq_choose]
  have h1 := htri (m + 1)
  have h2 := htri m
  have h3 := htri (2 * m + 1)
  have htri1 : tri 1 = 1 := rfl
  refine ⟨hanti, hpos, by omega, by omega, ?_⟩
  nlinarith

end Remark2n2

section Corollary2n2

private lemma bivariate_linear_decomp_reg {K : Type*} [Field K]
    (α : MvPolynomial (Fin 2) K) (hα : α.totalDegree = 1) :
    α = C (α.coeff (Finsupp.single 0 1)) * X 0 +
      C (α.coeff (Finsupp.single 1 1)) * X 1 + C (α.coeff 0) := by
  ext μ
  have hadd (p q : MvPolynomial (Fin 2) K) : (p + q).coeff μ = p.coeff μ + q.coeff μ :=
    map_add (lcoeff K μ) p q
  rw [hadd, hadd, coeff_C, ← smul_eq_C_mul, ← smul_eq_C_mul, coeff_smul, coeff_smul, coeff_X,
    coeff_X, smul_eq_mul, smul_eq_mul]
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  · by_cases hμs0 : μ = Finsupp.single 0 1
    · subst hμs0
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [hne0, hne1]
    · by_cases hμs1 : μ = Finsupp.single 1 1
      · subst hμs1
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [hne0, hne1]
      · have hnot : μ ∉ α.support := by
          intro hmem
          have hd := (le_totalDegree hmem).trans_eq hα
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
          rcases hm0 : μ 0 with _ | _ | _
          · rcases hm1 : μ 1 with _ | _ | _
            · exact hμ0 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · exact hμs1 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · omega
          · rcases hm1 : μ 1 with _ | _
            · exact hμs0 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · omega
          · omega
        rw [notMem_support_iff.mp hnot]
        simp [Ne.symm hμ0, Ne.symm hμs0, Ne.symm hμs1]

private lemma two_conics_proportional_of_five_no_three_collinear {K : Type*} [Field K]
    [CharZero K] (z : Fin 5 → (Fin 2 → K)) (hz_inj : Function.Injective z)
    (hz_no3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
        ¬ (eval (z a) α = 0 ∧ eval (z b) α = 0 ∧ eval (z c) α = 0))
    (β₁ β₂ : MvPolynomial (Fin 2) K) (hβ₁ : β₁.totalDegree = 2) (hβ₂ : β₂.totalDegree = 2)
    (hvan₁ : ∀ a : Fin 5, eval (z a) β₁ = 0) (hvan₂ : ∀ a : Fin 5, eval (z a) β₂ = 0) :
    ∃ c : K, β₂ = C c * β₁ := by
  classical
  by_contra hnot_prop
  obtain ⟨L₀₁, hL₀₁_deg, hL₀₁_0, hL₀₁_1⟩ := exists_line_through_two (z 0) (z 1)
  let p_star : Fin 2 → K := (2 : K) • z 1 - z 0
  have hp_star_L₀₁ : eval p_star L₀₁ = 0 := by
    have hlin := bivariate_linear_decomp_reg L₀₁ hL₀₁_deg
    rw [hlin] at hL₀₁_0 hL₀₁_1 ⊢
    simp only [map_add, map_mul, eval_C, eval_X, p_star, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hL₀₁_0 hL₀₁_1 ⊢
    linear_combination 2 * hL₀₁_1 - hL₀₁_0
  have hp_star_ne0 : p_star ≠ z 0 := by
    intro h
    have hdiff : (2 : K) • (z 1 - z 0) = 0 := by
      have : p_star - z 0 = 0 := sub_eq_zero.mpr h
      ext r
      have hr := congrFun this r
      simp only [p_star, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
      linear_combination hr
    have hz01 : z 1 = z 0 := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left two_ne_zero)
    exact (hz_inj.ne (by decide : (1 : Fin 5) ≠ 0)) hz01
  have hp_star_ne1 : p_star ≠ z 1 := by
    intro h
    have hdiff : z 1 - z 0 = 0 := by
      have : p_star - z 1 = 0 := sub_eq_zero.mpr h
      ext r
      have hr := congrFun this r
      simp only [p_star, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
      linear_combination hr
    exact (hz_inj.ne (by decide : (1 : Fin 5) ≠ 0)) (sub_eq_zero.mp hdiff)
  let v₁ : K := eval p_star β₁
  let v₂ : K := eval p_star β₂
  let γ : MvPolynomial (Fin 2) K :=
    if v₁ = 0 then β₁ else C v₁ * β₂ - C v₂ * β₁
  have hγ_ne : γ ≠ 0 := by
    dsimp only [γ]
    split_ifs with hv₁
    · intro h0; rw [h0, totalDegree_zero] at hβ₁; omega
    · intro h0
      apply hnot_prop
      refine ⟨v₂ * v₁⁻¹, ?_⟩
      have h1 := sub_eq_zero.mp h0
      have h2 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ C v₁⁻¹ * p) h1
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv₁, map_one, one_mul,
        ← mul_assoc, ← map_mul, mul_comm v₁⁻¹ v₂] at h2
      exact h2
  have hγ_deg : γ.totalDegree ≤ 2 := by
    dsimp only [γ]
    split_ifs with hv₁
    · exact hβ₁.le
    · refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, hβ₂])
      · exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, hβ₁])
  have hγ_pstar : eval p_star γ = 0 := by
    dsimp only [γ]
    split_ifs with hv₁
    · exact hv₁
    · simp only [map_sub, map_mul, eval_C, v₁, v₂]; ring
  have hγ_van (a : Fin 5) : eval (z a) γ = 0 := by
    dsimp only [γ]
    split_ifs with hv₁
    · exact hvan₁ a
    · simp only [map_sub, map_mul, eval_C, hvan₁ a, hvan₂ a, mul_zero, sub_self]
  let m₃ : Fin 3 → ℕ := fun _ ↦ 1
  let x₃ : Fin 3 → (Fin 2 → K) := ![z 0, z 1, p_star]
  have hx₃_inj : Function.Injective x₃ := by
    have h01 : x₃ 0 ≠ x₃ 1 := hz_inj.ne (by decide : (0 : Fin 5) ≠ 1)
    have h02 : x₃ 0 ≠ x₃ 2 := hp_star_ne0.symm
    have h12 : x₃ 1 ≠ x₃ 2 := hp_star_ne1.symm
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (hij : x₃ 0 = x₃ 1) h01
    · exact absurd (hij : x₃ 0 = x₃ 2) h02
    · exact absurd (hij : x₃ 1 = x₃ 0) h01.symm
    · rfl
    · exact absurd (hij : x₃ 1 = x₃ 2) h12
    · exact absurd (hij : x₃ 2 = x₃ 0) h02.symm
    · exact absurd (hij : x₃ 2 = x₃ 1) h12.symm
    · rfl
  have hx₃_col : ∀ i : Fin 3, eval (x₃ i) L₀₁ = 0 := by
    intro i
    fin_cases i <;> simp [x₃, hL₀₁_0, hL₀₁_1, hp_star_L₀₁]
  have hγ_deg2 : γ ∈ restrictTotalDegree (Fin 2) K 2 :=
    (mem_restrictTotalDegree _ _ _).mpr hγ_deg
  have hγ_van3 : ∀ i (α : Fin 2 →₀ ℕ), α.degree < m₃ i →
      eval (x₃ i) (multiPDeriv α γ) = 0 := by
    intro i α hα
    have hα0 : α = 0 := Finsupp.ext fun r ↦
      Nat.eq_zero_of_le_zero ((Finsupp.le_degree r α).trans (by dsimp [m₃] at hα; omega))
    subst hα0
    rw [multiPDeriv_zero]
    fin_cases i <;> simp [x₃, hγ_van 0, hγ_van 1, hγ_pstar]
  obtain ⟨q, hq_deg, hγ_mul, _⟩ :=
    vanish_eq_mul_of_collinear_sum_eq m₃ x₃ hx₃_inj L₀₁ hL₀₁_deg (by simp [m₃]) hx₃_col
      hγ_deg2 hγ_van3
  have hq_ne : q ≠ 0 := fun h0 ↦ hγ_ne (by rw [hγ_mul, h0, mul_zero])
  have hq_deg_le1 : q.totalDegree ≤ 1 := (mem_restrictTotalDegree _ _ _).mp hq_deg
  have hq_van_234 (a : Fin 5) (ha2 : a = 2 ∨ a = 3 ∨ a = 4) : eval (z a) q = 0 := by
    have hL_ne : eval (z a) L₀₁ ≠ 0 := by
      intro hLa
      rcases ha2 with rfl | rfl | rfl
      · exact hz_no3 0 1 2 (by decide) (by decide) (by decide) L₀₁ hL₀₁_deg
          ⟨hL₀₁_0, hL₀₁_1, hLa⟩
      · exact hz_no3 0 1 3 (by decide) (by decide) (by decide) L₀₁ hL₀₁_deg
          ⟨hL₀₁_0, hL₀₁_1, hLa⟩
      · exact hz_no3 0 1 4 (by decide) (by decide) (by decide) L₀₁ hL₀₁_deg
          ⟨hL₀₁_0, hL₀₁_1, hLa⟩
    have h0 := hγ_van a
    rw [hγ_mul, map_mul, mul_eq_zero] at h0
    exact h0.resolve_left hL_ne
  have hq_deg1 : q.totalDegree = 1 := by
    rcases Nat.eq_zero_or_pos q.totalDegree with hq0 | hq_pos
    · have hc_eq : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hq0
      have hvan2 : eval (z 2) (C (q.coeff 0)) = 0 := hc_eq ▸ hq_van_234 2 (Or.inl rfl)
      rw [eval_C] at hvan2
      exact absurd (hc_eq.trans (by rw [hvan2, map_zero])) hq_ne
    · omega
  exact hz_no3 2 3 4 (by decide) (by decide) (by decide) q hq_deg1
    ⟨hq_van_234 2 (Or.inl rfl), hq_van_234 3 (Or.inr (Or.inl rfl)),
      hq_van_234 4 (Or.inr (Or.inr rfl))⟩

private lemma exists_general_position_two (s : ℕ) (K : Type*) [Field K] [CharZero K]
    [DecidableEq K] :
    ∃ x : Fin s → (Fin 2 → K),
      Function.Injective x ∧
      (∀ i j l : Fin s, i ≠ j → i ≠ l → j ≠ l →
        ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
          ¬ (eval (x i) α = 0 ∧ eval (x j) α = 0 ∧ eval (x l) α = 0)) ∧
      (∀ β : MvPolynomial (Fin 2) K, β.totalDegree = 2 →
        (Finset.univ.filter fun i : Fin s ↦ eval (x i) β = 0).card ≤ 5) := by
  classical
  induction s with
  | zero =>
    refine ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, fun β _ ↦ ?_⟩
    simp
  | succ r ih =>
    obtain ⟨y, hy_inj, hy_col, hy_con⟩ := ih
    let badPtPolys : Finset (MvPolynomial (Fin 2) K) :=
      Finset.univ.image fun i : Fin r ↦ X 0 - C (y i 0)
    let badLinePolys : Finset (MvPolynomial (Fin 2) K) :=
      (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 < p.2).image fun p ↦
        Classical.choose (exists_line_through_two (y p.1) (y p.2))
    let badConicPolys : Finset (MvPolynomial (Fin 2) K) :=
      (Finset.univ.powersetCard 5).attach.image
        fun (T : {s : Finset (Fin r) // s ∈ Finset.univ.powersetCard 5}) ↦
          let e : Fin 5 ≃ T.1 :=
            (Fintype.equivFinOfCardEq ((Fintype.card_coe T.1).trans
              (Finset.mem_powersetCard.mp T.2).2)).symm
          Classical.choose (exists_conic_through_five (fun a ↦ y (e a).1))
    let allBad : Finset (MvPolynomial (Fin 2) K) :=
      badPtPolys ∪ (badLinePolys ∪ badConicPolys)
    have hall_ne : ∀ f ∈ allBad, f ≠ 0 := by
      intro f hf
      rcases Finset.mem_union.mp hf with h1 | h23
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        intro h0
        have hcf := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 0 1)) h0
        rw [coeff_sub, coeff_X, coeff_C] at hcf
        simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at hcf
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h2
          have hd := (Classical.choose_spec (exists_line_through_two (y p.1) (y p.2))).1
          intro h0; rw [h0, totalDegree_zero] at hd; exact absurd hd (by decide)
        · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h3
          let e : Fin 5 ≃ T.1 :=
            (Fintype.equivFinOfCardEq ((Fintype.card_coe T.1).trans
              (Finset.mem_powersetCard.mp T.2).2)).symm
          have hd := (Classical.choose_spec (exists_conic_through_five (fun a ↦ y (e a).1))).1
          intro h0; rw [h0, totalDegree_zero] at hd; exact absurd hd (by decide)
    let P : MvPolynomial (Fin 2) K := ∏ f ∈ allBad, f
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hall_ne
    have hpt_ex : ¬ ∀ pt : Fin 2 → K, eval pt P = 0 := fun h ↦ hP_ne (MvPolynomial.funext h)
    push Not at hpt_ex
    obtain ⟨pt, hpt⟩ := hpt_ex
    have hpt_each : ∀ f ∈ allBad, eval pt f ≠ 0 := by
      intro f hf hev
      apply hpt; dsimp only [P]; rw [map_prod]; exact Finset.prod_eq_zero hf hev
    let x : Fin (r + 1) → (Fin 2 → K) := Fin.snoc y pt
    have hx_inj : Function.Injective x := by
      intro a b hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => rfl
        | cast j =>
          exfalso; simp only [x, Fin.snoc_last, Fin.snoc_castSucc] at hab
          have hmem : X 0 - C (y j 0) ∈ allBad :=
            Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
          apply hpt_each _ hmem; simp [hab]
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          exfalso; simp only [x, Fin.snoc_last, Fin.snoc_castSucc] at hab
          have hmem : X 0 - C (y i 0) ∈ allBad :=
            Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
          apply hpt_each _ hmem; simp [hab]
        | cast j =>
          simp only [x, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hy_inj hab)
    have hline_pt : ∀ a b : Fin r, a < b → ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
        ¬ (eval (y a) α = 0 ∧ eval (y b) α = 0 ∧ eval pt α = 0) := by
      intro a b hab α hα ⟨ha_ev, hb_ev, hpt_ev⟩
      let L_ab := Classical.choose (exists_line_through_two (y a) (y b))
      obtain ⟨hLab_deg, hLab_a, hLab_b⟩ :=
        Classical.choose_spec (exists_line_through_two (y a) (y b))
      obtain ⟨La, hLa_sub, hLa_eq⟩ := exists_affineSubspace_eq_zeroSet α hα
      obtain ⟨Lb, hLb_sub, hLb_eq⟩ := exists_affineSubspace_eq_zeroSet L_ab hLab_deg
      have hy_ab_ne : y a ≠ y b := hy_inj.ne (Fin.ne_of_lt hab)
      have hLa_le : affineSpan K ({y a, y b} : Set (Fin 2 → K)) ≤ La := by
        rw [affineSpan_le]
        rintro z (rfl | hzb)
        · exact (hLa_eq _).mpr ha_ev
        · rw [Set.mem_singleton_iff.mp hzb]; exact (hLa_eq _).mpr hb_ev
      have hLb_le : affineSpan K ({y a, y b} : Set (Fin 2 → K)) ≤ Lb := by
        rw [affineSpan_le]
        rintro z (rfl | hzb)
        · exact (hLb_eq _).mpr hLab_a
        · rw [Set.mem_singleton_iff.mp hzb]; exact (hLb_eq _).mpr hLab_b
      have hspan_dim :
          Module.finrank K (affineSpan K ({y a, y b} : Set (Fin 2 → K))).direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair]
        exact finrank_span_singleton (vsub_ne_zero.mpr hy_ab_ne)
      have hLa_eq_span : affineSpan K ({y a, y b} : Set (Fin 2 → K)) = La :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
          (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hLa_le)
            (hspan_dim.trans hLa_sub.symm))
          ⟨y a, subset_affineSpan K _ (by simp)⟩ hLa_le
      have hLb_eq_span : affineSpan K ({y a, y b} : Set (Fin 2 → K)) = Lb :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
          (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hLb_le)
            (hspan_dim.trans hLb_sub.symm))
          ⟨y a, subset_affineSpan K _ (by simp)⟩ hLb_le
      have hpt_Lab : eval pt L_ab = 0 :=
        (hLb_eq pt).mp (hLb_eq_span ▸ hLa_eq_span ▸ (hLa_eq pt).mpr hpt_ev)
      have hmem : L_ab ∈ allBad :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
          (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩))))
      exact hpt_each L_ab hmem hpt_Lab
    have hx_col : ∀ i j l : Fin (r + 1), i ≠ j → i ≠ l → j ≠ l →
        ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
          ¬ (eval (x i) α = 0 ∧ eval (x j) α = 0 ∧ eval (x l) α = 0) := by
      intro i j l hij hil hjl α hα ⟨hi_ev, hj_ev, hl_ev⟩
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact hij rfl
        | cast jb =>
          cases l using Fin.lastCases with
          | last => exact hil rfl
          | cast lb =>
            simp only [x, Fin.snoc_last, Fin.snoc_castSucc] at hi_ev hj_ev hl_ev
            rcases lt_or_gt_of_ne (fun h : jb = lb ↦ hjl (congrArg Fin.castSucc h)) with hlt | hgt
            · exact hline_pt jb lb hlt α hα ⟨hj_ev, hl_ev, hi_ev⟩
            · exact hline_pt lb jb hgt α hα ⟨hl_ev, hj_ev, hi_ev⟩
      | cast ib =>
        cases j using Fin.lastCases with
        | last =>
          cases l using Fin.lastCases with
          | last => exact hjl rfl
          | cast lb =>
            simp only [x, Fin.snoc_last, Fin.snoc_castSucc] at hi_ev hj_ev hl_ev
            rcases lt_or_gt_of_ne (fun h : ib = lb ↦ hil (congrArg Fin.castSucc h)) with hlt | hgt
            · exact hline_pt ib lb hlt α hα ⟨hi_ev, hl_ev, hj_ev⟩
            · exact hline_pt lb ib hgt α hα ⟨hl_ev, hi_ev, hj_ev⟩
        | cast jb =>
          cases l using Fin.lastCases with
          | last =>
            simp only [x, Fin.snoc_last, Fin.snoc_castSucc] at hi_ev hj_ev hl_ev
            rcases lt_or_gt_of_ne (fun h : ib = jb ↦ hij (congrArg Fin.castSucc h)) with hlt | hgt
            · exact hline_pt ib jb hlt α hα ⟨hi_ev, hj_ev, hl_ev⟩
            · exact hline_pt jb ib hgt α hα ⟨hj_ev, hi_ev, hl_ev⟩
          | cast lb =>
            simp only [x, Fin.snoc_castSucc] at hi_ev hj_ev hl_ev
            exact hy_col ib jb lb (fun h ↦ hij (congrArg Fin.castSucc h))
              (fun h ↦ hil (congrArg Fin.castSucc h)) (fun h ↦ hjl (congrArg Fin.castSucc h))
              α hα ⟨hi_ev, hj_ev, hl_ev⟩
    refine ⟨x, hx_inj, hx_col, ?_⟩
    intro β hβ
    let S := Finset.univ.filter fun i : Fin (r + 1) ↦ eval (x i) β = 0
    by_contra hgt5
    change ¬ S.card ≤ 5 at hgt5
    have hcard_ge6 : 6 ≤ S.card := by omega
    by_cases hlast : Fin.last r ∈ S
    · have herase_card : 5 ≤ (S.erase (Fin.last r)).card := by
        rw [Finset.card_erase_of_mem hlast]
        omega
      obtain ⟨T0, hT0_sub, hT0_card⟩ := Finset.exists_subset_card_eq herase_card
      let T : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ j.castSucc ∈ T0
      have hT_bij : T.card = T0.card := by
        refine Finset.card_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_
        · intro j hj; exact (Finset.mem_filter.mp hj).2
        · intro a _ b _ h; exact Fin.castSucc_inj.mp h
        · intro u hu
          have hu_ne : u ≠ Fin.last r := (Finset.mem_erase.mp (hT0_sub hu)).1
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hu_ne
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      have hT_card5 : T.card = 5 := hT_bij.trans hT0_card
      have hT_pow : T ∈ Finset.univ.powersetCard 5 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card5⟩
      let e : Fin 5 ≃ T :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans
          (Finset.mem_powersetCard.mp hT_pow).2)).symm
      let β_T := Classical.choose (exists_conic_through_five (fun a ↦ y (e a).1))
      obtain ⟨hβT_deg, hβT_van⟩ :=
        Classical.choose_spec (exists_conic_through_five (fun a ↦ y (e a).1))
      have hβ_pt : eval pt β = 0 := by
        simpa [x] using (Finset.mem_filter.mp hlast).2
      have hβT_pt : eval pt β_T ≠ 0 := by
        have hmem : β_T ∈ allBad :=
          Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
            (Finset.mem_image.mpr ⟨⟨T, hT_pow⟩, Finset.mem_attach _ _, rfl⟩))))
        exact hpt_each β_T hmem
      have hβ_van_T : ∀ a : Fin 5, eval (y (e a).1) β = 0 := by
        intro a
        have ha_mem : (e a).1 ∈ T := (e a).2
        have ha_T0 : (e a).1.castSucc ∈ T0 := (Finset.mem_filter.mp ha_mem).2
        have ha_S : (e a).1.castSucc ∈ S := Finset.mem_of_mem_erase (hT0_sub ha_T0)
        simpa [x] using (Finset.mem_filter.mp ha_S).2
      have h5_inj : Function.Injective (fun a : Fin 5 ↦ y (e a).1) :=
        fun a b h ↦ e.injective (Subtype.ext (hy_inj h))
      have h5_no3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
          ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
            ¬ (eval (y (e a).1) α = 0 ∧ eval (y (e b).1) α = 0 ∧ eval (y (e c).1) α = 0) := by
        intro a b c hab hac hbc α hα
        exact hy_col (e a).1 (e b).1 (e c).1
          (fun h ↦ hab (e.injective (Subtype.ext h)))
          (fun h ↦ hac (e.injective (Subtype.ext h)))
          (fun h ↦ hbc (e.injective (Subtype.ext h))) α hα
      obtain ⟨c, hc_eq⟩ :=
        two_conics_proportional_of_five_no_three_collinear (fun a ↦ y (e a).1) h5_inj h5_no3
          β β_T hβ hβT_deg hβ_van_T hβT_van
      exact hβT_pt (by rw [hc_eq, map_mul, hβ_pt, mul_zero])
    · let S' : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ eval (y j) β = 0
      have hS'_eq : S.card = S'.card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i.1, ?_⟩) ?_ ?_ ?_
        · have hne : i ≠ Fin.last r := fun h ↦ hlast (h ▸ hi)
          have := i.2
          have : i.1 ≠ r := fun h0 ↦ hne (Fin.ext h0)
          omega
        · intro i hi
          have hne : i ≠ Fin.last r := fun h ↦ hlast (h ▸ hi)
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
          have hev : eval (y j) β = 0 := by simpa [x] using (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
        · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j hj
          exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [x] using (Finset.mem_filter.mp hj).2⟩, rfl⟩
      have hle5 : S'.card ≤ 5 := hy_con β hβ
      omega

/-- **Corollary 2.2 (`\label{cor:2n+2}`, general multiplicity-0-compatible form)**: suppose a
bivariate $(\le)$-scheme $\mathcal{N} = \{n_1, \ldots, n_s; n\}^2$ with non-increasing
multiplicities satisfies $\sum_{i=1}^s n_i = 2n + 2$. Then $\mathcal{N}$ is regular if and only
if $n_6 > 0$ and $n_1 + n_2 \le n + 1$. -/
theorem isRegular_iff_six_pos_and_add_le_of_sum_eq_two_mul_add_two {s n : ℕ} {K : Type*}
    [Field K] [CharZero K] (m : Fin s → ℕ) (hm : Antitone m)
    (hcard : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i = 2 * n + 2) :
    IsRegular K n m ↔ 0 < schemeMult m 5 ∧ schemeMult m 0 + schemeMult m 1 ≤ n + 1 := by
  classical
  constructor
  · intro hreg
    obtain ⟨h12, h15⟩ := regular_scheme_bounds m hreg
    refine ⟨?_, h12⟩
    by_contra hm5_not
    have hm5_zero : schemeMult m 5 = 0 := by omega
    have hzero_ge5 : ∀ i : Fin s, 5 ≤ i.1 → m i = 0 := by
      intro i hi5
      have hs5 : 5 < s := by omega
      have h5 : m ⟨5, hs5⟩ = 0 := by rw [← schemeMult_lt m hs5]; exact hm5_zero
      have hle : m i ≤ m ⟨5, hs5⟩ := hm (Fin.mk_le_mk.mpr hi5)
      omega
    let L5 : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ i.1 < 5
    have hsum_L5 : (∑ i : Fin s, m i) = ∑ i ∈ L5, m i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ L5) fun i _ hi ↦ ?_
      have hge5 : 5 ≤ i.1 := by
        by_contra hlt5
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      exact hzero_ge5 i hge5
    have himg_sub : L5.image Fin.val ⊆ Finset.range 5 := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hsum_le5 : ∑ i ∈ L5, m i ≤ ∑ j ∈ Finset.range 5, schemeMult m j := by
      calc
        ∑ i ∈ L5, m i = ∑ i ∈ L5, schemeMult m i.1 :=
          Finset.sum_congr rfl fun i _ ↦ (schemeMult_lt m i.2).symm
        _ = ∑ j ∈ L5.image Fin.val, schemeMult m j :=
          (Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)).symm
        _ ≤ ∑ j ∈ Finset.range 5, schemeMult m j := Finset.sum_le_sum_of_subset himg_sub
    omega
  · rintro ⟨hm5_pos, hm12⟩
    have hs6 : 6 ≤ s := by
      by_contra hlt6
      have h0 : schemeMult m 5 = 0 := schemeMult_of_le m (by omega)
      omega
    have hm_first6 : ∀ i : Fin s, i.1 < 6 → 1 ≤ m i := by
      intro i hi6
      have hs5 : 5 < s := by omega
      have h5_pos : 0 < m ⟨5, hs5⟩ := by rw [← schemeMult_lt m hs5]; exact hm5_pos
      have hle : m ⟨5, hs5⟩ ≤ m i := hm (Fin.mk_le_mk.mpr (by omega))
      omega
    obtain ⟨x, hx, hno3, hno6⟩ := exists_general_position_two s K
    have hline : SatisfiesLineCond 2 n m x := by
      rw [satisfiesLineCond_two_iff]
      intro α hα
      let S := Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0
      have hS_le2 : S.card ≤ 2 := by
        by_contra hgt2
        obtain ⟨U, hU_sub, hU3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
        obtain ⟨a, b, c, hab, hac, hbc, hU_eq⟩ := Finset.card_eq_three.mp hU3
        rw [hU_eq] at hU_sub
        exact hno3 a b c hab hac hbc α hα
          ⟨(Finset.mem_filter.mp (hU_sub (by simp))).2,
            (Finset.mem_filter.mp (hU_sub (by simp))).2,
            (Finset.mem_filter.mp (hU_sub (by simp))).2⟩
      have hcnt : curveCount m x α = ∑ i ∈ S, m i := by
        rw [curveCount_def, Finset.sum_filter]
      rw [hcnt]
      rcases hSc : S.card with _ | _ | _ | _
      · have hS := Finset.card_eq_zero.mp hSc; rw [hS]; simp
      · obtain ⟨i₀, hS⟩ := Finset.card_eq_one.mp hSc
        rw [hS, Finset.sum_singleton]
        have hs0 : 0 < s := by omega
        have hle0 : m i₀ ≤ schemeMult m 0 := by
          rw [schemeMult_lt _ hs0]; exact hm (Nat.zero_le i₀.1)
        omega
      · obtain ⟨i₁, i₂, hne12, hS⟩ := Finset.card_eq_two.mp hSc
        rw [hS, Finset.sum_pair hne12]
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
        · have hs0 : 0 < s := by omega
          have hs1 : 1 < s := by omega
          have h1 : m i₁ ≤ schemeMult m 0 := by
            rw [schemeMult_lt _ hs0]; exact hm (Nat.zero_le i₁.1)
          have h2 : m i₂ ≤ schemeMult m 1 := by
            rw [schemeMult_lt _ hs1]; exact hm (Fin.mk_le_mk.mpr (by omega))
          omega
        · have hs0 : 0 < s := by omega
          have hs1 : 1 < s := by omega
          have h1 : m i₂ ≤ schemeMult m 0 := by
            rw [schemeMult_lt _ hs0]; exact hm (Nat.zero_le i₂.1)
          have h2 : m i₁ ≤ schemeMult m 1 := by
            rw [schemeMult_lt _ hs1]; exact hm (Fin.mk_le_mk.mpr (by omega))
          omega
      · omega
    have hconic : SatisfiesConicCond 2 n m x := by
      rw [satisfiesConicCond_two_iff]
      intro β hβ
      let S := Finset.univ.filter fun i : Fin s ↦ eval (x i) β = 0
      have hS_le5 : S.card ≤ 5 := hno6 β hβ
      let f6 : Fin 6 → Fin s := fun j ↦ ⟨j.1, by omega⟩
      have hf6_inj : Function.Injective f6 := fun a b h ↦
        Fin.ext (by simpa [f6] using congrArg Fin.val h)
      let F6 : Finset (Fin s) := Finset.univ.image f6
      have hF6_card : F6.card = 6 := by
        rw [Finset.card_image_of_injective _ hf6_inj, Finset.card_univ, Fintype.card_fin]
      have hex_out : ∃ j ∈ F6, j ∉ S := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card (show F6 ⊆ S from hall)
        omega
      obtain ⟨j_out, hj_in, hj_out⟩ := hex_out
      obtain ⟨k6, _, rfl⟩ := Finset.mem_image.mp hj_in
      have hsub : S ⊆ Finset.univ.erase (f6 k6) := fun i hi ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hj_out (h ▸ hi), Finset.mem_univ i⟩
      have hcnt : curveCount m x β = ∑ i ∈ S, m i := by
        rw [curveCount_def, Finset.sum_filter]
      rw [hcnt]
      have hsum_erase :
          ∑ i ∈ Finset.univ.erase (f6 k6), m i + m (f6 k6) = ∑ i : Fin s, m i :=
        Finset.sum_erase_add Finset.univ m (Finset.mem_univ (f6 k6))
      have hle_erase : ∑ i ∈ S, m i ≤ ∑ i ∈ Finset.univ.erase (f6 k6), m i :=
        Finset.sum_le_sum_of_subset hsub
      have hpos_j : 1 ≤ m (f6 k6) := hm_first6 (f6 k6) k6.2
      omega
    have hsol : IsNSolvable 2 n m x :=
      isNSolvable_two_of_sum_le_two_mul_add_two m x hx hcard hsum.le hline hconic
    exact ⟨x, hx, (isNIndependent_iff_isNSolvable m x).mpr hsol⟩

/-- **Corollary 2.2**: suppose a bivariate $(\le)$-scheme
$\mathcal{N} = \{n_1, \ldots, n_s; n\}^2$ with non-increasing positive multiplicities satisfies
$\sum_{i=1}^s n_i = 2n + 2$. Then $\mathcal{N}$ is regular if and only if $s \ge 6$ and
$n_1 + n_2 \le n + 1$. -/
theorem isRegular_iff_six_le_and_add_le_of_sum_eq_two_mul_add_two {s n : ℕ} {K : Type*} [Field K]
    [CharZero K] (m : Fin s → ℕ) (hm_pos : ∀ i, 1 ≤ m i) (hm : Antitone m)
    (hcard : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i = 2 * n + 2) :
    IsRegular K n m ↔ 6 ≤ s ∧ schemeMult m 0 + schemeMult m 1 ≤ n + 1 := by
  rw [isRegular_iff_six_pos_and_add_le_of_sum_eq_two_mul_add_two m hm hcard hsum]
  have h6 : 0 < schemeMult m 5 ↔ 6 ≤ s := by
    by_cases hs : 5 < s
    · rw [schemeMult_lt m hs]
      exact iff_of_true (by have := hm_pos ⟨5, hs⟩; omega) (by omega)
    · have h0 : schemeMult m 5 = 0 := schemeMult_of_le m (by omega)
      rw [h0]
      exact iff_of_false (by omega) (by omega)
  rw [h6]

/-- **Non-regular exact scheme example (Section 2, end)**: the exact scheme
$\mathcal{N} = \{2, 2, 2, 2, 2; 4\}^2$ satisfies $\sum_{i=1}^5 n_i = 2 \cdot 4 + 2$ and
$n_1 + n_2 = 4 \le 4 + 1$, yet fails $s \ge 6$ and is therefore not regular. -/
theorem not_isRegular_five_double_four (K : Type*) [Field K] [CharZero K] :
    let mult : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
    schemeCard 2 mult = (4 + 2).choose 2 ∧
      (∑ i : Fin 5, mult i) = 2 * 4 + 2 ∧
      ¬ IsRegular K 4 mult := by
  dsimp only
  have hcard15 : schemeCard 2 (![2, 2, 2, 2, 2] : Fin 5 → ℕ) = 15 := by
    simp [schemeCard_def, Fin.sum_univ_five, pointParamCount_two, tri_def]
  refine ⟨by rw [hcard15]; decide, by simp [Fin.sum_univ_five], ?_⟩
  intro hreg
  have hiff := isRegular_iff_six_le_and_add_le_of_sum_eq_two_mul_add_two (K := K) (n := 4)
    ![2, 2, 2, 2, 2] (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (by rw [hcard15]; decide)
    (by simp [Fin.sum_univ_five])
  exact absurd (hiff.mp hreg).1 (by omega)

end Corollary2n2

end Papers.arxiv_2509_14359
