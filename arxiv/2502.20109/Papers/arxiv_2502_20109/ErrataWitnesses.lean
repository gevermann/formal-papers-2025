module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "New $q$-identities
   Via $q$-Derivative of Basic Hypergeometric Series with Respect to Parameters",
   arXiv:2502.20109, https://arxiv.org/abs/2502.20109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20109.Operators
public import Papers.arxiv_2502_20109.QDiffIdentities
public import Papers.arxiv_2502_20109.DeformedQExp
public import Papers.arxiv_2502_20109.GaussAndJackson
public import Papers.arxiv_2502_20109.ChuVandermondeApps
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

This module collects genuine-carrier counterexamples on $\mathbb{R}$ for every compiled-source
erratum identified in `arXiv:2502.20109`, together with joint non-vacuity witnesses showing that
all hypotheses of the formalized main theorems are simultaneously satisfiable on non-degenerate
real parameters under standard Lean axioms.

## Main declarations

* **Errata counterexamples**:
  * `erratum_eqn_iden3_counterexample`: failure of the printed identity
    $(a q^k; q)_{n - k} = (a; q)_k / (a; q)_i$ (`main.tex:145`) for all $i \in \mathbb{N}$.
  * `erratum_thm4_remark_zero_counterexample`: nonzero value ($2 \ne 0$) at $k = 0$ of the
    $a = b$ remark following Theorem 4.
  * `erratum_thm6_zero_counterexample` and `erratum_thm6_missing_q_shift_counterexample`:
    $k = 0$ failure and unshifted-denominator failure in Theorem 6.
  * `erratum_thm7_zero_counterexample` and `erratum_thm7_unbound_s_counterexample`: $k = 0$
    failure and unbound-$s$ failure at $k = 1$ in Theorem 7.
  * `erratum_thm13_counterexample`: failure of both the printed left-hand side (with free
    exponent $n$) and the uninverted template right-hand side of Theorem 13.
  * `erratum_thm14_zero_counterexample`, `erratum_thm14_missing_prefactor_counterexample`, and
    `erratum_thm14_remark_a_one_counterexample`: $k = 0$ failure, missing $(1 - q^{-n})(1 - a)$
    factor at $k = 1$, and $a = 1$ remark failure for Theorem 14.
  * `erratum_thm15_missing_pow_counterexample`: omitted factor $a^n$ on the right-hand side of
    Theorem 15.
  * `erratum_thm16_zero_counterexample` and `erratum_thm16_k_one_counterexample`: $k = 0$ and
    $k = 1$ failures of printed Theorem 16.
* **Joint non-vacuity witnesses**:
  * `nonvacuity_qDiffOp_deformedBasicHypergeom` (Theorem 6),
  * `nonvacuity_deformedQExp` (Theorems 8, 9, 10, 11, and 12),
  * `nonvacuity_gauss_and_jackson` (repaired Theorem 13, Jackson's transformation, and repaired
    Theorem 16),
  * `nonvacuity_chu_vandermonde` ($q$-Chu--Vandermonde, repaired Theorem 14, and repaired
    Theorem 15).
-/

public section

namespace Papers.arxiv_2502_20109

/-! ### Private evaluation helpers on $\mathbb{R}$ -/

section Helpers

private lemma mul_half_pow_ne_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    x * (1 / 2 : ℝ) ^ m ≠ 1 := by
  refine ne_of_lt ?_
  calc
    x * (1 / 2 : ℝ) ^ m ≤ x * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hx0
    _ = x := mul_one x
    _ < 1 := hx1

private lemma phi32_one_left (a₂ a₃ b₁ b₂ q z : ℝ) :
    QCalculus.phi32 1 a₂ a₃ b₁ b₂ q z = 1 := by
  rw [QCalculus.phi32_eq_tsum, tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [TauCeti.qPochhammer_one_left_succ]

private lemma phi43_one_left (a₂ a₃ a₄ b₁ b₂ b₃ q z : ℝ) :
    phi43 1 a₂ a₃ a₄ b₁ b₂ b₃ q z = 1 := by
  rw [phi43_eq_tsum, tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [TauCeti.qPochhammer_one_left_succ]

private lemma phi44_one_left (a₂ a₃ a₄ b₁ b₂ b₃ b₄ q z : ℝ) :
    phi44 1 a₂ a₃ a₄ b₁ b₂ b₃ b₄ q z = 1 := by
  rw [phi44_eq_tsum, tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [TauCeti.qPochhammer_one_left_succ]

private lemma qPochhammerInf_half_div_quarter :
    TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) /
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) = 1 / 2 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hne : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 2 : ℝ),
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  field_simp [hne]
  norm_num

end Helpers

/-! ### Genuine-carrier counterexamples for compiled-source discrepancies -/

section ErrataCounterexamples

/-- Counterexample to the printed identity `eqn_iden3` (`main.tex:145`),
$(a q^k; q)_{n - k} = (a; q)_k / (a; q)_i$, at $n = 2, k = 0, a = 1 / 2, q = 1 / 2$:
the left-hand side equals $3 / 8$, whereas for every $i \in \mathbb{N}$ the right-hand side is
at least $1 > 3 / 8$. -/
theorem erratum_eqn_iden3_counterexample (i : ℕ) :
    TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2) ^ 0) (1 / 2) (2 - 0) ≠
      TauCeti.qPochhammer (1 / 2) (1 / 2) 0 / TauCeti.qPochhammer (1 / 2) (1 / 2) i := by
  have hlhs :
      TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2) ^ 0) (1 / 2) (2 - 0) = 3 / 8 := by
    simp [TauCeti.qPochhammer_succ]
    norm_num
  have hpos : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) i := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_pos fun m _ ↦ sub_pos.mpr ?_
    calc
      (1 / 2 : ℝ) * (1 / 2) ^ m ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ < 1 := by norm_num
  have hle : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) i ≤ 1 := by
    clear hpos
    induction i with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      have hfactor_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) * (1 / 2) ^ m := by
        refine sub_nonneg.mpr ?_
        calc
          (1 / 2 : ℝ) * (1 / 2) ^ m ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
          _ ≤ 1 := by norm_num
      calc
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m * (1 - (1 / 2 : ℝ) * (1 / 2) ^ m)
            ≤ 1 * (1 - (1 / 2 : ℝ) * (1 / 2) ^ m) :=
              mul_le_mul_of_nonneg_right ih hfactor_nonneg
        _ ≤ 1 := by rw [one_mul]; exact sub_le_self 1 (by positivity)
  have hrhs : 1 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 0 /
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) i := by
    rw [TauCeti.qPochhammer_zero, one_div]
    exact one_le_inv₀ hpos |>.mpr hle
  rw [hlhs]
  linarith

/-- Counterexample to the $a = b$ remark after Theorem 4 (`main.tex:246-249`) at
$k = 0, n = 1, q = 1 / 2$: the sum equals $2 \ne 0$. -/
theorem erratum_thm4_remark_zero_counterexample :
    (∑ i ∈ Finset.range (0 + 1),
      QAnalogue.qBinom (1 / 2 : ℝ) 0 i * (1 / 2 : ℝ) ^ (i.choose 2) * (-1 : ℝ) ^ i *
        (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) (0 - i) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (1 - i))) = 2 ∧
    (∑ i ∈ Finset.range (0 + 1),
      QAnalogue.qBinom (1 / 2 : ℝ) 0 i * (1 / 2 : ℝ) ^ (i.choose 2) * (-1 : ℝ) ^ i *
        (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) (0 - i) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (1 - i))) ≠ 0 := by
  have hval :
      (∑ i ∈ Finset.range (0 + 1),
        QAnalogue.qBinom (1 / 2 : ℝ) 0 i * (1 / 2 : ℝ) ^ (i.choose 2) * (-1 : ℝ) ^ i *
          (TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 1) (1 / 2) (0 - i) /
            TauCeti.qPochhammer (1 / 2) (1 / 2) (1 - i))) = 2 := by
    simp [TauCeti.qPochhammer_succ]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to Theorem 6 (`main.tex:278-297`) at $k = 0$ with
$r = 0, s = 0, c_1 = 1 / 2, q = 1 / 2, u = 1 / 2, z = 0$: the left-hand side equals $1$ while the
printed right-hand side vanishes because of the factor $z = 0$. -/
theorem erratum_thm6_zero_counterexample :
    (qDiffOp (1 / 2 : ℝ))^[0]
        (fun t ↦ QCalculus.deformedBasicHypergeom (![] : Fin 0 → ℝ) ![t] (1 / 2) (1 / 2) 0)
        (1 / 2) ≠
      ((-1 : ℝ) ^ (2 : ℤ) * (∏ i : Fin 0, (1 - (![] : Fin 0 → ℝ) i)) *
          TauCeti.qPochhammer (1 / 2) (1 / 2) 0 * 0 /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) (0 + 1) * (1 - 1 / 2) *
            ∏ j : Fin 0, (1 - (![] : Fin 0 → ℝ) j))) *
        QCalculus.deformedBasicHypergeom ![(1 / 2 : ℝ) ^ (0 + 1)]
          ![(1 / 2 : ℝ) * (1 / 2) ^ (0 + 1), (1 / 2 : ℝ) ^ 2]
          (1 / 2) (1 / 2) ((1 / 2 : ℝ) ^ (2 : ℤ) * (1 / 2) * 0) := by
  simp [QCalculus.deformedBasicHypergeom_zero_right]

/-- Counterexample to the unshifted denominator parameters $c_2, \dots, c_s$ in printed Theorem 6
(`main.tex:292`) at $r = 1, s = 1, a = ![4], b = ![1 / 3], c_1 = 1 / 2, q = 1 / 2, u = 1,
z = 1 / 2, k = 1$: the true derivative equals $-138 / 35$, whereas the printed right-hand side
with unshifted $b = ![1 / 3]$ equals $-24 / 7 \ne -138 / 35$. -/
theorem erratum_thm6_missing_q_shift_counterexample :
    (qDiffOp (1 / 2 : ℝ))^[1]
        (fun t ↦ QCalculus.deformedBasicHypergeom ![(4 : ℝ)] (Fin.cons t ![(1 / 3 : ℝ)])
          (1 / 2) 1 (1 / 2)) (1 / 2) ≠
      ((-1 : ℝ) ^ ((2 : ℤ) + 1 - 1) * (∏ i : Fin 1, (1 - ![(4 : ℝ)] i)) *
          TauCeti.qPochhammer (1 / 2) (1 / 2) 1 * (1 / 2) /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) (1 + 1) * (1 - 1 / 2) *
            ∏ j : Fin 1, (1 - ![(1 / 3 : ℝ)] j))) *
        QCalculus.deformedBasicHypergeom
          (Fin.snoc (fun i : Fin 1 ↦ ![(4 : ℝ)] i * (1 / 2)) ((1 / 2 : ℝ) ^ (1 + 1)))
          (Fin.cons ((1 / 2 : ℝ) * (1 / 2) ^ (1 + 1))
            (Fin.snoc ![(1 / 3 : ℝ)] ((1 / 2 : ℝ) ^ 2)))
          (1 / 2) 1 ((1 / 2 : ℝ) ^ ((2 : ℤ) + 1 - 1) * 1 * (1 / 2)) := by
  have hlhs_thm :=
    qDiffOp_iterate_deformedBasicHypergeom ![(4 : ℝ)] ![(1 / 3 : ℝ)]
      (c₁ := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (u := 1) (z := (1 / 2 : ℝ)) (k := 1)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
      (fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m)
      (fun j m ↦ by
        fin_cases j
        exact mul_half_pow_ne_one (by norm_num) (by norm_num) m)
      (Or.inl ⟨by omega, by norm_num⟩)
  have ha_snoc :
      Fin.snoc (fun i : Fin 1 ↦ ![(4 : ℝ)] i * (1 / 2)) ((1 / 2 : ℝ) ^ (1 + 1)) =
        ![(2 : ℝ), 1 / 4] := by
    ext ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show (⟨0, hi⟩ : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]; norm_num
    · rw [show (⟨1, hi⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; norm_num
  have hb_shifted :
      Fin.cons ((1 / 2 : ℝ) * (1 / 2) ^ (1 + 1))
          (Fin.snoc (fun j : Fin 1 ↦ ![(1 / 3 : ℝ)] j * (1 / 2)) ((1 / 2 : ℝ) ^ 2)) =
        ![(1 / 8 : ℝ), 1 / 6, 1 / 4] := by
    ext ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, Fin.cons_zero]; norm_num
    · rw [show (⟨1, hi⟩ : Fin 3) = Fin.succ (Fin.castSucc 0) from rfl,
        Fin.cons_succ, Fin.snoc_castSucc]
      norm_num
    · rw [show (⟨2, hi⟩ : Fin 3) = Fin.succ (Fin.last 1) from rfl,
        Fin.cons_succ, Fin.snoc_last]
      norm_num
  have hb_unshifted :
      Fin.cons ((1 / 2 : ℝ) * (1 / 2) ^ (1 + 1))
          (Fin.snoc ![(1 / 3 : ℝ)] ((1 / 2 : ℝ) ^ 2)) =
        ![(1 / 8 : ℝ), 1 / 3, 1 / 4] := by
    ext ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, Fin.cons_zero]; norm_num
    · rw [show (⟨1, hi⟩ : Fin 3) = Fin.succ (Fin.castSucc 0) from rfl,
        Fin.cons_succ, Fin.snoc_castSucc]
      norm_num
    · rw [show (⟨2, hi⟩ : Fin 3) = Fin.succ (Fin.last 1) from rfl,
        Fin.cons_succ, Fin.snoc_last]
      norm_num
  have hval_shifted :
      QCalculus.basicHypergeom ![(2 : ℝ), 1 / 4] ![(1 / 8 : ℝ), 1 / 6, 1 / 4] (1 / 2) (1 / 8) =
        23 / 35 := by
    rw [QCalculus.basicHypergeom_eq_sum_range_of_inv_pow _ (by norm_num : (1 / 2 : ℝ) ≠ 0) _ 1
      (0 : Fin 2) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  have hval_unshifted :
      QCalculus.basicHypergeom ![(2 : ℝ), 1 / 4] ![(1 / 8 : ℝ), 1 / 3, 1 / 4] (1 / 2) (1 / 8) =
        4 / 7 := by
    rw [QCalculus.basicHypergeom_eq_sum_range_of_inv_pow _ (by norm_num : (1 / 2 : ℝ) ≠ 0) _ 1
      (0 : Fin 2) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  rw [hlhs_thm, ha_snoc, hb_shifted, hb_unshifted, QCalculus.deformedBasicHypergeom_one_left,
    QCalculus.deformedBasicHypergeom_one_left]
  simp only [Nat.cast_one]
  rw [show (1 / 2 : ℝ) ^ ((2 : ℤ) + 1 - 1) * 1 * (1 / 2) = 1 / 8 by norm_num,
    hval_shifted, hval_unshifted]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_zero]
  norm_num

/-- Counterexample to Theorem 7 (`main.tex:337-356`) at $k = 0$ with
$r = 0, c = 1 / 2, q = 1 / 2, u = 1 / 2, z = 0$: the left-hand side equals $1$ while the printed
right-hand side vanishes for every $s \in \mathbb{Z}$. -/
theorem erratum_thm7_zero_counterexample (s : ℤ) :
    (qDiffOp (1 / 2 : ℝ))^[0]
        (fun t ↦ QCalculus.deformedBasicHypergeom (![] : Fin 0 → ℝ) ![t] (1 / 2) (1 / 2) 0)
        (1 / 2) ≠
      ((-1 : ℝ) ^ (2 : ℤ) * (∏ i : Fin 0, (1 - (![] : Fin 0 → ℝ) i)) *
          TauCeti.qPochhammer (1 / 2) (1 / 2) 0 * 0 /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) (0 + 1) * (1 - 1 / 2))) *
        QCalculus.deformedBasicHypergeom ![(1 / 2 : ℝ) ^ (0 + 1)]
          ![(1 / 2 : ℝ) * (1 / 2) ^ (0 + 1), (1 / 2 : ℝ) ^ 2]
          (1 / 2) (1 / 2) ((1 / 2 : ℝ) ^ ((1 : ℤ) + s - 0) * (1 / 2) * 0) := by
  simp [QCalculus.deformedBasicHypergeom_zero_right]

/-- Counterexample to the unbound exponent $s$ in Theorem 7 (`main.tex:353`) at
$k = 1, r = 0, c = 1 / 2, q = 1 / 2, u = 1, z = 1 / 2$ when the unbound parameter $s$ is
specialized to $s = 0$ (where $q^{1 + s - r} u z = 1 / 4 \ne 1 / 8 = q^{2 - r} u z$). -/
theorem erratum_thm7_unbound_s_counterexample :
    (qDiffOp (1 / 2 : ℝ))^[1]
        (fun t ↦ QCalculus.deformedBasicHypergeom (![] : Fin 0 → ℝ) ![t] (1 / 2) 1 (1 / 2))
        (1 / 2) ≠
      ((-1 : ℝ) ^ ((2 : ℤ) - 0) * (∏ i : Fin 0, (1 - (![] : Fin 0 → ℝ) i)) *
          TauCeti.qPochhammer (1 / 2) (1 / 2) 1 * (1 / 2) /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) (1 + 1) * (1 - 1 / 2))) *
        QCalculus.deformedBasicHypergeom
          (Fin.snoc (fun i : Fin 0 ↦ (![] : Fin 0 → ℝ) i * (1 / 2)) ((1 / 2 : ℝ) ^ (1 + 1)))
          ![(1 / 2 : ℝ) * (1 / 2) ^ (1 + 1), (1 / 2 : ℝ) ^ 2]
          (1 / 2) 1 ((1 / 2 : ℝ) ^ ((1 : ℤ) + 0 - 0) * 1 * (1 / 2)) := by
  have hlhs :=
    qDiffOp_iterate_deformedBasicHypergeom_one (![] : Fin 0 → ℝ)
      (c := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (u := 1) (z := (1 / 2 : ℝ)) (k := 1)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
      (fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m)
      (Or.inl ⟨by omega, by norm_num⟩)
  have hsnoc :
      Fin.snoc (fun i : Fin 0 ↦ (![] : Fin 0 → ℝ) i * (1 / 2)) ((1 / 2 : ℝ) ^ (1 + 1)) =
        ![(1 / 4 : ℝ)] := by
    ext ⟨i, hi⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [show (⟨0, hi⟩ : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    norm_num
  have hden :
      ![(1 / 2 : ℝ) * (1 / 2) ^ (1 + 1), (1 / 2 : ℝ) ^ 2] = ![(1 / 8 : ℝ), 1 / 4] := by
    ext i; fin_cases i <;> norm_num
  have hhb : ∀ j : Fin 2, ∀ m : ℕ, (![(1 / 8 : ℝ), 1 / 4] : Fin 2 → ℝ) j * (1 / 2) ^ m ≠ 1 := by
    intro j m; fin_cases j <;> exact mul_half_pow_ne_one (by norm_num) (by norm_num) m
  have hs1 : Summable (QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4]
      (1 / 2) (1 / 8)) :=
    QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 2) (by omega) _ (by norm_num) hhb _
  have hs2 : Summable (QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4]
      (1 / 2) (1 / 4)) :=
    QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 2) (by omega) _ (by norm_num) hhb _
  have hterm_pos : ∀ m : ℕ, 0 <
      (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) m /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) m *
          (TauCeti.qPochhammer (1 / 8) (1 / 2) m * TauCeti.qPochhammer (1 / 4) (1 / 2) m))) *
      ((-1 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) ^ ((1 : ℤ) + 2 - 1) := by
    intro m
    have hqP : ∀ {x : ℝ}, 0 ≤ x → x < 1 → 0 < TauCeti.qPochhammer x (1 / 2) m :=
      fun {x} hx0 hx1 ↦ by
        rw [TauCeti.qPochhammer_def]
        refine Finset.prod_pos fun r _ ↦ sub_pos.mpr ?_
        calc x * (1 / 2 : ℝ) ^ r ≤ x * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hx0
          _ = x := mul_one x
          _ < 1 := hx1
    have h1 := hqP (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have h2 := hqP (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h3 := hqP (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
    have hexp : ((1 : ℤ) + 2 - 1) = (2 : ℤ) := rfl
    rw [hexp, zpow_two]
    have hsq_pos : 0 < ((-1 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) *
        ((-1 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) := by
      have h1m : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hcalc : ((-1 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) *
          ((-1 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) =
          ((1 / 2 : ℝ) ^ (m.choose 2)) ^ 2 := by
        calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ (m.choose 2)) ^ 2 := by ring
          _ = ((1 / 2 : ℝ) ^ (m.choose 2)) ^ 2 := by rw [h1m, one_mul]
      rw [hcalc]
      positivity
    exact mul_pos (div_pos h1 (mul_pos h2 (mul_pos h3 h1))) hsq_pos
  have hexp_eq : ((1 : ℤ) + ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (1 : ℤ) + 2 - 1 := by norm_num
  have hle : ∀ m : ℕ,
      QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4] (1 / 2) (1 / 8) m ≤
        QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4]
          (1 / 2) (1 / 4) m := by
    intro m
    simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hexp_eq]
    have hc := (hterm_pos m).le
    have hpow : (1 / 8 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    exact mul_le_mul_of_nonneg_left hpow hc
  have hlt1 :
      QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4] (1 / 2) (1 / 8) 1 <
        QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4]
          (1 / 2) (1 / 4) 1 := by
    simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, hexp_eq]
    have h1 := hterm_pos 1
    norm_num at h1 ⊢
  have htsum_lt :
      QCalculus.basicHypergeom ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4] (1 / 2) (1 / 8) <
        QCalculus.basicHypergeom ![(1 / 4 : ℝ)] ![(1 / 8 : ℝ), 1 / 4] (1 / 2) (1 / 4) := by
    rw [QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def]
    exact hs1.tsum_lt_tsum hle hlt1 hs2
  have hpre_pos : 0 <
      ((-1 : ℝ) ^ ((2 : ℤ) - 0) * (∏ i : Fin 0, (1 - (![] : Fin 0 → ℝ) i)) *
        TauCeti.qPochhammer (1 / 2) (1 / 2) 1 * (1 / 2) /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) (1 + 1) * (1 - 1 / 2))) := by
    simp only [Fin.prod_univ_zero, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  rw [hlhs, hsnoc, hden, QCalculus.deformedBasicHypergeom_one_left,
    QCalculus.deformedBasicHypergeom_one_left]
  simp only [Nat.cast_zero]
  rw [show (1 / 2 : ℝ) ^ ((2 : ℤ) - 0) * 1 * (1 / 2) = 1 / 8 by norm_num,
    show (1 / 2 : ℝ) ^ ((1 : ℤ) + 0 - 0) * 1 * (1 / 2) = 1 / 4 by norm_num]
  exact ne_of_lt (mul_lt_mul_of_pos_left htsum_lt hpre_pos)

/-- Counterexample to printed Theorem 13 (`main.tex:566-576`) at
$a = 2, b = 2, c = 1 / 2, q = 1 / 2, k = 1$: the true $q$-derivative of
${}_2\phi_1(2, 2; c; 1 / 2, c / 4)$ at $c = 1 / 2$ equals $2 / 3$, whereas for all
$n \in \mathbb{N}$ the printed left-hand side equals $(16 / 7) \cdot (1 / 4)^n \ne 2 / 3$, and the
uninverted template right-hand side at $(a, b, c, d, x) = (2, 2, 1 / 2, 1 / 4, 1 / 4)$ (where all
finite and infinite $q$-Pochhammer denominators are strictly positive) equals
$-4599 / 4096 \ne 2 / 3$. -/
theorem erratum_thm13_counterexample :
    (qDiffOp (1 / 2 : ℝ))^[1]
        (fun t ↦ QCalculus.phi21 2 2 t (1 / 2) (t / 4)) (1 / 2) = 2 / 3 ∧
    (∀ n : ℕ,
      (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 1 /
          ((1 - 1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 1)) *
        (∑ i ∈ Finset.range 2,
          QAnalogue.qBinom (1 / 2 : ℝ) 1 i *
            ((1 - 2 * (1 / 2) ^ i) * (1 - 2 * (1 / 2) ^ i) *
                TauCeti.qPochhammer (1 / 2) (1 / 2) i *
                TauCeti.qPochhammer 2 (1 / 2) i *
                TauCeti.qPochhammer 2 (1 / 2) i /
              ((1 - (1 / 2) * (1 / 2) ^ 2) *
                TauCeti.qPochhammer ((1 / 2) * (1 / 2) ^ 1) (1 / 2) i *
                TauCeti.qPochhammer (1 / 2) (1 / 2) i)) *
            (1 / (2 * 2 : ℝ)) ^ n *
            phi43 (2 * (1 / 2) ^ (i + 1)) (2 * (1 / 2) ^ (i + 1)) ((1 / 2) ^ 2) (1 / 2)
              ((1 / 2) * (1 / 2) ^ (1 + i + 1)) ((1 / 2) ^ (i + 1)) ((1 / 2) ^ 2) (1 / 2)
              ((1 / 2) / (2 * 2))) = (16 / 7 : ℝ) * (1 / 4) ^ n ∧
      (16 / 7 : ℝ) * (1 / 4) ^ n ≠ 2 / 3) ∧
    ((TauCeti.qPochhammerInf ((2 : ℝ) * (1 / 4)) (1 / 2) *
        TauCeti.qPochhammerInf ((2 : ℝ) * (1 / 4)) (1 / 2) /
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * (1 / 4)) (1 / 2) *
        TauCeti.qPochhammerInf ((1 / 4 : ℝ) * (1 / 4)) (1 / 2))) *
      (∑ i ∈ Finset.range 2,
        QAnalogue.qBinom (1 / 2 : ℝ) 1 i *
          ((1 / 2 : ℝ) ^ (i.choose 2) *
            TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 4)) (1 / 2) i *
            TauCeti.qPochhammer ((1 / 4 : ℝ) * (1 / 4)) (1 / 2) i /
            TauCeti.qPochhammer ((2 : ℝ) * (1 / 4)) (1 / 2) i) *
          (∑ j ∈ Finset.range (i + 1),
            QAnalogue.qBinom (1 / 2 : ℝ) i j * (1 / 2 : ℝ) ^ ((j : ℤ) * ((j : ℤ) - i)) *
              ((-2 : ℝ) ^ j * (-2 : ℝ) ^ (i - j) /
                TauCeti.qPochhammer ((2 : ℝ) * (1 / 4)) (1 / 2) j)) *
          ∑ l ∈ Finset.range (1 - i + 1),
            QAnalogue.qBinom (1 / 2 : ℝ) (1 - i) l *
              TauCeti.qPochhammer ((1 / 4 : ℝ) * (1 / 2) ^ i * (1 / 4)) (1 / 2) l *
              (1 / 2 : ℝ) ^ l * (1 / 4 : ℝ) ^ (1 - i - l)) = (-4599 / 4096 : ℝ) ∧
      (-4599 / 4096 : ℝ) ≠ 2 / 3) := by
  have hphi21 : ∀ t : ℝ, t ≠ 1 →
      QCalculus.phi21 2 2 t (1 / 2) (t / 4) = 1 + t / (2 * (1 - t)) := fun t ht ↦ by
    rw [QCalculus.phi21_def,
      QCalculus.basicHypergeom_eq_sum_range_of_inv_pow _ (by norm_num : (1 / 2 : ℝ) ≠ 0) _ 1
        (0 : Fin 2) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_zero]
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
    field_simp [h1t]
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.iterate_one, qDiffOp_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0),
      hphi21 (1 / 2) (by norm_num),
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      hphi21 (1 / 4) (by norm_num)]
    norm_num
  · intro n
    have hval :
        (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 1 /
            ((1 - 1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 1)) *
          (∑ i ∈ Finset.range 2,
            QAnalogue.qBinom (1 / 2 : ℝ) 1 i *
              ((1 - 2 * (1 / 2) ^ i) * (1 - 2 * (1 / 2) ^ i) *
                  TauCeti.qPochhammer (1 / 2) (1 / 2) i *
                  TauCeti.qPochhammer 2 (1 / 2) i *
                  TauCeti.qPochhammer 2 (1 / 2) i /
                ((1 - (1 / 2) * (1 / 2) ^ 2) *
                  TauCeti.qPochhammer ((1 / 2) * (1 / 2) ^ 1) (1 / 2) i *
                  TauCeti.qPochhammer (1 / 2) (1 / 2) i)) *
              (1 / (2 * 2 : ℝ)) ^ n *
              phi43 (2 * (1 / 2) ^ (i + 1)) (2 * (1 / 2) ^ (i + 1)) ((1 / 2) ^ 2) (1 / 2)
                ((1 / 2) * (1 / 2) ^ (1 + i + 1)) ((1 / 2) ^ (i + 1)) ((1 / 2) ^ 2) (1 / 2)
                ((1 / 2) / (2 * 2))) = (16 / 7 : ℝ) * (1 / 4) ^ n := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_succ,
        TauCeti.qPochhammer_zero]
      have hphi43_0 :
          phi43 (2 * (1 / 2 : ℝ) ^ (0 + 1)) (2 * (1 / 2) ^ (0 + 1)) ((1 / 2) ^ 2) (1 / 2)
            ((1 / 2) * (1 / 2) ^ (1 + 0 + 1)) ((1 / 2) ^ (0 + 1)) ((1 / 2) ^ 2) (1 / 2)
            ((1 / 2) / (2 * 2)) = 1 := by
        rw [show (2 : ℝ) * (1 / 2) ^ (0 + 1) = 1 by norm_num]
        exact phi43_one_left _ _ _ _ _ _ _ _
      rw [hphi43_0]
      norm_num
      ring
    refine ⟨hval, ?_⟩
    rcases n with _ | _ | m
    · norm_num
    · norm_num
    · refine ne_of_lt ?_
      have hpow : (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
  · refine ⟨?_, by norm_num⟩
    have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hne1 : TauCeti.qPochhammerInf (1 / 8 : ℝ) (1 / 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
    have hne2 : TauCeti.qPochhammerInf (1 / 16 : ℝ) (1 / 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
    have hqP2 :
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) /
          TauCeti.qPochhammerInf (1 / 8 : ℝ) (1 / 2) =
        TauCeti.qPochhammer (1 / 2) (1 / 2) 2 := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) * (1 / 2) ^ 2 by norm_num]
      exact (qPochhammer_eq_qPochhammerInf_div hq (by norm_num; exact hne1)).symm
    have hqP3 :
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) /
          TauCeti.qPochhammerInf (1 / 16 : ℝ) (1 / 2) =
        TauCeti.qPochhammer (1 / 2) (1 / 2) 3 := by
      rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) * (1 / 2) ^ 3 by norm_num]
      exact (qPochhammer_eq_qPochhammerInf_div hq (by norm_num; exact hne2)).symm
    have hpre :
        TauCeti.qPochhammerInf ((2 : ℝ) * (1 / 4)) (1 / 2) *
            TauCeti.qPochhammerInf ((2 : ℝ) * (1 / 4)) (1 / 2) /
          (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * (1 / 4)) (1 / 2) *
            TauCeti.qPochhammerInf ((1 / 4 : ℝ) * (1 / 4)) (1 / 2)) =
          TauCeti.qPochhammer (1 / 2) (1 / 2) 2 * TauCeti.qPochhammer (1 / 2) (1 / 2) 3 := by
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num,
        show (1 / 4 : ℝ) * (1 / 4) = 1 / 16 by norm_num,
        ← div_mul_div_comm, hqP2, hqP3]
    rw [hpre]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_zero]
    norm_num

/-- Counterexample to printed Theorem 14 (`main.tex:619-631`) at $k = 0, n = 1, a = 2,
c = 1 / 4, q = 1 / 2$: the left-hand side ${}_3\phi_2$ equals $1$, whereas the printed right-hand
side equals $7 / 4 \ne 1$. -/
theorem erratum_thm14_zero_counterexample :
    QCalculus.phi32 (((1 / 2 : ℝ) ^ 1)⁻¹ * (1 / 2)) (2 * (1 / 2)) ((1 / 2) ^ (0 + 1))
        ((1 / 4) * (1 / 2) ^ (0 + 1)) ((1 / 2) ^ 2) (1 / 2) (1 / 2) ≠
      (2 : ℝ) ^ 1 *
        ((1 - 1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 1 *
            TauCeti.qPochhammer (1 / 4) (1 / 2) (0 + 1) *
            TauCeti.qPochhammer ((1 / 4) / 2) (1 / 2) 1 /
          ((1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 0 *
            TauCeti.qPochhammer (1 / 4) (1 / 2) 1 *
            TauCeti.qPochhammer ((1 / 2) ^ 1 * (1 / 4)) (1 / 2) 0)) *
        ∑ i ∈ Finset.range (0 + 1),
          QAnalogue.qBinom (1 / 2 : ℝ) 0 i * (1 / 2 : ℝ) ^ (i.choose 2) * (-1 / 2 : ℝ) ^ i *
            (TauCeti.qPochhammer (1 / 4) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 2) ^ 1) (1 / 2) (0 - i) /
              (TauCeti.qPochhammer (1 / 2) (1 / 2) (1 - i) *
                TauCeti.qPochhammer ((1 / 4) / 2) (1 / 2) i)) := by
  rw [show ((1 / 2 : ℝ) ^ 1)⁻¹ * (1 / 2) = 1 by norm_num, phi32_one_left]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
  norm_num

/-- Counterexample to printed Theorem 14 (`main.tex:619-631`) at $k = 1, n = 1, a = 3,
c = 1 / 4, q = 1 / 2$ ($1 \le k \le n$): the left-hand side ${}_3\phi_2$ equals $1$, whereas the
printed right-hand side omitting $(1 - q^{-n})(1 - a) = 2$ equals $2 \ne 1$. -/
theorem erratum_thm14_missing_prefactor_counterexample :
    QCalculus.phi32 (((1 / 2 : ℝ) ^ 1)⁻¹ * (1 / 2)) (3 * (1 / 2)) ((1 / 2) ^ (1 + 1))
        ((1 / 4) * (1 / 2) ^ (1 + 1)) ((1 / 2) ^ 2) (1 / 2) (1 / 2) ≠
      (3 : ℝ) ^ 1 *
        ((1 - 1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 1 *
            TauCeti.qPochhammer (1 / 4) (1 / 2) (1 + 1) *
            TauCeti.qPochhammer ((1 / 4) / 3) (1 / 2) 1 /
          ((1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 1 *
            TauCeti.qPochhammer (1 / 4) (1 / 2) 1 *
            TauCeti.qPochhammer ((1 / 2) ^ 1 * (1 / 4)) (1 / 2) 1)) *
        ∑ i ∈ Finset.range (1 + 1),
          QAnalogue.qBinom (1 / 2 : ℝ) 1 i * (1 / 2 : ℝ) ^ (i.choose 2) * (-1 / 3 : ℝ) ^ i *
            (TauCeti.qPochhammer (1 / 4) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 2) ^ 1) (1 / 2) (1 - i) /
              (TauCeti.qPochhammer (1 / 2) (1 / 2) (1 - i) *
                TauCeti.qPochhammer ((1 / 4) / 3) (1 / 2) i)) := by
  rw [show ((1 / 2 : ℝ) ^ 1)⁻¹ * (1 / 2) = 1 by norm_num, phi32_one_left]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_zero]
  norm_num

/-- Counterexample to the $a = 1$ remark after Theorem 14 (`main.tex:657-666`) at
$n = 1, k = 1, c = 1 / 4, q = 1 / 2$: the ${}_3\phi_2$ series equals $1 \ne 0$. -/
theorem erratum_thm14_remark_a_one_counterexample :
    QCalculus.phi32 ((1 / 2 : ℝ) ^ 0) (1 / 2) ((1 / 2) ^ 2) ((1 / 4) * (1 / 2) ^ 2)
        ((1 / 2) ^ 2) (1 / 2) (1 / 2) = 1 ∧
    QCalculus.phi32 ((1 / 2 : ℝ) ^ 0) (1 / 2) ((1 / 2) ^ 2) ((1 / 4) * (1 / 2) ^ 2)
        ((1 / 2) ^ 2) (1 / 2) (1 / 2) ≠ 0 := by
  have hval :
      QCalculus.phi32 ((1 / 2 : ℝ) ^ 0) (1 / 2) ((1 / 2) ^ 2) ((1 / 4) * (1 / 2) ^ 2)
          ((1 / 2) ^ 2) (1 / 2) (1 / 2) = 1 := by
    rw [pow_zero]
    exact phi32_one_left _ _ _ _ _ _
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to printed Theorem 15 (`main.tex:668-686`) at
$n = 1, y = 0, a = 2, c = 1 / 4, q = 1 / 2, u = 1$: the left-hand side equals $7 / 3$, whereas the
printed right-hand side omitting $a^n = 2$ equals $7 / 6 \ne 7 / 3$. -/
theorem erratum_thm15_missing_pow_counterexample :
    (∑ k ∈ Finset.range 2,
      (TauCeti.qPochhammer (((1 / 2 : ℝ) ^ 1)⁻¹) (1 / 2) k * TauCeti.qPochhammer 2 (1 / 2) k /
        (TauCeti.qPochhammer (1 / 4) (1 / 2) k * TauCeti.qPochhammer (1 / 2) (1 / 2) k)) *
        deformedPhi11 ((1 / 2) ^ k) ((1 / 2) ^ k * (1 / 4)) (1 / 2) (1 * (1 / 2)⁻¹) (-0) *
        (1 / 2) ^ k) ≠
      (TauCeti.qPochhammer ((1 / 4 : ℝ) / 2) (1 / 2) 1 /
        TauCeti.qPochhammer (1 / 4) (1 / 2) 1) *
        ∑ i ∈ Finset.range 2,
          (1 * (1 / 2 : ℝ)) ^ (i.choose 2) * QAnalogue.qBinom (1 / 2) 1 i *
            (TauCeti.qPochhammer (1 / 4) (1 / 2) i * (-(2 : ℝ)⁻¹ * 0) ^ i /
              (TauCeti.qPochhammer ((1 / 4) / 2) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 2) ^ 1 * (1 / 4)) (1 / 2) i)) *
            deformedPhi11 ((1 / 2) ^ 1) ((1 / 2) ^ (1 + i) * (1 / 4)) (1 / 2) (1 * (1 / 2)⁻¹)
              (-(1 : ℝ) ^ i * 0) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    neg_zero, mul_zero, deformedPhi11_zero_right, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_self, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
  norm_num

/-- Counterexample to printed Theorem 16 (`main.tex:735-753`) at
$k = 0, a = 2, b = 2, c = 1 / 4, q = 1 / 2, z = 1 / 4$: the left-hand side ${}_3\phi_2$ equals $1$,
whereas the printed right-hand side equals $7 / 8 \ne 1$. -/
theorem erratum_thm16_zero_counterexample :
    QCalculus.phi32 ((2 : ℝ) * (1 / 2)) (2 * (1 / 2)) ((1 / 2) ^ (0 + 1))
        ((1 / 4) * (1 / 2) ^ (0 + 1)) ((1 / 2) ^ 2) (1 / 2) (1 / 4) ≠
      -((2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 0) *
            TauCeti.qPochhammerInf (2 * (1 / 4)) (1 / 2) /
          ((1 - 2) * (1 - 2) * TauCeti.qPochhammerInf (1 / 4) (1 / 2))) *
        ∑ i ∈ Finset.range (0 + 1),
          QAnalogue.qBinom (1 / 2 : ℝ) 0 i * (1 / 2 : ℝ) ^ (2 * i.choose 2) *
            ((1 - 2 * (1 / 2) ^ i) * (1 - (1 / 4) * (1 / 2) ^ i / 2) *
                (1 - (1 / 2) ^ (i + 1)) * TauCeti.qPochhammer 2 (1 / 2) i *
                TauCeti.qPochhammer (1 / 4) (1 / 2) i /
              ((1 - 2 * (1 / 4) * (1 / 2) ^ i) * (1 - (1 / 4) * (1 / 2) ^ (0 + i)) *
                TauCeti.qPochhammer (2 * (1 / 4)) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 4) * (1 / 2) ^ 0) (1 / 2) i)) *
            ((1 / 2) * (1 / 4)) ^ i *
            phi44 (2 * (1 / 2) ^ (i + 1)) ((1 / 4) * (1 / 2) ^ (i + 1) / 2)
              ((1 / 2) ^ (i + 2)) ((1 / 2) ^ (0 + 1))
              (2 * (1 / 4) * (1 / 2) ^ (i + 1)) ((1 / 4) * (1 / 2) ^ (0 + i + 1))
              ((1 / 2) ^ 2) ((1 / 2) ^ (i + 1)) (1 / 2) ((1 / 2) ^ (i + 1) * 2 * (1 / 4)) := by
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, phi32_one_left]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero]
  have hphi44 :
      phi44 (2 * (1 / 2 : ℝ) ^ (0 + 1)) ((1 / 4) * (1 / 2) ^ (0 + 1) / 2)
        ((1 / 2) ^ (0 + 2)) ((1 / 2) ^ (0 + 1))
        (2 * (1 / 4) * (1 / 2) ^ (0 + 1)) ((1 / 4) * (1 / 2) ^ (0 + 0 + 1))
        ((1 / 2) ^ 2) ((1 / 2) ^ (0 + 1)) (1 / 2) ((1 / 2) ^ (0 + 1) * 2 * (1 / 4)) = 1 := by
    rw [show (2 : ℝ) * (1 / 2) ^ (0 + 1) = 1 by norm_num]
    exact phi44_one_left _ _ _ _ _ _ _ _ _
  have hratio :
      (2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 0) *
          TauCeti.qPochhammerInf (2 * (1 / 4)) (1 / 2) /
        ((1 - 2) * (1 - 2) * TauCeti.qPochhammerInf (1 / 4) (1 / 2)) = 3 / 4 := by
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      show (2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 0) *
          TauCeti.qPochhammerInf (1 / 2) (1 / 2) /
        ((1 - 2) * (1 - 2) * TauCeti.qPochhammerInf (1 / 4) (1 / 2)) =
        ((2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 0) / ((1 - 2) * (1 - 2))) *
          (TauCeti.qPochhammerInf (1 / 2) (1 / 2) /
            TauCeti.qPochhammerInf (1 / 4) (1 / 2)) by ring,
      qPochhammerInf_half_div_quarter]
    norm_num
  rw [hphi44, hratio]
  norm_num

/-- Counterexample to printed Theorem 16 (`main.tex:735-753`) at
$k = 1, a = 2, b = 2, c = 1 / 4, q = 1 / 2, z = 1 / 4$ (satisfying $0 < \lVert q \rVert < 1$,
$\lVert z \rVert < 1$, $z \ne 0$, $a \ne 1$, $b \ne 1$, $c \ne 0$): the left-hand side
${}_3\phi_2$ equals $1$, whereas the printed right-hand side equals $7 / 8 \ne 1$. -/
theorem erratum_thm16_k_one_counterexample :
    QCalculus.phi32 ((2 : ℝ) * (1 / 2)) (2 * (1 / 2)) ((1 / 2) ^ (1 + 1))
        ((1 / 4) * (1 / 2) ^ (1 + 1)) ((1 / 2) ^ 2) (1 / 2) (1 / 4) ≠
      -((2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 1) *
            TauCeti.qPochhammerInf (2 * (1 / 4)) (1 / 2) /
          ((1 - 2) * (1 - 2) * TauCeti.qPochhammerInf (1 / 4) (1 / 2))) *
        ∑ i ∈ Finset.range (1 + 1),
          QAnalogue.qBinom (1 / 2 : ℝ) 1 i * (1 / 2 : ℝ) ^ (2 * i.choose 2) *
            ((1 - 2 * (1 / 2) ^ i) * (1 - (1 / 4) * (1 / 2) ^ i / 2) *
                (1 - (1 / 2) ^ (i + 1)) * TauCeti.qPochhammer 2 (1 / 2) i *
                TauCeti.qPochhammer (1 / 4) (1 / 2) i /
              ((1 - 2 * (1 / 4) * (1 / 2) ^ i) * (1 - (1 / 4) * (1 / 2) ^ (1 + i)) *
                TauCeti.qPochhammer (2 * (1 / 4)) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 4) * (1 / 2) ^ 1) (1 / 2) i)) *
            ((1 / 2) * (1 / 4)) ^ i *
            phi44 (2 * (1 / 2) ^ (i + 1)) ((1 / 4) * (1 / 2) ^ (i + 1) / 2)
              ((1 / 2) ^ (i + 2)) ((1 / 2) ^ (1 + 1))
              (2 * (1 / 4) * (1 / 2) ^ (i + 1)) ((1 / 4) * (1 / 2) ^ (1 + i + 1))
              ((1 / 2) ^ 2) ((1 / 2) ^ (i + 1)) (1 / 2) ((1 / 2) ^ (i + 1) * 2 * (1 / 4)) := by
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, phi32_one_left]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_zero]
  have hphi44 :
      phi44 (2 * (1 / 2 : ℝ) ^ (0 + 1)) ((1 / 4) * (1 / 2) ^ (0 + 1) / 2)
        ((1 / 2) ^ (0 + 2)) ((1 / 2) ^ (1 + 1))
        (2 * (1 / 4) * (1 / 2) ^ (0 + 1)) ((1 / 4) * (1 / 2) ^ (1 + 0 + 1))
        ((1 / 2) ^ 2) ((1 / 2) ^ (0 + 1)) (1 / 2) ((1 / 2) ^ (0 + 1) * 2 * (1 / 4)) = 1 := by
    rw [show (2 : ℝ) * (1 / 2) ^ (0 + 1) = 1 by norm_num]
    exact phi44_one_left _ _ _ _ _ _ _ _ _
  have hratio :
      (2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 1) *
          TauCeti.qPochhammerInf (2 * (1 / 4)) (1 / 2) /
        ((1 - 2) * (1 - 2) * TauCeti.qPochhammerInf (1 / 4) (1 / 2)) = 7 / 8 := by
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      show (2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 1) *
          TauCeti.qPochhammerInf (1 / 2) (1 / 2) /
        ((1 - 2) * (1 - 2) * TauCeti.qPochhammerInf (1 / 4) (1 / 2)) =
        ((2 : ℝ) * (1 - (1 / 4) * (1 / 2) ^ 1) / ((1 - 2) * (1 - 2))) *
          (TauCeti.qPochhammerInf (1 / 2) (1 / 2) /
            TauCeti.qPochhammerInf (1 / 4) (1 / 2)) by ring,
      qPochhammerInf_half_div_quarter]
    norm_num
  rw [hphi44, hratio]
  norm_num

end ErrataCounterexamples

/-! ### Joint non-vacuity witnesses for the main theorems -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for repaired Theorem 6 (`qDiffOp_iterate_deformedBasicHypergeom`)
at $r = 1, s = 1, a = ![1 / 3], b = ![1 / 5], c_1 = 1 / 4, q = 1 / 2, u = 1, z = 1 / 2,
k = 1$. -/
theorem nonvacuity_qDiffOp_deformedBasicHypergeom :
    (qDiffOp (1 / 2 : ℝ))^[1]
        (fun t ↦ QCalculus.deformedBasicHypergeom ![(1 / 3 : ℝ)] (Fin.cons t ![(1 / 5 : ℝ)])
          (1 / 2) 1 (1 / 2)) (1 / 4) =
      ((-1 : ℝ) ^ ((2 : ℤ) + 1 - 1) * (∏ i : Fin 1, (1 - ![(1 / 3 : ℝ)] i)) *
          TauCeti.qPochhammer (1 / 2) (1 / 2) 1 * (1 / 2) /
          (TauCeti.qPochhammer (1 / 4) (1 / 2) (1 + 1) * (1 - 1 / 2) *
            ∏ j : Fin 1, (1 - ![(1 / 5 : ℝ)] j))) *
        QCalculus.deformedBasicHypergeom
          (Fin.snoc (fun i : Fin 1 ↦ ![(1 / 3 : ℝ)] i * (1 / 2)) ((1 / 2 : ℝ) ^ (1 + 1)))
          (Fin.cons ((1 / 4 : ℝ) * (1 / 2) ^ (1 + 1))
            (Fin.snoc (fun j : Fin 1 ↦ ![(1 / 5 : ℝ)] j * (1 / 2)) ((1 / 2 : ℝ) ^ 2)))
          (1 / 2) 1 ((1 / 2 : ℝ) ^ ((2 : ℤ) + 1 - 1) * 1 * (1 / 2)) :=
  qDiffOp_iterate_deformedBasicHypergeom ![(1 / 3 : ℝ)] ![(1 / 5 : ℝ)]
    (c₁ := (1 / 4 : ℝ)) (q := (1 / 2 : ℝ)) (u := 1) (z := (1 / 2 : ℝ)) (k := 1)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m)
    (fun j m ↦ by
      fin_cases j
      exact mul_half_pow_ne_one (by norm_num) (by norm_num) m)
    (Or.inl ⟨by omega, by norm_num⟩)

/-- Joint non-vacuity witness instantiating Theorems 8, 9, 10, 11, and 12 simultaneously on the
non-degenerate real parameters $a = 1 / 2, b = 1 / 3, q = 1 / 2, x = 1 / 2, y = 1 / 4, z = 1 / 4,
u = 1, v = 1 / 2, n = 2$. -/
theorem nonvacuity_deformedQExp :
    (deformedQExpOp (1 / 2 : ℝ) (1 / 4) 1
        (fun t ↦ (TauCeti.qPochhammer ((1 / 2 : ℝ) * t) (1 / 2) 2)⁻¹) (1 / 2) =
      (TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2)) (1 / 2) 2)⁻¹ *
        deformedPhi11 ((1 / 2) ^ 2) ((1 / 2) * (1 / 2) ^ 2 * (1 / 2)) (1 / 2) (1 * (1 / 2)⁻¹)
          (-(1 / 2) * (1 / 4))) ∧
    (deformedQExpOp (1 / 2 : ℝ) (1 / 4) 1
        (fun t ↦ TauCeti.qPochhammer ((1 / 2 : ℝ) * t) (1 / 2) 2 /
          TauCeti.qPochhammer ((1 / 3 : ℝ) * t) (1 / 2) 2) (1 / 2) =
      (TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2)) (1 / 2) 2 /
          TauCeti.qPochhammer ((1 / 3 : ℝ) * (1 / 2)) (1 / 2) 2) *
        ∑ i ∈ Finset.range 3,
          (1 * (1 / 2 : ℝ)) ^ (i.choose 2) * QAnalogue.qBinom (1 / 2) 2 i *
            (TauCeti.qPochhammer ((1 / 3) * (1 / 2)) (1 / 2) i * (-(1 / 2) * (1 / 4)) ^ i /
              (TauCeti.qPochhammer ((1 / 2) * (1 / 2)) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 3) * (1 / 2) ^ 2 * (1 / 2)) (1 / 2) i)) *
            deformedPhi11 ((1 / 2) ^ 2) ((1 / 3) * (1 / 2) ^ (2 + i) * (1 / 2)) (1 / 2)
              (1 * (1 / 2)⁻¹) (-(1 : ℝ) ^ i * (1 / 3) * (1 / 4))) ∧
    (deformedQExpOp (1 / 2 : ℝ) (1 / 4) 1
        (fun t ↦ t ^ 2 / TauCeti.qPochhammer ((1 / 2 : ℝ) * t) (1 / 2) 2) (1 / 2) =
      (TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2)) (1 / 2) 2)⁻¹ *
        ∑ i ∈ Finset.range 3,
          QAnalogue.qBinom (1 / 2 : ℝ) 2 i * (1 : ℝ) ^ (i.choose 2) *
            (TauCeti.qPochhammer ((1 / 2) * (1 / 2)) (1 / 2) i /
              TauCeti.qPochhammer ((1 / 2) * (1 / 2) ^ 2 * (1 / 2)) (1 / 2) i) *
            (1 / 2) ^ (2 - i) * (1 / 4) ^ i *
            deformedPhi11 ((1 / 2) ^ 2) ((1 / 2) * (1 / 2) ^ (2 + i) * (1 / 2)) (1 / 2)
              (1 * (1 / 2)⁻¹) (-(1 : ℝ) ^ i * (1 / 2) * (1 / 4))) ∧
    (deformedQExpOp (1 / 2 : ℝ) (1 / 4) (1 / 2)
        (fun t ↦ (TauCeti.qPochhammer ((1 / 2 : ℝ) * t) (1 / 2) 2)⁻¹ *
          deformedPhi11 ((1 / 2) ^ 2) ((1 / 2) * (1 / 2) ^ 2 * t) (1 / 2) (1 * (1 / 2)⁻¹)
            (-(1 / 2) * (1 / 4))) (1 / 2) =
      (TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2)) (1 / 2) 2)⁻¹ *
        ∑' k : ℕ, (1 : ℝ) ^ (k.choose 2) *
          (TauCeti.qPochhammer ((1 / 2) ^ 2) (1 / 2) k * ((1 / 2) * (1 / 4)) ^ k /
            (TauCeti.qPochhammer (1 / 2) (1 / 2) k *
              TauCeti.qPochhammer ((1 / 2) * (1 / 2) ^ 2 * (1 / 2)) (1 / 2) k)) *
          deformedPhi11 ((1 / 2) ^ (2 + k)) ((1 / 2) * (1 / 2) ^ (2 + k) * (1 / 2)) (1 / 2)
            ((1 / 2) * (1 / 2)⁻¹) (-(1 / 2) * (1 / 4))) ∧
    (deformedQExpOp (1 / 2 : ℝ) (1 / 4) (1 / 2)
        (fun t ↦ QCalculus.deformedBasicHypergeom ![(1 / 2 : ℝ)]
          (Fin.cons ((1 / 2 : ℝ) * t) ![(1 / 3 : ℝ)]) (1 / 2) 1 (1 / 4)) (1 / 2) =
      ∑' n : ℕ, (1 : ℝ) ^ (n.choose 2) *
        (((∏ i : Fin 1, TauCeti.qPochhammer (![(1 / 2 : ℝ)] i) (1 / 2) n) /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) n *
            (TauCeti.qPochhammer ((1 / 2) * (1 / 2)) (1 / 2) n *
              ∏ j : Fin 1, TauCeti.qPochhammer (![(1 / 3 : ℝ)] j) (1 / 2) n))) *
          deformedPhi11 ((1 / 2) ^ n) ((1 / 2) ^ n * (1 / 2) * (1 / 2)) (1 / 2)
            ((1 / 2) * (1 / 2)⁻¹) (-(1 / 2) * (1 / 4)) *
          ((-1 : ℝ) ^ n * (1 / 2) ^ (n.choose 2)) ^ ((2 : ℤ) + 1 - 1) * (1 / 4) ^ n)) := by
  have hax : ∀ m : ℕ, (1 / 2 : ℝ) * (1 / 2) * (1 / 2) ^ m ≠ 1 :=
    fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
  have hbx : ∀ m : ℕ, (1 / 3 : ℝ) * (1 / 2) * (1 / 2) ^ m ≠ 1 :=
    fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
  have hb : ∀ j : Fin 1, ∀ m : ℕ, ![(1 / 3 : ℝ)] j * (1 / 2) ^ m ≠ 1 := fun j m ↦ by
    fin_cases j
    exact mul_half_pow_ne_one (by norm_num) (by norm_num) m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact deformedQExpOp_qPochhammer_inv (1 / 2 : ℝ) (1 / 2) (1 / 4) 1 (1 / 2) 2
      (by norm_num) hax
  · exact deformedQExpOp_qPochhammer_div (1 / 2 : ℝ) (1 / 3) (1 / 2) (1 / 4) 1
      (x := (1 / 2 : ℝ)) 2 (by norm_num) (by norm_num) (by norm_num) hax hbx
      (Or.inr ⟨by norm_num, by norm_num⟩)
  · exact deformedQExpOp_pow_div_qPochhammer (1 / 2 : ℝ) (1 / 2) (1 / 4) 1
      (x := (1 / 2 : ℝ)) 2 (by norm_num) (by norm_num) (by norm_num) hax
      (Or.inr ⟨by norm_num, by norm_num⟩)
  · exact deformedQExpOp_qPochhammer_inv_mul_deformedPhi11 (1 / 2 : ℝ) (1 / 2) (1 / 4) (1 / 4)
      1 (1 / 2) (x := (1 / 2 : ℝ)) 2 (by norm_num) (by norm_num) (by norm_num) hax
      (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inl (by norm_num))
  · exact deformedQExpOp_deformedBasicHypergeom ![(1 / 2 : ℝ)] ![(1 / 3 : ℝ)]
      (1 / 2 : ℝ) (1 / 2) (1 / 4) 1 (1 / 2) (1 / 4) (x := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hax hb
      (Or.inl ⟨by omega, by norm_num⟩) (Or.inl (by norm_num))

/-- Joint non-vacuity witness instantiating repaired Theorem 13 (`qDiffOp_iterate_phi21_qGauss`),
Jackson's transformation (`jackson_phi21_eq_phi22`), and repaired Theorem 16
(`phi32_eq_jackson_qDiffOp`) simultaneously on $a = 1 / 3, b = 1 / 2, c = 1 / 12, q = 1 / 2,
z = 1 / 4, k = 1$. -/
theorem nonvacuity_gauss_and_jackson :
    (((1 - (1 / 3 : ℝ)) * (1 - 1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 1 *
          ((1 / 12) / ((1 / 3) * (1 / 2))) /
          (TauCeti.qPochhammer (1 / 12) (1 / 2) 1 * (1 - 1 / 2) *
            (1 - (1 / 12) * (1 / 2) ^ 1))) *
        QCalculus.phi32 ((1 / 3) * (1 / 2)) ((1 / 2) * (1 / 2)) ((1 / 2) ^ 2)
          ((1 / 12) * (1 / 2) ^ 2) ((1 / 2) ^ 2) (1 / 2) ((1 / 12) / ((1 / 3) * (1 / 2))) +
      ∑ i ∈ Finset.Icc 1 1,
        QAnalogue.qBinom (1 / 2 : ℝ) 1 i *
          (TauCeti.qPochhammer (1 / 12) (1 / 2) i * TauCeti.qPochhammer (1 / 3) (1 / 2) i *
            TauCeti.qPochhammer (1 / 2) (1 / 2) i *
            TauCeti.qPochhammer ((1 / 2) ^ i) (1 / 2) (1 - i) /
            (TauCeti.qPochhammer (1 / 12) (1 / 2) 1 *
              TauCeti.qPochhammer ((1 / 12) * (1 / 2) ^ 1) (1 / 2) i)) *
          ((1 / 3) * (1 / 2))⁻¹ ^ i *
          QCalculus.phi32 ((1 / 3) * (1 / 2) ^ i) ((1 / 2) * (1 / 2) ^ i) ((1 / 2) ^ 1)
            ((1 / 12) * (1 / 2) ^ (1 + i)) ((1 / 2) ^ i) (1 / 2)
            ((1 / 12) / ((1 / 3) * (1 / 2))) =
      (TauCeti.qPochhammerInf ((1 / 12 : ℝ) / (1 / 3)) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 12) / (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf (1 / 12) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 12) / ((1 / 3) * (1 / 2))) (1 / 2))) *
        ∑ i ∈ Finset.range 2,
          QAnalogue.qBinom (1 / 2 : ℝ) 1 i *
            ((1 / 2 : ℝ) ^ (i.choose 2) *
              (TauCeti.qPochhammer (1 / 12) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 12) / ((1 / 3) * (1 / 2))) (1 / 2) i) /
              TauCeti.qPochhammer ((1 / 12) / (1 / 2)) (1 / 2) i) *
            (∑ j ∈ Finset.range (i + 1),
              QAnalogue.qBinom (1 / 2 : ℝ) i j * (1 / 2 : ℝ) ^ ((j : ℤ) * ((j : ℤ) - i)) *
                (-(1 / 3 : ℝ)⁻¹) ^ j * (-(1 / 2 : ℝ)⁻¹) ^ (i - j) /
                TauCeti.qPochhammer ((1 / 12) / (1 / 3)) (1 / 2) j) *
            ∑ l ∈ Finset.range (1 - i + 1),
              QAnalogue.qBinom (1 / 2 : ℝ) (1 - i) l *
                TauCeti.qPochhammer ((1 / 12) / ((1 / 3) * (1 / 2)) * (1 / 2) ^ i) (1 / 2) l *
                (((1 / 3) * (1 / 2))⁻¹) ^ (1 - i - l)) ∧
    (QCalculus.phi21 (1 / 3 : ℝ) (1 / 2) (1 / 12) (1 / 2) (1 / 4) =
      (TauCeti.qPochhammerInf ((1 / 3 : ℝ) * (1 / 4)) (1 / 2) /
          TauCeti.qPochhammerInf (1 / 4) (1 / 2)) *
        phi22 (1 / 3) ((1 / 12) / (1 / 2)) (1 / 12) ((1 / 3) * (1 / 4)) (1 / 2)
          ((1 / 2) * (1 / 4))) ∧
    (QCalculus.phi32 ((1 / 3 : ℝ) * (1 / 2)) ((1 / 2) * (1 / 2)) ((1 / 2) ^ 2)
        ((1 / 12) * (1 / 2) ^ 2) ((1 / 2) ^ 2) (1 / 2) (1 / 4) =
      (TauCeti.qPochhammerInf ((1 / 3 : ℝ) * (1 / 4)) (1 / 2) /
          TauCeti.qPochhammerInf (1 / 4) (1 / 2)) *
        (-((1 / 2 : ℝ) * (1 - (1 / 12) / (1 / 2)) /
            ((1 - 1 / 2) * (1 - (1 / 3) * (1 / 4)))) *
          phi33 ((1 / 3) * (1 / 2)) ((1 / 12) * (1 / 2) / (1 / 2)) ((1 / 2) ^ 2)
            ((1 / 3) * (1 / 4) * (1 / 2)) ((1 / 12) * (1 / 2) ^ 2) ((1 / 2) ^ 2) (1 / 2)
            ((1 / 2) * (1 / 2) * (1 / 4)) +
          ((1 - 1 / 2) * (1 - (1 / 12) * (1 / 2) ^ 1) /
            ((1 - 1 / 3) * (1 - 1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 1 * (1 / 4))) *
            ∑ i ∈ Finset.Icc 1 1,
              QAnalogue.qBinom (1 / 2 : ℝ) 1 i *
                TauCeti.qPochhammer ((1 / 2) ^ i) (1 / 2) (1 - i) *
                (1 / 2 : ℝ) ^ (2 * i.choose 2) *
                (TauCeti.qPochhammer (1 / 3) (1 / 2) i *
                    TauCeti.qPochhammer (1 / 12) (1 / 2) i /
                  (TauCeti.qPochhammer ((1 / 3) * (1 / 4)) (1 / 2) i *
                    TauCeti.qPochhammer ((1 / 12) * (1 / 2) ^ 1) (1 / 2) i)) *
                (1 / 4) ^ i *
                phi33 ((1 / 3) * (1 / 2) ^ i) ((1 / 12) * (1 / 2) ^ i / (1 / 2)) ((1 / 2) ^ 1)
                  ((1 / 3) * (1 / 4) * (1 / 2) ^ i) ((1 / 12) * (1 / 2) ^ (1 + i))
                  ((1 / 2) ^ i) (1 / 2) ((1 / 2) ^ i * (1 / 2) * (1 / 4)))) := by
  have hc : ∀ m : ℕ, (1 / 12 : ℝ) * (1 / 2) ^ m ≠ 1 :=
    fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
  have haz : ∀ m : ℕ, (1 / 3 : ℝ) * (1 / 4) * (1 / 2) ^ m ≠ 1 :=
    fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
  have hca : TauCeti.qPochhammer ((1 / 12 : ℝ) / (1 / 3)) (1 / 2) 1 ≠ 0 := by
    simp [TauCeti.qPochhammer_succ]; norm_num
  have hcb : TauCeti.qPochhammer ((1 / 12 : ℝ) / (1 / 2)) (1 / 2) 1 ≠ 0 := by
    simp [TauCeti.qPochhammer_succ]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact qDiffOp_iterate_phi21_qGauss (a := (1 / 3 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 / 12 : ℝ))
      (q := (1 / 2 : ℝ)) (k := 1) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hc hca hcb
  · exact jackson_phi21_eq_phi22 (1 / 3 : ℝ) (1 / 2) (1 / 12) (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hc haz
  · exact phi32_eq_jackson_qDiffOp (a := (1 / 3 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 / 12 : ℝ))
      (q := (1 / 2 : ℝ)) (z := (1 / 4 : ℝ)) (k := 1) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc haz

/-- Joint non-vacuity witness instantiating $q$-Chu--Vandermonde (`qChuVandermonde_phi21`),
repaired Theorem 14 (`phi32_eq_qChuVandermonde_qDiffOp`), and repaired Theorem 15
(`deformedQExpOp_qChuVandermonde`) simultaneously on $a = 2, c = 1 / 4, q = 1 / 2, n = 2, k = 1,
y = 1 / 4, u = 1$. -/
theorem nonvacuity_chu_vandermonde :
    (QCalculus.phi21 (((1 / 2 : ℝ) ^ 2)⁻¹) 2 (1 / 4) (1 / 2) (1 / 2) =
      (TauCeti.qPochhammer ((1 / 4 : ℝ) / 2) (1 / 2) 2 /
        TauCeti.qPochhammer (1 / 4) (1 / 2) 2) * (2 : ℝ) ^ 2) ∧
    (QCalculus.phi32 (((1 / 2 : ℝ) ^ 2)⁻¹ * (1 / 2)) (2 * (1 / 2)) ((1 / 2) ^ 2)
        ((1 / 4) * (1 / 2) ^ 2) ((1 / 2) ^ 2) (1 / 2) (1 / 2) =
      (2 : ℝ) ^ 2 *
        ((1 - 1 / 2) * TauCeti.qPochhammer (1 / 2) (1 / 2) 2 *
            TauCeti.qPochhammer (1 / 4) (1 / 2) 2 *
            TauCeti.qPochhammer ((1 / 4) / 2) (1 / 2) 2 /
          ((1 - ((1 / 2) ^ 2)⁻¹) * (1 - 2) * (1 / 2) *
            TauCeti.qPochhammer (1 / 2) (1 / 2) 1 *
            TauCeti.qPochhammer (1 / 4) (1 / 2) 2 *
            TauCeti.qPochhammer ((1 / 4) * (1 / 2) ^ 2) (1 / 2) 1)) *
        ∑ i ∈ Finset.range 2,
          QAnalogue.qBinom (1 / 2 : ℝ) 1 i * (1 / 2 : ℝ) ^ (i.choose 2) * (-(2 : ℝ)⁻¹) ^ i *
            (TauCeti.qPochhammer (1 / 4) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 2) ^ 2) (1 / 2) (1 - i) /
              (TauCeti.qPochhammer (1 / 2) (1 / 2) (2 - i) *
                TauCeti.qPochhammer ((1 / 4) / 2) (1 / 2) i))) ∧
    ((∑ k ∈ Finset.range 3,
        (TauCeti.qPochhammer (((1 / 2 : ℝ) ^ 2)⁻¹) (1 / 2) k * TauCeti.qPochhammer 2 (1 / 2) k /
          (TauCeti.qPochhammer (1 / 4) (1 / 2) k * TauCeti.qPochhammer (1 / 2) (1 / 2) k)) *
          deformedPhi11 ((1 / 2) ^ k) ((1 / 2) ^ k * (1 / 4)) (1 / 2) (1 * (1 / 2)⁻¹) (-(1 / 4)) *
          (1 / 2) ^ k) =
      (2 : ℝ) ^ 2 * (TauCeti.qPochhammer ((1 / 4 : ℝ) / 2) (1 / 2) 2 /
          TauCeti.qPochhammer (1 / 4) (1 / 2) 2) *
        ∑ i ∈ Finset.range 3,
          (1 * (1 / 2 : ℝ)) ^ (i.choose 2) * QAnalogue.qBinom (1 / 2) 2 i *
            (TauCeti.qPochhammer (1 / 4) (1 / 2) i * (-(2 : ℝ)⁻¹ * (1 / 4)) ^ i /
              (TauCeti.qPochhammer ((1 / 4) / 2) (1 / 2) i *
                TauCeti.qPochhammer ((1 / 2) ^ 2 * (1 / 4)) (1 / 2) i)) *
            deformedPhi11 ((1 / 2) ^ 2) ((1 / 2) ^ (2 + i) * (1 / 4)) (1 / 2) (1 * (1 / 2)⁻¹)
              (-(1 : ℝ) ^ i * (1 / 4))) := by
  have hqn : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 2 ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (by norm_num) 2
  have hc : ∀ m : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ m ≠ 1 :=
    fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
  have hcn : TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) 2 ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun m _ ↦ hc m
  have hca_all : ∀ m : ℕ, (1 / 4 : ℝ) / 2 * (1 / 2) ^ m ≠ 1 :=
    fun m ↦ mul_half_pow_ne_one (by norm_num) (by norm_num) m
  have hca : TauCeti.qPochhammer ((1 / 4 : ℝ) / 2) (1 / 2) 1 ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun m _ ↦ hca_all m
  refine ⟨?_, ?_, ?_⟩
  · exact qChuVandermonde_phi21 (a := (2 : ℝ)) (c := (1 / 4 : ℝ)) (q := (1 / 2 : ℝ)) 2
      (by norm_num) (by norm_num) hqn hcn
  · exact phi32_eq_qChuVandermonde_qDiffOp (a := (2 : ℝ)) (c := (1 / 4 : ℝ)) (q := (1 / 2 : ℝ))
      (n := 2) (k := 1) le_rfl (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc hca
  · exact deformedQExpOp_qChuVandermonde (2 : ℝ) (1 / 4) (1 / 2) (1 / 4) 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hca_all
      (Or.inr ⟨by norm_num, by norm_num⟩)

end NonVacuityWitnesses

end Papers.arxiv_2502_20109
