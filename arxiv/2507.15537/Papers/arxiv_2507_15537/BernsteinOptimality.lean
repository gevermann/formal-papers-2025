module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Sünderhauf, Zalán Németh, Adnaan
   Walayat, Andrew Patterson, Bjorn K. Berntson, "Matrix inversion polynomials for the quantum
   singular value transformation", arXiv:2507.15537, https://arxiv.org/abs/2507.15537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15537.Bernstein

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Optimality, Uniqueness, and Sharpness of Bernstein's Extremal Theorem

Lagrange-interpolation optimality and uniqueness proofs for Theorem 2 (`thm:bernstein`,
`main.tex:387–417`), pole-normalized optimality for arbitrary polynomials of degree `≤ n`, and
counterexamples demonstrating the necessity of the degree hypothesis `2n > deg w`.

## Main results

* `Papers.arxiv_2507_15537.bernstein_min_le`,
  `Papers.arxiv_2507_15537.bernstein_eq_iff`, and
  `Papers.arxiv_2507_15537.bernstein_isLeast`: Bernstein's extremal theorem with uniqueness
  under `1 ≤ n` and `2n > deg w` (Theorem 2 `thm:bernstein`).
* `Papers.arxiv_2507_15537.bernstein_pole_optimality`: pole-normalized optimality and
  uniqueness at any `z₀ < -1` over all polynomials of degree `≤ n`.
* `Papers.arxiv_2507_15537.bernstein_unrestricted_counterexample` and
  `Papers.arxiv_2507_15537.bernstein_unrestricted_inf_counterexample`: compiling counterexamples
  showing that Theorem 2 fails without the degree hypothesis `2n > deg w`.
-/

public section

namespace Papers.arxiv_2507_15537

open Polynomial

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Sign positivity of the Lagrange denominator product for strictly decreasing nodes. -/
private lemma prod_sub_sign_pos {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ k.val * ∏ j ∈ Finset.univ.erase k, (y k - y j) := by
  have hdisj : Disjoint (Finset.Iio k) (Finset.Ioi k) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hunion : Finset.univ.erase k = Finset.Iio k ∪ Finset.Ioi k := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [hunion, Finset.prod_union hdisj]
  have hleft :
      ∏ j ∈ Finset.Iio k, (y k - y j) =
        (-1 : ℝ) ^ k.val * ∏ j ∈ Finset.Iio k, (y j - y k) := by
    have h1 : ∀ j ∈ Finset.Iio k, y k - y j = (-1 : ℝ) * (y j - y k) := fun j _ ↦ by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  rw [hleft, ← mul_assoc, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  apply mul_pos
  · exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hy (Finset.mem_Iio.mp hj))
  · exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hy (Finset.mem_Ioi.mp hj))

/-- Leading-coefficient positivity of Lagrange basis polynomials at strictly decreasing nodes. -/
private lemma lagrange_leadingCoeff_sign_pos {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ k.val * (Lagrange.basis Finset.univ y k).leadingCoeff := by
  have hinj : Set.InjOn y (Finset.univ : Finset (Fin (n + 1))) := hy.injective.injOn
  rw [Lagrange.leadingCoeff_basis hinj (Finset.mem_univ k)]
  have hpos := prod_sub_sign_pos hy k
  have heq :
      (-1 : ℝ) ^ k.val * (∏ j ∈ Finset.univ.erase k, (y k - y j))⁻¹ =
        ((-1 : ℝ) ^ k.val * ∏ j ∈ Finset.univ.erase k, (y k - y j))⁻¹ := by
    rw [mul_inv, ← inv_pow, inv_neg, inv_one]
  rw [heq]
  exact inv_pos.mpr hpos

/-- Positivity of alternating Lagrange basis evaluations at any pole `z₀ < -1`. -/
private lemma lagrange_eval_pole_sign_pos {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hymem : ∀ k, y k ∈ Set.Icc (-1) 1) {z₀ : ℝ} (hz₀ : z₀ < -1) (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n + k.val) * (Lagrange.basis Finset.univ y k).eval z₀ := by
  rw [Lagrange.eval_basis, Finset.prod_div_distrib]
  have hnum :
      ∏ j ∈ Finset.univ.erase k, (z₀ - y j) =
        (-1 : ℝ) ^ n * ∏ j ∈ Finset.univ.erase k, (y j - z₀) := by
    have h1 : ∀ j ∈ Finset.univ.erase k, z₀ - y j = (-1 : ℝ) * (y j - z₀) := fun j _ ↦ by ring
    have hcard : (Finset.univ.erase k : Finset (Fin (n + 1))).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      simp
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hnum]
  have hnum_pos : 0 < ∏ j ∈ Finset.univ.erase k, (y j - z₀) :=
    Finset.prod_pos fun j _ ↦ by linarith [(hymem j).1]
  have hden_pos : 0 < (-1 : ℝ) ^ k.val * ∏ j ∈ Finset.univ.erase k, (y k - y j) :=
    prod_sub_sign_pos hy k
  have hden_ne : (∏ j ∈ Finset.univ.erase k, (y k - y j)) ≠ 0 := by
    intro h; rw [h, mul_zero] at hden_pos; exact lt_irrefl 0 hden_pos
  have heq :
      (-1 : ℝ) ^ (n + k.val) *
          (((-1 : ℝ) ^ n * ∏ j ∈ Finset.univ.erase k, (y j - z₀)) /
            ∏ j ∈ Finset.univ.erase k, (y k - y j)) =
        (∏ j ∈ Finset.univ.erase k, (y j - z₀)) /
          ((-1 : ℝ) ^ k.val * ∏ j ∈ Finset.univ.erase k, (y k - y j)) := by
    have hpow : (-1 : ℝ) ^ (n + k.val) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ k.val := by
      rw [← pow_add]
      have h1 : n + k.val + n = 2 * n + k.val := by omega
      rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hpow_ne : (-1 : ℝ) ^ k.val ≠ 0 := by positivity
    field_simp [hden_ne, hpow_ne]
    rw [hpow, neg_one_pow_mul_self]
  rw [heq]
  exact div_pos hnum_pos hden_pos

/-- Top coefficient of a degree `≤ n` polynomial via Lagrange interpolation at `n + 1` nodes. -/
private lemma coeff_eq_lagrange_sum {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    q.coeff n =
      ∑ k : Fin (n + 1), q.eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff := by
  have hinj : Set.InjOn y (Finset.univ : Finset (Fin (n + 1))) := hy.injective.injOn
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  have hqlt : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [hcard]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := y) hinj hqlt
  conv_lhs => rw [hinterp]
  rw [Lagrange.interpolate_apply]
  have hsum_coeff :
      (∑ k : Fin (n + 1), C (q.eval (y k)) * Lagrange.basis Finset.univ y k).coeff n =
        ∑ k : Fin (n + 1), (C (q.eval (y k)) * Lagrange.basis Finset.univ y k).coeff n := by
    change (lcoeff ℝ n) (∑ k : Fin (n + 1), C (q.eval (y k)) * Lagrange.basis Finset.univ y k) = _
    rw [map_sum]
    rfl
  rw [hsum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul]
  have hnb : (Lagrange.basis Finset.univ y k).natDegree = n := by
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ k), hcard]; simp
  congr 1
  rw [leadingCoeff, hnb]

/-- Continuity of `q(x) / √w(x)` on `[-1, 1]`. -/
private lemma continuousOn_div_sqrt_weight {N : ℕ} {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j)) (q : ℝ[X]) :
    ContinuousOn (fun x ↦ q.eval x / Real.sqrt (bernsteinWeight α x)) (Set.Icc (-1) 1) := by
  refine ContinuousOn.div q.continuous.continuousOn
    ((continuous_bernsteinWeight α).sqrt.continuousOn) fun x hx ↦ ?_
  exact ne_of_gt (Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ hx))

/-- Theorem 2 (`thm:bernstein`, `main.tex:387–417`, lower bound, repaired with `1 ≤ n` and
`2n > deg w`): every monic degree-`n` polynomial has weighted uniform norm at least `R_n`. -/
theorem bernstein_min_le {N n : ℕ} (hn : 1 ≤ n)
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j))
    (hdeg : (Finset.univ.filter (fun j : Fin N ↦ α j ≠ ⊤)).card < 2 * n)
    (c : Fin n → ℝ) :
    bernsteinR β n ≤
      supNormOn (Set.Icc (-1) 1)
        (fun x ↦ (monicPolyOfCoeffs c).eval x / Real.sqrt (bernsteinWeight α x)) := by
  obtain ⟨y, hy_anti, hymem, hyval⟩ := bernstein_exists_equiosc_nodes (n := n) hαβ
  have hLmon := bernsteinLPoly_monic_and_natDegree hn hαβ hdeg
  set p := monicPolyOfCoeffs c
  have hpmon : p.Monic := monicPolyOfCoeffs_monic c
  have hpdeg : p.natDegree = n := monicPolyOfCoeffs_natDegree c
  have hLcoeff : (bernsteinLPoly β n).coeff n = 1 := by
    have h := hLmon.1.coeff_natDegree
    rwa [hLmon.2] at h
  have hpcoeff : p.coeff n = 1 := by
    have h := hpmon.coeff_natDegree
    rwa [hpdeg] at h
  set M := supNormOn (Set.Icc (-1) 1) (fun x ↦ p.eval x / Real.sqrt (bernsteinWeight α x))
  have hbdd :=
    bddAbove_abs_image_of_continuousOn isCompact_Icc (continuousOn_div_sqrt_weight hαβ p)
  let lam : Fin (n + 1) → ℝ :=
    fun k ↦ (-1 : ℝ) ^ k.val * (Lagrange.basis Finset.univ y k).leadingCoeff
  have hlam_pos : ∀ k, 0 < lam k := lagrange_leadingCoeff_sign_pos hy_anti
  have hLsum :
      1 = bernsteinR β n * ∑ k : Fin (n + 1), lam k * Real.sqrt (bernsteinWeight α (y k)) := by
    rw [← hLcoeff, coeff_eq_lagrange_sum hy_anti (le_of_eq hLmon.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwpos : 0 < Real.sqrt (bernsteinWeight α (y k)) :=
      Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))
    have hLk : (bernsteinLPoly β n).eval (y k) =
        (-1 : ℝ) ^ k.val * bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)) := by
      have := hyval k
      rwa [div_eq_iff (ne_of_gt hwpos)] at this
    rw [hLk]
    simp only [lam]
    ring
  have hpsum : 1 ≤ M * ∑ k : Fin (n + 1), lam k * Real.sqrt (bernsteinWeight α (y k)) := by
    rw [← hpcoeff, coeff_eq_lagrange_sum hy_anti (le_of_eq hpdeg), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hwpos : 0 < Real.sqrt (bernsteinWeight α (y k)) :=
      Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))
    have hbound : |p.eval (y k)| ≤ M * Real.sqrt (bernsteinWeight α (y k)) := by
      have h1 := abs_le_supNormOn hbdd (hymem k)
      rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at h1
      exact h1
    have hrew : p.eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff =
        lam k * ((-1 : ℝ) ^ k.val * p.eval (y k)) := by
      simp only [lam]
      calc
        p.eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff
            = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) *
                (p.eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff) := by
              rw [neg_one_pow_mul_self, one_mul]
        _ = _ := by ring
    rw [hrew]
    have hle1 : (-1 : ℝ) ^ k.val * p.eval (y k) ≤ M * Real.sqrt (bernsteinWeight α (y k)) := by
      calc
        (-1 : ℝ) ^ k.val * p.eval (y k) ≤ |(-1 : ℝ) ^ k.val * p.eval (y k)| := le_abs_self _
        _ = |p.eval (y k)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ M * Real.sqrt (bernsteinWeight α (y k)) := hbound
    calc
      lam k * ((-1 : ℝ) ^ k.val * p.eval (y k))
          ≤ lam k * (M * Real.sqrt (bernsteinWeight α (y k))) :=
        mul_le_mul_of_nonneg_left hle1 (le_of_lt (hlam_pos k))
      _ = M * (lam k * Real.sqrt (bernsteinWeight α (y k))) := by ring
  have hSpos : 0 < ∑ k : Fin (n + 1), lam k * Real.sqrt (bernsteinWeight α (y k)) :=
    Finset.sum_pos
      (fun k _ ↦ mul_pos (hlam_pos k) (Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))))
      Finset.univ_nonempty
  nlinarith

/-- Theorem 2 (`thm:bernstein`, `main.tex:387–417`, uniqueness, repaired with `1 ≤ n` and
`2n > deg w`): `bernsteinLPoly β n` is the unique monic degree-`n` minimizer. -/
theorem bernstein_eq_iff {N n : ℕ} (hn : 1 ≤ n)
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j))
    (hdeg : (Finset.univ.filter (fun j : Fin N ↦ α j ≠ ⊤)).card < 2 * n)
    (c : Fin n → ℝ) :
    supNormOn (Set.Icc (-1) 1)
      (fun x ↦ (monicPolyOfCoeffs c).eval x / Real.sqrt (bernsteinWeight α x)) =
      bernsteinR β n ↔
    monicPolyOfCoeffs c = bernsteinLPoly β n := by
  constructor
  · intro heq
    obtain ⟨y, hy_anti, hymem, hyval⟩ := bernstein_exists_equiosc_nodes (n := n) hαβ
    have hinj : Set.InjOn y (Finset.univ : Finset (Fin (n + 1))) := hy_anti.injective.injOn
    have hLmon := bernsteinLPoly_monic_and_natDegree hn hαβ hdeg
    set p := monicPolyOfCoeffs c
    have hpmon : p.Monic := monicPolyOfCoeffs_monic c
    have hpdeg : p.natDegree = n := monicPolyOfCoeffs_natDegree c
    have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
    have hbdd :=
      bddAbove_abs_image_of_continuousOn isCompact_Icc (continuousOn_div_sqrt_weight hαβ p)
    let lam : Fin (n + 1) → ℝ :=
      fun k ↦ (-1 : ℝ) ^ k.val * (Lagrange.basis Finset.univ y k).leadingCoeff
    have hlam_pos : ∀ k, 0 < lam k := lagrange_leadingCoeff_sign_pos hy_anti
    have hdiff_zero :
        ∑ k : Fin (n + 1),
          lam k * ((-1 : ℝ) ^ k.val * (bernsteinLPoly β n).eval (y k) -
            (-1 : ℝ) ^ k.val * p.eval (y k)) = 0 := by
      have hterm : ∀ k : Fin (n + 1),
          lam k * ((-1 : ℝ) ^ k.val * (bernsteinLPoly β n).eval (y k) -
            (-1 : ℝ) ^ k.val * p.eval (y k)) =
          (bernsteinLPoly β n).eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff -
            p.eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff := by
        intro k
        simp only [lam]
        calc
          (-1 : ℝ) ^ k.val * (Lagrange.basis Finset.univ y k).leadingCoeff *
              ((-1 : ℝ) ^ k.val * (bernsteinLPoly β n).eval (y k) -
                (-1 : ℝ) ^ k.val * p.eval (y k))
              = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) *
                  ((bernsteinLPoly β n).eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff -
                    p.eval (y k) * (Lagrange.basis Finset.univ y k).leadingCoeff) := by ring
          _ = _ := by rw [neg_one_pow_mul_self, one_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← coeff_eq_lagrange_sum hy_anti (le_of_eq hLmon.2),
        ← coeff_eq_lagrange_sum hy_anti (le_of_eq hpdeg)]
      have hLcoeff' : (bernsteinLPoly β n).coeff n = 1 := by
        have h := hLmon.1.coeff_natDegree; rwa [hLmon.2] at h
      have hpcoeff' : p.coeff n = 1 := by
        have h := hpmon.coeff_natDegree; rwa [hpdeg] at h
      rw [hLcoeff', hpcoeff', sub_self]
    have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ lam k * ((-1 : ℝ) ^ k.val * (bernsteinLPoly β n).eval (y k) -
          (-1 : ℝ) ^ k.val * p.eval (y k)) := by
      intro k _
      apply mul_nonneg (le_of_lt (hlam_pos k))
      have hwpos : 0 < Real.sqrt (bernsteinWeight α (y k)) :=
        Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))
      have hLk : (-1 : ℝ) ^ k.val * (bernsteinLPoly β n).eval (y k) =
          bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)) := by
        have h1 := hyval k
        rw [div_eq_iff (ne_of_gt hwpos)] at h1
        rw [h1]
        calc
          (-1 : ℝ) ^ k.val *
              ((-1 : ℝ) ^ k.val * bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)))
              = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) *
                  (bernsteinR β n * Real.sqrt (bernsteinWeight α (y k))) := by ring
          _ = _ := by rw [neg_one_pow_mul_self, one_mul]
      have hpk : (-1 : ℝ) ^ k.val * p.eval (y k) ≤
          bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)) := by
        have h1 := abs_le_supNormOn hbdd (hymem k)
        rw [heq, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at h1
        calc
          (-1 : ℝ) ^ k.val * p.eval (y k) ≤ |(-1 : ℝ) ^ k.val * p.eval (y k)| := le_abs_self _
          _ = |p.eval (y k)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ ≤ bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)) := h1
      linarith
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero
    have heval_eq : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        p.eval (y k) = (bernsteinLPoly β n).eval (y k) := by
      intro k hk
      have h0 := hall_zero k hk
      have hsub : (-1 : ℝ) ^ k.val * (bernsteinLPoly β n).eval (y k) -
          (-1 : ℝ) ^ k.val * p.eval (y k) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt (hlam_pos k))
      have hpow_ne : (-1 : ℝ) ^ k.val ≠ 0 := by positivity
      exact (mul_left_cancel₀ hpow_ne (sub_eq_zero.mp hsub)).symm
    have hdeg_p : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [hcard]
      exact lt_of_le_of_lt degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (le_of_eq hpdeg)))
    have hdeg_L : (bernsteinLPoly β n).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [hcard]
      exact lt_of_le_of_lt degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (le_of_eq hLmon.2)))
    exact Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj hdeg_p hdeg_L heval_eq
  · intro heq
    rw [heq]
    exact bernstein_supNorm_eq hαβ

/-- Theorem 2 (`thm:bernstein`, `main.tex:387–417`, `IsLeast` form, repaired with `1 ≤ n` and
`2n > deg w`): the minimum over all monic degree-`n` polynomials of the weighted uniform norm on
`[-1, 1]` is `R_n`, uniquely attained by `bernsteinLPoly β n`. -/
theorem bernstein_isLeast {N n : ℕ} (hn : 1 ≤ n)
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j))
    (hdeg : (Finset.univ.filter (fun j : Fin N ↦ α j ≠ ⊤)).card < 2 * n) :
    IsLeast
      { M : ℝ | ∃ c : Fin n → ℝ,
        M = supNormOn (Set.Icc (-1) 1)
          (fun x ↦ (monicPolyOfCoeffs c).eval x / Real.sqrt (bernsteinWeight α x)) }
      (bernsteinR β n) := by
  have hLmon := bernsteinLPoly_monic_and_natDegree hn hαβ hdeg
  obtain ⟨cL, hcL⟩ := exists_monicPolyOfCoeffs_of_monic hLmon.1 hLmon.2
  refine ⟨⟨cL, by rw [hcL, bernstein_supNorm_eq hαβ]⟩, ?_⟩
  rintro M ⟨c, rfl⟩
  exact bernstein_min_le hn hαβ hdeg c

/-- Pole-normalized Bernstein optimality at any `z₀ < -1`: for any polynomial `q : ℝ[X]` of degree
`≤ n`, `|q(z₀)| R_n ≤ |L_n(z₀)| ‖q / √w‖_{∞, [-1, 1]}`, with `(-1)^n L_n(z₀) > 0`, and when
`q(z₀) = 1`, equality holds iff `q = L_n / L_n(z₀)`. -/
theorem bernstein_pole_optimality {N n : ℕ} (hn : 1 ≤ n)
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j))
    (hdeg : (Finset.univ.filter (fun j : Fin N ↦ α j ≠ ⊤)).card < 2 * n)
    {z₀ : ℝ} (hz₀ : z₀ < -1) :
    0 < (-1 : ℝ) ^ n * (bernsteinLPoly β n).eval z₀ ∧
    (∀ q : ℝ[X], q.natDegree ≤ n →
      |q.eval z₀| * bernsteinR β n ≤
        |(bernsteinLPoly β n).eval z₀| *
          supNormOn (Set.Icc (-1) 1) (fun x ↦ q.eval x / Real.sqrt (bernsteinWeight α x))) ∧
    (∀ q : ℝ[X], q.natDegree ≤ n → q.eval z₀ = 1 →
      supNormOn (Set.Icc (-1) 1) (fun x ↦ q.eval x / Real.sqrt (bernsteinWeight α x)) =
        bernsteinR β n / |(bernsteinLPoly β n).eval z₀| →
      q = C (((bernsteinLPoly β n).eval z₀)⁻¹) * bernsteinLPoly β n) := by
  obtain ⟨y, hy_anti, hymem, hyval⟩ := bernstein_exists_equiosc_nodes (n := n) hαβ
  have hinj : Set.InjOn y (Finset.univ : Finset (Fin (n + 1))) := hy_anti.injective.injOn
  have hLmon := bernsteinLPoly_monic_and_natDegree hn hαβ hdeg
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  let mu : Fin (n + 1) → ℝ :=
    fun k ↦ (-1 : ℝ) ^ (n + k.val) * (Lagrange.basis Finset.univ y k).eval z₀
  have hmu_pos : ∀ k, 0 < mu k := lagrange_eval_pole_sign_pos hy_anti hymem hz₀
  have heval_lag : ∀ q : ℝ[X], q.natDegree ≤ n →
      q.eval z₀ =
        (-1 : ℝ) ^ n * ∑ k : Fin (n + 1), mu k * ((-1 : ℝ) ^ k.val * q.eval (y k)) := by
    intro q hq
    have hqlt : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [hcard]
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
    have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := y) hinj hqlt
    conv_lhs => rw [hinterp]
    rw [Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_mul, eval_C]
    simp only [mu]
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + k.val) * (-1 : ℝ) ^ k.val = 1 := by
      rw [← pow_add, ← pow_add]
      have h1 : n + (n + k.val) + k.val = 2 * (n + k.val) := by omega
      rw [h1, pow_mul, neg_one_sq, one_pow]
    calc
      q.eval (y k) * (Lagrange.basis Finset.univ y k).eval z₀
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + k.val) * (-1 : ℝ) ^ k.val) *
              (q.eval (y k) * (Lagrange.basis Finset.univ y k).eval z₀) := by rw [hpow, one_mul]
      _ = _ := by ring
  have hLval :
      (-1 : ℝ) ^ n * (bernsteinLPoly β n).eval z₀ =
        bernsteinR β n * ∑ k : Fin (n + 1), mu k * Real.sqrt (bernsteinWeight α (y k)) := by
    rw [heval_lag _ (le_of_eq hLmon.2), ← mul_assoc, neg_one_pow_mul_self, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwpos : 0 < Real.sqrt (bernsteinWeight α (y k)) :=
      Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))
    have hLk : (-1 : ℝ) ^ k.val * (bernsteinLPoly β n).eval (y k) =
        bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)) := by
      have h1 := hyval k
      rw [div_eq_iff (ne_of_gt hwpos)] at h1
      rw [h1]
      calc
        (-1 : ℝ) ^ k.val *
            ((-1 : ℝ) ^ k.val * bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)))
            = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) *
                (bernsteinR β n * Real.sqrt (bernsteinWeight α (y k))) := by ring
        _ = _ := by rw [neg_one_pow_mul_self, one_mul]
    rw [hLk]; ring
  have hSpos : 0 < ∑ k : Fin (n + 1), mu k * Real.sqrt (bernsteinWeight α (y k)) :=
    Finset.sum_pos
      (fun k _ ↦ mul_pos (hmu_pos k) (Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))))
      Finset.univ_nonempty
  have hLsign : 0 < (-1 : ℝ) ^ n * (bernsteinLPoly β n).eval z₀ := by
    rw [hLval]; exact mul_pos (bernsteinR_pos β n) hSpos
  have hLabs : |(bernsteinLPoly β n).eval z₀| =
      bernsteinR β n * ∑ k : Fin (n + 1), mu k * Real.sqrt (bernsteinWeight α (y k)) := by
    rw [← hLval, ← abs_of_pos hLsign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine ⟨hLsign, ?_, ?_⟩
  · intro q hq
    set M := supNormOn (Set.Icc (-1) 1) (fun x ↦ q.eval x / Real.sqrt (bernsteinWeight α x))
    have hbdd :=
      bddAbove_abs_image_of_continuousOn isCompact_Icc (continuousOn_div_sqrt_weight hαβ q)
    have hq_abs :
        |q.eval z₀| ≤ M * ∑ k : Fin (n + 1), mu k * Real.sqrt (bernsteinWeight α (y k)) := by
      rw [heval_lag q hq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.mul_sum]
      calc
        |∑ k : Fin (n + 1), mu k * ((-1 : ℝ) ^ k.val * q.eval (y k))|
            ≤ ∑ k : Fin (n + 1), |mu k * ((-1 : ℝ) ^ k.val * q.eval (y k))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (n + 1), M * (mu k * Real.sqrt (bernsteinWeight α (y k))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hwpos : 0 < Real.sqrt (bernsteinWeight α (y k)) :=
            Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))
          have h1 := abs_le_supNormOn hbdd (hymem k)
          rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at h1
          rw [abs_mul, abs_of_pos (hmu_pos k), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          calc
            mu k * |q.eval (y k)| ≤ mu k * (M * Real.sqrt (bernsteinWeight α (y k))) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt (hmu_pos k))
            _ = M * (mu k * Real.sqrt (bernsteinWeight α (y k))) := by ring
    rw [hLabs]
    have hRpos := le_of_lt (bernsteinR_pos β n)
    nlinarith
  · intro q hq hqz hMeq
    set cL := ((bernsteinLPoly β n).eval z₀)⁻¹
    set q0 := C cL * bernsteinLPoly β n
    have hLne : (bernsteinLPoly β n).eval z₀ ≠ 0 := by
      intro h; rw [h, mul_zero] at hLsign; exact lt_irrefl 0 hLsign
    have hbdd :=
      bddAbove_abs_image_of_continuousOn isCompact_Icc (continuousOn_div_sqrt_weight hαβ q)
    have hq0_deg : q0.natDegree ≤ n := by
      have hc0 : cL ≠ 0 := inv_ne_zero hLne
      rw [natDegree_C_mul hc0, hLmon.2]
    have hq0_z0 : q0.eval z₀ = 1 := by
      simp [q0, cL, inv_mul_cancel₀ hLne]
    have hsum_eq :
        ∑ k : Fin (n + 1),
          mu k * ((-1 : ℝ) ^ (n + k.val) * q0.eval (y k) -
            (-1 : ℝ) ^ (n + k.val) * q.eval (y k)) = 0 := by
      have h1 : ∀ r : ℝ[X], r.natDegree ≤ n →
          ∑ k : Fin (n + 1), mu k * ((-1 : ℝ) ^ (n + k.val) * r.eval (y k)) = r.eval z₀ := by
        intro r hr
        rw [heval_lag r hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add]; ring
      have hsub :
          (∑ k : Fin (n + 1), mu k * ((-1 : ℝ) ^ (n + k.val) * q0.eval (y k) -
            (-1 : ℝ) ^ (n + k.val) * q.eval (y k))) =
          (∑ k : Fin (n + 1), mu k * ((-1 : ℝ) ^ (n + k.val) * q0.eval (y k))) -
            (∑ k : Fin (n + 1), mu k * ((-1 : ℝ) ^ (n + k.val) * q.eval (y k))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub, h1 q0 hq0_deg, h1 q hq, hq0_z0, hqz, sub_self]
    have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ mu k * ((-1 : ℝ) ^ (n + k.val) * q0.eval (y k) -
          (-1 : ℝ) ^ (n + k.val) * q.eval (y k)) := by
      intro k _
      apply mul_nonneg (le_of_lt (hmu_pos k))
      have hwpos : 0 < Real.sqrt (bernsteinWeight α (y k)) :=
        Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ (hymem k))
      have hq0_k : (-1 : ℝ) ^ (n + k.val) * q0.eval (y k) =
          (bernsteinR β n / |(bernsteinLPoly β n).eval z₀|) *
            Real.sqrt (bernsteinWeight α (y k)) := by
        have hLk : (bernsteinLPoly β n).eval (y k) =
            (-1 : ℝ) ^ k.val * bernsteinR β n * Real.sqrt (bernsteinWeight α (y k)) := by
          have := hyval k; rwa [div_eq_iff (ne_of_gt hwpos)] at this
        have hsign_eq : (-1 : ℝ) ^ n * cL = (|(bernsteinLPoly β n).eval z₀|)⁻¹ := by
          have h1 :
              |(bernsteinLPoly β n).eval z₀| = (-1 : ℝ) ^ n * (bernsteinLPoly β n).eval z₀ := by
            rw [← abs_of_pos hLsign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [h1, mul_inv, ← inv_pow, inv_neg, inv_one]
        simp only [q0, eval_mul, eval_C, hLk]
        calc
          (-1 : ℝ) ^ (n + k.val) *
              (cL * ((-1 : ℝ) ^ k.val * bernsteinR β n * Real.sqrt (bernsteinWeight α (y k))))
              = ((-1 : ℝ) ^ n * cL) * ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) *
                  (bernsteinR β n * Real.sqrt (bernsteinWeight α (y k))) := by rw [pow_add]; ring
          _ = _ := by rw [hsign_eq, neg_one_pow_mul_self, mul_one, div_eq_mul_inv]; ring
      have hqk : (-1 : ℝ) ^ (n + k.val) * q.eval (y k) ≤
          (bernsteinR β n / |(bernsteinLPoly β n).eval z₀|) *
            Real.sqrt (bernsteinWeight α (y k)) := by
        have h1 := abs_le_supNormOn hbdd (hymem k)
        rw [hMeq, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at h1
        calc
          (-1 : ℝ) ^ (n + k.val) * q.eval (y k) ≤ |(-1 : ℝ) ^ (n + k.val) * q.eval (y k)| :=
            le_abs_self _
          _ = |q.eval (y k)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ ≤ _ := h1
      linarith
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq
    have heval_eq : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), q.eval (y k) = q0.eval (y k) := by
      intro k hk
      have h0 := hall_zero k hk
      have hsub : (-1 : ℝ) ^ (n + k.val) * q0.eval (y k) -
          (-1 : ℝ) ^ (n + k.val) * q.eval (y k) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt (hmu_pos k))
      have hpow_ne : (-1 : ℝ) ^ (n + k.val) ≠ 0 := by positivity
      exact (mul_left_cancel₀ hpow_ne (sub_eq_zero.mp hsub)).symm
    have hdeg_q : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [hcard]
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
    have hdeg_q0 : q0.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [hcard]
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq0_deg))
    exact Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj hdeg_q hdeg_q0 heval_eq

/-! ### Counterexamples showing necessity of `2n > deg w` in Theorem 2 (`thm:bernstein`) -/

/-- Counterexample showing that Theorem 2 (`thm:bernstein`, `main.tex:387–417`) requires the
degree condition `2n > deg w`: for `N = 2` (even), `n = 1 ≥ 1`, `α₁ = α₂ = 5/4 ∈ ℝ \ [-1, 1]`,
and `β₁ = β₂ = 1/2`, all stated hypotheses of Theorem 2 hold, yet `R₁ = 5/4`, the monic
degree-1 polynomial `x - 4/5` achieves weighted uniform norm `1 < R₁`, and `L₁(x) = (5/4)x - 1`
is not monic. -/
theorem bernstein_unrestricted_counterexample :
    let α : Fin 2 → WithTop ℝ := fun _ ↦ ((5 / 4 : ℝ) : WithTop ℝ)
    let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
    Even (2 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧
    (∀ j : Fin 2, j.val + 1 < 2 → α j ≠ ⊤) ∧
    (∀ j : Fin 2, BernsteinPair (α j) (β j)) ∧
    bernsteinR β 1 = 5 / 4 ∧
    (∃ c : Fin 1 → ℝ,
      supNormOn (Set.Icc (-1) 1)
        (fun x ↦ (monicPolyOfCoeffs c).eval x / Real.sqrt (bernsteinWeight α x)) = 1 ∧
      (1 : ℝ) < bernsteinR β 1) ∧
    (bernsteinLPoly β 1).leadingCoeff = 5 / 4 := by
  intro α β
  have hpair : ∀ j : Fin 2, BernsteinPair (α j) (β j) := by
    intro j
    rw [bernsteinPair_coe_iff]
    refine ⟨?_, by norm_num, by norm_num⟩
    simp only [Set.mem_Icc, not_and_or]; right; norm_num
  have hR1 : bernsteinR β 1 = 5 / 4 := by
    rw [bernsteinR_fin_two]
    have hsq : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) * Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = 5 / 4 := by
      rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 + (1 / 2) ^ 2)]
      norm_num
    simp only [β, Int.natCast_one, neg_add_cancel, zpow_zero, one_mul]
    exact hsq
  have hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (bernsteinWeight α x) = 1 - 4 / 5 * x := by
    intro x hx
    rw [bernsteinWeight_fin_two]
    simp only [α, bernsteinWeightFactor_coe]
    have h1 : 1 - x / (5 / 4) = 1 - 4 / 5 * x := by ring
    rw [h1, ← sq, Real.sqrt_sq (by linarith [hx.2])]
  have hex : ∃ c : Fin 1 → ℝ,
      supNormOn (Set.Icc (-1) 1)
        (fun x ↦ (monicPolyOfCoeffs c).eval x / Real.sqrt (bernsteinWeight α x)) = 1 ∧
      (1 : ℝ) < bernsteinR β 1 := by
    refine ⟨fun _ ↦ -(4 / 5 : ℝ), ?_, by rw [hR1]; norm_num⟩
    apply supNormOn_eq_of_le_of_exists_eq
    · intro x hx
      rw [hw x hx, eval_monicPolyOfCoeffs]
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, pow_one]
      have hpos : 0 < 1 - 4 / 5 * x := by linarith [hx.2]
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [hw 1 ⟨by norm_num, le_rfl⟩, eval_monicPolyOfCoeffs]
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, pow_one]
      norm_num
  have hlc : (bernsteinLPoly β 1).leadingCoeff = 5 / 4 := by
    have haux : bernsteinAuxPoly β = X ^ 2 - X + C (1 / 4 : ℝ) := by
      rw [bernsteinAuxPoly_eq_prod, Fin.prod_univ_two]
      simp only [β]
      have h1 : (C (1 / 2 : ℝ) : ℝ[X]) * C (1 / 2 : ℝ) = C (1 / 4 : ℝ) := by
        rw [← C_mul]; norm_num
      have h2 : (C (1 / 2 : ℝ) : ℝ[X]) + C (1 / 2 : ℝ) = 1 := by
        rw [← C_add]; norm_num
      linear_combination h1 - X * h2
    have hL1 : bernsteinLPoly β 1 = C (5 / 4 : ℝ) * X - 1 := by
      rw [bernsteinLPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : (bernsteinAuxPoly β).coeff 0 = 1 / 4 := by rw [haux]; simp
      have hc1 : (bernsteinAuxPoly β).coeff 1 = -1 := by rw [haux]; simp
      have hc2 : (bernsteinAuxPoly β).coeff 2 = 1 := by rw [haux]; simp [coeff_X]
      rw [hc0, hc1, hc2]
      norm_num [Polynomial.Chebyshev.T_neg_one, Polynomial.Chebyshev.T_zero,
        Polynomial.Chebyshev.T_one]
      have h1 : (C (1 / 4 : ℝ) : ℝ[X]) + 1 = C (5 / 4 : ℝ) := by
        rw [← C_1, ← C_add]; norm_num
      linear_combination X * h1
    rw [hL1]
    have hdeg1 : (C (5 / 4 : ℝ) * X - (1 : ℝ[X])).natDegree = 1 := by
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt]
      · rw [natDegree_C_mul (by norm_num : (5 / 4 : ℝ) ≠ 0), natDegree_X]
      · rw [degree_neg, degree_one, degree_C_mul (by norm_num : (5 / 4 : ℝ) ≠ 0), degree_X]
        exact WithBot.coe_lt_coe.mpr zero_lt_one
    rw [leadingCoeff, hdeg1]
    simp [coeff_one]
  refine ⟨⟨1, rfl⟩, le_rfl, fun j _ ↦ by simp [α], hpair, hR1, hex, hlc⟩

/-- Counterexample with `α_N = ∞` showing that `2n > deg w` is also necessary when `α_N = ∞`:
for `N = 4` (even), `n = 1`, `α₁ = α₂ = α₃ = 5/4`, `α₄ = ∞`, all stated hypotheses of Theorem 2
hold, yet `deg(bernsteinLPoly β 1) = 2 ≠ 1`. -/
theorem bernstein_unrestricted_inf_counterexample :
    let α : Fin 4 → WithTop ℝ := fun j ↦ if j.val < 3 then ((5 / 4 : ℝ) : WithTop ℝ) else ⊤
    let β : Fin 4 → ℝ := fun j ↦ if j.val < 3 then 1 / 2 else 0
    Even (4 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧
    (∀ j : Fin 4, j.val + 1 < 4 → α j ≠ ⊤) ∧
    (∀ j : Fin 4, BernsteinPair (α j) (β j)) ∧
    (bernsteinLPoly β 1).natDegree = 2 := by
  intro α β
  have hfin : ∀ j : Fin 4, j.val + 1 < 4 → α j ≠ ⊤ := by
    intro j hj
    have : j.val < 3 := by omega
    simp [α, this]
  have hpair : ∀ j : Fin 4, BernsteinPair (α j) (β j) := by
    intro j
    by_cases hj : j.val < 3
    · simp only [α, β, hj, ↓reduceIte, bernsteinPair_coe_iff]
      refine ⟨?_, by norm_num, by norm_num⟩
      simp only [Set.mem_Icc, not_and_or]; right; norm_num
    · simp only [α, β, hj, ↓reduceIte, bernsteinPair_top_iff]
  have haux : bernsteinAuxPoly β =
      X ^ 4 - C (3 / 2 : ℝ) * X ^ 3 + C (3 / 4 : ℝ) * X ^ 2 - C (1 / 8 : ℝ) * X := by
    rw [bernsteinAuxPoly_eq_prod, Fin.prod_univ_four]
    simp only [β, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
    have h1 : (C (1 / 2 : ℝ) : ℝ[X]) * (C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) = C (1 / 8 : ℝ) := by
      rw [← C_mul, ← C_mul]; norm_num
    have h2 : (3 : ℝ[X]) * (C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) = C (3 / 4 : ℝ) := by
      rw [← C_ofNat, ← C_mul, ← C_mul]; norm_num
    have h3 : (3 : ℝ[X]) * C (1 / 2 : ℝ) = C (3 / 2 : ℝ) := by
      rw [← C_ofNat, ← C_mul]; norm_num
    linear_combination -X * h1 + X ^ 2 * h2 - X ^ 3 * h3
  have hL1 :
      bernsteinLPoly β 1 = C (-(1 / 4 : ℝ)) * X ^ 2 + C (7 / 4 : ℝ) * X - C (11 / 8 : ℝ) := by
    rw [bernsteinLPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : (bernsteinAuxPoly β).coeff 0 = 0 := by rw [haux]; simp
    have hc1 : (bernsteinAuxPoly β).coeff 1 = -(1 / 8 : ℝ) := by rw [haux]; simp
    have hc2 : (bernsteinAuxPoly β).coeff 2 = 3 / 4 := by rw [haux]; simp
    have hc3 : (bernsteinAuxPoly β).coeff 3 = -(3 / 2 : ℝ) := by rw [haux]; simp
    have hc4 : (bernsteinAuxPoly β).coeff 4 = 1 := by rw [haux]; simp
    rw [hc0, hc1, hc2, hc3, hc4]
    norm_num [Polynomial.Chebyshev.T_neg_two, Polynomial.Chebyshev.T_two,
      Polynomial.Chebyshev.T_neg_one, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
    have h1 : (C (1 / 8 : ℝ) : ℝ[X]) * 2 = C (1 / 4 : ℝ) := by
      rw [← C_ofNat, ← C_mul]; norm_num
    have h2 : (C (3 / 4 : ℝ) : ℝ[X]) + 1 = C (7 / 4 : ℝ) := by
      rw [← C_1, ← C_add]; norm_num
    have h3 : (C (1 / 8 : ℝ) : ℝ[X]) - C (3 / 2 : ℝ) = -C (11 / 8 : ℝ) := by
      rw [← C_sub, ← C_neg]; norm_num
    linear_combination -X ^ 2 * h1 + X * h2 + h3
  have hdeg2 : (bernsteinLPoly β 1).natDegree = 2 := by
    rw [hL1]
    have h1 : (C (-(1 / 4 : ℝ)) * X ^ 2 + C (7 / 4 : ℝ) * X - C (11 / 8 : ℝ)) =
        C (-(1 / 4 : ℝ)) * X ^ 2 + (C (7 / 4 : ℝ) * X - C (11 / 8 : ℝ)) := by ring
    rw [h1, natDegree_add_eq_left_of_degree_lt]
    · rw [natDegree_C_mul (by norm_num : -(1 / 4 : ℝ) ≠ 0), natDegree_X_pow]
    · rw [degree_C_mul (by norm_num : -(1 / 4 : ℝ) ≠ 0), degree_X_pow]
      refine lt_of_le_of_lt (degree_sub_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [degree_C_mul (by norm_num : (7 / 4 : ℝ) ≠ 0), degree_X]
        exact WithBot.coe_lt_coe.mpr (by norm_num)
      · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by norm_num))
  exact ⟨⟨2, rfl⟩, le_rfl, hfin, hpair, hdeg2⟩

end Papers.arxiv_2507_15537
