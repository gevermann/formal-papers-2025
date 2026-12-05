module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.EquidistributedMoments

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Moment Consequences and Normal Form for Planar Indicator Tilings (`arXiv:2505.06757v1`)

This module formalizes Corollary 8.6 and Proposition 8.7 from Section 8.3
(`ptc_variants.tex:945-1021`) of Rachel Greenfeld and
Terence Tao, *Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`).

All declarations in this module hold under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

open Filter Topology
open scoped Polynomial

/-! ### 4. Corollary 8.6 -/

private lemma poly_shift_sub_props (P : ℝ[X]) (hdeg : 1 ≤ P.natDegree)
    (hirr : Irrational P.leadingCoeff) {d : ℤ} (hd : d ≠ 0) :
    let Q : ℝ[X] := P.comp (Polynomial.X + Polynomial.C (d : ℝ)) - P
    Q.natDegree = P.natDegree - 1 ∧ Irrational Q.leadingCoeff := by
  intro Q
  set n := P.natDegree
  have hn : 1 ≤ n := hdeg
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hbinom : ∀ m : ℕ, (Polynomial.X + Polynomial.C (d : ℝ)) ^ m - Polynomial.X ^ m =
      ∑ i ∈ Finset.range m, Polynomial.C ((m.choose i : ℝ) * (d : ℝ) ^ (m - i)) *
        Polynomial.X ^ i := by
    intro m
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.C_mul, Polynomial.C_pow, map_natCast]; ring
  let R : ℝ[X] := (∑ j ∈ Finset.range (k + 1), Polynomial.C (P.coeff j) *
      ((Polynomial.X + Polynomial.C (d : ℝ)) ^ j - Polynomial.X ^ j)) +
    Polynomial.C P.leadingCoeff * ∑ i ∈ Finset.range k,
      Polynomial.C (((k + 1).choose i : ℝ) * (d : ℝ) ^ (k + 1 - i)) * Polynomial.X ^ i
  have hQ_eq : Q = Polynomial.C (((k + 1 : ℕ) : ℝ) * (d : ℝ) * P.leadingCoeff) *
      Polynomial.X ^ k + R := by
    have h1 : Q = ∑ j ∈ Finset.range (k + 2), Polynomial.C (P.coeff j) *
        ((Polynomial.X + Polynomial.C (d : ℝ)) ^ j - Polynomial.X ^ j) := by
      dsimp only [Q]
      nth_rw 1 2 [P.as_sum_range_C_mul_X_pow]
      simp only [show P.natDegree = k + 1 from hk, Polynomial.sum_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← Finset.sum_sub_distrib,
        mul_sub]
    have htop : (Polynomial.X + Polynomial.C (d : ℝ)) ^ (k + 1) - Polynomial.X ^ (k + 1) =
        Polynomial.C (((k + 1 : ℕ) : ℝ) * (d : ℝ)) * Polynomial.X ^ k +
        ∑ i ∈ Finset.range k,
          Polynomial.C (((k + 1).choose i : ℝ) * (d : ℝ) ^ (k + 1 - i)) * Polynomial.X ^ i := by
      rw [hbinom (k + 1), Finset.sum_range_succ, Nat.choose_succ_self_right,
        Nat.add_sub_cancel_left, pow_one, add_comm]
    rw [h1, Finset.sum_range_succ, ← hk, ← Polynomial.leadingCoeff, hk, htop, mul_add,
      ← mul_assoc, ← Polynomial.C_mul, mul_comm P.leadingCoeff]
    dsimp only [R]; abel
  have hirr' : Irrational (((k + 1 : ℕ) : ℝ) * (d : ℝ) * P.leadingCoeff) := by
    rw [show ((k + 1 : ℕ) : ℝ) * (d : ℝ) * P.leadingCoeff =
      ((((k + 1 : ℕ) : ℤ) * d : ℤ) : ℝ) * P.leadingCoeff by push_cast; ring]
    exact hirr.intCast_mul (mul_ne_zero (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k)) hd)
  have hL_deg : (Polynomial.C (((k + 1 : ℕ) : ℝ) * (d : ℝ) * P.leadingCoeff) *
      Polynomial.X ^ k).natDegree = k :=
    Polynomial.natDegree_C_mul_X_pow k _ hirr'.ne_zero
  rcases eq_or_ne k 0 with rfl | hk_ne
  · have hR0 : R = 0 := by
      dsimp only [R]; simp
    rw [hQ_eq, hR0, add_zero, pow_zero, mul_one, Polynomial.natDegree_C,
      Polynomial.leadingCoeff_C, hk]
    exact ⟨rfl, hirr'⟩
  · have hsum_deg (m : ℕ) (hm : m ≤ k) (c : ℕ → ℝ) :
        (∑ i ∈ Finset.range m, Polynomial.C (c i) * Polynomial.X ^ i).natDegree ≤ k - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ i).trans
          (Nat.le_sub_one_of_lt ((Finset.mem_range.mp hi).trans_le hm))
    have hR_deg : R.natDegree ≤ k - 1 := (Polynomial.natDegree_add_le _ _).trans <| max_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, zero_add, hbinom j]
            exact hsum_deg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _))
      (Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact hsum_deg k le_rfl _))
    have hQ_deg : Q.natDegree = k := by
      rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hL_deg]; omega), hL_deg]
    refine ⟨by rw [hQ_deg, hk]; omega, ?_⟩
    rw [Polynomial.leadingCoeff, hQ_deg, hQ_eq, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k), add_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [↓reduceIte, mul_one]
    exact hirr'

private lemma not_forall_int_poly_mod_one_zero (Q : ℝ[X]) (hirr : Irrational Q.leadingCoeff) :
    ¬ ∀ m : ℤ, ((Q.eval (m : ℝ) : ℝ) : UnitAddCircle) = 0 := by
  induction hd : Q.natDegree generalizing Q with
  | zero =>
    intro h0
    have hQ : Q = Polynomial.C Q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd]; exact Polynomial.eq_C_of_natDegree_eq_zero hd
    have h := h0 0
    rw [hQ, Polynomial.eval_C, ← AddCircle.coe_zero 1] at h
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp h.symm)
    rw [zsmul_eq_mul, mul_one] at hz
    exact hirr.ne_int (-z) (by push_cast; linarith)
  | succ k ih =>
    intro h0
    have hp := poly_shift_sub_props Q (by omega) hirr (d := (1 : ℤ)) one_ne_zero
    have hp1 : (Q.comp (Polynomial.X + Polynomial.C 1) - Q).natDegree = k := by
      have := hp.1; simp only [Int.cast_one] at this; omega
    have hp2 : Irrational (Q.comp (Polynomial.X + Polynomial.C 1) - Q).leadingCoeff := by
      simpa only [Int.cast_one] using hp.2
    refine ih (Q.comp (Polynomial.X + Polynomial.C 1) - Q) hp2 hp1 fun m ↦ ?_
    have hev : (Q.comp (Polynomial.X + Polynomial.C 1) - Q).eval (m : ℝ) =
        Q.eval ((m + 1 : ℤ) : ℝ) - Q.eval (m : ℝ) := by
      simp [Int.cast_add, Int.cast_one]
    rw [hev, AddCircle.coe_sub, h0 (m + 1), h0 m, sub_self]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper for Corollary 8.6: computing the first and second 2D moments of a finite sum of
equidistributed functions $\sum_{w \in W_e} \varphi'_w$ on a subcoset $x'_0 + m q \mathbb{Z}^2$. -/
private lemma tendsto_sum_moments_equidistributed
    {q : ℕ} {x₀ x'₀ : ℤ × ℤ} {Wₑ : Finset (ℤ × ℤ)} (hWₑ : IsPlanarIndepPrimitiveSet Wₑ)
    {φ : (ℤ × ℤ) → BoundedFun (ℤ × ℤ) ℝ}
    (hunit : ∀ w ∈ Wₑ, ∀ x, φ w x ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∀ w ∈ Wₑ, IsUnitCosetEquidistributed q w (φ w) x₀)
    (hx'₀ : x'₀ ∈ planarCoset q x₀) {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        ∑ w ∈ Wₑ, φ w (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
      Filter.atTop (nhds ((Wₑ.card : ℝ) / 2)) ∧
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        (∑ w ∈ Wₑ, φ w (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2)
      Filter.atTop (nhds ((Wₑ.card : ℝ) ^ 2 / 4 + (Wₑ.card : ℝ) / 12)) := by
  classical
  have h1 : Filter.Tendsto (fun N : ℕ ↦ ∑ w ∈ Wₑ, ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        φ w (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
      Filter.atTop (nhds (∑ _w ∈ Wₑ, (1 / 2 : ℝ))) :=
    tendsto_finset_sum_real Wₑ fun w hw ↦ tendsto_first_moment_equidistributed
      ((isPlanarIndepPrimitiveSet_iff.mp hWₑ).1 w hw) (hunit w hw) (heq w hw) hx'₀ hm
  have h1' : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        ∑ w ∈ Wₑ, φ w (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
      Filter.atTop (nhds ((Wₑ.card : ℝ) / 2)) := by
    rw [Finset.sum_const, nsmul_eq_mul,
      show (Wₑ.card : ℝ) * (1 / 2) = (Wₑ.card : ℝ) / 2 by ring] at h1
    refine h1.congr fun N ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.sum_comm]
  have h2 : Filter.Tendsto (fun N : ℕ ↦ ∑ w₀ ∈ Wₑ, ∑ w₁ ∈ Wₑ, ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        φ w₀ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))) *
          φ w₁ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
      Filter.atTop (nhds (∑ w₀ ∈ Wₑ, ∑ w₁ ∈ Wₑ, if w₀ = w₁ then (1 / 3 : ℝ) else 1 / 4)) := by
    refine tendsto_finset_sum_real Wₑ fun w₀ hw₀ ↦ tendsto_finset_sum_real Wₑ fun w₁ hw₁ ↦ ?_
    by_cases he : w₀ = w₁
    · subst he; simp only [↓reduceIte]
      simpa [sq] using tendsto_second_moment_equidistributed
        ((isPlanarIndepPrimitiveSet_iff.mp hWₑ).1 w₀ hw₀) (hunit w₀ hw₀) (heq w₀ hw₀) hx'₀ hm
    · simp only [he, ↓reduceIte]
      exact tendsto_cross_moment_equidistributed
        ((isPlanarIndepPrimitiveSet_iff.mp hWₑ).1 w₀ hw₀)
        ((isPlanarIndepPrimitiveSet_iff.mp hWₑ).1 w₁ hw₁)
        ((isPlanarIndepPrimitiveSet_iff.mp hWₑ).2 w₀ hw₀ w₁ hw₁ he)
        (hunit w₀ hw₀) (hunit w₁ hw₁) (heq w₀ hw₀) (heq w₁ hw₁) hx'₀ hm
  have hlim_val : (∑ w₀ ∈ Wₑ, ∑ w₁ ∈ Wₑ, if w₀ = w₁ then (1 / 3 : ℝ) else 1 / 4) =
      (Wₑ.card : ℝ) ^ 2 / 4 + (Wₑ.card : ℝ) / 12 := by
    have hinner (w₀ : ℤ × ℤ) (hw₀ : w₀ ∈ Wₑ) :
        (∑ w₁ ∈ Wₑ, if w₀ = w₁ then (1 / 3 : ℝ) else 1 / 4) =
          1 / 3 + ((Wₑ.card : ℝ) - 1) * (1 / 4) := by
      rw [← Finset.add_sum_erase _ _ hw₀]; simp only [↓reduceIte]
      have hcon : (∑ w₁ ∈ Wₑ.erase w₀, if w₀ = w₁ then (1 / 3 : ℝ) else 1 / 4) =
          ∑ _w₁ ∈ Wₑ.erase w₀, (1 / 4 : ℝ) :=
        Finset.sum_congr rfl fun w₁ hw₁ ↦ by simp [(Finset.ne_of_mem_erase hw₁).symm]
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem hw₀, nsmul_eq_mul,
        Nat.cast_sub (Finset.card_pos.mpr ⟨w₀, hw₀⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hlim_val] at h2
  refine ⟨h1', h2.congr fun N ↦ ?_⟩
  simp_rw [← Finset.mul_sum]
  congr 1
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  trans ∑ w₀ ∈ Wₑ, ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, ∑ w₁ ∈ Wₑ,
      φ w₀ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))) *
        φ w₁ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))
  · refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_comm

/-- Corollary 8.6 (`\label{moment-consequences}`, `ptc_variants.tex:947-988`): for a refined
indicator structured solution $(\mathbf{1}_{A'}, \tilde g, W, (\varphi'_w)_{w \in W})$ and
sufficiently divisible $q$, letting $W_{x_0,q,(\mathrm{e})} = \{w \in W : (w, x_0) \in
\Gamma_{q,(\mathrm{e})}\}$:
(i) if $(w_0, x_0) \in \Gamma_{q,(\mathrm{c})}$ has $\varphi'_{w_0}$ non-periodic on
$x_0 + q\mathbb{Z}^2$, then $W_{x_0,q,(\mathrm{e})} = \emptyset$;
(ii) $|W_{x_0,q,(\mathrm{e})}| \in \{0, 3\}$, and in the latter case
$\sum_{w_1 \in W_{x_0,q,(\mathrm{e})}} \varphi'_{w_1} = 2 - \mathbf{1}_{A'}$ on
$x_0 + q\mathbb{Z}^2$;
(iii) every $w_1 \in W_{x_0,q,(\mathrm{e})}$ has a linear equidistributed polynomial
(hence $\varphi'_{w_1}$ is given by the fractional part of a linear form with
$\mathbb{Q}$-independent coefficients). -/
theorem moment_consequences
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    (S' : IndicatorStructuredSolution f g A')
    (hunit : ∀ w ∈ S'.W, ∀ x : ℤ × ℤ, S'.φ w x ∈ Set.Icc (0 : ℝ) 1)
    (href : EventuallyDivisible fun q ↦
      ∃ Γc Γe : Finset ((ℤ × ℤ) × (ℤ × ℤ)),
        Disjoint Γc Γe ∧ Γc ∪ Γe = S'.W ×ˢ boxFundDom q ∧
        (∀ p ∈ Γc, IsRefinedUnitCosetCombinatorial q A' (S'.φ p.1) p.2) ∧
        (∀ p ∈ Γe, IsRefinedUnitCosetEquidistributed q p.1 (S'.φ p.1) p.2)) :
    EventuallyDivisible fun q ↦
      ∃ Γc Γe : Finset ((ℤ × ℤ) × (ℤ × ℤ)),
        Disjoint Γc Γe ∧ Γc ∪ Γe = S'.W ×ˢ boxFundDom q ∧
        (∀ p ∈ Γc, IsRefinedUnitCosetCombinatorial q A' (S'.φ p.1) p.2) ∧
        (∀ p ∈ Γe, IsRefinedUnitCosetEquidistributed q p.1 (S'.φ p.1) p.2) ∧
        ∀ x₀ ∈ boxFundDom q,
          let Wₑ : Finset (ℤ × ℤ) := S'.W.filter fun w ↦ (w, x₀) ∈ Γe
          (∀ w₀ ∈ S'.W, (w₀, x₀) ∈ Γc → ¬ IsPeriodicOnCoset q (S'.φ w₀) x₀ → Wₑ = ∅) ∧
          (Wₑ.card = 0 ∨ (Wₑ.card = 3 ∧ ∀ y ∈ planarCoset q x₀,
            ∑ w₁ ∈ Wₑ, S'.φ w₁ y = 2 - indicatorLp (ℤ × ℤ) ℝ A' y)) ∧
          (∀ w₁ ∈ Wₑ, ∃ α β : ℝ, LinearIndependent ℚ ![α, β, (1 : ℝ)] ∧
            ∀ n m : ℤ, S'.φ w₁ (x₀ + n • ((q : ℤ) • w₁) + m • ((q : ℤ) • dualVec w₁)) =
              Int.fract (α * (m : ℝ) + β)) := by
  classical
  have hcomb_all := at_most_one_nonperiodic_comb S' href
  obtain ⟨q₀, hq₀_pos, hq₀_spec⟩ := eventuallyDivisible_iff.mp <|
    ((href.and hcomb_all).and
      (isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
        (mem_periodicSubgroup_iff.mp S'.gTilde_periodic))).and
      (EventuallyDivisible.forall_finset S'.W fun w hw ↦ S'.φ_periodic w hw)
  refine eventuallyDivisible_iff.mpr ⟨q₀, hq₀_pos, fun q hq hdvd ↦ ?_⟩
  obtain ⟨⟨⟨⟨Γc, Γe, hdisj, hunion, hΓc, hΓe⟩, hcomb⟩, hgT_per⟩, hφ_per⟩ := hq₀_spec q hq hdvd
  refine ⟨Γc, Γe, hdisj, hunion, hΓc, hΓe, fun x₀ hx₀ ↦ ?_⟩
  intro Wₑ
  have hWₑ_sub : Wₑ ⊆ S'.W := Finset.filter_subset _ _
  have hWₑ_indep : IsPlanarIndepPrimitiveSet Wₑ :=
    isPlanarIndepPrimitiveSet_iff.mpr
      ⟨fun w hw ↦ (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w (hWₑ_sub hw),
       fun w₀ hw₀ w₁ hw₁ hne ↦
        (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).2 w₀ (hWₑ_sub hw₀) w₁ (hWₑ_sub hw₁) hne⟩
  have hWₑ_eq : ∀ w ∈ Wₑ, IsUnitCosetEquidistributed q w (S'.φ w) x₀ := fun w hw ↦
    (hΓe (w, x₀) (Finset.mem_filter.mp hw).2).toUnitCosetEquidistributed
  have hWₑ_ref : ∀ w ∈ Wₑ, IsRefinedUnitCosetEquidistributed q w (S'.φ w) x₀ := fun w hw ↦
    hΓe (w, x₀) (Finset.mem_filter.mp hw).2
  have hnot_Wₑ_mem_Γc : ∀ w ∈ S'.W, w ∉ Wₑ → (w, x₀) ∈ Γc := fun w hw hnot ↦
    (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_product.mpr ⟨hw, hx₀⟩)).resolve_right fun he ↦
      hnot (Finset.mem_filter.mpr ⟨hw, he⟩)
  have hconst_subcoset : ∀ (T : Finset (ℤ × ℤ)), (∀ w ∈ T, IsPeriodicOnCoset q (S'.φ w) x₀) →
      ∃ m : ℕ, 0 < m ∧ ∀ x'₀ ∈ planarCoset q x₀, ∀ w ∈ T,
        ∀ y ∈ planarCoset (m * q) x'₀, S'.φ w y = S'.φ w x'₀ := by
    intro T hT
    choose q' hq'_pos hq'_dvd hq'_per using fun w : T ↦ isPeriodicOnCoset_iff.mp (hT w.1 w.2)
    let m : ℕ := ∏ w : T, (q' w / q)
    have hm_pos : 0 < m := Finset.prod_pos fun w _ ↦
      Nat.div_pos (Nat.le_of_dvd (hq'_pos w) (hq'_dvd w)) hq
    refine ⟨m, hm_pos, fun x'₀ hx'₀ w hw y hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_planarCoset_iff.mp hy
    have hdvd_w : q' ⟨w, hw⟩ ∣ m * q := by
      have h1 : (q' ⟨w, hw⟩ / q) ∣ m :=
        Finset.dvd_prod_of_mem (fun v : T ↦ q' v / q) (Finset.mem_univ (⟨w, hw⟩ : T))
      have h2 := Nat.mul_dvd_mul_right h1 q
      rwa [Nat.div_mul_cancel (hq'_dvd ⟨w, hw⟩)] at h2
    obtain ⟨r, hr⟩ := hdvd_w
    have hpt : x'₀ + ((m * q : ℕ) : ℤ) • k = x'₀ + ((q' ⟨w, hw⟩ : ℕ) : ℤ) • ((r : ℤ) • k) := by
      rw [hr]; push_cast; ext <;> simp <;> ring
    rw [hpt]
    exact hq'_per ⟨w, hw⟩ x'₀ hx'₀ ((r : ℤ) • k)
  have hgT_const : ∀ y ∈ planarCoset q x₀, S'.gTilde y = S'.gTilde x₀ := fun y hy ↦ by
    obtain ⟨k, rfl⟩ := mem_planarCoset_iff.mp hy
    have hq_z : ∀ h : ℤ × ℤ, S'.gTilde (x₀ + (q : ℤ) • h) = S'.gTilde x₀ := fun h ↦ by
      simpa [Nat.cast_smul_eq_nsmul] using hgT_per x₀ h
    exact hq_z k
  -- Part (i)
  have hpart1 : ∀ w₀ ∈ S'.W, (w₀, x₀) ∈ Γc → ¬ IsPeriodicOnCoset q (S'.φ w₀) x₀ → Wₑ = ∅ := by
    intro w₀ hw₀ hw₀c hnper
    have h01_w₀ : ∀ y ∈ planarCoset q x₀, S'.φ w₀ y = 0 ∨ S'.φ w₀ y = 1 :=
      (isUnitCosetCombinatorial_iff.mp
        (hΓc (w₀, x₀) hw₀c).toUnitCosetCombinatorial).resolve_left fun hc ↦
          hnper (isPeriodicOnCoset_of_const hq hc)
    have hind_w₀ : ∀ y ∈ planarCoset q x₀, indicatorLp (ℤ × ℤ) ℝ A' y = 1 - S'.φ w₀ y :=
      (isRefinedUnitCosetCombinatorial_iff.mp (hΓc (w₀, x₀) hw₀c)).resolve_left fun hc ↦
        hnper (isPeriodicOnCoset_of_const hq hc)
    let T : Finset (ℤ × ℤ) := (S'.W \ Wₑ).erase w₀
    have hT_per : ∀ w ∈ T, IsPeriodicOnCoset q (S'.φ w) x₀ := fun w hw ↦ by
      have hw_ne : w ≠ w₀ := Finset.ne_of_mem_erase hw
      have hw_sdiff := Finset.mem_of_mem_erase hw
      have hw_W := (Finset.mem_sdiff.mp hw_sdiff).1
      have hw_c : (w, x₀) ∈ Γc := hnot_Wₑ_mem_Γc w hw_W (Finset.mem_sdiff.mp hw_sdiff).2
      rcases isUnitCosetCombinatorial_iff.mp (hΓc (w, x₀) hw_c).toUnitCosetCombinatorial with
        hc | h01
      · exact isPeriodicOnCoset_of_const hq hc
      · by_contra hnper_w
        exact hw_ne (hcomb x₀ hx₀ w hw_W w₀ hw₀ h01 hnper_w h01_w₀ hnper)
    obtain ⟨m, hm_pos, hm_const⟩ := hconst_subcoset T hT_per
    let c : ℝ := S'.gTilde x₀ - 1 - ∑ w ∈ T, S'.φ w x₀
    have hsum_const : ∀ y ∈ planarCoset (m * q) x₀, ∑ w ∈ Wₑ, S'.φ w y = c := fun y hy ↦ by
      have hyq : y ∈ planarCoset q x₀ :=
        planarCoset_subset_of_dvd (dvd_mul_left q m) (mem_planarCoset_self q x₀) hy
      have hdecomp := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u y) S'.indicator_decomp
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply] at hdecomp
      rw [hind_w₀ y hyq, hgT_const y hyq] at hdecomp
      have hW_split : ∑ w ∈ S'.W, S'.φ w y =
          S'.φ w₀ y + (∑ w ∈ Wₑ, S'.φ w y) + ∑ w ∈ T, S'.φ w y := by
        have hdis1 : Disjoint Wₑ (S'.W \ Wₑ) := disjoint_sdiff_self_right
        have hu1 : Wₑ ∪ (S'.W \ Wₑ) = S'.W := Finset.union_sdiff_of_subset hWₑ_sub
        have hw₀_mem : w₀ ∈ S'.W \ Wₑ := Finset.mem_sdiff.mpr
          ⟨hw₀, fun h ↦ Finset.disjoint_left.mp hdisj hw₀c (Finset.mem_filter.mp h).2⟩
        rw [← hu1, Finset.sum_union hdis1, ← Finset.add_sum_erase _ _ hw₀_mem]; ring
      have hT_eq : ∑ w ∈ T, S'.φ w y = ∑ w ∈ T, S'.φ w x₀ :=
        Finset.sum_congr rfl fun w hw ↦ hm_const x₀ (mem_planarCoset_self q x₀) w hw y hy
      rw [hW_split, hT_eq] at hdecomp; dsimp only [c]; linarith
    have hmoms := tendsto_sum_moments_equidistributed hWₑ_indep
      (fun w hw ↦ hunit w (hWₑ_sub hw)) hWₑ_eq (mem_planarCoset_self q x₀) hm_pos
    have hconst_lim1 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          ∑ w ∈ Wₑ, S'.φ w (x₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
        Filter.atTop (nhds c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpt : ∀ h₁ h₂ : ℕ,
          ∑ w ∈ Wₑ, S'.φ w (x₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))) = c :=
        fun h₁ h₂ ↦ hsum_const _ (mem_planarCoset_iff.mpr ⟨((h₁ : ℤ), (h₂ : ℤ)), rfl⟩)
      simp_rw [hpt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hN0]
    have hconst_lim2 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          (∑ w ∈ Wₑ, S'.φ w (x₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2)
        Filter.atTop (nhds (c ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpt : ∀ h₁ h₂ : ℕ,
          (∑ w ∈ Wₑ, S'.φ w (x₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2 = c ^ 2 :=
        fun h₁ h₂ ↦ by rw [hsum_const _ (mem_planarCoset_iff.mpr ⟨((h₁ : ℤ), (h₂ : ℤ)), rfl⟩)]
      simp_rw [hpt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hN0]
    have hc1 : c = (Wₑ.card : ℝ) / 2 := tendsto_nhds_unique hconst_lim1 hmoms.1
    have hc2 : c ^ 2 = (Wₑ.card : ℝ) ^ 2 / 4 + (Wₑ.card : ℝ) / 12 :=
      tendsto_nhds_unique hconst_lim2 hmoms.2
    have hcard0 : Wₑ.card = 0 := by
      have : (Wₑ.card : ℝ) = 0 := by nlinarith
      exact_mod_cast this
    exact Finset.card_eq_zero.mp hcard0
  -- Parts (ii) and (iii)
  by_cases hWₑ_empty : Wₑ = ∅
  · refine ⟨hpart1, Or.inl (Finset.card_eq_zero.mpr hWₑ_empty),
      fun w₁ hw₁ ↦ by simp [hWₑ_empty] at hw₁⟩
  -- Otherwise Wₑ is nonempty, so every w ∈ S'.W \ Wₑ is periodic on x₀ + q ℤ²
  have hT_per : ∀ w ∈ S'.W \ Wₑ, IsPeriodicOnCoset q (S'.φ w) x₀ := fun w hw ↦ by
    by_contra hnper
    exact hWₑ_empty (hpart1 w (Finset.mem_sdiff.mp hw).1
      (hnot_Wₑ_mem_Γc w (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2) hnper)
  obtain ⟨m, hm_pos, hm_const⟩ := hconst_subcoset (S'.W \ Wₑ) hT_per
  have honea : ∀ x'₀ ∈ planarCoset q x₀, ∃ c : ℝ, ∀ y ∈ planarCoset (m * q) x'₀,
      indicatorLp (ℤ × ℤ) ℝ A' y = c - ∑ w₁ ∈ Wₑ, S'.φ w₁ y := by
    intro x'₀ hx'₀
    refine ⟨S'.gTilde x₀ - ∑ w ∈ S'.W \ Wₑ, S'.φ w x'₀, fun y hy ↦ ?_⟩
    have hyq : y ∈ planarCoset q x₀ := planarCoset_subset_of_dvd (dvd_mul_left q m) hx'₀ hy
    have hdecomp := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u y) S'.indicator_decomp
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply] at hdecomp
    rw [hgT_const y hyq] at hdecomp
    have hW_split : ∑ w ∈ S'.W, S'.φ w y =
        (∑ w ∈ Wₑ, S'.φ w y) + ∑ w ∈ S'.W \ Wₑ, S'.φ w y := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hWₑ_sub]
    have hT_eq : ∑ w ∈ S'.W \ Wₑ, S'.φ w y = ∑ w ∈ S'.W \ Wₑ, S'.φ w x'₀ :=
      Finset.sum_congr rfl fun w hw ↦ hm_const x'₀ hx'₀ w hw y hy
    rw [hW_split, hT_eq] at hdecomp; linarith
  -- First and second moment calculation on any subcoset x'₀ + m q ℤ²: |Wₑ| ≤ 3 and c = 2 if 3
  have hcard_le_3_and_c : ∀ x'₀ ∈ planarCoset q x₀, ∀ c : ℝ,
      (∀ y ∈ planarCoset (m * q) x'₀, indicatorLp (ℤ × ℤ) ℝ A' y = c - ∑ w₁ ∈ Wₑ, S'.φ w₁ y) →
      Wₑ.card ≤ 3 ∧ (Wₑ.card = 3 → c = 2) := by
    intro x'₀ hx'₀ c hc
    have hmoms := tendsto_sum_moments_equidistributed hWₑ_indep
      (fun w hw ↦ hunit w (hWₑ_sub hw)) hWₑ_eq hx'₀ hm_pos
    have h1_avg : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          indicatorLp (ℤ × ℤ) ℝ A' (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
        Filter.atTop (nhds (c - (Wₑ.card : ℝ) / 2)) := by
      have ht := (tendsto_const_nhds (x := c)).sub hmoms.1
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpt : ∀ h₁ h₂ : ℕ,
          indicatorLp (ℤ × ℤ) ℝ A' (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))) =
            c - ∑ w₁ ∈ Wₑ, S'.φ w₁ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))) :=
        fun h₁ h₂ ↦ hc _ (mem_planarCoset_iff.mpr ⟨((h₁ : ℤ), (h₂ : ℤ)), rfl⟩)
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_sub]
      field_simp [hN0]
    have h2_avg : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          (indicatorLp (ℤ × ℤ) ℝ A' (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2)
        Filter.atTop (nhds ((c - (Wₑ.card : ℝ) / 2) ^ 2 + (Wₑ.card : ℝ) / 12)) := by
      have ht := ((tendsto_const_nhds (x := c ^ 2)).sub (hmoms.1.const_mul (2 * c))).add hmoms.2
      have hlim_eq : c ^ 2 - 2 * c * ((Wₑ.card : ℝ) / 2) +
          ((Wₑ.card : ℝ) ^ 2 / 4 + (Wₑ.card : ℝ) / 12) =
          (c - (Wₑ.card : ℝ) / 2) ^ 2 + (Wₑ.card : ℝ) / 12 := by ring
      rw [hlim_eq] at ht
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpt : ∀ h₁ h₂ : ℕ,
          (indicatorLp (ℤ × ℤ) ℝ A' (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2 =
            c ^ 2 - 2 * c * (∑ w₁ ∈ Wₑ, S'.φ w₁ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) +
              (∑ w₁ ∈ Wₑ, S'.φ w₁ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2 :=
        fun h₁ h₂ ↦ by rw [hc _ (mem_planarCoset_iff.mpr ⟨((h₁ : ℤ), (h₂ : ℤ)), rfl⟩)]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hN0]
    have hsq_eq : ∀ N : ℕ, ((N : ℝ) ^ 2)⁻¹ *
        ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          (indicatorLp (ℤ × ℤ) ℝ A' (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          indicatorLp (ℤ × ℤ) ℝ A' (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))) := fun N ↦ by
      congr 1; refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
      rw [indicatorLp_apply]
      by_cases hmem : x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)) ∈ A'
      · rw [Set.indicator_of_mem hmem]; norm_num
      · rw [Set.indicator_of_notMem hmem]; norm_num
    have hθ_eq : c - (Wₑ.card : ℝ) / 2 =
        (c - (Wₑ.card : ℝ) / 2) ^ 2 + (Wₑ.card : ℝ) / 12 :=
      tendsto_nhds_unique h1_avg (h2_avg.congr hsq_eq)
    have hcard_le : (Wₑ.card : ℝ) ≤ 3 := by nlinarith [sq_nonneg (c - (Wₑ.card : ℝ) / 2 - 1 / 2)]
    refine ⟨by exact_mod_cast hcard_le, fun h3 ↦ ?_⟩
    rw [h3] at hθ_eq; push_cast at hθ_eq
    nlinarith [sq_nonneg (c - 2)]
  -- Derivative elimination argument: forces |Wₑ| = 3 and degree 1 for every w₁ ∈ Wₑ
  obtain ⟨c₀, hc₀⟩ := honea x₀ (mem_planarCoset_self q x₀)
  have hcard_le3 : Wₑ.card ≤ 3 := (hcard_le_3_and_c x₀ (mem_planarCoset_self q x₀) c₀ hc₀).1
  have hdeg_lt : ∀ w₁ ∈ Wₑ, ∀ P : ℝ[X], 1 ≤ P.natDegree → Irrational P.leadingCoeff →
      (∀ n k : ℤ, ((S'.φ w₁ (x₀ + n • ((q : ℤ) • w₁) + k • ((q : ℤ) • dualVec w₁)) : ℝ) :
        UnitAddCircle) = ((P.eval (k : ℝ) : ℝ) : UnitAddCircle)) →
      P.natDegree < (Wₑ.erase w₁).card := by
    intro w₁ hw₁ P hdeg hirr heval
    by_contra hge; push Not at hge
    -- Eliminate all w ∈ Wₑ.erase w₁ using directional derivatives along m q w
    have hw₁_prim := (isPlanarIndepPrimitiveSet_iff.mp hWₑ_indep).1 w₁ hw₁
    have hmod_one : ∀ y ∈ planarCoset (m * q) x₀,
        ((S'.φ w₁ y : ℝ) : UnitAddCircle) =
          ((c₀ : ℝ) : UnitAddCircle) - ∑ w' ∈ Wₑ.erase w₁, ((S'.φ w' y : ℝ) : UnitAddCircle) := by
      intro y hy
      have h1 := hc₀ y hy
      rw [← Finset.add_sum_erase _ _ hw₁] at h1
      have hind_zero : ((indicatorLp (ℤ × ℤ) ℝ A' y : ℝ) : UnitAddCircle) = 0 := by
        by_cases hmem : y ∈ A' <;> simp [indicatorLp_apply, hmem]
      have h2 := congrArg (fun r : ℝ ↦ (r : UnitAddCircle)) h1
      have hsum_coe : (((∑ x ∈ Wₑ.erase w₁, S'.φ x y : ℝ) : ℝ) : UnitAddCircle) =
          ∑ x ∈ Wₑ.erase w₁, ((S'.φ x y : ℝ) : UnitAddCircle) :=
        map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
      rw [hind_zero, AddCircle.coe_sub, AddCircle.coe_add, hsum_coe] at h2
      have h3 : ((S'.φ w₁ y : ℝ) : UnitAddCircle) +
          ∑ x ∈ Wₑ.erase w₁, ((S'.φ x y : ℝ) : UnitAddCircle) = ((c₀ : ℝ) : UnitAddCircle) :=
        (sub_eq_zero.mp h2.symm).symm
      exact eq_sub_of_add_eq h3
    have hper_w (w' : ℤ × ℤ) (hw' : w' ∈ Wₑ) (z : ℤ × ℤ) :
        S'.φ w' (z + ((m * q : ℕ) : ℤ) • w') = S'.φ w' z := by
      have hp : IsDirPeriodic ((q : ℤ) • w') (S'.φ w' : ℤ × ℤ → ℝ) := by
        simpa [Nat.cast_smul_eq_nsmul] using hφ_per w' (hWₑ_sub hw')
      have hmz := (isDirPeriodic_iff.mp (hp.zsmul (m : ℤ))) z
      rwa [show (m : ℤ) • ((q : ℤ) • w') = ((m * q : ℕ) : ℤ) • w' by
        push_cast; ext <;> simp <;> ring] at hmz
    let Pm : ℝ[X] := P.comp (Polynomial.C (m : ℝ) * Polynomial.X + Polynomial.C 0)
    have hPm_props := poly_comp_linear_props P (Nat.cast_ne_zero.mpr hm_pos.ne') 0
    have hPm_deg : Pm.natDegree = P.natDegree := hPm_props.1
    have hPm_irr : Irrational Pm.leadingCoeff := by
      rw [hPm_props.2, ← Nat.cast_pow]; exact hirr.mul_natCast (pow_ne_zero _ hm_pos.ne')
    have hPm_eval (t : ℤ) :
        ((S'.φ w₁ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁)) : ℝ) : UnitAddCircle) =
          ((Pm.eval (t : ℝ) : ℝ) : UnitAddCircle) := by
      have h1 : x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁) =
          x₀ + (0 : ℤ) • ((q : ℤ) • w₁) + ((m : ℤ) * t) • ((q : ℤ) • dualVec w₁) := by
        push_cast; ext <;> simp <;> ring
      rw [h1, heval 0 ((m : ℤ) * t)]
      simp [Pm, Polynomial.eval_comp]
    have hcard_er : (Wₑ.erase w₁).card ≤ 2 := by rw [Finset.card_erase_of_mem hw₁]; omega
    rcases Nat.le_succ_iff.mp hcard_er with hle1 | hcard2
    · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
      · -- |Wₑ.erase w₁| = 0: φ w₁ = c₀ mod 1 on x₀ + m q ℤ², so Pm(t+1) - Pm(t) = 0 mod 1
        have her0 : Wₑ.erase w₁ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
        have h1 := poly_shift_sub_props Pm (by omega) hPm_irr (d := (1 : ℤ)) one_ne_zero
        have h1irr : Irrational (Pm.comp (Polynomial.X + Polynomial.C 1) - Pm).leadingCoeff := by
          simpa only [Int.cast_one] using h1.2
        refine not_forall_int_poly_mod_one_zero _ h1irr fun t ↦ ?_
        have hev : (Pm.comp (Polynomial.X + Polynomial.C 1) - Pm).eval (t : ℝ) =
            Pm.eval ((t + 1 : ℤ) : ℝ) - Pm.eval (t : ℝ) := by simp [Int.cast_add, Int.cast_one]
        rw [hev, AddCircle.coe_sub, ← hPm_eval (t + 1), ← hPm_eval t,
          hmod_one _ (mem_planarCoset_iff.mpr ⟨(t + 1) • dualVec w₁, rfl⟩),
          hmod_one _ (mem_planarCoset_iff.mpr ⟨t • dualVec w₁, rfl⟩), her0]; simp
      · -- |Wₑ.erase w₁| = 1: say Wₑ.erase w₁ = {w₂}, take one derivative along m q w₂
        obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp hcard1
        have hw₂_mem : w₂ ∈ Wₑ.erase w₁ := hw₂_eq ▸ Finset.mem_singleton_self w₂
        have hw₂_Wₑ : w₂ ∈ Wₑ := Finset.mem_of_mem_erase hw₂_mem
        have hw₂_ne : w₁ ≠ w₂ := (Finset.ne_of_mem_erase hw₂_mem).symm
        set d₂ : ℤ := wedge w₁ w₂
        have hd₂ : d₂ ≠ 0 := (isPlanarIndepPrimitiveSet_iff.mp hWₑ_indep).2 w₁ hw₁ w₂ hw₂_Wₑ hw₂_ne
        have h1 := poly_shift_sub_props Pm (by omega) hPm_irr hd₂
        refine not_forall_int_poly_mod_one_zero _ h1.2 fun t ↦ ?_
        have hev : (Pm.comp (Polynomial.X + Polynomial.C (d₂ : ℝ)) - Pm).eval (t : ℝ) =
            Pm.eval ((t + d₂ : ℤ) : ℝ) - Pm.eval (t : ℝ) := by simp [Int.cast_add]
        rw [hev, AddCircle.coe_sub, ← hPm_eval t]
        have hshift_eq : ((Pm.eval ((t + d₂ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
            ((S'.φ w₁ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁) + ((m * q : ℕ) : ℤ) • w₂) : ℝ) :
              UnitAddCircle) := by
          have h2 := coset_eval_eq_wedge hw₁_prim heval
            (x'₀ := x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁))
            ((m : ℤ) • (t • dualVec w₁))
            (by push_cast; ext <;> simp <;> ring) m w₂
          rw [h2]; congr 1
          have hw_calc : wedge w₁ ((m : ℤ) • w₂ + (m : ℤ) • (t • dualVec w₁)) =
              (m : ℤ) * (t + d₂) := by
            rw [wedge_add_right, wedge_zsmul_right, wedge_zsmul_right, wedge_zsmul_right,
              wedge_dualVec hw₁_prim]; dsimp only [d₂]; ring
          rw [hw_calc]; simp [Pm, Polynomial.eval_comp]
        rw [hshift_eq,
          hmod_one _ (mem_planarCoset_iff.mpr ⟨t • dualVec w₁ + w₂, by rw [smul_add]; abel⟩),
          hmod_one _ (mem_planarCoset_iff.mpr ⟨t • dualVec w₁, rfl⟩), hw₂_eq]
        simp only [Finset.sum_singleton, hper_w w₂ hw₂_Wₑ, sub_self]
    · -- |Wₑ.erase w₁| = 2: say Wₑ.erase w₁ = {w₂, w₃}, take two derivatives along m q w₂ and m q w₃
      obtain ⟨w₂, w₃, hw23_ne, hw23_eq⟩ := Finset.card_eq_two.mp hcard2
      have hw₂_mem : w₂ ∈ Wₑ.erase w₁ := hw23_eq ▸ Finset.mem_insert_self w₂ {w₃}
      have hw₃_mem : w₃ ∈ Wₑ.erase w₁ :=
        hw23_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₃)
      have hw₂_Wₑ : w₂ ∈ Wₑ := Finset.mem_of_mem_erase hw₂_mem
      have hw₃_Wₑ : w₃ ∈ Wₑ := Finset.mem_of_mem_erase hw₃_mem
      set d₂ : ℤ := wedge w₁ w₂
      set d₃ : ℤ := wedge w₁ w₃
      have hd₂ : d₂ ≠ 0 := (isPlanarIndepPrimitiveSet_iff.mp hWₑ_indep).2 w₁ hw₁ w₂ hw₂_Wₑ
        (Finset.ne_of_mem_erase hw₂_mem).symm
      have hd₃ : d₃ ≠ 0 := (isPlanarIndepPrimitiveSet_iff.mp hWₑ_indep).2 w₁ hw₁ w₃ hw₃_Wₑ
        (Finset.ne_of_mem_erase hw₃_mem).symm
      have hdeg2 : 2 ≤ Pm.natDegree := by omega
      have h1 := poly_shift_sub_props Pm (by omega) hPm_irr hd₂
      let Q₁ : ℝ[X] := Pm.comp (Polynomial.X + Polynomial.C (d₂ : ℝ)) - Pm
      have hQ₁_deg : 1 ≤ Q₁.natDegree := by have := h1.1; dsimp only [Q₁]; omega
      have h2 := poly_shift_sub_props Q₁ hQ₁_deg h1.2 hd₃
      refine not_forall_int_poly_mod_one_zero _ h2.2 fun t ↦ ?_
      have hev : (Q₁.comp (Polynomial.X + Polynomial.C (d₃ : ℝ)) - Q₁).eval (t : ℝ) =
          (Pm.eval ((t + d₃ + d₂ : ℤ) : ℝ) - Pm.eval ((t + d₃ : ℤ) : ℝ)) -
            (Pm.eval ((t + d₂ : ℤ) : ℝ) - Pm.eval (t : ℝ)) := by
        simp [Q₁, Int.cast_add]
      have hval (a b : ℤ) : ((Pm.eval ((t + a * d₂ + b * d₃ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
          ((S'.φ w₁ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + a • w₂ + b • w₃)) : ℝ) :
            UnitAddCircle) := by
        have hpt := coset_eval_eq_wedge hw₁_prim heval
          (x'₀ := x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + a • w₂ + b • w₃))
          ((m : ℤ) • (t • dualVec w₁ + a • w₂ + b • w₃))
          (by push_cast; ext <;> simp <;> ring) 1 0
        have hw_c : wedge w₁ (((1 : ℕ) : ℤ) • (0 : ℤ × ℤ) +
            (m : ℤ) • (t • dualVec w₁ + a • w₂ + b • w₃)) =
            (m : ℤ) * (t + a * d₂ + b * d₃) := by
          simp only [Nat.cast_one, one_smul, zero_add, wedge_zsmul_right, wedge_add_right,
            wedge_dualVec hw₁_prim]
          dsimp only [d₂, d₃]; ring
        have hzero : x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + a • w₂ + b • w₃) +
            ((1 * q : ℕ) : ℤ) • (0 : ℤ × ℤ) =
            x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + a • w₂ + b • w₃) := by simp
        rw [hzero, hw_c] at hpt
        rw [hpt]; congr 1; simp [Pm, Polynomial.eval_comp]
      have h11 : ((Pm.eval ((t + d₃ + d₂ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
          ((S'.φ w₁ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + (1 : ℤ) • w₂ + (1 : ℤ) • w₃)) : ℝ) :
            UnitAddCircle) := by simpa [add_assoc, add_comm d₃ d₂] using hval 1 1
      have h01 : ((Pm.eval ((t + d₃ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
          ((S'.φ w₁ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + (0 : ℤ) • w₂ + (1 : ℤ) • w₃)) : ℝ) :
            UnitAddCircle) := by simpa using hval 0 1
      have h10 : ((Pm.eval ((t + d₂ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
          ((S'.φ w₁ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + (1 : ℤ) • w₂ + (0 : ℤ) • w₃)) : ℝ) :
            UnitAddCircle) := by simpa using hval 1 0
      have h00 : ((Pm.eval (t : ℝ) : ℝ) : UnitAddCircle) =
          ((S'.φ w₁ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + (0 : ℤ) • w₂ + (0 : ℤ) • w₃)) : ℝ) :
            UnitAddCircle) := by simpa using hval 0 0
      rw [hev, AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_sub, h11, h01, h10, h00,
        hmod_one _ (mem_planarCoset_iff.mpr ⟨_, rfl⟩),
        hmod_one _ (mem_planarCoset_iff.mpr ⟨_, rfl⟩),
        hmod_one _ (mem_planarCoset_iff.mpr ⟨_, rfl⟩),
        hmod_one _ (mem_planarCoset_iff.mpr ⟨_, rfl⟩), hw23_eq]
      simp only [Finset.sum_pair hw23_ne, one_smul, zero_smul, add_zero]
      have hp2a : S'.φ w₂ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₂ + w₃)) =
          S'.φ w₂ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₃)) := by
        rw [show x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₂ + w₃) =
          (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₃)) + ((m * q : ℕ) : ℤ) • w₂ by
            simp only [smul_add]; abel, hper_w w₂ hw₂_Wₑ]
      have hp2b : S'.φ w₂ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₂)) =
          S'.φ w₂ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁)) := by
        rw [smul_add, ← add_assoc, hper_w w₂ hw₂_Wₑ]
      have hp3a : S'.φ w₃ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₂ + w₃)) =
          S'.φ w₃ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₂)) := by
        rw [smul_add, ← add_assoc, hper_w w₃ hw₃_Wₑ]
      have hp3b : S'.φ w₃ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁ + w₃)) =
          S'.φ w₃ (x₀ + ((m * q : ℕ) : ℤ) • (t • dualVec w₁)) := by
        rw [smul_add, ← add_assoc, hper_w w₃ hw₃_Wₑ]
      rw [hp2a, hp2b, hp3a, hp3b]; abel
  -- Now deduce |Wₑ| = 3 and every P has degree 1
  obtain ⟨w_ex, hw_ex⟩ := Finset.nonempty_iff_ne_empty.mpr hWₑ_empty
  obtain ⟨Pex, hPex_deg, hPex_irr, hPex_ev, _⟩ :=
    isRefinedUnitCosetEquidistributed_iff.mp (hWₑ_ref w_ex hw_ex)
  have hlt_ex := hdeg_lt w_ex hw_ex Pex hPex_deg hPex_irr hPex_ev
  have hcard3 : Wₑ.card = 3 := by
    rw [Finset.card_erase_of_mem hw_ex] at hlt_ex; omega
  refine ⟨hpart1, Or.inr ⟨hcard3, fun y hy ↦ ?_⟩, fun w₁ hw₁ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := honea y hy
    have hc2 : c = 2 := (hcard_le_3_and_c y hy c hc).2 hcard3
    have hy0 := hc y (mem_planarCoset_self (m * q) y)
    linarith
  · obtain ⟨P, hdeg, hirr, heval, hlin⟩ :=
      isRefinedUnitCosetEquidistributed_iff.mp (hWₑ_ref w₁ hw₁)
    have hlt := hdeg_lt w₁ hw₁ P hdeg hirr heval
    rw [Finset.card_erase_of_mem hw₁, hcard3] at hlt
    have hdeg1 : P.natDegree = 1 := by omega
    obtain ⟨hli, hfr⟩ := hlin hdeg1
    exact ⟨P.coeff 1, P.coeff 0, hli, hfr⟩

/-! ### 5. Proposition 8.7: Structured Solution in Normal Form -/

/-- Normal form coset partition of `[q]²` for an indicator structured solution
(`ptc_variants.tex:992-1007`). -/
structure NormalFormAt {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    (S' : IndicatorStructuredSolution f g A') (q : ℕ) where
  /-- Combinatorial cosets $\Sigma_{q,(\mathrm{c})} \subseteq [q]^2$. -/
  combCosets : Finset (ℤ × ℤ)
  /-- Equidistributed cosets $\Sigma_{q,(\mathrm{e})} \subseteq [q]^2$. -/
  equidCosets : Finset (ℤ × ℤ)
  /-- Zero cosets $\Sigma_{q,(0)} \subseteq [q]^2$. -/
  zeroCosets : Finset (ℤ × ℤ)
  disj_ce : Disjoint combCosets equidCosets
  disj_c0 : Disjoint combCosets zeroCosets
  disj_e0 : Disjoint equidCosets zeroCosets
  union_eq : combCosets ∪ equidCosets ∪ zeroCosets = boxFundDom q
  /-- Combinatorial cosets: a unique active $w_{x_0} \in W$ takes $\{0, 1\}$-values, all other
  $\varphi'_w$ vanish, and $\tilde g' = 1$. -/
  comb_spec : ∀ x₀ ∈ combCosets, ∃ w₀ ∈ S'.W,
    (∀ y ∈ planarCoset q x₀, S'.φ w₀ y = 0 ∨ S'.φ w₀ y = 1) ∧
    (∀ w ∈ S'.W, w ≠ w₀ → ∀ y ∈ planarCoset q x₀, S'.φ w y = 0) ∧
    (∀ y ∈ planarCoset q x₀, S'.gTilde y = 1)
  /-- Equidistributed cosets: $\tilde g' = 2$, exactly three active directions
  $W_{x_0,q,(\mathrm{e})} \subseteq W$, all other $\varphi'_w$ vanish, and each active
  $\varphi'_w$ is a linear fractional part with $\mathbb{Q}$-independent coefficients
  (`\label{relation}` and `\label{rel-2}`). -/
  equid_spec : ∀ x₀ ∈ equidCosets,
    (∀ y ∈ planarCoset q x₀, S'.gTilde y = 2) ∧
    ∃ Wₑ ⊆ S'.W, Wₑ.card = 3 ∧
      (∀ w ∈ S'.W, w ∉ Wₑ → ∀ y ∈ planarCoset q x₀, S'.φ w y = 0) ∧
      (∀ w ∈ Wₑ, ∃ α β : ℝ, LinearIndependent ℚ ![α, β, (1 : ℝ)] ∧
        (∀ n m : ℤ, S'.φ w (x₀ + n • ((q : ℤ) • w) + m • ((q : ℤ) • dualVec w)) =
          Int.fract (α * (m : ℝ) + β)) ∧
        (∀ y ∈ planarCoset q x₀,
          S'.φ w y = Int.fract
            (α * (wedge w ((y - x₀).1 / (q : ℤ), (y - x₀).2 / (q : ℤ)) : ℝ) + β)))
  /-- Zero cosets: all $\varphi'_w$ vanish and $\tilde g'$ is constantly $0$ or $1$. -/
  zero_spec : ∀ x₀ ∈ zeroCosets,
    (∀ w ∈ S'.W, ∀ y ∈ planarCoset q x₀, S'.φ w y = 0) ∧
    ((∀ y ∈ planarCoset q x₀, S'.gTilde y = 0) ∨ (∀ y ∈ planarCoset q x₀, S'.gTilde y = 1))

private lemma sub_mem_boxLatticeSubgroup_iff_mem_planarCoset (q : ℕ+) (y x₀ : ℤ × ℤ) :
    y - x₀ ∈ boxLatticeSubgroup q ↔ y ∈ planarCoset (q : ℕ) x₀ := by
  rw [mem_boxLatticeSubgroup_iff, mem_planarCoset_iff]
  constructor
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine ⟨(k₁, k₂), by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have : y.1 - x₀.1 = ((q : ℕ) : ℤ) * k₁ := hk₁
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have : y.2 - x₀.2 = ((q : ℕ) : ℤ) * k₂ := hk₂
        linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨k.1, ?_⟩, ⟨k.2, ?_⟩⟩
    · have := congrArg Prod.fst hk
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      change y.1 - x₀.1 = ((q : ℕ) : ℤ) * k.1; linarith
    · have := congrArg Prod.snd hk
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
      change y.2 - x₀.2 = ((q : ℕ) : ℤ) * k.2; linarith

private lemma linear_fract_of_basis {q : ℕ} (hq : 0 < q) {w x₀ : ℤ × ℤ} (hw : IsPrimitivePlanar w)
    {φw : BoundedFun (ℤ × ℤ) ℝ} {α β : ℝ}
    (h : ∀ n m : ℤ, φw (x₀ + n • ((q : ℤ) • w) + m • ((q : ℤ) • dualVec w)) =
      Int.fract (α * (m : ℝ) + β))
    {y : ℤ × ℤ} (hy : y ∈ planarCoset q x₀) :
    φw y = Int.fract (α * (wedge w ((y - x₀).1 / (q : ℤ), (y - x₀).2 / (q : ℤ)) : ℝ) + β) := by
  obtain ⟨k, rfl⟩ := mem_planarCoset_iff.mp hy
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  have hdiv : ((x₀ + (q : ℤ) • k - x₀).1 / (q : ℤ), (x₀ + (q : ℤ) • k - x₀).2 / (q : ℤ)) = k := by
    ext <;> simp [Int.mul_ediv_cancel_left _ hq0]
  have hdecomp := planar_cramer hw k
  have hpt : x₀ + (q : ℤ) • k =
      x₀ + (-wedge (dualVec w) k) • ((q : ℤ) • w) + (wedge w k) • ((q : ℤ) • dualVec w) := by
    nth_rw 1 [hdecomp]; ext <;> simp <;> ring
  rw [hdiv, hpt, h (-wedge (dualVec w) k) (wedge w k)]

private lemma linearIndependent_scale_shift {α β : ℝ} {k : ℕ} (hk : 0 < k) (m₀ : ℤ)
    (hli : LinearIndependent ℚ ![α, β, (1 : ℝ)]) :
    LinearIndependent ℚ ![(k : ℝ) * α, α * (m₀ : ℝ) + β, (1 : ℝ)] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc
  have hc' : (c 0 : ℝ) * ((k : ℝ) * α) + (c 1 : ℝ) * (α * (m₀ : ℝ) + β) + (c 2 : ℝ) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def] using hc
  have hc0 := hli ![c 0 * (k : ℚ) + c 1 * (m₀ : ℚ), c 1, c 2] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Rat.smul_def, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]; linarith)
  have hck : c 0 * (k : ℚ) = 0 := by
    have h0 : c 0 * (k : ℚ) + c 1 * (m₀ : ℚ) = 0 := hc0 0
    rw [show c 1 = 0 from hc0 1, zero_mul, add_zero] at h0; exact h0
  intro i; fin_cases i <;>
    [exact (mul_eq_zero.mp hck).resolve_right (Nat.cast_ne_zero.mpr hk.ne');
     exact hc0 1; exact hc0 2]

/-- Proposition 8.7 (`\label{Struct-sol}`, `ptc_variants.tex:992-1021`): every planar indicator
tiling $f * \mathbf{1}_A = g$ with $f \neq 0$ and
$g \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{p}}$ admits an indicator function structured
solution $(\mathbf{1}_{A'}, \tilde g', W, (\varphi'_w)_{w \in W})$ in normal form for all
sufficiently divisible $q$, with $\tilde g'$ taking values in $\{0, 1, 2\}$. -/
theorem exists_normalForm_indicatorStructuredSolution
    {f : (ℤ × ℤ) →₀ ℤ} (hf : f ≠ 0) {g : BoundedFun (ℤ × ℤ) ℤ}
    (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ) {A : Set (ℤ × ℤ)}
    (hsol : convLp f (indicatorLp (ℤ × ℤ) ℤ A) = g) :
    ∃ (A' : Set (ℤ × ℤ)) (S' : IndicatorStructuredSolution f g A'),
      (∀ x : ℤ × ℤ, S'.gTilde x = 0 ∨ S'.gTilde x = 1 ∨ S'.gTilde x = 2) ∧
      EventuallyDivisible fun q ↦ Nonempty (NormalFormAt S' q) := by
  classical
  obtain ⟨S₀, hunit₀⟩ := exists_indicatorStructuredSolution_unit f hf hg A hsol
  obtain ⟨A', S₁, -, -, hunit₁, href⟩ :=
    exists_refined_indicatorStructuredSolution hg S₀ hunit₀
  have hmc := moment_consequences S₁ hunit₁ href
  have hcomb := at_most_one_nonperiodic_comb S₁ href
  obtain ⟨q₀, hq₀_pos, hq₀_spec⟩ := eventuallyDivisible_iff.mp <|
    ((hmc.and hcomb).and
      (isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
        (mem_periodicSubgroup_iff.mp S₁.gTilde_periodic))).and
      (EventuallyDivisible.forall_finset S₁.W fun w hw ↦ S₁.φ_periodic w hw)
  obtain ⟨⟨⟨⟨Γc, Γe, hdisj₀, hunion, hΓc, hΓe, hmc₀⟩, hcomb₀⟩, hgT₀_per⟩, hφ₀_per⟩ :=
    hq₀_spec q₀ hq₀_pos dvd_rfl
  let Pset' : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    Γc.filter fun p ↦ IsPeriodicOnCoset q₀ (S₁.φ p.1) p.2
  have hper_P' : ∀ p : Pset', ∃ q' : ℕ, 0 < q' ∧ q₀ ∣ q' ∧
      ∀ y ∈ planarCoset q₀ p.1.2, ∀ h : ℤ × ℤ, S₁.φ p.1.1 (y + (q' : ℤ) • h) = S₁.φ p.1.1 y :=
    fun p ↦ isPeriodicOnCoset_iff.mp (Finset.mem_filter.mp p.2).2
  choose qP' hqP'_pos hqP'_dvd hqP'_per using hper_P'
  let M' : ℕ := ∏ p : Pset', (qP' p / q₀)
  have hM'_pos : 0 < M' := Finset.prod_pos fun p _ ↦
    Nat.div_pos (Nat.le_of_dvd (hqP'_pos p) (hqP'_dvd p)) hq₀_pos
  let q_clean : ℕ := M' * q₀
  have hqc_pos : 0 < q_clean := Nat.mul_pos hM'_pos hq₀_pos
  have hq₀_dvd_qc : q₀ ∣ q_clean := dvd_mul_left q₀ M'
  -- For any (w, x₀) ∈ Pset', S₁.φ w is constant on every q_clean-subcoset of x₀ + q₀ ℤ²
  have hP'_const : ∀ (p : (ℤ × ℤ) × (ℤ × ℤ)) (hp : p ∈ Pset') (x₁ : ℤ × ℤ),
      x₁ ∈ planarCoset q₀ p.2 → ∀ y ∈ planarCoset q_clean x₁, S₁.φ p.1 y = S₁.φ p.1 x₁ := by
    intro p hp x₁ hx₁ y hy
    obtain ⟨k, rfl⟩ := mem_planarCoset_iff.mp hy
    have hdvd : qP' ⟨p, hp⟩ ∣ q_clean := by
      have h1 : (qP' ⟨p, hp⟩ / q₀) ∣ M' :=
        Finset.dvd_prod_of_mem (fun r : Pset' ↦ qP' r / q₀) (Finset.mem_univ (⟨p, hp⟩ : Pset'))
      have h2 := Nat.mul_dvd_mul_right h1 q₀
      rwa [Nat.div_mul_cancel (hqP'_dvd ⟨p, hp⟩)] at h2
    obtain ⟨r, hr⟩ := hdvd
    have hpt : x₁ + (q_clean : ℤ) • k = x₁ + (qP' ⟨p, hp⟩ : ℤ) • ((r : ℤ) • k) := by
      rw [hr]; push_cast; ext <;> simp <;> ring
    rw [hpt]; exact hqP'_per ⟨p, hp⟩ x₁ hx₁ ((r : ℤ) • k)
  -- Define the q_clean-periodic shift c_shift w y = S₁.φ w x₁ when (w, x₀) ∈ Pset', else 0
  let rep0 (y : ℤ × ℤ) : ℤ × ℤ := fundDomProj (isFundamentalDomain_boxFundDom ⟨q₀, hq₀_pos⟩) y
  let rep1 (y : ℤ × ℤ) : ℤ × ℤ := fundDomProj (isFundamentalDomain_boxFundDom ⟨q_clean, hqc_pos⟩) y
  have hrep0_mem (y : ℤ × ℤ) : rep0 y ∈ boxFundDom q₀ ∧ y ∈ planarCoset q₀ (rep0 y) :=
    ⟨Finset.mem_coe.mp (fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q₀, hq₀_pos⟩) y),
      (sub_mem_boxLatticeSubgroup_iff_mem_planarCoset ⟨q₀, hq₀_pos⟩ y (rep0 y)).mp
        (sub_fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q₀, hq₀_pos⟩) y)⟩
  have hrep1_mem (y : ℤ × ℤ) : rep1 y ∈ boxFundDom q_clean ∧ y ∈ planarCoset q_clean (rep1 y) :=
    ⟨Finset.mem_coe.mp (fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q_clean, hqc_pos⟩) y),
      (sub_mem_boxLatticeSubgroup_iff_mem_planarCoset ⟨q_clean, hqc_pos⟩ y (rep1 y)).mp
        (sub_fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q_clean, hqc_pos⟩) y)⟩
  have hrep0_eq (y : ℤ × ℤ) (x₀ : ℤ × ℤ) (hx₀ : x₀ ∈ boxFundDom q₀) (hy : y ∈ planarCoset q₀ x₀) :
      rep0 y = x₀ := (fundDomProj_eq_iff (isFundamentalDomain_boxFundDom ⟨q₀, hq₀_pos⟩)).mpr
    ⟨Finset.mem_coe.mpr hx₀,
      (sub_mem_boxLatticeSubgroup_iff_mem_planarCoset ⟨q₀, hq₀_pos⟩ y x₀).mpr hy⟩
  have hrep1_eq (y : ℤ × ℤ) (x₁ : ℤ × ℤ) (hx₁ : x₁ ∈ boxFundDom q_clean)
      (hy : y ∈ planarCoset q_clean x₁) : rep1 y = x₁ :=
    (fundDomProj_eq_iff (isFundamentalDomain_boxFundDom ⟨q_clean, hqc_pos⟩)).mpr
      ⟨Finset.mem_coe.mpr hx₁,
        (sub_mem_boxLatticeSubgroup_iff_mem_planarCoset ⟨q_clean, hqc_pos⟩ y x₁).mpr hy⟩
  have hrep_per (y h : ℤ × ℤ) :
      rep1 (y + (q_clean : ℤ) • h) = rep1 y ∧ rep0 (y + (q_clean : ℤ) • h) = rep0 y := by
    refine ⟨?_, ?_⟩
    · exact hrep1_eq _ (rep1 y) (hrep1_mem y).1 <| by
        obtain ⟨k, hk⟩ := mem_planarCoset_iff.mp (hrep1_mem y).2
        exact mem_planarCoset_iff.mpr ⟨k + h, by nth_rw 1 [hk]; rw [smul_add]; abel⟩
    · exact hrep0_eq _ (rep0 y) (hrep0_mem y).1 <| by
        obtain ⟨k, hk⟩ := mem_planarCoset_iff.mp (hrep0_mem y).2
        obtain ⟨m, hm⟩ := hq₀_dvd_qc
        exact mem_planarCoset_iff.mpr ⟨k + (m : ℤ) • h, by
          nth_rw 1 [hk]; rw [hm]; push_cast; ext <;> simp <;> ring⟩
  let cShift (w : ℤ × ℤ) (y : ℤ × ℤ) : ℝ :=
    if (w, rep0 y) ∈ Pset' then S₁.φ w (rep1 y) else 0
  have hcShift_per (w y h : ℤ × ℤ) : cShift w (y + (q_clean : ℤ) • h) = cShift w y := by
    simp only [cShift, (hrep_per y h).1, (hrep_per y h).2]
  have hcShift_bd (w : ℤ × ℤ) (hw : w ∈ S₁.W) (y : ℤ × ℤ) : ‖cShift w y‖ ≤ 1 := by
    dsimp only [cShift]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (hunit₁ w hw _).1]; exact (hunit₁ w hw _).2
    · norm_num
  have hcShift_eq_of_mem (w y : ℤ × ℤ) (hp : (w, rep0 y) ∈ Pset') :
      cShift w y = S₁.φ w y := by
    rw [show cShift w y = S₁.φ w (rep1 y) by simp [cShift, hp]]
    have hrep1_in0 : rep1 y ∈ planarCoset q₀ (rep0 y) := by
      have h1 := (hrep1_mem y).2
      have h0 := (hrep0_mem y).2
      obtain ⟨k₁, hk₁⟩ := mem_planarCoset_iff.mp h1
      obtain ⟨k₀, hk₀⟩ := mem_planarCoset_iff.mp h0
      obtain ⟨m, hm⟩ := hq₀_dvd_qc
      refine mem_planarCoset_iff.mpr ⟨k₀ - (m : ℤ) • k₁, ?_⟩
      have h1x := congrArg Prod.fst hk₁; have h1y := congrArg Prod.snd hk₁
      have h0x := congrArg Prod.fst hk₀; have h0y := congrArg Prod.snd hk₀
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub] at h1x h0x ⊢
        rw [hm] at h1x; push_cast at h1x ⊢; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at h1y h0y ⊢
        rw [hm] at h1y; push_cast at h1y ⊢; linarith
    exact (hP'_const (w, rep0 y) hp (rep1 y) hrep1_in0 y (hrep1_mem y).2).symm
  let cShiftLp (w : ℤ × ℤ) : BoundedFun (ℤ × ℤ) ℝ :=
    if hw : w ∈ S₁.W then mkBoundedFun (cShift w) 1 (hcShift_bd w hw) else 0
  let φ' (w : ℤ × ℤ) : BoundedFun (ℤ × ℤ) ℝ := S₁.φ w - cShiftLp w
  let gTilde' : BoundedFun (ℤ × ℤ) ℝ := S₁.gTilde - ∑ w ∈ S₁.W, cShiftLp w
  have hcShiftLp_apply (w : ℤ × ℤ) (hw : w ∈ S₁.W) (y : ℤ × ℤ) : cShiftLp w y = cShift w y := by
    simp [cShiftLp, hw]
  have hφ'_apply (w : ℤ × ℤ) (hw : w ∈ S₁.W) (y : ℤ × ℤ) : φ' w y = S₁.φ w y - cShift w y := by
    simp [φ', hcShiftLp_apply w hw]
  have hgTilde'_apply (y : ℤ × ℤ) : gTilde' y = S₁.gTilde y - ∑ w ∈ S₁.W, cShift w y := by
    simp only [gTilde', lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
    congr 1; exact Finset.sum_congr rfl fun w hw ↦ hcShiftLp_apply w hw y
  have hgTilde'_per_qc (y h : ℤ × ℤ) : gTilde' (y + (q_clean : ℤ) • h) = gTilde' y := by
    rw [hgTilde'_apply, hgTilde'_apply]
    have hg1 : S₁.gTilde (y + (q_clean : ℤ) • h) = S₁.gTilde y := by
      obtain ⟨m, hm⟩ := hq₀_dvd_qc
      have := hgT₀_per y ((m : ℤ) • h)
      simpa [hm, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using this
    rw [hg1]; congr 1; exact Finset.sum_congr rfl fun w _ ↦ hcShift_per w y h
  have hgTilde'_per : gTilde' ∈ periodicSubgroup (ℤ × ℤ) ℝ := by
    rw [mem_periodicSubgroup_iff, isLatticePeriodicFun_iff_eventuallyDivisible_nsmul]
    refine eventuallyDivisible_iff.mpr ⟨q_clean, hqc_pos, fun q _ hdvd y h ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hdvd
    simpa [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using hgTilde'_per_qc y ((k : ℤ) • h)
  have hφ'_per :
      ∀ w ∈ S₁.W, EventuallyDivisible fun q ↦ IsDirPeriodic (q • w) (φ' w : ℤ × ℤ → ℝ) := by
    intro w hw
    refine eventuallyDivisible_iff.mpr ⟨q_clean, hqc_pos, fun q _ hdvd ↦ ?_⟩
    rw [isDirPeriodic_iff]; intro y
    rw [hφ'_apply w hw, hφ'_apply w hw]
    obtain ⟨k, rfl⟩ := hdvd
    have h1 : S₁.φ w (y + (q_clean * k) • w) = S₁.φ w y := by
      have hp : IsDirPeriodic ((q₀ : ℤ) • w) (S₁.φ w : ℤ × ℤ → ℝ) := by
        simpa [Nat.cast_smul_eq_nsmul] using hφ₀_per w hw
      obtain ⟨m, hm⟩ := hq₀_dvd_qc
      have hmzk := (isDirPeriodic_iff.mp (hp.zsmul ((m * k : ℕ) : ℤ))) y
      rwa [show ((m * k : ℕ) : ℤ) • ((q₀ : ℤ) • w) = (q_clean * k) • w by
        rw [hm]; push_cast; ext <;> simp <;> ring] at hmzk
    have h2 : cShift w (y + (q_clean * k) • w) = cShift w y := by
      simpa [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using hcShift_per w y ((k : ℤ) • w)
    rw [h1, h2]
  let S' : IndicatorStructuredSolution f g A' :=
    { gTilde := gTilde', gTilde_periodic := hgTilde'_per, W := S₁.W, W_indep := S₁.W_indep,
      φ := φ', φ_periodic := hφ'_per, conv_eq := S₁.conv_eq,
      decomp := by
        rw [S₁.decomp]; ext y
        simp only [gTilde', φ', lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
          Finset.sum_sub_distrib]; ring }
  -- Verify normal form at every multiple q of q_clean, and hence gTilde' ∈ {0, 1, 2} everywhere
  have hNF_at : ∀ q : ℕ, 0 < q → q_clean ∣ q → Nonempty (NormalFormAt S' q) := by
    intro q hq hdvd_qc
    have hq₀_dvd_q : q₀ ∣ q := dvd_trans hq₀_dvd_qc hdvd_qc
    let Wₑ_at (x₀ : ℤ × ℤ) : Finset (ℤ × ℤ) := S₁.W.filter fun w ↦ (w, x₀) ∈ Γe
    -- Classify each x₁ ∈ boxFundDom q via its parent x₀ = rep0 x₁ ∈ boxFundDom q₀
    let equidC : Finset (ℤ × ℤ) := (boxFundDom q).filter fun x₁ ↦ (Wₑ_at (rep0 x₁)).Nonempty
    let combC : Finset (ℤ × ℤ) := (boxFundDom q).filter fun x₁ ↦
      ¬ (Wₑ_at (rep0 x₁)).Nonempty ∧
        ∃ w₀ ∈ S₁.W, (w₀, rep0 x₁) ∈ Γc ∧ ¬ IsPeriodicOnCoset q₀ (S₁.φ w₀) (rep0 x₁)
    let zeroC : Finset (ℤ × ℤ) := (boxFundDom q).filter fun x₁ ↦
      ¬ (Wₑ_at (rep0 x₁)).Nonempty ∧
        ∀ w ∈ S₁.W, (w, rep0 x₁) ∈ Γc → IsPeriodicOnCoset q₀ (S₁.φ w) (rep0 x₁)
    have hrep0_const : ∀ x₁ ∈ boxFundDom q, ∀ y ∈ planarCoset q x₁, rep0 y = rep0 x₁ := by
      intro x₁ _ y hy
      obtain ⟨k, rfl⟩ := mem_planarCoset_iff.mp hy
      obtain ⟨m, hm⟩ := hq₀_dvd_q
      exact hrep0_eq _ (rep0 x₁) (hrep0_mem x₁).1 <| by
        obtain ⟨k₀, hk₀⟩ := mem_planarCoset_iff.mp (hrep0_mem x₁).2
        exact mem_planarCoset_iff.mpr ⟨k₀ + (m : ℤ) • k, by
          nth_rw 1 [hk₀]; rw [hm]; push_cast; ext <;> simp <;> ring⟩
    have hdisj_ce : Disjoint combC equidC :=
      Finset.disjoint_filter.mpr fun _ _ hc he ↦ hc.1 he
    have hdisj_c0 : Disjoint combC zeroC :=
      Finset.disjoint_filter.mpr fun _ _ ⟨_, w₀, hw₀, hwc, hnp⟩ ⟨_, hall⟩ ↦ hnp (hall w₀ hw₀ hwc)
    have hdisj_e0 : Disjoint equidC zeroC :=
      Finset.disjoint_filter.mpr fun _ _ he h0 ↦ h0.1 he
    have hunion_eq : combC ∪ equidC ∪ zeroC = boxFundDom q := by
      ext x₁; simp only [combC, equidC, zeroC, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hx₁
        by_cases he : (Wₑ_at (rep0 x₁)).Nonempty
        · exact Or.inl (Or.inr ⟨hx₁, he⟩)
        · by_cases hc : ∃ w₀ ∈ S₁.W, (w₀, rep0 x₁) ∈ Γc ∧ ¬ IsPeriodicOnCoset q₀ (S₁.φ w₀) (rep0 x₁)
          · exact Or.inl (Or.inl ⟨hx₁, he, hc⟩)
          · push Not at hc; exact Or.inr ⟨hx₁, he, hc⟩
    refine ⟨{
      combCosets := combC, equidCosets := equidC, zeroCosets := zeroC,
      disj_ce := hdisj_ce, disj_c0 := hdisj_c0, disj_e0 := hdisj_e0, union_eq := hunion_eq,
      comb_spec := ?_, equid_spec := ?_, zero_spec := ?_ }⟩
    · intro x₁ hx₁
      obtain ⟨hx₁_dom, hne_e, w₀, hw₀, hw₀c, hnper₀⟩ := Finset.mem_filter.mp hx₁
      refine ⟨w₀, hw₀, ?_, ?_, ?_⟩
      · intro y hy
        have hnotP : (w₀, rep0 y) ∉ Pset' := by
          rw [hrep0_const x₁ hx₁_dom y hy]
          intro hp; exact hnper₀ (Finset.mem_filter.mp hp).2
        rw [show S'.φ w₀ y = S₁.φ w₀ y by simp [S', hφ'_apply w₀ hw₀, cShift, hnotP]]
        have hy0 : y ∈ planarCoset q₀ (rep0 x₁) :=
          hrep0_const x₁ hx₁_dom y hy ▸ (hrep0_mem y).2
        exact (isUnitCosetCombinatorial_iff.mp
          (hΓc (w₀, rep0 x₁) hw₀c).toUnitCosetCombinatorial).resolve_left
            (fun hc ↦ hnper₀ (isPeriodicOnCoset_of_const hq₀_pos hc)) y hy0
      · intro w hw hne y hy
        have hwc : (w, rep0 x₁) ∈ Γc :=
          (Finset.mem_union.mp
            (hunion.symm ▸ Finset.mem_product.mpr ⟨hw, (hrep0_mem x₁).1⟩)).resolve_right
            fun he ↦ hne_e ⟨w, Finset.mem_filter.mpr ⟨hw, he⟩⟩
        have hper_w : IsPeriodicOnCoset q₀ (S₁.φ w) (rep0 x₁) := by
          by_contra hnper_w
          have h01_w := (isUnitCosetCombinatorial_iff.mp
            (hΓc (w, rep0 x₁) hwc).toUnitCosetCombinatorial).resolve_left fun hc ↦
              hnper_w (isPeriodicOnCoset_of_const hq₀_pos hc)
          have h01_0 := (isUnitCosetCombinatorial_iff.mp
            (hΓc (w₀, rep0 x₁) hw₀c).toUnitCosetCombinatorial).resolve_left fun hc ↦
              hnper₀ (isPeriodicOnCoset_of_const hq₀_pos hc)
          exact hne (hcomb₀ (rep0 x₁) (hrep0_mem x₁).1 w hw w₀ hw₀ h01_w hnper_w h01_0 hnper₀)
        have hP : (w, rep0 y) ∈ Pset' := by
          rw [hrep0_const x₁ hx₁_dom y hy]; exact Finset.mem_filter.mpr ⟨hwc, hper_w⟩
        rw [show S'.φ w y = S₁.φ w y - cShift w y from hφ'_apply w hw y,
          hcShift_eq_of_mem w y hP, sub_self]
      · intro y hy
        have hy0 : y ∈ planarCoset q₀ (rep0 x₁) :=
          hrep0_const x₁ hx₁_dom y hy ▸ (hrep0_mem y).2
        have hind_w₀ : indicatorLp (ℤ × ℤ) ℝ A' y = 1 - S₁.φ w₀ y :=
          (isRefinedUnitCosetCombinatorial_iff.mp (hΓc (w₀, rep0 x₁) hw₀c)).resolve_left
            (fun hc ↦ hnper₀ (isPeriodicOnCoset_of_const hq₀_pos hc)) y hy0
        have hnotP : (w₀, rep0 y) ∉ Pset' := by
          rw [hrep0_const x₁ hx₁_dom y hy]
          intro hp; exact hnper₀ (Finset.mem_filter.mp hp).2
        have hφw₀ : S'.φ w₀ y = S₁.φ w₀ y := by simp [S', hφ'_apply w₀ hw₀, cShift, hnotP]
        have hdecomp := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u y) S'.indicator_decomp
        simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply] at hdecomp
        have hsum_eq : ∑ w ∈ S'.W, S'.φ w y = S'.φ w₀ y := by
          rw [← Finset.add_sum_erase _ _ hw₀]
          have hrest : ∑ w ∈ S'.W.erase w₀, S'.φ w y = 0 := Finset.sum_eq_zero fun w hw' ↦ by
            have hwW := Finset.mem_of_mem_erase hw'
            have hne := Finset.ne_of_mem_erase hw'
            have hwc : (w, rep0 x₁) ∈ Γc :=
              (Finset.mem_union.mp
                (hunion.symm ▸ Finset.mem_product.mpr ⟨hwW, (hrep0_mem x₁).1⟩)).resolve_right
                fun he ↦ hne_e ⟨w, Finset.mem_filter.mpr ⟨hwW, he⟩⟩
            have hper_w : IsPeriodicOnCoset q₀ (S₁.φ w) (rep0 x₁) := by
              by_contra hnper_w
              have h01_w := (isUnitCosetCombinatorial_iff.mp
                (hΓc (w, rep0 x₁) hwc).toUnitCosetCombinatorial).resolve_left fun hc ↦
                  hnper_w (isPeriodicOnCoset_of_const hq₀_pos hc)
              have h01_0 := (isUnitCosetCombinatorial_iff.mp
                (hΓc (w₀, rep0 x₁) hw₀c).toUnitCosetCombinatorial).resolve_left fun hc ↦
                  hnper₀ (isPeriodicOnCoset_of_const hq₀_pos hc)
              exact hne (hcomb₀ (rep0 x₁) (hrep0_mem x₁).1 w hwW w₀ hw₀ h01_w hnper_w h01_0 hnper₀)
            have hP : (w, rep0 y) ∈ Pset' := by
              rw [hrep0_const x₁ hx₁_dom y hy]; exact Finset.mem_filter.mpr ⟨hwc, hper_w⟩
            rw [show S'.φ w y = S₁.φ w y - cShift w y from hφ'_apply w hwW y,
              hcShift_eq_of_mem w y hP, sub_self]
          rw [hrest, add_zero]
        rw [hsum_eq, hφw₀, hind_w₀] at hdecomp; linarith
    · intro x₁ hx₁
      obtain ⟨hx₁_dom, hne_e⟩ := Finset.mem_filter.mp hx₁
      set x₀ := rep0 x₁
      obtain ⟨hpart1, hpart2, hpart3⟩ := hmc₀ x₀ (hrep0_mem x₁).1
      have hcard3_and : (Wₑ_at x₀).card = 3 ∧ ∀ y ∈ planarCoset q₀ x₀,
          ∑ w ∈ Wₑ_at x₀, S₁.φ w y = 2 - indicatorLp (ℤ × ℤ) ℝ A' y :=
        hpart2.resolve_left fun h0 ↦ hne_e.ne_empty (Finset.card_eq_zero.mp h0)
      have hvanish : ∀ w ∈ S'.W, w ∉ Wₑ_at x₀ → ∀ y ∈ planarCoset q x₁, S'.φ w y = 0 := by
        intro w hw hnot y hy
        have hwc : (w, x₀) ∈ Γc :=
          (Finset.mem_union.mp
            (hunion.symm ▸ Finset.mem_product.mpr ⟨hw, (hrep0_mem x₁).1⟩)).resolve_right
            fun he ↦ hnot (Finset.mem_filter.mpr ⟨hw, he⟩)
        have hper_w : IsPeriodicOnCoset q₀ (S₁.φ w) x₀ := by
          by_contra hnper_w
          exact hne_e.ne_empty (hpart1 w hw hwc hnper_w)
        have hP : (w, rep0 y) ∈ Pset' := by
          rw [hrep0_const x₁ hx₁_dom y hy]; exact Finset.mem_filter.mpr ⟨hwc, hper_w⟩
        rw [show S'.φ w y = S₁.φ w y - cShift w y from hφ'_apply w hw y,
          hcShift_eq_of_mem w y hP, sub_self]
      have hsame_e : ∀ w ∈ Wₑ_at x₀, ∀ y ∈ planarCoset q x₁, S'.φ w y = S₁.φ w y := by
        intro w hw y hy
        have hwW : w ∈ S₁.W := (Finset.mem_filter.mp hw).1
        have hwe : (w, x₀) ∈ Γe := (Finset.mem_filter.mp hw).2
        have hnotP : (w, rep0 y) ∉ Pset' := by
          rw [hrep0_const x₁ hx₁_dom y hy]
          intro hp; exact Finset.disjoint_left.mp hdisj₀ (Finset.mem_filter.mp hp).1 hwe
        simp [S', hφ'_apply w hwW, cShift, hnotP]
      refine ⟨fun y hy ↦ ?_, Wₑ_at x₀, Finset.filter_subset _ _, hcard3_and.1, hvanish,
        fun w hw ↦ ?_⟩
      · have hdecomp := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u y) S'.indicator_decomp
        simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply] at hdecomp
        have hsum_eq : ∑ w ∈ S'.W, S'.φ w y = ∑ w ∈ Wₑ_at x₀, S₁.φ w y := by
          rw [← Finset.union_sdiff_of_subset (Finset.filter_subset (fun w ↦ (w, x₀) ∈ Γe) S'.W),
            Finset.sum_union disjoint_sdiff_self_right,
            Finset.sum_eq_zero (fun w hw' ↦ hvanish w (Finset.mem_sdiff.mp hw').1
              (Finset.mem_sdiff.mp hw').2 y hy), add_zero]
          exact Finset.sum_congr rfl fun w hw ↦ hsame_e w hw y hy
        have hy0 : y ∈ planarCoset q₀ x₀ := by
          simpa only [x₀, ← hrep0_const x₁ hx₁_dom y hy] using (hrep0_mem y).2
        rw [hsum_eq, hcard3_and.2 y hy0] at hdecomp; linarith
      · obtain ⟨α₀, β₀, hli₀, hfr₀⟩ := hpart3 w hw
        have hwW : w ∈ S₁.W := (Finset.mem_filter.mp hw).1
        have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S₁.W_indep).1 w hwW
        obtain ⟨k, rfl⟩ := hq₀_dvd_q
        have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hq
        obtain ⟨n₀, m₀, hx₁_eq⟩ := (mem_planarCoset_iff_basis hw_prim).mp (hrep0_mem x₁).2
        refine ⟨(k : ℝ) * α₀, α₀ * (m₀ : ℝ) + β₀,
          linearIndependent_scale_shift hk_pos m₀ hli₀, ?_, ?_⟩
        · intro n m
          have hpt_in : x₁ + n • (((q₀ * k : ℕ) : ℤ) • w) + m • (((q₀ * k : ℕ) : ℤ) • dualVec w) ∈
              planarCoset (q₀ * k) x₁ := mem_planarCoset_iff.mpr
            ⟨n • w + m • dualVec w, by ext <;> simp <;> ring⟩
          rw [hsame_e w hw _ hpt_in]
          have hpt : x₁ + n • (((q₀ * k : ℕ) : ℤ) • w) + m • (((q₀ * k : ℕ) : ℤ) • dualVec w) =
              x₀ + (n₀ + (k : ℤ) * n) • ((q₀ : ℤ) • w) +
                (m₀ + (k : ℤ) * m) • ((q₀ : ℤ) • dualVec w) := by
            rw [hx₁_eq]; push_cast; ext <;> simp <;> ring
          rw [hpt, hfr₀ (n₀ + (k : ℤ) * n) (m₀ + (k : ℤ) * m)]
          congr 1; push_cast; ring
        · intro y hy
          exact linear_fract_of_basis hq hw_prim (fun n m ↦ by
            have hpt_in : x₁ + n • (((q₀ * k : ℕ) : ℤ) • w) + m • (((q₀ * k : ℕ) : ℤ) • dualVec w) ∈
                planarCoset (q₀ * k) x₁ := mem_planarCoset_iff.mpr
              ⟨n • w + m • dualVec w, by ext <;> simp <;> ring⟩
            rw [hsame_e w hw _ hpt_in]
            have hpt : x₁ + n • (((q₀ * k : ℕ) : ℤ) • w) + m • (((q₀ * k : ℕ) : ℤ) • dualVec w) =
                x₀ + (n₀ + (k : ℤ) * n) • ((q₀ : ℤ) • w) +
                  (m₀ + (k : ℤ) * m) • ((q₀ : ℤ) • dualVec w) := by
              rw [hx₁_eq]; push_cast; ext <;> simp <;> ring
            rw [hpt, hfr₀ (n₀ + (k : ℤ) * n) (m₀ + (k : ℤ) * m)]
            congr 1; push_cast; ring) hy
    · intro x₁ hx₁
      obtain ⟨hx₁_dom, hne_e, hall⟩ := Finset.mem_filter.mp hx₁
      have hvanish : ∀ w ∈ S'.W, ∀ y ∈ planarCoset q x₁, S'.φ w y = 0 := by
        intro w hw y hy
        have hwc : (w, rep0 x₁) ∈ Γc :=
          (Finset.mem_union.mp
            (hunion.symm ▸ Finset.mem_product.mpr ⟨hw, (hrep0_mem x₁).1⟩)).resolve_right
            fun he ↦ hne_e ⟨w, Finset.mem_filter.mpr ⟨hw, he⟩⟩
        have hP : (w, rep0 y) ∈ Pset' := by
          rw [hrep0_const x₁ hx₁_dom y hy]; exact Finset.mem_filter.mpr ⟨hwc, hall w hw hwc⟩
        rw [show S'.φ w y = S₁.φ w y - cShift w y from hφ'_apply w hw y,
          hcShift_eq_of_mem w y hP, sub_self]
      have hg_const : ∀ y ∈ planarCoset q x₁, S'.gTilde y = S'.gTilde x₁ := fun y hy ↦ by
        obtain ⟨k, rfl⟩ := mem_planarCoset_iff.mp hy
        obtain ⟨m, rfl⟩ := hdvd_qc
        simpa [Nat.cast_mul, mul_smul] using hgTilde'_per_qc x₁ ((m : ℤ) • k)
      have hx₁_val : S'.gTilde x₁ = 0 ∨ S'.gTilde x₁ = 1 := by
        have hdecomp := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u x₁) S'.indicator_decomp
        simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply] at hdecomp
        rw [Finset.sum_eq_zero fun w hw ↦ hvanish w hw x₁ (mem_planarCoset_self q x₁),
          sub_zero] at hdecomp
        by_cases hmem : x₁ ∈ A' <;> simp [indicatorLp_apply, hmem] at hdecomp <;>
          [right; left] <;> exact hdecomp.symm
      refine ⟨hvanish, hx₁_val.elim (fun h0 ↦ Or.inl fun y hy ↦ (hg_const y hy).trans h0)
        (fun h1 ↦ Or.inr fun y hy ↦ (hg_const y hy).trans h1)⟩
  refine ⟨A', S', fun x ↦ ?_, eventuallyDivisible_iff.mpr ⟨q_clean, hqc_pos, hNF_at⟩⟩
  obtain ⟨NF⟩ := hNF_at q_clean hqc_pos dvd_rfl
  have hx1 := hrep1_mem x
  have hmem : rep1 x ∈ NF.combCosets ∪ NF.equidCosets ∪ NF.zeroCosets := NF.union_eq.symm ▸ hx1.1
  rcases Finset.mem_union.mp hmem with hce | h0
  · rcases Finset.mem_union.mp hce with hc | he
    · obtain ⟨_, _, _, _, hg1⟩ := NF.comb_spec (rep1 x) hc
      exact Or.inr (Or.inl (hg1 x hx1.2))
    · exact Or.inr (Or.inr ((NF.equid_spec (rep1 x) he).1 x hx1.2))
  · rcases (NF.zero_spec (rep1 x) h0).2 with h0' | h1'
    · exact Or.inl (h0' x hx1.2)
    · exact Or.inr (Or.inl (h1' x hx1.2))

end Papers.arxiv_2505_06757
