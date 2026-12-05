module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, Kaito Sato, "Spectrally additive
   maps on the positive cones of the Wiener algebra", arXiv:2512.01173,
   https://arxiv.org/abs/2512.01173, DOI: https://doi.org/10.1007/s00013-026-02224-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01173.BoundarySet

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational

/-!
# Range-Equality Rigidity on the Unit Circle

This module establishes the two analytic rigidity theorems for ranges of continuous functions on
`Circle` used in the classification of spectrally additive maps on the positive cone of the Wiener
algebra, proved under standard Lean axioms:

1. **Binomial character range rigidity**: if $m \ne 1$, $a \ne b$, and $z \mapsto z + z^m$ has the
   same range on `Circle` as $z \mapsto z^a + z^b$, then $b = a m$ or $a = b m$.
2. **Asymptotic range-perturbation uniqueness**: both pointwise at a single evaluation point and
   globally, if continuous functions $f, g : C(\mathbb{T}, \mathbb{C})$ satisfy
   $\mathrm{range}(f + r z^n) = \mathrm{range}(g + r z^n)$ for all $r > 0$ and $n \in \{1, -1\}$,
   then $f = g$.

## Main declarations

- `Papers.arxiv_2512_01173.eq_mul_or_eq_mul_of_zpow_sum_range_eq`: binomial character range
  equality forces $b = a m$ or $a = b m$.
- `Papers.arxiv_2512_01173.re_sub_mul_conj_eq_zero_of_pt_perturbation`: pointwise asymptotic
  perturbation identity $\mathrm{Re}((w_0 - g(z_0)) \overline{u(z_0)}) = 0$ from
  $w_0 + (k + 1) u(z_0) \in \mathrm{range}(g + (k + 1) u)$ for all $k \in \mathbb{N}$.
- `Papers.arxiv_2512_01173.eq_of_range_add_smul_zpow_eq`: range equality under all positive
  perturbations by $z$ and $z^{-1}$ forces $f = g$ in $C(\mathbb{T}, \mathbb{C})$.

## Source correspondence

- `arXiv:2512.01173` (`1201.tex`), lines 156–201 (`\label{psi}`,
  trigonometric and irrationality step): `eq_mul_or_eq_mul_of_zpow_sum_range_eq`.
- `arXiv:2512.01173` (`1201.tex`), lines 210–231:
  `re_sub_mul_conj_eq_zero_of_pt_perturbation`, `eq_of_range_add_smul_zpow_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_01173

open Circle Filter Set
open scoped ComplexConjugate Topology

/-! ### Trigonometric and irrationality rigidity engine -/

private lemma circle_exp_zpow_add (n₁ n₂ : ℤ) (θ : ℝ) :
    (Circle.exp θ : ℂ) ^ n₁ + (Circle.exp θ : ℂ) ^ n₂ =
      2 * (Real.cos (((n₁ : ℝ) - (n₂ : ℝ)) / 2 * θ) : ℂ) *
        Complex.exp (Complex.I * (((n₁ : ℝ) + (n₂ : ℝ)) / 2 * θ)) := by
  rw [← coe_zpow, ← coe_zpow, ← exp_intCast_mul, ← exp_intCast_mul, coe_exp, coe_exp,
    Complex.ofReal_cos, Complex.cos]
  have hexp₁ :
      Complex.exp (((((n₁ : ℝ) - (n₂ : ℝ)) / 2 * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (((n₁ : ℝ) + (n₂ : ℝ)) / 2 * θ)) =
          Complex.exp (((n₁ : ℝ) * θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp₂ :
      Complex.exp (-((((n₁ : ℝ) - (n₂ : ℝ)) / 2 * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (((n₁ : ℝ) + (n₂ : ℝ)) / 2 * θ)) =
          Complex.exp (((n₂ : ℝ) * θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.exp (((n₁ : ℝ) * θ : ℝ) * Complex.I) +
        Complex.exp (((n₂ : ℝ) * θ : ℝ) * Complex.I)
      = (Complex.exp (((((n₁ : ℝ) - (n₂ : ℝ)) / 2 * θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-((((n₁ : ℝ) - (n₂ : ℝ)) / 2 * θ : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (Complex.I * (((n₁ : ℝ) + (n₂ : ℝ)) / 2 * θ)) := by
        rw [add_mul, hexp₁, hexp₂]
    _ = _ := by ring

/-- If `m ≠ 1`, `a ≠ b`, and `z ↦ z + z ^ m` has the same range on `Circle` as
`z ↦ z ^ a + z ^ b`, then either `b = a * m` or `a = b * m`. -/
theorem eq_mul_or_eq_mul_of_zpow_sum_range_eq {m a b : ℤ} (hm : m ≠ 1) (hab : a ≠ b)
    (hrange : Set.range (fun z : Circle ↦ (z : ℂ) + (z : ℂ) ^ m) =
      Set.range (fun z : Circle ↦ (z : ℂ) ^ a + (z : ℂ) ^ b)) :
    b = a * m ∨ a = b * m := by
  have hbset : boundarySumSet 1 m = boundarySumSet a b := by
    have hset1 : {w : ℂ | ∃ z : Circle, w = (z : ℂ) ^ (1 : ℤ) + (z : ℂ) ^ m} =
        Set.range (fun z : Circle ↦ (z : ℂ) + (z : ℂ) ^ m) := by
      ext w
      simp [eq_comm]
    have hset2 : {w : ℂ | ∃ z : Circle, w = (z : ℂ) ^ a + (z : ℂ) ^ b} =
        Set.range (fun z : Circle ↦ (z : ℂ) ^ a + (z : ℂ) ^ b) := by
      ext w
      simp [eq_comm]
    rw [boundarySumSet_def, boundarySumSet_def, hset1, hset2, hrange]
  have hcard : (m - 1).natAbs = (b - a).natAbs / Int.gcd a b := by
    have h1 := ncard_boundarySumSet hm.symm
    have h2 := ncard_boundarySumSet hab
    rw [hbset, h2] at h1
    have hgcd1 : Int.gcd 1 m = 1 := Int.gcd_one_left m
    rw [hgcd1, Nat.div_one, ← Int.natAbs_neg (1 - m), neg_sub, ← Int.natAbs_neg (a - b),
      neg_sub] at h1
    exact h1.symm
  have hdvd_ba : Int.gcd a b ∣ (b - a).natAbs :=
    Int.natCast_dvd.mp (dvd_sub (Int.gcd_dvd_right a b) (Int.gcd_dvd_left a b))
  have hdvd_nat : (m - 1).natAbs ∣ (b - a).natAbs :=
    ⟨Int.gcd a b, by rw [hcard, Nat.div_mul_cancel hdvd_ba]⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ, b - a = (m - 1) * g := Int.natAbs_dvd_natAbs.mp hdvd_nat
  let r : ℝ := √2
  have hr : Irrational r := irrational_sqrt_two
  have hmem :
      (Circle.exp (r * Real.pi) : ℂ) + (Circle.exp (r * Real.pi) : ℂ) ^ m ∈
        Set.range (fun z : Circle ↦ (z : ℂ) ^ a + (z : ℂ) ^ b) :=
    hrange ▸ mem_range_self (Circle.exp (r * Real.pi))
  obtain ⟨z₀, hz₀⟩ := hmem
  dsimp only at hz₀
  let θ₀ : ℝ := Complex.arg z₀
  have hexp_θ₀ : Circle.exp θ₀ = z₀ := exp_arg z₀
  let α : ℝ := ((m : ℝ) - 1) / 2 * (r * Real.pi)
  let β : ℝ := ((b : ℝ) - (a : ℝ)) / 2 * θ₀
  let φ₁ : ℝ := ((m : ℝ) + 1) / 2 * (r * Real.pi)
  let φ₂ : ℝ := ((b : ℝ) + (a : ℝ)) / 2 * θ₀
  have htrig :
      (Real.cos α : ℂ) * Complex.exp (Complex.I * φ₁) =
        (Real.cos β : ℂ) * Complex.exp (Complex.I * φ₂) := by
    have hL : (Circle.exp (r * Real.pi) : ℂ) + (Circle.exp (r * Real.pi) : ℂ) ^ m =
        2 * (Real.cos α : ℂ) * Complex.exp (Complex.I * φ₁) := by
      have h := circle_exp_zpow_add m 1 (r * Real.pi)
      rw [zpow_one, add_comm] at h
      simpa [α, φ₁] using h
    have hR : (z₀ : ℂ) ^ a + (z₀ : ℂ) ^ b =
        2 * (Real.cos β : ℂ) * Complex.exp (Complex.I * φ₂) := by
      rw [← hexp_θ₀, add_comm]
      simpa [β, φ₂] using circle_exp_zpow_add b a θ₀
    rw [hL, hR] at hz₀
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hz₀.symm)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
  have hcosα_ne : Real.cos α ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h0
    have hmul : ((m : ℝ) - 1) * r = 2 * (k : ℝ) + 1 := by
      have hpi : (((m : ℝ) - 1) * r - (2 * (k : ℝ) + 1)) * (Real.pi / 2) = 0 := by
        dsimp only [α] at hk
        linarith
      rcases mul_eq_zero.mp hpi with hlin | hpi0
      · linarith
      · exact False.elim ((div_ne_zero Real.pi_ne_zero two_ne_zero) hpi0)
    have hrat : r = (((2 * k + 1 : ℚ) / (m - 1 : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hm1_ne]
      linarith
    exact hr.ne_rat _ hrat
  have habs_cos : |Real.cos α| = |Real.cos β| := by
    have hnorm := congrArg Norm.norm htrig
    have hn1 : ‖Complex.exp (Complex.I * (φ₁ : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I φ₁
    have hn2 : ‖Complex.exp (Complex.I * (φ₂ : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I φ₂
    rw [norm_mul, norm_mul, hn1, hn2, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hcos_cases : Real.cos α = Real.cos β ∨ Real.cos α = -Real.cos β :=
    abs_eq_abs.mp habs_cos
  have hcosα_c_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosα_ne
  have hphase : ∃ n : ℤ, φ₂ - φ₁ = (n : ℝ) * Real.pi := by
    rcases hcos_cases with hpos | hneg
    · rw [← hpos] at htrig
      have hexp_eq : Circle.exp φ₂ = Circle.exp φ₁ := by
        apply coe_injective
        rw [coe_exp, coe_exp, mul_comm (φ₂ : ℂ), mul_comm (φ₁ : ℂ)]
        exact (mul_left_cancel₀ hcosα_c_ne htrig).symm
      obtain ⟨n, hn⟩ := exp_eq_exp.mp hexp_eq
      refine ⟨2 * n, ?_⟩
      push_cast
      linarith
    · have hβ_eq : Real.cos β = -Real.cos α := by linarith
      rw [hβ_eq, Complex.ofReal_neg, neg_mul] at htrig
      have hexp_eq : Circle.exp (φ₂ + Real.pi) = Circle.exp φ₁ := by
        apply coe_injective
        rw [coe_exp, coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
          mul_neg_one, mul_comm (φ₂ : ℂ), mul_comm (φ₁ : ℂ)]
        exact mul_left_cancel₀ hcosα_c_ne (by linear_combination -htrig)
      obtain ⟨n, hn⟩ := exp_eq_exp.mp hexp_eq
      refine ⟨2 * n - 1, ?_⟩
      push_cast
      linarith
  have hg_real : (b : ℝ) - (a : ℝ) = ((m : ℝ) - 1) * (g : ℝ) := by
    have hcast : ((b - a : ℤ) : ℝ) = (((m - 1) * g : ℤ) : ℝ) := congrArg Int.cast hg
    simpa using hcast
  have hβ_rewrite : β = ((m : ℝ) - 1) / 2 * ((g : ℝ) * θ₀) := by
    dsimp only [β]
    rw [hg_real]
    ring
  have hgθ₀ : ∃ q : ℚ,
      (g : ℝ) * θ₀ = (r + (q : ℝ)) * Real.pi ∨ (g : ℝ) * θ₀ = (-r + (q : ℝ)) * Real.pi := by
    rcases hcos_cases with hpos | hneg
    · obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hpos
      · refine ⟨(4 * k : ℚ) / (m - 1 : ℚ), Or.inl ?_⟩
        rw [hβ_rewrite] at hk
        have hlin : ((m : ℝ) - 1) * ((g : ℝ) * θ₀ - r * Real.pi) = 4 * (k : ℝ) * Real.pi := by
          dsimp only [α] at hk
          linarith
        have hdiv : (g : ℝ) * θ₀ - r * Real.pi = (4 * (k : ℝ)) / ((m : ℝ) - 1) * Real.pi := by
          rw [div_mul_eq_mul_div, eq_div_iff hm1_ne]
          linarith
        push_cast
        linarith
      · refine ⟨(4 * k : ℚ) / (m - 1 : ℚ), Or.inr ?_⟩
        rw [hβ_rewrite] at hk
        have hlin : ((m : ℝ) - 1) * ((g : ℝ) * θ₀ + r * Real.pi) = 4 * (k : ℝ) * Real.pi := by
          dsimp only [α] at hk
          linarith
        have hdiv : (g : ℝ) * θ₀ + r * Real.pi = (4 * (k : ℝ)) / ((m : ℝ) - 1) * Real.pi := by
          rw [div_mul_eq_mul_div, eq_div_iff hm1_ne]
          linarith
        push_cast
        linarith
    · have hpi_sub : Real.cos (Real.pi - α) = Real.cos β := by
        rw [Real.cos_pi_sub]
        linarith
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hpi_sub
      · refine ⟨(4 * k + 2 : ℚ) / (m - 1 : ℚ), Or.inr ?_⟩
        rw [hβ_rewrite] at hk
        have hlin :
            ((m : ℝ) - 1) * ((g : ℝ) * θ₀ + r * Real.pi) = (4 * (k : ℝ) + 2) * Real.pi := by
          dsimp only [α] at hk
          linarith
        have hdiv :
            (g : ℝ) * θ₀ + r * Real.pi = (4 * (k : ℝ) + 2) / ((m : ℝ) - 1) * Real.pi := by
          rw [div_mul_eq_mul_div, eq_div_iff hm1_ne]
          linarith
        push_cast
        linarith
      · refine ⟨(4 * k - 2 : ℚ) / (m - 1 : ℚ), Or.inl ?_⟩
        rw [hβ_rewrite] at hk
        have hlin :
            ((m : ℝ) - 1) * ((g : ℝ) * θ₀ - r * Real.pi) = (4 * (k : ℝ) - 2) * Real.pi := by
          dsimp only [α] at hk
          linarith
        have hdiv :
            (g : ℝ) * θ₀ - r * Real.pi = (4 * (k : ℝ) - 2) / ((m : ℝ) - 1) * Real.pi := by
          rw [div_mul_eq_mul_div, eq_div_iff hm1_ne]
          linarith
        push_cast
        linarith
  obtain ⟨n, hn⟩ := hphase
  have hscaled :
      ((b : ℝ) + (a : ℝ)) * ((g : ℝ) * θ₀) - ((m : ℝ) + 1) * (g : ℝ) * (r * Real.pi) =
        2 * (n : ℝ) * (g : ℝ) * Real.pi := by
    dsimp only [φ₁, φ₂] at hn
    linear_combination 2 * (g : ℝ) * hn
  obtain ⟨q, hq_pos | hq_neg⟩ := hgθ₀
  · rw [hq_pos] at hscaled
    have hpi_cancel :
        (((b : ℝ) + (a : ℝ)) * (r + (q : ℝ)) - ((m : ℝ) + 1) * (g : ℝ) * r -
          2 * (n : ℝ) * (g : ℝ)) * Real.pi = 0 := by
      linarith
    have hrel :
        (((b + a - (m + 1) * g : ℤ) : ℝ)) * r =
          (((2 * n * g : ℤ) : ℚ) - ((b + a : ℤ) : ℚ) * q : ℚ) := by
      have h0 := (mul_eq_zero.mp hpi_cancel).resolve_right Real.pi_ne_zero
      push_cast
      linarith
    have hcoeff : b + a - (m + 1) * g = 0 := by
      by_contra hne
      have hne_r : (((b + a - (m + 1) * g : ℤ) : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hne
      let q' : ℚ := (((2 * n * g : ℤ) : ℚ) - ((b + a : ℤ) : ℚ) * q) / (b + a - (m + 1) * g : ℤ)
      refine hr.ne_rat q' ?_
      dsimp only [q']
      rw [Rat.cast_div, Rat.cast_intCast, eq_div_iff hne_r]
      linarith
    left
    have ha_eq : a = g := by linarith
    have hb_eq : b = m * g := by linarith
    rw [hb_eq, ha_eq, mul_comm]
  · rw [hq_neg] at hscaled
    have hpi_cancel :
        (((b : ℝ) + (a : ℝ)) * (-r + (q : ℝ)) - ((m : ℝ) + 1) * (g : ℝ) * r -
          2 * (n : ℝ) * (g : ℝ)) * Real.pi = 0 := by
      linarith
    have hrel :
        (((-(b + a) - (m + 1) * g : ℤ) : ℝ)) * r =
          (((2 * n * g : ℤ) : ℚ) - ((b + a : ℤ) : ℚ) * q : ℚ) := by
      have h0 := (mul_eq_zero.mp hpi_cancel).resolve_right Real.pi_ne_zero
      push_cast
      linarith
    have hcoeff : -(b + a) - (m + 1) * g = 0 := by
      by_contra hne
      have hne_r : (((-(b + a) - (m + 1) * g : ℤ) : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hne
      let q' : ℚ :=
        (((2 * n * g : ℤ) : ℚ) - ((b + a : ℤ) : ℚ) * q) / (-(b + a) - (m + 1) * g : ℤ)
      refine hr.ne_rat q' ?_
      dsimp only [q']
      rw [Rat.cast_div, Rat.cast_intCast, eq_div_iff hne_r]
      linarith
    right
    have hb_eq : b = -g := by linarith
    have ha_eq : a = -(m * g) := by linarith
    rw [ha_eq, hb_eq]
    ring

/-! ### Asymptotic range-perturbation uniqueness engine -/

/-- If `w₀ : ℂ`, `g : C(Circle, ℂ)`, a homeomorphism `u : Circle ≃ₜ Circle`, and `z₀ : Circle`
satisfy `w₀ + (k + 1) * u z₀ ∈ range (fun w ↦ g w + (k + 1) * u w)` for every `k : ℕ`, then
`((w₀ - g z₀) * star (u z₀ : ℂ)).re = 0`. -/
theorem re_sub_mul_conj_eq_zero_of_pt_perturbation {w₀ : ℂ} {g : C(Circle, ℂ)}
    (u : Circle ≃ₜ Circle) (z₀ : Circle)
    (h : ∀ k : ℕ, ∃ w : Circle,
      w₀ + ((k + 1 : ℕ) : ℂ) * (u z₀ : ℂ) = g w + ((k + 1 : ℕ) : ℂ) * (u w : ℂ)) :
    ((w₀ - g z₀) * star (u z₀ : ℂ)).re = 0 := by
  choose w hw using h
  let c : ℕ → ℂ := fun k ↦ w₀ - g (w k)
  have hc_eq : ∀ k : ℕ,
      c k + ((k + 1 : ℕ) : ℂ) * (u z₀ : ℂ) = ((k + 1 : ℕ) : ℂ) * (u (w k) : ℂ) := by
    intro k
    dsimp only [c]
    linear_combination hw k
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  have hnorm_sub : ∀ k : ℕ,
      ‖(u (w k) : ℂ) - (u z₀ : ℂ)‖ ≤ (‖w₀‖ + max M 0) / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul_sub : ((k + 1 : ℕ) : ℂ) * ((u (w k) : ℂ) - (u z₀ : ℂ)) = c k := by
      linear_combination -(hc_eq k)
    have hnorm_mul : ((k : ℝ) + 1) * ‖(u (w k) : ℂ) - (u z₀ : ℂ)‖ = ‖c k‖ := by
      have hn := congrArg Norm.norm hmul_sub
      rw [norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one] at hn
      exact hn
    rw [le_div_iff₀' hk_pos, hnorm_mul]
    calc
      ‖w₀ - g (w k)‖ ≤ ‖w₀‖ + ‖g (w k)‖ := norm_sub_le w₀ (g (w k))
      _ ≤ ‖w₀‖ + M := add_le_add_right (hM (w k) (mem_univ _)) _
      _ ≤ ‖w₀‖ + max M 0 := by gcongr; exact le_max_left M 0
  have htend_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have htend_bound : Tendsto (fun k : ℕ ↦ (‖w₀‖ + max M 0) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using htend_inv.const_mul (‖w₀‖ + max M 0)
  have htend_norm : Tendsto (fun k : ℕ ↦ ‖(u (w k) : ℂ) - (u z₀ : ℂ)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_sub htend_bound
  have htend_coe : Tendsto (fun k : ℕ ↦ (u (w k) : ℂ)) atTop (𝓝 (u z₀ : ℂ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  have htend_u : Tendsto (fun k : ℕ ↦ u (w k)) atTop (𝓝 (u z₀)) :=
    tendsto_subtype_rng.mpr htend_coe
  have htend_w : Tendsto w atTop (𝓝 z₀) := by
    simpa [Function.comp_def] using (u.symm.continuous.tendsto (u z₀)).comp htend_u
  have htend_c : Tendsto c atTop (𝓝 (w₀ - g z₀)) :=
    tendsto_const_nhds.sub ((g.continuous.tendsto z₀).comp htend_w)
  have hre_formula : ∀ k : ℕ,
      (c k * star (u z₀ : ℂ)).re = -Complex.normSq (c k) / (2 * ((k : ℝ) + 1)) := by
    intro k
    have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hnsq := congrArg Complex.normSq (hc_eq k)
    have hnsq_rhs :
        Complex.normSq (((k + 1 : ℕ) : ℂ) * (u (w k) : ℂ)) = ((k : ℝ) + 1) ^ 2 := by
      rw [map_mul, Complex.normSq_natCast, normSq_coe, mul_one, Nat.cast_add, Nat.cast_one, sq]
    have hnsq_lhs :
        Complex.normSq (c k + ((k + 1 : ℕ) : ℂ) * (u z₀ : ℂ)) =
          Complex.normSq (c k) + ((k : ℝ) + 1) ^ 2 +
            2 * ((k : ℝ) + 1) * (c k * star (u z₀ : ℂ)).re := by
      have hsq_u : (u z₀ : ℂ).re * (u z₀ : ℂ).re + (u z₀ : ℂ).im * (u z₀ : ℂ).im = 1 := by
        simpa [Complex.normSq_apply] using normSq_coe (u z₀)
      simp only [Nat.cast_add, Nat.cast_one, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re,
        Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination ((k : ℝ) + 1) ^ 2 * hsq_u
    rw [hnsq_lhs, hnsq_rhs] at hnsq
    rw [eq_div_iff hk_pos.ne']
    linarith
  have htend_lhs :
      Tendsto (fun k : ℕ ↦ (c k * star (u z₀ : ℂ)).re) atTop
        (𝓝 ((w₀ - g z₀) * star (u z₀ : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (htend_c.mul_const (star (u z₀ : ℂ)))
  have htend_rhs :
      Tendsto (fun k : ℕ ↦ -Complex.normSq (c k) / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hnsq_tend : Tendsto (fun k : ℕ ↦ -Complex.normSq (c k)) atTop
        (𝓝 (-Complex.normSq (w₀ - g z₀))) :=
      (Complex.continuous_normSq.continuousAt.tendsto.comp htend_c).neg
    have hinv2 : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      simpa [mul_inv_rev, mul_comm] using htend_inv.const_mul (2 : ℝ)⁻¹
    simpa [div_eq_mul_inv] using hnsq_tend.mul hinv2
  exact tendsto_nhds_unique htend_lhs (by simpa only [← hre_formula] using htend_rhs)

private lemma re_sub_mul_conj_eq_zero_of_range_eq {f g : C(Circle, ℂ)} (u : Circle ≃ₜ Circle)
    (h : ∀ k : ℕ,
      Set.range (fun z : Circle ↦ f z + ((k + 1 : ℕ) : ℂ) * (u z : ℂ)) =
        Set.range (fun z : Circle ↦ g z + ((k + 1 : ℕ) : ℂ) * (u z : ℂ)))
    (z : Circle) :
    ((f z - g z) * star (u z : ℂ)).re = 0 :=
  re_sub_mul_conj_eq_zero_of_pt_perturbation u z fun k ↦ by
    obtain ⟨w, hw⟩ := h k ▸ mem_range_self z
    exact ⟨w, hw.symm⟩

/-- If continuous maps `f, g : C(Circle, ℂ)` satisfy
`range (fun z ↦ f z + r * z ^ n) = range (fun z ↦ g z + r * z ^ n)` for every `r > 0` and
`n ∈ {1, -1}`, then `f = g`. -/
theorem eq_of_range_add_smul_zpow_eq {f g : C(Circle, ℂ)}
    (h : ∀ (r : ℝ), 0 < r → ∀ n : ℤ, (n = 1 ∨ n = -1) →
      Set.range (fun z : Circle ↦ f z + (r : ℂ) * (z : ℂ) ^ n) =
        Set.range (fun z : Circle ↦ g z + (r : ℂ) * (z : ℂ) ^ n)) :
    f = g := by
  have h1 : ∀ z : Circle, ((f z - g z) * star (z : ℂ)).re = 0 := by
    refine re_sub_mul_conj_eq_zero_of_range_eq (Homeomorph.refl Circle) (fun k ↦ ?_)
    have hk := h ((k : ℝ) + 1) (by positivity) 1 (Or.inl rfl)
    simpa [zpow_one] using hk
  have h2 : ∀ z : Circle, ((f z - g z) * (z : ℂ)).re = 0 := by
    intro z
    have hinv :=
      re_sub_mul_conj_eq_zero_of_range_eq (f := f) (g := g) (Homeomorph.inv Circle) (fun k ↦ ?_) z
    · have hstar : star (((Homeomorph.inv Circle z : Circle) : ℂ)) = (z : ℂ) := by
        change star ((z⁻¹ : Circle) : ℂ) = (z : ℂ)
        rw [coe_inv_eq_conj, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rwa [hstar] at hinv
    · have hk := h ((k : ℝ) + 1) (by positivity) (-1) (Or.inr rfl)
      simpa [zpow_neg_one] using hk
  have heq_of_ne : ∀ t : ℝ, Real.cos t ≠ 0 → Real.sin t ≠ 0 →
      f (Circle.exp t) = g (Circle.exp t) := by
    intro t hcos hsin
    let z : Circle := Circle.exp t
    let w : ℂ := f z - g z
    have hz_re : (z : ℂ).re = Real.cos t := by
      simp [z, coe_exp]
    have hz_im : (z : ℂ).im = Real.sin t := by
      simp [z, coe_exp]
    have eq1 : w.re * Real.cos t + w.im * Real.sin t = 0 := by
      have h1z := h1 z
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hz_re,
        hz_im] at h1z
      linarith
    have eq2 : w.re * Real.cos t - w.im * Real.sin t = 0 := by
      have h2z := h2 z
      simp only [Complex.mul_re, hz_re, hz_im] at h2z
      linarith
    have hw_re : w.re = 0 := by
      have hmul : w.re * Real.cos t = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hcos
    have hw_im : w.im = 0 := by
      have hmul : w.im * Real.sin t = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hsin
    have hw0 : w = 0 := Complex.ext hw_re hw_im
    exact sub_eq_zero.mp hw0
  have heq_exp : ∀ t₀ : ℝ, f (Circle.exp t₀) = g (Circle.exp t₀) := by
    intro t₀
    by_cases hcs : Real.cos t₀ ≠ 0 ∧ Real.sin t₀ ≠ 0
    · exact heq_of_ne t₀ hcs.1 hcs.2
    · have hcs_or : Real.cos t₀ = 0 ∨ Real.sin t₀ = 0 := by tauto
      let seq : ℕ → ℝ := fun m ↦ t₀ + 1 / ((m : ℝ) + 2)
      have hseq_eq : ∀ m : ℕ, f (Circle.exp (seq m)) = g (Circle.exp (seq m)) := by
        intro m
        let δ : ℝ := 1 / ((m : ℝ) + 2)
        have hδ_pos : 0 < δ := by positivity
        have hδ_le : δ ≤ 1 / 2 := by
          dsimp only [δ]
          gcongr
          linarith
        have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.two_le_pi]
        have hsinδ : Real.sin δ ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.two_le_pi])).ne'
        have hcosδ : Real.cos δ ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], hδ_lt_pi2⟩).ne'
        have hunit := Real.sin_sq_add_cos_sq t₀
        rcases hcs_or with hcos0 | hsin0
        · have hsin_ne : Real.sin t₀ ≠ 0 := by
            intro hs0
            nlinarith
          refine heq_of_ne (t₀ + δ) ?_ ?_
          · rw [Real.cos_add, hcos0, zero_mul, zero_sub, neg_ne_zero]
            exact mul_ne_zero hsin_ne hsinδ
          · rw [Real.sin_add, hcos0, zero_mul, add_zero]
            exact mul_ne_zero hsin_ne hcosδ
        · have hcos_ne : Real.cos t₀ ≠ 0 := by
            intro hc0
            nlinarith
          refine heq_of_ne (t₀ + δ) ?_ ?_
          · rw [Real.cos_add, hsin0, zero_mul, sub_zero]
            exact mul_ne_zero hcos_ne hcosδ
          · rw [Real.sin_add, hsin0, zero_mul, zero_add]
            exact mul_ne_zero hcos_ne hsinδ
      have htend_seq : Tendsto seq atTop (𝓝 t₀) := by
        have hinv : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        simpa [seq, one_div, add_zero] using hinv.const_add t₀
      have htend_f :
          Tendsto (fun m : ℕ ↦ f (Circle.exp (seq m))) atTop (𝓝 (f (Circle.exp t₀))) :=
        ((f.comp Circle.exp).continuous.tendsto t₀).comp htend_seq
      have htend_g :
          Tendsto (fun m : ℕ ↦ g (Circle.exp (seq m))) atTop (𝓝 (g (Circle.exp t₀))) :=
        ((g.comp Circle.exp).continuous.tendsto t₀).comp htend_seq
      exact tendsto_nhds_unique htend_f (by simpa only [← hseq_eq] using htend_g)
  ext z
  rw [← exp_arg z]
  exact heq_exp (Complex.arg z)

end Papers.arxiv_2512_01173
