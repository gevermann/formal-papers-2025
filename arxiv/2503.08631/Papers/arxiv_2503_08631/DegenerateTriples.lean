module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2503_08631.Basic
import Mathlib.Tactic.Positivity

/-!
# Straight-Line Degenerate Descartes–Steiner Curvature Triples

This module formalizes the second part of Section 3 of Wolfdieter Lang, *On Positive Integer
Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`), under standard Lean axioms. It
establishes the curvature relations and arithmetic–geometric mean bound for Descartes–Steiner
($DS$) triples satisfying $c_{4,-} = 0$ (where a straight line is externally tangent to all three
circles), the complete bidirectional square-pair classification $[M^2, N^2, (M + N)^2]$ of
primitive degenerate $DS$-triples, and the Euler totient formula for the multiplicity $m_3(n)$ of
primitive degenerate $DS$-triples with $c_3 = n^2$.

## Main declarations

* `IsDSTriple.sum_sq_eq_two_mul_dsRoot_sq_iff`,
  `IsDSTriple.eq_add_two_mul_sqrt_of_fourthCurvatureMinus_eq_zero`,
  `four_mul_sqrt_le_of_fourthCurvatureMinus_eq_zero`, `example_amgm_1_4_9`:
  the quadratic identity $c_1^2 + c_2^2 + c_3^2 = 2 q^2$, the third-curvature formula
  $c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$, and the arithmetic–geometric mean bound
  $4 \sqrt{c_1 c_2} \le c_3$ when $c_{4,-} = 0$, illustrated on $[1, 4, 9]$.
* `isPrimitiveDSTriple_sq_pair`,
  `isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff`,
  `existsUnique_sq_pair_of_fourthCurvatureMinus_eq_zero`,
  `isPrimitiveDSTriple_left_eq_and_fourthCurvatureMinus_eq_zero_iff`:
  complete parametrization $[M^2, N^2, (M + N)^2]$ of primitive $DS$-triples with $c_{4,-} = 0$,
  unique $(M, N)$ recovery, and uniqueness of $[1, 1, 4]$ among $[c, c, d]$ degenerate triples.
* `degenerateDSTriples`, `mem_degenerateDSTriples_iff`,
  `degenerateMultiplicity`, `degenerateMultiplicity_def`,
  `degenerateMultiplicity_two`, `degenerateMultiplicity_eq_totient_div_two`,
  `example_degenerate_five`:
  finite fiber of primitive degenerate $DS$-triples with $c_3 = n^2$, the multiplicity formula
  $m_3(2) = 1$ and $m_3(n) = \varphi(n) / 2$ for $n \ge 3$, and the benchmark $n = 5$ ($c_3 = 25$)
  with $\{[1, 16, 25], [4, 9, 25]\}$.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`, Section 3, lines 393–433):

* Straight-line curvature formulas and AM–GM inequality (lines 394–401):
  `IsDSTriple.sum_sq_eq_two_mul_dsRoot_sq_iff`,
  `IsDSTriple.eq_add_two_mul_sqrt_of_fourthCurvatureMinus_eq_zero`,
  `four_mul_sqrt_le_two_mul_add`,
  `four_mul_sqrt_le_of_fourthCurvatureMinus_eq_zero`,
  `example_amgm_1_4_9`,
  `isPrimitiveDSTriple_left_eq_and_fourthCurvatureMinus_eq_zero_iff`.
* Proposition 5 and Equation (31) (lines 402–414):
  `isPrimitiveDSTriple_sq_pair`,
  `isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff`,
  `existsUnique_sq_pair_of_fourthCurvatureMinus_eq_zero`.
* Proposition 6, Equation (32), and Example 3 (lines 415–433):
  `degenerateDSTriples`, `mem_degenerateDSTriples_iff`,
  `degenerateMultiplicity`, `degenerateMultiplicity_def`,
  `degenerateMultiplicity_eq_card_coprime_half`,
  `degenerateMultiplicity_one`, `degenerateMultiplicity_two`,
  `degenerateMultiplicity_eq_totient_div_two`,
  `example_degenerate_five`.
-/

public section

namespace Papers.arxiv_2503_08631

/-! ### Degenerate curvature equations and AM–GM lower bound ($c_{4,-} = 0$) -/

/-- For any $DS$-triple $(c_1, c_2, c_3)$, the outer curvature vanishes ($c_{4,-} = 0$) if and only
if $c_1^2 + c_2^2 + c_3^2 = 2 q^2$. -/
theorem IsDSTriple.sum_sq_eq_two_mul_dsRoot_sq_iff {c₁ c₂ c₃ : ℕ}
    (h : IsDSTriple c₁ c₂ c₃) :
    fourthCurvatureMinus c₁ c₂ c₃ = 0 ↔
      c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 2 * dsRoot c₁ c₂ c₃ ^ 2 := by
  rw [fourthCurvatureMinus_eq_zero_iff]
  have hexp : (c₁ + c₂ + c₃) ^ 2 = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + 2 * dsRoot c₁ c₂ c₃ ^ 2 := by
    rw [h.dsRoot_sq, dsQuadSum_def]
    ring
  constructor
  · intro hsum
    have hsq : (c₁ + c₂ + c₃) ^ 2 = 4 * dsRoot c₁ c₂ c₃ ^ 2 := by
      rw [hsum]
      ring
    omega
  · intro hsq
    apply Nat.pow_left_injective two_ne_zero
    dsimp only
    linarith

private theorem sub_add_sq_eq_four_mul_of_fourthCurvatureMinus_eq_zero {c₁ c₂ c₃ : ℕ}
    (h : IsDSTriple c₁ c₂ c₃) (h0 : fourthCurvatureMinus c₁ c₂ c₃ = 0) :
    c₁ + c₂ < c₃ ∧ (c₃ - (c₁ + c₂)) ^ 2 = 4 * c₁ * c₂ := by
  have hsum : c₁ + c₂ + c₃ = 2 * dsRoot c₁ c₂ c₃ :=
    (fourthCurvatureMinus_eq_zero_iff c₁ c₂ c₃).mp h0
  have hsq_int : ((c₃ : ℤ) - ((c₁ : ℤ) + c₂)) ^ 2 = 4 * (c₁ : ℤ) * c₂ := by
    have hsum_z : (c₁ : ℤ) + c₂ + c₃ = 2 * (dsRoot c₁ c₂ c₃ : ℤ) := by exact_mod_cast hsum
    have hroot_z : (dsRoot c₁ c₂ c₃ : ℤ) ^ 2 =
        (c₁ : ℤ) * c₂ + (c₁ : ℤ) * c₃ + (c₂ : ℤ) * c₃ := by
      have hsq := h.dsRoot_sq
      have hcast : ((dsQuadSum c₁ c₂ c₃ : ℕ) : ℤ) =
          (c₁ : ℤ) * c₂ + (c₁ : ℤ) * c₃ + (c₂ : ℤ) * c₃ := cast_dsQuadSum c₁ c₂ c₃
      rw [← hcast]
      exact_mod_cast hsq
    calc
      ((c₃ : ℤ) - ((c₁ : ℤ) + c₂)) ^ 2
        = ((c₁ : ℤ) + c₂ + c₃) ^ 2 - 4 * ((c₁ : ℤ) * c₂ + (c₁ : ℤ) * c₃ + (c₂ : ℤ) * c₃) +
            4 * (c₁ : ℤ) * c₂ := by ring
      _ = (2 * (dsRoot c₁ c₂ c₃ : ℤ)) ^ 2 - 4 * (dsRoot c₁ c₂ c₃ : ℤ) ^ 2 +
            4 * (c₁ : ℤ) * c₂ := by rw [hsum_z, hroot_z]
      _ = 4 * (c₁ : ℤ) * c₂ := by ring
  have hlt : c₁ + c₂ < c₃ := by
    by_contra hge
    have hs_nonpos : (c₃ : ℤ) - ((c₁ : ℤ) + c₂) ≤ 0 := by omega
    have hs_le : -((c₃ : ℤ) - ((c₁ : ℤ) + c₂)) ≤ c₁ := by
      have h23 : (c₂ : ℤ) ≤ c₃ := Nat.cast_le.mpr h.le₂₃
      linarith
    have hc₁_pos : (1 : ℤ) ≤ c₁ := Nat.one_le_cast.mpr h.pos₁
    have hc₁₂ : (c₁ : ℤ) ≤ c₂ := Nat.cast_le.mpr h.le₁₂
    nlinarith
  refine ⟨hlt, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  push_cast [hlt.le]
  exact hsq_int

/-- For any $DS$-triple satisfying $c_{4,-} = 0$, the third curvature is given over `ℝ` by
$c_3 = c_1 + c_2 + 2 \sqrt{c_1 c_2}$. -/
theorem IsDSTriple.eq_add_two_mul_sqrt_of_fourthCurvatureMinus_eq_zero {c₁ c₂ c₃ : ℕ}
    (h : IsDSTriple c₁ c₂ c₃) (h0 : fourthCurvatureMinus c₁ c₂ c₃ = 0) :
    (c₃ : ℝ) = c₁ + c₂ + 2 * Real.sqrt ((c₁ : ℝ) * c₂) := by
  obtain ⟨hlt, hsq⟩ := sub_add_sq_eq_four_mul_of_fourthCurvatureMinus_eq_zero h h0
  have hsq_real : ((c₃ : ℝ) - (c₁ + c₂)) ^ 2 = (2 * Real.sqrt ((c₁ : ℝ) * c₂)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hcast : (((c₃ - (c₁ + c₂)) ^ 2 : ℕ) : ℝ) = ((4 * c₁ * c₂ : ℕ) : ℝ) := by
      exact_mod_cast hsq
    push_cast [hlt.le] at hcast
    linarith
  have hnn_l : 0 ≤ (c₃ : ℝ) - (c₁ + c₂) := by
    have hc_le : ((c₁ + c₂ : ℕ) : ℝ) ≤ c₃ := Nat.cast_le.mpr hlt.le
    push_cast at hc_le
    linarith
  have hsub := (sq_eq_sq₀ hnn_l (by positivity)).mp hsq_real
  linarith

/-- Two-variable arithmetic–geometric mean inequality $4 \sqrt{c_1 c_2} \le 2 (c_1 + c_2)$ for
natural curvatures. -/
theorem four_mul_sqrt_le_two_mul_add (c₁ c₂ : ℕ) :
    4 * Real.sqrt ((c₁ : ℝ) * c₂) ≤ 2 * ((c₁ : ℝ) + c₂) := by
  have hdiff : 0 ≤ (Real.sqrt c₁ - Real.sqrt c₂) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt c₁ - Real.sqrt c₂) ^ 2 =
      (c₁ : ℝ) + c₂ - 2 * Real.sqrt ((c₁ : ℝ) * c₂) := by
    rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg c₁), Real.sq_sqrt (Nat.cast_nonneg c₂),
      Real.sqrt_mul (Nat.cast_nonneg c₁)]
    ring
  linarith

/-- Arithmetic–geometric mean lower bound $4 \sqrt{c_1 c_2} \le c_3$ for any $DS$-triple satisfying
$c_{4,-} = 0$. -/
theorem four_mul_sqrt_le_of_fourthCurvatureMinus_eq_zero {c₁ c₂ c₃ : ℕ}
    (h : IsDSTriple c₁ c₂ c₃) (h0 : fourthCurvatureMinus c₁ c₂ c₃ = 0) :
    4 * Real.sqrt ((c₁ : ℝ) * c₂) ≤ (c₃ : ℝ) := by
  have hc₃ := h.eq_add_two_mul_sqrt_of_fourthCurvatureMinus_eq_zero h0
  have hamgm := four_mul_sqrt_le_two_mul_add c₁ c₂
  linarith

/-- Concrete AM–GM benchmark on the degenerate $DS$-triple $[1, 4, 9]$: $c_{4,-} = 0$ and
$4 \sqrt{1 \cdot 4} = 8 \le 9$. -/
theorem example_amgm_1_4_9 :
    IsPrimitiveDSTriple 1 4 9 ∧ fourthCurvatureMinus 1 4 9 = 0 ∧
      4 * Real.sqrt ((1 : ℝ) * 4) = 8 ∧ (8 : ℝ) ≤ 9 := by
  refine ⟨by decide, ?_, ?_, by norm_num⟩
  · rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq (q := 7) (by decide)]
    decide
  · have h4 : (1 : ℝ) * 4 = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by positivity)]
    norm_num

/-! ### Complete square-pair classification of primitive $DS$-triples with $c_{4,-} = 0$ -/

/-- Forward construction for primitive $DS$-triples with $c_{4,-} = 0$ (Proposition 5, Equation
(31)): for coprime integers $1 \le M \le N$, $[M^2, N^2, (M + N)^2]$ is a primitive $DS$-triple
with $c_{4,-} = 0$, $q = M^2 + M N + N^2$, and $4 q = c_{4,+} = 2 (M^2 + N^2 + (M + N)^2)$. -/
theorem isPrimitiveDSTriple_sq_pair {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hcop : M.Coprime N) :
    IsPrimitiveDSTriple (M ^ 2) (N ^ 2) ((M + N) ^ 2) ∧
      fourthCurvatureMinus (M ^ 2) (N ^ 2) ((M + N) ^ 2) = 0 ∧
      dsRoot (M ^ 2) (N ^ 2) ((M + N) ^ 2) = M ^ 2 + M * N + N ^ 2 ∧
      4 * (dsRoot (M ^ 2) (N ^ 2) ((M + N) ^ 2) : ℤ) =
        fourthCurvaturePlus (M ^ 2) (N ^ 2) ((M + N) ^ 2) ∧
      fourthCurvaturePlus (M ^ 2) (N ^ 2) ((M + N) ^ 2) =
        2 * ((M : ℤ) ^ 2 + N ^ 2 + (M + N) ^ 2) := by
  have hq : dsQuadSum (M ^ 2) (N ^ 2) ((M + N) ^ 2) = (M ^ 2 + M * N + N ^ 2) ^ 2 := by
    rw [dsQuadSum_def]; ring
  have hpos : 0 < M ^ 2 := pow_pos hM 2
  have h12 : M ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hMN 2
  have h23 : N ^ 2 ≤ (M + N) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_left N M) 2
  have hgcd : ((M ^ 2).gcd (N ^ 2)).gcd ((M + N) ^ 2) = 1 := by
    have hc2 : (M ^ 2).gcd (N ^ 2) = 1 := hcop.pow 2 2
    rw [hc2, Nat.gcd_one_left]
  have hroot : dsRoot (M ^ 2) (N ^ 2) ((M + N) ^ 2) = M ^ 2 + M * N + N ^ 2 :=
    dsRoot_eq_of_dsQuadSum_eq_sq hq
  refine ⟨IsPrimitiveDSTriple.of_dsQuadSum_eq_sq hpos h12 h23 hq hgcd, ?_, hroot, ?_, ?_⟩
  · rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq]; push_cast; ring
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq, hroot]; push_cast; ring
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq]; push_cast; ring

private theorem eq_gcd_sq_of_coprime_mul_eq_sq {a b h : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = h ^ 2) :
    (a.gcd h) ^ 2 = a := by
  set M := a.gcd h
  have h1 : M * M = (a * M).gcd (h * M) := (Nat.gcd_mul_right a M h).symm
  have h2 : a * M = (a * a).gcd (a * h) := (Nat.gcd_mul_left a a h).symm
  have h3 : h * M = (a * h).gcd (a * b) := by
    calc
      h * M = (h * a).gcd (h * h) := (Nat.gcd_mul_left h a h).symm
      _ = (a * h).gcd (a * b) := by rw [mul_comm h a, ← sq, ← hmul]
  have h4 : M * M = a * ((a.gcd h).gcd (h.gcd b)) := by
    rw [h1, h2, h3, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
  have hu : (a.gcd h).gcd (h.gcd b) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  rw [sq, h4, hu, mul_one]

/-- Complete bidirectional classification of primitive $DS$-triples with $c_{4,-} = 0$
(Proposition 5): they are precisely $[M^2, N^2, (M + N)^2]$ with $1 \le M \le N$ and
$\gcd(M, N) = 1$. -/
theorem isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff (c₁ c₂ c₃ : ℕ) :
    (IsPrimitiveDSTriple c₁ c₂ c₃ ∧ fourthCurvatureMinus c₁ c₂ c₃ = 0) ↔
      ∃ M N : ℕ, 1 ≤ M ∧ M ≤ N ∧ M.Coprime N ∧
        c₁ = M ^ 2 ∧ c₂ = N ^ 2 ∧ c₃ = (M + N) ^ 2 := by
  constructor
  · rintro ⟨hprim, h0⟩
    obtain ⟨_, hsq⟩ :=
      sub_add_sq_eq_four_mul_of_fourthCurvatureMinus_eq_zero hprim.isDSTriple h0
    set s := c₃ - (c₁ + c₂)
    have hdvd2 : 2 ∣ s :=
      (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨c₁ * c₂, by rw [hsq]; ring⟩
    rcases hdvd2 with ⟨h, hh⟩
    have hc₁₂_sq : c₁ * c₂ = h ^ 2 := by
      have h4 : (2 * h) ^ 2 = 4 * h ^ 2 := by ring
      rw [hh, h4] at hsq
      linarith
    have hc₃_eq : c₃ = c₁ + c₂ + 2 * h := by omega
    have hcop₁₂ : c₁.Coprime c₂ := by
      set g := c₁.gcd c₂
      have hg_h : g ∣ h := by
        apply (Nat.pow_dvd_pow_iff two_ne_zero).mp
        rw [← hc₁₂_sq, sq]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hg_c₃ : g ∣ c₃ := by
        rw [hc₃_eq]
        exact dvd_add (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_mul_of_dvd_right hg_h 2)
      exact Nat.eq_one_of_dvd_one (hprim.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl g) hg_c₃)
    let M := c₁.gcd h
    let N := c₂.gcd h
    have hM2 : M ^ 2 = c₁ := eq_gcd_sq_of_coprime_mul_eq_sq hcop₁₂ hc₁₂_sq
    have hN2 : N ^ 2 = c₂ :=
      eq_gcd_sq_of_coprime_mul_eq_sq hcop₁₂.symm (by rw [mul_comm, hc₁₂_sq])
    have hMN_mul : M * N = h := by
      apply Nat.pow_left_injective two_ne_zero
      dsimp only
      rw [mul_pow, hM2, hN2, hc₁₂_sq]
    have hM_pos : 1 ≤ M := by
      by_contra h0M
      have hM0 : M = 0 := by omega
      rw [hM0, zero_pow two_ne_zero] at hM2
      exact absurd hM2.symm hprim.isDSTriple.pos₁.ne'
    have hMN_le : M ≤ N := by
      by_contra hgt
      have hlt_sq : N ^ 2 < M ^ 2 := Nat.pow_lt_pow_left (by omega : N < M) two_ne_zero
      have hle₁₂ := hprim.isDSTriple.le₁₂
      omega
    have hMN_cop : M.Coprime N := by
      have hpow_cop : (M ^ 2).Coprime (N ^ 2) := by rwa [hM2, hN2]
      exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) M (N ^ 2)).mp hpow_cop
        |> (Nat.coprime_pow_right_iff (by decide : 0 < 2) M N).mp
    refine ⟨M, N, hM_pos, hMN_le, hMN_cop, hM2.symm, hN2.symm, ?_⟩
    rw [hc₃_eq, ← hM2, ← hN2, ← hMN_mul]
    ring
  · rintro ⟨M, N, hM, hMN, hcop, rfl, rfl, rfl⟩
    exact ⟨(isPrimitiveDSTriple_sq_pair hM hMN hcop).1,
      (isPrimitiveDSTriple_sq_pair hM hMN hcop).2.1⟩

/-- Uniqueness of the generating coprime pair $(M, N)$ for any primitive $DS$-triple with
$c_{4,-} = 0$. -/
theorem existsUnique_sq_pair_of_fourthCurvatureMinus_eq_zero {c₁ c₂ c₃ : ℕ}
    (hprim : IsPrimitiveDSTriple c₁ c₂ c₃) (h0 : fourthCurvatureMinus c₁ c₂ c₃ = 0) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1.Coprime p.2 ∧
      c₁ = p.1 ^ 2 ∧ c₂ = p.2 ^ 2 ∧ c₃ = (p.1 + p.2) ^ 2 := by
  obtain ⟨M, N, hM, hMN, hcop, hc₁, hc₂, hc₃⟩ :=
    (isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff c₁ c₂ c₃).mp ⟨hprim, h0⟩
  refine ⟨(M, N), ⟨hM, hMN, hcop, hc₁, hc₂, hc₃⟩, ?_⟩
  rintro ⟨M', N'⟩ ⟨_, _, _, hc₁', hc₂', _⟩
  have hMeq : M' = M := Nat.pow_left_injective two_ne_zero (hc₁'.symm.trans hc₁)
  have hNeq : N' = N := Nat.pow_left_injective two_ne_zero (hc₂'.symm.trans hc₂)
  rw [hMeq, hNeq]

/-- Among primitive $DS$-triples with $c_1 = c_2$ and $c_{4,-} = 0$, the unique solution is
$[1, 1, 4]$, for which $q = 3$ and $c_{4,+} = 12$. -/
theorem isPrimitiveDSTriple_left_eq_and_fourthCurvatureMinus_eq_zero_iff (c d : ℕ) :
    ((IsPrimitiveDSTriple c c d ∧ fourthCurvatureMinus c c d = 0) ↔ c = 1 ∧ d = 4) ∧
      dsRoot 1 1 4 = 3 ∧ fourthCurvaturePlus 1 1 4 = 12 := by
  refine ⟨?_, dsRoot_eq_of_dsQuadSum_eq_sq (by decide), ?_⟩
  · rw [isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff]
    constructor
    · rintro ⟨M, N, _, _, hcop, hcM, hcN, hd⟩
      have hMN : M = N := Nat.pow_left_injective two_ne_zero (hcM.symm.trans hcN)
      subst hMN
      have hM1 : M = 1 := by simpa using hcop
      subst hM1
      exact ⟨hcM, hd⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨1, 1, le_rfl, le_rfl, Nat.coprime_one_left 1, rfl, rfl, rfl⟩
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq (q := 3) (by decide)]
    decide

/-! ### Totient multiplicity $m_3(n)$ for $c_3 = n^2$ when $c_{4,-} = 0$ -/

/-- Finite set of pairs $(c_1, c_2)$ such that $(c_1, c_2, n^2)$ is a primitive $DS$-triple with
$c_{4,-} = 0$. -/
def degenerateDSTriples (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (n ^ 2)) ×ˢ (Finset.Icc 1 (n ^ 2))).filter
    (fun p ↦ IsPrimitiveDSTriple p.1 p.2 (n ^ 2) ∧ fourthCurvatureMinus p.1 p.2 (n ^ 2) = 0)

/-- Defining formula for `degenerateDSTriples`. -/
theorem degenerateDSTriples_def (n : ℕ) :
    degenerateDSTriples n =
      ((Finset.Icc 1 (n ^ 2)) ×ˢ (Finset.Icc 1 (n ^ 2))).filter
        (fun p ↦ IsPrimitiveDSTriple p.1 p.2 (n ^ 2) ∧
          fourthCurvatureMinus p.1 p.2 (n ^ 2) = 0) := by
  rfl

@[simp, grind =]
theorem mem_degenerateDSTriples_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ degenerateDSTriples n ↔
      IsPrimitiveDSTriple p.1 p.2 (n ^ 2) ∧ fourthCurvatureMinus p.1 p.2 (n ^ 2) = 0 := by
  rw [degenerateDSTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨h.1.isDSTriple.pos₁, h.1.isDSTriple.le₁₃⟩,
    ⟨h.1.isDSTriple.pos₂, h.1.isDSTriple.le₂₃⟩⟩, h⟩⟩

/-- Multiplicity $m_3(n)$ of primitive $DS$-triples with $c_{4,-} = 0$ and third curvature
$c_3 = n^2$. -/
def degenerateMultiplicity (n : ℕ) : ℕ :=
  (degenerateDSTriples n).card

/-- Defining formula for `degenerateMultiplicity`. -/
theorem degenerateMultiplicity_def (n : ℕ) :
    degenerateMultiplicity n = (degenerateDSTriples n).card := by
  rfl

/-- Bijection identifying $m_3(n)$ with the number of integers $1 \le M \le \lfloor n / 2 \rfloor$
coprime to $n$. -/
theorem degenerateMultiplicity_eq_card_coprime_half (n : ℕ) :
    degenerateMultiplicity n = ((Finset.Icc 1 (n / 2)).filter (n.Coprime ·)).card := by
  rw [degenerateMultiplicity_def]
  symm
  refine Finset.card_bij (fun M _ ↦ (M ^ 2, (n - M) ^ 2)) ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_Icc] at hM
    rw [mem_degenerateDSTriples_iff, isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff]
    refine ⟨M, n - M, hM.1.1, by omega, ?_, rfl, rfl, ?_⟩
    · have hadd : (M + (n - M)).Coprime M := by
        rw [Nat.add_sub_of_le (by omega : M ≤ n)]
        exact hM.2
      exact (Nat.coprime_self_add_left.mp hadd).symm
    · rw [Nat.add_sub_of_le (by omega : M ≤ n)]
  · intro M₁ _ M₂ _ heq
    exact Nat.pow_left_injective two_ne_zero (Prod.mk.inj heq).1
  · intro p hp
    rw [mem_degenerateDSTriples_iff, isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff] at hp
    obtain ⟨M, N, hM, hMN, hcop, hp1, hp2, hn2⟩ := hp
    have hsum : M + N = n := (Nat.pow_left_injective two_ne_zero hn2).symm
    have hN : N = n - M := by omega
    refine ⟨M, ?_, Prod.ext hp1.symm (hp2.trans (by rw [hN])).symm⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hM, by omega⟩, ?_⟩
    rw [← hsum]
    exact Nat.coprime_self_add_left.mpr hcop.symm

@[simp, grind =]
theorem degenerateMultiplicity_zero : degenerateMultiplicity 0 = 0 := by
  rw [degenerateMultiplicity_eq_card_coprime_half]; rfl

@[simp, grind =]
theorem degenerateMultiplicity_one : degenerateMultiplicity 1 = 0 := by
  rw [degenerateMultiplicity_eq_card_coprime_half]; rfl

@[simp, grind =]
theorem degenerateMultiplicity_two : degenerateMultiplicity 2 = 1 := by
  rw [degenerateMultiplicity_eq_card_coprime_half]; decide

private theorem card_Ico_one_coprime {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.Ico 1 n).filter (n.Coprime ·)).card = Nat.totient n := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hlt⟩, hcop⟩
    exact ⟨hlt, hcop⟩
  · rintro ⟨hlt, hcop⟩
    refine ⟨⟨?_, hlt⟩, hcop⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.coprime_zero_right] at hcop
      omega
    · omega

/-- For every integer $n \ge 3$, the multiplicity $m_3(n)$ of primitive $DS$-triples with
$c_{4,-} = 0$ and $c_3 = n^2$ equals $\varphi(n) / 2$ (Proposition 6, Equation (32)). -/
theorem degenerateMultiplicity_eq_totient_div_two {n : ℕ} (hn : 3 ≤ n) :
    degenerateMultiplicity n = Nat.totient n / 2 := by
  rw [degenerateMultiplicity_eq_card_coprime_half]
  let A : Finset ℕ := (Finset.Icc 1 (n / 2)).filter (n.Coprime ·)
  let B : Finset ℕ := (Finset.Ico (n / 2 + 1) n).filter (n.Coprime ·)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hxA hxB
    omega
  have hunion : A ∪ B = (Finset.Ico 1 n).filter (n.Coprime ·) := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩) <;> exact ⟨⟨by omega, by omega⟩, hc⟩
    · rintro ⟨⟨h1, h2⟩, hc⟩
      by_cases hx : x ≤ n / 2
      · exact Or.inl ⟨⟨h1, hx⟩, hc⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
  have htot : A.card + B.card = Nat.totient n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact card_Ico_one_coprime (by omega)
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ n - x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
      have h2x_ne : 2 * x ≠ n := by
        intro heq
        have hdvd : x ∣ n := ⟨2, by linarith⟩
        have hx1 : x = 1 := Nat.eq_one_of_dvd_one (hx.2 ▸ Nat.dvd_gcd hdvd (dvd_refl x))
        omega
      exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_right (by omega)).mpr hx.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
      omega
    · intro y hy
      simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hy ⊢
      exact ⟨n - y, ⟨⟨by omega, by omega⟩,
        (Nat.coprime_self_sub_right hy.1.2.le).mpr hy.2⟩, by omega⟩
  change A.card = Nat.totient n / 2
  omega

/-- Concrete degenerate benchmark at $n = 5$ ($c_3 = 25$, Example 3): $m_3(5) = 2$, and the
primitive $DS$-triples with $c_{4,-} = 0$ and $c_3 = 25$ are $[1, 16, 25]$ ($q = 21$) and
$[4, 9, 25]$ ($q = 19$). -/
theorem example_degenerate_five :
    degenerateMultiplicity 5 = 2 ∧
      degenerateDSTriples 5 = {(1, 16), (4, 9)} ∧
      dsRoot 4 9 25 = 19 ∧ dsRoot 1 16 25 = 21 := by
  have hmult : degenerateMultiplicity 5 = 2 := by
    rw [degenerateMultiplicity_eq_totient_div_two (by decide)]
    have h5 : Nat.totient 5 = 4 := Nat.totient_prime (by decide)
    omega
  have hset : degenerateDSTriples 5 = {(1, 16), (4, 9)} := by
    ext ⟨c₁, c₂⟩
    rw [mem_degenerateDSTriples_iff, isPrimitiveDSTriple_and_fourthCurvatureMinus_eq_zero_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨M, N, hM, hMN, _, rfl, rfl, hsum2⟩
      have hsum : M + N = 5 := (Nat.pow_left_injective two_ne_zero hsum2).symm
      have hcases : (M = 1 ∧ N = 4) ∨ (M = 2 ∧ N = 3) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨1, 4, by decide, by decide, by decide, rfl, rfl, rfl⟩
      · exact ⟨2, 3, by decide, by decide, by decide, rfl, rfl, rfl⟩
  refine ⟨hmult, hset, dsRoot_eq_of_dsQuadSum_eq_sq (by decide),
    dsRoot_eq_of_dsQuadSum_eq_sq (by decide)⟩

end Papers.arxiv_2503_08631

end
