module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oumarou Oumarou, Pauline J. Ollitrault,
   Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin, "Molecular
   Properties from Quantum Krylov Subspace Diagonalization", arXiv:2501.05286,
   https://arxiv.org/abs/2501.05286, DOI: https://doi.org/10.1021/acs.jctc.5c00194. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05286.QSP
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-Part QSP Completion, Figure 2 Hadamard LCU, and Hamiltonian Lifting

Formalization of the real-part QSP polynomial completion theorem (Gilyén et al. Corollary 5),
even/odd polynomial decomposition, Figure 2 Hadamard-controlled LCU circuits, and full-space
Hermitian Hamiltonian polynomial block-encoding from Section 3.2 (`main.tex:442-468`) of
*Molecular Properties from Quantum Krylov Subspace Diagonalization* (`arXiv:2501.05286`).

## Main results

* `real_qsp_poly_completion` and `qsp_real_part_existence`: existence of complementary real
  polynomials `(g, q)` and QSP phase angles `Φ ∈ [-π, π)^{d+1}` such that `Re(P(x)) = f(x)` for
  any bounded definite-parity real polynomial `f` (Gilyén et al. Corollary 5, `main.tex:445-446`).
* `poly_even_odd_decomp`: decomposition `f = (1/2) (f_even + f_odd)` into even and odd
  polynomials (`main.tex:443`).
* `hadamardLcu_mem_unitaryGroup`, `hadamardLcu_block_encoding`, `qsp_real_part_hadamardLcu`, and
  `hadamardLcu_combine_even_odd`: unitarity and block-encoding correctness of the Figure 2
  Hadamard-controlled LCU circuits (`main.tex:451-466`).
* `isHermitian_aeval_eq_spectral` and `qsp_hamiltonian_block_encoding`: spectral functional
  calculus and unitary block-encoding of `f(H)` for any Hermitian `H` with spectrum in `[-1, 1]`
  and any real polynomial `f` bounded by `1` on `[-1, 1]`.
-/

public section

namespace Papers.arxiv_2501_05286

open Matrix Polynomial
open scoped ComplexOrder Kronecker

/-! ### Real-Part QSP Polynomial Completion (Gilyén et al. Corollary 5, `main.tex:445-446`) -/

section RealPartCompletion

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Product composition for representations `r(X²) = g(X)² + (1 - X²) q(X)²`. -/
private lemma sum_sq_mul {r₁ r₂ g₁ q₁ g₂ q₂ : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hg₁_deg : ∀ n, d₁ + 1 ≤ n → g₁.coeff n = 0)
    (hq₁_deg : ∀ n, d₁ ≤ n → q₁.coeff n = 0)
    (hg₁_par : HasParity g₁ d₁) (hq₁_par : HasParity q₁ (d₁ + 1))
    (hid₁ : g₁ ^ 2 + (1 - Polynomial.X ^ 2) * q₁ ^ 2 = r₁.comp (Polynomial.X ^ 2))
    (hg₂_deg : ∀ n, d₂ + 1 ≤ n → g₂.coeff n = 0)
    (hq₂_deg : ∀ n, d₂ ≤ n → q₂.coeff n = 0)
    (hg₂_par : HasParity g₂ d₂) (hq₂_par : HasParity q₂ (d₂ + 1))
    (hid₂ : g₂ ^ 2 + (1 - Polynomial.X ^ 2) * q₂ ^ 2 = r₂.comp (Polynomial.X ^ 2)) :
    ∃ g q : Polynomial ℝ,
      (∀ n, d₁ + d₂ + 1 ≤ n → g.coeff n = 0) ∧
      (∀ n, d₁ + d₂ ≤ n → q.coeff n = 0) ∧
      HasParity g (d₁ + d₂) ∧
      HasParity q (d₁ + d₂ + 1) ∧
      g ^ 2 + (1 - Polynomial.X ^ 2) * q ^ 2 = (r₁ * r₂).comp (Polynomial.X ^ 2) := by
  let g : Polynomial ℝ := g₁ * g₂ - (1 - Polynomial.X ^ 2) * (q₁ * q₂)
  let q : Polynomial ℝ := g₁ * q₂ + g₂ * q₁
  have hmul_zero : ∀ {A B : Polynomial ℝ} {a b N : ℕ},
      (∀ n, a ≤ n → A.coeff n = 0) → (∀ n, b ≤ n → B.coeff n = 0) →
      (a = 0 ∨ b = 0 ∨ a + b - 1 ≤ N) → (A * B).coeff N = 0 := by
    intro A B a b N hA hB hN
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
    have hsum : i + j = N := Finset.mem_antidiagonal.mp hij
    rcases hN with rfl | rfl | hle
    · rw [hA i (Nat.zero_le _), zero_mul]
    · rw [hB j (Nat.zero_le _), mul_zero]
    · by_cases hi : a ≤ i
      · rw [hA i hi, zero_mul]
      · have hj : b ≤ j := by omega
        rw [hB j hj, mul_zero]
  refine ⟨g, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [g, Polynomial.coeff_sub, sub_mul, one_mul]
    have h1 : (g₁ * g₂).coeff n = 0 :=
      hmul_zero hg₁_deg hg₂_deg (Or.inr (Or.inr (by omega)))
    have h2 : (q₁ * q₂).coeff n = 0 := by
      by_cases hd : d₁ = 0 ∨ d₂ = 0
      · rcases hd with h | h <;> exact hmul_zero hq₁_deg hq₂_deg (by omega)
      · exact hmul_zero hq₁_deg hq₂_deg (Or.inr (Or.inr (by omega)))
    have h3 : (Polynomial.X ^ 2 * (q₁ * q₂)).coeff n = 0 := by
      by_cases hn2 : n < 2
      · rw [Polynomial.coeff_X_pow_mul']
        simp [hn2]
      · rcases Nat.exists_eq_add_of_le' (not_lt.mp hn2) with ⟨m, rfl⟩
        rw [Polynomial.coeff_X_pow_mul]
        by_cases hd : d₁ = 0 ∨ d₂ = 0
        · rcases hd with h | h <;> exact hmul_zero hq₁_deg hq₂_deg (by omega)
        · exact hmul_zero hq₁_deg hq₂_deg (Or.inr (Or.inr (by omega)))
    rw [h1, h2, h3, sub_zero, sub_zero]
  · intro n hn
    simp only [q, Polynomial.coeff_add]
    have h1 : (g₁ * q₂).coeff n = 0 := by
      by_cases h2 : d₂ = 0
      · exact hmul_zero hg₁_deg hq₂_deg (Or.inr (Or.inl h2))
      · exact hmul_zero hg₁_deg hq₂_deg (Or.inr (Or.inr (by omega)))
    have h2 : (g₂ * q₁).coeff n = 0 := by
      by_cases h1' : d₁ = 0
      · exact hmul_zero hg₂_deg hq₁_deg (Or.inr (Or.inl h1'))
      · exact hmul_zero hg₂_deg hq₁_deg (Or.inr (Or.inr (by omega)))
    rw [h1, h2, add_zero]
  · refine hasParity_sub (hasParity_mul hg₁_par hg₂_par) ?_
    have h1x2 : HasParity (1 - Polynomial.X ^ 2 : Polynomial ℝ) 0 := by
      refine hasParity_sub (hasParity_C 1) ?_
      rw [sq]
      exact hasParity_mod_eq (hasParity_mul hasParity_X hasParity_X) (by omega)
    exact hasParity_mod_eq (hasParity_mul h1x2 (hasParity_mul hq₁_par hq₂_par)) (by omega)
  · refine hasParity_add ?_ ?_
    · exact hasParity_mod_eq (hasParity_mul hg₁_par hq₂_par) (by omega)
    · exact hasParity_mod_eq (hasParity_mul hg₂_par hq₁_par) (by omega)
  · rw [Polynomial.mul_comp, ← hid₁, ← hid₂]
    dsimp only [g, q]
    ring

/-- Representation of an irreducible real quadratic `(X - z)(X - z̄) = X² - 2 Re(z) X + |z|²`
composed with `X²` as `g₁² + (1 - X²) q₁²` with `deg g₁ ≤ 2`, `deg q₁ ≤ 1`, even `g₁`, odd `q₁`. -/
private lemma quad_factor_sum_sq (z : ℂ) :
    let p : Polynomial ℝ :=
      Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
        Polynomial.C (z.re ^ 2 + z.im ^ 2)
    ∃ g q : Polynomial ℝ,
      (∀ n, 3 ≤ n → g.coeff n = 0) ∧
      (∀ n, 2 ≤ n → q.coeff n = 0) ∧
      HasParity g 2 ∧ HasParity q 3 ∧
      g ^ 2 + (1 - Polynomial.X ^ 2) * q ^ 2 = p.comp (Polynomial.X ^ 2) := by
  intro p
  set B : ℝ := ‖z‖
  set A : ℝ := ‖z‖ + ‖z - 1‖
  have hA_ge : 1 ≤ A := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖z - 1‖ := by
      have h1 : (1 : ℂ) = z - (z - 1) := by ring
      calc
        ‖(1 : ℂ)‖ = ‖z - (z - 1)‖ := congrArg norm h1
        _ ≤ ‖z‖ + ‖z - 1‖ := norm_sub_le z (z - 1)
    simpa [A] using htri
  set Cval : ℝ := Real.sqrt (A ^ 2 - 1)
  have hCsq : Cval ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hBsq : B ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    dsimp [B]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hZm1sq : ‖z - 1‖ ^ 2 = z.re ^ 2 - 2 * z.re + 1 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  have hcoeff2 : -2 * A * B + Cval ^ 2 = -(2 * z.re) := by
    have hAB : A - B = ‖z - 1‖ := by dsimp [A, B]; ring
    have h1 : (A - B) ^ 2 = ‖z - 1‖ ^ 2 := by rw [hAB]
    nlinarith [hCsq, hBsq, hZm1sq, h1]
  let g : Polynomial ℝ := Polynomial.C A * Polynomial.X ^ 2 - Polynomial.C B
  let q : Polynomial ℝ := Polynomial.C Cval * Polynomial.X
  refine ⟨g, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    have hne2 : n ≠ 2 := by omega
    have hne0 : n ≠ 0 := by omega
    simp [hne2, hne0]
  · intro n hn
    simp only [q, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    have hne1 : 1 ≠ n := by omega
    simp [hne1]
  · refine hasParity_sub (hasParity_C_mul A ?_) (hasParity_mod_eq (hasParity_C B) (by omega))
    rw [sq]
    exact hasParity_mul hasParity_X hasParity_X
  · exact hasParity_mod_eq (hasParity_C_mul Cval hasParity_X) (by omega)
  · simp only [p, g, q, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hC1 : Polynomial.C (A ^ 2 - Cval ^ 2) = (1 : Polynomial ℝ) := by
      have : A ^ 2 - Cval ^ 2 = 1 := by linarith
      rw [this, map_one]
    have hC2 : Polynomial.C (-2 * A * B + Cval ^ 2) = Polynomial.C (-(2 * z.re)) := by
      rw [hcoeff2]
    have hC3 : Polynomial.C (B ^ 2) = Polynomial.C (z.re ^ 2 + z.im ^ 2) := by
      rw [hBsq]
    have hexp : (Polynomial.C A * Polynomial.X ^ 2 - Polynomial.C B) ^ 2 +
        (1 - Polynomial.X ^ 2) * (Polynomial.C Cval * Polynomial.X) ^ 2 =
        Polynomial.C (A ^ 2 - Cval ^ 2) * (Polynomial.X ^ 2) ^ 2 +
        Polynomial.C (-2 * A * B + Cval ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (B ^ 2) := by
      simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]
      ring
    rw [hexp, hC1, hC2, hC3, one_mul, map_neg]
    ring

/-- If a real polynomial `r` satisfies `r(t) ≥ 0` on `[0, 1]` and has a root `a ∈ (0, 1)` with
`r = (X - C a) * s`, then `a` is also a root of `s`. -/
private lemma isRoot_of_nonneg_Icc_interior {r s : Polynomial ℝ} {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r.eval t)
    (hfac : r = (Polynomial.X - Polynomial.C a) * s) :
    s.IsRoot a := by
  by_contra hne
  have hval : s.eval a ≠ 0 := hne
  have hcont : ContinuousAt (fun t : ℝ ↦ s.eval t) a := s.continuous.continuousAt
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (-(s.eval a) / 2) (by linarith)
    set t : ℝ := min ((a + 1) / 2) (a + δ / 2)
    have ht_gt : a < t := lt_min (by linarith) (by linarith)
    have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by linarith)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, ht_le1⟩
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have ht_le : t ≤ a + δ / 2 := min_le_right _ _
      linarith
    have hst : s.eval t < 0 := by
      have hd := hδ hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hr_neg : r.eval t < 0 := by
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      nlinarith
    linarith [hnonneg t ht_mem]
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (s.eval a / 2) (by linarith)
    set t : ℝ := max (a / 2) (a - δ / 2)
    have ht_lt : t < a := max_lt (by linarith) (by linarith)
    have ht_ge0 : 0 ≤ t := le_trans (by linarith) (le_max_left _ _)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_ge0, by linarith⟩
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have ht_ge : a - δ / 2 ≤ t := le_max_right _ _
      linarith
    have hst : 0 < s.eval t := by
      have hd := hδ hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hr_neg : r.eval t < 0 := by
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      nlinarith
    linarith [hnonneg t ht_mem]

/-- Continuity helper: if a polynomial `s` is nonnegative on `[0, 1] \ {a}`, then it is
nonnegative on `[0, 1]`. -/
private lemma nonneg_at_point_of_nonneg_punctured {s : Polynomial ℝ} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → 0 ≤ s.eval t) :
    0 ≤ s.eval a := by
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousAt (fun t : ℝ ↦ s.eval t) a := s.continuous.continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (-(s.eval a) / 2) (by linarith)
  by_cases ha1 : a < 1
  · set t : ℝ := min 1 (a + δ / 2)
    have ht_gt : a < t := lt_min ha1 (by linarith)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], min_le_left _ _⟩
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : t ≤ a + δ / 2 := min_le_right _ _
      linarith
    have hd := hδ hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hs t ht_mem (ne_of_gt ht_gt)]
  · have ha_eq : a = 1 := le_antisymm ha.2 (not_lt.mp ha1)
    set t : ℝ := max 0 (1 - δ / 2)
    have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_of_lt ht_lt⟩
    have hdist : dist t a < δ := by
      rw [ha_eq, Real.dist_eq, abs_of_neg (by linarith)]
      have : 1 - δ / 2 ≤ t := le_max_right _ _
      linarith
    have hd := hδ hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hs t ht_mem (by rw [ha_eq]; exact ne_of_lt ht_lt)]

/-- Every real polynomial `r` nonnegative on `[0, 1]` admits a sum-of-squares representation
`r(X²) = g(X)² + (1 - X²) q(X)²` with `deg g ≤ deg r`, `deg q ≤ deg r - 1`, and definite
parities `HasParity g (deg r)`, `HasParity q (deg r + 1)`. -/
private lemma nonneg_Icc_zero_one_sum_sq :
    ∀ (m : ℕ) (r : Polynomial ℝ), r.natDegree = m →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r.eval t) →
      ∃ g q : Polynomial ℝ,
        (∀ n, m + 1 ≤ n → g.coeff n = 0) ∧
        (∀ n, m ≤ n → q.coeff n = 0) ∧
        HasParity g m ∧ HasParity q (m + 1) ∧
        g ^ 2 + (1 - Polynomial.X ^ 2) * q ^ 2 = r.comp (Polynomial.X ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hm hnonneg
    cases m with
    | zero =>
      have hr : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm
      have hc0 : 0 ≤ r.coeff 0 := by
        have h0 := hnonneg 0 ⟨le_refl _, zero_le_one⟩
        rw [hr, Polynomial.eval_C] at h0
        exact h0
      refine ⟨Polynomial.C (Real.sqrt (r.coeff 0)), 0, ?_, ?_, hasParity_C _, hasParity_zero 1, ?_⟩
      · intro n hn
        cases n with
        | zero => omega
        | succ k => simp
      · intro n _; simp
      · rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, ← Polynomial.C_pow,
          Real.sq_sqrt hc0]
        conv_rhs => rw [hr]
        rw [Polynomial.C_comp]
    | succ m' =>
      have hr_ne : r ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hm; exact Nat.succ_ne_zero m' hm.symm
      have hmap_deg : 0 < (r.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
          Polynomial.degree_eq_natDegree hr_ne, hm]
        exact_mod_cast Nat.succ_pos m'
      obtain ⟨z, hz⟩ := Complex.exists_root hmap_deg
      by_cases him : z.im ≠ 0
      · let p : Polynomial ℝ :=
          Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
            Polynomial.C (z.re ^ 2 + z.im ^ 2)
        have hp_deg : p.natDegree = 2 := by
          apply le_antisymm
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro N hN
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
            have hne2 : N ≠ 2 := by omega
            have hne1 : 1 ≠ N := by omega
            have hne0 : N ≠ 0 := by omega
            simp [hne2, hne1, hne0]
          · apply Polynomial.le_natDegree_of_ne_zero
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
            norm_num
        have hp_monic : p.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg]
          simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        have hp_root : (p.map (algebraMap ℝ ℂ)).eval z = 0 := by
          simp only [p, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
            Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
          apply Complex.ext
          · simp [sq]; ring
          · simp [sq]; ring
        let s : Polynomial ℝ := r /ₘ p
        let rem : Polynomial ℝ := r %ₘ p
        have hdiv : rem + p * s = r := Polynomial.modByMonic_add_div r p
        have hrem_deg : rem.degree < p.degree := Polynomial.degree_modByMonic_lt r hp_monic
        have hrem_eq : rem = Polynomial.C (rem.coeff 1) * Polynomial.X +
            Polynomial.C (rem.coeff 0) := by
          ext k
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_C]
            have hlt : rem.degree < (k + 2 : ℕ) := by
              calc
                rem.degree < p.degree := hrem_deg
                _ = (2 : ℕ) := by rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero, hp_deg]
                _ ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
            have h0 : rem.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hlt
            simp [h0]
        have hrem_zero : rem = 0 := by
          have hzeval : (rem.map (algebraMap ℝ ℂ)).eval z = 0 := by
            have h1 := congrArg (fun f : Polynomial ℝ ↦ (f.map (algebraMap ℝ ℂ)).eval z) hdiv
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
              Polynomial.eval_mul, hp_root, zero_mul, add_zero] at h1
            rw [h1]
            exact hz
          rw [hrem_eq] at hzeval
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Complex.coe_algebraMap] at hzeval
          have him0 := congrArg Complex.im hzeval
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.zero_im] at him0
          have hc1 : rem.coeff 1 = 0 := (mul_eq_zero.mp him0).resolve_right him
          have hre0 := congrArg Complex.re hzeval
          simp only [hc1, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_re,
            Complex.zero_re] at hre0
          rw [hrem_eq, hc1, hre0]
          simp
        have hfac : r = p * s := by rw [← hdiv, hrem_zero, zero_add]
        have hs_ne : s ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hfac; exact hr_ne hfac
        have hdeg_sum : p.natDegree + s.natDegree = m' + 1 := by
          rw [← Polynomial.natDegree_mul hp_monic.ne_zero hs_ne, ← hfac, hm]
        have hs_lt : s.natDegree < m' + 1 := by omega
        have hs_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval t := by
          intro t ht
          have hp_pos : 0 < p.eval t := by
            simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
            have hsq : (t - z.re) ^ 2 + z.im ^ 2 =
                t ^ 2 - 2 * z.re * t + (z.re ^ 2 + z.im ^ 2) := by
              ring
            rw [← hsq]
            have him_sq : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
            linarith [sq_nonneg (t - z.re)]
          have hr_eval : r.eval t = p.eval t * s.eval t := by
            rw [hfac, Polynomial.eval_mul]
          have hrt := hnonneg t ht
          rw [hr_eval] at hrt
          exact nonneg_of_mul_nonneg_right hrt hp_pos
        obtain ⟨g₂, q₂, hg₂d, hq₂d, hg₂p, hq₂p, hid₂⟩ := ih s.natDegree hs_lt s rfl hs_nonneg
        obtain ⟨g₁, q₁, hg₁d, hq₁d, hg₁p, hq₁p, hid₁⟩ := quad_factor_sum_sq z
        obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ :=
          sum_sq_mul hg₁d hq₁d hg₁p hq₁p hid₁ hg₂d hq₂d hg₂p hq₂p hid₂
        have hd_eq : 2 + s.natDegree = m' + 1 := by omega
        rw [← hfac] at hid
        refine ⟨g, q, ?_, ?_, ?_, ?_, hid⟩
        · simpa [hd_eq] using hgd
        · simpa [hd_eq] using hqd
        · simpa [hd_eq] using hgp
        · simpa [hd_eq] using hqp
      · push Not at him
        set a : ℝ := z.re
        have hz_eq : z = (a : ℂ) := Complex.ext rfl (by simp [him])
        have ha_root : r.IsRoot a := by
          have h1 : ((r.eval a : ℝ) : ℂ) = 0 := by
            have hmap := Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := r) (x := a)
            have hz' : (r.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ a) = 0 := by
              simpa [hz_eq] using hz
            rw [hmap] at hz'
            simpa using hz'
          exact Complex.ofReal_injective (by simpa using h1)
        obtain ⟨s, hfac⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
        have hlin_ne : (Polynomial.X - Polynomial.C a : Polynomial ℝ) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero a
        have hs_ne : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hfac; exact hr_ne hfac
        have hs_deg : s.natDegree = m' := by
          have h1 := Polynomial.natDegree_mul hlin_ne hs_ne
          rw [← hfac, hm, Polynomial.natDegree_X_sub_C] at h1
          omega
        by_cases ha_lt0 : a < 0
        · have hs_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval t := by
            intro t ht
            have hrt := hnonneg t ht
            rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at hrt
            exact nonneg_of_mul_nonneg_right hrt (by linarith [ht.1])
          obtain ⟨g₂, q₂, hg₂d, hq₂d, hg₂p, hq₂p, hid₂⟩ := ih m' (by omega) s hs_deg hs_nonneg
          let g₁ : Polynomial ℝ := Polynomial.C (Real.sqrt (1 - a)) * Polynomial.X
          let q₁ : Polynomial ℝ := Polynomial.C (Real.sqrt (-a))
          have hid₁ : g₁ ^ 2 + (1 - Polynomial.X ^ 2) * q₁ ^ 2 =
              (Polynomial.X - Polynomial.C a).comp (Polynomial.X ^ 2) := by
            simp only [g₁, q₁, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_pow,
              ← Polynomial.C_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - a),
              Real.sq_sqrt (by linarith : 0 ≤ -a)]
            simp only [map_sub, map_one, map_neg]
            ring
          have hg₁d : ∀ n, 1 + 1 ≤ n → g₁.coeff n = 0 := by
            intro n hn
            simp only [g₁, Polynomial.coeff_C_mul, Polynomial.coeff_X]
            have hne : 1 ≠ n := by omega
            simp [hne]
          have hq₁d : ∀ n, 1 ≤ n → q₁.coeff n = 0 := by
            intro n hn
            simp only [q₁, Polynomial.coeff_C]
            have hne : n ≠ 0 := by omega
            simp [hne]
          obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ :=
            sum_sq_mul hg₁d hq₁d (hasParity_C_mul _ hasParity_X)
              (hasParity_mod_eq (hasParity_C _) (by omega)) hid₁
              hg₂d hq₂d hg₂p hq₂p hid₂
          rw [← hfac] at hid
          refine ⟨g, q, ?_, ?_, ?_, ?_, hid⟩
          · simpa [add_comm] using hgd
          · simpa [add_comm] using hqd
          · simpa [add_comm] using hgp
          · simpa [add_comm] using hqp
        · by_cases ha_gt1 : 1 < a
          · have hfac' : r = (Polynomial.C a - Polynomial.X) * (-s) := by rw [hfac]; ring
            have hns_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (-s).eval t := by
              intro t ht
              have hrt := hnonneg t ht
              rw [hfac', Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
                Polynomial.eval_X] at hrt
              exact nonneg_of_mul_nonneg_right hrt (by linarith [ht.2])
            have hns_deg : (-s).natDegree = m' := by rw [Polynomial.natDegree_neg, hs_deg]
            obtain ⟨g₂, q₂, hg₂d, hq₂d, hg₂p, hq₂p, hid₂⟩ :=
              ih m' (by omega) (-s) hns_deg hns_nonneg
            let g₁ : Polynomial ℝ := Polynomial.C (Real.sqrt (a - 1)) * Polynomial.X
            let q₁ : Polynomial ℝ := Polynomial.C (Real.sqrt a)
            have hid₁ : g₁ ^ 2 + (1 - Polynomial.X ^ 2) * q₁ ^ 2 =
                (Polynomial.C a - Polynomial.X).comp (Polynomial.X ^ 2) := by
              simp only [g₁, q₁, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_pow,
                ← Polynomial.C_pow, Real.sq_sqrt (by linarith : 0 ≤ a - 1),
                Real.sq_sqrt (by linarith : 0 ≤ a)]
              simp only [map_sub, map_one]
              ring
            have hg₁d : ∀ n, 1 + 1 ≤ n → g₁.coeff n = 0 := by
              intro n hn
              simp only [g₁, Polynomial.coeff_C_mul, Polynomial.coeff_X]
              have hne : 1 ≠ n := by omega
              simp [hne]
            have hq₁d : ∀ n, 1 ≤ n → q₁.coeff n = 0 := by
              intro n hn
              simp only [q₁, Polynomial.coeff_C]
              have hne : n ≠ 0 := by omega
              simp [hne]
            obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ :=
              sum_sq_mul hg₁d hq₁d (hasParity_C_mul _ hasParity_X)
                (hasParity_mod_eq (hasParity_C _) (by omega)) hid₁
                hg₂d hq₂d hg₂p hq₂p hid₂
            rw [← hfac'] at hid
            refine ⟨g, q, ?_, ?_, ?_, ?_, hid⟩
            · simpa [add_comm] using hgd
            · simpa [add_comm] using hqd
            · simpa [add_comm] using hgp
            · simpa [add_comm] using hqp
          · by_cases ha0 : a = 0
            · have hfac0 : r = Polynomial.X * s := by rw [hfac, ha0, map_zero, sub_zero]
              have hs_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval t := by
                intro t ht
                by_cases ht0 : t = 0
                · subst ht0
                  refine nonneg_at_point_of_nonneg_punctured ⟨le_refl _, zero_le_one⟩
                    fun u hu hu0 ↦ ?_
                  have hru := hnonneg u hu
                  rw [hfac0, Polynomial.eval_mul, Polynomial.eval_X] at hru
                  exact nonneg_of_mul_nonneg_right hru (lt_of_le_of_ne hu.1 (Ne.symm hu0))
                · have hrt := hnonneg t ht
                  rw [hfac0, Polynomial.eval_mul, Polynomial.eval_X] at hrt
                  exact nonneg_of_mul_nonneg_right hrt (lt_of_le_of_ne ht.1 (Ne.symm ht0))
              obtain ⟨g₂, q₂, hg₂d, hq₂d, hg₂p, hq₂p, hid₂⟩ :=
                ih m' (by omega) s hs_deg hs_nonneg
              have hg₁d : ∀ n, 1 + 1 ≤ n → (Polynomial.X : Polynomial ℝ).coeff n = 0 := by
                intro n hn
                rw [Polynomial.coeff_X]
                have hne : 1 ≠ n := by omega
                simp [hne]
              have hq₁d : ∀ n, 1 ≤ n → (0 : Polynomial ℝ).coeff n = 0 := fun _ _ ↦ by simp
              have hid₁ : (Polynomial.X : Polynomial ℝ) ^ 2 + (1 - Polynomial.X ^ 2) * 0 ^ 2 =
                  Polynomial.X.comp (Polynomial.X ^ 2) := by simp
              obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ :=
                sum_sq_mul hg₁d hq₁d hasParity_X (hasParity_zero 2) hid₁
                  hg₂d hq₂d hg₂p hq₂p hid₂
              rw [← hfac0] at hid
              refine ⟨g, q, ?_, ?_, ?_, ?_, hid⟩
              · simpa [add_comm] using hgd
              · simpa [add_comm] using hqd
              · simpa [add_comm] using hgp
              · simpa [add_comm] using hqp
            · by_cases ha1 : a = 1
              · have hfac1 : r = (1 - Polynomial.X) * (-s) := by
                  rw [hfac, ha1, map_one]; ring
                have hns_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (-s).eval t := by
                  intro t ht
                  by_cases ht1 : t = 1
                  · subst ht1
                    refine nonneg_at_point_of_nonneg_punctured ⟨zero_le_one, le_refl _⟩
                      fun u hu hu1 ↦ ?_
                    have hru := hnonneg u hu
                    rw [hfac1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
                      Polynomial.eval_X] at hru
                    exact nonneg_of_mul_nonneg_right hru (by linarith [lt_of_le_of_ne hu.2 hu1])
                  · have hrt := hnonneg t ht
                    rw [hfac1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
                      Polynomial.eval_X] at hrt
                    exact nonneg_of_mul_nonneg_right hrt (by linarith [lt_of_le_of_ne ht.2 ht1])
                have hns_deg : (-s).natDegree = m' := by rw [Polynomial.natDegree_neg, hs_deg]
                obtain ⟨g₂, q₂, hg₂d, hq₂d, hg₂p, hq₂p, hid₂⟩ :=
                  ih m' (by omega) (-s) hns_deg hns_nonneg
                have hg₁d : ∀ n, 1 + 1 ≤ n → (0 : Polynomial ℝ).coeff n = 0 := fun _ _ ↦ by simp
                have hq₁d : ∀ n, 1 ≤ n → (1 : Polynomial ℝ).coeff n = 0 := by
                  intro n hn
                  rw [Polynomial.coeff_one]
                  have hne : n ≠ 0 := by omega
                  simp [hne]
                have hid₁ : (0 : Polynomial ℝ) ^ 2 + (1 - Polynomial.X ^ 2) * 1 ^ 2 =
                    ((1 : Polynomial ℝ) - Polynomial.X).comp (Polynomial.X ^ 2) := by simp
                obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ :=
                  sum_sq_mul hg₁d hq₁d (hasParity_zero 1)
                    (hasParity_mod_eq (hasParity_C 1) (by omega)) hid₁
                    hg₂d hq₂d hg₂p hq₂p hid₂
                rw [← hfac1] at hid
                refine ⟨g, q, ?_, ?_, ?_, ?_, hid⟩
                · simpa [add_comm] using hgd
                · simpa [add_comm] using hqd
                · simpa [add_comm] using hgp
                · simpa [add_comm] using hqp
              · have ha_pos : 0 < a := lt_of_le_of_ne (not_lt.mp ha_lt0) (Ne.symm ha0)
                have ha_lt1 : a < 1 := lt_of_le_of_ne (not_lt.mp ha_gt1) ha1
                have hs_root : s.IsRoot a :=
                  isRoot_of_nonneg_Icc_interior ha_pos ha_lt1 hnonneg hfac
                obtain ⟨u, hsfac⟩ := Polynomial.dvd_iff_isRoot.mpr hs_root
                have hrfac : r = (Polynomial.X - Polynomial.C a) ^ 2 * u := by
                  rw [hfac, hsfac]; ring
                have hu_ne : u ≠ 0 := by
                  intro h0; rw [h0, mul_zero] at hrfac; exact hr_ne hrfac
                have hsq_ne : (Polynomial.X - Polynomial.C a : Polynomial ℝ) ^ 2 ≠ 0 :=
                  pow_ne_zero 2 hlin_ne
                have hu_deg : 2 + u.natDegree = m' + 1 := by
                  have h1 := Polynomial.natDegree_mul hsq_ne hu_ne
                  rw [← hrfac, hm, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at h1
                  omega
                have hu_lt : u.natDegree < m' + 1 := by omega
                have hu_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u.eval t := by
                  intro t ht
                  by_cases hta : t = a
                  · subst hta
                    refine nonneg_at_point_of_nonneg_punctured ⟨le_of_lt ha_pos, le_of_lt ha_lt1⟩
                      fun y hy hya ↦ ?_
                    have hry := hnonneg y hy
                    rw [hrfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                      Polynomial.eval_X, Polynomial.eval_C] at hry
                    exact nonneg_of_mul_nonneg_right hry (sq_pos_of_ne_zero (sub_ne_zero.mpr hya))
                  · have hrt := hnonneg t ht
                    rw [hrfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                      Polynomial.eval_X, Polynomial.eval_C] at hrt
                    exact nonneg_of_mul_nonneg_right hrt (sq_pos_of_ne_zero (sub_ne_zero.mpr hta))
                obtain ⟨g₂, q₂, hg₂d, hq₂d, hg₂p, hq₂p, hid₂⟩ :=
                  ih u.natDegree hu_lt u rfl hu_nonneg
                let g₁ : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C a
                have hg₁d : ∀ n, 2 + 1 ≤ n → g₁.coeff n = 0 := by
                  intro n hn
                  simp only [g₁, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
                  have hne2 : n ≠ 2 := by omega
                  have hne0 : n ≠ 0 := by omega
                  simp [hne2, hne0]
                have hq₁d : ∀ n, 2 ≤ n → (0 : Polynomial ℝ).coeff n = 0 := fun _ _ ↦ by simp
                have hg₁p : HasParity g₁ 2 := by
                  refine hasParity_sub ?_ (hasParity_mod_eq (hasParity_C a) (by omega))
                  rw [sq]
                  exact hasParity_mul hasParity_X hasParity_X
                have hid₁ : g₁ ^ 2 + (1 - Polynomial.X ^ 2) * 0 ^ 2 =
                    ((Polynomial.X - Polynomial.C a) ^ 2).comp (Polynomial.X ^ 2) := by
                  simp [g₁]
                obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ :=
                  sum_sq_mul hg₁d hq₁d hg₁p (hasParity_zero 3) hid₁
                    hg₂d hq₂d hg₂p hq₂p hid₂
                rw [← hrfac] at hid
                refine ⟨g, q, ?_, ?_, ?_, ?_, hid⟩
                · simpa [hu_deg] using hgd
                · simpa [hu_deg] using hqd
                · simpa [hu_deg] using hgp
                · simpa [hu_deg] using hqp

/-- **Real-Part QSP Polynomial Completion** (Gilyén et al. Corollary 5, `main.tex:445-446`):
for any real polynomial `f` of degree `≤ d`, definite parity `d mod 2`, and `|f(x)| ≤ 1` on
`[-1, 1]`, there exist real polynomials `g, q` with `deg g ≤ d`, `deg q ≤ d - 1` (`q = 0` when
`d = 0`), `HasParity g d`, `HasParity q (d + 1)`, and `g² + (1 - X²) q² = 1 - f²`. -/
theorem real_qsp_poly_completion {d : ℕ} {f : Polynomial ℝ}
    (hfdeg : f.natDegree ≤ d) (hfpar : HasParity f d)
    (hfbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ 1) :
    ∃ g q : Polynomial ℝ,
      (∀ n, d + 1 ≤ n → g.coeff n = 0) ∧
      (∀ n, d ≤ n → q.coeff n = 0) ∧
      HasParity g d ∧
      HasParity q (d + 1) ∧
      g ^ 2 + (1 - Polynomial.X ^ 2) * q ^ 2 = 1 - f ^ 2 := by
  let h : Polynomial ℝ := 1 - f ^ 2
  have hh_par : HasParity h 0 := by
    refine hasParity_sub (hasParity_C 1) ?_
    rw [sq]
    exact hasParity_mod_eq (hasParity_mul hfpar hfpar) (by omega)
  have hh_deg : h.natDegree ≤ 2 * d := by
    refine le_trans (Polynomial.natDegree_sub_le 1 (f ^ 2)) (max_le (by simp) ?_)
    calc
      (f ^ 2).natDegree ≤ 2 * f.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 hfdeg
  let r : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (h.coeff (2 * k)) * Polynomial.X ^ k
  have hr_deg : r.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    dsimp only [r]
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hk_lt : k < d + 1 := Finset.mem_range.mp hk
    have hne : N ≠ k := by omega
    simp [hne]
  have hr_comp : r.comp (Polynomial.X ^ 2) = h := by
    ext n
    dsimp only [r]
    rw [Polynomial.sum_comp, coeff_finset_sum]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hodd : n % 2 = 1
    · rw [(hasParity_iff _ _).mp hh_par n (by omega)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : n ≠ 2 * k := by omega
      simp [hne]
    · set k : ℕ := n / 2
      have hnk : n = 2 * k := by omega
      by_cases hkd : k < d + 1
      · rw [Finset.sum_eq_single k]
        · simp [hnk]
        · intro j _ hjk
          have hne : n ≠ 2 * j := by omega
          simp [hne]
        · intro hk_not
          exact absurd (Finset.mem_range.mpr hkd) hk_not
      · have hgt : 2 * d < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh_deg hgt)]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < d + 1 := Finset.mem_range.mp hj
        have hne : n ≠ 2 * j := by omega
        simp [hne]
  have hr_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r.eval t := by
    intro t ht
    set x : ℝ := Real.sqrt t
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      have hx0 : 0 ≤ x := Real.sqrt_nonneg t
      have hx1 : x ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ht.2
      exact ⟨by linarith, hx1⟩
    have hx_sq : x ^ 2 = t := Real.sq_sqrt ht.1
    have hev : r.eval t = 1 - (f.eval x) ^ 2 := by
      calc
        r.eval t = r.eval (x ^ 2) := by rw [hx_sq]
        _ = (r.comp (Polynomial.X ^ 2)).eval x := by
            rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
        _ = h.eval x := by rw [hr_comp]
        _ = 1 - (f.eval x) ^ 2 := by simp [h]
    rw [hev]
    have hfx := abs_le.mp (hfbnd x hx_mem)
    nlinarith
  obtain ⟨g₀, q₀, hg₀d, hq₀d, hg₀p, hq₀p, hid₀⟩ :=
    nonneg_Icc_zero_one_sum_sq r.natDegree r rfl hr_nonneg
  rw [hr_comp] at hid₀
  by_cases hmod : r.natDegree % 2 = d % 2
  · refine ⟨g₀, q₀, ?_, ?_, hasParity_mod_eq hg₀p hmod, hasParity_mod_eq hq₀p (by omega), hid₀⟩
    · intro n hn; exact hg₀d n (by omega)
    · intro n hn; exact hq₀d n (by omega)
  · have hlt : r.natDegree + 1 ≤ d := by omega
    have hunit_id : (Polynomial.X : Polynomial ℝ) ^ 2 + (1 - Polynomial.X ^ 2) * 1 ^ 2 =
        (1 : Polynomial ℝ).comp (Polynomial.X ^ 2) := by simp
    have hXd : ∀ n, 1 + 1 ≤ n → (Polynomial.X : Polynomial ℝ).coeff n = 0 := by
      intro n hn
      rw [Polynomial.coeff_X]
      have hne : 1 ≠ n := by omega
      simp [hne]
    have h1d : ∀ n, 1 ≤ n → (1 : Polynomial ℝ).coeff n = 0 := by
      intro n hn
      rw [Polynomial.coeff_one]
      have hne : n ≠ 0 := by omega
      simp [hne]
    obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ :=
      sum_sq_mul hg₀d hq₀d hg₀p hq₀p (by rw [← hr_comp] at hid₀; exact hid₀)
        hXd h1d hasParity_X (hasParity_mod_eq (hasParity_C 1) (by omega)) hunit_id
    rw [mul_one, hr_comp] at hid
    refine ⟨g, q, ?_, ?_, hasParity_mod_eq hgp (by omega), hasParity_mod_eq hqp (by omega), hid⟩
    · intro n hn; exact hgd n (by omega)
    · intro n hn; exact hqd n (by omega)

/-- **QSP Real-Part Realization Theorem** (`main.tex:445-446`): for any real polynomial `f` of
degree `≤ d`, definite parity `d mod 2`, and `|f(x)| ≤ 1` on `[-1, 1]`, there exist QSP phase
angles `Φ : Fin (d + 1) → [-π, π)` such that `Re((qspUnitaryY d Φ x) 0 0) = f(x)` for all
`x ∈ [-1, 1]`. -/
theorem qsp_real_part_existence {d : ℕ} {f : Polynomial ℝ}
    (hfdeg : f.natDegree ≤ d) (hfpar : HasParity f d)
    (hfbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ 1) :
    ∃ Φ : Fin (d + 1) → ℝ,
      (∀ k, Φ k ∈ Set.Ico (-Real.pi) Real.pi) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, (qspUnitaryY d Φ x 0 0).re = f.eval x := by
  obtain ⟨g, q, hgd, hqd, hgp, hqp, hid⟩ := real_qsp_poly_completion hfdeg hfpar hfbnd
  let P : Polynomial ℂ := f.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * g.map (algebraMap ℝ ℂ)
  let Q : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
  have hPdeg : ∀ n, d + 1 ≤ n → P.coeff n = 0 := by
    intro n hn
    have hf0 : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, hf0,
      hgd n hn, map_zero, mul_zero, add_zero]
  have hQdeg : ∀ n, d ≤ n → Q.coeff n = 0 := by
    intro n hn
    simp only [Q, Polynomial.coeff_map, hqd n hn, map_zero]
  have hPpar : HasParity P d :=
    hasParity_add (hasParity_map _ hfpar) (hasParity_C_mul _ (hasParity_map _ hgp))
  have hQpar : HasParity Q (d + 1) := hasParity_map _ hqp
  have hmap_eval : ∀ (p : Polynomial ℝ) (x : ℝ),
      (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
    intro p x
    have h := Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := p) (x := x)
    simpa using h
  have hPval : ∀ x : ℝ,
      P.eval (x : ℂ) = ((f.eval x : ℝ) : ℂ) + Complex.I * ((g.eval x : ℝ) : ℂ) := by
    intro x
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hmap_eval]
  have hQval : ∀ x : ℝ, Q.eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
    intro x
    exact hmap_eval q x
  have hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1 := by
    intro x _
    rw [hPval x, hQval x, Complex.sq_norm, Complex.normSq_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, zero_add,
      Complex.mul_im, one_mul]
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hid
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X] at hev
    nlinarith
  obtain ⟨Φ, hΦ_mem, hΦ_eq⟩ := qsp_theorem_all d P Q hPdeg hQdeg hPpar hQpar hunit
  refine ⟨Φ, hΦ_mem, fun x hx ↦ ?_⟩
  rw [hΦ_eq x hx]
  simp [hPval x]

end RealPartCompletion

/-! ### Even/Odd Decomposition and Figure 2 Hadamard-Controlled LCU (`main.tex:443-466`) -/

section HadamardLcu

/-- Even component `f_even(x) := f(x) + f(-x)` in `f = (1/2) (f_even + f_odd)` (`main.tex:443`). -/
noncomputable def polyEvenDouble (f : Polynomial ℝ) : Polynomial ℝ :=
  f + f.comp (-Polynomial.X)

/-- Odd component `f_odd(x) := f(x) - f(-x)` in `f = (1/2) (f_even + f_odd)` (`main.tex:443`). -/
noncomputable def polyOddDouble (f : Polynomial ℝ) : Polynomial ℝ :=
  f - f.comp (-Polynomial.X)

/-- Normalized even part `(1/2) (f(x) + f(-x))` preserving the `[-1, 1]` infinity bound. -/
noncomputable def polyEvenPart (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 2 : ℝ) * polyEvenDouble f

/-- Normalized odd part `(1/2) (f(x) - f(-x))` preserving the `[-1, 1]` infinity bound. -/
noncomputable def polyOddPart (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 2 : ℝ) * polyOddDouble f

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (f : Polynomial R) (k : ℕ) :
    (f.comp (-Polynomial.X)).coeff k = (-1 : R) ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    have hneg : (-Polynomial.X : Polynomial R) ^ n =
        Polynomial.C ((-1 : R) ^ n) * Polynomial.X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
    rw [Polynomial.monomial_comp, hneg, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkn : n = k
    · subst hkn; simp [mul_comm]
    · have hnk : k ≠ n := Ne.symm hkn
      simp [hnk]

/-- Even/odd polynomial decomposition (`main.tex:443`):
1. `f = (1/2) (polyEvenDouble f + polyOddDouble f)` and `f = polyEvenPart f + polyOddPart f`;
2. `polyEvenPart f` is even (`HasParity _ 0`) and `polyOddPart f` is odd (`HasParity _ 1`);
3. Both parts have degree `≤ f.natDegree`;
4. If `|f(x)| ≤ 1` on `[-1, 1]`, then `|polyEvenPart f (x)| ≤ 1` and `|polyOddPart f (x)| ≤ 1`
   on `[-1, 1]`. -/
theorem poly_even_odd_decomp (f : Polynomial ℝ) :
    f = Polynomial.C (1 / 2 : ℝ) * (polyEvenDouble f + polyOddDouble f) ∧
    f = polyEvenPart f + polyOddPart f ∧
    HasParity (polyEvenPart f) 0 ∧
    HasParity (polyOddPart f) 1 ∧
    (polyEvenPart f).natDegree ≤ f.natDegree ∧
    (polyOddPart f).natDegree ≤ f.natDegree ∧
    ((∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ 1) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(polyEvenPart f).eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(polyOddPart f).eval x| ≤ 1)) := by
  have h1 : f = Polynomial.C (1 / 2 : ℝ) * (polyEvenDouble f + polyOddDouble f) := by
    simp only [polyEvenDouble, polyOddDouble]
    have h2 : Polynomial.C (1 / 2 : ℝ) * (2 : Polynomial ℝ) = 1 := by
      rw [← map_ofNat (Polynomial.C (R := ℝ)) 2, ← Polynomial.C_mul]; norm_num
    linear_combination -f * h2
  have h2 : f = polyEvenPart f + polyOddPart f := by
    rw [polyEvenPart, polyOddPart, ← mul_add, ← h1]
  have hpe : HasParity (polyEvenPart f) 0 := by
    rw [hasParity_iff]
    intro n hn
    simp only [polyEvenPart, polyEvenDouble, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      coeff_comp_neg_X]
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    rw [Odd.neg_one_pow hodd]
    ring
  have hpo : HasParity (polyOddPart f) 1 := by
    rw [hasParity_iff]
    intro n hn
    simp only [polyOddPart, polyOddDouble, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      coeff_comp_neg_X]
    have heven : Even n := Nat.even_iff.mpr (by omega)
    rw [Even.neg_one_pow heven]
    ring
  have hde : (polyEvenPart f).natDegree ≤ f.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [polyEvenPart, polyEvenDouble, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      coeff_comp_neg_X, Polynomial.coeff_eq_zero_of_natDegree_lt hN, mul_zero, add_zero]
  have hdo : (polyOddPart f).natDegree ≤ f.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [polyOddPart, polyOddDouble, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      coeff_comp_neg_X, Polynomial.coeff_eq_zero_of_natDegree_lt hN, mul_zero, sub_zero]
  refine ⟨h1, h2, hpe, hpo, hde, hdo, fun hbnd ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hev : (polyEvenPart f).eval x = (1 / 2 : ℝ) * (f.eval x + f.eval (-x)) := by
      simp [polyEvenPart, polyEvenDouble, Polynomial.eval_comp]
    rw [hev, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri := abs_add_le (f.eval x) (f.eval (-x))
    linarith [hbnd x hx, hbnd (-x) hnx]
  · intro x hx
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hev : (polyOddPart f).eval x = (1 / 2 : ℝ) * (f.eval x - f.eval (-x)) := by
      simp [polyOddPart, polyOddDouble, Polynomial.eval_comp]
    rw [hev, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri := abs_sub (f.eval x) (f.eval (-x))
    linarith [hbnd x hx, hbnd (-x) hnx]

/-- The Hadamard gate `hadamard2` is Hermitian. -/
theorem hadamard2_isHermitian : hadamard2.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hadamard2_apply, RCLike.star_def, map_mul]
  fin_cases i <;> fin_cases j <;> simp

/-- The Hadamard gate is self-inverse: `H * H = I`. -/
theorem hadamard2_mul_self : hadamard2 * hadamard2 = 1 := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hc : (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast hr
    simpa using hc
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamard2_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j
  · simp; linear_combination 2 * hsq
  · simp
  · simp
  · simp; linear_combination 2 * hsq

/-- The Hadamard gate is unitary. -/
theorem hadamard2_mem_unitaryGroup : hadamard2 ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  hadamard2_isHermitian.mem_unitaryGroup_of_mul_self hadamard2_mul_self

/-- `controlledPair U₀ U₁` is unitary whenever `U₀` and `U₁` are unitary. -/
theorem controlledPair_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U₀ U₁ : Matrix n n ℂ} (h0 : U₀ ∈ Matrix.unitaryGroup n ℂ)
    (h1 : U₁ ∈ Matrix.unitaryGroup n ℂ) :
    controlledPair U₀ U₁ ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at h0 h1 ⊢
  ext ⟨a, r⟩ ⟨b, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, star_eq_conjTranspose,
    Matrix.conjTranspose_apply, controlledPair_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      fin_cases a
      · have h := congrArg (fun M : Matrix n n ℂ ↦ M r c) h0
        simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] using h
      · have h := congrArg (fun M : Matrix n n ℂ ↦ M r c) h1
        simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] using h
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  · intro k _ hka
    simp [Ne.symm hka]
  · simp

/-- The Figure 2 Hadamard-controlled LCU circuit `hadamardLcu U₀ U₁` is unitary whenever `U₀` and
`U₁` are unitary (`main.tex:451-466`). -/
theorem hadamardLcu_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U₀ U₁ : Matrix n n ℂ} (h0 : U₀ ∈ Matrix.unitaryGroup n ℂ)
    (h1 : U₁ ∈ Matrix.unitaryGroup n ℂ) :
    hadamardLcu U₀ U₁ ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
  have hHI : hadamard2 ⊗ₖ (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      hadamard2_isHermitian.eq, hadamard2_mul_self, Matrix.one_kronecker_one]
  rw [hadamardLcu_eq]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hHI (controlledPair_mem_unitaryGroup h0 h1)) hHI

/-- **Figure 2 Hadamard-Controlled LCU Block-Encoding Theorem** (`main.tex:451-466`):
post-selecting the control ancilla on `|0⟩` after applying `hadamardLcu U₀ U₁` to `|0⟩ ⊗ |φ⟩`
implements `(1 / 2) (U₀ + U₁) |φ⟩`. -/
theorem hadamardLcu_block_encoding {n : Type*} [Fintype n] [DecidableEq n]
    (U₀ U₁ : Matrix n n ℂ) (φ : EuclideanSpace ℂ n) :
    Cslib.Quantum.condState (0 : Fin 2)
        (Matrix.toEuclideanCLM (n := Fin 2 × n) (𝕜 := ℂ) (hadamardLcu U₀ U₁)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) φ)) =
      ((1 / 2 : ℝ) : ℂ) •
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U₀ φ +
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U₁ φ) := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    exact_mod_cast hr
  have hentry : ∀ r c : n,
      hadamardLcu U₀ U₁ (0, r) (0, c) = ((1 / 2 : ℝ) : ℂ) * (U₀ r c + U₁ r c) := by
    intro r c
    rw [hadamardLcu_eq]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, hadamard2_apply, controlledPair_apply]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_ite_eq', Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ite_false,
      Finset.sum_const_zero, add_zero, zero_add]
    calc
      ((Real.sqrt 2)⁻¹ : ℂ) * U₀ r c * ((Real.sqrt 2)⁻¹ : ℂ) +
          ((Real.sqrt 2)⁻¹ : ℂ) * U₁ r c * ((Real.sqrt 2)⁻¹ : ℂ)
        = (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) * (U₀ r c + U₁ r c) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * (U₀ r c + U₁ r c) := by rw [hsq]
  ext r
  rw [Cslib.Quantum.condState_apply, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.ket_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    one_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, hentry, mul_add, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, WithLp.ofLp_smul, WithLp.ofLp_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM]

/-- Entrywise conjugation of a unitary matrix stays unitary. -/
theorem map_conj_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  have h := congrArg (fun M : Matrix n n ℂ ↦ star (M i j)) hU
  simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, RCLike.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, apply_ite (starRingEnd ℂ), map_one, map_zero] at h
  simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.map_apply,
    RCLike.star_def, Matrix.one_apply] using h

/-- **Figure 2 Real-Part Extraction Circuit** (`main.tex:451-466`): applying `hadamardLcu` to
`(U_Φ(x), U_Φ(x)*)` produces a unitary whose `(|0⟩|0⟩, |0⟩|0⟩)` matrix element equals
`(1/2) (P(x) + P*(x)) = Re(P(x))`. -/
theorem qsp_real_part_hadamardLcu (d : ℕ) (Φ : Fin (d + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    hadamardLcu (qspUnitaryY d Φ x) ((qspUnitaryY d Φ x).map (starRingEnd ℂ)) ∈
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
    inner ℂ (Cslib.Quantum.ket (0 : Fin 2))
        (Cslib.Quantum.condState (0 : Fin 2)
          (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)
            (hadamardLcu (qspUnitaryY d Φ x) ((qspUnitaryY d Φ x).map (starRingEnd ℂ)))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2))
              (Cslib.Quantum.ket (0 : Fin 2))))) =
      (((qspUnitaryY d Φ x 0 0).re : ℝ) : ℂ) := by
  have hU := qspUnitaryY_mem_unitaryGroup d Φ hx
  refine ⟨hadamardLcu_mem_unitaryGroup hU (map_conj_mem_unitaryGroup hU), ?_⟩
  rw [hadamardLcu_block_encoding, inner_smul_right, inner_add_right]
  have hket_mat : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      inner ℂ (Cslib.Quantum.ket (0 : Fin 2))
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M (Cslib.Quantum.ket (0 : Fin 2))) =
      M 0 0 := by
    intro M
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp [dotProduct, Matrix.mulVec, Cslib.Quantum.ket_apply]
  rw [hket_mat, hket_mat, Matrix.map_apply]
  have hre : (qspUnitaryY d Φ x 0 0 + (starRingEnd ℂ) (qspUnitaryY d Φ x 0 0)) =
      2 * ((qspUnitaryY d Φ x 0 0).re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hre]
  push_cast
  ring

/-- **Figure 2 Even + Odd Combination Circuit** (`main.tex:453`): applying `hadamardLcu` to
block encodings `U_even`, `U_odd` of `A_even`, `A_odd` yields a unitary block-encoding
`(1 / 2) (A_even + A_odd)`. -/
theorem hadamardLcu_combine_even_odd {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    {U_even U_odd : Matrix (ι × n) (ι × n) ℂ}
    (hUe : U_even ∈ Matrix.unitaryGroup (ι × n) ℂ)
    (hUo : U_odd ∈ Matrix.unitaryGroup (ι × n) ℂ)
    (a₀ : ι) (A_even A_odd : Matrix n n ℂ)
    (hbe : ∀ φ : EuclideanSpace ℂ n,
      Cslib.Quantum.condState a₀
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U_even
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ)) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A_even φ)
    (hbo : ∀ φ : EuclideanSpace ℂ n,
      Cslib.Quantum.condState a₀
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U_odd
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ)) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A_odd φ) :
    hadamardLcu U_even U_odd ∈ Matrix.unitaryGroup (Fin 2 × (ι × n)) ℂ ∧
    ∀ φ : EuclideanSpace ℂ n,
      Cslib.Quantum.condState a₀
          (Cslib.Quantum.condState (0 : Fin 2)
            (Matrix.toEuclideanCLM (n := Fin 2 × (ι × n)) (𝕜 := ℂ) (hadamardLcu U_even U_odd)
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2))
                (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ)))) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (((1 / 2 : ℝ) : ℂ) • (A_even + A_odd)) φ := by
  refine ⟨hadamardLcu_mem_unitaryGroup hUe hUo, fun φ ↦ ?_⟩
  rw [hadamardLcu_block_encoding]
  ext r
  simp only [Cslib.Quantum.condState_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, map_smul, map_add, smul_apply, add_apply]
  have he := congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp r) (hbe φ)
  have ho := congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp r) (hbo φ)
  simp only [Cslib.Quantum.condState_apply] at he ho
  rw [he, ho]

end HadamardLcu

/-! ### Full-Space Hamiltonian Polynomial Block-Encoding (`main.tex:442-466`, `main.tex:535`) -/

section SpectralLifting

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral functional calculus for Hermitian matrices: evaluating a real polynomial `f` at a
Hermitian matrix `H` equals `V * diag(f(λ_k)) * Vᴴ`. -/
theorem isHermitian_aeval_eq_spectral {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (f : Polynomial ℝ) :
    Polynomial.aeval H (f.map (algebraMap ℝ ℂ)) =
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun k ↦ ((f.eval (hH.eigenvalues k) : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hVVh : V * Vᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [V, star_eq_conjTranspose] using h
  have hVhV : Vᴴ * V = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [V, star_eq_conjTranspose] using h
  have hspec : H = V * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * Vᴴ := by
    simpa [V, Function.comp_def, star_eq_conjTranspose] using hH.spectral_theorem
  have hpow : ∀ m : ℕ, H ^ m =
      V * Matrix.diagonal (fun k ↦ ((hH.eigenvalues k : ℂ) ^ m)) * Vᴴ := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      have hd1 : Matrix.diagonal (fun _ : n ↦ (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [hd1, Matrix.mul_one, hVVh]
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hspec]
      calc
        V * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) ^ m) * Vᴴ *
            (V * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * Vᴴ)
          = V * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) ^ m) * (Vᴴ * V) *
              Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) ^ m) *
              Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ))) * Vᴴ := by
            rw [hVhV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) ^ (m + 1)) * Vᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            rfl
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, hp, hq]
    have hdiag : Matrix.diagonal (fun k ↦ (((p + q).eval (hH.eigenvalues k) : ℝ) : ℂ)) =
        Matrix.diagonal (fun k ↦ ((p.eval (hH.eigenvalues k) : ℝ) : ℂ)) +
          Matrix.diagonal (fun k ↦ ((q.eval (hH.eigenvalues k) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Polynomial.eval_add]
      · simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  | monomial m a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, hpow m]
    have hdiag :
        Matrix.diagonal
            (fun k ↦ (((Polynomial.monomial m a).eval (hH.eigenvalues k) : ℝ) : ℂ)) =
        (a : ℂ) • Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) ^ m) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Polynomial.eval_monomial]
      · simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    simp [Algebra.algebraMap_eq_smul_one]

/-- **Full-Space QSP Hamiltonian Block-Encoding Theorem** (`main.tex:442-466`, `main.tex:535`):
for any Hermitian matrix `H` with eigenvalues in `[-1, 1]` and any real polynomial `f` with
`|f(x)| ≤ 1` on `[-1, 1]`, there exists a unitary `U` on `Fin 2 × n` that block-encodes `f(H)`
in the `|0⟩`-ancilla subspace:
`condState 0 (U (|0⟩ ⊗ |ψ⟩)) = f(H) |ψ⟩` for every system state `|ψ⟩`. -/
theorem qsp_hamiltonian_block_encoding {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hspec : ∀ k, hH.eigenvalues k ∈ Set.Icc (-1 : ℝ) 1)
    {f : Polynomial ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ 1) :
    ∃ U : Matrix (Fin 2 × n) (Fin 2 × n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ ∧
      ∀ ψ : EuclideanSpace ℂ n,
        Cslib.Quantum.condState (0 : Fin 2)
            (Matrix.toEuclideanCLM (n := Fin 2 × n) (𝕜 := ℂ) U
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) ψ)) =
          polyKrylovState H ψ (f.map (algebraMap ℝ ℂ)) := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let D : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then qspSignalY (f.eval (hH.eigenvalues p.2)) p.1 q.1 else 0
  let IV : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V
  let U : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := IV * D * IVᴴ
  have hIV_unit : IV ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    dsimp [IV]
    rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hV : V * Vᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      simpa [V, star_eq_conjTranspose] using h
    rw [hV, Matrix.one_kronecker_one]
  have hD_unit : D ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨a, r⟩ ⟨b, c⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, D, Matrix.of_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      have hunit_r : qspSignalY (f.eval (hH.eigenvalues r)) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
        qspSignalY_mem_unitaryGroup (abs_le.mp (hf (hH.eigenvalues r) (hspec r)))
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b)
        (Matrix.mem_unitaryGroup_iff.mp hunit_r)
      simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hmul
      have hsum : (∑ x : Fin 2, ∑ y : n,
          (if r = y then qspSignalY (f.eval (hH.eigenvalues r)) a x else 0) *
            star (if r = y then qspSignalY (f.eval (hH.eigenvalues r)) b x else 0)) =
          ∑ x : Fin 2, qspSignalY (f.eval (hH.eigenvalues r)) a x *
            star (qspSignalY (f.eval (hH.eigenvalues r)) b x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro y _ hyr; simp [Ne.symm hyr]
        · simp
      rw [hsum, hmul]
      simp
    · have hne_pair : (a, r) ≠ (b, c) := fun h ↦ hrc (congrArg Prod.snd h)
      simp only [hne_pair, ite_false]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hry : r = y
      · subst hry; simp [Ne.symm hrc]
      · simp [hry]
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
    have hIVh : IVᴴ ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hIV_unit
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hIV_unit hD_unit) hIVh
  refine ⟨U, hU_unit, fun ψ ↦ ?_⟩
  have hIVD : ∀ (r : n) (a : Fin 2) (k : n),
      (IV * D) (0, r) (a, k) = V r k * qspSignalY (f.eval (hH.eigenvalues k)) 0 a := by
    intro r a k
    dsimp only [IV, D]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single k]
      · simp [Matrix.kroneckerMap_apply]
      · intro j _ hjk; simp [hjk]
      · simp
    · intro b _ hb0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hb0]
    · simp
  have hblock : ∀ r c : n, U (0, r) (0, c) = Polynomial.aeval H (f.map (algebraMap ℝ ℂ)) r c := by
    intro r c
    rw [isHermitian_aeval_eq_spectral hH f]
    dsimp only [U]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIVh_eq : IVᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Vᴴ := by
      dsimp only [IV]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hIVh_eq]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hIVD r 0 k]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, qspSignalY_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, V]
    · intro a _ ha0
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, ha0]
    · simp
  ext r
  rw [Cslib.Quantum.condState_apply, polyKrylovState_eq_aeval_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.ket_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    one_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hblock r c]

end SpectralLifting

end Papers.arxiv_2501_05286

end
