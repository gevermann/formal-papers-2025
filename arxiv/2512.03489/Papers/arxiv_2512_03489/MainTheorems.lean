module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_03489.BaseCaseBridge
public import Papers.arxiv_2512_03489.DyadicInduction
public import Papers.arxiv_2512_03489.PoissonGross

/-!
# Optimal Log–Sobolev Inequalities and Hypercontractivity Along Dyadic Cyclic Towers

This module assembles the headline results of Gan Yao, *Optimal Hypercontractivity and
Log--Sobolev inequalities on Cyclic Groups $\mathbb{Z}_{m\cdot 2^k}$* (`arXiv:2512.03489v1`),
inside `namespace Papers.«arxiv-2512.03489»` under standard Lean axioms:

1. **Sharp Log–Sobolev inequalities with optimal constant `2`** along both dyadic towers
   `n = 3 * 2 ^ k` (`1 ≤ k`) and `n = 2 ^ k` (`1 ≤ k`), proved in vector-entropy, complex
   Fourier-multiplier, and real `ProbabilityTheory.l2Inner` formulations, together with
   optimality of the constant `2` for every cyclic group of order `n ≥ 2`.
2. **Optimal hypercontractivity of the Poisson-like semigroup** along `n = 3 * 2 ^ k` and
   `n = 2 ^ k` (`1 ≤ k`): for every `1 < p ≤ q < ∞` and `t : ℝ`, `(P_t)` contracts
   $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ into $L^q(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ if and only if
   `t ≥ (1 / 2) * Real.log ((q - 1) / (p - 1))`.

## Main declarations

- `vecEntropy_le_wordLength_three_mul_two_pow`, `vecEntropy_le_wordLength_two_pow`,
  `vecEntropy_le_wordLength_dyadic_tower`: vector-entropy `2`-LSI along `3 * 2 ^ k` and `2 ^ k`.
- `lsi_three_mul_two_pow`, `lsi_two_pow`, `lsi_dyadic_tower`, `lsi_three_mul_two_pow_real`,
  `lsi_two_pow_real`, `lsi_dyadic_tower_real`: $L^2_+(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ Log–Sobolev
  inequalities with constant `2`.
- `two_le_of_lsi_wordLength`: optimality of the Log–Sobolev constant `2` for every `n ≥ 2`.
- `hypercontractivity_three_mul_two_pow_iff`, `hypercontractivity_two_pow_iff`,
  `hypercontractivity_dyadic_tower_iff`, `hypercontractivity_dyadic_tower_sum_iff`,
  `hypercontractivity_real_three_mul_two_pow_iff`, `hypercontractivity_real_two_pow_iff`,
  `hypercontractivity_real_dyadic_tower_iff`: optimal hypercontractivity equivalence along the
  dyadic towers `3 * 2 ^ k` and `2 ^ k` (`1 ≤ k`).
- `exists_dyadic_tower_hypercontractivity_witness`: concrete non-vacuity and sharpness check on
  `ZMod 12` (`n = 3 * 2 ^ 2`) at `p = 2`, `q = 4`.

## Source correspondence

- `\label{Thm: Log Sobolev inequality n=6 times 2^k and n=8 times 2^k}` (`arXiv:2512.03489v1`,
  lines 101–106 and proof lines 999–1054): `lsi_three_mul_two_pow`, `lsi_two_pow`,
  `lsi_dyadic_tower`, `lsi_three_mul_two_pow_real`, `lsi_two_pow_real`, `lsi_dyadic_tower_real`,
  `two_le_of_lsi_wordLength`.
- `\label{Thm: Hypercontractivity on tower of n}` (`arXiv:2512.03489v1`, lines 89–95):
  `hypercontractivity_three_mul_two_pow_iff`, `hypercontractivity_two_pow_iff`,
  `hypercontractivity_dyadic_tower_iff`, `hypercontractivity_dyadic_tower_sum_iff`,
  `hypercontractivity_real_three_mul_two_pow_iff`, `hypercontractivity_real_two_pow_iff`,
  `hypercontractivity_real_dyadic_tower_iff`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2512_03489

/-! ### 1. Sharp Log–Sobolev inequalities along `n = 3 · 2^k` and `n = 2^k` -/

section DyadicTowerLSI

private lemma vecEntropy_le_wordLength_cast {a b : ℕ} [NeZero a] [NeZero b] (hab : a = b)
    (ha : ∀ lam : ZMod a → ℝ, (∀ j, 0 ≤ lam j) →
      vecEntropy a lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength a) *ᵥ lam))) :
    ∀ lam : ZMod b → ℝ, (∀ j, 0 ≤ lam j) →
      vecEntropy b lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength b) *ᵥ lam)) := by
  subst hab
  exact ha

private lemma vecEntropy_le_evenInducedGamma_six (lam : ZMod 6 → ℝ) (hlam : ∀ j, 0 ≤ lam j) :
    vecEntropy 6 lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (evenInducedGamma 6) *ᵥ lam)) :=
  (vecEntropy_le_phi6 lam hlam).trans
    (mul_le_mul_of_nonneg_left (dirichletMatrixReal_mono_weight phi6_le_evenInducedGamma_six lam)
      (by norm_num))

private lemma vecEntropy_le_evenInducedGamma_eight (lam : ZMod 8 → ℝ) (hlam : ∀ j, 0 ≤ lam j) :
    vecEntropy 8 lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (evenInducedGamma 8) *ᵥ lam)) :=
  vecEntropy_two_mul_le_of_lsi (n := 4) (by decide)
    hasGammaPairCond_phi4_evenInducedGamma_eight
    hasQuadComparisonIneq_phi4_evenInducedGamma_eight vecEntropy_le_phi4 lam hlam

/-- Vector-entropy Log–Sobolev inequality with constant `2` for `wordLength (3 * 2 ^ k)` (`1 ≤ k`).
-/
theorem vecEntropy_le_wordLength_three_mul_two_pow {k : ℕ} (hk : 1 ≤ k)
    (lam : ZMod (3 * 2 ^ k) → ℝ) (hlam : ∀ j, 0 ≤ lam j) :
    vecEntropy (3 * 2 ^ k) lam ≤
      2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength (3 * 2 ^ k)) *ᵥ lam)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h6m : ∀ u : ZMod (6 * 2 ^ m) → ℝ, (∀ j, 0 ≤ u j) →
      vecEntropy (6 * 2 ^ m) u ≤
        2 * (u ⬝ᵥ (dirichletMatrixReal (wordLength (6 * 2 ^ m)) *ᵥ u)) := fun u hu ↦
    (vecEntropy_le_evenInducedGamma_mul_two_pow (n₀ := 6) (by decide) (by decide)
      vecEntropy_le_evenInducedGamma_six m u hu).trans
      (mul_le_mul_of_nonneg_left
        (dirichletMatrixReal_mono_weight (evenInducedGamma_le_wordLength (n := 6 * 2 ^ m)) u)
        (by norm_num))
  exact vecEntropy_le_wordLength_cast (by ring : 6 * 2 ^ m = 3 * 2 ^ (m + 1)) h6m lam hlam

/-- Vector-entropy Log–Sobolev inequality with constant `2` for `wordLength (2 ^ k)` (`1 ≤ k`). -/
theorem vecEntropy_le_wordLength_two_pow {k : ℕ} (hk : 1 ≤ k)
    (lam : ZMod (2 ^ k) → ℝ) (hlam : ∀ j, 0 ≤ lam j) :
    vecEntropy (2 ^ k) lam ≤
      2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength (2 ^ k)) *ᵥ lam)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact vecEntropy_le_wordLength_cast (by decide : 2 = 2 ^ 1)
      vecEntropy_le_wordLength_two lam hlam
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
    · exact vecEntropy_le_wordLength_cast (by decide : 4 = 2 ^ 2)
        vecEntropy_le_wordLength_four lam hlam
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hk3)
      have h8m : ∀ u : ZMod (8 * 2 ^ m) → ℝ, (∀ j, 0 ≤ u j) →
          vecEntropy (8 * 2 ^ m) u ≤
            2 * (u ⬝ᵥ (dirichletMatrixReal (wordLength (8 * 2 ^ m)) *ᵥ u)) := fun u hu ↦
        (vecEntropy_le_evenInducedGamma_mul_two_pow (n₀ := 8) (by decide) (by decide)
          vecEntropy_le_evenInducedGamma_eight m u hu).trans
          (mul_le_mul_of_nonneg_left
            (dirichletMatrixReal_mono_weight
              (evenInducedGamma_le_wordLength (n := 8 * 2 ^ m)) u)
            (by norm_num))
      exact vecEntropy_le_wordLength_cast (by ring : 8 * 2 ^ m = 2 ^ (m + 3)) h8m lam hlam

/-- Unified vector-entropy Log–Sobolev inequality with constant `2` for `n = 3 * 2 ^ k` or
`n = 2 ^ k` with `1 ≤ k`. -/
theorem vecEntropy_le_wordLength_dyadic_tower {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : n = 3 * 2 ^ k ∨ n = 2 ^ k) (lam : ZMod n → ℝ) (hlam : ∀ j, 0 ≤ lam j) :
    vecEntropy n lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam)) := by
  rcases hn with rfl | rfl
  · exact vecEntropy_le_wordLength_three_mul_two_pow hk lam hlam
  · exact vecEntropy_le_wordLength_two_pow hk lam hlam

/-- Cyclic Log–Sobolev inequality with constant `2` on `ZMod (3 * 2 ^ k)` (`1 ≤ k`) in complex
Fourier-multiplier inner-product form. -/
theorem lsi_three_mul_two_pow {k : ℕ} (hk : 1 ≤ k) (f : ZMod (3 * 2 ^ k) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ((3 * 2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 * 2 ^ k), f x ^ 2 * Real.log (f x ^ 2) -
        (((3 * 2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 * 2 ^ k), f x ^ 2) *
          Real.log (((3 * 2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 * 2 ^ k), f x ^ 2) ≤
      2 * (∑ x : ZMod (3 * 2 ^ k), ((3 * 2 ^ k : ℕ) : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier (wordLength (3 * 2 ^ k)) (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le (wordLength (3 * 2 ^ k))).mpr (fun lam hlam ↦ ?_) f hf
  rw [show (fun j ↦ (lam j : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_wordLength_three_mul_two_pow hk lam hlam

/-- Cyclic Log–Sobolev inequality with constant `2` on `ZMod (2 ^ k)` (`1 ≤ k`) in complex
Fourier-multiplier inner-product form. -/
theorem lsi_two_pow {k : ℕ} (hk : 1 ≤ k) (f : ZMod (2 ^ k) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (2 ^ k), f x ^ 2 * Real.log (f x ^ 2) -
        (((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (2 ^ k), f x ^ 2) *
          Real.log (((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (2 ^ k), f x ^ 2) ≤
      2 * (∑ x : ZMod (2 ^ k), ((2 ^ k : ℕ) : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier (wordLength (2 ^ k)) (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le (wordLength (2 ^ k))).mpr (fun lam hlam ↦ ?_) f hf
  rw [show (fun j ↦ (lam j : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_wordLength_two_pow hk lam hlam

/-- **Sharp cyclic Log–Sobolev inequality along the dyadic towers `n = 3 * 2 ^ k` and `n = 2 ^ k`
(`1 ≤ k`)** in complex Fourier-multiplier inner-product form. -/
theorem lsi_dyadic_tower {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : n = 3 * 2 ^ k ∨ n = 2 ^ k)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (n : ℝ)⁻¹ * ∑ x : ZMod n, f x ^ 2 * Real.log (f x ^ 2) -
        ((n : ℝ)⁻¹ * ∑ x : ZMod n, f x ^ 2) *
          Real.log ((n : ℝ)⁻¹ * ∑ x : ZMod n, f x ^ 2) ≤
      2 * (∑ x : ZMod n, (n : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier (wordLength n) (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le (wordLength n)).mpr (fun lam hlam ↦ ?_) f hf
  rw [show (fun j ↦ (lam j : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_wordLength_dyadic_tower hk hn lam hlam

/-- Real `ProbabilityTheory.l2Inner` formulation of `lsi_three_mul_two_pow` (`1 ≤ k`). -/
theorem lsi_three_mul_two_pow_real {k : ℕ} (hk : 1 ≤ k) (f : ZMod (3 * 2 ^ k) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ((3 * 2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 * 2 ^ k), f x ^ 2 * Real.log (f x ^ 2) -
        (((3 * 2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 * 2 ^ k), f x ^ 2) *
          Real.log (((3 * 2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 * 2 ^ k), f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (uniformDist (3 * 2 ^ k)) f
        (fun x ↦ (fourierMultiplier (wordLength (3 * 2 ^ k)) (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real (wordLength (3 * 2 ^ k))).mpr
    (vecEntropy_le_wordLength_three_mul_two_pow hk) f hf

/-- Real `ProbabilityTheory.l2Inner` formulation of `lsi_two_pow` (`1 ≤ k`). -/
theorem lsi_two_pow_real {k : ℕ} (hk : 1 ≤ k) (f : ZMod (2 ^ k) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (2 ^ k), f x ^ 2 * Real.log (f x ^ 2) -
        (((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (2 ^ k), f x ^ 2) *
          Real.log (((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (2 ^ k), f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (uniformDist (2 ^ k)) f
        (fun x ↦ (fourierMultiplier (wordLength (2 ^ k)) (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real (wordLength (2 ^ k))).mpr
    (vecEntropy_le_wordLength_two_pow hk) f hf

/-- Real `ProbabilityTheory.l2Inner` formulation of `lsi_dyadic_tower` along `n = 3 * 2 ^ k` and
`n = 2 ^ k` (`1 ≤ k`). -/
theorem lsi_dyadic_tower_real {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : n = 3 * 2 ^ k ∨ n = 2 ^ k)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (n : ℝ)⁻¹ * ∑ x : ZMod n, f x ^ 2 * Real.log (f x ^ 2) -
        ((n : ℝ)⁻¹ * ∑ x : ZMod n, f x ^ 2) *
          Real.log ((n : ℝ)⁻¹ * ∑ x : ZMod n, f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (uniformDist n) f
        (fun x ↦ (fourierMultiplier (wordLength n) (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real (wordLength n)).mpr
    (vecEntropy_le_wordLength_dyadic_tower hk hn) f hf

/-- **Optimality of the Log–Sobolev constant `2`**: on every cyclic group `ZMod n` with `2 ≤ n`,
any constant `C : ℝ` for which the `C`-Log–Sobolev inequality holds for `wordLength n` satisfies
`2 ≤ C`. -/
theorem two_le_of_lsi_wordLength {n : ℕ} [NeZero n] (hn : 2 ≤ n) {C : ℝ}
    (hlsi : ∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ C * (lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam))) :
    2 ≤ C := by
  by_cases hC : 0 < C
  · have hhyp := hypercontractivity_real_of_lsi hC hlsi (p := 2) (q := 3)
      (t := (C / 4) * Real.log ((3 - 1) / (2 - 1))) one_lt_two (by norm_num) le_rfl
    have htime := le_time_of_hypercontractivity_real hn one_lt_two (by norm_num : (2 : ℝ) ≤ 3) hhyp
    have hlog2 : 0 < Real.log ((3 - 1) / (2 - 1 : ℝ)) := by
      norm_num
      exact Real.log_pos one_lt_two
    nlinarith
  · exfalso
    have hC_le : C ≤ 0 := not_lt.mp hC
    let lam : ZMod n → ℝ := fun k ↦ if k = 0 then 1 else 0
    have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ by dsimp [lam]; split_ifs <;> norm_num
    have hsum_sq : ∑ k : ZMod n, lam k ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : ZMod n)]
      · simp [lam]
      · intro k _ hk; simp [lam, hk]
      · intro h0; exact absurd (Finset.mem_univ (0 : ZMod n)) h0
    have hsum_log : ∑ k : ZMod n, lam k ^ 2 * Real.log (lam k ^ 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by dsimp [lam]; split_ifs <;> simp
    have hent_pos : 0 < vecEntropy n lam := by
      rw [vecEntropy_eq_of_sum_sq_eq_one hsum_sq, hsum_log, mul_zero, zero_add]
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact mul_pos (inv_pos.mpr (by linarith)) (Real.log_pos hn1)
    have hquad_nn : 0 ≤ lam ⬝ᵥ (dirichletMatrixReal (wordLength n) *ᵥ lam) := by
      rw [← dotProduct_dirichletMatrixReal_eq]
      exact dirichletQuad_nonneg wordLength_nonneg lam
    have hle := hlsi lam hlam_nn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hC_le hquad_nn]

end DyadicTowerLSI

/-! ### 2. Optimal hypercontractivity along `n = 3 · 2^k` and `n = 2^k` -/

section DyadicTowerHypercontractivity

private lemma two_le_of_dyadic_tower {n k : ℕ} (hk : 1 ≤ k) (hn : n = 3 * 2 ^ k ∨ n = 2 ^ k) :
    2 ≤ n := by
  have hpow : 2 ≤ 2 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := Nat.one_le_pow m 2 (by decide)
    rw [pow_succ]
    omega
  rcases hn with rfl | rfl <;> omega

/-- **Optimal hypercontractivity on `ZMod (3 * 2 ^ k)` (`1 ≤ k`, complex functions)**:
`poissonSemigroup t` contracts $L^p$ into $L^q$ (`1 < p ≤ q`) if and only if
`t ≥ (1 / 2) * log ((q - 1) / (p - 1))`. -/
theorem hypercontractivity_three_mul_two_pow_iff {k : ℕ} (hk : 1 ≤ k) {p q t : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod (3 * 2 ^ k) → ℂ,
      cyclicLpNorm (3 * 2 ^ k) q (poissonSemigroup t f) ≤ cyclicLpNorm (3 * 2 ^ k) p f) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  hypercontractivity_iff_le_time_of_lsi
    (two_le_of_dyadic_tower hk (Or.inl rfl))
    (vecEntropy_le_wordLength_three_mul_two_pow hk) hp hpq

/-- **Optimal hypercontractivity on `ZMod (2 ^ k)` (`1 ≤ k`, complex functions)**:
`poissonSemigroup t` contracts $L^p$ into $L^q$ (`1 < p ≤ q`) if and only if
`t ≥ (1 / 2) * log ((q - 1) / (p - 1))`. -/
theorem hypercontractivity_two_pow_iff {k : ℕ} (hk : 1 ≤ k) {p q t : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod (2 ^ k) → ℂ,
      cyclicLpNorm (2 ^ k) q (poissonSemigroup t f) ≤ cyclicLpNorm (2 ^ k) p f) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  hypercontractivity_iff_le_time_of_lsi
    (two_le_of_dyadic_tower hk (Or.inr rfl))
    (vecEntropy_le_wordLength_two_pow hk) hp hpq

/-- **Optimal hypercontractivity along the dyadic towers `n = 3 * 2 ^ k` and `n = 2 ^ k` (`1 ≤ k`,
complex `cyclicLpNorm` formulation)**. -/
theorem hypercontractivity_dyadic_tower_iff {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : n = 3 * 2 ^ k ∨ n = 2 ^ k) {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod n → ℂ, cyclicLpNorm n q (poissonSemigroup t f) ≤ cyclicLpNorm n p f) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  hypercontractivity_iff_le_time_of_lsi (two_le_of_dyadic_tower hk hn)
    (vecEntropy_le_wordLength_dyadic_tower hk hn) hp hpq

/-- **Optimal hypercontractivity along the dyadic towers `n = 3 * 2 ^ k` and `n = 2 ^ k` (`1 ≤ k`,
explicit normalized counting-measure $L^p$ sum formulation)**. -/
theorem hypercontractivity_dyadic_tower_sum_iff {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : n = 3 * 2 ^ k ∨ n = 2 ^ k) {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod n → ℂ,
      ((n : ℝ)⁻¹ * ∑ x : ZMod n, ‖poissonSemigroup t f x‖ ^ q) ^ (1 / q) ≤
        ((n : ℝ)⁻¹ * ∑ x : ZMod n, ‖f x‖ ^ p) ^ (1 / p)) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  rw [← hypercontractivity_dyadic_tower_iff hk hn hp hpq]
  exact forall_congr' fun f ↦ by rw [cyclicLpNorm_of_pos hq0, cyclicLpNorm_of_pos hp0]

/-- **Optimal hypercontractivity on `ZMod (3 * 2 ^ k)` (`1 ≤ k`, real
`ProbabilityTheory.weightedLpNorm` formulation)**. -/
theorem hypercontractivity_real_three_mul_two_pow_iff {k : ℕ} (hk : 1 ≤ k) {p q t : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod (3 * 2 ^ k) → ℝ,
      ProbabilityTheory.weightedLpNorm (uniformDist (3 * 2 ^ k)) (poissonSemigroupReal t f)
        (ENNReal.ofReal q) ≤
        ProbabilityTheory.weightedLpNorm (uniformDist (3 * 2 ^ k)) f (ENNReal.ofReal p)) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  hypercontractivity_real_iff_le_time_of_lsi
    (two_le_of_dyadic_tower hk (Or.inl rfl))
    (vecEntropy_le_wordLength_three_mul_two_pow hk) hp hpq

/-- **Optimal hypercontractivity on `ZMod (2 ^ k)` (`1 ≤ k`, real
`ProbabilityTheory.weightedLpNorm` formulation)**. -/
theorem hypercontractivity_real_two_pow_iff {k : ℕ} (hk : 1 ≤ k) {p q t : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod (2 ^ k) → ℝ,
      ProbabilityTheory.weightedLpNorm (uniformDist (2 ^ k)) (poissonSemigroupReal t f)
        (ENNReal.ofReal q) ≤
        ProbabilityTheory.weightedLpNorm (uniformDist (2 ^ k)) f (ENNReal.ofReal p)) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  hypercontractivity_real_iff_le_time_of_lsi
    (two_le_of_dyadic_tower hk (Or.inr rfl))
    (vecEntropy_le_wordLength_two_pow hk) hp hpq

/-- **Optimal hypercontractivity along the dyadic towers `n = 3 * 2 ^ k` and `n = 2 ^ k` (`1 ≤ k`,
real `ProbabilityTheory.weightedLpNorm` formulation)**. -/
theorem hypercontractivity_real_dyadic_tower_iff {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hn : n = 3 * 2 ^ k ∨ n = 2 ^ k) {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∀ f : ZMod n → ℝ,
      ProbabilityTheory.weightedLpNorm (uniformDist n) (poissonSemigroupReal t f)
        (ENNReal.ofReal q) ≤
        ProbabilityTheory.weightedLpNorm (uniformDist n) f (ENNReal.ofReal p)) ↔
      (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1)) ≤ t :=
  hypercontractivity_real_iff_le_time_of_lsi (two_le_of_dyadic_tower hk hn)
    (vecEntropy_le_wordLength_dyadic_tower hk hn) hp hpq

/-- Concrete intended-domain non-vacuity and sharpness check on `ZMod 12` (`n = 3 * 2 ^ 2`) at
exponents `p = 2`, `q = 4`: hypercontractivity holds at the optimal threshold
`t = (1 / 2) * Real.log 3` and fails strictly at `t = (1 / 4) * Real.log 3`. -/
theorem exists_dyadic_tower_hypercontractivity_witness :
    (∀ f : ZMod 12 → ℂ,
      cyclicLpNorm 12 4 (poissonSemigroup ((1 / 2 : ℝ) * Real.log 3) f) ≤
        cyclicLpNorm 12 2 f) ∧
    (∃ f : ZMod 12 → ℂ,
      cyclicLpNorm 12 2 f <
        cyclicLpNorm 12 4 (poissonSemigroup ((1 / 4 : ℝ) * Real.log 3) f)) := by
  have h12 : (12 : ℕ) = 3 * 2 ^ 2 ∨ (12 : ℕ) = 2 ^ 2 := Or.inl (by decide)
  have hratio : ((4 : ℝ) - 1) / ((2 : ℝ) - 1) = 3 := by norm_num
  constructor
  · exact (hypercontractivity_dyadic_tower_iff (n := 12) (k := 2) (by decide) h12
      one_lt_two (by norm_num)).mpr (by rw [hratio])
  · by_contra! hle
    have ht := (hypercontractivity_dyadic_tower_iff (n := 12) (k := 2) (by decide) h12
      one_lt_two (by norm_num)).mp hle
    rw [hratio] at ht
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith

end DyadicTowerHypercontractivity

end Papers.arxiv_2512_03489
