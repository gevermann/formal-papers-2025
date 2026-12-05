module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12340.PeriodicReductions

/-!
# Weight-Indexed Dimension Sequences of Cusp Forms and Newspaces

Formalizes Section 4 (Theorem 1.2) and the Section 6 Discussion multiset-density
counterexamples of Erick Ross, *Dimension sequences of modular forms* (`arXiv:2507.12340v1`,
`main.tex`, lines 132–137, 374–424, and 567–568), classifying all
levels $N \ge 1$ for which the weight-indexed dimension sequences
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{k \ge 1}$ and
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{k \ge 1}$ take on every natural number,
and exhibiting full-space ($N = 5$) and newspace ($N = 7$) sequences of multiset density $1$ that
fail to take on every natural number (and hence fail to take on every natural number uniquely).

Combining the periodic pigeonhole slope bound
(`Papers.arxiv_2507_12340.le_twelve_mul_of_forall_exists_eq_rat`) with the linear-plus-$12$-
periodic decompositions from `Papers.arxiv_2507_12340.PeriodicReductions` shows that surjectivity
forces $\psi(N) \le 6$ in the full-space case and $\psi'(N) \le 6$ in the newspace case. Arithmetic
level reductions characterize those finite candidate sets, and the computable finite-window
covering equivalences decide each candidate level in the kernel.

The pure-arithmetic index classifications (`gamma0Psi_le_six_iff`, `gamma0PsiNew_le_six_iff`) and
the `FiniteDimensional ℂ` guards (`finiteDimensional_cuspForm_gamma0`,
`finiteDimensional_cuspFormsNewGamma0`, ruling out infinite-dimensional `Module.finrank` fallback)
hold under standard Lean axioms, while the cusp-form and newspace classification and multiset
density results hold under standard Lean axioms via Shimura's cusp-form dimension theorem
`PaperLib.ModularForm.finrank_cuspForm_gamma0`.

## Main declarations

- **Arithmetic level reductions**:
  `Papers.arxiv_2507_12340.gamma0Psi_le_six_of_forall_exists_finrank_cuspForm_gamma0`,
  `Papers.arxiv_2507_12340.gamma0PsiNew_le_six_of_forall_exists_finrank_cuspFormsNewGamma0`,
  `Papers.arxiv_2507_12340.gamma0Psi_le_six_iff`,
  `Papers.arxiv_2507_12340.gamma0PsiNew_le_six_iff`.
- **Weight-indexed classifications (Theorem 1.2)**:
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspForm_gamma0_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsNewGamma0_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspForm_and_new_iff`.
- **Unit-density counterexamples without sign patterns**:
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspForm_gamma0_five`,
  `Papers.arxiv_2507_12340.not_forall_exists_finrank_cuspForm_gamma0_five`,
  `Papers.arxiv_2507_12340.not_forall_existsUnique_finrank_cuspForm_gamma0_five`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsNewGamma0_seven`,
  `Papers.arxiv_2507_12340.not_forall_exists_finrank_cuspFormsNewGamma0_seven`,
  `Papers.arxiv_2507_12340.not_forall_existsUnique_finrank_cuspFormsNewGamma0_seven`.

## Source correspondence

- Theorem 1.2 (`arXiv:2507.12340v1`, `main.tex`,
  lines 132–137, 405–423):
  `Papers.arxiv_2507_12340.gamma0Psi_le_six_of_forall_exists_finrank_cuspForm_gamma0`,
  `Papers.arxiv_2507_12340.gamma0PsiNew_le_six_of_forall_exists_finrank_cuspFormsNewGamma0`,
  `Papers.arxiv_2507_12340.gamma0Psi_le_six_iff`,
  `Papers.arxiv_2507_12340.gamma0PsiNew_le_six_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspForm_gamma0_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsNewGamma0_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspForm_and_new_iff`.
- Discussion of Corollary 1.4 failure on full spaces and newspaces without sign
  patterns (`arXiv:2507.12340v1`, lines 194–195, 567–568):
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspForm_gamma0_five`,
  `Papers.arxiv_2507_12340.not_forall_exists_finrank_cuspForm_gamma0_five`,
  `Papers.arxiv_2507_12340.not_forall_existsUnique_finrank_cuspForm_gamma0_five`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsNewGamma0_seven`,
  `Papers.arxiv_2507_12340.not_forall_exists_finrank_cuspFormsNewGamma0_seven`,
  `Papers.arxiv_2507_12340.not_forall_existsUnique_finrank_cuspFormsNewGamma0_seven`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### 1. Arithmetic level-reduction lemmas -/

section LevelReduction

/-- If the weight-indexed dimension sequence $\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{k \ge 1}$
($N \ge 1$) takes on every natural number, then $\psi(N) \le 6$. -/
theorem gamma0Psi_le_six_of_forall_exists_finrank_cuspForm_gamma0 {N : ℕ} (hN : 1 ≤ N)
    (hsurj : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) = n) :
    gamma0Psi N ≤ 6 := by
  have h := le_twelve_mul_of_forall_exists_eq_rat
    (by have := gamma0Psi_pos hN; omega) (b := 1) le_rfl
    (fun k _ ↦ shimuraCuspDimPeriodicRem_add_twelve N k)
    (fun _ hk ↦ (finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat hN (by omega)).trans
      (shimuraCuspDimRat_eq_linear_add_periodic hk))
    hsurj
  omega

/-- If the weight-indexed newspace dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{k \ge 1}$ ($N \ge 1$) takes on every
natural number, then $\psi'(N) \le 6$. -/
theorem gamma0PsiNew_le_six_of_forall_exists_finrank_cuspFormsNewGamma0 {N : ℕ} (hN : 1 ≤ N)
    (hsurj : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) = n) :
    gamma0PsiNew N ≤ 6 := by
  have h := le_twelve_mul_of_forall_exists_eq_rat
    (by have := gamma0PsiNew_pos hN; omega) (b := 1) le_rfl
    (fun k _ ↦ martinNewCuspDimPeriodicRem_add_twelve N k)
    (fun _ hk ↦ (finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat hN (by omega)).trans
      (martinNewCuspDimRat_eq_linear_add_periodic hk))
    hsurj
  omega

private lemma self_le_gamma0Psi {N : ℕ} (hN : 1 ≤ N) : N ≤ gamma0Psi N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p r hp hr =>
    rw [gamma0Psi_prime_pow hp hr]
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.le_succ p)
  | coprime a b ha hb hab iha ihb =>
    rw [gamma0Psi_mul_of_coprime hab]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

private lemma gamma0Psi_le_six_iff_of_mem_range :
    ∀ N ∈ List.range' 1 6,
      (gamma0Psi N ≤ 6 ↔ N ∈ ({1, 2, 3, 4, 5} : Finset ℕ)) := by
  decide +kernel

private lemma mem_range_six_of_mem_psiCand :
    ∀ N ∈ ({1, 2, 3, 4, 5} : Finset ℕ), N ∈ List.range' 1 6 := by
  decide +kernel

/-- For every level $N \ge 1$, the Dedekind index satisfies $\psi(N) \le 6$ if and only if
$N \in \{1, 2, 3, 4, 5\}$. -/
theorem gamma0Psi_le_six_iff {N : ℕ} (hN : 1 ≤ N) :
    gamma0Psi N ≤ 6 ↔ N ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
  constructor
  · intro h
    have h6 : N ≤ 6 := (self_le_gamma0Psi hN).trans h
    exact (gamma0Psi_le_six_iff_of_mem_range N (List.mem_range'_1.mpr ⟨hN, by omega⟩)).mp h
  · intro h
    exact (gamma0Psi_le_six_iff_of_mem_range N (mem_range_six_of_mem_psiCand N h)).mpr h

private lemma odd_prime_pow_le_gamma0PsiNew_sq {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : 1 ≤ r) :
    p ^ r ≤ gamma0PsiNew (p ^ r) ^ 2 := by
  rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | hr3
  · rw [gamma0PsiNew_prime_pow hp le_rfl, ite_eq_left rfl, pow_one]
    obtain ⟨d, rfl⟩ : ∃ d, p = d + 3 := ⟨p - 3, by omega⟩
    have hsub : d + 3 - 1 = d + 2 := by omega
    rw [hsub]
    nlinarith
  · rw [gamma0PsiNew_prime_pow hp (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    obtain ⟨d, rfl⟩ : ∃ d, p = d + 3 := ⟨p - 3, by omega⟩
    have hexp : (d + 3) ^ 2 = (d ^ 2 + 5 * d + 5) + (d + 4) := by ring
    have hsub : (d + 3) ^ 2 - (d + 3) - 1 = d ^ 2 + 5 * d + 5 := by omega
    rw [hsub]
    nlinarith [sq_nonneg d]
  · rw [gamma0PsiNew_prime_pow hp (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, p = d + 3 := ⟨p - 3, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
    have hexp : (d + 3) ^ 2 = (d ^ 2 + 6 * d + 8) + 1 := by ring
    have hp2 : (d + 3) ^ 2 - 1 = d ^ 2 + 6 * d + 8 := by omega
    have hp1 : d + 3 - 1 = d + 2 := by omega
    have hr3' : s + 3 - 3 = s := by omega
    rw [hp2, hp1, hr3', pow_add, mul_comm ((d + 3) ^ s), mul_pow]
    have hbase : (d + 3) ^ 3 ≤ ((d ^ 2 + 6 * d + 8) * (d + 2)) ^ 2 := by
      nlinarith [sq_nonneg d, sq_nonneg (d ^ 2)]
    have hX : 1 ≤ (d + 3) ^ s := Nat.one_le_pow s (d + 3) (by omega)
    have hpow : (d + 3) ^ s ≤ ((d + 3) ^ s) ^ 2 := by nlinarith
    exact Nat.mul_le_mul hbase hpow

private lemma two_pow_le_four_mul_gamma0PsiNew_sq {r : ℕ} (hr : 1 ≤ r) :
    2 ^ r ≤ 4 * gamma0PsiNew (2 ^ r) ^ 2 := by
  rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | hr3
  · decide +kernel
  · decide +kernel
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
    rw [gamma0PsiNew_prime_pow Nat.prime_two (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    have hr3' : s + 3 - 3 = s := by omega
    have hc : (2 ^ 2 - 1) * (2 - 1) = 3 := rfl
    have h8 : 2 ^ 3 = 8 := rfl
    rw [hr3', hc, pow_add, h8]
    have hX : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    nlinarith

private lemma self_le_two_factor_mul_gamma0PsiNew_sq {N : ℕ} (hN : 1 ≤ N) :
    N ≤ (if 2 ∣ N then 4 else 1) * gamma0PsiNew N ^ 2 := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p r hp hr =>
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [ite_eq_left (dvd_pow_self 2 (by omega))]
      exact two_pow_le_four_mul_gamma0PsiNew_sq hr
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hodd := odd_prime_pow_le_gamma0PsiNew_sq hp hp3 hr
      have hc : 1 ≤ if 2 ∣ p ^ r then 4 else 1 := by split_ifs <;> omega
      nlinarith
  | coprime a b ha hb hab iha ihb =>
    rw [gamma0PsiNew_mul_of_coprime hab, mul_pow]
    have hprod := Nat.mul_le_mul (iha (by omega)) (ihb (by omega))
    have hcoeff :
        (if 2 ∣ a then 4 else 1) * (if 2 ∣ b then 4 else 1) ≤ if 2 ∣ a * b then 4 else 1 := by
      by_cases h2a : 2 ∣ a
      · have h2b : ¬ 2 ∣ b := fun h2b ↦
          absurd (Nat.dvd_gcd h2a h2b) (by rw [hab.gcd_eq_one]; decide)
        rw [ite_eq_left h2a, ite_eq_right h2b, ite_eq_left (dvd_mul_of_dvd_left h2a b)]
      · by_cases h2b : 2 ∣ b
        · rw [ite_eq_right h2a, ite_eq_left h2b, ite_eq_left (dvd_mul_of_dvd_right h2b a)]
        · rw [ite_eq_right h2a, ite_eq_right h2b]
          split_ifs <;> omega
    calc
      a * b ≤ ((if 2 ∣ a then 4 else 1) * gamma0PsiNew a ^ 2) *
          ((if 2 ∣ b then 4 else 1) * gamma0PsiNew b ^ 2) := hprod
      _ = ((if 2 ∣ a then 4 else 1) * (if 2 ∣ b then 4 else 1)) *
          (gamma0PsiNew a ^ 2 * gamma0PsiNew b ^ 2) := by ring
      _ ≤ (if 2 ∣ a * b then 4 else 1) * (gamma0PsiNew a ^ 2 * gamma0PsiNew b ^ 2) :=
        Nat.mul_le_mul_right _ hcoeff

private lemma self_le_four_mul_gamma0PsiNew_sq {N : ℕ} (hN : 1 ≤ N) :
    N ≤ 4 * gamma0PsiNew N ^ 2 :=
  (self_le_two_factor_mul_gamma0PsiNew_sq hN).trans
    (Nat.mul_le_mul_right _ (by split_ifs <;> omega))

private lemma gamma0PsiNew_le_six_iff_of_mem_range :
    ∀ N ∈ List.range' 1 144,
      (gamma0PsiNew N ≤ 6 ↔
        N ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36} : Finset ℕ)) := by
  decide +kernel

private lemma mem_range_144_of_mem_psiNewCand :
    ∀ N ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36} : Finset ℕ),
      N ∈ List.range' 1 144 := by
  decide +kernel

/-- For every level $N \ge 1$, the newspace index satisfies $\psi'(N) \le 6$ if and only if
$N \in \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36\}$. -/
theorem gamma0PsiNew_le_six_iff {N : ℕ} (hN : 1 ≤ N) :
    gamma0PsiNew N ≤ 6 ↔
      N ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36} : Finset ℕ) := by
  constructor
  · intro h
    have h144 : N ≤ 144 := (self_le_four_mul_gamma0PsiNew_sq hN).trans (by nlinarith)
    exact (gamma0PsiNew_le_six_iff_of_mem_range N (List.mem_range'_1.mpr ⟨hN, by omega⟩)).mp h
  · intro h
    exact (gamma0PsiNew_le_six_iff_of_mem_range N (mem_range_144_of_mem_psiNewCand N h)).mpr h

end LevelReduction

/-! ### 2. Weight-indexed classification theorems (Theorem 1.2) -/

section WeightIndexedClassification

private def checkWindowFast (f : ℕ → ℕ) (twoA : ℕ) : Bool :=
  let vals := (List.range' 1 25).map f
  (List.range twoA).all fun n ↦ vals.any (· == n)

private lemma all_any_eq_checkWindowFast (f : ℕ → ℕ) (twoA : ℕ) :
    ((List.range twoA).all fun n ↦ (List.range' 1 25).any fun k ↦ f k == n) =
      checkWindowFast f twoA := by
  simp only [checkWindowFast, List.any_map]
  rfl

private lemma checkWindowFast_cuspDimNat_iff_of_mem_psiCand :
    ∀ N ∈ ([1, 2, 3, 4, 5] : List ℕ),
      (checkWindowFast (cuspDimNat N) (2 * (2 * gamma0Psi N)) = true ↔
        N ∈ ({1, 2, 3, 4} : Finset ℕ)) := by
  decide +kernel

private lemma mem_list_psiCand_of_mem_finset :
    ∀ N ∈ ({1, 2, 3, 4, 5} : Finset ℕ), N ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  decide +kernel

private lemma mem_list_psiCand_of_mem_fullLevels :
    ∀ N ∈ ({1, 2, 3, 4} : Finset ℕ), N ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  decide +kernel

/-- Full-space weight-indexed dimension classification (Theorem 1.2): for fixed
$N \ge 1$, the sequence $\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{k \ge 1}$ takes on every
natural number if and only if $N \in \{1, 2, 3, 4\}$. -/
theorem forall_exists_finrank_cuspForm_gamma0_iff {N : ℕ} (hN : 1 ≤ N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) = n) ↔
      N ∈ ({1, 2, 3, 4} : Finset ℕ) := by
  constructor
  · intro hsurj
    have hcand : N ∈ ([1, 2, 3, 4, 5] : List ℕ) :=
      mem_list_psiCand_of_mem_finset N <|
        (gamma0Psi_le_six_iff hN).mp
          (gamma0Psi_le_six_of_forall_exists_finrank_cuspForm_gamma0 hN hsurj)
    have hcov := (forall_exists_finrank_cuspForm_gamma0_iff_all_any hN).mp hsurj
    rw [all_any_eq_checkWindowFast] at hcov
    exact (checkWindowFast_cuspDimNat_iff_of_mem_psiCand N hcand).mp hcov
  · intro hmem
    have hcand := mem_list_psiCand_of_mem_fullLevels N hmem
    refine (forall_exists_finrank_cuspForm_gamma0_iff_all_any hN).mpr ?_
    rw [all_any_eq_checkWindowFast]
    exact (checkWindowFast_cuspDimNat_iff_of_mem_psiCand N hcand).mpr hmem

private lemma checkWindowFast_newCuspDimNat_iff_of_mem_psiNewCand :
    ∀ N ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36] : List ℕ),
      (checkWindowFast (newCuspDimNat N) (2 * (2 * gamma0PsiNew N)) = true ↔
        N ∈ ({1, 2, 3, 4, 8, 12, 16, 18} : Finset ℕ)) := by
  decide +kernel

private lemma mem_list_psiNewCand_of_mem_finset :
    ∀ N ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36} : Finset ℕ),
      N ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36] : List ℕ) := by
  decide +kernel

private lemma mem_list_psiNewCand_of_mem_newLevels :
    ∀ N ∈ ({1, 2, 3, 4, 8, 12, 16, 18} : Finset ℕ),
      N ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36] : List ℕ) := by
  decide +kernel

/-- Newspace weight-indexed dimension classification (Theorem 1.2): for fixed
$N \ge 1$, the sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{k \ge 1}$ takes
on every natural number if and only if $N \in \{1, 2, 3, 4, 8, 12, 16, 18\}$. -/
theorem forall_exists_finrank_cuspFormsNewGamma0_iff {N : ℕ} (hN : 1 ≤ N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) = n) ↔
      N ∈ ({1, 2, 3, 4, 8, 12, 16, 18} : Finset ℕ) := by
  constructor
  · intro hsurj
    have hcand := mem_list_psiNewCand_of_mem_finset N <|
      (gamma0PsiNew_le_six_iff hN).mp
        (gamma0PsiNew_le_six_of_forall_exists_finrank_cuspFormsNewGamma0 hN hsurj)
    have hcov := (forall_exists_finrank_cuspFormsNewGamma0_iff_all_any hN).mp hsurj
    rw [all_any_eq_checkWindowFast] at hcov
    exact (checkWindowFast_newCuspDimNat_iff_of_mem_psiNewCand N hcand).mp hcov
  · intro hmem
    have hcand := mem_list_psiNewCand_of_mem_newLevels N hmem
    refine (forall_exists_finrank_cuspFormsNewGamma0_iff_all_any hN).mpr ?_
    rw [all_any_eq_checkWindowFast]
    exact (checkWindowFast_newCuspDimNat_iff_of_mem_psiNewCand N hcand).mpr hmem

/-- Combined weight-indexed dimension classification (Theorem 1.2): for fixed
$N \ge 1$, $\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{k \ge 1}$ takes on every natural number if
and only if $N \in \{1, 2, 3, 4\}$, and
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{k \ge 1}$ takes on every natural number
if and only if $N \in \{1, 2, 3, 4, 8, 12, 16, 18\}$. -/
theorem forall_exists_finrank_cuspForm_and_new_iff {N : ℕ} (hN : 1 ≤ N) :
    ((∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
        Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) = n) ↔
        N ∈ ({1, 2, 3, 4} : Finset ℕ)) ∧
      ((∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
        Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) = n) ↔
        N ∈ ({1, 2, 3, 4, 8, 12, 16, 18} : Finset ℕ)) :=
  ⟨forall_exists_finrank_cuspForm_gamma0_iff hN,
    forall_exists_finrank_cuspFormsNewGamma0_iff hN⟩

end WeightIndexedClassification

/-! ### 3. Unit-density counterexamples without sign patterns -/

section UnitDensityCounterexamples

private lemma gamma0Psi_five : gamma0Psi 5 = 6 := by decide +kernel

private lemma gamma0PsiNew_seven : gamma0PsiNew 7 = 6 := by decide +kernel

/-- At level $N = 5$, the full-space dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(5))\}_{k \ge 1}$ has multiset density $1$ since
$\psi(5) = 6$. -/
theorem hasMultisetDensity_finrank_cuspForm_gamma0_five :
    HasMultisetDensity
      (fun k ↦ Module.finrank ℂ (CuspForm ((Gamma0 5).map (mapGL ℝ)) (2 * (k : ℤ)))) 1 := by
  have hd := hasMultisetDensity_finrank_cuspForm_gamma0 (N := 5) (by decide)
  rw [gamma0Psi_five, Nat.cast_ofNat, div_self (by positivity)] at hd
  exact hd

/-- At level $N = 5$, the full-space dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(5))\}_{k \ge 1}$ does not take on every natural number,
despite having multiset density $1$. -/
theorem not_forall_exists_finrank_cuspForm_gamma0_five :
    ¬ ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (CuspForm ((Gamma0 5).map (mapGL ℝ)) (2 * (k : ℤ))) = n := by
  rw [forall_exists_finrank_cuspForm_gamma0_iff (by decide)]
  decide

/-- At level $N = 5$, the full-space dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(5))\}_{k \ge 1}$ has multiset density $1$ yet does not take
on every natural number uniquely, showing that Corollary 1.4 fails for full
cusp-form spaces without sign patterns. -/
theorem not_forall_existsUnique_finrank_cuspForm_gamma0_five :
    ¬ ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (CuspForm ((Gamma0 5).map (mapGL ℝ)) (2 * (k : ℤ))) = n :=
  fun h ↦ not_forall_exists_finrank_cuspForm_gamma0_five fun n ↦ (h n).exists

/-- At level $N = 7$, the newspace dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(7))\}_{k \ge 1}$ has multiset density $1$
since $\psi'(7) = 6$. -/
theorem hasMultisetDensity_finrank_cuspFormsNewGamma0_seven :
    HasMultisetDensity
      (fun k ↦ Module.finrank ℂ (cuspFormsNewGamma0 7 (2 * (k : ℤ)))) 1 := by
  have hd := hasMultisetDensity_finrank_cuspFormsNewGamma0 (N := 7) (by decide)
  rw [gamma0PsiNew_seven, Nat.cast_ofNat, div_self (by positivity)] at hd
  exact hd

/-- At level $N = 7$, the newspace dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(7))\}_{k \ge 1}$ does not take on every
natural number, despite having multiset density $1$. -/
theorem not_forall_exists_finrank_cuspFormsNewGamma0_seven :
    ¬ ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewGamma0 7 (2 * (k : ℤ))) = n := by
  rw [forall_exists_finrank_cuspFormsNewGamma0_iff (by decide)]
  decide

/-- At level $N = 7$, the newspace dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(7))\}_{k \ge 1}$ has multiset density $1$ yet
does not take on every natural number uniquely, showing that Corollary 1.4 fails
for newspaces without sign patterns. -/
theorem not_forall_existsUnique_finrank_cuspFormsNewGamma0_seven :
    ¬ ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewGamma0 7 (2 * (k : ℤ))) = n :=
  fun h ↦ not_forall_exists_finrank_cuspFormsNewGamma0_seven fun n ↦ (h n).exists

end UnitDensityCounterexamples

end Papers.arxiv_2507_12340
