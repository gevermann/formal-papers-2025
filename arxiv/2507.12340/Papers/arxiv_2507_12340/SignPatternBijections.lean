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

public import Papers.arxiv_2507_12340.SignPatternClassification

/-!
# Closed-Form Bijective Sign-Pattern Dimension Sequences and Multiset-Density Characterization

Formalizes the ten explicit closed-form sign-pattern dimension formulas at squarefree levels
$N \in \{11, 14, 15\}$, the multiset-density $\rho = 1$ characterization of unique attainment for
full sign-pattern cusp-form spaces (Corollary 1.4), and the Section 6 Discussion
counterexample at prime level $N = 13$ showing that multiset density $\rho = 1$ fails to imply
surjectivity or unique attainment for newspace sign-pattern sequences, from Sections 5 and 6 of
Erick Ross, *Dimension sequences of modular forms* (`arXiv:2507.12340v1`,
`main.tex`, lines 188–204, 517–568), under standard Lean axioms
via Shimura's dimension theorem (`PaperLib.ModularForm.finrank_cuspForm_gamma0`) and the
Atkin–Lehner trace theorem
(`PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_of_squarefree`).

## Main declarations

- **Explicit closed-form dimension sequences at density $\rho = 1$ (`N = 11, 14, 15`)**:
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_eleven_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_eleven_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_pos_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_neg_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_pos_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_neg_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_pos_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_neg_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_pos_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_neg_neg`.
- **Bijective multiset-density $\rho = 1$ characterization (Corollary 1.4)**:
  `forall_existsUnique_finrank_cuspFormsSignPattern_iff_hasMultisetDensity_one`
  (in `namespace Papers.arxiv_2507_12340`).
- **Newspace density-one counterexample at level $N = 13$ (Section 6 Discussion)**:
  `Papers.arxiv_2507_12340.hasMultisetDensity_one_cuspFormsNewSignPattern_thirteen`,
  `Papers.arxiv_2507_12340.not_forall_exists_finrank_cuspFormsNewSignPattern_thirteen`,
  `Papers.arxiv_2507_12340.not_forall_existsUnique_finrank_cuspFormsNewSignPattern_thirteen`,
  `Papers.arxiv_2507_12340.cuspFormsNewSignPattern_thirteen_density_one_not_forall_exists`.

## Source correspondence

- Corollary 1.4 and the ten closed-form identities (`arXiv:2507.12340v1`,
  lines 188–204, 523–562):
  `forall_existsUnique_finrank_cuspFormsSignPattern_iff_hasMultisetDensity_one`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_eleven_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_eleven_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_pos_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_neg_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_pos_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fourteen_neg_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_pos_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_neg_pos`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_pos_neg`,
  `Papers.arxiv_2507_12340.finrank_cuspFormsSignPattern_fifteen_neg_neg`.
- Section 6 Discussion failure of the density-one characterization outside full sign-pattern spaces
  (`arXiv:2507.12340v1`, lines 194–195, 567–568):
  `Papers.arxiv_2507_12340.hasMultisetDensity_one_cuspFormsNewSignPattern_thirteen`,
  `Papers.arxiv_2507_12340.not_forall_exists_finrank_cuspFormsNewSignPattern_thirteen`,
  `Papers.arxiv_2507_12340.not_forall_existsUnique_finrank_cuspFormsNewSignPattern_thirteen`,
  `Papers.arxiv_2507_12340.cuspFormsNewSignPattern_thirteen_density_one_not_forall_exists`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### 1. Explicit closed-form sequences at density $1$ (`N = 11, 14, 15`) -/

section ClosedFormSequences

private lemma periodic_twelve_eq_of_Icc {c d : ℕ → ℚ}
    (hc : ∀ k ≥ 2, c (k + 12) = c k) (hd : ∀ k ≥ 2, d (k + 12) = d k)
    (h13 : ∀ k, 2 ≤ k → k ≤ 13 → c k = d k) : ∀ k ≥ 2, c k = d k := by
  have hshift : ∀ {f : ℕ → ℚ}, (∀ k ≥ 2, f (k + 12) = f k) → ∀ {k : ℕ}, 2 ≤ k →
      ∀ t : ℕ, f (k + 12 * t) = f k := by
    intro f hf k hk t; induction t with
    | zero => simp
    | succ t ih => rw [show k + 12 * (t + 1) = (k + 12 * t) + 12 by omega, hf _ (by omega), ih]
  intro k hk
  have hdecomp : k = ((k - 2) % 12 + 2) + 12 * ((k - 2) / 12) := by omega
  have hr2 : 2 ≤ (k - 2) % 12 + 2 := by omega
  rw [hdecomp, hshift hc hr2, hshift hd hr2]; exact h13 _ hr2 (by omega)

private lemma finrank_cuspFormsSignPattern_eq_of_density_one_check {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) {l : List ℤ} (hσ : primeSignList σ = l)
    (hN_mem : N ∈ ({11, 14, 15} : Finset ℕ))
    {β : ℕ → ℕ} (d : ℕ → ℚ) (hd_per : ∀ k ≥ 2, d (k + 12) = d k)
    (hβ_rat : ∀ k ≥ 2, (β k : ℚ) = (k : ℚ) + d k)
    (hcheck : ((List.range' 1 13).all fun k ↦
      fastSignPatternDimNat N (signOfPrimeSignList N l) k == β k) = true)
    {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = β k := by
  have hpsi := (gamma0Psi_eq_six_mul_two_pow_iff hsq).mpr hN_mem
  have h13 : ∀ j : ℕ, 1 ≤ j → j ≤ 13 →
      Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (j : ℤ))) = β j := fun j hj1 hj13 ↦ by
    rw [finrank_cuspFormsSignPattern_eq_fastSignPatternDimNat hsq σ hj1,
      fastSignPatternDimNat_eq_of_primeSignList hsq σ, hσ]
    exact beq_iff_eq.mp (List.all_eq_true.mp hcheck j (List.mem_range'_1.mpr ⟨hj1, by omega⟩))
  rcases eq_or_ne k 1 with rfl | hkne1; · exact h13 1 le_rfl (by decide)
  have hk2 : 2 ≤ k := by omega
  have hslope : 2 * gamma0Psi N / 2 ^ N.primeFactors.card = 12 := by
    rw [hpsi, show 2 * (6 * 2 ^ N.primeFactors.card) = 12 * 2 ^ N.primeFactors.card by ring,
      Nat.mul_div_cancel _ (by positivity)]
  have hlin : ∀ j : ℕ, 2 ≤ j →
      ((Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (j : ℤ))) : ℕ) : ℚ) =
        (j : ℚ) + fastSignPatternDimPeriodicRem N σ j := fun j hj2 ↦ by
    rw [finrank_cuspFormsSignPattern_eq_fastSignPatternDimRat hsq σ (by omega),
      fastSignPatternDimRat_eq_reduced_linear_add_periodic hsq σ hj2, hslope]; norm_num
  have hrem_eq : ∀ j ≥ 2, fastSignPatternDimPeriodicRem N σ j = d j :=
    periodic_twelve_eq_of_Icc
      (fun j hj ↦ fastSignPatternDimPeriodicRem_add_twelve N σ hj) hd_per fun j hj2 hj13 ↦ by
        have hj_eq : ((Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (j : ℤ))) : ℕ) : ℚ) =
            (β j : ℚ) := by exact_mod_cast h13 j (by omega) hj13
        linarith [hlin j hj2, hβ_rat j hj2]
  exact Nat.cast_injective ((hlin k hk2).trans ((hrem_eq k hk2) ▸ (hβ_rat k hk2).symm))

private lemma closed_add_delta {N : ℕ} (hsq : Squarefree N) {σ : AtkinLehnerSignPattern N}
    {l : List ℤ} (hσ : primeSignList σ = l) (hN : N ∈ ({11, 14, 15} : Finset ℕ))
    (hcheck : ((List.range' 1 13).all fun k ↦ fastSignPatternDimNat N (signOfPrimeSignList N l) k
      == Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0)) = true)
    {k : ℕ} (hk : 1 ≤ k) : Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0) :=
  finrank_cuspFormsSignPattern_eq_of_density_one_check hsq σ hσ hN (fun j ↦ -1 + (-1 : ℚ) ^ j)
    (fun j _ ↦ by rw [pow_add]; norm_num)
    (fun j hj ↦ by
      have hnn := sub_one_add_neg_one_pow_add_delta_nonneg j
      rw [ite_eq_right (show j ≠ 1 by omega), add_zero] at hnn ⊢
      have hq := congrArg (Int.cast (R := ℚ)) (Int.toNat_of_nonneg hnn)
      push_cast at hq ⊢; linarith) hcheck hk

private lemma closed_sub_pow {N : ℕ} (hsq : Squarefree N) {σ : AtkinLehnerSignPattern N}
    {l : List ℤ} (hσ : primeSignList σ = l) (hN : N ∈ ({11, 14, 15} : Finset ℕ))
    (hcheck : ((List.range' 1 13).all fun k ↦ fastSignPatternDimNat N (signOfPrimeSignList N l) k
      == Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k)) = true)
    {k : ℕ} (hk : 1 ≤ k) : Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k) :=
  finrank_cuspFormsSignPattern_eq_of_density_one_check hsq σ hσ hN (fun j ↦ -1 - (-1 : ℚ) ^ j)
    (fun j _ ↦ by rw [pow_add]; norm_num)
    (fun j hj ↦ by
      have hq := congrArg (Int.cast (R := ℚ))
        (Int.toNat_of_nonneg (sub_one_sub_neg_one_pow_nonneg (by omega : 1 ≤ j)))
      push_cast at hq ⊢; linarith) hcheck hk

private lemma closed_sub_one {N : ℕ} (hsq : Squarefree N) {σ : AtkinLehnerSignPattern N}
    {l : List ℤ} (hσ : primeSignList σ = l) (hN : N ∈ ({11, 14, 15} : Finset ℕ))
    (hcheck : ((List.range' 1 13).all fun k ↦
      fastSignPatternDimNat N (signOfPrimeSignList N l) k == k - 1) = true)
    {k : ℕ} (hk : 1 ≤ k) : Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = k - 1 :=
  finrank_cuspFormsSignPattern_eq_of_density_one_check hsq σ hσ hN (fun _ ↦ -1) (fun _ _ ↦ rfl)
    (fun j hj ↦ by rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring) hcheck hk

/-- Closed-form dimension formula for $S_{2k}^+(\Gamma_0(11))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^+(\Gamma_0(11)) = k - 1 + (-1)^k + \delta_{k, 1}$. -/
theorem finrank_cuspFormsSignPattern_eleven_pos (hsq : Squarefree 11)
    {σ : AtkinLehnerSignPattern 11} (hσ : primeSignList σ = [1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0) :=
  closed_add_delta hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^-(\Gamma_0(11))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^-(\Gamma_0(11)) = k - 1 - (-1)^k$. -/
theorem finrank_cuspFormsSignPattern_eleven_neg (hsq : Squarefree 11)
    {σ : AtkinLehnerSignPattern 11} (hσ : primeSignList σ = [-1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k) :=
  closed_sub_pow hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{++}(\Gamma_0(14))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{++}(\Gamma_0(14)) = k - 1 + (-1)^k + \delta_{k, 1}$. -/
theorem finrank_cuspFormsSignPattern_fourteen_pos_pos (hsq : Squarefree 14)
    {σ : AtkinLehnerSignPattern 14} (hσ : primeSignList σ = [1, 1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0) :=
  closed_add_delta hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{-+}(\Gamma_0(14))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{-+}(\Gamma_0(14)) = k - 1$. -/
theorem finrank_cuspFormsSignPattern_fourteen_neg_pos (hsq : Squarefree 14)
    {σ : AtkinLehnerSignPattern 14} (hσ : primeSignList σ = [-1, 1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = k - 1 :=
  closed_sub_one hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{+-}(\Gamma_0(14))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{+-}(\Gamma_0(14)) = k - 1 - (-1)^k$. -/
theorem finrank_cuspFormsSignPattern_fourteen_pos_neg (hsq : Squarefree 14)
    {σ : AtkinLehnerSignPattern 14} (hσ : primeSignList σ = [1, -1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k) :=
  closed_sub_pow hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{--}(\Gamma_0(14))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{--}(\Gamma_0(14)) = k - 1$. -/
theorem finrank_cuspFormsSignPattern_fourteen_neg_neg (hsq : Squarefree 14)
    {σ : AtkinLehnerSignPattern 14} (hσ : primeSignList σ = [-1, -1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = k - 1 :=
  closed_sub_one hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{++}(\Gamma_0(15))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{++}(\Gamma_0(15)) = k - 1 + (-1)^k + \delta_{k, 1}$. -/
theorem finrank_cuspFormsSignPattern_fifteen_pos_pos (hsq : Squarefree 15)
    {σ : AtkinLehnerSignPattern 15} (hσ : primeSignList σ = [1, 1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0) :=
  closed_add_delta hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{-+}(\Gamma_0(15))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{-+}(\Gamma_0(15)) = k - 1$. -/
theorem finrank_cuspFormsSignPattern_fifteen_neg_pos (hsq : Squarefree 15)
    {σ : AtkinLehnerSignPattern 15} (hσ : primeSignList σ = [-1, 1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = k - 1 :=
  closed_sub_one hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{+-}(\Gamma_0(15))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{+-}(\Gamma_0(15)) = k - 1 - (-1)^k$. -/
theorem finrank_cuspFormsSignPattern_fifteen_pos_neg (hsq : Squarefree 15)
    {σ : AtkinLehnerSignPattern 15} (hσ : primeSignList σ = [1, -1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
      Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k) :=
  closed_sub_pow hsq hσ (by decide) (by decide +kernel) hk

/-- Closed-form dimension formula for $S_{2k}^{--}(\Gamma_0(15))$ ($k \ge 1$):
$\dim_{\mathbb{C}} S_{2k}^{--}(\Gamma_0(15)) = k - 1$. -/
theorem finrank_cuspFormsSignPattern_fifteen_neg_neg (hsq : Squarefree 15)
    {σ : AtkinLehnerSignPattern 15} (hσ : primeSignList σ = [-1, -1]) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = k - 1 :=
  closed_sub_one hsq hσ (by decide) (by decide +kernel) hk

end ClosedFormSequences

/-! ### 2. Bijective multiset-density $\rho = 1$ characterization -/

section BijectiveDensityCharacterization

private lemma forall_existsUnique_congr_ici_one {α β : ℕ → ℕ} (h : ∀ {k : ℕ}, 1 ≤ k → α k = β k)
    (hβ : ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧ β k = n) : ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧ α k = n := fun n ↦ by
  have hcongr : (fun k ↦ 1 ≤ k ∧ α k = n) = (fun k ↦ 1 ≤ k ∧ β k = n) :=
    funext fun k ↦ propext (and_congr_right fun hk ↦ by rw [h hk])
  rw [hcongr]; exact hβ n

private lemma primeSignList_eq_of_card_one {N : ℕ} (hcard : N.primeFactors.card = 1)
    (σ : AtkinLehnerSignPattern N) :
    primeSignList σ = [1] ∨ primeSignList σ = [-1] := by
  have hlen : (primeSignList σ).length = 1 := (length_primeSignList σ).trans hcard
  rcases h : primeSignList σ with _ | ⟨a, _ | _⟩
  · rw [h] at hlen; simp at hlen
  · rcases mem_primeSignList σ (by simp [h] : a ∈ primeSignList σ) with rfl | rfl <;> simp
  · rw [h] at hlen; simp at hlen

private lemma primeSignList_eq_of_card_two {N : ℕ} (hcard : N.primeFactors.card = 2)
    (σ : AtkinLehnerSignPattern N) :
    primeSignList σ = [1, 1] ∨ primeSignList σ = [1, -1] ∨
      primeSignList σ = [-1, 1] ∨ primeSignList σ = [-1, -1] := by
  have hlen : (primeSignList σ).length = 2 := (length_primeSignList σ).trans hcard
  rcases h : primeSignList σ with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rw [h] at hlen; simp at hlen
  · rw [h] at hlen; simp at hlen
  · have ha := mem_primeSignList σ (by simp [h] : a ∈ primeSignList σ)
    have hb := mem_primeSignList σ (by simp [h] : b ∈ primeSignList σ)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · rw [h] at hlen; simp at hlen

private lemma existsUnique_of_two_primes {N : ℕ} (hsq : Squarefree N)
    (hcard : N.primeFactors.card = 2) (σ : AtkinLehnerSignPattern N)
    (hpp : primeSignList σ = [1, 1] → ∀ {k : ℕ}, 1 ≤ k →
      Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
        Int.toNat ((k : ℤ) - 1 + (-1 : ℤ) ^ k + if k = 1 then 1 else 0))
    (hpn : primeSignList σ = [1, -1] → ∀ {k : ℕ}, 1 ≤ k →
      Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) =
        Int.toNat ((k : ℤ) - 1 - (-1 : ℤ) ^ k))
    (hnp : primeSignList σ = [-1, 1] → ∀ {k : ℕ}, 1 ≤ k →
      Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = k - 1)
    (hnn : primeSignList σ = [-1, -1] → ∀ {k : ℕ}, 1 ≤ k →
      Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = k - 1) :
    ∀ n : ℕ, ∃! k : ℕ,
      1 ≤ k ∧ Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = n := by
  rcases primeSignList_eq_of_card_two hcard σ with hσ | hσ | hσ | hσ
  · exact forall_existsUnique_congr_ici_one (hpp hσ)
      forall_existsUnique_sub_one_add_neg_one_pow_add_delta
  · exact forall_existsUnique_congr_ici_one (hpn hσ) forall_existsUnique_sub_one_sub_neg_one_pow
  · exact forall_existsUnique_congr_ici_one (hnp hσ) forall_existsUnique_sub_one
  · exact forall_existsUnique_congr_ici_one (hnn hσ) forall_existsUnique_sub_one

/-- For squarefree level $N$ and Atkin–Lehner sign pattern $\sigma$, the weight-indexed dimension
sequence $\{\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N))\}_{k \ge 1}$ attains every natural number
uniquely if and only if it has multiset density $1$. -/
theorem forall_existsUnique_finrank_cuspFormsSignPattern_iff_hasMultisetDensity_one
    {N : ℕ} (hsq : Squarefree N) (σ : AtkinLehnerSignPattern N) :
    (∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      HasMultisetDensity
        (fun k ↦ Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ)))) 1 := by
  refine ⟨hasMultisetDensity_one_of_forall_existsUnique, fun hd1 ↦ ?_⟩
  have hρ := (hasMultisetDensity_finrank_cuspFormsSignPattern hsq σ).unique hd1
  have hpos : (gamma0Psi N : ℝ) ≠ 0 := by
    have := gamma0Psi_pos (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero)
    exact_mod_cast (by omega : gamma0Psi N ≠ 0)
  have hpsi : gamma0Psi N = 6 * 2 ^ N.primeFactors.card := by
    exact_mod_cast ((div_eq_one_iff_eq hpos).mp hρ).symm
  have hN := (gamma0Psi_eq_six_mul_two_pow_iff hsq).mp hpsi
  fin_cases hN
  · rcases primeSignList_eq_of_card_one (by decide +kernel) σ with hσ | hσ
    · exact forall_existsUnique_congr_ici_one (finrank_cuspFormsSignPattern_eleven_pos hsq hσ)
        forall_existsUnique_sub_one_add_neg_one_pow_add_delta
    · exact forall_existsUnique_congr_ici_one (finrank_cuspFormsSignPattern_eleven_neg hsq hσ)
        forall_existsUnique_sub_one_sub_neg_one_pow
  · exact existsUnique_of_two_primes hsq (by decide +kernel) σ
      (finrank_cuspFormsSignPattern_fourteen_pos_pos hsq)
      (finrank_cuspFormsSignPattern_fourteen_pos_neg hsq)
      (finrank_cuspFormsSignPattern_fourteen_neg_pos hsq)
      (finrank_cuspFormsSignPattern_fourteen_neg_neg hsq)
  · exact existsUnique_of_two_primes hsq (by decide +kernel) σ
      (finrank_cuspFormsSignPattern_fifteen_pos_pos hsq)
      (finrank_cuspFormsSignPattern_fifteen_pos_neg hsq)
      (finrank_cuspFormsSignPattern_fifteen_neg_pos hsq)
      (finrank_cuspFormsSignPattern_fifteen_neg_neg hsq)

end BijectiveDensityCharacterization

/-! ### 3. Newspace density-one counterexample at squarefree level $N = 13$ -/

section NewspaceDensityOneCounterexample

private lemma gamma0PsiNew_thirteen : gamma0PsiNew 13 = 12 := by
  have hp : Nat.Prime 13 := by decide
  rw [gamma0PsiNew_def, ite_eq_right (by decide : (13 : ℕ) ≠ 0), hp.primeFactors,
    Finset.prod_singleton, hp.factorization_self, ite_eq_left rfl]

/-- At prime level $N = 13$, for every Atkin–Lehner sign pattern $\sigma$, the newspace dimension
sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(13))\}_{k \ge 1}$ has multiset
density $1$ (since $\psi'(13) = 12 = 6 \cdot 2^{\omega(13)}$). -/
theorem hasMultisetDensity_one_cuspFormsNewSignPattern_thirteen (hsq : Squarefree 13)
    (σ : AtkinLehnerSignPattern 13) :
    HasMultisetDensity
      (fun k ↦ Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ)))) 1 := by
  have hd := hasMultisetDensity_finrank_cuspFormsNewSignPattern hsq σ
  have hcard : (13 : ℕ).primeFactors.card = 1 := by
    rw [(by decide : Nat.Prime 13).primeFactors, Finset.card_singleton]
  have hval : (6 * (2 : ℝ) ^ (13 : ℕ).primeFactors.card) / (gamma0PsiNew 13 : ℝ) = 1 := by
    rw [hcard, gamma0PsiNew_thirteen]; norm_num
  exact hval ▸ hd

/-- At prime level $N = 13$, no Atkin–Lehner sign pattern $\sigma$ yields a surjective newspace
dimension sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(13))\}_{k \ge 1}$. -/
theorem not_forall_exists_finrank_cuspFormsNewSignPattern_thirteen (hsq : Squarefree 13)
    (σ : AtkinLehnerSignPattern 13) :
    ¬ ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) = n := by
  rw [forall_exists_finrank_cuspFormsNewSignPattern_iff hsq σ]
  rintro (hmem | hspor)
  · exact absurd hmem (by decide)
  · have hfst : (13 : ℕ) ∈ sporadicNewSignPatterns.image Prod.fst :=
      Finset.mem_image_of_mem Prod.fst hspor
    exact absurd hfst (by decide +kernel)

/-- At prime level $N = 13$, no Atkin–Lehner sign pattern $\sigma$ yields a newspace dimension
sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(13))\}_{k \ge 1}$ attaining
every natural number uniquely, despite having multiset density $1$. -/
theorem not_forall_existsUnique_finrank_cuspFormsNewSignPattern_thirteen (hsq : Squarefree 13)
    (σ : AtkinLehnerSignPattern 13) :
    ¬ ∀ n : ℕ, ∃! k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) = n := fun h ↦
  not_forall_exists_finrank_cuspFormsNewSignPattern_thirteen hsq σ fun n ↦ (h n).exists

/-- Combined Section 6 Discussion witness at squarefree level $N = 13$: for every Atkin–Lehner sign
pattern $\sigma$, $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(13))\}_{k \ge 1}$ has
multiset density $1$ yet fails to attain every natural number. -/
theorem cuspFormsNewSignPattern_thirteen_density_one_not_forall_exists (hsq : Squarefree 13)
    (σ : AtkinLehnerSignPattern 13) :
    HasMultisetDensity
        (fun k ↦ Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ)))) 1 ∧
      ¬ ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
        Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) = n :=
  ⟨hasMultisetDensity_one_cuspFormsNewSignPattern_thirteen hsq σ,
    not_forall_exists_finrank_cuspFormsNewSignPattern_thirteen hsq σ⟩

end NewspaceDensityOneCounterexample

end Papers.arxiv_2507_12340
