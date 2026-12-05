module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02432.EisensteinBridge
public import Papers.arxiv_2502_02432.QuasimodularGenera
public import Papers.arxiv_2502_02432.RamanujanTwist

/-!
# Source Statement Discrepancies and Counterexamples

This module formalizes compiling counterexamples and disproofs under standard Lean axioms for four
statement discrepancies in `GenusJacobi_Revision.tex`:

1. **Section 1, equation `(1.20)` (line 468)**: $E_{2j}(\tau)$ is written as
   $\frac{2j}{B_{2j}} G_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty \sigma_{2j-1}(n) q^n$.
   Under equation `(1.10)`, $G_{2j}(\tau) = -\frac{B_{2j}}{2j} + 2 \sum_{n=1}^\infty
   \sigma_{2j-1}(n) q^n$, so the middle expression `eisensteinE_lhs` equals the negative of the
   canonical normalized Eisenstein series `eisensteinE`
   (`errata_eisensteinE_lhs_eq_neg`, `errata_eisensteinE_lhs_one_ne`).
2. **Section 1, Theorem 1.5(1)–(2) (lines 489–501)**: with the canonical normalized Eisenstein
   series `eisensteinE`, Theorem 1.5(1) holds verbatim (`thm_1_5_ramanujanU_eq`), while printed
   Theorem 1.5(2), $\widehat{\mathcal{A}}_k(\tau) = (-1)^k \mathrm{Tr}_k^{(E)}(|\phi_U|; \tau)$,
   fails at $k = 1$, $\tau = i$ (`thm_1_5_part2_disproof_at_one_I`, `thm_1_5_part2_disproof`).
   Moreover, no choice of function $E : \mathbb{N} \to \mathbb{H} \to \mathbb{C}$ satisfies both
   printed parts (1) and (2) simultaneously (`thm_1_5_joint_inconsistency`), while the standing
   hypotheses are non-vacuously inhabited (`thm_1_5_standing_hypotheses_nonvacuous`).
3. **Section 1, equation `(1.18)` (line 423)**: $\phi_L(\lambda)$ is printed with exponent $m_k$
   instead of $m_j$. At $k = 2$ and $\lambda = (1, 1)$, the literal formula evaluates to $1/2$
   instead of $8 = \beta_L^\star((1, 1))$ (`errata_phiL_literal_ne`).
4. **Section 2.1 (line 571)**: $\theta(z; \tau)$ is restated as $\sum_{n \in \mathbb{Z}} u^n
   q^{n^2}$ in place of $\sum_{n \in \mathbb{Z}} u^n q^{n^2 / 2}$ from Section 1 (line 267). At
   $z = 0$ and $\tau = i$, the $q^{n^2}$ series is strictly smaller than the Section 1 theta
   function (`errata_jacobiTheta_sq_ne`).

## Main declarations

* `Papers.arxiv_2502_02432.eisensteinE_lhs`,
  `Papers.arxiv_2502_02432.errata_eisensteinE_lhs_eq_neg`,
  `Papers.arxiv_2502_02432.errata_eisensteinE_lhs_one_ne`: sign discrepancy in `(1.20)`.
* `Papers.arxiv_2502_02432.thm_1_5_part2_disproof_at_one_I`,
  `Papers.arxiv_2502_02432.thm_1_5_part2_disproof`,
  `Papers.arxiv_2502_02432.thm_1_5_joint_inconsistency`,
  `Papers.arxiv_2502_02432.thm_1_5_standing_hypotheses_nonvacuous`: disproof of printed
  Theorem 1.5(2), convention-independent joint inconsistency of Theorem 1.5(1)–(2), and
  non-vacuity witness.
* `Papers.arxiv_2502_02432.phiL_literal`, `Papers.arxiv_2502_02432.errata_phiL_literal_ne`:
  exponent discrepancy in `(1.18)`.
* `Papers.arxiv_2502_02432.jacobiThetaSq`, `Papers.arxiv_2502_02432.errata_jacobiTheta_sq_ne`:
  quadratic $q$-exponent discrepancy in Section 2.1.

## Source correspondence

Corresponds to Section 1 (equations `(1.10)`, `(1.18)`, `(1.20)`, and Theorem 1.5) and Section 2.1
(line 571 and Proposition 2.1) of `GenusJacobi_Revision.tex`.

## Formalization notes

This module records formal counterexamples and disproofs for the four statement discrepancies
documented above in `GenusJacobi_Revision.tex`. See `Papers.arxiv_2502_02432.RamanujanTwist`
for Theorem 1.5(1) and the sharp repaired forms of Theorem 1.5(2), and
`Papers.arxiv_2502_02432.ModularDefs` for the canonical definitions of `eisensteinE`, `phiL`,
and `jacobiThetaStd`.
-/

public section

namespace Papers.arxiv_2502_02432

open Complex Finset
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma ModularForm Nat Real UpperHalfPlane

/-! ### 1. Sign Discrepancy in Equation `(1.20)` -/

noncomputable section EisensteinSignErratum

/-- Middle expression $\frac{2j}{B_{2j}} G_{2j}(\tau)$ printed in equation `(1.20)` of
`GenusJacobi_Revision.tex` (line 468). -/
def eisensteinE_lhs (j : ℕ) (τ : ℍ) : ℂ :=
  (2 * (j : ℂ) / (bernoulli (2 * j) : ℂ)) * eisensteinG j τ

/-- Definitional formula for `eisensteinE_lhs`. -/
theorem eisensteinE_lhs_def (j : ℕ) (τ : ℍ) :
    eisensteinE_lhs j τ = (2 * (j : ℂ) / (bernoulli (2 * j) : ℂ)) * eisensteinG j τ := by rfl

/-- Given `eisensteinG` from equation `(1.10)`, the middle expression `eisensteinE_lhs j τ` in
`(1.20)` is the negative of the canonical normalized Eisenstein series `eisensteinE j τ` for
every $j \ge 1$ and $\tau \in \mathbb{H}$. -/
theorem errata_eisensteinE_lhs_eq_neg {j : ℕ} (hj : 1 ≤ j) (τ : ℍ) :
    eisensteinE_lhs j τ = -eisensteinE j τ := by
  rw [eisensteinE_lhs_def, eisensteinE_eq_neg_div_bernoulli_mul_eisensteinG hj τ]
  ring

/-- Counterexample at $j = 1$ and $\tau = i$: `eisensteinE_lhs 1 i` and `eisensteinE 1 i` are
unequal ($-3/\pi \neq 3/\pi$). -/
theorem errata_eisensteinE_lhs_one_ne :
    eisensteinE_lhs 1 UpperHalfPlane.I ≠ eisensteinE 1 UpperHalfPlane.I := by
  rw [errata_eisensteinE_lhs_eq_neg le_rfl, eisensteinE_one_eq_E2]
  intro h
  have h2 : (2 : ℂ) * EisensteinSeries.E2 UpperHalfPlane.I = 0 := by
    linear_combination -h
  exact E2_I_ne_zero ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

end EisensteinSignErratum

/-! ### 2. Disproof of Printed Theorem 1.5(2) and Joint Inconsistency of Theorem 1.5(1)–(2) -/

noncomputable section Theorem1_5Disproof

private lemma partMultiplicity_one_eq_one (μ : (1 : ℕ).Partition) :
    TauCeti.partMultiplicity μ 1 = 1 := by
  have hpart : μ = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
  simp only [hpart, TauCeti.partMultiplicity_eq_count, Nat.Partition.indiscrete_parts one_ne_zero,
    Multiset.count_singleton_self]

private lemma phiU_partition_one (μ : (1 : ℕ).Partition) : phiU μ = 1 / 24 := by
  rw [phiU_def, Finset.Icc_self, Finset.prod_singleton, partMultiplicity_one_eq_one μ,
    bernoulli_two]
  norm_num [Nat.factorial]

private lemma aHatQuasimodular_one_eq (τ : ℍ) :
    aHatQuasimodular 1 τ = (1 / 24 : ℂ) * eisensteinE 1 τ := by
  rw [thm_1_5_aHat_eq_partitionTraceE 1 le_rfl τ, partitionTraceE_of_pos _ le_rfl,
    Fintype.sum_unique, partitionEisensteinE_def, Finset.Icc_self, Finset.prod_singleton,
    partMultiplicity_one_eq_one, phiU_partition_one]
  push_cast
  ring

private lemma ramanujanU_one_eq_eisensteinE (τ : ℍ) :
    ramanujanU 1 (cexp (2 * π * Complex.I * (τ : ℂ))) = eisensteinE 1 τ := by
  rw [thm_1_5_ramanujanU_eq 1 le_rfl τ, partitionTraceE_of_pos _ le_rfl, Fintype.sum_unique,
    partitionEisensteinE_def, Finset.Icc_self, Finset.prod_singleton, partMultiplicity_one_eq_one,
    phiU_partition_one]
  norm_num [Nat.factorial]
  ring

/-- Disproof of printed Theorem 1.5(2) at $k = 1$ and $\tau = i$: the left-hand side
$\widehat{\mathcal{A}}_1(i)$ equals $\frac{1}{24} E_2(i) = \frac{1}{8\pi}$, whereas the printed
right-hand side $(-1)^1 \mathrm{Tr}_1^{(E)}(|\phi_U|; i)$ equals $-\frac{1}{24} E_2(i) =
-\frac{1}{8\pi}$. -/
theorem thm_1_5_part2_disproof_at_one_I :
    aHatQuasimodular 1 UpperHalfPlane.I ≠
      (-1 : ℂ) ^ 1 * partitionTraceE (fun μ ↦ ((|phiU μ| : ℚ) : ℂ)) 1 UpperHalfPlane.I := by
  rw [aHatQuasimodular_one_eq, partitionTraceE_of_pos _ le_rfl, Fintype.sum_unique,
    partitionEisensteinE_def, Finset.Icc_self, Finset.prod_singleton, partMultiplicity_one_eq_one,
    phiU_partition_one, eisensteinE_one_eq_E2]
  intro h
  have h0 : EisensteinSeries.E2 UpperHalfPlane.I = 0 := by
    have h' : (1 / 24 : ℂ) * EisensteinSeries.E2 UpperHalfPlane.I =
        -(1 / 24 : ℂ) * EisensteinSeries.E2 UpperHalfPlane.I := by
      simpa [abs_of_pos (by norm_num : (0 : ℚ) < 1 / 24)] using h
    linear_combination 12 * h'
  exact E2_I_ne_zero h0

/-- Refutation of the universally quantified printed Theorem 1.5(2) on the canonical normalized
Eisenstein series `eisensteinE`. -/
theorem thm_1_5_part2_disproof :
    ¬ (∀ (k : ℕ), 1 ≤ k → ∀ τ : ℍ,
      aHatQuasimodular k τ =
        (-1 : ℂ) ^ k * partitionTraceE (fun μ ↦ ((|phiU μ| : ℚ) : ℂ)) k τ) :=
  fun h ↦ thm_1_5_part2_disproof_at_one_I (h 1 le_rfl UpperHalfPlane.I)

/-- Convention-independent joint inconsistency of printed Theorem 1.5(1) and Theorem 1.5(2): no
function $E : \mathbb{N} \to \mathbb{H} \to \mathbb{C}$ simultaneously satisfies both printed
identities for all $k \ge 1$ and $\tau \in \mathbb{H}$. -/
theorem thm_1_5_joint_inconsistency :
    ¬ ∃ E : ℕ → ℍ → ℂ,
      (∀ (k : ℕ), 1 ≤ k → ∀ τ : ℍ,
        ramanujanU k (cexp (2 * π * Complex.I * (τ : ℂ))) =
          (4 : ℂ) ^ k * ((2 * k + 1).factorial : ℂ) *
            ∑ μ : k.Partition,
              (phiU μ : ℂ) * ∏ j ∈ Finset.Icc 1 k, E j τ ^ TauCeti.partMultiplicity μ j) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ τ : ℍ,
        aHatQuasimodular k τ =
          (-1 : ℂ) ^ k *
            ∑ μ : k.Partition,
              ((|phiU μ| : ℚ) : ℂ) *
                ∏ j ∈ Finset.Icc 1 k, E j τ ^ TauCeti.partMultiplicity μ j) := by
  rintro ⟨E, h1, h2⟩
  have h1I := h1 1 le_rfl UpperHalfPlane.I
  rw [ramanujanU_one_eq_eisensteinE, Fintype.sum_unique, Finset.Icc_self, Finset.prod_singleton,
    partMultiplicity_one_eq_one, phiU_partition_one] at h1I
  have hE1 : E 1 UpperHalfPlane.I = eisensteinE 1 UpperHalfPlane.I := by
    norm_num [Nat.factorial] at h1I
    linear_combination -h1I
  have h2I := h2 1 le_rfl UpperHalfPlane.I
  rw [aHatQuasimodular_one_eq, Fintype.sum_unique, Finset.Icc_self, Finset.prod_singleton,
    partMultiplicity_one_eq_one, phiU_partition_one, hE1, eisensteinE_one_eq_E2] at h2I
  have h0 : EisensteinSeries.E2 UpperHalfPlane.I = 0 := by
    have h2I' : (1 / 24 : ℂ) * EisensteinSeries.E2 UpperHalfPlane.I =
        -(1 / 24 : ℂ) * EisensteinSeries.E2 UpperHalfPlane.I := by
      simpa [abs_of_pos (by norm_num : (0 : ℚ) < 1 / 24)] using h2I
    linear_combination 12 * h2I'
  exact E2_I_ne_zero h0

/-- Non-vacuity witness for the standing domain of Theorem 1.5: at $k = 1$ and $\tau = i$,
both $E_2(i) = 3 / \pi$ and $\widehat{\mathcal{A}}_1(i) = 1 / (8\pi)$ are nonzero. -/
theorem thm_1_5_standing_hypotheses_nonvacuous :
    ∃ (k : ℕ) (τ : ℍ), 1 ≤ k ∧ eisensteinE k τ ≠ 0 ∧ aHatQuasimodular k τ ≠ 0 := by
  refine ⟨1, UpperHalfPlane.I, le_rfl, ?_, ?_⟩
  · rw [eisensteinE_one_eq_E2]
    exact E2_I_ne_zero
  · rw [aHatQuasimodular_one_eq, eisensteinE_one_eq_E2]
    exact mul_ne_zero (by norm_num) E2_I_ne_zero

end Theorem1_5Disproof

/-! ### 3. Exponent Discrepancy in Equation `(1.18)` for $\phi_L(\lambda)$ -/

section PhiLExponentErratum

/-- Literal formula for $\phi_L(\lambda)$ printed in equation `(1.18)` (line 423) with exponent
$m_k$ instead of $m_j$. -/
def phiL_literal {k : ℕ} (μ : k.Partition) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k,
    ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
      (((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 2)) / ((2 * j).factorial : ℚ)) ^
        TauCeti.partMultiplicity μ k

/-- Definitional formula for `phiL_literal`. -/
theorem phiL_literal_def {k : ℕ} (μ : k.Partition) :
    phiL_literal μ =
      ∏ j ∈ Finset.Icc 1 k,
        ((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
          (((4 : ℚ) ^ j * ((4 : ℚ) ^ j - 2)) / ((2 * j).factorial : ℚ)) ^
            TauCeti.partMultiplicity μ k := by rfl

/-- The partition $(1, 1) \vdash 2$ used as a counterexample to equation `(1.18)`. -/
def partTwoOnes : (2 : ℕ).Partition :=
  Nat.Partition.ofSums 2 {1, 1} (by decide)

private lemma partTwoOnes_parts : partTwoOnes.parts = {1, 1} := by
  simp only [partTwoOnes, Nat.Partition.ofSums, Multiset.filter_eq_self]
  decide

/-- Counterexample at $k = 2$ and $\lambda = (1, 1) \vdash 2$: the literal formula `phiL_literal`
evaluates to $1/2$, whereas the true Bernoulli-modified coefficient `bernoulliModifiedCoeff
formalLSeries` is `phiL = 8`. -/
theorem errata_phiL_literal_ne :
    phiL_literal partTwoOnes ≠ bernoulliModifiedCoeff formalLSeries partTwoOnes := by
  rw [bernoulliModifiedCoeff_formalLSeries, phiL_literal_def, phiL_def,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [TauCeti.partMultiplicity_eq_count, partTwoOnes_parts]
  norm_num [Nat.factorial]

end PhiLExponentErratum

/-! ### 4. Exponent Discrepancy in Section 2.1 for $\theta(z; \tau)$ -/

noncomputable section ThetaExponentErratum

/-- Literal series $\sum_{n \in \mathbb{Z}} u^n q^{n^2}$ printed in Section 2.1 (line 571) with
$q^{n^2}$ in place of $q^{n^2 / 2}$ from Section 1 (line 267). -/
def jacobiThetaSq (z : ℂ) (τ : ℍ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * Complex.I * n * z + 2 * π * Complex.I * n ^ 2 * τ)

/-- Definitional formula for `jacobiThetaSq`. -/
theorem jacobiThetaSq_def (z : ℂ) (τ : ℍ) :
    jacobiThetaSq z τ =
      ∑' n : ℤ, cexp (2 * π * Complex.I * n * z + 2 * π * Complex.I * n ^ 2 * τ) := by rfl

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2) := by
  have hr0 : 0 ≤ Real.exp (-c) := Real.exp_nonneg _
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable fun m : ℕ ↦ Real.exp (-c) ^ m := summable_geometric_of_lt_one hr0 hr1
  have hpos : Summable fun m : ℕ ↦ Real.exp (-c * ((m : ℤ) : ℝ) ^ 2) := by
    refine hnat.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun m ↦ ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero m
    push_cast
    nlinarith
  have hneg : Summable fun m : ℕ ↦ Real.exp (-c * ((-((m : ℤ) + 1)) : ℝ) ^ 2) := by
    refine ((summable_nat_add_iff 1).mpr hpos).congr fun m ↦ ?_
    push_cast
    ring_nf
  let e : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      invFun := fun | Sum.inl n => (n : ℤ) | Sum.inr n => -((n : ℤ) + 1)
      left_inv := fun | .ofNat _ => rfl | .negSucc _ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  have hneg' : Summable (((fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) ∘ e.symm) ∘ Sum.inr) :=
    hneg.congr fun m ↦ by dsimp [e]; push_cast; ring_nf
  have hsum : Summable ((fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) ∘ e.symm) :=
    Summable.sum ((fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) ∘ e.symm) hpos hneg'
  exact e.symm.summable_iff.mp hsum

private lemma tsum_exp_neg_two_pi_lt_tsum_exp_neg_pi :
    (∑' n : ℤ, Real.exp (-2 * π * (n : ℝ) ^ 2)) <
      ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2) := by
  let f : ℤ → ℝ := fun n ↦ Real.exp (-2 * π * (n : ℝ) ^ 2)
  let g : ℤ → ℝ := fun n ↦ Real.exp (-π * (n : ℝ) ^ 2)
  have hf0 : Summable fun n : ℤ ↦ Real.exp (-(2 * π) * (n : ℝ) ^ 2) :=
    summable_exp_neg_mul_int_sq (mul_pos two_pos Real.pi_pos)
  have hf : Summable f := hf0.congr fun n ↦ by dsimp [f]; ring_nf
  have hg : Summable g := summable_exp_neg_mul_int_sq Real.pi_pos
  have hfg : ∀ n : ℤ, f n ≤ g n := fun n ↦ Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  let e : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      invFun := fun | Sum.inl n => (n : ℤ) | Sum.inr n => -((n : ℤ) + 1)
      left_inv := fun | .ofNat _ => rfl | .negSucc _ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  have hfnat : Summable fun m : ℕ ↦ f m := hf.comp_injective Nat.cast_injective
  have hgnat : Summable fun m : ℕ ↦ g m := hg.comp_injective Nat.cast_injective
  have hfneg : Summable fun m : ℕ ↦ f (-(m + 1 : ℤ)) :=
    hf.comp_injective fun a b h ↦ by omega
  have hgneg : Summable fun m : ℕ ↦ g (-(m + 1 : ℤ)) :=
    hg.comp_injective fun a b h ↦ by omega
  have hsplit_f : (∑' n : ℤ, f n) = (∑' m : ℕ, f m) + (∑' m : ℕ, f (-(m + 1 : ℤ))) := by
    rw [← e.symm.tsum_eq f]
    exact hfnat.tsum_sum hfneg
  have hsplit_g : (∑' n : ℤ, g n) = (∑' m : ℕ, g m) + (∑' m : ℕ, g (-(m + 1 : ℤ))) := by
    rw [← e.symm.tsum_eq g]
    exact hgnat.tsum_sum hgneg
  have hpos_lt : (∑' m : ℕ, f m) < ∑' m : ℕ, g m := by
    rw [hfnat.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hfnat).tsum_eq_zero_add,
      hgnat.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hgnat).tsum_eq_zero_add]
    refine add_lt_add_of_le_of_lt (hfg 0) (add_lt_add_of_lt_of_le ?_ ?_)
    · dsimp [f, g]
      exact Real.exp_lt_exp.mpr (by norm_num; linarith [Real.pi_pos])
    · exact ((summable_nat_add_iff 2).mpr hfnat).tsum_le_tsum (fun m ↦ hfg _)
        ((summable_nat_add_iff 2).mpr hgnat)
  have hneg_le : (∑' m : ℕ, f (-(m + 1 : ℤ))) ≤ ∑' m : ℕ, g (-(m + 1 : ℤ)) :=
    hfneg.tsum_le_tsum (fun m ↦ hfg _) hgneg
  rw [hsplit_f, hsplit_g]
  linarith

/-- Counterexample at $z = 0$ and $\tau = i$: `jacobiThetaSq 0 i` has strictly smaller real
terms $e^{-2\pi n^2} \le e^{-\pi n^2}$ (strict at $n = 1$) than the Section 1 theta function
`jacobiThetaStd 0 i = ∑' n : ℤ, e^{-\pi n^2}`, so the two definitions disagree. -/
theorem errata_jacobiTheta_sq_ne :
    jacobiThetaSq 0 UpperHalfPlane.I ≠ jacobiThetaStd 0 UpperHalfPlane.I := by
  have hterm_sq : ∀ n : ℤ,
      cexp (2 * π * Complex.I * n * 0 + 2 * π * Complex.I * n ^ 2 * (UpperHalfPlane.I : ℂ)) =
        ((Real.exp (-2 * π * (n : ℝ) ^ 2) : ℝ) : ℂ) := fun n ↦ by
    have harg :
        2 * (π : ℂ) * Complex.I * (n : ℂ) * 0 +
            2 * (π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ) =
          ((-2 * π * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [UpperHalfPlane.coe_I]
      push_cast
      linear_combination 2 * (π : ℂ) * (n : ℂ) ^ 2 * Complex.I_sq
    rw [harg, Complex.ofReal_exp]
  have hterm_std : ∀ n : ℤ,
      cexp (2 * π * Complex.I * n * 0 + π * Complex.I * n ^ 2 * (UpperHalfPlane.I : ℂ)) =
        ((Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ) := fun n ↦ by
    have harg :
        2 * (π : ℂ) * Complex.I * (n : ℂ) * 0 +
            (π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ) =
          ((-π * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [UpperHalfPlane.coe_I]
      push_cast
      linear_combination (π : ℂ) * (n : ℂ) ^ 2 * Complex.I_sq
    rw [harg, Complex.ofReal_exp]
  rw [jacobiThetaSq_def, jacobiThetaStd_eq_tsum]
  simp_rw [hterm_sq, hterm_std, ← Complex.ofReal_tsum]
  exact fun h ↦ tsum_exp_neg_two_pi_lt_tsum_exp_neg_pi.ne (Complex.ofReal_injective h)

end ThetaExponentErratum

end Papers.arxiv_2502_02432

end
