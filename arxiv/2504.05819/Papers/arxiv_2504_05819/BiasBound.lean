module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.Estimator

/-!
# Tikhonov Bias Quadratic Form Bound (Lemma 3.3)

This module formalizes Lemma 3.3 of Jirak, Kneip, Meister, and Pahl: bounding
the Tikhonov quadratic form $\mathbf{G}^\dagger \mathcal{S} \mathbf{G}$ of the basis Taylor
coefficients in terms of the operator norms of the Fréchet derivatives $g^{(k)}(x; \cdot)$,
along with its $\beta$-truncated variant for smoothness order $\beta \le K$.

## Main declarations

* `Papers.arxiv_2504_05819.taylorCoeff_quadForm_tikhonov_le`: Lemma 3.3 upper bound on
  $\mathbf{G}^\dagger \mathcal{S} \mathbf{G}$.
* `Papers.arxiv_2504_05819.truncTaylorCoeffVec_quadForm_tikhonov_le`: truncated Lemma 3.3 bound
  for smoothness order $\beta \le K$.

## Source correspondence

* Section 3, Lemma 3.3 (`main.tex`, lines 197–204).
* Section 5 (`main.tex`, lines 462–474): multinomial-sum proof of Lemma 3.3.
-/

public section

noncomputable section

open scoped Topology BigOperators Finset Matrix

namespace Papers.arxiv_2504_05819

section BiasBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma 3.3: upper bound on the Tikhonov bias quadratic form
$\mathbf{G}^\dagger \mathcal{S} \mathbf{G}$ in terms of the Fréchet derivative operator
norms $\|g^{(k)}(x; \cdot)\|$. -/
theorem taylorCoeff_quadForm_tikhonov_le (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) :
    (∑ k : multiIndexSet J K,
      taylorCoeff g x φ k.1 *
        (tikhonovMatrix J K *ᵥ (taylorCoeff g x φ ∘ Subtype.val)) k) ≤
      ∑ d ∈ Finset.range K,
        (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2 := by
  have hdiag :
      (∑ k : multiIndexSet J K,
        taylorCoeff g x φ k.1 *
          (tikhonovMatrix J K *ᵥ (taylorCoeff g x φ ∘ Subtype.val)) k) =
      ∑ k ∈ multiIndexSet J K,
        (taylorCoeff g x φ k) ^ 2 * ((Nat.multinomial Finset.univ k : ℝ)⁻¹) := by
    have h1 : ∀ k : multiIndexSet J K,
        taylorCoeff g x φ k.1 *
          (tikhonovMatrix J K *ᵥ (taylorCoeff g x φ ∘ Subtype.val)) k =
        (taylorCoeff g x φ k.1) ^ 2 * ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹) := by
      intro k
      simp only [tikhonovMatrix_def, Matrix.mulVec_diagonal, Function.comp_apply]
      ring
    simp_rw [h1]
    exact Finset.sum_attach (multiIndexSet J K) fun k ↦
      (taylorCoeff g x φ k) ^ 2 * ((Nat.multinomial Finset.univ k : ℝ)⁻¹)
  rw [hdiag, multiIndexSet_eq_biUnion_piAntidiag, Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun d _ ↦ ?_
    have hterm_le : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
        (taylorCoeff g x φ k) ^ 2 * ((Nat.multinomial Finset.univ k : ℝ)⁻¹) ≤
          ‖iteratedFDeriv ℝ d g x‖ ^ 2 / ((d.factorial : ℝ) ^ 2) *
            (Nat.multinomial Finset.univ k : ℝ) := by
      intro k hk
      rw [Finset.mem_piAntidiag] at hk
      have hdeg : multiIndexDeg k = d := by
        rw [multiIndexDeg_def]
        exact hk.1
      subst hdeg
      have hop : |iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k)| ≤
          ‖iteratedFDeriv ℝ (multiIndexDeg k) g x‖ := by
        rw [← Real.norm_eq_abs]
        refine ((iteratedFDeriv ℝ (multiIndexDeg k) g x).le_opNorm _).trans ?_
        have hunit : ∏ i : Fin (multiIndexDeg k), ‖repeatedBasisTuple φ k i‖ = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [repeatedBasisTuple_def]
          exact φ.orthonormal.1 _
        rw [hunit, mul_one]
      have hsq_num :
          (iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k)) ^ 2 ≤
            ‖iteratedFDeriv ℝ (multiIndexDeg k) g x‖ ^ 2 := by
        nlinarith [abs_nonneg (iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k)),
          sq_abs (iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k))]
      have hprod_pos : (0 : ℝ) < ∏ l : Fin J, ((k l).factorial : ℝ) :=
        Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hmult_pos : (0 : ℝ) < (Nat.multinomial Finset.univ k : ℝ) := by
        have hspec := Nat.multinomial_spec Finset.univ k
        have hfact_pos : 0 < (multiIndexDeg k).factorial := Nat.factorial_pos _
        rw [multiIndexDeg_def, ← hspec] at hfact_pos
        exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hfact_pos)
      have hspec_real :
          (∏ l : Fin J, ((k l).factorial : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
            ((multiIndexDeg k).factorial : ℝ) := by
        rw [multiIndexDeg_def]
        exact_mod_cast Nat.multinomial_spec Finset.univ k
      rw [taylorCoeff_def, div_pow]
      calc
        (iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k)) ^ 2 /
            (∏ l : Fin J, ((k l).factorial : ℝ)) ^ 2 *
              ((Nat.multinomial Finset.univ k : ℝ)⁻¹) ≤
          ‖iteratedFDeriv ℝ (multiIndexDeg k) g x‖ ^ 2 /
            (∏ l : Fin J, ((k l).factorial : ℝ)) ^ 2 *
              ((Nat.multinomial Finset.univ k : ℝ)⁻¹) := by
          gcongr
        _ = ‖iteratedFDeriv ℝ (multiIndexDeg k) g x‖ ^ 2 /
              (((multiIndexDeg k).factorial : ℝ) ^ 2) *
              (Nat.multinomial Finset.univ k : ℝ) := by
          rw [← hspec_real]
          have hp_ne : (∏ l : Fin J, ((k l).factorial : ℝ)) ≠ 0 := hprod_pos.ne'
          have hm_ne : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 := hmult_pos.ne'
          field_simp [hp_ne, hm_ne]
    calc
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
          (taylorCoeff g x φ k) ^ 2 * ((Nat.multinomial Finset.univ k : ℝ)⁻¹) ≤
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
          ‖iteratedFDeriv ℝ d g x‖ ^ 2 / ((d.factorial : ℝ) ^ 2) *
            (Nat.multinomial Finset.univ k : ℝ) := Finset.sum_le_sum hterm_le
      _ = ‖iteratedFDeriv ℝ d g x‖ ^ 2 / ((d.factorial : ℝ) ^ 2) *
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
              (Nat.multinomial Finset.univ k : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2 := by
          have hmult_sum :=
            Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin J))
              (fun _ : Fin J ↦ (1 : ℝ)) d
          simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at hmult_sum
          rw [← hmult_sum]
          ring
  · intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_piAntidiag] at hk1 hk2
    exact hne (hk1.1.symm.trans hk2.1)

/-- Truncated version of Lemma 3.3 for smoothness order `β ≤ K`. -/
theorem truncTaylorCoeffVec_quadForm_tikhonov_le (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    {J K β : ℕ} (hβK : β ≤ K) :
    (∑ k : multiIndexSet J K,
      truncTaylorCoeffVec g x φ J K β k *
        (tikhonovMatrix J K *ᵥ truncTaylorCoeffVec g x φ J K β) k) ≤
      ∑ d ∈ Finset.range β,
        (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2 := by
  have hdiag :
      (∑ k : multiIndexSet J K,
        truncTaylorCoeffVec g x φ J K β k *
          (tikhonovMatrix J K *ᵥ truncTaylorCoeffVec g x φ J K β) k) =
      ∑ k : multiIndexSet J β,
        taylorCoeff g x φ k.1 *
          (tikhonovMatrix J β *ᵥ (taylorCoeff g x φ ∘ Subtype.val)) k := by
    have h1 : ∀ k : multiIndexSet J K,
        truncTaylorCoeffVec g x φ J K β k *
          (tikhonovMatrix J K *ᵥ truncTaylorCoeffVec g x φ J K β) k =
        if multiIndexDeg k.1 < β then
          (taylorCoeff g x φ k.1) ^ 2 * ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹)
        else 0 := by
      intro k
      simp only [tikhonovMatrix_def, Matrix.mulVec_diagonal, truncTaylorCoeffVec_def]
      split_ifs <;> ring
    have h2 : ∀ k : multiIndexSet J β,
        taylorCoeff g x φ k.1 *
          (tikhonovMatrix J β *ᵥ (taylorCoeff g x φ ∘ Subtype.val)) k =
        (taylorCoeff g x φ k.1) ^ 2 * ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹) := by
      intro k
      simp only [tikhonovMatrix_def, Matrix.mulVec_diagonal, Function.comp_apply]
      ring
    simp_rw [h1, h2]
    change (∑ k ∈ (multiIndexSet J K).attach,
        if multiIndexDeg k.1 < β then
          (taylorCoeff g x φ k.1) ^ 2 * ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹)
        else 0) =
      ∑ k ∈ (multiIndexSet J β).attach,
        (taylorCoeff g x φ k.1) ^ 2 * ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹)
    rw [Finset.sum_attach (multiIndexSet J β) (fun k ↦
      (taylorCoeff g x φ k) ^ 2 * ((Nat.multinomial Finset.univ k : ℝ)⁻¹))]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hk
      exact mem_multiIndexSet_iff.mpr hk
    · intro k₁ _ k₂ _ hval
      exact Subtype.ext hval
    · intro k hk
      rw [mem_multiIndexSet_iff] at hk
      refine ⟨⟨k, mem_multiIndexSet_iff.mpr (lt_of_lt_of_le hk hβK)⟩, ?_, rfl⟩
      simp [hk]
  rw [hdiag]
  exact taylorCoeff_quadForm_tikhonov_le g x φ J β

end BiasBound

end Papers.arxiv_2504_05819
