module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Shireen K. Manchingal,
   Fabio Cuzzolin, "Credal and Interval Deep Evidential Classifications", arXiv:2512.05526 (v1),
   https://arxiv.org/abs/2512.05526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05526.IDECVariance

/-!
# Formalization Notes Counterexamples and End-to-End Pipeline Non-Vacuity Witnesses

This module proves formal counterexamples on genuine normalizing-flow and interval-of-measures
carriers for the four mathematical discrepancies in Caprio, Manchingal, and Cuzzolin,
*Credal and Interval Deep Evidential Classifications* (`arXiv:2512.05526v1`), together with
joint intended-domain non-vacuity witnesses exercising the complete CDEC and IDEC pipelines under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_05526.erratumUniformMaxVar_fin3_nf_witness`,
  `Papers.arxiv_2512_05526.erratumUniformMaxVar_forall_ge_three`: refutation of the claim
  (`aoas-sample.tex:907, 920-922`) that `Cat(1 / k)` maximizes Categorical variance and bounds
  `idecTU π d` in Algorithm 2, on a positive `Fin 3` NF witness and uniformly for all `k ≥ 3`
  with strictly positive counts `n > 0` and NF densities `q > 0`.
* `Papers.arxiv_2512_05526.erratumEqD_fin2_nf_witness`,
  `Papers.arxiv_2512_05526.erratumEqD_forall_of_lt_weights`,
  `Papers.arxiv_2512_05526.erratumEqD_gamma_one`,
  `Papers.arxiv_2512_05526.erratumAugHDR_at_one`,
  `Papers.arxiv_2512_05526.erratumAugHDR_at_zero_zeroWeight`,
  `Papers.arxiv_2512_05526.erratumAugHDR_exInt_gamma_one`: refutation of the unconditional
  solvability of the `d*` equation (`aoas-sample.tex:851-857`) and the boundary behavior of
  the augmented HDR (`aoas-sample.tex:845-851`) at `cov = 1` and `γ ∈ {0, 1}` together with
  their repairs via `repairedHDR` and `repairedDStar`.
* `Papers.arxiv_2512_05526.erratumConservativeness_fin2_nf_witness`: refutation of the
  unconditional equalities `lowerProb ... = 1 - γ` and the Appendix E conservativeness identity
  (`aoas-sample.tex:1097-1100`) for arbitrary `d ≥ 0` on discrete label sets.
* `Papers.arxiv_2512_05526.corEquiv_2Y_counterexample_in_interval`,
  `Papers.arxiv_2512_05526.corEquiv_2Y_counterexample_arbitrary`: refutation of the
  `2 * |Y|`-generator proof of Corollary 1 (`aoas-sample.tex:1138-1145`), showing that
  any FGCS matching `idecInterval (uniformSimplex 4) 1` requires `14 > 8` generators inside the
  interval and any arbitrary credal hull matching all subset lower probabilities of
  `idecInterval (uniformSimplex 6) 1` requires `15 > 12` generators.
* `Papers.arxiv_2512_05526.fullCDEC_pipeline_witness`,
  `Papers.arxiv_2512_05526.fullIDEC_pipeline_witness`: joint end-to-end non-vacuity witnesses
  for the CDEC and IDEC pipelines.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_05526

section ErratumOneUniformMaxVar

private def errVarN3 : Fin 3 → ℝ := ![8, 8, 8]
private def errVarQ3 : Fin 3 → ℝ := ![1, 1 / 8, 1]

private lemma errVarN3_pos (j : Fin 3) : 0 < errVarN3 j := by
  fin_cases j <;> norm_num [errVarN3]

private lemma errVarQ3_pos (j : Fin 3) : 0 < errVarQ3 j := by
  fin_cases j <;> norm_num [errVarQ3]

private noncomputable def errVarSimplex3 : StdSimplex ℝ≥0 (Fin 3) :=
  nfPredictiveSimplex (fun j ↦ (errVarN3_pos j).le) (fun j ↦ (errVarQ3_pos j).le)

private lemma errVarSimplex3_weights (j : Fin 3) :
    (errVarSimplex3.weights j : ℝ) = (![9 / 20, 1 / 10, 9 / 20] : Fin 3 → ℝ) j := by
  dsimp only [errVarSimplex3]
  rw [nfPredictiveSimplex_weights, Fin.sum_univ_three]
  fin_cases j <;> norm_num [errVarN3, errVarQ3]

private lemma errVarSimplex3_au : idecAU errVarSimplex3 = 9 / 10 := by
  rw [idecAU_def, variance_catIndex_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [catIndex_apply, errVarSimplex3_weights]
  norm_num

private lemma errVarSimplex3_sum_lt_four_fifths {T : Finset (Fin 3)} (hT : T.card < 2) :
    ∑ j ∈ T, (errVarSimplex3.weights j : ℝ) < 4 / 5 := by
  rcases (show T.card = 0 ∨ T.card = 1 by omega) with h0 | h1
  · obtain rfl := Finset.card_eq_zero.mp h0; norm_num
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton, errVarSimplex3_weights]
    fin_cases a <;> norm_num

private lemma errVarSimplex3_augHDR :
    augHDR errVarSimplex3 (1 / 5 : ℝ) = ({0, 2} : Finset (Fin 3)) := by
  obtain ⟨R, hR_hdr, hbranch⟩ := (isAugmentedHDR_iff_exists_isHDR errVarSimplex3 (1 / 5 : ℝ)
    (augHDR errVarSimplex3 (1 / 5 : ℝ))).mp
    (augHDR_isAugmentedHDR errVarSimplex3 (by norm_num))
  rw [isHDR_categoricalMeasure_iff] at hR_hdr
  have hcov02 : ∑ j ∈ ({0, 2} : Finset (Fin 3)), (errVarSimplex3.weights j : ℝ) = 9 / 10 := by
    rw [Finset.sum_pair (by decide), errVarSimplex3_weights, errVarSimplex3_weights]
    norm_num
  have hcard_le : R.card ≤ 2 := by
    simpa using hR_hdr.2 ({0, 2} : Finset (Fin 3)) (by rw [hcov02]; norm_num)
  have hcard_ge : 2 ≤ R.card := by
    by_contra hlt; push Not at hlt
    linarith [errVarSimplex3_sum_lt_four_fifths hlt, hR_hdr.1]
  have hcard2 : R.card = 2 := le_antisymm hcard_le hcard_ge
  have h1_nmem : (1 : Fin 3) ∉ R := by
    intro h1
    obtain ⟨b, hb_ne, hR_eq⟩ : ∃ b : Fin 3, b ≠ 1 ∧ R = {1, b} := by
      have hcard_er : (R.erase 1).card = 1 := by rw [Finset.card_erase_of_mem h1, hcard2]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hb_mem : b ∈ R.erase 1 := by rw [hb_eq]; exact Finset.mem_singleton_self b
      refine ⟨b, (Finset.mem_erase.mp hb_mem).1, ?_⟩
      ext x
      have hx : x ∈ R.erase 1 ↔ x = b := by rw [hb_eq, Finset.mem_singleton]
      rw [Finset.mem_erase] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx1 : x = 1
      · subst hx1; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h1⟩
      · simpa [hx1] using hx
    have hsum_R : ∑ j ∈ R, (errVarSimplex3.weights j : ℝ) =
        (errVarSimplex3.weights 1 : ℝ) + (errVarSimplex3.weights b : ℝ) := by
      rw [hR_eq, Finset.sum_pair hb_ne.symm]
    rw [errVarSimplex3_weights, errVarSimplex3_weights] at hsum_R
    have hcov := hR_hdr.1
    fin_cases b
    · norm_num at hsum_R; linarith
    · exact absurd rfl hb_ne
    · norm_num at hsum_R; linarith
  have hR_sub : R ⊆ ({0, 2} : Finset (Fin 3)) := by
    intro x hx
    have hx1 : x ≠ 1 := fun heq ↦ h1_nmem (heq ▸ hx)
    fin_cases x <;> simp at hx1 ⊢
  have hR_eq : R = ({0, 2} : Finset (Fin 3)) :=
    Finset.eq_of_subset_of_card_le hR_sub (by rw [hcard2]; decide)
  subst hR_eq
  rcases hbranch with ⟨_, heq⟩ | ⟨heq, _⟩
  · exact heq
  · rw [hcov02] at heq; norm_num at heq

/-- Explicit strictly positive `Fin 3` normalizing-flow witness refuting uniform Categorical
variance maximization: there exist `n > 0` and `q > 0` on `Fin 3` whose predictive simplex `π'`
satisfies `idecAU (uniformSimplex 3) = 2 / 3 < 9 / 10 = idecAU π'` (hence
`idecUniformMaxVar 3 d < idecTU π' d` for all `d ≥ 0`), and at `γ = 1 / 5, ε = 1 / 4` makes
`idecUniformMaxVar 3 d* - idecTU π' d* < 0` so `idecDecideNaive` abstains (`.abstainEU`) whereas
`idecDecideRepaired` returns `.predict {0, 2}` with `IsIHDR (idecInterval π' d*) (1 / 5) {0, 2}`. -/
theorem erratumUniformMaxVar_fin3_nf_witness :
    ∃ (n q : Fin 3 → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j),
      (∀ j, 0 < n j) ∧ (∀ j, 0 < q j) ∧
      let π' := nfPredictiveSimplex hn hq
      idecAU (uniformSimplex 3) < idecAU π' ∧
      (∀ d : ℝ, 0 ≤ d → idecUniformMaxVar 3 d < idecTU π' d) ∧
      let d := optimalDStar (1 / 5 : ℝ) (∑ j ∈ augHDR π' (1 / 5 : ℝ), (π'.weights j : ℝ))
      d = 5 / 4 ∧
      repairedDStar π' (1 / 5 : ℝ) = 5 / 4 ∧
      idecUniformMaxVar 3 d - idecTU π' d < 0 ∧
      idecDecideNaive π' (1 / 4 : ℝ) (1 / 5 : ℝ) = .abstainEU ∧
      idecDecideRepaired π' (1 / 4 : ℝ) (1 / 5 : ℝ) = .predict {0, 2} ∧
      IsIHDR (idecInterval π' (repairedDStar π' (1 / 5 : ℝ))) (1 / 5 : ℝ) {0, 2} := by
  refine ⟨errVarN3, errVarQ3, fun j ↦ (errVarN3_pos j).le, fun j ↦ (errVarQ3_pos j).le,
    errVarN3_pos, errVarQ3_pos, ?_⟩
  dsimp only
  change idecAU (uniformSimplex 3) < idecAU errVarSimplex3 ∧
    (∀ d : ℝ, 0 ≤ d → idecUniformMaxVar 3 d < idecTU errVarSimplex3 d) ∧
    let d := optimalDStar (1 / 5 : ℝ)
      (∑ j ∈ augHDR errVarSimplex3 (1 / 5 : ℝ), (errVarSimplex3.weights j : ℝ))
    d = 5 / 4 ∧
    repairedDStar errVarSimplex3 (1 / 5 : ℝ) = 5 / 4 ∧
    idecUniformMaxVar 3 d - idecTU errVarSimplex3 d < 0 ∧
    idecDecideNaive errVarSimplex3 (1 / 4 : ℝ) (1 / 5 : ℝ) = .abstainEU ∧
    idecDecideRepaired errVarSimplex3 (1 / 4 : ℝ) (1 / 5 : ℝ) = .predict {0, 2} ∧
    IsIHDR (idecInterval errVarSimplex3 (repairedDStar errVarSimplex3 (1 / 5 : ℝ)))
      (1 / 5 : ℝ) {0, 2}
  have hau_unif : idecAU (uniformSimplex 3) = 2 / 3 := by
    rw [idecAU_def, variance_catIndex_uniformSimplex]; norm_num
  have hau_lt : idecAU (uniformSimplex 3) < idecAU errVarSimplex3 := by
    rw [hau_unif, errVarSimplex3_au]; norm_num
  have hcov : ∑ j ∈ augHDR errVarSimplex3 (1 / 5 : ℝ), (errVarSimplex3.weights j : ℝ) =
      9 / 10 := by
    rw [errVarSimplex3_augHDR, Finset.sum_pair (by decide), errVarSimplex3_weights,
      errVarSimplex3_weights]
    norm_num
  have hd_eq : optimalDStar (1 / 5 : ℝ)
      (∑ j ∈ augHDR errVarSimplex3 (1 / 5 : ℝ), (errVarSimplex3.weights j : ℝ)) = 5 / 4 := by
    rw [hcov]; norm_num [optimalDStar_def]
  have hd_rep : repairedDStar errVarSimplex3 (1 / 5 : ℝ) = 5 / 4 := by
    rw [repairedDStar_eq_optimalDStar errVarSimplex3 (by norm_num) (by norm_num)
      (by rw [hcov]; norm_num), hd_eq]
  have htu_lt : ∀ d : ℝ, 0 ≤ d → idecUniformMaxVar 3 d < idecTU errVarSimplex3 d := fun d hd ↦ by
    rw [idecUniformMaxVar_eq_idecTU, idecTU_eq_sq_mul_idecAU, idecTU_eq_sq_mul_idecAU]
    exact mul_lt_mul_of_pos_left hau_lt (sq_pos_of_pos (by linarith))
  have hgap_neg : idecUniformMaxVar 3 (5 / 4 : ℝ) - idecTU errVarSimplex3 (5 / 4 : ℝ) < 0 := by
    linarith [htu_lt (5 / 4 : ℝ) (by norm_num)]
  have hnaive : idecDecideNaive errVarSimplex3 (1 / 4 : ℝ) (1 / 5 : ℝ) = .abstainEU := by
    rw [idecDecideNaive_def]; dsimp only; rw [hd_eq]
    have h1 : ¬(idecUniformMaxVar 3 (5 / 4 : ℝ) - idecTU errVarSimplex3 (5 / 4 : ℝ) ≥ 1 / 4) := by
      linarith
    have h2 : ¬((1 + (5 / 4 : ℝ)) ^ (-2 : ℤ) ≥ 1 / 2) := by norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  have hrep_pred : idecDecideRepaired errVarSimplex3 (1 / 4 : ℝ) (1 / 5 : ℝ) = .predict {0, 2} := by
    rw [idecDecideRepaired_eq_predict_iff]
    refine ⟨?_, (repairedHDR_eq_augHDR _ (by norm_num) (by norm_num) |>.trans
      errVarSimplex3_augHDR).symm⟩
    rw [hd_rep, idecPopoviciuMaxVar_def, idecTU_eq_sq_mul_idecAU, errVarSimplex3_au]
    norm_num
  have hihdr := isIHDR_idecInterval_repairedDStar errVarSimplex3 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 / 5 : ℝ) ≤ 1)
  rw [repairedHDR_eq_augHDR _ (by norm_num) (by norm_num), errVarSimplex3_augHDR] at hihdr
  exact ⟨hau_lt, htu_lt, hd_eq, hd_rep, hd_eq ▸ hgap_neg, hnaive, hrep_pred, hihdr⟩

private lemma bimodal_nf_mean_eq {k : ℕ} (π : StdSimplex ℝ≥0 (Fin k))
    (hsym : ∀ j : Fin k, (π.weights (Fin.rev j) : ℝ) = (π.weights j : ℝ)) :
    ∑ j : Fin k, (π.weights j : ℝ) * catIndex j = ((k : ℝ) + 1) / 2 := by
  let S : ℝ := ∑ j : Fin k, (π.weights j : ℝ) * catIndex j
  have hrev : S = ∑ j : Fin k, (π.weights (Fin.rev j) : ℝ) * catIndex (Fin.rev j) :=
    (Equiv.sum_comp Fin.revPerm (fun j ↦ (π.weights j : ℝ) * catIndex j)).symm
  have hadd : S + S = ∑ j : Fin k, (π.weights j : ℝ) * ((k : ℝ) + 1) := by
    conv_lhs => rhs; rw [hrev]
    dsimp only [S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j, catIndex_apply, catIndex_apply, Fin.val_rev]
    have hj : (j : ℕ) < k := j.isLt
    have hnat : (j : ℕ) + (k - ((j : ℕ) + 1)) + 1 = k := by omega
    have hcast : ((j : ℕ) : ℝ) + ((k - ((j : ℕ) + 1) : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast hnat
    linear_combination (π.weights j : ℝ) * hcast
  rw [← Finset.sum_mul, StdSimplex.sum_coe_weights, one_mul] at hadd
  change S = ((k : ℝ) + 1) / 2
  linarith

/-- For every `k ≥ 3` and every `d ≥ 0`, there exist strictly positive training counts
`n j = k ^ 3 > 0` and strictly positive normalizing-flow densities `q : Fin k → ℝ` (`0 < q j`)
whose predictive simplex `π'` satisfies `idecUniformMaxVar k d < idecTU π' d`. -/
theorem erratumUniformMaxVar_forall_ge_three {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    [MeasurableSpace (Fin k)] [MeasurableSingletonClass (Fin k)] {d : ℝ} (hd : 0 ≤ d) :
    ∃ (n q : Fin k → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j),
      (∀ j, 0 < n j) ∧ (∀ j, 0 < q j) ∧
      idecUniformMaxVar k d < idecTU (nfPredictiveSimplex hn hq) d ∧
      idecUniformMaxVar k d - idecTU (nfPredictiveSimplex hn hq) d < 0 := by
  have hk_pos : 0 < k := by omega
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  let n : Fin k → ℝ := fun _ ↦ (k : ℝ) ^ 3
  let q : Fin k → ℝ := fun j ↦
    if (j : ℕ) = 0 ∨ (j : ℕ) = k - 1 then 1 else 1 / (k : ℝ) ^ 3
  have hn_pos : ∀ j, 0 < n j := fun _ ↦ pow_pos (Nat.cast_pos.mpr hk_pos) 3
  have hq_pos : ∀ j, 0 < q j := fun j ↦ by
    dsimp only [q]
    split_ifs
    · exact zero_lt_one
    · positivity
  have hn : ∀ j, 0 ≤ n j := fun j ↦ (hn_pos j).le
  have hq : ∀ j, 0 ≤ q j := fun j ↦ (hq_pos j).le
  refine ⟨n, q, hn, hq, hn_pos, hq_pos, ?_⟩
  let π' := nfPredictiveSimplex hn hq
  let j₀ : Fin k := ⟨0, hk_pos⟩
  let j₁ : Fin k := ⟨k - 1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp only [j₀, j₁] at this
    omega
  have hq_rev : ∀ j : Fin k, q (Fin.rev j) = q j := fun j ↦ by
    have hj : (j : ℕ) < k := j.isLt
    dsimp only [q]
    rw [Fin.val_rev]
    split_ifs <;> first | rfl | omega
  have hZ : (∑ l : Fin k, (1 + n l * q l)) = 2 * ((k : ℝ) ^ 3 + (k : ℝ) - 1) := by
    have hsplit : ∀ l : Fin k, 1 + n l * q l =
        2 + (if l = j₀ ∨ l = j₁ then (k : ℝ) ^ 3 - 1 else 0) := fun l ↦ by
      dsimp only [n, q]
      have hiff : ((l : ℕ) = 0 ∨ (l : ℕ) = k - 1) ↔ (l = j₀ ∨ l = j₁) := by
        simp only [Fin.ext_iff, j₀, j₁]
      by_cases hcond : l = j₀ ∨ l = j₁
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hcond) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hcond),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        field_simp [hk0]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun l : Fin k ↦ l = j₀ ∨ l = j₁) = {j₀, j₁} := by
      ext l; simp
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
      Finset.card_pair hj₀₁, nsmul_eq_mul]
    norm_num
    ring
  have hsym : ∀ j : Fin k, (π'.weights (Fin.rev j) : ℝ) = (π'.weights j : ℝ) := fun j ↦ by
    dsimp only [π']
    rw [nfPredictiveSimplex_weights, nfPredictiveSimplex_weights, hq_rev j]
  have hmean := bimodal_nf_mean_eq π' hsym
  have hw0 : (π'.weights j₀ : ℝ) = (1 + (k : ℝ) ^ 3) / (2 * ((k : ℝ) ^ 3 + (k : ℝ) - 1)) := by
    dsimp only [π']
    rw [nfPredictiveSimplex_weights, hZ]
    have hj0q : q j₀ = 1 := by dsimp only [q, j₀]; simp
    rw [hj0q]; dsimp only [n]; ring
  have hw1 : (π'.weights j₁ : ℝ) = (1 + (k : ℝ) ^ 3) / (2 * ((k : ℝ) ^ 3 + (k : ℝ) - 1)) := by
    dsimp only [π']
    rw [nfPredictiveSimplex_weights, hZ]
    have hj1q : q j₁ = 1 := by dsimp only [q, j₁]; simp
    rw [hj1q]; dsimp only [n]; ring
  have hvar_ge :
      (1 + (k : ℝ) ^ 3) * ((k : ℝ) - 1) ^ 2 / (4 * ((k : ℝ) ^ 3 + (k : ℝ) - 1)) ≤
        idecAU π' := by
    rw [idecAU_def, variance_categoricalMeasure, hmean]
    have hpair_le :
        ((π'.weights j₀ : ℝ) * (catIndex j₀ - ((k : ℝ) + 1) / 2) ^ 2 +
          (π'.weights j₁ : ℝ) * (catIndex j₁ - ((k : ℝ) + 1) / 2) ^ 2) ≤
          ∑ y : Fin k, (π'.weights y : ℝ) * (catIndex y - ((k : ℝ) + 1) / 2) ^ 2 := by
      have hterm_nn : ∀ y : Fin k,
          0 ≤ (π'.weights y : ℝ) * (catIndex y - ((k : ℝ) + 1) / 2) ^ 2 :=
        fun y ↦ mul_nonneg (π'.weights y).coe_nonneg (sq_nonneg _)
      have hpair_sum :
          (π'.weights j₀ : ℝ) * (catIndex j₀ - ((k : ℝ) + 1) / 2) ^ 2 +
            (π'.weights j₁ : ℝ) * (catIndex j₁ - ((k : ℝ) + 1) / 2) ^ 2 =
            ∑ y ∈ ({j₀, j₁} : Finset (Fin k)),
              (π'.weights y : ℝ) * (catIndex y - ((k : ℝ) + 1) / 2) ^ 2 := by
        rw [Finset.sum_pair hj₀₁]
      rw [hpair_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦ hterm_nn y
    have hj0_val : catIndex j₀ = 1 := by simp [j₀, catIndex_apply]
    have hj1_val : catIndex j₁ = (k : ℝ) := by
      simp only [j₁, catIndex_apply]
      exact_mod_cast Nat.sub_add_cancel hk_pos
    have hcalc :
        (π'.weights j₀ : ℝ) * (catIndex j₀ - ((k : ℝ) + 1) / 2) ^ 2 +
          (π'.weights j₁ : ℝ) * (catIndex j₁ - ((k : ℝ) + 1) / 2) ^ 2 =
          (1 + (k : ℝ) ^ 3) * ((k : ℝ) - 1) ^ 2 / (4 * ((k : ℝ) ^ 3 + (k : ℝ) - 1)) := by
      rw [hw0, hw1, hj0_val, hj1_val]
      have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
      have hden0 : (k : ℝ) ^ 3 + (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hden0]
      ring
    linarith
  have hdiff_pos :
      0 < (1 + (k : ℝ) ^ 3) * ((k : ℝ) - 1) ^ 2 / (4 * ((k : ℝ) ^ 3 + (k : ℝ) - 1)) -
        ((k : ℝ) + 1) * ((k : ℝ) - 1) / 12 := by
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    have hden_pos : 0 < (k : ℝ) ^ 3 + (k : ℝ) - 1 := by linarith
    have hpoly : 0 < 2 * ((k : ℝ) - 3) ^ 4 + 20 * ((k : ℝ) - 3) ^ 3 +
        71 * ((k : ℝ) - 3) ^ 2 + 105 * ((k : ℝ) - 3) + 52 := by
      have ht : 0 ≤ (k : ℝ) - 3 := sub_nonneg.mpr hk_real
      positivity
    have hnum : 0 < ((k : ℝ) - 1) * (2 * ((k : ℝ) - 3) ^ 4 + 20 * ((k : ℝ) - 3) ^ 3 +
        71 * ((k : ℝ) - 3) ^ 2 + 105 * ((k : ℝ) - 3) + 52) :=
      mul_pos (by linarith) hpoly
    have hden : 0 < 12 * ((k : ℝ) ^ 3 + (k : ℝ) - 1) := by positivity
    have hid :
        (1 + (k : ℝ) ^ 3) * ((k : ℝ) - 1) ^ 2 / (4 * ((k : ℝ) ^ 3 + (k : ℝ) - 1)) -
          ((k : ℝ) + 1) * ((k : ℝ) - 1) / 12 =
          ((k : ℝ) - 1) * (2 * ((k : ℝ) - 3) ^ 4 + 20 * ((k : ℝ) - 3) ^ 3 +
            71 * ((k : ℝ) - 3) ^ 2 + 105 * ((k : ℝ) - 3) + 52) /
            (12 * ((k : ℝ) ^ 3 + (k : ℝ) - 1)) := by
      rw [div_sub_div _ _ (mul_ne_zero (by norm_num) hden_pos.ne') (by norm_num),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hden_pos.ne') (by norm_num))
          hden.ne']
      ring
    rw [hid]
    exact div_pos hnum hden
  have hau_lt : idecAU (uniformSimplex k) < idecAU π' := by
    rw [idecAU_def, variance_catIndex_uniformSimplex]
    linarith
  have htu_lt : idecUniformMaxVar k d < idecTU π' d := by
    rw [idecUniformMaxVar_eq_idecTU, idecTU_eq_sq_mul_idecAU, idecTU_eq_sq_mul_idecAU]
    exact mul_lt_mul_of_pos_left hau_lt (sq_pos_of_pos (by linarith))
  exact ⟨htu_lt, sub_neg.mpr htu_lt⟩

end ErratumOneUniformMaxVar

section ErratumTwoEqDUnsolvable

private def errEqDN2 : Fin 2 → ℝ := ![8, 8]
private def errEqDQ2 : Fin 2 → ℝ := ![1, 1 / 8]

private lemma errEqDN2_pos (j : Fin 2) : 0 < errEqDN2 j := by
  fin_cases j <;> norm_num [errEqDN2]

private lemma errEqDQ2_pos (j : Fin 2) : 0 < errEqDQ2 j := by
  fin_cases j <;> norm_num [errEqDQ2]

private noncomputable def errEqDSimplex2 : StdSimplex ℝ≥0 (Fin 2) :=
  nfPredictiveSimplex (fun j ↦ (errEqDN2_pos j).le) (fun j ↦ (errEqDQ2_pos j).le)

private lemma errEqDSimplex2_weights (j : Fin 2) :
    (errEqDSimplex2.weights j : ℝ) = (![9 / 11, 2 / 11] : Fin 2 → ℝ) j := by
  dsimp only [errEqDSimplex2]
  rw [nfPredictiveSimplex_weights, Fin.sum_univ_two]
  fin_cases j <;> norm_num [errEqDN2, errEqDQ2]

/-- Strictly positive `Fin 2` normalizing-flow witness (`n = ![8, 8]`, `q = ![1, 1/8]`,
`π' = (9/11, 2/11)`) at `γ = 1 / 20` where `augHDR π' (1 / 20) = Finset.univ` (`cov = 1`),
`1 - cov = xiParam (1 / 20) d` has no real solution `d : ℝ`, and `repairedDStar π' (1 / 20) = 0`
yields a valid `(1 - 1 / 20)`-IHDR. -/
theorem erratumEqD_fin2_nf_witness :
    ∃ (n q : Fin 2 → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j),
      (∀ j, 0 < n j) ∧ (∀ j, 0 < q j) ∧
      let π' := nfPredictiveSimplex hn hq
      let γ : ℝ := 1 / 20
      let cov : ℝ := ∑ j ∈ augHDR π' γ, (π'.weights j : ℝ)
      let ξ : ℝ := 1 - cov
      augHDR π' γ = Finset.univ ∧
      cov = 1 ∧
      ξ = 0 ∧
      (∀ d : ℝ, 1 + (1 - γ) * d ≠ 0 → ξ ≠ xiParam γ d) ∧
      (∀ d : ℝ, 0 ≤ d → ξ ≠ xiParam γ d) ∧
      repairedDStar π' γ = 0 ∧
      IsIHDR (idecInterval π' (repairedDStar π' γ)) γ (augHDR π' γ) := by
  refine ⟨errEqDN2, errEqDQ2, fun j ↦ (errEqDN2_pos j).le, fun j ↦ (errEqDQ2_pos j).le,
    errEqDN2_pos, errEqDQ2_pos, ?_⟩
  dsimp only
  change let π' := errEqDSimplex2
    let γ : ℝ := 1 / 20
    let cov : ℝ := ∑ j ∈ augHDR π' γ, (π'.weights j : ℝ)
    let ξ : ℝ := 1 - cov
    augHDR π' γ = Finset.univ ∧
    cov = 1 ∧
    ξ = 0 ∧
    (∀ d : ℝ, 1 + (1 - γ) * d ≠ 0 → ξ ≠ xiParam γ d) ∧
    (∀ d : ℝ, 0 ≤ d → ξ ≠ xiParam γ d) ∧
    repairedDStar π' γ = 0 ∧
    IsIHDR (idecInterval π' (repairedDStar π' γ)) γ (augHDR π' γ)
  have haug : augHDR errEqDSimplex2 (1 / 20 : ℝ) = Finset.univ := by
    have haug_spec := augHDR_isAugmentedHDR errEqDSimplex2 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [isAugmentedHDR_def] at haug_spec
    obtain ⟨R, hR_hdr, hbranch⟩ := haug_spec
    have hR_univ : R = Finset.univ := by
      by_contra hne
      have hcard_lt : R.card < 2 := by
        have hss : R ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
        simpa using Finset.card_lt_card hss
      have hlt : ∑ j ∈ R, (errEqDSimplex2.weights j : ℝ) < 19 / 20 := by
        rcases (show R.card = 0 ∨ R.card = 1 by omega) with h0 | h1
        · obtain rfl := Finset.card_eq_zero.mp h0; norm_num
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
          rw [Finset.sum_singleton, errEqDSimplex2_weights]
          fin_cases a <;> norm_num
      linarith [hR_hdr.1]
    subst hR_univ
    rcases hbranch with ⟨_, heq⟩ | ⟨_, hcomp⟩
    · exact heq
    · rcases hcomp with ⟨hne_diff, _⟩ | ⟨_, heq⟩
      · simp at hne_diff
      · exact heq
  have hcov : ∑ j ∈ augHDR errEqDSimplex2 (1 / 20 : ℝ), (errEqDSimplex2.weights j : ℝ) = 1 := by
    rw [haug, StdSimplex.sum_coe_weights]
  have hno_sol : ∀ d : ℝ, 1 + (1 - (1 / 20 : ℝ)) * d ≠ 0 →
      (0 : ℝ) ≠ xiParam (1 / 20 : ℝ) d := fun d hden heq ↦ by
    rw [xiParam_apply] at heq
    rcases div_eq_zero_iff.mp heq.symm with hnum | h0
    · norm_num at hnum
    · exact hden h0
  have hm_lt : maxSmallerSubsetMass errEqDSimplex2 (augHDR errEqDSimplex2 (1 / 20 : ℝ)) <
      1 - (1 / 20 : ℝ) := by
    rw [haug, maxSmallerSubsetMass_def, Finset.sup'_lt_iff]
    intro T _
    split_ifs with hT
    · have hcard : T.card < 2 := by simpa using hT
      rcases (show T.card = 0 ∨ T.card = 1 by omega) with h0 | h1
      · obtain rfl := Finset.card_eq_zero.mp h0; norm_num
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.sum_singleton, errEqDSimplex2_weights]
        fin_cases a <;> norm_num
    · norm_num
  have hrep : repairedDStar errEqDSimplex2 (1 / 20 : ℝ) = 0 := by
    rw [repairedDStar_def]
    dsimp only
    split_ifs <;> first | rfl | linarith
  have hihdr := isIHDR_idecInterval_repairedDStar errEqDSimplex2
    (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num : (1 / 20 : ℝ) ≤ 1)
  rw [repairedHDR_eq_augHDR _ (by norm_num) (by norm_num)] at hihdr
  refine ⟨haug, hcov, by linarith,
    fun d hden ↦ by rw [show 1 - _ = (0 : ℝ) by linarith]; exact hno_sol d hden,
    fun d hd ↦ by rw [show 1 - _ = (0 : ℝ) by linarith]; exact hno_sol d (by linarith),
    hrep, hihdr⟩

/-- For any finite nonempty `Y`, any `π : StdSimplex ℝ≥0 Y`, and any `0 < γ` strictly below every
coordinate `π_j`, `augHDR π γ = Finset.univ` (`cov = 1`), so `1 - cov = xiParam γ d` has no
solution `d : ℝ` (and in particular no `d ≥ 0`). -/
theorem erratumEqD_forall_of_lt_weights {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ0 : 0 < γ) (hγ_lt : ∀ j : Y, γ < (π.weights j : ℝ)) :
    augHDR π γ = Finset.univ ∧
      ∑ j ∈ augHDR π γ, (π.weights j : ℝ) = 1 ∧
      (∀ d : ℝ, 1 + (1 - γ) * d ≠ 0 →
        1 - ∑ j ∈ augHDR π γ, (π.weights j : ℝ) ≠ xiParam γ d) ∧
      (∀ d : ℝ, 0 ≤ d →
        1 - ∑ j ∈ augHDR π γ, (π.weights j : ℝ) ≠ xiParam γ d) := by
  have hγ1 : γ < 1 := by
    let y₀ : Y := Classical.arbitrary Y
    have hle : (π.weights y₀ : ℝ) ≤ 1 := by
      rw [← StdSimplex.sum_coe_weights π]
      exact Finset.single_le_sum (fun j _ ↦ (π.weights j).coe_nonneg) (Finset.mem_univ y₀)
    exact lt_of_lt_of_le (hγ_lt y₀) hle
  have haug_spec := augHDR_isAugmentedHDR π hγ0.le
  rw [isAugmentedHDR_def] at haug_spec
  obtain ⟨R, hR_hdr, hbranch⟩ := haug_spec
  have hcov_R : 1 - γ ≤ ∑ j ∈ R, (π.weights j : ℝ) := hR_hdr.1
  have hR_univ : R = Finset.univ := by
    by_contra hne
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Y, j₀ ∉ R := by
      by_contra hno
      push Not at hno
      exact hne (Finset.eq_univ_iff_forall.mpr hno)
    have hsub : R ⊆ Finset.univ.erase j₀ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hj₀ (heq ▸ hx), Finset.mem_univ x⟩
    have hsum : ∑ j ∈ R, (π.weights j : ℝ) ≤ 1 - (π.weights j₀ : ℝ) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (π.weights j).coe_nonneg
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j₀), StdSimplex.sum_coe_weights] at hle
      exact hle
    linarith [hγ_lt j₀]
  have haug : augHDR π γ = Finset.univ := by
    subst hR_univ
    rcases hbranch with ⟨_, heq⟩ | ⟨_, hcomp⟩
    · exact heq
    · rcases hcomp with ⟨hne_diff, _⟩ | ⟨_, heq⟩
      · simp at hne_diff
      · exact heq
  have hcov1 : ∑ j ∈ augHDR π γ, (π.weights j : ℝ) = 1 := by
    rw [haug, StdSimplex.sum_coe_weights]
  have hno_sol : ∀ d : ℝ, 1 + (1 - γ) * d ≠ 0 →
      1 - ∑ j ∈ augHDR π γ, (π.weights j : ℝ) ≠ xiParam γ d := fun d hden heq ↦ by
    rw [hcov1, sub_self, xiParam_apply] at heq
    rcases div_eq_zero_iff.mp heq.symm with h0 | h0
    · linarith
    · exact hden h0
  exact ⟨haug, hcov1, hno_sol, fun d hd ↦ hno_sol d (by nlinarith)⟩

/-- At `γ = 1`, `xiParam 1 d = 1` for every `d : ℝ`, whereas `0 < ∑ j ∈ augHDR π 1, π_j` forces
`1 - cov < 1`, so `1 - cov = xiParam 1 d` has no solution `d : ℝ`. -/
theorem erratumEqD_gamma_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) :
    ∀ d : ℝ, 1 - ∑ j ∈ augHDR π 1, (π.weights j : ℝ) ≠ xiParam 1 d := by
  intro d heq
  have hcov : 0 < ∑ j ∈ augHDR π 1, (π.weights j : ℝ) := by
    have := strict_coverage_augHDR π zero_lt_one
    linarith
  have hxi : xiParam 1 d = 1 := by simp [xiParam_apply]
  linarith

/-- For any finite nonempty `Y` and any `π : StdSimplex ℝ≥0 Y`, at `γ = 1` `augHDR π 1` augments
the `0`-HDR `∅` to a singleton `(augHDR π 1).card = 1`, so `augHDR π 1` is not a `(1 - 1)`-IHDR of
`idecInterval π d` for any `d ≥ 0`, whereas `repairedHDR π 1 = ∅` is a `(1 - 1)`-IHDR at
`repairedDStar π 1 = 0`. -/
theorem erratumAugHDR_at_one {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) :
    (augHDR π 1).card = 1 ∧
      (∀ d : ℝ, 0 ≤ d → ¬ IsIHDR (idecInterval π d) 1 (augHDR π 1)) ∧
      repairedHDR π 1 = ∅ ∧
      IsIHDR (idecInterval π (repairedDStar π 1)) 1 (repairedHDR π 1) := by
  have haug_spec := augHDR_isAugmentedHDR π zero_le_one
  rw [isAugmentedHDR_def] at haug_spec
  obtain ⟨R, hR_hdr, hbranch⟩ := haug_spec
  have hR_empty : R = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hR_hdr.2 ∅ (by norm_num)))
  subst hR_empty
  have hcard1 : (augHDR π 1).card = 1 := by
    rcases hbranch with ⟨hgt, _⟩ | ⟨_, hcomp⟩
    · norm_num at hgt
    · rcases hcomp with ⟨_, j₀, _, _, heq⟩ | ⟨hempty, _⟩
      · rw [heq]; simp
      · exact absurd (Finset.sdiff_empty.symm.trans hempty) Finset.univ_nonempty.ne_empty
  refine ⟨hcard1, fun d _ hihdr ↦ ?_, repairedHDR_of_one_le π le_rfl,
    isIHDR_idecInterval_repairedDStar π zero_le_one le_rfl⟩
  have hle0 : (augHDR π 1).card ≤ (∅ : Finset Y).card :=
    (isIHDR_iff.mp hihdr).2 ∅ (by rw [Finset.coe_empty, lowerProb_empty]; norm_num)
  rw [hcard1, Finset.card_empty] at hle0
  omega

private lemma exIntSimplex_weights_eq (j : Fin 4) :
    (exIntSimplex.weights j : ℝ) = (![7 / 10, 2 / 10, 8 / 100, 2 / 100] : Fin 4 → ℝ) j := by
  have hd_val : 1 + exIntD = 258 / 100 := by
    have : exIntD = 158 / 100 := exIntD_def
    linarith
  fin_cases j
  · have h := exInt_upper_eq 0; rw [hd_val] at h; norm_num at h ⊢; linarith
  · have h := exInt_upper_eq 1; rw [hd_val] at h; norm_num at h ⊢; linarith
  · have h := exInt_upper_eq 2; rw [hd_val] at h; norm_num at h ⊢; linarith
  · have h := exInt_upper_eq 3; rw [hd_val] at h; norm_num at h ⊢; linarith

/-- Strictly positive `Fin 4` normalizing-flow witness (`n = ![1, 1, 1, 1]`,
`q = ![69, 19, 7, 1]`) realizing `exIntSimplex` at `γ = 1`: `(augHDR π' 1).card = 1` fails
`IsIHDR` for every `d ≥ 0`, `1 - cov = xiParam 1 d` has no real solution, and
`idecDecideRepaired π' (1 / 2) 1` returns `.predict ∅` with `IsIHDR`. -/
theorem erratumAugHDR_exInt_gamma_one :
    ∃ (n q : Fin 4 → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j),
      (∀ j, 0 < n j) ∧ (∀ j, 0 < q j) ∧
      let π' := nfPredictiveSimplex hn hq
      π' = exIntSimplex ∧
      (augHDR π' 1).card = 1 ∧
      (∀ d : ℝ, 0 ≤ d → ¬ IsIHDR (idecInterval π' d) 1 (augHDR π' 1)) ∧
      (∀ d : ℝ, 1 - ∑ j ∈ augHDR π' 1, (π'.weights j : ℝ) ≠ xiParam 1 d) ∧
      idecDecideRepaired π' (1 / 2 : ℝ) 1 = .predict ∅ ∧
      IsIHDR (idecInterval π' (repairedDStar π' 1)) 1 ∅ := by
  let n : Fin 4 → ℝ := ![1, 1, 1, 1]
  let q : Fin 4 → ℝ := ![69, 19, 7, 1]
  have hn_pos : ∀ j : Fin 4, 0 < n j := fun j ↦ by fin_cases j <;> norm_num [n]
  have hq_pos : ∀ j : Fin 4, 0 < q j := fun j ↦ by fin_cases j <;> norm_num [q]
  have hn : ∀ j, 0 ≤ n j := fun j ↦ (hn_pos j).le
  have hq : ∀ j, 0 ≤ q j := fun j ↦ (hq_pos j).le
  refine ⟨n, q, hn, hq, hn_pos, hq_pos, ?_⟩
  dsimp only
  have hπ_eq : nfPredictiveSimplex hn hq = exIntSimplex := by
    ext j
    rw [nfPredictiveSimplex_weights, Fin.sum_univ_four, exIntSimplex_weights_eq j]
    fin_cases j <;> norm_num [n, q]
  rw [hπ_eq]
  obtain ⟨hcard1, hnot_ihdr, hrep_empty, hihdr_rep⟩ := erratumAugHDR_at_one exIntSimplex
  rw [hrep_empty] at hihdr_rep
  have hau_val : idecAU exIntSimplex = 1309 / 2500 := by
    rw [idecAU_def, variance_catIndex_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [catIndex_apply, exIntSimplex_weights_eq]
    norm_num
  have hpred : idecDecideRepaired exIntSimplex (1 / 2 : ℝ) 1 = .predict ∅ := by
    rw [idecDecideRepaired_eq_predict_iff]
    refine ⟨?_, hrep_empty.symm⟩
    rw [repairedDStar_of_one_le exIntSimplex le_rfl, idecPopoviciuMaxVar_def,
      idecTU_eq_sq_mul_idecAU, hau_val]
    norm_num
  exact ⟨rfl, hcard1, hnot_ihdr, erratumEqD_gamma_one exIntSimplex, hpred, hihdr_rep⟩

/-- Whenever `π : StdSimplex ℝ≥0 Y` has at least one zero coordinate `π_{j₀} = 0`, `augHDR π 0`
strictly enlarges the `1`-HDR so `augHDR π 0` is not a `(1 - 0)`-IHDR of `idecInterval π d` for
any `d ≥ 0`, whereas `repairedHDR π 0` is a valid `(1 - 0)`-IHDR. -/
theorem erratumAugHDR_at_zero_zeroWeight {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y)
    (hzero : ∃ j₀ : Y, (π.weights j₀ : ℝ) = 0) :
    (∀ d : ℝ, 0 ≤ d → ¬ IsIHDR (idecInterval π d) 0 (augHDR π 0)) ∧
      IsIHDR (idecInterval π (repairedDStar π 0)) 0 (repairedHDR π 0) := by
  obtain ⟨j₀, hj₀⟩ := hzero
  have haug_spec := augHDR_isAugmentedHDR π le_rfl
  rw [isAugmentedHDR_def] at haug_spec
  obtain ⟨R, hR_hdr, hbranch⟩ := haug_spec
  have hR_le1 : ∑ j ∈ R, (π.weights j : ℝ) ≤ 1 := by
    rw [← StdSimplex.sum_coe_weights π]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      fun j _ _ ↦ (π.weights j).coe_nonneg
  have hcov_erase : 1 - (0 : ℝ) ≤ ∑ j ∈ Finset.univ.erase j₀, (π.weights j : ℝ) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j₀), StdSimplex.sum_coe_weights, hj₀, sub_zero]
  have hR_card_le : R.card ≤ (Finset.univ.erase j₀).card := hR_hdr.2 _ hcov_erase
  have her_lt : (Finset.univ.erase j₀).card < (Finset.univ : Finset Y).card :=
    Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)
  have hne_diff : (Finset.univ \ R).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  have haug_gt : R.card < (augHDR π 0).card := by
    rcases hbranch with ⟨hgt, _⟩ | ⟨_, hcomp⟩
    · linarith
    · rcases hcomp with ⟨_, j₁, hj₁_mem, _, heq⟩ | ⟨hempty, _⟩
      · rw [heq, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj₁_mem).2]; omega
      · exact absurd hempty hne_diff.ne_empty
  refine ⟨fun d hd hihdr ↦ ?_, isIHDR_idecInterval_repairedDStar π le_rfl zero_le_one⟩
  rw [isIHDR_idecInterval_iff_isHDR π zero_le_one hd,
    show xiParam 0 d = 0 by simp [xiParam_apply], isHDR_categoricalMeasure_iff] at hihdr
  have hle : (augHDR π 0).card ≤ R.card := hihdr.2 R hR_hdr.1
  omega

end ErratumTwoEqDUnsolvable

section ErratumThreeConservativeness

private def errConsN2 : Fin 2 → ℝ := ![5, 1]
private def errConsQ2 : Fin 2 → ℝ := ![1, 1]

private lemma errConsN2_pos (j : Fin 2) : 0 < errConsN2 j := by
  fin_cases j <;> norm_num [errConsN2]

private lemma errConsQ2_pos (j : Fin 2) : 0 < errConsQ2 j := by
  fin_cases j <;> norm_num [errConsQ2]

private noncomputable def errConsSimplex2 : StdSimplex ℝ≥0 (Fin 2) :=
  nfPredictiveSimplex (fun j ↦ (errConsN2_pos j).le) (fun j ↦ (errConsQ2_pos j).le)

private lemma errConsSimplex2_weights (j : Fin 2) :
    (errConsSimplex2.weights j : ℝ) = (![3 / 4, 1 / 4] : Fin 2 → ℝ) j := by
  dsimp only [errConsSimplex2]
  rw [nfPredictiveSimplex_weights, Fin.sum_univ_two]
  fin_cases j <;> norm_num [errConsN2, errConsQ2]

/-- Strictly positive `Fin 2` normalizing-flow witness (`n = ![5, 1]`, `q = ![1, 1]`,
`π' = (3/4, 1/4)`) at `γ = 1 / 2` and `d = 1`: `{0}` is the unique `(1 - 1 / 2)`-IHDR of
`idecInterval π' 1`, yet `lowerProb (idecInterval π' 1) {0} = 3 / 5 ≠ 1 / 2` and
`upperProb (idecInterval π' 1) {0} - (1 - 1 / 2) = 5 / 14 ≠ 3 / 10`. -/
theorem erratumConservativeness_fin2_nf_witness :
    ∃ (n q : Fin 2 → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j),
      (∀ j, 0 < n j) ∧ (∀ j, 0 < q j) ∧
      let π' := nfPredictiveSimplex hn hq
      let γ : ℝ := 1 / 2
      let d : ℝ := 1
      IsIHDR (idecInterval π' d) γ ({0} : Finset (Fin 2)) ∧
      (∀ R : Finset (Fin 2), IsIHDR (idecInterval π' d) γ R → R = {0}) ∧
      lowerProb (idecInterval π' d) (({0} : Finset (Fin 2)) : Set (Fin 2)) ≠ 1 - γ ∧
      upperProb (idecInterval π' d) (({0} : Finset (Fin 2)) : Set (Fin 2)) - (1 - γ) ≠
        γ * (1 - γ) * d * (2 + d) / ((1 - γ) * (1 + d) ^ 2 + γ) := by
  refine ⟨errConsN2, errConsQ2, fun j ↦ (errConsN2_pos j).le, fun j ↦ (errConsQ2_pos j).le,
    errConsN2_pos, errConsQ2_pos, ?_⟩
  dsimp only
  change IsIHDR (idecInterval errConsSimplex2 1) (1 / 2 : ℝ) ({0} : Finset (Fin 2)) ∧
    (∀ R : Finset (Fin 2), IsIHDR (idecInterval errConsSimplex2 1) (1 / 2 : ℝ) R → R = {0}) ∧
    lowerProb (idecInterval errConsSimplex2 1) (({0} : Finset (Fin 2)) : Set (Fin 2)) ≠
      1 - (1 / 2 : ℝ) ∧
    upperProb (idecInterval errConsSimplex2 1) (({0} : Finset (Fin 2)) : Set (Fin 2)) -
      (1 - (1 / 2 : ℝ)) ≠
      (1 / 2 : ℝ) * (1 - 1 / 2) * 1 * (2 + 1) / ((1 - 1 / 2) * (1 + 1) ^ 2 + 1 / 2)
  have hlow0 :
      lowerProb (idecInterval errConsSimplex2 1) (({0} : Finset (Fin 2)) : Set (Fin 2)) =
        3 / 5 := by
    rw [lowerProb_idecInterval_eq_sum_sub errConsSimplex2 (by norm_num) ({0} : Finset (Fin 2)),
      Finset.sum_singleton, errConsSimplex2_weights]
    norm_num
  have hlow1 :
      lowerProb (idecInterval errConsSimplex2 1) (({1} : Finset (Fin 2)) : Set (Fin 2)) =
        1 / 7 := by
    rw [lowerProb_idecInterval_eq_sum_sub errConsSimplex2 (by norm_num) ({1} : Finset (Fin 2)),
      Finset.sum_singleton, errConsSimplex2_weights]
    norm_num
  have hlow_empty :
      lowerProb (idecInterval errConsSimplex2 1) ((∅ : Finset (Fin 2)) : Set (Fin 2)) = 0 := by
    rw [Finset.coe_empty, lowerProb_empty]
  have hihdr : IsIHDR (idecInterval errConsSimplex2 1) (1 / 2 : ℝ) ({0} : Finset (Fin 2)) := by
    rw [isIHDR_iff]
    refine ⟨by rw [hlow0]; norm_num, fun T hT ↦ ?_⟩
    by_cases h0 : T = ∅
    · subst h0; rw [hlow_empty] at hT; linarith
    · exact Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0))
  have huniq : ∀ R : Finset (Fin 2),
      IsIHDR (idecInterval errConsSimplex2 1) (1 / 2 : ℝ) R → R = {0} := by
    intro R hR
    rw [isIHDR_iff] at hR
    have hcard_le : R.card ≤ 1 := by simpa using hR.2 {0} (isIHDR_iff.mp hihdr).1
    by_cases h0 : R = ∅
    · subst h0; have := hR.1; rw [hlow_empty] at this; linarith
    · have hcard1 : R.card = 1 :=
        le_antisymm hcard_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0))
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      fin_cases a
      · rfl
      · have := hR.1
        change 1 - 1 / 2 ≤
            lowerProb (idecInterval errConsSimplex2 1) (({1} : Finset (Fin 2)) : Set (Fin 2))
          at this
        rw [hlow1] at this; linarith
  have hup0 :
      upperProb (idecInterval errConsSimplex2 1) (({0} : Finset (Fin 2)) : Set (Fin 2)) =
        6 / 7 := by
    rw [upperProb_idecInterval_eq_sum_sub errConsSimplex2 (by norm_num) ({0} : Finset (Fin 2)),
      Finset.sum_singleton, errConsSimplex2_weights]
    norm_num
  refine ⟨hihdr, huniq, by rw [hlow0]; norm_num, by rw [hup0]; norm_num⟩

end ErratumThreeConservativeness

section ErratumFourCorEquivTwoY

private lemma cornerMeasure_unique_minimizer_fin4 (A : Finset (Fin 4)) (hA_ne : A.Nonempty)
    (hA_nu : A ≠ Finset.univ) {P : Measure (Fin 4)}
    (hP : P ∈ idecInterval (uniformSimplex 4) 1)
    (hmin : P.real (A : Set (Fin 4)) =
      lowerProb (idecInterval (uniformSimplex 4) 1) (A : Set (Fin 4))) :
    P = cornerMeasure (fun j : Fin 4 ↦ ((uniformSimplex 4).weights j : ℝ))
      (fun j : Fin 4 ↦ (1 + 1) * ((uniformSimplex 4).weights j : ℝ)) A := by
  let ℓ : Fin 4 → ℝ := fun j ↦ ((uniformSimplex 4).weights j : ℝ)
  let u : Fin 4 → ℝ := fun j ↦ (1 + 1) * ((uniformSimplex 4).weights j : ℝ)
  have hℓ_eq : ∀ j : Fin 4, ℓ j = 1 / 4 := fun j ↦ by
    dsimp only [ℓ]; rw [uniformSimplex_weights]; norm_num
  have hu_eq : ∀ j : Fin 4, u j = 1 / 2 := fun j ↦ by
    dsimp only [u]; rw [uniformSimplex_weights]; norm_num
  obtain ⟨h, hh_lu, hh_pos, rfl⟩ := mem_idecInterval_iff.mp hP
  have _ : IsProbabilityMeasure (funToMeasure fun y ↦ h y / ∑ z, h z) :=
    isProbabilityMeasure_funToMeasure
      (fun y ↦ div_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans
        (by rw [← hℓ_eq y]; exact (hh_lu y).1)) hh_pos.le)
      (by rw [← Finset.sum_div, div_self hh_pos.ne'])
  have hrealA : (funToMeasure fun y ↦ h y / ∑ z, h z).real (A : Set (Fin 4)) =
      (∑ y ∈ A, h y) / ∑ z, h z := by
    rw [measureReal_eq_sum_measureToFun,
      measureToFun_funToMeasure fun y ↦ div_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans
        (by rw [← hℓ_eq y]; exact (hh_lu y).1)) hh_pos.le,
      ← Finset.sum_div]
  have hlowA : lowerProb (idecInterval (uniformSimplex 4) 1) (A : Set (Fin 4)) =
      (∑ y ∈ A, ℓ y) / ((∑ y ∈ A, ℓ y) + ∑ y ∈ Aᶜ, u y) := by
    rw [lowerProb_idecInterval (uniformSimplex 4) (by norm_num) A, ← Finset.mul_sum]
  let a : ℝ := ∑ y ∈ A, h y
  let b : ℝ := ∑ y ∈ Aᶜ, h y
  let a₀ : ℝ := ∑ y ∈ A, ℓ y
  let b₀ : ℝ := ∑ y ∈ Aᶜ, u y
  have ha₀_pos : 0 < a₀ := by
    refine Finset.sum_pos (fun y _ ↦ ?_) hA_ne
    rw [hℓ_eq y]; norm_num
  have hb₀_pos : 0 < b₀ := by
    have hc_ne : Aᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hce
      apply hA_nu
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have hxc : x ∈ Aᶜ := Finset.mem_compl.mpr hx
      rw [hce] at hxc
      exact Finset.notMem_empty x hxc
    refine Finset.sum_pos (fun y _ ↦ ?_) hc_ne
    rw [hu_eq y]; norm_num
  have ha_ge : a₀ ≤ a := Finset.sum_le_sum fun y _ ↦ by
    simpa only [ℓ] using (hh_lu y).1
  have hb_le : b ≤ b₀ := Finset.sum_le_sum fun y _ ↦ by
    have hy := (hh_lu y).2
    simpa only [u, one_add_one_eq_two] using hy
  have hsum_split : ∑ z : Fin 4, h z = a + b := (Finset.sum_add_sum_compl A h).symm
  have hdiv_eq : a / (a + b) = a₀ / (a₀ + b₀) := by
    rw [← hsum_split, ← hrealA, hmin, hlowA]
  have hab_pos : 0 < a + b := by rw [← hsum_split]; exact hh_pos
  have hab₀_pos : 0 < a₀ + b₀ := add_pos ha₀_pos hb₀_pos
  have hmul : a * b₀ = a₀ * b := by
    have hcr := (div_eq_div_iff hab_pos.ne' hab₀_pos.ne').mp hdiv_eq
    linarith
  have ha_eq : a = a₀ := by
    have h1 : a₀ * b₀ ≤ a * b₀ := mul_le_mul_of_nonneg_right ha_ge hb₀_pos.le
    have h2 : a₀ * b ≤ a₀ * b₀ := mul_le_mul_of_nonneg_left hb_le ha₀_pos.le
    have hmul_eq : a * b₀ = a₀ * b₀ := le_antisymm (hmul ▸ h2) h1
    exact mul_right_cancel₀ hb₀_pos.ne' hmul_eq
  have hb_eq : b = b₀ := by
    have h1 : a₀ * b₀ ≤ a * b₀ := mul_le_mul_of_nonneg_right ha_ge hb₀_pos.le
    have h2 : a₀ * b ≤ a₀ * b₀ := mul_le_mul_of_nonneg_left hb_le ha₀_pos.le
    have hmul_eq : a₀ * b = a₀ * b₀ := le_antisymm h2 (hmul ▸ h1)
    exact mul_left_cancel₀ ha₀_pos.ne' hmul_eq
  have h_in : ∀ y ∈ A, h y = ℓ y := by
    have hzero : ∑ y ∈ A, (h y - ℓ y) = 0 := by
      rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr ha_eq
    have hnn : ∀ y ∈ A, 0 ≤ h y - ℓ y := fun y _ ↦ sub_nonneg.mpr (hh_lu y).1
    intro y hy
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero y hy)
  have h_out : ∀ y ∈ Aᶜ, h y = u y := by
    have hzero : ∑ y ∈ Aᶜ, (u y - h y) = 0 := by
      rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hb_eq.symm
    have hnn : ∀ y ∈ Aᶜ, 0 ≤ u y - h y := fun y _ ↦ by
      have := (hh_lu y).2
      dsimp only [u]
      linarith
    intro y hy
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero y hy)).symm
  have hfun : h = fun y ↦ if y ∈ A then ℓ y else u y := by
    ext y
    split_ifs with hy
    · exact h_in y hy
    · exact h_out y (Finset.mem_compl.mpr hy)
  rw [hfun, cornerMeasure_def]

private lemma cornerMeasure_injOn_fin4 :
    Set.InjOn
      (cornerMeasure (fun j : Fin 4 ↦ ((uniformSimplex 4).weights j : ℝ))
        (fun j : Fin 4 ↦ (1 + 1) * ((uniformSimplex 4).weights j : ℝ)))
      {A : Finset (Fin 4) | A.Nonempty ∧ A ≠ Finset.univ} := by
  let ℓ : Fin 4 → ℝ := fun j ↦ ((uniformSimplex 4).weights j : ℝ)
  let u : Fin 4 → ℝ := fun j ↦ (1 + 1) * ((uniformSimplex 4).weights j : ℝ)
  intro A hA B hB heq
  have hprobA : IsProbabilityMeasure (cornerMeasure ℓ u A) :=
    isProbabilityMeasure_cornerMeasure (fun y ↦ (uniformSimplex 4).weights y |>.coe_nonneg)
      (fun y ↦ by dsimp only [ℓ, u]; linarith [((uniformSimplex 4).weights y).coe_nonneg])
      (by simp only [StdSimplex.sum_coe_weights]; exact zero_lt_one) A
  have hprobB : IsProbabilityMeasure (cornerMeasure ℓ u B) :=
    isProbabilityMeasure_cornerMeasure (fun y ↦ (uniformSimplex 4).weights y |>.coe_nonneg)
      (fun y ↦ by dsimp only [ℓ, u]; linarith [((uniformSimplex 4).weights y).coe_nonneg])
      (by simp only [StdSimplex.sum_coe_weights]; exact zero_lt_one) B
  have hZA_pos : 0 < ∑ z : Fin 4, (if z ∈ A then ℓ z else u z) := by
    refine Finset.sum_pos (fun z _ ↦ ?_) ⟨0, Finset.mem_univ _⟩
    dsimp only [ℓ, u]; rw [uniformSimplex_weights]; split_ifs <;> norm_num
  have hZB_pos : 0 < ∑ z : Fin 4, (if z ∈ B then ℓ z else u z) := by
    refine Finset.sum_pos (fun z _ ↦ ?_) ⟨0, Finset.mem_univ _⟩
    dsimp only [ℓ, u]; rw [uniformSimplex_weights]; split_ifs <;> norm_num
  have hvalA : ∀ y : Fin 4,
      (cornerMeasure ℓ u A).real {y} =
        (if y ∈ A then (1 / 4 : ℝ) else 1 / 2) / ∑ z : Fin 4, (if z ∈ A then ℓ z else u z) :=
    fun y ↦ by
      rw [← measureToFun_apply, cornerMeasure_def, measureToFun_funToMeasure]
      · dsimp only [ℓ, u]; simp_rw [uniformSimplex_weights]; norm_num
      · intro w; refine div_nonneg ?_ hZA_pos.le
        dsimp only [ℓ, u]; rw [uniformSimplex_weights]; split_ifs <;> norm_num
  have hvalB : ∀ y : Fin 4,
      (cornerMeasure ℓ u B).real {y} =
        (if y ∈ B then (1 / 4 : ℝ) else 1 / 2) / ∑ z : Fin 4, (if z ∈ B then ℓ z else u z) :=
    fun y ↦ by
      rw [← measureToFun_apply, cornerMeasure_def, measureToFun_funToMeasure]
      · dsimp only [ℓ, u]; simp_rw [uniformSimplex_weights]; norm_num
      · intro w; refine div_nonneg ?_ hZB_pos.le
        dsimp only [ℓ, u]; rw [uniformSimplex_weights]; split_ifs <;> norm_num
  have hltA : ∀ y z : Fin 4,
      (y ∈ A ∧ z ∉ A) ↔ (cornerMeasure ℓ u A).real {y} < (cornerMeasure ℓ u A).real {z} := by
    intro y z
    rw [hvalA y, hvalA z, div_lt_div_iff_of_pos_right hZA_pos]
    by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;> simp [hy, hz] <;> norm_num
  have hltB : ∀ y z : Fin 4,
      (y ∈ B ∧ z ∉ B) ↔ (cornerMeasure ℓ u B).real {y} < (cornerMeasure ℓ u B).real {z} := by
    intro y z
    rw [hvalB y, hvalB z, div_lt_div_iff_of_pos_right hZB_pos]
    by_cases hy : y ∈ B <;> by_cases hz : z ∈ B <;> simp [hy, hz] <;> norm_num
  have hmin_iff : ∀ y : Fin 4, y ∈ A ↔ ∃ z : Fin 4,
      (cornerMeasure ℓ u A).real {y} < (cornerMeasure ℓ u A).real {z} := fun y ↦ by
    constructor
    · intro hy
      obtain ⟨z, hz⟩ : ∃ z : Fin 4, z ∉ A := by
        by_contra hno; push Not at hno
        exact hA.2 (Finset.eq_univ_iff_forall.mpr hno)
      exact ⟨z, (hltA y z).mp ⟨hy, hz⟩⟩
    · rintro ⟨z, hlt⟩; exact ((hltA y z).mpr hlt).1
  have hmin_iffB : ∀ y : Fin 4, y ∈ B ↔ ∃ z : Fin 4,
      (cornerMeasure ℓ u B).real {y} < (cornerMeasure ℓ u B).real {z} := fun y ↦ by
    constructor
    · intro hy
      obtain ⟨z, hz⟩ : ∃ z : Fin 4, z ∉ B := by
        by_contra hno; push Not at hno
        exact hB.2 (Finset.eq_univ_iff_forall.mpr hno)
      exact ⟨z, (hltB y z).mp ⟨hy, hz⟩⟩
    · rintro ⟨z, hlt⟩; exact ((hltB y z).mpr hlt).1
  ext y
  rw [hmin_iff y, hmin_iffB y, heq]

/-- For `idecInterval (uniformSimplex 4) 1`, every finite subset `S : Finset (Measure (Fin 4))`
of the interval whose credal hull reproduces all subset lower probabilities must contain all `14`
distinct proper nonempty `cornerMeasure`s, forcing `14 ≤ S.card` and
`2 * Fintype.card (Fin 4) < S.card`. -/
theorem corEquiv_2Y_counterexample_in_interval (S : Finset (Measure (Fin 4)))
    (hS_in : ∀ P ∈ S, P ∈ idecInterval (uniformSimplex 4) 1)
    (hS_low : ∀ A : Finset (Fin 4),
      lowerProb (credalHull (S : Set (Measure (Fin 4)))) (A : Set (Fin 4)) =
        lowerProb (idecInterval (uniformSimplex 4) 1) (A : Set (Fin 4))) :
    14 ≤ S.card ∧ 2 * Fintype.card (Fin 4) < S.card := by
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hlow_univ := hS_low Finset.univ
    have hcred_empty : credalHull (S : Set (Measure (Fin 4))) = ∅ := by
      ext P
      simp only [mem_credalHull_iff, hne, Finset.coe_empty, Set.image_empty, convexHull_empty,
        Set.mem_empty_iff_false, and_false]
    rw [hcred_empty, lowerProb_apply, Set.image_empty, Real.sInf_empty] at hlow_univ
    have hidec_univ : lowerProb (idecInterval (uniformSimplex 4) 1) (Finset.univ : Finset (Fin 4)) =
        1 := by
      rw [Finset.coe_univ, lowerProb_univ (nonempty_idecInterval _ (by norm_num))
        fun _ hP ↦ isProbabilityMeasure_of_mem_idecInterval hP]
    linarith
  have hS_prob : ∀ P ∈ (S : Set (Measure (Fin 4))), IsProbabilityMeasure P := fun P hP ↦
    isProbabilityMeasure_of_mem_idecInterval (hS_in P hP)
  let ℓ : Fin 4 → ℝ := fun j ↦ ((uniformSimplex 4).weights j : ℝ)
  let u : Fin 4 → ℝ := fun j ↦ (1 + 1) * ((uniformSimplex 4).weights j : ℝ)
  let proper : Finset (Finset (Fin 4)) :=
    Finset.univ.filter fun A : Finset (Fin 4) ↦ A.Nonempty ∧ A ≠ Finset.univ
  have hcard_prop : proper.card = 14 := by decide
  have hcorner_mem : ∀ A ∈ proper, cornerMeasure ℓ u A ∈ S := by
    intro A hA
    obtain ⟨_, hA_ne, hA_nu⟩ := Finset.mem_filter.mp hA
    obtain ⟨P, hPS, hPmin⟩ := S.exists_min_image (fun P ↦ P.real (A : Set (Fin 4))) hS_ne
    have hlowS : lowerProb (S : Set (Measure (Fin 4))) (A : Set (Fin 4)) =
        P.real (A : Set (Fin 4)) := by
      rw [lowerProb_apply]
      refine le_antisymm (csInf_le (bddBelow_image_measureReal (S : Set (Measure (Fin 4))) _)
        ⟨P, hPS, rfl⟩) (le_csInf ((Finset.coe_nonempty.mpr hS_ne).image _) ?_)
      rintro _ ⟨Q, hQS, rfl⟩
      exact hPmin Q hQS
    have hP_eq_low : P.real (A : Set (Fin 4)) =
        lowerProb (idecInterval (uniformSimplex 4) 1) (A : Set (Fin 4)) := by
      rw [← hlowS, ← lowerProb_credalHull hS_ne hS_prob, hS_low A]
    have huniq := cornerMeasure_unique_minimizer_fin4 A hA_ne hA_nu (hS_in P hPS) hP_eq_low
    rwa [← huniq]
  have hle : proper.card ≤ S.card :=
    Finset.card_le_card_of_injOn (cornerMeasure ℓ u) hcorner_mem
      (fun A hA B hB heq ↦ cornerMeasure_injOn_fin4 (Finset.mem_filter.mp hA).2
        (Finset.mem_filter.mp hB).2 heq)
  rw [hcard_prop] at hle
  exact ⟨hle, by rw [Fintype.card_fin]; omega⟩

/-- For any finite set `S : Finset (Measure (Fin 6))` of probability measures whose credal hull
reproduces the lower probabilities of `idecInterval (uniformSimplex 6) 1` on all subsets
`A : Finset (Fin 6)`, each element of `S` minimizes at most one 2-element subset, forcing
`15 ≤ S.card` and `2 * Fintype.card (Fin 6) < S.card`. -/
theorem corEquiv_2Y_counterexample_arbitrary (S : Finset (Measure (Fin 6)))
    (hS_prob : ∀ P ∈ S, IsProbabilityMeasure P)
    (hS_low : ∀ A : Finset (Fin 6),
      lowerProb (credalHull (S : Set (Measure (Fin 6)))) (A : Set (Fin 6)) =
        lowerProb (idecInterval (uniformSimplex 6) 1) (A : Set (Fin 6))) :
    15 ≤ S.card ∧ 2 * Fintype.card (Fin 6) < S.card := by
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hlow_univ := hS_low Finset.univ
    have hcred_empty : credalHull (S : Set (Measure (Fin 6))) = ∅ := by
      ext P
      simp only [mem_credalHull_iff, hne, Finset.coe_empty, Set.image_empty, convexHull_empty,
        Set.mem_empty_iff_false, and_false]
    rw [hcred_empty, lowerProb_apply, Set.image_empty, Real.sInf_empty] at hlow_univ
    have hidec_univ : lowerProb (idecInterval (uniformSimplex 6) 1) (Finset.univ : Finset (Fin 6)) =
        1 := by
      rw [Finset.coe_univ, lowerProb_univ (nonempty_idecInterval _ (by norm_num))
        fun _ hP ↦ isProbabilityMeasure_of_mem_idecInterval hP]
    linarith
  have hlow_card : ∀ C : Finset (Fin 6),
      lowerProb (idecInterval (uniformSimplex 6) 1) (C : Set (Fin 6)) =
        (C.card : ℝ) / (12 - (C.card : ℝ)) := by
    intro C
    rw [lowerProb_idecInterval_eq_sum_sub (uniformSimplex 6) (by norm_num) C]
    have hsum : ∑ y ∈ C, ((uniformSimplex 6).weights y : ℝ) = (C.card : ℝ) / 6 := by
      simp [uniformSimplex_weights, div_eq_mul_inv]
    rw [hsum]
    have hle6 : (C.card : ℝ) ≤ 6 := by exact_mod_cast C.card_le_univ
    have hden : 0 < 12 - (C.card : ℝ) := by linarith
    have hden2 : 0 < (C.card : ℝ) / 6 + (1 + 1) * (1 - (C.card : ℝ) / 6) := by linarith
    rw [div_eq_div_iff hden2.ne' hden.ne']
    ring
  have hP_ge : ∀ P ∈ S, ∀ C : Finset (Fin 6),
      (C.card : ℝ) / (12 - (C.card : ℝ)) ≤ P.real (C : Set (Fin 6)) := by
    intro P hP C
    have hmem : P ∈ credalHull (S : Set (Measure (Fin 6))) :=
      subset_credalHull hS_prob hP
    rw [← hlow_card C, ← hS_low C]
    exact lowerProb_le_of_mem hmem (C : Set (Fin 6))
  let pairs : Finset (Finset (Fin 6)) := Finset.univ.powersetCard 2
  have hcard_pairs : pairs.card = 15 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  let pick : Finset (Fin 6) → Measure (Fin 6) := fun A ↦
    (S.exists_min_image (fun P ↦ P.real (A : Set (Fin 6))) hS_ne).choose
  have hpick_mem : ∀ A ∈ pairs, pick A ∈ S := fun A _ ↦
    (S.exists_min_image (fun P ↦ P.real (A : Set (Fin 6))) hS_ne).choose_spec.1
  have hpick_val : ∀ A ∈ pairs, (pick A).real (A : Set (Fin 6)) = 1 / 5 := by
    intro A hA
    have hcard2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    have hspec := (S.exists_min_image (fun P ↦ P.real (A : Set (Fin 6))) hS_ne).choose_spec
    have hlowS : lowerProb (S : Set (Measure (Fin 6))) (A : Set (Fin 6)) =
        (pick A).real (A : Set (Fin 6)) := by
      rw [lowerProb_apply]
      refine le_antisymm (csInf_le (bddBelow_image_measureReal (S : Set (Measure (Fin 6))) _)
        ⟨pick A, hspec.1, rfl⟩) (le_csInf ((Finset.coe_nonempty.mpr hS_ne).image _) ?_)
      rintro _ ⟨Q, hQS, rfl⟩
      exact hspec.2 Q hQS
    rw [← hlowS, ← lowerProb_credalHull hS_ne hS_prob, hS_low A, hlow_card A, hcard2]
    norm_num
  have hpick_inj : Set.InjOn pick (pairs : Set (Finset (Fin 6))) := by
    intro A hA B hB heq
    by_contra hne
    have hcardA : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    have hcardB : B.card = 2 := (Finset.mem_powersetCard.mp hB).2
    let P := pick A
    have hPS : P ∈ S := hpick_mem A hA
    have _ : IsProbabilityMeasure P := hS_prob P hPS
    have hPA : P.real (A : Set (Fin 6)) = 1 / 5 := hpick_val A hA
    have hPB : P.real (B : Set (Fin 6)) = 1 / 5 := by
      change (pick A).real (B : Set (Fin 6)) = 1 / 5
      rw [heq]; exact hpick_val B hB
    have hadd : P.real ((A : Set (Fin 6)) ∪ B) + P.real ((A : Set (Fin 6)) ∩ B) =
        P.real (A : Set (Fin 6)) + P.real (B : Set (Fin 6)) :=
      measureReal_union_add_inter A.measurableSet
    have hinter_lt : (A ∩ B).card < 2 := by
      have hleA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      by_contra hge
      have heq_card : (A ∩ B).card = 2 := by omega
      have hsubA : A ⊆ B := by
        have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by omega)
        exact h1 ▸ Finset.inter_subset_right
      exact hne (Finset.eq_of_subset_of_card_le hsubA (by omega))
    rcases (show (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 by omega) with h0 | h1
    · have hunion : (A ∪ B).card = 4 := by
        have := Finset.card_inter_add_card_union A B
        omega
      have hAB0 : (A : Set (Fin 6)) ∩ B = ∅ := by
        rw [← Finset.coe_inter, Finset.card_eq_zero.mp h0, Finset.coe_empty]
      have hPint0 : P.real ((A : Set (Fin 6)) ∩ B) = 0 := by
        rw [hAB0, measureReal_empty]
      have hge4 := hP_ge P hPS (A ∪ B)
      rw [hunion, Finset.coe_union] at hge4
      norm_num at hge4
      linarith
    · have hunion : (A ∪ B).card = 3 := by
        have := Finset.card_inter_add_card_union A B
        omega
      have hge1 := hP_ge P hPS (A ∩ B)
      rw [h1, Finset.coe_inter] at hge1
      have hge3 := hP_ge P hPS (A ∪ B)
      rw [hunion, Finset.coe_union] at hge3
      norm_num at hge1 hge3
      linarith
  have hle : pairs.card ≤ S.card := Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
  rw [hcard_pairs] at hle
  exact ⟨hle, by rw [Fintype.card_fin]; omega⟩

end ErratumFourCorEquivTwoY

section PipelineNonVacuityWitnesses

private def cdecN3 : Fin 3 → ℝ := ![1, 1, 1]
private def cdecQ3 : Fin 2 → Fin 3 → ℝ := ![![61, 0, 0], ![59, 2, 0]]

private lemma cdecN3_nonneg (j : Fin 3) : 0 ≤ cdecN3 j := by
  fin_cases j <;> norm_num [cdecN3]

private lemma cdecQ3_nonneg (s : Fin 2) (j : Fin 3) : 0 ≤ cdecQ3 s j := by
  fin_cases s <;> fin_cases j <;> norm_num [cdecQ3]

private lemma cdecSimplex0_weights (j : Fin 3) :
    ((nfPredictiveSimplex cdecN3_nonneg (cdecQ3_nonneg 0)).weights j : ℝ) =
      (![62 / 64, 1 / 64, 1 / 64] : Fin 3 → ℝ) j := by
  rw [nfPredictiveSimplex_weights, Fin.sum_univ_three]
  fin_cases j <;> norm_num [cdecN3, cdecQ3]

private lemma cdecSimplex1_weights (j : Fin 3) :
    ((nfPredictiveSimplex cdecN3_nonneg (cdecQ3_nonneg 1)).weights j : ℝ) =
      (![60 / 64, 3 / 64, 1 / 64] : Fin 3 → ℝ) j := by
  rw [nfPredictiveSimplex_weights, Fin.sum_univ_three]
  fin_cases j <;> norm_num [cdecN3, cdecQ3]

private lemma logb_two_gt_of_pow_lt {x : ℝ} {p : ℤ} {q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (hpow : (2 : ℝ) ^ p < x ^ q) :
    ((p : ℝ) / (q : ℝ)) < Real.logb 2 x := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx]
  have hpow_lt : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q < x ^ q := by
    rw [← Real.rpow_natCast (2 ^ ((p : ℝ) / (q : ℝ))), ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hq0, Real.rpow_intCast]
    exact hpow
  exact (pow_lt_pow_iff_left₀ (by positivity) hx.le hq.ne').mp hpow_lt

/-- **Joint CDEC pipeline witness**: instantiates a non-degenerate `k = 3, S = 2`
normalizing-flow ensemble (`S < k`) through Bayesian Dirichlet updating, `predictiveCredalSet`,
`extremeMeasures` identification, credal uncertainty bounds and decomposition, CDEC prediction
(`cdecDecide = .predict {0}`), `(1 - γ)`-IHDR verification, and `IsLeastImplausibleClass` jointly
under standard Lean axioms. -/
theorem fullCDEC_pipeline_witness :
    ∃ (n : Fin 3 → ℝ) (q : Fin 2 → Fin 3 → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
      (hne : (predictiveCredalSet n q hn hq).Nonempty)
      (hprob : ∀ P ∈ predictiveCredalSet n q hn hq, IsProbabilityMeasure P),
      let 𝓟 := predictiveCredalSet n q hn hq
      let P_ex : Fin 2 → Measure (Fin 3) := fun s ↦ nfPredictiveMeasure hn (hq s)
      (∀ s, (dirichletMeasure uniformDirichletPrior).weighted
          (fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts n (q s)) π)) =
        dirichletMeasure (posteriorParams uniformDirichletPrior (virtualCounts n (q s)))) ∧
      IsFGCS 𝓟 ∧
      Set.range P_ex = extremeMeasures 𝓟 ∧
      totalUncertainty 𝓟 ∈ Set.Icc (tuLowerBound P_ex) (tuUpperBound P_ex) ∧
      totalUncertainty 𝓟 = aleatoricUncertainty 𝓟 + epistemicUncertainty 𝓟 ∧
      cdecDecide 𝓟 P_ex hne hprob (1 / 20 : ℝ) (1 / 10 : ℝ) (by norm_num) = .predict {0} ∧
      IsIHDR 𝓟 (1 / 10 : ℝ) {0} ∧
      IsLeastImplausibleClass 𝓟 0 := by
  let 𝓟 := predictiveCredalSet cdecN3 cdecQ3 cdecN3_nonneg cdecQ3_nonneg
  let P_ex : Fin 2 → Measure (Fin 3) := fun s ↦ nfPredictiveMeasure cdecN3_nonneg (cdecQ3_nonneg s)
  have hP_prob : ∀ s : Fin 2, IsProbabilityMeasure (P_ex s) := fun s ↦ by
    dsimp only [P_ex]; rw [nfPredictiveMeasure_def]; infer_instance
  have hne : 𝓟.Nonempty := ⟨P_ex 0, by
    dsimp only [𝓟]
    rw [predictiveCredalSet_def]
    exact subset_credalHull (by rintro _ ⟨s, rfl⟩; exact hP_prob s) ⟨0, rfl⟩⟩
  have hfgcs : IsFGCS 𝓟 := predictiveCredalSet_isFGCS cdecN3 cdecQ3 cdecN3_nonneg cdecQ3_nonneg
  have hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure hP
  refine ⟨cdecN3, cdecQ3, cdecN3_nonneg, cdecQ3_nonneg, hne, hprob, ?_⟩
  dsimp only
  change (∀ s : Fin 2, (dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts cdecN3 (cdecQ3 s)) π)) =
      dirichletMeasure (posteriorParams uniformDirichletPrior (virtualCounts cdecN3 (cdecQ3 s)))) ∧
    IsFGCS 𝓟 ∧
    Set.range P_ex = extremeMeasures 𝓟 ∧
    totalUncertainty 𝓟 ∈ Set.Icc (tuLowerBound P_ex) (tuUpperBound P_ex) ∧
    totalUncertainty 𝓟 = aleatoricUncertainty 𝓟 + epistemicUncertainty 𝓟 ∧
    cdecDecide 𝓟 P_ex hne hprob (1 / 20 : ℝ) (1 / 10 : ℝ) (by norm_num) = .predict {0} ∧
    IsIHDR 𝓟 (1 / 10 : ℝ) {0} ∧
    IsLeastImplausibleClass 𝓟 0
  have hP0_0 : (P_ex 0).real {0} = 62 / 64 := by
    dsimp only [P_ex]
    rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton, cdecSimplex0_weights]
    norm_num
  have hP0_2 : (P_ex 0).real {2} = 1 / 64 := by
    dsimp only [P_ex]
    rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton, cdecSimplex0_weights]
    norm_num
  have hP1_0 : (P_ex 1).real {0} = 60 / 64 := by
    dsimp only [P_ex]
    rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton, cdecSimplex1_weights]
    norm_num
  have hP1_2 : (P_ex 1).real {2} = 1 / 64 := by
    dsimp only [P_ex]
    rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton, cdecSimplex1_weights]
    norm_num
  have hrange : Set.range P_ex = extremeMeasures 𝓟 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      refine (mem_extremeMeasures_iff_not_convexComb hprob).mpr ?_
      refine ⟨by
        dsimp only [𝓟]
        rw [predictiveCredalSet_def]
        exact subset_credalHull (by rintro _ ⟨t, rfl⟩; exact hP_prob t) ⟨s, rfl⟩, ?_⟩
      intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab hcomb
      have _ := hprob Q₁ hQ₁
      have _ := hprob Q₂ hQ₂
      have hQ_bounds : ∀ Q ∈ 𝓟, 60 / 64 ≤ Q.real {0} ∧ Q.real {0} ≤ 62 / 64 ∧
          Q.real {2} = 1 / 64 := fun Q hQ ↦ by
        dsimp only [𝓟] at hQ
        rw [predictiveCredalSet_def] at hQ
        obtain ⟨_, w, R, hw0, hw1, hR_range, hR_comb⟩ :=
          exists_convex_comb_of_mem_credalHull (by rintro _ ⟨t, rfl⟩; exact hP_prob t) hQ
        have hR0 : ∀ i, 60 / 64 ≤ (R i).real {0} ∧ (R i).real {0} ≤ 62 / 64 ∧
            (R i).real {2} = 1 / 64 := fun i ↦ by
          obtain ⟨t, ht⟩ := hR_range i
          rw [← ht]
          fin_cases t
          · exact ⟨by rw [hP0_0]; norm_num, by rw [hP0_0], hP0_2⟩
          · exact ⟨by rw [hP1_0], by rw [hP1_0]; norm_num, hP1_2⟩
        have h0_eq := hR_comb {0}
        have h2_eq := hR_comb {2}
        refine ⟨?_, ?_, ?_⟩
        · calc
            (60 / 64 : ℝ) = ∑ i, w i * (60 / 64) := by rw [← Finset.sum_mul, hw1, one_mul]
            _ ≤ ∑ i, w i * (R i).real {0} := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hR0 i).1 (hw0 i)
            _ = Q.real {0} := h0_eq.symm
        · calc
            Q.real {0} = ∑ i, w i * (R i).real {0} := h0_eq
            _ ≤ ∑ i, w i * (62 / 64) := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hR0 i).2.1 (hw0 i)
            _ = 62 / 64 := by rw [← Finset.sum_mul, hw1, one_mul]
        · rw [h2_eq]
          simp_rw [fun i ↦ (hR0 i).2.2, ← Finset.sum_mul, hw1, one_mul]
      have h1 := hQ_bounds Q₁ hQ₁
      have h2 := hQ_bounds Q₂ hQ₂
      have heq_coord : ∀ Q₁' Q₂' : Measure (Fin 3), IsProbabilityMeasure Q₁' →
          IsProbabilityMeasure Q₂' → Q₁'.real {0} = Q₂'.real {0} →
          Q₁'.real {2} = Q₂'.real {2} → Q₁' = Q₂' := fun Q₁' Q₂' _ _ h0 h2' ↦ by
        refine measureToFun_inj_of_isFiniteMeasure ?_
        ext j
        have hs1 := measureToFun_sum_eq_one Q₁'
        have hs2 := measureToFun_sum_eq_one Q₂'
        rw [Fin.sum_univ_three] at hs1 hs2
        simp only [measureToFun_apply] at hs1 hs2 ⊢
        fin_cases j
        · exact h0
        · change Q₁'.real {1} = Q₂'.real {1}; linarith
        · exact h2'
      fin_cases s
      · have hcomb0 := hcomb {0}
        rw [hP0_0] at hcomb0
        have hq1_0 : Q₁.real {0} = 62 / 64 := by nlinarith
        have hq2_0 : Q₂.real {0} = 62 / 64 := by nlinarith
        exact ⟨heq_coord Q₁ (P_ex 0) ‹_› (hP_prob 0) (hq1_0.trans hP0_0.symm)
            (h1.2.2.trans hP0_2.symm),
          heq_coord Q₂ (P_ex 0) ‹_› (hP_prob 0) (hq2_0.trans hP0_0.symm)
            (h2.2.2.trans hP0_2.symm)⟩
      · have hcomb0 := hcomb {0}
        rw [hP1_0] at hcomb0
        have hq1_0 : Q₁.real {0} = 60 / 64 := by nlinarith
        have hq2_0 : Q₂.real {0} = 60 / 64 := by nlinarith
        exact ⟨heq_coord Q₁ (P_ex 1) ‹_› (hP_prob 1) (hq1_0.trans hP1_0.symm)
            (h1.2.2.trans hP1_2.symm),
          heq_coord Q₂ (P_ex 1) ‹_› (hP_prob 1) (hq2_0.trans hP1_0.symm)
            (h2.2.2.trans hP1_2.symm)⟩
    · exact extremeMeasures_predictiveCredalSet_subset cdecN3 cdecQ3 cdecN3_nonneg cdecQ3_nonneg
  have hlog31_32 : ((-1 : ℤ) : ℝ) / (8 : ℕ) < Real.logb 2 (31 / 32 : ℝ) :=
    logb_two_gt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  have hlog15_16 : ((-1 : ℤ) : ℝ) / (8 : ℕ) < Real.logb 2 (15 / 16 : ℝ) :=
    logb_two_gt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  have hlog3_64 : ((-5 : ℤ) : ℝ) / (1 : ℕ) < Real.logb 2 (3 / 64 : ℝ) :=
    logb_two_gt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  have hlog_1_64 : Real.logb 2 (1 / 64 : ℝ) = -6 := by
    have h64 : (1 / 64 : ℝ) = (2 : ℝ) ^ (-6 : ℝ) := by
      rw [show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [h64, Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num at hlog31_32 hlog15_16 hlog3_64
  have hH0 : shannonEntropyBase2 (P_ex 0) < 9 / 20 := by
    dsimp only [P_ex]
    rw [nfPredictiveMeasure_def, shannonEntropyBase2_categoricalMeasure, Fin.sum_univ_three]
    rw [cdecSimplex0_weights 0, cdecSimplex0_weights 1, cdecSimplex0_weights 2]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hlog_1_64]
    nlinarith
  have hH1 : shannonEntropyBase2 (P_ex 1) < 9 / 20 := by
    dsimp only [P_ex]
    rw [nfPredictiveMeasure_def, shannonEntropyBase2_categoricalMeasure, Fin.sum_univ_three]
    rw [cdecSimplex1_weights 0, cdecSimplex1_weights 1, cdecSimplex1_weights 2]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hlog_1_64]
    nlinarith
  have huTU : tuUpperBound P_ex < 29 / 20 := by
    rw [tuUpperBound_def, supConvexEntropy_eq_sup']
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s ↦ shannonEntropyBase2 (P_ex s)) <
        9 / 20 := by
      rw [Finset.sup'_lt_iff]; intro s _; fin_cases s <;> assumption
    have hlog2 : Real.logb 2 (Fintype.card (Fin 2)) = 1 := by
      rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    linarith
  have hlog3 : (3 : ℝ) / 2 < Real.logb 2 (Fintype.card (Fin 3)) := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    simpa using logb_two_gt_of_pow_lt (x := (3 : ℝ)) (p := 3) (q := 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hcond : Real.logb 2 (Fintype.card (Fin 3)) - tuUpperBound P_ex ≥ 1 / 20 := by linarith
  have hlow0 : lowerProb 𝓟 ({0} : Set (Fin 3)) = 60 / 64 := by
    dsimp only [𝓟]
    rw [lowerProb_predictiveCredalSet_singleton]
    have hinf : (Finset.univ.inf' Finset.univ_nonempty
        fun s ↦ ((nfPredictiveSimplex cdecN3_nonneg (cdecQ3_nonneg s)).weights 0 : ℝ)) =
        60 / 64 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun s ↦ ((nfPredictiveSimplex cdecN3_nonneg
          (cdecQ3_nonneg s)).weights 0 : ℝ)) (Finset.mem_univ 1)).trans_eq
          (by rw [cdecSimplex1_weights]; norm_num)
      · rw [Finset.le_inf'_iff]; intro s _
        fin_cases s
        · rw [cdecSimplex0_weights]; norm_num
        · rw [cdecSimplex1_weights]; norm_num
    exact hinf
  have hihdr0 : IsIHDR 𝓟 (1 / 10 : ℝ) {0} := by
    rw [isIHDR_iff]
    refine ⟨by rw [Finset.coe_singleton, hlow0]; norm_num, fun T hT ↦ ?_⟩
    by_cases h0 : T = ∅
    · subst h0; rw [Finset.coe_empty, lowerProb_empty] at hT; linarith
    · exact Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0))
  have hcdec_ihdr : cdecIHDR 𝓟 (1 / 10 : ℝ) hne hprob (by norm_num) = {0} := by
    have h := isIHDR_cdecIHDR (𝓟 := 𝓟) hne hprob (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [isIHDR_iff] at h
    have hcard_le : (cdecIHDR 𝓟 (1 / 10 : ℝ) hne hprob (by norm_num)).card ≤ 1 := by
      simpa using h.2 {0} (isIHDR_iff.mp hihdr0).1
    by_cases h0 : cdecIHDR 𝓟 (1 / 10 : ℝ) hne hprob (by norm_num) = ∅
    · have hc := h.1; rw [h0, Finset.coe_empty, lowerProb_empty] at hc; linarith
    · have hcard1 : (cdecIHDR 𝓟 (1 / 10 : ℝ) hne hprob (by norm_num)).card = 1 :=
        le_antisymm hcard_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0))
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have ha_cov := h.1
      rw [ha, Finset.coe_singleton] at ha_cov
      have hmem0 : P_ex 0 ∈ 𝓟 := by
        dsimp only [𝓟]
        rw [predictiveCredalSet_def]
        exact subset_credalHull (by rintro _ ⟨s, rfl⟩; exact hP_prob s) ⟨0, rfl⟩
      have ha_le : 1 - 1 / 10 ≤ (P_ex 0).real {a} :=
        ha_cov.trans (lowerProb_le_of_mem hmem0 {a})
      dsimp only [P_ex] at ha_le
      rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton, cdecSimplex0_weights]
        at ha_le
      fin_cases a
      · exact ha
      · norm_num at ha_le
      · norm_num at ha_le
  have hdec :
      cdecDecide 𝓟 P_ex hne hprob (1 / 20 : ℝ) (1 / 10 : ℝ) (by norm_num) = .predict {0} := by
    rw [cdecDecide_eq_predict_iff]
    exact ⟨hcond, hcdec_ihdr.symm⟩
  have hleast : IsLeastImplausibleClass 𝓟 0 := by
    rw [isLeastImplausibleClass_predictiveCredalSet_iff cdecN3 cdecQ3 cdecN3_nonneg cdecQ3_nonneg
      hrange 0]
    intro y
    fin_cases y
    · exact le_rfl
    · refine (Finset.inf'_le (fun s ↦ (P_ex s).real {1}) (Finset.mem_univ 0)).trans ?_
      rw [Finset.le_inf'_iff]; intro s _
      dsimp only [P_ex]
      rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton, cdecSimplex0_weights]
      fin_cases s <;> dsimp only [P_ex] <;>
        rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton]
      · rw [cdecSimplex0_weights]; norm_num
      · rw [cdecSimplex1_weights]; norm_num
    · refine (Finset.inf'_le (fun s ↦ (P_ex s).real {2}) (Finset.mem_univ 0)).trans ?_
      rw [Finset.le_inf'_iff]; intro s _
      dsimp only [P_ex]
      rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton, cdecSimplex0_weights]
      fin_cases s <;> dsimp only [P_ex] <;>
        rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton]
      · rw [cdecSimplex0_weights]; norm_num
      · rw [cdecSimplex1_weights]; norm_num
  exact ⟨fun s ↦ weighted_uniformDirichletPrior_likelihoodFun cdecN3_nonneg cdecQ3_nonneg s,
    hfgcs, hrange, totalUncertainty_mem_Icc hfgcs hne hrange,
    totalUncertainty_eq_aleatoric_add_epistemic 𝓟, hdec, hihdr0, hleast⟩

private def idecWitN4 : Fin 4 → ℝ := ![1, 1, 1, 1]
private def idecWitQ4 : Fin 4 → ℝ := ![34, 9, 3, 0]

private lemma idecWitN4_nonneg (j : Fin 4) : 0 ≤ idecWitN4 j := by
  fin_cases j <;> norm_num [idecWitN4]

private lemma idecWitQ4_nonneg (j : Fin 4) : 0 ≤ idecWitQ4 j := by
  fin_cases j <;> norm_num [idecWitQ4]

/-- **Joint IDEC pipeline witness**: realizes `exIntSimplex` via `nfPredictiveSimplex`
(`n = ![1, 1, 1, 1]`, `q = ![34, 9, 3, 0]`), verifies Bayesian conjugate Dirichlet updating,
computes `repairedDStar = 30 / 19`, runs `idecDecideRepaired` to return `.predict {0, 1, 2}`, and
verifies `IsIHDR`, `idecTU = idecAU + idecEU`, and `idecConservativeness_at_optimalDStar`. -/
theorem fullIDEC_pipeline_witness :
    ∃ (n q : Fin 4 → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ j, 0 ≤ q j),
      let π' := nfPredictiveSimplex hn hq
      π' = exIntSimplex ∧
      (dirichletMeasure uniformDirichletPrior).weighted
          (fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts n q) π)) =
        dirichletMeasure (posteriorParams uniformDirichletPrior (virtualCounts n q)) ∧
      repairedDStar π' (1 / 20 : ℝ) = 30 / 19 ∧
      idecDecideRepaired π' (1 / 2 : ℝ) (1 / 20 : ℝ) = .predict {0, 1, 2} ∧
      IsIHDR (idecInterval π' (repairedDStar π' (1 / 20 : ℝ))) (1 / 20 : ℝ) {0, 1, 2} ∧
      idecTU π' (repairedDStar π' (1 / 20 : ℝ)) =
        idecAU π' + idecEU π' (repairedDStar π' (1 / 20 : ℝ)) ∧
      lowerProb (idecInterval π' (repairedDStar π' (1 / 20 : ℝ)))
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 1 - (1 / 20 : ℝ) ∧
      upperProb (idecInterval π' (repairedDStar π' (1 / 20 : ℝ)))
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) - (1 - (1 / 20 : ℝ)) =
        (1 / 20 : ℝ) * (1 - 1 / 20) * (30 / 19) * (2 + 30 / 19) /
          ((1 - 1 / 20) * (1 + 30 / 19) ^ 2 + 1 / 20) := by
  refine ⟨idecWitN4, idecWitQ4, idecWitN4_nonneg, idecWitQ4_nonneg, ?_⟩
  dsimp only
  have hπ_eq : nfPredictiveSimplex idecWitN4_nonneg idecWitQ4_nonneg = exIntSimplex := by
    ext j
    rw [nfPredictiveSimplex_weights, Fin.sum_univ_four, exIntSimplex_weights_eq j]
    fin_cases j <;> norm_num [idecWitN4, idecWitQ4]
  rw [hπ_eq]
  obtain ⟨haug, hcov, hd_eq, _, hihdr⟩ := exInt_optimalDStar_and_ihdr
  have hrep : repairedDStar exIntSimplex (1 / 20 : ℝ) = 30 / 19 := by
    rw [repairedDStar_eq_optimalDStar exIntSimplex (by norm_num) (by norm_num)
      (by rw [haug, hcov]; norm_num), haug, hcov, hd_eq]
  have hau_val : idecAU exIntSimplex = 1309 / 2500 := by
    rw [idecAU_def, variance_catIndex_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [catIndex_apply, exIntSimplex_weights_eq]
    norm_num
  have hpred : idecDecideRepaired exIntSimplex (1 / 2 : ℝ) (1 / 20 : ℝ) = .predict {0, 1, 2} := by
    rw [idecDecideRepaired_eq_predict_iff]
    refine ⟨?_, (repairedHDR_eq_augHDR _ (by norm_num) (by norm_num) |>.trans haug).symm⟩
    rw [hrep, idecPopoviciuMaxVar_def, idecTU_eq_sq_mul_idecAU, hau_val]
    norm_num
  have hcons := idecConservativeness_at_optimalDStar exIntSimplex
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
    ({0, 1, 2} : Finset (Fin 4)) hcov.symm (by norm_num) (by norm_num)
  rw [hd_eq] at hcons
  rw [← hrep] at hihdr
  have hcons1 : lowerProb (idecInterval exIntSimplex (repairedDStar exIntSimplex (1 / 20 : ℝ)))
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = 1 - (1 / 20 : ℝ) := by
    rw [hrep]; exact hcons.1
  have hcons2 : upperProb (idecInterval exIntSimplex (repairedDStar exIntSimplex (1 / 20 : ℝ)))
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) - (1 - (1 / 20 : ℝ)) =
      (1 / 20 : ℝ) * (1 - 1 / 20) * (30 / 19) * (2 + 30 / 19) /
        ((1 - 1 / 20) * (1 + 30 / 19) ^ 2 + 1 / 20) := by
    rw [hrep]; exact hcons.2
  have hw_dir : (dirichletMeasure uniformDirichletPrior).weighted
        (fun π ↦ Real.toNNReal (likelihoodFun (virtualCounts idecWitN4 idecWitQ4) π)) =
      dirichletMeasure (posteriorParams uniformDirichletPrior
        (virtualCounts idecWitN4 idecWitQ4)) := by
    simp_rw [likelihoodFun_def]
    exact weighted_dirichletMeasure_prod_rpow uniformDirichletPrior_pos
      (virtualCounts_nonneg idecWitN4_nonneg idecWitQ4_nonneg)
  exact ⟨rfl, hw_dir, hrep, hpred, hihdr,
    idecTU_eq_idecAU_add_idecEU exIntSimplex _, hcons1, hcons2⟩

end PipelineNonVacuityWitnesses

end Papers.arxiv_2512_05526

end
