module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Papers.arxiv_2507_16529.GeneralLogOdds

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.SubGammaLil
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Posterior Concentration in the General Linear Causal Model

Formalization of the main posterior concentration, consistency, and convergence-rate theorems for
general weighted linear Gaussian structural equation models from Section 4 and Appendix C of
Lungu, Shaska, Kontoyiannis, and Mitra (`arXiv:2507.16529v1`), proved under standard Lean axioms.

## Main declarations

- **Maximal-model exponential concentration**:
  `maximal_posterior_concentrates_ae`.
- **Posterior consistency (`\label{thm:final2}`, part 1)**:
  `semPosterior_tendsto_one_ae`.
- **Non-maximal `1 / √n` lower rate bound (`\label{thm:final2}`, part 2)**:
  `non_maximal_posterior_lower_rate_ae`.
- **Full non-maximal consistency and lower rate theorem**:
  `non_maximal_posterior_consistency_and_lower_rate_ae`.

## Source correspondence

- Section 4: `maximal_posterior_concentrates_ae`, `semPosterior_tendsto_one_ae`,
  `non_maximal_posterior_lower_rate_ae`, and
  `non_maximal_posterior_consistency_and_lower_rate_ae`, building on the
  posterior log-odds asymptotics in `Papers.arxiv_2507_16529.GeneralLogOdds`.
- Appendix C: Schur-complement and supergraph residual quadratic
  expansions supporting `semPosterior_tendsto_one_ae` and `non_maximal_posterior_lower_rate_ae`.

## Formalization Notes

- In Section 2.2 and Section 4, writing `\pi(S \mid \mathbf{X}^n)` with `\propto` omits the
  model-dependent prior normalization factor `\sigma_w^{-\|S\|_0}`, contributing `\sigma / \sigma_w`
  in the `1 / \sqrt{n}` rate constant `\kappa` of `non_maximal_posterior_lower_rate_ae` and
  `non_maximal_posterior_consistency_and_lower_rate_ae`.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph Filter InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators CausalDAG Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

private def semKL {d : ℕ} (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) : ℝ :=
  (InformationTheory.klDiv (semLaw A_star σ) (semLaw (limitSemMatrix D A_star σ) σ)).toReal

private def lilScale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))

private def semLogOdds {d n : ℕ} (D D_star : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (semPosterior D σ σw xs / semPosterior D_star σ σw xs)

private lemma lilScale_ge_one {n : ℕ} (hn16 : 16 ≤ n) : 1 ≤ lilScale n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hll := (one_lt_log_log_of_sixteen_le hn16).le
  dsimp only [lilScale]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : (M.toEuclideanLin x).ofLp = M.mulVec x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M x

private lemma toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    (M.toEuclideanLin x).ofLp i = ∑ j : κ, M i j * x.ofLp j :=
  congrFun (ofLp_toEuclideanLin M x) i

private lemma inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ∑ i : ι, ∑ j : ι, u.ofLp i * M i j * v.ofLp j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_symm_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (a b : EuclideanSpace ℝ ι) :
    ⟪a, M.toEuclideanLin b⟫ = ⟪b, M.toEuclideanLin a⟫ := by
  rw [inner_toEuclideanLin, inner_toEuclideanLin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hMij : M i j = M j i := by simpa using (congrFun (congrFun hM.eq i) j).symm
  rw [hMij]; ring

private lemma inv_toEuclideanLin_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (x : EuclideanSpace ℝ ι) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  change ((Matrix.toLpLin 2 2 M⁻¹).comp (Matrix.toLpLin 2 2 M)) x = x
  rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hM, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-! ### 4. Main Theorems (`\label{thm:final}` and `\label{thm:final2}`) -/
section MainTheorems
variable {d : ℕ}

private lemma tendsto_log_det_semPosteriorSigmaBlock_add_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) (j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det +
          (D.parentCount j : ℝ) * Real.log (n : ℝ))
      atTop (𝓝 (Real.log (limitSigmaBlock D A_star σ j).det)) := by
  have hlim_pos : 0 < (limitSigmaBlock D A_star σ j).det := by
    rw [limitSigmaBlock_def, Matrix.det_smul]
    have := (posDef_popParentGram hA_star hσ D j).inv.det_pos; positivity
  filter_upwards [tendsto_nsmul_semPosteriorSigmaBlock_ae hA_star hσ hσw hind hX D j] with ω hω
  refine ((Real.continuousAt_log hlim_pos.ne').tendsto.comp
    (continuous_id.matrix_det.continuousAt.tendsto.comp hω)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdet_n := (posDef_semPosteriorSigmaBlock D σ hσw (fun i : Fin n ↦ X i ω) j).det_pos
  dsimp only [Function.comp_apply, id_eq]; rw [Matrix.det_smul, D.parentCount_eq_card_parentIdx,
    Real.log_mul (pow_ne_zero _ hn_pos.ne') hdet_n.ne', Real.log_pow, add_comm]

private lemma eventually_abs_log_det_diff_le_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) :
    ∃ C_det > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ j : Fin d, (Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det -
          Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det) +
        ((D.edgeCount : ℝ) - (D_star.edgeCount : ℝ)) * Real.log (n : ℝ)| ≤ C_det := by
  let L_lim : ℝ := ∑ j : Fin d, (Real.log (limitSigmaBlock D A_star σ j).det -
      Real.log (limitSigmaBlock D_star A_star σ j).det)
  refine ⟨|L_lim| + 1, by positivity, ?_⟩; filter_upwards [eventually_all.mpr
      (tendsto_log_det_semPosteriorSigmaBlock_add_ae hA_star hσ hσw hind hX D),
    eventually_all.mpr
      (tendsto_log_det_semPosteriorSigmaBlock_add_ae hA_star hσ hσw hind hX D_star)] with ω hωD hωDs
  refine ((Metric.tendsto_nhds.mp
    (tendsto_finset_sum Finset.univ fun j _ ↦ (hωD j).sub (hωDs j))) 1 zero_lt_one).mono
    fun n hn ↦ ?_
  have hrew : ∑ j : Fin d,
      ((Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det +
          (D.parentCount j : ℝ) * Real.log (n : ℝ)) -
        (Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det +
          (D_star.parentCount j : ℝ) * Real.log (n : ℝ))) =
      ∑ j : Fin d, (Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det -
        Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det) +
      ((D.edgeCount : ℝ) - (D_star.edgeCount : ℝ)) * Real.log (n : ℝ) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, D.sum_parentCount_eq_edgeCount, D_star.sum_parentCount_eq_edgeCount]; ring
  rw [Real.dist_eq, hrew] at hn; linarith [abs_sub_abs_le_abs_sub
    (∑ j : Fin d, (Real.log (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).det -
        Real.log (semPosteriorSigmaBlock D_star σ σw (fun i : Fin n ↦ X i ω) j).det) +
      ((D.edgeCount : ℝ) - (D_star.edgeCount : ℝ)) * Real.log (n : ℝ)) L_lim]

private lemma sum_parentIdx_extend {D₁ D₂ : CausalDAG d} [DecidableRel D₁.1.Adj] (hle : D₁ ≤ D₂)
    (j : Fin d) (g : D₁.ParentIdx j → ℝ) :
    (∑ q : D₂.ParentIdx j, if h : D₁.1.Adj q.1 j then g ⟨q.1, h⟩ else 0) =
      ∑ p : D₁.ParentIdx j, g p := by
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun q : D₂.ParentIdx j ↦ D₁.1.Adj q.1 j))]
  · refine Finset.sum_bij (fun q hq ↦ (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : D₁.ParentIdx j))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : D₁.ParentIdx j → Fin d) h))
      (fun p _ ↦ ⟨⟨p.1, hle p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      fun _ hq ↦ dite_eq_left (Finset.mem_filter.mp hq).2
  · intro q _ hq; rw [Finset.mem_filter, not_and] at hq
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (hq (Finset.mem_univ q))

private lemma inv_one_add_ge_one_sub {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ (1 + x)⁻¹ := by
  by_cases hx1 : 1 ≤ x
  · linarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 + x)]
  · rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg x]

private lemma inv_one_add_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg x]

private lemma tendsto_lilScale : Tendsto lilScale atTop atTop := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp
    (hn.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)))

/-- **Theorem 2, posterior concentration for maximal models**: when `2 ≤ d`
and the true causal DAG `D_star` is maximal, `D_min := min_{D ≠ D_star} D(P_{A^*} ‖ P_{A(D)}) > 0`
and almost surely eventually
`1 - exp(-n D_min + C √(n log log n)) ≤ π(D_star | X^n) ≤ 1 - exp(-n D_min - C √(n log log n))`.
-/
theorem maximal_posterior_concentrates_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ d) {D_star : CausalDAG d} (hmax : D_star.IsMaximal)
    {w_star : ∀ j, D_star.ParentIdx j → ℝ} {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (hmin : IsCausallyMinimal D_star w_star σ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) :
    let D_min : ℝ := sInf ((fun D : CausalDAG d ↦
      (InformationTheory.klDiv (semLaw (D_star.semMatrix w_star) σ)
        (semLaw (limitSemMatrix D (D_star.semMatrix w_star) σ) σ)).toReal) ''
      {D | D ≠ D_star})
    0 < D_min ∧ ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in atTop, 1 - Real.exp (-(n : ℝ) * D_min +
            C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
          semPosterior D_star σ σw (fun i : Fin n ↦ X i ω) ∧
        semPosterior D_star σ σw (fun i : Fin n ↦ X i ω) ≤ 1 - Real.exp (-(n : ℝ) * D_min -
            C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  intro D_min; have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let _ : Nontrivial (CausalDAG d) :=
    Fintype.one_lt_card_iff_nontrivial.mp (CausalDAG.two_le_card_of_two_le hd)
  let A_star := D_star.semMatrix w_star; let E := Finset.univ.erase D_star
  let kl (D : CausalDAG d) : ℝ := semKL D A_star σ
  have hnot_le : ∀ D : CausalDAG d, D ≠ D_star → ¬ (D_star ≤ D) := fun D hne hle ↦
    hne (hmax D hle).symm
  have herase_ne : E.Nonempty := by
    obtain ⟨D₁, hne⟩ := exists_ne D_star; exact ⟨D₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
  obtain ⟨D_att, hD_att_mem, hD_att_min⟩ := Finset.exists_min_image _ kl herase_ne
  have hD_att_ne : D_att ≠ D_star := (Finset.mem_erase.mp hD_att_mem).1
  have hD_min_eq : D_min = kl D_att := by
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨D, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨D_att, hD_att_ne, rfl⟩)
      (le_csInf ⟨kl D_att, ⟨D_att, hD_att_ne, rfl⟩⟩ ?_)
    rintro _ ⟨D, hne, rfl⟩; exact hD_att_min D (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  have hD_min_pos : 0 < D_min :=
    hD_min_eq ▸ klDiv_limitSemMatrix_pos_of_not_le hσ hmin (hnot_le D_att hD_att_ne)
  refine ⟨hD_min_pos, ?_⟩
  have hlil_each : ∀ D : CausalDAG d, ∃ C_D > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, D ∈ E →
      |semLogOdds D D_star σ σw (fun i : Fin n ↦ X i ω) + (n : ℝ) * kl D| ≤
        C_D * lilScale n := by
    intro D; by_cases hD : D ∈ E
    · obtain ⟨_, C_D, hC_D, hae_D⟩ :=
        log_posterior_ratio_not_le_ae hσ hσw hmin hind hX (hnot_le D (Finset.mem_erase.mp hD).1)
      exact ⟨C_D, hC_D, hae_D.mono fun _ hω ↦ hω.mono fun _ hn _ ↦ hn⟩
    · exact ⟨1, zero_lt_one,
        Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ h ↦ (hD h).elim⟩
  choose C_D hC_D_pos hC_D_ae using hlil_each
  let C₀ : ℝ := 1 + ∑ D ∈ E, C_D D; have hC₀_pos : 0 < C₀ := by
    linarith [Finset.sum_nonneg (s := E) fun D _ ↦ (hC_D_pos D).le]
  let M : ℝ := (Fintype.card (CausalDAG d) : ℝ); have hM_ge : 2 ≤ M := by
    simpa [M] using (Nat.cast_le (α := ℝ)).mpr (CausalDAG.two_le_card_of_two_le hd)
  let C : ℝ := C₀ + Real.log M + Real.log 2 + 1
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); refine ⟨C, by linarith, ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ D ∈ E, ∀ᶠ n in atTop,
      |semLogOdds D D_star σ σw (fun i : Fin n ↦ X i ω) + (n : ℝ) * kl D| ≤ C₀ * lilScale n := by
    rw [eventually_all_finset]; intro D hD; filter_upwards [hC_D_ae D] with ω hω
    exact hω.mono fun n hn ↦ (hn hD).trans (mul_le_mul_of_nonneg_right
      (by linarith [Finset.single_le_sum (fun D' _ ↦ (hC_D_pos D').le) hD]) (Real.sqrt_nonneg _))
  have hexp_le_half : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * D_min) ≤ 1 / 2 :=
    (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      tendsto_natCast_atTop_atTop).atBot_mul_const hD_min_pos)).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hae_all] with ω hω; rw [← eventually_all_finset] at hω
  filter_upwards [hω, tendsto_lilScale.eventually (eventually_ge_atTop 1), hexp_le_half] with
    n hn hL1 hexp_half
  let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω
  let S_sum : ℝ := ∑ D ∈ E, Real.exp (semLogOdds D D_star σ σw xs)
  rw [semPosterior_eq_inv_one_add_sum D_star hσ hσw xs]
  change 1 - Real.exp (-(n : ℝ) * D_min + C * lilScale n) ≤ (1 + S_sum)⁻¹ ∧
    (1 + S_sum)⁻¹ ≤ 1 - Real.exp (-(n : ℝ) * D_min - C * lilScale n)
  constructor
  · have hS_le : S_sum ≤ Real.exp (-(n : ℝ) * D_min + C * lilScale n) := by
      have hM_exp : M ≤ Real.exp ((C - C₀) * lilScale n) := by
        rw [← Real.exp_log (x := M) (by linarith)]; apply Real.exp_le_exp.mpr
        dsimp only [C]; nlinarith
      calc S_sum ≤ ∑ _D ∈ E, Real.exp (-(n : ℝ) * D_min + C₀ * lilScale n) :=
            Finset.sum_le_sum fun D hD ↦ Real.exp_le_exp.mpr (by
              have := hD_min_eq ▸ hD_att_min D hD; have := (le_abs_self _).trans (hn D hD)
              nlinarith [Nat.cast_nonneg (α := ℝ) n])
        _ ≤ M * Real.exp (-(n : ℝ) * D_min + C₀ * lilScale n) := by
            rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
              ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ _)) (Real.exp_nonneg _)
        _ ≤ Real.exp ((C - C₀) * lilScale n) * Real.exp (-(n : ℝ) * D_min + C₀ * lilScale n) :=
            mul_le_mul_of_nonneg_right hM_exp (Real.exp_nonneg _)
        _ = Real.exp (-(n : ℝ) * D_min + C * lilScale n) := by rw [← Real.exp_add]; congr 1; ring
    linarith [inv_one_add_ge_one_sub (x := S_sum) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)]
  · let a : ℝ := Real.exp (-(n : ℝ) * D_min - C₀ * lilScale n)
    have ha_pos : 0 < a := Real.exp_pos _; have ha_le_S : a ≤ S_sum := by
      have hsingle := Finset.single_le_sum (f := fun D : CausalDAG d ↦
        Real.exp (semLogOdds D D_star σ σw xs)) (fun _ _ ↦ Real.exp_nonneg _) hD_att_mem
      have := (neg_le_abs _).trans (hn D_att hD_att_mem)
      exact (Real.exp_le_exp.mpr (by rw [hD_min_eq]; linarith)).trans hsingle
    have hinv_le : (1 + S_sum)⁻¹ ≤ (1 + a)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    have ha_le_half : a ≤ 1 / 2 := (Real.exp_le_exp.mpr
      (by nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (Real.log (n : ℝ)))])).trans hexp_half
    have hquad_ge : Real.exp (-(n : ℝ) * D_min - C * lilScale n) ≤ a - a ^ 2 := by
      have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      have hexp : Real.exp (-(n : ℝ) * D_min - C * lilScale n) ≤ a * (1 / 2) := by
        rw [h12]; dsimp only [a]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        dsimp only [C]; nlinarith
      nlinarith
    linarith [inv_one_add_le_one_sub_add_sq ha_pos.le]

private lemma edgeCount_lt_of_lt {D₁ D₂ : CausalDAG d} (hlt : D₁ < D₂) :
    D₁.edgeCount < D₂.edgeCount := by
  classical
  obtain ⟨hle, u, v, hnot, huv⟩ := CausalDAG.lt_iff.mp hlt
  rw [CausalDAG.edgeCount_def, CausalDAG.edgeCount_def, D₁.1.arcCount_eq_card_filter,
    D₂.1.arcCount_eq_card_filter]
  refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hle hp
  · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem; exact hnot hmem

private lemma semPosteriorTBlock_eq_residual_quad {D_star D : CausalDAG d}
    (w_star : ∀ j, D_star.ParentIdx j → ℝ) (w_D : ∀ j, D.ParentIdx j → ℝ)
    (hw_eq : D.semMatrix w_D = D_star.semMatrix w_star) (σ : ℝ) {σw : ℝ} (hσw : 0 < σw)
    {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    let u_j : EuclideanSpace ℝ (D.ParentIdx j) := WithLp.toLp 2 (w_D j)
    let eps : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
      xs i - (D_star.semMatrix w_star).toEuclideanLin (xs i)
    let r_n : EuclideanSpace ℝ (D.ParentIdx j) :=
      (σ ^ 2)⁻¹ • (∑ i : Fin n, eps i j • D.parentVec j (xs i)) - (σw ^ 2)⁻¹ • u_j
    semPosteriorTBlock D σ σw xs j =
      -(σw ^ 2)⁻¹ * ‖u_j‖ ^ 2 + (σ ^ 2)⁻¹ * ∑ i : Fin n, (xs i j ^ 2 - eps i j ^ 2) +
        ⟪r_n, (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin r_n⟫ := by
  intro u_j eps r_n; let P_j := semPosteriorPrecisionBlock D σ σw xs j
  let S_j := semPosteriorSigmaBlock D σ σw xs j
  have hP_pos := posDef_semPosteriorPrecisionBlock D σ hσw xs j
  have hS_symm : ∀ a b : EuclideanSpace ℝ (D.ParentIdx j),
      ⟪a, S_j.toEuclideanLin b⟫ = ⟪b, S_j.toEuclideanLin a⟫ :=
    toEuclideanLin_symm_inner (ι := D.ParentIdx j) hP_pos.inv.isHermitian
  have hxs_j : ∀ i : Fin n, xs i j = ⟪u_j, D.parentVec j (xs i)⟫ + eps i j := fun i ↦ by
    have hlin := CausalDAG.semMatrix_toEuclideanLin_apply D w_D (xs i) j
    dsimp only [eps]; rw [← hw_eq]
    change xs i j = _ + (xs i j - ((D.semMatrix w_D).toEuclideanLin (xs i)) j); rw [hlin]; ring
  have hPu_eq : P_j.toEuclideanLin u_j = (σw ^ 2)⁻¹ • u_j +
      (σ ^ 2)⁻¹ • ∑ i : Fin n, ⟪u_j, D.parentVec j (xs i)⟫ • D.parentVec j (xs i) := by
    ext p; have hsum_ofLp : ∀ s : Finset (Fin n),
        (∑ i ∈ s, ⟪u_j, D.parentVec j (xs i)⟫ • D.parentVec j (xs i)).ofLp p =
        ∑ i ∈ s, (⟪u_j, D.parentVec j (xs i)⟫ • D.parentVec j (xs i)).ofLp p := fun s ↦ by
      classical induction s using Finset.induction_on <;> simp [*]
    change (P_j.toEuclideanLin u_j).ofLp p = (σw ^ 2)⁻¹ * u_j.ofLp p + (σ ^ 2)⁻¹ *
      (∑ i : Fin n, ⟪u_j, D.parentVec j (xs i)⟫ • D.parentVec j (xs i)).ofLp p
    rw [toEuclideanLin_apply P_j u_j p, hsum_ofLp]
    simp only [P_j, semPosteriorPrecisionBlock_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, CausalDAG.parentVec_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, PiLp.smul_apply]
    congr 1; · simp [mul_ite]
    · rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hb_split : semPosteriorBBlock D σ xs j = P_j.toEuclideanLin u_j + r_n := by
    rw [semPosteriorBBlock_def, hPu_eq]; dsimp only [r_n]
    rw [show ∑ i : Fin n, xs i j • D.parentVec j (xs i) =
      ∑ i : Fin n, ⟪u_j, D.parentVec j (xs i)⟫ • D.parentVec j (xs i) +
      ∑ i : Fin n, eps i j • D.parentVec j (xs i) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hxs_j i, add_smul], smul_add]
    abel
  have hSPu : S_j.toEuclideanLin (P_j.toEuclideanLin u_j) = u_j :=
    inv_toEuclideanLin_mul (isUnit_iff_ne_zero.mpr hP_pos.det_pos.ne') u_j
  have hPSr : ⟪P_j.toEuclideanLin u_j, S_j.toEuclideanLin r_n⟫ = ⟪u_j, r_n⟫ := by
    rw [hS_symm (P_j.toEuclideanLin u_j) r_n, real_inner_comm, hSPu]
  rw [semPosteriorTBlock_def]
  change ⟪semPosteriorBBlock D σ xs j, S_j.toEuclideanLin (semPosteriorBBlock D σ xs j)⟫ = _
  rw [hb_split, map_add, hSPu, inner_add_left, inner_add_right, inner_add_right, hPSr]
  have hPu_self : ⟪P_j.toEuclideanLin u_j, u_j⟫ =
      (σw ^ 2)⁻¹ * ‖u_j‖ ^ 2 + (σ ^ 2)⁻¹ * ∑ i : Fin n, ⟪u_j, D.parentVec j (xs i)⟫ ^ 2 := by
    rw [hPu_eq, inner_add_left, inner_smul_left, inner_smul_left, sum_inner,
      real_inner_self_eq_norm_sq, conj_trivial]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial, real_inner_comm, sq]
  have hu_rn : ⟪u_j, r_n⟫ =
      (σ ^ 2)⁻¹ * ∑ i : Fin n, ⟪u_j, D.parentVec j (xs i)⟫ * eps i j - (σw ^ 2)⁻¹ * ‖u_j‖ ^ 2 := by
    dsimp only [r_n]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sum, real_inner_self_eq_norm_sq]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_smul_right]; ring
  rw [hPu_self, real_inner_comm u_j r_n, hu_rn,
    Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ show xs i j ^ 2 - eps i j ^ 2 =
      ⟪u_j, D.parentVec j (xs i)⟫ ^ 2 + 2 * ⟪u_j, D.parentVec j (xs i)⟫ * eps i j by
        rw [hxs_j i]; ring,
    Finset.sum_add_distrib, mul_add]
  change _ = _ + ⟪r_n, S_j.toEuclideanLin r_n⟫; simp_rw [mul_assoc]; rw [← Finset.mul_sum]; ring

private lemma pow_semMatrix_ne_zero_imp_reflTransGen' (D : CausalDAG d)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    ∀ (k : ℕ) (a b : Fin d), ((D.semMatrix w ^ k) a b ≠ 0) →
      Relation.ReflTransGen D.1.Adj b a := by
  intro k; induction k with
  | zero =>
    intro a b hne
    by_cases hab : a = b
    · subst hab; exact .refl
    · exact False.elim (hne (Matrix.one_apply_ne hab))
  | succ k ih =>
    intro a b hne; rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact .head (D.semMatrix_supported w (right_ne_zero_of_mul hc))
      (ih a c (left_ne_zero_of_mul hc))

private lemma semCov_parent_eq_sum_semMatrix_mul_semCov {D_star D : CausalDAG d} (hle : D_star ≤ D)
    (w_star : ∀ j, D_star.ParentIdx j → ℝ) (σ : ℝ) (j : Fin d) (q : D.ParentIdx j) :
    semCov (D_star.semMatrix w_star) σ j q.1 =
      ∑ m : Fin d, (D_star.semMatrix w_star) j m * semCov (D_star.semMatrix w_star) σ m q.1 := by
  let A_star := D_star.semMatrix w_star
  have hno_reach : ¬ Relation.ReflTransGen D_star.1.Adj j q.1 := fun hr ↦ by
    have heq : q.1 = j := D.2.eq_of_reflTransGen (.single q.2)
      (Relation.ReflTransGen.mono (fun _ _ h ↦ hle h) _ _ hr)
    have hq2 : D.1.Adj q.1 j := q.2; rw [heq] at hq2; exact D.2.isLoopless.not_adj_self j hq2
  have hinv_zero : ((1 - A_star)⁻¹) q.1 j = 0 := by
    dsimp only [A_star]; rw [D_star.inv_one_sub_semMatrix w_star, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; by_contra hne
    exact hno_reach (pow_semMatrix_ne_zero_imp_reflTransGen' D_star w_star k q.1 j hne)
  have hprod_zero : ((1 - A_star) * semCov A_star σ) j q.1 = 0 := by
    rw [semCov_def, mul_smul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        (by dsimp only [A_star]; rw [D_star.det_one_sub_semMatrix w_star]; exact isUnit_one),
      Matrix.one_mul, Matrix.smul_apply, Matrix.transpose_apply, hinv_zero, smul_zero]
  rw [Matrix.mul_apply] at hprod_zero
  have hsplit : ∑ m : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) - A_star) j m * semCov A_star σ m q.1 =
      semCov A_star σ j q.1 - ∑ m : Fin d, A_star j m * semCov A_star σ m q.1 := by
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  dsimp only [A_star] at hprod_zero hsplit; linarith

private lemma exists_abs_residual_quad_le_log_log_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D_star D : CausalDAG d} (hle : D_star ≤ D)
    {w_star : ∀ j, D_star.ParentIdx j → ℝ} {w_D : ∀ j, D.ParentIdx j → ℝ}
    {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) (j : Fin d) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      let u_j : EuclideanSpace ℝ (D.ParentIdx j) := WithLp.toLp 2 (w_D j)
      let eps : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
        X i ω - (D_star.semMatrix w_star).toEuclideanLin (X i ω)
      let r_n : EuclideanSpace ℝ (D.ParentIdx j) :=
        (σ ^ 2)⁻¹ • (∑ i : Fin n, eps i j • D.parentVec j (X i ω)) - (σw ^ 2)⁻¹ • u_j
      |⟪r_n, (semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j).toEuclideanLin r_n⟫| ≤
        C * Real.log (Real.log (n : ℝ)) := by
  let A_star := D_star.semMatrix w_star
  have hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  have hS_psd := (posDef_semCov hA_star hσ).posSemidef
  choose C_cov hC_cov_pos hae_cov using fun p : Fin d × Fin d ↦
    hind.exists_ae_eventually_abs_sum_mul_sub_cov_le_multivariateGaussian hX hS_psd p.1 p.2
  let C₀ : ℝ := 1 + ∑ p : Fin d × Fin d, C_cov p; have hC₀_pos : 0 < C₀ := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d × Fin d)))
      fun p _ ↦ (hC_cov_pos p).le]
  let u_j : EuclideanSpace ℝ (D.ParentIdx j) := WithLp.toLp 2 (w_D j)
  let K_eps : ℝ := C₀ * (1 + ∑ m : Fin d, |A_star j m|)
  let C_r : ℝ := (σ ^ 2)⁻¹ * ((Fintype.card (D.ParentIdx j) : ℝ) * K_eps) + (σw ^ 2)⁻¹ * ‖u_j‖ + 1
  let C_S : ℝ := ‖limitSigmaBlock D A_star σ j‖ + 1; refine ⟨C_r ^ 2 * C_S, by positivity, ?_⟩
  have hae_lil : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ a b : Fin d,
      |∑ i ∈ Finset.range n, (X i ω a * X i ω b - semCov A_star σ a b)| ≤ C₀ * lilScale n := by
    rw [← eventually_all] at hae_cov; filter_upwards [hae_cov] with ω hω
    rw [← eventually_all] at hω; filter_upwards [hω] with n hn a b
    exact (hn (a, b)).trans (mul_le_mul_of_nonneg_right
      (by linarith [Finset.single_le_sum (fun p _ ↦ (hC_cov_pos p).le) (Finset.mem_univ (a, b))])
      (Real.sqrt_nonneg _))
  filter_upwards [hae_lil,
    tendsto_nsmul_semPosteriorSigmaBlock_ae hA_star hσ hσw hind hX D j] with ω hω_lil hω_sig
  let S_j (n : ℕ) := semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j
  have hsig_close : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ) • S_j n‖ ≤ C_S := by
    refine ((Metric.tendsto_nhds.mp hω_sig) 1 zero_lt_one).mono fun n hn ↦ ?_
    have := norm_sub_norm_le ((n : ℝ) • S_j n) (limitSigmaBlock D A_star σ j)
    rw [dist_eq_norm] at hn; dsimp only [C_S]; linarith
  filter_upwards [hω_lil, hsig_close, eventually_ge_atTop 16] with n hn_lil hsig_le hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLn1 := lilScale_ge_one hn16
  let eps : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω - A_star.toEuclideanLin (X i ω)
  let pVec : EuclideanSpace ℝ (D.ParentIdx j) := ∑ i : Fin n, eps i j • D.parentVec j (X i ω)
  let r_n : EuclideanSpace ℝ (D.ParentIdx j) := (σ ^ 2)⁻¹ • pVec - (σw ^ 2)⁻¹ • u_j
  have hcoord_bound : ∀ q : D.ParentIdx j,
      |∑ i : Fin n, eps i j * X i ω q.1| ≤ K_eps * lilScale n :=
    fun q ↦ by
      have hdecomp : ∑ i : Fin n, eps i j * X i ω q.1 =
          (∑ i ∈ Finset.range n, (X i ω j * X i ω q.1 - semCov A_star σ j q.1)) -
          ∑ m : Fin d, A_star j m *
            (∑ i ∈ Finset.range n, (X i ω m * X i ω q.1 - semCov A_star σ m q.1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ eps i j * X i ω q.1) n]
        simp_rw [show ∀ i : ℕ, eps i j * X i ω q.1 =
            (X i ω j * X i ω q.1 - semCov A_star σ j q.1) -
            ∑ m : Fin d, A_star j m * (X i ω m * X i ω q.1 - semCov A_star σ m q.1) from
          fun i ↦ by
            have hcov_eq := semCov_parent_eq_sum_semMatrix_mul_semCov hle w_star σ j q
            change (X i ω j - (A_star.toEuclideanLin (X i ω)).ofLp j) * X i ω q.1 = _
            rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
              sub_mul, Finset.sum_mul]
            simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]; linarith,
          Finset.sum_sub_distrib]
        congr 1; rw [Finset.sum_comm]; simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum (Finset.range n) _ _).symm
      rw [hdecomp]
      have htri := abs_sub_le (∑ i ∈ Finset.range n, (X i ω j * X i ω q.1 - semCov A_star σ j q.1))
        0 (∑ m : Fin d, A_star j m *
          (∑ i ∈ Finset.range n, (X i ω m * X i ω q.1 - semCov A_star σ m q.1)))
      rw [sub_zero, zero_sub, abs_neg] at htri; have hsum_le : |∑ m : Fin d, A_star j m *
          (∑ i ∈ Finset.range n, (X i ω m * X i ω q.1 - semCov A_star σ m q.1))| ≤
          (∑ m : Fin d, |A_star j m|) * (C₀ * lilScale n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun m _ ↦ ?_).trans (Finset.sum_mul _ _ _).symm.le)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hn_lil m q.1) (abs_nonneg _)
      have hjq := hn_lil j q.1; dsimp only [K_eps]; linarith
  have hsum_norm : ‖pVec‖ ≤ (Fintype.card (D.ParentIdx j) : ℝ) * (K_eps * lilScale n) := by
    have hcard : (Fintype.card (D.ParentIdx j) : ℝ) ≤ (Fintype.card (D.ParentIdx j) : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card (D.ParentIdx j))
    have hsq : ‖pVec‖ ^ 2 ≤ ((Fintype.card (D.ParentIdx j) : ℝ) * (K_eps * lilScale n)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcomp : ∀ q : D.ParentIdx j, ‖pVec q‖ ^ 2 ≤ (K_eps * lilScale n) ^ 2 := fun q ↦ by
        have hproj : pVec q = ∑ i : Fin n, eps i j * X i ω q.1 := by
          change EuclideanSpace.proj (𝕜 := ℝ) q (∑ i : Fin n, eps i j • D.parentVec j (X i ω)) = _
          rw [map_sum]
          simp only [map_smul, EuclideanSpace.coe_proj, CausalDAG.parentVec_apply, smul_eq_mul]
        rw [Real.norm_eq_abs, sq_abs, hproj]; exact sq_le_sq'
          (by linarith [neg_abs_le (∑ i : Fin n, eps i j * X i ω q.1), hcoord_bound q])
          ((le_abs_self _).trans (hcoord_bound q))
      calc ∑ q : D.ParentIdx j, ‖pVec q‖ ^ 2
          ≤ ∑ _q : D.ParentIdx j, (K_eps * lilScale n) ^ 2 := Finset.sum_le_sum fun q _ ↦ hcomp q
        _ ≤ (Fintype.card (D.ParentIdx j) : ℝ) ^ 2 * (K_eps * lilScale n) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ = ((Fintype.card (D.ParentIdx j) : ℝ) * (K_eps * lilScale n)) ^ 2 := by ring
    nlinarith [norm_nonneg pVec,
      show 0 ≤ (Fintype.card (D.ParentIdx j) : ℝ) * (K_eps * lilScale n) by positivity]
  have hr_norm : ‖r_n‖ ≤ C_r * lilScale n := by
    have htri := norm_sub_le ((σ ^ 2)⁻¹ • pVec) ((σw ^ 2)⁻¹ • u_j)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ)),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσw))] at htri
    have h1 := mul_le_mul_of_nonneg_left hsum_norm (by positivity : 0 ≤ (σ ^ 2)⁻¹)
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (σw ^ 2)⁻¹ * ‖u_j‖) hLn1
    dsimp only [r_n, C_r]; nlinarith
  have hS_op : ‖S_j n‖ ≤ C_S / (n : ℝ) := by
    rw [show S_j n = (n : ℝ)⁻¹ • ((n : ℝ) • S_j n) by
        rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsig_le hn_pos.le
  have hlin_bound : ‖(S_j n).toEuclideanLin r_n‖ ≤ ‖S_j n‖ * ‖r_n‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (S_j n)).le_opNorm r_n
  have hLn_sq : lilScale n ^ 2 = (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    dsimp only [lilScale]
    exact Real.sq_sqrt (mul_nonneg hn_pos.le (by linarith [(one_lt_log_log_of_sixteen_le hn16).le]))
  calc |⟪r_n, (S_j n).toEuclideanLin r_n⟫|
      ≤ ‖r_n‖ * ‖(S_j n).toEuclideanLin r_n‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖r_n‖ * (‖S_j n‖ * ‖r_n‖) := mul_le_mul_of_nonneg_left hlin_bound (norm_nonneg _)
    _ ≤ (C_r * lilScale n) * ((C_S / (n : ℝ)) * (C_r * lilScale n)) := by gcongr
    _ = (C_r ^ 2 * C_S) * (lilScale n ^ 2 / (n : ℝ)) := by ring
    _ = (C_r ^ 2 * C_S) * Real.log (Real.log (n : ℝ)) := by
        rw [hLn_sq, mul_div_cancel_left₀ _ hn_pos.ne']

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp hlog))
  · filter_upwards [eventually_ge_atTop 16] with n hn16
    exact div_nonneg (by linarith [(one_lt_log_log_of_sixteen_le hn16).le])
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  · filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
    let u : ℝ := Real.log (n : ℝ); let y : ℝ := Real.sqrt u
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
    have hu_eq : u = y ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hlog_le : Real.log u ≤ 2 * y := by
      rw [hu_eq, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hy_pos]
    change Real.log u / u ≤ 2 / y; rw [div_le_div_iff₀ (by linarith) hy_pos]
    calc Real.log u * y ≤ (2 * y) * y := mul_le_mul_of_nonneg_right hlog_le hy_pos.le
      _ = 2 * u := by rw [hu_eq]; ring

/-- **Theorem 3, part 1 (posterior consistency)**: for any causally minimal
true DAG `D_star`, `π(D_star | X^n) → 1` almost surely as `n → ∞`. -/
theorem semPosterior_tendsto_one_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d}
    {w_star : ∀ j, D_star.ParentIdx j → ℝ} {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (hmin : IsCausallyMinimal D_star w_star σ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) atTop (𝓝 1) := by
  let A_star := D_star.semMatrix w_star
  have hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  have hratio_zero : ∀ D ∈ Finset.univ.erase D_star, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ Real.exp (semLogOdds D D_star σ σw (fun i : Fin n ↦ X i ω)))
        atTop (𝓝 0) := by
    intro D hD; have hne : D ≠ D_star := (Finset.mem_erase.mp hD).1; by_cases hle : D_star ≤ D
    · classical
      have hed_ge : (1 : ℝ) ≤ (D.edgeCount : ℝ) - (D_star.edgeCount : ℝ) := by
        have := edgeCount_lt_of_lt (lt_of_le_of_ne hle hne.symm); rw [← Nat.cast_sub (by omega)]
        exact_mod_cast (by omega : 1 ≤ D.edgeCount - D_star.edgeCount)
      let w_D : ∀ j, D.ParentIdx j → ℝ := fun j q ↦
        if h : D_star.1.Adj q.1 j then w_star j ⟨q.1, h⟩ else 0
      have hw_eq : D.semMatrix w_D = A_star := by
        ext j i; by_cases hDij : D.1.Adj i j
        · rw [CausalDAG.semMatrix_apply_of_adj w_D hDij]; dsimp only [w_D, A_star]
          split_ifs with hDs
          · exact (CausalDAG.semMatrix_apply_of_adj w_star hDs).symm
          · exact (CausalDAG.semMatrix_apply_of_not_adj w_star hDs).symm
        · rw [CausalDAG.semMatrix_apply_of_not_adj w_D hDij]
          exact (CausalDAG.semMatrix_apply_of_not_adj w_star fun hDs ↦ hDij (hle hDs)).symm
      choose CD hCD_pos hae_TD using fun j : Fin d ↦
        exists_abs_residual_quad_le_log_log_ae hle (w_D := w_D) hσ hσw hind hX j
      choose CDs hCDs_pos hae_TDs using fun j : Fin d ↦
        exists_abs_residual_quad_le_log_log_ae (le_refl D_star) (w_D := w_star) hσ hσw hind hX j
      obtain ⟨C_det, hC_det_pos, hae_det⟩ :=
        eventually_abs_log_det_diff_le_ae hA_star hσ hσw hind hX D
      let C_T : ℝ := (1 / 2 : ℝ) * ∑ j : Fin d, (CD j + CDs j)
      let C_const : ℝ := (1 / 2 : ℝ) * C_det +
        |(D_star.edgeCount : ℝ) - (D.edgeCount : ℝ)| * |Real.log σw| + 1
      rw [← eventually_all] at hae_TD hae_TDs
      filter_upwards [hae_TD, hae_TDs, hae_det] with ω hωD hωDs hωdet
      rw [← eventually_all] at hωD hωDs; dsimp only [semLogOdds]
      refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono'
        (f₁ := fun n : ℕ ↦ Real.log (n : ℝ) *
          (-(1 / 2 : ℝ) + C_T * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
            C_const / Real.log (n : ℝ))) atTop ?_ ?_)
      · filter_upwards [hωD, hωDs, hωdet, eventually_ge_atTop 16] with n hnD hnDs hndet hn16
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω; have hT_diff : ∀ j : Fin d,
            |semPosteriorTBlock D σ σw xs j - semPosteriorTBlock D_star σ σw xs j| ≤
              (CD j + CDs j) * Real.log (Real.log (n : ℝ)) := fun j ↦ by
          have h1 := semPosteriorTBlock_eq_residual_quad w_star w_D hw_eq σ hσw xs j
          have h2 := semPosteriorTBlock_eq_residual_quad w_star w_star rfl σ hσw xs j
          have hu_norm : ‖WithLp.toLp 2 (w_D j)‖ ^ 2 = ‖WithLp.toLp 2 (w_star j)‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            simp only [Real.norm_eq_abs, sq_abs]; dsimp only [w_D]
            simp_rw [show ∀ q : D.ParentIdx j,
              (if h : D_star.1.Adj q.1 j then w_star j ⟨q.1, h⟩ else 0) ^ 2 =
              if h : D_star.1.Adj q.1 j then w_star j ⟨q.1, h⟩ ^ 2 else 0 from fun q ↦ by
                split_ifs <;> norm_num]
            exact sum_parentIdx_extend hle j (fun p ↦ w_star j p ^ 2)
          set rD := (σ ^ 2)⁻¹ •
            (∑ i : Fin n, (xs i - A_star.toEuclideanLin (xs i)) j • D.parentVec j (xs i)) -
            (σw ^ 2)⁻¹ • WithLp.toLp 2 (w_D j)
          set rDs := (σ ^ 2)⁻¹ •
            (∑ i : Fin n, (xs i - A_star.toEuclideanLin (xs i)) j • D_star.parentVec j (xs i)) -
            (σw ^ 2)⁻¹ • WithLp.toLp 2 (w_star j)
          rw [show semPosteriorTBlock D σ σw xs j - semPosteriorTBlock D_star σ σw xs j =
            ⟪rD, (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin rD⟫ -
            ⟪rDs, (semPosteriorSigmaBlock D_star σ σw xs j).toEuclideanLin rDs⟫ by
              rw [h1, h2, hu_norm]; ring]
          have htri := abs_sub_le ⟪rD, (semPosteriorSigmaBlock D σ σw xs j).toEuclideanLin rD⟫ 0
            ⟪rDs, (semPosteriorSigmaBlock D_star σ σw xs j).toEuclideanLin rDs⟫
          rw [sub_zero, zero_sub, abs_neg] at htri; linarith [hnD j, hnDs j]
        rw [log_semPosterior_div_eq D D_star hσ hσw xs, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        have hs : ∑ j : Fin d,
            (semPosteriorTBlock D σ σw xs j - semPosteriorTBlock D_star σ σw xs j) ≤
            (∑ j : Fin d, (CD j + CDs j)) * Real.log (Real.log (n : ℝ)) :=
          (Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hT_diff j)).trans
            (Finset.sum_mul _ _ _).symm.le
        have h1_le : (1 / 2 : ℝ) * ∑ j : Fin d,
            (semPosteriorTBlock D σ σw xs j - semPosteriorTBlock D_star σ σw xs j) ≤
            C_T * Real.log (Real.log (n : ℝ)) := by dsimp only [C_T]; linarith
        have h2_le : (1 / 2 : ℝ) * ∑ j : Fin d,
            (Real.log (semPosteriorSigmaBlock D σ σw xs j).det -
              Real.log (semPosteriorSigmaBlock D_star σ σw xs j).det) ≤
            -(1 / 2 : ℝ) * Real.log (n : ℝ) + (1 / 2 : ℝ) * C_det := by
          have := (le_abs_self _).trans hndet; nlinarith
        have h3_le : ((D_star.edgeCount : ℝ) - (D.edgeCount : ℝ)) * Real.log σw ≤
            |(D_star.edgeCount : ℝ) - (D.edgeCount : ℝ)| * |Real.log σw| := by
          rw [← abs_mul]; exact le_abs_self _
        rw [show Real.log (n : ℝ) *
            (-(1 / 2 : ℝ) + C_T * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
              C_const / Real.log (n : ℝ)) =
            -(1 / 2 : ℝ) * Real.log (n : ℝ) + C_T * Real.log (Real.log (n : ℝ)) + C_const by
          field_simp [hlog_pos.ne']]
        dsimp only [C_const]; linarith
      · have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        refine Tendsto.atTop_mul_neg (by norm_num : -(1 / 2 : ℝ) < 0) hlog_top ?_
        simpa using ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).add
          (tendsto_log_log_div_log_atTop.const_mul C_T)).add
          ((tendsto_const_nhds (x := C_const)).div_atTop hlog_top)
    · let kl := semKL D A_star σ
      obtain ⟨hkl_pos, C, _, hae⟩ := log_posterior_ratio_not_le_ae hσ hσw hmin hind hX hle
      filter_upwards [hae] with ω hω; dsimp only [semLogOdds]
      refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono'
        (f₁ := fun n : ℕ ↦ (n : ℝ) * (-kl + C * (lilScale n / (n : ℝ)))) atTop ?_ ?_)
      · filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1; have := (le_abs_self _).trans hn
        rw [show (n : ℝ) * (-kl + C * (lilScale n / (n : ℝ))) =
            -(n : ℝ) * kl + C * lilScale n by field_simp [hn_pos.ne']]
        dsimp only [kl, semKL, A_star, lilScale]; linarith
      · refine Tendsto.atTop_mul_neg (neg_lt_zero.mpr hkl_pos)
          tendsto_natCast_atTop_atTop ?_
        simpa only [kl, semKL, lilScale, Real.sqrt_mul (Nat.cast_nonneg _), mul_zero,
          add_zero] using
          (tendsto_const_nhds (x := -kl)).add
            (Tendsto.const_mul C tendsto_sqrt_mul_log_log_div_atTop)
  rw [← eventually_all_finset] at hratio_zero; filter_upwards [hratio_zero] with ω hω
  have hsum_zero := tendsto_finset_sum (Finset.univ.erase D_star) fun D hD ↦ hω D hD
  rw [Finset.sum_const_zero] at hsum_zero
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hsum_zero).inv₀
    (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [add_zero, inv_one] at h1; exact h1.congr fun n ↦
    (semPosterior_eq_inv_one_add_sum D_star hσ hσw (fun i : Fin n ↦ X i ω)).symm

/-- **Theorem 3, part 2 (`1 / √n` lower rate bound)**: when `D_star` is
non-maximal, there exists `κ > 0` such that for every `ε > 0`, almost surely eventually
`(κ - ε) / √n ≤ 1 - π(D_star | X^n)` (and `(1 - ε) / √n ≤ 1 - π(D_star | X^n)` whenever `1 ≤ κ`).
-/
theorem non_maximal_posterior_lower_rate_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} (hnmax : ¬ D_star.IsMaximal)
    {w_star : ∀ j, D_star.ParentIdx j → ℝ} {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (hmin : IsCausallyMinimal D_star w_star σ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) :
    ∃ κ > 0, (∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (κ - ε) / Real.sqrt (n : ℝ) ≤ 1 - semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) ∧
      (1 ≤ κ → ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (1 - ε) / Real.sqrt (n : ℝ) ≤ 1 - semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) := by
  obtain ⟨_, _, D_plus, c₀, δ, _, _, _, hne, _, _, hδ_nn, hae_log⟩ :=
    log_posterior_ratio_non_maximal_ae hnmax hσ hσw hind hX
  let κ : ℝ := Real.exp c₀; have hκ_pos : 0 < κ := Real.exp_pos c₀
  have hmain : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (κ - ε) / Real.sqrt (n : ℝ) ≤ 1 - semPosterior D_star σ σw (fun i : Fin n ↦ X i ω) := by
    intro ε hε; by_cases hκε : κ ≤ ε
    · refine Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦ ?_
      have hlhs := div_nonpos_of_nonpos_of_nonneg
        (by linarith : κ - ε ≤ 0) (Real.sqrt_nonneg (n : ℝ))
      have hpost_le1 : semPosterior D_star σ σw (fun i : Fin n ↦ X i ω) ≤ 1 := by
        rw [semPosterior_eq_inv_one_add_sum D_star hσ hσw _]; exact inv_le_one_of_one_le₀
          (by linarith [Finset.sum_nonneg (s := Finset.univ.erase D_star) fun D _ ↦
            Real.exp_nonneg (Real.log (semPosterior D σ σw (fun i : Fin n ↦ X i ω) /
              semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)))])
      linarith
    · push Not at hκε
      filter_upwards [hae_log, semPosterior_tendsto_one_ae hσ hσw hmin hind hX] with
        ω hω_log hω_one
      let R : ℕ → ℝ := fun n ↦ semPosterior D_plus σ σw (fun i : Fin n ↦ X i ω) /
        semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)
      have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦
        div_pos (semPosterior_pos D_plus hσ hσw _) (semPosterior_pos D_star hσ hσw _)
      have hsub_ge : ∀ n : ℕ, R n / (1 + R n) ≤
          1 - semPosterior D_star σ σw (fun i : Fin n ↦ X i ω) := fun n ↦ by
        let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω
        have hR_le : R n ≤ ∑ D ∈ Finset.univ.erase D_star,
            Real.exp (semLogOdds D D_star σ σw xs) := by
          have hsingle := Finset.single_le_sum (f := fun D : CausalDAG d ↦
            Real.exp (semLogOdds D D_star σ σw xs)) (fun _ _ ↦ Real.exp_nonneg _)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ D_plus⟩)
          rwa [show semLogOdds D_plus D_star σ σw xs = Real.log (R n) from rfl,
            Real.exp_log (hR_pos n)] at hsingle
        dsimp only [semLogOdds] at hR_le
        have hpost_le : semPosterior D_star σ σw xs ≤ (1 + R n)⁻¹ := by
          rw [semPosterior_eq_inv_one_add_sum D_star hσ hσw xs, inv_eq_one_div, inv_eq_one_div]
          exact div_le_div_of_nonneg_left zero_le_one (by linarith [hR_pos n]) (by linarith)
        have heq : 1 - (1 + R n)⁻¹ = R n / (1 + R n) := by
          field_simp [show 1 + R n ≠ 0 by linarith [hR_pos n]]; ring
        linarith
      have hR_div_tendsto : Tendsto (fun n : ℕ ↦ R n / (1 + R n)) atTop (𝓝 0) := squeeze_zero'
        (Eventually.of_forall fun n ↦ div_nonneg (hR_pos n).le (by linarith [hR_pos n]))
        (Eventually.of_forall hsub_ge)
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hω_one)
      have hR_tendsto : Tendsto R atTop (𝓝 0) := by
        have hev_bound : ∀ᶠ n : ℕ in atTop, R n ≤ 2 * (R n / (1 + R n)) := by
          refine (hR_div_tendsto.eventually
            (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ ?_
          have h1R : 0 < 1 + R n := by linarith [hR_pos n]
          rw [div_le_iff₀ h1R] at hn; rw [mul_div_assoc', le_div_iff₀ h1R]; nlinarith [hR_pos n]
        exact squeeze_zero' (Eventually.of_forall fun n ↦ (hR_pos n).le) hev_bound
          (by simpa using hR_div_tendsto.const_mul 2)
      have hlow_ev := ((Real.continuous_exp.tendsto _).comp hω_log).eventually
        (eventually_ge_nhds (by linarith : κ - ε / 2 < Real.exp c₀))
      have hquot_ev : ∀ᶠ n : ℕ in atTop, κ - ε ≤ (κ - ε / 2) / (1 + R n) := by
        have hden : Tendsto (fun n : ℕ ↦ 1 + R n) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hR_tendsto
        exact (by simpa using ((tendsto_const_nhds (x := κ - ε / 2)).mul
          (hden.inv₀ one_ne_zero)).congr fun n ↦ (div_eq_mul_inv _ _).symm :
          Tendsto (fun n : ℕ ↦ (κ - ε / 2) / (1 + R n)) atTop (𝓝 (κ - ε / 2))).eventually
          (eventually_ge_nhds (by linarith))
      filter_upwards [hlow_ev, hquot_ev, eventually_ge_atTop 1] with n hlow hquot hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hsqrt_pos := Real.sqrt_pos.mpr hn_pos
      have hR_sqrt : κ - ε / 2 ≤ R n * Real.sqrt (n : ℝ) := by
        have hexp_le := Real.exp_le_exp.mpr (by linarith [hδ_nn n ω] :
          Real.log (R n) + Real.log (n : ℝ) / 2 - δ n ω ≤ Real.log (R n) + Real.log (n : ℝ) / 2)
        have hexp_eq : Real.exp (Real.log (R n) + Real.log (n : ℝ) / 2) =
            R n * Real.sqrt (n : ℝ) := by
          rw [Real.exp_add, Real.exp_log (hR_pos n), Real.sqrt_eq_rpow,
            Real.rpow_def_of_pos hn_pos]; congr 2; ring
        dsimp only [Function.comp_apply] at hlow; linarith
      have hdiv_le : (κ - ε) / Real.sqrt (n : ℝ) ≤ R n / (1 + R n) := by
        calc (κ - ε) / Real.sqrt (n : ℝ) ≤ ((κ - ε / 2) / (1 + R n)) / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right hquot hsqrt_pos.le
          _ = (κ - ε / 2) / ((1 + R n) * Real.sqrt (n : ℝ)) := div_div _ _ _
          _ ≤ (R n * Real.sqrt (n : ℝ)) / ((1 + R n) * Real.sqrt (n : ℝ)) :=
              div_le_div_of_nonneg_right hR_sqrt (mul_nonneg (by linarith [hR_pos n]) hsqrt_pos.le)
          _ = R n / (1 + R n) := mul_div_mul_right _ _ hsqrt_pos.ne'
      exact hdiv_le.trans (hsub_ge n)
  refine ⟨κ, hκ_pos, hmain, fun hκ1 ε hε ↦ ?_⟩; filter_upwards [hmain ε hε] with ω hω
  exact hω.mono fun n hn ↦
    (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans hn

/-- **Theorem 3, full statement for non-maximal models**: when `D_star` is
non-maximal and causally minimal, `π(D_star | X^n) → 1` almost surely and there exists `κ > 0`
such that for every `ε > 0`, almost surely eventually `(κ - ε) / √n ≤ 1 - π(D_star | X^n)` (and
`(1 - ε) / √n ≤ 1 - π(D_star | X^n)` whenever `1 ≤ κ`). -/
theorem non_maximal_posterior_consistency_and_lower_rate_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} (hnmax : ¬ D_star.IsMaximal)
    {w_star : ∀ j, D_star.ParentIdx j → ℝ} {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (hmin : IsCausallyMinimal D_star w_star σ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) atTop (𝓝 1)) ∧
    (∃ κ > 0, (∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (κ - ε) / Real.sqrt (n : ℝ) ≤
          1 - semPosterior D_star σ σw (fun i : Fin n ↦ X i ω)) ∧
      (1 ≤ κ → ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (1 - ε) / Real.sqrt (n : ℝ) ≤
          1 - semPosterior D_star σ σw (fun i : Fin n ↦ X i ω))) :=
  ⟨semPosterior_tendsto_one_ae hσ hσw hmin hind hX,
    non_maximal_posterior_lower_rate_ae hnmax hσ hσw hmin hind hX⟩

end MainTheorems

end

end Papers.arxiv_2507_16529
