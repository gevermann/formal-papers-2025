module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2507_16529.GeneralCase

import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Concrete Counterexamples and Formal Disproofs for Source Discrepancies (`arXiv:2507.16529v1`)

Compiling genuine-carrier counterexamples and standard-Lean-axiom refutations on `CausalDAG 2`
witnessing the source formula discrepancies documented in `Papers/arxiv_2507_16529/README.md`:

1. **Noise-variance scaling in `T_∞^{(j)}(S)`**:
   `counterexample_limitTBlock_scaling` and `disproof_prop1_limitTBlock_scaling`.
2. **Prior normalization, single-edge log-odds shift, and non-maximal rate prefactor**:
`unnormalizedSemWeight`,
   `disproof_eq8_unnormalized_posterior_ratio`, `counterexample_non_maximal_kappa_eq_quarter`,
   `counterexample_balanced_sample_rate_lt_one`, `disproof_lemma5_unit_shift`, and
   `disproof_thm3_unit_rate_constant`.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators CausalDAG ENNReal Matrix NNReal RealInnerProductSpace Topology

section Counterexamples

/-- The two-node DAG `0 → 1` on `Fin 2`. -/
def dagTwoSingleArc : CausalDAG 2 :=
  ⟨⟨fun i j ↦ i = 0 ∧ j = 1⟩, by
    rw [isAcyclic_iff_exists_equiv_fin]
    refine ⟨Equiv.refl (Fin 2), ?_⟩
    rintro i j ⟨rfl, rfl⟩
    decide⟩

@[simp]
theorem dagTwoSingleArc_adj_iff (i j : Fin 2) :
    dagTwoSingleArc.1.Adj i j ↔ i = 0 ∧ j = 1 := Iff.rfl

/-- The empty DAG `⊥` on `Fin 2` is non-maximal. -/
theorem bot_fin2_not_isMaximal : ¬ (⊥ : CausalDAG 2).IsMaximal := by
  intro hmax
  have heq := hmax dagTwoSingleArc (fun _ _ h ↦ False.elim h)
  have hadj : dagTwoSingleArc.1.Adj 0 1 := ⟨rfl, rfl⟩
  rw [← heq] at hadj
  exact hadj

/-- The reversed two-node DAG `1 → 0` on `Fin 2`. -/
def dagTwoRevArc : CausalDAG 2 :=
  ⟨⟨fun i j ↦ i = 1 ∧ j = 0⟩, by
    rw [isAcyclic_iff_exists_equiv_fin]
    refine ⟨Equiv.swap 0 1, ?_⟩
    rintro i j ⟨rfl, rfl⟩
    decide⟩

@[simp]
theorem dagTwoRevArc_adj_iff (i j : Fin 2) :
    dagTwoRevArc.1.Adj i j ↔ i = 1 ∧ j = 0 := Iff.rfl

lemma causalDAG_fin2_cases (D : CausalDAG 2) :
    D = ⊥ ∨ D = dagTwoSingleArc ∨ D = dagTwoRevArc := by
  have h00 : ¬ D.1.Adj 0 0 := D.2.isLoopless.not_adj_self 0
  have h11 : ¬ D.1.Adj 1 1 := D.2.isLoopless.not_adj_self 1
  by_cases h01 : D.1.Adj 0 1
  · right; left; ext i j
    fin_cases i <;> fin_cases j
    · exact ⟨fun h ↦ (h00 h).elim, by simp⟩
    · exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ h01⟩
    · exact ⟨fun h ↦ (D.2.isOriented.not_adj_symm h01 h).elim, by simp⟩
    · exact ⟨fun h ↦ (h11 h).elim, by simp⟩
  · by_cases h10 : D.1.Adj 1 0
    · right; right; ext i j
      fin_cases i <;> fin_cases j
      · exact ⟨fun h ↦ (h00 h).elim, by rintro ⟨h, _⟩; exact absurd h (by decide)⟩
      · exact ⟨fun h ↦ (h01 h).elim, by rintro ⟨h, _⟩; exact absurd h (by decide)⟩
      · exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ h10⟩
      · exact ⟨fun h ↦ (h11 h).elim, by rintro ⟨_, h⟩; exact absurd h (by decide)⟩
    · left; ext i j
      fin_cases i <;> fin_cases j
      · exact ⟨fun h ↦ (h00 h).elim, by rintro ⟨⟩⟩
      · exact ⟨fun h ↦ (h01 h).elim, by rintro ⟨⟩⟩
      · exact ⟨fun h ↦ (h10 h).elim, by rintro ⟨⟩⟩
      · exact ⟨fun h ↦ (h11 h).elim, by rintro ⟨⟩⟩

/-- **Counterexample 1**: for `D* = D₀₁` (`0 → 1`) with unit
weight `1` and noise scale `σ = 2` on `CausalDAG 2`, the true asymptotic exponent
`limitTBlock dagTwoSingleArc dagTwoSingleArc.adjMatrix 2 1` equals `1`, whereas the unscaled
quadratic/residual expression equals `4` and the `σ ^ 2`-scaled expression equals `16`. -/
theorem counterexample_limitTBlock_scaling :
    let A_star := dagTwoSingleArc.adjMatrix
    let c := popCrossCov dagTwoSingleArc A_star 2 1
    let G := popParentGram dagTwoSingleArc A_star 2 1
    let quadUnscaled := ⟪c, G⁻¹.toEuclideanLin c⟫
    limitTBlock dagTwoSingleArc A_star 2 1 = 1 ∧
      quadUnscaled = 4 ∧ (2 : ℝ) ^ 2 * quadUnscaled = 16 := by
  intro A_star c G quadUnscaled
  have h1 : limitTBlock dagTwoSingleArc A_star 2 1 = 1 := by
    have hself := limitTBlock_self_eq dagTwoSingleArc (fun _ _ ↦ 1) (by norm_num : (0 : ℝ) < 2) 1
    simp only [CausalDAG.semMatrix_ones] at hself
    have hcov11 : semCov A_star 2 1 1 = 8 := by
      have hinv : (1 - A_star)⁻¹ = 1 + A_star := by
        rw [dagTwoSingleArc.inv_one_sub_adjMatrix, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have hadj10 : dagTwoSingleArc.adjMatrix 1 0 = 1 :=
        CausalDAG.adjMatrix_apply_of_adj (⟨rfl, rfl⟩ : dagTwoSingleArc.1.Adj 0 1)
      have hadj11 : dagTwoSingleArc.adjMatrix 1 1 = 0 :=
        CausalDAG.adjMatrix_apply_of_not_adj
          (by rintro ⟨h, _⟩; exact absurd h (by decide) : ¬ dagTwoSingleArc.1.Adj 1 1)
      rw [semCov_def, hinv]
      simp only [A_star, hadj10, hadj11, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul]
      norm_num
    rw [hself, hcov11]
    norm_num
  have hquad : quadUnscaled = 4 := by
    have hdef : limitTBlock dagTwoSingleArc A_star 2 1 = ((2 : ℝ) ^ 2)⁻¹ * quadUnscaled := rfl
    linarith
  exact ⟨h1, hquad, by linarith⟩

/-- **Counterexample 2a**: for the non-maximal empty DAG `⊥` on `Fin 2`
with `σ = 1` and `σ_w = 4`, the asymptotic rate constant `κ` in `log_posterior_ratio_non_maximal_ae`
equals `1 / 4 < 1`. -/
theorem counterexample_non_maximal_kappa_eq_quarter :
    let r_var := addParentResidualVar (⊥ : CausalDAG 2) ((⊥ : CausalDAG 2).semMatrix (fun _ _ ↦ 0))
      1 1 0
    (1 : ℝ) / (4 * Real.sqrt r_var) = 1 / 4 ∧ (1 : ℝ) / (4 * Real.sqrt r_var) < 1 := by
  intro r_var
  have hr : r_var = 1 := by
    have hempty : IsEmpty ((⊥ : CausalDAG 2).ParentIdx 1) := ⟨fun p ↦ p.2⟩
    have hcov00 : semCov ((⊥ : CausalDAG 2).semMatrix (fun _ _ ↦ 0)) 1 0 0 = 1 := by
      have hmat : (⊥ : CausalDAG 2).semMatrix (fun _ _ ↦ 0) = 0 := by
        ext j i; exact CausalDAG.semMatrix_apply_of_not_adj _ (fun h ↦ h)
      rw [semCov_def, hmat, sub_zero, inv_one, Matrix.transpose_one, Matrix.mul_one]
      simp
    dsimp only [r_var]
    rw [addParentResidualVar_def, hcov00]
    simp [PiLp.inner_apply]
  rw [hr, Real.sqrt_one]
  norm_num

/-- **Counterexample 2b**: on the balanced orthogonal sample sequence
`xs_{2m}` (`xs_{2m}(2k) = e_0`, `xs_{2m}(2k+1) = e_1`, where empirical variances equal `1/2` and
all `δ_n = 0`), `√(2m) * (1 - semPosterior (⊥ : CausalDAG 2) 1 4 xs_{2m}) → √2 / 2 < 1`. -/
theorem counterexample_balanced_sample_rate_lt_one :
    let xs : ∀ _m : ℕ, Fin (2 * _m) → EuclideanSpace ℝ (Fin 2) := fun _m i ↦
      if Even i.1 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    Tendsto (fun m : ℕ ↦ Real.sqrt ((2 * m : ℕ) : ℝ) *
        (1 - semPosterior (⊥ : CausalDAG 2) 1 4 (xs m)))
      atTop (𝓝 (Real.sqrt 2 / 2)) := by
  intro xs
  have hsingle00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by
    simp [EuclideanSpace.single]
  have hsingle01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by
    simp [EuclideanSpace.single]
  have hsingle10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by
    simp [EuclideanSpace.single]
  have hsingle11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by
    simp [EuclideanSpace.single]
  have hsum_single : ∀ (m : ℕ) (a : Fin 2),
      ∑ i : Fin (2 * m), (xs m i a) ^ 2 = (m : ℝ) := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑ i : Fin (2 * (m + 1)), (xs (m + 1) i a) ^ 2 =
          (∑ i : Fin (2 * m), (xs m i a) ^ 2) +
            ((xs (m + 1) ⟨2 * m, by omega⟩ a) ^ 2 + (xs (m + 1) ⟨2 * m + 1, by omega⟩ a) ^ 2) := by
        have hlen : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have h1 := Fin.sum_univ_castSucc
          (fun i : Fin ((2 * m + 1) + 1) ↦ (xs (m + 1) (Fin.cast hlen.symm i) a) ^ 2)
        have h2 := Fin.sum_univ_castSucc
          (fun i : Fin (2 * m + 1) ↦ (xs (m + 1) (Fin.cast hlen.symm i.castSucc) a) ^ 2)
        have h0 : ∑ i : Fin (2 * (m + 1)), (xs (m + 1) i a) ^ 2 =
            ∑ i : Fin ((2 * m + 1) + 1), (xs (m + 1) (Fin.cast hlen.symm i) a) ^ 2 := by
          refine Finset.sum_bij (fun i _ ↦ Fin.cast hlen i) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.cast_injective hlen h)
            (fun j _ ↦ ⟨Fin.cast hlen.symm j, Finset.mem_univ _, by simp⟩) fun _ _ ↦ by simp
        rw [h0, h1, h2]
        have hprefix : ∑ i : Fin (2 * m),
            (xs (m + 1) (Fin.cast hlen.symm i.castSucc.castSucc) a) ^ 2 =
            ∑ i : Fin (2 * m), (xs m i a) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [xs]
        rw [hprefix, add_assoc]
        rfl
      rw [hsplit, ih]
      have hev : Even (2 * m) := ⟨m, by omega⟩
      have hodd : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
      fin_cases a
      · change (m : ℝ) + ((xs (m + 1) ⟨2 * m, by omega⟩).ofLp 0 ^ 2 +
          (xs (m + 1) ⟨2 * m + 1, by omega⟩).ofLp 0 ^ 2) = ((m + 1 : ℕ) : ℝ)
        simp only [xs, hev, hodd, ↓reduceIte, hsingle00, hsingle10, Nat.cast_add, Nat.cast_one]
        ring
      · change (m : ℝ) + ((xs (m + 1) ⟨2 * m, by omega⟩).ofLp 1 ^ 2 +
          (xs (m + 1) ⟨2 * m + 1, by omega⟩).ofLp 1 ^ 2) = ((m + 1 : ℕ) : ℝ)
        simp only [xs, hev, hodd, ↓reduceIte, hsingle01, hsingle11, Nat.cast_add, Nat.cast_one]
        ring
  have hcross_zero : ∀ m : ℕ,
      ∑ i : Fin (2 * m), xs m i 1 * xs m i 0 = 0 := fun m ↦
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hev : Even i.1
      · change (xs m i).ofLp 1 * (xs m i).ofLp 0 = 0
        simp [xs, hev]
      · change (xs m i).ofLp 1 * (xs m i).ofLp 0 = 0
        simp [xs, hev]
  have hratio_edge : ∀ (m : ℕ) (D : CausalDAG 2) (u v : Fin 2),
      u ≠ v → (∀ a b, D.1.Adj a b ↔ a = u ∧ b = v) →
      semMarginalLikelihood D 1 4 (xs m) / semMarginalLikelihood (⊥ : CausalDAG 2) 1 4 (xs m) =
        (1 / 4 : ℝ) * ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    classical
    intro m D u v huv hadj
    have hD_edge : D.edgeCount = 1 := by
      rw [CausalDAG.edgeCount_def, D.1.arcCount_eq_card_filter]
      have hfilt : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ D.1.Adj p.1 p.2) = {(u, v)} := by
        ext ⟨a, b⟩; simp [hadj]
      rw [hfilt, Finset.card_singleton]
    have hbot_edge : (⊥ : CausalDAG 2).edgeCount = 0 := by
      rw [CausalDAG.edgeCount_def, (⊥ : CausalDAG 2).1.arcCount_eq_card_filter]
      have hfilt : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ (⊥ : CausalDAG 2).1.Adj p.1 p.2) =
          ∅ := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; rintro ⟨⟩
      rw [hfilt, Finset.card_empty]
    have hbot_T : ∀ j : Fin 2, semPosteriorTBlock (⊥ : CausalDAG 2) 1 4 (xs m) j = 0 := fun j ↦ by
      have hempty : IsEmpty ((⊥ : CausalDAG 2).ParentIdx j) := ⟨fun p ↦ p.2⟩
      simp [semPosteriorTBlock_def, PiLp.inner_apply]
    have hbot_det : ∀ j : Fin 2, (semPosteriorSigmaBlock (⊥ : CausalDAG 2) 1 4 (xs m) j).det = 1 :=
      fun j ↦ by
        have hempty : IsEmpty ((⊥ : CausalDAG 2).ParentIdx j) := ⟨fun p ↦ p.2⟩
        simp
    have hD_T : ∀ j : Fin 2, semPosteriorTBlock D 1 4 (xs m) j = 0 := fun j ↦ by
      by_cases hjv : j = v
      · have hb0 : semPosteriorBBlock D 1 (xs m) j = 0 := by
          ext p
          have hpu : p.1 = u := ((hadj p.1 j).mp p.2).1
          simp only [semPosteriorBBlock_def, one_pow, inv_one, one_smul, PiLp.zero_apply]
          have hsum_ofLp : (∑ i : Fin (2 * m), (xs m i j) • D.parentVec j (xs m i)).ofLp =
              ∑ i : Fin (2 * m), ((xs m i j) • D.parentVec j (xs m i)).ofLp :=
            map_sum (WithLp.linearEquiv 2 ℝ (D.ParentIdx j → ℝ)).toAddMonoidHom _ _
          change (∑ i : Fin (2 * m), (xs m i j) • D.parentVec j (xs m i)).ofLp p = 0
          rw [hsum_ofLp]; simp only [Finset.sum_apply, PiLp.smul_apply, CausalDAG.parentVec_apply,
            smul_eq_mul, hpu, hjv]
          fin_cases u <;> fin_cases v
          · exact (huv rfl).elim
          · exact hcross_zero m
          · simpa [mul_comm] using hcross_zero m
          · exact (huv rfl).elim
        rw [semPosteriorTBlock_def, hb0, inner_zero_left]
      · have hempty : IsEmpty (D.ParentIdx j) := ⟨fun p ↦ hjv ((hadj p.1 j).mp p.2).2⟩
        simp [semPosteriorTBlock_def, PiLp.inner_apply]
    have hD_det_prod : ∏ j : Fin 2, Real.sqrt (semPosteriorSigmaBlock D 1 4 (xs m) j).det =
        ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Fin.prod_univ_two]
      have hother (j : Fin 2) (hj : j ≠ v) :
          Real.sqrt (semPosteriorSigmaBlock D 1 4 (xs m) j).det = 1 := by
        have hempty : IsEmpty (D.ParentIdx j) := ⟨fun p ↦ hj ((hadj p.1 j).mp p.2).2⟩
        simp
      have hv_det : Real.sqrt (semPosteriorSigmaBlock D 1 4 (xs m) v).det =
          ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        have hv_adj : D.1.Adj u v := (hadj u v).mpr ⟨rfl, rfl⟩
        let p₀ : D.ParentIdx v := ⟨u, hv_adj⟩
        have huniq : ∀ p : D.ParentIdx v, p = p₀ := fun p ↦ Subtype.ext ((hadj p.1 v).mp p.2).1
        let _ : Unique (D.ParentIdx v) := ⟨⟨p₀⟩, huniq⟩
        have hprec_val : semPosteriorPrecisionBlock D 1 4 (xs m) v default default =
            (1 / 16 : ℝ) + (m : ℝ) := by
          have hdef_eq : (default : D.ParentIdx v).1 = u := by
            rw [huniq default]
          simp only [semPosteriorPrecisionBlock_def, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, Matrix.sum_apply, Matrix.vecMulVec_apply,
            CausalDAG.parentVec_apply, smul_eq_mul, one_pow, inv_one, one_mul, hdef_eq, ← sq]
          rw [hsum_single m u]; norm_num
        have hprec_det : (semPosteriorPrecisionBlock D 1 4 (xs m) v).det =
            (1 / 16 : ℝ) + (m : ℝ) := by
          rw [Matrix.det_unique, hprec_val]
        have hsig_det : (semPosteriorSigmaBlock D 1 4 (xs m) v).det =
            ((1 / 16 : ℝ) + (m : ℝ))⁻¹ := by
          rw [semPosteriorSigmaBlock_def, Matrix.det_nonsing_inv, hprec_det, Ring.inverse_eq_inv']
        have ha_pos : 0 < (1 / 16 : ℝ) + (m : ℝ) := by positivity
        rw [hsig_det, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le]
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · have hv1 : Real.sqrt (semPosteriorSigmaBlock D 1 4 (xs m) 1).det =
            ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ)) := hv_det
        rw [hother 0 (by decide), hv1, one_mul]
      · have hv0 : Real.sqrt (semPosteriorSigmaBlock D 1 4 (xs m) 0).det =
            ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ)) := hv_det
        rw [hv0, hother 1 (by decide), mul_one]
      · exact (huv rfl).elim
    rw [semMarginalLikelihood_eq D zero_lt_one (by norm_num) (xs m),
      semMarginalLikelihood_eq (⊥ : CausalDAG 2) zero_lt_one (by norm_num) (xs m)]
    simp only [hD_edge, hbot_edge, hD_T, hbot_T, hbot_det, Finset.sum_const_zero, mul_zero,
      Real.exp_zero, mul_one, Real.sqrt_one, Finset.prod_const_one, hD_det_prod, Nat.cast_one,
      Nat.cast_zero, neg_zero, Real.rpow_zero]
    have hfac_ne : ((2 * π * (1 : ℝ) ^ 2) ^ (-((2 * m * 2 : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin (2 * m), ‖xs m i‖ ^ 2) / (2 * (1 : ℝ) ^ 2))) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_cancel_left₀ _ hfac_ne]
    norm_num
  have hsum_all : ∀ m : ℕ,
      (∑ D : CausalDAG 2, semMarginalLikelihood D 1 4 (xs m)) /
        semMarginalLikelihood (⊥ : CausalDAG 2) 1 4 (xs m) =
      1 + (1 / 2 : ℝ) * ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    intro m
    have h_univ : (Finset.univ : Finset (CausalDAG 2)) =
        {⊥, dagTwoSingleArc, dagTwoRevArc} := by
      ext D; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact causalDAG_fin2_cases D
    have hne01 : (⊥ : CausalDAG 2) ≠ dagTwoSingleArc := by
      intro h; have hadj : dagTwoSingleArc.1.Adj 0 1 := ⟨rfl, rfl⟩; rw [← h] at hadj; exact hadj
    have hne02 : (⊥ : CausalDAG 2) ≠ dagTwoRevArc := by
      intro h; have hadj : dagTwoRevArc.1.Adj 1 0 := ⟨rfl, rfl⟩; rw [← h] at hadj; exact hadj
    have hne12 : dagTwoSingleArc ≠ dagTwoRevArc := by
      intro h; have hadj : dagTwoSingleArc.1.Adj 0 1 := ⟨rfl, rfl⟩; rw [h] at hadj
      exact (by decide : (0 : Fin 2) ≠ 1) hadj.1
    rw [h_univ, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, add_div, add_div,
      div_self (semMarginalLikelihood_pos _ zero_lt_one (by norm_num) _).ne',
      hratio_edge m dagTwoSingleArc 0 1 (by decide) (fun _ _ ↦ Iff.rfl),
      hratio_edge m dagTwoRevArc 1 0 (by decide) (fun _ _ ↦ Iff.rfl)]
    ring
  have hclosed : ∀ m : ℕ,
      1 - semPosterior (⊥ : CausalDAG 2) 1 4 (xs m) =
        ((1 / 2 : ℝ) * ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ))) /
          (1 + (1 / 2 : ℝ) * ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    intro m
    have hpost : semPosterior (⊥ : CausalDAG 2) 1 4 (xs m) =
        (1 + (1 / 2 : ℝ) * ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ)))⁻¹ := by
      rw [semPosterior_def, ← inv_div, hsum_all m]
    rw [hpost, inv_eq_one_div, one_sub_div (by positivity)]
    ring
  have hlim_den : Tendsto (fun m : ℕ ↦
      1 + (1 / 2 : ℝ) * ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
    have hbase : Tendsto (fun m : ℕ ↦ (1 / 16 : ℝ) + (m : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun m : ℕ ↦ ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hbase
    simpa using tendsto_const_nhds.add (hrpow.const_mul (1 / 2 : ℝ))
  have hlim_num : Tendsto (fun m : ℕ ↦
      Real.sqrt ((2 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((1 / 16 : ℝ) + (m : ℝ)) ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 (Real.sqrt 2 / 2)) := by
    have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((1 / 16 : ℝ) + (m : ℝ))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((1 / 16 : ℝ) / (m : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 / 16 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hinv one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      simp only [Pi.div_apply, one_div]; field_simp [hm_pos.ne']
    have hsqrt_ratio : Tendsto (fun m : ℕ ↦
        Real.sqrt 2 * Real.sqrt ((m : ℝ) / ((1 / 16 : ℝ) + (m : ℝ))) * (1 / 2 : ℝ))
        atTop (𝓝 (Real.sqrt 2 / 2)) := by
      have h1 := ((Real.continuous_sqrt.tendsto 1).comp hratio |>.const_mul (Real.sqrt 2)).mul_const
        (1 / 2 : ℝ)
      rw [Real.sqrt_one, mul_one, mul_one_div] at h1
      exact h1
    refine hsqrt_ratio.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have ha_pos : (0 : ℝ) < (1 / 16 : ℝ) + (m : ℝ) := by positivity
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), Real.sqrt_div hm_pos.le,
      Real.sqrt_eq_rpow ((1 / 16 : ℝ) + (m : ℝ)), Real.rpow_neg ha_pos.le]
    ring
  have hquot := hlim_num.div hlim_den one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr fun m ↦ ?_
  dsimp only [Pi.div_apply]
  rw [hclosed m, mul_div_assoc]

/-- Unnormalized marginal weight `exp((1/2) ∑_j T^{(j)}) ∏_j √det Σ_w^{(j)}` omitting the
edge-count prior normalization factor `σ_w^{-\|S\|_0}` from Section 2.2. -/
@[expose] def unnormalizedSemWeight {d n : ℕ} (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock D σ σw xs j) *
    ∏ j : Fin d, Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det

/-- Definitional equality for `unnormalizedSemWeight`. -/
lemma unnormalizedSemWeight_def {d n : ℕ} (D : CausalDAG d) (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    unnormalizedSemWeight D σ σw xs =
      Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, semPosteriorTBlock D σ σw xs j) *
        ∏ j : Fin d, Real.sqrt (semPosteriorSigmaBlock D σ σw xs j).det := rfl

lemma bot_fin2_blocks {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (⊥ : CausalDAG 2).edgeCount = 0 ∧
      (∀ j : Fin 2, semPosteriorTBlock (⊥ : CausalDAG 2) 1 4 xs j = 0) ∧
      (∀ j : Fin 2, (semPosteriorSigmaBlock (⊥ : CausalDAG 2) 1 4 xs j).det = 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [CausalDAG.edgeCount_def, (⊥ : CausalDAG 2).1.arcCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ (⊥ : CausalDAG 2).1.Adj p.1 p.2) =
        ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟩
    rw [hfilt, Finset.card_empty]
  · intro j
    have hempty : IsEmpty ((⊥ : CausalDAG 2).ParentIdx j) := ⟨fun p ↦ p.2⟩
    simp [semPosteriorTBlock_def, PiLp.inner_apply]
  · intro j
    have hempty : IsEmpty ((⊥ : CausalDAG 2).ParentIdx j) := ⟨fun p ↦ p.2⟩
    simp

lemma singleEdge_fin2_blocks {n : ℕ} (D : CausalDAG 2) (u v : Fin 2) (huv : u ≠ v)
    (hadj : ∀ a b, D.1.Adj a b ↔ a = u ∧ b = v) (xs : Fin n → EuclideanSpace ℝ (Fin 2)) :
    D.edgeCount = 1 ∧
      semPosteriorTBlock D 1 4 xs u = 0 ∧
      semPosteriorTBlock D 1 4 xs v =
        (∑ i : Fin n, xs i v * xs i u) ^ 2 / ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) ∧
      (semPosteriorSigmaBlock D 1 4 xs u).det = 1 ∧
      (semPosteriorSigmaBlock D 1 4 xs v).det = ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹ := by
  classical
  have hedge : D.edgeCount = 1 := by
    rw [CausalDAG.edgeCount_def, D.1.arcCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ D.1.Adj p.1 p.2) = {(u, v)} := by
      ext ⟨a, b⟩; simp [hadj]
    rw [hfilt, Finset.card_singleton]
  have hempty_u : IsEmpty (D.ParentIdx u) := ⟨fun p ↦ huv ((hadj p.1 u).mp p.2).2⟩
  have hTu : semPosteriorTBlock D 1 4 xs u = 0 := by
    simp [semPosteriorTBlock_def, PiLp.inner_apply]
  have hdet_u : (semPosteriorSigmaBlock D 1 4 xs u).det = 1 := by simp
  have hv_adj : D.1.Adj u v := (hadj u v).mpr ⟨rfl, rfl⟩
  let p₀ : D.ParentIdx v := ⟨u, hv_adj⟩
  have huniq : ∀ p : D.ParentIdx v, p = p₀ := fun p ↦ Subtype.ext ((hadj p.1 v).mp p.2).1
  let _ : Unique (D.ParentIdx v) := ⟨⟨p₀⟩, huniq⟩
  have hprec_val : semPosteriorPrecisionBlock D 1 4 xs v default default =
      (1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2 := by
    have hdef_eq : (default : D.ParentIdx v).1 = u := by rw [huniq default]
    simp only [semPosteriorPrecisionBlock_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.sum_apply, Matrix.vecMulVec_apply,
      CausalDAG.parentVec_apply, smul_eq_mul, one_pow, inv_one, one_mul, hdef_eq, ← sq]
    norm_num
  have hprec_det : (semPosteriorPrecisionBlock D 1 4 xs v).det =
      (1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2 := by
    rw [Matrix.det_unique, hprec_val]
  have hdet_v : (semPosteriorSigmaBlock D 1 4 xs v).det =
      ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹ := by
    rw [semPosteriorSigmaBlock_def, Matrix.det_nonsing_inv, hprec_det, Ring.inverse_eq_inv']
  have hsig_val : semPosteriorSigmaBlock D 1 4 xs v default default =
      ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹ := by
    have h1 : (semPosteriorSigmaBlock D 1 4 xs v).det =
        semPosteriorSigmaBlock D 1 4 xs v default default :=
      Matrix.det_unique (semPosteriorSigmaBlock D 1 4 xs v)
    rw [← h1, hdet_v]
  have hb_val : (semPosteriorBBlock D 1 xs v).ofLp default =
      ∑ i : Fin n, xs i v * xs i u := by
    have hdef_eq : (default : D.ParentIdx v).1 = u := by rw [huniq default]
    simp only [semPosteriorBBlock_def, one_pow, inv_one, one_smul]
    have hsum_ofLp : (∑ i : Fin n, (xs i v) • D.parentVec v (xs i)).ofLp =
        ∑ i : Fin n, ((xs i v) • D.parentVec v (xs i)).ofLp :=
      map_sum (WithLp.linearEquiv 2 ℝ (D.ParentIdx v → ℝ)).toAddMonoidHom _ _
    change (∑ i : Fin n, (xs i v) • D.parentVec v (xs i)).ofLp default = _
    rw [hsum_ofLp]
    simp only [Finset.sum_apply, PiLp.smul_apply, CausalDAG.parentVec_apply, smul_eq_mul, hdef_eq]
  have hTv : semPosteriorTBlock D 1 4 xs v =
      (∑ i : Fin n, xs i v * xs i u) ^ 2 / ((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2) := by
    rw [semPosteriorTBlock_def, PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply,
      conj_trivial]
    have hlin : ((semPosteriorSigmaBlock D 1 4 xs v).toEuclideanLin
        (semPosteriorBBlock D 1 xs v)).ofLp default =
        semPosteriorSigmaBlock D 1 4 xs v default default *
          (semPosteriorBBlock D 1 xs v).ofLp default := by
      have hof := Matrix.ofLp_toLpLin (p := 2) (q := 2)
        (semPosteriorSigmaBlock D 1 4 xs v) (semPosteriorBBlock D 1 xs v)
      change ((Matrix.toLpLin 2 2 (semPosteriorSigmaBlock D 1 4 xs v))
        (semPosteriorBBlock D 1 xs v)).ofLp default = _
      rw [hof, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique]
    rw [hlin, hsig_val, hb_val]
    ring
  exact ⟨hedge, hTu, hTv, hdet_u, hdet_v⟩

lemma singleEdge_posterior_ratio_eq {n : ℕ} (D : CausalDAG 2) (u v : Fin 2) (huv : u ≠ v)
    (hadj : ∀ a b, D.1.Adj a b ↔ a = u ∧ b = v) (xs : Fin n → EuclideanSpace ℝ (Fin 2)) :
    semPosterior D 1 4 xs / semPosterior (⊥ : CausalDAG 2) 1 4 xs =
      (1 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * semPosteriorTBlock D 1 4 xs v) *
        Real.sqrt (((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹) := by
  obtain ⟨hD_edge, hD_Tu, _, hD_detu, hD_detv⟩ := singleEdge_fin2_blocks D u v huv hadj xs
  obtain ⟨hbot_edge, hbot_T, hbot_det⟩ := bot_fin2_blocks xs
  have hden_pos : 0 < ∑ D' : CausalDAG 2, semMarginalLikelihood D' 1 4 xs :=
    Finset.sum_pos (fun D' _ ↦ semMarginalLikelihood_pos D' zero_lt_one (by norm_num) xs)
      (CausalDAG.univ_nonempty 2)
  rw [semPosterior_def, semPosterior_def, div_div_div_cancel_right₀ hden_pos.ne',
    semMarginalLikelihood_eq D zero_lt_one (by norm_num) xs,
    semMarginalLikelihood_eq (⊥ : CausalDAG 2) zero_lt_one (by norm_num) xs]
  have hT_sum : ∑ j : Fin 2, semPosteriorTBlock D 1 4 xs j = semPosteriorTBlock D 1 4 xs v := by
    rw [Fintype.sum_eq_add u v huv (fun x ⟨hx1, hx2⟩ ↦ by omega), hD_Tu, zero_add]
  have hdet_prod : ∏ j : Fin 2, Real.sqrt (semPosteriorSigmaBlock D 1 4 xs j).det =
      Real.sqrt (((1 / 16 : ℝ) + ∑ i : Fin n, xs i u ^ 2)⁻¹) := by
    rw [Fintype.prod_eq_mul u v huv (fun x ⟨hx1, hx2⟩ ↦ by omega),
      hD_detu, Real.sqrt_one, one_mul, hD_detv]
  have hbot_T_sum : ∑ j : Fin 2, semPosteriorTBlock (⊥ : CausalDAG 2) 1 4 xs j = 0 := by
    rw [Fin.sum_univ_two, hbot_T 0, hbot_T 1, add_zero]
  have hbot_det_prod :
      ∏ j : Fin 2, Real.sqrt (semPosteriorSigmaBlock (⊥ : CausalDAG 2) 1 4 xs j).det = 1 := by
    rw [Fin.prod_univ_two, hbot_det 0, hbot_det 1, Real.sqrt_one, mul_one]
  rw [hD_edge, hbot_edge, hT_sum, hdet_prod, hbot_T_sum, hbot_det_prod]
  simp only [Nat.cast_one, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_zero, Real.exp_zero,
    mul_one]
  have hfac_ne : ((2 * π * (1 : ℝ) ^ 2) ^ (-((n * 2 : ℕ) : ℝ) / 2) *
      Real.exp (-(∑ i : Fin n, ‖xs i‖ ^ 2) / (2 * (1 : ℝ) ^ 2))) ≠ 0 := by positivity
  rw [mul_assoc, mul_assoc, mul_div_cancel_left₀ _ hfac_ne]
  norm_num
  ring

/-- **Refutation of unscaled/σ²-scaled Proposition 1**:
on `CausalDAG 2` with `D_star = dagTwoSingleArc` (`0 → 1`), unit edge weight `w_star = 1`,
noise scale `σ = 2`, prior scale `σw = 1`, and i.i.d. Gaussian SEM observations `X_i ~ semLaw`,
all standing hypotheses hold while `T^{(1)}(S^*, X^n) / n` fails almost-sure convergence
to both `4` (unscaled) and `16` (`σ^2`-scaled). -/
theorem disproof_prop1_limitTBlock_scaling :
    let D_star := dagTwoSingleArc
    let w_star : ∀ j, D_star.ParentIdx j → ℝ := fun _ _ ↦ 1
    let σ : ℝ := 2
    let σw : ℝ := 1
    let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ semLaw (D_star.semMatrix w_star) σ
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    IsCausallyMinimal D_star w_star σ ∧ IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          semPosteriorTBlock D_star σ σw (fun i : Fin n ↦ X i ω) 1 / (n : ℝ))
        atTop (𝓝 4)) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          semPosteriorTBlock D_star σ σw (fun i : Fin n ↦ X i ω) 1 / (n : ℝ))
        atTop (𝓝 16)) := by
  intro D_star w_star σ σw Ω P X
  have hσ : (0 : ℝ) < σ := by norm_num
  have hσw : (0 : ℝ) < σw := by norm_num
  have hmin : IsCausallyMinimal D_star w_star σ := isCausallyMinimal_ones D_star hσ
  have hprob_marg : IsProbabilityMeasure (semLaw (D_star.semMatrix w_star) σ) := by
    rw [semLaw_def]
    infer_instance
  have hprob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hind : iIndepFun X P := by
    dsimp only [P, X]
    exact @ProbabilityTheory.iIndepFun_infinitePi ℕ (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _
      (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _ (fun _ ↦ semLaw (D_star.semMatrix w_star) σ)
      (fun _ ↦ hprob_marg) (fun _ ↦ id) fun _ ↦ measurable_id
  have hX : ∀ i, HasLaw (X i) (semLaw (D_star.semMatrix w_star) σ) P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ semLaw (D_star.semMatrix w_star) σ)
      (hμ := fun _ ↦ hprob_marg) i).hasLaw
  have hA_star : ∀ j i, (D_star.semMatrix w_star) j i ≠ 0 → D_star.1.Adj i j :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  obtain ⟨C, _, hae⟩ := exists_abs_semPosteriorTBlock_sub_le_ae hA_star hσ hσw hind hX D_star 1
  have hlim_val : limitTBlock D_star (D_star.semMatrix w_star) σ 1 = 1 := by
    have hmat : D_star.semMatrix w_star = dagTwoSingleArc.adjMatrix :=
      CausalDAG.semMatrix_ones D_star
    rw [hmat]
    exact counterexample_limitTBlock_scaling.1
  have hae_lim1 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      semPosteriorTBlock D_star σ σw (fun i : Fin n ↦ X i ω) 1 / (n : ℝ)) atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ ↦
        C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_sqrt_mul_log_log_div_atTop.const_mul C)
    filter_upwards [hae] with ω hω
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hzero)
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [hlim_val, mul_one] at hn
      rw [Real.norm_eq_abs, ← div_self hn_pos.ne', ← sub_div, abs_div, abs_of_pos hn_pos,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hn hn_pos.le
  refine ⟨hmin, hprob, hind, hX, ?_, ?_⟩
  · intro h4
    obtain ⟨ω, hω1, hω4⟩ := (hae_lim1.and h4).exists
    exact (by norm_num : (1 : ℝ) ≠ 4) (tendsto_nhds_unique hω1 hω4)
  · intro h16
    obtain ⟨ω, hω1, hω16⟩ := (hae_lim1.and h16).exists
    exact (by norm_num : (1 : ℝ) ≠ 16) (tendsto_nhds_unique hω1 hω16)

/-- **Refutation of unnormalized posterior ratio in Eq. (8)**: on `CausalDAG 2` with `D₁ =
dagTwoSingleArc`,
`D₂ = ⊥`, `σ = 1`, `σw = 4`, and `xs = ![0]`, the true posterior ratio
`π(D₁ | xs) / π(D₂ | xs) = 1` whereas the unnormalized ratio omitting `σw^{-\|S\|_0}` equals `4`.
-/
theorem disproof_eq8_unnormalized_posterior_ratio :
    let D₁ := dagTwoSingleArc
    let D₂ : CausalDAG 2 := ⊥
    let σ : ℝ := 1
    let σw : ℝ := 4
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    semPosterior D₁ σ σw xs / semPosterior D₂ σ σw xs ≠
      unnormalizedSemWeight D₁ σ σw xs / unnormalizedSemWeight D₂ σ σw xs := by
  intro D₁ D₂ σ σw xs
  obtain ⟨_, hD₁_T0, hD₁_T1, hD₁_det0, hD₁_det1⟩ :=
    singleEdge_fin2_blocks D₁ 0 1 (by decide) dagTwoSingleArc_adj_iff xs
  obtain ⟨_, hD₂_T, hD₂_det⟩ := bot_fin2_blocks xs
  have hzero_cross : ∑ i : Fin 1, xs i 1 * xs i 0 = 0 := by simp [xs]
  have hzero_sq : ∑ i : Fin 1, xs i 0 ^ 2 = 0 := by simp [xs]
  rw [hzero_cross, zero_pow two_ne_zero, zero_div] at hD₁_T1
  rw [hzero_sq, add_zero] at hD₁_det1
  have hsqrt16 : Real.sqrt ((1 / 16 : ℝ)⁻¹) = 4 := by
    rw [show ((1 / 16 : ℝ)⁻¹) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu₁ : unnormalizedSemWeight D₁ σ σw xs = 4 := by
    rw [unnormalizedSemWeight_def, Fin.sum_univ_two, Fin.prod_univ_two, hD₁_T0, hD₁_T1,
      hD₁_det0, hD₁_det1, hsqrt16]
    norm_num
  have hu₂ : unnormalizedSemWeight D₂ σ σw xs = 1 := by
    rw [unnormalizedSemWeight_def, Fin.sum_univ_two, Fin.prod_univ_two, hD₂_T 0, hD₂_T 1,
      hD₂_det 0, hD₂_det 1]
    norm_num
  have hlhs : semPosterior D₁ σ σw xs / semPosterior D₂ σ σw xs = 1 := by
    rw [singleEdge_posterior_ratio_eq D₁ 0 1 (by decide) dagTwoSingleArc_adj_iff xs,
      hD₁_T1, hzero_sq, add_zero, hsqrt16]
    norm_num
  rw [hlhs, hu₁, hu₂]
  norm_num

end Counterexamples

end

end Papers.arxiv_2507_16529
