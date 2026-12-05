module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11773.SpectralLikelihood
public import Papers.arxiv_2501_11773.ReluEquivalence

/-!
# Optimal Feature Gram Matrix Characterization and Uniqueness

This module formalizes the unconstrained optimal feature Gram matrix characterization and its
uniqueness (Section 4 Eq. (10) and Appendix D Eq. (21)), together with the ReLU nonnegativity
obstruction (`main.tex` line 175), of Fisher and Marzouk (`arXiv:2501.11773v1`), *Can Bayesian
Neural Networks Make Confident Predictions?*:

* `optimalGramScaled` and `optimalFeatureGram`: defines
  `X_L^{*⊤} X_L^* = p (1 - γ² / (Yᵀ Y)) Y Yᵀ` (restoring the hidden-width scale factor `p`
  omitted in Eqs. (10) and (21)).
* `optimalFeatureGram_realizable`: constructs a rank-1 realizing feature matrix for `p > 0` and
  `Yᵀ Y ≥ γ²`.
* `logMarginalLikelihood_le_optimal`, `logMarginalLikelihood_eq_optimal_of_gram`, and
  `logMarginalLikelihood_eq_optimal_iff`: proves global optimality and exact uniqueness of
  `X_L^{*⊤} X_L^*` whenever `Yᵀ Y ≥ γ²`.
* `not_realizable_optimalFeatureGram_of_relu_of_neg_prod`: proves that no ReLU network can realize
  `optimalFeatureGram` when `Yᵀ Y > γ²` and `Y` has entries of opposite signs.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_11773

/-! ### Exact Unconstrained Global Maximizer and Uniqueness -/

/-- Unscaled optimal regularized feature Gram target `(1 - γ² / (Yᵀ Y)) Y Yᵀ ∈ ℝ^{n × n}`. -/
def optimalGramScaled {n : ℕ} (γ : ℝ) (Y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - γ ^ 2 / (Y ⬝ᵥ Y)) • Matrix.vecMulVec Y Y

theorem optimalGramScaled_def {n : ℕ} (γ : ℝ) (Y : Fin n → ℝ) :
    optimalGramScaled γ Y = (1 - γ ^ 2 / (Y ⬝ᵥ Y)) • Matrix.vecMulVec Y Y := (rfl)

/-- Corrected optimal unnormalized feature Gram matrix `X_L^{*⊤} X_L^* = p (1 - γ² / (Yᵀ Y)) Y Yᵀ`
for hidden width `p`. -/
def optimalFeatureGram {n : ℕ} (p : ℕ) (γ : ℝ) (Y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (p : ℝ) • optimalGramScaled γ Y

theorem optimalFeatureGram_def {n : ℕ} (p : ℕ) (γ : ℝ) (Y : Fin n → ℝ) :
    optimalFeatureGram p γ Y = (p : ℝ) • optimalGramScaled γ Y := (rfl)

private lemma one_sub_sq_div_dotProduct_nonneg {n : ℕ} (γ : ℝ) {Y : Fin n → ℝ}
    (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    0 ≤ 1 - γ ^ 2 / (Y ⬝ᵥ Y) := by
  rcases eq_or_lt_of_le (dotProduct_self_star_nonneg Y) with h0 | hpos
  · rw [star_trivial] at h0
    rw [← h0, div_zero, sub_zero]
    exact zero_le_one
  · rw [star_trivial] at hpos
    have hdiv : γ ^ 2 / (Y ⬝ᵥ Y) ≤ 1 := (div_le_one hpos).mpr hY
    linarith

/-- When `p > 0` and `Yᵀ Y ≥ γ²`, `optimalFeatureGram p γ Y` is realized as `X_L^{*⊤} X_L^*` by an
explicit rank-1 feature matrix `X_L^* ∈ ℝ^{p × n}`. -/
theorem optimalFeatureGram_realizable {n p : ℕ} (hp : 0 < p) (γ : ℝ) {Y : Fin n → ℝ}
    (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    ∃ X_star : Matrix (Fin p) (Fin n) ℝ, X_starᵀ * X_star = optimalFeatureGram p γ Y := by
  have hcoef_nonneg : 0 ≤ 1 - γ ^ 2 / (Y ⬝ᵥ Y) := one_sub_sq_div_dotProduct_nonneg γ hY
  let c := Real.sqrt ((p : ℝ) * (1 - γ ^ 2 / (Y ⬝ᵥ Y)))
  refine ⟨Matrix.of fun r i => if r = ⟨0, hp⟩ then c * Y i else 0, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, optimalFeatureGram_def,
    optimalGramScaled_def, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨0, hp⟩]
  · simp only [↓reduceIte]
    have hcsq : c ^ 2 = (p : ℝ) * (1 - γ ^ 2 / (Y ⬝ᵥ Y)) :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg p) hcoef_nonneg)
    calc
      (c * Y i) * (c * Y j) = c ^ 2 * (Y i * Y j) := by ring
      _ = (p : ℝ) * ((1 - γ ^ 2 / (Y ⬝ᵥ Y)) * (Y i * Y j)) := by rw [hcsq]; ring
  · intro r _ hr
    simp [hr]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Exact optimal log marginal likelihood value achieved at `optimalFeatureGram p γ Y` when
`γ > 0` and `Yᵀ Y ≥ γ²`. -/
def optimalLogMarginalLikelihoodValue (n : ℕ) (γ YnormSq : ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    ((n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ) * Real.log (γ ^ 2) +
      (Real.log (YnormSq / γ ^ 2) + 1))

theorem optimalLogMarginalLikelihoodValue_def (n : ℕ) (γ YnormSq : ℝ) :
    optimalLogMarginalLikelihoodValue n γ YnormSq =
      -(1 / 2 : ℝ) *
        ((n : ℝ) * Real.log (2 * Real.pi) + (n : ℝ) * Real.log (γ ^ 2) +
          (Real.log (YnormSq / γ ^ 2) + 1)) := (rfl)

private lemma isHermitian_spectral_real {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hS.eigenvalues *
      (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hS.spectral_theorem

private lemma eigenvectorUnitary_transpose_mulVec_apply {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (Y : Fin n → ℝ) (k : Fin n) :
    ((hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ Y) k =
      ⇑(hS.eigenvectorBasis k) ⬝ᵥ Y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

private lemma logMarginalLikelihood_eq_spectral_scalarSpecObj {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    let hS := (scaledFeatureGram_posSemidef p X_L).isHermitian
    logMarginalLikelihood p γ X_L Y =
      -(1 / 2 : ℝ) *
        ((n : ℝ) * Real.log (2 * Real.pi) +
          ∑ k : Fin n,
            scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k)) := by
  intro hS
  rw [logMarginalLikelihood_eq_spectral p hγ X_L Y]
  congr 1
  simp only [scalarSpecObj_def, ← add_assoc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Global upper bound on `logMarginalLikelihood p γ X_L Y` for all `X_L ∈ ℝ^{p × n}` when
`γ > 0` and `Yᵀ Y ≥ γ²`. -/
theorem logMarginalLikelihood_le_optimal {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) {Y : Fin n → ℝ} (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    logMarginalLikelihood p γ X_L Y ≤ optimalLogMarginalLikelihoodValue n γ (Y ⬝ᵥ Y) := by
  have hpos := scaledFeatureGram_posSemidef p X_L
  let hS := hpos.isHermitian
  have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
  rw [logMarginalLikelihood_eq_spectral_scalarSpecObj p hγ.ne' X_L Y,
    optimalLogMarginalLikelihoodValue_def]
  let v : Fin n → ℝ := fun k => (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / γ ^ 2
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k => div_nonneg (sq_nonneg _) hg.le
  have hv_sum : ∑ k : Fin n, v k = (Y ⬝ᵥ Y) / γ ^ 2 := by
    simp only [v, ← Finset.sum_div, parseval_eigenvectorBasis hS Y]
  have hV : 1 ≤ (Y ⬝ᵥ Y) / γ ^ 2 := (one_le_div hg).mpr hY
  have hstep1 : ∑ k : Fin n, (Real.log (γ ^ 2) + profileG (v k)) ≤
      ∑ k : Fin n, scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) :=
    Finset.sum_le_sum fun k _ =>
      log_gamma_sq_add_profileG_le_scalarSpecObj hγ (hpos.eigenvalues_nonneg k)
  have hstep2 : Real.log ((Y ⬝ᵥ Y) / γ ^ 2) + 1 ≤ ∑ k : Fin n, profileG (v k) :=
    log_add_one_le_sum_profileG hv_nonneg hV hv_sum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hstep1
  linarith

/-- Any `X_L ∈ ℝ^{p × n}` whose Gram matrix equals `optimalFeatureGram p γ Y` achieves the exact
global maximum `optimalLogMarginalLikelihoodValue n γ (Yᵀ Y)` when `p > 0`, `γ > 0`, and
`Yᵀ Y ≥ γ²`. -/
theorem logMarginalLikelihood_eq_optimal_of_gram {n p : ℕ} (hp : 0 < p) {γ : ℝ} (hγ : 0 < γ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) {Y : Fin n → ℝ} (hY : γ ^ 2 ≤ Y ⬝ᵥ Y)
    (hgram : X_Lᵀ * X_L = optimalFeatureGram p γ Y) :
    logMarginalLikelihood p γ X_L Y = optimalLogMarginalLikelihoodValue n γ (Y ⬝ᵥ Y) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
  have hY_pos : 0 < Y ⬝ᵥ Y := lt_of_lt_of_le hg hY
  have hS_eq : scaledFeatureGram p X_L = optimalGramScaled γ Y := by
    rw [scaledFeatureGram_def, hgram, optimalFeatureGram_def, smul_smul,
      inv_mul_cancel₀ hp_pos.ne', one_smul]
  have hpos := scaledFeatureGram_posSemidef p X_L
  let hS := hpos.isHermitian
  rw [logMarginalLikelihood_eq_spectral_scalarSpecObj p hγ.ne' X_L Y,
    optimalLogMarginalLikelihoodValue_def]
  have hmain :
      ∑ k : Fin n, scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) =
        (n : ℝ) * Real.log (γ ^ 2) + (Real.log ((Y ⬝ᵥ Y) / γ ^ 2) + 1) := by
    rcases eq_or_lt_of_le hY with hY_eq | hY_lt
    · have hS_zero : scaledFeatureGram p X_L = 0 := by
        rw [hS_eq, optimalGramScaled_def, ← hY_eq, div_self hg.ne', sub_self, zero_smul]
      have heig_zero : hS.eigenvalues = 0 := hS.eigenvalues_eq_zero_iff.mpr hS_zero
      have hterm : ∀ k : Fin n,
          scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) =
            Real.log (γ ^ 2) + (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / γ ^ 2 := by
        intro k
        rw [scalarSpecObj_def, congr_fun heig_zero k, Pi.zero_apply, zero_add]
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
        parseval_eigenvectorBasis hS Y, ← hY_eq, div_self hg.ne', Real.log_one, zero_add]
    · set α := Y ⬝ᵥ Y - γ ^ 2
      have hα_pos : 0 < α := sub_pos.mpr hY_lt
      have hcoef : 1 - γ ^ 2 / (Y ⬝ᵥ Y) = α / (Y ⬝ᵥ Y) := by
        dsimp [α]
        field_simp [hY_pos.ne']
      have htrace_S : (scaledFeatureGram p X_L).trace = α := by
        rw [hS_eq, optimalGramScaled_def, hcoef, Matrix.trace_smul, Matrix.trace_vecMulVec,
          smul_eq_mul, div_mul_cancel₀ _ hY_pos.ne']
      have hsum_eig : ∑ k : Fin n, hS.eigenvalues k = α := by
        simpa using hS.trace_eq_sum_eigenvalues.symm.trans htrace_S
      have hS_mul_Y : (scaledFeatureGram p X_L) *ᵥ Y = α • Y := by
        rw [hS_eq, optimalGramScaled_def, hcoef]
        ext i
        simp only [Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
          smul_eq_mul, Pi.smul_apply]
        calc
          ∑ j : Fin n, α / (Y ⬝ᵥ Y) * (Y i * Y j) * Y j
              = α / (Y ⬝ᵥ Y) * Y i * ∑ j : Fin n, Y j * Y j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          _ = α * Y i := by
            change α / (Y ⬝ᵥ Y) * Y i * (Y ⬝ᵥ Y) = α * Y i
            rw [mul_right_comm, div_mul_cancel₀ _ hY_pos.ne']
      let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
      have hspec : scaledFeatureGram p X_L = U * Matrix.diagonal hS.eigenvalues * Uᵀ :=
        isHermitian_spectral_real hS
      have hquad_S : ∑ k : Fin n, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 * hS.eigenvalues k =
          α * (Y ⬝ᵥ Y) := by
        have h1 : Y ⬝ᵥ ((scaledFeatureGram p X_L) *ᵥ Y) = α * (Y ⬝ᵥ Y) := by
          rw [hS_mul_Y, dotProduct_smul, smul_eq_mul]
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose] at h1
        simp only [dotProduct, Matrix.mulVec_diagonal,
          eigenvectorUnitary_transpose_mulVec_apply, U] at h1
        calc
          ∑ k : Fin n, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 * hS.eigenvalues k
              = ∑ k : Fin n,
                  (∑ x : Fin n, (hS.eigenvectorBasis k).ofLp x * Y x) *
                    (hS.eigenvalues k * ∑ x : Fin n, (hS.eigenvectorBasis k).ofLp x * Y x) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [dotProduct]
            ring
          _ = α * ∑ i : Fin n, Y i * Y i := h1
          _ = α * (Y ⬝ᵥ Y) := rfl
      have hzero_sum :
          ∑ k : Fin n, hS.eigenvalues k * (Y ⬝ᵥ Y - (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) = 0 := by
        have hexp : ∑ k : Fin n,
            hS.eigenvalues k * (Y ⬝ᵥ Y - (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) =
            (∑ k : Fin n, hS.eigenvalues k) * (Y ⬝ᵥ Y) -
              ∑ k : Fin n, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 * hS.eigenvalues k := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hexp, hsum_eig, hquad_S, sub_self]
      have hterm_nonneg : ∀ k : Fin n,
          0 ≤ hS.eigenvalues k * (Y ⬝ᵥ Y - (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) := by
        intro k
        refine mul_nonneg (hpos.eigenvalues_nonneg k) ?_
        have hpar := parseval_eigenvectorBasis hS Y
        have hle : (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 ≤
            ∑ i : Fin n, (⇑(hS.eigenvectorBasis i) ⬝ᵥ Y) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin n => (⇑(hS.eigenvectorBasis i) ⬝ᵥ Y) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ k)
        linarith
      have hterm_zero : ∀ k : Fin n,
          hS.eigenvalues k * (Y ⬝ᵥ Y - (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) = 0 :=
        fun k => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nonneg i)).mp hzero_sum k
          (Finset.mem_univ k)
      obtain ⟨k₀, _, hk₀_pos⟩ : ∃ k ∈ Finset.univ, 0 < hS.eigenvalues k := by
        by_contra h_all
        push Not at h_all
        have hsum0 : ∑ k : Fin n, hS.eigenvalues k = 0 :=
          Finset.sum_eq_zero fun k hk => le_antisymm (h_all k hk) (hpos.eigenvalues_nonneg k)
        linarith
      have hq₀ : (⇑(hS.eigenvectorBasis k₀) ⬝ᵥ Y) ^ 2 = Y ⬝ᵥ Y := by
        have h0 := mul_eq_zero.mp (hterm_zero k₀)
        rcases h0 with h1 | h2
        · linarith
        · linarith
      have hq_other : ∀ k ≠ k₀, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 = 0 := by
        have hpar := parseval_eigenvectorBasis hS Y
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hq₀] at hpar
        have herase0 : ∑ k ∈ Finset.univ.erase k₀, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 = 0 := by
          linarith
        intro k hne
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp herase0 k
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      have heig_other : ∀ k ≠ k₀, hS.eigenvalues k = 0 := by
        intro k hne
        have h0 := mul_eq_zero.mp (hterm_zero k)
        rcases h0 with h1 | h2
        · exact h1
        · rw [hq_other k hne, sub_zero] at h2
          linarith
      have heig₀ : hS.eigenvalues k₀ = α := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at hsum_eig
        have herase0 : ∑ k ∈ Finset.univ.erase k₀, hS.eigenvalues k = 0 :=
          Finset.sum_eq_zero fun k hk => heig_other k (Finset.ne_of_mem_erase hk)
        linarith
      have hk₀_term :
          scalarSpecObj γ ((⇑(hS.eigenvectorBasis k₀) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k₀) =
            Real.log (γ ^ 2) + (Real.log ((Y ⬝ᵥ Y) / γ ^ 2) + 1) := by
        rw [scalarSpecObj_def, hq₀, heig₀]
        have hsum_d : α + γ ^ 2 = Y ⬝ᵥ Y := by dsimp [α]; ring
        rw [hsum_d, div_self hY_pos.ne', Real.log_div hY_pos.ne' hg.ne']
        ring
      have herase_term :
          ∑ k ∈ Finset.univ.erase k₀,
            scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) =
            ((n : ℝ) - 1) * Real.log (γ ^ 2) := by
        have hcongr : ∀ k ∈ Finset.univ.erase k₀,
            scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) =
              Real.log (γ ^ 2) := by
          intro k hk
          have hne := Finset.ne_of_mem_erase hk
          rw [scalarSpecObj_def, hq_other k hne, heig_other k hne, zero_add, zero_div, add_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ k₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos k₀)]
        simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀_term, herase_term]
      ring
  rw [hmain]
  ring

private lemma unitary_mul_transpose_self_aux {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
  Unitary.coe_mul_star_self U

/-- Uniqueness of the optimal feature Gram matrix: for `p > 0`, `γ > 0`, and `Yᵀ Y ≥ γ²`,
`X_L` maximizes `logMarginalLikelihood p γ X_L Y` if and only if
`X_Lᵀ X_L = optimalFeatureGram p γ Y`. -/
theorem logMarginalLikelihood_eq_optimal_iff {n p : ℕ} (hp : 0 < p) {γ : ℝ} (hγ : 0 < γ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) {Y : Fin n → ℝ} (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    logMarginalLikelihood p γ X_L Y = optimalLogMarginalLikelihoodValue n γ (Y ⬝ᵥ Y) ↔
      X_Lᵀ * X_L = optimalFeatureGram p γ Y := by
  refine ⟨fun heq => ?_, logMarginalLikelihood_eq_optimal_of_gram hp hγ X_L hY⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
  have hY_pos : 0 < Y ⬝ᵥ Y := lt_of_lt_of_le hg hY
  have hpos := scaledFeatureGram_posSemidef p X_L
  let hS := hpos.isHermitian
  rw [logMarginalLikelihood_eq_spectral_scalarSpecObj p hγ.ne' X_L Y,
    optimalLogMarginalLikelihoodValue_def] at heq
  let v : Fin n → ℝ := fun k => (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / γ ^ 2
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k => div_nonneg (sq_nonneg _) hg.le
  have hv_sum : ∑ k : Fin n, v k = (Y ⬝ᵥ Y) / γ ^ 2 := by
    simp only [v, ← Finset.sum_div, parseval_eigenvectorBasis hS Y]
  have hV : 1 ≤ (Y ⬝ᵥ Y) / γ ^ 2 := (one_le_div hg).mpr hY
  have hstep1 : ∑ k : Fin n, (Real.log (γ ^ 2) + profileG (v k)) ≤
      ∑ k : Fin n, scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) :=
    Finset.sum_le_sum fun k _ =>
      log_gamma_sq_add_profileG_le_scalarSpecObj hγ (hpos.eigenvalues_nonneg k)
  have hstep2 : Real.log ((Y ⬝ᵥ Y) / γ ^ 2) + 1 ≤ ∑ k : Fin n, profileG (v k) :=
    log_add_one_le_sum_profileG hv_nonneg hV hv_sum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hstep1
  have hstep1_eq :
      ∑ k : Fin n, scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) =
        ∑ k : Fin n, (Real.log (γ ^ 2) + profileG (v k)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hstep2_eq : ∑ k : Fin n, profileG (v k) = Real.log ((Y ⬝ᵥ Y) / γ ^ 2) + 1 := by
    linarith
  have heig_eq : ∀ k : Fin n,
      hS.eigenvalues k = max ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 - γ ^ 2) 0 := by
    intro k
    have hterm_eq :
        scalarSpecObj γ ((⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2) (hS.eigenvalues k) =
          Real.log (γ ^ 2) + profileG (v k) :=
      ((Finset.sum_eq_sum_iff_of_le (fun i _ =>
        log_gamma_sq_add_profileG_le_scalarSpecObj hγ
          (hpos.eigenvalues_nonneg i))).mp hstep1_eq.symm k (Finset.mem_univ k)).symm
    exact (log_gamma_sq_add_profileG_eq_scalarSpecObj_iff hγ
      (hpos.eigenvalues_nonneg k)).mp hterm_eq
  suffices hS_target : scaledFeatureGram p X_L = optimalGramScaled γ Y by
    rw [scaledFeatureGram_def] at hS_target
    rw [optimalFeatureGram_def, ← hS_target, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
  rcases eq_or_lt_of_le hY with hY_eq | hY_lt
  · have hV_one : (Y ⬝ᵥ Y) / γ ^ 2 = 1 := by rw [← hY_eq, div_self hg.ne']
    have heig_zero : hS.eigenvalues = 0 := by
      ext k
      have hvk_le : v k ≤ 1 := by
        rw [← hV_one, ← hv_sum]
        exact Finset.single_le_sum (fun i _ => hv_nonneg i) (Finset.mem_univ k)
      have hq_le : (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 ≤ γ ^ 2 := (div_le_one hg).mp hvk_le
      rw [heig_eq k, max_eq_right (sub_nonpos.mpr hq_le), Pi.zero_apply]
    rw [hS.eigenvalues_eq_zero_iff.mp heig_zero, optimalGramScaled_def, ← hY_eq,
      div_self hg.ne', sub_self, zero_smul]
  · have hV_gt : 1 < (Y ⬝ᵥ Y) / γ ^ 2 := (one_lt_div hg).mpr hY_lt
    obtain ⟨k₀, hk₀_v, hother_v⟩ :=
      (sum_profileG_eq_iff_of_one_lt hv_nonneg hV_gt hv_sum).mp hstep2_eq
    have hq₀_sq : (⇑(hS.eigenvectorBasis k₀) ⬝ᵥ Y) ^ 2 = Y ⬝ᵥ Y :=
      (div_left_inj₀ hg.ne').mp hk₀_v
    have hq_other : ∀ k ≠ k₀, ⇑(hS.eigenvectorBasis k) ⬝ᵥ Y = 0 := by
      intro k hne
      have hv0 : v k = 0 := hother_v k hne
      have hsq0 : (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hv0).resolve_right hg.ne'
      exact sq_eq_zero_iff.mp hsq0
    have heig₀ : hS.eigenvalues k₀ = Y ⬝ᵥ Y - γ ^ 2 := by
      rw [heig_eq k₀, hq₀_sq, max_eq_left (sub_nonneg.mpr hY)]
    have heig_other : ∀ k ≠ k₀, hS.eigenvalues k = 0 := by
      intro k hne
      rw [heig_eq k, hq_other k hne, sq, zero_mul, max_eq_right (by linarith)]
    let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
    have hspec : scaledFeatureGram p X_L = U * Matrix.diagonal hS.eigenvalues * Uᵀ :=
      isHermitian_spectral_real hS
    have hY_recon : Y = (⇑(hS.eigenvectorBasis k₀) ⬝ᵥ Y) • ⇑(hS.eigenvectorBasis k₀) := by
      have h1 : Y = U *ᵥ (Uᵀ *ᵥ Y) := by
        rw [Matrix.mulVec_mulVec, unitary_mul_transpose_self_aux, Matrix.one_mulVec]
      ext i
      have hi := congr_fun h1 i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_apply, smul_eq_mul, U] at hi ⊢
      rw [Finset.sum_eq_single k₀] at hi
      · rw [hi, mul_comm]
      · intro k _ hne
        change (hS.eigenvectorBasis k).ofLp i * (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) = 0
        rw [hq_other k hne, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hvec : Matrix.vecMulVec Y Y =
        (Y ⬝ᵥ Y) • Matrix.vecMulVec ⇑(hS.eigenvectorBasis k₀) ⇑(hS.eigenvectorBasis k₀) := by
      ext i j
      conv_lhs => rw [hY_recon]
      simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
      calc
        ((⇑(hS.eigenvectorBasis k₀) ⬝ᵥ Y) * (hS.eigenvectorBasis k₀) i) *
            ((⇑(hS.eigenvectorBasis k₀) ⬝ᵥ Y) * (hS.eigenvectorBasis k₀) j)
            = (⇑(hS.eigenvectorBasis k₀) ⬝ᵥ Y) ^ 2 *
                ((hS.eigenvectorBasis k₀) i * (hS.eigenvectorBasis k₀) j) := by ring
        _ = (Y ⬝ᵥ Y) * ((hS.eigenvectorBasis k₀) i * (hS.eigenvectorBasis k₀) j) := by
          rw [hq₀_sq]
    have hS_rank1 : scaledFeatureGram p X_L =
        (Y ⬝ᵥ Y - γ ^ 2) •
          Matrix.vecMulVec ⇑(hS.eigenvectorBasis k₀) ⇑(hS.eigenvectorBasis k₀) := by
      conv_lhs => rw [hspec]
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, U]
      have hinner : ∀ k : Fin n,
          (∑ m : Fin n, (hS.eigenvectorBasis m).ofLp i *
              (if m = k then hS.eigenvalues m else 0)) *
            (hS.eigenvectorBasis k).ofLp j =
          hS.eigenvalues k * (hS.eigenvectorBasis k).ofLp i * (hS.eigenvectorBasis k).ofLp j := by
        intro k
        rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro m _ hm
          simp [hm]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      simp_rw [hinner]
      rw [Finset.sum_eq_single k₀]
      · rw [heig₀]
        ring
      · intro k _ hne
        rw [heig_other k hne]
        ring
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hS_rank1, optimalGramScaled_def, hvec, smul_smul]
    congr 1
    field_simp [hY_pos.ne']

/-- Pointwise relaxation upper bound comparing any interior parameter realization `Θ` directly to
the exact unconstrained optimal log marginal likelihood value. -/
theorem scaledLogMarginalLikelihood_forwardBatch_le_optimal {L n : ℕ} (hn : 0 < n)
    (arch : BNNArchitecture L) (params : InteriorParams arch) {γ : ℝ} (hγ : 0 < γ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) {Y : Fin n → ℝ} (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    scaledLogMarginalLikelihood (arch.d (Fin.last L)) γ (forwardBatch arch params X₁) Y ≤
      (n : ℝ)⁻¹ * optimalLogMarginalLikelihoodValue n γ (Y ⬝ᵥ Y) := by
  rw [scaledLogMarginalLikelihood_def]
  exact mul_le_mul_of_nonneg_left
    (logMarginalLikelihood_le_optimal _ hγ _ hY)
    (inv_pos.mpr (Nat.cast_pos.mpr hn)).le

/-- ReLU nonnegativity obstruction: if `Yᵀ Y > γ²` and `Y` has two entries of opposite signs,
no ReLU network of positive depth and positive output width can realize `optimalFeatureGram`. -/
theorem not_realizable_optimalFeatureGram_of_relu_of_neg_prod {L n : ℕ} (hL : 0 < L)
    (arch : BNNArchitecture L) (hrelu : arch.σ = NeuralNetwork.relu) (hp : 0 < arch.d (Fin.last L))
    {γ : ℝ} (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) {Y : Fin n → ℝ}
    (hY : γ ^ 2 < Y ⬝ᵥ Y) (hneg : ∃ i j : Fin n, Y i * Y j < 0) :
    ¬ ∃ params : InteriorParams arch,
      (forwardBatch arch params X₁)ᵀ * (forwardBatch arch params X₁) =
        optimalFeatureGram (arch.d (Fin.last L)) γ Y := by
  rintro ⟨params, hgram⟩
  obtain ⟨i, j, hij⟩ := hneg
  have hnonneg := transpose_mul_self_forwardBatch_nonneg_of_relu hL arch hrelu params X₁ i j
  rw [hgram, optimalFeatureGram_def, optimalGramScaled_def, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, smul_eq_mul] at hnonneg
  have hp_pos : (0 : ℝ) < (arch.d (Fin.last L) : ℝ) := Nat.cast_pos.mpr hp
  have hY_pos : 0 < Y ⬝ᵥ Y := lt_of_le_of_lt (sq_nonneg γ) hY
  have hcoef : 0 < 1 - γ ^ 2 / (Y ⬝ᵥ Y) := sub_pos.mpr ((div_lt_one hY_pos).mpr hY)
  have hprod_neg : (arch.d (Fin.last L) : ℝ) * ((1 - γ ^ 2 / (Y ⬝ᵥ Y)) * (Y i * Y j)) < 0 :=
    mul_neg_of_pos_of_neg hp_pos (mul_neg_of_pos_of_neg hcoef hij)
  linarith

end Papers.arxiv_2501_11773
