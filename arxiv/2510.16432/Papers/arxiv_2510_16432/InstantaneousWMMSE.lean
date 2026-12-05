module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Ahmet Hasim Gokceoglu, Li
   Wang, Gunnar Peters, Hyundong Shin, Hien Quoc Ngo, "Cluster-wise processing in
   fronthaul-aware cell-free massive MIMO systems", arXiv:2510.16432 (v1),
   https://arxiv.org/abs/2510.16432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16432.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2510_16432.SystemModel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Instantaneous CSI-Based Cluster-Wise Sum Pseudo-SE Maximization

Formalizes Section III (`Final_Submission.tex` lines 472–835) of Zahra Mobini, Ahmet Hasim
Gokceoglu, Li Wang, Gunnar Peters, Hyundong Shin, and Hien Quoc Ngo, "Cluster-wise processing in
fronthaul-aware cell-free massive MIMO systems", `arXiv:2510.16432v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16432.sinr`, `actualSE`, `slinr`, `pseudoSE`, `slinrQBar`, `pseudoSEQBar`:
  Instantaneous SINR, cluster-wise SLINR, and pseudo-SE metrics, plus centralization and
  cluster-local invariance theorems (`slinr_centralizedPartition_eq_sinr`,
  `slinr_eq_of_eqOn_cluster`).
* `Papers.arxiv_2510_16432.qBarOf`, `l0Indicator`, `IsFeasibleProb19`, `IsFeasibleProb25`,
  `prob19_to_prob25`, `prob25_to_prob19`, `prob19_prob25_sSup_eq`: Exact equivalence of the
  mixed-integer and `\bar{\mathbf{q}}` formulations.
* `Papers.arxiv_2510_16432.reweightedWeight`, `log_norm_sq_majorize`: Reweighted `\ell_1`
  weights and concave tangent majorization.
* `Papers.arxiv_2510_16432.pseudoMse`, `expected_pseudoMse_eq`, `wmmseObj`, `uOpt`, `rhoOpt`,
  `proposition1_wmmse_equiv`, `proposition1_global_opt_iff`: WMMSE equivalence (Proposition 1)
  and closed-form updates.
* `Papers.arxiv_2510_16432.qcqpObj`, `convexOn_qcqpObj`, `convex_weightedFronthaul_set`,
  `algorithm1_bcd_monotone`: QCQP convexity and Algorithm 1 BCD monotonicity.
* `Papers.arxiv_2510_16432.erratum_literal_mse_nonreal`, `erratum_literal_uOpt_increases_mse`,
  `erratum_literal_qcqp_scalar_mismatch`: Section III counterexamples.

## Source correspondence

* Subsections III-A–C (`Final_Submission.tex` lines 472–835).

## Formalization Notes

* Eq. (33) writes complex square `u_k^2` instead of `|u_k|^2` and mixes row/column
  conjugation conventions with Eq. (34); Eq. (36a) writes
  scalar `g_{s,j}^H g_{s,j}` instead of the outer product `g_{s,j} g_{s,j}^H`. See
  `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2510_16432
open MeasureTheory Complex
open scoped BigOperators InnerProductSpace

private lemma sum_sq_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : 0 ≤ ∑ i ∈ s, f i ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Instantaneous SINR, cluster-wise SLINR, and pseudo-SE -/

section Metrics
variable {M K S L : ℕ}
section
variable (a η : Fin M → Fin K → ℝ) (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
/-- Instantaneous signal-to-interference-plus-noise ratio for user `k`. -/
noncomputable def sinr (σ2 : ℝ) (k : Fin K) : ℝ :=
  ‖∑ m : Fin M, ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * ⟪g m k, q m k⟫_ℂ‖ ^ 2 /
    ((∑ k' ∈ Finset.univ.erase k, ‖∑ m : Fin M,
      ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k, q m k'⟫_ℂ‖ ^ 2) + σ2)
theorem sinr_def (σ2 : ℝ) (k : Fin K) : sinr a η g q σ2 k =
    ‖∑ m : Fin M, ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * ⟪g m k, q m k⟫_ℂ‖ ^ 2 /
    ((∑ k' ∈ Finset.univ.erase k, ‖∑ m : Fin M,
      ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k, q m k'⟫_ℂ‖ ^ 2) + σ2) := by rw [sinr]
/-- Instantaneous achievable spectral efficiency `\log_2(1 + \mathrm{SINR}_k)`. -/
noncomputable def actualSE (σ2 : ℝ) (k : Fin K) : ℝ := Real.logb 2 (1 + sinr a η g q σ2 k)
theorem actualSE_def (σ2 : ℝ) (k : Fin K) :
    actualSE a η g q σ2 k = Real.logb 2 (1 + sinr a η g q σ2 k) := by rw [actualSE]
end

section
variable (P : ClusterPartition M K S) (s : Fin S) (t : Fin K → ℝ)
variable (a η : Fin M → Fin K → ℝ) (g q qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
/-- Desired signal strength within processing cluster `s` for user `k`. -/
noncomputable def desiredStrength (k : Fin K) : ℝ :=
  ‖∑ m ∈ P.cluster s, ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * ⟪g m k, q m k⟫_ℂ‖ ^ 2
theorem desiredStrength_def (k : Fin K) : desiredStrength P s a η g q k = ‖∑ m ∈ P.cluster s,
    ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * ⟪g m k, q m k⟫_ℂ‖ ^ 2 := by rw [desiredStrength]
/-- Intra-cluster interference power experienced by user `k` from cluster `s`. -/
noncomputable def intraClusterInterf (k : Fin K) : ℝ := ∑ k' ∈ (P.usersIn s).erase k,
  ‖∑ m ∈ P.cluster s, ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k, q m k'⟫_ℂ‖ ^ 2
theorem intraClusterInterf_def (k : Fin K) : intraClusterInterf P s a η g q k =
    ∑ k' ∈ (P.usersIn s).erase k, ‖∑ m ∈ P.cluster s, ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) *
      ⟪g m k, q m k'⟫_ℂ‖ ^ 2 := by rw [intraClusterInterf]
/-- Inter-cluster leakage interference caused by cluster `s` serving user `k`. -/
noncomputable def leakageInterf (k : Fin K) : ℝ := ∑ k' ∈ P.usersOut s, ‖∑ m ∈ P.cluster s,
  (Real.sqrt (t k') : ℂ) * ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * ⟪g m k', q m k⟫_ℂ‖ ^ 2
theorem leakageInterf_def (k : Fin K) : leakageInterf P s t a η g q k = ∑ k' ∈ P.usersOut s,
    ‖∑ m ∈ P.cluster s, (Real.sqrt (t k') : ℂ) * ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) *
      ⟪g m k', q m k⟫_ℂ‖ ^ 2 := by rw [leakageInterf]
/-- Cluster-wise hybrid SLINR for user `k` in processing cluster `s`. -/
noncomputable def slinr (σ2 : ℝ) (k : Fin K) : ℝ := desiredStrength P s a η g q k /
  (intraClusterInterf P s a η g q k + leakageInterf P s t a η g q k + σ2)
theorem slinr_def (σ2 : ℝ) (k : Fin K) : slinr P s t a η g q σ2 k = desiredStrength P s a η g q k
    / (intraClusterInterf P s a η g q k + leakageInterf P s t a η g q k + σ2) := by rw [slinr]
/-- Cluster-wise pseudo-spectral efficiency `\log_2(1 + \mathrm{SLINR}_k)`. -/
noncomputable def pseudoSE (σ2 : ℝ) (k : Fin K) : ℝ := Real.logb 2 (1 + slinr P s t a η g q σ2 k)
theorem pseudoSE_def (σ2 : ℝ) (k : Fin K) :
    pseudoSE P s t a η g q σ2 k = Real.logb 2 (1 + slinr P s t a η g q σ2 k) := by rw [pseudoSE]
/-- Desired signal strength parameterized by `\bar{\mathbf{q}}_{mk}`. -/
noncomputable def desiredStrengthQBar (k : Fin K) : ℝ :=
  ‖∑ m ∈ P.cluster s, ⟪g m k, qBar m k⟫_ℂ‖ ^ 2
theorem desiredStrengthQBar_def (k : Fin K) : desiredStrengthQBar P s g qBar k =
    ‖∑ m ∈ P.cluster s, ⟪g m k, qBar m k⟫_ℂ‖ ^ 2 := by rw [desiredStrengthQBar]
/-- Intra-cluster interference parameterized by `\bar{\mathbf{q}}_{mk}`. -/
noncomputable def intraClusterInterfQBar (k : Fin K) : ℝ :=
  ∑ k' ∈ (P.usersIn s).erase k, ‖∑ m ∈ P.cluster s, ⟪g m k, qBar m k'⟫_ℂ‖ ^ 2
theorem intraClusterInterfQBar_def (k : Fin K) : intraClusterInterfQBar P s g qBar k = ∑ k' ∈
    (P.usersIn s).erase k, ‖∑ m ∈ P.cluster s, ⟪g m k, qBar m k'⟫_ℂ‖ ^ 2 := by
  rw [intraClusterInterfQBar]
/-- Inter-cluster leakage interference parameterized by `\bar{\mathbf{q}}_{mk}`. -/
noncomputable def leakageInterfQBar (k : Fin K) : ℝ := ∑ k' ∈ P.usersOut s,
  ‖∑ m ∈ P.cluster s, (Real.sqrt (t k') : ℂ) * ⟪g m k', qBar m k⟫_ℂ‖ ^ 2
theorem leakageInterfQBar_def (k : Fin K) : leakageInterfQBar P s t g qBar k = ∑ k' ∈
    P.usersOut s, ‖∑ m ∈ P.cluster s, (Real.sqrt (t k') : ℂ) * ⟪g m k', qBar m k⟫_ℂ‖ ^ 2 := by
  rw [leakageInterfQBar]
/-- Cluster-wise SLINR parameterized by `\bar{\mathbf{q}}_{mk}`. -/
noncomputable def slinrQBar (σ2 : ℝ) (k : Fin K) : ℝ := desiredStrengthQBar P s g qBar k /
  (intraClusterInterfQBar P s g qBar k + leakageInterfQBar P s t g qBar k + σ2)
theorem slinrQBar_def (σ2 : ℝ) (k : Fin K) : slinrQBar P s t g qBar σ2 k = desiredStrengthQBar P s
    g qBar k / (intraClusterInterfQBar P s g qBar k + leakageInterfQBar P s t g qBar k + σ2) := by
  rw [slinrQBar]
/-- Cluster-wise pseudo-SE parameterized by `\bar{\mathbf{q}}_{mk}`. -/
noncomputable def pseudoSEQBar (σ2 : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + slinrQBar P s t g qBar σ2 k)
theorem pseudoSEQBar_def (σ2 : ℝ) (k : Fin K) : pseudoSEQBar P s t g qBar σ2 k =
    Real.logb 2 (1 + slinrQBar P s t g qBar σ2 k) := by rw [pseudoSEQBar]
private lemma slinrDenom_ge (σ2 : ℝ) (k : Fin K) :
    σ2 ≤ intraClusterInterfQBar P s g qBar k + leakageInterfQBar P s t g qBar k + σ2 := by
  rw [intraClusterInterfQBar_def, leakageInterfQBar_def]
  exact le_add_of_nonneg_left (add_nonneg (sum_sq_nonneg _ _) (sum_sq_nonneg _ _))
theorem slinr_nonneg {σ2 : ℝ} (hσ : 0 ≤ σ2) (k : Fin K) : 0 ≤ slinr P s t a η g q σ2 k := by
  rw [slinr_def, desiredStrength_def, intraClusterInterf_def, leakageInterf_def]
  exact div_nonneg (sq_nonneg _)
    (add_nonneg (add_nonneg (sum_sq_nonneg _ _) (sum_sq_nonneg _ _)) hσ)
theorem pseudoSE_nonneg {σ2 : ℝ} (hσ : 0 ≤ σ2) (k : Fin K) : 0 ≤ pseudoSE P s t a η g q σ2 k :=
  pseudoSE_def .. ▸ Real.logb_nonneg one_lt_two (by linarith [slinr_nonneg P s t a η g q hσ k])
theorem slinrQBar_nonneg {σ2 : ℝ} (hσ : 0 ≤ σ2) (k : Fin K) :
    0 ≤ slinrQBar P s t g qBar σ2 k := by
  rw [slinrQBar_def, desiredStrengthQBar_def]
  exact div_nonneg (sq_nonneg _) (hσ.trans (slinrDenom_ge P s t g qBar σ2 k))
theorem pseudoSEQBar_nonneg {σ2 : ℝ} (hσ : 0 ≤ σ2) (k : Fin K) :
    0 ≤ pseudoSEQBar P s t g qBar σ2 k := pseudoSEQBar_def .. ▸
  Real.logb_nonneg one_lt_two (by linarith [slinrQBar_nonneg P s t g qBar hσ k])
end

/-- Post-processing modulation cap `\min(R_k, \log_2 M_{\mathrm{mo}})`. -/
noncomputable def postProcessRate (Rk Mmo : ℝ) : ℝ := min Rk (Real.logb 2 Mmo)
theorem postProcessRate_def (Rk Mmo : ℝ) :
    postProcessRate Rk Mmo = min Rk (Real.logb 2 Mmo) := by rw [postProcessRate]
theorem postProcessRate_le_logb (Rk Mmo : ℝ) : postProcessRate Rk Mmo ≤ Real.logb 2 Mmo :=
  postProcessRate_def .. ▸ min_le_right _ _
theorem postProcessRate_le_self (Rk Mmo : ℝ) : postProcessRate Rk Mmo ≤ Rk :=
  postProcessRate_def .. ▸ min_le_left _ _
/-- Under fully centralized operation (`S = 1`), cluster-wise SLINR equals global SINR. -/
theorem slinr_centralizedPartition_eq_sinr (s : Fin 1) (t : Fin K → ℝ) (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) (σ2 : ℝ) (k : Fin K) :
    slinr (centralizedPartition M K) s t a η g q σ2 k = sinr a η g q σ2 k := by
  rw [slinr_def, sinr_def, desiredStrength_def, intraClusterInterf_def, leakageInterf_def]
  simp [centralizedPartition_cluster, centralizedPartition_usersIn, centralizedPartition_usersOut]
/-- Under fully centralized operation (`S = 1`), cluster-wise pseudo-SE equals actual SE. -/
theorem pseudoSE_centralizedPartition_eq_actualSE (s : Fin 1) (t : Fin K → ℝ)
    (a η : Fin M → Fin K → ℝ) (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) (σ2 : ℝ)
    (k : Fin K) : pseudoSE (centralizedPartition M K) s t a η g q σ2 k = actualSE a η g q σ2 k :=
  by rw [pseudoSE_def, actualSE_def, slinr_centralizedPartition_eq_sinr]
/-- Cluster-local invariance: modifying `(a, η, q)` outside `P.cluster s × P.usersIn s` does not
alter `slinr` for any user `k ∈ P.usersIn s`. -/
theorem slinr_eq_of_eqOn_cluster (P : ClusterPartition M K S) (s : Fin S) (t : Fin K → ℝ)
    (a a' η η' : Fin M → Fin K → ℝ) (g q q' : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (σ2 : ℝ) {k : Fin K} (hk : k ∈ P.usersIn s)
    (ha : ∀ m ∈ P.cluster s, ∀ k' ∈ P.usersIn s, a m k' = a' m k')
    (hη : ∀ m ∈ P.cluster s, ∀ k' ∈ P.usersIn s, η m k' = η' m k')
    (hq : ∀ m ∈ P.cluster s, ∀ k' ∈ P.usersIn s, q m k' = q' m k') :
    slinr P s t a η g q σ2 k = slinr P s t a' η' g q' σ2 k := by
  have hEq (k') (hk' : k' ∈ P.usersIn s) (k'' : Fin K) : ∑ m ∈ P.cluster s,
      ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k'', q m k'⟫_ℂ = ∑ m ∈ P.cluster s,
      ((a' m k' * Real.sqrt (η' m k') : ℝ) : ℂ) * ⟪g m k'', q' m k'⟫_ℂ :=
    Finset.sum_congr rfl fun m hm ↦ by rw [ha m hm k' hk', hη m hm k' hk', hq m hm k' hk']
  rw [slinr_def, slinr_def, desiredStrength_def, desiredStrength_def, intraClusterInterf_def,
    intraClusterInterf_def, leakageInterf_def, leakageInterf_def, hEq k hk k]
  congr 1; refine congrArg (· + σ2) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k' hk' ↦ by rw [hEq k' (Finset.mem_erase.mp hk').2 k])
    (Finset.sum_congr rfl fun k' _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, hEq k hk k']))
end Metrics

/-! ### Exact equivalence between mixed-integer and `\bar{\mathbf{q}}` formulations -/

section ProbEquiv
variable {M K S L : ℕ}
/-- Effective scaled precoder `\bar{\mathbf{q}}_{mk} = a_{mk}\sqrt{\eta_{mk}}\mathbf{q}_{mk}`. -/
noncomputable def qBarOf (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (m : Fin M) (k : Fin K) : EuclideanSpace ℂ (Fin L) :=
  ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) • q m k
theorem qBarOf_def (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (m : Fin M) (k : Fin K) :
    qBarOf a η q m k = ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) • q m k := by rw [qBarOf]
@[simp] theorem qBarOf_apply (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K → EuclideanSpace ℂ
    (Fin L)) (m : Fin M) (k : Fin K) (ℓ : Fin L) : qBarOf a η q m k ℓ =
      ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * q m k ℓ := by rw [qBarOf_def]; rfl
/-- Scalar `\ell_0`-norm indicator returning `0` at `0` and `1` otherwise. -/
noncomputable def l0Indicator (x : ℝ) : ℝ := if x = 0 then 0 else 1
theorem l0Indicator_def (x : ℝ) : l0Indicator x = if x = 0 then 0 else 1 := by rw [l0Indicator]
@[simp] theorem l0Indicator_zero : l0Indicator 0 = 0 := by rw [l0Indicator_def]; simp
theorem l0Indicator_of_ne_zero {x : ℝ} (hx : x ≠ 0) : l0Indicator x = 1 := by
  rw [l0Indicator_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
theorem l0Indicator_le_one (x : ℝ) : l0Indicator x ≤ 1 := by
  rw [l0Indicator_def]; split_ifs <;> norm_num

section
variable (P : ClusterPartition M K S) (s : Fin S)
/-- Feasibility in the mixed-integer sum-pseudo-SE problem. -/
def IsFeasibleProb19 (Pmax Kmax : ℝ) (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K →
    EuclideanSpace ℂ (Fin L)) : Prop := IsBinaryAssociation a ∧ (∀ m ∈ P.cluster s, ∀ k ∈
  P.usersIn s, 0 ≤ η m k) ∧ (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, a m k ≤ Kmax) ∧
  (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, ‖qBarOf a η q m k‖ ^ 2 ≤ Pmax)
theorem isFeasibleProb19_iff (Pmax Kmax : ℝ) (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K →
    EuclideanSpace ℂ (Fin L)) : IsFeasibleProb19 P s Pmax Kmax a η q ↔ IsBinaryAssociation a ∧
      (∀ m ∈ P.cluster s, ∀ k ∈ P.usersIn s, 0 ≤ η m k) ∧ (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s,
        a m k ≤ Kmax) ∧ (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, ‖qBarOf a η q m k‖ ^ 2 ≤ Pmax) :=
  by rw [IsFeasibleProb19]
/-- Feasibility in the `\bar{\mathbf{q}}`-parameterized optimization problem. -/
def IsFeasibleProb25 (Pmax Kmax : ℝ) (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) : Prop :=
  (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, ‖qBar m k‖ ^ 2 ≤ Pmax) ∧
    (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, l0Indicator (‖qBar m k‖ ^ 2) ≤ Kmax)
theorem isFeasibleProb25_iff (Pmax Kmax : ℝ) (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) :
    IsFeasibleProb25 P s Pmax Kmax qBar ↔ (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s,
      ‖qBar m k‖ ^ 2 ≤ Pmax) ∧ (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s,
        l0Indicator (‖qBar m k‖ ^ 2) ≤ Kmax) := by rw [IsFeasibleProb25]

variable (t : Fin K → ℝ)
/-- Weighted sum pseudo-SE objective over cluster `s` in `(a, \eta, \mathbf{q})`. -/
noncomputable def weightedSumPseudoSE (a η : Fin M → Fin K → ℝ) (g q : Fin M → Fin K →
    EuclideanSpace ℂ (Fin L)) (σ2 : ℝ) (w : Fin K → ℝ) : ℝ :=
  ∑ k ∈ P.usersIn s, w k * pseudoSE P s t a η g q σ2 k
theorem weightedSumPseudoSE_def (a η : Fin M → Fin K → ℝ) (g q : Fin M → Fin K →
    EuclideanSpace ℂ (Fin L)) (σ2 : ℝ) (w : Fin K → ℝ) : weightedSumPseudoSE P s t a η g q σ2 w =
    ∑ k ∈ P.usersIn s, w k * pseudoSE P s t a η g q σ2 k := by rw [weightedSumPseudoSE]
/-- Weighted sum pseudo-SE objective over cluster `s` in `\bar{\mathbf{q}}`. -/
noncomputable def weightedSumPseudoSEQBar (g qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (σ2 : ℝ) (w : Fin K → ℝ) : ℝ := ∑ k ∈ P.usersIn s, w k * pseudoSEQBar P s t g qBar σ2 k
theorem weightedSumPseudoSEQBar_def (g qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (σ2 : ℝ) (w : Fin K → ℝ) : weightedSumPseudoSEQBar P s t g qBar σ2 w =
      ∑ k ∈ P.usersIn s, w k * pseudoSEQBar P s t g qBar σ2 k := by rw [weightedSumPseudoSEQBar]
theorem slinrQBar_qBarOf (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) (σ2 : ℝ) (k : Fin K) :
    slinrQBar P s t g (qBarOf a η q) σ2 k = slinr P s t a η g q σ2 k := by
  rw [slinrQBar_def, slinr_def, desiredStrengthQBar_def, desiredStrength_def,
    intraClusterInterfQBar_def, intraClusterInterf_def, leakageInterfQBar_def, leakageInterf_def]
  simp_rw [qBarOf_def, inner_smul_right, mul_assoc]
theorem pseudoSEQBar_qBarOf (a η : Fin M → Fin K → ℝ) (g q : Fin M → Fin K → EuclideanSpace ℂ
    (Fin L)) (σ2 : ℝ) (k : Fin K) : pseudoSEQBar P s t g (qBarOf a η q) σ2 k =
      pseudoSE P s t a η g q σ2 k := by rw [pseudoSEQBar_def, pseudoSE_def, slinrQBar_qBarOf]
theorem weightedSumPseudoSEQBar_qBarOf (a η : Fin M → Fin K → ℝ) (g q : Fin M → Fin K →
    EuclideanSpace ℂ (Fin L)) (σ2 : ℝ) (w : Fin K → ℝ) : weightedSumPseudoSEQBar P s t g
    (qBarOf a η q) σ2 w = weightedSumPseudoSE P s t a η g q σ2 w := by
  rw [weightedSumPseudoSEQBar_def, weightedSumPseudoSE_def]; simp_rw [pseudoSEQBar_qBarOf]

variable (g : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
/-- Forward map from feasible `(a, \eta, \mathbf{q})` to feasible `\bar{\mathbf{q}}`. -/
theorem prob19_to_prob25 (σ2 Pmax Kmax : ℝ) (w : Fin K → ℝ) (a η : Fin M → Fin K → ℝ)
    (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) (hF : IsFeasibleProb19 P s Pmax Kmax a η q) :
    IsFeasibleProb25 P s Pmax Kmax (qBarOf a η q) ∧ weightedSumPseudoSEQBar P s t g
      (qBarOf a η q) σ2 w = weightedSumPseudoSE P s t a η g q σ2 w := by
  rcases (isFeasibleProb19_iff ..).mp hF with ⟨ha, _, hK, hP⟩
  refine ⟨(isFeasibleProb25_iff ..).mpr ⟨hP, fun m hm ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (hK m hm)⟩, weightedSumPseudoSEQBar_qBarOf ..⟩
  rcases (isBinaryAssociation_iff a).mp ha m k with h0 | h1 <;>
    simp [qBarOf_def, l0Indicator_le_one, *]

/-- Backward lifting from feasible `\bar{\mathbf{q}}` to feasible `(a, \eta, \mathbf{q})`. -/
theorem prob25_to_prob19 (σ2 Pmax Kmax : ℝ) (w : Fin K → ℝ)
    (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) (hF : IsFeasibleProb25 P s Pmax Kmax qBar) :
    ∃ a η q, IsFeasibleProb19 P s Pmax Kmax a η q ∧ (∀ m k, 0 ≤ η m k) ∧ qBarOf a η q = qBar ∧
      (∀ m k, qBar m k ≠ 0 → ‖q m k‖ = 1) ∧
      weightedSumPseudoSE P s t a η g q σ2 w = weightedSumPseudoSEQBar P s t g qBar σ2 w := by
  classical
  rcases (isFeasibleProb25_iff ..).mp hF with ⟨hP, hK⟩
  let a (m : Fin M) (k : Fin K) : ℝ := if qBar m k = 0 then 0 else 1
  let η (m : Fin M) (k : Fin K) : ℝ := if qBar m k = 0 then 0 else ‖qBar m k‖ ^ 2
  let q (m : Fin M) (k : Fin K) := if qBar m k = 0 then 0 else (‖qBar m k‖ : ℂ)⁻¹ • qBar m k
  have hq : qBarOf a η q = qBar := by ext m k ℓ; rw [qBarOf_apply]; by_cases h : qBar m k = 0 <;>
    simp [a, η, q, h, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨a, η, q, (isFeasibleProb19_iff ..).mpr ⟨(isBinaryAssociation_iff a).mpr fun m k ↦ by
    by_cases h : qBar m k = 0 <;> simp [a, h], fun _ _ _ _ ↦ by positivity, fun m hm ↦
    (Finset.sum_congr rfl fun k _ ↦ by by_cases h : qBar m k = 0 <;> simp [a, h, l0Indicator_def]
      ).trans_le (hK m hm), fun m hm ↦ by simpa [hq] using hP m hm⟩, fun _ _ ↦ by positivity, hq,
    fun m k h ↦ by simp [q, h, norm_smul], by rw [← weightedSumPseudoSEQBar_qBarOf, hq]⟩

private lemma pseudoSEQBar_le_bound (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    {σ2 Pmax : ℝ} (hσ : 0 < σ2) (hPow : ∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, ‖qBar m k‖ ^ 2
      ≤ Pmax) {k : Fin K} (hk : k ∈ P.usersIn s) : pseudoSEQBar P s t g qBar σ2 k ≤
      Real.logb 2 (1 + ((∑ m ∈ P.cluster s, ‖g m k‖ * Real.sqrt Pmax) ^ 2) / σ2) := by
  have hDes : desiredStrengthQBar P s g qBar k ≤ (∑ m ∈ P.cluster s, ‖g m k‖ * √Pmax) ^ 2 :=
    desiredStrengthQBar_def .. ▸ pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun m hm ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_sq (norm_nonneg (qBar m k)) ▸ Real.sqrt_le_sqrt ((Finset.single_le_sum
          (fun j _ ↦ sq_nonneg ‖qBar m j‖) hk).trans (hPow m hm))) (norm_nonneg _)))) 2
  rw [pseudoSEQBar_def]; refine Real.logb_le_logb_of_le one_lt_two
    (by linarith [slinrQBar_nonneg P s t g qBar hσ.le k]) ?_
  rw [slinrQBar_def]
  linarith [div_le_div₀ (by positivity) hDes hσ (slinrDenom_ge P s t g qBar σ2 k)]

/-- Exact equality of optimal suprema between mixed-integer and `\bar{\mathbf{q}}`
formulations, with non-emptiness and boundedness above of both feasible objective sets. -/
theorem prob19_prob25_sSup_eq {σ2 Pmax Kmax : ℝ} (hσ : 0 < σ2) (hP : 0 ≤ Pmax) (hK : 0 ≤ Kmax)
    {w : Fin K → ℝ} (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k) :
    let S19 : Set ℝ := { v | ∃ a η q, IsFeasibleProb19 P s Pmax Kmax a η q ∧
      v = weightedSumPseudoSE P s t a η g q σ2 w }
    let S25 : Set ℝ := { v | ∃ qBar, IsFeasibleProb25 P s Pmax Kmax qBar ∧
      v = weightedSumPseudoSEQBar P s t g qBar σ2 w }
    S19.Nonempty ∧ BddAbove S19 ∧ S25.Nonempty ∧ BddAbove S25 ∧ sSup S19 = sSup S25 := by
  intro S19 S25
  have hEq : S19 = S25 := Set.ext fun v ↦
    ⟨fun ⟨a, η, q, hF, hV⟩ ↦ (let h := prob19_to_prob25 P s t g σ2 Pmax Kmax w a η q hF
       ⟨_, h.1, hV.trans h.2.symm⟩),
     fun ⟨qBar, hF, hV⟩ ↦ by
      rcases prob25_to_prob19 P s t g σ2 Pmax Kmax w qBar hF with ⟨a, η, q, h19, _, _, _, hO⟩
      exact ⟨a, η, q, h19, hV.trans hO.symm⟩⟩
  have h25NE : S25.Nonempty := ⟨_, 0, (isFeasibleProb25_iff ..).mpr
    ⟨fun _ _ ↦ by simpa using hP, fun _ _ ↦ by simpa using hK⟩, rfl⟩
  have h25Bdd : BddAbove S25 := ⟨∑ k ∈ P.usersIn s, w k * Real.logb 2 (1 + ((∑ m ∈ P.cluster s,
      ‖g m k‖ * Real.sqrt Pmax) ^ 2) / σ2), by
    rintro v ⟨qBar, hF, rfl⟩; rw [weightedSumPseudoSEQBar_def]; exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (pseudoSEQBar_le_bound P s t g qBar hσ
        ((isFeasibleProb25_iff ..).mp hF).1 hk) (hw k hk)⟩
  exact ⟨hEq ▸ h25NE, hEq ▸ h25Bdd, h25NE, h25Bdd, congrArg sSup hEq⟩
end
end ProbEquiv

/-! ### Reweighted `\ell_1` approximation -/

section ReweightedL1
variable {L : ℕ}
/-- Iterative reweighted `\ell_1` weight `(\|\mathbf{v}\|_2^2 + \varepsilon)^{-1}`. -/
noncomputable def reweightedWeight (ε : ℝ) (v : EuclideanSpace ℂ (Fin L)) : ℝ := (‖v‖ ^ 2 + ε)⁻¹
theorem reweightedWeight_def (ε : ℝ) (v : EuclideanSpace ℂ (Fin L)) :
    reweightedWeight ε v = (‖v‖ ^ 2 + ε)⁻¹ := by rw [reweightedWeight]
theorem reweightedWeight_pos {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℂ (Fin L)) :
    0 < reweightedWeight ε v := by rw [reweightedWeight_def]; positivity
theorem reweightedWeight_mul_norm_sq_lt_one {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℂ (Fin L)) :
    reweightedWeight ε v * ‖v‖ ^ 2 < 1 := by
  rw [reweightedWeight_def, inv_mul_lt_one₀ (by positivity)]; linarith
theorem reweightedWeight_antitone_norm {ε : ℝ} (hε : 0 < ε) {v₁ v₂ : EuclideanSpace ℂ (Fin L)}
    (h : ‖v₁‖ ≤ ‖v₂‖) : reweightedWeight ε v₂ ≤ reweightedWeight ε v₁ := by
  rw [reweightedWeight_def, reweightedWeight_def]; gcongr
/-- Concave tangent majorization of `\log(\|\mathbf{v}\|_2^2 + \varepsilon)` at `\mathbf{v}_0`. -/
theorem log_norm_sq_majorize {ε : ℝ} (hε : 0 < ε) (v v₀ : EuclideanSpace ℂ (Fin L)) :
    Real.log (‖v‖ ^ 2 + ε) ≤ Real.log (‖v₀‖ ^ 2 + ε) + reweightedWeight ε v₀ *
      (‖v‖ ^ 2 - ‖v₀‖ ^ 2) := by
  have hb : 0 < ‖v₀‖ ^ 2 + ε := by positivity
  have hL := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < ‖v‖ ^ 2 + ε) hb)
  rw [Real.log_div (by positivity : ‖v‖ ^ 2 + ε ≠ 0) hb.ne'] at hL
  rw [reweightedWeight_def]; linarith [show (‖v‖ ^ 2 + ε) / (‖v₀‖ ^ 2 + ε) - 1 =
    (‖v₀‖ ^ 2 + ε)⁻¹ * (‖v‖ ^ 2 - ‖v₀‖ ^ 2) by field_simp [hb.ne']; ring]
end ReweightedL1

/-! ### Modified WMMSE equivalence and closed-form updates -/

section WMMSE
variable {M K S L : ℕ}
/-- Cluster-aggregated channel inner product
`\sum_{m \in \mathcal{C}_s} \langle \mathbf{g}_{mk_1}, \bar{\mathbf{q}}_{mk_2} \rangle`. -/
noncomputable def clusterInner (P : ClusterPartition M K S) (g qBar : Fin M → Fin K →
    EuclideanSpace ℂ (Fin L)) (s : Fin S) (k₁ k₂ : Fin K) : ℂ :=
  ∑ m ∈ P.cluster s, ⟪g m k₁, qBar m k₂⟫_ℂ
theorem clusterInner_def (P : ClusterPartition M K S) (g qBar : Fin M → Fin K → EuclideanSpace ℂ
    (Fin L)) (s : Fin S) (k₁ k₂ : Fin K) : clusterInner P g qBar s k₁ k₂ =
      ∑ m ∈ P.cluster s, ⟪g m k₁, qBar m k₂⟫_ℂ := by rw [clusterInner]

private lemma expected_sum_mul_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset ι) (c : ι → ℂ) (f : Ω → ι → ℂ) (v : ι → ℝ)
    (hInt : ∀ i₁ ∈ I, ∀ i₂ ∈ I, Integrable (fun ω ↦ star (f ω i₁) * f ω i₂) μ)
    (hVar : ∀ i ∈ I, ∫ ω, ‖f ω i‖ ^ 2 ∂μ = v i)
    (hUncorr : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ∫ ω, star (f ω i₁) * f ω i₂ ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ I, c i * f ω i‖ ^ 2 ∂μ = ∑ i ∈ I, ‖c i‖ ^ 2 * v i := by
  have h1 (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
  have hP {i₁ i₂} (h₁ : i₁ ∈ I) (h₂ : i₂ ∈ I) : Integrable
      (fun ω ↦ ((star (f ω i₁) * f ω i₂) * (star (c i₁) * c i₂)).re) μ :=
    Complex.reCLM.integrable_comp ((hInt i₁ h₁ i₂ h₂).mul_const _)
  simp_rw [show ∀ ω, ‖∑ i ∈ I, c i * f ω i‖ ^ 2 = ∑ i₁ ∈ I, ∑ i₂ ∈ I,
      ((star (f ω i₁) * f ω i₂) * (star (c i₁) * c i₂)).re from fun ω ↦ by
    rw [← Complex.ofReal_re (‖∑ i ∈ I, c i * f ω i‖ ^ 2), ← h1, star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by congr 1; rw [star_mul]; ring]
  rw [integral_finsetSum I fun _ h₁ ↦ integrable_finsetSum I fun _ ↦ hP h₁]
  refine Finset.sum_congr rfl fun i₁ h₁ ↦ ?_
  rw [integral_finsetSum I fun _ ↦ hP h₁, Finset.sum_eq_single i₁ _ fun h ↦ (h h₁).elim]
  · simp_rw [show ∀ ω, ((star (f ω i₁) * f ω i₁) * (star (c i₁) * c i₁)).re = ‖f ω i₁‖ ^ 2 *
        ‖c i₁‖ ^ 2 from fun ω ↦ by rw [h1, h1, ← Complex.ofReal_mul, Complex.ofReal_re],
      integral_mul_const, hVar i₁ h₁, mul_comm]
  · intro i₂ h₂ hne; have hR := (Complex.reCLM.integral_comp_comm
      ((hInt i₁ h₁ i₂ h₂).mul_const (star (c i₁) * c i₂))).symm
    simp only [Complex.reCLM_apply] at hR
    rw [← hR, integral_mul_const, hUncorr i₁ h₁ i₂ h₂ hne.symm, zero_mul, Complex.zero_re]

section
variable (P : ClusterPartition M K S) (s : Fin S) (t : Fin K → ℝ)
variable (g qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L))

private lemma desiredStrengthQBar_eq_ci (k : Fin K) : desiredStrengthQBar P s g qBar k =
    ‖clusterInner P g qBar s k k‖ ^ 2 := by rw [desiredStrengthQBar_def, clusterInner_def]
private lemma intraClusterInterfQBar_eq_ci (k : Fin K) : intraClusterInterfQBar P s g qBar k =
    ∑ k' ∈ (P.usersIn s).erase k, ‖clusterInner P g qBar s k k'‖ ^ 2 := by
  rw [intraClusterInterfQBar_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [clusterInner_def]
private lemma leakageInterfQBar_eq_ci (k : Fin K) : leakageInterfQBar P s t g qBar k = ∑ k' ∈
    P.usersOut s, ‖(Real.sqrt (t k') : ℂ) * clusterInner P g qBar s k' k‖ ^ 2 := by
  rw [leakageInterfQBar_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [clusterInner_def, Finset.mul_sum]

/-- Modified pseudo-received signal `\bar{r}_k` with desired, intra-cluster, leakage, and noise
components. -/
noncomputable def pseudoReceivedSignal (x xBar n : Fin K → ℂ) (k : Fin K) : ℂ :=
  (∑ j ∈ P.usersIn s, clusterInner P g qBar s k j * x j) +
    (∑ j ∈ P.usersOut s, (Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k * xBar j) + n k
theorem pseudoReceivedSignal_def (x xBar n : Fin K → ℂ) (k : Fin K) :
    pseudoReceivedSignal P s t g qBar x xBar n k = (∑ j ∈ P.usersIn s, clusterInner P g qBar s k j
      * x j) + (∑ j ∈ P.usersOut s, (Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k * xBar j)
      + n k := by rw [pseudoReceivedSignal]

/-- Modified pseudo-mean-square error `e_k` for complex equalizer weight `u_k`. -/
noncomputable def pseudoMse (σ2 : ℝ) (u : Fin K → ℂ) (k : Fin K) : ℝ :=
  ‖u k‖ ^ 2 * (desiredStrengthQBar P s g qBar k + intraClusterInterfQBar P s g qBar k +
    leakageInterfQBar P s t g qBar k + σ2) - 2 * (star (u k) * clusterInner P g qBar s k k).re + 1
theorem pseudoMse_def (σ2 : ℝ) (u : Fin K → ℂ) (k : Fin K) : pseudoMse P s t g qBar σ2 u k =
    ‖u k‖ ^ 2 * (desiredStrengthQBar P s g qBar k + intraClusterInterfQBar P s g qBar k +
      leakageInterfQBar P s t g qBar k + σ2) - 2 * (star (u k) * clusterInner P g qBar s k k).re +
      1 := by rw [pseudoMse]

/-- Under mutually uncorrelated unit-variance information symbols `x`, pseudo-symbols `\bar{x}`,
and variance-`\sigma^2` noise `n`, the expected squared equalizer residual equals `pseudoMse`. -/
theorem expected_pseudoMse_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (σ2 : ℝ)
    (u : Fin K → ℂ) (x xBar n : Ω → Fin K → ℂ) {k : Fin K} (hk : k ∈ P.usersIn s)
    (hIntX : ∀ j₁ ∈ P.usersIn s, ∀ j₂ ∈ P.usersIn s,
      Integrable (fun ω ↦ star (x ω j₁) * x ω j₂) μ)
    (hIntXBar : ∀ j₁ ∈ P.usersOut s, ∀ j₂ ∈ P.usersOut s,
      Integrable (fun ω ↦ star (xBar ω j₁) * xBar ω j₂) μ)
    (hIntXXBar : ∀ j₁ ∈ P.usersIn s, ∀ j₂ ∈ P.usersOut s,
      Integrable (fun ω ↦ star (x ω j₁) * xBar ω j₂) μ)
    (hIntXN : ∀ j ∈ P.usersIn s, Integrable (fun ω ↦ star (x ω j) * n ω k) μ)
    (hIntXBarN : ∀ j ∈ P.usersOut s, Integrable (fun ω ↦ star (xBar ω j) * n ω k) μ)
    (hIntN : Integrable (fun ω ↦ ‖n ω k‖ ^ 2) μ) (hVarN : ∫ ω, ‖n ω k‖ ^ 2 ∂μ = σ2)
    (hUnitX : ∀ j ∈ P.usersIn s, ∫ ω, ‖x ω j‖ ^ 2 ∂μ = 1)
    (hUnitXBar : ∀ j ∈ P.usersOut s, ∫ ω, ‖xBar ω j‖ ^ 2 ∂μ = 1)
    (hUncorrX : ∀ j₁ ∈ P.usersIn s, ∀ j₂ ∈ P.usersIn s, j₁ ≠ j₂ →
      ∫ ω, star (x ω j₁) * x ω j₂ ∂μ = 0)
    (hUncorrXBar : ∀ j₁ ∈ P.usersOut s, ∀ j₂ ∈ P.usersOut s, j₁ ≠ j₂ →
      ∫ ω, star (xBar ω j₁) * xBar ω j₂ ∂μ = 0)
    (hUncorrXXBar : ∀ j₁ ∈ P.usersIn s, ∀ j₂ ∈ P.usersOut s,
      ∫ ω, star (x ω j₁) * xBar ω j₂ ∂μ = 0)
    (hUncorrXN : ∀ j ∈ P.usersIn s, ∫ ω, star (x ω j) * n ω k ∂μ = 0)
    (hUncorrXBarN : ∀ j ∈ P.usersOut s, ∫ ω, star (xBar ω j) * n ω k ∂μ = 0) :
    ∫ ω, ‖star (u k) * pseudoReceivedSignal P s t g qBar (x ω) (xBar ω) (n ω) k - x ω k‖ ^ 2 ∂μ
      = pseudoMse P s t g qBar σ2 u k := by
  classical
  let I := insert (none : Option (Fin K ⊕ Fin K)) (((P.usersIn s).image (fun j ↦
    some (Sum.inl j))) ∪ ((P.usersOut s).image (fun j ↦ some (Sum.inr j))))
  let c : Option (Fin K ⊕ Fin K) → ℂ
    | none => star (u k)
    | some (.inl j) => if j = k then star (u k) * clusterInner P g qBar s k k - 1
        else star (u k) * clusterInner P g qBar s k j
    | some (.inr j) => star (u k) * ((Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k)
  let f : Ω → Option (Fin K ⊕ Fin K) → ℂ
    | ω, none => n ω k | ω, some (.inl j) => x ω j | ω, some (.inr j) => xBar ω j
  let v : Option (Fin K ⊕ Fin K) → ℝ | none => σ2 | some _ => 1
  have hSum {α : Type} [AddCommMonoid α] (φ : Option (Fin K ⊕ Fin K) → α) : ∑ i ∈ I, φ i =
      φ none + ((∑ j ∈ P.usersIn s, φ (some (.inl j))) + (∑ j ∈ P.usersOut s,
        φ (some (.inr j)))) := by rw [Finset.sum_insert (by simp),
    Finset.sum_union (by simp [Finset.disjoint_left]), Finset.sum_image (by simp),
    Finset.sum_image (by simp)]
  have hSplit (ω : Ω) : star (u k) * pseudoReceivedSignal P s t g qBar (x ω) (xBar ω) (n ω) k -
      x ω k = ∑ i ∈ I, c i * f ω i := by
    rw [hSum (fun i ↦ c i * f ω i), pseudoReceivedSignal_def, mul_add, mul_add, Finset.mul_sum,
      Finset.mul_sum, ← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase (P.usersIn s) _ hk]
    have h1 : ∑ j ∈ (P.usersIn s).erase k, c (some (.inl j)) * f ω (some (.inl j)) = ∑ j ∈
        (P.usersIn s).erase k, star (u k) * (clusterInner P g qBar s k j * x ω j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [c, f, (Finset.mem_erase.mp hj).1, mul_assoc]
    have h2 : ∑ j ∈ P.usersOut s, c (some (.inr j)) * f ω (some (.inr j)) = ∑ j ∈ P.usersOut s,
        star (u k) * ((Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k * xBar ω j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [c, f, mul_assoc]
    rw [h1, h2]; simp [c, f]; ring
  have mI {j : Fin K} (h : some (.inl j) ∈ I) : j ∈ P.usersIn s := by simpa [I] using h
  have mO {j : Fin K} (h : some (.inr j) ∈ I) : j ∈ P.usersOut s := by simpa [I] using h
  have hCI {a b : Ω → ℂ} (h : Integrable (fun ω ↦ star (a ω) * b ω) μ) :
      Integrable (fun ω ↦ star (b ω) * a ω) μ := by
    simpa [star_mul, star_star, mul_comm] using (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h
  have hC0 {a b : Ω → ℂ} (h : Integrable (fun ω ↦ star (a ω) * b ω) μ)
      (h0 : ∫ ω, star (a ω) * b ω ∂μ = 0) : ∫ ω, star (b ω) * a ω ∂μ = 0 := by
    have hE := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm h
    rw [h0, map_zero] at hE; simpa [star_mul, star_star, mul_comm] using hE
  have hIntNN : Integrable (fun ω ↦ star (n ω k) * n ω k) μ := by
    simpa [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow] using
      Complex.ofRealCLM.integrable_comp hIntN
  have hInt : ∀ i₁ ∈ I, ∀ i₂ ∈ I, Integrable (fun ω ↦ star (f ω i₁) * f ω i₂) μ := by
    rintro (_ | (j₁ | j₁)) h₁ (_ | (j₂ | j₂)) h₂; exacts [hIntNN, hCI (hIntXN _ (mI h₂)),
      hCI (hIntXBarN _ (mO h₂)), hIntXN _ (mI h₁), hIntX _ (mI h₁) _ (mI h₂),
      hIntXXBar _ (mI h₁) _ (mO h₂), hIntXBarN _ (mO h₁), hCI (hIntXXBar _ (mI h₂) _ (mO h₁)),
      hIntXBar _ (mO h₁) _ (mO h₂)]
  have hVar : ∀ i ∈ I, ∫ ω, ‖f ω i‖ ^ 2 ∂μ = v i := by
    rintro (_ | (j | j)) h; exacts [hVarN, hUnitX _ (mI h), hUnitXBar _ (mO h)]
  have hUncorr : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ∫ ω, star (f ω i₁) * f ω i₂ ∂μ = 0 := by
    rintro (_ | (j₁ | j₁)) h₁ (_ | (j₂ | j₂)) h₂ hne; exacts [(hne rfl).elim,
      hC0 (hIntXN _ (mI h₂)) (hUncorrXN _ (mI h₂)), hC0 (hIntXBarN _ (mO h₂))
      (hUncorrXBarN _ (mO h₂)), hUncorrXN _ (mI h₁), hUncorrX _ (mI h₁) _ (mI h₂)
      (by simpa using hne), hUncorrXXBar _ (mI h₁) _ (mO h₂), hUncorrXBarN _ (mO h₁),
      hC0 (hIntXXBar _ (mI h₂) _ (mO h₁)) (hUncorrXXBar _ (mI h₂) _ (mO h₁)),
      hUncorrXBar _ (mO h₁) _ (mO h₂) (by simpa using hne)]
  simp_rw [hSplit]; rw [expected_sum_mul_norm_sq I c f v hInt hVar hUncorr,
    hSum (fun i ↦ ‖c i‖ ^ 2 * v i), ← Finset.add_sum_erase _ _ hk, Finset.sum_congr rfl
    fun j hj ↦ (by simp [c, v, (Finset.mem_erase.mp hj).1, mul_pow] : ‖c (some (.inl j))‖ ^ 2 *
      v (some (.inl j)) = ‖u k‖ ^ 2 * ‖clusterInner P g qBar s k j‖ ^ 2), Finset.sum_congr rfl
    fun j _ ↦ (by simp [c, v, mul_pow] : ‖c (some (.inr j))‖ ^ 2 * v (some (.inr j)) =
      ‖u k‖ ^ 2 * ‖(Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k‖ ^ 2), ← Finset.mul_sum,
    ← Finset.mul_sum, ← intraClusterInterfQBar_eq_ci, ← leakageInterfQBar_eq_ci, pseudoMse_def,
    desiredStrengthQBar_eq_ci]; simp [c, v, Complex.sq_norm, Complex.normSq_apply]; ring

/-- WMMSE objective `\sum_{k \in \mathcal{U}_s} w_k (\rho_k e_k - \log \rho_k)`. -/
noncomputable def wmmseObj (σ2 : ℝ) (w ρ : Fin K → ℝ) (u : Fin K → ℂ) : ℝ :=
  ∑ k ∈ P.usersIn s, w k * (ρ k * pseudoMse P s t g qBar σ2 u k - Real.log (ρ k))
theorem wmmseObj_def (σ2 : ℝ) (w ρ : Fin K → ℝ) (u : Fin K → ℂ) : wmmseObj P s t g qBar σ2 w ρ u
    = ∑ k ∈ P.usersIn s, w k * (ρ k * pseudoMse P s t g qBar σ2 u k - Real.log (ρ k)) :=
  by rw [wmmseObj]
/-- Closed-form MMSE equalizer weight `u_k^{\mathrm{opt}}`. -/
noncomputable def uOpt (σ2 : ℝ) (k : Fin K) : ℂ := ((desiredStrengthQBar P s g qBar k +
  intraClusterInterfQBar P s g qBar k + leakageInterfQBar P s t g qBar k + σ2 : ℝ) : ℂ)⁻¹ *
  clusterInner P g qBar s k k
theorem uOpt_def (σ2 : ℝ) (k : Fin K) : uOpt P s t g qBar σ2 k = ((desiredStrengthQBar P s g
    qBar k + intraClusterInterfQBar P s g qBar k + leakageInterfQBar P s t g qBar k + σ2 : ℝ) :
    ℂ)⁻¹ * clusterInner P g qBar s k k := by rw [uOpt]
/-- Closed-form optimal MSE weight `\rho_k^{\mathrm{opt}} = e_k^{-1}`. -/
noncomputable def rhoOpt (σ2 : ℝ) (u : Fin K → ℂ) (k : Fin K) : ℝ :=
  (pseudoMse P s t g qBar σ2 u k)⁻¹
theorem rhoOpt_def (σ2 : ℝ) (u : Fin K → ℂ) (k : Fin K) :
    rhoOpt P s t g qBar σ2 u k = (pseudoMse P s t g qBar σ2 u k)⁻¹ := by rw [rhoOpt]

private lemma pseudoMse_eq_sq_add {σ2 : ℝ} (hσ : 0 < σ2) (u : Fin K → ℂ) (k : Fin K) :
    let C := desiredStrengthQBar P s g qBar k + intraClusterInterfQBar P s g qBar k +
      leakageInterfQBar P s t g qBar k + σ2
    pseudoMse P s t g qBar σ2 u k =
      C * ‖u k - uOpt P s t g qBar σ2 k‖ ^ 2 + (1 + slinrQBar P s t g qBar σ2 k)⁻¹ := by
  intro C; set D := intraClusterInterfQBar P s g qBar k + leakageInterfQBar P s t g qBar k + σ2
  set z := clusterInner P g qBar s k k
  have hD : 0 < D := hσ.trans_le (slinrDenom_ge P s t g qBar σ2 k)
  have hCD : C = ‖z‖ ^ 2 + D := by simp only [C, D, z, desiredStrengthQBar_eq_ci]; ring
  have hC : 0 < C := hCD ▸ by positivity
  have hInv : (1 + slinrQBar P s t g qBar σ2 k)⁻¹ = 1 - ‖z‖ ^ 2 / C := by
    rw [slinrQBar_def, desiredStrengthQBar_eq_ci]; change (1 + ‖z‖ ^ 2 / D)⁻¹ = 1 - ‖z‖ ^ 2 / C
    field_simp [hD.ne', hC.ne']; rw [hCD]; ring
  rw [pseudoMse_def, hInv, uOpt_def]; change _ = C * ‖u k - (C : ℂ)⁻¹ * z‖ ^ 2 + _
  simp [Complex.sq_norm, Complex.normSq_apply]; field_simp [hC.ne']; ring

theorem pseudoMse_uOpt_eq {σ2 : ℝ} (hσ : 0 < σ2) (k : Fin K) : pseudoMse P s t g qBar σ2
    (uOpt P s t g qBar σ2) k = (1 + slinrQBar P s t g qBar σ2 k)⁻¹ := by
  simpa using pseudoMse_eq_sq_add P s t g qBar hσ (uOpt P s t g qBar σ2) k
theorem pseudoMse_uOpt_pos_le_one {σ2 : ℝ} (hσ : 0 < σ2) (k : Fin K) :
    0 < pseudoMse P s t g qBar σ2 (uOpt P s t g qBar σ2) k ∧
      pseudoMse P s t g qBar σ2 (uOpt P s t g qBar σ2) k ≤ 1 := by
  rw [pseudoMse_uOpt_eq P s t g qBar hσ k]; have hs := slinrQBar_nonneg P s t g qBar hσ.le k
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
theorem pseudoMse_uOpt_le {σ2 : ℝ} (hσ : 0 < σ2) (u : Fin K → ℂ) (k : Fin K) :
    pseudoMse P s t g qBar σ2 (uOpt P s t g qBar σ2) k ≤ pseudoMse P s t g qBar σ2 u k ∧
      (pseudoMse P s t g qBar σ2 u k = pseudoMse P s t g qBar σ2 (uOpt P s t g qBar σ2) k ↔
        u k = uOpt P s t g qBar σ2 k) := by
  have hC : 0 < desiredStrengthQBar P s g qBar k + intraClusterInterfQBar P s g qBar k +
      leakageInterfQBar P s t g qBar k + σ2 := by
    rw [desiredStrengthQBar_eq_ci]; linarith [hσ.trans_le (slinrDenom_ge P s t g qBar σ2 k),
      sq_nonneg ‖clusterInner P g qBar s k k‖]
  rw [pseudoMse_uOpt_eq P s t g qBar hσ k, pseudoMse_eq_sq_add P s t g qBar hσ u k]
  refine ⟨by linarith [mul_nonneg hC.le (sq_nonneg ‖u k - uOpt P s t g qBar σ2 k‖)],
    ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))),
      fun h ↦ by simp [h]⟩⟩
end

/-- Feasibility for the reweighted convex-constrained formulation (Problem (29)). -/
def IsFeasibleProb29 (P : ClusterPartition M K S) (s : Fin S) (Pmax Kmax : ℝ)
    (ϑ : Fin M → Fin K → ℝ) (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) : Prop :=
  (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, ‖qBar m k‖ ^ 2 ≤ Pmax) ∧
    (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, ϑ m k * ‖qBar m k‖ ^ 2 ≤ Kmax)
theorem isFeasibleProb29_iff (P : ClusterPartition M K S) (s : Fin S) (Pmax Kmax : ℝ)
    (ϑ : Fin M → Fin K → ℝ) (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) :
    IsFeasibleProb29 P s Pmax Kmax ϑ qBar ↔ (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s,
      ‖qBar m k‖ ^ 2 ≤ Pmax) ∧ (∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s,
        ϑ m k * ‖qBar m k‖ ^ 2 ≤ Kmax) := by rw [IsFeasibleProb29]

theorem rhoOpt_le {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) :
    1 + Real.log e ≤ ρ * e - Real.log ρ ∧ (ρ * e - Real.log ρ = 1 + Real.log e ↔ ρ = e⁻¹) := by
  have hL := Real.log_le_sub_one_of_pos (mul_pos hρ he); rw [Real.log_mul hρ.ne' he.ne'] at hL
  refine ⟨by linarith, ⟨fun hEq ↦ eq_inv_of_mul_eq_one_left (by_contra fun hne ↦ by
    have hLt := Real.log_lt_sub_one_of_pos (mul_pos hρ he) hne
    rw [Real.log_mul hρ.ne' he.ne'] at hLt; linarith),
    fun hInv ↦ by rw [hInv, inv_mul_cancel₀ he.ne', Real.log_inv]; ring⟩⟩

section
variable (P : ClusterPartition M K S) (s : Fin S) (t : Fin K → ℝ)
variable (g : Fin M → Fin K → EuclideanSpace ℂ (Fin L))

/-- Pointwise WMMSE equivalence: minimizing `wmmseObj` over `(u, \rho)` at fixed
`\bar{\mathbf{q}}` is attained at `(uOpt, rhoOpt)` with value
`\sum w_k - (\ln 2) \sum w_k \zeta_k`. -/
theorem proposition1_wmmse_equiv (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    {σ2 : ℝ} (hσ : 0 < σ2) {w : Fin K → ℝ} (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k) :
    let uStar := uOpt P s t g qBar σ2; let ρStar := rhoOpt P s t g qBar σ2 uStar
    wmmseObj P s t g qBar σ2 w ρStar uStar =
      (∑ k ∈ P.usersIn s, w k) - Real.log 2 * weightedSumPseudoSEQBar P s t g qBar σ2 w ∧
      ∀ u ρ, (∀ k ∈ P.usersIn s, 0 < ρ k) →
        (∑ k ∈ P.usersIn s, w k) - Real.log 2 * weightedSumPseudoSEQBar P s t g qBar σ2 w ≤
          wmmseObj P s t g qBar σ2 w ρ u := by
  intro uStar ρStar; have heP (k) := (pseudoMse_uOpt_pos_le_one P s t g qBar hσ k).1
  have hSV (k) : ρStar k * pseudoMse P s t g qBar σ2 uStar k - Real.log (ρStar k) =
      1 + Real.log (pseudoMse P s t g qBar σ2 uStar k) := by
    dsimp only [ρStar, uStar]; rw [rhoOpt_def, inv_mul_cancel₀ (heP k).ne', Real.log_inv]; ring
  have hV : wmmseObj P s t g qBar σ2 w ρStar uStar =
      (∑ k ∈ P.usersIn s, w k) - Real.log 2 * weightedSumPseudoSEQBar P s t g qBar σ2 w := by
    rw [wmmseObj_def, weightedSumPseudoSEQBar_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hSV k, pseudoMse_uOpt_eq P s t g qBar hσ k,
      Real.log_inv, pseudoSEQBar_def, Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']; ring
  refine ⟨hV, fun u ρ hρ ↦ ?_⟩; rw [← hV, wmmseObj_def, wmmseObj_def]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw k hk)
  have hE := (pseudoMse_uOpt_le P s t g qBar hσ u k).1
  linarith [hSV k, Real.log_le_log (heP k) hE, (rhoOpt_le ((heP k).trans_le hE) (hρ k hk)).1]

/-- Global optimality equivalence between maximizing weighted sum pseudo-SE over feasible
`\bar{\mathbf{q}}` and minimizing the WMMSE objective over `(\bar{\mathbf{q}}, u, \rho)`. -/
theorem proposition1_global_opt_iff {σ2 Pmax Kmax : ℝ} (hσ : 0 < σ2) (ϑ : Fin M → Fin K → ℝ)
    {w : Fin K → ℝ} (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k)
    (qBarStar : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) :
    let uStar := uOpt P s t g qBarStar σ2; let ρStar := rhoOpt P s t g qBarStar σ2 uStar
    (IsFeasibleProb29 P s Pmax Kmax ϑ qBarStar ∧ ∀ qBar, IsFeasibleProb29 P s Pmax Kmax ϑ qBar →
      weightedSumPseudoSEQBar P s t g qBar σ2 w ≤ weightedSumPseudoSEQBar P s t g qBarStar σ2 w)
      ↔ (IsFeasibleProb29 P s Pmax Kmax ϑ qBarStar ∧ (∀ k ∈ P.usersIn s, 0 < ρStar k) ∧
        ∀ qBar u ρ, IsFeasibleProb29 P s Pmax Kmax ϑ qBar → (∀ k ∈ P.usersIn s, 0 < ρ k) →
          wmmseObj P s t g qBarStar σ2 w ρStar uStar ≤ wmmseObj P s t g qBar σ2 w ρ u) := by
  intro uStar ρStar; have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hE := (proposition1_wmmse_equiv P s t g qBarStar hσ hw).1
  refine ⟨fun ⟨hF, hM⟩ ↦ ⟨hF, fun k _ ↦ inv_pos.mpr
      (pseudoMse_uOpt_pos_le_one P s t g qBarStar hσ k).1, fun q u ρ hFq hρ ↦ by
    nlinarith [(proposition1_wmmse_equiv P s t g q hσ hw).2 u ρ hρ, hM q hFq]⟩,
    fun ⟨hF, _, hM⟩ ↦ ⟨hF, fun q hFq ↦ by
      have hM' := hM q (uOpt P s t g q σ2) (rhoOpt P s t g q σ2 _) hFq fun k _ ↦
        inv_pos.mpr (pseudoMse_uOpt_pos_le_one P s t g q hσ k).1
      rw [hE, (proposition1_wmmse_equiv P s t g q hσ hw).1] at hM'; nlinarith⟩⟩
end
end WMMSE

/-! ### QCQP reformulation, convexity, and BCD monotonicity -/

section QCQP
variable {M K S L : ℕ}
section
variable (P : ClusterPartition M K S) (s : Fin S) (t : Fin K → ℝ)
variable (g qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
/-- Convex quadratic objective for updating `\bar{\mathbf{q}}` with fixed `(u, \rho)`. -/
noncomputable def qcqpObj (w ρ : Fin K → ℝ) (u : Fin K → ℂ) : ℝ := ∑ k ∈ P.usersIn s,
  (∑ j ∈ P.usersIn s, w j * ρ j * ‖u j‖ ^ 2 * ‖clusterInner P g qBar s j k‖ ^ 2 + w k * ρ k *
    ‖u k‖ ^ 2 * ∑ j ∈ P.usersOut s, ‖(Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k‖ ^ 2) -
  2 * ∑ k ∈ P.usersIn s, w k * ρ k * (star (u k) * clusterInner P g qBar s k k).re
theorem qcqpObj_def (w ρ : Fin K → ℝ) (u : Fin K → ℂ) : qcqpObj P s t g qBar w ρ u =
    ∑ k ∈ P.usersIn s, (∑ j ∈ P.usersIn s, w j * ρ j * ‖u j‖ ^ 2 *
      ‖clusterInner P g qBar s j k‖ ^ 2 + w k * ρ k * ‖u k‖ ^ 2 * ∑ j ∈ P.usersOut s,
        ‖(Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k‖ ^ 2) -
      2 * ∑ k ∈ P.usersIn s, w k * ρ k * (star (u k) * clusterInner P g qBar s k k).re := by
  rw [qcqpObj]

/-- Exact identity relating `wmmseObj` to `qcqpObj` up to a `\bar{\mathbf{q}}`-constant term. -/
theorem wmmseObj_eq_qcqpObj_add_const (σ2 : ℝ) (w ρ : Fin K → ℝ) (u : Fin K → ℂ) :
    wmmseObj P s t g qBar σ2 w ρ u = qcqpObj P s t g qBar w ρ u +
      ∑ k ∈ P.usersIn s, w k * (ρ k * (‖u k‖ ^ 2 * σ2 + 1) - Real.log (ρ k)) := by
  have hSwap : ∑ k ∈ P.usersIn s, w k * ρ k * ‖u k‖ ^ 2 * (desiredStrengthQBar P s g qBar k +
      intraClusterInterfQBar P s g qBar k) = ∑ k ∈ P.usersIn s, ∑ j ∈ P.usersIn s, w j * ρ j *
        ‖u j‖ ^ 2 * ‖clusterInner P g qBar s j k‖ ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [desiredStrengthQBar_eq_ci, intraClusterInterfQBar_eq_ci, Finset.add_sum_erase
      (P.usersIn s) (fun j ↦ ‖clusterInner P g qBar s k j‖ ^ 2) hk, Finset.mul_sum]
  rw [wmmseObj_def, qcqpObj_def, Finset.sum_add_distrib, ← hSwap, Finset.mul_sum]
  simp_rw [← leakageInterfQBar_eq_ci, sub_add_eq_add_sub, add_sub_assoc,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pseudoMse_def]; ring
end

private lemma convexOn_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • x) (b • y)).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]) 2
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul] at h1 ⊢; nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]⟩
private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E] (s : Finset ι)
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
  simpa only [Finset.smul_sum, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
private noncomputable def clusterInnerLM (P : ClusterPartition M K S)
    (g : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) (s : Fin S) (j k : Fin K) :
    (Fin M → Fin K → EuclideanSpace ℂ (Fin L)) →ₗ[ℝ] ℂ where
  toFun qBar := clusterInner P g qBar s j k
  map_add' _ _ := by simp [clusterInner_def, inner_add_right, Finset.sum_add_distrib]
  map_smul' r q := by simp only [clusterInner_def, Pi.smul_apply, ← Complex.coe_smul,
    inner_smul_right, ← Finset.mul_sum, RingHom.id_apply]; exact (Complex.real_smul).symm

section
variable (P : ClusterPartition M K S) (s : Fin S) (t : Fin K → ℝ)
/-- The QCQP objective is convex in `\bar{\mathbf{q}}` over the whole space when `w_k \ge 0` and
`\rho_k \ge 0`. -/
theorem convexOn_qcqpObj (g : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) {w ρ : Fin K → ℝ}
    (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k) (hρ : ∀ k ∈ P.usersIn s, 0 ≤ ρ k) (u : Fin K → ℂ) :
    ConvexOn ℝ Set.univ (fun qBar ↦ qcqpObj P s t g qBar w ρ u) := by
  let Q (qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) : ℝ := ∑ k ∈ P.usersIn s,
    (∑ j ∈ P.usersIn s, w j * ρ j * ‖u j‖ ^ 2 * ‖clusterInner P g qBar s j k‖ ^ 2 + w k * ρ k *
      ‖u k‖ ^ 2 * ∑ j ∈ P.usersOut s, ‖(Real.sqrt (t j) : ℂ) * clusterInner P g qBar s j k‖ ^ 2)
  let Llin : (Fin M → Fin K → EuclideanSpace ℂ (Fin L)) →ₗ[ℝ] ℝ := ∑ k ∈ P.usersIn s,
    (-2 * w k * ρ k) • (Complex.reLm.comp ((LinearMap.mul ℝ ℂ (star (u k))).comp
      (clusterInnerLM P g s k k)))
  have hQ : ConvexOn ℝ Set.univ Q := convexOn_finset_sum _ _ fun k hk ↦ .add
    (convexOn_finset_sum _ _ fun j hj ↦ (convexOn_norm_sq.comp_linearMap
      (clusterInnerLM P g s j k)).smul (mul_nonneg (mul_nonneg (hw j hj) (hρ j hj))
        (sq_nonneg _)))
    ((convexOn_finset_sum _ _ fun j _ ↦ convexOn_norm_sq.comp_linearMap
      ((LinearMap.mul ℝ ℂ (Real.sqrt (t j) : ℂ)).comp (clusterInnerLM P g s j k))).smul
      (mul_nonneg (mul_nonneg (hw k hk) (hρ k hk)) (sq_nonneg _)))
  rw [show (fun qBar ↦ qcqpObj P s t g qBar w ρ u) = fun qBar ↦ Q qBar + Llin qBar by
    ext qBar; rw [qcqpObj_def]
    simp only [Q, Llin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mul_apply', Complex.reLm_coe, clusterInnerLM, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact hQ.add (Llin.convexOn convex_univ)

/-- Both the per-AP transmit power set and the weighted fronthaul constraint set are convex for
nonnegative weights `\vartheta_{mk} \ge 0`. -/
theorem convex_weightedFronthaul_set (B : ℝ) {ϑ : Fin M → Fin K → ℝ}
    (hϑ : ∀ m ∈ P.cluster s, ∀ k ∈ P.usersIn s, 0 ≤ ϑ m k) :
    Convex ℝ { qBar : Fin M → Fin K → EuclideanSpace ℂ (Fin L) |
      ∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, ϑ m k * ‖qBar m k‖ ^ 2 ≤ B } := by
  let proj (m k) : (Fin M → Fin K → EuclideanSpace ℂ (Fin L)) →ₗ[ℝ] EuclideanSpace ℂ (Fin L) :=
    ⟨⟨fun q ↦ q m k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  simpa only [Set.ofPred_forall] using convex_iInter₂ fun m hm ↦ by
    convert (convexOn_finset_sum _ _ fun k hk ↦
      (convexOn_norm_sq.comp_linearMap (proj m k)).smul (hϑ m hm k hk)).convex_le B; simp [proj]

/-- Per-cycle monotonicity of block coordinate descent: one cycle `(qBar_0, u_0, \rho_0) \to
(u_1, \rho_1, qBar_1)` decreases `wmmseObj` and increases `weightedSumPseudoSEQBar`. -/
theorem algorithm1_bcd_monotone (g qBar₀ qBar₁ : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    {σ2 : ℝ} (hσ : 0 < σ2) {w ρ₀ : Fin K → ℝ} (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k)
    (hρ₀ : ∀ k ∈ P.usersIn s, 0 < ρ₀ k) (u₀ : Fin K → ℂ)
    (hqStep : let u₁ := uOpt P s t g qBar₀ σ2; let ρ₁ := rhoOpt P s t g qBar₀ σ2 u₁
      qcqpObj P s t g qBar₁ w ρ₁ u₁ ≤ qcqpObj P s t g qBar₀ w ρ₁ u₁) :
    let u₁ := uOpt P s t g qBar₀ σ2; let ρ₁ := rhoOpt P s t g qBar₀ σ2 u₁
    wmmseObj P s t g qBar₁ σ2 w ρ₁ u₁ ≤ wmmseObj P s t g qBar₀ σ2 w ρ₀ u₀ ∧
      weightedSumPseudoSEQBar P s t g qBar₀ σ2 w ≤
        weightedSumPseudoSEQBar P s t g qBar₁ σ2 w := by
  intro u₁ ρ₁; have h0 := proposition1_wmmse_equiv P s t g qBar₀ hσ hw
  have h2 : wmmseObj P s t g qBar₁ σ2 w ρ₁ u₁ ≤ wmmseObj P s t g qBar₀ σ2 w ρ₁ u₁ := by
    rw [wmmseObj_eq_qcqpObj_add_const, wmmseObj_eq_qcqpObj_add_const]; linarith
  have h3 := (proposition1_wmmse_equiv P s t g qBar₁ hσ hw).2 u₁ ρ₁
    fun k _ ↦ inv_pos.mpr (pseudoMse_uOpt_pos_le_one P s t g qBar₀ hσ k).1
  exact ⟨h2.trans (h0.1 ▸ h0.2 u₀ ρ₀ hρ₀), by nlinarith [h0.1, Real.log_pos one_lt_two]⟩
end
end QCQP

/-! ### Section errata counterexamples -/

section Errata
/-- Literal MSE formula in Eq. (33) with un-conjugated `u_k^2` takes non-real values at
`u_0 = 1 + i` on a `centralizedPartition 1 1` system, whereas `pseudoMse` equals `3`. -/
theorem erratum_literal_mse_nonreal :
    let P := centralizedPartition 1 1
    let t : Fin 1 → ℝ := fun _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let u : Fin 1 → ℂ := fun _ ↦ 1 + Complex.I
    let C := desiredStrengthQBar P 0 g g 0 + intraClusterInterfQBar P 0 g g 0 +
      leakageInterfQBar P 0 t g g 0 + 1
    (u 0 ^ 2 * (C : ℂ) - 2 * (((u 0 * clusterInner P g g 0 0 0).re : ℝ) : ℂ) + 1).im ≠ 0 ∧
      pseudoMse P 0 t g g 1 u 0 = 3 := by
  intro P t g u C
  have hCI : clusterInner P g g 0 0 0 = 1 := by
    rw [clusterInner_def]; dsimp only [P]
    rw [centralizedPartition_cluster, Finset.univ_unique, Finset.sum_singleton, PiLp.inner_apply]
    simp [g]
  have hC : C = 2 := by
    dsimp only [C, P]
    rw [desiredStrengthQBar_eq_ci, intraClusterInterfQBar_eq_ci, leakageInterfQBar_eq_ci,
      centralizedPartition_usersIn, centralizedPartition_usersOut,
      show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ from rfl, Finset.sum_empty,
      Finset.sum_empty]
    change ‖clusterInner P g g 0 0 0‖ ^ 2 + 0 + 0 + 1 = 2
    rw [hCI]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hC, hCI]; simp [u, sq, Complex.add_im, Complex.mul_im]
  · rw [pseudoMse_def]
    change ‖u 0‖ ^ 2 * C - 2 * (star (u 0) * clusterInner P g g 0 0 0).re + 1 = 3
    rw [hC, hCI]; simp [u, Complex.sq_norm, Complex.normSq_apply]; norm_num

/-- Literal un-conjugated Eq. (34) update `uOpt` evaluated in the literal Eq. (33) cross-term
formula increases the MSE above `u = 0` when `clusterInner` is non-real, whereas `pseudoMse`
attains its minimum `1 / 2` at `uOpt`. -/
theorem erratum_literal_uOpt_increases_mse :
    let P := centralizedPartition 1 1
    let t : Fin 1 → ℝ := fun _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let qBar : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ Complex.I)
    let C := desiredStrengthQBar P 0 g qBar 0 + intraClusterInterfQBar P 0 g qBar 0 +
      leakageInterfQBar P 0 t g qBar 0 + 1
    let uLit := uOpt P 0 t g qBar 1 0
    pseudoMse P 0 t g qBar 1 (uOpt P 0 t g qBar 1) 0 = 1 / 2 ∧
      ‖uLit‖ ^ 2 * C - 2 * (uLit * clusterInner P g qBar 0 0 0).re + 1 = 5 / 2 ∧
      ‖(0 : ℂ)‖ ^ 2 * C - 2 * ((0 : ℂ) * clusterInner P g qBar 0 0 0).re + 1 <
        ‖uLit‖ ^ 2 * C - 2 * (uLit * clusterInner P g qBar 0 0 0).re + 1 := by
  intro P t g qBar C uLit
  have hCI : clusterInner P g qBar 0 0 0 = Complex.I := by
    rw [clusterInner_def]; dsimp only [P]
    rw [centralizedPartition_cluster, Finset.univ_unique, Finset.sum_singleton, PiLp.inner_apply]
    simp [g, qBar]
  have hC : C = 2 := by
    dsimp only [C, P]
    rw [desiredStrengthQBar_eq_ci, intraClusterInterfQBar_eq_ci, leakageInterfQBar_eq_ci,
      centralizedPartition_usersIn, centralizedPartition_usersOut,
      show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ from rfl, Finset.sum_empty,
      Finset.sum_empty]
    change ‖clusterInner P g qBar 0 0 0‖ ^ 2 + 0 + 0 + 1 = 2
    rw [hCI]; norm_num
  have hu : uLit = (2 : ℂ)⁻¹ * Complex.I := by
    dsimp only [uLit]; rw [uOpt_def]; change (C : ℂ)⁻¹ * clusterInner P g qBar 0 0 0 = _
    rw [hC, hCI]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [pseudoMse_def]
    change ‖uLit‖ ^ 2 * C - 2 * (star uLit * clusterInner P g qBar 0 0 0).re + 1 = 1 / 2
    rw [hC, hCI, hu]; simp [norm_inv, Complex.mul_re]; norm_num
  · rw [hC, hCI, hu]; simp [norm_inv, Complex.mul_re]; norm_num
  · rw [hC, hCI, hu]; simp [norm_inv, Complex.mul_re]; norm_num

/-- Literal scalar-product matrix `g_{s,j}^H g_{s,j}` in Eq. (36a) differs from the outer
product `g_{s,j} g_{s,j}^H` in `qcqpObj` for orthogonal channel and precoding vectors in
`\mathbb{C}^2`. -/
theorem erratum_literal_qcqp_scalar_mismatch :
    let P := centralizedPartition 1 1
    let t : Fin 1 → ℝ := fun _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 2) :=
      fun _ _ ↦ EuclideanSpace.basisFun (Fin 2) ℂ 0
    let qBar : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 2) :=
      fun _ _ ↦ EuclideanSpace.basisFun (Fin 2) ℂ 1
    ‖g 0 0‖ ^ 2 * ‖qBar 0 0‖ ^ 2 = (1 : ℝ) ∧
      qcqpObj P 0 t g qBar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = (0 : ℝ) ∧
      ‖g 0 0‖ ^ 2 * ‖qBar 0 0‖ ^ 2 ≠
        qcqpObj P 0 t g qBar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro P t g qBar
  have hOr := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have hCI : clusterInner P g qBar 0 0 0 = 0 := by
    rw [clusterInner_def, centralizedPartition_cluster, Finset.sum_eq_single 0]
    · exact hOr.2 (by decide : (0 : Fin 2) ≠ 1)
    · intro b _ hb; exact (hb (Subsingleton.elim b 0)).elim
    · simp
  have hQ : qcqpObj P 0 t g qBar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    simp [qcqpObj_def, P, hCI]
  rw [hOr.1 0, hOr.1 1, hQ]; norm_num
end Errata
end Papers.arxiv_2510_16432
end
