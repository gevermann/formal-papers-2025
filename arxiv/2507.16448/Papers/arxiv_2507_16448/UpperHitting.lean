module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16448.HittingTime

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Matrix-Power Lagrange Expansions, Upper Hitting-Time Laws, and Scalar Specialization

Formalization under standard Lean axioms of the matrix-power multivariate Good–Lagrange
expansions, forward and time-reversed upper hitting-time distributions, and scalar (`N = 1`)
Kemperman convolution specializations for the compound Markov binomial risk model from
`arXiv:2507.16448v1` (`BallotV5-Submitted.tex`, Section 4.1 Corollaries 1–2, Theorem 2, Remark 4,
and Appendix A2):

1. **Matrix-power expansions and hitting-time distributions**:
   `lagrangeMatQ_zero_right`, `lagrangeMatQ_eq_zero_of_lt`, `lagrangeMatQ_one_one`,
   `lagrangeMatV_zero_right`, `lagrangeMatV_eq_zero_of_lt`, `lagrangeMatV_one_one`,
   `hasSum_lundbergG_pow_lagrangeMatQ`, `upperHitProb_eq_lagrangeMatQ`,
   `hasSum_lundbergR_pow_lagrangeMatV`, `lagrangeMatV_eq_conj_upperHitProb_revKernel`,
   `upperHitProb_revKernel_eq_conj_lagrangeMatV`, and
   `statePathMeasure_ruinTime_surplus_eq_lagrangeMatV`.
2. **Scalar (`N = 1`) specialization and two-state witness**: `leftGenMat_eq_rightGenMat_of_unique`,
   `gammaRight_eq_gammaLeft_of_unique`, `lagrangeMatC_eq_lagrangeMatB_of_unique`,
   `lagrangeMatV_eq_lagrangeMatQ_of_unique`, `lagrangeMatQ_eq_smul_claimMatConv_of_unique`,
   `lagrangeMatV_eq_smul_claimMatConv_of_unique`, `upperHitProb_eq_smul_claimMatConv_of_unique`,
   and `twoStateClaimLaw_hittingTime_witness`.

## Main declarations

* `Papers.arxiv_2507_16448.hasSum_lundbergG_pow_lagrangeMatQ`,
  `Papers.arxiv_2507_16448.upperHitProb_eq_lagrangeMatQ`,
  `Papers.arxiv_2507_16448.hasSum_lundbergR_pow_lagrangeMatV`,
  `Papers.arxiv_2507_16448.lagrangeMatV_eq_conj_upperHitProb_revKernel`,
  `Papers.arxiv_2507_16448.upperHitProb_revKernel_eq_conj_lagrangeMatV`,
  `Papers.arxiv_2507_16448.statePathMeasure_ruinTime_surplus_eq_lagrangeMatV`.
* `Papers.arxiv_2507_16448.lagrangeMatQ_eq_smul_claimMatConv_of_unique`,
  `Papers.arxiv_2507_16448.lagrangeMatV_eq_smul_claimMatConv_of_unique`,
  `Papers.arxiv_2507_16448.upperHitProb_eq_smul_claimMatConv_of_unique`,
  `Papers.arxiv_2507_16448.twoStateClaimLaw_hittingTime_witness`.

## Source correspondence

Section 4.1 (`Multivariate Lagrangian inversion`, lines 322–387) and Appendix A2 (`Q(n, a) for
N = 1`, lines 659–681) of `BallotV5-Submitted.tex`
(`arXiv:2507.16448v1`):
* Corollary 1 (`\label{Cor:1}`, Eqs. `\eqref{eq:G}`–`\eqref{eq:B}`):
  `hasSum_lundbergG_pow_lagrangeMatQ`.
* Theorem 2 (`\label{Thm:Main}`, Eq. `\eqref{eq:Gtau}`): `upperHitProb_eq_lagrangeMatQ`,
  `upperHitProb_eq_lagrangeMatQ_of_le`.
* Corollary 2 (`\label{cor:rev}`, Eq. `\eqref{eq:revhitting}`): `hasSum_lundbergR_pow_lagrangeMatV`,
  `lagrangeMatV_eq_conj_upperHitProb_revKernel`, `upperHitProb_revKernel_eq_conj_lagrangeMatV`.
* Remark 4 and Appendix A2 (lines 380–386, 659–681): `leftGenMat_eq_rightGenMat_of_unique`,
  `lagrangeMatV_eq_lagrangeMatQ_of_unique`, `lagrangeMatQ_eq_smul_claimMatConv_of_unique`,
  `lagrangeMatV_eq_smul_claimMatConv_of_unique`, `upperHitProb_eq_smul_claimMatConv_of_unique`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_16448

/-! ### 1. Matrix-power Lagrange expansions and hitting-time distributions -/

section HittingTimeDistributions

private lemma matrix_powerSeries_coeff_pow_eq_zero_of_lt {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E E (PowerSeries ℝ)} (hA0 : ∀ i j : E, PowerSeries.constantCoeff (A i j) = 0) :
    ∀ (a k : ℕ), k < a → ∀ i j : E, PowerSeries.coeff k ((A ^ a) i j) = 0
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | a + 1, k, hk, i, j => by
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    by_cases hpq2 : pq.2 = 0
    · rw [hpq2, PowerSeries.coeff_zero_eq_constantCoeff, hA0 l j, mul_zero]
    · rw [matrix_powerSeries_coeff_pow_eq_zero_of_lt hA0 a pq.1 (by omega) i l, zero_mul]

private lemma coeff_one_formalGoodLagrange {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    PowerSeries.coeff 1 (formalGoodLagrange φ u) = MvPowerSeries.constantCoeff (φ u) := by
  rw [formalGoodLagrange_eq φ u, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.constantCoeff_subst (hasSubst_formalGoodLagrange φ)]
  have hc0 : ∀ s : σ, MvPowerSeries.constantCoeff (formalGoodLagrange φ s) = 0 := fun s ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero (),
      ← PowerSeries.coeff, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_formalGoodLagrange]
  rw [finsum_eq_single _ 0]
  · simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨w, hw⟩ := Finsupp.ne_iff.mp hd
    have hw0 : d w ≠ 0 := by simpa using hw
    rw [map_finsuppProd, Finsupp.prod,
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hw0) (by rw [map_pow, hc0 w, zero_pow hw0]),
      smul_zero]

private lemma goodLagrangeMat_formal_props {E : Type*} [Fintype E] [DecidableEq E]
    (φ : E × E → MvPowerSeries (E × E) ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ)
    {R : ℝ} (hR : 0 < R) (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E, Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0) :
    (∀ n : ℕ, goodLagrangeMat Φ n 0 = if n = 0 then 1 else 0) ∧
      (∀ {n a : ℕ}, n < a → goodLagrangeMat Φ n a = 0) ∧
      goodLagrangeMat Φ 1 1 = Matrix.of fun i j ↦ MvPowerSeries.constantCoeff (φ (i, j)) := by
  refine ⟨fun n ↦ ?_, fun {n a} h ↦ ?_, ?_⟩
  · ext i j
    rw [← matrix_pow_formalGoodLagrange_coeff φ Φ hR hφ_conv hφ_eval hφ0 0 n i j, pow_zero]
    by_cases hij : i = j <;> split_ifs with hn <;> simp [Matrix.one_apply, hij, hn]
  · ext i j
    rw [← matrix_pow_formalGoodLagrange_coeff φ Φ hR hφ_conv hφ_eval hφ0 a n i j]
    exact matrix_powerSeries_coeff_pow_eq_zero_of_lt
      (fun u v ↦ constantCoeff_formalGoodLagrange _ (u, v)) a n h i j
  · ext i j
    rw [← matrix_pow_formalGoodLagrange_coeff φ Φ hR hφ_conv hφ_eval hφ0 1 1 i j,
      pow_one, Matrix.of_apply, Matrix.of_apply, coeff_one_formalGoodLagrange]

/-- At level $a = 0$, `lagrangeMatQ κ n 0` equals $I$ at $n = 0$ and $0$ for $n > 0$. -/
theorem lagrangeMatQ_zero_right {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) (n : ℕ) :
    lagrangeMatQ κ n 0 = if n = 0 then 1 else 0 := by
  obtain ⟨hR, hc, he⟩ := convergesOnPolydisk_rightGenMatMvPowerSeries κ
  rw [lagrangeMatQ_def]
  exact (goodLagrangeMat_formal_props _ _ hR hc he fun p ↦ by
    rw [constantCoeff_rightGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne').1 n

/-- Formal degree bound: `lagrangeMatQ κ n a = 0` whenever $n < a$. -/
theorem lagrangeMatQ_eq_zero_of_lt {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) {n a : ℕ} (h : n < a) :
    lagrangeMatQ κ n a = 0 := by
  obtain ⟨hR, hc, he⟩ := convergesOnPolydisk_rightGenMatMvPowerSeries κ
  rw [lagrangeMatQ_def]
  exact (goodLagrangeMat_formal_props _ _ hR hc he fun p ↦ by
    rw [constantCoeff_rightGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne').2.1 h

/-- First-step evaluation `lagrangeMatQ κ 1 1 = claimMat κ 0`. -/
theorem lagrangeMatQ_one_one {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) :
    lagrangeMatQ κ 1 1 = claimMat κ 0 := by
  obtain ⟨hR, hc, he⟩ := convergesOnPolydisk_rightGenMatMvPowerSeries κ
  rw [lagrangeMatQ_def, (goodLagrangeMat_formal_props _ _ hR hc he fun p ↦ by
    rw [constantCoeff_rightGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne').2.2]
  ext i j; simp

/-- At level $a = 0$, `lagrangeMatV κ n 0` equals $I$ at $n = 0$ and $0$ for $n > 0$. -/
theorem lagrangeMatV_zero_right {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) (n : ℕ) :
    lagrangeMatV κ n 0 = if n = 0 then 1 else 0 := by
  obtain ⟨hR, hc, he⟩ := convergesOnPolydisk_leftGenMatMvPowerSeries κ
  rw [lagrangeMatV_def]
  exact (goodLagrangeMat_formal_props _ _ hR hc he fun p ↦ by
    rw [constantCoeff_leftGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne').1 n

/-- Formal degree bound: `lagrangeMatV κ n a = 0` whenever $n < a$. -/
theorem lagrangeMatV_eq_zero_of_lt {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) {n a : ℕ} (h : n < a) :
    lagrangeMatV κ n a = 0 := by
  obtain ⟨hR, hc, he⟩ := convergesOnPolydisk_leftGenMatMvPowerSeries κ
  rw [lagrangeMatV_def]
  exact (goodLagrangeMat_formal_props _ _ hR hc he fun p ↦ by
    rw [constantCoeff_leftGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne').2.1 h

/-- First-step evaluation `lagrangeMatV κ 1 1 = claimMat κ 0`. -/
theorem lagrangeMatV_one_one {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) :
    lagrangeMatV κ 1 1 = claimMat κ 0 := by
  obtain ⟨hR, hc, he⟩ := convergesOnPolydisk_leftGenMatMvPowerSeries κ
  rw [lagrangeMatV_def, (goodLagrangeMat_formal_props _ _ hR hc he fun p ↦ by
    rw [constantCoeff_leftGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne').2.2]
  ext i j; simp

private lemma upperHitProb_and_lundbergG_pow_lagrange {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) (a : ℕ) :
    (∀ n : ℕ, upperHitProb κ n a = lagrangeMatQ κ n a) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i j : E,
        HasSum (fun n : ℕ ↦ v ^ n * lagrangeMatQ κ n a i j) ((lundbergG κ v ^ a) i j) := by
  obtain ⟨hR_pos, hφ_conv, hφ_eval⟩ := convergesOnPolydisk_rightGenMatMvPowerSeries κ
  obtain ⟨hg0, hg_conv, hG_eval⟩ := univariateConvergesOn_lundbergGPowerSeries κ
  have hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (rightGenMatMvPowerSeries κ p) ≠ 0 :=
    fun p ↦ by rw [constantCoeff_rightGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne'
  have hC_sum : ∀ i j : E, Summable fun n : ℕ ↦ |upperHitProb κ n a i j| := fun i j ↦
    (summable_upperHitProb_mul_pow κ ⟨zero_le_one, le_rfl⟩ a i j).congr fun n ↦ by
      rw [one_pow, one_mul, abs_of_nonneg (upperHitProb_nonneg κ n a i j)]
  have hC_eval : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i j : E,
      HasSum (fun n : ℕ ↦ v ^ n * upperHitProb κ n a i j) ((lundbergG κ v ^ a) i j) :=
    fun v hv i j ↦ by
      rw [← upperHitTransform_eq_lundbergG_pow κ hv a]
      exact (summable_upperHitProb_mul_pow κ hv a i j).hasSum
  obtain ⟨hc, hsum⟩ := analytic_good_lagrange_matrix_pow_on_Icc hR_pos hφ_conv hφ_eval hφ0
    zero_lt_one hg0 hg_conv hG_eval zero_lt_one
    (fun v hv0 hv1 ↦ lundbergG_eq_smul_rightGenMat κ ⟨hv0, hv1.le⟩) a hC_sum hC_eval
  simp_rw [← lagrangeMatQ_def] at hc hsum
  exact ⟨hc, hsum⟩

/-- Entrywise multivariate Lagrange expansion of $\mathbf{G}_v^a$ on $v \in [0, 1]$. -/
theorem hasSum_lundbergG_pow_lagrangeMatQ_apply {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) (i j : E) :
    HasSum (fun n : ℕ ↦ v ^ n * lagrangeMatQ κ n a i j) ((lundbergG κ v ^ a) i j) :=
  (upperHitProb_and_lundbergG_pow_lagrange κ h0 a).2 v hv i j

/-- **Matrix-power multivariate Lagrange expansion of $\mathbf{G}_v^a$**: under
$\lambda_{ij}(0) > 0$ for all $i, j \in E$, for every $v \in [0, 1]$ and $a \in \mathbb{N}$,
$\sum_{n=0}^\infty v^n \bullet \mathbf{Q}(n, a) = \mathbf{G}_v^a$. -/
theorem hasSum_lundbergG_pow_lagrangeMatQ {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    HasSum (fun n : ℕ ↦ v ^ n • lagrangeMatQ κ n a) (lundbergG κ v ^ a) :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      hasSum_lundbergG_pow_lagrangeMatQ_apply κ h0 hv a i j

/-- `tsum` form of the multivariate Lagrange expansion of $\mathbf{G}_v^a$ on $v \in [0, 1]$. -/
theorem lundbergG_pow_eq_tsum_lagrangeMatQ {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    lundbergG κ v ^ a = ∑' n : ℕ, v ^ n • lagrangeMatQ κ n a :=
  (hasSum_lundbergG_pow_lagrangeMatQ κ h0 hv a).tsum_eq.symm

/-- **Upper hitting-time distribution via multivariate Good–Lagrange inversion**: under
$\lambda_{ij}(0) > 0$ for all $i, j \in E$, for all $n, a \in \mathbb{N}$,
$\mathbb{P}(\tau^+_a = n, J_{\tau^+_a}) = \mathbf{Q}(n, a)$. -/
theorem upperHitProb_eq_lagrangeMatQ {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j) (n a : ℕ) :
    upperHitProb κ n a = lagrangeMatQ κ n a :=
  (upperHitProb_and_lundbergG_pow_lagrange κ h0 a).1 n

/-- Upper hitting-time Good–Lagrange formula stated with the domain restriction $a \le n$. -/
theorem upperHitProb_eq_lagrangeMatQ_of_le {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {n a : ℕ} (_ha : a ≤ n) :
    upperHitProb κ n a = lagrangeMatQ κ n a :=
  upperHitProb_eq_lagrangeMatQ κ h0 n a

private lemma conj_upperHitProb_revKernel_and_lundbergR_pow_lagrange {E : Type*} [Fintype E]
    [DecidableEq E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (a : ℕ) :
    (∀ n : ℕ, (diagStat π)⁻¹ * (upperHitProb (revKernel κ π hπ hπ_pos) n a)ᵀ * diagStat π =
        lagrangeMatV κ n a) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i j : E,
        HasSum (fun n : ℕ ↦ v ^ n * lagrangeMatV κ n a i j)
          ((lundbergR κ π hπ hπ_pos v ^ a) i j) := by
  obtain ⟨hR_pos, hφ_conv, hφ_eval⟩ := convergesOnPolydisk_leftGenMatMvPowerSeries κ
  obtain ⟨hg0, hg_conv, hG_eval⟩ := univariateConvergesOn_lundbergRPowerSeries κ π hπ hπ_pos
  have hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (leftGenMatMvPowerSeries κ p) ≠ 0 :=
    fun p ↦ by rw [constantCoeff_leftGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne'
  let C : ℕ → Matrix E E ℝ :=
    fun n ↦ (diagStat π)⁻¹ * (upperHitProb (revKernel κ π hπ hπ_pos) n a)ᵀ * diagStat π
  have hC_apply : ∀ (n : ℕ) (i j : E),
      C n i j = (pmfVec π j / pmfVec π i) * upperHitProb (revKernel κ π hπ hπ_pos) n a j i :=
    fun n i j ↦ by
      dsimp only [C]; rw [diagStat_inv_mul_mul_diagStat_apply hπ_pos, Matrix.transpose_apply]
  have hC_sum : ∀ i j : E, Summable fun n : ℕ ↦ |C n i j| := fun i j ↦ by
    have hs := (summable_upperHitProb_mul_pow (revKernel κ π hπ hπ_pos)
      ⟨zero_le_one, le_rfl⟩ a j i).mul_left (pmfVec π j / pmfVec π i)
    refine Summable.congr hs fun n ↦ ?_
    have hnn : 0 ≤ C n i j := by
      rw [hC_apply]
      exact mul_nonneg (div_nonneg (pmfVec_nonneg π j) (hπ_pos i).le)
        (upperHitProb_nonneg _ n a j i)
    rw [abs_of_nonneg hnn, hC_apply, one_pow, one_mul]
  have hC_eval : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i j : E,
      HasSum (fun n : ℕ ↦ v ^ n * C n i j) ((lundbergR κ π hπ hπ_pos v ^ a) i j) :=
    fun v hv i j ↦ by
      rw [lundbergR_pow_apply κ π hπ hπ_pos hv a i j]
      have hs := (summable_upperHitProb_mul_pow (revKernel κ π hπ hπ_pos) hv a j i).hasSum.mul_left
        (pmfVec π j / pmfVec π i)
      refine hs.congr_fun fun n ↦ ?_; rw [hC_apply]; ring
  obtain ⟨hc, hsum⟩ := analytic_good_lagrange_matrix_pow_on_Icc hR_pos hφ_conv hφ_eval hφ0
    zero_lt_one hg0 hg_conv hG_eval zero_lt_one
    (fun v hv0 hv1 ↦ lundbergR_eq_smul_leftGenMat κ π hπ hπ_pos ⟨hv0, hv1.le⟩) a hC_sum hC_eval
  simp_rw [← lagrangeMatV_def] at hc hsum
  exact ⟨hc, hsum⟩

/-- Entrywise multivariate Lagrange expansion of $\mathbf{R}_v^a$ on $v \in [0, 1]$. -/
theorem hasSum_lundbergR_pow_lagrangeMatV_apply {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) (i j : E) :
    HasSum (fun n : ℕ ↦ v ^ n * lagrangeMatV κ n a i j) ((lundbergR κ π hπ hπ_pos v ^ a) i j) :=
  (conj_upperHitProb_revKernel_and_lundbergR_pow_lagrange κ h0 π hπ hπ_pos a).2 v hv i j

/-- **Matrix-power multivariate Lagrange expansion of $\mathbf{R}_v^a$**: under
$\lambda_{ij}(0) > 0$ for all $i, j \in E$, for every $v \in [0, 1]$ and $a \in \mathbb{N}$,
$\sum_{n=0}^\infty v^n \bullet \mathbf{V}(n, a) = \mathbf{R}_v^a$. -/
theorem hasSum_lundbergR_pow_lagrangeMatV {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    HasSum (fun n : ℕ ↦ v ^ n • lagrangeMatV κ n a) (lundbergR κ π hπ hπ_pos v ^ a) :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      hasSum_lundbergR_pow_lagrangeMatV_apply κ h0 π hπ hπ_pos hv a i j

/-- `tsum` form of the multivariate Lagrange expansion of $\mathbf{R}_v^a$ on $v \in [0, 1]$. -/
theorem lundbergR_pow_eq_tsum_lagrangeMatV {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    lundbergR κ π hπ hπ_pos v ^ a = ∑' n : ℕ, v ^ n • lagrangeMatV κ n a :=
  (hasSum_lundbergR_pow_lagrangeMatV κ h0 π hπ hπ_pos hv a).tsum_eq.symm

/-- Stationary diagonal-conjugation identity expressing `lagrangeMatV κ n a` in terms of the
time-reversed upper hitting probability matrix. -/
theorem lagrangeMatV_eq_conj_upperHitProb_revKernel {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (n a : ℕ) :
    lagrangeMatV κ n a =
      (diagStat π)⁻¹ * (upperHitProb (revKernel κ π hπ hπ_pos) n a)ᵀ * diagStat π :=
  ((conj_upperHitProb_revKernel_and_lundbergR_pow_lagrange κ h0 π hπ hπ_pos a).1 n).symm

/-- **Time-reversed upper hitting-time distribution via `lagrangeMatV`**: under
$\lambda_{ij}(0) > 0$ for all $i, j \in E$,
$\mathbb{P}(\widetilde{\tau}^+_a = n, \widetilde{J}_{\widetilde{\tau}^+_a}) =
\Delta_{\boldsymbol{\pi}}^{-1} \mathbf{V}(n, a)^\top \Delta_{\boldsymbol{\pi}}$. -/
theorem upperHitProb_revKernel_eq_conj_lagrangeMatV {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (n a : ℕ) :
    upperHitProb (revKernel κ π hπ hπ_pos) n a =
      (diagStat π)⁻¹ * (lagrangeMatV κ n a)ᵀ * diagStat π := by
  ext i j
  rw [diagStat_inv_mul_mul_diagStat_apply hπ_pos, Matrix.transpose_apply,
    lagrangeMatV_eq_conj_upperHitProb_revKernel κ h0 π hπ hπ_pos n a,
    diagStat_inv_mul_mul_diagStat_apply hπ_pos, Matrix.transpose_apply]
  have hnei : pmfVec π i ≠ 0 := (hπ_pos i).ne'
  have hnej : pmfVec π j ≠ 0 := (hπ_pos j).ne'
  field_simp [hnei, hnej]

/-- **Zero-surplus finite-horizon survival and terminal-surplus formula via `lagrangeMatV`**: under
$\lambda_{ab}(0) > 0$ for all $a, b \in E$, for every $k \in \mathbb{N}$, $x \ge 1$, and
$i, j \in E$,
$\mathbb{P}_i(\tau^-_0 \ge k + 1, X^0_k = x, J_k = j) = \mathbf{V}(k, x)_{ij}$. -/
theorem statePathMeasure_ruinTime_surplus_eq_lagrangeMatV {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ a b : E, 0 < claimMat κ 0 a b)
    (k : ℕ) {x : ℕ} (hx : 1 ≤ x) (i j : E) :
    (statePathMeasure κ i
        {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ surplus 0 ω k = (x : ℤ) ∧
          envState ω k = j}).toReal =
      lagrangeMatV κ k x i j := by
  let _ : Nonempty E := ⟨i⟩
  let π : PMF E := stationaryPMF κ h0
  have hπ : IsStationary κ π := isStationary_stationaryPMF κ h0
  have hπ_pos : ∀ l : E, 0 < pmfVec π l := pmfVec_pos_of_isStationary h0 hπ
  rw [statePathMeasure_ruinTime_surplus_eq_conj_upperHitProb κ π hπ hπ_pos k hx i j,
    ← lagrangeMatV_eq_conj_upperHitProb_revKernel κ h0 π hπ hπ_pos k x]

end HittingTimeDistributions

/-! ### 2. Scalar (`[Unique E]`, $N = 1$) coincidence and Kemperman convolution formula -/

section ScalarUniqueCase

/-- On a one-element modulating state space (`[Unique E]`), `leftGenMat κ = rightGenMat κ`. -/
theorem leftGenMat_eq_rightGenMat_of_unique {E : Type*} [Fintype E] [DecidableEq E] [Unique E]
    (κ : E → PMF (ℕ × E)) :
    leftGenMat κ = rightGenMat κ := by
  ext M i j
  rw [leftGenMat_apply, rightGenMat_apply]
  refine tsum_congr fun m ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique, Fintype.sum_unique]
  rw [Unique.eq_default i, Unique.eq_default j]
  exact mul_comm _ _

/-- On a one-element modulating state space (`[Unique E]`), `gammaRight κ = gammaLeft κ`. -/
theorem gammaRight_eq_gammaLeft_of_unique {E : Type*} [Fintype E] [DecidableEq E] [Unique E]
    (κ : E → PMF (ℕ × E)) :
    gammaRight κ = gammaLeft κ := by
  rw [gammaRight_def, gammaLeft_def, leftGenMat_eq_rightGenMat_of_unique]

/-- On a one-element modulating state space (`[Unique E]`),
`lagrangeMatC κ x a = lagrangeMatB κ x a`. -/
theorem lagrangeMatC_eq_lagrangeMatB_of_unique {E : Type*} [Fintype E] [DecidableEq E] [Unique E]
    (κ : E → PMF (ℕ × E)) (x : E × E → ℕ) (a : ℕ) :
    lagrangeMatC κ x a = lagrangeMatB κ x a := by
  rw [lagrangeMatC_def, lagrangeMatB_def, leftGenMat_eq_rightGenMat_of_unique]

/-- On a one-element modulating state space (`[Unique E]`),
`lagrangeMatV κ n a = lagrangeMatQ κ n a`. -/
theorem lagrangeMatV_eq_lagrangeMatQ_of_unique {E : Type*} [Fintype E] [DecidableEq E] [Unique E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) :
    lagrangeMatV κ n a = lagrangeMatQ κ n a := by
  rw [lagrangeMatV_def, lagrangeMatQ_def, leftGenMat_eq_rightGenMat_of_unique]

private lemma pderiv_pow_succ_mvPowerSeries {σ : Type*} (u : σ) (P : MvPowerSeries σ ℝ) :
    ∀ m : ℕ, MvPowerSeries.pderiv u (P ^ (m + 1)) =
      ((m + 1 : ℕ) : ℝ) • (P ^ m * MvPowerSeries.pderiv u P)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ P (m + 1), Derivation.leibniz, pderiv_pow_succ_mvPowerSeries u P m]
    simp only [smul_eq_mul, Algebra.mul_smul_comm]
    rw [← mul_assoc P (P ^ m), ← pow_succ' P m,
      show P ^ (m + 1) * MvPowerSeries.pderiv u P +
          ((m + 1 : ℕ) : ℝ) • (P ^ (m + 1) * MvPowerSeries.pderiv u P) =
        (1 + ((m + 1 : ℕ) : ℝ)) • (P ^ (m + 1) * MvPowerSeries.pderiv u P) by
        rw [add_smul, one_smul]]
    congr 1; push_cast; ring

private lemma coeff_X_pow_mul_single {σ : Type*} (u : σ) (Q : MvPowerSeries σ ℝ)
    {m k : ℕ} (hmk : m ≤ k) :
    MvPowerSeries.coeff (Finsupp.single u k) (MvPowerSeries.X u ^ m * Q) =
      MvPowerSeries.coeff (Finsupp.single u (k - m)) Q := by
  have hmon : (MvPowerSeries.X u : MvPowerSeries σ ℝ) ^ m =
      MvPowerSeries.monomial (Finsupp.single u m) 1 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.monomial_pow, one_pow]
    congr 1; ext v; simp
  have hsplit : Finsupp.single u k = Finsupp.single u m + Finsupp.single u (k - m) := by
    rw [← Finsupp.single_add, Nat.add_sub_cancel' hmk]
  rw [hmon, hsplit, MvPowerSeries.coeff_monomial_mul, one_mul, ite_eq_left le_self_add,
    add_tsub_cancel_left]

private lemma coeff_X_mul_pderiv_single {σ : Type*} (u : σ) (Q : MvPowerSeries σ ℝ) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single u k)
        (MvPowerSeries.X u * MvPowerSeries.pderiv u Q) =
      (k : ℝ) * MvPowerSeries.coeff (Finsupp.single u k) Q := by
  cases k with
  | zero => simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ r =>
    have h1 := coeff_X_pow_mul_single u (MvPowerSeries.pderiv u Q) (Nat.le_add_left 1 r)
    rw [pow_one, Nat.add_sub_cancel] at h1
    rw [h1, MvPowerSeries.coeff_pderiv, ← Finsupp.single_add]
    simp only [Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]; ring

private lemma matrixVar_pow_unique {E : Type*} [Fintype E] [DecidableEq E] [Unique E] :
    ∀ a : ℕ, ((matrixVarMvPowerSeries E ^ a) default default) =
      (MvPowerSeries.X ((default : E), (default : E))) ^ a
  | 0 => by rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | a + 1 => by
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, matrixVar_pow_unique a, pow_succ,
      matrixVarMvPowerSeries_def, Matrix.of_apply]

private lemma coeff_rightGenMatMvPowerSeries_pow_unique {E : Type*} [Fintype E] [DecidableEq E]
    [Unique E] (κ : E → PMF (ℕ × E)) :
    ∀ (m k : ℕ),
      MvPowerSeries.coeff (Finsupp.single ((default : E), (default : E)) k)
          (rightGenMatMvPowerSeries κ (default, default) ^ m) =
        claimMatConv κ m k default default
  | 0, k => by
    rw [pow_zero, claimMatConv_zero, MvPowerSeries.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hne : Finsupp.single ((default : E), (default : E)) k ≠ 0 :=
        fun h ↦ hk0 (by simpa using congrArg (fun f : E × E →₀ ℕ ↦ f (default, default)) h)
      simp [hk0, hne]
  | m + 1, k => by
    let _ : Unique (E × E) :=
      ⟨⟨(default, default)⟩, fun p ↦ Prod.ext (Unique.eq_default p.1) (Unique.eq_default p.2)⟩
    let e₀ : E := default
    let p₀ : E × E := (e₀, e₀)
    have hφ1 : ∀ j : ℕ, MvPowerSeries.coeff (Finsupp.single p₀ j)
        (rightGenMatMvPowerSeries κ p₀) = claimMat κ j e₀ e₀ := fun j ↦ by
      rw [coeff_rightGenMatMvPowerSeries, Fintype.sum_unique, Fintype.sum_unique]
      have hdd : (default : E × E) = p₀ := rfl
      rw [hdd, Finsupp.single_eq_same]
      change claimMat κ j e₀ e₀ *
          MvPowerSeries.coeff (Finsupp.single p₀ j)
            ((matrixVarMvPowerSeries E ^ j) e₀ e₀) = claimMat κ j e₀ e₀
      rw [matrixVar_pow_unique j]
      have hc := coeff_X_pow_mul_single p₀ (1 : MvPowerSeries (E × E) ℝ) (le_refl j)
      rw [mul_one, Nat.sub_self, Finsupp.single_zero,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] at hc
      rw [hc, mul_one]
    have hbij : (∑ pq ∈ Finset.antidiagonal (Finsupp.single p₀ k),
          MvPowerSeries.coeff pq.1 (rightGenMatMvPowerSeries κ p₀ ^ m) *
            MvPowerSeries.coeff pq.2 (rightGenMatMvPowerSeries κ p₀)) =
        ∑ j ∈ Finset.range (k + 1),
          MvPowerSeries.coeff (Finsupp.single p₀ (k - j)) (rightGenMatMvPowerSeries κ p₀ ^ m) *
            MvPowerSeries.coeff (Finsupp.single p₀ j) (rightGenMatMvPowerSeries κ p₀) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ (Finsupp.single p₀ (k - j), Finsupp.single p₀ j))
        ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro j hj
        rw [Finset.mem_antidiagonal, ← Finsupp.single_add,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      · intro j₁ _ j₂ _ h
        simpa using congrArg (fun f : E × E →₀ ℕ ↦ f p₀) (congrArg Prod.snd h)
      · intro pq hpq
        rw [Finset.mem_antidiagonal] at hpq
        have hsum_p₀ : pq.1 p₀ + pq.2 p₀ = k := by
          simpa [p₀] using congrArg (fun f : E × E →₀ ℕ ↦ f p₀) hpq
        have heq_single : ∀ f : E × E →₀ ℕ, f = Finsupp.single p₀ (f p₀) := fun f ↦
          Finsupp.ext fun q ↦ by rw [Subsingleton.elim q p₀]; simp
        refine ⟨pq.2 p₀, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext (by rw [show k - pq.2 p₀ = pq.1 p₀ by omega, ← heq_single pq.1])
          (heq_single pq.2).symm
    rw [pow_succ, MvPowerSeries.coeff_mul, claimMatConv_succ, Matrix.sum_apply, hbij]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_rightGenMatMvPowerSeries_pow_unique κ m (k - j), hφ1 j, Matrix.mul_apply,
      Fintype.sum_unique]

/-- **Scalar ($N = 1$) closed-form evaluation of `lagrangeMatQ`** (Kemperman's formula): on a
one-element modulating state space (`[Unique E]`) with $\lambda(0) > 0$, for all $n \ge 1$ and
$a \le n$, $\mathbf{Q}(n, a) = \frac{a}{n} \lambda^{*n}(n - a)$. -/
theorem lagrangeMatQ_eq_smul_claimMatConv_of_unique
    {E : Type*} [Fintype E] [DecidableEq E] [Unique E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    lagrangeMatQ κ n a = ((a : ℝ) / (n : ℝ)) • claimMatConv κ n (n - a) := by
  let _ : Unique (E × E) :=
    ⟨⟨(default, default)⟩, fun p ↦ Prod.ext (Unique.eq_default p.1) (Unique.eq_default p.2)⟩
  let e₀ : E := default
  let p₀ : E × E := (e₀, e₀)
  let φ : E × E → MvPowerSeries (E × E) ℝ := rightGenMatMvPowerSeries κ
  obtain ⟨hR_pos, hφ_conv, hφ_eval⟩ := convergesOnPolydisk_rightGenMatMvPowerSeries κ
  have hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0 :=
    fun p ↦ by rw [constantCoeff_rightGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne'
  let x₀ : E × E → ℕ := fun _ ↦ n
  have hmi : multiIndices E n = {x₀} := by
    ext x
    rw [mem_multiIndices, Finset.mem_singleton, Fintype.sum_unique]
    refine ⟨fun hx ↦ funext fun p ↦ ?_, fun hx ↦ by rw [hx]⟩
    rw [Subsingleton.elim p default]; exact hx
  have hd_eq : Finsupp.equivFunOnFinite.symm x₀ = Finsupp.single p₀ n :=
    Finsupp.ext fun q ↦ by rw [Subsingleton.elim q p₀]; simp [x₀]
  have hfac_prod : (∏ p : E × E, (Nat.factorial (x₀ p) : ℝ)) = (Nat.factorial n : ℝ) := by
    rw [Fintype.prod_unique]
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hQ_coeff : lagrangeMatQ κ n a e₀ e₀ =
      MvPowerSeries.coeff (Finsupp.single p₀ n)
        (((matrixVarMvPowerSeries E ^ a) e₀ e₀) * (1 - formalGamma φ).det *
          ∏ p : E × E, φ p ^ x₀ p) := by
    rw [lagrangeMatQ_apply, lagrangeRho_def, goodLagrangeRho_def, hmi, Finset.sum_singleton,
      goodLagrangeB_eq_factorial_mul_coeff
        ((matrixVarMvPowerSeries E ^ a) e₀ e₀) φ (fun M ↦ (M ^ a) e₀ e₀) (rightGenMat κ)
        hR_pos (convergesOnPolydisk_matrixVar_pow hR_pos a e₀ e₀).1 hφ_conv
        (fun M hM ↦ ((convergesOnPolydisk_matrixVar_pow hR_pos a e₀ e₀).2 M hM).symm)
        hφ_eval hφ0 x₀,
      hfac_prod, hd_eq, mul_div_cancel_left₀ _ hfac_ne]
  have hprod_φ : (∏ p : E × E, φ p ^ x₀ p) = φ p₀ ^ n := by rw [Fintype.prod_unique]; rfl
  have hdet_φ : (1 - formalGamma φ).det =
      1 - MvPowerSeries.X p₀ * MvPowerSeries.pderiv p₀ (φ p₀) * invPhi φ p₀ := by
    rw [Matrix.det_unique]
    have hd : (default : E × E) = p₀ := rfl
    rw [hd, Matrix.sub_apply, Matrix.one_apply_eq, formalGamma_apply]
  have hn_sub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hdet_mul : (1 - formalGamma φ).det * φ p₀ ^ n =
      φ p₀ ^ n - MvPowerSeries.X p₀ * (φ p₀ ^ (n - 1) * MvPowerSeries.pderiv p₀ (φ p₀)) := by
    have hpow_split : φ p₀ ^ n = φ p₀ * φ p₀ ^ (n - 1) := by
      conv_lhs => rw [← hn_sub, pow_succ']
    calc (1 - formalGamma φ).det * φ p₀ ^ n
        = φ p₀ ^ n - (MvPowerSeries.X p₀ * MvPowerSeries.pderiv p₀ (φ p₀)) *
            ((invPhi φ p₀ * φ p₀) * φ p₀ ^ (n - 1)) := by
          rw [hdet_φ, sub_mul, one_mul, hpow_split]; ring
      _ = φ p₀ ^ n - MvPowerSeries.X p₀ *
            (φ p₀ ^ (n - 1) * MvPowerSeries.pderiv p₀ (φ p₀)) := by
          rw [invPhi_mul_cancel hφ0 p₀, one_mul]; ring
  have hpderiv_pow : MvPowerSeries.pderiv p₀ (φ p₀ ^ n) =
      (n : ℝ) • (φ p₀ ^ (n - 1) * MvPowerSeries.pderiv p₀ (φ p₀)) := by
    have hp := pderiv_pow_succ_mvPowerSeries p₀ (φ p₀) (n - 1)
    rwa [hn_sub] at hp
  have hsmul_ser :
      (n : ℝ) • (((matrixVarMvPowerSeries E ^ a) e₀ e₀) * (1 - formalGamma φ).det *
          ∏ p : E × E, φ p ^ x₀ p) =
        (n : ℝ) • (MvPowerSeries.X p₀ ^ a * φ p₀ ^ n) -
          MvPowerSeries.X p₀ ^ a * (MvPowerSeries.X p₀ * MvPowerSeries.pderiv p₀ (φ p₀ ^ n)) := by
    rw [matrixVar_pow_unique a, mul_assoc, hprod_φ, hdet_mul, mul_sub, smul_sub, hpderiv_pow,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_n : (n : ℝ) * lagrangeMatQ κ n a e₀ e₀ =
      (a : ℝ) * claimMatConv κ n (n - a) e₀ e₀ := by
    rw [hQ_coeff]
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single p₀ n)) hsmul_ser
    rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul,
      coeff_X_pow_mul_single p₀ (φ p₀ ^ n) ha,
      coeff_X_pow_mul_single p₀ (MvPowerSeries.X p₀ * MvPowerSeries.pderiv p₀ (φ p₀ ^ n)) ha,
      coeff_X_mul_pderiv_single p₀ (φ p₀ ^ n) (n - a),
      coeff_rightGenMatMvPowerSeries_pow_unique κ n (n - a),
      Nat.cast_sub ha] at hc
    linarith
  ext i j
  rw [Subsingleton.elim i e₀, Subsingleton.elim j e₀, Matrix.smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ hn_ne (by rw [hmul_n]; field_simp [hn_ne])

/-- Scalar ($N = 1$) closed-form evaluation of `lagrangeMatV`:
$\mathbf{V}(n, a) = \frac{a}{n} \lambda^{*n}(n - a)$ for $1 \le n$ and $a \le n$. -/
theorem lagrangeMatV_eq_smul_claimMatConv_of_unique
    {E : Type*} [Fintype E] [DecidableEq E] [Unique E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    lagrangeMatV κ n a = ((a : ℝ) / (n : ℝ)) • claimMatConv κ n (n - a) := by
  rw [lagrangeMatV_eq_lagrangeMatQ_of_unique,
    lagrangeMatQ_eq_smul_claimMatConv_of_unique κ h0 hn ha]

/-- Scalar ($N = 1$) Kemperman upper hitting-time formula for the unmodulated compound binomial
model: $\mathbb{P}(\tau^+_a = n) = \frac{a}{n} \lambda^{*n}(n - a)$ for $1 \le n$ and $a \le n$. -/
theorem upperHitProb_eq_smul_claimMatConv_of_unique
    {E : Type*} [Fintype E] [DecidableEq E] [Unique E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    upperHitProb κ n a = ((a : ℝ) / (n : ℝ)) • claimMatConv κ n (n - a) := by
  rw [upperHitProb_eq_lagrangeMatQ κ h0, lagrangeMatQ_eq_smul_claimMatConv_of_unique κ h0 hn ha]

end ScalarUniqueCase

/-! ### 3. Joint non-vacuity witness on `Fin 2` (`twoStateClaimLaw`) -/

section NonVacuityWitness

/-- Joint non-vacuity witness on `Fin 2`: `twoStateClaimLaw` simultaneously instantiates the
right and left matrix-power Good–Lagrange expansions, the forward and time-reversed upper
hitting-time Good–Lagrange formulas, and non-zero concrete matrix entries. -/
theorem twoStateClaimLaw_hittingTime_witness :
    ∃ (π : PMF (Fin 2)) (hπ : IsStationary twoStateClaimLaw π)
      (hπ_pos : ∀ i : Fin 2, 0 < pmfVec π i),
      (∀ i j : Fin 2, 0 < claimMat twoStateClaimLaw 0 i j) ∧
        0 < claimMat twoStateClaimLaw 1 0 0 ∧
        (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ a : ℕ,
          HasSum (fun n : ℕ ↦ v ^ n • lagrangeMatQ twoStateClaimLaw n a)
            (lundbergG twoStateClaimLaw v ^ a)) ∧
        (∀ n a : ℕ, upperHitProb twoStateClaimLaw n a = lagrangeMatQ twoStateClaimLaw n a) ∧
        (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ a : ℕ,
          HasSum (fun n : ℕ ↦ v ^ n • lagrangeMatV twoStateClaimLaw n a)
            (lundbergR twoStateClaimLaw π hπ hπ_pos v ^ a)) ∧
        (∀ n a : ℕ,
          upperHitProb (revKernel twoStateClaimLaw π hπ hπ_pos) n a =
            (diagStat π)⁻¹ * (lagrangeMatV twoStateClaimLaw n a)ᵀ * diagStat π) ∧
        lagrangeMatQ twoStateClaimLaw 1 1 0 0 = 1 / 2 ∧
        lagrangeMatV twoStateClaimLaw 1 1 0 0 = 1 / 2 := by
  have h0 := twoStateClaimLaw_properties.1
  have hc1 := twoStateClaimLaw_properties.2.2.1
  let π : PMF (Fin 2) := stationaryPMF twoStateClaimLaw h0
  have hπ : IsStationary twoStateClaimLaw π := isStationary_stationaryPMF twoStateClaimLaw h0
  have hπ_pos : ∀ i : Fin 2, 0 < pmfVec π i := pmfVec_pos_of_isStationary h0 hπ
  have hc00 : claimMat twoStateClaimLaw 0 0 0 = 1 / 2 := by
    have hw00 : twoStateWeights 0 (0, 0) = ENNReal.ofReal (1 / 2) := rfl
    change (twoStateWeights 0 (0, 0)).toReal = 1 / 2
    rw [hw00, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨π, hπ, hπ_pos, h0, hc1,
    fun _ hv a ↦ hasSum_lundbergG_pow_lagrangeMatQ twoStateClaimLaw h0 hv a,
    upperHitProb_eq_lagrangeMatQ twoStateClaimLaw h0,
    fun _ hv a ↦ hasSum_lundbergR_pow_lagrangeMatV twoStateClaimLaw h0 π hπ hπ_pos hv a,
    upperHitProb_revKernel_eq_conj_lagrangeMatV twoStateClaimLaw h0 π hπ hπ_pos,
    by rw [lagrangeMatQ_one_one twoStateClaimLaw h0, hc00],
    by rw [lagrangeMatV_one_one twoStateClaimLaw h0, hc00]⟩

end NonVacuityWitness

end Papers.arxiv_2507_16448
