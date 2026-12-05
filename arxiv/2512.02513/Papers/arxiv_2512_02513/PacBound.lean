module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Carlo Fischione,
   "Decentralized Fairness Aware Multi Task Federated Learning for VR Network", arXiv:2512.02513
   (v1), https://arxiv.org/abs/2512.02513. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02513.Defs
public import Papers.arxiv_2512_02513.Symmetrization

/-!
# Decentralized Fairness-Aware Multi-Task Federated Learning: Main PAC Bound

Complete formalization of Theorem 1 and Appendix A of Tharakan and Fischione, *Decentralized
Fairness Aware Multi Task Federated Learning for VR Network* (`arXiv:2512.02513v1`, `main.tex`
lines 228–285 and 407–502):

1. **Discrepancy decomposition (`agnosticLoss_le_weightedCrossLoss_add_discrepancy`)**:
   decomposes $\theta_{\Phi, \mathbf{w}} - \theta_{\Phi, \mathbf{w}, \bm{\alpha}}$ via row
   stochasticity of $\bm{\alpha}$ and bounds each discrepancy term by $v_{b,i}$.
2. **Simplex $\ell_1$ covering existence, polynomial bound, and Lipschitz approximation
   (`exists_isL1Cover_of_subset_simplexSet`, `one_le_minL1CoverCard`, `minL1CoverCard_le_pow`,
   `l1Cover_approximation_weightedCrossLoss`)**: partitions $[0, 1]^B$ into
   $(\lceil B/\epsilon \rceil + 1)^B$ cells of diameter $< \epsilon$ (quantifying Remark 1) and
   bounds the $\ell_1$ perturbation of the excess risk on $\Delta_B$.
3. **Union bound and main PAC theorem (`dmtfl_pac_bound_cover`, `dmtfl_pac_bound`,
   `dmtfl_minimax_pac_bound`)**: combines the finite union bound over a minimum $\epsilon$-cover
   with heterogeneous McDiarmid concentration and multi-source Rademacher symmetrization.
4. **Source erratum witness (`exists_pacPenaltyLiteral_lt_pacPenalty`)**: concrete witness proving
   `pacPenaltyLiteral < pacPenalty` due to the missing $m_i$ sample-count factor in Eq. (4).
5. **Intended-domain VR FOV non-vacuity witnesses (`exists_vrFov_dmtfl_pac_witness`,
   `exists_vrFov_dmtfl_pac_witness_three_bs`)**: concrete VR field-of-view caching instances with
   bounded `vrFovSampleLoss`, distinct base-station probability distributions, and simplex weights
   jointly satisfying all PAC bound hypotheses.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_02513

private lemma mem_simplexSet_iff {B : ℕ} {w : Fin B → ℝ} :
    w ∈ simplexSet B ↔ IsSimplexWeight w := by
  rw [simplexSet_eq_range_stdSimplex, isSimplexWeight_iff]
  simp only [Convexity.StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff, Set.mem_iInter]
  rfl

/-! ### 1. Discrepancy Decomposition Bound -/

section DiscrepancyDecomposition

variable {B : ℕ}

/-- **Discrepancy decomposition bound** (`main.tex` lines 415–433):
for any simplex weight `w`, row-stochastic mixing matrix `α`, and policy tuple `Φ` in `𝒞`,
$\theta_{\Phi, \mathbf{w}} \le \theta_{\Phi, \mathbf{w}, \bm{\alpha}} +
  \sum_{b,i=1}^B w_b \alpha_{b,i} v_{b,i}$. -/
theorem agnosticLoss_le_weightedCrossLoss_add_discrepancy
    {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ b, IsProbabilityMeasure (μ b)]
    {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H)
    {𝒞 : Set C} (hint : ∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2) (μ b))
    {Φ : Fin B → C} (hΦ : ∀ b, Φ b ∈ 𝒞)
    {w : Fin B → ℝ} (hw : IsSimplexWeight w)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    agnosticLoss μ h ℓ Φ w ≤
      weightedCrossLoss μ h ℓ Φ w α +
        ∑ b : Fin B, ∑ i : Fin B, w b * α b i * bsDiscrepancy μ h ℓ 𝒞 b i := by
  rw [agnosticLoss_def, weightedCrossLoss_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hw_nonneg : 0 ≤ w b := (isSimplexWeight_iff.mp hw).1 b
  have hα_row := isMixingMatrix_iff.mp hα b
  have hsplit : w b * expectedBsLoss (μ b) h ℓ (Φ b) =
      (∑ i : Fin B, w b * α b i * expectedBsLoss (μ i) h ℓ (Φ b)) +
        ∑ i : Fin B, w b * α b i *
          (expectedBsLoss (μ b) h ℓ (Φ b) - expectedBsLoss (μ i) h ℓ (Φ b)) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin B,
        w b * α b i * expectedBsLoss (μ i) h ℓ (Φ b) +
          w b * α b i * (expectedBsLoss (μ b) h ℓ (Φ b) - expectedBsLoss (μ i) h ℓ (Φ b)) =
        (w b * expectedBsLoss (μ b) h ℓ (Φ b)) * α b i := fun i ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, hα_row.2, mul_one]
  rw [hsplit]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw_nonneg (hα_row.1 i))
  exact (le_abs_self _).trans (abs_expectedBsLoss_sub_le_bsDiscrepancy hℓ hint (hΦ b) b i)

end DiscrepancyDecomposition

/-! ### 2. Simplex $\ell_1$ Covering Existence, Polynomial Bound, and Lipschitz Approximation -/

section SimplexCoverAndLipschitz

variable {B : ℕ}

private def simplexGridCell (K : ℕ) (z : Fin B → ℝ) (b : Fin B) : Fin (K + 1) :=
  ⟨min K (Nat.floor (z b * (K + 1 : ℝ))), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

private lemma simplexGridCell_bounds {K : ℕ} {z : Fin B → ℝ} (hz : z ∈ simplexSet B)
    (b : Fin B) :
    ((simplexGridCell K z b : ℕ) : ℝ) ≤ z b * (K + 1 : ℝ) ∧
      z b * (K + 1 : ℝ) ≤ ((simplexGridCell K z b : ℕ) : ℝ) + 1 := by
  have hmem : z b ∈ Icc (0 : ℝ) 1 := IsSimplexWeight.mem_Icc (mem_simplexSet_iff.mp hz) b
  have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hprod_nonneg : 0 ≤ z b * (K + 1 : ℝ) := mul_nonneg hmem.1 hK1_pos.le
  have hprod_le : z b * (K + 1 : ℝ) ≤ (K + 1 : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hmem.2 hK1_pos.le
  have hfl_le : (Nat.floor (z b * (K + 1 : ℝ)) : ℝ) ≤ z b * (K + 1 : ℝ) :=
    Nat.floor_le hprod_nonneg
  have hlt_fl : z b * (K + 1 : ℝ) < (Nat.floor (z b * (K + 1 : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  simp only [simplexGridCell]
  by_cases hle : Nat.floor (z b * (K + 1 : ℝ)) ≤ K
  · rw [Nat.min_eq_right hle]
    exact ⟨hfl_le, hlt_fl.le⟩
  · push Not at hle
    rw [Nat.min_eq_left hle.le]
    have hK_le : (K : ℝ) ≤ z b * (K + 1 : ℝ) :=
      le_trans (Nat.cast_le.mpr hle.le) hfl_le
    exact ⟨hK_le, hprod_le⟩

private lemma l1Dist_lt_of_simplexGridCell_eq {ε : ℝ} (hε : 0 < ε)
    {z₁ z₂ : Fin B → ℝ} (hz₁ : z₁ ∈ simplexSet B) (hz₂ : z₂ ∈ simplexSet B)
    (hcell : simplexGridCell (Nat.ceil ((B : ℝ) / ε)) z₁ =
      simplexGridCell (Nat.ceil ((B : ℝ) / ε)) z₂) :
    l1Dist z₁ z₂ < ε := by
  set K := Nat.ceil ((B : ℝ) / ε)
  have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hcoord : ∀ b : Fin B, |z₁ b - z₂ b| ≤ 1 / (K + 1 : ℝ) := by
    intro b
    have h1 := simplexGridCell_bounds (K := K) hz₁ b
    have h2 := simplexGridCell_bounds (K := K) hz₂ b
    have hcb : (simplexGridCell K z₁ b : ℕ) = (simplexGridCell K z₂ b : ℕ) :=
      congrArg Fin.val (congrFun hcell b)
    rw [← hcb] at h2
    have habs : |(z₁ b - z₂ b) * (K + 1 : ℝ)| ≤ 1 := by
      rw [sub_mul, abs_le]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [abs_mul, abs_of_pos hK1_pos] at habs
    exact (le_div_iff₀ hK1_pos).mpr habs
  have hsum : l1Dist z₁ z₂ ≤ (B : ℝ) / (K + 1 : ℝ) := by
    rw [l1Dist_def]
    calc
      ∑ b : Fin B, |z₁ b - z₂ b| ≤ ∑ _b : Fin B, (1 / (K + 1 : ℝ)) :=
        Finset.sum_le_sum fun b _ ↦ hcoord b
      _ = (B : ℝ) / (K + 1 : ℝ) := by
        simp [div_eq_mul_inv]
  have hceil : (B : ℝ) / ε ≤ (K : ℝ) := Nat.le_ceil _
  have hB_lt : (B : ℝ) < (K + 1 : ℝ) * ε := by
    have h1 : (B : ℝ) ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    linarith
  exact hsum.trans_lt ((div_lt_iff₀ hK1_pos).mpr (by linarith))

/-- **Existence and polynomial size bound for finite $\ell_1$ $\epsilon$-covers of simplex subsets**
(`main.tex` lines 228–238 and Remark 1): every subset `Λ ⊆ simplexSet B` admits a finite
$\epsilon$-cover `C` with `C.card ≤ (Nat.ceil (B / ε) + 1) ^ B`. -/
theorem exists_isL1Cover_of_subset_simplexSet {Λ : Set (Fin B → ℝ)}
    (hΛ : Λ ⊆ simplexSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (Fin B → ℝ), IsL1Cover Λ C ε ∧ C.card ≤ (Nat.ceil ((B : ℝ) / ε) + 1) ^ B := by
  classical
  set K := Nat.ceil ((B : ℝ) / ε)
  let G_ne : Finset (Fin B → Fin (K + 1)) :=
    Finset.univ.filter fun g ↦ ∃ z ∈ Λ, simplexGridCell K z = g
  let rep (g : Fin B → Fin (K + 1)) : Fin B → ℝ :=
    if hg : ∃ z ∈ Λ, simplexGridCell K z = g then Classical.choose hg else 0
  refine ⟨G_ne.image rep, ?_, ?_⟩
  · rw [isL1Cover_iff]
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨g, hg, rfl⟩
      have hex : ∃ z ∈ Λ, simplexGridCell K z = g := (Finset.mem_filter.mp hg).2
      simp only [rep, hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    · intro z hz
      set g := simplexGridCell K z
      have hex : ∃ z' ∈ Λ, simplexGridCell K z' = g := ⟨z, hz, rfl⟩
      have hg : g ∈ G_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hex⟩
      refine ⟨rep g, Finset.mem_image_of_mem rep hg, ?_⟩
      simp only [rep, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      exact l1Dist_lt_of_simplexGridCell_eq hε (hΛ hz) (hΛ hspec.1) hspec.2.symm
  · calc
      (G_ne.image rep).card ≤ G_ne.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin B → Fin (K + 1))).card := Finset.card_filter_le _ _
      _ = (K + 1) ^ B := by simp

/-- Positivity of `minL1CoverCard Λ ε` for any nonempty subset `Λ ⊆ simplexSet B` and `0 < ε`. -/
theorem one_le_minL1CoverCard {Λ : Set (Fin B → ℝ)}
    (hΛ : Λ ⊆ simplexSet B) (hΛne : Λ.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ minL1CoverCard Λ ε := by
  obtain ⟨C₀, hC₀, _⟩ := exists_isL1Cover_of_subset_simplexSet hΛ hε
  obtain ⟨C, hC, hcard⟩ := exists_isL1Cover_card_eq_minL1CoverCard ⟨C₀, hC₀⟩
  rw [← hcard]
  exact Finset.one_le_card.mpr (hC.nonempty hΛne)

/-- Polynomial upper bound `minL1CoverCard Λ ε ≤ (Nat.ceil (B / ε) + 1) ^ B` (Remark 1). -/
theorem minL1CoverCard_le_pow {Λ : Set (Fin B → ℝ)}
    (hΛ : Λ ⊆ simplexSet B) {ε : ℝ} (hε : 0 < ε) :
    minL1CoverCard Λ ε ≤ (Nat.ceil ((B : ℝ) / ε) + 1) ^ B := by
  obtain ⟨C, hC, hcard⟩ := exists_isL1Cover_of_subset_simplexSet hΛ hε
  exact (minL1CoverCard_le_card hC).trans hcard

/-- **Lipschitz continuity of excess neighbor-weighted loss in `w`** (`main.tex` line 457):
if `l1Dist w w' < ε`, the excess loss at `w` exceeds that at `w'` by at most `H * ε`. -/
theorem l1Cover_approximation_weightedCrossLoss
    {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {Φ : Fin B → C}
    (hint : ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i))
    {w w' : Fin B → ℝ} {ε : ℝ} (hdist : l1Dist w w' < ε)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α)
    (S : ∀ i : Fin B, Fin (m i) → X × Y) :
    (weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss S h ℓ Φ w α) ≤
      (weightedCrossLoss μ h ℓ Φ w' α - empWeightedCrossLoss S h ℓ Φ w' α) + H * ε := by
  have hrow : ∀ b : Fin B,
      |∑ i : Fin B, α b i * (expectedBsLoss (μ i) h ℓ (Φ b) - empiricalBsLoss (S i) h ℓ (Φ b))| ≤
        H := by
    intro b
    have hαb := isMixingMatrix_iff.mp hα b
    calc
      |∑ i : Fin B, α b i * (expectedBsLoss (μ i) h ℓ (Φ b) - empiricalBsLoss (S i) h ℓ (Φ b))|
        ≤ ∑ i : Fin B,
            |α b i * (expectedBsLoss (μ i) h ℓ (Φ b) - empiricalBsLoss (S i) h ℓ (Φ b))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin B, α b i * H := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hαb.1 i)]
          have hexp := expectedBsLoss_mem_Icc (h := h) hℓ (hint b i)
          have hemp := empiricalBsLoss_mem_Icc (hm i) (S i) (h := h) hℓ (Φ b)
          refine mul_le_mul_of_nonneg_left ?_ (hαb.1 i)
          rw [abs_le]
          exact ⟨by linarith [hexp.1, hemp.2], by linarith [hexp.2, hemp.1]⟩
      _ = H := by rw [← Finset.sum_mul, hαb.2, one_mul]
  have hdiff_eq :
      (weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss S h ℓ Φ w α) -
        (weightedCrossLoss μ h ℓ Φ w' α - empWeightedCrossLoss S h ℓ Φ w' α) =
      ∑ b : Fin B, (w b - w' b) *
        (∑ i : Fin B, α b i *
          (expectedBsLoss (μ i) h ℓ (Φ b) - empiricalBsLoss (S i) h ℓ (Φ b))) := by
    rw [weightedCrossLoss_def, weightedCrossLoss_def, empWeightedCrossLoss_def,
      empWeightedCrossLoss_def]
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_le :
      (weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss S h ℓ Φ w α) -
        (weightedCrossLoss μ h ℓ Φ w' α - empWeightedCrossLoss S h ℓ Φ w' α) ≤ H * ε := by
    rw [hdiff_eq]
    calc
      ∑ b : Fin B, (w b - w' b) *
          (∑ i : Fin B, α b i *
            (expectedBsLoss (μ i) h ℓ (Φ b) - empiricalBsLoss (S i) h ℓ (Φ b)))
        ≤ ∑ b : Fin B, |(w b - w' b) *
            (∑ i : Fin B, α b i *
              (expectedBsLoss (μ i) h ℓ (Φ b) - empiricalBsLoss (S i) h ℓ (Φ b)))| :=
          Finset.sum_le_sum fun b _ ↦ le_abs_self _
      _ ≤ ∑ b : Fin B, |w b - w' b| * H := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hrow b) (abs_nonneg _)
      _ = H * l1Dist w w' := by
          rw [← Finset.sum_mul, mul_comm, l1Dist_def]
      _ ≤ H * ε := mul_le_mul_of_nonneg_left hdist.le hH
  linarith

/-- Corollary bounding the $\ell_1$ cover excess-risk increment by `H * (B : ℝ) * ε`
(`main.tex` line 457) when `1 ≤ B`, `0 ≤ H`, and `0 ≤ ε`. -/
theorem l1Cover_approximation_weightedCrossLoss_mul_B
    {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hB : 1 ≤ B) (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H) {Φ : Fin B → C}
    (hint : ∀ b i, Integrable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2) (μ i))
    {w w' : Fin B → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hdist : l1Dist w w' < ε)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α)
    (S : ∀ i : Fin B, Fin (m i) → X × Y) :
    (weightedCrossLoss μ h ℓ Φ w α - empWeightedCrossLoss S h ℓ Φ w α) ≤
      (weightedCrossLoss μ h ℓ Φ w' α - empWeightedCrossLoss S h ℓ Φ w' α) +
        H * (B : ℝ) * ε := by
  have h1 := l1Cover_approximation_weightedCrossLoss hm hH hℓ hint hdist hα S
  have hB_ge : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have hHe : H * ε ≤ H * (B : ℝ) * ε := by
    calc
      H * ε = H * 1 * ε := by ring
      _ ≤ H * (B : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_ge hH) hε
  linarith

end SimplexCoverAndLipschitz

/-! ### 3. Union Bound over Minimum $\epsilon$-Cover & Main PAC Bound -/

section MainPacBound

variable {B : ℕ}

/-- Strict positivity of the McDiarmid variance factor
$\sum_{i=1}^B m_i^{-1} (\sum_{b=1}^B w_b \alpha_{b,i})^2$ for `0 < m i`, simplex `w`,
and row-stochastic `α`. -/
theorem sum_weighted_mixing_sq_pos {m : Fin B → ℕ} (hm : ∀ i, 0 < m i)
    {w : Fin B → ℝ} (hw : IsSimplexWeight w) {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    0 < ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2 := by
  have hsum_one : ∑ i : Fin B, ∑ b : Fin B, w b * α b i = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun b ↦ (isMixingMatrix_iff.mp hα b).2, mul_one]
    exact (isSimplexWeight_iff.mp hw).2
  have hex : ∃ i₀ : Fin B, ∑ b : Fin B, w b * α b i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hsum_one
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm_pos : 0 < ((m i₀ : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i₀) ^ 2 :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (hm i₀))) (sq_pos_of_ne_zero hi₀)
  exact hterm_pos.trans_le
    (Finset.single_le_sum (f := fun i ↦ ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2)
      (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
      (Finset.mem_univ i₀))

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma discrepancy_sum_sub_le
    {H ε : ℝ} (hH : 0 ≤ H)
    {v : Fin B → Fin B → ℝ} (hv : ∀ b i, 0 ≤ v b i ∧ v b i ≤ H)
    {w w' : Fin B → ℝ} (hdist : l1Dist w w' < ε)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i ≤
      ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * v b i + H * ε := by
  have hsum :
      ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i -
        ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * v b i ≤ H * ε := by
    calc
      ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i -
          ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * v b i
        = ∑ b : Fin B, (w b - w' b) * (∑ i : Fin B, α b i * v b i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ b : Fin B, |w b - w' b| * H := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          have hrow_nonneg : 0 ≤ ∑ i : Fin B, α b i * v b i :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg ((isMixingMatrix_iff.mp hα b).1 i)
              (hv b i).1
          have hrow_le : ∑ i : Fin B, α b i * v b i ≤ H := by
            calc
              ∑ i : Fin B, α b i * v b i ≤ ∑ i : Fin B, α b i * H :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv b i).2
                  ((isMixingMatrix_iff.mp hα b).1 i)
              _ = H := by rw [← Finset.sum_mul, (isMixingMatrix_iff.mp hα b).2, one_mul]
          exact mul_le_mul (le_abs_self _) hrow_le hrow_nonneg (abs_nonneg _)
      _ = H * l1Dist w w' := by rw [← Finset.sum_mul, mul_comm, l1Dist_def]
      _ ≤ H * ε := mul_le_mul_of_nonneg_left hdist.le hH
  linarith

private lemma pacPenalty_cover_le_add_eps {m : Fin B → ℕ}
    {H ε δ : ℝ} (hH : 0 < H) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Λ : Set (Fin B → ℝ)} (hΛ : Λ ⊆ simplexSet B) (hΛne : Λ.Nonempty)
    {v : Fin B → Fin B → ℝ} (hv : ∀ b i, 0 ≤ v b i ∧ v b i ≤ H)
    {w w' : Fin B → ℝ} (hw : IsSimplexWeight w) (hw' : IsSimplexWeight w')
    (hdist : l1Dist w w' < ε) {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α) :
    H * pacPenalty m H ε δ Λ v w' α + 2 * (H * ε) ≤
      H * pacPenalty m H ε δ Λ v w α +
        H * (Real.sqrt ((∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε *
          Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) + 3 * ε) := by
  set L := Real.log ((minL1CoverCard Λ ε : ℝ) / δ)
  have hcard1 : (1 : ℝ) ≤ (minL1CoverCard Λ ε : ℝ) :=
    Nat.one_le_cast.mpr (one_le_minL1CoverCard hΛ hΛne hε)
  have hratio : 1 ≤ (minL1CoverCard Λ ε : ℝ) / δ := (le_div_iff₀ hδ).mpr (by linarith [hδ1])
  have hL : 0 ≤ L := Real.log_nonneg hratio
  set V : (Fin B → ℝ) → ℝ := fun u ↦
    ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, u b * α b i) ^ 2
  have hV_diff : V w' ≤ V w + 2 * (∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε := by
    have hi : ∀ i : Fin B,
        (∑ b : Fin B, w' b * α b i) ^ 2 ≤ (∑ b : Fin B, w b * α b i) ^ 2 + 2 * ε := by
      intro i
      have hs_nonneg : 0 ≤ ∑ b : Fin B, w b * α b i :=
        Finset.sum_nonneg fun b _ ↦ mul_nonneg ((isSimplexWeight_iff.mp hw).1 b)
          ((isMixingMatrix_iff.mp hα b).1 i)
      have hs'_nonneg : 0 ≤ ∑ b : Fin B, w' b * α b i :=
        Finset.sum_nonneg fun b _ ↦ mul_nonneg ((isSimplexWeight_iff.mp hw').1 b)
          ((isMixingMatrix_iff.mp hα b).1 i)
      have hs_le : ∑ b : Fin B, w b * α b i ≤ 1 := by
        calc
          ∑ b : Fin B, w b * α b i ≤ ∑ b : Fin B, w b * 1 :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
              (IsSimplexWeight.mem_Icc (isSimplexWeight_iff.mpr ((isMixingMatrix_iff.mp hα) b))
                i).2 ((isSimplexWeight_iff.mp hw).1 b)
          _ = 1 := by simp [(isSimplexWeight_iff.mp hw).2]
      have hs'_le : ∑ b : Fin B, w' b * α b i ≤ 1 := by
        calc
          ∑ b : Fin B, w' b * α b i ≤ ∑ b : Fin B, w' b * 1 :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
              (IsSimplexWeight.mem_Icc (isSimplexWeight_iff.mpr ((isMixingMatrix_iff.mp hα) b))
                i).2 ((isSimplexWeight_iff.mp hw').1 b)
          _ = 1 := by simp [(isSimplexWeight_iff.mp hw').2]
      have hs_diff : ∑ b : Fin B, w' b * α b i - ∑ b : Fin B, w b * α b i ≤ ε := by
        calc
          ∑ b : Fin B, w' b * α b i - ∑ b : Fin B, w b * α b i
            = ∑ b : Fin B, (w' b - w b) * α b i := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
          _ ≤ ∑ b : Fin B, |w' b - w b| * 1 :=
              Finset.sum_le_sum fun b _ ↦ mul_le_mul (le_abs_self _)
                (IsSimplexWeight.mem_Icc (isSimplexWeight_iff.mpr ((isMixingMatrix_iff.mp hα) b))
                  i).2 ((isMixingMatrix_iff.mp hα b).1 i) (abs_nonneg _)
          _ = l1Dist w' w := by simp [l1Dist_def]
          _ = l1Dist w w' := l1Dist_comm w' w
          _ ≤ ε := hdist.le
      nlinarith
    calc
      V w' ≤ ∑ i : Fin B, ((m i : ℝ)⁻¹) * ((∑ b : Fin B, w b * α b i) ^ 2 + 2 * ε) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = V w + 2 * (∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
  have hsqrt :
      Real.sqrt ((1 / 2 : ℝ) * V w' * L) ≤
        Real.sqrt ((1 / 2 : ℝ) * V w * L) +
          Real.sqrt ((∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε * L) := by
    have hV_nonneg : 0 ≤ V w :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
    have h1 : (1 / 2 : ℝ) * V w' * L ≤
        (1 / 2 : ℝ) * V w * L + (∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε * L := by
      have hm_le := mul_le_mul_of_nonneg_left hV_diff (by positivity : (0 : ℝ) ≤ 1 / 2)
      have hmL := mul_le_mul_of_nonneg_right hm_le hL
      linarith
    exact (Real.sqrt_le_sqrt h1).trans
      (sqrt_add_le_add_sqrt (by positivity) (by positivity))
  have hdisc :
      (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * v b i ≤
        (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i + ε := by
    have hsum := discrepancy_sum_sub_le hH.le hv (l1Dist_comm w w' ▸ hdist) hα
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / H)
    have hHne : H ≠ 0 := hH.ne'
    have h1H : (1 / H) * (H * ε) = ε := by field_simp
    linarith
  rw [pacPenalty_def, pacPenalty_def]
  have hpen :
      Real.sqrt ((1 / 2 : ℝ) * V w' * L) +
          (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * v b i ≤
        Real.sqrt ((1 / 2 : ℝ) * V w * L) +
          (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i +
            (Real.sqrt ((∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε * L) + ε) := by
    linarith
  have hmulH := mul_le_mul_of_nonneg_left hpen hH.le
  linarith

/-- **Unconditional cover-point DMTFL PAC bound** (`main.tex` Theorem 1 and Appendix A):
with probability at least `1 - δ` over the heterogeneous product sample distribution, for every
`Φ ∈ ℋ` and `w ∈ Λ`, there exists `w' ∈ Λ` with `l1Dist w w' < ε` such that
$\theta_{\Phi, \mathbf{w}} \le \widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) +
  2 \mathcal{R}_\Lambda(\mathcal{H}) + H \mathcal{P}(\mathbf{w}', \bm{\alpha}) + 2 H \epsilon$. -/
theorem dmtfl_pac_bound_cover {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hH : 0 < H) (hℓ : IsBoundedLoss ℓ H)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Λ : Set (Fin B → ℝ)} (hΛ : Λ ⊆ simplexSet B) (hΛne : Λ.Nonempty)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α)
    {𝒞 : Set C} {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hℋ𝒞 : ∀ Φ ∈ ℋ, ∀ b, Φ b ∈ 𝒞)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    (hint : ∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2) (μ b)) :
    (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)).real
      {S | ∃ Φ ∈ ℋ, ∃ w ∈ Λ, ∀ w' ∈ Λ, l1Dist w w' < ε →
        agnosticLoss μ h ℓ Φ w >
          empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
            2 * minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α +
            H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w' α +
            2 * (H * ε)} ≤ δ := by
  set P := Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)
  obtain ⟨C₀, hC₀, _⟩ := exists_isL1Cover_of_subset_simplexSet hΛ hε
  obtain ⟨Cov, hCov, hCov_card⟩ := exists_isL1Cover_card_eq_minL1CoverCard ⟨C₀, hC₀⟩
  have hCov_ne : Cov.Nonempty := hCov.nonempty hΛne
  have hCov_pos : (0 : ℝ) < (Cov.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hCov_ne)
  have hCov_ge1 : (1 : ℝ) ≤ (Cov.card : ℝ) := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hCov_ne)
  let t (w' : Fin B → ℝ) : ℝ :=
    H * Real.sqrt ((1 / 2 : ℝ) *
      (∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w' b * α b i) ^ 2) *
      Real.log ((Cov.card : ℝ) / δ))
  let E (w' : Fin B → ℝ) : Set (∀ _ : Σ i : Fin B, Fin (m i), X × Y) :=
    {S | t w' ≤ multiSourceSupExcess μ m h ℓ ℋ w' α S -
      ∫ S', multiSourceSupExcess μ m h ℓ ℋ w' α S' ∂P}
  have hsub :
      {S | ∃ Φ ∈ ℋ, ∃ w ∈ Λ, ∀ w' ∈ Λ, l1Dist w w' < ε →
        agnosticLoss μ h ℓ Φ w >
          empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
            2 * minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α +
            H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w' α +
            2 * (H * ε)} ⊆ ⋃ w' ∈ Cov, E w' := by
    intro S hS
    by_contra hnot
    simp only [mem_iUnion, exists_prop, not_exists, not_and, E, mem_ofPred_eq, not_le] at hnot
    rcases hS with ⟨Φ, hΦ, w, hw, hbad⟩
    obtain ⟨w', hw'Cov, hdist⟩ := (isL1Cover_iff.mp hCov).2 w hw
    have hw'Λ : w' ∈ Λ := (isL1Cover_iff.mp hCov).1 w' hw'Cov
    have hw'_simp : IsSimplexWeight w' := mem_simplexSet_iff.mp (hΛ hw'Λ)
    have hw_simp : IsSimplexWeight w := mem_simplexSet_iff.mp (hΛ hw)
    have hlt := hbad w' hw'Λ hdist
    have h1 := agnosticLoss_le_weightedCrossLoss_add_discrepancy hℓ hint (hℋ𝒞 Φ hΦ) hw_simp hα
    have hv_bdd : ∀ b i : Fin B, 0 ≤ bsDiscrepancy μ h ℓ 𝒞 b i ∧
        bsDiscrepancy μ h ℓ 𝒞 b i ≤ H := fun b i ↦
      ⟨(abs_nonneg _).trans (abs_expectedBsLoss_sub_le_bsDiscrepancy hℓ hint (hℋ𝒞 Φ hΦ b) b i),
        bsDiscrepancy_le hH.le hℓ hint b i⟩
    have hdisc_w := discrepancy_sum_sub_le hH.le hv_bdd hdist hα
    have h2 := l1Cover_approximation_weightedCrossLoss hm hH.le hℓ
      (fun b i ↦ hint i (Φ b) (hℋ𝒞 Φ hΦ b)) hdist hα (fun i j ↦ S ⟨i, j⟩)
    have h3 : weightedCrossLoss μ h ℓ Φ w' α -
        empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w' α ≤
        multiSourceSupExcess μ m h ℓ ℋ w' α S := by
      rw [multiSourceSupExcess_def]
      refine le_csSup ?_ ⟨Φ, hΦ, rfl⟩
      exact bddAbove_multiSourceSupExcess (μ := μ) hm hℓ (isSimplexWeight_iff.mp hw'_simp).1
        (fun b ↦ ((isMixingMatrix_iff.mp hα) b).1)
        (fun Ψ hΨ b i ↦ hint i (Ψ b) (hℋ𝒞 Ψ hΨ b)) S
    have h4 : multiSourceSupExcess μ m h ℓ ℋ w' α S -
        ∫ S', multiSourceSupExcess μ m h ℓ ℋ w' α S'
          ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) < t w' := hnot w' hw'Cov
    have h5 := integral_multiSourceSupExcess_le_two_mul_minimax (μ := μ) hm h ℓ hH.le hℓ
      hcount hmeas (fun u hu ↦ mem_simplexSet_iff.mp (hΛ hu)) hw'Λ hα
    have hpen_eq :
        H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w' α =
          t w' + ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * bsDiscrepancy μ h ℓ 𝒞 b i := by
      rw [pacPenalty_def, ← hCov_card]
      have hHne : H ≠ 0 := hH.ne'
      dsimp only [t]
      have hmul_inv : H * ((1 / H) *
          ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * bsDiscrepancy μ h ℓ 𝒞 b i) =
          ∑ b : Fin B, ∑ i : Fin B, w' b * α b i * bsDiscrepancy μ h ℓ 𝒞 b i := by
        field_simp
      rw [mul_add, hmul_inv]
    linarith
  have hsingle : ∀ w' ∈ Cov, P.real (E w') ≤ δ / (Cov.card : ℝ) := by
    intro w' hw'Cov
    have hw'Λ : w' ∈ Λ := (isL1Cover_iff.mp hCov).1 w' hw'Cov
    have hw'_simp : IsSimplexWeight w' := mem_simplexSet_iff.mp (hΛ hw'Λ)
    have hpos := sum_weighted_mixing_sq_pos hm hw'_simp hα
    have hlog_nonneg : 0 ≤ Real.log ((Cov.card : ℝ) / δ) :=
      Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
    have ht_nonneg : 0 ≤ t w' := mul_nonneg hH.le (Real.sqrt_nonneg _)
    have htail := measureReal_multiSourceSupExcess_sub_ge_le (μ := μ) hm hH hℓ hcount hmeas
      (isSimplexWeight_iff.mp hw'_simp).1 (fun b ↦ ((isMixingMatrix_iff.mp hα) b).1)
      hpos ht_nonneg
    have hexp_eq :
        Real.exp (-2 * (t w') ^ 2 /
          (H ^ 2 * ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w' b * α b i) ^ 2)) =
        δ / (Cov.card : ℝ) := by
      set Vw' := ∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w' b * α b i) ^ 2
      have hinside_nonneg : 0 ≤ (1 / 2 : ℝ) * Vw' * Real.log ((Cov.card : ℝ) / δ) := by positivity
      have hsq : (t w') ^ 2 = H ^ 2 * ((1 / 2 : ℝ) * Vw' * Real.log ((Cov.card : ℝ) / δ)) := by
        dsimp only [t]
        rw [mul_pow, Real.sq_sqrt hinside_nonneg]
      have hHne : H ≠ 0 := hH.ne'
      have hpos_ne : Vw' ≠ 0 := hpos.ne'
      have harg : -2 * (t w') ^ 2 / (H ^ 2 * Vw') = Real.log (δ / (Cov.card : ℝ)) := by
        rw [hsq, Real.log_div hδ.ne' hCov_pos.ne', Real.log_div hCov_pos.ne' hδ.ne']
        field_simp
        ring
      rw [harg, Real.exp_log (div_pos hδ hCov_pos)]
    exact htail.trans_eq hexp_eq
  calc
    P.real {S | ∃ Φ ∈ ℋ, ∃ w ∈ Λ, ∀ w' ∈ Λ, l1Dist w w' < ε →
        agnosticLoss μ h ℓ Φ w >
          empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
            2 * minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α +
            H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w' α +
            2 * (H * ε)}
      ≤ P.real (⋃ w' ∈ Cov, E w') := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ w' ∈ Cov, P.real (E w') := measureReal_biUnion_finset_le Cov E
    _ ≤ ∑ _w' ∈ Cov, (δ / (Cov.card : ℝ)) := Finset.sum_le_sum hsingle
    _ = δ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ δ hCov_pos.ne'

/-- **Main DMTFL PAC generalization bound** (`main.tex` Theorem 1, and `\label{eq:last_bound}`):
when the
variance variation across an $\epsilon$-ball satisfies
`Real.sqrt ((∑ i, (m i)⁻¹) * ε * Real.log (|Λ_ε| / δ)) + 3 * ε ≤ B * ε`, with probability at
least `1 - δ` every `Φ ∈ ℋ` and `w ∈ Λ` satisfy
$\theta_{\Phi, \mathbf{w}} \le \widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) +
  2 \mathcal{R}_\Lambda(\mathcal{H}) + H \mathcal{P}(\mathbf{w}, \bm{\alpha}) + H B \epsilon$. -/
theorem dmtfl_pac_bound {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hH : 0 < H) (hℓ : IsBoundedLoss ℓ H)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Λ : Set (Fin B → ℝ)} (hΛ : Λ ⊆ simplexSet B) (hΛne : Λ.Nonempty)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α)
    {𝒞 : Set C} {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hℋ𝒞 : ∀ Φ ∈ ℋ, ∀ b, Φ b ∈ 𝒞)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    (hint : ∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2) (μ b))
    (hvar : Real.sqrt ((∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε *
      Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) + 3 * ε ≤ (B : ℝ) * ε) :
    (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)).real
      {S | ∃ Φ ∈ ℋ, ∃ w ∈ Λ,
        agnosticLoss μ h ℓ Φ w >
          empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
            2 * minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α +
            H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w α +
            H * (B : ℝ) * ε} ≤ δ := by
  have hcov_bound := dmtfl_pac_bound_cover (μ := μ) hm hH hℓ hε hδ hδ1 hΛ hΛne hα
    hcount hℋ𝒞 hmeas hint
  refine (measureReal_mono (fun S hS ↦ ?_) (measure_ne_top _ _)).trans hcov_bound
  rcases hS with ⟨Φ, hΦ, w, hw, hbad⟩
  refine ⟨Φ, hΦ, w, hw, fun w' hw' hdist ↦ ?_⟩
  have hv_bdd : ∀ b i : Fin B, 0 ≤ bsDiscrepancy μ h ℓ 𝒞 b i ∧
      bsDiscrepancy μ h ℓ 𝒞 b i ≤ H := by
    intro b i
    refine ⟨?_, bsDiscrepancy_le hH.le hℓ hint b i⟩
    have hΦ0 : Φ b ∈ 𝒞 := hℋ𝒞 Φ hΦ b
    exact (abs_nonneg _).trans (abs_expectedBsLoss_sub_le_bsDiscrepancy hℓ hint hΦ0 b i)
  have hpen := pacPenalty_cover_le_add_eps (m := m) hH hε hδ hδ1 hΛ hΛne hv_bdd
    (mem_simplexSet_iff.mp (hΛ hw)) (mem_simplexSet_iff.mp (hΛ hw')) hdist hα
  have hB_term :
      H * (Real.sqrt ((∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε *
        Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) + 3 * ε) ≤ H * (B : ℝ) * ε := by
    calc
      H * (Real.sqrt ((∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε *
          Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) + 3 * ε)
        ≤ H * ((B : ℝ) * ε) := mul_le_mul_of_nonneg_left hvar hH.le
      _ = H * (B : ℝ) * ε := by ring
  linarith

/-- **Minimax objective PAC bound**: uniform high-probability upper
bound on $\sup_{\mathbf{w} \in \Lambda} \theta_{\Phi, \mathbf{w}}$ across $\Phi \in \mathcal{H}$. -/
theorem dmtfl_minimax_pac_bound {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : Fin B → ℕ} (hm : ∀ i, 0 < m i) {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hB : 1 ≤ B) (hH : 0 < H) (hℓ : IsBoundedLoss ℓ H)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Λ : Set (Fin B → ℝ)} (hΛ : Λ ⊆ simplexSet B) (hΛne : Λ.Nonempty)
    {α : Fin B → Fin B → ℝ} (hα : IsMixingMatrix α)
    {𝒞 : Set C} {ℋ : Set (Fin B → C)} (hcount : ℋ.Countable)
    (hℋ𝒞 : ∀ Φ ∈ ℋ, ∀ b, Φ b ∈ 𝒞)
    (hmeas : ∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : X × Y ↦ ℓ (h (Φ b) z.1) z.2))
    (hint : ∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2) (μ b))
    (hvar : Real.sqrt ((∑ i : Fin B, ((m i : ℝ)⁻¹)) * ε *
      Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) + 3 * ε ≤ (B : ℝ) * ε) :
    (Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)).real
      {S | ∃ Φ ∈ ℋ,
        sSup ((fun w ↦ agnosticLoss μ h ℓ Φ w) '' Λ) >
          sSup ((fun w ↦ empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
            H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w α) '' Λ) +
            2 * minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α +
            H * (B : ℝ) * ε} ≤ δ := by
  have hmain := dmtfl_pac_bound (μ := μ) hm hH hℓ hε hδ hδ1 hΛ hΛne hα
    hcount hℋ𝒞 hmeas hint hvar
  refine (measureReal_mono (fun S hS ↦ ?_) (measure_ne_top _ _)).trans hmain
  rcases hS with ⟨Φ, hΦ, hgt⟩
  by_contra hnot
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  have hbdd : BddAbove ((fun w ↦ empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
      H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w α) '' Λ) := by
    set L := Real.log ((minL1CoverCard Λ ε : ℝ) / δ)
    have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hδ).mpr
      (by linarith [Nat.one_le_cast (α := ℝ).mpr (one_le_minL1CoverCard hΛ hΛne hε)]))
    refine ⟨H + H * (Real.sqrt ((1 / 2 : ℝ) * (∑ i : Fin B, ((m i : ℝ)⁻¹)) * L) + (B : ℝ)), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw_simp : IsSimplexWeight w := mem_simplexSet_iff.mp (hΛ hw)
    have hrow_H : ∀ b : Fin B, ∑ i : Fin B, w b * α b i * H = w b * H := by
      intro b
      calc
        ∑ i : Fin B, w b * α b i * H = (w b * H) * ∑ i : Fin B, α b i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = w b * H := by rw [(isMixingMatrix_iff.mp hα b).2, mul_one]
    have hemp : empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α ≤ H := by
      rw [empWeightedCrossLoss_def]
      calc
        ∑ b : Fin B, ∑ i : Fin B, w b * α b i * empiricalBsLoss (fun j ↦ S ⟨i, j⟩) h ℓ (Φ b)
          ≤ ∑ b : Fin B, ∑ i : Fin B, w b * α b i * H := by
            refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (empiricalBsLoss_mem_Icc (hm i) (fun j ↦ S ⟨i, j⟩) hℓ (Φ b)).2
              (mul_nonneg ((isSimplexWeight_iff.mp hw_simp).1 b)
                ((isMixingMatrix_iff.mp hα b).1 i))
        _ = H := by
            simp_rw [hrow_H]
            rw [← Finset.sum_mul, (isSimplexWeight_iff.mp hw_simp).2, one_mul]
    have hpen : pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w α ≤
        Real.sqrt ((1 / 2 : ℝ) * (∑ i : Fin B, ((m i : ℝ)⁻¹)) * L) + (B : ℝ) := by
      rw [pacPenalty_def]
      refine add_le_add ?_ ?_
      · refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)) hL)
        have hs_le : ∑ b : Fin B, w b * α b i ≤ 1 := by
          calc
            ∑ b : Fin B, w b * α b i ≤ ∑ b : Fin B, w b * 1 :=
              Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
                (IsSimplexWeight.mem_Icc (isSimplexWeight_iff.mpr ((isMixingMatrix_iff.mp hα) b))
                  i).2 ((isSimplexWeight_iff.mp hw_simp).1 b)
            _ = 1 := by simp [(isSimplexWeight_iff.mp hw_simp).2]
        have hs_nonneg : 0 ≤ ∑ b : Fin B, w b * α b i :=
          Finset.sum_nonneg fun b _ ↦ mul_nonneg ((isSimplexWeight_iff.mp hw_simp).1 b)
            ((isMixingMatrix_iff.mp hα b).1 i)
        have hsq : (∑ b : Fin B, w b * α b i) ^ 2 ≤ 1 := by nlinarith
        simpa using mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (Nat.cast_nonneg _))
      · have hdisc_le : ∑ b : Fin B, ∑ i : Fin B, w b * α b i * bsDiscrepancy μ h ℓ 𝒞 b i ≤
            H * (B : ℝ) := by
          calc
            ∑ b : Fin B, ∑ i : Fin B, w b * α b i * bsDiscrepancy μ h ℓ 𝒞 b i
              ≤ ∑ b : Fin B, ∑ i : Fin B, w b * α b i * H := by
                refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
                exact mul_le_mul_of_nonneg_left (bsDiscrepancy_le hH.le hℓ hint b i)
                  (mul_nonneg ((isSimplexWeight_iff.mp hw_simp).1 b)
                    ((isMixingMatrix_iff.mp hα b).1 i))
            _ = H := by
                simp_rw [hrow_H]
                rw [← Finset.sum_mul, (isSimplexWeight_iff.mp hw_simp).2, one_mul]
            _ ≤ H * (B : ℝ) := by
                simpa using mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hB) hH.le
        have hmul := mul_le_mul_of_nonneg_left hdisc_le (by positivity : (0 : ℝ) ≤ 1 / H)
        have hHne : H ≠ 0 := hH.ne'
        have h1H : (1 / H) * (H * (B : ℝ)) = (B : ℝ) := by field_simp
        linarith
    linarith [mul_le_mul_of_nonneg_left hpen hH.le]
  have hsup_le :
      sSup ((fun w ↦ agnosticLoss μ h ℓ Φ w) '' Λ) ≤
        sSup ((fun w ↦ empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
          H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w α) '' Λ) +
          2 * minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α +
          H * (B : ℝ) * ε := by
    refine csSup_le (hΛne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw_bound := hnot Φ hΦ w hw
    have hmem : empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w α +
        H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w α ≤
        sSup ((fun w' ↦ empWeightedCrossLoss (fun i j ↦ S ⟨i, j⟩) h ℓ Φ w' α +
          H * pacPenalty m H ε δ Λ (bsDiscrepancy μ h ℓ 𝒞) w' α) '' Λ) :=
      le_csSup hbdd ⟨w, hw, rfl⟩
    linarith
  linarith

end MainPacBound

/-! ### 4. Erratum Counterexample to Literal Eq. (4) Variance Factor -/

section ErratumCounterexample

/-- **Erratum counterexample** (`main.tex` lines 264–268, Eq. (4)): the literal penalty
`pacPenaltyLiteral` using $\sum_{b,i} (w_b \alpha_{b,i} / m_b)^2$ is strictly smaller than the
true McDiarmid penalty `pacPenalty` using $\sum_i m_i^{-1} (\sum_b w_b \alpha_{b,i})^2$ on
valid simplex weights and row-stochastic mixing matrices. -/
theorem exists_pacPenaltyLiteral_lt_pacPenalty :
    ∃ (B : ℕ) (m : Fin B → ℕ) (H ε δ : ℝ) (Λ : Set (Fin B → ℝ))
      (v : Fin B → Fin B → ℝ) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ),
      1 ≤ B ∧ (∀ i, 0 < m i) ∧ 0 < H ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
      Λ ⊆ simplexSet B ∧ w ∈ Λ ∧ IsMixingMatrix α ∧
      pacPenaltyLiteral m H ε δ Λ v w α < pacPenalty m H ε δ Λ v w α := by
  have hw_simp : IsSimplexWeight (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    rw [isSimplexWeight_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp
    norm_num
  refine ⟨2, ![10, 10], 1, 1 / 2, 1 / 2, simplexSet 2, 0, ![1 / 2, 1 / 2],
    fun _ _ ↦ 1 / 2, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    Subset.rfl, mem_simplexSet_iff.mpr hw_simp, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [isMixingMatrix_iff]
    intro b
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp
  · have hΛne : (simplexSet 2).Nonempty := ⟨![1 / 2, 1 / 2], mem_simplexSet_iff.mpr hw_simp⟩
    have hcard : (1 : ℝ) ≤ (minL1CoverCard (simplexSet 2) (1 / 2) : ℝ) :=
      Nat.one_le_cast.mpr (one_le_minL1CoverCard Subset.rfl hΛne (by norm_num))
    have hlog_pos : 0 < Real.log ((minL1CoverCard (simplexSet 2) (1 / 2) : ℝ) / (1 / 2)) :=
      Real.log_pos (by linarith)
    rw [pacPenaltyLiteral_def, pacPenalty_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
      Pi.zero_apply, mul_zero, add_zero]
    have h1 : (1 / 2 : ℝ) *
        (((1 / 2 * (1 / 2) / 10) ^ 2 + (1 / 2 * (1 / 2) / 10) ^ 2) +
          ((1 / 2 * (1 / 2) / 10) ^ 2 + (1 / 2 * (1 / 2) / 10) ^ 2)) *
        Real.log ((minL1CoverCard (simplexSet 2) (1 / 2) : ℝ) / (1 / 2)) =
        (1 / 800 : ℝ) * Real.log ((minL1CoverCard (simplexSet 2) (1 / 2) : ℝ) / (1 / 2)) := by
      ring
    have h2 : (1 / 2 : ℝ) *
        ((10 : ℝ)⁻¹ * (1 / 2 * (1 / 2) + 1 / 2 * (1 / 2)) ^ 2 +
          (10 : ℝ)⁻¹ * (1 / 2 * (1 / 2) + 1 / 2 * (1 / 2)) ^ 2) *
        Real.log ((minL1CoverCard (simplexSet 2) (1 / 2) : ℝ) / (1 / 2)) =
        (1 / 40 : ℝ) * Real.log ((minL1CoverCard (simplexSet 2) (1 / 2) : ℝ) / (1 / 2)) := by
      ring
    rw [h1, h2]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

end ErratumCounterexample

/-! ### 5. Intended-Domain VR FOV Non-Vacuity Witnesses -/

section IntendedDomainWitness

/-- Bounded VR FOV caching loss built from `vrFovSampleLoss` and `vrTileMse` (`main.tex` Eq. (1)),
clamped to `[0, 4]` so `IsBoundedLoss (vrFovBoundedLoss F) 4` holds globally. -/
def vrFovBoundedLoss (F : ℕ) (c y : Fin F → ℝ) : ℝ :=
  max 0 (min 4 (vrFovSampleLoss (fun _ ↦ 1) c y + 2))

private lemma isBoundedLoss_vrFovBoundedLoss (F : ℕ) :
    IsBoundedLoss (vrFovBoundedLoss F) 4 := by
  rw [isBoundedLoss_iff]
  intro c y
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma measurable_vrFovBoundedLoss (F : ℕ) :
    Measurable (fun z : (Fin F → ℝ) × (Fin F → ℝ) ↦ vrFovBoundedLoss F z.1 z.2) := by
  unfold vrFovBoundedLoss
  refine measurable_const.max (measurable_const.min (Measurable.add ?_ measurable_const))
  have hfun : (fun z : (Fin F → ℝ) × (Fin F → ℝ) ↦ vrFovSampleLoss (fun _ ↦ 1) z.1 z.2) =
      fun z ↦ ∑ f : Fin F, (1 : ℝ) * Real.logb 10 ((z.1 f - z.2 f) ^ 2) := by
    funext z
    rw [vrFovSampleLoss_def]
    simp_rw [vrTileMse_def]
  rw [hfun]
  refine Finset.measurable_sum _ fun f _ ↦ measurable_const.mul ?_
  have hlogb : (fun z : (Fin F → ℝ) × (Fin F → ℝ) ↦ Real.logb 10 ((z.1 f - z.2 f) ^ 2)) =
      fun z ↦ Real.log ((z.1 f - z.2 f) ^ 2) / Real.log 10 := rfl
  rw [hlogb]
  refine Measurable.div_const (Real.measurable_log.comp ?_) _
  exact ((measurable_pi_apply f).comp measurable_fst |>.sub
    ((measurable_pi_apply f).comp measurable_snd)).pow_const 2

private lemma integrable_dirac_of_bounded {α : Type*} [MeasurableSpace α] (z₀ : α)
    {f : α → ℝ} (hf : Measurable f) (H : ℝ) (hb : ∀ z, 0 ≤ f z ∧ f z ≤ H) :
    Integrable f (Measure.dirac z₀) := by
  have : IsProbabilityMeasure (Measure.dirac z₀) := Measure.dirac.isProbabilityMeasure
  refine Integrable.of_bound hf.aestronglyMeasurable H (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
  exact (hb z).2

/-- **Intended-domain VR FOV non-vacuity witness** (`B = 2`, `F = 2`, `m = ![4, 4]`): constructs a
concrete 2-BS, 2-tile VR field-of-view caching system with `vrFovBoundedLoss`, distinct BS Dirac
probability distributions `μ 0 ≠ μ 1`, `Λ = simplexSet 2`, and a 2-policy hypothesis set `ℋ`
satisfying every hypothesis of `dmtfl_pac_bound_cover`. -/
theorem exists_vrFov_dmtfl_pac_witness :
    ∃ (m : Fin 2 → ℕ)
      (μ : Fin 2 → Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (ℓ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (H ε δ : ℝ) (Λ : Set (Fin 2 → ℝ)) (α : Fin 2 → Fin 2 → ℝ)
      (𝒞 : Set (Fin 2 → ℝ)) (ℋ : Set (Fin 2 → (Fin 2 → ℝ))),
      m = ![4, 4] ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧ μ 0 ≠ μ 1 ∧
      (∀ i, 0 < m i) ∧ 0 < H ∧ IsBoundedLoss ℓ H ∧
      0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ Λ ⊆ simplexSet 2 ∧ Λ.Nonempty ∧
      IsMixingMatrix α ∧ ℋ.Countable ∧ (∀ Φ ∈ ℋ, ∀ b, Φ b ∈ 𝒞) ∧
      (∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ℓ (h (Φ b) z.1) z.2)) ∧
      (∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ℓ (h ϕ z.1) z.2) (μ b)) := by
  let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
  let z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1, fun _ ↦ 0)
  let μ : Fin 2 → Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := ![Measure.dirac z₀, Measure.dirac z₁]
  let h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ϕ x f ↦ ϕ f * x f
  let ϕ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ϕ₁ : Fin 2 → ℝ := fun f ↦ if f = 0 then 1 else 0
  let 𝒞 : Set (Fin 2 → ℝ) := {ϕ₀, ϕ₁}
  let ℋ : Set (Fin 2 → (Fin 2 → ℝ)) := {fun _ ↦ ϕ₀, fun b ↦ if b = 0 then ϕ₀ else ϕ₁}
  have hw_simp : IsSimplexWeight (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    rw [isSimplexWeight_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by simp; norm_num⟩
  refine ⟨![4, 4], μ, h, vrFovBoundedLoss 2, 4, 1 / 2, 1 / 2,
    simplexSet 2, fun _ _ ↦ 1 / 2, 𝒞, ℋ,
    rfl, ?_, ?_, ?_, by norm_num, isBoundedLoss_vrFovBoundedLoss 2,
    by norm_num, by norm_num, by norm_num, Subset.rfl,
    ⟨![1 / 2, 1 / 2], mem_simplexSet_iff.mpr hw_simp⟩,
    ?_, Set.Finite.countable (by simp [ℋ]), ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact Measure.dirac.isProbabilityMeasure
  · intro hμ
    have h0 := congrArg (fun ν ↦ ν {z₀}) hμ
    simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Measure.dirac_apply,
      mem_singleton_iff, indicator_of_mem, Pi.one_apply] at h0
    have hne : z₀ ≠ z₁ := by
      intro heq
      have h01 : (0 : ℝ) = 1 := congrFun (congrArg Prod.fst heq) 0
      norm_num at h01
    rw [indicator_of_notMem (by simp [hne.symm])] at h0
    norm_num at h0
  · intro i
    fin_cases i <;> norm_num
  · rw [isMixingMatrix_iff]
    intro b
    exact ⟨fun _ ↦ by norm_num, by simp⟩
  · intro Φ hΦ b
    simp only [ℋ, mem_insert_iff, mem_singleton_iff] at hΦ
    rcases hΦ with rfl | rfl
    · exact mem_insert ϕ₀ _
    · by_cases hb : b = 0 <;> simp [hb, 𝒞]
  · intro Φ _ b
    have hpred : Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ((h (Φ b) z.1), z.2)) := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun f ↦ ?_) measurable_snd
      exact measurable_const.mul ((measurable_pi_apply f).comp measurable_fst)
    exact (measurable_vrFovBoundedLoss 2).comp hpred
  · intro b ϕ _
    have hpred : Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ((h ϕ z.1), z.2)) := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun f ↦ ?_) measurable_snd
      exact measurable_const.mul ((measurable_pi_apply f).comp measurable_fst)
    have hm_comp := (measurable_vrFovBoundedLoss 2).comp hpred
    have hb_comp : ∀ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), 0 ≤ vrFovBoundedLoss 2 (h ϕ z.1) z.2 ∧
        vrFovBoundedLoss 2 (h ϕ z.1) z.2 ≤ 4 := fun z ↦
      isBoundedLoss_iff.mp (isBoundedLoss_vrFovBoundedLoss 2) (h ϕ z.1) z.2
    fin_cases b
    · exact integrable_dirac_of_bounded z₀ hm_comp 4 hb_comp
    · exact integrable_dirac_of_bounded z₁ hm_comp 4 hb_comp

/-- **Four-BS VR FOV witness satisfying the variance-stability condition of `dmtfl_pac_bound`**
(`B = 4`, `F = 2`, `m = ![200, 200, 200, 200]`): verifies that all hypotheses of `dmtfl_pac_bound`
including `hvar` are jointly inhabited on a concrete 4-BS VR caching network. -/
theorem exists_vrFov_dmtfl_pac_witness_three_bs :
    ∃ (m : Fin 4 → ℕ)
      (μ : Fin 4 → Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (ℓ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (H ε δ : ℝ) (Λ : Set (Fin 4 → ℝ)) (α : Fin 4 → Fin 4 → ℝ)
      (𝒞 : Set (Fin 2 → ℝ)) (ℋ : Set (Fin 4 → (Fin 2 → ℝ))),
      (∀ i, 0 < m i) ∧ 0 < H ∧ IsBoundedLoss ℓ H ∧
      0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ Λ ⊆ simplexSet 4 ∧ Λ.Nonempty ∧
      IsMixingMatrix α ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      ℋ.Countable ∧ (∀ Φ ∈ ℋ, ∀ b, Φ b ∈ 𝒞) ∧
      (∀ Φ ∈ ℋ, ∀ b, Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ℓ (h (Φ b) z.1) z.2)) ∧
      (∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ℓ (h ϕ z.1) z.2) (μ b)) ∧
      Real.sqrt ((∑ i : Fin 4, ((m i : ℝ)⁻¹)) * ε *
        Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) + 3 * ε ≤ (4 : ℝ) * ε := by
  let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
  let μ : Fin 4 → Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := fun _ ↦ Measure.dirac z₀
  let h : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ϕ x f ↦ ϕ f * x f
  let ϕ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let 𝒞 : Set (Fin 2 → ℝ) := {ϕ₀}
  let ℋ : Set (Fin 4 → (Fin 2 → ℝ)) := {fun _ ↦ ϕ₀}
  have hw_simp : IsSimplexWeight (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) := by
    rw [isSimplexWeight_iff]
    exact ⟨fun _ ↦ by norm_num, by simp⟩
  refine ⟨![200, 200, 200, 200], μ, h, vrFovBoundedLoss 2, 4, 1 / 2, 1 / 2,
    simplexSet 4, fun _ _ ↦ 1 / 4, 𝒞, ℋ,
    ?_, by norm_num, isBoundedLoss_vrFovBoundedLoss 2,
    by norm_num, by norm_num, by norm_num, Subset.rfl,
    ⟨fun _ ↦ 1 / 4, mem_simplexSet_iff.mpr hw_simp⟩,
    ?_, fun _ ↦ Measure.dirac.isProbabilityMeasure,
    Set.countable_singleton _, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [isMixingMatrix_iff]
    intro b
    exact ⟨fun _ ↦ by norm_num, by simp⟩
  · intro Φ hΦ b
    rw [mem_singleton_iff] at hΦ
    subst hΦ
    exact mem_singleton _
  · intro Φ _ b
    have hpred : Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ((h (Φ b) z.1), z.2)) := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun f ↦ ?_) measurable_snd
      exact measurable_const.mul ((measurable_pi_apply f).comp measurable_fst)
    exact (measurable_vrFovBoundedLoss 2).comp hpred
  · intro b ϕ _
    have hpred : Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ((h ϕ z.1), z.2)) := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun f ↦ ?_) measurable_snd
      exact measurable_const.mul ((measurable_pi_apply f).comp measurable_fst)
    exact integrable_dirac_of_bounded z₀ ((measurable_vrFovBoundedLoss 2).comp hpred) 4
      fun z ↦ isBoundedLoss_iff.mp (isBoundedLoss_vrFovBoundedLoss 2) (h ϕ z.1) z.2
  · have hcov_le : (minL1CoverCard (simplexSet 4) (1 / 2) : ℝ) ≤ 6561 := by
      have hnat := minL1CoverCard_le_pow (B := 4) (Λ := simplexSet 4) Subset.rfl
        (by norm_num : (0 : ℝ) < 1 / 2)
      simp only [Nat.cast_ofNat] at hnat
      have hceil : Nat.ceil ((4 : ℝ) / (1 / 2)) = 8 := by
        rw [Nat.ceil_eq_iff (by norm_num)]
        norm_num
      rw [hceil] at hnat
      exact_mod_cast hnat
    have hlog_le : Real.log ((minL1CoverCard (simplexSet 4) (1 / 2) : ℝ) / (1 / 2)) ≤ 14 := by
      have h1 : (1 : ℝ) ≤ (minL1CoverCard (simplexSet 4) (1 / 2) : ℝ) :=
        Nat.one_le_cast.mpr (one_le_minL1CoverCard (B := 4) Subset.rfl
          ⟨fun _ ↦ 1 / 4, mem_simplexSet_iff.mpr hw_simp⟩ (by norm_num))
      rw [Real.log_le_iff_le_exp (div_pos (by linarith) (by norm_num))]
      have hexp14 : (13122 : ℝ) ≤ Real.exp 14 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp : (2 : ℝ) ^ 14 ≤ Real.exp 14 := by
          calc
            (2 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he1 14
            _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      linarith
    have hinside : (∑ i : Fin 4, ((↑(![200, 200, 200, 200] i) : ℝ)⁻¹)) * (1 / 2) *
        Real.log ((minL1CoverCard (simplexSet 4) (1 / 2) : ℝ) / (1 / 2)) ≤ (1 / 2 : ℝ) ^ 2 := by
      have hsum_inv : (∑ i : Fin 4, ((↑(![200, 200, 200, 200] i) : ℝ)⁻¹)) = 4 / 200 := by
        rw [Fin.sum_univ_four]
        norm_num
      nlinarith
    have hsqrt : Real.sqrt ((∑ i : Fin 4, ((↑(![200, 200, 200, 200] i) : ℝ)⁻¹)) * (1 / 2) *
        Real.log ((minL1CoverCard (simplexSet 4) (1 / 2) : ℝ) / (1 / 2))) ≤ 1 / 2 := by
      calc
        Real.sqrt ((∑ i : Fin 4, ((↑(![200, 200, 200, 200] i) : ℝ)⁻¹)) * (1 / 2) *
            Real.log ((minL1CoverCard (simplexSet 4) (1 / 2) : ℝ) / (1 / 2)))
          ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hinside
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    calc
      Real.sqrt ((∑ i : Fin 4, ((↑(![200, 200, 200, 200] i) : ℝ)⁻¹)) * (1 / 2) *
          Real.log ((minL1CoverCard (simplexSet 4) (1 / 2) : ℝ) / (1 / 2))) + 3 * (1 / 2)
        ≤ 1 / 2 + 3 * (1 / 2) := add_le_add hsqrt le_rfl
      _ = (4 : ℝ) * (1 / 2) := by norm_num

end IntendedDomainWitness

end Papers.arxiv_2512_02513
