module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14296.GlobalTwoDesign

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Counterexamples for Global 2-Design Hypotheses and Uniform Polynomial Mixing

This module formalizes counterexamples to two unstated or over-strong claims in Theorem
`\ref{thm:global-2design}` (`main-ce-qaoa.tex:1570–1620`, recorded
in `README.md#formalization-notes` Items 6 and 7):

1. **Higher-order (> 2-body) penalties (`README.md#formalization-notes` Item 6)**: `parityPen32` on
   `Fin 3 → Fin 2`
   has complete (hence connected) block-interaction graph `blockInteractionGraph parityPen32 = ⊤`,
   fails `IsPairwisePenalty`, and has `momentOperatorGap = 0` for every continuous or discrete angle
   distribution `μ_γ`, preventing approximate $2$-design formation at all depths
   (`momentOperatorGap_ceqaoaCaseILayerMeasure_parityPen32_eq_zero`,
   `not_isApproxUnitaryDesign_ceqaoaCaseILayerMeasure_parityPen32`).
2. **Narrow-density and edge-weight bottlenecks (`README.md#formalization-notes` Item 7)**:
   - Under `tentDensityENN δ` on `[0, δ]`, any bounded penalty collapses Case (i)'s two-step gap to
     $\Delta_2 \le 8 M \delta$ (`momentOperatorGap_ceqaoaCaseI_tent_le`,
     `not_isApproxUnitaryDesign_ceqaoaCaseI_tent`).
   - Under `threeBlockEdgeMeasure δ` ($1 - \delta$ on edge `(0, 1)`, $\delta / 2$ on `(0, 2)` and
     `(1, 2)`), Case (ii) has $\Delta_2 > 0$ yet $\Delta_2 \le 4\delta$, refuting any uniform
     $\mathrm{poly}(m, n)$ mixing bound without edge-weight lower bounds
     (`not_isApproxUnitaryDesign_threeBlockEdge_bottleneck`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open MeasureTheory ProbabilityTheory QuantumInformation
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixGroups ENNReal

section Counterexamples

private lemma twoCopyAd_sub_op {d : Type*} [Fintype d] (U : Matrix d d ℂ)
    (X Y : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    twoCopyAd U (X - Y) = twoCopyAd U X - twoCopyAd U Y := by
  simp [twoCopyAd_def, Matrix.mul_sub, Matrix.sub_mul]

private lemma twoCopyAd_unitary_haarTensorTwirl {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    twoCopyAd U (Matrix.haarTensorTwirl 2 X) = Matrix.haarTensorTwirl 2 X := by
  let U' : Matrix.unitaryGroup d ℂ := ⟨U, hU⟩
  let V := Matrix.piKronecker (fun _ : Fin 2 ↦ U)
  have hcomm := Matrix.commute_haarTensorTwirl_unitary 2 X U'
  have hunit : V * Vᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    simp [hu]
  rw [twoCopyAd_def]
  change V * Matrix.haarTensorTwirl 2 X * Vᴴ = Matrix.haarTensorTwirl 2 X
  rw [← hcomm, Matrix.mul_assoc, hunit, Matrix.mul_one]

private lemma measureTensorTwirl_productBlockMeasure_eq_of_fix {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    {X : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ}
    (hfix : ∀ R : Fin m → Matrix.unitaryGroup (Fin n) ℂ,
      twoCopyAd (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) X = X) :
    Matrix.measureTensorTwirl (productBlockMeasure ν) 2 X = X := by
  have hpref : ∀ k : ℕ, Matrix.measureTensorTwirl (blockPrefixMeasure ν k) 2 X = X := fun k ↦ by
    induction k with
    | zero => rw [blockPrefixMeasure_zero]; exact measureTensorTwirl_dirac_one 2 X
    | succ k ih =>
      rw [blockPrefixMeasure_succ]; split_ifs with hk
      · rw [measureTensorTwirl_singleBlockUnitary_mul, ih]
        have hpt : ∀ u : Matrix.unitaryGroup (Fin n) ℂ,
            Matrix.piKronecker (fun _ : Fin 2 ↦ (singleBlockUnitary ⟨k, hk⟩ u :
              Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * X *
            (Matrix.piKronecker (fun _ : Fin 2 ↦ (singleBlockUnitary ⟨k, hk⟩ u :
              Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ = X := fun u ↦ by
          simpa only [twoCopyAd_def, singleBlockUnitary_def] using
            hfix (Function.update 1 ⟨k, hk⟩ u)
        simp_rw [hpt, integral_const, probReal_univ, one_smul]
      · exact ih
  rw [productBlockMeasure_def]; exact hpref m

private lemma gap_eq_zero_of_fixed_witness {d : Type*} [Fintype d] [DecidableEq d]
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    {X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ} (hX0 : X ≠ 0)
    (hhaar : Matrix.haarTensorTwirl 2 X = 0)
    (hfix : Matrix.measureTensorTwirl μ 2 X = X) : momentOperatorGap μ = 0 := by
  let r := frobeniusNorm X
  have hr : 0 < r := frobeniusNorm_pos_iff.mpr hX0
  let X₁ : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := ((r : ℂ)⁻¹) • X
  have h1 : frobeniusNorm X₁ = 1 := by
    dsimp only [X₁]
    rw [frobeniusNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ hr.ne'
  have hhaar₁ : Matrix.haarTensorTwirl 2 X₁ = 0 := by
    simp [X₁, haarTensorTwirl_smul, hhaar]
  have hfix₁ : Matrix.measureTensorTwirl μ 2 X₁ = X₁ := by
    simp [X₁, measureTensorTwirl_smul, hfix]
  have hle := momentOperatorGap_le_frobeniusNorm_measureTensorTwirl_sub μ h1 hhaar₁
  rw [hfix₁, sub_self, frobeniusNorm_zero] at hle
  exact le_antisymm hle (momentOperatorGap_nonneg μ)

/-- Non-pairwise three-block parity penalty on `Fin 3 → Fin 2` (`README.md#formalization-notes` Item
6):
its block-interaction graph is complete (hence connected), yet `IsPairwisePenalty parityPen32`
fails and Theorem `\ref{thm:global-2design}` Case (i) collapses to zero gap for every
continuous $\mu_\gamma$. -/
def parityPen32 (z : Fin 3 → Fin 2) : ℝ :=
  if ((z 0).val + (z 1).val + (z 2).val) % 2 = 0 then 0 else 1

theorem blockInteractionGraph_parityPen32_eq_top : blockInteractionGraph parityPen32 = ⊤ := by
  ext b b'; simp only [SimpleGraph.top_adj]; refine ⟨fun h ↦ h.1, fun hbb ↦ ⟨hbb, ?_⟩⟩
  refine ⟨fun _ ↦ 0, 0, 1, 0, 1, fun heq ↦ ?_⟩
  fin_cases b <;> fin_cases b' <;>
    first
    | exact (hbb rfl).elim
    | (simp [twoBlockCost_def, parityPen32] at heq; norm_num at heq)

theorem connected_blockInteractionGraph_parityPen32 :
    (blockInteractionGraph parityPen32).Connected := by
  rw [blockInteractionGraph_parityPen32_eq_top]; exact SimpleGraph.connected_top

theorem not_isPairwisePenalty_parityPen32 : ¬ IsPairwisePenalty parityPen32 := by
  intro hpair
  have h := hpair (by decide : (0 : Fin 3) ≠ 1) (fun _ ↦ 0) (fun _ ↦ 1) 0 1 0 1
  simp [twoBlockCrossDiff_def, twoBlockCost_def, parityPen32] at h
  norm_num at h

/-- Nonzero $\ker(\Phi_{\mathrm{Haar}}^{(2)})$ witness fixed by all local product unitaries and all
`encodedCostMatrix parityPen32 γ` operators. -/
def parityWitness32 : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ :=
  let B : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ :=
    twoCopyBlockKronecker fun _ : Fin 3 ↦ 1 - Matrix.swapTensor (Fin 2)
  B - Matrix.haarTensorTwirl 2 B

private lemma parityWitness32_props :
    parityWitness32 ≠ 0 ∧ Matrix.haarTensorTwirl 2 parityWitness32 = 0 ∧
      (∀ R : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ,
        twoCopyAd (blockProductUnitary R : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
          parityWitness32 = parityWitness32) ∧
      (∀ γ : ℝ, twoCopyAd (encodedCostMatrix parityPen32 γ) parityWitness32 = parityWitness32) := by
  let B : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ :=
    twoCopyBlockKronecker fun _ : Fin 3 ↦ 1 - Matrix.swapTensor (Fin 2)
  have hhaar : Matrix.haarTensorTwirl 2 parityWitness32 = 0 := by
    change Matrix.haarTensorTwirl 2 (B - Matrix.haarTensorTwirl 2 B) = 0
    rw [haarTensorTwirl_sub, haarTensorTwirl_idem, sub_self]
  have hne : parityWitness32 ≠ 0 := by
    let σ₀ : Fin 2 → Fin 3 → Fin 2 := fun r _ ↦ if r = 0 then 0 else 1
    let τ₀ : Fin 2 → Fin 3 → Fin 2 := fun r b ↦
      if b = 0 then (if r = 0 then 1 else 0) else (if r = 0 then 0 else 1)
    have hB_entry : B σ₀ τ₀ = -1 := by
      simp [B, twoCopyBlockKronecker_apply, Fin.prod_univ_three, Matrix.swapTensor_apply,
        Matrix.one_apply, σ₀, τ₀, funext_iff, Fin.forall_fin_two]
    obtain ⟨α, β, hspan⟩ := Matrix.commute_forall_unitaryGroup_two_iff.mp
      fun U ↦ (Matrix.commute_haarTensorTwirl_unitary 2 B U).symm
    have hH_entry : (Matrix.haarTensorTwirl 2 B) σ₀ τ₀ = 0 := by
      have h1 : (1 : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ) σ₀ τ₀ = 0 :=
        Matrix.one_apply_ne fun h ↦ by simpa [σ₀, τ₀] using congrFun (congrFun h 0) 0
      have hsw : Matrix.swapTensor (Fin 3 → Fin 2) σ₀ τ₀ = 0 := by
        rw [Matrix.swapTensor_apply]
        split_ifs with h
        · exact absurd (congrFun h.1 1) (by decide)
        · rfl
      rw [hspan, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h1, hsw]; simp
    intro h0
    have hent := congrFun (congrFun h0 σ₀) τ₀
    change B σ₀ τ₀ - (Matrix.haarTensorTwirl 2 B) σ₀ τ₀ = 0 at hent
    rw [hB_entry, hH_entry, sub_zero] at hent; exact absurd hent (by norm_num)
  have hloc : ∀ R : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ,
      twoCopyAd (blockProductUnitary R : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ)
        parityWitness32 = parityWitness32 := fun R ↦ by
    change twoCopyAd _ (B - Matrix.haarTensorTwirl 2 B) = B - Matrix.haarTensorTwirl 2 B
    rw [twoCopyAd_sub_op, twoCopyAd_unitary_haarTensorTwirl (blockProductUnitary R).2 B]
    congr 1
    rw [twoCopyAd_def, piKronecker_two_blockProductUnitary, twoCopyBlockKronecker_conjTranspose,
      twoCopyBlockKronecker_mul, twoCopyBlockKronecker_mul]
    congr 1; funext b
    set Ub := Matrix.piKronecker fun _ : Fin 2 ↦ (R b : Matrix (Fin 2) (Fin 2) ℂ)
    have hUb : Ub * Ubᴴ = 1 := by
      simp only [Ub, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
      have hR := Matrix.mem_unitaryGroup_iff.mp (R b).2
      convert Matrix.piKronecker_one using 2; funext _; exact hR
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUb,
      (Matrix.commute_piKronecker_swapTensor (R b : Matrix (Fin 2) (Fin 2) ℂ)).eq,
      Matrix.mul_assoc, hUb, Matrix.mul_one]
  have hdiag : ∀ γ : ℝ,
      twoCopyAd (encodedCostMatrix parityPen32 γ) parityWitness32 = parityWitness32 := fun γ ↦ by
    change twoCopyAd _ (B - Matrix.haarTensorTwirl 2 B) = B - Matrix.haarTensorTwirl 2 B
    rw [twoCopyAd_sub_op,
      twoCopyAd_unitary_haarTensorTwirl (encodedCostMatrix_mem_unitaryGroup parityPen32 γ) B]
    congr 1; ext σ τ
    rw [encodedCostMatrix_def, twoCopyAd_diag]
    by_cases hB : B σ τ = 0
    · simp [hB]
    · have hneq2 : ∀ x y z w : Fin 2,
          (1 - Matrix.swapTensor (Fin 2)) ![x, y] ![z, w] ≠ 0 → x ≠ y ∧ z ≠ w := fun x y z w ↦ by
        fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
          simp [Matrix.swapTensor_apply, funext_iff, Fin.forall_fin_two]
      have hblk : ∀ b : Fin 3, σ 0 b ≠ σ 1 b ∧ τ 0 b ≠ τ 1 b := fun b ↦ by
        have hnz : (1 - Matrix.swapTensor (Fin 2)) (fun r ↦ σ r b) (fun r ↦ τ r b) ≠ 0 := by
          intro hz; apply hB
          change (twoCopyBlockKronecker fun _ : Fin 3 ↦ 1 - Matrix.swapTensor (Fin 2)) σ τ = 0
          rw [twoCopyBlockKronecker_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ b) hz
        rw [show (fun r ↦ σ r b) = ![σ 0 b, σ 1 b] from funext fun r ↦ by fin_cases r <;> rfl,
          show (fun r ↦ τ r b) = ![τ 0 b, τ 1 b] from funext fun r ↦ by fin_cases r <;> rfl] at hnz
        exact hneq2 _ _ _ _ hnz
      have hpen : ∀ u v : Fin 3 → Fin 2, (∀ b : Fin 3, u b ≠ v b) →
          parityPen32 u + parityPen32 v = 1 := fun u v huv ↦ by
        have hb0 : (u 0).val + (v 0).val = 1 := by
          have := (u 0).isLt; have := (v 0).isLt
          have hne : (u 0).val ≠ (v 0).val := fun h ↦ huv 0 (Fin.ext h); omega
        have hb1 : (u 1).val + (v 1).val = 1 := by
          have := (u 1).isLt; have := (v 1).isLt
          have hne : (u 1).val ≠ (v 1).val := fun h ↦ huv 1 (Fin.ext h); omega
        have hb2 : (u 2).val + (v 2).val = 1 := by
          have := (u 2).isLt; have := (v 2).isLt
          have hne : (u 2).val ≠ (v 2).val := fun h ↦ huv 2 (Fin.ext h); omega
        simp only [parityPen32]; split_ifs <;> norm_num <;> omega
      have hs := hpen (σ 0) (σ 1) fun b ↦ (hblk b).1
      have ht := hpen (τ 0) (τ 1) fun b ↦ (hblk b).2
      rw [show parityPen32 (σ 0) + parityPen32 (σ 1) - parityPen32 (τ 0) - parityPen32 (τ 1) = 0 by
        linarith]
      simp
  exact ⟨hne, hhaar, hloc, hdiag⟩

/-- **Errata Item 6 (zero gap for non-pairwise `parityPen32` under Case (i))**:
for ANY per-block probability laws $\nu$ and ANY continuous or discrete angle law $\mu_\gamma$,
the moment-operator spectral gap of `ceqaoaCaseILayerMeasure ν parityPen32 μ_γ` (and its two-step
square) vanishes identically despite `connected_blockInteractionGraph_parityPen32`. -/
theorem momentOperatorGap_ceqaoaCaseILayerMeasure_parityPen32_eq_zero
    (ν : Fin 3 → Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (μ_γ : Measure ℝ) [IsProbabilityMeasure μ_γ] :
    momentOperatorGap (ceqaoaCaseILayerMeasure ν parityPen32 μ_γ) = 0 ∧
      momentOperatorGap (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure ν parityPen32 μ_γ) 2) =
        0 := by
  obtain ⟨hne, hhaar, hloc, hdiag⟩ := parityWitness32_props
  have hfix : Matrix.measureTensorTwirl (ceqaoaCaseILayerMeasure ν parityPen32 μ_γ) 2
      parityWitness32 = parityWitness32 := by
    rw [measureTensorTwirl_ceqaoaCaseILayerMeasure]
    have hint : ∫ γ : ℝ, twoCopyAd (encodedCostMatrix parityPen32 γ) parityWitness32 ∂μ_γ =
        parityWitness32 := by
      simp_rw [hdiag, integral_const, probReal_univ, one_smul]
    rw [hint]
    exact measureTensorTwirl_productBlockMeasure_eq_of_fix ν hloc
  have hfix2 : Matrix.measureTensorTwirl
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure ν parityPen32 μ_γ) 2) 2
      parityWitness32 = parityWitness32 := by
    rw [measureTensorTwirl_iteratedCircuitMeasure_succ,
      measureTensorTwirl_iteratedCircuitMeasure_succ,
      measureTensorTwirl_iteratedCircuitMeasure_zero, hfix, hfix]
  exact ⟨gap_eq_zero_of_fixed_witness _ hne hhaar hfix,
    gap_eq_zero_of_fixed_witness _ hne hhaar hfix2⟩

/-- **Errata Item 6 (all-depth failure of Case (i) without `IsPairwisePenalty`)**:
for any $\nu$, $\mu_\gamma$, depth $L$, and $\varepsilon < 1$, `parityPen32` fails to produce an
$\varepsilon$-approximate unitary $2$-design on $U(8)$. -/
theorem not_isApproxUnitaryDesign_ceqaoaCaseILayerMeasure_parityPen32
    (ν : Fin 3 → Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (μ_γ : Measure ℝ) [IsProbabilityMeasure μ_γ] (L : ℕ) {ε : ℝ} (hε : ε < 1) :
    ¬ Matrix.IsApproxUnitaryDesign 2 ε
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure ν parityPen32 μ_γ) L) := by
  obtain ⟨hne, hhaar, hloc, hdiag⟩ := parityWitness32_props
  have hfix : Matrix.measureTensorTwirl (ceqaoaCaseILayerMeasure ν parityPen32 μ_γ) 2
      parityWitness32 = parityWitness32 := by
    rw [measureTensorTwirl_ceqaoaCaseILayerMeasure]
    have hint : ∫ γ : ℝ, twoCopyAd (encodedCostMatrix parityPen32 γ) parityWitness32 ∂μ_γ =
        parityWitness32 := by
      simp_rw [hdiag, integral_const, probReal_univ, one_smul]
    rw [hint]
    exact measureTensorTwirl_productBlockMeasure_eq_of_fix ν hloc
  have hnorm_pos : 0 < ‖parityWitness32‖ := norm_pos_iff.mpr hne
  refine not_isApproxUnitaryDesign_iteratedCircuitMeasure_of_witness _ L hhaar
    (by rw [hfix, sub_self, norm_zero]) ?_
  rw [mul_zero, add_zero]
  nlinarith

private def twoBlockSwapDiff (m n : ℕ) :
    Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
  blockSwapBasis (fun b : Fin m ↦ decide (b.val = 0)) -
    blockSwapBasis (fun b : Fin m ↦ decide (b.val = 1))

private lemma twoBlockSwapDiff_props {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.haarTensorTwirl 2 (twoBlockSwapDiff m n) = 0 ∧
      1 ≤ ‖twoBlockSwapDiff m n‖ ∧ ‖twoBlockSwapDiff m n‖ ≤ 2 ∧
      ∀ R : Fin m → Matrix.unitaryGroup (Fin n) ℂ,
        twoCopyAd (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
          (twoBlockSwapDiff m n) = twoBlockSwapDiff m n := by
  let η₁ : Fin m → Bool := fun b ↦ decide (b.val = 0)
  let η₂ : Fin m → Bool := fun b ↦ decide (b.val = 1)
  let π := Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, hm⟩
  have hcomp : ∀ b : Fin m, η₁ (π b) = η₂ b := fun b ↦ by
    by_cases h0 : b = ⟨0, by omega⟩
    · subst h0; simp [π, η₁, η₂]
    · by_cases h1 : b = ⟨1, hm⟩
      · subst h1; simp [π, η₁, η₂]
      · have hv0 : b.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hv1 : b.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; simp [η₁, η₂, hv0, hv1]
  have htr : (twoBlockSwapDiff m n).trace = 0 := by
    change (blockSwapBasis (m := m) (n := n) η₁ - blockSwapBasis η₂).trace = 0
    rw [Matrix.trace_sub, blockSwapBasis_def, blockSwapBasis_def,
      twoCopyBlockKronecker_trace, twoCopyBlockKronecker_trace]
    have heq : (∏ b : Fin m, (if η₁ b then Matrix.swapTensor (Fin n) else 1).trace) =
        ∏ b : Fin m, (if η₂ b then Matrix.swapTensor (Fin n) else 1).trace := by
      rw [← Equiv.prod_comp π (fun b ↦ (if η₁ b then Matrix.swapTensor (Fin n) else 1).trace)]
      exact Finset.prod_congr rfl fun b _ ↦ by rw [hcomp b]
    rw [heq, sub_self]
  have htrs : (twoBlockSwapDiff m n * Matrix.swapTensor (Fin m → Fin n)).trace = 0 := by
    change ((blockSwapBasis (m := m) (n := n) η₁ - blockSwapBasis η₂) *
      Matrix.swapTensor (Fin m → Fin n)).trace = 0
    have hmul : ∀ η : Fin m → Bool, blockSwapBasis (m := m) (n := n) η *
        Matrix.swapTensor (Fin m → Fin n) = blockSwapBasis (fun b ↦ !η b) := fun η ↦ by
      rw [blockSwapBasis_def, blockSwapBasis_def, ← twoCopyBlockKronecker_swapTensor,
        twoCopyBlockKronecker_mul]
      congr 1; funext b; cases η b <;> simp
    rw [Matrix.sub_mul, Matrix.trace_sub, hmul η₁, hmul η₂, blockSwapBasis_def,
      blockSwapBasis_def, twoCopyBlockKronecker_trace, twoCopyBlockKronecker_trace]
    have heq : (∏ b : Fin m, (if !η₁ b then Matrix.swapTensor (Fin n) else 1).trace) =
        ∏ b : Fin m, (if !η₂ b then Matrix.swapTensor (Fin n) else 1).trace := by
      rw [← Equiv.prod_comp π (fun b ↦ (if !η₁ b then Matrix.swapTensor (Fin n) else 1).trace)]
      exact Finset.prod_congr rfl fun b _ ↦ by rw [hcomp b]
    rw [heq, sub_self]
  have hcard : 2 ≤ Fintype.card (Fin m → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h2 : 2 ≤ n ^ 1 := by simpa using hn
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hhaar : Matrix.haarTensorTwirl 2 (twoBlockSwapDiff m n) = 0 := by
    rw [Matrix.haarTensorTwirl_two_eq hcard, htr, htrs]; simp
  have hnorm_basis : ∀ η : Fin m → Bool, ‖blockSwapBasis (m := m) (n := n) η‖ ≤ 1 := fun η ↦ by
    have hsq : ‖blockSwapBasis (m := m) (n := n) η‖ * ‖blockSwapBasis (m := m) (n := n) η‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, blockSwapBasis_conjTranspose,
        blockSwapBasis_mul_self]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (blockSwapBasis (m := m) (n := n) η)]
  have hle2 : ‖twoBlockSwapDiff m n‖ ≤ 2 :=
    (norm_sub_le _ _).trans (add_le_add (hnorm_basis η₁) (hnorm_basis η₂) |>.trans_eq (by norm_num))
  let σ₀ : Fin 2 → Fin m → Fin n :=
    fun r b ↦ if r = 1 ∧ b.val = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hge1 : 1 ≤ ‖twoBlockSwapDiff m n‖ := by
    have h0 : blockSwapBasis (m := m) (n := n) η₁ σ₀ σ₀ = 0 := by
      rw [blockSwapBasis_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m)) ?_
      simp [η₁, σ₀, Fin.ext_iff]
    have h1 : blockSwapBasis (m := m) (n := n) η₂ σ₀ σ₀ = 1 := by
      rw [blockSwapBasis_apply]
      refine Finset.prod_eq_one fun b _ ↦ ?_
      by_cases hb1 : b.val = 1
      · simp [η₂, σ₀, hb1]
      · simp [η₂, σ₀, hb1]
    have hent := Matrix.norm_apply_le_l2_opNorm (twoBlockSwapDiff m n) σ₀ σ₀
    change ‖blockSwapBasis (m := m) (n := n) η₁ σ₀ σ₀ -
      blockSwapBasis (m := m) (n := n) η₂ σ₀ σ₀‖ ≤ _ at hent
    rw [h0, h1, zero_sub, norm_neg, norm_one] at hent
    exact hent
  have hloc : ∀ R : Fin m → Matrix.unitaryGroup (Fin n) ℂ,
      twoCopyAd (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
        (twoBlockSwapDiff m n) = twoBlockSwapDiff m n := fun R ↦ by
    change twoCopyAd _ (blockSwapBasis η₁ - blockSwapBasis η₂) = _
    rw [twoCopyAd_sub_op, twoCopyAd_def, twoCopyAd_def,
      blockProductUnitary_conj_blockSwapBasis, blockProductUnitary_conj_blockSwapBasis]; rfl
  exact ⟨hhaar, hge1, hle2, hloc⟩

private lemma frobeniusNorm_twoCopyAd_encodedCostMatrix_sub_le {m n : ℕ}
    (pen : (Fin m → Fin n) → ℝ) {M δ γ : ℝ} (hM : ∀ z, |pen z| ≤ M)
    (hγ0 : 0 ≤ γ) (hγδ : γ ≤ δ)
    (X : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    frobeniusNorm (twoCopyAd (encodedCostMatrix pen γ) X - X) ≤
      4 * M * δ * frobeniusNorm X := by
  by_cases hne : Nonempty (Fin m → Fin n)
  swap
  · have : IsEmpty (Fin 2 → Fin m → Fin n) := ⟨fun σ ↦ hne ⟨σ 0⟩⟩
    rw [Subsingleton.elim (twoCopyAd (encodedCostMatrix pen γ) X - X) 0,
      Subsingleton.elim X 0, frobeniusNorm_zero, mul_zero]
  obtain ⟨z₀⟩ := hne
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z₀)
  have hδ0 : 0 ≤ δ := hγ0.trans hγδ
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hδ0)
      (frobeniusNorm_nonneg X))).mp ?_
  rw [frobeniusNorm_sq, mul_pow, frobeniusNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  rw [Matrix.sub_apply, encodedCostMatrix_def, twoCopyAd_diag, ← sub_one_mul, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
  let θ := -(γ * (pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1)))
  have hexp : Complex.exp (-Complex.I * (γ : ℂ) *
      ((pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1) : ℝ) : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1; simp only [θ]; push_cast; ring
  rw [hexp]
  refine (Complex.norm_exp_ofReal_mul_I_sub_one_le θ).trans ?_
  have hlin : |pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1)| ≤ 4 * M := by
    have h1 : |pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1)| ≤
        |pen (σ 0) + pen (σ 1) - pen (τ 0)| + |pen (τ 1)| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (pen (σ 0) + pen (σ 1) - pen (τ 0)) (pen (τ 1))
    have h2 : |pen (σ 0) + pen (σ 1) - pen (τ 0)| ≤ |pen (σ 0) + pen (σ 1)| + |pen (τ 0)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (pen (σ 0) + pen (σ 1)) (pen (τ 0))
    have h3 : |pen (σ 0) + pen (σ 1)| ≤ |pen (σ 0)| + |pen (σ 1)| := abs_add_le _ _
    linarith [hM (σ 0), hM (σ 1), hM (τ 0), hM (τ 1)]
  rw [show |θ| = |γ| * |pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1)| by
    simp [θ, abs_neg, abs_mul]]
  rw [abs_of_nonneg hγ0]
  calc γ * |pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1)|
      ≤ δ * (4 * M) := mul_le_mul hγδ hlin (abs_nonneg _) hδ0
    _ = 4 * M * δ := by ring

private lemma norm_twoCopyAd_encodedCostMatrix_sub_le {m n : ℕ}
    (pen : (Fin m → Fin n) → ℝ) {M δ γ : ℝ} (hM : ∀ z, |pen z| ≤ M)
    (hγ0 : 0 ≤ γ) (hγδ : γ ≤ δ)
    (X : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ‖twoCopyAd (encodedCostMatrix pen γ) X - X‖ ≤ 4 * M * δ * ‖X‖ := by
  by_cases hne : Nonempty (Fin m → Fin n)
  swap
  · have : IsEmpty (Fin 2 → Fin m → Fin n) := ⟨fun σ ↦ hne ⟨σ 0⟩⟩
    rw [Subsingleton.elim (twoCopyAd (encodedCostMatrix pen γ) X - X) 0,
      Subsingleton.elim X 0, norm_zero, mul_zero]
  obtain ⟨z₀⟩ := hne
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z₀)
  have hδ0 : 0 ≤ δ := hγ0.trans hγδ
  let w : (Fin 2 → Fin m → Fin n) → ℂ := fun σ ↦
    Complex.exp (-Complex.I * (γ : ℂ) * ((pen (σ 0) + pen (σ 1) : ℝ) : ℂ))
  have hpi : Matrix.piKronecker (fun _ : Fin 2 ↦ encodedCostMatrix pen γ) = Matrix.diagonal w := by
    ext α β
    simp only [encodedCostMatrix_def, Matrix.piKronecker_apply, Fin.prod_univ_two,
      Matrix.diagonal_apply, w]
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte, ← Complex.exp_add]; congr 1; push_cast; ring
    · have hne' : ¬ (α 0 = β 0 ∧ α 1 = β 1) := fun ⟨h0, h1⟩ ↦
        hαβ (funext fun r ↦ by fin_cases r <;> assumption)
      by_cases h0 : α 0 = β 0
      · have h1 : α 1 ≠ β 1 := fun h1 ↦ hne' ⟨h0, h1⟩
        simp [hαβ, h0, h1]
      · simp [hαβ, h0]
  let D : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ := Matrix.diagonal w
  have hD_sub : ‖D - 1‖ ≤ 2 * M * δ := by
    rw [show D - 1 = Matrix.diagonal (fun σ ↦ w σ - 1) by
      ext σ τ; simp only [D, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hδ0)).mpr fun σ ↦ ?_
    let θ := -(γ * (pen (σ 0) + pen (σ 1)))
    rw [show w σ = Complex.exp ((θ : ℂ) * Complex.I) by
      simp only [w, θ]; congr 1; push_cast; ring]
    refine (Complex.norm_exp_ofReal_mul_I_sub_one_le θ).trans ?_
    rw [show |θ| = γ * |pen (σ 0) + pen (σ 1)| by
      simp [θ, abs_neg, abs_mul, abs_of_nonneg hγ0]]
    calc γ * |pen (σ 0) + pen (σ 1)|
        ≤ δ * (M + M) := mul_le_mul hγδ
          ((abs_add_le _ _).trans (add_le_add (hM (σ 0)) (hM (σ 1))))
          (abs_nonneg _) hδ0
      _ = 2 * M * δ := by ring
  have hDh_sub : ‖Dᴴ - 1‖ ≤ 2 * M * δ := by
    rw [← Matrix.conjTranspose_one (α := ℂ), ← Matrix.conjTranspose_sub,
      Matrix.l2_opNorm_conjTranspose]
    exact hD_sub
  have hDh_norm : ‖Dᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose, show D = Matrix.diagonal w from rfl,
      Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ ?_
    rw [show w σ = Complex.exp (((-(γ * (pen (σ 0) + pen (σ 1))) : ℝ) : ℂ) * Complex.I) by
      simp only [w]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsplit : twoCopyAd (encodedCostMatrix pen γ) X - X =
      (D - 1) * X * Dᴴ + X * (Dᴴ - 1) := by
    rw [twoCopyAd_def, hpi]
    change D * X * Dᴴ - X = (D - 1) * X * Dᴴ + X * (Dᴴ - 1)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul]; abel
  rw [hsplit]
  calc ‖(D - 1) * X * Dᴴ + X * (Dᴴ - 1)‖
      ≤ ‖(D - 1) * X * Dᴴ‖ + ‖X * (Dᴴ - 1)‖ := norm_add_le _ _
    _ ≤ (‖D - 1‖ * ‖X‖) * ‖Dᴴ‖ + ‖X‖ * ‖Dᴴ - 1‖ :=
        add_le_add ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
          (Matrix.l2_opNorm_mul _ _)
    _ ≤ (2 * M * δ * ‖X‖) * 1 + ‖X‖ * (2 * M * δ) := by
        refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hD_sub (norm_nonneg _))
          hDh_norm (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hδ0) (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hDh_sub (norm_nonneg _))
    _ = 4 * M * δ * ‖X‖ := by ring

/-- **Errata Item 7 (narrow-density gap collapse for Theorem `\ref{thm:global-2design}` Case (i))**:
for any $m \ge 2, n \ge 2$, any bounded penalty `|pen z| ≤ M`, and the narrow tent density
`tentDensityENN δ` on $[0, \delta]$, the two-step spectral gap satisfies $\Delta_2 \le 8 M \delta$
and depth-$L$ circuits fail `Matrix.IsApproxUnitaryDesign 2 ε` whenever
$2\varepsilon + 8 L M \delta < 1$. -/
theorem momentOperatorGap_ceqaoaCaseI_tent_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (pen : (Fin m → Fin n) → ℝ) {M δ : ℝ} (hM : ∀ z, |pen z| ≤ M) (hδ : 0 < δ) :
    let μ_γ := MeasureTheory.volume.withDensity (tentDensityENN δ)
    let layer := ceqaoaCaseILayerMeasure ν pen μ_γ
    momentOperatorGap (iteratedCircuitMeasure layer 2) ≤ 8 * M * δ := by
  have : IsProbabilityMeasure (MeasureTheory.volume.withDensity (tentDensityENN δ)) :=
    isProbabilityMeasure_tentDensityENN hδ
  intro μ_γ layer
  obtain ⟨hhaar, hge1, _, hloc⟩ := twoBlockSwapDiff_props hm hn
  let Y := twoBlockSwapDiff m n
  have hY0 : Y ≠ 0 := fun h ↦ by
    have hnorm0 : ‖Y‖ = 0 := by simp [h]
    linarith [hge1]
  let r := frobeniusNorm Y
  have hr : 0 < r := frobeniusNorm_pos_iff.mpr hY0
  let X : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ := ((r : ℂ)⁻¹) • Y
  have hX_norm : frobeniusNorm X = 1 := by
    dsimp only [X]
    rw [frobeniusNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ hr.ne'
  have hX_haar : Matrix.haarTensorTwirl 2 X = 0 := by
    simp [X, Y, haarTensorTwirl_smul, hhaar]
  have hX_loc : ∀ R : Fin m → Matrix.unitaryGroup (Fin n) ℂ,
      twoCopyAd (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) X = X :=
    fun R ↦ by dsimp only [X, Y]; rw [twoCopyAd_smul, hloc R]
  have hstep1 : frobeniusNorm (Matrix.measureTensorTwirl layer 2 X - X) ≤ 4 * M * δ := by
    have htw : Matrix.measureTensorTwirl layer 2 X - X =
        Matrix.measureTensorTwirl (productBlockMeasure ν) 2
          (∫ γ, (twoCopyAd (encodedCostMatrix pen γ) X - X) ∂μ_γ) := by
      rw [measureTensorTwirl_ceqaoaCaseILayerMeasure]
      have hsub_int : ∫ γ, twoCopyAd (encodedCostMatrix pen γ) X ∂μ_γ - X =
          ∫ γ, (twoCopyAd (encodedCostMatrix pen γ) X - X) ∂μ_γ := by
        have hconst : X = ∫ _, X ∂μ_γ := by simp
        conv_lhs => rhs; rw [hconst]
        exact (integral_sub (integrable_twoCopyAd_encodedCost pen μ_γ X) (integrable_const X)).symm
      calc Matrix.measureTensorTwirl (productBlockMeasure ν) 2
              (∫ γ, twoCopyAd (encodedCostMatrix pen γ) X ∂μ_γ) - X
          = Matrix.measureTensorTwirl (productBlockMeasure ν) 2
              (∫ γ, twoCopyAd (encodedCostMatrix pen γ) X ∂μ_γ) -
            Matrix.measureTensorTwirl (productBlockMeasure ν) 2 X := by
              rw [measureTensorTwirl_productBlockMeasure_eq_of_fix ν hX_loc]
        _ = Matrix.measureTensorTwirl (productBlockMeasure ν) 2
              (∫ γ, twoCopyAd (encodedCostMatrix pen γ) X ∂μ_γ - X) :=
              (measureTensorTwirl_sub _ _ _ _).symm
        _ = _ := by rw [hsub_int]
    rw [htw]
    refine (frobeniusNorm_measureTensorTwirl_le _ 2 _).trans ?_
    have hint_diff : Integrable (fun γ : ℝ ↦ twoCopyAd (encodedCostMatrix pen γ) X - X) μ_γ :=
      (integrable_twoCopyAd_encodedCost pen μ_γ X).sub (integrable_const X)
    refine (frobeniusNorm_integral_le hint_diff).trans ?_
    have hint_frob : Integrable
        (fun γ : ℝ ↦ frobeniusNorm (twoCopyAd (encodedCostMatrix pen γ) X - X)) μ_γ := by
      have hcont : Continuous fun γ : ℝ ↦
          frobeniusNorm (twoCopyAd (encodedCostMatrix pen γ) X - X) := by
        have h1 : Continuous fun U : Matrix.unitaryGroup (Fin m → Fin n) ℂ ↦
            twoCopyAd (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) X := by
          simpa only [twoCopyAd_def] using Matrix.continuous_unitaryGroup_piKronecker_conj 2 X
        exact continuous_frobeniusNorm.comp
          ((h1.comp (continuous_encodedCostUnitary pen)).sub continuous_const)
      exact Integrable.of_bound hcont.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun γ ↦ by
          have h1 : frobeniusNorm (twoCopyAd (encodedCostMatrix pen γ) X - X) ≤
              frobeniusNorm (twoCopyAd (encodedCostMatrix pen γ) X) + frobeniusNorm X :=
            frobeniusNorm_sub_le _ _
          rw [frobeniusNorm_twoCopyAd (encodedCostMatrix_mem_unitaryGroup pen γ) X, hX_norm] at h1
          rw [Real.norm_of_nonneg (frobeniusNorm_nonneg _)]
          linarith)
    have hae : ∀ᵐ γ ∂μ_γ,
        frobeniusNorm (twoCopyAd (encodedCostMatrix pen γ) X - X) ≤ 4 * M * δ := by
      filter_upwards [ae_mem_Icc_tentDensityENN hδ] with γ hγ
      have hbd := frobeniusNorm_twoCopyAd_encodedCostMatrix_sub_le pen hM hγ.1 hγ.2 X
      rwa [hX_norm, mul_one] at hbd
    exact (integral_mono_ae hint_frob (integrable_const _) hae).trans (by simp)
  have hstep2 : frobeniusNorm
      (Matrix.measureTensorTwirl (iteratedCircuitMeasure layer 2) 2 X - X) ≤ 8 * M * δ := by
    rw [measureTensorTwirl_iteratedCircuitMeasure_succ,
      measureTensorTwirl_iteratedCircuitMeasure_succ,
      measureTensorTwirl_iteratedCircuitMeasure_zero]
    have hsp : Matrix.measureTensorTwirl layer 2 (Matrix.measureTensorTwirl layer 2 X) - X =
        Matrix.measureTensorTwirl layer 2 (Matrix.measureTensorTwirl layer 2 X - X) +
          (Matrix.measureTensorTwirl layer 2 X - X) := by
      rw [measureTensorTwirl_sub]; abel
    rw [hsp]
    let D1 := Matrix.measureTensorTwirl layer 2 X - X
    calc frobeniusNorm (Matrix.measureTensorTwirl layer 2 D1 + D1)
        ≤ frobeniusNorm (Matrix.measureTensorTwirl layer 2 D1) +
            frobeniusNorm D1 := frobeniusNorm_add_le _ _
      _ ≤ frobeniusNorm D1 + frobeniusNorm D1 :=
          add_le_add (frobeniusNorm_measureTensorTwirl_le _ 2 _) le_rfl
      _ ≤ 4 * M * δ + 4 * M * δ := add_le_add hstep1 hstep1
      _ = 8 * M * δ := by ring
  exact (momentOperatorGap_le_frobeniusNorm_measureTensorTwirl_sub _ hX_norm hX_haar).trans hstep2

/-- **Errata Item 7 (non-design depth lower bound for Case (i) under narrow tent densities)**:
whenever $2\varepsilon + 8 L M \delta < 1$, depth-$L$ Case (i) circuits under `tentDensityENN δ`
fail `Matrix.IsApproxUnitaryDesign 2 ε`. -/
theorem not_isApproxUnitaryDesign_ceqaoaCaseI_tent {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (pen : (Fin m → Fin n) → ℝ) (L : ℕ) {M ε δ : ℝ} (hM : ∀ z, |pen z| ≤ M)
    (hδ : 0 < δ) (hbd : 2 * ε + 8 * (L : ℝ) * M * δ < 1) :
    let μ_γ := MeasureTheory.volume.withDensity (tentDensityENN δ)
    ¬ Matrix.IsApproxUnitaryDesign 2 ε
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure ν pen μ_γ) L) := by
  have : IsProbabilityMeasure (MeasureTheory.volume.withDensity (tentDensityENN δ)) :=
    isProbabilityMeasure_tentDensityENN hδ
  intro μ_γ
  by_cases hε : 0 ≤ ε
  swap
  · exact fun hdes ↦ hε ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp hdes).2.1
  obtain ⟨hhaar, hge1, hle2, hloc⟩ := twoBlockSwapDiff_props hm hn
  let Y := twoBlockSwapDiff m n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ ↦ ⟨0, by omega⟩))
  have hstep : ‖Matrix.measureTensorTwirl (ceqaoaCaseILayerMeasure ν pen μ_γ) 2 Y - Y‖ ≤
      8 * M * δ := by
    have htw : Matrix.measureTensorTwirl (ceqaoaCaseILayerMeasure ν pen μ_γ) 2 Y - Y =
        Matrix.measureTensorTwirl (productBlockMeasure ν) 2
          (∫ γ, (twoCopyAd (encodedCostMatrix pen γ) Y - Y) ∂μ_γ) := by
      rw [measureTensorTwirl_ceqaoaCaseILayerMeasure]
      have hconst : Y = ∫ _, Y ∂μ_γ := by simp
      have hsub_int : ∫ γ, twoCopyAd (encodedCostMatrix pen γ) Y ∂μ_γ - Y =
          ∫ γ, (twoCopyAd (encodedCostMatrix pen γ) Y - Y) ∂μ_γ := by
        conv_lhs => rhs; rw [hconst]
        exact (integral_sub (integrable_twoCopyAd_encodedCost pen μ_γ Y) (integrable_const Y)).symm
      rw [← hsub_int, measureTensorTwirl_sub,
        measureTensorTwirl_productBlockMeasure_eq_of_fix ν hloc]
    rw [htw]
    refine (norm_measureTensorTwirl_le _ 2 _).trans ?_
    have hint_diff : Integrable (fun γ : ℝ ↦ twoCopyAd (encodedCostMatrix pen γ) Y - Y) μ_γ :=
      (integrable_twoCopyAd_encodedCost pen μ_γ Y).sub (integrable_const Y)
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_norm : Integrable (fun γ : ℝ ↦ ‖twoCopyAd (encodedCostMatrix pen γ) Y - Y‖) μ_γ :=
      hint_diff.norm
    have hae : ∀ᵐ γ ∂μ_γ, ‖twoCopyAd (encodedCostMatrix pen γ) Y - Y‖ ≤ 8 * M * δ := by
      filter_upwards [ae_mem_Icc_tentDensityENN hδ] with γ hγ
      calc ‖twoCopyAd (encodedCostMatrix pen γ) Y - Y‖
          ≤ 4 * M * δ * ‖Y‖ := norm_twoCopyAd_encodedCostMatrix_sub_le pen hM hγ.1 hγ.2 Y
        _ ≤ 4 * M * δ * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = 8 * M * δ := by ring
    exact (integral_mono_ae hint_norm (integrable_const _) hae).trans (by simp)
  refine not_isApproxUnitaryDesign_iteratedCircuitMeasure_of_witness _ L hhaar hstep ?_
  nlinarith [mul_le_mul_of_nonneg_left hle2 hε]

/-- Three-block pairwise collision edge penalty for Case (ii) bottleneck counterexamples
(`m = 3, n = 2`, `README.md#formalization-notes` Item 7). -/
def threeBlockEdgePen (e : Fin 3 × Fin 3) (z : Fin 3 → Fin 2) : ℝ :=
  if z e.1 = z e.2 then 2 else 0

/-- Sum of pairwise collision penalties across `{0, 1, 2}` (`blockInteractionGraph = ⊤`). -/
def threeBlockTotalPen (z : Fin 3 → Fin 2) : ℝ :=
  threeBlockEdgePen (0, 1) z + threeBlockEdgePen (0, 2) z + threeBlockEdgePen (1, 2) z

/-- Non-uniform probability distribution on edges placing weight `1 - δ` on `(0, 1)` and `δ / 2`
each on `(0, 2)` and `(1, 2)`. -/
def threeBlockEdgeMeasure (δ : ℝ) : Measure (Fin 3 × Fin 3) :=
  (ENNReal.ofReal (1 - δ)) • Measure.dirac (0, 1) +
    (ENNReal.ofReal (δ / 2)) • Measure.dirac (0, 2) +
    (ENNReal.ofReal (δ / 2)) • Measure.dirac (1, 2)

private lemma threeBlockEdgeMeasure_singleton (δ : ℝ) (e : Fin 3 × Fin 3) :
    threeBlockEdgeMeasure δ {e} =
      if e = (0, 1) then ENNReal.ofReal (1 - δ)
      else if e = (0, 2) ∨ e = (1, 2) then ENNReal.ofReal (δ / 2) else 0 := by
  simp only [threeBlockEdgeMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rcases eq_or_ne e (0, 1) with rfl | h01
  · simp
  · rcases eq_or_ne e (0, 2) with rfl | h02
    · simp
    · rcases eq_or_ne e (1, 2) with rfl | h12
      · simp
      · simp [h01, h01.symm, h02, h02.symm, h12, h12.symm]

/-- Probability measure instance for `threeBlockEdgeMeasure δ` when `0 < δ < 1`. -/
lemma isProbabilityMeasure_threeBlockEdgeMeasure {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsProbabilityMeasure (threeBlockEdgeMeasure δ) := by
  refine ⟨?_⟩
  simp only [threeBlockEdgeMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by positivity),
    ← ENNReal.ofReal_add (by linarith) (by positivity),
    show (1 - δ) + δ / 2 + δ / 2 = 1 by ring, ENNReal.ofReal_one]

/-- **Errata Item 7 (small-edge-weight bottleneck for Theorem `\ref{thm:global-2design}` Case
(ii))**: for every $0 < \delta < 1$, `threeBlockEdgeMeasure δ` satisfies all hypotheses of
Case (ii) at $\gamma = 1$ (so `0 < Δ₂`), yet collapses the moment-operator gap to
$\Delta_2 \le 4\delta$ and prevents $\varepsilon$-approximate $2$-design formation whenever
$2\varepsilon + 4 L \delta < 1$. -/
theorem not_isApproxUnitaryDesign_threeBlockEdge_bottleneck
    (ν : Fin 3 → Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let _ := isProbabilityMeasure_threeBlockEdgeMeasure hδ0 hδ1
    let νH : Fin 3 → Measure (Matrix.unitaryGroup (Fin 2) ℂ) :=
      fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)
    (blockInteractionGraph threeBlockTotalPen).Connected ∧
      0 < momentOperatorGap (iteratedCircuitMeasure
        (ceqaoaCaseIILayerMeasure νH threeBlockEdgePen (threeBlockEdgeMeasure δ) 1) 2) ∧
      momentOperatorGap (iteratedCircuitMeasure
        (ceqaoaCaseIILayerMeasure ν threeBlockEdgePen (threeBlockEdgeMeasure δ) 1) 2) ≤ 4 * δ ∧
      ∀ (L : ℕ) {ε : ℝ}, 2 * ε + 4 * (L : ℝ) * δ < 1 →
        ¬ Matrix.IsApproxUnitaryDesign 2 ε
          (iteratedCircuitMeasure
            (ceqaoaCaseIILayerMeasure ν threeBlockEdgePen (threeBlockEdgeMeasure δ) 1) L) := by
  intro _ νH
  have hconn : (blockInteractionGraph threeBlockTotalPen).Connected := by
    have htop : blockInteractionGraph threeBlockTotalPen = ⊤ := by
      ext b b'; simp only [SimpleGraph.top_adj]; refine ⟨fun h ↦ h.1, fun hbb ↦ ⟨hbb, ?_⟩⟩
      refine ⟨fun _ ↦ 0, 0, 1, 0, 1, fun heq ↦ ?_⟩
      fin_cases b <;> fin_cases b' <;>
        first
        | exact (hbb rfl).elim
        | simp [twoBlockCost_def, threeBlockTotalPen, threeBlockEdgePen] at heq
    rw [htop]; exact SimpleGraph.connected_top
  have hgap_pos : 0 < momentOperatorGap (iteratedCircuitMeasure
      (ceqaoaCaseIILayerMeasure νH threeBlockEdgePen (threeBlockEdgeMeasure δ) 1) 2) := by
    refine momentOperatorGap_pos_ceqaoaCaseII threeBlockTotalPen hconn threeBlockEdgePen
      (threeBlockEdgeMeasure δ) 1 fun b b' hadj ↦ ?_
    have hbb : b ≠ b' := ((blockInteractionGraph_adj _ b b').mp hadj).1
    let e := if b.val < b'.val then (b, b') else (b', b)
    refine ⟨e, ?_, ?_, fun _ ↦ 0, ?_⟩
    · rw [threeBlockEdgeMeasure_singleton δ e]
      fin_cases b <;> fin_cases b' <;> simp_all [e]
    · intro z₁ z₂ h1 h2; fin_cases b <;> fin_cases b' <;> simp_all [e, threeBlockEdgePen]
    · rw [one_lt_operatorSchmidtRank_twoQuditDiagGate_iff_exists_exp_ne_one (by decide)]
      refine ⟨0, 1, 0, 1, ?_⟩
      have hdiff : twoBlockCrossDiff (threeBlockEdgePen e) (fun _ ↦ 0) b b' 0 1 0 1 = 4 := by
        fin_cases b <;> fin_cases b' <;>
          simp_all [e, twoBlockCrossDiff_def, twoBlockCost_def, threeBlockEdgePen] <;> norm_num
      rw [hdiff]; exact exp_neg_four_I_ne_one
  let B : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ :=
    blockSwapBasis ![false, false, true]
  let Y := B - Matrix.haarTensorTwirl 2 B
  have hY_haar : Matrix.haarTensorTwirl 2 Y = 0 := by
    change Matrix.haarTensorTwirl 2 (B - Matrix.haarTensorTwirl 2 B) = 0
    rw [haarTensorTwirl_sub, haarTensorTwirl_idem, sub_self]
  have hB_norm : ‖B‖ ≤ 1 := by
    have hsq : ‖B‖ * ‖B‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, blockSwapBasis_conjTranspose,
        blockSwapBasis_mul_self]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg B]
  have hY_le2 : ‖Y‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hH : ‖Matrix.haarTensorTwirl 2 B‖ ≤ 1 := by
      rw [Matrix.haarTensorTwirl_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ U : Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ,
          ‖Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix _ _ ℂ)) * B *
            (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix _ _ ℂ)))ᴴ‖ ≤ 1 := fun U ↦ by
        rw [← twoCopyAd_def]
        exact (norm_twoCopyAd_unitary_le U.2 B).trans hB_norm
      exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall hpt)).trans (by simp)
    linarith
  have hY_ge1 : 1 ≤ ‖Y‖ := by
    let σ₀ : Fin 2 → Fin 3 → Fin 2 := ![ ![0, 0, 0], ![1, 0, 1] ]
    let τ₀ : Fin 2 → Fin 3 → Fin 2 := ![ ![0, 0, 1], ![1, 0, 0] ]
    have hB_ent : B σ₀ τ₀ = 1 := by
      simp [B, blockSwapBasis_apply, Fin.prod_univ_three, σ₀, τ₀]
    obtain ⟨α, β, hspan⟩ := Matrix.commute_forall_unitaryGroup_two_iff.mp
      fun U ↦ (Matrix.commute_haarTensorTwirl_unitary 2 B U).symm
    have hH_ent : (Matrix.haarTensorTwirl 2 B) σ₀ τ₀ = 0 := by
      have h1 : (1 : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ) σ₀ τ₀ = 0 :=
        Matrix.one_apply_ne fun h ↦ by simpa [σ₀, τ₀] using congrFun (congrFun h 0) 2
      have hsw : Matrix.swapTensor (Fin 3 → Fin 2) σ₀ τ₀ = 0 := by
        rw [Matrix.swapTensor_apply]
        split_ifs with h
        · exact absurd (congrFun h.1 0) (by decide)
        · rfl
      rw [hspan, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h1, hsw]; simp
    have hent := Matrix.norm_apply_le_l2_opNorm Y σ₀ τ₀
    change ‖B σ₀ τ₀ - (Matrix.haarTensorTwirl 2 B) σ₀ τ₀‖ ≤ _ at hent
    rwa [hB_ent, hH_ent, sub_zero, norm_one] at hent
  have hY0 : Y ≠ 0 := fun h ↦ by
    have : ‖Y‖ = 0 := by simp [h]
    linarith
  have hloc : ∀ R : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ,
      twoCopyAd (blockProductUnitary R : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) Y = Y :=
    fun R ↦ by
      change twoCopyAd _ (B - Matrix.haarTensorTwirl 2 B) = _
      rw [twoCopyAd_sub_op, twoCopyAd_def, blockProductUnitary_conj_blockSwapBasis,
        twoCopyAd_unitary_haarTensorTwirl (blockProductUnitary R).2 B]
  have h01 : twoCopyAd (encodedCostMatrix (threeBlockEdgePen (0, 1)) 1) Y = Y := by
    change twoCopyAd _ (B - Matrix.haarTensorTwirl 2 B) = _
    rw [twoCopyAd_sub_op, twoCopyAd_unitary_haarTensorTwirl
      (encodedCostMatrix_mem_unitaryGroup (threeBlockEdgePen (0, 1)) 1) B]
    congr 1; ext σ τ
    rw [encodedCostMatrix_def, twoCopyAd_diag]
    by_cases hB0 : B σ τ = 0
    · simp [hB0]
    · have hmatch : ∀ b : Fin 3, (![false, false, true] : Fin 3 → Bool) b = false →
          σ 0 b = τ 0 b ∧ σ 1 b = τ 1 b := fun b hb ↦ by
        by_contra hbad
        apply hB0
        dsimp only [B]
        rw [blockSwapBasis_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb, hbad])
      have h0 := hmatch 0 rfl
      have h1 := hmatch 1 rfl
      have hp0 : threeBlockEdgePen (0, 1) (σ 0) = threeBlockEdgePen (0, 1) (τ 0) := by
        simp [threeBlockEdgePen, h0.1, h1.1]
      have hp1 : threeBlockEdgePen (0, 1) (σ 1) = threeBlockEdgePen (0, 1) (τ 1) := by
        simp [threeBlockEdgePen, h0.2, h1.2]
      rw [hp0, hp1, show threeBlockEdgePen (0, 1) (τ 0) + threeBlockEdgePen (0, 1) (τ 1) -
        threeBlockEdgePen (0, 1) (τ 0) - threeBlockEdgePen (0, 1) (τ 1) = 0 by ring]
      simp
  let layer := ceqaoaCaseIILayerMeasure ν threeBlockEdgePen (threeBlockEdgeMeasure δ) 1
  have htw_formula : ∀ Z : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ,
      (∀ R : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ,
        twoCopyAd (blockProductUnitary R : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) Z = Z) →
      twoCopyAd (encodedCostMatrix (threeBlockEdgePen (0, 1)) 1) Z = Z →
      Matrix.measureTensorTwirl layer 2 Z - Z =
        Matrix.measureTensorTwirl (productBlockMeasure ν) 2
          ((δ / 2 : ℝ) • (twoCopyAd (encodedCostMatrix (threeBlockEdgePen (0, 2)) 1) Z - Z) +
            (δ / 2 : ℝ) • (twoCopyAd (encodedCostMatrix (threeBlockEdgePen (1, 2)) 1) Z - Z)) := by
    intro Z hZloc hZ01
    let g := fun e : Fin 3 × Fin 3 ↦ twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) Z - Z
    have hint_g : Integrable g (threeBlockEdgeMeasure δ) := Integrable.of_finite
    have hsum_g : ∫ e : Fin 3 × Fin 3, g e ∂(threeBlockEdgeMeasure δ) =
        (δ / 2 : ℝ) • g (0, 2) + (δ / 2 : ℝ) • g (1, 2) := by
      rw [integral_fintype hint_g, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three]
      have hreal : ∀ e : Fin 3 × Fin 3, (threeBlockEdgeMeasure δ).real {e} =
          if e = (0, 1) then 1 - δ else if e = (0, 2) ∨ e = (1, 2) then δ / 2 else 0 := fun e ↦ by
        rw [Measure.real, threeBlockEdgeMeasure_singleton δ e]
        split_ifs
        · exact ENNReal.toReal_ofReal (by linarith)
        · exact ENNReal.toReal_ofReal (by linarith)
        · simp
      have hg01 : g (0, 1) = 0 := by simp [g, hZ01]
      simp [hreal, hg01]
    have hsub_int : ∫ e, twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) Z
          ∂(threeBlockEdgeMeasure δ) - Z =
        ∫ e, g e ∂(threeBlockEdgeMeasure δ) := by
      have hconst : Z = ∫ _, Z ∂(threeBlockEdgeMeasure δ) := by simp
      conv_lhs => rhs; rw [hconst]
      exact (integral_sub (integrable_twoCopyAd_encodedCost_edge _ _ _ Z)
        (integrable_const Z)).symm
    dsimp only [layer]
    rw [measureTensorTwirl_ceqaoaCaseIILayerMeasure]
    calc Matrix.measureTensorTwirl (productBlockMeasure ν) 2
            (∫ e, twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) Z
              ∂(threeBlockEdgeMeasure δ)) - Z
        = Matrix.measureTensorTwirl (productBlockMeasure ν) 2
            (∫ e, twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) Z
              ∂(threeBlockEdgeMeasure δ)) -
          Matrix.measureTensorTwirl (productBlockMeasure ν) 2 Z := by
            rw [measureTensorTwirl_productBlockMeasure_eq_of_fix ν hZloc]
      _ = Matrix.measureTensorTwirl (productBlockMeasure ν) 2
            (∫ e, g e ∂(threeBlockEdgeMeasure δ)) := by
          rw [← hsub_int, measureTensorTwirl_sub]
      _ = _ := by rw [hsum_g]
  let r := frobeniusNorm Y
  have hr : 0 < r := frobeniusNorm_pos_iff.mpr hY0
  let X : Matrix (Fin 2 → Fin 3 → Fin 2) (Fin 2 → Fin 3 → Fin 2) ℂ := ((r : ℂ)⁻¹) • Y
  have hX_norm : frobeniusNorm X = 1 := by
    dsimp only [X]
    rw [frobeniusNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ hr.ne'
  have hX_haar : Matrix.haarTensorTwirl 2 X = 0 := by
    simp [X, haarTensorTwirl_smul, hY_haar]
  have hX_loc : ∀ R : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ,
      twoCopyAd (blockProductUnitary R : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) X = X :=
    fun R ↦ by dsimp only [X]; rw [twoCopyAd_smul, hloc R]
  have hX_01 : twoCopyAd (encodedCostMatrix (threeBlockEdgePen (0, 1)) 1) X = X := by
    dsimp only [X]; rw [twoCopyAd_smul, h01]
  have hX_step1 : frobeniusNorm (Matrix.measureTensorTwirl layer 2 X - X) ≤ 2 * δ := by
    rw [htw_formula X hX_loc hX_01]
    refine (frobeniusNorm_measureTensorTwirl_le _ 2 _).trans ?_
    have hsm : ∀ e : Fin 3 × Fin 3,
        frobeniusNorm ((δ / 2 : ℝ) •
          (twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) X - X)) ≤ δ := fun e ↦ by
      rw [show (δ / 2 : ℝ) • (twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) X - X) =
          ((δ / 2 : ℝ) : ℂ) • (twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) X - X) by
        ext; simp [Complex.real_smul]]
      rw [frobeniusNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : frobeniusNorm (twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) X - X) ≤
          2 := by
        calc frobeniusNorm (twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) X - X)
            ≤ frobeniusNorm (twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) X) +
                frobeniusNorm X := frobeniusNorm_sub_le _ _
          _ = 2 := by
              rw [frobeniusNorm_twoCopyAd (encodedCostMatrix_mem_unitaryGroup _ _) X, hX_norm]
              norm_num
      nlinarith
    calc frobeniusNorm ((δ / 2 : ℝ) • _ + (δ / 2 : ℝ) • _)
        ≤ frobeniusNorm ((δ / 2 : ℝ) • _) + frobeniusNorm ((δ / 2 : ℝ) • _) :=
          frobeniusNorm_add_le _ _
      _ ≤ δ + δ := add_le_add (hsm (0, 2)) (hsm (1, 2))
      _ = 2 * δ := by ring
  have hgap_le : momentOperatorGap (iteratedCircuitMeasure layer 2) ≤ 4 * δ := by
    have h2 : frobeniusNorm
        (Matrix.measureTensorTwirl (iteratedCircuitMeasure layer 2) 2 X - X) ≤ 4 * δ := by
      rw [measureTensorTwirl_iteratedCircuitMeasure_succ,
        measureTensorTwirl_iteratedCircuitMeasure_succ,
        measureTensorTwirl_iteratedCircuitMeasure_zero]
      have hsp : Matrix.measureTensorTwirl layer 2 (Matrix.measureTensorTwirl layer 2 X) - X =
          Matrix.measureTensorTwirl layer 2 (Matrix.measureTensorTwirl layer 2 X - X) +
            (Matrix.measureTensorTwirl layer 2 X - X) := by
        rw [measureTensorTwirl_sub]; abel
      rw [hsp]
      let D2 := Matrix.measureTensorTwirl layer 2 X - X
      calc frobeniusNorm (Matrix.measureTensorTwirl layer 2 D2 + D2)
          ≤ frobeniusNorm (Matrix.measureTensorTwirl layer 2 D2) +
              frobeniusNorm D2 := frobeniusNorm_add_le _ _
        _ ≤ frobeniusNorm D2 + frobeniusNorm D2 :=
            add_le_add (frobeniusNorm_measureTensorTwirl_le _ 2 _) le_rfl
        _ ≤ 2 * δ + 2 * δ := add_le_add hX_step1 hX_step1
        _ = 4 * δ := by ring
    exact (momentOperatorGap_le_frobeniusNorm_measureTensorTwirl_sub _ hX_norm hX_haar).trans h2
  have hY_step1 : ‖Matrix.measureTensorTwirl layer 2 Y - Y‖ ≤ 4 * δ := by
    rw [htw_formula Y hloc h01]
    refine (norm_measureTensorTwirl_le _ 2 _).trans ?_
    have hsm : ∀ e : Fin 3 × Fin 3,
        ‖(δ / 2 : ℝ) • (twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) Y - Y)‖ ≤
          2 * δ := fun e ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h4 : ‖twoCopyAd (encodedCostMatrix (threeBlockEdgePen e) 1) Y - Y‖ ≤ 4 :=
        (norm_sub_le _ _).trans <| by
          have := norm_twoCopyAd_unitary_le (encodedCostMatrix_mem_unitaryGroup
            (threeBlockEdgePen e) 1) Y
          linarith
      nlinarith
    exact (norm_add_le _ _).trans ((add_le_add (hsm (0, 2)) (hsm (1, 2))).trans_eq (by ring))
  refine ⟨hconn, hgap_pos, hgap_le, fun L {ε} hbd ↦ ?_⟩
  by_cases hε : 0 ≤ ε
  swap
  · exact fun hdes ↦ hε ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp hdes).2.1
  refine not_isApproxUnitaryDesign_iteratedCircuitMeasure_of_witness layer L hY_haar hY_step1 ?_
  nlinarith [mul_le_mul_of_nonneg_left hY_le2 hε]

end Counterexamples

end Papers.arxiv_2511_14296
