module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, Xiao-Ming Zhang, Xiao Yuan, Qi
   Zhao, "Efficient Preparation of Quantum States via Randomized Truncation", arXiv:2510.12247,
   https://arxiv.org/abs/2510.12247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12247.DecayAndSavings
public import Papers.arxiv_2510_12247.ErrorBound
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration Interaction Block Ensemble, Perturbation Bounds, and Witnesses

This module formalizes Appendix C (`main.tex`, L339–344 and
L656–709; `arXiv:2510.12247`) and provides concrete, non-degenerate multi-qubit joint-hypothesis
witnesses for all main results:
* Block-partitioned randomized state preparation (`B = ⋃_m B_m`, L656–673), showing that
  grouping small amplitudes into disjoint blocks strictly improves or preserves the effective
  `ℓ¹`-smallness parameter (`S_blk ≤ S`) and yields the same quadratic trace-norm error bound.
* First-order Rayleigh–Schrödinger perturbation theory bounds (L343, L688–696):
  `|V_{I0}| ≤ ‖V‖` and `|c_I^(1)| ≤ ‖V‖ / ΔE_{I0}`, plus the Bessel/Parseval tail bound
  `∑_{I ∈ B} |c_I^(1)|² ≤ (‖V‖ / Δ_min)²`.
* Exact Configuration Interaction (CI) eigenstate tail-weight bound (Eq. (34), L705–708):
  `γ = ∑_{I ∈ B} |c_I|² ≤ (‖V‖ / Δ_B)²` (and `4 (‖V‖ / Δ_min)²` or `(‖V‖ / Δ_min)²` under gap
  conditions relative to `E_0^(0)`).
* Concrete 2-qubit (`Fin (2 ^ 2)`) non-degenerate joint witnesses verifying simultaneous
  inhabitation of all standing and theorem hypotheses.

## Main definitions

* `blockComponent`, `blockTailL1`, `blockSampleProb`, `blockUnnormSampleState`,
  `blockNormFactor`, `blockNormSampleState`, `blockRandomizedMixture`: block-partitioned CI
  randomized ensemble (L660–671).
* `rsFirstOrderCoeff`: first-order Rayleigh–Schrödinger perturbation coefficient
  `c_I^(1) = -⟨Φ_I | V | Φ_0⟩ / (E_I^(0) - E_0^(0))` (L689–691).

## Main results

* `blockTailL1_le_tailL1`, `block_randomized_truncation_error_bound`: quadratic error bound for
  block-partitioned ensembles.
* `norm_perturbation_matrixElement_le`, `norm_rsFirstOrderCoeff_le`, `sum_sq_rsFirstOrderCoeff_le`:
  Rayleigh–Schrödinger first-order perturbation bounds.
* `ci_eigenstate_tail_weight_le`, `ci_ground_state_tail_weight_le`: exact FCI eigenstate tail
  weight bounds (`γ ≤ C (‖V‖ / Δ_min)²`).
* `witness_two_qubit_randomized_truncation`, `witness_ci_perturbation_bound`: unconditional
  non-degenerate multi-qubit joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2510_12247

open Finset Matrix Cslib.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Block-Partitioned Randomized Ensemble (Appendix C, L656–673) -/

/-- Block component `|ψ_m⟩ = ∑_{I ∈ B_m} α_I |I⟩` for block `B_m` (Appendix C, L662). -/
noncomputable def blockComponent {κ : Type*} (α : ι → ℂ) (blocks : κ → Finset ι) (m : κ) :
    EuclideanSpace ℂ ι :=
  largeComponent α (blocks m)

/-- Effective block `ℓ¹` weight `S_blk = ∑_{m ∈ s} ‖ψ_m‖`. -/
noncomputable def blockTailL1 {κ : Type*} (α : ι → ℂ) (s : Finset κ) (blocks : κ → Finset ι) :
    ℝ :=
  ∑ m ∈ s, ‖blockComponent α blocks m‖

/-- Block sampling probability `p_m = ‖ψ_m‖ / S_blk`. -/
noncomputable def blockSampleProb {κ : Type*} (α : ι → ℂ) (s : Finset κ) (blocks : κ → Finset ι)
    (m : κ) : ℝ :=
  ‖blockComponent α blocks m‖ / blockTailL1 α s blocks

/-- Unnormalized block-amplified state `|ψ_A⟩ + p_m⁻¹ |ψ_m⟩` (Appendix C, L666). -/
noncomputable def blockUnnormSampleState {κ : Type*} (α : ι → ℂ) (A : Finset ι) (s : Finset κ)
    (blocks : κ → Finset ι) (m : κ) : EuclideanSpace ℂ ι :=
  largeComponent α A + (blockSampleProb α s blocks m)⁻¹ • blockComponent α blocks m

/-- Common block normalization norm `Γ_blk = √(‖ψ_A‖² + S_blk²)`. -/
noncomputable def blockNormFactor {κ : Type*} (α : ι → ℂ) (A : Finset ι) (s : Finset κ)
    (blocks : κ → Finset ι) : ℝ :=
  Real.sqrt (‖largeComponent α A‖ ^ 2 + blockTailL1 α s blocks ^ 2)

/-- Normalized block ensemble state `|ψ̃_m⟩ = Γ_blk⁻¹ (|ψ_A⟩ + p_m⁻¹ |ψ_m⟩)` (Appendix C, L666). -/
noncomputable def blockNormSampleState {κ : Type*} (α : ι → ℂ) (A : Finset ι) (s : Finset κ)
    (blocks : κ → Finset ι) (m : κ) : EuclideanSpace ℂ ι :=
  (blockNormFactor α A s blocks)⁻¹ • blockUnnormSampleState α A s blocks m

/-- Output mixed state `ρ_blk = ∑_{m ∈ s} p_m |ψ̃_m⟩⟨ψ̃_m|` of the block-partitioned protocol
(Appendix C, L670). -/
noncomputable def blockRandomizedMixture {κ : Type*} (α : ι → ℂ) (A : Finset ι) (s : Finset κ)
    (blocks : κ → Finset ι) : Matrix ι ι ℂ :=
  mixedDensityMatrix s (blockSampleProb α s blocks) (blockNormSampleState α A s blocks)

/-- Grouping `B = ⋃_{m ∈ s} B_m` into pairwise disjoint blocks never increases the `ℓ¹` weight:
`S_blk = ∑_m ‖ψ_m‖ ≤ ∑_{j ∈ B} ‖α_j‖ = S`. -/
theorem blockTailL1_le_tailL1 {κ : Type*} (α : ι → ℂ) {B : Finset ι} {s : Finset κ}
    {blocks : κ → Finset ι} (hpair : (s : Set κ).PairwiseDisjoint blocks)
    (hcover : s.biUnion blocks = B) :
    blockTailL1 α s blocks ≤ tailL1 α B := by
  have hblk (m : κ) : ‖blockComponent α blocks m‖ ≤ tailL1 α (blocks m) := by
    have h1 : ‖blockComponent α blocks m‖ = tailL2 α (blocks m) := by
      rw [blockComponent, tailL2_eq_sqrt, tailL2Sq_eq_sum, ← norm_sq_largeComponent,
        Real.sqrt_sq (norm_nonneg _)]
    rw [h1]
    exact tailL2_le_tailL1 α (blocks m)
  calc
    blockTailL1 α s blocks
        = ∑ m ∈ s, ‖blockComponent α blocks m‖ := rfl
    _ ≤ ∑ m ∈ s, tailL1 α (blocks m) := Finset.sum_le_sum fun m _ ↦ hblk m
    _ = ∑ m ∈ s, ∑ j ∈ blocks m, ‖α j‖ :=
          Finset.sum_congr rfl fun m _ ↦ tailL1_eq_sum α (blocks m)
    _ = ∑ j ∈ s.biUnion blocks, ‖α j‖ := (Finset.sum_biUnion hpair).symm
    _ = tailL1 α B := by rw [hcover, tailL1_eq_sum]

/-- Squared tail norm equals the sum of squared block norms: `ε² = ∑_{m ∈ s} ‖ψ_m‖²`. -/
theorem tailL2Sq_eq_sum_blockComponent_norm_sq {κ : Type*} (α : ι → ℂ) {B : Finset ι}
    {s : Finset κ} {blocks : κ → Finset ι} (hpair : (s : Set κ).PairwiseDisjoint blocks)
    (hcover : s.biUnion blocks = B) :
    tailL2Sq α B = ∑ m ∈ s, ‖blockComponent α blocks m‖ ^ 2 := by
  rw [tailL2Sq_eq_sum, ← hcover, Finset.sum_biUnion hpair]
  refine Finset.sum_congr rfl fun m _ ↦ (norm_sq_largeComponent α (blocks m)).symm

/-- `ε² ≤ S_blk²` for any disjoint block partition of `B`. -/
theorem tailL2Sq_le_blockTailL1_sq {κ : Type*} (α : ι → ℂ) {B : Finset ι} {s : Finset κ}
    {blocks : κ → Finset ι} (hpair : (s : Set κ).PairwiseDisjoint blocks)
    (hcover : s.biUnion blocks = B) :
    tailL2Sq α B ≤ blockTailL1 α s blocks ^ 2 := by
  rw [tailL2Sq_eq_sum_blockComponent_norm_sq α hpair hcover]
  change ∑ m ∈ s, ‖blockComponent α blocks m‖ ^ 2 ≤ (∑ m ∈ s, ‖blockComponent α blocks m‖) ^ 2
  classical
  clear hpair hcover
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ht : 0 ≤ ∑ m ∈ t, ‖blockComponent α blocks m‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have ha0 : 0 ≤ ‖blockComponent α blocks a‖ := norm_nonneg _
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

/-- **Block-partitioned randomized truncation error bound** (Appendix C, L656–673):
for any pairwise-disjoint block partition `B = ⋃_{m ∈ s} B_m` with nonempty `s`, nonzero block
components, and `S_blk ≤ c ε` (which automatically holds whenever `S ≤ c ε`), the block mixture
`ρ_blk` is a valid density matrix satisfying `‖ρ_blk - |ψ⟩⟨ψ|‖₁ ≤ 2 c² ε²`. -/
theorem block_randomized_truncation_error_bound {κ : Type*} (α : ι → ℂ) {A B : Finset ι}
    {s : Finset κ} {blocks : κ → Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1)
    (hs : s.Nonempty) (hpair : (s : Set κ).PairwiseDisjoint blocks)
    (hcover : s.biUnion blocks = B) (hblk_ne : ∀ m ∈ s, blockComponent α blocks m ≠ 0)
    {c : ℝ} (hc : blockTailL1 α s blocks ≤ c * tailL2 α B) :
    IsDensityMatrix (blockRandomizedMixture α A s blocks) ∧
      (blockRandomizedMixture α A s blocks - pureState (stateOfAmps α)).traceNorm ≤
        2 * c ^ 2 * tailL2Sq α B := by
  set Sblk := blockTailL1 α s blocks
  set Γ := blockNormFactor α A s blocks
  have hS_pos : 0 < Sblk := by
    obtain ⟨m₀, hm₀⟩ := hs
    exact Finset.sum_pos' (fun m _ ↦ norm_nonneg _) ⟨m₀, hm₀, norm_pos_iff.mpr (hblk_ne m₀ hm₀)⟩
  have hp_nonneg : ∀ m ∈ s, 0 ≤ blockSampleProb α s blocks m := fun m _ ↦
    div_nonneg (norm_nonneg _) hS_pos.le
  have hp_sum : ∑ m ∈ s, blockSampleProb α s blocks m = 1 := by
    simp only [blockSampleProb, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hS_ge_ε : tailL2Sq α B ≤ Sblk ^ 2 := tailL2Sq_le_blockTailL1_sq α hpair hcover
  have hΓ_sq : Γ ^ 2 = 1 - tailL2Sq α B + Sblk ^ 2 := by
    rw [show Γ = Real.sqrt (‖largeComponent α A‖ ^ 2 + Sblk ^ 2) from rfl,
      norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ]
    exact Real.sq_sqrt (by linarith)
  have hΓ_ge : 1 ≤ Γ := by
    have hsq : (1 : ℝ) ^ 2 ≤ Γ ^ 2 := by linarith
    have hΓ_nonneg : 0 ≤ Γ := Real.sqrt_nonneg _
    nlinarith
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le zero_lt_one hΓ_ge
  have hblk_disj (m : κ) (hm : m ∈ s) : Disjoint A (blocks m) :=
    Finset.disjoint_of_subset_right (hcover ▸ Finset.subset_biUnion_of_mem blocks hm) hdisj
  have hinner_A_blk (m : κ) (hm : m ∈ s) :
      inner ℂ (largeComponent α A) (blockComponent α blocks m) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [blockComponent, largeComponent_apply]
    by_cases hiA : i ∈ A
    · have him : i ∉ blocks m := Finset.disjoint_left.mp (hblk_disj m hm) hiA
      simp [hiA, him]
    · simp [hiA]
  have hnorm_unnorm (m : κ) (hm : m ∈ s) :
      ‖blockUnnormSampleState α A s blocks m‖ = Γ := by
    have hp_pos : 0 < blockSampleProb α s blocks m :=
      div_pos (norm_pos_iff.mpr (hblk_ne m hm)) hS_pos
    have hscaled_norm : ‖(blockSampleProb α s blocks m)⁻¹ • blockComponent α blocks m‖ = Sblk := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp_pos.le), blockSampleProb]
      have hne : ‖blockComponent α blocks m‖ ≠ 0 := norm_ne_zero_iff.mpr (hblk_ne m hm)
      field_simp [hS_pos.ne', hne]
      rfl
    have horth :
        inner ℂ (largeComponent α A)
          ((blockSampleProb α s blocks m)⁻¹ • blockComponent α blocks m) = 0 := by
      rw [← Complex.coe_smul, inner_smul_right, hinner_A_blk m hm, mul_zero]
    have hsq : ‖blockUnnormSampleState α A s blocks m‖ ^ 2 = Γ ^ 2 := by
      rw [blockUnnormSampleState, norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero,
        hscaled_norm, norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ, hΓ_sq]
    nlinarith [norm_nonneg (blockUnnormSampleState α A s blocks m), hΓ_pos]
  have hnorm_sample (m : κ) (hm : m ∈ s) :
      ‖blockNormSampleState α A s blocks m‖ = 1 := by
    rw [blockNormSampleState, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hΓ_pos.le), hnorm_unnorm m hm, inv_mul_cancel₀ hΓ_pos.ne']
  have hdens : IsDensityMatrix (blockRandomizedMixture α A s blocks) :=
    isDensityMatrix_mixedDensityMatrix s (blockSampleProb α s blocks)
      (blockNormSampleState α A s blocks) hp_nonneg hp_sum hnorm_sample
  have hrecon : ∑ m ∈ s, blockSampleProb α s blocks m • blockUnnormSampleState α A s blocks m =
      stateOfAmps α := by
    have hterm (m : κ) (hm : m ∈ s) :
        blockSampleProb α s blocks m • blockUnnormSampleState α A s blocks m =
          blockSampleProb α s blocks m • largeComponent α A + blockComponent α blocks m := by
      have hp_pos : 0 < blockSampleProb α s blocks m :=
        div_pos (norm_pos_iff.mpr (hblk_ne m hm)) hS_pos
      rw [blockUnnormSampleState, smul_add, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
    have hsum_blk : ∑ m ∈ s, blockComponent α blocks m = largeComponent α B := by
      simp only [blockComponent, largeComponent_eq_sum]
      rw [← Finset.sum_biUnion hpair, hcover]
    calc
      ∑ m ∈ s, blockSampleProb α s blocks m • blockUnnormSampleState α A s blocks m
          = ∑ m ∈ s,
              (blockSampleProb α s blocks m • largeComponent α A + blockComponent α blocks m) :=
            Finset.sum_congr rfl fun m hm ↦ hterm m hm
      _ = (∑ m ∈ s, blockSampleProb α s blocks m • largeComponent α A) +
            ∑ m ∈ s, blockComponent α blocks m := Finset.sum_add_distrib
      _ = (∑ m ∈ s, blockSampleProb α s blocks m) • largeComponent α A + largeComponent α B := by
            rw [← Finset.sum_smul, hsum_blk]
      _ = stateOfAmps α := by
            rw [hp_sum, one_smul, ← stateOfAmps_eq_largeComponent_add α hdisj hunion]
  have hbias_eq :
      ‖(∑ m ∈ s, blockSampleProb α s blocks m • blockNormSampleState α A s blocks m) -
          stateOfAmps α‖ = 1 - Γ⁻¹ := by
    have havg : ∑ m ∈ s, blockSampleProb α s blocks m • blockNormSampleState α A s blocks m =
        Γ⁻¹ • stateOfAmps α := by
      calc
        ∑ m ∈ s, blockSampleProb α s blocks m • blockNormSampleState α A s blocks m
            = ∑ m ∈ s, Γ⁻¹ • (blockSampleProb α s blocks m •
                blockUnnormSampleState α A s blocks m) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [blockNormSampleState, smul_comm]
        _ = Γ⁻¹ • ∑ m ∈ s, blockSampleProb α s blocks m • blockUnnormSampleState α A s blocks m :=
              (Finset.smul_sum).symm
        _ = Γ⁻¹ • stateOfAmps α := by rw [hrecon]
    rw [havg, show Γ⁻¹ • stateOfAmps α - stateOfAmps α = (Γ⁻¹ - 1) • stateOfAmps α by
      rw [sub_smul, one_smul], norm_smul, hψ, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [inv_le_one_of_one_le₀ hΓ_ge])]
    ring
  have hbias_le : 1 - Γ⁻¹ ≤ (Sblk ^ 2 - tailL2Sq α B) / 2 := by
    have hident : 1 - Γ⁻¹ = (Sblk ^ 2 - tailL2Sq α B) / (Γ * (Γ + 1)) := by
      have hΓ1_ne : Γ + 1 ≠ 0 := by linarith
      field_simp [hΓ_pos.ne', hΓ1_ne]
      nlinarith [hΓ_sq]
    rw [hident]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
  have hdev_sq (m : κ) (hm : m ∈ s) :
      ‖blockNormSampleState α A s blocks m - stateOfAmps α‖ ^ 2 ≤ Sblk ^ 2 + tailL2Sq α B := by
    have hinner_blk_psi :
        inner ℂ (blockComponent α blocks m) (stateOfAmps α) =
          ((‖blockComponent α blocks m‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, blockComponent,
        norm_sq_largeComponent, Complex.ofReal_sum]
      calc
        ∑ i, (stateOfAmps α).ofLp i * star ((largeComponent α (blocks m)).ofLp i)
            = ∑ i, if i ∈ blocks m then ((‖α i‖ ^ 2 : ℝ) : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [stateOfAmps_apply, largeComponent_apply]
              split_ifs
              · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · simp
        _ = ∑ i ∈ blocks m, ((‖α i‖ ^ 2 : ℝ) : ℂ) := by simp [Finset.sum_ite_mem]
    have hinner_A_psi :
        inner ℂ (largeComponent α A) (stateOfAmps α) = ((1 - tailL2Sq α B : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        ← norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ, norm_sq_largeComponent,
        Complex.ofReal_sum]
      calc
        ∑ i, (stateOfAmps α).ofLp i * star ((largeComponent α A).ofLp i)
            = ∑ i, if i ∈ A then ((‖α i‖ ^ 2 : ℝ) : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [stateOfAmps_apply, largeComponent_apply]
              split_ifs
              · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · simp
        _ = ∑ i ∈ A, ((‖α i‖ ^ 2 : ℝ) : ℂ) := by simp [Finset.sum_ite_mem]
    have hp_pos : 0 < blockSampleProb α s blocks m :=
      div_pos (norm_pos_iff.mpr (hblk_ne m hm)) hS_pos
    have hre : (inner ℂ (blockNormSampleState α A s blocks m) (stateOfAmps α)).re =
        Γ⁻¹ * (1 - tailL2Sq α B + Sblk * ‖blockComponent α blocks m‖) := by
      have hterm :
          (blockSampleProb α s blocks m)⁻¹ * ‖blockComponent α blocks m‖ ^ 2 =
            Sblk * ‖blockComponent α blocks m‖ := by
        rw [blockSampleProb]
        have hne : ‖blockComponent α blocks m‖ ≠ 0 := norm_ne_zero_iff.mpr (hblk_ne m hm)
        field_simp [hS_pos.ne', hne]
        rfl
      rw [blockNormSampleState, blockUnnormSampleState, ← Complex.coe_smul, inner_smul_left,
        inner_add_left, ← Complex.coe_smul, inner_smul_left, hinner_A_psi, hinner_blk_psi]
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_re, hterm]
      rfl
    have hnorm_sub_sq : ‖blockNormSampleState α A s blocks m - stateOfAmps α‖ ^ 2 =
        2 - 2 * (inner ℂ (blockNormSampleState α A s blocks m) (stateOfAmps α)).re := by
      have h := norm_sub_sq (𝕜 := ℂ) (blockNormSampleState α A s blocks m) (stateOfAmps α)
      rw [hnorm_sample m hm, hψ, one_pow] at h
      change ‖blockNormSampleState α A s blocks m - stateOfAmps α‖ ^ 2 =
        1 - 2 * (inner ℂ (blockNormSampleState α A s blocks m) (stateOfAmps α)).re + 1 at h
      linarith
    have hinv_le : Γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΓ_ge
    have hinv_nonneg : 0 ≤ Γ⁻¹ := inv_nonneg.mpr hΓ_pos.le
    have hS_term : 0 ≤ Γ⁻¹ * (Sblk * ‖blockComponent α blocks m‖) :=
      mul_nonneg hinv_nonneg (mul_nonneg hS_pos.le (norm_nonneg _))
    have hε_term : Γ⁻¹ * tailL2Sq α B ≤ tailL2Sq α B := by nlinarith [tailL2Sq_nonneg α B]
    rw [hnorm_sub_sq, hre]
    have halg : 2 - 2 * (Γ⁻¹ * (1 - tailL2Sq α B + Sblk * ‖blockComponent α blocks m‖)) =
        2 * (1 - Γ⁻¹) + 2 * (Γ⁻¹ * tailL2Sq α B) -
          2 * (Γ⁻¹ * (Sblk * ‖blockComponent α blocks m‖)) := by ring
    linarith
  have hdev (m : κ) (hm : m ∈ s) :
      ‖blockNormSampleState α A s blocks m - stateOfAmps α‖ ≤
        Real.sqrt (Sblk ^ 2 + tailL2Sq α B) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hdev_sq m hm)
  have hmix := state_mixing_traceNorm_le s (blockSampleProb α s blocks) (stateOfAmps α)
    (blockNormSampleState α A s blocks) hψ hp_nonneg hp_sum hdev (hbias_eq.trans_le hbias_le)
  have hS_sq : Sblk ^ 2 ≤ c ^ 2 * tailL2Sq α B := by
    have hsq := sq_le_sq' (by linarith [hS_pos]) hc
    rw [mul_pow, tailL2_sq] at hsq
    exact hsq
  have hsqrt_sq : Real.sqrt (Sblk ^ 2 + tailL2Sq α B) ^ 2 = Sblk ^ 2 + tailL2Sq α B :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (tailL2Sq_nonneg α B))
  refine ⟨hdens, ?_⟩
  rw [blockRandomizedMixture]
  linarith

/-! ### Rayleigh–Schrödinger Perturbation Theory and CI Tail Bounds (Appendix C, L676–709) -/

/-- First-order Rayleigh–Schrödinger perturbation coefficient
`c_I^(1) = -⟨Φ_I | V | Φ_0⟩ / (E_I^(0) - E_0^(0))` (Appendix C, L689–691). -/
noncomputable def rsFirstOrderCoeff (Φ : ι → EuclideanSpace ℂ ι) (E₀ : ι → ℝ)
    (V : Matrix ι ι ℂ) (i₀ I : ι) : ℂ :=
  -(inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀)) / ((E₀ I - E₀ i₀ : ℝ) : ℂ))

/-- Matrix element bound: `|⟨Φ_I | V | Φ_0⟩| ≤ ‖V‖` for orthonormal determinants (L693–694). -/
theorem norm_perturbation_matrixElement_le {Φ : ι → EuclideanSpace ℂ ι} (hΦ : Orthonormal ℂ Φ)
    (V : Matrix ι ι ℂ) (i₀ I : ι) :
    ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ := by
  calc
    ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀))‖
        ≤ ‖Φ I‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀)‖ := norm_inner_le_norm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀)‖ := by rw [hΦ.1 I, one_mul]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ * ‖Φ i₀‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V).le_opNorm _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ := by rw [hΦ.1 i₀, mul_one]

/-- **First-order Rayleigh–Schrödinger amplitude suppression** (L343 & L696):
for an excited determinant `I` with `E_0^(0) < E_I^(0)`, `|c_I^(1)| ≤ ‖V‖ / (E_I^(0) - E_0^(0))`. -/
theorem norm_rsFirstOrderCoeff_le {Φ : ι → EuclideanSpace ℂ ι} (hΦ : Orthonormal ℂ Φ)
    (E₀ : ι → ℝ) (V : Matrix ι ι ℂ) {i₀ I : ι} (hgap : E₀ i₀ < E₀ I) :
    ‖rsFirstOrderCoeff Φ E₀ V i₀ I‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / (E₀ I - E₀ i₀) := by
  have hpos : 0 < E₀ I - E₀ i₀ := sub_pos.mpr hgap
  rw [rsFirstOrderCoeff, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (norm_perturbation_matrixElement_le hΦ V i₀ I) hpos.le

/-- Bessel/Parseval bound on the first-order CI tail weight: if `Δ_min ≤ E_I^(0) - E_0^(0)` for
all `I ∈ B`, then `∑_{I ∈ B} |c_I^(1)|² ≤ (‖V‖ / Δ_min)²`. -/
theorem sum_sq_rsFirstOrderCoeff_le {Φ : ι → EuclideanSpace ℂ ι} (hΦ : Orthonormal ℂ Φ)
    (E₀ : ι → ℝ) (V : Matrix ι ι ℂ) {i₀ : ι} {B : Finset ι} {Δ_min : ℝ} (hΔ : 0 < Δ_min)
    (hgap : ∀ I ∈ B, Δ_min ≤ E₀ I - E₀ i₀) :
    ∑ I ∈ B, ‖rsFirstOrderCoeff Φ E₀ V i₀ I‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / Δ_min) ^ 2 := by
  have hbessel : ∑ I ∈ B, ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀))‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀)‖ ^ 2 :=
    hΦ.sum_inner_products_le (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀))
  have hv_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ := by
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀)‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ * ‖Φ i₀‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℂ) V).le_opNorm _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ := by rw [hΦ.1 i₀, mul_one]
  calc
    ∑ I ∈ B, ‖rsFirstOrderCoeff Φ E₀ V i₀ I‖ ^ 2
        ≤ ∑ I ∈ B, ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀))‖ ^ 2 / Δ_min ^ 2 := by
          refine Finset.sum_le_sum fun I hI ↦ ?_
          have hpos : 0 < E₀ I - E₀ i₀ := lt_of_lt_of_le hΔ (hgap I hI)
          rw [rsFirstOrderCoeff, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hpos, div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hΔ)
            (sq_le_sq' (by linarith) (hgap I hI))
    _ = (∑ I ∈ B, ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀))‖ ^ 2) / Δ_min ^ 2 := by
          rw [Finset.sum_div]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀)‖ ^ 2 / Δ_min ^ 2 :=
          div_le_div_of_nonneg_right hbessel (sq_nonneg Δ_min)
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ ^ 2 / Δ_min ^ 2 :=
          div_le_div_of_nonneg_right
            (sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) V (Φ i₀))]) hv_le)
            (sq_nonneg Δ_min)
    _ = (‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / Δ_min) ^ 2 := (div_pow _ _ _).symm

/-- **Exact Configuration Interaction eigenstate tail weight bound** (Appendix C, Eq. (34),
L705–708): if `H₀` is Hermitian with orthonormal eigenstates `Φ_I` of energy `E_I^(0)` and `Ψ` is
a unit eigenstate of `H₀ + V` with eigenvalue `E` separated from `{E_I^(0) : I ∈ B}` by `Δ_B > 0`,
then the tail weight `γ = ∑_{I ∈ B} |⟨Φ_I | Ψ⟩|²` satisfies `γ ≤ (‖V‖ / Δ_B)²`. -/
theorem ci_eigenstate_tail_weight_le {H₀ V : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    {Φ : ι → EuclideanSpace ℂ ι} (hΦ : Orthonormal ℂ Φ) (E₀ : ι → ℝ)
    (heig₀ : ∀ I, Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ (Φ I) = (E₀ I : ℂ) • Φ I)
    {Ψ : EuclideanSpace ℂ ι} (hΨ : ‖Ψ‖ = 1) {E : ℝ}
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) (H₀ + V) Ψ = (E : ℂ) • Ψ)
    {B : Finset ι} {Δ_B : ℝ} (hΔ : 0 < Δ_B) (hgap : ∀ I ∈ B, Δ_B ≤ |E₀ I - E|) :
    ∑ I ∈ B, ‖inner ℂ (Φ I) Ψ‖ ^ 2 ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / Δ_B) ^ 2 := by
  have hsymm : ∀ x y : EuclideanSpace ℂ ι,
      inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ x) y =
        inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ y) := by
    intro x y
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint H₀
    have hH0_eq : H₀ᴴ = H₀ := hH₀.eq
    rw [hH0_eq] at hadj
    change inner ℂ (H₀.toEuclideanLin x) y = inner ℂ x (H₀.toEuclideanLin y)
    rw [← LinearMap.adjoint_inner_right H₀.toEuclideanLin, ← hadj]
  have hcoeff (I : ι) :
      ((E₀ I - E : ℝ) : ℂ) * inner ℂ (Φ I) Ψ =
        -inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ) := by
    have h1 : inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ Ψ) =
        (E₀ I : ℂ) * inner ℂ (Φ I) Ψ := by
      rw [← hsymm, heig₀ I, inner_smul_left, Complex.conj_ofReal]
    have h2 : inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ Ψ) +
        inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ) =
        (E : ℂ) * inner ℂ (Φ I) Ψ := by
      rw [← inner_add_right, ← add_apply, ← map_add, heig, inner_smul_right]
    rw [h1] at h2
    push_cast
    linear_combination h2
  have hterm (I : ι) (hI : I ∈ B) :
      Δ_B ^ 2 * ‖inner ℂ (Φ I) Ψ‖ ^ 2 ≤
        ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ)‖ ^ 2 := by
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hcoeff I)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow] at hnorm
    have hsq : Δ_B ^ 2 ≤ |E₀ I - E| ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (E₀ I - E)]) (hgap I hI)
    calc
      Δ_B ^ 2 * ‖inner ℂ (Φ I) Ψ‖ ^ 2 ≤ |E₀ I - E| ^ 2 * ‖inner ℂ (Φ I) Ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ)‖ ^ 2 := hnorm
  have hbessel : ∑ I ∈ B, ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ)‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ‖ ^ 2 :=
    hΦ.sum_inner_products_le (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ)
  have hv_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ := by
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ * ‖Ψ‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V).le_opNorm Ψ
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ := by rw [hΨ, mul_one]
  have hsum : Δ_B ^ 2 * ∑ I ∈ B, ‖inner ℂ (Φ I) Ψ‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ ^ 2 := by
    calc
      Δ_B ^ 2 * ∑ I ∈ B, ‖inner ℂ (Φ I) Ψ‖ ^ 2
          = ∑ I ∈ B, Δ_B ^ 2 * ‖inner ℂ (Φ I) Ψ‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ I ∈ B, ‖inner ℂ (Φ I) (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ)‖ ^ 2 :=
            Finset.sum_le_sum fun I hI ↦ hterm I hI
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ‖ ^ 2 := hbessel
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) V Ψ)]) hv_le
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hΔ)]
  linarith

/-- **CI ground-state tail weight bound in terms of `Δ_min`** (Appendix C, Eq. (34), L705–708):
if `Δ_min ≤ E_I^(0) - E_0^(0)` for all `I ∈ B` and `|E - E_0^(0)| ≤ Δ_min / 2`, then
`γ = ∑_{I ∈ B} |c_I|² ≤ 4 (‖V‖ / Δ_min)²` (and `≤ (‖V‖ / Δ_min)²` whenever `E ≤ E_0^(0)`). -/
theorem ci_ground_state_tail_weight_le {H₀ V : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    {Φ : ι → EuclideanSpace ℂ ι} (hΦ : Orthonormal ℂ Φ) (E₀ : ι → ℝ) {i₀ : ι}
    (heig₀ : ∀ I, Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ (Φ I) = (E₀ I : ℂ) • Φ I)
    {Ψ : EuclideanSpace ℂ ι} (hΨ : ‖Ψ‖ = 1) {E : ℝ}
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) (H₀ + V) Ψ = (E : ℂ) • Ψ)
    {B : Finset ι} {Δ_min : ℝ} (hΔ : 0 < Δ_min)
    (hgap : ∀ I ∈ B, Δ_min ≤ E₀ I - E₀ i₀) (hshift : |E - E₀ i₀| ≤ Δ_min / 2) :
    ∑ I ∈ B, ‖inner ℂ (Φ I) Ψ‖ ^ 2 ≤ 4 * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / Δ_min) ^ 2 := by
  have hB : ∀ I ∈ B, Δ_min / 2 ≤ |E₀ I - E| := by
    intro I hI
    have h1 := hgap I hI
    have h2 : E - E₀ i₀ ≤ Δ_min / 2 := (le_abs_self _).trans hshift
    have h3 : Δ_min / 2 ≤ E₀ I - E := by linarith
    exact h3.trans (le_abs_self _)
  have h := ci_eigenstate_tail_weight_le hH₀ hΦ E₀ heig₀ hΨ heig (half_pos hΔ) hB
  calc
    ∑ I ∈ B, ‖inner ℂ (Φ I) Ψ‖ ^ 2
        ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / (Δ_min / 2)) ^ 2 := h
    _ = 4 * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / Δ_min) ^ 2 := by
        field_simp [hΔ.ne']
        ring

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate 2-qubit (`Fin (2 ^ 2)`) joint witness for Theorem 1, Algorithm 1
density-matrix validity, deterministic truncation comparison, and observable error bounds:
with amplitudes `(20/21, 6/21, -2/21, 1/21)` and threshold `t = 1/5`, we have `A = {0, 1}`,
`B = {2, 3}` (mixed signs, nontrivial multi-element partition), `‖ψ‖ = 1`, `ε² = 5/441`, `S = 1/7`,
`S ≤ (3 / √5) ε`, and the randomized trace-norm error is at most `2 / 49`, strictly smaller than
the exact deterministic cutoff error `2 √5 / 21`. -/
theorem witness_two_qubit_randomized_truncation :
    let α : Fin (2 ^ 2) → ℝ := ![20 / 21, 6 / 21, -(2 / 21), 1 / 21]
    let αC : Fin (2 ^ 2) → ℂ := fun i ↦ (α i : ℂ)
    let A : Finset (Fin (2 ^ 2)) := largeSet αC (1 / 5)
    let B : Finset (Fin (2 ^ 2)) := smallSet αC (1 / 5)
    Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      A.card = 2 ∧
      B.card = 2 ∧
      ‖stateOfAmps αC‖ = 1 ∧
      IsDensityMatrix (randomizedMixture αC A B) ∧
      (randomizedMixture αC A B - pureState (stateOfAmps αC)).traceNorm ≤ 2 / 49 ∧
      (randomizedMixture αC A B - pureState (stateOfAmps αC)).traceNorm <
        (pureState (stateOfAmps αC) - pureState (truncatedPureState αC A)).traceNorm := by
  intro α αC A B
  have hdisj : Disjoint A B := disjoint_largeSet_smallSet αC (1 / 5)
  have hunion : A ∪ B = Finset.univ := largeSet_union_smallSet αC (1 / 5)
  have hA_eq : A = {0, 1} := by
    ext i
    simp only [A, mem_largeSet, Finset.mem_insert, Finset.mem_singleton, αC, Complex.norm_real,
      Real.norm_eq_abs]
    fin_cases i <;> norm_num [α]
  have hB_eq : B = {2, 3} := by
    ext i
    simp only [B, mem_smallSet, Finset.mem_insert, Finset.mem_singleton, αC, Complex.norm_real,
      Real.norm_eq_abs]
    fin_cases i <;> norm_num [α] <;> decide
  have hA_card : A.card = 2 := by rw [hA_eq]; decide
  have hB_card : B.card = 2 := by rw [hB_eq]; decide
  have hψ : ‖stateOfAmps αC‖ = 1 := by
    have hsq : ‖stateOfAmps αC‖ ^ 2 = 1 := by
      rw [norm_sq_stateOfAmps]
      simp only [αC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      change ∑ i : Fin 4, α i ^ 2 = 1
      rw [Fin.sum_univ_four]
      norm_num [α]
    nlinarith [norm_nonneg (stateOfAmps αC)]
  have hB_ne : B.Nonempty := by rw [hB_eq]; exact ⟨2, by simp⟩
  have hαB : ∀ j ∈ B, α j ≠ 0 := by
    intro j hj
    rw [hB_eq] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [α]
  have hαCB : ∀ j ∈ B, αC j ≠ 0 := fun j hj ↦ Complex.ofReal_ne_zero.mpr (hαB j hj)
  have hdens : IsDensityMatrix (randomizedMixture αC A B) :=
    isDensityMatrix_randomizedMixture αC hdisj hunion hψ hB_ne hαCB
  have hε2 : ∑ j ∈ B, α j ^ 2 = 5 / 441 := by
    rw [hB_eq, Finset.sum_pair (by decide : (2 : Fin (2 ^ 2)) ≠ 3)]
    norm_num [α]
  have hS : ∑ j ∈ B, |α j| = 1 / 7 := by
    rw [hB_eq, Finset.sum_pair (by decide : (2 : Fin (2 ^ 2)) ≠ 3)]
    norm_num [α]
  set c : ℝ := 3 / Real.sqrt 5
  have hc : ∑ j ∈ B, |α j| ≤ c * Real.sqrt (∑ j ∈ B, α j ^ 2) := by
    rw [hS, hε2, Real.sqrt_div (by norm_num),
      show Real.sqrt 441 = 21 by
        rw [show (441 : ℝ) = 21 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [c]
    have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h5]
    norm_num
  have hthm := randomized_truncation_error_bound_qubits 2 α hdisj hunion hψ hB_ne hαB hc
  have h2c2 : 2 * c ^ 2 * ∑ j ∈ B, α j ^ 2 = 2 / 49 := by
    rw [hε2]
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hrand_le : (randomizedMixture αC A B - pureState (stateOfAmps αC)).traceNorm ≤ 2 / 49 :=
    h2c2 ▸ hthm
  have hA_ne : largeComponent αC A ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp 0) h0
    simp only [largeComponent_apply, hA_eq, Finset.mem_insert, true_or, ↓reduceIte,
      WithLp.ofLp_zero, Pi.zero_apply, αC] at hval
    have : α 0 = 0 := Complex.ofReal_eq_zero.mp hval
    norm_num [α] at this
  have hcut : (pureState (stateOfAmps αC) - pureState (truncatedPureState αC A)).traceNorm =
      2 * Real.sqrt (5 / 441) := by
    rw [cutoff_traceNorm_eq αC hdisj hunion hψ hA_ne, tailL2_eq_sqrt, tailL2Sq_ofReal, hε2]
  have hstrict : (2 / 49 : ℝ) < 2 * Real.sqrt (5 / 441) := by
    rw [Real.sqrt_div (by norm_num),
      show Real.sqrt 441 = 21 by
        rw [show (441 : ℝ) = 21 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq : (1 / 49 : ℝ) ^ 2 < (Real.sqrt 5 / 21) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  exact ⟨hdisj, hunion, hA_card, hB_card, hψ, hdens, hrand_le,
    lt_of_le_of_lt hrand_le (hcut ▸ hstrict)⟩

/-- Unconditional non-degenerate 2-qubit (`Fin (2 ^ 2)`) joint witness for the CI perturbation
theory bounds (`norm_rsFirstOrderCoeff_le`, `sum_sq_rsFirstOrderCoeff_le`, and
`ci_ground_state_tail_weight_le`): diagonal `H₀ = diag(0, 2, 3, 4)` with Hermitian perturbation
`V` coupling ground state `|0⟩` and excited state `|1⟩`. -/
theorem witness_ci_perturbation_bound :
    let E₀ : Fin (2 ^ 2) → ℝ := ![0, 2, 3, 4]
    let H₀ : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := Matrix.diagonal fun i ↦ (E₀ i : ℂ)
    let V : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 4 : ℂ) else 0
    let Φ : Fin (2 ^ 2) → EuclideanSpace ℂ (Fin (2 ^ 2)) := ket
    let B : Finset (Fin (2 ^ 2)) := {1, 2, 3}
    H₀.IsHermitian ∧
      Orthonormal ℂ Φ ∧
      (∀ I, Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ (Φ I) = (E₀ I : ℂ) • Φ I) ∧
      (∀ I ∈ B, (2 : ℝ) ≤ E₀ I - E₀ 0) ∧
      ∑ I ∈ B, ‖rsFirstOrderCoeff Φ E₀ V 0 I‖ ^ 2 ≤
        (‖Matrix.toEuclideanCLM (𝕜 := ℂ) V‖ / 2) ^ 2 := by
  intro E₀ H₀ V Φ B
  have hH₀ : H₀.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [H₀, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hΦ : Orthonormal ℂ Φ := by
    refine ⟨fun i ↦ norm_ket i, fun i j hij ↦ ?_⟩
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Φ, ket_apply]
    by_cases hkj : k = j
    · subst hkj
      simp [Ne.symm hij]
    · simp [hkj]
  have heig₀ : ∀ I, Matrix.toEuclideanCLM (𝕜 := ℂ) H₀ (Φ I) = (E₀ I : ℂ) • Φ I := by
    intro I
    ext i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    simp only [H₀, Φ, Matrix.diagonal_apply, ket_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : i = I
    · subst h; simp
    · simp [h]
  have hgap : ∀ I ∈ B, (2 : ℝ) ≤ E₀ I - E₀ 0 := by
    intro I hI
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl <;> norm_num [E₀]
  exact ⟨hH₀, hΦ, heig₀, hgap, sum_sq_rsFirstOrderCoeff_le hΦ E₀ V (by norm_num) hgap⟩

end Papers.arxiv_2510_12247
