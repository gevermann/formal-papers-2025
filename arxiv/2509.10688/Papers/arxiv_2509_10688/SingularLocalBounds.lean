module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.SingularBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Local Singular-Value Gap Lower Bounds and Single-Block Perturbation Theorems

This module formalizes the perturbed singular-value gap lower bounds (Remarks 3.4 and 3.5) and
local single-block combined singular-value and singular-subspace perturbation theorems
(`\label{them32}`, `\label{c-3-14-2}`, `\label{c-3-14-3}`) of Xiao Shan Chen and Hongguo Xu
(`arXiv:2509.10688`, Section 3 lines 1079–1210, 1235–1240) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.10688».rhoBlock_sub_two_mul_opNorm_le_rhoBlockMin`,
  `Papers.«arxiv-2509.10688».rhoBlockMin_pos_of_two_mul_opNorm_lt`,
  `Papers.«arxiv-2509.10688».rhoHatBlockMin_ge_min_of_opNorm_lt_min`,
  `Papers.«arxiv-2509.10688».rhoHatBlockMin_pos_of_opNorm_lt_min`: Mirsky-homotopy singular-gap
  lower bounds and the sharp strict Remark 3.4 positivity criterion.
- `Papers.«arxiv-2509.10688».opNorm_lt_rhoHatBlockMin_of_lt_min`,
  `Papers.«arxiv-2509.10688».opNorm_lt_rhoBlockMin_of_lt_div_three`: Remark 3.5 initial-gap
  locality criteria (`\label{rem351}`).
- `Papers.«arxiv-2509.10688».svd_single_block_integral_bound`,
  `Papers.«arxiv-2509.10688».svd_single_block_integral_bound_square`: integrated single-block
  differential estimates (`\label{lint}`).
- `Papers.«arxiv-2509.10688».svd_single_block_combined_bound`,
  `Papers.«arxiv-2509.10688».svd_single_block_combined_bound_square`,
  `Papers.«arxiv-2509.10688».svd_single_block_combined_bound_square_colSlice`: Theorem 3.2
  (`\label{them32}`, `\label{c-3-14-2}`, `\label{c-3-14-3}`).

Canonical-angle corollaries (`Corollary 3.1`), Remark 3.5 combined corollaries, and Remark 3.6
mean-value bounds live in `Papers.«arxiv-2509.10688».SingularAngles`. Counterexamples and the
`3 × 2` intended-domain non-vacuity witness live in `Papers.«arxiv-2509.10688».SingularWitness`.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 3 lines 1079–1210,
  1235–1240: Remark 3.4, Theorem 3.2 (`\label{them32}`, `\label{c-3-14-2}`, `\label{c-3-14-3}`),
  and Remark 3.5 (`\label{rem351}`).

## Formalization notes

- Remark 3.4 (`arXiv:2509.10688`, lines 1079–1084) states `≤` instead of strict `<` for
  `\hat{ρ}_{j,min} > 0`; `rhoHatBlockMin_pos_of_opNorm_lt_min` establishes the sharp repaired
  strict criterion.
- Theorem 3.2 proof (`arXiv:2509.10688`, line 1209) asserts `\hat{ρ}_{1,min} = ρ_{1,min}` when
  `m = n`, which fails when `σ_{1,min} < ρ_{1,min}`; `svd_single_block_combined_bound_square`
  proves `(\ref{c-3-14-3})` directly from emptiness of `tallNullSlice`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace Papers.arxiv_2509_10688

/-! ### 1. Singular-Value Gap Lower Bounds Under Perturbation (Remarks 3.4 and 3.5) -/

private theorem singValSet_affine_eq_iUnion_block {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (t : ℝ) :
    singValSet (B + (t : ℂ) • ΔB) = ⋃ j : Fin k, singValSet (S j t) := by
  rw [hdecomp t,
    singValSet_unitary_mul_tallBlockDiagPad_mul_conjTranspose hle (hW_unit t) (hV_unit t)]

private theorem continuous_singDownVec_of_continuous {X : Type*} [TopologicalSpace X]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {M : X → Matrix m n ℂ}
    (hcont : Continuous M) (p : Fin (Fintype.card n)) :
    Continuous fun x ↦ singDownVec (M x) p := by
  open scoped Matrix.Norms.L2Operator in
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (M x₀) hε)] with x hx
  rw [Real.dist_eq]
  have hlt : ‖M x - M x₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hop : opNorm (M x - M x₀) = ‖M x - M x₀‖ := by rw [opNorm_def]; rfl
  exact (abs_singDownVec_sub_le_opNorm (M x₀) (M x) p).trans_lt (hop.trans_lt hlt)

private theorem rhoBlock_and_sigmaBlockMin_lower_of_two_mul_opNorm_lt {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i) (hle : ∑ i : Fin k, r i ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ i : Fin k, r i)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ i : Fin k, r i)) (Fin (∑ i : Fin k, r i)) ℂ}
    {S : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hS_cont : ∀ i, Continuous (S i))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ i : Fin k, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun i ↦ S i t) * (V t)ᴴ)
    {j : Fin k} (hgap : 2 * opNorm ΔB < rhoBlock S j 0) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, rhoBlock S j 0 - 2 * opNorm ΔB ≤ rhoBlock S j t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, sigmaBlockMin S j 0 - opNorm ΔB ≤ sigmaBlockMin S j t) := by
  have : ∀ i : Fin k, Nonempty (Fin (r i)) := fun i ↦ ⟨⟨0, hr i⟩⟩
  have hpos_ρ0 : 0 < rhoBlock S j 0 :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (opNorm_nonneg ΔB)) hgap
  have hne_erase : (Finset.univ.erase j).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : rhoBlock S j 0 = 0 := by
      have hs : { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = singGap (S j 0) (S i 0) } = ∅ := by
        ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hij, _⟩
        exact Finset.notMem_empty i (hemp ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      simp [rhoBlock_def, hs]
    linarith
  let Sj : Set ℝ :=
    ⋃ p : Fin (Fintype.card (Fin (r j))), { x : ℝ | |x - singDownVec (S j 0) p| ≤ opNorm ΔB }
  let Snej : Set ℝ :=
    ⋃ (i : { i : Fin k // i ≠ j }) (q : Fin (Fintype.card (Fin (r i.1)))),
      { x : ℝ | |x - singDownVec (S i.1 0) q| ≤ opNorm ΔB }
  have hSj_closed : IsClosed Sj := isClosed_iUnion_of_finite fun p ↦
    isClosed_le (continuous_id.sub continuous_const).abs continuous_const
  have hSnej_closed : IsClosed Snej := isClosed_iUnion_of_finite fun i ↦
    isClosed_iUnion_of_finite fun q ↦
      isClosed_le (continuous_id.sub continuous_const).abs continuous_const
  have hdisj : Sj ∩ Snej = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hq⟩
    rw [Set.mem_iUnion] at hp hq
    rcases hp with ⟨p, hp⟩
    rcases hq with ⟨⟨i, hij⟩, hq⟩
    rw [Set.mem_iUnion] at hq
    rcases hq with ⟨q, hq⟩
    dsimp only [Set.mem_ofPred_eq] at hp hq
    have hsg : rhoBlock S j 0 ≤ |singDownVec (S j 0) p - singDownVec (S i 0) q| :=
      (rhoBlock_le_singGap S hij 0).trans (singGap_le_abs_sub ⟨p, rfl⟩ ⟨q, rfl⟩)
    have htri : |singDownVec (S j 0) p - singDownVec (S i 0) q| ≤ 2 * opNorm ΔB := by
      calc |singDownVec (S j 0) p - singDownVec (S i 0) q|
          = |(singDownVec (S j 0) p - x) + (x - singDownVec (S i 0) q)| := by ring_nf
        _ ≤ |singDownVec (S j 0) p - x| + |x - singDownVec (S i 0) q| := abs_add_le _ _
        _ = |x - singDownVec (S j 0) p| + |x - singDownVec (S i 0) q| := by rw [abs_sub_comm]
        _ ≤ opNorm ΔB + opNorm ΔB := add_le_add hp hq
        _ = 2 * opNorm ΔB := by ring
    linarith
  have hmem_union : ∀ (l : Fin k) (p : Fin (Fintype.card (Fin (r l)))) {t : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → singDownVec (S l t) p ∈ Sj ∪ Snej := by
    intro l p t ht
    have hx_sv : singDownVec (S l t) p ∈ singValSet (B + (t : ℂ) • ΔB) := by
      rw [singValSet_affine_eq_iUnion_block hle hW_unit hV_unit hdecomp t, Set.mem_iUnion]
      exact ⟨l, p, rfl⟩
    rw [singValSet_def, Set.mem_range] at hx_sv
    rcases hx_sv with ⟨a, ha⟩
    have h0_sv : singDownVec B a ∈ singValSet B := ⟨a, rfl⟩
    have hB_eq : B = B + (0 : ℂ) • ΔB := by simp
    have hB_sv : singValSet B = ⋃ i : Fin k, singValSet (S i 0) := by
      conv_lhs => rw [hB_eq]
      exact singValSet_affine_eq_iUnion_block hle hW_unit hV_unit hdecomp 0
    rw [hB_sv, Set.mem_iUnion] at h0_sv
    rcases h0_sv with ⟨i, q, hq⟩
    have hop_le : opNorm ((B + (t : ℂ) • ΔB) - B) ≤ opNorm ΔB := by
      rw [add_sub_cancel_left, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (opNorm_nonneg ΔB) ht.2
    have habs : |singDownVec (S l t) p - singDownVec (S i 0) q| ≤ opNorm ΔB := by
      rw [← ha, hq]
      exact (abs_singDownVec_sub_le_opNorm B (B + (t : ℂ) • ΔB) a).trans hop_le
    by_cases hij : i = j
    · subst hij
      exact Or.inl (Set.mem_iUnion.mpr ⟨q, habs⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, Set.mem_iUnion.mpr ⟨q, habs⟩⟩)
  have htrap : ∀ {C₁ C₂ : Set ℝ} {f : ℝ → ℝ}, IsClosed C₁ → IsClosed C₂ → C₁ ∩ C₂ = ∅ →
      Continuous f → (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ C₁ ∪ C₂) → f 0 ∈ C₁ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ C₁ := by
    intro C₁ C₂ f hC₁ hC₂ hCdisj hf hcov hf0 t ht
    by_contra hnot₁
    have hcov_open : Set.Icc (0 : ℝ) 1 ⊆ (f ⁻¹' C₂)ᶜ ∪ (f ⁻¹' C₁)ᶜ := fun s _ ↦ by
      by_cases hs : f s ∈ C₂
      · right; intro hs1; exact Set.notMem_empty (f s) (hCdisj ▸ ⟨hs1, hs⟩)
      · exact Or.inl hs
    have h0_mem : (Set.Icc (0 : ℝ) 1 ∩ (f ⁻¹' C₂)ᶜ).Nonempty :=
      ⟨0, left_mem_Icc.mpr zero_le_one, fun h02 ↦ Set.notMem_empty (f 0) (hCdisj ▸ ⟨hf0, h02⟩)⟩
    obtain ⟨s, hsIcc, hs2, hs1⟩ := isPreconnected_Icc ((f ⁻¹' C₂)ᶜ) ((f ⁻¹' C₁)ᶜ)
      (hC₂.preimage hf).isOpen_compl (hC₁.preimage hf).isOpen_compl hcov_open h0_mem ⟨t, ht, hnot₁⟩
    exact (hcov s hsIcc).elim hs1 hs2
  have hp_in_Sj : ∀ (p : Fin (Fintype.card (Fin (r j)))) {t : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → singDownVec (S j t) p ∈ Sj := fun p t ht ↦
    htrap hSj_closed hSnej_closed hdisj (continuous_singDownVec_of_continuous (hS_cont j) p)
      (fun s hs ↦ hmem_union j p hs)
      (Set.mem_iUnion.mpr ⟨p, by simp [opNorm_nonneg ΔB]⟩) t ht
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hne_erase
    rw [rhoBlock_def S j t]
    refine le_csInf ⟨singGap (S j t) (S i₀ t), i₀, Finset.ne_of_mem_erase hi₀, rfl⟩ ?_
    rintro _ ⟨i, hij, rfl⟩
    rw [le_singGap_iff]
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have hp_Sj := hp_in_Sj p ht
    have hq_Snej : singDownVec (S i t) q ∈ Snej :=
      htrap hSnej_closed hSj_closed (Set.inter_comm Snej Sj ▸ hdisj)
        (continuous_singDownVec_of_continuous (hS_cont i) q)
        (fun s hs ↦ (Set.union_comm Sj Snej) ▸ hmem_union i q hs)
        (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, Set.mem_iUnion.mpr ⟨q, by simp [opNorm_nonneg ΔB]⟩⟩) t ht
    rw [Set.mem_iUnion] at hp_Sj hq_Snej
    rcases hp_Sj with ⟨p', hp'⟩
    rcases hq_Snej with ⟨⟨i', hi'j⟩, hq_Snej⟩
    rw [Set.mem_iUnion] at hq_Snej
    rcases hq_Snej with ⟨q', hq'⟩
    dsimp only [Set.mem_ofPred_eq] at hp' hq'
    have h0_gap : rhoBlock S j 0 ≤ |singDownVec (S j 0) p' - singDownVec (S i' 0) q'| :=
      (rhoBlock_le_singGap S hi'j 0).trans (singGap_le_abs_sub ⟨p', rfl⟩ ⟨q', rfl⟩)
    have htri : |singDownVec (S j 0) p' - singDownVec (S i' 0) q'| ≤
        |singDownVec (S j t) p - singDownVec (S i t) q| +
          |singDownVec (S j t) p - singDownVec (S j 0) p'| +
          |singDownVec (S i t) q - singDownVec (S i' 0) q'| := by
      calc |singDownVec (S j 0) p' - singDownVec (S i' 0) q'|
          = |(singDownVec (S j 0) p' - singDownVec (S j t) p) +
              ((singDownVec (S j t) p - singDownVec (S i t) q) +
                (singDownVec (S i t) q - singDownVec (S i' 0) q'))| := by ring_nf
        _ ≤ |singDownVec (S j 0) p' - singDownVec (S j t) p| +
              |(singDownVec (S j t) p - singDownVec (S i t) q) +
                (singDownVec (S i t) q - singDownVec (S i' 0) q')| := abs_add_le _ _
        _ ≤ |singDownVec (S j t) p - singDownVec (S j 0) p'| +
              (|singDownVec (S j t) p - singDownVec (S i t) q| +
                |singDownVec (S i t) q - singDownVec (S i' 0) q'|) := by
            rw [abs_sub_comm (singDownVec (S j 0) p')]
            exact add_le_add le_rfl (abs_add_le _ _)
        _ = _ := by ring
    linarith
  · rw [sigmaBlockMin_def S j t]
    refine le_csInf (singValSet_nonempty (S j t)) ?_
    rintro _ ⟨p, rfl⟩
    have hp_Sj := hp_in_Sj p ht
    rw [Set.mem_iUnion] at hp_Sj
    rcases hp_Sj with ⟨p', hp'⟩
    dsimp only [Set.mem_ofPred_eq] at hp'
    have h0_le : sigmaBlockMin S j 0 ≤ singDownVec (S j 0) p' :=
      csInf_le ⟨0, fun _ hσ ↦ nonneg_of_mem_singValSet hσ⟩ ⟨p', rfl⟩
    linarith [(abs_le.mp hp').1]

/-- **Mirsky-homotopy singular-gap lower bound**: if `2 * opNorm ΔB < rhoBlock S j 0`, then
`rhoBlock S j 0 - 2 * opNorm ΔB ≤ rhoBlockMin S j`. -/
theorem rhoBlock_sub_two_mul_opNorm_le_rhoBlockMin {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i) (hle : ∑ i : Fin k, r i ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ i : Fin k, r i)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ i : Fin k, r i)) (Fin (∑ i : Fin k, r i)) ℂ}
    {S : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hS_cont : ∀ i, Continuous (S i))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ i : Fin k, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun i ↦ S i t) * (V t)ᴴ)
    {j : Fin k} (hgap : 2 * opNorm ΔB < rhoBlock S j 0) :
    rhoBlock S j 0 - 2 * opNorm ΔB ≤ rhoBlockMin S j := by
  have hpt := (rhoBlock_and_sigmaBlockMin_lower_of_two_mul_opNorm_lt hr hle hS_cont hW_unit
    hV_unit hdecomp hgap).1
  rw [rhoBlockMin_def]
  refine le_csInf ⟨rhoBlock S j 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hpt t ht

/-- Strict positivity `0 < rhoBlockMin S j` whenever `2 * opNorm ΔB < rhoBlock S j 0`. -/
theorem rhoBlockMin_pos_of_two_mul_opNorm_lt {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i) (hle : ∑ i : Fin k, r i ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ i : Fin k, r i)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ i : Fin k, r i)) (Fin (∑ i : Fin k, r i)) ℂ}
    {S : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hS_cont : ∀ i, Continuous (S i))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ i : Fin k, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun i ↦ S i t) * (V t)ᴴ)
    {j : Fin k} (hgap : 2 * opNorm ΔB < rhoBlock S j 0) :
    0 < rhoBlockMin S j :=
  lt_of_lt_of_le (sub_pos.mpr hgap)
    (rhoBlock_sub_two_mul_opNorm_le_rhoBlockMin hr hle hS_cont hW_unit hV_unit hdecomp hgap)

/-- **Sharp Remark 3.4 rectangular gap lower bound**: under the strict hypothesis
`opNorm ΔB < min (rhoBlock S j 0 / 2) (sigmaBlockMin S j 0)`, we have
`min (rhoBlock S j 0 - 2 * opNorm ΔB) (sigmaBlockMin S j 0 - opNorm ΔB) ≤ rhoHatBlockMin S j`. -/
theorem rhoHatBlockMin_ge_min_of_opNorm_lt_min {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i) (hle : ∑ i : Fin k, r i ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ i : Fin k, r i)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ i : Fin k, r i)) (Fin (∑ i : Fin k, r i)) ℂ}
    {S : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hS_cont : ∀ i, Continuous (S i))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ i : Fin k, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun i ↦ S i t) * (V t)ᴴ)
    {j : Fin k} (hgap : opNorm ΔB < min (rhoBlock S j 0 / 2) (sigmaBlockMin S j 0)) :
    min (rhoBlock S j 0 - 2 * opNorm ΔB) (sigmaBlockMin S j 0 - opNorm ΔB) ≤
      rhoHatBlockMin S j := by
  have h2 : 2 * opNorm ΔB < rhoBlock S j 0 := by linarith [(lt_min_iff.mp hgap).1]
  obtain ⟨hρ, hσ⟩ := rhoBlock_and_sigmaBlockMin_lower_of_two_mul_opNorm_lt hr hle hS_cont hW_unit
    hV_unit hdecomp h2
  rw [rhoHatBlockMin_def]
  refine le_csInf ⟨rhoHatBlock S j 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact min_le_min (hρ t ht) (hσ t ht)

/-- **Strict Remark 3.4 positivity criterion**: `0 < rhoHatBlockMin S j` whenever
`opNorm ΔB < min (rhoBlock S j 0 / 2) (sigmaBlockMin S j 0)`. -/
theorem rhoHatBlockMin_pos_of_opNorm_lt_min {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i) (hle : ∑ i : Fin k, r i ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ i : Fin k, r i)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ i : Fin k, r i)) (Fin (∑ i : Fin k, r i)) ℂ}
    {S : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hS_cont : ∀ i, Continuous (S i))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ i : Fin k, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun i ↦ S i t) * (V t)ᴴ)
    {j : Fin k} (hgap : opNorm ΔB < min (rhoBlock S j 0 / 2) (sigmaBlockMin S j 0)) :
    0 < rhoHatBlockMin S j := by
  have hlt := lt_min_iff.mp hgap
  have hpos : 0 < min (rhoBlock S j 0 - 2 * opNorm ΔB) (sigmaBlockMin S j 0 - opNorm ΔB) :=
    lt_min (by linarith) (by linarith)
  exact hpos.trans_le
    (rhoHatBlockMin_ge_min_of_opNorm_lt_min hr hle hS_cont hW_unit hV_unit hdecomp hgap)

/-- **Remark 3.5 rectangular locality criterion**:
`opNorm ΔB < min (rhoBlock S j₀ 0 / 3) (sigmaBlockMin S j₀ 0 / 2)` implies
`opNorm ΔB < rhoHatBlockMin S j₀`. -/
theorem opNorm_lt_rhoHatBlockMin_of_lt_min {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i) (hle : ∑ i : Fin k, r i ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ i : Fin k, r i)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ i : Fin k, r i)) (Fin (∑ i : Fin k, r i)) ℂ}
    {S : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hS_cont : ∀ i, Continuous (S i))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ i : Fin k, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun i ↦ S i t) * (V t)ᴴ)
    {j₀ : Fin k} (hloc : opNorm ΔB < min (rhoBlock S j₀ 0 / 3) (sigmaBlockMin S j₀ 0 / 2)) :
    opNorm ΔB < rhoHatBlockMin S j₀ := by
  have hnn := opNorm_nonneg ΔB
  have hlt := lt_min_iff.mp hloc
  have hrm : opNorm ΔB < min (rhoBlock S j₀ 0 / 2) (sigmaBlockMin S j₀ 0) :=
    lt_min (by linarith) (by linarith)
  have hge := rhoHatBlockMin_ge_min_of_opNorm_lt_min hr hle hS_cont hW_unit hV_unit hdecomp hrm
  exact (lt_min (by linarith) (by linarith)).trans_le hge

/-- **Remark 3.5 square locality criterion**:
`opNorm ΔB < rhoBlock S j₀ 0 / 3` implies `opNorm ΔB < rhoBlockMin S j₀`. -/
theorem opNorm_lt_rhoBlockMin_of_lt_div_three {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i) (hle : ∑ i : Fin k, r i ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ i : Fin k, r i)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ i : Fin k, r i)) (Fin (∑ i : Fin k, r i)) ℂ}
    {S : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hS_cont : ∀ i, Continuous (S i))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ i : Fin k, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun i ↦ S i t) * (V t)ᴴ)
    {j₀ : Fin k} (hdiv : opNorm ΔB < rhoBlock S j₀ 0 / 3) :
    opNorm ΔB < rhoBlockMin S j₀ := by
  have h2 : 2 * opNorm ΔB < rhoBlock S j₀ 0 := by linarith [opNorm_nonneg ΔB]
  have hge := rhoBlock_sub_two_mul_opNorm_le_rhoBlockMin hr hle hS_cont hW_unit hV_unit hdecomp h2
  linarith

/-! ### 2. Local Single-Block Differential, Integral, and Rescaled Combined Bounds -/

private theorem continuous_sum_univ_real {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s his ih ↦ ?_
  simp_rw [Finset.sum_insert his]; exact (hf i).add ih

private theorem contDiff_of_isEntrywiseAnalytic {m n : Type*} {X : ℝ → Matrix m n ℂ}
    (hX : IsEntrywiseAnalytic X) (i : m) (j : n) : ContDiff ℝ 1 (fun t ↦ X t i j) :=
  contDiff_of_analyticOnNhd_univ ((isEntrywiseAnalytic_def X).mp hX) i j

private theorem continuous_frobNorm_sq_of_contDiff {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) :
    Continuous fun t ↦ frobNorm (X t) ^ 2 :=
  (continuous_sum_univ_real fun i ↦ continuous_sum_univ_real fun j ↦
    ((hX i j).continuous.norm).pow 2).congr fun t ↦ (frobNorm_sq_eq_sum_norm_sq (X t)).symm

private theorem intervalIntegrable_frobNorm_matrixDeriv_sq {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ frobNorm (matrixDeriv X t) ^ 2) volume a b := by
  have hsum : Continuous fun t ↦ ∑ i : m, ∑ j : n, ‖matrixDeriv X t i j‖ ^ 2 :=
    continuous_sum_univ_real fun i ↦ continuous_sum_univ_real fun j ↦
      ((hX i j).continuous_deriv le_rfl).norm.pow 2
  exact (hsum.congr fun t ↦ (frobNorm_sq_eq_sum_norm_sq (matrixDeriv X t)).symm).intervalIntegrable
    a b

private theorem frobNorm_sub_sq_le_integral_unit_of_Icc {p q : Type*} [Fintype p] [Fintype q]
    {X : ℝ → Matrix p q ℂ} (hX_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ X t a c))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    frobNorm (X τ - X 0) ^ 2 ≤ ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv X t) ^ 2 := by
  have hcs := frobNorm_sub_sq_le_mul_integral_frobNorm_matrixDeriv_sq hτ.1 hX_cd
  have hint01 : IntervalIntegrable (fun t ↦ frobNorm (matrixDeriv X t) ^ 2) volume 0 1 :=
    intervalIntegrable_frobNorm_matrixDeriv_sq hX_cd 0 1
  have h0τ : Set.uIcc 0 τ ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hτ.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hτ.2
  have hτ1 : Set.uIcc τ 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hτ.2, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left hτ.1
  have hsplit : (∫ t in (0 : ℝ)..τ, frobNorm (matrixDeriv X t) ^ 2) +
      (∫ t in τ..1, frobNorm (matrixDeriv X t) ^ 2) =
      ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv X t) ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals (hint01.mono_set h0τ) (hint01.mono_set hτ1)
  have htail : 0 ≤ ∫ t in τ..1, frobNorm (matrixDeriv X t) ^ 2 :=
    intervalIntegral.integral_nonneg hτ.2 fun _ _ ↦ sq_nonneg _
  have hle1 : ∫ t in (0 : ℝ)..τ, frobNorm (matrixDeriv X t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv X t) ^ 2 := by linarith
  have hnn_int : 0 ≤ ∫ t in (0 : ℝ)..τ, frobNorm (matrixDeriv X t) ^ 2 :=
    intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ sq_nonneg _
  exact hcs.trans ((mul_le_of_le_one_left hnn_int hτ.2).trans hle1)

private theorem frobNorm_sq_eq_sum_colSlice_conjTranspose_mul {p : Type*} [Fintype p]
    {k : ℕ} {r : Fin k → ℕ}
    {V : Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (M : Matrix (Fin (∑ j : Fin k, r j)) p ℂ) :
    frobNorm M ^ 2 = ∑ i : Fin k, frobNorm ((colSlice V i)ᴴ * M) ^ 2 := by
  have hVs : Vᴴ ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ := Unitary.star_mem hV
  rw [← frobNorm_mem_unitaryGroup_mul hVs M, ← frobNorm_conjTranspose (Vᴴ * M),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    frobNorm_sq_eq_sum_colSlice (Mᴴ * V)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colSlice_mul_left, ← frobNorm_conjTranspose (Mᴴ * colSlice V i),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem svd_single_block_deriv_lower_bound_aux {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    (j₀ : Fin k) (t : ℝ) {cW : ℝ} (hcW_nn : 0 ≤ cW)
    (hcW_rho : ∀ i ≠ j₀, cW ≤ singGap (S j₀ t) (S i t))
    (hcW_null : cW ^ 2 * frobNorm ((tallNullSlice hle (W t))ᴴ *
        matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 ≤
      sigmaBlockMin S j₀ t ^ 2 * frobNorm ((tallNullSlice hle (W t))ᴴ *
        matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2) :
    2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
      cW ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
      rhoBlock S j₀ t ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
      frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
        frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2 := by
  have hL : frobNorm (ΔB * colSlice (V t) j₀) ^ 2 =
      frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB * colSlice (V t) j₀) ^ 2 +
        (∑ i ∈ Finset.univ.erase j₀,
          frobNorm ((tallSlice hle (W t) i)ᴴ * ΔB * colSlice (V t) j₀) ^ 2) +
        frobNorm ((tallNullSlice hle (W t))ᴴ * ΔB * colSlice (V t) j₀) ^ 2 := by
    rw [frobNorm_sq_eq_sum_tallSlice_conjTranspose_mul hle (hW_unit t) (ΔB * colSlice (V t) j₀)]
    simp only [Matrix.mul_assoc]
    rw [← Finset.add_sum_erase (s := Finset.univ)
      (f := fun i ↦ frobNorm ((tallSlice hle (W t) i)ᴴ * (ΔB * colSlice (V t) j₀)) ^ 2)
      (Finset.mem_univ j₀)]
  have hR : frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2 =
      frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB * colSlice (V t) j₀) ^ 2 +
        ∑ i ∈ Finset.univ.erase j₀,
          frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB * colSlice (V t) i) ^ 2 := by
    rw [← frobNorm_mul_mem_unitaryGroup (hV_unit t) ((tallSlice hle (W t) j₀)ᴴ * ΔB),
      frobNorm_sq_eq_sum_colSlice (((tallSlice hle (W t) j₀)ᴴ * ΔB) * V t)]
    have hcongr : ∑ i : Fin k, frobNorm (colSlice (((tallSlice hle (W t) j₀)ᴴ * ΔB) * V t) i) ^ 2 =
        ∑ i : Fin k, frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB * colSlice (V t) i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [colSlice_mul_left]
    rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hdiag : 2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 =
      frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB * colSlice (V t) j₀) ^ 2 +
        frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB * colSlice (V t) j₀) ^ 2 := by
    rw [matrixDeriv_svd_diag hle hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp hW_gauge hV_gauge
      j₀ t, two_mul]
  have hW_exp : cW ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 =
      (∑ i ∈ Finset.univ.erase j₀, cW ^ 2 * frobNorm ((tallSlice hle (W t) i)ᴴ *
        matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2) +
      cW ^ 2 * frobNorm ((tallNullSlice hle (W t))ᴴ *
        matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 := by
    rw [frobNorm_sq_eq_sum_tallSlice_conjTranspose_mul hle (hW_unit t),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hW_gauge j₀ t, frobNorm_zero,
      zero_pow two_ne_zero, zero_add, mul_add, Finset.mul_sum]
  have hV_exp : rhoBlock S j₀ t ^ 2 *
      frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 =
      ∑ i ∈ Finset.univ.erase j₀, rhoBlock S j₀ t ^ 2 * frobNorm ((colSlice (V t) i)ᴴ *
        matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 := by
    rw [frobNorm_sq_eq_sum_colSlice_conjTranspose_mul (hV_unit t),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hV_gauge j₀ t, frobNorm_zero,
      zero_pow two_ne_zero, zero_add, Finset.mul_sum]
  have hoff : (∑ i ∈ Finset.univ.erase j₀, cW ^ 2 * frobNorm ((tallSlice hle (W t) i)ᴴ *
          matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2) +
        (∑ i ∈ Finset.univ.erase j₀, rhoBlock S j₀ t ^ 2 * frobNorm ((colSlice (V t) i)ᴴ *
          matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2) ≤
      (∑ i ∈ Finset.univ.erase j₀,
          frobNorm ((tallSlice hle (W t) i)ᴴ * ΔB * colSlice (V t) j₀) ^ 2) +
        ∑ i ∈ Finset.univ.erase j₀,
          frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB * colSlice (V t) i) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hij : i ≠ j₀ := Finset.ne_of_mem_erase hi
    have hcW_le : cW ^ 2 ≤ singGap (S i t) (S j₀ t) ^ 2 := by
      rw [singGap_comm]
      exact pow_le_pow_left₀ hcW_nn (hcW_rho i hij) 2
    have hρ_le : rhoBlock S j₀ t ^ 2 ≤ singGap (S i t) (S j₀ t) ^ 2 := by
      rw [singGap_comm]
      exact pow_le_pow_left₀ (rhoBlock_nonneg S j₀ t) (rhoBlock_le_singGap S hij t) 2
    have hle_sg : cW ^ 2 * frobNorm ((tallSlice hle (W t) i)ᴴ *
          matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
        rhoBlock S j₀ t ^ 2 * frobNorm ((colSlice (V t) i)ᴴ *
          matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
        singGap (S i t) (S j₀ t) ^ 2 *
          (frobNorm ((tallSlice hle (W t) i)ᴴ *
              matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
            frobNorm ((colSlice (V t) i)ᴴ *
              matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hcW_le (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _))
    obtain ⟨hc1, hc2⟩ := svd_offdiag_coupled hle hW_ana hV_ana hS_ana hW_unit hV_unit
      hdecomp hij t
    have hsylv := singGap_sq_mul_frobNorm_sq_add_le (hr i) (hr j₀) (S i t) (S j₀ t)
      ((tallSlice hle (W t) i)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t)
      ((colSlice (V t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j₀) t)
    rw [hc1, hc2, frobNorm_neg, frobNorm_conjTranspose] at hsylv
    exact hle_sg.trans hsylv
  have hnull : cW ^ 2 * frobNorm ((tallNullSlice hle (W t))ᴴ *
        matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 ≤
      frobNorm ((tallNullSlice hle (W t))ᴴ * ΔB * colSlice (V t) j₀) ^ 2 := by
    refine hcW_null.trans ?_
    rw [← svd_null_offdiag hle hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp j₀ t, sigmaBlockMin_def]
    exact sigma_min_sq_mul_frobNorm_sq_le (hr j₀) (S j₀ t) _
  rw [hL, hR, hW_exp, hV_exp]
  linarith

private theorem svd_single_block_integral_aux {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (j₀ : Fin k) {cW cV : ℝ}
    (hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
        cW ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
        cV ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
        frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) :
    2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      cW ^ 2 * frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
      cV ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
      ∫ t in (0 : ℝ)..1,
        (frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) := by
  have hS_cd : ∀ a b, ContDiff ℝ 1 (fun t ↦ S j₀ t a b) :=
    contDiff_of_isEntrywiseAnalytic (hS_ana j₀)
  have hW_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ tallSlice hle (W t) j₀ a c) :=
    fun a _ ↦ contDiff_of_isEntrywiseAnalytic hW_ana a _
  have hV_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ colSlice (V t) j₀ a c) :=
    fun a _ ↦ contDiff_of_isEntrywiseAnalytic hV_ana a _
  have hBV_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ (ΔB * colSlice (V t) j₀) a c) := fun a c ↦ by
    simp only [Matrix.mul_apply]; exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hV_cd k c)
  have hWB_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ ((tallSlice hle (W t) j₀)ᴴ * ΔB) a c) := fun a c ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    exact ContDiff.sum fun k _ ↦ (Complex.conjCLE.contDiff.comp (hW_cd k a)).mul contDiff_const
  have hg_cont : Continuous fun t ↦
      frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2 :=
    (continuous_frobNorm_sq_of_contDiff hBV_cd).add (continuous_frobNorm_sq_of_contDiff hWB_cd)
  have hS_int := intervalIntegrable_frobNorm_matrixDeriv_sq hS_cd 0 1
  have hW_int := intervalIntegrable_frobNorm_matrixDeriv_sq hW_cd 0 1
  have hV_int := intervalIntegrable_frobNorm_matrixDeriv_sq hV_cd 0 1
  have hint_lhs : IntervalIntegrable (fun t ↦
      2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
        cW ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
        cV ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2)
      volume 0 1 :=
    ((hS_int.const_mul 2).add (hW_int.const_mul _)).add (hV_int.const_mul _)
  have hint_mono := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hint_lhs
    (hg_cont.intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_add ((hS_int.const_mul 2).add (hW_int.const_mul _))
      (hV_int.const_mul _),
    intervalIntegral.integral_add (hS_int.const_mul 2) (hW_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint_mono
  have hS_end : frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j₀) t) ^ 2 :=
    (frobNorm_singDown_sub_sq_le le_rfl (S j₀ 0) (S j₀ 1)).trans
      (frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hS_cd)
  have hW_end := frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hW_cd
  have hV_end := frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hV_cd
  have h2S : 2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 ≤
      2 * ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j₀) t) ^ 2 := by linarith
  have hcW2 : cW ^ 2 * frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 ≤
      cW ^ 2 * ∫ t in (0 : ℝ)..1,
        frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 :=
    mul_le_mul_of_nonneg_left hW_end (sq_nonneg _)
  have hcV2 : cV ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
      cV ^ 2 * ∫ t in (0 : ℝ)..1,
        frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 :=
    mul_le_mul_of_nonneg_left hV_end (sq_nonneg _)
  linarith

/-- Integrated single-block differential estimate (`\label{lint}`, rectangular case). -/
theorem svd_single_block_integral_bound {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    (j₀ : Fin k) :
    2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 *
        frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
      ∫ t in (0 : ℝ)..1,
        (frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) := by
  refine svd_single_block_integral_aux hle hW_ana hV_ana hS_ana j₀ fun t ht ↦ ?_
  have hbase := svd_single_block_deriv_lower_bound_aux hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hV_gauge j₀ t (cW := rhoHatBlock S j₀ t) (rhoHatBlock_nonneg S j₀ t)
    (fun i hij ↦ (min_le_left _ _).trans (rhoBlock_le_singGap S hij t))
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (rhoHatBlock_nonneg S j₀ t) (min_le_right _ _) 2) (sq_nonneg _))
  have hW_le : rhoHatBlockMin S j₀ ^ 2 ≤ rhoHatBlock S j₀ t ^ 2 :=
    pow_le_pow_left₀ (rhoHatBlockMin_nonneg S j₀) (rhoHatBlockMin_le_rhoHatBlock S j₀ ht) 2
  have hV_le : rhoBlockMin S j₀ ^ 2 ≤ rhoBlock S j₀ t ^ 2 :=
    pow_le_pow_left₀ (rhoBlockMin_nonneg S j₀) (rhoBlockMin_le_rhoBlock S j₀ ht) 2
  have hmono : 2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
      2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
      rhoHatBlock S j₀ t ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
      rhoBlock S j₀ t ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW_le (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right hV_le (sq_nonneg _))
  exact hmono.trans hbase

/-- Integrated single-block differential estimate (square case `∑ j, r j = m`). -/
theorem svd_single_block_integral_bound_square {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hm : ∑ j : Fin k, r j = m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    (j₀ : Fin k) :
    2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      rhoBlockMin S j₀ ^ 2 *
        (frobNorm (tallSlice hm.le (W 1) j₀ - tallSlice hm.le (W 0) j₀) ^ 2 +
          frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
          frobNorm ((tallSlice hm.le (W t) j₀)ᴴ * ΔB) ^ 2) := by
  have hnull_zero : ∀ {q : Type} [Fintype q] (X : Matrix (Fin (m - ∑ j : Fin k, r j)) q ℂ),
      frobNorm X = 0 := fun X ↦ by
    rw [frobNorm_eq_zero_iff]; ext a _; exact absurd a.2 (by omega)
  have hint := svd_single_block_integral_aux hm.le hW_ana hV_ana hS_ana j₀
    (cW := rhoBlockMin S j₀) (cV := rhoBlockMin S j₀) fun t ht ↦ by
      have hbase := svd_single_block_deriv_lower_bound_aux hr hm.le hW_ana hV_ana hS_ana hW_unit
        hV_unit hdecomp hW_gauge hV_gauge j₀ t (cW := rhoBlock S j₀ t)
        (rhoBlock_nonneg S j₀ t) (fun i hij ↦ rhoBlock_le_singGap S hij t)
        (by rw [hnull_zero _, zero_pow two_ne_zero, mul_zero, mul_zero])
      have hρ_le : rhoBlockMin S j₀ ^ 2 ≤ rhoBlock S j₀ t ^ 2 :=
        pow_le_pow_left₀ (rhoBlockMin_nonneg S j₀) (rhoBlockMin_le_rhoBlock S j₀ ht) 2
      have hmono : 2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
          rhoBlockMin S j₀ ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ tallSlice hm.le (W s) j₀) t) ^ 2 +
          rhoBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
          2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
          rhoBlock S j₀ t ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ tallSlice hm.le (W s) j₀) t) ^ 2 +
          rhoBlock S j₀ t ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _))
      exact hmono.trans hbase
  linarith

private theorem svd_single_block_parametric_bound {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (j₀ : Fin k) {cW : ℝ} (hloc : opNorm ΔB < cW) (hcW_le : cW ≤ rhoBlockMin S j₀)
    (hpt_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
        cW ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
        rhoBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
        frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) :
    2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      cW ^ 2 * frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
      (cW / (cW - opNorm ΔB)) ^ 2 *
        (frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W 0) j₀)ᴴ * ΔB) ^ 2) := by
  have hcW_pos : 0 < cW := lt_of_le_of_lt (opNorm_nonneg ΔB) hloc
  have hdiff_pos : 0 < cW - opNorm ΔB := sub_pos.mpr hloc
  have hS_cd : ∀ a b, ContDiff ℝ 1 (fun t ↦ S j₀ t a b) :=
    contDiff_of_isEntrywiseAnalytic (hS_ana j₀)
  have hW_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ tallSlice hle (W t) j₀ a c) :=
    fun a _ ↦ contDiff_of_isEntrywiseAnalytic hW_ana a _
  have hV_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ colSlice (V t) j₀ a c) :=
    fun a _ ↦ contDiff_of_isEntrywiseAnalytic hV_ana a _
  have hBV_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ (ΔB * colSlice (V t) j₀) a c) := fun a c ↦ by
    simp only [Matrix.mul_apply]; exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hV_cd k c)
  have hWB_cd : ∀ a c, ContDiff ℝ 1 (fun t ↦ ((tallSlice hle (W t) j₀)ᴴ * ΔB) a c) := fun a c ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    exact ContDiff.sum fun k _ ↦ (Complex.conjCLE.contDiff.comp (hW_cd k a)).mul contDiff_const
  have hφV_cont : Continuous fun t ↦ frobNorm (colSlice (V t) j₀ - colSlice (V 0) j₀) ^ 2 :=
    continuous_frobNorm_sq_of_contDiff fun a c ↦ (hV_cd a c).sub contDiff_const
  have hφW_cont : Continuous fun t ↦
      frobNorm (tallSlice hle (W t) j₀ - tallSlice hle (W 0) j₀) ^ 2 :=
    continuous_frobNorm_sq_of_contDiff fun a c ↦ (hW_cd a c).sub contDiff_const
  obtain ⟨t_V, ht_V, hmax_V⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hφV_cont.continuousOn
  obtain ⟨t_W, ht_W, hmax_W⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hφW_cont.continuousOn
  let α : ℝ := frobNorm (colSlice (V t_V) j₀ - colSlice (V 0) j₀)
  let β : ℝ := frobNorm (tallSlice hle (W t_W) j₀ - tallSlice hle (W 0) j₀)
  let a : ℝ := frobNorm (ΔB * colSlice (V 0) j₀)
  let b : ℝ := frobNorm ((tallSlice hle (W 0) j₀)ᴴ * ΔB)
  let F₀ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let R : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
  have hα_nn : 0 ≤ α := frobNorm_nonneg _
  have hβ_nn : 0 ≤ β := frobNorm_nonneg _
  have ha_nn : 0 ≤ a := frobNorm_nonneg _
  have hb_nn : 0 ≤ b := frobNorm_nonneg _
  have hF₀_nn : 0 ≤ F₀ := Real.sqrt_nonneg _
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hF₀_sq : F₀ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have hR_sq : R ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg α) (sq_nonneg β))
  have hpt_rhs : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2 ≤
        (F₀ + opNorm ΔB * R) ^ 2 := by
    intro t ht
    have hV_le : frobNorm (colSlice (V t) j₀ - colSlice (V 0) j₀) ≤ α :=
      le_of_sq_le_sq (hmax_V ht) hα_nn
    have hW_le : frobNorm (tallSlice hle (W t) j₀ - tallSlice hle (W 0) j₀) ≤ β :=
      le_of_sq_le_sq (hmax_W ht) hβ_nn
    have h1 : frobNorm (ΔB * colSlice (V t) j₀) ≤ a + opNorm ΔB * α := by
      have hsp : ΔB * colSlice (V t) j₀ =
          ΔB * colSlice (V 0) j₀ + ΔB * (colSlice (V t) j₀ - colSlice (V 0) j₀) := by
        rw [Matrix.mul_sub, add_sub_cancel]
      rw [hsp]
      exact (frobNorm_triangle _ _).trans (add_le_add le_rfl
        ((frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
          (mul_le_mul_of_nonneg_left hV_le (opNorm_nonneg ΔB))))
    have h2 : frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ≤ b + opNorm ΔB * β := by
      have hsp : (tallSlice hle (W t) j₀)ᴴ * ΔB =
          (tallSlice hle (W 0) j₀)ᴴ * ΔB +
            (tallSlice hle (W t) j₀ - tallSlice hle (W 0) j₀)ᴴ * ΔB := by
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, add_sub_cancel]
      rw [hsp]
      refine (frobNorm_triangle _ _).trans (add_le_add le_rfl ?_)
      refine (frobNorm_mul_le_frobNorm_mul_opNorm _ _).trans ?_
      rw [frobNorm_conjTranspose, mul_comm (frobNorm (tallSlice hle (W t) j₀ - _))]
      exact mul_le_mul_of_nonneg_left hW_le (opNorm_nonneg ΔB)
    have hsq1 : frobNorm (ΔB * colSlice (V t) j₀) ^ 2 ≤ (a + opNorm ΔB * α) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
    have hsq2 : frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2 ≤ (b + opNorm ΔB * β) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) h2 2
    have hcs : a * α + b * β ≤ F₀ * R := by
      have hsq : (a * α + b * β) ^ 2 ≤ (F₀ * R) ^ 2 := by
        rw [mul_pow, hF₀_sq, hR_sq]
        nlinarith [sq_nonneg (a * β - b * α)]
      exact le_of_sq_le_sq hsq (mul_nonneg hF₀_nn hR_nn)
    have hexp : (a + opNorm ΔB * α) ^ 2 + (b + opNorm ΔB * β) ^ 2 ≤
        (F₀ + opNorm ΔB * R) ^ 2 := by
      calc (a + opNorm ΔB * α) ^ 2 + (b + opNorm ΔB * β) ^ 2
          = (a ^ 2 + b ^ 2) + 2 * opNorm ΔB * (a * α + b * β) +
              opNorm ΔB ^ 2 * (α ^ 2 + β ^ 2) := by ring
        _ ≤ F₀ ^ 2 + 2 * opNorm ΔB * (F₀ * R) + opNorm ΔB ^ 2 * R ^ 2 := by
            rw [← hF₀_sq, ← hR_sq]
            have h2ab : 2 * opNorm ΔB * (a * α + b * β) ≤ 2 * opNorm ΔB * (F₀ * R) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two (opNorm_nonneg ΔB))
            linarith
        _ = (F₀ + opNorm ΔB * R) ^ 2 := by ring
    exact (add_le_add hsq1 hsq2).trans hexp
  have hS_int := intervalIntegrable_frobNorm_matrixDeriv_sq hS_cd 0 1
  have hW_int := intervalIntegrable_frobNorm_matrixDeriv_sq hW_cd 0 1
  have hV_int := intervalIntegrable_frobNorm_matrixDeriv_sq hV_cd 0 1
  have hrhs_int : IntervalIntegrable
      (fun t ↦ frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
        frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) volume 0 1 :=
    ((continuous_frobNorm_sq_of_contDiff hBV_cd).add
      (continuous_frobNorm_sq_of_contDiff hWB_cd)).intervalIntegrable 0 1
  have hI_lhs_int : IntervalIntegrable (fun t ↦
      2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
        cW ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
        rhoBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2)
      volume 0 1 :=
    ((hS_int.const_mul 2).add (hW_int.const_mul _)).add (hV_int.const_mul _)
  have hint_mono :
      2 * (∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j₀) t) ^ 2) +
        cW ^ 2 * (∫ t in (0 : ℝ)..1,
          frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2) +
        rhoBlockMin S j₀ ^ 2 * (∫ t in (0 : ℝ)..1,
          frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2) ≤
        ∫ t in (0 : ℝ)..1, (frobNorm (ΔB * colSlice (V t) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hI_lhs_int hrhs_int hpt_deriv
    rw [intervalIntegral.integral_add ((hS_int.const_mul 2).add (hW_int.const_mul _))
        (hV_int.const_mul _),
      intervalIntegral.integral_add (hS_int.const_mul 2) (hW_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h1
    exact h1
  have hint_rhs_le : ∫ t in (0 : ℝ)..1,
      (frobNorm (ΔB * colSlice (V t) j₀) ^ 2 + frobNorm ((tallSlice hle (W t) j₀)ᴴ * ΔB) ^ 2) ≤
      (F₀ + opNorm ΔB * R) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hrhs_int intervalIntegrable_const
      hpt_rhs
    simpa using h1
  have hR_sq_le : (cW * R) ^ 2 ≤ (F₀ + opNorm ΔB * R) ^ 2 := by
    have hcW_sq_le : cW ^ 2 ≤ rhoBlockMin S j₀ ^ 2 := pow_le_pow_left₀ hcW_pos.le hcW_le 2
    have hW_bd : β ^ 2 ≤ ∫ t in (0 : ℝ)..1,
        frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 :=
      frobNorm_sub_sq_le_integral_unit_of_Icc hW_cd ht_W
    have hV_bd : α ^ 2 ≤ ∫ t in (0 : ℝ)..1,
        frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 :=
      frobNorm_sub_sq_le_integral_unit_of_Icc hV_cd ht_V
    have hS_nn : 0 ≤ 2 * ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j₀) t) ^ 2 :=
      mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    calc (cW * R) ^ 2 = cW ^ 2 * β ^ 2 + cW ^ 2 * α ^ 2 := by rw [mul_pow, hR_sq]; ring
      _ ≤ cW ^ 2 * (∫ t in (0 : ℝ)..1,
            frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2) +
          rhoBlockMin S j₀ ^ 2 * (∫ t in (0 : ℝ)..1,
            frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hW_bd (sq_nonneg _))
            (mul_le_mul hcW_sq_le hV_bd (sq_nonneg α) (sq_nonneg _))
      _ ≤ 2 * (∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j₀) t) ^ 2) +
          cW ^ 2 * (∫ t in (0 : ℝ)..1,
            frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2) +
          rhoBlockMin S j₀ ^ 2 * (∫ t in (0 : ℝ)..1,
            frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2) := by linarith
      _ ≤ (F₀ + opNorm ΔB * R) ^ 2 := hint_mono.trans hint_rhs_le
  have hR_lin : cW * R ≤ F₀ + opNorm ΔB * R :=
    le_of_sq_le_sq hR_sq_le (add_nonneg hF₀_nn (mul_nonneg (opNorm_nonneg ΔB) hR_nn))
  have hR_bound : (cW - opNorm ΔB) * R ≤ F₀ := by linarith
  have hFR_le : F₀ + opNorm ΔB * R ≤ (cW / (cW - opNorm ΔB)) * F₀ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdiff_pos]
    have hmul := mul_le_mul_of_nonneg_left hR_bound (opNorm_nonneg ΔB)
    linarith
  have hS_end : frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j₀) t) ^ 2 :=
    (frobNorm_singDown_sub_sq_le le_rfl (S j₀ 0) (S j₀ 1)).trans
      (frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hS_cd)
  have hW_end := frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hW_cd
  have hV_end := frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hV_cd
  have hsq_final : (F₀ + opNorm ΔB * R) ^ 2 ≤ (cW / (cW - opNorm ΔB)) ^ 2 * F₀ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg hF₀_nn (mul_nonneg (opNorm_nonneg ΔB) hR_nn)) hFR_le 2
  rw [hF₀_sq] at hsq_final
  have h_sum : 2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      cW ^ 2 * frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
      (F₀ + opNorm ΔB * R) ^ 2 := by
    have h2S : 2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 ≤
        2 * ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (S j₀) t) ^ 2 := by linarith
    have hcW2 : cW ^ 2 * frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 ≤
        cW ^ 2 * ∫ t in (0 : ℝ)..1,
          frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 :=
      mul_le_mul_of_nonneg_left hW_end (sq_nonneg _)
    have hρV2 : rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
        rhoBlockMin S j₀ ^ 2 * ∫ t in (0 : ℝ)..1,
          frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 :=
      mul_le_mul_of_nonneg_left hV_end (sq_nonneg _)
    exact (add_le_add (add_le_add h2S hcW2) hρV2).trans (hint_mono.trans hint_rhs_le)
  exact h_sum.trans hsq_final

/-- **Local single-block rectangular combined singular-value and singular-subspace bound**
(Theorem 3.2, `c-3-14-2`): when `opNorm ΔB < rhoHatBlockMin S j₀`,
`2 ‖Sing^↓(S_{j₀}(1)) - Sing^↓(S_{j₀}(0))‖_F^2 + \hat{ρ}_{j₀,min}^2 ‖W_{j₀}(1) - W_{j₀}(0)‖_F^2 +
ρ_{j₀,min}^2 ‖V_{j₀}(1) - V_{j₀}(0)‖_F^2 ≤ (\hat{ρ}_{j₀,min} / (\hat{ρ}_{j₀,min} - ‖ΔB‖_2))^2 *
(‖ΔB V_{j₀}(0)‖_F^2 + ‖W_{j₀}(0)^H ΔB‖_F^2)`.
Note that the null-block gauge condition `(tallNullSlice hle (W t))ᴴ * ... = 0` is not required for
the single-block estimate. -/
theorem svd_single_block_combined_bound {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hle : ∑ j : Fin k, r j ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔB < rhoHatBlockMin S j₀) :
    2 * frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 *
        frobNorm (tallSlice hle (W 1) j₀ - tallSlice hle (W 0) j₀) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2 ≤
      (rhoHatBlockMin S j₀ / (rhoHatBlockMin S j₀ - opNorm ΔB)) ^ 2 *
        (frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 +
          frobNorm ((tallSlice hle (W 0) j₀)ᴴ * ΔB) ^ 2) := by
  refine svd_single_block_parametric_bound hle hW_ana hV_ana hS_ana j₀ hloc
    (rhoHatBlockMin_le_rhoBlockMin S j₀) fun t ht ↦ ?_
  have hbase := svd_single_block_deriv_lower_bound_aux hr hle hW_ana hV_ana hS_ana hW_unit hV_unit
    hdecomp hW_gauge hV_gauge j₀ t (cW := rhoHatBlock S j₀ t) (rhoHatBlock_nonneg S j₀ t)
    (fun i hij ↦ (min_le_left _ _).trans (rhoBlock_le_singGap S hij t))
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (rhoHatBlock_nonneg S j₀ t) (min_le_right _ _) 2) (sq_nonneg _))
  have hW_le : rhoHatBlockMin S j₀ ^ 2 ≤ rhoHatBlock S j₀ t ^ 2 :=
    pow_le_pow_left₀ (rhoHatBlockMin_nonneg S j₀) (rhoHatBlockMin_le_rhoHatBlock S j₀ ht) 2
  have hV_le : rhoBlockMin S j₀ ^ 2 ≤ rhoBlock S j₀ t ^ 2 :=
    pow_le_pow_left₀ (rhoBlockMin_nonneg S j₀) (rhoBlockMin_le_rhoBlock S j₀ ht) 2
  have hmono : 2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
      rhoHatBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
      rhoBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
      2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
      rhoHatBlock S j₀ t ^ 2 * frobNorm (matrixDeriv (fun s ↦ tallSlice hle (W s) j₀) t) ^ 2 +
      rhoBlock S j₀ t ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW_le (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right hV_le (sq_nonneg _))
  exact hmono.trans hbase

private theorem single_block_svd_rescale_algebra {ρ a e u v F2 : ℝ} (hρ : 0 < ρ) (hd : 0 < ρ - a)
    (hbase : 2 * e ^ 2 + ρ ^ 2 * u ^ 2 + ρ ^ 2 * v ^ 2 ≤ (ρ / (ρ - a)) ^ 2 * F2) :
    2 * (1 - a / ρ) ^ 2 * e ^ 2 + (ρ - a) ^ 2 * (u ^ 2 + v ^ 2) ≤ F2 := by
  have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg ((ρ - a) / ρ))
  have hc1 : ((ρ - a) / ρ) ^ 2 = (1 - a / ρ) ^ 2 := by congr 1; field_simp [hρ.ne']
  have hc2 : ((ρ - a) / ρ) ^ 2 * ρ ^ 2 = (ρ - a) ^ 2 := by field_simp [hρ.ne']
  have hc3 : ((ρ - a) / ρ) ^ 2 * (ρ / (ρ - a)) ^ 2 = 1 := by field_simp [hρ.ne', hd.ne']
  have hlhs : 2 * (1 - a / ρ) ^ 2 * e ^ 2 + (ρ - a) ^ 2 * (u ^ 2 + v ^ 2) =
      ((ρ - a) / ρ) ^ 2 * (2 * e ^ 2 + ρ ^ 2 * u ^ 2 + ρ ^ 2 * v ^ 2) := by
    rw [← hc1, ← hc2]; ring
  have hrhs : ((ρ - a) / ρ) ^ 2 * ((ρ / (ρ - a)) ^ 2 * F2) = F2 := by
    rw [← mul_assoc, hc3, one_mul]
  rw [hlhs, ← hrhs]
  exact hmul

/-- **Local single-block square combined singular-value and singular-subspace bound**
(Theorem 3.2, `c-3-14-3`): when `hm : ∑ j, r j = m` and `opNorm ΔB < rhoBlockMin S j₀`,
`2 * (1 - ‖ΔB‖_2 / ρ_{j₀,min})^2 ‖Sing^↓(S_{j₀}(1)) - Sing^↓(S_{j₀}(0))‖_F^2 +
(ρ_{j₀,min} - ‖ΔB‖_2)^2 (‖W_{j₀}(1) - W_{j₀}(0)‖_F^2 + ‖V_{j₀}(1) - V_{j₀}(0)‖_F^2) ≤
‖ΔB V_{j₀}(0)‖_F^2 + ‖W_{j₀}(0)^H ΔB‖_F^2`. -/
theorem svd_single_block_combined_bound_square {m k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j) (hm : ∑ j : Fin k, r j = m)
    {B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔB < rhoBlockMin S j₀) :
    2 * (1 - opNorm ΔB / rhoBlockMin S j₀) ^ 2 *
        frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      (rhoBlockMin S j₀ - opNorm ΔB) ^ 2 *
        (frobNorm (tallSlice hm.le (W 1) j₀ - tallSlice hm.le (W 0) j₀) ^ 2 +
          frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2) ≤
      frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 +
        frobNorm ((tallSlice hm.le (W 0) j₀)ᴴ * ΔB) ^ 2 := by
  have hnull_zero : ∀ {q : Type} [Fintype q] (X : Matrix (Fin (m - ∑ j : Fin k, r j)) q ℂ),
      frobNorm X = 0 := fun X ↦ by
    rw [frobNorm_eq_zero_iff]; ext a _; exact absurd a.2 (by omega)
  have hbase_param := svd_single_block_parametric_bound hm.le hW_ana hV_ana hS_ana j₀ hloc le_rfl
    fun t ht ↦ by
      have hbase := svd_single_block_deriv_lower_bound_aux hr hm.le hW_ana hV_ana hS_ana hW_unit
        hV_unit hdecomp hW_gauge hV_gauge j₀ t (cW := rhoBlock S j₀ t)
        (rhoBlock_nonneg S j₀ t) (fun i hij ↦ rhoBlock_le_singGap S hij t)
        (by rw [hnull_zero _, zero_pow two_ne_zero, mul_zero, mul_zero])
      have hρ_le : rhoBlockMin S j₀ ^ 2 ≤ rhoBlock S j₀ t ^ 2 :=
        pow_le_pow_left₀ (rhoBlockMin_nonneg S j₀) (rhoBlockMin_le_rhoBlock S j₀ ht) 2
      have hmono : 2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
          rhoBlockMin S j₀ ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ tallSlice hm.le (W s) j₀) t) ^ 2 +
          rhoBlockMin S j₀ ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 ≤
          2 * frobNorm (matrixDeriv (S j₀) t) ^ 2 +
          rhoBlock S j₀ t ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ tallSlice hm.le (W s) j₀) t) ^ 2 +
          rhoBlock S j₀ t ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (V s) j₀) t) ^ 2 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _))
      exact hmono.trans hbase
  have hρ_pos : 0 < rhoBlockMin S j₀ := lt_of_le_of_lt (opNorm_nonneg ΔB) hloc
  have hdiff_pos : 0 < rhoBlockMin S j₀ - opNorm ΔB := sub_pos.mpr hloc
  exact single_block_svd_rescale_algebra hρ_pos hdiff_pos hbase_param

/-- Cast-free square local single-block combined singular-value and singular-subspace bound directly
on `Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ` with `colSlice` on both `W` and `V`. -/
theorem svd_single_block_combined_bound_square_colSlice {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {B ΔB : Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {W V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * blockDiagMat (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge : ∀ j t, (colSlice (W t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔB < rhoBlockMin S j₀) :
    2 * (1 - opNorm ΔB / rhoBlockMin S j₀) ^ 2 *
        frobNorm (singDown (S j₀ 1) - singDown (S j₀ 0)) ^ 2 +
      (rhoBlockMin S j₀ - opNorm ΔB) ^ 2 *
        (frobNorm (colSlice (W 1) j₀ - colSlice (W 0) j₀) ^ 2 +
          frobNorm (colSlice (V 1) j₀ - colSlice (V 0) j₀) ^ 2) ≤
      frobNorm (ΔB * colSlice (V 0) j₀) ^ 2 + frobNorm ((colSlice (W 0) j₀)ᴴ * ΔB) ^ 2 := by
  have hpad : ∀ t : ℝ,
      tallBlockDiagPad (le_rfl : ∑ j : Fin k, r j ≤ ∑ j : Fin k, r j) (fun j ↦ S j t) =
        blockDiagMat (fun j ↦ S j t) := fun t ↦ by
    ext a b; simp [tallBlockDiagPad_def, tallDiagPad_apply, a.2]
  have hdecomp' : ∀ t : ℝ,
      B + (t : ℂ) • ΔB =
        W t * tallBlockDiagPad (le_rfl : ∑ j : Fin k, r j ≤ ∑ j : Fin k, r j)
          (fun j ↦ S j t) * (V t)ᴴ := fun t ↦ by rw [hpad, hdecomp t]
  simpa only [tallSlice_self] using
    svd_single_block_combined_bound_square hr rfl hW_ana hV_ana hS_ana hW_unit hV_unit hdecomp'
      (fun j t ↦ by simpa only [tallSlice_self] using hW_gauge j t) hV_gauge hloc

end Papers.arxiv_2509_10688
end
