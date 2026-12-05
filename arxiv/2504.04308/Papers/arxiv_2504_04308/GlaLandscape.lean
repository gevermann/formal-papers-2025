module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04308.GlaPrompt
public import Papers.arxiv_2504_04308.WpgdLandscape

import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Optimization Landscape of One-Layer GLA and Benefit of Gating

This module formalizes the population risk objectives, constrained WPGD attainment, repaired
task-correlation ordering properties, scalar and vector gating landscape equivalences, single-layer
linear attention optimal risk, and the quantitative benefit of gating over linear attention from
`sec/gla_landscape.tex` and `supp/supp_gla_optim.tex` of `arXiv:2504.04308v1`, under standard Lean
axioms.

## Main declarations

* `wpgdOptRiskOn`, `bddBelow_wpgdRisk_set`, `wpgdOptRiskOn_univ`, `wpgdOptRiskOn_mono`,
  `exists_min_scalarGateWeightSet`: constrained WPGD optimal risk and compact-slice global
  minimum attainment over `scalarGateWeightSet`.
* `glaScalarRisk`, `glaScalarOptRisk`, `glaVectorRisk`, `glaVectorOptRisk`, `linearAttRisk`,
  `linearAttOptRisk`, `linearAttDelimRisk`, `linearAttDelimOptRisk`: genuine expectation-of-square
  population risk objectives for scalar-gated GLA, vector-gated GLA, and linear attention, together
  with their exact WPGD risk reductions (`glaScalarRisk_eq_wpgdRisk`, `glaVectorRisk_eq_wpgdRisk`,
  `linearAttRisk_eq_wpgdRisk`, `linearAttDelimRisk_eq_wpgdRisk`,
  `linearAttDelimOptRisk_eq_linearAttOptRisk`).
* `IsTaskOrderAssum`, `taskCorrMat_eq_blockDiag`, `taskCorrVec_nonneg`, `taskCorrVec_mono`,
  `wpgdWeightOfGamma_eq_smul_taskCorrVec`: repaired task-correlation ordering assumption
  (`assum order`) and closed-form equal-block-size weighting identity.
* `thm_gla_optim_part1`, `thm_gla_optim_part2`, `thm_gla_optim`, `thm_gla_optim_vector`,
  `corol_att`, `corol_att_vs_gla`: main landscape equivalence theorems and isotropic linear
  attention comparisons (`thm:gla optim`, `thm:gla optim vector`, `corol:att`,
  `corol:att vs gla`).

## Source correspondence

* Section `Optimization landscape of GLA` (`sec/gla_landscape.tex`): `eqn:gla:risk`,
  `assum order`, `thm:gla optim` (`gla=wpgd W`, `gla=wpgd`), `thm:gla optim vector`, `corol:att`
  (`optim att risk`), and `corol:att vs gla`.
* Appendix `Loss landscape of 1-layer GLA` (`supp/supp_gla_optim.tex`): scalar gating proof
  (`app:proof gla optim`), vector gating proof (`app:gla optim vector`), and linear attention
  proof.

## Formalization Notes

* In `sec/gla_landscape.tex` (`assum order`), writing `E[θ_iᵀ θ_j] = 0` for `1 ≤ i ≤ j ≤ K`
  literally includes `i = j`, contradicting `θ_i ~ N(0, I_d)` (`E[θ_iᵀ θ_i] = d`), and omits
  nonnegativity `0 ≤ E[θ_iᵀ θ]` needed for `wpgdWeightOfGamma` to rescale into `[0, 1]^n` with
  nondecreasing coordinates (`IsTaskOrderAssum`).
-/

namespace Papers.arxiv_2504_04308

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators MatrixOrder

/-! ### 1. Constrained WPGD Optimal Risk and Compact-Slice Attainment -/

/-- Optimal sample-wise WPGD risk when the sample weight vector is constrained to `W`. -/
def wpgdOptRiskOn {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (W : Set (Fin n → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ P : Matrix (Fin d) (Fin d) ℝ, ∃ ω ∈ W, wpgdRisk S P ω = r}

/-- Defining formula for `wpgdOptRiskOn`. -/
theorem wpgdOptRiskOn_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (W : Set (Fin n → ℝ)) :
    wpgdOptRiskOn S W =
      sInf {r : ℝ | ∃ P : Matrix (Fin d) (Fin d) ℝ, ∃ ω ∈ W, wpgdRisk S P ω = r} := by rfl

/-- Nonnegativity of the population squared-error risk `wpgdRisk S P ω`. -/
theorem wpgdRisk_nonneg {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    0 ≤ wpgdRisk S P ω := by
  rw [wpgdRisk_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The set of constrained WPGD risks over any weight set `W` is bounded below by `0`. -/
theorem bddBelow_wpgdRisk_set {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (W : Set (Fin n → ℝ)) :
    BddBelow {r : ℝ | ∃ P : Matrix (Fin d) (Fin d) ℝ, ∃ ω ∈ W, wpgdRisk S P ω = r} :=
  ⟨0, by rintro _ ⟨P, ω, _, rfl⟩; exact wpgdRisk_nonneg S P ω⟩

/-- Unconstrained `wpgdOptRiskOn S Set.univ` agrees with `wpgdOptRisk S`. -/
@[simp]
theorem wpgdOptRiskOn_univ {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) :
    wpgdOptRiskOn S Set.univ = wpgdOptRisk S := by
  rw [wpgdOptRiskOn_def, wpgdOptRisk_def]
  congr 1; ext r; simp [Prod.exists]

/-- Larger weight constraint sets yield smaller or equal optimal WPGD risk. -/
theorem wpgdOptRiskOn_mono {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) {W₁ W₂ : Set (Fin n → ℝ)}
    (hsub : W₁ ⊆ W₂) (hne : W₁.Nonempty) :
    wpgdOptRiskOn S W₂ ≤ wpgdOptRiskOn S W₁ := by
  obtain ⟨ω₀, hω₀⟩ := hne
  exact csInf_le_csInf (bddBelow_wpgdRisk_set S W₂) ⟨wpgdRisk S 0 ω₀, 0, ω₀, hω₀, rfl⟩
    fun _ ⟨P, ω, hω, hr⟩ ↦ ⟨P, ω, hsub hω, hr⟩

private lemma wpgdOptRiskOn_le {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) {W : Set (Fin n → ℝ)}
    (P : Matrix (Fin d) (Fin d) ℝ) {ω : Fin n → ℝ} (hω : ω ∈ W) :
    wpgdOptRiskOn S W ≤ wpgdRisk S P ω :=
  csInf_le (bddBelow_wpgdRisk_set S W) ⟨P, ω, hω, rfl⟩

private lemma le_wpgdOptRiskOn {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) {W : Set (Fin n → ℝ)} (hne : W.Nonempty) {c : ℝ}
    (h : ∀ P : Matrix (Fin d) (Fin d) ℝ, ∀ ω ∈ W, c ≤ wpgdRisk S P ω) :
    c ≤ wpgdOptRiskOn S W := by
  obtain ⟨ω₀, hω₀⟩ := hne
  exact le_csInf ⟨wpgdRisk S 0 ω₀, 0, ω₀, hω₀, rfl⟩
    fun _ ⟨P, ω, hω, hr⟩ ↦ hr ▸ h P ω hω

private lemma continuous_wpgdRiskPoly_right {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ wpgdRiskPoly covX R r σ P u) := by
  have heq : (fun u : Fin n → ℝ ↦ wpgdRiskPoly covX R r σ P u) = fun u ↦
      (covX.trace + σ ^ 2) - 2 * (covX * covX * P).trace * (∑ i, u i * r i) +
        (covX.trace + σ ^ 2) * (∑ i, u i * u i) * (covX * Pᵀ * covX * P).trace +
        ((∑ i, u i * u i) + ∑ i, u i * ∑ j, R i j * u j) *
          (covX * covX * Pᵀ * covX * P).trace := by
    ext u; rw [wpgdRiskPoly_def]; simp [dotProduct, Matrix.mulVec]
  rw [heq]; fun_prop

private lemma blockAvgWeight_eq_self_of_blockConst {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) {ω : Fin n → ℝ}
    (hconst : ∀ i j : Fin n, taskOfSample taskLen hn i = taskOfSample taskLen hn j → ω i = ω j) :
    blockAvgWeight taskLen hn ω = ω := by
  ext i
  rw [blockAvgWeight_apply]
  have hsum : (∑ j ∈ Finset.univ.filter
      (fun j ↦ taskOfSample taskLen hn j = taskOfSample taskLen hn i), ω j) =
      (taskLen (taskOfSample taskLen hn i) : ℝ) * ω i := by
    rw [Finset.sum_congr rfl fun j hj ↦ hconst j i (Finset.mem_filter.mp hj).2,
      Finset.sum_const, card_filter_taskOfSample_eq, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (taskLen_taskOfSample_pos taskLen hn i).ne')]

private lemma rescale_mem_scalarGateWeightSet {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) (hn_pos : 0 < n) {v : Fin n → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hv_mono : Monotone v) (hv_ne : v ≠ 0)
    (hv_const : ∀ i j : Fin n, taskOfSample taskLen hn i = taskOfSample taskLen hn j → v i = v j) :
    let iLast : Fin n := ⟨n - 1, by omega⟩
    0 < v iLast ∧ (v iLast)⁻¹ • v ∈ scalarGateWeightSet taskLen hn ∧
      ((v iLast)⁻¹ • v) iLast = 1 := by
  intro iLast
  have hle_last : ∀ i : Fin n, v i ≤ v iLast := fun i ↦
    hv_mono (show i ≤ iLast by rw [Fin.le_def]; dsimp [iLast]; omega)
  have hm_pos : 0 < v iLast := by
    by_contra hnp
    apply hv_ne
    ext i; simp only [Pi.zero_apply]; linarith [hv_nn i, hle_last i]
  let u : Fin n → ℝ := (v iLast)⁻¹ • v
  have hu_mono : u ∈ monotoneWeightSet n := by
    rw [mem_monotoneWeightSet_iff]
    refine ⟨fun i ↦ ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) (hv_nn i), ?_⟩,
      fun i j hij ↦ mul_le_mul_of_nonneg_left (hv_mono hij) (inv_nonneg.mpr hm_pos.le)⟩
    calc (v iLast)⁻¹ * v i ≤ (v iLast)⁻¹ * v iLast :=
          mul_le_mul_of_nonneg_left (hle_last i) (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  have hu_avg : blockAvgWeight taskLen hn u = u :=
    blockAvgWeight_eq_self_of_blockConst taskLen hn fun i j hij ↦ by
      simp only [u, Pi.smul_apply, smul_eq_mul, hv_const i j hij]
  refine ⟨hm_pos, ?_, inv_mul_cancel₀ hm_pos.ne'⟩
  change u ∈ scalarGateWeightSet taskLen hn
  rw [← hu_avg]
  exact blockAvgWeight_mem_scalarGateWeightSet taskLen hn hu_mono

/-- Attainment of `wpgdOptRiskOn S (scalarGateWeightSet taskLen hn)` by a pair `(P₀, ω₀)` via
compactness of the unit-maximum slice of `scalarGateWeightSet` and hyperbolic scaling
invariance. -/
theorem exists_min_scalarGateWeightSet {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S)
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    ∃ P₀ : Matrix (Fin d) (Fin d) ℝ, ∃ ω₀ ∈ scalarGateWeightSet taskLen hn,
      wpgdRisk S P₀ ω₀ = wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) ∧
      ∀ P : Matrix (Fin d) (Fin d) ℝ, ∀ ω ∈ scalarGateWeightSet taskLen hn,
        wpgdRisk S P₀ ω₀ ≤ wpgdRisk S P ω := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  let covX := S.covX; let R := S.taskCorrMat; let r := S.taskCorrVec; let σ := S.noiseStd
  let M := covX.trace + σ ^ 2
  have hcov := hS.covX_posDef; have hR := hS.correlatedTask.taskCorrMat_posSemidef
  let S₁ : Set (Fin n → ℝ) :=
    scalarGateWeightSet taskLen hn ∩ ⋃ i : Fin n, {ω : Fin n → ℝ | ω i = 1}
  have hS₁_comp : IsCompact S₁ :=
    (isCompact_scalarGateWeightSet taskLen hn).inter_right
      (isClosed_iUnion_of_finite fun i ↦ isClosed_eq (continuous_apply i) continuous_const)
  have hS₁_ne : S₁.Nonempty := ⟨1, one_mem_scalarGateWeightSet taskLen hn,
    Set.mem_iUnion.mpr ⟨⟨0, hS.pos_n⟩, rfl⟩⟩
  let Rmat : (Fin n → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun u ↦
    (M * (u ⬝ᵥ u)) • (1 : Matrix (Fin d) (Fin d) ℝ) + (u ⬝ᵥ u + u ⬝ᵥ (R *ᵥ u)) • covX
  let Popt : (Fin n → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun u ↦ (u ⬝ᵥ r) • (Rmat u)⁻¹
  let Φ : (Fin n → ℝ) → ℝ := fun u ↦ wpgdRiskPoly covX R r σ (Popt u) u
  have hdot : ∀ {f g : (Fin n → ℝ) → Fin n → ℝ},
      Continuous f → Continuous g → Continuous (fun x ↦ f x ⬝ᵥ g x) := by
    intro f g hf hg
    change Continuous (fun x ↦ ∑ i, f x i * g x i); fun_prop
  have hmv : Continuous (fun u : Fin n → ℝ ↦ R *ᵥ u) := continuous_pi_iff.mpr fun i ↦ by
    change Continuous (fun u : Fin n → ℝ ↦ ∑ j, R i j * u j); fun_prop
  have hRmat_cont : Continuous Rmat :=
    ((continuous_const.mul (hdot continuous_id continuous_id)).smul continuous_const).add
      (((hdot continuous_id continuous_id).add (hdot continuous_id hmv)).smul continuous_const)
  have hpoly_cont := continuous_wpgdRiskPoly covX R r σ
  have hne_of_S₁ : ∀ {u : Fin n → ℝ}, u ∈ S₁ → u ≠ 0 := fun hu h0 ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu.2
    have : (0 : Fin n → ℝ) i = 1 := h0 ▸ hi
    norm_num at this
  have hΦ_cont : ContinuousOn Φ S₁ := fun u hu ↦ by
    have hu_ne := hne_of_S₁ hu
    have hinv : ContinuousAt (fun y : Fin n → ℝ ↦ (Rmat y)⁻¹) u :=
      ContinuousAt.matrix_inv hRmat_cont.continuousAt (posDef_R_omega hcov hR hu_ne).det_pos.ne'
    have hPopt : ContinuousAt Popt u :=
      (hdot continuous_id continuous_const).continuousAt.smul hinv
    have ht : ContinuousAt ((fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦
        wpgdRiskPoly covX R r σ p.1 p.2) ∘ fun y : Fin n → ℝ ↦ (Popt y, y)) u :=
      Filter.Tendsto.comp (hpoly_cont.continuousAt (x := (Popt u, u)))
        (hPopt.prodMk_nhds continuousAt_id)
    exact ht.continuousWithinAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) rfl
  obtain ⟨ω₀, hω₀_S₁, hω₀_min⟩ := hS₁_comp.exists_isMinOn hS₁_ne hΦ_cont
  have hω₀_ne := hne_of_S₁ hω₀_S₁
  have hle_all : ∀ P : Matrix (Fin d) (Fin d) ℝ, ∀ ω ∈ scalarGateWeightSet taskLen hn,
      wpgdRisk S (Popt ω₀) ω₀ ≤ wpgdRisk S P ω := by
    intro P ω hω
    rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRisk_eq_wpgdRiskPoly hS]
    by_cases hω0 : ω = 0
    · subst hω0; rw [wpgdRiskPoly_zero_right]
      have hval := wpgdRiskPoly_optP_val r hcov hR hω₀_ne (σ := σ)
      have htr_nn := trace_covX_sq_mul_posDef_nonneg hcov.posSemidef
        (posDef_R_omega hcov hR hω₀_ne (σ := σ)).inv.posSemidef
      have hsq_nn := mul_nonneg (sq_nonneg (ω₀ ⬝ᵥ r)) htr_nn
      dsimp only [Popt, Rmat, M] at hval ⊢; linarith
    · obtain ⟨hbnd, hmono⟩ := mem_monotoneWeightSet_iff.mp
        (scalarGateWeightSet_subset_monotoneWeightSet taskLen hn hω)
      obtain ⟨w, _, _, hw_eq⟩ := (mem_scalarGateWeightSet_iff taskLen hn).mp hω
      obtain ⟨hm_pos, hu_mem, hu_last⟩ := rescale_mem_scalarGateWeightSet taskLen hn hS.pos_n
        (fun i ↦ (hbnd i).1) hmono hω0 (fun i j hij ↦ by rw [hw_eq, blockExpand_apply,
          blockExpand_apply, hij])
      let m := ω ⟨n - 1, by have := hS.pos_n; omega⟩
      let u := m⁻¹ • ω
      have hu_S₁ : u ∈ S₁ := ⟨hu_mem, Set.mem_iUnion.mpr ⟨⟨n - 1, by have := hS.pos_n; omega⟩,
        hu_last⟩⟩
      have hu_ne := hne_of_S₁ hu_S₁
      have hscale : wpgdRiskPoly covX R r σ (m • P) u = wpgdRiskPoly covX R r σ P ω :=
        wpgdRiskPoly_smul_inv covX R r σ hm_pos.ne' P ω
      exact (hω₀_min hu_S₁).trans
        ((wpgdRiskPoly_optP_le r hcov hR (m • P) hu_ne (σ := σ)).1.trans_eq hscale)
  refine ⟨Popt ω₀, ω₀, hω₀_S₁.1, le_antisymm ?_ ?_, hle_all⟩
  · exact le_wpgdOptRiskOn S (scalarGateWeightSet_nonempty taskLen hn) hle_all
  · exact wpgdOptRiskOn_le S (Popt ω₀) hω₀_S₁.1

/-! ### 2. Genuine Population GLA and Linear Attention Risks -/

/-- Population squared-error risk of single-layer GLA with scalar context gating on `mtlPrompt`
(`eqn:gla:risk`). -/
def glaScalarRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (w_g : Fin p → ℝ) : ℝ :=
  ∫ a, (S.queryLabel a -
    glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix
      (contextScalarGate ϕ w_g)
      (mtlPrompt taskLen hn c₀ cDelim (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
      (Fin.last (n + K)) (Fin.castAdd p (Fin.last d))) ^ 2 ∂S.μ

/-- Defining formula for `glaScalarRisk`. -/
theorem glaScalarRisk_def {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (w_g : Fin p → ℝ) :
    glaScalarRisk S taskLen hn c₀ cDelim ϕ P_k P_q w_g =
      ∫ a, (S.queryLabel a -
        glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix
          (contextScalarGate ϕ w_g)
          (mtlPrompt taskLen hn c₀ cDelim (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
          (Fin.last (n + K)) (Fin.castAdd p (Fin.last d))) ^ 2 ∂S.μ := by rfl

/-- Optimal population risk `L_GLA*` over all `(P_k, P_q, w_g)` under scalar context gating. -/
def glaScalarOptRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × (Fin p → ℝ) ↦
    glaScalarRisk S taskLen hn c₀ cDelim ϕ q.1 q.2.1 q.2.2)

/-- Defining formula for `glaScalarOptRisk`. -/
theorem glaScalarOptRisk_def {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ) :
    glaScalarOptRisk S taskLen hn c₀ cDelim ϕ =
      sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × (Fin p → ℝ) ↦
        glaScalarRisk S taskLen hn c₀ cDelim ϕ q.1 q.2.1 q.2.2) := by rfl

/-- Exact reduction of `glaScalarRisk` to `wpgdRisk` with preconditioner `P_q * P_kᵀ` and
`contextScalarWeights`. -/
theorem glaScalarRisk_eq_wpgdRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (w_g : Fin p → ℝ) :
    glaScalarRisk S taskLen hn c₀ cDelim ϕ P_k P_q w_g =
      wpgdRisk S (P_q * P_kᵀ) (contextScalarWeights taskLen hn c₀ cDelim ϕ w_g) := by
  rw [glaScalarRisk_def, wpgdRisk_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [glaOutput_mtlPrompt_contextScalarGate, sampleWpgdPred_def]

/-- Population squared-error risk of single-layer GLA with vector context gating and linear
prediction head `h` on `mtlPrompt` (`thm:gla optim vector`). -/
def glaVectorRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u : Fin ((d + 1) + p) → ℝ)
    (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ) (h : Fin ((d + 1) + p) → ℝ) : ℝ :=
  ∫ a, (S.queryLabel a -
    h ⬝ᵥ glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) (extColLastMatrix u)
      (contextVectorGate ϕ W_g)
      (mtlPrompt taskLen hn c₀ cDelim (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
      (Fin.last (n + K))) ^ 2 ∂S.μ

/-- Defining formula for `glaVectorRisk`. -/
theorem glaVectorRisk_def {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u : Fin ((d + 1) + p) → ℝ)
    (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ) (h : Fin ((d + 1) + p) → ℝ) :
    glaVectorRisk S taskLen hn c₀ cDelim ϕ P_k P_q u W_g h =
      ∫ a, (S.queryLabel a -
        h ⬝ᵥ glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) (extColLastMatrix u)
          (contextVectorGate ϕ W_g)
          (mtlPrompt taskLen hn c₀ cDelim (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
          (Fin.last (n + K))) ^ 2 ∂S.μ := by rfl

/-- Optimal population risk `L_{GLA-v}*` over `(P_k, P_q, u, W_g, h)` under vector context
gating. -/
def glaVectorOptRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ×
      (Fin ((d + 1) + p) → ℝ) × Matrix (Fin ((d + 1) + p)) (Fin p) ℝ ×
      (Fin ((d + 1) + p) → ℝ) ↦
    glaVectorRisk S taskLen hn c₀ cDelim ϕ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

/-- Defining formula for `glaVectorOptRisk`. -/
theorem glaVectorOptRisk_def {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ) :
    glaVectorOptRisk S taskLen hn c₀ cDelim ϕ =
      sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ×
          (Fin ((d + 1) + p) → ℝ) × Matrix (Fin ((d + 1) + p)) (Fin p) ℝ ×
          (Fin ((d + 1) + p) → ℝ) ↦
        glaVectorRisk S taskLen hn c₀ cDelim ϕ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by rfl

/-- Exact reduction of `glaVectorRisk` to `wpgdRisk` with combined row-induced sample weights. -/
theorem glaVectorRisk_eq_wpgdRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u : Fin ((d + 1) + p) → ℝ)
    (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ) (h : Fin ((d + 1) + p) → ℝ) :
    glaVectorRisk S taskLen hn c₀ cDelim ϕ P_k P_q u W_g h =
      wpgdRisk S (P_q * P_kᵀ)
        (∑ r : Fin ((d + 1) + p),
          (h r * u r) • contextScalarWeights taskLen hn c₀ cDelim ϕ (W_g r)) := by
  rw [glaVectorRisk_def, wpgdRisk_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [glaOutput_mtlPrompt_contextVectorGate, sampleWpgdPred_def]

/-- Population squared-error risk of single-layer linear attention (all-ones gating `G ≡ 1`) on
`inputPrompt` (`corol:att`). -/
def linearAttRisk {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P_k P_q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ a, (S.queryLabel a -
    glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) unitLastMatrix (fun _ ↦ Matrix.of 1)
      (inputPrompt (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
      (Fin.last n) (Fin.last d)) ^ 2 ∂S.μ

/-- Defining formula for `linearAttRisk`. -/
theorem linearAttRisk_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P_k P_q : Matrix (Fin d) (Fin d) ℝ) :
    linearAttRisk S P_k P_q =
      ∫ a, (S.queryLabel a -
        glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) unitLastMatrix (fun _ ↦ Matrix.of 1)
          (inputPrompt (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
          (Fin.last n) (Fin.last d)) ^ 2 ∂S.μ := by rfl

/-- Optimal population risk `L_att*` of single-layer linear attention over `(P_k, P_q)`. -/
def linearAttOptRisk {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) : ℝ :=
  sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
    linearAttRisk S q.1 q.2)

/-- Defining formula for `linearAttOptRisk`. -/
theorem linearAttOptRisk_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) :
    linearAttOptRisk S =
      sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        linearAttRisk S q.1 q.2) := by rfl

/-- Population squared-error risk of single-layer linear attention (all-ones gating `G ≡ 1`) on
the multi-task delimiter prompt `mtlPrompt`. -/
def linearAttDelimRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ a, (S.queryLabel a -
    glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix
      (fun _ ↦ Matrix.of 1)
      (mtlPrompt taskLen hn c₀ cDelim (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
      (Fin.last (n + K)) (Fin.castAdd p (Fin.last d))) ^ 2 ∂S.μ

/-- Defining formula for `linearAttDelimRisk`. -/
theorem linearAttDelimRisk_def {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) :
    linearAttDelimRisk S taskLen hn c₀ cDelim P_k P_q =
      ∫ a, (S.queryLabel a -
        glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix
          (fun _ ↦ Matrix.of 1)
          (mtlPrompt taskLen hn c₀ cDelim (S.featureMatrix a) (S.labelVec a) (S.queryFeature a))
          (Fin.last (n + K)) (Fin.castAdd p (Fin.last d))) ^ 2 ∂S.μ := by rfl

/-- Optimal population risk of single-layer linear attention on `mtlPrompt` over `(P_k, P_q)`. -/
def linearAttDelimOptRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) : ℝ :=
  sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
    linearAttDelimRisk S taskLen hn c₀ cDelim q.1 q.2)

/-- Defining formula for `linearAttDelimOptRisk`. -/
theorem linearAttDelimOptRisk_def {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) :
    linearAttDelimOptRisk S taskLen hn c₀ cDelim =
      sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        linearAttDelimRisk S taskLen hn c₀ cDelim q.1 q.2) := by rfl

/-- Exact reduction of `linearAttRisk` to `wpgdRisk S (P_q * P_kᵀ) 1`. -/
theorem linearAttRisk_eq_wpgdRisk {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P_k P_q : Matrix (Fin d) (Fin d) ℝ) :
    linearAttRisk S P_k P_q = wpgdRisk S (P_q * P_kᵀ) 1 := by
  rw [linearAttRisk_def, wpgdRisk_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [gla_scalarGating_eq_sampleWpgd P_k P_q (fun _ ↦ Matrix.of 1)
    (S.featureMatrix a) (S.labelVec a) (S.queryFeature a) (fun _ ↦ 1) (fun _ _ ↦ rfl)]
  have h1 : (fun i : Fin n ↦ ∏ _k ∈ Finset.Ioc i.castSucc (Fin.last n), (1 : ℝ)) = 1 := by
    ext; simp
  rw [h1, sampleWpgdPred_def]

/-- Exact reduction of `linearAttDelimRisk` on `mtlPrompt` to `wpgdRisk S (P_q * P_kᵀ) 1`. -/
theorem linearAttDelimRisk_eq_wpgdRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) :
    linearAttDelimRisk S taskLen hn c₀ cDelim P_k P_q = wpgdRisk S (P_q * P_kᵀ) 1 := by
  rw [linearAttDelimRisk_def, wpgdRisk_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  have hg : (fun _ : Fin ((d + 1) + p) → ℝ ↦
      Matrix.of (1 : Fin ((d + 1) + p) → Fin ((d + 1) + p) → ℝ)) =
      fun z ↦ Matrix.of fun (_ _ : Fin ((d + 1) + p)) ↦ (fun _ ↦ (1 : ℝ)) z := rfl
  rw [hg, glaOutput_mtlPrompt_scalar]
  have h1 : (fun i : Fin n ↦
      ∏ _t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)), (1 : ℝ)) = 1 := by
    ext; simp
  rw [h1, sampleWpgdPred_def]

/-- Delimiter tokens do not alter the optimal risk of all-ones linear attention. -/
@[simp]
theorem linearAttDelimOptRisk_eq_linearAttOptRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) :
    linearAttDelimOptRisk S taskLen hn c₀ cDelim = linearAttOptRisk S := by
  rw [linearAttDelimOptRisk_def, linearAttOptRisk_def]
  congr 1; ext r; simp only [Set.mem_range]
  simp_rw [linearAttDelimRisk_eq_wpgdRisk, linearAttRisk_eq_wpgdRisk]

/-- Optimal linear attention risk equals `wpgdOptRiskOn S {1}`. -/
theorem linearAttOptRisk_eq_wpgdOptRiskOn {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) :
    linearAttOptRisk S = wpgdOptRiskOn S {1} := by
  rw [linearAttOptRisk_def, wpgdOptRiskOn_def]
  congr 1; ext r; simp only [Set.mem_range, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    exists_eq_left, Prod.exists, linearAttRisk_eq_wpgdRisk]
  exact ⟨fun ⟨P_k, P_q, hr⟩ ↦ ⟨P_q * P_kᵀ, hr⟩,
    fun ⟨P, hr⟩ ↦ ⟨1, P, by simpa [Matrix.transpose_one] using hr⟩⟩

/-! ### 3. Repaired Task-Correlation Order Assumption and Equal-Block Identities -/

/-- Repaired task-correlation ordering assumption (`assum order`): distinct task blocks are
uncorrelated (`E[θ_iᵀ θ_j] = 0`) and context-to-query correlations `E[θ_iᵀ θ]` are nonnegative
and monotonically nondecreasing across task blocks. -/
def IsTaskOrderAssum {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) : Prop :=
  (∀ i j : Fin n, taskOfSample taskLen hn i ≠ taskOfSample taskLen hn j →
    ∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ j.castSucc ω ∂S.μ = 0) ∧
  (∀ i : Fin n, 0 ≤ ∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) ∧
  (∀ i j : Fin n, taskOfSample taskLen hn i ≤ taskOfSample taskLen hn j →
    (∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) ≤
      ∫ ω, S.θ j.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ)

/-- Defining formula for `IsTaskOrderAssum`. -/
theorem isTaskOrderAssum_def {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    IsTaskOrderAssum S taskLen hn ↔
      (∀ i j : Fin n, taskOfSample taskLen hn i ≠ taskOfSample taskLen hn j →
        ∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ j.castSucc ω ∂S.μ = 0) ∧
      (∀ i : Fin n, 0 ≤ ∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) ∧
      (∀ i j : Fin n, taskOfSample taskLen hn i ≤ taskOfSample taskLen hn j →
        (∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) ≤
          ∫ ω, S.θ j.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) := by rfl

/-- Characterization of `IsTaskOrderAssum`. -/
@[simp]
theorem isTaskOrderAssum_iff {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    IsTaskOrderAssum S taskLen hn ↔
      (∀ i j : Fin n, taskOfSample taskLen hn i ≠ taskOfSample taskLen hn j →
        ∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ j.castSucc ω ∂S.μ = 0) ∧
      (∀ i : Fin n, 0 ≤ ∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) ∧
      (∀ i j : Fin n, taskOfSample taskLen hn i ≤ taskOfSample taskLen hn j →
        (∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) ≤
          ∫ ω, S.θ j.castSucc ω ⬝ᵥ S.θ (Fin.last n) ω ∂S.μ) := by rfl

/-- Under `IsCorrelatedTaskLaw`, `IsBlockMultitask`, and `IsTaskOrderAssum`, `S.taskCorrMat` is
block-diagonal with all-ones diagonal blocks. -/
theorem taskCorrMat_eq_blockDiag {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hOrd : IsTaskOrderAssum S taskLen hn) (i j : Fin n) :
    S.taskCorrMat i j =
      if taskOfSample taskLen hn i = taskOfSample taskLen hn j then 1 else 0 := by
  split_ifs with hij
  · exact hB.taskCorrMat_eq_one hC hij
  · rw [MultitaskSpace.taskCorrMat_apply, hC.taskCorrFull_eq, hOrd.1 i j hij, zero_div]

/-- Nonnegativity of `S.taskCorrVec` under `IsCorrelatedTaskLaw` and `IsTaskOrderAssum`. -/
theorem taskCorrVec_nonneg {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hC : IsCorrelatedTaskLaw S) (hOrd : IsTaskOrderAssum S taskLen hn) (i : Fin n) :
    0 ≤ S.taskCorrVec i := by
  rw [MultitaskSpace.taskCorrVec_apply, hC.taskCorrFull_eq]
  exact div_nonneg (hOrd.2.1 i) (Nat.cast_nonneg d)

/-- Monotonicity of `S.taskCorrVec` under `IsCorrelatedTaskLaw` and `IsTaskOrderAssum`. -/
theorem taskCorrVec_mono {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hC : IsCorrelatedTaskLaw S) (hOrd : IsTaskOrderAssum S taskLen hn) :
    Monotone S.taskCorrVec := fun i j hij ↦ by
  rw [MultitaskSpace.taskCorrVec_apply, MultitaskSpace.taskCorrVec_apply, hC.taskCorrFull_eq,
    hC.taskCorrFull_eq]
  exact div_le_div_of_nonneg_right (hOrd.2.2 i j (taskOfSample_mono taskLen hn hij))
    (Nat.cast_nonneg d)

/-- Positive total sample count `0 < n` with `∑ k, taskLen k = n` forces `0 < K`. -/
theorem pos_K_of_pos_n {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (hn_pos : 0 < n) : 0 < K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp at hn; omega
  · exact hK

/-- For equal block sizes `nBar`, `R * R = nBar • R`. -/
theorem taskCorrMat_mul_self_eq {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hOrd : IsTaskOrderAssum S taskLen hn) (heq : ∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂)
    (hK : 0 < K) :
    S.taskCorrMat * S.taskCorrMat = (taskLen ⟨0, hK⟩ : ℝ) • S.taskCorrMat := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    taskCorrMat_eq_blockDiag hC hB hOrd]
  split_ifs with hij
  · have hterm : ∀ m : Fin n,
        (if taskOfSample taskLen hn i = taskOfSample taskLen hn m then (1 : ℝ) else 0) *
          (if taskOfSample taskLen hn m = taskOfSample taskLen hn j then 1 else 0) =
        if taskOfSample taskLen hn m = taskOfSample taskLen hn i then 1 else 0 := fun m ↦ by
      by_cases hm : taskOfSample taskLen hn m = taskOfSample taskLen hn i
      · rw [hm]; simp [hij]
      · simp only [hm, Ne.symm hm, ↓reduceIte, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_boole, card_filter_taskOfSample_eq, heq _ ⟨0, hK⟩, mul_one]
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases hm : taskOfSample taskLen hn i = taskOfSample taskLen hn m
      · have hmj : taskOfSample taskLen hn m ≠ taskOfSample taskLen hn j :=
          fun h ↦ hij (hm.trans h)
        simp only [hm, hmj, ↓reduceIte, mul_zero]
      · simp only [hm, ↓reduceIte, zero_mul]

/-- For equal block sizes `nBar`, `R *ᵥ r = nBar • r`. -/
theorem taskCorrMat_mulVec_taskCorrVec_eq {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hOrd : IsTaskOrderAssum S taskLen hn) (heq : ∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂)
    (hK : 0 < K) :
    S.taskCorrMat *ᵥ S.taskCorrVec = (taskLen ⟨0, hK⟩ : ℝ) • S.taskCorrVec := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    taskCorrMat_eq_blockDiag hC hB hOrd]
  have hterm : ∀ m : Fin n,
      (if taskOfSample taskLen hn i = taskOfSample taskLen hn m then (1 : ℝ) else 0) *
        S.taskCorrVec m =
      if taskOfSample taskLen hn m = taskOfSample taskLen hn i then S.taskCorrVec i else 0 :=
    fun m ↦ by
      by_cases hm : taskOfSample taskLen hn m = taskOfSample taskLen hn i
      · rw [hB.taskCorrVec_eq hC hm, hm]; simp
      · simp only [hm, Ne.symm hm, ↓reduceIte, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter]
  rw [Finset.sum_const, card_filter_taskOfSample_eq, heq _ ⟨0, hK⟩, nsmul_eq_mul]

/-- Closed-form matrix inverse `(c • R + 1)⁻¹ = 1 - (c / (c * nBar + 1)) • R` for `0 ≤ c` under
equal block sizes. -/
theorem inv_smul_taskCorrMat_add_one {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hOrd : IsTaskOrderAssum S taskLen hn) (heq : ∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂)
    (hK : 0 < K) {c : ℝ} (hc : 0 ≤ c) :
    let nBar : ℝ := taskLen ⟨0, hK⟩
    (c • S.taskCorrMat + 1)⁻¹ = 1 - (c / (c * nBar + 1)) • S.taskCorrMat := by
  intro nBar
  have hden : 0 < c * nBar + 1 := by
    have : 0 ≤ nBar := Nat.cast_nonneg _
    nlinarith
  apply Matrix.inv_eq_right_inv
  let α := c / (c * nBar + 1)
  have hcoeff : c - (c * α) * nBar - α = 0 := by
    dsimp only [α]; field_simp [hden.ne']; ring
  calc
    (c • S.taskCorrMat + 1) * (1 - α • S.taskCorrMat)
        = 1 + (c • S.taskCorrMat - (c * α) • (S.taskCorrMat * S.taskCorrMat) -
            α • S.taskCorrMat) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          module
    _ = 1 + (c - (c * α) * nBar - α) • S.taskCorrMat := by
          rw [taskCorrMat_mul_self_eq hC hB hOrd heq hK, smul_smul, ← sub_smul, ← sub_smul]
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- Closed-form equal-block-size weighting vector
`wpgdWeightOfGamma S γ = (1 / (h2Mat S.covX S.noiseStd γ * nBar + 1)) • S.taskCorrVec` for
`0 ≤ γ`. -/
theorem wpgdWeightOfGamma_eq_smul_taskCorrVec {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hOrd : IsTaskOrderAssum S taskLen hn) (heq : ∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let hK := pos_K_of_pos_n taskLen hn hS.pos_n
    let nBar : ℝ := taskLen ⟨0, hK⟩
    wpgdWeightOfGamma S γ =
      (1 / (h2Mat S.covX S.noiseStd γ * nBar + 1)) • S.taskCorrVec := by
  intro hK nBar
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  let c := h2Mat S.covX S.noiseStd γ
  have hc_pos : 0 < c := h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg hγ
  have hden : 0 < c * nBar + 1 := by
    have : 0 ≤ nBar := Nat.cast_nonneg _
    nlinarith
  rw [wpgdWeightOfGamma_def,
    inv_smul_taskCorrMat_add_one hS.correlatedTask hB hOrd heq hK hc_pos.le,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    taskCorrMat_mulVec_taskCorrVec_eq hS.correlatedTask hB hOrd heq hK, smul_smul]
  have h1 : (1 : ℝ) - c / (c * nBar + 1) * nBar = 1 / (c * nBar + 1) := by
    field_simp [hden.ne']; ring
  rw [← h1, sub_smul, one_smul]

/-! ### 4. Main GLA Landscape Theorems and Linear Attention Corollaries -/

/-- Block-averaging reduction (`app:proof gla optim` Step 2): minimizing `wpgdRisk` over
`monotoneWeightSet n` equals minimizing over `scalarGateWeightSet taskLen hn`. -/
theorem wpgdOptRiskOn_monotoneWeightSet_eq {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn) :
    wpgdOptRiskOn S (monotoneWeightSet n) =
      wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) := by
  have hsub := scalarGateWeightSet_subset_monotoneWeightSet taskLen hn
  have hne := scalarGateWeightSet_nonempty taskLen hn
  refine le_antisymm (wpgdOptRiskOn_mono S hsub hne) ?_
  refine le_wpgdOptRiskOn S (hne.mono hsub) fun P ω hω ↦ ?_
  calc
    wpgdOptRiskOn S (scalarGateWeightSet taskLen hn)
        ≤ wpgdRisk S P (blockAvgWeight taskLen hn ω) :=
          wpgdOptRiskOn_le S P (blockAvgWeight_mem_scalarGateWeightSet taskLen hn hω)
    _ ≤ wpgdRisk S P ω := by
          rw [blockAvgWeight_def]; exact wpgdRisk_blockAvgWeight_le hS hB P ω

/-- Scalar-gating landscape equivalence (`thm:gla optim` first claim, `gla=wpgd W`): under
`IsMultitaskLaw`, `IsBlockMultitask`, and `IsDelimiterGateAssum`, scalar-gated GLA achieves the
constrained WPGD optimal risk over `scalarGateWeightSet` (and `monotoneWeightSet`), with exact
parameter attainment whenever `0` and `1` lie in `Set.range ϕ`. -/
theorem thm_gla_optim_part1 {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hGate : IsDelimiterGateAssum c₀ cDelim ϕ) :
    glaScalarOptRisk S taskLen hn c₀ cDelim ϕ =
        wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) ∧
      wpgdOptRiskOn S (monotoneWeightSet n) =
        wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) ∧
      (∃ P₀ : Matrix (Fin d) (Fin d) ℝ, ∃ ω₀ ∈ scalarGateWeightSet taskLen hn,
        wpgdRisk S P₀ ω₀ = glaScalarOptRisk S taskLen hn c₀ cDelim ϕ) ∧
      ((0 : ℝ) ∈ Set.range ϕ → (1 : ℝ) ∈ Set.range ϕ →
        ∃ (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (w_g : Fin p → ℝ),
          glaScalarRisk S taskLen hn c₀ cDelim ϕ P_k P_q w_g =
            wpgdOptRiskOn S (scalarGateWeightSet taskLen hn)) := by
  have hstep2 := wpgdOptRiskOn_monotoneWeightSet_eq (taskLen := taskLen) (hn := hn) hS hB
  obtain ⟨P₀, ω₀, hω₀, hmin₀, _⟩ := exists_min_scalarGateWeightSet hS taskLen hn
  have hbdd_gla : BddBelow (Set.range fun q :
      Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × (Fin p → ℝ) ↦
      glaScalarRisk S taskLen hn c₀ cDelim ϕ q.1 q.2.1 q.2.2) :=
    ⟨0, by
      rintro _ ⟨q, rfl⟩; dsimp only; rw [glaScalarRisk_eq_wpgdRisk]; exact wpgdRisk_nonneg S _ _⟩
  have hge : wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) ≤
      glaScalarOptRisk S taskLen hn c₀ cDelim ϕ := by
    rw [← hstep2, glaScalarOptRisk_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨P_k, P_q, w_g⟩, rfl⟩
    dsimp only
    rw [glaScalarRisk_eq_wpgdRisk]
    exact wpgdOptRiskOn_le S (P_q * P_kᵀ)
      (contextScalarWeights_mem_monotoneWeightSet taskLen hn c₀ cDelim hGate.mem_Icc w_g)
  have hle : glaScalarOptRisk S taskLen hn c₀ cDelim ϕ ≤
      wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) := by
    rw [← hmin₀]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let f : (Fin n → ℝ) → ℝ :=
      fun u ↦ wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P₀ u
    have hf_cont : Continuous f :=
      continuous_wpgdRiskPoly_right S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P₀
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := ω₀)) ε hε
    obtain ⟨w_g, hw_g⟩ := exists_contextScalarWeights_approx taskLen hn hGate hω₀ hδ
    have hdist : dist (contextScalarWeights taskLen hn c₀ cDelim ϕ w_g) ω₀ < δ :=
      (dist_pi_lt_iff hδ).mpr fun i ↦ by simpa [Real.dist_eq] using hw_g i
    have herr : f (contextScalarWeights taskLen hn c₀ cDelim ϕ w_g) < f ω₀ + ε := by
      have h1 := hball hdist
      rw [Real.dist_eq, abs_lt] at h1; linarith
    have hgla_le : glaScalarOptRisk S taskLen hn c₀ cDelim ϕ ≤
        glaScalarRisk S taskLen hn c₀ cDelim ϕ 1 P₀ w_g :=
      csInf_le hbdd_gla ⟨(1, P₀, w_g), rfl⟩
    have hgla_val : glaScalarRisk S taskLen hn c₀ cDelim ϕ 1 P₀ w_g =
        f (contextScalarWeights taskLen hn c₀ cDelim ϕ w_g) := by
      rw [glaScalarRisk_eq_wpgdRisk, Matrix.transpose_one, Matrix.mul_one,
        wpgdRisk_eq_wpgdRiskPoly hS]
    have hω₀_val : wpgdRisk S P₀ ω₀ = f ω₀ := wpgdRisk_eq_wpgdRiskPoly hS P₀ ω₀
    linarith
  have heq_opt : glaScalarOptRisk S taskLen hn c₀ cDelim ϕ =
      wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) := le_antisymm hle hge
  refine ⟨heq_opt, hstep2, ⟨P₀, ω₀, hω₀, hmin₀.trans heq_opt.symm⟩, fun h0 h1 ↦ ?_⟩
  obtain ⟨w_g, hw_g⟩ := exists_contextScalarWeights_eq taskLen hn hGate h0 h1 hω₀
  refine ⟨1, P₀, w_g, ?_⟩
  rw [glaScalarRisk_eq_wpgdRisk, Matrix.transpose_one, Matrix.mul_one, hw_g, hmin₀]

/-- Under `IsTaskOrderAssum` and equal task block sizes, `scalarGateWeightSet` contains a global
minimizer of `wpgdRisk`, so `wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) = wpgdOptRisk S`. -/
theorem wpgdOptRiskOn_scalarGateWeightSet_eq_wpgdOptRisk {K n d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {S : MultitaskSpace n d Ω}
    {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hOrd : IsTaskOrderAssum S taskLen hn) (heq : ∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂) :
    wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) = wpgdOptRisk S := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨P₀, ω₀, hmin₀⟩ := exists_isWpgdGlobalMin hS
    rw [wpgdOptRisk_eq_of_isWpgdGlobalMin hmin₀]
    by_cases hr : S.taskCorrVec = 0
    · calc
        wpgdOptRiskOn S (scalarGateWeightSet taskLen hn)
            ≤ wpgdRisk S 0 0 := wpgdOptRiskOn_le S 0 (zero_mem_scalarGateWeightSet taskLen hn)
        _ ≤ wpgdRisk S P₀ ω₀ := by
              rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRisk_eq_wpgdRiskPoly hS,
                wpgdRiskPoly_zero_left, wpgdRiskPoly_def, hr, dotProduct_zero, mul_zero, sub_zero]
              have hM : 0 ≤ S.covX.trace + S.noiseStd ^ 2 := by
                linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
              have hww : 0 ≤ ω₀ ⬝ᵥ ω₀ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
              have hwRw : 0 ≤ ω₀ ⬝ᵥ (S.taskCorrMat *ᵥ ω₀) := by
                simpa [star_trivial] using
                  hS.correlatedTask.taskCorrMat_posSemidef.dotProduct_mulVec_nonneg ω₀
              have ht1 := trace_covX_mul_transpose_mul_covX_mul_nonneg
                hS.covX_posDef.posSemidef P₀
              have ht2 := trace_covX_sq_mul_transpose_mul_covX_mul_nonneg
                hS.covX_posDef.posSemidef P₀
              linarith [mul_nonneg (mul_nonneg hM hww) ht1, mul_nonneg (add_nonneg hww hwRw) ht2]
    · have hlt_M : wpgdRisk S P₀ ω₀ < S.covX.trace + S.noiseStd ^ 2 := by
        let R_r := ((S.covX.trace + S.noiseStd ^ 2) * (S.taskCorrVec ⬝ᵥ S.taskCorrVec)) •
            (1 : Matrix (Fin d) (Fin d) ℝ) +
          (S.taskCorrVec ⬝ᵥ S.taskCorrVec +
            S.taskCorrVec ⬝ᵥ (S.taskCorrMat *ᵥ S.taskCorrVec)) • S.covX
        let P_r := (S.taskCorrVec ⬝ᵥ S.taskCorrVec) • R_r⁻¹
        have hval := wpgdRiskPoly_optP_val S.taskCorrVec hS.covX_posDef
          hS.correlatedTask.taskCorrMat_posSemidef hr (σ := S.noiseStd)
        have hrr_pos : 0 < S.taskCorrVec ⬝ᵥ S.taskCorrVec :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
            fun h ↦ hr (dotProduct_self_eq_zero.mp h.symm)
        have htr_pos := trace_covX_sq_mul_posDef_pos hS.covX_posDef
          (posDef_R_omega hS.covX_posDef hS.correlatedTask.taskCorrMat_posSemidef hr
            (σ := S.noiseStd)).inv
        have hle := hmin₀ P_r S.taskCorrVec
        rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRisk_eq_wpgdRiskPoly hS] at hle
        rw [wpgdRisk_eq_wpgdRiskPoly hS]
        dsimp only [P_r, R_r] at hle hval
        linarith [mul_pos (sq_pos_of_pos hrr_pos) htr_pos]
      have hP₀_ne : P₀ ≠ 0 := fun h0 ↦
        lt_irrefl _ (by rwa [h0, wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_zero_left] at hlt_M)
      have hω₀_ne : ω₀ ≠ 0 := fun h0 ↦
        lt_irrefl _ (by rwa [h0, wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_zero_right] at hlt_M)
      obtain ⟨γ, hγ1, _, α, β, _, _, hω₀_eq⟩ :=
        (isWpgdStationary_nonzero_iff hS hr P₀ ω₀).mp
          ⟨⟨hP₀_ne, hω₀_ne⟩, hmin₀.isWpgdStationary hS⟩
      have hβ_ne : β ≠ 0 := fun h0 ↦ hω₀_ne (by rw [h0, zero_smul] at hω₀_eq; exact hω₀_eq)
      have hγ0 : 0 ≤ γ := zero_le_one.trans hγ1
      have hK := pos_K_of_pos_n taskLen hn hS.pos_n
      let nBar : ℝ := taskLen ⟨0, hK⟩
      let κ := 1 / (h2Mat S.covX S.noiseStd γ * nBar + 1)
      have hκ_pos : 0 < κ := by
        have hc := h2Mat_pos hS.covX_posDef hS.noiseStd_nonneg hγ0
        have hnB : 0 ≤ nBar := Nat.cast_nonneg _
        exact div_pos one_pos (by nlinarith)
      have hωγ := wpgdWeightOfGamma_eq_smul_taskCorrVec hS hB hOrd heq hγ0
      dsimp only at hωγ
      have hω₀_r : ω₀ = (β * κ) • S.taskCorrVec := by rw [hω₀_eq, hωγ, smul_smul]
      obtain ⟨hrmax_pos, hω_tilde_mem, _⟩ := rescale_mem_scalarGateWeightSet taskLen hn hS.pos_n
        (taskCorrVec_nonneg hS.correlatedTask hOrd) (taskCorrVec_mono hS.correlatedTask hOrd) hr
        (fun _ _ hij ↦ hB.taskCorrVec_eq hS.correlatedTask hij)
      let rmax := S.taskCorrVec ⟨n - 1, by have := hS.pos_n; omega⟩
      let ω_tilde := rmax⁻¹ • S.taskCorrVec
      let s := (β * κ) * rmax
      have hs_ne : s ≠ 0 := mul_ne_zero (mul_ne_zero hβ_ne hκ_pos.ne') hrmax_pos.ne'
      have hω_tilde_eq : ω_tilde = s⁻¹ • ω₀ := by
        rw [hω₀_r, smul_smul]; dsimp only [ω_tilde, s]
        congr 1; field_simp [hβ_ne, hκ_pos.ne', hrmax_pos.ne']
      calc
        wpgdOptRiskOn S (scalarGateWeightSet taskLen hn)
            ≤ wpgdRisk S (s • P₀) ω_tilde := wpgdOptRiskOn_le S (s • P₀) hω_tilde_mem
        _ = wpgdRisk S P₀ ω₀ := by
              rw [hω_tilde_eq, wpgdRisk_eq_wpgdRiskPoly hS, wpgdRisk_eq_wpgdRiskPoly hS,
                wpgdRiskPoly_smul_inv _ _ _ _ hs_ne]
  · rw [← wpgdOptRiskOn_univ]
    exact wpgdOptRiskOn_mono S (Set.subset_univ _) (scalarGateWeightSet_nonempty taskLen hn)

/-- Scalar-gating global optimality under task-order and equal-block assumptions
(`thm:gla optim` second claim, `gla=wpgd`). -/
theorem thm_gla_optim_part2 {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hGate : IsDelimiterGateAssum c₀ cDelim ϕ)
    (hOrd : IsTaskOrderAssum S taskLen hn) (heq : ∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂) :
    wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) = wpgdOptRisk S ∧
      glaScalarOptRisk S taskLen hn c₀ cDelim ϕ = wpgdOptRisk S := by
  have hw := wpgdOptRiskOn_scalarGateWeightSet_eq_wpgdOptRisk hS hB hOrd heq
  exact ⟨hw, (thm_gla_optim_part1 hS hB hGate).1.trans hw⟩

/-- Complete scalar-gating landscape theorem (`thm:gla optim`, combining `gla=wpgd W` and
`gla=wpgd`). -/
theorem thm_gla_optim {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hGate : IsDelimiterGateAssum c₀ cDelim ϕ) :
    glaScalarOptRisk S taskLen hn c₀ cDelim ϕ =
        wpgdOptRiskOn S (scalarGateWeightSet taskLen hn) ∧
      (IsTaskOrderAssum S taskLen hn → (∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂) →
        glaScalarOptRisk S taskLen hn c₀ cDelim ϕ = wpgdOptRisk S) :=
  ⟨(thm_gla_optim_part1 hS hB hGate).1,
    fun hOrd heq ↦ (thm_gla_optim_part2 hS hB hGate hOrd heq).2⟩

/-- Unconstrained block-constant sample weights achieve the full optimal WPGD risk under
`IsMultitaskLaw` and `IsBlockMultitask` (`app:gla optim vector`). -/
theorem wpgdOptRiskOn_blockConstWeightSet_eq {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn) :
    wpgdOptRiskOn S (blockConstWeightSet taskLen hn) = wpgdOptRisk S := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P₀, ω₀, hmin₀⟩ := exists_isWpgdGlobalMin hS
    rw [wpgdOptRisk_eq_of_isWpgdGlobalMin hmin₀]
    calc
      wpgdOptRiskOn S (blockConstWeightSet taskLen hn)
          ≤ wpgdRisk S P₀ (blockAvgWeight taskLen hn ω₀) :=
            wpgdOptRiskOn_le S P₀ (blockAvgWeight_mem_blockConstWeightSet taskLen hn ω₀)
      _ ≤ wpgdRisk S P₀ ω₀ := by
            rw [blockAvgWeight_def]; exact wpgdRisk_blockAvgWeight_le hS hB P₀ ω₀
  · rw [← wpgdOptRiskOn_univ]
    exact wpgdOptRiskOn_mono S (Set.subset_univ _)
      ⟨0, scalarGateWeightSet_subset_blockConstWeightSet taskLen hn
        (zero_mem_scalarGateWeightSet taskLen hn)⟩

private def stepTaskVec {K : ℕ} (k m : Fin K) : ℝ :=
  if k ≤ m then 1 else 0

private lemma blockExpand_stepTaskVec_mem {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) (k : Fin K) :
    blockExpand taskLen hn (stepTaskVec k) ∈ scalarGateWeightSet taskLen hn := by
  rw [mem_scalarGateWeightSet_iff]
  refine ⟨stepTaskVec k, fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_, rfl⟩
  · dsimp only [stepTaskVec]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  · dsimp only [stepTaskVec]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans h1 hm) h2
    · norm_num
    · exact le_rfl

private def stepDiffCoeff {K : ℕ} (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  if hk : k.val = 0 then w k else w k - w ⟨k.val - 1, by have := k.isLt; omega⟩

private lemma sum_Iic_stepDiffCoeff {K : ℕ} (w : Fin K → ℝ) :
    ∀ (r : ℕ) (m : Fin K), m.val = r → ∑ k ∈ Finset.Iic m, stepDiffCoeff w k = w m
  | 0, m, hm => by
    have hIic : Finset.Iic m = {m} := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
    rw [hIic, Finset.sum_singleton, stepDiffCoeff]; simp [hm]
  | r + 1, m, hm => by
    let m' : Fin K := ⟨r, by have := m.isLt; omega⟩
    have hIic : Finset.Iic m = insert m (Finset.Iic m') := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, m']; omega
    have hnot : m ∉ Finset.Iic m' := by simp [Fin.le_def, m', hm]
    rw [hIic, Finset.sum_insert hnot, sum_Iic_stepDiffCoeff w r m' rfl, stepDiffCoeff]
    have hne : m.val ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    have heq : (⟨m.val - 1, by have := m.isLt; omega⟩ : Fin K) = m' := by
      ext; dsimp [m']; omega
    rw [heq]; ring

private lemma sum_stepDiffCoeff_smul_step {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) (w : Fin K → ℝ) :
    ∑ k : Fin K, stepDiffCoeff w k • blockExpand taskLen hn (stepTaskVec k) =
      blockExpand taskLen hn w := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockExpand_apply, stepTaskVec,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : Fin K ↦ k ≤ taskOfSample taskLen hn i) =
      Finset.Iic (taskOfSample taskLen hn i) := by ext; simp
  rw [hfilt]
  exact sum_Iic_stepDiffCoeff w _ (taskOfSample taskLen hn i) rfl

private lemma sum_ext_channels_eq {K D n : ℕ} (hKD : K < D) (w : Fin K → ℝ)
    (V : Fin K → Fin n → ℝ) :
    let u : Fin D → ℝ := fun a ↦ if a.val < K then 1 else 0
    let h : Fin D → ℝ := fun a ↦ if ha : a.val < K then stepDiffCoeff w ⟨a.val, ha⟩ else 0
    let Vext : Fin D → Fin n → ℝ := fun a ↦ if ha : a.val < K then V ⟨a.val, ha⟩ else 0
    ∑ a : Fin D, (h a * u a) • Vext a = ∑ k : Fin K, stepDiffCoeff w k • V k := by
  intro u h Vext
  let emb : Fin K ↪ Fin D :=
    ⟨fun k ↦ ⟨k.val, lt_trans k.isLt hKD⟩, fun _ _ heq ↦ Fin.ext (by simpa using heq)⟩
  have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin D)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (emb k).val < K := k.isLt
    simp only [u, h, Vext, hk, ↓reduceIte, ↓reduceDIte, mul_one]
    have hemb : (⟨(emb k).val, hk⟩ : Fin K) = k := by ext; rfl
    rw [hemb]
  · intro a _ ha_not
    have hge : ¬ a.val < K := fun hlt ↦
      ha_not (Finset.mem_map.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [u, hge]

/-- Vector-gating landscape theorem (`thm:gla optim vector`): under `IsMultitaskLaw`,
`IsBlockMultitask`, and `IsDelimiterGateAssum` alone (without `IsTaskOrderAssum` or equal block
sizes), vector-gated GLA achieves the unconstrained optimal WPGD risk `wpgdOptRisk S`, with exact
parameter attainment whenever `0` and `1` lie in `Set.range ϕ`. -/
theorem thm_gla_optim_vector {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hGate : IsDelimiterGateAssum c₀ cDelim ϕ) :
    glaVectorOptRisk S taskLen hn c₀ cDelim ϕ = wpgdOptRisk S ∧
      ((0 : ℝ) ∈ Set.range ϕ → (1 : ℝ) ∈ Set.range ϕ →
        ∃ (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u : Fin ((d + 1) + p) → ℝ)
          (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ) (h : Fin ((d + 1) + p) → ℝ),
          glaVectorRisk S taskLen hn c₀ cDelim ϕ P_k P_q u W_g h = wpgdOptRisk S) := by
  let D := (d + 1) + p
  have hKD : K < D := hGate.card_lt (d := d)
  obtain ⟨P₀, ω₀, hmin₀⟩ := exists_isWpgdGlobalMin hS
  let w : Fin K → ℝ := blockAvgVec taskLen hn ω₀
  let ω_blk : Fin n → ℝ := blockExpand taskLen hn w
  have hblk_opt : wpgdRisk S P₀ ω_blk = wpgdOptRisk S := by
    rw [wpgdOptRisk_eq_of_isWpgdGlobalMin hmin₀]
    exact le_antisymm (wpgdRisk_blockAvgWeight_le hS hB P₀ ω₀) (hmin₀ P₀ ω_blk)
  let u : Fin D → ℝ := fun a ↦ if a.val < K then 1 else 0
  let h : Fin D → ℝ := fun a ↦ if ha : a.val < K then stepDiffCoeff w ⟨a.val, ha⟩ else 0
  let V₀ : Fin K → Fin n → ℝ := fun k ↦ blockExpand taskLen hn (stepTaskVec k)
  have hV₀_sum : ∑ k : Fin K, stepDiffCoeff w k • V₀ k = ω_blk :=
    sum_stepDiffCoeff_smul_step taskLen hn w
  have hbdd_vec : BddBelow (Set.range fun q : Matrix (Fin d) (Fin d) ℝ ×
      Matrix (Fin d) (Fin d) ℝ × (Fin D → ℝ) × Matrix (Fin D) (Fin p) ℝ × (Fin D → ℝ) ↦
      glaVectorRisk S taskLen hn c₀ cDelim ϕ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    ⟨0, by
      rintro _ ⟨q, rfl⟩; dsimp only; rw [glaVectorRisk_eq_wpgdRisk]; exact wpgdRisk_nonneg S _ _⟩
  have hge : wpgdOptRisk S ≤ glaVectorOptRisk S taskLen hn c₀ cDelim ϕ := by
    rw [glaVectorOptRisk_def, wpgdOptRisk_eq_of_isWpgdGlobalMin hmin₀]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨P_k, P_q, u', W_g', h'⟩, rfl⟩
    dsimp only
    rw [glaVectorRisk_eq_wpgdRisk]
    exact hmin₀ _ _
  have hle : glaVectorOptRisk S taskLen hn c₀ cDelim ϕ ≤ wpgdOptRisk S := by
    rw [← hblk_opt]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let f : (Fin n → ℝ) → ℝ :=
      fun v ↦ wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P₀ v
    have hf_cont : Continuous f :=
      continuous_wpgdRiskPoly_right S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P₀
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := ω_blk)) ε hε
    let δk : Fin K → ℝ := fun k ↦ δ / (((K : ℝ) + 1) * (|stepDiffCoeff w k| + 1))
    have hδk_pos : ∀ k : Fin K, 0 < δk k := fun k ↦ by
      have : 0 < |stepDiffCoeff w k| + 1 := by linarith [abs_nonneg (stepDiffCoeff w k)]
      exact div_pos hδ (mul_pos (by positivity) this)
    have hex : ∀ k : Fin K, ∃ wg : Fin p → ℝ,
        ∀ i : Fin n, |contextScalarWeights taskLen hn c₀ cDelim ϕ wg i - V₀ k i| < δk k :=
      fun k ↦ exists_contextScalarWeights_approx taskLen hn hGate
        (blockExpand_stepTaskVec_mem taskLen hn k) (hδk_pos k)
    let wRow : Fin K → Fin p → ℝ := fun k ↦ (hex k).choose
    let W_g : Matrix (Fin D) (Fin p) ℝ :=
      Matrix.of fun a ↦ if ha : a.val < K then wRow ⟨a.val, ha⟩ else 0
    let V : Fin K → Fin n → ℝ := fun k ↦ contextScalarWeights taskLen hn c₀ cDelim ϕ (wRow k)
    let ω_approx : Fin n → ℝ := ∑ k : Fin K, stepDiffCoeff w k • V k
    have hdist : dist ω_approx ω_blk < δ := by
      refine (dist_pi_lt_iff hδ).mpr fun i ↦ ?_
      rw [Real.dist_eq, ← hV₀_sum]
      have hdiff : ω_approx i - (∑ k : Fin K, stepDiffCoeff w k • V₀ k) i =
          ∑ k : Fin K, stepDiffCoeff w k * (V k i - V₀ k i) := by
        simp only [ω_approx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_sub_distrib, mul_sub]
      rw [hdiff]
      have hterm_le : ∀ k : Fin K,
          |stepDiffCoeff w k * (V k i - V₀ k i)| ≤ δ / ((K : ℝ) + 1) := fun k ↦ by
        rw [abs_mul]
        have h1 : |V k i - V₀ k i| ≤ δk k := le_of_lt ((hex k).choose_spec i)
        have h2 : |stepDiffCoeff w k| ≤ |stepDiffCoeff w k| + 1 := by linarith
        have hpos_c : 0 < |stepDiffCoeff w k| + 1 := by linarith [abs_nonneg (stepDiffCoeff w k)]
        calc
          |stepDiffCoeff w k| * |V k i - V₀ k i|
              ≤ (|stepDiffCoeff w k| + 1) * δk k :=
                mul_le_mul h2 h1 (abs_nonneg _) hpos_c.le
          _ = δ / ((K : ℝ) + 1) := by
                dsimp only [δk]
                field_simp [hpos_c.ne', (show ((K : ℝ) + 1) ≠ 0 by positivity)]
      calc
        |∑ k : Fin K, stepDiffCoeff w k * (V k i - V₀ k i)|
            ≤ ∑ k : Fin K, |stepDiffCoeff w k * (V k i - V₀ k i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K, δ / ((K : ℝ) + 1) := Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (K : ℝ) * (δ / ((K : ℝ) + 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ < ((K : ℝ) + 1) * (δ / ((K : ℝ) + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
        _ = δ := mul_div_cancel₀ _ (by positivity)
    have herr : f ω_approx < f ω_blk + ε := by
      have h1 := hball hdist
      rw [Real.dist_eq, abs_lt] at h1; linarith
    have hWg_sum : (∑ a : Fin D, (h a * u a) •
        contextScalarWeights taskLen hn c₀ cDelim ϕ (W_g a)) = ω_approx := by
      have hterm : ∀ a : Fin D, (h a * u a) •
          contextScalarWeights taskLen hn c₀ cDelim ϕ (W_g a) =
          (h a * u a) • (if ha : a.val < K then V ⟨a.val, ha⟩ else 0) := fun a ↦ by
        by_cases ha : a.val < K
        · have hWa : W_g a = wRow ⟨a.val, ha⟩ := by
            ext b; simp [W_g, ha]
          rw [hWa]; simp [ha, V]
        · simp [u, ha]
      simp_rw [hterm]
      exact sum_ext_channels_eq hKD w V
    have hgla_le : glaVectorOptRisk S taskLen hn c₀ cDelim ϕ ≤
        glaVectorRisk S taskLen hn c₀ cDelim ϕ 1 P₀ u W_g h :=
      csInf_le hbdd_vec ⟨(1, P₀, u, W_g, h), rfl⟩
    have hgla_val : glaVectorRisk S taskLen hn c₀ cDelim ϕ 1 P₀ u W_g h = f ω_approx := by
      rw [glaVectorRisk_eq_wpgdRisk, Matrix.transpose_one, Matrix.mul_one, hWg_sum,
        wpgdRisk_eq_wpgdRiskPoly hS]
    have hblk_val : wpgdRisk S P₀ ω_blk = f ω_blk := wpgdRisk_eq_wpgdRiskPoly hS P₀ ω_blk
    linarith
  refine ⟨le_antisymm hle hge, fun h0 h1 ↦ ?_⟩
  have hex_eq : ∀ k : Fin K,
      ∃ wg : Fin p → ℝ, contextScalarWeights taskLen hn c₀ cDelim ϕ wg = V₀ k :=
    fun k ↦ exists_contextScalarWeights_eq taskLen hn hGate h0 h1
      (blockExpand_stepTaskVec_mem taskLen hn k)
  let wRow : Fin K → Fin p → ℝ := fun k ↦ (hex_eq k).choose
  let W_g : Matrix (Fin D) (Fin p) ℝ :=
    Matrix.of fun a ↦ if ha : a.val < K then wRow ⟨a.val, ha⟩ else 0
  refine ⟨1, P₀, u, W_g, h, ?_⟩
  have hWg_sum : (∑ a : Fin D, (h a * u a) •
      contextScalarWeights taskLen hn c₀ cDelim ϕ (W_g a)) = ω_blk := by
    have hterm : ∀ a : Fin D, (h a * u a) •
        contextScalarWeights taskLen hn c₀ cDelim ϕ (W_g a) =
        (h a * u a) • (if ha : a.val < K then V₀ ⟨a.val, ha⟩ else 0) := fun a ↦ by
      by_cases ha : a.val < K
      · have hWa : W_g a = wRow ⟨a.val, ha⟩ := by
          ext b; simp [W_g, ha]
        rw [hWa]; simp [ha, wRow, (hex_eq ⟨a.val, ha⟩).choose_spec]
      · simp [u, ha]
    simp_rw [hterm]
    rw [sum_ext_channels_eq hKD w V₀, hV₀_sum]
  rw [glaVectorRisk_eq_wpgdRisk, Matrix.transpose_one, Matrix.mul_one, hWg_sum, hblk_opt]

/-- Closed-form optimal risk and global parameter attainment for single-layer linear attention
under isotropic feature covariance `S.covX = 1` (`corol:att`, `optim att risk`). -/
theorem corol_att {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S)
    (hcov : S.covX = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    let denom := (n : ℝ) * (d + S.noiseStd ^ 2 + 1) +
      (1 : Fin n → ℝ) ⬝ᵥ (S.taskCorrMat *ᵥ 1)
    let P_opt := (((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) / denom) • (1 : Matrix (Fin d) (Fin d) ℝ)
    linearAttOptRisk S = wpgdOptRiskOn S {1} ∧
      linearAttOptRisk S =
        d + S.noiseStd ^ 2 - d * ((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) ^ 2 / denom ∧
      linearAttRisk S 1 P_opt = linearAttOptRisk S := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  let denom := (n : ℝ) * (d + S.noiseStd ^ 2 + 1) + (1 : Fin n → ℝ) ⬝ᵥ (S.taskCorrMat *ᵥ 1)
  let P_opt := (((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) / denom) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have h1_ne : (1 : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
    have : (1 : Fin n → ℝ) ⟨0, hS.pos_n⟩ = 0 := congrFun h0 ⟨0, hS.pos_n⟩
    norm_num at this
  have h1_dot : (1 : Fin n → ℝ) ⬝ᵥ (1 : Fin n → ℝ) = (n : ℝ) := by simp [dotProduct]
  have hdenom_eq : (d + S.noiseStd ^ 2 + 1) * ((1 : Fin n → ℝ) ⬝ᵥ 1) +
      (1 : Fin n → ℝ) ⬝ᵥ (S.taskCorrMat *ᵥ 1) = denom := by
    rw [h1_dot]; dsimp only [denom]; ring
  have hid := wpgdRiskPoly_optP_identity (d := d) S.taskCorrVec S.noiseStd
    hS.correlatedTask.taskCorrMat_posSemidef (ω := (1 : Fin n → ℝ))
  have hval : wpgdRisk S P_opt 1 =
      d + S.noiseStd ^ 2 - d * ((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) ^ 2 / denom := by
    have h0 := (hid 0 h1_ne).1
    rw [hdenom_eq] at h0
    rwa [wpgdRisk_eq_wpgdRiskPoly hS, hcov]
  have hle_all : ∀ P : Matrix (Fin d) (Fin d) ℝ,
      d + S.noiseStd ^ 2 - d * ((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) ^ 2 / denom ≤
        wpgdRisk S P 1 := fun P ↦ by
    have h0 := (hid P h1_ne).2
    rw [hdenom_eq] at h0
    rwa [wpgdRisk_eq_wpgdRiskPoly hS, hcov]
  have hatt_P : linearAttRisk S 1 P_opt = wpgdRisk S P_opt 1 := by
    rw [linearAttRisk_eq_wpgdRisk, Matrix.transpose_one, Matrix.mul_one]
  have hopt_eq : linearAttOptRisk S =
      d + S.noiseStd ^ 2 - d * ((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) ^ 2 / denom := by
    rw [linearAttOptRisk_eq_wpgdOptRiskOn]
    refine le_antisymm ?_ ?_
    · rw [← hval]; exact wpgdOptRiskOn_le S P_opt rfl
    · exact le_wpgdOptRiskOn S ⟨1, rfl⟩ fun P ω hω ↦ by
        rw [Set.mem_singleton_iff.mp hω]; exact hle_all P
  exact ⟨linearAttOptRisk_eq_wpgdOptRiskOn S, hopt_eq, by rw [hatt_P, hval, hopt_eq]⟩

/-- Scalar-gated GLA never underperforms single-layer linear attention under `IsMultitaskLaw`,
`IsBlockMultitask`, and `IsDelimiterGateAssum`. -/
theorem glaScalarOptRisk_le_linearAttOptRisk {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (hGate : IsDelimiterGateAssum c₀ cDelim ϕ) :
    glaScalarOptRisk S taskLen hn c₀ cDelim ϕ ≤ linearAttOptRisk S := by
  rw [(thm_gla_optim_part1 hS hB hGate).1, linearAttOptRisk_eq_wpgdOptRiskOn]
  exact wpgdOptRiskOn_mono S
    (Set.singleton_subset_iff.mpr (one_mem_scalarGateWeightSet taskLen hn)) ⟨1, rfl⟩

/-- Quantitative benefit of gating over linear attention (`corol:att vs gla`): `glaScalarOptRisk`
is at most `linearAttOptRisk`, and under `IsTaskOrderAssum` and equal block sizes with isotropic
covariance `S.covX = 1`, the exact risk gap equals
`d * rᵀ (R_+⁻¹ - (1ᵀ R_+ 1)⁻¹ 1 1ᵀ) r ≥ 0`. -/
theorem corol_att_vs_gla {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hS : IsMultitaskLaw S) (hcov : S.covX = (1 : Matrix (Fin d) (Fin d) ℝ))
    (hB : IsBlockMultitask S taskLen hn) (hGate : IsDelimiterGateAssum c₀ cDelim ϕ) :
    glaScalarOptRisk S taskLen hn c₀ cDelim ϕ ≤ linearAttOptRisk S ∧
      (IsTaskOrderAssum S taskLen hn → (∀ k₁ k₂ : Fin K, taskLen k₁ = taskLen k₂) →
        let Rplus := S.taskCorrMat +
          (d + S.noiseStd ^ 2 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)
        0 ≤ d * (S.taskCorrVec ⬝ᵥ
            ((Rplus⁻¹ - ((1 : Fin n → ℝ) ⬝ᵥ (Rplus *ᵥ 1))⁻¹ • Matrix.vecMulVec 1 1) *ᵥ
              S.taskCorrVec)) ∧
          linearAttOptRisk S - glaScalarOptRisk S taskLen hn c₀ cDelim ϕ =
            d * (S.taskCorrVec ⬝ᵥ
              ((Rplus⁻¹ - ((1 : Fin n → ℝ) ⬝ᵥ (Rplus *ᵥ 1))⁻¹ • Matrix.vecMulVec 1 1) *ᵥ
                S.taskCorrVec))) := by
  have hle := glaScalarOptRisk_le_linearAttOptRisk hS hB hGate
  refine ⟨hle, fun hOrd heq ↦ ?_⟩
  let Rplus := S.taskCorrMat + (d + S.noiseStd ^ 2 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hgla := (thm_gla_optim_part2 hS hB hGate hOrd heq).2
  have hwpgd := (coroll_unique hS hcov).2.2.1
  have hatt := (corol_att hS hcov).2.1
  have h1_dot : (1 : Fin n → ℝ) ⬝ᵥ (1 : Fin n → ℝ) = (n : ℝ) := by simp [dotProduct]
  have hdenom : (1 : Fin n → ℝ) ⬝ᵥ (Rplus *ᵥ 1) =
      (n : ℝ) * (d + S.noiseStd ^ 2 + 1) + (1 : Fin n → ℝ) ⬝ᵥ (S.taskCorrMat *ᵥ 1) := by
    simp only [Rplus, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, h1_dot, smul_eq_mul]
    ring
  have hvecMulVec : S.taskCorrVec ⬝ᵥ (Matrix.vecMulVec (1 : Fin n → ℝ) 1 *ᵥ S.taskCorrVec) =
      ((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) ^ 2 := by
    have hmv : Matrix.vecMulVec (1 : Fin n → ℝ) 1 *ᵥ S.taskCorrVec =
        ((1 : Fin n → ℝ) ⬝ᵥ S.taskCorrVec) • (1 : Fin n → ℝ) := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [hmv, dotProduct_smul, smul_eq_mul, dotProduct_comm S.taskCorrVec 1, sq]
  have hgap : linearAttOptRisk S - glaScalarOptRisk S taskLen hn c₀ cDelim ϕ =
      d * (S.taskCorrVec ⬝ᵥ
        ((Rplus⁻¹ - ((1 : Fin n → ℝ) ⬝ᵥ (Rplus *ᵥ 1))⁻¹ • Matrix.vecMulVec 1 1) *ᵥ
          S.taskCorrVec)) := by
    rw [hgla, hatt, hwpgd]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hvecMulVec, hdenom]
    dsimp only [Rplus]
    ring
  exact ⟨by linarith, hgap⟩

end

end

end Papers.arxiv_2504_04308
