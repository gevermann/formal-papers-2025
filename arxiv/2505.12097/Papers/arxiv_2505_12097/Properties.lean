module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12097.Defs
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.Stability

/-!
# Proximal Optimal Transport Divergences: Structural, Interpolation, and Dynamic Properties

This file formalizes the core structural, proximal, interpolation, and dynamic Benamou-Brenier
properties of proximal optimal transport divergences from Section 2 and Appendices A-B of
`arXiv:2505.12097`.

## Main declarations

- `proxOTDiv_le_min`, `existsUnique_proxOTDiv_minimizer`,
  `existsUnique_proxOTDiv_minimizer_of_assumptions`: Theorem 2.4 (upper bound and existence and
  uniqueness of the proximal minimizer).
- `transportProxOp`, `transportProxOp_spec`, `transportProxOp_eq_of_isMin`: Definition 2.5
  (transport proximal operator).
- `proxOTDiv_eq_zero_iff`, `isDivergence_proxOTDiv`, `proxOTDiv_convex`,
  `lowerSemicontinuous_proxOTDiv_left`, `lowerSemicontinuous_proxOTDiv`,
  `lowerSemicontinuous_proxKLDiv`, `counterexample_joint_lsc_assumptionAD`: Theorem 2.3
  (divergence property, joint convexity, weak lower semicontinuity, and a counterexample showing
  that fixed-`Q` sublevel precompactness alone does not imply joint weak lower semicontinuity).
- `antitoneOn_inv_mul_proxOTDiv`, `tendsto_inv_mul_proxOTDiv_zero`, `tendsto_proxOTDiv_atTop`:
  Theorem 2.8 (interpolation limits as `ε ↘ 0` and `ε ↗ ∞`).
- `proxWassersteinDiv_eq_sInf_continuityEquation`,
  `isLeast_proxWassersteinDiv_continuityEquation`: Theorem 2.9 (dynamic Benamou-Brenier
  formulation of proximal `p`-Wasserstein divergences).

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`):
  - Theorem 2.3 (`\label{thm:divergence}`, proof in Appendix A): `proxOTDiv_eq_zero_iff`,
    `isDivergence_proxOTDiv`, `proxOTDiv_convex`, `lowerSemicontinuous_proxOTDiv_left`,
    `lowerSemicontinuous_proxOTDiv`, `counterexample_joint_lsc_assumptionAD`.
  - Theorem 2.4 (`\label{thm:proximal}`, proof in Appendix A): `proxOTDiv_le_min`,
    `existsUnique_proxOTDiv_minimizer`, `existsUnique_proxOTDiv_minimizer_of_assumptions`.
  - Definition 2.5 (`\label{def:  Transport proximal operator}`): `transportProxOp`,
    `transportProxOp_spec`, `transportProxOp_eq_of_isMin`.
  - Theorem 2.8 (`\label{thm:interpolation}`, proof in Appendix B):
    `antitoneOn_inv_mul_proxOTDiv`, `tendsto_inv_mul_proxOTDiv_zero`,
    `tendsto_proxOTDiv_atTop`.
  - Theorem 2.9 (`\label{thm:dynamic:pot}`): `proxWassersteinDiv_eq_sInf_continuityEquation`,
    `isLeast_proxWassersteinDiv_continuityEquation`.

## Formalization notes

In Theorem 2.3(2), joint weak lower semicontinuity of `(P, Q) ↦ proxOTDiv T D ε P Q` requires
uniform weak precompactness of sublevel sets over weakly compact families of `Q`
(`HasUniformCompactSublevels D`), which holds unconditionally for KL divergence on Polish spaces
(`klDiv_hasUniformCompactSublevels`), rather than fixed-`Q` precompactness alone
(`counterexample_joint_lsc_assumptionAD`). See `README.md#formalization-notes`.
-/

public section

open scoped ENNReal NNReal BoundedContinuousFunction
open MeasureTheory InformationTheory Filter Topology Set

namespace Papers.arxiv_2505_12097

section Helpers

private lemma lowerSemicontinuous_const_mul_ennreal {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ≥0∞} (hf : LowerSemicontinuous f) {c : ℝ≥0} (hc : 0 < c) :
    LowerSemicontinuous (fun z ↦ (c : ℝ≥0∞) * f z) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hf ⊢
  intro y
  have hpre : (fun z ↦ (c : ℝ≥0∞) * f z) ⁻¹' Iic y = f ⁻¹' Iic (y / (c : ℝ≥0∞)) := by
    ext z
    simp only [mem_preimage, mem_Iic]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  rw [hpre]
  exact hf (y / (c : ℝ≥0∞))

private lemma le_of_lsc_tendsto_bound {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ≥0∞} (hf : LowerSemicontinuous f) {u : ℕ → Z} {z : Z}
    (hu : Tendsto u atTop (𝓝 z)) {g : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hg : Tendsto g atTop (𝓝 a)) (hle : ∀ n, f (u n) ≤ g n) :
    f z ≤ a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hab, hbf⟩ := exists_between hlt
  obtain ⟨n, hn1, hn2⟩ :=
    ((hu.eventually (hf z b hbf)).and (hg.eventually (gt_mem_nhds hab))).exists
  exact not_lt_of_ge (hle n) (hn2.trans hn1)

private lemma tendsto_inv_succ_comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun n : ℕ ↦ ((φ n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
  ENNReal.tendsto_inv_nat_nhds_zero.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (φ n)) hφ.tendsto_atTop)

private lemma tendsto_inv_succ_mul_const {φ : ℕ → ℕ} (hφ : StrictMono φ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ ((φ n + 1 : ℕ) : ℝ≥0∞)⁻¹ * c) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.mul_const (tendsto_inv_succ_comp hφ) (Or.inr hc)

private lemma le_of_lsc_tendsto_add_inv {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ≥0∞} (hf : LowerSemicontinuous f) {u : ℕ → Z} {z : Z}
    (hu : Tendsto u atTop (𝓝 z)) {a : ℝ≥0∞} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hle : ∀ n, f (u n) ≤ a + ((φ n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    f z ≤ a := by
  have hlim : Tendsto (fun n : ℕ ↦ a + ((φ n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_succ_comp hφ)
  exact le_of_lsc_tendsto_bound hf hu hlim hle

private lemma inv_nat_succ_le_one (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := by
  rw [ENNReal.inv_le_one]
  exact_mod_cast Nat.succ_pos n

end Helpers

section ProximalProperties

/-- **Theorem 2.4(1) (`thm:proximal`)**: Under the divergence property for `T` and `D`, the
proximal OT divergence is bounded above by `min (T P Q) (ε * D P Q)`. -/
theorem proxOTDiv_le_min {X : Type*} [MeasurableSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} (hT : IsDivergence T) (hD : IsDivergence D)
    (ε : ℝ≥0) (P Q : ProbabilityMeasure X) :
    proxOTDiv T D ε (P : Measure X) (Q : Measure X) ≤
      min (T (P : Measure X) (Q : Measure X))
        ((ε : ℝ≥0∞) * D (P : Measure X) (Q : Measure X)) := by
  refine le_min ?_ ?_
  · calc proxOTDiv T D ε (P : Measure X) (Q : Measure X)
        ≤ T (P : Measure X) (Q : Measure X) + (ε : ℝ≥0∞) * D (Q : Measure X) (Q : Measure X) :=
          proxOTDiv_le Q
      _ = T (P : Measure X) (Q : Measure X) := by rw [hD.self Q, mul_zero, add_zero]
  · calc proxOTDiv T D ε (P : Measure X) (Q : Measure X)
        ≤ T (P : Measure X) (P : Measure X) + (ε : ℝ≥0∞) * D (P : Measure X) (Q : Measure X) :=
          proxOTDiv_le P
      _ = (ε : ℝ≥0∞) * D (P : Measure X) (Q : Measure X) := by rw [hT.self P, zero_add]

/-- **Theorem 2.4(2) (`thm:proximal`, general form)**: On a Polish Borel space `Y`, if `ε > 0`,
`T P ·` is convex and weakly lower semicontinuous, `D` satisfies `AssumptionAD`, and
`proxOTDiv T D ε P Q < ∞`, then the infimal convolution admits a unique minimizer
`R* : ProbabilityMeasure Y`. -/
theorem existsUnique_proxOTDiv_minimizer {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} (hε : 0 < ε) {P : Measure X} {Q : ProbabilityMeasure Y}
    (hT_conv : ∀ (R₁ R₂ : ProbabilityMeasure Y) (a b : ℝ≥0), a + b = 1 →
      T P (a • (R₁ : Measure Y) + b • (R₂ : Measure Y)) ≤
        (a : ℝ≥0∞) * T P (R₁ : Measure Y) + (b : ℝ≥0∞) * T P (R₂ : Measure Y))
    (hT_lsc : LowerSemicontinuous (fun R : ProbabilityMeasure Y ↦ T P (R : Measure Y)))
    (hD : AssumptionAD D) (hfin : proxOTDiv T D ε P (Q : Measure Y) ≠ ∞) :
    ∃! R : ProbabilityMeasure Y,
      T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) (Q : Measure Y) =
        proxOTDiv T D ε P (Q : Measure Y) := by
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hεtop : (ε : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  set m := proxOTDiv T D ε P (Q : Measure Y)
  have hex : ∀ n : ℕ, ∃ R : ProbabilityMeasure Y,
      T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) (Q : Measure Y) <
        m + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    rw [← proxOTDiv_lt_iff]
    exact ENNReal.lt_add_right hfin (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
  choose Rseq hRseq using hex
  set α : ℝ≥0 := ((m + 1) / (ε : ℝ≥0∞)).toNNReal
  have hα_eq : (α : ℝ≥0∞) = (m + 1) / (ε : ℝ≥0∞) :=
    ENNReal.coe_toNNReal
      (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.one_ne_top⟩) hε0)
  have hsub : ∀ n : ℕ, Rseq n ∈ closure {R : ProbabilityMeasure Y |
      D (R : Measure Y) (Q : Measure Y) ≤ (α : ℝ≥0∞)} := fun n ↦ by
    apply subset_closure
    change D (Rseq n : Measure Y) (Q : Measure Y) ≤ (α : ℝ≥0∞)
    rw [hα_eq, ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl hεtop), mul_comm]
    calc (ε : ℝ≥0∞) * D (Rseq n : Measure Y) (Q : Measure Y)
        ≤ T P (Rseq n : Measure Y) + (ε : ℝ≥0∞) * D (Rseq n : Measure Y) (Q : Measure Y) :=
          le_add_self
      _ ≤ m + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hRseq n).le
      _ ≤ m + 1 := by gcongr; exact inv_nat_succ_le_one n
  obtain ⟨Rstar, -, φ, hφ_mono, hφ_tend⟩ := (hD.isCompact_closure_sublevel Q α).isSeqCompact hsub
  have hF_lsc : LowerSemicontinuous (fun R : ProbabilityMeasure Y ↦
      T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) (Q : Measure Y)) :=
    hT_lsc.add (lowerSemicontinuous_const_mul_ennreal
      (hD.lowerSemicontinuous.comp (continuous_id.prodMk continuous_const)) hε)
  have hRstar_eq :
      T P (Rstar : Measure Y) + (ε : ℝ≥0∞) * D (Rstar : Measure Y) (Q : Measure Y) = m :=
    le_antisymm (le_of_lsc_tendsto_add_inv hF_lsc hφ_tend hφ_mono fun n ↦ (hRseq (φ n)).le)
      (proxOTDiv_le Rstar)
  refine ⟨Rstar, hRstar_eq, fun R' hR' ↦ ?_⟩
  by_contra hne
  have hT_fin₁ : T P (R' : Measure Y) ≠ ∞ := ne_top_of_le_ne_top hfin (hR' ▸ le_self_add)
  have hT_fin₂ : T P (Rstar : Measure Y) ≠ ∞ := ne_top_of_le_ne_top hfin (hRstar_eq ▸ le_self_add)
  have hD_fin₁ : D (R' : Measure Y) (Q : Measure Y) ≠ ∞ := fun htop ↦
    hfin (by rw [← hR', htop, ENNReal.mul_top hε0, add_top])
  have hD_fin₂ : D (Rstar : Measure Y) (Q : Measure Y) ≠ ∞ := fun htop ↦
    hfin (by rw [← hRstar_eq, htop, ENNReal.mul_top hε0, add_top])
  have hhalf_pos : (0 : ℝ≥0) < (2⁻¹ : ℝ≥0) := by norm_num
  have hhalf_add : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by norm_num
  let Rmid : ProbabilityMeasure Y :=
    ⟨(2⁻¹ : ℝ≥0) • (R' : Measure Y) + (2⁻¹ : ℝ≥0) • (Rstar : Measure Y),
      isProbabilityMeasure_smul_add_smul _ _ hhalf_add⟩
  have hT_mid := hT_conv R' Rstar 2⁻¹ 2⁻¹ hhalf_add
  have hεD_mid := ENNReal.mul_lt_mul_right hε0 hεtop
    (hD.strictConvex_left R' Rstar Q 2⁻¹ 2⁻¹ hhalf_pos hhalf_pos hhalf_add hD_fin₁ hD_fin₂ hne)
  have hT_mid_ne : T P (Rmid : Measure Y) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hT_fin₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hT_fin₂⟩) hT_mid
  have hstrict : T P (Rmid : Measure Y) + (ε : ℝ≥0∞) * D (Rmid : Measure Y) (Q : Measure Y) < m :=
    calc T P (Rmid : Measure Y) + (ε : ℝ≥0∞) * D (Rmid : Measure Y) (Q : Measure Y)
        < (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * T P (R' : Measure Y) +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * T P (Rstar : Measure Y)) +
          (ε : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * D (R' : Measure Y) (Q : Measure Y) +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * D (Rstar : Measure Y) (Q : Measure Y)) :=
          ENNReal.add_lt_add_of_le_of_lt hT_mid_ne hT_mid hεD_mid
      _ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (T P (R' : Measure Y) +
            (ε : ℝ≥0∞) * D (R' : Measure Y) (Q : Measure Y)) +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (T P (Rstar : Measure Y) +
            (ε : ℝ≥0∞) * D (Rstar : Measure Y) (Q : Measure Y)) := by ring
      _ = (((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * m := by
          rw [hR', hRstar_eq, ENNReal.coe_add, add_mul]
      _ = m := by rw [hhalf_add, ENNReal.coe_one, one_mul]
  exact (not_lt_of_ge (proxOTDiv_le Rmid)) hstrict

/-- **Theorem 2.4(2) (`thm:proximal`, standing-assumptions wrapper)**: Under `AssumptionAT T` and
`AssumptionAD D` on a Polish Borel space `X`, when `proxOTDiv T D ε P Q < ∞` and `ε > 0`, there
is a unique proximal minimizer. -/
theorem existsUnique_proxOTDiv_minimizer_of_assumptions {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    (hT : AssumptionAT T) (hD : AssumptionAD D) {P Q : ProbabilityMeasure X}
    (hfin : proxOTDiv T D ε (P : Measure X) (Q : Measure X) ≠ ∞) :
    ∃! R : ProbabilityMeasure X,
      T (P : Measure X) (R : Measure X) + (ε : ℝ≥0∞) * D (R : Measure X) (Q : Measure X) =
        proxOTDiv T D ε (P : Measure X) (Q : Measure X) := by
  refine existsUnique_proxOTDiv_minimizer hε ?_ ?_ hD hfin
  · intro R₁ R₂ a b hab
    have hP : a • (P : Measure X) + b • (P : Measure X) = (P : Measure X) := by
      rw [← add_smul, hab, one_smul]
    simpa [hP] using hT.convex P P R₁ R₂ a b hab
  · exact hT.lowerSemicontinuous.comp (continuous_const.prodMk continuous_id)

/-- **Definition 2.5 (`def: Transport proximal operator`)**: The transport proximal operator
assigning to `(P, Q)` a minimizer of `R ↦ T(P, R) + ε D(R ‖ Q)` whenever one exists (and
defaulting to `Q` otherwise). -/
noncomputable def transportProxOp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Measure X → Measure Y → ℝ≥0∞) (D : Measure Y → Measure Y → ℝ≥0∞)
    (ε : ℝ≥0) (P : Measure X) (Q : ProbabilityMeasure Y) : ProbabilityMeasure Y := by
  classical
  exact if h : ∃ R : ProbabilityMeasure Y,
      T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) (Q : Measure Y) =
        proxOTDiv T D ε P (Q : Measure Y)
    then Classical.choose h
    else Q

/-- Whenever `proxOTDiv T D ε P Q < ∞` under the hypotheses of `existsUnique_proxOTDiv_minimizer`,
`transportProxOp T D ε P Q` attains the infimal convolution. -/
theorem transportProxOp_spec {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} (hε : 0 < ε) {P : Measure X} {Q : ProbabilityMeasure Y}
    (hT_conv : ∀ (R₁ R₂ : ProbabilityMeasure Y) (a b : ℝ≥0), a + b = 1 →
      T P (a • (R₁ : Measure Y) + b • (R₂ : Measure Y)) ≤
        (a : ℝ≥0∞) * T P (R₁ : Measure Y) + (b : ℝ≥0∞) * T P (R₂ : Measure Y))
    (hT_lsc : LowerSemicontinuous (fun R : ProbabilityMeasure Y ↦ T P (R : Measure Y)))
    (hD : AssumptionAD D) (hfin : proxOTDiv T D ε P (Q : Measure Y) ≠ ∞) :
    T P (transportProxOp T D ε P Q : Measure Y) +
        (ε : ℝ≥0∞) * D (transportProxOp T D ε P Q : Measure Y) (Q : Measure Y) =
      proxOTDiv T D ε P (Q : Measure Y) := by
  classical
  have hex := (existsUnique_proxOTDiv_minimizer hε hT_conv hT_lsc hD hfin).exists
  unfold transportProxOp
  split_ifs
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `transportProxOp`: any minimizer of the infimal convolution
coincides with `transportProxOp T D ε P Q`. -/
theorem transportProxOp_eq_of_isMin {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} (hε : 0 < ε) {P : Measure X} {Q : ProbabilityMeasure Y}
    (hT_conv : ∀ (R₁ R₂ : ProbabilityMeasure Y) (a b : ℝ≥0), a + b = 1 →
      T P (a • (R₁ : Measure Y) + b • (R₂ : Measure Y)) ≤
        (a : ℝ≥0∞) * T P (R₁ : Measure Y) + (b : ℝ≥0∞) * T P (R₂ : Measure Y))
    (hT_lsc : LowerSemicontinuous (fun R : ProbabilityMeasure Y ↦ T P (R : Measure Y)))
    (hD : AssumptionAD D) (hfin : proxOTDiv T D ε P (Q : Measure Y) ≠ ∞)
    {R : ProbabilityMeasure Y}
    (hR : T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) (Q : Measure Y) =
      proxOTDiv T D ε P (Q : Measure Y)) :
    transportProxOp T D ε P Q = R :=
  (existsUnique_proxOTDiv_minimizer hε hT_conv hT_lsc hD hfin).unique
    (transportProxOp_spec hε hT_conv hT_lsc hD hfin) hR

end ProximalProperties

section DivergenceProperties

/-- **Theorem 2.3(1) (`thm:divergence`)**: Under `AssumptionAT T`, `AssumptionAD D`, and `ε > 0`
on a Polish Borel space `X`, `proxOTDiv T D ε P Q = 0` if and only if `P = Q`. -/
theorem proxOTDiv_eq_zero_iff {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    (hT : AssumptionAT T) (hD : AssumptionAD D) (P Q : ProbabilityMeasure X) :
    proxOTDiv T D ε (P : Measure X) (Q : Measure X) = 0 ↔ P = Q := by
  constructor
  · intro h0
    have hfin : proxOTDiv T D ε (P : Measure X) (Q : Measure X) ≠ ∞ := by
      rw [h0]; exact ENNReal.zero_ne_top
    obtain ⟨R, hR, -⟩ := existsUnique_proxOTDiv_minimizer_of_assumptions hε hT hD hfin
    rw [h0] at hR
    have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
    have hDR : D (R : Measure X) (Q : Measure X) = 0 :=
      (mul_eq_zero.mp (add_eq_zero.mp hR).2).resolve_left hε0
    exact (((isDivergence_iff T).mp hT.isDivergence P R).1 (add_eq_zero.mp hR).1).trans
      (((isDivergence_iff D).mp hD.isDivergence R Q).1 hDR)
  · rintro rfl
    exact le_antisymm ((proxOTDiv_le_min hT.isDivergence hD.isDivergence ε P P).trans
      ((min_le_left _ _).trans (le_of_eq (hT.isDivergence.self P)))) zero_le

/-- **Theorem 2.3(1) (`thm:divergence`, `IsDivergence` form)**: Under `AssumptionAT T`,
`AssumptionAD D`, and `ε > 0` on a Polish Borel space `X`, `proxOTDiv T D ε` is a divergence. -/
theorem isDivergence_proxOTDiv {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    (hT : AssumptionAT T) (hD : AssumptionAD D) :
    IsDivergence (proxOTDiv T D ε) :=
  (isDivergence_iff _).mpr fun P Q ↦ proxOTDiv_eq_zero_iff hε hT hD P Q

/-- **Theorem 2.3(2) (`thm:divergence`, joint convexity)**: Under `AssumptionAT T` and
`AssumptionAD D`, `(P, Q) ↦ proxOTDiv T D ε P Q` is jointly convex on pairs of probability
measures. -/
theorem proxOTDiv_convex {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T D : Measure X → Measure X → ℝ≥0∞}
    (hT : AssumptionAT T) (hD : AssumptionAD D) (ε : ℝ≥0)
    (P₁ P₂ Q₁ Q₂ : ProbabilityMeasure X) {a b : ℝ≥0} (hab : a + b = 1) :
    proxOTDiv T D ε
        (a • (P₁ : Measure X) + b • (P₂ : Measure X))
        (a • (Q₁ : Measure X) + b • (Q₂ : Measure X)) ≤
      (a : ℝ≥0∞) * proxOTDiv T D ε (P₁ : Measure X) (Q₁ : Measure X) +
        (b : ℝ≥0∞) * proxOTDiv T D ε (P₂ : Measure X) (Q₂ : Measure X) := by
  have : Nonempty (ProbabilityMeasure X) := ⟨P₁⟩
  rw [proxOTDiv_def T D ε (P₁ : Measure X) (Q₁ : Measure X),
    proxOTDiv_def T D ε (P₂ : Measure X) (Q₂ : Measure X),
    ENNReal.mul_iInf (fun h ↦ absurd h ENNReal.coe_ne_top),
    ENNReal.mul_iInf (fun h ↦ absurd h ENNReal.coe_ne_top),
    ENNReal.iInf_add]
  refine le_iInf fun R₁ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun R₂ ↦ ?_
  let R : ProbabilityMeasure X :=
    ⟨a • (R₁ : Measure X) + b • (R₂ : Measure X), isProbabilityMeasure_smul_add_smul _ _ hab⟩
  calc proxOTDiv T D ε
          (a • (P₁ : Measure X) + b • (P₂ : Measure X))
          (a • (Q₁ : Measure X) + b • (Q₂ : Measure X))
      ≤ T (a • (P₁ : Measure X) + b • (P₂ : Measure X)) (R : Measure X) +
          (ε : ℝ≥0∞) * D (R : Measure X) (a • (Q₁ : Measure X) + b • (Q₂ : Measure X)) :=
        proxOTDiv_le R
    _ ≤ ((a : ℝ≥0∞) * T (P₁ : Measure X) (R₁ : Measure X) +
          (b : ℝ≥0∞) * T (P₂ : Measure X) (R₂ : Measure X)) +
        (ε : ℝ≥0∞) * ((a : ℝ≥0∞) * D (R₁ : Measure X) (Q₁ : Measure X) +
          (b : ℝ≥0∞) * D (R₂ : Measure X) (Q₂ : Measure X)) := by
        gcongr
        · exact hT.convex P₁ P₂ R₁ R₂ a b hab
        · exact hD.convex R₁ R₂ Q₁ Q₂ a b hab
    _ = (a : ℝ≥0∞) * (T (P₁ : Measure X) (R₁ : Measure X) +
          (ε : ℝ≥0∞) * D (R₁ : Measure X) (Q₁ : Measure X)) +
        (b : ℝ≥0∞) * (T (P₂ : Measure X) (R₂ : Measure X) +
          (ε : ℝ≥0∞) * D (R₂ : Measure X) (Q₂ : Measure X)) := by ring

private lemma proxOTDiv_le_of_tendsto_of_compact_sublevel
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} (hε : 0 < ε)
    (hT_lsc : LowerSemicontinuous fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      T (p.1 : Measure X) (p.2 : Measure Y))
    (hD_lsc : LowerSemicontinuous fun p : ProbabilityMeasure Y × ProbabilityMeasure Y ↦
      D (p.1 : Measure Y) (p.2 : Measure Y))
    {Pn : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X}
    {Qn : ℕ → ProbabilityMeasure Y} {Q : ProbabilityMeasure Y}
    (hP : Tendsto Pn atTop (𝓝 P)) (hQ : Tendsto Qn atTop (𝓝 Q))
    {a : ℝ≥0∞} (hle : ∀ n, proxOTDiv T D ε (Pn n : Measure X) (Qn n : Measure Y) ≤ a)
    (hcomp : ∀ α : ℝ≥0, IsCompact (closure {R : ProbabilityMeasure Y |
      ∃ n : ℕ, D (R : Measure Y) (Qn n : Measure Y) ≤ (α : ℝ≥0∞)})) :
    proxOTDiv T D ε (P : Measure X) (Q : Measure Y) ≤ a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · exact le_top
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hex : ∀ n : ℕ, ∃ R : ProbabilityMeasure Y,
      T (Pn n : Measure X) (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) (Qn n : Measure Y) <
        a + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    rw [← proxOTDiv_lt_iff]
    exact lt_of_le_of_lt (hle n)
      (ENNReal.lt_add_right ha (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne')
  choose Rn hRn using hex
  set α : ℝ≥0 := ((a + 1) / (ε : ℝ≥0∞)).toNNReal
  have hα_eq : (α : ℝ≥0∞) = (a + 1) / (ε : ℝ≥0∞) :=
    ENNReal.coe_toNNReal (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.one_ne_top⟩) hε0)
  have hsub : ∀ n : ℕ, Rn n ∈ closure {R : ProbabilityMeasure Y |
      ∃ k : ℕ, D (R : Measure Y) (Qn k : Measure Y) ≤ (α : ℝ≥0∞)} := fun n ↦ by
    apply subset_closure
    refine ⟨n, ?_⟩
    rw [hα_eq, ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl ENNReal.coe_ne_top), mul_comm]
    calc (ε : ℝ≥0∞) * D (Rn n : Measure Y) (Qn n : Measure Y)
        ≤ T (Pn n : Measure X) (Rn n : Measure Y) +
            (ε : ℝ≥0∞) * D (Rn n : Measure Y) (Qn n : Measure Y) := le_add_self
      _ ≤ a + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hRn n).le
      _ ≤ a + 1 := by gcongr; exact inv_nat_succ_le_one n
  obtain ⟨Rstar, -, φ, hφ_mono, hφ_tend⟩ := (hcomp α).isSeqCompact hsub
  have hF_lsc : LowerSemicontinuous fun q : (ProbabilityMeasure X × ProbabilityMeasure Y) ×
      ProbabilityMeasure Y ↦
        T (q.1.1 : Measure X) (q.2 : Measure Y) +
          (ε : ℝ≥0∞) * D (q.2 : Measure Y) (q.1.2 : Measure Y) :=
    (hT_lsc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
      (lowerSemicontinuous_const_mul_ennreal
        (hD_lsc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) hε)
  have htend : Tendsto (fun n ↦ ((Pn (φ n), Qn (φ n)), Rn (φ n))) atTop (𝓝 ((P, Q), Rstar)) :=
    ((hP.comp hφ_mono.tendsto_atTop).prodMk_nhds (hQ.comp hφ_mono.tendsto_atTop)).prodMk_nhds
      hφ_tend
  exact (proxOTDiv_le Rstar).trans
    (le_of_lsc_tendsto_add_inv hF_lsc htend hφ_mono fun n ↦ (hRn (φ n)).le)

/-- **Theorem 2.3(2) (`thm:divergence`, left weak lower semicontinuity)**: Under `AssumptionAT T`,
`AssumptionAD D`, and `ε > 0` on a Polish Borel space `X`, for every fixed `Q`, the map
`P ↦ proxOTDiv T D ε P Q` is weakly lower semicontinuous. -/
theorem lowerSemicontinuous_proxOTDiv_left {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    (hT : AssumptionAT T) (hD : AssumptionAD D) (Q : ProbabilityMeasure X) :
    LowerSemicontinuous (fun P : ProbabilityMeasure X ↦
      proxOTDiv T D ε (P : Measure X) (Q : Measure X)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rw [← isSeqClosed_iff_isClosed]
  intro Pn P hmem hP
  refine proxOTDiv_le_of_tendsto_of_compact_sublevel hε hT.lowerSemicontinuous
    hD.lowerSemicontinuous hP tendsto_const_nhds hmem fun α ↦ ?_
  have hset : {R : ProbabilityMeasure X |
      ∃ _ : ℕ, D (R : Measure X) (Q : Measure X) ≤ (α : ℝ≥0∞)} =
      {R : ProbabilityMeasure X | D (R : Measure X) (Q : Measure X) ≤ (α : ℝ≥0∞)} := by
    ext R; simp
  rw [hset]
  exact hD.isCompact_closure_sublevel Q α

private lemma lowerSemicontinuous_proxOTDiv_general {X Y : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} (hε : 0 < ε)
    (hT_lsc : LowerSemicontinuous fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      T (p.1 : Measure X) (p.2 : Measure Y))
    (hD_lsc : LowerSemicontinuous fun p : ProbabilityMeasure Y × ProbabilityMeasure Y ↦
      D (p.1 : Measure Y) (p.2 : Measure Y))
    (hD_uc : HasUniformCompactSublevels D) :
    LowerSemicontinuous fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      proxOTDiv T D ε (p.1 : Measure X) (p.2 : Measure Y) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rw [← isSeqClosed_iff_isClosed]
  intro pn p hmem hp
  have hP : Tendsto (fun n ↦ (pn n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hp
  have hQ : Tendsto (fun n ↦ (pn n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hp
  refine proxOTDiv_le_of_tendsto_of_compact_sublevel hε hT_lsc hD_lsc hP hQ hmem fun α ↦ ?_
  have hcomp := (hasUniformCompactSublevels_iff D).mp hD_uc _ hQ.isCompact_insert_range α
  refine hcomp.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro R ⟨n, hRn⟩
  exact ⟨(pn n).2, Or.inr ⟨n, rfl⟩, hRn⟩

/-- **Theorem 2.3(2) (`thm:divergence`, joint weak lower semicontinuity)**: Under `AssumptionAT T`,
`AssumptionAD D`, `HasUniformCompactSublevels D`, and `ε > 0` on a Polish Borel space `X`,
`(P, Q) ↦ proxOTDiv T D ε P Q` is jointly weakly lower semicontinuous. -/
theorem lowerSemicontinuous_proxOTDiv {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    (hT : AssumptionAT T) (hD : AssumptionAD D) (hD_uc : HasUniformCompactSublevels D) :
    LowerSemicontinuous fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      proxOTDiv T D ε (p.1 : Measure X) (p.2 : Measure X) :=
  lowerSemicontinuous_proxOTDiv_general hε hT.lowerSemicontinuous hD.lowerSemicontinuous hD_uc

/-- **Joint weak lower semicontinuity of `proxKLDiv`** on Polish Borel spaces `X` and `Y`
(possibly distinct) for any lower semicontinuous ground cost `c : X × Y → ℝ≥0∞` and `ε > 0`. -/
theorem lowerSemicontinuous_proxKLDiv {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) {ε : ℝ≥0} (hε : 0 < ε) :
    LowerSemicontinuous fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      proxKLDiv c ε (p.1 : Measure X) (p.2 : Measure Y) := by
  have heq : (fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      proxKLDiv c ε (p.1 : Measure X) (p.2 : Measure Y)) =
      fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
        proxOTDiv (TauCeti.transportCost c) klDiv ε (p.1 : Measure X) (p.2 : Measure Y) := by
    ext p; rw [proxKLDiv_def, proxCostOTDiv_def]
  rw [heq]
  exact lowerSemicontinuous_proxOTDiv_general hε (TauCeti.lowerSemicontinuous_transportCost hc)
    (klDiv_assumptionAD (Y := Y)).lowerSemicontinuous (klDiv_hasUniformCompactSublevels (Y := Y))

end DivergenceProperties

section Counterexample

private noncomputable def ceSet : Set ℝ :=
  ({-1, 0} : Set ℝ) ∪ range (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) ∪
    range (fun n : ℕ ↦ (n + 2 : ℝ))

private abbrev CeSpace : Type := ceSet

private lemma isClosed_ceSet : IsClosed ceSet := by
  have h2 : IsClosed (insert (0 : ℝ) (range (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)))) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).isCompact_insert_range.isClosed
  have h3 : IsClosed (range (fun n : ℕ ↦ (n + 2 : ℝ))) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hux
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hux.cauchySeq (1 / 2) (by norm_num)
    have hconst : ∀ n ≥ N, u n = u N := fun n hn ↦ by
      obtain ⟨k, hk⟩ := hu n
      obtain ⟨m, hm⟩ := hu N
      have hd : |(k : ℝ) - (m : ℝ)| < 1 / 2 := by
        have hlt := hN n hn N le_rfl
        rw [Real.dist_eq, ← hk, ← hm] at hlt
        simpa [add_sub_add_right_eq_sub] using hlt
      have hkm : k = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)] at hd; linarith
        · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)] at hd; linarith
      rw [← hk, ← hm, hkm]
    have hux' : Tendsto (fun _ : ℕ ↦ u N) atTop (𝓝 x) :=
      hux.congr' (eventually_atTop.mpr ⟨N, hconst⟩)
    rw [tendsto_const_nhds_iff] at hux'
    exact hux' ▸ hu N
  have heq : ceSet = ({-1} : Set ℝ) ∪
      insert (0 : ℝ) (range (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ))) ∪
      range (fun n : ℕ ↦ (n + 2 : ℝ)) := by
    ext x; simp only [ceSet, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  rw [heq]
  exact (isClosed_singleton.union h2).union h3

private lemma polishSpace_ceSpace : PolishSpace CeSpace := isClosed_ceSet.polishSpace

private def ceNegOne : CeSpace := ⟨-1, Or.inl (Or.inl (Or.inl rfl))⟩
private def ceZero : CeSpace := ⟨0, Or.inl (Or.inl (Or.inr rfl))⟩
private noncomputable def ceInv (n : ℕ) : CeSpace := ⟨1 / (n + 2 : ℝ), Or.inl (Or.inr ⟨n, rfl⟩)⟩
private def ceNat (n : ℕ) : CeSpace := ⟨(n + 2 : ℝ), Or.inr ⟨n, rfl⟩⟩

private lemma ceSpace_cases (x : CeSpace) :
    x = ceNegOne ∨ x = ceZero ∨ (∃ n, x = ceInv n) ∨ (∃ n, x = ceNat n) := by
  rcases x with ⟨v, (h | ⟨n, rfl⟩) | ⟨n, rfl⟩⟩
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))

private lemma ceSpace_ge_two_of_ge {x : CeSpace} (hx : (3 / 2 : ℝ) ≤ x.val) : (2 : ℝ) ≤ x.val := by
  rcases ceSpace_cases x with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · norm_num [ceNegOne] at hx
  · norm_num [ceZero] at hx
  · have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 := by gcongr; linarith
    linarith [show (ceInv n).val = 1 / (n + 2 : ℝ) from rfl]
  · change (2 : ℝ) ≤ (n + 2 : ℝ); linarith

private noncomputable def ceCost (p : CeSpace × CeSpace) : ℝ≥0∞ :=
  ENNReal.ofReal (|p.1.val - p.2.val| / (1 + (p.1.val - p.2.val) ^ 2))

private lemma ceCost_continuous : Continuous ceCost := by
  unfold ceCost
  refine ENNReal.continuous_ofReal.comp ?_
  have hsub : Continuous fun p : CeSpace × CeSpace ↦ p.1.val - p.2.val :=
    (continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
  exact (continuous_abs.comp hsub).div (continuous_const.add (hsub.pow 2)) fun _ ↦ by positivity

private lemma ceCost_eq_zero_iff (x y : CeSpace) : ceCost (x, y) = 0 ↔ x = y := by
  unfold ceCost
  have hnn : 0 ≤ |x.val - y.val| / (1 + (x.val - y.val) ^ 2) := by positivity
  rw [ENNReal.ofReal_eq_zero]
  refine ⟨fun hle ↦ ?_, fun h ↦ by subst h; simp⟩
  have h0 : |x.val - y.val| / (1 + (x.val - y.val) ^ 2) = 0 := le_antisymm hle hnn
  have hden : (0 : ℝ) < 1 + (x.val - y.val) ^ 2 := by positivity
  have habs : |x.val - y.val| = 0 := (div_eq_zero_iff.mp h0).resolve_right hden.ne'
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))

private noncomputable def ceMap (x : CeSpace) : CeSpace :=
  if hx : (2 : ℝ) ≤ x.val then
    ⟨1 / x.val, by
      rcases ceSpace_cases x with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · norm_num [ceNegOne] at hx
      · norm_num [ceZero] at hx
      · have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 := by gcongr; linarith
        linarith [show (ceInv n).val = 1 / (n + 2 : ℝ) from rfl]
      · exact Or.inl (Or.inr ⟨n, rfl⟩)⟩
  else x

private lemma ceMap_negOne : ceMap ceNegOne = ceNegOne := by
  unfold ceMap; split_ifs with h; · norm_num [ceNegOne] at h
  · rfl

private lemma ceMap_zero : ceMap ceZero = ceZero := by
  unfold ceMap; split_ifs with h; · norm_num [ceZero] at h
  · rfl

private lemma ceMap_inv (n : ℕ) : ceMap (ceInv n) = ceInv n := by
  unfold ceMap; split_ifs with h
  · have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 := by gcongr; linarith
    linarith [show (ceInv n).val = 1 / (n + 2 : ℝ) from rfl]
  · rfl

private lemma ceMap_nat (n : ℕ) : ceMap (ceNat n) = ceInv n := by
  unfold ceMap; split_ifs with h; · rfl
  · exfalso; exact h (by change (2 : ℝ) ≤ (n + 2 : ℝ); linarith)

private lemma ceMap_continuous : Continuous ceMap := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_or_ge x.val (3 / 2 : ℝ) with hlt | hge
  · refine continuousAt_id.congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt] with y hy
    unfold ceMap; split_ifs with h; · linarith
    · rfl
  · have hgt : (3 / 2 : ℝ) < x.val := by linarith [ceSpace_ge_two_of_ge hge]
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (((continuousAt_const (y := (1 : ℝ))).div continuous_subtype_val.continuousAt
        (by linarith)).congr (Filter.EventuallyEq.symm ?_))
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt] with y hy
    change (ceMap y).val = 1 / y.val; unfold ceMap; split_ifs with h; · rfl
    · exact absurd (ceSpace_ge_two_of_ge hy.le) h

private noncomputable def ceEnum : ℕ → CeSpace
  | 0 => ceNegOne
  | n + 1 => if n % 2 = 0 then ceInv (n / 2) else ceNat (n / 2)

private lemma ceInv_inj {m n : ℕ} (h : ceInv m = ceInv n) : m = n := by
  have hv : (1 : ℝ) / (m + 2 : ℝ) = (1 : ℝ) / (n + 2 : ℝ) := congr_arg Subtype.val h
  rw [div_eq_div_iff (by positivity) (by positivity)] at hv
  exact_mod_cast add_right_cancel (by linarith : (m : ℝ) + 2 = (n : ℝ) + 2)

private lemma ceNat_inj {m n : ℕ} (h : ceNat m = ceNat n) : m = n :=
  Nat.cast_injective (R := ℝ) (add_right_cancel (congr_arg Subtype.val h))

private lemma ceEnum_injective : Function.Injective ceEnum := by
  intro i j hij
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · simp only [ceEnum] at hij; split_ifs at hij
    · have hv := congr_arg Subtype.val hij; simp only [ceNegOne, ceInv] at hv
      linarith [show (0 : ℝ) < 1 / ((j / 2 : ℕ) + 2 : ℝ) by positivity]
    · have hv := congr_arg Subtype.val hij; simp only [ceNegOne, ceNat] at hv; linarith
  · simp only [ceEnum] at hij; split_ifs at hij
    · have hv := congr_arg Subtype.val hij; simp only [ceNegOne, ceInv] at hv
      linarith [show (0 : ℝ) < 1 / ((i / 2 : ℕ) + 2 : ℝ) by positivity]
    · have hv := congr_arg Subtype.val hij; simp only [ceNegOne, ceNat] at hv; linarith
  · simp only [ceEnum] at hij; split_ifs at hij with hi hj hj
    · have := ceInv_inj hij; omega
    · have hv := congr_arg Subtype.val hij; simp only [ceInv, ceNat] at hv
      have : (1 : ℝ) / ((i / 2 : ℕ) + 2 : ℝ) ≤ 1 / 2 := by gcongr; linarith
      linarith
    · have hv := congr_arg Subtype.val hij; simp only [ceInv, ceNat] at hv
      have : (1 : ℝ) / ((j / 2 : ℕ) + 2 : ℝ) ≤ 1 / 2 := by gcongr; linarith
      linarith
    · have := ceNat_inj hij; omega

private lemma ceEnum_ne_zero (k : ℕ) : ceEnum k ≠ ceZero := by
  intro h
  rcases k with _ | n
  · have hv := congr_arg Subtype.val h; simp only [ceEnum, ceNegOne, ceZero] at hv; linarith
  · simp only [ceEnum] at h; split_ifs at h
    · have hv := congr_arg Subtype.val h; simp only [ceInv, ceZero] at hv
      linarith [show (0 : ℝ) < 1 / ((n / 2 : ℕ) + 2 : ℝ) by positivity]
    · have hv := congr_arg Subtype.val h; simp only [ceNat, ceZero] at hv; linarith

private lemma ceSpace_eq_zero_or_mem_range (x : CeSpace) :
    x = ceZero ∨ ∃ k : ℕ, ceEnum k = x := by
  rcases ceSpace_cases x with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2 * n + 1, by simp [ceEnum]⟩
  · refine Or.inr ⟨2 * n + 2, ?_⟩
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [ceEnum, h2]

private lemma isOpen_singleton_of_Ioo {x : CeSpace} {a b : ℝ} (ha : a < x.val) (hb : x.val < b)
    (huniq : ∀ y : CeSpace, a < y.val → y.val < b → y = x) :
    IsOpen ({x} : Set CeSpace) := by
  have heq : ({x} : Set CeSpace) = {y : CeSpace | a < y.val ∧ y.val < b} := by
    ext y; exact ⟨fun h ↦ h ▸ ⟨ha, hb⟩, fun ⟨h1, h2⟩ ↦ huniq y h1 h2⟩
  rw [heq]
  exact (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

private lemma isOpen_singleton_ceEnum (k : ℕ) : IsOpen ({ceEnum k} : Set CeSpace) := by
  rcases k with _ | n
  · refine isOpen_singleton_of_Ioo (a := -2) (b := -1 / 2)
      (by norm_num [ceEnum, ceNegOne]) (by norm_num [ceEnum, ceNegOne]) fun y _ h2 ↦ ?_
    rcases ceSpace_cases y with rfl | rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rfl
    · norm_num [ceZero] at h2
    · linarith [show (0 : ℝ) < 1 / (m + 2 : ℝ) by positivity,
        show (ceInv m).val = 1 / (m + 2 : ℝ) from rfl]
    · linarith [show (ceNat m).val = (m + 2 : ℝ) from rfl]
  · simp only [ceEnum]; split_ifs
    · set m := n / 2
      refine isOpen_singleton_of_Ioo (a := 1 / (m + 3 : ℝ)) (b := 1 / (m + 1 : ℝ))
        (by change (1 : ℝ) / (m + 3 : ℝ) < 1 / (m + 2 : ℝ); gcongr; linarith)
        (by change (1 : ℝ) / (m + 2 : ℝ) < 1 / (m + 1 : ℝ); gcongr; linarith) fun y h1 h2 ↦ ?_
      rcases ceSpace_cases y with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · linarith [show (0 : ℝ) < 1 / (m + 3 : ℝ) by positivity, show ceNegOne.val = -1 from rfl]
      · linarith [show (0 : ℝ) < 1 / (m + 3 : ℝ) by positivity, show ceZero.val = 0 from rfl]
      · have hj1 := (one_div_lt_one_div (by positivity : (0 : ℝ) < m + 3)
            (by positivity : (0 : ℝ) < j + 2)).mp h1
        have hj2 := (one_div_lt_one_div (by positivity : (0 : ℝ) < j + 2)
            (by positivity : (0 : ℝ) < m + 1)).mp h2
        have : j < m + 1 := by exact_mod_cast (by linarith : (j : ℝ) < m + 1)
        have : m < j + 1 := by exact_mod_cast (by linarith : (m : ℝ) < j + 1)
        exact congr_arg ceInv (by omega)
      · have : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith [show (ceNat j).val = (j + 2 : ℝ) from rfl]
    · set m := n / 2
      refine isOpen_singleton_of_Ioo (a := (m + 2 : ℝ) - 1 / 2) (b := (m + 2 : ℝ) + 1 / 2)
        (by change (m + 2 : ℝ) - 1 / 2 < (m + 2 : ℝ); linarith)
        (by change (m + 2 : ℝ) < (m + 2 : ℝ) + 1 / 2; linarith) fun y h1 h2 ↦ ?_
      rcases ceSpace_cases y with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · linarith [show ceNegOne.val = -1 from rfl]
      · linarith [show ceZero.val = 0 from rfl]
      · have : (1 : ℝ) / (j + 2 : ℝ) ≤ 1 / 2 := by gcongr; linarith
        linarith [show (ceInv j).val = 1 / (j + 2 : ℝ) from rfl]
      · have hv : (ceNat j).val = (j + 2 : ℝ) := rfl
        have : m < j + 1 := by exact_mod_cast (by linarith : (m : ℝ) < j + 1)
        have : j < m + 1 := by exact_mod_cast (by linarith : (j : ℝ) < m + 1)
        exact congr_arg ceNat (by omega)

private lemma ceSpace_countable : Countable CeSpace :=
  Function.Surjective.countable (f := fun o : Option ℕ ↦ o.elim ceZero ceEnum) fun x ↦ by
    rcases ceSpace_eq_zero_or_mem_range x with rfl | ⟨k, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some k, rfl⟩

private lemma ceSpace_measure_eq_of_forall_enum {μ ν : Measure CeSpace}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ k : ℕ, μ.real {ceEnum k} = ν.real {ceEnum k}) : μ = ν := by
  have hsingle : ∀ k : ℕ, μ {ceEnum k} = ν {ceEnum k} := fun k ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp (h k)
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ ({ceEnum k} : Set CeSpace)) :=
    fun _ _ hij ↦ Set.disjoint_singleton.mpr fun heq ↦ hij (ceEnum_injective heq)
  have hunion : (⋃ k : ℕ, ({ceEnum k} : Set CeSpace)) = ({ceZero} : Set CeSpace)ᶜ := by
    ext x; simp only [mem_iUnion, mem_singleton_iff, mem_compl_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ ceEnum_ne_zero k, fun hne ↦ ?_⟩
    rcases ceSpace_eq_zero_or_mem_range x with rfl | ⟨k, rfl⟩
    · exact absurd rfl hne
    · exact ⟨k, rfl⟩
  have hcompl : μ ({ceZero} : Set CeSpace)ᶜ = ν ({ceZero} : Set CeSpace)ᶜ := by
    rw [← hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _),
      measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _)]
    exact tsum_congr hsingle
  have hzero : μ {ceZero} = ν {ceZero} := by
    have hμ : μ {ceZero} + μ ({ceZero} : Set CeSpace)ᶜ = 1 := by
      rw [measure_add_measure_compl (measurableSet_singleton _), measure_univ]
    have hν : ν {ceZero} + ν ({ceZero} : Set CeSpace)ᶜ = 1 := by
      rw [measure_add_measure_compl (measurableSet_singleton _), measure_univ]
    exact (ENNReal.add_left_inj (measure_ne_top ν _)).mp ((hcompl ▸ hμ).trans hν.symm)
  have : Countable CeSpace := ceSpace_countable
  refine Measure.ext_of_singleton fun x ↦ ?_
  rcases ceSpace_eq_zero_or_mem_range x with rfl | ⟨k, rfl⟩
  · exact hzero
  · exact hsingle k

private lemma ceMap_map_smul_add (μ ν : Measure CeSpace) (a b : ℝ≥0) :
    (a • μ + b • ν).map ceMap = a • μ.map ceMap + b • ν.map ceMap :=
  Measure.ext fun _ hs ↦ by simp [Measure.map_apply ceMap_continuous.measurable hs]

private lemma measureReal_smul_add_smul {μ ν : Measure CeSpace}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : ℝ≥0) (s : Set CeSpace) :
    (a • μ + b • ν).real s = (a : ℝ) * μ.real s + (b : ℝ) * ν.real s := by
  simp only [Measure.real, FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ s))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private noncomputable def cePen (R Q : Measure CeSpace) : ℝ :=
  (1 / 100 : ℝ) *
    ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) * (R.real {ceEnum k} - Q.real {ceEnum k}) ^ 2

private noncomputable def ceDiv (R Q : Measure CeSpace) : ℝ≥0∞ := by
  classical
  exact (if R.map ceMap = Q.map ceMap then 0 else ∞) + ENNReal.ofReal (cePen R Q)

private lemma ceWeight_summable : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) :=
  summable_geometric_two.comp_injective Nat.succ_injective

private lemma cePen_term_le (R Q : Measure CeSpace) [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q] (k : ℕ) :
    ((1 / 2 : ℝ) ^ (k + 1)) * (R.real {ceEnum k} - Q.real {ceEnum k}) ^ 2 ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
  have hsq : (R.real {ceEnum k} - Q.real {ceEnum k}) ^ 2 ≤ 1 := by
    nlinarith [measureReal_nonneg (μ := R) (s := {ceEnum k}),
      measureReal_nonneg (μ := Q) (s := {ceEnum k}),
      (measureReal_mono (μ := R) (subset_univ {ceEnum k})).trans_eq probReal_univ,
      (measureReal_mono (μ := Q) (subset_univ {ceEnum k})).trans_eq probReal_univ]
  exact mul_le_of_le_one_right (by positivity) hsq

private lemma cePen_summable (R Q : Measure CeSpace) [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q] :
    Summable fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1)) * (R.real {ceEnum k} - Q.real {ceEnum k}) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (cePen_term_le R Q) ceWeight_summable

private lemma cePen_nonneg (R Q : Measure CeSpace) : 0 ≤ cePen R Q :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)

private lemma cePen_le_inv100 (R Q : Measure CeSpace) [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q] : cePen R Q ≤ 1 / 100 := by
  unfold cePen
  have htsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; ring
    rw [h, tsum_mul_left, tsum_geometric_two]; norm_num
  linarith [htsum ▸
    Summable.tsum_le_tsum (cePen_term_le R Q) (cePen_summable R Q) ceWeight_summable]

private lemma sq_convex_le {a b : ℝ≥0} (hab : a + b = 1) (x₁ x₂ : ℝ) :
    ((a : ℝ) * x₁ + (b : ℝ) * x₂) ^ 2 ≤ (a : ℝ) * x₁ ^ 2 + (b : ℝ) * x₂ ^ 2 := by
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  nlinarith [mul_nonneg (mul_nonneg (NNReal.coe_nonneg a) (NNReal.coe_nonneg b))
    (sq_nonneg (x₁ - x₂))]

private lemma sq_convex_lt {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) :
    ((a : ℝ) * x₁ + (b : ℝ) * x₂) ^ 2 < (a : ℝ) * x₁ ^ 2 + (b : ℝ) * x₂ ^ 2 := by
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  nlinarith [mul_pos (mul_pos (show (0 : ℝ) < a by exact_mod_cast ha)
    (show (0 : ℝ) < b by exact_mod_cast hb)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

private lemma cePen_lincomb_rhs (R₁ R₂ Q₁ Q₂ : ProbabilityMeasure CeSpace) (a b : ℝ≥0) :
    (a : ℝ) * cePen (R₁ : Measure CeSpace) (Q₁ : Measure CeSpace) +
        (b : ℝ) * cePen (R₂ : Measure CeSpace) (Q₂ : Measure CeSpace) =
      (1 / 100 : ℝ) * ∑' k : ℕ, ((a : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) *
        ((R₁ : Measure CeSpace).real {ceEnum k} - (Q₁ : Measure CeSpace).real {ceEnum k}) ^ 2) +
        (b : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) *
        ((R₂ : Measure CeSpace).real {ceEnum k} -
          (Q₂ : Measure CeSpace).real {ceEnum k}) ^ 2)) := by
  unfold cePen
  rw [Summable.tsum_add ((cePen_summable R₁ Q₁).mul_left (a : ℝ))
      ((cePen_summable R₂ Q₂).mul_left (b : ℝ)), tsum_mul_left, tsum_mul_left]
  ring

private lemma cePen_convex_le (R₁ R₂ Q₁ Q₂ : ProbabilityMeasure CeSpace)
    {a b : ℝ≥0} (hab : a + b = 1) :
    cePen (a • (R₁ : Measure CeSpace) + b • (R₂ : Measure CeSpace))
        (a • (Q₁ : Measure CeSpace) + b • (Q₂ : Measure CeSpace)) ≤
      (a : ℝ) * cePen (R₁ : Measure CeSpace) (Q₁ : Measure CeSpace) +
        (b : ℝ) * cePen (R₂ : Measure CeSpace) (Q₂ : Measure CeSpace) := by
  have := isProbabilityMeasure_smul_add_smul (R₁ : Measure CeSpace) (R₂ : Measure CeSpace) hab
  have := isProbabilityMeasure_smul_add_smul (Q₁ : Measure CeSpace) (Q₂ : Measure CeSpace) hab
  rw [cePen_lincomb_rhs]; unfold cePen
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k ↦ ?_) (cePen_summable _ _)
    (((cePen_summable R₁ Q₁).mul_left (a : ℝ)).add ((cePen_summable R₂ Q₂).mul_left (b : ℝ))))
    (by norm_num)
  rw [measureReal_smul_add_smul, measureReal_smul_add_smul]
  set x₁ := (R₁ : Measure CeSpace).real {ceEnum k} - (Q₁ : Measure CeSpace).real {ceEnum k}
  set x₂ := (R₂ : Measure CeSpace).real {ceEnum k} - (Q₂ : Measure CeSpace).real {ceEnum k}
  have hlin : ((a : ℝ) * (R₁ : Measure CeSpace).real {ceEnum k} +
      (b : ℝ) * (R₂ : Measure CeSpace).real {ceEnum k}) -
      ((a : ℝ) * (Q₁ : Measure CeSpace).real {ceEnum k} +
      (b : ℝ) * (Q₂ : Measure CeSpace).real {ceEnum k}) = (a : ℝ) * x₁ + (b : ℝ) * x₂ := by ring
  rw [hlin]
  nlinarith [sq_convex_le hab x₁ x₂, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]

private lemma cePen_strictConvex_left (R₁ R₂ Q : ProbabilityMeasure CeSpace)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hne : R₁ ≠ R₂) :
    cePen (a • (R₁ : Measure CeSpace) + b • (R₂ : Measure CeSpace)) (Q : Measure CeSpace) <
      (a : ℝ) * cePen (R₁ : Measure CeSpace) (Q : Measure CeSpace) +
        (b : ℝ) * cePen (R₂ : Measure CeSpace) (Q : Measure CeSpace) := by
  have hdiff : ∃ k₀ : ℕ,
      (R₁ : Measure CeSpace).real {ceEnum k₀} ≠ (R₂ : Measure CeSpace).real {ceEnum k₀} := by
    by_contra hall; push Not at hall
    exact hne (ProbabilityMeasure.toMeasure_injective (ceSpace_measure_eq_of_forall_enum hall))
  obtain ⟨k₀, hk₀⟩ := hdiff
  let d : ProbabilityMeasure CeSpace → ℕ → ℝ :=
    fun R k ↦ (R : Measure CeSpace).real {ceEnum k} - (Q : Measure CeSpace).real {ceEnum k}
  have hlin : ∀ k, (a • (R₁ : Measure CeSpace) + b • (R₂ : Measure CeSpace)).real {ceEnum k} -
      (Q : Measure CeSpace).real {ceEnum k} = (a : ℝ) * d R₁ k + (b : ℝ) * d R₂ k := fun k ↦ by
    have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    rw [measureReal_smul_add_smul]; dsimp only [d]
    linear_combination (Q : Measure CeSpace).real {ceEnum k} * habR
  rw [cePen_lincomb_rhs]; unfold cePen
  refine mul_lt_mul_of_pos_left (Summable.tsum_lt_tsum_of_nonneg (i := k₀) (fun _ ↦ by positivity)
    (fun k ↦ ?_) ?_ (((cePen_summable R₁ Q).mul_left (a : ℝ)).add
      ((cePen_summable R₂ Q).mul_left (b : ℝ)))) (by norm_num)
  · rw [hlin k]
    nlinarith [sq_convex_le hab (d R₁ k) (d R₂ k),
      show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]
  · rw [hlin k₀]
    have hxne : d R₁ k₀ ≠ d R₂ k₀ := fun heq ↦ hk₀ (by dsimp only [d] at heq; linarith)
    nlinarith [sq_convex_lt ha hb hab hxne,
      show (0 : ℝ) < (1 / 2 : ℝ) ^ (k₀ + 1) by positivity]

private lemma continuous_measureReal_ceEnum (k : ℕ) :
    Continuous (fun R : ProbabilityMeasure CeSpace ↦ (R : Measure CeSpace).real {ceEnum k}) := by
  have hclopen : IsClopen ({ceEnum k} : Set CeSpace) :=
    ⟨isClosed_singleton, isOpen_singleton_ceEnum k⟩
  let f : CeSpace →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨({ceEnum k} : Set CeSpace).indicator (1 : CeSpace → ℝ),
        continuous_indicator (by rw [hclopen.frontier_eq]; exact fun _ h ↦ h.elim)
          continuousOn_const⟩
      1 (fun x y ↦ by
        simp only [ContinuousMap.coe_mk, dist_eq_norm, Real.norm_eq_abs]
        by_cases hx : x ∈ ({ceEnum k} : Set CeSpace) <;>
          by_cases hy : y ∈ ({ceEnum k} : Set CeSpace) <;>
          simp [Set.indicator, hx, hy])
  refine (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).congr fun R ↦ ?_
  change ∫ x, ({ceEnum k} : Set CeSpace).indicator (1 : CeSpace → ℝ) x ∂(R : Measure CeSpace) =
    (R : Measure CeSpace).real {ceEnum k}
  rw [integral_indicator_one (measurableSet_singleton _)]

private lemma cePen_continuous :
    Continuous fun p : ProbabilityMeasure CeSpace × ProbabilityMeasure CeSpace ↦
      cePen (p.1 : Measure CeSpace) (p.2 : Measure CeSpace) := by
  unfold cePen
  refine continuous_const.mul (continuous_tsum (fun k ↦ ?_) ceWeight_summable fun k p ↦ ?_)
  · exact continuous_const.mul
      (((continuous_measureReal_ceEnum k).comp continuous_fst |>.sub
        ((continuous_measureReal_ceEnum k).comp continuous_snd)).pow 2)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact cePen_term_le _ _ k

private lemma ceDiv_assumptionAD : AssumptionAD ceDiv := by
  classical
  have : PolishSpace CeSpace := polishSpace_ceSpace
  refine
    { isDivergence := (isDivergence_iff ceDiv).mpr fun R Q ↦ ?_
      convex := fun R₁ R₂ Q₁ Q₂ a b hab ↦ ?_
      lowerSemicontinuous := ?_
      isCompact_closure_sublevel := fun Q α ↦ ?_
      strictConvex_left := fun R₁ R₂ Q a b ha hb hab h₁ h₂ hne ↦ ?_ }
  · refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp [ceDiv, cePen]⟩
    unfold ceDiv at h0
    have hpen : cePen (R : Measure CeSpace) (Q : Measure CeSpace) = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp (add_eq_zero.mp h0).2) (cePen_nonneg _ _)
    have htsum0 : ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) *
        ((R : Measure CeSpace).real {ceEnum k} - (Q : Measure CeSpace).real {ceEnum k}) ^ 2 = 0 :=
      (mul_eq_zero.mp hpen).resolve_left (by norm_num)
    refine ProbabilityMeasure.toMeasure_injective (ceSpace_measure_eq_of_forall_enum fun k ↦ ?_)
    have hk0 : ((1 / 2 : ℝ) ^ (k + 1)) *
        ((R : Measure CeSpace).real {ceEnum k} - (Q : Measure CeSpace).real {ceEnum k}) ^ 2 = 0 :=
      le_antisymm (htsum0 ▸ Summable.le_tsum (cePen_summable R Q) k (fun _ _ ↦ by positivity))
        (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left (by positivity)))
  · rcases eq_or_ne a 0 with rfl | ha0
    · have hb1 : b = 1 := by simpa using hab
      subst hb1; simp
    rcases eq_or_ne b 0 with rfl | hb0
    · have ha1 : a = 1 := by simpa using hab
      subst ha1; simp
    have ha_pos : (0 : ℝ≥0∞) < (a : ℝ≥0∞) := by exact_mod_cast pos_iff_ne_zero.mpr ha0
    have hb_pos : (0 : ℝ≥0∞) < (b : ℝ≥0∞) := by exact_mod_cast pos_iff_ne_zero.mpr hb0
    by_cases h1 : (R₁ : Measure CeSpace).map ceMap = (Q₁ : Measure CeSpace).map ceMap
    · by_cases h2 : (R₂ : Measure CeSpace).map ceMap = (Q₂ : Measure CeSpace).map ceMap
      · have hmix : (a • (R₁ : Measure CeSpace) + b • (R₂ : Measure CeSpace)).map ceMap =
            (a • (Q₁ : Measure CeSpace) + b • (Q₂ : Measure CeSpace)).map ceMap := by
          rw [ceMap_map_smul_add, ceMap_map_smul_add, h1, h2]
        simp only [ceDiv, h1, h2, hmix, ↓reduceIte, zero_add]
        rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg a), ← ENNReal.ofReal_mul (NNReal.coe_nonneg b),
          ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (cePen_nonneg _ _))
            (mul_nonneg (NNReal.coe_nonneg b) (cePen_nonneg _ _))]
        exact ENNReal.ofReal_le_ofReal (cePen_convex_le R₁ R₂ Q₁ Q₂ hab)
      · have htop : ceDiv (R₂ : Measure CeSpace) (Q₂ : Measure CeSpace) = ∞ := by simp [ceDiv, h2]
        rw [htop, ENNReal.mul_top hb_pos.ne', add_top]; exact le_top
    · have htop : ceDiv (R₁ : Measure CeSpace) (Q₁ : Measure CeSpace) = ∞ := by simp [ceDiv, h1]
      rw [htop, ENNReal.mul_top ha_pos.ne', top_add]; exact le_top
  · have h1 : LowerSemicontinuous fun p : ProbabilityMeasure CeSpace × ProbabilityMeasure CeSpace ↦
        if (p.1 : Measure CeSpace).map ceMap = (p.2 : Measure CeSpace).map ceMap then
          (0 : ℝ≥0∞) else ∞ := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro y
      rcases eq_or_ne y ∞ with rfl | hy
      · convert isClosed_univ; ext; simp
      · have hpre : (fun p : ProbabilityMeasure CeSpace × ProbabilityMeasure CeSpace ↦
            if (p.1 : Measure CeSpace).map ceMap = (p.2 : Measure CeSpace).map ceMap then
              (0 : ℝ≥0∞) else ∞) ⁻¹' Iic y =
            {p : ProbabilityMeasure CeSpace × ProbabilityMeasure CeSpace |
              p.1.map ceMap = p.2.map ceMap} := by
          ext p; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
          have heq : (p.1 : Measure CeSpace).map ceMap = (p.2 : Measure CeSpace).map ceMap ↔
              p.1.map ceMap = p.2.map ceMap := by
            rw [← ProbabilityMeasure.toMeasure_injective.eq_iff,
              ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
          by_cases h : (p.1 : Measure CeSpace).map ceMap = (p.2 : Measure CeSpace).map ceMap
          · simp [h, heq.mp h]
          · simp [h, mt heq.mpr h, hy]
        rw [hpre]
        have hcmap := ProbabilityMeasure.continuous_map ceMap_continuous
        exact isClosed_eq (hcmap.comp continuous_fst) (hcmap.comp continuous_snd)
    exact h1.add (ENNReal.continuous_ofReal.comp cePen_continuous).lowerSemicontinuous
  · let _ := TopologicalSpace.upgradeIsCompletelyMetrizable CeSpace
    refine isCompact_closure_of_isTightMeasureSet ?_
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let tail : ℕ → Set CeSpace := fun N ↦ {x : CeSpace | ∃ n ≥ N, x = ceInv n}
    have htail_meas : ∀ N, MeasurableSet (tail N) := fun N ↦ by
      have : tail N = ⋃ n ≥ N, ({ceInv n} : Set CeSpace) := by ext x; simp [tail]
      rw [this]; exact MeasurableSet.biUnion (to_countable _) (fun _ _ ↦ measurableSet_singleton _)
    have htail_anti : Antitone tail := fun _ _ hN _ ⟨n, hn, hx⟩ ↦ ⟨n, hN.trans hn, hx⟩
    have htail_inter : (⋂ N : ℕ, tail N) = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, tail, mem_ofPred_eq]
      by_cases hx : ∃ n, x = ceInv n
      · obtain ⟨n, rfl⟩ := hx
        exact ⟨n + 1, fun ⟨m, hm, heq⟩ ↦ by have := ceInv_inj heq; omega⟩
      · exact ⟨0, fun ⟨n, _, h⟩ ↦ hx ⟨n, h⟩⟩
    have htend : Tendsto (fun N ↦ ((Q : Measure CeSpace).map ceMap) (tail N)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := (Q : Measure CeSpace).map ceMap)
        (fun N ↦ (htail_meas N).nullMeasurableSet) htail_anti ⟨0, measure_ne_top _ _⟩
      rwa [htail_inter, measure_empty] at h
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    let K : Set CeSpace := ({ceNegOne, ceZero} : Set CeSpace) ∪ range ceInv ∪ (ceNat '' (Iio N))
    have hK_comp : IsCompact K := by
      have hinv_tend : Tendsto ceInv atTop (𝓝 ceZero) := tendsto_subtype_rng.mpr
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hK_eq : K = insert ceNegOne (insert ceZero (range ceInv)) ∪ (ceNat '' (Iio N)) := by
        ext x; simp [K]; tauto
      rw [hK_eq]
      exact (hinv_tend.isCompact_insert_range.insert ceNegOne).union
        ((finite_lt_nat N).isCompact.image continuous_of_discreteTopology)
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    have hmap : (R : Measure CeSpace).map ceMap = (Q : Measure CeSpace).map ceMap := by
      by_contra hne
      have htop : ceDiv (R : Measure CeSpace) (Q : Measure CeSpace) = ∞ := by simp [ceDiv, hne]
      rw [mem_ofPred_eq, htop] at hR; exact ENNReal.coe_ne_top (top_unique hR)
    have hsub : Kᶜ ⊆ ceMap ⁻¹' (tail N) := fun x hx ↦ by
      rcases ceSpace_cases x with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact absurd (Or.inl (Or.inl (Or.inl rfl))) hx
      · exact absurd (Or.inl (Or.inl (Or.inr rfl))) hx
      · exact absurd (Or.inl (Or.inr ⟨n, rfl⟩)) hx
      · exact ⟨n, by by_contra hlt; exact hx (Or.inr ⟨n, Nat.lt_of_not_ge hlt, rfl⟩), ceMap_nat n⟩
    calc (R : Measure CeSpace) Kᶜ
        ≤ (R : Measure CeSpace) (ceMap ⁻¹' (tail N)) := measure_mono hsub
      _ = ((R : Measure CeSpace).map ceMap) (tail N) :=
          (Measure.map_apply ceMap_continuous.measurable (htail_meas N)).symm
      _ = ((Q : Measure CeSpace).map ceMap) (tail N) := by rw [hmap]
      _ ≤ ε := hN.le
  · have h1 : (R₁ : Measure CeSpace).map ceMap = (Q : Measure CeSpace).map ceMap := by
      by_contra hne; exact h₁ (by simp [ceDiv, hne])
    have h2 : (R₂ : Measure CeSpace).map ceMap = (Q : Measure CeSpace).map ceMap := by
      by_contra hne; exact h₂ (by simp [ceDiv, hne])
    have hmix : (a • (R₁ : Measure CeSpace) + b • (R₂ : Measure CeSpace)).map ceMap =
        (Q : Measure CeSpace).map ceMap := by
      rw [ceMap_map_smul_add, h1, h2, ← add_smul, hab, one_smul]
    simp only [ceDiv, h1, h2, hmix, ↓reduceIte, zero_add]
    rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg a), ← ENNReal.ofReal_mul (NNReal.coe_nonneg b),
      ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (cePen_nonneg _ _))
        (mul_nonneg (NNReal.coe_nonneg b) (cePen_nonneg _ _))]
    have hstrict := cePen_strictConvex_left R₁ R₂ Q ha hb hab hne
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (cePen_nonneg _ _) hstrict)).mpr hstrict

/-- **Erratum counterexample for Theorem 2.3(2)**: There exist a Polish Borel space `X`, a
continuous ground cost `c` whose transport cost satisfies `AssumptionAT`, and a divergence `D`
satisfying `AssumptionAD` (fixed-`Q` sublevel precompactness), such that `(P, Q) ↦ proxCostOTDiv
c D 1 P Q` fails to be jointly weakly lower semicontinuous. -/
theorem counterexample_joint_lsc_assumptionAD :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PolishSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (c : X × X → ℝ≥0∞) (D : Measure X → Measure X → ℝ≥0∞),
      AssumptionAT (TauCeti.transportCost c) ∧ AssumptionAD D ∧
      ¬ LowerSemicontinuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
        proxCostOTDiv c D 1 (p.1 : Measure X) (p.2 : Measure X)) := by
  have : PolishSpace CeSpace := polishSpace_ceSpace
  refine ⟨CeSpace, inferInstance, polishSpace_ceSpace, inferInstance, inferInstance,
    ceCost, ceDiv,
    transportCost_assumptionAT ceCost_continuous.lowerSemicontinuous ceCost_eq_zero_iff,
    ceDiv_assumptionAD, ?_⟩
  intro hlsc
  let P₀ : ProbabilityMeasure CeSpace := diracProba ceNegOne
  let Q₀ : ProbabilityMeasure CeSpace := diracProba ceZero
  let Qn : ℕ → ProbabilityMeasure CeSpace := fun n ↦ diracProba (ceInv n)
  have hval0 : proxCostOTDiv ceCost ceDiv 1 (P₀ : Measure CeSpace) (Q₀ : Measure CeSpace) =
      ENNReal.ofReal (1 / 2) := by
    rw [proxCostOTDiv_def]
    refine le_antisymm ?_ ?_
    · calc proxOTDiv (TauCeti.transportCost ceCost) ceDiv 1
              (P₀ : Measure CeSpace) (Q₀ : Measure CeSpace)
          ≤ TauCeti.transportCost ceCost (P₀ : Measure CeSpace) (Q₀ : Measure CeSpace) +
              ((1 : ℝ≥0) : ℝ≥0∞) * ceDiv (Q₀ : Measure CeSpace) (Q₀ : Measure CeSpace) :=
            proxOTDiv_le Q₀
        _ = ceCost (ceNegOne, ceZero) := by
            rw [ceDiv_assumptionAD.isDivergence.self Q₀, mul_zero, add_zero]
            exact TauCeti.transportCost_dirac_dirac ceCost_continuous.measurable ceNegOne ceZero
        _ = ENNReal.ofReal (1 / 2) := by simp [ceCost, ceNegOne, ceZero]; norm_num
    · rw [le_proxOTDiv_iff]
      intro R
      by_cases hmap : (R : Measure CeSpace).map ceMap = (Q₀ : Measure CeSpace).map ceMap
      · have hpre : ceMap ⁻¹' ({ceZero} : Set CeSpace) = {ceZero} := by
          ext x; simp only [mem_preimage, mem_singleton_iff]
          rcases ceSpace_cases x with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
          · rw [ceMap_negOne]
          · simp [ceMap_zero]
          · rw [ceMap_inv]
          · rw [ceMap_nat]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have hv : 1 / (n + 2 : ℝ) = 0 := congr_arg Subtype.val h
              linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
            · have hv : (n : ℝ) + 2 = 0 := congr_arg Subtype.val h; linarith
        have hR0 : (R : Measure CeSpace) {ceZero} = 1 := by
          have h1 : ((R : Measure CeSpace).map ceMap) {ceZero} =
              ((Q₀ : Measure CeSpace).map ceMap) {ceZero} := by rw [hmap]
          rw [Measure.map_apply ceMap_continuous.measurable (measurableSet_singleton _),
            Measure.map_apply ceMap_continuous.measurable (measurableSet_singleton _), hpre] at h1
          simpa [Q₀] using h1
        have hReq : (R : Measure CeSpace) = Measure.dirac ceZero := by
          refine ceSpace_measure_eq_of_forall_enum fun k ↦ ?_
          have hdisj : ({ceEnum k} : Set CeSpace) ⊆ ({ceZero} : Set CeSpace)ᶜ := by
            intro x hx; rw [mem_singleton_iff] at hx; subst hx; exact ceEnum_ne_zero k
          have hcompl : (R : Measure CeSpace) ({ceZero} : Set CeSpace)ᶜ = 0 := by
            have := measure_add_measure_compl (μ := (R : Measure CeSpace))
              (measurableSet_singleton ceZero)
            rw [measure_univ, hR0] at this
            exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using this)
          have hRk : (R : Measure CeSpace) {ceEnum k} = 0 :=
            le_antisymm ((measure_mono hdisj).trans_eq hcompl) zero_le
          have hDk : (Measure.dirac ceZero : Measure CeSpace) {ceEnum k} = 0 := by
            rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [ceEnum_ne_zero k]
          simp [Measure.real, hRk, hDk]
        have hcost : TauCeti.transportCost ceCost (P₀ : Measure CeSpace) (R : Measure CeSpace) =
            ENNReal.ofReal (1 / 2) := by
          rw [hReq]
          change TauCeti.transportCost ceCost (Measure.dirac ceNegOne) (Measure.dirac ceZero) = _
          rw [TauCeti.transportCost_dirac_dirac ceCost_continuous.measurable]
          simp [ceCost, ceNegOne, ceZero]; norm_num
        exact hcost ▸ le_self_add
      · have htop : ceDiv (R : Measure CeSpace) (Q₀ : Measure CeSpace) = ∞ := by simp [ceDiv, hmap]
        rw [htop, ENNReal.coe_one, one_mul, add_top]; exact le_top
  have hQtend : Tendsto Qn atTop (𝓝 Q₀) := by
    have hinv : Tendsto ceInv atTop (𝓝 ceZero) := tendsto_subtype_rng.mpr
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact (tendsto_diracProba_iff_tendsto (L := atTop.map ceInv) (x := ceZero)).mpr
      (by simpa [Tendsto, Filter.map_id] using hinv)
  have hle_n : ∀ n : ℕ,
      proxCostOTDiv ceCost ceDiv 1 (P₀ : Measure CeSpace) (Qn n : Measure CeSpace) ≤
        ENNReal.ofReal ((n + 3 : ℝ) / (1 + (n + 3 : ℝ) ^ 2)) + ENNReal.ofReal (1 / 100) := by
    intro n
    rw [proxCostOTDiv_def]
    let Rn : ProbabilityMeasure CeSpace := diracProba (ceNat n)
    have hmap : (Rn : Measure CeSpace).map ceMap = (Qn n : Measure CeSpace).map ceMap := by
      change (Measure.dirac (ceNat n)).map ceMap = (Measure.dirac (ceInv n)).map ceMap
      rw [Measure.map_dirac' ceMap_continuous.measurable,
        Measure.map_dirac' ceMap_continuous.measurable, ceMap_nat, ceMap_inv]
    have hcost : TauCeti.transportCost ceCost (P₀ : Measure CeSpace) (Rn : Measure CeSpace) =
        ENNReal.ofReal ((n + 3 : ℝ) / (1 + (n + 3 : ℝ) ^ 2)) := by
      change TauCeti.transportCost ceCost (Measure.dirac ceNegOne) (Measure.dirac (ceNat n)) = _
      rw [TauCeti.transportCost_dirac_dirac ceCost_continuous.measurable]
      unfold ceCost; congr 1
      have hsub : ceNegOne.val - (ceNat n).val = -((n : ℝ) + 3) := by simp [ceNegOne, ceNat]; ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity), neg_sq]
    have hdiv :
        ceDiv (Rn : Measure CeSpace) (Qn n : Measure CeSpace) ≤ ENNReal.ofReal (1 / 100) := by
      simp only [ceDiv, hmap, ↓reduceIte, zero_add]
      exact ENNReal.ofReal_le_ofReal (cePen_le_inv100 _ _)
    calc proxOTDiv (TauCeti.transportCost ceCost) ceDiv 1
            (P₀ : Measure CeSpace) (Qn n : Measure CeSpace)
        ≤ TauCeti.transportCost ceCost (P₀ : Measure CeSpace) (Rn : Measure CeSpace) +
            ((1 : ℝ≥0) : ℝ≥0∞) * ceDiv (Rn : Measure CeSpace) (Qn n : Measure CeSpace) :=
          proxOTDiv_le Rn
      _ ≤ ENNReal.ofReal ((n + 3 : ℝ) / (1 + (n + 3 : ℝ) ^ 2)) + ENNReal.ofReal (1 / 100) := by
          rw [hcost, ENNReal.coe_one, one_mul]; gcongr
  have hlt : ENNReal.ofReal (1 / 4) <
      proxCostOTDiv ceCost ceDiv 1 (P₀ : Measure CeSpace) (Q₀ : Measure CeSpace) := by
    rw [hval0]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_const_nhds.prodMk_nhds hQtend).eventually (hlsc (P₀, Q₀) _ hlt))
  let n := max N 10
  have hupper : proxCostOTDiv ceCost ceDiv 1 (P₀ : Measure CeSpace) (Qn n : Measure CeSpace) ≤
      ENNReal.ofReal (1 / 4) := by
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 10
    have hfrac : (n + 3 : ℝ) / (1 + (n + 3 : ℝ) ^ 2) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc proxCostOTDiv ceCost ceDiv 1 (P₀ : Measure CeSpace) (Qn n : Measure CeSpace)
        ≤ ENNReal.ofReal ((n + 3 : ℝ) / (1 + (n + 3 : ℝ) ^ 2)) + ENNReal.ofReal (1 / 100) :=
          hle_n n
      _ = ENNReal.ofReal ((n + 3 : ℝ) / (1 + (n + 3 : ℝ) ^ 2) + 1 / 100) :=
          (ENNReal.ofReal_add (by positivity) (by norm_num)).symm
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal (by linarith)
  exact not_lt_of_ge hupper (hN n (le_max_left N 10))

end Counterexample

section Interpolation

private lemma le_inv_succ_mul_of_nat_mul_le {m : ℕ} {x c : ℝ≥0∞}
    (h : ((m + 1 : ℕ) : ℝ≥0∞) * x ≤ c) : x ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * c := by
  have hne0 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.succ_pos m).ne'
  calc x = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((m + 1 : ℕ) : ℝ≥0∞) * x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * c := by gcongr

/-- **Theorem 2.8(1) (`thm:interpolation`, monotonicity)**: The scaled divergence
`ε ↦ ε⁻¹ * proxOTDiv T D ε P Q` is antitone on `(0, ∞)` (i.e., increasing as `ε ↘ 0`). -/
theorem antitoneOn_inv_mul_proxOTDiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Measure X → Measure Y → ℝ≥0∞) (D : Measure Y → Measure Y → ℝ≥0∞)
    (P : Measure X) (Q : Measure Y) :
    AntitoneOn (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)⁻¹ * proxOTDiv T D ε P Q) (Ioi (0 : ℝ≥0)) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  dsimp only
  by_cases hne : Nonempty (ProbabilityMeasure Y)
  · rw [inv_mul_proxOTDiv hε₁, inv_mul_proxOTDiv hε₂]
    exact iInf_mono fun R ↦ by gcongr
  · rw [not_nonempty_iff] at hne
    simp only [proxOTDiv_def, iInf_of_empty]
    rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top),
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)]

/-- **Theorem 2.8(1) (`thm:interpolation`, limit as `ε ↘ 0`)**: Under `AssumptionAT T` and
`AssumptionAD D` on a Polish Borel space `X`, `ε⁻¹ * proxOTDiv T D ε P Q → D P Q` as `ε ↘ 0`
(handling both finite and infinite `D P Q`). -/
theorem tendsto_inv_mul_proxOTDiv_zero {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} (hT : AssumptionAT T) (hD : AssumptionAD D)
    (P Q : ProbabilityMeasure X) :
    Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)⁻¹ * proxOTDiv T D ε (P : Measure X) (Q : Measure X))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (D (P : Measure X) (Q : Measure X))) := by
  have : Nonempty (ProbabilityMeasure X) := ⟨P⟩
  have hle_D : ∀ ε : ℝ≥0, 0 < ε →
      (ε : ℝ≥0∞)⁻¹ * proxOTDiv T D ε (P : Measure X) (Q : Measure X) ≤
        D (P : Measure X) (Q : Measure X) := fun ε hε ↦ by
    have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
    have hmin := (proxOTDiv_le_min hT.isDivergence hD.isDivergence ε P Q).trans (min_le_right _ _)
    calc (ε : ℝ≥0∞)⁻¹ * proxOTDiv T D ε (P : Measure X) (Q : Measure X)
        ≤ (ε : ℝ≥0∞)⁻¹ * ((ε : ℝ≥0∞) * D (P : Measure X) (Q : Measure X)) := by gcongr
      _ = D (P : Measure X) (Q : Measure X) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 ENNReal.coe_ne_top, one_mul]
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha_ne : a ≠ ∞ := ne_top_of_lt ha
    suffices hex : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧
        a < (ε₀ : ℝ≥0∞)⁻¹ * proxOTDiv T D ε₀ (P : Measure X) (Q : Measure X) by
      obtain ⟨ε₀, hε₀, hgt⟩ := hex
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact lt_of_lt_of_le hgt
        (antitoneOn_inv_mul_proxOTDiv T D (P : Measure X) (Q : Measure X) hε.1 hε₀ hε.2.le)
    by_contra hall; push Not at hall
    let εn : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have hεn_pos : ∀ n, 0 < εn n := fun n ↦ inv_pos.mpr (by exact_mod_cast Nat.succ_pos n)
    have hRn_ex : ∀ n : ℕ, ∃ R : ProbabilityMeasure X,
        ((εn n : ℝ≥0∞)⁻¹ * T (P : Measure X) (R : Measure X) +
          D (R : Measure X) (Q : Measure X)) < a + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
      rw [← iInf_lt_iff, ← inv_mul_proxOTDiv (hεn_pos n)]
      exact lt_of_le_of_lt (hall (εn n) (hεn_pos n))
        (ENNReal.lt_add_right ha_ne (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne')
    choose Rn hRn using hRn_ex
    set α : ℝ≥0 := (a + 1).toNNReal
    have hα_eq : (α : ℝ≥0∞) = a + 1 :=
      ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨ha_ne, ENNReal.one_ne_top⟩)
    have hsub : ∀ n : ℕ, Rn n ∈ closure {R : ProbabilityMeasure X |
        D (R : Measure X) (Q : Measure X) ≤ (α : ℝ≥0∞)} := fun n ↦ subset_closure <| by
      change D (Rn n : Measure X) (Q : Measure X) ≤ (α : ℝ≥0∞)
      rw [hα_eq]
      exact le_add_self.trans ((hRn n).le.trans (by gcongr; exact inv_nat_succ_le_one n))
    obtain ⟨Rstar, -, φ, hφ_mono, hφ_tend⟩ :=
      (hD.isCompact_closure_sublevel Q α).isSeqCompact hsub
    have hT_le : ∀ n : ℕ, T (P : Measure X) (Rn (φ n) : Measure X) ≤
        ((φ n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (a + 1) := fun n ↦ le_inv_succ_mul_of_nat_mul_le <| by
      have hε_eq : ((εn (φ n) : ℝ≥0∞)⁻¹) = ((φ n + 1 : ℕ) : ℝ≥0∞) := by simp [εn]
      rw [← hε_eq]
      exact le_self_add.trans ((hRn (φ n)).le.trans (by gcongr; exact inv_nat_succ_le_one (φ n)))
    have hTRstar : T (P : Measure X) (Rstar : Measure X) = 0 :=
      le_antisymm (le_of_lsc_tendsto_bound
        (hT.lowerSemicontinuous.comp (continuous_const.prodMk continuous_id)) hφ_tend
        (tendsto_inv_succ_mul_const hφ_mono (ENNReal.add_ne_top.mpr ⟨ha_ne, ENNReal.one_ne_top⟩))
        hT_le) zero_le
    have hRstar_eq : P = Rstar := ((isDivergence_iff T).mp hT.isDivergence P Rstar).1 hTRstar
    have hD_le : D (Rstar : Measure X) (Q : Measure X) ≤ a :=
      le_of_lsc_tendsto_add_inv
        (hD.lowerSemicontinuous.comp (continuous_id.prodMk continuous_const)) hφ_tend hφ_mono
        fun n ↦ le_trans le_add_self (hRn (φ n)).le
    exact not_lt_of_ge (hRstar_eq ▸ hD_le) ha
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lt_of_le_of_lt (hle_D ε hε) hb

/-- **Theorem 2.8(2) (`thm:interpolation`, limit as `ε ↗ ∞`)**: Under `AssumptionAT T` and
`AssumptionAD D` on a Polish Borel space `X`, `proxOTDiv T D ε P Q → T P Q` as `ε → ∞`
(handling both finite and infinite `T P Q`). -/
theorem tendsto_proxOTDiv_atTop {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T D : Measure X → Measure X → ℝ≥0∞} (hT : AssumptionAT T) (hD : AssumptionAD D)
    (P Q : ProbabilityMeasure X) :
    Tendsto (fun ε : ℝ≥0 ↦ proxOTDiv T D ε (P : Measure X) (Q : Measure X))
      atTop (𝓝 (T (P : Measure X) (Q : Measure X))) := by
  have hle_T : ∀ ε : ℝ≥0,
      proxOTDiv T D ε (P : Measure X) (Q : Measure X) ≤ T (P : Measure X) (Q : Measure X) :=
    fun ε ↦ (proxOTDiv_le_min hT.isDivergence hD.isDivergence ε P Q).trans (min_le_left _ _)
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun ε ↦ lt_of_le_of_lt (hle_T ε) hb⟩
  have ha_ne : a ≠ ∞ := ne_top_of_lt ha
  suffices hex : ∃ ε₀ : ℝ≥0, a < proxOTDiv T D ε₀ (P : Measure X) (Q : Measure X) by
    obtain ⟨ε₀, hgt⟩ := hex
    filter_upwards [eventually_ge_atTop ε₀] with ε hε
    exact lt_of_lt_of_le hgt (proxOTDiv_mono_eps T D (P : Measure X) (Q : Measure X) hε)
  by_contra hall; push Not at hall
  have hRn_ex : ∀ n : ℕ, ∃ R : ProbabilityMeasure X,
      T (P : Measure X) (R : Measure X) +
        (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * D (R : Measure X) (Q : Measure X) <
          a + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    rw [← proxOTDiv_lt_iff]
    exact lt_of_le_of_lt (hall ((n + 1 : ℕ) : ℝ≥0))
      (ENNReal.lt_add_right ha_ne (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne')
  choose Rn hRn using hRn_ex
  set α : ℝ≥0 := (a + 1).toNNReal
  have hα_eq : (α : ℝ≥0∞) = a + 1 :=
    ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨ha_ne, ENNReal.one_ne_top⟩)
  have hsub : ∀ n : ℕ, Rn n ∈ closure {R : ProbabilityMeasure X |
      D (R : Measure X) (Q : Measure X) ≤ (α : ℝ≥0∞)} := fun n ↦ subset_closure <| by
    change D (Rn n : Measure X) (Q : Measure X) ≤ (α : ℝ≥0∞)
    rw [hα_eq]
    have h1le : (1 : ℝ≥0∞) ≤ (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos n
    calc D (Rn n : Measure X) (Q : Measure X)
        = 1 * D (Rn n : Measure X) (Q : Measure X) := (one_mul _).symm
      _ ≤ (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * D (Rn n : Measure X) (Q : Measure X) := by gcongr
      _ ≤ a + 1 := le_add_self.trans ((hRn n).le.trans (by gcongr; exact inv_nat_succ_le_one n))
  obtain ⟨Rstar, -, φ, hφ_mono, hφ_tend⟩ :=
    (hD.isCompact_closure_sublevel Q α).isSeqCompact hsub
  have hD_le : ∀ n : ℕ, D (Rn (φ n) : Measure X) (Q : Measure X) ≤
      ((φ n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (a + 1) := fun n ↦ le_inv_succ_mul_of_nat_mul_le <| by
    have hcoe : (((φ n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) = ((φ n + 1 : ℕ) : ℝ≥0∞) := by simp
    rw [← hcoe]
    exact le_add_self.trans ((hRn (φ n)).le.trans (by gcongr; exact inv_nat_succ_le_one (φ n)))
  have hDRstar : D (Rstar : Measure X) (Q : Measure X) = 0 :=
    le_antisymm (le_of_lsc_tendsto_bound
      (hD.lowerSemicontinuous.comp (continuous_id.prodMk continuous_const)) hφ_tend
      (tendsto_inv_succ_mul_const hφ_mono (ENNReal.add_ne_top.mpr ⟨ha_ne, ENNReal.one_ne_top⟩))
      hD_le) zero_le
  have hRstar_eq : Rstar = Q := ((isDivergence_iff D).mp hD.isDivergence Rstar Q).1 hDRstar
  have hT_le : T (P : Measure X) (Rstar : Measure X) ≤ a :=
    le_of_lsc_tendsto_add_inv
      (hT.lowerSemicontinuous.comp (continuous_const.prodMk continuous_id)) hφ_tend hφ_mono
      fun n ↦ le_trans le_self_add (hRn (φ n)).le
  exact not_lt_of_ge (hRstar_eq ▸ hT_le) ha

end Interpolation

section DynamicFormulation

private lemma proxWassersteinDiv_le_continuityEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (D : Measure E → Measure E → ℝ≥0∞) (ε : ℝ≥0)
    (P Q : Measure E) [IsProbabilityMeasure P]
    {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    (hce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1)
    (hν : ContinuousOn ν (Icc 0 1)) (h0 : (ν 0 : Measure E) = P)
    (h1 : IsProbabilityMeasure (ν 1 : Measure E)) :
    proxWassersteinDiv p D ε P Q ≤
      (ε : ℝ≥0∞) * D (ν 1 : Measure E) Q +
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂(ν t : Measure E) := by
  have : IsProbabilityMeasure (ν 0 : Measure E) := h0.symm ▸ inferInstance
  have hbb := hce.wassersteinEDist_rpow_le hν zero_le_one hp.le hp_top
  simp only [sub_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul, h0] at hbb
  let R : ProbabilityMeasure E := ⟨(ν 1 : Measure E), h1⟩
  rw [proxWassersteinDiv_def]
  calc proxOTDiv (fun μ ν ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal) D ε P Q
      ≤ TauCeti.wassersteinEDist p P (R : Measure E) ^ p.toReal +
          (ε : ℝ≥0∞) * D (R : Measure E) Q := proxOTDiv_le R
    _ = (ε : ℝ≥0∞) * D (ν 1 : Measure E) Q +
          TauCeti.wassersteinEDist p P (ν 1 : Measure E) ^ p.toReal := add_comm _ _
    _ ≤ (ε : ℝ≥0∞) * D (ν 1 : Measure E) Q +
          ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂(ν t : Measure E) := by gcongr

/-- **Theorem 2.9 (`thm:dynamic:pot`, infimum form)**: On a finite-dimensional real normed space
`E`, for `1 < p < ∞`, the proximal `p`-Wasserstein divergence admits the dynamic Benamou-Brenier
representation as the infimum of `ε D(ν₁ ‖ Q) + ∫₀¹ ∫ ‖vₜ(x)‖^p dνₜ(x) dt` over narrowly
continuous solutions of the continuity equation starting at `P`. -/
theorem proxWassersteinDiv_eq_sInf_continuityEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (D : Measure E → Measure E → ℝ≥0∞) (ε : ℝ≥0)
    (P Q : Measure E) [IsProbabilityMeasure P] :
    proxWassersteinDiv p D ε P Q =
      sInf {A : ℝ≥0∞ | ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
        TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 ∧
          ContinuousOn ν (Icc 0 1) ∧
          (ν 0 : Measure E) = P ∧
          IsProbabilityMeasure (ν 1 : Measure E) ∧
          A = (ε : ℝ≥0∞) * D (ν 1 : Measure E) Q +
            ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂(ν t : Measure E)} := by
  refine le_antisymm (le_sInf fun A ⟨_, _, hce, hν, h0, h1, hA⟩ ↦
      hA ▸ proxWassersteinDiv_le_continuityEquation hp hp_top D ε P Q hce hν h0 h1) ?_
  rw [proxWassersteinDiv_def, proxOTDiv_def]
  refine le_iInf fun R ↦ ?_
  rw [TauCeti.wassersteinEDist_rpow_eq_sInf_lintegral_isContinuityEquation hp.le hp_top]
  set S_R : Set ℝ≥0∞ := {A | ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
    TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 ∧
      ContinuousOn ν (Icc 0 1) ∧ (ν 0 : Measure E) = P ∧ (ν 1 : Measure E) = (R : Measure E) ∧
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂(ν t : Measure E) = A}
  by_cases hne : S_R.Nonempty
  · rw [show sInf S_R = ⨅ A ∈ S_R, A from sInf_eq_iInf, ENNReal.iInf_add]
    refine le_iInf fun A ↦ ?_
    by_cases hA : A ∈ S_R
    · simp only [hA, iInf_pos]
      obtain ⟨ν, v, hce, hν, h0, h1, hact⟩ := hA
      exact sInf_le ⟨ν, v, hce, hν, h0, h1.symm ▸ R.prop, by rw [h1, hact, add_comm]⟩
    · simp [hA]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty, top_add]
    exact le_top

/-- **Theorem 2.9 (`thm:dynamic:pot`, attained minimum)**: Under `AssumptionAD D`, `ε > 0`, and
finiteness `proxWassersteinDiv p D ε P Q ≠ ∞`, the dynamic Benamou-Brenier infimum is attained
by a narrowly continuous solution of the continuity equation ending at the proximal minimizer. -/
theorem isLeast_proxWassersteinDiv_continuityEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {D : Measure E → Measure E → ℝ≥0∞} (hD : AssumptionAD D)
    {ε : ℝ≥0} (hε : 0 < ε)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : proxWassersteinDiv p D ε P Q ≠ ∞) :
    IsLeast {A : ℝ≥0∞ | ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
        TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 ∧
          ContinuousOn ν (Icc 0 1) ∧
          (ν 0 : Measure E) = P ∧
          IsProbabilityMeasure (ν 1 : Measure E) ∧
          A = (ε : ℝ≥0∞) * D (ν 1 : Measure E) Q +
            ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂(ν t : Measure E)}
      (proxWassersteinDiv p D ε P Q) := by
  refine ⟨?_, fun A ⟨_, _, hce, hν, h0, h1, hA⟩ ↦
      hA ▸ proxWassersteinDiv_le_continuityEquation hp hp_top D ε P Q hce hν h0 h1⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hT := wasserstein_assumptionAT (X := E) hp0 hp_top
  let P' : ProbabilityMeasure E := ⟨P, inferInstance⟩
  let Q' : ProbabilityMeasure E := ⟨Q, inferInstance⟩
  have hP' : (P' : Measure E) = P := ProbabilityMeasure.coe_mk P inferInstance
  have hQ' : (Q' : Measure E) = Q := ProbabilityMeasure.coe_mk Q inferInstance
  have hfin' : proxOTDiv (fun μ ν ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal) D ε
      (P' : Measure E) (Q' : Measure E) ≠ ∞ := by
    rw [hP', hQ', ← proxWassersteinDiv_def]; exact hfin
  obtain ⟨Rstar, hRstar, -⟩ :=
    existsUnique_proxOTDiv_minimizer_of_assumptions hε hT hD (P := P') (Q := Q') hfin'
  have hRstar' : TauCeti.wassersteinEDist p P (Rstar : Measure E) ^ p.toReal +
      (ε : ℝ≥0∞) * D (Rstar : Measure E) Q = proxWassersteinDiv p D ε P Q := by
    rw [hP', hQ', ← proxWassersteinDiv_def] at hRstar; exact hRstar
  have hWpow_fin : TauCeti.wassersteinEDist p P (Rstar : Measure E) ^ p.toReal ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hRstar' ▸ le_self_add)
  have hW_fin : TauCeti.wassersteinEDist p P (Rstar : Measure E) ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top)] at hWpow_fin
    exact hWpow_fin rfl
  obtain ⟨⟨ν, v, hce, hν, h0, h1, hact⟩, -⟩ :=
    TauCeti.isLeast_lintegral_isContinuityEquation (μ₀ := P) (μ₁ := (Rstar : Measure E))
      hp.le hp_top hW_fin
  refine ⟨ν, v, hce, hν, h0, h1.symm ▸ Rstar.prop, ?_⟩
  rw [h1, hact, add_comm]
  exact hRstar'.symm

end DynamicFormulation

end Papers.arxiv_2505_12097
