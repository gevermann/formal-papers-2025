module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04315.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2503_04315.KLDuality
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Classification Sample-Shift Metric and Finite-Sample Dual Reformulation (`arXiv:2503.04315v1`)

This module formalizes the classification-specific tractable reformulation of Section 5 of
Liu–Wang–Zhu–Miao–Gao, *Provable Robust Overfitting Mitigation in Wasserstein Distributionally
Robust Optimization* (`arXiv:2503.04315v1`), under standard Lean axioms:

- **Sample-shift metric** (`main.tex:472-477`): `sampleShiftDist_*`,
  `sampleShiftPseudoMetricSpace`, `sampleShiftMetricSpace`.
- **Temperature-scaled UDR cost** (`main.tex:533-537`): `tempScaledDist_*`.
- **Finite-sample KL-reweighted objective and exponential-cone dual** (`main.tex:520-531`,
  ): `empiricalKlApproxLoss_eq_sSup_klBall`,
  `empiricalKlApproxLoss_dual_eq`, `empiricalKlApproxLoss_dual_sum_eq`.

## Main declarations

- `Papers.arxiv_2503_04315.sampleShiftDist_nonneg`,
  `Papers.arxiv_2503_04315.sampleShiftDist_self`,
  `Papers.arxiv_2503_04315.sampleShiftDist_symm`,
  `Papers.arxiv_2503_04315.sampleShiftDist_triangle`,
  `Papers.arxiv_2503_04315.sampleShiftDist_eq_zero_iff`,
  `Papers.arxiv_2503_04315.sampleShiftPseudoMetricSpace`,
  `Papers.arxiv_2503_04315.sampleShiftMetricSpace`
- `Papers.arxiv_2503_04315.tempScaledDist_nonneg`,
  `Papers.arxiv_2503_04315.tempScaledDist_eq_of_lt`,
  `Papers.arxiv_2503_04315.tempScaledDist_eq_of_le`,
  `Papers.arxiv_2503_04315.tempScaledDist_ge_dist_of_le_one`
- `Papers.arxiv_2503_04315.empiricalKlApproxLoss_eq_sSup_klBall`,
  `Papers.arxiv_2503_04315.empiricalKlApproxLoss_dual_eq`,
  `Papers.arxiv_2503_04315.empiricalKlApproxLoss_dual_sum_eq`

## Source correspondence

- `main.tex:472-477`: `sampleShiftDist_*`, `sampleShiftPseudoMetricSpace`,
  `sampleShiftMetricSpace`.
- `main.tex:533-537`: `tempScaledDist_*`.
- `main.tex:520-531`: `empiricalKlApproxLoss_eq_sSup_klBall`,
  `empiricalKlApproxLoss_dual_eq`, `empiricalKlApproxLoss_dual_sum_eq`.
-/

public section

namespace Papers.arxiv_2503_04315

open MeasureTheory InformationTheory Set Topology
open scoped ENNReal NNReal

section Helpers

private lemma exists_max_of_usc_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] {f : Z → ℝ} (hf : UpperSemicontinuous f) :
    ∃ zMax : Z, ∀ z : Z, f z ≤ f zMax := by
  obtain ⟨zMax, -, hmax⟩ :=
    (hf.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
  exact ⟨zMax, fun z ↦ hmax (Set.mem_univ z)⟩

private lemma coe_sSup_eq_iSup_prob {α : Type*} {S : Set α} {g : α → ℝ}
    (hne : S.Nonempty) (hbdd : BddAbove (g '' S)) :
    ((sSup (g '' S) : ℝ) : EReal) = ⨆ x ∈ S, ((g x : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨x, hx, rfl⟩))
  by_cases htop : (⨆ x ∈ S, ((g x : ℝ) : EReal)) = ⊤
  · simp [htop]
  have hb : ∀ x ∈ S, (g x : EReal) ≤ ⨆ y ∈ S, ((g y : ℝ) : EReal) :=
    fun x hx ↦ le_iSup₂_of_le x hx le_rfl
  obtain ⟨x₀, hx₀⟩ := hne
  have hr : ((⨆ x ∈ S, ((g x : ℝ) : EReal)).toReal : EReal) = ⨆ x ∈ S, ((g x : ℝ) : EReal) :=
    EReal.coe_toReal htop (ne_of_gt ((EReal.bot_lt_coe (g x₀)).trans_le (hb x₀ hx₀)))
  rw [← hr, EReal.coe_le_coe_iff]
  refine csSup_le ⟨g x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.1 (hr.symm ▸ hb x hx)

end Helpers

section ClassificationAndApproxDual

/-- Nonnegativity of `sampleShiftDist` when $M \ge 0$ (`main.tex:474-476`). -/
theorem sampleShiftDist_nonneg {X Y : Type*} [DecidableEq Y] {dX : X → X → ℝ}
    (hdX : ∀ x x', 0 ≤ dX x x') {M : ℝ} (hM : 0 ≤ M) (z z' : X × Y) :
    0 ≤ sampleShiftDist dX M z z' := by
  rw [sampleShiftDist_apply]
  split_ifs <;> linarith [hdX z.1 z'.1]

/-- Zero self-distance for `sampleShiftDist` (`main.tex:474-476`). -/
theorem sampleShiftDist_self {X Y : Type*} [DecidableEq Y] {dX : X → X → ℝ}
    (hdX : ∀ x, dX x x = 0) (M : ℝ) (z : X × Y) :
    sampleShiftDist dX M z z = 0 := by
  simp [sampleShiftDist_apply, hdX]

/-- Symmetry of `sampleShiftDist` (`main.tex:474-476`). -/
theorem sampleShiftDist_symm {X Y : Type*} [DecidableEq Y] {dX : X → X → ℝ}
    (hdX : ∀ x x', dX x x' = dX x' x) (M : ℝ) (z z' : X × Y) :
    sampleShiftDist dX M z z' = sampleShiftDist dX M z' z := by
  simp only [sampleShiftDist_apply, hdX z.1 z'.1, eq_comm (a := z.2)]

/-- Triangle inequality for `sampleShiftDist` when $M \ge 0$ (`main.tex:474-476`). -/
theorem sampleShiftDist_triangle {X Y : Type*} [DecidableEq Y] {dX : X → X → ℝ}
    (hdX : ∀ x x' x'', dX x x'' ≤ dX x x' + dX x' x'') {M : ℝ} (hM : 0 ≤ M)
    (z z' z'' : X × Y) :
    sampleShiftDist dX M z z'' ≤ sampleShiftDist dX M z z' + sampleShiftDist dX M z' z'' := by
  simp only [sampleShiftDist_apply]
  by_cases h1 : z.2 = z''.2 <;> by_cases h2 : z.2 = z'.2 <;> by_cases h3 : z'.2 = z''.2 <;>
    simp_all <;> linarith [hdX z.1 z'.1 z''.1]

/-- Definiteness of `sampleShiftDist` when $M > 0$ (`main.tex:474-476`). -/
theorem sampleShiftDist_eq_zero_iff {X Y : Type*} [DecidableEq Y] {dX : X → X → ℝ}
    (hdX_nonneg : ∀ x x', 0 ≤ dX x x') (hdX_eq : ∀ x x', dX x x' = 0 ↔ x = x')
    {M : ℝ} (hM : 0 < M) (z z' : X × Y) :
    sampleShiftDist dX M z z' = 0 ↔ z = z' := by
  simp only [sampleShiftDist_apply, Prod.ext_iff, ← hdX_eq]
  split_ifs with hy
  · simp [hy]
  · exact ⟨fun h ↦ by linarith [hdX_nonneg z.1 z'.1], fun ⟨_, h⟩ ↦ absurd h hy⟩

/-- Bundled `PseudoMetricSpace` structure induced by `sampleShiftDist` when $M \ge 0$
(`main.tex:474-476`). -/
@[instance_reducible]
def sampleShiftPseudoMetricSpace {X Y : Type*} [PseudoMetricSpace X] [DecidableEq Y]
    {M : ℝ} (hM : 0 ≤ M) : PseudoMetricSpace (X × Y) where
  dist := sampleShiftDist dist M
  dist_self := sampleShiftDist_self dist_self M
  dist_comm := sampleShiftDist_symm dist_comm M
  dist_triangle := sampleShiftDist_triangle (fun x y z ↦ dist_triangle x y z) hM

/-- Bundled `MetricSpace` structure induced by `sampleShiftDist` when $M > 0$
(`main.tex:474-476`). -/
@[instance_reducible]
def sampleShiftMetricSpace {X Y : Type*} [MetricSpace X] [DecidableEq Y]
    {M : ℝ} (hM : 0 < M) : MetricSpace (X × Y) where
  toPseudoMetricSpace := sampleShiftPseudoMetricSpace hM.le
  eq_of_dist_eq_zero h :=
    (sampleShiftDist_eq_zero_iff (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero) hM _ _).1
      (show sampleShiftDist dist M _ _ = 0 from h)

/-- Nonnegativity of `tempScaledDist` for $\varepsilon \ge 0$ and $\tau > 0$ (`main.tex:534`). -/
theorem tempScaledDist_nonneg {X : Type*} {dX : X → X → ℝ} (hdX : ∀ x x', 0 ≤ dX x x')
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ) (x x' : X) :
    0 ≤ tempScaledDist dX ε τ x x' := by
  rw [tempScaledDist_apply]
  split_ifs with h
  · exact hdX x x'
  · exact add_nonneg hε (div_nonneg (sub_nonneg.2 (not_lt.1 h)) hτ.le)

/-- Identity regime $d_{\mathcal{X}}(x, x') < \varepsilon$ of `tempScaledDist` (`main.tex:534`). -/
theorem tempScaledDist_eq_of_lt {X : Type*} {dX : X → X → ℝ} {ε τ : ℝ} {x x' : X}
    (h : dX x x' < ε) : tempScaledDist dX ε τ x x' = dX x x' := by
  simp [tempScaledDist_apply, h]

/-- Extrapolation regime $d_{\mathcal{X}}(x, x') \ge \varepsilon$ of `tempScaledDist`
(`main.tex:534`). -/
theorem tempScaledDist_eq_of_le {X : Type*} {dX : X → X → ℝ} {ε τ : ℝ} {x x' : X}
    (h : ε ≤ dX x x') : tempScaledDist dX ε τ x x' = ε + (dX x x' - ε) / τ := by
  simp [tempScaledDist_apply, not_lt.2 h]

/-- For temperature $\tau \in (0, 1]$, `tempScaledDist` dominates the original feature cost
(`main.tex:534-537`). -/
theorem tempScaledDist_ge_dist_of_le_one {X : Type*} {dX : X → X → ℝ} {ε τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (x x' : X) :
    dX x x' ≤ tempScaledDist dX ε τ x x' := by
  rw [tempScaledDist_apply]
  split_ifs with h
  · exact le_rfl
  · have hsub : 0 ≤ dX x x' - ε := sub_nonneg.2 (not_lt.1 h)
    have hdiv : dX x x' - ε ≤ (dX x x' - ε) / τ := (le_div_iff₀ hτ_pos).2 (by nlinarith)
    linarith

/-- Equivalence between `empiricalKlApproxLoss` (`main.tex:520-531`) and the supremum over the
KL divergence ball centered at the uniform empirical measure on `Fin n`. -/
theorem empiricalKlApproxLoss_eq_sSup_klBall {n : ℕ} [NeZero n] (γ : ℝ≥0) (v : Fin n → ℝ) :
    empiricalKlApproxLoss n γ v =
      sSup ((fun Q : ProbabilityMeasure (Fin n) ↦ ∫ i, v i ∂(Q : Measure (Fin n))) ''
        klBall γ (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin n → Fin n))) := by
  let q₀ : ProbabilityMeasure (Fin n) :=
    TauCeti.Probability.empiricalMeasureOfFintype (id : Fin n → Fin n)
  have hq₀_sing (i : Fin n) : (q₀ : Measure (Fin n)) {i} = ((n : ℝ≥0∞)⁻¹) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (MeasurableSet.singleton i)]
    simp [Fintype.card_fin]
  have hq₀_real (i : Fin n) : (q₀ : Measure (Fin n)).real {i} = (n : ℝ)⁻¹ := by
    simp [Measure.real, hq₀_sing i]
  have hn_ne0 : ((n : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
  rw [empiricalKlApproxLoss_def]
  congr 1; ext s
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp_pos, hp_sum, hkl, rfl⟩
    let μQ : Measure (Fin n) := ∑ i : Fin n, ENNReal.ofReal (p i) • Measure.dirac i
    have hμQ_sing (i : Fin n) : μQ {i} = ENNReal.ofReal (p i) := by
      simp [μQ, Measure.dirac_apply' _ (MeasurableSet.singleton i), Pi.single_apply]
    have hμQ_univ : μQ Set.univ = 1 := by
      have h1 : μQ Set.univ = ∑ i : Fin n, ENNReal.ofReal (p i) := by simp [μQ]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hp_pos i).le, hp_sum, ENNReal.ofReal_one]
    let Q : ProbabilityMeasure (Fin n) := ⟨μQ, ⟨hμQ_univ⟩⟩
    have hQ_ne0 (i : Fin n) : (Q : Measure (Fin n)) {i} ≠ 0 := by
      rw [show (Q : Measure (Fin n)) {i} = ENNReal.ofReal (p i) from hμQ_sing i]
      exact (ENNReal.ofReal_pos.2 (hp_pos i)).ne'
    have hQ_real (i : Fin n) : (Q : Measure (Fin n)).real {i} = p i := by
      simp [Measure.real, show (Q : Measure (Fin n)) {i} = ENNReal.ofReal (p i) from hμQ_sing i,
        ENNReal.toReal_ofReal (hp_pos i).le]
    refine ⟨Q, ?_, ?_⟩
    · rw [mem_klBall_iff]
      change klDiv (q₀ : Measure (Fin n)) (Q : Measure (Fin n)) ≤ (γ : ℝ≥0∞)
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne0]
      simp only [probReal_univ, hQ_real, hq₀_real]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_coe_nnreal
    · dsimp only
      rw [integral_fintype]
      · simp [hQ_real]
      · exact Integrable.of_finite
  · rintro ⟨Q, hQ, rfl⟩
    have hkl_le : klDiv (q₀ : Measure (Fin n)) (Q : Measure (Fin n)) ≤ (γ : ℝ≥0∞) :=
      (mem_klBall_iff).1 hQ
    obtain ⟨hac, -⟩ := klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.coe_ne_top hkl_le)
    have hQ_ne0 (i : Fin n) : (Q : Measure (Fin n)) {i} ≠ 0 := fun h0 ↦
      hn_ne0 ((hq₀_sing i).symm.trans (hac h0))
    let p : Fin n → ℝ := fun i ↦ (Q : Measure (Fin n)).real {i}
    have hp_pos (i : Fin n) : 0 < p i := ENNReal.toReal_pos (hQ_ne0 i) (measure_ne_top _ _)
    have hp_sum : ∑ i : Fin n, p i = 1 := by
      have hsum := sum_measureReal_singleton (Finset.univ : Finset (Fin n))
        (μ := (Q : Measure (Fin n)))
      simpa [p] using hsum
    refine ⟨p, hp_pos, hp_sum, ?_, ?_⟩
    · rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne0] at hkl_le
      simp only [probReal_univ] at hkl_le
      have hkl' := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 hkl_le
      simp only [hq₀_real, ENNReal.coe_toReal] at hkl'
      dsimp only [p]; linarith
    · dsimp only
      rw [integral_fintype]
      · rfl
      · exact Integrable.of_finite

/-- Strong duality for the finite-sample KL reweighting objective `empiricalKlApproxLoss`
(`main.tex:520-531`, `1418-1425`) when $n > 0$ and $\gamma > 0$. -/
theorem empiricalKlApproxLoss_dual_eq {n : ℕ} [NeZero n] {γ : ℝ≥0} (hγ : 0 < γ) (v : Fin n → ℝ) :
    ((empiricalKlApproxLoss n γ v : ℝ) : EReal) =
      ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ i, v i ≤ η),
        klDualObj γ v (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin n → Fin n)) β η := by
  let q₀ := TauCeti.Probability.empiricalMeasureOfFintype (id : Fin n → Fin n)
  have hbdd : BddAbove ((fun Q : ProbabilityMeasure (Fin n) ↦ ∫ i, v i ∂(Q : Measure (Fin n))) ''
      klBall γ q₀) := by
    obtain ⟨iMax, hiMax⟩ := exists_max_of_usc_compact
      (continuous_of_discreteTopology (f := v)).upperSemicontinuous
    refine ⟨v iMax, ?_⟩
    rintro _ ⟨Q, -, rfl⟩
    have hmono := integral_mono (Integrable.of_finite : Integrable v (Q : Measure (Fin n)))
      (integrable_const (v iMax)) hiMax
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    exact hmono
  rw [empiricalKlApproxLoss_eq_sSup_klBall γ v,
    coe_sSup_eq_iSup_prob ⟨q₀, self_mem_klBall γ q₀⟩ hbdd]
  refine kl_dual_eq hγ q₀ (continuous_of_discreteTopology.upperSemicontinuous) ?_
  let S : Finset ℝ := Finset.univ.image v
  have hS : S.Nonempty := Finset.image_nonempty.2 ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
  exact ⟨S.min' hS, fun _ hi ↦ by
    rcases hi with ⟨i, rfl⟩
    exact Finset.min'_le S (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩

/-- Explicit finite-sum dual formulation of `empiricalKlApproxLoss` (`main.tex:520-531`,
`1418-1425`) when $n > 0$ and $\gamma > 0$. -/
theorem empiricalKlApproxLoss_dual_sum_eq {n : ℕ} [NeZero n] {γ : ℝ≥0} (hγ : 0 < γ)
    (v : Fin n → ℝ) :
    ((empiricalKlApproxLoss n γ v : ℝ) : EReal) =
      ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ i, v i ≤ η),
        if β = 0 then (η : EReal)
        else if ∀ i, v i < η then
          ((((n : ℝ)⁻¹ * ∑ i : Fin n, β * Real.log (β / (η - v i))) +
            ((γ : ℝ) - 1) * β + η : ℝ) : EReal)
        else ⊤ := by
  rw [empiricalKlApproxLoss_dual_eq hγ v]
  congr 1; ext β; congr 1; ext _hβ; congr 1; ext η; congr 1; ext _hη
  by_cases hβ0 : β = 0
  · simp [hβ0]
  by_cases hlt : ∀ i, v i < η
  · simp only [hβ0, ite_false, hlt]
    rw [klDualObj_of_forall_lt continuous_of_discreteTopology.upperSemicontinuous hβ0 hlt]
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (Continuous.stronglyMeasurable continuous_of_discreteTopology)]
    simp [Fintype.card_fin]
  · simp only [hβ0, ite_false, hlt]
    rw [klDualObj_of_not_forall_lt hβ0 hlt]

end ClassificationAndApproxDual

end Papers.arxiv_2503_04315
