module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Clarke, Bartolomeo Stellato,
   "Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization", arXiv:2512.03547,
   https://arxiv.org/abs/2512.03547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03547.Conformal

import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# General Scaling Conformal Bounds and End-to-End Hierarchical Program Wiring

Formalizes the general monotonic scaling `\phi_{l, u}` lower-bound extraction and end-to-end
probabilistic suboptimality guarantee for `Algorithm 1` connected to `HierarchicalProgram`
(`\eqref{eq:master}`) from Section 4.1 of Clarke and Stellato (`arXiv:2512.03547`).

## Main declarations

- `scaleENN`, `scaleENN_def`, `scaleENN_of_le`, `scaleENN_of_ge`,
  `scaleENN_eq_ofReal_of_mem_Ico`, `scaleENN_artanhScale_eq`, `measurable_scaleENN`:
  extended-real lift of an arbitrary scaling function `\phi_{l, u} : [l, u) → [0, \infty)`.
- `conformalLowerBound_le_of_conformalScore_le_general`,
  `alg1_conformalLowerBound_prob_ge_general`: deterministic and probabilistic soundness of the
  repaired conformal lower bound for any strictly increasing scaling `\phi_{l, u}` with monotone
  left inverse `\phi_{l, u}^{-1}`.
- `alg1_hierarchicalProgram_conformalLowerBound_prob_ge`,
  `alg1_hierarchicalProgram_conformalLowerBound_prob_ge_artanh`: end-to-end feasibility and
  probabilistic lower-bound guarantees wired directly to `HierarchicalProgram.masterFeasible`,
  `HierarchicalProgram.masterCost`, and `HierarchicalProgram.masterValue`.
- `alg1_hierarchicalProgram_witness`: concrete `θ`-dependent parametric `HierarchicalProgram`
  instance jointly inhabiting all hypotheses of both `thm_conformal_repaired` (exact coverage) and
  `alg1_hierarchicalProgram_conformalLowerBound_prob_ge`.

## Source correspondence

Read against `main_arxiv.tex` (`arXiv:2512.03547`):
- Section 4.1 (`\label{sec:conformal}`, lines 983–1106): general monotonic scaling `\phi_{l, u}`
  (line 990), `Theorem 4.1` (`\label{thm:conformal}`, lines 995–1010), and `Algorithm 1`
  (`\label{alg:hierarchical-mip-solution-conformal}`, lines 1082–1106).

## Axioms

Uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_03547

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### General Extended-Real Scaling Lift -/

section GeneralScaling

/-- Extended-real lift of a real scaling map `\phi_{l, u}` mapping `(-∞, l]` to `0`, `(l, u)` to
`ENNReal.ofReal (φ l u x)`, and `[u, ∞)` (when `l < u`) to `⊤`. -/
def scaleENN (φ : ℝ → ℝ → ℝ → ℝ) (l u x : ℝ) : ℝ≥0∞ :=
  if x ≤ l then 0 else if x < u then ENNReal.ofReal (φ l u x) else ⊤

/-- Unfolding lemma for `scaleENN`. -/
lemma scaleENN_def (φ : ℝ → ℝ → ℝ → ℝ) (l u x : ℝ) :
    scaleENN φ l u x =
      if x ≤ l then 0 else if x < u then ENNReal.ofReal (φ l u x) else ⊤ := by
  rfl

/-- `scaleENN` vanishes whenever `x ≤ l`. -/
@[simp]
lemma scaleENN_of_le (φ : ℝ → ℝ → ℝ → ℝ) (l u : ℝ) {x : ℝ} (hx : x ≤ l) :
    scaleENN φ l u x = 0 := by
  simp [scaleENN_def, hx]

/-- `scaleENN` equals `⊤` at and above `u` whenever `l < u`. -/
lemma scaleENN_of_ge (φ : ℝ → ℝ → ℝ → ℝ) {l u x : ℝ} (hlu : l < u) (hx : u ≤ x) :
    scaleENN φ l u x = ⊤ := by
  simp [scaleENN_def, (hlu.trans_le hx).not_ge, hx.not_gt]

/-- On `[l, u)`, `scaleENN φ l u x` agrees with `ENNReal.ofReal (φ l u x)` provided
`φ l u l = 0`. -/
lemma scaleENN_eq_ofReal_of_mem_Ico {φ : ℝ → ℝ → ℝ → ℝ} {l u x : ℝ}
    (hφ0 : φ l u l = 0) (hx : x ∈ Set.Ico l u) :
    scaleENN φ l u x = ENNReal.ofReal (φ l u x) := by
  rw [scaleENN_def]
  rcases eq_or_lt_of_le hx.1 with rfl | hlx
  · simp [hφ0]
  · simp [hlx.not_ge, hx.2]

/-- The general lift `scaleENN` applied to `artanhScale` coincides pointwise with
`artanhScaleENN`. -/
lemma scaleENN_artanhScale_eq (l u x : ℝ) :
    scaleENN artanhScale l u x = artanhScaleENN l u x := by
  rw [scaleENN_def, artanhScaleENN_def]

/-- Joint measurability of `scaleENN φ` in `(l, u, x)` given joint measurability of `φ`. -/
lemma measurable_scaleENN {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2)) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ scaleENN φ q.1.1 q.1.2 q.2) := by
  have hl : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := measurable_fst.fst
  have hu : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := measurable_fst.snd
  have hx : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.2) := measurable_snd
  simp only [scaleENN_def]
  exact Measurable.ite (measurableSet_le hx hl) measurable_const
    (Measurable.ite (measurableSet_lt hx hu)
      (ENNReal.measurable_ofReal.comp hφ) measurable_const)

end GeneralScaling

/-! ### General Monotonic Scaling Soundness -/

section GeneralBounds

/-- Deterministic lower-bound soundness for an arbitrary strictly increasing scaling `\phi_{l, u}`
with monotone left inverse `\phi_{l, u}^{-1}` mapping `[0, \infty)` into `(-∞, u)`: whenever the
extended-real conformal score satisfies `conformalScore l u (scaleENN φ) h z ≤ q`, the extracted
bound `conformalLowerBound l u φInv φ h q` is at most `z`. -/
theorem conformalLowerBound_le_of_conformalScore_le_general {l u h z : ℝ} {q : ℝ≥0∞}
    {φ φInv : ℝ → ℝ → ℝ → ℝ}
    (hlh : l ≤ h) (hhu : h < u) (hlz : l ≤ z) (hzu : z ≤ u)
    (hφ0 : φ l u l = 0)
    (hφMono : StrictMonoOn (φ l u) (Set.Ico l u))
    (hInvMono : MonotoneOn (φInv l u) (Set.Ici 0))
    (hLeftInv : ∀ x ∈ Set.Ico l u, φInv l u (φ l u x) = x)
    (hInvLt : ∀ y : ℝ, 0 ≤ y → φInv l u y < u)
    (hscore : conformalScore l u (scaleENN φ) h z ≤ q) :
    conformalLowerBound l u φInv φ h q ≤ z := by
  have hlu : l < u := hlh.trans_lt hhu
  have hφh_nonneg : 0 ≤ φ l u h := by
    rcases eq_or_lt_of_le hlh with rfl | hlh_lt
    · rw [hφ0]
    · exact (hφ0 ▸ hφMono ⟨le_rfl, hlu⟩ ⟨hlh, hhu⟩ hlh_lt).le
  rcases eq_or_ne q ⊤ with rfl | hqTop
  · simpa using hlz
  · have hzl : l < z := by
      rcases eq_or_lt_of_le hlz with hzl_eq | hlt
      · have htop : conformalScore l u (scaleENN φ) h z = ⊤ :=
          conformalScore_eq_top_of_zero (scaleENN_of_le φ l u hzl_eq.symm.le)
        rw [htop, top_le_iff] at hscore
        exact absurd hscore hqTop
      · exact hlt
    rcases eq_or_lt_of_le hzu with hzu_eq | hz_lt
    · rw [hzu_eq]
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [conformalLowerBound_zero]
        split_ifs
        · exact hlu.le
        · exact le_rfl
      · rw [conformalLowerBound_of_pos_ne_top φInv φ h hq0 hqTop]
        have hqPos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
        exact (hInvLt (φ l u h / q.toReal) (div_nonneg hφh_nonneg hqPos.le)).le
    · have hφz_pos : 0 < φ l u z := hφ0 ▸ hφMono ⟨le_rfl, hlu⟩ ⟨hlz, hz_lt⟩ hzl
      have hφz_enn : scaleENN φ l u z = ENNReal.ofReal (φ l u z) :=
        scaleENN_eq_ofReal_of_mem_Ico hφ0 ⟨hlz, hz_lt⟩
      have hφh_enn : scaleENN φ l u h = ENNReal.ofReal (φ l u h) :=
        scaleENN_eq_ofReal_of_mem_Ico hφ0 ⟨hlh, hhu⟩
      have hφz_ne0 : scaleENN φ l u z ≠ 0 := by
        rw [hφz_enn]; exact (ENNReal.ofReal_pos.mpr hφz_pos).ne'
      rw [conformalScore_of_ne_zero hφz_ne0, hφh_enn, hφz_enn] at hscore
      rcases eq_or_ne q 0 with rfl | hq0
      · have hzero : ENNReal.ofReal (φ l u h) / ENNReal.ofReal (φ l u z) = 0 :=
          le_antisymm hscore bot_le
        have hnum0 : ENNReal.ofReal (φ l u h) = 0 := by
          rw [ENNReal.div_eq_zero_iff] at hzero
          exact hzero.resolve_right ENNReal.ofReal_ne_top
        have hφh0 : φ l u h ≤ 0 := ENNReal.ofReal_eq_zero.mp hnum0
        simp [hφh0, hlz]
      · have hqPos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
        have hreal : φ l u h / φ l u z ≤ q.toReal := by
          have hle : ENNReal.ofReal (φ l u h / φ l u z) ≤ ENNReal.ofReal q.toReal := by
            rwa [ENNReal.ofReal_div_of_pos hφz_pos, ENNReal.ofReal_toReal hqTop]
          exact (ENNReal.ofReal_le_ofReal_iff hqPos.le).mp hle
        have hdiv : φ l u h / q.toReal ≤ φ l u z := by
          rwa [div_le_iff₀ hqPos, ← div_le_iff₀' hφz_pos]
        have hdiv_nonneg : 0 ≤ φ l u h / q.toReal := div_nonneg hφh_nonneg hqPos.le
        rw [conformalLowerBound_of_pos_ne_top φInv φ h hq0 hqTop]
        calc φInv l u (φ l u h / q.toReal)
          _ ≤ φInv l u (φ l u z) := hInvMono hdiv_nonneg hφz_pos.le hdiv
          _ = z := hLeftInv z ⟨hlz, hz_lt⟩

/-- Probabilistic lower-bound validity for an arbitrary measurable monotonic scaling `\phi_{l, u}`
and monotone left inverse `\phi_{l, u}^{-1}`: with probability at least
`1 - ⌈M * α⌉₊ / (M + 1)`, the extracted conformal lower bound does not exceed `z(θ)`. -/
theorem alg1_conformalLowerBound_prob_ge_general {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {θRV : Fin (M + 1) → Ω → Θ} {ν : Measure Θ} {μ : Measure Ω}
    (hθ : ProbabilityTheory.IsIIDSample θRV ν μ)
    {l u h z : Θ → ℝ} (hl : Measurable l) (hu : Measurable u) (hh : Measurable h)
    (hz : Measurable z)
    {φ φInv : ℝ → ℝ → ℝ → ℝ}
    (hφ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2))
    (hlh : ∀ θ, l θ ≤ h θ) (hhu : ∀ θ, h θ < u θ)
    (hlz : ∀ θ, l θ ≤ z θ) (hzu : ∀ θ, z θ ≤ u θ)
    (hφ0 : ∀ θ, φ (l θ) (u θ) (l θ) = 0)
    (hφMono : ∀ θ, StrictMonoOn (φ (l θ) (u θ)) (Set.Ico (l θ) (u θ)))
    (hInvMono : ∀ θ, MonotoneOn (φInv (l θ) (u θ)) (Set.Ici 0))
    (hLeftInv : ∀ θ, ∀ x ∈ Set.Ico (l θ) (u θ), φInv (l θ) (u θ) (φ (l θ) (u θ) x) = x)
    (hInvLt : ∀ θ, ∀ y : ℝ, 0 ≤ y → φInv (l θ) (u θ) y < u θ) :
    let Φ : Fin (M + 1) → Ω → ℝ≥0∞ :=
      fun i ω ↦ conformalScore (l (θRV i ω)) (u (θRV i ω)) (scaleENN φ)
        (h (θRV i ω)) (z (θRV i ω))
    let qAlpha : Ω → ℝ≥0∞ := conformalQuantile M α hM hα₀ (fun i : Fin M ↦ Φ i.castSucc)
    1 - (⌈(M : ℝ) * α⌉₊ : ℝ) / (M + 1) ≤
      μ.real {ω | conformalLowerBound (l (θRV (Fin.last M) ω)) (u (θRV (Fin.last M) ω))
        φInv φ (h (θRV (Fin.last M) ω)) (qAlpha ω) ≤
        z (θRV (Fin.last M) ω)} := by
  intro Φ qAlpha
  have hμ : IsProbabilityMeasure μ := hθ.isProbabilityMeasure_left
  have hcov := thm_conformal_repaired_ge hM hα₀ hα₁ hθ hl hu hh hz (measurable_scaleENN hφ)
  have hsub :
      {ω | Φ (Fin.last M) ω ≤ qAlpha ω} ⊆
        {ω | conformalLowerBound (l (θRV (Fin.last M) ω)) (u (θRV (Fin.last M) ω))
          φInv φ (h (θRV (Fin.last M) ω)) (qAlpha ω) ≤
          z (θRV (Fin.last M) ω)} := fun ω hω ↦
    conformalLowerBound_le_of_conformalScore_le_general
      (hlh (θRV (Fin.last M) ω)) (hhu (θRV (Fin.last M) ω))
      (hlz (θRV (Fin.last M) ω)) (hzu (θRV (Fin.last M) ω))
      (hφ0 (θRV (Fin.last M) ω)) (hφMono (θRV (Fin.last M) ω))
      (hInvMono (θRV (Fin.last M) ω)) (hLeftInv (θRV (Fin.last M) ω))
      (hInvLt (θRV (Fin.last M) ω)) hω
  exact hcov.trans (measureReal_mono hsub (measure_ne_top μ _))

end GeneralBounds

/-! ### End-to-End Hierarchical Program Conformal Lower-Bound Wiring -/

section HierarchicalWiring

/-- End-to-end feasibility and probabilistic lower-bound validity for a parametric
`HierarchicalProgram`: given feasible policy outputs `(xHat, yHat)`, a relaxation lower bound `l`,
a conformal value predictor `h`, and a general monotonic scaling `(φ, φInv)`, the returned solution
is master-feasible on every test draw and the conformal lower bound bounds `P.masterValue` from
below with probability at least `1 - ⌈M * α⌉₊ / (M + 1)`. -/
theorem alg1_hierarchicalProgram_conformalLowerBound_prob_ge
    {Ω Θ n₁ n₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂)
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {θRV : Fin (M + 1) → Ω → Θ} {ν : Measure Θ} {μ : Measure Ω}
    (hθ : ProbabilityTheory.IsIIDSample θRV ν μ)
    {xHat : Θ → n₁ → ℝ} {yHat : Θ → n₂ → ℝ}
    (hfeas : ∀ θ, (xHat θ, yHat θ) ∈ P.masterFeasible θ)
    (hbdd : ∀ θ, BddBelow
      ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ))
    {l h : Θ → ℝ} (hl : Measurable l)
    (hu : Measurable (fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)))
    (hh : Measurable h) (hz : Measurable P.masterValue)
    (hlz : ∀ θ, l θ ≤ P.masterValue θ)
    (hlh : ∀ θ, l θ ≤ h θ)
    (hhu : ∀ θ, h θ < P.masterCost θ (xHat θ) (yHat θ))
    {φ φInv : ℝ → ℝ → ℝ → ℝ}
    (hφ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2))
    (hφ0 : ∀ θ, φ (l θ) (P.masterCost θ (xHat θ) (yHat θ)) (l θ) = 0)
    (hφMono : ∀ θ, StrictMonoOn (φ (l θ) (P.masterCost θ (xHat θ) (yHat θ)))
      (Set.Ico (l θ) (P.masterCost θ (xHat θ) (yHat θ))))
    (hInvMono : ∀ θ, MonotoneOn (φInv (l θ) (P.masterCost θ (xHat θ) (yHat θ))) (Set.Ici 0))
    (hLeftInv : ∀ θ, ∀ x ∈ Set.Ico (l θ) (P.masterCost θ (xHat θ) (yHat θ)),
      φInv (l θ) (P.masterCost θ (xHat θ) (yHat θ))
        (φ (l θ) (P.masterCost θ (xHat θ) (yHat θ)) x) = x)
    (hInvLt : ∀ θ, ∀ y : ℝ, 0 ≤ y →
      φInv (l θ) (P.masterCost θ (xHat θ) (yHat θ)) y < P.masterCost θ (xHat θ) (yHat θ)) :
    let u : Θ → ℝ := fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)
    let Φ : Fin (M + 1) → Ω → ℝ≥0∞ :=
      fun i ω ↦ conformalScore (l (θRV i ω)) (u (θRV i ω)) (scaleENN φ)
        (h (θRV i ω)) (P.masterValue (θRV i ω))
    let qAlpha : Ω → ℝ≥0∞ := conformalQuantile M α hM hα₀ (fun i : Fin M ↦ Φ i.castSucc)
    (∀ ω, (xHat (θRV (Fin.last M) ω), yHat (θRV (Fin.last M) ω)) ∈
        P.masterFeasible (θRV (Fin.last M) ω)) ∧
      1 - (⌈(M : ℝ) * α⌉₊ : ℝ) / (M + 1) ≤
        μ.real {ω | conformalLowerBound (l (θRV (Fin.last M) ω)) (u (θRV (Fin.last M) ω))
          φInv φ (h (θRV (Fin.last M) ω)) (qAlpha ω) ≤
          P.masterValue (θRV (Fin.last M) ω)} := by
  intro u Φ qAlpha
  have hzu : ∀ θ, P.masterValue θ ≤ u θ := fun θ ↦
    csInf_le (hbdd θ) ⟨(xHat θ, yHat θ), hfeas θ, rfl⟩
  exact ⟨fun ω ↦ hfeas (θRV (Fin.last M) ω),
    alg1_conformalLowerBound_prob_ge_general hM hα₀ hα₁ hθ hl hu hh hz hφ
      hlh hhu hlz hzu hφ0 hφMono hInvMono hLeftInv hInvLt⟩

/-- Specialization of `alg1_hierarchicalProgram_conformalLowerBound_prob_ge` to the explicit
hyperbolic-tangent scaling `artanhScale` and its inverse `artanhScaleInv`. -/
theorem alg1_hierarchicalProgram_conformalLowerBound_prob_ge_artanh
    {Ω Θ n₁ n₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂)
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {θRV : Fin (M + 1) → Ω → Θ} {ν : Measure Θ} {μ : Measure Ω}
    (hθ : ProbabilityTheory.IsIIDSample θRV ν μ)
    {xHat : Θ → n₁ → ℝ} {yHat : Θ → n₂ → ℝ}
    (hfeas : ∀ θ, (xHat θ, yHat θ) ∈ P.masterFeasible θ)
    (hbdd : ∀ θ, BddBelow
      ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ))
    {l h : Θ → ℝ} (hl : Measurable l)
    (hu : Measurable (fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)))
    (hh : Measurable h) (hz : Measurable P.masterValue)
    (hlz : ∀ θ, l θ ≤ P.masterValue θ)
    (hlh : ∀ θ, l θ ≤ h θ)
    (hhu : ∀ θ, h θ < P.masterCost θ (xHat θ) (yHat θ)) :
    let u : Θ → ℝ := fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)
    let Φ : Fin (M + 1) → Ω → ℝ≥0∞ :=
      fun i ω ↦ conformalScore (l (θRV i ω)) (u (θRV i ω)) artanhScaleENN
        (h (θRV i ω)) (P.masterValue (θRV i ω))
    let qAlpha : Ω → ℝ≥0∞ := conformalQuantile M α hM hα₀ (fun i : Fin M ↦ Φ i.castSucc)
    (∀ ω, (xHat (θRV (Fin.last M) ω), yHat (θRV (Fin.last M) ω)) ∈
        P.masterFeasible (θRV (Fin.last M) ω)) ∧
      1 - (⌈(M : ℝ) * α⌉₊ : ℝ) / (M + 1) ≤
        μ.real {ω | conformalLowerBound (l (θRV (Fin.last M) ω)) (u (θRV (Fin.last M) ω))
          artanhScaleInv artanhScale (h (θRV (Fin.last M) ω)) (qAlpha ω) ≤
          P.masterValue (θRV (Fin.last M) ω)} := by
  intro u Φ qAlpha
  have hlu : ∀ θ, l θ < u θ := fun θ ↦ (hlh θ).trans_lt (hhu θ)
  have hres := alg1_hierarchicalProgram_conformalLowerBound_prob_ge P hM hα₀ hα₁ hθ
    hfeas hbdd hl hu hh hz hlz hlh hhu measurable_artanhScale
    (fun θ ↦ artanhScale_left (l θ) (u θ))
    (fun θ ↦ artanhScale_strictMonoOn (hlu θ))
    (fun θ ↦ (artanhScaleInv_strictMono (hlu θ)).monotone.monotoneOn _)
    (fun θ _ hx ↦ artanhScaleInv_artanhScale (hlu θ) hx)
    (fun θ _ hy ↦ (artanhScaleInv_mem_Ico (hlu θ) hy).2)
  have hscale : scaleENN artanhScale = artanhScaleENN := by
    ext l' u' x'
    exact scaleENN_artanhScale_eq l' u' x'
  simpa only [hscale] using hres

end HierarchicalWiring

/-! ### Non-Degenerate Positive Joint Witness -/

section PositiveWitness

private lemma nullSingletonClass_uniformMeasure_unit :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

private lemma isIIDSample_uniform3_unit :
    ProbabilityTheory.IsIIDSample (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i)
      (TauCeti.Probability.uniformMeasure 0 1)
      (Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
  rw [(Measure.infinitePi_eq_pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)).symm]
  exact ProbabilityTheory.isIIDSample_eval_infinitePi (TauCeti.Probability.uniformMeasure 0 1)

private lemma nullSingletonClass_map_ofReal_uniformMeasure_unit :
    NullSingletonClass
      (Measure.map ENNReal.ofReal (TauCeti.Probability.uniformMeasure 0 1)) := by
  have hnull : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_unit
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton y)]
  rcases eq_or_ne y 0 with rfl | hy0
  · have hpre : ENNReal.ofReal ⁻¹' {(0 : ℝ≥0∞)} = Set.Iic (0 : ℝ) := by
      ext x; simp [ENNReal.ofReal_eq_zero]
    have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hx0 hxpos
      linarith
    rw [hpre, TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero]
  · rcases eq_or_ne y ⊤ with rfl | hyTop
    · have hpre : ENNReal.ofReal ⁻¹' {(⊤ : ℝ≥0∞)} = ∅ := by
        ext x; simp [ENNReal.ofReal_ne_top]
      rw [hpre, measure_empty]
    · have hpre : ENNReal.ofReal ⁻¹' {y} = {y.toReal} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.ofReal_toReal hyTop]⟩
        have hx_pos : 0 < x := by
          by_contra hxle
          rw [not_lt, ← ENNReal.ofReal_eq_zero] at hxle
          exact hy0 (h.symm.trans hxle)
        rw [← h, ENNReal.toReal_ofReal hx_pos.le]
      rw [hpre, hnull.measure_singleton]

/-- Non-degenerate positive joint witness for the repaired conformal coverage theorem and
end-to-end `HierarchicalProgram` lower-bound wiring: constructs a `θ`-dependent two-level binary
program on `ℝ × ℝ` over `Uniform(0, 1)` draws (`M = 2`, `α = 1 / 4`) with nontrivial suboptimality
gap and atomless score law, certifying exact score coverage `2 / 3` and probabilistic lower-bound
coverage at least `2 / 3`. -/
theorem alg1_hierarchicalProgram_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ν : Measure ℝ)
      (θRV : Fin 3 → Ω → ℝ) (P : HierarchicalProgram ℝ (Fin 1) (Fin 1))
      (xHat yHat : ℝ → Fin 1 → ℝ) (l h : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ProbabilityTheory.IsIIDSample θRV ν μ ∧
        P.RecursiveFeasible ∧
        (∀ θ, (xHat θ, yHat θ) ∈ P.masterFeasible θ) ∧
        (∀ θ, BddBelow
          ((fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ P.masterCost θ p.1 p.2) ''
            P.masterFeasible θ)) ∧
        Measurable l ∧ Measurable (fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)) ∧
        Measurable h ∧ Measurable P.masterValue ∧
        (∀ θ, l θ ≤ P.masterValue θ) ∧
        (∀ θ, l θ ≤ h θ ∧ h θ < P.masterCost θ (xHat θ) (yHat θ)) ∧
        (∀ θ, P.masterValue θ < P.masterCost θ (xHat θ) (yHat θ)) ∧
        P.masterValue 0 ≠ P.masterValue 1 ∧
        NullSingletonClass
          (Measure.map
            (fun θ ↦ conformalScore (l θ) (P.masterCost θ (xHat θ) (yHat θ))
              (scaleENN artanhScale) (h θ) (P.masterValue θ)) ν) ∧
        (let u : ℝ → ℝ := fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)
         let Φ : Fin 3 → Ω → ℝ≥0∞ := fun i ω ↦
           conformalScore (l (θRV i ω)) (u (θRV i ω)) (scaleENN artanhScale)
             (h (θRV i ω)) (P.masterValue (θRV i ω))
         let qAlpha : Ω → ℝ≥0∞ :=
           conformalQuantile 2 (1 / 4) (by norm_num) (by norm_num)
             (fun i : Fin 2 ↦ Φ i.castSucc)
         μ.real {ω | Φ (Fin.last 2) ω ≤ qAlpha ω} = 2 / 3 ∧
           (2 / 3 : ℝ) ≤
             μ.real {ω | conformalLowerBound (l (θRV (Fin.last 2) ω)) (u (θRV (Fin.last 2) ω))
               artanhScaleInv artanhScale (h (θRV (Fin.last 2) ω)) (qAlpha ω) ≤
               P.masterValue (θRV (Fin.last 2) ω)}) := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ ν)
  have hiid : ProbabilityTheory.IsIIDSample (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) ν μ :=
    isIIDSample_uniform3_unit
  let k : ℝ → ℝ := fun θ ↦ 1 + max 0 (min 1 θ)
  have hk_ge_one : ∀ θ, 1 ≤ k θ := fun θ ↦ by
    dsimp only [k]; linarith [le_max_left (0 : ℝ) (min 1 θ)]
  have hk_pos : ∀ θ, 0 < k θ := fun θ ↦ by linarith [hk_ge_one θ]
  have hk_meas : Measurable k :=
    measurable_const.add (measurable_const.max (measurable_const.min measurable_id))
  let P : HierarchicalProgram ℝ (Fin 1) (Fin 1) :=
    { paramSpace := Set.univ
      X := fun _ ↦ {![0], ![1]}
      Y := fun _ _ ↦ {![1], ![2]}
      c := fun θ ↦ ![k θ]
      d := fun θ ↦ ![k θ] }
  let xHat : ℝ → Fin 1 → ℝ := fun _ ↦ ![1]
  let yHat : ℝ → Fin 1 → ℝ := fun _ ↦ ![1]
  let l : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ := fun θ ↦ 2 * k θ * Real.tanh (max 0 (min 1 θ) * Real.artanh (1 / 2))
  have hrec : P.RecursiveFeasible := fun _ _ _ _ ↦ ⟨![1], Or.inl rfl⟩
  have hfeas : ∀ θ, (xHat θ, yHat θ) ∈ P.masterFeasible θ := fun _ ↦
    ⟨Or.inr rfl, Or.inl rfl⟩
  have hcost_eval : ∀ θ (x y : Fin 1 → ℝ), P.masterCost θ x y = k θ * (x 0 + y 0) := fun θ x y ↦ by
    simp only [HierarchicalProgram.masterCost_def, P, dotProduct, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    ring
  have hcost_ge : ∀ θ (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      p ∈ P.masterFeasible θ → k θ ≤ P.masterCost θ p.1 p.2 := fun θ p hp ↦ by
    rcases hp with ⟨hx, hy⟩
    rw [hcost_eval]
    simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    have hx0 : p.1 0 = 0 ∨ p.1 0 = 1 := by
      rcases hx with hx | hx <;> simp [hx]
    have hy0 : p.2 0 = 1 ∨ p.2 0 = 2 := by
      rcases hy with hy | hy <;> simp [hy]
    have hk0 := hk_pos θ
    rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0 <;> rw [hx0, hy0] <;> nlinarith
  have hbdd : ∀ θ, BddBelow
      ((fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ) := by
    intro θ
    refine ⟨k θ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hcost_ge θ p hp
  have hmasterVal : ∀ θ, P.masterValue θ = k θ := fun θ ↦ by
    rw [HierarchicalProgram.masterValue_def]
    refine le_antisymm ?_ ?_
    · have hmem : (![0], ![1]) ∈ P.masterFeasible θ := ⟨Or.inl rfl, Or.inl rfl⟩
      have h01 : P.masterCost θ ![0] ![1] = k θ := by
        rw [hcost_eval]; simp
      exact (csInf_le (hbdd θ) ⟨(![0], ![1]), hmem, rfl⟩).trans_eq h01
    · refine le_csInf ⟨P.masterCost θ ![0] ![1], ⟨(![0], ![1]), ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hcost_ge θ p hp
  have hu_eq : ∀ θ, P.masterCost θ (xHat θ) (yHat θ) = 2 * k θ := fun θ ↦ by
    rw [hcost_eval]; simp [xHat, yHat]; ring
  have hu_meas : Measurable (fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)) := by
    have heq : (fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)) = fun θ ↦ 2 * k θ := funext hu_eq
    rw [heq]
    exact hk_meas.const_mul 2
  have hz_meas : Measurable P.masterValue := by
    have heq : P.masterValue = k := funext hmasterVal
    simpa only [heq] using hk_meas
  have hh_meas : Measurable h :=
    (hk_meas.const_mul 2).mul
      (Real.continuous_tanh.measurable.comp
        ((measurable_const.max (measurable_const.min measurable_id)).mul measurable_const))
  have hlz : ∀ θ, l θ ≤ P.masterValue θ := fun θ ↦ by
    rw [hmasterVal]; dsimp only [l]; linarith [hk_pos θ]
  have hh_bounds : ∀ θ, l θ ≤ h θ ∧ h θ < P.masterCost θ (xHat θ) (yHat θ) := fun θ ↦ by
    rw [hu_eq]
    have harg : 0 ≤ max 0 (min 1 θ) * Real.artanh (1 / 2) :=
      mul_nonneg (le_max_left _ _) (Real.artanh_nonneg (by norm_num))
    have h2k : 0 < 2 * k θ := by linarith [hk_pos θ]
    refine ⟨mul_nonneg h2k.le (Real.tanh_nonneg harg), ?_⟩
    have hlt := mul_lt_mul_of_pos_left
      (Real.tanh_lt_one (max 0 (min 1 θ) * Real.artanh (1 / 2))) h2k
    simpa [h] using hlt
  have hgap : ∀ θ, P.masterValue θ < P.masterCost θ (xHat θ) (yHat θ) := fun θ ↦ by
    rw [hmasterVal, hu_eq]; linarith [hk_pos θ]
  have hnonconst : P.masterValue 0 ≠ P.masterValue 1 := by
    rw [hmasterVal, hmasterVal]
    dsimp only [k]
    norm_num
  have hae_score :
      (fun θ ↦ conformalScore (l θ) (P.masterCost θ (xHat θ) (yHat θ))
        (scaleENN artanhScale) (h θ) (P.masterValue θ)) =ᵐ[ν] ENNReal.ofReal := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with θ hθ
    have hclamp : max 0 (min 1 θ) = θ := by rw [min_eq_right hθ.2, max_eq_right hθ.1.le]
    have hk_ne : k θ ≠ 0 := (hk_pos θ).ne'
    have hφz_val : artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ)) (P.masterValue θ) =
        Real.artanh (1 / 2) := by
      rw [artanhScale_def, hmasterVal, hu_eq]
      dsimp only [l]
      have hdiv : (k θ - 0) / (2 * k θ - 0) = 1 / 2 := by field_simp; ring
      rw [hdiv]
    have hφz_pos : 0 < artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ)) (P.masterValue θ) := by
      rw [hφz_val]
      exact Real.artanh_pos (x := (1 / 2 : ℝ)) (by norm_num)
    have hφh_val : artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ)) (h θ) =
        θ * Real.artanh (1 / 2) := by
      rw [artanhScale_def, hu_eq]
      dsimp only [l, h]
      rw [hclamp]
      have hdiv : (2 * k θ * Real.tanh (θ * Real.artanh (1 / 2)) - 0) / (2 * k θ - 0) =
          Real.tanh (θ * Real.artanh (1 / 2)) := by field_simp; ring
      rw [hdiv, Real.artanh_tanh]
    have hφz_enn : scaleENN artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ))
        (P.masterValue θ) =
        ENNReal.ofReal (artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ)) (P.masterValue θ)) :=
      scaleENN_eq_ofReal_of_mem_Ico (artanhScale_left _ _) ⟨hlz θ, hgap θ⟩
    have hφh_enn : scaleENN artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ)) (h θ) =
        ENNReal.ofReal (artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ)) (h θ)) :=
      scaleENN_eq_ofReal_of_mem_Ico (artanhScale_left _ _) (hh_bounds θ)
    have hφz_ne0 : scaleENN artanhScale (l θ) (P.masterCost θ (xHat θ) (yHat θ))
        (P.masterValue θ) ≠ 0 := by
      rw [hφz_enn]; exact (ENNReal.ofReal_pos.mpr hφz_pos).ne'
    rw [conformalScore_of_ne_zero hφz_ne0, hφh_enn, hφz_enn, hφh_val, hφz_val,
      ENNReal.ofReal_mul hθ.1.le, ENNReal.mul_div_cancel_right]
    · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by simpa [hφz_val] using hφz_pos))
    · exact ENNReal.ofReal_ne_top
  have hnull : NullSingletonClass
      (Measure.map
        (fun θ ↦ conformalScore (l θ) (P.masterCost θ (xHat θ) (yHat θ))
          (scaleENN artanhScale) (h θ) (P.masterValue θ)) ν) := by
    rw [Measure.map_congr hae_score]
    exact nullSingletonClass_map_ofReal_uniformMeasure_unit
  have hceil : ⌈(2 : ℝ) * (1 / 4)⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0)).mpr ⟨by norm_num, by norm_num⟩
  have htarget : 1 - (⌈(2 : ℝ) * (1 / 4)⌉₊ : ℝ) / (2 + 1) = 2 / 3 := by
    rw [hceil]; norm_num
  have hcov_exact := @thm_conformal_repaired _ _ _ _ 2 (by norm_num) (1 / 4) (by norm_num)
    (by norm_num) (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) ν μ hiid
    l (fun θ ↦ P.masterCost θ (xHat θ) (yHat θ)) h P.masterValue
    measurable_const hu_meas hh_meas hz_meas (scaleENN artanhScale)
    (measurable_scaleENN measurable_artanhScale) hnull
  have hlu : ∀ θ, l θ < P.masterCost θ (xHat θ) (yHat θ) := fun θ ↦
    (hh_bounds θ).1.trans_lt (hh_bounds θ).2
  have hbound := alg1_hierarchicalProgram_conformalLowerBound_prob_ge P (M := 2) (by norm_num)
    (α := 1 / 4) (by norm_num) (by norm_num) hiid hfeas hbdd
    measurable_const hu_meas hh_meas hz_meas hlz
    (fun θ ↦ (hh_bounds θ).1) (fun θ ↦ (hh_bounds θ).2) measurable_artanhScale
    (fun θ ↦ artanhScale_left _ _)
    (fun θ ↦ artanhScale_strictMonoOn (hlu θ))
    (fun θ ↦ (artanhScaleInv_strictMono (hlu θ)).monotone.monotoneOn _)
    (fun θ _ hx ↦ artanhScaleInv_artanhScale (hlu θ) hx)
    (fun θ _ hy ↦ (artanhScaleInv_mem_Ico (hlu θ) hy).2)
  exact ⟨Fin 3 → ℝ, inferInstance, μ, ν, fun i ω ↦ ω i, P, xHat, yHat, l, h,
    hiid.isProbabilityMeasure_left, hiid.isProbabilityMeasure_right, hiid, hrec, hfeas, hbdd,
    measurable_const, hu_meas, hh_meas, hz_meas, hlz, hh_bounds, hgap, hnonconst, hnull,
    hcov_exact.trans htarget, htarget ▸ hbound.2⟩

end PositiveWitness

end Papers.arxiv_2512_03547
