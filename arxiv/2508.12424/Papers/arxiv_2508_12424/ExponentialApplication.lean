module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Papers.arxiv_2508_12424.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential Growth Application and Shared Average Bounds

Formalization of the exponential-growth application in Section 4 (`\label{sec:applications}`) of
Nolbert Morales and Edward A. Turner, *Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication* (`arXiv:2508.12424v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Shared positive-average bounds** (`twoSpecies_avg_bounds`): positivity and strict ordering
   $0 < \overline{q f_0} < \overline{f_0}$ and $0 < \overline{p f_1} < \overline{f_1}$ whenever
   $0 < \eta$ and $\nu < 1$, reused by the split-delay logistic application in
   `Papers.arxiv_2508_12424.Applications`.
2. **Exponential growth (`\eqref{App1}` and Corollary `\label{Teoapp1}`)**: unique interior root
   and explicit closed-form quadratic/linear root formulas (`existsUnique_algRootSet_linear`,
   `algRootSet_linear_eq_singleton`), verification of conditions `[S]` and `[C]`
   (`conditionS_linear`, `conditionC_linear`), existence of $T$-periodic positive solutions in
   $[\eta, \nu] \times [1 - \nu, 1 - \eta]$ for $0 < \eta < \nu < 1$
   (`exists_periodic_quasispeciesSol_linear`), and unique constant solution $(\eta, 1 - \eta)$ for
   $0 < \eta = \nu < 1$ (`existsUnique_periodic_quasispeciesSol_linear_of_eta_eq_nu`).
3. **Non-autonomous witness** (`exists_nonautonomous_linear_witness`): verifies all hypotheses and
   conclusions of Corollary `\label{Teoapp1}` on a genuinely non-autonomous $2\pi$-periodic system
   with $0 < \eta = 1/4 < \nu = 3/4 < 1$.
4. **Equal-mutation witness and counterexample** (`exists_eta_eq_nu_linear_witness`,
   `exists_not_linear_quasispeciesSol_const_eta`): non-vacuity witness for the repaired
   equal-mutation clause $0 < \eta = \nu < 1$ of Corollary `\label{Teoapp1}` and explicit
   refutation of the literal formula $x_0 = x_1 = \eta$ at $\eta = 1/3$.

## Main declarations

- `Papers.arxiv_2508_12424.twoSpecies_avg_bounds`
- `Papers.arxiv_2508_12424.existsUnique_algRootSet_linear`
- `Papers.arxiv_2508_12424.algRootSet_linear_eq_singleton`
- `Papers.arxiv_2508_12424.conditionS_linear`
- `Papers.arxiv_2508_12424.conditionC_linear`
- `Papers.arxiv_2508_12424.exists_periodic_quasispeciesSol_linear`
- `Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_linear_of_eta_eq_nu`
- `Papers.arxiv_2508_12424.twoSpecies_nonautonomous_witness_base`
- `Papers.arxiv_2508_12424.exists_nonautonomous_linear_witness`
- `Papers.arxiv_2508_12424.exists_eta_eq_nu_linear_witness`
- `Papers.arxiv_2508_12424.exists_not_linear_quasispeciesSol_const_eta`

## Source correspondence

- `main.tex` (`arXiv:2508.12424v1`),
  Section `\label{sec:applications}`, `\eqref{App1}` and Corollary `\label{Teoapp1}`:
  `Papers.arxiv_2508_12424.existsUnique_algRootSet_linear`,
  `Papers.arxiv_2508_12424.algRootSet_linear_eq_singleton`,
  `Papers.arxiv_2508_12424.conditionS_linear`,
  `Papers.arxiv_2508_12424.conditionC_linear`,
  `Papers.arxiv_2508_12424.exists_periodic_quasispeciesSol_linear`,
  `Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_linear_of_eta_eq_nu`.

## Formalization notes

- As in Theorem `\label{TeoS}`, the equal-mutation clause (`0 < \eta = \nu < 1`) of Corollary
  `\label{Teoapp1}` (`arXiv:2508.12424v1`, line 457) writes $x_0 = x_1 = \eta$ instead of
  $(x_0, x_1) = (\eta, 1 - \eta)$;
  `Papers.arxiv_2508_12424.exists_not_linear_quasispeciesSol_const_eta` refutes the literal
  $(\eta, \eta)$ formula at $\eta = 1/3$, and
  `Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_linear_of_eta_eq_nu` proves the
  repaired uniqueness statement.
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Shared positive-average bounds for `a₀, a₁, b₀, b₁` -/

private lemma avg_pos_of_pos {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) : 0 < ODE.periodicAverage T g := by
  rw [ODE.periodicAverage_def]
  exact mul_pos (inv_pos.mpr hT)
    (intervalIntegral.integral_pos hT hg_cont.continuousOn (fun t _ ↦ (hg_pos t).le)
      ⟨0, ⟨le_rfl, hT.le⟩, hg_pos 0⟩)

/-- Positivity and strict ordering bounds for the time averages `a₀ = \overline{f₀}`,
`a₁ = \overline{f₁}`, `b₀ = \overline{q f₀}`, and `b₁ = \overline{p f₁}` whenever `0 < η` and
`ν < 1`. -/
theorem twoSpecies_avg_bounds {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    0 < ODE.periodicAverage T f₀ ∧ 0 < ODE.periodicAverage T f₁ ∧
      0 < ODE.periodicAverage T (fun t ↦ q t * f₀ t) ∧
      ODE.periodicAverage T (fun t ↦ q t * f₀ t) < ODE.periodicAverage T f₀ ∧
      0 < ODE.periodicAverage T (fun t ↦ p t * f₁ t) ∧
      ODE.periodicAverage T (fun t ↦ p t * f₁ t) < ODE.periodicAverage T f₁ := by
  have ha₀ : 0 < ODE.periodicAverage T f₀ := avg_pos_of_pos hT hf₀c hf₀_pos
  have ha₁ : 0 < ODE.periodicAverage T f₁ := avg_pos_of_pos hT hf₁c hf₁_pos
  have hb₀_pos : 0 < ODE.periodicAverage T (fun t ↦ q t * f₀ t) :=
    avg_pos_of_pos hT (hqc.mul hf₀c) fun t ↦
      mul_pos (hη_pos.trans_le (etaBound_le_q hT hqc hqp t)) (hf₀_pos t)
  have hb₁_pos : 0 < ODE.periodicAverage T (fun t ↦ p t * f₁ t) :=
    avg_pos_of_pos hT (hpc.mul hf₁c) fun t ↦
      mul_pos (hη_pos.trans_le (etaBound_le_p hT hpc hpp t)) (hf₁_pos t)
  have hd₀_pos : 0 < ODE.periodicAverage T (fun t ↦ (1 - q t) * f₀ t) :=
    avg_pos_of_pos hT ((continuous_const.sub hqc).mul hf₀c) fun t ↦
      mul_pos (sub_pos.mpr ((q_le_nuBound hT hqc hqp t).trans_lt hν_lt_one)) (hf₀_pos t)
  have hd₁_pos : 0 < ODE.periodicAverage T (fun t ↦ (1 - p t) * f₁ t) :=
    avg_pos_of_pos hT ((continuous_const.sub hpc).mul hf₁c) fun t ↦
      mul_pos (sub_pos.mpr ((p_le_nuBound hT hpc hpp t).trans_lt hν_lt_one)) (hf₁_pos t)
  have hi₀ : IntervalIntegrable f₀ volume 0 T := hf₀c.intervalIntegrable 0 T
  have hi₁ : IntervalIntegrable f₁ volume 0 T := hf₁c.intervalIntegrable 0 T
  have hiq : IntervalIntegrable (fun t ↦ q t * f₀ t) volume 0 T :=
    (hqc.mul hf₀c).intervalIntegrable 0 T
  have hip : IntervalIntegrable (fun t ↦ p t * f₁ t) volume 0 T :=
    (hpc.mul hf₁c).intervalIntegrable 0 T
  have hd₀_eq : ODE.periodicAverage T (fun t ↦ (1 - q t) * f₀ t) =
      ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t) := by
    have hfun : (fun t ↦ (1 - q t) * f₀ t) = fun t ↦ f₀ t - q t * f₀ t := by
      ext t; ring
    rw [hfun, ODE.periodicAverage_sub hi₀ hiq]
  have hd₁_eq : ODE.periodicAverage T (fun t ↦ (1 - p t) * f₁ t) =
      ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t) := by
    have hfun : (fun t ↦ (1 - p t) * f₁ t) = fun t ↦ f₁ t - p t * f₁ t := by
      ext t; ring
    rw [hfun, ODE.periodicAverage_sub hi₁ hip]
  exact ⟨ha₀, ha₁, hb₀_pos, by linarith, hb₁_pos, by linarith⟩

/-! ### 2. Exponential growth (`\eqref{App1}` and Corollary `\label{Teoapp1}`) -/

private lemma linearQuadPoly_deriv_pos {a₀ a₁ b₀ b₁ x₀ x₂ : ℝ}
    (hb₀_lt : b₀ < a₀) (hb₁_pos : 0 < b₁)
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < 1) (hx₂_pos : 0 < x₂) (hx₂_lt : x₂ < 1)
    (hroot : (a₀ - a₁) * x₀ ^ 2 + (a₁ + b₁ - b₀) * x₀ - b₁ = 0) :
    0 < (a₀ - a₁) * (x₀ + x₂) + (a₁ + b₁ - b₀) := by
  have h1 : 0 < (a₀ - a₁) * x₀ + (a₁ + b₁ - b₀) := by
    have hmul : x₀ * ((a₀ - a₁) * x₀ + (a₁ + b₁ - b₀)) = b₁ := by linarith
    nlinarith
  have h2 : 0 < (a₀ - a₁) * (x₀ + 1) + (a₁ + b₁ - b₀) := by
    have hmul : (1 - x₀) * ((a₀ - a₁) * (x₀ + 1) + (a₁ + b₁ - b₀)) = a₀ - b₀ := by
      calc (1 - x₀) * ((a₀ - a₁) * (x₀ + 1) + (a₁ + b₁ - b₀))
          = (a₀ - b₀) - ((a₀ - a₁) * x₀ ^ 2 + (a₁ + b₁ - b₀) * x₀ - b₁) := by ring
        _ = a₀ - b₀ := by rw [hroot, sub_zero]
    nlinarith
  rcases le_or_gt 0 (a₀ - a₁) with hA | hA <;> nlinarith

private lemma mem_algRootSet_linear_iff {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (xy : ℝ × ℝ) :
    let a₀ := ODE.periodicAverage T f₀
    let a₁ := ODE.periodicAverage T f₁
    let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
    let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
    xy ∈ algRootSet T f₀ f₁ q p id ↔
      xy.1 ∈ Ioo 0 1 ∧ xy.2 = 1 - xy.1 ∧
        (a₀ - a₁) * xy.1 ^ 2 + (a₁ + b₁ - b₀) * xy.1 - b₁ = 0 := by
  intro a₀ a₁ b₀ b₁
  rcases xy with ⟨x, y⟩
  rw [mem_algRootSet_iff]
  refine ⟨fun ⟨⟨hx, hy⟩, hmap⟩ ↦ ?_, fun ⟨hx, hy, hPx⟩ ↦ ?_⟩
  · obtain ⟨hsum, _, _⟩ := mem_Icc_of_algMap_eq_zero hT hf₀_pos hf₀c hf₁_pos hf₁c
      hqc hqp hpc hpp (fun _ hu ↦ hu.1) hx hy hmap
    have h0 : algEq0 T f₀ f₁ q p id x y = 0 := by
      have := congrArg Prod.fst hmap; rwa [algMap_def] at this
    rw [algEq0_def] at h0
    refine ⟨hx, by linarith, ?_⟩
    have h0' : b₀ * x + b₁ * (1 - x) - x * (a₀ * x + a₁ * (1 - x)) = 0 := by
      simpa only [show y = 1 - x by linarith, id_eq, a₀, a₁, b₀, b₁] using h0
    linarith
  · dsimp only at hy
    refine ⟨⟨hx, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩, ?_⟩
    rw [algMap_def]
    ext
    · change algEq0 T f₀ f₁ q p id x y = 0
      rw [algEq0_def, hy]
      have heq : b₀ * x + b₁ * (1 - x) - x * (a₀ * x + a₁ * (1 - x)) =
          -((a₀ - a₁) * x ^ 2 + (a₁ + b₁ - b₀) * x - b₁) := by ring
      simp only [id_eq, a₀, a₁, b₀, b₁, heq, hPx, neg_zero]
    · change algEq1 T f₀ f₁ q p id x y = 0
      rw [algEq1_def, hy]
      have heq : (a₀ - b₀) * x + (a₁ - b₁) * (1 - x) - (1 - x) * (a₀ * x + a₁ * (1 - x)) =
          (a₀ - a₁) * x ^ 2 + (a₁ + b₁ - b₀) * x - b₁ := by ring
      simp only [id_eq, a₀, a₁, b₀, b₁, heq, hPx]

/-- For exponential growth `ψ = id` and `0 < η < ν < 1`, the averaged algebraic system
`\eqref{sist}` admits a unique root in `(0, 1) × (0, 1)`. -/
theorem existsUnique_algRootSet_linear {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    ∃! xy : ℝ × ℝ, xy ∈ algRootSet T f₀ f₁ q p id := by
  obtain ⟨_, _, _, hb₀_lt, hb₁_pos, _⟩ :=
    twoSpecies_avg_bounds hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one
  let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
  let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
  let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
  let P : ℝ → ℝ := fun x ↦ (a₀ - a₁) * x ^ 2 + (a₁ + b₁ - b₀) * x - b₁
  have hP0 : P 0 < 0 := by
    have : P 0 = -b₁ := by dsimp only [P]; ring
    linarith
  have hP1 : 0 < P 1 := by
    have : P 1 = a₀ - b₀ := by dsimp only [P]; ring
    linarith
  obtain ⟨x₀, hx₀_Ioo, hPx₀⟩ := intermediate_value_Ioo zero_le_one
    (by fun_prop : Continuous P).continuousOn ⟨hP0, hP1⟩
  have hchar := mem_algRootSet_linear_iff hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
  refine ⟨(x₀, 1 - x₀), (hchar (x₀, 1 - x₀)).mpr ⟨hx₀_Ioo, rfl, hPx₀⟩, fun xy hxy ↦ ?_⟩
  obtain ⟨hx_Ioo, hy_eq, hPx⟩ := (hchar xy).mp hxy
  have hx_eq : xy.1 = x₀ := by
    have hdiff : (xy.1 - x₀) * ((a₀ - a₁) * (xy.1 + x₀) + (a₁ + b₁ - b₀)) = 0 := by
      calc (xy.1 - x₀) * ((a₀ - a₁) * (xy.1 + x₀) + (a₁ + b₁ - b₀))
          = P xy.1 - P x₀ := by dsimp only [P]; ring
        _ = 0 := by rw [show P xy.1 = 0 from hPx, hPx₀, sub_self]
    have hpos : 0 < (a₀ - a₁) * (xy.1 + x₀) + (a₁ + b₁ - b₀) :=
      linearQuadPoly_deriv_pos hb₀_lt hb₁_pos hx_Ioo.1 hx_Ioo.2
        hx₀_Ioo.1 hx₀_Ioo.2 hPx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  exact Prod.ext hx_eq (hy_eq.trans (by rw [hx_eq]))

/-- Explicit closed-form singleton characterization of `algRootSet` for exponential growth
`ψ = id` (`arXiv:2508.12424v1`, Section 4, proof of Corollary `\label{Teoapp1}`):
- Case 1 (`a₀ ≠ a₁`): quadratic root
  `x₀ = (√((a₁ + b₁ - b₀)² + 4 b₁ (a₀ - a₁)) - (a₁ + b₁ - b₀)) / (2 (a₀ - a₁))`, `x₁ = 1 - x₀`.
- Case 2 (`a₀ = a₁`): linear root `x₀ = b₁ / (a₀ + b₁ - b₀)`,
  `1 - x₀ = (a₀ - b₀) / (a₀ + b₁ - b₀)`. -/
theorem algRootSet_linear_eq_singleton {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    let a₀ := ODE.periodicAverage T f₀
    let a₁ := ODE.periodicAverage T f₁
    let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
    let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
    (a₀ ≠ a₁ →
      let x₀ := (Real.sqrt ((a₁ + b₁ - b₀) ^ 2 + 4 * b₁ * (a₀ - a₁)) - (a₁ + b₁ - b₀)) /
        (2 * (a₀ - a₁))
      algRootSet T f₀ f₁ q p id = {(x₀, 1 - x₀)}) ∧
    (a₀ = a₁ →
      let x₀ := b₁ / (a₀ + b₁ - b₀)
      algRootSet T f₀ f₁ q p id = {(x₀, 1 - x₀)} ∧
        1 - x₀ = (a₀ - b₀) / (a₀ + b₁ - b₀)) := by
  obtain ⟨_, _, _, hb₀_lt, hb₁_pos, _⟩ :=
    twoSpecies_avg_bounds hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one
  obtain ⟨xy₁, _, huniq⟩ := existsUnique_algRootSet_linear hT hf₀_pos hf₀c hf₁_pos hf₁c
    hqc hqp hpc hpp hη_pos hν_lt_one
  have hchar := mem_algRootSet_linear_iff hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
  have hsing : ∀ xy₀, xy₀ ∈ algRootSet T f₀ f₁ q p id →
      algRootSet T f₀ f₁ q p id = {xy₀} := fun xy₀ hxy₀ ↦ by
    ext xy
    exact ⟨fun h ↦ mem_singleton_iff.mpr ((huniq xy h).trans (huniq xy₀ hxy₀).symm),
      fun h ↦ mem_singleton_iff.mp h ▸ hxy₀⟩
  intro a₀ a₁ b₀ b₁
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · intro x₀
    let A : ℝ := a₀ - a₁
    let B : ℝ := a₁ + b₁ - b₀
    let D : ℝ := B ^ 2 + 4 * b₁ * A
    let s : ℝ := Real.sqrt D
    have hA_ne : A ≠ 0 := sub_ne_zero.mpr hne
    have hD_id : D = (a₁ - b₀ - b₁) ^ 2 + 4 * b₁ * (a₀ - b₀) := by dsimp only [D, B, A]; ring
    have hD_pos : 0 < D := by
      rw [hD_id]
      have : 0 < a₀ - b₀ := sub_pos.mpr hb₀_lt
      nlinarith [sq_nonneg (a₁ - b₀ - b₁)]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
    have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hx₀_eq : x₀ = (s - B) / (2 * A) := rfl
    have hx₀_Ioo : x₀ ∈ Ioo 0 1 := by
      rw [hx₀_eq]
      rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
      · have hB_pos : 0 < B := by dsimp only [B, A] at *; linarith
        have hs_lt_B : s < B := by
          have : s ^ 2 < B ^ 2 := by rw [hs_sq]; dsimp only [D]; nlinarith
          nlinarith
        refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hs_lt_B) (by linarith), ?_⟩
        rw [div_lt_iff_of_neg (by linarith), one_mul]
        rcases le_or_gt (2 * A + B) 0 with hle | hpos
        · linarith
        · have hdiff : s ^ 2 - (2 * A + B) ^ 2 = -4 * A * (a₀ - b₀) := by
            rw [hs_sq]; dsimp only [D, B, A]; ring
          have : (2 * A + B) ^ 2 < s ^ 2 := by nlinarith
          nlinarith
      · have hB_lt_s : B < s := by
          have : B ^ 2 < s ^ 2 := by rw [hs_sq]; dsimp only [D]; nlinarith
          nlinarith
        refine ⟨div_pos (sub_pos.mpr hB_lt_s) (by linarith), ?_⟩
        rw [div_lt_one (by linarith)]
        have h2AB_pos : 0 < 2 * A + B := by dsimp only [A, B] at *; linarith
        have hdiff : (2 * A + B) ^ 2 - s ^ 2 = 4 * A * (a₀ - b₀) := by
          rw [hs_sq]; dsimp only [D, B, A]; ring
        have : s ^ 2 < (2 * A + B) ^ 2 := by nlinarith
        nlinarith
    have hP : A * x₀ ^ 2 + B * x₀ - b₁ = 0 := by
      rw [hx₀_eq]
      calc A * ((s - B) / (2 * A)) ^ 2 + B * ((s - B) / (2 * A)) - b₁
          = (s ^ 2 - D) / (4 * A) := by dsimp only [D]; field_simp [hA_ne]; ring
        _ = 0 := by rw [hs_sq, sub_self, zero_div]
    exact hsing (x₀, 1 - x₀) ((hchar (x₀, 1 - x₀)).mpr ⟨hx₀_Ioo, rfl, hP⟩)
  · intro x₀
    have hden_pos : 0 < a₀ + b₁ - b₀ := by linarith
    have hx₀_Ioo : x₀ ∈ Ioo 0 1 :=
      ⟨div_pos hb₁_pos hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
    have h1sub : 1 - x₀ = (a₀ - b₀) / (a₀ + b₁ - b₀) := by
      dsimp only [x₀]; field_simp [hden_pos.ne']; ring
    have hP : (a₀ - a₁) * x₀ ^ 2 + (a₁ + b₁ - b₀) * x₀ - b₁ = 0 := by
      rw [← heq, sub_self, zero_mul, zero_add]
      dsimp only [x₀]; field_simp [hden_pos.ne']; ring
    exact ⟨hsing (x₀, 1 - x₀) ((hchar (x₀, 1 - x₀)).mpr ⟨hx₀_Ioo, rfl, hP⟩), h1sub⟩

/-- Condition `[S]` holds for exponential growth `ψ = id` whenever `0 < η` and `ν < 1`. -/
theorem conditionS_linear {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    ConditionS T f₀ f₁ q p id := by
  obtain ⟨xy, hxy, _⟩ := existsUnique_algRootSet_linear hT hf₀_pos hf₀c hf₁_pos hf₁c
    hqc hqp hpc hpp hη_pos hν_lt_one
  exact (conditionS_iff T f₀ f₁ q p id).mpr ⟨xy, hxy⟩

/-- Condition `[C]` holds for exponential growth `ψ = id` whenever `0 < η` and `ν < 1`. -/
theorem conditionC_linear {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    ConditionC T f₀ f₁ q p id (fun _ ↦ 1) := by
  obtain ⟨ha₀, ha₁, _, hb₀_lt, hb₁_pos, _⟩ :=
    twoSpecies_avg_bounds hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one
  obtain ⟨xy₀, hxy₀, huniq⟩ := existsUnique_algRootSet_linear hT hf₀_pos hf₀c hf₁_pos hf₁c
    hqc hqp hpc hpp hη_pos hν_lt_one
  have hroot_eq : algRootSet T f₀ f₁ q p id = {xy₀} := by
    ext xy
    exact ⟨fun h ↦ mem_singleton_iff.mpr (huniq xy h), fun h ↦ mem_singleton_iff.mp h ▸ hxy₀⟩
  obtain ⟨hx₀_Ioo, hy₀_eq, hPx₀⟩ :=
    (mem_algRootSet_linear_iff hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp xy₀).mp hxy₀
  let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
  let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
  let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
  have hdet_eq : algDet T f₀ f₁ q p id (fun _ ↦ 1) xy₀.1 xy₀.2 =
      (a₀ * xy₀.1 + a₁ * xy₀.2) * ((a₀ - a₁) * (xy₀.1 + xy₀.1) + (a₁ + b₁ - b₀)) := by
    rw [algDet_def, hy₀_eq]
    dsimp only [id_eq, a₀, a₁, b₀, b₁]; ring
  have hdet_pos : 0 < algDet T f₀ f₁ q p id (fun _ ↦ 1) xy₀.1 xy₀.2 := by
    rw [hdet_eq]
    have hder : 0 < (a₀ - a₁) * (xy₀.1 + xy₀.1) + (a₁ + b₁ - b₀) :=
      linearQuadPoly_deriv_pos hb₀_lt hb₁_pos hx₀_Ioo.1 hx₀_Ioo.2
        hx₀_Ioo.1 hx₀_Ioo.2 hPx₀
    have hy₀_pos : 0 < xy₀.2 := by linarith [hx₀_Ioo.2]
    exact mul_pos (add_pos (mul_pos ha₀ hx₀_Ioo.1) (mul_pos ha₁ hy₀_pos)) hder
  exact conditionC_of_unique_root hroot_eq hdet_pos.ne'

/-- **Corollary 1 (`\label{Teoapp1}`, existence)**: For exponential growth `ψ(x) = x`
(`\eqref{App1}`) and `0 < η < ν < 1`, there exists at least one $T$-periodic positive solution
$(x_0, x_1)$ satisfying $\eta \le x_0(t) \le \nu$, $1 - \nu \le x_1(t) \le 1 - \eta$, and
$x_0(t) + x_1(t) = 1$ for all $t \in \mathbb{R}$. -/
theorem exists_periodic_quasispeciesSol_linear {T : ℝ} (hT : 0 < T)
    {f₀ f₁ q p τ₀ τ₁ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
    (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T)
    (hη_pos : 0 < etaBound T q p)
    (hν_lt_one : nuBound T q p < 1) :
    ∃ x₀ x₁ : ℝ → ℝ,
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) id ![x₀, x₁] ∧
      Function.Periodic x₀ T ∧ Function.Periodic x₁ T ∧
      ∀ t : ℝ, x₀ t ∈ Icc (etaBound T q p) (nuBound T q p) ∧
        x₁ t ∈ Icc (1 - nuBound T q p) (1 - etaBound T q p) ∧ x₀ t + x₁ t = 1 :=
  exists_periodic_quasispeciesSol_of_conditionS_conditionC hT
    hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp hτ₀c hτ₀p hτ₁c hτ₁p
    continuousOn_id (fun _ hu ↦ hu.1) (fun u _ ↦ hasDerivAt_id u)
    hη_pos hν_lt_one
    (conditionS_linear hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one)
    (conditionC_linear hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one)

/-- **Corollary 1 (`\label{Teoapp1}`, uniqueness)**: When `0 < η = ν < 1`, `(η, 1 - η)` is the
unique positive $T$-periodic solution of the exponential-growth system `\eqref{App1}`. -/
theorem existsUnique_periodic_quasispeciesSol_linear_of_eta_eq_nu {T : ℝ} (hT : 0 < T)
    {f₀ f₁ q p τ₀ τ₁ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t)
    (hf₁_pos : ∀ t, 0 < f₁ t)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p)
    (hη_eq_ν : etaBound T q p = nuBound T q p)
    (hν_lt_one : nuBound T q p < 1) :
    let η : ℝ := etaBound T q p
    (∀ t : ℝ, (fun _ : ℝ ↦ η) t ∈ Ioo 0 1 ∧ (fun _ : ℝ ↦ 1 - η) t ∈ Ioo 0 1) ∧
    IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) id
      ![fun _ ↦ η, fun _ ↦ 1 - η] ∧
    (∀ x₀ x₁ : ℝ → ℝ,
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) id ![x₀, x₁] →
      Function.Periodic x₀ T → Function.Periodic x₁ T →
      (∀ t ∈ Icc 0 T, x₀ t ∈ Ioo 0 1 ∧ x₁ t ∈ Ioo 0 1) →
      x₀ = (fun _ ↦ η) ∧ x₁ = (fun _ ↦ 1 - η)) :=
  existsUnique_periodic_quasispeciesSol_of_eta_eq_nu hT hf₀_pos hf₁_pos hqc hqp hpc hpp
    (fun _ hu ↦ hu.1) hη_pos hη_eq_ν hν_lt_one

/-! ### 3. Shared non-autonomous witness data and Corollary `\label{Teoapp1}` witness -/

/-- Shared non-autonomous $2\pi$-periodic coefficients with `0 < η = 1/4 < ν = 3/4 < 1` and
row-stochastic mutation matrix `twoSpeciesMatrix q p`, reused across the linear, logistic, and
split-delay witnesses. -/
theorem twoSpecies_nonautonomous_witness_base :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let f₁ : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let q : ℝ → ℝ := fun t ↦ 1 / 2 + 1 / 4 * Real.sin t
    let p : ℝ → ℝ := fun _ ↦ 1 / 4
    0 < T ∧ (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      etaBound T q p = 1 / 4 ∧ nuBound T q p = 3 / 4 := by
  intro T f₀ f₁ q p
  have hT : 0 < T := by dsimp only [T]; positivity
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  have hqc : Continuous q := by dsimp only [q]; fun_prop
  have hq_Icc : ∀ t, q t ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun t ↦ by
    dsimp only [q]
    exact ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hq_inf : sInf (q '' Icc 0 T) = 1 / 4 := by
    refine le_antisymm ?_ (le_csInf ⟨q 0, ⟨0, left_mem_Icc.mpr hT.le, rfl⟩⟩ ?_)
    · exact csInf_le (isCompact_Icc.image hqc).bddBelow
        ⟨3 * Real.pi / 2, ⟨by positivity, by dsimp only [T]; linarith [Real.pi_pos]⟩, by
          dsimp only [q]; rw [hsin_3pi2]; norm_num⟩
    · rintro _ ⟨t, _, rfl⟩; exact (hq_Icc t).1
  have hq_sup : sSup (q '' Icc 0 T) = 3 / 4 := by
    refine le_antisymm (csSup_le ⟨q 0, ⟨0, left_mem_Icc.mpr hT.le, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨t, _, rfl⟩; exact (hq_Icc t).2
    · exact le_csSup (isCompact_Icc.image hqc).bddAbove
        ⟨Real.pi / 2, ⟨by positivity, by dsimp only [T]; linarith [Real.pi_pos]⟩, by
          dsimp only [q]; rw [Real.sin_pi_div_two]; norm_num⟩
  have hp_inf : sInf (p '' Icc 0 T) = 1 / 4 := by
    rw [show p = fun _ ↦ (1 / 4 : ℝ) from rfl, hne.image_const, csInf_singleton]
  have hp_sup : sSup (p '' Icc 0 T) = 1 / 4 := by
    rw [show p = fun _ ↦ (1 / 4 : ℝ) from rfl, hne.image_const, csSup_singleton]
  refine ⟨hT, fun t ↦ by dsimp only [f₀]; linarith [Real.neg_one_le_cos t],
    by dsimp only [f₀]; fun_prop, fun t ↦ by simp [f₀, T],
    fun t ↦ by dsimp only [f₁]; linarith [Real.neg_one_le_sin t],
    by dsimp only [f₁]; fun_prop, fun t ↦ by simp [f₁, T],
    hqc, fun t ↦ by simp [q, T], continuous_const, fun _ ↦ rfl,
    twoSpeciesMatrix_mem_rowStochastic
      (fun t ↦ ⟨by linarith [(hq_Icc t).1], by linarith [(hq_Icc t).2]⟩)
      (fun _ ↦ by change (1 / 4 : ℝ) ∈ Icc 0 1; norm_num),
    by rw [etaBound_def, hq_inf, hp_inf, min_self],
    by rw [nuBound_def, hq_sup, hp_sup]; norm_num⟩

/-- Joint intended-domain non-vacuity witness for Corollary `\label{Teoapp1}` (exponential growth
`ψ = id`): on the genuinely non-autonomous $2\pi$-periodic system with `f₀(t) = 2 + cos t`,
`f₁(t) = 2 + sin t`, `q(t) = 1/2 + (1/4) sin t`, `p(t) = 1/4`, `τ₀(t) = 1 + sin t`, and
`τ₁(t) = 1 + cos t`, one has `η = 1/4`, `ν = 3/4`, row-stochastic `twoSpeciesMatrix q p`,
`ConditionS`, `ConditionC`, and a $2\pi$-periodic positive solution `(x₀, x₁)` oscillating within
`[1/4, 3/4] × [1/4, 3/4]` on the simplex `x₀(t) + x₁(t) = 1`. -/
theorem exists_nonautonomous_linear_witness :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let f₁ : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let q : ℝ → ℝ := fun t ↦ 1 / 2 + 1 / 4 * Real.sin t
    let p : ℝ → ℝ := fun _ ↦ 1 / 4
    let τ₀ : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    let τ₁ : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    0 < T ∧ (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      etaBound T q p = 1 / 4 ∧ nuBound T q p = 3 / 4 ∧
      ConditionS T f₀ f₁ q p id ∧
      ConditionC T f₀ f₁ q p id (fun _ ↦ 1) ∧
      ∃ x₀ x₁ : ℝ → ℝ,
        IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) id ![x₀, x₁] ∧
        Function.Periodic x₀ T ∧ Function.Periodic x₁ T ∧
        ∀ t : ℝ, x₀ t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
          x₁ t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ x₀ t + x₁ t = 1 := by
  intro T f₀ f₁ q p τ₀ τ₁
  obtain ⟨hT, hf₀_pos, hf₀c, hf₀p, hf₁_pos, hf₁c, hf₁p, hqc, hqp, hpc, hpp, hQ, hη, hν⟩ :=
    twoSpecies_nonautonomous_witness_base
  have hS := conditionS_linear hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
    (by linarith) (by linarith)
  have hC := conditionC_linear hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
    (by linarith) (by linarith)
  obtain ⟨x₀, x₁, hsol, hx₀p, hx₁p, hbox⟩ := exists_periodic_quasispeciesSol_linear
    (τ₀ := τ₀) (τ₁ := τ₁) hT
    hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp
    (by dsimp only [τ₀]; fun_prop) (fun t ↦ by simp [τ₀])
    (by dsimp only [τ₁]; fun_prop) (fun t ↦ by simp [τ₁])
    (by linarith) (by linarith)
  refine ⟨hT, hQ, hη, hν, hS, hC, x₀, x₁, hsol, hx₀p, hx₁p, fun t ↦ ?_⟩
  have hbt := hbox t; rw [hη, hν] at hbt; norm_num at hbt; exact hbt

/-! ### 4. Equal-mutation witness and counterexample for Corollary `\label{Teoapp1}` -/

private lemma etaBound_nuBound_const {T c : ℝ} (hT : 0 < T) :
    etaBound T (fun _ ↦ c) (fun _ ↦ c) = c ∧ nuBound T (fun _ ↦ c) (fun _ ↦ c) = c := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  rw [etaBound_def, nuBound_def, hne.image_const, csInf_singleton, csSup_singleton,
    min_self, max_self]
  exact ⟨rfl, rfl⟩

/-- Non-vacuity witness for Corollary `\label{Teoapp1}` in the equal-mutation case `0 < η = ν < 1`
(`Papers.arxiv_2508_12424.existsUnique_periodic_quasispeciesSol_linear_of_eta_eq_nu`): for
`T = 2π`, time-varying positive periodic replication rates `f₀(t) = 2 + cos t`,
`f₁(t) = 2 + sin t`, constant equal mutation probabilities `q = p = 1/3`, and time-varying delays
`τ₀(t) = 1 + sin t`, `τ₁(t) = 1 + cos t`, all standing hypotheses hold simultaneously with
`η = ν = 1/3`, and `(1/3, 2/3)` is the unique positive `2π`-periodic solution of `\eqref{App1}` in
the standard simplex `Σ₂`. -/
theorem exists_eta_eq_nu_linear_witness :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let f₁ : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let q : ℝ → ℝ := fun _ ↦ 1 / 3
    let p : ℝ → ℝ := fun _ ↦ 1 / 3
    let τ₀ : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    let τ₁ : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    let η : ℝ := etaBound T q p
    0 < T ∧
      (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, 0 ≤ τ₀ t) ∧ Continuous τ₀ ∧ Function.Periodic τ₀ T ∧
      (∀ t, 0 ≤ τ₁ t) ∧ Continuous τ₁ ∧ Function.Periodic τ₁ T ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      0 < η ∧ η = nuBound T q p ∧ nuBound T q p < 1 ∧
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) id
        ![fun _ ↦ η, fun _ ↦ 1 - η] ∧
      (∀ t : ℝ, (fun i : Fin 2 ↦ (![fun _ : ℝ ↦ η, fun _ ↦ 1 - η] i) t) ∈
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights) ∧
      (∀ x₀ x₁ : ℝ → ℝ,
        IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) id ![x₀, x₁] →
        Function.Periodic x₀ T → Function.Periodic x₁ T →
        (∀ t ∈ Icc 0 T, x₀ t ∈ Ioo 0 1 ∧ x₁ t ∈ Ioo 0 1) →
        x₀ = (fun _ ↦ η) ∧ x₁ = (fun _ ↦ 1 - η)) := by
  intro T f₀ f₁ q p τ₀ τ₁ η
  have hT : 0 < T := by dsimp only [T]; positivity
  have hη : η = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).1
  have hν : nuBound T q p = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).2
  have hf₀_pos : ∀ t, 0 < f₀ t := fun t ↦ by dsimp only [f₀]; linarith [Real.neg_one_le_cos t]
  have hf₁_pos : ∀ t, 0 < f₁ t := fun t ↦ by dsimp only [f₁]; linarith [Real.neg_one_le_sin t]
  have hη_pos : 0 < η := by linarith
  have hη_eq_ν : η = nuBound T q p := hη.trans hν.symm
  have hν_lt : nuBound T q p < 1 := by linarith
  obtain ⟨_, hsol, huniq⟩ := existsUnique_periodic_quasispeciesSol_linear_of_eta_eq_nu hT
    hf₀_pos hf₁_pos continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    hη_pos hη_eq_ν hν_lt
  refine ⟨hT, hf₀_pos, continuous_const.add Real.continuous_cos, fun t ↦ by simp [f₀, T],
    hf₁_pos, continuous_const.add Real.continuous_sin, fun t ↦ by simp [f₁, T],
    continuous_const, fun _ ↦ rfl, continuous_const, fun _ ↦ rfl,
    fun t ↦ by dsimp only [τ₀]; linarith [Real.neg_one_le_sin t],
    continuous_const.add Real.continuous_sin, fun t ↦ by simp [τ₀, T],
    fun t ↦ by dsimp only [τ₁]; linarith [Real.neg_one_le_cos t],
    continuous_const.add Real.continuous_cos, fun t ↦ by simp [τ₁, T],
    twoSpeciesMatrix_mem_rowStochastic (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    hη_pos, hη_eq_ν, hν_lt, hsol, fun _ ↦
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> (simp only [hη]; norm_num),
          by simp [Fin.sum_univ_two]⟩, huniq⟩

/-- Counterexample refuting the literal equal-mutation formula `x₀ = x₁ = η` stated in Corollary
`\label{Teoapp1}` (`arXiv:2508.12424v1`, line 457): for `T = 2π`, `f₀ = f₁ = 1`, `τ₀ = τ₁ = 0`,
and `q = p = 1/3`, every standing hypothesis of `\label{Teoapp1}` holds with `0 < η = ν = 1/3 < 1`,
yet the constant pair `(1/3, 1/3)` is neither a solution of `\eqref{App1}` nor in the standard
simplex `Σ₂`. -/
theorem exists_not_linear_quasispeciesSol_const_eta :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun _ ↦ 1
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun _ ↦ 1 / 3
    let p : ℝ → ℝ := fun _ ↦ 1 / 3
    let τ₀ : ℝ → ℝ := fun _ ↦ 0
    let τ₁ : ℝ → ℝ := fun _ ↦ 0
    let η : ℝ := etaBound T q p
    0 < T ∧
      (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, 0 ≤ τ₀ t) ∧ Continuous τ₀ ∧ Function.Periodic τ₀ T ∧
      (∀ t, 0 ≤ τ₁ t) ∧ Continuous τ₁ ∧ Function.Periodic τ₁ T ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      0 < η ∧ η = nuBound T q p ∧ nuBound T q p < 1 ∧
      ¬ IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) id
        ![fun _ ↦ η, fun _ ↦ η] ∧
      (fun i : Fin 2 ↦ (![fun _ : ℝ ↦ η, fun _ ↦ η] i) 0) ∉
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights := by
  intro T f₀ f₁ q p τ₀ τ₁ η
  have hT : 0 < T := by dsimp only [T]; positivity
  have hη : η = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).1
  have hν : nuBound T q p = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).2
  have hsum2 : ∀ g : Fin (1 + 1) → ℝ, (∑ j : Fin (1 + 1), g j) = g 0 + g 1 :=
    fun g ↦ Fin.sum_univ_two g
  refine ⟨hT, fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    continuous_const, fun _ ↦ rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    twoSpeciesMatrix_mem_rowStochastic (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    by linarith, hη.trans hν.symm, by linarith,
    fun hsol ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 := (hsol 0 1).unique (hasDerivAt_const (0 : ℝ) η)
    rw [quasispeciesRhs_apply, outflowPhi_apply, hsum2, hsum2] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_one,
      twoSpeciesMatrix_apply_one_one, id_eq, f₀, f₁, q, p, hη] at h1
    norm_num at h1
  · have hsum := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem).2
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hη] at hsum
    norm_num at hsum

end Papers.arxiv_2508_12424
