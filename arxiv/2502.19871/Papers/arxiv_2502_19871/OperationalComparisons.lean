module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Carmeli, T. Heinosaari, A. Toigo,
   "Postponing the choice: advantage of deferred measurements in quantum information
   processing", arXiv:2502.19871 (v1), https://arxiv.org/abs/2502.19871v1, DOI:
   https://doi.org/10.1088/1367-2630/adf87c. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19871.Definitions
public import Papers.arxiv_2502_19871.JointMetersAndLuders
public import Papers.arxiv_2502_19871.JointCloners
public import Papers.arxiv_2502_19871.JointInstruments
public import Papers.arxiv_2502_19871.MeterChannelBounds
public import Papers.arxiv_2502_19871.CompatibilityRegions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operational Strategy Comparisons (Results 1–4) and Appendix A Rigidity

Formalization of the four operational comparison results (`\label{res:1}`,
negative-noise Result 3 at line 1076, and negative-noise Result 4 at line 1313) together with the
paper-namespace instantiations of Appendix A from Carmeli, Heinosaari, and Toigo,
*Postponing the choice: advantage of deferred measurements in quantum information processing*
(`arXiv:2502.19871v1`).

## Main declarations

- **Appendix A rigidity instantiations**:
  - `eq_const_smul_of_forall_apply_eq_smul`: pointwise scalar linear endomorphisms are global
    scalar multiples.
  - `eq_depolarizingMap_of_forall_adjointMap_ketBraProj`: linear maps preserving uniform noise on
    rank-one projections are depolarizing maps.
  - `clonerMeter_isJointMeter_iff_partialTrace_depolarizing`: universal cloning channels inducing
    approximate joint meters for all sharp meter pairs `(Q, P)` iff both partial traces are
    depolarizing channels.
  - `sequentialMeter_isJointMeter_iff_sum_depolarizing`: sequential instruments implementing `Q_s`
    that yield approximate joint meters for all sharp meters `P` iff `∑ x, J x` is a depolarizing
    channel.
- **Operational Results 1–4**:
  - `result_1_nonneg`: for nonnegative noise `(s, t) ∈ [0, 1]²` and any sharp
    meter `Q`, a universal cloner achieves `(Q_s, P_t)` for all sharp `P` iff a fixed-first-meter
    sequential instrument achieves `(Q_s, P_t)` for all sharp `P`, both matching `CR(I, I)` and
    attained on the upper boundary by `optClonerChannel` / `optJointInstrument`.
  - `result_2_mub_nonneg`: for nonnegative noise `(s, t) ∈ [0, 1]²` and mutually
    unbiased sharp meters `Q, P`, a sequential measurement with fixed first meter `Q` achieves
    `(Q_s, P_t)` iff `(s, t) ∈ CR(Q, P)`, realized on the boundary by `sharpLudersInstrument Q s`,
    which strictly beats universal cloning at the symmetric point.
  - `result_3_overnoisy_failure` (Section 4.1, line 1076): when negative noise parameters
    `(s, t) ∈ [m₁ d, 1] × [m₂ d, 1]` are permitted, Result 1 fails in every dimension `2 ≤ d`:
    for any sharp meter `Q`, there exist `s ∈ [m₂ d, 0)` and `t ∈ (0, 1)` achievable by a
    sequential instrument for `(Q_s, P_t)` across all sharp `P`, yet unattainable by any universal
    cloner.
  - `result_4_mub_overnoisy_validity` (Section 4.2, line 1313): when negative noise parameters
    `(s, t) ∈ [m₁ d, 1]²` are permitted and `Q, P` are mutually unbiased sharp meters, Result 2
    continues to hold: a fixed-first-meter sequential measurement achieves `(Q_s, P_t)` iff
    `(s, t) ∈ ECR(Q, P)`, realized on all extreme branches (`optJointMeter`, `tildeJointMeter`,
    `minusJointMeter`, and the repaired `cornerJointMeter`) by `sharpLudersInstrument`,
    `reflectionLudersInstrument`, and `cornerLudersInstrument`, strictly overcoming universal
    cloning across every dimension `2 ≤ d`.

## Source correspondence

Corresponds to `CHT_postponing_choice.tex`:
- Section 3.1 (`\label{res:1}`, line 846): `result_1_nonneg`.
- Section 3.2 (`\label{res:2}`, line 885): `result_2_mub_nonneg`.
- Section 4.1 (Result at line 1076): `result_3_overnoisy_failure`.
- Section 4.2 (Result at line 1313): `result_4_mub_overnoisy_validity`.
- Appendix A: the four Appendix A declarations above.

## Formalization Notes

See `Papers/arxiv_2502_19871/JointMetersAndLuders.lean` and `README.md#formalization-notes` for
the two source discrepancies whose repaired sequential realizations enter Result 2 (Section 3.2) and
Result 4 (Section 4.2).
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2502_19871

/-! ### 1. Appendix A Rigidity Specializations -/

section AppendixA

/-- **Appendix A Lemma**: any linear endomorphism `T : V →ₗ[𝕜] V` such that
`T v = f(v) • v` for all nonzero `v : V` is a global scalar multiple of the identity. -/
theorem eq_const_smul_of_forall_apply_eq_smul {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (T : V →ₗ[𝕜] V) (hT : ∀ v : V, v ≠ 0 → ∃ c : 𝕜, T v = c • v) :
    ∃ c₀ : 𝕜, ∀ v : V, T v = c₀ • v :=
  LinearMap.eq_const_smul_of_forall_apply_eq_smul T hT

/-- **Appendix A Proposition**: any linear endomorphism `Φ` of
`Matrix n n ℂ` whose Hilbert–Schmidt adjoint maps every rank-one projection `ketBraProj v`
(`‖v‖ = 1`) to `s(v) • ketBraProj v + ((1 - s(v)) / d) • 1` is a depolarizing map
`Matrix.depolarizingMap n s₀` for some fixed `s₀ : ℝ`. -/
theorem eq_depolarizingMap_of_forall_adjointMap_ketBraProj {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΦ : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
      ∃ s : ℝ, Matrix.adjointMap Φ (Matrix.ketBraProj v) =
        (s : ℂ) • Matrix.ketBraProj v +
          (((1 - s) / (Fintype.card n : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) :
    ∃ s₀ : ℝ, Φ = Matrix.depolarizingMap n s₀ :=
  Matrix.eq_depolarizingMap_of_forall_adjointMap_ketBraProj Φ hΦ

/-- **Appendix A Proposition**: for a bipartite quantum channel `Γ`,
`Matrix.clonerMeter Γ Q P` is an approximate joint meter for `(Q, P)` (with noise parameters in
`[0, 1]`) for every pair of sharp meters `Q, P` if and only if both partial-trace marginals of `Γ`
are depolarizing channels with parameters in `[0, 1]`. -/
theorem clonerMeter_isJointMeter_iff_partialTrace_depolarizing {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ}
    (hΓ : Matrix.IsQuantumChannel Γ) :
    (∀ (Q P : n → Matrix n n ℂ), Matrix.IsSharpPOVM Q → Matrix.IsSharpPOVM P →
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        Matrix.IsJointMeter (Matrix.clonerMeter Γ Q P)
          (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ↔
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        Matrix.partialTraceRightLinearMap n n ∘ₗ Γ = Matrix.depolarizingMap n s ∧
        Matrix.partialTraceLeftLinearMap n n ∘ₗ Γ = Matrix.depolarizingMap n t := by
  rw [← Matrix.isQuantumChannel_partialTrace_depolarizing_iff hΓ]
  refine forall₂_congr fun Q P ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists₂_congr fun s t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.isJointMeter_iff, Matrix.clonerMeter_def]

/-- **Appendix A Proposition**: for a sharp meter `Q` and a quantum
instrument `J` implementing `Matrix.uniformNoisyMeter Q s` (`s ∈ [0, 1]`),
`Matrix.sequentialMeter J P` is an approximate joint meter for `(Q, P)` (with second parameter
`t ∈ [0, 1]`) for every sharp meter `P` if and only if `∑ x, J x = Matrix.depolarizingMap n t`
for some `t ∈ [0, 1]`. -/
theorem sequentialMeter_isJointMeter_iff_sum_depolarizing {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] [Nonempty n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)} (hJ : Matrix.IsQuantumInstrument J)
    (hJs : ∀ x, Matrix.adjointMap (J x) 1 = Matrix.uniformNoisyMeter Q s x) :
    (∀ (P : n → Matrix n n ℂ), Matrix.IsSharpPOVM P →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        Matrix.IsJointMeter (Matrix.sequentialMeter J P)
          (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∑ x : X, J x = Matrix.depolarizingMap n t := by
  rw [← Matrix.isQuantumInstrument_sum_depolarizing_iff hQ hs0 hs1 hJ hJs]
  refine forall_congr' fun P ↦ imp_congr_right fun _ ↦ exists_congr fun t ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.isJointMeter_iff, Matrix.sequentialMeter_def]

end AppendixA

/-! ### 2. Operational Comparisons for Nonnegative and Overnoisy Regimes (Results 1–4) -/

section OperationalResults

private lemma adjointMap_depolarizingMap_sharp_comp {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (r : ℝ) :
    (fun x ↦ Matrix.adjointMap (Matrix.depolarizingMap n r) (Q x)) =
      Matrix.uniformNoisyMeter Q r := by
  ext x i j
  rw [Matrix.adjointMap_depolarizingMap, Matrix.uniformNoisyMeter_eq_depolarizingMap_of_sharp hQ]

private lemma isPOVM_clonerMeter_of_isJointMeter {n : Type*} [Fintype n] [DecidableEq n]
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ}
    {Q P : n → Matrix n n ℂ} {M₁ M₂ : n → Matrix n n ℂ}
    (hG : Matrix.IsJointMeter (Matrix.clonerMeter Γ Q P) M₁ M₂) :
    Matrix.IsPOVM (fun xy : n × n ↦ Matrix.adjointMap Γ (Q xy.1 ⊗ₖ P xy.2)) := by
  simpa only [Matrix.clonerMeter_def] using hG.isPOVM

private lemma isPOVM_sequentialMeter_of_isJointMeter {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {P : n → Matrix n n ℂ} {M₁ : X → Matrix n n ℂ} {M₂ : n → Matrix n n ℂ}
    (hG : Matrix.IsJointMeter (Matrix.sequentialMeter J P) M₁ M₂) :
    Matrix.IsPOVM (fun xy : X × n ↦ Matrix.adjointMap (J xy.1) (P xy.2)) := by
  simpa only [Matrix.sequentialMeter_def] using hG.isPOVM

private lemma cloner_universal_iff_mem_channels (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∃ Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ,
      Matrix.IsQuantumChannel Γ ∧
      ∀ (Q P : n → Matrix n n ℂ), Matrix.IsSharpPOVM Q → Matrix.IsSharpPOVM P →
        Matrix.IsJointMeter (Matrix.clonerMeter Γ Q P)
          (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ↔
      (s, t) ∈ compatibilityRegionChannels n := by
  have hnt : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  rw [mem_compatibilityRegionChannels]
  refine ⟨?_, ?_⟩
  · rintro ⟨Γ, hΓ, huniv⟩
    refine ⟨hs0, hs1, ht0, ht1, ?_⟩
    have hpt : Matrix.partialTraceRightLinearMap n n ∘ₗ Γ = Matrix.depolarizingMap n s ∧
        Matrix.partialTraceLeftLinearMap n n ∘ₗ Γ = Matrix.depolarizingMap n t := by
      refine (Matrix.isQuantumChannel_partialTrace_eq_depolarizingMap_iff hΓ s t).mp fun Q P hQ hP ↦
        ?_
      have hG := huniv Q P hQ hP
      exact ⟨isPOVM_clonerMeter_of_isJointMeter hG,
        fun x ↦ by simpa [Matrix.clonerMeter_apply] using hG.sum_fst x,
        fun y ↦ by simpa [Matrix.clonerMeter_apply] using hG.sum_snd y⟩
    exact (Matrix.areCompatibleChannels_iff _ _).mpr
      ⟨Γ, (Matrix.isJointChannel_iff _ _ _).mpr ⟨hΓ, hpt.1, hpt.2⟩⟩
  · rintro ⟨_, _, _, _, hcomp⟩
    obtain ⟨Γ, hΓ⟩ := (Matrix.areCompatibleChannels_iff _ _).mp hcomp
    refine ⟨Γ, hΓ.isQuantumChannel, fun Q P hQ hP ↦ ?_⟩
    have hG := hΓ.isJointMeter_clonerMeter hQ.isPOVM hP.isPOVM
    rwa [adjointMap_depolarizingMap_sharp_comp hQ s,
      adjointMap_depolarizingMap_sharp_comp hP t] at hG

private lemma sequential_universal_iff_mem_meterChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) (Q : X → Matrix n n ℂ)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∃ J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
      Matrix.IsQuantumInstrument J ∧
      (∀ x, Matrix.adjointMap (J x) 1 = Matrix.uniformNoisyMeter Q s x) ∧
      ∀ (P : n → Matrix n n ℂ), Matrix.IsSharpPOVM P →
        Matrix.IsJointMeter (Matrix.sequentialMeter J P)
          (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ↔
      (s, t) ∈ compatibilityRegionMeterChannel Q := by
  have hnt : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  rw [mem_compatibilityRegionMeterChannel]
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJ, hJs, huniv⟩
    refine ⟨hs0, hs1, ht0, ht1, ?_⟩
    have hsum : ∑ x : X, J x = Matrix.depolarizingMap n t := by
      refine (Matrix.isQuantumInstrument_sum_eq_depolarizingMap_iff hJ hJs).mp fun P hP ↦ ?_
      have hG := huniv P hP
      exact ⟨isPOVM_sequentialMeter_of_isJointMeter hG,
        fun x ↦ by simpa [Matrix.sequentialMeter_apply] using hG.sum_fst x,
        fun y ↦ by simpa [Matrix.sequentialMeter_apply] using hG.sum_snd y⟩
    exact (Matrix.isCompatibleMeterChannel_iff _ _).mpr
      ⟨J, (Matrix.isJointInstrument_iff _ _ _).mpr ⟨hJ, hJs, hsum⟩⟩
  · rintro ⟨_, _, _, _, hcomp⟩
    obtain ⟨J, hJ⟩ := (Matrix.isCompatibleMeterChannel_iff _ _).mp hcomp
    refine ⟨J, hJ.isQuantumInstrument, hJ.adjointMap_one, fun P hP ↦ ?_⟩
    have hG := hJ.isJointMeter_sequentialMeter hP.isPOVM
    rwa [adjointMap_depolarizingMap_sharp_comp hP t] at hG

/-- **Result 1**: For nonnegative noise `(s, t) ∈ [0, 1] × [0, 1]` and any
fixed sharp meter `Q`, the optimal universal cloning strategy and the optimal fixed-first-meter
sequential measurement strategy achieve the exact same noise trade-off (`CR(I, I) = CR(Q, I)`,
characterized by `s + t - 1 ≤ (2 / d) * √((1 - s) * (1 - t))`). Moreover, whenever `(s, t)`
attains equality on the upper boundary, the trade-off is explicitly realized by the optimal cloning
channel `optClonerChannel n s` and the cloning-derived sequential instrument
`optJointInstrument Q s`. -/
theorem result_1_nonneg {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((∃ Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ,
        Matrix.IsQuantumChannel Γ ∧
        ∀ (Q' P : n → Matrix n n ℂ), Matrix.IsSharpPOVM Q' → Matrix.IsSharpPOVM P →
          Matrix.IsJointMeter (Matrix.clonerMeter Γ Q' P)
            (Matrix.uniformNoisyMeter Q' s) (Matrix.uniformNoisyMeter P t)) ↔
      (∃ J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
        Matrix.IsQuantumInstrument J ∧
        (∀ x, Matrix.adjointMap (J x) 1 = Matrix.uniformNoisyMeter Q s x) ∧
        ∀ (P : n → Matrix n n ℂ), Matrix.IsSharpPOVM P →
          Matrix.IsJointMeter (Matrix.sequentialMeter J P)
            (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t))) ∧
    ((∃ J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
        Matrix.IsQuantumInstrument J ∧
        (∀ x, Matrix.adjointMap (J x) 1 = Matrix.uniformNoisyMeter Q s x) ∧
        ∀ (P : n → Matrix n n ℂ), Matrix.IsSharpPOVM P →
          Matrix.IsJointMeter (Matrix.sequentialMeter J P)
            (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ↔
      s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t))) ∧
    (s + t - 1 = (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t)) →
      Matrix.IsJointChannel (optClonerChannel n s)
        (Matrix.depolarizingMap n s) (Matrix.depolarizingMap n t) ∧
      Matrix.IsJointInstrument (optJointInstrument Q s)
        (Matrix.uniformNoisyMeter Q s) (Matrix.depolarizingMap n t)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cloner_universal_iff_mem_channels n hcard hs0 hs1 ht0 ht1,
      sequential_universal_iff_mem_meterChannel hcard Q hs0 hs1 ht0 ht1,
      compatibilityRegionChannels_eq_meterChannel hcard hQ]
  · rw [sequential_universal_iff_mem_meterChannel hcard Q hs0 hs1 ht0 ht1,
      mem_compatibilityRegionMeterChannel_iff hcard hQ]
    simp only [hs0, hs1, ht0, ht1, true_and]
  · intro heq
    exact ⟨isJointChannel_optClonerChannel_of_boundary hcard hs0 hs1 ht1 heq,
      isJointInstrument_optJointInstrument_of_boundary hcard hQ hs0 hs1 ht1 heq⟩

/-- **Result 2**: For mutually unbiased sharp meters `Q, P` and nonnegative noise
`(s, t) ∈ [0, 1] × [0, 1]`:
1. The sequential measurement of `sharpLudersInstrument Q s` followed by `P` equals
   `optJointMeter Q P s` (`\eqref{eq:Luders+P}`), realizing a joint meter for `(Q_s, P_t)` whenever
   `(s, t)` attains equality in `\eqref{eq:QP_comp}`.
2. A sequential measurement with fixed first meter `Q` achieves `(Q_s, P_t)` if and only if
   `(s, t) ∈ CR(Q, P)` (`s + t - 1 ≤ (2 / √d) * √((1 - s) * (1 - t))`), matching optimal tailored
   joint measurement of `(Q, P)`.
3. Knowing `Q` in advance strictly overcomes universal cloning (and arbitrary-`P` sequential
   measurement): at the symmetric point `s_* = (√d + 2) / (2 * (√d + 1))`,
   `sharpLudersInstrument Q s_*` followed by `P` is a joint meter for `(Q_{s_*}, P_{s_*})`,
   whereas `(s_*, s_*) ∉ CR(I, I)` and `(s_*, s_*) ∉ CR(Q, I)`. -/
theorem result_2_mub_nonneg {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    (∀ s : ℝ, Matrix.sequentialMeter (sharpLudersInstrument Q s) P = optJointMeter Q P s) ∧
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      s + t - 1 = (2 / Real.sqrt (Fintype.card n)) * Real.sqrt ((1 - s) * (1 - t)) →
      Matrix.IsJointMeter (Matrix.sequentialMeter (sharpLudersInstrument Q s) P)
        (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ∧
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t) ↔
        s + t - 1 ≤ (2 / Real.sqrt (Fintype.card n)) * Real.sqrt ((1 - s) * (1 - t)))) ∧
    (let s := symmNoiseParam 1 (Fintype.card n);
      Matrix.IsJointMeter (Matrix.sequentialMeter (sharpLudersInstrument Q s) P)
        (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P s) ∧
      (s, s) ∉ compatibilityRegionChannels n ∧
      (s, s) ∉ compatibilityRegionMeterChannel Q) := by
  refine ⟨fun s ↦ sequentialMeter_sharpLudersInstrument hQ P s,
    fun hs0 hs1 _ ht1 heq ↦ ?_,
    fun hs0 hs1 ht0 ht1 ↦ thm_QP_II_a hcard hQ hP hMUB hs0 hs1 ht0 ht1, ?_⟩
  · rw [sequentialMeter_sharpLudersInstrument hQ P]
    exact isJointMeter_optJointMeter_of_qp_eq hcard hQ hP hMUB hs0 hs1 ht1 heq
  · intro s
    obtain ⟨hs0, hs1⟩ := symmNoiseParam_mem_Icc 1 (Fintype.card n)
    have hj : Matrix.IsJointMeter (Matrix.sequentialMeter (sharpLudersInstrument Q s) P)
        (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P s) := by
      rw [sequentialMeter_sharpLudersInstrument hQ P]
      exact isJointMeter_optJointMeter_symm hcard hQ hP hMUB
    have hnot_mc : (s, s) ∉ compatibilityRegionMeterChannel Q := by
      intro hmem
      have hineq := ((mem_compatibilityRegionMeterChannel_iff hcard hQ s s).mp hmem).2.2.2.2
      have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
      have hd_pos : (0 : ℝ) < Fintype.card n := by linarith
      let rd : ℝ := Real.sqrt (Fintype.card n)
      have hsd_gt1 : 1 < rd := Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < Fintype.card n)
      have hsd1 : rd + 1 ≠ 0 := by positivity
      have hs_def : s = (rd + 2) / (2 * (rd + 1)) := by
        simp only [s, symmNoiseParam_def, pow_one, rd]
      have h2s : s + s - 1 = 1 / (rd + 1) := by rw [hs_def]; field_simp [hsd1]; ring
      have h1s : 1 - s = rd / (2 * (rd + 1)) := by rw [hs_def]; field_simp [hsd1]; ring
      rw [h2s, Real.sqrt_mul_self (sub_nonneg.mpr hs1), h1s] at hineq
      have hsq : rd ^ 2 = Fintype.card n := Real.sq_sqrt hd_pos.le
      have hRHS : (2 / (Fintype.card n : ℝ)) * (rd / (2 * (rd + 1))) = 1 / (rd * (rd + 1)) := by
        rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        linear_combination 2 * (rd + 1) * hsq
      rw [hRHS] at hineq
      have hlt : 1 / (rd * (rd + 1)) < 1 / (rd + 1) :=
        div_lt_div_of_pos_left one_pos (by positivity) (by nlinarith)
      linarith
    have hnot_ch : (s, s) ∉ compatibilityRegionChannels n := by
      rw [compatibilityRegionChannels_eq_meterChannel hcard hQ]
      exact hnot_mc
    exact ⟨hj, hnot_ch, hnot_mc⟩

/-- **Result 3** (Section 4.1, line 1076): When negative noise parameters `(s, t) ∈ [m₁ d, 1] ×
[m₂ d, 1]` are allowed, Result 1 fails in every dimension `2 ≤ d`. Specifically, for any sharp
meter `Q`, the pair `(s, t) = (m₂ d, 1 - 1 / d^2)` (with `s ∈ [m₂ d, 0)` and `t ∈ (0, 1)`) lies
in `ECR(Q, I) \ ECR(I, I)`: there exists a sequential quantum instrument `J` implementing `Q_s`
whose post-measurement output realizes `P_t` for every sharp meter `P`, whereas no universal
cloning channel `Γ` can realize `(Q'_s, P_t)` for all sharp meters `Q', P`. -/
theorem result_3_overnoisy_failure {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) :
    ∃ s t : ℝ, m₂ (Fintype.card n) ≤ s ∧ s < 0 ∧ 0 < t ∧ t < 1 ∧
      (s, t) ∈ extCompatibilityRegionMeterChannel Q ∧
      (s, t) ∉ extCompatibilityRegionChannels n ∧
      (∃ J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
        Matrix.IsQuantumInstrument J ∧
        (∀ x, Matrix.adjointMap (J x) 1 = Matrix.uniformNoisyMeter Q s x) ∧
        ∀ (P : n → Matrix n n ℂ), Matrix.IsSharpPOVM P →
          Matrix.IsJointMeter (Matrix.sequentialMeter J P)
            (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ∧
      (∀ Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ,
        Matrix.IsQuantumChannel Γ →
        ¬ ∀ (Q' P : n → Matrix n n ℂ), Matrix.IsSharpPOVM Q' → Matrix.IsSharpPOVM P →
          Matrix.IsJointMeter (Matrix.clonerMeter Γ Q' P)
            (Matrix.uniformNoisyMeter Q' s) (Matrix.uniformNoisyMeter P t)) := by
  let d : ℕ := Fintype.card n
  let D : ℝ := (d : ℝ) ^ 2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hcard
  have hD4 : 4 ≤ D := by dsimp only [D]; nlinarith
  have hD1 : 0 < D - 1 := by linarith
  have hD0 : 0 < D := by linarith
  let s : ℝ := m₂ d
  let t : ℝ := 1 - 1 / D
  have hs_lt0 : s < 0 := m₂_lt_zero hcard
  have ht_pos : 0 < t := by dsimp only [t]; rw [sub_pos, div_lt_one hD0]; linarith
  have ht_lt1 : t < 1 := sub_lt_self 1 (by positivity)
  have hmem_mc : (s, t) ∈ extCompatibilityRegionMeterChannel Q := by
    rw [mem_extCompatibilityRegionMeterChannel_iff hcard hQ]
    refine ⟨m₁_le_m₂ hcard, hs_lt0.le.trans zero_le_one,
      (m₂_lt_zero hcard).le.trans ht_pos.le, ht_lt1.le, ?_,
      hs_lt0.le.trans (sMax_nonneg hcard ((m₂_lt_zero hcard).le.trans ht_pos.le) ht_lt1.le)⟩
    have hth : tThresh d t = t := by
      rcases Nat.eq_or_lt_of_le hcard with hd_eq | _
      · have hd2_nat : d = 2 := hd_eq.symm; rw [hd2_nat, tThresh_of_two]
      · apply tThresh_of_ge
        have hhalf : ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
        have ht_half : 1 / 2 ≤ t := by
          dsimp only [t]
          have : 1 / D ≤ 1 / 2 := (div_le_div_iff₀ hD0 (by norm_num)).mpr (by linarith)
          linarith
        exact hhalf.trans ht_half
    have hrad_eq : (1 - D) * t ^ 2 + (D - 2) * t + 1 = (D ^ 2 - D + 1) / D ^ 2 := by
      dsimp only [t]; field_simp [hD0.ne']; ring
    have hrad_ge : (D - 1) / D ≤ Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1) := by
      rw [hrad_eq]; refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_div_iff₀ (pow_pos hD0 2) (pow_pos hD0 2)]
      nlinarith [sq_pos_of_pos hD0]
    have hge_fac : D / (2 * (D - 1)) ≤ 1 - t +
        Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1) := by
      have h1 : 1 - t + Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1) ≥ 1 := by
        have hadd : (1 / D) + (D - 1) / D = 1 := by field_simp [hD0.ne']; ring
        dsimp only [t]; linarith
      have hle1 : D / (2 * (D - 1)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    rw [sMin_def, hth]
    change -(2 / D) * (1 - t + Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1)) ≤ s
    have hm_eq : s = -(2 / D) * (D / (2 * (D - 1))) := by
      dsimp only [s, D]; rw [m₂_def]; field_simp [hD0.ne', hD1.ne']
    rw [hm_eq]
    exact mul_le_mul_of_nonpos_left hge_fac (neg_nonpos.mpr (by positivity))
  have hnot_ch : (s, t) ∉ extCompatibilityRegionChannels n := by
    intro hmem
    have hineq := ((mem_extCompatibilityRegionChannels_iff n hcard s t).mp hmem).2.2.2.2
    have hs_lt_t : s ≤ t := hs_lt0.le.trans ht_pos.le
    rw [min_eq_left hs_lt_t] at hineq
    have hmD : s = -(1 / (D - 1)) := by dsimp only [s, D]; rw [m₂_def]
    have hrad_zero : s ^ 2 * (1 - D) + s * (D - 2) + 1 = 0 := by
      rw [hmD]; field_simp [hD1.ne']; ring
    change s + t - 1 ≤
        (2 / D) * (s - 1 + Real.sqrt (s ^ 2 * (1 - D) + s * (D - 2) + 1)) at hineq
    rw [hrad_zero, Real.sqrt_zero, add_zero] at hineq
    have hRHS : (2 / D) * (s - 1) = -(2 / (D - 1)) := by
      rw [hmD]; field_simp [hD0.ne', hD1.ne']; ring
    have hLHS : s + t - 1 = -(1 / (D - 1)) - 1 / D := by rw [hmD]; dsimp only [t]; ring
    rw [hRHS, hLHS] at hineq
    have hlt : 1 / D < 1 / (D - 1) := div_lt_div_of_pos_left one_pos hD1 (by linarith)
    have hle : 1 / (D - 1) ≤ 1 / D := by
      linarith [show -(2 / (D - 1)) = -2 * (1 / (D - 1)) by ring]
    linarith
  refine ⟨s, t, le_rfl, hs_lt0, ht_pos, ht_lt1, hmem_mc, hnot_ch, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hcomp⟩ := (mem_extCompatibilityRegionMeterChannel Q s t).mp hmem_mc
    obtain ⟨J, hJ⟩ := (Matrix.isCompatibleMeterChannel_iff _ _).mp hcomp
    refine ⟨J, hJ.isQuantumInstrument, hJ.adjointMap_one, fun P hP ↦ ?_⟩
    have hG := hJ.isJointMeter_sequentialMeter hP.isPOVM
    rwa [adjointMap_depolarizingMap_sharp_comp hP t] at hG
  · intro Γ hΓ huniv
    have hnt : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    have hpt := (Matrix.isQuantumChannel_partialTrace_eq_depolarizingMap_iff hΓ s t).mp
      fun Q' P hQ' hP ↦
        let hG := huniv Q' P hQ' hP
        ⟨isPOVM_clonerMeter_of_isJointMeter hG,
          fun x ↦ by simpa [Matrix.clonerMeter_apply] using hG.sum_fst x,
          fun y ↦ by simpa [Matrix.clonerMeter_apply] using hG.sum_snd y⟩
    exact hnot_ch ((mem_extCompatibilityRegionChannels n s t).mpr
      ⟨le_rfl, hs_lt0.le.trans zero_le_one, (m₂_lt_zero hcard).le.trans ht_pos.le, ht_lt1.le,
        (Matrix.areCompatibleChannels_iff _ _).mpr
          ⟨Γ, (Matrix.isJointChannel_iff _ _ _).mpr ⟨hΓ, hpt.1, hpt.2⟩⟩⟩)

/-- **Result 4** (Section 4.2, line 1313): Result 2 remains valid when negative noise parameters
`(s, t) ∈ [m₁ d, 1] × [m₁ d, 1]` are allowed:
1. For mutually unbiased sharp meters `Q, P`, `(Q_s, P_t)` are compatible iff `(s, t) ∈ ECR(Q, P)`
   (`thm_QP_II_neg_a`).
2. Every extreme point of `ECR(Q, P)` is realized by a sequential measurement whose first stage
   implements `Q_s` and whose second stage measures `P` directly:
   - for `s ∈ [m₁ d, 1]` and `t = 1 - a_1(s)^2`, `sharpLudersInstrument Q s` followed by `P`
     realizes `optJointMeter Q P s` (`(Q_s, P_t)`);
   - for `s ∈ [0, 1]` and `t ∈ [m₁ d, 0]` saturating `\eqref{eq:QP_comp_neg_2}`,
     `reflectionLudersInstrument Q s` followed by `P` realizes `tildeJointMeter Q P t`
     (`(Q_s, P_t)`);
   - in qubit dimension `d = 2` for `s ∈ [-1, 1]`, `reflectionLudersInstrument Q s` followed by
     `P` realizes `minusJointMeter Q P s` (`(Q_s, P_{-(1 - a_1(s)^2)})`);
   - in higher dimensions `d ≥ 3` at the reverse corner `(m₁ d, m₁ d)`, the repaired
     `cornerLudersInstrument Q` followed by `P` realizes `cornerJointMeter Q P`
     (`(Q_{m₁ d}, P_{m₁ d})`).
3. Sequential measurement strictly outperforms universal cloning across every dimension `2 ≤ d`
   (`ECR(I, I) ⊂ ECR(Q, I) ⊂ ECR(Q, P)`). -/
theorem result_4_mub_overnoisy_validity {X Y n : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    (∀ {s t : ℝ}, m₁ (Fintype.card n) ≤ s → s ≤ 1 → m₁ (Fintype.card n) ≤ t → t ≤ 1 →
      (Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t) ↔
        (Fintype.card n = 2 ∧ s ^ 2 + t ^ 2 ≤ 1) ∨
        (3 ≤ Fintype.card n ∧ s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * (min s t - 1 +
          Real.sqrt ((min s t) ^ 2 * (1 - (Fintype.card n : ℝ)) +
            min s t * ((Fintype.card n : ℝ) - 2) + 1))))) ∧
    (∀ {s : ℝ}, m₁ (Fintype.card n) ≤ s → s ≤ 1 →
      Matrix.IsJointInstrument (sharpLudersInstrument Q s)
        (Matrix.uniformNoisyMeter Q s)
        (biasedDepolarizingChannel Q (1 - paramA 1 (Fintype.card n) s ^ 2)) ∧
      Matrix.IsJointMeter (Matrix.sequentialMeter (sharpLudersInstrument Q s) P)
        (Matrix.uniformNoisyMeter Q s)
        (Matrix.uniformNoisyMeter P (1 - paramA 1 (Fintype.card n) s ^ 2))) ∧
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ 1 → m₁ (Fintype.card n) ≤ t → t ≤ 0 →
      s + t - 1 = (2 / (Fintype.card n : ℝ)) * (t - 1 + Real.sqrt
        (t ^ 2 * (1 - (Fintype.card n : ℝ)) + t * ((Fintype.card n : ℝ) - 2) + 1)) →
      Matrix.IsQuantumInstrument (reflectionLudersInstrument Q s) ∧
      (∀ x, Matrix.adjointMap (reflectionLudersInstrument Q s x) 1 =
        Matrix.uniformNoisyMeter Q s x) ∧
      Matrix.sequentialMeter (reflectionLudersInstrument Q s) P = tildeJointMeter Q P t ∧
      Matrix.IsJointMeter (Matrix.sequentialMeter (reflectionLudersInstrument Q s) P)
        (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t)) ∧
    (Fintype.card n = 2 → ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
      Matrix.sequentialMeter (reflectionLudersInstrument Q s) P = minusJointMeter Q P s ∧
      Matrix.IsJointMeter (Matrix.sequentialMeter (reflectionLudersInstrument Q s) P)
        (Matrix.uniformNoisyMeter Q s)
        (Matrix.uniformNoisyMeter P (-(1 - paramA 1 2 s ^ 2)))) ∧
    (3 ≤ Fintype.card n →
      Matrix.IsQuantumInstrument (cornerLudersInstrument Q) ∧
      (∀ x, Matrix.adjointMap (cornerLudersInstrument Q x) 1 =
        Matrix.uniformNoisyMeter Q (m₁ (Fintype.card n)) x) ∧
      Matrix.sequentialMeter (cornerLudersInstrument Q) P = cornerJointMeter Q P ∧
      Matrix.IsJointMeter (Matrix.sequentialMeter (cornerLudersInstrument Q) P)
        (Matrix.uniformNoisyMeter Q (m₁ (Fintype.card n)))
        (Matrix.uniformNoisyMeter P (m₁ (Fintype.card n)))) ∧
    (extCompatibilityRegionChannels n ⊂ extCompatibilityRegionMeterChannel Q ∧
      extCompatibilityRegionMeterChannel Q ⊂ extCompatibilityRegionMeters Q P) := by
  refine ⟨fun {_ _} hms hs1 hmt ht1 ↦ thm_QP_II_neg_a hcard hQ hP hMUB hms hs1 hmt ht1,
    fun {s} hms hs1 ↦ ?_, fun {s t} hs0 hs1 hmt ht0 heq ↦ ?_,
    fun hd2 {s} hs1 hs2 ↦ ?_, fun hd3 ↦ ?_,
    ⟨extCompatibilityRegionChannels_ssubset_meterChannel hcard hQ,
      extCompatibilityRegionMeterChannel_ssubset_meters hcard hQ hP hMUB⟩⟩
  · refine ⟨(Matrix.isJointInstrument_iff _ _ _).mpr
        ⟨isQuantumInstrument_sharpLudersInstrument hcard hQ hms hs1,
          adjointMap_sharpLudersInstrument_one hcard hQ hms hs1,
          sum_sharpLudersInstrument hcard hQ hms hs1⟩, ?_⟩
    rw [sequentialMeter_sharpLudersInstrument hQ P]
    exact isJointMeter_optJointMeter hcard hQ hP hMUB hms hs1
  · have hms : m₁ (Fintype.card n) ≤ s := (m₁_lt_zero hcard).le.trans hs0
    have hseq := sequentialMeter_reflectionLudersInstrument_eq_tildeJointMeter hcard hQ hP hMUB
      hs0 hs1 hmt ht0 heq
    refine ⟨isQuantumInstrument_reflectionLudersInstrument hcard hQ hms hs1,
      adjointMap_reflectionLudersInstrument_one hcard hQ hms hs1, hseq, ?_⟩
    rw [hseq]
    have hts : t ≤ s := ht0.trans hs0
    have hm_t : -(1 / (((Fintype.card n : ℝ) ^ 1) - 1)) ≤ t := by simpa [m₁_def, pow_one] using hmt
    have hm_s : -(1 / (((Fintype.card n : ℝ) ^ 1) - 1)) ≤ s := hm_t.trans hts
    have heq_min : s + t - 1 = (2 / (Fintype.card n : ℝ) ^ 1) * (min s t - 1 + Real.sqrt
        ((min s t) ^ 2 * (1 - (Fintype.card n : ℝ) ^ 1) +
          min s t * ((Fintype.card n : ℝ) ^ 1 - 2) + 1)) := by
      simpa [min_eq_right hts, pow_one] using heq
    have habs := (abs_paramA_min_eq_paramB_max_iff (by decide : 1 ≤ 1) hcard hm_s hs1 hm_t
      (ht0.trans zero_le_one)).mpr heq_min
    rw [min_eq_right hts, max_eq_left hts] at habs
    have hat_le : paramA 1 (Fintype.card n) t ≤ 0 := by
      by_contra hpos; push Not at hpos
      have ht_ge : 0 ≤ t := (paramA_nonneg_iff (by decide : 1 ≤ 1) hcard hm_t
        (ht0.trans zero_le_one)).mp hpos.le
      rw [le_antisymm ht0 ht_ge, paramA_def, pow_one] at hpos; simp at hpos
    have hneg_eq : -paramA 1 (Fintype.card n) t = paramB s := by rwa [abs_of_nonpos hat_le] at habs
    have hs_eq : 1 - paramA 1 (Fintype.card n) t ^ 2 = s := by
      have hsq : paramA 1 (Fintype.card n) t ^ 2 = paramB s ^ 2 := by rw [← hneg_eq]; ring
      rw [hsq, one_sub_paramB_sq hs1]
    simpa [hs_eq] using isJointMeter_tildeJointMeter hcard hQ hP hMUB hmt (ht0.trans zero_le_one)
  · have hseq := sequentialMeter_reflectionLudersInstrument_eq_minusJointMeter hd2 hQ hP hMUB s
    exact ⟨hseq, by simpa [hseq] using isJointMeter_minusJointMeter hd2 hQ hP hMUB hs1 hs2⟩
  · have hseq := sequentialMeter_cornerLudersInstrument hd3 hQ hP hMUB
    exact ⟨isQuantumInstrument_cornerLudersInstrument hd3 hQ,
      adjointMap_cornerLudersInstrument_one hd3 hQ, hseq,
      by simpa [hseq] using isJointMeter_cornerJointMeter hd3 hQ hP hMUB⟩

end OperationalResults

end Papers.arxiv_2502_19871
