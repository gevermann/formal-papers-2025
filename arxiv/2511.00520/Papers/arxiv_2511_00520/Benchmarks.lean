module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hòa T. Bùi and Alberto De Marchi, "Cutting plane methods with gradient-based heuristics",
arXiv:2511.00520 (v1), https://arxiv.org/abs/2511.00520v1. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_00520.HybridCPM

/-!
# Benchmark Formulations, Residue Profiles, Regularization, and Overlap (`arXiv:2511.00520v1`)

Formalization of Section 4 (setup, metrics, MDP/CBQP, Lima–Grossmann regularization) and
Appendix C of Hòa T. Bùi and Alberto De Marchi, *Cutting plane methods with gradient-based
heuristics* (`main.tex`, `arXiv:2511.00520v1`):

- **Section 4 benchmark parameters and quality-ratio-only Algorithm 3 (`lines 415–420`)**:
  `section4Eps`, `section4Tau0` (`τ₀ = ∞`), `section4KappaG`, `section4KappaTau`,
  `section4PGMAlpha`, `section4PGMBeta`, `section4PGMGamma0`, `section4_tau0_saturation`,
  together with `IsPGMQualityInnerFirstStop`, `IsPGMQualityFiniteSeq`, and
  `forall_selector_pgm_qualityRatio_finite_exact_termination` proving exact finite termination
  when backtracking checks only `\eqref{eq:PGqualityratio}`.
- **Metrics and residue profiles (Section 4.1, lines 443–468)**: `residueValue`,
  `residueProfile` (`R_{s,p}(t) = (f_{s,p}(t) - f_p^*) / (f_p^0 - f_p^*)`), normalization
  `R_{s,p}(0) = 1`, range `[0, 1]`, antitonicity, nonnegative asymptotic limit, Algorithm 2 upper
  bound trace `hybridUBTrace`, cumulative `residueDistribution`, and solver dominance.
- **Maximum diversity / cardinality-constrained BQP (`\eqref{eq:cbqp}`, Section 4.2)**:
  `cardUnitBoxPolyhedron`, `cardBinarySet = discreteFeasibleSet`, initial feasible guess
  `firstOnesVec` (first `m` entries equal to `1`), symmetric quadratic objective `quadFormObj`,
  gradient formula, convexity under `Q.PosSemidef`, and attainment on `cardBinarySet n m`.
- **Convexifying cut regularization (Section 4.3, lines 506–512)**: `quadFormReg Q ρ`, exact
  equality `quadFormReg Q ρ x = quadFormObj Q x` on `{0, 1}ⁿ`, diagonal-dominance sufficient
  condition for `(Q + ρ • 1).PosSemidef` and global convexity (`convexOn_quadFormReg_of_row_dom`),
  plus a concrete `Fin 3` indefinite CBQP regularized Algorithm 2 + Algorithm 3 witness.
- **Appendix C LB-cut non-trigger overlap (`lines 638–640`)**: equivalence between
  `pgmLBConfig` / `pgmConfig` and between `pgmTauLBConfig` / `pgmTauConfig` whenever
  `\eqref{eq:LB_cuts_descent}` (`ShouldAddLBCut`) never holds along a trace.

## Main declarations

- `Papers.arxiv_2511_00520.IsPGMQualityInnerFirstStop`,
  `Papers.arxiv_2511_00520.IsPGMQualityFiniteSeq`,
  `Papers.arxiv_2511_00520.forall_selector_pgm_qualityRatio_finite_exact_termination`.
- `Papers.arxiv_2511_00520.residueValue`, `Papers.arxiv_2511_00520.residueProfile`,
  `Papers.arxiv_2511_00520.hybridUBTrace`, `Papers.arxiv_2511_00520.residueDistribution`,
  `Papers.arxiv_2511_00520.hybridUBTrace_residue_bounds`.
- `Papers.arxiv_2511_00520.cardUnitBoxPolyhedron`, `Papers.arxiv_2511_00520.cardBinarySet`,
  `Papers.arxiv_2511_00520.firstOnesVec`, `Papers.arxiv_2511_00520.quadFormObj`,
  `Papers.arxiv_2511_00520.hasGradientAt_quadFormObj`,
  `Papers.arxiv_2511_00520.convexOn_quadFormObj`,
  `Papers.arxiv_2511_00520.exists_isMinOn_cbqp`.
- `Papers.arxiv_2511_00520.quadFormReg`,
  `Papers.arxiv_2511_00520.quadFormReg_eq_quadFormObj_of_mem_binarySet`,
  `Papers.arxiv_2511_00520.posSemidef_add_smul_one_of_row_dom`,
  `Papers.arxiv_2511_00520.convexOn_quadFormReg_of_row_dom`,
  `Papers.arxiv_2511_00520.exists_cbqp_regularized_hybridCPM_pgm_witness`.
- `Papers.arxiv_2511_00520.isHybridCPMStepWith_pgmLB_iff_pgm_of_not_shouldAddLBCut`,
  `Papers.arxiv_2511_00520.isHybridCPMFiniteSeq_pgmLB_of_not_shouldAddLBCut`,
  `Papers.arxiv_2511_00520.isHybridCPMFiniteSeq_pgmTauLB_of_not_shouldAddLBCut`.

## Source correspondence

- `main.tex` (Section 4 lines 416–420, Section 4.1, Section 4.2
  `\label{eq:cbqp}`, Section 4.3, Appendix C `\label{sec:additional_num_results}` lines 638–640).

## Formalization Notes

- None in Section 4 or Appendix C.
-/

@[expose] public section

open Set Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00520

/-! ### Section 4 parameters and quality-ratio-only Algorithm 3 (`lines 416–420`) -/

section Section4PGMSetup

/-- Benchmark outer optimality gap tolerance `ε = 10⁻⁹`. -/
noncomputable def section4Eps : ℝ := (1 : ℝ) / 10 ^ 9

/-- Benchmark initial offset `τ₀ = ∞` (`⊤` in `WithTop ℝ`, `main.tex` line 417). -/
def section4Tau0 : WithTop ℝ := ⊤

lemma section4Tau0_def : section4Tau0 = ⊤ := rfl

/-- Benchmark offset gap saturation factor `κ_g = 0.1`. -/
noncomputable def section4KappaG : ℝ := 1 / 10

/-- Benchmark offset backtracking factor `κ_τ = 0.5`. -/
noncomputable def section4KappaTau : ℝ := 1 / 2

/-- Benchmark PGM quality-ratio factor `α = 10⁻³`. -/
noncomputable def section4PGMAlpha : ℝ := 1 / 1000

/-- Benchmark PGM stepsize backtracking factor `β = 1/2`. -/
noncomputable def section4PGMBeta : ℝ := 1 / 2

/-- Benchmark PGM initial stepsize `γ₀ = 1`. -/
def section4PGMGamma0 : ℝ := 1

/-- Parameter validity checks (`ε > 0`, `κ_g ∈ (0, 1]`, `κ_τ, α, β ∈ (0, 1)`, `γ₀ > 0`) for the
benchmark solver constants. -/
theorem section4_params_valid :
    0 < section4Eps ∧ section4KappaG ∈ Set.Ioc (0 : ℝ) 1 ∧
      section4KappaTau ∈ Set.Ioo (0 : ℝ) 1 ∧ section4PGMAlpha ∈ Set.Ioo (0 : ℝ) 1 ∧
      section4PGMBeta ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < section4PGMGamma0 := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [section4Eps, section4KappaG, section4KappaTau, section4PGMAlpha,
      section4PGMBeta, section4PGMGamma0] <;> norm_num

/-- **Initial offset `τ₀ = ∞` saturation (`main.tex` lines 214, 417)**: saturating
`section4Tau0 = ⊤` against `κ_g * (UB₀ - LB₀)` immediately yields the finite positive real offset
`section4KappaG * gap` whenever `0 < gap`. -/
theorem section4_tau0_saturation {gap : ℝ} (hgap : 0 < gap) :
    min section4Tau0 ((section4KappaG * gap : ℝ) : WithTop ℝ) =
      ((section4KappaG * gap : ℝ) : WithTop ℝ) ∧ 0 < section4KappaG * gap := by
  refine ⟨min_eq_right le_top, mul_pos ?_ hgap⟩
  simp only [section4KappaG]
  norm_num

section QualityRatioPGM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inner backtracking stopping condition checking only `xNext = xPrev` or
`SatisfiesPGQualityRatio`. -/
def IsPGMQualityInnerFirstStop (A : Set E) (f : E → ℝ) (α β γPrev : ℝ) (xPrev xNext : E)
    (k : ℕ) : Prop :=
  xNext ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β k • gradient f xPrev) ∧
    (xNext = xPrev ∨ SatisfiesPGQualityRatio f α xPrev xNext) ∧
    ∀ i < k, ∃ y ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β i • gradient f xPrev),
      y ≠ xPrev ∧ ¬ SatisfiesPGQualityRatio f α xPrev y

lemma isPGMQualityInnerFirstStop_def (A : Set E) (f : E → ℝ) (α β γPrev : ℝ) (xPrev xNext : E)
    (k : ℕ) :
    IsPGMQualityInnerFirstStop A f α β γPrev xPrev xNext k =
      (xNext ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β k • gradient f xPrev) ∧
        (xNext = xPrev ∨ SatisfiesPGQualityRatio f α xPrev xNext) ∧
        ∀ i < k, ∃ y ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β i • gradient f xPrev),
          y ≠ xPrev ∧ ¬ SatisfiesPGQualityRatio f α xPrev y) := rfl

@[simp, grind =]
lemma isPGMQualityInnerFirstStop_iff {A : Set E} {f : E → ℝ} {α β γPrev : ℝ} {xPrev xNext : E}
    {k : ℕ} :
    IsPGMQualityInnerFirstStop A f α β γPrev xPrev xNext k ↔
      xNext ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β k • gradient f xPrev) ∧
        (xNext = xPrev ∨ SatisfiesPGQualityRatio f α xPrev xNext) ∧
        ∀ i < k, ∃ y ∈ metricProjSet A (xPrev - pgmTrialStep γPrev β i • gradient f xPrev),
          y ≠ xPrev ∧ ¬ SatisfiesPGQualityRatio f α xPrev y := Iff.rfl

/-- Feasibility of the iterate selected by `IsPGMQualityInnerFirstStop`. -/
theorem IsPGMQualityInnerFirstStop.mem_next {A : Set E} {f : E → ℝ} {α β γPrev : ℝ}
    {xPrev xNext : E} {k : ℕ} (h : IsPGMQualityInnerFirstStop A f α β γPrev xPrev xNext k) :
    xNext ∈ A :=
  h.1.1

/-- A moving iterate (`xNext ≠ xPrev`) selected by `IsPGMQualityInnerFirstStop` strictly decreases
`f`. -/
theorem IsPGMQualityInnerFirstStop.lt_of_ne {A : Set E} {f : E → ℝ} {α β γPrev : ℝ}
    {xPrev xNext : E} {k : ℕ} (hx : xPrev ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γPrev)
    (h : IsPGMQualityInnerFirstStop A f α β γPrev xPrev xNext k) (hne : xNext ≠ xPrev) :
    f xNext < f xPrev := by
  have hq : SatisfiesPGQualityRatio f α xPrev xNext := h.2.1.elim (fun heq ↦ absurd heq hne) id
  exact lt_of_mem_metricProjSet_of_ne_of_suffDecrease hx hα (pgmTrialStep_pos hγ hβ k) h.1 hne
    (Or.inr hq)

/-- Repeating `xPrev` in `IsPGMQualityInnerFirstStop` certifies PGM-criticality of `xPrev`. -/
theorem IsPGMQualityInnerFirstStop.isPGMCritical_of_eq {A : Set E} {f : E → ℝ} {α β γPrev : ℝ}
    {xPrev : E} {k : ℕ} (hβ : 0 < β) (hγ : 0 < γPrev)
    (h : IsPGMQualityInnerFirstStop A f α β γPrev xPrev xPrev k) :
    IsPGMCritical A f xPrev :=
  ⟨pgmTrialStep γPrev β k, pgmTrialStep_pos hγ hβ k, h.1⟩

/-- Finite outer execution trace of the projected gradient method using only
`SatisfiesPGQualityRatio`. -/
def IsPGMQualityFiniteSeq (A : Set E) (f : E → ℝ) (α β γ₀ : ℝ) (x₀ : E) (x : ℕ → E)
    (γ : ℕ → ℝ) (J : ℕ) : Prop :=
  x 0 = x₀ ∧ γ 0 = γ₀ ∧
    (∀ j < J, ∃ k : ℕ,
      IsPGMQualityInnerFirstStop A f α β (γ j) (x j) (x (j + 1)) k ∧
      γ (j + 1) = pgmTrialStep (γ j) β k ∧
      x (j + 1) ≠ x j) ∧
    ∃ k : ℕ, IsPGMQualityInnerFirstStop A f α β (γ J) (x J) (x J) k

lemma isPGMQualityFiniteSeq_def (A : Set E) (f : E → ℝ) (α β γ₀ : ℝ) (x₀ : E) (x : ℕ → E)
    (γ : ℕ → ℝ) (J : ℕ) :
    IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J =
      (x 0 = x₀ ∧ γ 0 = γ₀ ∧
        (∀ j < J, ∃ k : ℕ,
          IsPGMQualityInnerFirstStop A f α β (γ j) (x j) (x (j + 1)) k ∧
          γ (j + 1) = pgmTrialStep (γ j) β k ∧
          x (j + 1) ≠ x j) ∧
        ∃ k : ℕ, IsPGMQualityInnerFirstStop A f α β (γ J) (x J) (x J) k) := rfl

@[simp, grind =]
lemma isPGMQualityFiniteSeq_iff {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E} {x : ℕ → E}
    {γ : ℕ → ℝ} {J : ℕ} :
    IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J ↔
      x 0 = x₀ ∧ γ 0 = γ₀ ∧
        (∀ j < J, ∃ k : ℕ,
          IsPGMQualityInnerFirstStop A f α β (γ j) (x j) (x (j + 1)) k ∧
          γ (j + 1) = pgmTrialStep (γ j) β k ∧
          x (j + 1) ≠ x j) ∧
        ∃ k : ℕ, IsPGMQualityInnerFirstStop A f α β (γ J) (x J) (x J) k := Iff.rfl

/-- Feasibility of all iterates `x j` (`j ≤ J`) along `IsPGMQualityFiniteSeq`. -/
theorem IsPGMQualityFiniteSeq.mem_of_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A)
    (hseq : IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J) :
    ∀ j ≤ J, x j ∈ A := by
  intro j hj
  induction j with
  | zero => rwa [hseq.1]
  | succ j _ =>
    rcases hseq.2.2.1 j (Nat.lt_of_succ_le hj) with ⟨_, hstop, _, _⟩
    exact hstop.mem_next

/-- Positivity of all accepted stepsizes `γ j` (`j ≤ J`) along `IsPGMQualityFiniteSeq`. -/
theorem IsPGMQualityFiniteSeq.pos_step_of_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J) :
    ∀ j ≤ J, 0 < γ j := by
  intro j hj
  induction j with
  | zero => rwa [hseq.2.1]
  | succ j ih =>
    have hj_lt : j < J := Nat.lt_of_succ_le hj
    rcases hseq.2.2.1 j hj_lt with ⟨_, _, hstep, _⟩
    rw [hstep]
    exact pgmTrialStep_pos (ih hj_lt.le) hβ _

/-- Strict objective decrease `f (x (j + 1)) < f (x j)` for `j < J` along
`IsPGMQualityFiniteSeq`. -/
theorem IsPGMQualityFiniteSeq.strict_decrease_of_lt {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J) {j : ℕ} (hj : j < J) :
    f (x (j + 1)) < f (x j) := by
  rcases hseq.2.2.1 j hj with ⟨_, hstop, _, hne⟩
  exact hstop.lt_of_ne (hseq.mem_of_le hx₀ j hj.le) hα hβ
    (hseq.pos_step_of_le hβ hγ₀ j hj.le) hne

/-- Objective antitonicity along `IsPGMQualityFiniteSeq`. -/
theorem IsPGMQualityFiniteSeq.antitone_of_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2J : j₂ ≤ J) :
    f (x j₂) ≤ f (x j₁) := by
  induction j₂ with
  | zero => rw [Nat.eq_zero_of_le_zero h12]
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hmJ : m < J := Nat.lt_of_succ_le h2J
      exact (hseq.strict_decrease_of_lt hx₀ hα hβ hγ₀ hmJ).le.trans
        (ih (Nat.lt_succ_iff.mp hlt) hmJ.le)

/-- Strict objective decrease for `j₁ < j₂ ≤ J` along `IsPGMQualityFiniteSeq`. -/
theorem IsPGMQualityFiniteSeq.strict_decrease_lt_le {A : Set E} {f : E → ℝ} {α β γ₀ : ℝ} {x₀ : E}
    {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hseq : IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2J : j₂ ≤ J) :
    f (x j₂) < f (x j₁) :=
  (hseq.antitone_of_le hx₀ hα hβ hγ₀ (Nat.succ_le_of_lt h12) h2J).trans_lt
    (hseq.strict_decrease_of_lt hx₀ hα hβ hγ₀ (Nat.lt_of_lt_of_le h12 h2J))

/-- Universal length bound `J < A.ncard` for `IsPGMQualityFiniteSeq` on a finite set `A`. -/
theorem IsPGMQualityFiniteSeq.lt_ncard {A : Set E} (hAfin : A.Finite) {f : E → ℝ} {α β γ₀ : ℝ}
    {x₀ : E} {x : ℕ → E} {γ : ℕ → ℝ} {J : ℕ} (hx₀ : x₀ ∈ A) (hα : 0 < α) (hβ : 0 < β)
    (hγ₀ : 0 < γ₀) (hseq : IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J) :
    J < A.ncard := by
  classical
  let mapIdx : Fin (J + 1) → hAfin.toFinset := fun i ↦
    ⟨x i.1, (hAfin.mem_toFinset).mpr (hseq.mem_of_le hx₀ i.1 (Nat.lt_succ_iff.mp i.2))⟩
  have hinj : Function.Injective mapIdx := fun i₁ i₂ heq ↦ by
    have hval : x i₁.1 = x i₂.1 := congrArg Subtype.val heq
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqNat | hgt
    · have hflt := hseq.strict_decrease_lt_le hx₀ hα hβ hγ₀ hlt (Nat.lt_succ_iff.mp i₂.2)
      rw [hval] at hflt
      exact absurd hflt (lt_irrefl _)
    · exact Fin.ext heqNat
    · have hflt := hseq.strict_decrease_lt_le hx₀ hα hβ hγ₀ hgt (Nat.lt_succ_iff.mp i₁.2)
      rw [hval] at hflt
      exact absurd hflt (lt_irrefl _)
  have hcard : J + 1 ≤ hAfin.toFinset.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective mapIdx hinj
  rwa [← Set.ncard_eq_toFinset_card A hAfin] at hcard

private lemma exists_isPGMQualityInnerFirstStop_of_selector {A : Set E} (hAfin : A.Finite)
    (f : E → ℝ) (α β γPrev : ℝ) (hβ : β ∈ Set.Ioo 0 1) (hγ : 0 < γPrev)
    {xPrev : E} (hx : xPrev ∈ A) (proj : E → E) (hproj : ∀ z : E, proj z ∈ metricProjSet A z) :
    ∃ k : ℕ, IsPGMQualityInnerFirstStop A f α β γPrev xPrev
      (proj (xPrev - pgmTrialStep γPrev β k • gradient f xPrev)) k := by
  classical
  let y : ℕ → E := fun i ↦ proj (xPrev - pgmTrialStep γPrev β i • gradient f xPrev)
  let P : ℕ → Prop := fun i ↦ y i = xPrev ∨ SatisfiesPGQualityRatio f α xPrev (y i)
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨η₀, hη₀, hsing⟩ := metricProjSet_eq_singleton_of_finite hAfin hx (gradient f xPrev)
    have htend := tendsto_pgmTrialStep_zero γPrev hβ.1.le hβ.2
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) η₀ hη₀
    have hK_lt : pgmTrialStep γPrev β K < η₀ := by
      have hdist := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (pgmTrialStep_pos hγ hβ.1 K)] at hdist
    have hset : metricProjSet A (xPrev - pgmTrialStep γPrev β K • gradient f xPrev) = {xPrev} :=
      hsing (pgmTrialStep γPrev β K) ⟨pgmTrialStep_pos hγ hβ.1 K, hK_lt⟩
    have hyK_mem : y K ∈ ({xPrev} : Set E) := by
      rw [← hset]
      exact hproj _
    exact ⟨K, Or.inl (Set.mem_singleton_iff.mp hyK_mem)⟩
  let k : ℕ := Nat.find hex
  refine ⟨k, hproj _, Nat.find_spec hex, fun i hi ↦ ?_⟩
  have hnot := Nat.find_min hex hi
  simp only [P, not_or] at hnot
  exact ⟨y i, hproj _, hnot.1, hnot.2⟩

/-- **Finite exact termination for quality-ratio-only projected gradient descent**:
across all projection selectors `proj`, backtracking with `SatisfiesPGQualityRatio` alone on any
finite set `A ⊆ E` terminates in `< A.ncard` iterations at a PGM-critical point with
`f (x J) ≤ f x₀`. -/
theorem forall_selector_pgm_qualityRatio_finite_exact_termination (f : E → ℝ) {A : Set E}
    (hAfin : A.Finite) {x₀ : E} (hx₀ : x₀ ∈ A) {α β γ₀ : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hγ₀ : 0 < γ₀)
    (proj : E → E) (hproj : ∀ z : E, proj z ∈ metricProjSet A z) :
    ∃ (J : ℕ) (x : ℕ → E) (γ : ℕ → ℝ),
      J < A.ncard ∧
      IsPGMQualityFiniteSeq A f α β γ₀ x₀ x γ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsPGMCritical A f (x J) ∧
      f (x J) ≤ f x₀ := by
  classical
  have haux : ∀ m : ℕ, ∀ (y₀ : E) (δ₀ : ℝ), y₀ ∈ A → 0 < δ₀ →
      ({y ∈ A | f y < f y₀}).ncard ≤ m →
      ∃ (J : ℕ) (x : ℕ → E) (γ : ℕ → ℝ), IsPGMQualityFiniteSeq A f α β δ₀ y₀ x γ J := by
    intro m
    induction m with
    | zero =>
      intro y₀ δ₀ hy₀ hδ₀ hm0
      obtain ⟨k, hstop⟩ :=
        exists_isPGMQualityInnerFirstStop_of_selector hAfin f α β δ₀ hβ hδ₀ hy₀ proj hproj
      let y₁ := proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀)
      have heq : y₁ = y₀ := by
        by_contra hne
        have hlt := hstop.lt_of_ne hy₀ hα.1 hβ.1 hδ₀ hne
        have hpos : 0 < ({y ∈ A | f y < f y₀}).ncard :=
          (Set.ncard_pos (hAfin.subset (Set.sep_subset A _))).mpr ⟨y₁, hstop.mem_next, hlt⟩
        omega
      have hstop' : IsPGMQualityInnerFirstStop A f α β δ₀ y₀ y₀ k := by
        have heq' : proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀) = y₀ := heq
        rwa [heq'] at hstop
      refine ⟨0, fun _ ↦ y₀, fun _ ↦ δ₀, rfl, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        ⟨k, hstop'⟩⟩
    | succ m ih =>
      intro y₀ δ₀ hy₀ hδ₀ hle_m
      obtain ⟨k, hstop⟩ :=
        exists_isPGMQualityInnerFirstStop_of_selector hAfin f α β δ₀ hβ hδ₀ hy₀ proj hproj
      let y₁ := proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀)
      by_cases heq : y₁ = y₀
      · have hstop' : IsPGMQualityInnerFirstStop A f α β δ₀ y₀ y₀ k := by
          have heq' : proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀) = y₀ := heq
          rwa [heq'] at hstop
        refine ⟨0, fun _ ↦ y₀, fun _ ↦ δ₀, rfl, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
          ⟨k, hstop'⟩⟩
      · have hlt : f y₁ < f y₀ := hstop.lt_of_ne hy₀ hα.1 hβ.1 hδ₀ heq
        have hss : {y ∈ A | f y < f y₁} ⊂ {y ∈ A | f y < f y₀} := by
          refine ⟨fun y ⟨hyA, hy1⟩ ↦ ⟨hyA, hy1.trans hlt⟩, fun hrev ↦ ?_⟩
          have hy₁_mem : y₁ ∈ {y ∈ A | f y < f y₀} := ⟨hstop.mem_next, hlt⟩
          exact lt_irrefl _ (hrev hy₁_mem).2
        have hcard_lt : ({y ∈ A | f y < f y₁}).ncard < ({y ∈ A | f y < f y₀}).ncard :=
          Set.ncard_lt_ncard hss (hAfin.subset (Set.sep_subset A _))
        obtain ⟨J', x', γ', hseq'⟩ := ih y₁ (pgmTrialStep δ₀ β k) hstop.mem_next
          (pgmTrialStep_pos hδ₀ hβ.1 k) (by omega)
        let x : ℕ → E := fun j ↦ match j with | 0 => y₀ | j + 1 => x' j
        let γ : ℕ → ℝ := fun j ↦ match j with | 0 => δ₀ | j + 1 => γ' j
        refine ⟨J' + 1, x, γ, rfl, rfl, fun j hj ↦ ?_, ?_⟩
        · cases j with
          | zero =>
            have hstop' : IsPGMQualityInnerFirstStop A f α β (γ 0) (x 0) (x 1) k := by
              simpa [x, γ, hseq'.1] using hstop
            exact ⟨k, hstop', hseq'.2.1, by simpa [x, hseq'.1] using heq⟩
          | succ j' => exact hseq'.2.2.1 j' (Nat.succ_lt_succ_iff.mp hj)
        · exact hseq'.2.2.2
  obtain ⟨J, x, γ, hseq⟩ := haux ({y ∈ A | f y < f x₀}).ncard x₀ γ₀ hx₀ hγ₀ le_rfl
  refine ⟨J, x, γ, hseq.lt_ncard hAfin hx₀ hα.1 hβ.1 hγ₀, hseq, hseq.mem_of_le hx₀,
    fun j hj ↦ hseq.strict_decrease_of_lt hx₀ hα.1 hβ.1 hγ₀ hj, ?_, ?_⟩
  · rcases hseq.2.2.2 with ⟨_, hstop⟩
    exact hstop.isPGMCritical_of_eq hβ.1 (hseq.pos_step_of_le hβ.1 hγ₀ J le_rfl)
  · rw [← hseq.1]
    exact hseq.antitone_of_le hx₀ hα.1 hβ.1 hγ₀ (Nat.zero_le J) le_rfl

end QualityRatioPGM

end Section4PGMSetup

/-! ### Section 4.1: Residue profiles, Algorithm 2 upper-bound traces, and CDFs -/

section ResidueProfiles

/-- Normalized optimality residue `(fVal - fStar) / (fZero - fStar)`. -/
noncomputable def residueValue (fVal fZero fStar : ℝ) : ℝ :=
  (fVal - fStar) / (fZero - fStar)

lemma residueValue_def (fVal fZero fStar : ℝ) :
    residueValue fVal fZero fStar = (fVal - fStar) / (fZero - fStar) := rfl

@[simp, grind =]
lemma residueValue_apply (fVal fZero fStar : ℝ) :
    residueValue fVal fZero fStar = (fVal - fStar) / (fZero - fStar) := rfl

/-- Time-indexed residue profile `R_{s,p}(t) := (f_{s,p}(t) - f_p^*) / (f_p^0 - f_p^*)`. -/
noncomputable def residueProfile (fProfile : ℝ → ℝ) (fStar t : ℝ) : ℝ :=
  residueValue (fProfile t) (fProfile 0) fStar

lemma residueProfile_def (fProfile : ℝ → ℝ) (fStar t : ℝ) :
    residueProfile fProfile fStar t = (fProfile t - fStar) / (fProfile 0 - fStar) := rfl

@[simp, grind =]
lemma residueProfile_apply (fProfile : ℝ → ℝ) (fStar t : ℝ) :
    residueProfile fProfile fStar t = (fProfile t - fStar) / (fProfile 0 - fStar) := rfl

/-- Normalization at `t = 0`: `R_{s,p}(0) = 1` whenever `fStar < fProfile 0`. -/
theorem residueProfile_zero {fProfile : ℝ → ℝ} {fStar : ℝ} (hlt : fStar < fProfile 0) :
    residueProfile fProfile fStar 0 = 1 := by
  rw [residueProfile_apply, div_self (sub_ne_zero.mpr hlt.ne')]

/-- Unit-interval containment `R_{s,p}(t) ∈ [0, 1]`. -/
theorem residueProfile_mem_Icc {fProfile : ℝ → ℝ} {fStar t : ℝ} (hlt : fStar < fProfile 0)
    (hge : fStar ≤ fProfile t) (hle : fProfile t ≤ fProfile 0) :
    residueProfile fProfile fStar t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [residueProfile_apply, Set.mem_Icc]
  have hden : 0 < fProfile 0 - fStar := sub_pos.mpr hlt
  exact ⟨div_nonneg (sub_nonneg.mpr hge) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right hle fStar)⟩

/-- Antitonicity of `R_{s,p}` on `[0, ∞)` when `f_{s,p}` is antitone on `[0, ∞)`. -/
theorem antitoneOn_residueProfile {fProfile : ℝ → ℝ} {fStar : ℝ} (hlt : fStar < fProfile 0)
    (hanti : AntitoneOn fProfile (Set.Ici (0 : ℝ))) :
    AntitoneOn (residueProfile fProfile fStar) (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rw [residueProfile_apply, residueProfile_apply]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hanti ht₁ ht₂ h12) fStar)
    (sub_pos.mpr hlt).le

/-- Asymptotic nonnegativity of `lim_{t → ∞} R_{s,p}(t)`. -/
theorem tendsto_residueProfile_nonneg {fProfile : ℝ → ℝ} {fStar L : ℝ} (hlt : fStar < fProfile 0)
    (htend : Filter.Tendsto fProfile Filter.atTop (nhds L))
    (hge : ∀ t ≥ (0 : ℝ), fStar ≤ fProfile t) :
    Filter.Tendsto (residueProfile fProfile fStar) Filter.atTop
      (nhds ((L - fStar) / (fProfile 0 - fStar))) ∧
      0 ≤ (L - fStar) / (fProfile 0 - fStar) := by
  have hlim : Filter.Tendsto (residueProfile fProfile fStar) Filter.atTop
      (nhds ((L - fStar) / (fProfile 0 - fStar))) :=
    (htend.sub_const fStar).div_const (fProfile 0 - fStar)
  have hL_ge : fStar ≤ L :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hge t ht⟩)
  exact ⟨hlim, div_nonneg (sub_nonneg.mpr hL_ge) (sub_pos.mpr hlt).le⟩

/-- Upper-bound sequence `k ↦ (s (min k K)).ub` extracted from a length-`K` hybrid cutting-plane
trace. -/
def hybridUBTrace {E : Type*} (s : ℕ → HybridCPMIter E) (K k : ℕ) : ℝ :=
  (s (min k K)).ub

lemma hybridUBTrace_def {E : Type*} (s : ℕ → HybridCPMIter E) (K k : ℕ) :
    hybridUBTrace s K k = (s (min k K)).ub := rfl

@[simp, grind =]
lemma hybridUBTrace_apply {E : Type*} (s : ℕ → HybridCPMIter E) (K k : ℕ) :
    hybridUBTrace s K k = (s (min k K)).ub := rfl

/-- Initial value `hybridUBTrace s K 0 = f x₀` along a finite hybrid cutting-plane trace. -/
theorem hybridUBTrace_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ} {x₀ : E}
    {τ₀ : ℝ} {s : ℕ → HybridCPMIter E} {K : ℕ}
    (hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K) :
    hybridUBTrace s K 0 = f x₀ := by
  simp [hybridUBTrace_apply, hseq.1]

/-- Antitonicity of `hybridUBTrace s K` along a finite hybrid cutting-plane trace. -/
theorem hybridUBTrace_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ}
    (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {x₀ : E} (hx₀ : x₀ ∈ X) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {s : ℕ → HybridCPMIter E} {K : ℕ} (hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K) :
    Antitone (hybridUBTrace s K) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [hybridUBTrace_apply, hybridUBTrace_apply]
  by_cases hk : k < K
  · have hmin1 : min k K = k := min_eq_left hk.le
    have hmin2 : min (k + 1) K = k + 1 := min_eq_left (Nat.succ_le_of_lt hk)
    rw [hmin1, hmin2]
    obtain ⟨hor, _, hxub, hub, htau⟩ := hseq.invariants hε hκg hκτ hx₀ hτ₀ k hk.le
    exact (hseq.2.1 k hk).invariants hε hκg hκτ hor hxub hub htau |>.2.2.2.2.1
  · have hk_ge : K ≤ k := Nat.le_of_not_lt hk
    rw [min_eq_right hk_ge, min_eq_right (hk_ge.trans (Nat.le_succ k))]

/-- Residue profile bounds along a finite hybrid cutting-plane execution trace: normalized to `1`
at `k = 0`, antitone in `k`, values in `[0, 1]`, and terminal residue bounded by
`ε / (f x₀ - f x*)`. -/
theorem hybridUBTrace_residue_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ} (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ)
    {x₀ xStar : E} (hx₀ : x₀ ∈ X) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hlt : f xStar < f x₀) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {s : ℕ → HybridCPMIter E} {K : ℕ}
    (hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K) :
    residueValue (hybridUBTrace s K 0) (f x₀) (f xStar) = 1 ∧
      Antitone (fun k ↦ residueValue (hybridUBTrace s K k) (f x₀) (f xStar)) ∧
      (∀ k : ℕ, residueValue (hybridUBTrace s K k) (f x₀) (f xStar) ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ k ≥ K, residueValue (hybridUBTrace s K k) (f x₀) (f xStar) ≤ ε / (f x₀ - f xStar) := by
  have hden : 0 < f x₀ - f xStar := sub_pos.mpr hlt
  have hanti : Antitone (hybridUBTrace s K) :=
    hybridUBTrace_antitone hε hκg hκτ hx₀ hτ₀ hseq
  have h0 : hybridUBTrace s K 0 = f x₀ := hybridUBTrace_zero hseq
  have hmem : ∀ k : ℕ, (s (min k K)).xUB ∈ X ∧ (s (min k K)).ub = f (s (min k K)).xUB :=
    fun k ↦ by
      obtain ⟨_, _, hxub, hub, _⟩ := hseq.invariants hε hκg hκτ hx₀ hτ₀ (min k K) (min_le_right k K)
      exact ⟨hxub, hub⟩
  refine ⟨?_, ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [residueValue_apply, h0, div_self hden.ne']
  · intro k₁ k₂ h12
    dsimp only
    rw [residueValue_apply, residueValue_apply]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hanti h12) (f xStar)) hden.le
  · rw [residueValue_apply, Set.mem_Icc]
    have hge : f xStar ≤ hybridUBTrace s K k := by
      rw [hybridUBTrace_apply, (hmem k).2]
      exact hmin (hmem k).1
    have hle : hybridUBTrace s K k ≤ f x₀ := by
      rw [← h0]
      exact hanti (Nat.zero_le k)
    exact ⟨div_nonneg (sub_nonneg.mpr hge) hden.le,
      (div_le_one hden).mpr (sub_le_sub_right hle (f xStar))⟩
  · rw [residueValue_apply, hybridUBTrace_apply, min_eq_right hk]
    obtain ⟨_, heps⟩ := hseq.eps_optimal hconv hdiff hε hκg hκτ hx₀ hτ₀
    have hterm : (s K).ub ≤ f xStar + ε := by
      have hmemK := hmem K
      simp only [min_eq_right le_rfl] at hmemK
      rw [hmemK.2]
      exact heps xStar hxStar
    exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Empirical cumulative residue distribution at threshold `c` over benchmark set `P`. -/
noncomputable def residueDistribution {ι : Type*} (P : Finset ι) (r : ι → ℝ) (c : ℝ) : ℝ :=
  by
    classical
    exact ((P.filter fun p ↦ r p ≤ c).card : ℝ) / (P.card : ℝ)

lemma residueDistribution_def {ι : Type*} (P : Finset ι) (r : ι → ℝ) (c : ℝ) :
    residueDistribution P r c = by
      classical
      exact ((P.filter fun p ↦ r p ≤ c).card : ℝ) / (P.card : ℝ) := rfl

/-- Nonnegativity of `residueDistribution P r c`. -/
theorem residueDistribution_nonneg {ι : Type*} (P : Finset ι) (r : ι → ℝ) (c : ℝ) :
    0 ≤ residueDistribution P r c := by
  classical
  rw [residueDistribution_def]
  positivity

/-- Upper bound `residueDistribution P r c ≤ 1`. -/
theorem residueDistribution_le_one {ι : Type*} (P : Finset ι) (r : ι → ℝ) (c : ℝ) :
    residueDistribution P r c ≤ 1 := by
  classical
  rw [residueDistribution_def]
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr
      (by exact_mod_cast Finset.card_filter_le P (fun p ↦ r p ≤ c))

/-- Monotonicity of `residueDistribution P r` in the threshold `c`. -/
theorem monotone_residueDistribution {ι : Type*} (P : Finset ι) (r : ι → ℝ) :
    Monotone (residueDistribution P r) := by
  classical
  intro c₁ c₂ h12
  rw [residueDistribution_def, residueDistribution_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans h12⟩

/-- Lower solver residues produce higher cumulative residue distributions. -/
theorem residueDistribution_anti_of_le {ι : Type*} (P : Finset ι) {r₁ r₂ : ι → ℝ}
    (hle : ∀ p ∈ P, r₁ p ≤ r₂ p) (c : ℝ) :
    residueDistribution P r₂ c ≤ residueDistribution P r₁ c := by
  classical
  rw [residueDistribution_def, residueDistribution_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, (hle p hp.1).trans hp.2⟩

end ResidueProfiles

/-! ### Sections 4.2–4.3: Cardinality-constrained BQP and Spiers-et-al. regularization -/

section CBQPAndRegularization

/-- Continuous cardinality-constrained unit hypercube polyhedron
`{x ∈ [0, 1]ⁿ | ∑ i, x i = m}`. -/
def cardUnitBoxPolyhedron (n : ℕ) (m : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin n, x i = m}

lemma cardUnitBoxPolyhedron_def (n : ℕ) (m : ℝ) :
    cardUnitBoxPolyhedron n m =
      {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin n, x i = m} := rfl

@[simp, grind =]
lemma mem_cardUnitBoxPolyhedron_iff {n : ℕ} {m : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cardUnitBoxPolyhedron n m ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin n, x i = m := Iff.rfl

/-- `cardUnitBoxPolyhedron n m` is a convex polyhedron. -/
theorem isConvexPolyhedron_cardUnitBoxPolyhedron (n : ℕ) (m : ℝ) :
    TauCeti.IsConvexPolyhedron (cardUnitBoxPolyhedron n m) := by
  let coord : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  let sumFn : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ i : Fin n, coord i
  let gBox : Fin n × Bool → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun p ↦
    if p.2 then
      (coord p.1).toContinuousAffineMap - ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) 1
    else
      (-coord p.1).toContinuousAffineMap
  let gSum : Bool → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun b ↦
    if b then
      sumFn.toContinuousAffineMap - ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) m
    else
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) m - sumFn.toContinuousAffineMap
  have hsum_apply (x : EuclideanSpace ℝ (Fin n)) : sumFn x = ∑ i : Fin n, x i := by
    rw [show sumFn x = (∑ i : Fin n, coord i) x from rfl, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  let g : (Fin n × Bool) ⊕ Bool → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := Sum.elim gBox gSum
  have hEq : cardUnitBoxPolyhedron n m = {x | ∀ k, g k x ≤ 0} := by
    ext x
    simp only [mem_cardUnitBoxPolyhedron_iff, Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, Prod.forall, Bool.forall_bool, Bool.false_eq_true, ↓reduceIte,
      ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const,
      ContinuousLinearMap.coe_toContinuousAffineMap, Pi.sub_apply, Function.const_apply,
      sub_nonpos, g, gBox, gSum]
    have hcoord (i : Fin n) : coord i x = x i := rfl
    constructor
    · rintro ⟨hbox, hsum⟩
      refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · change -(coord i x) ≤ 0; rw [hcoord]; linarith [(hbox i).1]
      · change coord i x ≤ 1; rw [hcoord]; exact (hbox i).2
      · change m ≤ sumFn x; rw [hsum_apply, hsum]
      · change sumFn x ≤ m; rw [hsum_apply, hsum]
    · rintro ⟨hbox, hge, hle⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · obtain ⟨h0, h1⟩ := hbox i
        change -(coord i x) ≤ 0 at h0
        change coord i x ≤ 1 at h1
        rw [hcoord] at h0 h1
        exact ⟨by linarith, h1⟩
      · change m ≤ sumFn x at hge
        change sumFn x ≤ m at hle
        rw [hsum_apply] at hge hle
        exact le_antisymm hle hge
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- `cardUnitBoxPolyhedron n m` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_cardUnitBoxPolyhedron (n : ℕ) (m : ℝ) :
    Bornology.IsBounded (cardUnitBoxPolyhedron n m) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
  refine ⟨n, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm (i : Fin n) : x i ^ 2 ≤ 1 := by
      have h0 := (hx.1 i).1
      have h1 := (hx.1 i).2
      nlinarith
    have hsum : ∑ i : Fin n, x i ^ 2 ≤ ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        nlinarith
    exact hsum.trans hn
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg n)

/-- Binary feasible set with cardinality constraint `{x ∈ {0, 1}ⁿ | ∑ i, x i = m}`. -/
def cardBinarySet (n m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ binarySet n ∧ ∑ i : Fin n, x i = (m : ℝ)}

lemma cardBinarySet_def (n m : ℕ) :
    cardBinarySet n m = {x | x ∈ binarySet n ∧ ∑ i : Fin n, x i = (m : ℝ)} := rfl

@[simp, grind =]
lemma mem_cardBinarySet_iff {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cardBinarySet n m ↔ x ∈ binarySet n ∧ ∑ i : Fin n, x i = (m : ℝ) := Iff.rfl

/-- `cardBinarySet n m` coincides with `discreteFeasibleSet n (cardUnitBoxPolyhedron n m)`. -/
theorem cardBinarySet_eq_discreteFeasibleSet (n m : ℕ) :
    cardBinarySet n m = discreteFeasibleSet n (cardUnitBoxPolyhedron n m) := by
  ext x
  rw [mem_cardBinarySet_iff, mem_discreteFeasibleSet_iff, mem_cardUnitBoxPolyhedron_iff,
    mem_binarySet_iff, mem_intLattice_iff]
  constructor
  · rintro ⟨hbin, hsum⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, hsum⟩
    · rcases hbin i with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    · rcases hbin i with h0 | h1
      · simp [h0]
      · simp [h1]
  · rintro ⟨hint, hbox, hsum⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    rcases hint i with ⟨z, hz⟩
    have h0 : 0 ≤ z := by exact_mod_cast hz.symm ▸ (hbox i).1
    have h1 : z ≤ 1 := by exact_mod_cast hz.symm ▸ (hbox i).2
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · left; simpa using hz.symm
    · right; simpa using hz.symm

/-- Every vector in `cardBinarySet n m` belongs to `binarySet n`. -/
theorem cardBinarySet_subset_binarySet (n m : ℕ) : cardBinarySet n m ⊆ binarySet n :=
  fun _ hx ↦ hx.1

/-- `cardBinarySet n m` is always finite. -/
theorem finite_cardBinarySet (n m : ℕ) : (cardBinarySet n m).Finite := by
  rw [cardBinarySet_eq_discreteFeasibleSet]
  exact finite_discreteFeasibleSet_of_isBounded (isBounded_cardUnitBoxPolyhedron n m)

/-- Initial feasible vector with the first `m` entries equal to `1` and the remaining entries
`0`. -/
def firstOnesVec (n m : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if i.1 < m then 1 else 0

lemma firstOnesVec_def (n m : ℕ) :
    firstOnesVec n m = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ if i.1 < m then 1 else 0) := rfl

@[simp, grind =]
lemma firstOnesVec_apply (n m : ℕ) (i : Fin n) :
    firstOnesVec n m i = if i.1 < m then 1 else 0 := rfl

/-- When `m ≤ n`, `firstOnesVec n m` is feasible in `cardBinarySet n m`. -/
theorem firstOnesVec_mem_cardBinarySet {n m : ℕ} (hm : m ≤ n) :
    firstOnesVec n m ∈ cardBinarySet n m := by
  rw [mem_cardBinarySet_iff, mem_binarySet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [firstOnesVec_apply]
    split_ifs <;> simp
  · simp only [firstOnesVec_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
      let e : Fin m ≃ {i : Fin n // i.1 < m} :=
        { toFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hm⟩, j.2⟩
          invFun := fun i ↦ ⟨i.1.1, i.2⟩
          left_inv := fun j ↦ Fin.ext rfl
          right_inv := fun i ↦ Subtype.ext (Fin.ext rfl) }
      rw [← Fintype.card_coe (Finset.univ.filter fun i : Fin n ↦ i.1 < m)]
      have hcoe : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < m} ≃
          {i : Fin n // i.1 < m} :=
        { toFun := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
          invFun := fun i ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [Fintype.card_congr (hcoe.trans e.symm), Fintype.card_fin]
    exact_mod_cast hcard

/-- When `m ≤ n`, `cardBinarySet n m` is nonempty (witnessed by `firstOnesVec n m`). -/
theorem nonempty_cardBinarySet {n m : ℕ} (hm : m ≤ n) : (cardBinarySet n m).Nonempty :=
  ⟨firstOnesVec n m, firstOnesVec_mem_cardBinarySet hm⟩

/-- Homogeneous quadratic objective `(1 / 2) * xᵀ Q x` for cardinality-constrained BQP. -/
noncomputable def quadFormObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ((WithLp.equiv 2 (Fin n → ℝ) x) ⬝ᵥ (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) x))

lemma quadFormObj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadFormObj Q x =
      (1 / 2 : ℝ) * ((WithLp.equiv 2 (Fin n → ℝ) x) ⬝ᵥ (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) x)) := rfl

lemma quadFormObj_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadFormObj Q x = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j := by
  rw [quadFormObj_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change x i * (Q i j * x j) = x i * Q i j * x j
  ring

private lemma dotProduct_mulVec_comm_of_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (u v : Fin n → ℝ) :
    u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  calc u ⬝ᵥ (Q *ᵥ v) = (u ᵥ* Q) ⬝ᵥ v := dotProduct_mulVec u Q v
    _ = (Qᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
    _ = (Q *ᵥ u) ⬝ᵥ v := by rw [hQ.eq]
    _ = v ⬝ᵥ (Q *ᵥ u) := dotProduct_comm _ _

private lemma quadFormObj_add {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x h : EuclideanSpace ℝ (Fin n)) :
    quadFormObj Q (x + h) =
      quadFormObj Q x +
        ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) x), h⟫_ℝ +
        quadFormObj Q h := by
  rw [quadFormObj_def, quadFormObj_def, quadFormObj_def]
  have heqv : WithLp.equiv 2 (Fin n → ℝ) (x + h) =
      WithLp.equiv 2 (Fin n → ℝ) x + WithLp.equiv 2 (Fin n → ℝ) h := rfl
  have hinn :
      ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) x), h⟫_ℝ =
        (WithLp.equiv 2 (Fin n → ℝ) h) ⬝ᵥ (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) x) := by
    rw [PiLp.inner_apply, dotProduct]
    rfl
  rw [heqv, hinn, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_mulVec_comm_of_symm hQ (WithLp.equiv 2 (Fin n → ℝ) x)
      (WithLp.equiv 2 (Fin n → ℝ) h)]
  ring

/-- Exact gradient of the symmetric quadratic form `quadFormObj Q`. -/
theorem hasGradientAt_quadFormObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadFormObj Q)
      ((WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |Q i j|
  have hM_pos : 0 < M := by
    have hs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine Metric.eventually_nhds_iff.mpr ⟨c / M, div_pos hc hM_pos, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have heq : quadFormObj Q (x + h) - quadFormObj Q x -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((WithLp.equiv 2 (Fin n → ℝ)).symm (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) x))) h =
      quadFormObj Q h := by
    rw [InnerProductSpace.toDual_apply_apply, quadFormObj_add hQ x h]
    ring
  rw [heq, quadFormObj_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_bound : |∑ i : Fin n, ∑ j : Fin n, h i * Q i j * h j| ≤
      (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * ‖h‖ ^ 2 := by
    calc |∑ i : Fin n, ∑ j : Fin n, h i * Q i j * h j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, h i * Q i j * h j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |h i * Q i j * h j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ‖h‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hi : |h i| ≤ ‖h‖ := PiLp.norm_apply_le h i
          have hj : |h j| ≤ ‖h‖ := PiLp.norm_apply_le h j
          rw [abs_mul, abs_mul]
          have hij : |h i| * |Q i j| * |h j| = |Q i j| * (|h i| * |h j|) := by ring
          rw [hij, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _))
            (abs_nonneg _)
      _ = (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * ‖h‖ ^ 2 := by
          simp only [← Finset.sum_mul]
  have h1 : (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, |Q i j|) * ‖h‖ ^ 2) ≤ M * ‖h‖ ^ 2 := by
    have hn : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
    have hcoeff : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|) ≤ M := by
      dsimp [M]
      linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun i : Fin n ↦ ∑ j : Fin n, |Q i j|) fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
    nlinarith
  have h2 : M * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    have hle : M * ‖h‖ ≤ c := by
      have hm := mul_lt_mul_of_pos_left hh hM_pos
      rw [mul_div_cancel₀ _ hM_pos.ne'] at hm
      exact hm.le
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg h)
  linarith

/-- Global differentiability of `quadFormObj Q` for symmetric `Q`. -/
theorem differentiable_quadFormObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    Differentiable ℝ (quadFormObj Q) :=
  fun x ↦ (hasGradientAt_quadFormObj hQ x).differentiableAt

/-- Convexity of `quadFormObj Q` when `Q` is positive semidefinite. -/
theorem convexOn_quadFormObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (quadFormObj Q) := by
  have hSymm : Q.IsSymm := by
    ext i j
    simpa [Matrix.conjTranspose] using congr_fun (congr_fun hQ.isHermitian.eq i) j
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsym := dotProduct_mulVec_comm_of_symm hSymm
    (WithLp.equiv 2 (Fin n → ℝ) y) (WithLp.equiv 2 (Fin n → ℝ) x)
  have hpsd : 0 ≤ (WithLp.equiv 2 (Fin n → ℝ) (x - y)) ⬝ᵥ
      (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) (x - y)) := by
    simpa using hQ.dotProduct_mulVec_nonneg (WithLp.equiv 2 (Fin n → ℝ) (x - y))
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * a * (1 - a) *
      ((WithLp.equiv 2 (Fin n → ℝ) (x - y)) ⬝ᵥ (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) (x - y))) :=
    by positivity
  have hid :
      quadFormObj Q (a • x + (1 - a) • y) =
        a * quadFormObj Q x + (1 - a) * quadFormObj Q y -
          (1 / 2 : ℝ) * a * (1 - a) *
            ((WithLp.equiv 2 (Fin n → ℝ) (x - y)) ⬝ᵥ
              (Q *ᵥ WithLp.equiv 2 (Fin n → ℝ) (x - y))) := by
    rw [quadFormObj_def, quadFormObj_def, quadFormObj_def]
    have hx_sub : WithLp.equiv 2 (Fin n → ℝ) (x - y) =
        WithLp.equiv 2 (Fin n → ℝ) x - WithLp.equiv 2 (Fin n → ℝ) y := rfl
    have hax_by : WithLp.equiv 2 (Fin n → ℝ) (a • x + (1 - a) • y) =
        a • WithLp.equiv 2 (Fin n → ℝ) x + (1 - a) • WithLp.equiv 2 (Fin n → ℝ) y := rfl
    rw [hx_sub, hax_by, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, add_dotProduct,
      add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, mulVec_sub,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
    simp only [smul_eq_mul]
    ring
  simp only [smul_eq_mul]
  linarith

/-- Attainment of the global minimum of `quadFormObj Q` on `cardBinarySet n m` whenever
`m ≤ n`. -/
theorem exists_isMinOn_cbqp {n m : ℕ} (hm : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ xStar ∈ cardBinarySet n m, IsMinOn (quadFormObj Q) (cardBinarySet n m) xStar :=
  exists_isMinOn_of_finite (quadFormObj Q) (finite_cardBinarySet n m)
    (nonempty_cardBinarySet hm)

/-- Spiers-et-al. convexifying binary regularization
`quadFormObj (Q + ρ • 1) x - (ρ / 2) * ∑ i, x i`, adding `(ρ / 2) * ∑ i, (x i ^ 2 - x i)`
to `quadFormObj Q x`. -/
noncomputable def quadFormReg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadFormObj (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) x - (ρ / 2) * ∑ i : Fin n, x i

lemma quadFormReg_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadFormReg Q ρ x =
      quadFormObj (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) x - (ρ / 2) * ∑ i : Fin n, x i := rfl

lemma quadFormReg_eq_add_sq_sub {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadFormReg Q ρ x = quadFormObj Q x + (ρ / 2) * ∑ i : Fin n, (x i ^ 2 - x i) := by
  rw [quadFormReg_def, quadFormObj_def, quadFormObj_def, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hdiag : (WithLp.equiv 2 (Fin n → ℝ) x) ⬝ᵥ (WithLp.equiv 2 (Fin n → ℝ) x) =
      ∑ i : Fin n, x i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change x i * x i = x i ^ 2
    ring
  rw [hdiag, Finset.sum_sub_distrib]
  ring

/-- `quadFormReg Q ρ` agrees identically with `quadFormObj Q` on `binarySet n`. -/
theorem quadFormReg_eq_quadFormObj_of_mem_binarySet {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ binarySet n) :
    quadFormReg Q ρ x = quadFormObj Q x := by
  rw [quadFormReg_eq_add_sq_sub]
  have hsum0 : ∑ i : Fin n, (x i ^ 2 - x i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases mem_binarySet_iff.mp hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum0, mul_zero, add_zero]

/-- Diagonal-dominance positive semidefiniteness criterion: for symmetric `Q`, if
`∑_{j ≠ i} |Q i j| ≤ Q i i + ρ` for all `i`, then `(Q + ρ • 1).PosSemidef`. -/
theorem posSemidef_add_smul_one_of_row_dom {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {ρ : ℝ} (hdom : ∀ i : Fin n, (∑ j : Fin n, if j = i then 0 else |Q i j|) ≤ Q i i + ρ) :
    (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hSymm : (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hQ.apply j i, eq_comm (a := j) (b := i)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun v ↦ ?_
  simp only [star_trivial]
  have hquad : v ⬝ᵥ ((Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
      (∑ i : Fin n, Q i i * v i ^ 2) + (∑ i : Fin n, ρ * v i ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else Q i j * v i * v j := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hdiag : ρ * (v ⬝ᵥ v) = ∑ i : Fin n, ρ * v i ^ 2 := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hmain : v ⬝ᵥ (Q *ᵥ v) =
        (∑ i : Fin n, Q i i * v i ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else Q i j * v i * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hsub : ∀ i : Fin n, (∑ j : Fin n, v i * (Q i j * v j)) =
          Q i i * v i ^ 2 + ∑ j : Fin n, if j = i then 0 else Q i j * v i * v j := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ v i * (Q i j * v j)) (Finset.mem_univ i)]
        have h1 : v i * (Q i i * v i) = Q i i * v i ^ 2 := by ring
        have h2 : ∑ j ∈ Finset.univ.erase i, v i * (Q i j * v j) =
            ∑ j : Fin n, if j = i then 0 else Q i j * v i * v j := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun j ↦ if j = i then (0 : ℝ) else Q i j * v i * v j) (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
          ring
        rw [h1, h2]
      simp_rw [hsub]
      rw [Finset.sum_add_distrib]
    rw [hmain, hdiag]
    ring
  have hbound : -(∑ i : Fin n, (∑ j : Fin n, if j = i then 0 else |Q i j|) * v i ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else Q i j * v i * v j := by
    have hterm : ∀ i j : Fin n,
        -(if j = i then 0 else |Q i j| * ((v i ^ 2 + v j ^ 2) / 2)) ≤
          if j = i then 0 else Q i j * v i * v j := fun i j ↦ by
      by_cases hij : j = i
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have habs : |Q i j * v i * v j| ≤ |Q i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
          have hsq : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
            rcases abs_choice (v i * v j) with h | h <;> rw [h] <;>
              nlinarith [sq_nonneg (v i - v j), sq_nonneg (v i + v j)]
          calc |Q i j * v i * v j|
              = |Q i j| * |v i * v j| := by rw [mul_assoc, abs_mul]
            _ ≤ |Q i j| * ((v i ^ 2 + v j ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        linarith [neg_abs_le (Q i j * v i * v j)]
    have hsum_ineq :
        ∑ i : Fin n, ∑ j : Fin n, -(if j = i then 0 else |Q i j| * ((v i ^ 2 + v j ^ 2) / 2)) ≤
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else Q i j * v i * v j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    have hsym_sum :
        (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |Q i j| * ((v i ^ 2 + v j ^ 2) / 2)) =
          ∑ i : Fin n, (∑ j : Fin n, if j = i then 0 else |Q i j|) * v i ^ 2 := by
      have hsplit_ij (i j : Fin n) :
          (if j = i then (0 : ℝ) else |Q i j| * ((v i ^ 2 + v j ^ 2) / 2)) =
            (if j = i then 0 else |Q i j| * (v i ^ 2 / 2)) +
              (if j = i then 0 else |Q j i| * (v j ^ 2 / 2)) := by
        by_cases hij : j = i
        · simp [hij]
        · have hqij : Q i j = Q j i := hQ.apply j i
          simp only [hij, ↓reduceIte, hqij]
          ring
      simp_rw [hsplit_ij, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if j = i then (0 : ℝ) else |Q j i| * (v j ^ 2 / 2)) =
          ∑ j : Fin n, ∑ i : Fin n, if j = i then (0 : ℝ) else |Q j i| * (v j ^ 2 / 2) :=
        Finset.sum_comm
      rw [hswap]
      have h1 : ∀ i : Fin n,
          (∑ j : Fin n, if j = i then (0 : ℝ) else |Q i j| * (v i ^ 2 / 2)) =
            (∑ j : Fin n, if j = i then 0 else |Q i j|) * (v i ^ 2 / 2) := fun i ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      have h2 : ∀ j : Fin n,
          (∑ i : Fin n, if j = i then (0 : ℝ) else |Q j i| * (v j ^ 2 / 2)) =
            (∑ i : Fin n, if i = j then 0 else |Q j i|) * (v j ^ 2 / 2) := fun j ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by
          by_cases hij : i = j
          · simp [hij]
          · have hji : j ≠ i := fun h ↦ hij h.symm
            simp [hij, hji]
      simp_rw [h1, h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Finset.sum_neg_distrib] at hsum_ineq
    linarith
  have hnonneg : 0 ≤ ∑ i : Fin n,
      (Q i i + ρ - ∑ j : Fin n, if j = i then 0 else |Q i j|) * v i ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (hdom i)) (sq_nonneg _)
  have hdiff_eq :
      (∑ i : Fin n, (Q i i + ρ - ∑ j : Fin n, if j = i then 0 else |Q i j|) * v i ^ 2) =
        (∑ i : Fin n, Q i i * v i ^ 2) + (∑ i : Fin n, ρ * v i ^ 2) -
          ∑ i : Fin n, (∑ j : Fin n, if j = i then 0 else |Q i j|) * v i ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Global convexity of the regularized objective `quadFormReg Q ρ` under the row-sum condition
`∑_{j ≠ i} |Q i j| ≤ Q i i + ρ`. -/
theorem convexOn_quadFormReg_of_row_dom {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {ρ : ℝ} (hdom : ∀ i : Fin n, (∑ j : Fin n, if j = i then 0 else |Q i j|) ≤ Q i i + ρ) :
    ConvexOn ℝ Set.univ (quadFormReg Q ρ) := by
  have hpsd : (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    posSemidef_add_smul_one_of_row_dom hQ hdom
  have hq : ConvexOn ℝ Set.univ (quadFormObj (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
    convexOn_quadFormObj hpsd
  have hlin : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ -(ρ / 2) * ∑ i : Fin n, x i) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, mul_add]
    have hsum_x : -(ρ / 2) * ∑ i : Fin n, a * x i = a * (-(ρ / 2) * ∑ i : Fin n, x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_y : -(ρ / 2) * ∑ i : Fin n, b * y i = b * (-(ρ / 2) * ∑ i : Fin n, y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_eq : ∑ i : Fin n, a * (-(ρ / 2) * x i) = a * (-(ρ / 2) * ∑ i : Fin n, x i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have hsum_eq2 : ∑ i : Fin n, b * (-(ρ / 2) * y i) = b * (-(ρ / 2) * ∑ i : Fin n, y i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    linarith
  have heq : quadFormReg Q ρ =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        quadFormObj (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) x +
          (-(ρ / 2) * ∑ i : Fin n, x i) := by
    ext x
    rw [quadFormReg_def]
    ring
  rw [heq]
  exact hq.add hlin

/-- Global differentiability of the regularized objective `quadFormReg Q ρ` for symmetric `Q`. -/
theorem differentiable_quadFormReg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (ρ : ℝ) :
    Differentiable ℝ (quadFormReg Q ρ) := by
  have hSymm : (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hQ.apply j i, eq_comm (a := j) (b := i)]
  have heq : quadFormReg Q ρ =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        quadFormObj (Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) x - (ρ / 2) * ∑ i : Fin n, x i := rfl
  rw [heq]
  refine (differentiable_quadFormObj hSymm).sub (Differentiable.const_mul ?_ _)
  refine Differentiable.fun_sum fun i _ ↦ ?_
  let coord : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  exact coord.differentiable

/-- **Concrete `Fin 3` regularized indefinite CBQP witness**: on `cardBinarySet 3 2` with
indefinite symmetric matrix `Q`, `quadFormObj Q` is nonconvex on `ℝ³`, while `quadFormReg Q 4` is
convex smooth, coincides with `quadFormObj Q` on `cardBinarySet 3 2`, and drives hybrid CPM +
PGM from `firstOnesVec 3 2` under `section4*` parameters to a global `ε`-optimal solution of the
original indefinite CBQP. -/
theorem exists_cbqp_regularized_hybridCPM_pgm_witness :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (K : ℕ)
      (s : ℕ → HybridCPMIter (EuclideanSpace ℝ (Fin 3))),
      Q.IsSymm ∧
      ¬ ConvexOn ℝ Set.univ (quadFormObj Q) ∧
      ConvexOn ℝ Set.univ (quadFormReg Q 4) ∧
      Differentiable ℝ (quadFormReg Q 4) ∧
      (∀ x ∈ cardBinarySet 3 2, quadFormReg Q 4 x = quadFormObj Q x) ∧
      K ≤ 2 * (cardBinarySet 3 2).ncard ∧
      IsHybridCPMFiniteSeq (quadFormReg Q 4) (cardBinarySet 3 2) pgmTauLBConfig
        section4KappaG section4KappaTau section4Eps (firstOnesVec 3 2) 1 s K ∧
      (s K).xUB ∈ cardBinarySet 3 2 ∧
      ∀ y ∈ cardBinarySet 3 2, quadFormObj Q ((s K).xUB) ≤ quadFormObj Q y + section4Eps := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if i = j then 0 else if (i.1 + j.1 = 1) then (-2 : ℝ) else (-1 : ℝ)
  have hQsym : Q.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Q]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp only [hij, hji, ↓reduceIte, Nat.add_comm i.1 j.1]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (quadFormObj Q) := by
    intro hconv
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
    let x : EuclideanSpace ℝ (Fin 3) := e0 + e1
    have hineq := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 3))) (Set.mem_univ x)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hq0 : quadFormObj Q 0 = 0 := by simp [quadFormObj_apply]
    have hqx : quadFormObj Q x = -2 := by
      rw [quadFormObj_apply, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, Q, Matrix.of_apply, x, e0, e1]
      simp
      norm_num
    have hqmid : quadFormObj Q ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3)) + (1 / 2 : ℝ) • x) =
        -1 / 2 := by
      rw [smul_zero, zero_add, quadFormObj_apply, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Q, Matrix.of_apply, x, e0, e1]
      simp
      norm_num
    simp only [smul_eq_mul] at hineq
    linarith
  have hdom : ∀ i : Fin 3, (∑ j : Fin 3, if j = i then 0 else |Q i j|) ≤ Q i i + 4 := by
    intro i
    fin_cases i <;> simp [Q, Fin.sum_univ_three] <;> norm_num
  have hconvReg : ConvexOn ℝ Set.univ (quadFormReg Q 4) :=
    convexOn_quadFormReg_of_row_dom hQsym hdom
  have hdiffReg : Differentiable ℝ (quadFormReg Q 4) := differentiable_quadFormReg hQsym 4
  have hXint : cardBinarySet 3 2 ⊆ intLattice 3 :=
    (cardBinarySet_subset_binarySet 3 2).trans (binarySet_subset_intLattice 3)
  have hXcpt : IsCompact (cardBinarySet 3 2) := (finite_cardBinarySet 3 2).isCompact
  have hcfg : pgmTauLBConfig.useLocalSolver = false ∨ pgmTauLBConfig.useOffset = true ∨
      pgmTauLBConfig.useLBCuts = true := Or.inr (Or.inl pgmTauLBConfig_useOffset)
  obtain ⟨hp_eps, hp_kg, hp_kt, hp_a, hp_b, hp_g⟩ := section4_params_valid
  obtain ⟨K, s, hK, hseq, hxub, heps⟩ := exists_hybridCPM_pgm_finite_termination
    (quadFormReg Q 4) hconvReg hdiffReg hXint hXcpt hcfg hp_kg hp_kt hp_eps
    (firstOnesVec_mem_cardBinarySet (by omega : 2 ≤ 3)) one_pos hp_a hp_b hp_g
  refine ⟨Q, K, s, hQsym, hnot_conv, hconvReg, hdiffReg,
    fun x hx ↦ quadFormReg_eq_quadFormObj_of_mem_binarySet Q 4
      (cardBinarySet_subset_binarySet 3 2 hx),
    hK, hseq, hxub, fun y hy ↦ ?_⟩
  have heq1 := quadFormReg_eq_quadFormObj_of_mem_binarySet Q 4
    (cardBinarySet_subset_binarySet 3 2 hxub)
  have heq2 := quadFormReg_eq_quadFormObj_of_mem_binarySet Q 4
    (cardBinarySet_subset_binarySet 3 2 hy)
  linarith [heps y hy]

end CBQPAndRegularization

/-! ### Appendix C: Equivalence under non-triggered LB cuts (`lines 638–640`) -/

section AppendixCOverlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `ShouldAddLBCut f xLB xNext` does not hold, a step of `pgmLBConfig` agrees identically
with a step of `pgmConfig`. -/
theorem isHybridCPMStepWith_pgmLB_iff_pgm_of_not_shouldAddLBCut {f : E → ℝ} {X : Set E}
    {κg κτ ε : ℝ} {xLB : E} {lb : ℝ} {xNext : E} {s s' : HybridCPMIter E}
    (hnot : ¬ ShouldAddLBCut f xLB xNext) :
    IsHybridCPMStepWith f X pgmLBConfig κg κτ ε xLB lb xNext s s' ↔
      IsHybridCPMStepWith f X pgmConfig κg κτ ε xLB lb xNext s s' := by
  simp only [isHybridCPMStepWith_iff, pgmLBConfig_useLocalSolver, pgmLBConfig_useOffset,
    pgmLBConfig_useLBCuts, pgmConfig_useLocalSolver, pgmConfig_useOffset, pgmConfig_useLBCuts,
    hnot, and_false]
  exact Iff.rfl

/-- When `ShouldAddLBCut f xLB xNext` does not hold, a step of `pgmTauLBConfig` agrees identically
with a step of `pgmTauConfig`. -/
theorem isHybridCPMStepWith_pgmTauLB_iff_pgmTau_of_not_shouldAddLBCut {f : E → ℝ} {X : Set E}
    {κg κτ ε : ℝ} {xLB : E} {lb : ℝ} {xNext : E} {s s' : HybridCPMIter E}
    (hnot : ¬ ShouldAddLBCut f xLB xNext) :
    IsHybridCPMStepWith f X pgmTauLBConfig κg κτ ε xLB lb xNext s s' ↔
      IsHybridCPMStepWith f X pgmTauConfig κg κτ ε xLB lb xNext s s' := by
  simp only [isHybridCPMStepWith_iff, pgmTauLBConfig_useLocalSolver, pgmTauLBConfig_useOffset,
    pgmTauLBConfig_useLBCuts, pgmTauConfig_useLocalSolver, pgmTauConfig_useOffset,
    pgmTauConfig_useLBCuts, hnot, and_false]

/-- If every step of a `pgmLBConfig` execution trace violates `ShouldAddLBCut`, the identical trace
(and hence identical `hybridUBTrace` and residue distribution) solves both `pgmLBConfig` and
`pgmConfig`. -/
theorem isHybridCPMFiniteSeq_pgmLB_of_not_shouldAddLBCut {f : E → ℝ} {X : Set E}
    {κg κτ ε : ℝ} {x₀ : E} {τ₀ : ℝ} {s : ℕ → HybridCPMIter E} {K : ℕ}
    (hinit : s 0 = hybridCPMInit f pgmLBConfig x₀ τ₀)
    (hsteps : ∀ k < K, ∃ xLB lb xNext,
      IsHybridCPMStepWith f X pgmLBConfig κg κτ ε xLB lb xNext (s k) (s (k + 1)) ∧
      ¬ ShouldAddLBCut f xLB xNext)
    (hterm : IsHybridCPMTerminated f X ε (s K)) :
    IsHybridCPMFiniteSeq f X pgmLBConfig κg κτ ε x₀ τ₀ s K ∧
      IsHybridCPMFiniteSeq f X pgmConfig κg κτ ε x₀ τ₀ s K := by
  refine ⟨⟨hinit, fun k hk ↦ ?_, hterm⟩, ⟨hinit, fun k hk ↦ ?_, hterm⟩⟩
  · rcases hsteps k hk with ⟨_, _, _, hw, _⟩
    exact IsHybridCPMStep.of_with hw
  · rcases hsteps k hk with ⟨xLB, lb, xNext, hw, hnot⟩
    exact IsHybridCPMStep.of_with
      ((isHybridCPMStepWith_pgmLB_iff_pgm_of_not_shouldAddLBCut hnot).mp hw)

/-- If every step of a `pgmTauLBConfig` execution trace violates `ShouldAddLBCut`, the identical
trace (and hence identical `hybridUBTrace` and residue distribution) solves both `pgmTauLBConfig`
and `pgmTauConfig`. -/
theorem isHybridCPMFiniteSeq_pgmTauLB_of_not_shouldAddLBCut {f : E → ℝ} {X : Set E}
    {κg κτ ε : ℝ} {x₀ : E} {τ₀ : ℝ} {s : ℕ → HybridCPMIter E} {K : ℕ}
    (hinit : s 0 = hybridCPMInit f pgmTauLBConfig x₀ τ₀)
    (hsteps : ∀ k < K, ∃ xLB lb xNext,
      IsHybridCPMStepWith f X pgmTauLBConfig κg κτ ε xLB lb xNext (s k) (s (k + 1)) ∧
      ¬ ShouldAddLBCut f xLB xNext)
    (hterm : IsHybridCPMTerminated f X ε (s K)) :
    IsHybridCPMFiniteSeq f X pgmTauLBConfig κg κτ ε x₀ τ₀ s K ∧
      IsHybridCPMFiniteSeq f X pgmTauConfig κg κτ ε x₀ τ₀ s K := by
  refine ⟨⟨hinit, fun k hk ↦ ?_, hterm⟩, ⟨hinit, fun k hk ↦ ?_, hterm⟩⟩
  · rcases hsteps k hk with ⟨_, _, _, hw, _⟩
    exact IsHybridCPMStep.of_with hw
  · rcases hsteps k hk with ⟨xLB, lb, xNext, hw, hnot⟩
    exact IsHybridCPMStep.of_with
      ((isHybridCPMStepWith_pgmTauLB_iff_pgmTau_of_not_shouldAddLBCut hnot).mp hw)

end AppendixCOverlap

end Papers.arxiv_2511_00520
