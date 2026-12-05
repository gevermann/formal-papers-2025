module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.PeriodFourier
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Periodically Correlated Stochastic Processes and Subspaces

This module formalizes the core definitions of Section 2 of Dubovets'ka and Moklyachuk
(`arXiv:2510.14033`): mean-square continuous periodically correlated (PC) stochastic processes
(`ozn` 1), generated $L_2([0, T); H)$-valued stationary sequences, past observation subspaces,
and regularity and singularity (`ozn` 2).

## Main declarations

- `Papers.arxiv_2510_14033.IsPeriodicallyCorrelated`,
  `Papers.arxiv_2510_14033.admissiblePCSet`: Definition 1 (`ozn` 1) and the pointwise-bounded
  mean-square continuous class $\mathbf{Y}_{\mathrm{cont}}$.
- `Papers.arxiv_2510_14033.IsStationaryPeriodSeq`,
  `Papers.arxiv_2510_14033.admissibleStationarySeqSet`,
  `Papers.arxiv_2510_14033.regularStationarySeqSet`: generated $L_2([0, T); H)$-valued
  stationary sequences satisfying $\|\zeta_j\|_H^2 \le P$ and the regular subclass $\mathbf{Y}_R$.
- `Papers.arxiv_2510_14033.pastSeqSubspace`, `Papers.arxiv_2510_14033.pastObsSubspace`,
  `Papers.arxiv_2510_14033.pastObsSubspace_eq_pastSeqSubspace_neg_one`: identification of the
  closed span of past observations $\{\zeta(t) : t < 0\}$ with $H_\zeta(-1)$.
- `Papers.arxiv_2510_14033.IsRegularSeq`, `Papers.arxiv_2510_14033.IsSingularSeq`:
  Definition 2 (`ozn` 2) regularity and singularity of $L_2([0, T); H)$-valued stationary
  sequences.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`:
- Section 2, Definition 1 (`ozn` 1, lines 94–112): `IsPeriodicallyCorrelated`,
  `admissiblePCSet`, `periodSlice`, `periodCov`, `periodCov_shift`.
- Section 2, generated stationary sequence and moment bounds (lines 108, 124–128):
  `periodSliceLp_mem_admissibleStationarySeqSet`.
- Section 2, Definition 2 (`ozn` 2, lines 130–143, 180): `pastSeqSubspace`, `IsRegularSeq`,
  `IsSingularSeq`, `regularStationarySeqSet`.

## Formalization Notes

- On line 102, $\mathbf{Y}$ is stated with the pointwise bound $E|\zeta(t)|^2 \le P/T$ and
  mean-square continuity, whereas lines 124, 149, 180, and 253 use the period-averaged
  $L_2([0, T); H)$ bound $\|\zeta_j\|_H^2 = \sum_{k=1}^\infty E|\zeta_{kj}|^2 \le P$
  (`admissibleStationarySeqSet`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Real Interval
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_14033

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)

/-- Definition 1 (`ozn` 1): a stochastic process $\zeta : \mathbb{R} \to H$ is periodically
correlated (PC) with period $T$ if it is mean-square continuous, centered ($E\zeta(t) = 0$), and
its correlation function $K(t + u, u) = \langle \zeta(u), \zeta(t + u) \rangle_H$ is $T$-periodic
in $u$. -/
def IsPeriodicallyCorrelated (T : ℝ) (ζ : ℝ → ProbL2 ℙ) : Prop :=
  Continuous ζ ∧
    (∀ t : ℝ, ∫ ω, ζ t ω ∂ℙ = 0) ∧
    (∀ t u : ℝ, ⟪ζ u, ζ (t + u)⟫_ℂ = ⟪ζ (u + T), ζ (t + u + T)⟫_ℂ)

/-- The class $\mathbf{Y}_{\mathrm{cont}}$ of mean-square continuous PC processes with period $T$
satisfying the pointwise variance bound $E|\zeta(t)|^2 \le P / T$. -/
def admissiblePCSet (P T : ℝ) : Set (ℝ → ProbL2 ℙ) :=
  { ζ | IsPeriodicallyCorrelated ℙ T ζ ∧ ∀ t : ℝ, ‖ζ t‖ ^ 2 ≤ P / T }

/-- The $j$-th period slice $\zeta_j(u) = \zeta(u + jT)$ of a continuous-time process $\zeta$. -/
def periodSlice (T : ℝ) (ζ : ℝ → ProbL2 ℙ) (j : ℤ) (u : ℝ) : ProbL2 ℙ :=
  ζ (u + (j : ℝ) * T)

lemma periodSlice_def (T : ℝ) (ζ : ℝ → ProbL2 ℙ) (j : ℤ) (u : ℝ) :
    periodSlice ℙ T ζ j u = ζ (u + (j : ℝ) * T) := rfl

/-- Period covariance $B(l, j) = \int_0^T \langle \zeta_j(u), \zeta_l(u) \rangle_H \, du$. -/
noncomputable def periodCov (T : ℝ) (ζ : ℝ → ProbL2 ℙ) (l j : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..T, ⟪periodSlice ℙ T ζ j u, periodSlice ℙ T ζ l u⟫_ℂ

/-- Weak stationarity of the generated period slices: $B(l + s, j + s) = B(l, j)$. -/
theorem periodCov_shift {T : ℝ} {ζ : ℝ → ProbL2 ℙ} (hζ : IsPeriodicallyCorrelated ℙ T ζ)
    (l j s : ℤ) :
    periodCov ℙ T ζ (l + s) (j + s) = periodCov ℙ T ζ l j := by
  have hstep (a b : ℤ) : periodCov ℙ T ζ (a + 1) (b + 1) = periodCov ℙ T ζ a b := by
    simp only [periodCov, periodSlice]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h1 : u + ((b + 1 : ℤ) : ℝ) * T = (u + (b : ℝ) * T) + T := by push_cast; ring
    have h2 : u + ((a + 1 : ℤ) : ℝ) * T =
        ((a : ℝ) * T - (b : ℝ) * T) + (u + (b : ℝ) * T) + T := by
      push_cast; ring
    have h3 : u + (a : ℝ) * T = ((a : ℝ) * T - (b : ℝ) * T) + (u + (b : ℝ) * T) := by ring
    rw [h1, h2, h3]
    exact (hζ.2.2 ((a : ℝ) * T - (b : ℝ) * T) (u + (b : ℝ) * T)).symm
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← add_assoc, ← add_assoc, hstep, ih]
  | pred k ih =>
    have h1 : l + (-k - 1) + 1 = l + -k := by omega
    have h2 : j + (-k - 1) + 1 = j + -k := by omega
    rw [← hstep (l + (-k - 1)) (j + (-k - 1)), h1, h2, ih]

/-- Embedding of the $j$-th period slice of a mean-square continuous process into
$L_2([0, T); H)$. -/
noncomputable def periodSliceLp (T : ℝ) {ζ : ℝ → ProbL2 ℙ} (hζ : Continuous ζ) (j : ℤ) :
    PeriodL2 ℙ T :=
  MemLp.toLp (periodSlice ℙ T ζ j)
    (continuous_memLp_periodMeasure (hζ.comp (continuous_id.add continuous_const)))

lemma pcComponentL2_periodSliceLp {T : ℝ} (hT : 0 < T) {ζ : ℝ → ProbL2 ℙ} (hζ : Continuous ζ)
    (j : ℤ) (n : ℕ) :
    pcComponentL2 ℙ T (periodSliceLp ℙ T hζ j) n =
      pcComponentFun ℙ T (periodSlice ℙ T ζ j) n :=
  pcComponentFun_congr_ae ℙ hT (MemLp.coeFn_toLp _) n

lemma norm_sq_periodSliceLp_eq {T : ℝ} (hT : 0 < T) {ζ : ℝ → ProbL2 ℙ} (hζ : Continuous ζ)
    (j : ℤ) :
    ‖periodSliceLp ℙ T hζ j‖ ^ 2 = ∫ u in (0 : ℝ)..T, ‖periodSlice ℙ T ζ j u‖ ^ 2 := by
  have hre := congrArg Complex.re
    (MeasureTheory.L2.inner_def (periodSliceLp ℙ T hζ j) (periodSliceLp ℙ T hζ j))
  rw [inner_self_eq_norm_sq_to_K] at hre
  norm_cast at hre
  simp only [Complex.coe_algebraMap, Complex.ofReal_re] at hre
  refine hre.trans ?_
  have hint_inner : IntervalIntegrable (fun u : ℝ ↦
      ⟪(periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) u,
        (periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) u⟫_ℂ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact MeasureTheory.L2.integrable_inner _ _
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hint_inner
  simp only [Complex.reCLM_apply] at hre_comm
  change (∫ u in Set.Ioc 0 T, ⟪(periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) u,
    (periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) u⟫_ℂ).re = _
  rw [← intervalIntegral.integral_of_le hT.le, ← hre_comm]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : (periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) =ᵐ[periodMeasure T] periodSlice ℙ T ζ j :=
    MemLp.coeFn_toLp _
  have hae' : ∀ᵐ u ∂volume, u ∈ Set.Ioc 0 T →
      (periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) u = periodSlice ℙ T ζ j u :=
    (ae_restrict_iff' measurableSet_Ioc).mp hae
  filter_upwards [hae'] with u hu hval
  have hval' := hu (Set.uIoc_of_le hT.le ▸ hval)
  change Complex.re ⟪(periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) u,
    (periodSliceLp ℙ T hζ j : ℝ → ProbL2 ℙ) u⟫_ℂ = ‖periodSlice ℙ T ζ j u‖ ^ 2
  rw [hval', inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Weakly stationary $L_2([0, T); H)$-valued sequence $\{\zeta_j\}_{j \in \mathbb{Z}}$ with
centered components and shift-invariant component cross-covariances (equation in line 125). -/
def IsStationaryPeriodSeq (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) : Prop :=
  (∀ (j : ℤ) (n : ℕ), ∫ ω, pcComponentL2 ℙ T (Z j) n ω ∂ℙ = 0) ∧
    (∀ (n m : ℕ) (j l s : ℤ),
      ⟪pcComponentL2 ℙ T (Z (j + s)) n, pcComponentL2 ℙ T (Z (l + s)) m⟫_ℂ =
        ⟪pcComponentL2 ℙ T (Z j) n, pcComponentL2 ℙ T (Z l) m⟫_ℂ)

/-- The class $\mathbf{Y}$ of $L_2([0, T); H)$-valued stationary sequences satisfying the
period-averaged energy bound $\|\zeta_j\|_H^2 = \sum_{k=1}^\infty E|\zeta_{kj}|^2 \le P$
(lines 124, 149, 180). -/
def admissibleStationarySeqSet (P T : ℝ) : Set (ℤ → PeriodL2 ℙ T) :=
  { Z | IsStationaryPeriodSeq ℙ T Z ∧ ∀ j : ℤ, ‖Z j‖ ^ 2 ≤ P }

lemma integral_probL2_eq_inner_constOne [IsProbabilityMeasure ℙ] (X : ProbL2 ℙ) :
    ∫ ω, X ω ∂ℙ =
      ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ℙ _) (1 : ℂ), X⟫_ℂ := by
  rw [← setIntegral_univ]
  exact (L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top ℙ _) X).symm

/-- Every mean-square continuous PC process in $\mathbf{Y}_{\mathrm{cont}}$ generates a stationary
sequence in $\mathbf{Y}$ (`admissibleStationarySeqSet`). -/
theorem periodSliceLp_mem_admissibleStationarySeqSet [IsProbabilityMeasure ℙ] {P T : ℝ}
    (hT : 0 < T) {ζ : ℝ → ProbL2 ℙ} (hζ : ζ ∈ admissiblePCSet ℙ P T) :
    periodSliceLp ℙ T hζ.1.1 ∈ admissibleStationarySeqSet ℙ P T := by
  refine ⟨⟨fun j n ↦ ?_, fun n m j l s ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [pcComponentL2_periodSliceLp ℙ hT hζ.1.1, pcComponentFun_def,
      integral_probL2_eq_inner_constOne, inner_smul_right]
    let c1 : ProbL2 ℙ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ℙ _) (1 : ℂ)
    have hint : IntervalIntegrable (fun u : ℝ ↦
        star (fourier (paperFreq n) (u : AddCircle T)) • periodSlice ℙ T ζ j u)
        volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      exact (continuous_star.comp ((fourier _).continuous.comp
        (AddCircle.continuous_mk' T))).smul (hζ.1.1.comp (continuous_id.add continuous_const))
    have hcomm := (innerSL ℂ c1).intervalIntegral_comp_comm hint
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    have hzero : (∫ u in (0 : ℝ)..T,
        ⟪c1, star (fourier (paperFreq n) (u : AddCircle T)) •
          periodSlice ℙ T ζ j u⟫_ℂ) = 0 := by
      rw [intervalIntegral.integral_congr fun u _ ↦ ?_, intervalIntegral.integral_zero]
      rw [inner_smul_right, ← integral_probL2_eq_inner_constOne, periodSlice, hζ.1.2.1 _, mul_zero]
    rw [hzero, mul_zero]
  · simp only [pcComponentL2_periodSliceLp ℙ hT hζ.1.1, pcComponentFun_def, inner_smul_left,
      inner_smul_right]
    congr 2
    have hstep (a b : ℤ) :
        ⟪∫ u in (0 : ℝ)..T,
            star (fourier (paperFreq n) (u : AddCircle T)) • periodSlice ℙ T ζ (a + 1) u,
          ∫ v in (0 : ℝ)..T,
            star (fourier (paperFreq m) (v : AddCircle T)) •
              periodSlice ℙ T ζ (b + 1) v⟫_ℂ =
          ⟪∫ u in (0 : ℝ)..T,
              star (fourier (paperFreq n) (u : AddCircle T)) • periodSlice ℙ T ζ a u,
            ∫ v in (0 : ℝ)..T,
              star (fourier (paperFreq m) (v : AddCircle T)) •
                periodSlice ℙ T ζ b v⟫_ℂ := by
      have hint_a (k : ℤ) : IntervalIntegrable (fun u : ℝ ↦
          star (fourier (paperFreq n) (u : AddCircle T)) • periodSlice ℙ T ζ k u)
          volume 0 T := by
        refine Continuous.intervalIntegrable ?_ 0 T
        exact (continuous_star.comp ((fourier _).continuous.comp
          (AddCircle.continuous_mk' T))).smul (hζ.1.1.comp (continuous_id.add continuous_const))
      have hint_b (k : ℤ) : IntervalIntegrable (fun v : ℝ ↦
          star (fourier (paperFreq m) (v : AddCircle T)) • periodSlice ℙ T ζ k v)
          volume 0 T := by
        refine Continuous.intervalIntegrable ?_ 0 T
        exact (continuous_star.comp ((fourier _).continuous.comp
          (AddCircle.continuous_mk' T))).smul (hζ.1.1.comp (continuous_id.add continuous_const))
      have hcomm1 (k₁ k₂ : ℤ) :=
        (innerSL ℂ (∫ u in (0 : ℝ)..T,
          star (fourier (paperFreq n) (u : AddCircle T)) •
            periodSlice ℙ T ζ k₁ u)).intervalIntegral_comp_comm (hint_b k₂)
      simp only [innerSL_apply_apply] at hcomm1
      rw [← hcomm1, ← hcomm1]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      congr 1
      rw [← inner_conj_symm, ← inner_conj_symm (∫ u in (0 : ℝ)..T, _)]
      congr 1
      have hcommL :=
        (innerSL ℂ (periodSlice ℙ T ζ (b + 1) v)).intervalIntegral_comp_comm (hint_a (a + 1))
      have hcommR :=
        (innerSL ℂ (periodSlice ℙ T ζ b v)).intervalIntegral_comp_comm (hint_a a)
      simp only [innerSL_apply_apply] at hcommL hcommR
      rw [← hcommL, ← hcommR]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      congr 1
      simp only [periodSlice]
      have h1 : u + ((a + 1 : ℤ) : ℝ) * T = (u + (a : ℝ) * T) + T := by push_cast; ring
      have h2 : v + ((b + 1 : ℤ) : ℝ) * T =
          ((v + (b : ℝ) * T) - (u + (a : ℝ) * T)) + (u + (a : ℝ) * T) + T := by
        push_cast; ring
      have h3 : v + (b : ℝ) * T = ((v + (b : ℝ) * T) - (u + (a : ℝ) * T)) + (u + (a : ℝ) * T) := by
        ring
      conv_lhs => rw [h1, h2]
      conv_rhs => rw [h3]
      rw [← inner_conj_symm, ← inner_conj_symm (ζ (((v + (b : ℝ) * T) - (u + (a : ℝ) * T)) +
        (u + (a : ℝ) * T)))]
      congr 1
      exact (hζ.1.2.2 ((v + (b : ℝ) * T) - (u + (a : ℝ) * T)) (u + (a : ℝ) * T)).symm
    induction s using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← add_assoc, ← add_assoc, hstep, ih]
    | pred k ih =>
      have h1 : j + (-k - 1) + 1 = j + -k := by omega
      have h2 : l + (-k - 1) + 1 = l + -k := by omega
      rw [← hstep (j + (-k - 1)) (l + (-k - 1)), h1, h2, ih]
  · rw [norm_sq_periodSliceLp_eq ℙ hT hζ.1.1 j]
    calc
      (∫ u in (0 : ℝ)..T, ‖periodSlice ℙ T ζ j u‖ ^ 2)
        ≤ ∫ _ in (0 : ℝ)..T, (P / T) := by
          refine intervalIntegral.integral_mono_on hT.le ?_ intervalIntegrable_const fun u _ ↦ ?_
          · exact ((hζ.1.1.comp (continuous_id.add continuous_const)).norm.pow 2).intervalIntegrable
              0 T
          · exact hζ.2 _
      _ = P := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hT.ne']

/-- Closed past subspace $H_Z(n) = \overline{\mathrm{span}}\{Z_{k, j} : k \ge 0, j \le n\}$
(Definition 2, `ozn` 2). -/
noncomputable def pastSeqSubspace (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) (n : ℤ) :
    Submodule ℂ (ProbL2 ℙ) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ { x : ProbL2 ℙ | ∃ (k : ℕ) (j : ℤ), j ≤ n ∧ x = pcComponentL2 ℙ T (Z j) k })

lemma pastSeqSubspace_def (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) (n : ℤ) :
    pastSeqSubspace ℙ T Z n =
      Submodule.topologicalClosure
        (Submodule.span ℂ
          { x : ProbL2 ℙ | ∃ (k : ℕ) (j : ℤ), j ≤ n ∧ x = pcComponentL2 ℙ T (Z j) k }) := rfl

/-- Total closed subspace $H_Z = \overline{\bigcup_n H_Z(n)}$ spanned by $\{Z_{k, j}\}$. -/
noncomputable def totalSeqSubspace (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) :
    Submodule ℂ (ProbL2 ℙ) :=
  ⨆ n : ℤ, pastSeqSubspace ℙ T Z n

lemma totalSeqSubspace_def (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) :
    totalSeqSubspace ℙ T Z = ⨆ n : ℤ, pastSeqSubspace ℙ T Z n := rfl

/-- Closed past observation subspace $\overline{\mathrm{span}}\{\zeta(t) : t < 0\}$. -/
noncomputable def pastObsSubspace (ζ : ℝ → ProbL2 ℙ) : Submodule ℂ (ProbL2 ℙ) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ { x : ProbL2 ℙ | ∃ t : ℝ, t < 0 ∧ x = ζ t })

lemma pcComponentL2_mem_pastSeqSubspace {T : ℝ} (Z : ℤ → PeriodL2 ℙ T) {j n : ℤ} (hjn : j ≤ n)
    (k : ℕ) :
    pcComponentL2 ℙ T (Z j) k ∈ pastSeqSubspace ℙ T Z n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, j, hjn, rfl⟩)

lemma pastSeqSubspace_mono {T : ℝ} (Z : ℤ → PeriodL2 ℙ T) {m n : ℤ} (hmn : m ≤ n) :
    pastSeqSubspace ℙ T Z m ≤ pastSeqSubspace ℙ T Z n :=
  Submodule.topologicalClosure_mono <| Submodule.span_mono fun _ ⟨k, j, hjm, hx⟩ ↦
    ⟨k, j, hjm.trans hmn, hx⟩

private lemma eq_zero_of_continuous_norm_sq_integral_zero {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℂ} (hf : Continuous f) (hint : (∫ u in (0 : ℝ)..T, ‖f u‖ ^ 2) = 0)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) T) :
    f u = 0 := by
  by_contra hne
  have hpos : 0 < ‖f u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcont_norm : Continuous (fun x : ℝ ↦ ‖f x‖ ^ 2) := (hf.norm).pow 2
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_norm.continuousAt
    (‖f u‖ ^ 2 / 2) (by positivity)
  set η := min (δ / 2) (min (u / 2) ((T - u) / 2))
  have hη_pos : 0 < η := by
    have : 0 < u := hu.1
    have : 0 < T - u := sub_pos.mpr hu.2
    positivity
  have hsub : Set.Icc (u - η) (u + η) ⊆ Set.Icc 0 T := by
    intro x hx
    constructor
    · have : η ≤ u / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hx.1, hu.1]
    · have : η ≤ (T - u) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [hx.2, hu.2]
  have hlow : ∀ x ∈ Set.Icc (u - η) (u + η), ‖f u‖ ^ 2 / 2 ≤ ‖f x‖ ^ 2 := by
    intro x hx
    have hdist : dist x u < δ := by
      rw [Real.dist_eq, abs_lt]
      have : η ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2]
    have hdiff := hball hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith [hdiff.1]
  have hle_sub :
      (∫ _ in (u - η)..(u + η), (‖f u‖ ^ 2 / 2)) ≤ ∫ x in (u - η)..(u + η), ‖f x‖ ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont_norm.intervalIntegrable _ _) hlow
  have hle_tot :
      (∫ x in (u - η)..(u + η), ‖f x‖ ^ 2) ≤ ∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hT.le]
    refine setIntegral_mono_set (hcont_norm.integrableOn_Ioc)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hx' := hsub ⟨hx.1.le, hx.2⟩
    refine ⟨?_, hx'.2⟩
    by_contra h0
    have : η ≤ u / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hx.1, hu.1]
  have hconst_pos : 0 < ∫ _ in (u - η)..(u + η), (‖f u‖ ^ 2 / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : 0 < (u + η) - (u - η) := by linarith
    positivity
  linarith

/-- Equality of the past observation subspace $\overline{\mathrm{span}}\{\zeta(t) : t < 0\}$
and the discrete past subspace $H_\zeta(-1)$. -/
theorem pastObsSubspace_eq_pastSeqSubspace_neg_one {T : ℝ} (hT : 0 < T) {ζ : ℝ → ProbL2 ℙ}
    (hζ : Continuous ζ) :
    pastObsSubspace ℙ ζ = pastSeqSubspace ℙ T (periodSliceLp ℙ T hζ) (-1) := by
  have : CompleteSpace (pastObsSubspace ℙ ζ) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (pastSeqSubspace ℙ T (periodSliceLp ℙ T hζ) (-1)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun x ⟨t, ht, hx⟩ ↦ ?_)
      (Submodule.isClosed_topologicalClosure _)
    subst hx
    set M := pastSeqSubspace ℙ T (periodSliceLp ℙ T hζ) (-1)
    have hIoo (j : ℤ) (hj : j ≤ -1) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) T) :
        ζ (u + (j : ℝ) * T) ∈ M := by
      have horth : Mᗮᗮ = M := by
        rw [Submodule.orthogonal_orthogonal_eq_closure]
        exact (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
      rw [← horth, Submodule.mem_orthogonal Mᗮ]
      intro w hw
      let f : ℝ → ℂ := fun v ↦ ⟪w, periodSlice ℙ T ζ j v⟫_ℂ
      have hf_cont : Continuous f :=
        continuous_const.inner (hζ.comp (continuous_id.add continuous_const))
      have hf_coeff (n : ℕ) : fourierCoeffOn hT f (paperFreq n) = 0 := by
        rw [fourierCoeffOn_eq_integral, sub_zero]
        have hint : IntervalIntegrable (fun v : ℝ ↦
            star (fourier (paperFreq n) (v : AddCircle T)) • periodSlice ℙ T ζ j v)
            volume 0 T := by
          refine Continuous.intervalIntegrable ?_ 0 T
          exact (continuous_star.comp ((fourier _).continuous.comp
            (AddCircle.continuous_mk' T))).smul (hζ.comp (continuous_id.add continuous_const))
        have hcomm := (innerSL ℂ w).intervalIntegral_comp_comm hint
        simp only [innerSL_apply_apply] at hcomm
        have hcomp_mem : pcComponentL2 ℙ T (periodSliceLp ℙ T hζ j) n ∈ M :=
          pcComponentL2_mem_pastSeqSubspace ℙ _ hj n
        have hw_orth : ⟪w, pcComponentL2 ℙ T (periodSliceLp ℙ T hζ j) n⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal M w).mp hw _ hcomp_mem)
        rw [pcComponentL2_periodSliceLp ℙ hT hζ, pcComponentFun_def, inner_smul_right,
          ← hcomm] at hw_orth
        have hTpow : ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hT _).ne'
        have hint0 : (∫ v in (0 : ℝ)..T,
            ⟪w, star (fourier (paperFreq n) (v : AddCircle T)) •
              periodSlice ℙ T ζ j v⟫_ℂ) = 0 :=
          (mul_eq_zero.mp hw_orth).resolve_left hTpow
        have hint_eq : (∫ v in (0 : ℝ)..T,
            fourier (-paperFreq n) (v : AddCircle T) • f v) = 0 := by
          rw [← hint0]
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          rw [inner_smul_right, fourier_neg, RCLike.star_def, smul_eq_mul]
        rw [hint_eq, smul_zero]
      have hparseval := hasSum_sq_fourierCoeffOn hT (continuous_memLp_periodMeasure hf_cont)
      have hzero_sum : HasSum (fun m : ℤ ↦ ‖fourierCoeffOn hT f m‖ ^ 2) 0 := by
        refine hasSum_zero.congr_fun fun m ↦ ?_
        have hm : m = paperFreq (paperFreq.symm m) := (paperFreq.apply_symm_apply m).symm
        rw [hm, hf_coeff]
        simp
      have hint_zero : (∫ v in (0 : ℝ)..T, ‖f v‖ ^ 2) = 0 := by
        have heq := hparseval.unique hzero_sum
        have hTinv : T⁻¹ ≠ 0 := inv_ne_zero hT.ne'
        rw [sub_zero, smul_eq_mul] at heq
        exact (mul_eq_zero.mp heq).resolve_left hTinv
      exact eq_zero_of_continuous_norm_sq_integral_zero hT hf_cont hint_zero hu
    let j : ℤ := ⌊t / T⌋
    have hj_neg : j ≤ -1 := by
      have htT : t / T < (0 : ℤ) := by rw [Int.cast_zero]; exact div_neg_of_neg_of_pos ht hT
      exact Int.le_sub_one_of_lt (Int.floor_lt.mpr htT)
    let u₀ : ℝ := t - (j : ℝ) * T
    have hu₀_nonneg : 0 ≤ u₀ := by
      have : (j : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
      dsimp [u₀]; linarith
    have hu₀_lt : u₀ < T := by
      have : t < ((j : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
      dsimp [u₀]; linarith
    let seq : ℕ → ProbL2 ℙ := fun m ↦
      ζ (((1 - 1 / ((m : ℝ) + 2)) * u₀ + (1 / ((m : ℝ) + 2)) * (T / 2)) + (j : ℝ) * T)
    have hseq_mem (m : ℕ) : seq m ∈ M := by
      refine hIoo j hj_neg _ ⟨?_, ?_⟩
      · have hm : 0 < (m : ℝ) + 2 := by positivity
        have h1 : 0 < 1 / ((m : ℝ) + 2) := one_div_pos.mpr hm
        have h2 : 0 ≤ 1 - 1 / ((m : ℝ) + 2) := by
          rw [sub_nonneg, div_le_one hm]; linarith
        nlinarith
      · have hm : 0 < (m : ℝ) + 2 := by positivity
        have h1 : 0 < 1 / ((m : ℝ) + 2) := one_div_pos.mpr hm
        have h2 : 0 ≤ 1 - 1 / ((m : ℝ) + 2) := by
          rw [sub_nonneg, div_le_one hm]; linarith
        nlinarith
    have hseq_lim : Tendsto seq atTop (nhds (ζ t)) := by
      have ht_eq : u₀ + (j : ℝ) * T = t := by dsimp [u₀]; ring
      rw [← ht_eq]
      refine hζ.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (nhds (0 : ℝ)) := by
        have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.comp (tendsto_add_atTop_nat 1)
        refine h2.congr fun m ↦ ?_
        dsimp; push_cast; ring
      have hlim : Tendsto
          (fun m : ℕ ↦ ((1 - 1 / ((m : ℝ) + 2)) * u₀ + (1 / ((m : ℝ) + 2)) * (T / 2)) +
            (j : ℝ) * T)
          atTop (nhds ((((1 : ℝ) - (0 : ℝ)) * u₀ + (0 : ℝ) * (T / 2)) + (j : ℝ) * T)) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul (tendsto_const_nhds (x := u₀))).add
          (h0.mul (tendsto_const_nhds (x := T / 2))) |>.add (tendsto_const_nhds (x := (j : ℝ) * T))
      simpa using hlim
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hseq_lim
      (Filter.Eventually.of_forall hseq_mem)
  · refine Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun x ⟨k, j, hj, hx⟩ ↦ ?_)
      (Submodule.isClosed_topologicalClosure _)
    subst hx
    set O := pastObsSubspace ℙ ζ
    have hzero_O : ζ 0 ∈ O := by
      have h0 : Tendsto (fun m : ℕ ↦ -(1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds (0 : ℝ)) := by
        have h1 : Tendsto (fun m : ℕ ↦ -(1 / ((m : ℝ) + 1))) atTop (nhds (-(0 : ℝ))) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.neg
        rw [neg_zero] at h1
        refine h1.congr fun m ↦ ?_
        ring
      have hlim : Tendsto (fun m : ℕ ↦ ζ (-(1 : ℝ) / ((m : ℝ) + 1))) atTop (nhds (ζ 0)) :=
        hζ.continuousAt.tendsto.comp h0
      refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun m ↦ ?_)
      refine Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨-(1 : ℝ) / ((m : ℝ) + 1), ?_, rfl⟩)
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact div_neg_of_neg_of_pos (by norm_num) this
    have horth : Oᗮᗮ = O := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      exact (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
    rw [← horth, SetLike.mem_coe, Submodule.mem_orthogonal]
    intro w hw
    rw [pcComponentL2_periodSliceLp ℙ hT hζ, pcComponentFun_def, inner_smul_right]
    have hint : IntervalIntegrable (fun u : ℝ ↦
        star (fourier (paperFreq k) (u : AddCircle T)) • periodSlice ℙ T ζ j u)
        volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      exact (continuous_star.comp ((fourier _).continuous.comp
        (AddCircle.continuous_mk' T))).smul (hζ.comp (continuous_id.add continuous_const))
    have hcomm := (innerSL ℂ w).intervalIntegral_comp_comm hint
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    have hzero : (∫ u in (0 : ℝ)..T,
        ⟪w, star (fourier (paperFreq k) (u : AddCircle T)) •
          periodSlice ℙ T ζ j u⟫_ℂ) = 0 := by
      rw [intervalIntegral.integral_congr fun u hu ↦ ?_, intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hT.le] at hu
      have ht_le : u + (j : ℝ) * T ≤ 0 := by
        have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj
        nlinarith [hu.2]
      have hmem : periodSlice ℙ T ζ j u ∈ O := by
        rcases lt_or_eq_of_le ht_le with ht_neg | ht_eq
        · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, ht_neg, rfl⟩)
        · rw [periodSlice, ht_eq]; exact hzero_O
      rw [inner_smul_right, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal O w).mp hw _ hmem),
        mul_zero]
    rw [hzero, mul_zero]

/-- Definition 2 (`ozn` 2, line 132): a stationary sequence $\{Z_j\}_{j \in \mathbb{Z}}$ is
regular if $\bigcap_{n \in \mathbb{Z}} H_Z(n) = \{0\}$. -/
def IsRegularSeq (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) : Prop :=
  (⨅ n : ℤ, pastSeqSubspace ℙ T Z n) = ⊥

lemma IsRegularSeq_def (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) :
    IsRegularSeq ℙ T Z = ((⨅ n : ℤ, pastSeqSubspace ℙ T Z n) = ⊥) := rfl

/-- Definition 2 (`ozn` 2, line 133): a stationary sequence $\{Z_j\}_{j \in \mathbb{Z}}$ is
singular if $\bigcap_{n \in \mathbb{Z}} H_Z(n) = H_Z$. -/
def IsSingularSeq (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) : Prop :=
  (⨅ n : ℤ, pastSeqSubspace ℙ T Z n) = totalSeqSubspace ℙ T Z

lemma IsSingularSeq_def (T : ℝ) (Z : ℤ → PeriodL2 ℙ T) :
    IsSingularSeq ℙ T Z =
      ((⨅ n : ℤ, pastSeqSubspace ℙ T Z n) = totalSeqSubspace ℙ T Z) := rfl

/-- The class $\mathbf{Y}_R$ of regular stationary $L_2([0, T); H)$-valued sequences satisfying
$\|\zeta_j\|_H^2 \le P$ (line 180). -/
def regularStationarySeqSet (P T : ℝ) : Set (ℤ → PeriodL2 ℙ T) :=
  { Z | Z ∈ admissibleStationarySeqSet ℙ P T ∧ IsRegularSeq ℙ T Z }

end Papers.arxiv_2510_14033
