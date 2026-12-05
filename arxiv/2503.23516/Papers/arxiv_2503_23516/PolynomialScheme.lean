module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.Existence
public import Papers.arxiv_2503_23516.IterativeSolvability
public import Papers.arxiv_2503_23516.PolyInterval
public import Papers.arxiv_2503_23516.UniformBounds

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equal-Order Polynomial Finite-Element Spaces and Joint Scheme Solvability

Formalizes global-in-time discrete trajectory existence, abstract equal-order `(S, S, S)` scheme
solvability and stability, the polynomial finite-element realization
`Φ_h × M_h × Σ_h = ℙ_k × ℙ_k × ℙ_k` on `(0, 1)` for all `k ≥ 0`, and a non-constant `ℙ_1`
joint non-vacuity witness simultaneously inhabiting all existence, energy-stability,
mass-conservation, uniform `L²`-bound, and iterative-solvability theorems under standard Lean
axioms.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Global trajectory existence & equal-order `(S, S, S)` scheme properties**:
  `exists_solvesFullyDiscreteSeq`, `equalOrder_scheme_properties`,
  `equalOrder_energy_and_l2_bounds`.
- **Equal-order polynomial finite-element spaces `polyLeSubmodule k` (`ℙ_k`) on `(0, 1)`**:
  `unitIntervalOpens_isBounded`, `w1pOfPolyL_injective`, `finrank_polyLeSubmodule`,
  `polyLeSubmodule_step_and_seq_existence`, `polyLeSubmodule_existsUnique_iterative_step`,
  `polyLeSubmodule_existsUnique_iterative_step_g0_zero`, `polyLeSubmodule_uniform_l2_bounds`.
- **Non-constant `ℙ_1` finite-element joint witnesses (`polyLeSubmodule 1`)**:
  `X_sub_half_mem_polyLeSubmodule_one`, `smul_X_sub_half_mem_polyLeSubmodule_one`,
  `polyP1Phi0`, `polyP1Phi0_def`, `coe_polyP1Phi0`, `polyP1Sigma0`, `polyP1Sigma0_def`,
  `coe_polyP1Sigma0`, `polyLeSubmodule_one_init_compatibility`,
  `polyLeSubmodule_one_pos_g0_witness`, `polyLeSubmodule_one_neg_g0_critical_dt_witness`,
  `polyLeSubmodule_one_joint_witness`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.2 (Lemma 3.3 `\label{lem:stabilityandconservation}`, lines 478--550; Corollary 3.4,
  `\label{eq:uni-bd}`, lines 557--590; Lemma 3.5 `\label{Lem_tem}` & Lemma 3.6
  `\label{eq:eq-scheme}`, lines 595--880)**:
  `exists_solvesFullyDiscreteSeq`, `equalOrder_scheme_properties`,
  `equalOrder_energy_and_l2_bounds`.
- **Section 3.3, Remark 3.11 on `ℙ_k × ℙ_k × ℙ_k` discrete spaces (lines 1090--1098) combined
  with Lemma 3.8 (`\label{lem:iterativealgorithm}`, lines 935--1077) and Remark 3.9
  (lines 1079--1081)**:
  `finrank_polyLeSubmodule`, `polyLeSubmodule_step_and_seq_existence`,
  `polyLeSubmodule_existsUnique_iterative_step`,
  `polyLeSubmodule_existsUnique_iterative_step_g0_zero`, `polyLeSubmodule_uniform_l2_bounds`,
  `polyLeSubmodule_one_init_compatibility`, `polyLeSubmodule_one_joint_witness`.

## Formalization notes

1. **Section 3.3, Remark 3.11 on `ℙ_k × ℙ_k × ℙ_k` (`ME_GTCNSS.tex`, lines 1090--1098)**:
   The Remark observes that equal-order polynomial spaces `Φ_h × M_h × Σ_h = ℙ_k × ℙ_k × ℙ_k`
   (`k ≥ 0`) satisfy the subspace compatibility requirements `1 ∈ M_h`, `1 ∈ Φ_h`, `Φ_h ≤ M_h`,
   and `Φ_h ≤ Σ_h` (together with finite-dimensionality and `L^∞` regularity on bounded domains).
   Applying Lemma 3.3, Corollary 3.4, Lemma 3.6, and Lemma 3.8 on `ℙ_k × ℙ_k × ℙ_k` still
   uses the standing bounded convex domain and parameter-positivity assumptions together with
   the repaired hypotheses documented in `FullyDiscreteScheme`, `UniformBounds`, `Existence`, and
   `IterativeSolvability`, including step-0 curvature compatibility `(σ^0, σbar) = (∇φ^0, ∇σbar)`
   for the step-`0` discrete energy identity (realized explicitly on non-constant `ℙ_1` data in
   `polyLeSubmodule_one_init_compatibility` and `polyLeSubmodule_one_joint_witness`).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2503_23516

local instance instIsFiniteMeasureUnitIntervalPolynomialScheme :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  unitIntervalOpens_coe.symm ▸ Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Inductive trajectory existence and equal-order `(S, S, S)` scheme properties -/

section EqualOrderScheme

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]

/-- Inductive global-in-time trajectory existence for the fully discrete scheme from arbitrary
initial data `(φ0, μ0, σ0)` on finite-dimensional subspaces `(Phi_h, M_h, Sigma_h)` over a
preconnected finite-measure open domain `Omega` with `W1p.const 1 ∈ M_h` and
`Phi_h ⊆ L^∞(Omega)`. -/
theorem exists_solvesFullyDiscreteSeq
    {h0 β g2 g0 lam M dt : ℝ}
    (hβ : 0 < β) (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h] [FiniteDimensional ℝ M_h] [FiniteDimensional ℝ Sigma_h]
    (hconstM : (W1p.const 1 : W1p mu Omega 2) ∈ M_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ0 : Phi_h) (μ0 : M_h) (σ0 : Sigma_h) :
    ∃ (φ : ℕ → Phi_h) (μ : ℕ → M_h) (σ : ℕ → Sigma_h),
      φ 0 = φ0 ∧ μ 0 = μ0 ∧ σ 0 = σ0 ∧
      SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ := by
  have hstep (s : Phi_h × M_h × Sigma_h) :
      ∃ next : Phi_h × M_h × Sigma_h,
        SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
          s.1 s.2.1 s.2.2 next.1 next.2.1 next.2.2 := by
    obtain ⟨φ1, μ1, σ1, hs⟩ := exists_fullyDiscrete_step hβ hg2 hlam hM hdt hconn
      hconstM hPhi s.1 s.2.1 s.2.2
    exact ⟨(φ1, μ1, σ1), hs⟩
  let seq : ℕ → Phi_h × M_h × Sigma_h :=
    Nat.rec (φ0, μ0, σ0) fun _ s ↦ (hstep s).choose
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2,
    rfl, rfl, rfl, fun n ↦ ?_⟩
  exact (hstep (seq n)).choose_spec

/-- Joint global trajectory existence, discrete mass conservation, telescoping energy dissipation,
and unique Picard iterative solvability on any equal-order finite-element triple `(S, S, S)` with
`[FiniteDimensional ℝ S]`, `W1p.const 1 ∈ S`, and `S ⊆ L^∞(Omega)` over a preconnected open set
`Omega`. -/
theorem equalOrder_scheme_properties
    {h0 β g2 g0 lam M dt : ℝ}
    (hβ : 0 < β) (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hconn : IsPreconnected (Omega : Set F))
    (S : Submodule ℝ (W1p mu Omega 2)) [FiniteDimensional ℝ S]
    (hconst : (W1p.const 1 : W1p mu Omega 2) ∈ S)
    (hS : ∀ u ∈ S, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) :
    (∀ φ0 μ0 σ0 : S,
      ∃ φ μ σ : ℕ → S,
        φ 0 = φ0 ∧ μ 0 = μ0 ∧ σ 0 = σ0 ∧
        SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt S S S φ μ σ) ∧
    (∀ φ μ σ : ℕ → S,
      SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt S S S φ μ σ →
      ∀ n : ℕ,
        ∫ x in (Omega : Set F), W1p.value (φ n : W1p mu Omega 2) x ∂mu =
          ∫ x in (Omega : Set F), W1p.value (φ 0 : W1p mu Omega 2) x ∂mu) ∧
    (∀ φ μ σ : ℕ → S,
      (∀ σbar : S,
        l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar) →
      SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt S S S φ μ σ →
      ∀ n : ℕ,
        freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 1)) (σ (n + 1)) +
          M * dt * ∑ l ∈ Finset.range (n + 1),
            ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2 =
          freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0)) ∧
    ((0 ≤ g0 ∨ dt ≤ 3 * lam ^ 2 / (2 * |g0| ^ 3 * M)) →
      ∀ φ_n μ_n σ_n φ_l : S,
        ∃! sol : S × S × S,
          SolvesIterativeStep h0 β g2 g0 lam M dt S S S
            φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2) :=
  ⟨exists_solvesFullyDiscreteSeq hβ hg2 hlam hM hdt hconn hconst hS,
    fun _ _ _ hseq ↦ fullyDiscrete_mass_conservation_seq hconst hdt.ne' hseq,
    fun _ _ _ hcompat0 hseq ↦ fullyDiscrete_energy_telescope hS hdt.ne' hcompat0 hseq,
    fun hcond φ_n μ_n σ_n φ_l ↦ existsUnique_iterative_step hg2 hlam hM hdt hcond hconn
      hconst le_rfl le_rfl hS φ_n μ_n σ_n φ_l⟩

/-- Stepwise energy-dissipation laws and uniform `L²` stability bounds along any trajectory
solving `SolvesFullyDiscreteSeq` on an equal-order subspace `(S, S, S)` with `W1p.const 1 ∈ S`
and `S ⊆ L^∞(Omega)`. -/
theorem equalOrder_energy_and_l2_bounds
    {h0 β g2 g0 lam M dt : ℝ}
    (hβ : 0 < β) (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 ≤ M) (hdt : 0 < dt)
    {S : Submodule ℝ (W1p mu Omega 2)}
    (hconst : (W1p.const 1 : W1p mu Omega 2) ∈ S)
    (hS : ∀ u ∈ S, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ μ σ : ℕ → S}
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt S S S φ μ σ) :
    (∀ n : ℕ,
      (1 / dt) * (freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 2)) (σ (n + 2)) -
          freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 1)) (σ (n + 1))) +
        M * ‖W1p.gradient (halfAvg (μ (n + 2) : W1p mu Omega 2) (μ (n + 1)))‖ ^ 2 = 0) ∧
    ((∀ σbar : S,
        l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar) →
      (1 / dt) * (freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 1) (σ 1) -
          freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0)) +
        M * ‖W1p.gradient (halfAvg (μ 1 : W1p mu Omega 2) (μ 0))‖ ^ 2 = 0) ∧
    (∀ {E0 : ℝ},
      (∀ σbar : S,
        l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar) →
      freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) ≤ E0 →
      ∀ n : ℕ,
        ‖W1p.value (φ (n + 1) : W1p mu Omega 2)‖ ^ 2 ≤
          E0 + β * (f0CoerciveShift h0 +
            (max 1 (2 * ((|g0| * (|g0| + 1)) / (4 * lam) + 1) / (3 * β))) ^ 3) *
            mu.real (Omega : Set F)) ∧
    (∀ {C_P E0 : ℝ},
      0 ≤ C_P →
      (∀ u ∈ zeroMeanSubmodule mu Omega 2, ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖) →
      0 ≤ h0 → 0 ≤ g0 →
      (∀ σbar : S,
        l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar) →
      freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) ≤ E0 →
      ∀ n : ℕ,
        ‖W1p.value ((φ (n + 1) : W1p mu Omega 2) -
            W1p.const (meanL (φ 0 : W1p mu Omega 2)))‖ ^ 2 ≤
          2 * C_P ^ 4 * lam⁻¹ * E0) :=
  ⟨fullyDiscrete_energy_law_succ hS hdt.ne' hseq,
    fun hcompat0 ↦ fullyDiscrete_energy_law hS hdt.ne' hcompat0 (hseq 0),
    fun hcompat0 hE0 ↦ fullyDiscrete_uniform_l2_bound_general_g0 hβ hg2 hlam hM hdt le_rfl hS
      hcompat0 hseq hE0,
    fun hCP hP hh0 hg0 hcompat0 hE0 ↦ fullyDiscrete_uniform_l2_bound_sub_mean hCP hP hh0 hβ.le
      hg2 hg0 hlam hM hdt hconst hconst le_rfl hS hcompat0 hseq hE0⟩

end EqualOrderScheme

/-! ### Equal-order polynomial finite-element spaces `polyLeSubmodule k` (`ℙ_k`) on `(0, 1)` -/

section PolynomialSpaces

/-- Metric boundedness of `unitIntervalOpens = (0, 1) ⊆ ℝ`. -/
theorem unitIntervalOpens_isBounded :
    Bornology.IsBounded (unitIntervalOpens : Set ℝ) := by
  rw [unitIntervalOpens_coe]
  exact Metric.isBounded_Ioo 0 1

/-- Injectivity of the polynomial-to-Sobolev linear embedding `w1pOfPolyL` on `(0, 1)`. -/
theorem w1pOfPolyL_injective : Function.Injective w1pOfPolyL := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [w1pOfPolyL_apply] at hp
  have hv0 : W1p.value (w1pOfPoly p) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
      fun _ ↦ (0 : ℝ) := by
    rw [hp, ← W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hae : (fun x : ℝ ↦ p.eval x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
    rw [← unitIntervalOpens_coe]
    filter_upwards [value_w1pOfPoly_ae p, hv0] with x hx1 hx2
    exact hx1.symm.trans hx2
  have heq := Measure.eqOn_Ioo_of_ae_eq (μ := volume) hae p.continuous.continuousOn
    continuousOn_const
  exact Polynomial.eq_zero_of_infinite_isRoot p ((Set.Ioo_infinite zero_lt_one).mono fun x hx ↦
    heq hx)

/-- Exact dimension `Module.finrank ℝ (polyLeSubmodule k) = k + 1` of the degree-`≤ k`
polynomial finite-element subspace on `(0, 1)`. -/
theorem finrank_polyLeSubmodule (k : ℕ) :
    Module.finrank ℝ (polyLeSubmodule k) = k + 1 := by
  rw [polyLeSubmodule_def, ← Polynomial.degreeLT_succ_eq_degreeLE]
  have heq := ((Submodule.equivMapOfInjective w1pOfPolyL w1pOfPolyL_injective
    (Polynomial.degreeLT ℝ (k + 1))).symm.trans (Polynomial.degreeLTEquiv ℝ (k + 1))).finrank_eq
  rwa [Module.finrank_fin_fun] at heq

/-- Single-step existence, global-in-time trajectory existence, discrete mass conservation, and
telescoping energy dissipation on equal-order polynomial finite-element spaces
`polyLeSubmodule k` (`ℙ_k × ℙ_k × ℙ_k`) on `(0, 1)` for every polynomial degree `k : ℕ`. -/
theorem polyLeSubmodule_step_and_seq_existence
    (k : ℕ) {h0 β g2 g0 lam M dt : ℝ}
    (hβ : 0 < β) (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt) :
    (∀ φ_n μ_n σ_n : polyLeSubmodule k,
      ∃ φ_next μ_next σ_next : polyLeSubmodule k,
        SolvesFullyDiscreteStep h0 β g2 g0 lam M dt
          (polyLeSubmodule k) (polyLeSubmodule k) (polyLeSubmodule k)
          φ_n μ_n σ_n φ_next μ_next σ_next) ∧
    (∀ φ0 μ0 σ0 : polyLeSubmodule k,
      ∃ φ μ σ : ℕ → polyLeSubmodule k,
        φ 0 = φ0 ∧ μ 0 = μ0 ∧ σ 0 = σ0 ∧
        SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt
          (polyLeSubmodule k) (polyLeSubmodule k) (polyLeSubmodule k) φ μ σ) ∧
    (∀ φ μ σ : ℕ → polyLeSubmodule k,
      SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt
        (polyLeSubmodule k) (polyLeSubmodule k) (polyLeSubmodule k) φ μ σ →
      ∀ n : ℕ,
        ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (φ n : W1p volume unitIntervalOpens 2) x ∂volume =
          ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (φ 0 : W1p volume unitIntervalOpens 2) x ∂volume) ∧
    (∀ φ μ σ : ℕ → polyLeSubmodule k,
      (∀ σbar : polyLeSubmodule k,
        l2Inner (σ 0 : W1p volume unitIntervalOpens 2) σbar =
          l2GradInner (φ 0 : W1p volume unitIntervalOpens 2) σbar) →
      SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt
        (polyLeSubmodule k) (polyLeSubmodule k) (polyLeSubmodule k) φ μ σ →
      ∀ n : ℕ,
        freeEnergyW1p h0 β g2 g0 lam volume unitIntervalOpens (φ (n + 1)) (σ (n + 1)) +
          M * dt * ∑ l ∈ Finset.range (n + 1),
            ‖W1p.gradient (halfAvg (μ (l + 1) : W1p volume unitIntervalOpens 2) (μ l))‖ ^ 2 =
          freeEnergyW1p h0 β g2 g0 lam volume unitIntervalOpens (φ 0) (σ 0)) := by
  have hprop := equalOrder_scheme_properties (h0 := h0) (g0 := g0) hβ hg2 hlam hM hdt
    unitIntervalOpens_convex.isPreconnected (polyLeSubmodule k) (const_mem_polyLeSubmodule k 1)
    (polyLeSubmodule_memLp_top k)
  exact ⟨exists_fullyDiscrete_step_convex hβ hg2 hlam hM hdt unitIntervalOpens_convex
      (const_mem_polyLeSubmodule k 1) (polyLeSubmodule_memLp_top k),
    hprop.1, hprop.2.1, hprop.2.2.1⟩

/-- Unique solvability of each Picard linear iteration `SolvesIterativeStep` on equal-order
polynomial spaces `polyLeSubmodule k × polyLeSubmodule k × polyLeSubmodule k` for every degree
`k : ℕ` whenever `0 ≤ g0 ∨ dt ≤ 3 * lam ^ 2 / (2 * |g0| ^ 3 * M)`. -/
theorem polyLeSubmodule_existsUnique_iterative_step
    (k : ℕ) {h0 β g2 g0 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hcond : 0 ≤ g0 ∨ dt ≤ 3 * lam ^ 2 / (2 * |g0| ^ 3 * M))
    (φ_n μ_n σ_n φ_l : polyLeSubmodule k) :
    ∃! sol : polyLeSubmodule k × polyLeSubmodule k × polyLeSubmodule k,
      SolvesIterativeStep h0 β g2 g0 lam M dt
        (polyLeSubmodule k) (polyLeSubmodule k) (polyLeSubmodule k)
        φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2 :=
  existsUnique_iterative_step_convex hg2 hlam hM hdt hcond unitIntervalOpens_convex
    (const_mem_polyLeSubmodule k 1) le_rfl le_rfl (polyLeSubmodule_memLp_top k)
    φ_n μ_n σ_n φ_l

/-- Unconditional unique iterative solvability for all `dt > 0` when `g0 = 0` on equal-order
polynomial spaces `polyLeSubmodule k` for every degree `k : ℕ`. -/
theorem polyLeSubmodule_existsUnique_iterative_step_g0_zero
    (k : ℕ) {h0 β g2 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (φ_n μ_n σ_n φ_l : polyLeSubmodule k) :
    ∃! sol : polyLeSubmodule k × polyLeSubmodule k × polyLeSubmodule k,
      SolvesIterativeStep h0 β g2 0 lam M dt
        (polyLeSubmodule k) (polyLeSubmodule k) (polyLeSubmodule k)
        φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2 :=
  polyLeSubmodule_existsUnique_iterative_step k hg2 hlam hM hdt (Or.inl le_rfl) φ_n μ_n σ_n φ_l

/-- Degree-uniform `L²` stability bounds on `polyLeSubmodule k` (`k : ℕ`) over `(0, 1)`, covering
both the general `g0 : ℝ` degree-6 coercivity bound and the `0 ≤ g0` zero-mean / mean-subtracted
Poincaré bounds with a single domain constant `C_P ≥ 0` independent of `k`, `dt`, and `n`. -/
theorem polyLeSubmodule_uniform_l2_bounds :
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      ∀ (k : ℕ) {h0 β g2 g0 lam M dt E0 : ℝ} {φ μ σ : ℕ → polyLeSubmodule k},
        0 < β → 0 ≤ g2 → 0 < lam → 0 ≤ M → 0 < dt →
        (∀ σbar : polyLeSubmodule k,
          l2Inner (σ 0 : W1p volume unitIntervalOpens 2) σbar =
            l2GradInner (φ 0 : W1p volume unitIntervalOpens 2) σbar) →
        SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt
          (polyLeSubmodule k) (polyLeSubmodule k) (polyLeSubmodule k) φ μ σ →
        freeEnergyW1p h0 β g2 g0 lam volume unitIntervalOpens (φ 0) (σ 0) ≤ E0 →
        (∀ n : ℕ,
          ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
            E0 + β * (f0CoerciveShift h0 +
              (max 1 (2 * ((|g0| * (|g0| + 1)) / (4 * lam) + 1) / (3 * β))) ^ 3) *
              volume.real (unitIntervalOpens : Set ℝ)) ∧
        (0 ≤ h0 → 0 ≤ g0 → ∀ n : ℕ,
          ‖W1p.value ((φ (n + 1) : W1p volume unitIntervalOpens 2) -
              W1p.const (meanL (φ 0 : W1p volume unitIntervalOpens 2)))‖ ^ 2 ≤
            2 * C_P ^ 4 * lam⁻¹ * E0) ∧
        (0 ≤ h0 → 0 ≤ g0 → meanL (φ 0 : W1p volume unitIntervalOpens 2) = 0 → ∀ n : ℕ,
          ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
            2 * C_P ^ 4 * lam⁻¹ * E0) := by
  obtain ⟨C_P, hCP, hPW⟩ :=
    exists_norm_value_sub_const_le_of_convex (mu := volume) (p := 2)
      unitIntervalOpens_convex unitIntervalOpens_isBounded
  have hPoincare : ∀ u ∈ zeroMeanSubmodule volume unitIntervalOpens 2,
      ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖ := by
    intro u hu
    have hm : meanL u = 0 := by
      rw [meanL_apply]; exact (mem_zeroMeanSubmodule_iff u).mp hu
    have hbd := (hPW u).2
    have hcz : Lp.const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (0 : ℝ) = 0 :=
      map_zero (Lp.constₗ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) ℝ)
    rwa [hm, hcz, sub_zero] at hbd
  refine ⟨C_P, hCP, ?_⟩
  intro k h0 β g2 g0 lam M dt E0 φ μ σ hβ hg2 hlam hM hdt hcompat0 hseq hE0
  refine ⟨?_, ?_, ?_⟩
  · exact fullyDiscrete_uniform_l2_bound_general_g0 hβ hg2 hlam hM hdt le_rfl
      (polyLeSubmodule_memLp_top k) hcompat0 hseq hE0
  · intro hh0 hg0
    exact fullyDiscrete_uniform_l2_bound_sub_mean hCP hPoincare hh0 hβ.le hg2 hg0 hlam hM hdt
      (const_mem_polyLeSubmodule k 1) (const_mem_polyLeSubmodule k 1) le_rfl
      (polyLeSubmodule_memLp_top k) hcompat0 hseq hE0
  · intro hh0 hg0 hmean0
    exact fullyDiscrete_uniform_l2_bound_of_zeroMean hCP hPoincare hh0 hβ.le hg2 hg0 hlam hM hdt
      (const_mem_polyLeSubmodule k 1) le_rfl (polyLeSubmodule_memLp_top k) hcompat0 hmean0 hseq
      hE0

end PolynomialSpaces

/-! ### Non-constant `ℙ_1` finite-element joint witness on `polyLeSubmodule 1` -/

section LinearFEMWitness

private lemma poly_eq_C_add_C_mul_X_of_mem_degreeLE_one {q : Polynomial ℝ}
    (hq : q ∈ Polynomial.degreeLE ℝ 1) :
    q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
  have hdeg : q.degree ≤ ((1 : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLE.mp hq
  ext (_ | _ | m)
  · simp
  · simp
  · have hlt : q.degree < ((m + 2 : ℕ) : WithBot ℕ) :=
      hdeg.trans_lt (WithBot.coe_lt_coe.mpr (Nat.one_lt_succ_succ m))
    simp [Polynomial.coeff_eq_zero_of_degree_lt hlt]

/-- Membership of the centered linear polynomial `w1pOfPoly (X - C (1 / 2))` in
`polyLeSubmodule 1`. -/
theorem X_sub_half_mem_polyLeSubmodule_one :
    w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ∈ polyLeSubmodule 1 :=
  polyLeSubmodule_one_nonconst_witness.1

/-- Membership of `w1pOfPoly (c • (X - C (1 / 2)))` in `polyLeSubmodule 1` for every `c : ℝ`. -/
theorem smul_X_sub_half_mem_polyLeSubmodule_one (c : ℝ) :
    w1pOfPoly (c • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))) ∈ polyLeSubmodule 1 := by
  rw [w1pOfPoly_smul]
  exact (polyLeSubmodule 1).smul_mem c X_sub_half_mem_polyLeSubmodule_one

/-- Non-constant centered linear initial phase field `x - 1 / 2` in `polyLeSubmodule 1`. -/
def polyP1Phi0 : polyLeSubmodule 1 :=
  ⟨w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ)), X_sub_half_mem_polyLeSubmodule_one⟩

/-- Definitional unfolding of `polyP1Phi0`. -/
theorem polyP1Phi0_def :
    polyP1Phi0 =
      ⟨w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ)),
        X_sub_half_mem_polyLeSubmodule_one⟩ :=
  rfl

/-- Coercion of `polyP1Phi0` to `W^{1,2}((0, 1))`. -/
theorem coe_polyP1Phi0 :
    (polyP1Phi0 : W1p volume unitIntervalOpens 2) =
      w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) :=
  rfl

/-- Exact discrete-Laplacian-compatible auxiliary initial field `12 (x - 1 / 2)` in
`polyLeSubmodule 1` associated with `polyP1Phi0`. -/
def polyP1Sigma0 : polyLeSubmodule 1 :=
  ⟨w1pOfPoly ((12 : ℝ) • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))),
    smul_X_sub_half_mem_polyLeSubmodule_one 12⟩

/-- Definitional unfolding of `polyP1Sigma0`. -/
theorem polyP1Sigma0_def :
    polyP1Sigma0 =
      ⟨w1pOfPoly ((12 : ℝ) • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))),
        smul_X_sub_half_mem_polyLeSubmodule_one 12⟩ :=
  rfl

/-- Coercion of `polyP1Sigma0` to `W^{1,2}((0, 1))`. -/
theorem coe_polyP1Sigma0 :
    (polyP1Sigma0 : W1p volume unitIntervalOpens 2) =
      w1pOfPoly ((12 : ℝ) • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))) :=
  rfl

/-- Exact properties of the non-constant zero-mean `ℙ_1` initial phase field `polyP1Phi0` and
its compatible auxiliary partner `polyP1Sigma0` on `polyLeSubmodule 1`: `polyP1Phi0` is
non-constant with nonzero weak gradient and zero mean, `polyP1Sigma0` is nonzero, and
`(polyP1Sigma0, σbar) = (∇polyP1Phi0, ∇σbar)` holds for every `σbar ∈ polyLeSubmodule 1`. -/
theorem polyLeSubmodule_one_init_compatibility :
    (polyP1Phi0 : W1p volume unitIntervalOpens 2) ∉
      constSubmodule volume unitIntervalOpens 2 ∧
    W1p.gradient (polyP1Phi0 : W1p volume unitIntervalOpens 2) ≠ 0 ∧
    (polyP1Sigma0 : W1p volume unitIntervalOpens 2) ≠ 0 ∧
    meanL (polyP1Phi0 : W1p volume unitIntervalOpens 2) = 0 ∧
    (∀ σbar : polyLeSubmodule 1,
      l2Inner (polyP1Sigma0 : W1p volume unitIntervalOpens 2) σbar =
        l2GradInner (polyP1Phi0 : W1p volume unitIntervalOpens 2) σbar) := by
  let pφ0 : Polynomial ℝ := Polynomial.X - Polynomial.C (1 / 2 : ℝ)
  have hgrad_sq : ‖W1p.gradient (polyP1Phi0 : W1p volume unitIntervalOpens 2)‖ ^ 2 = 1 := by
    rw [← l2GradInner_self_eq_norm_sq, coe_polyP1Phi0, l2GradInner_w1pOfPoly]
    simp
  have hgrad_ne : W1p.gradient (polyP1Phi0 : W1p volume unitIntervalOpens 2) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hgrad_sq
    norm_num at hgrad_sq
  have hmean0 : meanL (polyP1Phi0 : W1p volume unitIntervalOpens 2) = 0 := by
    rw [coe_polyP1Phi0, meanL_w1pOfPoly]
    have hfun : (fun x : ℝ ↦ pφ0.eval x) = fun x : ℝ ↦
        0 * (x - 1 / 2) ^ 6 + 0 * (x - 1 / 2) ^ 5 + 0 * (x - 1 / 2) ^ 4 +
          0 * (x - 1 / 2) ^ 3 + 0 * (x - 1 / 2) ^ 2 + 1 * (x - 1 / 2) + 0 := by
      ext x; simp [pφ0]
    change ∫ x in (0 : ℝ)..1, pφ0.eval x = 0
    rw [hfun, intervalIntegral_poly_sub_half]
    norm_num
  have hcompat : ∀ σbar : polyLeSubmodule 1,
      l2Inner (polyP1Sigma0 : W1p volume unitIntervalOpens 2) σbar =
        l2GradInner (polyP1Phi0 : W1p volume unitIntervalOpens 2) σbar := by
    intro σbar
    obtain ⟨q, hq, hq_eq⟩ :=
      (mem_polyLeSubmodule_iff 1 (σbar : W1p volume unitIntervalOpens 2)).mp σbar.2
    rw [coe_polyP1Sigma0, coe_polyP1Phi0, ← hq_eq, l2Inner_w1pOfPoly, l2GradInner_w1pOfPoly,
      poly_eq_C_add_C_mul_X_of_mem_degreeLE_one hq]
    let a : ℝ := q.coeff 0
    let b : ℝ := q.coeff 1
    have hlhs :
        (fun x : ℝ ↦ ((12 : ℝ) • pφ0 * (Polynomial.C a + Polynomial.C b * Polynomial.X)).eval x) =
        fun x : ℝ ↦
          0 * (x - 1 / 2) ^ 6 + 0 * (x - 1 / 2) ^ 5 + 0 * (x - 1 / 2) ^ 4 +
            0 * (x - 1 / 2) ^ 3 + (12 * b) * (x - 1 / 2) ^ 2 +
            (12 * (a + b / 2)) * (x - 1 / 2) + 0 := by
      ext x; simp [pφ0]; ring
    have hrhs : (fun x : ℝ ↦
        (pφ0.derivative * (Polynomial.C a + Polynomial.C b * Polynomial.X).derivative).eval x) =
        fun _ : ℝ ↦ b := by
      ext x; simp [pφ0]
    change ∫ x in (0 : ℝ)..1,
        ((12 : ℝ) • pφ0 * (Polynomial.C a + Polynomial.C b * Polynomial.X)).eval x =
      ∫ x in (0 : ℝ)..1,
        (pφ0.derivative * (Polynomial.C a + Polynomial.C b * Polynomial.X).derivative).eval x
    rw [hlhs, hrhs, intervalIntegral_poly_sub_half, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  have hσ0_ne : (polyP1Sigma0 : W1p volume unitIntervalOpens 2) ≠ 0 := by
    intro h0
    have hc := hcompat polyP1Phi0
    rw [h0, l2Inner_zero_left, l2GradInner_self_eq_norm_sq, hgrad_sq] at hc
    norm_num at hc
  exact ⟨polyLeSubmodule_one_nonconst_witness.2, hgrad_ne, hσ0_ne, hmean0, hcompat⟩

private lemma polyP1_trajectory_of_pos_dt {g0 dt : ℝ} (hdt : 0 < dt) :
    ∃ (C_P : ℝ) (φ μ σ : ℕ → polyLeSubmodule 1),
      0 ≤ C_P ∧ φ 0 = polyP1Phi0 ∧ μ 0 = 0 ∧ σ 0 = polyP1Sigma0 ∧
      SolvesFullyDiscreteSeq 1 1 1 g0 1 1 dt
        (polyLeSubmodule 1) (polyLeSubmodule 1) (polyLeSubmodule 1) φ μ σ ∧
      (∀ n : ℕ,
        freeEnergyW1p 1 1 1 g0 1 volume unitIntervalOpens (φ (n + 1)) (σ (n + 1)) +
          1 * dt * ∑ l ∈ Finset.range (n + 1),
            ‖W1p.gradient (halfAvg (μ (l + 1) : W1p volume unitIntervalOpens 2) (μ l))‖ ^ 2 =
          freeEnergyW1p 1 1 1 g0 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0) ∧
      (∀ n : ℕ,
        ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (φ n : W1p volume unitIntervalOpens 2) x ∂volume =
          ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (polyP1Phi0 : W1p volume unitIntervalOpens 2) x ∂volume) ∧
      (∀ n : ℕ,
        ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
          freeEnergyW1p 1 1 1 g0 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0 +
            1 * (f0CoerciveShift 1 +
              (max 1 (2 * ((|g0| * (|g0| + 1)) / (4 * 1) + 1) / (3 * 1))) ^ 3) *
              volume.real (unitIntervalOpens : Set ℝ)) ∧
      (0 ≤ g0 → ∀ n : ℕ,
        ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
          2 * C_P ^ 4 * (1 : ℝ)⁻¹ *
            freeEnergyW1p 1 1 1 g0 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0) := by
  obtain ⟨_, _, _, hmean0, hcompat⟩ := polyLeSubmodule_one_init_compatibility
  obtain ⟨C_P, hCP, hbounds⟩ := polyLeSubmodule_uniform_l2_bounds
  have hex := polyLeSubmodule_step_and_seq_existence 1 (h0 := 1) (g0 := g0)
    one_pos zero_le_one one_pos one_pos hdt
  obtain ⟨φ, μ, σ, hφ0, hμ0, hσ0, hseq⟩ := hex.2.1 polyP1Phi0 0 polyP1Sigma0
  have hcompat0 : ∀ σbar : polyLeSubmodule 1,
      l2Inner (σ 0 : W1p volume unitIntervalOpens 2) σbar =
        l2GradInner (φ 0 : W1p volume unitIntervalOpens 2) σbar := by
    rwa [hφ0, hσ0]
  have hmean_zero : meanL (φ 0 : W1p volume unitIntervalOpens 2) = 0 := by
    rwa [hφ0]
  have hE0 : freeEnergyW1p 1 1 1 g0 1 volume unitIntervalOpens (φ 0) (σ 0) ≤
      freeEnergyW1p 1 1 1 g0 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0 := by
    rw [hφ0, hσ0]
  have hbd := hbounds 1 one_pos zero_le_one one_pos zero_le_one hdt hcompat0 hseq hE0
  refine ⟨C_P, φ, μ, σ, hCP, hφ0, hμ0, hσ0, hseq,
    fun n ↦ by rw [← hφ0, ← hσ0]; exact hex.2.2.2 φ μ σ hcompat0 hseq n,
    fun n ↦ by rw [← hφ0]; exact hex.2.2.1 φ μ σ hseq n,
    hbd.1,
    fun hg0 ↦ hbd.2.2 zero_le_one hg0 hmean_zero⟩

/-- Non-constant `ℙ_1` finite-element trajectory, energy-dissipation, mass-conservation,
Poincaré `L²`-stability, and iterative-solvability witness in the `g0 ≥ 0` regime
(`h0 = 1, β = 1, g2 = 1, g0 = 1, lam = 1, M = 1, dt = 1`) starting from
`(polyP1Phi0, 0, polyP1Sigma0)` on `polyLeSubmodule 1`. -/
theorem polyLeSubmodule_one_pos_g0_witness :
    ∃ (C_P : ℝ) (φ μ σ : ℕ → polyLeSubmodule 1),
      0 ≤ C_P ∧ φ 0 = polyP1Phi0 ∧ μ 0 = 0 ∧ σ 0 = polyP1Sigma0 ∧
      SolvesFullyDiscreteSeq 1 1 1 1 1 1 1
        (polyLeSubmodule 1) (polyLeSubmodule 1) (polyLeSubmodule 1) φ μ σ ∧
      (∀ n : ℕ,
        freeEnergyW1p 1 1 1 1 1 volume unitIntervalOpens (φ (n + 1)) (σ (n + 1)) +
          1 * 1 * ∑ l ∈ Finset.range (n + 1),
            ‖W1p.gradient (halfAvg (μ (l + 1) : W1p volume unitIntervalOpens 2) (μ l))‖ ^ 2 =
          freeEnergyW1p 1 1 1 1 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0) ∧
      (∀ n : ℕ,
        ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (φ n : W1p volume unitIntervalOpens 2) x ∂volume =
          ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (polyP1Phi0 : W1p volume unitIntervalOpens 2) x ∂volume) ∧
      (∀ n : ℕ,
        ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
          2 * C_P ^ 4 * (1 : ℝ)⁻¹ *
            freeEnergyW1p 1 1 1 1 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0) ∧
      (∀ φ_n μ_n σ_n φ_l : polyLeSubmodule 1,
        ∃! sol : polyLeSubmodule 1 × polyLeSubmodule 1 × polyLeSubmodule 1,
          SolvesIterativeStep 1 1 1 1 1 1 1
            (polyLeSubmodule 1) (polyLeSubmodule 1) (polyLeSubmodule 1)
            φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2) := by
  obtain ⟨C_P, φ, μ, σ, hCP, hφ0, hμ0, hσ0, hseq, htel, hmass, _, hpoinc⟩ :=
    polyP1_trajectory_of_pos_dt (g0 := 1) one_pos
  exact ⟨C_P, φ, μ, σ, hCP, hφ0, hμ0, hσ0, hseq, htel, hmass, hpoinc zero_le_one,
    polyLeSubmodule_existsUnique_iterative_step 1 zero_le_one one_pos one_pos one_pos
      (Or.inl zero_le_one)⟩

/-- Non-constant `ℙ_1` finite-element trajectory, energy-dissipation, mass-conservation,
degree-6 coercivity `L²`-stability, and iterative-solvability witness in the `g0 < 0`
critical-time-step regime (`h0 = 1, β = 1, g2 = 1, g0 = -1, lam = 1, M = 1,
dt = 3 / 2 = 3 * 1^2 / (2 * |-1|^3 * 1)`) starting from `(polyP1Phi0, 0, polyP1Sigma0)` on
`polyLeSubmodule 1`. -/
theorem polyLeSubmodule_one_neg_g0_critical_dt_witness :
    (3 / 2 : ℝ) = 3 * (1 : ℝ) ^ 2 / (2 * |(-1 : ℝ)| ^ 3 * 1) ∧
    (∃ (φ μ σ : ℕ → polyLeSubmodule 1),
      φ 0 = polyP1Phi0 ∧ μ 0 = 0 ∧ σ 0 = polyP1Sigma0 ∧
      SolvesFullyDiscreteSeq 1 1 1 (-1) 1 1 (3 / 2)
        (polyLeSubmodule 1) (polyLeSubmodule 1) (polyLeSubmodule 1) φ μ σ ∧
      (∀ n : ℕ,
        freeEnergyW1p 1 1 1 (-1) 1 volume unitIntervalOpens (φ (n + 1)) (σ (n + 1)) +
          1 * (3 / 2 : ℝ) * ∑ l ∈ Finset.range (n + 1),
            ‖W1p.gradient (halfAvg (μ (l + 1) : W1p volume unitIntervalOpens 2) (μ l))‖ ^ 2 =
          freeEnergyW1p 1 1 1 (-1) 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0) ∧
      (∀ n : ℕ,
        ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (φ n : W1p volume unitIntervalOpens 2) x ∂volume =
          ∫ x in (unitIntervalOpens : Set ℝ),
            W1p.value (polyP1Phi0 : W1p volume unitIntervalOpens 2) x ∂volume) ∧
      (∀ n : ℕ,
        ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 ≤
          freeEnergyW1p 1 1 1 (-1) 1 volume unitIntervalOpens polyP1Phi0 polyP1Sigma0 +
            1 * (f0CoerciveShift 1 +
              (max 1 (2 * ((|(-1 : ℝ)| * (|(-1 : ℝ)| + 1)) / (4 * 1) + 1) / (3 * 1))) ^ 3) *
              volume.real (unitIntervalOpens : Set ℝ))) ∧
    (∀ φ_n μ_n σ_n φ_l : polyLeSubmodule 1,
      ∃! sol : polyLeSubmodule 1 × polyLeSubmodule 1 × polyLeSubmodule 1,
        SolvesIterativeStep 1 1 1 (-1) 1 1 (3 / 2)
          (polyLeSubmodule 1) (polyLeSubmodule 1) (polyLeSubmodule 1)
          φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2) := by
  have hdt_crit : (0 : ℝ) < 3 / 2 := by norm_num
  have hcrit_eq : (3 / 2 : ℝ) = 3 * (1 : ℝ) ^ 2 / (2 * |(-1 : ℝ)| ^ 3 * 1) := by norm_num
  obtain ⟨_, φ, μ, σ, _, hφ0, hμ0, hσ0, hseq, htel, hmass, hgen, _⟩ :=
    polyP1_trajectory_of_pos_dt (g0 := -1) hdt_crit
  exact ⟨hcrit_eq, ⟨φ, μ, σ, hφ0, hμ0, hσ0, hseq, htel, hmass, hgen⟩,
    polyLeSubmodule_existsUnique_iterative_step 1 zero_le_one one_pos one_pos hdt_crit
      (Or.inr hcrit_eq.le)⟩

/-- **Non-constant `ℙ_1` finite-element joint witness (`polyLeSubmodule 1` on `(0, 1)`)**:
starting from the non-constant zero-mean linear initial phase field `φ0 = x - 1 / 2` and its
exact compatible discrete Laplacian `σ0 = 12 (x - 1 / 2)` on `S = polyLeSubmodule 1`
(`Module.finrank ℝ S = 2`), both the `g0 ≥ 0` regime (`g0 = 1, dt = 1`) and the `g0 < 0`
critical-time-step regime (`g0 = -1, dt = 3 / 2 = 3 * 1^2 / (2 * |-1|^3 * 1)`) simultaneously
admit global discrete trajectories solving `SolvesFullyDiscreteSeq` and unique Picard iterative
solvability for all `(φ_n, μ_n, σ_n, φ_l : S)` (with full step-by-step energy telescope, mass
conservation, and uniform `L²` bounds proved in `polyLeSubmodule_one_pos_g0_witness` and
`polyLeSubmodule_one_neg_g0_critical_dt_witness`). -/
theorem polyLeSubmodule_one_joint_witness :
    let S : Submodule ℝ (W1p volume unitIntervalOpens 2) := polyLeSubmodule 1
    let φ0 : S := ⟨w1pOfPoly (Polynomial.X - Polynomial.C (1 / 2 : ℝ)),
      X_sub_half_mem_polyLeSubmodule_one⟩
    let σ0 : S := ⟨w1pOfPoly ((12 : ℝ) • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))),
      smul_X_sub_half_mem_polyLeSubmodule_one 12⟩
    ((φ0 : W1p volume unitIntervalOpens 2) ∉ constSubmodule volume unitIntervalOpens 2 ∧
      W1p.gradient (φ0 : W1p volume unitIntervalOpens 2) ≠ 0 ∧
      meanL (φ0 : W1p volume unitIntervalOpens 2) = 0) ∧
    (∀ σbar : S,
      l2Inner (σ0 : W1p volume unitIntervalOpens 2) σbar =
        l2GradInner (φ0 : W1p volume unitIntervalOpens 2) σbar) ∧
    (∃ φ μ σ : ℕ → S,
      φ 0 = φ0 ∧ μ 0 = 0 ∧ σ 0 = σ0 ∧ SolvesFullyDiscreteSeq 1 1 1 1 1 1 1 S S S φ μ σ) ∧
    (∃ φ μ σ : ℕ → S,
      φ 0 = φ0 ∧ μ 0 = 0 ∧ σ 0 = σ0 ∧
      SolvesFullyDiscreteSeq 1 1 1 (-1) 1 1 (3 / 2) S S S φ μ σ) ∧
    ((∀ φ_n μ_n σ_n φ_l : S,
        ∃! sol : S × S × S,
          SolvesIterativeStep 1 1 1 1 1 1 1 S S S φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2) ∧
      (∀ φ_n μ_n σ_n φ_l : S,
        ∃! sol : S × S × S,
          SolvesIterativeStep 1 1 1 (-1) 1 1 (3 / 2) S S S φ_n μ_n σ_n φ_l
            sol.1 sol.2.1 sol.2.2)) := by
  intro S φ0 σ0
  obtain ⟨hnonconst, hgrad_ne, _, hmean0, hcompat⟩ := polyLeSubmodule_one_init_compatibility
  obtain ⟨_, φp, μp, σp, _, hφp0, hμp0, hσp0, hseq_pos, _, _, _, hiter_pos⟩ :=
    polyLeSubmodule_one_pos_g0_witness
  obtain ⟨_, ⟨φm, μm, σm, hφm0, hμm0, hσm0, hseq_neg, _, _, _⟩, hiter_neg⟩ :=
    polyLeSubmodule_one_neg_g0_critical_dt_witness
  exact ⟨⟨hnonconst, hgrad_ne, hmean0⟩, hcompat,
    ⟨φp, μp, σp, hφp0, hμp0, hσp0, hseq_pos⟩,
    ⟨φm, μm, σm, hφm0, hμm0, hσm0, hseq_neg⟩,
    ⟨hiter_pos, hiter_neg⟩⟩

end LinearFEMWitness

end Papers.arxiv_2503_23516

end
