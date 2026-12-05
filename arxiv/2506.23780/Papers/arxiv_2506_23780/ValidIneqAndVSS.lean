module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Hewitt, Giovanni Pantuso, "Production
   Planning Under Demand and Endogenous Supply Uncertainty", arXiv:2506.23780 (v1),
   https://arxiv.org/abs/2506.23780v1, DOI: https://doi.org/10.1287/ijoc.2023.0067. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23780.MasterAndRMP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Valid Inequalities and Value of Stochastic Solution

Formalizes the a priori valid inequalities `VI1` and `VI2` for the Relaxed Master Problem (RMP),
their validity for all Master Problem solutions, the dominance relation `VI2 ≤ VI1` explaining the
stronger bound reduction from `VI2`, the resulting tightened RMP hierarchy, and the endogenous
Value of Stochastic Solution (`VSS_supply`, `VSS_demand`, `VSS_full`) benchmark instances and
concavity bounds under standard Lean axioms.

## Main declarations

- **Valid inequalities & dominance**: `PPDesup.scenarioRev_le_price_mul`, `PPDesup.expectedYield`,
  `PPDesup.distExpectedRev_le_price_mul_sum_expectedYield`, `PPDesup.maxYield`,
  `PPDesup.vi1Bound`, `PPDesup.expectedRev_le_vi1Bound`, `PPDesup.maxExpectedYield`,
  `PPDesup.vi2Bound`, `PPDesup.expectedRev_le_vi2Bound`, `PPDesup.vi2Bound_le_vi1Bound`.
- **Tightened Relaxed Master Problem**: `PPDesup.IsRMPVI1Feasible`, `PPDesup.rmpVI1OptVal`,
  `PPDesup.IsRMPVI2Feasible`, `PPDesup.rmpVI2OptVal`,
  `PPDesup.optVal_le_rmpVI2OptVal_le_rmpVI1OptVal_le_boundedRMPOptVal`.
- **Value of Stochastic Solution**: `PPDesup.expectedDemand`, `PPDesup.supplyEVInstance`,
  `PPDesup.demandEVInstance`, `PPDesup.fullEVInstance`, `PPDesup.vss`, `PPDesup.vss_nonneg`,
  `PPDesup.vss_le_one`, `PPDesup.mpObj_le_fullEVInstance_mpObj`,
  `PPDesup.supplyEVInstance_mpObj_le_fullEVInstance_mpObj`,
  `PPDesup.demandEVInstance_mpObj_le_fullEVInstance_mpObj`,
  `PPDesup.optVal_le_fullEVInstance_optVal`.
- **Concrete strict-tightening & non-vacuity checks**: `optVal_fig1Example_pos`,
  `exists_vi2Bound_lt_vi1Bound_fig1Example`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2506.23780v1`), Section 4.5
(`\label{subsec:pos_overage_bound}`, Equations `\eqref{eq:vi1}` and `\eqref{eq:vi2}`, Proposition 8
`\label{prop:VI2}`) and Section 5.3 (`\label{subsec:value_uncertain}`, `VSS`, `VSS_{supply}`,
`VSS_{demand}`, `VSS_{full}`).

## Formalization Notes

None for Sections 4.5 and 5.3.
-/

public section

namespace Papers.arxiv_2506_23780

open Optimization

namespace PPDesup

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Scenario revenue cannot exceed full-price revenue `P_p \bar{z}` whenever `O_p ≤ P_p`. -/
theorem scenarioRev_le_price_mul {p : P} {d : D p} {s : S p d}
    (hPrice : I.discountPrice p ≤ I.price p) (zbar : ℝ) :
    I.scenarioRev p d s zbar ≤ I.price p * zbar := by
  rw [scenarioRev_apply]; split_ifs with h
  · linarith [mul_nonneg (sub_nonneg.mpr hPrice) (sub_nonneg.mpr h)]
  · exact le_rfl

/-- Scenario revenue at `I.inventory x p d s` is bounded above by `P_p ∑_f Y_{pfds} x_{pf}`
whenever `O_p ≤ P_p`. -/
theorem scenarioRev_inventory_le_price_mul_sum [Fintype F] (x : P → F → ℝ)
    {p : P} {d : D p} {s : S p d} (hPrice : I.discountPrice p ≤ I.price p) :
    I.scenarioRev p d s (I.inventory x p d s) ≤
      I.price p * ∑ f : F, I.yield p f d s * x p f := by
  rw [← inventory_apply]; exact I.scenarioRev_le_price_mul hPrice (I.inventory x p d s)

/-- Concave decomposition `Q_{pds}(\bar{z}) = O_p \bar{z} + (P_p - O_p) \min\{D_{pds}, \bar{z}\}`
of scenario revenue. -/
theorem scenarioRev_eq_discountPrice_add_sub_mul_min (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.scenarioRev p d s zbar =
      I.discountPrice p * zbar +
        (I.price p - I.discountPrice p) * min (I.demand p d s) zbar := by
  rw [scenarioRev_apply]; split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (le_of_not_ge h)]; ring

/-- Relative Value of Stochastic Solution `(v_{SP} - v_{EV}) / v_{SP}`. -/
noncomputable def vss (vSP vEV : ℝ) : ℝ := (vSP - vEV) / vSP
lemma vss_def (vSP vEV : ℝ) : vss vSP vEV = (vSP - vEV) / vSP := by rfl
@[simp, grind =] lemma vss_apply (vSP vEV : ℝ) : vss vSP vEV = (vSP - vEV) / vSP := by rfl

private theorem sum_prob_mul_min_le_min_sum {ι : Type*} [Fintype ι] {π a b : ι → ℝ}
    (hπ : ∀ i : ι, 0 ≤ π i) :
    ∑ i : ι, π i * min (a i) (b i) ≤ min (∑ i : ι, π i * a i) (∑ i : ι, π i * b i) :=
  le_min
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hπ i))
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) (hπ i))

section FiniteScenarios

variable [∀ p d, Fintype (S p d)]

/-- Expected production yield `Y^E_{pfd} = ∑_{s ∈ S_{pd}} \pi_{sd} Y_{pfds}`. -/
def expectedYield (p : P) (f : F) (d : D p) : ℝ := ∑ s : S p d, I.prob p d s * I.yield p f d s
lemma expectedYield_def (p : P) (f : F) (d : D p) :
    I.expectedYield p f d = ∑ s : S p d, I.prob p d s * I.yield p f d s := by rfl
@[simp, grind =] lemma expectedYield_apply (p : P) (f : F) (d : D p) :
    I.expectedYield p f d = ∑ s : S p d, I.prob p d s * I.yield p f d s := by rfl

/-- Expected yield `Y^E_{pfd}` is nonnegative when probabilities and yields are nonnegative. -/
theorem expectedYield_nonneg {p : P} {f : F} {d : D p}
    (hProb : ∀ s : S p d, 0 ≤ I.prob p d s) (hYield : ∀ s : S p d, 0 ≤ I.yield p f d s) :
    0 ≤ I.expectedYield p f d := by
  rw [expectedYield_apply]; exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hProb s) (hYield s)

/-- Maximum yield `\bar{Y}_{pf} = \max_{d ∈ D_p, s ∈ S_{pd}} Y_{pfds}` across all scenarios. -/
noncomputable def maxYield (p : P) (f : F)
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun d : D p ↦
    Finset.univ.sup' Finset.univ_nonempty fun s : S p d ↦ I.yield p f d s
lemma maxYield_def (p : P) (f : F)
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] :
    I.maxYield p f = Finset.univ.sup' Finset.univ_nonempty fun d : D p ↦
      Finset.univ.sup' Finset.univ_nonempty fun s : S p d ↦ I.yield p f d s := by rfl
@[simp, grind =] lemma maxYield_apply (p : P) (f : F)
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] :
    I.maxYield p f = Finset.univ.sup' Finset.univ_nonempty fun d : D p ↦
      Finset.univ.sup' Finset.univ_nonempty fun s : S p d ↦ I.yield p f d s := by rfl

/-- Every realized yield `Y_{pfds}` is bounded above by `\bar{Y}_{pf}`. -/
theorem yield_le_maxYield (p : P) (f : F)
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] (d : D p) (s : S p d) :
    I.yield p f d s ≤ I.maxYield p f := by
  rw [maxYield_apply]
  refine le_trans (Finset.le_sup' (fun s' : S p d ↦ I.yield p f d s') (Finset.mem_univ s)) ?_
  exact Finset.le_sup'
    (fun d' : D p ↦ Finset.univ.sup' Finset.univ_nonempty fun s' : S p d' ↦ I.yield p f d' s')
    (Finset.mem_univ d)

/-- Maximum expected yield `\max_{d ∈ D_p} Y^E_{pfd}` of product `p` at facility `f`. -/
noncomputable def maxExpectedYield (p : P) (f : F) [Fintype (D p)] [Nonempty (D p)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun d : D p ↦ I.expectedYield p f d
lemma maxExpectedYield_def (p : P) (f : F) [Fintype (D p)] [Nonempty (D p)] :
    I.maxExpectedYield p f =
      Finset.univ.sup' Finset.univ_nonempty fun d : D p ↦ I.expectedYield p f d := by rfl
@[simp, grind =] lemma maxExpectedYield_apply (p : P) (f : F) [Fintype (D p)] [Nonempty (D p)] :
    I.maxExpectedYield p f =
      Finset.univ.sup' Finset.univ_nonempty fun d : D p ↦ I.expectedYield p f d := by rfl

/-- Every distribution's expected yield `Y^E_{pfd}` is at most `maxExpectedYield p f`. -/
theorem expectedYield_le_maxExpectedYield (p : P) (f : F)
    [Fintype (D p)] [Nonempty (D p)] (d : D p) :
    I.expectedYield p f d ≤ I.maxExpectedYield p f := by
  rw [maxExpectedYield_apply]
  exact Finset.le_sup' (fun d' : D p ↦ I.expectedYield p f d') (Finset.mem_univ d)

/-- Expected yield `Y^E_{pfd}` is bounded above by `\bar{Y}_{pf}` for normalized nonnegative
probabilities. -/
theorem expectedYield_le_maxYield {p : P} {f : F}
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] {d : D p}
    (hProb : ∀ s : S p d, 0 ≤ I.prob p d s) (hSum : ∑ s : S p d, I.prob p d s = 1) :
    I.expectedYield p f d ≤ I.maxYield p f := by
  calc
    I.expectedYield p f d ≤ ∑ s : S p d, I.prob p d s * I.maxYield p f := by
      rw [expectedYield_apply]
      exact Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (I.yield_le_maxYield p f d s) (hProb s)
    _ = I.maxYield p f := by rw [← Finset.sum_mul, hSum, one_mul]

/-- Maximum expected yield `\max_{d ∈ D_p} Y^E_{pfd}` is bounded above by `\bar{Y}_{pf}`. -/
theorem maxExpectedYield_le_maxYield {p : P} {f : F}
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)]
    (hProb : ∀ (d : D p) (s : S p d), 0 ≤ I.prob p d s)
    (hSum : ∀ d : D p, ∑ s : S p d, I.prob p d s = 1) :
    I.maxExpectedYield p f ≤ I.maxYield p f := by
  rw [maxExpectedYield_apply]
  exact Finset.sup'_le Finset.univ_nonempty _ fun d _ ↦
    I.expectedYield_le_maxYield (hProb d) (hSum d)

section ValidIneqBounds

variable [Fintype F]

/-- Expected scenario inventory under distribution `d` equals `∑_f Y^E_{pfd} x_{pf}`. -/
theorem sum_prob_mul_inventory_eq (x : P → F → ℝ) (p : P) (d : D p) :
    ∑ s : S p d, I.prob p d s * I.inventory x p d s =
      ∑ f : F, I.expectedYield p f d * x p f := by
  simp_rw [inventory_apply, expectedYield_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Distribution expected revenue `Q_{pd}(x)` is at most `P_p ∑_f Y^E_{pfd} x_{pf}` under
`O_p ≤ P_p` and nonnegative scenario probabilities. -/
theorem distExpectedRev_le_price_mul_sum_expectedYield (x : P → F → ℝ) {p : P} {d : D p}
    (hPrice : I.discountPrice p ≤ I.price p) (hProb : ∀ s : S p d, 0 ≤ I.prob p d s) :
    I.distExpectedRev x p d ≤ I.price p * ∑ f : F, I.expectedYield p f d * x p f := by
  rw [distExpectedRev_apply, ← I.sum_prob_mul_inventory_eq x p d, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  linarith [mul_le_mul_of_nonneg_left
    (I.scenarioRev_le_price_mul (d := d) (s := s) hPrice (I.inventory x p d s)) (hProb s)]

/-- Right-hand side `P_p ∑_{f ∈ F} \bar{Y}_{pf} x_{pf}` of the first valid inequality. -/
noncomputable def vi1Bound (x : P → F → ℝ) (p : P)
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] : ℝ :=
  I.price p * ∑ f : F, I.maxYield p f * x p f
lemma vi1Bound_def (x : P → F → ℝ) (p : P)
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] :
    I.vi1Bound x p = I.price p * ∑ f : F, I.maxYield p f * x p f := by rfl
@[simp, grind =] lemma vi1Bound_apply (x : P → F → ℝ) (p : P)
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)] :
    I.vi1Bound x p = I.price p * ∑ f : F, I.maxYield p f * x p f := by rfl

/-- Distribution expected revenue `Q_{pd}(x)` is at most `vi1Bound x p` under `Regular`. -/
theorem distExpectedRev_le_vi1Bound {x : P → F → ℝ} {p : P}
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)]
    (hReg : I.Regular) (hx : ∀ f : F, 0 ≤ x p f) (d : D p) :
    I.distExpectedRev x p d ≤ I.vi1Bound x p := by
  rw [distExpectedRev_apply]
  calc
    ∑ s : S p d, I.prob p d s * I.scenarioRev p d s (I.inventory x p d s)
        ≤ ∑ s : S p d, I.prob p d s * I.vi1Bound x p := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hReg.prob_nonneg p d s)
          refine le_trans (I.scenarioRev_inventory_le_price_mul_sum x
            (le_of_lt (hReg.discountPrice_lt_price p))) ?_
          rw [vi1Bound_apply]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦
            mul_le_mul_of_nonneg_right (I.yield_le_maxYield p f d s) (hx f))
            (le_of_lt (hReg.price_pos p))
    _ = I.vi1Bound x p := by rw [← Finset.sum_mul, hReg.prob_sum_eq_one p d, one_mul]

/-- Validity of the first valid inequality for all Master Problem feasible solutions `(x, y)`. -/
theorem expectedRev_le_vi1Bound [Fintype P] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Nonempty (S p d)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) (p : P) :
    I.expectedRev x y p ≤ I.vi1Bound x p := by
  rw [expectedRev_apply]; exact I.distExpectedRev_le_vi1Bound hReg (hFeas.x_nonneg p) _

/-- Right-hand side `P_p ∑_{f ∈ F} (\max_{d ∈ D_p} Y^E_{pfd}) x_{pf}` of the second valid
inequality. -/
noncomputable def vi2Bound (x : P → F → ℝ) (p : P) [Fintype (D p)] [Nonempty (D p)] : ℝ :=
  I.price p * ∑ f : F, I.maxExpectedYield p f * x p f
lemma vi2Bound_def (x : P → F → ℝ) (p : P) [Fintype (D p)] [Nonempty (D p)] :
    I.vi2Bound x p = I.price p * ∑ f : F, I.maxExpectedYield p f * x p f := by rfl
@[simp, grind =] lemma vi2Bound_apply (x : P → F → ℝ) (p : P) [Fintype (D p)] [Nonempty (D p)] :
    I.vi2Bound x p = I.price p * ∑ f : F, I.maxExpectedYield p f * x p f := by rfl

/-- Product expected revenue `Q_p(x, y)` is bounded above by `\max_{d ∈ D_p} Q_{pd}(x)`. -/
theorem expectedRev_le_sup_distExpectedRev (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ)
    (p : P) [Fintype (D p)] [Nonempty (D p)] :
    I.expectedRev x y p ≤
      Finset.univ.sup' Finset.univ_nonempty (fun d : D p ↦ I.distExpectedRev x p d) := by
  rw [expectedRev_apply]
  exact Finset.le_sup' (fun d : D p ↦ I.distExpectedRev x p d) (Finset.mem_univ (I.activeDist y p))

/-- Taking the maximum over `d ∈ D_p` preserves the full-price expected-yield upper bound. -/
theorem sup_distExpectedRev_le_sup_price_mul_sum_expectedYield (x : P → F → ℝ) {p : P}
    [Fintype (D p)] [Nonempty (D p)] (hPrice : I.discountPrice p ≤ I.price p)
    (hProb : ∀ (d : D p) (s : S p d), 0 ≤ I.prob p d s) :
    Finset.univ.sup' Finset.univ_nonempty (fun d : D p ↦ I.distExpectedRev x p d) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun d : D p ↦ I.price p * ∑ f : F, I.expectedYield p f d * x p f) := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun d hd ↦ ?_
  exact le_trans (I.distExpectedRev_le_price_mul_sum_expectedYield x hPrice (hProb d))
    (Finset.le_sup' (fun d' : D p ↦ I.price p * ∑ f : F, I.expectedYield p f d' * x p f) hd)

/-- Subadditivity of `\max_{d ∈ D_p}` across facilities for nonnegative price and allocations. -/
theorem sup_price_mul_sum_expectedYield_le_vi2Bound {x : P → F → ℝ} {p : P}
    [Fintype (D p)] [Nonempty (D p)] (hP : 0 ≤ I.price p) (hx : ∀ f : F, 0 ≤ x p f) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun d : D p ↦ I.price p * ∑ f : F, I.expectedYield p f d * x p f) ≤
      I.vi2Bound x p := by
  rw [vi2Bound_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun d _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_right
      (I.expectedYield_le_maxExpectedYield p f d) (hx f)) hP

/-- Exact interchange of `\max_{d ∈ D_p}` and `∑_{f ∈ F}` when `expectedYield p f d` depends on
`d` only through facility `f`'s production level `levelOf p f d`. -/
theorem sup_price_mul_sum_expectedYield_eq_vi2Bound_of_levelOf {x : P → F → ℝ} {p : P}
    [Fintype (D p)] [Nonempty (D p)] (hP : 0 ≤ I.price p) (hx : ∀ f : F, 0 ≤ x p f)
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hFactor : ∀ (f : F) {d d' : D p},
      I.levelOf p f d = I.levelOf p f d' → I.expectedYield p f d = I.expectedYield p f d') :
    Finset.univ.sup' Finset.univ_nonempty
        (fun d : D p ↦ I.price p * ∑ f : F, I.expectedYield p f d * x p f) =
      I.vi2Bound x p := by
  refine le_antisymm (I.sup_price_mul_sum_expectedYield_le_vi2Bound hP hx) ?_
  have hEx : ∀ f : F, ∃ d : D p, I.maxExpectedYield p f = I.expectedYield p f d := fun f ↦ by
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun d : D p ↦ I.expectedYield p f d)
    exact ⟨d, by rw [maxExpectedYield_apply, hd]⟩
  choose d_f hdf using hEx
  obtain ⟨dStar, hdStar⟩ := hBij.surjective (fun f : F ↦ I.levelOf p f (d_f f))
  have hEq : I.vi2Bound x p = I.price p * ∑ f : F, I.expectedYield p f dStar * x p f := by
    rw [vi2Bound_apply]; congr 1
    exact Finset.sum_congr rfl fun f _ ↦ by rw [hdf f, hFactor f (congrFun hdStar f)]
  rw [hEq]
  exact Finset.le_sup' (fun d : D p ↦ I.price p * ∑ f : F, I.expectedYield p f d * x p f)
    (Finset.mem_univ dStar)

/-- Validity of the second valid inequality for all Master Problem feasible solutions `(x, y)`. -/
theorem expectedRev_le_vi2Bound [Fintype P] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) (p : P) :
    I.expectedRev x y p ≤ I.vi2Bound x p :=
  le_trans (I.expectedRev_le_sup_distExpectedRev x y p)
    (le_trans
      (I.sup_distExpectedRev_le_sup_price_mul_sum_expectedYield x
        (le_of_lt (hReg.discountPrice_lt_price p)) (hReg.prob_nonneg p))
      (I.sup_price_mul_sum_expectedYield_le_vi2Bound
        (le_of_lt (hReg.price_pos p)) (hFeas.x_nonneg p)))

/-- Dominance of the second valid inequality over the first (`vi2Bound x p ≤ vi1Bound x p`). -/
theorem vi2Bound_le_vi1Bound {x : P → F → ℝ} {p : P}
    [Fintype (D p)] [Nonempty (D p)] [∀ d : D p, Nonempty (S p d)]
    (hReg : I.Regular) (hx : ∀ f : F, 0 ≤ x p f) :
    I.vi2Bound x p ≤ I.vi1Bound x p := by
  rw [vi2Bound_apply, vi1Bound_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_right
    (I.maxExpectedYield_le_maxYield (hReg.prob_nonneg p) (hReg.prob_sum_eq_one p)) (hx f))
    (le_of_lt (hReg.price_pos p))

end ValidIneqBounds

section TightenedRMP

variable [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
  [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)]

/-- Feasibility in the bounded RMP strengthened with the second valid inequality (`VI2`). -/
def IsRMPVI2Feasible (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) : Prop :=
  I.IsBoundedRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.vi2Bound x p
lemma isRMPVI2Feasible_def (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.IsRMPVI2Feasible x y μ =
      (I.IsBoundedRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.vi2Bound x p) := by rfl
@[simp, grind =] lemma isRMPVI2Feasible_iff {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsRMPVI2Feasible x y μ ↔
      I.IsBoundedRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.vi2Bound x p := by rfl

/-- Set of achievable objective values of the bounded RMP strengthened with `VI2`. -/
def rmpVI2FeasibleObjSet : Set ℝ := {v : ℝ | ∃ x y μ, I.IsRMPVI2Feasible x y μ ∧ v = I.rmpObj x μ}
lemma rmpVI2FeasibleObjSet_def :
    I.rmpVI2FeasibleObjSet =
      {v : ℝ | ∃ x y μ, I.IsRMPVI2Feasible x y μ ∧ v = I.rmpObj x μ} := by rfl
@[simp, grind =] lemma mem_rmpVI2FeasibleObjSet_iff {v : ℝ} :
    v ∈ I.rmpVI2FeasibleObjSet ↔ ∃ x y μ, I.IsRMPVI2Feasible x y μ ∧ v = I.rmpObj x μ := by rfl

/-- Optimal objective value of the bounded RMP strengthened with `VI2`. -/
noncomputable def rmpVI2OptVal : ℝ := sSup I.rmpVI2FeasibleObjSet
lemma rmpVI2OptVal_def : I.rmpVI2OptVal = sSup I.rmpVI2FeasibleObjSet := by rfl

/-- Under `Regular`, every Master Problem lift `(x, y, fun p ↦ Q_p(x, y))` satisfies
`IsRMPVI2Feasible`. -/
theorem isRMPVI2Feasible_expectedRev {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) :
    I.IsRMPVI2Feasible x y (fun p ↦ I.expectedRev x y p) :=
  I.isRMPVI2Feasible_iff.mpr
    ⟨I.isBoundedRMPFeasible_expectedRev hReg hFeas, I.expectedRev_le_vi2Bound hReg hFeas⟩

section VI1TightenedRMP

variable [∀ p d, Nonempty (S p d)]

/-- Feasibility in the bounded RMP strengthened with the first valid inequality (`VI1`). -/
def IsRMPVI1Feasible (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) : Prop :=
  I.IsBoundedRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.vi1Bound x p
lemma isRMPVI1Feasible_def (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.IsRMPVI1Feasible x y μ =
      (I.IsBoundedRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.vi1Bound x p) := by rfl
@[simp, grind =] lemma isRMPVI1Feasible_iff {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsRMPVI1Feasible x y μ ↔
      I.IsBoundedRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.vi1Bound x p := by rfl

/-- Set of achievable objective values of the bounded RMP strengthened with `VI1`. -/
def rmpVI1FeasibleObjSet : Set ℝ := {v : ℝ | ∃ x y μ, I.IsRMPVI1Feasible x y μ ∧ v = I.rmpObj x μ}
lemma rmpVI1FeasibleObjSet_def :
    I.rmpVI1FeasibleObjSet =
      {v : ℝ | ∃ x y μ, I.IsRMPVI1Feasible x y μ ∧ v = I.rmpObj x μ} := by rfl
@[simp, grind =] lemma mem_rmpVI1FeasibleObjSet_iff {v : ℝ} :
    v ∈ I.rmpVI1FeasibleObjSet ↔ ∃ x y μ, I.IsRMPVI1Feasible x y μ ∧ v = I.rmpObj x μ := by rfl

/-- Optimal objective value of the bounded RMP strengthened with `VI1`. -/
noncomputable def rmpVI1OptVal : ℝ := sSup I.rmpVI1FeasibleObjSet
lemma rmpVI1OptVal_def : I.rmpVI1OptVal = sSup I.rmpVI1FeasibleObjSet := by rfl

/-- Under `Regular`, `IsRMPVI2Feasible` implies `IsRMPVI1Feasible`. -/
theorem isRMPVI1Feasible_of_isRMPVI2Feasible {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hReg : I.Regular) (hVI2 : I.IsRMPVI2Feasible x y μ) : I.IsRMPVI1Feasible x y μ := by
  rw [isRMPVI2Feasible_iff] at hVI2
  have hFeas : I.IsFirstStageFeasible x y :=
    (I.isRMPFeasible_iff.mp (I.isBoundedRMPFeasible_iff.mp hVI2.1).1).1
  exact I.isRMPVI1Feasible_iff.mpr
    ⟨hVI2.1, fun p ↦ le_trans (hVI2.2 p) (I.vi2Bound_le_vi1Bound hReg (hFeas.x_nonneg p))⟩

/-- Under `Regular`, every Master Problem lift `(x, y, fun p ↦ Q_p(x, y))` satisfies
`IsRMPVI1Feasible`. -/
theorem isRMPVI1Feasible_expectedRev {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) :
    I.IsRMPVI1Feasible x y (fun p ↦ I.expectedRev x y p) :=
  I.isRMPVI1Feasible_of_isRMPVI2Feasible hReg (I.isRMPVI2Feasible_expectedRev hReg hFeas)

/-- Relaxation tightening chain
`optVal = mpOptVal ≤ rmpVI2OptVal ≤ rmpVI1OptVal ≤ boundedRMPOptVal` under `Regular`. -/
theorem optVal_le_rmpVI2OptVal_le_rmpVI1OptVal_le_boundedRMPOptVal (hReg : I.Regular) :
    I.optVal = I.mpOptVal ∧
    I.mpOptVal ≤ I.rmpVI2OptVal ∧
    I.rmpVI2OptVal ≤ I.rmpVI1OptVal ∧
    I.rmpVI1OptVal ≤ I.boundedRMPOptVal := by
  have hSubMP : I.mpFeasibleObjSet ⊆ I.rmpVI2FeasibleObjSet := fun _ hv ↦ by
    rcases I.mem_mpFeasibleObjSet_iff.mp hv with ⟨x, y, hFeas, rfl⟩
    exact I.mem_rmpVI2FeasibleObjSet_iff.mpr ⟨x, y, fun p ↦ I.expectedRev x y p,
      I.isRMPVI2Feasible_expectedRev hReg hFeas, (I.rmpObj_expectedRev_eq_mpObj x y).symm⟩
  have hSub2 : I.rmpVI2FeasibleObjSet ⊆ I.rmpVI1FeasibleObjSet := fun _ hv ↦ by
    rcases I.mem_rmpVI2FeasibleObjSet_iff.mp hv with ⟨x, y, μ, hVI2, rfl⟩
    exact I.mem_rmpVI1FeasibleObjSet_iff.mpr
      ⟨x, y, μ, I.isRMPVI1Feasible_of_isRMPVI2Feasible hReg hVI2, rfl⟩
  have hSub1 : I.rmpVI1FeasibleObjSet ⊆ I.boundedRMPFeasibleObjSet := fun _ hv ↦ by
    rcases I.mem_rmpVI1FeasibleObjSet_iff.mp hv with ⟨x, y, μ, hVI1, rfl⟩
    exact I.mem_boundedRMPFeasibleObjSet_iff.mpr ⟨x, y, μ, (I.isRMPVI1Feasible_iff.mp hVI1).1, rfl⟩
  have hBdd1 := I.bddAbove_boundedRMPFeasibleObjSet.mono hSub1
  have hNe2 := (I.nonempty_mpFeasibleObjSet hReg).mono hSubMP
  refine ⟨(I.mpOptVal_eq_optVal hReg).symm, ?_, ?_, ?_⟩
  · rw [mpOptVal_def, rmpVI2OptVal_def]
    exact csSup_le_csSup (hBdd1.mono hSub2) (I.nonempty_mpFeasibleObjSet hReg) hSubMP
  · rw [rmpVI2OptVal_def, rmpVI1OptVal_def]; exact csSup_le_csSup hBdd1 hNe2 hSub2
  · rw [rmpVI1OptVal_def, boundedRMPOptVal_def]
    exact csSup_le_csSup I.bddAbove_boundedRMPFeasibleObjSet (hNe2.mono hSub2) hSub1

end VI1TightenedRMP

end TightenedRMP

/-- Expected customer demand `\sum_{s ∈ S_{pd}} \pi_{sd} D_{pds}` under distribution `d`. -/
def expectedDemand (p : P) (d : D p) : ℝ := ∑ s : S p d, I.prob p d s * I.demand p d s
lemma expectedDemand_def (p : P) (d : D p) :
    I.expectedDemand p d = ∑ s : S p d, I.prob p d s * I.demand p d s := by rfl
@[simp, grind =] lemma expectedDemand_apply (p : P) (d : D p) :
    I.expectedDemand p d = ∑ s : S p d, I.prob p d s * I.demand p d s := by rfl

/-- Expected demand is nonnegative when probabilities and demands are nonnegative. -/
theorem expectedDemand_nonneg {p : P} {d : D p}
    (hProb : ∀ s : S p d, 0 ≤ I.prob p d s) (hDem : ∀ s : S p d, 0 ≤ I.demand p d s) :
    0 ≤ I.expectedDemand p d := by
  rw [expectedDemand_apply]; exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hProb s) (hDem s)

/-- Expected-value instance for `VSS_supply`, replacing yields with `Y^E_{pfd}`. -/
def supplyEVInstance : PPDesup P F L D S := { I with yield := fun p f d _ ↦ I.expectedYield p f d }
lemma supplyEVInstance_def :
    I.supplyEVInstance = { I with yield := fun p f d _ ↦ I.expectedYield p f d } := by rfl
@[simp] lemma supplyEVInstance_cap : I.supplyEVInstance.cap = I.cap := by rfl
@[simp] lemma supplyEVInstance_cost : I.supplyEVInstance.cost = I.cost := by rfl
@[simp] lemma supplyEVInstance_price : I.supplyEVInstance.price = I.price := by rfl
@[simp] lemma supplyEVInstance_discountPrice :
    I.supplyEVInstance.discountPrice = I.discountPrice := by rfl
@[simp] lemma supplyEVInstance_lower : I.supplyEVInstance.lower = I.lower := by rfl
@[simp] lemma supplyEVInstance_upper : I.supplyEVInstance.upper = I.upper := by rfl
@[simp] lemma supplyEVInstance_levelOf : I.supplyEVInstance.levelOf = I.levelOf := by rfl
@[simp] lemma supplyEVInstance_prob : I.supplyEVInstance.prob = I.prob := by rfl
@[simp] lemma supplyEVInstance_yield (p : P) (f : F) (d : D p) (s : S p d) :
    I.supplyEVInstance.yield p f d s = I.expectedYield p f d := by rfl
@[simp] lemma supplyEVInstance_demand : I.supplyEVInstance.demand = I.demand := by rfl

/-- Expected-value instance for `VSS_demand`, replacing demands with `expectedDemand p d`. -/
def demandEVInstance : PPDesup P F L D S := { I with demand := fun p d _ ↦ I.expectedDemand p d }
lemma demandEVInstance_def :
    I.demandEVInstance = { I with demand := fun p d _ ↦ I.expectedDemand p d } := by rfl
@[simp] lemma demandEVInstance_cap : I.demandEVInstance.cap = I.cap := by rfl
@[simp] lemma demandEVInstance_cost : I.demandEVInstance.cost = I.cost := by rfl
@[simp] lemma demandEVInstance_price : I.demandEVInstance.price = I.price := by rfl
@[simp] lemma demandEVInstance_discountPrice :
    I.demandEVInstance.discountPrice = I.discountPrice := by rfl
@[simp] lemma demandEVInstance_lower : I.demandEVInstance.lower = I.lower := by rfl
@[simp] lemma demandEVInstance_upper : I.demandEVInstance.upper = I.upper := by rfl
@[simp] lemma demandEVInstance_levelOf : I.demandEVInstance.levelOf = I.levelOf := by rfl
@[simp] lemma demandEVInstance_prob : I.demandEVInstance.prob = I.prob := by rfl
@[simp] lemma demandEVInstance_yield : I.demandEVInstance.yield = I.yield := by rfl
@[simp] lemma demandEVInstance_demand (p : P) (d : D p) (s : S p d) :
    I.demandEVInstance.demand p d s = I.expectedDemand p d := by rfl

/-- Classical full expected-value instance for `VSS_full`, replacing both yields and demands with
their distribution-specific expected values. -/
def fullEVInstance : PPDesup P F L D S :=
  { I with yield := fun p f d _ ↦ I.expectedYield p f d,
           demand := fun p d _ ↦ I.expectedDemand p d }
lemma fullEVInstance_def :
    I.fullEVInstance = { I with yield := fun p f d _ ↦ I.expectedYield p f d,
                                demand := fun p d _ ↦ I.expectedDemand p d } := by rfl
@[simp] lemma fullEVInstance_cap : I.fullEVInstance.cap = I.cap := by rfl
@[simp] lemma fullEVInstance_cost : I.fullEVInstance.cost = I.cost := by rfl
@[simp] lemma fullEVInstance_price : I.fullEVInstance.price = I.price := by rfl
@[simp] lemma fullEVInstance_discountPrice :
    I.fullEVInstance.discountPrice = I.discountPrice := by rfl
@[simp] lemma fullEVInstance_lower : I.fullEVInstance.lower = I.lower := by rfl
@[simp] lemma fullEVInstance_upper : I.fullEVInstance.upper = I.upper := by rfl
@[simp] lemma fullEVInstance_levelOf : I.fullEVInstance.levelOf = I.levelOf := by rfl
@[simp] lemma fullEVInstance_prob : I.fullEVInstance.prob = I.prob := by rfl
@[simp] lemma fullEVInstance_yield (p : P) (f : F) (d : D p) (s : S p d) :
    I.fullEVInstance.yield p f d s = I.expectedYield p f d := by rfl
@[simp] lemma fullEVInstance_demand (p : P) (d : D p) (s : S p d) :
    I.fullEVInstance.demand p d s = I.expectedDemand p d := by rfl

/-- `supplyEVInstance` preserves the enforced endogenous distribution `activeDist`. -/
@[simp] theorem activeDist_supplyEVInstance (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] :
    I.supplyEVInstance.activeDist y p = I.activeDist y p := by simp [activeDist_def]

/-- `demandEVInstance` preserves the enforced endogenous distribution `activeDist`. -/
@[simp] theorem activeDist_demandEVInstance (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] :
    I.demandEVInstance.activeDist y p = I.activeDist y p := by simp [activeDist_def]

/-- `fullEVInstance` preserves the enforced endogenous distribution `activeDist`. -/
@[simp] theorem activeDist_fullEVInstance (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] :
    I.fullEVInstance.activeDist y p = I.activeDist y p := by simp [activeDist_def]

/-- `supplyEVInstance` preserves `Regular`. -/
theorem regular_supplyEVInstance (hReg : I.Regular) : I.supplyEVInstance.Regular := by
  rw [regular_iff]
  exact ⟨hReg.cap_nonneg, hReg.prob_nonneg, hReg.prob_sum_eq_one,
    fun p f d _ ↦ I.expectedYield_nonneg (hReg.prob_nonneg p d) (hReg.yield_nonneg p f d),
    hReg.demand_nonneg, hReg.discountPrice_nonneg, hReg.discountPrice_lt_price,
    hReg.discountPrice_lt_cost, hReg.lower_le_upper, hReg.zero_level, hReg.level_bijective⟩

/-- `demandEVInstance` preserves `Regular`. -/
theorem regular_demandEVInstance (hReg : I.Regular) : I.demandEVInstance.Regular := by
  rw [regular_iff]
  exact ⟨hReg.cap_nonneg, hReg.prob_nonneg, hReg.prob_sum_eq_one, hReg.yield_nonneg,
    fun p d _ ↦ I.expectedDemand_nonneg (hReg.prob_nonneg p d) (hReg.demand_nonneg p d),
    hReg.discountPrice_nonneg, hReg.discountPrice_lt_price, hReg.discountPrice_lt_cost,
    hReg.lower_le_upper, hReg.zero_level, hReg.level_bijective⟩

/-- `fullEVInstance` preserves `Regular`. -/
theorem regular_fullEVInstance (hReg : I.Regular) : I.fullEVInstance.Regular := by
  rw [regular_iff]
  exact ⟨hReg.cap_nonneg, hReg.prob_nonneg, hReg.prob_sum_eq_one,
    fun p f d _ ↦ I.expectedYield_nonneg (hReg.prob_nonneg p d) (hReg.yield_nonneg p f d),
    fun p d _ ↦ I.expectedDemand_nonneg (hReg.prob_nonneg p d) (hReg.demand_nonneg p d),
    hReg.discountPrice_nonneg, hReg.discountPrice_lt_price, hReg.discountPrice_lt_cost,
    hReg.lower_le_upper, hReg.zero_level, hReg.level_bijective⟩

/-- First-stage feasibility in `supplyEVInstance` coincides with `I.IsFirstStageFeasible`. -/
theorem isFirstStageFeasible_supplyEVInstance_iff [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} :
    I.supplyEVInstance.IsFirstStageFeasible x y ↔ I.IsFirstStageFeasible x y := by
  simp only [isFirstStageFeasible_iff, supplyEVInstance_cap, supplyEVInstance_lower,
    supplyEVInstance_upper]

/-- First-stage feasibility in `demandEVInstance` coincides with `I.IsFirstStageFeasible`. -/
theorem isFirstStageFeasible_demandEVInstance_iff [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} :
    I.demandEVInstance.IsFirstStageFeasible x y ↔ I.IsFirstStageFeasible x y := by
  simp only [isFirstStageFeasible_iff, demandEVInstance_cap, demandEVInstance_lower,
    demandEVInstance_upper]

/-- First-stage feasibility in `fullEVInstance` coincides with `I.IsFirstStageFeasible`. -/
theorem isFirstStageFeasible_fullEVInstance_iff [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} :
    I.fullEVInstance.IsFirstStageFeasible x y ↔ I.IsFirstStageFeasible x y := by
  simp only [isFirstStageFeasible_iff, fullEVInstance_cap, fullEVInstance_lower,
    fullEVInstance_upper]

/-- Distribution expected revenue in `fullEVInstance` reduces to the single deterministic formula
at `(expectedDemand p d, ∑_f expectedYield p f d * x p f)` when `∑_s prob p d s = 1`. -/
theorem fullEVInstance_distExpectedRev_eq [Fintype F] (x : P → F → ℝ) {p : P} {d : D p}
    (hSum : ∑ s : S p d, I.prob p d s = 1) :
    I.fullEVInstance.distExpectedRev x p d =
      I.discountPrice p * (∑ f : F, I.expectedYield p f d * x p f) +
        (I.price p - I.discountPrice p) *
          min (I.expectedDemand p d) (∑ f : F, I.expectedYield p f d * x p f) := by
  rw [distExpectedRev_apply]
  have hConst (s : S p d) :
      I.fullEVInstance.scenarioRev p d s (I.fullEVInstance.inventory x p d s) =
        I.discountPrice p * (∑ f : F, I.expectedYield p f d * x p f) +
          (I.price p - I.discountPrice p) *
            min (I.expectedDemand p d) (∑ f : F, I.expectedYield p f d * x p f) := by
    rw [I.fullEVInstance.scenarioRev_eq_discountPrice_add_sub_mul_min,
      inventory_apply, fullEVInstance_price, fullEVInstance_discountPrice, fullEVInstance_demand]
    simp only [fullEVInstance_yield]
  simp_rw [fullEVInstance_prob, hConst, ← Finset.sum_mul, hSum, one_mul]

/-- Joint Jensen upper bound: `I.mpObj x y ≤ I.fullEVInstance.mpObj x y` under `Regular`. -/
theorem mpObj_le_fullEVInstance_mpObj [Fintype P] [Fintype F] [∀ p, Nonempty (D p)]
    (hReg : I.Regular) (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.mpObj x y ≤ I.fullEVInstance.mpObj x y := by
  rw [mpObj_apply, mpObj_apply, fullEVInstance_cost]
  refine add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [expectedRev_apply, expectedRev_apply, activeDist_fullEVInstance]
  set d := I.activeDist y p
  rw [I.fullEVInstance_distExpectedRev_eq x (hReg.prob_sum_eq_one p d), distExpectedRev_apply]
  have hDecomp :
      ∑ s : S p d, I.prob p d s * I.scenarioRev p d s (I.inventory x p d s) =
        I.discountPrice p * (∑ f : F, I.expectedYield p f d * x p f) +
          (I.price p - I.discountPrice p) *
            ∑ s : S p d, I.prob p d s * min (I.demand p d s) (I.inventory x p d s) := by
    trans ∑ s : S p d, (I.discountPrice p * (I.prob p d s * I.inventory x p d s) +
        (I.price p - I.discountPrice p) *
          (I.prob p d s * min (I.demand p d s) (I.inventory x p d s)))
    · exact Finset.sum_congr rfl fun s _ ↦ by
        rw [I.scenarioRev_eq_discountPrice_add_sub_mul_min]; ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, I.sum_prob_mul_inventory_eq]
  rw [hDecomp]
  have hMin := sum_prob_mul_min_le_min_sum (a := I.demand p d) (b := I.inventory x p d)
    (hReg.prob_nonneg p d)
  rw [← expectedDemand_apply, I.sum_prob_mul_inventory_eq x p d] at hMin
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hMin (sub_nonneg.mpr (le_of_lt (hReg.discountPrice_lt_price p))))

private theorem supplyEVInstance_fullEVInstance (hReg : I.Regular) :
    I.supplyEVInstance.fullEVInstance = I.fullEVInstance := by
  refine PPDesup.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl; funext p f d s
  simp only [fullEVInstance_yield, expectedYield_apply, supplyEVInstance_prob,
    supplyEVInstance_yield, ← Finset.sum_mul, hReg.prob_sum_eq_one p d, one_mul]

private theorem demandEVInstance_fullEVInstance (hReg : I.Regular) :
    I.demandEVInstance.fullEVInstance = I.fullEVInstance := by
  refine PPDesup.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_; funext p d s
  simp only [fullEVInstance_demand, expectedDemand_apply, demandEVInstance_prob,
    demandEVInstance_demand, ← Finset.sum_mul, hReg.prob_sum_eq_one p d, one_mul]

/-- Supply-EV to Full-EV Jensen bound:
`I.supplyEVInstance.mpObj x y ≤ I.fullEVInstance.mpObj x y`. -/
theorem supplyEVInstance_mpObj_le_fullEVInstance_mpObj [Fintype P] [Fintype F]
    [∀ p, Nonempty (D p)] (hReg : I.Regular) (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.supplyEVInstance.mpObj x y ≤ I.fullEVInstance.mpObj x y :=
  I.supplyEVInstance_fullEVInstance hReg ▸
    I.supplyEVInstance.mpObj_le_fullEVInstance_mpObj (I.regular_supplyEVInstance hReg) x y

/-- Demand-EV to Full-EV Jensen bound:
`I.demandEVInstance.mpObj x y ≤ I.fullEVInstance.mpObj x y`. -/
theorem demandEVInstance_mpObj_le_fullEVInstance_mpObj [Fintype P] [Fintype F]
    [∀ p, Nonempty (D p)] (hReg : I.Regular) (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.demandEVInstance.mpObj x y ≤ I.fullEVInstance.mpObj x y :=
  I.demandEVInstance_fullEVInstance hReg ▸
    I.demandEVInstance.mpObj_le_fullEVInstance_mpObj (I.regular_demandEVInstance hReg) x y

section VSSAndOptValBounds

variable [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
  [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)]

/-- Evaluating any first-stage feasible solution `(xEV, yEV)` across scenarios of its enforced
distribution yields stochastic objective value `I.mpObj xEV yEV ≤ I.optVal`. -/
theorem mpObj_le_optVal_of_isFirstStageFeasible {xEV : P → F → ℝ} {yEV : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible xEV yEV) : I.mpObj xEV yEV ≤ I.optVal := by
  rw [← I.mpOptVal_eq_optVal hReg, mpOptVal_def]
  exact le_csSup I.bddAbove_mpFeasibleObjSet (I.mem_mpFeasibleObjSet_iff.mpr ⟨xEV, yEV, hFeas, rfl⟩)

/-- Nonnegativity of `vss` for any first-stage feasible expected-value solution under `Regular` and
`0 < I.optVal`. -/
theorem vss_nonneg {xEV : P → F → ℝ} {yEV : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hOptPos : 0 < I.optVal) (hFeas : I.IsFirstStageFeasible xEV yEV) :
    0 ≤ vss I.optVal (I.mpObj xEV yEV) := by
  rw [vss_apply]
  exact div_nonneg
    (sub_nonneg.mpr (I.mpObj_le_optVal_of_isFirstStageFeasible hReg hFeas)) (le_of_lt hOptPos)

/-- Upper bound `vss ≤ 1` whenever `0 < I.optVal` and `0 ≤ I.mpObj xEV yEV`. -/
theorem vss_le_one {xEV : P → F → ℝ} {yEV : ∀ p f, L p f → ℝ}
    (hOptPos : 0 < I.optVal) (hNonneg : 0 ≤ I.mpObj xEV yEV) :
    vss I.optVal (I.mpObj xEV yEV) ≤ 1 := by
  rw [vss_apply, div_le_one hOptPos]; linarith

/-- Membership `vss ∈ [0, 1]` under `Regular`, `0 < I.optVal`, feasibility, and `0 ≤ mpObj`. -/
theorem vss_mem_Icc {xEV : P → F → ℝ} {yEV : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hOptPos : 0 < I.optVal)
    (hFeas : I.IsFirstStageFeasible xEV yEV) (hNonneg : 0 ≤ I.mpObj xEV yEV) :
    vss I.optVal (I.mpObj xEV yEV) ∈ Set.Icc 0 1 :=
  ⟨I.vss_nonneg hReg hOptPos hFeas, I.vss_le_one hOptPos hNonneg⟩

/-- Stochastic optimum vs. full expected-value optimum (`I.optVal ≤ I.fullEVInstance.optVal`). -/
theorem optVal_le_fullEVInstance_optVal (hReg : I.Regular) :
    I.optVal ≤ I.fullEVInstance.optVal := by
  rw [← I.mpOptVal_eq_optVal hReg,
    ← I.fullEVInstance.mpOptVal_eq_optVal (I.regular_fullEVInstance hReg), mpOptVal_def]
  refine csSup_le (I.nonempty_mpFeasibleObjSet hReg) fun v hv ↦ ?_
  rcases I.mem_mpFeasibleObjSet_iff.mp hv with ⟨x, y, hFeas, rfl⟩
  refine le_trans (I.mpObj_le_fullEVInstance_mpObj hReg x y) ?_
  rw [mpOptVal_def]
  exact le_csSup I.fullEVInstance.bddAbove_mpFeasibleObjSet
    (I.fullEVInstance.mem_mpFeasibleObjSet_iff.mpr
      ⟨x, y, I.isFirstStageFeasible_fullEVInstance_iff.mpr hFeas, rfl⟩)

/-- Supply-EV optimum vs. full-EV optimum: `I.supplyEVInstance.optVal ≤ I.fullEVInstance.optVal`. -/
theorem supplyEVInstance_optVal_le_fullEVInstance_optVal (hReg : I.Regular) :
    I.supplyEVInstance.optVal ≤ I.fullEVInstance.optVal :=
  I.supplyEVInstance_fullEVInstance hReg ▸
    I.supplyEVInstance.optVal_le_fullEVInstance_optVal (I.regular_supplyEVInstance hReg)

/-- Demand-EV optimum vs. full-EV optimum: `I.demandEVInstance.optVal ≤ I.fullEVInstance.optVal`. -/
theorem demandEVInstance_optVal_le_fullEVInstance_optVal (hReg : I.Regular) :
    I.demandEVInstance.optVal ≤ I.fullEVInstance.optVal :=
  I.demandEVInstance_fullEVInstance hReg ▸
    I.demandEVInstance.optVal_le_fullEVInstance_optVal (I.regular_demandEVInstance hReg)

end VSSAndOptValBounds

end FiniteScenarios

end PPDesup

section Fig1ValidIneqAndVSSCheck

private def fig1PosX : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 15
private lemma fig1PosX_apply (p : Fin 1) (f : Fin 2) : fig1PosX p f = 15 := by rfl

private def fig1PosY : ∀ (_ : Fin 1) (_ : Fin 2), Fin 2 → ℝ :=
  fun _ _ l ↦ if l.val = 1 then 1 else 0
private lemma fig1PosY_apply (p : Fin 1) (f l : Fin 2) :
    fig1PosY p f l = if l.val = 1 then 1 else 0 := by rfl

private theorem isFirstStageFeasible_fig1Pos :
    fig1Example.IsFirstStageFeasible fig1PosX fig1PosY := by
  rw [fig1Example.isFirstStageFeasible_iff]
  refine ⟨fun _ ↦ by simp [fig1PosX_apply]; norm_num,
    fun _ _ ↦ by rw [Fin.sum_univ_two]; simp [fig1PosY_apply],
    fun _ _ ↦ by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [fig1PosX_apply, fig1PosY_apply]; norm_num,
    fun _ _ ↦ by simp [fig1PosX_apply],
    fun p f l ↦ by rw [fig1PosY_apply]; exact isBinary_ite _⟩

private theorem mpObj_fig1Pos_pos : 0 < fig1Example.mpObj fig1PosX fig1PosY := by
  have hAct : fig1Example.activeDist fig1PosY 0 = (1, 1) := by
    refine (fig1Example.activeDist_eq_iff (regular_fig1Example.level_bijective 0)
      (isFirstStageFeasible_fig1Pos.level_sum_eq_one 0)
      (isFirstStageFeasible_fig1Pos.y_binary 0)).mpr fun f ↦ ?_
    fin_cases f <;> simp [fig1PosY_apply]
  rw [PPDesup.mpObj_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two,
    PPDesup.expectedRev_apply, hAct, PPDesup.distExpectedRev_apply, Fin.sum_univ_two]
  simp only [PPDesup.scenarioRev_apply, PPDesup.inventory_apply, Fin.sum_univ_two,
    fig1Example_cost, fig1Example_prob, fig1Example_price, fig1Example_discountPrice,
    fig1Example_demand, fig1Example_yield, fig1PosX_apply]
  norm_num

/-- Optimal value of `fig1Example` is strictly positive (`0 < fig1Example.optVal`). -/
theorem optVal_fig1Example_pos : 0 < fig1Example.optVal :=
  lt_of_lt_of_le mpObj_fig1Pos_pos
    (fig1Example.mpObj_le_optVal_of_isFirstStageFeasible regular_fig1Example
      isFirstStageFeasible_fig1Pos)

/-- Joint non-vacuity and strict dominance `vi2Bound < vi1Bound` on `fig1Example` at a positive
first-stage feasible allocation with `vss ∈ [0, 1]`. -/
theorem exists_vi2Bound_lt_vi1Bound_fig1Example :
    ∃ x y, fig1Example.IsFirstStageFeasible x y ∧ (∀ p f, 0 < x p f) ∧
      fig1Example.vi2Bound x 0 < fig1Example.vi1Bound x 0 ∧
      PPDesup.vss fig1Example.optVal (fig1Example.mpObj x y) ∈ Set.Icc 0 1 := by
  refine ⟨fig1PosX, fig1PosY, isFirstStageFeasible_fig1Pos,
    fun p f ↦ by simp [fig1PosX_apply], ?_,
    fig1Example.vss_mem_Icc regular_fig1Example optVal_fig1Example_pos isFirstStageFeasible_fig1Pos
      (le_of_lt mpObj_fig1Pos_pos)⟩
  have hEY (f : Fin 2) : fig1Example.maxExpectedYield 0 f ≤ if f.val = 0 then 17 / 20 else 3 / 4 :=
    by
      rw [PPDesup.maxExpectedYield_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨l1, l2⟩ _ ↦ ?_
      fin_cases f <;> fin_cases l1 <;> fin_cases l2 <;>
        simp [PPDesup.expectedYield_apply, Fin.sum_univ_two] <;> norm_num
  have hVI2 : fig1Example.vi2Bound fig1PosX 0 ≤ 3600 := by
    have h0 := hEY 0; have h1 := hEY 1
    rw [PPDesup.vi2Bound_apply, Fin.sum_univ_two]
    simp only [fig1Example_price, fig1PosX_apply]
    dsimp at h0 h1; linarith
  have hVI1 : 3825 ≤ fig1Example.vi1Bound fig1PosX 0 := by
    have hY0 : 9 / 10 ≤ fig1Example.maxYield 0 0 :=
      le_trans (by simp) (fig1Example.yield_le_maxYield 0 0 (1, 1) 0)
    have hY1 : 4 / 5 ≤ fig1Example.maxYield 0 1 :=
      le_trans (by simp) (fig1Example.yield_le_maxYield 0 1 (1, 1) 0)
    rw [PPDesup.vi1Bound_apply, Fin.sum_univ_two]
    simp only [fig1Example_price, fig1PosX_apply]; linarith
  linarith

end Fig1ValidIneqAndVSSCheck

end Papers.arxiv_2506_23780
