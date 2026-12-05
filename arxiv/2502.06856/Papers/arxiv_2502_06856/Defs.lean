module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Daiana Tobares, Margarita Miguelina
   Mieras, Fabricio Orlando Sanchez Varretti, José Luis Iguain, Antonio José Ramirez-Pastor, "A
   physical model approach to order lot sizing", arXiv:2502.06856 (v1),
   https://arxiv.org/abs/2502.06856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model and Basic Definitions for Physical-System Order Lot Sizing

Core model carriers, cost functionals, mechanical spring-chain potential and force definitions,
piecewise optimization functions, intensive scaling variables, balanced integer replenishment
compositions, accumulated daily cost, and Economic Order Quantity (EOQ) definitions for the
single-item `M`-period lot-sizing problem with constant period demand (`arXiv:2502.06856v1`).

## Main declarations

- **Discrete lot-sizing cost**: `totalCost`, `totalCost_eq_lotSizingCost`, `totalCost_ones`,
  `totalCost_eq_quadSum`, `exampleComp5`, `totalCost_exampleComp5`.
- **Continuous relaxation & mechanical spring chain**: `relaxedCost`, `relaxedCost_eq_quadSum`,
  `hookeanPotential`, `hookeanForce`, `springChainPotential`,
  `relaxedCost_eq_springChainPotential`, `particleNetForce`, `reducedCost`, `extendLastConfig`,
  `relaxedCost_extendLastConfig`.
- **Fixed-order-count & global continuous optima**: `minCostFixedOrders`, `costRatio`,
  `optOrderCount`, `optCostFactor`, `optTotalCost`, `orderDensity`, `intensiveMinCost`.
- **Balanced integer schedules, accumulated cost & EOQ**: `balancedBlocksList`, `balancedComp`,
  `accumulatedCost`, `eoqQuantity`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2502.06856v1`):

- Section `MBD` (`\label{MBD}`, `template.tex:117-144`, `\label{ligadura}`, `\label{eqm5}`,
  `\label{ct1}`, `\label{ct2}`): `totalCost`, `totalCost_eq_lotSizingCost`, `totalCost_ones`,
  `exampleComp5`, `totalCost_exampleComp5`, `totalCost_eq_triangularSum`, `totalCost_eq_quadSum`.
- Section `MBD` (`template.tex:147-219`, `\label{fig:resortes}`, `\label{min_config}`,
  `\label{minct}`, `\label{func-por-partes}`, `\label{func-gamma}`, `\label{ctop}`,
  `\label{func-partes}`): `relaxedCost`, `springChainPotential`, `particleNetForce`,
  `reducedCost`, `minCostFixedOrders`, `costRatio`, `optOrderCount`, `optCostFactor`,
  `optTotalCost`.
- Subsection `primerparte` (`\label{primerparte}`, `template.tex:252-261`, `template.tex:316-326`,
  `\label{minctnot}`, `\label{minctita}`): `balancedBlocksList`, `balancedComp`, `orderDensity`,
  `intensiveMinCost`.
- Subsection `realcase` (`\label{realcase}`, `template.tex:366-405`, `\label{EOQ}`):
  `eoqQuantity`, `accumulatedCost`.
-/

@[expose] public section

namespace Papers.arxiv_2502_06856

/-! ### Discrete lot-sizing strategies and run-schedule cost model -/

section DiscreteCost

variable {R : Type*} [CommRing R]

/-- Finset of periods `l : Fin M` lying in the half-open interval `[i, j)`. -/
def blockFinset (M i j : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ i ≤ l.1 ∧ l.1 < j

theorem mem_blockFinset {M i j : ℕ} {l : Fin M} :
    l ∈ blockFinset M i j ↔ i ≤ l.1 ∧ l.1 < j := by
  simp [blockFinset]

/-- Holding-cost weight `∑_{l ∈ [i, j)} d l * (l - i)` incurred by a single replenishment block
starting at period `i` and covering periods `[i, j)`. -/
def blockHoldingTerm {M : ℕ} (d : Fin M → R) (i j : ℕ) : R :=
  ∑ l ∈ blockFinset M i j, d l * ((l.1 - i : ℕ) : R)

theorem blockHoldingTerm_def {M : ℕ} (d : Fin M → R) (i j : ℕ) :
    blockHoldingTerm d i j = ∑ l ∈ blockFinset M i j, d l * ((l.1 - i : ℕ) : R) :=
  rfl

/-- Fixed setup cost `c.length * co` of a replenishment composition `c : Composition M`. -/
def setupCostComp {M : ℕ} (co : R) (c : Composition M) : R :=
  (c.length : R) * co

theorem setupCostComp_def {M : ℕ} (co : R) (c : Composition M) :
    setupCostComp co c = (c.length : R) * co :=
  rfl

/-- Total inventory holding cost of a replenishment composition `c : Composition M` under period
demand `d : Fin M → R` and per-period holding cost `ch`. -/
def holdingCostComp {M : ℕ} (ch : R) (d : Fin M → R) (c : Composition M) : R :=
  ch * ∑ r : Fin c.length, blockHoldingTerm d (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))

theorem holdingCostComp_def {M : ℕ} (ch : R) (d : Fin M → R) (c : Composition M) :
    holdingCostComp ch d c =
      ch * ∑ r : Fin c.length, blockHoldingTerm d (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) :=
  rfl

/-- Finset of periods `i : Fin M` at which a run schedule `f : Fin M → ℕ` places an order
(`0 < f i`). -/
def orderPeriodFinset {M : ℕ} (f : Fin M → ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦ 0 < f i

/-- Run-length schedule `Fin M → ℕ` associated with a composition `c : Composition M`: assigns
block length `c.blocksFun r` to each block start period `c.sizeUpTo r` and `0` to all other
periods. -/
def runScheduleOfComp {M : ℕ} (c : Composition M) (i : Fin M) : ℕ :=
  ∑ r : Fin c.length, if c.sizeUpTo r = i.1 then c.blocksFun r else 0

/-- Fixed setup cost of a run schedule `f : Fin M → ℕ`. -/
def setupCostRun {M : ℕ} (co : R) (f : Fin M → ℕ) : R :=
  ((orderPeriodFinset f).card : R) * co

theorem setupCostRun_def {M : ℕ} (co : R) (f : Fin M → ℕ) :
    setupCostRun co f = ((orderPeriodFinset f).card : R) * co :=
  rfl

/-- Total inventory holding cost of a run schedule `f : Fin M → ℕ` under period demand
`d : Fin M → R` and per-period holding cost `ch`. -/
def holdingCostRun {M : ℕ} (ch : R) (d : Fin M → R) (f : Fin M → ℕ) : R :=
  ch * ∑ i : Fin M, ∑ l ∈ blockFinset M i.1 (i.1 + f i), d l * ((l.1 - i.1 : ℕ) : R)

theorem holdingCostRun_def {M : ℕ} (ch : R) (d : Fin M → R) (f : Fin M → ℕ) :
    holdingCostRun ch d f =
      ch * ∑ i : Fin M, ∑ l ∈ blockFinset M i.1 (i.1 + f i), d l * ((l.1 - i.1 : ℕ) : R) :=
  rfl

private lemma blocksFun_pos {M : ℕ} (c : Composition M) (r : Fin c.length) :
    0 < c.blocksFun r := by
  have hmem : c.blocksFun r ∈ c.blocks := by
    rw [Composition.blocksFun, List.get_eq_getElem]
    exact List.getElem_mem r.2
  exact c.blocks_pos hmem

private lemma sizeUpTo_lt_of_lt {M : ℕ} (c : Composition M) {a b : ℕ}
    (hab : a < b) (hb : b ≤ c.length) : c.sizeUpTo a < c.sizeUpTo b := by
  induction b with
  | zero => omega
  | succ k ih =>
    have hk : k < c.length := by omega
    have hstep : c.sizeUpTo (k + 1) = c.sizeUpTo k + c.blocksFun ⟨k, hk⟩ :=
      c.sizeUpTo_succ hk
    have hpos : 0 < c.blocksFun ⟨k, hk⟩ := blocksFun_pos c ⟨k, hk⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · have hih := ih hlt (by omega)
      omega
    · omega

private lemma sizeUpTo_lt_horizon {M : ℕ} (c : Composition M) (r : Fin c.length) :
    c.sizeUpTo r < M := by
  have h1 : c.sizeUpTo r < c.sizeUpTo c.length := sizeUpTo_lt_of_lt c r.2 le_rfl
  have h2 : c.sizeUpTo c.length ≤ M := c.sizeUpTo_le c.length
  omega

private lemma sizeUpTo_injective {M : ℕ} (c : Composition M) :
    Function.Injective
      (fun r : Fin c.length ↦ (⟨c.sizeUpTo r, sizeUpTo_lt_horizon c r⟩ : Fin M)) := by
  intro r₁ r₂ h
  have hval : c.sizeUpTo r₁ = c.sizeUpTo r₂ := congrArg Fin.val h
  rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
  · have := sizeUpTo_lt_of_lt c hlt (Nat.le_of_lt r₂.2)
    omega
  · exact Fin.ext heq
  · have := sizeUpTo_lt_of_lt c hgt (Nat.le_of_lt r₁.2)
    omega

private lemma runScheduleOfComp_sizeUpTo {M : ℕ} (c : Composition M) (r : Fin c.length) :
    runScheduleOfComp c ⟨c.sizeUpTo r, sizeUpTo_lt_horizon c r⟩ = c.blocksFun r := by
  rw [runScheduleOfComp]
  have hiff : ∀ s : Fin c.length, c.sizeUpTo s = c.sizeUpTo r ↔ s = r := by
    intro s
    constructor
    · intro h
      exact sizeUpTo_injective c (Fin.ext h)
    · rintro rfl
      rfl
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  simp

private lemma orderPeriodFinset_runScheduleOfComp {M : ℕ} (c : Composition M) :
    orderPeriodFinset (runScheduleOfComp c) =
      Finset.univ.image
        (fun r : Fin c.length ↦ (⟨c.sizeUpTo r, sizeUpTo_lt_horizon c r⟩ : Fin M)) := by
  ext i
  simp only [orderPeriodFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : runScheduleOfComp c i = 0 := by
      rw [runScheduleOfComp]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : c.sizeUpTo r ≠ i.1 := fun h ↦ hnone r (Fin.ext h)
      simp [hne]
    omega
  · rintro ⟨r, rfl⟩
    rw [runScheduleOfComp_sizeUpTo]
    exact blocksFun_pos c r

theorem setupCostRun_runScheduleOfComp {M : ℕ} (co : R) (c : Composition M) :
    setupCostRun co (runScheduleOfComp c) = setupCostComp co c := by
  rw [setupCostRun_def, setupCostComp_def, orderPeriodFinset_runScheduleOfComp,
    Finset.card_image_of_injective _ (sizeUpTo_injective c), Finset.card_univ, Fintype.card_fin]

theorem holdingCostRun_runScheduleOfComp {M : ℕ} (ch : R) (d : Fin M → R) (c : Composition M) :
    holdingCostRun ch d (runScheduleOfComp c) = holdingCostComp ch d c := by
  rw [holdingCostRun_def, holdingCostComp_def]
  congr 1
  have hsub :
      (∑ i : Fin M, ∑ l ∈ blockFinset M i.1 (i.1 + runScheduleOfComp c i),
        d l * ((l.1 - i.1 : ℕ) : R)) =
        ∑ i ∈ orderPeriodFinset (runScheduleOfComp c),
          ∑ l ∈ blockFinset M i.1 (i.1 + runScheduleOfComp c i),
            d l * ((l.1 - i.1 : ℕ) : R) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hzero : runScheduleOfComp c i = 0 := by
      by_contra hne
      apply hi
      rw [orderPeriodFinset, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [mem_blockFinset, hzero] at hl
    omega
  rw [hsub, orderPeriodFinset_runScheduleOfComp,
    Finset.sum_image (fun a _ b _ h ↦ sizeUpTo_injective c h)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only
  rw [blockHoldingTerm_def, runScheduleOfComp_sizeUpTo]
  have hstep : c.sizeUpTo r + c.blocksFun r = c.sizeUpTo ((r : ℕ) + 1) :=
    (c.sizeUpTo_succ r.2).symm
  rw [hstep]

private lemma length_eq_zero_of_composition_zero (c : Composition 0) : c.length = 0 := by
  by_contra hne
  have hpos : 0 < c.length := Nat.pos_of_ne_zero hne
  have hlt := sizeUpTo_lt_horizon c ⟨0, hpos⟩
  omega

@[simp]
theorem setupCostComp_zero (co : R) (c : Composition 0) : setupCostComp co c = 0 := by
  rw [setupCostComp_def, length_eq_zero_of_composition_zero c, Nat.cast_zero, zero_mul]

@[simp]
theorem holdingCostComp_zero (ch : R) (d : Fin 0 → R) (c : Composition 0) :
    holdingCostComp ch d c = 0 := by
  rw [holdingCostComp_def]
  have hlen : c.length = 0 := length_eq_zero_of_composition_zero c
  have hsum : (∑ r : Fin c.length,
      blockHoldingTerm d (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    exact absurd r.2 (by omega)
  rw [hsum, mul_zero]

theorem setupCostComp_ones (co : R) (M : ℕ) :
    setupCostComp co (Composition.ones M) = (M : R) * co := by
  rw [setupCostComp_def]
  have hlen : (Composition.ones M).length = M := by
    simp [Composition.ones, Composition.length]
  rw [hlen]

theorem holdingCostComp_ones {M : ℕ} (ch : R) (d : Fin M → R) :
    holdingCostComp ch d (Composition.ones M) = 0 := by
  rw [holdingCostComp_def]
  have hsum : (∑ r : Fin (Composition.ones M).length,
      blockHoldingTerm d ((Composition.ones M).sizeUpTo r)
        ((Composition.ones M).sizeUpTo ((r : ℕ) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [blockHoldingTerm_def]
    have hblk : (Composition.ones M).blocks[(r : ℕ)]'r.2 = 1 := by
      have hmem : (Composition.ones M).blocks[(r : ℕ)]'r.2 ∈ List.replicate M 1 :=
        List.getElem_mem r.2
      exact (List.mem_replicate.mp hmem).2
    have hstep : (Composition.ones M).sizeUpTo ((r : ℕ) + 1) =
        (Composition.ones M).sizeUpTo r + 1 := by
      rw [(Composition.ones M).sizeUpTo_succ r.2, hblk]
    rw [hstep]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [mem_blockFinset] at hl
    have heq : l.1 - (Composition.ones M).sizeUpTo r = 0 := by omega
    rw [heq, Nat.cast_zero, mul_zero]
  rw [hsum, mul_zero]

/-- Total ordering and holding cost `C_T(N, {n_i})` of a discrete replenishment strategy
represented as a `Composition M` over `M` periods with fixed ordering cost `co` per order and
holding cost `ch` per period per single-period demand batch (`template.tex:135-139`, Eq. `ct1`).
Defined directly on `Composition M` via `setupCostComp` and `holdingCostComp` with unit period
demand `fun _ ↦ 1`. -/
def totalCost {M : ℕ} (co ch : R) (c : Composition M) : R :=
  setupCostComp co c + holdingCostComp ch (fun _ : Fin M ↦ (1 : R)) c

theorem totalCost_def {M : ℕ} (co ch : R) (c : Composition M) :
    totalCost co ch c = setupCostComp co c + holdingCostComp ch (fun _ : Fin M ↦ (1 : R)) c :=
  rfl

/-- Compatibility with the run-schedule formulation `setupCostRun + holdingCostRun`. -/
theorem totalCost_eq_lotSizingCost {M : ℕ} (co ch : R) (c : Composition M) :
    totalCost co ch c =
      setupCostRun co (runScheduleOfComp c) +
        holdingCostRun ch (fun _ : Fin M ↦ (1 : R)) (runScheduleOfComp c) := by
  rw [totalCost_def, setupCostRun_runScheduleOfComp, holdingCostRun_runScheduleOfComp]

@[simp]
theorem totalCost_zero (co ch : R) (c : Composition 0) : totalCost co ch c = 0 := by
  simp [totalCost_def]

/-- Ordering the single-period requirement at the beginning of every period (`N = M`, represented
by `Composition.ones M`) incurs zero holding cost and total cost `M * co` (`template.tex:117-118`).
-/
@[simp]
theorem totalCost_ones (co ch : R) (M : ℕ) :
    totalCost co ch (Composition.ones M) = (M : R) * co := by
  simp [totalCost_def, setupCostComp_ones, holdingCostComp_ones]

private lemma blockHoldingTerm_const_one {M : ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    blockHoldingTerm (fun _ : Fin M ↦ (1 : R)) i j = ∑ k ∈ Finset.range (j - i), (k : R) := by
  rw [blockHoldingTerm_def]
  symm
  refine Finset.sum_bij (fun k hk ↦ ⟨i + k, by rw [Finset.mem_range] at hk; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [mem_blockFinset]
    dsimp
    omega
  · intro k₁ _ k₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · intro l hl
    rw [mem_blockFinset] at hl
    refine ⟨l.1 - i, Finset.mem_range.mpr (by omega), ?_⟩
    ext
    dsimp
    omega
  · intro k _
    simp

/-- Triangular-sum expansion `C_T(N, {n_i}) = N C_O + C_H ∑_{i=1}^N ∑_{j=1}^{n_i - 1} j`
(`template.tex:136`, first line of Eq. `ct1`, where `j = 0` contributes `0` to `Finset.range n_i`).
-/
theorem totalCost_eq_triangularSum {M : ℕ} (co ch : R) (c : Composition M) :
    totalCost co ch c =
      (c.length : R) * co +
        ch * ∑ r : Fin c.length, ∑ j ∈ Finset.range (c.blocksFun r), (j : R) := by
  rw [totalCost_def, setupCostComp_def, holdingCostComp_def]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hstep : c.sizeUpTo ((r : ℕ) + 1) = c.sizeUpTo r + c.blocksFun r :=
    c.sizeUpTo_succ r.2
  have hij : c.sizeUpTo r ≤ c.sizeUpTo ((r : ℕ) + 1) := by omega
  have hjM : c.sizeUpTo ((r : ℕ) + 1) ≤ M := c.sizeUpTo_le ((r : ℕ) + 1)
  rw [blockHoldingTerm_const_one hij hjM]
  have hsub : c.sizeUpTo ((r : ℕ) + 1) - c.sizeUpTo r = c.blocksFun r := by omega
  rw [hsub]

/-- Closed-form polynomial expression `2 * C_T(N, {n_i}) = 2 N C_O + C_H ∑ n_i (n_i - 1)` over an
arbitrary commutative ring, and exact `C_H / 2` form over `ℝ` below (`template.tex:137`, Eq. `ct1`).
-/
theorem two_mul_totalCost_eq {M : ℕ} (co ch : R) (c : Composition M) :
    2 * totalCost co ch c =
      2 * ((c.length : R) * co) +
        ch * ∑ r : Fin c.length, (c.blocksFun r : R) * ((c.blocksFun r : R) - 1) := by
  rw [totalCost_eq_triangularSum]
  have htri : ∀ n : ℕ, (2 : R) * ∑ j ∈ Finset.range n, (j : R) = (n : R) * ((n : R) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  calc
    2 * ((c.length : R) * co +
        ch * ∑ r : Fin c.length, ∑ j ∈ Finset.range (c.blocksFun r), (j : R))
      = 2 * ((c.length : R) * co) +
          ch * ∑ r : Fin c.length, (2 : R) * ∑ j ∈ Finset.range (c.blocksFun r), (j : R) := by
          rw [mul_add, ← mul_left_comm ch, Finset.mul_sum]
    _ = 2 * ((c.length : R) * co) +
          ch * ∑ r : Fin c.length, (c.blocksFun r : R) * ((c.blocksFun r : R) - 1) := by
          simp_rw [htri]

/-- Illustrative two-order composition `{n_1 = 2, n_2 = 3}` for horizon `M = 5`
(`template.tex:126-132`, Eq. `eqm5`). -/
def exampleComp5 : Composition 5 :=
  ⟨[2, 3], by decide, by decide⟩

@[simp]
theorem exampleComp5_blocks : exampleComp5.blocks = [2, 3] := rfl

@[simp]
theorem exampleComp5_length : exampleComp5.length = 2 := rfl

/-- Evaluation of the illustrative `M = 5, N = 2` strategy `{n_1 = 2, n_2 = 3}`:
`C_T(2, {2, 3}) = 2 C_O + C_H + C_H + 2 C_H = 2 C_O + 4 C_H` (`template.tex:128`, Eq. `eqm5`). -/
theorem totalCost_exampleComp5 (co ch : R) :
    totalCost co ch exampleComp5 = 2 * co + ch + ch + 2 * ch := by
  have hsum : (∑ r : Fin exampleComp5.length,
      ∑ j ∈ Finset.range (exampleComp5.blocksFun r), (j : R)) = 4 := by
    change (∑ r : Fin 2, ∑ j ∈ Finset.range ([2, 3].get r), (j : R)) = 4
    rw [Fin.sum_univ_two]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_one, List.getElem_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [totalCost_eq_triangularSum, hsum, exampleComp5_length]
  change ((2 : ℕ) : R) * co + ch * 4 = 2 * co + ch + ch + 2 * ch
  norm_num
  ring

end DiscreteCost

section RealDiscreteCost

/-- Real-valued closed-form formula `C_T(N, {n_i}) = N C_O + (C_H / 2) ∑ n_i (n_i - 1)`
(`template.tex:137`, second line of Eq. `ct1`). -/
theorem totalCost_eq_half_mul {M : ℕ} (co ch : ℝ) (c : Composition M) :
    totalCost co ch c =
      (c.length : ℝ) * co +
        ch / 2 * ∑ r : Fin c.length, (c.blocksFun r : ℝ) * ((c.blocksFun r : ℝ) - 1) := by
  have h := two_mul_totalCost_eq co ch c
  linarith

/-- Sum of block sizes `∑ r, (c.blocksFun r : ℝ) = M` corresponding to constraint Eq. `ligadura`
(`template.tex:122`). -/
theorem sum_blocksFun_cast {R : Type*} [AddCommMonoidWithOne R] {M : ℕ} (c : Composition M) :
    (∑ r : Fin c.length, (c.blocksFun r : R)) = (M : R) := by
  have hsum : (c.blocks.map (Nat.cast : ℕ → R)).sum = (c.blocks.sum : R) := by
    induction c.blocks with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
    | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  have hlist : List.ofFn (fun r : Fin c.length ↦ (c.blocksFun r : R)) =
      c.blocks.map (Nat.cast : ℕ → R) := by
    refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · simp only [List.length_ofFn, List.length_map, Composition.length]
    · simp only [List.getElem_ofFn, List.getElem_map, Composition.blocksFun, List.get_eq_getElem]
  rw [← List.sum_ofFn, hlist, hsum, c.blocks_sum]

/-- Quadratic-sum expression `C_T(N, {n_i}) = N C_O + (C_H / 2) ∑ n_i^2 - M C_H / 2` derived via
constraint `∑ n_i = M` (`template.tex:141-143`, Eq. `ct2`). -/
theorem totalCost_eq_quadSum {M : ℕ} (co ch : ℝ) (c : Composition M) :
    totalCost co ch c =
      (c.length : ℝ) * co +
        ch / 2 * (∑ r : Fin c.length, (c.blocksFun r : ℝ) ^ 2) - (M : ℝ) * ch / 2 := by
  rw [totalCost_eq_half_mul]
  have hsub : (∑ r : Fin c.length, (c.blocksFun r : ℝ) * ((c.blocksFun r : ℝ) - 1)) =
      (∑ r : Fin c.length, (c.blocksFun r : ℝ) ^ 2) - ∑ r : Fin c.length, (c.blocksFun r : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsub, sum_blocksFun_cast]
  ring

end RealDiscreteCost

/-! ### Continuous relaxation and mechanical linear-spring chain -/

/-- Continuous relaxation `C_T(N, {n_i})` for `N` real order intervals `n : Fin N → ℝ`
(`template.tex:137-143`, Eqs. `ct1`–`ct2`). -/
noncomputable def relaxedCost {N : ℕ} (co ch : ℝ) (n : Fin N → ℝ) : ℝ :=
  (N : ℝ) * co + ch / 2 * ∑ i : Fin N, n i * (n i - 1)

theorem relaxedCost_def {N : ℕ} (co ch : ℝ) (n : Fin N → ℝ) :
    relaxedCost co ch n = (N : ℝ) * co + ch / 2 * ∑ i : Fin N, n i * (n i - 1) :=
  rfl

/-- Discrete `totalCost` agrees with `relaxedCost` evaluated on the composition's block sizes. -/
theorem totalCost_eq_relaxedCost {M : ℕ} (co ch : ℝ) (c : Composition M) :
    totalCost co ch c = relaxedCost co ch (fun r : Fin c.length ↦ (c.blocksFun r : ℝ)) :=
  totalCost_eq_half_mul co ch c

/-- Under the total-horizon constraint `∑ i, n i = M`, `relaxedCost` equals the quadratic form
`N C_O + (C_H / 2) ∑ n_i^2 - M C_H / 2` (`template.tex:142`, Eq. `ct2`). -/
theorem relaxedCost_eq_quadSum {N : ℕ} (co ch M : ℝ) {n : Fin N → ℝ}
    (hsum : ∑ i : Fin N, n i = M) :
    relaxedCost co ch n = (N : ℝ) * co + ch / 2 * (∑ i : Fin N, n i ^ 2) - M * ch / 2 := by
  rw [relaxedCost_def]
  have hsub : (∑ i : Fin N, n i * (n i - 1)) = (∑ i : Fin N, n i ^ 2) - ∑ i : Fin N, n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub, hsum]
  ring

/-- Elastic potential energy `(k / 2) * (x - l₀) ^ 2` of a one-dimensional Hookean linear spring
with stiffness `k`, natural length `l₀`, and length `x` (`template.tex:147-159`,
Fig. `fig:resortes`). -/
noncomputable def hookeanPotential (k l₀ x : ℝ) : ℝ :=
  k / 2 * (x - l₀) ^ 2

theorem hookeanPotential_def (k l₀ x : ℝ) :
    hookeanPotential k l₀ x = k / 2 * (x - l₀) ^ 2 :=
  rfl

/-- Restoring tension `k * (x - l₀)` of a one-dimensional Hookean linear spring with stiffness `k`,
natural length `l₀`, and length `x` (`template.tex:157-164`, Fig. `fig:resortes`). -/
noncomputable def hookeanForce (k l₀ x : ℝ) : ℝ :=
  k * (x - l₀)

theorem hookeanForce_def (k l₀ x : ℝ) :
    hookeanForce k l₀ x = k * (x - l₀) :=
  rfl

/-- Potential energy of the one-dimensional chain of `N` zero-rest-length Hookean linear springs
of elastic stiffness `ch` with extensions `n : Fin N → ℝ`, built from `hookeanPotential`
(`template.tex:147-159`, Fig. `fig:resortes`). -/
noncomputable def springChainPotential {N : ℕ} (ch : ℝ) (n : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, hookeanPotential ch 0 (n i)

theorem springChainPotential_def {N : ℕ} (ch : ℝ) (n : Fin N → ℝ) :
    springChainPotential ch n = ∑ i : Fin N, hookeanPotential ch 0 (n i) :=
  rfl

@[simp]
theorem springChainPotential_eq_half_sum_sq {N : ℕ} (ch : ℝ) (n : Fin N → ℝ) :
    springChainPotential ch n = ch / 2 * ∑ i : Fin N, n i ^ 2 := by
  rw [springChainPotential_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hookeanPotential_def, sub_zero]

/-- Isomorphism between the constrained lot-sizing cost `relaxedCost` and the potential energy of
`N` linear springs of stiffness `ch` up to the additive constant `N C_O - M C_H / 2`
(`template.tex:156-159`). -/
theorem relaxedCost_eq_springChainPotential {N : ℕ} (co ch M : ℝ) {n : Fin N → ℝ}
    (hsum : ∑ i : Fin N, n i = M) :
    relaxedCost co ch n = ((N : ℝ) * co - M * ch / 2) + springChainPotential ch n := by
  rw [relaxedCost_eq_quadSum co ch M hsum, springChainPotential_eq_half_sum_sq]
  ring

/-- Net force exerted on the `i`-th internal particle (`i : Fin (N - 1)`) in the 1D chain of
`N - 1` particles connected by `N` zero-rest-length Hookean springs of stiffness `ch`
(`hookeanForce`), pulling right by spring `i + 1` and left by spring `i`
(`template.tex:157-164`, Fig. `fig:resortes`). -/
noncomputable def particleNetForce {N : ℕ} (ch : ℝ) (n : Fin N → ℝ) (i : Fin (N - 1)) : ℝ :=
  hookeanForce ch 0 (n ⟨i.1 + 1, by omega⟩) -
    hookeanForce ch 0 (n ⟨i.1, by omega⟩)

theorem particleNetForce_def {N : ℕ} (ch : ℝ) (n : Fin N → ℝ) (i : Fin (N - 1)) :
    particleNetForce ch n i =
      hookeanForce ch 0 (n ⟨i.1 + 1, by omega⟩) -
        hookeanForce ch 0 (n ⟨i.1, by omega⟩) :=
  rfl

/-- Extension mapping the `N - 1` independent spring lengths `u : Fin N → ℝ` of an `(N + 1)`-spring
chain to all `N + 1` spring lengths by setting the last length to `M - ∑ i, u i`
(`template.tex:166-170`). -/
def extendLastConfig {N : ℕ} (M : ℝ) (u : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc u (M - ∑ i : Fin N, u i)

@[simp]
theorem extendLastConfig_castSucc {N : ℕ} (M : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    extendLastConfig M u i.castSucc = u i := by
  simp [extendLastConfig]

@[simp]
theorem extendLastConfig_last {N : ℕ} (M : ℝ) (u : Fin N → ℝ) :
    extendLastConfig M u (Fin.last N) = M - ∑ i : Fin N, u i := by
  simp [extendLastConfig]

@[simp]
theorem sum_extendLastConfig {N : ℕ} (M : ℝ) (u : Fin N → ℝ) :
    (∑ i : Fin (N + 1), extendLastConfig M u i) = M := by
  rw [Fin.sum_univ_castSucc, extendLastConfig_last]
  simp [extendLastConfig_castSucc]

/-- Reduced cost function in terms of the `N` independent variables `u : Fin N → ℝ` for `N + 1`
orders (`template.tex:168-170`):
`C_T = (N + 1) C_O + (C_H / 2) [ ∑_{i=1}^N u_i^2 + (M - ∑_{i=1}^N u_i)^2 - M ]`. -/
noncomputable def reducedCost {N : ℕ} (co ch M : ℝ) (u : Fin N → ℝ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) * co +
    ch / 2 * ((∑ i : Fin N, u i ^ 2) + (M - ∑ i : Fin N, u i) ^ 2 - M)

theorem reducedCost_def {N : ℕ} (co ch M : ℝ) (u : Fin N → ℝ) :
    reducedCost co ch M u =
      ((N + 1 : ℕ) : ℝ) * co +
        ch / 2 * ((∑ i : Fin N, u i ^ 2) + (M - ∑ i : Fin N, u i) ^ 2 - M) :=
  rfl

/-- `reducedCost` equals `relaxedCost` evaluated on `extendLastConfig M u`
(`template.tex:168-170`). -/
theorem relaxedCost_extendLastConfig {N : ℕ} (co ch M : ℝ) (u : Fin N → ℝ) :
    relaxedCost co ch (extendLastConfig M u) = reducedCost co ch M u := by
  rw [relaxedCost_eq_quadSum co ch M (sum_extendLastConfig M u), reducedCost_def,
    Fin.sum_univ_castSucc, extendLastConfig_last]
  simp only [extendLastConfig_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-! ### Fixed-`N` minimum, control parameter `\gamma`, optimal `N_{\tt op}`, and scaling -/

/-- Minimum total cost `C_{T,0}(N, M) = N C_O + (C_H / 2) M (M / N - 1)` for a fixed order count
`N` and horizon `M` (`template.tex:185`, Eq. `minct`). -/
noncomputable def minCostFixedOrders (co ch N M : ℝ) : ℝ :=
  N * co + ch / 2 * M * (M / N - 1)

theorem minCostFixedOrders_def (co ch N M : ℝ) :
    minCostFixedOrders co ch N M = N * co + ch / 2 * M * (M / N - 1) :=
  rfl

/-- Dimensionless control parameter `\gamma = 2 C_O / C_H` (`template.tex:200`, Eq. `func-gamma`).
-/
noncomputable def costRatio (co ch : ℝ) : ℝ :=
  2 * co / ch

theorem costRatio_def (co ch : ℝ) : costRatio co ch = 2 * co / ch := rfl

@[simp]
theorem costRatio_pos {co ch : ℝ} (hco : 0 < co) (hch : 0 < ch) : 0 < costRatio co ch := by
  rw [costRatio_def]
  positivity

/-- Optimal continuous order count `N_{\tt op}(\gamma, M)` (`template.tex:190-196`,
Eq. `func-por-partes`): equals `M` when `\gamma ≤ 1` and `\gamma^{-1/2} M = M / √\gamma` when
`\gamma > 1`. -/
noncomputable def optOrderCount (γ M : ℝ) : ℝ :=
  if γ ≤ 1 then M else M / Real.sqrt γ

theorem optOrderCount_def (γ M : ℝ) :
    optOrderCount γ M = if γ ≤ 1 then M else M / Real.sqrt γ :=
  rfl

@[simp]
theorem optOrderCount_of_le_one {γ : ℝ} (hγ : γ ≤ 1) (M : ℝ) :
    optOrderCount γ M = M := by
  rw [optOrderCount_def, ite_eq_left_iff]
  exact fun h ↦ absurd hγ h

@[simp]
theorem optOrderCount_of_gt_one {γ : ℝ} (hγ : 1 < γ) (M : ℝ) :
    optOrderCount γ M = M / Real.sqrt γ := by
  rw [optOrderCount_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hγ)

/-- Normalized optimal cost ratio `f(\gamma)` (`template.tex:210-216`, Eq. `func-partes`):
equals `1` for `\gamma ≤ 1` and `(2 √\gamma - 1) / \gamma` for `\gamma > 1`. -/
noncomputable def optCostFactor (γ : ℝ) : ℝ :=
  if γ ≤ 1 then 1 else (2 * Real.sqrt γ - 1) / γ

theorem optCostFactor_def (γ : ℝ) :
    optCostFactor γ = if γ ≤ 1 then 1 else (2 * Real.sqrt γ - 1) / γ :=
  rfl

@[simp]
theorem optCostFactor_of_le_one {γ : ℝ} (hγ : γ ≤ 1) : optCostFactor γ = 1 := by
  rw [optCostFactor_def, ite_eq_left_iff]
  exact fun h ↦ absurd hγ h

@[simp]
theorem optCostFactor_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    optCostFactor γ = (2 * Real.sqrt γ - 1) / γ := by
  rw [optCostFactor_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hγ)

/-- Optimal continuous total cost `C_T^{\tt op} = M C_O f(\gamma)` (`template.tex:205`, Eq. `ctop`).
-/
noncomputable def optTotalCost (co ch M : ℝ) : ℝ :=
  M * co * optCostFactor (costRatio co ch)

theorem optTotalCost_def (co ch M : ℝ) :
    optTotalCost co ch M = M * co * optCostFactor (costRatio co ch) :=
  rfl

/-- Intensive order density `\theta = N / M` (`template.tex:316`). -/
noncomputable def orderDensity (N M : ℝ) : ℝ :=
  N / M

theorem orderDensity_def (N M : ℝ) : orderDensity N M = N / M := rfl

/-- Intensive rescaled minimum cost
`\widetilde{C}_{T,0}(\theta) = \theta + (1 / \gamma)(1 / \theta - 1)`
(`template.tex:323`, Eq. `minctita`). -/
noncomputable def intensiveMinCost (γ θ : ℝ) : ℝ :=
  θ + 1 / γ * (1 / θ - 1)

theorem intensiveMinCost_def (γ θ : ℝ) :
    intensiveMinCost γ θ = θ + 1 / γ * (1 / θ - 1) :=
  rfl

/-! ### Balanced integer compositions, accumulated cost, and Economic Order Quantity (EOQ) -/

/-- List of `N` balanced order sizes for horizon `M`: `(N - R)` orders of size `M / N` followed by
`R` orders of size `M / N + 1`, where `R = M % N` (`template.tex:220, 258-261, 356-361`). -/
def balancedBlocksList (M N : ℕ) : List ℕ :=
  List.replicate (N - M % N) (M / N) ++ List.replicate (M % N) (M / N + 1)

@[simp]
theorem balancedBlocksList_length {M N : ℕ} (hN : 0 < N) :
    (balancedBlocksList M N).length = N := by
  have hmod : M % N < N := Nat.mod_lt M hN
  simp only [balancedBlocksList, List.length_append, List.length_replicate]
  omega

theorem balancedBlocksList_sum {M N : ℕ} (hN : 0 < N) :
    (balancedBlocksList M N).sum = M := by
  have hmod : M % N < N := Nat.mod_lt M hN
  have hdiv : (M / N) * N + M % N = M := by
    simpa [Nat.mul_comm] using Nat.div_add_mod M N
  simp only [balancedBlocksList, List.sum_append, List.sum_replicate, smul_eq_mul]
  calc
    (N - M % N) * (M / N) + M % N * (M / N + 1)
      = (N - M % N + M % N) * (M / N) + M % N := by ring
    _ = N * (M / N) + M % N := by rw [Nat.sub_add_cancel hmod.le]
    _ = (M / N) * N + M % N := by rw [Nat.mul_comm]
    _ = M := hdiv

theorem balancedBlocksList_pos {M N : ℕ} (hN : 0 < N) (hNM : N ≤ M) {b : ℕ}
    (hb : b ∈ balancedBlocksList M N) : 0 < b := by
  have hq : 0 < M / N := Nat.div_pos hNM hN
  simp only [balancedBlocksList, List.mem_append, List.mem_replicate] at hb
  rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Canonical balanced integer composition of `M` into `N` parts (`1 ≤ N ≤ M`), combining
`N - (M % N)` orders of size `M / N` and `M % N` orders of size `M / N + 1`
(`template.tex:220, 258-261`). -/
def balancedComp (M N : ℕ) (hN : 0 < N) (hNM : N ≤ M) : Composition M :=
  ⟨balancedBlocksList M N, fun hb ↦ balancedBlocksList_pos hN hNM hb, balancedBlocksList_sum hN⟩

@[simp]
theorem balancedComp_blocks (M N : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    (balancedComp M N hN hNM).blocks = balancedBlocksList M N :=
  rfl

@[simp]
theorem balancedComp_length (M N : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    (balancedComp M N hN hNM).length = N := by
  change (balancedBlocksList M N).length = N
  exact balancedBlocksList_length hN

/-- Accumulated total cost `C_A(d)` through the first `d` periods (`0 ≤ d ≤ M`) under replenishment
composition `c : Composition M` (`template.tex:400-405`, Fig. `fig7`): sums `co` for every order
placed at period `< d` and `ch * (l - i)` for every single-period batch consumed at period `l < d`
from the order placed at period `i`. -/
def accumulatedCost {R : Type*} [CommRing R] {M : ℕ} (co ch : R) (c : Composition M) (d : ℕ) : R :=
  let f := runScheduleOfComp c
  (((orderPeriodFinset f).filter (fun i : Fin M ↦ i.1 < d)).card : R) * co +
    ch * ∑ i : Fin M, ∑ l ∈ (blockFinset M i.1 (i.1 + f i)).filter (fun l : Fin M ↦ l.1 < d),
      ((l.1 - i.1 : ℕ) : R)

theorem accumulatedCost_def {R : Type*} [CommRing R] {M : ℕ} (co ch : R) (c : Composition M)
    (d : ℕ) :
    accumulatedCost co ch c d =
      let f := runScheduleOfComp c
      (((orderPeriodFinset f).filter (fun i : Fin M ↦ i.1 < d)).card : R) * co +
        ch * ∑ i : Fin M, ∑ l ∈ (blockFinset M i.1 (i.1 + f i)).filter (fun l : Fin M ↦ l.1 < d),
          ((l.1 - i.1 : ℕ) : R) :=
  rfl

/-- Classical Economic Order Quantity `EOQ = √(2 α C_O / c_h)` (`template.tex:370-372`, Eq. `EOQ`),
where `α` is the material requirement per period, `co` is the fixed ordering cost per order, and
`unitCh` (`c_h`) is the per-period holding cost of a single unit of product. -/
noncomputable def eoqQuantity (α co unitCh : ℝ) : ℝ :=
  Real.sqrt (2 * α * co / unitCh)

theorem eoqQuantity_def (α co unitCh : ℝ) :
    eoqQuantity α co unitCh = Real.sqrt (2 * α * co / unitCh) :=
  rfl

end Papers.arxiv_2502_06856
