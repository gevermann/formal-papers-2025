module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barış Ata, Wouter van Eekelen, Yuan Zhong,
   "A Computational Method for Solving the Stochastic Joint Replenishment Problem in High
   Dimensions", arXiv:2511.11830 (v2), https://arxiv.org/abs/2511.11830. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11830.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Discrete-Time SJRP MDP, Order-Up-To Equivalence, and State Truncation (`arXiv:2511.11830v2`)

Formalization of the discrete-time stochastic joint replenishment MDP dynamics, nonnegativity,
order-up-to Bellman reformulation (`prop:mdpequiv`, `eq:bellman_z`), cost coercivity with finite
nonnegative-integer sublevel sets, and truncated state-space invariance (`app:C1`, `minor1.tex`
lines 2837–2878) from `minor1.tex` (`arXiv:2511.11830v2`).

## Main declarations

* Dynamics & nonnegativity (`sec:mathmodel`, `app:C1`):
  `Papers.«arxiv-2511.11830».discreteInventoryState_mem_intLatticeSet`,
  `Papers.«arxiv-2511.11830».discreteInventoryState_le_of_nonneg_demand`,
  `Papers.«arxiv-2511.11830».discreteDiscountedCost_nonneg`.
* Order-up-to Bellman equivalence (`prop:mdpequiv`, `eq:bellman_z`):
  `Papers.«arxiv-2511.11830».discreteBellmanActionCost_eq_bellmanZ`,
  `Papers.«arxiv-2511.11830».discreteBellmanActionCost_sub_eq_bellmanZ`,
  `Papers.«arxiv-2511.11830».prop_mdpequiv_nonnegOrderSet`,
  `Papers.«arxiv-2511.11830».prop_mdpequiv_intLattice`.
* Coercivity & truncated state-space invariance (`app:C1`, `minor1.tex` lines 2837–2878):
  `Papers.«arxiv-2511.11830».sjrpStateCost_ge_norm_bound`,
  `Papers.«arxiv-2511.11830».sjrpOrderCost_ge_linear_bound`,
  `Papers.«arxiv-2511.11830».nonnegIntSublevel_finite`,
  `Papers.«arxiv-2511.11830».bellmanZ_nonnegIntSublevel_finite`,
  `Papers.«arxiv-2511.11830».truncatedStateSpace_invariant`,
  `Papers.«arxiv-2511.11830».prop_boundedOrderUpTo_and_stateTruncation`,
  `Papers.«arxiv-2511.11830».atkinsTwoDim_truncatedStateSpace_witness`.

## Source correspondence

* `minor1.tex` (`arXiv:2511.11830v2`): `sec:mathmodel`
  (`eq:inventorydynamics`, `eq:MDPobjective1`), `app:C1` (lines 2837–2878: `eq:bellman`,
  `prop:mdpequiv`, `eq:bellman_z`, bounded order-up-to and state-space truncation proposition),
  `tab:lowtestbed`, `tab:atkins12item_description`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped BigOperators

namespace Papers.arxiv_2511_11830

/-! ### Discrete Inventory Dynamics, Cost Nonnegativity, and Lattice Invariance -/

section LatticeAndNonneg

/-- Every nonnegative integer vector in `ℕ₀^d` belongs to `ℝ₊^d`. -/
theorem nonnegIntOrderSet_subset_nonnegOrderSet {d : ℕ} :
    nonnegIntOrderSet d ⊆ nonnegOrderSet d := by
  intro y hy
  rw [mem_nonnegOrderSet]
  rw [mem_nonnegIntOrderSet] at hy
  intro i
  obtain ⟨n, hn⟩ := hy i
  rw [hn]
  exact Nat.cast_nonneg n

/-- Every nonnegative integer vector in `ℕ₀^d` belongs to the integer lattice `ℤ^d`. -/
theorem nonnegIntOrderSet_subset_intLatticeSet {d : ℕ} :
    nonnegIntOrderSet d ⊆ intLatticeSet d := by
  intro y hy
  rw [mem_intLatticeSet]
  rw [mem_nonnegIntOrderSet] at hy
  intro i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨(n : ℤ), by simpa using hn⟩

/-- Total ordering cost is nonnegative for nonnegative order vectors whenever `0 ≤ c₀` and
`0 ≤ c_i`. -/
theorem sjrpOrderCost_nonneg {d : ℕ} {C : SJRPCosts d} {y : EuclideanSpace ℝ (Fin d)}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hy : y ∈ nonnegOrderSet d) :
    0 ≤ sjrpOrderCost C y := by
  rw [sjrpOrderCost_def]
  rw [mem_nonnegOrderSet] at hy
  split_ifs with hsum
  · exact add_nonneg hc₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hy i))
  · exact le_rfl

/-- Discrete inventory trajectory `eq:inventorydynamics` remains in `ℤ^d` whenever initial state,
orders, and demands lie in `ℤ^d`. -/
theorem discreteInventoryState_mem_intLatticeSet {d : ℕ} {Ω : Type*}
    {x : EuclideanSpace ℝ (Fin d)} {y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hx : x ∈ intLatticeSet d) (hy : ∀ n, y n ω ∈ intLatticeSet d)
    (hξ : ∀ n, ξ n ω ∈ intLatticeSet d) :
    ∀ n, discreteInventoryState x y ξ n ω ∈ intLatticeSet d := by
  intro n
  induction n with
  | zero =>
    rw [discreteInventoryState_zero]
    exact hx
  | succ n ih =>
    rw [discreteInventoryState_succ, mem_intLatticeSet]
    rw [mem_intLatticeSet] at ih
    have hyn := (mem_intLatticeSet).mp (hy n)
    have hξn := (mem_intLatticeSet).mp (hξ n)
    intro i
    obtain ⟨kx, hkx⟩ := ih i
    obtain ⟨ky, hky⟩ := hyn i
    obtain ⟨kξ, hkξ⟩ := hξn i
    refine ⟨kx + ky - kξ, ?_⟩
    simp only [PiLp.sub_apply, PiLp.add_apply, hkx, hky, hkξ]
    push_cast
    ring

/-- Lattice invariance specialization to nonnegative integer orders and demands `ℕ₀^d`. -/
theorem discreteInventoryState_mem_intLatticeSet_of_nonneg {d : ℕ} {Ω : Type*}
    {x : EuclideanSpace ℝ (Fin d)} {y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hx : x ∈ intLatticeSet d) (hy : ∀ n, y n ω ∈ nonnegIntOrderSet d)
    (hξ : ∀ n, ξ n ω ∈ nonnegIntOrderSet d) :
    ∀ n, discreteInventoryState x y ξ n ω ∈ intLatticeSet d :=
  discreteInventoryState_mem_intLatticeSet hx
    (fun n ↦ nonnegIntOrderSet_subset_intLatticeSet (hy n))
    (fun n ↦ nonnegIntOrderSet_subset_intLatticeSet (hξ n))

/-- Under nonnegative demand, if the post-order inventory level does not exceed `zbar`, then the
end-of-period inventory level also does not exceed `zbar`. -/
theorem discreteInventoryState_le_of_nonneg_demand {d : ℕ} {Ω : Type*}
    {x : EuclideanSpace ℝ (Fin d)} {y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {ω : Ω} {i : Fin d} {zbar : Fin d → ℝ}
    (hξ : 0 ≤ ξ n ω i)
    (hpost : discreteInventoryState x y ξ n ω i + y n ω i ≤ zbar i) :
    discreteInventoryState x y ξ (n + 1) ω i ≤ zbar i := by
  rw [discreteInventoryState_succ]
  simp only [PiLp.sub_apply, PiLp.add_apply]
  linarith

/-- Each discounted per-period cost term in `eq:MDPobjective1` is nonnegative under nonnegative
cost parameters, discount factor, and orders. -/
theorem discreteDiscountedCost_term_nonneg {d : ℕ} {Ω : Type*}
    {C : SJRPCosts d} {x : EuclideanSpace ℝ (Fin d)}
    {y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {n : ℕ} {ω : Ω}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i, 0 ≤ C.varCost i)
    (hh : ∀ i, 0 ≤ C.holdCost i) (hp : ∀ i, 0 ≤ C.penaltyCost i)
    (hγ : 0 ≤ C.discount) (hy : y n ω ∈ nonnegOrderSet d) :
    0 ≤ C.discount ^ n *
      (sjrpStateCost C (discreteInventoryState x y ξ (n + 1) ω) + sjrpOrderCost C (y n ω)) :=
  mul_nonneg (pow_nonneg hγ n)
    (add_nonneg (sjrpStateCost_nonneg C hh hp _) (sjrpOrderCost_nonneg hc₀ hc hy))

/-- Expected infinite-horizon discounted cost `eq:MDPobjective1` is nonnegative when all cost
parameters, the discount factor, and all order vectors are nonnegative. -/
theorem discreteDiscountedCost_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : SJRPCosts d} {x : EuclideanSpace ℝ (Fin d)}
    {y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i, 0 ≤ C.varCost i)
    (hh : ∀ i, 0 ≤ C.holdCost i) (hp : ∀ i, 0 ≤ C.penaltyCost i)
    (hγ : 0 ≤ C.discount) (hy : ∀ n ω, y n ω ∈ nonnegOrderSet d) :
    0 ≤ discreteDiscountedCost P C x y ξ := by
  rw [discreteDiscountedCost_def]
  exact integral_nonneg fun ω ↦ tsum_nonneg fun n ↦
    discreteDiscountedCost_term_nonneg hc₀ hc hh hp hγ (hy n ω)

end LatticeAndNonneg

/-! ### Order-Up-To Bellman Equivalence (`prop:mdpequiv`, `eq:bellman_z`) -/

section BellmanOrderUpToEquiv

/-- Pointwise equality between the action-based Bellman objective `eq:bellman` and the
order-up-to Bellman objective `eq:bellman_z` at `z = x + y` (`prop:mdpequiv`). -/
theorem discreteBellmanActionCost_eq_bellmanZ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d))
    (hint : Integrable
      (fun ω ↦ sjrpStateCost C (x + y - ξ ω) + C.discount * V (x + y - ξ ω)) P) :
    discreteBellmanActionCost P C ξ V x y = discreteBellmanZ P C ξ V x (x + y) := by
  rw [discreteBellmanActionCost_def, discreteBellmanZ_def, add_sub_cancel_left]
  have hrew :
      (fun ω ↦ sjrpStateCost C (x + y - ξ ω) + sjrpOrderCost C y +
          C.discount * V (x + y - ξ ω)) =
        (fun ω ↦ (sjrpStateCost C (x + y - ξ ω) + C.discount * V (x + y - ξ ω)) +
          sjrpOrderCost C y) := by
    ext ω
    ring
  rw [hrew, integral_add hint (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  ring

/-- Pointwise equality between `eq:bellman` at `y = z - x` and the order-up-to Bellman
objective `eq:bellman_z` at `z` (`prop:mdpequiv`). -/
theorem discreteBellmanActionCost_sub_eq_bellmanZ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω)) P) :
    discreteBellmanActionCost P C ξ V x (z - x) = discreteBellmanZ P C ξ V x z := by
  have hint' : Integrable
      (fun ω ↦ sjrpStateCost C (x + (z - x) - ξ ω) + C.discount * V (x + (z - x) - ξ ω)) P := by
    simpa [add_sub_cancel] using hint
  simpa [add_sub_cancel] using
    discreteBellmanActionCost_eq_bellmanZ P C ξ V x (z - x) hint'

/-- Exact image equality for the Bellman minimization over `y ∈ ℝ₊^d` versus `z ≥ x`
componentwise (`prop:mdpequiv`, `eq:bellman_z`). -/
theorem prop_mdpequiv_nonnegOrderSet_image {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hint : ∀ z : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, x i ≤ z i) →
      Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω)) P) :
    (discreteBellmanActionCost P C ξ V x) '' nonnegOrderSet d =
      (discreteBellmanZ P C ξ V x) '' {z | ∀ i : Fin d, x i ≤ z i} := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hzx : ∀ i : Fin d, x i ≤ (x + y) i := by
      intro i
      rw [mem_nonnegOrderSet] at hy
      simp only [PiLp.add_apply]
      linarith [hy i]
    refine ⟨x + y, hzx, ?_⟩
    exact (discreteBellmanActionCost_eq_bellmanZ P C ξ V x y (hint (x + y) hzx)).symm
  · rintro ⟨z, hzx, rfl⟩
    have hy : z - x ∈ nonnegOrderSet d := by
      rw [mem_nonnegOrderSet]
      intro i
      simp only [PiLp.sub_apply]
      linarith [hzx i]
    refine ⟨z - x, hy, ?_⟩
    exact discreteBellmanActionCost_sub_eq_bellmanZ P C ξ V x z (hint z hzx)

/-- Order-up-to Bellman value equality on `ℝ₊^d` via `sInf` (`prop:mdpequiv`, `eq:bellman_z`). -/
theorem prop_mdpequiv_nonnegOrderSet {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hint : ∀ z : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, x i ≤ z i) →
      Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω)) P) :
    sInf ((discreteBellmanActionCost P C ξ V x) '' nonnegOrderSet d) =
      sInf ((discreteBellmanZ P C ξ V x) '' {z | ∀ i : Fin d, x i ≤ z i}) := by
  rw [prop_mdpequiv_nonnegOrderSet_image P C ξ V x hint]

/-- Order-up-to `IsGLB` characterization on `ℝ₊^d` (`prop:mdpequiv`, `eq:bellman_z`). -/
theorem prop_mdpequiv_nonnegOrderSet_isGLB {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : ℝ)
    (hint : ∀ z : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, x i ≤ z i) →
      Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω)) P) :
    IsGLB ((discreteBellmanActionCost P C ξ V x) '' nonnegOrderSet d) v ↔
      IsGLB ((discreteBellmanZ P C ξ V x) '' {z | ∀ i : Fin d, x i ≤ z i}) v := by
  rw [prop_mdpequiv_nonnegOrderSet_image P C ξ V x hint]

/-- Exact image equality for the Bellman minimization over integer orders `y ∈ ℕ₀^d` versus
integer order-up-to levels `z ∈ ℤ^d` with `z ≥ x` (`prop:mdpequiv`, `eq:bellman_z`). -/
theorem prop_mdpequiv_intLattice_image {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ intLatticeSet d)
    (hint : ∀ z ∈ intLatticeSet d, (∀ i : Fin d, x i ≤ z i) →
      Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω)) P) :
    (discreteBellmanActionCost P C ξ V x) '' nonnegIntOrderSet d =
      (discreteBellmanZ P C ξ V x) ''
        {z ∈ intLatticeSet d | ∀ i : Fin d, x i ≤ z i} := by
  rw [mem_intLatticeSet] at hx
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_nonnegIntOrderSet] at hy
    have hz_lat : x + y ∈ intLatticeSet d := by
      rw [mem_intLatticeSet]
      intro i
      obtain ⟨kx, hkx⟩ := hx i
      obtain ⟨ny, hny⟩ := hy i
      refine ⟨kx + ny, ?_⟩
      simp only [PiLp.add_apply, hkx, hny]
      push_cast
      ring
    have hzx : ∀ i : Fin d, x i ≤ (x + y) i := by
      intro i
      obtain ⟨ny, hny⟩ := hy i
      simp only [PiLp.add_apply, hny]
      linarith [Nat.cast_nonneg (α := ℝ) ny]
    refine ⟨x + y, ⟨hz_lat, hzx⟩, ?_⟩
    exact (discreteBellmanActionCost_eq_bellmanZ P C ξ V x y (hint (x + y) hz_lat hzx)).symm
  · rintro ⟨z, ⟨hz_lat, hzx⟩, rfl⟩
    rw [mem_intLatticeSet] at hz_lat
    have hy : z - x ∈ nonnegIntOrderSet d := by
      rw [mem_nonnegIntOrderSet]
      intro i
      obtain ⟨kx, hkx⟩ := hx i
      obtain ⟨kz, hkz⟩ := hz_lat i
      have hle : kx ≤ kz := by
        have : (kx : ℝ) ≤ (kz : ℝ) := by simpa [hkx, hkz] using hzx i
        exact_mod_cast this
      refine ⟨(kz - kx).toNat, ?_⟩
      simp only [PiLp.sub_apply, hkz, hkx]
      have hnn : 0 ≤ kz - kx := sub_nonneg.mpr hle
      have hcast : (((kz - kx).toNat : ℤ) : ℝ) = ((kz - kx : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hnn]
      push_cast at hcast ⊢
      linarith
    refine ⟨z - x, hy, ?_⟩
    exact discreteBellmanActionCost_sub_eq_bellmanZ P C ξ V x z
      (hint z (mem_intLatticeSet.mpr hz_lat) hzx)

/-- Order-up-to Bellman value equality on the discrete integer lattice `ℕ₀^d` / `ℤ^d`
(`prop:mdpequiv`, `eq:bellman_z`). -/
theorem prop_mdpequiv_intLattice {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ intLatticeSet d)
    (hint : ∀ z ∈ intLatticeSet d, (∀ i : Fin d, x i ≤ z i) →
      Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω)) P) :
    sInf ((discreteBellmanActionCost P C ξ V x) '' nonnegIntOrderSet d) =
      sInf ((discreteBellmanZ P C ξ V x) ''
        {z ∈ intLatticeSet d | ∀ i : Fin d, x i ≤ z i}) := by
  rw [prop_mdpequiv_intLattice_image P C ξ V hx hint]

/-- Order-up-to `IsGLB` characterization on the discrete integer lattice `ℕ₀^d` / `ℤ^d`
(`prop:mdpequiv`, `eq:bellman_z`). -/
theorem prop_mdpequiv_intLattice_isGLB {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : SJRPCosts d)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ intLatticeSet d) (v : ℝ)
    (hint : ∀ z ∈ intLatticeSet d, (∀ i : Fin d, x i ≤ z i) →
      Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω)) P) :
    IsGLB ((discreteBellmanActionCost P C ξ V x) '' nonnegIntOrderSet d) v ↔
      IsGLB ((discreteBellmanZ P C ξ V x) ''
        {z ∈ intLatticeSet d | ∀ i : Fin d, x i ≤ z i}) v := by
  rw [prop_mdpequiv_intLattice_image P C ξ V hx hint]

end BellmanOrderUpToEquiv

/-! ### Coercivity, Finite Action Sublevel Sets, and Truncated State-Space Invariance (`app:C1`) -/

section CoercivityAndTruncation

/-- Componentwise linear coercivity bound on `sjrpStateCost`: if every holding and penalty cost is
at least `h_min`, then `h_min * ∑ i, |z i| ≤ sjrpStateCost C z`. -/
theorem sjrpStateCost_ge_norm_bound {d : ℕ} (C : SJRPCosts d) {h_min : ℝ}
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (z : EuclideanSpace ℝ (Fin d)) :
    h_min * ∑ i : Fin d, |z i| ≤ sjrpStateCost C z := by
  rw [sjrpStateCost_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hzi : 0 ≤ z i
  · rw [sjrpItemStateCost_of_nonneg hzi, abs_of_nonneg hzi]
    exact mul_le_mul_of_nonneg_right (hh i) hzi
  · have hzlt : z i < 0 := not_le.mp hzi
    rw [sjrpItemStateCost_of_neg hzlt, abs_of_neg hzlt]
    have hnn : 0 ≤ -z i := by linarith
    have hmul := mul_le_mul_of_nonneg_right (hp i) hnn
    linarith

/-- Explicit `min_i min(h_i, p_i)` norm lower bound on `sjrpStateCost` for nonempty item sets
(`0 < d`). -/
theorem sjrpStateCost_ge_inf_norm_bound {d : ℕ} [NeZero d] (C : SJRPCosts d)
    (z : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ min (C.holdCost i) (C.penaltyCost i)) *
        ∑ i : Fin d, |z i| ≤ sjrpStateCost C z := by
  refine sjrpStateCost_ge_norm_bound C ?_ ?_ z
  · intro i
    exact (Finset.inf'_le (fun j ↦ min (C.holdCost j) (C.penaltyCost j)) (Finset.mem_univ i)).trans
      (min_le_left _ _)
  · intro i
    exact (Finset.inf'_le (fun j ↦ min (C.holdCost j) (C.penaltyCost j)) (Finset.mem_univ i)).trans
      (min_le_right _ _)

/-- Linear lower bound on `sjrpOrderCost`: for nonnegative orders `y ∈ ℝ₊^d` and `0 ≤ c₀`,
`∑ i, c_i y_i ≤ sjrpOrderCost C y`. -/
theorem sjrpOrderCost_ge_linear_bound {d : ℕ} (C : SJRPCosts d)
    (hc₀ : 0 ≤ C.fixedCost) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ nonnegOrderSet d) :
    ∑ i : Fin d, C.varCost i * y i ≤ sjrpOrderCost C y := by
  rw [sjrpOrderCost_def]
  rw [mem_nonnegOrderSet] at hy
  split_ifs with hsum
  · linarith
  · have hsum_le : ∑ i : Fin d, y i ≤ 0 := not_lt.mp hsum
    have hy_zero : ∀ i ∈ (Finset.univ : Finset (Fin d)), y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hy i).mp (le_antisymm hsum_le
        (Finset.sum_nonneg fun i _ ↦ hy i))
    have hvar_zero : ∑ i : Fin d, C.varCost i * y i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hy_zero i hi, mul_zero]
    linarith

/-- Uniform lower bound on `sjrpOrderCost C (z - x)` over all nonnegative order-up-to vectors
`z ∈ ℝ₊^d`, even when `z` is smaller than `x` in some coordinates. -/
theorem sjrpOrderCost_sub_ge_neg_const {d : ℕ} (C : SJRPCosts d)
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (x : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ nonnegOrderSet d) :
    -(∑ i : Fin d, C.varCost i * max (x i) 0) ≤ sjrpOrderCost C (z - x) := by
  rw [sjrpOrderCost_def]
  rw [mem_nonnegOrderSet] at hz
  have hconst_nonneg : 0 ≤ ∑ i : Fin d, C.varCost i * max (x i) 0 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (le_max_right _ _)
  split_ifs with hsum
  · have hterm : ∀ i : Fin d, -(C.varCost i * max (x i) 0) ≤ C.varCost i * (z - x) i := by
      intro i
      simp only [PiLp.sub_apply]
      have hle : -max (x i) 0 ≤ z i - x i := by
        have h1 := le_max_left (x i) 0
        linarith [hz i]
      calc
        -(C.varCost i * max (x i) 0) = C.varCost i * (-max (x i) 0) := by ring
        _ ≤ C.varCost i * (z i - x i) := mul_le_mul_of_nonneg_left hle (hc i)
    calc
      -(∑ i : Fin d, C.varCost i * max (x i) 0)
        = ∑ i : Fin d, -(C.varCost i * max (x i) 0) := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin d, C.varCost i * (z - x) i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ C.fixedCost + ∑ i : Fin d, C.varCost i * (z - x) i := le_add_of_nonneg_left hc₀
  · linarith

private theorem sjrpItemStateCost_eq_pos_neg (h p u : ℝ) :
    sjrpItemStateCost h p u = h * max u 0 + p * max (-u) 0 := by
  by_cases hu : 0 ≤ u
  · rw [sjrpItemStateCost_of_nonneg hu, max_eq_left hu, max_eq_right (by linarith)]
    ring
  · have hlt : u < 0 := not_le.mp hu
    rw [sjrpItemStateCost_of_neg hlt, max_eq_right hlt.le, max_eq_left (by linarith)]
    ring

/-- Integrability of `ω ↦ sjrpStateCost C (z - ξ ω)` whenever each demand coordinate `ξ · i`
is integrable on a probability space. -/
theorem integrable_sjrpStateCost_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i : Fin d, Integrable (fun ω ↦ ξ ω i) P)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ sjrpStateCost C (z - ξ ω)) P := by
  have hfun : (fun ω ↦ sjrpStateCost C (z - ξ ω)) =
      fun ω ↦ ∑ i : Fin d,
        (C.holdCost i * max (z i - ξ ω i) 0 + C.penaltyCost i * max (-(z i - ξ ω i)) 0) := by
    ext ω
    rw [sjrpStateCost_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply]
    exact sjrpItemStateCost_eq_pos_neg (C.holdCost i) (C.penaltyCost i) (z i - ξ ω i)
  rw [hfun]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hd : Integrable (fun ω ↦ z i - ξ ω i) P := (integrable_const (z i)).sub (hξ i)
  exact ((hd.sup (integrable_const 0)).const_mul _).add
    (((hd.neg).sup (integrable_const 0)).const_mul _)

/-- Lower bound on expected state cost `E[f(z - ξ)]` via `h_min * ∑ i, |z i|`. -/
theorem expected_sjrpStateCost_ge_norm_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d) {h_min : ℝ}
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (hh_pos : 0 ≤ h_min) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i : Fin d, Integrable (fun ω ↦ ξ ω i) P) (z : EuclideanSpace ℝ (Fin d)) :
    h_min * ∑ i : Fin d, |z i| - h_min * ∑ i : Fin d, ∫ ω, |ξ ω i| ∂P ≤
      ∫ ω, sjrpStateCost C (z - ξ ω) ∂P := by
  have hlow_int : Integrable (fun ω ↦ h_min * (∑ i : Fin d, |z i| - ∑ i : Fin d, |ξ ω i|)) P :=
    ((integrable_const _).sub (integrable_finsetSum _ fun i _ ↦ (hξ i).abs)).const_mul _
  have hmono : ∀ ω, h_min * (∑ i : Fin d, |z i| - ∑ i : Fin d, |ξ ω i|) ≤
      sjrpStateCost C (z - ξ ω) := by
    intro ω
    have htri : ∑ i : Fin d, |z i| - ∑ i : Fin d, |ξ ω i| ≤ ∑ i : Fin d, |(z - ξ ω) i| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      linarith [abs_sub_abs_le_abs_sub (z i) (ξ ω i)]
    exact (mul_le_mul_of_nonneg_left htri hh_pos).trans (sjrpStateCost_ge_norm_bound C hh hp _)
  have hint_mono := integral_mono hlow_int (integrable_sjrpStateCost_sub C hξ z) hmono
  have hlhs :
      ∫ ω, h_min * (∑ i : Fin d, |z i| - ∑ i : Fin d, |ξ ω i|) ∂P =
        h_min * ∑ i : Fin d, |z i| - h_min * ∑ i : Fin d, ∫ ω, |ξ ω i| ∂P := by
    rw [integral_const_mul, integral_sub (integrable_const _)
      (integrable_finsetSum _ fun i _ ↦ (hξ i).abs)]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ fun i _ ↦ (hξ i).abs, mul_sub]
  linarith

/-- Linear-in-norm lower bound on the expected one-period order-up-to cost
`c(z - x) + E[f(z - ξ)]` over `z ∈ ℝ₊^d`. -/
theorem sjrpOnePeriodOrderUpToCost_ge_linear_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d) {h_min : ℝ}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (hh_pos : 0 ≤ h_min) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i : Fin d, Integrable (fun ω ↦ ξ ω i) P)
    (x : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ nonnegOrderSet d) :
    h_min * ∑ i : Fin d, |z i| -
        (∑ i : Fin d, C.varCost i * max (x i) 0 + h_min * ∑ i : Fin d, ∫ ω, |ξ ω i| ∂P) ≤
      sjrpOrderCost C (z - x) + ∫ ω, sjrpStateCost C (z - ξ ω) ∂P := by
  have h1 := sjrpOrderCost_sub_ge_neg_const C hc₀ hc x hz
  have h2 := expected_sjrpStateCost_ge_norm_bound C hh hp hh_pos hξ z
  linarith

/-- Coercivity of the one-period order-up-to cost: for `0 < h_min`, the cost exceeds any
threshold `M` once `∑ i, |z i|` is sufficiently large (`app:C1`). -/
theorem sjrpOnePeriodOrderUpToCost_coercive {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d) {h_min : ℝ}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (hh_pos : 0 < h_min) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i : Fin d, Integrable (fun ω ↦ ξ ω i) P)
    (x : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    ∃ R : ℝ, ∀ z ∈ nonnegOrderSet d, R ≤ ∑ i : Fin d, |z i| →
      M < sjrpOrderCost C (z - x) + ∫ ω, sjrpStateCost C (z - ξ ω) ∂P := by
  let K : ℝ := M + 1 + ∑ i : Fin d, C.varCost i * max (x i) 0 +
    h_min * ∑ i : Fin d, ∫ ω, |ξ ω i| ∂P
  refine ⟨K / h_min, fun z hz hR ↦ ?_⟩
  have hbound := sjrpOnePeriodOrderUpToCost_ge_linear_bound C hc₀ hc hh hp hh_pos.le hξ x hz
  have hmul : K ≤ h_min * ∑ i : Fin d, |z i| := by
    calc
      K = h_min * (K / h_min) := by field_simp [hh_pos.ne']
      _ ≤ h_min * ∑ i : Fin d, |z i| := mul_le_mul_of_nonneg_left hR hh_pos.le
  dsimp only [K] at hmul
  linarith

/-- Boundedness of the nonnegative integer sublevel set `{z ∈ ℕ₀^d | c(z-x) + E[f(z-ξ)] ≤ M}`
(`app:C1`). -/
theorem nonnegIntSublevel_bounded {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d) {h_min : ℝ}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (hh_pos : 0 < h_min) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i : Fin d, Integrable (fun ω ↦ ξ ω i) P)
    (x : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    ∃ B : ℕ, ∀ z ∈ {z ∈ nonnegIntOrderSet d |
        sjrpOrderCost C (z - x) + ∫ ω, sjrpStateCost C (z - ξ ω) ∂P ≤ M},
      ∀ i : Fin d, ∃ n : ℕ, n ≤ B ∧ z i = n := by
  let K : ℝ := M + ∑ i : Fin d, C.varCost i * max (x i) 0 +
    h_min * ∑ i : Fin d, ∫ ω, |ξ ω i| ∂P
  refine ⟨Nat.floor (K / h_min), fun z ⟨hz_int, hzM⟩ i ↦ ?_⟩
  have hz_nn : z ∈ nonnegOrderSet d := nonnegIntOrderSet_subset_nonnegOrderSet hz_int
  have hbound := sjrpOnePeriodOrderUpToCost_ge_linear_bound C hc₀ hc hh hp hh_pos.le hξ x hz_nn
  have hsum_le : ∑ j : Fin d, |z j| ≤ K / h_min := by
    rw [le_div_iff₀ hh_pos]
    dsimp only [K]
    linarith
  rw [mem_nonnegIntOrderSet] at hz_int
  obtain ⟨n, hn⟩ := hz_int i
  refine ⟨n, ?_, hn⟩
  have hn_le_sum : (n : ℝ) ≤ ∑ j : Fin d, |z j| := by
    calc
      (n : ℝ) = |z i| := by rw [hn, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ ∑ j : Fin d, |z j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
  exact Nat.le_floor (hn_le_sum.trans hsum_le)

/-- Finiteness of the nonnegative integer sublevel set `{z ∈ ℕ₀^d | c(z-x) + E[f(z-ξ)] ≤ M}`
(`app:C1`). -/
theorem nonnegIntSublevel_finite {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d) {h_min : ℝ}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (hh_pos : 0 < h_min) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i : Fin d, Integrable (fun ω ↦ ξ ω i) P)
    (x : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    Set.Finite {z ∈ nonnegIntOrderSet d |
      sjrpOrderCost C (z - x) + ∫ ω, sjrpStateCost C (z - ξ ω) ∂P ≤ M} := by
  obtain ⟨B, hB⟩ := nonnegIntSublevel_bounded C hc₀ hc hh hp hh_pos hξ x M
  let embed : (Fin d → Fin (B + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun g ↦ WithLp.toLp 2 (fun i ↦ ((g i : ℕ) : ℝ))
  refine (Set.finite_range embed).subset fun z hz ↦ ?_
  choose f hf_le hf_eq using hB z hz
  refine ⟨fun i ↦ ⟨f i, Nat.lt_succ_of_le (hf_le i)⟩, ?_⟩
  ext i
  exact (hf_eq i).symm

/-- Finiteness of the nonnegative integer sublevel set of the order-up-to Bellman objective
`discreteBellmanZ` when the continuation value `V` is nonnegative (`app:C1`). -/
theorem bellmanZ_nonnegIntSublevel_finite {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d) {h_min : ℝ}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (hh_pos : 0 < h_min) (hγ : 0 ≤ C.discount)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i : Fin d, Integrable (fun ω ↦ ξ ω i) P)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_nonneg : ∀ u, 0 ≤ V u)
    (hV_int : ∀ z ∈ nonnegIntOrderSet d, Integrable (fun ω ↦ V (z - ξ ω)) P)
    (x : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    Set.Finite {z ∈ nonnegIntOrderSet d | discreteBellmanZ P C ξ V x z ≤ M} := by
  refine (nonnegIntSublevel_finite C hc₀ hc hh hp hh_pos hξ x M).subset ?_
  intro z ⟨hz_int, hz_bell⟩
  refine ⟨hz_int, ?_⟩
  rw [discreteBellmanZ_def] at hz_bell
  have hf_int := integrable_sjrpStateCost_sub C hξ z
  have hle : ∫ ω, sjrpStateCost C (z - ξ ω) ∂P ≤
      ∫ ω, sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω) ∂P := by
    refine integral_mono hf_int (hf_int.add ((hV_int z hz_int).const_mul C.discount)) fun ω ↦ ?_
    linarith [mul_nonneg hγ (hV_nonneg (z - ξ ω))]
  linarith

/-- Truncated state-space invariance (`app:C1`): under nonnegative demand and a policy that at each
period either places no order (`y n ω = 0`) or keeps the post-order inventory bounded by `zbar`,
if `xbar ≥ zbar` and `X(0) ≤ xbar`, then `X(n) ≤ xbar` for all `n`. -/
theorem truncatedStateSpace_invariant {d : ℕ} {Ω : Type*}
    {x : EuclideanSpace ℝ (Fin d)} {y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ω : Ω} {zbar xbar : Fin d → ℝ}
    (hξ : ∀ n i, 0 ≤ ξ n ω i)
    (hzx : ∀ i, zbar i ≤ xbar i)
    (hpol : ∀ n, y n ω = 0 ∨ ∀ i, discreteInventoryState x y ξ n ω i + y n ω i ≤ zbar i)
    (hx : ∀ i, x i ≤ xbar i) :
    ∀ n i, discreteInventoryState x y ξ n ω i ≤ xbar i := by
  intro n
  induction n with
  | zero =>
    intro i
    rw [discreteInventoryState_zero]
    exact hx i
  | succ n ih =>
    intro i
    rcases hpol n with hy0 | hpost
    · have hpost_xbar : discreteInventoryState x y ξ n ω i + y n ω i ≤ xbar i := by
        rw [hy0]
        simp only [PiLp.zero_apply, add_zero]
        exact ih i
      exact discreteInventoryState_le_of_nonneg_demand (hξ n i) hpost_xbar
    · exact (discreteInventoryState_le_of_nonneg_demand (hξ n i) (hpost i)).trans (hzx i)

/-- Integer-lattice truncated state-space invariance (`app:C1`): under nonnegative integer orders
and demands bounded post-order by `zbar ≤ xbar`, the trajectory stays in `{s ∈ ℤ^d | s ≤ xbar}`. -/
theorem truncatedStateSpace_intLattice_invariant {d : ℕ} {Ω : Type*}
    {x : EuclideanSpace ℝ (Fin d)} {y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ω : Ω} {zbar xbar : Fin d → ℝ}
    (hx_lat : x ∈ intLatticeSet d)
    (hy_lat : ∀ n, y n ω ∈ nonnegIntOrderSet d)
    (hξ_lat : ∀ n, ξ n ω ∈ nonnegIntOrderSet d)
    (hzx : ∀ i, zbar i ≤ xbar i)
    (hpol : ∀ n, y n ω = 0 ∨ ∀ i, discreteInventoryState x y ξ n ω i + y n ω i ≤ zbar i)
    (hx : ∀ i, x i ≤ xbar i) :
    ∀ n, discreteInventoryState x y ξ n ω ∈ {s ∈ intLatticeSet d | ∀ i, s i ≤ xbar i} := by
  have hξ_nn : ∀ n i, 0 ≤ ξ n ω i := fun n ↦
    (mem_nonnegOrderSet).mp (nonnegIntOrderSet_subset_nonnegOrderSet (hξ_lat n))
  intro n
  exact ⟨discreteInventoryState_mem_intLatticeSet_of_nonneg hx_lat hy_lat hξ_lat n,
    truncatedStateSpace_invariant hξ_nn hzx hpol hx n⟩

/-- Bounded order-up-to action space and lossless state-space truncation proposition (`app:C1`,
`minor1.tex` lines 2837–2878; proposition at lines 2870–2878): under nonnegative integer demand,
nonnegative integer optimal order-up-to vector `Sstar ∈ ℕ₀^d`, and initial state `x ≤ Sstar`,
coercivity yields a finite bounded set `𝒵 ⊆ ℕ₀^d` containing `Sstar` with coordinate upper bound
`B`, and for any truncation threshold `xbar ≥ B`, any policy ordering within `𝒵` remains in the
truncated lattice `𝒳 = {s ∈ ℤ^d | ∀ i, s i ≤ xbar i}` without loss of optimality. -/
theorem prop_boundedOrderUpTo_and_stateTruncation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SJRPCosts d) {h_min : ℝ}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hh : ∀ i : Fin d, h_min ≤ C.holdCost i)
    (hp : ∀ i : Fin d, h_min ≤ C.penaltyCost i)
    (hh_pos : 0 < h_min) {x Sstar : EuclideanSpace ℝ (Fin d)}
    (hx_lat : x ∈ intLatticeSet d) (hS : Sstar ∈ nonnegIntOrderSet d)
    (hxS : ∀ i : Fin d, x i ≤ Sstar i)
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ0_int : ∀ i : Fin d, Integrable (fun ω ↦ ξ 0 ω i) P)
    (hξ_lat : ∀ n ω, ξ n ω ∈ nonnegIntOrderSet d) :
    ∃ (𝒵 : Set (EuclideanSpace ℝ (Fin d))) (B : ℕ),
      𝒵 ⊆ nonnegIntOrderSet d ∧ 𝒵.Finite ∧ Sstar ∈ 𝒵 ∧
      (∀ z ∈ 𝒵, ∀ i : Fin d, 0 ≤ z i ∧ z i ≤ B) ∧
      ∀ (xbar : Fin d → ℝ), (∀ i : Fin d, (B : ℝ) ≤ xbar i) →
        let 𝒳 : Set (EuclideanSpace ℝ (Fin d)) := {s ∈ intLatticeSet d | ∀ i : Fin d, s i ≤ xbar i}
        (∀ (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω),
          (∀ n, y n ω ∈ nonnegIntOrderSet d) →
          (∀ n, y n ω = 0 ∨ ∃ z ∈ 𝒵, ∀ i : Fin d,
            discreteInventoryState x y ξ n ω i + y n ω i ≤ z i) →
          ∀ n, discreteInventoryState x y ξ n ω ∈ 𝒳) ∧
        (∀ (U : Set (ℕ → Ω → EuclideanSpace ℝ (Fin d))) (yStar : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
          yStar ∈ U →
          (∀ y ∈ U, discreteDiscountedCost P C x yStar ξ ≤ discreteDiscountedCost P C x y ξ) →
          (∀ ω n, yStar n ω ∈ nonnegIntOrderSet d) →
          (∀ ω n, yStar n ω = 0 ∨ ∃ z ∈ 𝒵, ∀ i : Fin d,
            discreteInventoryState x yStar ξ n ω i + yStar n ω i ≤ z i) →
          discreteValueFunction P C x ξ U =
            discreteValueFunction P C x ξ
            {y ∈ U | ∀ n ω, discreteInventoryState x y ξ n ω ∈ 𝒳}) := by
  let M : ℝ := sjrpOrderCost C (Sstar - x) + ∫ ω, sjrpStateCost C (Sstar - ξ 0 ω) ∂P
  let 𝒵 : Set (EuclideanSpace ℝ (Fin d)) :=
    {z ∈ nonnegIntOrderSet d | sjrpOrderCost C (z - x) + ∫ ω, sjrpStateCost C (z - ξ 0 ω) ∂P ≤ M}
  obtain ⟨B, hB⟩ := nonnegIntSublevel_bounded C hc₀ hc hh hp hh_pos hξ0_int x M
  have h𝒵_fin : 𝒵.Finite := nonnegIntSublevel_finite C hc₀ hc hh hp hh_pos hξ0_int x M
  have h𝒵_sub : 𝒵 ⊆ nonnegIntOrderSet d := fun _ hz ↦ hz.1
  have hS_mem : Sstar ∈ 𝒵 := ⟨hS, le_rfl⟩
  have h𝒵_bdd : ∀ z ∈ 𝒵, ∀ i : Fin d, 0 ≤ z i ∧ z i ≤ B := by
    intro z hz i
    obtain ⟨n, hn_le, hn_eq⟩ := hB z hz i
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact Nat.cast_nonneg n
    · rw [hn_eq]
      exact_mod_cast hn_le
  refine ⟨𝒵, B, h𝒵_sub, h𝒵_fin, hS_mem, h𝒵_bdd, ?_⟩
  intro xbar hxbar 𝒳
  have hS_le_B : ∀ i : Fin d, Sstar i ≤ B := fun i ↦ (h𝒵_bdd Sstar hS_mem i).2
  have hx_le_xbar : ∀ i : Fin d, x i ≤ xbar i :=
    fun i ↦ ((hxS i).trans (hS_le_B i)).trans (hxbar i)
  have hinv : ∀ (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω),
      (∀ n, y n ω ∈ nonnegIntOrderSet d) →
      (∀ n, y n ω = 0 ∨ ∃ z ∈ 𝒵, ∀ i : Fin d,
        discreteInventoryState x y ξ n ω i + y n ω i ≤ z i) →
      ∀ n, discreteInventoryState x y ξ n ω ∈ 𝒳 := by
    intro y ω hy_lat hpol n
    refine truncatedStateSpace_intLattice_invariant hx_lat hy_lat (fun k ↦ hξ_lat k ω)
      hxbar ?_ hx_le_xbar n
    intro k
    rcases hpol k with hy0 | ⟨z, hz, hpost⟩
    · exact Or.inl hy0
    · exact Or.inr fun i ↦ (hpost i).trans (h𝒵_bdd z hz i).2
  refine ⟨hinv, ?_⟩
  intro U yStar hyU hopt hy_lat hpol
  have hyStar_trunc : yStar ∈ {y ∈ U | ∀ n ω, discreteInventoryState x y ξ n ω ∈ 𝒳} :=
    ⟨hyU, fun n ω ↦ hinv yStar ω (hy_lat ω) (hpol ω) n⟩
  rw [discreteValueFunction_def, discreteValueFunction_def]
  have h1 : IsGLB ((fun y ↦ discreteDiscountedCost P C x y ξ) '' U)
      (discreteDiscountedCost P C x yStar ξ) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hopt y hy
    · intro b hb
      exact hb ⟨yStar, hyU, rfl⟩
  have h2 : IsGLB ((fun y ↦ discreteDiscountedCost P C x y ξ) ''
      {y ∈ U | ∀ n ω, discreteInventoryState x y ξ n ω ∈ 𝒳})
      (discreteDiscountedCost P C x yStar ξ) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hopt y hy.1
    · intro b hb
      exact hb ⟨yStar, hyStar_trunc, rfl⟩
  rw [h1.csInf_eq ⟨_, ⟨yStar, hyU, rfl⟩⟩, h2.csInf_eq ⟨_, ⟨yStar, hyStar_trunc, rfl⟩⟩]

/-- Admissibility of the two-dimensional base test parameters `atkinsTwoDimBaseCosts`
(`tab:atkins12item_description`): nonnegative fixed/variable costs, holding/penalty costs at least
`2`, and `discount ∈ (0, 1)`. -/
theorem atkinsTwoDimBaseCosts_admissible :
    0 ≤ atkinsTwoDimBaseCosts.fixedCost ∧
      (∀ i : Fin 2, 0 ≤ atkinsTwoDimBaseCosts.varCost i) ∧
      (∀ i : Fin 2, (2 : ℝ) ≤ atkinsTwoDimBaseCosts.holdCost i) ∧
      (∀ i : Fin 2, (2 : ℝ) ≤ atkinsTwoDimBaseCosts.penaltyCost i) ∧
      (0 < atkinsTwoDimBaseCosts.discount ∧ atkinsTwoDimBaseCosts.discount < 1) := by
  rw [atkinsTwoDimBaseCosts_def]
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num

/-- Non-vacuous coercivity and `[0, 100]^2` truncation witness on `atkinsTwoDimBaseCosts`
(`app:C1`): starting from `x = 0` under unit demand, ordering up to `(10, 10)` keeps the entire
state trajectory in `{s ∈ ℤ^2 | ∀ i, s i ≤ 100}` and places `(10, 10)` inside a finite sublevel
set of the expected one-period cost. -/
theorem atkinsTwoDim_truncatedStateSpace_witness :
    let P : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1, 1]
    let y : ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun n _ ↦ if n = 0 then WithLp.toLp 2 ![10, 10] else WithLp.toLp 2 ![1, 1]
    (∀ z : EuclideanSpace ℝ (Fin 2),
      2 * ∑ i : Fin 2, |z i| ≤ sjrpStateCost atkinsTwoDimBaseCosts z) ∧
      (∀ n, discreteInventoryState 0 y ξ n () ∈ {s ∈ intLatticeSet 2 | ∀ i, s i ≤ 100}) ∧
      WithLp.toLp 2 ![10, 10] ∈ {z ∈ nonnegIntOrderSet 2 |
        (∀ i, z i ≤ 100) ∧
        sjrpOrderCost atkinsTwoDimBaseCosts (z - 0) +
          ∫ ω, sjrpStateCost atkinsTwoDimBaseCosts (z - ξ 0 ω) ∂P ≤ 100} := by
  dsimp only
  have hadm := atkinsTwoDimBaseCosts_admissible
  have hcoerc : ∀ z : EuclideanSpace ℝ (Fin 2),
      2 * ∑ i : Fin 2, |z i| ≤ sjrpStateCost atkinsTwoDimBaseCosts z :=
    sjrpStateCost_ge_norm_bound atkinsTwoDimBaseCosts hadm.2.2.1 hadm.2.2.2.1
  have hstate : ∀ n, discreteInventoryState (0 : EuclideanSpace ℝ (Fin 2))
      (fun n _ ↦ if n = 0 then WithLp.toLp 2 ![10, 10] else WithLp.toLp 2 ![1, 1])
      (fun _ _ ↦ WithLp.toLp 2 ![1, 1]) n () =
      if n = 0 then 0 else WithLp.toLp 2 ![9, 9] := by
    intro n
    induction n with
    | zero =>
      rw [discreteInventoryState_zero]
      rfl
    | succ n ih =>
      rw [discreteInventoryState_succ, ih]
      ext i
      fin_cases i <;> by_cases hn : n = 0 <;> simp [hn] <;> norm_num
  have hinv : ∀ n, discreteInventoryState (0 : EuclideanSpace ℝ (Fin 2))
      (fun n _ ↦ if n = 0 then WithLp.toLp 2 ![10, 10] else WithLp.toLp 2 ![1, 1])
      (fun _ _ ↦ WithLp.toLp 2 ![1, 1]) n () ∈ {s ∈ intLatticeSet 2 | ∀ i, s i ≤ 100} := by
    refine truncatedStateSpace_intLattice_invariant
      (zbar := fun _ ↦ 100) (xbar := fun _ ↦ 100) ?_ ?_ ?_ (fun _ ↦ le_rfl) ?_ ?_
    · rw [mem_intLatticeSet]
      intro i
      exact ⟨0, by simp⟩
    · intro n
      rw [mem_nonnegIntOrderSet]
      intro i
      by_cases hn : n = 0 <;> fin_cases i
      · exact ⟨10, by simp [hn]⟩
      · exact ⟨10, by simp [hn]⟩
      · exact ⟨1, by simp [hn]⟩
      · exact ⟨1, by simp [hn]⟩
    · intro _
      rw [mem_nonnegIntOrderSet]
      intro i
      fin_cases i <;> exact ⟨1, by simp⟩
    · intro n
      right
      intro i
      rw [hstate n]
      by_cases hn : n = 0 <;> fin_cases i <;> simp [hn] <;> norm_num
    · intro i
      simp only [PiLp.zero_apply]
      norm_num
  have hwit_int : WithLp.toLp 2 ![10, 10] ∈ nonnegIntOrderSet 2 := by
    rw [mem_nonnegIntOrderSet]
    intro i
    fin_cases i <;> exact ⟨10, by simp⟩
  have hwit_le : ∀ i : Fin 2, (WithLp.toLp 2 ![10, 10] : EuclideanSpace ℝ (Fin 2)) i ≤ 100 := by
    intro i
    fin_cases i <;> simp <;> norm_num
  have hwit_cost : sjrpOrderCost atkinsTwoDimBaseCosts (WithLp.toLp 2 ![10, 10] - 0) +
      ∫ ω, sjrpStateCost atkinsTwoDimBaseCosts
        (WithLp.toLp 2 ![10, 10] - WithLp.toLp 2 ![1, 1]) ∂(Measure.dirac ()) ≤ 100 := by
    have hsum_pos : 0 < ∑ i : Fin 2, (WithLp.toLp 2 ![10, 10] : EuclideanSpace ℝ (Fin 2)) i := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [sub_zero, sjrpOrderCost_of_sum_pos atkinsTwoDimBaseCosts hsum_pos, integral_dirac,
      sjrpStateCost_def, Fin.sum_univ_two, Fin.sum_univ_two, atkinsTwoDimBaseCosts_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    have h0 : 0 ≤ (10 - 1 : ℝ) := by norm_num
    rw [sjrpItemStateCost_of_nonneg h0]
    norm_num
  exact ⟨hcoerc, hinv, ⟨hwit_int, hwit_le, hwit_cost⟩⟩

end CoercivityAndTruncation

end Papers.arxiv_2511_11830

end
