module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17105.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polymatroid LP, Simultaneous Selection Problem (SSP), and Theorems 1–2

This module formalizes Section 3.2 of `arXiv:2511.17105`:

* Polymatroid LP feasibility and optimality of Edmonds' greedy vector (Eqs. `eq:gt`–`eq:poly`).
* Simultaneous Selection Problem (SSP, Olszewski & Vohra 2016) and the exact embedding
  `ujsspToSSP` of `Z`-ordered UJSSP into SSP.
* **Theorem 1 (`thm:down`)**: unconditional proof (under standard Lean axioms) that Algorithm 1
  optimally solves cardinality-dependent (and hence downward-recursive cardinality-dependent) SSP
  (`ssp_greedy_optimal_of_card_dependent`, `theorem_down_olszewski_vohra`).
* **Theorem 2 (`thm:sspdr`)**: identical-probability UJSSP is solved optimally by Algorithm 1
  (`ujssp_identical_prob_greedy_optimal`), together with the identical-probability expected reward
  formula and position-assignment upper bound (Eq. `assign`).
-/

public section

namespace Papers.arxiv_2511_17105

open Finset Cslib.Algorithms.Lean.Submodular

/-! ## Polymatroid LP and Simultaneous Selection Problem (Eqs. `eq:gt`–`eq:poly`) -/

/-- An instance of the Simultaneous Selection Problem (SSP, Olszewski & Vohra 2016, Section 3.2)
with ground set `Fin n`, non-increasing non-negative utilities `u₁ ≥ ⋯ ≥ uₙ ≥ 0`, a monotone
submodular set function `f` with `0 ≤ f ∅`, and non-negative selection costs `c_j`. -/
@[ext]
structure SSPInstance (n : ℕ) where
  /-- Item utilities `u₁ ≥ ⋯ ≥ uₙ ≥ 0`. -/
  utility : Fin n → ℝ
  /-- Submodular non-decreasing set function `f : 2^N → ℝ`. -/
  setFn : Finset (Fin n) → ℝ
  /-- Selection costs `c_j ≥ 0`. -/
  cost : Fin n → ℝ
  /-- Utilities are non-negative. -/
  utility_nonneg : ∀ j, 0 ≤ utility j
  /-- Utilities are ordered non-increasingly. -/
  utility_anti : Antitone utility
  /-- `f(∅) ≥ 0`, ensuring the polymatroid constraint at `S = ∅` is feasible. -/
  setFn_empty_nonneg : 0 ≤ setFn ∅
  /-- `f` is non-decreasing. -/
  setFn_mono : Monotone setFn
  /-- `f` is submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
  setFn_submodular : IsSubmodular setFn
  /-- Costs are non-negative. -/
  cost_nonneg : ∀ j, 0 ≤ cost j

/-- Polymatroid LP feasibility (Eq. `eq:sub`): `x_i ≥ 0` on `T` and `∑_{i ∈ S} x_i ≤ f(S)` for
all `S ⊆ T`. -/
def IsPolymatroidFeasible {n : ℕ} (f : Finset (Fin n) → ℝ) (T : Finset (Fin n))
    (x : Fin n → ℝ) : Prop :=
  (∀ i ∈ T, 0 ≤ x i) ∧ ∀ S ⊆ T, ∑ i ∈ S, x i ≤ f S

/-- Edmonds' greedy polymatroid vector `x*` (Eq. `eq:poly`): on the first element `i₁` of `T`,
`x*_{i₁} = f({i₁})`; on every subsequent `i ∈ T`, `x*_i = f(T_{≤ i}) - f(T_{< i})`. -/
def polymatroidGreedyVec {n : ℕ} (f : Finset (Fin n) → ℝ) (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ T then
    if (T.filter (· < i)) = ∅ then f {i}
    else f (T.filter (· ≤ i)) - f (T.filter (· < i))
  else 0

private theorem sum_polymatroidGreedyVec_prefix {n : ℕ} (f : Finset (Fin n) → ℝ)
    (T : Finset (Fin n)) :
    ∀ {U : Finset (Fin n)}, U.Nonempty → (∀ a ∈ U, ∀ b ∈ T, b ≤ a → b ∈ U) → U ⊆ T →
      ∑ i ∈ U, polymatroidGreedyVec f T i = f U := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hUne hdown hUT
    let m := U.max' hUne
    have hmU : m ∈ U := U.max'_mem hUne
    have hmT : m ∈ T := hUT hmU
    let U' := U.erase m
    have hfilt_le : T.filter (· ≤ m) = U := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hxT, hxm⟩ => hdown m hmU x hxT hxm,
        fun hxU => ⟨hUT hxU, U.le_max' x hxU⟩⟩
    have hfilt_lt : T.filter (· < m) = U' := by
      ext x
      simp only [U', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxT, hxm⟩
        exact ⟨hxm.ne, hdown m hmU x hxT hxm.le⟩
      · rintro ⟨hxm, hxU⟩
        exact ⟨hUT hxU, lt_of_le_of_ne (U.le_max' x hxU) hxm⟩
    have hsum_split :
        ∑ i ∈ U, polymatroidGreedyVec f T i =
          polymatroidGreedyVec f T m + ∑ i ∈ U', polymatroidGreedyVec f T i := by
      conv_lhs => rw [← Finset.insert_erase hmU]
      exact Finset.sum_insert (Finset.notMem_erase m U)
    rw [hsum_split]
    by_cases hU'ne : U'.Nonempty
    · have hU'down : ∀ a ∈ U', ∀ b ∈ T, b ≤ a → b ∈ U' := fun a ha b hb hba => by
        have haU := Finset.mem_of_mem_erase ha
        have ham : a < m := lt_of_le_of_ne (U.le_max' a haU) (Finset.ne_of_mem_erase ha)
        exact Finset.mem_erase.mpr ⟨(hba.trans_lt ham).ne, hdown a haU b hb hba⟩
      have hU'sub : U' ⊆ T := (Finset.erase_subset m U).trans hUT
      have hih := ih U' (Finset.erase_ssubset hmU) hU'ne hU'down hU'sub
      have hne0 : U' ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hU'ne
      have hmval : polymatroidGreedyVec f T m = f U - f U' := by
        simp only [polymatroidGreedyVec, hmT, ↓reduceIte, hfilt_le, hfilt_lt, hne0]
      rw [hmval, hih]
      ring
    · have hU'0 : U' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU'ne
      have hUeq : U = {m} := by
        rw [← Finset.insert_erase hmU]
        change insert m U' = {m}
        rw [hU'0]
        rfl
      have hlt0 : T.filter (· < m) = ∅ := by rw [hfilt_lt, hU'0]
      have hmval : polymatroidGreedyVec f T m = f {m} := by
        simp only [polymatroidGreedyVec, hmT, hlt0, ↓reduceIte]
      rw [hmval, hU'0, Finset.sum_empty, add_zero, hUeq]

/-- Feasibility of Edmonds' greedy vector `x*` in the polymatroid LP (Eq. `eq:sub`). -/
theorem polymatroidGreedyVec_feasible {n : ℕ} (inst : SSPInstance n) (T : Finset (Fin n)) :
    IsPolymatroidFeasible inst.setFn T (polymatroidGreedyVec inst.setFn T) := by
  constructor
  · intro i hi
    simp only [polymatroidGreedyVec, hi, ↓reduceIte]
    split_ifs with h0
    · exact inst.setFn_empty_nonneg.trans (inst.setFn_mono (Finset.empty_subset _))
    · exact sub_nonneg.mpr (inst.setFn_mono fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.le⟩)
  · intro S hST
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hSne : S.Nonempty
      · let m := S.max' hSne
        have hmS : m ∈ S := S.max'_mem hSne
        have hmT : m ∈ T := hST hmS
        let S' := S.erase m
        have hS'_lt : ∀ x ∈ S', x < m := fun x hx =>
          lt_of_le_of_ne (S.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
        have hS'_sub : S' ⊆ T.filter (· < m) := fun x hx =>
          Finset.mem_filter.mpr ⟨hST (Finset.mem_of_mem_erase hx), hS'_lt x hx⟩
        have hm_not : m ∉ T.filter (· < m) := by simp
        have hle_eq : T.filter (· ≤ m) = insert m (T.filter (· < m)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hxT, hle⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hxT, hlt⟩
          · rintro (rfl | ⟨hxT, hlt⟩)
            · exact ⟨hmT, le_rfl⟩
            · exact ⟨hxT, hlt.le⟩
        have hS_eq : S = insert m S' := (Finset.insert_erase hmS).symm
        rw [hS_eq, Finset.sum_insert (Finset.notMem_erase m S)]
        have hih := ih S' (Finset.erase_ssubset hmS) ((Finset.erase_subset m S).trans hST)
        have hdm := (isSubmodular_iff_marginalGain_le.mp inst.setFn_submodular) m hS'_sub hm_not
        simp only [marginalGain, ← hle_eq] at hdm
        by_cases hS'ne : S'.Nonempty
        · have hne0 : T.filter (· < m) ≠ ∅ := by
            intro hemp
            have : S' = ∅ := Finset.subset_empty.mp (hemp ▸ hS'_sub)
            exact (Finset.nonempty_iff_ne_empty.mp hS'ne) this
          have hmval : polymatroidGreedyVec inst.setFn T m =
              inst.setFn (T.filter (· ≤ m)) - inst.setFn (T.filter (· < m)) := by
            simp only [polymatroidGreedyVec, hmT, ↓reduceIte, hne0]
          linarith
        · have hS'0 : S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'ne
          rw [show S.erase m = S' from rfl, hS'0, Finset.sum_empty, add_zero]
          change polymatroidGreedyVec inst.setFn T m ≤ inst.setFn {m}
          simp only [polymatroidGreedyVec, hmT, ↓reduceIte]
          split_ifs with h0
          · exact le_rfl
          · rw [hS'0] at hdm
            have h1 : insert m (∅ : Finset (Fin n)) = {m} := rfl
            rw [h1] at hdm
            linarith [inst.setFn_empty_nonneg]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hSne, inst.setFn_empty_nonneg]

/-- **Optimality of Edmonds' greedy vector `x*` in the polymatroid LP (Eqs. `eq:gt`–`eq:poly`)**:
for every polymatroid-feasible `x` on `T`, `∑_{i ∈ T} u_i x_i ≤ ∑_{i ∈ T} u_i x*_i`. -/
theorem polymatroidGreedyVec_optimal {n : ℕ} (inst : SSPInstance n) (T : Finset (Fin n))
    {x : Fin n → ℝ} (hx : IsPolymatroidFeasible inst.setFn T x) :
    ∑ i ∈ T, inst.utility i * x i ≤
      ∑ i ∈ T, inst.utility i * polymatroidGreedyVec inst.setFn T i := by
  have habel :
      ∀ (U : Finset (Fin n)), U ⊆ T → (∀ a ∈ U, ∀ b ∈ T, b ≤ a → b ∈ U) →
        ∀ u : Fin n → ℝ, (∀ i ∈ U, 0 ≤ u i) → (∀ i ∈ U, ∀ j ∈ U, i ≤ j → u j ≤ u i) →
          ∑ i ∈ U, u i * x i ≤ ∑ i ∈ U, u i * polymatroidGreedyVec inst.setFn T i := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hUT hdown u hu_nn hu_anti
      by_cases hUne : U.Nonempty
      · let m := U.max' hUne
        have hmU : m ∈ U := U.max'_mem hUne
        let U' := U.erase m
        have hU'sub : U' ⊆ T := (Finset.erase_subset m U).trans hUT
        have hU'down : ∀ a ∈ U', ∀ b ∈ T, b ≤ a → b ∈ U' := fun a ha b hb hba => by
          have haU := Finset.mem_of_mem_erase ha
          have ham : a < m := lt_of_le_of_ne (U.le_max' a haU) (Finset.ne_of_mem_erase ha)
          exact Finset.mem_erase.mpr ⟨(hba.trans_lt ham).ne, hdown a haU b hb hba⟩
        have hshift :
            ∀ z : Fin n → ℝ,
              ∑ i ∈ U, u i * z i =
                u m * (∑ i ∈ U, z i) + ∑ i ∈ U', (u i - u m) * z i := fun z => by
          rw [← Finset.insert_erase hmU, Finset.sum_insert (Finset.notMem_erase m U),
            Finset.sum_insert (Finset.notMem_erase m U), mul_add, Finset.mul_sum,
            add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hshift x, hshift (polymatroidGreedyVec inst.setFn T)]
        have hsum_le : ∑ i ∈ U, x i ≤ ∑ i ∈ U, polymatroidGreedyVec inst.setFn T i := by
          rw [sum_polymatroidGreedyVec_prefix inst.setFn T hUne hdown hUT]
          exact hx.2 U hUT
        have h1 : u m * ∑ i ∈ U, x i ≤
            u m * ∑ i ∈ U, polymatroidGreedyVec inst.setFn T i :=
          mul_le_mul_of_nonneg_left hsum_le (hu_nn m hmU)
        have h2 := ih U' (Finset.erase_ssubset hmU) hU'sub hU'down (fun i => u i - u m)
          (fun i hi => sub_nonneg.mpr (hu_anti i (Finset.mem_of_mem_erase hi) m hmU
            (U.le_max' i (Finset.mem_of_mem_erase hi))))
          (fun i hi j hj hij => sub_le_sub_right
            (hu_anti i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij) (u m))
        linarith
      · simp [Finset.not_nonempty_iff_eq_empty.mp hUne]
  exact habel T (Finset.Subset.refl T) (fun _ _ _ hb _ => hb) inst.utility
    (fun i _ => inst.utility_nonneg i) (fun i _ j _ hij => inst.utility_anti hij)

/-- Optimal polymatroid value `g(T) = ∑_{i ∈ T} u_i x*_i` in SSP (Eq. `eq:gt`). -/
def sspReward {n : ℕ} (inst : SSPInstance n) (T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ T, inst.utility i * polymatroidGreedyVec inst.setFn T i

/-- Net objective `z(T) = g(T) - ∑_{i ∈ T} c_i` of SSP (Section 3.2). -/
def sspNetProfit {n : ℕ} (inst : SSPInstance n) (T : Finset (Fin n)) : ℝ :=
  sspReward inst T - ∑ i ∈ T, inst.cost i

/-- A subset `T` is optimal for SSP if it maximizes `sspNetProfit` over all subsets. -/
def IsOptimalSSPSubset {n : ℕ} (inst : SSPInstance n) (T : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), sspNetProfit inst S ≤ sspNetProfit inst T

/-- The set function `f(S) = 1 - ∏_{j ∈ S} π_j` used to embed UJSSP into SSP (Section 3.2). -/
def ujsspSetFn {n : ℕ} (inst : UJSSPInstance n) (S : Finset (Fin n)) : ℝ :=
  1 - subsetProd inst S

theorem ujsspSetFn_mono {n : ℕ} (inst : UJSSPInstance n) : Monotone (ujsspSetFn inst) := by
  intro A B hAB
  simp only [ujsspSetFn]
  linarith [subsetProd_anti inst hAB]

theorem ujsspSetFn_isSubmodular {n : ℕ} (inst : UJSSPInstance n) :
    IsSubmodular (ujsspSetFn inst) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B j hAB hjB
  have hjA : j ∉ A := fun h => hjB (hAB h)
  simp only [marginalGain, ujsspSetFn, subsetProd_insert inst hjB, subsetProd_insert inst hjA]
  have hle := subsetProd_anti inst hAB
  have h1 := inst.one_sub_prob_nonneg j
  nlinarith

/-- Embedding a `Z`-ordered UJSSP instance (with `π_j < 1`) as an SSP instance by setting
`u_j = Z_j` and `f(S) = 1 - ∏_{j ∈ S} π_j` (Section 3.2). -/
noncomputable def ujsspToSSP {n : ℕ} (inst : UJSSPInstance n)
    (hlt : ∀ j, inst.prob j < 1) (hz : inst.IsZOrdered) : SSPInstance n where
  utility := inst.zRatio
  setFn := ujsspSetFn inst
  cost := inst.cost
  utility_nonneg := inst.zRatio_nonneg
  utility_anti := (inst.isZOrdered_iff_antitone_zRatio hlt).mp hz
  setFn_empty_nonneg := by simp [ujsspSetFn]
  setFn_mono := ujsspSetFn_mono inst
  setFn_submodular := ujsspSetFn_isSubmodular inst
  cost_nonneg := inst.cost_nonneg

/-- Under `ujsspToSSP`, `g(T) = R(T)` (Section 3.2, Eqs. `eq:gt`–`eq:poly`). -/
theorem ujsspToSSP_reward_eq {n : ℕ} (inst : UJSSPInstance n)
    (hlt : ∀ j, inst.prob j < 1) (hz : inst.IsZOrdered) (T : Finset (Fin n)) :
    sspReward (ujsspToSSP inst hlt hz) T = subsetReward inst T := by
  rw [sspReward, subsetReward_eq_sum_lt]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : 1 - inst.prob j ≠ 0 := (sub_pos.mpr (hlt j)).ne'
  have hfilt : T.filter (· ≤ j) = insert j (T.filter (· < j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hle⟩
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hlt'⟩
    · rintro (rfl | ⟨hx, hlt'⟩)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨hx, hlt'.le⟩
  have hj_not : j ∉ T.filter (· < j) := by simp
  simp only [ujsspToSSP, UJSSPInstance.zRatio_eq, polymatroidGreedyVec, hj, ↓reduceIte, ujsspSetFn]
  split_ifs with h0
  · simp only [subsetProd_singleton, h0, Finset.prod_empty, mul_one]
    rw [div_mul_cancel₀ _ h1]
  · rw [hfilt, subsetProd_insert inst hj_not]
    have hdiff : (1 - inst.prob j * subsetProd inst (T.filter (· < j))) -
        (1 - subsetProd inst (T.filter (· < j))) =
        (1 - inst.prob j) * subsetProd inst (T.filter (· < j)) := by ring
    rw [hdiff, ← mul_assoc, div_mul_cancel₀ _ h1, subsetProd_eq_prod]

/-- Under `ujsspToSSP`, the SSP net profit `z(T)` coincides with UJSSP net profit. -/
theorem ujsspToSSP_netProfit_eq {n : ℕ} (inst : UJSSPInstance n)
    (hlt : ∀ j, inst.prob j < 1) (hz : inst.IsZOrdered) (T : Finset (Fin n)) :
    sspNetProfit (ujsspToSSP inst hlt hz) T = subsetNetProfit inst T := by
  rw [sspNetProfit, subsetNetProfit_eq, ujsspToSSP_reward_eq, subsetCost_eq_sum]
  rfl

/-- Downward recursiveness of an SSP set function `f` (Section 3.2, lines 191–195):
there is a multiplicative function `ρ : 2^N → [0, 1]` with `ρ(U) < 1` on nonempty `U`
such that `f(U ∪ V) = f(U) + f(V) * ρ(U)` whenever `U` and `V` are disjoint and every
`i ∈ U` has `u_i ≥ u_j` for all `j ∈ V`. -/
def IsDownwardRecursive {n : ℕ} (inst : SSPInstance n) : Prop :=
  ∃ ρ : Finset (Fin n) → ℝ,
    (∀ U, 0 ≤ ρ U ∧ ρ U ≤ 1) ∧
    (∀ U, U.Nonempty → ρ U < 1) ∧
    (∀ U V, Disjoint U V → ρ (U ∪ V) = ρ U * ρ V) ∧
    (∀ U V, Disjoint U V → (∀ i ∈ U, ∀ j ∈ V, inst.utility j ≤ inst.utility i) →
      inst.setFn (U ∪ V) = inst.setFn U + inst.setFn V * ρ U)

/-- A set function depends only on cardinality: `f(S) = φ(|S|)`. -/
def DependsOnlyOnCard {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∃ φ : ℕ → ℝ, ∀ S : Finset (Fin n), f S = φ S.card

/-- For any `Z`-ordered UJSSP instance with `π_j < 1`, `ujsspToSSP` is downward recursive
(Proof of Theorem 2, part (i)). -/
theorem ujsspToSSP_isDownwardRecursive {n : ℕ} (inst : UJSSPInstance n)
    (hlt : ∀ j, inst.prob j < 1) (hz : inst.IsZOrdered) :
    IsDownwardRecursive (ujsspToSSP inst hlt hz) := by
  refine ⟨subsetProd inst, fun U => ⟨subsetProd_nonneg inst U, subsetProd_le_one inst U⟩,
    fun U hUne => ?_, fun U V hUV => subsetProd_union inst hUV, fun U V hUV _ => ?_⟩
  · obtain ⟨u, hu⟩ := hUne
    rw [← Finset.insert_erase hu, subsetProd_insert inst (Finset.notMem_erase u U)]
    have h1 := hlt u
    have h2 := subsetProd_le_one inst (U.erase u)
    have h3 := subsetProd_nonneg inst (U.erase u)
    have h4 := inst.prob_nonneg u
    nlinarith
  · simp only [ujsspToSSP, ujsspSetFn, subsetProd_union inst hUV]
    ring

/-- When all success probabilities equal `π`, `f(S) = 1 - π^{|S|}` depends only on `|S|`
(Proof of Theorem 2, part (ii)). -/
theorem ujsspToSSP_dependsOnlyOnCard {n : ℕ} (inst : UJSSPInstance n)
    (hlt : ∀ j, inst.prob j < 1) (hz : inst.IsZOrdered) {π : ℝ} (hπ : ∀ j, inst.prob j = π) :
    DependsOnlyOnCard (ujsspToSSP inst hlt hz).setFn := by
  refine ⟨fun k => 1 - π ^ k, fun S => ?_⟩
  simp [ujsspToSSP, ujsspSetFn, subsetProd_eq_prod, hπ]

/-! ## Theorem 1 (`thm:down`) and Theorem 2 (`thm:sspdr`) -/

section CardDependentGreedy

/-- Marginal increment `Δ_k` of a cardinality-dependent polymatroid function `f(S) = φ(|S|)`. -/
private def cardDelta (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => φ 1
  | k + 1 => φ (k + 2) - φ (k + 1)

private theorem cardDelta_anti {n : ℕ} (inst : SSPInstance n) {φ : ℕ → ℝ}
    (hφ : ∀ S : Finset (Fin n), inst.setFn S = φ S.card) {k : ℕ} (hk : k + 1 < n) :
    cardDelta φ (k + 1) ≤ cardDelta φ k := by
  let A : Finset (Fin n) := Finset.univ.filter (fun j => j.val < k)
  let x : Fin n := ⟨k, by omega⟩
  let y : Fin n := ⟨k + 1, hk⟩
  have hxA : x ∉ A := by simp [A, x]
  have hyA : y ∉ A := by simp [A, y]
  have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x, y] at this
  have hyAx : y ∉ insert x A := by simp [hyA, hxy.symm]
  have hAcard : A.card = k := by
    have hbij : A.card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        exact ⟨⟨m, (Finset.mem_range.mp hm).trans (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    simpa using hbij
  have hdm := (isSubmodular_iff_marginalGain_le.mp inst.setFn_submodular)
    y (Finset.subset_insert x A) hyAx
  simp only [marginalGain, hφ, Finset.card_insert_of_notMem hyAx,
    Finset.card_insert_of_notMem hxA, Finset.card_insert_of_notMem hyA, hAcard] at hdm
  cases k with
  | zero =>
    have h0 := inst.setFn_empty_nonneg
    rw [hφ ∅, Finset.card_empty] at h0
    simp only [cardDelta]
    linarith
  | succ k =>
    simp only [cardDelta]
    linarith

private theorem polymatroidGreedyVec_eq_cardDelta {n : ℕ} {f : Finset (Fin n) → ℝ} {φ : ℕ → ℝ}
    (hφ : ∀ S, f S = φ S.card) (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) :
    polymatroidGreedyVec f T i = cardDelta φ (T.filter (· < i)).card := by
  simp only [polymatroidGreedyVec, hi, ↓reduceIte]
  have hfilt : T.filter (· ≤ i) = insert i (T.filter (· < i)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hle⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hlt⟩
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨hi, le_rfl⟩
      · exact ⟨hx, hlt.le⟩
  have hi_not : i ∉ T.filter (· < i) := by simp
  split_ifs with h0
  · rw [h0, Finset.card_empty, cardDelta, hφ {i}, Finset.card_singleton]
  · have hpos : 0 < (T.filter (· < i)).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hφ (T.filter (· ≤ i)), hφ (T.filter (· < i)), hfilt,
      Finset.card_insert_of_notMem hi_not, hm, cardDelta]

/-- Marginal gain of `sspReward` for a cardinality-dependent SSP instance, written over the
rank interval `Ico |T_{< x}| |T|`. -/
private theorem sspReward_insert_sub_card {n : ℕ} (inst : SSPInstance n) {φ : ℕ → ℝ}
    (hφ : ∀ S, inst.setFn S = φ S.card) {T : Finset (Fin n)} {x : Fin n} (hx : x ∉ T) :
    sspReward inst (insert x T) - sspReward inst T =
      inst.utility x * cardDelta φ (T.filter (· < x)).card -
        ∑ k ∈ Finset.Ico (T.filter (· < x)).card T.card,
          (if hk : k < (subsetSeq T).length then inst.utility (subsetSeq T)[k] else 0) *
            (cardDelta φ k - cardDelta φ (k + 1)) := by
  rw [sspReward, sspReward, Finset.sum_insert hx]
  have hrank_x : ((insert x T).filter (· < x)).card = (T.filter (· < x)).card := by
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hy, hlt⟩ => ⟨hy.resolve_left hlt.ne, hlt⟩, fun ⟨hy, hlt⟩ => ⟨Or.inr hy, hlt⟩⟩
  rw [polymatroidGreedyVec_eq_cardDelta hφ (insert x T) (Finset.mem_insert_self x T), hrank_x]
  have hdiff_sum :
      (∑ i ∈ T, inst.utility i * polymatroidGreedyVec inst.setFn (insert x T) i) -
          (∑ i ∈ T, inst.utility i * polymatroidGreedyVec inst.setFn T i) =
        - ∑ i ∈ T.filter (x < ·),
            inst.utility i *
              (cardDelta φ (T.filter (· < i)).card -
                cardDelta φ ((T.filter (· < i)).card + 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    have hsplit : T = T.filter (· < x) ∪ T.filter (x < ·) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact Or.inl ⟨hy, hlt⟩
        · exact absurd hy hx
        · exact Or.inr ⟨hy, hgt⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hdisj : Disjoint (T.filter (· < x)) (T.filter (x < ·)) :=
      Finset.disjoint_left.mpr fun y h1 h2 =>
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2).ne rfl
    have hsum_union :
        (∑ i ∈ T, (inst.utility i * polymatroidGreedyVec inst.setFn (insert x T) i -
            inst.utility i * polymatroidGreedyVec inst.setFn T i)) =
          (∑ i ∈ T.filter (· < x),
            (inst.utility i * polymatroidGreedyVec inst.setFn (insert x T) i -
              inst.utility i * polymatroidGreedyVec inst.setFn T i)) +
          (∑ i ∈ T.filter (x < ·),
            (inst.utility i * polymatroidGreedyVec inst.setFn (insert x T) i -
              inst.utility i * polymatroidGreedyVec inst.setFn T i)) := by
      rw [← Finset.sum_union hdisj, ← hsplit]
    rw [hsum_union]
    have hzero :
        ∑ i ∈ T.filter (· < x),
          (inst.utility i * polymatroidGreedyVec inst.setFn (insert x T) i -
            inst.utility i * polymatroidGreedyVec inst.setFn T i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiT : i ∈ T := (Finset.mem_filter.mp hi).1
      have hix : i < x := (Finset.mem_filter.mp hi).2
      rw [polymatroidGreedyVec_eq_cardDelta hφ (insert x T) (Finset.mem_insert_of_mem hiT),
        polymatroidGreedyVec_eq_cardDelta hφ T hiT]
      have hfeq : (insert x T).filter (· < i) = T.filter (· < i) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hy, hlt⟩ => ⟨hy.resolve_left (hlt.trans hix).ne, hlt⟩,
          fun ⟨hy, hlt⟩ => ⟨Or.inr hy, hlt⟩⟩
      rw [hfeq, sub_self]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiT : i ∈ T := (Finset.mem_filter.mp hi).1
    have hxi : x < i := (Finset.mem_filter.mp hi).2
    rw [polymatroidGreedyVec_eq_cardDelta hφ (insert x T) (Finset.mem_insert_of_mem hiT),
      polymatroidGreedyVec_eq_cardDelta hφ T hiT]
    have hfeq : (insert x T).filter (· < i) = insert x (T.filter (· < i)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · exact fun ⟨hy, hlt⟩ => hy.imp id fun hyT => ⟨hyT, hlt⟩
      · rintro (rfl | ⟨hyT, hlt⟩)
        · exact ⟨Or.inl rfl, hxi⟩
        · exact ⟨Or.inr hyT, hlt⟩
    have hx_not : x ∉ T.filter (· < i) := fun h => hx (Finset.mem_filter.mp h).1
    rw [hfeq, Finset.card_insert_of_notMem hx_not]
    ring
  have hreindex :
      (∑ i ∈ T.filter (x < ·),
          inst.utility i *
            (cardDelta φ (T.filter (· < i)).card - cardDelta φ ((T.filter (· < i)).card + 1))) =
        ∑ k ∈ Finset.Ico (T.filter (· < x)).card T.card,
          (if hk : k < (subsetSeq T).length then inst.utility (subsetSeq T)[k] else 0) *
            (cardDelta φ k - cardDelta φ (k + 1)) := by
    refine Finset.sum_bij (fun i _ => (T.filter (· < i)).card) ?_ ?_ ?_ ?_
    · intro i hi
      have hiT : i ∈ T := (Finset.mem_filter.mp hi).1
      have hxi : x < i := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_Ico]
      refine ⟨Finset.card_le_card fun y hy =>
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hxi⟩, ?_⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h => by
          have : i ∈ T.filter (· < i) := h.symm ▸ hiT
          exact (lt_irrefl i) (Finset.mem_filter.mp this).2⟩)
    · intro a ha b hb heq
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hss : T.filter (· < a) ⊂ T.filter (· < b) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun y hy => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hab⟩, fun h => by
              have : a ∈ T.filter (· < a) := h ▸ Finset.mem_filter.mpr ⟨haT, hab⟩
              exact (lt_irrefl a) (Finset.mem_filter.mp this).2⟩
        exact absurd heq (Finset.card_lt_card hss).ne
      · rfl
      · have hss : T.filter (· < b) ⊂ T.filter (· < a) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun y hy => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hba⟩, fun h => by
              have : b ∈ T.filter (· < b) := h ▸ Finset.mem_filter.mpr ⟨hbT, hba⟩
              exact (lt_irrefl b) (Finset.mem_filter.mp this).2⟩
        exact absurd heq.symm (Finset.card_lt_card hss).ne
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hklen : k < (subsetSeq T).length := by rw [length_subsetSeq]; exact hk.2
      let a := (subsetSeq T)[k]'hklen
      have haT : a ∈ T := mem_subsetSeq.mp (List.getElem_mem hklen)
      have hcard_a : (T.filter (· < a)).card = k := card_filter_lt_getElem_subsetSeq hklen
      have hxa : x < a := by
        by_contra hle
        have hax : a < x := lt_of_le_of_ne (not_lt.mp hle) (fun h => hx (h ▸ haT))
        have hss : T.filter (· < a) ⊂ T.filter (· < x) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun y hy => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hax⟩, fun h => by
              have : a ∈ T.filter (· < a) := h ▸ Finset.mem_filter.mpr ⟨haT, hax⟩
              exact (lt_irrefl a) (Finset.mem_filter.mp this).2⟩
        have := Finset.card_lt_card hss
        omega
      exact ⟨a, Finset.mem_filter.mpr ⟨haT, hxa⟩, hcard_a⟩
    · intro i hi
      have hiT : i ∈ T := (Finset.mem_filter.mp hi).1
      have hlt : (T.filter (· < i)).card < (subsetSeq T).length := by
        rw [length_subsetSeq]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h => by
            have : i ∈ T.filter (· < i) := h.symm ▸ hiT
            exact (lt_irrefl i) (Finset.mem_filter.mp this).2⟩)
      simp only [hlt, ↓reduceDIte, getElem_subsetSeq_card_filter_lt hiT hlt]
  linarith

/-- **Cardinality-dependent exchange lemma (M♮-concavity)**: for any cardinality-dependent SSP
instance and any `A, B` with `|A| < |B|`, there exists `b ∈ B \ A` such that
`z(A) + z(B) ≤ z(A ∪ {b}) + z(B \ {b})`. -/
theorem sspNetProfit_exchange_of_card_dependent {n : ℕ} (inst : SSPInstance n)
    (hcard : DependsOnlyOnCard inst.setFn) {A B : Finset (Fin n)} (hAB : A.card < B.card) :
    ∃ b ∈ B \ A,
      sspNetProfit inst A + sspNetProfit inst B ≤
        sspNetProfit inst (insert b A) + sspNetProfit inst (B.erase b) := by
  obtain ⟨φ, hφ⟩ := hcard
  let h : ℕ → ℤ := fun t =>
    ((B.filter (fun j => j.val < t)).card : ℤ) - ((A.filter (fun j => j.val < t)).card : ℤ)
  have h0 : h 0 = 0 := by simp [h]
  have hn : 1 ≤ h n := by
    have hBn : B.filter (fun j => j.val < n) = B := Finset.filter_true_of_mem fun j _ => j.isLt
    have hAn : A.filter (fun j => j.val < n) = A := Finset.filter_true_of_mem fun j _ => j.isLt
    simp only [h, hBn, hAn]
    omega
  have hstep : ∀ t (ht : t < n),
      h (t + 1) - h t =
        (if (⟨t, ht⟩ : Fin n) ∈ B then (1 : ℤ) else 0) -
          (if (⟨t, ht⟩ : Fin n) ∈ A then (1 : ℤ) else 0) := by
    intro t ht
    let j : Fin n := ⟨t, ht⟩
    have hfilt : ∀ S : Finset (Fin n),
        (S.filter (fun i => i.val < t + 1)).card =
          (S.filter (fun i => i.val < t)).card + (if j ∈ S then 1 else 0) := by
      intro S
      have heq : S.filter (fun i => i.val < t + 1) =
          if j ∈ S then insert j (S.filter (fun i => i.val < t))
          else S.filter (fun i => i.val < t) := by
        split_ifs with hj
        · ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hiS, hilt⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hilt) with heq | hlt
            · exact Or.inl (Fin.ext (by simpa [j] using heq))
            · exact Or.inr ⟨hiS, hlt⟩
          · rintro (rfl | ⟨hiS, hlt⟩)
            · exact ⟨hj, Nat.lt_succ_self t⟩
            · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
        · ext i
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hiS, hilt⟩ => ⟨hiS, lt_of_le_of_ne (Nat.lt_succ_iff.mp hilt) fun heq =>
            hj ((Fin.ext (show i.val = j.val from heq)) ▸ hiS)⟩,
            fun ⟨hiS, hlt⟩ => ⟨hiS, Nat.lt_succ_of_lt hlt⟩⟩
      rw [heq]
      split_ifs with hj
      · rw [Finset.card_insert_of_notMem (by simp [j])]
      · simp
    simp only [h, hfilt B, hfilt A]
    split_ifs <;> push_cast <;> omega
  let Z := (Finset.range (n + 1)).filter (fun t => h t ≤ 0)
  have hZne : Z.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
  let b₀ := Z.max' hZne
  have hb₀Z : b₀ ∈ Z := Z.max'_mem hZne
  have hb₀_le_n : b₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb₀Z).1)
  have hb₀_h : h b₀ ≤ 0 := (Finset.mem_filter.mp hb₀Z).2
  have hb₀_lt_n : b₀ < n := lt_of_le_of_ne hb₀_le_n fun heq => by rw [heq] at hb₀_h; omega
  have hgt_pos : ∀ t, b₀ < t → t ≤ n → 1 ≤ h t := by
    intro t ht1 ht2
    by_contra hle
    have htZ : t ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have := Z.le_max' t htZ
    omega
  have hb₀_succ : 1 ≤ h (b₀ + 1) := hgt_pos (b₀ + 1) (Nat.lt_succ_self b₀) hb₀_lt_n
  let b : Fin n := ⟨b₀, hb₀_lt_n⟩
  have hdiff_b := hstep b₀ hb₀_lt_n
  have hbB : b ∈ B := by
    by_contra hnot
    simp only [b, hnot, ↓reduceIte] at hdiff_b
    split_ifs at hdiff_b <;> omega
  have hbA : b ∉ A := by
    by_contra hmem
    simp only [b, hmem, ↓reduceIte] at hdiff_b
    split_ifs at hdiff_b <;> omega
  have hhb₀ : h b₀ = 0 := by
    simp only [b, hbB, hbA, ↓reduceIte] at hdiff_b
    omega
  refine ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩, ?_⟩
  let B' := B.erase b
  have hbB' : b ∉ B' := Finset.notMem_erase b B
  have hB_eq : B = insert b B' := (Finset.insert_erase hbB).symm
  have hcost_eq :
      (∑ i ∈ insert b A, inst.cost i) + (∑ i ∈ B', inst.cost i) =
        (∑ i ∈ A, inst.cost i) + (∑ i ∈ B, inst.cost i) := by
    rw [Finset.sum_insert hbA]
    conv_rhs => rw [hB_eq, Finset.sum_insert hbB']
    ring
  suffices hrew :
      sspReward inst (insert b B') - sspReward inst B' ≤
        sspReward inst (insert b A) - sspReward inst A by
    simp only [sspNetProfit]
    change sspReward inst A - ∑ i ∈ A, inst.cost i + (sspReward inst B - ∑ i ∈ B, inst.cost i) ≤
      sspReward inst (insert b A) - ∑ i ∈ insert b A, inst.cost i +
        (sspReward inst B' - ∑ i ∈ B', inst.cost i)
    rw [hB_eq] at hcost_eq ⊢
    linarith
  rw [sspReward_insert_sub_card inst hφ hbB', sspReward_insert_sub_card inst hφ hbA]
  have hrank_eq : (A.filter (· < b)).card = (B'.filter (· < b)).card := by
    have hAeq : A.filter (· < b) = A.filter (fun j => j.val < b₀) := by
      ext j; simp [b, Fin.lt_def]
    have hBeq : B'.filter (· < b) = B.filter (fun j => j.val < b₀) := by
      ext j
      simp only [B', Finset.mem_filter, Finset.mem_erase, b, Fin.lt_def]
      exact ⟨fun ⟨⟨_, hjB⟩, hlt⟩ => ⟨hjB, hlt⟩,
        fun ⟨hjB, hlt⟩ => ⟨⟨Fin.ne_of_val_ne hlt.ne, hjB⟩, hlt⟩⟩
    rw [hAeq, hBeq]
    simp only [h] at hhb₀
    omega
  rw [hrank_eq]
  have hcard_le : A.card ≤ B'.card := by
    have hB'card : B'.card = B.card - 1 := Finset.card_erase_of_mem hbB
    omega
  have hsub_ico :
      Finset.Ico (B'.filter (· < b)).card A.card ⊆
        Finset.Ico (B'.filter (· < b)).card B'.card :=
    Finset.Ico_subset_Ico_right hcard_le
  have hdom : ∀ k, k ∈ Finset.Ico (B'.filter (· < b)).card A.card →
      ∀ (hkB : k < (subsetSeq B').length) (hkA : k < (subsetSeq A).length),
        (subsetSeq B')[k]'hkB ≤ (subsetSeq A)[k]'hkA := by
    intro k hk hlenB hlenA
    have hk' := Finset.mem_Ico.mp hk
    let ak := (subsetSeq A)[k]'hlenA
    let bk := (subsetSeq B')[k]'hlenB
    have hakA : ak ∈ A := mem_subsetSeq.mp (List.getElem_mem hlenA)
    have hcard_ak : (A.filter (· < ak)).card = k := card_filter_lt_getElem_subsetSeq hlenA
    have hbak : b < ak := by
      by_contra hle
      have hakb : ak < b := lt_of_le_of_ne (not_lt.mp hle) (fun heq => hbA (heq ▸ hakA))
      have hss : A.filter (· < ak) ⊂ A.filter (· < b) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hakb⟩, fun h => by
            have : ak ∈ A.filter (· < ak) := h ▸ Finset.mem_filter.mpr ⟨hakA, hakb⟩
            exact (lt_irrefl ak) (Finset.mem_filter.mp this).2⟩
      have := Finset.card_lt_card hss
      omega
    have hh_ak := hgt_pos (ak.val + 1) (by have : b₀ < ak.val := hbak; omega) ak.isLt
    have hAle : (A.filter (fun j => j.val < ak.val + 1)).card = k + 1 := by
      have heq : A.filter (fun j => j.val < ak.val + 1) = insert ak (A.filter (· < ak)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def]
        constructor
        · rintro ⟨hjA, hlt⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hjA, hlt'⟩
        · rintro (rfl | ⟨hjA, hlt'⟩)
          · exact ⟨hakA, Nat.lt_succ_self _⟩
          · exact ⟨hjA, Nat.lt_succ_of_lt hlt'⟩
      rw [heq, Finset.card_insert_of_notMem (by simp), hcard_ak]
    have hBle : (B'.filter (· ≤ ak)).card + 1 = (B.filter (fun j => j.val < ak.val + 1)).card := by
      have heq : B.filter (fun j => j.val < ak.val + 1) = insert b (B'.filter (· ≤ ak)) := by
        ext j
        simp only [B', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Fin.le_def]
        constructor
        · rintro ⟨hjB, hlt⟩
          by_cases hjb : j = b
          · exact Or.inl hjb
          · exact Or.inr ⟨⟨hjb, hjB⟩, Nat.lt_succ_iff.mp hlt⟩
        · rintro (rfl | ⟨⟨_, hjB⟩, hle⟩)
          · exact ⟨hbB, Nat.lt_succ_of_lt hbak⟩
          · exact ⟨hjB, Nat.lt_succ_of_le hle⟩
      rw [heq, Finset.card_insert_of_notMem (by simp [hbB'])]
    have hB'_ge : k + 1 ≤ (B'.filter (· ≤ ak)).card := by
      simp only [h] at hh_ak
      omega
    by_contra hgt
    have hak_lt_bk : ak < bk := lt_of_not_ge hgt
    have hcard_bk : (B'.filter (· < bk)).card = k := card_filter_lt_getElem_subsetSeq hlenB
    have hsub_bk : B'.filter (· ≤ ak) ⊆ B'.filter (· < bk) := fun y hy =>
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans_lt hak_lt_bk⟩
    have := Finset.card_le_card hsub_bk
    omega
  have hB'lt : B'.card < n := by
    have hBcard : B.card ≤ n := B.card_le_univ.trans_eq (Fintype.card_fin n)
    have hB'eq : B'.card = B.card - 1 := Finset.card_erase_of_mem hbB
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hbB⟩
    omega
  have hsum_le :
      (∑ k ∈ Finset.Ico (B'.filter (· < b)).card A.card,
          (if hk : k < (subsetSeq A).length then inst.utility (subsetSeq A)[k] else 0) *
            (cardDelta φ k - cardDelta φ (k + 1))) ≤
        ∑ k ∈ Finset.Ico (B'.filter (· < b)).card B'.card,
          (if hk : k < (subsetSeq B').length then inst.utility (subsetSeq B')[k] else 0) *
            (cardDelta φ k - cardDelta φ (k + 1)) := by
    calc
      (∑ k ∈ Finset.Ico (B'.filter (· < b)).card A.card,
            (if hk : k < (subsetSeq A).length then inst.utility (subsetSeq A)[k] else 0) *
              (cardDelta φ k - cardDelta φ (k + 1)))
          ≤ ∑ k ∈ Finset.Ico (B'.filter (· < b)).card A.card,
              (if hk : k < (subsetSeq B').length then inst.utility (subsetSeq B')[k] else 0) *
                (cardDelta φ k - cardDelta φ (k + 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkA : k < (subsetSeq A).length := by
          rw [length_subsetSeq]; exact (Finset.mem_Ico.mp hk).2
        have hkB : k < (subsetSeq B').length := by
          rw [length_subsetSeq]; exact (Finset.mem_Ico.mp (hsub_ico hk)).2
        have hklt : k + 1 < n := by have := (Finset.mem_Ico.mp (hsub_ico hk)).2; omega
        simp only [hkA, hkB, ↓reduceDIte]
        exact mul_le_mul_of_nonneg_right
          (inst.utility_anti (hdom k hk hkB hkA))
          (sub_nonneg.mpr (cardDelta_anti inst hφ hklt))
      _ ≤ ∑ k ∈ Finset.Ico (B'.filter (· < b)).card B'.card,
            (if hk : k < (subsetSeq B').length then inst.utility (subsetSeq B')[k] else 0) *
              (cardDelta φ k - cardDelta φ (k + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun k hk _ => ?_
        have hkB : k < (subsetSeq B').length := by
          rw [length_subsetSeq]; exact (Finset.mem_Ico.mp hk).2
        have hklt : k + 1 < n := by have := (Finset.mem_Ico.mp hk).2; omega
        simp only [hkB, ↓reduceDIte]
        exact mul_nonneg (inst.utility_nonneg _) (sub_nonneg.mpr (cardDelta_anti inst hφ hklt))
  linarith

/-- **General greedy optimality from M♮-concavity**: if `z : Finset (Fin n) → ℝ` satisfies the
single-element exchange property `|A| < |B| → ∃ b ∈ B \ A, z A + z B ≤ z (insert b A) +
z (B.erase b)`, then every output of Algorithm 1 (`alg:ga`) maximizes `z` globally. -/
theorem greedy_optimal_of_exchange {n : ℕ} {z : Finset (Fin n) → ℝ}
    (hexch : ∀ A B : Finset (Fin n), A.card < B.card →
      ∃ b ∈ B \ A, z A + z B ≤ z (insert b A) + z (B.erase b))
    {S : Finset (Fin n)} (hgreedy : IsGreedyOutput z S) :
    ∀ T : Finset (Fin n), z T ≤ z S := by
  obtain ⟨hreach, hterm⟩ := isGreedyOutput_iff.mp hgreedy
  have hterm' := isGreedyTerminal_iff.mp hterm
  have hopt_card : ∀ U : Finset (Fin n), IsGreedyReachable z U →
      (∀ T : Finset (Fin n), T.card = U.card → z T ≤ z U) ∧
      (∀ k ≤ U.card, ∀ T : Finset (Fin n), T.card = k → z T ≤ z U) := by
    intro U hU
    induction hU with
    | empty =>
      refine ⟨fun T hT => by rw [Finset.card_eq_zero.mp hT], fun k hk T hT => ?_⟩
      have hk0 : k = 0 := by simpa using hk
      rw [Finset.card_eq_zero.mp (hT.trans hk0)]
    | @step A k hA hstep ih =>
      obtain ⟨hAopt, hApref⟩ := ih
      obtain ⟨hkA, hklt, hkmax⟩ := isGreedyStep_iff.mp hstep
      have hcardA : (insert k A).card = A.card + 1 := Finset.card_insert_of_notMem hkA
      have hopt' : ∀ T : Finset (Fin n), T.card = (insert k A).card → z T ≤ z (insert k A) := by
        intro T hTcard
        obtain ⟨b, hbmem, hbex⟩ := hexch A T (by omega)
        have hbT : b ∈ T := (Finset.mem_sdiff.mp hbmem).1
        have hbA : b ∉ A := (Finset.mem_sdiff.mp hbmem).2
        have hT'card : (T.erase b).card = A.card := by
          rw [Finset.card_erase_of_mem hbT]; omega
        have h1 : z (T.erase b) ≤ z A := hAopt (T.erase b) hT'card
        have h2 : z (insert b A) ≤ z (insert k A) := hkmax b hbA
        linarith
      refine ⟨hopt', fun m hm T hTm => ?_⟩
      rw [hcardA] at hm
      by_cases hmeq : m = A.card + 1
      · exact hopt' T (by omega)
      · exact (hApref m (by omega) T hTm).trans hklt.le
  obtain ⟨hSopt, hSpref⟩ := hopt_card S hreach
  have hgt : ∀ d : ℕ, ∀ T : Finset (Fin n), T.card = S.card + d → z T ≤ z S := by
    intro d
    induction d with
    | zero => intro T hT; exact hSopt T (by simpa using hT)
    | succ d ih =>
      intro T hT
      obtain ⟨b, hbmem, hbex⟩ := hexch S T (by omega)
      have hbT : b ∈ T := (Finset.mem_sdiff.mp hbmem).1
      have hbS : b ∉ S := (Finset.mem_sdiff.mp hbmem).2
      have h1 : z (insert b S) ≤ z S := hterm' b hbS
      have h2 : z (T.erase b) ≤ z S := ih (T.erase b) (by rw [Finset.card_erase_of_mem hbT]; omega)
      linarith
  intro T
  by_cases hle : T.card ≤ S.card
  · exact hSpref T.card hle T rfl
  · exact hgt (T.card - S.card) T (by omega)

/-- **Strong cardinality-dependent SSP optimality**: whenever `f(S)` depends only on `|S|`,
Algorithm 1 (`alg:ga`) optimally solves SSP. -/
theorem ssp_greedy_optimal_of_card_dependent {n : ℕ} (inst : SSPInstance n)
    (hcard : DependsOnlyOnCard inst.setFn)
    {S : Finset (Fin n)} (hgreedy : IsGreedyOutput (sspNetProfit inst) S) :
    IsOptimalSSPSubset inst S :=
  greedy_optimal_of_exchange (fun _ _ hAB => sspNetProfit_exchange_of_card_dependent inst hcard hAB)
    hgreedy

/-- **Theorem 1 (`thm:down`, Olszewski & Vohra 2016)**: given an instance of SSP where
(i) `f(S)` is downward recursive and (ii) `f(S)` depends only on the cardinality of `S`,
SSP is optimally solved by the greedy algorithm (Algorithm 1). -/
theorem theorem_down_olszewski_vohra {n : ℕ} (inst : SSPInstance n)
    (_hdown : IsDownwardRecursive inst) (hcard : DependsOnlyOnCard inst.setFn)
    {S : Finset (Fin n)} (hgreedy : IsGreedyOutput (sspNetProfit inst) S) :
    IsOptimalSSPSubset inst S :=
  ssp_greedy_optimal_of_card_dependent inst hcard hgreedy

/-- **Theorem 2 (`thm:sspdr`)**: if all jobs have the same success probability `π_j = π`,
then UJSSP is optimally solved by the greedy algorithm (Algorithm 1). -/
theorem ujssp_identical_prob_greedy_optimal {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {π : ℝ} (hπ : ∀ j, inst.prob j = π)
    {S : Finset (Fin n)} (hgreedy : IsGreedyOutput (subsetNetProfit inst) S) :
    IsOptimalSubset inst S := by
  by_cases hπ1 : π < 1
  · have hlt : ∀ j, inst.prob j < 1 := fun j => by rw [hπ j]; exact hπ1
    let ssp := ujsspToSSP inst hlt hz
    have hfun : sspNetProfit ssp = subsetNetProfit inst :=
      funext (ujsspToSSP_netProfit_eq inst hlt hz)
    have hopt := theorem_down_olszewski_vohra ssp
      (ujsspToSSP_isDownwardRecursive inst hlt hz)
      (ujsspToSSP_dependsOnlyOnCard inst hlt hz hπ)
      (hfun.symm ▸ hgreedy)
    rw [isOptimalSubset_iff]
    intro T
    simpa only [← ujsspToSSP_netProfit_eq inst hlt hz] using hopt T
  · rw [isOptimalSubset_iff]
    cases n with
    | zero =>
      intro T
      rw [Subsingleton.elim T S]
    | succ m =>
      have hπeq : π = 1 := le_antisymm ((hπ 0) ▸ inst.prob_le_one 0) (not_lt.mp hπ1)
      have hprob1 : ∀ j, inst.prob j = 1 := fun j => (hπ j).trans hπeq
      have hmod : ∀ A : Finset (Fin (m + 1)),
          subsetNetProfit inst A = ∑ j ∈ A, (inst.reward j - inst.cost j) := by
        intro A
        rw [subsetNetProfit_eq, subsetReward_eq_sum_lt, subsetCost_eq_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [hprob1]
      refine greedy_optimal_of_exchange (fun A B hAB => ?_) hgreedy
      have hne : (B \ A).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_inter B A
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := A))
        omega)
      obtain ⟨b, hb⟩ := hne
      have hbB := (Finset.mem_sdiff.mp hb).1
      have hbA := (Finset.mem_sdiff.mp hb).2
      refine ⟨b, hb, ?_⟩
      rw [hmod A, hmod B, hmod (insert b A), hmod (B.erase b), Finset.sum_insert hbA]
      conv_lhs => rw [← Finset.insert_erase hbB, Finset.sum_insert (Finset.notMem_erase b B)]
      linarith

/-- Identical-probability expected reward formula (Section 3.2, line 139):
when `π_j = π` for all `j`, `R(S) = ∑_{k=0}^{|S|-1} r_{[k]} * π^{k+1}`. -/
theorem subsetReward_eq_sum_pow_of_const_prob {n : ℕ} (inst : UJSSPInstance n)
    {π : ℝ} (hπ : ∀ j, inst.prob j = π) (S : Finset (Fin n)) :
    subsetReward inst S =
      ∑ k : Fin S.card,
        inst.reward ((subsetSeq S)[k.val]'(by rw [length_subsetSeq]; exact k.isLt)) *
          π ^ (k.val + 1) := by
  rw [subsetReward_eq_seqReward, seqReward_eq_sum]
  have hlen : (subsetSeq S).length = S.card := length_subsetSeq S
  refine Finset.sum_bij (fun k _ => ⟨k.val, hlen ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _)
    (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ => ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
  intro k _
  simp [hπ]

/-- Position-assignment upper bound for identical probabilities (Section 3.2, Eq. `assign`):
if `π_j = π` for all `j`, then for any subset `S`,
`z(S) ≤ ∑_{k=0}^{|S|-1} max 0 (r_{[k]} π^{k+1} - c_{[k]})`. -/
theorem subsetNetProfit_le_assign_of_const_prob {n : ℕ} (inst : UJSSPInstance n)
    {π : ℝ} (hπ : ∀ j, inst.prob j = π) (S : Finset (Fin n)) :
    subsetNetProfit inst S ≤
      ∑ k : Fin S.card,
        max 0 (inst.reward ((subsetSeq S)[k.val]'(by rw [length_subsetSeq]; exact k.isLt)) *
            π ^ (k.val + 1) -
          inst.cost ((subsetSeq S)[k.val]'(by rw [length_subsetSeq]; exact k.isLt))) := by
  rw [subsetNetProfit_eq, subsetReward_eq_sum_pow_of_const_prob inst hπ S]
  have hcost : subsetCost inst S =
      ∑ k : Fin S.card,
        inst.cost ((subsetSeq S)[k.val]'(by rw [length_subsetSeq]; exact k.isLt)) := by
    rw [subsetCost_eq_sum]
    refine Finset.sum_bij
      (fun j hj => ⟨(S.filter (· < j)).card,
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h => by
            have : j ∈ S.filter (· < j) := h.symm ▸ hj
            exact (lt_irrefl j) (Finset.mem_filter.mp this).2⟩)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb heq
      have hcard : (S.filter (· < a)).card = (S.filter (· < b)).card := congrArg Fin.val heq
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hss : S.filter (· < a) ⊂ S.filter (· < b) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun y hy => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hab⟩, fun h => by
              have : a ∈ S.filter (· < a) := h ▸ Finset.mem_filter.mpr ⟨ha, hab⟩
              exact (lt_irrefl a) (Finset.mem_filter.mp this).2⟩
        exact absurd hcard (Finset.card_lt_card hss).ne
      · rfl
      · have hss : S.filter (· < b) ⊂ S.filter (· < a) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun y hy => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hba⟩, fun h => by
              have : b ∈ S.filter (· < b) := h ▸ Finset.mem_filter.mpr ⟨hb, hba⟩
              exact (lt_irrefl b) (Finset.mem_filter.mp this).2⟩
        exact absurd hcard.symm (Finset.card_lt_card hss).ne
    · intro k _
      have hklen : k.val < (subsetSeq S).length := by rw [length_subsetSeq]; exact k.isLt
      exact ⟨(subsetSeq S)[k.val]'hklen, mem_subsetSeq.mp (List.getElem_mem hklen),
        Fin.ext (card_filter_lt_getElem_subsetSeq hklen)⟩
    · intro j hj
      have hlt : (S.filter (· < j)).card < (subsetSeq S).length := by
        rw [length_subsetSeq]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h => by
            have : j ∈ S.filter (· < j) := h.symm ▸ hj
            exact (lt_irrefl j) (Finset.mem_filter.mp this).2⟩)
      rw [getElem_subsetSeq_card_filter_lt hj hlt]
  rw [hcost, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun k _ => le_max_right 0 _

end CardDependentGreedy

end Papers.arxiv_2511_17105
