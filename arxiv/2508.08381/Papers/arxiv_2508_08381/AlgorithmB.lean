module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Benjamin Moseley, Kirk
   Pruhs, Marc Uetz, "Competitive Online Transportation Simplified", arXiv:2508.08381,
   https://arxiv.org/abs/2508.08381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2508_08381.AlgorithmA
public import Papers.arxiv_2508_08381.AnalysisA
public import Papers.arxiv_2508_08381.Defs
public import Papers.arxiv_2508_08381.TreeMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Algorithm B for the Itinerant Car Problem on Distinct-Garage Metrics (Section 2.3)

Formalizes Section 2.3 (`subsec:algB`) of Arndt, Moseley, Pruhs, and Uetz,
*Competitive Online Transportation Simplified* (`arXiv:2508.08381`), for metric spaces with
distinct garage locations (lifted to arbitrary garage configurations in `AlgorithmBLift`):

## Main definitions

* `Papers.arxiv_2508_08381.nearestGarage`: nearest-garage rounding map in an arbitrary metric
  space.
* `Papers.arxiv_2508_08381.mstGraph`, `mstWeightedTree`, `roundedTree`: minimum spanning tree `S`
  of the garage metric (via `CslibFrontier`'s `SimpleGraph.exists_isMST`) and its power-of-two
  rounded tree `T`.
* `Papers.arxiv_2508_08381.algorithmBOfInjective`, `algorithmBOfInjectiveStepGar`: Algorithm `B`
  for distinct-garage configurations, parameterized by any valid Eulerian tour family on `T`.

## Main results

* `Papers.arxiv_2508_08381.lemma_bottle4`, `lemma_bottle4_unit`: **Lemma 4** (`lem:bottle4`,
  `main.tex:479-498`), proving `δ * BottleOpt(J, T) ≤ 4 * Opt(I, M)` (and `BottleOpt(J, T) ≤
  4 * Opt(I, M)` when the minimum inter-garage distance `δ` is `1`).
* `Papers.arxiv_2508_08381.algorithmBOfInjective_step_props`,
  `algorithmBOfInjective_step_occupancy_delta`: validity, ejection-chain triangle inequality, and
  unique `+1` occupancy-delta property needed for Algorithm `C`.
* `Papers.arxiv_2508_08381.algorithmBOfInjective_isCompetitive`: **Theorem 5** (`thm:icp_B`,
  distinct-garage form, `main.tex:500-513`), proving `(8m - 7)`-competitiveness for every
  distinct-garage configuration and every Eulerian tour family.
-/

public section

namespace Papers.arxiv_2508_08381

universe u

/-! ### Nearest Garage Rounding -/

/-- Nearest garage to point `x` in an arbitrary metric space (`main.tex`, Section 2.3). -/
noncomputable def nearestGarage {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (x : X) : Fin m :=
  (Finset.exists_min_image Finset.univ (fun i : Fin m ↦ dist x (cfg.garage i))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose

lemma dist_nearestGarage_le {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (x : X) (i : Fin m) :
    dist x (cfg.garage (nearestGarage cfg hm x)) ≤ dist x (cfg.garage i) :=
  (Finset.exists_min_image Finset.univ (fun j : Fin m ↦ dist x (cfg.garage j))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)

lemma nearestGarage_garage_of_injective {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage) (i : Fin m) :
    nearestGarage cfg hm (cfg.garage i) = i := by
  have hle := dist_nearestGarage_le cfg hm (cfg.garage i) i
  rw [dist_self] at hle
  have hzero : dist (cfg.garage i) (cfg.garage (nearestGarage cfg hm (cfg.garage i))) = 0 :=
    le_antisymm hle dist_nonneg
  exact (hinj (dist_eq_zero.mp hzero)).symm

/-! ### Minimum Spanning Tree and Power-of-Two Rounding (Distinct Garages) -/

/-- Metric distance weight on unordered garage pairs `Sym2 (Fin m)`. -/
def garageWeight {X : Type u} [MetricSpace X] {m : ℕ} (cfg : GarageConfig X m) :
    Sym2 (Fin m) → ℝ :=
  Sym2.lift ⟨fun u v ↦ dist (cfg.garage u) (cfg.garage v), fun _ _ ↦ dist_comm _ _⟩

lemma garageWeight_mk {X : Type u} [MetricSpace X] {m : ℕ} (cfg : GarageConfig X m)
    (u v : Fin m) :
    garageWeight cfg s(u, v) = dist (cfg.garage u) (cfg.garage v) := by
  rfl

lemma garageWeight_nonneg {X : Type u} [MetricSpace X] {m : ℕ} (cfg : GarageConfig X m)
    (e : Sym2 (Fin m)) :
    0 ≤ garageWeight cfg e := by
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

/-- Minimum distance between distinct garages (or `1` when `m = 1`). -/
noncomputable def minGarageDist {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (_hm : 0 < m) (_hinj : Function.Injective cfg.garage) : ℝ :=
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  if h : pairs.Nonempty then
    let p := (Finset.exists_min_image pairs
      (fun q ↦ dist (cfg.garage q.1) (cfg.garage q.2)) h).choose
    dist (cfg.garage p.1) (cfg.garage p.2)
  else
    1

lemma minGarageDist_pos {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage) :
    0 < minGarageDist cfg hm hinj := by
  unfold minGarageDist
  dsimp only
  split_ifs with h
  · let p := (Finset.exists_min_image (Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 ≠ q.2))
      (fun q ↦ dist (cfg.garage q.1) (cfg.garage q.2)) h).choose
    have hp : p ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 ≠ q.2) :=
      (Finset.exists_min_image _ _ h).choose_spec.1
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact dist_pos.mpr (hinj.ne hne)
  · exact zero_lt_one

lemma minGarageDist_le_dist {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    {u v : Fin m} (huv : u ≠ v) :
    minGarageDist cfg hm hinj ≤ dist (cfg.garage u) (cfg.garage v) := by
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun q ↦ q.1 ≠ q.2)
  have hmem : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hne : pairs.Nonempty := ⟨(u, v), hmem⟩
  unfold minGarageDist
  dsimp only
  rw [dite_eq_left hne]
  exact (Finset.exists_min_image pairs (fun q ↦ dist (cfg.garage q.1) (cfg.garage q.2))
    hne).choose_spec.2 (u, v) hmem

lemma le_minGarageDist_of_forall_dist {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    {c : ℝ} (hc1 : c ≤ 1) (hdist : ∀ u v : Fin m, u ≠ v → c ≤ dist (cfg.garage u) (cfg.garage v)) :
    c ≤ minGarageDist cfg hm hinj := by
  unfold minGarageDist
  dsimp only
  split_ifs with h
  · let p := (Finset.exists_min_image (Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 ≠ q.2))
      (fun q ↦ dist (cfg.garage q.1) (cfg.garage q.2)) h).choose
    have hp : p ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 ≠ q.2) :=
      (Finset.exists_min_image _ _ h).choose_spec.1
    exact hdist p.1 p.2 (Finset.mem_filter.mp hp).2
  · exact hc1

lemma minGarageDist_le_garageWeight {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    {e : Sym2 (Fin m)} (he : ¬ e.IsDiag) :
    minGarageDist cfg hm hinj ≤ garageWeight cfg e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      intro h
      subst h
      exact he rfl
    exact minGarageDist_le_dist cfg hm hinj huv

/-- A minimum spanning tree `S` of the complete garage graph `(⊤, garageWeight cfg)`,
obtained via `CslibFrontier`'s `SimpleGraph.exists_isMST`. -/
noncomputable def mstGraph {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) : SimpleGraph (Fin m) :=
  (SimpleGraph.exists_isMST (G := (⊤ : SimpleGraph (Fin m)))
    (by have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; exact SimpleGraph.connected_top)
    (garageWeight cfg)).choose

lemma mstGraph_isMST {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) :
    SimpleGraph.IsMST (⊤ : SimpleGraph (Fin m)) (garageWeight cfg) (mstGraph cfg hm) :=
  (SimpleGraph.exists_isMST (G := (⊤ : SimpleGraph (Fin m)))
    (by have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; exact SimpleGraph.connected_top)
    (garageWeight cfg)).choose_spec

/-- The MST `S` packaged as a `WeightedTree m` with exact metric distances. -/
noncomputable def mstWeightedTree {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) : WeightedTree m where
  graph := mstGraph cfg hm
  isTree := (mstGraph_isMST cfg hm).1.2
  weight := garageWeight cfg
  weight_nonneg := garageWeight_nonneg cfg

private lemma exists_pow_two_ge (δ x : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, x ≤ δ * (2 : ℝ) ^ r := by
  obtain ⟨r, hr⟩ := exists_nat_gt (x / δ)
  refine ⟨r, ?_⟩
  have hlt : (r : ℝ) < (2 : ℝ) ^ r := by
    exact_mod_cast Nat.lt_two_pow_self (n := r)
  have hdiv : x / δ < (2 : ℝ) ^ r := lt_trans hr hlt
  have hmul := mul_lt_mul_of_pos_left hdiv hδ
  rw [mul_div_cancel₀ x (ne_of_gt hδ)] at hmul
  exact le_of_lt hmul

/-- Smallest natural exponent `r` such that `x ≤ δ * 2 ^ r`. -/
noncomputable def ceilPowTwoExp (δ x : ℝ) (hδ : 0 < δ) : ℕ := by
  classical
  exact Nat.find (exists_pow_two_ge δ x hδ)

lemma le_mul_pow_two_ceilPowTwoExp {δ x : ℝ} (hδ : 0 < δ) :
    x ≤ δ * (2 : ℝ) ^ ceilPowTwoExp δ x hδ := by
  classical
  exact Nat.find_spec (exists_pow_two_ge δ x hδ)

lemma mul_pow_two_ceilPowTwoExp_le {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    δ * (2 : ℝ) ^ ceilPowTwoExp δ x hδ ≤ 2 * x := by
  classical
  cases h : ceilPowTwoExp δ x hδ with
  | zero =>
    simp only [pow_zero, mul_one]
    linarith
  | succ k =>
    have hlt : ¬ x ≤ δ * (2 : ℝ) ^ k := by
      have hk : k < ceilPowTwoExp δ x hδ := by omega
      exact Nat.find_min (exists_pow_two_ge δ x hδ) hk
    push Not at hlt
    rw [pow_succ]
    linarith

lemma ceilPowTwoExp_two_pow (r : ℕ) :
    ceilPowTwoExp 1 ((2 : ℝ) ^ r) zero_lt_one = r := by
  classical
  have hle : ceilPowTwoExp 1 ((2 : ℝ) ^ r) zero_lt_one ≤ r :=
    Nat.find_le (by simp)
  have hge : r ≤ ceilPowTwoExp 1 ((2 : ℝ) ^ r) zero_lt_one := by
    by_contra hlt
    push Not at hlt
    have hspec := le_mul_pow_two_ceilPowTwoExp (δ := 1) (x := (2 : ℝ) ^ r) zero_lt_one
    rw [one_mul] at hspec
    have hstrict : (2 : ℝ) ^ ceilPowTwoExp 1 ((2 : ℝ) ^ r) zero_lt_one < (2 : ℝ) ^ r :=
      pow_lt_pow_right₀ one_lt_two hlt
    linarith
  exact le_antisymm hle hge

/-- Power-of-two rounded tree `T` obtained from the MST `S` by scaling by `δ = minGarageDist` and
rounding each edge weight up to the nearest power of two (`main.tex`, Section 2.3). -/
noncomputable def roundedTree {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage) :
    PowerOfTwoTree m where
  graph := mstGraph cfg hm
  isTree := (mstGraph_isMST cfg hm).1.2
  exp e := ceilPowTwoExp (minGarageDist cfg hm hinj) (garageWeight cfg e)
    (minGarageDist_pos cfg hm hinj)

lemma roundedTree_graph {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage) :
    (roundedTree cfg hm hinj).graph = mstGraph cfg hm := by
  rfl

lemma roundedTree_exp {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (e : Sym2 (Fin m)) :
    (roundedTree cfg hm hinj).exp e =
      ceilPowTwoExp (minGarageDist cfg hm hinj) (garageWeight cfg e)
        (minGarageDist_pos cfg hm hinj) := by
  rfl

lemma dist_le_minGarageDist_mul_roundedTree {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (u v : Fin m) :
    dist (cfg.garage u) (cfg.garage v) ≤
      minGarageDist cfg hm hinj * (roundedTree cfg hm hinj).edgeWeight s(u, v) := by
  rw [PowerOfTwoTree.edgeWeight_eq]
  exact le_mul_pow_two_ceilPowTwoExp (minGarageDist_pos cfg hm hinj)

lemma minGarageDist_mul_roundedTree_le_two_mul_weight {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    {e : Sym2 (Fin m)} (he : e ∈ (roundedTree cfg hm hinj).graph.edgeSet) :
    minGarageDist cfg hm hinj * (roundedTree cfg hm hinj).edgeWeight e ≤
      2 * garageWeight cfg e := by
  have hnotdiag : ¬ e.IsDiag := (roundedTree cfg hm hinj).graph.not_isDiag_of_mem_edgeSet he
  rw [PowerOfTwoTree.edgeWeight_eq]
  exact mul_pow_two_ceilPowTwoExp_le (minGarageDist_pos cfg hm hinj)
    (minGarageDist_le_garageWeight cfg hm hinj hnotdiag)

/-! ### Lemma 4 (`lem:bottle4`) -/

/-- **Lemma 4** (`lem:bottle4`, general unscaled form, `main.tex:479-498`): for any distinct-garage
metric configuration `cfg` with minimum inter-garage distance `δ = minGarageDist cfg hm hinj`,
rounded tree `T = roundedTree cfg hm hinj`, and rounded arrival sequence
`J = arr.map (nearestGarage cfg hm)`,
`δ * BottleOpt(J, T) ≤ 4 * Opt(I, M)`. -/
theorem lemma_bottle4 {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) :
    minGarageDist cfg hm hinj *
      (roundedTree cfg hm hinj).toWeightedTree.bottleOpt cfg.cap
        (arr.map (nearestGarage cfg hm)) ≤
      4 * optCost cfg arr := by
  let δ := minGarageDist cfg hm hinj
  have hδ : 0 < δ := minGarageDist_pos cfg hm hinj
  let S := mstWeightedTree cfg hm
  let T := roundedTree cfg hm hinj
  let ng := nearestGarage cfg hm
  let J := arr.map ng
  have hlenJ : J.length ≤ ∑ i : Fin m, cfg.cap i := by
    simpa [J, GarageConfig.totalCap_eq_sum] using hlen
  have hstep1 : δ * T.toWeightedTree.bottleOpt cfg.cap J ≤ 2 * S.bottleOpt cfg.cap J := by
    have hw : ∀ e ∈ T.toWeightedTree.graph.edgeSet,
        T.toWeightedTree.weight e ≤ (2 / δ) * S.weight e := by
      intro e he
      have h2 := minGarageDist_mul_roundedTree_le_two_mul_weight cfg hm hinj he
      change T.edgeWeight e ≤ (2 / δ) * garageWeight cfg e
      rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
      linarith
    have hbo := WeightedTree.bottleOpt_le_mul_of_le_weight (T₁ := T.toWeightedTree) (T₂ := S)
      rfl (by positivity : (0 : ℝ) ≤ 2 / δ) hw cfg.cap J hlenJ
    have hmul := mul_le_mul_of_nonneg_left hbo (le_of_lt hδ)
    calc
      δ * T.toWeightedTree.bottleOpt cfg.cap J
          ≤ δ * ((2 / δ) * S.bottleOpt cfg.cap J) := hmul
      _ = 2 * S.bottleOpt cfg.cap J := by field_simp [ne_of_gt hδ]
  have hstep2 : S.bottleOpt cfg.cap J ≤ 2 * optCost cfg arr := by
    obtain ⟨optAsg, hopt_feas, hopt_eq⟩ := exists_optAssignment cfg arr hlen
    let optAsgJ : Fin J.length → Fin m := fun t ↦ optAsg (Fin.cast (by simp [J]) t)
    have hfeasJ : IsCapFeasible cfg.cap optAsgJ := by
      rw [isCapFeasible_iff]
      intro g
      dsimp only [optAsgJ]
      rw [assignedCount_comp_cast (by simp [J] : J.length = arr.length)]
      exact (isFeasibleAssignment_iff cfg arr optAsg).mp hopt_feas g
    calc
      S.bottleOpt cfg.cap J ≤ S.bottleCost J optAsgJ := S.bottleOpt_le cfg.cap J hfeasJ
      _ = ∑ t : Fin J.length, S.bottleDist (J.get t) (optAsgJ t) :=
          S.bottleCost_eq_sum J optAsgJ
      _ ≤ ∑ t : Fin J.length,
            2 * dist (arr.get (Fin.cast (by simp [J]) t))
              (cfg.garage (optAsg (Fin.cast (by simp [J]) t))) := by
          apply Finset.sum_le_sum
          intro t _
          let t' : Fin arr.length := Fin.cast (by simp [J]) t
          have hJt : J.get t = ng (arr.get t') := by
            simp [J, t', List.get_eq_getElem]
          have hmst : S.bottleDist (J.get t) (optAsgJ t) ≤
              dist (cfg.garage (ng (arr.get t'))) (cfg.garage (optAsg t')) := by
            rw [hJt]
            exact isMST_bottleDist_le_weight (garageWeight_nonneg cfg) (mstGraph_isMST cfg hm)
              (ng (arr.get t')) (optAsg t')
          have htri := dist_triangle (cfg.garage (ng (arr.get t'))) (arr.get t')
            (cfg.garage (optAsg t'))
          rw [dist_comm (cfg.garage (ng (arr.get t'))) (arr.get t')] at htri
          have hnear := dist_nearestGarage_le cfg hm (arr.get t') (optAsg t')
          linarith
      _ = 2 * ∑ t : Fin J.length,
            dist (arr.get (Fin.cast (by simp [J]) t))
              (cfg.garage (optAsg (Fin.cast (by simp [J]) t))) := by
          rw [← Finset.mul_sum]
      _ = 2 * assignmentCost cfg arr optAsg := by
          rw [assignmentCost_eq_sum]
          congr 1
          exact Equiv.sum_comp (finCongr (by simp [J] : J.length = arr.length))
            (fun u : Fin arr.length ↦ dist (arr.get u) (cfg.garage (optAsg u)))
      _ = 2 * optCost cfg arr := by rw [hopt_eq]
  linarith

/-- **Lemma 4** (`lem:bottle4`, unit-minimum-distance form, `main.tex:479-482`):
when the minimum inter-garage distance is scaled to `1`, `BottleOpt(J, T) ≤ 4 * Opt(I, M)`. -/
theorem lemma_bottle4_unit {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (hunit : minGarageDist cfg hm hinj = 1)
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) :
    (roundedTree cfg hm hinj).toWeightedTree.bottleOpt cfg.cap
      (arr.map (nearestGarage cfg hm)) ≤
      4 * optCost cfg arr := by
  have h := lemma_bottle4 cfg hm hinj arr hlen
  simpa [hunit] using h

/-! ### Algorithm B on Distinct-Garage Metric Configurations -/

/-- Algorithm `B` (`main.tex`, Section 2.3) on a distinct-garage configuration `cfg`, parameterized
by an Eulerian tour family `tours` on the power-of-two rounded MST `T = roundedTree cfg hm hinj`.
On each arrival `cur`, it first moves the new car to its nearest garage `ng cur`, then simulates
Algorithm `A` on `T`. -/
noncomputable def algorithmBOfInjective {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj)) : ItinerantCarAlg cfg where
  moves prev cur :=
    let T := roundedTree cfg hm hinj
    let ng := nearestGarage cfg hm
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ ng (prev.get t)) (ng cur)
    let prevPos : Fin prev.length → ℕ :=
      runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng) ∘ Fin.cast (by simp)
    (Fin.last prev.length, ng cur) ::
      (stepCar T tours cfg.cap cfg.cap_pos a prevPos).moves
  pos prev cur :=
    let T := roundedTree cfg hm hinj
    let ng := nearestGarage cfg hm
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ ng (prev.get t)) (ng cur)
    let prevPos : Fin prev.length → ℕ :=
      runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng) ∘ Fin.cast (by simp)
    carGar T tours a (stepCar T tours cfg.cap cfg.cap_pos a prevPos).pos

/-- Unique previously unfull garage whose occupancy increases by `1` when Algorithm `B` processes
car `cur` after prefix `prev` (`main.tex`, Section 3). -/
noncomputable def algorithmBOfInjectiveStepGar {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj))
    (prev : List X) (cur : X) : Fin m :=
  let T := roundedTree cfg hm hinj
  let ng := nearestGarage cfg hm
  let a : Fin (prev.length + 1) → Fin m :=
    Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ ng (prev.get t)) (ng cur)
  let prevPos : Fin prev.length → ℕ :=
    runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng) ∘ Fin.cast (by simp)
  (stepCar T tours cfg.cap cfg.cap_pos a prevPos).parkedGar

lemma algorithmBOfInjectiveStepGar_eq {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj))
    (prev : List X) (cur : X) :
    algorithmBOfInjectiveStepGar cfg hm hinj tours prev cur =
      (stepCar (roundedTree cfg hm hinj) tours cfg.cap cfg.cap_pos
        (Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ nearestGarage cfg hm (prev.get t))
          (nearestGarage cfg hm cur))
        (runAlgA (roundedTree cfg hm hinj) tours cfg.cap cfg.cap_pos
          (prev.map (nearestGarage cfg hm)) ∘
            Fin.cast (by simp : prev.length = (prev.map (nearestGarage cfg hm)).length))).parkedGar
      := by
  rfl

private lemma stepCar_cast_pos' {m : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)
    (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a₁ : Fin (k₁ + 1) → Fin m) (p₁ : Fin k₁ → ℕ) (x : Fin (k₁ + 1)) :
    (stepCar T tours cap hcap a₁ p₁).pos x =
    (stepCar T tours cap hcap (a₁ ∘ Fin.cast (by rw [hk])) (p₁ ∘ Fin.cast hk.symm)).pos
      (Fin.cast (by rw [hk]) x) := by
  subst hk
  rfl

private lemma stepCar_cast_parkedGar {m : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)
    (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a₁ : Fin (k₁ + 1) → Fin m) (p₁ : Fin k₁ → ℕ) :
    (stepCar T tours cap hcap a₁ p₁).parkedGar =
    (stepCar T tours cap hcap (a₁ ∘ Fin.cast (by rw [hk])) (p₁ ∘ Fin.cast hk.symm)).parkedGar := by
  subst hk
  rfl

private lemma stepCar_map_pos_concat {X : Type u} {m : ℕ} (T : PowerOfTwoTree m)
    (tours : TourFamily T) (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (f : X → Fin m) (prev : List X) (cur : X) (u : Fin (prev.length + 1)) :
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun s ↦ f (prev.get s)) (f cur)
    let prevPos' : Fin prev.length → ℕ :=
      runAlgA T tours cap hcap (prev.map f) ∘ Fin.cast (by simp)
    (stepCar T tours cap hcap a prevPos').pos u =
      runAlgA T tours cap hcap ((prev ++ [cur]).map f) (Fin.cast (by simp) u) := by
  intro a prevPos'
  have hstep := runAlgA_concat_eq_stepCar T tours cap hcap (prev.map f) (f cur)
  have h1 := stepCar_cast_pos' T tours cap hcap
    (by simp : prev.length = (prev.map f).length) a prevPos' u
  have h2 : a ∘ Fin.cast (by simp : (prev.map f).length + 1 = prev.length + 1) =
      Fin.snoc (α := fun _ ↦ Fin m) (prev.map f).get (f cur) := by
    funext x
    refine Fin.lastCases ?_ ?_ x
    · simp [a]
    · intro s; simp [a, List.get_eq_getElem]
  have h3 : prevPos' ∘ Fin.cast (by simp : (prev.map f).length = prev.length) =
      runAlgA T tours cap hcap (prev.map f) := by
    funext x; simp [prevPos']
  rw [h1, h2, h3]
  have h4 := congrFun hstep (Fin.cast (by simp) u)
  have hmap : (prev ++ [cur]).map f = prev.map f ++ [f cur] := by simp
  have hcast_run : ∀ {l₁ l₂ : List (Fin m)} (hl : l₁ = l₂) (idx : Fin l₁.length),
      runAlgA T tours cap hcap l₁ idx =
      runAlgA T tours cap hcap l₂ (Fin.cast (congrArg List.length hl) idx) := by
    rintro _ _ rfl _; rfl
  rw [hcast_run hmap]
  simpa [Function.comp_apply] using h4.symm

lemma algorithmBOfInjective_finalAssign {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj)) (arr : List X) :
    (algorithmBOfInjective cfg hm hinj tours).finalAssign arr =
      algAAssign (roundedTree cfg hm hinj) tours cfg.cap cfg.cap_pos
        (arr.map (nearestGarage cfg hm)) ∘ Fin.cast (by simp) := by
  let T := roundedTree cfg hm hinj
  let ng := nearestGarage cfg hm
  cases arr using List.reverseRecOn with
  | nil => funext t; exact Fin.elim0 t
  | append_singleton prev cur =>
    funext t
    rw [ItinerantCarAlg.finalAssign_concat]
    simp only [algorithmBOfInjective, Function.comp_apply, algAAssign_eq]
    have hpos := stepCar_map_pos_concat T tours cfg.cap cfg.cap_pos ng prev cur
      (Fin.cast (by simp) t)
    have hgar :
        Fin.snoc (α := fun _ ↦ Fin m) (fun s : Fin prev.length ↦ ng (prev.get s)) (ng cur)
          (Fin.cast (by simp) t) =
        ((prev ++ [cur]).map ng).get (Fin.cast (by simp) t) := by
      let u : Fin (prev.length + 1) := Fin.cast (by simp) t
      change Fin.snoc (α := fun _ ↦ Fin m) (fun s : Fin prev.length ↦ ng (prev.get s)) (ng cur) u =
        ((prev ++ [cur]).map ng).get (Fin.cast (by simp) u)
      refine Fin.lastCases ?_ ?_ u
      · simp [List.get_eq_getElem]
      · intro s; simp [List.get_eq_getElem]
    exact carGar_congr T tours hgar hpos

/-- Step-level invariants of `algorithmBOfInjective`: validity, cost bound by nearest-garage
distance plus `δ`-scaled Algorithm `A` increment, and ejection-chain triangle inequality for
Algorithm `C`. -/
theorem algorithmBOfInjective_step_props {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj))
    (prev : List X) (cur : X) (hlen : prev.length + 1 ≤ cfg.totalCap) :
    let algB := algorithmBOfInjective cfg hm hinj tours
    let T := roundedTree cfg hm hinj
    let ng := nearestGarage cfg hm
    let g := algorithmBOfInjectiveStepGar cfg hm hinj tours prev cur
    (applyMoves cfg (algB.startLoc prev cur) (algB.moves prev cur)).1 =
      (fun u ↦ cfg.garage (algB.pos prev cur u)) ∧
    IsCapFeasible cfg.cap (algB.pos prev cur) ∧
    algB.stepCost prev cur ≤
      dist cur (cfg.garage (ng cur)) +
        minGarageDist cfg hm hinj *
          (algACost T tours cfg.cap cfg.cap_pos ((prev ++ [cur]).map ng) -
            algACost T tours cfg.cap cfg.cap_pos (prev.map ng)) ∧
    dist cur (cfg.garage g) ≤ algB.stepCost prev cur := by
  intro algB T ng g
  have hlen' : prev.length + 1 ≤ ∑ i : Fin m, cfg.cap i := by
    simpa [GarageConfig.totalCap_eq_sum] using hlen
  let a : Fin (prev.length + 1) → Fin m :=
    Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ ng (prev.get t)) (ng cur)
  let prevPos : Fin prev.length → ℕ :=
    runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng) ∘
      Fin.cast (by simp : prev.length = (prev.map ng).length)
  have hprev_done :
      InvDone T tours cfg.cap (fun u : Fin prev.length ↦ a (Fin.castSucc u)) prevPos := by
    have hd := runAlgA_invDone T tours cfg.cap cfg.cap_pos (prev.map ng) (by
      simp only [List.length_map]; omega)
    have hget : (fun u : Fin prev.length ↦ a (Fin.castSucc u)) =
        (prev.map ng).get ∘ Fin.cast (by simp : prev.length = (prev.map ng).length) := by
      funext u; simp [a, List.get_eq_getElem]
    have hgar_comp :
        carGar T tours (fun u : Fin prev.length ↦ a (Fin.castSucc u)) prevPos =
        fun t : Fin prev.length ↦ carGar T tours (prev.map ng).get
          (runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng))
          (Fin.cast (by simp : prev.length = (prev.map ng).length) t) := by
      funext t
      exact carGar_congr T tours (congrFun hget t) rfl
    refine ⟨fun u ↦ ?_, (isCapFeasible_iff cfg.cap _).mpr fun h ↦ ?_, fun u q hq ↦ ?_⟩
    · have hlt := hd.pos_lt (Fin.cast (by simp : prev.length = (prev.map ng).length) u)
      have hau : (prev.map ng).get (Fin.cast (by simp : prev.length = (prev.map ng).length) u) =
          a (Fin.castSucc u) := (congrFun hget u).symm
      rw [hau] at hlt
      exact hlt
    · rw [hgar_comp, assignedCount_comp_cast (by simp : prev.length = (prev.map ng).length)]
      exact (isCapFeasible_iff cfg.cap _).mp hd.cap_le h
    · let u' : Fin (prev.map ng).length :=
        Fin.cast (by simp : prev.length = (prev.map ng).length) u
      have hfd := hd.visited_full u' q (by simpa [prevPos] using hq)
      have hau : (prev.map ng).get u' = a (Fin.castSucc u) := (congrFun hget u).symm
      dsimp only at hfd ⊢
      rw [fullAtMostDone_iff] at hfd ⊢
      have hstep_eq :
          (carRoute T tours ((prev.map ng).get u'))[q]'(lt_trans
            (by simpa [prevPos] using hq) (hd.pos_lt u')) =
          (carRoute T tours (a (Fin.castSucc u)))[q]'(by
            have hlt := hd.pos_lt u'
            rw [hau] at hlt
            exact lt_trans hq hlt) := by
        congr 1; rw [hau]
      rw [hstep_eq] at hfd
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rw [hgar_comp, assignedCount_comp_cast (by simp : prev.length = (prev.map ng).length)]
        exact hfd.1
      · have hwl := hfd.2 (Fin.cast (by simp) w) (by
          exact (congrFun hgar_comp w).symm.trans hw)
        have hcongr := carLvl_congr T tours
          (a₁ := fun u : Fin prev.length ↦ a (Fin.castSucc u)) (pos₁ := prevPos) (u₁ := w)
          (a₂ := (prev.map ng).get) (pos₂ := runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng))
          (u₂ := Fin.cast (by simp : prev.length = (prev.map ng).length) w)
          (congrFun hget w) rfl
        rw [hcongr]
        exact hwl
  let initPos : Fin (prev.length + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) prevPos 0
  have hspec := stepCar_spec T tours cfg.cap cfg.cap_pos (by omega) a prevPos hprev_done
  have hmet := stepCar_metricSpec T tours cfg (by omega) a prevPos hprev_done
  let loc0 := Function.update (algB.startLoc prev cur) (Fin.last prev.length) (cfg.garage (ng cur))
  have hloc0 : ∀ u, loc0 u = cfg.garage (carGar T tours a initPos u) := by
    intro u
    refine Fin.lastCases ?_ ?_ u
    · simp only [loc0, Function.update_self]
      have hent0 := carEntry_zero T tours a initPos (Fin.last prev.length) (by simp [initPos])
      rw [carGar_eq_snd, hent0]
      simp [a]
    · intro s
      dsimp only [loc0]
      rw [Function.update_of_ne (Fin.castSucc_ne_last s), ItinerantCarAlg.startLoc_castSucc,
        algorithmBOfInjective_finalAssign]
      simp only [Function.comp_apply, algAAssign_eq]
      congr 1
      exact (carGar_congr T tours
        (by simp [a, ng, List.get_eq_getElem])
        (by simp [initPos, prevPos, T, ng])).symm
  have hmoves : algB.moves prev cur =
      (Fin.last prev.length, ng cur) :: (stepCar T tours cfg.cap cfg.cap_pos a prevPos).moves :=
    rfl
  have hstep_cost_eq : algB.stepCost prev cur =
      dist cur (cfg.garage (ng cur)) +
        (applyMoves cfg loc0 (stepCar T tours cfg.cap cfg.cap_pos a prevPos).moves).2 := by
    rw [ItinerantCarAlg.stepCost_eq, hmoves, applyMoves_cons, ItinerantCarAlg.startLoc_last]
  refine ⟨?_, hspec.invDone.cap_le, ?_, ?_⟩
  · rw [hmoves, applyMoves_cons]
    exact hmet.apply_loc loc0 hloc0
  · rw [hstep_cost_eq]
    have hedge_le : ∀ u v : Fin m, T.graph.Adj u v →
        dist (cfg.garage u) (cfg.garage v) ≤ minGarageDist cfg hm hinj * T.edgeWeight s(u, v) :=
      fun u v _ ↦ dist_le_minGarageDist_mul_roundedTree cfg hm hinj u v
    have hcost_le := hmet.apply_cost_le loc0 hloc0 (minGarageDist cfg hm hinj)
      (le_of_lt (minGarageDist_pos cfg hm hinj)) hedge_le
    have hsum1 :
        ∑ u : Fin (prev.length + 1),
          routePrefixCost T tours (a u) ((stepCar T tours cfg.cap cfg.cap_pos a prevPos).pos u) =
        algACost T tours cfg.cap cfg.cap_pos ((prev ++ [cur]).map ng) := by
      rw [algACost_eq_sum]
      let e : Fin (prev.length + 1) ≃ Fin ((prev ++ [cur]).map ng).length := finCongr (by simp)
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro u _
      have ha_u : a u = ((prev ++ [cur]).map ng).get (e u) := by
        refine Fin.lastCases ?_ ?_ u
        · simp [a, e, List.get_eq_getElem]
        · intro s; simp [a, e, List.get_eq_getElem]
      rw [stepCar_map_pos_concat T tours cfg.cap cfg.cap_pos ng prev cur u, ha_u]
      rfl
    have hsum2 :
        ∑ u : Fin (prev.length + 1), routePrefixCost T tours (a u) (initPos u) =
        algACost T tours cfg.cap cfg.cap_pos (prev.map ng) := by
      rw [Fin.sum_univ_castSucc, algACost_eq_sum]
      simp only [initPos, Fin.snoc_last, routePrefixCost_zero, add_zero, Fin.snoc_castSucc]
      let e : Fin prev.length ≃ Fin (prev.map ng).length := finCongr (by simp)
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro s _
      have ha_s : a (Fin.castSucc s) = (prev.map ng).get (e s) := by
        simp [a, e, List.get_eq_getElem]
      rw [ha_s]
      rfl
    rw [Finset.sum_sub_distrib, hsum1, hsum2] at hcost_le
    linarith
  · rw [hstep_cost_eq]
    have htri_moves := hmet.apply_triangle loc0 hloc0
    have hent0 := carEntry_zero T tours a initPos (Fin.last prev.length) (by simp [initPos])
    have hcar0 : carGar T tours a initPos (Fin.last prev.length) = ng cur := by
      rw [carGar_eq_snd, hent0]
      simp [a]
    have hg_eq : (stepCar T tours cfg.cap cfg.cap_pos a prevPos).parkedGar = g := rfl
    rw [hcar0, hg_eq] at htri_moves
    have htri := dist_triangle cur (cfg.garage (ng cur)) (cfg.garage g)
    linarith

/-- Occupancy delta for `algorithmBOfInjective`: processing `cur` after `prev` increases the
occupancy of the unique garage `g = algorithmBOfInjectiveStepGar ... prev cur` by `1` (from
strictly below capacity) and leaves every other garage's occupancy unchanged. -/
theorem algorithmBOfInjective_step_occupancy_delta {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj))
    (prev : List X) (cur : X) (hlen : prev.length + 1 ≤ cfg.totalCap) :
    let algB := algorithmBOfInjective cfg hm hinj tours
    let g := algorithmBOfInjectiveStepGar cfg hm hinj tours prev cur
    assignedCount (algB.finalAssign prev) g < cfg.cap g ∧
    assignedCount (algB.finalAssign (prev ++ [cur])) g =
      assignedCount (algB.finalAssign prev) g + 1 ∧
    ∀ h : Fin m, h ≠ g →
      assignedCount (algB.finalAssign (prev ++ [cur])) h =
        assignedCount (algB.finalAssign prev) h := by
  intro algB g
  let T := roundedTree cfg hm hinj
  let ng := nearestGarage cfg hm
  have hlenJ : (prev.map ng).length + 1 ≤ ∑ i : Fin m, cfg.cap i := by
    simpa [GarageConfig.totalCap_eq_sum] using hlen
  have hdelta := stepCar_occupancy_delta T tours cfg.cap cfg.cap_pos (prev.map ng) (ng cur) hlenJ
  dsimp only at hdelta
  have hg_eq : g =
      (stepCar T tours cfg.cap cfg.cap_pos
        (Fin.snoc (α := fun _ ↦ Fin m) (prev.map ng).get (ng cur))
        (runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng))).parkedGar := by
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun s ↦ ng (prev.get s)) (ng cur)
    let prevPos : Fin prev.length → ℕ :=
      runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng) ∘ Fin.cast (by simp)
    change (stepCar T tours cfg.cap cfg.cap_pos a prevPos).parkedGar = _
    rw [stepCar_cast_parkedGar T tours cfg.cap cfg.cap_pos
      (by simp : prev.length = (prev.map ng).length) a prevPos]
    have h2 : a ∘ Fin.cast (by simp : (prev.map ng).length + 1 = prev.length + 1) =
        Fin.snoc (α := fun _ ↦ Fin m) (prev.map ng).get (ng cur) := by
      funext x
      refine Fin.lastCases ?_ ?_ x
      · simp [a]
      · intro s; simp [a, List.get_eq_getElem]
    have h3 : prevPos ∘ Fin.cast (by simp : (prev.map ng).length = prev.length) =
        runAlgA T tours cfg.cap cfg.cap_pos (prev.map ng) := by
      funext x; simp [prevPos]
    rw [h2, h3]
  have hcnt_prev : ∀ h : Fin m,
      assignedCount (algB.finalAssign prev) h =
        assignedCount (algAAssign T tours cfg.cap cfg.cap_pos (prev.map ng)) h := by
    intro h
    rw [algorithmBOfInjective_finalAssign]
    exact assignedCount_comp_cast (by simp : prev.length = (prev.map ng).length) _ h
  have hcnt_next : ∀ h : Fin m,
      assignedCount (algB.finalAssign (prev ++ [cur])) h =
        assignedCount (algAAssign T tours cfg.cap cfg.cap_pos (prev.map ng ++ [ng cur])) h := by
    intro h
    rw [algorithmBOfInjective_finalAssign]
    have hmap : (prev ++ [cur]).map ng = prev.map ng ++ [ng cur] := by simp
    have hcast :
        assignedCount
          (fun t : Fin (prev ++ [cur]).length ↦
            algAAssign T tours cfg.cap cfg.cap_pos ((prev ++ [cur]).map ng)
              (Fin.cast (by simp : (prev ++ [cur]).length = ((prev ++ [cur]).map ng).length) t))
          h =
        assignedCount (algAAssign T tours cfg.cap cfg.cap_pos ((prev ++ [cur]).map ng)) h :=
      assignedCount_comp_cast
        (by simp : (prev ++ [cur]).length = ((prev ++ [cur]).map ng).length)
        (algAAssign T tours cfg.cap cfg.cap_pos ((prev ++ [cur]).map ng)) h
    change assignedCount
      (fun t : Fin (prev ++ [cur]).length ↦
        algAAssign T tours cfg.cap cfg.cap_pos ((prev ++ [cur]).map ng)
          (Fin.cast (by simp : (prev ++ [cur]).length = ((prev ++ [cur]).map ng).length) t)) h = _
    rw [hcast]
    have hrew : ∀ {l₁ l₂ : List (Fin m)} (hl : l₁ = l₂),
        assignedCount (algAAssign T tours cfg.cap cfg.cap_pos l₁) h =
          assignedCount (algAAssign T tours cfg.cap cfg.cap_pos l₂) h := by
      rintro _ _ rfl; rfl
    exact hrew hmap
  rw [hg_eq]
  refine ⟨?_, ?_, fun h hh ↦ ?_⟩
  · rw [hcnt_prev]; exact hdelta.1
  · rw [hcnt_next, hcnt_prev]; exact hdelta.2.1
  · rw [hcnt_next, hcnt_prev]; exact hdelta.2.2 h hh

/-- **Theorem 5** (`thm:icp_B`, distinct-garage form, `main.tex:500-513`): `algorithmBOfInjective`
is valid and `(8m - 7)`-competitive for every distinct-garage configuration and every Eulerian
tour family `tours`. -/
theorem algorithmBOfInjective_isCompetitive {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj)) :
    (algorithmBOfInjective cfg hm hinj tours).IsCompetitive (8 * (m : ℝ) - 7) := by
  rw [ItinerantCarAlg.isCompetitive_iff]
  let algB := algorithmBOfInjective cfg hm hinj tours
  let T := roundedTree cfg hm hinj
  let ng := nearestGarage cfg hm
  have hval : algB.IsValid :=
    (ItinerantCarAlg.isValid_iff algB).mpr fun prev cur hlen ↦
      let h := algorithmBOfInjective_step_props cfg hm hinj tours prev cur hlen
      ⟨h.1, h.2.1⟩
  refine ⟨hval, fun arr hlen ↦ ?_⟩
  have hcost_decomp :
      algB.cost arr ≤
        (∑ t : Fin arr.length, dist (arr.get t) (cfg.garage (ng (arr.get t)))) +
        minGarageDist cfg hm hinj * algACost T tours cfg.cap cfg.cap_pos (arr.map ng) := by
    induction arr using List.reverseRecOn with
    | nil =>
      rw [ItinerantCarAlg.cost_nil, List.map_nil, algACost_nil]
      simp
    | append_singleton prev cur ih =>
      have hlen_prev : prev.length ≤ cfg.totalCap := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hlen_step : prev.length + 1 ≤ cfg.totalCap := by simpa using hlen
      have hih := ih hlen_prev
      have hstep := (algorithmBOfInjective_step_props cfg hm hinj tours prev cur hlen_step).2.2.1
      rw [ItinerantCarAlg.cost_concat]
      have hsum_concat :
          ∑ t : Fin (prev ++ [cur]).length,
            dist ((prev ++ [cur]).get t) (cfg.garage (ng ((prev ++ [cur]).get t))) =
          (∑ t : Fin prev.length, dist (prev.get t) (cfg.garage (ng (prev.get t)))) +
            dist cur (cfg.garage (ng cur)) := by
        let e : Fin (prev ++ [cur]).length ≃ Fin (prev.length + 1) := finCongr (by simp)
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          have hget : (prev ++ [cur]).get (e.symm (Fin.castSucc t)) = prev.get t := by
            simp [e, List.get_eq_getElem]
          rw [hget]
        · have hget : (prev ++ [cur]).get (e.symm (Fin.last prev.length)) = cur := by
            simp [e, List.get_eq_getElem]
          rw [hget]
      rw [hsum_concat]
      linarith
  have hnear_le_opt :
      ∑ t : Fin arr.length, dist (arr.get t) (cfg.garage (ng (arr.get t))) ≤ optCost cfg arr := by
    obtain ⟨optAsg, _, hopt_eq⟩ := exists_optAssignment cfg arr hlen
    rw [← hopt_eq, assignmentCost_eq_sum]
    exact Finset.sum_le_sum fun t _ ↦ dist_nearestGarage_le cfg hm (arr.get t) (optAsg t)
  have hA_le := algorithmA_cost_le T tours cfg.cap cfg.cap_pos (arr.map ng) (by
    simpa [GarageConfig.totalCap_eq_sum] using hlen)
  have hbot4 := lemma_bottle4 cfg hm hinj arr hlen
  have hδ : 0 ≤ minGarageDist cfg hm hinj := le_of_lt (minGarageDist_pos cfg hm hinj)
  have hm_ge : (0 : ℝ) ≤ 2 * (m : ℝ) - 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hterm2 :
      minGarageDist cfg hm hinj * algACost T tours cfg.cap cfg.cap_pos (arr.map ng) ≤
        (2 * (m : ℝ) - 2) * (4 * optCost cfg arr) := by
    calc
      minGarageDist cfg hm hinj * algACost T tours cfg.cap cfg.cap_pos (arr.map ng)
          ≤ minGarageDist cfg hm hinj *
              ((2 * (m : ℝ) - 2) * T.toWeightedTree.bottleOpt cfg.cap (arr.map ng)) :=
            mul_le_mul_of_nonneg_left hA_le hδ
      _ = (2 * (m : ℝ) - 2) *
            (minGarageDist cfg hm hinj * T.toWeightedTree.bottleOpt cfg.cap (arr.map ng)) := by
            ring
      _ ≤ (2 * (m : ℝ) - 2) * (4 * optCost cfg arr) :=
            mul_le_mul_of_nonneg_left hbot4 hm_ge
  linarith

end Papers.arxiv_2508_08381
