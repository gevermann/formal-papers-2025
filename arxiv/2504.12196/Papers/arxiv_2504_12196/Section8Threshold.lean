module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2504_12196.Defs
public import Papers.arxiv_2504_12196.SecondMoment

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Section 8: Constant-Length Threshold and Poisson Convergence

Formalization of Section 8 (`\label{sec:8a}`, `LongOrderedPaths_rev_4_1_2026.tex`, L895–943) of
Dudek–Frieze–Pegden (*Loose paths in random ordered hypergraphs*, `arXiv:2504.12196`,
rev. 2026-04-02): sharp threshold $\ell_{\max} = \ell$ and Poisson limit.

## Main declarations

- `Papers.arxiv_2504_12196.sec8_upper_bound` (8.1, L897–906): $\ell_{\max} \le \ell$ a.a.s.
- `Papers.arxiv_2504_12196.sec8_lower_bound`, `sec8_lower_bound_isLittleO` (8.2, L908–931):
  $\ell \le \ell_{\max}$ a.a.s. (and `sec8_lower_bound_zero_counterexample` for `div_zero`).
- `Papers.arxiv_2504_12196.sec8_threshold`, `sec8_threshold_isLittleO` (8.2):
  $\ell_{\max} = \ell$.
- `Papers.arxiv_2504_12196.sec8_poisson_convergence` (8.3, L933–943): convergence to
  $\mathrm{Po}(c^\ell / (\ell(r - 1) + 1)!)$.

## Formalization Notes

None. (Lean division sets `a / 0 = 0`, so `sec8_lower_bound` includes `∀ᶠ n, 0 < (p n : ℝ)`,
discharged automatically under `=o[Filter.atTop]` in `sec8_lower_bound_isLittleO`.)
-/

public section

namespace Papers.arxiv_2504_12196

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat Topology unitInterval

/-! ### Sections 8.1 and 8.2: Upper bound, lower bound, and sharp threshold -/

private lemma rpow_threshold_pow_eq {r m n : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((n : ℝ) ^ ((r : ℝ) - 1 + 1 / (m : ℝ))) ^ m = (n : ℝ) ^ (m * (r - 1) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast]
  congr 1; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]; field_simp [hm_ne]

/-- Upper bound for constant path length `ℓ`: if `3 ≤ r`, `2 ≤ ℓ`, and
`p n ≪ 1 / n ^ (r - 1 + 1 / (ℓ + 1))`, then a.a.s. `maxOrderedLoosePathLength H ≤ ℓ`. -/
theorem sec8_upper_bound {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {p : ℕ → I}
    (hp_high : IsMuchLess (fun n ↦ (p n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1)))) :
    HoldsAAS (r := r) p (fun _ H ↦ maxOrderedLoosePathLength H ≤ ℓ) := by
  refine holdsAAS_of_compl_tendsto_zero ?_
  let s₁ := (ℓ + 1) * (r - 1) + 1
  have hbase : Tendsto
      (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1))) atTop (𝓝 0) :=
    ((isMuchLess_iff _ _).mp hp_high).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n _; rw [div_div_eq_mul_div, div_one])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_pow (Nat.succ_ne_zero ℓ)] using hbase.pow (ℓ + 1))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [show {ω : EdgeConfig r (Fin n) | ¬ maxOrderedLoosePathLength (fromEdgeConfig ω) ≤ ℓ} =
      {ω : EdgeConfig r (Fin n) | ℓ + 1 ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} by
    ext ω; simp only [Set.mem_ofPred_eq, not_le, Nat.lt_iff_add_one_le]]
  have hmarkov := hypergraphMeasure_real_le_maxOrderedLoosePathLength (V := Fin n) (p n)
    (by omega : 2 ≤ r) (by omega : 1 ≤ ℓ + 1)
  rw [Fintype.card_fin] at hmarkov
  have hrpow : ((n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1))) ^ (ℓ + 1) = (n : ℝ) ^ s₁ := by
    simpa [Nat.cast_add, Nat.cast_one] using
      rpow_threshold_pow_eq (by omega : 1 ≤ r) (by omega : 1 ≤ ℓ + 1) hn1
  calc (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ℓ + 1 ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)}
      ≤ (n.choose s₁ : ℝ) * (p n : ℝ) ^ (ℓ + 1) := hmarkov
    _ ≤ (n : ℝ) ^ s₁ * (p n : ℝ) ^ (ℓ + 1) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_pow n s₁) (pow_nonneg (p n).2.1 _)
    _ = ((p n : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1))) ^ (ℓ + 1) := by
        rw [← hrpow, mul_pow, mul_comm]

/-- Lower bound for constant path length `ℓ`: if `3 ≤ r`, `2 ≤ ℓ`,
`1 / n ^ (r - 1 + 1 / ℓ) ≪ p n`, and `p n > 0` eventually, then a.a.s.
`ℓ ≤ maxOrderedLoosePathLength H`. -/
theorem sec8_lower_bound {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {p : ℕ → I}
    (hp_low : IsMuchLess (fun n ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ)))
      (fun n ↦ (p n : ℝ)))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ)) :
    HoldsAAS (r := r) p (fun _ H ↦ ℓ ≤ maxOrderedLoosePathLength H) := by
  refine holdsAAS_of_compl_tendsto_zero ?_
  let s := ℓ * (r - 1) + 1
  let δ : ℕ → ℝ := fun n ↦ (1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) / (p n : ℝ)
  let C₀ : ℝ := 2 * (2 * (s : ℝ)) ^ (r - 1)
  have hsum_lim : Tendsto (fun n : ℕ ↦ 2 * (ℓ : ℝ) * (s : ℝ) *
      ∑ a ∈ Icc 1 ℓ, (C₀ * δ n) ^ a) atTop (𝓝 0) := by
    have ht : ∀ a ∈ Icc 1 ℓ, Tendsto (fun n : ℕ ↦ (C₀ * δ n) ^ a) atTop (𝓝 0) := fun a ha ↦ by
      simpa only [δ, zero_pow (by have := (mem_Icc.mp ha).1; omega : a ≠ 0), mul_zero] using
        (((isMuchLess_iff _ _).mp hp_low).const_mul C₀).pow a
    simpa using (tendsto_finsetSum (Icc 1 ℓ) ht).const_mul (2 * (ℓ : ℝ) * (s : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hp_pos, eventually_ge_atTop (max (3 * ℓ * s) 1)] with n hpn hn_ge
  have hn_le : 3 * ℓ * s ≤ n := (le_max_left _ _).trans hn_ge
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
  have htail := hypergraphMeasure_real_not_le_maxOrderedLoosePathLength_le
    (by omega : 2 ≤ r) (by omega : 1 ≤ ℓ) hpn hn_le
  dsimp only at htail
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h2s_r : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right s (by omega : 2 ≤ 3 * ℓ)).trans hn_le
  have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hfrac : (s : ℝ) / ((n : ℝ) - (s : ℝ)) ≤ 2 * (s : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hns_pos hn_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hbase_le : 2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹ ≤
      C₀ * δ n * (n : ℝ) ^ (1 / (ℓ : ℝ)) := by
    have hpow_le : ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) ≤
        (2 * (s : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1) := by
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) hfrac (r - 1)
    have hinv : (p n : ℝ)⁻¹ = δ n * ((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (1 / (ℓ : ℝ))) := by
      dsimp [δ]; rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one,
        ← Real.rpow_add hn_pos]; field_simp [hpn.ne']
    calc 2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹
        ≤ 2 * ((2 * (s : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) *
            (δ n * ((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (1 / (ℓ : ℝ)))) := by
          rw [hinv]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)
      _ = C₀ * δ n * (n : ℝ) ^ (1 / (ℓ : ℝ)) := by
          dsimp [C₀]; field_simp [(by positivity : (n : ℝ) ^ (r - 1) ≠ 0)]
  refine htail.trans ?_; rw [mul_sum, mul_sum]; refine sum_le_sum fun a ha ↦ ?_
  have hpow_n : ((n : ℝ) ^ (1 / (ℓ : ℝ))) ^ a ≤ (n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
    simpa using Real.rpow_le_rpow_of_exponent_le hn1_r (show (1 / (ℓ : ℝ)) * (a : ℝ) ≤ 1 by
      rw [one_div_mul_eq_div]; exact div_le_one_of_le₀
        (by exact_mod_cast (mem_Icc.mp ha).2) (by positivity))
  calc (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
        (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a
      ≤ (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) * ((C₀ * δ n) ^ a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hbase_le a).trans
          (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow_n (by positivity)))
          (by positivity)
    _ = 2 * (ℓ : ℝ) * (s : ℝ) * (C₀ * δ n) ^ a := by field_simp [hn_pos.ne']

/-- Little-o formulation of `sec8_lower_bound`, discharging `0 < (p n : ℝ)` automatically. -/
theorem sec8_lower_bound_isLittleO {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ))) :
    HoldsAAS (r := r) p (fun _ H ↦ ℓ ≤ maxOrderedLoosePathLength H) := by
  have hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ) := by
    filter_upwards [hp_low.bound one_pos, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hA_pos : 0 < 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ)) := by positivity
    rw [one_mul, Real.norm_of_nonneg hA_pos.le, Real.norm_of_nonneg (p n).2.1] at hn
    exact hA_pos.trans_le hn
  exact sec8_lower_bound hr hℓ (isMuchLess_of_isLittleO hp_low) hp_pos

/-- Sharp constant-length threshold: `maxOrderedLoosePathLength H = ℓ` a.a.s. -/
theorem sec8_threshold {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {p : ℕ → I}
    (hp_low : IsMuchLess (fun n ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ)))
      (fun n ↦ (p n : ℝ)))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ))
    (hp_high : IsMuchLess (fun n ↦ (p n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1)))) :
    HoldsAAS (r := r) p (fun _ H ↦ maxOrderedLoosePathLength H = ℓ) :=
  ((sec8_lower_bound hr hℓ hp_low hp_pos).and (sec8_upper_bound hr hℓ hp_high)).mono
    fun _ _ ⟨h1, h2⟩ ↦ le_antisymm h2 h1

/-- Little-o formulation of `sec8_threshold`. -/
theorem sec8_threshold_isLittleO {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_high : IsMuchLess (fun n ↦ (p n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ((ℓ : ℝ) + 1)))) :
    HoldsAAS (r := r) p (fun _ H ↦ maxOrderedLoosePathLength H = ℓ) :=
  ((sec8_lower_bound_isLittleO hr hℓ hp_low).and (sec8_upper_bound hr hℓ hp_high)).mono
    fun _ _ ⟨h1, h2⟩ ↦ le_antisymm h2 h1

/-- Witness that `IsMuchLess _ (fun _ ↦ (0 : ℝ))` holds vacuously via `div_zero`, whereas
`HoldsAAS` fails for `p = 0`, explaining why `sec8_lower_bound` requires `hp_pos` or
`=o[atTop]`. -/
theorem sec8_lower_bound_zero_counterexample {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) :
    IsMuchLess (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ)))
        (fun _ ↦ ((0 : I) : ℝ)) ∧
      ¬ HoldsAAS (r := r) (fun _ ↦ (0 : I)) (fun _ H ↦ ℓ ≤ maxOrderedLoosePathLength H) := by
  refine ⟨by simp [isMuchLess_iff], fun hAAS ↦ ?_⟩
  have hzero : (fun n : ℕ ↦ (hypergraphMeasure r (Fin n) (0 : I)).real
      {ω | ℓ ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)}) = fun _ ↦ 0 := by
    ext n; have hle := hypergraphMeasure_real_le_maxOrderedLoosePathLength (V := Fin n) (0 : I)
      (by omega : 2 ≤ r) (by omega : 1 ≤ ℓ)
    simp only [Set.Icc.coe_zero, zero_pow (by omega : ℓ ≠ 0), mul_zero] at hle
    exact le_antisymm hle measureReal_nonneg
  rw [holdsAAS_iff, hzero] at hAAS
  exact one_ne_zero (tendsto_nhds_unique hAAS tendsto_const_nhds)

/-! ### Section 8.3: Method of moments and Poisson convergence -/

private lemma measurableSet_edgeConfig {r : ℕ} {V : Type*} [Finite V]
    (S : Set (EdgeConfig r V)) : MeasurableSet S := by
  rw [show (MeasurableSpace.pi : MeasurableSpace (EdgeConfig r V)) = ⊤ from
    measurableSpace_pi_bool_eq_top]; trivial

private def allDisjoint {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin k → Finset α) : Bool :=
  decide (∀ i j : Fin k, i ≠ j → f i ∩ f j = ∅)

private lemma allDisjoint_eq_true_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (f : Fin k → Finset α) :
    allDisjoint f = true ↔ Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  simp only [allDisjoint, decide_eq_true_eq, Pairwise, Finset.disjoint_iff_inter_eq_empty]

private lemma allDisjoint_eq_false_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (f : Fin k → Finset α) :
    allDisjoint f = false ↔ ¬ Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  rw [Bool.eq_false_iff, not_iff_not, allDisjoint_eq_true_iff]

private def finCastLEOrderEmb {a b : ℕ} (h : a ≤ b) : Fin a ↪o Fin b := ⟨Fin.castLEEmb h, Iff.rfl⟩

private lemma biUnion_map_emb {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ι) (h : ι → Finset α) (emb : α ↪ β) :
    s.biUnion (fun j ↦ (h j).map emb) = (s.biUnion h).map emb := by
  ext x; simp only [mem_biUnion, Finset.mem_map]
  exact ⟨fun ⟨j, hj, y, hy, hxy⟩ ↦ ⟨y, ⟨j, hj, hy⟩, hxy⟩,
    fun ⟨y, ⟨j, hj, hy⟩, hxy⟩ ↦ ⟨j, hj, y, hy, hxy⟩⟩

private lemma vertexPathEdge_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (femb : α ↪o β) {r ℓ : ℕ} {S : Finset α} (hS : #S = ℓ * (r - 1) + 1) (t : Fin ℓ) :
    vertexPathEdge r ℓ (S.map femb.toEmbedding) (by simp [hS]) t =
      (vertexPathEdge r ℓ S hS t).map femb.toEmbedding := by
  have hemb : (S.map femb.toEmbedding).orderEmbOfFin (by simp [hS]) =
      (S.orderEmbOfFin hS).trans femb := (Finset.orderEmbOfFin_unique' (by simp [hS]) fun x ↦
    Finset.mem_map.mpr ⟨S.orderEmbOfFin hS x, orderEmbOfFin_mem S hS x, rfl⟩).symm
  ext y; simp only [mem_vertexPathEdge_iff, Finset.mem_map, hemb, RelEmbedding.trans_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩

private lemma card_biUnion_pathEdgeSet_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (femb : α ↪o β) {r ℓ k : ℕ} (hr : 2 ≤ r) {h : Fin k → Finset α}
    (hh : ∀ j, #(h j) = ℓ * (r - 1) + 1) :
    #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ ((h j).map femb.toEmbedding))) =
      #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (h j))) := by
  have hmap : ∀ j, pathEdgeSet r ℓ ((h j).map femb.toEmbedding) =
      (pathEdgeSet r ℓ (h j)).image (Finset.map femb.toEmbedding) := fun j ↦ by
    rw [pathEdgeSet_eq_image hr (by simp [hh j]), pathEdgeSet_eq_image hr (hh j), image_image]
    exact image_congr fun t _ ↦ vertexPathEdge_map femb (hh j) t
  have hbi : univ.biUnion (fun j ↦ pathEdgeSet r ℓ ((h j).map femb.toEmbedding)) =
      (univ.biUnion (fun j ↦ pathEdgeSet r ℓ (h j))).image (Finset.map femb.toEmbedding) := by
    simp_rw [hmap]; ext e; simp only [mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨j, e', he', he⟩ ↦ ⟨e', ⟨j, he'⟩, he⟩, fun ⟨e', ⟨j, he'⟩, he⟩ ↦ ⟨j, e', he', he⟩⟩
  rw [hbi]; exact card_image_of_injective _ (Finset.map_injective femb.toEmbedding)

private lemma exists_mem_vertexPathEdge_of_mem {V : Type*} [LinearOrder V]
    {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {S : Finset V} (hS : #S = ℓ * (r - 1) + 1)
    {x : V} (hx : x ∈ S) : ∃ t : Fin ℓ, x ∈ vertexPathEdge r ℓ S hS t := by
  rw [← foldr_union_vertexPathEdges hS hr hℓ, vertexPathEdges_of_pos hS hr] at hx
  have hfold : ∀ L : List (Fin ℓ), x ∈ (L.map (vertexPathEdge r ℓ S hS)).foldr (· ∪ ·) ∅ →
      ∃ t ∈ L, x ∈ vertexPathEdge r ℓ S hS t := fun L ↦ by
    induction L with | nil => simp | cons t _ ih =>
      simp only [List.map_cons, List.foldr_cons, mem_union]
      exact fun h ↦ h.elim (fun h1 ↦ ⟨t, List.mem_cons_self, h1⟩)
        fun h2 ↦ let ⟨t', ht', hxt'⟩ := ih h2; ⟨t', List.mem_cons_of_mem t ht', hxt'⟩
  rcases hfold (List.finRange ℓ) hx with ⟨t, _, hxt⟩; exact ⟨t, hxt⟩

private lemma card_biUnion_pathEdgeSet_of_pairwise_disjoint {V : Type*} [LinearOrder V]
    {r ℓ k : ℕ} (hr : 2 ≤ r) {f : Fin k → Finset V} (hf_card : ∀ j, #(f j) = ℓ * (r - 1) + 1)
    (hdisj : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (f j))) = k * ℓ := by
  rw [card_biUnion]
  · simp_rw [card_pathEdgeSet (hf_card _) hr, sum_const, card_fin, smul_eq_mul]
  · intro j₁ _ j₂ _ hne; refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases card_pos.mp (by rw [card_mem_pathEdgeSet he₁]; omega : 0 < #e) with ⟨x, hx⟩
    exact disjoint_left.mp (hdisj hne)
      (subset_of_mem_pathEdgeSet he₁ hx) (subset_of_mem_pathEdgeSet he₂ hx)

private lemma card_pairwiseDisjoint_tuples {n s : ℕ} (hs : 1 ≤ s) :
    ∀ (k : ℕ) (U : Finset (Fin n)),
      #(((Fintype.piFinset fun _ : Fin k ↦ U.powersetCard s).filter Function.Injective).filter
          (fun f ↦ allDisjoint f = true)) = ∏ j : Fin k, (#U - j.1 * s).choose s
  | 0, U => by
    have hsub : Subsingleton (Fin 0 → Finset (Fin n)) := ⟨fun _ _ ↦ funext fun j ↦ j.elim0⟩
    rw [Fin.prod_univ_zero, card_eq_one]
    exact ⟨Fin.elim0, eq_singleton_iff_unique_mem.mpr ⟨by
      simp only [mem_filter, Fintype.mem_piFinset, allDisjoint_eq_true_iff]
      exact ⟨⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩, fun j ↦ j.elim0⟩,
      fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  | k + 1, U => by
    let S_all := ((Fintype.piFinset fun _ : Fin (k + 1) ↦ U.powersetCard s).filter
      Function.Injective).filter (fun f ↦ allDisjoint f = true)
    have hfib : ∀ S₀ ∈ U.powersetCard s, #{f ∈ S_all | f 0 = S₀} =
        #(((Fintype.piFinset fun _ : Fin k ↦ (U \ S₀).powersetCard s).filter
          Function.Injective).filter (fun g ↦ allDisjoint g = true)) := fun S₀ hS₀ ↦ by
      refine card_bij (fun f _ ↦ Fin.tail f) (fun f hf ↦ ?_)
        (fun f₁ hf₁ f₂ hf₂ heq ↦ funext (Fin.cases ((mem_filter.mp hf₁).2.trans
          (mem_filter.mp hf₂).2.symm) (fun i ↦ congrFun heq i))) (fun g hg ↦ ?_)
      · simp only [S_all, mem_filter, Fintype.mem_piFinset, allDisjoint_eq_true_iff] at hf
        rcases hf with ⟨⟨⟨hf_mem, hf_inj⟩, hf_disj⟩, hf0⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
          fun i₁ i₂ hi ↦ Fin.succ_injective _ (hf_inj hi)⟩,
          (allDisjoint_eq_true_iff _).mpr fun i₁ i₂ hi ↦
            hf_disj (fun h ↦ hi (Fin.succ_injective _ h))⟩
        have hmi := mem_powersetCard.mp (hf_mem i.succ)
        have hdi : Disjoint S₀ (f i.succ) := by
          rw [← hf0]; exact hf_disj (Fin.succ_ne_zero i).symm
        exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hmi.1, hdi.symm⟩, hmi.2⟩
      · simp only [mem_filter, Fintype.mem_piFinset, allDisjoint_eq_true_iff] at hg
        rcases hg with ⟨⟨hg_mem, _⟩, hg_disj⟩
        let g' : Fin (k + 1) → Finset (Fin n) := Fin.cons S₀ g
        have hdisj_cons : Pairwise (fun i j ↦ Disjoint (g' i) (g' j)) := fun j₁ j₂ hne ↦ by
          rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨i₁, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨i₂, rfl⟩
          · exact absurd rfl hne
          · exact (subset_sdiff.mp (mem_powersetCard.mp (hg_mem i₂)).1).2.symm
          · exact (subset_sdiff.mp (mem_powersetCard.mp (hg_mem i₁)).1).2
          · exact hg_disj (fun h ↦ hne (congrArg Fin.succ h))
        refine ⟨g', mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (Fin.cases hS₀ fun i ↦ mem_powersetCard.mpr
            ⟨(mem_powersetCard.mp (hg_mem i)).1.trans sdiff_subset,
              (mem_powersetCard.mp (hg_mem i)).2⟩), ?_⟩,
          (allDisjoint_eq_true_iff g').mpr hdisj_cons⟩, rfl⟩, by ext i; simp [g']⟩
        intro j₁ j₂ heq; by_contra hne
        have hd : Disjoint (g' j₁) (g' j₂) := hdisj_cons hne; rw [heq] at hd
        have hc : #(g' j₂) = s := Fin.cases (mem_powersetCard.mp hS₀).2
          (fun i ↦ (mem_powersetCard.mp (hg_mem i)).2) j₂
        simp [disjoint_self.mp hd] at hc; omega
    rw [Finset.card_eq_sum_card_fiberwise fun f hf ↦
        Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hf).1).1 0,
      sum_congr rfl fun S₀ hS₀ ↦ by
        rw [hfib S₀ hS₀, card_pairwiseDisjoint_tuples hs k (U \ S₀),
          card_sdiff_of_subset (mem_powersetCard.mp hS₀).1, (mem_powersetCard.mp hS₀).2],
      sum_const, card_powersetCard, smul_eq_mul, Fin.prod_univ_succ]
    simp only [Fin.val_zero, zero_mul, Nat.sub_zero, Fin.val_succ]
    exact congrArg _ (prod_congr rfl fun i _ ↦ by
      rw [Nat.sub_sub, add_comm s (i.1 * s), ← Nat.succ_mul])

private lemma exists_min_overlap_index {V : Type*} {k : ℕ}
    {g : Fin k → Finset V} (hg_ov : ¬ Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    ∃ j : Fin k, (∃ i : Fin k, i < j ∧ ¬ Disjoint (g i) (g j)) ∧
      (∀ i₁ < j, ∀ i₂ < j, i₁ ≠ i₂ → Disjoint (g i₁) (g i₂)) := by
  classical
  let S := (univ : Finset (Fin k)).filter (fun j ↦ ∃ i : Fin k, i < j ∧ ¬ Disjoint (g i) (g j))
  have hSne : S.Nonempty := by
    by_contra h
    simp only [S, not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem, mem_filter, mem_univ,
      true_and, not_exists, not_and, not_not] at h
    exact hg_ov fun i₁ i₂ hne ↦ (lt_or_gt_of_ne hne).elim (h i₂ i₁) fun hgt ↦ (h i₁ i₂ hgt).symm
  set j := S.min' hSne
  refine ⟨j, (mem_filter.mp (min'_mem S hSne)).2, fun i₁ hi₁ i₂ hi₂ hne ↦ ?_⟩
  by_contra hnd; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (min'_le S i₂ (mem_filter.mpr ⟨mem_univ _, i₁, hlt, hnd⟩)) hi₂
  · exact not_lt_of_ge
      (min'_le S i₁ (mem_filter.mpr ⟨mem_univ _, i₂, hgt, fun hd ↦ hnd hd.symm⟩)) hi₁

private lemma card_biUnion_sub_card_edges_le {V : Type*} [LinearOrder V]
    {r ℓ k : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {g : Fin k → Finset V}
    (hg_inj : Function.Injective g) (hg_card : ∀ j, #(g j) = ℓ * (r - 1) + 1)
    (hg_ov : ¬ Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    (#(univ.biUnion g) : ℝ) -
        (#(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (g j))) : ℝ) *
          ((r : ℝ) - 1 + 1 / (ℓ : ℝ)) ≤ -1 / (ℓ : ℝ) := by
  let s := ℓ * (r - 1) + 1
  let α : ℝ := (r : ℝ) - 1 + 1 / (ℓ : ℝ)
  let Vp : ℕ → Finset V := fun m ↦ (univ.filter (fun i : Fin k ↦ i.1 < m)).biUnion g
  let Ep : ℕ → Finset (Finset V) :=
    fun m ↦ (univ.filter (fun i : Fin k ↦ i.1 < m)).biUnion (fun i ↦ pathEdgeSet r ℓ (g i))
  let Φ : ℕ → ℝ := fun m ↦ (#(Vp m) : ℝ) - (#(Ep m) : ℝ) * α
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hα_mul : (ℓ : ℝ) * α = (s : ℝ) := by
    dsimp [α, s]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    field_simp [hℓ_pos.ne']
  have hfilt_succ : ∀ j : Fin k, (univ.filter (fun i : Fin k ↦ i.1 < j.1 + 1)) =
      insert j (univ.filter (fun i : Fin k ↦ i.1 < j.1)) := fun j ↦ by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
    exact ⟨fun hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim Or.inr (fun h ↦ Or.inl (Fin.ext h)),
      fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self _) Nat.lt_succ_of_lt⟩
  have hstep_eq : ∀ j : Fin k, Φ (j.1 + 1) - Φ j.1 =
      (#(pathEdgeSet r ℓ (g j) ∩ Ep j.1) : ℝ) * α - (#(g j ∩ Vp j.1) : ℝ) := fun j ↦ by
    have hv := card_union_add_card_inter (Vp j.1) (g j)
    have he := card_union_add_card_inter (Ep j.1) (pathEdgeSet r ℓ (g j))
    rw [show Vp j.1 ∪ g j = Vp (j.1 + 1) by
      simp only [Vp, hfilt_succ j, biUnion_insert, union_comm], hg_card j, inter_comm] at hv
    rw [show Ep j.1 ∪ pathEdgeSet r ℓ (g j) = Ep (j.1 + 1) by
      simp only [Ep, hfilt_succ j, biUnion_insert, union_comm],
      card_pathEdgeSet (hg_card j) hr, inter_comm] at he
    have hvr : (#(Vp (j.1 + 1)) : ℝ) + (#(g j ∩ Vp j.1) : ℝ) = (#(Vp j.1) : ℝ) + (s : ℝ) := by
      exact_mod_cast hv
    have her : (#(Ep (j.1 + 1)) : ℝ) + (#(pathEdgeSet r ℓ (g j) ∩ Ep j.1) : ℝ) =
        (#(Ep j.1) : ℝ) + (ℓ : ℝ) := by exact_mod_cast he
    dsimp only [Φ]; linear_combination hvr - α * her - hα_mul
  have hstep_bounds : ∀ j : Fin k, Φ (j.1 + 1) - Φ j.1 ≤ 0 ∧
      (#(pathEdgeSet r ℓ (g j) ∩ Ep j.1) < ℓ → 1 ≤ #(g j ∩ Vp j.1) →
        Φ (j.1 + 1) - Φ j.1 ≤ -1 / (ℓ : ℝ)) := fun j ↦ by
    set J := pathEdgeSet r ℓ (g j) ∩ Ep j.1; set a := #J; set v_old := #(g j ∩ Vp j.1)
    have haℓ : a ≤ ℓ :=
      (card_le_card inter_subset_left).trans_eq (card_pathEdgeSet (hg_card j) hr)
    rw [hstep_eq j, show #(pathEdgeSet r ℓ (g j) ∩ Ep j.1) = a from rfl,
      show #(g j ∩ Vp j.1) = v_old from rfl]
    by_cases ha0 : a = 0
    · refine ⟨by rw [ha0]; simp, fun _ hv ↦ ?_⟩
      have hv1 : (1 : ℝ) ≤ (v_old : ℝ) := by exact_mod_cast hv
      have h1ℓ : (1 : ℝ) / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hℓ) hℓ_pos.le
      rw [ha0, Nat.cast_zero, zero_mul, zero_sub, neg_div]; linarith
    · by_cases ha_top : a = ℓ
      · refine ⟨?_, fun hlt _ ↦ absurd ha_top hlt.ne⟩
        have hsub_E : pathEdgeSet r ℓ (g j) ⊆ Ep j.1 :=
          (eq_of_subset_of_card_le inter_subset_left
            (by rw [card_pathEdgeSet (hg_card j) hr]; exact ha_top.ge)).symm.trans_subset
            inter_subset_right
        have hsub_V : g j ⊆ Vp j.1 := fun x hx ↦ by
          rcases exists_mem_vertexPathEdge_of_mem hr hℓ (hg_card j) hx with ⟨t, hxt⟩
          rcases mem_biUnion.mp (hsub_E (by
            rw [pathEdgeSet_eq_image hr (hg_card j)]; exact mem_image_of_mem _ (mem_univ t)))
            with ⟨i, hi, hei⟩
          exact mem_biUnion.mpr ⟨i, hi, subset_of_mem_pathEdgeSet hei hxt⟩
        rw [ha_top, show v_old = s by dsimp only [v_old]; rw [inter_eq_left.mpr hsub_V,
          hg_card j], hα_mul, sub_self]
      · have hbi_sub : J.biUnion id ⊆ g j ∩ Vp j.1 := biUnion_subset.mpr fun e he ↦
          subset_inter (subset_of_mem_pathEdgeSet (inter_subset_left he)) (by
            rcases mem_biUnion.mp (inter_subset_right he) with ⟨i, hi, hei⟩
            exact subset_trans (subset_of_mem_pathEdgeSet hei) (subset_biUnion_of_mem g hi))
        have hpre_card : #(pathEdgePreimage r ℓ (g j) (hg_card j) J) = a :=
          card_pathEdgePreimage hr (hg_card j) inter_subset_left
        have hadj := pathAdjCount_le_pred (card_pos.mp (hpre_card.symm ▸ Nat.pos_of_ne_zero ha0))
        rw [hpre_card] at hadj
        have hv_ge : a * (r - 1) + 1 ≤ v_old := by
          have hc := card_le_card hbi_sub
          rw [card_biUnion_id_eq_mul_sub hr (hg_card j) inter_subset_left] at hc
          have := Nat.le_mul_of_pos_right a (by omega : 0 < r)
          rw [Nat.mul_sub_left_distrib, mul_one]
          exact (by omega : a * r - a + 1 ≤ a * r - (a - 1)).trans
            (hc.trans' (Nat.sub_le_sub_left hadj (a * r)))
        have hbound : (a : ℝ) * α - (v_old : ℝ) ≤ -1 / (ℓ : ℝ) := by
          have hv_r : (a : ℝ) * ((r : ℝ) - 1) + 1 ≤ (v_old : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] using
              (Nat.cast_le (α := ℝ).mpr hv_ge)
          have hα_exp : (a : ℝ) * α = (a : ℝ) * ((r : ℝ) - 1) + (a : ℝ) / (ℓ : ℝ) := by
            dsimp [α]; ring
          have ha_r : (a : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast lt_of_le_of_ne haℓ ha_top
          have h_step : (a : ℝ) / (ℓ : ℝ) ≤ 1 - 1 / (ℓ : ℝ) := by
            rw [le_sub_iff_add_le, ← add_div]; exact div_le_one_of_le₀ (by linarith) hℓ_pos.le
          rw [neg_div]; linarith
        exact ⟨hbound.trans (by rw [neg_div, neg_nonpos]; positivity), fun _ _ ↦ hbound⟩
  obtain ⟨j₀, ⟨i₀, hi₀_lt, hi₀_ov⟩, hdisj_below⟩ := exists_min_overlap_index hg_ov
  have hv_pos : 1 ≤ #(g j₀ ∩ Vp j₀.1) := by
    rcases not_disjoint_iff.mp hi₀_ov with ⟨x, hxi, hxj⟩
    exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxj, mem_biUnion.mpr
      ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀_lt⟩, hxi⟩⟩⟩
  have ha_lt : #(pathEdgeSet r ℓ (g j₀) ∩ Ep j₀.1) < ℓ := by
    by_contra hge; let e₀ := vertexPathEdge r ℓ (g j₀) (hg_card j₀)
    have hsub_E : pathEdgeSet r ℓ (g j₀) ⊆ Ep j₀.1 :=
      (eq_of_subset_of_card_le inter_subset_left
        (by rw [card_pathEdgeSet (hg_card j₀) hr]; exact not_lt.mp hge)).symm.trans_subset
        inter_subset_right
    have he_mem : ∀ t : Fin ℓ, ∃ i : Fin k, i < j₀ ∧ e₀ t ⊆ g i := fun t ↦ by
      rcases mem_biUnion.mp (hsub_E (by
        rw [pathEdgeSet_eq_image hr (hg_card j₀)]; exact mem_image_of_mem _ (mem_univ t)))
        with ⟨i, hi, hei⟩
      exact ⟨i, (mem_filter.mp hi).2, subset_of_mem_pathEdgeSet hei⟩
    obtain ⟨i_base, hi_base_lt, hi_base_sub⟩ := he_mem ⟨0, hℓ⟩
    have h_all : ∀ m (hm : m < ℓ), e₀ ⟨m, hm⟩ ⊆ g i_base := fun m ↦ by
      induction m with | zero => exact fun _ ↦ hi_base_sub | succ m ih =>
        intro hm; have hm' : m < ℓ := Nat.lt_of_succ_lt hm
        obtain ⟨i_next, hi_next_lt, hi_next_sub⟩ := he_mem ⟨m + 1, hm⟩
        have hshare : (e₀ ⟨m, hm'⟩).max' (vertexPathEdge_nonempty _ _ _ _ (by omega) _) =
            (e₀ ⟨m + 1, hm⟩).min' (vertexPathEdge_nonempty _ _ _ _ (by omega) _) := by
          rw [vertexPathEdge_max' r ℓ _ _ (by omega), vertexPathEdge_min' r ℓ _ _ (by omega)]
        exact (by_contra fun hne ↦
          disjoint_left.mp (hdisj_below i_base hi_base_lt i_next hi_next_lt hne)
            (ih hm' (max'_mem _ _)) (hi_next_sub (hshare ▸ min'_mem _ _)) :
          i_base = i_next) ▸ hi_next_sub
    have hsub_gj : g j₀ ⊆ g i_base := fun x hx ↦
      let ⟨t, hxt⟩ := exists_mem_vertexPathEdge_of_mem hr hℓ (hg_card j₀) hx
      h_all t.1 t.2 hxt
    exact absurd (hg_inj (eq_of_subset_of_card_le hsub_gj
      (by rw [hg_card j₀, hg_card i_base]))) (ne_of_gt hi_base_lt)
  rw [show (#(univ.biUnion g) : ℝ) -
        (#(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (g j))) : ℝ) * α = Φ k by
      have hfk : (univ.filter fun i : Fin k ↦ i.1 < k) = univ := by ext i; simp
      simp only [Φ, Vp, Ep, hfk],
    show Φ k = ∑ m ∈ range k, (Φ (m + 1) - Φ m) by
      rw [Finset.sum_range_sub Φ k, show Φ 0 = 0 by simp [Φ, Vp, Ep], sub_zero],
    ← Finset.add_sum_erase _ _ (mem_range.mpr j₀.2)]
  have hrest_le : ∑ m ∈ (range k).erase j₀.1, (Φ (m + 1) - Φ m) ≤ 0 :=
    sum_nonpos fun m hm ↦ (hstep_bounds ⟨m, mem_range.mp (mem_of_mem_erase hm)⟩).1
  linarith [(hstep_bounds j₀).2 ha_lt hv_pos]

private lemma tendsto_choose_sub_div_pow (a s : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - a).choose s : ℝ) / (n : ℝ) ^ s) atTop (𝓝 (1 / (s ! : ℝ))) := by
  have hprod : Tendsto (fun n : ℕ ↦ ∏ t ∈ range s, (1 - ((a + t : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    rw [show (1 : ℝ) = ∏ _t ∈ range s, (1 : ℝ) by simp]
    exact tendsto_finsetProd (range s) fun t _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop ((a + t : ℕ) : ℝ))
  have heq : ∀ᶠ n in atTop, ((n - a).choose s : ℝ) / (n : ℝ) ^ s =
      (s ! : ℝ)⁻¹ * ∏ t ∈ range s, (1 - ((a + t : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max (a + s) 1)] with n hn
    have hna : a + s ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    have hdesc : ((n - a).choose s : ℝ) * (s ! : ℝ) =
        ∏ t ∈ range s, ((n : ℝ) - ((a + t : ℕ) : ℝ)) := by
      have h1 : ((s ! * (n - a).choose s : ℕ) : ℝ) = (((n - a).descFactorial s : ℕ) : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n - a) s).symm
      rw [Nat.cast_mul, mul_comm] at h1
      rw [h1, ← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range]
      exact prod_congr rfl fun t _ ↦ by rw [Nat.cast_sub (by omega : a ≤ n), Nat.cast_add]; ring
    have hprod_eq : (∏ t ∈ range s, ((n : ℝ) - ((a + t : ℕ) : ℝ))) / (n : ℝ) ^ s =
        ∏ t ∈ range s, (1 - ((a + t : ℕ) : ℝ) / (n : ℝ)) := by
      rw [show (n : ℝ) ^ s = ∏ _t ∈ range s, (n : ℝ) by simp, ← prod_div_distrib]
      exact prod_congr rfl fun t _ ↦ by field_simp [hn_pos.ne']
    rw [← hprod_eq, ← hdesc]; field_simp [(by positivity : (0 : ℝ) < (s ! : ℝ)).ne']
  simpa [one_div] using (hprod.const_mul (s ! : ℝ)⁻¹).congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_disjoint_part {r ℓ k : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {c : ℝ}
    {p : ℕ → I}
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) = c / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) :
    let s := ℓ * (r - 1) + 1
    Tendsto (fun n : ℕ ↦
        (∏ j : Fin k, ((n - j.1 * s).choose s : ℝ)) * (p n : ℝ) ^ (k * ℓ))
      atTop (𝓝 ((c ^ ℓ / (s ! : ℝ)) ^ k)) := by
  intro s
  have hp_pow : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s * (p n : ℝ) ^ ℓ = c ^ ℓ := by
    filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hrpow := rpow_threshold_pow_eq (by omega : 1 ≤ r) hℓ hn1
    dsimp only [s]; rw [hpn, div_pow, hrpow, mul_div_cancel₀ _ (pow_ne_zero s hn_pos.ne')]
  have hfactor : ∀ j : Fin k, Tendsto
      (fun n : ℕ ↦ ((n - j.1 * s).choose s : ℝ) * (p n : ℝ) ^ ℓ)
      atTop (𝓝 (c ^ ℓ / (s ! : ℝ))) := fun j ↦ by
    have hlim := (tendsto_choose_sub_div_pow (j.1 * s) s).mul
      (tendsto_const_nhds.congr' (hp_pow.mono fun _ h ↦ h.symm))
    rw [one_div_mul_eq_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    field_simp [hn_pos.ne']
  simpa only [prod_mul_distrib, prod_const, card_fin, ← pow_mul, mul_comm ℓ k] using
    tendsto_finsetProd univ fun j _ ↦ hfactor j

private noncomputable def compressTuple {n k s : ℕ} (f : Fin k → Finset (Fin n)) :
    Fin k → Finset (Fin (k * s)) :=
  let U := univ.biUnion f
  if hU : #U ≤ k * s then
    let ψ : Fin #U ↪o Fin n := U.orderEmbOfFin rfl
    fun j ↦ ((f j).preimage ψ ψ.injective.injOn).map (finCastLEOrderEmb hU).toEmbedding
  else fun _ ↦ ∅

private lemma compressTuple_eq_map {n k s : ℕ} {f : Fin k → Finset (Fin n)}
    (hU : #(univ.biUnion f) ≤ k * s) :
    compressTuple (s := s) f = fun j ↦
      ((f j).preimage ((univ.biUnion f).orderEmbOfFin rfl)
        ((univ.biUnion f).orderEmbOfFin rfl).injective.injOn).map
        (finCastLEOrderEmb hU).toEmbedding := by
  dsimp only [compressTuple]; split_ifs; rfl

private lemma compressTuple_preimage_map {n k : ℕ} {f : Fin k → Finset (Fin n)} (j : Fin k) :
    let U := univ.biUnion f; let ψ : Fin #U ↪o Fin n := U.orderEmbOfFin rfl
    ((f j).preimage ψ ψ.injective.injOn).map ψ.toEmbedding = f j := by
  intro U ψ; ext x; simp only [Finset.mem_map, mem_preimage, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ?_⟩
  have hxU : x ∈ U := mem_biUnion.mpr ⟨j, mem_univ _, hx⟩
  rw [← image_orderEmbOfFin_univ U rfl] at hxU
  rcases mem_image.mp hxU with ⟨y, _, hy⟩; exact ⟨y, hy.symm ▸ hx, hy⟩

private lemma eq_of_biUnion_eq_compressTuple_eq {n k s : ℕ} {f₁ f₂ : Fin k → Finset (Fin n)}
    (hU₁ : #(univ.biUnion f₁) ≤ k * s) (hU : univ.biUnion f₁ = univ.biUnion f₂)
    (hc : compressTuple (s := s) f₁ = compressTuple (s := s) f₂) : f₁ = f₂ := by
  have hrec : ∀ (f : Fin k → Finset (Fin n)) (U : Finset (Fin n)) (hUf : univ.biUnion f = U)
      (hUle : #U ≤ k * s) (j : Fin k),
      f j = ((compressTuple (s := s) f j).preimage (finCastLEOrderEmb hUle)
        (finCastLEOrderEmb hUle).injective.injOn).map (U.orderEmbOfFin rfl).toEmbedding := by
    intro f U rfl hUle j
    have hpre : ∀ (t : Finset (Fin #(univ.biUnion f))),
        (t.map (finCastLEOrderEmb hUle).toEmbedding).preimage (finCastLEOrderEmb hUle)
          (finCastLEOrderEmb hUle).injective.injOn = t := fun t ↦ by ext y; simp
    rw [compressTuple_eq_map hUle, hpre, compressTuple_preimage_map (f := f) j]
  ext j x; rw [hrec f₁ _ rfl hU₁ j, hrec f₂ _ hU.symm hU₁ j, hc]

private lemma tendsto_overlap_part {r ℓ k : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {c : ℝ} (hc : 0 < c)
    {p : ℕ → I}
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) = c / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) :
    let s := ℓ * (r - 1) + 1
    Tendsto (fun n : ℕ ↦
        ∑ f ∈ (((Fintype.piFinset fun _ : Fin k ↦
            (univ : Finset (Fin n)).powersetCard s).filter Function.Injective).filter
            (fun f ↦ allDisjoint f = false)),
          (p n : ℝ) ^ #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (f j))))
      atTop (𝓝 0) := by
  intro s
  let Pat : Finset (Fin k → Finset (Fin (k * s))) :=
    ((Fintype.piFinset fun _ : Fin k ↦
      (univ : Finset (Fin (k * s))).powersetCard s).filter Function.Injective).filter
      (fun g ↦ allDisjoint g = false)
  let patV : (Fin k → Finset (Fin (k * s))) → ℕ := fun g ↦ #(univ.biUnion g)
  let patE : (Fin k → Finset (Fin (k * s))) → ℕ :=
    fun g ↦ #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (g j)))
  let M : ℝ := ∑ g ∈ Pat, c ^ patE g
  have hlim_neg : Tendsto (fun n : ℕ ↦ M * (n : ℝ) ^ (-1 / (ℓ : ℝ))) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (y := 1 / (ℓ : ℝ)) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [neg_div] using hpow.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_neg
    (Eventually.of_forall fun _ ↦ sum_nonneg fun _ _ ↦ pow_nonneg (p _).2.1 _) ?_
  filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let T := (univ : Finset (Fin n)).powersetCard s
  let S_ov := ((Fintype.piFinset fun _ : Fin k ↦ T).filter Function.Injective).filter
    (fun f ↦ allDisjoint f = false)
  have hU_card_le : ∀ f ∈ S_ov, #(univ.biUnion f) ≤ k * s := fun f hf ↦
    card_biUnion_le.trans_eq (by
      simp_rw [fun j ↦ (mem_powersetCard.mp (Fintype.mem_piFinset.mp
        (mem_filter.mp (mem_filter.mp hf).1).1 j)).2, sum_const, card_fin, smul_eq_mul])
  have hmaps : (S_ov : Set (Fin k → Finset (Fin n))).MapsTo (compressTuple (s := s)) Pat := by
    intro f hf; have hU_le := hU_card_le f hf
    simp only [mem_coe, S_ov, mem_filter, Fintype.mem_piFinset] at hf
    rcases hf with ⟨⟨hf_mem, hf_inj⟩, hf_ov⟩
    let ψ := (univ.biUnion f).orderEmbOfFin rfl; let ι := finCastLEOrderEmb hU_le
    rw [compressTuple_eq_map hU_le]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩, ?_⟩
    · have hc := congrArg Finset.card (compressTuple_preimage_map (f := f) j)
      rw [card_map] at hc; exact mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_map, hc, (mem_powersetCard.mp (hf_mem j)).2]⟩
    · intro j₁ j₂ heq
      have h1 := congrArg (Finset.map ψ.toEmbedding) (Finset.map_injective ι.toEmbedding heq)
      rw [compressTuple_preimage_map (f := f) j₁, compressTuple_preimage_map (f := f) j₂] at h1
      exact hf_inj h1
    · rw [allDisjoint_eq_false_iff] at hf_ov ⊢; intro hdisj; apply hf_ov; intro j₁ j₂ hne
      rw [← compressTuple_preimage_map (f := f) j₁, ← compressTuple_preimage_map (f := f) j₂]
      exact (Finset.disjoint_map ψ.toEmbedding).mpr
        ((Finset.disjoint_map ι.toEmbedding).mp (hdisj hne))
  rw [(Finset.sum_fiberwise_of_maps_to hmaps _).symm]
  dsimp only [M]; rw [sum_mul]; refine sum_le_sum fun g hg ↦ ?_
  simp only [Pat, mem_filter, Fintype.mem_piFinset, allDisjoint_eq_false_iff] at hg
  rcases hg with ⟨⟨hg_mem, hg_inj⟩, hg_ov⟩
  have hg_card : ∀ j, #(g j) = s := fun j ↦ (mem_powersetCard.mp (hg_mem j)).2
  have hfib_props : ∀ f ∈ S_ov.filter (fun f ↦ compressTuple (s := s) f = g),
      #(univ.biUnion f) = patV g ∧
        #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (f j))) = patE g := fun f hf ↦ by
    rcases mem_filter.mp hf with ⟨hf_ov', hfg⟩
    have hf_mem := Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hf_ov').1).1
    have hU_le := hU_card_le f hf_ov'
    let ψ := (univ.biUnion f).orderEmbOfFin rfl; let ι := finCastLEOrderEmb hU_le
    let h := fun j ↦ (f j).preimage ψ ψ.injective.injOn
    have hh_card : ∀ j, #(h j) = s := fun j ↦ by
      have hc := congrArg Finset.card (compressTuple_preimage_map (f := f) j)
      rw [card_map, (mem_powersetCard.mp (hf_mem j)).2] at hc; exact hc
    have hf_eq : f = fun j ↦ (h j).map ψ.toEmbedding :=
      funext fun j ↦ (compressTuple_preimage_map (f := f) j).symm
    have hg_eq : g = fun j ↦ (h j).map ι.toEmbedding :=
      funext fun j ↦ by rw [← hfg, compressTuple_eq_map hU_le]
    refine ⟨by dsimp only [patV]; rw [hf_eq, hg_eq, biUnion_map_emb, biUnion_map_emb, card_map,
        card_map], by dsimp only [patE]; rw [hf_eq, hg_eq,
        card_biUnion_pathEdgeSet_map ψ hr hh_card, card_biUnion_pathEdgeSet_map ι hr hh_card]⟩
  have hfib_card : #(S_ov.filter (fun f ↦ compressTuple (s := s) f = g)) ≤ n.choose (patV g) := by
    rw [show n.choose (patV g) = #((univ : Finset (Fin n)).powersetCard (patV g)) by simp]
    exact card_le_card_of_injOn (fun f ↦ univ.biUnion f)
      (fun f hf ↦ mem_powersetCard.mpr ⟨subset_univ _, (hfib_props f hf).1⟩)
      fun f₁ hf₁ f₂ hf₂ hU_eq ↦ eq_of_biUnion_eq_compressTuple_eq
        (hU_card_le f₁ (mem_filter.mp hf₁).1) hU_eq
        ((mem_filter.mp hf₁).2.trans (mem_filter.mp hf₂).2.symm)
  have hsum_val : ∑ f ∈ S_ov.filter (fun f ↦ compressTuple (s := s) f = g),
        (p n : ℝ) ^ #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (f j))) ≤
      (n : ℝ) ^ patV g * (p n : ℝ) ^ patE g := by
    rw [sum_congr rfl (fun f hf ↦ by rw [(hfib_props f hf).2]), sum_const, nsmul_eq_mul]
    have hcard_r : (#(S_ov.filter (fun f ↦ compressTuple (s := s) f = g)) : ℝ) ≤
        (n : ℝ) ^ patV g := by exact_mod_cast hfib_card.trans (Nat.choose_le_pow n (patV g))
    exact mul_le_mul_of_nonneg_right hcard_r (pow_nonneg (p n).2.1 _)
  refine hsum_val.trans ?_
  rw [show (n : ℝ) ^ patV g * (p n : ℝ) ^ patE g = c ^ patE g *
        (n : ℝ) ^ ((patV g : ℝ) - (patE g : ℝ) * ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) by
      rw [hpn, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) (patV g), Real.rpow_sub hn_pos, mul_comm (patE g : ℝ)]; ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1_r
    (card_biUnion_sub_card_edges_le hr hℓ hg_inj hg_card hg_ov)) (pow_nonneg hc.le _)

private lemma tendsto_factorialMoment_orderedLoosePathCount {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ)
    {c : ℝ} (hc : 0 < c) {p : ℕ → I}
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) = c / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ)))
    (k : ℕ) :
    let s := ℓ * (r - 1) + 1
    Tendsto (fun n : ℕ ↦ factorialMoment
        (fun ω ↦ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ)) k
        (hypergraphMeasure r (Fin n) (p n)))
      atTop (𝓝 ((c ^ ℓ / (s ! : ℝ)) ^ k)) := by
  classical
  intro s; cases k with
  | zero => simp only [factorialMoment_zero_right_prob, pow_zero]; exact tendsto_const_nhds
  | succ k =>
    have hfm : ∀ n : ℕ,
        factorialMoment (fun ω ↦ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ)) (k + 1)
          (hypergraphMeasure r (Fin n) (p n)) =
        (∏ j : Fin (k + 1), ((n - j.1 * s).choose s : ℝ)) * (p n : ℝ) ^ ((k + 1) * ℓ) +
          ∑ f ∈ (((Fintype.piFinset fun _ : Fin (k + 1) ↦
              (univ : Finset (Fin n)).powersetCard s).filter Function.Injective).filter
              (fun f ↦ allDisjoint f = false)),
            (p n : ℝ) ^ #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (f j))) := fun n ↦ by
      let T := (univ : Finset (Fin n)).powersetCard s
      let A : Finset (Fin n) → Set (EdgeConfig r (Fin n)) :=
        fun S ↦ {ω | IsVertexOrderedLoosePath (fromEdgeConfig ω) ℓ S}
      have hcount : ∀ ω : EdgeConfig r (Fin n),
          ((orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℕ) : ℝ) =
            ((∑ S ∈ T, (A S).indicator (1 : EdgeConfig r (Fin n) → ℕ) ω : ℕ) : ℝ) := fun ω ↦ by
        congr 1; rw [orderedLoosePathCount_def, card_eq_sum_ones, sum_filter]
        exact sum_congr rfl fun S _ ↦ by simp [A, Set.indicator_apply]
      simp_rw [hcount]
      rw [factorialMoment_sum_indicator_eq_inj T (fun S _ ↦ measurableSet_edgeConfig _) (k + 1)]
      let S_inj := (Fintype.piFinset fun _ : Fin (k + 1) ↦ T).filter Function.Injective
      let S_disj := S_inj.filter (fun f ↦ allDisjoint f = true)
      let S_ov := S_inj.filter (fun f ↦ allDisjoint f = false)
      have hpart : S_inj = S_disj ∪ S_ov := by
        ext f; simp only [S_disj, S_ov, mem_union, mem_filter]; cases allDisjoint f <;> simp
      have hterm : ∀ f ∈ S_inj,
          (hypergraphMeasure r (Fin n) (p n)).real (⋂ j : Fin (k + 1), A (f j)) =
            (p n : ℝ) ^ #(univ.biUnion (fun j ↦ pathEdgeSet r ℓ (f j))) := fun f hf ↦ by
        have hf_card : ∀ j, #(f j) = s := fun j ↦
          (mem_powersetCard.mp (Fintype.mem_piFinset.mp (mem_filter.mp hf).1 j)).2
        have hset : (⋂ j : Fin (k + 1), A (f j)) =
            {ω | univ.biUnion (fun j ↦ pathEdgeSet r ℓ (f j)) ⊆ (fromEdgeConfig ω).edges} := by
          ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, A, isVertexOrderedLoosePath_iff,
            Finset.subset_iff, mem_biUnion, mem_univ, true_and, mem_pathEdgeSet_iff]
          exact ⟨fun h _ ⟨j, he⟩ ↦ (h j).2 _ he, fun h j ↦ ⟨hf_card j, fun _ he ↦ h ⟨j, he⟩⟩⟩
        rw [hset, hypergraphMeasure_real_edges_subset (p n) fun _ he ↦
          let ⟨_, _, hej⟩ := mem_biUnion.mp he; card_mem_pathEdgeSet hej]
      rw [sum_congr rfl hterm, hpart,
        sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all)]
      refine congrArg₂ (· + ·) ?_ rfl
      have hdisj_sum : ∀ f ∈ S_disj, (p n : ℝ) ^ #(univ.biUnion fun j ↦ pathEdgeSet r ℓ (f j)) =
          (p n : ℝ) ^ ((k + 1) * ℓ) := fun f hf ↦
        congrArg _ (card_biUnion_pathEdgeSet_of_pairwise_disjoint hr
          (fun j ↦ (mem_powersetCard.mp (Fintype.mem_piFinset.mp
            (mem_filter.mp (mem_filter.mp hf).1).1 j)).2)
          ((allDisjoint_eq_true_iff f).mp (mem_filter.mp hf).2))
      rw [sum_congr rfl hdisj_sum, sum_const, nsmul_eq_mul]
      exact congrArg (· * (p n : ℝ) ^ ((k + 1) * ℓ)) (by
        simpa using congrArg ((↑) : ℕ → ℝ)
          (card_pairwiseDisjoint_tuples (n := n) (s := s) (by omega : 1 ≤ s) (k + 1) univ))
    refine Tendsto.congr' (Eventually.of_forall fun n ↦ (hfm n).symm) ?_
    simpa only [add_zero] using (tendsto_disjoint_part hr hℓ hp (k := k + 1)).add
      (tendsto_overlap_part hr hℓ hc hp (k := k + 1))

/-- **Section 8.3 Poisson convergence**: for `3 ≤ r`, `2 ≤ ℓ`, `0 < c`, and
`p n = c / n ^ (r - 1 + 1 / ℓ)` eventually, the count `orderedLoosePathCount ℓ` converges in
distribution to `poissonMeasure (c ^ ℓ / (ℓ * (r - 1) + 1)!)`. -/
theorem sec8_poisson_convergence {r ℓ : ℕ} (hr : 3 ≤ r) (hℓ : 2 ≤ ℓ) {c : ℝ} (hc : 0 < c)
    {p : ℕ → I}
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) = c / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / (ℓ : ℝ))) :
    MeasureTheory.TendstoInDistribution
      (fun n (ω : EdgeConfig r (Fin n)) ↦ orderedLoosePathCount ℓ (fromEdgeConfig ω))
      Filter.atTop id (fun n ↦ hypergraphMeasure r (Fin n) (p n))
      (ProbabilityTheory.poissonMeasure
        (NNReal.mk (c ^ ℓ / ((ℓ * (r - 1) + 1).factorial : ℝ)) (by positivity))) :=
  ProbabilityTheory.tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment
    (fun _ ↦ (measurable_orderedLoosePathCount ℓ).aemeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (fun k ↦ tendsto_factorialMoment_orderedLoosePathCount (by omega : 2 ≤ r)
      (by omega : 1 ≤ ℓ) hc hp k)

end Papers.arxiv_2504_12196
