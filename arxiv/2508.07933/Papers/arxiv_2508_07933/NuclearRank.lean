module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya Rudra, Maria Anastasia Jivulescu,
   "Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm",
   arXiv:2508.07933, https://arxiv.org/abs/2508.07933. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2508_07933.QuantumSeparability
public import Papers.arxiv_2508_07933.SchattenMatrix
public import Papers.arxiv_2508_07933.TensorNorms

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Data.Finset.Basic

/-!
# Nuclear Rank, Best Nuclear-Rank Approximation, Symmetric Tensors, and NRCPD Objectives

This module formalizes Section 3 (`S:Alg`) of Aaditya Rudra and Maria Anastasia Jivulescu,
*"Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm"*
(`arXiv:2508.07933`), including:

* General norm-induced nuclear rank (`prop:nuclear-rank`, `main.tex:340-342`, [FL14]): closedness
  of sublevel sets, sequential convergence property, lower semicontinuity, and a counterexample
  (`not_upperSemicontinuous_normNuclearRank_real`) documenting the source paper's "upper" vs.
  "lower" semi-continuity terminology slip.
* Compactness of the extreme points of the real projective unit ball and **Corollary 6**
  (`corollary:nuclear-rank`, `main.tex:344-351`): existence of a best nuclear rank-`r`
  approximation in any norm (and in particular the Frobenius norm).
* Symmetric tensors and symmetric tensor decomposition (`eq:symmetric-tensor-decomposition`,
  `main.tex:396-401`, [CGLM08]) via the polarization identity.
* The ARCPD, NRCPD, SNRCPD, and NRCPDMD objective functions (`eq:ARCPD-initialisation`,
  `eq:ARCPD-objective-fn`, `eq:NRCPD-objective-fn`, `eq:SNRCPD-objective-fn`, `eq:NRCPDMD-def`,
  `eq:NRCPDMD-objective-fn`) and their variational norm bounds and exact attainment.

## Main definitions

* `Papers.arxiv_2508_07933.normUnitBall`, `normExtremePoints`, `HasNuclearDecomp`,
  `normNuclearRank`: nuclear decompositions and nuclear rank relative to an arbitrary real norm.
* `Papers.arxiv_2508_07933.realProjectiveNorm`: the projective tensor norm on
  `EuclideanSpace ℝ (∀ i, Fin (d i))`.
* `Papers.arxiv_2508_07933.IsSymmetricTensor`: permutation invariance of a cubical tensor.
* `Papers.arxiv_2508_07933.arcpdReconstruct`, `arcpdObjective`, `nrcpdObjective`,
  `snrcpdReconstruct`, `snrcpdObjective`, `nrcpdmdReconstruct`, `nrcpdmdObjective`.

## Main results

* `isClosed_normNuclearRank_le`, `normNuclearRank_le_of_tendsto`,
  `lowerSemicontinuous_normNuclearRank` (**Proposition 5**, `prop:nuclear-rank`).
* `not_upperSemicontinuous_normNuclearRank_real`: counterexample disproving literal upper
  semicontinuity of `normNuclearRank` on `(ℝ, |·|)`.
* `isCompact_extremePoints_realProjectiveUnitBall`, `exists_best_nuclearRank_approx`,
  `exists_best_nuclearRank_approx_frobenius` (**Corollary 6**, `corollary:nuclear-rank`).
* `exists_symmetric_decomp_weighted`, `exists_symmetric_decomp_complex`
  (`eq:symmetric-tensor-decomposition`).
* `projectiveNorm_le_sum_norm_arcpd`, `exists_nrcpd_exact_attainment`,
  `schattenOneProjectiveNorm_le_sum_norm_nrcpdmd`, `exists_nrcpdmd_exact_attainment`.
-/

public section

open scoped TensorProduct InnerProductSpace Topology
open Filter Module Set

namespace Papers.arxiv_2508_07933

section NormHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Triangle inequality for finite sums under a real seminorm. -/
private theorem real_seminorm_sum_le {α : Type*} (q : Seminorm ℝ V) (s : Finset α) (f : α → V) :
    q (∑ a ∈ s, f a) ≤ ∑ a ∈ s, q (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hadd := map_add_le_add q (f a) (∑ x ∈ s, f x)
    linarith

/-- Every seminorm on a finite-dimensional real normed space is Lipschitz (hence continuous). -/
private theorem exists_le_mul_norm_of_seminorm (q : Seminorm ℝ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V, q x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ V
  let coord : Fin (finrank ℝ V) → V →L[ℝ] ℝ :=
    fun i ↦ (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖coord i‖ * q (b i),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg q _), fun x ↦ ?_⟩
  have hx : x = ∑ i, coord i x • b i := by
    simp [coord]
  conv_lhs => rw [hx]
  refine (real_seminorm_sum_le q Finset.univ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_smul_eq_mul, mul_assoc, mul_comm (q (b i)) ‖x‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((coord i).le_opNorm x) (apply_nonneg q _)

/-- Every seminorm on a finite-dimensional real normed space is continuous. -/
theorem continuous_of_seminorm (q : Seminorm ℝ V) : Continuous q := by
  obtain ⟨C, hC0, hC⟩ := exists_le_mul_norm_of_seminorm q
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : q y - q x ≤ q (y - x) := by
    have htri := map_add_le_add q (y - x) x
    rw [sub_add_cancel] at htri
    linarith
  have h2 : q x - q y ≤ q (y - x) := by
    have htri := map_add_le_add q (x - y) y
    rw [sub_add_cancel, ← neg_sub y x, map_neg_eq_map] at htri
    linarith
  have hbound : q (y - x) < ε := by
    have hle := hC (y - x)
    rw [← dist_eq_norm] at hle
    have hlt : C * dist y x < (C + 1) * (ε / (C + 1)) := by
      calc C * dist y x ≤ (C + 1) * dist y x :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    rw [mul_div_cancel₀ _ (by linarith : C + 1 ≠ 0)] at hlt
    linarith
  constructor <;> linarith

/-- Every definite seminorm on a finite-dimensional real normed space is coercive
(`c * ‖x‖ ≤ q x`). -/
theorem exists_pos_mul_norm_le_of_seminorm {q : Seminorm ℝ V} (hq : ∀ x, q x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖ ≤ q x := by
  by_cases hsub : Subsingleton V
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero, map_zero]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let u₀ : V := (‖v₀‖⁻¹ : ℝ) • v₀
    have hu₀ : u₀ ∈ Metric.sphere (0 : V) 1 := by
      simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    have hS_comp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    obtain ⟨u, huS, humin⟩ :=
      hS_comp.exists_isMinOn ⟨u₀, hu₀⟩ (continuous_of_seminorm q).continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa using huS
    have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_norm
    have hqu_pos : 0 < q u := lt_of_le_of_ne (apply_nonneg q u) (Ne.symm (mt (hq u) hu_ne))
    refine ⟨q u, hqu_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : V := (‖x‖⁻¹ : ℝ) • x
      have hyS : y ∈ Metric.sphere (0 : V) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hle : q u ≤ q y := humin hyS
      have hqy : q y = ‖x‖⁻¹ * q x := by
        simp [y, map_smul_eq_mul]
      rw [hqy] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hx_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hx_pos.ne', one_mul] at hmul

end NormHelpers

private theorem tendsto_finset_sum_nhds {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter β} (s : Finset α) {f : α → β → M} {a : α → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun b ↦ ∑ i ∈ s, f i b) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section NuclearRankGeneral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The closed unit ball `B_ν = {x ∈ V | ν(x) ≤ 1}` of a real seminorm `ν`. -/
@[expose] def normUnitBall (ν : Seminorm ℝ V) : Set V :=
  { x : V | ν x ≤ 1 }

/-- The set `ℰ = ext(B_ν)` of extreme points of the unit ball of `ν`. -/
@[expose] def normExtremePoints (ν : Seminorm ℝ V) : Set V :=
  (normUnitBall ν).extremePoints ℝ

/-- A vector `x` admits a **nuclear decomposition** of length `r` with respect to `ν` if
`x = ∑_{k=1}^r w_k e_k` with `w_k ≥ 0`, `e_k ∈ ext(B_ν)`, and `∑_{k=1}^r w_k = ν(x)`
(`prop:nuclear-rank`, `main.tex:338-342`, [FL14]). -/
@[expose] def HasNuclearDecomp (ν : Seminorm ℝ V) (x : V) (r : ℕ) : Prop :=
  ∃ (w : Fin r → ℝ) (e : Fin r → V),
    (∀ k, 0 ≤ w k) ∧ (∀ k, e k ∈ normExtremePoints ν) ∧
    (∑ k : Fin r, w k • e k = x) ∧ (∑ k : Fin r, w k = ν x)

/-- The **nuclear rank** `rank_ν(x)` of `x ∈ V` relative to `ν` (`prop:nuclear-rank`,
`main.tex:338-342`, [FL14]). -/
noncomputable def normNuclearRank (ν : Seminorm ℝ V) (x : V) : ℕ :=
  sInf { r : ℕ | HasNuclearDecomp ν x r }

/-- The unit ball of a real seminorm is convex. -/
theorem convex_normUnitBall (ν : Seminorm ℝ V) : Convex ℝ (normUnitBall ν) := by
  intro x hx y hy a b ha hb hab
  change ν (a • x + b • y) ≤ 1
  calc ν (a • x + b • y) ≤ ν (a • x) + ν (b • y) := map_add_le_add ν _ _
    _ = a * ν x + b * ν y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- The zero vector has nuclear decomposition of length `0` and hence nuclear rank `0`. -/
@[simp]
theorem normNuclearRank_zero (ν : Seminorm ℝ V) : normNuclearRank ν 0 = 0 := by
  have h0 : HasNuclearDecomp ν 0 0 :=
    ⟨Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp, by simp⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

variable [FiniteDimensional ℝ V]

/-- For a definite norm `ν` on a finite-dimensional real vector space, the unit ball `B_ν` is
compact. -/
theorem isCompact_normUnitBall {ν : Seminorm ℝ V} (hν : ∀ x, ν x = 0 → x = 0) :
    IsCompact (normUnitBall ν) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_seminorm hν
  have hclosed : IsClosed (normUnitBall ν) :=
    isClosed_Iic.preimage (continuous_of_seminorm ν)
  have hsub : normUnitBall ν ⊆ Metric.closedBall (0 : V) (c⁻¹) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : c * ‖x‖ ≤ 1 := (hc x).trans hx
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, mul_one] at h2
  exact (isCompact_closedBall (0 : V) c⁻¹).of_isClosed_subset hclosed hsub

/-- If `ℰ = ext(B_ν)` is compact, then `B_ν = conv(ℰ)`. -/
theorem normUnitBall_eq_convexHull_extremePoints {ν : Seminorm ℝ V}
    (hν : ∀ x, ν x = 0 → x = 0) (hE : IsCompact (normExtremePoints ν)) :
    normUnitBall ν = convexHull ℝ (normExtremePoints ν) := by
  have hkm : closure (convexHull ℝ (normExtremePoints ν)) = normUnitBall ν :=
    closure_convexHull_extremePoints (isCompact_normUnitBall hν) (convex_normUnitBall ν)
  have hcl : closure (convexHull ℝ (normExtremePoints ν)) =
      convexHull ℝ (normExtremePoints ν) :=
    hE.convexHull.isClosed.closure_eq
  rw [← hkm, hcl]

/-- Under compactness of `ext(B_ν)`, every vector `x ∈ V` admits a finite nuclear decomposition. -/
theorem exists_hasNuclearDecomp_of_isCompact_extremePoints {ν : Seminorm ℝ V}
    (hν : ∀ x, ν x = 0 → x = 0) (hE : IsCompact (normExtremePoints ν)) (x : V) :
    ∃ r, HasNuclearDecomp ν x r := by
  classical
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp, by simp⟩
  have hpos : 0 < ν x := lt_of_le_of_ne (apply_nonneg ν x) (Ne.symm (mt (hν x) hx))
  have hmem : ((ν x)⁻¹ : ℝ) • x ∈ normUnitBall ν := by
    change ν (((ν x)⁻¹ : ℝ) • x) ≤ 1
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  rw [normUnitBall_eq_convexHull_extremePoints hν hE] at hmem
  obtain ⟨ι', _, z, a, hzE, _, ha_pos, ha_sum, hz_eq⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  let e := Fintype.equivFin ι'
  refine ⟨Fintype.card ι', fun k ↦ ν x * a (e.symm k), fun k ↦ z (e.symm k),
    fun k ↦ mul_nonneg hpos.le (ha_pos _).le,
    fun k ↦ hzE (Set.mem_range_self _), ?_, ?_⟩
  · have hsum : ∑ k : Fin (Fintype.card ι'), (ν x * a (e.symm k)) • z (e.symm k) =
        ν x • ∑ i : ι', a i • z i := by
      rw [Finset.smul_sum]
      refine (Fintype.sum_equiv e.symm _ (fun i ↦ (ν x * a i) • z i) fun _ ↦ rfl).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ mul_smul (ν x) (a i) (z i)
    rw [hsum, hz_eq, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · rw [← Finset.mul_sum, (Fintype.sum_equiv e.symm _ a fun _ ↦ rfl).trans ha_sum, mul_one]

/-- Padding a nuclear decomposition of length `r₁` to any `r₂ ≥ r₁`. -/
private theorem HasNuclearDecomp.mono {ν : Seminorm ℝ V} (hν : ∀ x, ν x = 0 → x = 0)
    {x : V} {r₁ r₂ : ℕ} (h : HasNuclearDecomp ν x r₁) (hle : r₁ ≤ r₂) :
    HasNuclearDecomp ν x r₂ := by
  have hne : (normExtremePoints ν).Nonempty :=
    (isCompact_normUnitBall hν).extremePoints_nonempty ⟨0, by simp [normUnitBall]⟩
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨w, e, hw, he, hsum, hwsum⟩ := h
  refine ⟨fun k ↦ if hk : k.1 < r₁ then w ⟨k.1, hk⟩ else 0,
    fun k ↦ if hk : k.1 < r₁ then e ⟨k.1, hk⟩ else e₀,
    fun k ↦ by
      dsimp only
      split_ifs with hk
      · exact hw _
      · exact le_rfl,
    fun k ↦ by
      dsimp only
      split_ifs with hk
      · exact he _
      · exact he₀, ?_, ?_⟩
  · let f : Fin r₂ → V := fun k ↦
      (if hk : k.1 < r₁ then w ⟨k.1, hk⟩ else 0) • (if hk : k.1 < r₁ then e ⟨k.1, hk⟩ else e₀)
    have hsplit : ∑ k : Fin r₂, f k = ∑ k : Fin r₁, w k • e k := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hle)))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [f, k.2]
      · intro k _ hk
        have hge : ¬ k.1 < r₁ := by
          intro hlt
          apply hk
          rw [Finset.mem_map]
          exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [f, hge]
    exact hsplit.trans hsum
  · let g : Fin r₂ → ℝ := fun k ↦ if hk : k.1 < r₁ then w ⟨k.1, hk⟩ else 0
    have hsplit : ∑ k : Fin r₂, g k = ∑ k : Fin r₁, w k := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hle)))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [g, k.2]
      · intro k _ hk
        have hge : ¬ k.1 < r₁ := by
          intro hlt
          apply hk
          rw [Finset.mem_map]
          exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [g, hge]
    exact hsplit.trans hwsum

/-- Characterization `rank_ν(x) ≤ r ↔ HasNuclearDecomp ν x r` when `ext(B_ν)` is compact. -/
theorem normNuclearRank_le_iff {ν : Seminorm ℝ V} (hν : ∀ x, ν x = 0 → x = 0)
    (hE : IsCompact (normExtremePoints ν)) {x : V} {r : ℕ} :
    normNuclearRank ν x ≤ r ↔ HasNuclearDecomp ν x r := by
  constructor
  · intro hle
    have hne : { r : ℕ | HasNuclearDecomp ν x r }.Nonempty :=
      exists_hasNuclearDecomp_of_isCompact_extremePoints hν hE x
    have hmem : HasNuclearDecomp ν x (normNuclearRank ν x) := Nat.sInf_mem hne
    exact hmem.mono hν hle
  · intro h
    exact Nat.sInf_le h

/-- **Proposition 5 (`prop:nuclear-rank`, `main.tex:340-342`, [FL14]) — Closed sublevel sets**:
if `ℰ = ext(B_ν)` is compact, then `{x ∈ V | rank_ν(x) ≤ r}` is closed for every `r ∈ ℕ`. -/
theorem isClosed_normNuclearRank_le {ν : Seminorm ℝ V} (hν : ∀ x, ν x = 0 → x = 0)
    (hE : IsCompact (normExtremePoints ν)) (r : ℕ) :
    IsClosed { x : V | normNuclearRank ν x ≤ r } := by
  refine IsSeqClosed.isClosed fun seq x₀ hseq htend ↦ ?_
  have hdec : ∀ m, HasNuclearDecomp ν (seq m) r := fun m ↦
    (normNuclearRank_le_iff hν hE).mp (hseq m)
  choose w e hw he hsum hwsum using hdec
  have hν_tend : Tendsto (fun m ↦ ν (seq m)) atTop (𝓝 (ν x₀)) :=
    ((continuous_of_seminorm ν).tendsto x₀).comp htend
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ m, ν (seq m) ≤ M := by
    obtain ⟨B, hB⟩ := (hν_tend.isBoundedUnder_le)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hB
    let M₀ : ℝ := max B (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ fun m ↦ ν (seq m))
    refine ⟨max M₀ 0, fun m ↦ ?_⟩
    by_cases hm : m < N + 1
    · exact le_trans (Finset.le_sup' (fun j ↦ ν (seq j)) (Finset.mem_range.mpr hm))
        ((le_max_right _ _).trans (le_max_left _ _))
    · exact le_trans (hN m (by omega)) ((le_max_left _ _).trans (le_max_left _ _))
  let K : Set ((Fin r → ℝ) × (Fin r → V)) :=
    (Set.univ.pi fun _ : Fin r ↦ Set.Icc (0 : ℝ) M) ×ˢ
      (Set.univ.pi fun _ : Fin r ↦ normExtremePoints ν)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ hE)
  have hmemK : ∀ m, (w m, e m) ∈ K := fun m ↦ by
    refine ⟨fun k _ ↦ ⟨hw m k, ?_⟩, fun k _ ↦ he m k⟩
    calc w m k ≤ ∑ j : Fin r, w m j :=
          Finset.single_le_sum (fun j _ ↦ hw m j) (Finset.mem_univ k)
      _ = ν (seq m) := hwsum m
      _ ≤ M := hM m
  obtain ⟨⟨w₀, e₀⟩, ⟨hw₀K, he₀K⟩, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hmemK
  have hw_tend : ∀ k : Fin r, Tendsto (fun n ↦ w (φ n) k) atTop (𝓝 (w₀ k)) := fun k ↦
    ((continuous_apply k).comp continuous_fst).continuousAt.tendsto.comp hφ_tend
  have he_tend : ∀ k : Fin r, Tendsto (fun n ↦ e (φ n) k) atTop (𝓝 (e₀ k)) := fun k ↦
    ((continuous_apply k).comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hsum_tend : Tendsto (fun n ↦ ∑ k : Fin r, w (φ n) k • e (φ n) k) atTop
      (𝓝 (∑ k : Fin r, w₀ k • e₀ k)) :=
    tendsto_finset_sum_nhds Finset.univ fun k _ ↦ (hw_tend k).smul (he_tend k)
  have hseq_sub : Tendsto (fun n ↦ seq (φ n)) atTop (𝓝 x₀) :=
    htend.comp hφ_mono.tendsto_atTop
  have hsum_eq : ∑ k : Fin r, w₀ k • e₀ k = x₀ := by
    have hsum_tend' : Tendsto (fun n ↦ seq (φ n)) atTop (𝓝 (∑ k : Fin r, w₀ k • e₀ k)) := by
      simpa only [hsum] using hsum_tend
    exact tendsto_nhds_unique hsum_tend' hseq_sub
  have hwsum_tend : Tendsto (fun n ↦ ∑ k : Fin r, w (φ n) k) atTop (𝓝 (∑ k : Fin r, w₀ k)) :=
    tendsto_finset_sum_nhds Finset.univ fun k _ ↦ hw_tend k
  have hν_sub : Tendsto (fun n ↦ ν (seq (φ n))) atTop (𝓝 (ν x₀)) :=
    hν_tend.comp hφ_mono.tendsto_atTop
  have hwsum_eq : ∑ k : Fin r, w₀ k = ν x₀ := by
    have hwsum_tend' : Tendsto (fun n ↦ ν (seq (φ n))) atTop (𝓝 (∑ k : Fin r, w₀ k)) := by
      simpa only [hwsum] using hwsum_tend
    exact tendsto_nhds_unique hwsum_tend' hν_sub
  exact (normNuclearRank_le_iff hν hE).mpr
    ⟨w₀, e₀, fun k ↦ (hw₀K k (mem_univ k)).1, fun k ↦ he₀K k (mem_univ k), hsum_eq, hwsum_eq⟩

/-- **Proposition 5 (`prop:nuclear-rank`, `main.tex:340-342`, [FL14]) — Sequential statement**:
if `(x_m)` converges to `x` with `rank_ν(x_m) ≤ r` for all `m`, then `rank_ν(x) ≤ r`. -/
theorem normNuclearRank_le_of_tendsto {ν : Seminorm ℝ V} (hν : ∀ x, ν x = 0 → x = 0)
    (hE : IsCompact (normExtremePoints ν)) {x : ℕ → V} {x₀ : V} {r : ℕ}
    (htend : Tendsto x atTop (𝓝 x₀)) (hr : ∀ m, normNuclearRank ν (x m) ≤ r) :
    normNuclearRank ν x₀ ≤ r :=
  (isClosed_normNuclearRank_le hν hE r).mem_of_tendsto htend (Eventually.of_forall hr)

/-- **Proposition 5 (`prop:nuclear-rank`, `main.tex:340-342`, [FL14]) — Lower semicontinuity**:
the closed-sublevel-set property proved above is equivalent to **lower** semicontinuity of
`x ↦ (rank_ν(x) : ℝ)` (see `not_upperSemicontinuous_normNuclearRank_real` for the source paper's
"upper" terminology slip). -/
theorem lowerSemicontinuous_normNuclearRank {ν : Seminorm ℝ V} (hν : ∀ x, ν x = 0 → x = 0)
    (hE : IsCompact (normExtremePoints ν)) :
    LowerSemicontinuous (fun x : V ↦ (normNuclearRank ν x : ℝ)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y < 0
  · have hemp : (fun x : V ↦ (normNuclearRank ν x : ℝ)) ⁻¹' Iic y = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hy.trans_le (Nat.cast_nonneg _)
    rw [hemp]
    exact isClosed_empty
  · push Not at hy
    have heq : (fun x : V ↦ (normNuclearRank ν x : ℝ)) ⁻¹' Iic y =
        { x : V | normNuclearRank ν x ≤ ⌊y⌋₊ } := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      exact (Nat.le_floor_iff hy).symm
    rw [heq]
    exact isClosed_normNuclearRank_le hν hE ⌊y⌋₊

/-- **Source note witness (`prop:nuclear-rank`, `main.tex:340-342`)**:
on `V = ℝ` with `ν = |·|`, the extreme points of `B_ν = [-1, 1]` are `{-1, 1}` (compact), yet
`x ↦ (rank_ν(x) : ℝ)` is **not** upper semicontinuous (it is `0` at `x = 0` and `1` for every
`x ≠ 0`), confirming that "upper semi-continuous" in `main.tex:341` is a terminology slip for
lower semi-continuous. -/
theorem not_upperSemicontinuous_normNuclearRank_real :
    IsCompact (normExtremePoints (normSeminorm ℝ ℝ)) ∧
    ¬ UpperSemicontinuous (fun x : ℝ ↦ (normNuclearRank (normSeminorm ℝ ℝ) x : ℝ)) := by
  have hball : normUnitBall (normSeminorm ℝ ℝ) = Icc (-1 : ℝ) 1 := by
    ext x
    simp [normUnitBall, abs_le]
  have hext_eq : normExtremePoints (normSeminorm ℝ ℝ) = ({-1, 1} : Set ℝ) := by
    ext x
    simp only [normExtremePoints, hball, mem_extremePoints_iff_left, mem_Icc, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hext⟩
      by_contra hne
      push Not at hne
      have hlt1 : -1 < x := lt_of_le_of_ne h1 (Ne.symm hne.1)
      have hlt2 : x < 1 := lt_of_le_of_ne h2 hne.2
      have hseg : x ∈ openSegment ℝ (-1 : ℝ) 1 := by
        refine ⟨(1 - x) / 2, (1 + x) / 2, by linarith, by linarith, by ring, ?_⟩
        simp only [smul_eq_mul]; ring
      have heq := hext (-1) ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ hseg
      exact hne.1 heq.symm
    · rintro (rfl | rfl)
      · refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
        rintro x₁ ⟨hx₁, _⟩ x₂ ⟨hx₂, _⟩ ⟨a, b, ha, hb, hab, heq⟩
        simp only [smul_eq_mul] at heq
        nlinarith
      · refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
        rintro x₁ ⟨_, hx₁⟩ x₂ ⟨_, hx₂⟩ ⟨a, b, ha, hb, hab, heq⟩
        simp only [smul_eq_mul] at heq
        nlinarith
  have hcomp : IsCompact (normExtremePoints (normSeminorm ℝ ℝ)) := by
    rw [hext_eq]
    exact (Set.toFinite _).isCompact
  refine ⟨hcomp, fun hupper ↦ ?_⟩
  have h0 : (normNuclearRank (normSeminorm ℝ ℝ) 0 : ℝ) < (1 / 2 : ℝ) := by
    simp
  have hev := hupper 0 (1 / 2 : ℝ) h0
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball_lt⟩ := hev
  let z : ℝ := δ / 2
  have hz_pos : 0 < z := half_pos hδ
  have hz_dist : dist z 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    dsimp only [z]
    linarith
  have hrank_lt : (normNuclearRank (normSeminorm ℝ ℝ) z : ℝ) < 1 / 2 := hball_lt hz_dist
  have hrank_ge : 1 ≤ normNuclearRank (normSeminorm ℝ ℝ) z := by
    have hdec : HasNuclearDecomp (normSeminorm ℝ ℝ) z 1 := by
      refine ⟨fun _ ↦ z, fun _ ↦ 1, fun _ ↦ hz_pos.le, fun _ ↦ ?_, by simp, ?_⟩
      · rw [hext_eq]; exact Or.inr rfl
      · simp [abs_of_pos hz_pos]
    have hne0 : normNuclearRank (normSeminorm ℝ ℝ) z ≠ 0 := by
      intro hr0
      have h0dec : HasNuclearDecomp (normSeminorm ℝ ℝ) z 0 := by
        rw [← hr0]
        exact Nat.sInf_mem (s := { r : ℕ | HasNuclearDecomp (normSeminorm ℝ ℝ) z r }) ⟨1, hdec⟩
      obtain ⟨_, _, _, _, hsum, _⟩ := h0dec
      simp at hsum
      linarith
    omega
  have hcast : (1 : ℝ) ≤ (normNuclearRank (normSeminorm ℝ ℝ) z : ℝ) := by exact_mod_cast hrank_ge
  linarith

end NuclearRankGeneral

section RealProjectiveApproximation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real projective tensor norm on `EuclideanSpace ℝ (∀ i, Fin (d i))`
(identifying `ℝ^{d₁ × ⋯ × d_m}` with `⨂[ℝ] i, ℓ₂^{d_i}`). -/
noncomputable def realProjectiveNorm (d : ι → ℕ) :
    Seminorm ℝ (EuclideanSpace ℝ (∀ i, Fin (d i))) :=
  projectiveNorm.comp (hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm.toLinearMap

omit [DecidableEq ι] in
/-- `realProjectiveNorm d` is definite. -/
theorem realProjectiveNorm_eq_zero_iff {d : ι → ℕ}
    {X : EuclideanSpace ℝ (∀ i, Fin (d i))} :
    realProjectiveNorm d X = 0 ↔ X = 0 := by
  change projectiveNorm ((hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm X) = 0 ↔ X = 0
  rw [projectiveNorm_eq_zero_iff]
  exact ⟨fun h ↦ (hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm.injective
    (by simpa using h), fun h ↦ by simp [h]⟩

/-- Every element of `normUnitBall (realProjectiveNorm d)` has Euclidean norm at most `1`. -/
theorem norm_le_one_of_mem_realProjectiveUnitBall {d : ι → ℕ}
    {X : EuclideanSpace ℝ (∀ i, Fin (d i))} (hX : X ∈ normUnitBall (realProjectiveNorm d)) :
    ‖X‖ ≤ 1 := by
  have h1 := hilbertNorm_le_projectiveNorm (𝕜 := ℝ) (fun i ↦ Fin (d i))
    ((hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm X)
  rw [LinearEquiv.apply_symm_apply] at h1
  exact h1.trans hX

/-- Compactness of the extreme points of the real projective unit ball in `ℝ^{d₁ × ⋯ × d_m}`
(`corollary:nuclear-rank`, `main.tex:344-351`). -/
theorem isCompact_extremePoints_realProjectiveUnitBall (d : ι → ℕ) :
    IsCompact (normExtremePoints (realProjectiveNorm d)) := by
  classical
  by_cases hzero : ∃ i, d i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have : IsEmpty (∀ i, Fin (d i)) := ⟨fun f ↦ Fin.elim0 (hi₀ ▸ f i₀)⟩
    have : Subsingleton (EuclideanSpace ℝ (∀ i, Fin (d i))) :=
      ⟨fun x y ↦ by ext f; exact IsEmpty.elim ‹_› f⟩
    exact (Set.toFinite _).isCompact
  push Not at hzero
  by_cases hemp : IsEmpty ι
  · let p₀ : ∀ i, Fin (d i) := fun i ↦ IsEmpty.elim hemp i
    have hnorm_eq : ∀ X : EuclideanSpace ℝ (∀ i, Fin (d i)), realProjectiveNorm d X = ‖X‖ := by
      intro X
      let e0 : ⨂[ℝ] i : ι, EuclideanSpace ℝ (Fin (d i)) := ⨂ₜ[ℝ] i, 0
      have he0 : hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) e0 =
          WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
        ext p
        simp [e0, Finset.univ_eq_empty]
      have hX_eq : X = (X.ofLp p₀) • hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) e0 := by
        ext p
        have hp : p = p₀ := funext fun i ↦ IsEmpty.elim hemp i
        subst hp
        simp [he0]
      have hsymm : (hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm X =
          (X.ofLp p₀) • e0 := by
        apply (hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).injective
        rw [LinearEquiv.apply_symm_apply, map_smul, ← hX_eq]
      change projectiveNorm ((hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm X) = ‖X‖
      rw [hsymm, map_smul_eq_mul, projectiveNorm_tprod, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one]
      have hX_norm : ‖X‖ = |X.ofLp p₀| := by
        conv_lhs => rw [hX_eq]
        rw [norm_smul, norm_hilbertTensorEquiv_tprod, Finset.univ_eq_empty,
          Finset.prod_empty, mul_one, Real.norm_eq_abs]
      rw [hX_norm, Real.norm_eq_abs]
    have hsub : normExtremePoints (realProjectiveNorm d) ⊆ Metric.sphere (0 : _) 1 := by
      intro X hX
      have hle : ‖X‖ ≤ 1 := norm_le_one_of_mem_realProjectiveUnitBall hX.1
      have hne : X ≠ 0 := by
        intro h0; subst h0
        let u : EuclideanSpace ℝ (∀ i, Fin (d i)) := WithLp.toLp 2 (fun _ ↦ 1)
        have hu1 : ‖u‖ = 1 := by
          have hsq : ‖u‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [u]
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
        have hu_mem : u ∈ normUnitBall (realProjectiveNorm d) := by
          change realProjectiveNorm d u ≤ 1; rw [hnorm_eq, hu1]
        have hnu_mem : -u ∈ normUnitBall (realProjectiveNorm d) := by
          change realProjectiveNorm d (-u) ≤ 1; rw [hnorm_eq, norm_neg, hu1]
        have hseg : (0 : EuclideanSpace ℝ (∀ i, Fin (d i))) ∈ openSegment ℝ u (-u) :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_neg]⟩
        have hu0 := hX.2 hu_mem hnu_mem hseg
        simp [hu0] at hu1
      have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hne
      have hge : 1 ≤ ‖X‖ := by
        by_contra hlt; push Not at hlt
        let y : EuclideanSpace ℝ (∀ i, Fin (d i)) := (‖X‖⁻¹ : ℝ) • X
        have hy_mem : y ∈ normUnitBall (realProjectiveNorm d) := by
          change realProjectiveNorm d y ≤ 1
          rw [hnorm_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']
        have h0_mem : (0 : EuclideanSpace ℝ (∀ i,
          Fin (d i))) ∈ normUnitBall (realProjectiveNorm d) :=
          by simp [normUnitBall]
        have hseg : X ∈ openSegment ℝ (0 : _) y := by
          refine ⟨1 - ‖X‖, ‖X‖, by linarith, hpos, by ring, ?_⟩
          simp [y, smul_smul, mul_inv_cancel₀ hpos.ne']
        exact hne (hX.2 h0_mem hy_mem hseg).symm
      rw [Metric.mem_sphere, dist_zero_right]
      exact le_antisymm hle hge
    have hclosed : IsClosed (normExtremePoints (realProjectiveNorm d)) := by
      have heq : normExtremePoints (realProjectiveNorm d) = Metric.sphere (0 : _) 1 := by
        refine Subset.antisymm hsub fun X hX ↦ ?_
        have hX1 : ‖X‖ = 1 := by simpa using hX
        refine ⟨by change realProjectiveNorm d X ≤ 1; rw [hnorm_eq, hX1], ?_⟩
        intro Y₁ hY₁ Y₂ hY₂ ⟨a, b, ha, hb, hab, hcomb⟩
        have h1 : ‖Y₁‖ ≤ 1 := norm_le_one_of_mem_realProjectiveUnitBall hY₁
        have h2 : ‖Y₂‖ ≤ 1 := norm_le_one_of_mem_realProjectiveUnitBall hY₂
        have hi1 : ⟪X, Y₁⟫_ℝ ≤ 1 :=
          (real_inner_le_norm X Y₁).trans (by rw [hX1, one_mul]; exact h1)
        have hi2 : ⟪X, Y₂⟫_ℝ ≤ 1 :=
          (real_inner_le_norm X Y₂).trans (by rw [hX1, one_mul]; exact h2)
        have hcomb_in : a * ⟪X, Y₁⟫_ℝ + b * ⟪X, Y₂⟫_ℝ = 1 := by
          have := congrArg (fun Z ↦ ⟪X, Z⟫_ℝ) hcomb
          simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hX1] using this
        have hi1_eq : ⟪X, Y₁⟫_ℝ = 1 := by nlinarith
        have hdiff : ‖X - Y₁‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, hX1, hi1_eq]
          nlinarith [norm_nonneg Y₁]
        have h0 : ‖X - Y₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hdiff (sq_nonneg _))
        exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
      rw [heq]
      exact Metric.isClosed_sphere
    exact (isCompact_sphere (0 : _) 1).of_isClosed_subset hclosed hsub
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    have : Nonempty ι := ⟨i₀⟩
    let S : Set (EuclideanSpace ℝ (∀ i, Fin (d i))) :=
      (fun v : ∀ i, EuclideanSpace ℝ (Fin (d i)) ↦
          hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, v i)) ''
        (Set.univ.pi fun i ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d i))) 1)
    have hcont : Continuous (fun v : ∀ i, EuclideanSpace ℝ (Fin (d i)) ↦
        hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, v i)) := by
      have hcomp : Continuous (fun v : ∀ i, EuclideanSpace ℝ (Fin (d i)) ↦
          (fun p : ∀ i, Fin (d i) ↦ ∏ i, (v i).ofLp (p i))) := by
        refine continuous_pi fun p ↦ ?_
        have hcoord : ∀ i, Continuous (fun v : ∀ j, EuclideanSpace ℝ (Fin (d j)) ↦
            (v i).ofLp (p i)) := fun i ↦
          (PiLp.continuous_apply 2 _ (p i)).comp (continuous_apply i)
        fun_prop
      have heq : (fun v : ∀ i, EuclideanSpace ℝ (Fin (d i)) ↦
            hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, v i)) =
          (WithLp.toLp 2) ∘ (fun v p ↦ ∏ i, (v i).ofLp (p i)) := by
        ext v p; simp
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp hcomp
    have hS_comp : IsCompact S :=
      (isCompact_univ_pi fun i ↦ isCompact_sphere 0 1).image hcont
    have hS_sub : S ⊆ normUnitBall (realProjectiveNorm d) := by
      rintro _ ⟨v, hv, rfl⟩
      change projectiveNorm ((hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm
        (hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, v i))) ≤ 1
      rw [LinearEquiv.symm_apply_apply, projectiveNorm_tprod]
      have h1 : ∀ i, ‖v i‖ = 1 := fun i ↦ by simpa using hv i (mem_univ i)
      simp [h1]
    have hball_eq : normUnitBall (realProjectiveNorm d) = convexHull ℝ S := by
      refine Subset.antisymm ?_ (convexHull_min hS_sub (convex_normUnitBall _))
      intro X hX
      let T := (hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).symm X
      have hT_le : projectiveNorm T ≤ 1 := hX
      obtain ⟨r, w, x, hw_pos, hw_sum, hx_unit, hT_eq⟩ :=
        exists_optimal_projective_decomp_nonempty T
      let u₀ : ∀ i, EuclideanSpace ℝ (Fin (d i)) :=
        fun i ↦ EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (hzero i)⟩ (1 : ℝ)
      have hu₀_unit : ∀ i, ‖u₀ i‖ = 1 := fun i ↦ by
        simp [u₀, PiLp.norm_single]
      let ePlus : EuclideanSpace ℝ (∀ i, Fin (d i)) :=
        hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, u₀ i)
      let eMinus : EuclideanSpace ℝ (∀ i, Fin (d i)) :=
        hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))
          (⨂ₜ[ℝ] i, Function.update u₀ i₀ (-u₀ i₀) i)
      have hePlus_S : ePlus ∈ S := ⟨u₀, fun i _ ↦ by simpa using hu₀_unit i, rfl⟩
      have heMinus_S : eMinus ∈ S := by
        refine ⟨Function.update u₀ i₀ (-u₀ i₀), fun i _ ↦ ?_, rfl⟩
        by_cases hi : i = i₀
        · subst hi; simp [hu₀_unit i]
        · simp [Function.update_of_ne hi, hu₀_unit i]
      have heMinus_eq : eMinus = -ePlus := by
        dsimp only [eMinus, ePlus]
        have ht : (⨂ₜ[ℝ] i, Function.update u₀ i₀ (-u₀ i₀) i) = -(⨂ₜ[ℝ] i, u₀ i) := by
          have hupd : (fun i ↦ Function.update u₀ i₀ (-u₀ i₀) i) =
              Function.update u₀ i₀ ((-1 : ℝ) • u₀ i₀) := by
            ext i; simp
          rw [hupd, (PiTensorProduct.tprod ℝ).map_update_smul, Function.update_eq_self]
          simp
        rw [ht, map_neg]
      let slack : ℝ := 1 - projectiveNorm T
      have hslack : 0 ≤ slack := sub_nonneg.mpr hT_le
      let W : Fin (r + 2) → ℝ := fun k ↦
        if hk : k.1 < r then w ⟨k.1, hk⟩ else slack / 2
      let Z : Fin (r + 2) → EuclideanSpace ℝ (∀ i, Fin (d i)) := fun k ↦
        if hk : k.1 < r then hilbertTensorEquiv (𝕜 :=
          ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, x ⟨k.1, hk⟩ i)
        else if k.1 = r then ePlus else eMinus
      have hW0 : ∀ k ∈ Finset.univ, 0 ≤ W k := fun k _ ↦ by
        dsimp only [W]
        split_ifs
        · exact (hw_pos _).le
        · linarith
      have hW_sum : ∑ k : Fin (r + 2), W k = 1 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hfirst : ∑ k : Fin r, W k.castSucc.castSucc = ∑ k : Fin r, w k :=
          Finset.sum_congr rfl fun k _ ↦ by simp [W, k.2]
        rw [hfirst, hw_sum]
        have h1 : W (Fin.last r).castSucc = slack / 2 := by simp [W]
        have h2 : W (Fin.last (r + 1)) = slack / 2 := by
          have : ¬ (r + 1 < r) := by omega
          simp [W, this]
        rw [h1, h2]
        dsimp only [slack]
        ring
      have hZ_S : ∀ k ∈ Finset.univ, Z k ∈ S := fun k _ ↦ by
        dsimp only [Z]
        split_ifs with h1 h2
        · exact ⟨x ⟨k.1, h1⟩, fun i _ ↦ by simpa using hx_unit ⟨k.1, h1⟩ i, rfl⟩
        · exact hePlus_S
        · exact heMinus_S
      have hcombo : Finset.univ.centerMass W Z = X := by
        rw [Finset.univ.centerMass_eq_of_sum_1 Z hW_sum, Fin.sum_univ_castSucc,
          Fin.sum_univ_castSucc]
        have hfirst : ∑ k : Fin r, W k.castSucc.castSucc • Z k.castSucc.castSucc = X := by
          have hX_T : X = hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) T :=
            ((hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i))).apply_symm_apply X).symm
          rw [hX_T, hT_eq, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [W, Z, k.2, map_smul]
        rw [hfirst]
        have h1 : W (Fin.last r).castSucc • Z (Fin.last r).castSucc = (slack / 2) • ePlus := by
          simp [W, Z]
        have h2 : W (Fin.last (r + 1)) • Z (Fin.last (r + 1)) = (slack / 2) • eMinus := by
          have hlt : ¬ (r + 1 < r) := by omega
          simp [W, Z, hlt]
        rw [h1, h2, heMinus_eq, smul_neg, add_assoc, add_neg_cancel, add_zero]
      rw [← hcombo]
      exact Finset.centerMass_mem_convexHull _ hW0 (by rw [hW_sum]; exact zero_lt_one) hZ_S
    have hext_eq : normExtremePoints (realProjectiveNorm d) = S := by
      refine Subset.antisymm ?_ ?_
      · rw [normExtremePoints, hball_eq]
        exact extremePoints_convexHull_subset
      · rintro X ⟨v, hv, rfl⟩
        have hv1 : ∀ i, ‖v i‖ = 1 := fun i ↦ by simpa using hv i (mem_univ i)
        have hX_norm : ‖hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, v i)‖ = 1 := by
          rw [norm_hilbertTensorEquiv_tprod]
          exact Finset.prod_eq_one fun i _ ↦ hv1 i
        refine ⟨hS_sub ⟨v, hv, rfl⟩, fun Y₁ hY₁ Y₂ hY₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
        set X₀ := hilbertTensorEquiv (𝕜 := ℝ) (fun i ↦ Fin (d i)) (⨂ₜ[ℝ] i, v i)
        have h1 : ‖Y₁‖ ≤ 1 := norm_le_one_of_mem_realProjectiveUnitBall hY₁
        have h2 : ‖Y₂‖ ≤ 1 := norm_le_one_of_mem_realProjectiveUnitBall hY₂
        have hi1 : ⟪X₀, Y₁⟫_ℝ ≤ 1 :=
          (real_inner_le_norm X₀ Y₁).trans (by rw [hX_norm, one_mul]; exact h1)
        have hi2 : ⟪X₀, Y₂⟫_ℝ ≤ 1 :=
          (real_inner_le_norm X₀ Y₂).trans (by rw [hX_norm, one_mul]; exact h2)
        have hcomb_in : a * ⟪X₀, Y₁⟫_ℝ + b * ⟪X₀, Y₂⟫_ℝ = 1 := by
          change a • Y₁ + b • Y₂ = X₀ at hcomb
          have := congrArg (fun Z ↦ ⟪X₀, Z⟫_ℝ) hcomb
          simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hX_norm] using this
        have hi1_eq : ⟪X₀, Y₁⟫_ℝ = 1 := by nlinarith
        have hdiff : ‖X₀ - Y₁‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, hX_norm, hi1_eq]
          nlinarith [norm_nonneg Y₁]
        have h0 : ‖X₀ - Y₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hdiff (sq_nonneg _))
        exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    rw [hext_eq]
    exact hS_comp

/-- **Corollary 6 (`corollary:nuclear-rank`, `main.tex:344-351`)**: for any tensor
`A ∈ ℝ^{d₁ × ⋯ × d_m}`, any target nuclear rank `r ∈ ℕ`, and any definite norm `q`, the best
nuclear rank-`r` approximation problem `argmin { q(A - X) : rank_*(X) ≤ r }` always attains a
global minimum. -/
theorem exists_best_nuclearRank_approx {d : ι → ℕ}
    {q : Seminorm ℝ (EuclideanSpace ℝ (∀ i, Fin (d i)))}
    (hq : ∀ X, q X = 0 → X = 0)
    (A : EuclideanSpace ℝ (∀ i, Fin (d i))) (r : ℕ) :
    ∃ X₀ ∈ { X | normNuclearRank (realProjectiveNorm d) X ≤ r },
      IsMinOn (fun X ↦ q (A - X)) { X | normNuclearRank (realProjectiveNorm d) X ≤ r } X₀ := by
  set C : Set (EuclideanSpace ℝ (∀ i, Fin (d i))) :=
    { X | normNuclearRank (realProjectiveNorm d) X ≤ r }
  have hC_closed : IsClosed C :=
    isClosed_normNuclearRank_le (fun _ ↦ realProjectiveNorm_eq_zero_iff.mp)
      (isCompact_extremePoints_realProjectiveUnitBall d) r
  have h0C : (0 : EuclideanSpace ℝ (∀ i, Fin (d i))) ∈ C := by simp [C]
  set B : Set (EuclideanSpace ℝ (∀ i, Fin (d i))) := { X | q (A - X) ≤ q A }
  have hcont : Continuous (fun X : EuclideanSpace ℝ (∀ i, Fin (d i)) ↦ q (A - X)) :=
    (continuous_of_seminorm q).comp (continuous_const.sub continuous_id)
  have hB_closed : IsClosed B := isClosed_Iic.preimage hcont
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_seminorm hq
  have hB_sub : B ⊆ Metric.closedBall A (q A / c) := by
    intro X hX
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have h1 : c * ‖A - X‖ ≤ q A := (hc (A - X)).trans hX
    exact (le_div_iff₀ hc_pos).mpr (by linarith)
  have hB_comp : IsCompact B :=
    (isCompact_closedBall A (q A / c)).of_isClosed_subset hB_closed hB_sub
  have hK_comp : IsCompact (C ∩ B) := hB_comp.inter_left hC_closed
  have h0K : (0 : EuclideanSpace ℝ (∀ i, Fin (d i))) ∈ C ∩ B := ⟨h0C, by simp [B]⟩
  obtain ⟨X₀, ⟨hX₀C, hX₀B⟩, hmin⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  refine ⟨X₀, hX₀C, fun X hXC ↦ ?_⟩
  by_cases hXB : X ∈ B
  · exact hmin ⟨hXC, hXB⟩
  · have hgt : q A < q (A - X) := not_le.mp hXB
    have hle0 : q (A - X₀) ≤ q A := hX₀B
    exact hle0.trans hgt.le

/-- **Corollary 6 (Frobenius norm specialization, `main.tex:348`)**: the best nuclear rank-`r`
approximation problem in the Euclidean/Frobenius norm always has a solution. -/
theorem exists_best_nuclearRank_approx_frobenius {d : ι → ℕ}
    (A : EuclideanSpace ℝ (∀ i, Fin (d i))) (r : ℕ) :
    ∃ X₀ ∈ { X | normNuclearRank (realProjectiveNorm d) X ≤ r },
      IsMinOn (fun X ↦ ‖A - X‖) { X | normNuclearRank (realProjectiveNorm d) X ≤ r } X₀ :=
  exists_best_nuclearRank_approx (q := normSeminorm ℝ _) (fun _ h ↦ norm_eq_zero.mp h) A r

end RealProjectiveApproximation

section SymmetricTensors

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A cubical `m`-order tensor `T ∈ (𝕜^d)^{⊗ m}` is **symmetric** (`main.tex:396`, [Nie17]) if its
entries are invariant under all permutations of the `m` tensor modes. -/
@[expose] def IsSymmetricTensor {m d : ℕ} (T : EuclideanSpace 𝕜 (Fin m → Fin d)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (idx : Fin m → Fin d), T.ofLp (idx ∘ σ) = T.ofLp idx

/-- **Polarization identity**: for any `m` vectors `v : Fin m → 𝕜^d`, the alternating sum of
symmetric `m`-th tensor powers `(∑_{k ∈ S} v_k)^{⊗ m}` equals the symmetrized tensor
`∑_{σ ∈ S_m} v_{σ(0)} ⊗ ⋯ ⊗ v_{σ(m-1)}`. -/
theorem polarization_tprod {m d : ℕ} (v : Fin m → EuclideanSpace 𝕜 (Fin d)) :
    ∑ S : Finset (Fin m), ((-1 : 𝕜) ^ (m - S.card)) •
        hilbertTensorEquiv (𝕜 := 𝕜) (fun _ : Fin m ↦ Fin d) (⨂ₜ[𝕜] _ : Fin m, ∑ k ∈ S, v k) =
      ∑ σ : Equiv.Perm (Fin m),
        hilbertTensorEquiv (𝕜 := 𝕜) (fun _ : Fin m ↦ Fin d) (⨂ₜ[𝕜] j : Fin m, v (σ j)) := by
  classical
  ext idx
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    hilbertTensorEquiv_tprod_apply]
  have hpow : ∀ S : Finset (Fin m),
      (∏ j : Fin m, ∑ k ∈ S, (v k).ofLp (idx j)) =
        ∑ f : Fin m → Fin m, if (∀ j, f j ∈ S) then ∏ j, (v (f j)).ofLp (idx j) else 0 := by
    intro S
    have hrewrite : ∀ j : Fin m,
        ∑ k ∈ S, (v k).ofLp (idx j) =
          ∑ k : Fin m, if k ∈ S then (v k).ofLp (idx j) else 0 := fun j ↦ by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hrewrite]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : ∀ j, f j ∈ S
    · simp [hf]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hf h).elim]
      push Not at hf
      obtain ⟨j₀, hj₀⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ (hj₀ h).elim)
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin m → Fin m,
      (∑ S : Finset (Fin m), (-1 : 𝕜) ^ (m - S.card) *
          if (∀ j, f j ∈ S) then ∏ j, (v (f j)).ofLp (idx j) else 0) =
        if Function.Bijective f then ∏ j, (v (f j)).ofLp (idx j) else 0 := by
    intro f
    let I : Finset (Fin m) := Finset.univ.image f
    let U : Finset (Fin m) := Finset.univ \ I
    have hcond : ∀ S : Finset (Fin m), (∀ j, f j ∈ S) ↔ I ⊆ S := fun S ↦ by
      simp [I, Finset.subset_iff]
    have hsum_coeff : (∑ S : Finset (Fin m), if I ⊆ S then (-1 : 𝕜) ^ (m - S.card) else 0) =
        if U = ∅ then 1 else 0 := by
      rw [← Finset.sum_filter]
      have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ I ⊆ S),
          (-1 : 𝕜) ^ (m - S.card) = ∑ T ∈ U.powerset, (-1 : 𝕜) ^ T.card := by
        refine Finset.sum_nbij' (fun S ↦ Finset.univ \ S) (fun T ↦ Finset.univ \ T) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter] at hS
          rw [Finset.mem_powerset]
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨Finset.mem_univ x, fun hxI ↦ hx.2 (hS.2 hxI)⟩
        · intro T hT
          rw [Finset.mem_powerset] at hT
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun x hxI ↦ ?_⟩
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ x, fun hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hxI⟩
        · intro S _; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
        · intro T _; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)
        · intro S _
          have hcard : (Finset.univ \ S).card = m - S.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
              Fintype.card_fin]
          rw [hcard]
      rw [hbij, Finset.sum_powerset_neg_one_pow_card_of_ring]
    have hfactor : (∑ S : Finset (Fin m), (-1 : 𝕜) ^ (m - S.card) *
          if (∀ j, f j ∈ S) then ∏ j, (v (f j)).ofLp (idx j) else 0) =
        (∑ S : Finset (Fin m), if I ⊆ S then (-1 : 𝕜) ^ (m - S.card) else 0) *
          ∏ j, (v (f j)).ofLp (idx j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp_rw [hcond S]
      split_ifs <;> ring
    rw [hfactor, hsum_coeff]
    have hU_iff : U = ∅ ↔ Function.Bijective f := by
      rw [Fintype.bijective_iff_surjective_and_card f, and_iff_left rfl, Function.Surjective]
      constructor
      · intro hU y
        by_contra h
        push Not at h
        have hy : y ∈ U := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ y, ?_⟩
          simp [I, h]
        rw [hU] at hy
        exact Finset.notMem_empty y hy
      · intro hsurj
        ext y
        simp only [U, I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
          Finset.notMem_empty, iff_false, not_not]
        obtain ⟨x, hx⟩ := hsurj y
        exact ⟨x, hx⟩
    by_cases hb : Function.Bijective f
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hU_iff.mpr hb)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hb).elim, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ (mt hU_iff.mp hb h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hb h).elim, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun f₁ _ f₂ _ hEq ↦ funext fun j ↦ congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ j) hEq)
    (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext j; rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Weighted symmetric tensor decomposition (`eq:symmetric-tensor-decomposition`, `main.tex:399`,
[CGLM08])**: every symmetric `m`-order tensor over `ℝ` or `ℂ` is a finite linear combination of
symmetric rank-one tensor powers `x_k^{⊗ m}`. -/
theorem exists_symmetric_decomp_weighted {m d : ℕ}
    {T : EuclideanSpace 𝕜 (Fin m → Fin d)} (hT : IsSymmetricTensor T) :
    ∃ (r : ℕ) (c : Fin r → 𝕜) (x : Fin r → EuclideanSpace 𝕜 (Fin d)),
      T = ∑ k : Fin r,
        c k • hilbertTensorEquiv (𝕜 := 𝕜) (fun _ : Fin m ↦ Fin d) (⨂ₜ[𝕜] _ : Fin m, x k) := by
  classical
  have hfact_ne : ((Nat.factorial m : ℕ) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let eBasis : Fin d → EuclideanSpace 𝕜 (Fin d) := fun a ↦ EuclideanSpace.single a (1 : 𝕜)
  have hT_basis : ((Nat.factorial m : ℕ) : 𝕜) • T =
      ∑ idx : Fin m → Fin d, T.ofLp idx •
        ∑ σ : Equiv.Perm (Fin m),
          hilbertTensorEquiv (𝕜 := 𝕜) (fun _ : Fin m ↦ Fin d)
            (⨂ₜ[𝕜] j : Fin m, eBasis (idx (σ j))) := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      hilbertTensorEquiv_tprod_apply, eBasis, EuclideanSpace.single, PiLp.single_apply]
    have hterm : ∀ (idx : Fin m → Fin d) (σ : Equiv.Perm (Fin m)),
        (∏ j : Fin m, if p j = idx (σ j) then (1 : 𝕜) else 0) =
          if idx = p ∘ σ.symm then 1 else 0 := fun idx σ ↦ by
      by_cases h : idx = p ∘ σ.symm
      · subst h; simp
      · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
        have hne : ∃ j, p j ≠ idx (σ j) := by
          by_contra hall
          push Not at hall
          apply h
          funext j
          have := hall (σ.symm j)
          simpa using this.symm
        obtain ⟨j₀, hj₀⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h' ↦ (hj₀ h').elim)
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin m),
        (∑ idx : Fin m → Fin d, T.ofLp idx * if idx = p ∘ σ.symm then 1 else 0) = T.ofLp p := by
      intro σ
      rw [Finset.sum_eq_single (p ∘ σ.symm)]
      · simp [hT σ.symm p]
      · intro idx _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hT_pol : T =
      ∑ q : (Fin m → Fin d) × Finset (Fin m),
        ((((Nat.factorial m : ℕ) : 𝕜)⁻¹ * T.ofLp q.1) * (-1 : 𝕜) ^ (m - q.2.card)) •
          hilbertTensorEquiv (𝕜 := 𝕜) (fun _ : Fin m ↦ Fin d)
            (⨂ₜ[𝕜] _ : Fin m, ∑ k ∈ q.2, eBasis (q.1 k)) := by
    have h1 := congrArg (fun Z ↦ (((Nat.factorial m : ℕ) : 𝕜)⁻¹) • Z) hT_basis
    rw [smul_smul, inv_mul_cancel₀ hfact_ne, one_smul] at h1
    conv_lhs => rw [h1]
    rw [Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← polarization_tprod (fun j ↦ eBasis (idx j)), smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_smul]
  let Idx := (Fin m → Fin d) × Finset (Fin m)
  let eqv := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx,
    fun k ↦ (((Nat.factorial m : ℕ) : 𝕜)⁻¹ * T.ofLp (eqv.symm k).1) *
      (-1 : 𝕜) ^ (m - (eqv.symm k).2.card),
    fun k ↦ ∑ j ∈ (eqv.symm k).2, eBasis ((eqv.symm k).1 j), ?_⟩
  conv_lhs => rw [hT_pol]
  exact (Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl).symm

/-- **Complex symmetric tensor decomposition (`eq:symmetric-tensor-decomposition`,
`main.tex:399-401`, [CGLM08])**: for `m ≥ 1`, every symmetric complex `m`-order tensor decomposes
as a finite sum `T = ∑_{k=1}^{r_S} x_k^{⊗ m}` of unweighted symmetric rank-one tensors. -/
theorem exists_symmetric_decomp_complex {m d : ℕ} (hm : 0 < m)
    {T : EuclideanSpace ℂ (Fin m → Fin d)} (hT : IsSymmetricTensor T) :
    ∃ (r : ℕ) (x : Fin r → EuclideanSpace ℂ (Fin d)),
      T = ∑ k : Fin r,
        hilbertTensorEquiv (𝕜 := ℂ) (fun _ : Fin m ↦ Fin d) (⨂ₜ[ℂ] _ : Fin m, x k) := by
  obtain ⟨r, c, y, hdecomp⟩ := exists_symmetric_decomp_weighted hT
  have hroot : ∀ z : ℂ, ∃ w : ℂ, w ^ m = z := fun z ↦ by
    by_cases hz : z = 0
    · exact ⟨0, by rw [hz, zero_pow hm.ne']⟩
    · refine ⟨Complex.exp (Complex.log z / m), ?_⟩
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
        Complex.exp_log hz]
  choose w hw using fun k ↦ hroot (c k)
  refine ⟨r, fun k ↦ w k • y k, ?_⟩
  rw [hdecomp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have ht : (⨂ₜ[ℂ] _ : Fin m, w k • y k) = (c k) • ⨂ₜ[ℂ] _ : Fin m, y k := by
    have hsm := (PiTensorProduct.tprod ℂ).map_smul_univ (fun _ : Fin m ↦ w k) (fun _ ↦ y k)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, RingHom.id_apply, hw k] at hsm
    exact hsm
  rw [ht, map_smul]

end SymmetricTensors

section AlgorithmObjectives

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- Unit-normalized simple tensor `φ = (a^1 ⊗ ⋯ ⊗ a^m) / ‖a^1 ⊗ ⋯ ⊗ a^m‖`
(`eq:ARCPD-initialisation`, `main.tex:318`), returning `0` if any factor vanishes. -/
noncomputable def normalizedTprod (a : ∀ i, EuclideanSpace 𝕜 (κ i)) :
    ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i) :=
  let v := ⨂ₜ[𝕜] i, a i
  ((‖hilbertTensorEquiv κ v‖⁻¹ : ℝ) : 𝕜) • v

theorem projectiveNorm_normalizedTprod_le_one (a : ∀ i, EuclideanSpace 𝕜 (κ i)) :
    projectiveNorm (normalizedTprod a) ≤ 1 := by
  dsimp only [normalizedTprod]
  rw [map_smul_eq_mul, projectiveNorm_tprod, ← norm_hilbertTensorEquiv_tprod,
    RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases h0 : ‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, a i)‖ = 0
  · simp [h0]
  · rw [inv_mul_cancel₀ h0]

/-- Reconstructed tensor `T' = ∑_{j=1}^R C_j φ_j` (`eq:ARCPD-initialisation`, `main.tex:318`). -/
noncomputable def arcpdReconstruct {R : ℕ}
    (a : Fin R → ∀ i, EuclideanSpace 𝕜 (κ i)) (C : Fin R → 𝕜) :
    ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i) :=
  ∑ j : Fin R, C j • normalizedTprod (a j)

/-- Effective rank count `∑_{j=1}^R 1_{|C_j| > ε}` (`main.tex:332, 357`). -/
noncomputable def effectiveRank {R : ℕ} (ε : ℝ) (C : Fin R → 𝕜) : ℝ :=
  ∑ j : Fin R, if ε < ‖C j‖ then (1 : ℝ) else 0

/-- **ARCPD objective function** `ℒ_R(T, a, C) = k₁ ‖T - T'‖₂ + k₂ ∑ 1_{|C_j| > ε}`
(`eq:ARCPD-objective-fn`, `main.tex:332`). -/
noncomputable def arcpdObjective {R : ℕ} (k₁ k₂ ε : ℝ)
    (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i))
    (a : Fin R → ∀ i, EuclideanSpace 𝕜 (κ i)) (C : Fin R → 𝕜) : ℝ :=
  k₁ * ‖hilbertTensorEquiv κ (T - arcpdReconstruct a C)‖ + k₂ * effectiveRank ε C

/-- **NRCPD objective function**
`ℒ_N(T, a, C) = k₁ ‖T - T'‖₂ + k₂ ∑ 1_{|C_j| > ε} + k₃ ∑ |C_j|`
(`eq:NRCPD-objective-fn`, `main.tex:357`). -/
noncomputable def nrcpdObjective {R : ℕ} (k₁ k₂ k₃ ε : ℝ)
    (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i))
    (a : Fin R → ∀ i, EuclideanSpace 𝕜 (κ i)) (C : Fin R → 𝕜) : ℝ :=
  arcpdObjective k₁ k₂ ε T a C + k₃ * ∑ j : Fin R, ‖C j‖

/-- **Variational upper bound for ARCPD/NRCPD (`main.tex:338, 388`)**: for any exact reconstruction
`T' = T`, the norm cost `∑ |C_j|` bounds the projective norm `‖T‖_π` from above. -/
theorem projectiveNorm_le_sum_norm_arcpd {R : ℕ}
    {T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)}
    {a : Fin R → ∀ i, EuclideanSpace 𝕜 (κ i)} {C : Fin R → 𝕜}
    (hrec : arcpdReconstruct a C = T) :
    projectiveNorm T ≤ ∑ j : Fin R, ‖C j‖ := by
  rw [← hrec, arcpdReconstruct]
  change ‖∑ j : Fin R, C j • normalizedTprod (a j)‖ ≤ ∑ j : Fin R, ‖C j‖
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (projectiveNorm_normalizedTprod_le_one (a j))

/-- **Exact NRCPD attainment (`main.tex:338, 388`)**: every tensor `T` admits an exact
unit-normalized decomposition `(a, C)` whose norm cost `∑ |C_j|` equals `‖T‖_π` and whose
reconstruction cost is `0`. -/
theorem exists_nrcpd_exact_attainment (T : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :
    ∃ (R : ℕ) (a : Fin R → ∀ i, EuclideanSpace 𝕜 (κ i)) (C : Fin R → 𝕜),
      (∀ j i, ‖a j i‖ = 1) ∧
      arcpdReconstruct a C = T ∧
      ∑ j : Fin R, ‖C j‖ = projectiveNorm T := by
  obtain ⟨R, w, c, x, hw_pos, hw_sum, hc1, hx1, hT⟩ := exists_optimal_projective_decomp T
  refine ⟨R, x, fun j ↦ (w j : 𝕜) * c j, hx1, ?_, ?_⟩
  · rw [hT, arcpdReconstruct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    dsimp only [normalizedTprod]
    rw [norm_hilbertTensorEquiv_tprod, Finset.prod_eq_one fun i _ ↦ hx1 j i, inv_one,
      RCLike.ofReal_one, one_smul]
  · rw [← hw_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw_pos j).le, hc1 j, mul_one]

/-- Symmetric reconstruction `T' = ∑_{j=1}^R C_j φ_j^{(s)}` (`alg:SNRCPD`, `main.tex:430-431`). -/
noncomputable def snrcpdReconstruct {m d R : ℕ}
    (a : Fin R → EuclideanSpace 𝕜 (Fin d)) (C : Fin R → 𝕜) :
    ⨂[𝕜] _ : Fin m, EuclideanSpace 𝕜 (Fin d) :=
  arcpdReconstruct (fun j _ ↦ a j) C

/-- **SNRCPD objective function** (`eq:SNRCPD-objective-fn`, `main.tex:410`). -/
noncomputable def snrcpdObjective {m d R : ℕ} (k₁ k₂ k₃ ε : ℝ)
    (T : ⨂[𝕜] _ : Fin m, EuclideanSpace 𝕜 (Fin d))
    (a : Fin R → EuclideanSpace 𝕜 (Fin d)) (C : Fin R → 𝕜) : ℝ :=
  nrcpdObjective k₁ k₂ k₃ ε T (fun j _ ↦ a j) C

/-- Symmetric reconstruction upper bound: `‖T‖_π ≤ ∑ |C_j|` whenever `snrcpdReconstruct a C = T`. -/
theorem projectiveNorm_le_sum_norm_snrcpd {m d R : ℕ}
    {T : ⨂[𝕜] _ : Fin m, EuclideanSpace 𝕜 (Fin d)}
    {a : Fin R → EuclideanSpace 𝕜 (Fin d)} {C : Fin R → 𝕜}
    (hrec : snrcpdReconstruct a C = T) :
    projectiveNorm T ≤ ∑ j : Fin R, ‖C j‖ :=
  projectiveNorm_le_sum_norm_arcpd hrec

/-- Unit-normalized product ket-bra `Φ_j = (⊗ |a_j^i⟩⟨b_j^i|) / ‖⊗ |a_j^i⟩⟨b_j^i|‖₁`
(`eq:NRCPDMD-def`, `main.tex:477`). -/
noncomputable def normalizedKetBra [∀ i, DecidableEq (κ i)]
    (a b : ∀ i, EuclideanSpace ℂ (κ i)) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ :=
  let M := matrixTensorEquiv κ (⨂ₜ[ℂ] i, Matrix.vecMulVec (a i).ofLp (star (b i).ofLp))
  ((schattenOneSeminorm M)⁻¹ : ℂ) • M

/-- Reconstructed density matrix `ρ' = ∑_{j=1}^{R^{(D)}} C_j Φ_j` (`eq:NRCPDMD-def`,
`main.tex:477`). -/
noncomputable def nrcpdmdReconstruct [∀ i, DecidableEq (κ i)] {R : ℕ}
    (a b : Fin R → ∀ i, EuclideanSpace ℂ (κ i)) (C : Fin R → ℂ) :
    Matrix (∀ i, κ i) (∀ i, κ i) ℂ :=
  ∑ j : Fin R, C j • normalizedKetBra (a j) (b j)

/-- **NRCPDMD objective function**
`ℒ_N^{(D)}(ρ, a, b, C) = k₁ ‖ρ - ρ'‖₁ + k₂ ∑ 1_{|C_j| > ε} + k₃ ∑ |C_j|`
(`eq:NRCPDMD-objective-fn`, `main.tex:490-491`). -/
noncomputable def nrcpdmdObjective [∀ i, DecidableEq (κ i)] {R : ℕ}
    (k₁ k₂ k₃ ε : ℝ)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
    (a b : Fin R → ∀ i, EuclideanSpace ℂ (κ i)) (C : Fin R → ℂ) : ℝ :=
  k₁ * schattenOneSeminorm (ρ - nrcpdmdReconstruct a b C) +
    k₂ * effectiveRank ε C + k₃ * ∑ j : Fin R, ‖C j‖

/-- Each normalized ket-bra has complex Schatten-1 projective norm at most `1`. -/
theorem schattenOneProjectiveNorm_normalizedKetBra_le_one [∀ i, DecidableEq (κ i)]
    (a b : ∀ i, EuclideanSpace ℂ (κ i)) :
    schattenOneProjectiveNorm (normalizedKetBra a b) ≤ 1 := by
  dsimp only [normalizedKetBra]
  set M := matrixTensorEquiv κ (⨂ₜ[ℂ] i, Matrix.vecMulVec (a i).ofLp (star (b i).ofLp))
  have hM_schatten : schattenOneSeminorm M = ∏ i, (‖a i‖ * ‖b i‖) := by
    have hM_eq : M = Matrix.vecMulVec (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, a i)).ofLp
        (star (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, b i)).ofLp) :=
      (vecMulVec_hilbertTensorEquiv_tprod a b).symm
    rw [hM_eq, schattenOneSeminorm_vecMulVec, norm_hilbertTensorEquiv_tprod,
      norm_hilbertTensorEquiv_tprod, Finset.prod_mul_distrib]
  rw [schattenOneProjectiveNorm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (apply_nonneg schattenOneSeminorm M)]
  have hM_proj : schattenOneProjectiveNorm M ≤ schattenOneSeminorm M := by
    refine (schattenOneProjectiveNorm_tprod_le _).trans_eq ?_
    rw [hM_schatten]
    exact Finset.prod_congr rfl fun i _ ↦ schattenOneSeminorm_vecMulVec (a i) (b i)
  by_cases h0 : schattenOneSeminorm M = 0
  · simp [h0]
  · calc (schattenOneSeminorm M)⁻¹ * schattenOneProjectiveNorm M
        ≤ (schattenOneSeminorm M)⁻¹ * schattenOneSeminorm M :=
          mul_le_mul_of_nonneg_left hM_proj (inv_nonneg.mpr (apply_nonneg schattenOneSeminorm M))
      _ = 1 := inv_mul_cancel₀ h0

/-- **Variational upper bound for NRCPDMD (`main.tex:477, 526`)**: for any exact ket-bra
reconstruction `ρ' = ρ`, the norm cost `∑ |C_j|` bounds `‖ρ‖_{(S_1)^{⊗_π}}` from above. -/
theorem schattenOneProjectiveNorm_le_sum_norm_nrcpdmd [∀ i, DecidableEq (κ i)] {R : ℕ}
    {ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ}
    {a b : Fin R → ∀ i, EuclideanSpace ℂ (κ i)} {C : Fin R → ℂ}
    (hrec : nrcpdmdReconstruct a b C = ρ) :
    schattenOneProjectiveNorm ρ ≤ ∑ j : Fin R, ‖C j‖ := by
  rw [← hrec, nrcpdmdReconstruct]
  refine (schattenOneProjectiveNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [schattenOneProjectiveNorm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (schattenOneProjectiveNorm_normalizedKetBra_le_one (a j) (b j))

/-- **Exact NRCPDMD attainment (`main.tex:477, 526`)**: every multipartite matrix `ρ` admits an
exact product ket-bra decomposition whose norm cost `∑ |C_j|` equals `‖ρ‖_{(S_1)^{⊗_π}}`. -/
theorem exists_nrcpdmd_exact_attainment [∀ i, DecidableEq (κ i)]
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    ∃ (R : ℕ) (a b : Fin R → ∀ i, EuclideanSpace ℂ (κ i)) (C : Fin R → ℂ),
      nrcpdmdReconstruct a b C = ρ ∧
      ∑ j : Fin R, ‖C j‖ = schattenOneProjectiveNorm ρ := by
  classical
  obtain ⟨r, w, c, A, hw_pos, hw_sum, hc1, hA1, hρ_eq⟩ := exists_optimal_schattenOne_decomp ρ
  choose σ u v hσ0 hσsum hv1 _ hu1_eq hA_svd using
    fun (k : Fin r) (i : ι) ↦ exists_svd_vecMulVec_decomp (A k i)
  let Idx := Fin r × (∀ i, Fin (Fintype.card (κ i)))
  let eI := Fintype.equivFin Idx
  let μ : Idx → ℝ := fun t ↦ w t.1 * ∏ i, σ t.1 i (t.2 i)
  have hμ0 : ∀ t, 0 ≤ μ t := fun t ↦
    mul_nonneg (hw_pos t.1).le (Finset.prod_nonneg fun i _ ↦ hσ0 t.1 i (t.2 i))
  refine ⟨Fintype.card Idx,
    fun j i ↦ u (eI.symm j).1 i ((eI.symm j).2 i),
    fun j i ↦ v (eI.symm j).1 i ((eI.symm j).2 i),
    fun j ↦ (μ (eI.symm j) : ℂ) * c (eI.symm j).1, ?_, ?_⟩
  · rw [nrcpdmdReconstruct, hρ_eq]
    refine (Fintype.sum_equiv eI.symm _
      (fun t : Idx ↦ ((μ t : ℂ) * c t.1) •
        normalizedKetBra (fun i ↦ u t.1 i (t.2 i)) (fun i ↦ v t.1 i (t.2 i)))
      fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : matrixTensorEquiv κ (⨂ₜ[ℂ] i, A k i) =
        ∑ f : ∀ i, Fin (Fintype.card (κ i)),
          (((∏ i, σ k i (f i)) : ℝ) : ℂ) •
            matrixTensorEquiv κ
              (⨂ₜ[ℂ] i, Matrix.vecMulVec (u k i (f i)).ofLp (star (v k i (f i)).ofLp)) := by
      ext p q
      simp only [matrixTensorEquiv_tprod_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.ofReal_prod]
      have hfac : ∀ i, A k i (p i) (q i) =
          ∑ j : Fin (Fintype.card (κ i)),
            (σ k i j : ℂ) * ((u k i j).ofLp (p i) * starRingEnd ℂ ((v k i j).ofLp (q i))) :=
        fun i ↦ by
          rw [hA_svd k i]
          simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
      simp_rw [hfac]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp_rw [Finset.prod_mul_distrib]
    rw [hterm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hμf : μ (k, f) = 0
    · have hprod0 : ∏ i, σ k i (f i) = 0 :=
        (mul_eq_zero.mp hμf).resolve_left (hw_pos k).ne'
      simp [hμf, hprod0]
    · have hσ_ne : ∀ i, σ k i (f i) ≠ 0 := fun i hi ↦ by
        apply hμf
        dsimp only [μ]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hM_norm : schattenOneSeminorm (matrixTensorEquiv κ
          (⨂ₜ[ℂ] i, Matrix.vecMulVec (u k i (f i)).ofLp (star (v k i (f i)).ofLp))) = 1 := by
        rw [← vecMulVec_hilbertTensorEquiv_tprod, schattenOneSeminorm_vecMulVec,
          norm_hilbertTensorEquiv_tprod, norm_hilbertTensorEquiv_tprod]
        have hu_one : ∀ i, ‖u k i (f i)‖ = 1 := fun i ↦ hu1_eq k i (f i) (hσ_ne i)
        have hv_one : ∀ i, ‖v k i (f i)‖ = 1 := fun i ↦ hv1 k i (f i)
        simp [hu_one, hv_one]
      have hket : normalizedKetBra (fun i ↦ u k i (f i)) (fun i ↦ v k i (f i)) =
          matrixTensorEquiv κ
            (⨂ₜ[ℂ] i, Matrix.vecMulVec (u k i (f i)).ofLp (star (v k i (f i)).ofLp)) := by
        simp [normalizedKetBra, hM_norm]
      rw [hket, smul_smul]
      congr 1
      dsimp only [μ]
      push_cast
      ring
  · refine (Fintype.sum_equiv eI.symm _ (fun t : Idx ↦ ‖(μ t : ℂ) * c t.1‖) fun _ ↦ rfl).trans ?_
    have hnorm : ∀ t : Idx, ‖(μ t : ℂ) * c t.1‖ = μ t := fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ0 t), hc1 t.1, mul_one]
    simp_rw [hnorm]
    rw [Fintype.sum_prod_type]
    simp_rw [μ, ← Finset.mul_sum, ← Fintype.prod_sum]
    have h1 : ∀ k, (∏ i, ∑ j, σ k i j) = 1 := fun k ↦
      Finset.prod_eq_one fun i _ ↦ (hσsum k i).trans (hA1 k i)
    simp_rw [h1, mul_one]
    exact hw_sum

end AlgorithmObjectives

end Papers.arxiv_2508_07933
