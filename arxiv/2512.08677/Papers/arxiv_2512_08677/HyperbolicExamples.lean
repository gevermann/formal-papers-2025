module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, "L-shadowing for the induced hyperspace homeomorphism", arXiv:2512.08677
   (v1), https://arxiv.org/abs/2512.08677. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08677.Defs

import PaperLib.Dynamics.Topological.Recurrence
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Hyperbolic and Continuum-Wise Hyperbolic Examples for Uniform Local Product Structure

This module formalizes Section 3 of Antunes, Carvalho, and Cordeiro,
*L-shadowing for the induced hyperspace homeomorphism* (`arXiv:2512.08677v1`), establishing
uniform contraction on local stable/unstable plaques and continua, uniform local product
structure in the small-scale expansive regime (along with a sharp finite counterexample when
the plaque radius is unrestricted), uniform plaque contraction on expansive non-wandering
sets under shadowing, the implication from uniform local contraction to asymptotic
expansiveness, and uniform continuum contraction for continuum-wise expansive homeomorphisms.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_08677.isTwoSidedExpansiveWith_localStableSet_eq_asymp`,
  `Papers.arxiv_2512_08677.isTwoSidedExpansiveWith_localUnstableSet_eq_asymp`,
  `Papers.arxiv_2512_08677.isTwoSidedExpansive_hasUniformLocalContraction`:
  coincidence of local and asymptotic plaques at scale $\varepsilon \le c$ and uniform local
  contraction for two-sided expansive homeomorphisms on compact metric spaces.
- `Papers.arxiv_2512_08677.isTwoSidedExpansiveWith_hasUniformLocalProductStructure_of_le`
  and its counterexample for unrestricted $\varepsilon > 0$
  (`exists_isTwoSidedExpansive_hasCanonicalCoordinates_not_hasUniformLocalProductStructure`):
  uniform local product structure at small scales $2\varepsilon \le c$ and a 2-point
  counterexample for unrestricted $\varepsilon > 0$.
- `Papers.arxiv_2512_08677.hasTwoSidedShadowing_expansiveNonwandering_uniformContraction`:
  uniform contraction on local plaques of non-wandering points under shadowing and
  expansiveness on $\Omega(f)$.
- `Papers.arxiv_2512_08677.HasUniformLocalContraction.isAsymptoticallyExpansive`:
  uniform local contraction implies asymptotic expansiveness.
- `Papers.arxiv_2512_08677.isCwExpansiveWith_uniform_continuum_contraction`,
  `Papers.arxiv_2512_08677.isCwExpansiveWith_localStableContinuum_subset_asymp`,
  `Papers.arxiv_2512_08677.isCwExpansiveWith_localUnstableContinuum_subset_asymp`,
  `Papers.arxiv_2512_08677.isCwHyperbolic_localContinua_subset_uniformAsympLPSJet`:
  uniform contraction on local stable/unstable continua of $2\varepsilon$-cw-expansive
  homeomorphisms and jet containment for cw-hyperbolic systems.

## Source correspondence

Corresponds to Section 3 of `PetropolisII__1_.tex`
(`arXiv:2512.08677v1`):
- Topologically hyperbolic homeomorphisms:
  `isTwoSidedExpansiveWith_localStableSet_eq_asymp`,
  `isTwoSidedExpansiveWith_localUnstableSet_eq_asymp`,
  `isTwoSidedExpansive_hasUniformLocalContraction`,
  `isTwoSidedExpansiveWith_hasUniformLocalProductStructure_of_le`, and
  `exists_isTwoSidedExpansive_hasCanonicalCoordinates_not_hasUniformLocalProductStructure`.
- Structurally stable diffeomorphisms / expansive non-wandering set and asymptotic
  expansiveness:
  `hasTwoSidedShadowing_expansiveNonwandering_uniformContraction`,
  `HasUniformLocalContraction.isAsymptoticallyExpansive`.
- Continuum-wise hyperbolic homeomorphisms:
  `isCwExpansiveWith_uniform_continuum_contraction`,
  `isCwExpansiveWith_localStableContinuum_subset_asymp`,
  `isCwExpansiveWith_localUnstableContinuum_subset_asymp`,
  `isCwHyperbolic_localContinua_subset_uniformAsympLPSJet`.

## Formalization Notes

See `README.md#formalization-notes` regarding the small-scale restriction $2\varepsilon \le c$
in `isTwoSidedExpansiveWith_hasUniformLocalProductStructure_of_le` and the finite counterexample
`exists_isTwoSidedExpansive_hasCanonicalCoordinates_not_hasUniformLocalProductStructure` for
unrestricted $\varepsilon > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2512_08677

open Filter Topology TopologicalSpace Dynamics

section SequenceHelpers

private lemma exists_monotone_ge_nat (N : ℕ → ℕ) :
    ∃ M : ℕ → ℕ, Monotone M ∧ ∀ m : ℕ, m ≤ M m ∧ N m ≤ M m := by
  let M : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  have hM : ∀ m : ℕ, m ≤ M m ∧ N m ≤ M m := by
    intro m
    induction m with
    | zero => exact ⟨Nat.zero_le _, le_rfl⟩
    | succ m ih =>
      have h1 : M m + 1 ≤ M (m + 1) := le_max_left _ _
      have h2 : N (m + 1) ≤ M (m + 1) := le_max_right _ _
      exact ⟨by omega, h2⟩
  have hmono : Monotone M := monotone_nat_of_le_succ fun m ↦ by
    have h1 : M m + 1 ≤ M (m + 1) := le_max_left _ _
    omega
  exact ⟨M, hmono, hM⟩

private lemma tendsto_comp_floor_inv_nhdsGT_zero {M : ℕ → ℕ} (hM : ∀ m : ℕ, m ≤ M m) :
    Tendsto (fun r : ℝ ↦ M ⌊r⁻¹⌋₊) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hfloor : Tendsto (fun r : ℝ ↦ ⌊r⁻¹⌋₊) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  exact tendsto_atTop_mono (fun r : ℝ ↦ (hM ⌊r⁻¹⌋₊ : ⌊r⁻¹⌋₊ ≤ M ⌊r⁻¹⌋₊)) hfloor

end SequenceHelpers

/-! ### Topologically hyperbolic homeomorphisms -/

section TopologicallyHyperbolic

/-- For a two-sided expansive homeomorphism with constant $c$ on a compact metric space, every
local stable plaque of radius $\varepsilon \le c$ coincides with the asymptotic local stable set
$V^s_\varepsilon(x)$. -/
theorem isTwoSidedExpansiveWith_localStableSet_eq_asymp {X : Type*} [MetricSpace X] [CompactSpace X]
    {c ε : ℝ} {f : X ≃ₜ X} (hf : Dynamics.IsTwoSidedExpansiveWith c f) (hε : ε ≤ c) (x : X) :
    Dynamics.localStableSet f ε x = asympLocalStableSet f ε x :=
  Set.Subset.antisymm
    (Set.subset_inter (hf.localStableSet_subset_stableSet hε x) Set.Subset.rfl)
    Set.inter_subset_right

/-- For a two-sided expansive homeomorphism with constant $c$ on a compact metric space, every
local unstable plaque of radius $\varepsilon \le c$ coincides with the asymptotic local unstable set
$V^u_\varepsilon(x)$. -/
theorem isTwoSidedExpansiveWith_localUnstableSet_eq_asymp {X : Type*} [MetricSpace X]
    [CompactSpace X] {c ε : ℝ} {f : X ≃ₜ X} (hf : Dynamics.IsTwoSidedExpansiveWith c f)
    (hε : ε ≤ c) (x : X) :
    Dynamics.localUnstableSet f ε x = asympLocalUnstableSet f ε x :=
  Set.Subset.antisymm
    (Set.subset_inter (hf.localUnstableSet_subset_unstableSet hε x) Set.Subset.rfl)
    Set.inter_subset_right

/-- Every two-sided expansive homeomorphism on a compact metric space has uniform contractions in
its local stable and unstable sets. -/
theorem isTwoSidedExpansive_hasUniformLocalContraction {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (hf : Dynamics.IsTwoSidedExpansive f) :
    HasUniformLocalContraction f := by
  obtain ⟨c, hfc⟩ := hf
  refine ⟨c, hfc.1, fun r hr ↦ ?_⟩
  obtain ⟨N, hN⟩ := hfc.exists_uniform_plaque_contraction le_rfl (lt_min hfc.1 hr)
  refine ⟨N, fun x n hn ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩ j
    have hj : (f ^ (j : ℤ)) ((f ^ (n : ℤ)) w) = (f ^ ((j + n : ℕ) : ℤ)) w := by
      rw [Nat.cast_add, homeomorph_zpow_add_apply]
    have hjx : (f ^ (j : ℤ)) ((f ^ (n : ℤ)) x) = (f ^ ((j + n : ℕ) : ℤ)) x := by
      rw [Nat.cast_add, homeomorph_zpow_add_apply]
    rw [hj, hjx, dist_comm]
    exact ((hN (j + n) (by omega) x).1 w hw).le.trans (min_le_right c r)
  · rintro _ ⟨w, hw, rfl⟩ j
    have hj : (f ^ (-(j : ℤ))) ((f ^ (-(n : ℤ))) w) = (f ^ (-((j + n : ℕ) : ℤ))) w := by
      rw [← homeomorph_zpow_add_apply, show -(j : ℤ) + -(n : ℤ) = -((j + n : ℕ) : ℤ) by omega]
    have hjx : (f ^ (-(j : ℤ))) ((f ^ (-(n : ℤ))) x) = (f ^ (-((j + n : ℕ) : ℤ))) x := by
      rw [← homeomorph_zpow_add_apply, show -(j : ℤ) + -(n : ℤ) = -((j + n : ℕ) : ℤ) by omega]
    rw [hj, hjx, dist_comm]
    exact ((hN (j + n) (by omega) x).2 w hw).le.trans (min_le_right c r)

/-- A two-sided expansive homeomorphism with constant $c$ and canonical coordinates on a compact
metric space satisfies the uniform local-product-structure condition at every plaque scale
$\varepsilon > 0$ with $2\varepsilon \le c$. -/
theorem isTwoSidedExpansiveWith_hasUniformLocalProductStructure_of_le {X : Type*} [MetricSpace X]
    [CompactSpace X] {c ε : ℝ} {f : X ≃ₜ X} (hf : Dynamics.IsTwoSidedExpansiveWith c f)
    (hcc : Dynamics.HasCanonicalCoordinates f) (hε0 : 0 < ε) (hε : 2 * ε ≤ c) :
    ∃ δ > 0, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ∀ x y : X, dist x y < δ →
        (Dynamics.localStableSet f ε x ∩ Dynamics.localUnstableSet f ε y).Nonempty ∧
          Dynamics.localStableSet f ε x ∩ Dynamics.localUnstableSet f ε y ⊆
            uniformAsympLPSJet f ε k x y := by
  have hεc : ε ≤ c := by linarith
  obtain ⟨δ, hδ, hcoord⟩ := hcc ε hε0
  choose N hN using fun m : ℕ ↦
    hf.exists_uniform_plaque_contraction hεc (show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity)
  obtain ⟨M, _, hM⟩ := exists_monotone_ge_nat N
  let k : ℝ → ℕ := fun r ↦ M ⌊r⁻¹⌋₊
  refine ⟨δ, hδ, k, tendsto_comp_floor_inv_nhdsGT_zero fun m ↦ (hM m).1, fun x y hxy ↦ ?_⟩
  refine ⟨hcoord x y hxy, fun z ⟨hzs, hzu⟩ ↦ ?_⟩
  have hzs_asymp : z ∈ asympLocalStableSet f ε x := by
    rwa [← isTwoSidedExpansiveWith_localStableSet_eq_asymp hf hεc x]
  have hzu_asymp : z ∈ asympLocalUnstableSet f ε y := by
    rwa [← isTwoSidedExpansiveWith_localUnstableSet_eq_asymp hf hεc y]
  refine mem_uniformAsympLPSJet_iff.mpr ⟨⟨hzs_asymp, hzu_asymp⟩, fun r hr ↦ ?_⟩
  set m : ℕ := ⌊r⁻¹⌋₊
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hinv_lt : r⁻¹ < ((m + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one r⁻¹
  have hrm_lt : 1 / ((m + 1 : ℕ) : ℝ) < r := by
    rw [div_lt_iff₀ hm_pos]
    have hmul := mul_lt_mul_of_pos_left hinv_lt hr
    rwa [mul_inv_cancel₀ hr.ne'] at hmul
  have hN_le : N m ≤ k r := (hM m).2
  refine ⟨⟨(zpow_mem_stableSet_zpow_iff (k r : ℤ)).mpr hzs_asymp.1, fun j ↦ ?_⟩,
    ⟨(zpow_mem_unstableSet_zpow_iff (-(k r : ℤ))).mpr hzu_asymp.1, fun j ↦ ?_⟩⟩
  · have hjz : (f ^ (j : ℤ)) ((f ^ (k r : ℤ)) z) = (f ^ ((j + k r : ℕ) : ℤ)) z := by
      rw [Nat.cast_add, homeomorph_zpow_add_apply]
    have hjx : (f ^ (j : ℤ)) ((f ^ (k r : ℤ)) x) = (f ^ ((j + k r : ℕ) : ℤ)) x := by
      rw [Nat.cast_add, homeomorph_zpow_add_apply]
    rw [hjz, hjx, dist_comm]
    exact (((hN m (j + k r) (by omega) x).1 z hzs).trans hrm_lt).le
  · have hjz : (f ^ (-(j : ℤ))) ((f ^ (-(k r : ℤ))) z) = (f ^ (-((j + k r : ℕ) : ℤ))) z := by
      rw [← homeomorph_zpow_add_apply, show -(j : ℤ) + -(k r : ℤ) = -((j + k r : ℕ) : ℤ) by omega]
    have hjy : (f ^ (-(j : ℤ))) ((f ^ (-(k r : ℤ))) y) = (f ^ (-((j + k r : ℕ) : ℤ))) y := by
      rw [← homeomorph_zpow_add_apply, show -(j : ℤ) + -(k r : ℤ) = -((j + k r : ℕ) : ℤ) by omega]
    rw [hjz, hjy, dist_comm]
    exact (((hN m (j + k r) (by omega) y).2 z hzu).trans hrm_lt).le

/-- Counterexample showing that unrestricted $\varepsilon > 0$ fails in the uniform
local-product-structure property for expansive homeomorphisms with canonical coordinates: on
`ZMod 2` with the discrete $0$–$1$ metric and $f(x) = x + 1$, at $\varepsilon = 2$ and
$r = 1/2$, we have $1 \in W^s_2(0) \cap W^u_2(0)$ while
$\mathrm{dist}(f^{k_{1/2}}(0), f^{k_{1/2}}(1)) = 1 > 1/2$. -/
theorem exists_isTwoSidedExpansive_hasCanonicalCoordinates_not_hasUniformLocalProductStructure :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (f : X ≃ₜ X),
      Dynamics.IsTwoSidedExpansive f ∧ Dynamics.HasCanonicalCoordinates f ∧
        ¬ HasUniformLocalProductStructure f := by
  let _ : MetricSpace (ZMod 2) := Dynamics.zmodDiscreteMetricSpace 2
  let f : ZMod 2 ≃ₜ ZMod 2 :=
    { toFun := fun x ↦ x + 1
      invFun := fun x ↦ x - 1
      left_inv := fun x ↦ add_sub_cancel_right x 1
      right_inv := fun x ↦ sub_add_cancel x 1
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hdist_le_one : ∀ a b : ZMod 2, dist a b ≤ 1 := fun a b ↦ by
    change (if a = b then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num
  have heq_of_dist_lt_one : ∀ a b : ZMod 2, dist a b < 1 → a = b := fun a b hab ↦ by
    change (if a = b then (0 : ℝ) else 1) < 1 at hab
    by_contra hne
    simp only [hne, ↓reduceIte] at hab
    linarith
  refine ⟨ZMod 2, inferInstance, inferInstance, f, ?_, ?_, ?_⟩
  · refine ⟨1 / 2, by norm_num, fun x y hall ↦ ?_⟩
    have h0 := hall 0
    simp only [zpow_zero, Homeomorph.one_apply] at h0
    exact heq_of_dist_lt_one x y (h0.trans_lt (by norm_num))
  · refine fun ε hε ↦ ⟨1 / 2, by norm_num, fun x y hxy ↦ ?_⟩
    obtain rfl := heq_of_dist_lt_one x y (hxy.trans (by norm_num))
    exact ⟨x, mem_localStableSet_self hε.le x, mem_localUnstableSet_self hε.le x⟩
  · intro hulps
    obtain ⟨δ, hδ, k, _, hprop⟩ := hulps 2 (by norm_num)
    have h00 : dist (0 : ZMod 2) 0 < δ := by simpa only [dist_self] using hδ
    have h1_mem : (1 : ZMod 2) ∈ localStableSet f 2 0 ∩ localUnstableSet f 2 0 :=
      ⟨fun n ↦ (hdist_le_one _ _).trans (by norm_num),
        fun n ↦ (hdist_le_one _ _).trans (by norm_num)⟩
    have hjet := (hprop 0 0 h00).2 h1_mem
    have hcontr := ((mem_uniformAsympLPSJet_iff.mp hjet).2 (1 / 2) (by norm_num)).1.2 0
    simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] at hcontr
    have hne : (f ^ (k (1 / 2) : ℤ)) 0 ≠ (f ^ (k (1 / 2) : ℤ)) 1 :=
      (f ^ (k (1 / 2) : ℤ)).injective.ne (by decide)
    have h1 := heq_of_dist_lt_one _ _ (hcontr.trans_lt (by norm_num))
    exact hne h1

end TopologicallyHyperbolic

/-! ### Expansive non-wandering set and asymptotic expansiveness -/

section NonwanderingAndAsymptoticExpansiveness

private lemma nonwanderingSet_homeomorph_symm {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    nonwanderingSet f.symm = nonwanderingSet f := by
  have hsub : ∀ g : X ≃ₜ X, nonwanderingSet g ⊆ nonwanderingSet g.symm := by
    intro g x hx
    rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff] at hx ⊢
    intro U hU
    obtain ⟨n, hn, y, hyU, hgyU⟩ := hx U hU
    refine ⟨n, hn, g^[n] y, hgyU, ?_⟩
    rw [Set.mem_preimage, ← homeomorph_pow_eq_iterate, ← homeomorph_pow_eq_iterate,
      ← zpow_natCast, ← zpow_natCast, homeomorph_symm_zpow_apply, ← homeomorph_zpow_add_apply,
      neg_add_cancel, zpow_zero, Homeomorph.one_apply]
    exact hyU
  exact Set.Subset.antisymm (hsub f.symm) (hsub f)

private lemma zpow_mem_nonwanderingSet {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {x : X}
    (hx : x ∈ nonwanderingSet f) (m : ℤ) : (f ^ m) x ∈ nonwanderingSet f := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]
    exact (mapsTo_nonwanderingSet f.continuous).iterate n hx
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate]
    have hx' : x ∈ nonwanderingSet f.symm := nonwanderingSet_homeomorph_symm f ▸ hx
    have hmap := (mapsTo_nonwanderingSet f.symm.continuous).iterate (n + 1) hx'
    rwa [nonwanderingSet_homeomorph_symm] at hmap

private lemma accPt_zpow_mem_nonwanderingSet {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}
    (u : X) {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : X}
    (hy : Tendsto (fun j : ℕ ↦ (f ^ (φ j : ℤ)) u) atTop (nhds y)) :
    y ∈ nonwanderingSet f := by
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_isOpen]
  intro U hUo hyU
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (tendsto_nhds.mp hy U hUo hyU)
  have hlt : φ J < φ (J + 1) := hφ (Nat.lt_succ_self J)
  refine ⟨φ (J + 1) - φ J, by omega, (f ^ (φ J : ℤ)) u, hJ J le_rfl, ?_⟩
  rw [Set.mem_preimage, ← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply,
    show ((φ (J + 1) - φ J : ℕ) : ℤ) + (φ J : ℤ) = (φ (J + 1) : ℤ) by omega]
  exact hJ (J + 1) (Nat.le_succ J)

private lemma exists_pseudoOrbit_to_and_from_nonwandering {X : Type*} [MetricSpace X]
    [CompactSpace X] (f : X ≃ₜ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, η < δ ∧ ∀ {u : X}, u ∈ nonwanderingSet f → ∀ {v : X}, dist u v < η →
      (∃ L ≥ 1, ∃ s : ℕ → X, s 0 = v ∧ s L = u ∧
        ∀ j < L, dist (f (s j)) (s (j + 1)) < δ) ∧
      (∃ L ≥ 1, ∃ s : ℕ → X, s 0 = u ∧ s L = v ∧
        ∀ j < L, dist (f (s j)) (s (j + 1)) < δ) := by
  obtain ⟨γ, hγ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ / 2) (half_pos hδ)
  refine ⟨min (γ / 2) (δ / 4), lt_min (half_pos hγ) (by positivity),
    (min_le_right _ _).trans_lt (by linarith), fun {u} hu {v} huv ↦ ?_⟩
  set η : ℝ := min (γ / 2) (δ / 4)
  have hη : 0 < η := lt_min (half_pos hγ) (by positivity)
  obtain ⟨n, hn, q, hqu, hfnqu⟩ := isNonwanderingPt_iff.mp hu
    (Metric.ball u η) (Metric.ball_mem_nhds u hη)
  rw [Metric.mem_ball] at hqu
  rw [Set.mem_preimage, Metric.mem_ball] at hfnqu
  have hdist_vq : dist v q < γ := by
    calc dist v q ≤ dist v u + dist u q := dist_triangle v u q
      _ = dist u v + dist q u := by rw [dist_comm v u, dist_comm u q]
      _ < η + η := add_lt_add huv hqu
      _ ≤ γ / 2 + γ / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = γ := add_halves γ
  have hdist_uq : dist u q < γ := by
    rw [dist_comm]
    exact hqu.trans_le ((min_le_left _ _).trans (half_lt_self hγ).le)
  refine ⟨?_, ?_⟩
  · let s : ℕ → X := fun j ↦ if j = 0 then v else if j = n then u else f^[j] q
    refine ⟨n, hn, s, by simp [s], by simp [s, show n ≠ 0 by omega], fun j hj ↦ ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      simp only [s, ↓reduceIte, zero_add]
      by_cases hn1 : n = 1
      · subst hn1
        simp only [↓reduceIte, Function.iterate_one] at hfnqu ⊢
        calc dist (f v) u ≤ dist (f v) (f q) + dist (f q) u := dist_triangle _ _ _
          _ < δ / 2 + η := add_lt_add (huc hdist_vq) hfnqu
          _ ≤ δ / 2 + δ / 4 := by linarith [min_le_right (γ / 2) (δ / 4)]
          _ < δ := by linarith
      · simp only [show (1 : ℕ) ≠ n by omega, ↓reduceIte, Function.iterate_one]
        exact (huc hdist_vq).trans (half_lt_self hδ)
    · have hj_ne_n : j ≠ n := by omega
      have hsj : s j = f^[j] q := by simp [s, hj0, hj_ne_n]
      rw [hsj]
      by_cases hjn : j + 1 = n
      · simp only [s, show n ≠ 0 by omega, hjn, ↓reduceIte]
        rw [← Function.iterate_succ_apply' f j q, show j.succ = n by omega]
        exact hfnqu.trans_le ((min_le_right (γ / 2) (δ / 4)).trans (by linarith))
      · simp only [s, show j + 1 ≠ 0 by omega, hjn, ↓reduceIte, ← Function.iterate_succ_apply',
          dist_self]
        exact hδ
  · let s : ℕ → X := fun j ↦ if j = 0 then u else if j = n then v else f^[j] q
    refine ⟨n, hn, s, by simp [s], by simp [s, show n ≠ 0 by omega], fun j hj ↦ ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      simp only [s, ↓reduceIte, zero_add]
      by_cases hn1 : n = 1
      · subst hn1
        simp only [↓reduceIte, Function.iterate_one] at hfnqu ⊢
        calc dist (f u) v ≤ dist (f u) (f q) + (dist (f q) u + dist u v) := by
              linarith [dist_triangle (f u) (f q) v, dist_triangle (f q) u v]
          _ < δ / 2 + (η + η) := add_lt_add (huc hdist_uq) (add_lt_add hfnqu huv)
          _ ≤ δ / 2 + (δ / 4 + δ / 4) := by linarith [min_le_right (γ / 2) (δ / 4)]
          _ = δ := by ring
      · simp only [show (1 : ℕ) ≠ n by omega, ↓reduceIte, Function.iterate_one]
        exact (huc hdist_uq).trans (half_lt_self hδ)
    · have hj_ne_n : j ≠ n := by omega
      have hsj : s j = f^[j] q := by simp [s, hj0, hj_ne_n]
      rw [hsj]
      by_cases hjn : j + 1 = n
      · simp only [s, show n ≠ 0 by omega, hjn, ↓reduceIte]
        rw [← Function.iterate_succ_apply' f j q, show j.succ = n by omega]
        calc dist (f^[n] q) v ≤ dist (f^[n] q) u + dist u v := dist_triangle _ _ _
          _ < η + η := add_lt_add hfnqu huv
          _ ≤ δ / 4 + δ / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
          _ < δ := by linarith
      · simp only [s, show j + 1 ≠ 0 by omega, hjn, ↓reduceIte, ← Function.iterate_succ_apply',
          dist_self]
        exact hδ

private lemma exists_pseudoOrbit_return_step {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {z w₀ w₁ : X}, w₀ ∈ nonwanderingSet f → w₁ ∈ nonwanderingSet f →
      dist z w₀ ≤ ε → dist (f z) w₁ ≤ ε →
      ∃ L ≥ 1, ∃ s : ℕ → X, s 0 = w₁ ∧ s L = w₀ ∧
        ∀ j < L, dist (f (s j)) (s (j + 1)) < δ := by
  obtain ⟨η, hη, _, hchain⟩ := exists_pseudoOrbit_to_and_from_nonwandering f (half_pos hδ)
  obtain ⟨γ, hγ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (η / 2) (half_pos hη)
  refine ⟨min (γ / 2) (η / 3), lt_min (half_pos hγ) (by positivity),
    fun {z w₀ w₁} hw₀ hw₁ hzw₀ hfzw₁ ↦ ?_⟩
  have hzw₀_lt : dist z w₀ < γ := hzw₀.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hγ))
  have hfw₀_w₁ : dist (f w₀) w₁ < η := by
    calc dist (f w₀) w₁ ≤ dist (f w₀) (f z) + dist (f z) w₁ := dist_triangle _ _ _
      _ = dist (f z) (f w₀) + dist (f z) w₁ := by rw [dist_comm (f w₀) (f z)]
      _ < η / 2 + η / 3 := add_lt_add_of_lt_of_le (huc hzw₀_lt) (hfzw₁.trans (min_le_right _ _))
      _ < η := by linarith
  have hfw₀_nw : f w₀ ∈ nonwanderingSet f := mapsTo_nonwanderingSet f.continuous hw₀
  obtain ⟨L₁, hL₁, s₁, hs₁0, hs₁L, hs₁step⟩ := (hchain hfw₀_nw hfw₀_w₁).1
  obtain ⟨L₂, hL₂, s₂, hs₂0, hs₂L, hs₂step⟩ := (hchain hw₀ (dist_self w₀ ▸ hη)).1
  let s : ℕ → X := fun j ↦ if j < L₁ then s₁ j else s₂ (j - L₁ + 1)
  refine ⟨L₁ - 1 + L₂, by omega, s, by simp [s, show 0 < L₁ by omega, hs₁0], ?_, fun j hj ↦ ?_⟩
  · simp only [s, show ¬ (L₁ - 1 + L₂ < L₁) by omega, ↓reduceIte,
      show L₁ - 1 + L₂ - L₁ + 1 = L₂ by omega, hs₂L]
  · by_cases hj_lt : j + 1 < L₁
    · rw [show s j = s₁ j from ite_eq_left_iff.mpr (by omega),
        show s (j + 1) = s₁ (j + 1) from ite_eq_left_iff.mpr (by omega)]
      exact (hs₁step j (by omega)).trans (half_lt_self hδ)
    · by_cases hj_eq : j + 1 = L₁
      · have hsj : s j = s₁ j := ite_eq_left_iff.mpr (by omega)
        have hsj1 : s (j + 1) = s₂ 1 := by
          rw [hj_eq]
          simp only [s, lt_irrefl, ↓reduceIte, Nat.sub_self, zero_add]
        rw [hsj, hsj1]
        have hstep1 := hs₁step j (by omega)
        rw [hj_eq, hs₁L] at hstep1
        have hstep2 := hs₂step 0 hL₂
        rw [hs₂0, zero_add] at hstep2
        linarith [dist_triangle (f (s₁ j)) (f w₀) (s₂ 1)]
      · rw [show s j = s₂ (j - L₁ + 1) from ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          show s (j + 1) = s₂ (j - L₁ + 1 + 1) from by
            simp only [s, show ¬ (j + 1 < L₁) by omega, ↓reduceIte,
              show j + 1 - L₁ + 1 = j - L₁ + 1 + 1 by omega]]
        exact (hs₂step (j - L₁ + 1) (by omega)).trans (half_lt_self hδ)

private lemma exists_pseudoOrbit_return_interval {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (z : X) (w : ℤ → X), (∀ m : ℤ, w m ∈ nonwanderingSet f) →
      (∀ m : ℤ, dist ((f ^ m) z) (w m) ≤ ε) →
      ∀ M : ℕ, ∃ L ≥ 1, ∃ s : ℕ → X, s 0 = w (M : ℤ) ∧ s L = w (-(M : ℤ)) ∧
        ∀ j < L, dist (f (s j)) (s (j + 1)) < δ := by
  obtain ⟨η, hη, _, hchain⟩ := exists_pseudoOrbit_to_and_from_nonwandering f hδ
  obtain ⟨ε, hε, hstep⟩ := exists_pseudoOrbit_return_step f hδ
  refine ⟨ε, hε, fun z w hw hzw M ↦ ?_⟩
  have hback : ∀ d : ℕ, ∃ L ≥ 1, ∃ s : ℕ → X, s 0 = w (M : ℤ) ∧ s L = w ((M : ℤ) - (d : ℤ)) ∧
      ∀ j < L, dist (f (s j)) (s (j + 1)) < δ := by
    intro d
    induction d with
    | zero =>
      obtain ⟨L, hL, s, hs0, hsL, hsstep⟩ :=
        (hchain (hw (M : ℤ)) (dist_self (w (M : ℤ)) ▸ hη)).1
      refine ⟨L, hL, s, hs0, ?_, hsstep⟩
      simpa only [Nat.cast_zero, sub_zero] using hsL
    | succ d ih =>
      obtain ⟨L₁, hL₁, s₁, hs₁0, hs₁L, hs₁step⟩ := ih
      have h1 :
          dist ((f ^ ((M : ℤ) - ((d + 1 : ℕ) : ℤ))) z) (w ((M : ℤ) - ((d + 1 : ℕ) : ℤ))) ≤ ε :=
        hzw _
      have h2 : dist (f ((f ^ ((M : ℤ) - ((d + 1 : ℕ) : ℤ))) z)) (w ((M : ℤ) - (d : ℤ))) ≤ ε := by
        have hf1 : ∀ x : X, f x = (f ^ (1 : ℤ)) x := fun x ↦ (zpow_one f).symm ▸ rfl
        rw [hf1, ← homeomorph_zpow_add_apply,
          show (1 : ℤ) + ((M : ℤ) - ((d + 1 : ℕ) : ℤ)) = (M : ℤ) - (d : ℤ) by omega]
        exact hzw _
      obtain ⟨L₂, hL₂, s₂, hs₂0, hs₂L, hs₂step⟩ := hstep (hw _) (hw _) h1 h2
      let t : ℕ → X := fun j ↦ if j ≤ L₁ then s₁ j else s₂ (j - L₁)
      refine ⟨L₁ + L₂, by omega, t, by simp [t, hs₁0], ?_, fun j hj ↦ ?_⟩
      · simp only [t, show ¬ (L₁ + L₂ ≤ L₁) by omega, ↓reduceIte, Nat.add_sub_cancel_left, hs₂L]
      · by_cases hj_lt : j < L₁
        · rw [show t j = s₁ j from ite_eq_left_iff.mpr (by omega),
            show t (j + 1) = s₁ (j + 1) from ite_eq_left_iff.mpr (by omega)]
          exact hs₁step j hj_lt
        · by_cases hj_eq : j = L₁
          · subst hj_eq
            rw [show t j = s₁ j from ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
              show t (j + 1) = s₂ 1 from by
                simp only [t, show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, Nat.add_sub_cancel_left],
              hs₁L, ← hs₂0]
            exact hs₂step 0 hL₂
          · rw [show t j = s₂ (j - L₁) from ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
              show t (j + 1) = s₂ (j - L₁ + 1) from by
                simp only [t, show ¬ (j + 1 ≤ L₁) by omega, ↓reduceIte,
                  show j + 1 - L₁ = j - L₁ + 1 by omega]]
            exact hs₂step (j - L₁) (by omega)
  obtain ⟨L, hL, s, hs0, hsL, hsstep⟩ := hback (2 * M)
  rw [show (M : ℤ) - ((2 * M : ℕ) : ℤ) = -(M : ℤ) by omega] at hsL
  exact ⟨L, hL, s, hs0, hsL, hsstep⟩

private lemma exists_periodic_nonwandering_shadow_segment {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hshad : Dynamics.HasTwoSidedShadowing f) {c : ℝ} (hc : 0 < c)
    (hexp : ∀ ⦃x y : X⦄, x ∈ nonwanderingSet f → y ∈ nonwanderingSet f →
      (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y) :
    ∃ ε > 0, ∀ z : X, (∀ m : ℤ, ∃ w ∈ nonwanderingSet f, dist ((f ^ m) z) w ≤ ε) →
      ∀ M : ℕ, ∃ (y : X) (P : ℕ), y ∈ nonwanderingSet f ∧ 2 * M + 1 ≤ P ∧
        (f ^ (P : ℤ)) y = y ∧ ∀ k : ℤ, -(M : ℤ) ≤ k → k ≤ (M : ℤ) →
          dist ((f ^ k) y) ((f ^ k) z) ≤ c / 3 := by
  obtain ⟨δ₀, hδ₀, hshad₀⟩ := hshad (c / 3) (by positivity)
  obtain ⟨ε₁, hε₁, huc₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ₀ / 3) (by positivity)
  obtain ⟨ε₀, hε₀, hret⟩ := exists_pseudoOrbit_return_interval f (by positivity : 0 < δ₀ / 3)
  let ε : ℝ := min ε₀ (min (ε₁ / 2) (δ₀ / 3))
  have hε : 0 < ε := lt_min hε₀ (lt_min (half_pos hε₁) (by positivity))
  refine ⟨ε, hε, fun z hclose M ↦ ?_⟩
  choose w hw hzw using hclose
  obtain ⟨L, hL, s, hs0, hsL, hsstep⟩ :=
    hret z w hw (fun m ↦ (hzw m).trans (min_le_left _ _)) M
  let P : ℕ := 2 * M + L
  have hP_ge : 2 * M + 1 ≤ P := by omega
  have hP_pos : (0 : ℤ) < P := by omega
  let base : ℕ → X := fun idx ↦
    if idx ≤ 2 * M then (f ^ (-(M : ℤ) + (idx : ℤ))) z else s (idx - 2 * M)
  let ξ : ℤ → X := fun n ↦ base ((n + (M : ℤ)) % (P : ℤ)).toNat
  have hidx_mod : ∀ idx : ℕ, idx < P →
      ((((idx : ℤ) - (M : ℤ)) + (M : ℤ)) % (P : ℤ)).toNat = idx := by
    intro idx hidx
    have h1 : ((idx : ℤ) - (M : ℤ)) + (M : ℤ) = (idx : ℤ) := by omega
    rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg idx) (Nat.cast_lt.mpr hidx), Int.toNat_natCast]
  have hξ_eq_base : ∀ idx : ℕ, idx < P → ξ ((idx : ℤ) - (M : ℤ)) = base idx := fun idx hidx ↦ by
    dsimp only [ξ]
    rw [hidx_mod idx hidx]
  have hξ_per : ∀ n : ℤ, ξ (n + (P : ℤ)) = ξ n := fun n ↦ by
    dsimp only [ξ]
    rw [show n + (P : ℤ) + (M : ℤ) = (n + (M : ℤ)) + (P : ℤ) by omega, Int.add_emod_right]
  have hξ_po : Dynamics.IsTwoSidedPseudoOrbit f δ₀ ξ := by
    refine ⟨hδ₀, fun n ↦ ?_⟩
    set r : ℕ := ((n + (M : ℤ)) % (P : ℤ)).toNat
    have hr_cast : (r : ℤ) = (n + (M : ℤ)) % (P : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hP_pos.ne')
    have hr_lt : r < P := Int.ofNat_lt.mp (hr_cast.symm ▸ Int.emod_lt_of_pos _ hP_pos)
    have hξn : ξ n = base r := by dsimp only [ξ]
    have hξn1 : ξ (n + 1) = base ((r + 1) % P) := by
      dsimp only [ξ]
      have hmod1 : (n + 1 + (M : ℤ)) % (P : ℤ) = (((r + 1) % P : ℕ) : ℤ) := by
        have h1 : (n + 1 + (M : ℤ)) % (P : ℤ) = ((r : ℤ) + 1) % (P : ℤ) := by
          rw [show n + 1 + (M : ℤ) = (n + (M : ℤ)) + 1 by omega,
            Int.add_emod (n + (M : ℤ)) 1 (P : ℤ), ← hr_cast,
            Int.add_emod (r : ℤ) 1 (P : ℤ),
            Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr hr_lt)]
        rw [h1]
        by_cases hr1 : r + 1 < P
        · rw [Nat.mod_eq_of_lt hr1, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        · have hrP : r + 1 = P := by omega
          rw [hrP, Nat.mod_self, show (r : ℤ) + 1 = (P : ℤ) by omega, Int.emod_self]
          rfl
      rw [hmod1, Int.toNat_natCast]
    rw [hξn, hξn1]
    have hzw_eps1 : ∀ m : ℤ, dist ((f ^ m) z) (w m) < ε₁ := fun m ↦ by
      have h1 := (hzw m).trans ((min_le_right ε₀ (min (ε₁ / 2) (δ₀ / 3))).trans
        (min_le_left (ε₁ / 2) (δ₀ / 3)))
      linarith
    have hzw_d3 : ∀ m : ℤ, dist ((f ^ m) z) (w m) ≤ δ₀ / 3 := fun m ↦
      (hzw m).trans ((min_le_right _ _).trans (min_le_right _ _))
    by_cases hr_lt_2M : r < 2 * M
    · have h1 : base r = (f ^ (-(M : ℤ) + (r : ℤ))) z := ite_eq_left_iff.mpr (by omega)
      have hmod : (r + 1) % P = r + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : base ((r + 1) % P) = (f ^ (-(M : ℤ) + ((r + 1 : ℕ) : ℤ))) z := by
        rw [hmod]
        exact ite_eq_left_iff.mpr (by omega)
      have hf1 : ∀ x : X, f x = (f ^ (1 : ℤ)) x := fun x ↦ (zpow_one f).symm ▸ rfl
      rw [h1, h2, hf1, ← homeomorph_zpow_add_apply,
        show (1 : ℤ) + (-(M : ℤ) + (r : ℤ)) = -(M : ℤ) + ((r + 1 : ℕ) : ℤ) by omega, dist_self]
      exact hδ₀
    · by_cases hr_last : r + 1 = P
      · have hmod : (r + 1) % P = 0 := by rw [hr_last, Nat.mod_self]
        have h2 : base ((r + 1) % P) = (f ^ (-(M : ℤ))) z := by
          rw [hmod]
          simp only [base, Nat.zero_le, ↓reduceIte, Nat.cast_zero, add_zero]
        rw [h2]
        by_cases hr_eq_2M : r = 2 * M
        · have h1 : base r = (f ^ (M : ℤ)) z := by
            rw [hr_eq_2M]
            simp only [base, le_rfl, ↓reduceIte,
              show -(M : ℤ) + ((2 * M : ℕ) : ℤ) = (M : ℤ) by omega]
          have hL1 : L = 1 := by omega
          have hs1 : s 1 = w (-(M : ℤ)) := by rw [← hL1, hsL]
          have hstep0 := hsstep 0 (by omega)
          rw [zero_add, hs1] at hstep0
          rw [h1]
          have hfc1 := huc₁ (hzw_eps1 (M : ℤ))
          rw [← hs0] at hfc1
          have htri1 := dist_triangle (f ((f ^ (M : ℤ)) z)) (f (s 0)) (w (-(M : ℤ)))
          have htri2 := dist_triangle (f ((f ^ (M : ℤ)) z)) (w (-(M : ℤ))) ((f ^ (-(M : ℤ))) z)
          have hzw_neg := hzw_d3 (-(M : ℤ))
          rw [dist_comm] at hzw_neg
          linarith
        · have h1 : base r = s (r - 2 * M) :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
          rw [h1]
          have hsub : r - 2 * M + 1 = L := by omega
          have hstep0 := hsstep (r - 2 * M) (by omega)
          rw [hsub, hsL] at hstep0
          have hzw_neg := hzw_d3 (-(M : ℤ))
          rw [dist_comm] at hzw_neg
          linarith [dist_triangle (f (s (r - 2 * M))) (w (-(M : ℤ))) ((f ^ (-(M : ℤ))) z)]
      · have hmod : (r + 1) % P = r + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hr_eq_2M : r = 2 * M
        · have h1 : base r = (f ^ (M : ℤ)) z := by
            rw [hr_eq_2M]
            simp only [base, le_rfl, ↓reduceIte,
              show -(M : ℤ) + ((2 * M : ℕ) : ℤ) = (M : ℤ) by omega]
          have h2 : base ((r + 1) % P) = s 1 := by
            rw [hmod, hr_eq_2M]
            simp only [base, show ¬ (2 * M + 1 ≤ 2 * M) by omega, ↓reduceIte,
              Nat.add_sub_cancel_left]
          rw [h1, h2]
          have hfc1 := huc₁ (hzw_eps1 (M : ℤ))
          rw [← hs0] at hfc1
          have hstep0 := hsstep 0 hL
          rw [zero_add] at hstep0
          linarith [dist_triangle (f ((f ^ (M : ℤ)) z)) (f (s 0)) (s 1)]
        · have h1 : base r = s (r - 2 * M) :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
          have h2 : base ((r + 1) % P) = s (r - 2 * M + 1) := by
            rw [hmod]
            simp only [base, show ¬ (r + 1 ≤ 2 * M) by omega, ↓reduceIte,
              show r + 1 - 2 * M = r - 2 * M + 1 by omega]
          rw [h1, h2]
          have hstep0 := hsstep (r - 2 * M) (by omega)
          linarith
  obtain ⟨u, _, hu⟩ := hshad₀ ξ hξ_po
  obtain ⟨y, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun j : ℕ ↦ (f ^ ((j * P : ℕ) : ℤ)) u)
      (fun _ ↦ Set.mem_univ _)
  have hmul_mono : StrictMono (fun j : ℕ ↦ φ j * P) := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_right (hφ_mono hab) (by omega)
  have hy_nw : y ∈ nonwanderingSet f :=
    accPt_zpow_mem_nonwanderingSet u hmul_mono hφ_tend
  have hy_shad : ∀ n : ℤ, dist ((f ^ n) y) (ξ n) ≤ c / 3 := by
    intro n
    have hcont : Continuous fun x : X ↦ dist ((f ^ n) x) (ξ n) :=
      (f ^ n).continuous.dist continuous_const
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) (Eventually.of_forall fun j ↦ ?_)
    have hper_j : ξ (n + ((φ j * P : ℕ) : ℤ)) = ξ n := by
      induction φ j with
      | zero => simp
      | succ q ih =>
        rw [show (((q + 1) * P : ℕ) : ℤ) = ((q * P : ℕ) : ℤ) + (P : ℤ) by push_cast; ring,
          ← add_assoc, hξ_per, ih]
    dsimp only [Function.comp_apply]
    rw [← homeomorph_zpow_add_apply, ← hper_j]
    exact (hu _).le
  have hy_per : (f ^ (P : ℤ)) y = y := by
    refine hexp (zpow_mem_nonwanderingSet hy_nw (P : ℤ)) hy_nw fun n ↦ ?_
    rw [← homeomorph_zpow_add_apply]
    have h1 := hy_shad (n + (P : ℤ))
    rw [hξ_per] at h1
    linarith [dist_triangle_right ((f ^ (n + (P : ℤ))) y) ((f ^ n) y) (ξ n), hy_shad n]
  refine ⟨y, P, hy_nw, hP_ge, hy_per, fun k hk_lo hk_hi ↦ ?_⟩
  set idx : ℕ := (k + (M : ℤ)).toNat
  have hidx_cast : (idx : ℤ) = k + (M : ℤ) := Int.toNat_of_nonneg (by omega)
  have hidx_lt : idx < P := by omega
  have hk_eq : k = (idx : ℤ) - (M : ℤ) := by omega
  have hξk : ξ k = (f ^ k) z := by
    conv_lhs => rw [hk_eq]
    rw [hξ_eq_base idx hidx_lt]
    simp only [base, show idx ≤ 2 * M by omega, ↓reduceIte,
      show -(M : ℤ) + (idx : ℤ) = k by omega]
  rw [← hξk]
  exact hy_shad k

private lemma tendsto_zpow_dist_zero_of_expansive {X : Type*} [MetricSpace X] [CompactSpace X]
    {g : X ≃ₜ X} {c : ℝ} (hc : 0 < c)
    (hexp : ∀ ⦃x y : X⦄, x ∈ nonwanderingSet g → y ∈ nonwanderingSet g →
      (∀ n : ℤ, dist ((g ^ n) x) ((g ^ n) y) ≤ c) → x = y)
    {y z : X} (hyz : ∀ k : ℤ, dist ((g ^ k) y) ((g ^ k) z) ≤ c / 3) :
    Tendsto (fun n : ℕ ↦ dist ((g ^ (n : ℤ)) y) ((g ^ (n : ℤ)) z)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  by_contra! hcontra
  choose ψ hψ_ge hψ_dist using hcontra
  set α : ℕ → ℕ := Nat.rec (ψ 0) fun m prev ↦ ψ (prev + 1)
  have hα0 : α 0 = ψ 0 := rfl
  have hα_succ : ∀ m : ℕ, α (m + 1) = ψ (α m + 1) := fun _ ↦ rfl
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun m ↦ by
    have h1 : α m + 1 ≤ ψ (α m + 1) := hψ_ge (α m + 1)
    rw [hα_succ]
    omega
  have hα_dist : ∀ m : ℕ, η ≤ dist ((g ^ (α m : ℤ)) y) ((g ^ (α m : ℤ)) z) := by
    intro m
    cases m with
    | zero =>
      have h0 := hψ_dist 0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
      rw [hα0]
      exact h0
    | succ m =>
      have h0 := hψ_dist (α m + 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
      rw [hα_succ m]
      exact h0
  obtain ⟨⟨p, q⟩, -, β, hβ_mono, hβ_tend⟩ :=
    isCompact_univ.tendsto_subseq
      (x := fun m : ℕ ↦ ((g ^ Int.ofNat (α m)) y, (g ^ Int.ofNat (α m)) z))
      (fun _ ↦ Set.mem_univ _)
  have hp_tend : Tendsto (fun j : ℕ ↦ (g ^ Int.ofNat ((α ∘ β) j)) y) atTop (nhds p) :=
    continuous_fst.continuousAt.tendsto.comp hβ_tend
  have hq_tend : Tendsto (fun j : ℕ ↦ (g ^ Int.ofNat ((α ∘ β) j)) z) atTop (nhds q) :=
    continuous_snd.continuousAt.tendsto.comp hβ_tend
  have hp_nw : p ∈ nonwanderingSet g :=
    accPt_zpow_mem_nonwanderingSet y (hα_mono.comp hβ_mono) hp_tend
  have hq_nw : q ∈ nonwanderingSet g :=
    accPt_zpow_mem_nonwanderingSet z (hα_mono.comp hβ_mono) hq_tend
  have hpq_eq : p = q := by
    refine hexp hp_nw hq_nw fun n ↦ ?_
    have hcont : Continuous fun r : X × X ↦ dist ((g ^ n) r.1) ((g ^ n) r.2) :=
      ((g ^ n).continuous.comp continuous_fst).dist ((g ^ n).continuous.comp continuous_snd)
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hβ_tend) (Eventually.of_forall fun j ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
    exact (hyz (n + Int.ofNat (α (β j)))).trans (by linarith)
  have hdist_lim : Tendsto
      (fun j : ℕ ↦ dist ((g ^ Int.ofNat (α (β j))) y) ((g ^ Int.ofNat (α (β j))) z))
      atTop (nhds (dist p q)) :=
    (continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hβ_tend
  have hge : η ≤ dist p q :=
    ge_of_tendsto hdist_lim (Eventually.of_forall fun j ↦ hα_dist (β j))
  rw [hpq_eq, dist_self] at hge
  linarith

private lemma local_maximal_nonwanderingSet {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (hshad : Dynamics.HasTwoSidedShadowing f) {c : ℝ} (hc : 0 < c)
    (hexp : ∀ ⦃x y : X⦄, x ∈ nonwanderingSet f → y ∈ nonwanderingSet f →
      (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y) :
    ∃ ε > 0, ∀ z : X, (∀ m : ℤ, ∃ w ∈ nonwanderingSet f, dist ((f ^ m) z) w ≤ ε) →
      z ∈ nonwanderingSet f := by
  obtain ⟨ε₀, hε₀, hseg⟩ := exists_periodic_nonwandering_shadow_segment hshad hc hexp
  refine ⟨ε₀, hε₀, fun z hclose ↦ ?_⟩
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_isOpen]
  intro U hUo hzU
  obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hUo z hzU
  obtain ⟨δ₁, hδ₁, hshad₁⟩ := hshad (min (ρ / 2) (c / 6)) (lt_min (half_pos hρ) (by positivity))
  choose ySeq PSeq hy_nw hP_ge hy_per hy_close using fun M : ℕ ↦ hseg z hclose M
  obtain ⟨y_star, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := ySeq) (fun _ ↦ Set.mem_univ _)
  have hy_star_nw : y_star ∈ nonwanderingSet f :=
    (isClosed_nonwanderingSet (⇑f)).mem_of_tendsto hφ_tend
      (Eventually.of_forall fun j ↦ hy_nw (φ j))
  have hy_star_close_z : ∀ k : ℤ, dist ((f ^ k) y_star) ((f ^ k) z) ≤ c / 3 := fun k ↦ by
    have hcont : Continuous fun x : X ↦ dist ((f ^ k) x) ((f ^ k) z) :=
      (f ^ k).continuous.dist continuous_const
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) ?_
    filter_upwards [eventually_ge_atTop k.natAbs] with j hj
    have hle : k.natAbs ≤ φ j := hj.trans (hφ_mono.id_le j)
    have habs : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    exact hy_close (φ j) k (by omega) (by omega)
  have hfwd_zero : Tendsto (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) y_star) ((f ^ (n : ℤ)) z))
      atTop (nhds 0) :=
    tendsto_zpow_dist_zero_of_expansive hc hexp hy_star_close_z
  have hbwd_zero : Tendsto (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) y_star) ((f ^ (-(n : ℤ))) z))
      atTop (nhds 0) := by
    have hexp_symm : ∀ ⦃x y : X⦄, x ∈ nonwanderingSet f.symm → y ∈ nonwanderingSet f.symm →
        (∀ n : ℤ, dist ((f.symm ^ n) x) ((f.symm ^ n) y) ≤ c) → x = y := by
      intro x y hx hy hdist
      rw [nonwanderingSet_homeomorph_symm] at hx hy
      refine hexp hx hy fun n ↦ ?_
      have h1 := hdist (-n)
      rwa [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply, neg_neg] at h1
    have hclose_symm : ∀ k : ℤ, dist ((f.symm ^ k) y_star) ((f.symm ^ k) z) ≤ c / 3 := fun k ↦ by
      rw [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply]
      exact hy_star_close_z (-k)
    simpa only [homeomorph_symm_zpow_apply] using
      tendsto_zpow_dist_zero_of_expansive hc hexp_symm hclose_symm
  obtain ⟨N_f, hN_f⟩ := Metric.tendsto_atTop.mp hfwd_zero (δ₁ / 2) (half_pos hδ₁)
  obtain ⟨N_b, hN_b⟩ := Metric.tendsto_atTop.mp hbwd_zero (δ₁ / 2) (half_pos hδ₁)
  set N₁ : ℕ := max N_f N_b
  have hstar_fwd :
      dist ((f ^ ((N₁ + 1 : ℕ) : ℤ)) y_star) ((f ^ ((N₁ + 1 : ℕ) : ℤ)) z) < δ₁ / 2 := by
    have h0 := hN_f (N₁ + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
  have hstar_bwd :
      dist ((f ^ (-((N₁ : ℕ) : ℤ))) y_star) ((f ^ (-((N₁ : ℕ) : ℤ))) z) < δ₁ / 2 := by
    have h0 := hN_b N₁ (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
  have hev_fwd : ∀ᶠ j in atTop,
      dist ((f ^ ((N₁ + 1 : ℕ) : ℤ)) (ySeq (φ j))) ((f ^ ((N₁ + 1 : ℕ) : ℤ)) y_star) < δ₁ / 2 :=
    Metric.tendsto_nhds.mp ((f ^ ((N₁ + 1 : ℕ) : ℤ)).continuous.continuousAt.tendsto.comp hφ_tend)
      (δ₁ / 2) (half_pos hδ₁)
  have hev_bwd : ∀ᶠ j in atTop,
      dist ((f ^ (-((N₁ : ℕ) : ℤ))) (ySeq (φ j))) ((f ^ (-((N₁ : ℕ) : ℤ))) y_star) < δ₁ / 2 :=
    Metric.tendsto_nhds.mp ((f ^ (-((N₁ : ℕ) : ℤ))).continuous.continuousAt.tendsto.comp hφ_tend)
      (δ₁ / 2) (half_pos hδ₁)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hev_fwd.and (hev_bwd.and (eventually_ge_atTop (N₁ + 2))))
  obtain ⟨hJ_fwd, hJ_bwd, hJ_ge⟩ := hJ J le_rfl
  set M : ℕ := φ J
  have hM_ge : N₁ + 2 ≤ M := hJ_ge.trans (hφ_mono.id_le J)
  set y : X := ySeq M
  set P : ℕ := PSeq M
  have hP_ge_M : 2 * M + 1 ≤ P := hP_ge M
  have hP_pos : (0 : ℤ) < (P : ℤ) := by omega
  have hy_per_M : (f ^ (P : ℤ)) y = y := hy_per M
  have hclose_N1_succ : dist ((f ^ ((N₁ + 1 : ℕ) : ℤ)) y) ((f ^ ((N₁ + 1 : ℕ) : ℤ)) z) < δ₁ := by
    linarith [dist_triangle ((f ^ ((N₁ + 1 : ℕ) : ℤ)) y) ((f ^ ((N₁ + 1 : ℕ) : ℤ)) y_star)
      ((f ^ ((N₁ + 1 : ℕ) : ℤ)) z)]
  have hclose_neg_N1 : dist ((f ^ (-((N₁ : ℕ) : ℤ))) y) ((f ^ (-((N₁ : ℕ) : ℤ))) z) < δ₁ := by
    linarith [dist_triangle ((f ^ (-((N₁ : ℕ) : ℤ))) y) ((f ^ (-((N₁ : ℕ) : ℤ))) y_star)
      ((f ^ (-((N₁ : ℕ) : ℤ))) z)]
  let ζ : ℤ → X := fun n ↦
    let r : ℤ := (n + (N₁ : ℤ)) % (P : ℤ)
    if r ≤ 2 * (N₁ : ℤ) then (f ^ (r - (N₁ : ℤ))) z else (f ^ (r - (N₁ : ℤ))) y
  have hζ_per : ∀ n : ℤ, ζ (n + (P : ℤ)) = ζ n := fun n ↦ by
    dsimp only [ζ]
    rw [show n + (P : ℤ) + (N₁ : ℤ) = (n + (N₁ : ℤ)) + (P : ℤ) by omega, Int.add_emod_right]
  have hN1_le_M : N₁ ≤ M := by
    dsimp only [N₁, M]
    have := hφ_mono.id_le J
    omega
  have hζ0 : ζ 0 = z := by
    dsimp only [ζ]
    have hmod : (0 + (N₁ : ℤ)) % (P : ℤ) = (N₁ : ℤ) := by
      rw [zero_add]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg N₁) (by omega)
    simp only [hmod, show (N₁ : ℤ) ≤ 2 * (N₁ : ℤ) by omega, ↓reduceIte, sub_self, zpow_zero,
      Homeomorph.one_apply]
  have hζ_po : Dynamics.IsTwoSidedPseudoOrbit f δ₁ ζ := by
    refine ⟨hδ₁, fun n ↦ ?_⟩
    set r : ℤ := (n + (N₁ : ℤ)) % (P : ℤ)
    have hr_lo : 0 ≤ r := Int.emod_nonneg _ hP_pos.ne'
    have hr_hi : r < (P : ℤ) := Int.emod_lt_of_pos _ hP_pos
    have hζn : ζ n = if r ≤ 2 * (N₁ : ℤ) then (f ^ (r - (N₁ : ℤ))) z else (f ^ (r - (N₁ : ℤ))) y :=
      rfl
    have hmod1 : (n + 1 + (N₁ : ℤ)) % (P : ℤ) = (r + 1) % (P : ℤ) := by
      rw [show n + 1 + (N₁ : ℤ) = (n + (N₁ : ℤ)) + 1 by omega,
        Int.add_emod (n + (N₁ : ℤ)) 1 (P : ℤ),
        Int.add_emod r 1 (P : ℤ),
        Int.emod_eq_of_lt hr_lo hr_hi]
    have hζn1 : ζ (n + 1) =
        if (r + 1) % (P : ℤ) ≤ 2 * (N₁ : ℤ) then (f ^ ((r + 1) % (P : ℤ) - (N₁ : ℤ))) z
        else (f ^ ((r + 1) % (P : ℤ) - (N₁ : ℤ))) y := by
      dsimp only [ζ]
      rw [hmod1]
    have hf1 : ∀ x : X, f x = (f ^ (1 : ℤ)) x := fun x ↦ (zpow_one f).symm ▸ rfl
    rw [hζn, hζn1]
    by_cases hr_lt : r < 2 * (N₁ : ℤ)
    · have hmod_eq : (r + 1) % (P : ℤ) = r + 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hmod_eq, show r ≤ 2 * (N₁ : ℤ) by omega, show r + 1 ≤ 2 * (N₁ : ℤ) by omega,
        ↓reduceIte]
      rw [hf1, ← homeomorph_zpow_add_apply,
        show (1 : ℤ) + (r - (N₁ : ℤ)) = r + 1 - (N₁ : ℤ) by omega, dist_self]
      exact hδ₁
    · by_cases hr_eq : r = 2 * (N₁ : ℤ)
      · rw [hr_eq]
        have hmod_eq : (2 * (N₁ : ℤ) + 1) % (P : ℤ) = 2 * (N₁ : ℤ) + 1 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        simp only [hmod_eq, show 2 * (N₁ : ℤ) ≤ 2 * (N₁ : ℤ) by omega,
          show ¬ (2 * (N₁ : ℤ) + 1 ≤ 2 * (N₁ : ℤ)) by omega, ↓reduceIte]
        rw [hf1, ← homeomorph_zpow_add_apply,
          show (1 : ℤ) + (2 * (N₁ : ℤ) - (N₁ : ℤ)) = ((N₁ + 1 : ℕ) : ℤ) by omega,
          show 2 * (N₁ : ℤ) + 1 - (N₁ : ℤ) = ((N₁ + 1 : ℕ) : ℤ) by omega, dist_comm]
        exact hclose_N1_succ
      · by_cases hr_last : r + 1 = (P : ℤ)
        · have hmod_eq : (r + 1) % (P : ℤ) = 0 := by rw [hr_last, Int.emod_self]
          simp only [hmod_eq, show ¬ (r ≤ 2 * (N₁ : ℤ)) by omega,
            show (0 : ℤ) ≤ 2 * (N₁ : ℤ) by omega, ↓reduceIte, zero_sub]
          rw [hf1, ← homeomorph_zpow_add_apply,
            show (1 : ℤ) + (r - (N₁ : ℤ)) = (-((N₁ : ℕ) : ℤ)) + (P : ℤ) by omega,
            homeomorph_zpow_add_apply, hy_per_M]
          exact hclose_neg_N1
        · have hmod_eq : (r + 1) % (P : ℤ) = r + 1 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          simp only [hmod_eq, show ¬ (r ≤ 2 * (N₁ : ℤ)) by omega,
            show ¬ (r + 1 ≤ 2 * (N₁ : ℤ)) by omega, ↓reduceIte]
          rw [hf1, ← homeomorph_zpow_add_apply,
            show (1 : ℤ) + (r - (N₁ : ℤ)) = r + 1 - (N₁ : ℤ) by omega, dist_self]
          exact hδ₁
  obtain ⟨p, _, hp⟩ := hshad₁ ζ hζ_po
  refine ⟨P, by omega, p, hballU ?_, hballU ?_⟩
  · rw [Metric.mem_ball]
    have hp0 := hp 0
    rw [zpow_zero, Homeomorph.one_apply, hζ0] at hp0
    exact hp0.trans_le ((min_le_left _ _).trans_lt (half_lt_self hρ)).le
  · rw [Metric.mem_ball, ← homeomorph_zpow_natCast_eq_iterate]
    have hpP := hp (P : ℤ)
    have hζP : ζ (P : ℤ) = z := by
      have h0P : (P : ℤ) = 0 + (P : ℤ) := (zero_add _).symm
      rw [h0P, hζ_per, hζ0]
    rw [hζP] at hpP
    exact hpP.trans_le ((min_le_left _ _).trans_lt (half_lt_self hρ)).le

private lemma hasTwoSidedShadowing_expansiveNonwandering_forward_contraction {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} (hshad : Dynamics.HasTwoSidedShadowing f)
    {c : ℝ} (hc : 0 < c)
    (hexp : ∀ ⦃x y : X⦄, x ∈ nonwanderingSet f → y ∈ nonwanderingSet f →
      (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y) :
    ∃ ε > 0, ∀ r > 0, ∃ k : ℕ, ∀ x ∈ nonwanderingSet f, ∀ n ≥ k,
      (f ^ (n : ℤ)) '' Dynamics.localStableSet f ε x ⊆
        Dynamics.localStableSet f r ((f ^ (n : ℤ)) x) := by
  obtain ⟨ε₀, hε₀, hlocmax⟩ := local_maximal_nonwanderingSet hshad hc hexp
  let ε : ℝ := min ε₀ (c / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hc)
  refine ⟨ε, hε, fun r hr ↦ ?_⟩
  by_contra! hcontra
  choose xSeq hx_all using hcontra
  have hxSeq : ∀ m : ℕ, xSeq m ∈ nonwanderingSet f := fun m ↦ (hx_all m).1
  choose nSeq hnSeq hySeq using fun m ↦ (hx_all m).2
  have hwSeq : ∀ m : ℕ, ∃ (w : X) (k : ℕ), m ≤ k ∧ w ∈ Dynamics.localStableSet f ε (xSeq m) ∧
      r < dist ((f ^ (k : ℤ)) (xSeq m)) ((f ^ (k : ℤ)) w) := by
    intro m
    have hsub := hySeq m
    rw [Set.not_subset] at hsub
    obtain ⟨_, ⟨w, hw, rfl⟩, hnot⟩ := hsub
    rw [mem_localStableSet_iff] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    refine ⟨w, j + nSeq m, by have := hnSeq m; omega, hw, ?_⟩
    rw [Nat.cast_add, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
    exact hj
  choose wSeq kSeq hkSeq hw_mem hdist_gt using hwSeq
  obtain ⟨⟨x, y⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq
      (x := fun m : ℕ ↦ ((f ^ (kSeq m : ℤ)) (xSeq m), (f ^ (kSeq m : ℤ)) (wSeq m)))
      (fun _ ↦ Set.mem_univ _)
  have hx_tend : Tendsto (fun p : ℕ ↦ (f ^ (kSeq (φ p) : ℤ)) (xSeq (φ p))) atTop (nhds x) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hy_tend : Tendsto (fun p : ℕ ↦ (f ^ (kSeq (φ p) : ℤ)) (wSeq (φ p))) atTop (nhds y) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hx_nw : x ∈ nonwanderingSet f :=
    (isClosed_nonwanderingSet (⇑f)).mem_of_tendsto hx_tend
      (Eventually.of_forall fun p ↦ zpow_mem_nonwanderingSet (hxSeq (φ p)) _)
  have hall_eps : ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ ε := by
    intro i
    have hcont : Continuous fun q : X × X ↦ dist ((f ^ i) q.1) ((f ^ i) q.2) :=
      ((f ^ i).continuous.comp continuous_fst).dist ((f ^ i).continuous.comp continuous_snd)
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) ?_
    filter_upwards [eventually_ge_atTop i.natAbs] with p hp
    have hk_ge : i.natAbs ≤ kSeq (φ p) :=
      hp.trans ((hφ_mono.id_le p).trans (hkSeq (φ p)))
    have hi_nonneg : 0 ≤ i + (kSeq (φ p) : ℤ) := by
      have habs : |i| = (i.natAbs : ℤ) := Int.abs_eq_natAbs i
      omega
    set q : ℕ := (i + (kSeq (φ p) : ℤ)).toNat
    have hq_cast : (q : ℤ) = i + (kSeq (φ p) : ℤ) := Int.toNat_of_nonneg hi_nonneg
    dsimp only [Function.comp_apply]
    rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, ← hq_cast]
    exact hw_mem (φ p) q
  have hy_nw : y ∈ nonwanderingSet f :=
    hlocmax y fun i ↦ ⟨(f ^ i) x, zpow_mem_nonwanderingSet hx_nw i, by
      rw [dist_comm]
      exact (hall_eps i).trans (min_le_left _ _)⟩
  have hxy_eq : x = y := hexp hx_nw hy_nw fun i ↦
    (hall_eps i).trans ((min_le_right ε₀ (c / 2)).trans (by linarith))
  have hdist_ge : r ≤ dist x y :=
    ge_of_tendsto ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hφ_tend)
      (Eventually.of_forall fun p ↦ (hdist_gt (φ p)).le)
  rw [hxy_eq, dist_self] at hdist_ge
  linarith

/-- Proposition 3.7: if $f : X \simeq_t X$ on a compact metric space has the two-sided shadowing
property and its non-wandering set $\Omega(f)$ is expansive with constant $c > 0$, then there
exists $\varepsilon > 0$ such that $f^n$ uniformly contracts $W^s_\varepsilon(x)$ and $f^{-n}$
uniformly contracts $W^u_\varepsilon(x)$ over all $x \in \Omega(f)$. -/
theorem hasTwoSidedShadowing_expansiveNonwandering_uniformContraction {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hshad : Dynamics.HasTwoSidedShadowing f) {c : ℝ} (hc : 0 < c)
    (hexp : ∀ ⦃x y : X⦄, x ∈ Dynamics.nonwanderingSet f → y ∈ Dynamics.nonwanderingSet f →
      (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y) :
    ∃ ε > 0, ∀ r > 0, ∃ k : ℕ, ∀ x ∈ Dynamics.nonwanderingSet f, ∀ n ≥ k,
      (f ^ (n : ℤ)) '' Dynamics.localStableSet f ε x ⊆
          Dynamics.localStableSet f r ((f ^ (n : ℤ)) x) ∧
        (f ^ (-(n : ℤ))) '' Dynamics.localUnstableSet f ε x ⊆
          Dynamics.localUnstableSet f r ((f ^ (-(n : ℤ))) x) := by
  obtain ⟨ε₁, hε₁, hfwd⟩ :=
    hasTwoSidedShadowing_expansiveNonwandering_forward_contraction hshad hc hexp
  have hexp_symm : ∀ ⦃x y : X⦄, x ∈ nonwanderingSet f.symm → y ∈ nonwanderingSet f.symm →
      (∀ n : ℤ, dist ((f.symm ^ n) x) ((f.symm ^ n) y) ≤ c) → x = y := by
    intro x y hx hy hall
    rw [nonwanderingSet_homeomorph_symm] at hx hy
    refine hexp hx hy fun n ↦ ?_
    have hneg := hall (-n)
    rw [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply, neg_neg] at hneg
    exact hneg
  obtain ⟨ε₂, hε₂, hbwd⟩ :=
    hasTwoSidedShadowing_expansiveNonwandering_forward_contraction hshad.symm hc hexp_symm
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r hr ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := hfwd r hr
  obtain ⟨k₂, hk₂⟩ := hbwd r hr
  refine ⟨max k₁ k₂, fun x hx n hn ↦ ⟨?_, ?_⟩⟩
  · exact (Set.image_mono (localStableSet_mono (min_le_left _ _) x)).trans
      (hk₁ x hx n ((le_max_left _ _).trans hn))
  · have hx' : x ∈ nonwanderingSet f.symm := nonwanderingSet_homeomorph_symm f ▸ hx
    have hstep := hk₂ x hx' n ((le_max_right _ _).trans hn)
    have hpow1 : (f ^ (-(n : ℤ))) '' localUnstableSet f (min ε₁ ε₂) x =
        (f.symm ^ (n : ℤ)) '' localStableSet f.symm (min ε₁ ε₂) x := by
      ext y
      simp only [Set.mem_image, homeomorph_symm_zpow_apply, localUnstableSet_eq_localStableSet_symm]
    have hpow2 : localUnstableSet f r ((f ^ (-(n : ℤ))) x) =
        localStableSet f.symm r ((f.symm ^ (n : ℤ)) x) := by
      rw [homeomorph_symm_zpow_apply, localUnstableSet_eq_localStableSet_symm]
    rw [hpow1, hpow2]
    exact (Set.image_mono (localStableSet_mono (min_le_right _ _) x)).trans hstep

/-- Proposition 3.9: every homeomorphism with uniform contractions in its local stable and
unstable sets is asymptotically expansive. -/
theorem HasUniformLocalContraction.isAsymptoticallyExpansive {X : Type*} [MetricSpace X]
    {f : X ≃ₜ X} (hf : HasUniformLocalContraction f) :
    IsAsymptoticallyExpansive f := by
  obtain ⟨ε, hε, hcontr⟩ := hf
  refine ⟨ε, hε, fun z ↦ ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_asympLocalStableSet_iff, mem_asympLocalUnstableSet_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hys⟩, ⟨_, hyu⟩⟩ ↦ ?_, fun hyz ↦ ?_⟩
  · by_contra hne
    have hr : 0 < dist z y := dist_pos.mpr (Ne.symm hne)
    obtain ⟨k, hk⟩ := hcontr (dist z y / 2) (half_pos hr)
    let z' : X := (f ^ (-(k : ℤ))) z
    let y' : X := (f ^ (-(k : ℤ))) y
    have hy'_stable : y' ∈ localStableSet f ε z' := by
      intro n
      dsimp only [z', y']
      rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
      by_cases hnk : k ≤ n
      · rw [show (n : ℤ) + -(k : ℤ) = ((n - k : ℕ) : ℤ) by omega]
        exact hys (n - k)
      · rw [show (n : ℤ) + -(k : ℤ) = -((k - n : ℕ) : ℤ) by omega]
        exact hyu (k - n)
    have hmem : (f ^ (k : ℤ)) y' ∈ localStableSet f (dist z y / 2) ((f ^ (k : ℤ)) z') :=
      (hk z' k le_rfl).1 ⟨y', hy'_stable, rfl⟩
    have h0 := hmem 0
    simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, z', y', ← homeomorph_zpow_add_apply,
      add_neg_cancel] at h0
    linarith
  · rw [hyz]
    exact ⟨⟨mem_stableSet_self f z, mem_localStableSet_self hε.le z⟩,
      ⟨mem_unstableSet_self f z, mem_localUnstableSet_self hε.le z⟩⟩

end NonwanderingAndAsymptoticExpansiveness

/-! ### Continuum-wise hyperbolic homeomorphisms -/

section ContinuumWiseHyperbolic

private lemma isClosed_connectedComponentIn_of_isClosed {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F) :
    IsClosed (connectedComponentIn F x) := by
  rw [connectedComponentIn_eq_image hx]
  exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

private lemma isCompact_localStableContinuum {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) (ε : ℝ) (x : X) : IsCompact (localStableContinuum f ε x) := by
  by_cases hε : 0 ≤ ε
  · have hcl : IsClosed (localStableSet f ε x) := by
      rw [← forwardLocalStableSet_homeomorph]
      exact isClosed_forwardLocalStableSet f.continuous ε x
    exact (isClosed_connectedComponentIn_of_isClosed hcl (mem_localStableSet_self hε x)).isCompact
  · have hemp : localStableSet f ε x = ∅ := by
      ext y
      simp only [mem_localStableSet_iff, Set.mem_empty_iff_false, iff_false]
      push Not
      exact ⟨0, lt_of_lt_of_le (not_le.mp hε) dist_nonneg⟩
    have hcc_emp : connectedComponentIn (localStableSet f ε x) x = ∅ := by
      rw [hemp]
      exact Set.eq_empty_of_forall_notMem fun y hy ↦ connectedComponentIn_subset _ _ hy
    rw [localStableContinuum_def, hcc_emp]
    exact isCompact_empty

private lemma isCwExpansiveWith_symm_of {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsCwExpansiveWith c f) : IsCwExpansiveWith c f.symm := by
  refine ⟨hf.1, fun x ↦ ?_⟩
  have hball : dynamicalBall f.symm c x = dynamicalBall f c x := by
    rw [dynamicalBall_def, dynamicalBall_def, ← localUnstableSet_eq_localStableSet_symm,
      Set.inter_comm]
    congr 1
    ext y
    simp only [mem_localUnstableSet_iff, mem_localStableSet_iff, homeomorph_symm_zpow_apply,
      neg_neg]
  rw [hball]
  exact hf.2 x

private lemma isPreconnected_of_tendsto_nonemptyCompacts {X : Type*} [MetricSpace X]
    {CSeq : ℕ → NonemptyCompacts X} (hconn : ∀ j : ℕ, IsPreconnected (CSeq j : Set X))
    {C : NonemptyCompacts X} (htend : Tendsto CSeq atTop (nhds C)) :
    IsPreconnected (C : Set X) := by
  intro U V hUo hVo hCUV ⟨u, huC, huU⟩ ⟨v, hvC, hvV⟩
  by_contra! hemp
  have hdisj_UV : ∀ w ∈ (C : Set X), w ∈ U → w ∉ V := fun w hwC hwU hwV ↦
    Set.not_nonempty_iff_eq_empty.mpr hemp ⟨w, hwC, hwU, hwV⟩
  let K₁ : Set X := (C : Set X) \ V
  let K₂ : Set X := (C : Set X) \ U
  have hK₁_comp : IsCompact K₁ := C.isCompact.diff hVo
  have hK₂_comp : IsCompact K₂ := C.isCompact.diff hUo
  have huK₁ : u ∈ K₁ := ⟨huC, hdisj_UV u huC huU⟩
  have hvK₂ : v ∈ K₂ := ⟨hvC, fun hvU ↦ hdisj_UV v hvC hvU hvV⟩
  have hK₁_sub : K₁ ⊆ K₂ᶜ := by
    intro w ⟨hwC, hwV⟩ ⟨_, hwU⟩
    exact (hCUV hwC).elim hwU hwV
  obtain ⟨d, hd, hthick_d⟩ :=
    hK₁_comp.exists_thickening_subset_open hK₂_comp.isClosed.isOpen_compl hK₁_sub
  let U₁ : Set X := Metric.thickening (d / 3) K₁
  let V₁ : Set X := Metric.thickening (d / 3) K₂
  have hU₁_open : IsOpen U₁ := Metric.isOpen_thickening
  have hV₁_open : IsOpen V₁ := Metric.isOpen_thickening
  have hd3 : 0 < d / 3 := by positivity
  have hC_sub_UV₁ : (C : Set X) ⊆ U₁ ∪ V₁ := by
    intro w hwC
    by_cases hwV : w ∈ V
    · exact Or.inr (Metric.mem_thickening_iff.mpr
        ⟨w, ⟨hwC, fun hwU ↦ hdisj_UV w hwC hwU hwV⟩, by simpa only [dist_self] using hd3⟩)
    · exact Or.inl
        (Metric.mem_thickening_iff.mpr ⟨w, ⟨hwC, hwV⟩, by simpa only [dist_self] using hd3⟩)
  obtain ⟨lam, hlam, hthick_lam⟩ :=
    C.isCompact.exists_thickening_subset_open (hU₁_open.union hV₁_open) hC_sub_UV₁
  set γ : ℝ := min (lam / 2) (d / 3)
  have hγ : 0 < γ := lt_min (half_pos hlam) hd3
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend γ hγ)
  have hdist_lt : Metric.hausdorffDist (CSeq J : Set X) (C : Set X) < γ := by
    simpa only [NonemptyCompacts.dist_eq] using hJ J le_rfl
  obtain ⟨uJ, huJC, huJ_dist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt huC (Metric.hausdorffDist_comm.trans_lt hdist_lt)
      (edist_ne_top C (CSeq J))
  obtain ⟨vJ, hvJC, hvJ_dist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hvC (Metric.hausdorffDist_comm.trans_lt hdist_lt)
      (edist_ne_top C (CSeq J))
  have hsubJ : (CSeq J : Set X) ⊆ U₁ ∪ V₁ := by
    intro w hw
    obtain ⟨c, hcC, hwc⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hw hdist_lt (edist_ne_top (CSeq J) C)
    refine hthick_lam (Metric.mem_thickening_iff.mpr ⟨c, hcC, ?_⟩)
    exact hwc.trans_le ((min_le_left _ _).trans_lt (half_lt_self hlam)).le
  have huJ_mem : uJ ∈ (CSeq J : Set X) ∩ U₁ :=
    ⟨huJC, Metric.mem_thickening_iff.mpr
      ⟨u, huK₁, dist_comm uJ u ▸ huJ_dist.trans_le (min_le_right _ _)⟩⟩
  have hvJ_mem : vJ ∈ (CSeq J : Set X) ∩ V₁ :=
    ⟨hvJC, Metric.mem_thickening_iff.mpr
      ⟨v, hvK₂, dist_comm vJ v ▸ hvJ_dist.trans_le (min_le_right _ _)⟩⟩
  obtain ⟨w, _, hwU₁, hwV₁⟩ := hconn J U₁ V₁ hU₁_open hV₁_open hsubJ ⟨uJ, huJ_mem⟩ ⟨vJ, hvJ_mem⟩
  obtain ⟨x₁, hx₁K₁, hwx₁⟩ := Metric.mem_thickening_iff.mp hwU₁
  obtain ⟨x₂, hx₂K₂, hwx₂⟩ := Metric.mem_thickening_iff.mp hwV₁
  have hx₂_not : x₂ ∉ K₂ := hthick_d (Metric.mem_thickening_iff.mpr ⟨x₁, hx₁K₁, by
    rw [dist_comm]
    linarith [dist_triangle_left x₁ x₂ w]⟩)
  exact hx₂_not hx₂K₂

private lemma isCwExpansiveWith_uniform_forward_continuum_contraction {X : Type*} [MetricSpace X]
    [CompactSpace X] {ε : ℝ} {f : X ≃ₜ X} (hε : 0 < ε) (hf : IsCwExpansiveWith (2 * ε) f) :
    ∀ r > 0, ∃ k : ℕ, ∀ x : X, ∀ n ≥ k,
      Metric.diam ((f ^ (n : ℤ)) '' localStableContinuum f ε x) ≤ r := by
  intro r hr
  by_contra! hcontra
  choose xSeq kSeq hkSeq hdiamSeq using hcontra
  let CSeq : ℕ → NonemptyCompacts X := fun n ↦
    ⟨⟨(f ^ (kSeq n : ℤ)) '' localStableContinuum f ε (xSeq n),
        (isCompact_localStableContinuum f ε (xSeq n)).image (f ^ (kSeq n : ℤ)).continuous⟩,
      ⟨(f ^ (kSeq n : ℤ)) (xSeq n),
        ⟨xSeq n, mem_connectedComponentIn (mem_localStableSet_self hε.le (xSeq n)), rfl⟩⟩⟩
  obtain ⟨C, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := CSeq) (fun _ ↦ Set.mem_univ _)
  have hC_preconn : IsPreconnected (C : Set X) :=
    isPreconnected_of_tendsto_nonemptyCompacts
      (fun j ↦ by
        dsimp only [Function.comp_apply]
        exact isPreconnected_connectedComponentIn.image _
          (f ^ (kSeq (φ j) : ℤ)).continuous.continuousOn) hφ_tend
  have hC_not_sub : ¬ (C : Set X).Subsingleton := by
    intro hsub
    obtain ⟨c₀, hc₀⟩ := C.nonempty
    have hC_eq : (C : Set X) = {c₀} := hsub.eq_singleton_of_mem hc₀
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hφ_tend (r / 3) (by positivity))
    have hdist_lt : Metric.hausdorffDist (CSeq (φ J) : Set X) (C : Set X) < r / 3 := by
      simpa only [NonemptyCompacts.dist_eq, Function.comp_apply] using hJ J le_rfl
    have hdiam_le : Metric.diam (CSeq (φ J) : Set X) ≤ 2 * (r / 3) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
      obtain ⟨ca, hca, haca⟩ :=
        Metric.exists_dist_lt_of_hausdorffDist_lt ha hdist_lt (edist_ne_top (CSeq (φ J)) C)
      obtain ⟨cb, hcb, hbcb⟩ :=
        Metric.exists_dist_lt_of_hausdorffDist_lt hb hdist_lt (edist_ne_top (CSeq (φ J)) C)
      rw [hC_eq, Set.mem_singleton_iff] at hca hcb
      rw [hca] at haca
      rw [hcb] at hbcb
      linarith [dist_triangle_right a b c₀]
    have hlt := hdiamSeq (φ J)
    change r < Metric.diam (CSeq (φ J) : Set X) at hlt
    linarith
  obtain ⟨c₀, hc₀⟩ := C.nonempty
  have hC_sub_ball : (C : Set X) ⊆ dynamicalBall f (2 * ε) c₀ := by
    intro u hu
    rw [mem_dynamicalBall_iff]
    intro i
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (f ^ i).continuous) (η / 2) (half_pos hη)
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hφ_tend δ hδ)
    obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (eventually_ge_atTop i.natAbs)
    set J : ℕ := max J₁ J₂
    have hdist_lt : Metric.hausdorffDist (CSeq (φ J) : Set X) (C : Set X) < δ := by
      simpa only [NonemptyCompacts.dist_eq, Function.comp_apply] using hJ₁ J (le_max_left _ _)
    obtain ⟨cJ, hcJC, hcJ_dist⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hc₀ (Metric.hausdorffDist_comm.trans_lt hdist_lt)
        (edist_ne_top C (CSeq (φ J)))
    obtain ⟨uJ, huJC, huJ_dist⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hu (Metric.hausdorffDist_comm.trans_lt hdist_lt)
        (edist_ne_top C (CSeq (φ J)))
    obtain ⟨c0, hc0, rfl⟩ := hcJC
    obtain ⟨u0, hu0, rfl⟩ := huJC
    have hk_ge : i.natAbs ≤ kSeq (φ J) :=
      (hJ₂ J (le_max_right _ _)).trans ((hφ_mono.id_le J).trans (hkSeq (φ J)))
    have hi_nonneg : 0 ≤ i + (kSeq (φ J) : ℤ) := by
      have habs : |i| = (i.natAbs : ℤ) := Int.abs_eq_natAbs i
      omega
    set m : ℕ := (i + (kSeq (φ J) : ℤ)).toNat
    have hm_cast : (m : ℤ) = i + (kSeq (φ J) : ℤ) := Int.toNat_of_nonneg hi_nonneg
    have h1 : dist ((f ^ (m : ℤ)) (xSeq (φ J))) ((f ^ (m : ℤ)) c0) ≤ ε :=
      connectedComponentIn_subset _ _ hc0 m
    have h2 : dist ((f ^ (m : ℤ)) (xSeq (φ J))) ((f ^ (m : ℤ)) u0) ≤ ε :=
      connectedComponentIn_subset _ _ hu0 m
    have hmid : dist ((f ^ i) ((f ^ (kSeq (φ J) : ℤ)) c0))
        ((f ^ i) ((f ^ (kSeq (φ J) : ℤ)) u0)) ≤ 2 * ε := by
      rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, ← hm_cast]
      linarith [dist_triangle_left ((f ^ (m : ℤ)) c0) ((f ^ (m : ℤ)) u0)
        ((f ^ (m : ℤ)) (xSeq (φ J)))]
    have h3 := huc hcJ_dist
    have h4 := huc (dist_comm u ((f ^ (kSeq (φ J) : ℤ)) u0) ▸ huJ_dist)
    linarith [dist_triangle4 ((f ^ i) c₀) ((f ^ i) ((f ^ (kSeq (φ J) : ℤ)) c0))
      ((f ^ i) ((f ^ (kSeq (φ J) : ℤ)) u0)) ((f ^ i) u)]
  exact hC_not_sub (hf.2 c₀ (C : Set X) hC_sub_ball hC_preconn)

/-- Lemma 3.12: if $f : X \simeq_t X$ is a cw-expansive
homeomorphism of a compact metric space with cw-expansivity constant $2\varepsilon > 0$, then
$f^n$ uniformly contracts the local stable continua $C^s_\varepsilon(x)$ and $f^{-n}$ uniformly
contracts the local unstable continua $C^u_\varepsilon(x)$ in diameter. -/
theorem isCwExpansiveWith_uniform_continuum_contraction {X : Type*} [MetricSpace X] [CompactSpace X]
    {ε : ℝ} {f : X ≃ₜ X} (hε : 0 < ε) (hf : IsCwExpansiveWith (2 * ε) f) :
    ∀ r > 0, ∃ k : ℕ, ∀ x : X, ∀ n ≥ k,
      Metric.diam ((f ^ (n : ℤ)) '' localStableContinuum f ε x) ≤ r ∧
        Metric.diam ((f ^ (-(n : ℤ))) '' localUnstableContinuum f ε x) ≤ r := by
  intro r hr
  obtain ⟨k₁, hk₁⟩ := isCwExpansiveWith_uniform_forward_continuum_contraction hε hf r hr
  obtain ⟨k₂, hk₂⟩ :=
    isCwExpansiveWith_uniform_forward_continuum_contraction hε (isCwExpansiveWith_symm_of hf) r hr
  refine ⟨max k₁ k₂, fun x n hn ↦ ⟨hk₁ x n ((le_max_left _ _).trans hn), ?_⟩⟩
  have heq : localUnstableContinuum f ε x = localStableContinuum f.symm ε x := by
    rw [localUnstableContinuum_def, localStableContinuum_def,
      localUnstableSet_eq_localStableSet_symm]
  have hpow : (f ^ (-(n : ℤ))) '' localStableContinuum f.symm ε x =
      (f.symm ^ (n : ℤ)) '' localStableContinuum f.symm ε x := by
    ext y
    simp only [Set.mem_image, homeomorph_symm_zpow_apply]
  rw [heq, hpow]
  exact hk₂ x n ((le_max_right _ _).trans hn)

/-- Under `IsCwExpansiveWith (2 * ε) f` on a compact metric space, every local stable continuum
$C^s_\varepsilon(x)$ is contained in $V^s_\varepsilon(x)$. -/
theorem isCwExpansiveWith_localStableContinuum_subset_asymp {X : Type*} [MetricSpace X]
    [CompactSpace X] {ε : ℝ} {f : X ≃ₜ X} (hε : 0 < ε) (hf : IsCwExpansiveWith (2 * ε) f) (x : X) :
    localStableContinuum f ε x ⊆ asympLocalStableSet f ε x := by
  intro y hy
  refine mem_asympLocalStableSet_iff.mpr ⟨?_, connectedComponentIn_subset _ _ hy⟩
  rw [mem_stableSet_iff, Metric.tendsto_atTop]
  intro r hr
  obtain ⟨k, hk⟩ := isCwExpansiveWith_uniform_continuum_contraction hε hf (r / 2) (half_pos hr)
  refine ⟨k, fun n hn ↦ ?_⟩
  have hbd : Bornology.IsBounded ((f ^ (n : ℤ)) '' localStableContinuum f ε x) :=
    ((isCompact_localStableContinuum f ε x).image (f ^ (n : ℤ)).continuous).isBounded
  have hx_mem : (f ^ (n : ℤ)) x ∈ (f ^ (n : ℤ)) '' localStableContinuum f ε x :=
    ⟨x, mem_connectedComponentIn (mem_localStableSet_self hε.le x), rfl⟩
  have hy_mem : (f ^ (n : ℤ)) y ∈ (f ^ (n : ℤ)) '' localStableContinuum f ε x := ⟨y, hy, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact ((Metric.dist_le_diam_of_mem hbd hx_mem hy_mem).trans (hk x n hn).1).trans_lt
    (half_lt_self hr)

/-- Under `IsCwExpansiveWith (2 * ε) f` on a compact metric space, every local unstable continuum
$C^u_\varepsilon(x)$ is contained in $V^u_\varepsilon(x)$. -/
theorem isCwExpansiveWith_localUnstableContinuum_subset_asymp {X : Type*} [MetricSpace X]
    [CompactSpace X] {ε : ℝ} {f : X ≃ₜ X} (hε : 0 < ε) (hf : IsCwExpansiveWith (2 * ε) f) (x : X) :
    localUnstableContinuum f ε x ⊆ asympLocalUnstableSet f ε x := by
  have heq : localUnstableContinuum f ε x = localStableContinuum f.symm ε x := by
    rw [localUnstableContinuum_def, localStableContinuum_def,
      localUnstableSet_eq_localStableSet_symm]
  rw [heq, asympLocalUnstableSet_eq_asympLocalStableSet_symm]
  exact isCwExpansiveWith_localStableContinuum_subset_asymp hε (isCwExpansiveWith_symm_of hf) x

/-- For a cw-hyperbolic homeomorphism on a compact metric space with cw-expansivity constant
$2\varepsilon > 0$, there exist $\delta \in (0, \varepsilon)$ and $\underline{k} = (k_r)_{r > 0}$
with $k_r \to +\infty$ as $r \to 0^+$ such that $\mathrm{dist}(x, y) < \delta$ implies
$C^s_\varepsilon(x) \cap C^u_\varepsilon(y)$ is nonempty and contained in
$\Gamma_{\varepsilon, \underline{k}}(x, y)$. -/
theorem isCwHyperbolic_localContinua_subset_uniformAsympLPSJet {X : Type*} [MetricSpace X]
    [CompactSpace X] {ε : ℝ} {f : X ≃ₜ X} (hε : 0 < ε) (hexp : IsCwExpansiveWith (2 * ε) f)
    (hlps : HasCwLocalProductStructure f) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ε, ∃ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ∀ x y : X, dist x y < δ →
        (localStableContinuum f ε x ∩ localUnstableContinuum f ε y).Nonempty ∧
          localStableContinuum f ε x ∩ localUnstableContinuum f ε y ⊆
            uniformAsympLPSJet f ε k x y := by
  obtain ⟨δ₀, hδ₀, hcoord⟩ := hlps ε hε
  let δ : ℝ := min (δ₀ / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hε)
  have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  choose N hN using fun m : ℕ ↦
    isCwExpansiveWith_uniform_continuum_contraction hε hexp (1 / ((m + 1 : ℕ) : ℝ))
      (by positivity)
  obtain ⟨M, _, hM⟩ := exists_monotone_ge_nat N
  let k : ℝ → ℕ := fun r ↦ M ⌊r⁻¹⌋₊
  refine ⟨δ, ⟨hδ, hδ_lt_ε⟩, k, tendsto_comp_floor_inv_nhdsGT_zero fun m ↦ (hM m).1,
    fun x y hxy ↦ ?_⟩
  refine ⟨hcoord x y (hxy.trans hδ_lt_δ₀), fun z ⟨hzs, hzu⟩ ↦ ?_⟩
  have hzs_asymp : z ∈ asympLocalStableSet f ε x :=
    isCwExpansiveWith_localStableContinuum_subset_asymp hε hexp x hzs
  have hzu_asymp : z ∈ asympLocalUnstableSet f ε y :=
    isCwExpansiveWith_localUnstableContinuum_subset_asymp hε hexp y hzu
  refine mem_uniformAsympLPSJet_iff.mpr ⟨⟨hzs_asymp, hzu_asymp⟩, fun r hr ↦ ?_⟩
  set m : ℕ := ⌊r⁻¹⌋₊
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hinv_lt : r⁻¹ < ((m + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one r⁻¹
  have hrm_lt : 1 / ((m + 1 : ℕ) : ℝ) < r := by
    rw [div_lt_iff₀ hm_pos]
    have hmul := mul_lt_mul_of_pos_left hinv_lt hr
    rwa [mul_inv_cancel₀ hr.ne'] at hmul
  have hN_le : N m ≤ k r := (hM m).2
  refine ⟨⟨(zpow_mem_stableSet_zpow_iff (k r : ℤ)).mpr hzs_asymp.1, fun j ↦ ?_⟩,
    ⟨(zpow_mem_unstableSet_zpow_iff (-(k r : ℤ))).mpr hzu_asymp.1, fun j ↦ ?_⟩⟩
  · set n : ℕ := j + k r
    have hbd : Bornology.IsBounded ((f ^ (n : ℤ)) '' localStableContinuum f ε x) :=
      ((isCompact_localStableContinuum f ε x).image (f ^ (n : ℤ)).continuous).isBounded
    have hx_mem : (f ^ (n : ℤ)) x ∈ (f ^ (n : ℤ)) '' localStableContinuum f ε x :=
      ⟨x, mem_connectedComponentIn (mem_localStableSet_self hε.le x), rfl⟩
    have hz_mem : (f ^ (n : ℤ)) z ∈ (f ^ (n : ℤ)) '' localStableContinuum f ε x := ⟨z, hzs, rfl⟩
    have hjx : (f ^ (j : ℤ)) ((f ^ (k r : ℤ)) x) = (f ^ (n : ℤ)) x := by
      dsimp only [n]
      rw [Nat.cast_add, homeomorph_zpow_add_apply]
    have hjz : (f ^ (j : ℤ)) ((f ^ (k r : ℤ)) z) = (f ^ (n : ℤ)) z := by
      dsimp only [n]
      rw [Nat.cast_add, homeomorph_zpow_add_apply]
    rw [hjx, hjz]
    exact ((Metric.dist_le_diam_of_mem hbd hx_mem hz_mem).trans
      ((hN m x n (by omega)).1)).trans hrm_lt.le
  · set n : ℕ := j + k r
    have heq_u : localUnstableContinuum f ε y = localStableContinuum f.symm ε y := by
      rw [localUnstableContinuum_def, localStableContinuum_def,
        localUnstableSet_eq_localStableSet_symm]
    have hbd : Bornology.IsBounded ((f ^ (-(n : ℤ))) '' localUnstableContinuum f ε y) := by
      rw [heq_u]
      exact ((isCompact_localStableContinuum f.symm ε y).image
        (f ^ (-(n : ℤ))).continuous).isBounded
    have hy_mem : (f ^ (-(n : ℤ))) y ∈ (f ^ (-(n : ℤ))) '' localUnstableContinuum f ε y :=
      ⟨y, mem_connectedComponentIn (mem_localUnstableSet_self hε.le y), rfl⟩
    have hz_mem : (f ^ (-(n : ℤ))) z ∈ (f ^ (-(n : ℤ))) '' localUnstableContinuum f ε y :=
      ⟨z, hzu, rfl⟩
    have hjy : (f ^ (-(j : ℤ))) ((f ^ (-(k r : ℤ))) y) = (f ^ (-(n : ℤ))) y := by
      dsimp only [n]
      rw [← homeomorph_zpow_add_apply, show -(j : ℤ) + -(k r : ℤ) = -((j + k r : ℕ) : ℤ) by omega]
    have hjz : (f ^ (-(j : ℤ))) ((f ^ (-(k r : ℤ))) z) = (f ^ (-(n : ℤ))) z := by
      dsimp only [n]
      rw [← homeomorph_zpow_add_apply, show -(j : ℤ) + -(k r : ℤ) = -((j + k r : ℕ) : ℤ) by omega]
    rw [hjy, hjz]
    exact ((Metric.dist_le_diam_of_mem hbd hy_mem hz_mem).trans
      ((hN m y n (by omega)).2)).trans hrm_lt.le

end ContinuumWiseHyperbolic

end Papers.arxiv_2512_08677
