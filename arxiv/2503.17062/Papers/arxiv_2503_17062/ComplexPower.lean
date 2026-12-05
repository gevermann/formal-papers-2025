module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Spěvák, "Topologically independent
   sets in topological groups and vector spaces", arXiv:2503.17062,
   https://arxiv.org/abs/2503.17062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17062.InvariantSpan
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.LocallyCompactGroupLie.AlmostAbelian
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Bases

import PaperLib.Analysis.NormedSpace.WeakTopology
import PaperLib.Topology.Algebra.Group.VectorSplitting
import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
import Mathlib.Algebra.Module.PID
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Normed.Lp.Basis

/-!
# Topological Independence in `(I → ℂˣ)`, Locally Compact Groups, and Weak Topologies

This module formalizes Section 2 and Theorem 1.3 of Jan Spěvák's preprint *"Topologically
independent sets in topological groups and vector spaces"* (`arXiv:2503.17062v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `uArg`, `uAbs`, `uNbhd`, `hasBasis_nhds_one_pi_units_complex`: local neighborhood basis at `1`
  in the Tychonoff product group `(I → ℂˣ)`.
* `exists_int_comb_mem_nhds_of_card_gt`, `exists_ne_mul_inv_mem_uArg`,
  `exists_zpow_prod_mem_uAbs`: non-discrete integer combinations in `ℝ^M` and universal argument
  and modulus approximations in `(I → ℂˣ)`.
* `topologicallyIndependent_zpow_range`, `injective_zpow_of_topologicallyIndependent`,
  `counterexample_lemma_zpow_topologicallyIndependent`: preservation of topological independence
  and injectivity under non-identity integer powers, plus torsion counterexample in `ℕ → ℂˣ`.
* `finite_norm_coe_ne_one_of_topologicallyIndependent` and
  `finite_apply_ne_one_of_topologicallyIndependent`: coordinatewise finiteness of non-unit-modulus
  and non-identity entries of topologically independent sets in `(I → ℂˣ)`.
* `isKaltonDirectSum_iff_topologicallyIndependent_pi_complexUnits`,
  `isKaltonDirectSum_iff_topologicallyIndependent_of_isEmbedding_pi_complexUnits`,
  `isKaltonDirectSum_iff_topologicallyIndependent_of_isPrecompact`,
  `isKaltonDirectSum_iff_topologicallyIndependent_of_compactSpace`, and
  `isKaltonDirectSum_iff_topologicallyIndependent_of_locallyCompact_compactlyGenerated`:
  characterizations of topological independence via Tychonoff direct sums in `(I → ℂˣ)`,
  precompact groups, compact groups, and locally compact compactly generated abelian groups.
* `isAddKaltonDirectSum_iff_isWeak_span`: weak-topology characterization of Kalton direct sums in
  Hausdorff real topological vector spaces.
* `topologicallyLinearlyIndependent_range_of_schauderBasis`,
  `exists_topologicallyAddIndependent_not_isAddKaltonDirectSum_of_schauderBasis`, and
  `exists_topologicallyAddIndependent_not_isAddKaltonDirectSum_lp_two`: every Schauder basis of a
  real Banach space is topologically independent without generating a Kalton direct sum.

## Source correspondence

* Theorem 1.3 (`\label{fact:precompact}`, `main.tex` lines 120–122 of `arXiv:2503.17062v1`):
  `isKaltonDirectSum_iff_topologicallyIndependent_of_isPrecompact`,
  `isKaltonDirectSum_iff_topologicallyIndependent_of_compactSpace`.
* Basic neighborhoods (`main.tex` lines 160–166): `uArg`, `uAbs`, `uNbhd`,
  `hasBasis_nhds_one_pi_units_complex`.
* Lemma 2.2 (`\label{lemma:bourbaki}`, `main.tex` lines 170–182):
  `exists_int_comb_mem_nhds_of_card_gt` (generalized to arbitrary finite `M`, including `M = ∅`).
* Lemma 2.3 (`\label{lemma:new:universal}`, `main.tex` lines 183–197):
  `exists_ne_mul_inv_mem_uArg`, `exists_zpow_prod_mem_uAbs`.
* Lemma 2.4 (`\label{lemma:A:top:ind:B:too}`, `main.tex` lines 203–205):
  `topologicallyIndependent_zpow_range`, `injective_zpow_of_topologicallyIndependent`,
  `counterexample_lemma_zpow_topologicallyIndependent`.
* Lemma 2.5 (`\label{lemma:previous}`, `main.tex` lines 209–267):
  `finite_norm_coe_ne_one_of_topologicallyIndependent`.
* Lemma 2.6 (`\label{lemma:main}`, `main.tex` lines 269–300):
  `finite_apply_ne_one_of_topologicallyIndependent`.
* Theorem 2.7 (`\label{thm:mainone}`, `main.tex` lines 308–313):
  `isKaltonDirectSum_iff_topologicallyIndependent_pi_complexUnits`,
  `isKaltonDirectSum_iff_topologicallyIndependent_of_isEmbedding_pi_complexUnits`.
* Corollary 2.8 (`\label{cor:comp:generated}`, `main.tex` lines 315–320):
  `exists_isEmbedding_pi_complexUnits_of_locallyCompact_compactlyGenerated`,
  `isKaltonDirectSum_iff_topologicallyIndependent_of_locallyCompact_compactlyGenerated`.
* Theorem 2.9 (`\label{thm:positive:problem:solution:for:weak:top}`, `main.tex` lines 324–331):
  `isAddKaltonDirectSum_iff_isWeak_span`.
* Example 2.10 (`main.tex` lines 333–338):
  `topologicallyLinearlyIndependent_range_of_schauderBasis`,
  `exists_topologicallyAddIndependent_not_isAddKaltonDirectSum_of_schauderBasis`,
  `exists_topologicallyAddIndependent_not_isAddKaltonDirectSum_lp_two`.

## Formalization Notes

* In Lemma 2.4 of `arXiv:2503.17062v1`, assuming only `z n ≠ 0`
  allows torsion elements to satisfy `a n ^ z n = 1`, collapsing `B` to `{1}` (`1 ∈ B` violates
  `TopologicallyIndependent` and destroys injectivity);
  `counterexample_lemma_zpow_topologicallyIndependent` exhibits this on `ℕ → ℂˣ` with `a n k = -1`
  for `k = n` (`1` otherwise) and `z n = 2`, and
  `topologicallyIndependent_zpow_range` / `injective_zpow_of_topologicallyIndependent` repair the
  statement by requiring `∀ n, a n ^ z n ≠ 1` (which holds at `main.tex` lines 225–233).
* In Theorems 1.3 and 2.7 and Corollary 2.8 of `arXiv:2503.17062v1`, the biconditional with
  `IsKaltonDirectSum` requires `(1 : G) ∉ A`, since `{1}` trivially satisfies `IsKaltonDirectSum`
  while failing `TopologicallyIndependent` (verified by
  `counterexample_one_singleton_isKaltonDirectSum` in `Papers/arxiv_2503_17062/FreeBasis.lean`).
-/

public section

open Filter Function Set Topology PaperLib
open scoped BigOperators ENNReal Pointwise

universe u

namespace Papers.arxiv_2503_17062

/-! ### 1. Basic Neighborhoods in `(I → ℂˣ)` -/

section Neighborhoods

private noncomputable def unitArg : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    have hpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero z)
    change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩
  map_one' := by ext; simp
  map_mul' z w := by
    apply Subtype.ext
    change ((z * w : ℂˣ) : ℂ) / (‖((z * w : ℂˣ) : ℂ)‖ : ℂ) =
      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
    simp only [Units.val_mul, norm_mul, Complex.ofReal_mul]; ring

private theorem unitArg_coe (z : ℂˣ) : (unitArg z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := rfl

private theorem continuous_unitArg : Continuous unitArg := by
  refine Continuous.subtype_mk ?_ _
  have hden : Continuous fun z : ℂˣ ↦ (‖(z : ℂ)‖ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val)
  exact Units.continuous_val.div hden fun z ↦
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Units.ne_zero z))

/-- Elements of `I → ℂˣ` whose arguments on `M` lie within `ε` of `1` in `ℂ`. -/
def uArg (I : Type*) (M : Set I) (ε : ℝ) : Set (I → ℂˣ) :=
  {f | ∀ i ∈ M, ‖(f i : ℂ) / (‖(f i : ℂ)‖ : ℂ) - 1‖ < ε}

theorem uArg_def (I : Type*) (M : Set I) (ε : ℝ) :
    uArg I M ε = {f | ∀ i ∈ M, ‖(f i : ℂ) / (‖(f i : ℂ)‖ : ℂ) - 1‖ < ε} := by rfl

@[simp]
theorem mem_uArg {I : Type*} {M : Set I} {ε : ℝ} {f : I → ℂˣ} :
    f ∈ uArg I M ε ↔ ∀ i ∈ M, ‖(f i : ℂ) / (‖(f i : ℂ)‖ : ℂ) - 1‖ < ε := by rfl

/-- Elements of `I → ℂˣ` whose moduli on `M` lie within `ε` of `1`. -/
def uAbs (I : Type*) (M : Set I) (ε : ℝ) : Set (I → ℂˣ) :=
  {f | ∀ i ∈ M, |‖(f i : ℂ)‖ - 1| < ε}

theorem uAbs_def (I : Type*) (M : Set I) (ε : ℝ) :
    uAbs I M ε = {f | ∀ i ∈ M, |‖(f i : ℂ)‖ - 1| < ε} := by rfl

@[simp]
theorem mem_uAbs {I : Type*} {M : Set I} {ε : ℝ} {f : I → ℂˣ} :
    f ∈ uAbs I M ε ↔ ∀ i ∈ M, |‖(f i : ℂ)‖ - 1| < ε := by rfl

/-- Intersection of the argument and modulus neighborhoods `uArg I M ε ∩ uAbs I M ε`. -/
def uNbhd (I : Type*) (M : Set I) (ε : ℝ) : Set (I → ℂˣ) := uArg I M ε ∩ uAbs I M ε

theorem uNbhd_def (I : Type*) (M : Set I) (ε : ℝ) :
    uNbhd I M ε = uArg I M ε ∩ uAbs I M ε := by rfl

@[simp]
theorem mem_uNbhd {I : Type*} {M : Set I} {ε : ℝ} {f : I → ℂˣ} :
    f ∈ uNbhd I M ε ↔ f ∈ uArg I M ε ∧ f ∈ uAbs I M ε := by rfl

theorem uArg_mem_nhds_one {I : Type*} {M : Set I} (hM : M.Finite) {ε : ℝ} (hε : 0 < ε) :
    uArg I M ε ∈ 𝓝 (1 : I → ℂˣ) := by
  have heq : uArg I M ε =
      ⋂ i ∈ M, (fun f : I → ℂˣ ↦ ‖(unitArg (f i) : ℂ) - 1‖) ⁻¹' Iio ε := by
    ext f; simp [unitArg_coe]
  rw [heq]
  refine (biInter_mem hM).mpr fun i _ ↦ ?_
  have hcont : Continuous fun f : I → ℂˣ ↦ ‖(unitArg (f i) : ℂ) - 1‖ :=
    ((continuous_subtype_val.comp (continuous_unitArg.comp (continuous_apply i))).sub
      continuous_const).norm
  exact (isOpen_Iio.preimage hcont).mem_nhds (by simpa using hε)

theorem uAbs_mem_nhds_one {I : Type*} {M : Set I} (hM : M.Finite) {ε : ℝ} (hε : 0 < ε) :
    uAbs I M ε ∈ 𝓝 (1 : I → ℂˣ) := by
  have heq : uAbs I M ε =
      ⋂ i ∈ M, (fun f : I → ℂˣ ↦ |‖(f i : ℂ)‖ - 1|) ⁻¹' Iio ε := by ext f; simp
  rw [heq]
  refine (biInter_mem hM).mpr fun i _ ↦ ?_
  have hcont : Continuous fun f : I → ℂˣ ↦ |‖(f i : ℂ)‖ - 1| :=
    ((continuous_norm.comp (Units.continuous_val.comp (continuous_apply i))).sub
      continuous_const).abs
  exact (isOpen_Iio.preimage hcont).mem_nhds (by simpa using hε)

theorem uNbhd_mem_nhds_one {I : Type*} {M : Set I} (hM : M.Finite) {ε : ℝ} (hε : 0 < ε) :
    uNbhd I M ε ∈ 𝓝 (1 : I → ℂˣ) :=
  inter_mem (uArg_mem_nhds_one hM hε) (uAbs_mem_nhds_one hM hε)

theorem exists_uNbhd_subset_of_mem_nhds_one {I : Type*} {V : Set (I → ℂˣ)}
    (hV : V ∈ 𝓝 (1 : I → ℂˣ)) :
    ∃ (M : Finset I) (ε : ℝ), 0 < ε ∧ uNbhd I (M : Set I) ε ⊆ V := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨M, t, ht, htV⟩ := hV
  have hδ : ∀ i : I, ∃ δ : ℝ, 0 < δ ∧ {u : ℂˣ | ‖(u : ℂ) - 1‖ < δ} ⊆ t i := fun i ↦ by
    have hti : t i ∈ 𝓝 (1 : ℂˣ) := ht i
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Units.val_one, Filter.mem_comap] at hti
    obtain ⟨W, hW, hWt⟩ := hti
    obtain ⟨δ, hδpos, hδW⟩ := Metric.mem_nhds_iff.mp hW
    exact ⟨δ, hδpos, fun u hu ↦ hWt (hδW (by simpa [Metric.mem_ball, dist_eq_norm] using hu))⟩
  choose δ hδpos hδsub using hδ
  let δ₀ : ℝ := if hM : M.Nonempty then M.inf' hM δ else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; split_ifs with hM
    · exact (Finset.lt_inf'_iff hM).mpr fun i _ ↦ hδpos i
    · exact one_pos
  have hδ₀_le : ∀ i ∈ M, δ₀ ≤ δ i := fun i hi ↦ by
    have hM : M.Nonempty := ⟨i, hi⟩
    dsimp only [δ₀]; rw [dite_eq_left_of_eq_true (eq_true hM)]; exact Finset.inf'_le δ hi
  refine ⟨M, min (1 / 2) (δ₀ / 3), lt_min (by norm_num) (by linarith),
    fun f hf ↦ htV fun i hiM ↦ hδsub i ?_⟩
  have harg := (mem_uNbhd.mp hf).1 i hiM
  have habs := (mem_uNbhd.mp hf).2 i hiM
  set ε : ℝ := min (1 / 2) (δ₀ / 3)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_third : ε ≤ δ₀ / 3 := min_le_right _ _
  have hnorm_lt : ‖(f i : ℂ)‖ < 3 / 2 := by linarith [(abs_lt.mp habs).2]
  have hnorm_ne : (‖(f i : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Units.ne_zero (f i)))
  have hid : (f i : ℂ) - 1 =
      (‖(f i : ℂ)‖ : ℂ) * ((f i : ℂ) / (‖(f i : ℂ)‖ : ℂ) - 1) + ((‖(f i : ℂ)‖ : ℂ) - 1) := by
    field_simp [hnorm_ne]; ring
  have hnorm_diff : ‖(‖(f i : ℂ)‖ : ℂ) - 1‖ = |‖(f i : ℂ)‖ - 1| := by
    rw [show (‖(f i : ℂ)‖ : ℂ) - 1 = ((‖(f i : ℂ)‖ - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖(f i : ℂ) - 1‖
      ≤ ‖(‖(f i : ℂ)‖ : ℂ) * ((f i : ℂ) / (‖(f i : ℂ)‖ : ℂ) - 1)‖ +
          ‖(‖(f i : ℂ)‖ : ℂ) - 1‖ := by rw [hid]; exact norm_add_le _ _
    _ = ‖(f i : ℂ)‖ * ‖(f i : ℂ) / (‖(f i : ℂ)‖ : ℂ) - 1‖ + |‖(f i : ℂ)‖ - 1| := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hnorm_diff]
    _ < (3 / 2) * ε + ε := by
        have h1 := mul_lt_mul' hnorm_lt.le harg (norm_nonneg _) (by norm_num : (0 : ℝ) < 3 / 2)
        linarith
    _ ≤ δ i := by linarith [hδ₀_le i hiM]

theorem hasBasis_nhds_one_pi_units_complex (I : Type*) :
    (𝓝 (1 : I → ℂˣ)).HasBasis (fun p : Finset I × ℝ ↦ 0 < p.2)
      (fun p ↦ uNbhd I (p.1 : Set I) p.2) where
  mem_iff' _ := ⟨fun hV ↦ let ⟨M, _, hε, hsub⟩ := exists_uNbhd_subset_of_mem_nhds_one hV
    ⟨⟨M, _⟩, hε, hsub⟩, fun ⟨⟨M, _⟩, hε, hsub⟩ ↦
      mem_of_superset (uNbhd_mem_nhds_one M.finite_toSet hε) hsub⟩

private theorem mul_inv_mem_uAbs {I : Type*} {M : Set I} {ε : ℝ} (hε : 0 < ε)
    {x y : I → ℂˣ} (hx : x ∈ uAbs I M (min (1 / 2) (ε / 4)))
    (hy : y ∈ uAbs I M (min (1 / 2) (ε / 4))) :
    x * y⁻¹ ∈ uAbs I M ε := by
  intro i hi
  set δ : ℝ := min (1 / 2) (ε / 4)
  have hxi : |‖(x i : ℂ)‖ - 1| < δ := hx i hi
  have hyi : |‖(y i : ℂ)‖ - 1| < δ := hy i hi
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_quart : δ ≤ ε / 4 := min_le_right _ _
  have hy_gt : 1 / 2 < ‖(y i : ℂ)‖ := by linarith [(abs_lt.mp hyi).1]
  have hy_pos : 0 < ‖(y i : ℂ)‖ := by linarith
  have hnorm_inv : ‖((x * y⁻¹) i : ℂ)‖ = ‖(x i : ℂ)‖ / ‖(y i : ℂ)‖ := by simp [div_eq_mul_inv]
  rw [hnorm_inv, show ‖(x i : ℂ)‖ / ‖(y i : ℂ)‖ - 1 =
    (‖(x i : ℂ)‖ - ‖(y i : ℂ)‖) / ‖(y i : ℂ)‖ by field_simp [hy_pos.ne'],
    abs_div, abs_of_pos hy_pos, div_lt_iff₀ hy_pos]
  have htri : |‖(x i : ℂ)‖ - ‖(y i : ℂ)‖| ≤ |‖(x i : ℂ)‖ - 1| + |‖(y i : ℂ)‖ - 1| := by
    rw [show ‖(x i : ℂ)‖ - ‖(y i : ℂ)‖ = (‖(x i : ℂ)‖ - 1) - (‖(y i : ℂ)‖ - 1) by ring]
    exact abs_sub _ _
  linarith [mul_lt_mul_of_pos_left hy_gt hε]

end Neighborhoods

/-! ### 2. Small Integer Combinations and Universal Sequence Lemmas -/

section PigeonholeAndUniversal

/-- Given strictly more vectors in `M → ℝ` than the cardinality of `M`, every neighborhood of `0`
contains a nontrivial integer linear combination of those vectors. -/
theorem exists_int_comb_mem_nhds_of_card_gt {M : Type*} [Fintype M] {F : Finset ℕ}
    (a : F → M → ℝ) (hcard : Fintype.card M < F.card) {U : Set (M → ℝ)}
    (hU : U ∈ 𝓝 (0 : M → ℝ)) :
    ∃ n : F, ∃ z : F → ℤ, z n ≠ 0 ∧ (∑ j : F, z j • a j) ∈ U := by
  classical
  by_cases hM : Nonempty M
  · obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hU
    let R : ℝ := (∑ j : F, ‖a j‖) + 1
    have hRpos : 0 < R := by positivity
    let C : ℕ := Nat.ceil (2 * R / δ) + 1
    have hCpos : 0 < C := Nat.succ_pos _
    have hCbound : 2 * R / (C : ℝ) < δ := by
      have hceil : 2 * R / δ < (C : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
        (by norm_cast; exact Nat.lt_succ_self _)
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hCpos)]
      linarith [(div_lt_iff₀ hδpos).mp hceil]
    let d : ℕ := Fintype.card M
    let K : ℕ := (C + 1) ^ d + 1
    have hKpos : 0 < K := Nat.succ_pos _
    have hcard_lt : (C * K + 1) ^ d < (K + 1) ^ F.card := by
      have h1 : C * K + 1 ≤ (C + 1) * K := by
        have heq : (C + 1) * K = C * K + K := by rw [Nat.add_mul, Nat.one_mul]
        exact heq ▸ Nat.add_le_add_left hKpos (C * K)
      have h2 : (C * K + 1) ^ d ≤ (C + 1) ^ d * K ^ d :=
        (Nat.pow_le_pow_left h1 d).trans_eq (Nat.mul_pow _ _ d)
      have h4 : (C + 1) ^ d * K ^ d < K ^ (d + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hKpos)
      have h6 : K ^ (d + 1) ≤ K ^ F.card := Nat.pow_le_pow_right hKpos hcard
      have h7 : K ^ F.card < (K + 1) ^ F.card :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self K) (Nat.pos_of_ne_zero (by omega)).ne'
      omega
    let s : (F → Fin (K + 1)) → M → ℝ := fun c i ↦ ∑ j : F, (c j : ℝ) * a j i
    have hs_bound : ∀ c i, |s c i| ≤ (K : ℝ) * R := fun c i ↦ by
      calc
        |s c i| ≤ ∑ j : F, |(c j : ℝ) * a j i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : F, (c j : ℝ) * |a j i| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ j : F, (K : ℝ) * ‖a j‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul (by exact_mod_cast (Nat.lt_succ_iff.mp (c j).isLt))
              (norm_le_pi_norm (a j) i) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (K : ℝ) * ∑ j : F, ‖a j‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (K : ℝ) * R := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    let box : (F → Fin (K + 1)) → (M → Fin (C * K + 1)) := fun c i ↦
      ⟨Int.toNat ⌊(s c i + (K : ℝ) * R) * (C : ℝ) / (2 * R)⌋, by
        have habs := hs_bound c i
        have hlo : 0 ≤ s c i + (K : ℝ) * R := by linarith [(abs_le.mp habs).1]
        have hhi : s c i + (K : ℝ) * R ≤ 2 * ((K : ℝ) * R) := by linarith [(abs_le.mp habs).2]
        have hmul0 : 0 ≤ (s c i + (K : ℝ) * R) * (C : ℝ) / (2 * R) := by positivity
        have hle : (s c i + (K : ℝ) * R) * (C : ℝ) / (2 * R) ≤ (C * K : ℝ) := by
          calc (s c i + (K : ℝ) * R) * (C : ℝ) / (2 * R)
              ≤ (2 * ((K : ℝ) * R)) * (C : ℝ) / (2 * R) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg C)) (by positivity)
            _ = (C * K : ℝ) := by field_simp [hRpos.ne']
        have hlt : (C * K : ℝ) < ((C * K + 1 : ℕ) : ℝ) := by norm_cast; exact Nat.lt_succ_self _
        have hfl : ⌊(s c i + (K : ℝ) * R) * (C : ℝ) / (2 * R)⌋ < ((C * K + 1 : ℕ) : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast lt_of_le_of_lt hle hlt)
        exact (Int.toNat_lt (Int.floor_nonneg.mpr hmul0)).mpr hfl⟩
    obtain ⟨c₁, c₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box
      (by simpa [d] using hcard_lt)
    have hex : ∃ n : F, c₁ n ≠ c₂ n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨n, hn⟩ := hex
    let z : F → ℤ := fun j ↦ (c₁ j : ℤ) - (c₂ j : ℤ)
    have hzn : z n ≠ 0 := by have := Fin.val_ne_of_ne hn; dsimp only [z]; omega
    refine ⟨n, z, hzn, hδball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
    intro i
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, Finset.sum_apply]
    have hsum_eq : (∑ j : F, (z j • a j) i) = s c₁ i - s c₂ i := by
      dsimp only [s, z]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
    rw [hsum_eq]
    have hbox_i : (box c₁ i).1 = (box c₂ i).1 := congrArg Fin.val (congrFun hbox i)
    dsimp only [box] at hbox_i
    have hnn₁ : 0 ≤ ⌊(s c₁ i + (K : ℝ) * R) * (C : ℝ) / (2 * R)⌋ := by
      have hlo : 0 ≤ s c₁ i + (K : ℝ) * R := by linarith [(abs_le.mp (hs_bound c₁ i)).1]
      exact Int.floor_nonneg.mpr (by positivity)
    have hnn₂ : 0 ≤ ⌊(s c₂ i + (K : ℝ) * R) * (C : ℝ) / (2 * R)⌋ := by
      have hlo : 0 ≤ s c₂ i + (K : ℝ) * R := by linarith [(abs_le.mp (hs_bound c₂ i)).1]
      exact Int.floor_nonneg.mpr (by positivity)
    have hfl_eq : ⌊(s c₁ i + (K : ℝ) * R) * (C : ℝ) / (2 * R)⌋ =
        ⌊(s c₂ i + (K : ℝ) * R) * (C : ℝ) / (2 * R)⌋ := by omega
    let m : ℤ := ⌊(s c₁ i + (K : ℝ) * R) * (C : ℝ) / (2 * R)⌋
    have ha₁ : (m : ℝ) ≤ (s c₁ i + (K : ℝ) * R) * (C : ℝ) / (2 * R) := Int.floor_le _
    have ha₂ : (s c₁ i + (K : ℝ) * R) * (C : ℝ) / (2 * R) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hb₁ : (m : ℝ) ≤ (s c₂ i + (K : ℝ) * R) * (C : ℝ) / (2 * R) := by
      simpa [m, hfl_eq] using Int.floor_le ((s c₂ i + (K : ℝ) * R) * (C : ℝ) / (2 * R))
    have hb₂ : (s c₂ i + (K : ℝ) * R) * (C : ℝ) / (2 * R) < (m : ℝ) + 1 := by
      simp [m, hfl_eq, Int.lt_floor_add_one]
    have hdiff_lt : |((s c₁ i - s c₂ i) * (C : ℝ) / (2 * R))| < 1 := by
      rw [show (s c₁ i - s c₂ i) * (C : ℝ) / (2 * R) =
        (s c₁ i + (K : ℝ) * R) * (C : ℝ) / (2 * R) -
          (s c₂ i + (K : ℝ) * R) * (C : ℝ) / (2 * R) by ring, abs_lt]
      constructor <;> linarith
    have hCreal : (0 : ℝ) < C := Nat.cast_pos.mpr hCpos
    have habs_mul : |s c₁ i - s c₂ i| * (C : ℝ) / (2 * R) < 1 := by
      rwa [abs_div, abs_mul, abs_of_pos hCreal,
        abs_of_pos (by positivity : 0 < 2 * R)] at hdiff_lt
    rw [div_lt_iff₀ (by positivity : 0 < 2 * R), one_mul] at habs_mul
    exact ((lt_div_iff₀ hCreal).mpr habs_mul).trans hCbound
  · rw [not_nonempty_iff] at hM
    obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
    refine ⟨⟨n₀, hn₀⟩, fun _ ↦ 1, one_ne_zero, ?_⟩
    rw [Subsingleton.elim (∑ j : F, (1 : ℤ) • a j) 0]
    exact mem_of_mem_nhds hU

/-- Every sequence in `(I → ℂˣ)` has distinct terms whose quotient lies in `uArg I M ε`. -/
theorem exists_ne_mul_inv_mem_uArg {I : Type*} (c : ℕ → (I → ℂˣ)) (M : Finset I) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k l : ℕ, k ≠ l ∧ c k * (c l)⁻¹ ∈ uArg I (M : Set I) ε := by
  by_cases hM : M = ∅
  · subst hM; exact ⟨0, 1, zero_ne_one, by simp⟩
  · let g : ℕ → (M → Circle) := fun n i ↦ unitArg (c n i.1)
    obtain ⟨a, _, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (g n))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_tend.cauchySeq ε hε
    refine ⟨φ N, φ (N + 1), hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)),
      fun i hi ↦ ?_⟩
    have hdist : dist (g (φ N) ⟨i, hi⟩ : ℂ) (g (φ (N + 1)) ⟨i, hi⟩ : ℂ) < ε :=
      lt_of_le_of_lt (dist_le_pi_dist (g (φ N)) (g (φ (N + 1))) ⟨i, hi⟩)
        (hN N le_rfl (N + 1) (Nat.le_succ N))
    rw [dist_eq_norm] at hdist; dsimp only [g] at hdist
    have hnorm1 := Circle.norm_coe (unitArg (c (φ (N + 1)) i))
    have hmul : (c (φ N) * (c (φ (N + 1)))⁻¹) i = c (φ N) i * (c (φ (N + 1)) i)⁻¹ := rfl
    rw [hmul, ← unitArg_coe, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
    have hne := Circle.coe_ne_zero (unitArg (c (φ (N + 1)) i))
    rw [show (unitArg (c (φ N) i) : ℂ) * (unitArg (c (φ (N + 1)) i) : ℂ)⁻¹ - 1 =
      ((unitArg (c (φ N) i) : ℂ) - (unitArg (c (φ (N + 1)) i) : ℂ)) *
        (unitArg (c (φ (N + 1)) i) : ℂ)⁻¹ by field_simp [hne],
      norm_mul, norm_inv, hnorm1, inv_one, mul_one]
    exact hdist

/-- For any `F` with `M.card < F.card`, a sequence in `(I → ℂˣ)` admits a nontrivial integer-power
product in `uAbs I M ε`. -/
theorem exists_zpow_prod_mem_uAbs {I : Type*} (c : ℕ → (I → ℂˣ)) (M : Finset I) {ε : ℝ}
    (hε : 0 < ε) {F : Finset ℕ} (hcard : M.card < F.card) :
    ∃ n : F, ∃ z : F → ℤ, z n ≠ 0 ∧ (∏ j : F, c j ^ z j) ∈ uAbs I (M : Set I) ε := by
  obtain ⟨δ, hδpos, hδexp⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt ε hε
  let a : F → M → ℝ := fun j i ↦ Real.log ‖(c j i.1 : ℂ)‖
  obtain ⟨n, z, hzn, hmem⟩ := exists_int_comb_mem_nhds_of_card_gt a
    (by simpa using hcard) (Metric.ball_mem_nhds 0 hδpos)
  refine ⟨n, z, hzn, fun i hi ↦ ?_⟩
  have hnorm_prod : ‖((∏ j : F, c j ^ z j) i : ℂ)‖ =
      Real.exp ((∑ j : F, z j • a j) ⟨i, hi⟩) := by
    rw [Finset.prod_apply, Units.coe_prod, norm_prod, Finset.sum_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, Pi.smul_apply, zsmul_eq_mul,
      mul_comm, Real.exp_mul, Real.exp_log (norm_pos_iff.mpr (Units.ne_zero (c j i))),
      Real.rpow_intCast]
  rw [hnorm_prod]
  have hdist : dist ((∑ j : F, z j • a j) ⟨i, hi⟩) 0 < δ :=
    lt_of_le_of_lt (dist_le_pi_dist (∑ j : F, z j • a j) 0 ⟨i, hi⟩) (Metric.mem_ball.mp hmem)
  simpa [Real.dist_eq] using hδexp hdist

end PigeonholeAndUniversal

/-! ### 3. Powers of Topologically Independent Sequences — Repair and Counterexample -/

section ZpowIndependence

private noncomputable def finsetImageEquivCP {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (hg : Function.Injective g) : s ≃ ↥(s.image g) where
  toFun a := ⟨g a.1, Finset.mem_image_of_mem g a.2⟩
  invFun y := ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
  left_inv a := Subtype.ext <|
    hg (Finset.mem_image.mp (Finset.mem_image_of_mem g a.2)).choose_spec.2
  right_inv y := Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2

@[simp]
private theorem finsetImageEquivCP_apply {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (hg : Function.Injective g) (a : s) :
    ((finsetImageEquivCP s g hg a : ↥(s.image g)) : β) = g a.1 := rfl

private theorem topologicallyIndependent_mono {G : Type*} [CommGroup G] [TopologicalSpace G]
    {A B : Set G} (hAB : A ⊆ B) (hB : TopologicallyIndependent G B) :
    TopologicallyIndependent G A := by
  classical
  refine ⟨fun h1 ↦ hB.1 (hAB h1), fun W hW ↦ ?_⟩
  obtain ⟨U, hU, hUw⟩ := hB.witness hW
  refine ⟨U, hU, fun F z hz f ↦ ?_⟩
  let g : A → B := fun a ↦ ⟨a.1, hAB a.2⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → G) h)
  let e := finsetImageEquivCP F g hg_inj
  let z' : ↥(F.image g) → ℤ := fun b ↦ z (e.symm b)
  have hprod : (∏ b : ↥(F.image g), (b.1 : G) ^ z' b) = ∏ a : F, (a.1 : G) ^ z a := by
    rw [← Fintype.prod_equiv e (fun a : F ↦ (g a : G) ^ z a)
      (fun b : ↥(F.image g) ↦ (b.1 : G) ^ z' b) (fun a ↦ by simp [z', e])]
  simpa [z', e] using hUw (F.image g) z' (hprod ▸ hz) (e f)

/-- Repaired preservation of topological independence under passing to sequences of integer
powers: requiring `∀ n, a n ^ z n ≠ 1` avoids torsion collapse to the identity. -/
theorem topologicallyIndependent_zpow_range {G : Type*} [CommGroup G] [TopologicalSpace G]
    {a : ℕ → G} (ha_inj : Function.Injective a) (hA : TopologicallyIndependent G (Set.range a))
    (z : ℕ → ℤ) (hz_ne : ∀ n : ℕ, a n ^ z n ≠ 1) :
    TopologicallyIndependent G (Set.range fun n ↦ a n ^ z n) := by
  classical
  refine ⟨fun ⟨n, hn⟩ ↦ hz_ne n hn, fun W hW ↦ ?_⟩
  obtain ⟨U, hU, hUw⟩ := hA.witness hW
  refine ⟨U, hU, fun B v hv b ↦ ?_⟩
  let idx : ↥(Set.range fun n ↦ a n ^ z n) → ℕ := fun x ↦ Classical.choose x.2
  have hidx_spec : ∀ x, a (idx x) ^ z (idx x) = x.1 := fun x ↦ Classical.choose_spec x.2
  have hidx_inj : Function.Injective idx := fun x₁ x₂ h ↦
    Subtype.ext ((hidx_spec x₁).symm.trans (h ▸ hidx_spec x₂))
  let g : ↥(Set.range fun n ↦ a n ^ z n) → ↥(Set.range a) := fun x ↦ ⟨a (idx x), ⟨idx x, rfl⟩⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ hidx_inj (ha_inj (congrArg Subtype.val h))
  let e := finsetImageEquivCP B g hg_inj
  let w : ↥(B.image g) → ℤ := fun y ↦ v (e.symm y) * z (idx (e.symm y).1)
  have hterm : ∀ c : B, ((e c : Set.range a) : G) ^ w (e c) = (c.1 : G) ^ v c := fun c ↦ by
    simp only [w, e, Equiv.symm_apply_apply, finsetImageEquivCP_apply]
    change (a (idx c.1)) ^ (v c * z (idx c.1)) = (c.1 : G) ^ v c
    rw [mul_comm (v c), zpow_mul, hidx_spec c.1]
  have hprod : (∏ y : ↥(B.image g), (y.1 : G) ^ w y) = ∏ c : B, (c.1 : G) ^ v c := by
    rw [← Fintype.prod_equiv e (fun c : B ↦ ((e c : Set.range a) : G) ^ w (e c))
      (fun y : ↥(B.image g) ↦ (y.1 : G) ^ w y) (fun _ ↦ rfl)]
    exact Finset.prod_congr rfl fun c _ ↦ hterm c
  simpa [hterm b] using hUw (B.image g) w (hprod ▸ hv) (e b)

/-- Under `T1Space`, non-identity powers `n ↦ a n ^ z n` of a faithfully indexed topologically
independent sequence remain faithfully indexed. -/
theorem injective_zpow_of_topologicallyIndependent {G : Type*} [CommGroup G] [TopologicalSpace G]
    [T1Space G] {a : ℕ → G} (ha_inj : Function.Injective a)
    (hA : TopologicallyIndependent G (Set.range a)) (z : ℕ → ℤ)
    (hz_ne : ∀ n : ℕ, a n ^ z n ≠ 1) :
    Function.Injective fun n ↦ a n ^ z n := by
  classical
  intro k l hkl
  by_contra hne
  let ak : Set.range a := ⟨a k, ⟨k, rfl⟩⟩
  let al : Set.range a := ⟨a l, ⟨l, rfl⟩⟩
  have hak_al : ak ≠ al := fun h ↦ hne (ha_inj (congrArg Subtype.val h))
  obtain ⟨U, hU, hUw⟩ := hA.witness (isOpen_compl_singleton.mem_nhds (Ne.symm (hz_ne k)))
  let B : Finset (Set.range a) := {ak, al}
  let w : B → ℤ := fun x ↦ if x.1 = ak then z k else -z l
  have hprod : (∏ x : B, (x.1 : G) ^ w x) = 1 := by
    rw [Finset.prod_coe_sort B (fun x : Set.range a ↦ (x : G) ^ (if x = ak then z k else -z l)),
      Finset.prod_pair hak_al, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (hak_al h.symm).elim]
    simp only [ak, al, zpow_neg, hkl, mul_inv_cancel]
  have hw := hUw B w (hprod ▸ mem_of_mem_nhds hU) ⟨ak, Finset.mem_insert_self ak {al}⟩
  simp only [w, ↓reduceIte] at hw
  exact hw rfl

/-- Counterexample showing that a faithfully indexed topologically independent sequence in
`ℕ → ℂˣ` can collapse to `{1}` when raised to nonzero even powers `z n = 2`. -/
theorem counterexample_lemma_zpow_topologicallyIndependent :
    let G := ℕ → ℂˣ
    let a : ℕ → G := fun n k ↦ if k = n then (-1 : ℂˣ) else 1
    let z : ℕ → ℤ := fun _ ↦ 2
    Function.Injective a ∧
      TopologicallyIndependent G (Set.range a) ∧
      (∀ n, z n ≠ 0) ∧
      ¬ TopologicallyIndependent G (Set.range fun n ↦ a n ^ z n) ∧
      ¬ Function.Injective (fun n ↦ a n ^ z n) := by
  classical
  intro G a z
  have hneg1 : (-1 : ℂˣ) ≠ 1 := fun h ↦ by have hv := congrArg Units.val h; norm_num at hv
  have ha_inj : Function.Injective a := fun k l hkl ↦ by
    have h := congrFun hkl k; dsimp only [a] at h; simp only [↓reduceIte] at h
    split_ifs at h with hkl'
    · exact hkl'
    · exact (hneg1 h).elim
  have hA : TopologicallyIndependent G (Set.range a) := by
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun W hW ↦ ?_⟩
    · have h := congrFun hn n; dsimp only [a] at h; simp only [↓reduceIte] at h; exact hneg1 h
    · rw [nhds_pi, Filter.mem_pi'] at hW
      obtain ⟨F, V, hV, hFV⟩ := hW
      refine ⟨{f : G | ∀ i ∈ F, f i ∈ V i},
        set_pi_mem_nhds F.finite_toSet (fun i _ ↦ hV i), fun B w hw b ↦ hFV fun i hiF ↦ ?_⟩
      obtain ⟨n, hn⟩ := b.1.2
      by_cases hin : i = n
      · subst hin
        have hcoord : ((b.1 : G) ^ w b) i = (∏ b' : B, (b'.1 : G) ^ w b') i := by
          rw [Finset.prod_apply]; symm
          refine Finset.prod_eq_single b (fun b' _ hb' ↦ ?_)
            (fun hnot ↦ (hnot (Finset.mem_univ b)).elim)
          obtain ⟨m, hm⟩ := b'.1.2
          have hmn : i ≠ m := fun h ↦ hb' (Subtype.ext (Subtype.ext (hm.symm.trans (h ▸ hn))))
          change (b'.1.1 i) ^ w b' = 1; rw [← hm]; dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ (hmn h).elim, one_zpow]
        rw [hcoord]; exact hw i hiF
      · have hone : ((b.1 : G) ^ w b) i = 1 := by
          change (b.1.1 i) ^ w b = 1; rw [← hn]; dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ (hin h).elim, one_zpow]
        rw [hone]; exact mem_of_mem_nhds (hV i)
  have hsq : ∀ n, a n ^ z n = 1 := fun n ↦ by
    funext k; apply Units.ext
    change (((a n k) ^ (2 : ℤ) : ℂˣ) : ℂ) = 1
    rw [Units.val_zpow_eq_zpow_val]; dsimp only [a]; split_ifs <;> norm_num
  exact ⟨ha_inj, hA, fun _ ↦ by norm_num, fun hB ↦ hB.not_one_mem ⟨0, hsq 0⟩,
    fun hinj ↦ zero_ne_one (hinj ((hsq 0).trans (hsq 1).symm))⟩

end ZpowIndependence

/-! ### 4. Finiteness of Non-Unit-Modulus and Non-Identity Coordinates -/

section CoordinateFiniteness

private theorem exists_nat_zpow_notMem_uAbs_singleton {I : Type*} (x : I → ℂˣ) {i : I}
    (hx : ‖(x i : ℂ)‖ ≠ 1) :
    ∃ z₀ : ℕ, 1 ≤ z₀ ∧ ∀ z : ℤ, (z₀ : ℤ) ≤ |z| → x ^ z ∉ uNbhd I {i} (1 / 2) := by
  have hpos : 0 < ‖(x i : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero (x i))
  have hstep : ∀ {r : ℝ}, 1 < r → ∃ k : ℕ, 1 ≤ k ∧ 2 ≤ r ^ k := fun {r} hr ↦ by
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually
      (Filter.eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
    exact ⟨max k 1, le_max_right _ _, hk (max k 1) (le_max_left _ _)⟩
  have habs_ge : ∀ {r : ℝ} {k : ℕ}, 1 < r → 2 ≤ r ^ k →
      ∀ z : ℤ, (k : ℤ) ≤ |z| → (1 / 2 : ℝ) ≤ |r ^ z - 1| := by
    intro r k hr hrk z hz
    have hr_pos : 0 < r := zero_lt_one.trans hr
    rcases le_or_gt 0 z with hz0 | hz0
    · lift z to ℕ using hz0
      have hkz : k ≤ z :=
        Int.ofNat_le.mp (by simpa [abs_of_nonneg (Int.natCast_nonneg z)] using hz)
      have hpow : (2 : ℝ) ≤ r ^ (z : ℤ) := by
        simpa [zpow_natCast] using hrk.trans (pow_le_pow_right₀ hr.le hkz)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hkz : k ≤ (-z).natAbs := by
        have hposz : 0 ≤ -z := by linarith
        rw [← Int.ofNat_le]
        simpa [Int.natAbs_of_nonneg hposz, abs_of_neg hz0] using hz
      have hpow : (2 : ℝ) ≤ r ^ (-z) := by
        have hzneg : -z = ((-z).natAbs : ℤ) := (Int.natAbs_of_nonneg (by linarith)).symm
        rw [hzneg, zpow_natCast]
        exact hrk.trans (pow_le_pow_right₀ hr.le hkz)
      have hinv : r ^ z ≤ 1 / 2 := by
        have heq : r ^ z = (r ^ (-z))⁻¹ := by rw [zpow_neg, inv_inv]
        rw [heq]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [abs_of_nonpos (by linarith)]
      linarith
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hinv_gt : 1 < ‖(x i : ℂ)‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
    obtain ⟨k, hk1, hk2⟩ := hstep hinv_gt
    refine ⟨k, hk1, fun z hz hmem ↦ ?_⟩
    have hnorm : |‖((x ^ z) i : ℂ)‖ - 1| < 1 / 2 := (mem_uNbhd.mp hmem).2 i (Set.mem_singleton i)
    have heq : ‖((x ^ z) i : ℂ)‖ = (‖(x i : ℂ)‖⁻¹) ^ (-z) := by
      rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, inv_zpow, zpow_neg, inv_inv]
    have hge := habs_ge hinv_gt hk2 (-z) (by simpa [abs_neg] using hz)
    rw [heq] at hnorm
    linarith
  · obtain ⟨k, hk1, hk2⟩ := hstep hgt
    refine ⟨k, hk1, fun z hz hmem ↦ ?_⟩
    have hnorm : |‖((x ^ z) i : ℂ)‖ - 1| < 1 / 2 := (mem_uNbhd.mp hmem).2 i (Set.mem_singleton i)
    have heq : ‖((x ^ z) i : ℂ)‖ = ‖(x i : ℂ)‖ ^ z := by
      rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow]
    have hge := habs_ge hgt hk2 z hz
    rw [heq] at hnorm
    linarith

/-- If `A` is topologically independent in `(I → ℂˣ)`, then for each coordinate `i : I`, only
finitely many `a ∈ A` have `‖(a i : ℂ)‖ ≠ 1`. -/
theorem finite_norm_coe_ne_one_of_topologicallyIndependent {I : Type*} {A : Set (I → ℂˣ)}
    (hA : TopologicallyIndependent (I → ℂˣ) A) (i : I) :
    {a ∈ A | ‖(a i : ℂ)‖ ≠ 1}.Finite := by
  classical
  by_contra hinf
  have hinf' : {a ∈ A | ‖(a i : ℂ)‖ ≠ 1}.Infinite := Set.not_finite.mp hinf
  let emb := hinf'.natEmbedding
  let a : ℕ → (I → ℂˣ) := fun n ↦ (emb n).1
  have ha_inj : Function.Injective a := fun n m h ↦ emb.injective (Subtype.ext h)
  have ha_mem : ∀ n, a n ∈ A := fun n ↦ (emb n).2.1
  have ha_ne : ∀ n, ‖(a n i : ℂ)‖ ≠ 1 := fun n ↦ (emb n).2.2
  choose z₀ hz₀_pos hz₀_out using fun n ↦ exists_nat_zpow_notMem_uAbs_singleton (a n) (ha_ne n)
  let b : ℕ → (I → ℂˣ) := fun n ↦ a n ^ (z₀ n : ℤ)
  have hb_out : ∀ (n : ℕ) (z : ℤ), z ≠ 0 → b n ^ z ∉ uNbhd I {i} (1 / 2) := by
    intro n z hz
    have hpow : b n ^ z = a n ^ ((z₀ n : ℤ) * z) := by dsimp only [b]; rw [← zpow_mul]
    rw [hpow]
    refine hz₀_out n ((z₀ n : ℤ) * z) ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs hz)
  have hb_ne_one : ∀ n, b n ≠ 1 := fun n h1 ↦ by
    have := hb_out n 1 one_ne_zero
    rw [zpow_one, h1] at this
    exact this (by simp [uNbhd])
  have hrange_a : TopologicallyIndependent (I → ℂˣ) (Set.range a) :=
    topologicallyIndependent_mono (by rintro _ ⟨n, rfl⟩; exact ha_mem n) hA
  have hB : TopologicallyIndependent (I → ℂˣ) (Set.range b) :=
    topologicallyIndependent_zpow_range ha_inj hrange_a (fun n ↦ (z₀ n : ℤ)) hb_ne_one
  have hb_inj : Function.Injective b :=
    injective_zpow_of_topologicallyIndependent ha_inj hrange_a (fun n ↦ (z₀ n : ℤ)) hb_ne_one
  obtain ⟨U, hU, hUw⟩ :=
    hB.witness (uNbhd_mem_nhds_one (Set.finite_singleton i) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M, ε, hε, hMsub⟩ := exists_uNbhd_subset_of_mem_nhds_one hU
  let m : ℕ := M.card + 1
  let F : ℕ → Finset ℕ := fun k ↦ Finset.Ico (k * m) ((k + 1) * m)
  have hF_card : ∀ k, M.card < (F k).card := fun k ↦ by
    simp only [F, Nat.card_Ico]
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    rw [hmul, Nat.add_sub_cancel_left]
    exact Nat.lt_succ_self M.card
  have hF_disj : ∀ {k l : ℕ}, k ≠ l → Disjoint (F k) (F l) := fun {k l} hkl ↦ by
    rw [Finset.disjoint_left]
    intro j hjk hjl
    simp only [F, Finset.mem_Ico] at hjk hjl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hk1 : (k + 1) * m ≤ l * m := Nat.mul_le_mul_right m hlt
      exact absurd (lt_of_lt_of_le hjk.2 hk1) (not_lt.mpr hjl.1)
    · have hl1 : (l + 1) * m ≤ k * m := Nat.mul_le_mul_right m hgt
      exact absurd (lt_of_lt_of_le hjl.2 hl1) (not_lt.mpr hjk.1)
  let δ : ℝ := min (1 / 2) (ε / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  choose nk wk hwk_ne hck_abs using fun k ↦ exists_zpow_prod_mem_uAbs b M hδpos (hF_card k)
  let c : ℕ → (I → ℂˣ) := fun k ↦ ∏ j : F k, b j ^ wk k j
  obtain ⟨k, l, hkl, harg⟩ := exists_ne_mul_inv_mem_uArg c M hε
  have hmemU : c k * (c l)⁻¹ ∈ U := hMsub ⟨harg, mul_inv_mem_uAbs hε (hck_abs k) (hck_abs l)⟩
  let g : ℕ → ↥(Set.range b) := fun j ↦ ⟨b j, ⟨j, rfl⟩⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ hb_inj (congrArg Subtype.val h)
  let S : Finset (Set.range b) := (F k ∪ F l).image g
  let w : S → ℤ := fun x ↦
    let j := (Finset.mem_image.mp (show x.1 ∈ (F k ∪ F l).image g from x.2)).choose
    if hj : j ∈ F k then wk k ⟨j, hj⟩ else if hj' : j ∈ F l then -wk l ⟨j, hj'⟩ else 0
  have hw_eval : ∀ j (hj : j ∈ F k ∪ F l), w ⟨g j, Finset.mem_image_of_mem g hj⟩ =
      if hj' : j ∈ F k then wk k ⟨j, hj'⟩ else if hj'' : j ∈ F l then -wk l ⟨j, hj''⟩ else 0 := by
    intro j hj; dsimp only [w]
    have hmem_img : g j ∈ (F k ∪ F l).image g := Finset.mem_image_of_mem g hj
    rw [hg_inj (Finset.mem_image.mp hmem_img).choose_spec.2]
  have hprod_S : (∏ x : S, (x.1 : I → ℂˣ) ^ w x) = c k * (c l)⁻¹ := by
    let e := finsetImageEquivCP (F k ∪ F l) g hg_inj
    have hS_eq : (∏ x : S, (x.1 : I → ℂˣ) ^ w x) =
        ∏ j ∈ F k ∪ F l, b j ^ (if hj' : j ∈ F k then wk k ⟨j, hj'⟩
          else if hj'' : j ∈ F l then -wk l ⟨j, hj''⟩ else 0) := by
      rw [← Fintype.prod_equiv e
        (fun j : ↥(F k ∪ F l) ↦ ((e j : Set.range b) : I → ℂˣ) ^ w (e j))
        (fun x : S ↦ (x.1 : I → ℂˣ) ^ w x) (fun _ ↦ rfl),
        ← Finset.prod_coe_sort (F k ∪ F l) (fun j ↦ b j ^ (if hj' : j ∈ F k then wk k ⟨j, hj'⟩
          else if hj'' : j ∈ F l then -wk l ⟨j, hj''⟩ else 0))]
      exact Finset.prod_congr rfl fun j _ ↦ congrArg (b j.1 ^ ·) (hw_eval j.1 j.2)
    rw [hS_eq, Finset.prod_union (hF_disj hkl)]
    have hck_eq : c k = ∏ j ∈ F k, b j ^ (if hj : j ∈ F k then wk k ⟨j, hj⟩ else 0) := by
      dsimp only [c]
      rw [← Finset.prod_coe_sort (F k)
        (fun j ↦ b j ^ (if hj : j ∈ F k then wk k ⟨j, hj⟩ else 0))]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
    have hcl_eq : (c l)⁻¹ = ∏ j ∈ F l, b j ^ (-if hj : j ∈ F l then wk l ⟨j, hj⟩ else 0) := by
      have h1 : c l = ∏ j ∈ F l, b j ^ (if hj : j ∈ F l then wk l ⟨j, hj⟩ else 0) := by
        dsimp only [c]
        rw [← Finset.prod_coe_sort (F l)
          (fun j ↦ b j ^ (if hj : j ∈ F l then wk l ⟨j, hj⟩ else 0))]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
      rw [h1, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (zpow_neg _ _).symm
    have hdisj := Finset.disjoint_right.mp (hF_disj hkl)
    congr 1
    · rw [hck_eq]; exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
    · rw [hcl_eq]; exact Finset.prod_congr rfl fun j hj ↦ by simp [hdisj hj, hj]
  have hn_mem : g (nk k).1 ∈ S :=
    Finset.mem_image_of_mem g (Finset.mem_union_left (F l) (nk k).2)
  have hw_res := hUw S w (hprod_S ▸ hmemU) ⟨g (nk k).1, hn_mem⟩
  rw [hw_eval (nk k).1 (Finset.mem_union_left (F l) (nk k).2),
    dite_eq_left_of_eq_true (eq_true (nk k).2)] at hw_res
  exact hb_out (nk k).1 (wk k (nk k)) (hwk_ne k) hw_res

private theorem exists_zpow_notMem_uNbhd_singleton_one {I : Type*} (x : I → ℂˣ) {i : I}
    (hx : x i ≠ 1) :
    ∃ z : ℤ, x ^ z ∉ uNbhd I {i} 1 := by
  by_cases hnorm : ‖(x i : ℂ)‖ = 1
  · let θ : ℝ := Complex.arg (x i : ℂ)
    have hθ_ne : θ ≠ 0 := fun h0 ↦ by
      apply hx; apply Units.ext
      obtain ⟨hre_nn, him0⟩ := Complex.arg_eq_zero_iff.mp h0
      have hre : ((x i : ℂ).re : ℂ) = (x i : ℂ) := Complex.ext (by simp) (by simp [him0])
      have hnorm_re : (x i : ℂ).re = ‖(x i : ℂ)‖ := by
        have h1 : ‖((x i : ℂ).re : ℂ)‖ = ‖(x i : ℂ)‖ := congrArg norm hre
        rwa [Complex.norm_real, Real.norm_of_nonneg hre_nn] at h1
      rw [← hre, hnorm_re, hnorm, Complex.ofReal_one, Units.val_one]
    have hθ_abs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
    have hθ_abs_le : |θ| ≤ Real.pi := Complex.abs_arg_le_pi _
    obtain ⟨k, hk_lo, hk_hi⟩ :
        ∃ k : ℕ, Real.pi / 3 ≤ (k : ℝ) * |θ| ∧ (k : ℝ) * |θ| ≤ Real.pi := by
      by_cases hbig : Real.pi / 3 ≤ |θ|
      · exact ⟨1, by simpa using hbig, by simpa using hθ_abs_le⟩
      · have hlt : |θ| < Real.pi / 3 := not_le.mp hbig
        refine ⟨Nat.ceil (Real.pi / (2 * |θ|)), ?_, ?_⟩
        · have h1 : Real.pi / 2 ≤ (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) * |θ| := by
            calc Real.pi / 2 = (Real.pi / (2 * |θ|)) * |θ| := by field_simp [hθ_abs_pos.ne']
              _ ≤ (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) * |θ| :=
                mul_le_mul_of_nonneg_right (Nat.le_ceil _) hθ_abs_pos.le
          linarith [Real.pi_pos]
        · have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.pi / (2 * |θ|))
          have h1 : (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) * |θ| < Real.pi / 2 + |θ| := by
            calc (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) * |θ|
                < (Real.pi / (2 * |θ|) + 1) * |θ| := mul_lt_mul_of_pos_right hceil hθ_abs_pos
              _ = Real.pi / 2 + |θ| := by field_simp [hθ_abs_pos.ne']
          linarith
    have hcos_le : Real.cos ((k : ℝ) * θ) ≤ 1 / 2 := by
      have heq : Real.cos ((k : ℝ) * θ) = Real.cos ((k : ℝ) * |θ|) := by
        rcases le_or_gt 0 θ with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
      rw [heq, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hk_hi hk_lo
    have hxi_exp : (x i : ℂ) = Complex.exp (θ * Complex.I) := by
      simpa [θ, hnorm] using (Complex.norm_mul_exp_arg_mul_I (x i : ℂ)).symm
    let φ : ℝ := (k : ℝ) * θ
    have hpow_exp : ((x ^ (k : ℤ)) i : ℂ) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, zpow_natCast, hxi_exp, ← Complex.exp_nat_mul]
      have harg_eq : (k : ℂ) * (↑θ * Complex.I) = (φ : ℂ) * Complex.I := by
        dsimp only [φ]; push_cast; ring
      rw [harg_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnorm_pow : ‖((x ^ (k : ℤ)) i : ℂ)‖ = 1 := by
      rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hnorm, one_zpow]
    have hdist_ge : 1 ≤ ‖((x ^ (k : ℤ)) i : ℂ) / (‖((x ^ (k : ℤ)) i : ℂ)‖ : ℂ) - 1‖ := by
      rw [hnorm_pow, Complex.ofReal_one, div_one, hpow_exp,
        ← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, ← Complex.normSq_eq_norm_sq]
      have hz_eq : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I - 1 =
          ⟨Real.cos φ - 1, Real.sin φ⟩ :=
        Complex.ext
          (by simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_re]; ring)
          (by simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im]; ring)
      rw [hz_eq, Complex.normSq_mk]
      nlinarith [Real.cos_sq_add_sin_sq φ, hcos_le]
    exact ⟨k, fun hmem ↦ by linarith [(mem_uNbhd.mp hmem).1 i (Set.mem_singleton i)]⟩
  · have hpos : 0 < ‖(x i : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero (x i))
    rcases lt_or_gt_of_ne hnorm with hlt | hgt
    · have hinv_gt : 1 < ‖(x i : ℂ)‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
      obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hinv_gt).eventually
        (Filter.eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
      refine ⟨-(m : ℤ), fun hmem ↦ ?_⟩
      have habs := (mem_uNbhd.mp hmem).2 i (Set.mem_singleton i)
      have heq : ‖((x ^ (-(m : ℤ))) i : ℂ)‖ = (‖(x i : ℂ)‖⁻¹) ^ m := by
        rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, zpow_neg, zpow_natCast, inv_pow]
      rw [heq] at habs
      linarith [(abs_lt.mp habs).2, hm m le_rfl]
    · obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually
        (Filter.eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
      refine ⟨(m : ℤ), fun hmem ↦ ?_⟩
      have habs := (mem_uNbhd.mp hmem).2 i (Set.mem_singleton i)
      have heq : ‖((x ^ (m : ℤ)) i : ℂ)‖ = ‖(x i : ℂ)‖ ^ m := by
        rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, zpow_natCast]
      rw [heq] at habs
      linarith [(abs_lt.mp habs).2, hm m le_rfl]

/-- If `A` is topologically independent in `(I → ℂˣ)`, then for each coordinate `i : I`, only
finitely many `a ∈ A` satisfy `a i ≠ 1`. -/
theorem finite_apply_ne_one_of_topologicallyIndependent {I : Type*} {A : Set (I → ℂˣ)}
    (hA : TopologicallyIndependent (I → ℂˣ) A) (i : I) :
    {a ∈ A | a i ≠ 1}.Finite := by
  classical
  by_contra hinf
  have hinf' : {a ∈ A | a i ≠ 1}.Infinite := Set.not_finite.mp hinf
  let emb := hinf'.natEmbedding
  let a : ℕ → (I → ℂˣ) := fun n ↦ (emb n).1
  have ha_inj : Function.Injective a := fun _ _ h ↦ emb.injective (Subtype.ext h)
  have ha_mem : ∀ n, a n ∈ A := fun n ↦ (emb n).2.1
  have ha_ne : ∀ n, a n i ≠ 1 := fun n ↦ (emb n).2.2
  obtain ⟨U, hU, hUw⟩ := hA.witness (uNbhd_mem_nhds_one (Set.finite_singleton i) one_pos)
  obtain ⟨M, ε, hε, hMsub⟩ := exists_uNbhd_subset_of_mem_nhds_one hU
  have hfin_norm : ∀ j ∈ M, {n : ℕ | ‖(a n j : ℂ)‖ ≠ 1}.Finite := fun j _ ↦
    (finite_norm_coe_ne_one_of_topologicallyIndependent hA j).preimage ha_inj.injOn |>.subset
      fun n hn ↦ ⟨ha_mem n, hn⟩
  let K : Finset ℕ := M.biUnion fun j ↦ if hj : j ∈ M then (hfin_norm j hj).toFinset else ∅
  let N : ℕ := K.sup id + 1
  have hnorm_one : ∀ n ≥ N, ∀ j ∈ M, ‖(a n j : ℂ)‖ = 1 := fun n hn j hj ↦ by
    by_contra hne
    have hnK : n ∈ K := Finset.mem_biUnion.mpr
      ⟨j, hj, by simp [hj, (hfin_norm j hj).mem_toFinset, hne]⟩
    have hle : n ≤ K.sup id := Finset.le_sup (f := id) hnK
    omega
  let a' : ℕ → (I → ℂˣ) := fun n ↦ a (n + N)
  have ha'_inj : Function.Injective a' := fun _ _ h ↦ by have := ha_inj h; omega
  have ha'_norm : ∀ n, ∀ j ∈ M, ‖(a' n j : ℂ)‖ = 1 := fun n j hj ↦
    hnorm_one (n + N) (Nat.le_add_left N n) j hj
  choose z hz using fun n ↦ exists_zpow_notMem_uNbhd_singleton_one (a' n) (ha_ne (n + N))
  let c : ℕ → (I → ℂˣ) := fun n ↦ a' n ^ z n
  obtain ⟨k, l, hkl, harg⟩ := exists_ne_mul_inv_mem_uArg c M hε
  have habs : c k * (c l)⁻¹ ∈ uAbs I (M : Set I) ε := fun j hj ↦ by
    have hnk : ‖(c k j : ℂ)‖ = 1 := by
      dsimp only [c]
      rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, ha'_norm k j hj, one_zpow]
    have hnl : ‖(c l j : ℂ)‖ = 1 := by
      dsimp only [c]
      rw [Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, ha'_norm l j hj, one_zpow]
    have hmul : (c k * (c l)⁻¹) j = c k j * (c l j)⁻¹ := rfl
    rw [hmul, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, hnk, hnl,
      inv_one, mul_one, sub_self, abs_zero]
    exact hε
  have hmemU : c k * (c l)⁻¹ ∈ U := hMsub ⟨harg, habs⟩
  let ak : A := ⟨a' k, ha_mem (k + N)⟩
  let al : A := ⟨a' l, ha_mem (l + N)⟩
  have hak_al : ak ≠ al := fun h ↦ hkl (ha'_inj (congrArg (Subtype.val : A → I → ℂˣ) h))
  let B : Finset A := {ak, al}
  let w : B → ℤ := fun x ↦ if x.1 = ak then z k else -z l
  have hprod : (∏ x : B, (x.1 : I → ℂˣ) ^ w x) = c k * (c l)⁻¹ := by
    rw [Finset.prod_coe_sort B (fun x : A ↦ (x : I → ℂˣ) ^ (if x = ak then z k else -z l)),
      Finset.prod_pair hak_al, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (hak_al h.symm).elim]
    simp only [ak, al, zpow_neg, c]
  have hw := hUw B w (hprod ▸ hmemU) ⟨ak, Finset.mem_insert_self ak {al}⟩
  simp only [w, ↓reduceIte] at hw
  exact hz k hw

end CoordinateFiniteness

/-! ### 5. Main Characterization (`(I → ℂˣ)`), Precompact & Compactly Generated Groups -/

section MainCharacterization

/-- A subset `A` of `(I → ℂˣ)` with `1 ∉ A` is topologically independent if and only if
`IsKaltonDirectSum (I → ℂˣ) A` holds. -/
theorem isKaltonDirectSum_iff_topologicallyIndependent_pi_complexUnits {I : Type*}
    {A : Set (I → ℂˣ)} (h1 : (1 : I → ℂˣ) ∉ A) :
    IsKaltonDirectSum (I → ℂˣ) A ↔ TopologicallyIndependent (I → ℂˣ) A := by
  rw [isKaltonDirectSum_iff_topologicallyIndependent_and_absolutelyCauchySummable h1]
  refine ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, fun V hV ↦ ?_⟩⟩
  classical
  obtain ⟨M, ε, hε, hMsub⟩ := exists_uNbhd_subset_of_mem_nhds_one hV
  have hfin : ∀ i ∈ M, {a ∈ A | a i ≠ 1}.Finite := fun i _ ↦
    finite_apply_ne_one_of_topologicallyIndependent hA i
  let F : Finset (I → ℂˣ) := M.biUnion fun i ↦ if hi : i ∈ M then (hfin i hi).toFinset else ∅
  refine ⟨F, fun a ha ↦ ?_, fun x hx ↦ hMsub ?_⟩
  · obtain ⟨i, hiM, hai⟩ := Finset.mem_biUnion.mp ha
    rw [dite_eq_left_of_eq_true (eq_true hiM), Set.Finite.mem_toFinset] at hai; exact hai.1
  · have htriv : ∀ y ∈ Subgroup.closure (A \ (F : Set (I → ℂˣ))), ∀ i ∈ M, y i = 1 := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem b hb =>
        intro i hiM; by_contra hbi
        exact hb.2 (Finset.mem_biUnion.mpr ⟨i, hiM, by simp [hiM, (hfin i hiM).mem_toFinset,
          hb.1, hbi]⟩)
      | one => intro _ _; rfl
      | mul u v _ _ hu hv => intro i hiM; simp [hu i hiM, hv i hiM]
      | inv u _ hu => intro i hiM; simp [hu i hiM]
    exact ⟨fun i hi ↦ by simpa [htriv x hx i hi] using hε,
      fun i hi ↦ by simpa [htriv x hx i hi] using hε⟩

/-- In any topological group `G` admitting a continuous group embedding into `(I → ℂˣ)`, a
subset `A` with `1 ∉ A` is topologically independent if and only if `IsKaltonDirectSum G A`. -/
theorem isKaltonDirectSum_iff_topologicallyIndependent_of_isEmbedding_pi_complexUnits
    {G : Type*} [CommGroup G] [TopologicalSpace G] {I : Type*} (φ : G →* (I → ℂˣ))
    (hφ : IsEmbedding φ) {A : Set G} (h1 : (1 : G) ∉ A) :
    IsKaltonDirectSum G A ↔ TopologicallyIndependent G A := by
  have h1' : (1 : I → ℂˣ) ∉ φ '' A := fun ⟨a, ha, ha1⟩ ↦
    h1 (hφ.injective (ha1.trans (map_one φ).symm) ▸ ha)
  exact ⟨fun hK ↦ TopologicallyIndependent.of_isEmbedding φ hφ
      ((isKaltonDirectSum_iff_topologicallyIndependent_pi_complexUnits h1').mp
        (IsKaltonDirectSum.comp_isEmbedding φ hφ hK)),
    fun hA ↦ IsKaltonDirectSum.of_isEmbedding φ hφ
      ((isKaltonDirectSum_iff_topologicallyIndependent_pi_complexUnits h1').mpr
        (TopologicallyIndependent.comp_isEmbedding φ hφ hA))⟩

private theorem circle_toUnits_isEmbedding : IsEmbedding Circle.toUnits := by
  have hcomp : (Units.val : ℂˣ → ℂ) ∘ (Circle.toUnits : Circle → ℂˣ) = Subtype.val := rfl
  have hemb : IsEmbedding ((Units.val : ℂˣ → ℂ) ∘ (Circle.toUnits : Circle → ℂˣ)) :=
    hcomp ▸ IsEmbedding.subtypeVal
  exact hemb.of_comp (Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val)
    Units.continuous_val

/-- Every compact Hausdorff abelian topological group embeds as a topological subgroup of a
product of circles indexed by its Pontryagin dual. -/
theorem exists_isEmbedding_pi_circle_of_compactSpace (K : Type u) [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] :
    ∃ (I : Type u) (φ : K →* (I → Circle)), IsEmbedding φ := by
  let φ : K →* (PontryaginDual K → Circle) :=
    { toFun := fun x χ ↦ χ x
      map_one' := by funext χ; exact map_one χ
      map_mul' := fun x y ↦ by funext χ; exact map_mul χ x y }
  refine ⟨PontryaginDual K, φ, ?_⟩
  have hcont : Continuous φ := continuous_pi fun χ ↦ map_continuous χ
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    by_contra hne; obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne hne
    exact hχ (congrFun hxy χ)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- Every compact Hausdorff abelian topological group embeds as a topological subgroup of a
product of `ℂˣ`. -/
theorem exists_isEmbedding_pi_complexUnits_of_compactSpace (K : Type u) [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] :
    ∃ (I : Type u) (φ : K →* (I → ℂˣ)), IsEmbedding φ := by
  obtain ⟨I, ψ, hψ⟩ := exists_isEmbedding_pi_circle_of_compactSpace K
  let ι : (I → Circle) →* (I → ℂˣ) :=
    { toFun := fun f i ↦ Circle.toUnits (f i), map_one' := by funext i; simp,
      map_mul' := fun f g ↦ by funext i; simp }
  exact ⟨I, ι.comp ψ, (IsEmbedding.piMap fun _ ↦ circle_toUnits_isEmbedding).comp hψ⟩

/-- In a precompact Hausdorff commutative topological group `G`, a set `A` with `1 ∉ A` is
topologically independent if and only if `IsKaltonDirectSum G A` holds. -/
theorem isKaltonDirectSum_iff_topologicallyIndependent_of_isPrecompact {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TopologicalGroup.IsPrecompact G]
    {A : Set G} (h1 : (1 : G) ∉ A) :
    IsKaltonDirectSum G A ↔ TopologicallyIndependent G A := by
  obtain ⟨I, ψ, hψ⟩ := exists_isEmbedding_pi_complexUnits_of_compactSpace (RaikovCompletion G)
  exact isKaltonDirectSum_iff_topologicallyIndependent_of_isEmbedding_pi_complexUnits
    (ψ.comp (RaikovCompletion.coeHom G).toMonoidHom)
    (hψ.comp (RaikovCompletion.isEmbedding_coeHom G)) h1

/-- In a compact Hausdorff commutative topological group `G`, a set `A` with `1 ∉ A` is
topologically independent if and only if `IsKaltonDirectSum G A` holds. -/
theorem isKaltonDirectSum_iff_topologicallyIndependent_of_compactSpace {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {A : Set G}
    (h1 : (1 : G) ∉ A) :
    IsKaltonDirectSum G A ↔ TopologicallyIndependent G A := by
  have : TopologicalGroup.IsPrecompact G := TopologicalGroup.IsPrecompact.of_compactSpace G
  exact isKaltonDirectSum_iff_topologicallyIndependent_of_isPrecompact h1

private noncomputable def realToComplexUnits : Multiplicative ℝ →* ℂˣ where
  toFun x := Units.mk0 (Complex.ofReal (Real.exp (Multiplicative.toAdd x)))
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Real.exp_add]

private theorem isEmbedding_realToComplexUnits : IsEmbedding realToComplexUnits := by
  let inv : ℂˣ → Multiplicative ℝ := fun u ↦ Multiplicative.ofAdd (Real.log ‖(u : ℂ)‖)
  have hcont : Continuous realToComplexUnits := Units.isEmbedding_val₀.continuous_iff.mpr
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_toAdd))
  have hinv_cont : Continuous inv := continuous_ofAdd.comp
    (Continuous.log (continuous_norm.comp Units.continuous_val)
      fun u ↦ norm_ne_zero_iff.mpr (Units.ne_zero u))
  have hleft : LeftInverse inv realToComplexUnits := fun x ↦ by
    dsimp only [inv, realToComplexUnits, MonoidHom.coe_mk, OneHom.coe_mk]; simp
  exact hleft.isEmbedding hinv_cont hcont

private noncomputable def intToComplexUnits : Multiplicative ℤ →* ℂˣ :=
  realToComplexUnits.comp
    { toFun := fun n ↦ Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ℝ)
      map_one' := by simp
      map_mul' := fun m n ↦ by simp [Int.cast_add] }

private theorem isEmbedding_intToComplexUnits : IsEmbedding intToComplexUnits := by
  have _ : DiscreteTopology (Multiplicative ℤ) := inferInstanceAs (DiscreteTopology ℤ)
  let castHom : Multiplicative ℤ → Multiplicative ℝ :=
    fun n ↦ Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ℝ)
  have hcomp : (intToComplexUnits : Multiplicative ℤ → ℂˣ) = realToComplexUnits ∘ castHom := rfl
  have hcast_inj : Function.Injective castHom := fun m n h ↦
    Multiplicative.toAdd.injective (Int.cast_injective (congrArg Multiplicative.toAdd h))
  have hcast_cont : Continuous castHom := continuous_of_discreteTopology
  have hcast_ind : IsInducing castHom := by
    refine isInducing_iff_nhds.mpr fun m ↦ le_antisymm (hcast_cont.tendsto m).le_comap ?_
    rw [nhds_discrete (Multiplicative ℤ)]
    intro s hs
    let mZ : ℤ := Multiplicative.toAdd m
    let V : Set (Multiplicative ℝ) :=
      (fun x : Multiplicative ℝ ↦ |Multiplicative.toAdd x - (mZ : ℝ)|) ⁻¹' Iio (1 / 2)
    have hV_open : IsOpen V := isOpen_Iio.preimage ((continuous_toAdd.sub continuous_const).abs)
    have hcomap_mem : castHom ⁻¹' V ∈ Filter.comap castHom (𝓝 (castHom m)) :=
      Filter.mem_comap.mpr ⟨V, hV_open.mem_nhds (by simp [V, castHom, mZ]), Subset.rfl⟩
    refine Filter.mem_of_superset hcomap_mem fun n hn ↦ ?_
    have hlt : |((Multiplicative.toAdd n - mZ : ℤ) : ℝ)| < 1 / 2 := by
      simpa [V, castHom, mZ, Int.cast_sub] using hn
    have habs_int : |(Multiplicative.toAdd n - mZ : ℤ)| < 1 := by
      have : ((|(Multiplicative.toAdd n - mZ : ℤ)| : ℤ) : ℝ) < 1 := by
        rw [Int.cast_abs]; linarith
      exact_mod_cast this
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp (Int.abs_lt_one_iff.mp habs_int)) ▸ hs
  rw [hcomp]
  exact isEmbedding_realToComplexUnits.comp ⟨hcast_ind, hcast_inj⟩

private theorem finite_int_quotient_span_ne_zero {m : ℤ} (hm : m ≠ 0) :
    Finite (ℤ ⧸ (ℤ ∙ m)) := by
  let N : ℕ := m.natAbs
  have hN_pos : 0 < (N : ℤ) := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hm)
  let f : Fin N → ℤ ⧸ (ℤ ∙ m) := fun k ↦ Submodule.Quotient.mk (k.1 : ℤ)
  refine Finite.of_surjective f fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let r : ℤ := z % (N : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg z hN_pos.ne'
  have hrN : r < (N : ℤ) := Int.emod_lt_of_pos z hN_pos
  refine ⟨⟨r.toNat, (Int.toNat_lt hr0).mpr hrN⟩, ?_⟩
  dsimp only [f]
  rw [Int.toNat_of_nonneg hr0, Submodule.Quotient.eq, Submodule.mem_span_singleton]
  have hdiv : (N : ℤ) * (z / (N : ℤ)) + r = z := Int.mul_ediv_add_emod z (N : ℤ)
  rcases Int.natAbs_eq m with hm_eq | hm_eq
  · refine ⟨-(z / (N : ℤ)), ?_⟩
    change -(z / (N : ℤ)) * m = r - z
    calc -(z / (N : ℤ)) * m = -(z / (N : ℤ)) * (N : ℤ) := by rw [← hm_eq]
      _ = -((N : ℤ) * (z / (N : ℤ))) := by ring
      _ = r - z := by linarith
  · refine ⟨z / (N : ℤ), ?_⟩
    change (z / (N : ℤ)) * m = r - z
    calc (z / (N : ℤ)) * m = (z / (N : ℤ)) * (-(N : ℤ)) := by rw [hm_eq]
      _ = -((N : ℤ) * (z / (N : ℤ))) := by ring
      _ = r - z := by linarith

/-- Every locally compact, compactly generated Hausdorff abelian topological group embeds as a
topological subgroup of `(I → ℂˣ)` for a suitable index type `I`. -/
theorem exists_isEmbedding_pi_complexUnits_of_locallyCompact_compactlyGenerated
    (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (hcg : TopologicalGroup.IsCompactlyGenerated G) :
    ∃ (I : Type u) (φ : G →* (I → ℂˣ)), IsEmbedding φ := by
  classical
  obtain ⟨n, H, K, _, _, ⟨e₁⟩⟩ := TopologicalGroup.exists_vectorSplitting G
  let πH : G →* H := (MonoidHom.snd (Multiplicative (Fin n → ℝ)) H).comp e₁.toMonoidHom
  have hπH_cont : Continuous πH := continuous_snd.comp e₁.continuous_toFun
  have hπH_surj : Function.Surjective πH := fun h ↦
    ⟨e₁.symm (1, h), by change (e₁ (e₁.symm (1, h))).2 = h; rw [e₁.apply_symm_apply]⟩
  have hH_cg : TopologicalGroup.IsCompactlyGenerated H := hcg.of_surjective hπH_cont hπH_surj
  let Q := H ⧸ K.toSubgroup
  have : DiscreteTopology Q := QuotientGroup.discreteTopology K.isOpen
  have hQ_cg : TopologicalGroup.IsCompactlyGenerated Q :=
    hH_cg.of_surjective (f := QuotientGroup.mk' K.toSubgroup)
      QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective K.toSubgroup)
  have hQ_fg : Group.FG Q :=
    (TopologicalGroup.isCompactlyGenerated_iff_fg_of_discreteTopology Q).mp hQ_cg
  have : AddGroup.FG (Additive Q) := by
    obtain ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp hQ_fg
    refine AddGroup.fg_iff.mpr ⟨Additive.ofMul '' S, ?_, hS_fin.image _⟩
    rw [eq_top_iff]
    have hcl : ∀ y ∈ Subgroup.closure S,
        Additive.ofMul y ∈ AddSubgroup.closure (Additive.ofMul '' S) := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem z hz => exact AddSubgroup.subset_closure ⟨z, hz, rfl⟩
      | one => exact zero_mem _
      | mul a b _ _ ha hb => exact add_mem ha hb
      | inv a _ ha => exact neg_mem ha
    intro x _
    simpa using hcl (Additive.toMul x) (hS_cl.symm ▸ Subgroup.mem_top _)
  have : Module.Finite ℤ (Additive Q) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨d, ι, _, p, hp_irr, exp, ⟨e₂⟩⟩ := Module.equiv_free_prod_directSum ℤ (Additive Q)
  let qQ : Additive Q →+ (Fin d → ℤ) :=
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).toLinearMap.comp
      (LinearMap.fst ℤ _ _)).comp e₂.toLinearMap |>.toAddMonoidHom
  let sQ : (Fin d → ℤ) →+ Additive Q :=
    (e₂.symm.toLinearMap.comp (LinearMap.inl ℤ _ _)).comp
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).symm.toLinearMap |>.toAddMonoidHom
  have hqsQ : ∀ x : Fin d → ℤ, qQ (sQ x) = x := fun x ↦ by simp [qQ, sQ]
  let q : H →* Multiplicative (Fin d → ℤ) :=
    { toFun := fun h ↦ Multiplicative.ofAdd (qQ (Additive.ofMul (QuotientGroup.mk h)))
      map_one' := by simp [QuotientGroup.mk_one]
      map_mul' := fun a b ↦ by simp [QuotientGroup.mk_mul] }
  have _ : DiscreteTopology (Multiplicative (Fin d → ℤ)) :=
    inferInstanceAs (DiscreteTopology (Fin d → ℤ))
  have hq_cont : Continuous q :=
    (continuous_of_discreteTopology
      (f := fun y : Q ↦ Multiplicative.ofAdd (qQ (Additive.ofMul y)))).comp
      QuotientGroup.continuous_mk
  have hgen : ∀ j : Fin d, ∃ h : H, Additive.ofMul (QuotientGroup.mk h) = sQ (Pi.single j 1) :=
    fun j ↦ by
      obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (Additive.toMul (sQ (Pi.single j 1)))
      exact ⟨h, by simpa using congrArg Additive.ofMul hh⟩
  choose gen hgen using hgen
  let s : Multiplicative (Fin d → ℤ) →* H :=
    { toFun := fun z ↦ ∏ j : Fin d, gen j ^ (Multiplicative.toAdd z j)
      map_one' := by simp
      map_mul' := fun z₁ z₂ ↦ by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hs_cont : Continuous s := continuous_of_discreteTopology
  have hqs : ∀ z : Multiplicative (Fin d → ℤ), q (s z) = z := fun z ↦ by
    dsimp only [q, s, MonoidHom.coe_mk, OneHom.coe_mk]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    have hq_prod :
        qQ (Additive.ofMul (QuotientGroup.mk (∏ j : Fin d, gen j ^ Multiplicative.toAdd z j))) =
          ∑ j : Fin d,
            Multiplicative.toAdd z j • qQ (Additive.ofMul (QuotientGroup.mk (gen j))) := by
      rw [QuotientGroup.mk_prod, ofMul_prod, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [QuotientGroup.mk_zpow, ofMul_zpow, map_zsmul]
    rw [hq_prod]
    simp_rw [hgen, hqsQ]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  let M : Subgroup H := q.ker
  have hM_closed : IsClosed (M : Set H) := isClosed_singleton.preimage hq_cont
  have hker_mem : ∀ h : H, h * (s (q h))⁻¹ ∈ M := fun h ↦ by
    change q (h * (s (q h))⁻¹) = 1
    rw [map_mul, map_inv, hqs, mul_inv_cancel]
  let eH : H ≃ₜ* Multiplicative (Fin d → ℤ) × M :=
    { toFun := fun h ↦ ⟨q h, ⟨h * (s (q h))⁻¹, hker_mem h⟩⟩
      invFun := fun p ↦ s p.1 * p.2.1
      left_inv := fun h ↦ by dsimp only; rw [mul_comm (s (q h)), inv_mul_cancel_right]
      right_inv := fun ⟨z, m⟩ ↦ by
        ext1
        · dsimp only; have hm : q m.1 = 1 := m.2; rw [map_mul, hm, mul_one, hqs]
        · apply Subtype.ext; dsimp only; have hm : q m.1 = 1 := m.2
          rw [map_mul, hm, mul_one, hqs, mul_comm (s z) m.1, mul_inv_cancel_right]
      map_mul' := fun h₁ h₂ ↦ by
        ext1
        · exact map_mul q h₁ h₂
        · apply Subtype.ext
          simp only [Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_inv]
          exact mul_mul_mul_comm h₁ h₂ (s (q h₁))⁻¹ (s (q h₂))⁻¹
      continuous_toFun :=
        hq_cont.prodMk ((continuous_id.mul (hs_cont.comp hq_cont).inv).subtype_mk hker_mem)
      continuous_invFun := (hs_cont.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd) }
  let T := DirectSum ι fun i ↦ ℤ ⧸ (ℤ ∙ p i ^ exp i)
  have : Finite T := by
    have hfin_i : ∀ i : ι, Finite (ℤ ⧸ (ℤ ∙ p i ^ exp i)) := fun i ↦
      finite_int_quotient_span_ne_zero (pow_ne_zero _ (hp_irr i).ne_zero)
    exact (DirectSum.linearEquivFunOnFintype ℤ ι
      (fun i : ι ↦ ℤ ⧸ (ℤ ∙ p i ^ exp i))).toEquiv.finite_iff.mpr inferInstance
  let KM : Subgroup M := K.toSubgroup.subgroupOf M
  let φQ : M → T := fun m ↦ LinearMap.snd ℤ _ _ (e₂ (Additive.ofMul (QuotientGroup.mk m.1)))
  let ψQ : M ⧸ KM → T := Quotient.lift φQ fun a b hab ↦ by
    have hab_mk : (QuotientGroup.mk a.1 : Q) = QuotientGroup.mk b.1 :=
      QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))
    dsimp only [φQ]
    rw [hab_mk]
  have hψQ_inj : Function.Injective ψQ := by
    intro c₁ c₂ hc
    obtain ⟨m₁, rfl⟩ := QuotientGroup.mk_surjective c₁
    obtain ⟨m₂, rfl⟩ := QuotientGroup.mk_surjective c₂
    change φQ m₁ = φQ m₂ at hc
    rw [QuotientGroup.eq]
    change m₁.1⁻¹ * m₂.1 ∈ K.toSubgroup
    rw [← QuotientGroup.eq (s := K.toSubgroup)]
    have hfst : ∀ m : M, LinearMap.fst ℤ _ _ (e₂ (Additive.ofMul (QuotientGroup.mk m.1))) = 0 :=
      fun m ↦ by
        have hm0 : qQ (Additive.ofMul (QuotientGroup.mk m.1)) = 0 :=
          Multiplicative.toAdd.injective m.2
        exact (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).injective (by simpa [qQ] using hm0)
    have he2 : e₂ (Additive.ofMul (QuotientGroup.mk m₁.1)) =
        e₂ (Additive.ofMul (QuotientGroup.mk m₂.1)) :=
      Prod.ext ((hfst m₁).trans (hfst m₂).symm) hc
    exact Additive.ofMul.injective (e₂.injective he2)
  have : Finite (M ⧸ KM) := Finite.of_injective ψQ hψQ_inj
  have hK_comp : IsCompact (K : Set H) := isCompact_iff_compactSpace.mpr inferInstance
  have hKM_comp : IsCompact (KM : Set M) := by
    have heq : (KM : Set M) = Subtype.val ⁻¹' ((K : Set H) ∩ (M : Set H)) := by
      ext m; exact ⟨fun hm ↦ ⟨hm, m.2⟩, fun hm ↦ hm.1⟩
    rw [heq]
    exact (IsClosed.isClosedEmbedding_subtypeVal hM_closed).isCompact_preimage
      (hK_comp.inter_right hM_closed)
  have : CompactSpace M := by
    rw [← isCompact_univ_iff]
    have huniv : (Set.univ : Set M) = ⋃ c : M ⧸ KM, (c.out : M) • (KM : Set M) := by
      ext m
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      refine ⟨QuotientGroup.mk m, ?_⟩
      obtain ⟨k, hkm⟩ := QuotientGroup.mk_out_eq_mul KM m
      exact ⟨k⁻¹, inv_mem k.2, by
        change (QuotientGroup.mk m).out * (k⁻¹ : M) = m
        rw [hkm, mul_inv_cancel_right]⟩
    rw [huniv]
    exact isCompact_iUnion fun c ↦ hKM_comp.image (continuous_const_mul _)
  obtain ⟨J, ψM, hψM⟩ := exists_isEmbedding_pi_complexUnits_of_compactSpace M
  let ψ : Multiplicative (Fin n → ℝ) × (Multiplicative (Fin d → ℤ) × M) →*
      ((Fin n ⊕ (Fin d ⊕ J)) → ℂˣ) :=
    { toFun := fun ⟨x, z, m⟩ ↦ Sum.elim
        (fun i ↦ realToComplexUnits (Multiplicative.ofAdd (Multiplicative.toAdd x i)))
        (Sum.elim
          (fun j ↦ intToComplexUnits (Multiplicative.ofAdd (Multiplicative.toAdd z j)))
          (ψM m))
      map_one' := by funext s; rcases s with i | j | k <;> simp
      map_mul' := fun ⟨x₁, z₁, m₁⟩ ⟨x₂, z₂, m₂⟩ ↦ by
        funext s; rcases s with i | j | k <;> simp [map_mul] }
  let eSum : ((Fin n ⊕ (Fin d ⊕ J)) → ℂˣ) ≃ₜ
      (Fin n → ℂˣ) × ((Fin d → ℂˣ) × (J → ℂˣ)) :=
    Homeomorph.sumArrowHomeomorphProdArrow.trans
      ((Homeomorph.refl _).prodCongr Homeomorph.sumArrowHomeomorphProdArrow)
  have hψ_emb : IsEmbedding ψ := by
    have hcomp : ⇑eSum.symm ∘ Prod.map
        (fun x : Multiplicative (Fin n → ℝ) ↦ fun i ↦
          realToComplexUnits (Multiplicative.ofAdd (Multiplicative.toAdd x i)))
        (Prod.map
          (fun z : Multiplicative (Fin d → ℤ) ↦ fun j ↦
            intToComplexUnits (Multiplicative.ofAdd (Multiplicative.toAdd z j)))
          ⇑ψM) = ⇑ψ := by
      funext ⟨x, z, m⟩
      funext s
      rcases s with i | j | k <;> rfl
    have hemb_R : IsEmbedding (fun x : Multiplicative (Fin n → ℝ) ↦ fun i ↦
        realToComplexUnits (Multiplicative.ofAdd (Multiplicative.toAdd x i))) :=
      (IsEmbedding.piMap fun _ ↦ isEmbedding_realToComplexUnits).comp
        Homeomorph.ofAdd.symm.isEmbedding
    have hemb_Z : IsEmbedding (fun z : Multiplicative (Fin d → ℤ) ↦ fun j ↦
        intToComplexUnits (Multiplicative.ofAdd (Multiplicative.toAdd z j))) :=
      (IsEmbedding.piMap fun _ ↦ isEmbedding_intToComplexUnits).comp
        Homeomorph.ofAdd.symm.isEmbedding
    rw [← hcomp]
    exact eSum.symm.isEmbedding.comp (hemb_R.prodMap (hemb_Z.prodMap hψM))
  let eProd_hom : G →* Multiplicative (Fin n → ℝ) × (Multiplicative (Fin d → ℤ) × M) :=
    ((MonoidHom.id _).prodMap eH.toMonoidHom).comp e₁.toMonoidHom
  have heProd_eq : ⇑eProd_hom =
      ⇑((Homeomorph.refl _).prodCongr eH.toHomeomorph) ∘ ⇑e₁.toHomeomorph := by
    funext g
    rfl
  have heProd_emb : IsEmbedding eProd_hom := by
    rw [heProd_eq]
    exact ((Homeomorph.refl _).prodCongr eH.toHomeomorph).isEmbedding.comp
      e₁.toHomeomorph.isEmbedding
  exact ⟨Fin n ⊕ (Fin d ⊕ J), ψ.comp eProd_hom, hψ_emb.comp heProd_emb⟩

/-- In a locally compact, compactly generated Hausdorff commutative topological group `G`, a set
`A` with `1 ∉ A` is topologically independent if and only if `IsKaltonDirectSum G A` holds. -/
theorem isKaltonDirectSum_iff_topologicallyIndependent_of_locallyCompact_compactlyGenerated
    {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (hcg : TopologicalGroup.IsCompactlyGenerated G)
    {A : Set G} (h1 : (1 : G) ∉ A) :
    IsKaltonDirectSum G A ↔ TopologicallyIndependent G A := by
  obtain ⟨I, φ, hφ⟩ :=
    exists_isEmbedding_pi_complexUnits_of_locallyCompact_compactlyGenerated G hcg
  exact isKaltonDirectSum_iff_topologicallyIndependent_of_isEmbedding_pi_complexUnits φ hφ h1

end MainCharacterization

/-! ### 6. Weak Topology Characterization and Schauder Basis Counterexample -/

section WeakTopologyAndSchauder

/-- Let `A` be an additively topologically independent subset of a Hausdorff real topological
vector space `E`. Then `IsAddKaltonDirectSum E A` holds if and only if `Submodule.span ℝ A`
carries its weak topology. -/
theorem isAddKaltonDirectSum_iff_isWeak_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {A : Set E} (hA : TopologicallyAddIndependent E A) :
    IsAddKaltonDirectSum E A ↔
      LinearMap.IsWeak (topDualPairing ℝ (Submodule.span ℝ A)).flip := by
  let X := Submodule.span ℝ A
  constructor
  · intro hK
    let e := spanContinuousLinearEquiv_of_isAddKaltonDirectSum A hA.not_zero_mem hK
    let f : StrongDual ℝ (TychonoffDirectSum A (fun _ ↦ ℝ)) ≃ₗ[ℝ] StrongDual ℝ X :=
      { toFun := fun φ ↦ φ.comp (e.symm : X →L[ℝ] TychonoffDirectSum A (fun _ ↦ ℝ))
        invFun := fun ψ ↦ ψ.comp (e : TychonoffDirectSum A (fun _ ↦ ℝ) →L[ℝ] X)
        left_inv := fun φ ↦ by ext v; simp
        right_inv := fun ψ ↦ by ext x; simp
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    refine LinearMap.IsWeak.congr
      (topDualPairing ℝ (TychonoffDirectSum A (fun _ ↦ ℝ))).flip
      (topDualPairing ℝ X).flip e f ?_
    ext x ψ
    simp [f]
  · intro hweak
    have hinj : Function.Injective (topDualPairing ℝ X).flip := by
      intro x y hxy
      apply Inseparable.eq
      exact (LinearMap.IsWeak.isInducing (topDualPairing ℝ X).flip).inseparable_iff.mp
        (Inseparable.of_eq (congrArg (fun f : StrongDual ℝ X →ₗ[ℝ] ℝ ↦ ⇑f) hxy))
    have hemb_weak : IsEmbedding fun x : X ↦ (fun φ : StrongDual ℝ X ↦ φ x) :=
      LinearMap.IsWeak.isEmbedding (B := (topDualPairing ℝ X).flip) hinj
    let ψ : Multiplicative X →* (StrongDual ℝ X → ℂˣ) :=
      { toFun := fun x φ ↦ realToComplexUnits (Multiplicative.ofAdd (φ (Multiplicative.toAdd x)))
        map_one' := by ext φ; simp
        map_mul' := fun x y ↦ by ext φ; simp [map_add] }
    have hψ_emb : IsEmbedding ψ := by
      have hcomp : ψ =
          (fun f : StrongDual ℝ X → ℝ ↦ fun φ ↦
            realToComplexUnits (Multiplicative.ofAdd (f φ))) ∘
            (fun x : X ↦ fun φ : StrongDual ℝ X ↦ φ x) ∘ Multiplicative.toAdd := rfl
      have hemb_pi : IsEmbedding fun f : StrongDual ℝ X → ℝ ↦ fun φ ↦
          realToComplexUnits (Multiplicative.ofAdd (f φ)) :=
        IsEmbedding.piMap fun _ ↦
          isEmbedding_realToComplexUnits.comp Homeomorph.ofAdd.isEmbedding
      rw [hcomp]
      exact (hemb_pi.comp hemb_weak).comp Homeomorph.ofAdd.symm.isEmbedding
    let A_X : Set X := X.subtype ⁻¹' A
    have hA_X_img : X.subtype '' A_X = A := by
      ext x
      simp only [A_X, Submodule.coe_subtype, mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
    have hA_X_ind : TopologicallyAddIndependent X A_X :=
      TopologicallyAddIndependent.of_isEmbedding X.subtype.toAddMonoidHom
        IsEmbedding.subtypeVal (hA_X_img ▸ hA)
    have hA_X_mul :
        TopologicallyIndependent (Multiplicative X) (Multiplicative.ofAdd '' A_X) :=
      (topologicallyAddIndependent_iff_multiplicative A_X).mp hA_X_ind
    have hK_mul :
        IsKaltonDirectSum (Multiplicative X) (Multiplicative.ofAdd '' A_X) :=
      (isKaltonDirectSum_iff_topologicallyIndependent_of_isEmbedding_pi_complexUnits
        ψ hψ_emb hA_X_mul.not_one_mem).mpr hA_X_mul
    have hK_X : IsAddKaltonDirectSum X A_X :=
      (isAddKaltonDirectSum_iff_multiplicative A_X).mpr hK_mul
    exact hA_X_img ▸ IsAddKaltonDirectSum.comp_isEmbedding X.subtype.toAddMonoidHom
      IsEmbedding.subtypeVal hK_X

/-- Every Schauder basis of a real Banach space is topologically linearly independent. -/
theorem topologicallyLinearlyIndependent_range_of_schauderBasis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (b : SchauderBasis ℝ X) :
    TopologicallyLinearlyIndependent X (Set.range b) := by
  have hortho : ∀ i j : ℕ, b.coord i (b j) = if i = j then 1 else 0 := fun i j ↦ by
    by_cases h : i = j <;> simp [b.ortho, h]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun W hW ↦ ?_⟩
  · have h1 := hortho i i
    rw [hi, map_zero, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h1
    exact zero_ne_one h1
  · classical
    obtain ⟨C, hC⟩ := b.exists_norm_proj_le
    have hC_nn : 0 ≤ C := by simpa [SchauderBasis.proj_zero] using hC 0
    let M : ℝ := 2 * C + 1
    have hM_pos : 0 < M := by linarith
    have hbound : ∀ (x : X) (i : ℕ), ‖b.coord i x • b i‖ ≤ M * ‖x‖ := fun x i ↦ by
      have hdiff : b.proj (i + 1) x - b.proj i x = b.coord i x • b i := by
        simp [SchauderBasis.proj_apply, Finset.sum_range_succ]
      rw [← hdiff]
      calc
        ‖b.proj (i + 1) x - b.proj i x‖
          ≤ ‖b.proj (i + 1) x‖ + ‖b.proj i x‖ := norm_sub_le _ _
        _ ≤ C * ‖x‖ + C * ‖x‖ :=
            add_le_add ((b.proj (i + 1)).le_opNorm x |>.trans
              (mul_le_mul_of_nonneg_right (hC (i + 1)) (norm_nonneg x)))
              ((b.proj i).le_opNorm x |>.trans
                (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg x)))
        _ ≤ M * ‖x‖ := by nlinarith [norm_nonneg x]
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨Metric.ball (0 : X) (ε / M), Metric.ball_mem_nhds 0 (div_pos hε hM_pos),
      fun F r hr a ↦ hεball ?_⟩
    obtain ⟨i, hi⟩ := a.1.2
    let x : X := ∑ a' : F, r a' • (a'.1 : X)
    have hx_norm : ‖x‖ < ε / M := by simpa [x, Metric.mem_ball, dist_zero_right] using hr
    have hcoord : b.coord i x = r a := by
      dsimp only [x]
      rw [map_sum]
      have hterm : ∀ a' : F, b.coord i (r a' • (a'.1 : X)) = if a' = a then r a else 0 := by
        intro a'
        obtain ⟨j, hj⟩ := a'.1.2
        rw [map_smul, smul_eq_mul, ← hj, hortho i j]
        by_cases haa' : a' = a
        · subst haa'
          have hji : i = j := b.linearIndependent.injective (hi.trans hj.symm)
          simp [hji]
        · have hij : i ≠ j := fun h ↦
            haa' (Subtype.ext (Subtype.ext (hj.symm.trans (h ▸ hi))))
          simp [haa', hij]
      simp [hterm]
    rw [Metric.mem_ball, dist_zero_right, ← hi, ← hcoord]
    calc
      ‖b.coord i x • b i‖ ≤ M * ‖x‖ := hbound x i
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hx_norm hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Every Schauder basis of a real Banach space is additively topologically independent. -/
theorem topologicallyAddIndependent_range_of_schauderBasis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (b : SchauderBasis ℝ X) :
    TopologicallyAddIndependent X (Set.range b) :=
  (topologicallyLinearlyIndependent_range_of_schauderBasis b).topologicallyAddIndependent

/-- No Schauder basis of a real Banach space generates a Kalton direct sum. -/
theorem not_isAddKaltonDirectSum_range_of_schauderBasis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (b : SchauderBasis ℝ X) :
    ¬ IsAddKaltonDirectSum X (Set.range b) := by
  intro hK
  let S := Submodule.span ℝ (Set.range b)
  have hind := topologicallyAddIndependent_range_of_schauderBasis b
  have _ : LinearMap.IsWeak (topDualPairing ℝ S).flip :=
    (isAddKaltonDirectSum_iff_isWeak_span hind).mp hK
  have hinfS : ¬ FiniteDimensional ℝ S := by
    intro hfin
    let d := Module.finrank ℝ S
    let v : Fin (d + 1) → S := fun k ↦ ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩
    have hv_comp : ⇑S.subtype ∘ v = ⇑b ∘ (fun k : Fin (d + 1) ↦ (k : ℕ)) := rfl
    have hv_lin : LinearIndependent ℝ v := by
      refine LinearIndependent.of_comp S.subtype ?_
      rw [hv_comp]
      exact b.linearIndependent.comp (fun k : Fin (d + 1) ↦ (k : ℕ)) Fin.val_injective
    have hcard := hv_lin.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  have hcont : Continuous (toWeakSpace ℝ S).symm :=
    LinearMap.IsWeak.continuous_of_continuous_eval (topDualPairing ℝ S).flip fun φ ↦
      WeakBilin.eval_continuous (topDualPairing ℝ S).flip φ
  exact NormedSpace.not_continuous_toWeakSpace_symm_of_not_finiteDimensional hinfS hcont

/-- Every Schauder basis of a real Banach space is additively topologically independent without
generating a Kalton direct sum. -/
theorem exists_topologicallyAddIndependent_not_isAddKaltonDirectSum_of_schauderBasis
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b : SchauderBasis ℝ X) :
    TopologicallyAddIndependent X (Set.range b) ∧ ¬ IsAddKaltonDirectSum X (Set.range b) :=
  ⟨topologicallyAddIndependent_range_of_schauderBasis b,
    not_isAddKaltonDirectSum_range_of_schauderBasis b⟩

/-- Concrete witness in `lp (fun _ : ℕ ↦ ℝ) 2`: the standard coordinate Schauder basis is
additively topologically independent, yet does not generate a Kalton direct sum. -/
theorem exists_topologicallyAddIndependent_not_isAddKaltonDirectSum_lp_two :
    ∃ A : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      TopologicallyAddIndependent (lp (fun _ : ℕ ↦ ℝ) 2) A ∧
        ¬ IsAddKaltonDirectSum (lp (fun _ : ℕ ↦ ℝ) 2) A := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let b : SchauderBasis ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top).toSchauderBasis
  exact ⟨Set.range b,
    exists_topologicallyAddIndependent_not_isAddKaltonDirectSum_of_schauderBasis b⟩

end WeakTopologyAndSchauder

end Papers.arxiv_2503_17062
