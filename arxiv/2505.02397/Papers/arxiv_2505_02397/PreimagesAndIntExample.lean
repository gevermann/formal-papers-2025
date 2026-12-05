module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02397.CompositionOperators

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Preimage Conditions for Hypercyclicity and the `ℤ`-Tree Mixing Example

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 4, lines 811–845):

1. Injectivity and period-freeness of symbols `φ` inducing a hypercyclic multiple
   `λ C_φ : ℒ_0(T) →L[ℂ] ℒ_0(T)` (`[ColonnaMar2025, Prop. 5.3]` and period-freeness).
2. Erratum 3 disproofs and sharp repairs (lines 823–826): the paper's claimed equivalences
   between finiteness/infinitude of `preimageTimes φ v` and `iterPreimageUnion φ v` fail under
   injectivity alone (even for bounded `C_φ` on `hasse ℤ`), via `φ(k) = -k`, and hold once
   period-freeness is also assumed.
3. Preimage-count bound `|R_j| ≤ j` for strictly increasing `φ : ℕ → ℕ` with `φ(0) > 0` (l. 830).
4. The `ℤ`-tree mixing example (`intShiftMap`, lines 831–845): Lipschitz constant `L_φ = 2`,
   boundedness of `C_φ` on `ℒ_0(ℤ)`, exact preimage sets at `0`, negative integers, and `2^k - 1`,
   and topological mixing (hence hypercyclicity) of `λ C_φ` for `1 / 2 < ‖λ‖ < 1`.

## Main declarations

- `Papers.arxiv_2505_02397.smul_compLittleCLMOfMapsTo_pow_apply`,
  `injective_of_isHypercyclic_smul_compLittle`, `no_periodicPts_of_isHypercyclic_smul_compLittle`,
  `preimageTimes`, `iterPreimageUnion`, `erratum3_hypotheses_nonempty`,
  `erratum3_finite_preimage_iff_false`, `erratum3_infinite_preimage_iff_false`,
  `erratum3_finite_preimage_iff_of_mapsTo_false`,
  `erratum3_infinite_preimage_iff_of_mapsTo_false`,
  `finite_preimage_iff_of_injective_of_no_periodic`,
  `infinite_preimage_iff_of_injective_of_no_periodic`, `ncard_preimageTimes_le_of_strictMono`,
  `intShiftMap`, `isTreeLipschitzMap_intShiftMap`, `treeLipschitzConst_intShiftMap`,
  `tendsto_vertexLength_intShiftMap`, `intShiftCompLittleCLM`, `opNorm_intShiftCompLittleCLM`,
  `iterPreimageUnion_intShiftMap_zero`, `preimageTimes_intShiftMap_zero`,
  `preimageTimes_intShiftMap_of_neg`, `preimageTimes_intShiftMap_two_pow_sub_one`,
  `isTopologicallyMixing_smul_intShiftCompLittleCLM`, `isHypercyclic_smul_intShiftCompLittleCLM`.

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 4, lines 811–845 (Problem `\ref{P:finite_preimage}`, preimage equivalences, bound
  `|R_j| ≤ j`, and `ℤ`-tree mixing example).

## Formalization Notes

- Erratum 3 (lines 823–826): injectivity of `φ` alone (even with `IsPaperRootedTree` and
  boundedness of `C_φ`) does not imply either `(∀ v, (preimageTimes φ v).Finite) ↔
  (∀ v, (iterPreimageUnion φ v).Finite)` or `(iterPreimageUnion φ v).Infinite ↔
  preimageTimes φ v = Set.Ici 1`, refuted by `φ(k) = -k` on `(hasse ℤ, 0)`. Both equivalences
  hold once period-freeness (`∀ w m, 0 < m → φ^[m] w ≠ w`) is included, which holds whenever
  `λ C_φ` is hypercyclic.
-/

public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter LittleLipschitzSpace SimpleGraph Topology

section PreimagesAndPeriodicity

variable {V : Type*} {G : SimpleGraph V}

private def evalCLM (hG : G.IsTree) (o v : V) : LittleLipschitzSpace hG o →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ((G.vertexLength o v : ℝ) + 1)
    fun f ↦ LipschitzSpace.norm_apply_le_vertexLength_add_one_mul f.toLipFun v

private lemma evalCLM_apply (hG : G.IsTree) (o v : V) (f : LittleLipschitzSpace hG o) :
    evalCLM hG o v f = f v := rfl

/-- Iterated power evaluation for a scalar multiple of `compLittleCLMOfMapsTo`. -/
theorem smul_compLittleCLMOfMapsTo_pow_apply (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (lam : ℂ) (m : ℕ) (f : LittleLipschitzSpace hG o) (v : V) :
    (((lam • compLittleCLMOfMapsTo hG o φ hmap) ^ m) f) v = lam ^ m * f (φ^[m] v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, _root_.smul_apply, LittleLipschitzSpace.smul_apply,
      smul_eq_mul, compLittleCLMOfMapsTo_apply, ih, ← Function.iterate_succ_apply φ m v,
      pow_succ', mul_assoc]

/-- `[ColonnaMar2025, Proposition 5.3]`: if a scalar multiple `lam • C_φ` is hypercyclic on
`LittleLipschitzSpace hG o`, then the symbol `φ` is injective. -/
theorem injective_of_isHypercyclic_smul_compLittle (hG : G.IsTree) (o : V) (lam : ℂ) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (hhc : Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap)) :
    Function.Injective φ := by
  classical
  let T := lam • compLittleCLMOfMapsTo hG o φ hmap
  obtain ⟨f, hf⟩ := (Dynamics.isHypercyclic_iff).mp hhc
  have hpos_dense : Dense (Set.range fun n : ℕ ↦ (T ^ (n + 1)) f) :=
    (Dynamics.dense_range_pow_succ_iff_isHypercyclicVector_of_tvs T f).mpr hf
  intro a b hab
  by_contra hne
  let L : LittleLipschitzSpace hG o →L[ℂ] ℂ := evalCLM hG o a - evalCLM hG o b
  let U : Set (LittleLipschitzSpace hG o) := L ⁻¹' Metric.ball (1 : ℂ) (1 / 2)
  obtain ⟨_, hmemU, n, rfl⟩ := hpos_dense.inter_open_nonempty U
    (Metric.isOpen_ball.preimage L.continuous)
    ⟨singletonIndicatorLip hG o a, by
      simp [U, L, evalCLM_apply, singletonIndicatorLip_apply, Ne.symm hne]⟩
  have hzero : L ((T ^ (n + 1)) f) = 0 := by
    change ((T ^ (n + 1)) f) a - ((T ^ (n + 1)) f) b = 0
    simp only [T, smul_compLittleCLMOfMapsTo_pow_apply, Function.iterate_succ_apply, hab,
      sub_self]
  have hball : dist (0 : ℂ) 1 < 1 / 2 := by simpa [U, hzero] using hmemU
  norm_num at hball

/-- Period-freeness under hypercyclicity: if `lam • C_φ` is hypercyclic on
`LittleLipschitzSpace hG o`, then `φ` has no periodic vertices of positive period. -/
theorem no_periodicPts_of_isHypercyclic_smul_compLittle (hG : G.IsTree) (o : V) (lam : ℂ)
    (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (hhc : Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap)) :
    ∀ v : V, ∀ n : ℕ, 0 < n → φ^[n] v ≠ v := by
  classical
  let T := lam • compLittleCLMOfMapsTo hG o φ hmap
  obtain ⟨f, hf⟩ := (Dynamics.isHypercyclic_iff).mp hhc
  intro v n₀ hn₀ hv_per
  have hiter_mul : ∀ q : ℕ, φ^[n₀ * q] v = v := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_add, Nat.mul_one, add_comm, Function.iterate_add_apply, ih, hv_per]
  have hiter_mod : ∀ m : ℕ, φ^[m] v = φ^[m % n₀] v := fun m ↦ by
    conv_lhs => rw [← Nat.mod_add_div m n₀, Function.iterate_add_apply, hiter_mul (m / n₀)]
  by_cases hnorm : ‖lam‖ ≤ 1
  · let M : ℝ := ∑ r ∈ Finset.range n₀, ‖f (φ^[r] v)‖
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hbound : ∀ m : ℕ, ‖((T ^ m) f) v‖ ≤ M := fun m ↦ by
      rw [smul_compLittleCLMOfMapsTo_pow_apply, hiter_mod m, norm_mul, norm_pow]
      have hfm := Finset.single_le_sum (f := fun r ↦ ‖f (φ^[r] v)‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.mod_lt m hn₀))
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg lam) hnorm) hfm (norm_nonneg _)
        one_pos.le).trans_eq (one_mul M)
    let U : Set (LittleLipschitzSpace hG o) :=
      (evalCLM hG o v) ⁻¹' Metric.ball ((M + 2 : ℝ) : ℂ) 1
    obtain ⟨_, hmemU, m, rfl⟩ := (Dynamics.isHypercyclicVector_iff.mp hf).inter_open_nonempty U
      (Metric.isOpen_ball.preimage (evalCLM hG o v).continuous)
      ⟨((M + 2 : ℝ) : ℂ) • singletonIndicatorLip hG o v, by
        simp [U, evalCLM_apply, singletonIndicatorLip_apply]⟩
    have hdist : ‖((T ^ m) f) v - ((M + 2 : ℝ) : ℂ)‖ < 1 := by
      simpa [U, evalCLM_apply, dist_eq_norm] using hmemU
    have htri := norm_sub_norm_le ((M + 2 : ℝ) : ℂ) (((T ^ m) f) v)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
    linarith [hbound m]
  · have hgt : 1 < ‖lam‖ := lt_of_not_ge hnorm
    let A : ℕ → Set ℂ := fun r ↦
      {z : ℂ | ∃ m : ℕ, z = lam ^ m * f (φ^[r] v) ∧ 0 < ‖z‖ ∧ ‖z‖ ≤ 2}
    have hA_fin : ∀ r : ℕ, (A r).Finite := fun r ↦ by
      by_cases hfr : f (φ^[r] v) = 0
      · suffices A r = ∅ by rw [this]; exact Set.finite_empty
        ext z; simp only [A, hfr, mul_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, rfl, hz, _⟩; simp at hz
      · obtain ⟨M_r, hM_r⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (norm_pos_iff.mpr hfr)) 3)
        refine ((Finset.finite_toSet (Finset.range M_r)).image
          fun m : ℕ ↦ lam ^ m * f (φ^[r] v)).subset ?_
        rintro z ⟨m, rfl, _, hle2⟩
        refine ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
        by_contra hge
        have h3 := hM_r m (Nat.le_of_not_lt hge)
        rw [norm_mul, norm_pow] at hle2; linarith
    have hA_all_fin : (⋃ r ∈ (Finset.range n₀ : Set ℕ), A r).Finite :=
      (Finset.finite_toSet (Finset.range n₀)).biUnion fun r _ ↦ hA_fin r
    have hball_inf : (Metric.ball (1 : ℂ) (1 / 2)).Infinite :=
      Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ ↦ (1 : ℂ) + Complex.ofReal ((k + 4 : ℝ)⁻¹))
        (fun k₁ k₂ hk ↦ by
          dsimp only at hk
          exact Nat.cast_injective (add_right_cancel
            (inv_injective (Complex.ofReal_injective (add_left_cancel hk)))))
        fun k ↦ by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), one_div]
          exact inv_strictAnti₀ (by positivity) (by linarith)
    let B : Set ℂ := Metric.ball (1 : ℂ) (1 / 2) \ ⋃ r ∈ (Finset.range n₀ : Set ℕ), A r
    obtain ⟨y, hyB⟩ := (hball_inf.sdiff hA_all_fin).nonempty
    let U : Set (LittleLipschitzSpace hG o) := (evalCLM hG o v) ⁻¹' B
    obtain ⟨_, hmemU, m, rfl⟩ := (Dynamics.isHypercyclicVector_iff.mp hf).inter_open_nonempty U
      ((Metric.isOpen_ball.sdiff hA_all_fin.isClosed).preimage (evalCLM hG o v).continuous)
      ⟨y • singletonIndicatorLip hG o v, by
        change evalCLM hG o v (y • singletonIndicatorLip hG o v) ∈ B
        simpa [B, evalCLM_apply, singletonIndicatorLip_apply] using hyB⟩
    have hmB : ((T ^ m) f) v ∈ B := by simpa [U, evalCLM_apply] using hmemU
    have hm_ball : ‖((T ^ m) f) v - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using hmB.1
    have hnorm_pos : 0 < ‖((T ^ m) f) v‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (((T ^ m) f) v); rw [norm_sub_rev, norm_one] at h1
      linarith
    have hnorm_le2 : ‖((T ^ m) f) v‖ ≤ 2 := by
      have h1 := norm_add_le (((T ^ m) f) v - 1) 1; simp only [sub_add_cancel, norm_one] at h1
      linarith
    exact hmB.2 (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt m hn₀)))
      ⟨m, by rw [smul_compLittleCLMOfMapsTo_pow_apply, hiter_mod m], hnorm_pos, hnorm_le2⟩)

end PreimagesAndPeriodicity

section PreimagesAndErratum3

/-- Positive iteration times `n ≥ 1` at which `v` has a non-empty `φ^n`-preimage. -/
def preimageTimes {V : Type*} (φ : V → V) (v : V) : Set ℕ :=
  {n : ℕ | 0 < n ∧ (φ^[n] ⁻¹' {v}).Nonempty}

/-- Defining formula for `preimageTimes`. -/
theorem preimageTimes_def {V : Type*} (φ : V → V) (v : V) :
    preimageTimes φ v = {n : ℕ | 0 < n ∧ (φ^[n] ⁻¹' {v}).Nonempty} := by rfl

/-- Membership characterization for `preimageTimes`. -/
@[simp, grind =]
theorem mem_preimageTimes_iff {V : Type*} (φ : V → V) (v : V) (n : ℕ) :
    n ∈ preimageTimes φ v ↔ 0 < n ∧ ∃ u : V, φ^[n] u = v := Iff.rfl

/-- Union `⋃ n ≥ 1, φ^(-n)({v})` of all positive-time iterated preimages of `v`. -/
def iterPreimageUnion {V : Type*} (φ : V → V) (v : V) : Set V :=
  ⋃ n ∈ Set.Ici (1 : ℕ), φ^[n] ⁻¹' {v}

/-- Defining formula for `iterPreimageUnion`. -/
theorem iterPreimageUnion_def {V : Type*} (φ : V → V) (v : V) :
    iterPreimageUnion φ v = ⋃ n ∈ Set.Ici (1 : ℕ), φ^[n] ⁻¹' {v} := by rfl

/-- Membership characterization for `iterPreimageUnion`. -/
@[simp, grind =]
theorem mem_iterPreimageUnion_iff {V : Type*} (φ : V → V) (v u : V) :
    u ∈ iterPreimageUnion φ v ↔ ∃ n : ℕ, 1 ≤ n ∧ φ^[n] u = v := by simp [iterPreimageUnion]

private lemma iter_neg_int (n : ℕ) (k : ℤ) :
    (fun x : ℤ ↦ -x)^[n] k = if Even n then k else -k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; by_cases he : Even n <;> simp [he, Nat.even_add_one]

private lemma iterPreimageUnion_neg_int (v : ℤ) :
    iterPreimageUnion (fun k : ℤ ↦ -k) v = {v, -v} := by
  ext u; rw [mem_iterPreimageUnion_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨n, _, hn⟩ ↦ by rw [iter_neg_int] at hn; split_ifs at hn <;> omega, ?_⟩
  rintro (rfl | rfl) <;>
    [exact ⟨2, by omega, by simp [iter_neg_int]⟩; exact ⟨1, by omega, by simp⟩]

private lemma preimageTimes_neg_int (v : ℤ) :
    preimageTimes (fun k : ℤ ↦ -k) v = Set.Ici 1 := by
  ext n; rw [mem_preimageTimes_iff, Set.mem_Ici]
  refine ⟨fun ⟨hn, _⟩ ↦ by omega, fun hn ↦ ⟨by omega, ?_⟩⟩
  by_cases he : Even n <;> [exact ⟨v, by simp [iter_neg_int, he]⟩;
    exact ⟨-v, by simp [iter_neg_int, he]⟩]

private lemma isTreeLipschitzMap_neg_int : IsTreeLipschitzMap (hasse ℤ) (fun k : ℤ ↦ -k) := by
  rw [isTreeLipschitzMap_iff_bddAbove_parent isTree_hasse_int 0]
  refine ⟨1, ?_⟩; rintro _ ⟨⟨u, hu⟩, rfl⟩
  dsimp only; rw [dist_hasse_int, treeParent_hasse_int hu]; split_ifs <;> omega

private lemma tendsto_vertexLength_neg_int :
    Tendsto (fun v : ℤ ↦ (hasse ℤ).vertexLength 0 (-v))
      (Filter.comap ((hasse ℤ).vertexLength 0) Filter.atTop) Filter.atTop :=
  (tendsto_comap (f := (hasse ℤ).vertexLength 0)).congr fun v ↦ by
    rw [vertexLength_hasse_int, vertexLength_hasse_int, Int.natAbs_neg]

private lemma mapsTo_little_neg_int :
    ∀ f : LittleLipschitzSpace isTree_hasse_int 0,
      BddAbove (Set.range fun v : {v : ℤ // v ≠ 0} ↦
        ‖f (-v.1) - f (-(isTree_hasse_int.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℤ ↦ ‖f (-v) - f (-(isTree_hasse_int.treeParent 0 v))‖)
        (Filter.comap ((hasse ℤ).vertexLength 0) Filter.atTop) (𝓝 0) :=
  mapsTo_little_of_isTreeLipschitzMap isTree_hasse_int 0
    isTreeLipschitzMap_neg_int tendsto_vertexLength_neg_int

/-- Non-vacuity of the standing hypotheses for Erratum 3 on `(hasse ℤ, 0)` with `φ(k) = -k`:
`(hasse ℤ, 0)` is a locally finite nontrivial rooted tree satisfying `IsPaperRootedTree`, and
`φ(k) = -k` is injective, tree-Lipschitz, and induces a bounded composition operator on
`LittleLipschitzSpace isTree_hasse_int 0`. -/
theorem erratum3_hypotheses_nonempty :
    ∃ (V : Type) (G : SimpleGraph V) (hG : G.IsTree) (o : V) (_ : G.LocallyFinite)
      (_ : Nontrivial V) (_ : IsPaperRootedTree G hG o) (φ : V → V),
      Function.Injective φ ∧ IsTreeLipschitzMap G φ ∧
        (∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
          ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
          Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
            (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) :=
  ⟨ℤ, hasse ℤ, isTree_hasse_int, 0, inferInstance, inferInstance, isPaperRootedTree_hasse_int,
    fun k ↦ -k, neg_injective, isTreeLipschitzMap_neg_int, mapsTo_little_neg_int⟩

/-- Strengthened Erratum 3 disproof (lines 823–824): even assuming `C_φ` maps
`LittleLipschitzSpace isTree_hasse_int 0` into itself, injectivity of `φ` does not imply the
finiteness equivalence. -/
theorem erratum3_finite_preimage_iff_of_mapsTo_false :
    ¬ (∀ (_ : IsPaperRootedTree (hasse ℤ) isTree_hasse_int 0) (φ : ℤ → ℤ),
      (∀ f : LittleLipschitzSpace isTree_hasse_int 0,
        BddAbove (Set.range fun v : {v : ℤ // v ≠ 0} ↦
          ‖f (φ v.1) - f (φ (isTree_hasse_int.treeParent 0 v.1))‖) ∧
        Tendsto (fun v : ℤ ↦ ‖f (φ v) - f (φ (isTree_hasse_int.treeParent 0 v))‖)
          (Filter.comap ((hasse ℤ).vertexLength 0) Filter.atTop) (𝓝 0)) →
      Function.Injective φ →
        ((∀ v, (preimageTimes φ v).Finite) ↔ (∀ v, (iterPreimageUnion φ v).Finite))) := by
  intro h
  have hleft := ((h isPaperRootedTree_hasse_int (fun k ↦ -k) mapsTo_little_neg_int
    neg_injective).mpr fun v ↦ by
      rw [iterPreimageUnion_neg_int]; exact (Set.finite_singleton (-v)).insert v) 1
  rw [preimageTimes_neg_int] at hleft; exact Set.Ici_infinite (1 : ℕ) hleft

/-- Erratum 3 (lines 823–824): injectivity of `φ` alone does not imply the equivalence between
finiteness of `preimageTimes φ v` for all `v` and finiteness of `iterPreimageUnion φ v` for all
`v`, refuted on `(hasse ℤ, 0)` by `φ(k) = -k`. -/
theorem erratum3_finite_preimage_iff_false :
    ¬ (∀ (_ : IsPaperRootedTree (hasse ℤ) isTree_hasse_int 0) (φ : ℤ → ℤ),
      Function.Injective φ →
        ((∀ v, (preimageTimes φ v).Finite) ↔ (∀ v, (iterPreimageUnion φ v).Finite))) :=
  fun h ↦ erratum3_finite_preimage_iff_of_mapsTo_false fun hT φ _ hinj ↦ h hT φ hinj

/-- Strengthened Erratum 3 disproof (lines 824–826): even assuming `C_φ` maps
`LittleLipschitzSpace isTree_hasse_int 0` into itself, injectivity of `φ` does not imply
`(iterPreimageUnion φ v).Infinite ↔ preimageTimes φ v = Set.Ici 1`. -/
theorem erratum3_infinite_preimage_iff_of_mapsTo_false :
    ¬ (∀ (_ : IsPaperRootedTree (hasse ℤ) isTree_hasse_int 0) (φ : ℤ → ℤ),
      (∀ f : LittleLipschitzSpace isTree_hasse_int 0,
        BddAbove (Set.range fun v : {v : ℤ // v ≠ 0} ↦
          ‖f (φ v.1) - f (φ (isTree_hasse_int.treeParent 0 v.1))‖) ∧
        Tendsto (fun v : ℤ ↦ ‖f (φ v) - f (φ (isTree_hasse_int.treeParent 0 v))‖)
          (Filter.comap ((hasse ℤ).vertexLength 0) Filter.atTop) (𝓝 0)) →
      Function.Injective φ →
        ∀ v, (iterPreimageUnion φ v).Infinite ↔ preimageTimes φ v = Set.Ici 1) := by
  intro h
  have hinf := (h isPaperRootedTree_hasse_int (fun k ↦ -k) mapsTo_little_neg_int
    neg_injective 1).mpr (preimageTimes_neg_int 1)
  rw [iterPreimageUnion_neg_int] at hinf; exact hinf ((Set.finite_singleton (-1 : ℤ)).insert 1)

/-- Erratum 3 (lines 824–826): injectivity of `φ` alone does not imply the equivalence between
infinitude of `iterPreimageUnion φ v` and `preimageTimes φ v = Set.Ici 1`, refuted on
`(hasse ℤ, 0)` by `φ(k) = -k` at `v = 1`. -/
theorem erratum3_infinite_preimage_iff_false :
    ¬ (∀ (_ : IsPaperRootedTree (hasse ℤ) isTree_hasse_int 0) (φ : ℤ → ℤ),
      Function.Injective φ →
        ∀ v, (iterPreimageUnion φ v).Infinite ↔ preimageTimes φ v = Set.Ici 1) :=
  fun h ↦ erratum3_infinite_preimage_iff_of_mapsTo_false fun hT φ _ hinj ↦ h hT φ hinj

/-- Sharp pointwise repair for Erratum 3 (lines 823–824): if `φ` is injective and has no periodic
points of positive period, then `preimageTimes φ v` is finite iff `iterPreimageUnion φ v` is
finite. -/
theorem finite_preimageTimes_iff_finite_iterPreimageUnion {V : Type*} {φ : V → V}
    (hinj : Function.Injective φ) (hnoper : ∀ w : V, ∀ m : ℕ, 0 < m → φ^[m] w ≠ w) (v : V) :
    (preimageTimes φ v).Finite ↔ (iterPreimageUnion φ v).Finite := by
  classical
  constructor
  · intro hfin
    have hsub : iterPreimageUnion φ v ⊆ ⋃ n ∈ preimageTimes φ v, φ^[n] ⁻¹' {v} := by
      rintro u hu; obtain ⟨n, hn1, hnu⟩ := (mem_iterPreimageUnion_iff φ v u).mp hu
      exact Set.mem_biUnion ⟨by omega, ⟨u, hnu⟩⟩ hnu
    refine (hfin.biUnion fun n _ ↦ Set.Subsingleton.finite fun u₁ hu₁ u₂ hu₂ ↦
      (hinj.iterate n) ((Set.mem_preimage.mp hu₁ : φ^[n] u₁ = v).trans
        (Set.mem_preimage.mp hu₂ : φ^[n] u₂ = v).symm)).subset hsub
  · intro hfin
    choose g hg using (fun n : preimageTimes φ v ↦ n.2.2 : ∀ n : preimageTimes φ v, ∃ u, _)
    have hg_le : ∀ a b : preimageTimes φ v, g a = g b → a.1 ≤ b.1 → a = b := fun a b hgn hle ↦ by
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Subtype.ext heq
      · exact (hnoper v (b.1 - a.1) (by omega) <|
          (congrArg (φ^[b.1 - a.1]) (hg a).symm).trans <| by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hgn]; exact hg b).elim
    have hg_inj : Function.Injective g := fun a b hab ↦
      (le_total a.1 b.1).elim (hg_le a b hab) fun hle ↦ (hg_le b a hab.symm hle).symm
    have : Finite (iterPreimageUnion φ v) := hfin.to_subtype
    have : Finite (preimageTimes φ v) := Finite.of_injective
      (fun n : preimageTimes φ v ↦ (⟨g n, (mem_iterPreimageUnion_iff φ v (g n)).mpr
        ⟨n.1, n.2.1, hg n⟩⟩ : iterPreimageUnion φ v))
      fun n₁ n₂ h ↦ hg_inj (congrArg Subtype.val h)
    exact Set.toFinite (preimageTimes φ v)

/-- Sharp global repair for Erratum 3 (lines 823–824): if `φ` is injective and has no periodic
points of positive period, then `(∀ v, (preimageTimes φ v).Finite) ↔
(∀ v, (iterPreimageUnion φ v).Finite)`. -/
theorem finite_preimage_iff_of_injective_of_no_periodic {V : Type*} {φ : V → V}
    (hinj : Function.Injective φ) (hnoper : ∀ w : V, ∀ m : ℕ, 0 < m → φ^[m] w ≠ w) :
    (∀ v : V, (preimageTimes φ v).Finite) ↔ (∀ v : V, (iterPreimageUnion φ v).Finite) :=
  forall_congr' fun v ↦ finite_preimageTimes_iff_finite_iterPreimageUnion hinj hnoper v

/-- Sharp repair for Erratum 3 (lines 824–826): if `φ` is injective and has no periodic points of
positive period, then for every `v`, `iterPreimageUnion φ v` is infinite iff
`preimageTimes φ v = Set.Ici 1`. -/
theorem infinite_preimage_iff_of_injective_of_no_periodic {V : Type*} {φ : V → V}
    (hinj : Function.Injective φ) (hnoper : ∀ w : V, ∀ m : ℕ, 0 < m → φ^[m] w ≠ w) :
    ∀ v : V, (iterPreimageUnion φ v).Infinite ↔ preimageTimes φ v = Set.Ici 1 := fun v ↦ by
  constructor
  · intro hinf
    have hpt_inf : (preimageTimes φ v).Infinite := fun hfin ↦
      hinf ((finite_preimageTimes_iff_finite_iterPreimageUnion hinj hnoper v).mp hfin)
    ext m; rw [mem_preimageTimes_iff, Set.mem_Ici]
    refine ⟨fun ⟨hm, _⟩ ↦ by omega, fun hm1 ↦ ⟨by omega, ?_⟩⟩
    obtain ⟨n, ⟨_, u, hu⟩, hn_not⟩ := Set.not_subset.mp fun hsub ↦
      hpt_inf ((Finset.finite_toSet (Finset.range m)).subset hsub)
    have hmn : m ≤ n := by rw [Finset.mem_coe, Finset.mem_range] at hn_not; omega
    exact ⟨φ^[n - m] u, by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn, hu]⟩
  · intro heq hfin
    have hpt_fin := (finite_preimageTimes_iff_finite_iterPreimageUnion hinj hnoper v).mpr hfin
    rw [heq] at hpt_fin; exact Set.Ici_infinite (1 : ℕ) hpt_fin

/-- Specialization of the sharp finiteness repair to any symbol `φ` inducing a hypercyclic
multiple `lam • C_φ` on `LittleLipschitzSpace hG o`. -/
theorem finite_preimage_iff_of_isHypercyclic_smul_compLittle {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (lam : ℂ) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (hhc : Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap)) :
    (∀ v : V, (preimageTimes φ v).Finite) ↔ (∀ v : V, (iterPreimageUnion φ v).Finite) :=
  finite_preimage_iff_of_injective_of_no_periodic
    (injective_of_isHypercyclic_smul_compLittle hG o lam φ hmap hhc)
    (no_periodicPts_of_isHypercyclic_smul_compLittle hG o lam φ hmap hhc)

/-- Specialization of the sharp infinitude repair to any symbol `φ` inducing a hypercyclic
multiple `lam • C_φ` on `LittleLipschitzSpace hG o`. -/
theorem infinite_preimage_iff_of_isHypercyclic_smul_compLittle {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (lam : ℂ) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (hhc : Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap)) :
    ∀ v : V, (iterPreimageUnion φ v).Infinite ↔ preimageTimes φ v = Set.Ici 1 :=
  infinite_preimage_iff_of_injective_of_no_periodic
    (injective_of_isHypercyclic_smul_compLittle hG o lam φ hmap hhc)
    (no_periodicPts_of_isHypercyclic_smul_compLittle hG o lam φ hmap hhc)

end PreimagesAndErratum3

section NatPreimageBound

/-- Section 4 (line 830): for any strictly increasing `φ : ℕ → ℕ` with `φ 0 > 0`, the
preimage-time set `R_j = preimageTimes φ j` is finite with cardinality at most `j` for all `j`. -/
theorem ncard_preimageTimes_le_of_strictMono {φ : ℕ → ℕ} (hmono : StrictMono φ) (h0 : 0 < φ 0) :
    ∀ j : ℕ, (preimageTimes φ j).Finite ∧ (preimageTimes φ j).ncard ≤ j := by
  have hge_succ : ∀ k : ℕ, k + 1 ≤ φ k := fun k ↦ by
    induction k with
    | zero => exact h0
    | succ k ih => have := hmono (Nat.lt_add_one k); omega
  have hiter_ge : ∀ n m : ℕ, m + n ≤ φ^[n] m := fun n ↦ by
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m; rw [Function.iterate_succ_apply']
      have := hge_succ (φ^[n] m); have := ih m; omega
  intro j
  have hsub : preimageTimes φ j ⊆ (Finset.Icc 1 j : Set ℕ) := by
    rintro n hn; obtain ⟨_, m, hm⟩ := (mem_preimageTimes_iff φ j n).mp hn
    rw [Finset.mem_coe, Finset.mem_Icc]; have := hiter_ge n m; omega
  have hfin_icc : (Finset.Icc 1 j : Set ℕ).Finite := Finset.finite_toSet (Finset.Icc 1 j)
  refine ⟨hfin_icc.subset hsub, (Set.ncard_le_ncard hsub hfin_icc).trans ?_⟩
  rw [Set.ncard_coe_finset, Nat.card_Icc]; omega

end NatPreimageBound

section IntTreeExample

/-- The symbol `φ : ℤ → ℤ` from the Section 4 `ℤ`-tree example (lines 834–838):
`φ(j) = j + 1` for `j < 0`, and `φ(j) = 2 * j + 1` for `j ≥ 0`. -/
def intShiftMap (j : ℤ) : ℤ :=
  if j < 0 then j + 1 else 2 * j + 1

/-- Definitional formula for `intShiftMap`. -/
theorem intShiftMap_def (j : ℤ) :
    intShiftMap j = if j < 0 then j + 1 else 2 * j + 1 := by rfl

/-- Evaluation rule for `intShiftMap`. -/
@[simp]
theorem intShiftMap_apply (j : ℤ) :
    intShiftMap j = if j < 0 then j + 1 else 2 * j + 1 := by rfl

/-- Strict monotonicity of `intShiftMap`. -/
theorem strictMono_intShiftMap : StrictMono intShiftMap := by
  intro a b hab; simp only [intShiftMap_apply]; split_ifs <;> omega

/-- Injectivity of `intShiftMap`. -/
theorem injective_intShiftMap : Function.Injective intShiftMap :=
  strictMono_intShiftMap.injective

/-- `intShiftMap` is a tree-Lipschitz self-map of `SimpleGraph.hasse ℤ`. -/
theorem isTreeLipschitzMap_intShiftMap : IsTreeLipschitzMap (hasse ℤ) intShiftMap := by
  rw [isTreeLipschitzMap_iff_bddAbove_parent isTree_hasse_int 0]
  refine ⟨2, ?_⟩; rintro _ ⟨⟨u, hu⟩, rfl⟩
  dsimp only; rw [dist_hasse_int, treeParent_hasse_int hu]; simp only [intShiftMap_apply]
  split_ifs <;> omega

/-- The tree Lipschitz constant of `intShiftMap` on `SimpleGraph.hasse ℤ` equals `2`. -/
theorem treeLipschitzConst_intShiftMap :
    treeLipschitzConst (hasse ℤ) intShiftMap = 2 := by
  rw [treeLipschitzConst_eq_iSup_parent isTree_hasse_int 0 isTreeLipschitzMap_intShiftMap]
  have : Nonempty {v : ℤ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have hle2 : ∀ u : {v : ℤ // v ≠ 0}, ((hasse ℤ).dist (intShiftMap u.1)
      (intShiftMap (isTree_hasse_int.treeParent 0 u.1)) : ℝ) ≤ 2 := fun ⟨u, hu⟩ ↦ by
    dsimp only; rw [dist_hasse_int, treeParent_hasse_int hu]; simp only [intShiftMap_apply]
    exact_mod_cast (by split_ifs <;> omega : ((if u < 0 then u + 1 else 2 * u + 1) -
      if (if 0 < u then u - 1 else u + 1) < 0 then (if 0 < u then u - 1 else u + 1) + 1
      else 2 * (if 0 < u then u - 1 else u + 1) + 1).natAbs ≤ 2)
  have hbdd : BddAbove (Set.range fun u : {v : ℤ // v ≠ 0} ↦ ((hasse ℤ).dist (intShiftMap u.1)
      (intShiftMap (isTree_hasse_int.treeParent 0 u.1)) : ℝ)) :=
    ⟨2, by rintro _ ⟨u, rfl⟩; exact hle2 u⟩
  have h1 : ((hasse ℤ).dist (intShiftMap 1)
      (intShiftMap (isTree_hasse_int.treeParent 0 1)) : ℝ) = 2 := by
    rw [treeParent_hasse_int one_ne_zero, dist_hasse_int]; norm_num [intShiftMap_apply]
  exact le_antisymm (ciSup_le hle2) (h1 ▸ le_ciSup hbdd ⟨1, one_ne_zero⟩)

/-- Root distances diverge under `intShiftMap` along `comap ((hasse ℤ).vertexLength 0) atTop`. -/
theorem tendsto_vertexLength_intShiftMap :
    Tendsto (fun v : ℤ ↦ (hasse ℤ).vertexLength 0 (intShiftMap v))
      (Filter.comap ((hasse ℤ).vertexLength 0) Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro b; rw [Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨b + 1, fun m hm v hv ↦ ?_⟩
  rw [← hv, vertexLength_hasse_int] at hm
  rw [vertexLength_hasse_int, intShiftMap_apply]; split_ifs <;> omega

/-- Bounded composition operator `C_φ` on `LittleLipschitzSpace isTree_hasse_int 0` induced by
`intShiftMap`. -/
def intShiftCompLittleCLM :
    LittleLipschitzSpace isTree_hasse_int 0 →L[ℂ] LittleLipschitzSpace isTree_hasse_int 0 :=
  compLittleCLMOfMapsTo isTree_hasse_int 0 intShiftMap
    (mapsTo_little_of_isTreeLipschitzMap isTree_hasse_int 0 isTreeLipschitzMap_intShiftMap
      tendsto_vertexLength_intShiftMap)

/-- Pointwise evaluation of `intShiftCompLittleCLM`. -/
@[simp]
theorem intShiftCompLittleCLM_apply (f : LittleLipschitzSpace isTree_hasse_int 0) (v : ℤ) :
    intShiftCompLittleCLM f v = f (intShiftMap v) :=
  compLittleCLMOfMapsTo_apply isTree_hasse_int 0 intShiftMap _ f v

/-- Compatibility of `intShiftCompLittleCLM` with `compLittleCLMOfTreeLipschitz`. -/
theorem intShiftCompLittleCLM_eq_compLittleCLMOfTreeLipschitz :
    intShiftCompLittleCLM = compLittleCLMOfTreeLipschitz isTree_hasse_int 0
      isTreeLipschitzMap_intShiftMap tendsto_vertexLength_intShiftMap := by
  ext f v; simp

/-- Exact operator norm of `intShiftCompLittleCLM`: `‖C_φ‖ = 2`. -/
theorem opNorm_intShiftCompLittleCLM : ‖intShiftCompLittleCLM‖ = 2 := by
  rw [intShiftCompLittleCLM, opNorm_compLittleCLM, vertexLength_hasse_int,
    treeLipschitzConst_intShiftMap]
  norm_num [intShiftMap_apply]

private lemma smul_intShiftComp_pow_apply (lam : ℂ) (n : ℕ)
    (f : LittleLipschitzSpace isTree_hasse_int 0) (v : ℤ) :
    (((lam • intShiftCompLittleCLM) ^ n) f) v = lam ^ n * f (intShiftMap^[n] v) :=
  smul_compLittleCLMOfMapsTo_pow_apply isTree_hasse_int 0 intShiftMap _ lam n f v

private lemma intShiftMap_iter_nonneg {x : ℤ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ intShiftMap^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply', intShiftMap_apply]; split_ifs <;> omega

private lemma intShiftMap_iter_sub_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    intShiftMap^[n] b - intShiftMap^[n] a = (2 : ℤ) ^ n * (b - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han := intShiftMap_iter_nonneg ha n; have hbn := intShiftMap_iter_nonneg hb n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      intShiftMap_apply, intShiftMap_apply]
    split_ifs <;> try omega
    rw [show (2 * intShiftMap^[n] b + 1) - (2 * intShiftMap^[n] a + 1) =
      2 * (intShiftMap^[n] b - intShiftMap^[n] a) by ring, ih, pow_succ']; ring

private lemma intShiftMap_iter_sub_nat_of_nonpos {j : ℤ} (hj : j ≤ 0) (n : ℕ) :
    intShiftMap^[n] (j - (n : ℤ)) = j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, intShiftMap_apply]; split_ifs
    · rw [show j - ((n + 1 : ℕ) : ℤ) + 1 = j - (n : ℤ) by push_cast; ring, ih]
    · omega

private lemma intShiftMap_iter_zero (n : ℕ) : intShiftMap^[n] 0 = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by norm_num)
    rw [Function.iterate_succ_apply', ih, intShiftMap_apply]
    split_ifs <;> [omega; (rw [pow_succ']; ring)]

private lemma intShiftMap_iter_eq_zero_iff (n : ℕ) (u : ℤ) :
    intShiftMap^[n] u = 0 ↔ u = -(n : ℤ) := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have h0 := intShiftMap_iter_sub_nat_of_nonpos (j := 0) le_rfl n; rw [zero_sub] at h0
    exact (strictMono_intShiftMap.iterate n).injective (hu.trans h0.symm)
  · rintro rfl; simpa using intShiftMap_iter_sub_nat_of_nonpos (j := 0) le_rfl n

/-- Section 4 (line 842): `⋃ n ≥ 1, φ^(-n)({0}) = { -n | n ≥ 1 }`. -/
theorem iterPreimageUnion_intShiftMap_zero :
    iterPreimageUnion intShiftMap 0 = Set.range fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ) := by
  ext u; rw [mem_iterPreimageUnion_iff, Set.mem_range]
  refine ⟨fun ⟨n, hn, hu⟩ ↦ ?_, fun ⟨n, hu⟩ ↦ ?_⟩
  · rw [intShiftMap_iter_eq_zero_iff n] at hu; exact ⟨n - 1, by rw [Nat.sub_add_cancel hn, hu]⟩
  · subst hu; exact ⟨n + 1, by omega, by rw [intShiftMap_iter_eq_zero_iff (n + 1)]⟩

private lemma preimageTimes_intShiftMap_of_nonpos {j : ℤ} (hj : j ≤ 0) :
    preimageTimes intShiftMap j = Set.Ici 1 := by
  ext n; rw [mem_preimageTimes_iff, Set.mem_Ici]
  exact ⟨fun ⟨hn, _⟩ ↦ by omega,
    fun hn ↦ ⟨by omega, ⟨j - (n : ℤ), intShiftMap_iter_sub_nat_of_nonpos hj n⟩⟩⟩

/-- Section 4 (line 842): `preimageTimes intShiftMap 0 = Set.Ici 1`. -/
theorem preimageTimes_intShiftMap_zero : preimageTimes intShiftMap 0 = Set.Ici 1 :=
  preimageTimes_intShiftMap_of_nonpos le_rfl

/-- Section 4 (line 843): `preimageTimes intShiftMap j = Set.Ici 1` for every `j < 0`. -/
theorem preimageTimes_intShiftMap_of_neg {j : ℤ} (hj : j < 0) :
    preimageTimes intShiftMap j = Set.Ici 1 :=
  preimageTimes_intShiftMap_of_nonpos hj.le

/-- Section 4 (line 844): `preimageTimes intShiftMap (2^k - 1) = Set.Ici 1` for every `k ≥ 1`. -/
theorem preimageTimes_intShiftMap_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    preimageTimes intShiftMap ((2 : ℤ) ^ k - 1) = Set.Ici 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  ext n; rw [mem_preimageTimes_iff, Set.mem_Ici]
  refine ⟨fun ⟨hn, _⟩ ↦ by omega, fun hn ↦ ⟨by omega, ?_⟩⟩
  by_cases hnk : n ≤ k' + 1
  · exact ⟨intShiftMap^[k' + 1 - n] 0, by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hnk, intShiftMap_iter_zero]⟩
  · obtain ⟨u, hu⟩ : ∃ u : ℤ, intShiftMap^[n - (k' + 1)] u = 0 :=
      ⟨_, by simpa using intShiftMap_iter_sub_nat_of_nonpos (j := 0) le_rfl (n - (k' + 1))⟩
    exact ⟨u, by
      rw [show n = (k' + 1) + (n - (k' + 1)) by omega, Function.iterate_add_apply, hu,
        intShiftMap_iter_zero]⟩

private def intShiftCutoff (w : ℤ) : ℕ :=
  if w < 0 then (-w).natAbs else 0

private lemma intShiftCutoff_neg_le {w : ℤ} : -(intShiftCutoff w : ℤ) ≤ w := by
  dsimp only [intShiftCutoff]; split_ifs <;> omega

private lemma intShiftMap_iter_cutoff_add_one_facts (w : ℤ) :
    0 ≤ intShiftMap^[intShiftCutoff w + 1] (w - 1) ∧
      0 ≤ intShiftMap^[intShiftCutoff w + 1] w ∧
      1 ≤ intShiftMap^[intShiftCutoff w + 1] w - intShiftMap^[intShiftCutoff w + 1] (w - 1) ∧
      1 ≤ intShiftMap^[intShiftCutoff w + 1] (w + 1) - intShiftMap^[intShiftCutoff w + 1] w := by
  by_cases hw : w < 0
  · have hkw : intShiftCutoff w = (-w).natAbs := by simp [intShiftCutoff, hw]
    set k : ℕ := (-w).natAbs
    have h0 : ∀ j : ℕ, intShiftMap^[j] (-(j : ℤ)) = 0 := fun j ↦ by
      simpa using intShiftMap_iter_sub_nat_of_nonpos (j := 0) le_rfl j
    have hwm1 : intShiftMap^[k + 1] (w - 1) = 0 := by
      rw [show w - 1 = -((k + 1 : ℕ) : ℤ) by omega]; exact h0 (k + 1)
    have hw0 : intShiftMap^[k + 1] w = 1 := by
      rw [Function.iterate_succ_apply', show w = -(k : ℤ) by omega, h0 k, intShiftMap_apply]
      norm_num
    have hwp1 : intShiftMap^[k + 1] (w + 1) = 3 := by
      rw [show k + 1 = 2 + (k - 1) by omega, Function.iterate_add_apply,
        show w + 1 = -((k - 1 : ℕ) : ℤ) by omega, h0 (k - 1)]
      norm_num [intShiftMap_apply]
    rw [hkw, hwm1, hw0, hwp1]; omega
  · have hkw : intShiftCutoff w = 0 := by simp [intShiftCutoff, hw]
    simp only [hkw, zero_add, Function.iterate_one, intShiftMap_apply]; split_ifs <;> omega

private lemma intShiftMap_iter_gap_of_ne {w : ℤ} {n : ℕ} (hn : intShiftCutoff w + 1 ≤ n)
    {u : ℤ} (hu : u ≠ w) :
    2 ^ (n - intShiftCutoff w - 1) ≤ (intShiftMap^[n] u - intShiftMap^[n] w).natAbs := by
  obtain ⟨hwm1_nn, hw_nn, hgap_left, hgap_right⟩ := intShiftMap_iter_cutoff_add_one_facts w
  set m : ℕ := n - intShiftCutoff w - 1
  have hiter : ∀ x : ℤ, intShiftMap^[n] x =
      intShiftMap^[m] (intShiftMap^[intShiftCutoff w + 1] x) := fun x ↦ by
    rw [show n = m + (intShiftCutoff w + 1) by omega, Function.iterate_add_apply]
  have hm_cast : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by norm_cast
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hmono := (strictMono_intShiftMap.iterate n).monotone (by omega : u ≤ w - 1)
    have hdiff : intShiftMap^[n] w - intShiftMap^[n] (w - 1) = (2 : ℤ) ^ m *
        (intShiftMap^[intShiftCutoff w + 1] w - intShiftMap^[intShiftCutoff w + 1] (w - 1)) := by
      rw [hiter w, hiter (w - 1)]; exact intShiftMap_iter_sub_of_nonneg hwm1_nn hw_nn m
    have := mul_le_mul_of_nonneg_left hgap_left (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m); omega
  · have hmono := (strictMono_intShiftMap.iterate n).monotone (by omega : w + 1 ≤ u)
    have hdiff : intShiftMap^[n] (w + 1) - intShiftMap^[n] w = (2 : ℤ) ^ m *
        (intShiftMap^[intShiftCutoff w + 1] (w + 1) - intShiftMap^[intShiftCutoff w + 1] w) := by
      rw [hiter (w + 1), hiter w]; exact intShiftMap_iter_sub_of_nonneg hw_nn (by omega) m
    have := mul_le_mul_of_nonneg_left hgap_right (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m); omega

private noncomputable def intTentFun (lam : ℂ) (w : ℤ) (n : ℕ) (z : ℤ) : ℂ :=
  lam ^ (-(n : ℤ)) *
    ((max (0 : ℝ) (1 - ((z - intShiftMap^[n] w).natAbs : ℝ) /
      ((2 ^ (n - intShiftCutoff w - 1) : ℕ) : ℝ)) : ℝ) : ℂ)

private lemma intTentFun_eq_zero_of_ge (lam : ℂ) (w : ℤ) (n : ℕ) {z : ℤ}
    (hz : 2 ^ (n - intShiftCutoff w - 1) ≤ (z - intShiftMap^[n] w).natAbs) :
    intTentFun lam w n z = 0 := by
  have hR_pos : (0 : ℝ) < ((2 ^ (n - intShiftCutoff w - 1) : ℕ) : ℝ) := by positivity
  have hge1 : (1 : ℝ) ≤ ((z - intShiftMap^[n] w).natAbs : ℝ) /
      ((2 ^ (n - intShiftCutoff w - 1) : ℕ) : ℝ) := (one_le_div hR_pos).mpr (by exact_mod_cast hz)
  dsimp only [intTentFun]; rw [max_eq_left (by linarith), Complex.ofReal_zero, mul_zero]

private noncomputable def intTent (lam : ℂ) (w : ℤ) (n : ℕ) :
    LittleLipschitzSpace isTree_hasse_int 0 :=
  LittleLipschitzSpace.ofTendstoCofinite (intTentFun lam w n) <|
    tendsto_const_nhds.congr' <| Filter.eventually_cofinite.mpr <| by
      let R : ℕ := 2 ^ (n - intShiftCutoff w - 1)
      refine (Set.finite_Icc (intShiftMap^[n] w - (R : ℤ) - 1)
        (intShiftMap^[n] w + (R : ℤ) + 1)).subset fun z hz ↦ ?_
      rw [Set.mem_ofPred_eq] at hz; dsimp only at hz; by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hz_ge : R ≤ (z - intShiftMap^[n] w).natAbs := by omega
      have hp_ge : R ≤ (isTree_hasse_int.treeParent 0 z - intShiftMap^[n] w).natAbs := by
        by_cases hz0 : z = 0
        · subst hz0; rw [isTree_hasse_int.treeParent_root]; exact hz_ge
        · rw [treeParent_hasse_int hz0]; split_ifs <;> omega
      rw [intTentFun_eq_zero_of_ge lam w n hz_ge, intTentFun_eq_zero_of_ge lam w n hp_ge,
        sub_zero, norm_zero] at hz; exact hz rfl

private lemma intTent_apply (lam : ℂ) (w : ℤ) (n : ℕ) (z : ℤ) :
    intTent lam w n z = intTentFun lam w n z := rfl

private lemma intTent_zero {lam : ℂ} {w : ℤ} {n : ℕ} (hn : intShiftCutoff w + 1 ≤ n) :
    intTent lam w n 0 = 0 := by
  have hneg_lt : -(n : ℤ) < w := by have := intShiftCutoff_neg_le (w := w); omega
  have h0 : intShiftMap^[n] (-(n : ℤ)) = 0 := by
    simpa using intShiftMap_iter_sub_nat_of_nonpos (j := 0) le_rfl n
  have hgap := intShiftMap_iter_gap_of_ne hn hneg_lt.ne
  rw [h0] at hgap; exact intTentFun_eq_zero_of_ge lam w n hgap

private lemma abs_max_zero_sub_max_zero (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
    exact (show x ≤ x - y by linarith).trans (le_abs_self (x - y))
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact (show y ≤ -(x - y) by linarith).trans (neg_le_abs (x - y))
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _

private lemma norm_intTent_le {lam : ℂ} (hlam : lam ≠ 0) {w : ℤ} {n : ℕ}
    (hn : intShiftCutoff w + 1 ≤ n) :
    ‖intTent lam w n‖ ≤ (2 : ℝ) ^ (intShiftCutoff w + 1) * (2 * ‖lam‖)⁻¹ ^ n := by
  let R : ℕ := 2 ^ (n - intShiftCutoff w - 1)
  let g : ℤ → ℝ := fun z ↦ max 0 (1 - ((z - intShiftMap^[n] w).natAbs : ℝ) / (R : ℝ))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  refine (LipschitzSpace.norm_le_iff (f := (intTent lam w n).toLipFun) (by positivity)).mpr
    ⟨by change ‖intTent lam w n 0‖ ≤ _; rw [intTent_zero hn, norm_zero]; positivity,
     fun v hv ↦ ?_⟩
  change ‖intTent lam w n v - intTent lam w n (isTree_hasse_int.treeParent 0 v)‖ ≤ _
  have hpar : (v - isTree_hasse_int.treeParent 0 v).natAbs = 1 := by
    rw [treeParent_hasse_int hv]; split_ifs <;> omega
  have hdiff : |((isTree_hasse_int.treeParent 0 v - intShiftMap^[n] w).natAbs : ℝ) -
      ((v - intShiftMap^[n] w).natAbs : ℝ)| ≤ 1 := by
    exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ :
      |((isTree_hasse_int.treeParent 0 v - intShiftMap^[n] w).natAbs : ℤ) -
        ((v - intShiftMap^[n] w).natAbs : ℤ)| ≤ 1)
  have hg_le : |g v - g (isTree_hasse_int.treeParent 0 v)| ≤ 1 / (R : ℝ) := by
    refine (abs_max_zero_sub_max_zero _ _).trans ?_
    rw [show (1 - ((v - intShiftMap^[n] w).natAbs : ℝ) / (R : ℝ)) -
        (1 - ((isTree_hasse_int.treeParent 0 v - intShiftMap^[n] w).natAbs : ℝ) / (R : ℝ)) =
        (((isTree_hasse_int.treeParent 0 v - intShiftMap^[n] w).natAbs : ℝ) -
          ((v - intShiftMap^[n] w).natAbs : ℝ)) / (R : ℝ) by ring,
      abs_div, abs_of_pos hR_pos]
    exact div_le_div_of_nonneg_right hdiff hR_pos.le
  have hpow_split : (2 : ℝ) ^ n = (R : ℝ) * (2 : ℝ) ^ (intShiftCutoff w + 1) := by
    dsimp [R]; push_cast
    rw [← pow_add, show (n - intShiftCutoff w - 1) + (intShiftCutoff w + 1) = n by omega]
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  rw [intTent_apply, intTent_apply, intTentFun, intTentFun, ← mul_sub, ← Complex.ofReal_sub,
    norm_mul, norm_zpow, zpow_neg, zpow_natCast, Complex.norm_real, Real.norm_eq_abs]
  calc (‖lam‖ ^ n)⁻¹ * |g v - g (isTree_hasse_int.treeParent 0 v)|
      ≤ (‖lam‖ ^ n)⁻¹ * (1 / (R : ℝ)) := mul_le_mul_of_nonneg_left hg_le (by positivity)
    _ = (2 : ℝ) ^ (intShiftCutoff w + 1) * (2 * ‖lam‖)⁻¹ ^ n := by
        rw [mul_inv, mul_pow, inv_pow, inv_pow, hpow_split]; field_simp

private lemma smul_intShiftComp_pow_tent {lam : ℂ} (hlam : lam ≠ 0) {w : ℤ} {n : ℕ}
    (hn : intShiftCutoff w + 1 ≤ n) :
    ((lam • intShiftCompLittleCLM) ^ n) (intTent lam w n) =
      singletonIndicatorLip isTree_hasse_int 0 w := by
  ext u
  rw [smul_intShiftComp_pow_apply, intTent_apply, singletonIndicatorLip_apply,
    singletonIndicatorFun_apply]
  by_cases hu : u = w
  · subst hu; dsimp only [intTentFun]
    simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, zero_le_one,
      max_eq_right, Complex.ofReal_one, mul_one, zpow_neg, zpow_natCast,
      Set.indicator_of_mem (Set.mem_singleton u)]
    exact mul_inv_cancel₀ (pow_ne_zero n hlam)
  · rw [intTentFun_eq_zero_of_ge lam w n (intShiftMap_iter_gap_of_ne hn hu), mul_zero,
      Set.indicator_of_notMem (by simpa using hu)]

private lemma tendsto_finset_sum_zero {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {F : ι → ℕ → E}
    (hF : ∀ i ∈ s, Tendsto (F i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, F i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, zero_add] using
      (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Section 4 (line 845): for every `λ ∈ ℂ` with `1 / 2 < ‖λ‖ < 1`, the operator
`λ • intShiftCompLittleCLM` is topologically mixing on `LittleLipschitzSpace isTree_hasse_int 0`.
-/
theorem isTopologicallyMixing_smul_intShiftCompLittleCLM {lam : ℂ} (hlo : 1 / 2 < ‖lam‖)
    (hhi : ‖lam‖ < 1) :
    Dynamics.IsTopologicallyMixing ⇑(lam • intShiftCompLittleCLM) := by
  classical
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let D : Set (LittleLipschitzSpace isTree_hasse_int 0) :=
    {f : LittleLipschitzSpace isTree_hasse_int 0 | (Function.support f).Finite}
  have hD_dense : Dense D := (dense_span_singletonIndicatorLip isTree_hasse_int 0).mono fun g hg ↦
    Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ (Set.finite_singleton w).subset fun z hz ↦ by
      by_contra hzw; exact hz (by simp [singletonIndicatorLip_apply, hzw]))
      (by simp [D]) (fun _ _ _ _ hx hy ↦ (hx.union hy).subset (Function.support_add _ _))
      (fun c _ _ hx ↦ hx.subset (Function.support_const_smul_subset c _)) hg
  let T := lam • intShiftCompLittleCLM
  have hT0 : ∀ f ∈ D, Tendsto (fun n : ℕ ↦ (T ^ n) f) atTop (𝓝 0) := fun f hf ↦ by
    have hfin : (Function.support f).Finite := hf
    let M : ℝ := ∑ w ∈ hfin.toFinset, ‖f w‖
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hf_le : ∀ z : ℤ, ‖f z‖ ≤ M := fun z ↦ by
      by_cases hz : f z = 0 <;> [simp [hz, hM_nn];
        exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (hfin.mem_toFinset.mpr hz)]
    have hnorm_le : ∀ n : ℕ, ‖(T ^ n) f‖ ≤ 2 * ‖lam‖ ^ n * M := fun n ↦
      (LipschitzSpace.norm_le_iff (f := ((T ^ n) f).toLipFun) (by positivity)).mpr
        ⟨by change ‖((T ^ n) f) 0‖ ≤ _; rw [smul_intShiftComp_pow_apply, norm_mul, norm_pow]
            nlinarith [hf_le (intShiftMap^[n] 0), pow_nonneg (norm_nonneg lam) n],
         fun v _ ↦ by
            change ‖((T ^ n) f) v - ((T ^ n) f) (isTree_hasse_int.treeParent 0 v)‖ ≤ _
            rw [smul_intShiftComp_pow_apply, smul_intShiftComp_pow_apply, ← mul_sub,
              norm_mul, norm_pow]
            have hsub := (norm_sub_le (f (intShiftMap^[n] v))
              (f (intShiftMap^[n] (isTree_hasse_int.treeParent 0 v)))).trans
              (add_le_add (hf_le _) (hf_le _))
            nlinarith [pow_nonneg (norm_nonneg lam) n]⟩
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_)
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hhi)).mul
      (tendsto_const_nhds (x := M))
  let S : ℕ → LittleLipschitzSpace isTree_hasse_int 0 → LittleLipschitzSpace isTree_hasse_int 0 :=
    fun n f ↦ if hf : (Function.support f).Finite then ∑ w ∈ hf.toFinset, f w • intTent lam w n
      else 0
  have hS0 : ∀ f ∈ D, Tendsto (fun n : ℕ ↦ S n f) atTop (𝓝 0) := fun f hf ↦ by
    have hfin : (Function.support f).Finite := hf
    rw [show (fun n : ℕ ↦ S n f) = fun n ↦ ∑ w ∈ hfin.toFinset, f w • intTent lam w n
      from funext fun n ↦ by dsimp only [S]; split_ifs; rfl]
    refine tendsto_finset_sum_zero hfin.toFinset fun w _ ↦ by
      have hnt : Tendsto (fun n : ℕ ↦ intTent lam w n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_atTop.mpr ⟨intShiftCutoff w + 1, fun _ hn ↦ norm_intTent_le hlam_ne hn⟩)
          (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ) ^
            (intShiftCutoff w + 1))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))))
      simpa only [smul_zero] using (tendsto_const_nhds (x := f w)).smul hnt
  have hTS : ∀ f ∈ D, Tendsto (fun n : ℕ ↦ (T ^ n) (S n f)) atTop (𝓝 f) := fun f hf ↦ by
    have hfin : (Function.support f).Finite := hf
    have hf_dec :
        f = ∑ w ∈ hfin.toFinset, f w • singletonIndicatorLip isTree_hasse_int 0 w := by
      ext z; rw [LittleLipschitzSpace.sum_apply]
      by_cases hz : z ∈ hfin.toFinset
      · rw [Finset.sum_eq_single z (fun w _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd hz h)]
        simp
      · rw [show f z = 0 by simpa [Set.Finite.mem_toFinset] using hz]
        exact (Finset.sum_eq_zero fun w hw ↦ by
          simp [show z ≠ w from fun h ↦ hz (h ▸ hw)]).symm
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨hfin.toFinset.sup (fun w ↦ intShiftCutoff w + 1), fun n hn ↦ ?_⟩)
    dsimp only
    rw [show S n f = ∑ w ∈ hfin.toFinset, f w • intTent lam w n by
        dsimp only [S]; split_ifs; rfl, map_sum,
      Finset.sum_congr rfl fun w hw ↦ by
        rw [map_smul, smul_intShiftComp_pow_tent hlam_ne
          ((Finset.le_sup (f := fun x ↦ intShiftCutoff x + 1) hw).trans hn)]]
    exact hf_dec
  exact Dynamics.isTopologicallyMixing_clm_of_dense_tendsto_zero hD_dense hD_dense hT0 hS0 hTS

/-- Immediate corollary of `isTopologicallyMixing_smul_intShiftCompLittleCLM`: for
`1 / 2 < ‖λ‖ < 1`, the operator `λ • intShiftCompLittleCLM` is hypercyclic. -/
theorem isHypercyclic_smul_intShiftCompLittleCLM {lam : ℂ} (hlo : 1 / 2 < ‖lam‖)
    (hhi : ‖lam‖ < 1) :
    Dynamics.IsHypercyclic (lam • intShiftCompLittleCLM) :=
  have : TopologicalSpace.SeparableSpace (LittleLipschitzSpace isTree_hasse_int 0) :=
    separableSpace_littleLipschitzSpace isTree_hasse_int 0
  Dynamics.IsTopologicallyTransitive.isHypercyclic
    (isTopologicallyMixing_smul_intShiftCompLittleCLM hlo hhi).isTopologicallyTransitive

end IntTreeExample

end Papers.arxiv_2505_02397
