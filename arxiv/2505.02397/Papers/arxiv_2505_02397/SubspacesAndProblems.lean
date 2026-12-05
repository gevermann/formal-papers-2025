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

public import Papers.arxiv_2505_02397.AccumulativeShift

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Hypercyclic Subspaces, Infinite-Dimensional Kernels, and Open Problems

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 4, lines 790–866):

1. Remark (a) after Problem 4.1 (`\label{P:mix_chaos_freq}`, ll. 796–800): for strictly
   increasing `φ : ℕ → ℕ` with `0 < φ 0`, hypercyclicity of `C_φ` on
   `LittleLipschitzSpace isTree_hasse_nat 0` implies `SatisfiesFrequentHypercyclicityCriterion`,
   `IsFrequentlyHypercyclic`, `IsDevaneyChaotic`, and `IsTopologicallyMixing` (and all four
   notions coincide).
2. Infinite-dimensional kernel of `C_φ` (ll. 847–848): for any rooted tree `(G, o)`, the
   singleton indicators `singletonIndicatorLip hG o v` for `v ∉ Set.range φ` form a linearly
   independent family in `LinearMap.ker (compLittleCLMOfMapsTo hG o φ hmap).toLinearMap`, so
   `ker C_φ` is infinite-dimensional whenever `(Set.range φ)ᶜ.Infinite`.
3. Example 2.4 (`\label{Exa:NN_0}`, `φ(j) = j + 1`) with `1 < ‖λ‖` (ll. 857–864): `(Set.range
   (· + 1))ᶜ = {0}` is finite, `λ • succShiftCompLittleCLM` satisfies the Frequent Hypercyclicity
   Criterion (hence is frequently hypercyclic, hypercyclic, Devaney chaotic, and topologically
   mixing), yet admits no hypercyclic subspace (`¬ Dynamics.HasHypercyclicSubspace`).
4. Four open problems of Section 4: `ProblemMixChaosFreq`, `ProblemFinitePreimage`,
   `ProblemInfiniteRangeCompl`, and `ProblemHypercyclicSubspace`.

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 4 (`\label{Sec_4:conclusions}`, lines 790–866): Problems `\ref{P:mix_chaos_freq}`,
  `\ref{P:finite_preimage}`, `\ref{P:infinite}`, `\ref{P:subspace}`, Remark (a), kernel
  infinite-dimensionality, and the `1 < |λ|` properties of Example `\ref{Exa:NN_0}`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter LittleLipschitzSpace SimpleGraph Topology
open scoped ZeroAtInfty

section RemarkAAndKernel

/-- Remark (a) after Problem 4.1 (ll. 796–800): for strictly increasing `φ : ℕ → ℕ` with
`0 < φ 0`, if `compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap` is hypercyclic, then it satisfies
the Frequent Hypercyclicity Criterion and is frequently hypercyclic, Devaney chaotic, and
topologically mixing. -/
theorem strictMono_hypercyclic_satisfiesFHC_and_all {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0))
    (hhc : Dynamics.IsHypercyclic (compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap)) :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion
        (compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) ∧
      Dynamics.IsFrequentlyHypercyclic (compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) ∧
      Dynamics.IsDevaneyChaotic ⇑(compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) ∧
      Dynamics.IsTopologicallyMixing ⇑(compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap) := by
  have hFHC := (strictMono_compLittle_hasse_nat_tfae hφ_mono hφ_pos hmap).out 2 1 |>.mp hhc
  exact ⟨hFHC,
    dynamical_properties_of_satisfiesFrequentHypercyclicityCriterion_compLittle φ hmap hFHC⟩

/-- Remark (a) equivalence: for strictly increasing `φ : ℕ → ℕ` with `0 < φ 0`, hypercyclicity,
frequent hypercyclicity, Devaney chaos, and topological mixing coincide for
`compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap`. -/
theorem strictMono_compLittle_hasse_nat_dynamical_tfae {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : 0 < φ 0)
    (hmap : ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (φ v.1) - f (φ (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦ ‖f (φ v) - f (φ (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0)) :
    let T₀ := compLittleCLMOfMapsTo isTree_hasse_nat 0 φ hmap
    List.TFAE
      [Dynamics.IsHypercyclic T₀,
       Dynamics.IsFrequentlyHypercyclic T₀,
       Dynamics.IsDevaneyChaotic ⇑T₀,
       Dynamics.IsTopologicallyMixing ⇑T₀] := by
  intro T₀
  have _ : TopologicalSpace.SeparableSpace (LittleLipschitzSpace isTree_hasse_nat 0) :=
    separableSpace_littleLipschitzSpace isTree_hasse_nat 0
  tfae_have 1 → 2 := fun h ↦
    (strictMono_hypercyclic_satisfiesFHC_and_all hφ_mono hφ_pos hmap h).2.1
  tfae_have 2 → 1 := fun h ↦ h.isHypercyclic
  tfae_have 1 → 3 := fun h ↦
    (strictMono_hypercyclic_satisfiesFHC_and_all hφ_mono hφ_pos hmap h).2.2.1
  tfae_have 3 → 1 := fun h ↦
    Dynamics.IsTopologicallyTransitive.isHypercyclic (Dynamics.isDevaneyChaotic_iff.mp h).1
  tfae_have 1 → 4 := fun h ↦
    (strictMono_hypercyclic_satisfiesFHC_and_all hφ_mono hφ_pos hmap h).2.2.2
  tfae_have 4 → 1 := fun h ↦
    Dynamics.IsTopologicallyTransitive.isHypercyclic
      (Dynamics.IsTopologicallyMixing.isTopologicallyTransitive h)
  tfae_finish

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex `v ∉ Set.range φ` gives a singleton indicator `χ_{\{v\}}` in `ker C_φ`. -/
theorem singletonIndicatorLip_mem_ker_compLittle (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    {v : V} (hv : v ∉ Set.range φ) :
    singletonIndicatorLip hG o v ∈
      LinearMap.ker (compLittleCLMOfMapsTo hG o φ hmap).toLinearMap := by
  rw [LinearMap.mem_ker]
  ext w
  change compLittleCLMOfMapsTo hG o φ hmap (singletonIndicatorLip hG o v) w =
    (0 : LittleLipschitzSpace hG o) w
  rw [compLittleCLMOfMapsTo_apply, singletonIndicatorLip_apply, singletonIndicatorFun_apply,
    LittleLipschitzSpace.zero_apply]
  exact Set.indicator_of_notMem (fun h ↦ hv ⟨w, h⟩) _

/-- The singleton indicators `{χ_{\{v\}} | v ∈ V}` are `ℂ`-linearly independent in
`LittleLipschitzSpace hG o`. -/
theorem linearIndependent_singletonIndicatorLip (hG : G.IsTree) (o : V) :
    LinearIndependent ℂ (singletonIndicatorLip hG o) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum w hw
  have heval := congrArg (fun f : LittleLipschitzSpace hG o ↦ f w) hsum
  rw [LittleLipschitzSpace.sum_apply, LittleLipschitzSpace.zero_apply] at heval
  have hterm : ∀ i ∈ s, i ≠ w →
      (g i • singletonIndicatorLip hG o i) w = 0 := fun i _ hiw ↦ by
    rw [LittleLipschitzSpace.smul_apply, singletonIndicatorLip_apply, singletonIndicatorFun_apply,
      Set.indicator_of_notMem (by simpa using hiw.symm), smul_zero]
  rw [Finset.sum_eq_single w hterm (fun h ↦ absurd hw h), LittleLipschitzSpace.smul_apply,
    singletonIndicatorLip_apply, singletonIndicatorFun_apply,
    Set.indicator_of_mem (Set.mem_singleton w), smul_eq_mul, mul_one] at heval
  exact heval

/-- Section 4 (ll. 847–848): if `(Set.range φ)ᶜ` is infinite, then the kernel of
`compLittleCLMOfMapsTo hG o φ hmap` is not finite-dimensional. -/
theorem not_finiteDimensional_ker_compLittle_of_infinite_compl (hG : G.IsTree) (o : V)
    (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (hinf : (Set.range φ)ᶜ.Infinite) :
    ¬ FiniteDimensional ℂ (LinearMap.ker (compLittleCLMOfMapsTo hG o φ hmap).toLinearMap) := by
  intro hfin
  let K := LinearMap.ker (compLittleCLMOfMapsTo hG o φ hmap).toLinearMap
  let S : Set V := (Set.range φ)ᶜ
  let f : S → K := fun v ↦
    ⟨singletonIndicatorLip hG o v.1, singletonIndicatorLip_mem_ker_compLittle hG o φ hmap v.2⟩
  have hli : LinearIndependent ℂ f := by
    refine LinearIndependent.of_comp K.subtype ?_
    change LinearIndependent ℂ (singletonIndicatorLip hG o ∘ Subtype.val)
    exact (linearIndependent_singletonIndicatorLip hG o).comp Subtype.val Subtype.val_injective
  have : Finite S := hli.finite
  exact hinf (Set.toFinite S)

end RemarkAAndKernel

section SuccShiftDynamics

/-- The composition operator `C_φ` on `LittleLipschitzSpace isTree_hasse_nat 0` for the
successor shift `φ(j) = j + 1` (`Exa:NN_0`). -/
def succShiftCompLittleCLM :
    LittleLipschitzSpace isTree_hasse_nat 0 →L[ℂ] LittleLipschitzSpace isTree_hasse_nat 0 :=
  compLittleCLMOfTreeLipschitz isTree_hasse_nat 0 isTreeLipschitzMap_succ_hasse_nat
    tendsto_vertexLength_succ_hasse_nat

theorem succShiftCompLittleCLM_def :
    succShiftCompLittleCLM =
      compLittleCLMOfTreeLipschitz isTree_hasse_nat 0 isTreeLipschitzMap_succ_hasse_nat
        tendsto_vertexLength_succ_hasse_nat := by
  rfl

@[simp]
theorem succShiftCompLittleCLM_apply (f : LittleLipschitzSpace isTree_hasse_nat 0) (j : ℕ) :
    succShiftCompLittleCLM f j = f (j + 1) :=
  compLittleCLMOfTreeLipschitz_apply isTree_hasse_nat 0 isTreeLipschitzMap_succ_hasse_nat
    tendsto_vertexLength_succ_hasse_nat f j

private lemma succShiftCompLittleCLM_eq_ofMapsTo :
    succShiftCompLittleCLM = compLittleCLMOfMapsTo isTree_hasse_nat 0 (fun j ↦ j + 1)
      (mapsTo_little_of_isTreeLipschitzMap isTree_hasse_nat 0 isTreeLipschitzMap_succ_hasse_nat
        tendsto_vertexLength_succ_hasse_nat) := by
  ext f j
  simp

private def c0SuccShift : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  c0ProjZeroCLM + Dynamics.c0BackwardShift

private lemma c0SuccShift_apply (x : C₀(ℕ, ℂ)) (i : ℕ) :
    c0SuccShift x i = (if i = 0 then x 0 else 0) + x (i + 1) := by
  simp [c0SuccShift]

private lemma equivC0_smul_succShiftCompLittleCLM (lam : ℂ)
    (f : LittleLipschitzSpace isTree_hasse_nat 0) :
    LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0
        ((lam • succShiftCompLittleCLM) f) =
      (lam • c0SuccShift)
        (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0 f) := by
  rw [_root_.smul_apply, map_smul, succShiftCompLittleCLM_eq_ofMapsTo,
    littleLipschitzEquivC0_compLittleCLM, compConjC0_succ_eq_proj_add_backwardShift]
  rfl

/-- Bullet 1 (l. 859): `ℕ \ range(· + 1) = {0}`. -/
theorem compl_range_succ_eq_singleton_zero :
    (Set.range (fun j : ℕ ↦ j + 1))ᶜ = ({0} : Set ℕ) := by
  ext k
  cases k <;> simp

/-- Bullet 1 (l. 859): `ℕ \ range(· + 1)` is finite. -/
theorem finite_compl_range_succ : (Set.range (fun j : ℕ ↦ j + 1))ᶜ.Finite :=
  compl_range_succ_eq_singleton_zero ▸ Set.finite_singleton 0

private lemma projAddBackwardShift_pow_apply_succ (n : ℕ) (x : C₀(ℕ, ℂ)) (i : ℕ) :
    ((c0SuccShift ^ n) x) (i + 1) = x (n + i + 1) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, c0SuccShift_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.add_one_ne_zero i)), zero_add, ih (i + 1)]
    congr 1
    omega

private lemma projAddBackwardShift_pow_apply_zero (n : ℕ) (x : C₀(ℕ, ℂ)) :
    ((c0SuccShift ^ n) x) 0 = ∑ k ∈ Finset.range (n + 1), x k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, c0SuccShift_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ih, projAddBackwardShift_pow_apply_succ n x 0]
    nth_rw 2 [Finset.sum_range_succ]

private lemma smul_projAddBackwardShift_pow_apply_pos (lam : ℂ) (n : ℕ) (x : C₀(ℕ, ℂ))
    {r : ℕ} (hr : 1 ≤ r) :
    (((lam • c0SuccShift) ^ n) x) r = lam ^ n * x (n + r) := by
  rw [smul_pow, _root_.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← Nat.sub_add_cancel hr, projAddBackwardShift_pow_apply_succ,
    show n + (r - 1) + 1 = n + (r - 1 + 1) by omega]

/-- Bullet 2 (l. 861): for `1 < ‖lam‖`, `lam • succShiftCompLittleCLM` satisfies the Frequent
Hypercyclicity Criterion. -/
theorem satisfiesFHC_smul_succShiftCompLittleCLM {lam : ℂ} (hlam : 1 < ‖lam‖) :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion (lam • succShiftCompLittleCLM) := by
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hlam)
  let e :=
    (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0).toContinuousLinearEquiv
  let T := lam • c0SuccShift
  rw [Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_of_conjugate (e := e) (S := T)
    (equivC0_smul_succShiftCompLittleCLM lam)]
  let X₀ : Set C₀(ℕ, ℂ) := (sigma00Submodule isTree_hasse_nat 0 : Set C₀(ℕ, ℂ))
  let R : C₀(ℕ, ℂ) → C₀(ℕ, ℂ) := fun x ↦ lam⁻¹ • ZeroAtInftyContinuousMap.cons 0 x
  have hmaps : Set.MapsTo R X₀ X₀ := fun x hx ↦ by
    have hx' := (mem_sigma00Submodule_hasse_nat_iff_tsum x).mp hx
    have hx_fin := (mem_c00Submodule_iff x).mp hx'.1
    have hR_fin : (Function.support (R x)).Finite := by
      refine (hx_fin.image (· + 1)).subset fun k hk ↦ ?_
      rcases k with _ | k
      · exact False.elim (hk (by simp [R]))
      · refine ⟨k, fun hxk ↦ hk ?_, rfl⟩
        simp [R, hxk]
    have hR_c00 : R x ∈ c00Submodule ℕ := (mem_c00Submodule_iff (R x)).mpr hR_fin
    rw [SetLike.mem_coe, mem_sigma00Submodule_hasse_nat_iff_tsum]
    refine ⟨hR_c00, ?_⟩
    have hsum_R : Summable (R x : ℕ → ℂ) := summable_of_mem_c00Submodule hR_c00
    rw [hsum_R.tsum_eq_zero_add]
    have h0 : R x 0 = 0 := by simp [R]
    have hshift : (fun k : ℕ ↦ R x (k + 1)) = fun k : ℕ ↦ lam⁻¹ * x k := funext fun k ↦ by
      simp [R]
    rw [h0, zero_add, hshift, tsum_mul_left, hx'.2, mul_zero]
  have hnorm_R : ∀ (n : ℕ) (x : C₀(ℕ, ℂ)), ‖R^[n] x‖ = (‖lam‖⁻¹) ^ n * ‖x‖ := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', norm_smul, norm_inv, ZeroAtInftyContinuousMap.norm_cons,
        norm_zero, max_eq_right (norm_nonneg _), ih x, pow_succ', mul_assoc]
  refine Dynamics.satisfiesFrequentHypercyclicityCriterion_of_mapsTo hmaps
    (dense_sigma00Submodule isTree_hasse_nat 0) ?_ ?_ ?_
  · intro x hx
    have hx' := (mem_sigma00Submodule_hasse_nat_iff x).mp hx
    have hbdd := (mem_c00Submodule_iff_bddAbove isTree_hasse_nat 0 x).mp hx'.1
    let N : ℕ := suppHeight (hasse ℕ) 0 x
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
    have hn_ge : N ≤ n := by
      rw [Finset.mem_range, not_lt] at hn
      exact hn
    have hT0n : (c0SuccShift ^ n) x = 0 := by
      ext j
      rw [FunLike.coe_zero, Pi.zero_apply]
      rcases j with _ | j
      · rw [projAddBackwardShift_pow_apply_zero]
        have hsplit := Finset.sum_Ico_consecutive (fun k ↦ x k)
          (Nat.zero_le (N + 1)) (Nat.succ_le_succ hn_ge)
        rw [Nat.Ico_zero_eq_range, hx'.2, zero_add, Nat.Ico_zero_eq_range,
          Nat.succ_eq_add_one] at hsplit
        rw [← hsplit]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          exact eq_zero_of_suppHeight_lt hbdd (by rw [vertexLength_hasse_nat]; omega)
      · rw [projAddBackwardShift_pow_apply_succ]
        exact eq_zero_of_suppHeight_lt hbdd (by rw [vertexLength_hasse_nat]; omega)
    rw [show (T ^ n) x = lam ^ n • (c0SuccShift ^ n) x by rw [smul_pow]; rfl, hT0n, smul_zero]
  · intro x _
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hlam)).mul_right ‖x‖)
      fun n ↦ (hnorm_R n x).le
  · intro x _
    ext j
    rcases j with _ | j
    · simp only [T, R, _root_.smul_apply, c0SuccShift_apply, ite_true,
        ZeroAtInftyContinuousMap.cons_apply_zero, ZeroAtInftyContinuousMap.cons_apply_succ,
        smul_eq_mul, mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
    · simp only [T, R, _root_.smul_apply, c0SuccShift_apply, Nat.add_one_ne_zero j, ite_false,
        ZeroAtInftyContinuousMap.cons_apply_succ, smul_eq_mul, zero_add, ← mul_assoc,
        mul_inv_cancel₀ hlam_ne, one_mul]

/-- Bullet 2 (l. 861): for `1 < ‖lam‖`, `lam • succShiftCompLittleCLM` is frequently hypercyclic,
hypercyclic, Devaney chaotic, and topologically mixing. -/
theorem dynamical_properties_smul_succShiftCompLittleCLM {lam : ℂ} (hlam : 1 < ‖lam‖) :
    Dynamics.IsFrequentlyHypercyclic (lam • succShiftCompLittleCLM) ∧
      Dynamics.IsHypercyclic (lam • succShiftCompLittleCLM) ∧
      Dynamics.IsDevaneyChaotic ⇑(lam • succShiftCompLittleCLM) ∧
      Dynamics.IsTopologicallyMixing ⇑(lam • succShiftCompLittleCLM) := by
  have _ : TopologicalSpace.SeparableSpace (LittleLipschitzSpace isTree_hasse_nat 0) :=
    separableSpace_littleLipschitzSpace isTree_hasse_nat 0
  have hFHC := satisfiesFHC_smul_succShiftCompLittleCLM hlam
  exact ⟨hFHC.isFrequentlyHypercyclic, hFHC.isHypercyclic, hFHC.isDevaneyChaotic,
    hFHC.isTopologicallyMixing⟩

private lemma exists_sliding_hump_step {lam : ℂ} (hlam : 1 < ‖lam‖)
    (M : Submodule ℂ C₀(ℕ, ℂ)) (hinf : ¬ FiniteDimensional ℂ M)
    (m lb : ℕ) (s : C₀(ℕ, ℂ)) :
    let eps : ℕ → ℝ := fun j ↦ (4 : ℝ) * (1 / 4 : ℝ) ^ j
    ∃ p : ℕ × ℕ × C₀(ℕ, ℂ),
      lb ≤ p.1 ∧
      (m + 1 : ℝ) ≤ ‖lam‖ ^ p.1 * (eps (m + 1) / 2) ∧
      p.1 ≤ p.2.1 ∧
      p.2.2 ∈ M ∧
      ‖p.2.2‖ = eps m ∧
      (∀ j < p.1, p.2.2 j = 0) ∧
      eps m ≤ ‖s p.2.1 + p.2.2 p.2.1‖ := by
  intro eps
  have heps_pos : ∀ j : ℕ, 0 < eps j := fun j ↦ by
    dsimp only [eps]
    positivity
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const (half_pos (heps_pos (m + 1))))
    (m + 1 : ℝ))
  let R : ℕ := max lb R₀
  have hR_lb : lb ≤ R := le_max_left lb R₀
  have hR_growth : (m + 1 : ℝ) ≤ ‖lam‖ ^ R * (eps (m + 1) / 2) := hR₀ R (le_max_right lb R₀)
  let res : M →ₗ[ℂ] (Fin R → ℂ) :=
    { toFun := fun v j ↦ v.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hnot_inj : ¬ Function.Injective res := fun hinj ↦
    hinf (Module.Finite.of_injective res hinj)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v₁, v₂, hres, hv_ne⟩ := hnot_inj
  let w : C₀(ℕ, ℂ) := v₁.1 - v₂.1
  have hwM : w ∈ M := M.sub_mem v₁.2 v₂.2
  have hw0 : w ≠ 0 := fun h ↦ hv_ne (Subtype.ext (sub_eq_zero.mp h))
  have hw_zero : ∀ j < R, w j = 0 := fun j hj ↦ by
    have := congrFun hres ⟨j, hj⟩
    dsimp only [res, LinearMap.coe_mk, AddHom.coe_mk] at this
    exact sub_eq_zero.mpr this
  obtain ⟨k, hk_norm⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm w
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwk_ne : w k ≠ 0 := norm_pos_iff.mp (hk_norm.symm ▸ hw_pos)
  have hRk : R ≤ k := by
    by_contra hlt
    exact hwk_ne (hw_zero k (Nat.lt_of_not_le hlt))
  let c : ℂ := if s k = 0 then ((eps m / ‖w‖ : ℝ) : ℂ) else
    ((eps m : ℝ) : ℂ) * (s k / ((‖s k‖ : ℝ) : ℂ)) / w k
  have hc_norm : ‖c‖ = eps m / ‖w‖ := by
    by_cases hsk : s k = 0
    · simp only [c, hsk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (div_pos (heps_pos m) hw_pos)
    · have hsk_norm_ne : ‖s k‖ ≠ 0 := norm_ne_zero_iff.mpr hsk
      simp only [c, hsk, ↓reduceIte, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (heps_pos m), abs_of_pos (norm_pos_iff.mpr hsk), div_self hsk_norm_ne, mul_one,
        hk_norm]
  let u : C₀(ℕ, ℂ) := c • w
  have huM : u ∈ M := M.smul_mem c hwM
  have hu_norm : ‖u‖ = eps m := by
    rw [norm_smul, hc_norm, div_mul_cancel₀ _ hw_pos.ne']
  have hu_zero : ∀ j < R, u j = 0 := fun j hj ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, hw_zero j hj, smul_zero]
  have hu_align : eps m ≤ ‖s k + u k‖ := by
    by_cases hsk : s k = 0
    · rw [hsk, zero_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
        hc_norm, hk_norm, div_mul_cancel₀ _ hw_pos.ne']
    · have hsk_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hsk
      have huk : u k = ((eps m / ‖s k‖ : ℝ) : ℂ) * s k := by
        dsimp only [u, c]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsk), FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, div_mul_cancel₀ _ hwk_ne]
        push_cast
        ring
      have hsum : s k + u k = ((1 + eps m / ‖s k‖ : ℝ) : ℂ) * s k := by
        rw [huk]
        push_cast
        ring
      rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hsk_pos.ne']
      linarith [norm_nonneg (s k)]
  exact ⟨(R, k, u), hR_lb, hR_growth, hRk, huM, hu_norm, hu_zero, hu_align⟩

/-- Bullet 3 (l. 863): for `1 < ‖lam‖`, `lam • succShiftCompLittleCLM` does not admit a
hypercyclic subspace on `LittleLipschitzSpace isTree_hasse_nat 0`. -/
theorem not_hasHypercyclicSubspace_smul_succShiftCompLittleCLM {lam : ℂ} (hlam : 1 < ‖lam‖) :
    ¬ Dynamics.HasHypercyclicSubspace (lam • succShiftCompLittleCLM) := by
  let e :=
    (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0).toContinuousLinearEquiv
  let T := lam • c0SuccShift
  rw [Dynamics.hasHypercyclicSubspace_iff_of_conjugate (e := e) (S := T)
    (equivC0_smul_succShiftCompLittleCLM lam), Dynamics.hasHypercyclicSubspace_iff]
  simp_rw [Dynamics.isHypercyclicSubspace_iff]
  rintro ⟨M, hM_closed, hM_inf, hM_vec⟩
  let eps : ℕ → ℝ := fun m ↦ (4 : ℝ) * (1 / 4 : ℝ) ^ m
  let step : ℕ → ℕ → C₀(ℕ, ℂ) → ℕ × ℕ × C₀(ℕ, ℂ) := fun m lb s ↦
    Classical.choose (exists_sliding_hump_step hlam M hM_inf m lb s)
  let acc : ℕ → ℕ × C₀(ℕ, ℂ) := Nat.rec (0, 0) fun m a ↦
    let p := step m a.1 a.2
    (p.2.1 + 1, a.2 + p.2.2)
  let R : ℕ → ℕ := fun m ↦ (step m (acc m).1 (acc m).2).1
  let k : ℕ → ℕ := fun m ↦ (step m (acc m).1 (acc m).2).2.1
  let u : ℕ → C₀(ℕ, ℂ) := fun m ↦ (step m (acc m).1 (acc m).2).2.2
  have hspec : ∀ m : ℕ,
      (acc m).1 ≤ R m ∧
      (m + 1 : ℝ) ≤ ‖lam‖ ^ R m * (eps (m + 1) / 2) ∧
      R m ≤ k m ∧
      u m ∈ M ∧
      ‖u m‖ = eps m ∧
      (∀ j < R m, u m j = 0) ∧
      eps m ≤ ‖(acc m).2 (k m) + u m (k m)‖ := fun m ↦
    Classical.choose_spec (exists_sliding_hump_step hlam M hM_inf m (acc m).1 (acc m).2)
  have hacc_fst : ∀ m : ℕ, (acc (m + 1)).1 = k m + 1 := fun _ ↦ rfl
  have hacc_snd : ∀ m : ℕ, (acc m).2 = ∑ j ∈ Finset.range m, u j := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, ← ih]
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun m ↦ by
    have h1 : k m + 1 ≤ R (m + 1) := by simpa [hacc_fst] using (hspec (m + 1)).1
    have h2 : R (m + 1) ≤ k (m + 1) := (hspec (m + 1)).2.2.1
    omega
  have hk_ge_id : ∀ m : ℕ, m ≤ k m := hk_strict.id_le
  have hsum_norm : Summable fun m : ℕ ↦ ‖u m‖ := by
    have hgeom : Summable eps :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 4
    exact hgeom.congr fun m ↦ (hspec m).2.2.2.2.1.symm
  have hsum : Summable u := hsum_norm.of_norm
  let x : C₀(ℕ, ℂ) := ∑' m : ℕ, u m
  have hxM : x ∈ M := hM_closed.mem_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N ↦ Submodule.sum_mem M fun m _ ↦ (hspec m).2.2.2.1)
  have hu_tail_zero : ∀ m j : ℕ, m < j → u j (k m) = 0 := fun m j hmj ↦ by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hkm : k m ≤ k j' := hk_strict.monotone (by omega)
    have hlt : k m < R (j' + 1) := by
      have h1 : k j' + 1 ≤ R (j' + 1) := by simpa [hacc_fst] using (hspec (j' + 1)).1
      omega
    exact (hspec (j' + 1)).2.2.2.2.2.1 (k m) hlt
  have hx_km_ge : ∀ m : ℕ, eps m ≤ ‖x (k m)‖ := fun m ↦ by
    let ev : C₀(ℕ, ℂ) →L[ℂ] ℂ := ZeroAtInftyContinuousMap.evalCLM ℂ (k m)
    have hx_eval : x (k m) = ∑' j : ℕ, u j (k m) := by
      simpa only [ev, ZeroAtInftyContinuousMap.evalCLM_apply] using ev.map_tsum hsum
    rw [hx_eval, tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      exact hu_tail_zero m j hj]
    rw [Finset.sum_range_succ, show (∑ j ∈ Finset.range m, u j (k m)) = (acc m).2 (k m) by
      rw [hacc_snd m, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]]
    exact (hspec m).2.2.2.2.2.2
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h4 : (4 : ℝ) ≤ ‖x (k 0)‖ := by simpa [eps] using hx_km_ge 0
    rw [hx0, FunLike.coe_zero, Pi.zero_apply, norm_zero] at h4
    linarith
  have hT_pow_ge : ∀ n : ℕ, 1 ≤ ‖(T ^ n) x‖ := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [pow_zero, one_apply_eq_self]
      have h4 : (4 : ℝ) ≤ ‖x (k 0)‖ := by simpa [eps] using hx_km_ge 0
      exact le_trans (by norm_num) (h4.trans (ZeroAtInftyContinuousMap.norm_coe_le_norm x (k 0)))
    · by_cases hnk0 : n < k 0
      · have hpos : 1 ≤ k 0 - n := by omega
        have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm ((T ^ n) x) (k 0 - n)
        rw [smul_projAddBackwardShift_pow_apply_pos lam n x hpos,
          Nat.add_sub_cancel' hnk0.le, norm_mul, norm_pow] at hle
        have hlamn : 1 ≤ ‖lam‖ ^ n := one_le_pow₀ hlam.le
        have h4 : (4 : ℝ) ≤ ‖x (k 0)‖ := by simpa [eps] using hx_km_ge 0
        have h4le : 4 ≤ ‖lam‖ ^ n * ‖x (k 0)‖ := by nlinarith
        linarith
      · have hk0_le : k 0 ≤ n := Nat.le_of_not_lt hnk0
        have hex : ∃ j : ℕ, n < k j := ⟨n + 1, by have := hk_ge_id (n + 1); omega⟩
        let m₀ := Nat.find hex
        have hm₀_pos : 0 < m₀ := by
          by_contra h0
          have hm₀0 : m₀ = 0 := by omega
          have hspec0 : n < k 0 := hm₀0 ▸ Nat.find_spec hex
          omega
        let m := m₀ - 1
        have hkm_le : k m ≤ n := Nat.le_of_not_lt (Nat.find_min hex (by omega))
        have hlt_km1 : n < k (m + 1) := by
          simpa [m, Nat.sub_add_cancel hm₀_pos] using Nat.find_spec hex
        have hpos : 1 ≤ k (m + 1) - n := by omega
        have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm ((T ^ n) x) (k (m + 1) - n)
        rw [smul_projAddBackwardShift_pow_apply_pos lam n x hpos,
          Nat.add_sub_cancel' hlt_km1.le, norm_mul, norm_pow] at hle
        have hR_le_n : R m ≤ n := (hspec m).2.2.1.trans hkm_le
        have hpow_le : ‖lam‖ ^ R m ≤ ‖lam‖ ^ n :=
          pow_right_mono₀ hlam.le hR_le_n
        have hhalf_le : eps (m + 1) / 2 ≤ ‖x (k (m + 1))‖ :=
          (half_le_self (by dsimp only [eps]; positivity)).trans (hx_km_ge (m + 1))
        have hprod : (m + 1 : ℝ) ≤ ‖lam‖ ^ n * ‖x (k (m + 1))‖ :=
          (hspec m).2.1.trans (mul_le_mul hpow_le hhalf_le (by dsimp only [eps]; positivity)
            (pow_nonneg (norm_nonneg lam) n))
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
  have hhc := hM_vec x hxM hx_ne
  rw [Dynamics.isHypercyclicVector_iff] at hhc
  obtain ⟨_, hmem, n, rfl⟩ := hhc.inter_open_nonempty (Metric.ball (0 : C₀(ℕ, ℂ)) 1)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
  rw [Metric.mem_ball, dist_zero_right] at hmem
  linarith [hT_pow_ge n]

end SuccShiftDynamics

section OpenProblems

/-- Problem 4.1 (`\label{P:mix_chaos_freq}`, ll. 790–792): whether some composition operator or
complex multiple `λ C_φ` on `LittleLipschitzSpace hG o` of a locally finite paper-rooted tree
distinguishes topological mixing, Devaney chaos, and frequent hypercyclicity. -/
def ProblemMixChaosFreq : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (hG : G.IsTree) (o : V)
    (_ : IsPaperRootedTree G hG o) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o,
      BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
        ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (lam : ℂ),
    let T := lam • compLittleCLMOfMapsTo hG o φ hmap
    (Dynamics.IsTopologicallyMixing ⇑T ∧ ¬ Dynamics.IsDevaneyChaotic ⇑T) ∨
      (Dynamics.IsDevaneyChaotic ⇑T ∧ ¬ Dynamics.IsTopologicallyMixing ⇑T) ∨
      (Dynamics.IsTopologicallyMixing ⇑T ∧ ¬ Dynamics.IsFrequentlyHypercyclic T) ∨
      (Dynamics.IsFrequentlyHypercyclic T ∧ ¬ Dynamics.IsTopologicallyMixing ⇑T) ∨
      (Dynamics.IsDevaneyChaotic ⇑T ∧ ¬ Dynamics.IsFrequentlyHypercyclic T) ∨
      (Dynamics.IsFrequentlyHypercyclic T ∧ ¬ Dynamics.IsDevaneyChaotic ⇑T)

/-- Logical characterization for `ProblemMixChaosFreq`. -/
@[simp, grind =]
theorem problemMixChaosFreq_iff :
    ProblemMixChaosFreq ↔
      ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (hG : G.IsTree) (o : V)
        (_ : IsPaperRootedTree G hG o) (φ : V → V)
        (hmap : ∀ f : LittleLipschitzSpace hG o,
          BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
            ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
          Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
            (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
        (lam : ℂ),
        let T := lam • compLittleCLMOfMapsTo hG o φ hmap
        (Dynamics.IsTopologicallyMixing ⇑T ∧ ¬ Dynamics.IsDevaneyChaotic ⇑T) ∨
          (Dynamics.IsDevaneyChaotic ⇑T ∧ ¬ Dynamics.IsTopologicallyMixing ⇑T) ∨
          (Dynamics.IsTopologicallyMixing ⇑T ∧ ¬ Dynamics.IsFrequentlyHypercyclic T) ∨
          (Dynamics.IsFrequentlyHypercyclic T ∧ ¬ Dynamics.IsTopologicallyMixing ⇑T) ∨
          (Dynamics.IsDevaneyChaotic ⇑T ∧ ¬ Dynamics.IsFrequentlyHypercyclic T) ∨
          (Dynamics.IsFrequentlyHypercyclic T ∧ ¬ Dynamics.IsDevaneyChaotic ⇑T) :=
  Iff.rfl

/-- Definitional unfolding for `ProblemMixChaosFreq`. -/
theorem problemMixChaosFreq_def :
    ProblemMixChaosFreq =
      (∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (hG : G.IsTree) (o : V)
        (_ : IsPaperRootedTree G hG o) (φ : V → V)
        (hmap : ∀ f : LittleLipschitzSpace hG o,
          BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
            ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
          Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
            (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
        (lam : ℂ),
        let T := lam • compLittleCLMOfMapsTo hG o φ hmap
        (Dynamics.IsTopologicallyMixing ⇑T ∧ ¬ Dynamics.IsDevaneyChaotic ⇑T) ∨
          (Dynamics.IsDevaneyChaotic ⇑T ∧ ¬ Dynamics.IsTopologicallyMixing ⇑T) ∨
          (Dynamics.IsTopologicallyMixing ⇑T ∧ ¬ Dynamics.IsFrequentlyHypercyclic T) ∨
          (Dynamics.IsFrequentlyHypercyclic T ∧ ¬ Dynamics.IsTopologicallyMixing ⇑T) ∨
          (Dynamics.IsDevaneyChaotic ⇑T ∧ ¬ Dynamics.IsFrequentlyHypercyclic T) ∨
          (Dynamics.IsFrequentlyHypercyclic T ∧ ¬ Dynamics.IsDevaneyChaotic ⇑T)) :=
  propext problemMixChaosFreq_iff

/-- Problem 4.2 (`\label{P:finite_preimage}`, ll. 813–815): if `λ C_φ` is hypercyclic on
`LittleLipschitzSpace hG o` for some `1 ≤ ‖λ‖`, must `{n : ℕ | 0 < n ∧ (φ^[n] ⁻¹' {v}).Nonempty}`
be finite for every `v : V`? -/
def ProblemFinitePreimage : Prop :=
  ∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
    IsPaperRootedTree G hG o →
    ∀ (φ : V → V)
      (hmap : ∀ f : LittleLipschitzSpace hG o,
        BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
          ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
        Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
          (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
      (lam : ℂ),
      1 ≤ ‖lam‖ →
      Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
      ∀ v : V, {n : ℕ | 0 < n ∧ (φ^[n] ⁻¹' {v}).Nonempty}.Finite

/-- Logical characterization for `ProblemFinitePreimage`. -/
@[simp, grind =]
theorem problemFinitePreimage_iff :
    ProblemFinitePreimage ↔
      ∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
        IsPaperRootedTree G hG o →
        ∀ (φ : V → V)
          (hmap : ∀ f : LittleLipschitzSpace hG o,
            BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
              ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
            Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
              (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
          (lam : ℂ),
          1 ≤ ‖lam‖ →
          Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
          ∀ v : V, {n : ℕ | 0 < n ∧ (φ^[n] ⁻¹' {v}).Nonempty}.Finite :=
  Iff.rfl

/-- Definitional unfolding for `ProblemFinitePreimage`. -/
theorem problemFinitePreimage_def :
    ProblemFinitePreimage =
      (∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
        IsPaperRootedTree G hG o →
        ∀ (φ : V → V)
          (hmap : ∀ f : LittleLipschitzSpace hG o,
            BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
              ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
            Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
              (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
          (lam : ℂ),
          1 ≤ ‖lam‖ →
          Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
          ∀ v : V, {n : ℕ | 0 < n ∧ (φ^[n] ⁻¹' {v}).Nonempty}.Finite) :=
  propext problemFinitePreimage_iff

/-- Problem 4.3 (`\label{P:infinite}`, ll. 849–851): if `λ C_φ` is hypercyclic on
`LittleLipschitzSpace hG o` for some `‖λ‖ ≤ 1`, must `(Set.range φ)ᶜ` be infinite? -/
def ProblemInfiniteRangeCompl : Prop :=
  ∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
    IsPaperRootedTree G hG o →
    ∀ (φ : V → V)
      (hmap : ∀ f : LittleLipschitzSpace hG o,
        BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
          ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
        Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
          (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
      (lam : ℂ),
      ‖lam‖ ≤ 1 →
      Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
      (Set.range φ)ᶜ.Infinite

/-- Logical characterization for `ProblemInfiniteRangeCompl`. -/
@[simp, grind =]
theorem problemInfiniteRangeCompl_iff :
    ProblemInfiniteRangeCompl ↔
      ∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
        IsPaperRootedTree G hG o →
        ∀ (φ : V → V)
          (hmap : ∀ f : LittleLipschitzSpace hG o,
            BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
              ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
            Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
              (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
          (lam : ℂ),
          ‖lam‖ ≤ 1 →
          Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
          (Set.range φ)ᶜ.Infinite :=
  Iff.rfl

/-- Definitional unfolding for `ProblemInfiniteRangeCompl`. -/
theorem problemInfiniteRangeCompl_def :
    ProblemInfiniteRangeCompl =
      (∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
        IsPaperRootedTree G hG o →
        ∀ (φ : V → V)
          (hmap : ∀ f : LittleLipschitzSpace hG o,
            BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
              ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
            Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
              (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
          (lam : ℂ),
          ‖lam‖ ≤ 1 →
          Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
          (Set.range φ)ᶜ.Infinite) :=
  propext problemInfiniteRangeCompl_iff

/-- Problem 4.4 (`\label{P:subspace}`, ll. 853–855): if `λ C_φ` is hypercyclic on
`LittleLipschitzSpace hG o` for some `‖λ‖ ≤ 1`, must `λ C_φ` admit a hypercyclic subspace? -/
def ProblemHypercyclicSubspace : Prop :=
  ∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
    IsPaperRootedTree G hG o →
    ∀ (φ : V → V)
      (hmap : ∀ f : LittleLipschitzSpace hG o,
        BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
          ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
        Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
          (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
      (lam : ℂ),
      ‖lam‖ ≤ 1 →
      Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
      Dynamics.HasHypercyclicSubspace (lam • compLittleCLMOfMapsTo hG o φ hmap)

/-- Logical characterization for `ProblemHypercyclicSubspace`. -/
@[simp, grind =]
theorem problemHypercyclicSubspace_iff :
    ProblemHypercyclicSubspace ↔
      ∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
        IsPaperRootedTree G hG o →
        ∀ (φ : V → V)
          (hmap : ∀ f : LittleLipschitzSpace hG o,
            BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
              ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
            Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
              (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
          (lam : ℂ),
          ‖lam‖ ≤ 1 →
          Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
          Dynamics.HasHypercyclicSubspace (lam • compLittleCLMOfMapsTo hG o φ hmap) :=
  Iff.rfl

/-- Definitional unfolding for `ProblemHypercyclicSubspace`. -/
theorem problemHypercyclicSubspace_def :
    ProblemHypercyclicSubspace =
      (∀ (V : Type) {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (o : V),
        IsPaperRootedTree G hG o →
        ∀ (φ : V → V)
          (hmap : ∀ f : LittleLipschitzSpace hG o,
            BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
              ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
            Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
              (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
          (lam : ℂ),
          ‖lam‖ ≤ 1 →
          Dynamics.IsHypercyclic (lam • compLittleCLMOfMapsTo hG o φ hmap) →
          Dynamics.HasHypercyclicSubspace (lam • compLittleCLMOfMapsTo hG o φ hmap)) :=
  propext problemHypercyclicSubspace_iff

end OpenProblems

end Papers.arxiv_2505_02397
