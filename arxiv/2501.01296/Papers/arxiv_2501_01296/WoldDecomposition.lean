module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Shailesh Trivedi, "Wold-type
   decomposition for left-invertible weighted shifts on a rootless directed tree",
   arXiv:2501.01296, https://arxiv.org/abs/2501.01296, DOI:
   https://doi.org/10.4064/sm250201-5-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01296.Defs
public import Papers.arxiv_2501_01296.TreeGraph
public import Papers.arxiv_2501_01296.WeightedShift
public import Papers.arxiv_2501_01296.OperatorBasics
public import Papers.arxiv_2501_01296.HyperRange
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Wold-Type Decomposition for Left-Invertible Weighted Shifts on Rootless Directed Trees

This module proves the main characterization of Wold-type decompositions for left-invertible
weighted shifts on rootless directed trees, together with the balanced-shift reducing criterion,
orthogonality of shifted wandering subspaces, and the isometry corollary for norm-increasing
$m$-concave shifts with a finite generation. All results are proved under standard Lean axioms.

## Main declarations

* Adjoint computations on annulus vectors and hyper-range spanning vectors:
  `adjoint_computational_apply`, `adjoint_computational_hasSum`,
  `adjoint_hyperRangeVec_apply_of_mem_annulus`,
  `adjoint_hyperRangeVec_apply_of_not_mem_generation`.
* Balanced weighted shifts and wandering subspaces:
  `IsBalanced.norm_pow_basisVec_eq`, `IsBalanced.isOrtho_map_pow_ker_adjoint`,
  `IsBalanced.map_pow_ker_adjoint_eq_range_inf_orth`,
  `IsBalanced.iSup_map_pow_ker_adjoint_eq_orth_range`.
* Reducing hyper-range and orthogonal Wold decomposition for balanced shifts:
  `isReducing_hyperrange_iff_isBalanced`, `wold_decomposition_of_isBalanced`.
* Main Wold-type decomposition theorem and restriction-isometry equivalences:
  `isometry_restrict_hyperrange_iff_forall_bilateralPath`,
  `isometry_restrict_hyperrange_iff_forall_vertex`,
  `theorem_wold_type_decomposition`, `theorem_wold_type_decomposition_exists_path`.
* Norm-increasing $m$-concave weighted shifts with a finite generation:
  `isometry_of_isNormIncreasing_isMConcave_of_finite_generation`.

## Source correspondence

Corresponds to Theorem 1.3 (`Wold-type-thm`) and Section 4 (`Proof of Theorem 1.3`: Theorem 4.1,
Lemma 4.2, Lemma 4.4, and Corollary 4.5) of Sameer Chavan and Shailesh Trivedi, *Wold-type
decomposition for left-invertible weighted shifts on a rootless directed tree*, `arXiv:2501.01296`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2501_01296

/-! ### Private helpers -/

section Helpers

variable {V : Type*}

private theorem l2_inner_eq_tsum (f g : L2 V) :
    ⟪f, g⟫_ℂ = ∑' v : V, starRingEnd ℂ ((f : V → ℂ) v) * (g : V → ℂ) v := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun v ↦ ?_
  simp [mul_comm]

private theorem l2_summable_inner (f g : L2 V) :
    Summable (fun v : V ↦ starRingEnd ℂ ((f : V → ℂ) v) * (g : V → ℂ) v) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) f g).summable
  refine h.congr fun v ↦ ?_
  simp [mul_comm]

private theorem l2_hasSum_basisVec_of_support_subset {f : L2 V} {A : Set V}
    (hsupp : Function.support (fun v : V ↦ (f : V → ℂ) v) ⊆ A) :
    HasSum (fun w : A ↦ (f : V → ℂ) w.1 • basisVec w.1) f := by
  classical
  have hfull : HasSum (fun w : V ↦ (f : V → ℂ) w • basisVec w) f := by
    have h := lp.hasSum_single (p := 2) (by norm_num) f
    refine h.congr_fun fun w ↦ ?_
    ext u
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, basisVec_apply,
      Pi.single_apply]
    split_ifs <;> simp
  have hsupp' : Function.support (fun w : V ↦ (f : V → ℂ) w • basisVec w) ⊆ A := by
    intro w hw
    apply hsupp
    intro h0
    apply hw
    have h0' : (f : V → ℂ) w = 0 := h0
    dsimp only
    rw [h0', zero_smul]
  exact (hasSum_subtype_iff_of_support_subset hsupp').mpr hfull

private def sigmaChiEquiv (T : RootlessDirectedTree V) :
    (Σ u : V, T.chi u) ≃ V where
  toFun p := p.2.1
  invFun v := ⟨T.par v, ⟨v, T.mem_chi_iff.mpr rfl⟩⟩
  left_inv p := by
    rcases p with ⟨u, ⟨v, hv⟩⟩
    have h : T.par v = u := T.mem_chi_iff.mp hv
    subst h
    rfl
  right_inv _ := rfl

private theorem par_bilateralPath_pred (T : RootlessDirectedTree V) {v : ℤ → V}
    (hv : T.IsBilateralPath v) (m : ℤ) :
    T.par (v m) = v (m - 1) := by
  have h := (T.isBilateralPath_iff.mp hv) (m - 1)
  rwa [sub_add_cancel] at h

private theorem parIter_eq_of_mem_annulus (T : RootlessDirectedTree V) {w u : V} {n : ℕ}
    (hu : u ∈ T.annulus w n) : T.parIter n u = T.parIter n w := by
  cases n with
  | zero =>
    rw [T.annulus_zero, Set.mem_singleton_iff] at hu
    simp [hu]
  | succ n =>
    rw [T.annulus_succ] at hu
    exact T.mem_chiIter_iff.mp hu.1

private theorem weightProd_ratio_eq_of_parIter_eq (T : RootlessDirectedTree V) {lam : V → ℝ}
    (hpos : ∀ u : V, 0 < lam u) {u x : V} {j n : ℕ} (hjn : j ≤ n)
    (hpar : T.parIter j u = T.parIter j x) :
    weightProd T lam n u / weightProd T lam n x =
      weightProd T lam j u / weightProd T lam j x := by
  have hn : n = j + (n - j) := by omega
  rw [hn, weightProd_add, weightProd_add, hpar]
  have hne : weightProd T lam (n - j) (T.parIter j x) ≠ 0 :=
    ne_of_gt (weightProd_pos hpos (n - j) (T.parIter j x))
  exact mul_div_mul_right _ _ hne

private theorem hyperRangeVec_apply_of_parIter_eq (T : RootlessDirectedTree V) {lam : V → ℝ}
    (hpos : ∀ u : V, 0 < lam u) {v : ℤ → V} {m : ℤ} (hfin : alpha T lam (v m) < ⊤)
    {N : ℕ} {u : V} (hpar : T.parIter N u = T.parIter N (v m)) :
    (hyperRangeVec T lam v m : V → ℂ) u =
      (weightProd T lam N u / weightProd T lam N (v m) : ℂ) := by
  have hmem : u ∈ T.chiIter N (T.parIter N (v m)) := T.mem_chiIter_iff.mpr hpar
  rw [T.chiIter_parIter_eq_biUnion_annulus (v m) N, Set.mem_iUnion] at hmem
  rcases hmem with ⟨i, hi⟩
  rw [Set.mem_iUnion] at hi
  rcases hi with ⟨hiN, hui⟩
  rw [hyperRangeVec_apply_of_mem_annulus hfin hui]
  have hpari : T.parIter i u = T.parIter i (v m) := parIter_eq_of_mem_annulus T hui
  rw [← Complex.ofReal_div, ← Complex.ofReal_div,
    weightProd_ratio_eq_of_parIter_eq T hpos hiN hpari]

private theorem coe_pow_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (n : ℕ) (x : H) :
    (A.toLinearMap ^ n) x = (A ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
    rfl

private theorem adjoint_pow_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (n : ℕ) :
    (A ^ n).adjoint = A.adjoint ^ n := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]

private theorem norm_pow_basisVec_pos {T : RootlessDirectedTree V} {lam : V → ℝ}
    {S : L2 V →L[ℂ] L2 V} (hS : IsWeightedShift T lam S) (n : ℕ) (u : V) :
    0 < ‖(S ^ n) (basisVec u)‖ := by
  have hex : ∃ w : V, w ∈ T.chiIter n u := by
    induction n generalizing u with
    | zero => exact ⟨u, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := T.leafless u
      obtain ⟨w, hw⟩ := ih y
      refine ⟨w, ?_⟩
      rw [T.mem_chiIter_iff] at hw ⊢
      rw [T.parIter_succ', hw, hy]
  obtain ⟨w, hw⟩ := hex
  have hpos : 0 < weightProd T lam n w := weightProd_pos (isWeightedShift_iff.mp hS).1 n w
  have hsq : (weightProd T lam n w) ^ 2 ≤ ‖(S ^ n) (basisVec u)‖ ^ 2 := by
    rw [hS.norm_pow_basisVec_sq n u]
    exact (hS.summable_weightProd_sq n u).le_tsum ⟨w, hw⟩ (fun _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg ((S ^ n) (basisVec u))]

private theorem norm_sum_sq_of_pairwise_inner_zero {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (F : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ F, f i‖ ^ 2 = ∑ i ∈ F, ‖f i‖ ^ 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ)]
    have hinner : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hih := ih fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [hinner, map_zero, mul_zero, add_zero, hih]

end Helpers

/-! ### Adjoint action on annulus vectors and hyper-range spanning vectors -/

section AdjointComputation

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- Pointwise formula for the adjoint of a weighted shift applied to the annulus-supported
vector $h_{m, n}$ along a bilateral path. -/
theorem adjoint_computational_apply (hS : IsWeightedShift T lam S)
    {v : ℤ → V} (hv : T.IsBilateralPath v) (m : ℤ) {n : ℕ} (hn : 1 ≤ n) {h : L2 V}
    (hh : ∀ u : V, (h : V → ℂ) u =
      if n = 1 then (T.chi (v (m - 1))).indicator (fun x ↦ (lam x : ℂ)) u
      else (T.annulus (v m) n).indicator (fun x ↦ (weightProd T lam n x : ℂ)) u)
    (w : V) :
    (S.adjoint h : V → ℂ) w =
      (T.annulus (v (m - 1)) (n - 1)).indicator
        (fun x ↦ (weightProd T lam (n - 1) x : ℂ) * (‖S (basisVec x)‖ ^ 2 : ℂ)) w := by
  rw [hS.adjoint_apply h w]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.sub_self, T.annulus_zero, weightProd_zero, Complex.ofReal_one, one_mul]
    by_cases hw : w = v (m - 1)
    · subst hw
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
      have hterm : ∀ u : T.chi (v (m - 1)),
          (lam u.1 : ℂ) * (h : V → ℂ) u.1 = (((lam u.1) ^ 2 : ℝ) : ℂ) := by
        intro u
        rw [hh u.1]
        simp only [↓reduceIte, Set.indicator_of_mem u.2]
        push_cast
        ring
      simp_rw [hterm]
      rw [← Complex.ofReal_tsum, ← hS.norm_basisVec_sq (v (m - 1))]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem (by simpa using hw)]
      have hzero : ∀ u : T.chi w, (lam u.1 : ℂ) * (h : V → ℂ) u.1 = 0 := by
        intro u
        have hnot : u.1 ∉ T.chi (v (m - 1)) := by
          intro hmem
          exact hw ((T.mem_chi_iff.mp u.2).symm.trans (T.mem_chi_iff.mp hmem))
        rw [hh u.1]
        simp only [↓reduceIte, Set.indicator_of_notMem hnot, mul_zero]
      simp_rw [hzero]
      exact tsum_zero
  · have hpar_vm : T.par (v m) = v (m - 1) := par_bilateralPath_pred T hv m
    have hchi_ann : (⋃ x ∈ T.annulus (v (m - 1)) (n - 1), T.chi x) = T.annulus (v m) n := by
      have h1 : 1 ≤ n - 1 := by omega
      have h2 := T.chi_annulus_par (v m) h1
      rw [hpar_vm, Nat.sub_add_cancel hn] at h2
      exact h2
    by_cases hw : w ∈ T.annulus (v (m - 1)) (n - 1)
    · rw [Set.indicator_of_mem hw]
      have hterm : ∀ u : T.chi w,
          (lam u.1 : ℂ) * (h : V → ℂ) u.1 =
            (weightProd T lam (n - 1) w : ℂ) * (((lam u.1) ^ 2 : ℝ) : ℂ) := by
        intro u
        have hu_ann : u.1 ∈ T.annulus (v m) n := by
          rw [← hchi_ann, Set.mem_iUnion]
          exact ⟨w, Set.mem_iUnion.mpr ⟨hw, u.2⟩⟩
        have hsucc : weightProd T lam n u.1 = lam u.1 * weightProd T lam (n - 1) w := by
          have hn' : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn']
          rw [weightProd_succ, T.mem_chi_iff.mp u.2]
        rw [hh u.1]
        simp only [hn1, ↓reduceIte, Set.indicator_of_mem hu_ann]
        rw [hsucc]
        push_cast
        ring
      simp_rw [hterm]
      rw [tsum_mul_left, ← Complex.ofReal_tsum, ← hS.norm_basisVec_sq w]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem hw]
      have hzero : ∀ u : T.chi w, (lam u.1 : ℂ) * (h : V → ℂ) u.1 = 0 := by
        intro u
        have hnot : u.1 ∉ T.annulus (v m) n := by
          intro hmem
          rw [← hchi_ann, Set.mem_iUnion] at hmem
          rcases hmem with ⟨x, hx⟩
          rw [Set.mem_iUnion] at hx
          rcases hx with ⟨hxann, hux⟩
          have hwx : w = x := (T.mem_chi_iff.mp u.2).symm.trans (T.mem_chi_iff.mp hux)
          exact hw (hwx ▸ hxann)
        rw [hh u.1]
        simp only [hn1, ↓reduceIte, Set.indicator_of_notMem hnot, mul_zero]
      simp_rw [hzero]
      exact tsum_zero

/-- Unconditional orthonormal basis expansion of $S^* h_{m, n}$ along a bilateral path. -/
theorem adjoint_computational_hasSum (hS : IsWeightedShift T lam S)
    {v : ℤ → V} (hv : T.IsBilateralPath v) (m : ℤ) {n : ℕ} (hn : 1 ≤ n) {h : L2 V}
    (hh : ∀ u : V, (h : V → ℂ) u =
      if n = 1 then (T.chi (v (m - 1))).indicator (fun x ↦ (lam x : ℂ)) u
      else (T.annulus (v m) n).indicator (fun x ↦ (weightProd T lam n x : ℂ)) u) :
    HasSum
      (fun w : T.annulus (v (m - 1)) (n - 1) ↦
        ((weightProd T lam (n - 1) w.1 * ‖S (basisVec w.1)‖ ^ 2 : ℝ) : ℂ) • basisVec w.1)
      (S.adjoint h) := by
  have hsupp : Function.support (fun w : V ↦ (S.adjoint h : V → ℂ) w) ⊆
      T.annulus (v (m - 1)) (n - 1) := by
    intro w hw
    by_contra hnot
    apply hw
    dsimp only
    rw [adjoint_computational_apply hS hv m hn hh w, Set.indicator_of_notMem hnot]
  have hsum := l2_hasSum_basisVec_of_support_subset hsupp
  refine hsum.congr_fun fun w ↦ ?_
  rw [adjoint_computational_apply hS hv m hn hh w.1, Set.indicator_of_mem w.2]
  push_cast
  rfl

/-- Coordinate formula for $S^* g_{m, \mathfrak{v}}$ on each annulus $A(v_{m-1}, n)$ when
$\alpha_{\boldsymbol{\lambda}}(v_m) < \infty$. -/
theorem adjoint_hyperRangeVec_apply_of_mem_annulus (hS : IsWeightedShift T lam S)
    {v : ℤ → V} (hv : T.IsBilateralPath v) {m : ℤ} (hfin : alpha T lam (v m) < ⊤)
    {n : ℕ} {w : V} (hw : w ∈ T.annulus (v (m - 1)) n) :
    (S.adjoint (hyperRangeVec T lam v m) : V → ℂ) w =
      (weightProd T lam n w / weightProd T lam (n + 1) (v m) * ‖S (basisVec w)‖ ^ 2 : ℂ) := by
  have hpos : ∀ u : V, 0 < lam u := (isWeightedShift_iff.mp hS).1
  have hpar_vm : T.par (v m) = v (m - 1) := par_bilateralPath_pred T hv m
  have hpar_w : T.parIter n w = T.parIter n (v (m - 1)) := parIter_eq_of_mem_annulus T hw
  rw [hS.adjoint_apply (hyperRangeVec T lam v m) w]
  have hterm : ∀ u : T.chi w,
      (lam u.1 : ℂ) * (hyperRangeVec T lam v m : V → ℂ) u.1 =
        (weightProd T lam n w / weightProd T lam (n + 1) (v m) : ℂ) *
          (((lam u.1) ^ 2 : ℝ) : ℂ) := by
    intro u
    have hpar_u : T.par u.1 = w := T.mem_chi_iff.mp u.2
    have hpar_n1 : T.parIter (n + 1) u.1 = T.parIter (n + 1) (v m) := by
      rw [T.parIter_succ, hpar_u, hpar_w, T.parIter_succ, hpar_vm]
    rw [hyperRangeVec_apply_of_parIter_eq T hpos hfin hpar_n1,
      weightProd_succ T lam n u.1, hpar_u]
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, ← hS.norm_basisVec_sq w]
  push_cast
  rfl

/-- The vector $S^* g_{m, \mathfrak{v}}$ vanishes outside the generation $\mathscr{G}_{v_{m-1}}$. -/
theorem adjoint_hyperRangeVec_apply_of_not_mem_generation (hS : IsWeightedShift T lam S)
    {v : ℤ → V} (hv : T.IsBilateralPath v) {m : ℤ} {w : V}
    (hw : w ∉ T.generation (v (m - 1))) :
    (S.adjoint (hyperRangeVec T lam v m) : V → ℂ) w = 0 := by
  have hpar_vm : T.par (v m) = v (m - 1) := par_bilateralPath_pred T hv m
  rw [hS.adjoint_apply (hyperRangeVec T lam v m) w]
  have hzero : ∀ u : T.chi w, (lam u.1 : ℂ) * (hyperRangeVec T lam v m : V → ℂ) u.1 = 0 := by
    intro u
    have hnot : u.1 ∉ T.generation (v m) := by
      intro hmem
      apply hw
      rw [T.mem_generation_iff] at hmem ⊢
      have hsg := T.sameGen_par_iff.mpr hmem
      rwa [T.mem_chi_iff.mp u.2, hpar_vm] at hsg
    rw [hyperRangeVec_apply_of_not_mem_generation hnot, mul_zero]
  simp_rw [hzero]
  exact tsum_zero

end AdjointComputation

/-! ### Balanced weighted shifts and wandering subspaces -/

section BalancedWold

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

private theorem norm_pow_succ_basisVec_sq_eq (hS : IsWeightedShift T lam S)
    (n : ℕ) (u : V) :
    ‖(S ^ (n + 1)) (basisVec u)‖ ^ 2 =
      ∑' w : T.chi u, (lam w.1) ^ 2 * ‖(S ^ n) (basisVec w.1)‖ ^ 2 := by
  have hpow : (S ^ (n + 1)) (basisVec u) = (S ^ n) (S (basisVec u)) := by
    rw [pow_succ]
    rfl
  rw [hpow, hS.norm_pow_sq_eq_tsum n (S (basisVec u))]
  have hsupp : Function.support
      (fun w : V ↦ ‖(S (basisVec u) : V → ℂ) w‖ ^ 2 * ‖(S ^ n) (basisVec w)‖ ^ 2) ⊆ T.chi u := by
    intro w hw
    rw [T.mem_chi_iff]
    by_contra hne
    apply hw
    dsimp only
    rw [(isWeightedShift_iff.mp hS).2 (basisVec u) w, basisVec_apply_of_ne hne, mul_zero,
      norm_zero, zero_pow two_ne_zero, zero_mul]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun w ↦ ?_
  have hp : T.par w.1 = u := T.mem_chi_iff.mp w.2
  rw [(isWeightedShift_iff.mp hS).2 (basisVec u) w.1, hp, basisVec_apply_self, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For a balanced weighted shift, $\|S^n e_u\| = \|S^n e_v\|$ whenever `u` and `v` lie in the
same generation. -/
theorem IsBalanced.norm_pow_basisVec_eq (hS : IsWeightedShift T lam S)
    (hbal : IsBalanced T S) {u v : V} (huv : T.sameGen u v) (n : ℕ) :
    ‖(S ^ n) (basisVec u)‖ = ‖(S ^ n) (basisVec v)‖ := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    obtain ⟨w₀, hw₀⟩ := T.leafless u
    have hnorm_eq : ∀ {x : V}, T.sameGen x u →
        ‖(S ^ (n + 1)) (basisVec x)‖ ^ 2 =
          ‖S (basisVec x)‖ ^ 2 * ‖(S ^ n) (basisVec w₀)‖ ^ 2 := by
      intro x hx
      rw [norm_pow_succ_basisVec_sq_eq hS n x]
      have hterm : ∀ w : T.chi x,
          (lam w.1) ^ 2 * ‖(S ^ n) (basisVec w.1)‖ ^ 2 =
            (lam w.1) ^ 2 * ‖(S ^ n) (basisVec w₀)‖ ^ 2 := by
        intro w
        have hsg : T.sameGen w.1 w₀ := by
          rw [← T.sameGen_par_iff, T.mem_chi_iff.mp w.2, hw₀]
          exact hx
        rw [ih hsg]
      simp_rw [hterm]
      rw [tsum_mul_right, ← hS.norm_basisVec_sq x]
    have hsq : ‖(S ^ (n + 1)) (basisVec u)‖ ^ 2 = ‖(S ^ (n + 1)) (basisVec v)‖ ^ 2 := by
      rw [hnorm_eq (T.sameGen_refl u), hnorm_eq (T.sameGen_symm huv),
        isBalanced_iff.mp hbal u v huv]
    nlinarith [norm_nonneg ((S ^ (n + 1)) (basisVec u)), norm_nonneg ((S ^ (n + 1)) (basisVec v))]

private theorem tsum_eq_tsum_chi (T : RootlessDirectedTree V) {F : V → ℂ} (hF : Summable F) :
    (∑' u : V, F u) = ∑' v : V, ∑' u : T.chi v, F u.1 := by
  have hsig : Summable (fun p : (Σ v : V, T.chi v) ↦ F p.2.1) :=
    (sigmaChiEquiv T).summable_iff.mpr hF
  have hfib : ∀ v : V, Summable (fun u : T.chi v ↦ F u.1) :=
    fun v ↦ hsig.comp_injective sigma_mk_injective
  rw [← (sigmaChiEquiv T).tsum_eq F]
  exact Summable.tsum_sigma' hfib hsig

private theorem inner_pow_ker_adjoint_pow_eq_zero (hS : IsWeightedShift T lam S)
    (hbal : IsBalanced T S) {m n : ℕ} (hmn : m < n) {f : L2 V}
    (hf : f ∈ LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)) (g : L2 V) :
    ⟪(S ^ m) f, (S ^ n) g⟫_ℂ = 0 := by
  let g' : L2 V := (S ^ (n - m - 1)) g
  have hpow_g : (S ^ n) g = (S ^ m) (S g') := by
    have hexp : n = m + (1 + (n - m - 1)) := by omega
    rw [hexp, pow_add, pow_add, pow_one, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hstep : ⟪(S ^ m) f, (S ^ n) g⟫_ℂ = ⟪((S.adjoint ^ m) ∘L (S ^ m)) f, S g'⟫_ℂ := by
    rw [hpow_g, ← ContinuousLinearMap.adjoint_inner_left, adjoint_pow_eq,
      ContinuousLinearMap.comp_apply]
  rw [hstep, l2_inner_eq_tsum, tsum_eq_tsum_chi T (l2_summable_inner _ _)]
  rw [← tsum_zero (α := ℂ) (β := V)]
  refine tsum_congr fun v ↦ ?_
  obtain ⟨w₀, hw₀⟩ := T.leafless v
  have hterm : ∀ u : T.chi v,
      starRingEnd ℂ ((((S.adjoint ^ m) ∘L (S ^ m)) f : V → ℂ) u.1) * (S g' : V → ℂ) u.1 =
        ((‖(S ^ m) (basisVec w₀)‖ ^ 2 : ℝ) : ℂ) * (g' : V → ℂ) v *
          starRingEnd ℂ ((lam u.1 : ℂ) * (f : V → ℂ) u.1) := by
    intro u
    have hp : T.par u.1 = v := T.mem_chi_iff.mp u.2
    have hsg : T.sameGen u.1 w₀ := T.sameGen_of_par_eq (hp.trans hw₀.symm)
    have hnorm : ‖(S ^ m) (basisVec u.1)‖ = ‖(S ^ m) (basisVec w₀)‖ :=
      IsBalanced.norm_pow_basisVec_eq hS hbal hsg m
    rw [hS.adjoint_pow_comp_pow_apply m f u.1, (isWeightedShift_iff.mp hS).2 g' u.1, hp, hnorm,
      map_mul, map_mul, Complex.conj_ofReal]
    have hconj : starRingEnd ℂ ((‖(S ^ m) (basisVec w₀)‖ ^ 2 : ℂ)) =
        ((‖(S ^ m) (basisVec w₀)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Complex.conj_ofReal]
    rw [hconj]
    ring
  simp_rw [hterm]
  have hstar : HasSum (fun u : T.chi v ↦ starRingEnd ℂ ((lam u.1 : ℂ) * (f : V → ℂ) u.1))
      (starRingEnd ℂ ((S.adjoint f : V → ℂ) v)) := by
    rw [hS.adjoint_apply f v]
    exact (hS.summable_adjoint_term f v).hasSum.map (starRingEnd ℂ) Complex.continuous_conj
  rw [tsum_mul_left, hstar.tsum_eq]
  have hf0 : S.adjoint f = 0 := LinearMap.mem_ker.mp hf
  rw [hf0]
  simp

/-- For a balanced weighted shift, the shifted wandering subspaces $S^m(\ker S^*)$ and
$S^n(\ker S^*)$ are orthogonal for all distinct $m, n \in \mathbb{N}$. -/
theorem IsBalanced.isOrtho_map_pow_ker_adjoint (hS : IsWeightedShift T lam S)
    (hbal : IsBalanced T S) {m n : ℕ} (hmn : m ≠ n) :
    ((LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
        ((S ^ m : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)).IsOrtho
      ((LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
        ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact inner_pow_ker_adjoint_pow_eq_zero hS hbal hlt hf g
  · exact inner_eq_zero_symm.mp (inner_pow_ker_adjoint_pow_eq_zero hS hbal hgt hg f)

/-- For a balanced weighted shift and any $n \in \mathbb{N}$,
$S^n(\ker S^*) = S^n(\ell^2(V)) \ominus S^{n+1}(\ell^2(V))$. -/
theorem IsBalanced.map_pow_ker_adjoint_eq_range_inf_orth (hS : IsWeightedShift T lam S)
    (hbal : IsBalanced T S) (n : ℕ) :
    (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
        ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) =
      LinearMap.range ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) ⊓
        (LinearMap.range ((S ^ (n + 1) : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V))ᗮ := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨⟨f, rfl⟩, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    rintro _ ⟨g, rfl⟩
    exact inner_eq_zero_symm.mp
      (inner_pow_ker_adjoint_pow_eq_zero hS hbal (Nat.lt_succ_self n) hf g)
  · rintro f ⟨⟨g, rfl⟩, horth⟩
    refine ⟨g, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext v
    obtain ⟨w₀, hw₀⟩ := T.leafless v
    have hdiag : ((S.adjoint ^ n) ∘L (S ^ n)) (S (basisVec v)) =
        ((‖(S ^ n) (basisVec w₀)‖ ^ 2 : ℝ) : ℂ) • S (basisVec v) := by
      ext u
      rw [hS.adjoint_pow_comp_pow_apply n (S (basisVec v)) u, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
      by_cases hu : T.par u = v
      · have hsg : T.sameGen u w₀ := T.sameGen_of_par_eq (hu.trans hw₀.symm)
        rw [IsBalanced.norm_pow_basisVec_eq hS hbal hsg n]
        push_cast
        rfl
      · rw [(isWeightedShift_iff.mp hS).2 (basisVec v) u, basisVec_apply_of_ne hu, mul_zero,
          mul_zero, mul_zero]
    have h0 : ⟪(S ^ (n + 1)) (basisVec v), (S ^ n) g⟫_ℂ = 0 :=
      horth ((S ^ (n + 1)) (basisVec v)) ⟨basisVec v, rfl⟩
    have hpow_v : (S ^ (n + 1)) (basisVec v) = (S ^ n) (S (basisVec v)) := by
      rw [pow_succ]
      rfl
    rw [hpow_v, ← ContinuousLinearMap.adjoint_inner_left, adjoint_pow_eq] at h0
    change ⟪((S.adjoint ^ n) ∘L (S ^ n)) (S (basisVec v)), g⟫_ℂ = 0 at h0
    rw [hdiag, inner_smul_left, Complex.conj_ofReal,
      ← ContinuousLinearMap.adjoint_inner_right, inner_basisVec_left] at h0
    have hc_ne : ((‖(S ^ n) (basisVec w₀)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (norm_pow_basisVec_pos hS n w₀)))
    exact (mul_eq_zero.mp h0).resolve_left hc_ne

/-- For a left-invertible balanced weighted shift and any $n \ge 1$,
$\bigoplus_{k=0}^{n-1} S^k(\ker S^*) = \ell^2(V) \ominus S^n(\ell^2(V))$. -/
theorem IsBalanced.iSup_map_pow_ker_adjoint_eq_orth_range (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) (hbal : IsBalanced T S) {n : ℕ} (hn : 1 ≤ n) :
    (⨆ k ∈ Finset.range n,
        (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
          ((S ^ k : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)) =
      (LinearMap.range ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V))ᗮ := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.mem_singleton, iSup_iSup_eq_left, pow_zero, pow_one]
    have hmap : (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
        ((1 : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) =
        LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V) := Submodule.map_id _
    rw [hmap]
    ext f
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal,
      LinearMap.mem_range]
    constructor
    · rintro hf _ ⟨g, rfl⟩
      rw [← ContinuousLinearMap.adjoint_inner_right, hf, inner_zero_right]
    · intro hf
      apply ext_inner_left ℂ
      intro g
      rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
      exact hf (S g) ⟨g, rfl⟩
  | succ k hk ih =>
    have hsplit :
        (⨆ j ∈ Finset.range (k + 1),
          (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
            ((S ^ j : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)) =
        (⨆ j ∈ Finset.range k,
          (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
            ((S ^ j : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)) ⊔
        (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
          ((S ^ k : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) := by
      rw [Finset.range_add_one]
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, sup_comm]
    rw [hsplit, ih, IsBalanced.map_pow_ker_adjoint_eq_range_inf_orth hS hbal k]
    have hle :
        LinearMap.range ((S ^ (k + 1) : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) ≤
          LinearMap.range ((S ^ k : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) := by
      rintro _ ⟨g, rfl⟩
      exact ⟨S g, by rw [pow_succ]; rfl⟩
    exact (orthogonal_eq_sup_inf_of_le
      (IsLeftInvertible.isClosed_range_pow hleft (k + 1))
      (IsLeftInvertible.isClosed_range_pow hleft k) hle).symm

end BalancedWold

/-! ### Reducing hyper-range and Wold decomposition for balanced shifts -/

section BalancedReducing

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- For a left-invertible, non-analytic weighted shift on a rootless directed tree, the
hyper-range reduces `S` if and only if `S` is balanced. -/
theorem isReducing_hyperrange_iff_isBalanced (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) (hnon : ¬ IsAnalytic S) :
    S.hyperrange.IsReducing (S : Module.End ℂ (L2 V)) ↔ IsBalanced T S := by
  have hpos : ∀ u : V, 0 < lam u := (isWeightedShift_iff.mp hS).1
  have hfin : ∀ u : V, alpha T lam u < ⊤ := by
    have hnot : ¬ ∀ u : V, alpha T lam u = ⊤ :=
      fun hall ↦ hnon ((isAnalytic_iff_alpha_eq_top hS hleft).mpr hall)
    push Not at hnot
    rcases hnot with ⟨u, hu⟩
    exact alpha_lt_top_forall_of_exists hS hleft (lt_top_iff_ne_top.mpr hu)
  obtain ⟨v₀⟩ := T.nonempty
  obtain ⟨v, hv, _⟩ := T.exists_bilateralPath v₀
  constructor
  · intro hred
    have hclosed : IsClosed (S.hyperrange : Set (L2 V)) :=
      IsLeftInvertible.isClosed_hyperrange hleft
    have : CompleteSpace S.hyperrange := hclosed.completeSpace_coe
    have hadj_mem : ∀ m : ℤ, S.adjoint (hyperRangeVec T lam v m) ∈ S.hyperrange := by
      intro m
      rw [← S.hyperrange.orthogonal_orthogonal, Submodule.mem_orthogonal]
      intro y hy
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hred' := hred
      rw [Submodule.isReducing_iff] at hred'
      have hSy : S y ∈ S.hyperrangeᗮ := hred'.2 hy
      exact inner_eq_zero_symm.mp (hSy (hyperRangeVec T lam v m)
        (hyperRangeVec_mem_hyperrange hS hleft hv m))
    have hconst_gen : ∀ (m : ℤ) {w : V}, w ∈ T.generation (v (m - 1)) →
        ‖S (basisVec w)‖ = ‖S (basisVec (v (m - 1)))‖ := by
      intro m w hw
      let f : L2 V := S.adjoint (hyperRangeVec T lam v m)
      have hf_mem : f ∈ S.hyperrange := hadj_mem m
      have hsum := hasSum_hyperrange_expansion hS hleft hv hf_mem
      have hother : ∀ k : ℤ, k ≠ m - 1 →
          (f : V → ℂ) (v k) • hyperRangeVec T lam v k = 0 := by
        intro k hk
        have hnot : v k ∉ T.generation (v (m - 1)) := Set.disjoint_left.mp
          (T.pairwise_disjoint_generation_bilateralPath hv hk)
          (T.mem_generation_iff.mpr (T.sameGen_refl (v k)))
        rw [adjoint_hyperRangeVec_apply_of_not_mem_generation hS hv hnot, zero_smul]
      have hfeq : f = (f : V → ℂ) (v (m - 1)) • hyperRangeVec T lam v (m - 1) := by
        have hsingle : HasSum (fun k : ℤ ↦ (f : V → ℂ) (v k) • hyperRangeVec T lam v k)
            ((f : V → ℂ) (v (m - 1)) • hyperRangeVec T lam v (m - 1)) :=
          hasSum_single (m - 1) hother
        exact hsum.unique hsingle
      rw [T.generation_eq_iUnion_annulus (v (m - 1)), Set.mem_iUnion] at hw
      rcases hw with ⟨n, hwn⟩
      have hpt := congrArg (fun x : L2 V ↦ (x : V → ℂ) w) hfeq
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hpt
      have hf0 : (f : V → ℂ) (v (m - 1)) =
          (1 / lam (v m) * ‖S (basisVec (v (m - 1)))‖ ^ 2 : ℂ) := by
        have h0 : v (m - 1) ∈ T.annulus (v (m - 1)) 0 := by simp
        simpa [f] using adjoint_hyperRangeVec_apply_of_mem_annulus hS hv (hfin (v m)) h0
      rw [show (f : V → ℂ) w =
          (weightProd T lam n w / weightProd T lam (n + 1) (v m) * ‖S (basisVec w)‖ ^ 2 : ℂ) from
            adjoint_hyperRangeVec_apply_of_mem_annulus hS hv (hfin (v m)) hwn,
        hf0, hyperRangeVec_apply_of_mem_annulus (hfin (v (m - 1))) hwn] at hpt
      have hwp_succ : weightProd T lam (n + 1) (v m) =
          lam (v m) * weightProd T lam n (v (m - 1)) := by
        rw [weightProd_succ, par_bilateralPath_pred T hv m]
      have hreal :
          weightProd T lam n w / weightProd T lam (n + 1) (v m) * ‖S (basisVec w)‖ ^ 2 =
            weightProd T lam n w / weightProd T lam (n + 1) (v m) *
              ‖S (basisVec (v (m - 1)))‖ ^ 2 := by
        apply Complex.ofReal_injective
        rw [hwp_succ] at hpt ⊢
        push_cast at hpt ⊢
        linear_combination hpt
      have hfac_pos : 0 < weightProd T lam n w / weightProd T lam (n + 1) (v m) :=
        div_pos (weightProd_pos hpos n w) (weightProd_pos hpos (n + 1) (v m))
      have hsq : ‖S (basisVec w)‖ ^ 2 = ‖S (basisVec (v (m - 1)))‖ ^ 2 :=
        mul_left_cancel₀ (ne_of_gt hfac_pos) hreal
      nlinarith [norm_nonneg (S (basisVec w)), norm_nonneg (S (basisVec (v (m - 1))))]
    rw [isBalanced_iff]
    intro u₁ u₂ hu
    have hmem : u₁ ∈ (Set.univ : Set V) := Set.mem_univ u₁
    rw [T.univ_eq_iUnion_generation_bilateralPath hv, Set.mem_iUnion] at hmem
    rcases hmem with ⟨k, hk⟩
    have hm1 : u₁ ∈ T.generation (v ((k + 1) - 1)) := by simpa using hk
    have hm2 : u₂ ∈ T.generation (v ((k + 1) - 1)) := by
      rw [T.mem_generation_iff] at hm1 ⊢
      exact T.sameGen_trans (T.sameGen_symm hu) hm1
    rw [hconst_gen (k + 1) hm1, hconst_gen (k + 1) hm2]
  · intro hbal
    have hadj_vec : ∀ m : ℤ,
        S.adjoint (hyperRangeVec T lam v m) =
          ((‖S (basisVec (v (m - 1)))‖ ^ 2 / lam (v m) : ℝ) : ℂ) •
            hyperRangeVec T lam v (m - 1) := by
      intro m
      ext w
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hw : w ∈ T.generation (v (m - 1))
      · rw [T.generation_eq_iUnion_annulus (v (m - 1)), Set.mem_iUnion] at hw
        rcases hw with ⟨n, hwn⟩
        have hgen : w ∈ T.generation (v (m - 1)) := by
          rw [T.generation_eq_iUnion_annulus (v (m - 1))]
          exact Set.mem_iUnion.mpr ⟨n, hwn⟩
        have hnorm : ‖S (basisVec w)‖ = ‖S (basisVec (v (m - 1)))‖ :=
          isBalanced_iff.mp hbal w (v (m - 1)) (T.mem_generation_iff.mp hgen)
        rw [adjoint_hyperRangeVec_apply_of_mem_annulus hS hv (hfin (v m)) hwn,
          hyperRangeVec_apply_of_mem_annulus (hfin (v (m - 1))) hwn, hnorm,
          weightProd_succ T lam n (v m), par_bilateralPath_pred T hv m]
        push_cast
        ring
      · rw [adjoint_hyperRangeVec_apply_of_not_mem_generation hS hv hw,
          hyperRangeVec_apply_of_not_mem_generation hw, mul_zero]
    have hadj_inv : ∀ x ∈ S.hyperrange, S.adjoint x ∈ S.hyperrange := by
      have hle : (⨆ m : ℤ, ℂ ∙ hyperRangeVec T lam v m) ≤
          S.hyperrange.comap (S.adjoint : L2 V →ₗ[ℂ] L2 V) := by
        refine iSup_le fun m ↦ ?_
        rw [Submodule.span_le, Set.singleton_subset_iff]
        change S.adjoint (hyperRangeVec T lam v m) ∈ S.hyperrange
        rw [hadj_vec m]
        exact Submodule.smul_mem _ _ (hyperRangeVec_mem_hyperrange hS hleft hv (m - 1))
      have hclosed_pre : IsClosed
          ((S.hyperrange.comap (S.adjoint : L2 V →ₗ[ℂ] L2 V) : Submodule ℂ (L2 V)) : Set (L2 V)) :=
        (IsLeftInvertible.isClosed_hyperrange hleft).preimage S.adjoint.continuous
      have hclos : S.hyperrange ≤ S.hyperrange.comap (S.adjoint : L2 V →ₗ[ℂ] L2 V) := by
        conv_lhs => rw [hyperrange_eq_iSup_span_hyperRangeVec hS hleft hv]
        exact Submodule.topologicalClosure_minimal _ hle hclosed_pre
      exact fun x hx ↦ hclos hx
    rw [Submodule.isReducing_iff]
    refine ⟨fun _ hx ↦ S.mapsTo_hyperrange hx, ?_⟩
    intro y hy x hx
    change ⟪x, S y⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hy (S.adjoint x) (hadj_inv x hx)

/-- Orthogonal Wold decomposition for any left-invertible balanced weighted shift on a rootless
directed tree. -/
theorem wold_decomposition_of_isBalanced (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) (hbal : IsBalanced T S) :
    S.hyperrange.IsOrtho (cyclicSpan S (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V))) ∧
      S.hyperrange ⊔ cyclicSpan S (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)) = ⊤ ∧
      Pairwise fun m n : ℕ ↦
        ((LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
            ((S ^ m : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)).IsOrtho
          ((LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
            ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)) := by
  let M : Submodule ℂ (L2 V) := cyclicSpan S (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V))
  have hMclosed : IsClosed (M : Set (L2 V)) := by
    rw [show M = cyclicSpan S (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)) from rfl,
      cyclicSpan_def]
    exact Submodule.isClosed_topologicalClosure _
  have hhyp_eq : S.hyperrange = Mᗮ := by
    apply le_antisymm
    · intro x hx
      have hle : (⨆ n : ℕ, (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
            (S.toLinearMap ^ n)) ≤ (ℂ ∙ x)ᗮ := by
        refine iSup_le fun n ↦ ?_
        rintro _ ⟨f, hf, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, coe_pow_apply]
        have hmem : (S ^ n) f ∈
            (LinearMap.range ((S ^ (n + 1) : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V))ᗮ := by
          have h := IsBalanced.map_pow_ker_adjoint_eq_range_inf_orth hS hbal n
          have h1 : (S ^ n) f ∈ (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map
              ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) := ⟨f, hf, rfl⟩
          rw [h] at h1
          exact h1.2
        exact inner_eq_zero_symm.mp (hmem x (ContinuousLinearMap.mem_hyperrange_iff.mp hx (n + 1)))
      have hclos : M ≤ (ℂ ∙ x)ᗮ := by
        rw [show M = cyclicSpan S (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)) from rfl,
          cyclicSpan_def]
        exact Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
      intro u hu
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hclos hu)
    · intro f hf
      rw [ContinuousLinearMap.mem_hyperrange_iff]
      intro n
      cases n with
      | zero => exact ⟨f, by simp⟩
      | succ k =>
        have hle_M :
            (LinearMap.range ((S ^ (k + 1) : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V))ᗮ ≤ M := by
          rw [← IsBalanced.iSup_map_pow_ker_adjoint_eq_orth_range hS hleft hbal (Nat.succ_pos k)]
          refine iSup₂_le fun j _ ↦ ?_
          rw [show M = cyclicSpan S (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)) from rfl,
            cyclicSpan_def]
          refine le_trans ?_ (Submodule.le_topologicalClosure _)
          refine le_trans ?_ (le_iSup (fun i : ℕ ↦
            (LinearMap.ker (S.adjoint : L2 V →ₗ[ℂ] L2 V)).map (S.toLinearMap ^ i)) j)
          rintro _ ⟨g, hg, rfl⟩
          exact ⟨g, hg, coe_pow_apply S j g⟩
        have hmem_oo : f ∈
            ((LinearMap.range ((S ^ (k + 1) : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V))ᗮ)ᗮ :=
          Submodule.orthogonal_le hle_M hf
        have : CompleteSpace
            (LinearMap.range ((S ^ (k + 1) : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V)) :=
          (IsLeftInvertible.isClosed_range_pow hleft (k + 1)).completeSpace_coe
        rwa [Submodule.orthogonal_orthogonal] at hmem_oo
  have : CompleteSpace M := hMclosed.completeSpace_coe
  refine ⟨?_, ?_, ?_⟩
  · rw [hhyp_eq, Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    exact inner_eq_zero_symm.mp (hx y hy)
  · rw [hhyp_eq, sup_comm]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  · intro m n hmn
    exact IsBalanced.isOrtho_map_pow_ker_adjoint hS hbal hmn

end BalancedReducing

/-! ### Main Wold-type decomposition theorem -/

section MainTheorem

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- When $\alpha_{\boldsymbol{\lambda}}(v) < \infty$ for all vertices, the restriction of `S`
to its hyper-range is an isometry if and only if
$\lambda_{v_{m+1}} = \sqrt{\alpha_{\boldsymbol{\lambda}}(v_m) /
\alpha_{\boldsymbol{\lambda}}(v_{m+1})}$ along a given bilateral path. -/
theorem isometry_restrict_hyperrange_iff_forall_bilateralPath
    (hS : IsWeightedShift T lam S) (hleft : S.IsLeftInvertible)
    (hfin : ∀ v : V, alpha T lam v < ⊤) {v : ℤ → V} (hv : T.IsBilateralPath v) :
    Isometry (S.restrict (fun _ hx ↦ S.mapsTo_hyperrange hx)) ↔
      ∀ m : ℤ,
        lam (v (m + 1)) =
          Real.sqrt ((alpha T lam (v m)).toReal / (alpha T lam (v (m + 1))).toReal) := by
  have hpos : ∀ u : V, 0 < lam u := (isWeightedShift_iff.mp hS).1
  have halpha_pos : ∀ u : V, 0 < (alpha T lam u).toReal := fun u ↦ by
    have h1 : (1 : ℝ) ≤ (alpha T lam u).toReal := by
      have := ENNReal.toReal_mono (ne_of_lt (hfin u)) (T.one_le_alpha lam u)
      simpa using this
    linarith
  let R : S.hyperrange →L[ℂ] S.hyperrange := S.restrict (fun _ hx ↦ S.mapsTo_hyperrange hx)
  constructor
  · intro hiso m
    have hnorm_eq : ‖S (hyperRangeVec T lam v m)‖ = ‖hyperRangeVec T lam v m‖ := by
      have h0 := hiso.dist_eq
        ⟨hyperRangeVec T lam v m, hyperRangeVec_mem_hyperrange hS hleft hv m⟩ 0
      simpa [dist_eq_norm] using h0
    rw [apply_hyperRangeVec hS hleft hv m, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hpos (v (m + 1)))] at hnorm_eq
    have hsq : (lam (v (m + 1))) ^ 2 * ‖hyperRangeVec T lam v (m + 1)‖ ^ 2 =
        ‖hyperRangeVec T lam v m‖ ^ 2 := by
      rw [← mul_pow, hnorm_eq]
    rw [norm_hyperRangeVec_sq (hfin (v (m + 1))), norm_hyperRangeVec_sq (hfin (v m))] at hsq
    have hdiv : (lam (v (m + 1))) ^ 2 =
        (alpha T lam (v m)).toReal / (alpha T lam (v (m + 1))).toReal :=
      eq_div_of_mul_eq (ne_of_gt (halpha_pos (v (m + 1)))) hsq
    rw [← hdiv, Real.sqrt_sq (le_of_lt (hpos (v (m + 1))))]
  · intro hlam
    have hnorm_vec : ∀ m : ℤ,
        ‖S (hyperRangeVec T lam v m)‖ = ‖hyperRangeVec T lam v m‖ := by
      intro m
      rw [apply_hyperRangeVec hS hleft hv m, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hpos (v (m + 1)))]
      have hsq : (lam (v (m + 1)) * ‖hyperRangeVec T lam v (m + 1)‖) ^ 2 =
          ‖hyperRangeVec T lam v m‖ ^ 2 := by
        rw [mul_pow, hlam m,
          Real.sq_sqrt (div_nonneg (le_of_lt (halpha_pos (v m)))
            (le_of_lt (halpha_pos (v (m + 1))))),
          norm_hyperRangeVec_sq (hfin (v (m + 1))), norm_hyperRangeVec_sq (hfin (v m)),
          div_mul_cancel₀ _ (ne_of_gt (halpha_pos (v (m + 1))))]
      have hnn : 0 ≤ lam (v (m + 1)) * ‖hyperRangeVec T lam v (m + 1)‖ :=
        mul_nonneg (le_of_lt (hpos (v (m + 1)))) (norm_nonneg (hyperRangeVec T lam v (m + 1)))
      nlinarith [hnn, norm_nonneg (hyperRangeVec T lam v m)]
    refine AddMonoidHomClass.isometry_of_norm R fun x ↦ ?_
    change ‖S x.1‖ = ‖x.1‖
    let g : ℤ → L2 V := fun m ↦ (x.1 : V → ℂ) (v m) • hyperRangeVec T lam v m
    have hsum : HasSum g x.1 := hasSum_hyperrange_expansion hS hleft hv x.2
    have hsumS : HasSum (fun m : ℤ ↦ S (g m)) (S x.1) := hsum.map S S.continuous
    have hpart : ∀ F : Finset ℤ, ‖∑ m ∈ F, S (g m)‖ = ‖∑ m ∈ F, g m‖ := by
      intro F
      have hsq1 : ‖∑ m ∈ F, g m‖ ^ 2 = ∑ m ∈ F, ‖g m‖ ^ 2 := by
        refine norm_sum_sq_of_pairwise_inner_zero F g fun i _ j _ hij ↦ ?_
        dsimp only [g]
        rw [inner_smul_left, inner_smul_right, inner_hyperRangeVec_eq_zero hv hij,
          mul_zero, mul_zero]
      have hsq2 : ‖∑ m ∈ F, S (g m)‖ ^ 2 = ∑ m ∈ F, ‖S (g m)‖ ^ 2 := by
        refine norm_sum_sq_of_pairwise_inner_zero F (fun m ↦ S (g m)) fun i _ j _ hij ↦ ?_
        dsimp only [g]
        rw [map_smul, map_smul, apply_hyperRangeVec hS hleft hv i,
          apply_hyperRangeVec hS hleft hv j, smul_smul, smul_smul, inner_smul_left,
          inner_smul_right, inner_hyperRangeVec_eq_zero hv (by omega : i + 1 ≠ j + 1),
          mul_zero, mul_zero]
      have hterms : ∑ m ∈ F, ‖S (g m)‖ ^ 2 = ∑ m ∈ F, ‖g m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [g]
        rw [map_smul, norm_smul, norm_smul, hnorm_vec m]
      nlinarith [norm_nonneg (∑ m ∈ F, S (g m)), norm_nonneg (∑ m ∈ F, g m)]
    have ht1 : Tendsto (fun F : Finset ℤ ↦ ‖∑ m ∈ F, S (g m)‖) atTop (𝓝 ‖S x.1‖) :=
      (continuous_norm.continuousAt.tendsto).comp hsumS
    have ht2 : Tendsto (fun F : Finset ℤ ↦ ‖∑ m ∈ F, g m‖) atTop (𝓝 ‖x.1‖) :=
      (continuous_norm.continuousAt.tendsto).comp hsum
    exact tendsto_nhds_unique ht1 (ht2.congr fun F ↦ (hpart F).symm)

/-- When $\alpha_{\boldsymbol{\lambda}}(v) < \infty$ for all vertices, the restriction of `S`
to its hyper-range is an isometry if and only if
$\lambda_v = \sqrt{\alpha_{\boldsymbol{\lambda}}(\mathrm{par}(v)) /
\alpha_{\boldsymbol{\lambda}}(v)}$ for every vertex `v`. -/
theorem isometry_restrict_hyperrange_iff_forall_vertex
    (hS : IsWeightedShift T lam S) (hleft : S.IsLeftInvertible)
    (hfin : ∀ v : V, alpha T lam v < ⊤) :
    Isometry (S.restrict (fun _ hx ↦ S.mapsTo_hyperrange hx)) ↔
      ∀ v : V,
        lam v = Real.sqrt ((alpha T lam (T.par v)).toReal / (alpha T lam v).toReal) := by
  constructor
  · intro hiso u
    obtain ⟨p, hp, hp0⟩ := T.exists_bilateralPath u
    have hpath := (isometry_restrict_hyperrange_iff_forall_bilateralPath hS hleft hfin hp).mp hiso
    have hstep := hpath (-1)
    have hidx : (-1 : ℤ) + 1 = 0 := by omega
    have hpar : T.par u = p (-1) := by
      have h := (T.isBilateralPath_iff.mp hp) (-1)
      rwa [hidx, hp0] at h
    rw [hidx, hp0, ← hpar] at hstep
    exact hstep
  · intro hall
    obtain ⟨v₀⟩ := T.nonempty
    obtain ⟨p, hp, _⟩ := T.exists_bilateralPath v₀
    rw [isometry_restrict_hyperrange_iff_forall_bilateralPath hS hleft hfin hp]
    intro m
    have hpar : T.par (p (m + 1)) = p m := (T.isBilateralPath_iff.mp hp) m
    simpa only [hpar] using hall (p (m + 1))

/-- Main characterization of Wold-type decompositions for left-invertible weighted shifts on a
rootless directed tree. -/
theorem theorem_wold_type_decomposition
    {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}
    (hS : IsWeightedShift T lam S) (hleft : S.IsLeftInvertible) :
    HasWoldTypeDecomposition S ↔
      Xor
        (∀ v : V, alpha T lam v = ⊤ ∧ alpha T (cauchyDualWeights T lam S) v = ⊤)
        ((∀ v : V, alpha T lam v < ⊤) ∧
         (∀ v : V,
           lam v = Real.sqrt ((alpha T lam (T.par v)).toReal / (alpha T lam v).toReal)) ∧
         IsBalanced T S) := by
  obtain ⟨v₀⟩ := T.nonempty
  by_cases hA : IsAnalytic S
  · have htop : ∀ v : V, alpha T lam v = ⊤ := (isAnalytic_iff_alpha_eq_top hS hleft).mp hA
    have hnot2 : ¬ ((∀ v : V, alpha T lam v < ⊤) ∧
        (∀ v : V,
          lam v = Real.sqrt ((alpha T lam (T.par v)).toReal / (alpha T lam v).toReal)) ∧
        IsBalanced T S) := by
      rintro ⟨hlt, -⟩
      exact absurd (hlt v₀) (by rw [htop v₀]; exact lt_irrefl ⊤)
    have hdual_S : IsWeightedShift T (cauchyDualWeights T lam S) (cauchyDual S) :=
      hS.isWeightedShift_cauchyDual hleft
    have hdual_left : (cauchyDual S).IsLeftInvertible :=
      IsLeftInvertible.cauchyDual_isLeftInvertible hleft
    rw [hasWoldTypeDecomposition_iff_hasWanderingSubspaceProperty_of_isAnalytic hA,
      hasWanderingSubspaceProperty_iff_isAnalytic_cauchyDual hleft,
      isAnalytic_iff_alpha_eq_top hdual_S hdual_left]
    constructor
    · intro hdual
      exact Or.inl ⟨fun v ↦ ⟨htop v, hdual v⟩, hnot2⟩
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact fun v ↦ (h1 v).2
      · exact absurd h2 hnot2
  · have hfin : ∀ v : V, alpha T lam v < ⊤ := by
      have hnot : ¬ ∀ v : V, alpha T lam v = ⊤ :=
        fun hall ↦ hA ((isAnalytic_iff_alpha_eq_top hS hleft).mpr hall)
      push Not at hnot
      rcases hnot with ⟨v, hv⟩
      exact alpha_lt_top_forall_of_exists hS hleft (lt_top_iff_ne_top.mpr hv)
    have hnot1 : ¬ (∀ v : V, alpha T lam v = ⊤ ∧ alpha T (cauchyDualWeights T lam S) v = ⊤) := by
      intro h1
      exact absurd (hfin v₀) (by rw [(h1 v₀).1]; exact lt_irrefl ⊤)
    constructor
    · intro hW
      rcases hasWoldTypeDecomposition_iff.mp hW with ⟨hred, hiso, -, -, -⟩
      refine Or.inr ⟨⟨hfin, ?_, ?_⟩, hnot1⟩
      · exact (isometry_restrict_hyperrange_iff_forall_vertex hS hleft hfin).mp hiso
      · exact (isReducing_hyperrange_iff_isBalanced hS hleft hA).mp hred
    · rintro (⟨h1, _⟩ | ⟨⟨_, hlam, hbal⟩, _⟩)
      · exact absurd h1 hnot1
      · rw [hasWoldTypeDecomposition_iff]
        have hdecomp := wold_decomposition_of_isBalanced hS hleft hbal
        exact ⟨(isReducing_hyperrange_iff_isBalanced hS hleft hA).mpr hbal,
          (isometry_restrict_hyperrange_iff_forall_vertex hS hleft hfin).mpr hlam,
          IsLeftInvertible.surjective_restrict_hyperrange hleft,
          hdecomp.1, hdecomp.2.1⟩

/-- Existential and bilateral-path form of the Wold-type decomposition characterization for
left-invertible weighted shifts on a rootless directed tree. -/
theorem theorem_wold_type_decomposition_exists_path
    {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}
    (hS : IsWeightedShift T lam S) (hleft : S.IsLeftInvertible) :
    HasWoldTypeDecomposition S ↔
      Xor
        (∃ v : V, alpha T lam v = ⊤ ∧ alpha T (cauchyDualWeights T lam S) v = ⊤)
        ((∃ v : V, alpha T lam v < ⊤) ∧
         (∃ v : ℤ → V, T.IsBilateralPath v ∧
           ∀ m : ℤ,
             lam (v (m + 1)) =
               Real.sqrt ((alpha T lam (v m)).toReal / (alpha T lam (v (m + 1))).toReal)) ∧
         IsBalanced T S) := by
  obtain ⟨v₀⟩ := T.nonempty
  have hdual_S : IsWeightedShift T (cauchyDualWeights T lam S) (cauchyDual S) :=
    hS.isWeightedShift_cauchyDual hleft
  have hdual_left : (cauchyDual S).IsLeftInvertible :=
    IsLeftInvertible.cauchyDual_isLeftInvertible hleft
  have h1_iff :
      (∀ v : V, alpha T lam v = ⊤ ∧ alpha T (cauchyDualWeights T lam S) v = ⊤) ↔
        ∃ v : V, alpha T lam v = ⊤ ∧ alpha T (cauchyDualWeights T lam S) v = ⊤ := by
    constructor
    · intro hall
      exact ⟨v₀, hall v₀⟩
    · rintro ⟨v, hv1, hv2⟩ w
      refine ⟨?_, ?_⟩
      · by_contra hne
        exact absurd (alpha_lt_top_forall_of_exists hS hleft (lt_top_iff_ne_top.mpr hne) v)
          (by rw [hv1]; exact lt_irrefl ⊤)
      · by_contra hne
        exact absurd
          (alpha_lt_top_forall_of_exists hdual_S hdual_left (lt_top_iff_ne_top.mpr hne) v)
          (by rw [hv2]; exact lt_irrefl ⊤)
  have h2_iff :
      ((∀ v : V, alpha T lam v < ⊤) ∧
        (∀ v : V,
          lam v = Real.sqrt ((alpha T lam (T.par v)).toReal / (alpha T lam v).toReal)) ∧
        IsBalanced T S) ↔
      ((∃ v : V, alpha T lam v < ⊤) ∧
        (∃ v : ℤ → V, T.IsBilateralPath v ∧
          ∀ m : ℤ,
            lam (v (m + 1)) =
              Real.sqrt ((alpha T lam (v m)).toReal / (alpha T lam (v (m + 1))).toReal)) ∧
        IsBalanced T S) := by
    constructor
    · rintro ⟨hfin, hall, hbal⟩
      obtain ⟨p, hp, _⟩ := T.exists_bilateralPath v₀
      have hiso := (isometry_restrict_hyperrange_iff_forall_vertex hS hleft hfin).mpr hall
      have hpath := (isometry_restrict_hyperrange_iff_forall_bilateralPath hS hleft hfin hp).mp hiso
      exact ⟨⟨v₀, hfin v₀⟩, ⟨p, hp, hpath⟩, hbal⟩
    · rintro ⟨⟨v, hv⟩, ⟨p, hp, hpath⟩, hbal⟩
      have hfin : ∀ w : V, alpha T lam w < ⊤ := alpha_lt_top_forall_of_exists hS hleft hv
      have hiso :=
        (isometry_restrict_hyperrange_iff_forall_bilateralPath hS hleft hfin hp).mpr hpath
      have hall := (isometry_restrict_hyperrange_iff_forall_vertex hS hleft hfin).mp hiso
      exact ⟨hfin, hall, hbal⟩
  rw [theorem_wold_type_decomposition hS hleft]
  simp only [Xor, h1_iff, h2_iff]

end MainTheorem

/-! ### Norm-increasing $m$-concave weighted shifts with a finite generation -/

section MConcaveCorollary

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

private theorem l2_memℓp_of_summable_sq {α : Type*} {g : α → ℂ}
    (hg : Summable (fun v : α ↦ ‖g v‖ ^ 2)) : Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hg

private def mkIntShiftInv (γ : ℤ → ℝ) (hge : ∀ k : ℤ, 1 ≤ γ k) : L2 ℤ →L[ℂ] L2 ℤ :=
  let toL2 (f : L2 ℤ) : L2 ℤ :=
    ⟨fun n ↦ ((γ (n + 1))⁻¹ : ℂ) * (f : ℤ → ℂ) (n + 1), by
      refine l2_memℓp_of_summable_sq ?_
      have hf : Summable (fun n : ℤ ↦ ‖(f : ℤ → ℂ) n‖ ^ 2) := by
        have h := lp.memℓp f
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
        simpa using h
      have hshift : Summable (fun n : ℤ ↦ ‖(f : ℤ → ℂ) (n + 1)‖ ^ 2) :=
        (Equiv.addRight (1 : ℤ)).summable_iff.mpr hf
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hshift
      have hinv : ‖((γ (n + 1))⁻¹ : ℂ)‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le zero_lt_one (hge (n + 1)))]
        exact inv_le_one_of_one_le₀ (hge (n + 1))
      rw [norm_mul, mul_pow]
      have hinv_sq : ‖((γ (n + 1))⁻¹ : ℂ)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg ((γ (n + 1))⁻¹ : ℂ)]
      nlinarith [sq_nonneg ‖(f : ℤ → ℂ) (n + 1)‖]⟩
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' := fun f g ↦ by
        ext n
        change ((γ (n + 1))⁻¹ : ℂ) * ((f + g : L2 ℤ) : ℤ → ℂ) (n + 1) =
          (toL2 f : ℤ → ℂ) n + (toL2 g : ℤ → ℂ) n
        simp only [toL2, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext n
        change ((γ (n + 1))⁻¹ : ℂ) * ((c • f : L2 ℤ) : ℤ → ℂ) (n + 1) =
          c * (toL2 f : ℤ → ℂ) n
        simp only [toL2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    1
    (fun f ↦ by
      change ‖toL2 f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      have hsq : ‖toL2 f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have h1 : ‖toL2 f‖ ^ 2 = ∑' n : ℤ, ‖(toL2 f : ℤ → ℂ) n‖ ^ 2 := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (toL2 f)
        have h2 : ‖f‖ ^ 2 = ∑' n : ℤ, ‖(f : ℤ → ℂ) n‖ ^ 2 := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
        have hs1 : Summable (fun n : ℤ ↦ ‖(toL2 f : ℤ → ℂ) n‖ ^ 2) := by
          have h := lp.memℓp (toL2 f)
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
          simpa using h
        have hs2 : Summable (fun n : ℤ ↦ ‖(f : ℤ → ℂ) n‖ ^ 2) := by
          have h := lp.memℓp f
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
          simpa using h
        rw [h1, h2, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖(f : ℤ → ℂ) n‖ ^ 2)]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hs1
          ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hs2)
        change ‖((γ (n + 1))⁻¹ : ℂ) * (f : ℤ → ℂ) (n + 1)‖ ^ 2 ≤ ‖(f : ℤ → ℂ) (n + 1)‖ ^ 2
        have hinv : ‖((γ (n + 1))⁻¹ : ℂ)‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le zero_lt_one (hge (n + 1)))]
          exact inv_le_one_of_one_le₀ (hge (n + 1))
        rw [norm_mul, mul_pow]
        have hinv_sq : ‖((γ (n + 1))⁻¹ : ℂ)‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg ((γ (n + 1))⁻¹ : ℂ)]
        nlinarith [sq_nonneg ‖(f : ℤ → ℂ) (n + 1)‖]
      nlinarith [norm_nonneg (toL2 f), norm_nonneg f])

private theorem mkIntShiftInv_apply (γ : ℤ → ℝ) (hge : ∀ k : ℤ, 1 ≤ γ k) (f : L2 ℤ) (n : ℤ) :
    (mkIntShiftInv γ hge f : ℤ → ℂ) n = ((γ (n + 1))⁻¹ : ℂ) * (f : ℤ → ℂ) (n + 1) := by
  rfl

/-- Every norm-increasing $m$-concave weighted shift (`1 ≤ m`) on a rootless directed tree with
at least one finite generation is an isometry. -/
theorem isometry_of_isNormIncreasing_isMConcave_of_finite_generation
    {m : ℕ} (hm : 1 ≤ m) (hS : IsWeightedShift T lam S)
    (hNI : IsNormIncreasing S) (hC : IsMConcave m S)
    {v₀ : V} (hfin : (T.generation v₀).Finite) :
    Isometry S := by
  have hleft : S.IsLeftInvertible := hNI.isLeftInvertible
  have halpha_fin : alpha T lam v₀ < ⊤ := (alpha_lt_top_of_finite_generation hfin).2.2
  have hnon : ¬ IsAnalytic S := fun hA ↦
    absurd halpha_fin (by rw [(isAnalytic_iff_alpha_eq_top hS hleft).mp hA v₀]; exact lt_irrefl ⊤)
  have hred : S.hyperrange.IsReducing (S : Module.End ℂ (L2 V)) :=
    (isReducing_hyperrange_of_isNormIncreasing_isMConcave hm hNI hC).1
  have hbal : IsBalanced T S := (isReducing_hyperrange_iff_isBalanced hS hleft hnon).mp hred
  rw [hS.isometry_iff]
  intro u
  obtain ⟨v, hv, hv0⟩ := T.exists_bilateralPath u
  let γ : ℤ → ℝ := fun k ↦ ‖S (basisVec (v (k - 1)))‖
  have hγ_ge : ∀ k : ℤ, 1 ≤ γ k := fun k ↦ (hS.isNormIncreasing_iff.mp hNI) (v (k - 1))
  have hγ_pos : ∀ k : ℤ, 0 < γ k := fun k ↦ lt_of_lt_of_le zero_lt_one (hγ_ge k)
  have hbdd : ∀ n : ℤ, Summable (fun k : intTree.chi n ↦ (γ k.1) ^ 2) ∧
      (∑' k : intTree.chi n, (γ k.1) ^ 2) ≤ ‖S‖ ^ 2 := by
    intro n
    have hchi : intTree.chi n = {n + 1} := intTree_chi n
    have hfin_chi : Finite (intTree.chi n) := by
      rw [hchi]
      exact Set.finite_singleton (n + 1) |>.to_subtype
    refine ⟨Summable.of_finite, ?_⟩
    have hsingle : (∑' k : intTree.chi n, (γ k.1) ^ 2) = (γ (n + 1)) ^ 2 := by
      have hmem : n + 1 ∈ intTree.chi n := by simp [hchi]
      rw [tsum_eq_single ⟨n + 1, hmem⟩]
      rintro ⟨k, hk⟩ hne
      rw [hchi, Set.mem_singleton_iff] at hk
      exact absurd (Subtype.ext hk) hne
    rw [hsingle]
    have hle : γ (n + 1) ≤ ‖S‖ := by
      simpa [γ, norm_basisVec] using S.le_opNorm (basisVec (v ((n + 1) - 1)))
    exact pow_le_pow_left₀ (le_of_lt (hγ_pos (n + 1))) hle 2
  let Sγ : L2 ℤ →L[ℂ] L2 ℤ := mkWeightedShift intTree γ hγ_pos (sq_nonneg ‖S‖) hbdd
  have hSγ : IsWeightedShift intTree γ Sγ :=
    isWeightedShift_mkWeightedShift intTree γ hγ_pos (sq_nonneg ‖S‖) hbdd
  have hSγ_basis : ∀ n : ℤ, Sγ (basisVec n) = (‖S (basisVec (v n))‖ : ℂ) • basisVec (n + 1) := by
    intro n
    ext k
    rw [(isWeightedShift_iff.mp hSγ).2 (basisVec n) k, intTree_par, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    by_cases hk : k = n + 1
    · subst hk
      have hsub : n + 1 - 1 = n := by omega
      simp [γ, hsub, basisVec_apply_self]
    · have h1 : k - 1 ≠ n := by omega
      rw [basisVec_apply_of_ne h1, basisVec_apply_of_ne hk, mul_zero, mul_zero]
  have hnorm_pow : ∀ (k : ℕ) (n : ℤ), ‖(Sγ ^ k) (basisVec n)‖ = ‖(S ^ k) (basisVec (v n))‖ := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have hL : ‖(Sγ ^ (k + 1)) (basisVec n)‖ =
          ‖S (basisVec (v n))‖ * ‖(S ^ k) (basisVec (v (n + 1)))‖ := by
        have hstep : (Sγ ^ (k + 1)) (basisVec n) = (Sγ ^ k) (Sγ (basisVec n)) := by
          rw [pow_succ]; rfl
        rw [hstep, hSγ_basis n, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), ih (n + 1)]
      have hR : ‖(S ^ (k + 1)) (basisVec (v n))‖ ^ 2 =
          (‖S (basisVec (v n))‖ * ‖(S ^ k) (basisVec (v (n + 1)))‖) ^ 2 := by
        rw [norm_pow_succ_basisVec_sq_eq hS k (v n), mul_pow]
        have hterm : ∀ w : T.chi (v n),
            (lam w.1) ^ 2 * ‖(S ^ k) (basisVec w.1)‖ ^ 2 =
              (lam w.1) ^ 2 * ‖(S ^ k) (basisVec (v (n + 1)))‖ ^ 2 := by
          intro w
          have hsg : T.sameGen w.1 (v (n + 1)) :=
            T.sameGen_of_par_eq ((T.mem_chi_iff.mp w.2).trans
              ((T.isBilateralPath_iff.mp hv) n).symm)
          rw [IsBalanced.norm_pow_basisVec_eq hS hbal hsg k]
        simp_rw [hterm]
        rw [tsum_mul_right, ← hS.norm_basisVec_sq (v n)]
      rw [hL]
      nlinarith [norm_nonneg ((S ^ (k + 1)) (basisVec (v n))),
        mul_nonneg (norm_nonneg (S (basisVec (v n))))
          (norm_nonneg ((S ^ k) (basisVec (v (n + 1)))))]
  have hNIγ : IsNormIncreasing Sγ := by
    rw [hSγ.isNormIncreasing_iff]
    intro n
    have h1 := hnorm_pow 1 n
    rw [pow_one, pow_one] at h1
    rw [h1]
    exact (hS.isNormIncreasing_iff.mp hNI) (v n)
  have hCγ : IsMConcave m Sγ := by
    rw [hSγ.isMConcave_iff_basisVec m]
    intro n
    have hCn := (hS.isMConcave_iff_basisVec m).mp hC (v n)
    have hterm :
        ∀ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(Sγ ^ k) (basisVec n)‖ ^ 2 =
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) (basisVec (v n))‖ ^ 2 := by
      intro k _
      rw [hnorm_pow k n]
    rwa [Finset.sum_congr rfl hterm]
  let Tγ : L2 ℤ →L[ℂ] L2 ℤ := mkIntShiftInv γ hγ_ge
  have hUγ : IsUnit Sγ := by
    refine ⟨⟨Sγ, Tγ, ?_, ?_⟩, rfl⟩
    · ext f k
      change (Sγ (Tγ f) : ℤ → ℂ) k = (f : ℤ → ℂ) k
      rw [(isWeightedShift_iff.mp hSγ).2 (Tγ f) k, intTree_par, mkIntShiftInv_apply]
      have hidx : k - 1 + 1 = k := by omega
      rw [hidx, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt (hγ_pos k)), Complex.ofReal_one, one_mul]
    · ext f n
      change (Tγ (Sγ f) : ℤ → ℂ) n = (f : ℤ → ℂ) n
      rw [mkIntShiftInv_apply, (isWeightedShift_iff.mp hSγ).2 f (n + 1), intTree_par]
      have hidx : n + 1 - 1 = n := by omega
      rw [hidx, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt (hγ_pos (n + 1))), Complex.ofReal_one, one_mul]
  have hisoγ : Isometry Sγ := isometry_of_isUnit_isNormIncreasing_isMConcave hm hUγ hNIγ hCγ
  have h0 := (hSγ.isometry_iff.mp hisoγ) 0
  have h1 := hnorm_pow 1 0
  rw [pow_one, pow_one, hv0] at h1
  exact h1.symm.trans h0

end MConcaveCorollary

end Papers.arxiv_2501_01296
