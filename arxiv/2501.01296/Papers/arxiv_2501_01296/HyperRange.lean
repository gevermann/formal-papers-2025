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

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2501_01296.Defs
public import Papers.arxiv_2501_01296.OperatorBasics
public import Papers.arxiv_2501_01296.TreeGraph
public import Papers.arxiv_2501_01296.WeightedShift
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Structure of the Hyper-Range for Left-Invertible Weighted Shifts

This module characterizes the ranges of powers $S_{\boldsymbol{\lambda}}^n$ and the hyper-range
$S_{\boldsymbol{\lambda}}^\infty(\ell^2(V))$ for a left-invertible weighted shift on a rootless
directed tree, constructs the orthogonal spanning vectors $g_{m, \mathfrak{v}}$ along any
bilateral path $\mathfrak{v}$, computes the action of $S_{\boldsymbol{\lambda}}$ on them, and
establishes the analytic / infinite-dimensional dichotomy. All results are proved under standard
Lean axioms.

## Main declarations

* Range and hyper-range characterizations:
  `mem_range_pow_iff_const_on_chiIter`, `mem_hyperrange_iff_const_on_chiIter`,
  `range_pow_eq_setOf_const_on_chiIter`, `hyperrange_eq_setOf_const_on_chiIter`.
* Hyper-range basis vectors and their basic API:
  `hyperRangeVec`, `hyperRangeVec_eq_zero_of_alpha_eq_top`,
  `hyperRangeVec_apply_of_mem_annulus`, `hyperRangeVec_apply_of_not_mem_generation`,
  `hyperRangeVec_apply_self`, `norm_hyperRangeVec_sq`, `hyperRangeVec_ne_zero_iff`,
  `inner_hyperRangeVec_eq_zero`.
* Structure of the hyper-range and shift action:
  `hyperRangeVec_mem_hyperrange`, `pairwise_isOrtho_span_hyperRangeVec`,
  `hasSum_hyperrange_expansion`, `hyperrange_eq_iSup_span_hyperRangeVec`,
  `apply_hyperRangeVec`.
* Path propagation and path independence:
  `alpha_lt_top_forall_bilateralPath`, `hyperrange_eq_of_two_bilateralPaths`.
* Dichotomy between analyticity and infinite-dimensional hyper-range:
  `alpha_lt_top_forall_of_exists`, `isAnalytic_iff_alpha_eq_top`,
  `not_finiteDimensional_hyperrange_iff_alpha_lt_top`, `hyperrange_dichotomy`.

## Source correspondence

Corresponds to Section 3 (`Structure of hyper-range`: Definition `(3.1)`, Theorem 3.1,
Lemma 3.2, Remark 3.3, and Corollary 3.4) of Sameer Chavan and Shailesh Trivedi, *Wold-type
decomposition for left-invertible weighted shifts on a rootless directed tree*,
`arXiv:2501.01296`.

## Formalization Notes

None in the statements of this module.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2501_01296

/-! ### Private $\ell^2$ and tree partition helpers -/

section Helpers

variable {V : Type*}

private theorem l2_summable_norm_sq (f : L2 V) :
    Summable (fun v : V ↦ ‖(f : V → ℂ) v‖ ^ 2) := by
  have h := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
  simpa using h

private theorem l2_norm_sq_eq_tsum (f : L2 V) :
    ‖f‖ ^ 2 = ∑' v : V, ‖(f : V → ℂ) v‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa using h

private theorem l2_memℓp_of_summable_sq {g : V → ℂ}
    (hg : Summable (fun v : V ↦ ‖g v‖ ^ 2)) : Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hg

private theorem l2_inner_eq_tsum (f g : L2 V) :
    ⟪f, g⟫_ℂ = ∑' v : V, starRingEnd ℂ ((f : V → ℂ) v) * (g : V → ℂ) v := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun v ↦ ?_
  simp [mul_comm]

private theorem exists_mem_chiIter (T : RootlessDirectedTree V) (n : ℕ) (v : V) :
    ∃ u : V, u ∈ T.chiIter n v := by
  induction n generalizing v with
  | zero => exact ⟨v, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := T.leafless v
    obtain ⟨u, hu⟩ := ih w
    refine ⟨u, ?_⟩
    rw [T.mem_chiIter_iff] at hu ⊢
    rw [T.parIter_succ', hu, hw]

private def chiIterEquivFiber (T : RootlessDirectedTree V) (n : ℕ) (v : V) :
    T.chiIter n v ≃ {u : V // T.parIter n u = v} where
  toFun u := ⟨u.1, T.mem_chiIter_iff.mp u.2⟩
  invFun u := ⟨u.1, T.mem_chiIter_iff.mpr u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sigmaChiIterEquiv (T : RootlessDirectedTree V) (n : ℕ) :
    (Σ v : V, T.chiIter n v) ≃ V :=
  (Equiv.sigmaCongrRight (chiIterEquivFiber T n)).trans (Equiv.sigmaFiberEquiv (T.parIter n))

private theorem annulus_index_unique (T : RootlessDirectedTree V) {w u : V} {m n : ℕ}
    (hm : u ∈ T.annulus w m) (hn : u ∈ T.annulus w n) : m = n := by
  by_contra hne
  exact Set.disjoint_left.mp (T.pairwise_disjoint_annulus w hne) hm hn

private theorem generation_index_unique (T : RootlessDirectedTree V) {v : ℤ → V}
    (hv : T.IsBilateralPath v) {u : V} {m k : ℤ}
    (hm : u ∈ T.generation (v m)) (hk : u ∈ T.generation (v k)) : m = k := by
  by_contra hne
  exact Set.disjoint_left.mp (T.pairwise_disjoint_generation_bilateralPath hv hne) hm hk

private theorem norm_ofReal_div_sq (a b : ℝ) :
    ‖(a : ℂ) / (b : ℂ)‖ ^ 2 = (a / b) ^ 2 := by
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private def sigmaAnnulusEquiv (T : RootlessDirectedTree V) (w : V) :
    (Σ n : ℕ, T.annulus w n) ≃ T.generation w where
  toFun p :=
    ⟨p.2.1, by rw [T.generation_eq_iUnion_annulus w]; exact Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩
  invFun u := by
    have hu : ∃ n : ℕ, u.1 ∈ T.annulus w n :=
      Set.mem_iUnion.mp ((T.generation_eq_iUnion_annulus w) ▸ u.2)
    exact ⟨hu.choose, ⟨u.1, hu.choose_spec⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨u, hu⟩⟩
    have hex : ∃ k : ℕ, u ∈ T.annulus w k := ⟨n, hu⟩
    have hidx : hex.choose = n := annulus_index_unique T hex.choose_spec hu
    refine Sigma.ext hidx ?_
    subst hidx
    rfl
  right_inv u := by
    ext
    rfl

private def sigmaGenEquiv (T : RootlessDirectedTree V) {v : ℤ → V} (hv : T.IsBilateralPath v) :
    (Σ m : ℤ, T.generation (v m)) ≃ V where
  toFun p := p.2.1
  invFun u := by
    have hu : ∃ m : ℤ, u ∈ T.generation (v m) := by
      have h : u ∈ (Set.univ : Set V) := Set.mem_univ u
      rw [T.univ_eq_iUnion_generation_bilateralPath hv, Set.mem_iUnion] at h
      exact h
    exact ⟨hu.choose, ⟨u, hu.choose_spec⟩⟩
  left_inv p := by
    rcases p with ⟨m, ⟨u, hu⟩⟩
    have hex : ∃ k : ℤ, u ∈ T.generation (v k) := ⟨m, hu⟩
    have hidx : hex.choose = m := generation_index_unique T hv hex.choose_spec hu
    refine Sigma.ext hidx ?_
    subst hidx
    rfl
  right_inv _ := rfl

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

private theorem l2_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → L2 V) (u : V) :
    ((∑ i ∈ s, f i : L2 V) : V → ℂ) u = ∑ i ∈ s, (f i : V → ℂ) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

end Helpers

/-! ### Ranges of powers and the hyper-range -/

section RangeCharacterization

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- For a left-invertible weighted shift `S` and `n ≥ 1`, a vector `f ∈ ℓ²(V)` lies in the range
of `S ^ n` if and only if `u ↦ f(u) / λ^{(n)}(u)` is constant on every descendant set
$\mathrm{Chi}^{\langle n \rangle}(v)$. -/
theorem mem_range_pow_iff_const_on_chiIter (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {n : ℕ} (_hn : 1 ≤ n) (f : L2 V) :
    f ∈ LinearMap.range ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) ↔
      ∀ v : V, ∀ u₁ ∈ T.chiIter n v, ∀ u₂ ∈ T.chiIter n v,
        (f : V → ℂ) u₁ / (weightProd T lam n u₁ : ℂ) =
          (f : V → ℂ) u₂ / (weightProd T lam n u₂ : ℂ) := by
  have hpos : ∀ u : V, 0 < lam u := (isWeightedShift_iff.mp hS).1
  constructor
  · rintro ⟨g, rfl⟩ v u₁ hu₁ u₂ hu₂
    have h1 : T.parIter n u₁ = v := T.mem_chiIter_iff.mp hu₁
    have h2 : T.parIter n u₂ = v := T.mem_chiIter_iff.mp hu₂
    have hw1 : (weightProd T lam n u₁ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (weightProd_pos hpos n u₁))
    have hw2 : (weightProd T lam n u₂ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (weightProd_pos hpos n u₂))
    change (((S ^ n) g : L2 V) : V → ℂ) u₁ / (weightProd T lam n u₁ : ℂ) =
      (((S ^ n) g : L2 V) : V → ℂ) u₂ / (weightProd T lam n u₂ : ℂ)
    rw [hS.pow_apply n g u₁, hS.pow_apply n g u₂, h1, h2,
      mul_div_cancel_left₀ _ hw1, mul_div_cancel_left₀ _ hw2]
  · intro hf
    let rep : V → V := fun v ↦ (exists_mem_chiIter T n v).choose
    have hrep : ∀ v : V, rep v ∈ T.chiIter n v := fun v ↦ (exists_mem_chiIter T n v).choose_spec
    let gfun : V → ℂ := fun v ↦ (f : V → ℂ) (rep v) / (weightProd T lam n (rep v) : ℂ)
    have hgfun_eq : ∀ u : V,
        (f : V → ℂ) u = (weightProd T lam n u : ℂ) * gfun (T.parIter n u) := by
      intro u
      have hu : u ∈ T.chiIter n (T.parIter n u) := T.mem_chiIter_iff.mpr rfl
      have hconst := hf (T.parIter n u) u hu (rep (T.parIter n u)) (hrep (T.parIter n u))
      have hw : (weightProd T lam n u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (weightProd_pos hpos n u))
      dsimp only [gfun]
      rw [← hconst, mul_div_cancel₀ _ hw]
    obtain ⟨c, hc, hbound⟩ := IsLeftInvertible.exists_lower_bound (IsLeftInvertible.pow hleft n)
    have hnorm_ge : ∀ v : V, c ≤ ‖(S ^ n) (basisVec v)‖ := fun v ↦ by
      simpa [norm_basisVec] using hbound (basisVec v)
    have h_enn : ENNReal.ofReal (c ^ 2) * ∑' v : V, ENNReal.ofReal (‖gfun v‖ ^ 2) ≤
        ENNReal.ofReal (‖f‖ ^ 2) := by
      calc ENNReal.ofReal (c ^ 2) * ∑' v : V, ENNReal.ofReal (‖gfun v‖ ^ 2)
          = ∑' v : V, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖gfun v‖ ^ 2) :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' v : V, ENNReal.ofReal (‖(S ^ n) (basisVec v)‖ ^ 2) *
              ENNReal.ofReal (‖gfun v‖ ^ 2) := by
            refine tsum_le_tsum (Pi.le_def.mpr fun v ↦ ?_)
            gcongr
            exact hnorm_ge v
        _ = ∑' v : V, ∑' u : T.chiIter n v, ENNReal.ofReal (‖(f : V → ℂ) u.1‖ ^ 2) := by
            refine tsum_congr fun v ↦ ?_
            rw [hS.norm_pow_basisVec_sq n v,
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hS.summable_weightProd_sq n v),
              ← ENNReal.tsum_mul_right]
            refine tsum_congr fun u ↦ ?_
            have hp : T.parIter n u.1 = v := T.mem_chiIter_iff.mp u.2
            have hfu : ‖(f : V → ℂ) u.1‖ ^ 2 = (weightProd T lam n u.1) ^ 2 * ‖gfun v‖ ^ 2 := by
              rw [hgfun_eq u.1, hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            rw [hfu, ENNReal.ofReal_mul (sq_nonneg _)]
        _ = ∑' p : (Σ v : V, T.chiIter n v), ENNReal.ofReal (‖(f : V → ℂ) p.2.1‖ ^ 2) := by
            rw [tsum_sigma']
        _ = ∑' u : V, ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2) :=
            (sigmaChiIterEquiv T n).tsum_eq (fun u ↦ ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2))
        _ = ENNReal.ofReal (‖f‖ ^ 2) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (l2_summable_norm_sq f),
              ← l2_norm_sq_eq_tsum f]
    have hc2_ne : ENNReal.ofReal (c ^ 2) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc))
    have htsum_ne : ∑' v : V, ENNReal.ofReal (‖gfun v‖ ^ 2) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top hc2_ne] at h_enn
      exact absurd (top_le_iff.mp h_enn) ENNReal.ofReal_ne_top
    have hsum_g : Summable (fun v : V ↦ ‖gfun v‖ ^ 2) :=
      (ENNReal.summable_toReal htsum_ne).congr fun v ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    refine ⟨⟨gfun, l2_memℓp_of_summable_sq hsum_g⟩, ?_⟩
    ext u
    change (((S ^ n) ⟨gfun, l2_memℓp_of_summable_sq hsum_g⟩ : L2 V) : V → ℂ) u = (f : V → ℂ) u
    rw [hS.pow_apply n _ u]
    exact (hgfun_eq u).symm

/-- Set-level description of the range of `S ^ n` for `n ≥ 1`. -/
theorem range_pow_eq_setOf_const_on_chiIter (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {n : ℕ} (hn : 1 ≤ n) :
    ((LinearMap.range ((S ^ n : L2 V →L[ℂ] L2 V) : L2 V →ₗ[ℂ] L2 V) : Submodule ℂ (L2 V)) :
        Set (L2 V)) =
      {f : L2 V | ∀ v : V, ∀ u₁ ∈ T.chiIter n v, ∀ u₂ ∈ T.chiIter n v,
        (f : V → ℂ) u₁ / (weightProd T lam n u₁ : ℂ) =
          (f : V → ℂ) u₂ / (weightProd T lam n u₂ : ℂ)} := by
  ext f
  exact mem_range_pow_iff_const_on_chiIter hS hleft hn f

/-- A vector `f ∈ ℓ²(V)` belongs to the hyper-range of a left-invertible weighted shift `S` if
and only if `u ↦ f(u) / λ^{(n)}(u)` is constant on every $\mathrm{Chi}^{\langle n \rangle}(v)$
for every `n ≥ 1` and `v ∈ V`. -/
theorem mem_hyperrange_iff_const_on_chiIter (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) (f : L2 V) :
    f ∈ S.hyperrange ↔
      ∀ n : ℕ, 1 ≤ n → ∀ v : V, ∀ u₁ ∈ T.chiIter n v, ∀ u₂ ∈ T.chiIter n v,
        (f : V → ℂ) u₁ / (weightProd T lam n u₁ : ℂ) =
          (f : V → ℂ) u₂ / (weightProd T lam n u₂ : ℂ) := by
  rw [ContinuousLinearMap.mem_hyperrange_iff]
  constructor
  · intro hf n hn
    exact (mem_range_pow_iff_const_on_chiIter hS hleft hn f).mp (hf n)
  · intro hf n
    cases n with
    | zero => exact ⟨f, by simp⟩
    | succ k =>
      exact (mem_range_pow_iff_const_on_chiIter hS hleft (Nat.succ_pos k) f).mpr
        (hf (k + 1) (Nat.succ_pos k))

/-- Set-level description of the hyper-range of a left-invertible weighted shift `S`. -/
theorem hyperrange_eq_setOf_const_on_chiIter (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) :
    (S.hyperrange : Set (L2 V)) =
      {f : L2 V | ∀ n : ℕ, 1 ≤ n → ∀ v : V, ∀ u₁ ∈ T.chiIter n v, ∀ u₂ ∈ T.chiIter n v,
        (f : V → ℂ) u₁ / (weightProd T lam n u₁ : ℂ) =
          (f : V → ℂ) u₂ / (weightProd T lam n u₂ : ℂ)} := by
  ext f
  exact mem_hyperrange_iff_const_on_chiIter hS hleft f

end RangeCharacterization

/-! ### Hyper-range spanning vectors $g_{m, \mathfrak{v}}$ -/

section HyperRangeVec

variable {V : Type*}

private def hyperRangeFun (T : RootlessDirectedTree V) (lam : V → ℝ) (w : V) (u : V) : ℂ := by
  classical
  exact if h : u ∈ T.generation w then
    let n : ℕ := (Set.mem_iUnion.mp (T.generation_eq_iUnion_annulus w ▸ h)).choose
    (weightProd T lam n u / weightProd T lam n w : ℂ)
  else
    0

private theorem hyperRangeFun_of_mem_annulus (T : RootlessDirectedTree V) (lam : V → ℝ)
    {w u : V} {n : ℕ} (hu : u ∈ T.annulus w n) :
    hyperRangeFun T lam w u = (weightProd T lam n u / weightProd T lam n w : ℂ) := by
  classical
  have hgen : u ∈ T.generation w := by
    rw [T.generation_eq_iUnion_annulus w]
    exact Set.mem_iUnion.mpr ⟨n, hu⟩
  unfold hyperRangeFun
  simp only [hgen, ↓reduceDIte]
  have hidx : (Set.mem_iUnion.mp (T.generation_eq_iUnion_annulus w ▸ hgen)).choose = n :=
    annulus_index_unique T
      (Set.mem_iUnion.mp (T.generation_eq_iUnion_annulus w ▸ hgen)).choose_spec hu
  rw [hidx]

private theorem hyperRangeFun_of_not_mem_generation (T : RootlessDirectedTree V) (lam : V → ℝ)
    {w u : V} (hu : u ∉ T.generation w) :
    hyperRangeFun T lam w u = 0 := by
  classical
  unfold hyperRangeFun
  simp only [hu, ↓reduceDIte]

private theorem tsum_ennreal_norm_sq_hyperRangeFun (T : RootlessDirectedTree V) (lam : V → ℝ)
    (w : V) :
    (∑' u : V, ENNReal.ofReal (‖hyperRangeFun T lam w u‖ ^ 2)) = alpha T lam w := by
  have hsupp : Function.support (fun u : V ↦ ENNReal.ofReal (‖hyperRangeFun T lam w u‖ ^ 2)) ⊆
      T.generation w := by
    intro u hu
    by_contra hnot
    apply hu
    dsimp only
    rw [hyperRangeFun_of_not_mem_generation T lam hnot, norm_zero, zero_pow two_ne_zero,
      ENNReal.ofReal_zero]
  rw [← tsum_subtype_eq_of_support_subset hsupp,
    ← (sigmaAnnulusEquiv T w).tsum_eq, tsum_sigma', alpha_def]
  refine tsum_congr fun n ↦ tsum_congr fun u ↦ ?_
  change ENNReal.ofReal (‖hyperRangeFun T lam w u.1‖ ^ 2) =
    ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n w) ^ 2)
  rw [hyperRangeFun_of_mem_annulus T lam u.2, norm_ofReal_div_sq]

private theorem summable_norm_sq_hyperRangeFun (T : RootlessDirectedTree V) (lam : V → ℝ)
    {w : V} (hfin : alpha T lam w < ⊤) :
    Summable (fun u : V ↦ ‖hyperRangeFun T lam w u‖ ^ 2) := by
  have hne : ∑' u : V, ENNReal.ofReal (‖hyperRangeFun T lam w u‖ ^ 2) ≠ ⊤ := by
    rw [tsum_ennreal_norm_sq_hyperRangeFun T lam w]
    exact ne_of_lt hfin
  exact (ENNReal.summable_toReal hne).congr fun u ↦ ENNReal.toReal_ofReal (sq_nonneg _)

/-- The hyper-range vector $g_{m, \mathfrak{v}} \in \ell^2(V)$ associated with index `m` along a
sequence `v : ℤ → V`: equal to $\sum_{n=0}^\infty \sum_{u \in A(v_m, n)}
(\lambda^{(n)}(u) / \lambda^{(n)}(v_m)) e_u$ when $\alpha_{\boldsymbol{\lambda}}(v_m) < \infty$,
and `0` otherwise. -/
def hyperRangeVec (T : RootlessDirectedTree V) (lam : V → ℝ) (v : ℤ → V) (m : ℤ) : L2 V := by
  classical
  exact if hfin : alpha T lam (v m) < ⊤ then
    ⟨hyperRangeFun T lam (v m), l2_memℓp_of_summable_sq (summable_norm_sq_hyperRangeFun T lam hfin)⟩
  else
    0

/-- When $\alpha_{\boldsymbol{\lambda}}(v_m) = \infty$, the vector $g_{m, \mathfrak{v}}$ is `0`. -/
theorem hyperRangeVec_eq_zero_of_alpha_eq_top {T : RootlessDirectedTree V} {lam : V → ℝ}
    {v : ℤ → V} {m : ℤ} (htop : alpha T lam (v m) = ⊤) :
    hyperRangeVec T lam v m = 0 := by
  classical
  have hnot : ¬ alpha T lam (v m) < ⊤ := by rw [htop]; exact lt_irrefl ⊤
  unfold hyperRangeVec
  simp only [hnot, ↓reduceDIte]

/-- Coordinate value of $g_{m, \mathfrak{v}}$ on the annulus $A(v_m, n)$ when
$\alpha_{\boldsymbol{\lambda}}(v_m) < \infty$. -/
theorem hyperRangeVec_apply_of_mem_annulus {T : RootlessDirectedTree V} {lam : V → ℝ}
    {v : ℤ → V} {m : ℤ} (hfin : alpha T lam (v m) < ⊤) {n : ℕ} {u : V}
    (hu : u ∈ T.annulus (v m) n) :
    (hyperRangeVec T lam v m : V → ℂ) u =
      (weightProd T lam n u / weightProd T lam n (v m) : ℂ) := by
  classical
  unfold hyperRangeVec
  simp only [hfin, ↓reduceDIte]
  exact hyperRangeFun_of_mem_annulus T lam hu

/-- The vector $g_{m, \mathfrak{v}}$ vanishes outside the generation $\mathscr{G}_{v_m}$. -/
theorem hyperRangeVec_apply_of_not_mem_generation {T : RootlessDirectedTree V} {lam : V → ℝ}
    {v : ℤ → V} {m : ℤ} {u : V} (hu : u ∉ T.generation (v m)) :
    (hyperRangeVec T lam v m : V → ℂ) u = 0 := by
  classical
  unfold hyperRangeVec
  split_ifs with hfin
  · exact hyperRangeFun_of_not_mem_generation T lam hu
  · simp

/-- When $\alpha_{\boldsymbol{\lambda}}(v_m) < \infty$, the coordinate of $g_{m, \mathfrak{v}}$ at
$v_m$ equals `1`. -/
theorem hyperRangeVec_apply_self {T : RootlessDirectedTree V} {lam : V → ℝ}
    {v : ℤ → V} {m : ℤ} (hfin : alpha T lam (v m) < ⊤) :
    (hyperRangeVec T lam v m : V → ℂ) (v m) = 1 := by
  have h0 : v m ∈ T.annulus (v m) 0 := by simp
  rw [hyperRangeVec_apply_of_mem_annulus hfin h0]
  simp

/-- Squared norm identity $\|g_{m, \mathfrak{v}}\|^2 = \alpha_{\boldsymbol{\lambda}}(v_m)$ when
$\alpha_{\boldsymbol{\lambda}}(v_m) < \infty$. -/
theorem norm_hyperRangeVec_sq {T : RootlessDirectedTree V} {lam : V → ℝ}
    {v : ℤ → V} {m : ℤ} (hfin : alpha T lam (v m) < ⊤) :
    ‖hyperRangeVec T lam v m‖ ^ 2 = (alpha T lam (v m)).toReal := by
  classical
  have hcoe : ∀ u : V, (hyperRangeVec T lam v m : V → ℂ) u = hyperRangeFun T lam (v m) u := by
    intro u
    unfold hyperRangeVec
    simp only [hfin, ↓reduceDIte]
  rw [l2_norm_sq_eq_tsum]
  simp_rw [hcoe]
  have hsum := summable_norm_sq_hyperRangeFun T lam hfin
  have hof := ENNReal.ofReal_tsum_of_nonneg (fun u ↦ sq_nonneg ‖hyperRangeFun T lam (v m) u‖) hsum
  rw [tsum_ennreal_norm_sq_hyperRangeFun T lam (v m)] at hof
  have hto := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] at hto

/-- The vector $g_{m, \mathfrak{v}}$ is nonzero if and only if
$\alpha_{\boldsymbol{\lambda}}(v_m) < \infty$. -/
theorem hyperRangeVec_ne_zero_iff {T : RootlessDirectedTree V} {lam : V → ℝ}
    {v : ℤ → V} {m : ℤ} :
    hyperRangeVec T lam v m ≠ 0 ↔ alpha T lam (v m) < ⊤ := by
  constructor
  · intro hne
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    exact hne (hyperRangeVec_eq_zero_of_alpha_eq_top hnot)
  · intro hfin hzero
    have h1 := hyperRangeVec_apply_self hfin
    rw [hzero] at h1
    simp at h1

/-- Along any bilateral path, the vectors $g_{m, \mathfrak{v}}$ are pairwise orthogonal. -/
theorem inner_hyperRangeVec_eq_zero {T : RootlessDirectedTree V} {lam : V → ℝ}
    {v : ℤ → V} (hv : T.IsBilateralPath v) {m k : ℤ} (hmk : m ≠ k) :
    ⟪hyperRangeVec T lam v m, hyperRangeVec T lam v k⟫_ℂ = 0 := by
  rw [l2_inner_eq_tsum]
  have hdisj := T.pairwise_disjoint_generation_bilateralPath hv hmk
  have hzero : (fun u : V ↦
      starRingEnd ℂ ((hyperRangeVec T lam v m : V → ℂ) u) *
        (hyperRangeVec T lam v k : V → ℂ) u) = fun _ ↦ 0 := by
    funext u
    by_cases hm : u ∈ T.generation (v m)
    · have hk : u ∉ T.generation (v k) := Set.disjoint_left.mp hdisj hm
      rw [hyperRangeVec_apply_of_not_mem_generation hk, mul_zero]
    · rw [hyperRangeVec_apply_of_not_mem_generation hm, map_zero, zero_mul]
  rw [hzero, tsum_zero]

private theorem hyperRangeVec_apply_of_parIter_eq {T : RootlessDirectedTree V} {lam : V → ℝ}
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

end HyperRangeVec

/-! ### Structure of the hyper-range and shift action -/

section StructureOfHyperRange

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- Every hyper-range spanning vector $g_{m, \mathfrak{v}}$ belongs to the hyper-range of `S`. -/
theorem hyperRangeVec_mem_hyperrange (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v : ℤ → V} (hv : T.IsBilateralPath v) (m : ℤ) :
    hyperRangeVec T lam v m ∈ S.hyperrange := by
  by_cases hfin : alpha T lam (v m) < ⊤
  · have hpos : ∀ u : V, 0 < lam u := (isWeightedShift_iff.mp hS).1
    rw [mem_hyperrange_iff_const_on_chiIter hS hleft]
    intro n _hn u w₁ hw₁ w₂ hw₂
    have hu_univ : u ∈ (Set.univ : Set V) := Set.mem_univ u
    rw [T.univ_eq_iUnion_generation_bilateralPath hv, Set.mem_iUnion] at hu_univ
    rcases hu_univ with ⟨l, hul⟩
    have hgen_desc : ∀ w ∈ T.chiIter n u, w ∈ T.generation (v (l + n)) := by
      intro w hw
      have hpw : T.parIter n w = u := T.mem_chiIter_iff.mp hw
      rcases (T.sameGen_iff).mp ((T.mem_generation_iff).mp hul) with ⟨j, hj⟩
      rw [T.mem_generation_iff, T.sameGen_iff]
      refine ⟨j + n, ?_⟩
      rw [T.parIter_add j n w, hpw, hj, T.parIter_add j n (v (l + n)),
        T.parIter_bilateralPath hv n (l + n)]
      have hsub : l + (n : ℤ) - (n : ℤ) = l := by omega
      rw [hsub]
    by_cases hlm : l + n = m
    · rcases (T.sameGen_iff).mp ((T.mem_generation_iff).mp hul) with ⟨k, hk⟩
      have hval : ∀ w ∈ T.chiIter n u,
          (hyperRangeVec T lam v m : V → ℂ) w / (weightProd T lam n w : ℂ) =
            (weightProd T lam k u / weightProd T lam (n + k) (v m) : ℂ) := by
        intro w hw
        have hpw : T.parIter n w = u := T.mem_chiIter_iff.mp hw
        have hpar_nk : T.parIter (n + k) w = T.parIter (n + k) (v m) := by
          rw [Nat.add_comm n k, T.parIter_add k n w, hpw, hk,
            T.parIter_add k n (v m), T.parIter_bilateralPath hv n m]
          have hsub : m - (n : ℤ) = l := by omega
          rw [hsub]
        rw [hyperRangeVec_apply_of_parIter_eq hpos hfin hpar_nk,
          weightProd_add T lam n k w, hpw]
        have hwn : (weightProd T lam n w : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (weightProd_pos hpos n w))
        have hwm : (weightProd T lam (n + k) (v m) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (weightProd_pos hpos (n + k) (v m)))
        push_cast
        field_simp [hwn, hwm]
      rw [hval w₁ hw₁, hval w₂ hw₂]
    · have hdisj := T.pairwise_disjoint_generation_bilateralPath hv hlm
      have h1 : w₁ ∉ T.generation (v m) := Set.disjoint_left.mp hdisj (hgen_desc w₁ hw₁)
      have h2 : w₂ ∉ T.generation (v m) := Set.disjoint_left.mp hdisj (hgen_desc w₂ hw₂)
      rw [hyperRangeVec_apply_of_not_mem_generation h1,
        hyperRangeVec_apply_of_not_mem_generation h2, zero_div, zero_div]
  · rw [not_lt, top_le_iff] at hfin
    rw [hyperRangeVec_eq_zero_of_alpha_eq_top hfin]
    exact Submodule.zero_mem _

/-- Along a bilateral path, the one-dimensional spans $\mathrm{span}\{g_{m, \mathfrak{v}}\}$ are
pairwise orthogonal. -/
theorem pairwise_isOrtho_span_hyperRangeVec {v : ℤ → V} (hv : T.IsBilateralPath v) :
    Pairwise fun m k : ℤ ↦
      (ℂ ∙ hyperRangeVec T lam v m).IsOrtho (ℂ ∙ hyperRangeVec T lam v k) := by
  intro m k hmk
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
  rw [inner_smul_left, inner_smul_right, inner_hyperRangeVec_eq_zero hv hmk, mul_zero, mul_zero]

private theorem mem_hyperrange_apply_on_annulus (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {f : L2 V} (hf : f ∈ S.hyperrange) (w : V) {n : ℕ} {u : V}
    (hu : u ∈ T.annulus w n) :
    (f : V → ℂ) u = (f : V → ℂ) w * (weightProd T lam n u / weightProd T lam n w : ℂ) := by
  have hpos : ∀ x : V, 0 < lam x := (isWeightedShift_iff.mp hS).1
  cases n with
  | zero =>
    rw [T.annulus_zero, Set.mem_singleton_iff] at hu
    subst hu
    simp
  | succ k =>
    have hconst := (mem_hyperrange_iff_const_on_chiIter hS hleft f).mp hf (k + 1) (Nat.succ_pos k)
      (T.parIter (k + 1) w) u (T.mem_chiIter_iff.mpr (parIter_eq_of_mem_annulus T hu))
      w (T.parIter_mem_chiIter_parIter w (k + 1))
    have hwu : (weightProd T lam (k + 1) u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (weightProd_pos hpos (k + 1) u))
    push_cast
    rw [div_eq_iff hwu] at hconst
    calc (f : V → ℂ) u
        = (f : V → ℂ) w / (weightProd T lam (k + 1) w : ℂ) * (weightProd T lam (k + 1) u : ℂ) :=
          hconst
      _ = (f : V → ℂ) w * ((weightProd T lam (k + 1) u : ℂ) / (weightProd T lam (k + 1) w : ℂ)) :=
          by ring

private theorem alpha_lt_top_of_mem_hyperrange_apply_ne_zero (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {f : L2 V} (hf : f ∈ S.hyperrange) {w : V}
    (hfw : (f : V → ℂ) w ≠ 0) :
    alpha T lam w < ⊤ := by
  have h_enn : ENNReal.ofReal (‖(f : V → ℂ) w‖ ^ 2) * alpha T lam w ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [alpha_def, ← ENNReal.tsum_mul_left]
    calc (∑' n : ℕ, ENNReal.ofReal (‖(f : V → ℂ) w‖ ^ 2) *
            ∑' u : T.annulus w n,
              ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n w) ^ 2))
        = ∑' n : ℕ, ∑' u : T.annulus w n, ENNReal.ofReal (‖(f : V → ℂ) u.1‖ ^ 2) := by
          refine tsum_congr fun n ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun u ↦ ?_
          have heq : ‖(f : V → ℂ) u.1‖ ^ 2 =
              ‖(f : V → ℂ) w‖ ^ 2 * (weightProd T lam n u.1 / weightProd T lam n w) ^ 2 := by
            rw [mem_hyperrange_apply_on_annulus hS hleft hf w u.2, norm_mul, mul_pow,
              norm_ofReal_div_sq]
          rw [heq, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ∑' p : (Σ n : ℕ, T.annulus w n), ENNReal.ofReal (‖(f : V → ℂ) p.2.1‖ ^ 2) := by
          rw [tsum_sigma']
      _ = ∑' u : T.generation w, ENNReal.ofReal (‖(f : V → ℂ) u.1‖ ^ 2) :=
          (sigmaAnnulusEquiv T w).tsum_eq (fun u : T.generation w ↦
            ENNReal.ofReal (‖(f : V → ℂ) u.1‖ ^ 2))
      _ ≤ ∑' u : V, ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2) := by
          rw [tsum_subtype (T.generation w) (fun u : V ↦ ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2))]
          exact tsum_le_tsum (Pi.le_def.mpr fun u ↦ Set.indicator_le_self _ _ u)
      _ = ENNReal.ofReal (‖f‖ ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (l2_summable_norm_sq f),
            ← l2_norm_sq_eq_tsum f]
  have hne : ENNReal.ofReal (‖(f : V → ℂ) w‖ ^ 2) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hfw)))
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  rw [hnot, ENNReal.mul_top hne] at h_enn
  exact absurd (top_le_iff.mp h_enn) ENNReal.ofReal_ne_top

/-- Every vector `f` in the hyper-range of a left-invertible weighted shift `S` admits the
unconditionally convergent orthogonal expansion `f = ∑' m : ℤ, f(v_m) • g_{m, \mathfrak{v}}`
along any bilateral path `v`. -/
theorem hasSum_hyperrange_expansion (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v : ℤ → V} (hv : T.IsBilateralPath v)
    {f : L2 V} (hf : f ∈ S.hyperrange) :
    HasSum (fun m : ℤ ↦ (f : V → ℂ) (v m) • hyperRangeVec T lam v m) f := by
  let g : ℤ → L2 V := fun m ↦ (f : V → ℂ) (v m) • hyperRangeVec T lam v m
  have hg_mem : ∀ (m : ℤ) {u : V}, u ∈ T.generation (v m) → (g m : V → ℂ) u = (f : V → ℂ) u := by
    intro m u hu
    rw [T.generation_eq_iUnion_annulus (v m), Set.mem_iUnion] at hu
    rcases hu with ⟨n, hun⟩
    change (f : V → ℂ) (v m) * (hyperRangeVec T lam v m : V → ℂ) u = (f : V → ℂ) u
    by_cases hfm : (f : V → ℂ) (v m) = 0
    · rw [mem_hyperrange_apply_on_annulus hS hleft hf (v m) hun, hfm, zero_mul, zero_mul]
    · have hfin : alpha T lam (v m) < ⊤ :=
        alpha_lt_top_of_mem_hyperrange_apply_ne_zero hS hleft hf hfm
      rw [hyperRangeVec_apply_of_mem_annulus hfin hun,
        mem_hyperrange_apply_on_annulus hS hleft hf (v m) hun]
  have hg_not_mem : ∀ (m : ℤ) {u : V}, u ∉ T.generation (v m) → (g m : V → ℂ) u = 0 := by
    intro m u hu
    change (f : V → ℂ) (v m) * (hyperRangeVec T lam v m : V → ℂ) u = 0
    rw [hyperRangeVec_apply_of_not_mem_generation hu, mul_zero]
  have hnorm_sum_enn :
      (∑' m : ℤ, ENNReal.ofReal (‖g m‖ ^ 2)) = ENNReal.ofReal (‖f‖ ^ 2) := by
    calc (∑' m : ℤ, ENNReal.ofReal (‖g m‖ ^ 2))
        = ∑' m : ℤ, ∑' u : T.generation (v m), ENNReal.ofReal (‖(f : V → ℂ) u.1‖ ^ 2) := by
          refine tsum_congr fun m ↦ ?_
          rw [l2_norm_sq_eq_tsum (g m),
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (l2_summable_norm_sq (g m))]
          have hsupp : Function.support (fun u : V ↦ ENNReal.ofReal (‖(g m : V → ℂ) u‖ ^ 2)) ⊆
              T.generation (v m) := by
            intro u hu
            by_contra hnot
            apply hu
            dsimp only
            rw [hg_not_mem m hnot, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
          rw [← tsum_subtype_eq_of_support_subset hsupp]
          refine tsum_congr fun u ↦ ?_
          rw [hg_mem m u.2]
      _ = ∑' p : (Σ m : ℤ, T.generation (v m)), ENNReal.ofReal (‖(f : V → ℂ) p.2.1‖ ^ 2) := by
          rw [tsum_sigma']
      _ = ∑' u : V, ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2) :=
          (sigmaGenEquiv T hv).tsum_eq (fun u ↦ ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2))
      _ = ENNReal.ofReal (‖f‖ ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (l2_summable_norm_sq f),
            ← l2_norm_sq_eq_tsum f]
  have hsum_norm : Summable (fun m : ℤ ↦ ‖g m‖ ^ 2) := by
    have hne : (∑' m : ℤ, ENNReal.ofReal (‖g m‖ ^ 2)) ≠ ⊤ := by
      rw [hnorm_sum_enn]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal hne).congr fun m ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have htsum_norm : (∑' m : ℤ, ‖g m‖ ^ 2) = ‖f‖ ^ 2 := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun m ↦ sq_nonneg ‖g m‖) hsum_norm
    rw [hnorm_sum_enn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp h1
  have hhasSum_norm : HasSum (fun m : ℤ ↦ ‖g m‖ ^ 2) (‖f‖ ^ 2) := by
    rw [← htsum_norm]
    exact hsum_norm.hasSum
  have hpyth : ∀ F : Finset ℤ, ‖f - ∑ m ∈ F, g m‖ ^ 2 = ‖f‖ ^ 2 - ∑ m ∈ F, ‖g m‖ ^ 2 := by
    intro F
    have hpt : ∀ u : V,
        ‖((f - ∑ m ∈ F, g m : L2 V) : V → ℂ) u‖ ^ 2 + ∑ m ∈ F, ‖(g m : V → ℂ) u‖ ^ 2 =
          ‖(f : V → ℂ) u‖ ^ 2 := by
      intro u
      have hu_univ : u ∈ (Set.univ : Set V) := Set.mem_univ u
      rw [T.univ_eq_iUnion_generation_bilateralPath hv, Set.mem_iUnion] at hu_univ
      rcases hu_univ with ⟨m₀, hm₀⟩
      have hother : ∀ m : ℤ, m ≠ m₀ → (g m : V → ℂ) u = 0 := by
        intro m hm
        exact hg_not_mem m (Set.disjoint_left.mp
          (T.pairwise_disjoint_generation_bilateralPath hv hm.symm) hm₀)
      rw [lp.coeFn_sub, Pi.sub_apply, l2_finset_sum_apply]
      by_cases hmF : m₀ ∈ F
      · have hsum1 : ∑ m ∈ F, (g m : V → ℂ) u = (f : V → ℂ) u := by
          rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ hother m hm) (fun h ↦ absurd hmF h),
            hg_mem m₀ hm₀]
        have hsum2 : ∑ m ∈ F, ‖(g m : V → ℂ) u‖ ^ 2 = ‖(f : V → ℂ) u‖ ^ 2 := by
          rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by rw [hother m hm]; simp)
            (fun h ↦ absurd hmF h), hg_mem m₀ hm₀]
        rw [hsum1, hsum2, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      · have hsum1 : ∑ m ∈ F, (g m : V → ℂ) u = 0 :=
          Finset.sum_eq_zero fun m hm ↦ hother m (fun h ↦ hmF (h ▸ hm))
        have hsum2 : ∑ m ∈ F, ‖(g m : V → ℂ) u‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by rw [hother m (fun h ↦ hmF (h ▸ hm))]; simp
        rw [hsum1, hsum2, sub_zero, add_zero]
    have hadd : ‖f - ∑ m ∈ F, g m‖ ^ 2 + ∑ m ∈ F, ‖g m‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [l2_norm_sq_eq_tsum (f - ∑ m ∈ F, g m), l2_norm_sq_eq_tsum f]
      have hfin_tsum : ∑ m ∈ F, ‖g m‖ ^ 2 = ∑' u : V, ∑ m ∈ F, ‖(g m : V → ℂ) u‖ ^ 2 := by
        simp_rw [l2_norm_sq_eq_tsum]
        exact (Summable.tsum_finsetSum fun m _ ↦ l2_summable_norm_sq (g m)).symm
      rw [hfin_tsum, ← Summable.tsum_add (l2_summable_norm_sq _)
        (summable_sum fun m _ ↦ l2_summable_norm_sq (g m))]
      exact tsum_congr hpt
    linarith
  have htend_sq : Tendsto (fun F : Finset ℤ ↦ ‖f - ∑ m ∈ F, g m‖ ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun F : Finset ℤ ↦ ‖f‖ ^ 2 - ∑ m ∈ F, ‖g m‖ ^ 2) atTop
        (𝓝 (‖f‖ ^ 2 - ‖f‖ ^ 2)) := tendsto_const_nhds.sub hhasSum_norm
    rw [sub_self] at hsub
    exact hsub.congr fun F ↦ (hpyth F).symm
  have htend_norm : Tendsto (fun F : Finset ℤ ↦ ‖(∑ m ∈ F, g m) - f‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun F : Finset ℤ ↦ Real.sqrt (‖f - ∑ m ∈ F, g m‖ ^ 2)) atTop
        (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun F ↦ ?_
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm

/-- The hyper-range of a left-invertible weighted shift equals the closed orthogonal linear span
of $\{g_{m, \mathfrak{v}}\}_{m \in \mathbb{Z}}$ along any bilateral path $\mathfrak{v}$. -/
theorem hyperrange_eq_iSup_span_hyperRangeVec (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v : ℤ → V} (hv : T.IsBilateralPath v) :
    S.hyperrange = (⨆ m : ℤ, ℂ ∙ hyperRangeVec T lam v m).topologicalClosure := by
  apply le_antisymm
  · intro f hf
    have hsum := hasSum_hyperrange_expansion hS hleft hv hf
    have hmem : ∀ F : Finset ℤ,
        ∑ m ∈ F, (f : V → ℂ) (v m) • hyperRangeVec T lam v m ∈
          ((⨆ m : ℤ, ℂ ∙ hyperRangeVec T lam v m).topologicalClosure : Set (L2 V)) := by
      intro F
      apply Submodule.le_topologicalClosure
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      exact Submodule.mem_iSup_of_mem m
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum
      (Filter.Eventually.of_forall hmem)
  · refine Submodule.topologicalClosure_minimal _ ?_ (IsLeftInvertible.isClosed_hyperrange hleft)
    refine iSup_le fun m ↦ ?_
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (hyperRangeVec_mem_hyperrange hS hleft hv m))

private theorem apply_hyperRangeVec_and_alpha_succ (hS : IsWeightedShift T lam S)
    {v : ℤ → V} (hv : T.IsBilateralPath v) {m : ℤ} (hfin : alpha T lam (v m) < ⊤) :
    alpha T lam (v (m + 1)) < ⊤ ∧
      S (hyperRangeVec T lam v m) = (lam (v (m + 1)) : ℂ) • hyperRangeVec T lam v (m + 1) := by
  have hpos : ∀ u : V, 0 < lam u := (isWeightedShift_iff.mp hS).1
  have hpar_vm1 : T.par (v (m + 1)) = v m := (T.isBilateralPath_iff.mp hv) m
  have hgen_par : ∀ w : V, w ∈ T.generation (v (m + 1)) ↔ T.par w ∈ T.generation (v m) := by
    intro w
    rw [T.mem_generation_iff, T.mem_generation_iff, ← T.sameGen_par_iff, hpar_vm1]
  have hpt_ann : ∀ (n : ℕ) {w : V}, w ∈ T.annulus (v (m + 1)) n →
      (S (hyperRangeVec T lam v m) : V → ℂ) w =
        (lam (v (m + 1)) : ℂ) *
          (weightProd T lam n w / weightProd T lam n (v (m + 1)) : ℂ) := by
    intro n w hw
    rw [(isWeightedShift_iff.mp hS).2 (hyperRangeVec T lam v m) w]
    cases n with
    | zero =>
      rw [T.annulus_zero, Set.mem_singleton_iff] at hw
      subst hw
      rw [hpar_vm1, hyperRangeVec_apply_self hfin]
      simp
    | succ k =>
      have hpar_succ : T.parIter (k + 1) w = T.parIter (k + 1) (v (m + 1)) :=
        parIter_eq_of_mem_annulus T hw
      have hpar_k : T.parIter k (T.par w) = T.parIter k (v m) := by
        simpa only [T.parIter_succ, hpar_vm1] using hpar_succ
      rw [hyperRangeVec_apply_of_parIter_eq hpos hfin hpar_k,
        weightProd_succ T lam k w, weightProd_succ T lam k (v (m + 1)), hpar_vm1]
      have hlam_ne : (lam (v (m + 1)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos (v (m + 1))))
      have hwk_ne : (weightProd T lam k (v m) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (weightProd_pos hpos k (v m)))
      push_cast
      field_simp [hlam_ne, hwk_ne]
  have hpt_out : ∀ {w : V}, w ∉ T.generation (v (m + 1)) →
      (S (hyperRangeVec T lam v m) : V → ℂ) w = 0 := by
    intro w hw
    have hp : T.par w ∉ T.generation (v m) := mt (hgen_par w).mpr hw
    rw [(isWeightedShift_iff.mp hS).2 (hyperRangeVec T lam v m) w,
      hyperRangeVec_apply_of_not_mem_generation hp, mul_zero]
  have h_enn : ENNReal.ofReal ((lam (v (m + 1))) ^ 2) * alpha T lam (v (m + 1)) ≤
      ENNReal.ofReal (‖S (hyperRangeVec T lam v m)‖ ^ 2) := by
    rw [alpha_def, ← ENNReal.tsum_mul_left]
    calc (∑' n : ℕ, ENNReal.ofReal ((lam (v (m + 1))) ^ 2) *
            ∑' w : T.annulus (v (m + 1)) n,
              ENNReal.ofReal ((weightProd T lam n w.1 / weightProd T lam n (v (m + 1))) ^ 2))
        = ∑' n : ℕ, ∑' w : T.annulus (v (m + 1)) n,
            ENNReal.ofReal (‖(S (hyperRangeVec T lam v m) : V → ℂ) w.1‖ ^ 2) := by
          refine tsum_congr fun n ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun w ↦ ?_
          have hsq : ‖(S (hyperRangeVec T lam v m) : V → ℂ) w.1‖ ^ 2 =
              (lam (v (m + 1))) ^ 2 *
                (weightProd T lam n w.1 / weightProd T lam n (v (m + 1))) ^ 2 := by
            rw [hpt_ann n w.2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              norm_ofReal_div_sq]
          rw [hsq, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ∑' p : (Σ n : ℕ, T.annulus (v (m + 1)) n),
            ENNReal.ofReal (‖(S (hyperRangeVec T lam v m) : V → ℂ) p.2.1‖ ^ 2) := by
          rw [tsum_sigma']
      _ = ∑' w : T.generation (v (m + 1)),
            ENNReal.ofReal (‖(S (hyperRangeVec T lam v m) : V → ℂ) w.1‖ ^ 2) :=
          (sigmaAnnulusEquiv T (v (m + 1))).tsum_eq
            (fun w : T.generation (v (m + 1)) ↦
              ENNReal.ofReal (‖(S (hyperRangeVec T lam v m) : V → ℂ) w.1‖ ^ 2))
      _ ≤ ∑' w : V, ENNReal.ofReal (‖(S (hyperRangeVec T lam v m) : V → ℂ) w‖ ^ 2) := by
          rw [tsum_subtype (T.generation (v (m + 1)))
            (fun w : V ↦ ENNReal.ofReal (‖(S (hyperRangeVec T lam v m) : V → ℂ) w‖ ^ 2))]
          exact tsum_le_tsum (Pi.le_def.mpr fun w ↦ Set.indicator_le_self _ _ w)
      _ = ENNReal.ofReal (‖S (hyperRangeVec T lam v m)‖ ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (l2_summable_norm_sq _),
            ← l2_norm_sq_eq_tsum]
  have hfin_succ : alpha T lam (v (m + 1)) < ⊤ := by
    have hne : ENNReal.ofReal ((lam (v (m + 1))) ^ 2) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hpos (v (m + 1)))))
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.mul_top hne] at h_enn
    exact absurd (top_le_iff.mp h_enn) ENNReal.ofReal_ne_top
  refine ⟨hfin_succ, ?_⟩
  ext w
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w ∈ T.generation (v (m + 1))
  · rw [T.generation_eq_iUnion_annulus (v (m + 1)), Set.mem_iUnion] at hw
    rcases hw with ⟨n, hwn⟩
    rw [hpt_ann n hwn, hyperRangeVec_apply_of_mem_annulus hfin_succ hwn]
  · rw [hpt_out hw, hyperRangeVec_apply_of_not_mem_generation hw, mul_zero]

private theorem alpha_pred_lt_top (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v : ℤ → V} (hv : T.IsBilateralPath v) {m : ℤ}
    (hfin : alpha T lam (v m) < ⊤) :
    alpha T lam (v (m - 1)) < ⊤ := by
  have hg_mem : hyperRangeVec T lam v m ∈ S.hyperrange :=
    hyperRangeVec_mem_hyperrange hS hleft hv m
  obtain ⟨⟨f, hf⟩, hSf⟩ :=
    IsLeftInvertible.surjective_restrict_hyperrange hleft ⟨hyperRangeVec T lam v m, hg_mem⟩
  have hSf_eq : S f = hyperRangeVec T lam v m := congrArg Subtype.val hSf
  have heval : (S f : V → ℂ) (v m) = 1 := by
    rw [hSf_eq, hyperRangeVec_apply_self hfin]
  have hpar : T.par (v m) = v (m - 1) := by
    have h := (T.isBilateralPath_iff.mp hv) (m - 1)
    rwa [sub_add_cancel] at h
  rw [(isWeightedShift_iff.mp hS).2 f (v m), hpar] at heval
  have hne : (f : V → ℂ) (v (m - 1)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heval
    exact zero_ne_one heval
  exact alpha_lt_top_of_mem_hyperrange_apply_ne_zero hS hleft hf hne

/-- If $\alpha_{\boldsymbol{\lambda}}(v_{m_0}) < \infty$ at one vertex of a bilateral path
$\mathfrak{v}$, then $\alpha_{\boldsymbol{\lambda}}(v_m) < \infty$ for every $m \in \mathbb{Z}$. -/
theorem alpha_lt_top_forall_bilateralPath (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v : ℤ → V} (hv : T.IsBilateralPath v)
    {m₀ : ℤ} (h₀ : alpha T lam (v m₀) < ⊤) (m : ℤ) :
    alpha T lam (v m) < ⊤ := by
  have hshift : ∀ d : ℤ, alpha T lam (v (m₀ + d)) < ⊤ := by
    intro d
    induction d using Int.induction_on with
    | zero => simpa using h₀
    | succ k ih =>
      have h := (apply_hyperRangeVec_and_alpha_succ hS hv ih).1
      rwa [add_assoc] at h
    | pred k ih =>
      have h := alpha_pred_lt_top hS hleft hv ih
      rwa [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg] at h
  have h := hshift (m - m₀)
  rwa [add_sub_cancel] at h

/-- Action of a left-invertible weighted shift `S` on the hyper-range spanning vectors along any
bilateral path: $S g_{m, \mathfrak{v}} = \lambda_{v_{m+1}} g_{m+1, \mathfrak{v}}$. -/
theorem apply_hyperRangeVec (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v : ℤ → V} (hv : T.IsBilateralPath v) (m : ℤ) :
    S (hyperRangeVec T lam v m) = (lam (v (m + 1)) : ℂ) • hyperRangeVec T lam v (m + 1) := by
  by_cases hfin : alpha T lam (v m) < ⊤
  · exact (apply_hyperRangeVec_and_alpha_succ hS hv hfin).2
  · have htop : alpha T lam (v m) = ⊤ := top_le_iff.mp (not_lt.mp hfin)
    have htop1 : alpha T lam (v (m + 1)) = ⊤ := by
      by_contra hne
      exact hfin (alpha_lt_top_forall_bilateralPath hS hleft hv (lt_top_iff_ne_top.mpr hne) m)
    rw [hyperRangeVec_eq_zero_of_alpha_eq_top htop,
      hyperRangeVec_eq_zero_of_alpha_eq_top htop1, map_zero, smul_zero]

/-- Any two bilateral paths induce the same closed orthogonal decomposition of the hyper-range
and corresponding forward shift actions. -/
theorem hyperrange_eq_of_two_bilateralPaths (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v w : ℤ → V} (hv : T.IsBilateralPath v)
    (hw : T.IsBilateralPath w) :
    (S.hyperrange = (⨆ m : ℤ, ℂ ∙ hyperRangeVec T lam v m).topologicalClosure ∧
      (⨆ m : ℤ, ℂ ∙ hyperRangeVec T lam v m).topologicalClosure =
        (⨆ m : ℤ, ℂ ∙ hyperRangeVec T lam w m).topologicalClosure) ∧
      (∀ m : ℤ, S (hyperRangeVec T lam v m) =
        (lam (v (m + 1)) : ℂ) • hyperRangeVec T lam v (m + 1)) ∧
      (∀ m : ℤ, S (hyperRangeVec T lam w m) =
        (lam (w (m + 1)) : ℂ) • hyperRangeVec T lam w (m + 1)) := by
  have hv_eq := hyperrange_eq_iSup_span_hyperRangeVec hS hleft hv
  have hw_eq := hyperrange_eq_iSup_span_hyperRangeVec hS hleft hw
  exact ⟨⟨hv_eq, hv_eq.symm.trans hw_eq⟩,
    fun m ↦ apply_hyperRangeVec hS hleft hv m,
    fun m ↦ apply_hyperRangeVec hS hleft hw m⟩

end StructureOfHyperRange

/-! ### Analytic / infinite-dimensional dichotomy -/

section Dichotomy

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- For a left-invertible weighted shift on a rootless directed tree, if
$\alpha_{\boldsymbol{\lambda}}(v) < \infty$ at one vertex `v`, then
$\alpha_{\boldsymbol{\lambda}}(w) < \infty$ at every vertex `w`. -/
theorem alpha_lt_top_forall_of_exists (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) {v : V} (hv : alpha T lam v < ⊤) (w : V) :
    alpha T lam w < ⊤ := by
  obtain ⟨p, hp, hp0⟩ := T.exists_bilateralPath v
  have hp_all : ∀ m : ℤ, alpha T lam (p m) < ⊤ :=
    alpha_lt_top_forall_bilateralPath hS hleft hp (hp0.symm ▸ hv)
  have hw_univ : w ∈ (Set.univ : Set V) := Set.mem_univ w
  rw [T.univ_eq_iUnion_generation_bilateralPath hp, Set.mem_iUnion] at hw_univ
  rcases hw_univ with ⟨m, hwm⟩
  have hsg : T.sameGen (p m) w := T.sameGen_symm ((T.mem_generation_iff).mp hwm)
  exact (alpha_lt_top_iff_of_sameGen (isWeightedShift_iff.mp hS).1 hsg).mp (hp_all m)

/-- A left-invertible weighted shift on a rootless directed tree is analytic if and only if
$\alpha_{\boldsymbol{\lambda}}(v) = \infty$ for every vertex `v`. -/
theorem isAnalytic_iff_alpha_eq_top (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) :
    IsAnalytic S ↔ ∀ v : V, alpha T lam v = ⊤ := by
  rw [isAnalytic_iff]
  constructor
  · intro hbot v
    obtain ⟨p, hp, hp0⟩ := T.exists_bilateralPath v
    have hmem : hyperRangeVec T lam p 0 ∈ S.hyperrange :=
      hyperRangeVec_mem_hyperrange hS hleft hp 0
    rw [hbot, Submodule.mem_bot] at hmem
    have hnot : ¬ alpha T lam (p 0) < ⊤ := fun hfin ↦
      (hyperRangeVec_ne_zero_iff.mpr hfin) hmem
    rw [hp0, not_lt, top_le_iff] at hnot
    exact hnot
  · intro hall
    obtain ⟨v₀⟩ := T.nonempty
    obtain ⟨p, hp, _⟩ := T.exists_bilateralPath v₀
    rw [hyperrange_eq_iSup_span_hyperRangeVec hS hleft hp]
    have hsup : (⨆ m : ℤ, ℂ ∙ hyperRangeVec T lam p m) = ⊥ := by
      refine le_antisymm (iSup_le fun m ↦ ?_) bot_le
      rw [hyperRangeVec_eq_zero_of_alpha_eq_top (hall (p m)), Submodule.span_zero_singleton]
    rw [hsup]
    have hcl : IsClosed ((⊥ : Submodule ℂ (L2 V)) : Set (L2 V)) := by
      simp [Submodule.bot_coe]
    exact le_antisymm (Submodule.topologicalClosure_minimal _ le_rfl hcl) bot_le

/-- The hyper-range of a left-invertible weighted shift on a rootless directed tree is
infinite-dimensional if and only if $\alpha_{\boldsymbol{\lambda}}(v) < \infty$ for every
vertex `v`. -/
theorem not_finiteDimensional_hyperrange_iff_alpha_lt_top (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) :
    ¬ FiniteDimensional ℂ S.hyperrange ↔ ∀ v : V, alpha T lam v < ⊤ := by
  constructor
  · intro hinf
    have hnot_bot : S.hyperrange ≠ ⊥ := by
      intro hbot
      exact hinf (Module.Finite.iff_fg.mpr ⟨∅, by simp [hbot]⟩)
    have hnot_all : ¬ ∀ v : V, alpha T lam v = ⊤ := fun hall ↦
      hnot_bot (isAnalytic_iff.mp ((isAnalytic_iff_alpha_eq_top hS hleft).mpr hall))
    push Not at hnot_all
    rcases hnot_all with ⟨v, hv⟩
    exact alpha_lt_top_forall_of_exists hS hleft (lt_top_iff_ne_top.mpr hv)
  · intro hall hfd
    obtain ⟨v₀⟩ := T.nonempty
    obtain ⟨p, hp, _⟩ := T.exists_bilateralPath v₀
    let e : ℤ → L2 V := fun m ↦ hyperRangeVec T lam p m
    have hli : LinearIndependent ℂ e := by
      rw [linearIndependent_iff']
      intro s c hc k hk
      have hval : ((∑ m ∈ s, c m • hyperRangeVec T lam p m : L2 V) : V → ℂ) (p k) = 0 := by
        rw [show (∑ m ∈ s, c m • hyperRangeVec T lam p m : L2 V) = 0 from hc]
        rfl
      rw [l2_finset_sum_apply] at hval
      have hsingle : ∑ m ∈ s, ((c m • hyperRangeVec T lam p m : L2 V) : V → ℂ) (p k) = c k := by
        rw [Finset.sum_eq_single k]
        · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            hyperRangeVec_apply_self (hall (p k)), mul_one]
        · intro m _ hmk
          have hnot : p k ∉ T.generation (p m) := Set.disjoint_left.mp
            (T.pairwise_disjoint_generation_bilateralPath hp hmk.symm)
            (T.mem_generation_iff.mpr (T.sameGen_refl (p k)))
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            hyperRangeVec_apply_of_not_mem_generation hnot, mul_zero]
        · intro hnot
          exact absurd hk hnot
      rwa [hsingle] at hval
    obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp hfd
    have hli_range : LinearIndepOn ℂ id (Set.range e) := by
      have hinj : Function.Injective (fun x : Set.range e ↦ x.2.choose) := by
        intro x y hxy
        exact Subtype.ext ((x.2.choose_spec).symm.trans ((congrArg e hxy).trans y.2.choose_spec))
      have hcomp := hli.comp (fun x : Set.range e ↦ x.2.choose) hinj
      have hfun : (e ∘ fun x : Set.range e ↦ x.2.choose) = (fun x : Set.range e ↦ id x.1) := by
        funext x
        exact x.2.choose_spec
      rwa [hfun] at hcomp
    have hsub : Set.range e ⊆ (Submodule.span ℂ (t : Set (L2 V)) : Set (L2 V)) := by
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, ht]
      exact hyperRangeVec_mem_hyperrange hS hleft hp m
    have hfin_range : (Set.range e).Finite :=
      (exists_finite_card_le_of_finite_of_linearIndependent_of_span t.finite_toSet
        hli_range hsub).1
    have hfin_univ : (Set.univ : Set ℤ).Finite := by
      refine Set.Finite.of_finite_image ?_ hli.injective.injOn
      rwa [Set.image_univ]
    exact Set.infinite_univ hfin_univ

/-- Dichotomy for the hyper-range of a left-invertible weighted shift on a rootless directed tree:
either $\alpha_{\boldsymbol{\lambda}}(v) = \infty$ for all `v` (equivalently `S` is analytic), or
$\alpha_{\boldsymbol{\lambda}}(v) < \infty$ for all `v` (equivalently $S^\infty(\ell^2(V))$ is
infinite-dimensional). -/
theorem hyperrange_dichotomy (hS : IsWeightedShift T lam S) (hleft : S.IsLeftInvertible) :
    Xor ((∀ v : V, alpha T lam v = ⊤) ∧ IsAnalytic S)
      ((∀ v : V, alpha T lam v < ⊤) ∧ ¬ FiniteDimensional ℂ S.hyperrange) := by
  by_cases hall : ∀ v : V, alpha T lam v = ⊤
  · left
    refine ⟨⟨hall, (isAnalytic_iff_alpha_eq_top hS hleft).mpr hall⟩, ?_⟩
    rintro ⟨hlt, -⟩
    obtain ⟨v₀⟩ := T.nonempty
    exact absurd (hlt v₀) (by rw [hall v₀]; exact lt_irrefl ⊤)
  · right
    have hall_lt : ∀ v : V, alpha T lam v < ⊤ := by
      push Not at hall
      rcases hall with ⟨v, hv⟩
      exact alpha_lt_top_forall_of_exists hS hleft (lt_top_iff_ne_top.mpr hv)
    refine ⟨⟨hall_lt, (not_finiteDimensional_hyperrange_iff_alpha_lt_top hS hleft).mpr hall_lt⟩, ?_⟩
    rintro ⟨htop, -⟩
    exact hall htop

end Dichotomy

end Papers.arxiv_2501_01296
