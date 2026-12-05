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
public import PaperLib.Analysis.Fredholm.SemiWeylSpectra

/-!
# Weighted Shifts on Rootless Directed Trees

This module develops the basic operator theory of bounded weighted shifts on leafless, rootless
directed trees: the boundedness criterion and explicit constructor, uniqueness, powers, basis
expansions, adjoints, diagonal formulas for $S^{*n} S^n$, characterizations of
left-invertibility, norm-increasingness, and isometry, the Cauchy dual weighted shift, and
diagonal characterizations of $m$-expansiveness and $m$-concavity.

## Main declarations

* `mkWeightedShift`, `mkWeightedShift_apply`, `isWeightedShift_mkWeightedShift`,
  `weightedShift_exists_iff`, `IsWeightedShift.unique`: existence, construction, and uniqueness
  of bounded weighted shifts.
* `IsWeightedShift.pow_apply`, `IsWeightedShift.pow_basisVec_apply`,
  `IsWeightedShift.summable_weightProd_sq`, `IsWeightedShift.norm_pow_basisVec_sq`,
  `IsWeightedShift.norm_basisVec_sq`, `IsWeightedShift.hasSum_pow_basisVec`,
  `IsWeightedShift.inner_pow_basisVec_eq_zero`: powers and orthogonal basis expansions.
* `IsWeightedShift.summable_adjoint_term`, `IsWeightedShift.adjoint_apply`,
  `IsWeightedShift.adjoint_basisVec`, `IsWeightedShift.adjoint_pow_comp_pow_apply`,
  `IsWeightedShift.adjoint_pow_comp_pow_basisVec`, `IsWeightedShift.summable_norm_pow_sq`,
  `IsWeightedShift.norm_pow_sq_eq_tsum`: adjoints and diagonal form of $S^{*n} S^n$.
* `IsWeightedShift.norm_basisVec_pos`, `IsWeightedShift.isLeftInvertible_iff`,
  `IsWeightedShift.isNormIncreasing_iff`, `IsWeightedShift.isometry_iff`,
  `IsWeightedShift.cauchyDualWeights_pos`, `IsWeightedShift.isWeightedShift_cauchyDual`:
  left-invertibility, norm-increasingness, isometry, and the Cauchy dual weighted shift.
* `IsWeightedShift.isMExpansion_iff_basisVec`, `IsWeightedShift.isMConcave_iff_basisVec`:
  diagonal characterizations of $m$-expansive and $m$-concave weighted shifts.

## Source correspondence

Corresponds to the weighted shift preliminaries in Section 1 (equation `\eqref{weights}`) and
Section 3 (equations `(3.4)`–`(3.6)`) of Sameer Chavan and Shailesh Trivedi, *Wold-type
decomposition for left-invertible weighted shifts on a rootless directed tree*, `arXiv:2501.01296`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2501_01296

/-! ### Private $\ell^2$ and diagonal operator helpers -/

private theorem l2_summable_norm_sq {V : Type*} (f : L2 V) :
    Summable (fun v : V ↦ ‖(f : V → ℂ) v‖ ^ 2) := by
  have h := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
  simpa using h

private theorem l2_norm_sq_eq_tsum {V : Type*} (f : L2 V) :
    ‖f‖ ^ 2 = ∑' v : V, ‖(f : V → ℂ) v‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa using h

private theorem l2_norm_apply_le {V : Type*} (f : L2 V) (v : V) :
    ‖(f : V → ℂ) v‖ ≤ ‖f‖ := by
  have hsq : ‖(f : V → ℂ) v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [l2_norm_sq_eq_tsum f]
    exact (l2_summable_norm_sq f).le_tsum v (fun _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg ((f : V → ℂ) v), norm_nonneg f]

private theorem l2_memℓp_of_summable_sq {V : Type*} {g : V → ℂ}
    (hg : Summable (fun v : V ↦ ‖g v‖ ^ 2)) : Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hg

private theorem l2_inner_eq_tsum {V : Type*} (f g : L2 V) :
    ⟪f, g⟫_ℂ = ∑' v : V, starRingEnd ℂ ((f : V → ℂ) v) * (g : V → ℂ) v := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun v ↦ ?_
  simp [mul_comm]

private theorem l2_summable_inner {V : Type*} (f g : L2 V) :
    Summable (fun v : V ↦ starRingEnd ℂ ((f : V → ℂ) v) * (g : V → ℂ) v) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) f g).summable
  refine h.congr fun v ↦ ?_
  simp [mul_comm]

private theorem complex_conj_mul_self (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem adjoint_pow_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (n : ℕ) :
    (A ^ n).adjoint = A.adjoint ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  | succ n ih =>
    rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ih]
    rfl

private def chiEquivFiber {V : Type*} (T : RootlessDirectedTree V) (u : V) :
    T.chi u ≃ {v : V // T.par v = u} where
  toFun v := ⟨v.1, T.mem_chi_iff.mp v.2⟩
  invFun v := ⟨v.1, T.mem_chi_iff.mpr v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sigmaChiEquiv {V : Type*} (T : RootlessDirectedTree V) :
    (Σ u : V, T.chi u) ≃ V :=
  (Equiv.sigmaCongrRight (chiEquivFiber T)).trans (Equiv.sigmaFiberEquiv T.par)

private def mkDiagOp {V : Type*} (d : V → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ u : V, ‖d u‖ ≤ M) : L2 V →L[ℂ] L2 V :=
  let toL2 (f : L2 V) : L2 V :=
    ⟨fun u ↦ d u * (f : V → ℂ) u, by
      refine l2_memℓp_of_summable_sq ?_
      refine Summable.of_nonneg_of_le (fun u ↦ sq_nonneg _) (fun u ↦ ?_)
        ((l2_summable_norm_sq f).mul_left (M ^ 2))
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hd u) 2) (sq_nonneg _)⟩
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' := fun f g ↦ by
        ext u
        change d u * ((f + g : L2 V) : V → ℂ) u = (toL2 f : V → ℂ) u + (toL2 g : V → ℂ) u
        simp only [toL2, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext u
        change d u * ((c • f : L2 V) : V → ℂ) u = c * (toL2 f : V → ℂ) u
        simp only [toL2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    M
    (fun f ↦ by
      change ‖toL2 f‖ ≤ M * ‖f‖
      have hsq : ‖toL2 f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
        rw [l2_norm_sq_eq_tsum, mul_pow, l2_norm_sq_eq_tsum, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun u ↦ ?_) (l2_summable_norm_sq (toL2 f))
          ((l2_summable_norm_sq f).mul_left (M ^ 2))
        change ‖d u * (f : V → ℂ) u‖ ^ 2 ≤ M ^ 2 * ‖(f : V → ℂ) u‖ ^ 2
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hd u) 2) (sq_nonneg _)
      nlinarith [norm_nonneg (toL2 f), mul_nonneg hM (norm_nonneg f)])

private theorem mkDiagOp_apply {V : Type*} (d : V → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ u : V, ‖d u‖ ≤ M) (f : L2 V) (u : V) :
    (mkDiagOp d M hM hd f : V → ℂ) u = d u * (f : V → ℂ) u := by
  rfl

private theorem isPositive_iff_of_real_diag {V : Type*} (A : L2 V →L[ℂ] L2 V) (a : V → ℝ)
    (hA : ∀ (f : L2 V) (u : V), (A f : V → ℂ) u = (a u : ℂ) * (f : V → ℂ) u) :
    A.IsPositive ↔ ∀ u : V, 0 ≤ a u := by
  have hinner : ∀ f : L2 V,
      ⟪A f, f⟫_ℂ = ((∑' u : V, a u * ‖(f : V → ℂ) u‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    have hterm : ∀ u : V,
        starRingEnd ℂ ((A f : V → ℂ) u) * (f : V → ℂ) u =
          ((a u * ‖(f : V → ℂ) u‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      rw [hA f u, map_mul, Complex.conj_ofReal, mul_assoc, complex_conj_mul_self]
      push_cast
      rfl
    rw [l2_inner_eq_tsum]
    simp_rw [hterm]
    rw [Complex.ofReal_tsum]
  rw [ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro hpos u
    have hu := (hpos (basisVec u)).2
    rw [hinner (basisVec u)] at hu
    have htsum : ∑' v : V, a v * ‖(basisVec u : V → ℂ) v‖ ^ 2 = a u := by
      rw [tsum_eq_single u]
      · simp
      · intro v hv
        rw [basisVec_apply_of_ne hv, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [htsum] at hu
    simpa using hu
  · intro ha f
    rw [hinner f]
    refine ⟨by simp, ?_⟩
    simpa using tsum_nonneg fun u ↦ mul_nonneg (ha u) (sq_nonneg _)

/-! ### Boundedness criterion, constructor, and uniqueness -/

section Boundedness

variable {V : Type*}

private theorem memℓp_weightedShift {T : RootlessDirectedTree V} {lam : V → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u : V, Summable (fun v : T.chi u ↦ (lam v.1) ^ 2) ∧
      (∑' v : T.chi u, (lam v.1) ^ 2) ≤ C)
    (f : L2 V) :
    Summable (fun v : V ↦ ‖(lam v : ℂ) * (f : V → ℂ) (T.par v)‖ ^ 2) ∧
      (∑' v : V, ‖(lam v : ℂ) * (f : V → ℂ) (T.par v)‖ ^ 2) ≤ C * ‖f‖ ^ 2 := by
  let g : V → ℝ := fun v ↦ ‖(lam v : ℂ) * (f : V → ℂ) (T.par v)‖ ^ 2
  have hg_nn : ∀ v : V, 0 ≤ g v := fun v ↦ sq_nonneg _
  have h_enn : ∑' v : V, ENNReal.ofReal (g v) ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) := by
    calc ∑' v : V, ENNReal.ofReal (g v)
        = ∑' p : (Σ u : V, T.chi u), ENNReal.ofReal (g p.2.1) :=
          ((sigmaChiEquiv T).tsum_eq (fun v ↦ ENNReal.ofReal (g v))).symm
      _ = ∑' u : V, ∑' v : T.chi u, ENNReal.ofReal (g v.1) := tsum_sigma' _
      _ = ∑' u : V, ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2) *
            ∑' v : T.chi u, ENNReal.ofReal ((lam v.1) ^ 2) := by
          refine tsum_congr fun u ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun v ↦ ?_
          have hp : T.par v.1 = u := T.mem_chi_iff.mp v.2
          have hg_eq : g v.1 = ‖(f : V → ℂ) u‖ ^ 2 * (lam v.1) ^ 2 := by
            simp only [g, hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            ring
          rw [hg_eq, ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ∑' u : V, ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2) * ENNReal.ofReal C := by
          refine tsum_le_tsum (Pi.le_def.mpr fun u ↦ ?_)
          gcongr
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hbdd u).1]
          exact ENNReal.ofReal_le_ofReal (hbdd u).2
      _ = (∑' u : V, ENNReal.ofReal (‖(f : V → ℂ) u‖ ^ 2)) * ENNReal.ofReal C :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (‖f‖ ^ 2) * ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (l2_summable_norm_sq f),
            ← l2_norm_sq_eq_tsum f]
      _ = ENNReal.ofReal (C * ‖f‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hne : ∑' v : V, ENNReal.ofReal (g v) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_enn
  have hsum : Summable g :=
    (ENNReal.summable_toReal hne).congr fun v ↦ ENNReal.toReal_ofReal (hg_nn v)
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hsum] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))).mp h_enn

/-- Constructs the bounded weighted shift operator on $\ell^2(V)$ associated with a positive weight
system `lam` satisfying the uniform child-sum bound $\sup_{u \in V} \sum_{v \in \mathrm{Chi}(u)}
\lambda_v^2 \le C$. -/
def mkWeightedShift (T : RootlessDirectedTree V) (lam : V → ℝ)
    (_hpos : ∀ v : V, 0 < lam v) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u : V, Summable (fun v : T.chi u ↦ (lam v.1) ^ 2) ∧
      (∑' v : T.chi u, (lam v.1) ^ 2) ≤ C) : L2 V →L[ℂ] L2 V :=
  let toL2 (f : L2 V) : L2 V :=
    ⟨fun v ↦ (lam v : ℂ) * (f : V → ℂ) (T.par v),
      l2_memℓp_of_summable_sq (memℓp_weightedShift hC hbdd f).1⟩
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' := fun f g ↦ by
        ext v
        change (lam v : ℂ) * ((f + g : L2 V) : V → ℂ) (T.par v) =
          (toL2 f : V → ℂ) v + (toL2 g : V → ℂ) v
        simp only [toL2, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext v
        change (lam v : ℂ) * ((c • f : L2 V) : V → ℂ) (T.par v) = c * (toL2 f : V → ℂ) v
        simp only [toL2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    (Real.sqrt C)
    (fun f ↦ by
      change ‖toL2 f‖ ≤ Real.sqrt C * ‖f‖
      have hnorm : ‖toL2 f‖ ^ 2 ≤ (Real.sqrt C * ‖f‖) ^ 2 := by
        rw [l2_norm_sq_eq_tsum, mul_pow, Real.sq_sqrt hC]
        exact (memℓp_weightedShift hC hbdd f).2
      nlinarith [norm_nonneg (toL2 f), mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg f)])

@[simp]
theorem mkWeightedShift_apply (T : RootlessDirectedTree V) (lam : V → ℝ)
    (hpos : ∀ v : V, 0 < lam v) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u : V, Summable (fun v : T.chi u ↦ (lam v.1) ^ 2) ∧
      (∑' v : T.chi u, (lam v.1) ^ 2) ≤ C) (f : L2 V) (v : V) :
    (mkWeightedShift T lam hpos hC hbdd f : V → ℂ) v =
      (lam v : ℂ) * (f : V → ℂ) (T.par v) := by
  rfl

/-- The operator `mkWeightedShift` is a bounded weighted shift with weights `lam`. -/
theorem isWeightedShift_mkWeightedShift (T : RootlessDirectedTree V) (lam : V → ℝ)
    (hpos : ∀ v : V, 0 < lam v) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u : V, Summable (fun v : T.chi u ↦ (lam v.1) ^ 2) ∧
      (∑' v : T.chi u, (lam v.1) ^ 2) ≤ C) :
    IsWeightedShift T lam (mkWeightedShift T lam hpos hC hbdd) := by
  rw [isWeightedShift_iff]
  exact ⟨hpos, fun f v ↦ mkWeightedShift_apply T lam hpos hC hbdd f v⟩

/-- A bounded weighted shift on `T` is uniquely determined by its weight system `lam`. -/
theorem IsWeightedShift.unique {T : RootlessDirectedTree V} {lam : V → ℝ}
    {S₁ S₂ : L2 V →L[ℂ] L2 V} (h₁ : IsWeightedShift T lam S₁)
    (h₂ : IsWeightedShift T lam S₂) : S₁ = S₂ := by
  ext f v
  rw [(isWeightedShift_iff.mp h₁).2 f v, (isWeightedShift_iff.mp h₂).2 f v]

end Boundedness

/-! ### Powers, basis action, norms, and adjoint -/

section PowersAndAdjoint

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- Action of the $n$-th power $S^n$ on a vector $f \in \ell^2(V)$. -/
theorem IsWeightedShift.pow_apply (hS : IsWeightedShift T lam S) (n : ℕ) (f : L2 V) (v : V) :
    ((S ^ n) f : V → ℂ) v = (weightProd T lam n v : ℂ) * (f : V → ℂ) (T.parIter n v) := by
  induction n generalizing v with
  | zero =>
    simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      (isWeightedShift_iff.mp hS).2, ih, weightProd_succ, T.parIter_succ]
    push_cast
    ring

/-- Action of $S^n$ on a standard basis vector $e_u$. -/
theorem IsWeightedShift.pow_basisVec_apply [DecidableEq V] (hS : IsWeightedShift T lam S)
    (n : ℕ) (u v : V) :
    ((S ^ n) (basisVec u) : V → ℂ) v =
      if T.parIter n v = u then (weightProd T lam n v : ℂ) else 0 := by
  rw [hS.pow_apply n (basisVec u) v, basisVec_apply]
  split_ifs <;> simp

/-- Square-summability of the $n$-fold weight products over
$\mathrm{Chi}^{\langle n \rangle}(u)$. -/
theorem IsWeightedShift.summable_weightProd_sq (hS : IsWeightedShift T lam S) (n : ℕ) (u : V) :
    Summable (fun v : T.chiIter n u ↦ (weightProd T lam n v.1) ^ 2) := by
  have h := (l2_summable_norm_sq ((S ^ n) (basisVec u))).comp_injective
    (Subtype.val_injective (p := (· ∈ T.chiIter n u)))
  refine h.congr fun v ↦ ?_
  have hp : T.parIter n v.1 = u := T.mem_chiIter_iff.mp v.2
  change ‖((S ^ n) (basisVec u) : V → ℂ) v.1‖ ^ 2 = (weightProd T lam n v.1) ^ 2
  rw [hS.pow_apply n (basisVec u) v.1, hp, basisVec_apply_self, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Norm squared of $S^n e_u$ as the sum of squared $n$-fold weight products over
$\mathrm{Chi}^{\langle n \rangle}(u)$. -/
theorem IsWeightedShift.norm_pow_basisVec_sq (hS : IsWeightedShift T lam S) (n : ℕ) (u : V) :
    ‖(S ^ n) (basisVec u)‖ ^ 2 = ∑' v : T.chiIter n u, (weightProd T lam n v.1) ^ 2 := by
  rw [l2_norm_sq_eq_tsum]
  have hsupp : Function.support (fun v : V ↦ ‖((S ^ n) (basisVec u) : V → ℂ) v‖ ^ 2) ⊆
      T.chiIter n u := by
    intro v hv
    rw [T.mem_chiIter_iff]
    by_contra hne
    apply hv
    dsimp only
    rw [hS.pow_apply n (basisVec u) v, basisVec_apply_of_ne hne, mul_zero, norm_zero,
      zero_pow two_ne_zero]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun v ↦ ?_
  have hp : T.parIter n v.1 = u := T.mem_chiIter_iff.mp v.2
  rw [hS.pow_apply n (basisVec u) v.1, hp, basisVec_apply_self, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Norm squared of $S e_u$ as the sum of squared weights over $\mathrm{Chi}(u)$. -/
theorem IsWeightedShift.norm_basisVec_sq (hS : IsWeightedShift T lam S) (u : V) :
    ‖S (basisVec u)‖ ^ 2 = ∑' v : T.chi u, (lam v.1) ^ 2 := by
  have h := hS.norm_pow_basisVec_sq 1 u
  rw [pow_one] at h
  rw [h]
  let e : T.chiIter 1 u ≃ T.chi u :=
    Equiv.subtypeEquivRight fun w ↦ by simp
  rw [← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  simp [e]

/-- Boundedness criterion for weighted shifts on a rootless directed tree: a positive weight system
`lam` induces a bounded weighted shift on $\ell^2(V)$ if and only if the sums of squared weights
over child sets are uniformly bounded. -/
theorem weightedShift_exists_iff (T : RootlessDirectedTree V) (lam : V → ℝ)
    (hpos : ∀ v : V, 0 < lam v) :
    (∃ S : L2 V →L[ℂ] L2 V, IsWeightedShift T lam S) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V,
        Summable (fun v : T.chi u ↦ (lam v.1) ^ 2) ∧ (∑' v : T.chi u, (lam v.1) ^ 2) ≤ C := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨‖S‖ ^ 2, sq_nonneg _, fun u ↦ ?_⟩
    constructor
    · have h := hS.summable_weightProd_sq 1 u
      let e : T.chi u ≃ T.chiIter 1 u :=
        Equiv.subtypeEquivRight fun w ↦ by simp
      exact (e.summable_iff.mpr h).congr fun v ↦ by simp [e]
    · rw [← hS.norm_basisVec_sq u]
      have hle : ‖S (basisVec u)‖ ≤ ‖S‖ := by
        simpa [norm_basisVec] using S.le_opNorm (basisVec u)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · rintro ⟨C, hC, hbdd⟩
    exact ⟨mkWeightedShift T lam hpos hC hbdd, isWeightedShift_mkWeightedShift T lam hpos hC hbdd⟩

/-- Orthogonal basis expansion of $S^n e_u$ in $\ell^2(V)$. -/
theorem IsWeightedShift.hasSum_pow_basisVec (hS : IsWeightedShift T lam S) (n : ℕ) (u : V) :
    HasSum (fun v : T.chiIter n u ↦ (weightProd T lam n v.1 : ℂ) • basisVec v.1)
      ((S ^ n) (basisVec u)) := by
  classical
  have hfull : HasSum (fun v : V ↦ ((S ^ n) (basisVec u) : V → ℂ) v • basisVec v)
      ((S ^ n) (basisVec u)) := by
    have h := lp.hasSum_single (p := 2) (by norm_num) ((S ^ n) (basisVec u))
    refine h.congr_fun fun v ↦ ?_
    ext w
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, basisVec_apply,
      Pi.single_apply]
    split_ifs <;> simp
  have hsupp : Function.support (fun v : V ↦ ((S ^ n) (basisVec u) : V → ℂ) v • basisVec v) ⊆
      T.chiIter n u := by
    intro v hv
    rw [T.mem_chiIter_iff]
    by_contra hne
    apply hv
    dsimp only
    rw [hS.pow_apply n (basisVec u) v, basisVec_apply_of_ne hne, mul_zero, zero_smul]
  rw [← hasSum_subtype_iff_of_support_subset hsupp] at hfull
  refine hfull.congr_fun fun v ↦ ?_
  have hp : T.parIter n v.1 = u := T.mem_chiIter_iff.mp v.2
  change (weightProd T lam n v.1 : ℂ) • basisVec v.1 =
    ((S ^ n) (basisVec u) : V → ℂ) v.1 • basisVec v.1
  rw [hS.pow_apply n (basisVec u) v.1, hp, basisVec_apply_self, mul_one]

/-- Orthogonality of $\{S^n e_u\}_{u \in V}$ for any $n \in \mathbb{N}$. -/
theorem IsWeightedShift.inner_pow_basisVec_eq_zero (hS : IsWeightedShift T lam S)
    (n : ℕ) {u v : V} (huv : u ≠ v) :
    ⟪(S ^ n) (basisVec u), (S ^ n) (basisVec v)⟫_ℂ = 0 := by
  rw [l2_inner_eq_tsum]
  have hzero : (fun w : V ↦
      starRingEnd ℂ (((S ^ n) (basisVec u) : V → ℂ) w) * (((S ^ n) (basisVec v) : V → ℂ) w)) =
      fun _ ↦ 0 := by
    funext w
    by_cases hw : T.parIter n w = u
    · have hwv : T.parIter n w ≠ v := hw ▸ huv
      rw [hS.pow_apply n (basisVec v) w, basisVec_apply_of_ne hwv, mul_zero, mul_zero]
    · rw [hS.pow_apply n (basisVec u) w, basisVec_apply_of_ne hw, mul_zero, map_zero, zero_mul]
  rw [hzero, tsum_zero]

/-- Summability of the series defining $(S^* f)(u)$. -/
theorem IsWeightedShift.summable_adjoint_term (hS : IsWeightedShift T lam S)
    (f : L2 V) (u : V) :
    Summable (fun v : T.chi u ↦ (lam v.1 : ℂ) * (f : V → ℂ) v.1) := by
  have h := (l2_summable_inner (S (basisVec u)) f).comp_injective
    (Subtype.val_injective (p := (· ∈ T.chi u)))
  refine h.congr fun v ↦ ?_
  have hp : T.par v.1 = u := T.mem_chi_iff.mp v.2
  change starRingEnd ℂ ((S (basisVec u) : V → ℂ) v.1) * (f : V → ℂ) v.1 =
    (lam v.1 : ℂ) * (f : V → ℂ) v.1
  rw [(isWeightedShift_iff.mp hS).2 (basisVec u) v.1, hp, basisVec_apply_self, mul_one,
    Complex.conj_ofReal]

/-- Pointwise formula for the adjoint $S^*$ on $\ell^2(V)$. -/
theorem IsWeightedShift.adjoint_apply (hS : IsWeightedShift T lam S) (f : L2 V) (u : V) :
    (S.adjoint f : V → ℂ) u = ∑' v : T.chi u, (lam v.1 : ℂ) * (f : V → ℂ) v.1 := by
  rw [← inner_basisVec_left, ContinuousLinearMap.adjoint_inner_right, l2_inner_eq_tsum]
  have hsupp : Function.support
      (fun v : V ↦ starRingEnd ℂ ((S (basisVec u) : V → ℂ) v) * (f : V → ℂ) v) ⊆ T.chi u := by
    intro v hv
    rw [T.mem_chi_iff]
    by_contra hne
    apply hv
    dsimp only
    rw [(isWeightedShift_iff.mp hS).2 (basisVec u) v, basisVec_apply_of_ne hne,
      mul_zero, map_zero, zero_mul]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun v ↦ ?_
  have hp : T.par v.1 = u := T.mem_chi_iff.mp v.2
  rw [(isWeightedShift_iff.mp hS).2 (basisVec u) v.1, hp, basisVec_apply_self, mul_one,
    Complex.conj_ofReal]

/-- Action of the adjoint $S^*$ on a standard basis vector $e_v$. -/
theorem IsWeightedShift.adjoint_basisVec (hS : IsWeightedShift T lam S) (v : V) :
    S.adjoint (basisVec v) = (lam v : ℂ) • basisVec (T.par v) := by
  ext u
  rw [← inner_basisVec_left, ContinuousLinearMap.adjoint_inner_right, inner_basisVec_right,
    (isWeightedShift_iff.mp hS).2 (basisVec u) v, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : u = T.par v
  · subst h
    simp [basisVec_apply_self]
  · have h' : T.par v ≠ u := Ne.symm h
    rw [basisVec_apply_of_ne h', basisVec_apply_of_ne h]
    simp

/-- Diagonal action of $S^{*n} S^n$ on a vector $f \in \ell^2(V)$. -/
theorem IsWeightedShift.adjoint_pow_comp_pow_apply (hS : IsWeightedShift T lam S)
    (n : ℕ) (f : L2 V) (u : V) :
    (((S.adjoint ^ n) ∘L (S ^ n)) f : V → ℂ) u =
      (‖(S ^ n) (basisVec u)‖ ^ 2 : ℂ) * (f : V → ℂ) u := by
  rw [← inner_basisVec_left, ContinuousLinearMap.comp_apply, ← adjoint_pow_eq,
    ContinuousLinearMap.adjoint_inner_right, l2_inner_eq_tsum]
  have hsupp : Function.support
      (fun w : V ↦ starRingEnd ℂ (((S ^ n) (basisVec u) : V → ℂ) w) *
        (((S ^ n) f : V → ℂ) w)) ⊆ T.chiIter n u := by
    intro w hw
    rw [T.mem_chiIter_iff]
    by_contra hne
    apply hw
    dsimp only
    rw [hS.pow_apply n (basisVec u) w, basisVec_apply_of_ne hne, mul_zero, map_zero, zero_mul]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  have hcongr : (∑' w : T.chiIter n u,
      starRingEnd ℂ (((S ^ n) (basisVec u) : V → ℂ) w.1) * (((S ^ n) f : V → ℂ) w.1)) =
      ∑' w : T.chiIter n u, (((weightProd T lam n w.1) ^ 2 : ℝ) : ℂ) * (f : V → ℂ) u := by
    refine tsum_congr fun w ↦ ?_
    have hp : T.parIter n w.1 = u := T.mem_chiIter_iff.mp w.2
    rw [hS.pow_apply n (basisVec u) w.1, hS.pow_apply n f w.1, hp, basisVec_apply_self, mul_one,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [hcongr, tsum_mul_right, ← Complex.ofReal_tsum, ← hS.norm_pow_basisVec_sq n u]
  push_cast
  rfl

/-- Eigenvector identity $S^{*n} S^n e_u = \|S^n e_u\|^2 e_u$. -/
theorem IsWeightedShift.adjoint_pow_comp_pow_basisVec (hS : IsWeightedShift T lam S)
    (n : ℕ) (u : V) :
    ((S.adjoint ^ n) ∘L (S ^ n)) (basisVec u) = (‖(S ^ n) (basisVec u)‖ ^ 2 : ℂ) • basisVec u := by
  ext w
  rw [hS.adjoint_pow_comp_pow_apply n (basisVec u) w, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w = u
  · subst hw; simp [basisVec_apply_self]
  · simp [basisVec_apply_of_ne hw]

/-- Summability of the weighted norm-squared expansion of $S^n f$. -/
theorem IsWeightedShift.summable_norm_pow_sq (hS : IsWeightedShift T lam S)
    (n : ℕ) (f : L2 V) :
    Summable (fun u : V ↦ ‖(f : V → ℂ) u‖ ^ 2 * ‖(S ^ n) (basisVec u)‖ ^ 2) := by
  have h := Complex.reCLM.summable (l2_summable_inner f (((S.adjoint ^ n) ∘L (S ^ n)) f))
  refine h.congr fun u ↦ ?_
  change (starRingEnd ℂ ((f : V → ℂ) u) *
    (((S.adjoint ^ n) ∘L (S ^ n)) f : V → ℂ) u).re =
    ‖(f : V → ℂ) u‖ ^ 2 * ‖(S ^ n) (basisVec u)‖ ^ 2
  rw [hS.adjoint_pow_comp_pow_apply n f u]
  have hmul : starRingEnd ℂ ((f : V → ℂ) u) *
      ((‖(S ^ n) (basisVec u)‖ ^ 2 : ℂ) * (f : V → ℂ) u) =
      ((‖(f : V → ℂ) u‖ ^ 2 * ‖(S ^ n) (basisVec u)‖ ^ 2 : ℝ) : ℂ) := by
    calc starRingEnd ℂ ((f : V → ℂ) u) *
          ((‖(S ^ n) (basisVec u)‖ ^ 2 : ℂ) * (f : V → ℂ) u)
        = (starRingEnd ℂ ((f : V → ℂ) u) * (f : V → ℂ) u) *
            ((‖(S ^ n) (basisVec u)‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = ((‖(f : V → ℂ) u‖ ^ 2 * ‖(S ^ n) (basisVec u)‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_conj_mul_self]; push_cast; rfl
  rw [hmul, Complex.ofReal_re]

/-- Norm-squared formula $\|S^n f\|^2 = \sum_{u \in V} |f(u)|^2 \|S^n e_u\|^2$. -/
theorem IsWeightedShift.norm_pow_sq_eq_tsum (hS : IsWeightedShift T lam S)
    (n : ℕ) (f : L2 V) :
    ‖(S ^ n) f‖ ^ 2 = ∑' u : V, ‖(f : V → ℂ) u‖ ^ 2 * ‖(S ^ n) (basisVec u)‖ ^ 2 := by
  have hinner : ((‖(S ^ n) f‖ ^ 2 : ℝ) : ℂ) = ⟪f, ((S.adjoint ^ n) ∘L (S ^ n)) f⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ← adjoint_pow_eq,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  have hrhs : ⟪f, ((S.adjoint ^ n) ∘L (S ^ n)) f⟫_ℂ =
      ((∑' u : V, ‖(f : V → ℂ) u‖ ^ 2 * ‖(S ^ n) (basisVec u)‖ ^ 2 : ℝ) : ℂ) := by
    rw [l2_inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun u ↦ ?_
    rw [hS.adjoint_pow_comp_pow_apply n f u]
    calc starRingEnd ℂ ((f : V → ℂ) u) *
          ((‖(S ^ n) (basisVec u)‖ ^ 2 : ℂ) * (f : V → ℂ) u)
        = (starRingEnd ℂ ((f : V → ℂ) u) * (f : V → ℂ) u) *
            ((‖(S ^ n) (basisVec u)‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = ((‖(f : V → ℂ) u‖ ^ 2 * ‖(S ^ n) (basisVec u)‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_conj_mul_self]; push_cast; rfl
  exact Complex.ofReal_injective (hinner.trans hrhs)

end PowersAndAdjoint

/-! ### Left-invertibility, norm-increasingness, isometry, and Cauchy dual -/

section InvertibilityAndDual

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

/-- Every basis vector has strictly positive image norm under a weighted shift on a leafless
tree. -/
theorem IsWeightedShift.norm_basisVec_pos (hS : IsWeightedShift T lam S) (u : V) :
    0 < ‖S (basisVec u)‖ := by
  obtain ⟨v, hv⟩ := T.leafless u
  have hval : ‖(S (basisVec u) : V → ℂ) v‖ = lam v := by
    rw [(isWeightedShift_iff.mp hS).2 (basisVec u) v, hv, basisVec_apply_self, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((isWeightedShift_iff.mp hS).1 v)]
  calc 0 < lam v := (isWeightedShift_iff.mp hS).1 v
    _ = ‖(S (basisVec u) : V → ℂ) v‖ := hval.symm
    _ ≤ ‖S (basisVec u)‖ := l2_norm_apply_le (S (basisVec u)) v

private def mkInvDiag (S : L2 V →L[ℂ] L2 V) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ u : V, c ≤ ‖S (basisVec u)‖) : L2 V →L[ℂ] L2 V :=
  mkDiagOp (fun u ↦ ((‖S (basisVec u)‖ ^ 2 : ℝ) : ℂ)⁻¹) (c ^ 2)⁻¹
    (inv_nonneg.mpr (sq_nonneg c)) fun u ↦ by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖S (basisVec u)‖)]
      exact inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hbound u) 2)

private theorem mkInvDiag_apply (S : L2 V →L[ℂ] L2 V) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ u : V, c ≤ ‖S (basisVec u)‖) (f : L2 V) (u : V) :
    (mkInvDiag S hc hbound f : V → ℂ) u =
      ((‖S (basisVec u)‖ ^ 2 : ℝ) : ℂ)⁻¹ * (f : V → ℂ) u := by
  rfl

/-- A weighted shift on a rootless directed tree is left-invertible if and only if
$\inf_{u \in V} \|S e_u\| > 0$. -/
theorem IsWeightedShift.isLeftInvertible_iff (hS : IsWeightedShift T lam S) :
    S.IsLeftInvertible ↔ ∃ c : ℝ, 0 < c ∧ ∀ u : V, c ≤ ‖S (basisVec u)‖ := by
  rw [ContinuousLinearMap.isLeftInvertible_iff]
  constructor
  · rintro ⟨L, hLS⟩
    obtain ⟨u₀⟩ := T.nonempty
    have hL_pos : 0 < ‖L‖ := by
      have h1 : (1 : ℝ) ≤ ‖L‖ * ‖S (basisVec u₀)‖ := by
        calc (1 : ℝ) = ‖basisVec u₀‖ := (norm_basisVec u₀).symm
          _ = ‖(L.comp S) (basisVec u₀)‖ := by rw [hLS]; rfl
          _ = ‖L (S (basisVec u₀))‖ := rfl
          _ ≤ ‖L‖ * ‖S (basisVec u₀)‖ := L.le_opNorm _
      by_contra hle
      push Not at hle
      have hzero : ‖L‖ = 0 := le_antisymm hle (norm_nonneg L)
      rw [hzero, zero_mul] at h1
      linarith
    refine ⟨‖L‖⁻¹, inv_pos.mpr hL_pos, fun u ↦ ?_⟩
    have hu : (1 : ℝ) ≤ ‖L‖ * ‖S (basisVec u)‖ := by
      calc (1 : ℝ) = ‖basisVec u‖ := (norm_basisVec u).symm
        _ = ‖(L.comp S) (basisVec u)‖ := by rw [hLS]; rfl
        _ = ‖L (S (basisVec u))‖ := rfl
        _ ≤ ‖L‖ * ‖S (basisVec u)‖ := L.le_opNorm _
    exact (inv_le_iff_one_le_mul₀' hL_pos).mpr hu
  · rintro ⟨c, hc, hbound⟩
    let D := mkInvDiag S hc hbound
    refine ⟨D.comp S.adjoint, ?_⟩
    ext f u
    change (D ((S.adjoint.comp S) f) : V → ℂ) u = (f : V → ℂ) u
    have h1 := hS.adjoint_pow_comp_pow_apply 1 f u
    rw [pow_one, pow_one] at h1
    rw [mkInvDiag_apply, h1, ← mul_assoc]
    have hne : ((‖S (basisVec u)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (hS.norm_basisVec_pos u)))
    rw [← Complex.ofReal_pow, inv_mul_cancel₀ hne, one_mul]

/-- A weighted shift is norm-increasing if and only if $\|S e_u\| \ge 1$ for every $u \in V$. -/
theorem IsWeightedShift.isNormIncreasing_iff (hS : IsWeightedShift T lam S) :
    IsNormIncreasing S ↔ ∀ u : V, 1 ≤ ‖S (basisVec u)‖ := by
  rw [isNormIncreasing_def]
  constructor
  · intro h u
    simpa [norm_basisVec] using h (basisVec u)
  · intro h f
    have hsq : ‖f‖ ^ 2 ≤ ‖S f‖ ^ 2 := by
      have h1 := hS.norm_pow_sq_eq_tsum 1 f
      have hsum1 := hS.summable_norm_pow_sq 1 f
      rw [pow_one] at h1 hsum1
      rw [h1, l2_norm_sq_eq_tsum f]
      refine Summable.tsum_le_tsum (fun u ↦ ?_) (l2_summable_norm_sq f) hsum1
      have hge : (1 : ℝ) ≤ ‖S (basisVec u)‖ ^ 2 := by nlinarith [h u]
      nlinarith [sq_nonneg ‖(f : V → ℂ) u‖]
    nlinarith [norm_nonneg f, norm_nonneg (S f)]

/-- A weighted shift is an isometry if and only if $\|S e_u\| = 1$ for every $u \in V$. -/
theorem IsWeightedShift.isometry_iff (hS : IsWeightedShift T lam S) :
    Isometry S ↔ ∀ u : V, ‖S (basisVec u)‖ = 1 := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  constructor
  · intro h u
    simpa [norm_basisVec] using h (basisVec u)
  · intro h f
    have hsq : ‖S f‖ ^ 2 = ‖f‖ ^ 2 := by
      have h1 := hS.norm_pow_sq_eq_tsum 1 f
      rw [pow_one] at h1
      rw [h1, l2_norm_sq_eq_tsum f]
      refine tsum_congr fun u ↦ ?_
      rw [h u, one_pow, mul_one]
    nlinarith [norm_nonneg f, norm_nonneg (S f)]

/-- Positivity of the Cauchy dual weights $\lambda'_v = \lambda_v / \|S e_{\mathrm{par}(v)}\|^2$. -/
theorem IsWeightedShift.cauchyDualWeights_pos (hS : IsWeightedShift T lam S) (v : V) :
    0 < cauchyDualWeights T lam S v := by
  rw [cauchyDualWeights_def]
  exact div_pos ((isWeightedShift_iff.mp hS).1 v)
    (sq_pos_of_pos (hS.norm_basisVec_pos (T.par v)))

/-- The Cauchy dual $S' = S (S^* S)^{-1}$ of a left-invertible weighted shift $S$ on `T` is the
bounded weighted shift on `T` with weights `cauchyDualWeights T lam S`. -/
theorem IsWeightedShift.isWeightedShift_cauchyDual (hS : IsWeightedShift T lam S)
    (hleft : S.IsLeftInvertible) :
    IsWeightedShift T (cauchyDualWeights T lam S) (cauchyDual S) := by
  obtain ⟨c, hc, hbound⟩ := hS.isLeftInvertible_iff.mp hleft
  let D := mkInvDiag S hc hbound
  have h1 : ∀ (f : L2 V) (u : V),
      ((S.adjoint ∘L S) f : V → ℂ) u = ((‖S (basisVec u)‖ ^ 2 : ℝ) : ℂ) * (f : V → ℂ) u := by
    intro f u
    have := hS.adjoint_pow_comp_pow_apply 1 f u
    rw [pow_one, pow_one] at this
    simpa using this
  have hmul_right : (S.adjoint ∘L S) * D = 1 := by
    ext f u
    change ((S.adjoint ∘L S) (D f) : V → ℂ) u = (f : V → ℂ) u
    rw [h1 (D f) u, mkInvDiag_apply, ← mul_assoc]
    have hne : ((‖S (basisVec u)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (hS.norm_basisVec_pos u)))
    rw [mul_inv_cancel₀ hne, one_mul]
  have hmul_left : D * (S.adjoint ∘L S) = 1 := by
    ext f u
    change (D ((S.adjoint ∘L S) f) : V → ℂ) u = (f : V → ℂ) u
    rw [mkInvDiag_apply, h1 f u, ← mul_assoc]
    have hne : ((‖S (basisVec u)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (hS.norm_basisVec_pos u)))
    rw [inv_mul_cancel₀ hne, one_mul]
  have hinv : Ring.inverse (S.adjoint ∘L S) = D := by
    let u : (L2 V →L[ℂ] L2 V)ˣ := ⟨S.adjoint ∘L S, D, hmul_right, hmul_left⟩
    exact Ring.inverse_unit u
  rw [isWeightedShift_iff]
  refine ⟨hS.cauchyDualWeights_pos, fun f v ↦ ?_⟩
  rw [cauchyDual_def, hinv, ContinuousLinearMap.comp_apply,
    (isWeightedShift_iff.mp hS).2 (D f) v, mkInvDiag_apply, cauchyDualWeights_def,
    Complex.ofReal_div, div_eq_mul_inv, mul_assoc]

end InvertibilityAndDual

/-! ### Diagonal characterizations of $m$-expansiveness and $m$-concavity -/

section MOperators

variable {V : Type*} {T : RootlessDirectedTree V} {lam : V → ℝ} {S : L2 V →L[ℂ] L2 V}

private theorem deltaOp_apply_weightedShift (hS : IsWeightedShift T lam S)
    (m : ℕ) (f : L2 V) (u : V) :
    (deltaOp m S f : V → ℂ) u =
      ((∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) (basisVec u)‖ ^ 2 : ℝ) : ℂ) *
        (f : V → ℂ) u := by
  rw [deltaOp_eq_sum]
  have hsum_apply : ∀ (s : Finset ℕ) (F : ℕ → L2 V →L[ℂ] L2 V),
      ((∑ k ∈ s, F k) f : V → ℂ) u = ∑ k ∈ s, (F k f : V → ℂ) u := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum_apply]
  have hterm : ∀ k : ℕ,
      ((((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) • ((S.adjoint ^ k) ∘L (S ^ k))) f : V → ℂ) u =
        (((-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) (basisVec u)‖ ^ 2 : ℝ) : ℂ) *
          (f : V → ℂ) u := by
    intro k
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hS.adjoint_pow_comp_pow_apply k f u]
    push_cast
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Complex.ofReal_sum]

/-- A weighted shift $S$ is an $m$-expansion if and only if
$\sum_{k=0}^m (-1)^k \binom{m}{k} \|S^k e_u\|^2 \le 0$ for every $u \in V$. -/
theorem IsWeightedShift.isMExpansion_iff_basisVec (hS : IsWeightedShift T lam S) (m : ℕ) :
    IsMExpansion m S ↔
      ∀ u : V, ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) (basisVec u)‖ ^ 2 ≤ 0 := by
  rw [isMExpansion_iff]
  let a : V → ℝ := fun u ↦
    -(∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) (basisVec u)‖ ^ 2)
  have hdiag : ∀ (f : L2 V) (u : V),
      ((-deltaOp m S) f : V → ℂ) u = (a u : ℂ) * (f : V → ℂ) u := by
    intro f u
    rw [neg_apply, lp.coeFn_neg, Pi.neg_apply, deltaOp_apply_weightedShift hS m f u]
    simp [a]
  rw [isPositive_iff_of_real_diag (-deltaOp m S) a hdiag]
  constructor <;> intro h u <;> linarith [h u]

/-- A weighted shift $S$ is $m$-concave if and only if
$(-1)^m \sum_{k=0}^m (-1)^k \binom{m}{k} \|S^k e_u\|^2 \le 0$ for every $u \in V$. -/
theorem IsWeightedShift.isMConcave_iff_basisVec (hS : IsWeightedShift T lam S) (m : ℕ) :
    IsMConcave m S ↔
      ∀ u : V, (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) (basisVec u)‖ ^ 2 ≤ 0 := by
  rw [isMConcave_iff_deltaOp]
  let a : V → ℝ := fun u ↦
    -((-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) (basisVec u)‖ ^ 2)
  have hdiag : ∀ (f : L2 V) (u : V),
      ((-(((-1 : ℂ) ^ m) • deltaOp m S)) f : V → ℂ) u = (a u : ℂ) * (f : V → ℂ) u := by
    intro f u
    rw [neg_apply, lp.coeFn_neg, Pi.neg_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, deltaOp_apply_weightedShift hS m f u]
    simp only [a, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one]
    ring
  rw [isPositive_iff_of_real_diag (-(((-1 : ℂ) ^ m) • deltaOp m S)) a hdiag]
  constructor <;> intro h u <;> linarith [h u]

end MOperators

end Papers.arxiv_2501_01296
