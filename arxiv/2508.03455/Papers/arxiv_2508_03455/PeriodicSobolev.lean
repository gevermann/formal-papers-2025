module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_03455.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Periodic Sobolev Calculus, Embeddings, and Diffusive Operator Stability

This module develops the 1-periodic Lebesgue and Sobolev calculus on `UnitAddCircle`, norm
equivalences, 1D periodic Sobolev embeddings, real-line $W^{s,\infty}(\mathbb{R})$ lifting and
Lipschitz estimates, and `diffusiveStep` stability for `arXiv:2508.03455v2` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_03455.integral_unitAddCircle_eq_intervalIntegral`,
  `memLp_two_unitAddCircle_of_continuous`, `memLp_top_unitAddCircle_of_continuous`,
  `lpNormT_two_sq_eq_integral`, `lpNormT_translate`, `lpNormT_two_le_lpNormT_top`,
  `abs_le_lpNormT_top_of_continuous`, `lpNormT_top_le_of_forall_le`: fundamental-domain
  integration and $L^p(\mathbb{T})$ calculus.
* `Papers.arxiv_2508_03455.continuous_of_memPeriodicHs`, `MemPeriodicHs.mono`,
  `MemPeriodicWInfty.mono`, `MemPeriodicWInfty.memPeriodicHs`, `MemWInftyR.mono`: continuity and
  Sobolev hierarchy inclusions.
* `Papers.arxiv_2508_03455.periodicIteratedDeriv_translate`, `sobolevSeminormT_add_le`,
  `sobolevNormT_add_le`, `hsStarNorm_add_le`, `hsWeightedNorm_add_le`, `wInftyNormT_add_le`:
  algebraic closure, translation invariance, homogeneity, and triangle inequalities.
* `Papers.arxiv_2508_03455.periodicLift_sub_eq_intervalIntegral_deriv`,
  `abs_le_sqrt_two_mul_sobolevNormT_one`, `lpNormT_top_le_sqrt_two_mul_sobolevNormT_one`,
  `sobolevSeminormT_sq_le_mul`, `sobolevSeminormT_le_hsStarNorm`, `hsStarNorm_le_sobolevNormT`,
  `sobolevNormT_le_hsStarNorm`, `wInftyNormT_pred_le_two_mul_hsStarNorm`: periodic FTC, IBP,
  Kolmogorov interpolation, norm equivalence, and 1D Sobolev embeddings.
* `Papers.arxiv_2508_03455.memWInftyR_periodicLift`, `wInftySeminormR_periodicLift`,
  `wInftyNormR_periodicLift`, `abs_iteratedDeriv_le_wInftySeminormR`,
  `abs_iteratedDeriv_sub_le_wInftySeminormR`: lifting $W^{s,\infty}(\mathbb{T}) \hookrightarrow
  W^{s,\infty}(\mathbb{R})$ and Lipschitz bounds.
* `Papers.arxiv_2508_03455.MemPeriodicHs.diffusiveStep`, `MemPeriodicWInfty.diffusiveStep`,
  `hsStarNorm_diffusiveStep_le`, `wInftyNormT_diffusiveStep_le`,
  `hsWeightedNorm_diffusiveStep_le`, `sqrt_lpNormT_sq_add_weighted_hsStarNorm_sq_le`: diffusive
  operator stability and bridge.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Sections 2.2, 3.2, 3.4, and Appendix C.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal

/-! ### 1. Fundamental-domain integration and $L^p(\mathbb{T})$ calculus -/

/-- Integration on `UnitAddCircle` agrees with interval integration on $[a, a + 1]$. -/
theorem integral_unitAddCircle_eq_intervalIntegral (v : UnitAddCircle → ℝ) (a : ℝ) :
    ∫ x : UnitAddCircle, v x = ∫ t in a..(a + 1), periodicLift v t := by
  simpa [periodicLift_apply] using (UnitAddCircle.intervalIntegral_preimage a v).symm

/-- Integration on `UnitAddCircle` agrees with interval integration on $[0, 1]$. -/
theorem integral_unitAddCircle_eq_intervalIntegral_zero (v : UnitAddCircle → ℝ) :
    ∫ x : UnitAddCircle, v x = ∫ t in (0 : ℝ)..1, periodicLift v t := by
  simpa using integral_unitAddCircle_eq_intervalIntegral v 0

/-- Internal helper: continuous functions on `UnitAddCircle` belong to $L^p(\mathbb{T})$. -/
private theorem memLp_unitAddCircle_of_continuous {v : UnitAddCircle → ℝ} (hv : Continuous v)
    (p : ℝ≥0∞) : MeasureTheory.MemLp v p (volume : Measure UnitAddCircle) :=
  hv.memLp_of_hasCompactSupport (.of_compactSpace v)

/-- Continuous functions on `UnitAddCircle` belong to $L^2(\mathbb{T})$. -/
theorem memLp_two_unitAddCircle_of_continuous {v : UnitAddCircle → ℝ} (hv : Continuous v) :
    MeasureTheory.MemLp v 2 (volume : Measure UnitAddCircle) := by
  exact memLp_unitAddCircle_of_continuous hv 2

/-- Continuous functions on `UnitAddCircle` belong to $L^\infty(\mathbb{T})$. -/
theorem memLp_top_unitAddCircle_of_continuous {v : UnitAddCircle → ℝ} (hv : Continuous v) :
    MeasureTheory.MemLp v ∞ (volume : Measure UnitAddCircle) := by
  exact memLp_unitAddCircle_of_continuous hv ∞

/-- For $v \in L^2(\mathbb{T})$, $\|v\|_{0,2}^2 = \int_{\mathbb{T}} v^2$. -/
theorem lpNormT_two_sq_eq_integral {v : UnitAddCircle → ℝ}
    (hv : MeasureTheory.MemLp v 2 (volume : Measure UnitAddCircle)) :
    lpNormT 2 v ^ 2 = ∫ x : UnitAddCircle, (v x) ^ 2 := by
  rw [lpNormT_def, MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal two_ne_zero
    ENNReal.ofNat_ne_top hv.aestronglyMeasurable]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hcongr : (fun x : UnitAddCircle ↦ ‖v x‖ ^ (2 : ℝ)) = fun x ↦ (v x) ^ 2 := by
    ext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h2, hcongr, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

/-- For $v \in L^2(\mathbb{T})$, $\|v\|_{0,2}^2 = \int_0^1 v(t)^2\,dt$. -/
theorem lpNormT_two_sq_eq_intervalIntegral {v : UnitAddCircle → ℝ}
    (hv : MeasureTheory.MemLp v 2 (volume : Measure UnitAddCircle)) :
    lpNormT 2 v ^ 2 = ∫ t in (0 : ℝ)..1, (periodicLift v t) ^ 2 := by
  rw [lpNormT_two_sq_eq_integral hv,
    integral_unitAddCircle_eq_intervalIntegral_zero (fun x ↦ (v x) ^ 2)]
  simp [periodicLift_apply]

/-- Zero function has zero `lpNormT`. -/
@[simp]
theorem lpNormT_zero (p : ℝ≥0∞) : lpNormT p (fun _ ↦ 0) = 0 := by simp [lpNormT_def]

/-- Triangle inequality for `lpNormT` when $1 \le p$. -/
theorem lpNormT_add_le {p : ℝ≥0∞} {u w : UnitAddCircle → ℝ} (hp : 1 ≤ p)
    (hu : MeasureTheory.MemLp u p (volume : Measure UnitAddCircle)) :
    lpNormT p (fun x ↦ u x + w x) ≤ lpNormT p u + lpNormT p w := by
  rw [lpNormT_def, lpNormT_def, lpNormT_def]; exact MeasureTheory.lpNorm_add_le hu hp

/-- Subtraction triangle inequality for `lpNormT` when $1 \le p$. -/
theorem lpNormT_sub_le {p : ℝ≥0∞} {u w : UnitAddCircle → ℝ} (hp : 1 ≤ p)
    (hu : MeasureTheory.MemLp u p (volume : Measure UnitAddCircle)) :
    lpNormT p (fun x ↦ u x - w x) ≤ lpNormT p u + lpNormT p w := by
  rw [lpNormT_def, lpNormT_def, lpNormT_def]; exact MeasureTheory.lpNorm_sub_le hu hp

/-- Scalar homogeneity of `lpNormT` under left multiplication. -/
theorem lpNormT_const_smul (p : ℝ≥0∞) (c : ℝ) (v : UnitAddCircle → ℝ) :
    lpNormT p (fun x ↦ c * v x) = |c| * lpNormT p v := by
  rw [lpNormT_def, lpNormT_def]
  simpa [Pi.smul_def] using
    (MeasureTheory.lpNorm_const_smul (p := p) c v (volume : Measure UnitAddCircle))

/-- Scalar homogeneity of `lpNormT` under right multiplication. -/
theorem lpNormT_mul_const (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) (c : ℝ) :
    lpNormT p (fun x ↦ v x * c) = lpNormT p v * |c| := by
  rw [show (fun x ↦ v x * c) = fun x ↦ c * v x by ext x; ring, lpNormT_const_smul, mul_comm]

/-- Negation invariance of `lpNormT`. -/
@[simp]
theorem lpNormT_neg (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) :
    lpNormT p (fun x ↦ -v x) = lpNormT p v := by
  rw [lpNormT_def, lpNormT_def]
  exact MeasureTheory.lpNorm_neg v p (volume : Measure UnitAddCircle)

/-- Symmetry of subtraction inside `lpNormT`. -/
theorem lpNormT_sub_comm (p : ℝ≥0∞) (u w : UnitAddCircle → ℝ) :
    lpNormT p (fun x ↦ u x - w x) = lpNormT p (fun x ↦ w x - u x) := by
  rw [lpNormT_def, lpNormT_def]
  exact MeasureTheory.lpNorm_sub_comm u w p (volume : Measure UnitAddCircle)

/-- Norm of a constant function on `UnitAddCircle` for $p \ne 0$. -/
theorem lpNormT_const {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) : lpNormT p (fun _ ↦ c) = |c| := by
  rw [lpNormT_def, MeasureTheory.lpNorm_const hp (NeZero.ne _) c]; simp [measureReal_def]

/-- Translation invariance of `MemLp` on `UnitAddCircle`. -/
theorem memLp_translate_iff {p : ℝ≥0∞} (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    MeasureTheory.MemLp (fun x ↦ v (x + c)) p (volume : Measure UnitAddCircle) ↔
      MeasureTheory.MemLp v p (volume : Measure UnitAddCircle) := by
  have hmp := measurePreserving_add_right (volume : Measure UnitAddCircle) c
  have emb := (Homeomorph.addRight c).toMeasurableEquiv.measurableEmbedding
  simpa [Function.comp_def, hmp.map_eq] using
    (emb.memLp_map_measure_iff (μ := (volume : Measure UnitAddCircle)) (g := v) (p := p)).symm

/-- Internal helper: subtractive translation invariance of `MemLp` on `UnitAddCircle`. -/
private theorem memLp_translate_sub_iff {p : ℝ≥0∞} (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    MeasureTheory.MemLp (fun x ↦ v (x - c)) p (volume : Measure UnitAddCircle) ↔
      MeasureTheory.MemLp v p (volume : Measure UnitAddCircle) := by
  simpa [sub_eq_add_neg] using memLp_translate_iff v (-c)

/-- Translation invariance of `lpNormT` on `UnitAddCircle`. -/
theorem lpNormT_translate (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    lpNormT p (fun x ↦ v (x + c)) = lpNormT p v := by
  rw [lpNormT_def, lpNormT_def, ← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm]
  congr 1
  have hmp := measurePreserving_add_right (volume : Measure UnitAddCircle) c
  have emb := (Homeomorph.addRight c).toMeasurableEquiv.measurableEmbedding
  simpa [Function.comp_def, hmp.map_eq] using
    (emb.eLpNorm_map_measure (μ := (volume : Measure UnitAddCircle)) (g := v) (p := p)).symm

/-- Subtractive translation invariance of `lpNormT` on `UnitAddCircle`. -/
theorem lpNormT_translate_sub (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    lpNormT p (fun x ↦ v (x - c)) = lpNormT p v := by
  simpa [sub_eq_add_neg] using lpNormT_translate p v (-c)

/-- On `UnitAddCircle`, $\|v\|_{0,2} \le \|v\|_{0,\infty}$ for $v \in L^\infty(\mathbb{T})$. -/
theorem lpNormT_two_le_lpNormT_top (v : UnitAddCircle → ℝ)
    (hv : MeasureTheory.MemLp v ∞ (volume : Measure UnitAddCircle)) :
    lpNormT 2 v ≤ lpNormT ∞ v := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨volume_unitAddCircle_univ⟩
  rw [lpNormT_def, lpNormT_def, ← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm]
  exact ENNReal.toReal_mono (memLp_iff.mp hv).ne
    (MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (by simp : (2 : ℝ≥0∞) ≤ ∞))

/-- Internal helper upgrading an a.e. bound to a pointwise bound for continuous functions. -/
private theorem forall_le_of_continuous_of_ae_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {g : X → ℝ} {M : ℝ}
    (hg : Continuous g) (hae : ∀ᵐ x ∂μ, g x ≤ M) (x : X) : g x ≤ M := by
  by_contra! hlt
  have hpos : μ {y : X | M < g y} ≠ 0 :=
    (isOpen_lt continuous_const hg).measure_ne_zero μ ⟨x, hlt⟩
  exact hpos (by simpa [not_le] using (ae_iff.mp hae))

/-- For continuous $v : \mathbb{T} \to \mathbb{R}$, $|v(x)| \le \|v\|_{0,\infty}$ everywhere. -/
theorem abs_le_lpNormT_top_of_continuous {v : UnitAddCircle → ℝ} (hv : Continuous v)
    (x : UnitAddCircle) : |v x| ≤ lpNormT ∞ v := by
  have hae : ∀ᵐ y ∂(volume : Measure UnitAddCircle), |v y| ≤ lpNormT ∞ v := by
    simpa [lpNormT_def, Real.norm_eq_abs] using
      MeasureTheory.ae_le_lpNorm_exponent_top (memLp_top_unitAddCircle_of_continuous hv)
  exact forall_le_of_continuous_of_ae_le hv.abs hae x

/-- Almost-everywhere bound $|v(x)| \le M$ with $M \ge 0$ implies $\|v\|_{0,\infty} \le M$. -/
theorem lpNormT_top_le_of_ae_le {v : UnitAddCircle → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ x ∂(volume : Measure UnitAddCircle), |v x| ≤ M) : lpNormT ∞ v ≤ M := by
  rw [lpNormT_def]
  by_cases hmeas : AEStronglyMeasurable v (volume : Measure UnitAddCircle)
  · rw [← MeasureTheory.toReal_eLpNorm, MeasureTheory.eLpNorm_exponent_top hmeas]
    have hle : eLpNormEssSup v (volume : Measure UnitAddCircle) ≤ ENNReal.ofReal M :=
      MeasureTheory.eLpNormEssSup_le_of_ae_bound (by simpa [Real.norm_eq_abs] using hv)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)
  · simp [MeasureTheory.lpNorm_of_not_aestronglyMeasurable hmeas, hM]

/-- Pointwise bound $|v(x)| \le M$ with $M \ge 0$ implies $\|v\|_{0,\infty} \le M$. -/
theorem lpNormT_top_le_of_forall_le {v : UnitAddCircle → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ x : UnitAddCircle, |v x| ≤ M) : lpNormT ∞ v ≤ M :=
  lpNormT_top_le_of_ae_le hM (Eventually.of_forall hv)

/-! ### 2. Iterated periodic derivatives and Sobolev hierarchy -/

/-- Descending continuity along the quotient projection $\mathbb{R} \to \mathbb{T}$. -/
theorem continuous_of_periodicLift {v : UnitAddCircle → ℝ} (hv : Continuous (periodicLift v)) :
    Continuous v := by
  rw [periodicLift_def] at hv
  exact (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr hv

/-- Every $v \in H^s(\mathbb{T})$ ($s \ge 1$) has a $C^{s-1}$ 1-periodic lift on $\mathbb{R}$. -/
theorem contDiff_periodicLift_of_memPeriodicHs {s : ℕ} {v : UnitAddCircle → ℝ} (hs : 1 ≤ s)
    (hv : MemPeriodicHs s v) : ContDiff ℝ (s - 1 : ℕ) (periodicLift v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa using (memPeriodicHs_succ_iff m v |>.mp hv).1

/-- Every $v \in W^{s,\infty}(\mathbb{T})$ ($s \ge 1$) has a $C^{s-1}$ 1-periodic lift. -/
theorem contDiff_periodicLift_of_memPeriodicWInfty {s : ℕ} {v : UnitAddCircle → ℝ} (hs : 1 ≤ s)
    (hv : MemPeriodicWInfty s v) : ContDiff ℝ (s - 1 : ℕ) (periodicLift v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa using (memPeriodicWInfty_succ_iff m v |>.mp hv).1

/-- Every $v \in H^s(\mathbb{T})$ with $s \ge 1$ is continuous on $\mathbb{T}$. -/
theorem continuous_of_memPeriodicHs {s : ℕ} {v : UnitAddCircle → ℝ} (hs : 1 ≤ s)
    (hv : MemPeriodicHs s v) : Continuous v :=
  continuous_of_periodicLift (contDiff_periodicLift_of_memPeriodicHs hs hv).continuous

/-- Every $v \in W^{s,\infty}(\mathbb{T})$ with $s \ge 1$ is continuous on $\mathbb{T}$. -/
theorem continuous_of_memPeriodicWInfty {s : ℕ} {v : UnitAddCircle → ℝ} (hs : 1 ≤ s)
    (hv : MemPeriodicWInfty s v) : Continuous v :=
  continuous_of_periodicLift (contDiff_periodicLift_of_memPeriodicWInfty hs hv).continuous

/-- If `periodicLift v` is $C^n$, then `periodicIteratedDeriv k v` is continuous for $k \le n$. -/
theorem continuous_periodicIteratedDeriv_of_contDiff {k n : ℕ} {v : UnitAddCircle → ℝ}
    (hkn : k ≤ n) (hv : ContDiff ℝ n (periodicLift v)) :
    Continuous (periodicIteratedDeriv k v) := by
  apply continuous_of_periodicLift
  rw [periodicLift_periodicIteratedDeriv]
  exact hv.continuous_iteratedDeriv k (by exact_mod_cast hkn)

/-- For $v \in H^s(\mathbb{T})$ and $k < s$, $\partial_x^k v$ is continuous on $\mathbb{T}$. -/
theorem continuous_periodicIteratedDeriv_of_memPeriodicHs {k s : ℕ} {v : UnitAddCircle → ℝ}
    (hks : k < s) (hv : MemPeriodicHs s v) : Continuous (periodicIteratedDeriv k v) :=
  continuous_periodicIteratedDeriv_of_contDiff (by omega : k ≤ s - 1)
    (contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hv)

/-- For $v \in W^{s,\infty}(\mathbb{T})$ and $k < s$, $\partial_x^k v$ is continuous on
$\mathbb{T}$. -/
theorem continuous_periodicIteratedDeriv_of_memPeriodicWInfty {k s : ℕ} {v : UnitAddCircle → ℝ}
    (hks : k < s) (hv : MemPeriodicWInfty s v) : Continuous (periodicIteratedDeriv k v) :=
  continuous_periodicIteratedDeriv_of_contDiff (by omega : k ≤ s - 1)
    (contDiff_periodicLift_of_memPeriodicWInfty (by omega : 1 ≤ s) hv)

/-- Internal helper: composition of `iteratedDeriv` adds differentiation orders. -/
private theorem iteratedDeriv_comp_iteratedDeriv (i j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  ext x; simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- Internal helper: if $f : \mathbb{R} \to \mathbb{R}$ is $C^{m+j}$, then `iteratedDeriv j f` is
$C^m$. -/
private theorem contDiff_iteratedDeriv_nat {j m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + j : ℕ) f) : ContDiff ℝ m (iteratedDeriv j f) := by
  rw [contDiff_nat_iff_iteratedDeriv] at hf ⊢
  exact ⟨fun i hi ↦ iteratedDeriv_comp_iteratedDeriv i j f ▸ hf.1 (i + j) (by omega),
    fun i hi ↦ iteratedDeriv_comp_iteratedDeriv i j f ▸ hf.2 (i + j) (by omega)⟩

/-- Composition of periodic iterated derivatives adds differentiation orders. -/
theorem periodicIteratedDeriv_periodicIteratedDeriv (j k : ℕ) (v : UnitAddCircle → ℝ) :
    periodicIteratedDeriv j (periodicIteratedDeriv k v) = periodicIteratedDeriv (j + k) v := by
  ext x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [periodicIteratedDeriv_coe, periodicLift_periodicIteratedDeriv, periodicIteratedDeriv_coe,
    iteratedDeriv_comp_iteratedDeriv]

/-- Internal helper: $C^m$ regularity with $j < m$ gives $C^j$ and interval absolute continuity
of the $j$-th derivative. -/
private theorem contDiff_ac_of_lt {j m : ℕ} {f : ℝ → ℝ} (hjm : j < m) (hf : ContDiff ℝ m f) :
    ContDiff ℝ j f ∧
      ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv j f) a b := by
  have hc1 : ContDiff ℝ 1 (iteratedDeriv j f) :=
    contDiff_iteratedDeriv_nat (hf.of_le (by exact_mod_cast (by omega : 1 + j ≤ m)))
  exact ⟨hf.of_le (by exact_mod_cast hjm.le),
    fun _ _ _ ↦ hc1.contDiffOn.absolutelyContinuousOnInterval⟩

/-- Downward monotonicity of periodic Sobolev spaces: $H^s(\mathbb{T}) \subseteq H^k(\mathbb{T})$
for $k \le s$. -/
theorem MemPeriodicHs.mono {k s : ℕ} (hks : k ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : MemPeriodicHs k v := by
  rcases eq_or_lt_of_le hks with rfl | hlt
  · exact hv
  · cases k with
    | zero =>
        exact memPeriodicHs_zero_iff v |>.mpr
          (memLp_two_unitAddCircle_of_continuous (continuous_of_memPeriodicHs (by omega) hv))
    | succ j =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
        rw [memPeriodicHs_succ_iff] at hv ⊢
        obtain ⟨hcj, hac⟩ := contDiff_ac_of_lt (by omega : j < m) hv.1
        exact ⟨hcj, hac, memLp_two_unitAddCircle_of_continuous
          (continuous_periodicIteratedDeriv_of_contDiff (by omega) hv.1)⟩

/-- Downward monotonicity of $W^{s,\infty}(\mathbb{T})$ for $k \le s$. -/
theorem MemPeriodicWInfty.mono {k s : ℕ} (hks : k ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicWInfty s v) : MemPeriodicWInfty k v := by
  rcases eq_or_lt_of_le hks with rfl | hlt
  · exact hv
  · cases k with
    | zero =>
        exact memPeriodicWInfty_zero_iff v |>.mpr
          (memLp_top_unitAddCircle_of_continuous (continuous_of_memPeriodicWInfty (by omega) hv))
    | succ j =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
        rw [memPeriodicWInfty_succ_iff] at hv ⊢
        obtain ⟨hcj, hac⟩ := contDiff_ac_of_lt (by omega : j < m) hv.1
        exact ⟨hcj, hac, memLp_top_unitAddCircle_of_continuous
          (continuous_periodicIteratedDeriv_of_contDiff (by omega) hv.1)⟩

/-- Continuous inclusion $W^{s,\infty}(\mathbb{T}) \subseteq H^s(\mathbb{T})$. -/
theorem MemPeriodicWInfty.memPeriodicHs {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicWInfty s v) : MemPeriodicHs s v := by
  cases s with
  | zero =>
      exact memPeriodicHs_zero_iff v |>.mpr
        ((memPeriodicWInfty_zero_iff v |>.mp hv).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞))
  | succ m =>
      rw [memPeriodicWInfty_succ_iff] at hv
      exact memPeriodicHs_succ_iff m v |>.mpr
        ⟨hv.1, hv.2.1, hv.2.2.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)⟩

/-- Downward monotonicity of $W^{s,\infty}(\mathbb{R})$ for $k \le s$. -/
theorem MemWInftyR.mono {k s : ℕ} (hks : k ≤ s) {f : ℝ → ℝ} (hf : MemWInftyR s f) :
    MemWInftyR k f := by
  rcases eq_or_lt_of_le hks with rfl | hlt
  · exact hf
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
    rw [memWInftyR_succ_iff] at hf
    cases k with
    | zero => simpa [memWInftyR_zero_iff] using hf.2.2 0 (Nat.zero_le _)
    | succ j =>
        obtain ⟨hcj, hac⟩ := contDiff_ac_of_lt (by omega : j < m) hf.1
        exact memWInftyR_succ_iff j f |>.mpr ⟨hcj, hac, fun i hi ↦ hf.2.2 i (by omega)⟩

/-- For $v \in H^s(\mathbb{T})$ and $k \le s$, $\partial_x^k v \in L^2(\mathbb{T})$. -/
theorem MemPeriodicHs.memLp_periodicIteratedDeriv {k s : ℕ} (hks : k ≤ s)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    MeasureTheory.MemLp (periodicIteratedDeriv k v) 2 (volume : Measure UnitAddCircle) := by
  have hv' := hv.mono hks
  cases k with
  | zero => simpa [memPeriodicHs_zero_iff] using hv'
  | succ m => exact (memPeriodicHs_succ_iff m v |>.mp hv').2.2

/-- For $v \in W^{s,\infty}(\mathbb{T})$ and $k \le s$,
$\partial_x^k v \in L^\infty(\mathbb{T})$. -/
theorem MemPeriodicWInfty.memLp_periodicIteratedDeriv {k s : ℕ} (hks : k ≤ s)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicWInfty s v) :
    MeasureTheory.MemLp (periodicIteratedDeriv k v) ∞ (volume : Measure UnitAddCircle) := by
  have hv' := hv.mono hks
  cases k with
  | zero => simpa [memPeriodicWInfty_zero_iff] using hv'
  | succ m => exact (memPeriodicWInfty_succ_iff m v |>.mp hv').2.2

/-- Differentiating $v \in H^s(\mathbb{T})$ $k \le s$ times yields an element of
$H^{s-k}(\mathbb{T})$. -/
theorem memPeriodicHs_periodicIteratedDeriv {k s : ℕ} (hks : k ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : MemPeriodicHs (s - k) (periodicIteratedDeriv k v) := by
  rcases eq_or_lt_of_le hks with rfl | hlt
  · simp only [Nat.sub_self, memPeriodicHs_zero_iff]
    exact hv.memLp_periodicIteratedDeriv le_rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s - k)
    rw [hm, memPeriodicHs_succ_iff]
    have hs : s = (m + k) + 1 := by omega
    subst hs; rw [memPeriodicHs_succ_iff] at hv
    refine ⟨?_, fun a b hab ↦ ?_, ?_⟩
    · rw [periodicLift_periodicIteratedDeriv]; exact contDiff_iteratedDeriv_nat hv.1
    · rw [periodicLift_periodicIteratedDeriv, iteratedDeriv_comp_iteratedDeriv]
      exact hv.2.1 a b hab
    · rw [periodicIteratedDeriv_periodicIteratedDeriv, show m + 1 + k = m + k + 1 by omega]
      exact hv.2.2

/-! ### 3. Algebraic closure, translation invariance, and norm triangle inequalities -/

/-- Exact scalar homogeneity of `periodicIteratedDeriv` at every point. -/
theorem periodicIteratedDeriv_const_mul (k : ℕ) (c : ℝ) (v : UnitAddCircle → ℝ) :
    periodicIteratedDeriv k (fun x ↦ c * v x) = fun x ↦ c * periodicIteratedDeriv k v x := by
  ext x; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : periodicLift (fun y ↦ c * v y) = fun t ↦ c • periodicLift v t := by
    ext t; simp [periodicLift_apply]
  rw [periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, h,
    iteratedDeriv_fun_const_smul_field, smul_eq_mul]

/-- Exact negation of `periodicIteratedDeriv` at every point. -/
@[simp]
theorem periodicIteratedDeriv_neg (k : ℕ) (v : UnitAddCircle → ℝ) :
    periodicIteratedDeriv k (fun x ↦ -v x) = fun x ↦ -periodicIteratedDeriv k v x := by
  simpa using periodicIteratedDeriv_const_mul k (-1) v

/-- Iterated periodic derivative of a constant vanishes for $k \ge 1$. -/
theorem periodicIteratedDeriv_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    periodicIteratedDeriv k (fun _ ↦ c) = fun _ ↦ 0 := by
  ext x; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : periodicLift (fun _ : UnitAddCircle ↦ c) = fun _ : ℝ ↦ c := by
    ext t; simp [periodicLift_apply]
  rw [periodicIteratedDeriv_coe, h, iteratedDeriv_const]; simp [Nat.ne_of_gt hk]

/-- Exact additivity of `periodicIteratedDeriv` for $C^k$-lifted functions. -/
theorem periodicIteratedDeriv_add {k : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : ContDiff ℝ k (periodicLift u)) (hw : ContDiff ℝ k (periodicLift w)) :
    periodicIteratedDeriv k (fun x ↦ u x + w x) =
      fun x ↦ periodicIteratedDeriv k u x + periodicIteratedDeriv k w x := by
  ext x; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : periodicLift (fun y ↦ u y + w y) = periodicLift u + periodicLift w := by
    ext t; simp [periodicLift_apply]
  rw [periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, h,
    iteratedDeriv_add (hu.contDiffAt (x := r)) (hw.contDiffAt (x := r))]

/-- Exact subtractivity of `periodicIteratedDeriv` for $C^k$-lifted functions. -/
theorem periodicIteratedDeriv_sub {k : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : ContDiff ℝ k (periodicLift u)) (hw : ContDiff ℝ k (periodicLift w)) :
    periodicIteratedDeriv k (fun x ↦ u x - w x) =
      fun x ↦ periodicIteratedDeriv k u x - periodicIteratedDeriv k w x := by
  ext x; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : periodicLift (fun y ↦ u y - w y) = periodicLift u - periodicLift w := by
    ext t; simp [periodicLift_apply]
  rw [periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, h,
    iteratedDeriv_sub (hu.contDiffAt (x := r)) (hw.contDiffAt (x := r))]

/-- Internal helper: measure-preserving map `UnitAddCircle → ℝ` onto $Ioc(0, 1)$. -/
private theorem measurePreserving_coe_equivIoc :
    MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0)
      (volume : Measure UnitAddCircle) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1))) :=
  (measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc 1)

/-- Internal helper transferring an a.e. property on $Ioc(0, 1)$ to `UnitAddCircle`. -/
private theorem ae_unitAddCircle_of_ae_Ioc {P : UnitAddCircle → Prop}
    (h : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
      P (t : UnitAddCircle)) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), P x := by
  have h' : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
      (fun r : ℝ ↦ P (r : UnitAddCircle)) t := h
  filter_upwards [measurePreserving_coe_equivIoc.quasiMeasurePreserving.ae h'] with x hx
  change P (((AddCircle.equivIoc (1 : ℝ) 0 x : Ioc (0 : ℝ) (0 + 1)) : ℝ) : UnitAddCircle) at hx
  rwa [AddCircle.coe_equivIoc] at hx

/-- Internal helper: $C^m$ regularity and $m$-th iterated derivative of a linear combination. -/
private theorem periodicLift_linear_contDiff_iteratedDeriv {m : ℕ} (a b : ℝ)
    {u w : UnitAddCircle → ℝ} (hu : ContDiff ℝ m (periodicLift u))
    (hw : ContDiff ℝ m (periodicLift w)) :
    ContDiff ℝ m (periodicLift (fun x ↦ a * u x + b * w x)) ∧
      iteratedDeriv m (periodicLift (fun x ↦ a * u x + b * w x)) =
        (fun r ↦ a * iteratedDeriv m (periodicLift u) r) +
          (fun r ↦ b * iteratedDeriv m (periodicLift w) r) := by
  have hfun : periodicLift (fun x ↦ a * u x + b * w x) =
      (fun t ↦ a • periodicLift u t) + (fun t ↦ b • periodicLift w t) := by
    ext t; simp [periodicLift_apply]
  refine ⟨hfun ▸ (hu.const_smul a).add (hw.const_smul b), ?_⟩
  ext r
  rw [hfun, Pi.add_apply, iteratedDeriv_add ((hu.const_smul a).contDiffAt)
    ((hw.const_smul b).contDiffAt), iteratedDeriv_fun_const_smul_field,
    iteratedDeriv_fun_const_smul_field, smul_eq_mul, smul_eq_mul]

/-- Almost-everywhere linearity of $\partial_x^s$ on $H^s(\mathbb{T})$. -/
theorem periodicIteratedDeriv_linear_ae {s : ℕ} (a b : ℝ) {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    periodicIteratedDeriv s (fun x ↦ a * u x + b * w x) =ᵐ[volume]
      fun x ↦ a * periodicIteratedDeriv s u x + b * periodicIteratedDeriv s w x := by
  cases s with
  | zero => exact Eventually.of_forall fun x ↦ by simp
  | succ m =>
      rw [memPeriodicHs_succ_iff] at hu hw
      apply ae_unitAddCircle_of_ae_Ioc
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(hu.2.1 0 1 zero_le_one).ae_differentiableAt,
        (hw.2.1 0 1 zero_le_one).ae_differentiableAt] with t htu htw htIoc
      have htuIcc : t ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact ⟨htIoc.1.le, by linarith [htIoc.2]⟩
      simp only [periodicIteratedDeriv_coe, iteratedDeriv_succ,
        (periodicLift_linear_contDiff_iteratedDeriv a b hu.1 hw.1).2]
      exact (((htu htuIcc).hasDerivAt.const_mul a).add
        ((htw htuIcc).hasDerivAt.const_mul b)).deriv

/-- Almost-everywhere additivity of $\partial_x^s$ on $H^s(\mathbb{T})$. -/
theorem periodicIteratedDeriv_add_ae {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    periodicIteratedDeriv s (fun x ↦ u x + w x) =ᵐ[volume]
      fun x ↦ periodicIteratedDeriv s u x + periodicIteratedDeriv s w x := by
  simpa using periodicIteratedDeriv_linear_ae 1 1 hu hw

/-- Almost-everywhere subtractivity of $\partial_x^s$ on $H^s(\mathbb{T})$. -/
theorem periodicIteratedDeriv_sub_ae {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    periodicIteratedDeriv s (fun x ↦ u x - w x) =ᵐ[volume]
      fun x ↦ periodicIteratedDeriv s u x - periodicIteratedDeriv s w x := by
  simpa [sub_eq_add_neg] using periodicIteratedDeriv_linear_ae 1 (-1) hu hw

/-- Linear combination closure of $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.linear {s : ℕ} (a b : ℝ) {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    MemPeriodicHs s (fun x ↦ a * u x + b * w x) := by
  have hae := periodicIteratedDeriv_linear_ae a b hu hw
  cases s with
  | zero =>
      rw [memPeriodicHs_zero_iff] at hu hw ⊢; exact (hu.const_mul a).add (hw.const_mul b)
  | succ m =>
      rw [memPeriodicHs_succ_iff] at hu hw ⊢
      obtain ⟨hcd, hlin⟩ := periodicLift_linear_contDiff_iteratedDeriv a b hu.1 hw.1
      refine ⟨hcd, fun c d hcd' ↦ hlin ▸ ((hu.2.1 c d hcd').const_mul a).add
        ((hw.2.1 c d hcd').const_mul b), ?_⟩
      rw [memLp_iff, MeasureTheory.eLpNorm_congr_ae hae]
      exact memLp_iff.mp ((hu.2.2.const_mul a).add (hw.2.2.const_mul b))

/-- Additive closure of $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.add {s : ℕ} {u w : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u)
    (hw : MemPeriodicHs s w) : MemPeriodicHs s (fun x ↦ u x + w x) := by
  simpa using MemPeriodicHs.linear 1 1 hu hw

/-- Subtractive closure of $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.sub {s : ℕ} {u w : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u)
    (hw : MemPeriodicHs s w) : MemPeriodicHs s (fun x ↦ u x - w x) := by
  simpa [sub_eq_add_neg] using MemPeriodicHs.linear 1 (-1) hu hw

/-- Scalar multiplication closure of $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.const_mul {s : ℕ} (c : ℝ) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : MemPeriodicHs s (fun x ↦ c * v x) := by
  simpa using MemPeriodicHs.linear c 0 hv hv

/-- Negation closure of $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.neg {s : ℕ} {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    MemPeriodicHs s (fun x ↦ -v x) := by simpa using hv.const_mul (-1)

/-- Linear combination closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.linear {s : ℕ} (a b : ℝ) {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hw : MemPeriodicWInfty s w) :
    MemPeriodicWInfty s (fun x ↦ a * u x + b * w x) := by
  have hae := periodicIteratedDeriv_linear_ae a b hu.memPeriodicHs hw.memPeriodicHs
  cases s with
  | zero =>
      rw [memPeriodicWInfty_zero_iff] at hu hw ⊢; exact (hu.const_mul a).add (hw.const_mul b)
  | succ m =>
      rw [memPeriodicWInfty_succ_iff] at hu hw ⊢
      obtain ⟨hcd, hlin⟩ := periodicLift_linear_contDiff_iteratedDeriv a b hu.1 hw.1
      refine ⟨hcd, fun c d hcd' ↦ hlin ▸ ((hu.2.1 c d hcd').const_mul a).add
        ((hw.2.1 c d hcd').const_mul b), ?_⟩
      rw [memLp_iff, MeasureTheory.eLpNorm_congr_ae hae]
      exact memLp_iff.mp ((hu.2.2.const_mul a).add (hw.2.2.const_mul b))

/-- Additive closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.add {s : ℕ} {u w : UnitAddCircle → ℝ} (hu : MemPeriodicWInfty s u)
    (hw : MemPeriodicWInfty s w) : MemPeriodicWInfty s (fun x ↦ u x + w x) := by
  simpa using MemPeriodicWInfty.linear 1 1 hu hw

/-- Subtractive closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.sub {s : ℕ} {u w : UnitAddCircle → ℝ} (hu : MemPeriodicWInfty s u)
    (hw : MemPeriodicWInfty s w) : MemPeriodicWInfty s (fun x ↦ u x - w x) := by
  simpa [sub_eq_add_neg] using MemPeriodicWInfty.linear 1 (-1) hu hw

/-- Scalar multiplication closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.const_mul {s : ℕ} (c : ℝ) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicWInfty s v) : MemPeriodicWInfty s (fun x ↦ c * v x) := by
  simpa using MemPeriodicWInfty.linear c 0 hv hv

/-- Negation closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.neg {s : ℕ} {v : UnitAddCircle → ℝ} (hv : MemPeriodicWInfty s v) :
    MemPeriodicWInfty s (fun x ↦ -v x) := by simpa using hv.const_mul (-1)

/-- Exact commutation of `periodicIteratedDeriv` with spatial translation on $\mathbb{T}$. -/
theorem periodicIteratedDeriv_translate (k : ℕ) (v : UnitAddCircle → ℝ) (c : ℝ)
    (x : UnitAddCircle) :
    periodicIteratedDeriv k (fun y ↦ v (y + (c : UnitAddCircle))) x =
      periodicIteratedDeriv k v (x + (c : UnitAddCircle)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hadd : (r : UnitAddCircle) + (c : UnitAddCircle) = ((r + c : ℝ) : UnitAddCircle) := by simp
  have hlift : periodicLift (fun y ↦ v (y + (c : UnitAddCircle))) =
      fun t ↦ periodicLift v (t + c) := by ext t; simp [periodicLift_apply]
  rw [hadd, periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, hlift,
    iteratedDeriv_comp_add_const]

/-- Commutation of `periodicIteratedDeriv` with arbitrary `UnitAddCircle` translation. -/
theorem periodicIteratedDeriv_translate_unit (k : ℕ) (v : UnitAddCircle → ℝ)
    (c x : UnitAddCircle) :
    periodicIteratedDeriv k (fun y ↦ v (y + c)) x = periodicIteratedDeriv k v (x + c) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact periodicIteratedDeriv_translate k v r x

/-- Commutation of `periodicIteratedDeriv` with subtractive `UnitAddCircle` translation. -/
theorem periodicIteratedDeriv_translate_sub_unit (k : ℕ) (v : UnitAddCircle → ℝ)
    (c x : UnitAddCircle) :
    periodicIteratedDeriv k (fun y ↦ v (y - c)) x = periodicIteratedDeriv k v (x - c) := by
  simpa [sub_eq_add_neg] using periodicIteratedDeriv_translate_unit k v (-c) x

/-- Internal helper: right-shifting a real function preserves `AbsolutelyContinuousOnInterval`. -/
private theorem absolutelyContinuousOnInterval_comp_add_right {f : ℝ → ℝ} {a b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f (a + c) (b + c)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (t + c)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε; obtain ⟨δ, hδ, hE⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hEd hsum ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ ((E.2 i).1 + c, (E.2 i).2 + c))
  have huIcc : ∀ x : ℝ, x ∈ uIcc a b → x + c ∈ uIcc (a + c) (b + c) := fun x hx ↦ by
    rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
  have huIoc : ∀ (p : ℝ × ℝ) (x : ℝ), x ∈ uIoc (p.1 + c) (p.2 + c) → x - c ∈ uIoc p.1 p.2 :=
    fun p x hp ↦ by
      rcases mem_uIoc.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIoc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIoc.mpr (Or.inr ⟨by linarith, by linarith⟩)
  have hE'd : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (a + c) (b + c) := by
    refine ⟨fun i hi ↦ ⟨huIcc _ (hEd.1 i hi).1, huIcc _ (hEd.1 i hi).2⟩, fun i hi j hj hij ↦ ?_⟩
    have hdisj := hEd.2 hi hj hij
    rw [Function.onFun, Set.disjoint_left] at hdisj ⊢
    exact fun x hxi hxj ↦ hdisj (huIoc (E.2 i) x hxi) (huIoc (E.2 j) x hxj)
  simpa [E'] using hE E' hE'd (by simpa [E', dist_add_right] using hsum)

/-- Translation closure of $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.translate {s : ℕ} {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v)
    (c : UnitAddCircle) : MemPeriodicHs s (fun x ↦ v (x + c)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
  cases s with
  | zero =>
      rw [memPeriodicHs_zero_iff] at hv ⊢
      exact (memLp_translate_iff v (r : UnitAddCircle)).mpr hv
  | succ m =>
      rw [memPeriodicHs_succ_iff] at hv ⊢
      have hlift : periodicLift (fun x ↦ v (x + (r : UnitAddCircle))) =
          fun t ↦ periodicLift v (t + r) := by ext t; simp [periodicLift_apply]
      refine ⟨hlift ▸ hv.1.comp (contDiff_id.add contDiff_const), fun a b hab ↦ ?_, ?_⟩
      · rw [hlift, iteratedDeriv_comp_add_const]
        exact absolutelyContinuousOnInterval_comp_add_right (hv.2.1 (a + r) (b + r) (by linarith))
      · rw [funext (periodicIteratedDeriv_translate (m + 1) v r)]
        exact (memLp_translate_iff _ _).mpr hv.2.2

/-- Subtractive translation closure of $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.translate_sub {s : ℕ} {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v)
    (c : UnitAddCircle) : MemPeriodicHs s (fun x ↦ v (x - c)) := by
  simpa [sub_eq_add_neg] using hv.translate (-c)

/-- Translation closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.translate {s : ℕ} {v : UnitAddCircle → ℝ} (hv : MemPeriodicWInfty s v)
    (c : UnitAddCircle) : MemPeriodicWInfty s (fun x ↦ v (x + c)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
  cases s with
  | zero =>
      rw [memPeriodicWInfty_zero_iff] at hv ⊢
      exact (memLp_translate_iff v (r : UnitAddCircle)).mpr hv
  | succ m =>
      rw [memPeriodicWInfty_succ_iff] at hv ⊢
      have hlift : periodicLift (fun x ↦ v (x + (r : UnitAddCircle))) =
          fun t ↦ periodicLift v (t + r) := by ext t; simp [periodicLift_apply]
      refine ⟨hlift ▸ hv.1.comp (contDiff_id.add contDiff_const), fun a b hab ↦ ?_, ?_⟩
      · rw [hlift, iteratedDeriv_comp_add_const]
        exact absolutelyContinuousOnInterval_comp_add_right (hv.2.1 (a + r) (b + r) (by linarith))
      · rw [funext (periodicIteratedDeriv_translate (m + 1) v r)]
        exact (memLp_translate_iff _ _).mpr hv.2.2

/-- Subtractive translation closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.translate_sub {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicWInfty s v) (c : UnitAddCircle) :
    MemPeriodicWInfty s (fun x ↦ v (x - c)) := by simpa [sub_eq_add_neg] using hv.translate (-c)

/-- Translation invariance of `sobolevSeminormT`. -/
theorem sobolevSeminormT_translate (s : ℕ) (p : ℝ≥0∞) (v : UnitAddCircle → ℝ)
    (c : UnitAddCircle) : sobolevSeminormT s p (fun x ↦ v (x + c)) = sobolevSeminormT s p v := by
  rw [sobolevSeminormT_def, sobolevSeminormT_def,
    funext (periodicIteratedDeriv_translate_unit s v c), lpNormT_translate]

/-- Subtractive translation invariance of `sobolevSeminormT`. -/
theorem sobolevSeminormT_translate_sub (s : ℕ) (p : ℝ≥0∞) (v : UnitAddCircle → ℝ)
    (c : UnitAddCircle) : sobolevSeminormT s p (fun x ↦ v (x - c)) = sobolevSeminormT s p v := by
  simpa [sub_eq_add_neg] using sobolevSeminormT_translate s p v (-c)

/-- Translation invariance of `sobolevNormT`. -/
theorem sobolevNormT_translate (s : ℕ) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    sobolevNormT s (fun x ↦ v (x + c)) = sobolevNormT s v := by
  simp [sobolevNormT_def, sobolevSeminormT_translate]

/-- Subtractive translation invariance of `sobolevNormT`. -/
theorem sobolevNormT_translate_sub (s : ℕ) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    sobolevNormT s (fun x ↦ v (x - c)) = sobolevNormT s v := by
  simpa [sub_eq_add_neg] using sobolevNormT_translate s v (-c)

/-- Translation invariance of `hsStarNorm`. -/
theorem hsStarNorm_translate (s : ℕ) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    hsStarNorm s (fun x ↦ v (x + c)) = hsStarNorm s v := by
  simp [hsStarNorm_def, lpNormT_translate, sobolevSeminormT_translate]

/-- Subtractive translation invariance of `hsStarNorm`. -/
theorem hsStarNorm_translate_sub (s : ℕ) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    hsStarNorm s (fun x ↦ v (x - c)) = hsStarNorm s v := by
  simpa [sub_eq_add_neg] using hsStarNorm_translate s v (-c)

/-- Translation invariance of `hsWeightedNorm`. -/
theorem hsWeightedNorm_translate (s : ℕ) (h dt : ℝ) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    hsWeightedNorm s h dt (fun x ↦ v (x + c)) = hsWeightedNorm s h dt v := by
  simp [hsWeightedNorm_def, lpNormT_translate, sobolevSeminormT_translate]

/-- Subtractive translation invariance of `hsWeightedNorm`. -/
theorem hsWeightedNorm_translate_sub (s : ℕ) (h dt : ℝ) (v : UnitAddCircle → ℝ)
    (c : UnitAddCircle) :
    hsWeightedNorm s h dt (fun x ↦ v (x - c)) = hsWeightedNorm s h dt v := by
  simpa [sub_eq_add_neg] using hsWeightedNorm_translate s h dt v (-c)

/-- Translation invariance of `wInftyNormT`. -/
theorem wInftyNormT_translate (s : ℕ) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    wInftyNormT s (fun x ↦ v (x + c)) = wInftyNormT s v := by
  simp [wInftyNormT_def, sobolevSeminormT_translate]

/-- Subtractive translation invariance of `wInftyNormT`. -/
theorem wInftyNormT_translate_sub (s : ℕ) (v : UnitAddCircle → ℝ) (c : UnitAddCircle) :
    wInftyNormT s (fun x ↦ v (x - c)) = wInftyNormT s v := by
  simpa [sub_eq_add_neg] using wInftyNormT_translate s v (-c)

/-- Scalar homogeneity of `sobolevSeminormT`. -/
theorem sobolevSeminormT_const_mul (s : ℕ) (p : ℝ≥0∞) (c : ℝ) (v : UnitAddCircle → ℝ) :
    sobolevSeminormT s p (fun x ↦ c * v x) = |c| * sobolevSeminormT s p v := by
  rw [sobolevSeminormT_def, sobolevSeminormT_def, periodicIteratedDeriv_const_mul,
    lpNormT_const_smul]

/-- Negation invariance of `sobolevSeminormT`. -/
@[simp]
theorem sobolevSeminormT_neg (s : ℕ) (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) :
    sobolevSeminormT s p (fun x ↦ -v x) = sobolevSeminormT s p v := by
  simpa using sobolevSeminormT_const_mul s p (-1) v

/-- Vanishing of `sobolevSeminormT` on constants for $s \ge 1$. -/
theorem sobolevSeminormT_const {s : ℕ} (hs : 1 ≤ s) (p : ℝ≥0∞) (c : ℝ) :
    sobolevSeminormT s p (fun _ ↦ c) = 0 := by
  rw [sobolevSeminormT_def, periodicIteratedDeriv_const hs, lpNormT_zero]

/-- Internal helper: `lpNormT` respects a.e. equality on `UnitAddCircle`. -/
private theorem lpNormT_congr_ae (p : ℝ≥0∞) {f g : UnitAddCircle → ℝ} (h : f =ᵐ[volume] g) :
    lpNormT p f = lpNormT p g := by
  rw [lpNormT_def, lpNormT_def, ← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm,
    MeasureTheory.eLpNorm_congr_ae h]

/-- Triangle inequality for `sobolevSeminormT s 2` on $H^s(\mathbb{T})$. -/
theorem sobolevSeminormT_add_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    sobolevSeminormT s 2 (fun x ↦ u x + w x) ≤
      sobolevSeminormT s 2 u + sobolevSeminormT s 2 w := by
  rw [sobolevSeminormT_def, sobolevSeminormT_def, sobolevSeminormT_def,
    lpNormT_congr_ae 2 (periodicIteratedDeriv_add_ae hu hw)]
  exact lpNormT_add_le (by norm_num) (hu.memLp_periodicIteratedDeriv le_rfl)

/-- Subtraction triangle inequality for `sobolevSeminormT s 2` on $H^s(\mathbb{T})$. -/
theorem sobolevSeminormT_sub_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    sobolevSeminormT s 2 (fun x ↦ u x - w x) ≤
      sobolevSeminormT s 2 u + sobolevSeminormT s 2 w := by
  simpa [sub_eq_add_neg] using sobolevSeminormT_add_le hu hw.neg

/-- Triangle inequality for `sobolevSeminormT s ∞` on $W^{s,\infty}(\mathbb{T})$. -/
theorem sobolevSeminormT_top_add_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hw : MemPeriodicWInfty s w) :
    sobolevSeminormT s ∞ (fun x ↦ u x + w x) ≤
      sobolevSeminormT s ∞ u + sobolevSeminormT s ∞ w := by
  rw [sobolevSeminormT_def, sobolevSeminormT_def, sobolevSeminormT_def,
    lpNormT_congr_ae ∞ (periodicIteratedDeriv_add_ae hu.memPeriodicHs hw.memPeriodicHs)]
  exact lpNormT_add_le (by simp) (hu.memLp_periodicIteratedDeriv le_rfl)

/-- Subtraction triangle inequality for `sobolevSeminormT s ∞` on $W^{s,\infty}(\mathbb{T})$. -/
theorem sobolevSeminormT_top_sub_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hw : MemPeriodicWInfty s w) :
    sobolevSeminormT s ∞ (fun x ↦ u x - w x) ≤
      sobolevSeminormT s ∞ u + sobolevSeminormT s ∞ w := by
  simpa [sub_eq_add_neg] using sobolevSeminormT_top_add_le hu hw.neg

/-- Internal helper: finite-sum Euclidean Minkowski inequality. -/
private theorem sqrt_sum_sq_le_add {ι : Type*} (I : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hle : ∀ i ∈ I, c i ≤ a i + b i) :
    Real.sqrt (∑ i ∈ I, c i ^ 2) ≤
      Real.sqrt (∑ i ∈ I, a i ^ 2) + Real.sqrt (∑ i ∈ I, b i ^ 2) := by
  set A := Real.sqrt (∑ i ∈ I, a i ^ 2)
  set B := Real.sqrt (∑ i ∈ I, b i ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = ∑ i ∈ I, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hBsq : B ^ 2 = ∑ i ∈ I, b i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs : ∑ i ∈ I, a i * b i ≤ A * B := by
    have hnn : 0 ≤ ∑ i ∈ I, a i * b i :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (hb i hi)
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq I a b
    rw [← hAsq, ← hBsq, ← mul_pow] at hsq
    simpa [Real.sqrt_sq hnn, Real.sqrt_sq (mul_nonneg hA0 hB0)] using Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_le_left (add_nonneg hA0 hB0)]
  calc ∑ i ∈ I, c i ^ 2
      ≤ ∑ i ∈ I, (a i + b i) ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (hc i hi) (hle i hi) 2
    _ = (∑ i ∈ I, a i ^ 2) + 2 * (∑ i ∈ I, a i * b i) + (∑ i ∈ I, b i ^ 2) := by
        have hring : ∀ i, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun _ ↦ by ring
        simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A ^ 2 + 2 * (A * B) + B ^ 2 := by linarith [hAsq, hBsq, hcs]
    _ = (A + B) ^ 2 := by ring

/-- Scalar homogeneity of `sobolevNormT`. -/
theorem sobolevNormT_const_mul (s : ℕ) (c : ℝ) (v : UnitAddCircle → ℝ) :
    sobolevNormT s (fun x ↦ c * v x) = |c| * sobolevNormT s v := by
  rw [sobolevNormT_def, sobolevNormT_def]
  have h : (∑ k ∈ Finset.range (s + 1), sobolevSeminormT k 2 (fun x ↦ c * v x) ^ 2) =
      |c| ^ 2 * ∑ k ∈ Finset.range (s + 1), sobolevSeminormT k 2 v ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sobolevSeminormT_const_mul, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

/-- Negation invariance of `sobolevNormT`. -/
@[simp]
theorem sobolevNormT_neg (s : ℕ) (v : UnitAddCircle → ℝ) :
    sobolevNormT s (fun x ↦ -v x) = sobolevNormT s v := by
  simpa using sobolevNormT_const_mul s (-1) v

/-- Triangle inequality for `sobolevNormT` on $H^s(\mathbb{T})$. -/
theorem sobolevNormT_add_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    sobolevNormT s (fun x ↦ u x + w x) ≤ sobolevNormT s u + sobolevNormT s w := by
  rw [sobolevNormT_def, sobolevNormT_def, sobolevNormT_def]
  exact sqrt_sum_sq_le_add (Finset.range (s + 1))
    (fun k ↦ sobolevSeminormT k 2 u) (fun k ↦ sobolevSeminormT k 2 w)
    (fun k ↦ sobolevSeminormT k 2 (fun x ↦ u x + w x))
    (fun k _ ↦ sobolevSeminormT_nonneg k 2 u) (fun k _ ↦ sobolevSeminormT_nonneg k 2 w)
    (fun k _ ↦ sobolevSeminormT_nonneg k 2 _)
    (fun k hk ↦ sobolevSeminormT_add_le (hu.mono (Finset.mem_range_succ_iff.mp hk))
      (hw.mono (Finset.mem_range_succ_iff.mp hk)))

/-- Subtraction triangle inequality for `sobolevNormT` on $H^s(\mathbb{T})$. -/
theorem sobolevNormT_sub_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    sobolevNormT s (fun x ↦ u x - w x) ≤ sobolevNormT s u + sobolevNormT s w := by
  simpa [sub_eq_add_neg] using sobolevNormT_add_le hu hw.neg

/-- Internal helper: 2-term Euclidean Minkowski inequality. -/
private theorem sqrt_pair_sq_le_add {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : c₁ ≤ a₁ + b₁) (h₂ : c₂ ≤ a₂ + b₂) :
    Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have h := sqrt_sum_sq_le_add (Finset.range 2)
    (fun i ↦ if i = 0 then a₁ else a₂) (fun i ↦ if i = 0 then b₁ else b₂)
    (fun i ↦ if i = 0 then c₁ else c₂)
    (fun _ _ ↦ by split_ifs <;> assumption) (fun _ _ ↦ by split_ifs <;> assumption)
    (fun _ _ ↦ by split_ifs <;> assumption) (fun _ _ ↦ by split_ifs <;> assumption)
  simpa [Finset.sum_range_succ] using h

/-- Scalar homogeneity of `hsStarNorm`. -/
theorem hsStarNorm_const_mul (s : ℕ) (c : ℝ) (v : UnitAddCircle → ℝ) :
    hsStarNorm s (fun x ↦ c * v x) = |c| * hsStarNorm s v := by
  rw [hsStarNorm_def, hsStarNorm_def, lpNormT_const_smul, sobolevSeminormT_const_mul]
  rw [show (|c| * lpNormT 2 v) ^ 2 + (|c| * sobolevSeminormT s 2 v) ^ 2 =
    |c| ^ 2 * (lpNormT 2 v ^ 2 + sobolevSeminormT s 2 v ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

/-- Negation invariance of `hsStarNorm`. -/
@[simp]
theorem hsStarNorm_neg (s : ℕ) (v : UnitAddCircle → ℝ) :
    hsStarNorm s (fun x ↦ -v x) = hsStarNorm s v := by simpa using hsStarNorm_const_mul s (-1) v

/-- Triangle inequality for `hsStarNorm` on $H^s(\mathbb{T})$. -/
theorem hsStarNorm_add_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    hsStarNorm s (fun x ↦ u x + w x) ≤ hsStarNorm s u + hsStarNorm s w := by
  rw [hsStarNorm_def, hsStarNorm_def, hsStarNorm_def]
  exact sqrt_pair_sq_le_add (lpNormT_nonneg 2 u) (sobolevSeminormT_nonneg s 2 u)
    (lpNormT_nonneg 2 w) (sobolevSeminormT_nonneg s 2 w) (lpNormT_nonneg 2 _)
    (sobolevSeminormT_nonneg s 2 _)
    (lpNormT_add_le (by norm_num) (memPeriodicHs_zero_iff u |>.mp (hu.mono (Nat.zero_le s))))
    (sobolevSeminormT_add_le hu hw)

/-- Subtraction triangle inequality for `hsStarNorm` on $H^s(\mathbb{T})$. -/
theorem hsStarNorm_sub_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    hsStarNorm s (fun x ↦ u x - w x) ≤ hsStarNorm s u + hsStarNorm s w := by
  simpa [sub_eq_add_neg] using hsStarNorm_add_le hu hw.neg

/-- Scalar homogeneity of `hsWeightedNorm`. -/
theorem hsWeightedNorm_const_mul (s : ℕ) (h dt c : ℝ) (v : UnitAddCircle → ℝ) :
    hsWeightedNorm s h dt (fun x ↦ c * v x) = |c| * hsWeightedNorm s h dt v := by
  rw [hsWeightedNorm_def, hsWeightedNorm_def, lpNormT_const_smul, sobolevSeminormT_const_mul]
  rw [show (|c| * lpNormT 2 v) ^ 2 + (h ^ (2 * s) / dt) * (|c| * sobolevSeminormT s 2 v) ^ 2 =
    |c| ^ 2 * (lpNormT 2 v ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 v ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

/-- Negation invariance of `hsWeightedNorm`. -/
@[simp]
theorem hsWeightedNorm_neg (s : ℕ) (h dt : ℝ) (v : UnitAddCircle → ℝ) :
    hsWeightedNorm s h dt (fun x ↦ -v x) = hsWeightedNorm s h dt v := by simp [hsWeightedNorm_def]

/-- Triangle inequality for `hsWeightedNorm` when $h \ge 0$ and $\Delta t > 0$. -/
theorem hsWeightedNorm_add_le {h dt : ℝ} {s : ℕ} (hh : 0 ≤ h) (hdt : 0 < dt)
    {u w : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    hsWeightedNorm s h dt (fun x ↦ u x + w x) ≤
      hsWeightedNorm s h dt u + hsWeightedNorm s h dt w := by
  set α := Real.sqrt (h ^ (2 * s) / dt)
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hrw : ∀ f : UnitAddCircle → ℝ, hsWeightedNorm s h dt f =
      Real.sqrt (lpNormT 2 f ^ 2 + (α * sobolevSeminormT s 2 f) ^ 2) := fun f ↦ by
    rw [hsWeightedNorm_def, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hrw, hrw, hrw]
  exact sqrt_pair_sq_le_add (lpNormT_nonneg 2 u) (by positivity [sobolevSeminormT_nonneg s 2 u])
    (lpNormT_nonneg 2 w) (by positivity [sobolevSeminormT_nonneg s 2 w]) (lpNormT_nonneg 2 _)
    (by positivity [sobolevSeminormT_nonneg s 2 (fun x ↦ u x + w x)])
    (lpNormT_add_le (by norm_num) (memPeriodicHs_zero_iff u |>.mp (hu.mono (Nat.zero_le s))))
    ((mul_le_mul_of_nonneg_left (sobolevSeminormT_add_le hu hw) hα0).trans_eq (mul_add _ _ _))

/-- Subtraction triangle inequality for `hsWeightedNorm` on $H^s(\mathbb{T})$. -/
theorem hsWeightedNorm_sub_le {h dt : ℝ} {s : ℕ} (hh : 0 ≤ h) (hdt : 0 < dt)
    {u w : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) (hw : MemPeriodicHs s w) :
    hsWeightedNorm s h dt (fun x ↦ u x - w x) ≤
      hsWeightedNorm s h dt u + hsWeightedNorm s h dt w := by
  simpa [sub_eq_add_neg] using hsWeightedNorm_add_le hh hdt hu hw.neg

/-- Monotonicity of `wInftyNormT` in the differentiation order $s$. -/
theorem wInftyNormT_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (v : UnitAddCircle → ℝ) :
    wInftyNormT s₁ v ≤ wInftyNormT s₂ v := by
  rw [wInftyNormT_def]
  exact Finset.sup'_le _ _ fun k hk ↦
    sobolevSeminormT_top_le_wInftyNormT ((Finset.mem_range_succ_iff.mp hk).trans h) v

/-- Scalar homogeneity of `wInftyNormT`. -/
theorem wInftyNormT_const_mul (s : ℕ) (c : ℝ) (v : UnitAddCircle → ℝ) :
    wInftyNormT s (fun x ↦ c * v x) = |c| * wInftyNormT s v := by
  apply le_antisymm
  · rw [wInftyNormT_def]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [sobolevSeminormT_const_mul]
    exact mul_le_mul_of_nonneg_left
      (sobolevSeminormT_top_le_wInftyNormT (Finset.mem_range_succ_iff.mp hk) v) (abs_nonneg c)
  · rcases eq_or_lt_of_le (abs_nonneg c) with h0 | hpos
    · rw [← h0, zero_mul]; exact wInftyNormT_nonneg s _
    · rw [← le_div_iff₀' hpos, wInftyNormT_def]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      rw [le_div_iff₀' hpos, ← sobolevSeminormT_const_mul]
      exact sobolevSeminormT_top_le_wInftyNormT (Finset.mem_range_succ_iff.mp hk) _

/-- Negation invariance of `wInftyNormT`. -/
@[simp]
theorem wInftyNormT_neg (s : ℕ) (v : UnitAddCircle → ℝ) :
    wInftyNormT s (fun x ↦ -v x) = wInftyNormT s v := by
  simpa using wInftyNormT_const_mul s (-1) v

/-- Triangle inequality for `wInftyNormT` on $W^{s,\infty}(\mathbb{T})$. -/
theorem wInftyNormT_add_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hw : MemPeriodicWInfty s w) :
    wInftyNormT s (fun x ↦ u x + w x) ≤ wInftyNormT s u + wInftyNormT s w := by
  rw [wInftyNormT_def]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hks := Finset.mem_range_succ_iff.mp hk
  exact (sobolevSeminormT_top_add_le (hu.mono hks) (hw.mono hks)).trans
    (add_le_add (sobolevSeminormT_top_le_wInftyNormT hks u)
      (sobolevSeminormT_top_le_wInftyNormT hks w))

/-- Subtraction triangle inequality for `wInftyNormT` on $W^{s,\infty}(\mathbb{T})$. -/
theorem wInftyNormT_sub_le {s : ℕ} {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hw : MemPeriodicWInfty s w) :
    wInftyNormT s (fun x ↦ u x - w x) ≤ wInftyNormT s u + wInftyNormT s w := by
  simpa [sub_eq_add_neg] using wInftyNormT_add_le hu hw.neg

/-! ### 4. Periodic FTC, integration by parts, norm equivalence, and 1D Sobolev embedding -/

/-- Fundamental theorem of calculus for the 1-periodic lift of $g \in H^1(\mathbb{T})$. -/
theorem periodicLift_sub_eq_intervalIntegral_deriv {g : UnitAddCircle → ℝ}
    (hg : MemPeriodicHs 1 g) (a b : ℝ) :
    periodicLift g b - periodicLift g a = ∫ t in a..b, iteratedDeriv 1 (periodicLift g) t := by
  rw [memPeriodicHs_succ_iff] at hg
  have hac : AbsolutelyContinuousOnInterval (periodicLift g) a b := by
    rcases le_total a b with hab | hba
    · simpa using hg.2.1 a b hab
    · simpa using (hg.2.1 b a hba).symm
  rw [iteratedDeriv_one, hac.integral_deriv_eq_sub]

/-- Internal helper: $\|u\|_{0,1} \le \|u\|_{0,2}$ on `UnitAddCircle`. -/
private theorem integral_abs_le_lpNormT_two {u : UnitAddCircle → ℝ}
    (hu : MeasureTheory.MemLp u 2 (volume : Measure UnitAddCircle)) :
    ∫ x : UnitAddCircle, |u x| ≤ lpNormT 2 u := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨volume_unitAddCircle_univ⟩
  have hl1 : ∫ x : UnitAddCircle, |u x| = lpNormT 1 u := by
    simpa [lpNormT_def, Real.norm_eq_abs] using
      (MeasureTheory.lpNorm_one_eq_integral_norm hu.aestronglyMeasurable).symm
  rw [hl1, lpNormT_def, lpNormT_def, ← MeasureTheory.toReal_eLpNorm,
    ← MeasureTheory.toReal_eLpNorm]
  exact ENNReal.toReal_mono (memLp_iff.mp hu).ne
    (MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Sharp 1D periodic pointwise bound $|v(x)| \le \|v\|_{0,2} + |v|_{1,2}$ for
$v \in H^1(\mathbb{T})$. -/
theorem abs_le_lpNormT_two_add_seminorm {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs 1 v)
    (x : UnitAddCircle) : |v x| ≤ lpNormT 2 v + sobolevSeminormT 1 2 v := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hv0 := memPeriodicHs_zero_iff v |>.mp (hv.mono (Nat.zero_le 1))
  set D := ∫ t in x₀..(x₀ + 1), |periodicLift (periodicIteratedDeriv 1 v) t|
  have hD_le : D ≤ sobolevSeminormT 1 2 v := by
    have hD_eq : D = ∫ z : UnitAddCircle, |periodicIteratedDeriv 1 v z| := by
      rw [integral_unitAddCircle_eq_intervalIntegral (fun z ↦ |periodicIteratedDeriv 1 v z|) x₀]
      simp [D, periodicLift_apply]
    rw [hD_eq, sobolevSeminormT_def]
    exact integral_abs_le_lpNormT_two (hv.memLp_periodicIteratedDeriv le_rfl)
  have hv_int : IntervalIntegrable (fun y ↦ |periodicLift v y|) volume x₀ (x₀ + 1) :=
    (contDiff_periodicLift_of_memPeriodicHs le_rfl hv).continuous.abs.intervalIntegrable
      x₀ (x₀ + 1)
  have hderiv_int : IntervalIntegrable
      (fun t ↦ |periodicLift (periodicIteratedDeriv 1 v) t|) volume x₀ (x₀ + 1) := by
    rw [periodicLift_periodicIteratedDeriv, iteratedDeriv_one]
    have hac : AbsolutelyContinuousOnInterval (periodicLift v) x₀ (x₀ + 1) := by
      simpa using (memPeriodicHs_succ_iff 0 v |>.mp hv).2.1 x₀ (x₀ + 1) (by linarith)
    exact hac.intervalIntegrable_deriv.norm
  have hpt : ∀ y ∈ Icc x₀ (x₀ + 1), |periodicLift v x₀| ≤ |periodicLift v y| + D := fun y hy ↦ by
    have hftc := periodicLift_sub_eq_intervalIntegral_deriv hv x₀ y
    have hsub : periodicLift v x₀ =
        periodicLift v y - ∫ t in x₀..y, periodicLift (periodicIteratedDeriv 1 v) t := by
      rw [periodicLift_periodicIteratedDeriv]; linarith
    have hint_le : |∫ t in x₀..y, periodicLift (periodicIteratedDeriv 1 v) t| ≤ D :=
      (intervalIntegral.abs_integral_le_integral_abs hy.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hderiv_int)
    have habs := abs_sub (periodicLift v y)
      (∫ t in x₀..y, periodicLift (periodicIteratedDeriv 1 v) t)
    rw [← hsub] at habs; linarith
  have hint_bound := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (hv_int.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hv_int
    intervalIntegrable_const, intervalIntegral.integral_const,
    show x₀ + 1 - x₀ = 1 by ring, one_smul, one_smul] at hint_bound
  have hv_eq : (∫ y in x₀..(x₀ + 1), |periodicLift v y|) = ∫ z : UnitAddCircle, |v z| := by
    rw [integral_unitAddCircle_eq_intervalIntegral (fun z ↦ |v z|) x₀]; simp [periodicLift_apply]
  rw [hv_eq] at hint_bound; rw [← periodicLift_apply v x₀]
  linarith [integral_abs_le_lpNormT_two hv0]

/-- 1D periodic Sobolev embedding, pointwise form:
$|v(x)| \le \sqrt{2}\, \|v\|_{1,2}$ for all $v \in H^1(\mathbb{T})$ and $x \in \mathbb{T}$. -/
theorem abs_le_sqrt_two_mul_sobolevNormT_one {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs 1 v)
    (x : UnitAddCircle) : |v x| ≤ Real.sqrt 2 * sobolevNormT 1 v := by
  have hpt := abs_le_lpNormT_two_add_seminorm hv x
  set a := lpNormT 2 v; set b := sobolevSeminormT 1 2 v
  have ha : 0 ≤ a := lpNormT_nonneg 2 v; have hb : 0 ≤ b := sobolevSeminormT_nonneg 1 2 v
  have hnorm_sq : sobolevNormT 1 v ^ 2 = a ^ 2 + b ^ 2 := by
    rw [sobolevNormT_sq]; simp [Finset.sum_range_succ, a, b]
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt 2 * sobolevNormT 1 v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, hnorm_sq]; nlinarith [sq_nonneg (a - b)]
  have hrhs : 0 ≤ Real.sqrt 2 * sobolevNormT 1 v :=
    mul_nonneg (Real.sqrt_nonneg 2) (sobolevNormT_nonneg 1 v)
  nlinarith [sq_nonneg (a + b), sq_nonneg (Real.sqrt 2 * sobolevNormT 1 v)]

/-- 1D periodic Sobolev embedding, $L^\infty$ form:
$\|v\|_{0,\infty} \le \sqrt{2}\, \|v\|_{1,2}$ for all $v \in H^1(\mathbb{T})$. -/
theorem lpNormT_top_le_sqrt_two_mul_sobolevNormT_one {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs 1 v) : lpNormT ∞ v ≤ Real.sqrt 2 * sobolevNormT 1 v :=
  lpNormT_top_le_of_forall_le (mul_nonneg (Real.sqrt_nonneg 2) (sobolevNormT_nonneg 1 v))
    (abs_le_sqrt_two_mul_sobolevNormT_one hv)

/-- Internal helper: Cauchy–Schwarz inequality on `UnitAddCircle`. -/
private theorem abs_integral_mul_le_lpNormT_two {u w : UnitAddCircle → ℝ}
    (hu : MeasureTheory.MemLp u 2 (volume : Measure UnitAddCircle))
    (hw : MeasureTheory.MemLp w 2 (volume : Measure UnitAddCircle)) :
    |∫ x : UnitAddCircle, u x * w x| ≤ lpNormT 2 u * lpNormT 2 w := by
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hnorm : |∫ x : UnitAddCircle, u x * w x| ≤ ∫ x : UnitAddCircle, |u x| * |w x| := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (fun x : UnitAddCircle ↦ u x * w x))
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (h2 ▸ hu.abs) (h2 ▸ hw.abs)
  have hrpow : ∀ (g : UnitAddCircle → ℝ),
      MeasureTheory.MemLp g 2 (volume : Measure UnitAddCircle) →
      (∫ x : UnitAddCircle, |g x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = lpNormT 2 g := fun g hg ↦ by
    have hsq : (∫ x : UnitAddCircle, |g x| ^ (2 : ℝ)) = lpNormT 2 g ^ 2 := by
      rw [lpNormT_two_sq_eq_integral hg]; congr 1; ext x; rw [Real.rpow_two, sq_abs]
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (lpNormT_nonneg 2 g)]
  rw [hrpow u hu, hrpow w hw] at hholder
  exact hnorm.trans hholder

/-- Periodic integration by parts for adjacent Sobolev derivatives: for $v \in H^s(\mathbb{T})$
with $1 \le k$ and $k + 1 \le s$,
$\int_{\mathbb{T}} (\partial_x^k v)^2 =
  -\int_{\mathbb{T}} (\partial_x^{k-1} v)(\partial_x^{k+1} v)$. -/
theorem integral_periodicIteratedDeriv_sq_eq_neg {k s : ℕ} (hk : 1 ≤ k) (hks : k + 1 ≤ s)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    ∫ x : UnitAddCircle, (periodicIteratedDeriv k v x) ^ 2 =
      -∫ x : UnitAddCircle,
        periodicIteratedDeriv (k - 1) v x * periodicIteratedDeriv (k + 1) v x := by
  have hvk := memPeriodicHs_succ_iff k v |>.mp (hv.mono hks)
  set F := iteratedDeriv (k - 1) (periodicLift v)
  set G := iteratedDeriv k (periodicLift v)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 1 :=
    (contDiff_iteratedDeriv_nat
      (hvk.1.of_le (by exact_mod_cast (by omega : 1 + (k - 1) ≤ k)))).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hG_ac : AbsolutelyContinuousOnInterval G 0 1 := hvk.2.1 0 1 zero_le_one
  have hderivF : deriv F = G := by
    dsimp [F, G]; rw [← iteratedDeriv_succ, show k - 1 + 1 = k by omega]
  have hderivG : deriv G = iteratedDeriv (k + 1) (periodicLift v) := by
    dsimp [G]; rw [← iteratedDeriv_succ]
  have hF_per : F 1 = F 0 := by
    simpa [F] using (Function.Periodic.iteratedDeriv (periodic_periodicLift v) (k - 1)) 0
  have hG_per : G 1 = G 0 := by
    simpa [G] using (Function.Periodic.iteratedDeriv (periodic_periodicLift v) k) 0
  have hibp := hF_ac.integral_mul_deriv_eq_deriv_mul hG_ac
  rw [hF_per, hG_per, sub_self, zero_sub, hderivF, hderivG] at hibp
  rw [integral_unitAddCircle_eq_intervalIntegral_zero,
    integral_unitAddCircle_eq_intervalIntegral_zero]
  have hlhs : (fun t : ℝ ↦ periodicLift (fun x ↦ (periodicIteratedDeriv k v x) ^ 2) t) =
      fun t ↦ G t * G t := by ext t; simp [periodicLift_apply, G, sq]
  have hrhs : (fun t : ℝ ↦ periodicLift
      (fun x ↦ periodicIteratedDeriv (k - 1) v x * periodicIteratedDeriv (k + 1) v x) t) =
      fun t ↦ F t * iteratedDeriv (k + 1) (periodicLift v) t := by
    ext t; simp [periodicLift_apply, F]
  rw [hlhs, hrhs]; linarith

/-- Multiplicative Kolmogorov interpolation inequality:
$|v|_{k,2}^2 \le |v|_{k-1,2}\, |v|_{k+1,2}$ for $1 \le k$, $k + 1 \le s$, and
$v \in H^s(\mathbb{T})$. -/
theorem sobolevSeminormT_sq_le_mul {k s : ℕ} (hk : 1 ≤ k) (hks : k + 1 ≤ s)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    sobolevSeminormT k 2 v ^ 2 ≤
      sobolevSeminormT (k - 1) 2 v * sobolevSeminormT (k + 1) 2 v := by
  have hmem_k := hv.memLp_periodicIteratedDeriv (by omega : k ≤ s)
  have hmem_prev := hv.memLp_periodicIteratedDeriv (by omega : k - 1 ≤ s)
  have hmem_next := hv.memLp_periodicIteratedDeriv hks
  rw [sobolevSeminormT_def, lpNormT_two_sq_eq_integral hmem_k,
    integral_periodicIteratedDeriv_sq_eq_neg hk hks hv]
  exact (neg_le_abs _).trans ((abs_integral_mul_le_lpNormT_two hmem_prev hmem_next).trans_eq
    (by rw [sobolevSeminormT_def, sobolevSeminormT_def]))

/-- Internal helper: any nonnegative sequence satisfying $a_k^2 \le a_{k-1} a_{k+1}$ for
$1 \le k < s$ is bounded by $\max(a_0, a_s)$ on $\{0, \ldots, s\}$. -/
private theorem seq_le_max_endpoints {s : ℕ} (a : ℕ → ℝ) (ha : ∀ k ≤ s, 0 ≤ a k)
    (hlog : ∀ k, 1 ≤ k → k + 1 ≤ s → a k ^ 2 ≤ a (k - 1) * a (k + 1)) :
    ∀ k ≤ s, a k ≤ max (a 0) (a s) := by
  set A := (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one a
  by_cases hA : A ≤ max (a 0) (a s)
  · exact fun k hk ↦ (Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hA
  · exfalso; push Not at hA
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one a
    let S := (Finset.range (s + 1)).filter (fun k ↦ a k = A)
    have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hj_eq.symm⟩⟩
    set k₀ := S.min' hS
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
    have hk₀_le : k₀ ≤ s := Finset.mem_range_succ_iff.mp (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_eq : a k₀ = A := (Finset.mem_filter.mp hk₀_mem).2
    have hA_pos : 0 < A := (ha 0 (Nat.zero_le s)).trans_lt ((le_max_left _ _).trans_lt hA)
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra! h0; replace h0 : k₀ = 0 := by omega
      linarith [(le_max_left (a 0) (a s)).trans_lt hA, h0 ▸ hk₀_eq]
    have hk₀_lt : k₀ + 1 ≤ s := by
      by_contra! hs'; replace hs' : k₀ = s := by omega
      linarith [(le_max_right (a 0) (a s)).trans_lt hA, hs' ▸ hk₀_eq]
    have hprev_lt : a (k₀ - 1) < A := lt_of_le_of_ne
      (Finset.le_sup' a (Finset.mem_range.mpr (by omega))) fun heq ↦ by
        have hmin := Finset.min'_le S (k₀ - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩); omega
    have hnext_le : a (k₀ + 1) ≤ A := Finset.le_sup' a (Finset.mem_range.mpr (by omega))
    have hmid := hlog k₀ hk₀_pos hk₀_lt
    rw [hk₀_eq] at hmid; nlinarith [ha (k₀ - 1) (by omega), ha (k₀ + 1) hk₀_lt]

/-- Every intermediate Sobolev seminorm $|v|_{k,2}$ ($0 \le k \le s$) is bounded by
$\|v\|_{s,2,*}$ for $v \in H^s(\mathbb{T})$. -/
theorem sobolevSeminormT_le_hsStarNorm {k s : ℕ} (hks : k ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : sobolevSeminormT k 2 v ≤ hsStarNorm s v := by
  have hmax := seq_le_max_endpoints (fun j ↦ sobolevSeminormT j 2 v)
    (fun j _ ↦ sobolevSeminormT_nonneg j 2 v)
    (fun j hj hjs ↦ sobolevSeminormT_sq_le_mul hj hjs hv) k hks
  refine hmax.trans (max_le ?_ ?_)
  · rw [sobolevSeminormT_zero, hsStarNorm_def]
    exact (Real.sqrt_sq (lpNormT_nonneg 2 v)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg (sobolevSeminormT s 2 v)]))
  · rw [hsStarNorm_def]
    exact (Real.sqrt_sq (sobolevSeminormT_nonneg s 2 v)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg (lpNormT 2 v)]))

/-- Lower norm-equivalence bound $\|v\|_{s,2,*} \le \|v\|_{s,2}$ for $s \ge 1$. -/
theorem hsStarNorm_le_sobolevNormT {s : ℕ} (hs : 1 ≤ s) (v : UnitAddCircle → ℝ) :
    hsStarNorm s v ≤ sobolevNormT s v := by
  rw [hsStarNorm_def, sobolevNormT_def]
  apply Real.sqrt_le_sqrt
  have h0s : (0 : ℕ) ≠ s := by omega
  have hsub : ({0, s} : Finset ℕ) ⊆ Finset.range (s + 1) := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
  rw [show lpNormT 2 v ^ 2 + sobolevSeminormT s 2 v ^ 2 =
      ∑ k ∈ ({0, s} : Finset ℕ), sobolevSeminormT k 2 v ^ 2 by
    rw [Finset.sum_pair h0s, sobolevSeminormT_zero]]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- Upper norm-equivalence bound $\|v\|_{s,2} \le \sqrt{s + 1}\, \|v\|_{s,2,*}$ for
$v \in H^s(\mathbb{T})$. -/
theorem sobolevNormT_le_hsStarNorm {s : ℕ} (v : UnitAddCircle → ℝ) (hv : MemPeriodicHs s v) :
    sobolevNormT s v ≤ Real.sqrt (s + 1 : ℝ) * hsStarNorm s v := by
  have hrhs_nn : 0 ≤ Real.sqrt (s + 1 : ℝ) * hsStarNorm s v :=
    mul_nonneg (Real.sqrt_nonneg _) (hsStarNorm_nonneg s v)
  rw [sobolevNormT_def, Real.sqrt_le_left hrhs_nn, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (s + 1 : ℝ))]
  calc ∑ k ∈ Finset.range (s + 1), sobolevSeminormT k 2 v ^ 2
      ≤ ∑ _k ∈ Finset.range (s + 1), hsStarNorm s v ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (sobolevSeminormT_nonneg k 2 v)
          (sobolevSeminormT_le_hsStarNorm (Finset.mem_range_succ_iff.mp hk) hv) 2
    _ = (s + 1 : ℝ) * hsStarNorm s v ^ 2 := by simp [Finset.sum_const, Nat.cast_add, Nat.cast_one]

/-- Higher periodic Sobolev embedding inclusion: for $s \ge 1$,
$H^s(\mathbb{T}) \subseteq W^{s-1,\infty}(\mathbb{T})$. -/
theorem MemPeriodicHs.memPeriodicWInfty_pred {s : ℕ} (hs : 1 ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : MemPeriodicWInfty (s - 1) v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel]
  cases m with
  | zero =>
      exact memPeriodicWInfty_zero_iff v |>.mpr
        (memLp_top_unitAddCircle_of_continuous (continuous_of_memPeriodicHs le_rfl hv))
  | succ j =>
      rw [memPeriodicHs_succ_iff] at hv
      have hc1 : ContDiff ℝ 1 (iteratedDeriv j (periodicLift v)) :=
        contDiff_iteratedDeriv_nat (hv.1.of_le (by exact_mod_cast (by omega : 1 + j ≤ j + 1)))
      exact memPeriodicWInfty_succ_iff j v |>.mpr
        ⟨hv.1.of_le (by exact_mod_cast (Nat.le_succ j)),
          fun _ _ _ ↦ hc1.contDiffOn.absolutelyContinuousOnInterval,
          memLp_top_unitAddCircle_of_continuous
            (continuous_periodicIteratedDeriv_of_contDiff le_rfl hv.1)⟩

/-- Higher periodic Sobolev embedding estimate: for $s \ge 1$ and $v \in H^s(\mathbb{T})$,
$\|v\|_{s-1,\infty} \le 2 \|v\|_{s,2,*}$. -/
theorem wInftyNormT_pred_le_two_mul_hsStarNorm {s : ℕ} (hs : 1 ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : wInftyNormT (s - 1) v ≤ 2 * hsStarNorm s v := by
  rw [wInftyNormT_def]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hks1 : k ≤ s - 1 := Finset.mem_range_succ_iff.mp hk
  have hks : k + 1 ≤ s := by omega
  have hvk : MemPeriodicHs 1 (periodicIteratedDeriv k v) :=
    (memPeriodicHs_periodicIteratedDeriv (by omega : k ≤ s) hv).mono (by omega : 1 ≤ s - k)
  rw [sobolevSeminormT_def]
  refine lpNormT_top_le_of_forall_le (by positivity [hsStarNorm_nonneg s v]) fun x ↦ ?_
  have hpt := abs_le_lpNormT_two_add_seminorm hvk x
  have h0 : lpNormT 2 (periodicIteratedDeriv k v) = sobolevSeminormT k 2 v :=
    (sobolevSeminormT_def k 2 v).symm
  have h1 : sobolevSeminormT 1 2 (periodicIteratedDeriv k v) = sobolevSeminormT (k + 1) 2 v := by
    rw [sobolevSeminormT_def, sobolevSeminormT_def, periodicIteratedDeriv_periodicIteratedDeriv,
      Nat.add_comm]
  rw [h0, h1] at hpt
  linarith [sobolevSeminormT_le_hsStarNorm (by omega : k ≤ s) hv,
    sobolevSeminormT_le_hsStarNorm hks hv]

/-! ### 5. Lifting $W^{s,\infty}(\mathbb{T}) \hookrightarrow W^{s,\infty}(\mathbb{R})$ and
Lipschitz bounds -/

/-- Internal helper: countable fundamental-domain decomposition
$\mathbb{R} = \bigcup_{n \in \mathbb{Z}} (n, n + 1]$. -/
private theorem iUnion_Ioc_int_eq_univ :
    (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) = (Set.univ : Set ℝ) := by
  ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
  exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
    by push_cast; linarith [Int.le_ceil x]⟩

/-- Internal helper: `periodicLift u` is a.e. strongly measurable on $\mathbb{R}$ iff $u$ is on
`UnitAddCircle`. -/
private theorem aestronglyMeasurable_periodicLift_iff (u : UnitAddCircle → ℝ) :
    AEStronglyMeasurable (periodicLift u) (volume : Measure ℝ) ↔
      AEStronglyMeasurable u (volume : Measure UnitAddCircle) := by
  constructor
  · intro hL
    have hcomp := hL.restrict.comp_measurePreserving measurePreserving_coe_equivIoc
    have heq : (periodicLift u) ∘ (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) = u := by
      ext y; simp [Function.comp_apply, periodicLift_apply, AddCircle.coe_equivIoc]
    rwa [heq] at hcomp
  · intro hu
    rw [periodicLift_def, ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
      ← iUnion_Ioc_int_eq_univ, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ hu.comp_measurePreserving (UnitAddCircle.measurePreserving_mk (n : ℝ))

/-- Internal helper: extended $L^\infty$ norm of `periodicLift u` on $\mathbb{R}$ agrees with
`UnitAddCircle`. -/
private theorem eLpNorm_top_periodicLift (u : UnitAddCircle → ℝ) :
    eLpNorm (periodicLift u) ∞ (volume : Measure ℝ) =
      eLpNorm u ∞ (volume : Measure UnitAddCircle) := by
  by_cases hu : AEStronglyMeasurable u (volume : Measure UnitAddCircle)
  · have hL := (aestronglyMeasurable_periodicLift_iff u).mpr hu
    apply le_antisymm
    · rw [MeasureTheory.eLpNorm_exponent_top hL, MeasureTheory.eLpNorm_exponent_top hu]
      apply MeasureTheory.eLpNormEssSup_le_of_ae_eNorm_bound
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← iUnion_Ioc_int_eq_univ,
        MeasureTheory.ae_restrict_iUnion_iff]
      intro n
      filter_upwards [(UnitAddCircle.measurePreserving_mk (n : ℝ)).quasiMeasurePreserving.ae
        (MeasureTheory.ae_le_eLpNormEssSup (f := u))] with x hx
      simpa [periodicLift_apply] using hx
    · have heq : u = (periodicLift u) ∘ (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) := by
        ext y; simp [Function.comp_apply, periodicLift_apply, AddCircle.coe_equivIoc]
      calc eLpNorm u ∞ (volume : Measure UnitAddCircle)
          = eLpNorm ((periodicLift u) ∘ (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0)) ∞
              (volume : Measure UnitAddCircle) := by rw [← heq]
        _ = eLpNorm (periodicLift u) ∞ ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1))) :=
            eLpNorm_comp_measurePreserving hL.restrict measurePreserving_coe_equivIoc
        _ ≤ eLpNorm (periodicLift u) ∞ (volume : Measure ℝ) :=
            eLpNorm_restrict_le _ _ _ _
  · rw [MeasureTheory.eLpNorm_of_not_aestronglyMeasurable
      (mt (aestronglyMeasurable_periodicLift_iff u).mp hu),
      MeasureTheory.eLpNorm_of_not_aestronglyMeasurable hu]

/-- Every $W^{k,\infty}(\mathbb{R})$ seminorm of `periodicLift g` equals $|g|_{k,\infty}$. -/
@[simp]
theorem wInftySeminormR_periodicLift (k : ℕ) (g : UnitAddCircle → ℝ) :
    wInftySeminormR k (periodicLift g) = sobolevSeminormT k ∞ g := by
  rw [wInftySeminormR_def, sobolevSeminormT_def, lpNormT_def,
    ← periodicLift_periodicIteratedDeriv, ← MeasureTheory.toReal_eLpNorm,
    ← MeasureTheory.toReal_eLpNorm, eLpNorm_top_periodicLift]

/-- The $W^{s,\infty}(\mathbb{R})$ norm of `periodicLift g` equals $\|g\|_{s,\infty}$. -/
@[simp]
theorem wInftyNormR_periodicLift (s : ℕ) (g : UnitAddCircle → ℝ) :
    wInftyNormR s (periodicLift g) = wInftyNormT s g := by
  simp [wInftyNormR_def, wInftyNormT_def, wInftySeminormR_periodicLift]

/-- Lifting $g \in W^{s,\infty}(\mathbb{T})$ along `periodicLift` yields an element of
$W^{s,\infty}(\mathbb{R})$. -/
theorem memWInftyR_periodicLift {s : ℕ} {g : UnitAddCircle → ℝ} (hg : MemPeriodicWInfty s g) :
    MemWInftyR s (periodicLift g) := by
  have hmemLp : ∀ k ≤ s, MeasureTheory.MemLp (iteratedDeriv k (periodicLift g)) ∞
      (volume : Measure ℝ) := fun k hk ↦ by
    rw [memLp_iff, ← periodicLift_periodicIteratedDeriv, eLpNorm_top_periodicLift]
    exact memLp_iff.mp (hg.memLp_periodicIteratedDeriv hk)
  cases s with
  | zero => simpa [memWInftyR_zero_iff] using hmemLp 0 le_rfl
  | succ m =>
      rw [memPeriodicWInfty_succ_iff] at hg
      exact memWInftyR_succ_iff m (periodicLift g) |>.mpr ⟨hg.1, hg.2.1, hmemLp⟩

/-- For $f \in W^{s,\infty}(\mathbb{R})$ and $k < s$, `iteratedDeriv k f` is continuous on
$\mathbb{R}$. -/
theorem continuous_iteratedDeriv_of_memWInftyR {k s : ℕ} (hks : k < s) {f : ℝ → ℝ}
    (hf : MemWInftyR s f) : Continuous (iteratedDeriv k f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  exact (memWInftyR_succ_iff m f |>.mp hf).1.continuous_iteratedDeriv k
    (by exact_mod_cast (by omega : k ≤ m))

/-- Pointwise derivative bound $|\partial_\xi^k f(x)| \le |f|_{k,\infty}$ for
$f \in W^{s,\infty}(\mathbb{R})$ and $k < s$. -/
theorem abs_iteratedDeriv_le_wInftySeminormR {k s : ℕ} (hks : k < s) {f : ℝ → ℝ}
    (hf : MemWInftyR s f) (x : ℝ) : |iteratedDeriv k f x| ≤ wInftySeminormR k f := by
  have hcont := continuous_iteratedDeriv_of_memWInftyR hks hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  have hLp := (memWInftyR_succ_iff m f |>.mp hf).2.2 k (by omega)
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), |iteratedDeriv k f y| ≤ wInftySeminormR k f := by
    simpa [wInftySeminormR_def, Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hLp
  exact forall_le_of_continuous_of_ae_le hcont.abs hae x

/-- Global Lipschitz bound $|\partial_\xi^k f(x) - \partial_\xi^k f(y)| \le |f|_{k+1,\infty}\,
|x - y|$ for $f \in W^{s,\infty}(\mathbb{R})$ and $k + 1 \le s$. -/
theorem abs_iteratedDeriv_sub_le_wInftySeminormR {k s : ℕ} (hks : k + 1 ≤ s) {f : ℝ → ℝ}
    (hf : MemWInftyR s f) (x y : ℝ) :
    |iteratedDeriv k f x - iteratedDeriv k f y| ≤ wInftySeminormR (k + 1) f * |x - y| := by
  have hf' := memWInftyR_succ_iff k f |>.mp (hf.mono hks)
  have hac : AbsolutelyContinuousOnInterval (iteratedDeriv k f) y x := by
    rcases le_total y x with hyx | hxy
    · exact hf'.2.1 y x hyx
    · exact (hf'.2.1 x y hxy).symm
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ uIoc y x → ‖iteratedDeriv (k + 1) f t‖ ≤ wInftySeminormR (k + 1) f := by
    filter_upwards [MeasureTheory.ae_le_lpNorm_exponent_top (hf'.2.2 (k + 1) le_rfl)] with t ht _
    simpa [wInftySeminormR_def] using ht
  rw [← hac.integral_deriv_eq_sub, ← iteratedDeriv_succ, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae

/-- Pointwise bound $|\partial_x^k g(x)| \le |g|_{k,\infty}$ for $g \in W^{s,\infty}(\mathbb{T})$
and $k < s$. -/
theorem abs_periodicIteratedDeriv_le_sobolevSeminormT_top {k s : ℕ} (hks : k < s)
    {g : UnitAddCircle → ℝ} (hg : MemPeriodicWInfty s g) (x : UnitAddCircle) :
    |periodicIteratedDeriv k g x| ≤ sobolevSeminormT k ∞ g := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [periodicIteratedDeriv_coe, ← wInftySeminormR_periodicLift]
  exact abs_iteratedDeriv_le_wInftySeminormR hks (memWInftyR_periodicLift hg) r

/-! ### 6. Diffusive operator $\mathcal{S}_{\Delta t}^{\mathrm{V}}$ stability -/

/-- Internal helper for symmetric two-point averaging bounds. -/
private theorem half_mul_le_of_le_twice {x y : ℝ} (h : x ≤ y + y) : |(1 / 2 : ℝ)| * x ≤ y := by
  norm_num; linarith

/-- The diffusive step $\mathcal{S}_{\Delta t}^{\mathrm{V}}$ preserves $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.diffusiveStep (ν dt : ℝ) {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : MemPeriodicHs s (diffusiveStep ν dt v) := by
  rw [diffusiveStep_def]; exact ((hv.translate_sub _).add (hv.translate _)).const_mul (1 / 2)

/-- The diffusive step $\mathcal{S}_{\Delta t}^{\mathrm{V}}$ preserves
$W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.diffusiveStep (ν dt : ℝ) {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicWInfty s v) : MemPeriodicWInfty s (diffusiveStep ν dt v) := by
  rw [diffusiveStep_def]; exact ((hv.translate_sub _).add (hv.translate _)).const_mul (1 / 2)

/-- $L^p(\mathbb{T})$ contractivity of `diffusiveStep` for $1 \le p$. -/
theorem lpNormT_diffusiveStep_le (ν dt : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) {v : UnitAddCircle → ℝ}
    (hv : MeasureTheory.MemLp v p (volume : Measure UnitAddCircle)) :
    lpNormT p (diffusiveStep ν dt v) ≤ lpNormT p v := by
  rw [diffusiveStep_def, lpNormT_const_smul]
  refine half_mul_le_of_le_twice
    ((lpNormT_add_le hp ((memLp_translate_sub_iff v _).mpr hv)).trans_eq ?_)
  rw [lpNormT_translate_sub, lpNormT_translate]

/-- Periodic Sobolev seminorm contractivity of `diffusiveStep` on $H^s(\mathbb{T})$. -/
theorem sobolevSeminormT_diffusiveStep_le (ν dt : ℝ) {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) :
    sobolevSeminormT s 2 (diffusiveStep ν dt v) ≤ sobolevSeminormT s 2 v := by
  rw [diffusiveStep_def, sobolevSeminormT_const_mul]
  refine half_mul_le_of_le_twice
    ((sobolevSeminormT_add_le (hv.translate_sub _) (hv.translate _)).trans_eq ?_)
  rw [sobolevSeminormT_translate_sub, sobolevSeminormT_translate]

/-- Full $H^s(\mathbb{T})$ norm contractivity of `diffusiveStep`. -/
theorem sobolevNormT_diffusiveStep_le (ν dt : ℝ) {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : sobolevNormT s (diffusiveStep ν dt v) ≤ sobolevNormT s v := by
  rw [diffusiveStep_def, sobolevNormT_const_mul]
  refine half_mul_le_of_le_twice
    ((sobolevNormT_add_le (hv.translate_sub _) (hv.translate _)).trans_eq ?_)
  rw [sobolevNormT_translate_sub, sobolevNormT_translate]

/-- Stability of `diffusiveStep` in $\|\cdot\|_{s,2,*}$. -/
theorem hsStarNorm_diffusiveStep_le (ν dt : ℝ) {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) : hsStarNorm s (diffusiveStep ν dt v) ≤ hsStarNorm s v := by
  rw [diffusiveStep_def, hsStarNorm_const_mul]
  refine half_mul_le_of_le_twice
    ((hsStarNorm_add_le (hv.translate_sub _) (hv.translate _)).trans_eq ?_)
  rw [hsStarNorm_translate_sub, hsStarNorm_translate]

/-- Stability of `diffusiveStep` in $\|\cdot\|_{r,\infty}$. -/
theorem wInftyNormT_diffusiveStep_le (ν dt : ℝ) {r : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicWInfty r v) : wInftyNormT r (diffusiveStep ν dt v) ≤ wInftyNormT r v := by
  rw [diffusiveStep_def, wInftyNormT_const_mul]
  refine half_mul_le_of_le_twice
    ((wInftyNormT_add_le (hv.translate_sub _) (hv.translate _)).trans_eq ?_)
  rw [wInftyNormT_translate_sub, wInftyNormT_translate]

/-- Stability of `diffusiveStep` in $\|\cdot\|_{s,2,\Delta}$. -/
theorem hsWeightedNorm_diffusiveStep_le (ν : ℝ) {h dt : ℝ} {s : ℕ} {v : UnitAddCircle → ℝ}
    (hh : 0 ≤ h) (hdt : 0 < dt) (hv : MemPeriodicHs s v) :
    hsWeightedNorm s h dt (diffusiveStep ν dt v) ≤ hsWeightedNorm s h dt v := by
  rw [diffusiveStep_def, hsWeightedNorm_const_mul]
  refine half_mul_le_of_le_twice
    ((hsWeightedNorm_add_le hh hdt (hv.translate_sub _) (hv.translate _)).trans_eq ?_)
  rw [hsWeightedNorm_translate_sub, hsWeightedNorm_translate]

/-- Weighted norm bridge: when $h \ge 0$, $\Delta t > 0$, $C_{\Delta 1} \ge 0$,
and $h^{2s}/\Delta t \le C_{\Delta 1}$,
$(\|v\|_{0,2}^2 + (h^{2s}/\Delta t)\|v\|_{s,2,*}^2)^{1/2} \le
  (1 + C_{\Delta 1})\|v\|_{s,2,\Delta}$. -/
theorem sqrt_lpNormT_sq_add_weighted_hsStarNorm_sq_le {h dt CΔ1 : ℝ} (s : ℕ) (hh : 0 ≤ h)
    (hdt : 0 < dt) (hC : 0 ≤ CΔ1) (hratio : h ^ (2 * s) / dt ≤ CΔ1) (v : UnitAddCircle → ℝ) :
    Real.sqrt (lpNormT 2 v ^ 2 + (h ^ (2 * s) / dt) * hsStarNorm s v ^ 2) ≤
      (1 + CΔ1) * hsWeightedNorm s h dt v := by
  have hrhs_nn : 0 ≤ (1 + CΔ1) * hsWeightedNorm s h dt v :=
    mul_nonneg (by linarith) (hsWeightedNorm_nonneg s h dt v)
  rw [Real.sqrt_le_left hrhs_nn, mul_pow, hsWeightedNorm_sq s hh hdt v, hsStarNorm_sq]
  set w := h ^ (2 * s) / dt
  have hw0 : 0 ≤ w := by positivity
  nlinarith [sq_nonneg CΔ1, sq_nonneg (lpNormT 2 v),
    mul_nonneg hw0 (sq_nonneg (sobolevSeminormT s 2 v)),
    mul_le_mul_of_nonneg_right hratio (sq_nonneg (lpNormT 2 v))]

end Papers.arxiv_2508_03455
