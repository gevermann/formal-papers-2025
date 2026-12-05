module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.StrongUniqueness
public import PaperLib.Topology.ContinuousMap.ExtremePoints
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2504_03542.GeneralRealApprox

import Mathlib.Analysis.Complex.Basic
import Papers.arxiv_2504_03542.RealSubspaces

/-!
# Continuous Function Example for General $2$-Strong Uniqueness

Formalization of the Section 4a $C(K, \mathbb{C})$ example (`2StrongUniquenessJATSource.tex`,
lines 576–579) of Kobos and Lewicki:
on $K = \overline{\mathbb{D}} \cup \{\pm 1 \pm i\} \subseteq \mathbb{C}$, $0$ is a $2$-strongly
unique best approximation to $f(z) = \mathrm{Re}(z) \cdot \mathrm{Im}(z)$ in
$Y = \mathrm{span}_{\mathbb{C}}\{1, \mathrm{Re}(z), \mathrm{Im}(z)\}$, deduced
from `twr2strgeneral`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset

public section

/-! ### Example in `C(K, ℂ)` (`2StrongUniquenessJATSource.tex`, Section 4a Example) -/

/-- The compact set `K = \overline{\mathbb{D}} \cup \{\pm 1 \pm i\} \subseteq \mathbb{C}`. -/
@[expose] noncomputable def ckCompactSet : Set ℂ :=
  Metric.closedBall (0 : ℂ) 1 ∪
    {1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I}

theorem ckCompactSet_def :
    ckCompactSet =
      Metric.closedBall (0 : ℂ) 1 ∪
        {1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I} := rfl

@[simp]
theorem mem_ckCompactSet_iff {z : ℂ} :
    z ∈ ckCompactSet ↔
      ‖z‖ ≤ 1 ∨ z = 1 + Complex.I ∨ z = 1 - Complex.I ∨
        z = -1 + Complex.I ∨ z = -1 - Complex.I := by
  simp only [ckCompactSet_def, Set.mem_union, Metric.mem_closedBall, dist_zero_right,
    Set.mem_insert_iff, Set.mem_singleton_iff]

theorem isCompact_ckCompactSet : IsCompact ckCompactSet := by
  rw [ckCompactSet_def]
  exact (isCompact_closedBall (0 : ℂ) 1).union
    ((((Set.finite_singleton _).insert _).insert _).insert _).isCompact

theorem nonempty_ckCompactSet : ckCompactSet.Nonempty := ⟨0, by simp⟩

instance instCompactSpaceCkCompactSet : CompactSpace ckCompactSet :=
  isCompact_iff_compactSpace.mp isCompact_ckCompactSet

instance instNonemptyCkCompactSet : Nonempty ckCompactSet :=
  nonempty_ckCompactSet.to_subtype

/-- The constant function `1` on `ckCompactSet`. -/
@[expose] noncomputable def ckOne : C(ckCompactSet, ℂ) := 1

theorem ckOne_def : ckOne = (1 : C(ckCompactSet, ℂ)) := rfl

@[simp]
theorem ckOne_apply (z : ckCompactSet) : ckOne z = 1 := rfl

/-- The coordinate function `z ↦ z.re` in `C(ckCompactSet, ℂ)`. -/
@[expose] noncomputable def ckRe : C(ckCompactSet, ℂ) where
  toFun z := ((z.1.re : ℝ) : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_subtype_val)

theorem ckRe_def : ⇑ckRe = fun z : ckCompactSet ↦ ((z.1.re : ℝ) : ℂ) := rfl

@[simp]
theorem ckRe_apply (z : ckCompactSet) : ckRe z = ((z.1.re : ℝ) : ℂ) := rfl

/-- The coordinate function `z ↦ z.im` in `C(ckCompactSet, ℂ)`. -/
@[expose] noncomputable def ckIm : C(ckCompactSet, ℂ) where
  toFun z := ((z.1.im : ℝ) : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_subtype_val)

theorem ckIm_def : ⇑ckIm = fun z : ckCompactSet ↦ ((z.1.im : ℝ) : ℂ) := rfl

@[simp]
theorem ckIm_apply (z : ckCompactSet) : ckIm z = ((z.1.im : ℝ) : ℂ) := rfl

/-- The three-dimensional subspace `Y = span_ℂ {1, re(z), im(z)} ⊆ C(K, ℂ)`. -/
@[expose] noncomputable def ckSubspace : Submodule ℂ C(ckCompactSet, ℂ) :=
  Submodule.span ℂ {ckOne, ckRe, ckIm}

theorem ckSubspace_def : ckSubspace = Submodule.span ℂ {ckOne, ckRe, ckIm} := rfl

instance instFiniteDimensionalCkSubspace : FiniteDimensional ℂ ckSubspace :=
  FiniteDimensional.span_of_finite ℂ (by simp)

/-- The target function `f(z) = re(z) · im(z)` in `C(K, ℂ)`. -/
@[expose] noncomputable def ckTarget : C(ckCompactSet, ℂ) where
  toFun z := ((z.1.re * z.1.im : ℝ) : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp
      ((Complex.continuous_re.mul Complex.continuous_im).comp continuous_subtype_val)

theorem ckTarget_def : ⇑ckTarget = fun z : ckCompactSet ↦ ((z.1.re * z.1.im : ℝ) : ℂ) := rfl

@[simp]
theorem ckTarget_apply (z : ckCompactSet) : ckTarget z = ((z.1.re * z.1.im : ℝ) : ℂ) := rfl

private def ckCorners : Fin 4 → ckCompactSet
  | 0 => ⟨1 + Complex.I, by simp⟩
  | 1 => ⟨1 - Complex.I, by simp⟩
  | 2 => ⟨-1 + Complex.I, by simp⟩
  | 3 => ⟨-1 - Complex.I, by simp⟩

private def ckSigns : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

private lemma abs_re_mul_im_le_half_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |z.re * z.im| ≤ 1 / 2 := by
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  have h2ab : 2 * |z.re * z.im| ≤ z.re ^ 2 + z.im ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]
  linarith

theorem norm_ckTarget : ‖ckTarget‖ = 1 := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
  · rw [ckTarget_apply, Complex.norm_real, Real.norm_eq_abs]
    rcases mem_ckCompactSet_iff.mp z.2 with hball | h0 | h1 | h2 | h3
    · linarith [abs_re_mul_im_le_half_of_norm_le_one hball]
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp [h3]
  · have hbdd : BddAbove (Set.range fun z : ckCompactSet ↦ ‖ckTarget z‖) :=
      (isCompact_range (continuous_norm.comp ckTarget.continuous)).bddAbove
    simpa [ckCorners] using le_ciSup hbdd (ckCorners 0)

theorem ckTarget_notMem_ckSubspace : ckTarget ∉ ckSubspace := by
  intro hmem
  rw [ckSubspace_def, Submodule.mem_span_insert] at hmem
  rcases hmem with ⟨a, v, hv, htarget⟩; rw [Submodule.mem_span_insert] at hv
  rcases hv with ⟨b, w, hw, rfl⟩; rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  have he0 := congrArg (fun φ : C(ckCompactSet, ℂ) ↦ φ (ckCorners 0)) htarget
  have he1 := congrArg (fun φ : C(ckCompactSet, ℂ) ↦ φ (ckCorners 1)) htarget
  have he2 := congrArg (fun φ : C(ckCompactSet, ℂ) ↦ φ (ckCorners 2)) htarget
  have he3 := congrArg (fun φ : C(ckCompactSet, ℂ) ↦ φ (ckCorners 3)) htarget
  simp only [ckCorners, ckTarget_apply, ckOne_apply, ckRe_apply, ckIm_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] at he0 he1 he2 he3
  norm_num at he0 he1 he2 he3
  have hcontra : (4 : ℂ) = 0 := by linear_combination he0 - he1 - he2 + he3
  norm_num at hcontra

private lemma ck_span_diff_bound (a b c : ℂ) :
    1 ≤ ‖ckTarget - (a • ckOne + (b • ckRe + c • ckIm))‖ ∧
      (‖ckTarget - (a • ckOne + (b • ckRe + c • ckIm))‖ ≤ 1 → a = 0 ∧ b = 0 ∧ c = 0) := by
  let g := a • ckOne + (b • ckRe + c • ckIm)
  let d0 : ℂ := (ckTarget - g) (ckCorners 0)
  let d1 : ℂ := (ckTarget - g) (ckCorners 1)
  let d2 : ℂ := (ckTarget - g) (ckCorners 2)
  let d3 : ℂ := (ckTarget - g) (ckCorners 3)
  have hd0_val : d0 = 1 - a - b - c := by
    simp only [d0, g, ckCorners, ckTarget_apply, ckOne_apply, ckRe_apply, ckIm_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num; ring
  have hd1_val : d1 = -1 - a - b + c := by
    simp only [d1, g, ckCorners, ckTarget_apply, ckOne_apply, ckRe_apply, ckIm_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num; ring
  have hd2_val : d2 = -1 - a + b - c := by
    simp only [d2, g, ckCorners, ckTarget_apply, ckOne_apply, ckRe_apply, ckIm_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num; ring
  have hd3_val : d3 = 1 - a + b + c := by
    simp only [d3, g, ckCorners, ckTarget_apply, ckOne_apply, ckRe_apply, ckIm_apply,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num; ring
  have hd_norm_sum : 4 ≤ ‖d0‖ + ‖d1‖ + ‖d2‖ + ‖d3‖ := calc
    (4 : ℝ) = ‖(4 : ℂ)‖ := by norm_num
    _ = ‖d0 - d1 - d2 + d3‖ := by rw [hd0_val, hd1_val, hd2_val, hd3_val]; ring_nf
    _ ≤ ‖d0 - d1 - d2‖ + ‖d3‖ := norm_add_le _ _
    _ ≤ ‖d0 - d1‖ + ‖d2‖ + ‖d3‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖d0‖ + ‖d1‖ + ‖d2‖ + ‖d3‖ := by gcongr; exact norm_sub_le _ _
  have hd_le_norm : ∀ k : Fin 4, ‖(ckTarget - g) (ckCorners k)‖ ≤ ‖ckTarget - g‖ := fun k ↦
    ContinuousMap.norm_coe_le_norm _ _
  refine ⟨by linarith [hd_le_norm 0, hd_le_norm 1, hd_le_norm 2, hd_le_norm 3], fun hle1 ↦ ?_⟩
  have hd_le : ∀ k : Fin 4, ‖(ckTarget - g) (ckCorners k)‖ ≤ 1 := fun k ↦
    le_trans (hd_le_norm k) hle1
  have h0_eq : ‖d0‖ = 1 := le_antisymm (hd_le 0) (by linarith [hd_le 1, hd_le 2, hd_le 3])
  have h1_eq : ‖d1‖ = 1 := le_antisymm (hd_le 1) (by linarith [hd_le 0, hd_le 2, hd_le 3])
  have h2_eq : ‖d2‖ = 1 := le_antisymm (hd_le 2) (by linarith [hd_le 0, hd_le 1, hd_le 3])
  have h3_eq : ‖d3‖ = 1 := le_antisymm (hd_le 3) (by linarith [hd_le 0, hd_le 1, hd_le 2])
  have hpar : ‖d0‖ ^ 2 + ‖d1‖ ^ 2 + ‖d2‖ ^ 2 + ‖d3‖ ^ 2 =
      4 * (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hd0_val, hd1_val, hd2_val,
      hd3_val, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    ring
  rw [h0_eq, h1_eq, h2_eq, h3_eq] at hpar
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [← norm_eq_zero]; nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖c‖])

theorem metricProjSet_ckSubspace_ckTarget :
    NormedSpace.metricProjSet (ckSubspace : Set C(ckCompactSet, ℂ)) ckTarget = {0} := by
  ext g
  simp only [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype),
    SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hg_mem, hmin⟩
    have hle0 := hmin 0 ckSubspace.zero_mem
    rw [sub_zero, norm_ckTarget] at hle0
    rw [ckSubspace_def, Submodule.mem_span_insert] at hg_mem
    rcases hg_mem with ⟨a, v, hv, rfl⟩; rw [Submodule.mem_span_insert] at hv
    rcases hv with ⟨b, w, hw, rfl⟩; rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rcases (ck_span_diff_bound a b c).2 hle0 with ⟨rfl, rfl, rfl⟩; simp
  · rintro rfl
    refine ⟨ckSubspace.zero_mem, fun g hg ↦ ?_⟩
    rw [sub_zero, norm_ckTarget]
    rw [ckSubspace_def, Submodule.mem_span_insert] at hg
    rcases hg with ⟨a, v, hv, rfl⟩; rw [Submodule.mem_span_insert] at hv
    rcases hv with ⟨b, w, hw, rfl⟩; rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    exact (ck_span_diff_bound a b c).1

private noncomputable def ckNormingFunctionals : Fin 4 → StrongDual ℂ C(ckCompactSet, ℂ) :=
  fun k ↦ ckSigns k • ContinuousMap.evalCLM ℂ (ckCorners k)

theorem dualExtremeSubmaxSup_ckTarget : dualExtremeSubmaxSup ckTarget = 1 / 2 := by
  rw [dualExtremeSubmaxSup_def]; refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨g, ⟨hg_ext, hg_not⟩, rfl⟩
    rw [ContinuousMap.mem_extremePoints_dual_closedBall_one_iff] at hg_ext
    rcases hg_ext with ⟨z, ζ, hζ, rfl⟩
    have hval : ‖(ζ • ContinuousMap.evalCLM ℂ z) ckTarget‖ = |z.1.re * z.1.im| := by simp [hζ]
    dsimp only; rw [hval]
    have hnot_corner : ∀ w : ℂ, w = 1 + Complex.I ∨ w = 1 - Complex.I ∨
        w = -1 + Complex.I ∨ w = -1 - Complex.I → z.1 ≠ w := fun w hw hzw ↦ by
      apply hg_not
      refine ⟨(ContinuousMap.mem_extremePoints_dual_closedBall_one_iff).mpr ⟨z, ζ, hζ, rfl⟩, ?_⟩
      rw [hval, norm_ckTarget, hzw]; rcases hw with rfl | rfl | rfl | rfl <;> norm_num
    rcases mem_ckCompactSet_iff.mp z.2 with hball | h0 | h1 | h2 | h3
    · exact abs_re_mul_im_le_half_of_norm_le_one hball
    · exact absurd h0 (hnot_corner _ (Or.inl rfl))
    · exact absurd h1 (hnot_corner _ (Or.inr (Or.inl rfl)))
    · exact absurd h2 (hnot_corner _ (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd h3 (hnot_corner _ (Or.inr (Or.inr (Or.inr rfl))))
  · let z₀ : ckCompactSet :=
      ⟨((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I, by
        rw [mem_ckCompactSet_iff]; left
        rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
    let g₀ : StrongDual ℂ C(ckCompactSet, ℂ) := ContinuousMap.evalCLM ℂ z₀
    have hg₀_ext : g₀ ∈
        (Metric.closedBall (0 : StrongDual ℂ C(ckCompactSet, ℂ)) 1).extremePoints ℝ := by
      rw [ContinuousMap.mem_extremePoints_dual_closedBall_one_iff]
      exact ⟨z₀, 1, by simp, by simp [g₀]⟩
    have hg₀_val : ‖g₀ ckTarget‖ = 1 / 2 := by
      change ‖((z₀.1.re * z₀.1.im : ℝ) : ℂ)‖ = 1 / 2
      simp only [z₀, Complex.norm_real, Real.norm_eq_abs, Complex.add_re, Complex.mul_re,
        Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring_nf
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hg₀_not : g₀ ∉ dualExtremeAbsNormingSet ckTarget := by simp [hg₀_val, norm_ckTarget]
    have hbdd : BddAbove ((fun g : StrongDual ℂ C(ckCompactSet, ℂ) ↦ ‖g ckTarget‖) ''
        ((Metric.closedBall (0 : StrongDual ℂ C(ckCompactSet, ℂ)) 1).extremePoints ℝ \
          dualExtremeAbsNormingSet ckTarget)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨g, ⟨hg_e, _⟩, rfl⟩
      have hg_b : ‖g‖ ≤ 1 := by simpa using extremePoints_subset hg_e
      calc ‖g ckTarget‖ ≤ ‖g‖ * ‖ckTarget‖ := g.le_opNorm _
        _ ≤ 1 * 1 := by rw [norm_ckTarget]; gcongr
        _ = 1 := one_mul 1
    calc (1 / 2 : ℝ) = ‖g₀ ckTarget‖ := hg₀_val.symm
      _ ≤ _ := le_csSup hbdd ⟨g₀, ⟨hg₀_ext, hg₀_not⟩, rfl⟩

/-- Concrete example from Section 4a of Kobos–Lewicki: in `C(K, ℂ)` with
`K = \overline{\mathbb{D}} \cup \{\pm 1 \pm i\}`, `0` is a `2`-strongly unique best
approximation to `f(z) = re(z) · im(z)` in `Y = span_ℂ {1, re(z), im(z)}`. -/
theorem ckExample_isStronglyUniqueBestApprox :
    NormedSpace.IsStronglyUniqueBestApprox 2
      (ckSubspace : Set C(ckCompactSet, ℂ)) ckTarget 0 := by
  refine twr2strgeneral ckSubspace ckTarget_notMem_ckSubspace
    metricProjSet_ckSubspace_ckTarget ckNormingFunctionals ?_ ?_ ?_
  · ext g
    rw [mem_dualExtremeNormingSet_iff, ContinuousMap.mem_extremePoints_dual_closedBall_one_iff,
      norm_ckTarget, Complex.ofReal_one]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨⟨ckCorners 0, ckSigns 0, by simp [ckSigns], rfl⟩,
          by simp [ckNormingFunctionals, ckSigns, ckCorners]⟩
      · exact ⟨⟨ckCorners 1, ckSigns 1, by simp [ckSigns], rfl⟩,
          by simp [ckNormingFunctionals, ckSigns, ckCorners]⟩
      · exact ⟨⟨ckCorners 2, ckSigns 2, by simp [ckSigns], rfl⟩,
          by simp [ckNormingFunctionals, ckSigns, ckCorners]⟩
      · exact ⟨⟨ckCorners 3, ckSigns 3, by simp [ckSigns], rfl⟩,
          by simp [ckNormingFunctionals, ckSigns, ckCorners]⟩
    · rintro ⟨⟨z, ζ, hζ, rfl⟩, hgx⟩
      simp only [smul_apply, ContinuousMap.evalCLM_apply, ckTarget_apply, smul_eq_mul] at hgx
      rcases mem_ckCompactSet_iff.mp z.2 with hball | h0 | h1 | h2 | h3
      · have habs : |z.1.re * z.1.im| = 1 := by
          have h := congrArg norm hgx
          rw [norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_one] at h
          exact h
        linarith [abs_re_mul_im_le_half_of_norm_le_one hball]
      · have hz : z = ckCorners 0 := Subtype.ext h0
        have hζ1 : ζ = 1 := by rw [hz] at hgx; simpa [ckCorners] using hgx
        exact ⟨0, by simp [ckNormingFunctionals, ckSigns, hz, hζ1]⟩
      · have hz : z = ckCorners 1 := Subtype.ext h1
        have hζ1 : ζ = -1 := by rw [hz] at hgx; simp [ckCorners] at hgx; linear_combination -hgx
        exact ⟨1, by simp [ckNormingFunctionals, ckSigns, hz, hζ1]⟩
      · have hz : z = ckCorners 2 := Subtype.ext h2
        have hζ1 : ζ = -1 := by rw [hz] at hgx; simp [ckCorners] at hgx; linear_combination -hgx
        exact ⟨2, by simp [ckNormingFunctionals, ckSigns, hz, hζ1]⟩
      · have hz : z = ckCorners 3 := Subtype.ext h3
        have hζ1 : ζ = 1 := by rw [hz] at hgx; simpa [ckCorners] using hgx
        exact ⟨3, by simp [ckNormingFunctionals, ckSigns, hz, hζ1]⟩
  · have hmap : (ckSubspace ⊔ Submodule.span ℂ {ckTarget}).map (evalTuple ckNormingFunctionals) =
        Submodule.span ℂ (evalTuple ckNormingFunctionals '' {ckOne, ckRe, ckIm, ckTarget}) := by
      have hunion : ckSubspace ⊔ Submodule.span ℂ {ckTarget} =
          Submodule.span ℂ {ckOne, ckRe, ckIm, ckTarget} := by
        rw [ckSubspace_def]
        have hset : ({ckOne, ckRe, ckIm} : Set C(ckCompactSet, ℂ)) ∪ {ckTarget} =
            {ckOne, ckRe, ckIm, ckTarget} := by
          ext φ; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [← hset, Submodule.span_union]
      rw [hunion, Submodule.map_span]
    rw [hmap]
    refine isRealSubspace_span_of_forall_isRealVec ?_
    rintro _ ⟨φ, hφ, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl <;>
      intro k <;> fin_cases k <;> simp [ckNormingFunctionals, ckSigns, ckCorners]
  · rw [dualExtremeSubmaxSup_ckTarget, norm_ckTarget]; norm_num

end

end Papers.arxiv_2504_03542
