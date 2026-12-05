module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaël Da Costa, Bálint Mucsányi, Philipp
   Hennig, "Geometric Gaussian Approximations of Probability Distributions", arXiv:2507.00616v1,
   https://arxiv.org/abs/2507.00616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00616.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Compactly-Supported Divergence Solver on Open Boxes and Cubical Shells

This module constructs smooth, compactly-supported vector fields with prescribed zero-integral
divergence on open boxes and cubical shells in $\mathbb{R}^d$ ($d \ge 2$), providing the
analytic core for the global Moser / Greene--Shiohama density-matching construction in
`Papers.arxiv_2507_00616.MoserGlobal`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_00616

open MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

/-! ### Open Cubes, Closed Cubes, Open Boxes, and Smooth Cutoffs -/

/-- Open $L^\infty$-cube $(-r, r)^d$ in $\mathbb{R}^d$. -/
def openCube (d : ℕ) (r : ℝ) : Set (EuclideanSpaceD d) :=
  {x | ∀ i : Fin d, |x i| < r}

/-- Closed $L^\infty$-cube $[-r, r]^d$ in $\mathbb{R}^d$. -/
def closedCube (d : ℕ) (r : ℝ) : Set (EuclideanSpaceD d) :=
  {x | ∀ i : Fin d, |x i| ≤ r}

/-- Open coordinate box $\prod_{i=1}^d (a_i, b_i)$ in $\mathbb{R}^d$. -/
def openBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpaceD d) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (a i) (b i)}

/-- Membership characterization for `openCube`. -/
@[simp]
theorem mem_openCube_iff {d : ℕ} {r : ℝ} {x : EuclideanSpaceD d} :
    x ∈ openCube d r ↔ ∀ i : Fin d, |x i| < r :=
  Iff.rfl

/-- Membership characterization for `closedCube`. -/
@[simp]
theorem mem_closedCube_iff {d : ℕ} {r : ℝ} {x : EuclideanSpaceD d} :
    x ∈ closedCube d r ↔ ∀ i : Fin d, |x i| ≤ r :=
  Iff.rfl

/-- Membership characterization for `openBox`. -/
@[simp]
theorem mem_openBox_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpaceD d} :
    x ∈ openBox a b ↔ ∀ i : Fin d, x i ∈ Ioo (a i) (b i) :=
  Iff.rfl

/-- `openCube d r` is open. -/
theorem isOpen_openCube (d : ℕ) (r : ℝ) : IsOpen (openCube d r) := by
  have heq : openCube d r = ⋂ i : Fin d, {x : EuclideanSpaceD d | |x i| < r} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

/-- `closedCube d r` is closed. -/
theorem isClosed_closedCube (d : ℕ) (r : ℝ) : IsClosed (closedCube d r) := by
  have heq : closedCube d r = ⋂ i : Fin d, {x : EuclideanSpaceD d | |x i| ≤ r} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

/-- `openBox a b` is open. -/
theorem isOpen_openBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openBox a b) := by
  have heq : openBox a b = ⋂ i : Fin d, (fun x : EuclideanSpaceD d ↦ x i) ⁻¹' Ioo (a i) (b i) := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- `openCube d r` equals the symmetric open box `openBox (fun _ ↦ -r) (fun _ ↦ r)`. -/
theorem openCube_eq_openBox (d : ℕ) (r : ℝ) :
    openCube d r = openBox (fun _ ↦ -r) (fun _ ↦ r) := by
  ext x
  simp [abs_lt]

/-- `openCube d r` is contained in `closedCube d r`. -/
theorem openCube_subset_closedCube (d : ℕ) (r : ℝ) : openCube d r ⊆ closedCube d r :=
  fun _ hx i ↦ (hx i).le

/-- Monotonicity of `openCube` in the radius. -/
theorem openCube_mono {d : ℕ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : openCube d r₁ ⊆ openCube d r₂ :=
  fun _ hx i ↦ (hx i).trans_le h

/-- Monotonicity of `closedCube` in the radius. -/
theorem closedCube_mono {d : ℕ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : closedCube d r₁ ⊆ closedCube d r₂ :=
  fun _ hx i ↦ (hx i).trans h

/-- `closedCube d r` is contained in `openCube d R` whenever `r < R`. -/
theorem closedCube_subset_openCube {d : ℕ} {r R : ℝ} (h : r < R) :
    closedCube d r ⊆ openCube d R :=
  fun _ hx i ↦ (hx i).trans_lt h

/-- `closure (openCube d r)` is contained in `closedCube d r`. -/
theorem closure_openCube_subset_closedCube (d : ℕ) (r : ℝ) :
    closure (openCube d r) ⊆ closedCube d r :=
  closure_minimal (openCube_subset_closedCube d r) (isClosed_closedCube d r)

/-- For `0 < r`, `closure (openCube d r) = closedCube d r`. -/
theorem closure_openCube_eq_closedCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    closure (openCube d r) = closedCube d r := by
  refine subset_antisymm (closure_openCube_subset_closedCube d r) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / ε)
  set t : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have ht0 : 0 < t := by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 h2
    linarith
  have ht1 : t < 1 := by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  refine ⟨t • x, ?_, ?_⟩
  · intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
    exact (mul_le_mul_of_nonneg_left (hx i) ht0.le).trans_lt (by nlinarith)
  · rw [dist_eq_norm, show x - t • x = (1 - t) • x by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1t : 1 - t = 1 / ((n : ℝ) + 2) := by ring
    rw [h1t, one_div, inv_mul_eq_div]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hpos]
    have hlt : ‖x‖ < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hn
    nlinarith

/-- `closedCube d r` is compact. -/
theorem isCompact_closedCube (d : ℕ) (r : ℝ) : IsCompact (closedCube d r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedCube d r) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpaceD d)]
  refine ⟨Real.sqrt d * max r 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * (max r 0) ^ 2 := by
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, (max r 0) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hx i).trans (le_max_left r 0)) 2
      _ = (d : ℝ) * (max r 0) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (max r 0) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * max r 0 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (le_max_right r 0)]

/-- Every point `x` lies in `openCube d (‖x‖ + 1)`. -/
theorem mem_openCube_norm_add_one {d : ℕ} (x : EuclideanSpaceD d) :
    x ∈ openCube d (‖x‖ + 1) := by
  intro i
  have h : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  linarith

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s)) hprod_nonneg).trans
      (by linarith)

/-- Smooth step function equal to `0` on `(-∞, a]` and `1` on `[b, ∞)`. -/
def smoothStep (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (b - a))

/-- Unfolding lemma for `smoothStep`. -/
theorem smoothStep_def (a b x : ℝ) :
    smoothStep a b x = Real.smoothTransition ((x - a) / (b - a)) := by
  rfl

/-- `smoothStep a b` is $C^\infty$. -/
theorem contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

/-- `smoothStep a b` is nonnegative everywhere. -/
theorem smoothStep_nonneg (a b x : ℝ) : 0 ≤ smoothStep a b x :=
  Real.smoothTransition.nonneg _

/-- `smoothStep a b` is bounded above by `1`. -/
theorem smoothStep_le_one (a b x : ℝ) : smoothStep a b x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `smoothStep a b x = 0` for `x ≤ a` (assuming `a < b`). -/
theorem smoothStep_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    smoothStep a b x = 0 := by
  rw [smoothStep_def]
  have hnum : x - a ≤ 0 := by linarith
  have hden : 0 ≤ b - a := by linarith
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden)

/-- `smoothStep a b x = 1` for `b ≤ x` (assuming `a < b`). -/
theorem smoothStep_eq_one_of_le {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    smoothStep a b x = 1 := by
  rw [smoothStep_def]
  have hpos : 0 < b - a := by linarith
  exact Real.smoothTransition.one_of_one_le ((one_le_div hpos).2 (by linarith))

/-- Smooth cubical cutoff equal to `1` on `closedCube d r₁` and `0` outside `openCube d r₂`. -/
def cubeCutoff (d : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpaceD d) : ℝ :=
  ∏ i : Fin d, smoothStep (-r₂) (-r₁) (x i) * (1 - smoothStep r₁ r₂ (x i))

/-- Unfolding lemma for `cubeCutoff`. -/
theorem cubeCutoff_def (d : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpaceD d) :
    cubeCutoff d r₁ r₂ x =
      ∏ i : Fin d, smoothStep (-r₂) (-r₁) (x i) * (1 - smoothStep r₁ r₂ (x i)) := by
  rfl

/-- `cubeCutoff d r₁ r₂` is $C^\infty$. -/
theorem contDiff_cubeCutoff (d : ℕ) (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (cubeCutoff d r₁ r₂) := by
  refine contDiff_finset_prod Finset.univ fun i _ ↦ ?_
  have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpaceD d ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((contDiff_smoothStep (-r₂) (-r₁)).comp hproj).mul
    (contDiff_const.sub ((contDiff_smoothStep r₁ r₂).comp hproj))

/-- `cubeCutoff` takes values in `[0, 1]`. -/
theorem cubeCutoff_nonneg (d : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpaceD d) :
    0 ≤ cubeCutoff d r₁ r₂ x :=
  Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))

/-- `cubeCutoff` is bounded above by `1`. -/
theorem cubeCutoff_le_one (d : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpaceD d) :
    cubeCutoff d r₁ r₂ x ≤ 1 :=
  finset_prod_le_one_of_nonneg Finset.univ
    (fun _ _ ↦ mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _)))
    (fun i _ ↦ (mul_le_mul_of_nonneg_right (smoothStep_le_one _ _ _)
      (sub_nonneg.2 (smoothStep_le_one _ _ _))).trans
      (by linarith [smoothStep_nonneg r₁ r₂ (x i)]))

/-- `cubeCutoff d r₁ r₂` equals `1` on `closedCube d r₁` when `r₁ < r₂`. -/
theorem cubeCutoff_eq_one_of_mem_closedCube {d : ℕ} {r₁ r₂ : ℝ} (h : r₁ < r₂)
    {x : EuclideanSpaceD d} (hx : x ∈ closedCube d r₁) :
    cubeCutoff d r₁ r₂ x = 1 := by
  rw [cubeCutoff_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi := abs_le.1 (hx i)
  rw [smoothStep_eq_one_of_le (by linarith) hi.1, smoothStep_eq_zero_of_le h hi.2]
  ring

/-- `cubeCutoff d r₁ r₂` vanishes outside `openCube d r₂` when `r₁ < r₂`. -/
theorem cubeCutoff_eq_zero_of_notMem_openCube {d : ℕ} {r₁ r₂ : ℝ} (h : r₁ < r₂)
    {x : EuclideanSpaceD d} (hx : x ∉ openCube d r₂) :
    cubeCutoff d r₁ r₂ x = 0 := by
  rw [mem_openCube_iff] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  rw [cubeCutoff_def]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases le_abs.1 hi with h1 | h2
  · rw [smoothStep_eq_one_of_le h h1]; ring
  · rw [smoothStep_eq_zero_of_le (by linarith) (by linarith)]; ring

/-- The topological support of `cubeCutoff d r₁ r₂` lies in `closedCube d r₂`. -/
theorem tsupport_cubeCutoff_subset {d : ℕ} {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    tsupport (cubeCutoff d r₁ r₂) ⊆ closedCube d r₂ := by
  refine closure_minimal ?_ (isClosed_closedCube d r₂)
  intro x hx
  by_contra hnot
  have hnotOpen : x ∉ openCube d r₂ := fun ho ↦ hnot (openCube_subset_closedCube d r₂ ho)
  exact hx (cubeCutoff_eq_zero_of_notMem_openCube h hnotOpen)

/-- `cubeCutoff d r₁ r₂` has compact support when `r₁ < r₂`. -/
theorem hasCompactSupport_cubeCutoff {d : ℕ} {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    HasCompactSupport (cubeCutoff d r₁ r₂) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedCube d r₂) fun _ hx ↦
    tsupport_cubeCutoff_subset h (subset_closure hx)

/-- Existence of a nonnegative $C^\infty$ 1D bump function supported in `(a, b)` with integral `1`.
-/
theorem exists_normalizedBump_Ioo {a b : ℝ} (hab : a < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo a b ∧ ∫ t, χ t = 1 := by
  let c : ℝ := (a + b) / 2
  let rIn : ℝ := (b - a) / 4
  let rOut : ℝ := (b - a) / 3
  have hrIn : 0 < rIn := by dsimp [rIn]; linarith
  have hr : rIn < rOut := by dsimp [rIn, rOut]; linarith
  let bump : ContDiffBump c := ⟨rIn, rOut, hrIn, hr⟩
  refine ⟨bump.normed volume, bump.contDiff_normed, bump.nonneg_normed,
    bump.hasCompactSupport_normed, ?_, bump.integral_normed⟩
  rw [bump.tsupport_normed_eq]
  intro t ht
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
  exact ⟨by dsimp [bump, c, rOut] at ht; linarith, by dsimp [bump, c, rOut] at ht; linarith⟩

/-- Existence of a nonnegative $C^\infty$ bump function supported in `openBox a b` with
Lebesgue integral `1`. -/
theorem exists_normalizedBump_openBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ Θ : EuclideanSpaceD d → ℝ, ContDiff ℝ ∞ Θ ∧ (∀ x, 0 ≤ Θ x) ∧ HasCompactSupport Θ ∧
      tsupport Θ ⊆ openBox a b ∧ ∫ x, Θ x = 1 := by
  choose χ hχ_smooth hχ_nonneg hχ_supp hχ_sub hχ_int using fun i ↦ exists_normalizedBump_Ioo (hab i)
  let Θ : EuclideanSpaceD d → ℝ := fun x ↦ ∏ i : Fin d, χ i (x i)
  have hΘ_smooth : ContDiff ℝ ∞ Θ :=
    contDiff_finset_prod Finset.univ fun i _ ↦
      (hχ_smooth i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hΘ_nonneg : ∀ x, 0 ≤ Θ x := fun x ↦ Finset.prod_nonneg fun i _ ↦ hχ_nonneg i (x i)
  let K : Set (EuclideanSpaceD d) := {x | ∀ i : Fin d, x i ∈ tsupport (χ i)}
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ i : Fin d, (fun x : EuclideanSpaceD d ↦ x i) ⁻¹' tsupport (χ i) := by
      ext x; simp [K]
    rw [heq]
    exact isClosed_iInter fun i ↦ (isClosed_tsupport _).preimage (EuclideanSpace.proj i).continuous
  have hK_compact : IsCompact K := by
    have hK_pi : IsCompact (Set.univ.pi fun i : Fin d ↦ tsupport (χ i)) :=
      isCompact_univ_pi fun i ↦ hχ_supp i
    have hmap : K = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        (Set.univ.pi fun i : Fin d ↦ tsupport (χ i)) := by
      ext x
      constructor
      · intro hx
        exact ⟨x.ofLp, fun i _ ↦ hx i, by ext i; rfl⟩
      · rintro ⟨y, hy, rfl⟩ i
        exact hy i (mem_univ i)
    rw [hmap]
    exact hK_pi.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hsupp_sub : Function.support Θ ⊆ K := by
    intro x hx i
    by_contra hnot
    have hzero : χ i (x i) = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  have htsupp_sub : tsupport Θ ⊆ K := closure_minimal hsupp_sub hK_closed
  have hK_box : K ⊆ openBox a b := fun x hx i ↦ hχ_sub i (hx i)
  have hΘ_int : ∫ x : EuclideanSpaceD d, Θ x = 1 := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
    have h1 : ∫ x : EuclideanSpaceD d, Θ x = ∫ y : Fin d → ℝ, ∏ i : Fin d, χ i (y i) := by
      have hcomp := hmp.integral_comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
        (fun y : Fin d → ℝ ↦ ∏ i : Fin d, χ i (y i))
      have hEq : (fun x : EuclideanSpaceD d ↦
          ∏ i : Fin d, χ i ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i)) = Θ := by
        funext x; rfl
      rw [hEq] at hcomp
      exact hcomp
    rw [h1, volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    simp [hχ_int]
  exact ⟨Θ, hΘ_smooth, hΘ_nonneg,
    HasCompactSupport.of_support_subset_isCompact hK_compact hsupp_sub,
    htsupp_sub.trans hK_box, hΘ_int⟩

/-! ### Divergence Operator and Algebraic Properties -/

/-- The divergence $\mathrm{div}\,V(x) = \sum_{i=1}^d \partial_i V_i(x)$ of a vector field
$V \colon \mathbb{R}^d \to \mathbb{R}^d$. -/
def vecDiv {d : ℕ} (V : EuclideanSpaceD d → EuclideanSpaceD d) (x : EuclideanSpaceD d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ V x (EuclideanSpace.single i 1)) i

/-- Unfolding lemma for `vecDiv`. -/
theorem vecDiv_def {d : ℕ} (V : EuclideanSpaceD d → EuclideanSpaceD d) (x : EuclideanSpaceD d) :
    vecDiv V x = ∑ i : Fin d, (fderiv ℝ V x (EuclideanSpace.single i 1)) i := by
  rfl

/-- `vecDiv V x` equals the matrix trace of the Jacobian of `V` in the standard orthonormal basis.
-/
theorem vecDiv_eq_trace_toMatrix {d : ℕ} (V : EuclideanSpaceD d → EuclideanSpaceD d)
    (x : EuclideanSpaceD d) :
    vecDiv V x =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ V x).toLinearMap).trace := by
  rw [vecDiv_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply]

/-- Divergence of the zero vector field is zero. -/
@[simp]
theorem vecDiv_zero {d : ℕ} (x : EuclideanSpaceD d) :
    vecDiv (0 : EuclideanSpaceD d → EuclideanSpaceD d) x = 0 := by
  simp [vecDiv_def]

/-- Divergence is additive on differentiable vector fields. -/
theorem vecDiv_add {d : ℕ} {V W : EuclideanSpaceD d → EuclideanSpaceD d} {x : EuclideanSpaceD d}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    vecDiv (fun y ↦ V y + W y) x = vecDiv V x + vecDiv W x := by
  simp only [vecDiv_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : fderiv ℝ (fun y ↦ V y + W y) x = fderiv ℝ V x + fderiv ℝ W x :=
    fderiv_fun_add hV hW
  rw [hf]
  simp

/-- Divergence of a finite sum of differentiable vector fields. -/
theorem vecDiv_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {V : ι → EuclideanSpaceD d → EuclideanSpaceD d} {x : EuclideanSpaceD d}
    (hV : ∀ α ∈ s, DifferentiableAt ℝ (V α) x) :
    vecDiv (fun y ↦ ∑ α ∈ s, V α y) x = ∑ α ∈ s, vecDiv (V α) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecDiv_def]
  | insert a s ha ih =>
    have hsum : DifferentiableAt ℝ (fun y ↦ ∑ α ∈ s, V α y) x :=
      DifferentiableAt.fun_sum fun α hα ↦ hV α (Finset.mem_insert_of_mem hα)
    have hEq : (fun y ↦ ∑ α ∈ insert a s, V α y) =
        fun y ↦ V a y + ∑ α ∈ s, V α y := by
      funext y; exact Finset.sum_insert ha
    rw [hEq, vecDiv_add (hV a (Finset.mem_insert_self a s)) hsum,
      ih fun α hα ↦ hV α (Finset.mem_insert_of_mem hα), Finset.sum_insert ha]

/-- Product rule for divergence:
$\mathrm{div}(f X)(x) = df_x(X(x)) + f(x)\,\mathrm{div}(X)(x)$. -/
theorem vecDiv_smul_fun {d : ℕ} {f : EuclideanSpaceD d → ℝ}
    {X : EuclideanSpaceD d → EuclideanSpaceD d} {x : EuclideanSpaceD d}
    (hf : DifferentiableAt ℝ f x) (hX : DifferentiableAt ℝ X x) :
    vecDiv (fun y ↦ f y • X y) x = fderiv ℝ f x (X x) + f x * vecDiv X x := by
  have hderiv : fderiv ℝ (fun y ↦ f y • X y) x =
      f x • fderiv ℝ X x + (fderiv ℝ f x).smulRight (X x) :=
    fderiv_fun_smul hf hX
  simp only [vecDiv_def, hderiv, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  have hdecomp : X x = ∑ i : Fin d, (X x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-! ### Part 1A: Open-Box Divergence Solver on `Fin n → ℝ` -/

private def openBoxPi {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, x i ∈ Ioo (a i) (b i)}

private def vecDivPi {n : ℕ} (V : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, fderiv ℝ V x (Pi.single i 1) i

private theorem contDiff_intervalIntegral_varUpper {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {g : H × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : H × ℝ ↦ ∫ t in a..p.2, g (p.1, t)) := by
  let F : (H × ℝ) × ℝ → ℝ := fun q ↦ g (q.1.1, (q.1.2 - a) * q.2 + a)
  have hF : ContDiff ℝ ∞ F := by
    refine hg.comp (ContDiff.prodMk (contDiff_fst.comp contDiff_fst) ?_)
    exact (((contDiff_snd.comp contDiff_fst).sub contDiff_const).mul contDiff_snd).add
      contDiff_const
  have hparam : ContDiff ℝ ∞ (fun p : H × ℝ ↦ ∫ u in (0 : ℝ)..1, F (p, u)) :=
    hF.parametric_intervalIntegral
  have hmul : ContDiff ℝ ∞ (fun p : H × ℝ ↦ (p.2 - a) * ∫ u in (0 : ℝ)..1, F (p, u)) :=
    (contDiff_snd.sub contDiff_const).mul hparam
  have hEq : (fun p : H × ℝ ↦ (p.2 - a) * ∫ u in (0 : ℝ)..1, F (p, u)) =
      fun p : H × ℝ ↦ ∫ t in a..p.2, g (p.1, t) := by
    funext p
    by_cases hpa : p.2 - a = 0
    · have hp : p.2 = a := sub_eq_zero.1 hpa
      simp [hp]
    · have hchg := intervalIntegral.integral_comp_mul_add (f := fun t ↦ g (p.1, t))
        (a := (0 : ℝ)) (b := 1) hpa a
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hchg
      calc (p.2 - a) * ∫ u in (0 : ℝ)..1, F (p, u)
          = (p.2 - a) * ((p.2 - a)⁻¹ * ∫ t in a..p.2, g (p.1, t)) := by
            dsimp [F]
            rw [hchg]
            simp [smul_eq_mul]
        _ = ∫ t in a..p.2, g (p.1, t) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpa, one_mul]
  rwa [hEq] at hmul

private theorem exists_vecDivPi_eq_openBoxPi : ∀ (n : ℕ) (a b : Fin n → ℝ)
    (_hab : ∀ i, a i < b i) (h : (Fin n → ℝ) → ℝ)
    (_hh_smooth : ContDiff ℝ ∞ h) (_hh_supp : HasCompactSupport h)
    (_hh_sub : tsupport h ⊆ openBoxPi a b) (_hh_int : ∫ x, h x = 0),
    ∃ V : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ openBoxPi a b ∧ ∀ x, vecDivPi V x = h x
  | 0, a, b, _hab, h, _hh_smooth, _hh_supp, _hh_sub, hh_int => by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun x ↦ ?_⟩
    have hconst : h = fun _ ↦ h x := by
      funext y
      exact congrArg h (Subsingleton.elim y x)
    have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp
    have hx0 : h x = 0 := by
      rw [hconst, integral_const, Measure.real, hvol] at hh_int
      simpa using hh_int
    simp [vecDivPi, hx0]
  | n + 1, a, b, hab, h, hh_smooth, hh_supp, hh_sub, hh_int => by
    let a' : Fin n → ℝ := Fin.init a
    let b' : Fin n → ℝ := Fin.init b
    let al : ℝ := a (Fin.last n)
    let bl : ℝ := b (Fin.last n)
    have hab' : ∀ i : Fin n, a' i < b' i := fun i ↦ hab i.castSucc
    have habl : al < bl := hab (Fin.last n)
    -- Step 1: 1D normalized bump in `(al, bl)`
    obtain ⟨χ, hχ_smooth, _hχ_nonneg, hχ_supp, hχ_sub, hχ_int⟩ :=
      exists_normalizedBump_Ioo habl
    -- Continuous linear equivalences for `Fin.init` and `Fin.snoc`
    let snocCLM : (Fin n → ℝ) × ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          map_add' := fun p q ↦ by
            ext i
            refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
          map_smul' := fun c p ↦ by
            ext i
            refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc] }
    let initCLM : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := Fin.init
          map_add' := fun x y ↦ by ext i; rfl
          map_smul' := fun c x ↦ by ext i; rfl }
    let lastCLM : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (Fin.last n)
    -- Fiber function `g x' y = h (Fin.snoc x' y)`
    let g : (Fin n → ℝ) → ℝ → ℝ := fun x' y ↦ h (Fin.snoc x' y)
    have hg_smooth : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ g p.1 p.2) :=
      hh_smooth.comp snocCLM.contDiff
    have hg_zero_outside : ∀ x' y, y ∉ Ioo al bl → g x' y = 0 := by
      intro x' y hy
      by_contra hne
      have hmem : Fin.snoc x' y ∈ openBoxPi a b := hh_sub (subset_closure hne)
      have hlast := hmem (Fin.last n)
      simp only [Fin.snoc_last] at hlast
      exact hy hlast
    -- Fiberwise integral `hbar x' = ∫ y, g x' y`
    let hbar : (Fin n → ℝ) → ℝ := fun x' ↦ ∫ y, g x' y
    have hbar_eq_interval : ∀ x', hbar x' = ∫ y in al..bl, g x' y := by
      intro x'
      rw [intervalIntegral.integral_of_le habl.le]
      dsimp [hbar]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      refine hg_zero_outside x' y fun hy' ↦ hy ⟨hy'.1, hy'.2.le⟩
    have hbar_smooth : ContDiff ℝ ∞ hbar := by
      have h1 : ContDiff ℝ ∞ (fun x' : Fin n → ℝ ↦ ∫ y in al..bl, g x' y) :=
        hg_smooth.parametric_intervalIntegral
      have hEq : (fun x' : Fin n → ℝ ↦ ∫ y in al..bl, g x' y) = hbar :=
        funext fun x' ↦ (hbar_eq_interval x').symm
      rwa [hEq] at h1
    -- Compact support of `hbar` inside `openBoxPi a' b'`
    let K₁_h : Set (Fin n → ℝ) := Fin.init '' tsupport h
    have hK₁_h_compact : IsCompact K₁_h := hh_supp.image initCLM.continuous
    have hK₁_h_sub : K₁_h ⊆ openBoxPi a' b' := by
      rintro _ ⟨x, hx, rfl⟩ i
      exact hh_sub hx i.castSucc
    have hbar_supp_sub : Function.support hbar ⊆ K₁_h := by
      intro x' hx'
      by_contra hnot
      have hzero : ∀ y, g x' y = 0 := fun y ↦ by
        by_contra hne
        have hmem : Fin.snoc x' y ∈ tsupport h := subset_closure hne
        exact hnot ⟨Fin.snoc x' y, hmem, by simp [Fin.init_snoc]⟩
      exact hx' (by simp [hbar, hzero])
    have hbar_tsupp_sub : tsupport hbar ⊆ openBoxPi a' b' :=
      (closure_minimal hbar_supp_sub hK₁_h_compact.isClosed).trans hK₁_h_sub
    have hbar_compact : HasCompactSupport hbar :=
      HasCompactSupport.of_support_subset_isCompact hK₁_h_compact hbar_supp_sub
    -- Integral of `hbar` equals `∫ h = 0` by Fubini
    have hbar_int : ∫ x', hbar x' = 0 := by
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have hme := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ)
        (Fin.last n)).measurableEmbedding
      have h1 : ∫ x : Fin (n + 1) → ℝ, h x =
          ∫ p : ℝ × (Fin n → ℝ), g p.2 p.1 := by
        have hcomp := hmp.integral_comp hme (fun p : ℝ × (Fin n → ℝ) ↦ g p.2 p.1)
        rw [← hcomp]
        congr 1
        funext x
        dsimp [g, MeasurableEquiv.piFinSuccAbove]
        congr 1
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro j
          simp [Fin.snoc, Fin.init]
      have hg_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g p.2 p.1) volume := by
        have hh_intable : Integrable h volume :=
          hh_smooth.continuous.integrable_of_hasCompactSupport hh_supp
        have hcomp_int := (hmp.integrable_comp_emb hme (g := fun p : ℝ × (Fin n → ℝ) ↦ g p.2 p.1)).1
        refine hcomp_int ?_
        convert hh_intable using 1
        funext x
        dsimp [g, MeasurableEquiv.piFinSuccAbove]
        congr 1
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro j
          simp [Fin.snoc, Fin.init]
      have hswap : ∫ p : ℝ × (Fin n → ℝ), g p.2 p.1 = ∫ x', ∫ y, g x' y := by
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hg_int]
      rw [← hswap, ← h1]
      exact hh_int
    -- Step 2: Apply IH to `hbar`
    obtain ⟨W, hW_smooth, hW_supp, hW_sub, hW_div⟩ :=
      exists_vecDivPi_eq_openBoxPi n a' b' hab' hbar hbar_smooth hbar_compact
        hbar_tsupp_sub hbar_int
    -- Step 3: Define `V`
    let F : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ g p.1 p.2 - hbar p.1 * χ p.2
    have hF_smooth : ContDiff ℝ ∞ F :=
      hg_smooth.sub ((hbar_smooth.comp contDiff_fst).mul (hχ_smooth.comp contDiff_snd))
    let Vlast : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ ∫ t in al..p.2, F (p.1, t)
    have hVlast_smooth : ContDiff ℝ ∞ Vlast :=
      contDiff_intervalIntegral_varUpper hF_smooth al
    let V : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦
      Fin.snoc (χ (x (Fin.last n)) • W (Fin.init x)) (Vlast (Fin.init x, x (Fin.last n)))
    -- Smoothness of `V`
    have hV_smooth : ContDiff ℝ ∞ V := by
      have h1 : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ ↦
          χ (x (Fin.last n)) • W (Fin.init x)) :=
        (hχ_smooth.comp lastCLM.contDiff).smul (hW_smooth.comp initCLM.contDiff)
      have h2 : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ ↦
          Vlast (Fin.init x, x (Fin.last n))) :=
        hVlast_smooth.comp (initCLM.contDiff.prodMk lastCLM.contDiff)
      exact snocCLM.contDiff.comp (h1.prodMk h2)
    -- Compact support of `V` inside `openBoxPi a b`
    let K₁ : Set (Fin n → ℝ) := K₁_h ∪ tsupport W
    have hK₁_compact : IsCompact K₁ := hK₁_h_compact.union hW_supp
    have hK₁_sub : K₁ ⊆ openBoxPi a' b' := union_subset hK₁_h_sub hW_sub
    let K₂ : Set ℝ := ((fun x : Fin (n + 1) → ℝ ↦ x (Fin.last n)) '' tsupport h) ∪ tsupport χ
    have hK₂_compact : IsCompact K₂ := (hh_supp.image lastCLM.continuous).union hχ_supp
    have hK₂_sub : K₂ ⊆ Ioo al bl := by
      refine union_subset ?_ hχ_sub
      rintro _ ⟨x, hx, rfl⟩
      exact hh_sub hx (Fin.last n)
    obtain ⟨α, β, hα_gt, hβ_lt, hK₂_Icc⟩ : ∃ α β : ℝ, al < α ∧ β < bl ∧ K₂ ⊆ Icc α β := by
      rcases K₂.eq_empty_or_nonempty with hEmp | hNe
      · exact ⟨(al + bl) / 2, (al + bl) / 2, by linarith, by linarith, by simp [hEmp]⟩
      · obtain ⟨α, hαK, hα_min⟩ := hK₂_compact.exists_isMinOn hNe continuousOn_id
        obtain ⟨β, hβK, hβ_max⟩ := hK₂_compact.exists_isMaxOn hNe continuousOn_id
        exact ⟨α, β, (hK₂_sub hαK).1, (hK₂_sub hβK).2, fun y hy ↦ ⟨hα_min hy, hβ_max hy⟩⟩
    let K : Set (Fin (n + 1) → ℝ) := snocCLM '' (K₁ ×ˢ Icc α β)
    have hK_compact : IsCompact K := (hK₁_compact.prod isCompact_Icc).image snocCLM.continuous
    have hK_sub : K ⊆ openBoxPi a b := by
      rintro _ ⟨⟨x', y⟩, ⟨hx', hy⟩, rfl⟩ i
      refine Fin.lastCases ?_ ?_ i
      · simp only [snocCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Fin.snoc_last]
        exact ⟨hα_gt.trans_le hy.1, hy.2.trans_lt hβ_lt⟩
      · intro j
        simp only [snocCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Fin.snoc_castSucc]
        exact hK₁_sub hx' j
    have hV_supp_sub : Function.support V ⊆ K := by
      intro x hx
      have h1 : Fin.init x ∈ K₁ := by
        by_contra hnot
        have hW0 : W (Fin.init x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hw ↦ hnot (Or.inr hw)
        have hg0 : ∀ t, g (Fin.init x) t = 0 := fun t ↦ by
          by_contra hne
          exact hnot (Or.inl ⟨Fin.snoc (Fin.init x) t, subset_closure hne, Fin.init_snoc _ _⟩)
        have hbar0 : hbar (Fin.init x) = 0 := by simp [hbar, hg0]
        have hVl0 : Vlast (Fin.init x, x (Fin.last n)) = 0 := by
          simp [Vlast, F, hg0, hbar0]
        have hVx0 : V x = 0 := by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp [V, hW0, hVl0]
        exact hx hVx0
      have h2 : x (Fin.last n) ∈ Icc α β := by
        by_contra hnot
        have hχ0 : χ (x (Fin.last n)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (hK₂_Icc (Or.inr hmem))
        have hF0_of_notMem : ∀ t, t ∉ Icc α β → F (Fin.init x, t) = 0 := fun t ht ↦ by
          have hχt : χ t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hK₂_Icc (Or.inr hmem))
          have hgt : g (Fin.init x) t = 0 := by
            by_contra hne
            have hmt : t ∈ K₂ := Or.inl ⟨Fin.snoc (Fin.init x) t, subset_closure hne, by simp⟩
            exact ht (hK₂_Icc hmt)
          simp [F, hgt, hχt]
        have hVl0 : Vlast (Fin.init x, x (Fin.last n)) = 0 := by
          rcases lt_or_ge (x (Fin.last n)) α with hlt | hge
          · dsimp [Vlast]
            rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_]
            · simp
            · apply hF0_of_notMem
              intro hIcc
              rw [Set.mem_uIcc] at ht
              rcases ht with ⟨_, hle⟩ | ⟨_, hle⟩ <;> linarith [hIcc.1]
          · have hgt : β < x (Fin.last n) := by
              by_contra hle; exact hnot ⟨hge, not_lt.1 hle⟩
            have hlt_al : al < x (Fin.last n) := hα_gt.trans_le hge
            dsimp [Vlast]
            rw [intervalIntegral.integral_of_le hlt_al.le]
            have hfull : ∫ t in Ioc al (x (Fin.last n)), F (Fin.init x, t) =
                ∫ t, F (Fin.init x, t) := by
              refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
              apply hF0_of_notMem
              intro hIcc
              exact ht ⟨hα_gt.trans_le hIcc.1, hIcc.2.trans_lt hgt |>.le⟩
            rw [hfull]
            have hg_int' : Integrable (fun t ↦ g (Fin.init x) t) volume := by
              have hgs : ContDiff ℝ ∞ (fun t ↦ g (Fin.init x) t) :=
                hg_smooth.comp (contDiff_const.prodMk contDiff_id)
              have hgc : HasCompactSupport (fun t ↦ g (Fin.init x) t) := by
                refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
                  (K := Icc α β) fun t ht ↦ ?_
                exact hK₂_Icc (Or.inl ⟨Fin.snoc (Fin.init x) t, subset_closure ht, by simp⟩)
              exact hgs.continuous.integrable_of_hasCompactSupport hgc
            have hχ_int' : Integrable (fun t ↦ hbar (Fin.init x) * χ t) volume :=
              (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp).const_mul _
            change ∫ t, (g (Fin.init x) t - hbar (Fin.init x) * χ t) = 0
            rw [integral_sub hg_int' hχ_int', integral_const_mul, hχ_int, mul_one]
            exact sub_self _
        have hVx0 : V x = 0 := by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp [V, hχ0, hVl0]
        exact hx hVx0
      refine ⟨(Fin.init x, x (Fin.last n)), ⟨h1, h2⟩, ?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [snocCLM]
      · intro j; simp [snocCLM, Fin.init]
    have hV_compact : HasCompactSupport V :=
      HasCompactSupport.of_support_subset_isCompact hK_compact hV_supp_sub
    have hV_tsupp : tsupport V ⊆ openBoxPi a b :=
      (closure_minimal hV_supp_sub hK_compact.isClosed).trans hK_sub
    -- Step 4: Verify `vecDivPi V x = h x`
    have hV_div : ∀ x, vecDivPi V x = h x := by
      intro x
      rw [vecDivPi, Fin.sum_univ_castSucc]
      have hcoord_cast : ∀ i : Fin n,
          fderiv ℝ V x (Pi.single i.castSucc 1) i.castSucc =
            fderiv ℝ W (Fin.init x) (Pi.single i 1) i * χ (x (Fin.last n)) := by
        intro i
        let proj_i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i.castSucc
        let projW_i : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
        have hVi_eq : (fun z ↦ V z i.castSucc) =
            fun z ↦ χ (z (Fin.last n)) * W (Fin.init z) i := by
          funext z; simp [V]
        have hdiffV : DifferentiableAt ℝ V x :=
          (hV_smooth.differentiable (by simp)).differentiableAt
        have h1 : fderiv ℝ V x (Pi.single i.castSucc 1) i.castSucc =
            fderiv ℝ (fun z ↦ V z i.castSucc) x (Pi.single i.castSucc 1) := by
          have hc := proj_i.hasFDerivAt.comp x hdiffV.hasFDerivAt
          exact (congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i.castSucc 1))
            hc.fderiv).symm
        rw [h1, hVi_eq]
        have hχ_at : HasFDerivAt (fun z : Fin (n + 1) → ℝ ↦ χ (z (Fin.last n)))
            ((fderiv ℝ χ (x (Fin.last n))).comp lastCLM) x :=
          ((hχ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x
            lastCLM.hasFDerivAt
        have hW_at : HasFDerivAt (fun z : Fin (n + 1) → ℝ ↦ W (Fin.init z) i)
            ((projW_i.comp (fderiv ℝ W (Fin.init x))).comp initCLM) x :=
          (projW_i.hasFDerivAt.comp (Fin.init x)
            ((hW_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt)).comp x
            initCLM.hasFDerivAt
        have hmul := hχ_at.fun_mul hW_at
        rw [hmul.fderiv]
        have hlast_single : lastCLM (Pi.single i.castSucc (1 : ℝ)) = 0 := by
          simp [lastCLM, Fin.castSucc_ne_last]
        have hinit_single : initCLM (Pi.single i.castSucc (1 : ℝ)) = Pi.single i (1 : ℝ) := by
          ext j
          simp [initCLM, Fin.init, Pi.single_apply]
        simp [projW_i, hlast_single, hinit_single, mul_comm]
      have hcoord_last :
          fderiv ℝ V x (Pi.single (Fin.last n) 1) (Fin.last n) =
            g (Fin.init x) (x (Fin.last n)) - hbar (Fin.init x) * χ (x (Fin.last n)) := by
        let eLast : Fin (n + 1) → ℝ := Pi.single (Fin.last n) (1 : ℝ)
        let γ : ℝ → (Fin (n + 1) → ℝ) := fun t ↦ x + t • eLast
        have hγ : HasDerivAt γ eLast (0 : ℝ) := by
          have := (hasDerivAt_id (0 : ℝ)).smul_const eLast
          simpa [γ] using this.const_add x
        have hγ0 : γ 0 = x := by simp [γ]
        have hVlast_comp : (fun t ↦ V (γ t) (Fin.last n)) =
            fun t ↦ ∫ s in al..(x (Fin.last n) + t), F (Fin.init x, s) := by
          funext t
          have hinit_γ : Fin.init (γ t) = Fin.init x := by
            ext j
            simp [γ, eLast, Fin.init, Fin.castSucc_ne_last]
          have hlast_γ : γ t (Fin.last n) = x (Fin.last n) + t := by
            simp [γ, eLast]
          simp [V, Vlast, hinit_γ, hlast_γ]
        have hdiffV : DifferentiableAt ℝ V x :=
          (hV_smooth.differentiable (by simp)).differentiableAt
        have hleft : HasDerivAt (fun t ↦ V (γ t) (Fin.last n))
            (fderiv ℝ V x eLast (Fin.last n)) (0 : ℝ) := by
          have hcomp : HasFDerivAt (fun z ↦ V z (Fin.last n))
              (lastCLM.comp (fderiv ℝ V x)) (γ 0) := by
            rw [hγ0]
            exact lastCLM.hasFDerivAt.comp x hdiffV.hasFDerivAt
          have hc := hcomp.comp_hasDerivAt (0 : ℝ) hγ
          exact hc
        have hcontF : Continuous (fun s ↦ F (Fin.init x, s)) :=
          hF_smooth.continuous.comp (continuous_const.prodMk continuous_id)
        have hftc : HasDerivAt (fun s ↦ ∫ u in al..s, F (Fin.init x, u))
            (F (Fin.init x, x (Fin.last n))) (x (Fin.last n) + (0 : ℝ)) := by
          rw [add_zero]
          exact intervalIntegral.integral_hasDerivAt_right (hcontF.intervalIntegrable _ _)
            (hcontF.stronglyMeasurableAtFilter _ _) hcontF.continuousAt
        have hshift : HasDerivAt (fun t : ℝ ↦ x (Fin.last n) + t) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x (Fin.last n))
        have hright : HasDerivAt (fun t ↦ V (γ t) (Fin.last n))
            (F (Fin.init x, x (Fin.last n))) (0 : ℝ) := by
          rw [hVlast_comp]
          have hc := hftc.comp (0 : ℝ) hshift
          rw [mul_one] at hc
          exact hc
        exact hleft.unique hright
      simp_rw [hcoord_cast]
      rw [← Finset.sum_mul, hcoord_last]
      have hdivW : ∑ i : Fin n, fderiv ℝ W (Fin.init x) (Pi.single i 1) i = hbar (Fin.init x) :=
        hW_div (Fin.init x)
      rw [hdivW]
      have hgx : g (Fin.init x) (x (Fin.last n)) = h x := by
        dsimp [g]
        congr 1
        exact Fin.snoc_init_self x
      rw [hgx]
      ring
    exact ⟨V, hV_smooth, hV_compact, hV_tsupp, hV_div⟩

/-! ### Part 1B: Open-Box and Cubical-Shell Divergence Solvers on `EuclideanSpaceD d` -/

/-- **Open-box divergence solver** on $\mathbb{R}^d$: every smooth compactly-supported function
$h$ with $\mathrm{supp}(h) \subset \prod_i (a_i, b_i)$ and $\int h = 0$ is the divergence of
a smooth compactly-supported vector field $V$ with $\mathrm{supp}(V) \subset \prod_i (a_i, b_i)$.
-/
theorem exists_vecDiv_eq_openBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {h : EuclideanSpaceD d → ℝ} (hh_smooth : ContDiff ℝ ∞ h) (hh_supp : HasCompactSupport h)
    (hh_sub : tsupport h ⊆ openBox a b) (hh_int : ∫ x, h x = 0) :
    ∃ V : EuclideanSpaceD d → EuclideanSpaceD d, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ openBox a b ∧ ∀ x, vecDiv V x = h x := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let hPi : (Fin d → ℝ) → ℝ := fun y ↦ h (e.symm y)
  have hhPi_smooth : ContDiff ℝ ∞ hPi := hh_smooth.comp e.symm.contDiff
  have hhPi_supp_sub : Function.support hPi ⊆ e '' tsupport h := fun y hy ↦
    ⟨e.symm y, subset_closure hy, e.apply_symm_apply y⟩
  have hhPi_supp : HasCompactSupport hPi :=
    HasCompactSupport.of_support_subset_isCompact (hh_supp.image e.continuous) hhPi_supp_sub
  have hhPi_sub : tsupport hPi ⊆ openBoxPi a b := by
    have hK_closed : IsClosed (e '' tsupport h) := (hh_supp.image e.continuous).isClosed
    refine (closure_minimal hhPi_supp_sub hK_closed).trans ?_
    rintro _ ⟨x, hx, rfl⟩ i
    exact hh_sub hx i
  have hhPi_int : ∫ y : Fin d → ℝ, hPi y = 0 := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
    have hcomp := hmp.integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding hPi
    have hEq : (fun x : EuclideanSpaceD d ↦
        hPi ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x)) = h := by
      funext x; rfl
    rw [hEq] at hcomp
    exact hcomp.symm.trans hh_int
  obtain ⟨VPi, hVPi_smooth, hVPi_supp, hVPi_sub, hVPi_div⟩ :=
    exists_vecDivPi_eq_openBoxPi d a b hab hPi hhPi_smooth hhPi_supp hhPi_sub hhPi_int
  let V : EuclideanSpaceD d → EuclideanSpaceD d := fun x ↦ e.symm (VPi (e x))
  have hV_smooth : ContDiff ℝ ∞ V := e.symm.contDiff.comp (hVPi_smooth.comp e.contDiff)
  have hV_supp_sub : Function.support V ⊆ e.symm '' tsupport VPi := fun x hx ↦
    ⟨e x, subset_closure fun hzero ↦ hx (by simp [V, hzero]), e.symm_apply_apply x⟩
  have hV_supp : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact (hVPi_supp.image e.symm.continuous) hV_supp_sub
  have hV_sub : tsupport V ⊆ openBox a b := by
    have hK_closed : IsClosed (e.symm '' tsupport VPi) :=
      (hVPi_supp.image e.symm.continuous).isClosed
    refine (closure_minimal hV_supp_sub hK_closed).trans ?_
    rintro _ ⟨y, hy, rfl⟩ i
    exact hVPi_sub hy i
  have hV_div : ∀ x, vecDiv V x = h x := by
    intro x
    have hdiffVPi : DifferentiableAt ℝ VPi (e x) :=
      (hVPi_smooth.differentiable (by simp)).differentiableAt
    have hcomp : HasFDerivAt V
        ((e.symm.toContinuousLinearMap.comp (fderiv ℝ VPi (e x))).comp e.toContinuousLinearMap) x :=
      (e.symm.hasFDerivAt.comp (e x) hdiffVPi.hasFDerivAt).comp x e.hasFDerivAt
    rw [vecDiv_def, hcomp.fderiv]
    have hsum : ∑ i : Fin d,
        (((e.symm.toContinuousLinearMap.comp (fderiv ℝ VPi (e x))).comp
          e.toContinuousLinearMap) (EuclideanSpace.single i 1)) i =
        vecDivPi VPi (e x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he : e (EuclideanSpace.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
        ext j; simp [e, Pi.single_apply]
      simp [e, he]
    rw [hsum, hVPi_div (e x)]
    simp [hPi]
  exact ⟨V, hV_smooth, hV_supp, hV_sub, hV_div⟩

private lemma prod_one_sub_add_sum {m : ℕ} (a : Fin m → ℝ) :
    (∑ k : Fin m, a k * ∏ j ∈ Finset.univ.filter (· < k), (1 - a j)) +
      ∏ j : Fin m, (1 - a j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hfilter_cast : ∀ k : Fin m,
        ∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).filter (· < k.castSucc), (1 - a j) =
          ∏ j ∈ (Finset.univ : Finset (Fin m)).filter (· < k), (1 - a j.castSucc) := by
      intro k
      refine Finset.prod_bij
        (fun j hj ↦ j.castPred
          (ne_of_lt ((Finset.mem_filter.1 hj).2.trans (Fin.castSucc_lt_last k))))
        ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred]
        exact hj.2
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 : j₁ ≠ Fin.last m :=
          ne_of_lt ((Finset.mem_filter.1 hj₁).2.trans (Fin.castSucc_lt_last k))
        have h2 : j₂ ≠ Fin.last m :=
          ne_of_lt ((Finset.mem_filter.1 hj₂).2.trans (Fin.castSucc_lt_last k))
        rw [← Fin.castSucc_castPred j₁ h1, ← Fin.castSucc_castPred j₂ h2, hEq]
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact ⟨j.castSucc,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 hj.2⟩,
          Fin.castPred_castSucc⟩
      · intro j hj
        have h1 : j ≠ Fin.last m :=
          ne_of_lt ((Finset.mem_filter.1 hj).2.trans (Fin.castSucc_lt_last k))
        rw [Fin.castSucc_castPred j h1]
    have hfilter_last :
        ∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).filter (· < Fin.last m), (1 - a j) =
          ∏ j : Fin m, (1 - a j.castSucc) := by
      refine Finset.prod_bij (fun j hj ↦ j.castPred (ne_of_lt (Finset.mem_filter.1 hj).2))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 : j₁ ≠ Fin.last m := ne_of_lt (Finset.mem_filter.1 hj₁).2
        have h2 : j₂ ≠ Fin.last m := ne_of_lt (Finset.mem_filter.1 hj₂).2
        rw [← Fin.castSucc_castPred j₁ h1, ← Fin.castSucc_castPred j₂ h2, hEq]
      · intro j _
        exact ⟨j.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩,
          Fin.castPred_castSucc⟩
      · intro j hj
        have h1 : j ≠ Fin.last m := ne_of_lt (Finset.mem_filter.1 hj).2
        rw [Fin.castSucc_castPred j h1]
    simp_rw [hfilter_cast, hfilter_last]
    have hih := ih (fun j ↦ a j.castSucc)
    linarith

/-- **Cubical-shell divergence solver** on $\mathbb{R}^d$ for $d \ge 2$ and $0 \le r < R$:
every smooth compactly-supported function $h$ with $\mathrm{supp}(h) \subset
(-R, R)^d \setminus \overline{(-r, r)^d}$ and $\int h = 0$ is the divergence of a smooth
compactly-supported vector field $V$ with $\mathrm{supp}(V) \subset
(-R, R)^d \setminus \overline{(-r, r)^d}$. -/
theorem exists_vecDiv_eq_cubicalShell {d : ℕ} (hd : 2 ≤ d) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {h : EuclideanSpaceD d → ℝ} (hh_smooth : ContDiff ℝ ∞ h) (hh_supp : HasCompactSupport h)
    (hh_sub : tsupport h ⊆ openCube d R \ closure (openCube d r)) (hh_int : ∫ x, h x = 0) :
    ∃ V : EuclideanSpaceD d → EuclideanSpaceD d, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ openCube d R \ closure (openCube d r) ∧ ∀ x, vecDiv V x = h x := by
  -- Case 1: `r = 0` reduces directly to the open cube `(-R, R)^d`.
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hcube0 : openCube d 0 = ∅ := by
      ext x
      simp only [mem_openCube_iff, mem_empty_iff_false, iff_false]
      push Not
      exact ⟨⟨0, by omega⟩, abs_nonneg _⟩
    have hshell0 : openCube d R \ closure (openCube d 0) = openCube d R := by
      simp [hcube0]
    rw [hshell0] at hh_sub ⊢
    rw [openCube_eq_openBox] at hh_sub ⊢
    exact exists_vecDiv_eq_openBox (fun _ ↦ by linarith) hh_smooth hh_supp hh_sub hh_int
  -- Case 2: `0 < r < R` and `d ≥ 2`.
  -- If `tsupport h = ∅`, take `V = 0`.
  rcases (tsupport h).eq_empty_or_nonempty with hEmp | hNe
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun x ↦ ?_⟩
    have hx : x ∉ tsupport h := by simp [hEmp]
    simp [image_eq_zero_of_notMem_tsupport hx]
  -- Define the `2 * d` open box slabs covering the cubical shell.
  let slabA : Fin d × Bool → Fin d → ℝ := fun α ↦
    if α.2 then Function.update (fun _ ↦ -R) α.1 r else fun _ ↦ -R
  let slabB : Fin d × Bool → Fin d → ℝ := fun α ↦
    if α.2 then fun _ ↦ R else Function.update (fun _ ↦ R) α.1 (-r)
  have hslab_lt : ∀ α i, slabA α i < slabB α i := by
    rintro ⟨i, b⟩ j
    cases b <;> dsimp [slabA, slabB]
    · by_cases hji : j = i <;> simp [hji] <;> linarith
    · by_cases hji : j = i <;> simp [hji] <;> linarith
  have hslab_sub : ∀ α, openBox (slabA α) (slabB α) ⊆ openCube d R \ closure (openCube d r) := by
    rintro ⟨i, b⟩ x hx
    rw [closure_openCube_eq_closedCube hr_pos]
    refine ⟨fun j ↦ ?_, fun hc ↦ ?_⟩
    · have hj := hx j
      cases b <;> dsimp [slabA, slabB] at hj
      · by_cases hji : j = i
        · subst hji; simp at hj; rw [abs_lt]; constructor <;> linarith
        · simp [hji] at hj; rw [abs_lt]; constructor <;> linarith
      · by_cases hji : j = i
        · subst hji; simp at hj; rw [abs_lt]; constructor <;> linarith
        · simp [hji] at hj; rw [abs_lt]; constructor <;> linarith
    · have hi := hx i
      have hci := abs_le.1 (hc i)
      cases b <;> dsimp [slabA, slabB] at hi <;> simp at hi <;> linarith
  -- Choose `δ > 0` such that `∀ x ∈ tsupport h, ∃ i, r + 2 * δ < |x i|`.
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let maxAbs : EuclideanSpaceD d → ℝ := fun x ↦
    Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ |x i|)
  have hmaxAbs_cont : Continuous maxAbs := by
    have hEq : maxAbs = Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ _⟩
        (fun i (x : EuclideanSpaceD d) ↦ |x i|) := by
      ext x
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i hi ↦
          (Finset.le_sup' (f := fun i (y : EuclideanSpaceD d) ↦ |y i|) hi) x
      · exact (Finset.sup'_le (a := maxAbs) _ _ fun i hi (y : EuclideanSpaceD d) ↦
          Finset.le_sup' (f := fun j ↦ |y j|) hi) x
    rw [hEq]
    exact Continuous.finset_sup' _ fun i _ ↦ continuous_abs.comp (EuclideanSpace.proj i).continuous
  obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := hh_supp.exists_isMinOn hNe hmaxAbs_cont.continuousOn
  have hm_gt : r < maxAbs x_min := by
    have hnotc : x_min ∉ closedCube d r := by
      rw [← closure_openCube_eq_closedCube hr_pos]
      exact (hh_sub hx_min_mem).2
    rw [mem_closedCube_iff] at hnotc
    push Not at hnotc
    obtain ⟨i, hi⟩ := hnotc
    exact hi.trans_le (Finset.le_sup' (fun j ↦ |x_min j|) (Finset.mem_univ i))
  set δ : ℝ := (maxAbs x_min - r) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  -- Define smooth slab cutoffs `ψ α`.
  let ψ : Fin d × Bool → EuclideanSpaceD d → ℝ := fun α x ↦
    if α.2 then smoothStep (r + δ) (r + 2 * δ) (x α.1)
    else smoothStep (r + δ) (r + 2 * δ) (-x α.1)
  have hψ_smooth : ∀ α, ContDiff ℝ ∞ (ψ α) := by
    rintro ⟨i, b⟩
    cases b <;> dsimp [ψ]
    · exact (contDiff_smoothStep _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.neg
    · exact (contDiff_smoothStep _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  -- Enumerate `Fin d × Bool` by `Fin (Fintype.card (Fin d × Bool))`.
  let enum : Fin (Fintype.card (Fin d × Bool)) ≃ Fin d × Bool := (Fintype.equivFin _).symm
  let w : Fin (Fintype.card (Fin d × Bool)) → EuclideanSpaceD d → ℝ := fun k x ↦
    ψ (enum k) x * ∏ j ∈ Finset.univ.filter (· < k), (1 - ψ (enum j) x)
  let hPiece : Fin d × Bool → EuclideanSpaceD d → ℝ := fun α x ↦ w (enum.symm α) x * h x
  have hw_smooth : ∀ k, ContDiff ℝ ∞ (w k) := fun k ↦
    (hψ_smooth (enum k)).mul
      (contDiff_finset_prod _ fun j _ ↦ contDiff_const.sub (hψ_smooth (enum j)))
  have hhPiece_smooth : ∀ α, ContDiff ℝ ∞ (hPiece α) := fun α ↦
    (hw_smooth (enum.symm α)).mul hh_smooth
  have hhPiece_supp : ∀ α, HasCompactSupport (hPiece α) := fun α ↦ hh_supp.mul_left
  have hhPiece_sub : ∀ α, tsupport (hPiece α) ⊆ openBox (slabA α) (slabB α) := by
    rintro ⟨i, b⟩
    let S : Set (EuclideanSpaceD d) :=
      tsupport h ∩ if b then {x | r + δ ≤ x i} else {x | x i ≤ -(r + δ)}
    have hS_closed : IsClosed S := by
      refine (isClosed_tsupport h).inter ?_
      cases b
      · exact isClosed_le (EuclideanSpace.proj i).continuous continuous_const
      · exact isClosed_le continuous_const (EuclideanSpace.proj i).continuous
    have hsupp_sub : Function.support (hPiece (i, b)) ⊆ S := by
      intro x hx
      have hne_h : h x ≠ 0 := fun h0 ↦ hx (by simp [hPiece, h0])
      refine ⟨subset_closure hne_h, ?_⟩
      have hne_ψ : ψ (i, b) x ≠ 0 := fun h0 ↦
        hx (by simp [hPiece, w, h0])
      cases b <;> dsimp [ψ] at hne_ψ ⊢
      · by_contra hlt
        exact hne_ψ (smoothStep_eq_zero_of_le (by linarith) (by linarith [not_le.1 hlt]))
      · by_contra hlt
        exact hne_ψ (smoothStep_eq_zero_of_le (by linarith) (by linarith [not_le.1 hlt]))
    refine (closure_minimal hsupp_sub hS_closed).trans ?_
    rintro x ⟨hxh, hxb⟩ j
    have hcube := (hh_sub hxh).1 j
    rw [abs_lt] at hcube
    cases b <;> dsimp [slabA, slabB] at hxb ⊢
    · by_cases hji : j = i
      · subst hji; simp only [Function.update_self, mem_Ioo]; exact ⟨hcube.1, by linarith⟩
      · simp only [Function.update_of_ne hji, mem_Ioo]; exact hcube
    · by_cases hji : j = i
      · subst hji; simp only [Function.update_self, mem_Ioo]; exact ⟨by linarith, hcube.2⟩
      · simp only [Function.update_of_ne hji, mem_Ioo]; exact hcube
  have hsum_hPiece : ∀ x, ∑ α : Fin d × Bool, hPiece α x = h x := by
    intro x
    by_cases hxh : x ∈ tsupport h
    · have hmax : r + 2 * δ < maxAbs x := by
        have hle : maxAbs x_min ≤ maxAbs x := hx_min_le hxh
        dsimp [δ]
        linarith
      obtain ⟨i, _, hi⟩ := (Finset.lt_sup'_iff _).1 hmax
      have hex_one : ∃ α : Fin d × Bool, ψ α x = 1 := by
        rcases lt_abs.1 hi with hpos | hneg
        · exact ⟨(i, true), smoothStep_eq_one_of_le (by linarith) hpos.le⟩
        · exact ⟨(i, false), smoothStep_eq_one_of_le (by linarith) hneg.le⟩
      obtain ⟨α₁, hα₁⟩ := hex_one
      have hprod0 : ∏ j : Fin (Fintype.card (Fin d × Bool)), (1 - ψ (enum j) x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (enum.symm α₁)) (by simp [hα₁])
      have hsum_w : ∑ k : Fin (Fintype.card (Fin d × Bool)), w k x = 1 := by
        have hid := prod_one_sub_add_sum (fun j ↦ ψ (enum j) x)
        rw [hprod0, add_zero] at hid
        exact hid
      calc ∑ α : Fin d × Bool, hPiece α x
          = ∑ k : Fin (Fintype.card (Fin d × Bool)), w k x * h x := by
            refine Fintype.sum_equiv enum.symm _ _ fun α ↦ rfl
        _ = (∑ k, w k x) * h x := (Finset.sum_mul _ _ _).symm
        _ = h x := by rw [hsum_w, one_mul]
    · have hx0 : h x = 0 := image_eq_zero_of_notMem_tsupport hxh
      simp [hPiece, hx0]
  -- Step 2: Balance integrals across the 2-step star rooted at `root = (i₀, true)`.
  let root : Fin d × Bool := (i₀, true)
  let opp : Fin d × Bool := (i₀, false)
  let mid : Fin d × Bool := (i₁, true)
  have hroot_ne_opp : root ≠ opp := by simp [root, opp]
  have hroot_ne_mid : root ≠ mid := by simp [root, mid, hi₀₁]
  have hopp_ne_mid : opp ≠ mid := by simp [opp, mid, hi₀₁]
  have htsupp_cmul : ∀ (a : ℝ) (f : EuclideanSpaceD d → ℝ),
      tsupport (fun x ↦ a * f x) ⊆ tsupport f := fun a f ↦
    closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport f)
  have hcs_sum : ∀ {E : Type} [NormedAddCommGroup E] (s : Finset (Fin d × Bool))
      (f : Fin d × Bool → EuclideanSpaceD d → E),
      (∀ β ∈ s, HasCompactSupport (f β)) → HasCompactSupport (fun x ↦ ∑ β ∈ s, f β x) := by
    intro E _ s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
    | insert a s ha ih =>
      have hEq : (fun x ↦ ∑ β ∈ insert a s, f β x) = fun x ↦ f a x + ∑ β ∈ s, f β x := by
        funext x; exact Finset.sum_insert ha
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun β hβ ↦ hf β (Finset.mem_insert_of_mem hβ))
  have htsupp_sum : ∀ {E : Type} [NormedAddCommGroup E] (s : Finset (Fin d × Bool))
      (f : Fin d × Bool → EuclideanSpaceD d → E) (U : Set (EuclideanSpaceD d)),
      (∀ β ∈ s, tsupport (f β) ⊆ U) → tsupport (fun x ↦ ∑ β ∈ s, f β x) ⊆ U := by
    intro E _ s f U hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hEq : (fun x ↦ ∑ β ∈ insert a s, f β x) = fun x ↦ f a x + ∑ β ∈ s, f β x := by
        funext x; exact Finset.sum_insert ha
      rw [hEq]
      exact (tsupport_add _ _).trans (union_subset (hf a (Finset.mem_insert_self a s))
        (ih fun β hβ ↦ hf β (Finset.mem_insert_of_mem hβ)))
  have hint_sum_int : ∀ (s : Finset (Fin d × Bool)) (f : Fin d × Bool → EuclideanSpaceD d → ℝ),
      (∀ β ∈ s, Integrable (f β) volume) → Integrable (fun x ↦ ∑ β ∈ s, f β x) volume := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero (EuclideanSpaceD d) ℝ volume
    | insert a s ha ih =>
      have hEq : (fun x ↦ ∑ β ∈ insert a s, f β x) = fun x ↦ f a x + ∑ β ∈ s, f β x := by
        funext x; exact Finset.sum_insert ha
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun β hβ ↦ hf β (Finset.mem_insert_of_mem hβ))
  have hint_sum : ∀ (s : Finset (Fin d × Bool)) (f : Fin d × Bool → EuclideanSpaceD d → ℝ),
      (∀ β ∈ s, Integrable (f β) volume) →
      ∫ x, (∑ β ∈ s, f β x) = ∑ β ∈ s, ∫ x, f β x := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hEq : (fun x ↦ ∑ β ∈ insert a s, f β x) = fun x ↦ f a x + ∑ β ∈ s, f β x := by
        funext x; exact Finset.sum_insert ha
      have hsum_int : Integrable (fun x ↦ ∑ β ∈ s, f β x) volume :=
        hint_sum_int s f fun β hβ ↦ hf β (Finset.mem_insert_of_mem hβ)
      rw [hEq, integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
        ih fun β hβ ↦ hf β (Finset.mem_insert_of_mem hβ), Finset.sum_insert ha]
  -- Normalized bump in `slab α ∩ slab root` for every `α` with `α.1 ≠ i₀`.
  have hinter_root : ∀ α : Fin d × Bool, α.1 ≠ i₀ →
      ∃ χ : EuclideanSpaceD d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ openBox (slabA α) (slabB α) ∩ openBox (slabA root) (slabB root) ∧
        ∫ x, χ x = 1 := by
    intro α hα
    let aI : Fin d → ℝ := fun j ↦ max (slabA α j) (slabA root j)
    let bI : Fin d → ℝ := fun j ↦ min (slabB α j) (slabB root j)
    have hlt : ∀ j, aI j < bI j := by
      intro j
      dsimp [aI, bI, slabA, slabB, root]
      rcases α with ⟨i, b⟩
      dsimp at hα ⊢
      cases b <;> dsimp <;> rw [max_lt_iff, lt_min_iff, lt_min_iff]
      · by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, Function.update_of_ne hα]
          constructor <;> constructor <;> linarith
        · by_cases hj0 : j = i₀
          · subst hj0
            simp only [Function.update_self, Function.update_of_ne (Ne.symm hα)]
            constructor <;> constructor <;> linarith
          · simp only [Function.update_of_ne hji, Function.update_of_ne hj0]
            constructor <;> constructor <;> linarith
      · by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, Function.update_of_ne hα]
          constructor <;> constructor <;> linarith
        · by_cases hj0 : j = i₀
          · subst hj0
            simp only [Function.update_self, Function.update_of_ne (Ne.symm hα)]
            constructor <;> constructor <;> linarith
          · simp only [Function.update_of_ne hji, Function.update_of_ne hj0]
            constructor <;> constructor <;> linarith
    obtain ⟨χ, hχs, _, hχc, hχsub, hχi⟩ := exists_normalizedBump_openBox hlt
    refine ⟨χ, hχs, hχc, hχsub.trans fun x hx ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, hχi⟩
    · exact ⟨(le_max_left _ _).trans_lt (hx j).1, (hx j).2.trans_le (min_le_left _ _)⟩
    · exact ⟨(le_max_right _ _).trans_lt (hx j).1, (hx j).2.trans_le (min_le_right _ _)⟩
  -- Normalized bump in `slab opp ∩ slab mid`.
  have hinter_opp : ∃ χ : EuclideanSpaceD d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ openBox (slabA opp) (slabB opp) ∩ openBox (slabA mid) (slabB mid) ∧
      ∫ x, χ x = 1 := by
    let aI : Fin d → ℝ := fun j ↦ max (slabA opp j) (slabA mid j)
    let bI : Fin d → ℝ := fun j ↦ min (slabB opp j) (slabB mid j)
    have hlt : ∀ j, aI j < bI j := by
      intro j
      dsimp [aI, bI, slabA, slabB, opp, mid]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      by_cases hj0 : j = i₀
      · subst hj0
        simp only [Function.update_self, Function.update_of_ne hi₀₁]
        constructor <;> constructor <;> linarith
      · by_cases hj1 : j = i₁
        · subst hj1
          simp only [Function.update_self, Function.update_of_ne (Ne.symm hi₀₁)]
          constructor <;> constructor <;> linarith
        · simp only [Function.update_of_ne hj0, Function.update_of_ne hj1]
          constructor <;> constructor <;> linarith
    obtain ⟨χ, hχs, _, hχc, hχsub, hχi⟩ := exists_normalizedBump_openBox hlt
    refine ⟨χ, hχs, hχc, hχsub.trans fun x hx ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, hχi⟩
    · exact ⟨(le_max_left _ _).trans_lt (hx j).1, (hx j).2.trans_le (min_le_left _ _)⟩
    · exact ⟨(le_max_right _ _).trans_lt (hx j).1, (hx j).2.trans_le (min_le_right _ _)⟩
  obtain ⟨χ_opp, hχ_opp_s, hχ_opp_c, hχ_opp_sub, hχ_opp_i⟩ := hinter_opp
  have hχ_root_exists : ∀ α : Fin d × Bool,
      ∃ χ : EuclideanSpaceD d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (α.1 ≠ i₀ →
          tsupport χ ⊆ openBox (slabA α) (slabB α) ∩ openBox (slabA root) (slabB root) ∧
          ∫ x, χ x = 1) := by
    intro α
    by_cases hα : α.1 ≠ i₀
    · obtain ⟨χ, h1, h2, h3, h4⟩ := hinter_root α hα
      exact ⟨χ, h1, h2, fun _ ↦ ⟨h3, h4⟩⟩
    · exact ⟨0, contDiff_const, HasCompactSupport.zero, fun h ↦ absurd h hα⟩
  choose χ_root hχ_root_s hχ_root_c hχ_root_prop using hχ_root_exists
  -- Coefficients `c α = ∫ hPiece α`
  let c : Fin d × Bool → ℝ := fun α ↦ ∫ x, hPiece α x
  let others : Finset (Fin d × Bool) := Finset.univ.filter fun α ↦ α.1 ≠ i₀ ∧ α ≠ mid
  let gPiece : Fin d × Bool → EuclideanSpaceD d → ℝ := fun α x ↦
    if α = opp then hPiece opp x - c opp * χ_opp x
    else if α = mid then hPiece mid x + c opp * χ_opp x - (c mid + c opp) * χ_root mid x
    else if α = root then
      hPiece root x + (c mid + c opp) * χ_root mid x + ∑ β ∈ others, c β * χ_root β x
    else hPiece α x - c α * χ_root α x
  have hgPiece_smooth : ∀ α, ContDiff ℝ ∞ (gPiece α) := by
    intro α
    dsimp [gPiece]
    split_ifs
    · exact (hhPiece_smooth opp).sub (contDiff_const.mul hχ_opp_s)
    · exact ((hhPiece_smooth mid).add (contDiff_const.mul hχ_opp_s)).sub
        (contDiff_const.mul (hχ_root_s mid))
    · exact ((hhPiece_smooth root).add (contDiff_const.mul (hχ_root_s mid))).add
        (ContDiff.sum fun β _ ↦ contDiff_const.mul (hχ_root_s β))
    · exact (hhPiece_smooth α).sub (contDiff_const.mul (hχ_root_s α))
  have hgPiece_supp : ∀ α, HasCompactSupport (gPiece α) := by
    intro α
    dsimp [gPiece]
    split_ifs
    · exact (hhPiece_supp opp).sub (hχ_opp_c.mul_left)
    · exact ((hhPiece_supp mid).add (hχ_opp_c.mul_left)).sub ((hχ_root_c mid).mul_left)
    · exact ((hhPiece_supp root).add ((hχ_root_c mid).mul_left)).add
        (hcs_sum others (fun β x ↦ c β * χ_root β x) fun β _ ↦ (hχ_root_c β).mul_left)
    · exact (hhPiece_supp α).sub ((hχ_root_c α).mul_left)
  have hgPiece_sub : ∀ α, tsupport (gPiece α) ⊆ openBox (slabA α) (slabB α) := by
    intro α
    dsimp [gPiece]
    split_ifs with h1 h2 h3
    · subst h1
      exact (tsupport_sub _ _).trans (union_subset (hhPiece_sub opp)
        ((htsupp_cmul _ _).trans (hχ_opp_sub.trans inter_subset_left)))
    · subst h2
      have hmid_ne : mid.1 ≠ i₀ := Ne.symm hi₀₁
      refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
      · exact (tsupport_add _ _).trans (union_subset (hhPiece_sub mid)
          ((htsupp_cmul _ _).trans (hχ_opp_sub.trans inter_subset_right)))
      · exact (htsupp_cmul _ _).trans
          ((hχ_root_prop mid hmid_ne).1.trans inter_subset_left)
    · subst h3
      have hmid_ne : mid.1 ≠ i₀ := Ne.symm hi₀₁
      refine (tsupport_add _ _).trans (union_subset ?_ ?_)
      · exact (tsupport_add _ _).trans (union_subset (hhPiece_sub root)
          ((htsupp_cmul _ _).trans
            ((hχ_root_prop mid hmid_ne).1.trans inter_subset_right)))
      · refine htsupp_sum others (fun β x ↦ c β * χ_root β x) _ fun β hβ ↦ ?_
        have hβne : β.1 ≠ i₀ := (Finset.mem_filter.1 hβ).2.1
        exact (htsupp_cmul _ _).trans
          ((hχ_root_prop β hβne).1.trans inter_subset_right)
    · have hα_ne : α.1 ≠ i₀ := by
        intro hEq
        rcases α with ⟨i, b⟩
        dsimp at hEq
        subst hEq
        cases b
        · exact h1 rfl
        · exact h3 rfl
      exact (tsupport_sub _ _).trans (union_subset (hhPiece_sub α)
        ((htsupp_cmul _ _).trans
          ((hχ_root_prop α hα_ne).1.trans inter_subset_left)))
  have hsum_gPiece : ∀ x, ∑ α : Fin d × Bool, gPiece α x = h x := by
    intro x
    have hsplit : (Finset.univ : Finset (Fin d × Bool)) =
        insert root (insert mid (insert opp others)) := by
      ext ⟨i, b⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        others, root, mid, opp]
      by_cases hi : i = i₀
      · subst hi; cases b <;> simp
      · by_cases hm : (i, b) = (i₁, true)
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr ⟨hi, hm⟩))
    have hroot_not : root ∉ insert mid (insert opp others) := by
      simp [hroot_ne_mid, hroot_ne_opp, others, root]
    have hmid_not : mid ∉ insert opp others := by
      simp [hopp_ne_mid.symm, others]
    have hopp_not : opp ∉ others := by
      simp [others, opp]
    have hothers_g : ∀ β ∈ others, gPiece β x = hPiece β x - c β * χ_root β x := by
      intro β hβ
      have hβ1 : β.1 ≠ i₀ := (Finset.mem_filter.1 hβ).2.1
      have hβ2 : β ≠ mid := (Finset.mem_filter.1 hβ).2.2
      have hβ_opp : β ≠ opp := fun he ↦ hβ1 (by simp [he, opp])
      have hβ_root : β ≠ root := fun he ↦ hβ1 (by simp [he, root])
      simp [gPiece, hβ_opp, hβ2, hβ_root]
    rw [← hsum_hPiece x, hsplit, Finset.sum_insert hroot_not, Finset.sum_insert hmid_not,
      Finset.sum_insert hopp_not, Finset.sum_insert hroot_not, Finset.sum_insert hmid_not,
      Finset.sum_insert hopp_not, Finset.sum_congr rfl hothers_g, Finset.sum_sub_distrib]
    simp only [gPiece, ite_true, hroot_ne_opp, hroot_ne_mid, hopp_ne_mid.symm, ite_false]
    ring
  have hgPiece_int : ∀ α, ∫ x, gPiece α x = 0 := by
    have hInt_h : ∀ α, Integrable (hPiece α) volume := fun α ↦
      (hhPiece_smooth α).continuous.integrable_of_hasCompactSupport (hhPiece_supp α)
    have hInt_χopp : Integrable χ_opp volume :=
      hχ_opp_s.continuous.integrable_of_hasCompactSupport hχ_opp_c
    have hInt_χroot : ∀ α, Integrable (χ_root α) volume := fun α ↦
      (hχ_root_s α).continuous.integrable_of_hasCompactSupport (hχ_root_c α)
    have hInt_g : ∀ α, Integrable (gPiece α) volume := fun α ↦
      (hgPiece_smooth α).continuous.integrable_of_hasCompactSupport (hgPiece_supp α)
    have hnonroot : ∀ α, α ≠ root → ∫ x, gPiece α x = 0 := by
      intro α hα_root
      dsimp [gPiece]
      simp only [hα_root, ite_false]
      split_ifs with h1 h2
      · rw [integral_sub (hInt_h opp) (hInt_χopp.const_mul _), integral_const_mul, hχ_opp_i,
          mul_one]
        exact sub_self _
      · have hmid_ne : mid.1 ≠ i₀ := Ne.symm hi₀₁
        have hsum_mid : Integrable (fun x ↦ hPiece mid x + c opp * χ_opp x) volume :=
          (hInt_h mid).add (hInt_χopp.const_mul _)
        rw [integral_sub hsum_mid ((hInt_χroot mid).const_mul _),
          integral_add (hInt_h mid) (hInt_χopp.const_mul _),
          integral_const_mul, integral_const_mul, hχ_opp_i, (hχ_root_prop mid hmid_ne).2]
        dsimp [c]; ring
      · have hα_ne : α.1 ≠ i₀ := by
          intro hEq
          rcases α with ⟨i, b⟩
          dsimp at hEq; subst hEq
          cases b
          · exact h1 rfl
          · exact hα_root rfl
        rw [integral_sub (hInt_h α) ((hInt_χroot α).const_mul _), integral_const_mul,
          (hχ_root_prop α hα_ne).2, mul_one]
        exact sub_self _
    intro α
    by_cases hα : α = root
    · subst hα
      have htot : ∑ β : Fin d × Bool, ∫ x, gPiece β x = 0 := by
        rw [← hint_sum Finset.univ gPiece fun β _ ↦ hInt_g β]
        have hEq : (fun x ↦ ∑ β : Fin d × Bool, gPiece β x) = h := funext hsum_gPiece
        rw [hEq]
        exact hh_int
      have hsum_single : ∑ β : Fin d × Bool, ∫ x, gPiece β x = ∫ x, gPiece root x := by
        rw [Finset.sum_eq_single root]
        · intro β _ hβ; exact hnonroot β hβ
        · intro h; exact absurd (Finset.mem_univ root) h
      rw [← hsum_single]
      exact htot
    · exact hnonroot α hα
  -- Step 3: Solve `vecDiv V_α = gPiece α` on each open box slab and sum.
  choose VPiece hVPiece_smooth hVPiece_supp hVPiece_sub hVPiece_div using
    fun α ↦ exists_vecDiv_eq_openBox (hslab_lt α) (hgPiece_smooth α) (hgPiece_supp α)
      (hgPiece_sub α) (hgPiece_int α)
  refine ⟨fun x ↦ ∑ α : Fin d × Bool, VPiece α x, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun α _ ↦ hVPiece_smooth α
  · exact hcs_sum Finset.univ VPiece fun α _ ↦ hVPiece_supp α
  · exact htsupp_sum Finset.univ VPiece _ fun α _ ↦ (hVPiece_sub α).trans (hslab_sub α)
  · intro x
    rw [vecDiv_sum Finset.univ fun α _ ↦
      ((hVPiece_smooth α).differentiable (by simp)).differentiableAt]
    simp_rw [hVPiece_div]
    exact hsum_gPiece x

end

end Papers.arxiv_2507_00616
