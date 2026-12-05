module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.Defs

/-!
# Nonsmooth Fractional Programming: FSSM, AFSSM, and IFSSM Algorithmic Trajectories

Algorithmic step operators, trajectory predicates, range invariants, and trajectory existence
theorems for *Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
Constraints* (`arXiv:2509.01151`, `PN_FSSM_submitted.tex`,
Sections 3 and 4):

1. **Fixed-Point Subgradient Splitting Method (FSSM)**: auxiliary step `fssmAux` and trajectory
   predicate `IsFSSMSeq` with range invariants and finite-dimensional existence
   (`exists_isFSSMSeq`).
2. **Adaptive Fixed-Point Subgradient Splitting Method (AFSSM)**: step-normalization scale
   `afssmStepScale`, auxiliary step `afssmAux` with unit-ball displacement bounds, trajectory
   predicate `IsAFSSMSeq`, one-step shift invariance (`IsAFSSMSeq.shift_one`), and existence
   (`exists_isAFSSMSeq`).
3. **Incremental Fixed-Point Subgradient Splitting Method (IFSSM)**: inner auxiliary step
   `ifssmAux`, trajectory predicate `IsIFSSMSeq` with inner/outer range invariants, and existence
   (`exists_isIFSSMSeq`).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- **FSSM**: `fssmAux`, `fssmAux_def`, `fssmAux_eq_sub_smul`, `fssmAux_sub_self`,
  `self_sub_fssmAux`, `norm_self_sub_fssmAux`, `IsFSSMSeq`, `isFSSMSeq_def`, `isFSSMSeq_iff`,
  `IsFSSMSeq.eta_pos`, `IsFSSMSeq.g_init_pos`, `IsFSSMSeq.df_mem`, `IsFSSMSeq.dh_mem`,
  `IsFSSMSeq.step`, `IsFSSMSeq.mem_range_succ`, `IsFSSMSeq.mem_range`, `IsFSSMSeq.g_pos`,
  `IsFSSMSeq.g_ne_zero`, `IsFSSMSeq.shift_one`, `exists_isFSSMSeq`.
- **AFSSM**: `afssmStepScale`, `afssmStepScale_def`, `one_le_afssmStepScale`,
  `afssmStepScale_pos`, `norm_le_afssmStepScale`, `afssmAux`, `afssmAux_def`,
  `afssmAux_sub_self`, `self_sub_afssmAux`, `norm_afssmAux_sub_le_abs`, `norm_afssmAux_sub_le`,
  `norm_sub_afssmAux_sq_le`, `norm_afssmAux_sub_sq_le`, `IsAFSSMSeq`, `isAFSSMSeq_def`,
  `isAFSSMSeq_iff`, `IsAFSSMSeq.eta_pos`, `IsAFSSMSeq.g_init_pos`, `IsAFSSMSeq.df_mem`,
  `IsAFSSMSeq.dh_mem`, `IsAFSSMSeq.step`, `IsAFSSMSeq.mem_range_succ`, `IsAFSSMSeq.mem_range`,
  `IsAFSSMSeq.g_pos`, `IsAFSSMSeq.g_ne_zero`, `IsAFSSMSeq.shift_one`, `exists_isAFSSMSeq`.
- **IFSSM**: `ifssmAux`, `ifssmAux_def`, `ifssmAux_eq_sub_smul`, `ifssmAux_sub_xPrev`,
  `xPrev_sub_ifssmAux`, `norm_xPrev_sub_ifssmAux`, `IsIFSSMSeq`, `isIFSSMSeq_def`, `isIFSSMSeq_iff`,
  `IsIFSSMSeq.eta_pos`, `IsIFSSMSeq.g_init_pos`, `IsIFSSMSeq.xInner_zero`, `IsIFSSMSeq.df_mem`,
  `IsIFSSMSeq.dh_mem`, `IsIFSSMSeq.inner_step`, `IsIFSSMSeq.outer_step`,
  `IsIFSSMSeq.xInner_succ_mem_range`, `IsIFSSMSeq.mem_range_succ`,
  `IsIFSSMSeq.mem_iUnion_range_succ`, `IsIFSSMSeq.mem_iUnion_range`, `IsIFSSMSeq.g_pos`,
  `IsIFSSMSeq.g_ne_zero`, `IsIFSSMSeq.shift_one`, `exists_isIFSSMSeq`.

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 3.1, Algorithm 1 (`\label{main-algor}`, lines 379–433): `fssmAux`, `IsFSSMSeq`,
  `exists_isFSSMSeq`.
- Section 3.2, Algorithm 2 (`\label{algor2}`, lines 659–695) and Remark (lines 687–689):
  `afssmStepScale`, `afssmAux`, `norm_afssmAux_sub_le`, `IsAFSSMSeq`, `IsAFSSMSeq.shift_one`,
  `exists_isAFSSMSeq`.
- Section 4, Algorithm 3 (`\label{incremental-algor}`, lines 923–963): `ifssmAux`, `IsIFSSMSeq`,
  `exists_isIFSSMSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Fixed-Point Subgradient Splitting Method (FSSM) -/

section FSSMAux
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Auxiliary FSSM step $y = x - \eta \cdot df - (\eta \cdot f(x)/g(x)) \cdot dh$ prior to applying
the fixed-point operator $T$. -/
noncomputable def fssmAux (f g : H → ℝ) (η : ℝ) (x df dh : H) : H :=
  x - η • df - (η * fractionalRatio f g x) • dh
theorem fssmAux_def (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    fssmAux f g η x df dh = x - η • df - (η * fractionalRatio f g x) • dh := rfl

/-- Factored scalar-multiple form $x - \eta \cdot (df + (f(x)/g(x)) \cdot dh)$ of `fssmAux`. -/
theorem fssmAux_eq_sub_smul (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    fssmAux f g η x df dh = x - η • (df + fractionalRatio f g x • dh) := by
  rw [fssmAux_def, smul_add, smul_smul, sub_add_eq_sub_sub]
@[simp, grind =] theorem fssmAux_sub_self (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    fssmAux f g η x df dh - x = -(η • (df + fractionalRatio f g x • dh)) := by
  rw [fssmAux_eq_sub_smul, sub_sub_cancel_left]
@[simp, grind =] theorem self_sub_fssmAux (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    x - fssmAux f g η x df dh = η • (df + fractionalRatio f g x • dh) := by
  rw [fssmAux_eq_sub_smul, sub_sub_cancel]
end FSSMAux

section FSSMAuxNorm
variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Norm of the FSSM displacement $x - y = \eta \cdot (df + (f(x)/g(x)) \cdot dh)$ for
$\eta \ge 0$. -/
theorem norm_self_sub_fssmAux (f g : H → ℝ) {η : ℝ} (hη : 0 ≤ η) (x df dh : H) :
    ‖x - fssmAux f g η x df dh‖ = η * ‖df + fractionalRatio f g x • dh‖ := by
  rw [self_sub_fssmAux, norm_smul, Real.norm_of_nonneg hη]

end FSSMAuxNorm

section FSSMSeq
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory predicate for the Fixed-Point Subgradient Splitting Method (FSSM): positive step
sizes $\eta_n > 0$, initial denominator positivity $g(x_0) > 0$, subgradient selections
$df_n \in \partial f(x_n)$ and $dh_n \in \partial(-g)(x_n)$, and update
$x_{n+1} = T(\mathrm{fssmAux}(f, g, \eta_n, x_n, df_n, dh_n))$. -/
def IsFSSMSeq (T : H → H) (f g : H → ℝ) (η : ℕ → ℝ) (x df dh : ℕ → H) : Prop :=
  (∀ n, 0 < η n) ∧ 0 < g (x 0) ∧ (∀ n, df n ∈ hilbertSubdiff f (x n)) ∧
    (∀ n, dh n ∈ hilbertSubdiff (-g) (x n)) ∧
    ∀ n, x (n + 1) = T (fssmAux f g (η n) (x n) (df n) (dh n))
theorem isFSSMSeq_def (T : H → H) (f g : H → ℝ) (η : ℕ → ℝ) (x df dh : ℕ → H) :
    IsFSSMSeq T f g η x df dh =
      ((∀ n, 0 < η n) ∧ 0 < g (x 0) ∧ (∀ n, df n ∈ hilbertSubdiff f (x n)) ∧
        (∀ n, dh n ∈ hilbertSubdiff (-g) (x n)) ∧
        ∀ n, x (n + 1) = T (fssmAux f g (η n) (x n) (df n) (dh n))) := rfl

section FSSMProj
variable {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
@[simp, grind =] theorem isFSSMSeq_iff :
    IsFSSMSeq T f g η x df dh ↔
      (∀ n, 0 < η n) ∧ 0 < g (x 0) ∧ (∀ n, df n ∈ hilbertSubdiff f (x n)) ∧
        (∀ n, dh n ∈ hilbertSubdiff (-g) (x n)) ∧
        ∀ n, x (n + 1) = T (fssmAux f g (η n) (x n) (df n) (dh n)) := Iff.rfl

theorem IsFSSMSeq.eta_pos (h : IsFSSMSeq T f g η x df dh) (n : ℕ) : 0 < η n := h.1 n
theorem IsFSSMSeq.g_init_pos (h : IsFSSMSeq T f g η x df dh) : 0 < g (x 0) := h.2.1
theorem IsFSSMSeq.df_mem (h : IsFSSMSeq T f g η x df dh) (n : ℕ) :
    df n ∈ hilbertSubdiff f (x n) := h.2.2.1 n
theorem IsFSSMSeq.dh_mem (h : IsFSSMSeq T f g η x df dh) (n : ℕ) :
    dh n ∈ hilbertSubdiff (-g) (x n) := h.2.2.2.1 n
theorem IsFSSMSeq.step (h : IsFSSMSeq T f g η x df dh) (n : ℕ) :
    x (n + 1) = T (fssmAux f g (η n) (x n) (df n) (dh n)) := h.2.2.2.2 n

/-- Every successor iterate $x_{n+1}$ of an FSSM trajectory lies in $\mathrm{im}(T)$. -/
theorem IsFSSMSeq.mem_range_succ (h : IsFSSMSeq T f g η x df dh) (n : ℕ) :
    x (n + 1) ∈ Set.range T :=
  ⟨fssmAux f g (η n) (x n) (df n) (dh n), (h.step n).symm⟩

/-- When $x_0 \in \mathrm{im}(T)$, every iterate $x_n$ of an FSSM trajectory lies in
$\mathrm{im}(T)$. -/
theorem IsFSSMSeq.mem_range (h : IsFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T) (n : ℕ) :
    x n ∈ Set.range T := by
  cases n with
  | zero => exact hx₀
  | succ k => exact h.mem_range_succ k

/-- Whenever $g > 0$ on $\mathrm{im}(T)$, every iterate $x_n$ of an FSSM trajectory satisfies
$g(x_n) > 0$. -/
theorem IsFSSMSeq.g_pos (h : IsFSSMSeq T f g η x df dh) (hg_pos : ∀ y ∈ Set.range T, 0 < g y)
    (n : ℕ) : 0 < g (x n) := by
  cases n with
  | zero => exact h.g_init_pos
  | succ k => exact hg_pos (x (k + 1)) (h.mem_range_succ k)

/-- Whenever $g > 0$ on $\mathrm{im}(T)$, every iterate $x_n$ of an FSSM trajectory satisfies
$g(x_n) \ne 0$. -/
theorem IsFSSMSeq.g_ne_zero (h : IsFSSMSeq T f g η x df dh) (hg_pos : ∀ y ∈ Set.range T, 0 < g y)
    (n : ℕ) : g (x n) ≠ 0 := (h.g_pos hg_pos n).ne'

/-- Shifting an FSSM trajectory forward by one index preserves `IsFSSMSeq` and places the new
initial iterate $x_1$ inside $\mathrm{im}(T)$ whenever $g > 0$ on $\mathrm{im}(T)$. -/
theorem IsFSSMSeq.shift_one (h : IsFSSMSeq T f g η x df dh)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) :
    IsFSSMSeq T f g (fun n ↦ η (n + 1)) (fun n ↦ x (n + 1))
      (fun n ↦ df (n + 1)) (fun n ↦ dh (n + 1)) ∧
      (fun n ↦ x (n + 1)) 0 ∈ Set.range T :=
  ⟨isFSSMSeq_iff.mpr ⟨fun n ↦ h.eta_pos (n + 1), h.g_pos hg_pos 1,
    fun n ↦ h.df_mem (n + 1), fun n ↦ h.dh_mem (n + 1), fun n ↦ h.step (n + 1)⟩,
    h.mem_range_succ 0⟩

end FSSMProj

/-- Existence of a complete FSSM trajectory starting from any initial point $x_0$ with $g(x_0) > 0$
on a finite-dimensional real inner product space, for globally convex $f$, globally concave $g$, and
positive step sizes $\eta_n > 0$. -/
theorem exists_isFSSMSeq [FiniteDimensional ℝ H] (T : H → H) {f g : H → ℝ} {η : ℕ → ℝ} {x₀ : H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hη : ∀ n, 0 < η n) (hg₀ : 0 < g x₀) :
    ∃ x df dh : ℕ → H, x 0 = x₀ ∧ IsFSSMSeq T f g η x df dh := by
  let selF : H → H := fun y ↦ (ConvexOn.nonempty_hilbertSubdiff hf y).choose
  let selH : H → H := fun y ↦ (ConvexOn.nonempty_hilbertSubdiff hg.neg y).choose
  let x : ℕ → H := fun n ↦
    Nat.rec x₀ (fun k prev ↦ T (fssmAux f g (η k) prev (selF prev) (selH prev))) n
  exact ⟨x, fun n ↦ selF (x n), fun n ↦ selH (x n), rfl, hη, hg₀,
    fun n ↦ (ConvexOn.nonempty_hilbertSubdiff hf (x n)).choose_spec,
    fun n ↦ (ConvexOn.nonempty_hilbertSubdiff hg.neg (x n)).choose_spec, fun _ ↦ rfl⟩

end FSSMSeq

/-! ### 2. Adaptive Fixed-Point Subgradient Splitting Method (AFSSM) -/

section AFSSMAux
variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Normalization denominator $\max(1, \|df + (f(x)/g(x)) \cdot dh\|)$ bounding the combined
subgradient direction in the Adaptive Fixed-Point Subgradient Splitting Method (AFSSM). -/
noncomputable def afssmStepScale (f g : H → ℝ) (x df dh : H) : ℝ :=
  max 1 ‖df + fractionalRatio f g x • dh‖
theorem afssmStepScale_def (f g : H → ℝ) (x df dh : H) :
    afssmStepScale f g x df dh = max 1 ‖df + fractionalRatio f g x • dh‖ := rfl

/-- Lower bound $1 \le \mathrm{afssmStepScale}(f, g, x, df, dh)$. -/
theorem one_le_afssmStepScale (f g : H → ℝ) (x df dh : H) :
    1 ≤ afssmStepScale f g x df dh := le_max_left _ _
/-- Strict positivity $0 < \mathrm{afssmStepScale}(f, g, x, df, dh)$. -/
theorem afssmStepScale_pos (f g : H → ℝ) (x df dh : H) :
    0 < afssmStepScale f g x df dh := zero_lt_one.trans_le (one_le_afssmStepScale f g x df dh)
/-- Upper bound $\|df + (f(x)/g(x)) \cdot dh\| \le \mathrm{afssmStepScale}(f, g, x, df, dh)$. -/
theorem norm_le_afssmStepScale (f g : H → ℝ) (x df dh : H) :
    ‖df + fractionalRatio f g x • dh‖ ≤ afssmStepScale f g x df dh := le_max_right _ _

/-- Auxiliary AFSSM step
$u = x - (\eta / \max(1, \|df + \theta \cdot dh\|)) \cdot (df + \theta \cdot dh)$ prior to applying
the fixed-point operator $T$. -/
noncomputable def afssmAux (f g : H → ℝ) (η : ℝ) (x df dh : H) : H :=
  x - (η / afssmStepScale f g x df dh) • (df + fractionalRatio f g x • dh)
theorem afssmAux_def (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    afssmAux f g η x df dh =
      x - (η / afssmStepScale f g x df dh) • (df + fractionalRatio f g x • dh) := rfl
@[simp, grind =] theorem afssmAux_sub_self (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    afssmAux f g η x df dh - x =
      -((η / afssmStepScale f g x df dh) • (df + fractionalRatio f g x • dh)) := by
  rw [afssmAux_def, sub_sub_cancel_left]
@[simp, grind =] theorem self_sub_afssmAux (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    x - afssmAux f g η x df dh =
      (η / afssmStepScale f g x df dh) • (df + fractionalRatio f g x • dh) := by
  rw [afssmAux_def, sub_sub_cancel]

/-- Norm bound $\|\mathrm{afssmAux}(f, g, \eta, x, df, dh) - x\| \le |\eta|$ for arbitrary
$\eta \in \mathbb{R}$. -/
theorem norm_afssmAux_sub_le_abs (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    ‖afssmAux f g η x df dh - x‖ ≤ |η| := by
  have hpos : 0 < afssmStepScale f g x df dh := afssmStepScale_pos f g x df dh
  rw [afssmAux_sub_self, norm_neg, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hpos, div_mul_eq_mul_div, div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (norm_le_afssmStepScale f g x df dh) (abs_nonneg η)
/-- Norm bound $\|\mathrm{afssmAux}(f, g, \eta, x, df, dh) - x\| \le \eta$ for $\eta \ge 0$. -/
theorem norm_afssmAux_sub_le (f g : H → ℝ) {η : ℝ} (hη : 0 ≤ η) (x df dh : H) :
    ‖afssmAux f g η x df dh - x‖ ≤ η :=
  (norm_afssmAux_sub_le_abs f g η x df dh).trans_eq (abs_of_nonneg hη)
/-- Squared-norm bound $\|x - \mathrm{afssmAux}(f, g, \eta, x, df, dh)\|^2 \le \eta^2$. -/
theorem norm_sub_afssmAux_sq_le (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    ‖x - afssmAux f g η x df dh‖ ^ 2 ≤ η ^ 2 := by
  rw [norm_sub_rev, ← sq_abs η]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_afssmAux_sub_le_abs f g η x df dh) 2
/-- Symmetric squared-norm bound $\|\mathrm{afssmAux}(f, g, \eta, x, df, dh) - x\|^2 \le \eta^2$. -/
theorem norm_afssmAux_sub_sq_le (f g : H → ℝ) (η : ℝ) (x df dh : H) :
    ‖afssmAux f g η x df dh - x‖ ^ 2 ≤ η ^ 2 := by
  rw [norm_sub_rev]; exact norm_sub_afssmAux_sq_le f g η x df dh
end AFSSMAux

section AFSSMSeq
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory predicate for the Adaptive Fixed-Point Subgradient Splitting Method (AFSSM):
positive step sizes $\eta_n > 0$, initial denominator positivity $g(x_0) > 0$, subgradient
selections $df_n \in \partial f(x_n)$ and $dh_n \in \partial(-g)(x_n)$, and normalized update
$x_{n+1} = T(\mathrm{afssmAux}(f, g, \eta_n, x_n, df_n, dh_n))$. -/
def IsAFSSMSeq (T : H → H) (f g : H → ℝ) (η : ℕ → ℝ) (x df dh : ℕ → H) : Prop :=
  (∀ n, 0 < η n) ∧ 0 < g (x 0) ∧ (∀ n, df n ∈ hilbertSubdiff f (x n)) ∧
    (∀ n, dh n ∈ hilbertSubdiff (-g) (x n)) ∧
    ∀ n, x (n + 1) = T (afssmAux f g (η n) (x n) (df n) (dh n))
theorem isAFSSMSeq_def (T : H → H) (f g : H → ℝ) (η : ℕ → ℝ) (x df dh : ℕ → H) :
    IsAFSSMSeq T f g η x df dh =
      ((∀ n, 0 < η n) ∧ 0 < g (x 0) ∧ (∀ n, df n ∈ hilbertSubdiff f (x n)) ∧
        (∀ n, dh n ∈ hilbertSubdiff (-g) (x n)) ∧
        ∀ n, x (n + 1) = T (afssmAux f g (η n) (x n) (df n) (dh n))) := rfl

section AFSSMProj
variable {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
@[simp, grind =] theorem isAFSSMSeq_iff :
    IsAFSSMSeq T f g η x df dh ↔
      (∀ n, 0 < η n) ∧ 0 < g (x 0) ∧ (∀ n, df n ∈ hilbertSubdiff f (x n)) ∧
        (∀ n, dh n ∈ hilbertSubdiff (-g) (x n)) ∧
        ∀ n, x (n + 1) = T (afssmAux f g (η n) (x n) (df n) (dh n)) := Iff.rfl

theorem IsAFSSMSeq.eta_pos (h : IsAFSSMSeq T f g η x df dh) (n : ℕ) : 0 < η n := h.1 n
theorem IsAFSSMSeq.g_init_pos (h : IsAFSSMSeq T f g η x df dh) : 0 < g (x 0) := h.2.1
theorem IsAFSSMSeq.df_mem (h : IsAFSSMSeq T f g η x df dh) (n : ℕ) :
    df n ∈ hilbertSubdiff f (x n) := h.2.2.1 n
theorem IsAFSSMSeq.dh_mem (h : IsAFSSMSeq T f g η x df dh) (n : ℕ) :
    dh n ∈ hilbertSubdiff (-g) (x n) := h.2.2.2.1 n
theorem IsAFSSMSeq.step (h : IsAFSSMSeq T f g η x df dh) (n : ℕ) :
    x (n + 1) = T (afssmAux f g (η n) (x n) (df n) (dh n)) := h.2.2.2.2 n

/-- Every successor iterate $x_{n+1}$ of an AFSSM trajectory lies in $\mathrm{im}(T)$. -/
theorem IsAFSSMSeq.mem_range_succ (h : IsAFSSMSeq T f g η x df dh) (n : ℕ) :
    x (n + 1) ∈ Set.range T :=
  ⟨afssmAux f g (η n) (x n) (df n) (dh n), (h.step n).symm⟩

/-- When $x_0 \in \mathrm{im}(T)$, every iterate $x_n$ of an AFSSM trajectory lies in
$\mathrm{im}(T)$. -/
theorem IsAFSSMSeq.mem_range (h : IsAFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T) (n : ℕ) :
    x n ∈ Set.range T := by
  cases n with
  | zero => exact hx₀
  | succ k => exact h.mem_range_succ k

/-- Whenever $g > 0$ on $\mathrm{im}(T)$, every iterate $x_n$ of an AFSSM trajectory satisfies
$g(x_n) > 0$. -/
theorem IsAFSSMSeq.g_pos (h : IsAFSSMSeq T f g η x df dh) (hg_pos : ∀ y ∈ Set.range T, 0 < g y)
    (n : ℕ) : 0 < g (x n) := by
  cases n with
  | zero => exact h.g_init_pos
  | succ k => exact hg_pos (x (k + 1)) (h.mem_range_succ k)

/-- Whenever $g > 0$ on $\mathrm{im}(T)$, every iterate $x_n$ of an AFSSM trajectory satisfies
$g(x_n) \ne 0$. -/
theorem IsAFSSMSeq.g_ne_zero (h : IsAFSSMSeq T f g η x df dh) (hg_pos : ∀ y ∈ Set.range T, 0 < g y)
    (n : ℕ) : g (x n) ≠ 0 := (h.g_pos hg_pos n).ne'

/-- Shifting an AFSSM trajectory forward by one index preserves `IsAFSSMSeq` and places the new
initial iterate $x_1$ inside $\mathrm{im}(T)$ whenever $g > 0$ on $\mathrm{im}(T)$. -/
theorem IsAFSSMSeq.shift_one (h : IsAFSSMSeq T f g η x df dh)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) :
    IsAFSSMSeq T f g (fun n ↦ η (n + 1)) (fun n ↦ x (n + 1))
      (fun n ↦ df (n + 1)) (fun n ↦ dh (n + 1)) ∧
      (fun n ↦ x (n + 1)) 0 ∈ Set.range T :=
  ⟨isAFSSMSeq_iff.mpr ⟨fun n ↦ h.eta_pos (n + 1), h.g_pos hg_pos 1,
    fun n ↦ h.df_mem (n + 1), fun n ↦ h.dh_mem (n + 1), fun n ↦ h.step (n + 1)⟩,
    h.mem_range_succ 0⟩

end AFSSMProj

/-- Existence of a complete AFSSM trajectory starting from any initial point $x_0$ with $g(x_0) > 0$
on a finite-dimensional real inner product space, for globally convex $f$, globally concave $g$, and
positive step sizes $\eta_n > 0$. -/
theorem exists_isAFSSMSeq [FiniteDimensional ℝ H] (T : H → H) {f g : H → ℝ} {η : ℕ → ℝ} {x₀ : H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hη : ∀ n, 0 < η n) (hg₀ : 0 < g x₀) :
    ∃ x df dh : ℕ → H, x 0 = x₀ ∧ IsAFSSMSeq T f g η x df dh := by
  let selF : H → H := fun y ↦ (ConvexOn.nonempty_hilbertSubdiff hf y).choose
  let selH : H → H := fun y ↦ (ConvexOn.nonempty_hilbertSubdiff hg.neg y).choose
  let x : ℕ → H := fun n ↦
    Nat.rec x₀ (fun k prev ↦ T (afssmAux f g (η k) prev (selF prev) (selH prev))) n
  exact ⟨x, fun n ↦ selF (x n), fun n ↦ selH (x n), rfl, hη, hg₀,
    fun n ↦ (ConvexOn.nonempty_hilbertSubdiff hf (x n)).choose_spec,
    fun n ↦ (ConvexOn.nonempty_hilbertSubdiff hg.neg (x n)).choose_spec, fun _ ↦ rfl⟩

end AFSSMSeq

/-! ### 3. Incremental Fixed-Point Subgradient Splitting Method (IFSSM) -/

section IFSSMAux
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Auxiliary inner-loop IFSSM step
$v = x_{\mathrm{prev}} - \eta \cdot df_i - (\eta \cdot f_i(x_n)/g_i(x_n)) \cdot dh_i$. -/
noncomputable def ifssmAux (fi gi : H → ℝ) (η : ℝ) (xn xPrev dfi dhi : H) : H :=
  xPrev - η • dfi - (η * fractionalRatio fi gi xn) • dhi
theorem ifssmAux_def (fi gi : H → ℝ) (η : ℝ) (xn xPrev dfi dhi : H) :
    ifssmAux fi gi η xn xPrev dfi dhi =
      xPrev - η • dfi - (η * fractionalRatio fi gi xn) • dhi := rfl

/-- Factored scalar-multiple form
$x_{\mathrm{prev}} - \eta \cdot (df_i + (f_i(x_n)/g_i(x_n)) \cdot dh_i)$ of `ifssmAux`. -/
theorem ifssmAux_eq_sub_smul (fi gi : H → ℝ) (η : ℝ) (xn xPrev dfi dhi : H) :
    ifssmAux fi gi η xn xPrev dfi dhi =
      xPrev - η • (dfi + fractionalRatio fi gi xn • dhi) := by
  rw [ifssmAux_def, smul_add, smul_smul, sub_add_eq_sub_sub]
@[simp, grind =] theorem ifssmAux_sub_xPrev (fi gi : H → ℝ) (η : ℝ) (xn xPrev dfi dhi : H) :
    ifssmAux fi gi η xn xPrev dfi dhi - xPrev =
      -(η • (dfi + fractionalRatio fi gi xn • dhi)) := by
  rw [ifssmAux_eq_sub_smul, sub_sub_cancel_left]
@[simp, grind =] theorem xPrev_sub_ifssmAux (fi gi : H → ℝ) (η : ℝ) (xn xPrev dfi dhi : H) :
    xPrev - ifssmAux fi gi η xn xPrev dfi dhi =
      η • (dfi + fractionalRatio fi gi xn • dhi) := by
  rw [ifssmAux_eq_sub_smul, sub_sub_cancel]
end IFSSMAux

section IFSSMAuxNorm
variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Norm of the IFSSM inner displacement
$x_{\mathrm{prev}} - v = \eta \cdot (df_i + (f_i(x_n)/g_i(x_n)) \cdot dh_i)$ for $\eta \ge 0$. -/
theorem norm_xPrev_sub_ifssmAux (fi gi : H → ℝ) {η : ℝ} (hη : 0 ≤ η) (xn xPrev dfi dhi : H) :
    ‖xPrev - ifssmAux fi gi η xn xPrev dfi dhi‖ = η * ‖dfi + fractionalRatio fi gi xn • dhi‖ := by
  rw [xPrev_sub_ifssmAux, norm_smul, Real.norm_of_nonneg hη]

end IFSSMAuxNorm

section IFSSMSeq
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- Trajectory predicate for the Incremental Fixed-Point Subgradient Splitting Method (IFSSM):
positive step sizes $\eta_n > 0$, initial denominator positivity $g_i(x_0) > 0$ for all $i$, inner
initialization $x_{n,0} = x_n$, subgradient selections $df_{i,n} \in \partial f_i(x_{n,i})$ and
$dh_{i,n} \in \partial(-g_i)(x_{n,i})$, inner operator sweeps
$x_{n,i+1} = T_i(\mathrm{ifssmAux}(f_i, g_i, \eta_n, x_n, x_{n,i}, df_{i,n}, dh_{i,n}))$, and outer
update $x_{n+1} = x_{n,m}$. -/
def IsIFSSMSeq (T : Fin m → H → H) (f g : Fin m → H → ℝ) (η : ℕ → ℝ) (x : ℕ → H)
    (xInner : ℕ → Fin (m + 1) → H) (df dh : Fin m → ℕ → H) : Prop :=
  (∀ n, 0 < η n) ∧ (∀ i : Fin m, 0 < g i (x 0)) ∧ (∀ n, xInner n 0 = x n) ∧
    (∀ i : Fin m, ∀ n, df i n ∈ hilbertSubdiff (f i) (xInner n i.castSucc)) ∧
    (∀ i : Fin m, ∀ n, dh i n ∈ hilbertSubdiff (-g i) (xInner n i.castSucc)) ∧
    (∀ i : Fin m, ∀ n,
      xInner n i.succ =
        T i (ifssmAux (f i) (g i) (η n) (x n) (xInner n i.castSucc) (df i n) (dh i n))) ∧
    ∀ n, x (n + 1) = xInner n (Fin.last m)
theorem isIFSSMSeq_def (T : Fin m → H → H) (f g : Fin m → H → ℝ) (η : ℕ → ℝ) (x : ℕ → H)
    (xInner : ℕ → Fin (m + 1) → H) (df dh : Fin m → ℕ → H) :
    IsIFSSMSeq T f g η x xInner df dh =
      ((∀ n, 0 < η n) ∧ (∀ i : Fin m, 0 < g i (x 0)) ∧ (∀ n, xInner n 0 = x n) ∧
        (∀ i : Fin m, ∀ n, df i n ∈ hilbertSubdiff (f i) (xInner n i.castSucc)) ∧
        (∀ i : Fin m, ∀ n, dh i n ∈ hilbertSubdiff (-g i) (xInner n i.castSucc)) ∧
        (∀ i : Fin m, ∀ n,
          xInner n i.succ =
            T i (ifssmAux (f i) (g i) (η n) (x n) (xInner n i.castSucc) (df i n) (dh i n))) ∧
        ∀ n, x (n + 1) = xInner n (Fin.last m)) := rfl

section IFSSMProj
variable {T : Fin m → H → H} {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H}
  {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H}
@[simp, grind =] theorem isIFSSMSeq_iff :
    IsIFSSMSeq T f g η x xInner df dh ↔
      (∀ n, 0 < η n) ∧ (∀ i : Fin m, 0 < g i (x 0)) ∧ (∀ n, xInner n 0 = x n) ∧
        (∀ i : Fin m, ∀ n, df i n ∈ hilbertSubdiff (f i) (xInner n i.castSucc)) ∧
        (∀ i : Fin m, ∀ n, dh i n ∈ hilbertSubdiff (-g i) (xInner n i.castSucc)) ∧
        (∀ i : Fin m, ∀ n,
          xInner n i.succ =
            T i (ifssmAux (f i) (g i) (η n) (x n) (xInner n i.castSucc) (df i n) (dh i n))) ∧
        ∀ n, x (n + 1) = xInner n (Fin.last m) := Iff.rfl

theorem IsIFSSMSeq.eta_pos (h : IsIFSSMSeq T f g η x xInner df dh) (n : ℕ) : 0 < η n := h.1 n
theorem IsIFSSMSeq.g_init_pos (h : IsIFSSMSeq T f g η x xInner df dh) (i : Fin m) :
    0 < g i (x 0) := h.2.1 i
theorem IsIFSSMSeq.xInner_zero (h : IsIFSSMSeq T f g η x xInner df dh) (n : ℕ) :
    xInner n 0 = x n := h.2.2.1 n
theorem IsIFSSMSeq.df_mem (h : IsIFSSMSeq T f g η x xInner df dh) (i : Fin m) (n : ℕ) :
    df i n ∈ hilbertSubdiff (f i) (xInner n i.castSucc) := h.2.2.2.1 i n
theorem IsIFSSMSeq.dh_mem (h : IsIFSSMSeq T f g η x xInner df dh) (i : Fin m) (n : ℕ) :
    dh i n ∈ hilbertSubdiff (-g i) (xInner n i.castSucc) := h.2.2.2.2.1 i n
theorem IsIFSSMSeq.inner_step (h : IsIFSSMSeq T f g η x xInner df dh) (i : Fin m) (n : ℕ) :
    xInner n i.succ =
      T i (ifssmAux (f i) (g i) (η n) (x n) (xInner n i.castSucc) (df i n) (dh i n)) :=
  h.2.2.2.2.2.1 i n
theorem IsIFSSMSeq.outer_step (h : IsIFSSMSeq T f g η x xInner df dh) (n : ℕ) :
    x (n + 1) = xInner n (Fin.last m) := h.2.2.2.2.2.2 n

/-- Every inner successor iterate $x_{n,i+1}$ lies in $\mathrm{im}(T_i)$. -/
theorem IsIFSSMSeq.xInner_succ_mem_range (h : IsIFSSMSeq T f g η x xInner df dh) (i : Fin m)
    (n : ℕ) : xInner n i.succ ∈ Set.range (T i) :=
  ⟨ifssmAux (f i) (g i) (η n) (x n) (xInner n i.castSucc) (df i n) (dh i n),
    (h.inner_step i n).symm⟩

/-- When $m > 0$, every outer successor iterate $x_{n+1}$ lies in the range of $T_{m-1}$. -/
theorem IsIFSSMSeq.mem_range_succ (h : IsIFSSMSeq T f g η x xInner df dh) (hm : 0 < m) (n : ℕ) :
    x (n + 1) ∈ Set.range (T ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hlast : iLast.succ = Fin.last m := Fin.ext (Nat.sub_add_cancel hm)
  rw [h.outer_step n, ← hlast]
  exact h.xInner_succ_mem_range iLast n

/-- When $m > 0$, every outer successor iterate $x_{n+1}$ belongs to
$\bigcup_{i \in \mathrm{Fin}\, m} \mathrm{im}(T_i)$. -/
theorem IsIFSSMSeq.mem_iUnion_range_succ (h : IsIFSSMSeq T f g η x xInner df dh) (hm : 0 < m)
    (n : ℕ) : x (n + 1) ∈ ⋃ i : Fin m, Set.range (T i) :=
  Set.mem_iUnion.mpr ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, h.mem_range_succ hm n⟩

/-- When $m > 0$ and $x_0 \in \bigcup_{i \in \mathrm{Fin}\, m} \mathrm{im}(T_i)$, every outer
iterate $x_n$ belongs to $\bigcup_{i \in \mathrm{Fin}\, m} \mathrm{im}(T_i)$. -/
theorem IsIFSSMSeq.mem_iUnion_range (h : IsIFSSMSeq T f g η x xInner df dh) (hm : 0 < m)
    (hx₀ : x 0 ∈ ⋃ i : Fin m, Set.range (T i)) (n : ℕ) :
    x n ∈ ⋃ i : Fin m, Set.range (T i) := by
  cases n with
  | zero => exact hx₀
  | succ k => exact h.mem_iUnion_range_succ hm k

/-- When $m > 0$ and $g_i > 0$ on $\bigcup_j \mathrm{im}(T_j)$, every outer iterate $x_n$ satisfies
$g_i(x_n) > 0$. -/
theorem IsIFSSMSeq.g_pos (h : IsIFSSMSeq T f g η x xInner df dh) (hm : 0 < m)
    (hg_pos : ∀ i : Fin m, ∀ y ∈ ⋃ j : Fin m, Set.range (T j), 0 < g i y)
    (i : Fin m) (n : ℕ) : 0 < g i (x n) := by
  cases n with
  | zero => exact h.g_init_pos i
  | succ k => exact hg_pos i (x (k + 1)) (h.mem_iUnion_range_succ hm k)

/-- When $m > 0$ and $g_i > 0$ on $\bigcup_j \mathrm{im}(T_j)$, every outer iterate $x_n$ satisfies
$g_i(x_n) \ne 0$. -/
theorem IsIFSSMSeq.g_ne_zero (h : IsIFSSMSeq T f g η x xInner df dh) (hm : 0 < m)
    (hg_pos : ∀ i : Fin m, ∀ y ∈ ⋃ j : Fin m, Set.range (T j), 0 < g i y)
    (i : Fin m) (n : ℕ) : g i (x n) ≠ 0 :=
  (h.g_pos hm hg_pos i n).ne'

/-- Shifting an IFSSM trajectory forward by one index when $m > 0$ preserves `IsIFSSMSeq` and
places the new initial iterate $x_1$ inside $\bigcup_{i \in \mathrm{Fin}\, m} \mathrm{im}(T_i)$
whenever $g_i > 0$ on $\bigcup_{j \in \mathrm{Fin}\, m} \mathrm{im}(T_j)$. -/
theorem IsIFSSMSeq.shift_one (h : IsIFSSMSeq T f g η x xInner df dh) (hm : 0 < m)
    (hg_pos : ∀ i : Fin m, ∀ w ∈ ⋃ j : Fin m, Set.range (T j), 0 < g i w) :
    IsIFSSMSeq T f g (fun n ↦ η (n + 1)) (fun n ↦ x (n + 1))
      (fun n j ↦ xInner (n + 1) j) (fun i n ↦ df i (n + 1)) (fun i n ↦ dh i (n + 1)) ∧
      (fun n ↦ x (n + 1)) 0 ∈ ⋃ i : Fin m, Set.range (T i) :=
  ⟨isIFSSMSeq_iff.mpr ⟨fun n ↦ h.eta_pos (n + 1), fun i ↦ h.g_pos hm hg_pos i 1,
    fun n ↦ h.xInner_zero (n + 1), fun i n ↦ h.df_mem i (n + 1),
    fun i n ↦ h.dh_mem i (n + 1), fun i n ↦ h.inner_step i (n + 1),
    fun n ↦ h.outer_step (n + 1)⟩,
    h.mem_iUnion_range_succ hm 0⟩

end IFSSMProj

/-- Existence of a complete IFSSM trajectory starting from any initial point $x_0$ with
$g_i(x_0) > 0$ for all $i \in \mathrm{Fin}\, m$ on a finite-dimensional real inner product space,
for globally convex $f_i$, globally concave $g_i$, and positive step sizes $\eta_n > 0$. -/
theorem exists_isIFSSMSeq [FiniteDimensional ℝ H] (T : Fin m → H → H) {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x₀ : H}
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i : Fin m, ConcaveOn ℝ Set.univ (g i))
    (hη : ∀ n, 0 < η n) (hg₀ : ∀ i : Fin m, 0 < g i x₀) :
    ∃ (x : ℕ → H) (xInner : ℕ → Fin (m + 1) → H) (df dh : Fin m → ℕ → H),
      x 0 = x₀ ∧ IsIFSSMSeq T f g η x xInner df dh := by
  let selF : Fin m → H → H := fun i y ↦ (ConvexOn.nonempty_hilbertSubdiff (hf i) y).choose
  let selH : Fin m → H → H := fun i y ↦ (ConvexOn.nonempty_hilbertSubdiff (hg i).neg y).choose
  let sweep : ℝ → H → Fin (m + 1) → H := fun ηn xn ↦
    Fin.induction xn (fun i prev ↦
      T i (ifssmAux (f i) (g i) ηn xn prev (selF i prev) (selH i prev)))
  let x : ℕ → H := fun n ↦ Nat.rec x₀ (fun k prev ↦ sweep (η k) prev (Fin.last m)) n
  let xInner : ℕ → Fin (m + 1) → H := fun n j ↦ sweep (η n) (x n) j
  exact ⟨x, xInner, fun i n ↦ selF i (xInner n i.castSucc),
    fun i n ↦ selH i (xInner n i.castSucc), rfl, hη, hg₀,
    fun _ ↦ Fin.induction_zero _ _,
    fun i n ↦ (ConvexOn.nonempty_hilbertSubdiff (hf i) (xInner n i.castSucc)).choose_spec,
    fun i n ↦ (ConvexOn.nonempty_hilbertSubdiff (hg i).neg (xInner n i.castSucc)).choose_spec,
    fun i _ ↦ Fin.induction_succ _ _ i, fun _ ↦ rfl⟩

end IFSSMSeq

end Papers.arxiv_2509_01151
