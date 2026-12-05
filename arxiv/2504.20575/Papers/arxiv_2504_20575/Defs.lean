module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natthaya Boonyam, Parin Chaipunya, Poom Kumam, "Variational principles using a non-symmetric
non-triangular distance", arXiv:2504.20575 (v1), https://arxiv.org/abs/2504.20575v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_20575/README.md. -/

public import PaperLib.Analysis.NormedSpace.BregmanDistance
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.WithTop

/-!
# Synthetic Non-Symmetric Non-Triangular Distance Spaces and Cantor's Intersection Lemma

Foundational definitions, extended-real series and semicontinuity APIs, sequential closedness of
sublevel sets, the generalized Cantor intersection theorem, additive symmetrization, and the
quartic Bregman divergence benchmark on $\mathbb{R}$ for *Variational principles using a
non-symmetric non-triangular distance* (`arXiv:2504.20575v1`, Section 2 and concluding remarks).

## Main declarations

- `Papers.arxiv_2504_20575.toEReal`, `Papers.arxiv_2504_20575.bddBelow_range_withTop_iff`,
  `Papers.arxiv_2504_20575.exists_mem_le_csInf_add_pos`,
  `Papers.arxiv_2504_20575.hasSum_coe_withTop_of_nonneg`,
  `Papers.arxiv_2504_20575.tsum_coe_withTop_eq_of_nonneg`,
  `Papers.arxiv_2504_20575.tendsto_sum_range_coe_withTop_of_nonneg`,
  `Papers.arxiv_2504_20575.sum_range_le_tsum_coe_withTop_of_nonneg`: order-topological embedding
  of `WithTop ℝ` ($\mathbb{R} \cup \{+\infty\}$) into `EReal` and junk-free evaluation of
  nonnegative infinite series in `WithTop ℝ`.
- `Papers.arxiv_2504_20575.IsDistanceFunction`, `Papers.arxiv_2504_20575.RightConvergesTo`,
  `Papers.arxiv_2504_20575.LeftConvergesTo`, `Papers.arxiv_2504_20575.IsRightCauchySeq`,
  `Papers.arxiv_2504_20575.IsLeftCauchySeq`, `Papers.arxiv_2504_20575.IsRightHausdorff`,
  `Papers.arxiv_2504_20575.IsLeftHausdorff`, `Papers.arxiv_2504_20575.IsRightComplete`,
  `Papers.arxiv_2504_20575.IsLeftComplete`: point-separating nonnegative distance functions and
  synthetic directional convergence, Cauchy sequences, Hausdorffness, and completeness.
- `Papers.arxiv_2504_20575.IsRightSeqContinuousAt`,
  `Papers.arxiv_2504_20575.IsLeftSeqContinuousAt`,
  `Papers.arxiv_2504_20575.IsRightSeqContinuous`, `Papers.arxiv_2504_20575.IsLeftSeqContinuous`,
  `Papers.arxiv_2504_20575.IsRightSeqLSCAt`, `Papers.arxiv_2504_20575.IsLeftSeqLSCAt`,
  `Papers.arxiv_2504_20575.IsRightSeqLSC`, `Papers.arxiv_2504_20575.IsLeftSeqLSC`,
  `Papers.arxiv_2504_20575.IsRightSeqUSCAt`, `Papers.arxiv_2504_20575.IsLeftSeqUSCAt`,
  `Papers.arxiv_2504_20575.IsRightSeqUSC`, `Papers.arxiv_2504_20575.IsLeftSeqUSC`,
  `Papers.arxiv_2504_20575.IsSeparatelyRightSeqLSC`,
  `Papers.arxiv_2504_20575.IsSeparatelyRightSeqContinuous`,
  `Papers.arxiv_2504_20575.IsJointlyRightSeqContinuous`: sequential directional continuity and
  semicontinuity of extended-real functions and distance kernels.
- `Papers.arxiv_2504_20575.IsRightSeqClosed`, `Papers.arxiv_2504_20575.IsRightSeqCompact`,
  `Papers.arxiv_2504_20575.charIndicator`, `Papers.arxiv_2504_20575.sublevelSet`,
  `Papers.arxiv_2504_20575.isRightSeqClosed_sublevelSet`, `Papers.arxiv_2504_20575.rightBall`,
  `Papers.arxiv_2504_20575.cantor_intersection`: sequential closedness, sequential compactness,
  characteristic indicators, closedness of sublevel sets, right $d$-balls, and the generalized
  Cantor intersection lemma.
- `Papers.arxiv_2504_20575.symmetrizeDist`,
  `Papers.arxiv_2504_20575.rightConvergesTo_symmetrizeDist_iff`,
  `Papers.arxiv_2504_20575.realQuarticBregman`, `Papers.arxiv_2504_20575.restrictDist`: additive
  symmetrization $\tilde{d}(x, y) = d(x, y) + d(y, x)$, the non-symmetric non-triangular quartic
  Bregman divergence on $\mathbb{R}$, and subspace restrictions.

## Source correspondence

Read against `main.tex` (`arXiv:2504.20575v1`):

- Section 2, Definition 2.1 (`main.tex` lines 304–307):
  `Papers.arxiv_2504_20575.IsDistanceFunction`.
- Section 2, Definition 2.2 (`main.tex` lines 314–327):
  `Papers.arxiv_2504_20575.RightConvergesTo`, `Papers.arxiv_2504_20575.LeftConvergesTo`,
  `Papers.arxiv_2504_20575.IsRightCauchySeq`, `Papers.arxiv_2504_20575.IsLeftCauchySeq`.
- Section 2, Definition 2.3 (`main.tex` lines 329–337):
  `Papers.arxiv_2504_20575.IsRightHausdorff`, `Papers.arxiv_2504_20575.IsLeftHausdorff`,
  `Papers.arxiv_2504_20575.IsRightComplete`, `Papers.arxiv_2504_20575.IsLeftComplete`.
- Section 2, Definition 2.4 & remarks (`main.tex` lines 340–364):
  `Papers.arxiv_2504_20575.IsRightSeqContinuousAt`,
  `Papers.arxiv_2504_20575.IsLeftSeqContinuousAt`,
  `Papers.arxiv_2504_20575.IsRightSeqLSCAt`, `Papers.arxiv_2504_20575.IsLeftSeqLSCAt`,
  `Papers.arxiv_2504_20575.IsRightSeqUSCAt`, `Papers.arxiv_2504_20575.IsLeftSeqUSCAt`,
  `Papers.arxiv_2504_20575.IsRightSeqContinuousAt.isRightSeqLSCAt`,
  `Papers.arxiv_2504_20575.isRightSeqContinuousAt_dist_self`,
  `Papers.arxiv_2504_20575.IsSeparatelyRightSeqLSC`,
  `Papers.arxiv_2504_20575.IsSeparatelyRightSeqContinuous`,
  `Papers.arxiv_2504_20575.IsJointlyRightSeqContinuous`.
- Section 2, Definition 2.5 (`main.tex` lines 366–374):
  `Papers.arxiv_2504_20575.IsRightSeqClosed`, `Papers.arxiv_2504_20575.IsRightSeqCompact`.
- Section 2, Lemma 2.6 (`main.tex` lines 378–395):
  `Papers.arxiv_2504_20575.sublevelSet`, `Papers.arxiv_2504_20575.isRightSeqClosed_sublevelSet`.
- Section 2, right $d$-ball & Lemma 2.7 (`\label{lem: Cantor intersection theorem}`, `main.tex`
  lines 399–422): `Papers.arxiv_2504_20575.rightBall`,
  `Papers.arxiv_2504_20575.cantor_intersection`.
- Conclusion remark on symmetrization (`main.tex` lines 712–713):
  `Papers.arxiv_2504_20575.symmetrizeDist`,
  `Papers.arxiv_2504_20575.isDistanceFunction_symmetrizeDist`,
  `Papers.arxiv_2504_20575.rightConvergesTo_symmetrizeDist_iff`,
  `Papers.arxiv_2504_20575.leftConvergesTo_symmetrizeDist_iff`.

## Formalization Notes

- In Section 2, Definition 2.2 (`main.tex` lines 319 and 321), the displayed limits write $x$ in
  place of the declared limit point $\bar{x}$ ($\lim_{i \to \infty} d(x, x_i) = 0$ and
  $\lim_{i \to \infty} d(x_i, x) = 0$). Subsequent definitions and proofs (`main.tex` lines 344,
  409, 420) evaluate at the limit point as $\lim_{i \to \infty} d(\bar{x}, x_i) = 0$ and
  $\lim_{i \to \infty} d(x_i, \bar{x}) = 0$, which `RightConvergesTo` and `LeftConvergesTo` record.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_20575

/-! ### Extended-Real Embedding (`WithTop ℝ` into `EReal`) and Nonnegative Infinite Series -/

section ExtendedRealAPI

/-- Order-topological embedding of $\mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`) into `EReal`,
mapping finite values $r \in \mathbb{R}$ to $(r : \text{EReal})$ and $\top$ to $\top$. -/
noncomputable def toEReal : WithTop ℝ → EReal :=
  WithTop.recTopCoe ⊤ (fun r : ℝ ↦ (r : EReal))

theorem toEReal_def (x : WithTop ℝ) :
    toEReal x = WithTop.recTopCoe ⊤ (fun r : ℝ ↦ (r : EReal)) x := rfl

@[simp, grind =] theorem toEReal_top : toEReal ⊤ = ⊤ := rfl
@[simp, grind =] theorem toEReal_coe (r : ℝ) : toEReal (r : WithTop ℝ) = (r : EReal) := rfl
@[simp, grind =] theorem toEReal_zero : toEReal 0 = 0 := rfl

@[simp, grind .]
theorem toEReal_ne_bot (x : WithTop ℝ) : toEReal x ≠ ⊥ := by
  cases x using WithTop.recTopCoe <;> simp

theorem toEReal_eq_some (x : WithTop ℝ) : toEReal x = WithBot.some x := by
  cases x using WithTop.recTopCoe <;> rfl

@[simp, grind =]
theorem toEReal_add (x y : WithTop ℝ) : toEReal (x + y) = toEReal x + toEReal y := by
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;>
    simp [← WithTop.coe_add, EReal.coe_add]

@[simp, grind =]
theorem toEReal_le_iff {x y : WithTop ℝ} : toEReal x ≤ toEReal y ↔ x ≤ y := by
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;> simp

@[simp, grind =]
theorem toEReal_lt_iff {x y : WithTop ℝ} : toEReal x < toEReal y ↔ x < y := by
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;> simp

theorem toEReal_injective : Function.Injective toEReal :=
  fun _ _ h ↦ le_antisymm (toEReal_le_iff.mp h.le) (toEReal_le_iff.mp h.ge)

@[simp, grind =]
theorem toEReal_inj {x y : WithTop ℝ} : toEReal x = toEReal y ↔ x = y :=
  toEReal_injective.eq_iff

@[simp, grind =]
theorem toEReal_eq_top_iff {x : WithTop ℝ} : toEReal x = ⊤ ↔ x = ⊤ := by
  rw [← toEReal_top, toEReal_inj]

/-- `toEReal` is a topological embedding from `WithTop ℝ` into `EReal`. -/
theorem isEmbedding_toEReal : Topology.IsEmbedding toEReal := by
  have h : toEReal = WithBot.some := funext toEReal_eq_some
  rw [h]
  exact WithBot.isEmbedding_coe

/-- Continuity of `toEReal`. -/
theorem continuous_toEReal : Continuous toEReal :=
  isEmbedding_toEReal.continuous

/-- Filter convergence in `WithTop ℝ` is equivalent to convergence after applying `toEReal`. -/
theorem tendsto_toEReal_iff {α : Type*} {l : Filter α} {u : α → WithTop ℝ} {x : WithTop ℝ} :
    Tendsto (fun i ↦ toEReal (u i)) l (𝓝 (toEReal x)) ↔ Tendsto u l (𝓝 x) := by
  rw [isEmbedding_toEReal.tendsto_nhds_iff]
  rfl

/-- Characterization of sequential convergence in `WithTop ℝ` via `EReal`-valued `liminf` and
`limsup`. -/
theorem tendsto_withTop_iff_liminf_ge_and_limsup_le {u : ℕ → WithTop ℝ} {x : WithTop ℝ} :
    Tendsto u atTop (𝓝 x) ↔
      toEReal x ≤ liminf (fun i ↦ toEReal (u i)) atTop ∧
      limsup (fun i ↦ toEReal (u i)) atTop ≤ toEReal x := by
  rw [← tendsto_toEReal_iff]
  exact ⟨fun ht ↦ ⟨ht.liminf_eq.ge, ht.limsup_eq.le⟩,
    fun ⟨hinf, hsup⟩ ↦ tendsto_of_le_liminf_of_limsup_le hinf hsup⟩

/-- Pointwise lower bounds on `EReal`-valued `liminf` are superadditive on `WithTop ℝ`. -/
theorem toEReal_add_le_liminf_add {u v : ℕ → WithTop ℝ} {a b : WithTop ℝ}
    (ha : toEReal a ≤ liminf (fun i ↦ toEReal (u i)) atTop)
    (hb : toEReal b ≤ liminf (fun i ↦ toEReal (v i)) atTop) :
    toEReal (a + b) ≤ liminf (fun i ↦ toEReal (u i + v i)) atTop := by
  simp_rw [toEReal_add]
  exact (add_le_add ha hb).trans EReal.le_liminf_add

/-- An extended-real function $f \colon X \to \mathbb{R} \cup \{+\infty\}$ is bounded below in
`WithTop ℝ` if and only if it admits a finite real lower bound $m \in \mathbb{R}$. -/
theorem bddBelow_range_withTop_iff {X : Type*} {f : X → WithTop ℝ} :
    BddBelow (range f) ↔ ∃ m : ℝ, ∀ x : X, (m : WithTop ℝ) ≤ f x := by
  constructor
  · rintro ⟨b, hb⟩
    cases b using WithTop.recTopCoe with
    | top =>
      refine ⟨0, fun x ↦ ?_⟩
      rw [top_le_iff.mp (hb (mem_range_self x))]
      exact le_top
    | coe m => exact ⟨m, fun x ↦ hb (mem_range_self x)⟩
  · rintro ⟨m, hm⟩
    exact ⟨(m : WithTop ℝ), by rintro _ ⟨x, rfl⟩; exact hm x⟩

/-- If $f \colon X \to \mathbb{R} \cup \{+\infty\}$ is bounded below on $S \subseteq X$ and finite
at some $z_0 \in S$, then for every $\delta > 0$ there exists $z \in S$ with
$f(z) \le \inf_{S} f + \delta$ and $f(z) \ne \top$. -/
theorem exists_mem_le_csInf_add_pos {X : Type*} {f : X → WithTop ℝ} {S : Set X}
    (hbdd : BddBelow (f '' S)) {z₀ : X} (hz₀ : z₀ ∈ S) (hfin : f z₀ ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ S, f z ≤ sInf (f '' S) + (δ : WithTop ℝ) ∧ f z ≠ ⊤ := by
  have hne : (f '' S).Nonempty := ⟨f z₀, mem_image_of_mem f hz₀⟩
  have hinf_le : sInf (f '' S) ≤ f z₀ := csInf_le hbdd (mem_image_of_mem f hz₀)
  have hinf_ne_top : sInf (f '' S) ≠ ⊤ :=
    (lt_of_le_of_lt hinf_le (lt_top_iff_ne_top.mpr hfin)).ne
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hinf_ne_top
  have hlt : sInf (f '' S) < sInf (f '' S) + (δ : WithTop ℝ) := by
    rw [← hm, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith
  obtain ⟨_, ⟨z, hzS, rfl⟩, hzlt⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨z, hzS, hzlt.le, (lt_of_lt_of_le hzlt le_top).ne⟩

private lemma continuous_withTop_map_toReal :
    Continuous (WithTop.map NNReal.toReal : ℝ≥0∞ → WithTop ℝ) := by
  refine WithBot.isEmbedding_coe.continuous_iff.mpr ?_
  have h : (WithBot.some ∘ (WithTop.map NNReal.toReal : ℝ≥0∞ → WithTop ℝ)) =
      fun x : ℝ≥0∞ ↦ (x : EReal) := by
    ext x; cases x <;> rfl
  rw [h]
  exact continuous_coe_ennreal_ereal

private lemma monotone_withTop_map_toReal :
    Monotone (WithTop.map NNReal.toReal : ℝ≥0∞ → WithTop ℝ) := by
  intro x y hxy
  cases x with
  | top =>
    cases y with
    | top => exact le_rfl
    | coe r => exact False.elim ((WithTop.coe_lt_top r).not_ge hxy)
  | coe s =>
    cases y with
    | top => exact le_top
    | coe r => exact WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hxy))

/-- Every nonnegative real sequence $u \colon \mathbb{N} \to \mathbb{R}$ is unconditionally
summable in `WithTop ℝ` to `WithTop.map NNReal.toReal (∑' k, ENNReal.ofReal (u k))`. -/
theorem hasSum_coe_withTop_of_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    HasSum (fun k ↦ (u k : WithTop ℝ))
      (WithTop.map NNReal.toReal (∑' k, ENNReal.ofReal (u k))) := by
  let hhom : ℝ≥0∞ →+ WithTop ℝ :=
    { toFun := WithTop.map NNReal.toReal
      map_zero' := rfl
      map_add' := fun x y ↦ by cases x <;> cases y <;> rfl }
  have h := (CompleteLattice.summable (f := fun k ↦ ENNReal.ofReal (u k))).hasSum.map
    hhom continuous_withTop_map_toReal
  have hfun : (hhom ∘ fun k ↦ ENNReal.ofReal (u k)) = fun k ↦ (u k : WithTop ℝ) := by
    ext k
    change WithTop.some ((u k).toNNReal : ℝ) = WithTop.some (u k)
    rw [Real.coe_toNNReal (u k) (hu k)]
  rwa [hfun] at h

/-- For a nonnegative sequence $u \colon \mathbb{N} \to \mathbb{R}$, the topological series
`∑' k, (u k : WithTop ℝ)` equals `WithTop.map NNReal.toReal (∑' k, ENNReal.ofReal (u k))`. -/
theorem tsum_coe_withTop_eq_of_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    (∑' k, (u k : WithTop ℝ)) = WithTop.map NNReal.toReal (∑' k, ENNReal.ofReal (u k)) :=
  (hasSum_coe_withTop_of_nonneg hu).tsum_eq

/-- Partial sums over `Finset.range N` of a nonnegative real sequence converge in `WithTop ℝ` to
`∑' k, (u k : WithTop ℝ)`. -/
theorem tendsto_sum_range_coe_withTop_of_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (u k : WithTop ℝ)) atTop
      (𝓝 (∑' k, (u k : WithTop ℝ))) := by
  rw [tsum_coe_withTop_eq_of_nonneg hu]
  exact (hasSum_coe_withTop_of_nonneg hu).tendsto_sum_nat

/-- Finite partial sums bound a nonnegative series from below in `WithTop ℝ`. -/
theorem sum_range_le_tsum_coe_withTop_of_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (N : ℕ) :
    (∑ k ∈ Finset.range N, (u k : WithTop ℝ)) ≤ ∑' k, (u k : WithTop ℝ) := by
  rw [tsum_coe_withTop_eq_of_nonneg hu]
  have hle : (∑ k ∈ Finset.range N, ENNReal.ofReal (u k)) ≤ ∑' k, ENNReal.ofReal (u k) :=
    sum_le_tsum (Finset.range N)
  have hsum : WithTop.map NNReal.toReal (∑ k ∈ Finset.range N, ENNReal.ofReal (u k)) =
      ∑ k ∈ Finset.range N, (u k : WithTop ℝ) := by
    let hhom : ℝ≥0∞ →+ WithTop ℝ :=
      { toFun := WithTop.map NNReal.toReal
        map_zero' := rfl
        map_add' := fun x y ↦ by cases x <;> cases y <;> rfl }
    change hhom (∑ k ∈ Finset.range N, ENNReal.ofReal (u k)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change WithTop.some ((u k).toNNReal : ℝ) = WithTop.some (u k)
    rw [Real.coe_toNNReal (u k) (hu k)]
  rw [← hsum]
  exact monotone_withTop_map_toReal hle

/-- When $u \colon \mathbb{N} \to \mathbb{R}$ is summable in $\mathbb{R}$, its series in `WithTop ℝ`
equals the coerced real sum `((∑' k, u k : ℝ) : WithTop ℝ)`. -/
theorem tsum_coe_withTop_eq_coe_tsum {u : ℕ → ℝ} (hsum : Summable u) :
    (∑' k, (u k : WithTop ℝ)) = ((∑' k, u k : ℝ) : WithTop ℝ) := by
  let hhom : ℝ →+ WithTop ℝ :=
    { toFun := fun r ↦ (r : WithTop ℝ)
      map_zero' := rfl
      map_add' := fun x y ↦ (WithTop.coe_add x y).symm }
  exact (hsum.hasSum.map hhom WithTop.continuous_coe).tsum_eq

/-- A nonnegative series in `WithTop ℝ` is finite ($\ne \top$) if and only if $u$ is summable in
$\mathbb{R}$. -/
theorem tsum_coe_withTop_ne_top_iff_summable {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    (∑' k, (u k : WithTop ℝ)) ≠ ⊤ ↔ Summable u := by
  refine ⟨fun hne ↦ ?_, fun hsum ↦ ?_⟩
  · rw [tsum_coe_withTop_eq_of_nonneg hu] at hne
    have henn : (∑' k, ENNReal.ofReal (u k)) ≠ ⊤ := by
      intro htop
      exact hne (congrArg (WithTop.map NNReal.toReal) htop)
    have hnn := (ENNReal.tsum_coe_ne_top_iff_summable (f := fun k ↦ (u k).toNNReal)).mp henn
    rwa [← NNReal.summable_coe, funext fun k ↦ Real.coe_toNNReal (u k) (hu k)] at hnn
  · rw [tsum_coe_withTop_eq_coe_tsum hsum]
    exact WithTop.coe_ne_top

end ExtendedRealAPI

/-! ### Distance Functions, Sequential Convergence, Cauchyness, Hausdorffness, and Completeness -/

section DistanceAndConvergence

variable {X : Type*}

/-- A real-valued function $d \colon X \times X \to [0, \infty)$ is a *distance function* on $X$ if
it is everywhere nonnegative and satisfies $d(x, y) = 0 \iff x = y$ for all $x, y \in X$. -/
def IsDistanceFunction (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ ∀ x y, d x y = 0 ↔ x = y

theorem isDistanceFunction_def (d : X → X → ℝ) :
    IsDistanceFunction d = ((∀ x y, 0 ≤ d x y) ∧ ∀ x y, d x y = 0 ↔ x = y) := rfl

@[simp, grind =]
theorem isDistanceFunction_iff {d : X → X → ℝ} :
    IsDistanceFunction d ↔ (∀ x y, 0 ≤ d x y) ∧ ∀ x y, d x y = 0 ↔ x = y := Iff.rfl

theorem IsDistanceFunction.nonneg {d : X → X → ℝ} (hd : IsDistanceFunction d) (x y : X) :
    0 ≤ d x y := hd.1 x y

theorem IsDistanceFunction.eq_zero_iff {d : X → X → ℝ} (hd : IsDistanceFunction d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2 x y

theorem IsDistanceFunction.self {d : X → X → ℝ} (hd : IsDistanceFunction d) (x : X) :
    d x x = 0 := hd.eq_zero_iff.mpr rfl

theorem IsDistanceFunction.eq_of_eq_zero {d : X → X → ℝ} (hd : IsDistanceFunction d) {x y : X}
    (h : d x y = 0) : x = y := hd.eq_zero_iff.mp h

theorem IsDistanceFunction.pos_of_ne {d : X → X → ℝ} (hd : IsDistanceFunction d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) fun h ↦ hxy (hd.eq_of_eq_zero h.symm)

theorem IsDistanceFunction.pos_iff_ne {d : X → X → ℝ} (hd : IsDistanceFunction d) {x y : X} :
    0 < d x y ↔ x ≠ y :=
  ⟨fun h hxy ↦ by subst hxy; linarith [hd.self x], hd.pos_of_ne⟩

variable (X) in
/-- Every metric space distance `dist` is a distance function. -/
theorem isDistanceFunction_dist [MetricSpace X] : IsDistanceFunction (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero⟩

/-- Dual distance function $d^*(x, y) = d(y, x)$ obtained by swapping arguments. -/
def dualDist (d : X → X → ℝ) (x y : X) : ℝ := d y x

theorem dualDist_def (d : X → X → ℝ) (x y : X) : dualDist d x y = d y x := rfl

@[simp, grind =]
theorem dualDist_apply (d : X → X → ℝ) (x y : X) : dualDist d x y = d y x := rfl

@[grind =]
theorem isDistanceFunction_dualDist_iff {d : X → X → ℝ} :
    IsDistanceFunction (dualDist d) ↔ IsDistanceFunction d :=
  ⟨fun ⟨hn, hz⟩ ↦ ⟨fun x y ↦ hn y x, fun x y ↦ (hz y x).trans eq_comm⟩,
    fun ⟨hn, hz⟩ ↦ ⟨fun x y ↦ hn y x, fun x y ↦ (hz y x).trans eq_comm⟩⟩

/-- Scaling a distance function by $c > 0$ preserves `IsDistanceFunction`. -/
theorem IsDistanceFunction.const_mul {d : X → X → ℝ} (hd : IsDistanceFunction d) {c : ℝ}
    (hc : 0 < c) : IsDistanceFunction (fun x y ↦ c * d x y) :=
  ⟨fun x y ↦ mul_nonneg hc.le (hd.nonneg x y),
    fun _ _ ↦ (mul_eq_zero_iff_left hc.ne').trans hd.eq_zero_iff⟩

/-- A sequence $(x_i)$ in $X$ is *right $d$-convergent* to $\bar{x} \in X$ if
$\lim_{i \to \infty} d(\bar{x}, x_i) = 0$. -/
def RightConvergesTo (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun i ↦ d x (u i)) atTop (𝓝 0)

theorem rightConvergesTo_def (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    RightConvergesTo d u x = Tendsto (fun i ↦ d x (u i)) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem rightConvergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    RightConvergesTo d u x ↔ Tendsto (fun i ↦ d x (u i)) atTop (𝓝 0) := Iff.rfl

/-- A sequence $(x_i)$ in $X$ is *left $d$-convergent* to $\bar{x} \in X$ if
$\lim_{i \to \infty} d(x_i, \bar{x}) = 0$. -/
def LeftConvergesTo (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun i ↦ d (u i) x) atTop (𝓝 0)

theorem leftConvergesTo_def (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    LeftConvergesTo d u x = Tendsto (fun i ↦ d (u i) x) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem leftConvergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    LeftConvergesTo d u x ↔ Tendsto (fun i ↦ d (u i) x) atTop (𝓝 0) := Iff.rfl

/-- A sequence $(x_i)$ in $X$ is *right $d$-Cauchy* if
$\lim_{i \to \infty} \sup_{j \ge i} d(x_j, x_i) = 0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def IsRightCauchySeq (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  Tendsto (fun i ↦ ⨆ j ≥ i, ENNReal.ofReal (d (u j) (u i))) atTop (𝓝 0)

theorem isRightCauchySeq_def (d : X → X → ℝ) (u : ℕ → X) :
    IsRightCauchySeq d u =
      Tendsto (fun i ↦ ⨆ j ≥ i, ENNReal.ofReal (d (u j) (u i))) atTop (𝓝 0) := rfl

/-- Quantitative $\varepsilon$-$N$ characterization of `IsRightCauchySeq`. -/
@[grind =]
theorem isRightCauchySeq_iff_eps {d : X → X → ℝ} {u : ℕ → X} :
    IsRightCauchySeq d u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, d (u j) (u i) < ε := by
  rw [isRightCauchySeq_def, ENNReal.tendsto_atTop_zero]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun i hi j hji ↦ ?_⟩
    have hle : ENNReal.ofReal (d (u j) (u i)) ≤ ENNReal.ofReal (ε / 2) :=
      (le_iSup₂ (f := fun j (_ : j ≥ i) ↦ ENNReal.ofReal (d (u j) (u i))) j hji).trans (hN i hi)
    have hlt : ENNReal.ofReal (d (u j) (u i)) < ENNReal.ofReal ε :=
      hle.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨0, fun _ _ ↦ le_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨N, hN⟩ := h ε.toReal hpos
      refine ⟨N, fun i hi ↦ iSup₂_le fun j hji ↦ ?_⟩
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal (hN i hi j hji).le

/-- A sequence $(x_i)$ in $X$ is *left $d$-Cauchy* if
$\lim_{i \to \infty} \sup_{j \ge i} d(x_i, x_j) = 0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def IsLeftCauchySeq (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  Tendsto (fun i ↦ ⨆ j ≥ i, ENNReal.ofReal (d (u i) (u j))) atTop (𝓝 0)

theorem isLeftCauchySeq_def (d : X → X → ℝ) (u : ℕ → X) :
    IsLeftCauchySeq d u =
      Tendsto (fun i ↦ ⨆ j ≥ i, ENNReal.ofReal (d (u i) (u j))) atTop (𝓝 0) := rfl

@[grind =]
theorem isLeftCauchySeq_iff_eps {d : X → X → ℝ} {u : ℕ → X} :
    IsLeftCauchySeq d u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, d (u i) (u j) < ε := by
  change IsRightCauchySeq (dualDist d) u ↔ _
  exact isRightCauchySeq_iff_eps

@[grind =]
theorem rightConvergesTo_dualDist_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    RightConvergesTo (dualDist d) u x ↔ LeftConvergesTo d u x := Iff.rfl

@[grind =]
theorem leftConvergesTo_dualDist_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    LeftConvergesTo (dualDist d) u x ↔ RightConvergesTo d u x := Iff.rfl

@[simp, grind =]
theorem isRightCauchySeq_dualDist_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsRightCauchySeq (dualDist d) u ↔ IsLeftCauchySeq d u := Iff.rfl

@[simp, grind =]
theorem isLeftCauchySeq_dualDist_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsLeftCauchySeq (dualDist d) u ↔ IsRightCauchySeq d u := Iff.rfl

/-- Constant sequences are right $d$-convergent whenever $d(x, x) = 0$. -/
theorem rightConvergesTo_const {d : X → X → ℝ} {x : X} (hx : d x x = 0) :
    RightConvergesTo d (fun _ ↦ x) x := by
  simp [RightConvergesTo, hx]

/-- Constant sequences are left $d$-convergent whenever $d(x, x) = 0$. -/
theorem leftConvergesTo_const {d : X → X → ℝ} {x : X} (hx : d x x = 0) :
    LeftConvergesTo d (fun _ ↦ x) x := by
  simp [LeftConvergesTo, hx]

theorem RightConvergesTo.comp_strictMono {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : RightConvergesTo d u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    RightConvergesTo d (u ∘ φ) x :=
  hu.comp hφ.tendsto_atTop

theorem LeftConvergesTo.comp_strictMono {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : LeftConvergesTo d u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LeftConvergesTo d (u ∘ φ) x :=
  hu.comp hφ.tendsto_atTop

theorem RightConvergesTo.shift {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : RightConvergesTo d u x) (k : ℕ) :
    RightConvergesTo d (fun i ↦ u (i + k)) x :=
  hu.comp (tendsto_add_atTop_nat k)

/-- On any metric space, right `dist`-convergence coincides with topological convergence. -/
theorem rightConvergesTo_dist_iff [MetricSpace X] {u : ℕ → X} {x : X} :
    RightConvergesTo (dist : X → X → ℝ) u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [rightConvergesTo_iff]
  have hfun : (fun i ↦ dist x (u i)) = fun i ↦ dist (u i) x := funext fun i ↦ dist_comm x (u i)
  rw [hfun, ← tendsto_iff_dist_tendsto_zero]

/-- On any metric space, right `dist`-Cauchyness coincides with `CauchySeq`. -/
theorem isRightCauchySeq_dist_iff [MetricSpace X] {u : ℕ → X} :
    IsRightCauchySeq (dist : X → X → ℝ) u ↔ CauchySeq u := by
  rw [isRightCauchySeq_iff_eps, Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (u m) (u n)
        ≤ dist (u m) (u N) + dist (u n) (u N) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hN N le_rfl m hm) (hN N le_rfl n hn)
      _ = ε := add_halves ε
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun i hi j hji ↦ hN j (hi.trans hji) i hi⟩

/-- A distance function $d$ is *right Hausdorff* if every right $d$-convergent sequence has at most
one right $d$-limit. -/
def IsRightHausdorff (d : X → X → ℝ) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, RightConvergesTo d u x → RightConvergesTo d u y → x = y

theorem isRightHausdorff_def (d : X → X → ℝ) :
    IsRightHausdorff d =
      (∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, RightConvergesTo d u x → RightConvergesTo d u y → x = y) := rfl

@[grind =]
theorem isRightHausdorff_iff {d : X → X → ℝ} :
    IsRightHausdorff d ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, RightConvergesTo d u x → RightConvergesTo d u y → x = y := Iff.rfl

/-- A distance function $d$ is *left Hausdorff* if every left $d$-convergent sequence has at most
one left $d$-limit. -/
def IsLeftHausdorff (d : X → X → ℝ) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, LeftConvergesTo d u x → LeftConvergesTo d u y → x = y

theorem isLeftHausdorff_def (d : X → X → ℝ) :
    IsLeftHausdorff d =
      (∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, LeftConvergesTo d u x → LeftConvergesTo d u y → x = y) := rfl

@[grind =]
theorem isLeftHausdorff_iff {d : X → X → ℝ} :
    IsLeftHausdorff d ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, LeftConvergesTo d u x → LeftConvergesTo d u y → x = y := Iff.rfl

/-- A distance function $d$ is *right complete* if every right $d$-Cauchy sequence in $X$ is right
$d$-convergent to some point of $X$. -/
def IsRightComplete (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsRightCauchySeq d u → ∃ x : X, RightConvergesTo d u x

theorem isRightComplete_def (d : X → X → ℝ) :
    IsRightComplete d = (∀ u : ℕ → X, IsRightCauchySeq d u → ∃ x : X, RightConvergesTo d u x) := rfl

@[grind =]
theorem isRightComplete_iff {d : X → X → ℝ} :
    IsRightComplete d ↔ ∀ u : ℕ → X, IsRightCauchySeq d u → ∃ x : X, RightConvergesTo d u x :=
  Iff.rfl

/-- A distance function $d$ is *left complete* if every left $d$-Cauchy sequence in $X$ is left
$d$-convergent to some point of $X$. -/
def IsLeftComplete (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsLeftCauchySeq d u → ∃ x : X, LeftConvergesTo d u x

theorem isLeftComplete_def (d : X → X → ℝ) :
    IsLeftComplete d = (∀ u : ℕ → X, IsLeftCauchySeq d u → ∃ x : X, LeftConvergesTo d u x) := rfl

@[grind =]
theorem isLeftComplete_iff {d : X → X → ℝ} :
    IsLeftComplete d ↔ ∀ u : ℕ → X, IsLeftCauchySeq d u → ∃ x : X, LeftConvergesTo d u x :=
  Iff.rfl

variable (X) in
/-- Every metric space distance `dist` is right Hausdorff. -/
theorem isRightHausdorff_dist [MetricSpace X] : IsRightHausdorff (dist : X → X → ℝ) :=
  fun _ _ _ hx hy ↦ tendsto_nhds_unique
    (rightConvergesTo_dist_iff.mp hx) (rightConvergesTo_dist_iff.mp hy)

/-- On any metric space, `IsRightComplete dist` is equivalent to `CompleteSpace X`. -/
theorem isRightComplete_dist_iff [MetricSpace X] :
    IsRightComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  rw [Metric.complete_of_cauchySeq_tendsto |> fun h ↦
    (⟨fun hc ↦ h fun u hu ↦ let ⟨x, hx⟩ := hc u (isRightCauchySeq_dist_iff.mpr hu)
        ⟨x, rightConvergesTo_dist_iff.mp hx⟩,
      fun _ u hu ↦ let ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isRightCauchySeq_dist_iff.mp hu)
        ⟨x, rightConvergesTo_dist_iff.mpr hx⟩⟩ :
      IsRightComplete (dist : X → X → ℝ) ↔ CompleteSpace X)]

end DistanceAndConvergence

/-! ### Sequential Continuity, Semicontinuity, Closedness, Compactness, and Cantor's Lemma -/

section ContinuityAndCantor

variable {X : Type*}

/-- Right sequential $d$-continuity of $f \colon X \to \mathbb{R} \cup \{+\infty\}$ at $x \in X$. -/
def IsRightSeqContinuousAt (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) : Prop :=
  ∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x → Tendsto (fun i ↦ f (u i)) atTop (𝓝 (f x))

theorem isRightSeqContinuousAt_def (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) :
    IsRightSeqContinuousAt d f x =
      (∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x → Tendsto (fun i ↦ f (u i)) atTop (𝓝 (f x))) := rfl

@[grind =]
theorem isRightSeqContinuousAt_iff {d : X → X → ℝ} {f : X → WithTop ℝ} {x : X} :
    IsRightSeqContinuousAt d f x ↔
      ∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x → Tendsto (fun i ↦ f (u i)) atTop (𝓝 (f x)) := Iff.rfl

/-- Left sequential $d$-continuity of $f \colon X \to \mathbb{R} \cup \{+\infty\}$ at $x \in X$. -/
def IsLeftSeqContinuousAt (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) : Prop :=
  ∀ ⦃u : ℕ → X⦄, LeftConvergesTo d u x → Tendsto (fun i ↦ f (u i)) atTop (𝓝 (f x))

theorem isLeftSeqContinuousAt_def (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) :
    IsLeftSeqContinuousAt d f x =
      (∀ ⦃u : ℕ → X⦄, LeftConvergesTo d u x → Tendsto (fun i ↦ f (u i)) atTop (𝓝 (f x))) := rfl

/-- Global right sequential $d$-continuity on $X$. -/
def IsRightSeqContinuous (d : X → X → ℝ) (f : X → WithTop ℝ) : Prop :=
  ∀ x : X, IsRightSeqContinuousAt d f x

theorem isRightSeqContinuous_def (d : X → X → ℝ) (f : X → WithTop ℝ) :
    IsRightSeqContinuous d f = ∀ x : X, IsRightSeqContinuousAt d f x := rfl

@[grind =]
theorem isRightSeqContinuous_iff {d : X → X → ℝ} {f : X → WithTop ℝ} :
    IsRightSeqContinuous d f ↔ ∀ x : X, IsRightSeqContinuousAt d f x := Iff.rfl

/-- Global left sequential $d$-continuity on $X$. -/
def IsLeftSeqContinuous (d : X → X → ℝ) (f : X → WithTop ℝ) : Prop :=
  ∀ x : X, IsLeftSeqContinuousAt d f x

theorem isLeftSeqContinuous_def (d : X → X → ℝ) (f : X → WithTop ℝ) :
    IsLeftSeqContinuous d f = ∀ x : X, IsLeftSeqContinuousAt d f x := rfl

/-- Right sequential $d$-lower semicontinuity of $f \colon X \to \mathbb{R} \cup \{+\infty\}$ at
$x \in X$: $\liminf_{i \to \infty} f(x_i) \ge f(x)$ in `EReal` whenever $(x_i)$ is right
$d$-convergent to $x$. -/
def IsRightSeqLSCAt (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) : Prop :=
  ∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x →
    toEReal (f x) ≤ liminf (fun i ↦ toEReal (f (u i))) atTop

theorem isRightSeqLSCAt_def (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) :
    IsRightSeqLSCAt d f x =
      (∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x →
        toEReal (f x) ≤ liminf (fun i ↦ toEReal (f (u i))) atTop) := rfl

@[grind =]
theorem isRightSeqLSCAt_iff {d : X → X → ℝ} {f : X → WithTop ℝ} {x : X} :
    IsRightSeqLSCAt d f x ↔
      ∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x →
        toEReal (f x) ≤ liminf (fun i ↦ toEReal (f (u i))) atTop := Iff.rfl

/-- Left sequential $d$-lower semicontinuity of $f \colon X \to \mathbb{R} \cup \{+\infty\}$ at
$x \in X$. -/
def IsLeftSeqLSCAt (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) : Prop :=
  ∀ ⦃u : ℕ → X⦄, LeftConvergesTo d u x →
    toEReal (f x) ≤ liminf (fun i ↦ toEReal (f (u i))) atTop

theorem isLeftSeqLSCAt_def (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) :
    IsLeftSeqLSCAt d f x =
      (∀ ⦃u : ℕ → X⦄, LeftConvergesTo d u x →
        toEReal (f x) ≤ liminf (fun i ↦ toEReal (f (u i))) atTop) := rfl

/-- Global right sequential $d$-lower semicontinuity on $X$. -/
def IsRightSeqLSC (d : X → X → ℝ) (f : X → WithTop ℝ) : Prop :=
  ∀ x : X, IsRightSeqLSCAt d f x

theorem isRightSeqLSC_def (d : X → X → ℝ) (f : X → WithTop ℝ) :
    IsRightSeqLSC d f = ∀ x : X, IsRightSeqLSCAt d f x := rfl

@[grind =]
theorem isRightSeqLSC_iff {d : X → X → ℝ} {f : X → WithTop ℝ} :
    IsRightSeqLSC d f ↔ ∀ x : X, IsRightSeqLSCAt d f x := Iff.rfl

/-- Global left sequential $d$-lower semicontinuity on $X$. -/
def IsLeftSeqLSC (d : X → X → ℝ) (f : X → WithTop ℝ) : Prop :=
  ∀ x : X, IsLeftSeqLSCAt d f x

theorem isLeftSeqLSC_def (d : X → X → ℝ) (f : X → WithTop ℝ) :
    IsLeftSeqLSC d f = ∀ x : X, IsLeftSeqLSCAt d f x := rfl

/-- Right sequential $d$-upper semicontinuity of $f \colon X \to \mathbb{R} \cup \{+\infty\}$ at
$x \in X$: $\limsup_{i \to \infty} f(x_i) \le f(x)$ in `EReal` whenever $(x_i)$ is right
$d$-convergent to $x$. -/
def IsRightSeqUSCAt (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) : Prop :=
  ∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x →
    limsup (fun i ↦ toEReal (f (u i))) atTop ≤ toEReal (f x)

theorem isRightSeqUSCAt_def (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) :
    IsRightSeqUSCAt d f x =
      (∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x →
        limsup (fun i ↦ toEReal (f (u i))) atTop ≤ toEReal (f x)) := rfl

@[grind =]
theorem isRightSeqUSCAt_iff {d : X → X → ℝ} {f : X → WithTop ℝ} {x : X} :
    IsRightSeqUSCAt d f x ↔
      ∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x →
        limsup (fun i ↦ toEReal (f (u i))) atTop ≤ toEReal (f x) := Iff.rfl

/-- Left sequential $d$-upper semicontinuity of $f \colon X \to \mathbb{R} \cup \{+\infty\}$ at
$x \in X$. -/
def IsLeftSeqUSCAt (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) : Prop :=
  ∀ ⦃u : ℕ → X⦄, LeftConvergesTo d u x →
    limsup (fun i ↦ toEReal (f (u i))) atTop ≤ toEReal (f x)

theorem isLeftSeqUSCAt_def (d : X → X → ℝ) (f : X → WithTop ℝ) (x : X) :
    IsLeftSeqUSCAt d f x =
      (∀ ⦃u : ℕ → X⦄, LeftConvergesTo d u x →
        limsup (fun i ↦ toEReal (f (u i))) atTop ≤ toEReal (f x)) := rfl

/-- Global right sequential $d$-upper semicontinuity on $X$. -/
def IsRightSeqUSC (d : X → X → ℝ) (f : X → WithTop ℝ) : Prop :=
  ∀ x : X, IsRightSeqUSCAt d f x

theorem isRightSeqUSC_def (d : X → X → ℝ) (f : X → WithTop ℝ) :
    IsRightSeqUSC d f = ∀ x : X, IsRightSeqUSCAt d f x := rfl

@[grind =]
theorem isRightSeqUSC_iff {d : X → X → ℝ} {f : X → WithTop ℝ} :
    IsRightSeqUSC d f ↔ ∀ x : X, IsRightSeqUSCAt d f x := Iff.rfl

/-- Global left sequential $d$-upper semicontinuity on $X$. -/
def IsLeftSeqUSC (d : X → X → ℝ) (f : X → WithTop ℝ) : Prop :=
  ∀ x : X, IsLeftSeqUSCAt d f x

theorem isLeftSeqUSC_def (d : X → X → ℝ) (f : X → WithTop ℝ) :
    IsLeftSeqUSC d f = ∀ x : X, IsLeftSeqUSCAt d f x := rfl

/-- Every right sequentially $d$-continuous function at $x$ is right sequentially $d$-lower
semicontinuous at $x$. -/
theorem IsRightSeqContinuousAt.isRightSeqLSCAt {d : X → X → ℝ} {f : X → WithTop ℝ} {x : X}
    (hf : IsRightSeqContinuousAt d f x) : IsRightSeqLSCAt d f x :=
  fun _ hu ↦ (tendsto_withTop_iff_liminf_ge_and_limsup_le.mp (hf hu)).1

/-- Every right sequentially $d$-continuous function at $x$ is right sequentially $d$-upper
semicontinuous at $x$. -/
theorem IsRightSeqContinuousAt.isRightSeqUSCAt {d : X → X → ℝ} {f : X → WithTop ℝ} {x : X}
    (hf : IsRightSeqContinuousAt d f x) : IsRightSeqUSCAt d f x :=
  fun _ hu ↦ (tendsto_withTop_iff_liminf_ge_and_limsup_le.mp (hf hu)).2

/-- Right sequential $d$-continuity at $x$ is equivalent to simultaneous right sequential $d$-lower
and $d$-upper semicontinuity at $x$. -/
theorem isRightSeqContinuousAt_iff_lsc_and_usc {d : X → X → ℝ} {f : X → WithTop ℝ} {x : X} :
    IsRightSeqContinuousAt d f x ↔ IsRightSeqLSCAt d f x ∧ IsRightSeqUSCAt d f x :=
  ⟨fun h ↦ ⟨h.isRightSeqLSCAt, h.isRightSeqUSCAt⟩,
    fun ⟨hl, hu⟩ _ hconv ↦ tendsto_withTop_iff_liminf_ge_and_limsup_le.mpr ⟨hl hconv, hu hconv⟩⟩

theorem IsRightSeqContinuous.isRightSeqLSC {d : X → X → ℝ} {f : X → WithTop ℝ}
    (hf : IsRightSeqContinuous d f) : IsRightSeqLSC d f :=
  fun x ↦ (hf x).isRightSeqLSCAt

theorem IsLeftSeqContinuousAt.isLeftSeqLSCAt {d : X → X → ℝ} {f : X → WithTop ℝ} {x : X}
    (hf : IsLeftSeqContinuousAt d f x) : IsLeftSeqLSCAt d f x :=
  fun _ hu ↦ (tendsto_withTop_iff_liminf_ge_and_limsup_le.mp (hf hu)).1

theorem IsLeftSeqContinuous.isLeftSeqLSC {d : X → X → ℝ} {f : X → WithTop ℝ}
    (hf : IsLeftSeqContinuous d f) : IsLeftSeqLSC d f :=
  fun x ↦ (hf x).isLeftSeqLSCAt

/-- For any fixed $x \in X$ with $d(x, x) = 0$, the function $y \mapsto d(x, y)$ is right
sequentially $d$-continuous at $x$ itself. -/
theorem isRightSeqContinuousAt_dist_self {d : X → X → ℝ} {x : X} (hx : d x x = 0) :
    IsRightSeqContinuousAt d (fun y ↦ (d x y : WithTop ℝ)) x := by
  intro u hu
  change Tendsto (WithTop.some ∘ fun i ↦ d x (u i)) atTop (𝓝 (WithTop.some (d x x)))
  rw [hx]
  exact WithTop.continuous_coe.continuousAt.tendsto.comp hu

theorem isRightSeqLSC_const (d : X → X → ℝ) (c : WithTop ℝ) :
    IsRightSeqLSC d (fun _ ↦ c) :=
  fun _ _ _ ↦ (tendsto_const_nhds.liminf_eq).ge

theorem IsRightSeqLSC.add {d : X → X → ℝ} {f g : X → WithTop ℝ}
    (hf : IsRightSeqLSC d f) (hg : IsRightSeqLSC d g) :
    IsRightSeqLSC d (fun x ↦ f x + g x) :=
  fun x _ hu ↦ toEReal_add_le_liminf_add (hf x hu) (hg x hu)

theorem isRightSeqLSC_finset_sum {ι : Type*} (d : X → X → ℝ) (s : Finset ι)
    {f : ι → X → WithTop ℝ} (hf : ∀ i ∈ s, IsRightSeqLSC d (f i)) :
    IsRightSeqLSC d (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRightSeqLSC_const d 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Scaling a real-valued right sequentially $d$-lower semicontinuous function by $c \ge 0$
preserves right sequential $d$-lower semicontinuity. -/
theorem IsRightSeqLSC.const_mul_real {d : X → X → ℝ} {g : X → ℝ}
    (hg : IsRightSeqLSC d (fun x ↦ (g x : WithTop ℝ))) {c : ℝ} (hc : 0 ≤ c) :
    IsRightSeqLSC d (fun x ↦ ((c * g x : ℝ) : WithTop ℝ)) := by
  intro x u hu
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    exact isRightSeqLSC_const d ((0 : ℝ) : WithTop ℝ) x hu
  · rw [toEReal_coe, Filter.le_liminf_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact Eventually.of_forall fun i ↦ by rw [toEReal_coe]; exact EReal.bot_lt_coe _
    | coe r =>
      have hr : r < g x * c := by linarith [EReal.coe_lt_coe_iff.mp hy]
      have hdiv : ((r / c : ℝ) : EReal) < ((g x : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr ((div_lt_iff₀ hc_pos).mpr hr)
      have hev := eventually_lt_of_lt_liminf (hdiv.trans_le (hg x hu))
      refine hev.mono fun i hi ↦ ?_
      rw [toEReal_coe] at hi ⊢
      rw [EReal.coe_lt_coe_iff] at hi ⊢
      have hmul := (div_lt_iff₀ hc_pos).mp hi
      linarith
    | top => exact False.elim (not_top_lt hy)

/-- Right sequential $d$-continuity of a real-valued function $g \colon X \to \mathbb{R}$ coerced
into `WithTop ℝ` is equivalent to $\lim_{i \to \infty} g(x_i) = g(x)$ in $\mathbb{R}$. -/
theorem isRightSeqContinuousAt_coe_iff {d : X → X → ℝ} {g : X → ℝ} {x : X} :
    IsRightSeqContinuousAt d (fun y ↦ (g y : WithTop ℝ)) x ↔
      ∀ ⦃u : ℕ → X⦄, RightConvergesTo d u x → Tendsto (fun i ↦ g (u i)) atTop (𝓝 (g x)) := by
  constructor
  · intro hg u hu
    exact WithTop.isEmbedding_coe.tendsto_nhds_iff.mpr (hg hu)
  · intro hg u hu
    exact WithTop.isEmbedding_coe.tendsto_nhds_iff.mp (hg hu)

/-- Separate right sequential $d$-lower semicontinuity of $d$: for each fixed $x \in X$, both
$y \mapsto d(x, y)$ and $y \mapsto d(y, x)$ are right sequentially $d$-lower semicontinuous. -/
def IsSeparatelyRightSeqLSC (d : X → X → ℝ) : Prop :=
  (∀ x : X, IsRightSeqLSC d (fun y ↦ (d x y : WithTop ℝ))) ∧
  (∀ x : X, IsRightSeqLSC d (fun y ↦ (d y x : WithTop ℝ)))

theorem isSeparatelyRightSeqLSC_def (d : X → X → ℝ) :
    IsSeparatelyRightSeqLSC d =
      ((∀ x : X, IsRightSeqLSC d (fun y ↦ (d x y : WithTop ℝ))) ∧
       (∀ x : X, IsRightSeqLSC d (fun y ↦ (d y x : WithTop ℝ)))) := rfl

@[grind =]
theorem isSeparatelyRightSeqLSC_iff {d : X → X → ℝ} :
    IsSeparatelyRightSeqLSC d ↔
      (∀ x : X, IsRightSeqLSC d (fun y ↦ (d x y : WithTop ℝ))) ∧
      (∀ x : X, IsRightSeqLSC d (fun y ↦ (d y x : WithTop ℝ))) := Iff.rfl

/-- Separate right sequential $d$-continuity of $d$ in both arguments. -/
def IsSeparatelyRightSeqContinuous (d : X → X → ℝ) : Prop :=
  (∀ x : X, IsRightSeqContinuous d (fun y ↦ (d x y : WithTop ℝ))) ∧
  (∀ x : X, IsRightSeqContinuous d (fun y ↦ (d y x : WithTop ℝ)))

theorem isSeparatelyRightSeqContinuous_def (d : X → X → ℝ) :
    IsSeparatelyRightSeqContinuous d =
      ((∀ x : X, IsRightSeqContinuous d (fun y ↦ (d x y : WithTop ℝ))) ∧
       (∀ x : X, IsRightSeqContinuous d (fun y ↦ (d y x : WithTop ℝ)))) := rfl

@[grind =]
theorem isSeparatelyRightSeqContinuous_iff {d : X → X → ℝ} :
    IsSeparatelyRightSeqContinuous d ↔
      (∀ x : X, IsRightSeqContinuous d (fun y ↦ (d x y : WithTop ℝ))) ∧
      (∀ x : X, IsRightSeqContinuous d (fun y ↦ (d y x : WithTop ℝ))) := Iff.rfl

theorem IsSeparatelyRightSeqContinuous.isSeparatelyRightSeqLSC {d : X → X → ℝ}
    (hd : IsSeparatelyRightSeqContinuous d) : IsSeparatelyRightSeqLSC d :=
  ⟨fun x ↦ (hd.1 x).isRightSeqLSC, fun x ↦ (hd.2 x).isRightSeqLSC⟩

/-- Joint right sequential $d$-continuity of $d$: whenever $(x_i)$ is right $d$-convergent to $x$
and $(y_i)$ is right $d$-convergent to $y$, $\lim_{i \to \infty} d(x_i, y_i) = d(x, y)$. -/
def IsJointlyRightSeqContinuous (d : X → X → ℝ) : Prop :=
  ∀ ⦃u v : ℕ → X⦄ ⦃x y : X⦄,
    RightConvergesTo d u x → RightConvergesTo d v y →
      Tendsto (fun i ↦ d (u i) (v i)) atTop (𝓝 (d x y))

theorem isJointlyRightSeqContinuous_def (d : X → X → ℝ) :
    IsJointlyRightSeqContinuous d =
      (∀ ⦃u v : ℕ → X⦄ ⦃x y : X⦄,
        RightConvergesTo d u x → RightConvergesTo d v y →
          Tendsto (fun i ↦ d (u i) (v i)) atTop (𝓝 (d x y))) := rfl

@[grind =]
theorem isJointlyRightSeqContinuous_iff {d : X → X → ℝ} :
    IsJointlyRightSeqContinuous d ↔
      ∀ ⦃u v : ℕ → X⦄ ⦃x y : X⦄,
        RightConvergesTo d u x → RightConvergesTo d v y →
          Tendsto (fun i ↦ d (u i) (v i)) atTop (𝓝 (d x y)) := Iff.rfl

theorem IsJointlyRightSeqContinuous.isSeparatelyRightSeqContinuous {d : X → X → ℝ}
    (hd : IsDistanceFunction d) (hjoint : IsJointlyRightSeqContinuous d) :
    IsSeparatelyRightSeqContinuous d :=
  ⟨fun x _ ↦ isRightSeqContinuousAt_coe_iff.mpr fun _ hu ↦
      hjoint (rightConvergesTo_const (hd.self x)) hu,
   fun x _ ↦ isRightSeqContinuousAt_coe_iff.mpr fun _ hu ↦
      hjoint hu (rightConvergesTo_const (hd.self x))⟩

/-- A subset $C \subseteq X$ is *right sequentially $d$-closed* if the limit of every right
$d$-convergent sequence in $C$ belongs to $C$. -/
def IsRightSeqClosed (d : X → X → ℝ) (C : Set X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ i, u i ∈ C) → RightConvergesTo d u x → x ∈ C

theorem isRightSeqClosed_def (d : X → X → ℝ) (C : Set X) :
    IsRightSeqClosed d C =
      (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ i, u i ∈ C) → RightConvergesTo d u x → x ∈ C) := rfl

@[grind =]
theorem isRightSeqClosed_iff {d : X → X → ℝ} {C : Set X} :
    IsRightSeqClosed d C ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ i, u i ∈ C) → RightConvergesTo d u x → x ∈ C := Iff.rfl

/-- A subset $C \subseteq X$ is *right sequentially $d$-compact* if every sequence in $C$ admits a
subsequence that is right $d$-convergent to a point in $C$. -/
def IsRightSeqCompact (d : X → X → ℝ) (C : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ i, u i ∈ C) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x ∈ C, RightConvergesTo d (u ∘ φ) x

theorem isRightSeqCompact_def (d : X → X → ℝ) (C : Set X) :
    IsRightSeqCompact d C =
      (∀ u : ℕ → X, (∀ i, u i ∈ C) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x ∈ C, RightConvergesTo d (u ∘ φ) x) := rfl

@[grind =]
theorem isRightSeqCompact_iff {d : X → X → ℝ} {C : Set X} :
    IsRightSeqCompact d C ↔
      ∀ u : ℕ → X, (∀ i, u i ∈ C) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x ∈ C, RightConvergesTo d (u ∘ φ) x := Iff.rfl

@[simp]
theorem isRightSeqClosed_empty (d : X → X → ℝ) : IsRightSeqClosed d ∅ :=
  fun _ _ hu _ ↦ False.elim (hu 0)

@[simp]
theorem isRightSeqClosed_univ (d : X → X → ℝ) : IsRightSeqClosed d univ :=
  fun _ _ _ _ ↦ trivial

theorem IsRightSeqClosed.inter {d : X → X → ℝ} {C₁ C₂ : Set X}
    (h₁ : IsRightSeqClosed d C₁) (h₂ : IsRightSeqClosed d C₂) :
    IsRightSeqClosed d (C₁ ∩ C₂) :=
  fun _ _ hu hconv ↦ ⟨h₁ (fun i ↦ (hu i).1) hconv, h₂ (fun i ↦ (hu i).2) hconv⟩

theorem isRightSeqClosed_iInter {ι : Type*} {d : X → X → ℝ} {S : ι → Set X}
    (hS : ∀ k, IsRightSeqClosed d (S k)) :
    IsRightSeqClosed d (⋂ k, S k) :=
  fun _ _ hu hconv ↦ mem_iInter.mpr fun k ↦ hS k (fun i ↦ mem_iInter.mp (hu i) k) hconv

/-- Characteristic indicator function $\iota_C \colon X \to \mathbb{R} \cup \{+\infty\}$ taking the
value $0$ on $C$ and $+\infty$ outside $C$. -/
noncomputable def charIndicator (C : Set X) (x : X) : WithTop ℝ := by
  classical exact if x ∈ C then 0 else ⊤

theorem charIndicator_def (C : Set X) (x : X) :
    charIndicator C x = (by classical exact if x ∈ C then 0 else ⊤) := rfl

@[simp, grind =]
theorem charIndicator_of_mem {C : Set X} {x : X} (hx : x ∈ C) :
    charIndicator C x = 0 := by classical simp [charIndicator, hx]

@[simp, grind =]
theorem charIndicator_of_notMem {C : Set X} {x : X} (hx : x ∉ C) :
    charIndicator C x = ⊤ := by classical simp [charIndicator, hx]

@[simp, grind =]
theorem charIndicator_eq_zero_iff {C : Set X} {x : X} :
    charIndicator C x = 0 ↔ x ∈ C := by by_cases hx : x ∈ C <;> simp [hx]

@[simp, grind =]
theorem charIndicator_eq_top_iff {C : Set X} {x : X} :
    charIndicator C x = ⊤ ↔ x ∉ C := by by_cases hx : x ∈ C <;> simp [hx]

theorem charIndicator_nonneg (C : Set X) (x : X) :
    (0 : WithTop ℝ) ≤ charIndicator C x := by by_cases hx : x ∈ C <;> simp [hx]

/-- The characteristic indicator $\iota_C$ is right sequentially $d$-lower semicontinuous if and
only if $C$ is right sequentially $d$-closed. -/
theorem isRightSeqLSC_charIndicator_iff {d : X → X → ℝ} {C : Set X} :
    IsRightSeqLSC d (charIndicator C) ↔ IsRightSeqClosed d C := by
  constructor
  · intro hlsc u x hu hconv
    by_contra hxC
    have htop := hlsc x hconv
    rw [charIndicator_of_notMem hxC, toEReal_top] at htop
    have hzero : (fun i ↦ toEReal (charIndicator C (u i))) = fun _ ↦ (0 : EReal) := by
      ext i; simp [hu i]
    rw [hzero, liminf_const] at htop
    exact absurd htop (by simp)
  · intro hclosed x u hconv
    by_cases hxC : x ∈ C
    · rw [charIndicator_of_mem hxC, toEReal_zero, Filter.le_liminf_iff]
      intro y hy
      filter_upwards with i
      exact hy.trans_le (by by_cases hi : u i ∈ C <;> simp [hi])
    · rw [charIndicator_of_notMem hxC, toEReal_top]
      have hev_notMem : ∀ᶠ i in atTop, u i ∉ C := by
        by_contra hnot
        have hfreq : ∃ᶠ i in atTop, u i ∈ C := by
          simpa only [not_eventually, not_not] using hnot
        obtain ⟨φ, hφ, hmem⟩ := Filter.extraction_of_frequently_atTop hfreq
        exact hxC (hclosed hmem (hconv.comp_strictMono hφ))
      refine le_liminf_of_le (by isBoundedDefault) ?_
      exact hev_notMem.mono fun i hi ↦ by simp [hi]

/-- Sublevel set $S_f(\lambda) = \{x \in X \mid f(x) \le \lambda\}$ of an extended-real function
$f \colon X \to \mathbb{R} \cup \{+\infty\}$ at level $\lambda \in \mathbb{R}$. -/
def sublevelSet (f : X → WithTop ℝ) (lam : ℝ) : Set X :=
  {x : X | f x ≤ (lam : WithTop ℝ)}

theorem sublevelSet_def (f : X → WithTop ℝ) (lam : ℝ) :
    sublevelSet f lam = {x : X | f x ≤ (lam : WithTop ℝ)} := rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {f : X → WithTop ℝ} {lam : ℝ} {x : X} :
    x ∈ sublevelSet f lam ↔ f x ≤ (lam : WithTop ℝ) := Iff.rfl

/-- Extended sublevel set $\{x \in X \mid f(x) \le a\}$ at level
$a \in \mathbb{R} \cup \{+\infty\}$. -/
def sublevelSetTop (f : X → WithTop ℝ) (a : WithTop ℝ) : Set X :=
  {x : X | f x ≤ a}

theorem sublevelSetTop_def (f : X → WithTop ℝ) (a : WithTop ℝ) :
    sublevelSetTop f a = {x : X | f x ≤ a} := rfl

@[simp, grind =]
theorem mem_sublevelSetTop_iff {f : X → WithTop ℝ} {a : WithTop ℝ} {x : X} :
    x ∈ sublevelSetTop f a ↔ f x ≤ a := Iff.rfl

/-- Every extended sublevel set $\{x \in X \mid f(x) \le a\}$ of a right sequentially $d$-lower
semicontinuous function $f \colon X \to \mathbb{R} \cup \{+\infty\}$ is right sequentially
$d$-closed. -/
theorem isRightSeqClosed_sublevelSetTop {d : X → X → ℝ} {f : X → WithTop ℝ}
    (hf : IsRightSeqLSC d f) (a : WithTop ℝ) :
    IsRightSeqClosed d (sublevelSetTop f a) := by
  intro u x hu hconv
  rw [mem_sublevelSetTop_iff, ← toEReal_le_iff]
  exact (hf x hconv).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun i ↦ toEReal_le_iff.mpr (hu i)))

/-- Every real sublevel set $S_f(\lambda) = \{x \in X \mid f(x) \le \lambda\}$ of a right
sequentially $d$-lower semicontinuous function $f \colon X \to \mathbb{R} \cup \{+\infty\}$ is right
sequentially $d$-closed. -/
theorem isRightSeqClosed_sublevelSet {d : X → X → ℝ} {f : X → WithTop ℝ}
    (hf : IsRightSeqLSC d f) (lam : ℝ) :
    IsRightSeqClosed d (sublevelSet f lam) :=
  isRightSeqClosed_sublevelSetTop hf (lam : WithTop ℝ)

/-- Right $d$-ball $B(x, r) = \{y \in X \mid d(y, x) < r\}$ about $x \in X$ of radius $r$. -/
def rightBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y : X | d y x < r}

theorem rightBall_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    rightBall d x r = {y : X | d y x < r} := rfl

@[simp, grind =]
theorem mem_rightBall_iff {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ rightBall d x r ↔ d y x < r := Iff.rfl

/-- **Generalized Cantor intersection theorem** for right complete, right Hausdorff distance
functions: if $(S_i)_{i=0}^\infty$ is a decreasing sequence of right sequentially $d$-closed subsets
containing points $x_i \in S_i$ with $S_i \subseteq B(x_i, r_i)$ and $r_i \to 0$, then $(x_i)$ is
right $d$-convergent to a point $x^*$ and $\bigcap_{i=0}^\infty S_i = \{x^*\}$. -/
theorem cantor_intersection {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsRightComplete d) (hhaus : IsRightHausdorff d)
    {S : ℕ → Set X} (hanti : Antitone S) (hclosed : ∀ i, IsRightSeqClosed d (S i))
    {x : ℕ → X} (hx : ∀ i, x i ∈ S i) {r : ℕ → ℝ}
    (hsub : ∀ i, S i ⊆ rightBall d (x i) (r i)) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ x_star : X, RightConvergesTo d x x_star ∧ (⋂ i : ℕ, S i) = {x_star} := by
  have hcauchy : IsRightCauchySeq d x := by
    rw [isRightCauchySeq_iff_eps]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_lim ε hε
    refine ⟨N, fun i hi j hji ↦ ?_⟩
    have hlt : d (x j) (x i) < r i := hsub i (hanti hji (hx j))
    have hd_abs := hN i hi
    rw [Real.dist_eq, sub_zero] at hd_abs
    exact hlt.trans ((le_abs_self (r i)).trans_lt hd_abs)
  obtain ⟨x_star, hx_conv⟩ := hcomp x hcauchy
  have hx_mem : ∀ i, x_star ∈ S i := fun i ↦
    hclosed i (fun k ↦ hanti (Nat.le_add_left i k) (hx (k + i))) (hx_conv.shift i)
  refine ⟨x_star, hx_conv, Subset.antisymm (fun y_star hy ↦ ?_) ?_⟩
  · have hy_conv : RightConvergesTo d x y_star :=
      squeeze_zero (fun i ↦ hd.nonneg y_star (x i))
        (fun i ↦ (hsub i (mem_iInter.mp hy i)).le) hr_lim
    exact mem_singleton_iff.mpr (hhaus hy_conv hx_conv)
  · rw [singleton_subset_iff]
    exact mem_iInter.mpr hx_mem

end ContinuityAndCantor

/-! ### Additive Symmetrization and Non-Symmetric Non-Triangular Quartic Bregman Benchmark -/

section SymmetrizationAndBenchmarks

variable {X : Type*}

/-- Additive symmetrization $\tilde{d}(x, y) = d(x, y) + d(y, x)$ of a distance function $d$. -/
def symmetrizeDist (d : X → X → ℝ) (x y : X) : ℝ :=
  d x y + d y x

theorem symmetrizeDist_def (d : X → X → ℝ) (x y : X) :
    symmetrizeDist d x y = d x y + d y x := rfl

@[simp, grind =]
theorem symmetrizeDist_apply (d : X → X → ℝ) (x y : X) :
    symmetrizeDist d x y = d x y + d y x := rfl

theorem symmetrizeDist_comm (d : X → X → ℝ) (x y : X) :
    symmetrizeDist d x y = symmetrizeDist d y x :=
  add_comm (d x y) (d y x)

/-- If $d$ is a distance function, then its symmetrization $\tilde{d}(x, y) = d(x, y) + d(y, x)$
is a symmetric distance function. -/
theorem isDistanceFunction_symmetrizeDist {d : X → X → ℝ} (hd : IsDistanceFunction d) :
    IsDistanceFunction (symmetrizeDist d) :=
  ⟨fun x y ↦ add_nonneg (hd.nonneg x y) (hd.nonneg y x),
   fun x y ↦ ⟨fun h ↦ hd.eq_of_eq_zero (le_antisymm
     (by rw [symmetrizeDist_apply] at h; linarith [hd.nonneg y x]) (hd.nonneg x y)),
     fun h ↦ by subst h; simp [hd.self x]⟩⟩

/-- Right $\tilde{d}$-convergence coincides with simultaneous right and left $d$-convergence. -/
theorem rightConvergesTo_symmetrizeDist_iff {d : X → X → ℝ} (hd : IsDistanceFunction d)
    {u : ℕ → X} {x : X} :
    RightConvergesTo (symmetrizeDist d) u x ↔
      RightConvergesTo d u x ∧ LeftConvergesTo d u x := by
  constructor
  · intro h
    exact ⟨squeeze_zero (fun i ↦ hd.nonneg x (u i))
        (fun i ↦ le_add_of_nonneg_right (hd.nonneg (u i) x)) h,
      squeeze_zero (fun i ↦ hd.nonneg (u i) x)
        (fun i ↦ le_add_of_nonneg_left (hd.nonneg x (u i))) h⟩
  · rintro ⟨hr, hl⟩
    simpa [RightConvergesTo, symmetrizeDist] using hr.add hl

/-- Left $\tilde{d}$-convergence coincides with simultaneous right and left $d$-convergence. -/
theorem leftConvergesTo_symmetrizeDist_iff {d : X → X → ℝ} (hd : IsDistanceFunction d)
    {u : ℕ → X} {x : X} :
    LeftConvergesTo (symmetrizeDist d) u x ↔
      RightConvergesTo d u x ∧ LeftConvergesTo d u x := by
  have h : LeftConvergesTo (symmetrizeDist d) u x ↔ RightConvergesTo (symmetrizeDist d) u x := by
    simp_rw [LeftConvergesTo, RightConvergesTo, symmetrizeDist_comm]
  exact h.trans (rightConvergesTo_symmetrizeDist_iff hd)

/-- Restriction of a distance function $d \colon X \times X \to \mathbb{R}$ to a subset
$C \subseteq X$. -/
def restrictDist (C : Set X) (d : X → X → ℝ) (x y : C) : ℝ :=
  d x.1 y.1

theorem restrictDist_def (C : Set X) (d : X → X → ℝ) (x y : C) :
    restrictDist C d x y = d x.1 y.1 := rfl

@[simp, grind =]
theorem restrictDist_apply (C : Set X) (d : X → X → ℝ) (x y : C) :
    restrictDist C d x y = d x.1 y.1 := rfl

theorem isDistanceFunction_restrictDist {C : Set X} {d : X → X → ℝ} (hd : IsDistanceFunction d) :
    IsDistanceFunction (restrictDist C d) :=
  ⟨fun x y ↦ hd.nonneg x.1 y.1, fun _ _ ↦ hd.eq_zero_iff.trans Subtype.ext_iff.symm⟩

@[grind =]
theorem rightConvergesTo_restrictDist_iff {C : Set X} {d : X → X → ℝ} {u : ℕ → C} {x : C} :
    RightConvergesTo (restrictDist C d) u x ↔ RightConvergesTo d (fun i ↦ (u i).1) x.1 :=
  Iff.rfl

theorem isRightHausdorff_restrictDist {C : Set X} {d : X → X → ℝ} (hh : IsRightHausdorff d) :
    IsRightHausdorff (restrictDist C d) :=
  fun _ _ _ hx hy ↦ Subtype.ext (hh hx hy)

theorem isJointlyRightSeqContinuous_restrictDist {C : Set X} {d : X → X → ℝ}
    (hj : IsJointlyRightSeqContinuous d) :
    IsJointlyRightSeqContinuous (restrictDist C d) :=
  fun _ _ _ _ hu hv ↦ hj hu hv

theorem isRightComplete_restrictDist {C : Set X} {d : X → X → ℝ}
    (hc : IsRightComplete d) (hcl : IsRightSeqClosed d C) :
    IsRightComplete (restrictDist C d) := by
  intro u hu
  obtain ⟨x, hx⟩ := hc (fun i ↦ (u i).1) hu
  exact ⟨⟨x, hcl (fun i ↦ (u i).2) hx⟩, hx⟩

theorem isRightSeqCompact_univ_restrictDist {C : Set X} {d : X → X → ℝ}
    (hK : IsRightSeqCompact d C) :
    IsRightSeqCompact (restrictDist C d) univ := by
  intro u _
  obtain ⟨φ, hφ, x, hxC, hconv⟩ := hK (fun i ↦ (u i).1) (fun i ↦ (u i).2)
  exact ⟨φ, hφ, ⟨x, hxC⟩, trivial, hconv⟩

/-- The quartic Bregman divergence $D_4(x, y) = \frac{1}{4} x^4 - \frac{1}{4} y^4 - y^3 (x - y)$ on
$\mathbb{R}$, serving as a canonical smooth non-symmetric non-triangular distance function from
information geometry. -/
noncomputable def realQuarticBregman (x y : ℝ) : ℝ :=
  NormedSpace.bregmanDist 4 x y

theorem realQuarticBregman_def (x y : ℝ) :
    realQuarticBregman x y = NormedSpace.bregmanDist 4 x y := rfl

theorem realQuarticBregman_eq (x y : ℝ) :
    realQuarticBregman x y = x ^ 4 / 4 - y ^ 4 / 4 - y ^ 3 * (x - y) := by
  rw [realQuarticBregman_def, NormedSpace.bregmanDist_def, InnerProductSpace.dualityMapP_apply]
  simp only [Real.norm_eq_abs, Real.inner_apply]
  have hy2 : |y| ^ ((4 : ℝ) - 2) = y ^ 2 := by norm_num
  have hx4 : |x| ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) x
  have hy4 : |y| ^ (4 : ℝ) = y ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) y
  rw [hx4, hy4, hy2]
  ring

theorem quarter_fourth_le_realQuarticBregman (x y : ℝ) :
    (x - y) ^ 4 / 16 ≤ realQuarticBregman x y := by
  rw [realQuarticBregman_eq]
  have hid : (x ^ 4 / 4 - y ^ 4 / 4 - y ^ 3 * (x - y)) - (x - y) ^ 4 / 16 =
      (x - y) ^ 2 * (3 * (x + 5 / 3 * y) ^ 2 + 8 / 3 * y ^ 2) / 16 := by ring
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + 5 / 3 * y), sq_nonneg y]

/-- `realQuarticBregman` is a genuine distance function on $\mathbb{R}$. -/
theorem isDistanceFunction_realQuarticBregman : IsDistanceFunction realQuarticBregman :=
  ⟨fun x y ↦ NormedSpace.bregmanDist_nonneg (by norm_num : (1 : ℝ) < 4) x y,
   fun _ _ ↦ NormedSpace.bregmanDist_eq_zero_iff (by norm_num : (1 : ℝ) < 4)⟩

/-- `realQuarticBregman` is non-symmetric ($D_4(0, 1) = 3/4 \ne 1/4 = D_4(1, 0)$). -/
theorem not_symm_realQuarticBregman :
    ¬ ∀ x y : ℝ, realQuarticBregman x y = realQuarticBregman y x := by
  intro h
  have h01 := h 0 1
  rw [realQuarticBregman_eq, realQuarticBregman_eq] at h01
  norm_num at h01

/-- `realQuarticBregman` violates the triangle inequality ($D_4(2, 0) = 4 > 3 = D_4(2, 1) +
D_4(1, 0)$). -/
theorem not_triangle_realQuarticBregman :
    ¬ ∀ x y z : ℝ,
      realQuarticBregman x z ≤ realQuarticBregman x y + realQuarticBregman y z := by
  intro h
  have h210 := h 2 1 0
  rw [realQuarticBregman_eq, realQuarticBregman_eq, realQuarticBregman_eq] at h210
  norm_num at h210

/-- Right `realQuarticBregman`-convergence on $\mathbb{R}$ coincides with Euclidean convergence. -/
theorem rightConvergesTo_realQuarticBregman_iff {u : ℕ → ℝ} {x : ℝ} :
    RightConvergesTo realQuarticBregman u x ↔ Tendsto u atTop (𝓝 x) := by
  constructor
  · intro hu
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε ^ 4 / 16) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : realQuarticBregman x (u n) < ε ^ 4 / 16 := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (isDistanceFunction_realQuarticBregman.nonneg x (u n))] at hd
    have hpow : |u n - x| ^ 4 < ε ^ 4 := by
      have hle := quarter_fourth_le_realQuarticBregman x (u n)
      have habs : |u n - x| ^ 4 = (x - u n) ^ 4 := by
        rw [abs_sub_comm]; exact Even.pow_abs (by decide) (x - u n)
      linarith
    rw [Real.dist_eq]
    by_contra hge
    push Not at hge
    linarith [pow_le_pow_left₀ hε.le hge 4]
  · intro hu
    have hcont : Continuous (fun y : ℝ ↦ realQuarticBregman x y) :=
      NormedSpace.continuous_bregmanDist_right (by norm_num : (1 : ℝ) < 4) x
    have hlim := (hcont.tendsto x).comp hu
    rwa [isDistanceFunction_realQuarticBregman.self x] at hlim

/-- `realQuarticBregman` is right Hausdorff on $\mathbb{R}$. -/
theorem isRightHausdorff_realQuarticBregman : IsRightHausdorff realQuarticBregman :=
  fun _ _ _ hx hy ↦ tendsto_nhds_unique
    (rightConvergesTo_realQuarticBregman_iff.mp hx)
    (rightConvergesTo_realQuarticBregman_iff.mp hy)

/-- `realQuarticBregman` is right complete on $\mathbb{R}$. -/
theorem isRightComplete_realQuarticBregman : IsRightComplete realQuarticBregman := by
  intro u hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := isRightCauchySeq_iff_eps.mp hu ((ε / 2) ^ 4 / 16) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have bound_step : ∀ k ≥ N, dist (u k) (u N) < ε / 2 := by
      intro k hk
      have hlt := hN N le_rfl k hk
      have hle := quarter_fourth_le_realQuarticBregman (u k) (u N)
      have habs : |u k - u N| ^ 4 = (u k - u N) ^ 4 := Even.pow_abs (by decide) _
      rw [Real.dist_eq]
      by_contra hge
      push Not at hge
      linarith [pow_le_pow_left₀ (by positivity) hge 4]
    calc dist (u m) (u n)
        ≤ dist (u m) (u N) + dist (u n) (u N) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (bound_step m hm) (bound_step n hn)
      _ = ε := add_halves ε
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨x, rightConvergesTo_realQuarticBregman_iff.mpr hx⟩

/-- `realQuarticBregman` is jointly right sequentially continuous on $\mathbb{R}$. -/
theorem isJointlyRightSeqContinuous_realQuarticBregman :
    IsJointlyRightSeqContinuous realQuarticBregman := by
  intro u v x y hu hv
  have hu' := rightConvergesTo_realQuarticBregman_iff.mp hu
  have hv' := rightConvergesTo_realQuarticBregman_iff.mp hv
  have hcont : Continuous (fun p : ℝ × ℝ ↦ realQuarticBregman p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ realQuarticBregman p.1 p.2) =
        fun p : ℝ × ℝ ↦ p.1 ^ 4 / 4 - p.2 ^ 4 / 4 - p.2 ^ 3 * (p.1 - p.2) := by
      ext p; exact realQuarticBregman_eq p.1 p.2
    rw [hfun]; fun_prop
  exact (hcont.tendsto (x, y)).comp (hu'.prodMk_nhds hv')

/-- `realQuarticBregman` is separately right sequentially continuous on $\mathbb{R}$. -/
theorem isSeparatelyRightSeqContinuous_realQuarticBregman :
    IsSeparatelyRightSeqContinuous realQuarticBregman :=
  isJointlyRightSeqContinuous_realQuarticBregman.isSeparatelyRightSeqContinuous
    isDistanceFunction_realQuarticBregman

/-- `realQuarticBregman` is separately right sequentially lower semicontinuous on $\mathbb{R}$. -/
theorem isSeparatelyRightSeqLSC_realQuarticBregman :
    IsSeparatelyRightSeqLSC realQuarticBregman :=
  isSeparatelyRightSeqContinuous_realQuarticBregman.isSeparatelyRightSeqLSC

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ is right sequentially compact under
`realQuarticBregman`. -/
theorem isRightSeqCompact_Icc_realQuarticBregman :
    IsRightSeqCompact realQuarticBregman (Icc (0 : ℝ) 1) := by
  intro u hu
  obtain ⟨x, hx, φ, hφ, hconv⟩ := isCompact_Icc.tendsto_subseq hu
  exact ⟨φ, hφ, x, hx, rightConvergesTo_realQuarticBregman_iff.mpr hconv⟩

end SymmetrizationAndBenchmarks

end Papers.arxiv_2504_20575
