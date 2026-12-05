module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "A sequence of compact
   metric spaces and an isometric embedding into the Gromov-Hausdorff space", arXiv:2507.07449,
   https://arxiv.org/abs/2507.07449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_07449/README.md.
-/

public import Papers.arxiv_2507_07449.Preliminaries

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Sequences

/-!
# The Ordinal Metric Sum Space $\mathfrak{S}_r(X)$

This module formalizes the Section 3 construction $\mathfrak{S}_r(X)$ of Takuma Byakuno's
preprint *A sequence of compact metric spaces and an isometric embedding into the Gromov-Hausdorff
space* (`arXiv:2507.07449`), assembling a countable sequence of compact metric spaces
$X = (X_n)_{n \in \mathbb{N}}$ with $X_n \in \mathcal{B}_{\le r_n}$ together with three
distinguished one-point spaces at indices $0$, $\omega$, and $\omega + 1$ into a single compact
metric space of prescribed diameter $36 \sum_{n=0}^{\infty} r_n - 3 r_0$.

- `SumFiber`: the fiber type at each index $\alpha \in \text{SumIndex}$, assigning `PUnit` at
  `.zero`, `.omega`, `.omegaSucc` and `(X n).Rep` at `.nat n`, equipped with `MetricSpace`,
  `CompactSpace`, and `Nonempty` instances as well as the explicit fiber metric `fiberDist`.
- `SumSpace`: the disjoint union $\bigsqcup_{\alpha} \text{SumFiber } X\,\alpha$ parameterized by
  a positive summable sequence `r : ℕ → ℝ` and a sequence `X : ℕ → GHSpace` satisfying
  `∀ n, X n ∈ ghBall (r n)`, equipped with its metric space structure extending the fiber metrics
  and placing distinct fibers at distance $|\text{cumSum } r\,\alpha - \text{cumSum } r\,\beta|$.
- `sumFiberIncl` and `isometry_sumFiberIncl`: the canonical isometric embedding of each fiber
  into `SumSpace`.
- `instCompactSpaceSumSpace`: sequential compactness and `CompactSpace` for `SumSpace`.
- `diam_sumSpace`, `ghDiam_toGHSpace_sumSpace`, and `toGHSpace_sumSpace_mem_ghSphere`: exact
  diameter computation showing $\mathrm{diam}(\mathfrak{S}_r(X)) = 36 c - 3 r_0$.

## Main declarations

- `Papers.arxiv_2507_07449.SumFiber`, `Papers.arxiv_2507_07449.fiberDist`,
  `Papers.arxiv_2507_07449.fiberDist_le_r`
- `Papers.arxiv_2507_07449.SumSpace`, `Papers.arxiv_2507_07449.SumSpace.ext`
- `Papers.arxiv_2507_07449.instNonemptySumSpace`,
  `Papers.arxiv_2507_07449.instMetricSpaceSumSpace`,
  `Papers.arxiv_2507_07449.instCompactSpaceSumSpace`
- `Papers.arxiv_2507_07449.dist_same_idx`, `Papers.arxiv_2507_07449.dist_ne_idx`,
  `Papers.arxiv_2507_07449.dist_nat_same`, `Papers.arxiv_2507_07449.dist_zero_omegaSucc`,
  `Papers.arxiv_2507_07449.dist_zero_nat`, `Papers.arxiv_2507_07449.dist_omega_omegaSucc`
- `Papers.arxiv_2507_07449.sumFiberIncl`, `Papers.arxiv_2507_07449.isometry_sumFiberIncl`
- `Papers.arxiv_2507_07449.diam_sumSpace`,
  `Papers.arxiv_2507_07449.ghDiam_toGHSpace_sumSpace`,
  `Papers.arxiv_2507_07449.toGHSpace_sumSpace_mem_ghSphere`

## Source correspondence

In `CP_GHBs2GHBs.tex` (`arXiv:2507.07449`):
- Section 3 (lines 222–237, construction of $\mathfrak{S}_r(X) = \bigsqcup_{\lambda \in \Lambda}
  X_\lambda$ and its metric $d_X$): `SumFiber`, `fiberDist`, `SumSpace`,
  `instMetricSpaceSumSpace`, `sumFiberIncl`, `isometry_sumFiberIncl`.
- Section 3 (lines 239–243, compactness and $\mathfrak{S}_r(X) \in \mathcal{B}_{36c - 3r_1}$):
  `instCompactSpaceSumSpace`, `diam_sumSpace`, `ghDiam_toGHSpace_sumSpace`,
  `toGHSpace_sumSpace_mem_ghSphere`.

## Formalization Notes

None in the part of Section 3 formalized by this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_07449

open Filter Function GromovHausdorff Metric Set
open scoped Topology

/-! ### Fibers `SumFiber` and Internal Metric `fiberDist` -/

section SumFiber

/-- The fiber type at index `α : SumIndex` in the ordinal sum construction: the one-point space
`PUnit` at `.zero`, `.omega`, and `.omegaSucc`, and the canonical compact metric representative
`(X n).Rep` at `.nat n`. -/
def SumFiber (X : ℕ → GHSpace) : SumIndex → Type
  | .zero => PUnit
  | .nat n => (X n).Rep
  | .omega => PUnit
  | .omegaSucc => PUnit

/-- Every fiber `SumFiber X α` is nonempty. -/
instance instNonemptySumFiber (X : ℕ → GHSpace) (α : SumIndex) : Nonempty (SumFiber X α) := by
  cases α with
  | zero => exact ⟨PUnit.unit⟩
  | nat n => exact inferInstanceAs (Nonempty (X n).Rep)
  | omega => exact ⟨PUnit.unit⟩
  | omegaSucc => exact ⟨PUnit.unit⟩

/-- The `.zero` fiber `SumFiber X .zero` is a subsingleton. -/
instance instSubsingletonSumFiberZero (X : ℕ → GHSpace) : Subsingleton (SumFiber X .zero) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The `.omega` fiber `SumFiber X .omega` is a subsingleton. -/
instance instSubsingletonSumFiberOmega (X : ℕ → GHSpace) : Subsingleton (SumFiber X .omega) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The `.omegaSucc` fiber `SumFiber X .omegaSucc` is a subsingleton. -/
instance instSubsingletonSumFiberOmegaSucc (X : ℕ → GHSpace) :
    Subsingleton (SumFiber X .omegaSucc) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Metric space structure on each fiber `SumFiber X α`, inherited from `PUnit` or `(X n).Rep`. -/
noncomputable instance instMetricSpaceSumFiber (X : ℕ → GHSpace) :
    (α : SumIndex) → MetricSpace (SumFiber X α)
  | .zero => inferInstanceAs (MetricSpace PUnit)
  | .nat n => inferInstanceAs (MetricSpace (X n).Rep)
  | .omega => inferInstanceAs (MetricSpace PUnit)
  | .omegaSucc => inferInstanceAs (MetricSpace PUnit)

/-- Every fiber `SumFiber X α` is compact. -/
instance instCompactSpaceSumFiber (X : ℕ → GHSpace) (α : SumIndex) :
    CompactSpace (SumFiber X α) := by
  cases α with
  | zero => exact inferInstanceAs (CompactSpace PUnit)
  | nat n => exact inferInstanceAs (CompactSpace (X n).Rep)
  | omega => exact inferInstanceAs (CompactSpace PUnit)
  | omegaSucc => exact inferInstanceAs (CompactSpace PUnit)

/-- Internal metric distance on each fiber `SumFiber X α`: zero on the one-point fibers
`.zero`, `.omega`, and `.omegaSucc`, and the fiber distance at `.nat n`. -/
noncomputable def fiberDist {X : ℕ → GHSpace} :
    {α : SumIndex} → SumFiber X α → SumFiber X α → ℝ
  | .zero, _, _ => 0
  | .nat _, x, y => dist x y
  | .omega, _, _ => 0
  | .omegaSucc, _, _ => 0

/-- On the `.zero` fiber, `fiberDist` is `0`. -/
@[simp, grind =]
lemma fiberDist_zero (X : ℕ → GHSpace) (x y : SumFiber X .zero) :
    fiberDist (X := X) (α := .zero) x y = 0 :=
  rfl

/-- On the `.nat n` fiber, `fiberDist` equals `dist` on `SumFiber X (.nat n)`. -/
@[simp, grind =]
lemma fiberDist_nat (X : ℕ → GHSpace) (n : ℕ) (x y : SumFiber X (.nat n)) :
    fiberDist (X := X) (α := .nat n) x y = dist x y :=
  rfl

/-- On the `.omega` fiber, `fiberDist` is `0`. -/
@[simp, grind =]
lemma fiberDist_omega (X : ℕ → GHSpace) (x y : SumFiber X .omega) :
    fiberDist (X := X) (α := .omega) x y = 0 :=
  rfl

/-- On the `.omegaSucc` fiber, `fiberDist` is `0`. -/
@[simp, grind =]
lemma fiberDist_omegaSucc (X : ℕ → GHSpace) (x y : SumFiber X .omegaSucc) :
    fiberDist (X := X) (α := .omegaSucc) x y = 0 :=
  rfl

/-- On any fiber `SumFiber X α`, `dist` coincides with `fiberDist`. -/
lemma dist_sumFiber_eq_fiberDist {X : ℕ → GHSpace} {α : SumIndex} (x y : SumFiber X α) :
    dist x y = fiberDist x y := by
  cases α <;> rfl

/-- Distance on the `.zero` fiber `SumFiber X .zero` is `0`. -/
@[simp]
lemma dist_sumFiber_zero (X : ℕ → GHSpace) (x y : SumFiber X .zero) :
    dist x y = 0 :=
  rfl

/-- Distance on the `.omega` fiber `SumFiber X .omega` is `0`. -/
@[simp]
lemma dist_sumFiber_omega (X : ℕ → GHSpace) (x y : SumFiber X .omega) :
    dist x y = 0 :=
  rfl

/-- Distance on the `.omegaSucc` fiber `SumFiber X .omegaSucc` is `0`. -/
@[simp]
lemma dist_sumFiber_omegaSucc (X : ℕ → GHSpace) (x y : SumFiber X .omegaSucc) :
    dist x y = 0 :=
  rfl

/-- Distance from a fiber point to itself under `fiberDist` is `0`. -/
@[simp]
lemma fiberDist_self {X : ℕ → GHSpace} {α : SumIndex} (x : SumFiber X α) :
    fiberDist x x = 0 := by
  cases α with
  | zero => rfl
  | nat _ => exact dist_self x
  | omega => rfl
  | omegaSucc => rfl

/-- `fiberDist` is always nonnegative. -/
lemma fiberDist_nonneg {X : ℕ → GHSpace} {α : SumIndex} (x y : SumFiber X α) :
    0 ≤ fiberDist x y := by
  cases α with
  | zero => exact le_rfl
  | nat _ => exact dist_nonneg
  | omega => exact le_rfl
  | omegaSucc => exact le_rfl

/-- `fiberDist` is symmetric. -/
lemma fiberDist_comm {X : ℕ → GHSpace} {α : SumIndex} (x y : SumFiber X α) :
    fiberDist x y = fiberDist y x := by
  cases α with
  | zero => rfl
  | nat _ => exact dist_comm x y
  | omega => rfl
  | omegaSucc => rfl

/-- `fiberDist` satisfies the triangle inequality. -/
lemma fiberDist_triangle {X : ℕ → GHSpace} {α : SumIndex} (x y z : SumFiber X α) :
    fiberDist x z ≤ fiberDist x y + fiberDist y z := by
  cases α with
  | zero => simp
  | nat _ => exact dist_triangle x y z
  | omega => simp
  | omegaSucc => simp

/-- Points at zero `fiberDist` are equal. -/
lemma eq_of_fiberDist_eq_zero {X : ℕ → GHSpace} {α : SumIndex} {x y : SumFiber X α}
    (h : fiberDist x y = 0) : x = y := by
  cases α with
  | zero => exact Subsingleton.elim x y
  | nat _ => exact eq_of_dist_eq_zero h
  | omega => exact Subsingleton.elim x y
  | omegaSucc => exact Subsingleton.elim x y

/-- The metric diameter of the fiber `SumFiber X (.nat n)` equals `ghDiam (X n)`. -/
@[simp]
lemma diam_sumFiber_nat (X : ℕ → GHSpace) (n : ℕ) :
    Metric.diam (univ : Set (SumFiber X (.nat n))) = ghDiam (X n) :=
  rfl

/-- Pairwise distance inside `SumFiber X (.nat n)` is bounded above by `ghDiam (X n)`. -/
lemma fiberDist_le_ghDiam {X : ℕ → GHSpace} {n : ℕ} (x y : SumFiber X (.nat n)) :
    fiberDist (X := X) (α := .nat n) x y ≤ ghDiam (X n) := by
  rw [fiberDist_nat, ← diam_sumFiber_nat]
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)

/-- When `X n ∈ ghBall (r n)`, pairwise distance inside `SumFiber X (.nat n)` is bounded above
by `r n`. -/
lemma fiberDist_le_r {X : ℕ → GHSpace} {r : ℕ → ℝ} {n : ℕ} (hXn : X n ∈ ghBall (r n))
    (x y : SumFiber X (.nat n)) :
    fiberDist (X := X) (α := .nat n) x y ≤ r n :=
  (fiberDist_le_ghDiam x y).trans (mem_ghBall_iff.1 hXn)

/-- When `r` is positive and summable and `X n ∈ ghBall (r n)`, `fiberDist` on any fiber is
bounded above by `∑' k, r k`. -/
lemma fiberDist_le_tsum {X : ℕ → GHSpace} {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (hX : ∀ n, X n ∈ ghBall (r n)) {α : SumIndex}
    (x y : SumFiber X α) :
    fiberDist x y ≤ ∑' k, r k := by
  have htsum_nn : 0 ≤ ∑' k, r k := tsum_nonneg fun k ↦ (hr_pos k).le
  cases α with
  | zero => exact htsum_nn
  | nat n =>
    exact (fiberDist_le_r (hX n) x y).trans (hr_sum.le_tsum n fun k _ ↦ (hr_pos k).le)
  | omega => exact htsum_nn
  | omegaSucc => exact htsum_nn

end SumFiber

/-! ### The Ordinal Metric Sum Space `SumSpace` -/

section SumSpace

/-- The ordinal metric sum $\mathfrak{S}_r(X)$ of a sequence `X : ℕ → GHSpace` bounded in
diameter by `r : ℕ → ℝ` (`X n ∈ ghBall (r n)`), indexed by `SumIndex` together with three
one-point fibers at `.zero`, `.omega`, and `.omegaSucc`. -/
structure SumSpace {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (X : ℕ → GHSpace) (hX : ∀ n, X n ∈ ghBall (r n)) : Type where
  /-- The ordinal component index of the point. -/
  idx : SumIndex
  /-- The point within the corresponding fiber `SumFiber X idx`. -/
  pt : SumFiber X idx

variable {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
  {X : ℕ → GHSpace} {hX : ∀ n, X n ∈ ghBall (r n)}

/-- Extensionality for `SumSpace`: two points with equal index and `HEq` fiber points are
equal. -/
@[ext]
theorem SumSpace.ext {x y : SumSpace hr_pos hr_sum X hX}
    (hidx : x.idx = y.idx) (hpt : HEq x.pt y.pt) : x = y := by
  rcases x with ⟨α, u⟩
  rcases y with ⟨β, v⟩
  dsimp only at hidx hpt
  subst hidx
  cases hpt
  rfl

/-- Same-index extensionality for `SumSpace`. -/
theorem SumSpace.ext_same {α : SumIndex} {u v : SumFiber X α}
    (h : u = v) : (⟨α, u⟩ : SumSpace hr_pos hr_sum X hX) = ⟨α, v⟩ :=
  congrArg (SumSpace.mk α) h

/-- Injectivity of `SumSpace.mk α` within a fixed fiber `α`. -/
theorem SumSpace.mk_inj {α : SumIndex} {u v : SumFiber X α} :
    (⟨α, u⟩ : SumSpace hr_pos hr_sum X hX) = ⟨α, v⟩ ↔ u = v := by
  refine ⟨fun h ↦ ?_, SumSpace.ext_same⟩
  have hpt : HEq u v := (SumSpace.ext_iff.1 h).2
  exact eq_of_heq hpt

/-- Eta expansion for `SumSpace`. -/
@[simp]
theorem SumSpace.eta (x : SumSpace hr_pos hr_sum X hX) :
    (⟨x.idx, x.pt⟩ : SumSpace hr_pos hr_sum X hX) = x :=
  rfl

/-- The unique point in the `.zero` fiber of `SumSpace`. -/
def zeroPt (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (X : ℕ → GHSpace) (hX : ∀ n, X n ∈ ghBall (r n)) :
    SumSpace hr_pos hr_sum X hX :=
  ⟨.zero, PUnit.unit⟩

/-- The unique point in the `.omega` fiber of `SumSpace`. -/
def omegaPt (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (X : ℕ → GHSpace) (hX : ∀ n, X n ∈ ghBall (r n)) :
    SumSpace hr_pos hr_sum X hX :=
  ⟨.omega, PUnit.unit⟩

/-- The unique point in the `.omegaSucc` fiber of `SumSpace`. -/
def omegaSuccPt (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (X : ℕ → GHSpace) (hX : ∀ n, X n ∈ ghBall (r n)) :
    SumSpace hr_pos hr_sum X hX :=
  ⟨.omegaSucc, PUnit.unit⟩

/-- The index of `zeroPt` is `.zero`. -/
@[simp]
lemma idx_zeroPt : (zeroPt hr_pos hr_sum X hX).idx = .zero :=
  rfl

/-- The index of `omegaPt` is `.omega`. -/
@[simp]
lemma idx_omegaPt : (omegaPt hr_pos hr_sum X hX).idx = .omega :=
  rfl

/-- The index of `omegaSuccPt` is `.omegaSucc`. -/
@[simp]
lemma idx_omegaSuccPt : (omegaSuccPt hr_pos hr_sum X hX).idx = .omegaSucc :=
  rfl

/-- Any point of `SumSpace` at index `.zero` equals `zeroPt`. -/
lemma eq_zeroPt_of_idx_eq_zero {x : SumSpace hr_pos hr_sum X hX} (hx : x.idx = .zero) :
    x = zeroPt hr_pos hr_sum X hX := by
  rcases x with ⟨α, u⟩
  dsimp only at hx
  subst hx
  exact SumSpace.ext_same (Subsingleton.elim u PUnit.unit)

/-- Any point of `SumSpace` at index `.omega` equals `omegaPt`. -/
lemma eq_omegaPt_of_idx_eq_omega {x : SumSpace hr_pos hr_sum X hX} (hx : x.idx = .omega) :
    x = omegaPt hr_pos hr_sum X hX := by
  rcases x with ⟨α, u⟩
  dsimp only at hx
  subst hx
  exact SumSpace.ext_same (Subsingleton.elim u PUnit.unit)

/-- Any point of `SumSpace` at index `.omegaSucc` equals `omegaSuccPt`. -/
lemma eq_omegaSuccPt_of_idx_eq_omegaSucc {x : SumSpace hr_pos hr_sum X hX}
    (hx : x.idx = .omegaSucc) :
    x = omegaSuccPt hr_pos hr_sum X hX := by
  rcases x with ⟨α, u⟩
  dsimp only at hx
  subst hx
  exact SumSpace.ext_same (Subsingleton.elim u PUnit.unit)

/-- `SumSpace` is nonempty, witnessed by `zeroPt`. -/
instance instNonemptySumSpace : Nonempty (SumSpace hr_pos hr_sum X hX) :=
  ⟨zeroPt hr_pos hr_sum X hX⟩

private lemma fiberDist_le_two_mul_abs_cumSum_sub
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    {X : ℕ → GHSpace} (hX : ∀ n, X n ∈ ghBall (r n))
    {α β : SumIndex} (hαβ : α ≠ β) (u w : SumFiber X α) :
    fiberDist u w ≤ 2 * |cumSum r α - cumSum r β| := by
  cases α with
  | zero =>
    rw [fiberDist_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  | nat n =>
    have h1 : fiberDist u w ≤ r n := fiberDist_le_r (hX n) u w
    have h2 : 3 * r n ≤ |cumSum r (.nat n) - cumSum r β| :=
      cumSum_gap_ge_three_mul hr_pos hr_sum n hαβ.symm
    have hpos : 0 < r n := hr_pos n
    linarith
  | omega =>
    rw [fiberDist_omega]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  | omegaSucc =>
    rw [fiberDist_omegaSucc]
    exact mul_nonneg (by norm_num) (abs_nonneg _)

/-- The metric space structure on `SumSpace hr_pos hr_sum X hX`: distance coincides with
`fiberDist` within each fiber and with `|cumSum r x.idx - cumSum r y.idx|` across distinct
indices. -/
noncomputable instance instMetricSpaceSumSpace :
    MetricSpace (SumSpace hr_pos hr_sum X hX) where
  dist x y :=
    if h : x.idx = y.idx then
      fiberDist x.pt (h ▸ y.pt)
    else
      |cumSum r x.idx - cumSum r y.idx|
  dist_self x := by
    split_ifs with h
    · exact fiberDist_self _
    · exact False.elim (h rfl)
  dist_comm x y := by
    rcases x with ⟨α, u⟩
    rcases y with ⟨β, v⟩
    split_ifs with h1 h2 h2
    · dsimp only at h1
      subst h1
      exact fiberDist_comm u v
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · exact abs_sub_comm _ _
  dist_triangle x y z := by
    rcases x with ⟨α, u⟩
    rcases y with ⟨β, v⟩
    rcases z with ⟨γ, w⟩
    split_ifs with hαγ hαβ hβγ hβγ hαβ hβγ hβγ
    · dsimp only at hαγ hαβ hβγ
      subst hαβ
      subst hβγ
      exact fiberDist_triangle u v w
    · exact False.elim (hβγ (hαβ.symm.trans hαγ))
    · exact False.elim (hαβ (hαγ.trans hβγ.symm))
    · dsimp only at hαγ
      subst hαγ
      have habs : |cumSum r β - cumSum r α| = |cumSum r α - cumSum r β| := abs_sub_comm _ _
      rw [habs]
      linarith [fiberDist_le_two_mul_abs_cumSum_sub hr_pos hr_sum hX hαβ u w]
    · exact False.elim (hαγ (hαβ.trans hβγ))
    · dsimp only at hαβ
      subst hαβ
      linarith [fiberDist_nonneg u v]
    · dsimp only at hβγ
      subst hβγ
      linarith [fiberDist_nonneg v w]
    · exact abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} hxy := by
    rcases x with ⟨α, u⟩
    rcases y with ⟨β, v⟩
    split_ifs at hxy with h
    · dsimp only at h
      subst h
      exact SumSpace.ext_same (eq_of_fiberDist_eq_zero hxy)
    · have hcum : cumSum r α = cumSum r β := sub_eq_zero.1 (abs_eq_zero.1 hxy)
      exact False.elim (h ((cumSum_strictMono hr_pos hr_sum).injective hcum))

/-- Definitional formula for distance on `SumSpace`. -/
lemma dist_sumSpace_def (x y : SumSpace hr_pos hr_sum X hX) :
    dist x y =
      if h : x.idx = y.idx then
        fiberDist x.pt (h ▸ y.pt)
      else
        |cumSum r x.idx - cumSum r y.idx| :=
  rfl

/-- Distance between two points in the same fiber `α` of `SumSpace` equals `fiberDist`. -/
@[simp, grind =]
theorem dist_same_idx {α : SumIndex} (x y : SumFiber X α) :
    dist (⟨α, x⟩ : SumSpace hr_pos hr_sum X hX) ⟨α, y⟩ = fiberDist x y := by
  rw [dist_sumSpace_def]
  exact dite_eq_left rfl

/-- Distance between two points of `SumSpace` with equal index equals `fiberDist` after
transporting along the index equality. -/
theorem dist_eq_fiberDist_of_idx_eq {x y : SumSpace hr_pos hr_sum X hX} (h : x.idx = y.idx) :
    dist x y = fiberDist x.pt (h ▸ y.pt) := by
  rw [dist_sumSpace_def]
  exact dite_eq_left h

/-- Distance between two points of `SumSpace` in distinct fibers equals
`|cumSum r x.idx - cumSum r y.idx|`. -/
theorem dist_ne_idx {x y : SumSpace hr_pos hr_sum X hX} (h : x.idx ≠ y.idx) :
    dist x y = |cumSum r x.idx - cumSum r y.idx| := by
  rw [dist_sumSpace_def]
  exact dite_eq_right h

/-- Distance between `⟨α, x⟩` and `⟨β, y⟩` when `α ≠ β`. -/
theorem dist_mk_ne {α β : SumIndex} (h : α ≠ β) (x : SumFiber X α) (y : SumFiber X β) :
    dist (⟨α, x⟩ : SumSpace hr_pos hr_sum X hX) ⟨β, y⟩ = |cumSum r α - cumSum r β| :=
  dist_ne_idx h

/-- Distance between two points of `SumSpace` with `x.idx < y.idx` equals
`cumSum r y.idx - cumSum r x.idx`. -/
theorem dist_of_idx_lt {x y : SumSpace hr_pos hr_sum X hX} (h : x.idx < y.idx) :
    dist x y = cumSum r y.idx - cumSum r x.idx := by
  rw [dist_ne_idx h.ne, abs_sub_comm,
    abs_of_pos (sub_pos.2 (cumSum_strictMono hr_pos hr_sum h))]

/-- Within the `.nat n` fiber, distance in `SumSpace` coincides with `dist` on `(X n).Rep`. -/
theorem dist_nat_same (n : ℕ) (x y : (X n).Rep) :
    dist (⟨.nat n, x⟩ : SumSpace hr_pos hr_sum X hX) ⟨.nat n, y⟩ = dist x y :=
  (dist_same_idx (α := .nat n) x y).trans (fiberDist_nat X n x y)

/-- Distance between the `.zero` fiber and the `.omegaSucc` fiber equals
`36 * (∑' n, r n) - 3 * r 0`. -/
@[simp, grind =]
theorem dist_zero_omegaSucc (p₀ : SumFiber X .zero) (p₁ : SumFiber X .omegaSucc) :
    dist (⟨.zero, p₀⟩ : SumSpace hr_pos hr_sum X hX) ⟨.omegaSucc, p₁⟩ =
      36 * (∑' n, r n) - 3 * r 0 := by
  rw [dist_of_idx_lt (zero_lt_omega.trans omega_lt_omegaSucc)]
  simp

/-- Distance between the `.zero` fiber and the `.omega` fiber equals
`12 * (∑' n, r n) - 3 * r 0`. -/
@[simp, grind =]
theorem dist_zero_omega (p₀ : SumFiber X .zero) (p₁ : SumFiber X .omega) :
    dist (⟨.zero, p₀⟩ : SumSpace hr_pos hr_sum X hX) ⟨.omega, p₁⟩ =
      12 * (∑' n, r n) - 3 * r 0 := by
  rw [dist_of_idx_lt zero_lt_omega]
  simp

/-- Distance between the `.zero` fiber and a point in the `.nat n` fiber equals
`cumSum r (.nat n)`. -/
@[simp, grind =]
theorem dist_zero_nat (n : ℕ) (p₀ : SumFiber X .zero) (x : (X n).Rep) :
    dist (⟨.zero, p₀⟩ : SumSpace hr_pos hr_sum X hX) ⟨.nat n, x⟩ = cumSum r (.nat n) := by
  rw [dist_of_idx_lt (zero_lt_nat n), cumSum_zero, sub_zero]

/-- Distance between the `.omega` fiber and the `.omegaSucc` fiber equals `24 * (∑' n, r n)`. -/
@[simp, grind =]
theorem dist_omega_omegaSucc (p₀ : SumFiber X .omega) (p₁ : SumFiber X .omegaSucc) :
    dist (⟨.omega, p₀⟩ : SumSpace hr_pos hr_sum X hX) ⟨.omegaSucc, p₁⟩ =
      24 * (∑' n, r n) := by
  rw [dist_of_idx_lt omega_lt_omegaSucc, cumSum_omegaSucc, cumSum_omega]
  ring

/-- Distance between a point in the `.nat n` fiber and the `.omega` fiber equals
`12 * (∑' k, r k) - 3 * r 0 - cumSum r (.nat n)`. -/
theorem dist_nat_omega (n : ℕ) (x : (X n).Rep) (p₁ : SumFiber X .omega) :
    dist (⟨.nat n, x⟩ : SumSpace hr_pos hr_sum X hX) ⟨.omega, p₁⟩ =
      12 * (∑' k, r k) - 3 * r 0 - cumSum r (.nat n) := by
  rw [dist_of_idx_lt (nat_lt_omega n), cumSum_omega]

/-- Distance between a point in the `.nat n` fiber and the `.omegaSucc` fiber equals
`36 * (∑' k, r k) - 3 * r 0 - cumSum r (.nat n)`. -/
theorem dist_nat_omegaSucc (n : ℕ) (x : (X n).Rep) (p₁ : SumFiber X .omegaSucc) :
    dist (⟨.nat n, x⟩ : SumSpace hr_pos hr_sum X hX) ⟨.omegaSucc, p₁⟩ =
      36 * (∑' k, r k) - 3 * r 0 - cumSum r (.nat n) := by
  rw [dist_of_idx_lt ((nat_lt_omega n).trans omega_lt_omegaSucc), cumSum_omegaSucc]

/-- Distance between points in distinct `.nat` fibers `.nat m` and `.nat n`. -/
theorem dist_nat_ne {m n : ℕ} (hmn : m ≠ n) (x : (X m).Rep) (y : (X n).Rep) :
    dist (⟨.nat m, x⟩ : SumSpace hr_pos hr_sum X hX) ⟨.nat n, y⟩ =
      |cumSum r (.nat m) - cumSum r (.nat n)| :=
  dist_mk_ne (fun h ↦ hmn (SumIndex.nat.inj h)) x y

/-- Any two points in `SumSpace` with indices strictly below `.omega` have distance at most
`12 * (∑' n, r n) - 3 * r 0`. -/
lemma dist_le_omega_of_idx_lt_omega {x y : SumSpace hr_pos hr_sum X hX}
    (hx : x.idx < .omega) (hy : y.idx < .omega) :
    dist x y ≤ 12 * (∑' n, r n) - 3 * r 0 := by
  have hmono := cumSum_strictMono hr_pos hr_sum
  have hr0_le : r 0 ≤ ∑' n, r n := hr_sum.le_tsum 0 fun k _ ↦ (hr_pos k).le
  have htsum_nn : 0 ≤ ∑' n, r n := tsum_nonneg fun k ↦ (hr_pos k).le
  by_cases hxy : x.idx = y.idx
  · rw [dist_eq_fiberDist_of_idx_eq hxy]
    have htsum := fiberDist_le_tsum hr_pos hr_sum hX x.pt (hxy ▸ y.pt)
    linarith
  · rw [dist_ne_idx hxy]
    have hx0 : 0 ≤ cumSum r x.idx :=
      (cumSum_zero r).symm.trans_le (hmono.monotone (bot_le : .zero ≤ x.idx))
    have hy0 : 0 ≤ cumSum r y.idx :=
      (cumSum_zero r).symm.trans_le (hmono.monotone (bot_le : .zero ≤ y.idx))
    have hxω : cumSum r x.idx ≤ 12 * (∑' n, r n) - 3 * r 0 :=
      (hmono hx).le.trans_eq (cumSum_omega r)
    have hyω : cumSum r y.idx ≤ 12 * (∑' n, r n) - 3 * r 0 :=
      (hmono hy).le.trans_eq (cumSum_omega r)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Any two points in `SumSpace` with positive indices (`SumIndex.zero < ·`) have distance at
most `30 * (∑' n, r n) - 3 * r 0`. -/
lemma dist_le_of_zero_lt_idx {x y : SumSpace hr_pos hr_sum X hX}
    (hx : .zero < x.idx) (hy : .zero < y.idx) :
    dist x y ≤ 30 * (∑' n, r n) - 3 * r 0 := by
  have hmono := cumSum_strictMono hr_pos hr_sum
  have hr0_le : r 0 ≤ ∑' n, r n := hr_sum.le_tsum 0 fun k _ ↦ (hr_pos k).le
  have htsum_pos : 0 < ∑' n, r n := hr_sum.tsum_pos (fun k ↦ (hr_pos k).le) 0 (hr_pos 0)
  have hnat0_le : ∀ α : SumIndex, .zero < α → SumIndex.nat 0 ≤ α := fun α hα ↦ by
    cases α with
    | zero => exact (lt_irrefl _ hα).elim
    | nat n => exact nat_le_nat_iff.2 (Nat.zero_le n)
    | omega => exact (nat_lt_omega 0).le
    | omegaSucc => exact ((nat_lt_omega 0).trans omega_lt_omegaSucc).le
  by_cases hxy : x.idx = y.idx
  · rw [dist_eq_fiberDist_of_idx_eq hxy]
    have htsum := fiberDist_le_tsum hr_pos hr_sum hX x.pt (hxy ▸ y.pt)
    linarith
  · rw [dist_ne_idx hxy]
    have hxlo : 6 * (∑' n, r n) ≤ cumSum r x.idx :=
      (cumSum_nat_zero r).symm.trans_le (hmono.monotone (hnat0_le x.idx hx))
    have hylo : 6 * (∑' n, r n) ≤ cumSum r y.idx :=
      (cumSum_nat_zero r).symm.trans_le (hmono.monotone (hnat0_le y.idx hy))
    have hxhi : cumSum r x.idx ≤ 36 * (∑' n, r n) - 3 * r 0 :=
      (cumSum_le_omegaSucc hr_pos hr_sum x.idx).trans_eq (cumSum_omegaSucc r)
    have hyhi : cumSum r y.idx ≤ 36 * (∑' n, r n) - 3 * r 0 :=
      (cumSum_le_omegaSucc hr_pos hr_sum y.idx).trans_eq (cumSum_omegaSucc r)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Distance gap from `zeroPt`: if `y.idx ≠ .nat k`, then the distances from `zeroPt` to
`⟨.nat k, x⟩` and to `y` differ by at least `3 * r k`. -/
lemma dist_zeroPt_gap_nat (k : ℕ) (x : (X k).Rep) {y : SumSpace hr_pos hr_sum X hX}
    (hy : y.idx ≠ .nat k) :
    3 * r k ≤
      |dist (zeroPt hr_pos hr_sum X hX) ⟨.nat k, x⟩ - dist (zeroPt hr_pos hr_sum X hX) y| := by
  have hleft : dist (zeroPt hr_pos hr_sum X hX) ⟨.nat k, x⟩ = cumSum r (.nat k) :=
    dist_zero_nat k PUnit.unit x
  have hright : dist (zeroPt hr_pos hr_sum X hX) y = cumSum r y.idx := by
    by_cases hy0 : y.idx = .zero
    · rw [hy0, cumSum_zero, eq_zeroPt_of_idx_eq_zero hy0, dist_self]
    · have hlt : (zeroPt hr_pos hr_sum X hX).idx < y.idx :=
        lt_of_le_of_ne bot_le (fun h ↦ hy0 h.symm)
      rw [dist_of_idx_lt hlt, idx_zeroPt, cumSum_zero, sub_zero]
  rw [hleft, hright]
  exact cumSum_gap_ge_three_mul hr_pos hr_sum k hy

/-- Every pairwise distance in `SumSpace` is bounded above by `36 * (∑' n, r n) - 3 * r 0`. -/
lemma dist_le_cumSum_omegaSucc (x y : SumSpace hr_pos hr_sum X hX) :
    dist x y ≤ 36 * (∑' n, r n) - 3 * r 0 := by
  have hmono := cumSum_strictMono hr_pos hr_sum
  have hr0_le : r 0 ≤ ∑' n, r n := hr_sum.le_tsum 0 fun k _ ↦ (hr_pos k).le
  have htsum_nn : 0 ≤ ∑' n, r n := tsum_nonneg fun k ↦ (hr_pos k).le
  by_cases hxy : x.idx = y.idx
  · rw [dist_eq_fiberDist_of_idx_eq hxy]
    have htsum := fiberDist_le_tsum hr_pos hr_sum hX x.pt (hxy ▸ y.pt)
    linarith
  · rw [dist_ne_idx hxy]
    have hx0 : 0 ≤ cumSum r x.idx :=
      (cumSum_zero r).symm.trans_le (hmono.monotone (bot_le : .zero ≤ x.idx))
    have hy0 : 0 ≤ cumSum r y.idx :=
      (cumSum_zero r).symm.trans_le (hmono.monotone (bot_le : .zero ≤ y.idx))
    have hxhi : cumSum r x.idx ≤ 36 * (∑' n, r n) - 3 * r 0 :=
      (cumSum_le_omegaSucc hr_pos hr_sum x.idx).trans_eq (cumSum_omegaSucc r)
    have hyhi : cumSum r y.idx ≤ 36 * (∑' n, r n) - 3 * r 0 :=
      (cumSum_le_omegaSucc hr_pos hr_sum y.idx).trans_eq (cumSum_omegaSucc r)
    exact abs_le.2 ⟨by linarith, by linarith⟩

end SumSpace

/-! ### Isometric Fiber Inclusions -/

section FiberInclusion

variable {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
  {X : ℕ → GHSpace} {hX : ∀ n, X n ∈ ghBall (r n)}

/-- Canonical inclusion of the fiber `SumFiber X α` into `SumSpace hr_pos hr_sum X hX`. -/
def sumFiberIncl {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (X : ℕ → GHSpace) (hX : ∀ n, X n ∈ ghBall (r n)) (α : SumIndex) :
    SumFiber X α → SumSpace hr_pos hr_sum X hX :=
  fun x ↦ ⟨α, x⟩

/-- Definitional application lemma for `sumFiberIncl`. -/
@[simp, grind =]
lemma sumFiberIncl_apply (α : SumIndex) (x : SumFiber X α) :
    sumFiberIncl hr_pos hr_sum X hX α x = ⟨α, x⟩ :=
  rfl

/-- The index of `sumFiberIncl hr_pos hr_sum X hX α x` is `α`. -/
lemma idx_sumFiberIncl (α : SumIndex) (x : SumFiber X α) :
    (sumFiberIncl hr_pos hr_sum X hX α x).idx = α :=
  rfl

/-- Each fiber inclusion `sumFiberIncl hr_pos hr_sum X hX α` is an isometry. -/
theorem isometry_sumFiberIncl (α : SumIndex) :
    Isometry (sumFiberIncl hr_pos hr_sum X hX α) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [sumFiberIncl_apply, sumFiberIncl_apply, dist_same_idx, dist_sumFiber_eq_fiberDist]

/-- Each fiber inclusion `sumFiberIncl hr_pos hr_sum X hX α` is injective. -/
lemma sumFiberIncl_injective (α : SumIndex) :
    Injective (sumFiberIncl hr_pos hr_sum X hX α) :=
  (isometry_sumFiberIncl α).injective

/-- Each fiber inclusion `sumFiberIncl hr_pos hr_sum X hX α` is continuous. -/
lemma continuous_sumFiberIncl (α : SumIndex) :
    Continuous (sumFiberIncl hr_pos hr_sum X hX α) :=
  (isometry_sumFiberIncl α).continuous

/-- The range of `sumFiberIncl hr_pos hr_sum X hX α` is the set of points with index `α`. -/
lemma range_sumFiberIncl_eq (α : SumIndex) :
    range (sumFiberIncl hr_pos hr_sum X hX α) = {y : SumSpace hr_pos hr_sum X hX | y.idx = α} := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    rfl
  · rcases y with ⟨β, u⟩
    subst hy
    exact ⟨u, rfl⟩

/-- The range of each fiber inclusion `sumFiberIncl hr_pos hr_sum X hX α` is closed. -/
lemma isClosed_range_sumFiberIncl (α : SumIndex) :
    IsClosed (range (sumFiberIncl hr_pos hr_sum X hX α)) :=
  (isCompact_range (continuous_sumFiberIncl α)).isClosed

end FiberInclusion

/-! ### Compactness and Diameter of `SumSpace` -/

section CompactnessAndDiameter

variable {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
  {X : ℕ → GHSpace} {hX : ∀ n, X n ∈ ghBall (r n)}

private lemma tendsto_subseq_of_frequently_idx_eq
    (u : ℕ → SumSpace hr_pos hr_sum X hX) {α : SumIndex}
    (hfreq : ∃ᶠ k in atTop, (u k).idx = α) :
    ∃ z ∈ (univ : Set (SumSpace hr_pos hr_sum X hX)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z) := by
  obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extraction_of_frequently_atTop hfreq
  let v : ℕ → SumFiber X α := fun j ↦ (hψ_eq j) ▸ (u (ψ j)).pt
  have hv_incl : ∀ j, sumFiberIncl hr_pos hr_sum X hX α (v j) = u (ψ j) := fun j ↦ by
    apply SumSpace.ext (hψ_eq j).symm
    cases hψ_eq j
    exact HEq.rfl
  obtain ⟨z₀, -, η, hη_mono, hη_tend⟩ :=
    (isCompact_univ (X := SumFiber X α)).isSeqCompact (fun j ↦ mem_univ (v j))
  refine ⟨sumFiberIncl hr_pos hr_sum X hX α z₀, mem_univ _, ψ ∘ η, hψ_mono.comp hη_mono, ?_⟩
  have hcomp : u ∘ (ψ ∘ η) = sumFiberIncl hr_pos hr_sum X hX α ∘ (v ∘ η) := by
    funext j
    exact (hv_incl (η j)).symm
  rw [hcomp]
  exact ((continuous_sumFiberIncl α).continuousAt.tendsto).comp hη_tend

private lemma tendsto_omega_of_eventually_idx_ne
    (u : ℕ → SumSpace hr_pos hr_sum X hX)
    (hev : ∀ α : SumIndex, ∀ᶠ k in atTop, (u k).idx ≠ α) :
    Tendsto u atTop (𝓝 (omegaPt hr_pos hr_sum X hX)) := by
  rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun m ↦ |cumSum r (.nat m) - cumSum r .omega|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m ↦ cumSum r (.nat m) - cumSum r .omega) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_cumSum_nat hr_sum).sub (tendsto_const_nhds (x := cumSum r .omega))
    simpa only [abs_zero] using hsub.abs
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  have hfin : ∀ᶠ k in atTop,
      (u k).idx ≠ .zero ∧ (u k).idx ≠ .omega ∧ (u k).idx ≠ .omegaSucc ∧
        ∀ m ∈ Finset.range N, (u k).idx ≠ .nat m := by
    refine (hev .zero).and ((hev .omega).and ((hev .omegaSucc).and ?_))
    exact Filter.eventually_all_finset (Finset.range N) |>.mpr fun m _ ↦ hev (.nat m)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hfin
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hk0, hkω, hkωs, hkn⟩ := hK k hk
  have hidx_nat : ∃ m : ℕ, N ≤ m ∧ (u k).idx = .nat m := by
    cases hidx : (u k).idx with
    | zero => exact (hk0 hidx).elim
    | nat m =>
      refine ⟨m, ?_, rfl⟩
      by_contra hlt
      exact hkn m (Finset.mem_range.2 (lt_of_not_ge hlt)) hidx
    | omega => exact (hkω hidx).elim
    | omegaSucc => exact (hkωs hidx).elim
  obtain ⟨m, hmN, hkm⟩ := hidx_nat
  have hdist_eq : dist (u k) (omegaPt hr_pos hr_sum X hX) =
      |cumSum r (.nat m) - cumSum r .omega| := by
    have hne_ω : (u k).idx ≠ (omegaPt hr_pos hr_sum X hX).idx := by
      rw [hkm, idx_omegaPt]
      exact fun h ↦ by cases h
    rw [dist_ne_idx hne_ω, hkm, idx_omegaPt]
  have hm_lt := hN m hmN
  rw [Real.dist_eq, sub_zero, abs_abs] at hm_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hdist_eq]
  exact hm_lt

/-- The universal set in `SumSpace hr_pos hr_sum X hX` is sequentially compact. -/
theorem isSeqCompact_univ_sumSpace :
    IsSeqCompact (univ : Set (SumSpace hr_pos hr_sum X hX)) := by
  intro u _
  by_cases hfreq : ∃ α : SumIndex, ∃ᶠ k in atTop, (u k).idx = α
  · obtain ⟨α, hα⟩ := hfreq
    exact tendsto_subseq_of_frequently_idx_eq u hα
  · push Not at hfreq
    exact ⟨omegaPt hr_pos hr_sum X hX, mem_univ _, id, strictMono_id,
      tendsto_omega_of_eventually_idx_ne u hfreq⟩

/-- `SumSpace hr_pos hr_sum X hX` is compact. -/
instance instCompactSpaceSumSpace : CompactSpace (SumSpace hr_pos hr_sum X hX) := by
  rw [← isCompact_univ_iff]
  exact isSeqCompact_univ_sumSpace.isCompact

/-- The metric diameter of `SumSpace hr_pos hr_sum X hX` equals
`36 * (∑' n, r n) - 3 * r 0`. -/
@[simp, grind =]
theorem diam_sumSpace :
    Metric.diam (univ : Set (SumSpace hr_pos hr_sum X hX)) = 36 * (∑' n, r n) - 3 * r 0 := by
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le ?_ fun x _ y _ ↦ dist_le_cumSum_omegaSucc x y
    rw [← dist_zero_omegaSucc (hr_pos := hr_pos) (hr_sum := hr_sum) (X := X) (hX := hX)
      PUnit.unit PUnit.unit]
    exact dist_nonneg
  · rw [← dist_zero_omegaSucc (hr_pos := hr_pos) (hr_sum := hr_sum) (X := X) (hX := hX)
      PUnit.unit PUnit.unit]
    exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

/-- The Gromov–Hausdorff diameter of `toGHSpace (SumSpace hr_pos hr_sum X hX)` equals
`36 * (∑' n, r n) - 3 * r 0`. -/
theorem ghDiam_toGHSpace_sumSpace :
    ghDiam (toGHSpace (SumSpace hr_pos hr_sum X hX)) = 36 * (∑' n, r n) - 3 * r 0 := by
  rw [ghDiam_toGHSpace, diam_sumSpace]

/-- The class `toGHSpace (SumSpace hr_pos hr_sum X hX)` lies on the Gromov–Hausdorff sphere of
diameter `36 * (∑' n, r n) - 3 * r 0`. -/
theorem toGHSpace_sumSpace_mem_ghSphere :
    toGHSpace (SumSpace hr_pos hr_sum X hX) ∈ ghSphere (36 * (∑' n, r n) - 3 * r 0) := by
  rw [mem_ghSphere_iff, ghDiam_toGHSpace_sumSpace]

end CompactnessAndDiameter

end Papers.arxiv_2507_07449
