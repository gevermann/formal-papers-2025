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

public import Papers.arxiv_2507_07449.SumSpace

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Isometric Embedding of $\ell^\infty$ Products of Gromov–Hausdorff Balls

This module formalizes the main isometric embedding theorem of Takuma Byakuno's preprint
*A sequence of compact metric spaces and an isometric embedding into the Gromov-Hausdorff space*
(`arXiv:2507.07449`): for any positive summable sequence $r : \mathbb{N} \to \mathbb{R}$ with
sum $c = \sum_{n=0}^{\infty} r_n$, the $\ell^\infty$ product
$\prod_{n=0}^{\infty} \mathcal{B}_{\le r_n}$ of Gromov–Hausdorff balls embeds isometrically into
the Gromov–Hausdorff sphere $\mathcal{B}_{36c - 3r_0}$ via the ordinal metric sum construction
`SumSpace`. (Here $0$-based indexing `r 0` corresponds to $r_1$ in the source preprint.)

- `ProdGHBall`: the type of sequences `X : ℕ → GHSpace` satisfying `X n ∈ ghBall (r n)`,
  equipped with its nonemptiness witness (the constant one-point sequence `toGHSpace PUnit`) and
  the $\ell^\infty$ supremum metric `dist X Y = ⨆ n : ℕ, dist (X.seq n) (Y.seq n)`.
- `exists_nat_dist_eq_dist`: attainment of the supremum distance `dist X Y` at some coordinate
  index $K \in \mathbb{N}$, derived from $r_n \to 0$.
- `sumMap` and `sumMapSphere`: the embedding sending `X : ProdGHBall hr_pos hr_sum` to
  `toGHSpace (SumSpace hr_pos hr_sum X.seq X.mem_ball)`, valued in `GHSpace` and in the sphere
  `ghSphere (36 * (∑' n, r n) - 3 * r 0)`.
- `dist_sumMap_le_dist`, `dist_le_dist_sumMap`, `dist_sumMap_eq`, `isometry_sumMap`, and
  `isometry_sumMapSphere`: the two-sided distance equality proving that `sumMap` and
  `sumMapSphere` are isometric embeddings.

## Main declarations

- `Papers.arxiv_2507_07449.ProdGHBall`
- `Papers.arxiv_2507_07449.instNonemptyProdGHBall`
- `Papers.arxiv_2507_07449.instMetricSpaceProdGHBall`
- `Papers.arxiv_2507_07449.dist_prodGHBall_def`,
  `Papers.arxiv_2507_07449.bddAbove_dist_seq`,
  `Papers.arxiv_2507_07449.dist_seq_le_dist`,
  `Papers.arxiv_2507_07449.dist_prodGHBall_le_tsum`,
  `Papers.arxiv_2507_07449.exists_nat_dist_eq_dist`
- `Papers.arxiv_2507_07449.sumMap`, `Papers.arxiv_2507_07449.sumMap_mem_ghSphere`,
  `Papers.arxiv_2507_07449.sumMapSphere`
- `Papers.arxiv_2507_07449.dist_sumMap_le_dist`,
  `Papers.arxiv_2507_07449.dist_le_dist_sumMap`,
  `Papers.arxiv_2507_07449.dist_sumMap_eq`,
  `Papers.arxiv_2507_07449.dist_sumMap_eq_iSup`,
  `Papers.arxiv_2507_07449.exists_nat_dist_sumMap_eq`,
  `Papers.arxiv_2507_07449.isometry_sumMap`,
  `Papers.arxiv_2507_07449.isometry_sumMapSphere`

## Source correspondence

In `CP_GHBs2GHBs.tex` (`arXiv:2507.07449`):
- Section 1 (statement of the main embedding of $\prod_{n=1}^{\infty} \mathcal{B}_{\le r_n}$ into
  $\mathcal{B}_{36c - 3r_1}$, indexed here from $0$ with $r_0$ in place of $r_1$) and Section 3
  (upper bound via fiberwise correspondences, attainment $S = d_{\mathrm{GH}}(X_K, Y_K)$,
  anchor-point rigidity for $y_0, y_\omega, y_{\omega+1}$, fiber preservation at $K$, and
  isometry of $\mathfrak{S}_r$): `ProdGHBall`, `exists_nat_dist_eq_dist`, `sumMap`,
  `sumMap_mem_ghSphere`, `sumMapSphere`, `dist_sumMap_le_dist`, `dist_le_dist_sumMap`,
  `dist_sumMap_eq`, `dist_sumMap_eq_iSup`, `exists_nat_dist_sumMap_eq`, `isometry_sumMap`,
  `isometry_sumMapSphere`.

## Formalization Notes

The main theorem statement holds as written. In the Section 3 proof ruling out
$y_0 \in Y_{\omega+1}, y_{\omega+1} \in Y_0$, the source omits the subcase
$y_\omega \in Y_{\omega+1}$ (and writes $y_0 \in Y_\delta$ for $y_\omega \in Y_\delta$ and strict
inequality $<$ at $\delta = \omega$). This module supplies the missing $y_\omega \in Y_{\omega+1}$
contradiction via $|d_X(p_0, p_\omega) - d_Y(y_0, y_\omega)| < 2c$.
-/

@[expose] public section

namespace Papers.arxiv_2507_07449

open Filter Function GromovHausdorff Metric Set
open scoped Topology

/-! ### The $\ell^\infty$ Product `ProdGHBall` -/

section ProdGHBall

/-- The $\ell^\infty$ product $\prod_{n=0}^{\infty} \mathcal{B}_{\le r_n}$ of Gromov–Hausdorff
balls associated with a positive summable sequence `r : ℕ → ℝ`. -/
@[ext]
structure ProdGHBall {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r) : Type where
  /-- The underlying sequence of classes in `GromovHausdorff.GHSpace`. -/
  seq : ℕ → GHSpace
  /-- Diameter constraint placing each `seq n` inside `ghBall (r n)`. -/
  mem_ball : ∀ n, seq n ∈ ghBall (r n)

/-- Eta expansion for `ProdGHBall`. -/
@[simp]
theorem ProdGHBall.eta {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    (X : ProdGHBall hr_pos hr_sum) :
    (⟨X.seq, X.mem_ball⟩ : ProdGHBall hr_pos hr_sum) = X :=
  rfl

/-- `ProdGHBall hr_pos hr_sum` is nonempty, witnessed by the constant sequence of the one-point
space `toGHSpace PUnit`. -/
instance instNonemptyProdGHBall {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r) :
    Nonempty (ProdGHBall hr_pos hr_sum) :=
  ⟨⟨fun _ ↦ toGHSpace PUnit.{1}, fun n ↦ punit_mem_ghBall (hr_pos n).le⟩⟩

section Bounds

variable {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}

/-- Componentwise distance in `ProdGHBall hr_pos hr_sum` is bounded above by `(1 / 2) * r n`. -/
lemma dist_seq_le_half_r (X Y : ProdGHBall hr_pos hr_sum) (n : ℕ) :
    dist (X.seq n) (Y.seq n) ≤ (1 / 2) * r n := by
  rw [dist_ghDist]
  have hle := ghDist_le_half_max_diam (X.seq n).Rep (Y.seq n).Rep
  have hX : Metric.diam (univ : Set (X.seq n).Rep) ≤ r n := mem_ghBall_iff.1 (X.mem_ball n)
  have hY : Metric.diam (univ : Set (Y.seq n).Rep) ≤ r n := mem_ghBall_iff.1 (Y.mem_ball n)
  exact hle.trans (mul_le_mul_of_nonneg_left (max_le hX hY) (by norm_num))

/-- Componentwise distance in `ProdGHBall hr_pos hr_sum` is bounded above by `r n`. -/
lemma dist_seq_le_r (X Y : ProdGHBall hr_pos hr_sum) (n : ℕ) :
    dist (X.seq n) (Y.seq n) ≤ r n := by
  have hhalf := dist_seq_le_half_r X Y n
  have hrn : 0 < r n := hr_pos n
  linarith

/-- Componentwise distance in `ProdGHBall hr_pos hr_sum` is bounded above by `∑' k, r k`. -/
lemma dist_seq_le_tsum (X Y : ProdGHBall hr_pos hr_sum) (n : ℕ) :
    dist (X.seq n) (Y.seq n) ≤ ∑' k, r k :=
  (dist_seq_le_r X Y n).trans (hr_sum.le_tsum n fun k _ ↦ (hr_pos k).le)

/-- The set of coordinate distances `{dist (X.seq n) (Y.seq n) | n : ℕ}` is bounded above. -/
lemma bddAbove_dist_seq (X Y : ProdGHBall hr_pos hr_sum) :
    BddAbove (range fun n : ℕ ↦ dist (X.seq n) (Y.seq n)) := by
  refine ⟨∑' k, r k, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact dist_seq_le_tsum X Y n

end Bounds

/-- The $\ell^\infty$ (supremum) metric space structure on `ProdGHBall hr_pos hr_sum`. -/
noncomputable instance instMetricSpaceProdGHBall {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) : MetricSpace (ProdGHBall hr_pos hr_sum) where
  dist X Y := ⨆ n : ℕ, dist (X.seq n) (Y.seq n)
  dist_self X := by simp only [dist_self, ciSup_const]
  dist_comm X Y := by simp only [dist_comm]
  dist_triangle X Y Z := by
    refine ciSup_le fun n ↦ ?_
    exact (dist_triangle (X.seq n) (Y.seq n) (Z.seq n)).trans
      (add_le_add (le_ciSup (bddAbove_dist_seq X Y) n) (le_ciSup (bddAbove_dist_seq Y Z) n))
  eq_of_dist_eq_zero {X Y} hXY := by
    apply ProdGHBall.ext
    funext n
    apply eq_of_dist_eq_zero
    have h0 : dist (X.seq n) (Y.seq n) ≤ ⨆ m : ℕ, dist (X.seq m) (Y.seq m) :=
      le_ciSup (bddAbove_dist_seq X Y) n
    exact le_antisymm (h0.trans_eq hXY) dist_nonneg

section MetricLemmas

variable {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}

/-- Definitional formula for the $\ell^\infty$ distance on `ProdGHBall hr_pos hr_sum`. -/
lemma dist_prodGHBall_def (X Y : ProdGHBall hr_pos hr_sum) :
    dist X Y = ⨆ n : ℕ, dist (X.seq n) (Y.seq n) :=
  rfl

/-- Every coordinate distance `dist (X.seq n) (Y.seq n)` is bounded above by `dist X Y`. -/
lemma dist_seq_le_dist (X Y : ProdGHBall hr_pos hr_sum) (n : ℕ) :
    dist (X.seq n) (Y.seq n) ≤ dist X Y := by
  rw [dist_prodGHBall_def]
  exact le_ciSup (bddAbove_dist_seq X Y) n

/-- The $\ell^\infty$ distance `dist X Y` on `ProdGHBall hr_pos hr_sum` is at most `∑' n, r n`. -/
lemma dist_prodGHBall_le_tsum (X Y : ProdGHBall hr_pos hr_sum) :
    dist X Y ≤ ∑' n, r n := by
  rw [dist_prodGHBall_def]
  exact ciSup_le fun n ↦ dist_seq_le_tsum X Y n

/-- The $\ell^\infty$ distance `dist X Y` on `ProdGHBall hr_pos hr_sum` is attained at some
coordinate index `K : ℕ`. -/
theorem exists_nat_dist_eq_dist (X Y : ProdGHBall hr_pos hr_sum) :
    ∃ K : ℕ, dist X Y = dist (X.seq K) (Y.seq K) := by
  by_cases hXY : X = Y
  · subst hXY
    exact ⟨0, by simp⟩
  · have hS_pos : 0 < dist X Y := dist_pos.2 hXY
    have h_ev : ∀ᶠ n in atTop, r n < dist X Y / 2 :=
      hr_sum.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hS_pos))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h_ev
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    obtain ⟨K, -, hK_max⟩ :=
      Finset.exists_max_image (Finset.range (N + 1)) (fun n ↦ dist (X.seq n) (Y.seq n)) hne
    refine ⟨K, le_antisymm ?_ (dist_seq_le_dist X Y K)⟩
    rw [dist_prodGHBall_def]
    have h_ub :
        ∀ n, dist (X.seq n) (Y.seq n) ≤ max (dist X Y / 2) (dist (X.seq K) (Y.seq K)) :=
      fun n ↦ by
        by_cases hn : n < N + 1
        · exact le_max_of_le_right (hK_max n (Finset.mem_range.2 hn))
        · have hle : dist (X.seq n) (Y.seq n) < dist X Y / 2 :=
            (dist_seq_le_r X Y n).trans_lt (hN n (by omega))
          exact le_max_of_le_left hle.le
    have hsup := ciSup_le h_ub
    rcases le_max_iff.1 (by rwa [← dist_prodGHBall_def] at hsup) with hhalf | hK
    · exfalso; linarith
    · exact hK

end MetricLemmas

end ProdGHBall

/-! ### The Embedding Maps `sumMap` and `sumMapSphere` -/

section SumMap

/-- The embedding sending a sequence `X` in `ProdGHBall hr_pos hr_sum` to the Gromov–Hausdorff
class of its ordinal metric sum `SumSpace hr_pos hr_sum X.seq X.mem_ball`. -/
noncomputable def sumMap {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (X : ProdGHBall hr_pos hr_sum) : GHSpace :=
  toGHSpace (SumSpace hr_pos hr_sum X.seq X.mem_ball)

/-- Definitional formula for `sumMap`. -/
lemma sumMap_def {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    (X : ProdGHBall hr_pos hr_sum) :
    sumMap hr_pos hr_sum X = toGHSpace (SumSpace hr_pos hr_sum X.seq X.mem_ball) :=
  rfl

/-- Every image `sumMap hr_pos hr_sum X` lies on the Gromov–Hausdorff sphere of diameter
`36 * (∑' n, r n) - 3 * r 0`. -/
theorem sumMap_mem_ghSphere {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    (X : ProdGHBall hr_pos hr_sum) :
    sumMap hr_pos hr_sum X ∈ ghSphere (36 * (∑' n, r n) - 3 * r 0) :=
  toGHSpace_sumSpace_mem_ghSphere

/-- The Gromov–Hausdorff diameter of `sumMap hr_pos hr_sum X` equals
`36 * (∑' n, r n) - 3 * r 0`. -/
@[simp, grind =]
theorem ghDiam_sumMap {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    (X : ProdGHBall hr_pos hr_sum) :
    ghDiam (sumMap hr_pos hr_sum X) = 36 * (∑' n, r n) - 3 * r 0 :=
  ghDiam_toGHSpace_sumSpace

/-- The sphere-valued restriction of `sumMap`, taking `ProdGHBall hr_pos hr_sum` into
`ghSphere (36 * (∑' n, r n) - 3 * r 0)`. -/
noncomputable def sumMapSphere {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r) :
    ProdGHBall hr_pos hr_sum → ghSphere (36 * (∑' n, r n) - 3 * r 0) :=
  fun X ↦ ⟨sumMap hr_pos hr_sum X, sumMap_mem_ghSphere X⟩

/-- Coercion of `sumMapSphere hr_pos hr_sum X` to `GHSpace` equals `sumMap hr_pos hr_sum X`. -/
@[simp, grind =]
lemma coe_sumMapSphere {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}
    (X : ProdGHBall hr_pos hr_sum) :
    (sumMapSphere hr_pos hr_sum X : GHSpace) = sumMap hr_pos hr_sum X :=
  rfl

end SumMap

/-! ### Isometric Embedding Theorem -/

section IsometricEmbedding

variable {r : ℕ → ℝ} {hr_pos : ∀ n, 0 < r n} {hr_sum : Summable r}

/-- Upper distance bound: `dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) ≤ dist X Y`. -/
theorem dist_sumMap_le_dist (X Y : ProdGHBall hr_pos hr_sum) :
    dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) ≤ dist X Y := by
  classical
  change ghDist (SumSpace hr_pos hr_sum X.seq X.mem_ball)
      (SumSpace hr_pos hr_sum Y.seq Y.mem_ball) ≤ dist X Y
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hex : ∀ n : ℕ, ∃ R_n : Set ((X.seq n).Rep × (Y.seq n).Rep),
      IsMetricCorrespondence R_n ∧ correspondenceDistortion R_n < 2 * (dist X Y + δ) := by
    intro n
    set A := correspondenceDistortion ''
      {R : Set ((X.seq n).Rep × (Y.seq n).Rep) | IsMetricCorrespondence R}
    have hA_ne : A.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
    have hA_bdd : BddBelow A :=
      ⟨0, by rintro _ ⟨R, _, rfl⟩; exact correspondenceDistortion_nonneg R⟩
    have hlt : sInf A < 2 * (dist X Y + δ) := by
      have hgh : dist (X.seq n) (Y.seq n) = (1 / 2) * sInf A := by
        rw [dist_ghDist, ghDist_eq_half_sInf_correspondenceDistortion]
      have hle := dist_seq_le_dist X Y n
      linarith
    obtain ⟨_, ⟨R_n, hR_n, rfl⟩, hdis⟩ := (csInf_lt_iff hA_bdd hA_ne).1 hlt
    exact ⟨R_n, hR_n, hdis⟩
  choose R_nat hR_nat hdis_nat using hex
  let R_fib : ∀ α : SumIndex, Set (SumFiber X.seq α × SumFiber Y.seq α)
    | .zero => univ
    | .nat n => R_nat n
    | .omega => univ
    | .omegaSucc => univ
  let R : Set (SumSpace hr_pos hr_sum X.seq X.mem_ball ×
      SumSpace hr_pos hr_sum Y.seq Y.mem_ball) :=
    {p | ∃ (α : SumIndex) (x : SumFiber X.seq α) (y : SumFiber Y.seq α),
      p.1 = ⟨α, x⟩ ∧ p.2 = ⟨α, y⟩ ∧ (x, y) ∈ R_fib α}
  have hR_fib : ∀ α, IsMetricCorrespondence (R_fib α) := fun α ↦ by
    cases α with
    | zero => exact isMetricCorrespondence_univ
    | nat n => exact hR_nat n
    | omega => exact isMetricCorrespondence_univ
    | omegaSucc => exact isMetricCorrespondence_univ
  have hR : IsMetricCorrespondence R := by
    refine isMetricCorrespondence_iff.2 ⟨fun p₁ ↦ ?_, fun p₂ ↦ ?_⟩
    · rcases p₁ with ⟨α, x⟩
      obtain ⟨y, hxy⟩ := (isMetricCorrespondence_iff.1 (hR_fib α)).1 x
      exact ⟨⟨α, y⟩, α, x, y, rfl, rfl, hxy⟩
    · rcases p₂ with ⟨α, y⟩
      obtain ⟨x, hxy⟩ := (isMetricCorrespondence_iff.1 (hR_fib α)).2 y
      exact ⟨⟨α, x⟩, α, x, y, rfl, rfl, hxy⟩
  refine ghDist_le_of_isMetricCorrespondence hR fun p hp q hq ↦ ?_
  rcases hp with ⟨α, x₁, y₁, hp1, hp2, hpR⟩
  rcases hq with ⟨β, x₂, y₂, hq1, hq2, hqR⟩
  rw [hp1, hp2, hq1, hq2]
  by_cases hαβ : α = β
  · subst hαβ
    rw [dist_same_idx, dist_same_idx]
    cases α with
    | zero =>
      rw [fiberDist_zero, fiberDist_zero, sub_self, abs_zero]
      linarith [dist_nonneg (x := X) (y := Y)]
    | omega =>
      rw [fiberDist_omega, fiberDist_omega, sub_self, abs_zero]
      linarith [dist_nonneg (x := X) (y := Y)]
    | omegaSucc =>
      rw [fiberDist_omegaSucc, fiberDist_omegaSucc, sub_self, abs_zero]
      linarith [dist_nonneg (x := X) (y := Y)]
    | nat n =>
      rw [fiberDist_nat, fiberDist_nat]
      have hfin := correspondenceEDistortion_ne_top (R_nat n)
      exact (abs_dist_sub_le_correspondenceDistortion hfin hpR hqR).trans (hdis_nat n).le
  · rw [dist_mk_ne hαβ, dist_mk_ne hαβ, sub_self, abs_zero]
    linarith [dist_nonneg (x := X) (y := Y)]

private lemma sumIndex_le_omega_of_ne_omegaSucc {α : SumIndex} (hα : α ≠ .omegaSucc) :
    α ≤ .omega := by
  cases α with
  | zero => exact zero_lt_omega.le
  | nat n => exact (nat_lt_omega n).le
  | omega => exact le_rfl
  | omegaSucc => exact (hα rfl).elim

private lemma dist_zeroPt_le_omega_of_le_omega {X : ProdGHBall hr_pos hr_sum}
    {y : SumSpace hr_pos hr_sum X.seq X.mem_ball} (hy : y.idx ≤ .omega) :
    dist (zeroPt hr_pos hr_sum X.seq X.mem_ball) y ≤ 12 * (∑' n, r n) - 3 * r 0 := by
  have hr0_le : r 0 ≤ ∑' n, r n := hr_sum.le_tsum 0 fun k _ ↦ (hr_pos k).le
  have hc_nn : 0 ≤ ∑' n, r n := tsum_nonneg fun k ↦ (hr_pos k).le
  by_cases hy0 : y.idx = .zero
  · rw [eq_zeroPt_of_idx_eq_zero hy0, dist_self]
    linarith
  · have hlt : (zeroPt hr_pos hr_sum X.seq X.mem_ball).idx < y.idx :=
      lt_of_le_of_ne bot_le (fun h ↦ hy0 h.symm)
    rw [dist_of_idx_lt hlt, idx_zeroPt, cumSum_zero, sub_zero]
    exact ((cumSum_strictMono hr_pos hr_sum).monotone hy).trans_eq (cumSum_omega r)

private lemma idx_zero_and_omegaSucc_of_correspondence
    {X Y : ProdGHBall hr_pos hr_sum}
    {R : Set (SumSpace hr_pos hr_sum X.seq X.mem_ball ×
        SumSpace hr_pos hr_sum Y.seq Y.mem_ball)}
    (hR : IsMetricCorrespondence R)
    (hdis_c : correspondenceDistortion R < 2 * ∑' n, r n)
    {y₀ yω1 : SumSpace hr_pos hr_sum Y.seq Y.mem_ball}
    (hy₀ : (zeroPt hr_pos hr_sum X.seq X.mem_ball, y₀) ∈ R)
    (hyω1 : (omegaSuccPt hr_pos hr_sum X.seq X.mem_ball, yω1) ∈ R) :
    y₀.idx = .zero ∧ yω1.idx = .omegaSucc := by
  set c := ∑' n, r n
  have hr0_le : r 0 ≤ c := hr_sum.le_tsum 0 fun k _ ↦ (hr_pos k).le
  have hc_pos : 0 < c := hr_sum.tsum_pos (fun k ↦ (hr_pos k).le) 0 (hr_pos 0)
  have hfin := correspondenceEDistortion_ne_top R
  have hsub01 := (abs_dist_sub_le_correspondenceDistortion hfin hy₀ hyω1).trans_lt hdis_c
  have h01_eq : dist (zeroPt hr_pos hr_sum X.seq X.mem_ball)
      (omegaSuccPt hr_pos hr_sum X.seq X.mem_ball) = 36 * c - 3 * r 0 :=
    dist_zero_omegaSucc PUnit.unit PUnit.unit
  have hdist01 : 34 * c - 3 * r 0 < dist y₀ yω1 := by
    have h := (abs_lt.1 hsub01).2
    rw [h01_eq] at h
    linarith
  have hne : y₀.idx ≠ yω1.idx := by
    intro heq
    have hle : dist y₀ yω1 ≤ c := by
      rw [dist_eq_fiberDist_of_idx_eq heq]
      exact fiberDist_le_tsum hr_pos hr_sum Y.mem_ball y₀.pt (heq ▸ yω1.pt)
    linarith
  have h_top : y₀.idx = .omegaSucc ∨ yω1.idx = .omegaSucc := by
    by_contra hnot
    push Not at hnot
    have h0ω : y₀.idx ≤ .omega := sumIndex_le_omega_of_ne_omegaSucc hnot.1
    have h1ω : yω1.idx ≤ .omega := sumIndex_le_omega_of_ne_omegaSucc hnot.2
    have hmono := cumSum_strictMono hr_pos hr_sum
    have hx0 : 0 ≤ cumSum r y₀.idx :=
      (cumSum_zero r).symm.trans_le (hmono.monotone (bot_le : .zero ≤ y₀.idx))
    have hx1 : 0 ≤ cumSum r yω1.idx :=
      (cumSum_zero r).symm.trans_le (hmono.monotone (bot_le : .zero ≤ yω1.idx))
    have hy0ω : cumSum r y₀.idx ≤ 12 * c - 3 * r 0 :=
      (hmono.monotone h0ω).trans_eq (cumSum_omega r)
    have hy1ω : cumSum r yω1.idx ≤ 12 * c - 3 * r 0 :=
      (hmono.monotone h1ω).trans_eq (cumSum_omega r)
    have hle : dist y₀ yω1 ≤ 12 * c - 3 * r 0 := by
      rw [dist_ne_idx hne]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have h_bot : y₀.idx = .zero ∨ yω1.idx = .zero := by
    by_contra hnot
    push Not at hnot
    have h0pos : .zero < y₀.idx := lt_of_le_of_ne bot_le (Ne.symm hnot.1)
    have h1pos : .zero < yω1.idx := lt_of_le_of_ne bot_le (Ne.symm hnot.2)
    have hle : dist y₀ yω1 ≤ 30 * c - 3 * r 0 := dist_le_of_zero_lt_idx h0pos h1pos
    linarith
  rcases h_top with hy₀_top | hyω1_top
  · rcases h_bot with hy₀_bot | hyω1_bot
    · exfalso
      rw [hy₀_top] at hy₀_bot
      cases hy₀_bot
    · exfalso
      obtain ⟨yω, hyω⟩ :=
        (isMetricCorrespondence_iff.1 hR).1 (omegaPt hr_pos hr_sum X.seq X.mem_ball)
      by_cases hyω_top : yω.idx = .omegaSucc
      · have hy₀_eq : y₀ = omegaSuccPt hr_pos hr_sum Y.seq Y.mem_ball :=
          eq_omegaSuccPt_of_idx_eq_omegaSucc hy₀_top
        have hyω_eq : yω = omegaSuccPt hr_pos hr_sum Y.seq Y.mem_ball :=
          eq_omegaSuccPt_of_idx_eq_omegaSucc hyω_top
        have hsub0ω := (abs_dist_sub_le_correspondenceDistortion hfin hy₀ hyω).trans_lt hdis_c
        have h0ω_eq : dist (zeroPt hr_pos hr_sum X.seq X.mem_ball)
            (omegaPt hr_pos hr_sum X.seq X.mem_ball) = 12 * c - 3 * r 0 :=
          dist_zero_omega PUnit.unit PUnit.unit
        have hy0ω : dist y₀ yω = 0 := by rw [hy₀_eq, hyω_eq, dist_self]
        have h := (abs_lt.1 hsub0ω).2
        rw [h0ω_eq, hy0ω] at h
        linarith
      · have hyω_le : yω.idx ≤ .omega := sumIndex_le_omega_of_ne_omegaSucc hyω_top
        have hyω1_eq : yω1 = zeroPt hr_pos hr_sum Y.seq Y.mem_ball :=
          eq_zeroPt_of_idx_eq_zero hyω1_bot
        have hdist_le : dist yω yω1 ≤ 12 * c - 3 * r 0 := by
          rw [hyω1_eq, dist_comm]
          exact dist_zeroPt_le_omega_of_le_omega hyω_le
        have hsubω1 := (abs_dist_sub_le_correspondenceDistortion hfin hyω hyω1).trans_lt hdis_c
        have hω1_eq : dist (omegaPt hr_pos hr_sum X.seq X.mem_ball)
            (omegaSuccPt hr_pos hr_sum X.seq X.mem_ball) = 24 * c :=
          dist_omega_omegaSucc PUnit.unit PUnit.unit
        have h := (abs_lt.1 hsubω1).2
        rw [hω1_eq] at h
        linarith [hr_pos 0]
  · rcases h_bot with hy₀_bot | hyω1_bot
    · exact ⟨hy₀_bot, hyω1_top⟩
    · exfalso
      rw [hyω1_top] at hyω1_bot
      cases hyω1_bot

private lemma correspondence_zeroPt_mem
    {X Y : ProdGHBall hr_pos hr_sum}
    {R : Set (SumSpace hr_pos hr_sum X.seq X.mem_ball ×
        SumSpace hr_pos hr_sum Y.seq Y.mem_ball)}
    (hR : IsMetricCorrespondence R)
    (hdis_c : correspondenceDistortion R < 2 * ∑' n, r n) :
    (zeroPt hr_pos hr_sum X.seq X.mem_ball,
      zeroPt hr_pos hr_sum Y.seq Y.mem_ball) ∈ R := by
  obtain ⟨y₀, hy₀⟩ := (isMetricCorrespondence_iff.1 hR).1 (zeroPt hr_pos hr_sum X.seq X.mem_ball)
  obtain ⟨yω1, hyω1⟩ :=
    (isMetricCorrespondence_iff.1 hR).1 (omegaSuccPt hr_pos hr_sum X.seq X.mem_ball)
  have hidx := (idx_zero_and_omegaSucc_of_correspondence hR hdis_c hy₀ hyω1).1
  rwa [eq_zeroPt_of_idx_eq_zero hidx] at hy₀

private lemma correspondence_nat_idx_eq
    {X Y : ProdGHBall hr_pos hr_sum} (K : ℕ)
    {R : Set (SumSpace hr_pos hr_sum X.seq X.mem_ball ×
        SumSpace hr_pos hr_sum Y.seq Y.mem_ball)}
    (hR : IsMetricCorrespondence R)
    (hdis_c : correspondenceDistortion R < 2 * ∑' n, r n)
    (hdis_rk : correspondenceDistortion R < 3 * r K)
    (x : (X.seq K).Rep) (y : SumSpace hr_pos hr_sum Y.seq Y.mem_ball)
    (hxy : (⟨.nat K, x⟩, y) ∈ R) :
    y.idx = .nat K := by
  have hz := correspondence_zeroPt_mem hR hdis_c
  by_contra hy
  obtain ⟨x'⟩ := (inferInstance : Nonempty (Y.seq K).Rep)
  have h_eq : dist (zeroPt hr_pos hr_sum X.seq X.mem_ball) ⟨.nat K, x⟩ =
      dist (zeroPt hr_pos hr_sum Y.seq Y.mem_ball) ⟨.nat K, x'⟩ := by
    have h1 : dist (zeroPt hr_pos hr_sum X.seq X.mem_ball) ⟨.nat K, x⟩ = cumSum r (.nat K) :=
      dist_zero_nat K PUnit.unit x
    have h2 : dist (zeroPt hr_pos hr_sum Y.seq Y.mem_ball) ⟨.nat K, x'⟩ = cumSum r (.nat K) :=
      dist_zero_nat K PUnit.unit x'
    rw [h1, h2]
  have hgap := dist_zeroPt_gap_nat (hr_pos := hr_pos) (hr_sum := hr_sum)
    (X := Y.seq) (hX := Y.mem_ball) K x' hy
  rw [← h_eq] at hgap
  have hsub :=
    (abs_dist_sub_le_correspondenceDistortion (correspondenceEDistortion_ne_top R) hz hxy).trans_lt
      hdis_rk
  linarith

/-- Lower distance bound: `dist X Y ≤ dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y)`. -/
theorem dist_le_dist_sumMap (X Y : ProdGHBall hr_pos hr_sum) :
    dist X Y ≤ dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨K, hK⟩ := exists_nat_dist_eq_dist X Y
  set SX := SumSpace hr_pos hr_sum X.seq X.mem_ball
  set SY := SumSpace hr_pos hr_sum Y.seq Y.mem_ball
  set A := correspondenceDistortion '' {R : Set (SX × SY) | IsMetricCorrespondence R}
  have hA_ne : A.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hA_bdd : BddBelow A := ⟨0, by rintro _ ⟨R, _, rfl⟩; exact correspondenceDistortion_nonneg R⟩
  have hsInf_lt : sInf A < 2 * dist X Y := by
    have hgh : dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) = (1 / 2) * sInf A := by
      change ghDist SX SY = (1 / 2) * sInf A
      exact ghDist_eq_half_sInf_correspondenceDistortion
    linarith
  obtain ⟨_, ⟨R, hR, rfl⟩, hdis_lt⟩ := (csInf_lt_iff hA_bdd hA_ne).1 hsInf_lt
  have hdis_c : correspondenceDistortion R < 2 * ∑' n, r n :=
    hdis_lt.trans_le (mul_le_mul_of_nonneg_left (dist_prodGHBall_le_tsum X Y) (by norm_num))
  have hdis_rk : correspondenceDistortion R < 3 * r K := by
    have hle : dist X Y ≤ r K := hK ▸ dist_seq_le_r X Y K
    have hrK : 0 < r K := hr_pos K
    linarith
  have hR_swap : IsMetricCorrespondence (Prod.swap ⁻¹' R) := hR.swap
  have hdis_c_swap : correspondenceDistortion (Prod.swap ⁻¹' R) < 2 * ∑' n, r n := by
    simpa only [correspondenceDistortion_swap] using hdis_c
  have hdis_rk_swap : correspondenceDistortion (Prod.swap ⁻¹' R) < 3 * r K := by
    simpa only [correspondenceDistortion_swap] using hdis_rk
  let R_K : Set ((X.seq K).Rep × (Y.seq K).Rep) :=
    {p | (⟨.nat K, p.1⟩, ⟨.nat K, p.2⟩) ∈ R}
  have hR_K : IsMetricCorrespondence R_K := by
    refine isMetricCorrespondence_iff.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hxy⟩ := (isMetricCorrespondence_iff.1 hR).1 ⟨.nat K, x⟩
      have hy_idx := correspondence_nat_idx_eq K hR hdis_c hdis_rk x y hxy
      rcases y with ⟨α, v⟩
      dsimp only at hy_idx
      subst hy_idx
      exact ⟨v, hxy⟩
    · obtain ⟨x, hxy⟩ := (isMetricCorrespondence_iff.1 hR).2 ⟨.nat K, y⟩
      have hx_idx := correspondence_nat_idx_eq K hR_swap hdis_c_swap hdis_rk_swap y x hxy
      rcases x with ⟨α, u⟩
      dsimp only at hx_idx
      subst hx_idx
      exact ⟨u, hxy⟩
  have hgh_K : ghDist (X.seq K).Rep (Y.seq K).Rep ≤ correspondenceDistortion R / 2 := by
    refine ghDist_le_of_isMetricCorrespondence hR_K fun p hp q hq ↦ ?_
    have h1 : dist p.1 q.1 = dist (⟨.nat K, p.1⟩ : SX) ⟨.nat K, q.1⟩ :=
      (dist_nat_same K p.1 q.1).symm
    have h2 : dist p.2 q.2 = dist (⟨.nat K, p.2⟩ : SY) ⟨.nat K, q.2⟩ :=
      (dist_nat_same K p.2 q.2).symm
    rw [h1, h2]
    have hsub :=
      abs_dist_sub_le_correspondenceDistortion (correspondenceEDistortion_ne_top R) hp hq
    linarith
  rw [← dist_ghDist, ← hK] at hgh_K
  linarith

/-- Exact distance preservation for `sumMap`:
`dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) = dist X Y`. -/
@[simp, grind =]
theorem dist_sumMap_eq (X Y : ProdGHBall hr_pos hr_sum) :
    dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) = dist X Y :=
  le_antisymm (dist_sumMap_le_dist X Y) (dist_le_dist_sumMap X Y)

/-- Supremum distance identity for `sumMap`:
`dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) = ⨆ n, dist (X.seq n) (Y.seq n)`. -/
theorem dist_sumMap_eq_iSup (X Y : ProdGHBall hr_pos hr_sum) :
    dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) = ⨆ n, dist (X.seq n) (Y.seq n) :=
  (dist_sumMap_eq X Y).trans (dist_prodGHBall_def X Y)

/-- Maximum attainment for `sumMap`: the distance between `sumMap hr_pos hr_sum X` and
`sumMap hr_pos hr_sum Y` equals `dist (X.seq K) (Y.seq K)` at some index `K : ℕ`. -/
theorem exists_nat_dist_sumMap_eq (X Y : ProdGHBall hr_pos hr_sum) :
    ∃ K : ℕ, dist (sumMap hr_pos hr_sum X) (sumMap hr_pos hr_sum Y) = dist (X.seq K) (Y.seq K) := by
  obtain ⟨K, hK⟩ := exists_nat_dist_eq_dist X Y
  exact ⟨K, (dist_sumMap_eq X Y).trans hK⟩

/-- The map `sumMap hr_pos hr_sum` is an isometric embedding from `ProdGHBall hr_pos hr_sum` into
`GromovHausdorff.GHSpace`. -/
theorem isometry_sumMap : Isometry (sumMap hr_pos hr_sum) :=
  Isometry.of_dist_eq fun X Y ↦ dist_sumMap_eq X Y

/-- Exact distance preservation for `sumMapSphere`:
`dist (sumMapSphere hr_pos hr_sum X) (sumMapSphere hr_pos hr_sum Y) = dist X Y`. -/
theorem dist_sumMapSphere_eq (X Y : ProdGHBall hr_pos hr_sum) :
    dist (sumMapSphere hr_pos hr_sum X) (sumMapSphere hr_pos hr_sum Y) = dist X Y :=
  dist_sumMap_eq X Y

/-- The sphere-valued map `sumMapSphere hr_pos hr_sum` is an isometric embedding from
`ProdGHBall hr_pos hr_sum` into `ghSphere (36 * (∑' n, r n) - 3 * r 0)`. -/
theorem isometry_sumMapSphere : Isometry (sumMapSphere hr_pos hr_sum) :=
  Isometry.of_dist_eq fun X Y ↦ dist_sumMap_eq X Y

/-- The embedding `sumMap hr_pos hr_sum` is injective. -/
lemma sumMap_injective : Injective (sumMap hr_pos hr_sum) :=
  isometry_sumMap.injective

/-- The sphere-valued embedding `sumMapSphere hr_pos hr_sum` is injective. -/
lemma sumMapSphere_injective : Injective (sumMapSphere hr_pos hr_sum) :=
  isometry_sumMapSphere.injective

/-- The embedding `sumMap hr_pos hr_sum` is continuous. -/
lemma continuous_sumMap : Continuous (sumMap hr_pos hr_sum) :=
  isometry_sumMap.continuous

/-- The sphere-valued embedding `sumMapSphere hr_pos hr_sum` is continuous. -/
lemma continuous_sumMapSphere : Continuous (sumMapSphere hr_pos hr_sum) :=
  isometry_sumMapSphere.continuous

end IsometricEmbedding

end Papers.arxiv_2507_07449
