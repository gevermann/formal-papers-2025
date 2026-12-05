module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Arzuka, Parin Chaipunya, and Poom Kumam,
"A self-adaptive subgradient extragradient method with conjugate gradient-type direction for
pseudomonotone variational inequalities", arXiv:2505.03614 (v1), https://arxiv.org/abs/2505.03614v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Analysis.FormalizedPaper.XuRecurrence
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries for Self-Adaptive Subgradient Extragradient CG

This module formalizes Section 2 (`Preliminaries`, ) of Arzuka, Chaipunya, and Kumam,
*A self-adaptive subgradient extragradient method with conjugate gradient-type direction for
pseudomonotone variational inequalities* (`arXiv:2505.03614v1`), together with the auxiliary
structural properties of variational inequality solution sets, closed half-spaces, weak sequential
closure, and perturbed scalar recurrences needed for the convergence analysis in Section 3.

All results are proved unconditionally under standard Lean axioms on general real inner product
and Hilbert spaces: the Stampacchia variational inequality solution set $\mathrm{VIP}(B, C)$;
global and subset operator monotonicity, Karamardian pseudomonotonicity, sequential weak
continuity, weak zero-closedness, and Minty's lemma together with norm-closedness and convexity of
$\mathrm{VIP}(B, C)$; Hilbert metric projections (`Metric.nearestPointProj`), weak sequential
closure of closed convex sets, and closed-form half-space projections; inner-product norm-square
identities; and the He–Yang / Maingé two-inequality scalar convergence lemma with eventual and
summable-perturbation extensions.

## Main declarations

- `Papers.arxiv_2505_03614.vipSet`, `Papers.arxiv_2505_03614.vipSet_def`,
  `Papers.arxiv_2505_03614.mem_vipSet_iff`: Stampacchia variational inequality solution set
  $\mathrm{VIP}(B, C)$.
- `Papers.arxiv_2505_03614.isStronglyMonotoneOperator_iff_on_univ`,
  `Papers.arxiv_2505_03614.isMonotoneOperator_iff_on_univ`,
  `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator`,
  `Papers.arxiv_2505_03614.isPseudoMonotoneOperator_def`,
  `Papers.arxiv_2505_03614.isPseudoMonotoneOperator_iff`,
  `Papers.arxiv_2505_03614.IsMonotoneOperator.isPseudoMonotoneOperator`,
  `Papers.arxiv_2505_03614.IsStronglyMonotoneOperator.isPseudoMonotoneOperator`,
  `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator.isPseudoMonotoneOperatorOn`: global
  monotonicity and pseudomonotonicity interfaces.
- `Papers.arxiv_2505_03614.IsSeqWeakContinuousOn`,
  `Papers.arxiv_2505_03614.isSeqWeakContinuousOn_def`,
  `Papers.arxiv_2505_03614.isSeqWeakContinuousOn_iff`,
  `Papers.arxiv_2505_03614.IsWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.isWeaklyZeroClosedOn_def`,
  `Papers.arxiv_2505_03614.isWeaklyZeroClosedOn_iff`,
  `Papers.arxiv_2505_03614.IsSeqWeakContinuousOn.isWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.isWeaklyZeroClosedOn_of_finiteDimensional`: sequential weak continuity
  and weak zero-closedness on subsets.
- `Papers.arxiv_2505_03614.mem_vipSet_iff_minty`, `Papers.arxiv_2505_03614.isClosed_vipSet`,
  `Papers.arxiv_2505_03614.convex_vipSet`: Minty equivalence, closedness, and convexity of
  `vipSet C B`.
- `Papers.arxiv_2505_03614.nearestPointProj_eq_hilbertProjection`,
  `Papers.arxiv_2505_03614.nearestPointProj_mem_of_closed_convex`,
  `Papers.arxiv_2505_03614.nearestPointProj_eq_self_of_mem`,
  `Papers.arxiv_2505_03614.inner_sub_nearestPointProj_le_zero`,
  `Papers.arxiv_2505_03614.eq_nearestPointProj_iff_inner_le_zero`,
  `Papers.arxiv_2505_03614.norm_sub_nearestPointProj_eq_infDist`,
  `Papers.arxiv_2505_03614.norm_sub_nearestPointProj_eq_iInf`,
  `Papers.arxiv_2505_03614.lipschitzWith_one_nearestPointProj`,
  `Papers.arxiv_2505_03614.norm_nearestPointProj_sub_le`,
  `Papers.arxiv_2505_03614.norm_nearestPointProj_sub_sq_le`,
  `Papers.arxiv_2505_03614.mem_of_tendsto_toWeakSpace`: metric projection onto nonempty closed
  convex sets and weak sequential closure.
- `Papers.arxiv_2505_03614.halfSpace`, `Papers.arxiv_2505_03614.halfSpace_def`,
  `Papers.arxiv_2505_03614.mem_halfSpace_iff`, `Papers.arxiv_2505_03614.self_mem_halfSpace`,
  `Papers.arxiv_2505_03614.nonempty_halfSpace`, `Papers.arxiv_2505_03614.isClosed_halfSpace`,
  `Papers.arxiv_2505_03614.convex_halfSpace`,
  `Papers.arxiv_2505_03614.nearestPointProj_halfSpace`: closed half-space geometry and explicit
  metric projection formula.
- `Papers.arxiv_2505_03614.norm_add_sq_eq`,
  `Papers.arxiv_2505_03614.norm_add_sq_le_norm_sq_add_two_inner`,
  `Papers.arxiv_2505_03614.norm_smul_add_one_sub_smul_sq`: inner-product norm-square identities
  and bounds.
- `Papers.arxiv_2505_03614.he_yang_tendsto_zero`,
  `Papers.arxiv_2505_03614.he_yang_tendsto_zero_eventually`,
  `Papers.arxiv_2505_03614.he_yang_tendsto_zero_of_summable_add`: He–Yang / Maingé two-inequality
  scalar convergence lemmas.
- `Papers.arxiv_2505_03614.not_reversedSignPseudomonotone_id_real`,
  `Papers.arxiv_2505_03614.exists_norm_nearestPointProj_sub_sq_gt_real`,
  `Papers.arxiv_2505_03614.exists_norm_one_sub_smul_sub_smul_sq_ne_real`: explicit
  counterexamples on $\mathbb{R}$ documenting the statement discrepancies recorded under
  `Source discrepancies`.

## Source correspondence

Anchored to `subgrad-extragrad-cg-draft1.tex` (`arXiv:2505.03614v1`):

-  and Section 2 (, line 295): `Papers.arxiv_2505_03614.vipSet`,
  `Papers.arxiv_2505_03614.vipSet_def`, `Papers.arxiv_2505_03614.mem_vipSet_iff`,
  `Papers.arxiv_2505_03614.mem_vipSet_iff_minty`, `Papers.arxiv_2505_03614.isClosed_vipSet`,
  `Papers.arxiv_2505_03614.convex_vipSet`.
- Section 2, Definition 2.1 (lines 297–305) and Section 3 weak-continuity discussion (line 570):
  `Papers.arxiv_2505_03614.isStronglyMonotoneOperator_iff_on_univ`,
  `Papers.arxiv_2505_03614.isMonotoneOperator_iff_on_univ`,
  `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator`,
  `Papers.arxiv_2505_03614.isPseudoMonotoneOperator_def`,
  `Papers.arxiv_2505_03614.isPseudoMonotoneOperator_iff`,
  `Papers.arxiv_2505_03614.IsMonotoneOperator.isPseudoMonotoneOperator`,
  `Papers.arxiv_2505_03614.IsStronglyMonotoneOperator.isPseudoMonotoneOperator`,
  `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator.isPseudoMonotoneOperatorOn`,
  `Papers.arxiv_2505_03614.IsSeqWeakContinuousOn`,
  `Papers.arxiv_2505_03614.isSeqWeakContinuousOn_def`,
  `Papers.arxiv_2505_03614.isSeqWeakContinuousOn_iff`,
  `Papers.arxiv_2505_03614.IsWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.isWeaklyZeroClosedOn_def`,
  `Papers.arxiv_2505_03614.isWeaklyZeroClosedOn_iff`,
  `Papers.arxiv_2505_03614.IsSeqWeakContinuousOn.isWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.isWeaklyZeroClosedOn_of_finiteDimensional`,
  `Papers.arxiv_2505_03614.not_reversedSignPseudomonotone_id_real`.
-  (Definition 2.2, lines 307–315) and half-space subgradient projections (lines
  370–371, 544): `Papers.arxiv_2505_03614.nearestPointProj_eq_hilbertProjection`,
  `Papers.arxiv_2505_03614.nearestPointProj_mem_of_closed_convex`,
  `Papers.arxiv_2505_03614.nearestPointProj_eq_self_of_mem`,
  `Papers.arxiv_2505_03614.inner_sub_nearestPointProj_le_zero`,
  `Papers.arxiv_2505_03614.eq_nearestPointProj_iff_inner_le_zero`,
  `Papers.arxiv_2505_03614.norm_sub_nearestPointProj_eq_infDist`,
  `Papers.arxiv_2505_03614.norm_sub_nearestPointProj_eq_iInf`,
  `Papers.arxiv_2505_03614.lipschitzWith_one_nearestPointProj`,
  `Papers.arxiv_2505_03614.norm_nearestPointProj_sub_le`,
  `Papers.arxiv_2505_03614.norm_nearestPointProj_sub_sq_le`,
  `Papers.arxiv_2505_03614.exists_norm_nearestPointProj_sub_sq_gt_real`,
  `Papers.arxiv_2505_03614.mem_of_tendsto_toWeakSpace`, `Papers.arxiv_2505_03614.halfSpace`,
  `Papers.arxiv_2505_03614.halfSpace_def`, `Papers.arxiv_2505_03614.mem_halfSpace_iff`,
  `Papers.arxiv_2505_03614.self_mem_halfSpace`, `Papers.arxiv_2505_03614.nonempty_halfSpace`,
  `Papers.arxiv_2505_03614.isClosed_halfSpace`, `Papers.arxiv_2505_03614.convex_halfSpace`,
  `Papers.arxiv_2505_03614.nearestPointProj_halfSpace`.
-  (Lemma 2.3, lines 317–324): `Papers.arxiv_2505_03614.norm_add_sq_eq`,
  `Papers.arxiv_2505_03614.norm_add_sq_le_norm_sq_add_two_inner`,
  `Papers.arxiv_2505_03614.norm_smul_add_one_sub_smul_sq`, `norm_one_sub_smul_add_smul_sq`,
  `Papers.arxiv_2505_03614.exists_norm_one_sub_smul_sub_smul_sq_ne_real`.
-  (Lemma 2.4, lines 325–337): `Papers.arxiv_2505_03614.he_yang_tendsto_zero`,
  `Papers.arxiv_2505_03614.he_yang_tendsto_zero_eventually`,
  `Papers.arxiv_2505_03614.he_yang_tendsto_zero_of_summable_add`.
-  (Lemma 2.5, lines 339–342): `liminf_norm_sub_lt_of_tendsto_toWeakSpace`
  (re-exported via `PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive` from
  `PaperLib.Analysis.FormalizedPaper.FejerMonotone`).

## Formalization Notes

Three minor statement discrepancies in Section 2 of `arXiv:2505.03614v1` are repaired and
accompanied by concrete counterexamples on $\mathbb{R}$ (see `README.md#formalization-notes`):

1. **Definition 2.1(iii) (line 302)**: the printed implication
   $\langle x - y, B(x) \rangle \ge 0 \Rightarrow \langle x - y, B(y) \rangle \ge 0$ reverses the
   difference $y - x$ relative to Karamardian pseudomonotonicity (which the proof of Lemma 3.2 at
   lines 410–413 and Theorem 3.4 at lines 564–569 actually use). Even $B = \mathrm{id}$ on
   $\mathbb{R}$ fails the reversed-sign implication at $x = 1, y = -1$
   (`Papers.arxiv_2505_03614.not_reversedSignPseudomonotone_id_real`);
   `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator` formalizes standard Karamardian
   pseudomonotonicity $\langle B(x), y - x \rangle \ge 0 \Rightarrow
   \langle B(y), y - x \rangle \ge 0$.
2. **Definition 2.2 (, lines 308–314)**: the domain/codomain header prints
   $P_C : C \to H$ instead of $P_C : H \to C$; item (ii) swaps $x$ and $y$ in
   $\|x - P_C(y)\| = \inf \|x - y\|$; and item (iv) quantifies over $\forall y \in H$ rather than
   $\forall y \in C$. For $C = [0, \infty) \subseteq \mathbb{R}$ and $x = y = -1 \notin C$,
   $\|P_C(x) - y\|^2 = 1 > -1 = \|x - y\|^2 - \|P_C(x) - x\|^2$
   (`Papers.arxiv_2505_03614.exists_norm_nearestPointProj_sub_sq_gt_real`).
   `Papers.arxiv_2505_03614.norm_nearestPointProj_sub_sq_le` states the sharp inequality for
   $y \in C$.
3. **Lemma 2.3(iii) (, line 322)**: the left-hand side prints
   $\|(1 - \alpha)x - \alpha y\|^2$ with a minus sign instead of $\|(1 - \alpha)x + \alpha y\|^2$
   (or $\|\alpha x + (1 - \alpha) y\|^2$, as used in Section 3 at lines 470–472). At
   $x = y = 1 \in \mathbb{R}$ and $\alpha = 1/2$, the printed left-hand side is $0$ while the
   right-hand side is $1$
   (`Papers.arxiv_2505_03614.exists_norm_one_sub_smul_sub_smul_sq_ne_real`).
   `Papers.arxiv_2505_03614.norm_smul_add_one_sub_smul_sq` and `norm_one_sub_smul_add_smul_sq`
   provide the repaired affine combination identities.
-/

@[expose] public section

namespace Papers.arxiv_2505_03614

open Filter Finset Set Topology

/-! ### 1. Variational inequality solution set -/

section VipSet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Stampacchia variational inequality solution set
$\mathrm{VIP}(B, C) = \{z \in C \mid \forall x \in C,\; \langle B(z), x - z \rangle \ge 0\}$
associated with a subset $C \subseteq H$ and an operator $B \colon H \to H$. -/
def vipSet (C : Set H) (B : H → H) : Set H :=
  {z : H | GameTheory.IsVariationalInequalitySol C B z}

/-- Explicit set-builder formula for `Papers.arxiv_2505_03614.vipSet`. -/
lemma vipSet_def (C : Set H) (B : H → H) :
    vipSet C B = {z : H | GameTheory.IsVariationalInequalitySol C B z} :=
  rfl

/-- Pointwise membership characterization of `Papers.arxiv_2505_03614.vipSet`. -/
@[simp, grind =]
lemma mem_vipSet_iff {C : Set H} {B : H → H} {z : H} :
    z ∈ vipSet C B ↔ z ∈ C ∧ ∀ x ∈ C, 0 ≤ inner ℝ (B z) (x - z) :=
  GameTheory.isVariationalInequalitySol_iff

end VipSet

/-! ### 2. Operator monotonicity, pseudomonotonicity, weak continuity, and weak zero-closedness -/

section OperatorClasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Global $\alpha$-strong monotonicity (`IsStronglyMonotoneOperator α B`) coincides with
subset $\alpha$-strong monotonicity on `Set.univ`. -/
theorem isStronglyMonotoneOperator_iff_on_univ {α : ℝ} {B : H → H} :
    IsStronglyMonotoneOperator α B ↔ GameTheory.IsStronglyMonotoneOperatorOn Set.univ α B := by
  simp [isStronglyMonotoneOperator_iff, GameTheory.isStronglyMonotoneOperatorOn_iff]

/-- Global monotonicity (`IsMonotoneOperator B`) coincides with subset monotonicity on
`Set.univ`. -/
theorem isMonotoneOperator_iff_on_univ {B : H → H} :
    IsMonotoneOperator B ↔ GameTheory.IsMonotoneOperatorOn Set.univ B := by
  simp [isMonotoneOperator_iff, GameTheory.isMonotoneOperatorOn_iff]

/-- An operator $B \colon H \to H$ on a real inner product space is (Karamardian) *pseudomonotone*
if $\langle B(x), y - x \rangle \ge 0$ implies $\langle B(y), y - x \rangle \ge 0$ for all
$x, y \in H$. -/
def IsPseudoMonotoneOperator (B : H → H) : Prop :=
  GameTheory.IsPseudoMonotoneOperatorOn Set.univ B

/-- Definitional equality for `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator`. -/
lemma isPseudoMonotoneOperator_def (B : H → H) :
    IsPseudoMonotoneOperator B = GameTheory.IsPseudoMonotoneOperatorOn Set.univ B :=
  rfl

/-- Pointwise characterization of `Papers.arxiv_2505_03614.IsPseudoMonotoneOperator`. -/
@[simp, grind =]
lemma isPseudoMonotoneOperator_iff {B : H → H} :
    IsPseudoMonotoneOperator B ↔
      ∀ x y : H, 0 ≤ inner ℝ (B x) (y - x) → 0 ≤ inner ℝ (B y) (y - x) := by
  simp [isPseudoMonotoneOperator_def, GameTheory.isPseudoMonotoneOperatorOn_iff]

/-- Every globally monotone operator on $H$ is globally pseudomonotone. -/
theorem IsMonotoneOperator.isPseudoMonotoneOperator {B : H → H} (h : IsMonotoneOperator B) :
    IsPseudoMonotoneOperator B := by
  rw [isPseudoMonotoneOperator_def]
  exact (isMonotoneOperator_iff_on_univ.mp h).isPseudoMonotoneOperatorOn

/-- Every globally $\alpha$-strongly monotone operator with $\alpha \ge 0$ is globally
pseudomonotone. -/
theorem IsStronglyMonotoneOperator.isPseudoMonotoneOperator {α : ℝ} {B : H → H}
    (h : IsStronglyMonotoneOperator α B) (hα : 0 ≤ α) :
    IsPseudoMonotoneOperator B :=
  IsMonotoneOperator.isPseudoMonotoneOperator (h.isMonotoneOperator hα)

/-- Every globally pseudomonotone operator restricts to a pseudomonotone operator on any subset
$C \subseteq H$. -/
theorem IsPseudoMonotoneOperator.isPseudoMonotoneOperatorOn {B : H → H}
    (h : IsPseudoMonotoneOperator B) (C : Set H) :
    GameTheory.IsPseudoMonotoneOperatorOn C B := by
  rw [isPseudoMonotoneOperator_def] at h
  exact h.mono (Set.subset_univ C)

/-- An operator $B \colon H \to H$ is *sequentially weakly continuous* on $C \subseteq H$ if for
every sequence $u \colon \mathbb{N} \to H$ in $C$ converging weakly to $\tau \in C$, the image
sequence $B(u_n)$ converges weakly to $B(\tau)$. -/
def IsSeqWeakContinuousOn (C : Set H) (B : H → H) : Prop :=
  ∀ (u : ℕ → H) (τ : H), (∀ n, u n ∈ C) → τ ∈ C →
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H τ)) →
    Tendsto (fun n ↦ toWeakSpace ℝ H (B (u n))) atTop (𝓝 (toWeakSpace ℝ H (B τ)))

/-- Definitional equality for `Papers.arxiv_2505_03614.IsSeqWeakContinuousOn`. -/
lemma isSeqWeakContinuousOn_def (C : Set H) (B : H → H) :
    IsSeqWeakContinuousOn C B =
      (∀ (u : ℕ → H) (τ : H), (∀ n, u n ∈ C) → τ ∈ C →
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H τ)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (B (u n))) atTop (𝓝 (toWeakSpace ℝ H (B τ)))) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2505_03614.IsSeqWeakContinuousOn`. -/
@[simp, grind =]
lemma isSeqWeakContinuousOn_iff {C : Set H} {B : H → H} :
    IsSeqWeakContinuousOn C B ↔
      ∀ (u : ℕ → H) (τ : H), (∀ n, u n ∈ C) → τ ∈ C →
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H τ)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (B (u n))) atTop (𝓝 (toWeakSpace ℝ H (B τ))) :=
  Iff.rfl

/-- An operator $B \colon H \to H$ is *weakly zero-closed* on $C \subseteq H$ if whenever a
sequence $u \colon \mathbb{N} \to H$ in $C$ converges weakly to $\tau \in C$ and
$\|B(u_n)\| \to 0$, one has $B(\tau) = 0$. -/
def IsWeaklyZeroClosedOn (C : Set H) (B : H → H) : Prop :=
  ∀ (u : ℕ → H) (τ : H), (∀ n, u n ∈ C) → τ ∈ C →
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H τ)) →
    Tendsto (fun n ↦ ‖B (u n)‖) atTop (𝓝 0) →
    B τ = 0

/-- Definitional equality for `Papers.arxiv_2505_03614.IsWeaklyZeroClosedOn`. -/
lemma isWeaklyZeroClosedOn_def (C : Set H) (B : H → H) :
    IsWeaklyZeroClosedOn C B =
      (∀ (u : ℕ → H) (τ : H), (∀ n, u n ∈ C) → τ ∈ C →
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H τ)) →
        Tendsto (fun n ↦ ‖B (u n)‖) atTop (𝓝 0) →
        B τ = 0) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2505_03614.IsWeaklyZeroClosedOn`. -/
@[simp, grind =]
lemma isWeaklyZeroClosedOn_iff {C : Set H} {B : H → H} :
    IsWeaklyZeroClosedOn C B ↔
      ∀ (u : ℕ → H) (τ : H), (∀ n, u n ∈ C) → τ ∈ C →
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H τ)) →
        Tendsto (fun n ↦ ‖B (u n)‖) atTop (𝓝 0) →
        B τ = 0 :=
  Iff.rfl

/-- Every sequentially weakly continuous operator on $C$ is weakly zero-closed on $C$. -/
theorem IsSeqWeakContinuousOn.isWeaklyZeroClosedOn {C : Set H} {B : H → H}
    (h : IsSeqWeakContinuousOn C B) : IsWeaklyZeroClosedOn C B := by
  intro u τ hu hτ hu_weak hB_norm
  have hB_weak := h u τ hu hτ hu_weak
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hB_weak) (innerSL ℝ (B τ))
  have hnorm_zero : Tendsto (fun n ↦ (innerSL ℝ (B τ)) (B (u n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ (by simpa using hB_norm.const_mul ‖B τ‖)
    intro n
    change ‖inner ℝ (B τ) (B (u n))‖ ≤ ‖B τ‖ * ‖B (u n)‖
    exact norm_inner_le_norm (B τ) (B (u n))
  have hself : inner ℝ (B τ) (B τ) = 0 := tendsto_nhds_unique heval hnorm_zero
  exact inner_self_eq_zero.mp hself

/-- On a finite-dimensional real inner product space, every operator continuous on $C$ is weakly
zero-closed on $C$. -/
theorem isWeaklyZeroClosedOn_of_finiteDimensional [FiniteDimensional ℝ H] {C : Set H} {B : H → H}
    (hcont : ContinuousOn B C) : IsWeaklyZeroClosedOn C B := by
  intro u τ hu hτ hu_weak hB_norm
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  let R : ℝ := max 0 M
  have hK : IsCompact (Metric.closedBall (0 : H) R) := isCompact_closedBall 0 R
  have hu_ball : ∀ᶠ n in atTop, u n ∈ Metric.closedBall (0 : H) R :=
    Eventually.of_forall fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM (u n) (mem_range_self n)).trans (le_max_right 0 M)
  have hu_strong : Tendsto u atTop (𝓝 τ) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK hu_ball hu_weak
  have hu_within : Tendsto u atTop (𝓝[C] τ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_strong, Eventually.of_forall hu⟩
  have hB_strong : Tendsto (fun n ↦ B (u n)) atTop (𝓝 (B τ)) :=
    (hcont τ hτ).tendsto.comp hu_within
  exact norm_eq_zero.mp (tendsto_nhds_unique hB_strong.norm hB_norm)

/-- Counterexample to the reversed-sign pseudomonotonicity implication: the identity map
$\mathrm{id} \colon \mathbb{R} \to \mathbb{R}$ is $1$-strongly monotone, Karamardian
pseudomonotone, and $1$-Lipschitz continuous, yet violates
$\forall x, y \in \mathbb{R},\; \langle x - y, \mathrm{id}(x) \rangle \ge 0 \to
\langle x - y, \mathrm{id}(y) \rangle \ge 0$ at $x = 1, y = -1$. -/
theorem not_reversedSignPseudomonotone_id_real :
    IsStronglyMonotoneOperator 1 (id : ℝ → ℝ) ∧
      IsPseudoMonotoneOperator (id : ℝ → ℝ) ∧
      LipschitzWith 1 (id : ℝ → ℝ) ∧
      ¬ (∀ x y : ℝ, 0 ≤ inner ℝ (x - y) (id x) → 0 ≤ inner ℝ (x - y) (id y)) := by
  have hstrong : IsStronglyMonotoneOperator 1 (id : ℝ → ℝ) :=
    isStronglyMonotoneOperator_iff_on_univ.mpr (GameTheory.isStronglyMonotoneOperatorOn_one_id _)
  refine ⟨hstrong, IsStronglyMonotoneOperator.isPseudoMonotoneOperator hstrong zero_le_one,
    LipschitzWith.id, ?_⟩
  intro hrev
  have h := hrev 1 (-1) (by norm_num [RCLike.inner_apply])
  norm_num [id_eq, RCLike.inner_apply] at h

end OperatorClasses

/-! ### 3. Minty's lemma, closedness, and convexity of `vipSet C B` -/

section MintyAndVipSetStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Minty's lemma for continuous pseudomonotone operators**: if $C \subseteq H$ is convex and
$B \colon H \to H$ is continuous and pseudomonotone on $C$, then $z \in \mathrm{VIP}(B, C)$ if and
only if $z \in C$ and $\langle B(y), y - z \rangle \ge 0$ for every $y \in C$. -/
theorem mem_vipSet_iff_minty {C : Set H} (hconv : Convex ℝ C) {B : H → H}
    (hcont : ContinuousOn B C) (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {z : H} :
    z ∈ vipSet C B ↔ z ∈ C ∧ ∀ y ∈ C, 0 ≤ inner ℝ (B y) (y - z) := by
  rw [vipSet_def, Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ⟨hz.mem, fun y hy ↦ hpseudo.minty_of_isVariationalInequalitySol hz hy⟩, ?_⟩
  rintro ⟨hzC, hminty⟩
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨hzC, fun y hy ↦ ?_⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let w : ℕ → H := fun n ↦ (1 - t n) • z + t n • y
  have ht_pos : ∀ n, 0 < t n := fun _ ↦ Nat.one_div_pos_of_nat
  have ht_le : ∀ n, t n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hw_mem : ∀ n, w n ∈ C := fun n ↦
    hconv hzC hy (sub_nonneg.mpr (ht_le n)) (ht_pos n).le (sub_add_cancel 1 (t n))
  have hnonneg : ∀ n, 0 ≤ inner ℝ (B (w n)) (y - z) := by
    intro n
    have hsub : w n - z = t n • (y - z) := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hm := hminty (w n) (hw_mem n)
    rw [hsub, real_inner_smul_right] at hm
    exact (mul_nonneg_iff_of_pos_left (ht_pos n)).mp hm
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_lim : Tendsto w atTop (𝓝 z) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) • z + t n • y) atTop
        (𝓝 ((1 - (0 : ℝ)) • z + (0 : ℝ) • y)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const z).add (ht_lim.smul_const y)
    simpa using h1
  have hw_within : Tendsto w atTop (𝓝[C] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall hw_mem⟩
  have hB_lim : Tendsto (fun n ↦ B (w n)) atTop (𝓝 (B z)) :=
    (hcont z hzC).tendsto.comp hw_within
  exact ge_of_tendsto' (hB_lim.inner tendsto_const_nhds) hnonneg

/-- If $C \subseteq H$ is closed and convex and $B \colon H \to H$ is continuous and pseudomonotone
on $C$, then the variational inequality solution set `vipSet C B` is norm-closed. -/
theorem isClosed_vipSet {C : Set H} (hclosed : IsClosed C) (hconv : Convex ℝ C) {B : H → H}
    (hcont : ContinuousOn B C) (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) :
    IsClosed (vipSet C B) := by
  have heq : vipSet C B = C ∩ ⋂ y ∈ C, {z : H | 0 ≤ inner ℝ (B y) (y - z)} := by
    ext z
    simp [mem_vipSet_iff_minty hconv hcont hpseudo]
  rw [heq]
  refine hclosed.inter (isClosed_biInter fun y _ ↦ ?_)
  exact isClosed_le continuous_const (continuous_const.inner (continuous_const.sub continuous_id))

/-- If $C \subseteq H$ is convex and $B \colon H \to H$ is continuous and pseudomonotone on $C$,
then the variational inequality solution set `vipSet C B` is convex. -/
theorem convex_vipSet {C : Set H} (hconv : Convex ℝ C) {B : H → H}
    (hcont : ContinuousOn B C) (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) :
    Convex ℝ (vipSet C B) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  obtain ⟨hz₁C, hm₁⟩ := (mem_vipSet_iff_minty hconv hcont hpseudo).mp hz₁
  obtain ⟨hz₂C, hm₂⟩ := (mem_vipSet_iff_minty hconv hcont hpseudo).mp hz₂
  refine (mem_vipSet_iff_minty hconv hcont hpseudo).mpr ⟨hconv hz₁C hz₂C ha hb hab, fun y hy ↦ ?_⟩
  have hsub : y - (a • z₁ + b • z₂) = a • (y - z₁) + b • (y - z₂) := by
    calc y - (a • z₁ + b • z₂)
        = (a + b) • y - (a • z₁ + b • z₂) := by rw [hab, one_smul]
      _ = a • (y - z₁) + b • (y - z₂) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hm₁ y hy)) (mul_nonneg hb (hm₂ y hy))

end MintyAndVipSetStructure

/-! ### 4. Metric projection, weak sequential closure, and half-space projection -/

section MetricProjectionAndHalfSpace

section NormedProjection

variable {H : Type*} [NormedAddCommGroup H]

/-- Any point $x \in C$ is fixed by `Metric.nearestPointProj C`. -/
theorem nearestPointProj_eq_self_of_mem {C : Set H} {x : H} (hx : x ∈ C) :
    Metric.nearestPointProj C x = x :=
  Metric.nearestPointProj_of_mem hx

end NormedProjection

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a nonempty closed convex subset $C$ of a complete real inner product space $H$,
`Metric.nearestPointProj C` coincides pointwise with `GameTheory.hilbertProjection`. -/
theorem nearestPointProj_eq_hilbertProjection {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x =
      GameTheory.hilbertProjection C hne hclosed.isComplete hconv x := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]
    exact Set.mem_univ x
  set p := GameTheory.hilbertProjection C hne hclosed.isComplete hconv x
  have hp : p ∈ Metric.metricProjSet C x :=
    (Metric.mem_metricProjSet_iff_inner_le_zero hconv).mpr
      ⟨GameTheory.hilbertProjection_mem C hne hclosed.isComplete hconv x,
        fun q hq ↦ GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv x hq⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp).symm

/-- For any nonempty closed convex subset $C \subseteq H$ and $x \in H$, the metric projection
`Metric.nearestPointProj C x` belongs to $C$. -/
theorem nearestPointProj_mem_of_closed_convex {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C := by
  rw [nearestPointProj_eq_hilbertProjection hne hclosed hconv x]
  exact GameTheory.hilbertProjection_mem C hne hclosed.isComplete hconv x

/-- Obtuse-angle variational inequality for `Metric.nearestPointProj C`: for a nonempty closed
convex set $C \subseteq H$, $x \in H$, and every $y \in C$,
$\langle x - P_C(x), y - P_C(x) \rangle \le 0$. -/
theorem inner_sub_nearestPointProj_le_zero {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    inner ℝ (x - Metric.nearestPointProj C x) (y - Metric.nearestPointProj C x) ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hne hclosed hconv x]
  exact GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv x hy

/-- Variational characterization of `Metric.nearestPointProj C x`: a point $p \in H$ equals
$P_C(x)$ if and only if $p \in C$ and $\langle x - p, y - p \rangle \le 0$ for every $y \in C$. -/
theorem eq_nearestPointProj_iff_inner_le_zero {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {x p : H} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, inner ℝ (x - p) (y - p) ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hne hclosed hconv x]
  exact GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv

/-- Distance-attainment identity $\|x - P_C(x)\| = d(x, C)$ for `Metric.nearestPointProj` onto a
nonempty closed convex subset $C \subseteq H$. -/
theorem norm_sub_nearestPointProj_eq_infDist {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : H) :
    ‖x - Metric.nearestPointProj C x‖ = Metric.infDist x C := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]
    exact Set.mem_univ x
  rw [← dist_eq_norm]
  exact Metric.dist_nearestPointProj_of_mem_unpSet hunp

/-- Subtype-infimum distance identity $\|x - P_C(x)\| = \inf_{y \in C} \|x - y\|$ for
`Metric.nearestPointProj` onto a nonempty closed convex subset $C \subseteq H$. -/
theorem norm_sub_nearestPointProj_eq_iInf {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : H) :
    ‖x - Metric.nearestPointProj C x‖ = ⨅ y : C, ‖x - y.1‖ := by
  rw [nearestPointProj_eq_hilbertProjection hne hclosed hconv x]
  exact GameTheory.norm_sub_hilbertProjection_eq_iInf C hne hclosed.isComplete hconv x

/-- Nonexpansiveness (`LipschitzWith 1`) of `Metric.nearestPointProj C` onto a nonempty closed
convex subset $C \subseteq H$. -/
theorem lipschitzWith_one_nearestPointProj {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    LipschitzWith 1 (Metric.nearestPointProj C) := by
  have heq : Metric.nearestPointProj C =
      GameTheory.hilbertProjection C hne hclosed.isComplete hconv :=
    funext (nearestPointProj_eq_hilbertProjection hne hclosed hconv)
  rw [heq]
  exact GameTheory.lipschitzWith_one_hilbertProjection C hne hclosed.isComplete hconv

/-- Norm nonexpansiveness $\|P_C(x) - P_C(y)\| \le \|x - y\|$ of `Metric.nearestPointProj C` onto
a nonempty closed convex subset $C \subseteq H$. -/
theorem norm_nearestPointProj_sub_le {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_nearestPointProj hne hclosed hconv).dist_le_mul x y

/-- Three-point squared-norm inequality for `Metric.nearestPointProj C`: for a nonempty closed
convex set $C \subseteq H$, $x \in H$, and every $y \in C$,
$\|P_C(x) - y\|^2 \le \|x - y\|^2 - \|P_C(x) - x\|^2$. -/
theorem norm_nearestPointProj_sub_sq_le {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ‖Metric.nearestPointProj C x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖Metric.nearestPointProj C x - x‖ ^ 2 := by
  set p := Metric.nearestPointProj C x
  have hinner : inner ℝ (x - p) (y - p) ≤ 0 :=
    inner_sub_nearestPointProj_le_zero hne hclosed hconv x hy
  have hsplit : x - y = (x - p) + (p - y) := by abel
  have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * inner ℝ (x - p) (p - y) + ‖p - y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hneg : p - y = -(y - p) := by abel
  have hinner' : 0 ≤ inner ℝ (x - p) (p - y) := by
    rw [hneg, inner_neg_right]
    linarith
  rw [norm_sub_rev p x]
  linarith

/-- Weak sequential closedness of closed convex subsets in a complete real inner product space: if
$C \subseteq H$ is closed and convex, $u_n \in C$ for all $n \in \mathbb{N}$, and $u_n$ converges
weakly to $\tau \in H$, then $\tau \in C$. -/
theorem mem_of_tendsto_toWeakSpace {C : Set H} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {u : ℕ → H} {τ : H} (hu : ∀ n, u n ∈ C)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H τ))) :
    τ ∈ C := by
  have hne : C.Nonempty := ⟨u 0, hu 0⟩
  set p := Metric.nearestPointProj C τ
  have hpC : p ∈ C := nearestPointProj_mem_of_closed_convex hne hclosed hconv τ
  have hle : ∀ n, inner ℝ (τ - p) (u n - p) ≤ 0 := fun n ↦
    inner_sub_nearestPointProj_le_zero hne hclosed hconv τ (hu n)
  have heval : Tendsto (fun n ↦ inner ℝ (τ - p) (u n)) atTop (𝓝 (inner ℝ (τ - p) τ)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ (τ - p))
  have hlim : Tendsto (fun n ↦ inner ℝ (τ - p) (u n - p)) atTop (𝓝 (inner ℝ (τ - p) (τ - p))) := by
    have hsub := heval.sub_const (inner ℝ (τ - p) p)
    rw [← inner_sub_right] at hsub
    exact hsub.congr fun n ↦ (inner_sub_right (τ - p) (u n) p).symm
  have hself : inner ℝ (τ - p) (τ - p) ≤ 0 := le_of_tendsto' hlim hle
  have htp : τ = p := sub_eq_zero.mp (real_inner_self_nonpos.mp hself)
  exact htp ▸ hpC

end CompleteHilbert

/-- Counterexample showing that the squared-distance projection inequality fails when $y$ is
quantified outside $C$: for $C = [0, \infty) \subseteq \mathbb{R}$ and $x = y = -1$, one has
$\|P_C(x) - y\|^2 > \|x - y\|^2 - \|P_C(x) - x\|^2$. -/
theorem exists_norm_nearestPointProj_sub_sq_gt_real :
    (Set.Ici (0 : ℝ)).Nonempty ∧ IsClosed (Set.Ici (0 : ℝ)) ∧ Convex ℝ (Set.Ici (0 : ℝ)) ∧
      ∃ x y : ℝ,
        ‖Metric.nearestPointProj (Set.Ici (0 : ℝ)) x - y‖ ^ 2 >
          ‖x - y‖ ^ 2 - ‖Metric.nearestPointProj (Set.Ici (0 : ℝ)) x - x‖ ^ 2 := by
  have hne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, Set.mem_Ici.mpr le_rfl⟩
  have hclosed : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
  have hconv : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
  refine ⟨hne, hclosed, hconv, -1, -1, ?_⟩
  have hp : (0 : ℝ) = Metric.nearestPointProj (Set.Ici (0 : ℝ)) (-1) := by
    rw [eq_nearestPointProj_iff_inner_le_zero hne hclosed hconv]
    refine ⟨Set.mem_Ici.mpr le_rfl, fun y hy ↦ ?_⟩
    simp only [Set.mem_Ici] at hy
    simp only [sub_zero, RCLike.inner_apply, conj_trivial]
    linarith
  rw [← hp]
  norm_num

section HalfSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The closed half-space $\{z \in H \mid \langle a, z - w \rangle \le 0\}$ with normal vector
$a \in H$ anchored at $w \in H$. -/
def halfSpace (a w : H) : Set H :=
  {z : H | inner ℝ a (z - w) ≤ 0}

/-- Explicit set-builder formula for `Papers.arxiv_2505_03614.halfSpace`. -/
lemma halfSpace_def (a w : H) :
    halfSpace a w = {z : H | inner ℝ a (z - w) ≤ 0} :=
  rfl

/-- Pointwise membership characterization of `Papers.arxiv_2505_03614.halfSpace`. -/
@[simp, grind =]
lemma mem_halfSpace_iff {a w z : H} :
    z ∈ halfSpace a w ↔ inner ℝ a (z - w) ≤ 0 :=
  Iff.rfl

/-- The anchor point $w$ belongs to `halfSpace a w`. -/
lemma self_mem_halfSpace (a w : H) : w ∈ halfSpace a w := by
  simp [mem_halfSpace_iff]

/-- Every closed half-space `halfSpace a w` is nonempty. -/
lemma nonempty_halfSpace (a w : H) : (halfSpace a w).Nonempty :=
  ⟨w, self_mem_halfSpace a w⟩

/-- Every half-space `halfSpace a w` is norm-closed. -/
lemma isClosed_halfSpace (a w : H) : IsClosed (halfSpace a w) := by
  rw [halfSpace_def]
  exact isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const

/-- Every half-space `halfSpace a w` is convex. -/
lemma convex_halfSpace (a w : H) : Convex ℝ (halfSpace a w) := by
  intro x hx y hy s t hs ht hst
  rw [mem_halfSpace_iff] at hx hy ⊢
  have hsub : (s • x + t • y) - w = s • (x - w) + t • (y - w) := by
    calc (s • x + t • y) - w
        = (s • x + t • y) - (s + t) • w := by rw [hst, one_smul]
      _ = s • (x - w) + t • (y - w) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx) (mul_nonpos_of_nonneg_of_nonpos ht hy)

/-- Closed-form metric projection onto the half-space `halfSpace a w` in a complete real inner
product space:
$P_{\mathrm{halfSpace}(a, w)}(u) = u$ if $\langle a, u - w \rangle \le 0$, and
$u - \frac{\langle a, u - w \rangle}{\|a\|^2} a$ otherwise. -/
theorem nearestPointProj_halfSpace [CompleteSpace H] (a w u : H) :
    Metric.nearestPointProj (halfSpace a w) u =
      if inner ℝ a (u - w) ≤ 0 then u else u - (inner ℝ a (u - w) / ‖a‖ ^ 2) • a := by
  split_ifs with hu
  · exact nearestPointProj_eq_self_of_mem (mem_halfSpace_iff.mpr hu)
  · push Not at hu
    have ha_ne : a ≠ 0 := by
      rintro rfl
      simp at hu
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
    set c : ℝ := inner ℝ a (u - w) / ‖a‖ ^ 2
    have hc_pos : 0 < c := div_pos hu ha_sq_pos
    symm
    rw [eq_nearestPointProj_iff_inner_le_zero (nonempty_halfSpace a w)
      (isClosed_halfSpace a w) (convex_halfSpace a w)]
    have hp_eq : inner ℝ a ((u - c • a) - w) = 0 := by
      have hsub : (u - c • a) - w = (u - w) - c • a := by abel
      rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [c]
      rw [div_mul_cancel₀ _ ha_sq_pos.ne', sub_self]
    refine ⟨mem_halfSpace_iff.mpr hp_eq.le, fun y hy ↦ ?_⟩
    rw [mem_halfSpace_iff] at hy
    have h1 : u - (u - c • a) = c • a := by abel
    have h2 : y - (u - c • a) = (y - w) - ((u - c • a) - w) := by abel
    rw [h1, h2, real_inner_smul_left, inner_sub_right, hp_eq, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le hy

end HalfSpace

end MetricProjectionAndHalfSpace

/-! ### 5. Norm-square characterizations -/

section NormSquareCharacterizations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared-norm expansion $\|x + y\|^2 = \|x\|^2 + \|y\|^2 + 2\langle x, y \rangle$ in a real
inner product space. -/
theorem norm_add_sq_eq (x y : H) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * inner ℝ x y := by
  linarith [norm_add_sq_real x y]

/-- Subdifferential-style squared-norm upper bound
$\|x + y\|^2 \le \|x\|^2 + 2\langle x + y, y \rangle$ in a real inner product space. -/
theorem norm_add_sq_le_norm_sq_add_two_inner (x y : H) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * inner ℝ (x + y) y := by
  rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖y‖]

/-- Affine norm-square identity in the $\alpha x + (1 - \alpha) y$ convention:
$\|\alpha x + (1 - \alpha) y\|^2 = \alpha \|x\|^2 + (1 - \alpha) \|y\|^2 -
\alpha(1 - \alpha)\|x - y\|^2$. -/
theorem norm_smul_add_one_sub_smul_sq (α : ℝ) (x y : H) :
    ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  rw [add_comm (α • x) ((1 - α) • y), norm_one_sub_smul_add_smul_sq α y x, norm_sub_rev y x]
  ring

/-- Counterexample showing that replacing $+$ by $-$ on the left-hand side of the affine
norm-square identity fails: at $x = 1, y = 1, \alpha = 1/2 \in \mathbb{R}$,
$\|(1 - \alpha) x - \alpha y\|^2 = 0 \ne 1 =
(1 - \alpha)\|x\|^2 + \alpha \|y\|^2 - \alpha(1 - \alpha)\|x - y\|^2$. -/
theorem exists_norm_one_sub_smul_sub_smul_sq_ne_real :
    ∃ x y α : ℝ,
      ‖(1 - α) • x - α • y‖ ^ 2 ≠
        (1 - α) * ‖x‖ ^ 2 + α * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  refine ⟨1, 1, 1 / 2, ?_⟩
  norm_num

end NormSquareCharacterizations

/-! ### 6. He–Yang / Maingé two-inequality convergence lemma -/

section HeYangConvergence

private lemma eventually_le_of_limsup_ereal_nonpos {W : ℕ → ℝ}
    (hW : limsup (fun k ↦ (W k : EReal)) atTop ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, W k ≤ δ := by
  have hlt : limsup (fun k ↦ (W k : EReal)) atTop < (δ : EReal) :=
    lt_of_le_of_lt hW (EReal.coe_pos.mpr hδ)
  filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
  exact (EReal.coe_lt_coe_iff.mp hk).le

private lemma he_yang_tendsto_zero_of_not_frequently {S α ξ V Θ : ℕ → ℝ}
    (hS : ∀ j, 0 ≤ S j) (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hξ : ∀ j, 0 ≤ ξ j)
    (hrec1 : ∀ j, S (j + 1) ≤ (1 - α j) * S j + α j * V j)
    (hrec2 : ∀ j, S (j + 1) ≤ S j - ξ j + Θ j)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop) (hΘ : Tendsto Θ atTop (𝓝 0))
    (hV : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k ↦ ξ (φ k)) atTop (𝓝 0) →
      limsup (fun k ↦ (V (φ k) : EReal)) atTop ≤ 0)
    (hnot_freq : ¬ ∃ᶠ j in atTop, S j < S (j + 1)) :
    Tendsto S atTop (𝓝 0) := by
  have hev_le : ∀ᶠ j in atTop, S (j + 1) ≤ S j :=
    (Filter.not_frequently.mp hnot_freq).mono fun _ h ↦ not_lt.mp h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_le
  have hanti : Antitone (fun m ↦ S (N₁ + m)) := antitone_nat_of_succ_le fun m ↦ by
    rw [← Nat.add_assoc]; exact hN₁ (N₁ + m) (Nat.le_add_right N₁ m)
  have hS_shift_lim : Tendsto (fun m ↦ S (N₁ + m)) atTop (𝓝 (⨅ m, S (N₁ + m))) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨m, rfl⟩; exact hS (N₁ + m)⟩
  have hS_lim : Tendsto S atTop (𝓝 (⨅ m, S (N₁ + m))) := by
    refine (hS_shift_lim.comp (tendsto_sub_atTop_nat N₁)).congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with n hn
    exact congrArg S (Nat.add_sub_of_le hn)
  have hdiff_zero : Tendsto (fun j ↦ S j - S (j + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hS_lim.sub (hS_lim.comp (tendsto_add_atTop_nat 1))
  have hξ_zero : Tendsto ξ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hdiff_zero.add hΘ) (Eventually.of_forall hξ)
      (Eventually.of_forall fun j ↦ by linarith [hrec2 j])
  have hls_V : limsup (fun k ↦ (V k : EReal)) atTop ≤ 0 := hV id strictMono_id hξ_zero
  exact xu_tendsto_zero_of_eventually_mul (Eventually.of_forall hS)
    (Eventually.of_forall fun j ↦ (hα j).1.le) (Eventually.of_forall fun j ↦ (hα j).2.le)
    (Eventually.of_forall hrec1) hα_div (fun _ hδ ↦ eventually_le_of_limsup_ereal_nonpos hls_V hδ)

/-- **He–Yang / Maingé two-inequality convergence lemma**: let $S, \alpha, \xi, V, \Theta \colon
\mathbb{N} \to \mathbb{R}$ satisfy $S_j \ge 0$, $\alpha_j \in (0, 1)$, $\xi_j \ge 0$,
$S_{j+1} \le (1 - \alpha_j) S_j + \alpha_j V_j$, and $S_{j+1} \le S_j - \xi_j + \Theta_j$ for all
$j \in \mathbb{N}$. If $\sum_{j=0}^\infty \alpha_j = \infty$, $\Theta_j \to 0$, and every
strictly increasing subsequence $\varphi \colon \mathbb{N} \to \mathbb{N}$ with
$\xi_{\varphi(k)} \to 0$ satisfies $\limsup_{k \to \infty} V_{\varphi(k)} \le 0$ in `EReal`, then
$S_j \to 0$. -/
theorem he_yang_tendsto_zero {S α ξ V Θ : ℕ → ℝ}
    (hS : ∀ j, 0 ≤ S j) (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hξ : ∀ j, 0 ≤ ξ j)
    (hrec1 : ∀ j, S (j + 1) ≤ (1 - α j) * S j + α j * V j)
    (hrec2 : ∀ j, S (j + 1) ≤ S j - ξ j + Θ j)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop) (hΘ : Tendsto Θ atTop (𝓝 0))
    (hV : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k ↦ ξ (φ k)) atTop (𝓝 0) →
      limsup (fun k ↦ (V (φ k) : EReal)) atTop ≤ 0) :
    Tendsto S atTop (𝓝 0) := by
  by_cases hfreq : ∃ᶠ j in atTop, S j < S (j + 1)
  · obtain ⟨N₀, _, hSN₀⟩ := (frequently_atTop.mp hfreq) 0
    let incSet (n : ℕ) : Finset ℕ := (Finset.Icc N₀ n).filter (fun j ↦ S j < S (j + 1))
    have hinc_ne {n : ℕ} (hn : N₀ ≤ n) : (incSet n).Nonempty :=
      ⟨N₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, hSN₀⟩⟩
    let τ : ℕ → ℕ := fun n ↦ if hn : N₀ ≤ n then (incSet n).max' (hinc_ne hn) else N₀
    have hτ_mem {n : ℕ} (hn : N₀ ≤ n) : τ n ∈ incSet n := by
      simp only [τ, hn, ↓reduceDIte]; exact Finset.max'_mem (incSet n) (hinc_ne hn)
    have hτ_ge {n : ℕ} (hn : N₀ ≤ n) : N₀ ≤ τ n :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hτ_mem hn)).1).1
    have hτ_le {n : ℕ} (hn : N₀ ≤ n) : τ n ≤ n :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hτ_mem hn)).1).2
    have hτ_inc {n : ℕ} (hn : N₀ ≤ n) : S (τ n) < S (τ n + 1) :=
      (Finset.mem_filter.mp (hτ_mem hn)).2
    have h_le_τ {n j : ℕ} (hn : N₀ ≤ n) (hjN : N₀ ≤ j) (hjn : j ≤ n) (hjS : S j < S (j + 1)) :
        j ≤ τ n := by
      simp only [τ, hn, ↓reduceDIte]
      exact Finset.le_max' (incSet n) j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjN, hjn⟩, hjS⟩)
    have hτ_atTop : Tendsto τ atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨j, hjM, hjS⟩ := (frequently_atTop.mp hfreq) (max M N₀)
      have hjN : N₀ ≤ j := (le_max_right M N₀).trans hjM
      exact ⟨j, fun n hn ↦ (le_max_left M N₀).trans (hjM.trans (h_le_τ (hjN.trans hn) hjN hn hjS))⟩
    have hS_le_τ {n : ℕ} (hn : N₀ ≤ n) : S n ≤ S (τ n + 1) := by
      have hdesc : ∀ k, τ n + k ≤ n → S (τ n + k) ≤ S (τ n + 1) := by
        intro k
        induction k with
        | zero => intro _; simp only [Nat.add_zero]; exact (hτ_inc hn).le
        | succ d ih =>
          intro hdk
          rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | _
          · exact le_rfl
          · have hnot_inc : ¬ (S (τ n + d) < S (τ n + d + 1)) := fun hlt ↦ by
              have hle := h_le_τ hn ((hτ_ge hn).trans (Nat.le_add_right _ d)) (by omega) hlt
              omega
            have hstep : S (τ n + (d + 1)) ≤ S (τ n + d) := by
              rw [← Nat.add_assoc]; exact not_lt.mp hnot_inc
            exact hstep.trans (ih (by omega))
      simpa only [Nat.add_sub_of_le (hτ_le hn)] using
        hdesc (n - τ n) (Nat.add_sub_of_le (hτ_le hn)).le
    have hξ_τ : Tendsto (fun n ↦ ξ (τ n)) atTop (𝓝 0) := by
      have hΘ_τ : Tendsto (fun n ↦ Θ (τ n)) atTop (𝓝 0) := hΘ.comp hτ_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΘ_τ
        (Eventually.of_forall fun n ↦ hξ (τ n)) ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      linarith [hτ_inc hn, hrec2 (τ n)]
    have hS_lt_V {n : ℕ} (hn : N₀ ≤ n) : S (τ n + 1) < V (τ n) := by
      have hinc := hτ_inc hn
      have hr1 := hrec1 (τ n)
      have hα0 := (hα (τ n)).1
      have hS_lt : S (τ n) < V (τ n) := lt_of_mul_lt_mul_left (by linarith) hα0.le
      have hpos : 0 < 1 - α (τ n) := sub_pos.mpr (hα (τ n)).2
      nlinarith
    have hV_τ_ev : ∀ ε > 0, ∀ᶠ n in atTop, V (τ n) ≤ ε := by
      intro ε hε
      by_contra hnot
      have hfreq_V : ∃ᶠ n in atTop, ε < V (τ n) :=
        (Filter.not_eventually.mp hnot).mono fun _ h ↦ not_le.mp h
      have hstep_exists : ∀ B : ℕ, ∃ n, B < τ n ∧ ε < V (τ n) := fun B ↦ by
        obtain ⟨M_B, hMB⟩ := eventually_atTop.mp (tendsto_atTop.mp hτ_atTop (B + 1))
        obtain ⟨n, hnM, hnV⟩ := (frequently_atTop.mp hfreq_V) M_B
        exact ⟨n, Nat.lt_of_succ_le (hMB n hnM), hnV⟩
      classical
      let ψ : ℕ → ℕ := fun k ↦ Nat.rec (Classical.choose (hstep_exists N₀))
        (fun _ prev ↦ Classical.choose (hstep_exists (τ prev))) k
      have hψ_zero_spec := Classical.choose_spec (hstep_exists N₀)
      have hψ_succ_spec (k : ℕ) : τ (ψ k) < τ (ψ (k + 1)) ∧ ε < V (τ (ψ (k + 1))) :=
        Classical.choose_spec (hstep_exists (τ (ψ k)))
      let φ : ℕ → ℕ := fun k ↦ τ (ψ k)
      have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hψ_succ_spec k).1
      have hV_φ_gt : ∀ k, ε < V (φ k) := fun k ↦ by
        cases k with
        | zero => exact hψ_zero_spec.2
        | succ m => exact (hψ_succ_spec m).2
      have hψ_atTop : Tendsto ψ atTop atTop := tendsto_atTop_atTop.mpr fun A ↦ by
        refine ⟨max A N₀ + 1, fun k hk ↦ ?_⟩
        have hφk_ge : k ≤ φ k := hφ_strict.id_le k
        have h1 : N₀ < max A N₀ + 1 := Nat.lt_succ_of_le (le_max_right A N₀)
        rcases le_or_gt N₀ (ψ k) with hψk_ge_N₀ | hlt
        · have hφ_le_ψ : φ k ≤ ψ k := hτ_le hψk_ge_N₀
          omega
        · have hτ_eq : φ k = N₀ := dite_eq_right_of_eq_false (eq_false (not_le.mpr hlt))
          omega
      have hls_le : limsup (fun k ↦ (V (φ k) : EReal)) atTop ≤ 0 :=
        hV φ hφ_strict (hξ_τ.comp hψ_atTop)
      obtain ⟨k₀, hk₀⟩ := (eventually_le_of_limsup_ereal_nonpos hls_le (half_pos hε)).exists
      linarith [hV_φ_gt k₀]
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hS n), fun ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop N₀, hV_τ_ev (ε / 2) (half_pos hε)] with n hn hVn
    exact (hS_le_τ hn).trans_lt ((hS_lt_V hn).trans (hVn.trans_lt (half_lt_self hε)))
  · exact he_yang_tendsto_zero_of_not_frequently hS hα hξ hrec1 hrec2 hα_div hΘ hV hfreq

/-- Eventual version of `Papers.arxiv_2505_03614.he_yang_tendsto_zero`, requiring nonnegativity of
$S_j, \xi_j$, $\alpha_j \in (0, 1)$, and both recurrence inequalities only eventually. -/
theorem he_yang_tendsto_zero_eventually {S α ξ V Θ : ℕ → ℝ}
    (hS : ∀ᶠ j in atTop, 0 ≤ S j) (hα : ∀ᶠ j in atTop, α j ∈ Set.Ioo 0 1)
    (hξ : ∀ᶠ j in atTop, 0 ≤ ξ j)
    (hrec1 : ∀ᶠ j in atTop, S (j + 1) ≤ (1 - α j) * S j + α j * V j)
    (hrec2 : ∀ᶠ j in atTop, S (j + 1) ≤ S j - ξ j + Θ j)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop) (hΘ : Tendsto Θ atTop (𝓝 0))
    (hV : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k ↦ ξ (φ k)) atTop (𝓝 0) →
      limsup (fun k ↦ (V (φ k) : EReal)) atTop ≤ 0) :
    Tendsto S atTop (𝓝 0) := by
  have hall : ∀ᶠ j in atTop,
      0 ≤ S j ∧ α j ∈ Set.Ioo 0 1 ∧ 0 ≤ ξ j ∧
        S (j + 1) ≤ (1 - α j) * S j + α j * V j ∧
        S (j + 1) ≤ S j - ξ j + Θ j := by
    filter_upwards [hS, hα, hξ, hrec1, hrec2] with j h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  have hα_shift_div : Tendsto (fun n ↦ ∑ j ∈ range n, α (N + j)) atTop atTop := by
    have hshift : Tendsto (fun n ↦ ∑ j ∈ range (n + N), α j) atTop atTop :=
      hα_div.comp (tendsto_add_atTop_nat N)
    have hsub : Tendsto (fun n ↦ (∑ j ∈ range (n + N), α j) + -(∑ j ∈ range N, α j))
        atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(∑ j ∈ range N, α j)) hshift
    refine hsub.congr fun n ↦ ?_
    rw [Nat.add_comm n N, sum_range_add]
    ring
  have hΘ_shift : Tendsto (fun j ↦ Θ (N + j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm] using hΘ.comp (tendsto_add_atTop_nat N)
  have hS_shift : Tendsto (fun j ↦ S (N + j)) atTop (𝓝 0) := by
    refine he_yang_tendsto_zero
      (fun j ↦ (hN (N + j) (Nat.le_add_right N j)).1)
      (fun j ↦ (hN (N + j) (Nat.le_add_right N j)).2.1)
      (fun j ↦ (hN (N + j) (Nat.le_add_right N j)).2.2.1)
      (fun j ↦ by
        simpa only [Nat.add_assoc] using (hN (N + j) (Nat.le_add_right N j)).2.2.2.1)
      (fun j ↦ by
        simpa only [Nat.add_assoc] using (hN (N + j) (Nat.le_add_right N j)).2.2.2.2)
      hα_shift_div
      hΘ_shift
      (fun φ hφ hξ_φ ↦ ?_)
    exact hV (fun k ↦ N + φ k) (fun a b hab ↦ Nat.add_lt_add_left (hφ hab) N) hξ_φ
  have hcomp := hS_shift.comp (tendsto_sub_atTop_nat N)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact congrArg S (Nat.add_sub_of_le hn)

private lemma limsup_ereal_add_le_zero {A B : ℕ → ℝ}
    (hA : limsup (fun k ↦ (A k : EReal)) atTop ≤ 0) (hB : Tendsto B atTop (𝓝 0)) :
    limsup (fun k ↦ ((A k + B k : ℝ) : EReal)) atTop ≤ 0 := by
  have hle_pos : ∀ c > (0 : ℝ), limsup (fun k ↦ ((A k + B k : ℝ) : EReal)) atTop ≤ (c : EReal) :=
    fun c hc ↦ by
      have hevA := eventually_le_of_limsup_ereal_nonpos hA (half_pos hc)
      have hevB := (tendsto_order.mp hB).2 (c / 2) (half_pos hc)
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hevA, hevB] with k hkA hkB
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine le_of_forall_gt fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact absurd hb (not_lt_of_ge bot_le)
  | coe ε =>
    have hε : 0 < ε := EReal.coe_pos.mp hb
    exact lt_of_le_of_lt (hle_pos (ε / 2) (half_pos hε))
      (EReal.coe_lt_coe_iff.mpr (half_lt_self hε))
  | top => exact lt_of_le_of_lt (hle_pos 1 zero_lt_one) (EReal.coe_lt_top 1)

/-- Perturbed He–Yang / Maingé convergence lemma with an additive summable nonnegative error
$\gamma_j$: if eventually $S_j \ge 0$, $\alpha_j \in (0, 1)$, $\xi_j \ge 0$,
$S_{j+1} \le (1 - \alpha_j) S_j + \alpha_j V_{0,j} + \gamma_j$, and
$S_{j+1} \le S_j - \xi_j + \Theta_j$, with $\gamma_j \ge 0$ summable,
$\sum_{j=0}^\infty \alpha_j = \infty$, $\Theta_j \to 0$, and $\xi_{\varphi(k)} \to 0 \Rightarrow
\limsup_{k \to \infty} V_{0,\varphi(k)} \le 0$ for all strictly increasing $\varphi$, then
$S_j \to 0$. -/
theorem he_yang_tendsto_zero_of_summable_add {S α ξ V₀ γ Θ : ℕ → ℝ}
    (hS : ∀ᶠ j in atTop, 0 ≤ S j) (hα : ∀ᶠ j in atTop, α j ∈ Set.Ioo 0 1)
    (hξ : ∀ᶠ j in atTop, 0 ≤ ξ j)
    (hrec1 : ∀ᶠ j in atTop, S (j + 1) ≤ (1 - α j) * S j + α j * V₀ j + γ j)
    (hrec2 : ∀ᶠ j in atTop, S (j + 1) ≤ S j - ξ j + Θ j)
    (hγ₀ : ∀ j, 0 ≤ γ j) (hγ_sum : Summable γ)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop)
    (hΘ : Tendsto Θ atTop (𝓝 0))
    (hV₀ : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k ↦ ξ (φ k)) atTop (𝓝 0) →
      limsup (fun k ↦ (V₀ (φ k) : EReal)) atTop ≤ 0) :
    Tendsto S atTop (𝓝 0) := by
  let tail : ℕ → ℝ := fun n ↦ ∑' k, γ (n + k)
  have htail_nonneg : ∀ n, 0 ≤ tail n := fun n ↦ tsum_nonneg fun k ↦ hγ₀ (n + k)
  have htail_step : ∀ n, tail n = γ n + tail (n + 1) := fun n ↦ by
    dsimp only [tail]
    have hshift : Summable (fun k ↦ γ (n + k)) := by
      simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hγ_sum
    rw [hshift.tsum_eq_zero_add, Nat.add_zero]
    exact congrArg (γ n + ·) (tsum_congr fun k ↦ by rw [Nat.add_right_comm n 1 k, Nat.add_assoc])
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (∑' k, γ k) - ∑ k ∈ range n, γ k) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, γ k)).sub hγ_sum.hasSum.tendsto_sum_nat
    refine hsub.congr fun n ↦ ?_
    have hsplit := hγ_sum.sum_add_tsum_nat_add n
    have heq : (∑' i, γ (i + n)) = tail n := tsum_congr fun i ↦ by rw [Nat.add_comm]
    linarith
  let S' : ℕ → ℝ := fun j ↦ S j + tail j
  let V' : ℕ → ℝ := fun j ↦ V₀ j + tail j
  let Θ' : ℕ → ℝ := fun j ↦ Θ j - γ j
  have hS' : ∀ᶠ j in atTop, 0 ≤ S' j := hS.mono fun j hj ↦ add_nonneg hj (htail_nonneg j)
  have hrec1' : ∀ᶠ j in atTop, S' (j + 1) ≤ (1 - α j) * S' j + α j * V' j := by
    filter_upwards [hrec1, hα] with j hr1 hαj; dsimp only [S', V']; linarith [htail_step j]
  have hrec2' : ∀ᶠ j in atTop, S' (j + 1) ≤ S' j - ξ j + Θ' j := by
    filter_upwards [hrec2] with j hr2; dsimp only [S', Θ']; linarith [htail_step j]
  have hΘ' : Tendsto Θ' atTop (𝓝 0) := by
    simpa [Θ', sub_zero] using hΘ.sub hγ_sum.tendsto_atTop_zero
  have hV' : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k ↦ ξ (φ k)) atTop (𝓝 0) →
      limsup (fun k ↦ (V' (φ k) : EReal)) atTop ≤ 0 := fun φ hφ hξ_φ ↦
    limsup_ereal_add_le_zero (hV₀ φ hφ hξ_φ) (htail_zero.comp hφ.tendsto_atTop)
  have hS'_zero := he_yang_tendsto_zero_eventually hS' hα hξ hrec1' hrec2' hα_div hΘ' hV'
  have hS_eq : S = fun j ↦ S' j - tail j := funext fun j ↦ by simp [S']
  rw [hS_eq]
  simpa [sub_zero] using hS'_zero.sub htail_zero

end HeYangConvergence

end Papers.arxiv_2505_03614
