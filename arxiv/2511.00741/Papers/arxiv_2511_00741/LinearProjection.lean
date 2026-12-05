module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Heon Lee, "Projected
   Subgradient Ascent for Convex Maximization", arXiv:2511.00741,
   https://arxiv.org/abs/2511.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Single Orthogonal Projection for Linear Optimization

Formalization under standard Lean axioms of single-projection linear optimization over nonempty
closed convex subsets of real Hilbert spaces:

1. **Linear maximizer sets and scaled orthogonal projections**: the optimal solution set
   $\mathcal{M}(c) = \{x \in S \mid \forall z \in S,\; \langle c, z \rangle \le
   \langle c, x \rangle\}$ (`linearMaximizerSet`), its closedness, convexity, nonemptiness under
   weak compactness or norm boundedness, unique minimum-distance optimal solution
   $x^* = P_{\mathcal{M}(c)}(x_0)$, and the scaled projection $x^\eta = P_S(x_0 + \eta c)$
   (`scaledProj`).
2. **Normal-cone characterizations**: inner-product reformulation of the convex normal cone,
   equivalence $y \in \mathcal{M}(x) \iff x \in N_S(y)$, and projection optimality
   $y = P_S(x) \iff x - y \in N_S(y)$.
3. **Finite-step suboptimality and diameter bounds**: the two-sided objective-value bound
   $0 \le \langle c, x^* \rangle - \langle c, x^\eta \rangle \le
   (\|x^* - x_0\|^2 - \|x^\eta - x_0\|^2) / (2\eta)$, norm bound
   $\|x^\eta - x_0\| \le \|x^* - x_0\|$, bounded-set diameter bound $\mathrm{diam}(S)^2 / (2\eta)$,
   and explicit $\varepsilon$-accuracy step-size selection.
4. **Planar unit-square separation witness**: for every $\eta > 1$ on
   $[-1, 1]^2 \subseteq \mathbb{R}^2$ with $x_0 = 0$ and $c = (1/(2\eta), 1)$, $x^* = (1, 1)$,
   $x^\eta = (1/2, 1)$, and $\|x^* - x^\eta\|^2 = 1/4$.
5. **Strong convergence via shifted normal-cone resolvents**: maximal monotonicity of
   $A = N_S - c$ (`shiftedNormalConeOp`), zero-set identification
   $\mathrm{zer}(N_S - c) = \mathcal{M}(c)$, resolvent identity
   $J_{\eta(N_S - c)}(x) = P_S(x + \eta c)$, strong convergence
   $P_S(x_0 + \eta c) \to P_{\mathcal{M}(c)}(x_0)$ as $\eta \to \infty$, and monotonicity of
   $\eta \mapsto \langle c, x^\eta \rangle$.
6. **Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witnesses**: joint hypothesis
   consistency on the unit ball of $\ell^2(\mathbb{N}, \mathbb{R})$, plus strict finite-step
   inexactness $x^\eta \neq x^*$ for all $\eta \in \mathbb{R}$ on smooth boundaries.

## Main declarations

- `Papers.arxiv_2511_00741.linearMaximizerSet`, `Papers.arxiv_2511_00741.scaledProj`
- `Papers.arxiv_2511_00741.isClosed_linearMaximizerSet`,
  `Papers.arxiv_2511_00741.convex_linearMaximizerSet`,
  `Papers.arxiv_2511_00741.linearMaximizerSet_nonempty_of_isCompact_toWeakSpace`,
  `Papers.arxiv_2511_00741.linearMaximizerSet_nonempty_of_isBounded`,
  `Papers.arxiv_2511_00741.existsUnique_closest_mem_linearMaximizerSet`
- `Papers.arxiv_2511_00741.mem_convexNormalCone_iff_forall_inner_le`,
  `Papers.arxiv_2511_00741.mem_linearMaximizerSet_iff_mem_convexNormalCone`,
  `Papers.arxiv_2511_00741.eq_nearestPointProj_iff_sub_mem_convexNormalCone`
- `Papers.arxiv_2511_00741.inner_closest_sub_scaledProj_bounds`,
  `Papers.arxiv_2511_00741.norm_scaledProj_sub_le`,
  `Papers.arxiv_2511_00741.inner_closest_sub_scaledProj_le_diam_sq`,
  `Papers.arxiv_2511_00741.inner_closest_sub_scaledProj_le_of_diam_sq_div_le`
- `Papers.arxiv_2511_00741.planarUnitSquare`, `Papers.arxiv_2511_00741.squareExampleCost`,
  `Papers.arxiv_2511_00741.exists_planarUnitSquare_norm_sub_sq_ge_quarter`
- `Papers.arxiv_2511_00741.shiftedNormalConeOp`,
  `Papers.arxiv_2511_00741.isMaximalMonotone_shiftedNormalConeOp`,
  `Papers.arxiv_2511_00741.zeroSet_shiftedNormalConeOp`,
  `Papers.arxiv_2511_00741.resolvent_shiftedNormalConeOp_eq_nearestPointProj`,
  `Papers.arxiv_2511_00741.tendsto_nearestPointProj_add_smul_atTop`,
  `Papers.arxiv_2511_00741.tendsto_scaledProj_atTop`
- `Papers.arxiv_2511_00741.inner_scaledProj_le_of_lt`,
  `Papers.arxiv_2511_00741.monotone_inner_scaledProj`
- `Papers.arxiv_2511_00741.exists_lpTwo_closedBall_tendsto_scaledProj`,
  `Papers.arxiv_2511_00741.scaledProj_lpTwo_closedBall_ne_maximizer`

## Source correspondence

Anchored to `projection.tex` (`\label{sec:reformulation}`,
lines 202–386):
- Section 2 setup (lines 205–224): `linearMaximizerSet`, `isClosed_linearMaximizerSet`,
  `convex_linearMaximizerSet`, `linearMaximizerSet_nonempty_of_isCompact_toWeakSpace`,
  `linearMaximizerSet_nonempty_of_isBounded`, `existsUnique_closest_mem_linearMaximizerSet`,
  `closest_mem_linearMaximizerSet_iff_eq_nearestPointProj`, `scaledProj`.
- Normal cone definition (lines 276–280): `mem_convexNormalCone_iff_forall_inner_le`.
- `\label{lem: lin opt normal cone}` (Lemma 2.2): `mem_linearMaximizerSet_iff_mem_convexNormalCone`,
  `mem_linearMaximizerSet_iff_mem_convexNormalCone'`.
- `\label{lem: proj normal cone}` (Lemma 2.3): `eq_nearestPointProj_iff_sub_mem_convexNormalCone`,
  `eq_nearestPointProj_iff_sub_mem_convexNormalCone'`.
- `\label{lemma:bounds}` (Lemma 2.4): `inner_closest_sub_scaledProj_bounds`,
  `norm_scaledProj_sub_le`.
- `\label{prop:diam}` (Observation 2.5, lines 316–324): `inner_closest_sub_scaledProj_le_diam_sq`,
  `inner_closest_sub_scaledProj_le_of_diam_sq_div_le`,
  `inner_closest_sub_scaledProj_diam_sq_div_le`.
- `\label{ex:bound-tight-square}` (Example 2.6): `planarUnitSquare`, `squareExampleCost`,
  `nearestPointProj_linearMaximizerSet_squareExampleCost`,
  `scaledProj_planarUnitSquare_squareExampleCost`,
  `norm_nearestPointProj_sub_scaledProj_squareExampleCost_sq`,
  `exists_planarUnitSquare_norm_sub_sq_ge_quarter`.
- `\label{thm:x+eta c converges}` (Theorem 2.7): `shiftedNormalConeOp`,
  `isMaximalMonotone_shiftedNormalConeOp`, `zeroSet_shiftedNormalConeOp`,
  `resolvent_shiftedNormalConeOp_eq_nearestPointProj`, `tendsto_nearestPointProj_add_smul_atTop`,
  `tendsto_scaledProj_atTop`, `tendsto_inner_scaledProj_atTop`.
- `\label{prop:grow}` (Proposition 2.8): `inner_scaledProj_le_of_lt`, `monotone_inner_scaledProj`.
- Smooth infinite-dimensional remarks (lines 154, 249–252): `not_finiteDimensional_lpTwo`,
  `linearMaximizerSet_lpTwo_closedBall_single_zero`,
  `exists_lpTwo_closedBall_tendsto_scaledProj`, `scaledProj_lpTwo_closedBall_ne_maximizer`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00741

/-! ### Linear Maximizer Set and Scaled Orthogonal Projection -/

section LinearMaximizerAndScaledProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set of maximizers $\mathcal{M}(c) = \{x \in S \mid \forall z \in S,\;
\langle c, z \rangle \le \langle c, x \rangle\}$ of the linear objective
$x \mapsto \langle c, x \rangle$ over $S \subseteq H$. -/
def linearMaximizerSet (S : Set H) (c : H) : Set H :=
  {x ∈ S | ∀ z ∈ S, ⟪c, z⟫_ℝ ≤ ⟪c, x⟫_ℝ}

/-- Definitional unfolding of `linearMaximizerSet`. -/
theorem linearMaximizerSet_def (S : Set H) (c : H) :
    linearMaximizerSet S c = {x ∈ S | ∀ z ∈ S, ⟪c, z⟫_ℝ ≤ ⟪c, x⟫_ℝ} := rfl

/-- Membership characterization for `linearMaximizerSet`. -/
@[simp, grind =]
theorem mem_linearMaximizerSet_iff {S : Set H} {c x : H} :
    x ∈ linearMaximizerSet S c ↔ x ∈ S ∧ ∀ z ∈ S, ⟪c, z⟫_ℝ ≤ ⟪c, x⟫_ℝ := Iff.rfl

/-- Every element of `linearMaximizerSet S c` belongs to `S`. -/
theorem linearMaximizerSet_subset (S : Set H) (c : H) :
    linearMaximizerSet S c ⊆ S :=
  fun _ hx ↦ hx.1

/-- Equivalence between `linearMaximizerSet S c` membership and `IsMaxOn (fun z ↦ ⟪c, z⟫_ℝ) S`. -/
theorem mem_linearMaximizerSet_iff_isMaxOn {S : Set H} {c x : H} :
    x ∈ linearMaximizerSet S c ↔ x ∈ S ∧ IsMaxOn (fun z ↦ ⟪c, z⟫_ℝ) S x := Iff.rfl

/-- If `linearMaximizerSet S c` is nonempty, then the feasible set `S` is nonempty. -/
theorem nonempty_of_linearMaximizerSet_nonempty {S : Set H} {c : H}
    (hMc : (linearMaximizerSet S c).Nonempty) : S.Nonempty :=
  hMc.mono (linearMaximizerSet_subset S c)

/-- If $S \subseteq H$ is norm-closed, then $\mathcal{M}(c)$ is norm-closed for every $c \in H$. -/
theorem isClosed_linearMaximizerSet {S : Set H} (hS : IsClosed S) (c : H) :
    IsClosed (linearMaximizerSet S c) := by
  have heq : linearMaximizerSet S c = S ∩ ⋂ z ∈ S, {x : H | ⟪c, z⟫_ℝ ≤ ⟪c, x⟫_ℝ} := by
    ext x
    simp [linearMaximizerSet_def]
  rw [heq]
  exact hS.inter <| isClosed_biInter fun _ _ ↦
    isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- If $S \subseteq H$ is convex, then $\mathcal{M}(c)$ is convex for every $c \in H$. -/
theorem convex_linearMaximizerSet {S : Set H} (hS : Convex ℝ S) (c : H) :
    Convex ℝ (linearMaximizerSet S c) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hS hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx₁.2 z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hx₂.2 z hz) hb
  linarith [show a * ⟪c, z⟫_ℝ + b * ⟪c, z⟫_ℝ = ⟪c, z⟫_ℝ by rw [← add_mul, hab, one_mul]]

/-- If $S \subseteq H$ is nonempty and weakly compact, then the linear objective
$x \mapsto \langle c, x \rangle$ attains its maximum on $S$, so $\mathcal{M}(c)$ is nonempty. -/
theorem linearMaximizerSet_nonempty_of_isCompact_toWeakSpace {S : Set H} (hS_ne : S.Nonempty)
    (hS_wk : IsCompact (toWeakSpace ℝ H '' S)) (c : H) :
    (linearMaximizerSet S c).Nonempty := by
  let φ : WeakSpace ℝ H → ℝ := WeakBilin.eval (topDualPairing ℝ H).flip (innerSL ℝ c)
  have hφ_cont : Continuous φ := WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ c)
  obtain ⟨w, ⟨x, hxS, rfl⟩, hmax⟩ := hS_wk.exists_isMaxOn (hS_ne.image _) hφ_cont.continuousOn
  refine ⟨x, hxS, fun z hz ↦ ?_⟩
  exact hmax (mem_image_of_mem _ hz)

/-- In a real Hilbert space, every nonempty closed convex bounded subset $S \subseteq H$ is weakly
compact, hence $\mathcal{M}(c)$ is nonempty for every $c \in H$. -/
theorem linearMaximizerSet_nonempty_of_isBounded [CompleteSpace H] {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_bdd : IsBounded S) (c : H) :
    (linearMaximizerSet S c).Nonempty :=
  linearMaximizerSet_nonempty_of_isCompact_toWeakSpace hS_ne
    (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hS_closed hS_conv hS_bdd) c

private lemma mem_unpSet_of_isClosed_convex [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) : x ∈ Metric.unpSet C := by
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
  trivial

/-- When $S$ is closed and convex and $\mathcal{M}(c)$ is nonempty, the orthogonal projection
$P_{\mathcal{M}(c)}(x_0)$ belongs to $\mathcal{M}(c)$. -/
theorem nearestPointProj_linearMaximizerSet_mem [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H}
    (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H) :
    Metric.nearestPointProj (linearMaximizerSet S c) x₀ ∈ linearMaximizerSet S c :=
  Metric.nearestPointProj_mem_of_mem_unpSet <|
    mem_unpSet_of_isClosed_convex hMc (isClosed_linearMaximizerSet hS_closed c)
      (convex_linearMaximizerSet hS_conv c) x₀

/-- Characterization of the closest linear maximizer to $x_0$ as the orthogonal projection
`Metric.nearestPointProj (linearMaximizerSet S c) x₀`. -/
theorem closest_mem_linearMaximizerSet_iff_eq_nearestPointProj [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H}
    (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H) {x : H} :
    (x ∈ linearMaximizerSet S c ∧ ∀ y ∈ linearMaximizerSet S c, ‖x - x₀‖ ≤ ‖y - x₀‖) ↔
      x = Metric.nearestPointProj (linearMaximizerSet S c) x₀ := by
  have hunp : x₀ ∈ Metric.unpSet (linearMaximizerSet S c) :=
    mem_unpSet_of_isClosed_convex hMc (isClosed_linearMaximizerSet hS_closed c)
      (convex_linearMaximizerSet hS_conv c) x₀
  have hiff : (x ∈ linearMaximizerSet S c ∧ ∀ y ∈ linearMaximizerSet S c, ‖x - x₀‖ ≤ ‖y - x₀‖) ↔
      x ∈ Metric.metricProjSet (linearMaximizerSet S c) x₀ := by
    rw [Metric.mem_metricProjSet_iff_norm]
    exact and_congr_right' (forall₂_congr fun y _ ↦ by rw [norm_sub_rev x x₀, norm_sub_rev y x₀])
  rw [hiff, Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp, Set.mem_singleton_iff]

/-- Existence and uniqueness of the element $x^* \in \mathcal{M}(c)$ minimizing $\|x - x_0\|$ over
$\mathcal{M}(c)$ when $S$ is closed and convex and $\mathcal{M}(c)$ is nonempty. -/
theorem existsUnique_closest_mem_linearMaximizerSet [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H}
    (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H) :
    ∃! x : H, x ∈ linearMaximizerSet S c ∧ ∀ y ∈ linearMaximizerSet S c, ‖x - x₀‖ ≤ ‖y - x₀‖ := by
  refine ⟨Metric.nearestPointProj (linearMaximizerSet S c) x₀,
    (closest_mem_linearMaximizerSet_iff_eq_nearestPointProj hS_closed hS_conv hMc x₀).mpr rfl,
    fun x hx ↦
      (closest_mem_linearMaximizerSet_iff_eq_nearestPointProj hS_closed hS_conv hMc x₀).mp hx⟩

/-- The scaled orthogonal projection $x^\eta = P_S(x_0 + \eta c)$ approximating the closest linear
maximizer of $\langle c, \cdot \rangle$ over $S$. -/
noncomputable def scaledProj (S : Set H) (x₀ c : H) (η : ℝ) : H :=
  Metric.nearestPointProj S (x₀ + η • c)

/-- Definitional unfolding of `scaledProj`. -/
theorem scaledProj_def (S : Set H) (x₀ c : H) (η : ℝ) :
    scaledProj S x₀ c η = Metric.nearestPointProj S (x₀ + η • c) := rfl

/-- At step size $\eta = 0$, `scaledProj S x₀ c 0` reduces to $P_S(x_0)$. -/
@[simp, grind =]
theorem scaledProj_zero (S : Set H) (x₀ c : H) :
    scaledProj S x₀ c 0 = Metric.nearestPointProj S x₀ := by
  simp [scaledProj_def]

/-- For a nonempty closed convex subset $S$ of a real Hilbert space, $x^\eta \in S$ for all
$x_0, c \in H$ and $\eta \in \mathbb{R}$. -/
theorem scaledProj_mem [CompleteSpace H] {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (x₀ c : H) (η : ℝ) :
    scaledProj S x₀ c η ∈ S :=
  Metric.nearestPointProj_mem_of_mem_unpSet
    (mem_unpSet_of_isClosed_convex hS_ne hS_closed hS_conv (x₀ + η • c))

/-- Metric optimality of $x^\eta$: for closed convex $S$ and every $z \in S$,
$\|(x_0 + \eta c) - x^\eta\| \le \|(x_0 + \eta c) - z\|$. -/
theorem norm_scaledProj_sub_le_of_mem [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (x₀ c : H) (η : ℝ) {z : H} (hz : z ∈ S) :
    ‖(x₀ + η • c) - scaledProj S x₀ c η‖ ≤ ‖(x₀ + η • c) - z‖ := by
  have hunp : x₀ + η • c ∈ Metric.unpSet S :=
    mem_unpSet_of_isClosed_convex ⟨z, hz⟩ hS_closed hS_conv (x₀ + η • c)
  have hmem := Metric.nearestPointProj_mem_metricProjSet
    (Metric.metricProjSet_nonempty_of_mem_unpSet hunp)
  exact (Metric.mem_metricProjSet_iff_norm.mp hmem).2 z hz

end LinearMaximizerAndScaledProj

/-! ### Normal-Cone Characterizations of Linear Maximizers and Projections -/

section NormalConeCharacterizations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At a feasible point $x \in S$, a vector $y \in H$ belongs to the convex normal cone $N_S(x)$
if and only if $\langle y, z \rangle \le \langle y, x \rangle$ for all $z \in S$. -/
theorem mem_convexNormalCone_iff_forall_inner_le {S : Set H} {x y : H} (hx : x ∈ S) :
    y ∈ VariationalAnalysis.convexNormalCone S x ↔ ∀ z ∈ S, ⟪y, z⟫_ℝ ≤ ⟪y, x⟫_ℝ := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff, and_iff_right hx]
  exact forall₂_congr fun z _ ↦ by rw [inner_sub_right, sub_nonpos]

/-- Unconditional equivalence between linear maximality $y \in \mathcal{M}(x)$ and normal-cone
membership $x \in N_S(y)$ without assuming $y \in S$ upfront. -/
theorem mem_linearMaximizerSet_iff_mem_convexNormalCone' {S : Set H} {x y : H} :
    y ∈ linearMaximizerSet S x ↔ x ∈ VariationalAnalysis.convexNormalCone S y := by
  rw [mem_linearMaximizerSet_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  exact and_congr_right' (forall₂_congr fun z _ ↦ by rw [inner_sub_right, sub_nonpos])

/-- For $x \in H$ and $y \in S$, $y$ maximizes $\langle x, \cdot \rangle$ over $S$ if and only if
$x \in N_S(y)$. -/
theorem mem_linearMaximizerSet_iff_mem_convexNormalCone {S : Set H} {x y : H} (hy : y ∈ S) :
    y ∈ linearMaximizerSet S x ↔ x ∈ VariationalAnalysis.convexNormalCone S y := by
  rw [mem_linearMaximizerSet_iff, mem_convexNormalCone_iff_forall_inner_le hy, and_iff_right hy]

/-- For a nonempty closed convex subset $S \subseteq H$, $x \in H$, and $y \in S$,
$y = P_S(x)$ if and only if $x - y \in N_S(y)$. -/
theorem eq_nearestPointProj_iff_sub_mem_convexNormalCone [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : H) {y : H}
    (hy : y ∈ S) :
    y = Metric.nearestPointProj S x ↔ x - y ∈ VariationalAnalysis.convexNormalCone S y := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hS_ne hS_closed hS_conv hy,
    add_sub_cancel, eq_comm]

/-- Unconditional projection-normal-cone equivalence for nonempty closed convex $S \subseteq H$:
for arbitrary $x, y \in H$, $y = P_S(x) \iff x - y \in N_S(y)$. -/
theorem eq_nearestPointProj_iff_sub_mem_convexNormalCone' [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x y : H} :
    y = Metric.nearestPointProj S x ↔ x - y ∈ VariationalAnalysis.convexNormalCone S y := by
  by_cases hy : y ∈ S
  · exact eq_nearestPointProj_iff_sub_mem_convexNormalCone hS_ne hS_closed hS_conv x hy
  · refine ⟨fun heq ↦ False.elim (hy ?_), fun hmem ↦
      False.elim (hy (VariationalAnalysis.mem_convexNormalCone_iff.mp hmem).1)⟩
    rw [heq]
    exact Metric.nearestPointProj_mem_of_mem_unpSet
      (mem_unpSet_of_isClosed_convex hS_ne hS_closed hS_conv x)

end NormalConeCharacterizations

/-! ### Finite-Step Objective-Value and Diameter Bounds -/

section SuboptimalityBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Two-sided objective suboptimality bound for $x^\eta = P_S(x_0 + \eta c)$ and
$x^* = P_{\mathcal{M}(c)}(x_0)$: for every $\eta > 0$,
$0 \le \langle c, x^* \rangle - \langle c, x^\eta \rangle \le
(\|x^* - x_0\|^2 - \|x^\eta - x_0\|^2) / (2\eta)$. -/
theorem inner_closest_sub_scaledProj_bounds {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {c : H} (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H)
    {η : ℝ} (hη : 0 < η) :
    0 ≤ ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c η⟫_ℝ ∧
      ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c η⟫_ℝ ≤
          (‖Metric.nearestPointProj (linearMaximizerSet S c) x₀ - x₀‖ ^ 2 -
            ‖scaledProj S x₀ c η - x₀‖ ^ 2) / (2 * η) := by
  set xStar : H := Metric.nearestPointProj (linearMaximizerSet S c) x₀
  set xEta : H := scaledProj S x₀ c η
  have hxStar_mem : xStar ∈ linearMaximizerSet S c :=
    nearestPointProj_linearMaximizerSet_mem hS_closed hS_conv hMc x₀
  have hxEta_mem : xEta ∈ S :=
    scaledProj_mem ⟨xStar, hxStar_mem.1⟩ hS_closed hS_conv x₀ c η
  have hlow : 0 ≤ ⟪c, xStar⟫_ℝ - ⟪c, xEta⟫_ℝ :=
    sub_nonneg.mpr (hxStar_mem.2 xEta hxEta_mem)
  have hdist : ‖(x₀ + η • c) - xEta‖ ≤ ‖(x₀ + η • c) - xStar‖ :=
    norm_scaledProj_sub_le_of_mem hS_closed hS_conv x₀ c η hxStar_mem.1
  have hsq : ‖(x₀ + η • c) - xEta‖ ^ 2 ≤ ‖(x₀ + η • c) - xStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hexp : ∀ y : H, ‖(x₀ + η • c) - y‖ ^ 2 =
      ‖η • c‖ ^ 2 - 2 * η * ⟪c, y⟫_ℝ + 2 * η * ⟪c, x₀⟫_ℝ + ‖y - x₀‖ ^ 2 := fun y ↦ by
    rw [show (x₀ + η • c) - y = η • c - (y - x₀) by abel, norm_sub_sq_real,
      real_inner_smul_left, inner_sub_right]
    ring
  rw [hexp xEta, hexp xStar] at hsq
  have htwo_eta : 0 < 2 * η := by positivity
  refine ⟨hlow, (le_div_iff₀ htwo_eta).mpr ?_⟩
  linarith

/-- For every $\eta > 0$, the scaled projection $x^\eta$ lies in the closed ball around $x_0$ of
radius $\|x^* - x_0\|$: $\|x^\eta - x_0\| \le \|x^* - x_0\|$. -/
theorem norm_scaledProj_sub_le {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {c : H} (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H) {η : ℝ} (hη : 0 < η) :
    ‖scaledProj S x₀ c η - x₀‖ ≤
      ‖Metric.nearestPointProj (linearMaximizerSet S c) x₀ - x₀‖ := by
  obtain ⟨hlow, hupp⟩ := inner_closest_sub_scaledProj_bounds hS_closed hS_conv hMc x₀ hη
  have htwo_eta : 0 < 2 * η := by positivity
  have hdiff_nonneg : 0 ≤ ‖Metric.nearestPointProj (linearMaximizerSet S c) x₀ - x₀‖ ^ 2 -
      ‖scaledProj S x₀ c η - x₀‖ ^ 2 := by
    simpa using (le_div_iff₀ htwo_eta).mp (hlow.trans hupp)
  nlinarith [norm_nonneg (scaledProj S x₀ c η - x₀),
    norm_nonneg (Metric.nearestPointProj (linearMaximizerSet S c) x₀ - x₀)]

/-- Diameter suboptimality bound for bounded closed convex $S \subseteq H$: when $x_0 \in S$ and
$\eta > 0$, $0 \le \langle c, x^* \rangle - \langle c, x^\eta \rangle \le
\mathrm{diam}(S)^2 / (2\eta)$. -/
theorem inner_closest_sub_scaledProj_le_diam_sq {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_bdd : IsBounded S) {x₀ : H} (hx₀ : x₀ ∈ S) (c : H)
    {η : ℝ} (hη : 0 < η) :
    0 ≤ ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c η⟫_ℝ ∧
      ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c η⟫_ℝ ≤ Metric.diam S ^ 2 / (2 * η) := by
  have hMc : (linearMaximizerSet S c).Nonempty :=
    linearMaximizerSet_nonempty_of_isBounded ⟨x₀, hx₀⟩ hS_closed hS_conv hS_bdd c
  obtain ⟨hlow, hupp⟩ := inner_closest_sub_scaledProj_bounds hS_closed hS_conv hMc x₀ hη
  set xStar : H := Metric.nearestPointProj (linearMaximizerSet S c) x₀
  have hxStar_S : xStar ∈ S :=
    (nearestPointProj_linearMaximizerSet_mem hS_closed hS_conv hMc x₀).1
  have hdiam : ‖xStar - x₀‖ ≤ Metric.diam S := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hS_bdd hxStar_S hx₀
  have hsq_le : ‖xStar - x₀‖ ^ 2 - ‖scaledProj S x₀ c η - x₀‖ ^ 2 ≤ Metric.diam S ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg (xStar - x₀)) hdiam 2,
      sq_nonneg ‖scaledProj S x₀ c η - x₀‖]
  exact ⟨hlow, hupp.trans (div_le_div_of_nonneg_right hsq_le (by positivity))⟩

/-- Step-size guarantee for bounded closed convex $S$: if $x_0 \in S$, $\varepsilon > 0$,
$\eta > 0$, and $\mathrm{diam}(S)^2 / (2\varepsilon) \le \eta$, then
$0 \le \langle c, x^* \rangle - \langle c, x^\eta \rangle \le \varepsilon$. -/
theorem inner_closest_sub_scaledProj_le_of_diam_sq_div_le {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_bdd : IsBounded S) {x₀ : H} (hx₀ : x₀ ∈ S) (c : H)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη_ge : Metric.diam S ^ 2 / (2 * ε) ≤ η) :
    0 ≤ ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c η⟫_ℝ ∧
      ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c η⟫_ℝ ≤ ε := by
  obtain ⟨hlow, hupp⟩ :=
    inner_closest_sub_scaledProj_le_diam_sq hS_closed hS_conv hS_bdd hx₀ c hη
  have h2ε : 0 < 2 * ε := by positivity
  have h2η : 0 < 2 * η := by positivity
  have hmul : Metric.diam S ^ 2 ≤ ε * (2 * η) := by
    have h1 := (div_le_iff₀ h2ε).mp hη_ge
    linarith
  exact ⟨hlow, hupp.trans ((div_le_iff₀ h2η).mpr hmul)⟩

/-- Exact step-size substitution $\eta = \mathrm{diam}(S)^2 / (2\varepsilon)$ for any
$\varepsilon > 0$ and $x_0 \in S$ (handling both singleton sets with $\mathrm{diam}(S) = 0$ and
non-singleton sets):
$0 \le \langle c, x^* \rangle - \langle c, x^{\mathrm{diam}(S)^2 / (2\varepsilon)} \rangle
\le \varepsilon$. -/
theorem inner_closest_sub_scaledProj_diam_sq_div_le {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_bdd : IsBounded S) {x₀ : H} (hx₀ : x₀ ∈ S) (c : H)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c (Metric.diam S ^ 2 / (2 * ε))⟫_ℝ ∧
      ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ -
        ⟪c, scaledProj S x₀ c (Metric.diam S ^ 2 / (2 * ε))⟫_ℝ ≤ ε := by
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := S)) with hdiam0 | hdiam_pos
  · have hMc : (linearMaximizerSet S c).Nonempty :=
      linearMaximizerSet_nonempty_of_isBounded ⟨x₀, hx₀⟩ hS_closed hS_conv hS_bdd c
    have hxStar_S : Metric.nearestPointProj (linearMaximizerSet S c) x₀ ∈ S :=
      (nearestPointProj_linearMaximizerSet_mem hS_closed hS_conv hMc x₀).1
    have hxEta_S : scaledProj S x₀ c (Metric.diam S ^ 2 / (2 * ε)) ∈ S :=
      scaledProj_mem ⟨x₀, hx₀⟩ hS_closed hS_conv x₀ c _
    have heq_x₀ : ∀ z ∈ S, z = x₀ := fun z hz ↦
      dist_le_zero.mp ((Metric.dist_le_diam_of_mem hS_bdd hz hx₀).trans_eq hdiam0.symm)
    rw [heq_x₀ _ hxStar_S, heq_x₀ _ hxEta_S, sub_self]
    exact ⟨le_rfl, hε.le⟩
  · exact inner_closest_sub_scaledProj_le_of_diam_sq_div_le hS_closed hS_conv hS_bdd hx₀ c hε
      (by positivity) le_rfl

end SuboptimalityBounds

/-! ### Planar Unit-Square Separation Witness -/

section PlanarSquareExample

/-- The closed planar square $[-1, 1]^2 \subseteq \mathbb{R}^2$ centered at the origin with
vertices $(\pm 1, \pm 1)$. -/
def planarUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `planarUnitSquare`. -/
theorem planarUnitSquare_def :
    planarUnitSquare =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `planarUnitSquare`. -/
@[simp, grind =]
theorem mem_planarUnitSquare_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarUnitSquare ↔ p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The planar unit square `planarUnitSquare` is nonempty (containing the origin). -/
theorem nonempty_planarUnitSquare : planarUnitSquare.Nonempty :=
  ⟨0, ⟨by norm_num, by norm_num⟩⟩

/-- The planar unit square `planarUnitSquare` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarUnitSquare : IsClosed planarUnitSquare := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous
  exact (isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)

/-- The planar unit square `planarUnitSquare` is convex. -/
theorem convex_planarUnitSquare : Convex ℝ planarUnitSquare := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_⟩
  · exact convex_Icc (-1 : ℝ) 1 hp.1 hq.1 ha hb hab
  · exact convex_Icc (-1 : ℝ) 1 hp.2 hq.2 ha hb hab

/-- The planar unit square `planarUnitSquare` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_planarUnitSquare : IsBounded planarUnitSquare := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq0 : p 0 ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
  have hsq1 : p 1 ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2]
  have hnorm_sq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith
  nlinarith [norm_nonneg p]

/-- The scale-dependent cost vector $c = (1 / (2\eta), 1) \in \mathbb{R}^2$ witnessing persistent
distance gap $\|x^* - x^\eta\|^2 = 1/4$ on `planarUnitSquare` for every $\eta > 1$. -/
noncomputable def squareExampleCost (η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / (2 * η), 1]

/-- Definitional unfolding of `squareExampleCost`. -/
theorem squareExampleCost_def (η : ℝ) :
    squareExampleCost η = !₂[1 / (2 * η), 1] := rfl

/-- First coordinate of `squareExampleCost η`. -/
@[simp, grind =]
theorem squareExampleCost_apply_zero (η : ℝ) :
    squareExampleCost η 0 = 1 / (2 * η) := rfl

/-- Second coordinate of `squareExampleCost η`. -/
@[simp, grind =]
theorem squareExampleCost_apply_one (η : ℝ) :
    squareExampleCost η 1 = 1 := rfl

/-- For every $\eta > 0$, the unique linear maximizer of `squareExampleCost η` over
`planarUnitSquare` is the corner $(1, 1)$. -/
theorem linearMaximizerSet_planarUnitSquare_squareExampleCost {η : ℝ} (hη : 0 < η) :
    linearMaximizerSet planarUnitSquare (squareExampleCost η) = {!₂[(1 : ℝ), 1]} := by
  have hc0_pos : 0 < 1 / (2 * η) := by positivity
  let corner : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have hcorner0 : corner 0 = 1 := rfl
  have hcorner1 : corner 1 = 1 := rfl
  have hcorner : corner ∈ planarUnitSquare :=
    ⟨⟨by norm_num [hcorner0], by norm_num [hcorner0]⟩,
      ⟨by norm_num [hcorner1], by norm_num [hcorner1]⟩⟩
  ext p
  simp only [mem_linearMaximizerSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hmax⟩
    have hineq := hmax corner hcorner
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hineq
    simp only [squareExampleCost_apply_zero, squareExampleCost_apply_one, hcorner0, hcorner1,
      RCLike.inner_apply, conj_trivial] at hineq
    have hp0_le : p 0 ≤ 1 := hp.1.2
    have hp1_le : p 1 ≤ 1 := hp.2.2
    have hp0_eq : p 0 = 1 := by nlinarith
    have hp1_eq : p 1 = 1 := by nlinarith
    ext i
    fin_cases i
    · exact hp0_eq
    · exact hp1_eq
  · rintro rfl
    refine ⟨hcorner, fun z hz ↦ ?_⟩
    change ⟪squareExampleCost η, z⟫_ℝ ≤ ⟪squareExampleCost η, corner⟫_ℝ
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [squareExampleCost_apply_zero, squareExampleCost_apply_one, hcorner0, hcorner1,
      RCLike.inner_apply, conj_trivial]
    have hz0_le : z 0 ≤ 1 := hz.1.2
    have hz1_le : z 1 ≤ 1 := hz.2.2
    nlinarith

/-- For every $\eta > 1$, the closest linear maximizer $x^* = P_{\mathcal{M}(c)}(0)$ for
$c = (1 / (2\eta), 1)$ on `planarUnitSquare` is $(1, 1)$. -/
theorem nearestPointProj_linearMaximizerSet_squareExampleCost {η : ℝ} (hη : 1 < η) :
    Metric.nearestPointProj
      (linearMaximizerSet planarUnitSquare (squareExampleCost η)) 0 = !₂[(1 : ℝ), 1] := by
  have hη_pos : 0 < η := zero_lt_one.trans hη
  rw [linearMaximizerSet_planarUnitSquare_squareExampleCost hη_pos]
  symm
  rw [eq_nearestPointProj_iff_sub_mem_convexNormalCone ⟨!₂[(1 : ℝ), 1], rfl⟩
    isClosed_singleton (convex_singleton _) 0 (Set.mem_singleton _)]
  rw [mem_convexNormalCone_iff_forall_inner_le (Set.mem_singleton _)]
  intro z hz
  rw [Set.mem_singleton_iff.mp hz]

/-- For every $\eta > 1$, the scaled projection $x^\eta = P_S(0 + \eta c)$ for
$c = (1 / (2\eta), 1)$ on `planarUnitSquare` equals $(1 / 2, 1)$. -/
theorem scaledProj_planarUnitSquare_squareExampleCost {η : ℝ} (hη : 1 < η) :
    scaledProj planarUnitSquare 0 (squareExampleCost η) η = !₂[(1 / 2 : ℝ), 1] := by
  have hη_ne : η ≠ 0 := (zero_lt_one.trans hη).ne'
  have hp_mem : (!₂[(1 / 2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ planarUnitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [scaledProj_def]
  symm
  rw [eq_nearestPointProj_iff_sub_mem_convexNormalCone nonempty_planarUnitSquare
    isClosed_planarUnitSquare convex_planarUnitSquare (0 + η • squareExampleCost η) hp_mem]
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨hp_mem, fun z hz ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : ((0 : EuclideanSpace ℝ (Fin 2)) + η • squareExampleCost η - !₂[(1 / 2 : ℝ), 1]) 0 =
      0 := by
    change 0 + η * (1 / (2 * η)) - 1 / 2 = 0
    field_simp [hη_ne]
    ring
  have h1 : ((0 : EuclideanSpace ℝ (Fin 2)) + η • squareExampleCost η - !₂[(1 / 2 : ℝ), 1]) 1 =
      η - 1 := by
    change 0 + η * 1 - 1 = η - 1
    ring
  have hz1 : (z - !₂[(1 / 2 : ℝ), 1]) 1 = z 1 - 1 := rfl
  rw [h0, h1, hz1]
  simp only [RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
  nlinarith [hz.2.2]

/-- Exact squared-distance evaluation $\|x^* - x^\eta\|^2 = 1/4$ on `planarUnitSquare` for
$x_0 = 0$, $c = (1 / (2\eta), 1)$, and $\eta > 1$. -/
theorem norm_nearestPointProj_sub_scaledProj_squareExampleCost_sq {η : ℝ} (hη : 1 < η) :
    ‖Metric.nearestPointProj (linearMaximizerSet planarUnitSquare (squareExampleCost η)) 0 -
      scaledProj planarUnitSquare 0 (squareExampleCost η) η‖ ^ 2 = 1 / 4 := by
  rw [nearestPointProj_linearMaximizerSet_squareExampleCost hη,
    scaledProj_planarUnitSquare_squareExampleCost hη, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  change (1 - 1 / 2 : ℝ) ^ 2 + (1 - 1 : ℝ) ^ 2 = 1 / 4
  norm_num

/-- For every $\eta > 1$, there exists a cost vector $c \in \mathbb{R}^2$ on `planarUnitSquare`
with nonempty maximizer set $\mathcal{M}(c)$ such that $\|x^* - x^\eta\|^2 \ge 1/4$ at $x_0 = 0$. -/
theorem exists_planarUnitSquare_norm_sub_sq_ge_quarter {η : ℝ} (hη : 1 < η) :
    ∃ c : EuclideanSpace ℝ (Fin 2),
      (linearMaximizerSet planarUnitSquare c).Nonempty ∧
        (1 / 4 : ℝ) ≤ ‖Metric.nearestPointProj (linearMaximizerSet planarUnitSquare c) 0 -
          scaledProj planarUnitSquare 0 c η‖ ^ 2 := by
  refine ⟨squareExampleCost η, ?_,
    (norm_nearestPointProj_sub_scaledProj_squareExampleCost_sq hη).ge⟩
  rw [linearMaximizerSet_planarUnitSquare_squareExampleCost (zero_lt_one.trans hη)]
  exact Set.singleton_nonempty _

end PlanarSquareExample

/-! ### Shifted Normal-Cone Operator and Strong Convergence as $\eta \to \infty$ -/

section ShiftedNormalConeConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The shifted normal-cone set-valued operator $A(x) = N_S(x) - c$, realized via
`MonotoneOperator.shiftValOp (VariationalAnalysis.convexNormalCone S) (-c)`. -/
def shiftedNormalConeOp (S : Set H) (c : H) : H → Set H :=
  MonotoneOperator.shiftValOp (VariationalAnalysis.convexNormalCone S) (-c)

/-- Definitional unfolding of `shiftedNormalConeOp`. -/
theorem shiftedNormalConeOp_def (S : Set H) (c : H) :
    shiftedNormalConeOp S c =
      MonotoneOperator.shiftValOp (VariationalAnalysis.convexNormalCone S) (-c) := rfl

/-- Membership characterization for `shiftedNormalConeOp`:
$u \in (N_S - c)(x) \iff u + c \in N_S(x)$. -/
@[simp, grind =]
theorem mem_shiftedNormalConeOp_iff {S : Set H} {c x u : H} :
    u ∈ shiftedNormalConeOp S c x ↔ u + c ∈ VariationalAnalysis.convexNormalCone S x := by
  rw [shiftedNormalConeOp_def, MonotoneOperator.mem_shiftValOp_iff_sub, sub_neg_eq_add]

/-- On a real Hilbert space, for any nonempty closed convex subset $S \subseteq H$ and $c \in H$,
the shifted normal-cone operator $N_S - c$ is maximally monotone. -/
theorem isMaximalMonotone_shiftedNormalConeOp [CompleteSpace H] {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (c : H) :
    MonotoneOperator.IsMaximalMonotone (shiftedNormalConeOp S c) := by
  rw [shiftedNormalConeOp_def]
  exact (MonotoneOperator.isMaximalMonotone_convexNormalCone hS_ne hS_closed hS_conv).shiftValOp
    (-c)

/-- The zero set of the shifted normal-cone operator $N_S - c$ coincides with the linear maximizer
set $\mathcal{M}(c)$. -/
theorem zeroSet_shiftedNormalConeOp (S : Set H) (c : H) :
    MonotoneOperator.zeroSet (shiftedNormalConeOp S c) = linearMaximizerSet S c := by
  ext x
  rw [MonotoneOperator.mem_zeroSet_iff, mem_shiftedNormalConeOp_iff, zero_add,
    mem_linearMaximizerSet_iff_mem_convexNormalCone']

/-- For nonempty closed convex $S \subseteq H$ and $\eta > 0$, the resolvent $J_{\eta(N_S - c)}(x)$
coincides with the shifted orthogonal projection $P_S(x + \eta c)$. -/
theorem resolvent_shiftedNormalConeOp_eq_nearestPointProj [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (c : H)
    {η : ℝ} (hη : 0 < η) (x : H) :
    MonotoneOperator.resolvent (shiftedNormalConeOp S c) η x =
      Metric.nearestPointProj S (x + η • c) := by
  have hmax := MonotoneOperator.isMaximalMonotone_convexNormalCone hS_ne hS_closed hS_conv
  rw [shiftedNormalConeOp_def, hmax.resolvent_shiftValOp (-c) hη x, smul_neg, sub_neg_eq_add,
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hS_ne hS_closed hS_conv hη]

/-- Strong convergence of single-projection linear optimization: if $S \subseteq H$ is closed and
convex in a real Hilbert space $H$ and $\mathcal{M}(c)$ is nonempty, then for every $x_0 \in H$,
$\lim_{\eta \to \infty} P_S(x_0 + \eta c) = P_{\mathcal{M}(c)}(x_0)$ in norm. -/
theorem tendsto_nearestPointProj_add_smul_atTop [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H}
    (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H) :
    Tendsto (fun η : ℝ ↦ Metric.nearestPointProj S (x₀ + η • c)) atTop
      (𝓝 (Metric.nearestPointProj (linearMaximizerSet S c) x₀)) := by
  have hS_ne : S.Nonempty := nonempty_of_linearMaximizerSet_nonempty hMc
  have hA := isMaximalMonotone_shiftedNormalConeOp hS_ne hS_closed hS_conv c
  have hzer : (MonotoneOperator.zeroSet (shiftedNormalConeOp S c)).Nonempty := by
    rwa [zeroSet_shiftedNormalConeOp]
  have hlim := hA.tendsto_resolvent_atTop hzer x₀
  rw [zeroSet_shiftedNormalConeOp] at hlim
  exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦
    resolvent_shiftedNormalConeOp_eq_nearestPointProj hS_ne hS_closed hS_conv c hη x₀)

/-- Strong convergence of `scaledProj S x₀ c η` to $P_{\mathcal{M}(c)}(x_0)$ as
$\eta \to \infty$. -/
theorem tendsto_scaledProj_atTop [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {c : H} (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H) :
    Tendsto (scaledProj S x₀ c) atTop
      (𝓝 (Metric.nearestPointProj (linearMaximizerSet S c) x₀)) :=
  tendsto_nearestPointProj_add_smul_atTop hS_closed hS_conv hMc x₀

/-- Convergence of the linear objective value $\langle c, x^\eta \rangle$ to the optimal value
$\langle c, x^* \rangle$ as $\eta \to \infty$. -/
theorem tendsto_inner_scaledProj_atTop [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {c : H} (hMc : (linearMaximizerSet S c).Nonempty) (x₀ : H) :
    Tendsto (fun η : ℝ ↦ ⟪c, scaledProj S x₀ c η⟫_ℝ) atTop
      (𝓝 ⟪c, Metric.nearestPointProj (linearMaximizerSet S c) x₀⟫_ℝ) :=
  ((continuous_const.inner continuous_id).tendsto _).comp
    (tendsto_scaledProj_atTop hS_closed hS_conv hMc x₀)

end ShiftedNormalConeConvergence

/-! ### Monotonicity of Objective Value with Step Scale $\eta$ -/

section ObjectiveMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $\eta_1 < \eta_2$, then the linear objective value grows monotonically along scaled
projections: $\langle c, x^{\eta_1} \rangle \le \langle c, x^{\eta_2} \rangle$. -/
theorem inner_scaledProj_le_of_lt {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (x₀ c : H) {η₁ η₂ : ℝ} (hη : η₁ < η₂) :
    ⟪c, scaledProj S x₀ c η₁⟫_ℝ ≤ ⟪c, scaledProj S x₀ c η₂⟫_ℝ := by
  set x₁ : H := scaledProj S x₀ c η₁
  set x₂ : H := scaledProj S x₀ c η₂
  have hx₁ : x₁ ∈ S := scaledProj_mem hS_ne hS_closed hS_conv x₀ c η₁
  have hx₂ : x₂ ∈ S := scaledProj_mem hS_ne hS_closed hS_conv x₀ c η₂
  have hn₁ : ⟪(x₀ + η₁ • c) - x₁, x₂ - x₁⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hS_ne hS_closed hS_conv
        (x₀ + η₁ • c))).2 x₂ hx₂
  have hn₂ : ⟪(x₀ + η₂ • c) - x₂, x₁ - x₂⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hS_ne hS_closed hS_conv
        (x₀ + η₂ • c))).2 x₁ hx₁
  have hdiff : ‖x₂ - x₁‖ ^ 2 ≤ (η₂ - η₁) * (⟪c, x₂⟫_ℝ - ⟪c, x₁⟫_ℝ) := by
    have hsum : 0 ≤ ⟪((x₀ + η₂ • c) - x₂) - ((x₀ + η₁ • c) - x₁), x₂ - x₁⟫_ℝ := by
      rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right,
        show -(x₁ - x₂) = x₂ - x₁ by abel]
      have hn₂' : 0 ≤ ⟪(x₀ + η₂ • c) - x₂, x₂ - x₁⟫_ℝ := by
        rwa [show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_right, neg_nonpos] at hn₂
      linarith
    have hrew : ((x₀ + η₂ • c) - x₂) - ((x₀ + η₁ • c) - x₁) =
        (η₂ - η₁) • c - (x₂ - x₁) := by
      rw [sub_smul]
      abel
    rw [hrew, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_sub_right] at hsum
    linarith
  have hpos : 0 < η₂ - η₁ := sub_pos.mpr hη
  have hnn : 0 ≤ (η₂ - η₁) * (⟪c, x₂⟫_ℝ - ⟪c, x₁⟫_ℝ) := (sq_nonneg _).trans hdiff
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hpos)

/-- Monotonicity of the linear objective value $\eta \mapsto \langle c, P_S(x_0 + \eta c) \rangle$
on all of $\mathbb{R}$. -/
theorem monotone_inner_scaledProj {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (x₀ c : H) :
    Monotone (fun η : ℝ ↦ ⟪c, scaledProj S x₀ c η⟫_ℝ) := by
  intro η₁ η₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact inner_scaledProj_le_of_lt hS_ne hS_closed hS_conv x₀ c hlt

end ObjectiveMonotonicity

/-! ### Infinite-Dimensional Smooth Intended-Domain Witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section LpTwoWitness

/-- The real Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R}) = \mathrm{lp}\;(\lambda\_,\, \mathbb{R})\;2$ is
infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_lpTwo :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have horth : Orthonormal ℝ e := by
    refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · simp [e]
    · dsimp only [e]
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]
  obtain ⟨w, hw⟩ := hfd.fg_top
  have hfin : Finite ℕ :=
    horth.linearIndependent.finite_of_le_span_finite e (w : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (by rw [hw]; exact le_top)
  exact not_finite ℕ

/-- On the closed unit ball $B(0, 1) \subseteq \ell^2(\mathbb{N}, \mathbb{R})$, the linear
maximizer set for the standard basis vector $e_0 = \mathrm{lp.single}\;2\;0\;1$ is $\{e_0\}$. -/
theorem linearMaximizerSet_lpTwo_closedBall_single_zero :
    linearMaximizerSet (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (lp.single 2 0 (1 : ℝ)) = {lp.single 2 0 (1 : ℝ)} := by
  set B : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ B := by simp [B, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  ext z
  simp only [mem_linearMaximizerSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzB, hmax⟩
    have hz_norm : ‖z‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hzB
    have he₀_le : 1 ≤ ⟪e₀, z⟫_ℝ := by
      have h1 := hmax e₀ he₀_mem
      rwa [real_inner_self_eq_norm_sq, he₀_norm, one_pow] at h1
    have hsq : ‖z - e₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm e₀ z, he₀_norm]
      nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz_norm 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z - e₀)]))
  · rintro rfl
    refine ⟨he₀_mem, fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    calc ⟪e₀, y⟫_ℝ ≤ ‖e₀‖ * ‖y‖ := real_inner_le_norm e₀ y
      _ ≤ 1 * 1 := by rw [he₀_norm]; linarith
      _ = 1 := one_mul 1

/-- Infinite-dimensional intended-domain witness on $\ell^2(\mathbb{N}, \mathbb{R})$ verifying joint
consistency of the hypotheses and conclusions of single-projection convergence on the smooth closed
unit ball $B(0, 1)$ with $c = e_0$ and $x_0 = 0$. -/
theorem exists_lpTwo_closedBall_tendsto_scaledProj :
    let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
    let c : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsClosed S ∧
      Convex ℝ S ∧
      (linearMaximizerSet S c).Nonempty ∧
      linearMaximizerSet S c = {c} ∧
      Metric.nearestPointProj (linearMaximizerSet S c) 0 = c ∧
      Tendsto (scaledProj S 0 c) atTop (𝓝 c) := by
  dsimp only
  set S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
  set c : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hMc_eq : linearMaximizerSet S c = {c} := linearMaximizerSet_lpTwo_closedBall_single_zero
  have hMc_ne : (linearMaximizerSet S c).Nonempty := by
    rw [hMc_eq]
    exact Set.singleton_nonempty c
  have hproj_eq : Metric.nearestPointProj (linearMaximizerSet S c) 0 = c := by
    symm
    rw [eq_nearestPointProj_iff_sub_mem_convexNormalCone hMc_ne
      (isClosed_linearMaximizerSet Metric.isClosed_closedBall c)
      (convex_linearMaximizerSet (convex_closedBall 0 1) c) 0
      (by rw [hMc_eq]; exact Set.mem_singleton c)]
    rw [mem_convexNormalCone_iff_forall_inner_le (by rw [hMc_eq]; exact Set.mem_singleton c)]
    intro z hz
    rw [hMc_eq, Set.mem_singleton_iff] at hz
    rw [hz]
  refine ⟨not_finiteDimensional_lpTwo, Metric.isClosed_closedBall, convex_closedBall 0 1,
    hMc_ne, hMc_eq, hproj_eq, ?_⟩
  have hlim := tendsto_scaledProj_atTop (S := S) (c := c)
    Metric.isClosed_closedBall (convex_closedBall 0 1) hMc_ne 0
  rwa [hproj_eq] at hlim

/-- Smooth-boundary finite-step inexactness on $\ell^2(\mathbb{N}, \mathbb{R})$: starting from
$x_0 = e_1$ with cost $c = e_0$ on the closed unit ball $B(0, 1)$, no finite step size
$\eta \in \mathbb{R}$ attains the unique maximizer $e_0$, even though $x^\eta \to e_0$ strongly as
$\eta \to \infty$. -/
theorem scaledProj_lpTwo_closedBall_ne_maximizer (η : ℝ) :
    scaledProj (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (lp.single 2 1 (1 : ℝ)) (lp.single 2 0 (1 : ℝ)) η ≠ lp.single 2 0 (1 : ℝ) := by
  set B : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    dsimp [e₀, e₁]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1),
      inner_zero_right]
  have he₀_mem : e₀ ∈ B := by simp [B, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hB_ne : B.Nonempty := ⟨e₀, he₀_mem⟩
  intro heq
  rw [scaledProj_def] at heq
  have hnorm_cone := (eq_nearestPointProj_iff_sub_mem_convexNormalCone hB_ne
    Metric.isClosed_closedBall (convex_closedBall 0 1) (e₁ + η • e₀) he₀_mem).mp heq.symm
  let δ : ℝ := 1 / (|η - 1| + 2)
  have hδ_pos : 0 < δ := by positivity
  have hdenom_pos : 0 < 1 + δ ^ 2 := by positivity
  let a : ℝ := (1 - δ ^ 2) / (1 + δ ^ 2)
  let b : ℝ := (2 * δ) / (1 + δ ^ 2)
  let z : lp (fun _ : ℕ ↦ ℝ) 2 := a • e₀ + b • e₁
  have hz_mem : z ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₀_norm, he₁_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, he₀₁]
      dsimp [a, b]
      field_simp [hdenom_pos.ne']
      ring
    nlinarith [norm_nonneg z]
  have hle : ⟪(e₁ + η • e₀) - e₀, z - e₀⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp hnorm_cone).2 z hz_mem
  have hv_eq : (e₁ + η • e₀) - e₀ = (η - 1) • e₀ + e₁ := by
    rw [sub_smul, one_smul]
    abel
  have hz_sub : z - e₀ = (a - 1) • e₀ + b • e₁ := by
    dsimp [z]
    rw [sub_smul, one_smul]
    abel
  have hinner_val : ⟪(e₁ + η • e₀) - e₀, z - e₀⟫_ℝ =
      (2 * δ / (1 + δ ^ 2)) * (1 - δ * (η - 1)) := by
    rw [hv_eq, hz_sub]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm e₀ e₁, he₀_norm, he₁_norm, he₀₁]
    dsimp [a, b]
    field_simp [hdenom_pos.ne']
    ring
  have hprod_lt : δ * (η - 1) < 1 := by
    have habs : η - 1 ≤ |η - 1| := le_abs_self (η - 1)
    have hmul : δ * (η - 1) ≤ δ * |η - 1| := mul_le_mul_of_nonneg_left habs hδ_pos.le
    have hlt : δ * |η - 1| < 1 := by
      dsimp [δ]
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith [abs_nonneg (η - 1)]
    exact hmul.trans_lt hlt
  have hpos : 0 < ⟪(e₁ + η • e₀) - e₀, z - e₀⟫_ℝ := by
    rw [hinner_val]
    exact mul_pos (by positivity) (by linarith)
  linarith

end LpTwoWitness

end Papers.arxiv_2511_00741
