module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxing Du, Xifeng Su, "Anti-integrable
   limits for generalized Frenkel-Kontorova models on almost-periodic media", arXiv:2501.12142v1,
   https://arxiv.org/abs/2501.12142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12142/README.md.
-/

public import PaperLib.Analysis.Calculus.InvertibleMap.QuantitativeGlobalInverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2.2: Pointwise Operators and the Aubry Criterion

Formalizes Section 2.2 ("Aubry criterion") of Jianxing Du and Xifeng Su, *Anti-integrable limits
for generalized Frenkel-Kontorova models on almost-periodic media* (`arXiv:2501.12142v1`), under
standard Lean axioms:

1. **Pointwise operators**: `pointwiseOp` lifting a site map
   $\psi : \mathbb{R}^d \to \mathbb{R}^d$ to configurations $\mathcal{C} = (\mathbb{Z}^s \to
   \mathbb{R}^d)$ via $\Psi(u)_i = \psi(u_i)$, together with `IsPointwiseOperator`.
2. **Aubry criterion**: the quantitative predicate `SatisfiesAubryCriterion ψ O R r m` requiring
   continuity of $\psi$, positivity $R, r, m > 0$, $R$-relative density of $O \subseteq
   \mathbb{R}^d$, vanishing $\psi|_O = 0$, and $m$-coercivity on every closed ball
   $\overline{B}_r(z)$ for $z \in O$.
3. **Compact-domain interior and frontier preservation**: `compact_interior_subset_interior_image`
   ($f(\mathrm{int}(K)) \subseteq \mathrm{int}(f(K))$) and
   `compact_frontier_image_subset_image_frontier` ($\partial(f(K)) \subseteq f(\partial K)$) for
   continuous injective maps on compact subsets $K \subseteq \mathbb{R}^d$.
4. **Quantitative local inverse**: `aubryLocalInv` and `exists_aubryLocalInv`, producing for each
   $z \in O$ an $m^{-1}$-Lipschitz local inverse $\varphi_z : \overline{B}_{rm}(0) \to
   \overline{B}_r(z)$ satisfying $\psi(\varphi_z(x)) = x$ on $\overline{B}_{rm}(0)$ and
   $\varphi_z(\psi(y)) = y$ whenever $y \in \overline{B}_r(z)$ and $\psi(y) \in
   \overline{B}_{rm}(0)$, together with a concrete Frenkel-Kontorova sinusoidal witness.

## Main declarations

* `Papers.arxiv_2501_12142.pointwiseOp`, `Papers.arxiv_2501_12142.pointwiseOp_def`,
  `Papers.arxiv_2501_12142.pointwiseOp_apply`,
  `Papers.arxiv_2501_12142.IsPointwiseOperator`,
  `Papers.arxiv_2501_12142.isPointwiseOperator_iff`,
  `Papers.arxiv_2501_12142.isPointwiseOperator_pointwiseOp`
* `Papers.arxiv_2501_12142.SatisfiesAubryCriterion`,
  `Papers.arxiv_2501_12142.satisfiesAubryCriterion_def`,
  `Papers.arxiv_2501_12142.satisfiesAubryCriterion_iff`,
  `Papers.arxiv_2501_12142.SatisfiesAubryCriterion.nonempty`,
  `Papers.arxiv_2501_12142.SatisfiesAubryCriterion.injOn_closedBall`
* `Papers.arxiv_2501_12142.compact_interior_subset_interior_image`,
  `Papers.arxiv_2501_12142.compact_frontier_image_subset_image_frontier`
* `Papers.arxiv_2501_12142.aubryLocalInv`, `Papers.arxiv_2501_12142.aubryLocalInv_def`,
  `Papers.arxiv_2501_12142.aubryLocalInv_mem`,
  `Papers.arxiv_2501_12142.apply_aubryLocalInv`,
  `Papers.arxiv_2501_12142.aubryLocalInv_apply`,
  `Papers.arxiv_2501_12142.aubryLocalInv_zero`,
  `Papers.arxiv_2501_12142.norm_aubryLocalInv_sub_le`,
  `Papers.arxiv_2501_12142.lipschitzOnWith_aubryLocalInv`,
  `Papers.arxiv_2501_12142.exists_aubryLocalInv`
* `Papers.arxiv_2501_12142.sinSiteFn`, `Papers.arxiv_2501_12142.sinZeroSet`,
  `Papers.arxiv_2501_12142.sin_satisfiesAubryCriterion`,
  `Papers.arxiv_2501_12142.sin_not_satisfiesAubryCriterion_of_two_le`

## Source correspondence

Read against Section 2.2 ("Aubry criterion") of
`anti_integrable_limit5Su.tex`:
* Unlabelled definition of pointwise operator: `pointwiseOp`, `IsPointwiseOperator`.
* `\label{def:Aubry criterion}`: `SatisfiesAubryCriterion`.
* `\label{lemma:PointSetTop}`: `compact_interior_subset_interior_image`,
  `compact_frontier_image_subset_image_frontier`.
* `\label{prop:Lipschitz}`: `aubryLocalInv`, `exists_aubryLocalInv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_12142

open PaperLib

/-! ### Pointwise Operators -/

section PointwiseOperator

/-- Pointwise operator $\Psi : \mathcal{C} \to \mathcal{C}$ induced by a site map
$\psi : \mathbb{R}^d \to \mathbb{R}^d$, defined by $\Psi(u)_i = \psi(u_i)$ for all
$i \in \mathbb{Z}^s$ and $u \in \mathcal{C}$. -/
def pointwiseOp {s d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : (Fin s → ℤ) → EuclideanSpace ℝ (Fin d)) :
    (Fin s → ℤ) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ ψ (u i)

/-- Definitional unfolding of `pointwiseOp`. -/
lemma pointwiseOp_def {s d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : (Fin s → ℤ) → EuclideanSpace ℝ (Fin d)) :
    pointwiseOp ψ u = fun i ↦ ψ (u i) :=
  rfl

/-- Evaluation of `pointwiseOp` at a lattice site $i \in \mathbb{Z}^s$. -/
@[simp, grind =]
lemma pointwiseOp_apply {s d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : (Fin s → ℤ) → EuclideanSpace ℝ (Fin d)) (i : Fin s → ℤ) :
    pointwiseOp ψ u i = ψ (u i) :=
  rfl

/-- An operator $\Psi : \mathcal{C} \to \mathcal{C}$ is a pointwise operator if there exists a
site function $\psi : \mathbb{R}^d \to \mathbb{R}^d$ such that $\Psi(u)_i = \psi(u_i)$ for all
$u \in \mathcal{C}$ and $i \in \mathbb{Z}^s$. -/
def IsPointwiseOperator {s d : ℕ}
    (Ψ : ((Fin s → ℤ) → EuclideanSpace ℝ (Fin d)) →
      (Fin s → ℤ) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ∀ u i, Ψ u i = ψ (u i)

/-- Characterization of `IsPointwiseOperator` via equality with `pointwiseOp ψ`. -/
@[simp, grind =]
lemma isPointwiseOperator_iff {s d : ℕ}
    (Ψ : ((Fin s → ℤ) → EuclideanSpace ℝ (Fin d)) →
      (Fin s → ℤ) → EuclideanSpace ℝ (Fin d)) :
    IsPointwiseOperator Ψ ↔
      ∃ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), Ψ = pointwiseOp ψ := by
  simp [IsPointwiseOperator, funext_iff, pointwiseOp]

/-- Every operator of the form `pointwiseOp ψ` is a pointwise operator. -/
theorem isPointwiseOperator_pointwiseOp (s : ℕ) {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPointwiseOperator (pointwiseOp (s := s) ψ) :=
  ⟨ψ, fun _ _ ↦ rfl⟩

end PointwiseOperator

/-! ### The Aubry Criterion -/

section AubryCriterionDef

/-- Quantitative Aubry criterion for a map $\psi : \mathbb{R}^d \to \mathbb{R}^d$ with zero set
$O \subseteq \mathbb{R}^d$, covering radius $R > 0$, coercivity radius $r > 0$, and coercivity
constant $m > 0$. -/
structure SatisfiesAubryCriterion {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (O : Set (EuclideanSpace ℝ (Fin d))) (R r m : ℝ) : Prop where
  /-- Continuity of the site map $\psi$. -/
  continuous_ψ : Continuous ψ
  /-- Positivity of the covering radius $R$. -/
  R_pos : 0 < R
  /-- Positivity of the local coercivity radius $r$. -/
  r_pos : 0 < r
  /-- Positivity of the local coercivity constant $m$. -/
  m_pos : 0 < m
  /-- Every open ball of radius $R$ in $\mathbb{R}^d$ meets $O$. -/
  relatively_dense : ∀ x : EuclideanSpace ℝ (Fin d), ∃ z ∈ O, z ∈ Metric.ball x R
  /-- The map $\psi$ vanishes identically on $O$. -/
  vanishes_on : ∀ z ∈ O, ψ z = 0
  /-- Local $m$-coercivity of $\psi$ on every closed ball $\overline{B}_r(z)$ centered at
  $z \in O$. -/
  coercive_on_balls : ∀ z ∈ O, ∀ x ∈ Metric.closedBall z r, ∀ y ∈ Metric.closedBall z r,
    m * ‖x - y‖ ≤ ‖ψ x - ψ y‖

/-- Definitional unfolding of `SatisfiesAubryCriterion`. -/
lemma satisfiesAubryCriterion_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (O : Set (EuclideanSpace ℝ (Fin d))) (R r m : ℝ) :
    SatisfiesAubryCriterion ψ O R r m ↔
      Continuous ψ ∧ 0 < R ∧ 0 < r ∧ 0 < m ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∃ z ∈ O, z ∈ Metric.ball x R) ∧
        (∀ z ∈ O, ψ z = 0) ∧
        (∀ z ∈ O, ∀ x ∈ Metric.closedBall z r, ∀ y ∈ Metric.closedBall z r,
          m * ‖x - y‖ ≤ ‖ψ x - ψ y‖) :=
  ⟨fun h ↦ ⟨h.continuous_ψ, h.R_pos, h.r_pos, h.m_pos,
      h.relatively_dense, h.vanishes_on, h.coercive_on_balls⟩,
   fun ⟨hc, hR, hr, hm, hrd, hv, hco⟩ ↦ ⟨hc, hR, hr, hm, hrd, hv, hco⟩⟩

/-- Logical equivalence characterizing `SatisfiesAubryCriterion`. -/
@[simp, grind =]
lemma satisfiesAubryCriterion_iff {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (O : Set (EuclideanSpace ℝ (Fin d))) (R r m : ℝ) :
    SatisfiesAubryCriterion ψ O R r m ↔
      Continuous ψ ∧ 0 < R ∧ 0 < r ∧ 0 < m ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∃ z ∈ O, z ∈ Metric.ball x R) ∧
        (∀ z ∈ O, ψ z = 0) ∧
        (∀ z ∈ O, ∀ x ∈ Metric.closedBall z r, ∀ y ∈ Metric.closedBall z r,
          m * ‖x - y‖ ≤ ‖ψ x - ψ y‖) :=
  satisfiesAubryCriterion_def ψ O R r m

/-- If $\psi$ satisfies the Aubry criterion with set $O$, then $O$ is nonempty. -/
theorem SatisfiesAubryCriterion.nonempty {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m) : O.Nonempty := by
  obtain ⟨z, hz, _⟩ := hψ.relatively_dense 0
  exact ⟨z, hz⟩

/-- If $\psi$ satisfies the Aubry criterion, then $\psi$ is injective on $\overline{B}_r(z)$ for
every $z \in O$. -/
theorem SatisfiesAubryCriterion.injOn_closedBall {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O) :
    Set.InjOn ψ (Metric.closedBall z r) := by
  intro x hx y hy hxy
  have hle : m * ‖x - y‖ ≤ 0 := by
    have h := hψ.coercive_on_balls z hz x hx y hy
    rwa [hxy, sub_self, norm_zero] at h
  have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hψ.m_pos
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

end AubryCriterionDef

/-! ### Topological Lemma on Compact Subsets of $\mathbb{R}^d$ -/

section PointSetTopology

/-- If $K \subseteq \mathbb{R}^d$ is compact and $f : \mathbb{R}^d \to \mathbb{R}^d$ is continuous
and injective on $K$, then the topological frontier of $f(K)$ is contained in the image of the
topological frontier of $K$. -/
theorem compact_frontier_image_subset_image_frontier {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) :
    frontier (f '' K) ⊆ f '' frontier K :=
  Analysis.frontier_image_subset_image_frontier rfl hK hf hinj

/-- If $K \subseteq \mathbb{R}^d$ is compact and $f : \mathbb{R}^d \to \mathbb{R}^d$ is continuous
and injective on $K$, then $f$ maps the interior of $K$ into the interior of $f(K)$. -/
theorem compact_interior_subset_interior_image {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) :
    f '' interior K ⊆ interior (f '' K) := by
  rintro y ⟨x, hx_int, rfl⟩
  by_contra hy_nint
  have hclosed_img : IsClosed (f '' K) := (hK.image_of_continuousOn hf).isClosed
  have hy_fr : f x ∈ frontier (f '' K) := by
    rw [frontier, hclosed_img.closure_eq]
    exact ⟨⟨x, interior_subset hx_int, rfl⟩, hy_nint⟩
  obtain ⟨x', hx'_fr, hfx'⟩ :=
    compact_frontier_image_subset_image_frontier hK hf hinj hy_fr
  have hx'_K : x' ∈ K := by
    have h := hx'_fr.1
    rwa [hK.isClosed.closure_eq] at h
  have hx_eq : x' = x := hinj hx'_K (interior_subset hx_int) hfx'
  exact hx'_fr.2 (hx_eq ▸ hx_int)

end PointSetTopology

/-! ### Quantitative Local Inverse Proposition -/

section QuantitativeLocalInverse

/-- Quantitative local inverse $\varphi_z : \mathbb{R}^d \to \mathbb{R}^d$ of a map $\psi$
satisfying the Aubry criterion around a point $z \in O$, mapping $\overline{B}_{rm}(0)$ into
$\overline{B}_r(z)$ with Lipschitz constant $m^{-1}$ and defaulting to $z$ outside
$\overline{B}_{rm}(0)$. -/
noncomputable def aubryLocalInv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  Analysis.closedBallLocalInverse rfl hψ.r_pos hψ.m_pos
    hψ.continuous_ψ.continuousOn (hψ.coercive_on_balls z hz)

/-- Definitional unfolding of `aubryLocalInv` via `Analysis.closedBallLocalInverse`. -/
theorem aubryLocalInv_def {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O) :
    aubryLocalInv hψ hz =
      Analysis.closedBallLocalInverse rfl hψ.r_pos hψ.m_pos
        hψ.continuous_ψ.continuousOn (hψ.coercive_on_balls z hz) :=
  rfl

/-- `aubryLocalInv` maps $\overline{B}_{rm}(0)$ into $\overline{B}_r(z)$. -/
theorem aubryLocalInv_mem {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 (r * m)) :
    aubryLocalInv hψ hz x ∈ Metric.closedBall z r := by
  have hx' : x ∈ Metric.closedBall (ψ z) (r * m) := by
    rwa [hψ.vanishes_on z hz]
  exact Analysis.closedBallLocalInverse_mem rfl hψ.r_pos hψ.m_pos
    hψ.continuous_ψ.continuousOn (hψ.coercive_on_balls z hz) hx'

/-- `aubryLocalInv` is a right inverse to $\psi$ on $\overline{B}_{rm}(0)$. -/
theorem apply_aubryLocalInv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 (r * m)) :
    ψ (aubryLocalInv hψ hz x) = x := by
  have hx' : x ∈ Metric.closedBall (ψ z) (r * m) := by
    rwa [hψ.vanishes_on z hz]
  exact Analysis.apply_closedBallLocalInverse rfl hψ.r_pos hψ.m_pos
    hψ.continuous_ψ.continuousOn (hψ.coercive_on_balls z hz) hx'

/-- `aubryLocalInv` is a left inverse to $\psi$ on $\overline{B}_r(z)$ for points whose image
lies in $\overline{B}_{rm}(0)$. -/
@[simp]
theorem aubryLocalInv_apply {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall z r)
    (hψy : ψ y ∈ Metric.closedBall 0 (r * m)) :
    aubryLocalInv hψ hz (ψ y) = y := by
  have hψy' : ψ y ∈ Metric.closedBall (ψ z) (r * m) := by
    rwa [hψ.vanishes_on z hz]
  exact Analysis.closedBallLocalInverse_apply rfl hψ.r_pos hψ.m_pos
    hψ.continuous_ψ.continuousOn (hψ.coercive_on_balls z hz) hy hψy'

/-- `aubryLocalInv` fixes the center $0 \mapsto z \in O$. -/
@[simp]
theorem aubryLocalInv_zero {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O) :
    aubryLocalInv hψ hz 0 = z := by
  have hz_mem : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hψ.r_pos.le
  have h0_mem : ψ z ∈ Metric.closedBall 0 (r * m) := by
    rw [hψ.vanishes_on z hz]
    exact Metric.mem_closedBall_self (mul_pos hψ.r_pos hψ.m_pos).le
  simpa [hψ.vanishes_on z hz] using aubryLocalInv_apply hψ hz hz_mem h0_mem

/-- Quantitative $m^{-1}$-Lipschitz norm bound for `aubryLocalInv` on $\overline{B}_{rm}(0)$. -/
theorem norm_aubryLocalInv_sub_le {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 (r * m)) (hy : y ∈ Metric.closedBall 0 (r * m)) :
    ‖aubryLocalInv hψ hz x - aubryLocalInv hψ hz y‖ ≤ m⁻¹ * ‖x - y‖ := by
  have hx' : x ∈ Metric.closedBall (ψ z) (r * m) := by rwa [hψ.vanishes_on z hz]
  have hy' : y ∈ Metric.closedBall (ψ z) (r * m) := by rwa [hψ.vanishes_on z hz]
  exact Analysis.norm_closedBallLocalInverse_sub_le rfl hψ.r_pos hψ.m_pos
    hψ.continuous_ψ.continuousOn (hψ.coercive_on_balls z hz) hx' hy'

/-- `LipschitzOnWith` formulation of the $m^{-1}$-Lipschitz estimate for `aubryLocalInv` on
$\overline{B}_{rm}(0)$. -/
theorem lipschitzOnWith_aubryLocalInv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O) :
    LipschitzOnWith m⁻¹.toNNReal (aubryLocalInv hψ hz) (Metric.closedBall 0 (r * m)) := by
  have h := Analysis.lipschitzOnWith_closedBallLocalInverse rfl hψ.r_pos hψ.m_pos
    hψ.continuous_ψ.continuousOn (hψ.coercive_on_balls z hz)
  rwa [hψ.vanishes_on z hz] at h

/-- Quantitative local inverse theorem for maps satisfying the Aubry criterion: for any
$z \in O$, there exists $\varphi_z : \mathbb{R}^d \to \mathbb{R}^d$ mapping
$\overline{B}_{rm}(0)$ into $\overline{B}_r(z)$ such that $\psi(\varphi_z(x)) = x$ on
$\overline{B}_{rm}(0)$, $\varphi_z(\psi(y)) = y$ whenever $y \in \overline{B}_r(z)$ and
$\psi(y) \in \overline{B}_{rm}(0)$, and $\|\varphi_z(x) - \varphi_z(y)\| \le m^{-1} \|x - y\|$
for all $x, y \in \overline{B}_{rm}(0)$. -/
theorem exists_aubryLocalInv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {O : Set (EuclideanSpace ℝ (Fin d))} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ O) :
    ∃ φ_z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ x ∈ Metric.closedBall 0 (r * m), φ_z x ∈ Metric.closedBall z r) ∧
      (∀ x ∈ Metric.closedBall 0 (r * m), ψ (φ_z x) = x) ∧
      (∀ y ∈ Metric.closedBall z r, ψ y ∈ Metric.closedBall 0 (r * m) → φ_z (ψ y) = y) ∧
      (∀ x ∈ Metric.closedBall 0 (r * m), ∀ y ∈ Metric.closedBall 0 (r * m),
        ‖φ_z x - φ_z y‖ ≤ m⁻¹ * ‖x - y‖) :=
  ⟨aubryLocalInv hψ hz,
    fun _ hx ↦ aubryLocalInv_mem hψ hz hx,
    fun _ hx ↦ apply_aubryLocalInv hψ hz hx,
    fun _ hy hψy ↦ aubryLocalInv_apply hψ hz hy hψy,
    fun _ hx _ hy ↦ norm_aubryLocalInv_sub_le hψ hz hx hy⟩

end QuantitativeLocalInverse

/-! ### Non-Degenerate Witness and Sharpness Check -/

section Witnesses

private lemma norm_fin1_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- One-dimensional Frenkel-Kontorova site map $x \mapsto \sin(x)$ on $\mathbb{R}^1$. -/
noncomputable def sinSiteFn :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (x 0))

/-- Definitional unfolding of `sinSiteFn`. -/
theorem sinSiteFn_def :
    sinSiteFn = fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (x 0)) :=
  rfl

/-- Pointwise evaluation of `sinSiteFn`. -/
@[simp, grind =]
theorem sinSiteFn_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    sinSiteFn x i = Real.sin (x 0) :=
  rfl

/-- Discrete lattice of non-degenerate zeros $2\pi\mathbb{Z} \subseteq \mathbb{R}^1$ of
`sinSiteFn`. -/
def sinZeroSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  { z | ∃ k : ℤ, z 0 = 2 * k * Real.pi }

/-- Membership characterization for `sinZeroSet`. -/
@[simp, grind =]
theorem mem_sinZeroSet_iff (z : EuclideanSpace ℝ (Fin 1)) :
    z ∈ sinZeroSet ↔ ∃ k : ℤ, z 0 = 2 * k * Real.pi :=
  Iff.rfl

private lemma half_abs_sub_le_abs_sin_sub {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    (1 / 2 : ℝ) * |u - v| ≤ |Real.sin u - Real.sin v| := by
  have hmvt := (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := Real.sin)
    (f' := fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos t))
    (φ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ))
    (C := (1 / 2 : ℝ))
    (fun t _ ↦ (Real.hasDerivAt_sin t).hasFDerivAt.hasFDerivWithinAt)
    (fun t ht ↦ by
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ht
      have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos t := by
        have hpi3 : |t| ≤ Real.pi / 3 := by linarith [Real.two_le_pi]
        have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.two_le_pi]
        calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
          _ ≤ Real.cos |t| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hpi hpi3
          _ = Real.cos t := Real.cos_abs t
      have hcos_ub : Real.cos t ≤ 1 := Real.cos_le_one t
      have hsub_le : |Real.cos t - 1| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
      rw [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, Real.norm_eq_abs, Real.norm_eq_abs]
      have hring : w • Real.cos t - w • (1 : ℝ) = (Real.cos t - 1) * w := by
        simp only [smul_eq_mul]
        ring
      rw [hring, abs_mul]
      exact mul_le_mul_of_nonneg_right hsub_le (abs_nonneg w))
    (abs_le.mp hu) (abs_le.mp hv)
  have hmvt' : |(Real.sin v - Real.sin u) - (v - u)| ≤ (1 / 2 : ℝ) * |v - u| := by
    simpa [Real.norm_eq_abs] using hmvt
  have htri : |v - u| - |Real.sin v - Real.sin u| ≤ |(Real.sin v - Real.sin u) - (v - u)| := by
    rw [abs_sub_comm (Real.sin v - Real.sin u) (v - u)]
    exact abs_sub_abs_le_abs_sub (v - u) (Real.sin v - Real.sin u)
  rw [abs_sub_comm u v, abs_sub_comm (Real.sin u) (Real.sin v)]
  linarith

/-- Non-degenerate Frenkel-Kontorova witness: the nonlinear periodic map $x \mapsto \sin(x)$ on
$\mathbb{R}^1$ satisfies the Aubry criterion on $O = 2\pi\mathbb{Z}$ with covering radius
$R = 5$, coercivity radius $r = \frac{1}{2}$, and coercivity constant $m = \frac{1}{2}$. -/
theorem sin_satisfiesAubryCriterion :
    SatisfiesAubryCriterion sinSiteFn sinZeroSet 5 (1 / 2) (1 / 2) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ Real.continuous_sin.comp (PiLp.continuous_apply 2 _ 0))
  · intro x
    let k : ℤ := round (x 0 / (2 * Real.pi))
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * k * Real.pi), ⟨k, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_fin1_eq]
    have hround : |x 0 / (2 * Real.pi) - k| ≤ 1 / 2 := abs_sub_round _
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hdist : |2 * (k : ℝ) * Real.pi - x 0| ≤ Real.pi := by
      calc |2 * (k : ℝ) * Real.pi - x 0|
          = |x 0 - 2 * (k : ℝ) * Real.pi| := abs_sub_comm _ _
        _ = |(2 * Real.pi) * (x 0 / (2 * Real.pi) - k)| := by
            congr 1
            field_simp
        _ = (2 * Real.pi) * |x 0 / (2 * Real.pi) - k| := by
            rw [abs_mul, abs_of_pos hpi_pos]
        _ ≤ (2 * Real.pi) * (1 / 2) := mul_le_mul_of_nonneg_left hround hpi_pos.le
        _ = Real.pi := by ring
    exact hdist.trans_lt (Real.pi_le_four.trans_lt (by norm_num))
  · rintro z ⟨k, hk⟩
    ext i
    fin_cases i
    have hsin : Real.sin (z 0) = 0 := by
      rw [hk, show 2 * (k : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    simp [sinSiteFn, hsin]
  · rintro z ⟨k, hk⟩ x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_fin1_eq] at hx hy
    rw [norm_fin1_eq, norm_fin1_eq]
    have hu : |x 0 - 2 * (k : ℝ) * Real.pi| ≤ 1 / 2 := by simpa [hk] using hx
    have hv : |y 0 - 2 * (k : ℝ) * Real.pi| ≤ 1 / 2 := by simpa [hk] using hy
    have hsin_x : Real.sin (x 0) = Real.sin (x 0 - 2 * (k : ℝ) * Real.pi) := by
      have h := Real.sin_add_int_mul_two_pi (x 0 - 2 * (k : ℝ) * Real.pi) k
      have heq : x 0 - 2 * (k : ℝ) * Real.pi + (k : ℝ) * (2 * Real.pi) = x 0 := by ring
      rwa [heq] at h
    have hsin_y : Real.sin (y 0) = Real.sin (y 0 - 2 * (k : ℝ) * Real.pi) := by
      have h := Real.sin_add_int_mul_two_pi (y 0 - 2 * (k : ℝ) * Real.pi) k
      have heq : y 0 - 2 * (k : ℝ) * Real.pi + (k : ℝ) * (2 * Real.pi) = y 0 := by ring
      rwa [heq] at h
    have hsub : (x - y) 0 = (x 0 - 2 * (k : ℝ) * Real.pi) - (y 0 - 2 * (k : ℝ) * Real.pi) := by
      simp only [PiLp.sub_apply]
      ring
    have hval : (sinSiteFn x - sinSiteFn y) 0 =
        Real.sin (x 0 - 2 * (k : ℝ) * Real.pi) - Real.sin (y 0 - 2 * (k : ℝ) * Real.pi) := by
      simp only [PiLp.sub_apply, sinSiteFn, hsin_x, hsin_y]
    rw [hsub, hval]
    exact half_abs_sub_le_abs_sin_sub hu hv

/-- Sharpness check: since $|\sin x - \sin y| \le |x - y|$ everywhere, the map $x \mapsto \sin(x)$
on $\mathbb{R}^1$ cannot satisfy the Aubry criterion with coercivity constant $m \ge 2$ for any
choice of $O$, $R$, and $r$. -/
theorem sin_not_satisfiesAubryCriterion_of_two_le
    (O : Set (EuclideanSpace ℝ (Fin 1))) (R r m : ℝ) (hm : 2 ≤ m) :
    ¬ SatisfiesAubryCriterion sinSiteFn O R r m := by
  intro h
  obtain ⟨z, hz⟩ := h.nonempty
  let δ : ℝ := min r 1
  have hδ_pos : 0 < δ := lt_min h.r_pos zero_lt_one
  have hδ_le_r : δ ≤ r := min_le_left r 1
  let y : EuclideanSpace ℝ (Fin 1) := z + WithLp.toLp 2 (fun _ : Fin 1 ↦ δ)
  have hsub : (y - z) 0 = δ := by simp [y]
  have hy_mem : y ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_fin1_eq, hsub, abs_of_pos hδ_pos]
    exact hδ_le_r
  have hcoerc := h.coercive_on_balls z hz y hy_mem z (Metric.mem_closedBall_self h.r_pos.le)
  rw [norm_fin1_eq, norm_fin1_eq] at hcoerc
  have hsin_lip : |Real.sin (y 0) - Real.sin (z 0)| ≤ |(y - z) 0| := by
    have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t)
      (Set.mem_univ (z 0)) (Set.mem_univ (y 0))
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using hlip
  have h1 : m * δ ≤ δ := by
    calc m * δ = m * |(y - z) 0| := by rw [hsub, abs_of_pos hδ_pos]
      _ ≤ |(sinSiteFn y - sinSiteFn z) 0| := hcoerc
      _ = |Real.sin (y 0) - Real.sin (z 0)| := rfl
      _ ≤ |(y - z) 0| := hsin_lip
      _ = δ := by rw [hsub, abs_of_pos hδ_pos]
  nlinarith

end Witnesses

end Papers.arxiv_2501_12142
