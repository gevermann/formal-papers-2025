module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Construction of
   graph-directed invariant sets of weak contractions on semi-metric spaces", arXiv:2503.23423,
   https://arxiv.org/abs/2503.23423, DOI: https://doi.org/10.1007/s00010-025-01189-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23423.SemimetricPreliminaries
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Semimetric Transformers, Generalized Inverses, and Permanence Properties

This module formalizes Section 4 (`\label{sec:trans-semi-met}`, `lines 785–912`) of Kazuki Okamura,
*Construction of graph-directed invariant sets of weak contractions on semi-metric spaces*
(`arXiv:2503.23423v2`), developing transformations $\widetilde{d}(x, y) = \Psi(d(x, y))$ of
semimetrics by monotone profiles $\Psi : [0, \infty) \to [0, \infty)$, concrete transformer
families (fractional powers, truncated powers, rational powers including the Dung–Hang Euclidean
semimetric, and the Cantor–Lebesgue function), the generalized inverse $\Psi^{(-1)}$ and asymptotic
upper limit $\Psi(\infty)$, the basic triangle inequality under transformation, and permanence of
the normal, regular, and complete semimetric properties.

## Main declarations

- `Metric.IsSemimetricTransformer`, `Metric.IsSemimetricTransformer.apply_nonneg`,
  `Metric.IsSemimetricTransformer.eq_zero_iff`, `Metric.IsSemimetricTransformer.lt_of_apply_lt`,
  `Metric.IsSemimetricTransformer.comp`, `Metric.IsSemimetricTransformer.min_const`:
  semimetric transformers $\Psi : \mathbb{R} \to \mathbb{R}$ and their order-topological calculus.
- `Metric.IsSemimetric.comp_transformer`, `Metric.areUniformlyEquiv_comp_transformer`,
  `Metric.semimetricTopology_comp_transformer`, `Metric.semimetricBall_comp_transformer_subset`,
  `Metric.exists_semimetricBall_subset_comp_transformer`: preservation of the semimetric axioms,
  uniform equivalence $d \simeq \Psi \circ d$, and topological invariance
  $\sigma_{\Psi \circ d} = \sigma_d$.
- `Metric.isSemimetricTransformer_rpow`, `Metric.isSemimetricTransformer_min_rpow_one`,
  `Metric.isSemimetricTransformer_div_one_add`, `Metric.isSemimetricTransformer_div_one_add_rpow`,
  `Metric.dungHangSemimetric`, `Metric.cantorFunction_pos_of_pos`,
  `Metric.cantorFunction_eq_one_of_one_lt`, `Metric.isSemimetricTransformer_cantorFunction`:
  concrete semimetric transformers and the Dung–Hang specialization $\alpha = 4$ on
  `EuclideanSpace ℝ (Fin n)`.
- `Metric.transformerGenInv`, `Metric.transformerTopLimit`, `Metric.transformerExt`,
  `Metric.ofReal_le_transformerGenInv_apply`, `Metric.tendsto_ofReal_transformerTopLimit`,
  `Metric.transformerTopLimit_rpow`, `Metric.transformerTopLimit_cantorFunction`,
  `Metric.transformerGenInv_lt_top_iff`,
  `Metric.semimetricTriangleModulus_comp_transformer_le_of_lt_top`,
  `Metric.semimetricTriangleModulus_comp_transformer_le`,
  `Metric.IsSemimetricTransformer.tendsto_transformerGenInv_zero`: generalized inverse
  $\Psi^{(-1)}$, top limit $\Psi(\infty) \in (0, \infty]$, transformed triangle-modulus bound, and
  right-hand convergence $\lim_{u \to 0^+} \Psi^{(-1)}(u) = 0$.
- `Metric.isSemimetric_comp_of_monotone_pos`, `Metric.isNormalSemimetric_comp_of_monotone_pos`,
  `Metric.IsNormalSemimetric.comp_transformer`, `Metric.IsRegularSemimetric.comp_transformer`,
  `Metric.IsSemimetricComplete.comp_transformer`: permanence of normality (without continuity at
  $0$), regularity, and completeness under semimetric transformers, together with metric-space and
  Euclidean specializations.

## Source correspondence

- Source file: `gdset-arXiv-v2.tex` (`arXiv:2503.23423v2`)
- `\label{sec:trans-semi-met}` (`lines 785–792`): `Metric.IsSemimetricTransformer`,
  `Metric.isSemimetricTransformer_def`, `Metric.isSemimetricTransformer_iff`,
  `Metric.IsSemimetricTransformer.map_zero`, `Metric.IsSemimetricTransformer.monotoneOn`,
  `Metric.IsSemimetricTransformer.pos_of_pos`,
  `Metric.IsSemimetricTransformer.continuousWithinAt_zero`,
  `Metric.IsSemimetricTransformer.apply_nonneg`, `Metric.IsSemimetricTransformer.eq_zero_iff`,
  `Metric.IsSemimetricTransformer.lt_of_apply_lt`.
- Semimetric composition, uniform equivalence, and topological invariance (`lines 795–826`,
  `lines 908–910`): `Metric.IsSemimetric.comp_transformer`,
  `Metric.semimetricBall_comp_transformer_subset`,
  `Metric.exists_semimetricBall_subset_comp_transformer`,
  `Metric.areUniformlyEquiv_comp_transformer`, `Metric.semimetricTopology_comp_transformer`,
  `Metric.semimetricClosure_comp_transformer`, `Metric.isSemimetricClosed_comp_transformer_iff`,
  `Metric.isSemimetricCompact_comp_transformer_iff`,
  `Metric.isSemimetricRelCompact_comp_transformer_iff`.
- Concrete transformer families and Euclidean specialization (`lines 828–835`):
  `Metric.isSemimetricTransformer_rpow`, `Metric.isSemimetricTransformer_min_rpow_one`,
  `Metric.isSemimetricTransformer_div_one_add`, `Metric.isSemimetricTransformer_div_one_add_rpow`,
  `Metric.dungHangSemimetric`, `Metric.isSemimetric_dungHangSemimetric`,
  `Metric.semimetricTopology_dungHangSemimetric`, `Metric.cantorFunction_pos_of_pos`,
  `Metric.cantorFunction_eq_one_of_one_lt`, `Metric.isSemimetricTransformer_cantorFunction`.
- Generalized inverse and $\Psi(\infty)$ (`lines 846–855`, `894`):
  `Metric.transformerGenInv`, `Metric.transformerTopLimit`, `Metric.transformerExt`,
  `Metric.transformerTopLimit_pos`, `Metric.tendsto_ofReal_transformerTopLimit`,
  `Metric.transformerTopLimit_rpow`, `Metric.transformerTopLimit_cantorFunction`,
  `Metric.transformerGenInv_lt_top_iff`, `Metric.ofReal_le_transformerGenInv_of_apply_le`,
  `Metric.ofReal_le_transformerGenInv_apply`.
- `\label{eq:basic-triangle-ineq-transformer}` (`lines 857–866`):
  `Metric.semimetricTriangleModulus_comp_le_of_lt_top`,
  `Metric.semimetricTriangleModulus_comp_transformer_le_of_lt_top`,
  `Metric.semimetricTriangleModulus_comp_transformer_le`.
- `\label{eq:gen-inv-conv-zero}` (`lines 874–880`):
  `Metric.tendsto_transformerGenInv_nhds_zero`,
  `Metric.IsSemimetricTransformer.tendsto_transformerGenInv_zero`.
- Permanence of normal, regular, and complete semimetrics (`lines 838–843`, `868–902`, `906–907`):
  `Metric.isSemimetric_comp_of_monotone_pos`, `Metric.isNormalSemimetric_comp_of_monotone_pos`,
  `Metric.IsNormalSemimetric.comp_transformer`, `Metric.IsRegularSemimetric.comp_transformer`,
  `Metric.IsSemimetricComplete.comp_transformer`, `Metric.isNormalSemimetric_dungHangSemimetric`,
  `Metric.isRegularSemimetric_dungHangSemimetric`,
  `Metric.isSemimetricComplete_dungHangSemimetric`.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_23423

namespace Metric

/-! ### Semimetric transformers and order-topological calculus -/

section TransformerCalculus

/-- A profile $\Psi : \mathbb{R} \to \mathbb{R}$ is a *semimetric transformer* if $\Psi(0) = 0$,
$\Psi$ is nondecreasing on $[0, \infty)$, $\Psi(t) > 0$ for every $t > 0$, and $\Psi$ is
right-continuous at $0$. -/
def IsSemimetricTransformer (Ψ : ℝ → ℝ) : Prop :=
  Ψ 0 = 0 ∧ MonotoneOn Ψ (Set.Ici 0) ∧ (∀ t > 0, 0 < Ψ t) ∧ ContinuousWithinAt Ψ (Set.Ici 0) 0
theorem isSemimetricTransformer_def (Ψ : ℝ → ℝ) :
    IsSemimetricTransformer Ψ =
      (Ψ 0 = 0 ∧ MonotoneOn Ψ (Set.Ici 0) ∧ (∀ t > 0, 0 < Ψ t) ∧
        ContinuousWithinAt Ψ (Set.Ici 0) 0) := rfl
@[simp, grind =] theorem isSemimetricTransformer_iff {Ψ : ℝ → ℝ} :
    IsSemimetricTransformer Ψ ↔
      Ψ 0 = 0 ∧ MonotoneOn Ψ (Set.Ici 0) ∧ (∀ t > 0, 0 < Ψ t) ∧
        ContinuousWithinAt Ψ (Set.Ici 0) 0 := Iff.rfl
theorem IsSemimetricTransformer.map_zero {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) :
    Ψ 0 = 0 := hΨ.1
theorem IsSemimetricTransformer.monotoneOn {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) :
    MonotoneOn Ψ (Set.Ici 0) := hΨ.2.1
theorem IsSemimetricTransformer.pos_of_pos {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ)
    {t : ℝ} (ht : 0 < t) : 0 < Ψ t := hΨ.2.2.1 t ht
theorem IsSemimetricTransformer.continuousWithinAt_zero {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) : ContinuousWithinAt Ψ (Set.Ici 0) 0 := hΨ.2.2.2

/-- Every semimetric transformer maps $[0, \infty)$ into $[0, \infty)$. -/
theorem IsSemimetricTransformer.apply_nonneg {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Ψ t :=
  hΨ.map_zero ▸ hΨ.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht

/-- On $[0, \infty)$, a semimetric transformer vanishes exclusively at $0$. -/
theorem IsSemimetricTransformer.eq_zero_iff {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ)
    {t : ℝ} (ht : 0 ≤ t) : Ψ t = 0 ↔ t = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ht0 ↦ ht0 ▸ hΨ.map_zero⟩
  rcases ht.eq_or_lt with rfl | hpos
  · rfl
  · exact absurd h0 (hΨ.pos_of_pos hpos).ne'

/-- On $[0, \infty)$, a semimetric transformer is positive if and only if its argument is. -/
theorem IsSemimetricTransformer.pos_iff {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ)
    {t : ℝ} (ht : 0 ≤ t) : 0 < Ψ t ↔ 0 < t :=
  ⟨fun hpos ↦ lt_of_le_of_ne ht fun h0 ↦ hpos.ne' (h0 ▸ hΨ.map_zero), hΨ.pos_of_pos⟩

/-- Strict inequalities in values on $[0, \infty)$ reflect to strict inequalities in arguments:
if $0 \le s$, $0 \le t$, and $\Psi(s) < \Psi(t)$, then $s < t$. -/
theorem IsSemimetricTransformer.lt_of_apply_lt {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Ψ s < Ψ t) : s < t := by
  by_contra hge
  exact h.not_ge (hΨ.monotoneOn ht hs (not_lt.mp hge))

/-- Right-continuity at $0$ and $\Psi(0) = 0$ yield $\delta > 0$ with $\Psi(\delta) < r$ for every
$r > 0$. -/
theorem IsSemimetricTransformer.exists_pos_lt {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ)
    {r : ℝ} (hr : 0 < r) : ∃ δ > 0, Ψ δ < r := by
  have hmem : {t : ℝ | Ψ t < r} ∈ 𝓝[Set.Ici 0] 0 :=
    hΨ.continuousWithinAt_zero.eventually (Iio_mem_nhds (hΨ.map_zero.symm ▸ hr))
  obtain ⟨δ₀, hδ₀, hball⟩ := _root_.Metric.mem_nhdsWithin_iff.mp hmem
  refine ⟨δ₀ / 2, half_pos hδ₀, hball ⟨?_, (half_pos hδ₀).le⟩⟩
  rw [_root_.Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀)]
  exact half_lt_self hδ₀

/-- `Metric.IsSemimetricTransformer` depends only on the restriction of $\Psi$ to $[0, \infty)$. -/
theorem IsSemimetricTransformer.congr {Ψ₁ Ψ₂ : ℝ → ℝ} (hΨ₁ : IsSemimetricTransformer Ψ₁)
    (heq : Set.EqOn Ψ₁ Ψ₂ (Set.Ici 0)) : IsSemimetricTransformer Ψ₂ :=
  ⟨heq (Set.mem_Ici.mpr le_rfl) ▸ hΨ₁.map_zero, hΨ₁.monotoneOn.congr heq,
   fun _ ht ↦ heq ht.le ▸ hΨ₁.pos_of_pos ht,
   hΨ₁.continuousWithinAt_zero.congr (fun _ hy ↦ (heq hy).symm)
     (heq (Set.mem_Ici.mpr le_rfl)).symm⟩

/-- The identity map on $\mathbb{R}$ is a semimetric transformer. -/
theorem isSemimetricTransformer_id : IsSemimetricTransformer id :=
  ⟨rfl, monotoneOn_id, fun _ ht ↦ ht, continuousWithinAt_id⟩

/-- Semimetric transformers are closed under composition. -/
theorem IsSemimetricTransformer.comp {Ψ₁ Ψ₂ : ℝ → ℝ} (h₁ : IsSemimetricTransformer Ψ₁)
    (h₂ : IsSemimetricTransformer Ψ₂) : IsSemimetricTransformer (fun t ↦ Ψ₁ (Ψ₂ t)) := by
  have hmaps : MapsTo Ψ₂ (Set.Ici 0) (Set.Ici 0) := fun _ ht ↦ h₂.apply_nonneg ht
  refine ⟨by simp [h₂.map_zero, h₁.map_zero],
    fun _ ha _ hb hab ↦ h₁.monotoneOn (hmaps ha) (hmaps hb) (h₂.monotoneOn ha hb hab),
    fun _ ht ↦ h₁.pos_of_pos (h₂.pos_of_pos ht), ?_⟩
  have hcont : ContinuousWithinAt Ψ₁ (Set.Ici 0) (Ψ₂ 0) := by
    rw [h₂.map_zero]; exact h₁.continuousWithinAt_zero
  exact hcont.comp h₂.continuousWithinAt_zero hmaps

/-- Truncating a semimetric transformer above at $c > 0$ yields a semimetric transformer. -/
theorem IsSemimetricTransformer.min_const {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ)
    {c : ℝ} (hc : 0 < c) : IsSemimetricTransformer (fun t ↦ min (Ψ t) c) :=
  ⟨by simp [hΨ.map_zero, hc.le],
   fun _ ha _ hb hab ↦ min_le_min_right c (hΨ.monotoneOn ha hb hab),
   fun _ ht ↦ lt_min (hΨ.pos_of_pos ht) hc,
   hΨ.continuousWithinAt_zero.min continuousWithinAt_const⟩

end TransformerCalculus

/-! ### Semimetric composition, uniform equivalence, and topological invariance -/

section CompositionAndTopology

variable {X : Type*}

/-- Composing a semimetric $d$ with any profile $\Psi$ satisfying $\Psi(0) = 0$, monotonicity on
$[0, \infty)$, and $\Psi(t) > 0$ for $t > 0$ produces a semimetric (without continuity at $0$). -/
theorem isSemimetric_comp_of_monotone_pos {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (h0 : Ψ 0 = 0) (hmono : MonotoneOn Ψ (Set.Ici 0)) (hpos : ∀ t > 0, 0 < Ψ t) :
    IsSemimetric (fun x y ↦ Ψ (d x y)) := by
  rw [isSemimetric_iff]
  refine ⟨fun x y ↦ h0 ▸ hmono (Set.mem_Ici.mpr le_rfl) (hd.nonneg x y) (hd.nonneg x y),
    fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ by rw [hxy, hd.self, h0]⟩,
    fun x y ↦ congrArg Ψ (hd.comm x y)⟩
  by_contra hne
  exact (hpos (d x y) (hd.pos_of_ne hne)).ne' hxy

/-- Composing a semimetric $d$ with a semimetric transformer $\Psi$ yields a semimetric
$\widetilde{d}(x, y) = \Psi(d(x, y))$. -/
theorem IsSemimetric.comp_transformer {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) : IsSemimetric (fun x y ↦ Ψ (d x y)) :=
  isSemimetric_comp_of_monotone_pos hd hΨ.map_zero hΨ.monotoneOn (fun _ ht ↦ hΨ.pos_of_pos ht)

/-- Ball inclusion $B_{\Psi \circ d}(x, \Psi(r)) \subseteq B_d(x, r)$ for $r \ge 0$. -/
theorem semimetricBall_comp_transformer_subset {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    semimetricBall (fun u v ↦ Ψ (d u v)) x (Ψ r) ⊆ semimetricBall d x r :=
  fun y hy ↦ mem_semimetricBall_iff.mpr
    (hΨ.lt_of_apply_lt (hd.nonneg x y) hr (mem_semimetricBall_iff.mp hy))

/-- Uniform inner-ball inclusion: for every $r > 0$, there exists $\delta > 0$ such that
$B_d(x, \delta) \subseteq B_{\Psi \circ d}(x, r)$ for all $x \in X$. -/
theorem exists_semimetricBall_subset_comp_transformer {d : X → X → ℝ} (hd : IsSemimetric d)
    {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x : X, semimetricBall d x δ ⊆ semimetricBall (fun u v ↦ Ψ (d u v)) x r := by
  obtain ⟨δ, hδ, hΨδ⟩ := hΨ.exists_pos_lt hr
  refine ⟨δ, hδ, fun x y hy ↦ mem_semimetricBall_iff.mpr ?_⟩
  exact (hΨ.monotoneOn (hd.nonneg x y) hδ.le (mem_semimetricBall_iff.mp hy).le).trans_lt hΨδ

/-- Every semimetric $d$ is uniformly equivalent to $\Psi \circ d$ for any semimetric transformer
$\Psi$. -/
theorem areUniformlyEquiv_comp_transformer {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) : AreUniformlyEquiv d (fun x y ↦ Ψ (d x y)) := by
  rw [areUniformlyEquiv_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ⟨Ψ ε, hΨ.pos_of_pos hε,
    fun x y hxy ↦ hΨ.lt_of_apply_lt (hd.nonneg x y) hε.le hxy⟩⟩
  obtain ⟨δ, hδ, hsub⟩ := exists_semimetricBall_subset_comp_transformer hd hΨ hε
  exact ⟨δ, hδ, fun x y hxy ↦ mem_semimetricBall_iff.mp (hsub x (mem_semimetricBall_iff.mpr hxy))⟩

/-- Transforming a semimetric $d$ by $\Psi$ leaves `Metric.semimetricTopology` unchanged. -/
theorem semimetricTopology_comp_transformer {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) :
    semimetricTopology (fun x y ↦ Ψ (d x y)) = semimetricTopology d :=
  (areUniformlyEquiv_comp_transformer hd hΨ).symm.semimetricTopology_eq

/-- `Metric.semimetricClosure` is invariant under composition with a semimetric transformer. -/
theorem semimetricClosure_comp_transformer {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) (H : Set X) :
    semimetricClosure (fun x y ↦ Ψ (d x y)) H = semimetricClosure d H := by
  rw [semimetricClosure_def, semimetricClosure_def, semimetricTopology_comp_transformer hd hΨ]

/-- `Metric.IsSemimetricClosed` is invariant under composition with a semimetric transformer. -/
theorem isSemimetricClosed_comp_transformer_iff {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) {H : Set X} :
    IsSemimetricClosed (fun x y ↦ Ψ (d x y)) H ↔ IsSemimetricClosed d H := by
  rw [isSemimetricClosed_iff, isSemimetricClosed_iff, semimetricTopology_comp_transformer hd hΨ]

/-- `Metric.IsSemimetricCompact` is invariant under composition with a semimetric transformer. -/
theorem isSemimetricCompact_comp_transformer_iff {d : X → X → ℝ} (hd : IsSemimetric d) {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) {H : Set X} :
    IsSemimetricCompact (fun x y ↦ Ψ (d x y)) H ↔ IsSemimetricCompact d H := by
  rw [isSemimetricCompact_iff, isSemimetricCompact_iff, semimetricTopology_comp_transformer hd hΨ]

/-- `Metric.IsSemimetricRelCompact` is invariant under composition with a semimetric transformer. -/
theorem isSemimetricRelCompact_comp_transformer_iff {d : X → X → ℝ} (hd : IsSemimetric d)
    {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) {H : Set X} :
    IsSemimetricRelCompact (fun x y ↦ Ψ (d x y)) H ↔ IsSemimetricRelCompact d H := by
  rw [isSemimetricRelCompact_iff, isSemimetricRelCompact_iff,
    semimetricClosure_comp_transformer hd hΨ, semimetricTopology_comp_transformer hd hΨ]

end CompositionAndTopology

/-! ### Concrete semimetric transformers and the Dung–Hang Euclidean semimetric -/

section ConcreteTransformers

/-- Every positive real power $t \mapsto t^\alpha$ ($\alpha > 0$) is a semimetric transformer. -/
theorem isSemimetricTransformer_rpow {α : ℝ} (hα : 0 < α) :
    IsSemimetricTransformer (fun t : ℝ ↦ t ^ α) :=
  ⟨Real.zero_rpow hα.ne', fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hα.le,
   fun _ ht ↦ Real.rpow_pos_of_pos ht α, (Real.continuous_rpow_const hα.le).continuousWithinAt⟩

/-- Every truncated power $t \mapsto \min(t^\alpha, 1)$ ($\alpha > 0$) is a semimetric
transformer. -/
theorem isSemimetricTransformer_min_rpow_one {α : ℝ} (hα : 0 < α) :
    IsSemimetricTransformer (fun t : ℝ ↦ min (t ^ α) 1) :=
  (isSemimetricTransformer_rpow hα).min_const zero_lt_one

/-- The rational profile $t \mapsto t / (1 + t)$ is a semimetric transformer. -/
theorem isSemimetricTransformer_div_one_add :
    IsSemimetricTransformer (fun t : ℝ ↦ t / (1 + t)) := by
  refine ⟨by norm_num, fun a ha b hb hab ↦ ?_, fun t ht ↦ div_pos ht (by linarith),
    (ContinuousAt.div continuousAt_id (continuousAt_const.add continuousAt_id)
      (by norm_num)).continuousWithinAt⟩
  rw [Set.mem_Ici] at ha hb
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 + a) (by linarith : (0 : ℝ) < 1 + b)]
  nlinarith

/-- Every rational power $t \mapsto (t / (1 + t))^\alpha$ ($\alpha > 0$) is a semimetric
transformer. -/
theorem isSemimetricTransformer_div_one_add_rpow {α : ℝ} (hα : 0 < α) :
    IsSemimetricTransformer (fun t : ℝ ↦ (t / (1 + t)) ^ α) :=
  (isSemimetricTransformer_rpow hα).comp isSemimetricTransformer_div_one_add

/-- The Dung–Hang semimetric $\widetilde{d}(x, y) = \bigl(\|x - y\| / (1 + \|x - y\|)\bigr)^4$ on
$n$-dimensional Euclidean space $\mathbb{R}^n$. -/
noncomputable def dungHangSemimetric (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (dist x y / (1 + dist x y)) ^ (4 : ℝ)
theorem dungHangSemimetric_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dungHangSemimetric n x y = (dist x y / (1 + dist x y)) ^ (4 : ℝ) := rfl
@[simp, grind =] theorem dungHangSemimetric_apply (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dungHangSemimetric n x y = (dist x y / (1 + dist x y)) ^ (4 : ℝ) := rfl

/-- Natural-power expression of `Metric.dungHangSemimetric`. -/
theorem dungHangSemimetric_eq_pow (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dungHangSemimetric n x y = (dist x y / (1 + dist x y)) ^ 4 :=
  Real.rpow_natCast (dist x y / (1 + dist x y)) 4

/-- `Metric.dungHangSemimetric n` is a semimetric on `EuclideanSpace ℝ (Fin n)`. -/
theorem isSemimetric_dungHangSemimetric (n : ℕ) : IsSemimetric (dungHangSemimetric n) :=
  IsSemimetric.comp_transformer (isSemimetric_dist (EuclideanSpace ℝ (Fin n)))
    (isSemimetricTransformer_div_one_add_rpow (by norm_num : (0 : ℝ) < 4))

/-- `Metric.dungHangSemimetric n` is uniformly equivalent to the Euclidean metric `dist`. -/
theorem areUniformlyEquiv_dungHangSemimetric (n : ℕ) :
    AreUniformlyEquiv (dist : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
      (dungHangSemimetric n) :=
  areUniformlyEquiv_comp_transformer (isSemimetric_dist (EuclideanSpace ℝ (Fin n)))
    (isSemimetricTransformer_div_one_add_rpow (by norm_num : (0 : ℝ) < 4))

/-- `Metric.dungHangSemimetric n` generates the Euclidean topology on `EuclideanSpace ℝ (Fin n)`. -/
theorem semimetricTopology_dungHangSemimetric (n : ℕ) :
    semimetricTopology (dungHangSemimetric n) =
      (inferInstance :
        PseudoMetricSpace (EuclideanSpace ℝ (Fin n))).toUniformSpace.toTopologicalSpace :=
  (semimetricTopology_comp_transformer (isSemimetric_dist (EuclideanSpace ℝ (Fin n)))
    (isSemimetricTransformer_div_one_add_rpow (by norm_num : (0 : ℝ) < 4))).trans
    semimetricTopology_dist

/-- The Cantor–Lebesgue function `TauCeti.cantorFunction` is strictly positive on $(0, \infty)$. -/
theorem cantorFunction_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < TauCeti.cantorFunction t := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (3⁻¹ : ℝ) < 1)
  rw [inv_pow] at hn
  let s : ℕ → Bool := fun i ↦ i == n
  let a₃ : ℕ → Fin 3 := fun i ↦ cond (s i) 2 0
  let a₂ : ℕ → Fin 2 := fun i ↦ cond (s i) 1 0
  have hsum₃ : ∑ i ∈ Finset.range n, Real.ofDigitsTerm a₃ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne : i ≠ n := (Finset.mem_range.mp hi).ne
      simp [Real.ofDigitsTerm, a₃, s, hne]
  have hter_le : (cantorSetEquivNatToBool.symm s : ℝ) ≤ t := by
    have hbound := Real.ofDigits_le_sum_ofDigitsTerm_add a₃ n
    rw [hsum₃, zero_add] at hbound
    exact hbound.trans hn.le
  have hterm₂_pos : 0 < Real.ofDigitsTerm a₂ n := by
    simp only [Real.ofDigitsTerm, a₂, s, beq_self_eq_true, Bool.cond_true, Fin.val_one,
      Nat.cast_one, one_mul]
    positivity
  have hdyad_pos : 0 < Real.ofDigits a₂ :=
    hterm₂_pos.trans_le <|
      (Finset.single_le_sum (f := Real.ofDigitsTerm a₂) (fun _ _ ↦ Real.ofDigitsTerm_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (Real.sum_ofDigitsTerm_le_ofDigits a₂ (n + 1))
  have hval : TauCeti.cantorFunction (cantorSetEquivNatToBool.symm s) = Real.ofDigits a₂ :=
    TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s
  exact (hval ▸ hdyad_pos).trans_le (TauCeti.monotone_cantorFunction hter_le)

/-- `TauCeti.cantorFunction` is identically equal to $1$ on $(1, \infty)$. -/
theorem cantorFunction_eq_one_of_one_lt {t : ℝ} (ht : 1 < t) : TauCeti.cantorFunction t = 1 :=
  TauCeti.cantorFunction_of_one_le ht.le

/-- `TauCeti.cantorFunction` (which restricts to the classical Cantor function on $[0, 1]$ and
equals $1$ on $(1, \infty)$) is a semimetric transformer. -/
theorem isSemimetricTransformer_cantorFunction :
    IsSemimetricTransformer TauCeti.cantorFunction :=
  ⟨TauCeti.cantorFunction_zero, TauCeti.monotone_cantorFunction.monotoneOn (Set.Ici 0),
   fun _ ht ↦ cantorFunction_pos_of_pos ht, TauCeti.continuous_cantorFunction.continuousWithinAt⟩

end ConcreteTransformers

/-! ### Generalized inverse $\Psi^{(-1)}$, top limit $\Psi(\infty)$, and triangle modulus bound -/

section GeneralizedInverseAndModulus

/-- The generalized inverse
$\Psi^{(-1)}(u) = \inf\{\mathrm{ofReal}(t) \mid t \ge 0 \wedge \Psi(t) > u\} \in [0, \infty]$ of
$\Psi : \mathbb{R} \to \mathbb{R}$, equal to $\infty$ when $\{t \ge 0 \mid \Psi(t) > u\}$ is
empty. -/
noncomputable def transformerGenInv (Ψ : ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ u < Ψ t}
theorem transformerGenInv_def (Ψ : ℝ → ℝ) (u : ℝ) :
    transformerGenInv Ψ u =
      sInf {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ u < Ψ t} := rfl

/-- Upper bound $\Psi^{(-1)}(u) \le \mathrm{ofReal}(t)$ whenever $t \ge 0$ and $u < \Psi(t)$. -/
theorem transformerGenInv_le_ofReal {Ψ : ℝ → ℝ} {u t : ℝ} (ht : 0 ≤ t) (hut : u < Ψ t) :
    transformerGenInv Ψ u ≤ ENNReal.ofReal t := sInf_le ⟨t, ht, rfl, hut⟩

/-- `Metric.transformerGenInv Ψ` is monotone on $\mathbb{R}$. -/
theorem transformerGenInv_mono (Ψ : ℝ → ℝ) : Monotone (transformerGenInv Ψ) :=
  fun _ _ huv ↦ le_sInf fun _ ⟨_, ht, hr, hvt⟩ ↦
    hr ▸ transformerGenInv_le_ofReal ht (huv.trans_lt hvt)

/-- Galois lower bound: if $\Psi$ is nondecreasing on $[0, \infty)$, $s \ge 0$, and $\Psi(s) \le u$,
then $\mathrm{ofReal}(s) \le \Psi^{(-1)}(u)$. -/
theorem ofReal_le_transformerGenInv_of_apply_le {Ψ : ℝ → ℝ} (hmono : MonotoneOn Ψ (Set.Ici 0))
    {s u : ℝ} (hs : 0 ≤ s) (hsu : Ψ s ≤ u) :
    ENNReal.ofReal s ≤ transformerGenInv Ψ u := by
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl, hut⟩
  have hst : s < t := by
    by_contra hge
    exact (hsu.trans_lt hut).not_ge (hmono ht hs (not_lt.mp hge))
  exact ENNReal.ofReal_le_ofReal hst.le

/-- Lower bound $\mathrm{ofReal}(u) \le \Psi^{(-1)}(\Psi(u))$ for $u \ge 0$ when $\Psi$ is
nondecreasing on $[0, \infty)$. -/
theorem ofReal_le_transformerGenInv_apply {Ψ : ℝ → ℝ} (hmono : MonotoneOn Ψ (Set.Ici 0))
    {u : ℝ} (hu : 0 ≤ u) : ENNReal.ofReal u ≤ transformerGenInv Ψ (Ψ u) :=
  ofReal_le_transformerGenInv_of_apply_le hmono hu le_rfl

/-- When $\Psi(t) > 0$ for all $t > 0$, `transformerGenInv Ψ u` vanishes for every $u \le 0$. -/
theorem transformerGenInv_eq_zero_of_nonpos {Ψ : ℝ → ℝ} (hpos : ∀ t > 0, 0 < Ψ t) {u : ℝ}
    (hu : u ≤ 0) : transformerGenInv Ψ u = 0 := by
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt fun c hc ↦ ?_)
  obtain ⟨t, ht_pos, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t < c := by
    by_cases htop : c = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' htop
      refine ⟨c.toReal / 2, half_pos hc_pos, ?_⟩
      have hlt : ENNReal.ofReal (c.toReal / 2) < ENNReal.ofReal c.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (half_lt_self hc_pos)
      rwa [ENNReal.ofReal_toReal htop] at hlt
  exact (transformerGenInv_le_ofReal ht_pos.le (hu.trans_lt (hpos t ht_pos))).trans_lt ht_lt

/-- The asymptotic upper limit
$\Psi(\infty) = \sup_{t \ge 0} \mathrm{ofReal}(\Psi(t)) \in [0, \infty]$ of $\Psi : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def transformerTopLimit (Ψ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (Ψ t)
theorem transformerTopLimit_def (Ψ : ℝ → ℝ) :
    transformerTopLimit Ψ = ⨆ t ∈ Set.Ici (0 : ℝ), ENNReal.ofReal (Ψ t) := rfl

/-- Pointwise bound $\mathrm{ofReal}(\Psi(t)) \le \Psi(\infty)$ for every $t \ge 0$. -/
theorem ofReal_apply_le_transformerTopLimit {Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Ψ t) ≤ transformerTopLimit Ψ := le_iSup₂_of_le t ht le_rfl

/-- Whenever $\Psi(t) > 0$ for all $t > 0$, $\Psi(\infty) \in (0, \infty]$ is strictly positive. -/
theorem transformerTopLimit_pos {Ψ : ℝ → ℝ} (hpos : ∀ t > 0, 0 < Ψ t) :
    0 < transformerTopLimit Ψ :=
  (ENNReal.ofReal_pos.mpr (hpos 1 zero_lt_one)).trans_le
    (ofReal_apply_le_transformerTopLimit zero_le_one)

/-- Every semimetric transformer $\Psi$ satisfies $0 < \Psi(\infty)$. -/
theorem IsSemimetricTransformer.transformerTopLimit_pos {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) : 0 < transformerTopLimit Ψ :=
  Papers.arxiv_2503_23423.Metric.transformerTopLimit_pos fun _ ht ↦ hΨ.pos_of_pos ht

/-- For $\Psi$ nondecreasing on $[0, \infty)$, $\mathrm{ofReal}(\Psi(u)) \to \Psi(\infty)$ as
$u \to \infty$. -/
theorem tendsto_ofReal_transformerTopLimit {Ψ : ℝ → ℝ} (hmono : MonotoneOn Ψ (Set.Ici 0)) :
    Tendsto (fun u : ℝ ↦ ENNReal.ofReal (Ψ u)) atTop (𝓝 (transformerTopLimit Ψ)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [transformerTopLimit_def] at ha
    obtain ⟨t₀, ha⟩ := lt_iSup_iff.mp ha
    obtain ⟨ht₀, hat₀⟩ := lt_iSup_iff.mp ha
    rw [Set.mem_Ici] at ht₀
    filter_upwards [eventually_ge_atTop t₀] with u hu
    exact hat₀.trans_le (ENNReal.ofReal_le_ofReal (hmono ht₀ (ht₀.trans hu) hu))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (ofReal_apply_le_transformerTopLimit hu).trans_lt hb

/-- For any semimetric transformer $\Psi$, $\lim_{u \to \infty} \mathrm{ofReal}(\Psi(u)) =
\Psi(\infty)$. -/
theorem IsSemimetricTransformer.tendsto_ofReal_transformerTopLimit {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) :
    Tendsto (fun u : ℝ ↦ ENNReal.ofReal (Ψ u)) atTop (𝓝 (transformerTopLimit Ψ)) :=
  Papers.arxiv_2503_23423.Metric.tendsto_ofReal_transformerTopLimit hΨ.monotoneOn

/-- Every positive power $t \mapsto t^\alpha$ ($\alpha > 0$) has top limit $\Psi(\infty) = \infty$.
-/
theorem transformerTopLimit_rpow {α : ℝ} (hα : 0 < α) :
    transformerTopLimit (fun t : ℝ ↦ t ^ α) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  let t : ℝ := (c.toReal + 1) ^ α⁻¹
  have hr1 : 0 < c.toReal + 1 := by positivity
  have ht_nn : 0 ≤ t := Real.rpow_nonneg hr1.le α⁻¹
  have ht_pow : t ^ α = c.toReal + 1 := by
    rw [← Real.rpow_mul hr1.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hlt : c < ENNReal.ofReal (t ^ α) := by
    have hlt0 : ENNReal.ofReal c.toReal < ENNReal.ofReal (c.toReal + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff hr1).mpr (lt_add_one c.toReal)
    rwa [ENNReal.ofReal_toReal hc.ne, ← ht_pow] at hlt0
  exact hlt.trans_le (ofReal_apply_le_transformerTopLimit (Ψ := fun s ↦ s ^ α) ht_nn)

/-- `TauCeti.cantorFunction` has finite top limit $\Psi(\infty) = 1$. -/
theorem transformerTopLimit_cantorFunction :
    transformerTopLimit TauCeti.cantorFunction = 1 := by
  refine le_antisymm ?_ ?_
  · rw [transformerTopLimit_def]
    exact iSup₂_le fun t _ ↦ ENNReal.ofReal_le_one.mpr (TauCeti.cantorFunction_le_one t)
  · simpa only [TauCeti.cantorFunction_one, ENNReal.ofReal_one] using
      ofReal_apply_le_transformerTopLimit (Ψ := TauCeti.cantorFunction) zero_le_one

/-- For $u \ge 0$, $\Psi^{(-1)}(u) < \infty$ if and only if $\mathrm{ofReal}(u) < \Psi(\infty)$. -/
theorem transformerGenInv_lt_top_iff {Ψ : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    transformerGenInv Ψ u < ⊤ ↔ ENNReal.ofReal u < transformerTopLimit Ψ := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨_, ⟨t, ht, rfl, hut⟩, _⟩ := sInf_lt_iff.mp hlt
    have hΨt_pos : 0 < Ψ t := hu.trans_lt hut
    exact ((ENNReal.ofReal_lt_ofReal_iff hΨt_pos).mpr hut).trans_le
      (ofReal_apply_le_transformerTopLimit ht)
  · rw [transformerTopLimit_def] at hlt
    obtain ⟨t, hlt⟩ := lt_iSup_iff.mp hlt
    obtain ⟨ht, hut_enn⟩ := lt_iSup_iff.mp hlt
    have hΨt_pos : 0 < Ψ t := ENNReal.ofReal_pos.mp (zero_le.trans_lt hut_enn)
    have hut : u < Ψ t := (ENNReal.ofReal_lt_ofReal_iff hΨt_pos).mp hut_enn
    exact (transformerGenInv_le_ofReal ht hut).trans_lt ENNReal.ofReal_lt_top

/-- Finiteness $\Psi^{(-1)}(u) < \infty$ for $u \in [0, \Psi(\infty))$. -/
theorem transformerGenInv_lt_top {Ψ : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hu_lt : ENNReal.ofReal u < transformerTopLimit Ψ) : transformerGenInv Ψ u < ⊤ :=
  (transformerGenInv_lt_top_iff hu).mpr hu_lt

/-- Real-valued Galois bound: if $\Psi$ is nondecreasing on $[0, \infty)$, $s \ge 0$,
$u \in [0, \Psi(\infty))$, and $\Psi(s) \le u$, then $s \le \Psi^{(-1)}(u).\mathrm{toReal}$. -/
theorem le_toReal_transformerGenInv_of_apply_le {Ψ : ℝ → ℝ} (hmono : MonotoneOn Ψ (Set.Ici 0))
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hu_lt : ENNReal.ofReal u < transformerTopLimit Ψ)
    (hsu : Ψ s ≤ u) : s ≤ (transformerGenInv Ψ u).toReal := by
  have hle := ENNReal.toReal_mono (transformerGenInv_lt_top hu hu_lt).ne
    (ofReal_le_transformerGenInv_of_apply_le hmono hs hsu)
  rwa [ENNReal.toReal_ofReal hs] at hle

/-- Extended-real extension $\widehat{\Psi} : [0, \infty] \to [0, \infty]$ sending finite
$r \in [0, \infty)$ to $\mathrm{ofReal}(\Psi(r))$ and $\infty$ to $\Psi(\infty)$. -/
noncomputable def transformerExt (Ψ : ℝ → ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then transformerTopLimit Ψ else ENNReal.ofReal (Ψ r.toReal)
theorem transformerExt_def (Ψ : ℝ → ℝ) (r : ℝ≥0∞) :
    transformerExt Ψ r =
      if r = ⊤ then transformerTopLimit Ψ else ENNReal.ofReal (Ψ r.toReal) := rfl
@[simp, grind =] theorem transformerExt_top (Ψ : ℝ → ℝ) :
    transformerExt Ψ ⊤ = transformerTopLimit Ψ := by simp [transformerExt_def]
theorem transformerExt_of_ne_top {Ψ : ℝ → ℝ} {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    transformerExt Ψ r = ENNReal.ofReal (Ψ r.toReal) := by simp [transformerExt_def, hr]
@[simp] theorem transformerExt_ofReal {Ψ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    transformerExt Ψ (ENNReal.ofReal t) = ENNReal.ofReal (Ψ t) := by
  rw [transformerExt_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]

/-- For every binary function $c : X \to X \to \mathbb{R}$ and $u, v \in \mathbb{R}$,
$\Phi_c(u, v) \le \mathrm{diam}_c(X)$. -/
theorem semimetricTriangleModulus_le_semimetricDiam_univ {X : Type*} (c : X → X → ℝ) (u v : ℝ) :
    semimetricTriangleModulus c u v ≤ semimetricDiam c Set.univ := by
  rw [semimetricTriangleModulus_def]
  exact iSup_le fun x ↦ iSup_le fun _ ↦ iSup_le fun z ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    ofReal_le_semimetricDiam (mem_univ x) (mem_univ z)

/-- For any nonnegative $d : X \to X \to \mathbb{R}$, profile $\Psi$, and subset $H \subseteq X$,
$\mathrm{diam}_{\Psi \circ d}(H) \le \Psi(\infty)$. -/
theorem semimetricDiam_comp_le_transformerTopLimit {X : Type*} {d : X → X → ℝ}
    (hnn : ∀ x y, 0 ≤ d x y) (Ψ : ℝ → ℝ) (H : Set X) :
    semimetricDiam (fun x y ↦ Ψ (d x y)) H ≤ transformerTopLimit Ψ := by
  rw [semimetricDiam_def]
  exact iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ ofReal_apply_le_transformerTopLimit (hnn x y)

/-- Basic triangle-function inequality for nonnegative $d$ and nondecreasing $\Psi$ on
$[0, \infty)$: for $u, v \in [0, \Psi(\infty))$ with
$\Phi_d(\Psi^{(-1)}(u), \Psi^{(-1)}(v)) < \infty$, one has
$\Phi_{\Psi \circ d}(u, v) \le
\mathrm{ofReal}\bigl(\Psi(\Phi_d(\Psi^{(-1)}(u), \Psi^{(-1)}(v)))\bigr)$. -/
theorem semimetricTriangleModulus_comp_le_of_lt_top {X : Type*} {d : X → X → ℝ}
    (hnn : ∀ x y, 0 ≤ d x y) {Ψ : ℝ → ℝ} (hmono : MonotoneOn Ψ (Set.Ici 0)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu_lt : ENNReal.ofReal u < transformerTopLimit Ψ)
    (hv_lt : ENNReal.ofReal v < transformerTopLimit Ψ)
    (hmod : semimetricTriangleModulus d
      (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal < ⊤) :
    semimetricTriangleModulus (fun x y ↦ Ψ (d x y)) u v ≤
      ENNReal.ofReal (Ψ (semimetricTriangleModulus d
        (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal).toReal) := by
  rw [semimetricTriangleModulus_def]
  refine iSup_le fun x ↦ iSup_le fun z ↦ iSup_le fun y ↦ iSup_le fun hxz ↦ iSup_le fun hzy ↦ ?_
  have hxz_le : d x z ≤ (transformerGenInv Ψ u).toReal :=
    le_toReal_transformerGenInv_of_apply_le hmono (hnn x z) hu hu_lt hxz
  have hzy_le : d z y ≤ (transformerGenInv Ψ v).toReal :=
    le_toReal_transformerGenInv_of_apply_le hmono (hnn z y) hv hv_lt hzy
  have hxy_enn : ENNReal.ofReal (d x y) ≤ semimetricTriangleModulus d
      (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal :=
    ofReal_le_semimetricTriangleModulus hxz_le hzy_le
  have hxy_le : d x y ≤ (semimetricTriangleModulus d
      (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal).toReal := by
    have hle := ENNReal.toReal_mono hmod.ne hxy_enn
    rwa [ENNReal.toReal_ofReal (hnn x y)] at hle
  exact ENNReal.ofReal_le_ofReal (hmono (hnn x y) ENNReal.toReal_nonneg hxy_le)

/-- Transformed basic triangle-function inequality for a semimetric $d$ and semimetric transformer
$\Psi$ when $\Phi_d(\Psi^{(-1)}(u), \Psi^{(-1)}(v)) < \infty$. -/
theorem semimetricTriangleModulus_comp_transformer_le_of_lt_top {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu_lt : ENNReal.ofReal u < transformerTopLimit Ψ)
    (hv_lt : ENNReal.ofReal v < transformerTopLimit Ψ)
    (hmod : semimetricTriangleModulus d
      (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal < ⊤) :
    semimetricTriangleModulus (fun x y ↦ Ψ (d x y)) u v ≤
      ENNReal.ofReal (Ψ (semimetricTriangleModulus d
        (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal).toReal) :=
  semimetricTriangleModulus_comp_le_of_lt_top hd.nonneg hΨ.monotoneOn hu hv hu_lt hv_lt hmod

/-- Unconditional extended-real transformed triangle-modulus bound
$\Phi_{\Psi \circ d}(u, v) \le \widehat{\Psi}\bigl(\Phi_d(\Psi^{(-1)}(u), \Psi^{(-1)}(v))\bigr)$
for all $u, v \in [0, \Psi(\infty))$, valid whether $\Phi_d(\Psi^{(-1)}(u), \Psi^{(-1)}(v))$ is
finite or $\infty$. -/
theorem semimetricTriangleModulus_comp_transformer_le {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu_lt : ENNReal.ofReal u < transformerTopLimit Ψ)
    (hv_lt : ENNReal.ofReal v < transformerTopLimit Ψ) :
    semimetricTriangleModulus (fun x y ↦ Ψ (d x y)) u v ≤
      transformerExt Ψ (semimetricTriangleModulus d
        (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal) := by
  set M := semimetricTriangleModulus d
    (transformerGenInv Ψ u).toReal (transformerGenInv Ψ v).toReal
  by_cases htop : M = ⊤
  · rw [htop, transformerExt_top]
    exact (semimetricTriangleModulus_le_semimetricDiam_univ _ u v).trans
      (semimetricDiam_comp_le_transformerTopLimit hd.nonneg Ψ Set.univ)
  · rw [transformerExt_of_ne_top htop]
    exact semimetricTriangleModulus_comp_transformer_le_of_lt_top hd hΨ hu hv hu_lt hv_lt
      (lt_top_iff_ne_top.mpr htop)

/-- Whenever $\Psi(t) > 0$ for all $t > 0$, $\Psi^{(-1)}(u) \to 0$ as $u \to 0$ in $\mathbb{R}$. -/
theorem tendsto_transformerGenInv_nhds_zero {Ψ : ℝ → ℝ} (hpos : ∀ t > 0, 0 < Ψ t) :
    Tendsto (transformerGenInv Ψ) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by simp [ENNReal.ofReal_toReal htop]⟩
  filter_upwards [Iio_mem_nhds (hpos ε₀ hε₀_pos)] with u hu
  exact (transformerGenInv_le_ofReal hε₀_pos.le hu).trans hε₀_le

/-- Right-hand convergence $\lim_{u \to 0^+} \Psi^{(-1)}(u) = 0$ for every semimetric transformer
$\Psi$. -/
theorem IsSemimetricTransformer.tendsto_transformerGenInv_zero {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) :
    Tendsto (transformerGenInv Ψ) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_transformerGenInv_nhds_zero fun _ ht ↦ hΨ.pos_of_pos ht).mono_left nhdsWithin_le_nhds

end GeneralizedInverseAndModulus

/-! ### Permanence of normality, regularity, and completeness under transformers -/

section PermanenceProperties

variable {X : Type*}

/-- Composing a normal semimetric $d$ with any profile $\Psi$ satisfying $\Psi(0) = 0$,
monotonicity on $[0, \infty)$, and $\Psi(t) > 0$ for $t > 0$ yields a normal semimetric (without
requiring continuity of $\Psi$ at $0$). -/
theorem isNormalSemimetric_comp_of_monotone_pos {d : X → X → ℝ} (hd : IsNormalSemimetric d)
    {Ψ : ℝ → ℝ} (h0 : Ψ 0 = 0) (hmono : MonotoneOn Ψ (Set.Ici 0)) (hpos : ∀ t > 0, 0 < Ψ t) :
    IsNormalSemimetric (fun x y ↦ Ψ (d x y)) := by
  refine ⟨isSemimetric_comp_of_monotone_pos hd.isSemimetric h0 hmono hpos, fun u hu v hv ↦ ?_⟩
  by_cases hlt :
      ENNReal.ofReal u < transformerTopLimit Ψ ∧ ENNReal.ofReal v < transformerTopLimit Ψ
  · have hmod := hd.isNormalPremetric.triangleModulus_lt_top
      (ENNReal.toReal_nonneg (a := transformerGenInv Ψ u))
      (ENNReal.toReal_nonneg (a := transformerGenInv Ψ v))
    exact ((semimetricTriangleModulus_comp_le_of_lt_top hd.isSemimetric.nonneg hmono
      hu hv hlt.1 hlt.2 hmod).trans_lt ENNReal.ofReal_lt_top).ne
  · have htop_lt : transformerTopLimit Ψ < ⊤ := by
      rw [not_and_or, not_lt, not_lt] at hlt
      rcases hlt with hu_ge | hv_ge
      · exact hu_ge.trans_lt ENNReal.ofReal_lt_top
      · exact hv_ge.trans_lt ENNReal.ofReal_lt_top
    exact (((semimetricTriangleModulus_le_semimetricDiam_univ _ u v).trans
      (semimetricDiam_comp_le_transformerTopLimit hd.isSemimetric.nonneg Ψ Set.univ)).trans_lt
      htop_lt).ne

/-- Every semimetric transformer preserves `Metric.IsNormalSemimetric`. -/
theorem IsNormalSemimetric.comp_transformer {d : X → X → ℝ} (hd : IsNormalSemimetric d)
    {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) :
    IsNormalSemimetric (fun x y ↦ Ψ (d x y)) :=
  isNormalSemimetric_comp_of_monotone_pos hd hΨ.map_zero hΨ.monotoneOn
    (fun _ ht ↦ hΨ.pos_of_pos ht)

/-- Every semimetric transformer preserves `Metric.IsRegularSemimetric`. -/
theorem IsRegularSemimetric.comp_transformer {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) :
    IsRegularSemimetric (fun x y ↦ Ψ (d x y)) := by
  rw [isRegularSemimetric_iff_tendsto_triangleModulus_diag]
  refine ⟨IsSemimetric.comp_transformer hd.isSemimetric hΨ, ?_⟩
  let g : ℝ → ℝ := fun u ↦ (transformerGenInv Ψ u).toReal
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [g, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΨ.tendsto_transformerGenInv_zero
  let M : ℝ → ℝ≥0∞ := fun u ↦ semimetricTriangleModulus d (g u) (g u)
  have hM : Tendsto M (𝓝[>] 0) (𝓝 0) :=
    (isRegularSemimetric_iff_tendsto_triangleModulus.mp hd).2.comp (hg.prodMk_nhds hg)
  have hM_toReal : Tendsto (fun u ↦ (M u).toReal) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hM
  have hΨM : Tendsto (fun u ↦ ENNReal.ofReal (Ψ (M u).toReal)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Ψ t)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have h0 : ENNReal.ofReal (Ψ 0) = 0 := by simp [hΨ.map_zero]
      exact h0 ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        hΨ.continuousWithinAt_zero.tendsto
    exact hcont.comp hM_toReal
  have hofReal : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto
    rw [ENNReal.ofReal_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_u : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      0 < u ∧ ENNReal.ofReal u < transformerTopLimit Ψ ∧ M u < ⊤ :=
    eventually_mem_nhdsWithin.and <|
      (hofReal.eventually (Iio_mem_nhds hΨ.transformerTopLimit_pos)).and
        (hM.eventually (Iio_mem_nhds ENNReal.zero_lt_top))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hev_u, (ENNReal.tendsto_nhds_zero.mp hΨM) ε hε] with u ⟨hu_pos, hu_lt, hM_lt⟩ hle
  exact (semimetricTriangleModulus_comp_transformer_le_of_lt_top hd.isSemimetric hΨ
    hu_pos.le hu_pos.le hu_lt hu_lt hM_lt).trans hle

/-- Every semimetric transformer preserves `Metric.IsSemimetricComplete` for any semimetric $d$. -/
theorem IsSemimetricComplete.comp_transformer {d : X → X → ℝ} (hd : IsSemimetric d)
    (hc : IsSemimetricComplete d) {Ψ : ℝ → ℝ} (hΨ : IsSemimetricTransformer Ψ) :
    IsSemimetricComplete (fun x y ↦ Ψ (d x y)) := by
  rw [isSemimetricComplete_iff]
  intro u hu
  have hu_d : IsSemimetricCauchy d u := by
    rw [isSemimetricCauchy_iff]
    intro ε hε
    have hmem : {r : ℝ | transformerGenInv Ψ r < ENNReal.ofReal ε} ∈ 𝓝 (0 : ℝ) :=
      (tendsto_transformerGenInv_nhds_zero fun _ ht ↦ hΨ.pos_of_pos ht).eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨δ, hδ, hball⟩ := _root_.Metric.mem_nhds_iff.mp hmem
    obtain ⟨N, hN⟩ := isSemimetricCauchy_iff.mp hu δ hδ
    refine ⟨N, fun m n hm hn ↦ (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
    have hdist : dist (Ψ (d (u m) (u n))) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΨ.apply_nonneg (hd.nonneg (u m) (u n)))]
      exact hN hm hn
    exact (ofReal_le_transformerGenInv_apply hΨ.monotoneOn (hd.nonneg (u m) (u n))).trans_lt
      (hball hdist)
  obtain ⟨x, hx⟩ := isSemimetricComplete_iff.mp hc u hu_d
  refine ⟨x, ?_⟩
  have hx_within : Tendsto (fun n ↦ d x (u n)) atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
      (Eventually.of_forall fun n ↦ hd.nonneg x (u n))
  simpa only [Function.comp_def, hΨ.map_zero] using
    hΨ.continuousWithinAt_zero.tendsto.comp hx_within

/-- Transforming `dist` on any metric space $X$ by a semimetric transformer yields a normal
semimetric. -/
theorem isNormalSemimetric_comp_transformer_dist [MetricSpace X] {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) :
    IsNormalSemimetric (fun x y : X ↦ Ψ (dist x y)) :=
  (isNormalSemimetric_dist X).comp_transformer hΨ

/-- Transforming `dist` on any metric space $X$ by a semimetric transformer yields a regular
semimetric. -/
theorem isRegularSemimetric_comp_transformer_dist [MetricSpace X] {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) :
    IsRegularSemimetric (fun x y : X ↦ Ψ (dist x y)) :=
  IsRegularSemimetric.comp_transformer (isRegularSemimetric_dist X) hΨ

/-- Transforming `dist` on any complete metric space $X$ by a semimetric transformer yields a
complete semimetric. -/
theorem isSemimetricComplete_comp_transformer_dist [MetricSpace X] [CompleteSpace X] {Ψ : ℝ → ℝ}
    (hΨ : IsSemimetricTransformer Ψ) :
    IsSemimetricComplete (fun x y : X ↦ Ψ (dist x y)) :=
  IsSemimetricComplete.comp_transformer (isSemimetric_dist X)
    (isSemimetricComplete_dist_iff_completeSpace.mpr ‹CompleteSpace X›) hΨ

/-- `Metric.dungHangSemimetric n` is a normal semimetric on `EuclideanSpace ℝ (Fin n)`. -/
theorem isNormalSemimetric_dungHangSemimetric (n : ℕ) :
    IsNormalSemimetric (dungHangSemimetric n) :=
  isNormalSemimetric_comp_transformer_dist
    (isSemimetricTransformer_div_one_add_rpow (by norm_num : (0 : ℝ) < 4))

/-- `Metric.dungHangSemimetric n` is a regular semimetric on `EuclideanSpace ℝ (Fin n)`. -/
theorem isRegularSemimetric_dungHangSemimetric (n : ℕ) :
    IsRegularSemimetric (dungHangSemimetric n) :=
  isRegularSemimetric_comp_transformer_dist
    (isSemimetricTransformer_div_one_add_rpow (by norm_num : (0 : ℝ) < 4))

/-- `Metric.dungHangSemimetric n` is a complete semimetric on `EuclideanSpace ℝ (Fin n)`. -/
theorem isSemimetricComplete_dungHangSemimetric (n : ℕ) :
    IsSemimetricComplete (dungHangSemimetric n) :=
  isSemimetricComplete_comp_transformer_dist
    (isSemimetricTransformer_div_one_add_rpow (by norm_num : (0 : ℝ) < 4))

end PermanenceProperties

end Metric

end Papers.arxiv_2503_23423
