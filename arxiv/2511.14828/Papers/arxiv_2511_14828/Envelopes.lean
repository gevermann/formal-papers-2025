module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frances Herr, "Curve Stitching and Dancing
   Planets", arXiv:2511.14828 (v1), https://arxiv.org/abs/2511.14828v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2511_14828.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Planar Curve Envelopes, Epicycloids, Hypocycloids, and the Planet Dance Envelope Theorem

This module formalizes Sections 1.1, 1.2, and 2 of Frances Herr, *Curve Stitching and Dancing
Planets* (`arXiv:2511.14828v1`):

1. **Planar lines and chord lines**: one-dimensional real affine subspaces `IsPlanarLine` in
   $\mathbb{C}$ and the unoriented affine line family `chordLines S` spanned by non-degenerate
   directed chords in $S \subseteq \mathbb{S}^1 \times \mathbb{S}^1$, together with invariance
   under reversing chord orientation ($\alpha \leftrightarrow \beta$).
2. **Geometric tangency and envelopes**: `IsTangentLineAt` and `IsEnvelope` defined via the
   real span of the local contingent cone `tangentConeAt ℝ (γ '' U) (γ t)` for
   $U \in \mathcal{N}(t)$, handling both regular points ($\gamma'(t) \ne 0$) and ordinary cusps
   ($\gamma'(t) = 0, \gamma''(t) \ne 0$) without degeneracy while ruling out constant curves.
3. **Epicycloids and hypocycloids**: the unified parametric equations `trochoidX`, `trochoidY`,
   and `trochoidCurve` ($\gamma_{\alpha, \beta}$), their complex-exponential form, the
   rolling-circle radius decompositions for epicycloids ($0 < \beta \le \alpha$) and hypocycloids
   ($\alpha > 0, \beta < 0, \alpha + \beta \ne 0$), and the $(a - 1)$-petal epicycloid
   `epicycloidCurve a`.
4. **Envelope of a planet dance and modular stitch graphs**: proof that $\gamma_{\alpha, \beta}$
   is an envelope of the chord lines of $\mathcal{P}(\alpha, \beta)$ for all nonzero integers
   $\alpha, \beta$ with $\alpha + \beta \ne 0$ (including antipodal diameter chords hitting
   ordinary cusps), sharpness at $\beta = 0$, and deduction via the Fundamental Correspondence
   that the $(a - 1)$-petal epicycloid is an envelope of $\mathcal{M}(m, a)$ for all $m > 0$
   and $a \ge 2$.

## Main declarations

- `Papers.arxiv_2511_14828.IsPlanarLine`: predicate that an affine subspace of $\mathbb{C}$ has
  real direction of dimension $1$.
- `Papers.arxiv_2511_14828.chordLines`: affine lines spanned by non-degenerate chords in a subset
  of `Circle × Circle`.
- `Papers.arxiv_2511_14828.IsTangentLineAt`, `Papers.arxiv_2511_14828.IsEnvelope`: local
  contingent-cone tangency and planar curve envelope predicates.
- `Papers.arxiv_2511_14828.isTangentLineAt_iff_of_hasDerivAt`: regular-point tangency criterion.
- `Papers.arxiv_2511_14828.isTangentLineAt_of_hasDerivAt_zero_second_order`: ordinary-cusp
  tangency criterion.
- `Papers.arxiv_2511_14828.trochoidX`, `Papers.arxiv_2511_14828.trochoidY`,
  `Papers.arxiv_2511_14828.trochoidCurve`, `Papers.arxiv_2511_14828.epicycloidCurve`:
  unified epicycloid and hypocycloid parameterizations.
- `Papers.arxiv_2511_14828.planetDance_trochoidCurve_isEnvelope`: envelope theorem for planet
  dances $\mathcal{P}(\alpha, \beta)$.
- `Papers.arxiv_2511_14828.modularStitchGraph_epicycloid_isEnvelope`: the $(a - 1)$-petal
  epicycloid is an envelope of $\mathcal{M}(m, a)$.

## Source correspondence

- Definition of envelope (Definition 1.1): `resubmission.tex:195-197` -> `IsTangentLineAt`,
  `IsEnvelope`, `IsEnvelope.mono`, `not_isTangentLineAt_const`
- Epicycloid envelope of $\mathcal{M}(m, a)$ and discrete samplings (`fact:baby-envelopes`,
  Fact 1.2): `resubmission.tex:248-250`, `372` -> `planetDanceSampling_trochoidCurve_isEnvelope`,
  `modularStitchGraph_epicycloid_isEnvelope`, `modularStitchGraph_trochoid_isEnvelope`
- Unified epicycloid and hypocycloid equations (`eq:epicycloid`), periodicity, and rolling-circle
  radii: `resubmission.tex:266-288` -> `trochoidX`, `trochoidY`, `trochoidCurve`,
  `trochoidCurve_eq_exp`, `trochoidCurve_periodic_two_pi`, `epicycloidFixedRadius`,
  `epicycloidRollingRadius`, `trochoidCurve_eq_epicycloid_rolling`, `hypocycloidFixedRadius`,
  `hypocycloidRollingRadius`, `trochoidCurve_eq_hypocycloid_pos_sum`,
  `trochoidCurve_eq_hypocycloid_neg_sum`, `epicycloidCurve`
- Envelope of a planet dance (`prop:envelope-full-statement`, Proposition 2.3):
  `resubmission.tex:348-350` -> `planetDance_trochoidCurve_isEnvelope`,
  `IsPositivePlanetDance.trochoidCurve_isEnvelope`,
  `IsNegativePlanetDance.trochoidCurve_isEnvelope`, `not_isEnvelope_trochoidCurve_one_zero`,
  `not_isEnvelope_trochoidCurve_one_neg_one`
- Unoriented chord lines invariant under swapping $\alpha$ and $\beta$ (Remark 3.1):
  `resubmission.tex:410-412` -> `chordLines_swap_image`, `chordLines_planetDance_comm`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_14828

open Filter
open scoped Topology Pointwise

/-! ### Planar affine lines and chord line families -/

/-- An affine subspace of the complex plane $\mathbb{C}$ is a planar line if its real direction
submodule has dimension $1$. -/
def IsPlanarLine (ℓ : AffineSubspace ℝ ℂ) : Prop :=
  Module.finrank ℝ ℓ.direction = 1

/-- Unfolded equation for `IsPlanarLine`. -/
theorem isPlanarLine_def (ℓ : AffineSubspace ℝ ℂ) :
    IsPlanarLine ℓ = (Module.finrank ℝ ℓ.direction = 1) := by
  rfl

/-- Characterization of `IsPlanarLine` via `Module.finrank`. -/
@[simp]
theorem isPlanarLine_iff {ℓ : AffineSubspace ℝ ℂ} :
    IsPlanarLine ℓ ↔ Module.finrank ℝ ℓ.direction = 1 := by
  rfl

/-- Any two distinct points in $\mathbb{C}$ span a planar affine line over $\mathbb{R}$. -/
theorem isPlanarLine_affineSpan_pair {z₁ z₂ : ℂ} (h : z₁ ≠ z₂) :
    IsPlanarLine line[ℝ, z₁, z₂] := by
  rw [isPlanarLine_iff, direction_affineSpan, vectorSpan_pair_rev]
  exact finrank_span_singleton (sub_ne_zero.mpr h.symm)

/-- The family of planar affine lines spanned by all non-degenerate chords ($c_1 \ne c_2$) in a
directed chord set $S \subseteq \mathbb{S}^1 \times \mathbb{S}^1$. -/
noncomputable def chordLines (S : Set (Circle × Circle)) : Set (AffineSubspace ℝ ℂ) :=
  {ℓ | ∃ c ∈ S, c.1 ≠ c.2 ∧ ℓ = line[ℝ, (c.1 : ℂ), (c.2 : ℂ)]}

/-- Unfolded equation for `chordLines`. -/
theorem chordLines_def (S : Set (Circle × Circle)) :
    chordLines S = {ℓ | ∃ c ∈ S, c.1 ≠ c.2 ∧ ℓ = line[ℝ, (c.1 : ℂ), (c.2 : ℂ)]} := by
  rfl

/-- Membership characterization for `chordLines`. -/
@[simp]
theorem mem_chordLines_iff {S : Set (Circle × Circle)} {ℓ : AffineSubspace ℝ ℂ} :
    ℓ ∈ chordLines S ↔ ∃ c ∈ S, c.1 ≠ c.2 ∧ ℓ = line[ℝ, (c.1 : ℂ), (c.2 : ℂ)] := by
  rfl

/-- Inclusion of directed chord sets induces inclusion of their chord line families. -/
theorem chordLines_mono {S₁ S₂ : Set (Circle × Circle)} (h : S₁ ⊆ S₂) :
    chordLines S₁ ⊆ chordLines S₂ := by
  rintro ℓ ⟨c, hc, hne, rfl⟩
  exact ⟨c, h hc, hne, rfl⟩

/-- Every element of `chordLines S` is a one-dimensional planar line in $\mathbb{C}$. -/
theorem isPlanarLine_of_mem_chordLines {S : Set (Circle × Circle)} {ℓ : AffineSubspace ℝ ℂ}
    (hℓ : ℓ ∈ chordLines S) : IsPlanarLine ℓ := by
  rcases hℓ with ⟨c, _, hne, rfl⟩
  exact isPlanarLine_affineSpan_pair (Subtype.coe_ne_coe.mpr hne)

/-- Reversing the orientation of every chord in $S$ leaves the family of unoriented chord lines
unchanged. -/
theorem chordLines_swap_image (S : Set (Circle × Circle)) :
    chordLines (Prod.swap '' S) = chordLines S := by
  ext ℓ
  simp only [mem_chordLines_iff, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨p, q, ⟨p₀, q₀, hpq, rfl, rfl⟩, hne, rfl⟩
    exact ⟨p₀, q₀, hpq, hne.symm, AffineSubspace.affineSpan_pair_comm⟩
  · rintro ⟨p, q, hpq, hne, rfl⟩
    exact ⟨q, p, ⟨p, q, hpq, rfl, rfl⟩, hne.symm, AffineSubspace.affineSpan_pair_comm⟩

/-- Swapping $\alpha$ and $\beta$ in a planet dance preserves the set of unoriented chord lines in
the plane. -/
theorem chordLines_planetDance_comm (α β : ℤ) :
    chordLines (planetDance α β) = chordLines (planetDance β α) := by
  rw [← swap_image_planetDance, chordLines_swap_image]

/-- When $\alpha = \beta$, every chord of $\mathcal{P}(\alpha, \alpha)$ is degenerate ($c_1 = c_2$),
so `chordLines` is empty. -/
theorem chordLines_planetDance_self (α : ℤ) :
    chordLines (planetDance α α) = ∅ := by
  ext ℓ
  simp only [mem_chordLines_iff, mem_planetDance_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨p, q⟩, ⟨_, _, rfl, rfl⟩, hne, _⟩
  exact hne rfl

/-- Whenever $\alpha \ne \beta$, the planet dance $\mathcal{P}(\alpha, \beta)$ determines at least
one non-degenerate chord line (witnessed at $t = \frac{1}{2 |\alpha - \beta|}$). -/
theorem nonempty_chordLines_planetDance {α β : ℤ} (hne : α ≠ β) :
    (chordLines (planetDance α β)).Nonempty := by
  have hd_pos : (0 : ℝ) < |(α : ℝ) - (β : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Int.cast_injective.ne hne))
  let t : ℝ := 1 / (2 * |(α : ℝ) - (β : ℝ)|)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ |(α : ℝ) - (β : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    rw [div_le_one (by positivity)]
    linarith
  let c : Circle × Circle := (circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t))
  refine ⟨line[ℝ, (c.1 : ℂ), (c.2 : ℂ)],
    mem_chordLines_iff.mpr ⟨c, mem_planetDance_iff.mpr ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_, rfl⟩⟩
  intro heq
  rcases circleTurn_eq_iff_exists_int.mp heq with ⟨k, hk⟩
  have hdiff : |(α : ℝ) * t - (β : ℝ) * t| = 1 / 2 := by
    have hmul : (α : ℝ) * t - (β : ℝ) * t = ((α : ℝ) - (β : ℝ)) * t := by ring
    rw [hmul, abs_mul, abs_of_nonneg ht0]
    dsimp [t]
    field_simp [hd_pos.ne']
  rw [hk, ← Int.cast_abs] at hdiff
  have htwo : (2 * |k| : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * ((|k| : ℤ) : ℝ) = 1 by linarith)
  omega

/-! ### Geometric tangency and envelopes via local contingent cones -/

/-- An affine subspace $\ell$ is tangent to a parameterized planar curve $\gamma : \mathbb{R} \to
\mathbb{C}$ at parameter $t$ if $\ell$ is a planar line through $\gamma(t)$ whose direction equals
the real linear span of the contingent cone of $\gamma(U)$ at $\gamma(t)$ for some neighborhood
$U$ of $t$. -/
def IsTangentLineAt (ℓ : AffineSubspace ℝ ℂ) (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  IsPlanarLine ℓ ∧ γ t ∈ ℓ ∧
    ∃ U ∈ 𝓝 t, Submodule.span ℝ (tangentConeAt ℝ (γ '' U) (γ t)) = ℓ.direction

/-- Unfolded equation for `IsTangentLineAt`. -/
theorem isTangentLineAt_def (ℓ : AffineSubspace ℝ ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    IsTangentLineAt ℓ γ t =
      (IsPlanarLine ℓ ∧ γ t ∈ ℓ ∧
        ∃ U ∈ 𝓝 t, Submodule.span ℝ (tangentConeAt ℝ (γ '' U) (γ t)) = ℓ.direction) := by
  rfl

/-- A parameterized planar curve $\gamma : \mathbb{R} \to \mathbb{C}$ is an envelope of a family
of lines $L$ in the plane if every $\ell \in L$ is tangent to $\gamma$ at some parameter $t$. -/
def IsEnvelope (γ : ℝ → ℂ) (L : Set (AffineSubspace ℝ ℂ)) : Prop :=
  ∀ ℓ ∈ L, ∃ t : ℝ, IsTangentLineAt ℓ γ t

/-- Unfolded equation for `IsEnvelope`. -/
theorem isEnvelope_def (γ : ℝ → ℂ) (L : Set (AffineSubspace ℝ ℂ)) :
    IsEnvelope γ L = ∀ ℓ ∈ L, ∃ t : ℝ, IsTangentLineAt ℓ γ t := by
  rfl

/-- An envelope of a line family $L_2$ is also an envelope of every subfamily
$L_1 \subseteq L_2$. -/
theorem IsEnvelope.mono {γ : ℝ → ℂ} {L₁ L₂ : Set (AffineSubspace ℝ ℂ)}
    (hγ : IsEnvelope γ L₂) (hL : L₁ ⊆ L₂) : IsEnvelope γ L₁ :=
  fun ℓ hℓ ↦ hγ ℓ (hL hℓ)

/-- A constant curve $t \mapsto z_0$ has no tangent line at any parameter $t \in \mathbb{R}$. -/
theorem not_isTangentLineAt_const (ℓ : AffineSubspace ℝ ℂ) (z₀ : ℂ) (t : ℝ) :
    ¬ IsTangentLineAt ℓ (fun _ ↦ z₀) t := by
  rintro ⟨hℓ, _, U, _, hspan⟩
  have himg : (fun _ : ℝ ↦ z₀) '' U ⊆ {z₀} := by
    rintro _ ⟨_, _, rfl⟩
    exact Set.mem_singleton z₀
  have hnacc : ¬ AccPt z₀ (𝓟 ({z₀} : Set ℂ)) := by
    rw [accPt_iff_frequently, Filter.not_frequently]
    exact Filter.Eventually.of_forall fun y ⟨hy₁, hy₂⟩ ↦ hy₁ (Set.mem_singleton_iff.mp hy₂)
  have hsub : tangentConeAt ℝ ((fun _ : ℝ ↦ z₀) '' U) z₀ ⊆ (0 : Set ℂ) :=
    (tangentConeAt_mono himg).trans (tangentConeAt_subset_zero hnacc)
  have hbot : Submodule.span ℝ (tangentConeAt ℝ ((fun _ : ℝ ↦ z₀) '' U) z₀) ≤ ⊥ :=
    Submodule.span_le.mpr (hsub.trans (by simp))
  have hdir : ℓ.direction = ⊥ := le_bot_iff.mp (hspan ▸ hbot)
  rw [isPlanarLine_iff, hdir, finrank_bot] at hℓ
  exact zero_ne_one hℓ

/-- Master contingent-cone calculation for local asymptotic expansions
$\gamma(u) - \gamma(t) = \varphi(u) \cdot w + o(|\varphi(u)|)$ with $w \ne 0$:
for every neighborhood $U$ of $t$, $w$ lies in the contingent cone of $\gamma(U)$ at $\gamma(t)$,
and on a sufficiently small ball around $t$ the real span of the contingent cone equals
$\mathbb{R} \cdot w$. -/
private lemma span_tangentConeAt_eq_of_expansion {γ : ℝ → ℂ} {φ : ℝ → ℝ} {w : ℂ} {t : ℝ}
    (hw : w ≠ 0) (hφ_zero : ∀ u, φ u = 0 ↔ u = t) (hφ_cont : ContinuousAt φ t)
    (hφ_tendsto : ∀ s : ℕ → ℝ, Tendsto (fun n ↦ |φ (s n)|) atTop (𝓝 0) → Tendsto s atTop (𝓝 t))
    (hR : Tendsto (fun u ↦ |φ u|⁻¹ * ‖γ u - γ t - φ u • w‖) (𝓝 t) (𝓝 0)) :
    (∀ U ∈ 𝓝 t, w ∈ tangentConeAt ℝ (γ '' U) (γ t)) ∧
      ∃ U ∈ 𝓝 t, Submodule.span ℝ (tangentConeAt ℝ (γ '' U) (γ t)) = ℝ ∙ w := by
  classical
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hφt : φ t = 0 := (hφ_zero t).mpr rfl
  let q : ℝ → ℝ := fun u ↦ |φ u|⁻¹ * ‖γ u - γ t - φ u • w‖
  have hq_ev : ∀ᶠ u in 𝓝 t, q u < ‖w‖ / 2 :=
    (tendsto_order.mp hR).2 (‖w‖ / 2) (half_pos hw_pos)
  rcases Metric.eventually_nhds_iff.mp hq_ev with ⟨δ, hδ, hδ_bound⟩
  have h_rem_le : ∀ u ∈ Metric.ball t δ, ‖γ u - γ t - φ u • w‖ ≤ (‖w‖ / 2) * |φ u| := by
    intro u hu
    by_cases hut : u = t
    · subst hut
      simp [hφt]
    · have hφu : φ u ≠ 0 := mt (hφ_zero u).mp hut
      have hpos : 0 < |φ u| := abs_pos.mpr hφu
      have hlt : |φ u|⁻¹ * ‖γ u - γ t - φ u • w‖ < ‖w‖ / 2 :=
        hδ_bound (Metric.mem_ball.mp hu)
      have hmul := mul_lt_mul_of_pos_left hlt hpos
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      linarith
  have h_lower : ∀ u ∈ Metric.ball t δ, (‖w‖ / 2) * |φ u| ≤ ‖γ u - γ t‖ := by
    intro u hu
    have h1 := h_rem_le u hu
    have h2 : ‖φ u • w‖ ≤ ‖γ u - γ t‖ + ‖γ u - γ t - φ u • w‖ :=
      calc ‖φ u • w‖ = ‖(γ u - γ t) - (γ u - γ t - φ u • w)‖ := by congr 1; abel
        _ ≤ ‖γ u - γ t‖ + ‖γ u - γ t - φ u • w‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h2
    linarith
  have h_upper : ∀ u ∈ Metric.ball t δ, ‖γ u - γ t‖ ≤ (3 * ‖w‖ / 2) * |φ u| := by
    intro u hu
    have h1 := h_rem_le u hu
    have h2 : ‖γ u - γ t‖ ≤ ‖γ u - γ t - φ u • w‖ + ‖φ u • w‖ :=
      calc ‖γ u - γ t‖ = ‖(γ u - γ t - φ u • w) + φ u • w‖ := by congr 1; abel
        _ ≤ ‖γ u - γ t - φ u • w‖ + ‖φ u • w‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h2
    linarith
  have hw_mem : ∀ U ∈ 𝓝 t, w ∈ tangentConeAt ℝ (γ '' U) (γ t) := by
    intro U hU
    let s : ℕ → ℝ := fun n ↦ t + δ / ((n : ℝ) + 2)
    have hs_tendsto : Tendsto s atTop (𝓝 t) := by
      have hdiv : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    have hs_ball : ∀ n, s n ∈ Metric.ball t δ := by
      intro n
      rw [Metric.mem_ball, Real.dist_eq]
      have hpos : (0 : ℝ) < δ / ((n : ℝ) + 2) := by positivity
      have hsub : s n - t = δ / ((n : ℝ) + 2) := by ring
      rw [hsub, abs_of_pos hpos]
      exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hs_ne : ∀ n, s n ≠ t := by
      intro n heq
      have hpos : (0 : ℝ) < δ / ((n : ℝ) + 2) := by positivity
      have hsub : s n - t = δ / ((n : ℝ) + 2) := by ring
      linarith
    let c : ℕ → ℝ := fun n ↦ (φ (s n))⁻¹
    let d : ℕ → ℂ := fun n ↦ γ (s n) - γ t
    have hφs_tendsto : Tendsto (fun n ↦ |φ (s n)|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ φ (s n)) atTop (𝓝 (φ t)) := hφ_cont.tendsto.comp hs_tendsto
      rw [hφt] at h1
      simpa using h1.abs
    have hd₀ : Tendsto d atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ h_upper (s n) (hs_ball n)) ?_
      simpa using hφs_tendsto.const_mul (3 * ‖w‖ / 2)
    have hds : ∀ᶠ n in atTop, γ t + d n ∈ γ '' U := by
      filter_upwards [hs_tendsto.eventually hU] with n hn
      exact ⟨s n, hn, by simp [d]⟩
    have hcd : Tendsto (fun n ↦ c n • d n) atTop (𝓝 w) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have heq_norm : (fun n ↦ ‖c n • d n - w‖) = fun n ↦ q (s n) := by
        ext n
        have hφ_ne : φ (s n) ≠ 0 := mt (hφ_zero (s n)).mp (hs_ne n)
        have hcd_sub : c n • d n - w = (φ (s n))⁻¹ • (γ (s n) - γ t - φ (s n) • w) := by
          have hφC : (φ (s n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ_ne
          simp only [c, d, Complex.real_smul]
          push_cast
          field_simp [hφC]
        rw [hcd_sub, norm_smul, Real.norm_eq_abs, abs_inv]
      rw [heq_norm]
      exact hR.comp hs_tendsto
    exact mem_tangentConeAt_of_seq atTop c d hd₀ hds hcd
  refine ⟨hw_mem, Metric.ball t δ, Metric.ball_mem_nhds t hδ, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro y hy
    rcases mem_tangentConeAt_iff_exists_seq.mp hy with ⟨c, d, hd₀, hds, hcd⟩
    have hex : ∀ n, ∃ u ∈ Metric.ball t δ,
        γ t + d n ∈ γ '' Metric.ball t δ → γ u = γ t + d n := by
      intro n
      by_cases hn : γ t + d n ∈ γ '' Metric.ball t δ
      · rcases hn with ⟨u, hu, hu_eq⟩
        exact ⟨u, hu, fun _ ↦ hu_eq⟩
      · exact ⟨t, Metric.mem_ball_self hδ, fun h' ↦ False.elim (hn h')⟩
    choose s hs_ball hs_eq using hex
    have hd_ev : ∀ᶠ n in atTop, d n = γ (s n) - γ t := by
      filter_upwards [hds] with n hn
      rw [hs_eq n hn, add_sub_cancel_left]
    have hγs_zero : Tendsto (fun n ↦ ‖γ (s n) - γ t‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hd₀).congr'
        (hd_ev.mono fun _ hn ↦ congrArg norm hn)
    have hφs_zero : Tendsto (fun n ↦ |φ (s n)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun n ↦ (le_div_iff₀' (half_pos hw_pos)).mpr (h_lower (s n) (hs_ball n))) ?_
      simpa using hγs_zero.div_const (‖w‖ / 2)
    have hs_tendsto : Tendsto s atTop (𝓝 t) := hφ_tendsto s hφs_zero
    have hq_tendsto : Tendsto (fun n ↦ q (s n)) atTop (𝓝 0) := hR.comp hs_tendsto
    have hdiff_zero : Tendsto (fun n ↦ c n • d n - (c n * φ (s n)) • w) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hub_tendsto :
          Tendsto (fun n ↦ (2 / ‖w‖) * ‖c n • d n‖ * q (s n)) atTop (𝓝 0) := by
        simpa using (hcd.norm.const_mul (2 / ‖w‖)).mul hq_tendsto
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hd_ev.mono fun n hn ↦ ?_) hub_tendsto
      change ‖c n • d n - (c n * φ (s n)) • w‖ ≤ (2 / ‖w‖) * ‖c n • d n‖ * q (s n)
      rw [hn, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hq_nn : 0 ≤ q (s n) := by dsimp [q]; positivity
      by_cases hφn : φ (s n) = 0
      · have hsn : s n = t := (hφ_zero (s n)).mp hφn
        simp only [hsn, hφt, sub_self, zero_smul, norm_zero, mul_zero]
        positivity
      · have hpos_φ : 0 < |φ (s n)| := abs_pos.mpr hφn
        have hrem_eq : ‖γ (s n) - γ t - φ (s n) • w‖ = |φ (s n)| * q (s n) := by
          dsimp [q]
          rw [← mul_assoc, mul_inv_cancel₀ hpos_φ.ne', one_mul]
        have hφ_le : |φ (s n)| ≤ (2 / ‖w‖) * ‖γ (s n) - γ t‖ := by
          have hlow := h_lower (s n) (hs_ball n)
          rw [div_mul_eq_mul_div, le_div_iff₀ hw_pos]
          linarith
        calc |c n| * ‖γ (s n) - γ t - φ (s n) • w‖
            = |c n| * |φ (s n)| * q (s n) := by rw [hrem_eq]; ring
          _ ≤ |c n| * ((2 / ‖w‖) * ‖γ (s n) - γ t‖) * q (s n) := by gcongr
          _ = (2 / ‖w‖) * ‖c n • (γ (s n) - γ t)‖ * q (s n) := by
              rw [norm_smul, Real.norm_eq_abs]
              ring
    have hproj_tendsto : Tendsto (fun n ↦ (c n * φ (s n)) • w) atTop (𝓝 y) := by
      simpa using hcd.sub hdiff_zero
    exact (ℝ ∙ w).isClosed_of_finiteDimensional.mem_of_tendsto hproj_tendsto
      (Eventually.of_forall fun n ↦ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span (hw_mem _ (Metric.ball_mem_nhds t hδ))

/-- At a regular point where $\gamma'(t) = v \ne 0$, a planar line $\ell$ is tangent to $\gamma$
at $t$ if and only if $\gamma(t) \in \ell$ and $v$ belongs to the direction of $\ell$. -/
theorem isTangentLineAt_iff_of_hasDerivAt {ℓ : AffineSubspace ℝ ℂ} {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hv : v ≠ 0) (hℓ : IsPlanarLine ℓ) :
    IsTangentLineAt ℓ γ t ↔ γ t ∈ ℓ ∧ v ∈ ℓ.direction := by
  have hexp := span_tangentConeAt_eq_of_expansion (γ := γ) (φ := fun u ↦ u - t) hv
    (fun _ ↦ sub_eq_zero) (by fun_prop)
    (fun _ hs ↦ tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using hs))
    (by simpa [Real.norm_eq_abs] using hasDerivAt_iff_tendsto.mp hγ)
  constructor
  · rintro ⟨_, hmem, U, hU, hspan⟩
    exact ⟨hmem, hspan ▸ Submodule.subset_span (hexp.1 U hU)⟩
  · rintro ⟨hmem, hv_dir⟩
    rcases hexp.2 with ⟨U, hU, hspan⟩
    exact ⟨hℓ, hmem, U, hU,
      hspan.trans (eq_span_singleton_of_mem_of_finrank_eq_one hℓ hv_dir hv).symm⟩

/-- Sufficient condition for tangency at a regular point where $\gamma'(t) = v \ne 0$. -/
theorem isTangentLineAt_of_hasDerivAt {ℓ : AffineSubspace ℝ ℂ} {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hv : v ≠ 0) (hℓ : IsPlanarLine ℓ) (hmem : γ t ∈ ℓ)
    (hdir : v ∈ ℓ.direction) : IsTangentLineAt ℓ γ t :=
  (isTangentLineAt_iff_of_hasDerivAt hγ hv hℓ).mpr ⟨hmem, hdir⟩

/-- At an ordinary cusp where $\gamma'(t) = 0$ and $\gamma''(t) = w \ne 0$, a planar line $\ell$
through $\gamma(t)$ directed along $w$ is tangent to $\gamma$ at $t$. -/
theorem isTangentLineAt_of_hasDerivAt_zero_second_order {ℓ : AffineSubspace ℝ ℂ} {γ : ℝ → ℂ}
    {w : ℂ} {t : ℝ} (hγ₀ : HasDerivAt γ 0 t) (hdiff : Differentiable ℝ γ)
    (hw_deriv : HasDerivAt (deriv γ) w t) (hw : w ≠ 0) (hℓ : IsPlanarLine ℓ)
    (hmem : γ t ∈ ℓ) (hdir : w ∈ ℓ.direction) : IsTangentLineAt ℓ γ t := by
  let φ : ℝ → ℝ := fun u ↦ (u - t) ^ 2 / 2
  have hφ_zero : ∀ u, φ u = 0 ↔ u = t := by
    intro u
    dsimp [φ]
    constructor
    · intro h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    · rintro rfl
      norm_num
  have hφ_tendsto : ∀ s : ℕ → ℝ,
      Tendsto (fun n ↦ |φ (s n)|) atTop (𝓝 0) → Tendsto s atTop (𝓝 t) := by
    intro s hs
    rw [tendsto_iff_dist_tendsto_zero]
    have hsq : Tendsto (fun n ↦ (s n - t) ^ 2) atTop (𝓝 0) := by
      have heq : (fun n ↦ (s n - t) ^ 2) = fun n ↦ 2 * |φ (s n)| := by
        ext n
        dsimp [φ]
        rw [abs_of_nonneg (by positivity)]
        ring
      rw [heq]
      simpa using hs.const_mul 2
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.dist_eq] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  let R : ℝ → ℂ := fun u ↦ γ u - γ t - φ u • w
  have hR_deriv : ∀ x : ℝ, HasDerivAt R (deriv γ x - (x - t) • w) x := by
    intro x
    have hφ_deriv : HasDerivAt φ (x - t) x := by
      convert (((hasDerivAt_id x).sub_const t).pow 2).div_const 2 using 1
      · ext u; simp [φ]
      · simp
    exact ((hdiff x).hasDerivAt.sub_const (γ t)).sub (hφ_deriv.smul_const w)
  have hR_tendsto : Tendsto (fun u ↦ |φ u|⁻¹ * ‖R u‖) (𝓝 t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ho : (fun x ↦ deriv γ x - (x - t) • w) =o[𝓝 t] fun x ↦ x - t := by
      simpa [hγ₀.deriv] using hw_deriv.isLittleO
    rcases Metric.eventually_nhds_iff.mp (ho.def (by positivity : 0 < ε / 4)) with ⟨δ, hδ, hδ_bd⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases hut : u = t
    · subst hut
      simp [(hφ_zero u).mpr rfl, hε]
    · have hseg_sub : ∀ x ∈ Set.uIcc t u, ‖x - t‖ ≤ ‖u - t‖ := by
        intro x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases Set.mem_uIcc.mp hx with ⟨_, _⟩ | ⟨_, _⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hbound : ∀ x ∈ Set.uIcc t u, ‖deriv γ x - (x - t) • w‖ ≤ (ε / 4) * ‖u - t‖ := by
        intro x hx
        have hx_lt : dist x t < δ :=
          lt_of_le_of_lt (by simpa [Real.dist_eq] using hseg_sub x hx) hu
        exact (hδ_bd hx_lt).trans (mul_le_mul_of_nonneg_left (hseg_sub x hx) (by positivity))
      have hmvt : ‖R u - R t‖ ≤ ((ε / 4) * ‖u - t‖) * ‖u - t‖ :=
        (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ ↦ (hR_deriv x).hasDerivWithinAt) hbound
          Set.left_mem_uIcc Set.right_mem_uIcc
      have hRt : R t = 0 := by simp [R, (hφ_zero t).mpr rfl]
      have hsq : |u - t| * |u - t| = (u - t) ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
      rw [hRt, sub_zero, Real.norm_eq_abs, mul_assoc, hsq] at hmvt
      have hφu_pos : 0 < φ u := by
        dsimp [φ]
        have hsq_pos : 0 < (u - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hut)
        positivity
      have hprod : |φ u|⁻¹ * ‖R u‖ ≤ ε / 2 := by
        rw [abs_of_pos hφu_pos]
        dsimp [φ]
        calc ((u - t) ^ 2 / 2)⁻¹ * ‖R u‖
            ≤ ((u - t) ^ 2 / 2)⁻¹ * ((ε / 4) * (u - t) ^ 2) := by gcongr
          _ = ε / 2 := by
              have hsq_ne : (u - t) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hut)
              field_simp [hsq_ne]
              ring
      rw [abs_of_nonneg (by positivity)]
      linarith
  have hexp := span_tangentConeAt_eq_of_expansion (γ := γ) (φ := φ) hw hφ_zero
    (by dsimp [φ]; fun_prop) hφ_tendsto hR_tendsto
  rcases hexp.2 with ⟨U, hU, hspan⟩
  exact ⟨hℓ, hmem, U, hU,
    hspan.trans (eq_span_singleton_of_mem_of_finrank_eq_one hℓ hdir hw).symm⟩

/-! ### Unified epicycloid and hypocycloid parameterization -/

/-- Horizontal coordinate
$x(t) = \frac{\alpha \cos(\beta t) + \beta \cos(\alpha t)}{\alpha + \beta}$
of the planar trochoid curve unifying epicycloids and hypocycloids. -/
noncomputable def trochoidX (α β t : ℝ) : ℝ :=
  (α * Real.cos (β * t) + β * Real.cos (α * t)) / (α + β)

/-- Unfolded equation for `trochoidX`. -/
theorem trochoidX_def (α β t : ℝ) :
    trochoidX α β t = (α * Real.cos (β * t) + β * Real.cos (α * t)) / (α + β) := by
  rfl

/-- Vertical coordinate $y(t) = \frac{\alpha \sin(\beta t) + \beta \sin(\alpha t)}{\alpha + \beta}$
of the planar trochoid curve unifying epicycloids and hypocycloids. -/
noncomputable def trochoidY (α β t : ℝ) : ℝ :=
  (α * Real.sin (β * t) + β * Real.sin (α * t)) / (α + β)

/-- Unfolded equation for `trochoidY`. -/
theorem trochoidY_def (α β t : ℝ) :
    trochoidY α β t = (α * Real.sin (β * t) + β * Real.sin (α * t)) / (α + β) := by
  rfl

/-- Parameterized planar curve $\gamma_{\alpha, \beta}(t) = (x(t), y(t)) \in \mathbb{C}$ unifying
epicycloids ($\alpha, \beta > 0$) and hypocycloids ($\alpha > 0, \beta < 0$). -/
noncomputable def trochoidCurve (α β t : ℝ) : ℂ :=
  ⟨trochoidX α β t, trochoidY α β t⟩

/-- Unfolded equation for `trochoidCurve`. -/
theorem trochoidCurve_def (α β t : ℝ) :
    trochoidCurve α β t = ⟨trochoidX α β t, trochoidY α β t⟩ := by
  rfl

/-- Real part of `trochoidCurve`. -/
@[simp]
theorem trochoidCurve_re (α β t : ℝ) : (trochoidCurve α β t).re = trochoidX α β t := by
  rfl

/-- Imaginary part of `trochoidCurve`. -/
@[simp]
theorem trochoidCurve_im (α β t : ℝ) : (trochoidCurve α β t).im = trochoidY α β t := by
  rfl

/-- Complex-exponential form
$\gamma_{\alpha, \beta}(t) = \frac{\alpha e^{i \beta t} + \beta e^{i \alpha t}}{\alpha + \beta}$
of `trochoidCurve`. -/
theorem trochoidCurve_eq_exp (α β t : ℝ) :
    trochoidCurve α β t =
      ((α : ℂ) * Complex.exp ((β * t : ℝ) * Complex.I) +
        (β : ℂ) * Complex.exp ((α * t : ℝ) * Complex.I)) /
        ((α : ℂ) + (β : ℂ)) := by
  apply Complex.ext
  · rw [← Complex.ofReal_add, Complex.div_ofReal_re]
    simp only [trochoidCurve_re, trochoidX, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  · rw [← Complex.ofReal_add, Complex.div_ofReal_im]
    simp only [trochoidCurve_im, trochoidY, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

/-- Swapping $\alpha$ and $\beta$ leaves the curve $\gamma_{\alpha, \beta}$ point-for-point
identical. -/
theorem trochoidCurve_comm (α β t : ℝ) :
    trochoidCurve α β t = trochoidCurve β α t := by
  rw [trochoidCurve_eq_exp, trochoidCurve_eq_exp]
  ring

/-- Radius $\frac{\alpha - \beta}{\alpha + \beta}$ of the fixed inner circle in the rolling-circle
construction of an epicycloid ($0 < \beta \le \alpha$). -/
noncomputable def epicycloidFixedRadius (α β : ℝ) : ℝ :=
  (α - β) / (α + β)

/-- Radius $\frac{\beta}{\alpha + \beta}$ of the outer rolling circle in the rolling-circle
construction of an epicycloid ($0 < \beta \le \alpha$). -/
noncomputable def epicycloidRollingRadius (α β : ℝ) : ℝ :=
  β / (α + β)

/-- Rolling-circle decomposition of `trochoidCurve` for epicycloid parameters
$0 < \beta \le \alpha$: the fixed-circle radius $R \ge 0$ and rolling-circle radius $r > 0$ satisfy
$R + 2 r = 1$, and $\gamma_{\alpha, \beta}(t) = (R + r) e^{i \beta t} + r e^{i \alpha t}$. -/
theorem trochoidCurve_eq_epicycloid_rolling {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (t : ℝ) :
    0 ≤ epicycloidFixedRadius α β ∧
      0 < epicycloidRollingRadius α β ∧
      epicycloidFixedRadius α β + 2 * epicycloidRollingRadius α β = 1 ∧
      trochoidCurve α β t =
        ((epicycloidFixedRadius α β + epicycloidRollingRadius α β : ℝ) : ℂ) *
          Complex.exp ((β * t : ℝ) * Complex.I) +
        (epicycloidRollingRadius α β : ℂ) * Complex.exp ((α * t : ℝ) * Complex.I) := by
  have hsum : 0 < α + β := by linarith
  refine ⟨div_nonneg (by linarith) hsum.le, div_pos hβ hsum, ?_, ?_⟩
  · dsimp [epicycloidFixedRadius, epicycloidRollingRadius]
    field_simp [hsum.ne']
    ring
  · have hsumC : ((α : ℂ) + (β : ℂ)) ≠ 0 := by exact_mod_cast hsum.ne'
    rw [trochoidCurve_eq_exp]
    dsimp [epicycloidFixedRadius, epicycloidRollingRadius]
    push_cast
    field_simp [hsumC]
    ring

/-- Radius $\frac{\alpha - \beta}{|\alpha + \beta|}$ of the fixed outer circle in the
rolling-circle construction of a hypocycloid ($\alpha > 0, \beta < 0, \alpha + \beta \ne 0$). -/
noncomputable def hypocycloidFixedRadius (α β : ℝ) : ℝ :=
  (α - β) / |α + β|

/-- Radius $\frac{|\beta|}{|\alpha + \beta|}$ of the inner rolling circle in the rolling-circle
construction of a hypocycloid ($\alpha > 0, \beta < 0, \alpha + \beta \ne 0$). -/
noncomputable def hypocycloidRollingRadius (α β : ℝ) : ℝ :=
  |β| / |α + β|

/-- Positivity and strict containment ($0 < r < R$) of the rolling and fixed circle radii for any
hypocycloid with $\alpha > 0$, $\beta < 0$, and $\alpha + \beta \ne 0$. -/
theorem hypocycloidRadii_pos_and_lt {α β : ℝ} (hα : 0 < α) (hβ : β < 0) (hαβ : α + β ≠ 0) :
    0 < hypocycloidRollingRadius α β ∧
      hypocycloidRollingRadius α β < hypocycloidFixedRadius α β := by
  have habs : 0 < |α + β| := abs_pos.mpr hαβ
  refine ⟨div_pos (abs_pos.mpr hβ.ne) habs, ?_⟩
  dsimp [hypocycloidRollingRadius, hypocycloidFixedRadius]
  rw [abs_of_neg hβ, div_lt_div_iff_of_pos_right habs]
  linarith

/-- Rolling-circle decomposition of a hypocycloid when $\alpha > 0$, $\beta < 0$, and
$\alpha + \beta > 0$: the center of the rolling circle orbits at radius $R - r$ and the tracked
boundary point has offset $-r e^{i \alpha t} = r e^{i (\alpha t + \pi)}$. -/
theorem trochoidCurve_eq_hypocycloid_pos_sum {α β : ℝ} (hβ : β < 0) (hsum : 0 < α + β) (t : ℝ) :
    trochoidCurve α β t =
      ((hypocycloidFixedRadius α β - hypocycloidRollingRadius α β : ℝ) : ℂ) *
        Complex.exp ((β * t : ℝ) * Complex.I) -
      (hypocycloidRollingRadius α β : ℂ) * Complex.exp ((α * t : ℝ) * Complex.I) := by
  have hsumC : ((α : ℂ) + (β : ℂ)) ≠ 0 := by exact_mod_cast hsum.ne'
  rw [trochoidCurve_eq_exp]
  dsimp [hypocycloidFixedRadius, hypocycloidRollingRadius]
  rw [abs_of_pos hsum, abs_of_neg hβ]
  push_cast
  field_simp [hsumC]
  ring

/-- Rolling-circle decomposition of a hypocycloid when $\alpha > 0$, $\beta < 0$, and
$\alpha + \beta < 0$: the center of the rolling circle orbits at radius $R - r$ (with opposite
phase) and the tracked boundary point has offset $r e^{i \alpha t}$. -/
theorem trochoidCurve_eq_hypocycloid_neg_sum {α β : ℝ} (hβ : β < 0) (hsum : α + β < 0) (t : ℝ) :
    trochoidCurve α β t =
      -((hypocycloidFixedRadius α β - hypocycloidRollingRadius α β : ℝ) : ℂ) *
        Complex.exp ((β * t : ℝ) * Complex.I) +
      (hypocycloidRollingRadius α β : ℂ) * Complex.exp ((α * t : ℝ) * Complex.I) := by
  have hsumC : ((α : ℂ) + (β : ℂ)) ≠ 0 := by exact_mod_cast hsum.ne
  rw [trochoidCurve_eq_exp]
  dsimp [hypocycloidFixedRadius, hypocycloidRollingRadius]
  rw [abs_of_neg hsum, abs_of_neg hβ]
  push_cast
  field_simp [hsumC]
  ring

/-- The epicycloid curve $\gamma_{1, a}$ with $a - 1$ petals ($a \ge 2$), constructed from a circle
of radius $\frac{1}{a + 1}$ rolling outside a fixed circle of radius $\frac{a - 1}{a + 1}$. -/
noncomputable def epicycloidCurve (a : ℤ) (t : ℝ) : ℂ :=
  trochoidCurve 1 (a : ℝ) t

/-- Unfolded equation for `epicycloidCurve`. -/
theorem epicycloidCurve_def (a : ℤ) (t : ℝ) :
    epicycloidCurve a t = trochoidCurve 1 (a : ℝ) t := by
  rfl

/-- Rolling-circle radii $\frac{a - 1}{a + 1}$ and $\frac{1}{a + 1}$ of `epicycloidCurve a` for
$a \ge 2$. -/
theorem epicycloidCurve_radii {a : ℤ} (ha : 2 ≤ a) (t : ℝ) :
    epicycloidFixedRadius (a : ℝ) 1 = ((a : ℝ) - 1) / ((a : ℝ) + 1) ∧
      epicycloidRollingRadius (a : ℝ) 1 = 1 / ((a : ℝ) + 1) ∧
      epicycloidCurve a t =
        ((((a : ℝ) / ((a : ℝ) + 1) : ℝ) : ℂ) * Complex.exp (t * Complex.I) +
          (((1 / ((a : ℝ) + 1) : ℝ) : ℂ) * Complex.exp (((a : ℝ) * t : ℝ) * Complex.I))) := by
  refine ⟨rfl, rfl, ?_⟩
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  rcases trochoidCurve_eq_epicycloid_rolling zero_lt_one haR t with ⟨_, _, _, hcurve⟩
  rw [epicycloidCurve, trochoidCurve_comm, hcurve]
  have hsum : (a : ℝ) + 1 ≠ 0 := by linarith
  have hadd : epicycloidFixedRadius (a : ℝ) 1 + epicycloidRollingRadius (a : ℝ) 1 =
      (a : ℝ) / ((a : ℝ) + 1) := by
    dsimp [epicycloidFixedRadius, epicycloidRollingRadius]
    field_simp [hsum]
    ring
  rw [hadd]
  simp [epicycloidRollingRadius]

/-! ### Derivatives of `trochoidCurve` and envelope of a planet dance -/

private lemma hasDerivAt_cexp_mul_I (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (((k * s : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) * ((k : ℂ) * Complex.I)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k t := by simpa using (hasDerivAt_id t).const_mul k
  exact (hlin.ofReal_comp.mul_const Complex.I).cexp

private noncomputable def trochoidDeriv1 (a b t : ℝ) : ℂ :=
  (((a * b / (a + b) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((b * t : ℝ) : ℂ) * Complex.I))

private lemma hasDerivAt_trochoidCurve (a b t : ℝ) :
    HasDerivAt (trochoidCurve a b) (trochoidDeriv1 a b t) t := by
  have hfun : trochoidCurve a b = fun s : ℝ ↦
      ((a : ℂ) * Complex.exp (((b * s : ℝ) : ℂ) * Complex.I) +
        (b : ℂ) * Complex.exp (((a * s : ℝ) : ℂ) * Complex.I)) /
        ((a : ℂ) + (b : ℂ)) :=
    funext fun s ↦ trochoidCurve_eq_exp a b s
  rw [hfun]
  have hd := (((hasDerivAt_cexp_mul_I b t).const_mul (a : ℂ)).add
    ((hasDerivAt_cexp_mul_I a t).const_mul (b : ℂ))).div_const ((a : ℂ) + (b : ℂ))
  convert hd using 1
  dsimp [trochoidDeriv1]
  rw [← Complex.ofReal_add]
  by_cases hab : a + b = 0
  · simp [hab]
  · have habC : ((a + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hab
    push_cast
    field_simp [habC]
    ring

private lemma differentiable_trochoidCurve (a b : ℝ) :
    Differentiable ℝ (trochoidCurve a b) :=
  fun t ↦ (hasDerivAt_trochoidCurve a b t).differentiableAt

private lemma hasDerivAt_deriv_trochoidCurve (a b t : ℝ) :
    HasDerivAt (deriv (trochoidCurve a b))
      (-(((a * b / (a + b) : ℝ) : ℂ) *
        ((a : ℂ) * Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) +
          (b : ℂ) * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)))) t := by
  have hderiv_eq : deriv (trochoidCurve a b) = fun s : ℝ ↦
      (((a * b / (a + b) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((a * s : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((b * s : ℝ) : ℂ) * Complex.I)) :=
    funext fun s ↦ (hasDerivAt_trochoidCurve a b s).deriv
  rw [hderiv_eq]
  have hd := ((hasDerivAt_cexp_mul_I a t).add (hasDerivAt_cexp_mul_I b t)).const_mul
    (((a * b / (a + b) : ℝ) : ℂ) * Complex.I)
  refine hd.congr_deriv ?_
  calc (((a * b / (a + b) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * ((a : ℂ) * Complex.I) +
          Complex.exp (((b * t : ℝ) : ℂ) * Complex.I) * ((b : ℂ) * Complex.I))
      = (((a * b / (a + b) : ℝ) : ℂ) * (Complex.I * Complex.I)) *
        ((a : ℂ) * Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) +
          (b : ℂ) * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I)) := by ring
    _ = -(((a * b / (a + b) : ℝ) : ℂ) *
        ((a : ℂ) * Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) +
          (b : ℂ) * Complex.exp (((b * t : ℝ) : ℂ) * Complex.I))) := by
        rw [Complex.I_mul_I]
        ring

/-- For any two distinct points $c_1, c_2$ on the unit circle, the vector $i (c_1 + c_2)$ is a
real scalar multiple of the chord vector $c_2 - c_1$. -/
private lemma I_mul_add_mem_direction_chord {c₁ c₂ : Circle} (hne : c₁ ≠ c₂) :
    Complex.I * ((c₁ : ℂ) + (c₂ : ℂ)) ∈
      (line[ℝ, (c₁ : ℂ), (c₂ : ℂ)]).direction := by
  set z₁ : ℂ := (c₁ : ℂ)
  set z₂ : ℂ := (c₂ : ℂ)
  have hz₁₂ : z₁ ≠ z₂ := Subtype.coe_ne_coe.mpr hne
  have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz₁₂.symm
  have hz₁_ne : z₁ ≠ 0 := Circle.coe_ne_zero c₁
  have hz₂_ne : z₂ ≠ 0 := Circle.coe_ne_zero c₂
  let q : ℂ := Complex.I * (z₁ + z₂) / (z₂ - z₁)
  have hq_mul : q * (z₂ - z₁) = Complex.I * (z₁ + z₂) := div_mul_cancel₀ _ hsub_ne
  have hconj₁ : starRingEnd ℂ z₁ = z₁⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hconj₂ : starRingEnd ℂ z₂ = z₂⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hconj_q : starRingEnd ℂ q = q := by
    have h1 := congrArg (starRingEnd ℂ) hq_mul
    rw [map_mul, map_sub, map_mul, Complex.conj_I, map_add, hconj₁, hconj₂] at h1
    refine mul_right_cancel₀ hsub_ne ?_
    calc starRingEnd ℂ q * (z₂ - z₁)
        = -(starRingEnd ℂ q * (z₂⁻¹ - z₁⁻¹) * (z₁ * z₂)) := by
            field_simp [hz₁_ne, hz₂_ne]; ring
      _ = -((-Complex.I * (z₁⁻¹ + z₂⁻¹)) * (z₁ * z₂)) := by rw [h1]
      _ = Complex.I * (z₁ + z₂) := by field_simp [hz₁_ne, hz₂_ne]; ring
      _ = q * (z₂ - z₁) := hq_mul.symm
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton]
  refine ⟨q.re, ?_⟩
  rw [vsub_eq_sub, Complex.real_smul, Complex.conj_eq_iff_re.mp hconj_q]
  exact hq_mul

/-- **Envelope of a planet dance**: for any nonzero integers $\alpha, \beta$ with
$\alpha + \beta \ne 0$, the trochoid curve $\gamma_{\alpha, \beta}$ (epicycloid when $\alpha$ and
$\beta$ share sign, hypocycloid when they have opposite signs) is an envelope for the family of
chord lines of $\mathcal{P}(\alpha, \beta)$. -/
theorem planetDance_trochoidCurve_isEnvelope {α β : ℤ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : α + β ≠ 0) :
    IsEnvelope (trochoidCurve (α : ℝ) (β : ℝ)) (chordLines (planetDance α β)) := by
  intro ℓ hℓ
  rcases mem_chordLines_iff.mp hℓ with ⟨c, hc, hne, rfl⟩
  rcases mem_planetDance_iff.mp hc with ⟨s, _, rfl⟩
  set c₁ : Circle := circleTurn ((α : ℝ) * s)
  set c₂ : Circle := circleTurn ((β : ℝ) * s)
  set z₁ : ℂ := (c₁ : ℂ)
  set z₂ : ℂ := (c₂ : ℂ)
  let θ : ℝ := 2 * Real.pi * s
  refine ⟨θ, ?_⟩
  have hz₁ : z₁ = Complex.exp ((((α : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [z₁, c₁, θ]; rw [coe_circleTurn]; congr 1; push_cast; ring
  have hz₂ : z₂ = Complex.exp ((((β : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [z₂, c₂, θ]; rw [coe_circleTurn]; congr 1; push_cast; ring
  have hz₁₂ : z₁ ≠ z₂ := Subtype.coe_ne_coe.mpr hne
  have hα_ne_β : α ≠ β := fun h ↦ hne (by subst h; rfl)
  have hαR : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα
  have hβR : (β : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hβ
  have hαβR : (α : ℝ) + (β : ℝ) ≠ 0 := by exact_mod_cast hαβ
  have hαβC : (α : ℂ) + (β : ℂ) ≠ 0 := by exact_mod_cast hαβ
  have hline : IsPlanarLine line[ℝ, z₁, z₂] := isPlanarLine_affineSpan_pair hz₁₂
  have hpt : trochoidCurve (α : ℝ) (β : ℝ) θ ∈ line[ℝ, z₁, z₂] := by
    have hmap : AffineMap.lineMap z₁ z₂ ((α : ℝ) / ((α : ℝ) + (β : ℝ))) =
        trochoidCurve (α : ℝ) (β : ℝ) θ := by
      rw [AffineMap.lineMap_apply_module, trochoidCurve_eq_exp, ← hz₁, ← hz₂]
      simp only [Complex.real_smul]
      push_cast
      field_simp [hαβC]
      ring
    rw [← hmap]
    exact AffineMap.lineMap_mem_affineSpan_pair _ z₁ z₂
  have hv_deriv : HasDerivAt (trochoidCurve (α : ℝ) (β : ℝ))
      (trochoidDeriv1 (α : ℝ) (β : ℝ) θ) θ :=
    hasDerivAt_trochoidCurve (α : ℝ) (β : ℝ) θ
  have hv_eq : trochoidDeriv1 (α : ℝ) (β : ℝ) θ =
      ((((α : ℝ) * (β : ℝ) / ((α : ℝ) + (β : ℝ)) : ℝ) : ℂ)) *
        (Complex.I * (z₁ + z₂)) := by
    dsimp [trochoidDeriv1]; rw [← hz₁, ← hz₂]; ring
  by_cases hsum_z : z₁ + z₂ = 0
  · have hz₂_neg : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hsum_z
    have hv0 : HasDerivAt (trochoidCurve (α : ℝ) (β : ℝ)) 0 θ := by
      convert hv_deriv using 1
      rw [hv_eq, hsum_z, mul_zero, mul_zero]
    let k : ℝ := (α : ℝ) * (β : ℝ) * ((α : ℝ) - (β : ℝ)) / ((α : ℝ) + (β : ℝ))
    let w : ℂ := -((k : ℂ) * z₁)
    have hw_deriv : HasDerivAt (deriv (trochoidCurve (α : ℝ) (β : ℝ))) w θ := by
      refine (hasDerivAt_deriv_trochoidCurve (α : ℝ) (β : ℝ) θ).congr_deriv ?_
      dsimp [w, k]
      rw [← hz₁, ← hz₂, hz₂_neg]
      push_cast
      field_simp [hαβC]
      ring
    have hk_ne : k ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero hαR hβR)
        (sub_ne_zero.mpr (Int.cast_injective.ne hα_ne_β))) hαβR
    have hw_ne : w ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk_ne) (Circle.coe_ne_zero c₁))
    have hw_dir : w ∈ (line[ℝ, z₁, z₂]).direction := by
      rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton]
      refine ⟨k / 2, ?_⟩
      simp only [w, hz₂_neg, vsub_eq_sub, Complex.real_smul]
      push_cast
      ring
    exact isTangentLineAt_of_hasDerivAt_zero_second_order hv0
      (differentiable_trochoidCurve (α : ℝ) (β : ℝ)) hw_deriv hw_ne hline hpt hw_dir
  · have hcoeff_ne : ((α : ℝ) * (β : ℝ) / ((α : ℝ) + (β : ℝ))) ≠ 0 :=
      div_ne_zero (mul_ne_zero hαR hβR) hαβR
    have hv_ne : trochoidDeriv1 (α : ℝ) (β : ℝ) θ ≠ 0 := by
      rw [hv_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcoeff_ne)
        (mul_ne_zero Complex.I_ne_zero hsum_z)
    have hv_dir : trochoidDeriv1 (α : ℝ) (β : ℝ) θ ∈ (line[ℝ, z₁, z₂]).direction := by
      have hsmul := (line[ℝ, z₁, z₂]).direction.smul_mem
        ((α : ℝ) * (β : ℝ) / ((α : ℝ) + (β : ℝ))) (I_mul_add_mem_direction_chord hne)
      rwa [Complex.real_smul, ← hv_eq] at hsmul
    exact isTangentLineAt_of_hasDerivAt hv_deriv hv_ne hline hpt hv_dir

/-- For integer frequencies $\alpha, \beta \in \mathbb{Z}$, the curve $\gamma_{\alpha, \beta}$
is periodic with period $2\pi$. -/
theorem trochoidCurve_periodic_two_pi (α β : ℤ) :
    Function.Periodic (trochoidCurve (α : ℝ) (β : ℝ)) (2 * Real.pi) := fun t ↦ by
  have hcast : ∀ k : ℤ, Complex.exp (((k : ℝ) * (t + 2 * Real.pi) : ℝ) * Complex.I) =
      Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) := fun k ↦ by
    have hturn := congrArg (fun z : Circle ↦ (z : ℂ))
      (circleTurn_add_intCast ((k : ℝ) * t / (2 * Real.pi)) k)
    rw [coe_circleTurn, coe_circleTurn] at hturn
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have heq₁ : 2 * (Real.pi : ℂ) * (((k : ℝ) * t / (2 * Real.pi) + (k : ℝ) : ℝ) : ℂ) *
        Complex.I = (((k : ℝ) * (t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      congr 1
      exact_mod_cast (by field_simp [hpi] :
        2 * Real.pi * ((k : ℝ) * t / (2 * Real.pi) + (k : ℝ)) = (k : ℝ) * (t + 2 * Real.pi))
    have heq₂ : 2 * (Real.pi : ℂ) * (((k : ℝ) * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      congr 1
      exact_mod_cast (by field_simp [hpi] :
        2 * Real.pi * ((k : ℝ) * t / (2 * Real.pi)) = (k : ℝ) * t)
    rwa [heq₁, heq₂] at hturn
  rw [trochoidCurve_eq_exp, trochoidCurve_eq_exp, hcast α, hcast β]

/-- Every positive planet dance $\mathcal{P}(\alpha, \beta)$ automatically satisfies the
non-degeneracy conditions $\alpha \ne 0$, $\beta \ne 0$, and $\alpha + \beta \ne 0$, so its
epicycloid $\gamma_{\alpha, \beta}$ is unconditionally an envelope of its chord lines. -/
theorem IsPositivePlanetDance.trochoidCurve_isEnvelope {α β : ℤ}
    (hpos : IsPositivePlanetDance α β) :
    IsEnvelope (trochoidCurve (α : ℝ) (β : ℝ)) (chordLines (planetDance α β)) := by
  rw [isPositivePlanetDance_def] at hpos
  rcases hpos with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · exact planetDance_trochoidCurve_isEnvelope (by omega) (by omega) (by omega)
  · exact planetDance_trochoidCurve_isEnvelope (by omega) (by omega) (by omega)

/-- For every negative planet dance $\mathcal{P}(\alpha, \beta)$ with $\alpha + \beta \ne 0$, its
hypocycloid $\gamma_{\alpha, \beta}$ is an envelope of its chord lines. -/
theorem IsNegativePlanetDance.trochoidCurve_isEnvelope {α β : ℤ}
    (hneg : IsNegativePlanetDance α β) (hαβ : α + β ≠ 0) :
    IsEnvelope (trochoidCurve (α : ℝ) (β : ℝ)) (chordLines (planetDance α β)) := by
  rw [isNegativePlanetDance_def] at hneg
  rcases hneg with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · exact planetDance_trochoidCurve_isEnvelope (by omega) (by omega) hαβ
  · exact planetDance_trochoidCurve_isEnvelope (by omega) (by omega) hαβ

/-- Sharpness of the hypothesis $\beta \ne 0$: for $\alpha = 1$ and $\beta = 0$, the curve
$\gamma_{1, 0}$ is the constant point $1 \in \mathbb{C}$, so it is not an envelope of the
nonempty chord-line family of $\mathcal{P}(1, 0)$. -/
theorem not_isEnvelope_trochoidCurve_one_zero :
    ¬ IsEnvelope (trochoidCurve 1 0) (chordLines (planetDance 1 0)) := by
  intro henv
  rcases nonempty_chordLines_planetDance (by decide : (1 : ℤ) ≠ 0) with ⟨ℓ, hℓ⟩
  rcases henv ℓ hℓ with ⟨t, ht⟩
  have hconst : trochoidCurve 1 0 = fun _ : ℝ ↦ (1 : ℂ) := by
    ext s
    rw [trochoidCurve_eq_exp]
    simp
  rw [hconst] at ht
  exact not_isTangentLineAt_const ℓ 1 t ht

/-- Sharpness of the hypothesis $\alpha + \beta \ne 0$: for $\alpha = 1$ and $\beta = -1$, the
curve $\gamma_{1, -1}$ collapses to the constant origin $0 \in \mathbb{C}$, so it is not an
envelope of the nonempty chord-line family of $\mathcal{P}(1, -1)$. -/
theorem not_isEnvelope_trochoidCurve_one_neg_one :
    ¬ IsEnvelope (trochoidCurve 1 (-1)) (chordLines (planetDance 1 (-1))) := by
  intro henv
  rcases nonempty_chordLines_planetDance (by decide : (1 : ℤ) ≠ -1) with ⟨ℓ, hℓ⟩
  rcases henv ℓ hℓ with ⟨t, ht⟩
  have hconst : trochoidCurve 1 (-1) = fun _ : ℝ ↦ (0 : ℂ) := by
    ext s
    rw [trochoidCurve_eq_exp]
    norm_num
  rw [hconst] at ht
  exact not_isTangentLineAt_const ℓ 0 t ht

/-! ### Epicycloid and trochoid envelopes of discrete samplings and modular stitch graphs -/

/-- For any positive sampling rate $m > 0$ and nonzero integers $\alpha, \beta$ with
$\alpha + \beta \ne 0$, the trochoid envelope $\gamma_{\alpha, \beta}$ of
$\mathcal{P}(\alpha, \beta)$ is also an envelope for the chord lines of its discrete sampling
$\mathcal{S}_m(\alpha, \beta)$. -/
theorem planetDanceSampling_trochoidCurve_isEnvelope {m : ℕ} (hm : 0 < m) {α β : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    IsEnvelope (trochoidCurve (α : ℝ) (β : ℝ))
      (chordLines (planetDanceSampling m α β)) :=
  (planetDance_trochoidCurve_isEnvelope hα hβ hαβ).mono
    (chordLines_mono (planetDanceSampling_subset_planetDance hm α β))

/-- For every positive modulus $m > 0$ and integer multiplier $a \notin \{0, -1\}$, the trochoid
curve $\gamma_{1, a}$ is an envelope for the chord lines of the modular stitch graph
$\mathcal{M}(m, a)$. -/
theorem modularStitchGraph_trochoid_isEnvelope {m : ℕ} (hm : 0 < m) {a : ℤ} (ha₀ : a ≠ 0)
    (ha₁ : a ≠ -1) :
    IsEnvelope (epicycloidCurve a) (chordLines (modularStitchGraph m a)) := by
  have heq : epicycloidCurve a = trochoidCurve ((1 : ℤ) : ℝ) (a : ℝ) := by
    ext t
    simpa using epicycloidCurve_def a t
  rw [heq, modularStitchGraph_eq_planetDanceSampling hm a]
  exact planetDanceSampling_trochoidCurve_isEnvelope hm one_ne_zero ha₀ (by omega)

/-- For every positive modulus $m > 0$ and integer multiplier $a \ge 2$, the epicycloid with
$a - 1$ petals is an envelope for the chord lines of the modular stitch graph
$\mathcal{M}(m, a)$. -/
theorem modularStitchGraph_epicycloid_isEnvelope {m : ℕ} (hm : 0 < m) {a : ℤ} (ha : 2 ≤ a) :
    IsEnvelope (epicycloidCurve a) (chordLines (modularStitchGraph m a)) :=
  modularStitchGraph_trochoid_isEnvelope hm (by omega) (by omega)

/-- Non-vacuity of modular stitch graph chord lines: whenever $m \ge 2$ and $m \nmid (a - 1)$
(in particular whenever $2 \le a < m$), $\mathcal{M}(m, a)$ determines at least one planar chord
line. -/
theorem nonempty_chordLines_modularStitchGraph {m : ℕ} (hm : 2 ≤ m) {a : ℤ}
    (hdvd : ¬ ((m : ℤ) ∣ a - 1)) :
    (chordLines (modularStitchGraph m a)).Nonempty := by
  have hm_pos : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let c : Circle × Circle :=
    (circleTurn ((1 : ℝ) / m), circleTurn ((a : ℝ) * ((1 : ℝ) / m)))
  have hc_mem : c ∈ modularStitchGraph m a := by
    rw [modularStitchGraph_eq_geometric hm_pos a]
    exact ⟨1, hm, by simp [c]⟩
  have hc_ne : c.1 ≠ c.2 := by
    intro heq
    rcases circleTurn_eq_iff_exists_int.mp heq.symm with ⟨k, hk⟩
    exact hdvd ⟨k, by exact_mod_cast (show (a : ℝ) - 1 = (m : ℝ) * (k : ℝ) by
      field_simp [hmR] at hk; linarith)⟩
  exact ⟨line[ℝ, (c.1 : ℂ), (c.2 : ℂ)], mem_chordLines_iff.mpr ⟨c, hc_mem, hc_ne, rfl⟩⟩

end Papers.arxiv_2511_14828
