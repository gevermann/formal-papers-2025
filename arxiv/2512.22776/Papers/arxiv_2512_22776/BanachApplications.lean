module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Bogatyi, E. A. Reznichenko, A. A.
   Tuzhilin, "Surjective Mappings in the Hyers--Ulam Theorem and the Gromov--Hausdorff
   Distance", arXiv:2512.22776 (v1), https://arxiv.org/abs/2512.22776v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_22776/README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachCardinality
public import PaperLib.Analysis.NormedSpace.IsometryStability
public import PaperLib.Topology.Cardinal.Homogeneous
public import Papers.arxiv_2512_22776.SurjectiveBijections
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Applications of Cover-Preserving Bijections to Banach Spaces

Formalization of Section 6 (*Application to Banach Spaces*) of S. A. Bogatyĭ,
E. A. Reznichenko, and A. A. Tuzhilin, *Surjective Mappings in the Hyers--Ulam Theorem and the
Gromov--Hausdorff Distance* (`arXiv:2512.22776`,
`ghm-10english.tex`, staged `2025-12-28`).

Combining real-TVS cardinality homogeneity
(`TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real`), Banach-space cardinality via
topological density (`NormedSpace.card_lift_eq_of_topologicalDensity_eq`), Section 5 bijection
theorems (`Papers.arxiv_2512_22776.exists_equiv_isDIsometry_near_of_isDeltaSurjective_lift`,
`Papers.arxiv_2512_22776.exists_equiv_subtype_isDIsometry_of_isDeltaSurjectiveOnto_lift`), and
Omladič--Šemrl stability (`NormedSpace.exists_affineIsometryEquiv_norm_sub_le_two_mul`,
`NormedSpace.exists_affineIsometryEquiv_norm_sub_le_of_bounded`), we establish:

1. Cardinality homogeneity of real and complex topological vector spaces (Proposition
   `\ref{prop:tvs}`).
2. Equal topological density and equal cardinality of real Banach spaces linked by a
   $\delta$-surjective $d$-isometry.
3. Existence of a bijective $(d + 2\delta)$-isometry between real Banach spaces admitting a
   $\delta$-surjective $d$-isometry, and the Tabor-type affine-isometric approximation within
   $2d + 2\delta \le 2d + 4\delta$.
4. Subspace versions for maps $\delta$-surjective onto a closed linear subspace $L \subseteq Y$:
   a bijective $(d + 6\delta)$-isometry $X \simeq L$ and a bijective affine isometry
   $U : X \simeqᵃⁱ[ℝ] L$ with $\|f(x) - U(x)\| \le 2d + 9\delta \le 2d + 12\delta$.
5. Characterization of finiteness of the Gromov--Hausdorff distance between real Banach spaces
   by existence of a surjective isometry (`X ≃ᵢ Y`, `X ≃ᵃⁱ[ℝ] Y`, `X ≃ₗᵢ[ℝ] Y`).
6. Infinite-dimensional non-vacuity witnesses on the separable Hilbert space
   `lp (fun _ : ℕ ↦ ℝ) 2` and a closed hyperplane subspace.

## Main declarations

- `Papers.arxiv_2512_22776.isCardinalityHomogeneous_of_continuousSMul_real`,
  `Papers.arxiv_2512_22776.isCardinalityHomogeneous_of_continuousSMul`: cardinality homogeneity of
  topological vector spaces (Proposition `\ref{prop:tvs}`).
- `Papers.arxiv_2512_22776.topologicalDensity_lift_eq_of_isDeltaSurjective_isDIsometry`,
  `Papers.arxiv_2512_22776.topologicalDensity_eq_of_isDeltaSurjective_isDIsometry`,
  `Papers.arxiv_2512_22776.card_lift_eq_of_isDeltaSurjective_isDIsometry`,
  `Papers.arxiv_2512_22776.card_eq_of_isDeltaSurjective_isDIsometry`: equal density and
  cardinality under a $\delta$-surjective $d$-isometry.
- `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_of_banach`,
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_near_of_banach`: bijective
  $(d + 2\delta)$-isometry and pointwise-near $(d + 2\delta + 2\varepsilon)$-isometry between real
  Banach spaces.
- `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_norm_sub_le_two_mul_add`,
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_norm_sub_le_of_banach`: Tabor-type
  affine-isometric approximation bounds $2d + 2\delta$ and $2d + 4\delta$.
- `Papers.arxiv_2512_22776.exists_equiv_submodule_isDIsometry_of_isDeltaSurjectiveOnto`,
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_submodule_norm_sub_le_nine_mul`,
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_submodule_norm_sub_le_of_banach`:
  closed-subspace bijective $(d + 6\delta)$-isometry and Dilworth-type affine-isometric
  approximation bounds $2d + 9\delta$ and $2d + 12\delta$.
- `Papers.arxiv_2512_22776.banach_isometric_tfae`,
  `Papers.arxiv_2512_22776.nonempty_isometryEquiv_iff_eghDist_lt_top`,
  `Papers.arxiv_2512_22776.nonempty_affineIsometryEquiv_iff_eghDist_lt_top`,
  `Papers.arxiv_2512_22776.nonempty_linearIsometryEquiv_iff_eghDist_lt_top`: finite
  Gromov--Hausdorff distance characterization of isometric real Banach spaces.
- `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_l2_witness`,
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_l2_submodule_witness`: non-vacuity
  witnesses on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

In `ghm-10english.tex`, Section 6:

- Proposition `\label{prop:tvs}`:
  `Papers.arxiv_2512_22776.isCardinalityHomogeneous_of_continuousSMul_real`,
  `Papers.arxiv_2512_22776.isCardinalityHomogeneous_of_continuousSMul`
  (recalling `TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real`).
- Proposition `\label{prop:bshp}`:
  `Papers.arxiv_2512_22776.topologicalDensity_lift_eq_of_isDeltaSurjective_isDIsometry`,
  `Papers.arxiv_2512_22776.topologicalDensity_eq_of_isDeltaSurjective_isDIsometry`,
  `Papers.arxiv_2512_22776.card_lift_eq_of_isDeltaSurjective_isDIsometry`,
  `Papers.arxiv_2512_22776.card_eq_of_isDeltaSurjective_isDIsometry`.
- Remark `\label{rk:DilwTabor}`: context connecting Section 3/5 reductions (`prop:bsh`,
  `cor:Tabor`) to Dilworth [D99] and Tabor [T00].
- Proposition `\label{prop:bsh}`:
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_of_banach`,
  `Papers.arxiv_2512_22776.exists_equiv_isDIsometry_near_of_banach`.
- Corollary `\label{cor:Tabor}`:
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_norm_sub_le_two_mul_add`,
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_norm_sub_le_of_banach`.
- Proposition `\label{prop:bshL}`:
  `Papers.arxiv_2512_22776.exists_equiv_submodule_isDIsometry_of_isDeltaSurjectiveOnto`.
- Corollary `\label{cor:bshL}`:
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_submodule_norm_sub_le_nine_mul`,
  `Papers.arxiv_2512_22776.exists_affineIsometryEquiv_submodule_norm_sub_le_of_banach`.
- Remark `\label{rk:SViBT}` (second sentence):
  `Papers.arxiv_2512_22776.banach_isometric_tfae`,
  `Papers.arxiv_2512_22776.nonempty_isometryEquiv_iff_eghDist_lt_top`,
  `Papers.arxiv_2512_22776.nonempty_affineIsometryEquiv_iff_eghDist_lt_top`,
  `Papers.arxiv_2512_22776.nonempty_linearIsometryEquiv_iff_eghDist_lt_top`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22776

open Filter Metric NormedSpace PaperLib Set
open scoped Cardinal ENNReal NNReal lp

section TVSHomogeneity

universe u

/-- Every real topological vector space is cardinality homogeneous
(Proposition `\ref{prop:tvs}`). -/
theorem isCardinalityHomogeneous_of_continuousSMul_real {X : Type u}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X] :
    TopologicalSpace.IsCardinalityHomogeneous X :=
  TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real

/-- Every topological vector space over $\mathbb{R}$ or $\mathbb{C}$ (more generally over any
`[RCLike 𝕜]`) is cardinality homogeneous (Proposition `\ref{prop:tvs}`). -/
theorem isCardinalityHomogeneous_of_continuousSMul (𝕜 : Type*) [RCLike 𝕜] {X : Type u}
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul 𝕜 X] :
    TopologicalSpace.IsCardinalityHomogeneous X := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  have _ : ContinuousSMul ℝ X :=
    ⟨(RCLike.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  exact TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real

end TVSHomogeneity

section DensityAndCardinality

universe u v

private lemma subsingleton_of_isDeltaSurjective_of_subsingleton {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [Subsingleton X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {δ : ℝ} {f : X → Y} (hδ : IsDeltaSurjective δ f) :
    Subsingleton Y := by
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  have hδ_pos : 0 < δ := hδ.pos
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  let u : Y := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv]
  let z : Y := f 0 + (δ + 1) • u
  obtain ⟨x, hx⟩ := hδ.exists_edist_lt z
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hx
  have hdist : dist (f 0) z = δ + 1 := by
    rw [dist_eq_norm]
    have hsub : f 0 - z = -((δ + 1) • u) := by simp only [z]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
  linarith

private lemma topologicalDensity_lift_le_of_isDeltaSurjective_isDIsometry
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    Cardinal.lift.{u} (TopologicalSpace.topologicalDensity Y) ≤
      Cardinal.lift.{v} (TopologicalSpace.topologicalDensity X) := by
  rcases subsingleton_or_nontrivial X with hsubX | hntX
  · have hsubY : Subsingleton Y := subsingleton_of_isDeltaSurjective_of_subsingleton hδ
    rw [TopologicalSpace.topologicalDensity_eq_one_of_subsingleton,
      TopologicalSpace.topologicalDensity_eq_one_of_subsingleton,
      Cardinal.lift_one, Cardinal.lift_one]
  · have hδ_pos : 0 < δ := hδ.pos
    have hd_nonneg : 0 ≤ d := hd.nonneg
    obtain ⟨Z, hZ_dense, hZ_card⟩ := TopologicalSpace.exists_dense_card_eq_topologicalDensity X
    let Φ : ℕ × Z → Y := fun p ↦ ((1 : ℝ) / ((p.1 : ℝ) + 1)) • f p.2.1
    have hΦ_dense : Dense (Set.range Φ) := by
      rw [Metric.dense_iff]
      intro y r hr
      let ε : ℝ := d + δ
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hr hε)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      obtain ⟨x, hx⟩ := hδ.exists_edist_lt (((n : ℝ) + 1) • y)
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hx
      let η : ℝ := δ - dist (f x) (((n : ℝ) + 1) • y)
      have hη : 0 < η := sub_pos.mpr hx
      obtain ⟨z, hz_ball, hzZ⟩ := Metric.dense_iff.mp hZ_dense x η hη
      have hz_dist : dist z x < η := by simpa [Metric.mem_ball] using hz_ball
      have hfz_fx : dist (f z) (f x) ≤ dist z x + d := by
        have h := (abs_le.mp ((isDIsometry_iff_abs_dist_sub_le.mp hd).2 z x)).2
        linarith
      have hfz_lt : dist (f z) (((n : ℝ) + 1) • y) < ε := by
        calc
          dist (f z) (((n : ℝ) + 1) • y)
            ≤ dist (f z) (f x) + dist (f x) (((n : ℝ) + 1) • y) := dist_triangle _ _ _
          _ ≤ (dist z x + d) + dist (f x) (((n : ℝ) + 1) • y) := by gcongr
          _ < (η + d) + dist (f x) (((n : ℝ) + 1) • y) := by gcongr
          _ = ε := by dsimp only [η, ε]; ring
      refine ⟨Φ (n, ⟨z, hzZ⟩), ?_, Set.mem_range_self _⟩
      rw [Metric.mem_ball]
      have hy_eq : ((1 : ℝ) / ((n : ℝ) + 1)) • (((n : ℝ) + 1) • y) = y := by
        rw [smul_smul, one_div_mul_cancel hn1_pos.ne', one_smul]
      have hnorm_scale : ‖(1 : ℝ) / ((n : ℝ) + 1)‖ = 1 / ((n : ℝ) + 1) :=
        Real.norm_of_nonneg (by positivity)
      calc
        dist (Φ (n, ⟨z, hzZ⟩)) y
          = dist (((1 : ℝ) / ((n : ℝ) + 1)) • f z)
              (((1 : ℝ) / ((n : ℝ) + 1)) • (((n : ℝ) + 1) • y)) := by
              dsimp only [Φ]
              rw [hy_eq]
        _ = (1 / ((n : ℝ) + 1)) * dist (f z) (((n : ℝ) + 1) • y) := by
              rw [dist_smul₀, hnorm_scale]
        _ < (1 / ((n : ℝ) + 1)) * ε :=
              mul_lt_mul_of_pos_left hfz_lt (div_pos one_pos hn1_pos)
        _ < (r / ε) * ε := mul_lt_mul_of_pos_right hn hε
        _ = r := div_mul_cancel₀ r hε.ne'
    have hY_le : TopologicalSpace.topologicalDensity Y ≤ #(Set.range Φ) :=
      TopologicalSpace.topologicalDensity_le_card_of_dense hΦ_dense
    have hrange_le : Cardinal.lift.{u} #(Set.range Φ) ≤ Cardinal.lift.{v} #(ℕ × Z) :=
      Cardinal.lift_mk_le_lift_mk_of_surjective Set.rangeFactorization_surjective
    have haleph0_le : ℵ₀ ≤ TopologicalSpace.topologicalDensity X :=
      TopologicalSpace.aleph0_le_topologicalDensity_of_normedSpace
    have hprod_eq : #(ℕ × Z) = TopologicalSpace.topologicalDensity X := by
      calc
        #(ℕ × Z) = Cardinal.lift.{u} #ℕ * #Z := by simp [Cardinal.mk_prod]
        _ = ℵ₀ * TopologicalSpace.topologicalDensity X := by rw [Cardinal.mk_nat, hZ_card]; simp
        _ = TopologicalSpace.topologicalDensity X :=
            Cardinal.mul_eq_right haleph0_le haleph0_le Cardinal.aleph0_ne_zero
    calc
      Cardinal.lift.{u} (TopologicalSpace.topologicalDensity Y)
        ≤ Cardinal.lift.{u} #(Set.range Φ) := Cardinal.lift_le.mpr hY_le
      _ ≤ Cardinal.lift.{v} #(ℕ × Z) := hrange_le
      _ = Cardinal.lift.{v} (TopologicalSpace.topologicalDensity X) := by rw [hprod_eq]

/-- If there exists a $\delta$-surjective $d$-isometry between real normed spaces $X$ and $Y$
(for finite $\delta, d \in \mathbb{R}$), then $X$ and $Y$ have equal lifted topological density. -/
theorem topologicalDensity_lift_eq_of_isDeltaSurjective_isDIsometry
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    Cardinal.lift.{v} (TopologicalSpace.topologicalDensity X) =
      Cardinal.lift.{u} (TopologicalSpace.topologicalDensity Y) := by
  have hXY := topologicalDensity_lift_le_of_isDeltaSurjective_isDIsometry hδ hd
  have hEx :
      ∃ (d' δ' : ℝ) (g : Y → X), IsDeltaSurjective δ' g ∧ IsDIsometry d' g :=
    ((eghDist_lt_top_tfae X Y).out 2 3).mp
      (⟨d, δ, f, hδ, hd⟩ :
        ∃ (d δ : ℝ) (f : X → Y), IsDeltaSurjective δ f ∧ IsDIsometry d f)
  obtain ⟨d', δ', g, hgδ, hgd⟩ := hEx
  have hYX := topologicalDensity_lift_le_of_isDeltaSurjective_isDIsometry hgδ hgd
  exact le_antisymm hYX hXY

/-- Same-universe specialization of
`Papers.arxiv_2512_22776.topologicalDensity_lift_eq_of_isDeltaSurjective_isDIsometry`: real
normed spaces admitting a $\delta$-surjective $d$-isometry have equal topological density. -/
theorem topologicalDensity_eq_of_isDeltaSurjective_isDIsometry
    {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    TopologicalSpace.topologicalDensity X = TopologicalSpace.topologicalDensity Y :=
  Cardinal.lift_inj.mp (topologicalDensity_lift_eq_of_isDeltaSurjective_isDIsometry hδ hd)

/-- If there exists a $\delta$-surjective $d$-isometry between real Banach spaces $X$ and $Y$
(cross-universe version), then $X$ and $Y$ have equal lifted cardinality. -/
theorem card_lift_eq_of_isDeltaSurjective_isDIsometry
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y :=
  card_lift_eq_of_topologicalDensity_eq
    (topologicalDensity_lift_eq_of_isDeltaSurjective_isDIsometry hδ hd)

/-- If there exists a $\delta$-surjective $d$-isometry between real Banach spaces $X$ and $Y$
(same-universe version), then $\#X = \#Y$. -/
theorem card_eq_of_isDeltaSurjective_isDIsometry
    {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    #X = #Y :=
  Cardinal.lift_inj.mp (card_lift_eq_of_isDeltaSurjective_isDIsometry hδ hd)

end DensityAndCardinality

section BanachApproximation

universe u v

/-- If $f : X \to Y$ is a $\delta$-surjective $d$-isometry between real Banach spaces, then
there exists a bijective $(d + 2\delta)$-isometry $f' : X \simeq Y$. -/
theorem exists_equiv_isDIsometry_of_banach
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ Y, IsDIsometry (d + 2 * δ) (f' : X → Y) :=
  exists_equiv_isDIsometry_of_isDeltaSurjective_lift
    TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real
    TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real
    (card_lift_eq_of_isDeltaSurjective_isDIsometry hδ hd) hδ hd

/-- Near-bijection approximation for a $\delta$-surjective $d$-isometry between real Banach
spaces: for every $\varepsilon > 0$, there exists a bijective
$(d + 2\delta + 2\varepsilon)$-isometry $f' : X \simeq Y$ satisfying
$\|f(x) - f'(x)\| \le d + \delta + \varepsilon$ for all $x \in X$. -/
theorem exists_equiv_isDIsometry_near_of_banach
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d δ ε : ℝ} (hε : 0 < ε) {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ Y,
      IsDIsometry (d + 2 * δ + 2 * ε) (f' : X → Y) ∧
      ∀ x : X, ‖f x - f' x‖ ≤ d + δ + ε := by
  obtain ⟨f', hf'_dis, hf'_near⟩ :=
    exists_equiv_isDIsometry_near_of_isDeltaSurjective_lift
      TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real
      TopologicalSpace.isCardinalityHomogeneous_of_continuousSMul_real
      (card_lift_eq_of_isDeltaSurjective_isDIsometry hδ hd) hε hδ hd
  refine ⟨f', hf'_dis, fun x ↦ ?_⟩
  have h1 := hf'_near x
  have hsum : 0 ≤ d + δ + ε := by linarith [hd.nonneg, hδ.pos]
  rwa [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hsum] at h1

/-- Sharp $(2d + 2\delta)$ affine-isometric approximation for any $\delta$-surjective $d$-isometry
between real Banach spaces, obtained via the near-bijection reduction and Omladič--Šemrl
stability. -/
theorem exists_affineIsometryEquiv_norm_sub_le_two_mul_add
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ U : X ≃ᵃⁱ[ℝ] Y, ∀ x : X, ‖f x - U x‖ ≤ 2 * d + 2 * δ := by
  have hd_nonneg : 0 ≤ d := hd.nonneg
  have hδ_pos : 0 < δ := hδ.pos
  obtain ⟨f', hf'_dis, hf'_near⟩ :=
    exists_equiv_isDIsometry_near_of_banach (ε := 1) zero_lt_one hδ hd
  have hf'_abs := (isDIsometry_iff_abs_dist_sub_le.mp hf'_dis).2
  obtain ⟨U₀, hU₀⟩ :=
    exists_affineIsometryEquiv_norm_sub_le_two_mul (by linarith) f'.surjective hf'_abs
  have hbdd : ∃ (U₀ : X ≃ᵃⁱ[ℝ] Y) (C : ℝ), ∀ x : X, ‖f x - U₀ x‖ ≤ C := by
    refine ⟨U₀, (d + δ + 1) + 2 * (d + 2 * δ + 2 * 1), fun x ↦ ?_⟩
    calc
      ‖f x - U₀ x‖ ≤ ‖f x - f' x‖ + ‖f' x - U₀ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (d + δ + 1) + 2 * (d + 2 * δ + 2 * 1) := add_le_add (hf'_near x) (hU₀ x)
  exact exists_affineIsometryEquiv_norm_sub_le_of_bounded hd_nonneg
    (isDIsometry_iff_abs_dist_sub_le.mp hd).2 (isDeltaSurjective_iff.mp hδ) hbdd

/-- **Tabor's theorem via cover-preserving bijections**: if $f : X \to Y$ is a $\delta$-surjective
$d$-isometry between real Banach spaces, then there exists a bijective affine isometry
$U : X \simeqᵃⁱ[ℝ] Y$ such that $\|f(x) - U(x)\| \le 2d + 4\delta$ for all $x \in X$. -/
theorem exists_affineIsometryEquiv_norm_sub_le_of_banach
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjective δ f) (hd : IsDIsometry d f) :
    ∃ U : X ≃ᵃⁱ[ℝ] Y, ∀ x : X, ‖f x - U x‖ ≤ 2 * d + 4 * δ := by
  have hδ_pos : 0 < δ := hδ.pos
  obtain ⟨U, hU⟩ := exists_affineIsometryEquiv_norm_sub_le_two_mul_add hδ hd
  exact ⟨U, fun x ↦ (hU x).trans (by linarith)⟩

/-- If $f : X \to Y$ is a $d$-isometry between real Banach spaces mapping $X$
$\delta$-surjectively onto a closed linear subspace $L \subseteq Y$, then there exists a bijective
$(d + 6\delta)$-isometry $f' : X \simeq L$. -/
theorem exists_equiv_submodule_isDIsometry_of_isDeltaSurjectiveOnto
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {L : Submodule ℝ Y} (hL : IsClosed (L : Set Y))
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjectiveOnto δ f (L : Set Y)) (hd : IsDIsometry d f) :
    ∃ f' : X ≃ L, IsDIsometry (d + 6 * δ) (f' : X → L) := by
  have hL_comp : CompleteSpace L := hL.completeSpace_coe
  obtain ⟨fHat, hfHat_sur, hfHat_dis, -⟩ :=
    exists_isDeltaSurjective_isDIsometry_subtype_of_isDeltaSurjectiveOnto hδ hd
  obtain ⟨f', hf'⟩ := exists_equiv_isDIsometry_of_banach (Y := L) hfHat_sur hfHat_dis
  refine ⟨f', ?_⟩
  have hconst : (d + 2 * δ) + 2 * (2 * δ) = d + 6 * δ := by ring
  rwa [hconst] at hf'

/-- Sharp $(2d + 9\delta)$ closed-subspace affine-isometric approximation for a $d$-isometry
mapping $X$ $\delta$-surjectively onto a closed linear subspace $L \subseteq Y$. -/
theorem exists_affineIsometryEquiv_submodule_norm_sub_le_nine_mul
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {L : Submodule ℝ Y} (hL : IsClosed (L : Set Y))
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjectiveOnto δ f (L : Set Y)) (hd : IsDIsometry d f) :
    ∃ U : X ≃ᵃⁱ[ℝ] L, ∀ x : X, ‖f x - (U x : Y)‖ ≤ 2 * d + 9 * δ := by
  have hL_comp : CompleteSpace L := hL.completeSpace_coe
  have hδ_pos : 0 < δ := hδ.pos
  obtain ⟨fHat, hfHat_sur, hfHat_dis, hfHat_near⟩ :=
    exists_isDeltaSurjective_isDIsometry_subtype_of_isDeltaSurjectiveOnto hδ hd
  obtain ⟨U, hU⟩ := exists_affineIsometryEquiv_norm_sub_le_two_mul_add (Y := L) hfHat_sur hfHat_dis
  refine ⟨U, fun x ↦ ?_⟩
  have h1 : ‖f x - (fHat x : Y)‖ ≤ δ := by
    have hlt := hfHat_near x
    rw [edist_comm, edist_dist, dist_eq_norm, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hlt
    exact hlt.le
  have h2 : ‖(fHat x : Y) - (U x : Y)‖ ≤ 2 * (d + 2 * δ) + 2 * (2 * δ) := by
    simpa [Submodule.coe_sub] using hU x
  calc
    ‖f x - (U x : Y)‖ ≤ ‖f x - (fHat x : Y)‖ + ‖(fHat x : Y) - (U x : Y)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + (2 * (d + 2 * δ) + 2 * (2 * δ)) := add_le_add h1 h2
    _ = 2 * d + 9 * δ := by ring

/-- **Dilworth's theorem via cover-preserving bijections**: if $f : X \to Y$ is a $d$-isometry
between real Banach spaces mapping $X$ $\delta$-surjectively onto a closed linear subspace
$L \subseteq Y$, then there exists a bijective affine isometry $U : X \simeqᵃⁱ[ℝ] L$ such that
$\|f(x) - U(x)\| \le 2d + 12\delta$ for all $x \in X$. -/
theorem exists_affineIsometryEquiv_submodule_norm_sub_le_of_banach
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {L : Submodule ℝ Y} (hL : IsClosed (L : Set Y))
    {d δ : ℝ} {f : X → Y}
    (hδ : IsDeltaSurjectiveOnto δ f (L : Set Y)) (hd : IsDIsometry d f) :
    ∃ U : X ≃ᵃⁱ[ℝ] L, ∀ x : X, ‖f x - (U x : Y)‖ ≤ 2 * d + 12 * δ := by
  have hδ_pos : 0 < δ := hδ.pos
  obtain ⟨U, hU⟩ := exists_affineIsometryEquiv_submodule_norm_sub_le_nine_mul hL hδ hd
  exact ⟨U, fun x ↦ (hU x).trans (by linarith)⟩

/-- Two real Banach spaces have finite Gromov--Hausdorff distance if and only if they are
isometrically equivalent (equivalently, affine-isometrically or linearly-isometrically
equivalent). -/
theorem banach_isometric_tfae (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    [eghDist X Y < ⊤,
      Nonempty (X ≃ᵢ Y),
      Nonempty (X ≃ᵃⁱ[ℝ] Y),
      Nonempty (X ≃ₗᵢ[ℝ] Y)].TFAE := by
  tfae_have 1 → 3 := by
    intro hfin
    obtain ⟨d, δ, f, hδ, hd⟩ := ((eghDist_lt_top_tfae X Y).out 1 2).mp hfin
    obtain ⟨U, -⟩ := exists_affineIsometryEquiv_norm_sub_le_of_banach hδ hd
    exact ⟨U⟩
  tfae_have 3 → 4 := by
    rintro ⟨U⟩
    exact ⟨U.linearIsometryEquiv⟩
  tfae_have 4 → 2 := by
    rintro ⟨L⟩
    exact ⟨L.toIsometryEquiv⟩
  tfae_have 2 → 1 := by
    rintro ⟨e⟩
    have hδ : IsDeltaSurjective 1 (e : X → Y) := by
      rw [isDeltaSurjective_iff, e.surjective.range_eq, Metric.hausdorffEDist_self,
        ENNReal.ofReal_one]
      exact zero_lt_one
    have hd : IsDIsometry 0 (e : X → Y) := by
      rw [isDIsometry_iff_abs_dist_sub_le]
      exact ⟨le_rfl, fun x x' ↦ by simp [e.dist_eq]⟩
    have hfin : eghDist X Y < ⊤ :=
      ((eghDist_lt_top_tfae X Y).out 2 1).mp
        (⟨0, 1, e, hδ, hd⟩ :
          ∃ (d δ : ℝ) (f : X → Y), IsDeltaSurjective δ f ∧ IsDIsometry d f)
    exact hfin
  tfae_finish

/-- Two real Banach spaces are isometrically equivalent if and only if their Gromov--Hausdorff
distance is finite. -/
theorem nonempty_isometryEquiv_iff_eghDist_lt_top (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    Nonempty (X ≃ᵢ Y) ↔ eghDist X Y < ⊤ :=
  (banach_isometric_tfae X Y).out 2 1

/-- Two real Banach spaces are affine-isometrically equivalent if and only if their
Gromov--Hausdorff distance is finite. -/
theorem nonempty_affineIsometryEquiv_iff_eghDist_lt_top (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    Nonempty (X ≃ᵃⁱ[ℝ] Y) ↔ eghDist X Y < ⊤ :=
  (banach_isometric_tfae X Y).out 3 1

/-- Two real Banach spaces are linearly-isometrically equivalent if and only if their
Gromov--Hausdorff distance is finite. -/
theorem nonempty_linearIsometryEquiv_iff_eghDist_lt_top (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    Nonempty (X ≃ₗᵢ[ℝ] Y) ↔ eghDist X Y < ⊤ :=
  (banach_isometric_tfae X Y).out 4 1

end BanachApproximation

section Witnesses

private noncomputable def l2UnitVec (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n (1 : ℝ)

private lemma l2UnitVec_norm (n : ℕ) : ‖l2UnitVec n‖ = 1 := by
  simp [l2UnitVec, lp.norm_single]

private lemma l2UnitVec_linearIndependent : LinearIndependent ℝ l2UnitVec := by
  rw [linearIndependent_iff']
  intro s c hsum n hn
  have h0 : (∑ i ∈ s, c i • l2UnitVec i) n = 0 := by rw [hsum]; rfl
  have hsum_eval : ∀ (t : Finset ℕ),
      (∑ i ∈ t, c i • l2UnitVec i) n = ∑ i ∈ t, c i * (l2UnitVec i n) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ih, Finset.sum_cons]
  rw [hsum_eval] at h0
  have hsingle : ∀ i ∈ s, c i * (l2UnitVec i n) = if i = n then c i else 0 := fun i _ ↦ by
    by_cases hin : i = n
    · subst hin; simp [l2UnitVec]
    · simp [l2UnitVec, hin]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at h0
  simpa [hn] using h0

private noncomputable def l2ZeroKer : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | x 0 = 0}
  add_mem' {a b} ha hb := by
    change (a + b) 0 = 0
    rw [lp.coeFn_add, Pi.add_apply, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    change (c • x) 0 = 0
    rw [lp.coeFn_smul, Pi.smul_apply, hx, smul_zero]

private lemma isClosed_l2ZeroKer : IsClosed (l2ZeroKer : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have hcont : Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hsub : y 0 - x 0 = (y - x) 0 := (lp.coeFn_sub y x ▸ rfl)
    rw [hsub]
    calc
      ‖(y - x) 0‖ ≤ ‖y - x‖ := lp.norm_apply_le_norm (by norm_num) (y - x) 0
      _ = dist y x := (dist_eq_norm y x).symm
      _ < ε := hy
  exact isClosed_eq hcont continuous_const

/-- Infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$: there exists
a non-injective, non-surjective $1$-surjective $(1/2)$-isometry admitting both a bijective
$(5/2)$-isometry and a bijective affine isometry within distance $5$. -/
theorem exists_affineIsometryEquiv_l2_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ FiniteDimensional ℝ E ∧
      ∃ f : E → E,
        ¬ Function.Injective f ∧ ¬ Function.Surjective f ∧
        IsDeltaSurjective 1 f ∧ IsDIsometry (1 / 2) f ∧
        (∃ f' : E ≃ E, IsDIsometry (1 / 2 + 2 * 1) (f' : E → E)) ∧
        (∃ U : E ≃ᵃⁱ[ℝ] E, ∀ x : E, ‖f x - U x‖ ≤ 2 * (1 / 2) + 4 * 1) := by
  classical
  intro E
  let f : E → E := fun x ↦ if x = 0 then 0 else x + (1 / 2 : ℝ) • l2UnitVec 0
  have hne_e0 : (1 / 2 : ℝ) • l2UnitVec 0 ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), l2UnitVec_norm, norm_zero] at hnorm
    norm_num at hnorm
  have hnfin : ¬ FiniteDimensional ℝ E := fun _ ↦
    Module.Finite.not_linearIndependent_of_infinite _ l2UnitVec_linearIndependent
  have hninj : ¬ Function.Injective f := by
    intro hinj
    have hneg_ne : -((1 / 2 : ℝ) • l2UnitVec 0) ≠ 0 := neg_ne_zero.mpr hne_e0
    have heq : f 0 = f (-((1 / 2 : ℝ) • l2UnitVec 0)) := by
      simp [f]
    exact hneg_ne (hinj heq).symm
  have hnsurj : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj ((1 / 2 : ℝ) • l2UnitVec 0)
    dsimp only [f] at hx
    split_ifs at hx with hx0
    · exact hne_e0 hx.symm
    · have : x = 0 := by simpa [add_eq_right] using hx
      exact hx0 this
  have hδ : IsDeltaSurjective 1 f := by
    rw [isDeltaSurjective_iff]
    refine (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (1 / 2)) ?_ ?_).trans_lt ?_
    · intro y _
      exact ⟨y, Set.mem_univ y, by simp⟩
    · intro y _
      by_cases hy : y = (1 / 2 : ℝ) • l2UnitVec 0
      · refine ⟨f 0, Set.mem_range_self 0, ?_⟩
        have hf0 : f 0 = 0 := by simp [f]
        rw [hy, hf0, edist_dist, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by norm_num), l2UnitVec_norm]
        simp
      · refine ⟨f (y - (1 / 2 : ℝ) • l2UnitVec 0), Set.mem_range_self _, ?_⟩
        have hsub_ne : y - (1 / 2 : ℝ) • l2UnitVec 0 ≠ 0 := sub_ne_zero.mpr hy
        have hfx : f (y - (1 / 2 : ℝ) • l2UnitVec 0) = y := by
          dsimp only [f]
          split_ifs with h
          · exact absurd h hsub_ne
          · rw [sub_add_cancel]
        rw [hfx, edist_self]
        simp
    · exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hd : IsDIsometry (1 / 2) f := by
    rw [isDIsometry_iff_abs_dist_sub_le]
    refine ⟨by norm_num, fun x x' ↦ ?_⟩
    have hhalf_norm : ‖(1 / 2 : ℝ) • l2UnitVec 0‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), l2UnitVec_norm, mul_one]
    dsimp only [f]
    split_ifs with hx hx' hx'
    · subst hx; subst hx'; simp
    · subst hx
      rw [dist_zero_left, dist_zero_left]
      exact (abs_norm_sub_norm_le _ x').trans_eq (by rw [add_sub_cancel_left, hhalf_norm])
    · subst hx'
      rw [dist_zero_right, dist_zero_right]
      exact (abs_norm_sub_norm_le _ x).trans_eq (by rw [add_sub_cancel_left, hhalf_norm])
    · have hdist : dist (x + (1 / 2 : ℝ) • l2UnitVec 0) (x' + (1 / 2 : ℝ) • l2UnitVec 0) =
          dist x x' := by
        simp [dist_eq_norm]
      rw [hdist, sub_self, abs_zero]
      norm_num
  exact ⟨hnfin, f, hninj, hnsurj, hδ, hd, exists_equiv_isDIsometry_of_banach hδ hd,
    exists_affineIsometryEquiv_norm_sub_le_of_banach hδ hd⟩

/-- Infinite-dimensional closed-subspace witness on $\ell^2(\mathbb{N}, \mathbb{R})$: there
exists a closed proper infinite-dimensional subspace $L \subset \ell^2(\mathbb{N}, \mathbb{R})$
and a range-escaping $1$-surjective $(1/2)$-isometry onto $L$ satisfying both the
closed-subspace bijection theorem and Dilworth's affine approximation bound. -/
theorem exists_affineIsometryEquiv_l2_submodule_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ L : Submodule ℝ E,
      IsClosed (L : Set E) ∧ L ≠ ⊤ ∧ ¬ FiniteDimensional ℝ L ∧
      ∃ fL : L → E,
        ¬ Set.range fL ⊆ (L : Set E) ∧
        IsDeltaSurjectiveOnto 1 fL (L : Set E) ∧ IsDIsometry (1 / 2) fL ∧
        (∃ f' : L ≃ L, IsDIsometry (1 / 2 + 6 * 1) (f' : L → L)) ∧
        (∃ U : L ≃ᵃⁱ[ℝ] L, ∀ x : L, ‖fL x - (U x : E)‖ ≤ 2 * (1 / 2) + 12 * 1) := by
  classical
  intro E
  let L : Submodule ℝ E := l2ZeroKer
  let fL : L → E := fun x ↦ if x = 0 then (1 / 2 : ℝ) • l2UnitVec 0 else (x : E)
  have hL_closed : IsClosed (L : Set E) := isClosed_l2ZeroKer
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    have hmem : l2UnitVec 0 ∈ L := htop ▸ Submodule.mem_top
    have h0 : l2UnitVec 0 0 = 0 := hmem
    simp [l2UnitVec] at h0
  have hL_nfin : ¬ FiniteDimensional ℝ L := by
    intro _
    let seq : ℕ → L := fun n ↦
      ⟨l2UnitVec (n + 1), by
        change l2UnitVec (n + 1) 0 = 0
        simp [l2UnitVec]⟩
    have hlin : LinearIndependent ℝ seq := by
      refine LinearIndependent.of_comp (L.subtype) ?_
      change LinearIndependent ℝ (fun n ↦ l2UnitVec (n + 1))
      exact l2UnitVec_linearIndependent.comp (fun n ↦ n + 1) Nat.succ_injective
    exact Module.Finite.not_linearIndependent_of_infinite _ hlin
  have hfL_not_sub : ¬ Set.range fL ⊆ (L : Set E) := by
    intro hsub
    have hmem : fL 0 ∈ (L : Set E) := hsub (Set.mem_range_self 0)
    have hf0 : fL 0 = (1 / 2 : ℝ) • l2UnitVec 0 := by simp [fL]
    rw [hf0] at hmem
    have heval : ((1 / 2 : ℝ) • l2UnitVec 0) 0 = 0 := hmem
    simp [l2UnitVec, lp.coeFn_smul] at heval
  have hhalf_norm : ‖(1 / 2 : ℝ) • l2UnitVec 0‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), l2UnitVec_norm, mul_one]
  have hδ : IsDeltaSurjectiveOnto 1 fL (L : Set E) := by
    rw [isDeltaSurjectiveOnto_iff]
    refine (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (1 / 2)) ?_ ?_).trans_lt ?_
    · rintro y ⟨x, rfl⟩
      by_cases hx : x = 0
      · refine ⟨0, L.zero_mem, ?_⟩
        have hf0 : fL x = (1 / 2 : ℝ) • l2UnitVec 0 := by simp [fL, hx]
        rw [hf0, edist_dist, dist_zero_right, hhalf_norm]
      · refine ⟨(x : E), x.2, ?_⟩
        simp [fL, hx]
    · intro y hy
      by_cases hy0 : y = 0
      · refine ⟨fL 0, Set.mem_range_self 0, ?_⟩
        have hf0 : fL 0 = (1 / 2 : ℝ) • l2UnitVec 0 := by simp [fL]
        rw [hy0, hf0, edist_dist, dist_zero_left, hhalf_norm]
      · have hx0 : (⟨y, hy⟩ : L) ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
        refine ⟨fL ⟨y, hy⟩, Set.mem_range_self _, ?_⟩
        simp [fL, hx0]
    · exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hd : IsDIsometry (1 / 2) fL := by
    rw [isDIsometry_iff_abs_dist_sub_le]
    refine ⟨by norm_num, fun x x' ↦ ?_⟩
    dsimp only [fL]
    split_ifs with hx hx' hx'
    · subst hx; subst hx'; simp
    · subst hx
      have hsub := abs_dist_sub_le ((1 / 2 : ℝ) • l2UnitVec 0) (0 : E) (x' : E)
      have hdist_x' : dist (0 : L) x' = dist (0 : E) (x' : E) := Subtype.dist_eq 0 x'
      have hdist0 : dist ((1 / 2 : ℝ) • l2UnitVec 0) 0 = 1 / 2 := by
        rw [dist_zero_right, hhalf_norm]
      rw [hdist_x']
      exact hsub.trans_eq hdist0
    · subst hx'
      have hsub := abs_dist_sub_le (0 : E) ((1 / 2 : ℝ) • l2UnitVec 0) (x : E)
      have hdist_x : dist x (0 : L) = dist (x : E) (0 : E) := Subtype.dist_eq x 0
      have hdist0 : dist (0 : E) ((1 / 2 : ℝ) • l2UnitVec 0) = 1 / 2 := by
        rw [dist_zero_left, hhalf_norm]
      rw [hdist_x, abs_sub_comm, dist_comm (x : E) 0, dist_comm (x : E) ((1 / 2 : ℝ) • l2UnitVec 0)]
      exact hsub.trans_eq hdist0
    · rw [Subtype.dist_eq, sub_self, abs_zero]
      norm_num
  exact ⟨L, hL_closed, hL_ne_top, hL_nfin, fL, hfL_not_sub, hδ, hd,
    exists_equiv_submodule_isDIsometry_of_isDeltaSurjectiveOnto hL_closed hδ hd,
    exists_affineIsometryEquiv_submodule_norm_sub_le_of_banach hL_closed hδ hd⟩

end Witnesses

end Papers.arxiv_2512_22776
