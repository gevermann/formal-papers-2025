module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Hayashi, Shigeru Yamagami,
   "Möbius transformation and the integral representation of endofunctions", arXiv:2504.07617v2,
   https://arxiv.org/abs/2504.07617v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2504_07617.BoundaryPositivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Operator Monotonicity Outside Boundary Support

This module formalizes under standard Lean axioms the forward operator-monotonicity property from
Section 1 of the paper: if $\varphi$ is holomorphic on $\mathbb{C}_+$ with $\mathrm{Im}\,\varphi
\ge 0$ and $I \subseteq \mathbb{R}$ is an open interval disjoint from its boundary support
$[\varphi]$, then the restriction $x \mapsto \mathrm{Re}\,\varphi_I(x)$ of `canonicalExtension φ` to
$I$ is operator monotone in every unital $C^*$-algebra (and in particular on Hermitian matrices).

## Main declarations

* `Papers.«arxiv-2504.07617».canonicalExtension_eq_nevanlinnaIntegral_of_notMem`: for $x \in
  \mathbb{R} \setminus [\varphi]$, `canonicalExtension φ x` equals $(\mathrm{Re}\,\varphi(i)) +
  \int_{\overline{\mathbb{R}}} \phi_s(x)\,\lambda(ds)$, where $\lambda =
  \mathrm{representingMeasure}\,\varphi$.
* `Papers.«arxiv-2504.07617».cfc_re_canonicalExtension_mono`: operator monotonicity of
  `fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re` on any open interval $I \subseteq \mathbb{R}
  \setminus [\varphi]$ in every unital $C^*$-algebra $A$ (`a ≤ b` with selfadjoint $a, b$ and
  $\sigma(a), \sigma(b) \subseteq I$ implies `cfc f a ≤ cfc f b`).
* `Papers.«arxiv-2504.07617».cfc_re_canonicalExtension_mono_matrix`: explicit specialization to
  Hermitian complex matrices $A \le B$ in the positive-semidefinite (Loewner) order.

## Source correspondence

* Section 1 (lines 376–378): operator monotonicity of $\varphi_I$ on an open interval $I \subseteq
  \mathbb{R} \setminus [\varphi]$ deduced from the Herglotz–Nevanlinna integral representation.
  (The converse direction—Löwner's characterization—is cited as background in the source and is not
  formalized here.)
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate CStarAlgebra MatrixOrder NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

private lemma atomicKernel_re_ofReal_eq (r x : ℝ) (hrx : r ≠ x) :
    (atomicKernel (r : OnePoint ℝ) (x : ℂ)).re = -r + (1 + r ^ 2) * (r - x)⁻¹ := by
  rw [atomicKernel_coe]
  have hnum : (1 + (r : ℂ) * (x : ℂ)) / ((r : ℂ) - (x : ℂ)) =
      (((1 + r * x) / (r - x) : ℝ) : ℂ) := by push_cast; ring
  rw [hnum, Complex.ofReal_re]
  have hne : r - x ≠ 0 := sub_ne_zero.mpr hrx
  field_simp [hne]; ring

private lemma measure_support_subset_compl_coe_image {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) {I : Set ℝ}
    (hI_disj : Disjoint I (((↑) : ℝ → OnePoint ℝ) ⁻¹' boundarySupport φ)) :
    (representingMeasure φ).support ⊆ (((↑) : ℝ → OnePoint ℝ) '' I)ᶜ := by
  rw [support_representingMeasure_eq_boundarySupport hφ him]
  rintro _ hmem ⟨x, hxI, rfl⟩
  exact Set.disjoint_left.mp hI_disj hxI hmem

private lemma isOpen_canonicalExtensionDomain' (φ : ℂ → ℂ) :
    IsOpen {z : ℂ | z.im ≠ 0 ∨ ((z.re : ℝ) : OnePoint ℝ) ∉ boundarySupport φ} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  by_cases hzim : z.im ≠ 0
  · exact ⟨{w : ℂ | w.im ≠ 0}, fun _ hw ↦ Or.inl hw,
      isOpen_ne.preimage Complex.continuous_im, hzim⟩
  · have hnot : (z.re : OnePoint ℝ) ∉ boundarySupport φ := hz.resolve_left hzim
    push Not at hzim
    have hzx : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hzim])
    obtain ⟨V, hV, hxV, g, hg, hgf⟩ :=
      hasSphereHolomorphicExtensionAt_coe_iff.mp (by simpa [mem_boundarySupport_iff] using hnot)
    refine ⟨V, fun w hwV ↦ ?_, hV, hzx ▸ hxV⟩
    by_cases hwim : w.im ≠ 0
    · exact Or.inl hwim
    · push Not at hwim
      have hwx : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (by simp [hwim])
      exact Or.inr fun hm ↦
        (mem_boundarySupport_iff.mp hm) (hasSphereHolomorphicExtensionAt_coe_iff.mpr
          ⟨V, hV, hwx ▸ hwV, g, hg, hgf⟩)

private lemma continuousOn_atomicKernel_support_prod {S : Set (OnePoint ℝ)} {L : Set ℝ}
    (hL_compact : IsCompact L) (hdisj : Disjoint S (((↑) : ℝ → OnePoint ℝ) '' L)) :
    ContinuousOn (fun p : OnePoint ℝ × ℝ ↦ atomicKernel p.1 (p.2 : ℂ)) (S ×ˢ L) := by
  intro ⟨s, t⟩ ⟨hsS, htL⟩
  induction s using OnePoint.rec with
  | coe r =>
    have hrt : r ≠ t := fun h ↦ Set.disjoint_left.mp hdisj hsS ⟨t, htL, by simp [h]⟩
    have hne : (r : ℂ) - (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hrt)
    have hcont_prod : ContinuousAt (fun p : ℝ × ℝ ↦ atomicKernel (p.1 : OnePoint ℝ) (p.2 : ℂ))
        (r, t) := by
      have heq : (fun p : ℝ × ℝ ↦ atomicKernel (p.1 : OnePoint ℝ) (p.2 : ℂ)) =
          fun p : ℝ × ℝ ↦ (1 + (p.1 : ℂ) * (p.2 : ℂ)) / ((p.1 : ℂ) - (p.2 : ℂ)) := by
        ext p; exact atomicKernel_coe p.1 p.2
      rw [heq]
      refine (continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).mul
        (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd))).div
        ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).sub
          (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd)) hne
    have hcont_at : ContinuousAt (fun p : OnePoint ℝ × ℝ ↦ atomicKernel p.1 (p.2 : ℂ))
        ((r : OnePoint ℝ), t) := by
      have hmap : Topology.IsOpenEmbedding (Prod.map ((↑) : ℝ → OnePoint ℝ) (id : ℝ → ℝ)) :=
        OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id
      change ContinuousAt ((fun p : OnePoint ℝ × ℝ ↦ atomicKernel p.1 (p.2 : ℂ)) ∘
        Prod.map ((↑) : ℝ → OnePoint ℝ) (id : ℝ → ℝ)) (r, t) at hcont_prod
      exact hmap.continuousAt_iff.mp hcont_prod
    exact hcont_at.continuousWithinAt
  | infty =>
    have hbd : Bornology.IsBounded L := hL_compact.isBounded
    obtain ⟨M, _, hM⟩ := hbd.exists_pos_norm_le
    change Tendsto (fun p : OnePoint ℝ × ℝ ↦ atomicKernel p.1 (p.2 : ℂ))
      (𝓝 (∞, t) ⊓ 𝓟 (S ×ˢ L)) (𝓝 (atomicKernel ∞ (t : ℂ)))
    rw [atomicKernel_infty, Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    let R : ℝ := M + 2 * (1 + M ^ 2) / ε + 1
    let U₁ : Set (OnePoint ℝ) := insert ∞ (((↑) : ℝ → OnePoint ℝ) '' (closedBall (0 : ℝ) R)ᶜ)
    have hpre_U₁ : (((↑) : ℝ → OnePoint ℝ) ⁻¹' U₁)ᶜ = closedBall (0 : ℝ) R := by
      ext r; simp [U₁, OnePoint.coe_injective.eq_iff]
    have hU₁_open : IsOpen U₁ := (OnePoint.isOpen_iff_of_mem (mem_insert _ _)).mpr
      ⟨by rw [hpre_U₁]; exact isClosed_closedBall, by rw [hpre_U₁]; exact isCompact_closedBall 0 R⟩
    let U₂ : Set ℝ := ball t δ
    have hU₁₂ : U₁ ×ˢ U₂ ∈ 𝓝 ((∞ : OnePoint ℝ), t) :=
      prod_mem_nhds (hU₁_open.mem_nhds (mem_insert _ _))
        (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
    filter_upwards [Filter.mem_inf_of_left hU₁₂,
      Filter.mem_inf_of_right (mem_principal_self (S ×ˢ L))] with ⟨s', t'⟩ hmem₁ hmem₂
    have hs' : s' ∈ U₁ := hmem₁.1
    have ht' : t' ∈ U₂ := hmem₁.2
    have ht'L : t' ∈ L := hmem₂.2
    have hdist_t : dist (t' : ℂ) (t : ℂ) < ε / 2 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa [Real.dist_eq, δ] using mem_ball.mp ht'
    induction s' using OnePoint.rec with
    | infty =>
      rw [atomicKernel_infty]; exact hdist_t.trans (half_lt_self hε)
    | coe r =>
      have hr_gt : R < |r| := by
        rcases hs' with hinf | ⟨r₀, hr₀, hr_eq⟩
        · exact absurd hinf (OnePoint.coe_ne_infty r)
        · cases OnePoint.coe_injective hr_eq
          simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hr₀
      have ht'_le : |t'| ≤ M := by
        simpa [Real.norm_eq_abs] using hM t' ht'L
      have hrt_pos : 2 * (1 + M ^ 2) / ε + 1 ≤ |r - t'| := by
        have := norm_sub_norm_le r t'
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at this
        dsimp only [R] at hr_gt; linarith
      have hrt_ne : (r : ℂ) - (t' : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; apply Complex.ofReal_ne_zero.mpr; intro h0
        rw [h0, abs_zero] at hrt_pos
        have : (0 : ℝ) < 2 * (1 + M ^ 2) / ε + 1 := by positivity
        linarith
      have hdiff_eq : atomicKernel (r : OnePoint ℝ) (t' : ℂ) - (t' : ℂ) =
          (1 + (t' : ℂ) ^ 2) / ((r : ℂ) - (t' : ℂ)) := by
        rw [atomicKernel_coe]; field_simp [hrt_ne]; ring
      have hnorm1 : ‖atomicKernel (r : OnePoint ℝ) (t' : ℂ) - (t' : ℂ)‖ < ε / 2 := by
        rw [hdiff_eq, norm_div]
        have hnum_le : ‖(1 : ℂ) + (t' : ℂ) ^ 2‖ ≤ 1 + M ^ 2 := by
          rw [show (1 : ℂ) + (t' : ℂ) ^ 2 = ((1 + t' ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          nlinarith [sq_abs t', abs_nonneg t']
        have hden_gt : 2 * (1 + M ^ 2) / ε < ‖(r : ℂ) - (t' : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
        have hpos_den : 0 < 2 * (1 + M ^ 2) / ε := by positivity
        calc
          ‖(1 : ℂ) + (t' : ℂ) ^ 2‖ / ‖(r : ℂ) - (t' : ℂ)‖
            ≤ (1 + M ^ 2) / ‖(r : ℂ) - (t' : ℂ)‖ := by
              gcongr
          _ < (1 + M ^ 2) / (2 * (1 + M ^ 2) / ε) := by
              exact div_lt_div_of_pos_left (by positivity) hpos_den hden_gt
          _ = ε / 2 := by
              have h1M : 1 + M ^ 2 ≠ 0 := by positivity
              field_simp [h1M, hε.ne']
      rw [dist_eq_norm]
      calc
        ‖atomicKernel (r : OnePoint ℝ) (t' : ℂ) - (t : ℂ)‖
          ≤ ‖atomicKernel (r : OnePoint ℝ) (t' : ℂ) - (t' : ℂ)‖ + ‖(t' : ℂ) - (t : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hnorm1 (by simpa [dist_eq_norm] using hdist_t)
        _ = ε := add_halves ε

/-- Outside the boundary support $[\varphi]$, `canonicalExtension φ` agrees with the real constant
term plus the Herglotz–Nevanlinna integral over `representingMeasure φ`. -/
theorem canonicalExtension_eq_nevanlinnaIntegral_of_notMem {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) {x : ℝ}
    (hx : (x : OnePoint ℝ) ∉ boundarySupport φ) :
    canonicalExtension φ (x : ℂ) =
      ((φ Complex.I).re : ℂ) +
        ∫ s : OnePoint ℝ, atomicKernel s (x : ℂ) ∂(representingMeasure φ) := by
  let ν := representingMeasure φ
  let ρ := realPartMeasure ν
  have hx_supp : (x : OnePoint ℝ) ∉ ν.support := by
    rwa [support_representingMeasure_eq_boundarySupport hφ him]
  obtain ⟨U, hU_nhds, hU0⟩ := Measure.notMem_support_iff_exists.mp hx_supp
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp
    (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU_nhds)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball_one_open : IsOpen (((↑) : ℝ → OnePoint ℝ) '' ball x r) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hball_one_zero : ν (((↑) : ℝ → OnePoint ℝ) '' ball x r) = 0 :=
    measure_mono_null (image_subset_iff.mpr hball_sub) hU0
  have hρ0 : ρ (ball x (2 * δ)) = 0 := by
    rw [show 2 * δ = r by dsimp [δ]; ring, realPartMeasure_apply]
    exact hball_one_zero
  have hae : ∀ᵐ t ∂ρ, 2 * δ ≤ |t - x| :=
    (measure_eq_zero_iff_ae_notMem.mp hρ0).mono fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at ht; exact ht
  let K : ℂ → ℝ → ℂ := fun z t ↦ (1 + (t : ℂ) * z) / ((t : ℂ) - z)
  let B : ℝ := (1 + |x| * (|x| + δ)) / δ + 2 * (|x| + δ)
  have hB_pt : ∀ z ∈ ball (x : ℂ) δ, ∀ t : ℝ, 2 * δ ≤ |t - x| → ‖K z t‖ ≤ B := by
    intro z hz t ht
    have hz_norm : ‖z‖ ≤ |x| + δ := by
      have h1 : ‖z - (x : ℂ)‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
      have h2 := norm_le_norm_add_norm_sub' z (x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2; linarith
    have ht_ne : |t - x| ≠ 0 := by linarith
    have ht_δ : δ ≤ |t - x| / 2 := by linarith
    have hden : |t - x| / 2 ≤ ‖(t : ℂ) - z‖ := by
      have hzx : ‖z - (x : ℂ)‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
      have htri : ‖(t : ℂ) - (x : ℂ)‖ - ‖z - (x : ℂ)‖ ≤ ‖(t : ℂ) - z‖ := by
        have := norm_sub_norm_le ((t : ℂ) - (x : ℂ)) (z - (x : ℂ))
        rwa [sub_sub_sub_cancel_right] at this
      have htx : ‖(t : ℂ) - (x : ℂ)‖ = |t - x| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have ht_le : |t| ≤ |t - x| + |x| := by simpa using abs_sub_le t x 0
    have hnum : ‖1 + (t : ℂ) * z‖ ≤ 1 + (|t - x| + |x|) * ‖z‖ :=
      ((norm_add_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_real,
        Real.norm_eq_abs])).trans (by gcongr)
    have hpos_den : 0 < |t - x| / 2 := hδ.trans_le ht_δ
    dsimp only [K, B]; rw [norm_div]
    calc
      ‖1 + (t : ℂ) * z‖ / ‖(t : ℂ) - z‖
        ≤ (1 + |x| * ‖z‖ + |t - x| * ‖z‖) / ‖(t : ℂ) - z‖ := by
          have := hpos_den.trans_le hden; gcongr; linarith
      _ = (1 + |x| * ‖z‖) / ‖(t : ℂ) - z‖ + (|t - x| * ‖z‖) / ‖(t : ℂ) - z‖ := add_div _ _ _
      _ ≤ (1 + |x| * ‖z‖) / δ + (|t - x| * ‖z‖) / (|t - x| / 2) := by
          gcongr; exact ht_δ.trans hden
      _ = (1 + |x| * ‖z‖) / δ + 2 * ‖z‖ := by congr 1; field_simp [ht_ne]
      _ ≤ (1 + |x| * (|x| + δ)) / δ + 2 * (|x| + δ) := by gcongr
  have hB_bound : ∀ z ∈ ball (x : ℂ) δ, ∀ᵐ t ∂ρ, ‖K z t‖ ≤ B := fun z hz ↦
    hae.mono fun t ht ↦ hB_pt z hz t ht
  have hK_meas : ∀ z : ℂ, AEStronglyMeasurable (K z) ρ := fun z ↦
    ((measurable_const.add (Complex.measurable_ofReal.mul_const z)).div
      (Complex.measurable_ofReal.sub measurable_const)).aestronglyMeasurable
  have hcont_x : ContinuousAt (canonicalExtension φ) (x : ℂ) :=
    (differentiableOn_canonicalExtension hφ).continuousOn.continuousAt
      ((isOpen_canonicalExtensionDomain' φ).mem_nhds (Or.inr (by simpa using hx)))
  have hray : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have h0 : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (x : ℂ))).add
        ((Complex.continuous_ofReal.tendsto 0).mul_const Complex.I)
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim_seq : Tendsto (fun y : ℝ ↦ canonicalExtension φ ((x : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (canonicalExtension φ (x : ℂ))) := hcont_x.tendsto.comp hray
  have hlim_int : Tendsto (fun y : ℝ ↦ ((φ Complex.I).re : ℂ) +
      (ν.real {∞} : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) +
      ∫ t : ℝ, K ((x : ℂ) + (y : ℂ) * Complex.I) t ∂ρ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((φ Complex.I).re : ℂ) + (ν.real {∞} : ℂ) * (x : ℂ) + ∫ t : ℝ, K (x : ℂ) t ∂ρ)) := by
    refine ((tendsto_const_nhds.add (tendsto_const_nhds.mul hray)).add ?_)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      (integrable_const B) ?_
    · exact Eventually.of_forall fun y ↦ hK_meas ((x : ℂ) + (y : ℂ) * Complex.I)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
      exact hB_bound _ (by simpa [mem_ball, dist_eq_norm, abs_of_pos hy.1] using hy.2)
    · refine hae.mono fun t ht ↦ ?_
      have htx_ne : (t : ℂ) - (x : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; apply Complex.ofReal_ne_zero.mpr
        intro h0; rw [h0, abs_zero] at ht; linarith
      have hcont_K : ContinuousAt (fun z : ℂ ↦ K z t) (x : ℂ) :=
        (continuousAt_const.add (continuousAt_id.const_mul (t : ℂ))).div
          (continuousAt_const.sub continuousAt_id) htx_ne
      exact hcont_K.tendsto.comp hray
  have hEq : (fun y : ℝ ↦ canonicalExtension φ ((x : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun y : ℝ ↦ ((φ Complex.I).re : ℂ) + (ν.real {∞} : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) +
        ∫ t : ℝ, K ((x : ℂ) + (y : ℂ) * Complex.I) t ∂ρ := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hzim : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
    rw [canonicalExtension_of_im_pos φ hzim, representingMeasure_spec hφ him hzim,
      nevanlinnaIntegral_eq_add_integral_realPartMeasure (φ Complex.I).re ν hzim.ne']
  have hcan_eq : canonicalExtension φ (x : ℂ) =
      ((φ Complex.I).re : ℂ) + (ν.real {∞} : ℂ) * (x : ℂ) + ∫ t : ℝ, K (x : ℂ) t ∂ρ :=
    tendsto_nhds_unique (hlim_seq.congr' hEq) hlim_int
  have hint_x : Integrable (fun s : OnePoint ℝ ↦ atomicKernel s (x : ℂ)) ν := by
    let g : OnePoint ℝ → ℂ := OnePoint.rec (x : ℂ)
      (fun t : ℝ ↦ (1 + (t : ℂ) * (x : ℂ)) / ((t : ℂ) - (x : ℂ)))
    have hg : (fun s : OnePoint ℝ ↦ atomicKernel s (x : ℂ)) = g := by
      ext s; induction s using OnePoint.rec with
      | infty => exact atomicKernel_infty (x : ℂ)
      | coe t => exact atomicKernel_coe t (x : ℂ)
    have hmeas_one : Measurable (fun s : OnePoint ℝ ↦ atomicKernel s (x : ℂ)) := by
      rw [hg]
      have hmeas_r : Measurable (fun t : ℝ ↦ (1 + (t : ℂ) * (x : ℂ)) / ((t : ℂ) - (x : ℂ))) :=
        (measurable_const.add (Complex.measurable_ofReal.mul_const _)).div
          (Complex.measurable_ofReal.sub measurable_const)
      intro s hs
      have hpre : g ⁻¹' s = (g ⁻¹' s ∩ {∞}) ∪
          ((↑) : ℝ → OnePoint ℝ) '' (((↑) : ℝ → OnePoint ℝ) ⁻¹' (g ⁻¹' s)) := by
        ext p; induction p using OnePoint.rec with
        | infty => simp
        | coe t => simp [OnePoint.coe_injective.eq_iff]
      rw [hpre]
      refine MeasurableSet.union ?_
        (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr (hmeas_r hs))
      by_cases hinf : g ∞ ∈ s <;> simp [hinf]
    have hae_one : ∀ᵐ s ∂ν, ‖atomicKernel s (x : ℂ)‖ ≤ max ‖(x : ℂ)‖ B := by
      filter_upwards [Measure.support_mem_ae (μ := ν)] with s hs
      induction s using OnePoint.rec with
      | infty => rw [atomicKernel_infty]; exact le_max_left _ _
      | coe t =>
        have htx : 2 * δ ≤ |t - x| := by
          by_contra hlt; push Not at hlt
          have ht_ball : (t : OnePoint ℝ) ∈ ((↑) : ℝ → OnePoint ℝ) '' ball x r :=
            ⟨t, by simpa [Metric.mem_ball, Real.dist_eq, show 2 * δ = r by dsimp [δ]; ring]
              using hlt, rfl⟩
          have ht_notsupp : (t : OnePoint ℝ) ∉ ν.support :=
            Measure.notMem_support_iff_exists.mpr
              ⟨_, hball_one_open.mem_nhds ht_ball, hball_one_zero⟩
          exact ht_notsupp hs
        rw [atomicKernel_coe]
        exact (hB_pt (x : ℂ) (mem_ball_self hδ) t htx).trans (le_max_right _ _)
    exact Integrable.of_bound hmeas_one.aestronglyMeasurable (max ‖(x : ℂ)‖ B) hae_one
  rw [hcan_eq, integral_onePointReal ν hint_x]
  simp only [atomicKernel_infty, atomicKernel_coe, Complex.real_smul, add_assoc]; rfl

private lemma cfc_atomicKernel_mono {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : a ≤ b)
    (hspec_a : spectrum ℝ a ⊆ I) (hspec_b : spectrum ℝ b ⊆ I)
    {s : OnePoint ℝ} (hs : s ∉ ((↑) : ℝ → OnePoint ℝ) '' I) :
    cfc (fun x : ℝ ↦ (atomicKernel s (x : ℂ)).re) a ≤
      cfc (fun x : ℝ ↦ (atomicKernel s (x : ℂ)).re) b := by
  induction s using OnePoint.rec with
  | infty =>
    have hid : (fun x : ℝ ↦ (atomicKernel ∞ (x : ℂ)).re) = id := by ext x; simp
    rwa [hid, cfc_id ℝ a, cfc_id ℝ b]
  | coe r =>
    have hrI : r ∉ I := fun hr ↦ hs ⟨r, hr, rfl⟩
    have hsplit : (∀ x ∈ I, x < r) ∨ (∀ x ∈ I, r < x) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨x₁, hx₁I, hx₁⟩, ⟨x₂, hx₂I, hx₂⟩⟩ := hnot
      have hx₁_lt : r < x₁ := lt_of_le_of_ne hx₁ fun h ↦ hrI (h ▸ hx₁I)
      have hx₂_lt : x₂ < r := lt_of_le_of_ne hx₂ fun h ↦ hrI (h.symm ▸ hx₂I)
      have hseg : r ∈ segment ℝ x₂ x₁ := by
        rw [mem_segment_iff_div]
        refine ⟨x₁ - r, r - x₂, (sub_pos.mpr hx₁_lt).le, (sub_pos.mpr hx₂_lt).le,
          by linarith [hx₂_lt, hx₁_lt], ?_⟩
        have hpos : x₁ - r + (r - x₂) ≠ 0 := by linarith
        change ((x₁ - r) / (x₁ - r + (r - x₂))) • x₂ + ((r - x₂) / (x₁ - r + (r - x₂))) • x₁ = r
        rw [smul_eq_mul, smul_eq_mul]
        field_simp [hpos]; ring
      exact hrI (hI_conv.segment_subset hx₂I hx₁I hseg)
    have hcont_a : ContinuousOn (fun x : ℝ ↦ (r - x)⁻¹) (spectrum ℝ a) :=
      continuousOn_inv₀.comp (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ sub_ne_zero.mpr (by
          rcases hsplit with hlt | hgt
          · exact (hlt x (hspec_a hx)).ne'
          · exact (hgt x (hspec_a hx)).ne)
    have hcont_b : ContinuousOn (fun x : ℝ ↦ (r - x)⁻¹) (spectrum ℝ b) :=
      continuousOn_inv₀.comp (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ sub_ne_zero.mpr (by
          rcases hsplit with hlt | hgt
          · exact (hlt x (hspec_b hx)).ne'
          · exact (hgt x (hspec_b hx)).ne)
    have hEq_a : cfc (fun x : ℝ ↦ (atomicKernel (r : OnePoint ℝ) (x : ℂ)).re) a =
        algebraMap ℝ A (-r) + (1 + r ^ 2) • cfc (fun x : ℝ ↦ (r - x)⁻¹) a := by
      have hcongr : cfc (fun x : ℝ ↦ (atomicKernel (r : OnePoint ℝ) (x : ℂ)).re) a =
          cfc (fun x : ℝ ↦ -r + (1 + r ^ 2) * (r - x)⁻¹) a :=
        cfc_congr fun x hx ↦ atomicKernel_re_ofReal_eq r x (fun h ↦ hrI (h ▸ hspec_a hx))
      rw [hcongr, cfc_add a (fun _ ↦ -r) (fun x : ℝ ↦ (1 + r ^ 2) * (r - x)⁻¹)
        continuousOn_const (hcont_a.const_mul _), cfc_const (-r) a ha,
        cfc_const_mul (1 + r ^ 2) _ a hcont_a]
    have hEq_b : cfc (fun x : ℝ ↦ (atomicKernel (r : OnePoint ℝ) (x : ℂ)).re) b =
        algebraMap ℝ A (-r) + (1 + r ^ 2) • cfc (fun x : ℝ ↦ (r - x)⁻¹) b := by
      have hcongr : cfc (fun x : ℝ ↦ (atomicKernel (r : OnePoint ℝ) (x : ℂ)).re) b =
          cfc (fun x : ℝ ↦ -r + (1 + r ^ 2) * (r - x)⁻¹) b :=
        cfc_congr fun x hx ↦ atomicKernel_re_ofReal_eq r x (fun h ↦ hrI (h ▸ hspec_b hx))
      rw [hcongr, cfc_add b (fun _ ↦ -r) (fun x : ℝ ↦ (1 + r ^ 2) * (r - x)⁻¹)
        continuousOn_const (hcont_b.const_mul _), cfc_const (-r) b hb,
        cfc_const_mul (1 + r ^ 2) _ b hcont_b]
    rw [hEq_a, hEq_b]
    refine add_le_add_right (smul_le_smul_of_nonneg_left ?_ (by positivity)) _
    rcases hsplit with hlt | hgt
    · have hinv_a : cfc (fun x : ℝ ↦ (r - x)⁻¹) a = Ring.inverse (algebraMap ℝ A r - a) := by
        rw [cfc_inv (f := fun x : ℝ ↦ r - x) (a := a)
          (fun x hx ↦ sub_ne_zero.mpr (hlt x (hspec_a hx)).ne')
          (continuousOn_const.sub continuousOn_id) ha,
          cfc_sub (a := a) (f := fun _ ↦ r) (g := fun x ↦ x) continuousOn_const continuousOn_id,
          cfc_const r a ha, cfc_id' ℝ a ha]
      have hinv_b : cfc (fun x : ℝ ↦ (r - x)⁻¹) b = Ring.inverse (algebraMap ℝ A r - b) := by
        rw [cfc_inv (f := fun x : ℝ ↦ r - x) (a := b)
          (fun x hx ↦ sub_ne_zero.mpr (hlt x (hspec_b hx)).ne')
          (continuousOn_const.sub continuousOn_id) hb,
          cfc_sub (a := b) (f := fun _ ↦ r) (g := fun x ↦ x) continuousOn_const continuousOn_id,
          cfc_const r b hb, cfc_id' ℝ b hb]
      have hpos_b : IsStrictlyPositive (algebraMap ℝ A r - b) := by
        have heq_b : algebraMap ℝ A r - b = cfc (fun x : ℝ ↦ r - x) b := by
          rw [cfc_sub (a := b) (f := fun _ ↦ r) (g := fun x ↦ x) continuousOn_const continuousOn_id,
            cfc_const r b hb, cfc_id' ℝ b hb]
        rw [heq_b]
        exact (cfc_isStrictlyPositive_iff (fun x : ℝ ↦ r - x) b
          (continuousOn_const.sub continuousOn_id) hb).mpr
          fun x hx ↦ sub_pos.mpr (hlt x (hspec_b hx))
      rw [hinv_a, hinv_b]
      exact CStarAlgebra.ringInverse_le_ringInverse (sub_le_sub_left hab _) hpos_b
    · have hinv_a : cfc (fun x : ℝ ↦ (r - x)⁻¹) a = -Ring.inverse (a - algebraMap ℝ A r) := by
        rw [show (fun x : ℝ ↦ (r - x)⁻¹) = fun x : ℝ ↦ -((x - r)⁻¹) by
          ext x; rw [← neg_sub x r, inv_neg],
          cfc_neg _ a, cfc_inv (f := fun x : ℝ ↦ x - r) (a := a)
          (fun x hx ↦ sub_ne_zero.mpr (hgt x (hspec_a hx)).ne')
          (continuousOn_id.sub continuousOn_const) ha,
          cfc_sub (a := a) (f := fun x ↦ x) (g := fun _ ↦ r) continuousOn_id continuousOn_const,
          cfc_id' ℝ a ha, cfc_const r a ha]
      have hinv_b : cfc (fun x : ℝ ↦ (r - x)⁻¹) b = -Ring.inverse (b - algebraMap ℝ A r) := by
        rw [show (fun x : ℝ ↦ (r - x)⁻¹) = fun x : ℝ ↦ -((x - r)⁻¹) by
          ext x; rw [← neg_sub x r, inv_neg],
          cfc_neg _ b, cfc_inv (f := fun x : ℝ ↦ x - r) (a := b)
          (fun x hx ↦ sub_ne_zero.mpr (hgt x (hspec_b hx)).ne')
          (continuousOn_id.sub continuousOn_const) hb,
          cfc_sub (a := b) (f := fun x ↦ x) (g := fun _ ↦ r) continuousOn_id continuousOn_const,
          cfc_id' ℝ b hb, cfc_const r b hb]
      have hpos_a : IsStrictlyPositive (a - algebraMap ℝ A r) := by
        have heq_a : a - algebraMap ℝ A r = cfc (fun x : ℝ ↦ x - r) a := by
          rw [cfc_sub (a := a) (f := fun x ↦ x) (g := fun _ ↦ r) continuousOn_id continuousOn_const,
            cfc_id' ℝ a ha, cfc_const r a ha]
        rw [heq_a]
        exact (cfc_isStrictlyPositive_iff (fun x : ℝ ↦ x - r) a
          (continuousOn_id.sub continuousOn_const) ha).mpr
          fun x hx ↦ sub_pos.mpr (hgt x (hspec_a hx))
      rw [hinv_a, hinv_b, neg_le_neg_iff]
      exact CStarAlgebra.ringInverse_le_ringInverse (sub_le_sub_right hab _) hpos_a

/-- **Operator monotonicity outside $[\varphi]$** (Section 1): if $\varphi$ is holomorphic on
$\mathbb{C}_+$ with $\mathrm{Im}\,\varphi \ge 0$ and $I \subseteq \mathbb{R}$ is a convex subset
(interval) disjoint from the boundary support $[\varphi]$, then the restriction $x \mapsto
\mathrm{Re}\,\varphi_I(x)$ of `canonicalExtension φ` to $I$ is operator monotone in every unital
$C^*$-algebra $A$. -/
theorem cfc_re_canonicalExtension_mono {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im)
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_disj : Disjoint I (((↑) : ℝ → OnePoint ℝ) ⁻¹' boundarySupport φ))
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : a ≤ b)
    (hspec_a : spectrum ℝ a ⊆ I) (hspec_b : spectrum ℝ b ⊆ I) :
    cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) a ≤
      cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) b := by
  let ν := representingMeasure φ
  let f : OnePoint ℝ → ℝ → ℝ := fun s x ↦ (atomicKernel s (x : ℂ)).re
  have hsupp_sub : ν.support ⊆ (((↑) : ℝ → OnePoint ℝ) '' I)ᶜ :=
    measure_support_subset_compl_coe_image hφ him hI_disj
  have hdisj_compl : Disjoint ν.support (((↑) : ℝ → OnePoint ℝ) '' I) :=
    Set.disjoint_left.mpr fun s hs ↦ hsupp_sub hs
  have hdisj_a : Disjoint ν.support (((↑) : ℝ → OnePoint ℝ) '' spectrum ℝ a) :=
    Set.disjoint_of_subset_right (image_mono hspec_a) hdisj_compl
  have hdisj_b : Disjoint ν.support (((↑) : ℝ → OnePoint ℝ) '' spectrum ℝ b) :=
    Set.disjoint_of_subset_right (image_mono hspec_b) hdisj_compl
  have hcont_a : ContinuousOn (uncurry f) (ν.support ×ˢ spectrum ℝ a) :=
    continuous_re.comp_continuousOn
      (continuousOn_atomicKernel_support_prod (spectrum.isCompact a) hdisj_a)
  have hcont_b : ContinuousOn (uncurry f) (ν.support ×ˢ spectrum ℝ b) :=
    continuous_re.comp_continuousOn
      (continuousOn_atomicKernel_support_prod (spectrum.isCompact b) hdisj_b)
  have hcomp_a : IsCompact (ν.support ×ˢ spectrum ℝ a) :=
    Measure.isClosed_support.isCompact.prod (spectrum.isCompact a)
  have hcomp_b : IsCompact (ν.support ×ˢ spectrum ℝ b) :=
    Measure.isClosed_support.isCompact.prod (spectrum.isCompact b)
  obtain ⟨Ba, _, hBa⟩ :=
    (hcomp_a.image_of_continuousOn hcont_a).isBounded.exists_pos_norm_le
  obtain ⟨Bb, _, hBb⟩ :=
    (hcomp_b.image_of_continuousOn hcont_b).isBounded.exists_pos_norm_le
  have hrep_on : ∀ x ∈ I, (canonicalExtension φ (x : ℂ)).re =
      (φ Complex.I).re + ∫ s in ν.support, f s x ∂ν := fun x hxI ↦ by
    have hx_nbd : (x : OnePoint ℝ) ∉ boundarySupport φ := Set.disjoint_left.mp hI_disj hxI
    have hcan := canonicalExtension_eq_nevanlinnaIntegral_of_notMem hφ him hx_nbd
    have hre := congrArg Complex.re hcan
    rw [Complex.add_re, Complex.ofReal_re] at hre
    have hint_supp : ∫ s : OnePoint ℝ, atomicKernel s (x : ℂ) ∂ν =
        ∫ s in ν.support, atomicKernel s (x : ℂ) ∂ν := by
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [Measure.support_mem_ae (μ := ν)] with s hs hns
      exact absurd hs hns
    rw [hint_supp] at hre
    have hint_x : IntegrableOn (fun s : OnePoint ℝ ↦ atomicKernel s (x : ℂ)) ν.support ν := by
      have hdisj_x : Disjoint ν.support (((↑) : ℝ → OnePoint ℝ) '' {x}) := by
        have hsub_x : ((↑) : ℝ → OnePoint ℝ) '' {x} ⊆ ((↑) : ℝ → OnePoint ℝ) '' I :=
          image_mono (singleton_subset_iff.mpr hxI)
        exact Set.disjoint_of_subset_right hsub_x hdisj_compl
      exact (continuousOn_atomicKernel_support_prod isCompact_singleton hdisj_x |>.comp
        (Continuous.prodMk_left x).continuousOn
        fun s hs ↦ ⟨hs, mem_singleton x⟩).integrableOn_compact Measure.isClosed_support.isCompact
    have hre_comm : (∫ s in ν.support, atomicKernel s (x : ℂ) ∂ν).re =
        ∫ s in ν.support, f s x ∂ν :=
      (Complex.reCLM.integral_comp_comm hint_x).symm
    rw [hre_comm] at hre
    exact hre
  have hcont_re : ContinuousOn (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) I := by
    intro x hxI
    have hx_nbd : (x : OnePoint ℝ) ∉ boundarySupport φ := Set.disjoint_left.mp hI_disj hxI
    have hcont_c : ContinuousAt (canonicalExtension φ) (x : ℂ) :=
      (differentiableOn_canonicalExtension hφ).continuousOn.continuousAt
        ((isOpen_canonicalExtensionDomain' φ).mem_nhds (Or.inr (by simpa using hx_nbd)))
    exact (continuous_re.continuousAt.comp
      (hcont_c.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hcfc_a : cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) a =
      algebraMap ℝ A (φ Complex.I).re + ∫ s in ν.support, cfc (f s) a ∂ν := by
    have hcongr_a : cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) a =
        cfc (fun x : ℝ ↦ (φ Complex.I).re + ∫ s in ν.support, f s x ∂ν) a :=
      cfc_congr fun x hx ↦ hrep_on x (hspec_a hx)
    have hint_f_a : ContinuousOn (fun x : ℝ ↦ ∫ s in ν.support, f s x ∂ν) (spectrum ℝ a) := by
      have heq : EqOn (fun x : ℝ ↦ ∫ s in ν.support, f s x ∂ν)
          (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re - (φ Complex.I).re) (spectrum ℝ a) :=
        fun x hx ↦ by linarith [hrep_on x (hspec_a hx)]
      exact ((hcont_re.mono hspec_a).sub continuousOn_const).congr heq
    rw [hcongr_a, cfc_add a (fun _ ↦ (φ Complex.I).re) (fun x : ℝ ↦ ∫ s in ν.support, f s x ∂ν)
      continuousOn_const hint_f_a, cfc_const (φ Complex.I).re a ha,
      cfc_setIntegral Measure.isClosed_support.measurableSet f (fun _ ↦ Ba) a hcont_a
        (ae_restrict_of_forall_mem Measure.isClosed_support.measurableSet
          fun s hs x hx ↦ hBa _ ⟨(s, x), ⟨hs, hx⟩, rfl⟩)
        (integrable_const Ba).hasFiniteIntegral ha]
  have hcfc_b : cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) b =
      algebraMap ℝ A (φ Complex.I).re + ∫ s in ν.support, cfc (f s) b ∂ν := by
    have hcongr_b : cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) b =
        cfc (fun x : ℝ ↦ (φ Complex.I).re + ∫ s in ν.support, f s x ∂ν) b :=
      cfc_congr fun x hx ↦ hrep_on x (hspec_b hx)
    have hint_f_b : ContinuousOn (fun x : ℝ ↦ ∫ s in ν.support, f s x ∂ν) (spectrum ℝ b) := by
      have heq : EqOn (fun x : ℝ ↦ ∫ s in ν.support, f s x ∂ν)
          (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re - (φ Complex.I).re) (spectrum ℝ b) :=
        fun x hx ↦ by linarith [hrep_on x (hspec_b hx)]
      exact ((hcont_re.mono hspec_b).sub continuousOn_const).congr heq
    rw [hcongr_b, cfc_add b (fun _ ↦ (φ Complex.I).re) (fun x : ℝ ↦ ∫ s in ν.support, f s x ∂ν)
      continuousOn_const hint_f_b, cfc_const (φ Complex.I).re b hb,
      cfc_setIntegral Measure.isClosed_support.measurableSet f (fun _ ↦ Bb) b hcont_b
        (ae_restrict_of_forall_mem Measure.isClosed_support.measurableSet
          fun s hs x hx ↦ hBb _ ⟨(s, x), ⟨hs, hx⟩, rfl⟩)
        (integrable_const Bb).hasFiniteIntegral hb]
  rw [hcfc_a, hcfc_b]
  refine add_le_add_right (setIntegral_mono_on ?_ ?_ Measure.isClosed_support.measurableSet
    fun s hs ↦ cfc_atomicKernel_mono hI_conv ha hb hab hspec_a hspec_b
      (fun hmem ↦ hsupp_sub hs hmem)) _
  · exact integrableOn_cfc Measure.isClosed_support.measurableSet f (fun _ ↦ Ba) a hcont_a
      (ae_restrict_of_forall_mem Measure.isClosed_support.measurableSet
        fun s hs x hx ↦ hBa _ ⟨(s, x), ⟨hs, hx⟩, rfl⟩)
      (integrable_const Ba).hasFiniteIntegral ha
  · exact integrableOn_cfc Measure.isClosed_support.measurableSet f (fun _ ↦ Bb) b hcont_b
      (ae_restrict_of_forall_mem Measure.isClosed_support.measurableSet
        fun s hs x hx ↦ hBb _ ⟨(s, x), ⟨hs, hx⟩, rfl⟩)
      (integrable_const Bb).hasFiniteIntegral hb

/-- **Matrix monotonicity outside $[\varphi]$** (Section 1): if $\varphi$ is holomorphic on
$\mathbb{C}_+$ with $\mathrm{Im}\,\varphi \ge 0$ and $I \subseteq \mathbb{R}$ is a convex subset
disjoint from $[\varphi]$, then $x \mapsto \mathrm{Re}\,\varphi_I(x)$ preserves the Loewner
(positive-semidefinite) order on Hermitian matrices $A \le B$ with spectra in $I$. -/
theorem cfc_re_canonicalExtension_mono_matrix {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im)
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_disj : Disjoint I (((↑) : ℝ → OnePoint ℝ) ⁻¹' boundarySupport φ))
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (hspec_A : spectrum ℝ A ⊆ I) (hspec_B : spectrum ℝ B ⊆ I) :
    cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) A ≤
      cfc (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) B := by
  let _ := Matrix.instL2OpMetricSpace (𝕜 := ℂ) (m := n) (n := n)
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := n) (n := n)
  let _ := Matrix.instL2OpNormedSpace (𝕜 := ℂ) (m := n) (n := n)
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := n)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := n)
  let _ := Matrix.instCStarRing (𝕜 := ℂ) (n := n)
  let _ := Matrix.instCStarAlgebra (n := n)
  let _ := IsStarNormal.instContinuousFunctionalCalculus (A := Matrix n n ℂ)
  let _ := IsSelfAdjoint.instContinuousFunctionalCalculus (A := Matrix n n ℂ)
  exact cfc_re_canonicalExtension_mono hφ him hI_conv hI_disj hA.isSelfAdjoint hB.isSelfAdjoint
    hAB hspec_A hspec_B

end Papers.arxiv_2504_07617

end

end
