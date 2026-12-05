module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir Pujahari, Punya Plaban Satpathy,
   "Erdős-Kac type theorem for the number of scattering geodesics on modular surface",
   arXiv:2506.07474, https://arxiv.org/abs/2506.07474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Modular.TruncatedDomain
public import Papers.arxiv_2506_07474.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

import PaperLib.NumberTheory.Modular.FordCircle
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Scattering Geodesics and Sojourn Times on the Modular Surface

This module develops the hyperbolic geometry of the modular surface
$\mathcal{M} = \mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$ and its scattering geodesics
from Sudhir Pujahari and Punya Plaban Satpathy, *"Erdős-Kac type theorem for the number of
scattering geodesics on modular surface"* (`arXiv:2506.07474`):

* equivalence between the $[0, 1]$-shifted fundamental domain $\mathcal{F}$ and the standard
  fundamental domain $\mathcal{D}$, orbit-height characterization of the compact core
  $\mathcal{M}_c^{T_0}$ and open cusp neighborhood $\mathcal{M}_\infty^{T_0}$, their disjoint
  partition of $\mathcal{M}$, compactness of $\mathcal{M}_c^{T_0}$, and openness of
  $\mathcal{M}_\infty^{T_0}$;
* unit-speed projected geodesics $\gamma(t) = \pi(\mathrm{geodesicLine}\,g\,t)$ on $\mathcal{M}$,
  scattering geodesics, sojourn time $l_\gamma$, and invariance under $\mathrm{SL}_2(\mathbb{Z})$
  left multiplication, parameter shifts, and orientation reversal;
* equivalence of projected vertical geodesics in $\mathcal{M}$ (`prop_scateq`);
* cusp-endpoint characterization of scattering geodesics for $T_0 > 1$, the exact sojourn time
  formula $l_{\gamma_{p/q}} = 2 \log(q T_0)$, the bijection $\mathcal{G} \simeq \mathcal{S}$, and
  the disjoint decomposition $\mathcal{S} = \bigsqcup_{q \ge 1} \mathcal{S}_q$ with
  $|\mathcal{S}_q| = n_q = (\varphi(q) + s_q) / 2$ (`theorem_scat`).

## Main declarations

- `Papers.arxiv_2506_07474.im_smul_le_im_of_mem_fundamentalDomain`,
  `Papers.arxiv_2506_07474.exists_smul_mem_fundamentalDomain`,
  `Papers.arxiv_2506_07474.disjoint_compactCore_cuspNeighborhood`,
  `Papers.arxiv_2506_07474.compactCore_union_cuspNeighborhood`,
  `Papers.arxiv_2506_07474.isCompact_compactCore`,
  `Papers.arxiv_2506_07474.isOpen_cuspNeighborhood`
- `Papers.arxiv_2506_07474.modularGeodesic`,
  `Papers.arxiv_2506_07474.modularGeodesicImage`,
  `Papers.arxiv_2506_07474.IsScatteringGeodesic`,
  `Papers.arxiv_2506_07474.sojournTime`,
  `Papers.arxiv_2506_07474.verticalGeodesicRep`
- `Papers.arxiv_2506_07474.modularGeodesicImage_eq_iff`,
  `Papers.arxiv_2506_07474.prop_scateq`,
  `Papers.arxiv_2506_07474.modularGeodesicImage_verticalGeodesicRep_zero_ne`
- `Papers.arxiv_2506_07474.IsModularCusp`,
  `Papers.arxiv_2506_07474.isScatteringGeodesic_iff_cusps`,
  `Papers.arxiv_2506_07474.sojournTime_verticalGeodesicRep`,
  `Papers.arxiv_2506_07474.ScatteringGeodesicSet`,
  `Papers.arxiv_2506_07474.scatteringSojournTime`,
  `Papers.arxiv_2506_07474.scatteringGeodesicEquiv`,
  `Papers.arxiv_2506_07474.scatteringGeodesicClass`,
  `Papers.arxiv_2506_07474.theorem_scat`

## Source correspondence

Corresponds to `EKS_arxiv_.tex` (`arXiv:2506.07474`),
Sections 1.1–1.2 (lines 150–315):
- Section 1.1 (lines 159–224): shifted fundamental domain $\mathcal{F}$, partition
  $\mathcal{M} = \mathcal{M}_c^{T_0} \sqcup \mathcal{M}_\infty^{T_0}$, compactness of
  $\mathcal{M}_c^{T_0}$, openness of $\mathcal{M}_\infty^{T_0}$.
- Section 1.2, Definition 1.1 (lines 226–234): `IsScatteringGeodesic` and `sojournTime`.
- Section 1.2, Proposition 1.2 (`\label{scateq}`, lines 292–298): `prop_scateq`.
- Section 1.2, bijection $\mathcal{G} \simeq \mathcal{S}$ and Theorem 1.3 (`\label{scat}`,
  lines 301–313): `scatteringGeodesicEquiv` and `theorem_scat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07474

open Filter Matrix.ProjectiveSpecialLinearGroup Set TauCeti TauCeti.UpperHalfPlane UpperHalfPlane
open scoped MatrixGroups Modular OnePoint Pointwise

/-! ### Shifted Fundamental Domain and Cusp Decomposition -/

private lemma T_inv_smul_eq (z : ℍ) : ModularGroup.T⁻¹ • z = (-1 : ℝ) +ᵥ z := by
  have h : ModularGroup.T⁻¹ = ModularGroup.T ^ (-1 : ℤ) := (zpow_neg_one ModularGroup.T).symm
  rw [h, modular_T_zpow_smul]
  norm_cast

private lemma normSq_coe_T_inv_smul (z : ℍ) :
    Complex.normSq ((ModularGroup.T⁻¹ • z : ℍ) : ℂ) = Complex.normSq ((z : ℂ) - 1) := by
  rw [T_inv_smul_eq, UpperHalfPlane.coe_vadd]
  congr 1; push_cast; ring

private lemma im_T_inv_smul (z : ℍ) : (ModularGroup.T⁻¹ • z).im = z.im := by
  rw [T_inv_smul_eq, UpperHalfPlane.vadd_im]

/-- Every point of the $[0, 1]$-shifted fundamental domain $\mathcal{F}$ lies in the standard
fundamental domain $\mathcal{D}$ or has its $T^{-1}$-translate in $\mathcal{D}$. -/
theorem mem_fd_or_T_inv_smul_mem_fd {z : ℍ} (hz : z ∈ fundamentalDomain) :
    z ∈ 𝒟 ∨ ModularGroup.T⁻¹ • z ∈ 𝒟 := by
  rcases mem_fundamentalDomain_iff.mp hz with ⟨h0, h1, hn0, hn1⟩
  rcases le_or_gt z.re (1 / 2) with hle | hgt
  · exact Or.inl ⟨hn0, abs_le.mpr ⟨by linarith, hle⟩⟩
  · refine Or.inr ⟨normSq_coe_T_inv_smul z ▸ hn1, ?_⟩
    rw [T_inv_smul_eq, UpperHalfPlane.vadd_re, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Every point of $\mathcal{F}$ maximizes imaginary part along its
$\mathrm{SL}_2(\mathbb{Z})$-orbit. -/
theorem im_smul_le_im_of_mem_fundamentalDomain {z : ℍ} (hz : z ∈ fundamentalDomain)
    (g : SL(2, ℤ)) : (g • z).im ≤ z.im := by
  rcases mem_fd_or_T_inv_smul_mem_fd hz with hfd | hfd
  · exact ModularGroup.im_smul_le_im_of_mem_fd hfd g
  · have h := ModularGroup.im_smul_le_im_of_mem_fd hfd (g * ModularGroup.T)
    rwa [mul_smul, smul_inv_smul, im_T_inv_smul] at h

/-- Every point of $\mathcal{F}$ has imaginary part at least $\sqrt{3} / 2$. -/
theorem sqrt_three_div_two_le_im_of_mem_fundamentalDomain {z : ℍ} (hz : z ∈ fundamentalDomain) :
    Real.sqrt 3 / 2 ≤ z.im := by
  rcases mem_fd_or_T_inv_smul_mem_fd hz with hfd | hfd
  · exact ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hfd
  · rw [← im_T_inv_smul z]
    exact ModularGroup.sqrt_three_div_two_le_im_of_mem_fd hfd

/-- Every point of $\mathbb{H}$ has an $\mathrm{SL}_2(\mathbb{Z})$-translate in $\mathcal{F}$. -/
theorem exists_smul_mem_fundamentalDomain (z : ℍ) :
    ∃ g : SL(2, ℤ), g • z ∈ fundamentalDomain := by
  obtain ⟨g, hfd⟩ := ModularGroup.exists_smul_mem_fd z
  set w : ℍ := g • z
  have habs := abs_le.mp hfd.2
  have hn : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply, coe_re, coe_im]; ring
  rcases le_or_gt 0 w.re with h0 | h0
  · refine ⟨g, mem_fundamentalDomain_iff.mpr ⟨h0, by linarith, hfd.1, ?_⟩⟩
    have hn1 : Complex.normSq ((w : ℂ) - 1) = (w.re - 1) ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply]; simp [coe_re, coe_im]; ring
    nlinarith [hfd.1]
  · refine ⟨ModularGroup.T * g, ?_⟩
    rw [mul_smul, UpperHalfPlane.modular_T_smul]
    refine mem_fundamentalDomain_iff.mpr
      ⟨by rw [UpperHalfPlane.vadd_re]; linarith, by rw [UpperHalfPlane.vadd_re]; linarith, ?_, ?_⟩
    · have hnv : Complex.normSq (((1 : ℝ) +ᵥ w : ℍ) : ℂ) = (w.re + 1) ^ 2 + w.im ^ 2 := by
        rw [UpperHalfPlane.coe_vadd, Complex.normSq_apply]; simp [coe_re, coe_im]; ring
      nlinarith [hfd.1]
    · have hsub : ((((1 : ℝ) +ᵥ w : ℍ) : ℂ) - 1) = (w : ℂ) := by
        rw [UpperHalfPlane.coe_vadd]; push_cast; ring
      exact hsub.symm ▸ hfd.1

/-- For $z \in \mathcal{F}$, the maximal orbit height of $\pi(z)$ equals $\Im(z)$. -/
theorem maxOrbitHeight_modularProj_of_mem_fundamentalDomain {z : ℍ} (hz : z ∈ fundamentalDomain) :
    ModularGroup.maxOrbitHeight (modularProj z) = z.im := by
  rcases mem_fd_or_T_inv_smul_mem_fd hz with hfd | hfd
  · exact ModularGroup.maxOrbitHeight_mk_of_mem_fd hfd
  · rw [← modularProj_smul ModularGroup.T⁻¹ z, modularProj_def,
      ModularGroup.maxOrbitHeight_mk_of_mem_fd hfd, im_T_inv_smul]

/-- Orbit-height characterization of the compact core $\mathcal{M}_c^{T_0}$. -/
theorem modularProj_mem_compactCore_iff {T₀ : ℝ} {z : ℍ} :
    modularProj z ∈ compactCore T₀ ↔ ∀ g : SL(2, ℤ), (g • z).im ≤ T₀ := by
  rw [compactCore_def]
  constructor
  · rintro ⟨w, ⟨hwF, hwim⟩, hzw⟩ g
    obtain ⟨h, rfl⟩ := modularProj_eq_iff.mp hzw.symm
    rw [← mul_smul]
    exact (im_smul_le_im_of_mem_fundamentalDomain hwF (g * h)).trans hwim
  · intro hall
    obtain ⟨g, hgF⟩ := exists_smul_mem_fundamentalDomain z
    exact ⟨g • z, ⟨hgF, hall g⟩, modularProj_smul g z⟩

/-- Orbit-height characterization of the cusp neighborhood $\mathcal{M}_\infty^{T_0}$. -/
theorem modularProj_mem_cuspNeighborhood_iff {T₀ : ℝ} {z : ℍ} :
    modularProj z ∈ cuspNeighborhood T₀ ↔ ∃ g : SL(2, ℤ), T₀ < (g • z).im := by
  rw [cuspNeighborhood_def]
  constructor
  · rintro ⟨w, ⟨_, hwim⟩, hzw⟩
    obtain ⟨h, rfl⟩ := modularProj_eq_iff.mp hzw.symm
    exact ⟨h⁻¹, by rw [inv_smul_smul]; exact hwim⟩
  · rintro ⟨g, hg⟩
    obtain ⟨h, hhF⟩ := exists_smul_mem_fundamentalDomain z
    have hle : (g • z).im ≤ (h • z).im := by
      have h1 := im_smul_le_im_of_mem_fundamentalDomain hhF (g * h⁻¹)
      rwa [mul_smul, inv_smul_smul] at h1
    exact ⟨h • z, ⟨hhF, hg.trans_le hle⟩, modularProj_smul h z⟩

/-- The compact core $\mathcal{M}_c^{T_0}$ and cusp neighborhood $\mathcal{M}_\infty^{T_0}$ are
disjoint for every $T_0 \in \mathbb{R}$. -/
theorem disjoint_compactCore_cuspNeighborhood (T₀ : ℝ) :
    Disjoint (compactCore T₀) (cuspNeighborhood T₀) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  induction x using Quotient.inductionOn' with
  | h z =>
    obtain ⟨g, hg⟩ := modularProj_mem_cuspNeighborhood_iff.mp hx₂
    exact not_lt_of_ge (modularProj_mem_compactCore_iff.mp hx₁ g) hg

/-- The compact core $\mathcal{M}_c^{T_0}$ and cusp neighborhood $\mathcal{M}_\infty^{T_0}$ cover
the entire modular surface $\mathcal{M}$. -/
theorem compactCore_union_cuspNeighborhood (T₀ : ℝ) :
    compactCore T₀ ∪ cuspNeighborhood T₀ = Set.univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  induction x using Quotient.inductionOn' with
  | h z =>
    change modularProj z ∈ compactCore T₀ ∨ modularProj z ∈ cuspNeighborhood T₀
    rw [modularProj_mem_compactCore_iff, modularProj_mem_cuspNeighborhood_iff]
    by_cases h : ∀ g : SL(2, ℤ), (g • z).im ≤ T₀
    · exact Or.inl h
    · push Not at h; exact Or.inr h

/-- The cusp neighborhood $\mathcal{M}_\infty^{T_0}$ is open in the quotient topology on
$\mathcal{M}$. -/
theorem isOpen_cuspNeighborhood (T₀ : ℝ) : IsOpen (cuspNeighborhood T₀) := by
  rw [isOpen_coinduced]
  change IsOpen (modularProj ⁻¹' cuspNeighborhood T₀)
  have hpre : modularProj ⁻¹' cuspNeighborhood T₀ =
      ⋃ g : SL(2, ℤ), {z : ℍ | T₀ < (g • z).im} := by
    ext z
    simp only [mem_preimage, modularProj_mem_cuspNeighborhood_iff, mem_iUnion, mem_ofPred_eq]
  rw [hpre]
  refine isOpen_iUnion fun g ↦ isOpen_lt continuous_const ?_
  have heq : (fun z : ℍ ↦ (g • z).im) = fun z : ℍ ↦ (sl2zToPSL2R g • z).im :=
    funext fun z ↦ by rw [UpperHalfPlane.sl2zToPSL2R_smul]
  rw [heq]
  exact UpperHalfPlane.continuous_im.comp (continuous_const_smul (sl2zToPSL2R g))

/-- The compact core $\mathcal{M}_c^{T_0}$ is compact in $\mathcal{M}$. -/
theorem isCompact_compactCore (T₀ : ℝ) : IsCompact (compactCore T₀) := by
  rw [compactCore_def]
  refine IsCompact.image ?_ continuous_quot_mk
  rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_iff]
  let C : Set ℂ :=
    {w : ℂ | 0 ≤ w.re ∧ w.re ≤ 1 ∧ Real.sqrt 3 / 2 ≤ w.im ∧ w.im ≤ T₀ ∧
      1 ≤ Complex.normSq w ∧ 1 ≤ Complex.normSq (w - 1)}
  have himg : ((↑) : ℍ → ℂ) '' {z : ℍ | z ∈ fundamentalDomain ∧ z.im ≤ T₀} = C := by
    ext w
    simp only [mem_image, C, mem_ofPred_eq, mem_fundamentalDomain_iff]
    constructor
    · rintro ⟨z, ⟨hz, him⟩, rfl⟩
      exact ⟨hz.1, hz.2.1, sqrt_three_div_two_le_im_of_mem_fundamentalDomain hz, him,
        hz.2.2.1, hz.2.2.2⟩
    · rintro ⟨h0, h1, him0, him1, hn0, hn1⟩
      exact ⟨⟨w, lt_of_lt_of_le (by positivity) him0⟩, ⟨⟨h0, h1, hn0, hn1⟩, him1⟩, rfl⟩
  rw [himg]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hclosed : C =
        ({w : ℂ | 0 ≤ w.re} ∩ {w : ℂ | w.re ≤ 1}) ∩
        (({w : ℂ | Real.sqrt 3 / 2 ≤ w.im} ∩ {w : ℂ | w.im ≤ T₀}) ∩
        ({w : ℂ | 1 ≤ Complex.normSq w} ∩ {w : ℂ | 1 ≤ Complex.normSq (w - 1)})) := by
      ext w; simp [C, and_assoc]
    rw [hclosed]
    exact ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      (((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)).inter
      ((isClosed_le continuous_const Complex.continuous_normSq).inter
        (isClosed_le continuous_const
          (Complex.continuous_normSq.comp (continuous_id.sub continuous_const)))))
  · refine isBounded_iff_forall_norm_le.mpr ⟨1 + max 0 T₀, fun w hw ↦ ?_⟩
    rcases hw with ⟨h0, h1, him0, him1, -, -⟩
    have hnorm := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_nonneg h0, abs_of_nonneg (le_trans (by positivity) him0)] at hnorm
    linarith [le_max_right (0 : ℝ) T₀]

/-! ### Unit-Speed Modular Geodesics, Scattering Geodesics, and Sojourn Time -/

/-- The unit-speed projected geodesic $\gamma(t) = \pi(\mathrm{geodesicLine}\,g\,t)$ on
$\mathcal{M}$ lifted by $g \in \mathrm{PSL}_2(\mathbb{R})$. -/
noncomputable def modularGeodesic (g : PSL(2, ℝ)) (t : ℝ) : ModularSurface :=
  modularProj (geodesicLine g t)

/-- Definitional unfolding of `modularGeodesic`. -/
lemma modularGeodesic_def (g : PSL(2, ℝ)) (t : ℝ) :
    modularGeodesic g t = modularProj (geodesicLine g t) := rfl

/-- The image of a geodesic on $\mathcal{M}$ as an unoriented subset of $\mathcal{M}$. -/
noncomputable def modularGeodesicImage (g : PSL(2, ℝ)) : Set ModularSurface :=
  Set.range (modularGeodesic g)

/-- Definitional unfolding of `modularGeodesicImage`. -/
lemma modularGeodesicImage_def (g : PSL(2, ℝ)) :
    modularGeodesicImage g = Set.range (modularGeodesic g) := rfl

/-- A geodesic $\gamma$ on $\mathcal{M}$ is a scattering geodesic (with respect to truncation
height $T_0$) if $\gamma(t) \in \mathcal{M}_\infty^{T_0}$ for all sufficiently large positive and
negative times $t$. -/
def IsScatteringGeodesic (T₀ : ℝ) (g : PSL(2, ℝ)) : Prop :=
  (∀ᶠ t in atTop, modularGeodesic g t ∈ cuspNeighborhood T₀) ∧
    (∀ᶠ t in atBot, modularGeodesic g t ∈ cuspNeighborhood T₀)

/-- Definitional unfolding of `IsScatteringGeodesic`. -/
lemma isScatteringGeodesic_def (T₀ : ℝ) (g : PSL(2, ℝ)) :
    IsScatteringGeodesic T₀ g ↔
      (∀ᶠ t in atTop, modularGeodesic g t ∈ cuspNeighborhood T₀) ∧
        (∀ᶠ t in atBot, modularGeodesic g t ∈ cuspNeighborhood T₀) := Iff.rfl

/-- The sojourn time $l_\gamma$ of a geodesic on $\mathcal{M}$ with respect to
$\mathcal{M}_c^{T_0}$: total time elapsed from first entry to final departure from the compact
core. -/
noncomputable def sojournTime (T₀ : ℝ) (g : PSL(2, ℝ)) : ℝ :=
  sSup {t : ℝ | modularGeodesic g t ∈ compactCore T₀} -
    sInf {t : ℝ | modularGeodesic g t ∈ compactCore T₀}

/-- Definitional unfolding of `sojournTime`. -/
lemma sojournTime_def (T₀ : ℝ) (g : PSL(2, ℝ)) :
    sojournTime T₀ g =
      sSup {t : ℝ | modularGeodesic g t ∈ compactCore T₀} -
        sInf {t : ℝ | modularGeodesic g t ∈ compactCore T₀} := rfl

/-- The $\mathrm{PSL}_2(\mathbb{R})$ representative of the upward vertical geodesic joining
$w \in \mathbb{R}$ to $i\infty$. -/
noncomputable def verticalGeodesicRep (w : ℝ) : PSL(2, ℝ) :=
  upperRightHom w

/-- Definitional unfolding of `verticalGeodesicRep`. -/
lemma verticalGeodesicRep_def (w : ℝ) : verticalGeodesicRep w = upperRightHom w := rfl

/-- The upward vertical geodesic at $w$ has constant real part $w$. -/
@[simp]
lemma re_geodesicLine_verticalGeodesicRep (w t : ℝ) :
    (geodesicLine (verticalGeodesicRep w) t).re = w := by
  rw [verticalGeodesicRep_def, geodesicLine_def, upperRightHom_smul, vadd_re]; simp

/-- The upward vertical geodesic at $w$ has imaginary part $e^t$ at parameter $t$. -/
@[simp]
lemma im_geodesicLine_verticalGeodesicRep (w t : ℝ) :
    (geodesicLine (verticalGeodesicRep w) t).im = Real.exp t := by
  rw [verticalGeodesicRep_def, geodesicLine_def, upperRightHom_smul, vadd_im]; rfl

/-- Left multiplication by $\mathrm{SL}_2(\mathbb{Z})$ leaves `modularGeodesic` invariant. -/
theorem modularGeodesic_sl2z_mul (h : SL(2, ℤ)) (g : PSL(2, ℝ)) (t : ℝ) :
    modularGeodesic (sl2zToPSL2R h * g) t = modularGeodesic g t := by
  rw [modularGeodesic_def, modularGeodesic_def, ← smul_geodesicLine,
    UpperHalfPlane.sl2zToPSL2R_smul, modularProj_smul]

/-- Left multiplication by $\mathrm{SL}_2(\mathbb{Z})$ leaves `modularGeodesicImage` invariant. -/
theorem modularGeodesicImage_sl2z_mul (h : SL(2, ℤ)) (g : PSL(2, ℝ)) :
    modularGeodesicImage (sl2zToPSL2R h * g) = modularGeodesicImage g := by
  rw [modularGeodesicImage_def, modularGeodesicImage_def]
  exact congrArg Set.range (funext (modularGeodesic_sl2z_mul h g))

/-- Left multiplication by $\mathrm{SL}_2(\mathbb{Z})$ preserves `IsScatteringGeodesic`. -/
theorem isScatteringGeodesic_sl2z_mul_iff (T₀ : ℝ) (h : SL(2, ℤ)) (g : PSL(2, ℝ)) :
    IsScatteringGeodesic T₀ (sl2zToPSL2R h * g) ↔ IsScatteringGeodesic T₀ g := by
  simp only [isScatteringGeodesic_def, modularGeodesic_sl2z_mul]

/-- Left multiplication by $\mathrm{SL}_2(\mathbb{Z})$ leaves `sojournTime` invariant. -/
theorem sojournTime_sl2z_mul (T₀ : ℝ) (h : SL(2, ℤ)) (g : PSL(2, ℝ)) :
    sojournTime T₀ (sl2zToPSL2R h * g) = sojournTime T₀ g := by
  simp only [sojournTime_def, modularGeodesic_sl2z_mul]

/-- Right multiplication by a dilation shifts the time parameter of `modularGeodesic`. -/
@[simp]
theorem modularGeodesic_mul_dilation (g : PSL(2, ℝ)) (s t : ℝ) :
    modularGeodesic (g * ↑(Matrix.SpecialLinearGroup.dilation s)) t =
      modularGeodesic g (s + t) := by
  rw [modularGeodesic_def, modularGeodesic_def, geodesicLine_mul_dilation]

/-- Right multiplication by a dilation leaves `modularGeodesicImage` invariant. -/
@[simp]
theorem modularGeodesicImage_mul_dilation (g : PSL(2, ℝ)) (s : ℝ) :
    modularGeodesicImage (g * ↑(Matrix.SpecialLinearGroup.dilation s)) =
      modularGeodesicImage g := by
  rw [modularGeodesicImage_def, modularGeodesicImage_def]
  have h : modularGeodesic (g * ↑(Matrix.SpecialLinearGroup.dilation s)) =
      modularGeodesic g ∘ (s + ·) := funext (modularGeodesic_mul_dilation g s)
  rw [h, (add_left_surjective s).range_comp]

/-- Right multiplication by a dilation preserves `IsScatteringGeodesic`. -/
@[simp]
theorem isScatteringGeodesic_mul_dilation_iff (T₀ : ℝ) (g : PSL(2, ℝ)) (s : ℝ) :
    IsScatteringGeodesic T₀ (g * ↑(Matrix.SpecialLinearGroup.dilation s)) ↔
      IsScatteringGeodesic T₀ g := by
  simp only [isScatteringGeodesic_def, modularGeodesic_mul_dilation, eventually_atTop,
    eventually_atBot]
  exact ⟨fun ⟨⟨M, hM⟩, ⟨m, hm⟩⟩ ↦
      ⟨⟨s + M, fun t ht ↦ by simpa [add_sub_cancel] using hM (t - s) (by linarith)⟩,
        ⟨s + m, fun t ht ↦ by simpa [add_sub_cancel] using hm (t - s) (by linarith)⟩⟩,
    fun ⟨⟨M, hM⟩, ⟨m, hm⟩⟩ ↦
      ⟨⟨M - s, fun t ht ↦ hM (s + t) (by linarith)⟩,
        ⟨m - s, fun t ht ↦ hm (s + t) (by linarith)⟩⟩⟩

private lemma bdd_compactCore_times {T₀ : ℝ} {g : PSL(2, ℝ)}
    (hg : IsScatteringGeodesic T₀ g) :
    BddAbove {t : ℝ | modularGeodesic g t ∈ compactCore T₀} ∧
      BddBelow {t : ℝ | modularGeodesic g t ∈ compactCore T₀} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hg.1
  obtain ⟨m, hm⟩ := eventually_atBot.mp hg.2
  refine ⟨⟨M, fun t ht ↦ ?_⟩, ⟨m, fun t ht ↦ ?_⟩⟩
  · by_contra hlt; push Not at hlt
    exact Set.disjoint_left.mp (disjoint_compactCore_cuspNeighborhood T₀) ht (hM t hlt.le)
  · by_contra hlt; push Not at hlt
    exact Set.disjoint_left.mp (disjoint_compactCore_cuspNeighborhood T₀) ht (hm t hlt.le)

/-- Right multiplication by a dilation leaves the sojourn time of a scattering geodesic
invariant. -/
theorem sojournTime_mul_dilation {T₀ : ℝ} {g : PSL(2, ℝ)} (hg : IsScatteringGeodesic T₀ g)
    (s : ℝ) :
    sojournTime T₀ (g * ↑(Matrix.SpecialLinearGroup.dilation s)) = sojournTime T₀ g := by
  let A : Set ℝ := {t : ℝ | modularGeodesic g t ∈ compactCore T₀}
  have hset : {t : ℝ | modularGeodesic (g * ↑(Matrix.SpecialLinearGroup.dilation s)) t ∈
      compactCore T₀} = (fun u ↦ u - s) '' A := by
    ext t
    simp only [mem_ofPred_eq, modularGeodesic_mul_dilation, mem_image, A]
    exact ⟨fun ht ↦ ⟨s + t, ht, by ring⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  rw [sojournTime_def, sojournTime_def, hset]
  change sSup ((fun u ↦ u - s) '' A) - sInf ((fun u ↦ u - s) '' A) = sSup A - sInf A
  by_cases hne : A.Nonempty
  · obtain ⟨hba, hbb⟩ := bdd_compactCore_times hg
    have hne' : ((fun u ↦ u - s) '' A).Nonempty := hne.image _
    have hba' : BddAbove ((fun u ↦ u - s) '' A) := by
      obtain ⟨M, hM⟩ := hba; exact ⟨M - s, by rintro _ ⟨u, hu, rfl⟩; linarith [hM hu]⟩
    have hbb' : BddBelow ((fun u ↦ u - s) '' A) := by
      obtain ⟨m, hm⟩ := hbb; exact ⟨m - s, by rintro _ ⟨u, hu, rfl⟩; linarith [hm hu]⟩
    have hsup : sSup ((fun u ↦ u - s) '' A) = sSup A - s := le_antisymm
      (csSup_le hne' (by rintro _ ⟨u, hu, rfl⟩; linarith [le_csSup hba hu]))
      (sub_le_iff_le_add.mpr (csSup_le hne fun u hu ↦
        by linarith [le_csSup hba' (mem_image_of_mem (fun x ↦ x - s) hu)]))
    have hinf : sInf ((fun u ↦ u - s) '' A) = sInf A - s := le_antisymm
      (le_sub_iff_add_le.mpr (le_csInf hne fun u hu ↦
        by linarith [csInf_le hbb' (mem_image_of_mem (fun x ↦ x - s) hu)]))
      (le_csInf hne' (by rintro _ ⟨u, hu, rfl⟩; linarith [csInf_le hbb hu]))
    rw [hsup, hinf]; ring
  · rw [not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Right multiplication by `pslS` reverses the time parameter of `modularGeodesic`. -/
@[simp]
theorem modularGeodesic_mul_pslS (g : PSL(2, ℝ)) (t : ℝ) :
    modularGeodesic (g * pslS) t = modularGeodesic g (-t) := by
  rw [modularGeodesic_def, modularGeodesic_def, geodesicLine_mul_pslS]

/-- Right multiplication by `pslS` leaves `modularGeodesicImage` invariant. -/
@[simp]
theorem modularGeodesicImage_mul_pslS (g : PSL(2, ℝ)) :
    modularGeodesicImage (g * pslS) = modularGeodesicImage g := by
  rw [modularGeodesicImage_def, modularGeodesicImage_def]
  have h : modularGeodesic (g * pslS) = modularGeodesic g ∘ Neg.neg :=
    funext (modularGeodesic_mul_pslS g)
  rw [h, neg_surjective.range_comp]

/-- Right multiplication by `pslS` preserves `IsScatteringGeodesic`. -/
@[simp]
theorem isScatteringGeodesic_mul_pslS_iff (T₀ : ℝ) (g : PSL(2, ℝ)) :
    IsScatteringGeodesic T₀ (g * pslS) ↔ IsScatteringGeodesic T₀ g := by
  simp only [isScatteringGeodesic_def, modularGeodesic_mul_pslS, eventually_atTop, eventually_atBot]
  exact ⟨fun ⟨⟨M, hM⟩, ⟨m, hm⟩⟩ ↦
      ⟨⟨-m, fun t ht ↦ by simpa using hm (-t) (by linarith)⟩,
        ⟨-M, fun t ht ↦ by simpa using hM (-t) (by linarith)⟩⟩,
    fun ⟨⟨M, hM⟩, ⟨m, hm⟩⟩ ↦
      ⟨⟨-m, fun t ht ↦ hm (-t) (by linarith)⟩,
        ⟨-M, fun t ht ↦ hM (-t) (by linarith)⟩⟩⟩

/-- Right multiplication by `pslS` leaves `sojournTime` invariant. -/
@[simp]
theorem sojournTime_mul_pslS (T₀ : ℝ) (g : PSL(2, ℝ)) :
    sojournTime T₀ (g * pslS) = sojournTime T₀ g := by
  let A : Set ℝ := {t : ℝ | modularGeodesic g t ∈ compactCore T₀}
  have hset : {t : ℝ | modularGeodesic (g * pslS) t ∈ compactCore T₀} = -A := by
    ext t; simp [A]
  have hinf : sInf (-A) = -sSup A := by
    have h := Real.sSup_neg (-A); rw [neg_neg] at h; linarith
  rw [sojournTime_def, sojournTime_def, hset, Real.sSup_neg, hinf]; ring

/-! ### Equivalence of Projected Geodesics and Criterion for Vertical Geodesics -/

private lemma exists_mul_dilation_or_pslS_of_range_geodesicLine_eq {g₁ g₂ : PSL(2, ℝ)}
    (h : Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂)) :
    ∃ s : ℝ, g₁ = g₂ * ↑(Matrix.SpecialLinearGroup.dilation s) ∨
      g₁ = g₂ * ↑(Matrix.SpecialLinearGroup.dilation s) * pslS := by
  obtain ⟨s₀, hs₀⟩ : geodesicLine g₁ 0 ∈ Set.range (geodesicLine g₂) := h ▸ ⟨0, rfl⟩
  obtain ⟨s₁, hs₁⟩ : geodesicLine g₁ 1 ∈ Set.range (geodesicLine g₂) := h ▸ ⟨1, rfl⟩
  have hne : geodesicLine g₁ 0 ≠ geodesicLine g₁ 1 := (geodesicLine_injective g₁).ne zero_ne_one
  have hdist1 : dist (geodesicLine g₁ 0) (geodesicLine g₁ 1) = 1 := by
    rw [dist_geodesicLine]; norm_num
  have habs : |s₁ - s₀| = 1 := by
    rw [← dist_geodesicLine g₂ s₁ s₀, hs₁, hs₀, dist_comm, hdist1]
  have hgb₁ := eq_geodesicBetween_of_geodesicLine_eq hne rfl (by rw [hdist1])
  refine ⟨s₀, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq habs with hplus | hminus
  · left
    refine hgb₁.trans (eq_geodesicBetween_of_geodesicLine_eq
      (g := g₂ * ↑(Matrix.SpecialLinearGroup.dilation s₀)) hne
      (by rw [geodesicLine_mul_dilation, add_zero, hs₀])
      (by rw [hdist1, geodesicLine_mul_dilation, show s₀ + 1 = s₁ by linarith, hs₁])).symm
  · right
    refine hgb₁.trans (eq_geodesicBetween_of_geodesicLine_eq
      (g := g₂ * ↑(Matrix.SpecialLinearGroup.dilation s₀) * pslS) hne
      (by rw [geodesicLine_mul_pslS, neg_zero, geodesicLine_mul_dilation, add_zero, hs₀])
      (by rw [hdist1, geodesicLine_mul_pslS, geodesicLine_mul_dilation,
        show s₀ + -1 = s₁ by linarith, hs₁])).symm

/-- Two geodesic lines in $\mathbb{H}$ project onto the same subset of $\mathcal{M}$ if and only
if one is an $\mathrm{SL}_2(\mathbb{Z})$-translate of the other. -/
theorem modularGeodesicImage_eq_iff {g₁ g₂ : PSL(2, ℝ)} :
    modularGeodesicImage g₁ = modularGeodesicImage g₂ ↔
      ∃ h : SL(2, ℤ), sl2zToPSL2R h • Set.range (geodesicLine g₁) =
        Set.range (geodesicLine g₂) := by
  constructor
  · intro heq
    by_contra hnone; push Not at hnone
    let E : SL(2, ℤ) → Set ℝ :=
      fun h ↦ {t : ℝ | h • geodesicLine g₁ t ∈ Set.range (geodesicLine g₂)}
    have hcov : (Set.univ : Set ℝ) ⊆ ⋃ h : SL(2, ℤ), E h := by
      intro t _
      obtain ⟨s, hs⟩ : modularGeodesic g₁ t ∈ modularGeodesicImage g₂ := heq ▸ ⟨t, rfl⟩
      obtain ⟨h, hh⟩ := modularProj_eq_iff.mp hs.symm
      exact mem_iUnion.mpr ⟨h⁻¹, ⟨s, by rw [← hh, inv_smul_smul]⟩⟩
    have hsub : ∀ h : SL(2, ℤ), (E h).Subsingleton := by
      intro h t₁ ht₁ t₂ ht₂
      by_contra hne
      have hne' : h • geodesicLine g₁ t₁ ≠ h • geodesicLine g₁ t₂ :=
        (MulAction.injective h).ne ((geodesicLine_injective g₁).ne hne)
      have h1 : h • geodesicLine g₁ t₁ ∈ Set.range (geodesicLine (sl2zToPSL2R h * g₁)) :=
        ⟨t₁, by rw [← smul_geodesicLine, UpperHalfPlane.sl2zToPSL2R_smul]⟩
      have h2 : h • geodesicLine g₁ t₂ ∈ Set.range (geodesicLine (sl2zToPSL2R h * g₁)) :=
        ⟨t₂, by rw [← smul_geodesicLine, UpperHalfPlane.sl2zToPSL2R_smul]⟩
      have hr := range_geodesicLine_eq_of_mem hne' h1 h2 ht₁ ht₂
      rw [← smul_range_geodesicLine] at hr
      exact hnone h hr
    exact Cardinal.not_countable_real
      ((Set.countable_iUnion fun h ↦ (hsub h).countable).mono hcov)
  · rintro ⟨h, hh⟩
    rw [smul_range_geodesicLine] at hh
    obtain ⟨s, hs | hs⟩ := exists_mul_dilation_or_pslS_of_range_geodesicLine_eq hh
    · rw [← modularGeodesicImage_sl2z_mul h g₁, hs, modularGeodesicImage_mul_dilation]
    · rw [← modularGeodesicImage_sl2z_mul h g₁, hs, modularGeodesicImage_mul_pslS,
        modularGeodesicImage_mul_dilation]

/-- Whether a geodesic is scattering depends only on its projected image in $\mathcal{M}$. -/
theorem isScatteringGeodesic_iff_of_modularGeodesicImage_eq {T₀ : ℝ} {g₁ g₂ : PSL(2, ℝ)}
    (heq : modularGeodesicImage g₁ = modularGeodesicImage g₂) :
    IsScatteringGeodesic T₀ g₁ ↔ IsScatteringGeodesic T₀ g₂ := by
  obtain ⟨h, hh⟩ := modularGeodesicImage_eq_iff.mp heq
  rw [smul_range_geodesicLine] at hh
  obtain ⟨s, hs | hs⟩ := exists_mul_dilation_or_pslS_of_range_geodesicLine_eq hh
  · rw [← isScatteringGeodesic_sl2z_mul_iff T₀ h g₁, hs, isScatteringGeodesic_mul_dilation_iff]
  · rw [← isScatteringGeodesic_sl2z_mul_iff T₀ h g₁, hs, isScatteringGeodesic_mul_pslS_iff,
      isScatteringGeodesic_mul_dilation_iff]

/-- The sojourn time of a scattering geodesic depends only on its projected image in
$\mathcal{M}$. -/
theorem sojournTime_eq_of_modularGeodesicImage_eq {T₀ : ℝ} {g₁ g₂ : PSL(2, ℝ)}
    (hg : IsScatteringGeodesic T₀ g₁) (heq : modularGeodesicImage g₁ = modularGeodesicImage g₂) :
    sojournTime T₀ g₁ = sojournTime T₀ g₂ := by
  have hg₂ := (isScatteringGeodesic_iff_of_modularGeodesicImage_eq heq).mp hg
  obtain ⟨h, hh⟩ := modularGeodesicImage_eq_iff.mp heq
  rw [smul_range_geodesicLine] at hh
  obtain ⟨s, hs | hs⟩ := exists_mul_dilation_or_pslS_of_range_geodesicLine_eq hh
  · rw [← sojournTime_sl2z_mul T₀ h g₁, hs, sojournTime_mul_dilation hg₂ s]
  · rw [← sojournTime_sl2z_mul T₀ h g₁, hs, sojournTime_mul_pslS,
      sojournTime_mul_dilation hg₂ s]

private lemma sl2zToPSL2R_smul_coe_eq_infty_iff (h : SL(2, ℤ)) (x : ℝ) :
    sl2zToPSL2R h • (x : OnePoint ℝ) = ∞ ↔ (h 1 0 : ℝ) * x + (h 1 1 : ℝ) = 0 := by
  rw [sl2zToPSL2R_apply, OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]; simp

private lemma sl2zToPSL2R_smul_infty_eq_coe_iff (h : SL(2, ℤ)) (x : ℝ) :
    sl2zToPSL2R h • (∞ : OnePoint ℝ) = (x : OnePoint ℝ) ↔
      h 1 0 ≠ 0 ∧ (h 0 0 : ℝ) = x * (h 1 0 : ℝ) := by
  rw [sl2zToPSL2R_apply, mk_smul_infty_eq_coe_iff]; simp [Int.cast_eq_zero]

private lemma eq_and_dvd_of_sl2z_swap_endpoints {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop₁ : Nat.Coprime p₁ q₁) (hcop₂ : Nat.Coprime p₂ q₂)
    {h : SL(2, ℤ)}
    (hinf : sl2zToPSL2R h • (∞ : OnePoint ℝ) = (((p₂ : ℝ) / (q₂ : ℝ)) : OnePoint ℝ))
    (h0 : sl2zToPSL2R h • (((p₁ : ℝ) / (q₁ : ℝ)) : OnePoint ℝ) = ∞) :
    q₁ = q₂ ∧ q₁ ∣ p₁ * p₂ + 1 := by
  have hq₁R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₂R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, ha_eq⟩ := (sl2zToPSL2R_smul_infty_eq_coe_iff h _).mp hinf
  have hd_eq := (sl2zToPSL2R_smul_coe_eq_infty_iff h _).mp h0
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using h.det_coe
  have ha_int : h 0 0 * (q₂ : ℤ) = (p₂ : ℤ) * h 1 0 := by
    have haR : (h 0 0 : ℝ) * (q₂ : ℝ) = (p₂ : ℝ) * (h 1 0 : ℝ) := by
      field_simp [hq₂R] at ha_eq ⊢; linarith
    exact_mod_cast haR
  have hd_int : (-h 1 1) * (q₁ : ℤ) = (p₁ : ℤ) * h 1 0 := by
    have hdR : (-(h 1 1 : ℝ)) * (q₁ : ℝ) = (p₁ : ℝ) * (h 1 0 : ℝ) := by
      field_simp [hq₁R] at hd_eq ⊢; linarith
    exact_mod_cast hdR
  have hcop_ac : IsCoprime (h 0 0) (h 1 0) := ⟨h 1 1, -h 0 1, by linear_combination hdet⟩
  have hcop_dc : IsCoprime (-h 1 1) (h 1 0) := ⟨-h 0 0, -h 0 1, by linear_combination hdet⟩
  have hq₁_eq : (h 1 0).natAbs = q₁ := Nat.dvd_antisymm
    (Int.dvd_natCast.mp (hcop_dc.symm.dvd_of_dvd_mul_left ⟨p₁, by linarith⟩))
    (Int.natCast_dvd.mp ((Nat.isCoprime_iff_coprime.mpr hcop₁).symm.dvd_of_dvd_mul_left
      ⟨-h 1 1, by linarith⟩))
  have hq₂_eq : (h 1 0).natAbs = q₂ := Nat.dvd_antisymm
    (Int.dvd_natCast.mp (hcop_ac.symm.dvd_of_dvd_mul_left ⟨p₂, by linarith⟩))
    (Int.natCast_dvd.mp ((Nat.isCoprime_iff_coprime.mpr hcop₂).symm.dvd_of_dvd_mul_left
      ⟨h 0 0, by linarith⟩))
  have hqeq : q₁ = q₂ := hq₁_eq.symm.trans hq₂_eq
  refine ⟨hqeq, ?_⟩
  subst hqeq
  have hq1_neZ : (q₁ : ℤ) ≠ 0 := by omega
  have hdvdZ : (q₁ : ℤ) ∣ (p₁ : ℤ) * (p₂ : ℤ) + 1 := by
    rcases Int.natAbs_eq (h 1 0) with hc | hc
    · rw [hq₁_eq] at hc
      have ha : h 0 0 = (p₂ : ℤ) := mul_right_cancel₀ hq1_neZ (by rw [ha_int, hc, mul_comm])
      have hd : h 1 1 = -(p₁ : ℤ) := by
        have hneg : -h 1 1 = (p₁ : ℤ) := mul_right_cancel₀ hq1_neZ (by rw [hd_int, hc, mul_comm])
        linarith
      exact ⟨-h 0 1, by rw [ha, hd, hc] at hdet; linarith⟩
    · rw [hq₁_eq] at hc
      have ha : h 0 0 = -(p₂ : ℤ) := mul_right_cancel₀ hq1_neZ (by rw [ha_int, hc]; ring)
      have hd : h 1 1 = (p₁ : ℤ) := by
        have hneg : -h 1 1 = -(p₁ : ℤ) := mul_right_cancel₀ hq1_neZ (by rw [hd_int, hc]; ring)
        linarith
      exact ⟨h 0 1, by rw [ha, hd, hc] at hdet; linarith⟩
  exact_mod_cast hdvdZ

private lemma verticalGeodesicImage_eq_iff_reduced {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hp₁' : p₁ < q₁) (hp₂' : p₂ < q₂)
    (hcop₁ : Nat.Coprime p₁ q₁) (hcop₂ : Nat.Coprime p₂ q₂)
    (hne : (p₁ : ℚ) / (q₁ : ℚ) ≠ (p₂ : ℚ) / (q₂ : ℚ)) :
    modularGeodesicImage (verticalGeodesicRep ((p₁ : ℝ) / (q₁ : ℝ))) =
        modularGeodesicImage (verticalGeodesicRep ((p₂ : ℝ) / (q₂ : ℝ))) ↔
      q₁ = q₂ ∧ q₁ ∣ p₁ * p₂ + 1 := by
  set w₁ : ℝ := (p₁ : ℝ) / (q₁ : ℝ)
  set w₂ : ℝ := (p₂ : ℝ) / (q₂ : ℝ)
  have hq₁R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : w₁ ≠ w₂ := fun h ↦ hne <| Rat.cast_injective (α := ℝ) (by push_cast; exact h)
  have hw₁_0 : 0 ≤ w₁ := by positivity
  have hw₂_0 : 0 ≤ w₂ := by positivity
  have hw₁_1 : w₁ < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hp₁')
  have hw₂_1 : w₂ < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hp₂')
  rw [modularGeodesicImage_eq_iff]
  constructor
  · rintro ⟨h, hh⟩
    rw [smul_range_geodesicLine] at hh
    obtain ⟨s, hs | hs⟩ := exists_mul_dilation_or_pslS_of_range_geodesicLine_eq hh
    · have hinf : sl2zToPSL2R h • (∞ : OnePoint ℝ) = ∞ := by
        have h1 := congrArg (fun k : PSL(2, ℝ) ↦ k • (∞ : OnePoint ℝ)) hs
        rw [mul_smul, mul_smul, verticalGeodesicRep_def, verticalGeodesicRep_def,
          upperRightHom_smul_infty, dilation_smul_infty, upperRightHom_smul_infty] at h1
        exact h1
      have h0 : sl2zToPSL2R h • (w₁ : OnePoint ℝ) = (w₂ : OnePoint ℝ) := by
        have h1 := congrArg (fun k : PSL(2, ℝ) ↦ k • ((0 : ℝ) : OnePoint ℝ)) hs
        rw [mul_smul, mul_smul, verticalGeodesicRep_def, verticalGeodesicRep_def,
          upperRightHom_smul_coe, zero_add, dilation_smul_zero, upperRightHom_smul_coe,
          zero_add] at h1
        exact h1
      have hc0 : h 1 0 = 0 := (TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff h).mp hinf
      have htrans : ∃ n : ℤ, sl2zToPSL2R h = upperRightHom (n : ℝ) := by
        rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc0 with hT | hT
        · exact ⟨h 0 1, by conv_lhs => rw [hT]; exact sl2zToPSL2R_T_zpow _⟩
        · exact ⟨-h 0 1, by conv_lhs => rw [hT]; rw [sl2zToPSL2R_neg, sl2zToPSL2R_T_zpow]⟩
      obtain ⟨n, hn⟩ := htrans
      rw [hn, upperRightHom_smul_coe, OnePoint.coe_eq_coe] at h0
      have hn0 : n = 0 := by
        have h1' : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
        have h2' : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
        omega
      rw [hn0, Int.cast_zero, add_zero] at h0
      exact absurd h0 hw_ne
    · have hinf : sl2zToPSL2R h • (∞ : OnePoint ℝ) = (w₂ : OnePoint ℝ) := by
        have h1 := congrArg (fun k : PSL(2, ℝ) ↦ k • (∞ : OnePoint ℝ)) hs
        rw [mul_smul, mul_smul, mul_smul, verticalGeodesicRep_def, verticalGeodesicRep_def,
          upperRightHom_smul_infty, pslS_smul_infty, dilation_smul_zero, upperRightHom_smul_coe,
          zero_add] at h1
        exact h1
      have h0 : sl2zToPSL2R h • (w₁ : OnePoint ℝ) = ∞ := by
        have h1 := congrArg (fun k : PSL(2, ℝ) ↦ k • ((0 : ℝ) : OnePoint ℝ)) hs
        rw [mul_smul, mul_smul, mul_smul, verticalGeodesicRep_def, verticalGeodesicRep_def,
          upperRightHom_smul_coe, zero_add, pslS_smul_zero, dilation_smul_infty,
          upperRightHom_smul_infty] at h1
        exact h1
      exact eq_and_dvd_of_sl2z_swap_endpoints hq₁ hq₂ hcop₁ hcop₂ hinf h0
  · rintro ⟨rfl, ⟨k, hk⟩⟩
    let h : SL(2, ℤ) :=
      ⟨Matrix.of ![![(p₂ : ℤ), -(k : ℤ)], ![(q₁ : ℤ), -(p₁ : ℤ)]], by
        rw [Matrix.det_fin_two_of]
        have hkZ : (p₁ : ℤ) * (p₂ : ℤ) + 1 = (q₁ : ℤ) * (k : ℤ) := by exact_mod_cast hk
        linarith⟩
    have hinf : sl2zToPSL2R h • (∞ : OnePoint ℝ) = (w₂ : OnePoint ℝ) := by
      rw [sl2zToPSL2R_smul_infty_eq_coe_iff]
      refine ⟨by change (q₁ : ℤ) ≠ 0; omega, ?_⟩
      simp only [h, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_natCast]
      dsimp only [w₂]; field_simp [hq₁R]
    have h0 : sl2zToPSL2R h • (w₁ : OnePoint ℝ) = ∞ := by
      rw [sl2zToPSL2R_smul_coe_eq_infty_iff]
      simp only [h, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_neg]
      dsimp only [w₁]; field_simp [hq₁R]; ring
    have heq0 : (sl2zToPSL2R h * verticalGeodesicRep w₁) • ((0 : ℝ) : OnePoint ℝ) =
        (verticalGeodesicRep w₂ * pslS) • ((0 : ℝ) : OnePoint ℝ) := by
      rw [mul_smul, mul_smul, verticalGeodesicRep_def, verticalGeodesicRep_def,
        upperRightHom_smul_coe, zero_add, h0, pslS_smul_zero, upperRightHom_smul_infty]
    have heq1 : (sl2zToPSL2R h * verticalGeodesicRep w₁) • (∞ : OnePoint ℝ) =
        (verticalGeodesicRep w₂ * pslS) • (∞ : OnePoint ℝ) := by
      rw [mul_smul, mul_smul, verticalGeodesicRep_def, verticalGeodesicRep_def,
        upperRightHom_smul_infty, hinf, pslS_smul_infty, upperRightHom_smul_coe, zero_add]
    obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq heq0 heq1
    refine ⟨h, ?_⟩
    rw [smul_range_geodesicLine]
    have hrange := congrArg (fun g : PSL(2, ℝ) ↦ Set.range (geodesicLine g)) hs
    rw [range_geodesicLine_mul_pslS, range_geodesicLine_mul_dilation] at hrange
    exact hrange.symm

/-- Given distinct reduced rationals $w_i = p_i / q_i \in (0, 1)$ with $q_i \ge 2$ and
$p_i \in I_{q_i}$ (so $1 \le p_i < q_i$ and $\gcd(p_i, q_i) = 1$), the upward vertical geodesics
from $w_1$ and $w_2$ to $i\infty$ project onto the same geodesic in $\mathcal{M}$ if and only if
$q_1 = q_2$ and $q_1 \mid p_1 p_2 + 1$. -/
theorem prop_scateq {p₁ q₁ p₂ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    (hp₁ : p₁ ∈ coprimeResidues q₁) (hp₂ : p₂ ∈ coprimeResidues q₂)
    (hne : (p₁ : ℚ) / (q₁ : ℚ) ≠ (p₂ : ℚ) / (q₂ : ℚ)) :
    modularGeodesicImage (verticalGeodesicRep ((p₁ : ℝ) / (q₁ : ℝ))) =
        modularGeodesicImage (verticalGeodesicRep ((p₂ : ℝ) / (q₂ : ℝ))) ↔
      q₁ = q₂ ∧ q₁ ∣ p₁ * p₂ + 1 := by
  rcases mem_coprimeResidues_iff.mp hp₁ with ⟨_, hp₁', hcop₁⟩
  rcases mem_coprimeResidues_iff.mp hp₂ with ⟨_, hp₂', hcop₂⟩
  exact verticalGeodesicImage_eq_iff_reduced (le_trans one_le_two hq₁) (le_trans one_le_two hq₂)
    hp₁' hp₂' hcop₁ hcop₂ hne

/-- The vertical geodesic at $0$ is distinct in $\mathcal{M}$ from every vertical geodesic at a
reduced rational $p / q \in (0, 1)$ with $q \ge 2$ and $p \in I_q$. -/
theorem modularGeodesicImage_verticalGeodesicRep_zero_ne {p q : ℕ} (hq : 2 ≤ q)
    (hp : p ∈ coprimeResidues q) :
    modularGeodesicImage (verticalGeodesicRep 0) ≠
      modularGeodesicImage (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) := by
  rcases mem_coprimeResidues_iff.mp hp with ⟨hp1, hp', hcop⟩
  have hne : ((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) ≠ (p : ℚ) / (q : ℚ) := by
    have hpos : (0 : ℚ) < (p : ℚ) / (q : ℚ) := by positivity
    simpa using hpos.ne
  have h := verticalGeodesicImage_eq_iff_reduced (p₁ := 0) (q₁ := 1) (p₂ := p) (q₂ := q)
    le_rfl (le_trans one_le_two hq) one_pos hp' (Nat.coprime_one_right 0) hcop hne
  intro heq
  simp only [Nat.cast_zero, Nat.cast_one, zero_div] at h
  have h1 := (h.mp heq).1
  omega

/-! ### Cusp Characterization of Scattering Geodesics and Exact Sojourn Time -/

/-- A point of the ideal boundary `OnePoint ℝ` is a modular cusp if it is `∞` or a rational real
number. -/
def IsModularCusp (x : OnePoint ℝ) : Prop :=
  x = ∞ ∨ ∃ r : ℚ, x = ((r : ℝ) : OnePoint ℝ)

/-- Definitional unfolding of `IsModularCusp`. -/
lemma isModularCusp_def (x : OnePoint ℝ) :
    IsModularCusp x ↔ x = ∞ ∨ ∃ r : ℚ, x = ((r : ℝ) : OnePoint ℝ) := Iff.rfl

/-- Modular cusps are precisely the elements of the $\mathrm{SL}_2(\mathbb{Z})$-orbit of `∞`. -/
theorem isModularCusp_iff_exists_sl2z (x : OnePoint ℝ) :
    IsModularCusp x ↔ ∃ γ : SL(2, ℤ), sl2zToPSL2R γ • (∞ : OnePoint ℝ) = x := by
  constructor
  · rintro (rfl | ⟨r, rfl⟩)
    · exact ⟨1, by simp⟩
    · have hcop : IsCoprime r.num (r.den : ℤ) := by
        have h1 : IsCoprime (r.num.natAbs : ℤ) (r.den : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr r.reduced
        rcases Int.natAbs_eq r.num with h | h
        · rwa [← h] at h1
        · have h2 := h1.neg_left
          have hr : -(r.num.natAbs : ℤ) = r.num := by linarith
          rwa [hr] at h2
      obtain ⟨u, v, huv⟩ := hcop
      let γ : SL(2, ℤ) :=
        ⟨Matrix.of ![![r.num, -v], ![(r.den : ℤ), u]], by rw [Matrix.det_fin_two_of]; linarith⟩
      refine ⟨γ, ?_⟩
      rw [sl2zToPSL2R_smul_infty_eq_coe_iff]
      have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      refine ⟨by change (r.den : ℤ) ≠ 0; exact_mod_cast r.den_nz, ?_⟩
      change (r.num : ℝ) = (r : ℝ) * (r.den : ℝ)
      rw [Rat.cast_def, div_mul_cancel₀ _ hden]
  · rintro ⟨γ, rfl⟩
    by_cases hc : γ 1 0 = 0
    · exact Or.inl ((TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff γ).mpr hc)
    · refine Or.inr ⟨(γ 0 0 : ℚ) / (γ 1 0 : ℚ), ?_⟩
      rw [sl2zToPSL2R_smul_infty_eq_coe_iff]
      refine ⟨hc, ?_⟩
      push_cast
      rw [div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hc)]

private lemma smul_inftyHoroball_eq_of_smul_infty_eq {T₀ : ℝ} {γ₁ γ₂ : SL(2, ℤ)}
    (h : sl2zToPSL2R γ₁ • (∞ : OnePoint ℝ) = sl2zToPSL2R γ₂ • ∞) :
    γ₁ • ModularGroup.inftyHoroball T₀ = γ₂ • ModularGroup.inftyHoroball T₀ := by
  have hc : (γ₂⁻¹ * γ₁) 1 0 = 0 := by
    rw [← TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff, map_mul, map_inv, mul_smul,
      inv_smul_eq_iff, h]
  have him : ∀ z : ℍ, ((γ₂⁻¹ * γ₁) • z).im = z.im := fun z ↦ by
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with hT | hT
    · rw [hT, modular_T_zpow_smul, vadd_im]
    · rw [hT, ModularGroup.SL_neg_smul, modular_T_zpow_smul, vadd_im]
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem,
    ModularGroup.mem_inftyHoroball_iff, ModularGroup.mem_inftyHoroball_iff]
  have h1 : (γ₂⁻¹ • z).im = (γ₁⁻¹ • z).im := by
    have h2 := him (γ₁⁻¹ • z); rwa [mul_smul, smul_inv_smul] at h2
  rw [h1]

private lemma disjoint_smul_inftyHoroball {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {γ₁ γ₂ : SL(2, ℤ)}
    (hne : sl2zToPSL2R γ₁ • (∞ : OnePoint ℝ) ≠ sl2zToPSL2R γ₂ • ∞) :
    Disjoint (γ₁ • ModularGroup.inftyHoroball T₀) (γ₂ • ModularGroup.inftyHoroball T₀) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [Set.mem_smul_set_iff_inv_smul_mem, ModularGroup.mem_inftyHoroball_iff] at hz₁ hz₂
  have hc : (γ₂⁻¹ * γ₁) 1 0 = 0 :=
    ModularGroup.c_eq_zero_of_one_lt_im_of_one_le_im_smul (lt_of_le_of_lt hT₀ hz₁)
      (by rw [mul_smul, smul_inv_smul]; exact hT₀.trans hz₂.le)
  apply hne
  have hinf := (TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff (γ₂⁻¹ * γ₁)).mpr hc
  rwa [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at hinf

private lemma smul_infty_eq_infty_of_eventually_im_gt {T₀ : ℝ} (hT₀ : 0 < T₀) {k : PSL(2, ℝ)}
    {M : ℝ} (hM : ∀ t ≥ M, T₀ < (geodesicLine k t).im) :
    k • (∞ : OnePoint ℝ) = ∞ := by
  induction k using QuotientGroup.induction_on with
  | H A =>
    rw [mk_smul_infty_eq_infty_iff]
    by_contra hc
    have hpos : 0 < (A 1 0) ^ 2 * T₀ := mul_pos (sq_pos_of_ne_zero hc) hT₀
    let t : ℝ := max M (Real.log (1 / ((A 1 0) ^ 2 * T₀)) + 1)
    have hlt_exp : 1 / ((A 1 0) ^ 2 * T₀) < Real.exp t := by
      have h1 := Real.exp_lt_exp.mpr
        (lt_of_lt_of_le (lt_add_one _) (le_max_right M (Real.log (1 / ((A 1 0) ^ 2 * T₀)) + 1)))
      rwa [Real.exp_log (div_pos one_pos hpos)] at h1
    have him_gt : T₀ < (geodesicLine (A : PSL(2, ℝ)) t).im := hM t (le_max_left _ _)
    have him_eq : (geodesicLine (A : PSL(2, ℝ)) t).im =
        Real.exp t / ((A 1 1) ^ 2 + (A 1 0 * Real.exp t) ^ 2) := by
      rw [geodesicLine_def, UpperHalfPlane.pslMk_smul]
      have h1 : (A • UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t)).im =
          Real.exp t / Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ A)
            (UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t))) := by
        have h2 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ A)
          (UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t))
        rw [Matrix.SpecialLinearGroup.mapGL_smul] at h2
        simpa [Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h2
      rw [h1]
      congr 1
      have hden_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ A)
          (UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t)) =
          (A 1 0 : ℂ) * (UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t) : ℍ) + A 1 1 := by
        simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      rw [hden_eq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.mul_im, mul_zero, zero_mul, sub_zero, zero_add, add_zero]
      ring
    have hden_pos : 0 < (A 1 1) ^ 2 + (A 1 0 * Real.exp t) ^ 2 := by
      have : 0 < (A 1 0 * Real.exp t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc (Real.exp_ne_zero t))
      linarith [sq_nonneg (A 1 1)]
    rw [him_eq, lt_div_iff₀ hden_pos] at him_gt
    have hbound : 1 < (A 1 0) ^ 2 * T₀ * Real.exp t := by
      rwa [div_lt_iff₀ hpos, mul_comm (Real.exp t)] at hlt_exp
    have hbound2 : Real.exp t < T₀ * (A 1 0 * Real.exp t) ^ 2 := by
      have hexp := Real.exp_pos t; nlinarith [sq_nonneg (A 1 0)]
    nlinarith [sq_nonneg (A 1 1)]

private lemma isModularCusp_smul_infty_of_eventually_atTop {T₀ : ℝ} (hT₀ : 1 < T₀) {g : PSL(2, ℝ)}
    (h : ∀ᶠ t in atTop, modularGeodesic g t ∈ cuspNeighborhood T₀) :
    IsModularCusp (g • (∞ : OnePoint ℝ)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  obtain ⟨h₀, hh₀⟩ := modularProj_mem_cuspNeighborhood_iff.mp (hM M le_rfl)
  let γ₀ : SL(2, ℤ) := h₀⁻¹
  have hM_mem : geodesicLine g M ∈ γ₀ • ModularGroup.inftyHoroball T₀ := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, ModularGroup.mem_inftyHoroball_iff]; exact hh₀
  let U : Set ℍ := γ₀ • ModularGroup.inftyHoroball T₀
  let V : Set ℍ :=
    ⋃ (γ : SL(2, ℤ)) (_ : sl2zToPSL2R γ • (∞ : OnePoint ℝ) ≠ sl2zToPSL2R γ₀ • ∞),
      γ • ModularGroup.inftyHoroball T₀
  have hopen_horo : ∀ γ : SL(2, ℤ), IsOpen (γ • ModularGroup.inftyHoroball T₀) := fun γ ↦ by
    have heq : γ • ModularGroup.inftyHoroball T₀ =
        sl2zToPSL2R γ • ModularGroup.inftyHoroball T₀ := by
      ext z; simp [Set.mem_smul_set]
    rw [heq, ModularGroup.inftyHoroball_def]
    exact (isOpen_lt continuous_const UpperHalfPlane.continuous_im).smul (sl2zToPSL2R γ)
  have hUV_disj : Disjoint U V := Set.disjoint_iUnion_right.mpr fun γ ↦
    Set.disjoint_iUnion_right.mpr fun hne ↦ disjoint_smul_inftyHoroball hT₀.le hne.symm
  have hsub : geodesicLine g '' Set.Ici M ⊆ U ∪ V := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h', hh'⟩ := modularProj_mem_cuspNeighborhood_iff.mp (hM t ht)
    have hmem : geodesicLine g t ∈ h'⁻¹ • ModularGroup.inftyHoroball T₀ := by
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, ModularGroup.mem_inftyHoroball_iff]; exact hh'
    by_cases hcusp : sl2zToPSL2R h'⁻¹ • (∞ : OnePoint ℝ) = sl2zToPSL2R γ₀ • ∞
    · left; dsimp only [U]; rw [← smul_inftyHoroball_eq_of_smul_infty_eq hcusp]; exact hmem
    · exact Or.inr (mem_iUnion₂.mpr ⟨h'⁻¹, hcusp, hmem⟩)
  have hconn : IsPreconnected (geodesicLine g '' Set.Ici M) :=
    isPreconnected_Ici.image _ (isometry_geodesicLine g).continuous.continuousOn
  have hSU : geodesicLine g '' Set.Ici M ⊆ U :=
    hconn.subset_left_of_subset_union (hopen_horo γ₀)
      (isOpen_iUnion fun γ ↦ isOpen_iUnion fun _ ↦ hopen_horo γ) hUV_disj hsub
      ⟨geodesicLine g M, ⟨M, le_rfl, rfl⟩, hM_mem⟩
  have hkinf : ((sl2zToPSL2R γ₀)⁻¹ * g) • (∞ : OnePoint ℝ) = ∞ := by
    refine smul_infty_eq_infty_of_eventually_im_gt (zero_lt_one.trans hT₀) (M := M) fun t ht ↦ ?_
    have hmem := hSU ⟨t, ht, rfl⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, ModularGroup.mem_inftyHoroball_iff] at hmem
    rw [← smul_geodesicLine, ← map_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    exact hmem
  rw [isModularCusp_iff_exists_sl2z]
  exact ⟨γ₀, by rw [mul_smul, inv_smul_eq_iff] at hkinf; exact hkinf.symm⟩

private lemma eventually_atTop_of_isModularCusp_smul_infty (T₀ : ℝ) {g : PSL(2, ℝ)}
    (hc : IsModularCusp (g • (∞ : OnePoint ℝ))) :
    ∀ᶠ t in atTop, modularGeodesic g t ∈ cuspNeighborhood T₀ := by
  obtain ⟨γ, hγ⟩ := (isModularCusp_iff_exists_sl2z _).mp hc
  obtain ⟨a, s, has⟩ := exists_eq_upperRightHom_mul_dilation
    (g := (sl2zToPSL2R γ)⁻¹ * g) (by rw [mul_smul, inv_smul_eq_iff, hγ])
  rw [eventually_atTop]
  refine ⟨Real.log (max 1 (T₀ + 1)) - s, fun t ht ↦ ?_⟩
  rw [← modularGeodesic_sl2z_mul γ⁻¹ g t, map_inv, has, modularGeodesic_mul_dilation,
    modularGeodesic_def, modularProj_mem_cuspNeighborhood_iff]
  refine ⟨1, ?_⟩
  rw [one_smul]
  change T₀ < (geodesicLine (verticalGeodesicRep a) (s + t)).im
  rw [im_geodesicLine_verticalGeodesicRep]
  have hexp : max 1 (T₀ + 1) ≤ Real.exp (s + t) := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith [le_max_right (1 : ℝ) (T₀ + 1)]

/-- For $T_0 > 1$, a geodesic lifted by $g \in \mathrm{PSL}_2(\mathbb{R})$ is a scattering
geodesic if and only if both of its ideal endpoints $g \cdot 0$ and $g \cdot \infty$ are modular
cusps. -/
theorem isScatteringGeodesic_iff_cusps {T₀ : ℝ} (hT₀ : 1 < T₀) (g : PSL(2, ℝ)) :
    IsScatteringGeodesic T₀ g ↔
      IsModularCusp (g • ((0 : ℝ) : OnePoint ℝ)) ∧ IsModularCusp (g • (∞ : OnePoint ℝ)) := by
  constructor
  · intro hg
    refine ⟨?_, isModularCusp_smul_infty_of_eventually_atTop hT₀ hg.1⟩
    simpa [mul_smul, pslS_smul_infty] using isModularCusp_smul_infty_of_eventually_atTop hT₀
      ((isScatteringGeodesic_mul_pslS_iff T₀ g).mpr hg).1
  · rintro ⟨h0, h1⟩
    refine ⟨eventually_atTop_of_isModularCusp_smul_infty T₀ h1, ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp <|
      eventually_atTop_of_isModularCusp_smul_infty T₀ (g := g * pslS)
        (by simpa [mul_smul, pslS_smul_infty] using h0)
    exact eventually_atBot.mpr
      ⟨-M, fun t ht ↦ by simpa [modularGeodesic_mul_pslS] using hM (-t) (by linarith)⟩

/-- Every upward vertical geodesic at a rational basepoint $w \in \mathbb{Q}$ is a scattering
geodesic for $T_0 > 1$. -/
theorem isScatteringGeodesic_verticalGeodesicRep_rat {T₀ : ℝ} (hT₀ : 1 < T₀) (w : ℚ) :
    IsScatteringGeodesic T₀ (verticalGeodesicRep (w : ℝ)) := by
  rw [isScatteringGeodesic_iff_cusps hT₀]
  exact ⟨Or.inr ⟨w, by simp [verticalGeodesicRep_def, upperRightHom_smul_coe]⟩,
    Or.inl (by simp [verticalGeodesicRep_def, upperRightHom_smul_infty])⟩

private lemma modularProj_mem_compactCore_of_one_lt_im_le {T₀ : ℝ} {z : ℍ}
    (h1 : 1 < z.im) (h2 : z.im ≤ T₀) : modularProj z ∈ compactCore T₀ := by
  rw [modularProj_mem_compactCore_iff]
  intro h
  rcases le_or_gt 1 (h • z).im with hge | hlt
  · rw [ModularGroup.im_smul_eq_im_of_one_lt_im_of_one_le_im_smul h1 hge]; exact h2
  · linarith

/-- Exact sojourn time formula: for $T_0 > 1$ and reduced rational $p / q$ with $q \ge 1$ and
$\gcd(p, q) = 1$, the vertical geodesic from $p / q$ to $i\infty$ has sojourn time
$2 \log(q T_0)$. -/
theorem sojournTime_verticalGeodesicRep {T₀ : ℝ} (hT₀ : 1 < T₀) {p q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    sojournTime T₀ (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) = 2 * Real.log ((q : ℝ) * T₀) := by
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans hT₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_sq_T₀_pos : 0 < (q : ℝ) ^ 2 * T₀ := by positivity
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).neg_left
  let γ : SL(2, ℤ) :=
    ⟨Matrix.of ![![a, -b], ![(q : ℤ), -(p : ℤ)]], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hγ_im : ∀ t : ℝ,
      (γ • geodesicLine (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) t).im =
        1 / ((q : ℝ) ^ 2 * Real.exp t) := fun t ↦ by
    rw [ModularGroup.im_smul_eq_div_normSq, im_geodesicLine_verticalGeodesicRep]
    have hden : Complex.normSq
        (UpperHalfPlane.denom γ (geodesicLine (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) t)) =
        ((q : ℝ) * Real.exp t) ^ 2 := by
      rw [ModularGroup.denom_apply, Complex.normSq_apply]
      simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_neg, Complex.add_re, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im, Complex.neg_re, Complex.neg_im, Complex.add_im,
        Complex.mul_im, coe_re, coe_im, re_geodesicLine_verticalGeodesicRep,
        im_geodesicLine_verticalGeodesicRep, zero_mul, sub_zero, add_zero]
      have hcancel : (q : ℝ) * ((p : ℝ) / (q : ℝ)) + -(p : ℝ) = 0 := by
        field_simp [hq_pos.ne']; ring
      rw [hcancel]; ring
    rw [hden]; field_simp [hq_pos.ne', Real.exp_ne_zero t]
  let A : Set ℝ :=
    {t : ℝ | modularGeodesic (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) t ∈ compactCore T₀}
  have hmax : IsGreatest A (Real.log T₀) := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [mem_ofPred_eq, modularGeodesic_def]
      refine modularProj_mem_compactCore_of_one_lt_im_le ?_ ?_
      · rw [im_geodesicLine_verticalGeodesicRep, Real.exp_log hT₀_pos]; exact hT₀
      · rw [im_geodesicLine_verticalGeodesicRep, Real.exp_log hT₀_pos]
    · by_contra hgt; push Not at hgt
      have hcusp : modularGeodesic (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) t ∈
          cuspNeighborhood T₀ := by
        rw [modularGeodesic_def, modularProj_mem_cuspNeighborhood_iff]
        refine ⟨1, ?_⟩
        rw [one_smul, im_geodesicLine_verticalGeodesicRep]
        simpa [Real.exp_log hT₀_pos] using Real.exp_lt_exp.mpr hgt
      exact Set.disjoint_left.mp (disjoint_compactCore_cuspNeighborhood T₀) ht hcusp
  have hmin : IsLeast A (-Real.log ((q : ℝ) ^ 2 * T₀)) := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [mem_ofPred_eq, modularGeodesic_def, ← modularProj_smul γ]
      have him_eq : (γ • geodesicLine (verticalGeodesicRep ((p : ℝ) / (q : ℝ)))
            (-Real.log ((q : ℝ) ^ 2 * T₀))).im = T₀ := by
        rw [hγ_im, Real.exp_neg, Real.exp_log hq_sq_T₀_pos]; field_simp [hq_pos.ne', hT₀_pos.ne']
      exact modularProj_mem_compactCore_of_one_lt_im_le (by rw [him_eq]; exact hT₀) him_eq.le
    · by_contra hlt; push Not at hlt
      have hcusp : modularGeodesic (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) t ∈
          cuspNeighborhood T₀ := by
        rw [modularGeodesic_def, modularProj_mem_cuspNeighborhood_iff]
        refine ⟨γ, ?_⟩
        rw [hγ_im, lt_div_iff₀ (by positivity)]
        have hexp : Real.exp t < ((q : ℝ) ^ 2 * T₀)⁻¹ := by
          simpa [Real.exp_neg, Real.exp_log hq_sq_T₀_pos] using Real.exp_lt_exp.mpr hlt
        have h1 := mul_lt_mul_of_pos_left hexp hq_sq_T₀_pos
        rw [mul_inv_cancel₀ hq_sq_T₀_pos.ne'] at h1
        linarith
      exact Set.disjoint_left.mp (disjoint_compactCore_cuspNeighborhood T₀) ht hcusp
  rw [sojournTime_def, show {t : ℝ | modularGeodesic (verticalGeodesicRep ((p : ℝ) / (q : ℝ))) t ∈
    compactCore T₀} = A from rfl, hmax.csSup_eq, hmin.csInf_eq,
    Real.log_mul (pow_ne_zero 2 hq_pos.ne') hT₀_pos.ne', Real.log_pow,
    Real.log_mul hq_pos.ne' hT₀_pos.ne']
  push_cast; ring

/-! ### Bijection $\mathcal{G} \simeq \mathcal{S}$ and Decomposition Theorem -/

/-- The set $\mathcal{S}$ of unoriented scattering geodesics on $\mathcal{M}$ with respect to
truncation height $T_0$. -/
def ScatteringGeodesicSet (T₀ : ℝ) : Set (Set ModularSurface) :=
  {S : Set ModularSurface |
    ∃ g : PSL(2, ℝ), IsScatteringGeodesic T₀ g ∧ modularGeodesicImage g = S}

/-- Definitional unfolding of `ScatteringGeodesicSet`. -/
lemma scatteringGeodesicSet_def (T₀ : ℝ) :
    ScatteringGeodesicSet T₀ =
      {S : Set ModularSurface |
        ∃ g : PSL(2, ℝ), IsScatteringGeodesic T₀ g ∧ modularGeodesicImage g = S} := rfl

/-- Membership characterization for `ScatteringGeodesicSet`. -/
@[simp]
lemma mem_scatteringGeodesicSet_iff {T₀ : ℝ} {S : Set ModularSurface} :
    S ∈ ScatteringGeodesicSet T₀ ↔
      ∃ g : PSL(2, ℝ), IsScatteringGeodesic T₀ g ∧ modularGeodesicImage g = S := Iff.rfl

/-- The well-defined sojourn time $l_\gamma$ of an unoriented scattering geodesic
$\gamma \in \mathcal{S}$. -/
noncomputable def scatteringSojournTime (T₀ : ℝ) (S : ScatteringGeodesicSet T₀) : ℝ :=
  sojournTime T₀ (Classical.choose S.2)

/-- Definitional unfolding of `scatteringSojournTime`. -/
lemma scatteringSojournTime_def (T₀ : ℝ) (S : ScatteringGeodesicSet T₀) :
    scatteringSojournTime T₀ S = sojournTime T₀ (Classical.choose S.2) := rfl

/-- The sojourn time of an unoriented scattering geodesic agrees with `sojournTime` on any
unit-speed lift $g \in \mathrm{PSL}_2(\mathbb{R})$. -/
theorem scatteringSojournTime_eq {T₀ : ℝ} {S : ScatteringGeodesicSet T₀} {g : PSL(2, ℝ)}
    (hg : modularGeodesicImage g = S.1) :
    scatteringSojournTime T₀ S = sojournTime T₀ g := by
  have hspec := Classical.choose_spec S.2
  exact sojournTime_eq_of_modularGeodesicImage_eq hspec.1 (hspec.2.trans hg.symm)

/-- The unoriented geodesic in $\mathcal{M}$ obtained by projecting the upward vertical geodesic
from $w \in \mathbb{Q}$ to $i\infty$. -/
noncomputable def rationalScatteringGeodesic (w : ℚ) : Set ModularSurface :=
  modularGeodesicImage (verticalGeodesicRep (w : ℝ))

/-- Definitional unfolding of `rationalScatteringGeodesic`. -/
lemma rationalScatteringGeodesic_def (w : ℚ) :
    rationalScatteringGeodesic w = modularGeodesicImage (verticalGeodesicRep (w : ℝ)) := rfl

private lemma mem_rationalClass_repr {q : ℕ} (hq : 1 ≤ q) {w : ℚ} (hw : w ∈ rationalClass q) :
    ∃ p : ℕ, p < q ∧ Nat.Coprime p q ∧ w = (p : ℚ) / (q : ℚ) ∧
      (2 ≤ q → p ∈ coprimeResidues q ∧ p ≤ negOneInv q p) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [rationalClass_def, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
    exact ⟨0, one_pos, Nat.coprime_one_right 0, by simp [hw], fun h ↦ by omega⟩
  · have hq0 : q ≠ 0 := by omega
    have hq1 : q ≠ 1 := by omega
    rw [rationalClass_def, ite_eq_right (fun h ↦ absurd h hq0),
      ite_eq_right (fun h ↦ absurd h hq1), Finset.mem_image] at hw
    rcases hw with ⟨p, hp, rfl⟩
    rcases Finset.mem_union.mp hp with hp_min | hp_sq
    · rw [minPairedResidues_def, Finset.mem_filter] at hp_min
      rcases mem_coprimeResidues_iff.mp hp_min.1 with ⟨_, hlt, hcop⟩
      exact ⟨p, hlt, hcop, rfl, fun _ ↦ ⟨hp_min.1, hp_min.2.le⟩⟩
    · have hcop_mem := negOneSqResidues_subset_coprimeResidues q hp_sq
      rcases mem_coprimeResidues_iff.mp hcop_mem with ⟨_, hlt, hcop⟩
      have hself := (negOneInv_eq_self_iff (by omega) hcop_mem).mpr hp_sq
      exact ⟨p, hlt, hcop, rfl, fun _ ↦ ⟨hcop_mem, hself.symm.le⟩⟩

/-- Distinct rationals in $\mathcal{G}$ project to distinct geodesics in $\mathcal{M}$. -/
theorem injOn_rationalScatteringGeodesic :
    Set.InjOn rationalScatteringGeodesic scatteringRationals := by
  intro w₁ hw₁ w₂ hw₂ heq
  by_contra hne
  rw [scatteringRationals_def, mem_iUnion] at hw₁ hw₂
  obtain ⟨⟨q₁, hq₁⟩, hw₁'⟩ := hw₁
  obtain ⟨⟨q₂, hq₂⟩, hw₂'⟩ := hw₂
  obtain ⟨p₁, hp₁', hcop₁, hw₁_eq, hmin₁⟩ := mem_rationalClass_repr hq₁ hw₁'
  obtain ⟨p₂, hp₂', hcop₂, hw₂_eq, hmin₂⟩ := mem_rationalClass_repr hq₂ hw₂'
  rw [rationalScatteringGeodesic_def, rationalScatteringGeodesic_def, hw₁_eq, hw₂_eq] at heq
  push_cast at heq
  have hne' : (p₁ : ℚ) / (q₁ : ℚ) ≠ (p₂ : ℚ) / (q₂ : ℚ) := by rwa [← hw₁_eq, ← hw₂_eq]
  obtain ⟨hqeq, hdvd⟩ := (verticalGeodesicImage_eq_iff_reduced hq₁ hq₂ hp₁' hp₂' hcop₁ hcop₂
    hne').mp heq
  subst hqeq
  rcases eq_or_lt_of_le hq₁ with rfl | hq2
  · have hp₁0 : p₁ = 0 := by omega
    have hp₂0 : p₂ = 0 := by omega
    exact hne' (by rw [hp₁0, hp₂0])
  · have hq2' : 2 ≤ q₁ := by omega
    obtain ⟨hcop₁_mem, hle₁⟩ := hmin₁ hq2'
    obtain ⟨hcop₂_mem, hle₂⟩ := hmin₂ hq2'
    have hp₂_inv : p₂ = negOneInv q₁ p₁ := eq_negOneInv_of_dvd hq2' hcop₁_mem hp₂' hdvd
    have hp₁_inv : p₁ = negOneInv q₁ p₂ := by rw [hp₂_inv, negOneInv_involutive hq2' hcop₁_mem]
    exact hne' (by rw [show p₁ = p₂ by omega])

private lemma exists_mem_scatteringRationals_of_Ico {r' : ℚ} (hr'_0 : 0 ≤ r') (hr'_1 : r' < 1) :
    ∃ w : ℚ, w ∈ scatteringRationals ∧
      rationalScatteringGeodesic w = modularGeodesicImage (verticalGeodesicRep (r' : ℝ)) := by
  let q : ℕ := r'.den
  have hq : 1 ≤ q := r'.pos
  have hnum_nonneg : 0 ≤ r'.num := Rat.num_nonneg.mpr hr'_0
  let p : ℕ := r'.num.toNat
  have hp_cast : (p : ℤ) = r'.num := Int.toNat_of_nonneg hnum_nonneg
  have hr'_eq : r' = (p : ℚ) / (q : ℚ) := by
    calc r' = (r'.num : ℚ) / (r'.den : ℚ) := r'.num_div_den.symm
      _ = ((p : ℤ) : ℚ) / (q : ℚ) := by rw [hp_cast]
      _ = (p : ℚ) / (q : ℚ) := by rw [Int.cast_natCast]
  have hp_lt : p < q := by
    have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [hr'_eq, div_lt_one hqQ] at hr'_1; exact_mod_cast hr'_1
  have hcop : Nat.Coprime p q := by
    have habs : r'.num.natAbs = p := by
      have : (r'.num.natAbs : ℤ) = (p : ℤ) := by
        rw [hp_cast, Int.natCast_natAbs, abs_of_nonneg hnum_nonneg]
      exact_mod_cast this
    simpa [habs] using r'.reduced
  rcases eq_or_lt_of_le hq with hq1 | hq2
  · have hp0 : p = 0 := by omega
    refine ⟨0, ?_, ?_⟩
    · rw [scatteringRationals_def, mem_iUnion]
      exact ⟨⟨1, le_rfl⟩, by simp [rationalClass_def]⟩
    · have hr'0 : r' = 0 := by rw [hr'_eq, hp0, Nat.cast_zero, zero_div]
      rw [rationalScatteringGeodesic_def, hr'0]
  · have hq2' : 2 ≤ q := by omega
    have hq0 : q ≠ 0 := by omega
    have hq1 : q ≠ 1 := by omega
    have hp_pos : 1 ≤ p := by
      by_contra h0; have hp0 : p = 0 := by omega
      rw [hp0, Nat.coprime_zero_left] at hcop; omega
    have hp_mem : p ∈ coprimeResidues q := mem_coprimeResidues_iff.mpr ⟨hp_pos, hp_lt, hcop⟩
    have hmem_class : ∀ a ∈ minPairedResidues q ∪ negOneSqResidues q,
        (a : ℚ) / (q : ℚ) ∈ scatteringRationals := fun a ha ↦ by
      rw [scatteringRationals_def, mem_iUnion]
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [Finset.mem_coe, rationalClass_def, ite_eq_right (fun h ↦ absurd h hq0),
        ite_eq_right (fun h ↦ absurd h hq1)]
      exact Finset.mem_image_of_mem _ ha
    rcases lt_trichotomy p (negOneInv q p) with hlt | heq | hgt
    · refine ⟨r', hr'_eq ▸ hmem_class p (Finset.mem_union_left _
        (by simp [minPairedResidues_def, hp_mem, hlt])), rfl⟩
    · refine ⟨r', hr'_eq ▸ hmem_class p (Finset.mem_union_right _
        ((negOneInv_eq_self_iff hq2' hp_mem).mp heq.symm)), rfl⟩
    · obtain ⟨hy_mem, hdvd⟩ := negOneInv_mem_and_dvd hq2' hp_mem
      have hy_min : negOneInv q p ∈ minPairedResidues q := by
        rw [minPairedResidues_def, Finset.mem_filter]
        exact ⟨hy_mem, by rwa [negOneInv_involutive hq2' hp_mem]⟩
      refine ⟨(negOneInv q p : ℚ) / (q : ℚ), hmem_class _ (Finset.mem_union_left _ hy_min), ?_⟩
      have hne_rat : (negOneInv q p : ℚ) / (q : ℚ) ≠ (p : ℚ) / (q : ℚ) := by
        intro hdiv; rw [div_left_inj₀ (Nat.cast_ne_zero.mpr hq0)] at hdiv
        have : negOneInv q p = p := by exact_mod_cast hdiv
        omega
      have hsame := (prop_scateq hq2' hq2' hy_mem hp_mem hne_rat).mpr ⟨rfl, by rwa [mul_comm]⟩
      rw [rationalScatteringGeodesic_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hsame,
        hr'_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

/-- Every scattering geodesic on $\mathcal{M}$ (for $T_0 > 1$) is uniquely represented by a
vertical geodesic at a rational $w \in \mathcal{G}$. -/
theorem exists_unique_scatteringRational_of_isScatteringGeodesic {T₀ : ℝ} (hT₀ : 1 < T₀)
    {g : PSL(2, ℝ)} (hg : IsScatteringGeodesic T₀ g) :
    ∃! w : ℚ, w ∈ scatteringRationals ∧ rationalScatteringGeodesic w = modularGeodesicImage g := by
  obtain ⟨hc0, hc1⟩ := (isScatteringGeodesic_iff_cusps hT₀ g).mp hg
  obtain ⟨γ, hγ⟩ := (isModularCusp_iff_exists_sl2z _).mp hc1
  let g₁ : PSL(2, ℝ) := (sl2zToPSL2R γ)⁻¹ * g
  have hg₁_inf : g₁ • (∞ : OnePoint ℝ) = ∞ := by
    dsimp only [g₁]; rw [mul_smul, inv_smul_eq_iff, hγ]
  have hg₁_0_cusp : IsModularCusp (g₁ • ((0 : ℝ) : OnePoint ℝ)) := by
    obtain ⟨γ₀, hγ₀⟩ := (isModularCusp_iff_exists_sl2z _).mp hc0
    rw [isModularCusp_iff_exists_sl2z]
    refine ⟨γ⁻¹ * γ₀, ?_⟩
    dsimp only [g₁]; rw [map_mul, map_inv, mul_smul, hγ₀, mul_smul]
  have hg₁_0_ne : g₁ • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := fun h ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective g₁ (h.trans hg₁_inf.symm))
  obtain ⟨r, hr⟩ := (isModularCusp_def _).mp hg₁_0_cusp |>.resolve_left hg₁_0_ne
  let n : ℤ := -⌊r⌋
  let g₂ : PSL(2, ℝ) := sl2zToPSL2R (ModularGroup.T ^ n) * g₁
  let r' : ℚ := r + (n : ℚ)
  have hr'_0 : 0 ≤ r' := by
    dsimp only [r', n]; have := Int.floor_le r; push_cast; linarith
  have hr'_1 : r' < 1 := by
    dsimp only [r', n]; have := Int.lt_floor_add_one r; push_cast; linarith
  have hg₂_eq_vert : modularGeodesicImage (verticalGeodesicRep (r' : ℝ)) =
      modularGeodesicImage g := by
    have heq0 : g₂ • ((0 : ℝ) : OnePoint ℝ) =
        verticalGeodesicRep (r' : ℝ) • ((0 : ℝ) : OnePoint ℝ) := by
      dsimp only [g₂, r']
      rw [mul_smul, hr, sl2zToPSL2R_T_zpow, verticalGeodesicRep_def, upperRightHom_smul_coe,
        upperRightHom_smul_coe, zero_add, OnePoint.coe_eq_coe]
      push_cast; ring
    have heq1 : g₂ • (∞ : OnePoint ℝ) = verticalGeodesicRep (r' : ℝ) • (∞ : OnePoint ℝ) := by
      dsimp only [g₂]
      rw [mul_smul, hg₁_inf, sl2zToPSL2R_T_zpow, verticalGeodesicRep_def,
        upperRightHom_smul_infty, upperRightHom_smul_infty]
    obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq heq0 heq1
    rw [hs, modularGeodesicImage_mul_dilation]
    rw [show g₂ = sl2zToPSL2R (ModularGroup.T ^ n) * g₁ from rfl, modularGeodesicImage_sl2z_mul,
      show g₁ = sl2zToPSL2R γ⁻¹ * g by dsimp only [g₁]; rw [map_inv],
      modularGeodesicImage_sl2z_mul]
  obtain ⟨w, hw, hwr'⟩ := exists_mem_scatteringRationals_of_Ico hr'_0 hr'_1
  refine ⟨w, ⟨hw, hwr'.trans hg₂_eq_vert⟩, fun w' ⟨hw', hw'g⟩ ↦ ?_⟩
  exact injOn_rationalScatteringGeodesic hw' hw (hw'g.trans (hwr'.trans hg₂_eq_vert).symm)

/-- The canonical bijection $\mathcal{G} \simeq \mathcal{S}$ between the rational set $\mathcal{G}$
and the set $\mathcal{S}$ of unoriented scattering geodesics on $\mathcal{M}$ for $T_0 > 1$. -/
noncomputable def scatteringGeodesicEquiv {T₀ : ℝ} (hT₀ : 1 < T₀) :
    scatteringRationals ≃ ScatteringGeodesicSet T₀ :=
  Equiv.ofBijective
    (fun w ↦ ⟨rationalScatteringGeodesic w.1,
      ⟨verticalGeodesicRep (w.1 : ℝ), isScatteringGeodesic_verticalGeodesicRep_rat hT₀ w.1, rfl⟩⟩)
    ⟨fun w₁ w₂ h ↦ Subtype.ext (injOn_rationalScatteringGeodesic w₁.2 w₂.2
        (congrArg Subtype.val h)),
      fun ⟨S, g, hg, hS⟩ ↦ by
        obtain ⟨w, ⟨hw, hwg⟩, -⟩ :=
          exists_unique_scatteringRational_of_isScatteringGeodesic hT₀ hg
        exact ⟨⟨w, hw⟩, Subtype.ext (hwg.trans hS)⟩⟩

/-- Evaluation of `scatteringGeodesicEquiv`. -/
@[simp]
lemma scatteringGeodesicEquiv_apply {T₀ : ℝ} (hT₀ : 1 < T₀) (w : scatteringRationals) :
    (scatteringGeodesicEquiv hT₀ w).1 = rationalScatteringGeodesic w.1 := rfl

/-- Injectivity of `rationalScatteringGeodesic` on each finite rational class $\mathcal{G}_q$. -/
theorem injOn_rationalScatteringGeodesic_rationalClass (q : ℕ) :
    Set.InjOn rationalScatteringGeodesic (rationalClass q : Set ℚ) := by
  by_cases hq : q = 0
  · subst hq; simp [rationalClass_def]
  · exact injOn_rationalScatteringGeodesic.mono fun w hw ↦
      by rw [scatteringRationals_def, mem_iUnion]; exact ⟨⟨q, by omega⟩, hw⟩

/-- The finite family $\mathcal{S}_q$ of unoriented scattering geodesics corresponding to
$\mathcal{G}_q$. -/
noncomputable def scatteringGeodesicClass (q : ℕ) : Finset (Set ModularSurface) :=
  (rationalClass q).attach.map
    ⟨fun w ↦ rationalScatteringGeodesic w.1,
      fun w₁ w₂ h ↦ Subtype.ext (injOn_rationalScatteringGeodesic_rationalClass q w₁.2 w₂.2 h)⟩

/-- Membership characterization for `scatteringGeodesicClass`. -/
theorem mem_scatteringGeodesicClass_iff {q : ℕ} {S : Set ModularSurface} :
    S ∈ scatteringGeodesicClass q ↔ ∃ w ∈ rationalClass q, rationalScatteringGeodesic w = S := by
  rw [scatteringGeodesicClass, Finset.mem_map]
  constructor
  · rintro ⟨⟨w, hw⟩, -, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩

/-- For every $q \ge 1$, the class $\mathcal{S}_q$ has cardinality
$n_q = (\varphi(q) + s_q) / 2$. -/
theorem card_scatteringGeodesicClass {q : ℕ} (hq : 1 ≤ q) :
    (scatteringGeodesicClass q).card = scatteringGeodesicCount q := by
  rw [scatteringGeodesicClass, Finset.card_map, Finset.card_attach, card_rationalClass hq]

/-- Decomposition of the set $\mathcal{S}$ of scattering geodesics on $\mathcal{M}$ for
$T_0 > 1$: there is a family of pairwise disjoint finite subsets $\mathcal{S}_q \subset \mathcal{S}$
($q \ge 1$) with $|\mathcal{S}_q| = n_q = (\varphi(q) + s_q) / 2$, common sojourn time
$2 \log(q T_0)$ on $\mathcal{S}_q$, and union $\bigsqcup_{q \ge 1} \mathcal{S}_q = \mathcal{S}$. -/
theorem theorem_scat {T₀ : ℝ} (hT₀ : 1 < T₀) :
    ∃ 𝒮 : ℕ → Finset (Set ModularSurface),
      (∀ q : ℕ, 1 ≤ q → (𝒮 q : Set (Set ModularSurface)) ⊆ ScatteringGeodesicSet T₀) ∧
      (∀ q : ℕ, 1 ≤ q → (𝒮 q).card = scatteringGeodesicCount q) ∧
      (∀ q : ℕ, 1 ≤ q → ∀ g : PSL(2, ℝ), modularGeodesicImage g ∈ 𝒮 q →
        sojournTime T₀ g = 2 * Real.log ((q : ℝ) * T₀)) ∧
      Pairwise (fun q₁ q₂ : {q : ℕ // 1 ≤ q} ↦ Disjoint (𝒮 q₁.1) (𝒮 q₂.1)) ∧
      (⋃ q : {q : ℕ // 1 ≤ q}, (𝒮 q.1 : Set (Set ModularSurface))) = ScatteringGeodesicSet T₀ := by
  refine ⟨scatteringGeodesicClass, ?_, fun q hq ↦ card_scatteringGeodesicClass hq, ?_, ?_, ?_⟩
  · intro q _ S hS
    obtain ⟨w, _, rfl⟩ := mem_scatteringGeodesicClass_iff.mp hS
    exact ⟨verticalGeodesicRep (w : ℝ), isScatteringGeodesic_verticalGeodesicRep_rat hT₀ w, rfl⟩
  · intro q hq g hg
    obtain ⟨w, hw, hwg⟩ := mem_scatteringGeodesicClass_iff.mp hg
    obtain ⟨p, _, hcop, hw_eq, _⟩ := mem_rationalClass_repr hq hw
    have hsame := sojournTime_eq_of_modularGeodesicImage_eq
      (isScatteringGeodesic_verticalGeodesicRep_rat hT₀ w) hwg
    rw [← hsame, hw_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact sojournTime_verticalGeodesicRep hT₀ hq hcop
  · intro q₁ q₂ hne
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨w₁, hw₁, rfl⟩ := mem_scatteringGeodesicClass_iff.mp hS₁
    obtain ⟨w₂, hw₂, hw₂_eq⟩ := mem_scatteringGeodesicClass_iff.mp hS₂
    have hw₁_G : w₁ ∈ scatteringRationals := by
      rw [scatteringRationals_def, mem_iUnion]; exact ⟨q₁, hw₁⟩
    have hw₂_G : w₂ ∈ scatteringRationals := by
      rw [scatteringRationals_def, mem_iUnion]; exact ⟨q₂, hw₂⟩
    have hweq : w₁ = w₂ := injOn_rationalScatteringGeodesic hw₁_G hw₂_G hw₂_eq.symm
    subst hweq
    exact Finset.disjoint_left.mp (pairwiseDisjoint_rationalClass hne) hw₁ hw₂
  · ext S
    simp only [mem_iUnion, Finset.mem_coe, mem_scatteringGeodesicClass_iff,
      mem_scatteringGeodesicSet_iff]
    constructor
    · rintro ⟨⟨q, _⟩, w, _, rfl⟩
      exact ⟨verticalGeodesicRep (w : ℝ), isScatteringGeodesic_verticalGeodesicRep_rat hT₀ w, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨w, ⟨hw, hwg⟩, -⟩ := exists_unique_scatteringRational_of_isScatteringGeodesic hT₀ hg
      rw [scatteringRationals_def, mem_iUnion] at hw
      obtain ⟨q, hwq⟩ := hw
      exact ⟨q, w, hwq, hwg⟩

end Papers.arxiv_2506_07474
