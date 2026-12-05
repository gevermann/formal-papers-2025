module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.PathPersistence.SplineBridge
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Papers.arxiv_2504_01360.EllipticForward
public import Papers.arxiv_2504_01360.HybridPosterior
public import Papers.arxiv_2504_01360.PHRegularizer
public import TauCeti.Analysis.PDE.Spectrum.Interval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Section 2 Remark & Section 6 Inverse Potential Examples (`arXiv:2504.01360`)

Formalization of:
(1) The Section 2 Remark (`sn-article.tex` lines 631–634): equality of the piecewise-linear
    spline closed/open sublevel homology and connected components
    (`natCard_connectedComponents_pathPLClosedSublevel`, `pathStrictSublevelHomologyIso`) with the
    max-extension filtration on `pathComplex`, together with an explicit discontinuous
    $L^\infty(0, 1)$ step-function witness bypassing spline regularity and feeding
    `ph1DPotentialStrategyTwo`;
(2) Section 6 numerical observation and error definitions (`\eqref{dta}`, `\eqref{errorformu}`,
    burn-in and lag-5 thinning schedule);
(3) All seven exact test potential coefficients in Section 6 (`example5`, `example1`,
    `example2`, `example3`, `example4`, `example6`, `example7`), the positive reparametrization
    `expTransform`, exact $L^\infty(\Omega)$ admissibility proofs (`admissiblePotentialSet`),
    and the endpoint overlap discrepancy note at `x = 1.5` in `example4`.

## Main declarations

* `Papers.«arxiv-2504.01360».splineSublevelEquivMaxExtension`,
  `Papers.«arxiv-2504.01360».stepPotentialFun`,
  `Papers.«arxiv-2504.01360».stepPotentialFun_def`,
  `Papers.«arxiv-2504.01360».discontinuousPotential_unitInterval_witness`.
* `Papers.«arxiv-2504.01360».relativeNoiseVector` (`\eqref{dta}`),
  `Papers.«arxiv-2504.01360».discreteMeshError` (`\eqref{errorformu}`),
  `Papers.«arxiv-2504.01360».thinnedSampleIndex`.
* `Papers.«arxiv-2504.01360».weierstrassSum`,
  `Papers.«arxiv-2504.01360».expTransform`,
  `Papers.«arxiv-2504.01360».example5PotentialFun`, `Papers.«arxiv-2504.01360».example5Potential`
  (`example5`),
  `Papers.«arxiv-2504.01360».example1PotentialFun`, `Papers.«arxiv-2504.01360».example1Potential`
  (`example1`),
  `Papers.«arxiv-2504.01360».example2PotentialFun`, `Papers.«arxiv-2504.01360».example2Potential`
  (`example2`),
  `Papers.«arxiv-2504.01360».example3PotentialFun`, `Papers.«arxiv-2504.01360».example3Potential`
  (`example3`),
  `Papers.«arxiv-2504.01360».example4PotentialFun`, `Papers.«arxiv-2504.01360».example4Potential`
  (`example4`), `Papers.«arxiv-2504.01360».example4_overlap_point_discrepancy`,
  `Papers.«arxiv-2504.01360».example6PotentialFun`, `Papers.«arxiv-2504.01360».example6Potential`
  (`example6`),
  `Papers.«arxiv-2504.01360».example7PotentialFun`, `Papers.«arxiv-2504.01360».example7Potential`
  (`example7`).

## Source correspondence

* `sn-article.tex`:
  * Section 2 Remark (lines 631–634): `splineSublevelEquivMaxExtension`,
    `discontinuousPotential_unitInterval_witness`.
  * Section 6 (`\eqref{dta}`, `\eqref{errorformu}`, lines 1334–1346): `relativeNoiseVector`,
    `discreteMeshError`, `thinnedSampleIndex`.
  * Section 6.1–6.2: `example5` (`example5Potential`, `expTransform`), `example1`
    (`example1Potential`), `example2` (`example2Potential`), `example3` (`example3Potential`),
    `example4` (`example4Potential`), `example6` (`example6Potential`), `example7`
    (`example7Potential`).

## Source notes

* `sn-article.tex` line 1341 (`\label{errorformu}`): divides the $m$-point sum by $\sqrt{m - 1}$;
  `discreteMeshError` requires `1 < m` in positivity/scaling lemmas (totalized via
  `Real.sqrt 0 = 0` when `m ≤ 1`).
* `sn-article.tex` line 1356 (`\label{example5}`): takes $a = 0.4, b = 4, K = 10$ while
  explicitly noting non-adherence to the Weierstrass odd-integer condition.
* `sn-article.tex` lines 1529–1530 (`\label{example4}`): writes both $1.0 \le x \le 1.5$ (value
  $0.5$) and $1.5 \le x < 2.0$ (value $1.5$), overlapping at the Lebesgue-null singleton
  $\{1.5\}$; `example4Potential` uses disjoint intervals $[1.0, 1.5)$ and $[1.5, 2.0)$ agreeing
  a.e., while `example4_overlap_point_discrepancy` records the two conflicting branch values.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open AlgebraicTopology MeasureTheory Set TauCeti.PDE
open scoped ENNReal Real

private lemma measurable_eucCoord {d : ℕ} (i : Fin d) : Measurable (fun x : Euc d ↦ x i) := by
  fun_prop

/-! ### 1. Section 2 Remark: Spline vs. Max-Extension Filtration and Discontinuous Witness -/

section Section2Remark

/-- **Section 2 Remark** (`sn-article.tex` lines 631–634): on any strictly increasing 1D mesh
`x`, both the piecewise-linear spline sublevel filtration and the max-extension edge filtration
on `pathComplex` have identical 0D Betti counts and isomorphic singular homology for every
threshold `c : ℝ`. -/
theorem splineSublevelEquivMaxExtension {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (q : Fin (n + 1) → ℝ) (c : ℝ) (k : ℕ) :
    Nat.card (ConnectedComponents ↥(pathPLClosedSublevel x q c)) =
      Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.pathSublevelHomologyDiagram q).obj c) ∧
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj
      (TopCat.of (AbstractSimplicialComplex.Realization
        (PreAbstractSimplicialComplex.pathStrictSublevel q c).vertexComplex)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj
      (TopCat.of ↥(pathPLOpenSublevel x q c))) :=
  ⟨natCard_connectedComponents_pathPLClosedSublevel hx q c,
    ⟨pathStrictSublevelHomologyIso hx q c (ZMod 2) k⟩⟩

/-- Discontinuous 4-cell piecewise-constant step function on $\mathbb{R}$ matching the uniform
cells of `(0, 1)`. -/
def stepPotentialFun (c : Fin 4 → ℝ) (x : Euc 1) : ℝ :=
  if x 0 < 1 / 4 then c 0
  else if x 0 < 1 / 2 then c 1
  else if x 0 < 3 / 4 then c 2
  else c 3

theorem stepPotentialFun_def (c : Fin 4 → ℝ) (x : Euc 1) :
    stepPotentialFun c x =
      if x 0 < 1 / 4 then c 0
      else if x 0 < 1 / 2 then c 1
      else if x 0 < 3 / 4 then c 2
      else c 3 := by rfl

/-- Measurability of `stepPotentialFun`. -/
theorem measurable_stepPotentialFun (c : Fin 4 → ℝ) : Measurable (stepPotentialFun c) := by
  have h0 : Measurable (fun x : Euc 1 ↦ x 0) := measurable_eucCoord 0
  refine Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const measurable_const

private lemma intervalDomainCellAverageL_uniformCell_four {c : Fin 4 → ℝ}
    (q : Lp ℝ 2 (domMeas 1 (intervalDomain 0 1)))
    (hq : ⇑q =ᵐ[domMeas 1 (intervalDomain 0 1)] stepPotentialFun c) :
    intervalDomainCellAverageL (uniformCell 0 1 3)
      (uniformCell_subset_Ioo zero_le_one 3) q = c := by
  let S_dom := intervalDomainCellAverageL (uniformCell 0 1 3)
    (uniformCell_subset_Ioo zero_le_one 3)
  let hIm := measurableSet_uniformCell 0 1 3
  have hIfin : ∀ j : Fin 4,
      volume.restrict (Set.Ioo (0 : ℝ) 1) (uniformCell 0 1 3 j) ≠ ⊤ := fun j ↦
    ((Measure.restrict_le_self (uniformCell 0 1 3 j)).trans_lt
      ((measure_mono (uniformCell_subset_Ioo zero_le_one 3 j)).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))).ne
  let q_Ioo : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ∑ k : Fin 4, c k • indicatorConstLp 2 (hIm k) (hIfin k) (1 : ℝ)
  have hS_q : S_dom ((intervalDomainLpEquiv 0 1).symm q_Ioo) = c := by
    rw [intervalDomainCellAverageL_apply, LinearIsometryEquiv.apply_symm_apply]
    exact intervalCellAverageL_sum_indicatorConstLp (uniformCell 0 1 3)
      (uniformCell_subset_Ioo zero_le_one 3) hIm
      (pairwiseDisjoint_uniformCell zero_le_one 3)
      (volume_uniformCell_pos zero_lt_one 3) hIfin c
  suffices hq_eq : q = (intervalDomainLpEquiv 0 1).symm q_Ioo by rw [hq_eq, hS_q]
  have h_ae_comp := intervalDomainLpEquiv_symm_coeFn 0 1 q_Ioo
  have h_ae_sum : ⇑q_Ioo =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      ∑ k : Fin 4, ⇑(c k • indicatorConstLp 2 (hIm k) (hIfin k) (1 : ℝ)) := by
    dsimp only [q_Ioo]
    simp only [Fin.sum_univ_four]
    filter_upwards [
      Lp.coeFn_add (c 0 • indicatorConstLp 2 (hIm 0) (hIfin 0) (1 : ℝ))
        (c 1 • indicatorConstLp 2 (hIm 1) (hIfin 1) (1 : ℝ) +
          (c 2 • indicatorConstLp 2 (hIm 2) (hIfin 2) (1 : ℝ) +
            c 3 • indicatorConstLp 2 (hIm 3) (hIfin 3) (1 : ℝ))),
      Lp.coeFn_add (c 1 • indicatorConstLp 2 (hIm 1) (hIfin 1) (1 : ℝ))
        (c 2 • indicatorConstLp 2 (hIm 2) (hIfin 2) (1 : ℝ) +
          c 3 • indicatorConstLp 2 (hIm 3) (hIfin 3) (1 : ℝ)),
      Lp.coeFn_add (c 2 • indicatorConstLp 2 (hIm 2) (hIfin 2) (1 : ℝ))
        (c 3 • indicatorConstLp 2 (hIm 3) (hIfin 3) (1 : ℝ))] with t ha1 ha2 ha3
    simp only [Pi.add_apply, add_assoc] at ha1 ha2 ha3 ⊢
    linarith
  have h_ae_term : ∀ k : Fin 4,
      (⇑(c k • indicatorConstLp 2 (hIm k) (hIfin k) (1 : ℝ))) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun t ↦ c k * (uniformCell 0 1 3 k).indicator (fun _ ↦ (1 : ℝ)) t := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (c k) (indicatorConstLp 2 (hIm k) (hIfin k) (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := hIm k) (hμs := hIfin k) (c := (1 : ℝ))]
      with t hsm hind
    rw [hsm, Pi.smul_apply, smul_eq_mul, hind]
  have hqIoo_ae : ⇑q_Ioo =ᵐ[volume.restrict (Set.Ioo 0 1)] fun t ↦
      ∑ k : Fin 4, c k * (uniformCell 0 1 3 k).indicator (fun _ ↦ (1 : ℝ)) t := by
    filter_upwards [h_ae_sum, h_ae_term 0, h_ae_term 1, h_ae_term 2, h_ae_term 3]
      with t hsum h0 h1 h2 h3
    rw [hsum, Finset.sum_apply, Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3]
  let φ : Euc 1 → ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  have hφ_apply : ∀ x : Euc 1, φ x = x 0 := fun x ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
    exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm
  have hmp : MeasurePreserving φ (volume.restrict (SetLike.coe (intervalDomain (0 : ℝ) 1)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hpre : φ ⁻¹' Set.Ioo (0 : ℝ) 1 = SetLike.coe (intervalDomain (0 : ℝ) 1) := by
      ext x; simp [mem_intervalDomain, hφ_apply x]
    have h0 := (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
      |>.restrict_preimage (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rwa [hpre] at h0
  have h_rhs_ae := hmp.quasiMeasurePreserving.ae_eq_comp hqIoo_ae
  have h_null_pts : ∀ᵐ x ∂domMeas 1 (intervalDomain 0 1),
      x 0 ∉ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ) := by
    rw [ae_iff]; refine measure_mono_null (t := {x : Euc 1 | x 0 ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ)})
      (fun _ hx ↦ not_not.1 hx) ?_
    have hpre : φ ⁻¹' ({1 / 4, 1 / 2, 3 / 4} : Set ℝ) =
        {x : Euc 1 | x 0 ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ)} := by
      ext x; simp [hφ_apply x]
    have hmp_vol : MeasurePreserving φ volume volume :=
      (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
    have hvol0 : volume {x : Euc 1 | x 0 ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ)} = 0 := by
      rw [← hpre, hmp_vol.measure_preimage
        (by exact (Set.toFinite _).measurableSet.nullMeasurableSet)]
      exact (Set.toFinite ({1 / 4, 1 / 2, 3 / 4} : Set ℝ)).measure_zero volume
    exact measure_mono_null (fun _ hx ↦ hx)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hvol0) zero_le)
  have h_in_dom : ∀ᵐ x ∂domMeas 1 (intervalDomain 0 1),
      x ∈ SetLike.coe (intervalDomain (0 : ℝ) 1) :=
    ae_restrict_mem (intervalDomain (0 : ℝ) 1).isOpen.measurableSet
  refine Lp.ext ?_
  filter_upwards [hq, h_ae_comp, h_rhs_ae, h_null_pts, h_in_dom] with x hqx hc1 hc2 hpt hxdom
  have hsum_eq : q_Ioo (x 0) =
      ∑ k : Fin 4, c k * (uniformCell 0 1 3 k).indicator (fun _ ↦ (1 : ℝ)) (x 0) := by
    simpa [Function.comp_apply, hφ_apply] using hc2
  rw [hqx, hc1, hsum_eq, Fin.sum_univ_four]
  have hx0 : 0 < x 0 ∧ x 0 < 1 := mem_intervalDomain.1 hxdom
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hpt
  rcases hpt with ⟨h14, h12, h34⟩
  by_cases ha : x 0 < 1 / 4
  · have hm0 : x 0 ∈ uniformCell 0 1 3 0 := by
      rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; exact ⟨hx0.1, ha⟩
    have hm1 : x 0 ∉ uniformCell 0 1 3 1 := by
      rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
    have hm2 : x 0 ∉ uniformCell 0 1 3 2 := by
      rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
    have hm3 : x 0 ∉ uniformCell 0 1 3 3 := by
      rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
    rw [stepPotentialFun_def, Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1,
      Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3]
    split_ifs; linarith
  · have ha' : 1 / 4 < x 0 := lt_of_le_of_ne (not_lt.1 ha) (Ne.symm h14)
    by_cases hb : x 0 < 1 / 2
    · have hm0 : x 0 ∉ uniformCell 0 1 3 0 := by
        rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
      have hm1 : x 0 ∈ uniformCell 0 1 3 1 := by
        rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; exact ⟨ha', hb⟩
      have hm2 : x 0 ∉ uniformCell 0 1 3 2 := by
        rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
      have hm3 : x 0 ∉ uniformCell 0 1 3 3 := by
        rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
      rw [stepPotentialFun_def, Set.indicator_of_notMem hm0, Set.indicator_of_mem hm1,
        Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3]
      split_ifs; linarith
    · have hb' : 1 / 2 < x 0 := lt_of_le_of_ne (not_lt.1 hb) (Ne.symm h12)
      by_cases hc : x 0 < 3 / 4
      · have hm0 : x 0 ∉ uniformCell 0 1 3 0 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
        have hm1 : x 0 ∉ uniformCell 0 1 3 1 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
        have hm2 : x 0 ∈ uniformCell 0 1 3 2 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; exact ⟨hb', hc⟩
        have hm3 : x 0 ∉ uniformCell 0 1 3 3 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
        rw [stepPotentialFun_def, Set.indicator_of_notMem hm0, Set.indicator_of_notMem hm1,
          Set.indicator_of_mem hm2, Set.indicator_of_notMem hm3]
        split_ifs; linarith
      · have hc' : 3 / 4 < x 0 := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm h34)
        have hm0 : x 0 ∉ uniformCell 0 1 3 0 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
        have hm1 : x 0 ∉ uniformCell 0 1 3 1 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
        have hm2 : x 0 ∉ uniformCell 0 1 3 2 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; intro h; linarith
        have hm3 : x 0 ∈ uniformCell 0 1 3 3 := by
          rw [uniformCell_def]; simp only [Set.mem_Ioo]; norm_num; exact ⟨hc', hx0.2⟩
        rw [stepPotentialFun_def, Set.indicator_of_notMem hm0, Set.indicator_of_notMem hm1,
          Set.indicator_of_notMem hm2, Set.indicator_of_mem hm3]
        split_ifs; linarith

/-- Discontinuous piecewise-constant $L^\infty(0, 1)$ witness (`sn-article.tex` lines 631–634):
belongs to `admissiblePotentialSet`, exhibits a jump discontinuity of height `2`, recovers
`![1 / 2, 5 / 2, 3 / 2, 3]` under cell averaging, and yields strictly positive PH Strategy II
potential without continuity or $H^1$ regularity. -/
theorem discontinuousPotential_unitInterval_witness :
    let Ω := intervalDomain (0 : ℝ) 1
    let c : Fin 4 → ℝ := ![1 / 2, 5 / 2, 3 / 2, 3]
    let f : Euc 1 → ℝ := stepPotentialFun c
    have hmem : MemLp f ∞ (domMeas 1 Ω) :=
      memLp_top_of_bound (measurable_stepPotentialFun c).aestronglyMeasurable 3
        (ae_of_all _ fun x ↦ by
          dsimp only [f, stepPotentialFun]
          split_ifs <;> simp [c] <;> norm_num)
    hmem.toLp f ∈ admissiblePotentialSet Ω (1 / 2) 3 ∧
      ‖f (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 8)) -
        f (WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 / 8))‖ = 2 ∧
      0 < ph1DPotentialStrategyTwo 4 3 (1 / 1000)
        (intervalDomainCellAverageL (uniformCell 0 1 3) (uniformCell_subset_Ioo zero_le_one 3)
          (admissiblePotentialToL2 isBounded_intervalDomain (hmem.toLp f))) := by
  intro Ω c f hmem
  have hmemSet : hmem.toLp f ∈ admissiblePotentialSet Ω (1 / 2) 3 := by
    rw [mem_admissiblePotentialSet_iff]
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]; dsimp only [f, stepPotentialFun]
    split_ifs <;> simp [c] <;> norm_num
  have hjmp : ‖f (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 8)) -
      f (WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 / 8))‖ = 2 := by
    dsimp only [f, stepPotentialFun]
    simp [c]; norm_num
  have hS_eq : intervalDomainCellAverageL (uniformCell 0 1 3)
      (uniformCell_subset_Ioo zero_le_one 3)
      (admissiblePotentialToL2 isBounded_intervalDomain (hmem.toLp f)) = c :=
    intervalDomainCellAverageL_uniformCell_four
      (admissiblePotentialToL2 isBounded_intervalDomain (hmem.toLp f))
      ((admissiblePotentialToL2_ae_eq isBounded_intervalDomain (hmem.toLp f)).trans
        hmem.coeFn_toLp)
  have hpos : 0 < ph1DPotentialStrategyTwo 4 3 (1 / 1000) c := by
    rw [ph1DPotentialStrategyTwo_def, ph1DPotential_def]
    refine mul_pos (by norm_num) ?_
    have hmem_pair : (globalMinVertex c, globalMaxVertex c) ∈ phAllPairs c := by
      rw [phAllPairs_def]; simp
    have hnn : ∀ r ∈ (phAllPairs c).map
        (fun p ↦ phStrategyTwoWeight 3 (1 / 1000) c p * |c p.1 - c p.2|), 0 ≤ r := by
      rintro _ hmemr
      rcases Multiset.mem_map.1 hmemr with ⟨p, _, rfl⟩
      exact mul_nonneg (phStrategyTwoWeight_pos (by norm_num) (by norm_num) c p).le
        (abs_nonneg _)
    have hlt_min : c (globalMinVertex c) < c (globalMaxVertex c) := by
      have h1 : c (globalMinVertex c) ≤ c 0 := q_globalMinVertex_le c 0
      have h2 : c 3 ≤ c (globalMaxVertex c) := q_le_globalMaxVertex c 3
      have h03 : c 0 < c 3 := by simp [c]; norm_num
      linarith
    have hterm_pos : 0 < phStrategyTwoWeight 3 (1 / 1000) c
        (globalMinVertex c, globalMaxVertex c) *
        |c (globalMinVertex c) - c (globalMaxVertex c)| :=
      mul_pos (phStrategyTwoWeight_pos (by norm_num) (by norm_num) c _)
        (abs_pos.2 (sub_ne_zero.2 hlt_min.ne))
    exact lt_of_lt_of_le hterm_pos (Multiset.single_le_sum hnn _
      (Multiset.mem_map_of_mem _ hmem_pair))
  exact ⟨hmemSet, hjmp, hS_eq ▸ hpos⟩

end Section2Remark

/-! ### 2. Section 6 Numerical Observation, Mesh Error, and Thinning Model -/

section NumericalSetup

/-- $1\permil$ relative Gaussian noise vector $\eta = 10^{-3} \|u_{\mathrm{num}}\| \xi$
(`\eqref{dta}`, line 1337). -/
def relativeNoiseVector {m : ℕ} (u_num ξ : Euc m) : Euc m :=
  ((1 / 1000 : ℝ) * ‖u_num‖) • ξ

theorem relativeNoiseVector_def {m : ℕ} (u_num ξ : Euc m) :
    relativeNoiseVector u_num ξ = ((1 / 1000 : ℝ) * ‖u_num‖) • ξ := by rw [relativeNoiseVector]

theorem norm_relativeNoiseVector {m : ℕ} (u_num ξ : Euc m) :
    ‖relativeNoiseVector u_num ξ‖ = (1 / 1000 : ℝ) * ‖u_num‖ * ‖ξ‖ := by
  rw [relativeNoiseVector_def, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Discrete $m$-point mesh RMSE error
$\|q^{(n)} - q\|_{\mathrm{mesh}} = (m - 1)^{-1/2} (\sum_{i=1}^m |q^{(n)}(x_i) - q(x_i)|^2)^{1/2}$
(`\eqref{errorformu}`, line 1341), requiring `1 < m` for the positive denominator $\sqrt{m - 1}$. -/
def discreteMeshError {E : Type*} {m : ℕ} (qₙ q : E → ℝ) (x : Fin m → E) : ℝ :=
  (Real.sqrt ((m : ℝ) - 1))⁻¹ * Real.sqrt (∑ i : Fin m, |qₙ (x i) - q (x i)| ^ 2)

theorem discreteMeshError_nonneg {E : Type*} {m : ℕ} (qₙ q : E → ℝ) (x : Fin m → E) :
    0 ≤ discreteMeshError qₙ q x := by
  unfold discreteMeshError; positivity

theorem discreteMeshError_eq_zero_iff {E : Type*} {m : ℕ} (hm : 1 < m) (qₙ q : E → ℝ)
    (x : Fin m → E) :
    discreteMeshError qₙ q x = 0 ↔ ∀ i : Fin m, qₙ (x i) = q (x i) := by
  have hm1 : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.2 hm1
  rw [discreteMeshError, mul_eq_zero, inv_eq_zero, or_iff_right hsqrt_pos.ne',
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, abs_eq_zero, sub_eq_zero]

/-- Burn-in (discard first `N / 2` samples) and lag-`5` thinning index schedule
(`sn-article.tex` lines 1344–1346). -/
def thinnedSampleIndex (N k : ℕ) : ℕ := N / 2 + 5 * k

theorem thinnedSampleIndex_lt {N k : ℕ} (hk : 5 * k < N - N / 2) :
    thinnedSampleIndex N k < N := by
  unfold thinnedSampleIndex; omega

end NumericalSetup

/-! ### 3. Section 6.1–6.2 Exact Test Potentials (`example1`–`example7`) -/

section TestPotentials

/-- Finite truncated Weierstrass cosine series
$W_K(x) = \sum_{n=0}^K a^n \cos(b^n \pi x)$ (`\label{example5}`, line 1354). -/
def weierstrassSum (a b : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (K + 1), a ^ n * Real.cos (b ^ n * π * x)

/-- Rescaled positive transformation of the truncated Weierstrass series
$q(x) = \frac{2}{\pi} \arctan(W_K(x)) + 1$ (`\label{example5}`, line 1356). -/
def weierstrassRescaled (a b : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  (2 / π) * Real.arctan (weierstrassSum a b K x) + 1

theorem weierstrassRescaled_mem_Ioo (a b : ℝ) (K : ℕ) (x : ℝ) :
    weierstrassRescaled a b K x ∈ Ioo 0 2 := by
  unfold weierstrassRescaled
  have h1 := Real.neg_pi_div_two_lt_arctan (weierstrassSum a b K x)
  have h2 := Real.arctan_lt_pi_div_two (weierstrassSum a b K x)
  have hmul1 : (2 / π) * (-(π / 2)) < (2 / π) * Real.arctan (weierstrassSum a b K x) :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  have hmul2 : (2 / π) * Real.arctan (weierstrassSum a b K x) < (2 / π) * (π / 2) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  have hid1 : (2 / π) * (-(π / 2)) = -1 := by field_simp [Real.pi_ne_zero]
  have hid2 : (2 / π) * (π / 2) = 1 := by field_simp [Real.pi_ne_zero]
  exact ⟨by linarith, by linarith⟩

/-- Exponential positivity reparametrization $q(x) = \exp(g(x))$ used in Example 5
(`sn-article.tex` line 1363). -/
def expTransform {E : Type*} (g : E → ℝ) (x : E) : ℝ := Real.exp (g x)

theorem expTransform_pos {E : Type*} (g : E → ℝ) (x : E) : 0 < expTransform g x :=
  Real.exp_pos (g x)

theorem expTransform_injective {E : Type*} : Function.Injective (expTransform (E := E)) :=
  fun _ _ h ↦ funext fun x ↦ Real.exp_injective (congrFun h x)

private lemma memLp_toLp_mem_admissiblePotentialSet {d : ℕ}
    {Ω : TopologicalSpace.Opens (Euc d)}
    {f : Euc d → ℝ} {c₀ c₁ : ℝ} (hfm : Measurable f)
    (hf_bd : ∀ x, f x ∈ Icc c₀ c₁) :
    have hmem : MemLp f ∞ (domMeas d Ω) :=
      memLp_top_of_bound hfm.aestronglyMeasurable (max |c₀| |c₁|)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hf_bd x).1, neg_abs_le c₀, le_max_left |c₀| |c₁|],
            (hf_bd x).2.trans (by linarith [le_abs_self c₁, le_max_right |c₀| |c₁|])⟩)
    hmem.toLp f ∈ admissiblePotentialSet Ω c₀ c₁ := by
  intro hmem
  rw [mem_admissiblePotentialSet_iff]
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx]; exact hf_bd x

/-- Pointwise function for **Example 5** (`\label{example5}`, $a = 0.4, b = 4, K = 10$). -/
def example5PotentialFun (x : Euc 1) : ℝ := weierstrassRescaled (2 / 5) 4 10 (x 0)

private lemma memLp_example5PotentialFun :
    MemLp example5PotentialFun ∞ (domMeas 1 (intervalDomain 0 1)) :=
  memLp_top_of_bound
    (by unfold example5PotentialFun weierstrassRescaled weierstrassSum; fun_prop :
      Continuous example5PotentialFun).aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ by
      have h := weierstrassRescaled_mem_Ioo (2 / 5) 4 10 (x 0)
      change |weierstrassRescaled (2 / 5) 4 10 (x 0)| ≤ 2
      rw [abs_of_pos h.1]; exact h.2.le)

/-- Exact $L^\infty(0, 1)$ potential for **Example 5** (`\label{example5}`, line 1356). -/
def example5Potential : Lp ℝ ∞ (domMeas 1 (intervalDomain 0 1)) :=
  memLp_example5PotentialFun.toLp example5PotentialFun

theorem example5Potential_mem_admissible :
    example5Potential ∈ admissiblePotentialSet (intervalDomain 0 1) 0 2 := by
  rw [mem_admissiblePotentialSet_iff, example5Potential]
  filter_upwards [memLp_example5PotentialFun.coeFn_toLp] with x hx
  rw [hx]
  have h := weierstrassRescaled_mem_Ioo (2 / 5) 4 10 (x 0)
  exact ⟨h.1.le, h.2.le⟩

/-- Pointwise function for **Example 1** (`\label{example1}`, line 1393):
$q(x) = 1 + x(1 - x)\sin(4\pi x)$ on $\Omega = (0, 1)$. -/
def example1PotentialFun (x : Euc 1) : ℝ :=
  1 + x 0 * (1 - x 0) * Real.sin (4 * π * x 0)

private lemma continuous_example1PotentialFun : Continuous example1PotentialFun := by
  unfold example1PotentialFun; fun_prop

private lemma example1PotentialFun_bd {x : Euc 1}
    (hx : x ∈ SetLike.coe (intervalDomain (0 : ℝ) 1)) :
    example1PotentialFun x ∈ Icc 0 2 := by
  have hx0 : 0 < x 0 ∧ x 0 < 1 := mem_intervalDomain.1 hx
  have hprod : 0 ≤ x 0 * (1 - x 0) ∧ x 0 * (1 - x 0) ≤ 1 :=
    ⟨mul_nonneg hx0.1.le (by linarith), by nlinarith⟩
  have habs : |x 0 * (1 - x 0) * Real.sin (4 * π * x 0)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hprod.1]
    calc x 0 * (1 - x 0) * |Real.sin (4 * π * x 0)|
        ≤ 1 * 1 := mul_le_mul hprod.2 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  unfold example1PotentialFun
  exact ⟨by linarith [(abs_le.1 habs).1], by linarith [(abs_le.1 habs).2]⟩

private lemma memLp_example1PotentialFun :
    MemLp example1PotentialFun ∞ (domMeas 1 (intervalDomain 0 1)) :=
  memLp_top_of_bound continuous_example1PotentialFun.aestronglyMeasurable 2
    ((ae_restrict_mem (intervalDomain (0 : ℝ) 1).isOpen.measurableSet).mono fun x hx ↦ by
      have h := example1PotentialFun_bd hx
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)

/-- Exact $L^\infty(0, 1)$ potential for **Example 1** (`\label{example1}`, line 1393). -/
def example1Potential : Lp ℝ ∞ (domMeas 1 (intervalDomain 0 1)) :=
  memLp_example1PotentialFun.toLp example1PotentialFun

theorem example1Potential_mem_admissible :
    example1Potential ∈ admissiblePotentialSet (intervalDomain 0 1) 0 2 := by
  rw [mem_admissiblePotentialSet_iff, example1Potential]
  filter_upwards [memLp_example1PotentialFun.coeFn_toLp,
    ae_restrict_mem (intervalDomain (0 : ℝ) 1).isOpen.measurableSet] with x hx hxdom
  rw [hx]; exact example1PotentialFun_bd hxdom

/-- Pointwise function for **Example 2** (`\label{example2}`, lines 1408–1411). -/
def example2PotentialFun (x : Euc 1) : ℝ :=
  if 1 / 3 ≤ x 0 ∧ x 0 < 2 / 3 then 3 / 2 else 1 / 2

private lemma measurable_example2PotentialFun : Measurable example2PotentialFun := by
  have h0 : Measurable (fun x : Euc 1 ↦ x 0) := measurable_eucCoord 0
  exact Measurable.ite
    ((measurableSet_le measurable_const h0).inter (measurableSet_lt h0 measurable_const))
    measurable_const measurable_const

/-- Exact $L^\infty(0, 1)$ potential for **Example 2** (`\label{example2}`, line 1408). -/
def example2Potential : Lp ℝ ∞ (domMeas 1 (intervalDomain 0 1)) :=
  (memLp_top_of_bound measurable_example2PotentialFun.aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ by
      unfold example2PotentialFun
      split_ifs <;> simp <;> norm_num)).toLp example2PotentialFun

theorem example2Potential_mem_admissible :
    example2Potential ∈ admissiblePotentialSet (intervalDomain 0 1) (1 / 2) (3 / 2) := by
  rw [example2Potential]
  exact memLp_toLp_mem_admissiblePotentialSet (Ω := intervalDomain 0 1)
    measurable_example2PotentialFun
    fun x ↦ by unfold example2PotentialFun; split_ifs <;> constructor <;> norm_num

/-- Pointwise function for **Example 3** (`\label{example3}`, lines 1514–1518). -/
def example3PotentialFun (x : Euc 1) : ℝ :=
  if x 0 < 3 / 10 then 1 / 2
  else if x 0 < 7 / 10 then 1
  else 3 / 2

private lemma measurable_example3PotentialFun : Measurable example3PotentialFun := by
  have h0 : Measurable (fun x : Euc 1 ↦ x 0) := measurable_eucCoord 0
  refine Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const measurable_const

/-- Exact $L^\infty(0, 1)$ potential for **Example 3** (`\label{example3}`, line 1514). -/
def example3Potential : Lp ℝ ∞ (domMeas 1 (intervalDomain 0 1)) :=
  (memLp_top_of_bound measurable_example3PotentialFun.aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ by
      unfold example3PotentialFun
      split_ifs <;> simp <;> norm_num)).toLp example3PotentialFun

theorem example3Potential_mem_admissible :
    example3Potential ∈ admissiblePotentialSet (intervalDomain 0 1) (1 / 2) (3 / 2) := by
  rw [example3Potential]
  exact memLp_toLp_mem_admissiblePotentialSet (Ω := intervalDomain 0 1)
    measurable_example3PotentialFun
    fun x ↦ by unfold example3PotentialFun; split_ifs <;> constructor <;> norm_num

/-- Pointwise function for **Example 4** (`\label{example4}`, lines 1526–1532) on `(0, 2.5)`,
resolved cleanly at the Lebesgue-null boundary point `x = 1.5` via half-open intervals. -/
def example4PotentialFun (x : Euc 1) : ℝ :=
  if x 0 < 1 / 2 then 1 / 2
  else if x 0 < 1 then 1
  else if x 0 < 3 / 2 then 1 / 2
  else if x 0 < 2 then 3 / 2
  else 1 / 2

private lemma measurable_example4PotentialFun : Measurable example4PotentialFun := by
  have h0 : Measurable (fun x : Euc 1 ↦ x 0) := measurable_eucCoord 0
  refine Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt h0 measurable_const) measurable_const measurable_const

/-- Exact $L^\infty(0, 2.5)$ potential for **Example 4** (`\label{example4}`, line 1526). -/
def example4Potential : Lp ℝ ∞ (domMeas 1 (intervalDomain 0 (5 / 2))) :=
  (memLp_top_of_bound measurable_example4PotentialFun.aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ by
      unfold example4PotentialFun
      split_ifs <;> simp <;> norm_num)).toLp example4PotentialFun

theorem example4Potential_mem_admissible :
    example4Potential ∈ admissiblePotentialSet (intervalDomain 0 (5 / 2)) (1 / 2) (3 / 2) := by
  rw [example4Potential]
  exact memLp_toLp_mem_admissiblePotentialSet (Ω := intervalDomain 0 (5 / 2))
    measurable_example4PotentialFun
    fun x ↦ by unfold example4PotentialFun; split_ifs <;> constructor <;> norm_num

/-- **Source note for Example 4 (`sn-article.tex` lines 1529–1530)**: the literal piecewise
definition assigns both `0.5` (`1.0 ≤ x ≤ 1.5`) and `1.5` (`1.5 ≤ x < 2.0`) at `x = 1.5`,
which cannot simultaneously hold as a single pointwise value; this only affects a single point
of Lebesgue measure zero, so `example4Potential` agrees a.e. -/
theorem example4_overlap_point_discrepancy :
    let x : ℝ := 3 / 2
    ((1 : ℝ) ≤ x ∧ x ≤ 3 / 2) ∧ ((3 / 2 : ℝ) ≤ x ∧ x < 2) ∧ (0.5 : ℝ) ≠ 1.5 := by
  norm_num

/-- Pointwise function for **Example 6** (`\label{example6}`, lines 1546–1551) on
$\Omega = (0, 1)^2$: `1.5` on the closed disk of radius `0.25` centered at `(0.5, 0.5)`, `0.5`
elsewhere. -/
def example6PotentialFun (x : Euc 2) : ℝ :=
  if (x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 then 3 / 2 else 1 / 2

private lemma measurable_example6PotentialFun : Measurable example6PotentialFun := by
  have h0 : Measurable (fun x : Euc 2 ↦ x 0) := measurable_eucCoord 0
  have h1 : Measurable (fun x : Euc 2 ↦ x 1) := measurable_eucCoord 1
  have hrad : Measurable (fun x : Euc 2 ↦ (x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) :=
    ((h0.sub_const _).pow_const 2).add ((h1.sub_const _).pow_const 2)
  exact Measurable.ite (measurableSet_le hrad measurable_const) measurable_const measurable_const

/-- Exact $L^\infty((0, 1)^2)$ potential for **Example 6** (`\label{example6}`, line 1546). -/
def example6Potential :
    Lp ℝ ∞ (domMeas 2 (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1))) :=
  (memLp_top_of_bound measurable_example6PotentialFun.aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ by
      unfold example6PotentialFun
      split_ifs <;> simp <;> norm_num)).toLp example6PotentialFun

theorem example6Potential_mem_admissible :
    example6Potential ∈
      admissiblePotentialSet (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) (1 / 2) (3 / 2) := by
  rw [example6Potential]
  exact memLp_toLp_mem_admissiblePotentialSet measurable_example6PotentialFun
    fun x ↦ by unfold example6PotentialFun; split_ifs <;> constructor <;> norm_num

/-- Pointwise function for **Example 7** (`\label{example7}`, lines 1575–1581) on
$\Omega = (0, 2)^2$: disjoint disks of radius `0.3` centered at `(0.6, 0.6)` (value `1`) and
`(1.4, 1.4)` (value `1.5`), and `0.5` elsewhere. -/
def example7PotentialFun (x : Euc 2) : ℝ :=
  if (x 0 - 3 / 5) ^ 2 + (x 1 - 3 / 5) ^ 2 ≤ (3 / 10) ^ 2 then 1
  else if (x 0 - 7 / 5) ^ 2 + (x 1 - 7 / 5) ^ 2 ≤ (3 / 10) ^ 2 then 3 / 2
  else 1 / 2

private lemma measurable_example7PotentialFun : Measurable example7PotentialFun := by
  have h0 : Measurable (fun x : Euc 2 ↦ x 0) := measurable_eucCoord 0
  have h1 : Measurable (fun x : Euc 2 ↦ x 1) := measurable_eucCoord 1
  have hr1 : Measurable (fun x : Euc 2 ↦ (x 0 - 3 / 5) ^ 2 + (x 1 - 3 / 5) ^ 2) :=
    ((h0.sub_const _).pow_const 2).add ((h1.sub_const _).pow_const 2)
  have hr2 : Measurable (fun x : Euc 2 ↦ (x 0 - 7 / 5) ^ 2 + (x 1 - 7 / 5) ^ 2) :=
    ((h0.sub_const _).pow_const 2).add ((h1.sub_const _).pow_const 2)
  refine Measurable.ite (measurableSet_le hr1 measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_le hr2 measurable_const) measurable_const measurable_const

/-- Disjointness of the two disks in **Example 7** (`0.8 * √2 > 0.6`). -/
theorem example7_disks_disjoint (x : Euc 2) :
    ¬ ((x 0 - 3 / 5) ^ 2 + (x 1 - 3 / 5) ^ 2 ≤ (3 / 10) ^ 2 ∧
       (x 0 - 7 / 5) ^ 2 + (x 1 - 7 / 5) ^ 2 ≤ (3 / 10) ^ 2) := by
  rintro ⟨h1, h2⟩
  have hsq1 : |x 0 - 3 / 5| ≤ 3 / 10 := by
    have : (x 0 - 3 / 5) ^ 2 ≤ (3 / 10) ^ 2 := by nlinarith [sq_nonneg (x 1 - 3 / 5)]
    exact abs_le.2 (abs_le_of_sq_le_sq' this (by norm_num))
  have hsq2 : |x 0 - 7 / 5| ≤ 3 / 10 := by
    have : (x 0 - 7 / 5) ^ 2 ≤ (3 / 10) ^ 2 := by nlinarith [sq_nonneg (x 1 - 7 / 5)]
    exact abs_le.2 (abs_le_of_sq_le_sq' this (by norm_num))
  linarith [(abs_le.1 hsq1).2, (abs_le.1 hsq2).1]

/-- Exact $L^\infty((0, 2)^2)$ potential for **Example 7** (`\label{example7}`, line 1575). -/
def example7Potential :
    Lp ℝ ∞ (domMeas 2 (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 2))) :=
  (memLp_top_of_bound measurable_example7PotentialFun.aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ by
      unfold example7PotentialFun
      split_ifs <;> simp <;> norm_num)).toLp example7PotentialFun

theorem example7Potential_mem_admissible :
    example7Potential ∈
      admissiblePotentialSet (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 2)) (1 / 2) (3 / 2) := by
  rw [example7Potential]
  exact memLp_toLp_mem_admissiblePotentialSet measurable_example7PotentialFun
    fun x ↦ by unfold example7PotentialFun; split_ifs <;> constructor <;> norm_num

end TestPotentials

end Papers.arxiv_2504_01360
