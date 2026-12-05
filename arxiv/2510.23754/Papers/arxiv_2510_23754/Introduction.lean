module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyali Chakraborty, Dorin Ervin Dutkay,
   "Some Plancherel identities for unbounded subsets of $\mathbb R$ in duality",
   arXiv:2510.23754, https://arxiv.org/abs/2510.23754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.LatticeFuglede.LatticeTheorem
public import PaperLib.Analysis.Fourier.SpectralMeasure.FugledeCorrespondence
public import PaperLib.Analysis.Fourier.SpectralMeasure.LinearSpectralPair
public import PaperLib.Analysis.Fourier.SpectralMeasure.SublatticePair
public import PaperLib.Analysis.Fourier.SpectralMeasure.UnboundedPedersen
public import Papers.arxiv_2510_23754.Defs
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Section 1 Introduction: Fuglede's Conjecture, Pedersen's Correspondence, and Lattice Tilings

Formalization of the Section 1 background theorems and definitions in Chakraborty and Dutkay,
*Some Plancherel identities for unbounded subsets of $\mathbb R$ in duality* (`arXiv:2510.23754v2`,
2025, revised `2026-03-04`), proved under standard Lean axioms:

* **Theorem 1.1 (`\label{th2.1}`, Fuglede 1974 Theorem I)**: `IsNikodymDomain`,
  `isNikodymDomain_def`, `isNikodymDomain_of_convex_isBounded`, `theorem_1_1`,
  `theorem_1_1_lebesgueSpectrum`, and the non-vacuity open unit-cube witness `unitCubeIoo`
  (`theorem_1_1_witness`).
* **Definition 1.2 (`\label{defsp}`) & Conjecture 1.3 (`\label{conFu}`)**: `fugledeConjecture`
  (defined in `Papers/arxiv_2510_23754/Defs.lean`, wrapping `MeasureTheory.FugledeConjecture`).
* **Definition 1.4 (`\label{defp1}`, finite-measure coincidence, Pedersen Cor. 1.11)**:
  `definition_1_4_finite_iff` (and `definition_1_4_finite_iff_1D`), showing `IsSpectralSet Ω ↔
  IsUnboundedSpectralSet Ω` when `0 < volume Ω < ⊤`.
* **Theorem 1.5 (`\label{thp5}`, Pedersen 1987 Theorem 2.2)**: `theorem_1_5` (equivalence on
  arbitrary connected open sets `Ω ⊆ ℝ^d`), `theorem_1_5_finite` (finite-measure specialization),
  positive infinite-measure witness `theorem_1_5_witness_univ`, and negative connected open
  witness `theorem_1_5_witness_halfLine`.
* **Theorem 1.6 (`\label{thf1}`, Fuglede 1974 lattice theorem)**: `theorem_1_6` (for
  `TilesSpaceBy Ω (matrixLattice A)`), `theorem_1_6_tileWith` (for `IsTranslationalTileWith`),
  and the non-degenerate 2D scaled-lattice witness `theorem_1_6_witness`.
* **Equation (1.1) (`\label{eqdil1}`) & Theorem 1.7 (`\label{th5.9}`, Pedersen sublattice
  theorem)**: `eq_1_1`, `matrixTransposeActionMeasure_support_image`, `theorem_1_7`, and the
  non-identity matrix cylinder witness `theorem_1_7_witness`.

## Main declarations

* `Papers.arxiv_2510_23754.IsNikodymDomain`
* `Papers.arxiv_2510_23754.isNikodymDomain_def`
* `Papers.arxiv_2510_23754.isNikodymDomain_of_convex_isBounded`
* `Papers.arxiv_2510_23754.theorem_1_1`
* `Papers.arxiv_2510_23754.theorem_1_1_lebesgueSpectrum`
* `Papers.arxiv_2510_23754.unitCubeIoo`
* `Papers.arxiv_2510_23754.theorem_1_1_witness`
* `Papers.arxiv_2510_23754.definition_1_4_finite_iff`
* `Papers.arxiv_2510_23754.definition_1_4_finite_iff_1D`
* `Papers.arxiv_2510_23754.theorem_1_5`
* `Papers.arxiv_2510_23754.theorem_1_5_finite`
* `Papers.arxiv_2510_23754.theorem_1_5_witness_univ`
* `Papers.arxiv_2510_23754.theorem_1_5_witness_halfLine`
* `Papers.arxiv_2510_23754.theorem_1_6`
* `Papers.arxiv_2510_23754.theorem_1_6_tileWith`
* `Papers.arxiv_2510_23754.theorem_1_6_witness`
* `Papers.arxiv_2510_23754.eq_1_1`
* `Papers.arxiv_2510_23754.matrixTransposeActionMeasure_support_image`
* `Papers.arxiv_2510_23754.theorem_1_7`
* `Papers.arxiv_2510_23754.theorem_1_7_witness`

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * Theorem 1.1 (`\label{th2.1}`): `IsNikodymDomain`,
    `isNikodymDomain_of_convex_isBounded`, `theorem_1_1`, `theorem_1_1_lebesgueSpectrum`,
    `theorem_1_1_witness`
  * Definition 1.2 (`\label{defsp}`): `MeasureTheory.IsSpectralSet`,
    `MeasureTheory.TilesSpaceBy`
  * Conjecture 1.3 (`\label{conFu}`): `fugledeConjecture`
  * Definition 1.4 (`\label{defp1}`):
    `MeasureTheory.HasSpectralPairMeasure`, `MeasureTheory.IsUnboundedSpectralSet`,
    `definition_1_4_finite_iff`, `definition_1_4_finite_iff_1D`
  * Theorem 1.5 (`\label{thp5}`): `theorem_1_5`, `theorem_1_5_finite`,
    `theorem_1_5_witness_univ`, `theorem_1_5_witness_halfLine`
  * Theorem 1.6 (`\label{thf1}`): `theorem_1_6`, `theorem_1_6_tileWith`,
    `theorem_1_6_witness`
  * Theorem 1.7 (`\label{th5.9}`): `theorem_1_7`,
    `theorem_1_7_witness`
  * Equation (1.1) (`\label{eqdil1}`): `eq_1_1`,
    `matrixTransposeActionMeasure_support_image`
-/

public section
noncomputable section

namespace Papers.arxiv_2510_23754

open Complex Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix Pointwise
  RealInnerProductSpace Topology

/-! ### 1. Nikodym domains and Fuglede's 1974 correspondence (Theorem 1.1) -/

/-- An open subset `Ω ⊆ ℝ^d` of finite Lebesgue measure is a **Nikodym domain** (Poincaré
region) if there exists a finite Poincaré constant `C ≥ 0` bounding the `L^2(Ω)` deviation from
the mean by `C` times the `L^2(Ω)` norm of the weak gradient on `TauCeti.W1p volume ⟨Ω,
  hopen⟩ 2`. -/
@[expose] def IsNikodymDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (hopen : IsOpen Ω), volume Ω < ⊤ ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⟨Ω, hopen⟩ 2,
        eLpNorm (fun x ↦ TauCeti.W1p.value u x -
            ⨍ y in Ω, TauCeti.W1p.value u y ∂volume) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C *
            eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient u x‖) 2 (volume.restrict Ω)

/-- Unfolding lemma for `IsNikodymDomain`. -/
theorem isNikodymDomain_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsNikodymDomain Ω =
      (∃ (hopen : IsOpen Ω), volume Ω < ⊤ ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⟨Ω, hopen⟩ 2,
            eLpNorm (fun x ↦ TauCeti.W1p.value u x -
                ⨍ y in Ω, TauCeti.W1p.value u y ∂volume) 2 (volume.restrict Ω) ≤
              ENNReal.ofReal C *
                eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient u x‖) 2 (volume.restrict Ω)) := rfl

/-- Every nonempty open bounded convex subset `Ω ⊆ ℝ^d` is a Nikodym domain, via the
Poincaré–Wirtinger inequality on `TauCeti.W1p`. -/
theorem isNikodymDomain_of_convex_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) :
    IsNikodymDomain Ω := by
  have hfin : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top
  have hpos : volume Ω ≠ 0 := (hopen.measure_pos volume hne).ne'
  refine ⟨hopen, hfin,
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      Metric.diam Ω ^ (finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) /
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real Ω,
    by positivity, fun u ↦ ?_⟩
  have hpw := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Omega := ⟨Ω, hopen⟩) (p := 2) (S := Ω)
    (by simp) hconv hb hopen.measurableSet.nullMeasurableSet Subset.rfl hpos u
  rw [Lp.eNorm_def, ← MeasureTheory.eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at hpw
  exact hpw

/-- **Theorem 1.1 (`\label{th2.1}`, Fuglede 1974 Theorem I)**: let `Ω ⊆ ℝ^d` be a connected
Nikodym domain (open, connected, finite measure, and satisfying the `L^2` Poincaré inequality).
Then the partial differential operators `D_j = (2π i)^{-1} ∂/∂x_j` admit commuting self-adjoint
extensions on `L^2(Ω)` (`HasMomentumExtensionProperty Ω`) if and only if `Ω` is a spectral set
(`IsSpectralSet Ω`, equivalently `∃ Λ, HasLebesgueSpectrum Ω Λ`). -/
theorem theorem_1_1 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconn : IsConnected Ω) (hnik : IsNikodymDomain Ω) :
    HasMomentumExtensionProperty Ω ↔ IsSpectralSet Ω := by
  rcases hnik with ⟨hopen, hfin, _⟩
  have hpos : 0 < volume Ω := hopen.measure_pos volume hconn.nonempty
  exact hasMomentumExtensionProperty_iff_isSpectralSet_of_isConnected hopen hconn hpos hfin

/-- **Theorem 1.1 (`\label{th2.1}`, explicit exponential orthogonal basis form)**: on a connected
Nikodym domain `Ω ⊆ ℝ^d`, `HasMomentumExtensionProperty Ω` holds if and only if there exists
`Λ ⊆ ℝ^d` such that `{e_λ : λ ∈ Λ}` forms an orthogonal basis for `L^2(Ω)`
(`HasLebesgueSpectrum Ω Λ`). -/
theorem theorem_1_1_lebesgueSpectrum {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconn : IsConnected Ω) (hnik : IsNikodymDomain Ω) :
    HasMomentumExtensionProperty Ω ↔ ∃ Λ, HasLebesgueSpectrum Ω Λ :=
  (theorem_1_1 hconn hnik).trans exists_hasLebesgueSpectrum_iff_isSpectralSet.symm

/-- The open unit cube `(0, 1)^d` in `ℝ^d`. -/
@[expose] def unitCubeIoo (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Unfolding lemma for `unitCubeIoo`. -/
theorem unitCubeIoo_def (d : ℕ) :
    unitCubeIoo d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := rfl

@[simp] theorem mem_unitCubeIoo_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeIoo d ↔ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- `unitCubeIoo d` is open in `ℝ^d`. -/
theorem isOpen_unitCubeIoo (d : ℕ) : IsOpen (unitCubeIoo d) := by
  have heq : unitCubeIoo d =
      ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [unitCubeIoo_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- `unitCubeIoo d` is nonempty for every dimension `d`. -/
theorem nonempty_unitCubeIoo (d : ℕ) : (unitCubeIoo d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- `unitCubeIoo d` is convex in `ℝ^d`. -/
theorem convex_unitCubeIoo (d : ℕ) : Convex ℝ (unitCubeIoo d) := by
  have heq : unitCubeIoo d =
      ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [unitCubeIoo_def]
  rw [heq]
  exact convex_iInter fun i ↦ (convex_Ioo (0 : ℝ) 1).linear_preimage _

/-- `unitCubeIoo d` is connected in `ℝ^d`. -/
theorem isConnected_unitCubeIoo (d : ℕ) : IsConnected (unitCubeIoo d) :=
  ((convex_unitCubeIoo d).isPathConnected (nonempty_unitCubeIoo d)).isConnected

/-- `unitCubeIoo d` is bounded in `ℝ^d`. -/
theorem isBounded_unitCubeIoo (d : ℕ) : Bornology.IsBounded (unitCubeIoo d) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨√(d : ℝ), fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hxi := (mem_unitCubeIoo_iff.mp hx) i
        rw [Real.norm_of_nonneg hxi.1.le, sq_le_one_iff_abs_le_one,
          abs_of_nonneg hxi.1.le]
        exact hxi.2.le
    _ = (d : ℝ) := by simp

/-- `unitCubeIoo d` is a Nikodym domain in `ℝ^d`. -/
theorem isNikodymDomain_unitCubeIoo (d : ℕ) : IsNikodymDomain (unitCubeIoo d) :=
  isNikodymDomain_of_convex_isBounded (isOpen_unitCubeIoo d) (nonempty_unitCubeIoo d)
    (convex_unitCubeIoo d) (isBounded_unitCubeIoo d)

private lemma unitCubeIoo_ae_eq_unitCubeIco (d : ℕ) :
    unitCubeIoo d =ᵐ[volume] unitCubeIco d := by
  have hsub1 : unitCubeIoo d \ unitCubeIco d = ∅ := by
    ext x
    simp only [Set.mem_sdiff, mem_unitCubeIoo_iff, mem_unitCubeIco_iff, Set.mem_Ioo,
      Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    exact hx2 fun i ↦ ⟨(hx1 i).1.le, (hx1 i).2⟩
  let projLM : Fin d → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hsub2 : unitCubeIco d \ unitCubeIoo d ⊆
      ⋃ i : Fin d, ((LinearMap.ker (projLM i) :
        Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    rw [Set.mem_sdiff, mem_unitCubeIco_iff, mem_unitCubeIoo_iff] at hx
    rcases hx with ⟨hx1, hnot⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change x i = 0
    exact le_antisymm (not_lt.mp fun hpos ↦ hi ⟨hpos, (hx1 i).2⟩) (hx1 i).1
  refine ae_eq_set.mpr ⟨?_, measure_mono_null hsub2 (measure_iUnion_null fun i ↦ ?_)⟩
  · rw [hsub1, measure_empty]
  · refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker (projLM i) :=
      htop ▸ Submodule.mem_top
    change EuclideanSpace.single i (1 : ℝ) i = 0 at hmem
    simp at hmem

/-- Non-vacuity witness for Theorem 1.1: for every `d : ℕ`, the open unit cube `(0, 1)^d` is a
connected Nikodym domain admitting commuting self-adjoint momentum extensions and forming a
spectral set. -/
theorem theorem_1_1_witness (d : ℕ) :
    IsConnected (unitCubeIoo d) ∧ IsNikodymDomain (unitCubeIoo d) ∧
      HasMomentumExtensionProperty (unitCubeIoo d) ∧ IsSpectralSet (unitCubeIoo d) := by
  have hconn := isConnected_unitCubeIoo d
  have hnik := isNikodymDomain_unitCubeIoo d
  have hspec : IsSpectralSet (unitCubeIoo d) :=
    (isSpectralSet_unitCubeIco d).congr_ae (isOpen_unitCubeIoo d).measurableSet
      (unitCubeIoo_ae_eq_unitCubeIco d).symm
  exact ⟨hconn, hnik, (theorem_1_1 hconn hnik).mpr hspec, hspec⟩

/-! ### 2. Spectral pairs and Pedersen's characterization (Definition 1.4 & Theorem 1.5) -/

/-- **Definition 1.4 (`\label{defp1}`, finite-measure coincidence, Pedersen Corollary 1.11)**:
when `Ω ⊆ ℝ^d` has positive finite Lebesgue measure (`0 < volume Ω < ⊤`), `Ω` is a spectral set
in the sense of Definition 1.2 (`IsSpectralSet Ω`) if and only if `Ω` is an unbounded spectral set
in the sense of Definition 1.4 (`IsUnboundedSpectralSet Ω`). -/
theorem definition_1_4_finite_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsSpectralSet Ω ↔ IsUnboundedSpectralSet Ω :=
  isSpectralSet_iff_isUnboundedSpectralSet hpos hfin

/-- One-dimensional specialization of `definition_1_4_finite_iff` for subsets of `ℝ^1`. -/
theorem definition_1_4_finite_iff_1D {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsSpectralSet Ω ↔ IsUnboundedSpectralSet Ω :=
  definition_1_4_finite_iff hpos hfin

/-- **Theorem 1.5 (`\label{thp5}`, `Unbounded_revised_version.tex`, Pedersen 1987 Theorem 2.2)**:
let `Ω ⊆ ℝ^d` be an arbitrary connected open set (without finite-measure or Nikodym
assumptions). Then the partial differential operators `D_j = (2π i)^{-1} ∂/∂x_j` admit
commuting self-adjoint extensions on `L^2(Ω)` (`HasMomentumExtensionProperty Ω`) if and only
if `Ω` is an unbounded spectral set (`IsUnboundedSpectralSet Ω`). -/
theorem theorem_1_5 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) :
    HasMomentumExtensionProperty Ω ↔ IsUnboundedSpectralSet Ω :=
  hasMomentumExtensionProperty_iff_isUnboundedSpectralSet_of_isConnected hopen hconn

/-- **Theorem 1.5 (finite-measure specialization)**: on a connected open set `Ω ⊆ ℝ^d` of
finite Lebesgue measure (`volume Ω < ⊤`), `HasMomentumExtensionProperty Ω ↔ IsSpectralSet Ω`
without requiring an explicit Nikodym Poincaré inequality (`0 < volume Ω` is automatic from
`hopen` and `hconn.nonempty`). -/
theorem theorem_1_5_finite {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hfin : volume Ω < ⊤) :
    HasMomentumExtensionProperty Ω ↔ IsSpectralSet Ω :=
  (theorem_1_5 hopen hconn).trans
    (definition_1_4_finite_iff (hopen.measure_pos volume hconn.nonempty) hfin).symm

/-- Positive infinite-measure witness for Theorem 1.5 (`[NeZero d]`): `ℝ^d = Set.univ` is open,
connected, has infinite Lebesgue measure (`volume Set.univ = ⊤`), satisfies
`HasMomentumExtensionProperty`, and is an unbounded spectral set (`IsUnboundedSpectralSet`). -/
theorem theorem_1_5_witness_univ (d : ℕ) [NeZero d] :
    IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsConnected (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = ⊤ ∧
      HasMomentumExtensionProperty (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsUnboundedSpectralSet (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨isOpen_univ, isConnected_univ, by simp,
    hasMomentumExtensionProperty_univ, isUnboundedSpectralSet_univ⟩

/-- Negative connected open witness for Theorem 1.5: the open positive half-line
`(0, ∞) ⊂ ℝ^1` (`halfLineSet`) is open and connected, yet neither admits commuting
self-adjoint momentum extensions nor is an unbounded spectral set. -/
theorem theorem_1_5_witness_halfLine :
    IsOpen halfLineSet ∧ IsConnected halfLineSet ∧
      ¬ HasMomentumExtensionProperty halfLineSet ∧ ¬ IsUnboundedSpectralSet halfLineSet :=
  ⟨isOpen_halfLineSet, isConnected_halfLineSet,
    not_hasMomentumExtensionProperty_halfLineSet, not_isUnboundedSpectralSet_halfLineSet⟩

/-! ### 3. Fuglede's lattice theorem (Theorem 1.6) -/

/-- **Theorem 1.6 (`\label{thf1}`, Fuglede 1974 lattice theorem)**: let `Ω ⊆ ℝ^d` be a measurable
subset of finite Lebesgue measure and let `A` be an invertible `d × d` real matrix (`A.det ≠ 0`).
Then `Ω` tiles `ℝ^d` by translations along the lattice `A ℤ^d` (`matrixLattice A`) if and only if
the dual lattice `(A^T)^{-1} ℤ^d` (`dualMatrixLattice A`) is an exponential orthogonal basis of
`L^2(Ω)`. -/
theorem theorem_1_6 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    TilesSpaceBy Ω (matrixLattice A) ↔ IsExponentialOrthogonalBasis Ω (dualMatrixLattice A) := by
  have htile_iff : TilesSpaceBy Ω (matrixLattice A) ↔
      IsTranslationalTileWith Ω (matrixLattice A) := by
    rw [tilesSpaceBy_iff_sdiff_null, isTranslationalTileWith_iff]
    refine ⟨fun ⟨_, hcnt, hdisj, hcov⟩ ↦ ?_,
      fun ⟨_, _, _, hcnt, hdisj, hcov⟩ ↦ ⟨hmeas, hcnt, hdisj, hcov⟩⟩
    have hpos : 0 < volume Ω := by
      by_contra hnot
      have hvol0 : volume Ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
      have hunion0 : volume (⋃ t ∈ matrixLattice A, t +ᵥ Ω) = 0 :=
        (measure_biUnion_null_iff hcnt).mpr fun t _ ↦ by rw [measure_vadd, hvol0]
      have huniv0 : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
        measure_mono_null (fun x _ ↦ by
          by_cases hx : x ∈ ⋃ t ∈ matrixLattice A, t +ᵥ Ω
          · exact Or.inr hx
          · exact Or.inl ⟨Set.mem_univ x, hx⟩) (measure_union_null hcov hunion0)
      exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' huniv0
    exact ⟨hmeas, hpos, hfin, hcnt, hdisj, hcov⟩
  exact htile_iff.trans
    (isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual hA Ω)

/-- Direct `IsTranslationalTileWith` form of Theorem 1.6 (`\label{thf1}`). -/
theorem theorem_1_6_tileWith {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    IsTranslationalTileWith Ω (matrixLattice A) ↔
      IsExponentialOrthogonalBasis Ω (dualMatrixLattice A) :=
  isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual hA Ω

/-- Non-degenerate 2D witness for Theorem 1.6: for `A = 2 • I_2` and `Ω = [0, 2)^2`, `det A ≠ 0`,
`Ω` tiles `ℝ^2` by `A ℤ^2`, and `(A^T)^{-1} ℤ^2` is an exponential orthogonal basis of `L^2(Ω)`. -/
theorem theorem_1_6_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2}
    A.det ≠ 0 ∧ MeasurableSet Ω ∧ volume Ω < ⊤ ∧
      TilesSpaceBy Ω (matrixLattice A) ∧
      IsExponentialOrthogonalBasis Ω (dualMatrixLattice A) := by
  dsimp only
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  have htileWith := isTranslationalTileWith_two_smul_unitCubeIco_finTwo
  have htile : TilesSpaceBy {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2}
      (matrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
    tilesSpaceBy_iff_sdiff_null.mpr ⟨htileWith.measurableSet, htileWith.countable,
      fun t₁ ht₁ t₂ ht₂ hne ↦ htileWith.measure_inter_eq_zero ht₁ ht₂ hne,
      htileWith.measure_univ_sdiff_eq_zero⟩
  exact ⟨hdet, htileWith.measurableSet, htileWith.volume_lt_top, htile,
    isExponentialOrthogonalBasis_two_smul_unitCubeIco_finTwo⟩

/-! ### 4. Matrix transpose action on measures and sublattice spectral pairs (Eq. 1.1 & Thm 1.7) -/

/-- **Equation (1.1) (`\label{eqdil1}`, `Unbounded_revised_version.tex`)**: for an invertible real
`d × d` matrix `A` (`hA : A.det ≠ 0`), a locally finite Borel measure `μ` on `ℝ^d`, and a
compactly supported continuous function `f`, integration against `A^T μ`
(`matrixTransposeActionMeasure A μ`) satisfies
`∫ f d(A^T μ) = |det (A^T)^{-1}| ∫ f((A^T)^{-1} x) dμ(x)`. -/
theorem eq_1_1 {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∫ x, f x ∂matrixTransposeActionMeasure A μ =
      |(Aᵀ)⁻¹.det| • ∫ x, f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ x) ∂μ :=
  integral_matrixTransposeActionMeasure_of_continuous_hasCompactSupport hA hf hcs

/-- **Support pushforward (`Unbounded_revised_version.tex`)**: if `μ` is supported on a
measurable set `Λ`
(`μ Λᶜ = 0`) and `det A ≠ 0`, then `A^T μ` is supported on `(A^T)^{-1} Λ`. -/
theorem matrixTransposeActionMeasure_support_image {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ) (hcompl : μ Λᶜ = 0) :
    matrixTransposeActionMeasure A μ (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) '' Λ)ᶜ) = 0 :=
  matrixTransposeActionMeasure_compl_image_eq_zero hA hΛ hcompl

/-- **Theorem 1.7 (`\label{th5.9}`, `Unbounded_revised_version.tex`, Pedersen sublattice theorem)**:
write `ℝ^{d₁ + d₂} = ℝ^{d₁} × ℝ^{d₂}` and let `A` be an invertible `(d₁ + d₂) × (d₁ + d₂)`
real matrix (`hA : A.det ≠ 0`). Then `Ω` tiles `ℝ^{d₁ + d₂}` by the discrete subgroup
`T = A(ℤ^{d₁} × {0})` (`sublatticeTileSet d₁ d₂ A`) if and only if `Ω` admits the pair measure
`A^T (δ_{ℤ^{d₁}} × m_{d₂})` (`sublatticePairMeasure d₁ d₂ A`), and this pair measure is
supported on the dual set `T^*` (`dualSublatticeSet d₁ d₂ A`). -/
theorem theorem_1_7 (d₁ d₂ : ℕ) {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ}
    (hA : A.det ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) :
    (TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ A) ↔
      HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ A)) ∧
    sublatticePairMeasure d₁ d₂ A (dualSublatticeSet d₁ d₂ A)ᶜ = 0 :=
  ⟨tilesSpaceBy_sublatticeTileSet_iff_hasSpectralPairMeasure d₁ d₂ hA Ω,
    sublatticePairMeasure_compl_dualSublatticeSet d₁ d₂ hA⟩

/-- Non-identity matrix infinite-volume open cylinder witness for Theorem 1.7 (`[NeZero d₂]`):
for `A = 2 • I_{d₁ + d₂}` and `Ω = A((0, 1)^{d₁} × ℝ^{d₂})`, `det A ≠ 0`, `A ≠ 1`, `Ω` is open
with `volume Ω = ⊤`, and `(Ω, sublatticePairMeasure d₁ d₂ A)` is a tiling spectral pair. -/
theorem theorem_1_7_witness (d₁ d₂ : ℕ) [NeZero d₂] :
    ∃ (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))),
      A.det ≠ 0 ∧ A ≠ 1 ∧ IsOpen Ω ∧ volume Ω = ⊤ ∧
      TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ A) ∧
      HasSpectralPairMeasure Ω (sublatticePairMeasure d₁ d₂ A) :=
  exists_nonId_matrix_sublattice_witness d₁ d₂

end Papers.arxiv_2510_23754
