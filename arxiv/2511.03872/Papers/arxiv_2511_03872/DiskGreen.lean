module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, Clayton McDonald, "Complex
   analytic proofs of two probabilistic theorems", arXiv:2511.03872,
   https://arxiv.org/abs/2511.03872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.PDE.GreenFunction.Planar

import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.PlanarHarmonic
import PaperLib.Analysis.PDE.PlanarPoisson.GreenDisk
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.PDE.Harnack.Convergence

/-!
# The Green's Function of the Punctured Disk

This module formalizes Section 4 ("The Green's Function of the Punctured Disk") of Greg Markowsky
and Clayton McDonald, *Complex analytic proofs of two probabilistic theorems* (`arXiv:2511.03872v1`)
under standard Lean axioms.

We formalize the classical Green's function `IsGreenFunctionOn Ω a G` with boundary vanishing in
the Riemann sphere `OnePoint ℂ`, establish the boundary filter equivalences for bounded domains
(specifically the open unit disk `Metric.ball (0 : ℂ) 1`) and unbounded domains (where `∞` lies
in the Riemann-sphere frontier), verify that the explicit unit-disk Green's function `diskGreen`
satisfies `IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a`, prove uniqueness on the punctured unit
disk, and prove Theorem 3 (`hasSum_diskGreenTerm_of_exp_eq`) directly by the paper's complex
analytic method: rotational and branch invariance reducing to `a ∈ (0, 1)`, harmonicity of the
series via monotone Harnack convergence (`TauCeti.harmonicOnNhd_iSup_of_monotone`), logarithmic
singularity at `z = a` via `dslope`, boundary vanishing on `Metric.sphere (0 : ℂ) 1`, uniform
boundedness near `0` with removable harmonic singularity
(`Complex.Uniformization.harmonicOnNhd_removable_singularity`), and Green's function uniqueness.

## Main declarations

- `Papers.arxiv_2511_03872.IsGreenFunctionOn`: classical Green's function predicate on `Ω : Set ℂ`
  with pole `a : ℂ` and boundary taken in `OnePoint ℂ`.
- `Papers.arxiv_2511_03872.isGreenFunctionOn_def` & `isGreenFunctionOn_iff`: definitional and
  flat-conjunction characterizations of `IsGreenFunctionOn`.
- `Papers.arxiv_2511_03872.comap_coe_nhdsWithin_onePoint_image`,
  `frontier_onePoint_image_ball`, & `tendsto_frontier_onePoint_ball_iff`: Riemann-sphere boundary
  identifications and equivalence between boundary vanishing on `Metric.ball (0 : ℂ) 1` and
  Euclidean boundary vanishing on `Metric.sphere (0 : ℂ) 1`.
- `Papers.arxiv_2511_03872.infty_mem_frontier_onePoint_image_of_not_isBounded` &
  `comap_coe_nhdsWithin_onePoint_image_infty`: characterization of the boundary point `∞` and its
  approach filter for unbounded domains `Ω : Set ℂ`.
- `Papers.arxiv_2511_03872.diskGreen`: explicit Green's function
  `Real.log (‖1 - starRingEnd ℂ a * z‖ / ‖a - z‖)` of the open unit disk.
- `Papers.arxiv_2511_03872.isGreenFunctionOn_diskGreen` & `eqOn_of_isGreenFunctionOn_ball`:
  verification and uniqueness of the classical Green's function on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2511_03872.diskGreenTerm` & `diskGreenSeries`: summands and doubly-infinite
  series over `ℤ` for the unit-disk Green's function.
- `Papers.arxiv_2511_03872.hasSum_diskGreenTerm_of_exp_eq` &
  `tsum_diskGreenTerm_eq_of_exp_eq`: branch independence and convergence for arbitrary complex
  logarithms `aLog`, `zLog` with `Complex.exp aLog = a` and `Complex.exp zLog = z`.
- `Papers.arxiv_2511_03872.summable_diskGreenTerm`, `hasSum_diskGreen`, `diskGreen_eq_tsum`, &
  `eq_diskGreenSeries_of_isGreenFunctionOn`: summability and exact series identity on the punctured
  unit disk.

## Source correspondence

- Classical Green's function on `Ω ⊆ ℂ` with boundary in `OnePoint ℂ`:
  `IsGreenFunctionOn`, `isGreenFunctionOn_def`, `isGreenFunctionOn_iff`.
- Explicit unit-disk Green's function and uniqueness (`main.tex` line 389): `diskGreen`,
  `diskGreen_symm`, `diskGreen_eq_planarGreenKernel`, `isGreenFunctionOn_diskGreen`,
  `eqOn_of_isGreenFunctionOn_ball`.
- Doubly-infinite series expansion of `G_𝔻(a, z)`: `diskGreenTerm`,
  `diskGreenSeries`, `summable_diskGreenTerm`, `hasSum_diskGreen`, `diskGreen_eq_tsum`,
  `hasSum_diskGreenTerm_of_exp_eq`, `eq_diskGreenSeries_of_isGreenFunctionOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate OnePoint

namespace Papers.arxiv_2511_03872

/-! ### Classical Green's Function and Riemann Sphere Boundary -/

/-- A function `G : ℂ → ℝ` is a classical Green's function on a domain `Ω : Set ℂ` with pole
`a : ℂ` if `G` is harmonic and strictly positive on `Ω \ {a}`, vanishes along `Ω` at every point
of the boundary of `Ω` in the Riemann sphere `OnePoint ℂ`, and `z ↦ G z + Real.log ‖a - z‖`
extends across `a` to a function continuous and harmonic at `a`. -/
def IsGreenFunctionOn (Ω : Set ℂ) (a : ℂ) (G : ℂ → ℝ) : Prop :=
  (InnerProductSpace.HarmonicOnNhd G (Ω \ {a}) ∧ ∀ z ∈ Ω \ {a}, 0 < G z) ∧
  (∀ ζ ∈ frontier (OnePoint.some '' Ω),
    Filter.Tendsto G (Filter.comap OnePoint.some (𝓝[OnePoint.some '' Ω] ζ)) (𝓝 0)) ∧
  (∃ h : ℂ → ℝ, ContinuousAt h a ∧ InnerProductSpace.HarmonicAt h a ∧
    Set.EqOn h (fun z ↦ G z + Real.log ‖a - z‖) (Ω \ {a}))

/-- Definitional equivalence for `IsGreenFunctionOn`. -/
theorem isGreenFunctionOn_def (Ω : Set ℂ) (a : ℂ) (G : ℂ → ℝ) :
    IsGreenFunctionOn Ω a G ↔
      (InnerProductSpace.HarmonicOnNhd G (Ω \ {a}) ∧ ∀ z ∈ Ω \ {a}, 0 < G z) ∧
      (∀ ζ ∈ frontier (OnePoint.some '' Ω),
        Filter.Tendsto G (Filter.comap OnePoint.some (𝓝[OnePoint.some '' Ω] ζ)) (𝓝 0)) ∧
      (∃ h : ℂ → ℝ, ContinuousAt h a ∧ InnerProductSpace.HarmonicAt h a ∧
        Set.EqOn h (fun z ↦ G z + Real.log ‖a - z‖) (Ω \ {a})) :=
  Iff.rfl

/-- Characterization of `IsGreenFunctionOn` as a flat conjunction of its four conditions. -/
@[simp, grind =]
theorem isGreenFunctionOn_iff (Ω : Set ℂ) (a : ℂ) (G : ℂ → ℝ) :
    IsGreenFunctionOn Ω a G ↔
      InnerProductSpace.HarmonicOnNhd G (Ω \ {a}) ∧
      (∀ z ∈ Ω \ {a}, 0 < G z) ∧
      (∀ ζ ∈ frontier (OnePoint.some '' Ω),
        Filter.Tendsto G (Filter.comap OnePoint.some (𝓝[OnePoint.some '' Ω] ζ)) (𝓝 0)) ∧
      (∃ h : ℂ → ℝ, ContinuousAt h a ∧ InnerProductSpace.HarmonicAt h a ∧
        Set.EqOn h (fun z ↦ G z + Real.log ‖a - z‖) (Ω \ {a})) := by
  rw [isGreenFunctionOn_def, and_assoc]

/-- A finite complex point `z` lies in the closure of `OnePoint.some '' Ω` in `OnePoint ℂ` if and
only if `z` lies in the closure of `Ω` in `ℂ`. -/
theorem mem_closure_onePoint_image_coe_iff {Ω : Set ℂ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ closure (OnePoint.some '' Ω) ↔ z ∈ closure Ω := by
  rw [mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhdsWithin_neBot,
    OnePoint.nhdsWithin_coe_image, Filter.map_neBot_iff]

/-- A finite complex point `z` lies in the interior of `OnePoint.some '' Ω` in `OnePoint ℂ` if
and only if `z` lies in the interior of `Ω` in `ℂ`. -/
theorem mem_interior_onePoint_image_coe_iff {Ω : Set ℂ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ interior (OnePoint.some '' Ω) ↔ z ∈ interior Ω := by
  constructor
  · intro hz
    have hopen : IsOpen (OnePoint.some ⁻¹' interior (OnePoint.some '' Ω)) :=
      isOpen_interior.preimage OnePoint.continuous_coe
    have hsub : OnePoint.some ⁻¹' interior (OnePoint.some '' Ω) ⊆ Ω := by
      intro w hw
      have hw' : OnePoint.some w ∈ OnePoint.some '' Ω := interior_subset hw
      exact (OnePoint.coe_injective.mem_set_image).1 hw'
    exact interior_maximal hsub hopen hz
  · intro hz
    have hopen : IsOpen (OnePoint.some '' interior Ω) :=
      OnePoint.isOpenMap_coe _ isOpen_interior
    have hsub : OnePoint.some '' interior Ω ⊆ OnePoint.some '' Ω :=
      Set.image_mono interior_subset
    exact interior_maximal hsub hopen (Set.mem_image_of_mem _ hz)

/-- A finite complex point `z` belongs to the Riemann-sphere frontier of `OnePoint.some '' Ω` if
and only if `z` belongs to the Euclidean frontier of `Ω`. -/
theorem mem_frontier_onePoint_image_coe_iff {Ω : Set ℂ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ frontier (OnePoint.some '' Ω) ↔ z ∈ frontier Ω := by
  simp only [frontier, Set.mem_sdiff, mem_closure_onePoint_image_coe_iff,
    mem_interior_onePoint_image_coe_iff]

/-- Pulling back the punctured/restricted neighborhood filter `𝓝[OnePoint.some '' Ω] z` at a
finite point `z : ℂ` along `OnePoint.some` recovers `𝓝[Ω] z`. -/
theorem comap_coe_nhdsWithin_onePoint_image (Ω : Set ℂ) (z : ℂ) :
    Filter.comap OnePoint.some (𝓝[OnePoint.some '' Ω] (z : OnePoint ℂ)) = 𝓝[Ω] z := by
  rw [OnePoint.nhdsWithin_coe_image, Filter.comap_map OnePoint.coe_injective]

/-- If `Ω : Set ℂ` is unbounded, then `∞` belongs to the Riemann-sphere frontier of
`OnePoint.some '' Ω`. -/
theorem infty_mem_frontier_onePoint_image_of_not_isBounded {Ω : Set ℂ}
    (hΩ : ¬ Bornology.IsBounded Ω) :
    (∞ : OnePoint ℂ) ∈ frontier (OnePoint.some '' Ω) := by
  refine ⟨?_, ?_⟩
  · rw [mem_closure_iff_nhds_basis OnePoint.hasBasis_nhds_infty]
    rintro s ⟨_, hs_cpt⟩
    have hnot_sub : ¬ (Ω ⊆ s) := fun hsub ↦ hΩ (hs_cpt.isBounded.subset hsub)
    obtain ⟨z, hzΩ, hzs⟩ := Set.not_subset.mp hnot_sub
    exact ⟨OnePoint.some z, Set.mem_image_of_mem _ hzΩ, Or.inl (Set.mem_image_of_mem _ hzs)⟩
  · intro h_int
    exact OnePoint.infty_notMem_image_coe (interior_subset h_int)

/-- If `Ω : Set ℂ` is bounded, then `∞` does not belong to the Riemann-sphere frontier of
`OnePoint.some '' Ω`. -/
theorem infty_notMem_frontier_onePoint_image_of_isBounded {Ω : Set ℂ}
    (hΩ : Bornology.IsBounded Ω) :
    (∞ : OnePoint ℂ) ∉ frontier (OnePoint.some '' Ω) := by
  intro hfr
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : ℂ)
  have hclosed : IsClosed (OnePoint.some '' Metric.closedBall (0 : ℂ) R) :=
    OnePoint.isClosed_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : ℂ) R⟩
  have hcl_sub : closure (OnePoint.some '' Ω) ⊆ OnePoint.some '' Metric.closedBall (0 : ℂ) R :=
    closure_minimal (Set.image_mono hR) hclosed
  exact OnePoint.infty_notMem_image_coe (hcl_sub (frontier_subset_closure hfr))

/-- Pulling back `𝓝[OnePoint.some '' Ω] ∞` along `OnePoint.some` yields `Filter.cocompact ℂ ⊓
Filter.principal Ω`, capturing approach to infinity within `Ω`. -/
theorem comap_coe_nhdsWithin_onePoint_image_infty (Ω : Set ℂ) :
    Filter.comap OnePoint.some (𝓝[OnePoint.some '' Ω] (∞ : OnePoint ℂ)) =
      Filter.cocompact ℂ ⊓ Filter.principal Ω := by
  rw [nhdsWithin, Filter.comap_inf, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
    Filter.comap_principal, Set.preimage_image_eq _ OnePoint.coe_injective]

/-- For a bounded set `Ω : Set ℂ`, Riemann-sphere boundary vanishing on `OnePoint.some '' Ω` is
equivalent to Euclidean boundary vanishing on `frontier Ω`. -/
theorem tendsto_frontier_onePoint_of_isBounded_iff {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω)
    {G : ℂ → ℝ} :
    (∀ ζ ∈ frontier (OnePoint.some '' Ω),
      Filter.Tendsto G (Filter.comap OnePoint.some (𝓝[OnePoint.some '' Ω] ζ)) (𝓝 0)) ↔
    ∀ ζ ∈ frontier Ω, Filter.Tendsto G (𝓝[Ω] ζ) (𝓝 0) := by
  constructor
  · intro h ζ hζ
    have hζ' : (ζ : OnePoint ℂ) ∈ frontier (OnePoint.some '' Ω) :=
      mem_frontier_onePoint_image_coe_iff.2 hζ
    simpa only [comap_coe_nhdsWithin_onePoint_image] using h (ζ : OnePoint ℂ) hζ'
  · intro h ζ hζ
    induction ζ using OnePoint.rec with
    | infty => exact False.elim (infty_notMem_frontier_onePoint_image_of_isBounded hΩ hζ)
    | coe z =>
      have hz : z ∈ frontier Ω := mem_frontier_onePoint_image_coe_iff.1 hζ
      simpa only [comap_coe_nhdsWithin_onePoint_image] using h z hz

/-- The Riemann-sphere frontier of the embedded open unit disk
`OnePoint.some '' Metric.ball (0 : ℂ) 1` coincides with the embedded unit circle
`OnePoint.some '' Metric.sphere (0 : ℂ) 1`. -/
theorem frontier_onePoint_image_ball :
    frontier (OnePoint.some '' Metric.ball (0 : ℂ) 1) =
      OnePoint.some '' Metric.sphere (0 : ℂ) 1 := by
  ext ζ
  induction ζ using OnePoint.rec with
  | infty =>
    simp [infty_notMem_frontier_onePoint_image_of_isBounded Metric.isBounded_ball]
  | coe z =>
    rw [mem_frontier_onePoint_image_coe_iff, frontier_ball (0 : ℂ) one_ne_zero,
      OnePoint.coe_injective.mem_set_image]

/-- On the open unit disk `Metric.ball (0 : ℂ) 1`, Riemann-sphere boundary vanishing is equivalent
to convergence to `0` along `𝓝[Metric.ball (0 : ℂ) 1] ζ` for every `ζ ∈ Metric.sphere (0 : ℂ) 1`. -/
theorem tendsto_frontier_onePoint_ball_iff {G : ℂ → ℝ} :
    (∀ ζ ∈ frontier (OnePoint.some '' Metric.ball (0 : ℂ) 1),
      Filter.Tendsto G
        (Filter.comap OnePoint.some (𝓝[OnePoint.some '' Metric.ball (0 : ℂ) 1] ζ)) (𝓝 0)) ↔
    ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Filter.Tendsto G (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 0) := by
  rw [tendsto_frontier_onePoint_of_isBounded_iff Metric.isBounded_ball,
    frontier_ball (0 : ℂ) one_ne_zero]

/-- Characterization of `IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a G` using the Euclidean
unit circle `Metric.sphere (0 : ℂ) 1` as the boundary. -/
theorem isGreenFunctionOn_ball_iff {a : ℂ} {G : ℂ → ℝ} :
    IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a G ↔
      InnerProductSpace.HarmonicOnNhd G (Metric.ball (0 : ℂ) 1 \ {a}) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {a}, 0 < G z) ∧
      (∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Filter.Tendsto G (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 0)) ∧
      (∃ h : ℂ → ℝ, ContinuousAt h a ∧ InnerProductSpace.HarmonicAt h a ∧
        Set.EqOn h (fun z ↦ G z + Real.log ‖a - z‖) (Metric.ball (0 : ℂ) 1 \ {a})) := by
  rw [isGreenFunctionOn_iff, tendsto_frontier_onePoint_ball_iff]

/-! ### Explicit Unit-Disk Green's Function and Uniqueness -/

/-- The explicit Dirichlet Green's function of the open unit disk with pole `a`:
`G_𝔻(a, z) = Real.log (‖1 - starRingEnd ℂ a * z‖ / ‖a - z‖)`. -/
noncomputable def diskGreen (a z : ℂ) : ℝ :=
  Real.log (‖1 - starRingEnd ℂ a * z‖ / ‖a - z‖)

/-- Defining formula for `diskGreen`. -/
theorem diskGreen_def (a z : ℂ) :
    diskGreen a z = Real.log (‖1 - starRingEnd ℂ a * z‖ / ‖a - z‖) :=
  rfl

/-- Symmetry of the unit-disk Green's function: `diskGreen a z = diskGreen z a`. -/
theorem diskGreen_symm (a z : ℂ) : diskGreen a z = diskGreen z a := by
  rw [diskGreen_def, diskGreen_def, norm_sub_rev a z]
  have hconj : ‖1 - starRingEnd ℂ a * z‖ = ‖1 - starRingEnd ℂ z * a‖ := by
    calc
      ‖1 - starRingEnd ℂ a * z‖
          = ‖starRingEnd ℂ (1 - starRingEnd ℂ a * z)‖ := (Complex.norm_conj _).symm
      _ = ‖1 - starRingEnd ℂ z * a‖ := by simp [mul_comm]
  rw [hconj]

/-- Away from the pole and reflected pole, `diskGreen a z` equals `2 * π` times
`TauCeti.planarGreenKernel a z`. -/
theorem diskGreen_eq_planarGreenKernel {a z : ℂ}
    (hza : z ≠ a) (hca : 1 - starRingEnd ℂ a * z ≠ 0) :
    diskGreen a z = (2 * Real.pi) * TauCeti.planarGreenKernel a z := by
  have haz_norm : ‖a - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza.symm)
  have hca_norm : ‖1 - starRingEnd ℂ a * z‖ ≠ 0 := norm_ne_zero_iff.mpr hca
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [diskGreen_def, Real.log_div hca_norm haz_norm, norm_sub_rev a z,
    TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
    TauCeti.planarNewtonianKernel_def]
  field_simp
  ring

/-- For `a ∈ Metric.ball (0 : ℂ) 1` and `z ∈ Metric.closedBall (0 : ℂ) 1 \ {a}`, `diskGreen a z`
equals `2 * π` times `TauCeti.planarGreenKernel a z`. -/
theorem diskGreen_eq_planarGreenKernel_of_mem_ball {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.closedBall (0 : ℂ) 1 \ {a}) :
    diskGreen a z = (2 * Real.pi) * TauCeti.planarGreenKernel a z := by
  have hca : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz.1) (mem_ball_zero_iff.mp ha)
  exact diskGreen_eq_planarGreenKernel hz.2 hca

/-- The explicit function `diskGreen a` is a classical Green's function on `Metric.ball (0 : ℂ) 1`
for every `a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isGreenFunctionOn_diskGreen {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a (diskGreen a) := by
  rw [isGreenFunctionOn_ball_iff]
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have hharm_ker : InnerProductSpace.HarmonicAt (TauCeti.planarGreenKernel a) z :=
      TauCeti.harmonicAt_planarGreenKernel ha_lt hz_lt hz.2
    have hharm_scaled :
        InnerProductSpace.HarmonicAt (fun w ↦ (2 * Real.pi) * TauCeti.planarGreenKernel a w) z := by
      simpa only [Pi.smul_def, smul_eq_mul] using hharm_ker.const_smul (c := 2 * Real.pi)
    have hnhds : diskGreen a =ᶠ[𝓝 z] fun w ↦ (2 * Real.pi) * TauCeti.planarGreenKernel a w := by
      refine Filter.eventually_of_mem ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz) ?_
      intro w hw
      exact diskGreen_eq_planarGreenKernel_of_mem_ball ha ⟨Metric.ball_subset_closedBall hw.1, hw.2⟩
    exact (InnerProductSpace.harmonicAt_congr_nhds hnhds).2 hharm_scaled
  · intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    rw [diskGreen_eq_planarGreenKernel_of_mem_ball ha ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩]
    exact mul_pos (mul_pos two_pos Real.pi_pos) (TauCeti.planarGreenKernel_pos ha_lt hz_lt hz.2)
  · intro ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    obtain ⟨hζa_sub, hca⟩ :=
      TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha_lt hζ_norm
    have hζa : ζ ≠ a := sub_ne_zero.mp hζa_sub
    have haz : a - ζ ≠ 0 := sub_ne_zero.mpr hζa.symm
    have hcont : ContinuousAt (diskGreen a) ζ := by
      have hnum : ContinuousAt (fun w : ℂ ↦ ‖1 - starRingEnd ℂ a * w‖) ζ :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).norm
      have hden : ContinuousAt (fun w : ℂ ↦ ‖a - w‖) ζ :=
        (continuousAt_const.sub continuousAt_id).norm
      have hdiv : ContinuousAt (fun w : ℂ ↦ ‖1 - starRingEnd ℂ a * w‖ / ‖a - w‖) ζ :=
        hnum.div hden (norm_ne_zero_iff.mpr haz)
      have hpos : ‖1 - starRingEnd ℂ a * ζ‖ / ‖a - ζ‖ ≠ 0 :=
        div_ne_zero (norm_ne_zero_iff.mpr hca) (norm_ne_zero_iff.mpr haz)
      exact hdiv.log hpos
    have hval : diskGreen a ζ = 0 := by
      rw [diskGreen_eq_planarGreenKernel hζa hca,
        TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one hζ_norm, mul_zero]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · refine ⟨fun z ↦ Real.log ‖1 - starRingEnd ℂ a * z‖, ?_, ?_, ?_⟩
    · have hca : 1 - starRingEnd ℂ a * a ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha
      exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).norm.log
        (norm_ne_zero_iff.mpr hca)
    · have hca : 1 - starRingEnd ℂ a * a ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha
      have hana : AnalyticAt ℂ (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) a := by fun_prop
      exact hana.harmonicAt_log_norm hca
    · intro z hz
      have hca : 1 - starRingEnd ℂ a * z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz.1 ha
      have haz : a - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
      dsimp only
      rw [diskGreen_def, Real.log_div (norm_ne_zero_iff.mpr hca) (norm_ne_zero_iff.mpr haz),
        sub_add_cancel]

/-- Uniqueness of the classical Green's function on `Metric.ball (0 : ℂ) 1`: any two functions
satisfying `IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a` agree on `Metric.ball (0 : ℂ) 1 \ {a}`. -/
theorem eqOn_of_isGreenFunctionOn_ball {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {G₁ G₂ : ℂ → ℝ}
    (h₁ : IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a G₁)
    (h₂ : IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a G₂) :
    Set.EqOn G₁ G₂ (Metric.ball (0 : ℂ) 1 \ {a}) := by
  classical
  rw [isGreenFunctionOn_ball_iff] at h₁ h₂
  rcases h₁ with ⟨h₁_harm, _, h₁_bdry, f₁, _, hf₁_harm, hf₁_eq⟩
  rcases h₂ with ⟨h₂_harm, _, h₂_bdry, f₂, _, hf₂_harm, hf₂_eq⟩
  let u : ℂ → ℝ := fun z ↦
    if z ∈ Metric.ball (0 : ℂ) 1 \ {a} then G₁ z - G₂ z
    else if z = a then f₁ a - f₂ a else 0
  have hu_ball : Set.EqOn u (f₁ - f₂) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      have hnot : z ∉ Metric.ball (0 : ℂ) 1 \ {z} := fun h ↦ h.2 rfl
      dsimp only [u]
      rw [ite_eq_right hnot, ite_eq_left rfl]
      rfl
    · have hz_diff : z ∈ Metric.ball (0 : ℂ) 1 \ {a} := ⟨hz, hza⟩
      dsimp only [u]
      rw [ite_eq_left hz_diff]
      have h1z : f₁ z = G₁ z + Real.log ‖a - z‖ := hf₁_eq hz_diff
      have h2z : f₂ z = G₂ z + Real.log ‖a - z‖ := hf₂_eq hz_diff
      simp only [Pi.sub_apply]
      linarith
  have hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      have hnhds : u =ᶠ[𝓝 z] f₁ - f₂ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hu_ball
      exact (InnerProductSpace.harmonicAt_congr_nhds hnhds).2 (hf₁_harm.sub hf₂_harm)
    · have hz_diff : z ∈ Metric.ball (0 : ℂ) 1 \ {a} := ⟨hz, hza⟩
      have hnhds : u =ᶠ[𝓝 z] G₁ - G₂ := by
        refine Filter.eventually_of_mem
          ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz_diff) ?_
        intro w hw
        dsimp only [u]
        rw [ite_eq_left hw]
        rfl
      exact (InnerProductSpace.harmonicAt_congr_nhds hnhds).2
        ((h₁_harm z hz_diff).sub (h₂_harm z hz_diff))
  have hu_bdry : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, u ζ = 0 := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hnot_ball : ζ ∉ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hζ_norm]
      exact not_lt.mpr le_rfl
    have hne_a : ζ ≠ a := fun h ↦ hnot_ball (h ▸ ha)
    have hnot_diff : ζ ∉ Metric.ball (0 : ℂ) 1 \ {a} := fun h ↦ hnot_ball h.1
    dsimp only [u]
    rw [ite_eq_right hnot_diff, ite_eq_right hne_a]
  have hu_cont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hz_lt | hz_eq
    · have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
      exact (hu_harm.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hz_ball)).continuousWithinAt
    · have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hz_eq
      rw [ContinuousWithinAt, hu_bdry z hz_sph, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hlim : Filter.Tendsto (fun w ↦ G₁ w - G₂ w) (𝓝[Metric.ball (0 : ℂ) 1] z) (𝓝 0) := by
        simpa only [sub_self] using (h₁_bdry z hz_sph).sub (h₂_bdry z hz_sph)
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      obtain ⟨δ, hδ_pos, hδ⟩ := hlim ε hε
      have hza_ne : z ≠ a := fun h ↦ by
        rw [h] at hz_eq
        linarith [mem_ball_zero_iff.mp ha]
      have hza_pos : 0 < dist z a := dist_pos.mpr hza_ne
      refine ⟨min δ (dist z a), lt_min hδ_pos hza_pos, fun w _ hw_dist ↦ ?_⟩
      by_cases hw_ball : w ∈ Metric.ball (0 : ℂ) 1
      · have hwa : w ≠ a := fun h ↦ by
          rw [h, dist_comm] at hw_dist
          exact (lt_min_iff.mp hw_dist).2.false
        have hw_diff : w ∈ Metric.ball (0 : ℂ) 1 \ {a} := ⟨hw_ball, hwa⟩
        have huw : u w = G₁ w - G₂ w := by
          dsimp only [u]
          exact ite_eq_left hw_diff
        rw [huw]
        exact hδ hw_ball (lt_of_lt_of_le hw_dist (min_le_left _ _))
      · have hwa : w ≠ a := fun h ↦ hw_ball (h ▸ ha)
        have hw_not_diff : w ∉ Metric.ball (0 : ℂ) 1 \ {a} := fun h ↦ hw_ball h.1
        have huw : u w = 0 := by
          dsimp only [u]
          rw [ite_eq_right hw_not_diff, ite_eq_right hwa]
        rw [huw, dist_self]
        exact hε
  have hu_zero := PaperLib.PDE.PlanarPoisson.eq_zero_of_harmonicOnNhd_punctured_unitBall
    hu_cont (hu_harm.mono Set.sdiff_subset) hu_bdry
  intro z hz
  have hz_zero : u z = 0 := hu_zero z (Metric.ball_subset_closedBall hz.1)
  have huz : u z = G₁ z - G₂ z := by
    dsimp only [u]
    exact ite_eq_left hz
  linarith

/-- Any classical Green's function on `Metric.ball (0 : ℂ) 1` with pole `a ∈ Metric.ball (0 : ℂ) 1`
agrees with `diskGreen a` on `Metric.ball (0 : ℂ) 1 \ {a}`. -/
theorem eqOn_diskGreen_of_isGreenFunctionOn_ball {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {G : ℂ → ℝ} (hG : IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a G) :
    Set.EqOn G (diskGreen a) (Metric.ball (0 : ℂ) 1 \ {a}) :=
  eqOn_of_isGreenFunctionOn_ball ha hG (isGreenFunctionOn_diskGreen ha)

/-! ### Doubly-Infinite Series Expansion and Branch Independence -/

/-- The `k`-th term (`k : ℤ`) of the logarithmic series expansion of `diskGreen a z`, evaluated
at choices of complex logarithms `aLog` and `zLog`. -/
noncomputable def diskGreenTerm (aLog zLog : ℂ) (k : ℤ) : ℝ :=
  Real.log (‖(zLog + 2 * Real.pi * k * Complex.I) + starRingEnd ℂ aLog‖ /
    ‖(zLog + 2 * Real.pi * k * Complex.I) - aLog‖)

/-- Defining formula for `diskGreenTerm`. -/
theorem diskGreenTerm_def (aLog zLog : ℂ) (k : ℤ) :
    diskGreenTerm aLog zLog k =
      Real.log (‖(zLog + 2 * Real.pi * k * Complex.I) + starRingEnd ℂ aLog‖ /
        ‖(zLog + 2 * Real.pi * k * Complex.I) - aLog‖) :=
  rfl

/-- The doubly-infinite series representation of `diskGreen a z` using principal complex
logarithms `Complex.log a` and `Complex.log z`. -/
noncomputable def diskGreenSeries (a z : ℂ) : ℝ :=
  ∑' k : ℤ, diskGreenTerm (Complex.log a) (Complex.log z) k

/-- Defining formula for `diskGreenSeries`. -/
theorem diskGreenSeries_def (a z : ℂ) :
    diskGreenSeries a z = ∑' k : ℤ, diskGreenTerm (Complex.log a) (Complex.log z) k :=
  rfl

private lemma summable_inv_add_shift_sq_nat (c y : ℝ) :
    Summable (fun k : ℕ ↦ 1 / (c ^ 2 + (y + 2 * Real.pi * k) ^ 2)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|y| / Real.pi)
  set N : ℕ := N₀ + 1
  have hBase : Summable (fun k : ℕ ↦ (1 / Real.pi ^ 2) * (1 / ((k + N : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective N)).mul_left _
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hBase
  set m : ℕ := k + N
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : |y| / Real.pi ≤ (m : ℝ) :=
    hN₀.trans (by exact_mod_cast (show N₀ ≤ m by omega))
  have hlin : Real.pi * (m : ℝ) ≤ y + 2 * Real.pi * (m : ℝ) := by
    linarith [neg_abs_le y, (div_le_iff₀ Real.pi_pos).mp hm_ge]
  have hsq : (Real.pi * (m : ℝ)) ^ 2 ≤ c ^ 2 + (y + 2 * Real.pi * (m : ℝ)) ^ 2 := by
    linarith [sq_le_sq' (by linarith [mul_pos Real.pi_pos hm_pos]) hlin, sq_nonneg c]
  exact (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (mul_pos Real.pi_pos hm_pos))
    hsq).trans_eq (by ring)

private lemma summable_inv_add_shift_sq (c y : ℝ) :
    Summable (fun k : ℤ ↦ 1 / (c ^ 2 + (y + 2 * Real.pi * k) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_inv_add_shift_sq_nat c y,
    (summable_inv_add_shift_sq_nat c (-y)).congr fun k ↦ ?_⟩
  simp [show (-y + 2 * Real.pi * (k : ℝ)) ^ 2 = (y + 2 * Real.pi * (-(k : ℤ) : ℝ)) ^ 2 by
    simp; ring]

private lemma sq_pi_mul_le_sq_add_two_pi {y : ℝ} (hy : |y| ≤ Real.pi) {k : ℤ} (hk : k ≠ 0) :
    (Real.pi * (k : ℝ)) ^ 2 ≤ (y + 2 * Real.pi * (k : ℝ)) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have habs : Real.pi * |(k : ℝ)| ≤ |y + 2 * Real.pi * (k : ℝ)| := by
    have htri := abs_sub_abs_le_abs_add (2 * Real.pi * (k : ℝ)) y
    rw [add_comm, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at htri
    nlinarith [Real.pi_pos]
  simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) habs 2

private lemma tendsto_Icc_neg_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-N : ℤ) N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun _ hN x hx ↦ by
    have hx2 := (Finset.le_sup (f := Int.natAbs) hx).trans hN
    rw [Finset.mem_Icc]; omega⟩

private lemma sum_Icc_neg_eq_add_range (f : ℤ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (-N : ℤ) N, f n) =
      f 0 + ∑ j ∈ Finset.range N, (f (j + 1 : ℕ) + f (-(j + 1 : ℕ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) =
        insert (N + 1 : ℤ) (insert (-(N + 1 : ℤ)) (Finset.Icc (-N : ℤ) N)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma diskGreen_exp_log_re_neg {a aLog : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (haLog : Complex.exp aLog = a) : aLog.re < 0 :=
  Real.exp_lt_one_iff.mp (by rw [← Complex.norm_exp, haLog]; exact mem_ball_zero_iff.mp ha.1)

private lemma diskGreen_shift_ne_zero {a z aLog zLog : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : z ≠ a) (haLog : Complex.exp aLog = a) (hzLog : Complex.exp zLog = z) (k : ℤ) :
    (zLog + 2 * Real.pi * k * Complex.I) + starRingEnd ℂ aLog ≠ 0 ∧
      (zLog + 2 * Real.pi * k * Complex.I) - aLog ≠ 0 := by
  have ha_re := diskGreen_exp_log_re_neg ha haLog
  have hz_re := diskGreen_exp_log_re_neg hz hzLog
  refine ⟨fun h0 ↦ by linarith [show zLog.re + aLog.re = 0 by simpa using congr_arg Complex.re h0],
    fun h0 ↦ hza ?_⟩
  have hz_eq : zLog = aLog + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; linear_combination h0
  rw [← hzLog, hz_eq, Complex.exp_add, haLog, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma diskGreenTerm_norm_sq (aLog zLog : ℂ) (k : ℤ) :
    ‖(zLog + 2 * Real.pi * k * Complex.I) + starRingEnd ℂ aLog‖ ^ 2 =
      (zLog.re + aLog.re) ^ 2 + (zLog.im - aLog.im + 2 * Real.pi * k) ^ 2 ∧
    ‖(zLog + 2 * Real.pi * k * Complex.I) - aLog‖ ^ 2 =
      (zLog.re - aLog.re) ^ 2 + (zLog.im - aLog.im + 2 * Real.pi * k) ^ 2 := by
  constructor <;> · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

private lemma diskGreenTerm_pos {aLog zLog : ℂ} {k : ℤ}
    (ha : aLog.re < 0) (hz : zLog.re < 0)
    (hne : (zLog + 2 * Real.pi * k * Complex.I) - aLog ≠ 0) :
    0 < diskGreenTerm aLog zLog k := by
  obtain ⟨hnsq₁, hnsq₂⟩ := diskGreenTerm_norm_sq aLog zLog k
  have hsq : ‖(zLog + 2 * Real.pi * k * Complex.I) - aLog‖ ^ 2 <
      ‖(zLog + 2 * Real.pi * k * Complex.I) + starRingEnd ℂ aLog‖ ^ 2 := by
    rw [hnsq₁, hnsq₂]; nlinarith
  exact Real.log_pos ((one_lt_div (norm_pos_iff.mpr hne)).mpr
    ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

private lemma diskGreenTerm_le {aLog zLog : ℂ} {k : ℤ}
    (ha : aLog.re < 0) (hz : zLog.re < 0)
    (hne : (zLog + 2 * Real.pi * k * Complex.I) - aLog ≠ 0) :
    diskGreenTerm aLog zLog k ≤
      (2 * zLog.re * aLog.re) /
        ((zLog.re - aLog.re) ^ 2 + (zLog.im - aLog.im + 2 * Real.pi * k) ^ 2) := by
  obtain ⟨hnsq₁, hnsq₂⟩ := diskGreenTerm_norm_sq aLog zLog k
  have hn₁ : (zLog + 2 * Real.pi * k * Complex.I) + starRingEnd ℂ aLog ≠ 0 := fun h0 ↦ by
    linarith [show zLog.re + aLog.re = 0 by simpa using congr_arg Complex.re h0]
  set d : ℝ := (zLog.re - aLog.re) ^ 2 + (zLog.im - aLog.im + 2 * Real.pi * k) ^ 2
  set q : ℝ := ‖(zLog + 2 * Real.pi * k * Complex.I) + starRingEnd ℂ aLog‖ /
    ‖(zLog + 2 * Real.pi * k * Complex.I) - aLog‖
  have hden_ne : d ≠ 0 := by rw [← hnsq₂]; exact pow_ne_zero 2 (norm_pos_iff.mpr hne).ne'
  have hq_pos : 0 < q := div_pos (norm_pos_iff.mpr hn₁) (norm_pos_iff.mpr hne)
  have hq_sq : q ^ 2 = 1 + (4 * zLog.re * aLog.re) / d := by
    dsimp only [q]; rw [div_pow, hnsq₁, hnsq₂]; dsimp only [d] at hden_ne ⊢; field_simp; ring
  have htwo : 2 * Real.log q = Real.log (q ^ 2) := by rw [Real.log_pow]; norm_num
  have hlog_le : Real.log (q ^ 2) ≤ q ^ 2 - 1 := Real.log_le_sub_one_of_pos (sq_pos_of_pos hq_pos)
  rw [diskGreenTerm_def]; change Real.log q ≤ (2 * zLog.re * aLog.re) / d
  linarith [show 2 * ((2 * zLog.re * aLog.re) / d) = (4 * zLog.re * aLog.re) / d by ring]

/-- Branch-independent summability of the unit-disk Green's function series: for any `a, z` in
the punctured unit disk with `z ≠ a` and any logarithms `aLog, zLog` with `Complex.exp aLog = a`
and `Complex.exp zLog = z`, `diskGreenTerm aLog zLog` is summable over `ℤ`. -/
theorem summable_diskGreenTerm_of_exp_eq {a z aLog zLog : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : z ≠ a) (haLog : Complex.exp aLog = a) (hzLog : Complex.exp zLog = z) :
    Summable (diskGreenTerm aLog zLog) := by
  have ha_re := diskGreen_exp_log_re_neg ha haLog
  have hz_re := diskGreen_exp_log_re_neg hz hzLog
  exact Summable.of_nonneg_of_le
    (fun k ↦ (diskGreenTerm_pos ha_re hz_re
      (diskGreen_shift_ne_zero ha hz hza haLog hzLog k).2).le)
    (fun k ↦ diskGreenTerm_le ha_re hz_re (diskGreen_shift_ne_zero ha hz hza haLog hzLog k).2)
    (by
      simpa only [mul_one_div] using
        (summable_inv_add_shift_sq (zLog.re - aLog.re) (zLog.im - aLog.im)).mul_left
          (2 * zLog.re * aLog.re))

private lemma tsum_diskGreenTerm_congr_exp {aLog₁ zLog₁ aLog₂ zLog₂ : ℂ}
    (haEq : Complex.exp aLog₁ = Complex.exp aLog₂)
    (hzEq : Complex.exp zLog₁ = Complex.exp zLog₂) :
    (∑' k : ℤ, diskGreenTerm aLog₁ zLog₁ k) = ∑' k : ℤ, diskGreenTerm aLog₂ zLog₂ k := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp haEq.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hzEq.symm
  have hshift : ∀ k : ℤ, diskGreenTerm aLog₂ zLog₂ k = diskGreenTerm aLog₁ zLog₁ (k + (n - m)) := by
    intro k; rw [diskGreenTerm_def, diskGreenTerm_def, hm, hn]
    rw [show starRingEnd ℂ (aLog₁ + (m : ℂ) * (2 * Real.pi * Complex.I)) =
      starRingEnd ℂ aLog₁ - (m : ℂ) * (2 * Real.pi * Complex.I) by
      simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
    congr 2 <;> · congr 1; push_cast; ring
  exact ((Equiv.addRight (n - m)).tsum_eq (diskGreenTerm aLog₁ zLog₁)).symm.trans
    (tsum_congr fun k ↦ (hshift k).symm)

private lemma diskGreenTerm_sub_ofReal_mul_I (aLog zLog : ℂ) (θ : ℝ) (k : ℤ) :
    diskGreenTerm (aLog - (θ : ℂ) * Complex.I) (zLog - (θ : ℂ) * Complex.I) k =
      diskGreenTerm aLog zLog k := by
  rw [diskGreenTerm_def, diskGreenTerm_def, show starRingEnd ℂ (aLog - (θ : ℂ) * Complex.I) =
    starRingEnd ℂ aLog + (θ : ℂ) * Complex.I by simp [Complex.conj_I, Complex.conj_ofReal]]
  congr 2 <;> · congr 1; ring

private lemma diskGreen_mul_unit {a z u : ℂ} (hu : ‖u‖ = 1) :
    diskGreen (a * u) (z * u) = diskGreen a z := by
  have hu_conj : starRingEnd ℂ u * u = 1 := by rw [Complex.conj_mul', hu]; norm_num
  have hnum : 1 - starRingEnd ℂ (a * u) * (z * u) = 1 - starRingEnd ℂ a * z := by
    rw [show 1 - starRingEnd ℂ (a * u) * (z * u) = 1 - starRingEnd ℂ a * z * (starRingEnd ℂ u * u)
      by simp [map_mul]; ring, hu_conj, mul_one]
  rw [diskGreen_def, diskGreen_def, hnum, ← sub_mul, norm_mul, hu, mul_one]

private lemma pos_real_disk_props {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log r < 0 ∧ Complex.exp (Real.log r : ℂ) = (r : ℂ) ∧ ‖(r : ℂ)‖ = r ∧
      (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
  have hnorm : ‖(r : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr0]
  refine ⟨Real.log_neg hr0 hr1, by rw [← Complex.ofReal_exp, Real.exp_log hr0], hnorm,
    ⟨mem_ball_zero_iff.mpr (by rw [hnorm]; exact hr1), Complex.ofReal_ne_zero.mpr hr0.ne'⟩⟩

private lemma diskGreenSeries_pos_eq_tsum {r : ℝ} (hr0 : 0 < r) {z zLog : ℂ}
    (hz0 : z ≠ 0) (hzLog : Complex.exp zLog = z) :
    diskGreenSeries (r : ℂ) z = ∑' k : ℤ, diskGreenTerm (Real.log r : ℂ) zLog k :=
  tsum_diskGreenTerm_congr_exp
    (by rw [Complex.exp_log (Complex.ofReal_ne_zero.mpr hr0.ne'), ← Complex.ofReal_exp,
      Real.exp_log hr0])
    ((Complex.exp_log hz0).trans hzLog.symm)

private lemma harmonicOnNhd_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {U : Set ℂ}
    (hf : ∀ i ∈ s, HarmonicOnNhd (f i) U) :
    HarmonicOnNhd (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma harmonicOnNhd_tsum_ball {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℤ → ℝ}
    (hharm : ∀ k : ℤ, HarmonicOnNhd (fun z ↦ g z k) (Metric.ball c ρ))
    (hnonneg : ∀ z ∈ Metric.ball c ρ, ∀ k : ℤ, 0 ≤ g z k)
    (hsum : ∀ z ∈ Metric.ball c ρ, Summable (g z)) :
    HarmonicOnNhd (fun z ↦ ∑' k : ℤ, g z k) (Metric.ball c ρ) := by
  let F : ℕ → ℂ → ℝ := fun N z ↦ ∑ k ∈ Finset.Icc (-N : ℤ) N, g z k
  have hF_mono : ∀ z ∈ Metric.ball c ρ, Monotone (fun N ↦ F N z) := fun z hz _ _ hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      fun k _ _ ↦ hnonneg z hz k
  have hF_le : ∀ z ∈ Metric.ball c ρ, ∀ N, F N z ≤ ∑' k : ℤ, g z k := fun z hz N ↦
    ge_of_tendsto ((hsum z hz).hasSum.comp tendsto_Icc_neg_atTop)
      (eventually_atTop.mpr ⟨N, fun _ hm ↦ hF_mono z hz hm⟩)
  have hF_sup : ∀ z ∈ Metric.ball c ρ, (⨆ N, F N z) = ∑' k : ℤ, g z k := fun z hz ↦
    tendsto_nhds_unique
      (tendsto_atTop_ciSup (hF_mono z hz) ⟨_, forall_mem_range.mpr (hF_le z hz)⟩)
      ((hsum z hz).hasSum.comp tendsto_Icc_neg_atTop)
  have hSup := TauCeti.harmonicOnNhd_iSup_of_monotone Metric.isOpen_ball
    (convex_ball c ρ).isPreconnected (fun _ ↦ harmonicOnNhd_finset_sum _ fun k _ ↦ hharm k)
    hF_mono (mem_ball_self hρ) ⟨_, forall_mem_range.mpr (hF_le c (mem_ball_self hρ))⟩
  exact fun z hz ↦ (harmonicAt_congr_nhds (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
    fun w hw ↦ (hF_sup w hw).symm)).2 (hSup z hz)

private lemma localLog_re_pos_of_mem_ball {z₀ z : ℂ} {ρ : ℝ}
    (hz₀ : z₀ ≠ 0) (hρ : ρ ≤ ‖z₀‖) (hz : z ∈ Metric.ball z₀ ρ) : 0 < (z / z₀).re := by
  have hnorm : ‖z / z₀ - 1‖ < 1 := by
    rw [div_sub_one hz₀, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hz₀)).mpr ((mem_ball_iff_norm.mp hz).trans_le hρ)
  linarith [show 1 - (z / z₀).re ≤ ‖z / z₀ - 1‖ by
    rw [norm_sub_rev]; simpa using Complex.re_le_norm (1 - z / z₀)]

private lemma localLog_exp_eq {z₀ zLog₀ z : ℂ} {ρ : ℝ}
    (hz₀ : z₀ ≠ 0) (hρ : ρ ≤ ‖z₀‖) (hzLog₀ : Complex.exp zLog₀ = z₀)
    (hz : z ∈ Metric.ball z₀ ρ) :
    Complex.exp (Complex.log (z / z₀) + zLog₀) = z := by
  have hpos := localLog_re_pos_of_mem_ball hz₀ hρ hz
  rw [Complex.exp_add, Complex.exp_log (fun h ↦ by simp [h] at hpos), hzLog₀, div_mul_cancel₀ z hz₀]

private lemma localLog_differentiableOn {z₀ zLog₀ : ℂ} {ρ : ℝ}
    (hz₀ : z₀ ≠ 0) (hρ : ρ ≤ ‖z₀‖) :
    DifferentiableOn ℂ (fun z ↦ Complex.log (z / z₀) + zLog₀) (Metric.ball z₀ ρ) :=
  ((differentiableOn_id.div_const z₀).clog fun _ hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (localLog_re_pos_of_mem_ball hz₀ hρ hz))).add
      (differentiableOn_const zLog₀)

private lemma diskGreenTerm_pos_log_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)}) (k : ℤ) :
    0 < diskGreenTerm (Real.log r : ℂ) (Complex.log z) k ∧
      diskGreenTerm (Real.log r : ℂ) (Complex.log z) k ≤
        (2 * Real.log ‖z‖ * Real.log r) /
          ((Real.log ‖z‖ - Real.log r) ^ 2 + (Complex.arg z + 2 * Real.pi * k) ^ 2) := by
  obtain ⟨hα, ha_exp, _, ha_mem⟩ := pos_real_disk_props hr0 hr1
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (Or.inl h)
  have hz_re := diskGreen_exp_log_re_neg ⟨hz.1, hz0⟩ (Complex.exp_log hz0)
  have hne := (diskGreen_shift_ne_zero ha_mem ⟨hz.1, hz0⟩ (fun h ↦ hz.2 (Or.inr h)) ha_exp
    (Complex.exp_log hz0) k).2
  exact ⟨diskGreenTerm_pos hα hz_re hne, by
    simpa only [Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      using diskGreenTerm_le hα hz_re hne⟩

private lemma harmonicOnNhd_diskGreenTerm_comp {L : ℂ → ℂ} {U : Set ℂ} {α : ℝ} {k : ℤ}
    (hα : α < 0) (hL : AnalyticOnNhd ℂ L U) (hLre : ∀ z ∈ U, (L z).re < 0)
    (hne : ∀ z ∈ U, (L z + 2 * Real.pi * k * Complex.I) - (α : ℂ) ≠ 0) :
    HarmonicOnNhd (fun z ↦ diskGreenTerm (α : ℂ) (L z) k) U := fun z hz ↦ by
  have hnum_ne : (L z + 2 * Real.pi * k * Complex.I) + (α : ℂ) ≠ 0 := fun h0 ↦ by
    linarith [hLre z hz, show (L z).re + α = 0 by simpa using congr_arg Complex.re h0]
  have hharm := ((((hL z hz).add analyticAt_const).add analyticAt_const).div
    (((hL z hz).add analyticAt_const).sub analyticAt_const) (hne z hz)).harmonicAt_log_norm
    (div_ne_zero hnum_ne (hne z hz))
  convert hharm using 1
  funext w; simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply, diskGreenTerm_def,
    Complex.conj_ofReal, norm_div]

private lemma harmonicOnNhd_diskGreenSeries_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HarmonicOnNhd (diskGreenSeries (r : ℂ)) (Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)}) := by
  obtain ⟨hα, ha_exp, _, ha_mem⟩ := pos_real_disk_props hr0 hr1
  intro z₀ hz₀
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.sdiff (isClosed_singleton.union isClosed_singleton)) z₀ hz₀
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hz₀.2 (Or.inl h)
  set ρ : ℝ := min ρ₁ ‖z₀‖
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos (norm_pos_iff.mpr hz₀_ne)
  have hz_mem : ∀ z ∈ Metric.ball z₀ ρ, z ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧ z ≠ (r : ℂ) :=
    fun _ hz ↦ let h := ((Metric.ball_subset_ball (min_le_left _ _)).trans hρ₁_sub) hz
      ⟨⟨h.1, fun h0 ↦ h.2 (Or.inl h0)⟩, fun ha' ↦ h.2 (Or.inr ha')⟩
  let L : ℂ → ℂ := fun z ↦ Complex.log (z / z₀) + Complex.log z₀
  have hL_ana : AnalyticOnNhd ℂ L (Metric.ball z₀ ρ) :=
    (analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
      (localLog_differentiableOn hz₀_ne (min_le_right _ _))
  have hL_exp : ∀ z ∈ Metric.ball z₀ ρ, Complex.exp (L z) = z := fun _ hz ↦
    localLog_exp_eq hz₀_ne (min_le_right _ _) (Complex.exp_log hz₀_ne) hz
  have hL_re : ∀ z ∈ Metric.ball z₀ ρ, (L z).re < 0 := fun z hz ↦
    diskGreen_exp_log_re_neg (hz_mem z hz).1 (hL_exp z hz)
  have hne : ∀ z ∈ Metric.ball z₀ ρ, ∀ k : ℤ,
      (L z + 2 * Real.pi * k * Complex.I) - (Real.log r : ℂ) ≠ 0 := fun z hz k ↦
    (diskGreen_shift_ne_zero ha_mem (hz_mem z hz).1 (hz_mem z hz).2 ha_exp (hL_exp z hz) k).2
  have hSum_harm := harmonicOnNhd_tsum_ball hρ_pos
    (g := fun z k ↦ diskGreenTerm (Real.log r : ℂ) (L z) k)
    (fun k ↦ harmonicOnNhd_diskGreenTerm_comp hα hL_ana hL_re fun z hz ↦ hne z hz k)
    (fun z hz k ↦ (diskGreenTerm_pos hα (hL_re z hz) (hne z hz k)).le)
    (fun z hz ↦ summable_diskGreenTerm_of_exp_eq ha_mem (hz_mem z hz).1 (hz_mem z hz).2
      ha_exp (hL_exp z hz))
  exact (harmonicAt_congr_nhds (eventually_of_mem (ball_mem_nhds z₀ hρ_pos) fun z hz ↦
    diskGreenSeries_pos_eq_tsum hr0 (hz_mem z hz).1.2 (hL_exp z hz))).2
    (hSum_harm z₀ (mem_ball_self hρ_pos))

private lemma exists_harmonicAt_add_log_diskGreenSeries_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {Gext : ℂ → ℝ}
    (hGext : Set.EqOn Gext (diskGreenSeries (r : ℂ)) (Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)})) :
    ∃ h : ℂ → ℝ, ContinuousAt h (r : ℂ) ∧ HarmonicAt h (r : ℂ) ∧
      Set.EqOn h (fun z ↦ Gext z + Real.log ‖(r : ℂ) - z‖) (Metric.ball (0 : ℂ) 1 \ {(r : ℂ)}) := by
  set a : ℂ := (r : ℂ); set α : ℝ := Real.log r
  obtain ⟨hα, ha_exp, ha_norm, ha_mem⟩ := pos_real_disk_props hr0 hr1
  set ρ : ℝ := min (r / 2) ((1 - r) / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr0) (half_pos (sub_pos.mpr hr1))
  have hρ_le : ρ ≤ ‖a‖ := by rw [ha_norm]; exact (min_le_left _ _).trans (by linarith)
  have hρ_sub : Metric.ball a ρ ⊆ Metric.ball (0 : ℂ) 1 \ {0} := fun z hz ↦ by
    have hd : ‖z - a‖ < ρ := mem_ball_iff_norm.mp hz
    refine ⟨mem_ball_zero_iff.mpr
      (by linarith [norm_le_insert' z a, ha_norm, min_le_right (r / 2) ((1 - r) / 2)]), fun h0 ↦ ?_⟩
    rw [h0, zero_sub, norm_neg, ha_norm] at hd; linarith [min_le_left (r / 2) ((1 - r) / 2)]
  let L : ℂ → ℂ := fun z ↦ Complex.log (z / a) + (α : ℂ)
  have hL_diff := localLog_differentiableOn (zLog₀ := (α : ℂ)) ha_mem.2 hρ_le
  have hL_ana : AnalyticOnNhd ℂ L (Metric.ball a ρ) :=
    (analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hL_diff
  have hL_exp : ∀ z ∈ Metric.ball a ρ, Complex.exp (L z) = z := fun _ hz ↦
    localLog_exp_eq ha_mem.2 hρ_le ha_exp hz
  have hL_re : ∀ z ∈ Metric.ball a ρ, (L z).re < 0 := fun z hz ↦
    diskGreen_exp_log_re_neg (hρ_sub hz) (hL_exp z hz)
  have hL_a : L a = (α : ℂ) := by simp [L]
  have hL_deriv : deriv L a = a⁻¹ := by
    have h2 : a / a ∈ Complex.slitPlane := by
      rw [div_self ha_mem.2]; exact Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
    have h3 : HasDerivAt L ((1 / a) / (a / a) + 0) a :=
      (((hasDerivAt_id a).div_const a).clog h2).add (hasDerivAt_const a (α : ℂ))
    rw [div_self ha_mem.2, div_one, one_div, add_zero] at h3; exact h3.deriv
  have hne_tail : ∀ z ∈ Metric.ball a ρ, ∀ k : ℤ, k ≠ 0 →
      (L z + 2 * Real.pi * k * Complex.I) - (α : ℂ) ≠ 0 := fun z _ k hk h0 ↦ by
    have him : Complex.arg (z / a) + 2 * Real.pi * (k : ℝ) = 0 := by
      simpa [L, Complex.log_im] using congr_arg Complex.im h0
    have hsq := sq_pi_mul_le_sq_add_two_pi (Complex.abs_arg_le_pi (z / a)) hk
    rw [him] at hsq
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk))]
  let g : ℂ → ℤ → ℝ := fun z k ↦ if k = 0 then 0 else diskGreenTerm (α : ℂ) (L z) k
  have hg_nonneg : ∀ z ∈ Metric.ball a ρ, ∀ k : ℤ, 0 ≤ g z k := fun z hz k ↦ by
    dsimp only [g]; split_ifs with hk
    · exact le_rfl
    · exact (diskGreenTerm_pos hα (hL_re z hz) (hne_tail z hz k hk)).le
  have hg_sum : ∀ z ∈ Metric.ball a ρ, Summable (g z) := fun z hz ↦ by
    refine Summable.of_nonneg_of_le (hg_nonneg z hz) (fun k ↦ ?_)
      (by simpa only [mul_one_div] using (summable_inv_add_shift_sq ((L z).re - α)
        ((L z).im - (α : ℂ).im)).mul_left (2 * (L z).re * α))
    dsimp only [g]; split_ifs with hk
    · exact div_nonneg (by nlinarith [hL_re z hz, hα]) (by positivity)
    · exact diskGreenTerm_le hα (hL_re z hz) (hne_tail z hz k hk)
  let T : ℂ → ℝ := fun z ↦ ∑' k : ℤ, g z k
  have hT_harm : HarmonicOnNhd T (Metric.ball a ρ) :=
    harmonicOnNhd_tsum_ball hρ_pos (fun k ↦ by
      by_cases hk : k = 0
      · simp [g, hk]
      · simpa [g, hk] using
          harmonicOnNhd_diskGreenTerm_comp hα hL_ana hL_re (fun z hz ↦ hne_tail z hz k hk))
      hg_nonneg hg_sum
  have hdslope_ana : AnalyticOnNhd ℂ (dslope L a) (Metric.ball a ρ) :=
    (analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
      ((differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (mem_ball_self hρ_pos))).mpr hL_diff)
  let hLoc : ℂ → ℝ := fun z ↦ Real.log ‖L z + (α : ℂ)‖ - Real.log ‖dslope L a z‖ + T z
  have hLoc_harm : HarmonicAt hLoc a :=
    ((((hL_ana a (mem_ball_self hρ_pos)).add analyticAt_const).harmonicAt_log_norm (fun h0 ↦ by
        linarith [show α + α = 0 by simpa [hL_a] using congr_arg Complex.re h0])).sub
      ((hdslope_ana a (mem_ball_self hρ_pos)).harmonicAt_log_norm
        (by rw [dslope_same, hL_deriv]; exact inv_ne_zero ha_mem.2))).add
      (hT_harm a (mem_ball_self hρ_pos))
  let h : ℂ → ℝ := fun z ↦ if z = a then hLoc a else Gext z + Real.log ‖a - z‖
  have h_nhds : h =ᶠ[𝓝 a] hLoc := eventually_of_mem (ball_mem_nhds a hρ_pos) fun z hz ↦ by
    by_cases hza : z = a
    · simp [h, hza]
    · have hGz : Gext z = diskGreenTerm (α : ℂ) (L z) 0 + T z := by
        rw [hGext ⟨(hρ_sub hz).1, fun h0 ↦ h0.elim (hρ_sub hz).2 hza⟩,
          diskGreenSeries_pos_eq_tsum hr0 (hρ_sub hz).2 (hL_exp z hz)]
        exact (summable_diskGreenTerm_of_exp_eq ha_mem (hρ_sub hz) hza ha_exp
          (hL_exp z hz)).tsum_eq_add_tsum_ite 0
      have hnum_ne : L z + (α : ℂ) ≠ 0 := fun h0 ↦ by
        linarith [hL_re z hz, show (L z).re + α = 0 by simpa using congr_arg Complex.re h0]
      have hden_ne : L z - (α : ℂ) ≠ 0 := by
        simpa using (diskGreen_shift_ne_zero ha_mem (hρ_sub hz) hza ha_exp (hL_exp z hz) 0).2
      have hslope_eq : (z - a) * dslope L a z = L z - (α : ℂ) := by
        simpa [hL_a, smul_eq_mul] using sub_smul_dslope L a z
      have hdslope_ne : dslope L a z ≠ 0 := fun hd0 ↦ hden_ne (by rw [← hslope_eq, hd0, mul_zero])
      have hterm0 : diskGreenTerm (α : ℂ) (L z) 0 + Real.log ‖a - z‖ =
          Real.log ‖L z + (α : ℂ)‖ - Real.log ‖dslope L a z‖ := by
        rw [diskGreenTerm_def, Int.cast_zero, mul_zero, zero_mul, add_zero, Complex.conj_ofReal,
          Real.log_div (norm_ne_zero_iff.mpr hnum_ne) (norm_ne_zero_iff.mpr hden_ne),
          ← hslope_eq, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
            (norm_ne_zero_iff.mpr hdslope_ne), norm_sub_rev a z]
        ring
      dsimp only [h, hLoc]; rw [ite_eq_right hza, hGz]; linarith
  exact ⟨h, hLoc_harm.1.continuousAt.congr h_nhds.symm,
    (harmonicAt_congr_nhds h_nhds).2 hLoc_harm, fun _ hz ↦ ite_eq_right hz.2⟩

private lemma tendsto_diskGreenSeries_sphere_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {Gext : ℂ → ℝ}
    (hGext : Set.EqOn Gext (diskGreenSeries (r : ℂ)) (Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)})) :
    ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Tendsto Gext (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 0) := by
  set α : ℝ := Real.log r
  obtain ⟨hα, ha_exp, ha_norm, ha_mem⟩ := pos_real_disk_props hr0 hr1
  have hα_ne : α ≠ 0 := hα.ne
  let b : ℤ → ℝ := fun k ↦ 1 / ((α / 2) ^ 2 + (Real.pi * (k : ℝ)) ^ 2)
  have hb_sum : Summable b :=
    ((summable_inv_add_shift_sq α 0).mul_left 4).congr fun k ↦ by
      dsimp only [b]; rw [zero_add]
      have hd1 : (α / 2) ^ 2 + (Real.pi * (k : ℝ)) ^ 2 ≠ 0 := by positivity
      have hd2 : α ^ 2 + (2 * Real.pi * (k : ℝ)) ^ 2 ≠ 0 := by positivity
      field_simp; ring
  set M : ℝ := 2 * (-α) * ∑' k : ℤ, b k
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hr_lt_sqrt : r < Real.sqrt r := by nlinarith [Real.sq_sqrt hr0.le]
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, Real.sqrt r < ‖z‖ →
      0 ≤ Gext z ∧ Gext z ≤ M * (-Real.log ‖z‖) := fun z hz_ball hz_gt ↦ by
    have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (hsqrt_pos.trans hz_gt).ne'
    have hz_nea : z ≠ (r : ℂ) := fun h ↦ by rw [h, ha_norm] at hz_gt; linarith
    have hz_diff : z ∈ Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)} :=
      ⟨hz_ball, fun h ↦ h.elim hz_ne0 hz_nea⟩
    have hx_neg : Real.log ‖z‖ < 0 :=
      Real.log_neg (hsqrt_pos.trans hz_gt) (mem_ball_zero_iff.mp hz_ball)
    have hx_gt : α / 2 < Real.log ‖z‖ := by
      simpa [Real.log_sqrt hr0.le, α] using Real.log_lt_log hsqrt_pos hz_gt
    rw [hGext hz_diff, diskGreenSeries_pos_eq_tsum hr0 hz_ne0 (Complex.exp_log hz_ne0)]
    refine ⟨tsum_nonneg fun k ↦ (diskGreenTerm_pos_log_bounds hr0 hr1 hz_diff k).1.le, ?_⟩
    have hle : ∀ k : ℤ, diskGreenTerm (α : ℂ) (Complex.log z) k ≤
        (2 * (-α) * (-Real.log ‖z‖)) * b k := fun k ↦ by
      have h1 := (diskGreenTerm_pos_log_bounds hr0 hr1 hz_diff k).2
      rw [show 2 * Real.log ‖z‖ * α = 2 * (-α) * (-Real.log ‖z‖) by ring, div_eq_mul_one_div] at h1
      have hk_sq : (Real.pi * (k : ℝ)) ^ 2 ≤ (Complex.arg z + 2 * Real.pi * (k : ℝ)) ^ 2 :=
        if hk : k = 0 then by
          subst hk
          simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero]
          positivity
        else sq_pi_mul_le_sq_add_two_pi (Complex.abs_arg_le_pi z) hk
      exact h1.trans (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (by nlinarith))
    exact ((summable_diskGreenTerm_of_exp_eq ha_mem ⟨hz_ball, hz_ne0⟩ hz_nea ha_exp
      (Complex.exp_log hz_ne0)).tsum_le_tsum hle (hb_sum.mul_left _)).trans_eq
        (by rw [tsum_mul_left]; dsimp only [M]; ring)
  intro ζ hζ
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hev_gt : ∀ᶠ z in 𝓝[Metric.ball (0 : ℂ) 1] ζ, Real.sqrt r < ‖z‖ :=
    nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (lt_mem_nhds
      (by simpa [hζ_norm, Real.sqrt_one] using Real.sqrt_lt_sqrt hr0.le hr1)))
  have hlim_upper : Tendsto (fun z : ℂ ↦ M * (-Real.log ‖z‖))
      (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 0) := by
    rw [show (0 : ℝ) = M * (-Real.log ‖ζ‖) by rw [hζ_norm, Real.log_one, neg_zero, mul_zero]]
    exact (continuousAt_const.mul (continuousAt_id.norm.log
      (by simp [hζ_norm])).neg).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (by filter_upwards [self_mem_nhdsWithin, hev_gt] with z hz hgt; exact (hbound z hz hgt).1)
    (by filter_upwards [self_mem_nhdsWithin, hev_gt] with z hz hgt; exact (hbound z hz hgt).2)

private lemma sum_Icc_inv_add_shift_le {s y : ℝ} (hs : 0 < s) (hy : |y| ≤ Real.pi) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-N : ℤ) N, s / (s ^ 2 + 4 * (y + 2 * Real.pi * k) ^ 2)) ≤ 1 / s + 1 / 2 := by
  let g : ℤ → ℝ := fun k ↦ s / (s ^ 2 + 4 * (y + 2 * Real.pi * k) ^ 2)
  change (∑ k ∈ Finset.Icc (-N : ℤ) N, g k) ≤ 1 / s + 1 / 2
  rw [sum_Icc_neg_eq_add_range]
  have hg0 : g 0 ≤ 1 / s := (div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hs)
    (by linarith [sq_nonneg (y + 2 * Real.pi * ((0 : ℤ) : ℝ))])).trans_eq (by
      have hsne := hs.ne'; field_simp)
  let f : ℝ → ℝ := fun t ↦ (1 / (2 * Real.pi)) * Real.arctan (2 * Real.pi * t / s)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (s / (s ^ 2 + 4 * Real.pi ^ 2 * t ^ 2)) t := fun t ↦ by
    have hmul := ((Real.hasDerivAt_arctan (2 * Real.pi * t / s)).comp t
      (by simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const s)).const_mul
      (1 / (2 * Real.pi))
    have hpi := Real.pi_ne_zero; have hsne := hs.ne'
    have hd1 : 1 + (2 * Real.pi * t / s) ^ 2 ≠ 0 := by positivity
    have hd2 : s ^ 2 + 4 * Real.pi ^ 2 * t ^ 2 ≠ 0 := by positivity
    rwa [show (1 / (2 * Real.pi)) * (1 / (1 + (2 * Real.pi * t / s) ^ 2) * (2 * Real.pi / s)) =
      s / (s ^ 2 + 4 * Real.pi ^ 2 * t ^ 2) by field_simp; ring] at hmul
  have hstep : ∀ j : ℕ,
      g (j + 1 : ℕ) + g (-(j + 1 : ℕ)) ≤ 2 * (f ((j + 1 : ℕ) : ℝ) - f (j : ℝ)) := fun j ↦ by
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have hgm : ∀ k : ℤ, (Real.pi * m) ^ 2 ≤ (y + 2 * Real.pi * (k : ℝ)) ^ 2 →
        g k ≤ s / (s ^ 2 + 4 * Real.pi ^ 2 * m ^ 2) := fun k hk ↦
      div_le_div_of_nonneg_left hs.le (by positivity) (by nlinarith)
    have hgm_pos := hgm (j + 1 : ℕ) (by
      simpa [m] using sq_pi_mul_le_sq_add_two_pi hy (show ((j + 1 : ℕ) : ℤ) ≠ 0 by positivity))
    have hgm_neg := hgm (-(j + 1 : ℕ)) (by
      have h := sq_pi_mul_le_sq_add_two_pi hy (show -((j + 1 : ℕ) : ℤ) ≠ 0 by omega)
      refine le_trans ?_ h
      push_cast [m]
      exact le_of_eq (by ring))
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope f
      (fun t ↦ s / (s ^ 2 + 4 * Real.pi ^ 2 * t ^ 2)) (Nat.cast_lt.mpr (Nat.lt_succ_self j))
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hf_deriv t)
    rw [show m - (j : ℝ) = 1 by dsimp only [m]; push_cast; ring, div_one] at hcmvt
    have hc_sq : c ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ((Nat.cast_nonneg j).trans hc.1.le) hc.2.le 2
    have hle_diff : s / (s ^ 2 + 4 * Real.pi ^ 2 * m ^ 2) ≤ f m - f (j : ℝ) :=
      hcmvt ▸ div_le_div_of_nonneg_left hs.le (by positivity) (by nlinarith [sq_nonneg Real.pi])
    linarith
  have hsum_range : (∑ j ∈ Finset.range N, (g (j + 1 : ℕ) + g (-(j + 1 : ℕ)))) ≤ 1 / 2 :=
    (Finset.sum_le_sum fun j _ ↦ hstep j).trans (by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun n : ℕ ↦ f (n : ℝ)) N, Nat.cast_zero]
      have hf0 : f 0 = 0 := by simp [f]
      have h14 : (1 / (2 * Real.pi)) * (Real.pi / 2) = 1 / 4 := by
        have hpi := Real.pi_ne_zero; field_simp; ring
      linarith [mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (2 * Real.pi * (N : ℝ) / s))
        (one_div_pos.mpr (mul_pos two_pos Real.pi_pos))])
  linarith

private lemma bdd_diskGreenSeries_near_zero_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) (r ^ 2) \ {0},
      |diskGreenSeries (r : ℂ) z| ≤ 4 + 4 * (-Real.log r) := by
  set α : ℝ := Real.log r
  obtain ⟨hα, ha_exp, ha_norm, ha_mem⟩ := pos_real_disk_props hr0 hr1
  intro z hz
  have hz_lt_r2 : ‖z‖ < r ^ 2 := mem_ball_zero_iff.mp hz.1
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hz_lt_r2.trans ((by nlinarith : r ^ 2 < r).trans hr1))
  have hz_nea : z ≠ (r : ℂ) := fun h ↦ by rw [h, ha_norm] at hz_lt_r2; nlinarith
  have hz_diff : z ∈ Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)} := ⟨hz_ball, fun h ↦ h.elim hz.2 hz_nea⟩
  have hSum := summable_diskGreenTerm_of_exp_eq ha_mem ⟨hz_ball, hz.2⟩ hz_nea ha_exp
    (Complex.exp_log hz.2)
  set x : ℝ := Real.log ‖z‖; set s : ℝ := -x
  have hx_lt : x < 2 * α := by
    simpa [x, α, Real.log_pow] using Real.log_lt_log (norm_pos_iff.mpr hz.2) hz_lt_r2
  have hs_gt : 2 * (-α) < s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  rw [diskGreenSeries_pos_eq_tsum hr0 hz.2 (Complex.exp_log hz.2),
    abs_of_nonneg (tsum_nonneg fun k ↦ (diskGreenTerm_pos_log_bounds hr0 hr1 hz_diff k).1.le)]
  refine le_of_tendsto (hSum.hasSum.comp tendsto_Icc_neg_atTop) (Eventually.of_forall fun N ↦ ?_)
  have hterm_le : ∀ k : ℤ, diskGreenTerm (α : ℂ) (Complex.log z) k ≤
      (8 * (-α)) * (s / (s ^ 2 + 4 * (Complex.arg z + 2 * Real.pi * k) ^ 2)) := fun k ↦ by
    have hsq : s ^ 2 / 4 ≤ (x - α) ^ 2 := by
      have hhalf : s / 2 ≤ -(x - α) := by dsimp only [s]; linarith
      nlinarith [pow_le_pow_left₀ (by linarith) hhalf 2]
    have hden_pos : 0 < s ^ 2 / 4 + (Complex.arg z + 2 * Real.pi * (k : ℝ)) ^ 2 := by positivity
    refine (diskGreenTerm_pos_log_bounds hr0 hr1 hz_diff k).2.trans
      ((div_le_div_of_nonneg_left (show 0 ≤ 2 * x * α by dsimp only [s] at hs_pos; nlinarith)
        hden_pos (by linarith)).trans_eq ?_)
    have hd1 := hden_pos.ne'
    have hd2 : s ^ 2 + 4 * (Complex.arg z + 2 * Real.pi * (k : ℝ)) ^ 2 ≠ 0 := by positivity
    dsimp only [s]; field_simp; ring
  have hinv_le : 1 / s ≤ 1 / (2 * (-α)) := one_div_le_one_div_of_le (by linarith) hs_gt.le
  have hbound : 1 / s + 1 / 2 ≤ 1 / (2 * (-α)) + 1 / 2 := by linarith
  refine ((Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq (Finset.mul_sum ..).symm).trans
    ((mul_le_mul_of_nonneg_left
      ((sum_Icc_inv_add_shift_le hs_pos (Complex.abs_arg_le_pi z) N).trans hbound)
      (by linarith)).trans_eq (by have hαne : α ≠ 0 := hα.ne; field_simp; ring))

private lemma diskGreenSeries_eq_diskGreen_of_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)}) :
    diskGreenSeries (r : ℂ) z = diskGreen (r : ℂ) z := by
  set a : ℂ := (r : ℂ)
  obtain ⟨_, ha_exp, ha_norm, ha_mem⟩ := pos_real_disk_props hr0 hr1
  have hG_harm := harmonicOnNhd_diskGreenSeries_pos hr0 hr1
  have hG_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0, a}, 0 < diskGreenSeries a w := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ hw.2 (Or.inl h)
    rw [diskGreenSeries_pos_eq_tsum hr0 hw0 (Complex.exp_log hw0)]
    exact (diskGreenTerm_pos_log_bounds hr0 hr1 hw 0).1.trans_le
      ((summable_diskGreenTerm_of_exp_eq ha_mem ⟨hw.1, hw0⟩ (fun h ↦ hw.2 (Or.inr h)) ha_exp
        (Complex.exp_log hw0)).le_tsum 0 fun k _ ↦
          (diskGreenTerm_pos_log_bounds hr0 hr1 hw k).1.le)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_sub : Metric.ball (0 : ℂ) (r ^ 2) \ {0} ⊆ Metric.ball (0 : ℂ) 1 \ {0, a} := fun w hw ↦ by
    have hw_lt : ‖w‖ < r ^ 2 := mem_ball_zero_iff.mp hw.1
    exact ⟨mem_ball_zero_iff.mpr (hw_lt.trans ((by nlinarith : r ^ 2 < r).trans hr1)),
      fun h ↦ h.elim hw.2 fun hwa ↦ by rw [hwa, ha_norm] at hw_lt; nlinarith⟩
  obtain ⟨v, hv_harm, hv_eq⟩ := Complex.Uniformization.harmonicOnNhd_removable_singularity hr2_pos
    (hG_harm.mono hr2_sub) ⟨4 + 4 * (-Real.log r), bdd_diskGreenSeries_near_zero_pos hr0 hr1⟩
  let Gext : ℂ → ℝ := fun w ↦ if w = 0 then v 0 else diskGreenSeries a w
  have hGext_eq : Set.EqOn Gext (diskGreenSeries a) (Metric.ball (0 : ℂ) 1 \ {0, a}) :=
    fun _ hw ↦ ite_eq_right (fun h ↦ hw.2 (Or.inl h))
  have hGext_green : IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a Gext := by
    rw [isGreenFunctionOn_ball_iff]
    refine ⟨?_, ?_, tendsto_diskGreenSeries_sphere_pos hr0 hr1 hGext_eq,
      exists_harmonicAt_add_log_diskGreenSeries_pos hr0 hr1 hGext_eq⟩
    · intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        refine (harmonicAt_congr_nhds (eventually_of_mem (ball_mem_nhds (0 : ℂ) hr2_pos)
          fun u hu ↦ ?_)).2 (hv_harm 0 (mem_ball_self hr2_pos))
        by_cases hu0 : u = 0
        · simp [Gext, hu0]
        · dsimp only [Gext]; rw [ite_eq_right hu0, hv_eq ⟨hu, hu0⟩]
      · exact (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ne.mem_nhds hw0)
          fun _ hu ↦ ite_eq_right hu)).2 (hG_harm w ⟨hw.1, fun h ↦ h.elim hw0 hw.2⟩)
    · intro w hw
      by_cases hw0 : w = 0
      · subst hw0; dsimp only [Gext]; rw [ite_eq_left rfl]
        set ρ₀ : ℝ := r ^ 2 / 2
        have hρ₀_pos : 0 < ρ₀ := half_pos hr2_pos
        have hcb_sub : Metric.closedBall (0 : ℂ) |ρ₀| ⊆ Metric.ball (0 : ℂ) (r ^ 2) := by
          rw [abs_of_pos hρ₀_pos]; exact Metric.closedBall_subset_ball (half_lt_self hr2_pos)
        have hsph_sub : Metric.sphere (0 : ℂ) |ρ₀| ⊆ Metric.ball (0 : ℂ) (r ^ 2) \ {0} :=
          fun _ hu ↦ by
            rw [abs_of_pos hρ₀_pos, mem_sphere_zero_iff_norm] at hu
            exact ⟨mem_ball_zero_iff.mpr (by rw [hu]; exact half_lt_self hr2_pos),
              norm_ne_zero_iff.mp (by rw [hu]; exact hρ₀_pos.ne')⟩
        have hv_cont : ContinuousOn v (Metric.sphere (0 : ℂ) |ρ₀|) :=
          (hv_harm.mono hcb_sub).continuousOn.mono Metric.sphere_subset_closedBall
        obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere (0 : ℂ) |ρ₀|).exists_isMinOn
          ⟨(ρ₀ : ℂ), by simp [Real.norm_eq_abs]⟩ hv_cont
        have hw₀_pos : 0 < v w₀ :=
          (hv_eq (hsph_sub hw₀_mem)).symm ▸ hG_pos w₀ (hr2_sub (hsph_sub hw₀_mem))
        have hle_avg : v w₀ ≤ Real.circleAverage v 0 ρ₀ := by
          rw [← Real.circleAverage_const (v w₀) (0 : ℂ) ρ₀]
          exact Real.circleAverage_mono (circleIntegrable_const _ _ _)
            hv_cont.circleIntegrable' fun _ hu ↦ hw₀_min hu
        linarith [(hv_harm.mono hcb_sub).circleAverage_eq]
      · dsimp only [Gext]; rw [ite_eq_right hw0]
        exact hG_pos w ⟨hw.1, fun h ↦ h.elim hw0 hw.2⟩
  rw [← hGext_eq hz]
  exact eqOn_diskGreen_of_isGreenFunctionOn_ball ha_mem.1 hGext_green
    ⟨hz.1, fun h ↦ hz.2 (Or.inr h)⟩

/-- Branch-independent `HasSum` expansion of the unit-disk Green's function: for any `a, z` in
the punctured unit disk with `z ≠ a` and any logarithms `aLog, zLog` with `Complex.exp aLog = a`
and `Complex.exp zLog = z`, `diskGreenTerm aLog zLog` has sum `diskGreen a z`. -/
theorem hasSum_diskGreenTerm_of_exp_eq {a z aLog zLog : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : z ≠ a) (haLog : Complex.exp aLog = a) (hzLog : Complex.exp zLog = z) :
    HasSum (diskGreenTerm aLog zLog) (diskGreen a z) := by
  set θ : ℝ := aLog.im; set u : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I); set r : ℝ := ‖a‖
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θ)
  have hr0 : 0 < r := norm_pos_iff.mpr ha.2
  have haLog_sub : aLog - (θ : ℂ) * Complex.I = (Real.log r : ℂ) := by
    have hre : aLog.re = Real.log r := by
      rw [show r = Real.exp aLog.re by dsimp only [r]; rw [← haLog, Complex.norm_exp], Real.log_exp]
    apply Complex.ext <;> simp [θ, hre]
  have hau_eq : a * u = (r : ℂ) := by
    rw [show a * u = Complex.exp (aLog - (θ : ℂ) * Complex.I) by
      rw [← haLog, ← Complex.exp_add]; congr 1; push_cast; ring,
      haLog_sub, ← Complex.ofReal_exp, Real.exp_log hr0]
  have hzu_exp : Complex.exp (zLog - (θ : ℂ) * Complex.I) = z * u := by
    rw [← hzLog, ← Complex.exp_add]; congr 1; push_cast; ring
  have hzu_ne0 : z * u ≠ 0 := mul_ne_zero hz.2 (Complex.exp_ne_zero _)
  have hzu_mem : z * u ∈ Metric.ball (0 : ℂ) 1 \ {0, (r : ℂ)} :=
    ⟨mem_ball_zero_iff.mpr (by rw [norm_mul, hu_norm, mul_one]; exact mem_ball_zero_iff.mp hz.1),
      fun h ↦ h.elim hzu_ne0 fun hzr ↦
        hza (mul_right_cancel₀ (Complex.exp_ne_zero _) (by rwa [hau_eq]))⟩
  have hTsum : (∑' k : ℤ, diskGreenTerm aLog zLog k) = diskGreen a z :=
    calc (∑' k : ℤ, diskGreenTerm aLog zLog k)
        = ∑' k : ℤ, diskGreenTerm (Real.log r : ℂ) (zLog - (θ : ℂ) * Complex.I) k := by
          rw [← haLog_sub]
          exact tsum_congr fun k ↦ (diskGreenTerm_sub_ofReal_mul_I aLog zLog θ k).symm
      _ = diskGreenSeries (r : ℂ) (z * u) :=
          (diskGreenSeries_pos_eq_tsum hr0 hzu_ne0 hzu_exp).symm
      _ = diskGreen (r : ℂ) (z * u) :=
          diskGreenSeries_eq_diskGreen_of_pos hr0 (mem_ball_zero_iff.mp ha.1) hzu_mem
      _ = diskGreen a z := by rw [← hau_eq, diskGreen_mul_unit hu_norm]
  rw [← hTsum]; exact (summable_diskGreenTerm_of_exp_eq ha hz hza haLog hzLog).hasSum

/-- Branch independence of the `tsum` of the unit-disk Green's function series: for any `a, z` in
the punctured unit disk with `z ≠ a` and any logarithms `aLog, zLog` with `Complex.exp aLog = a`
and `Complex.exp zLog = z`, the `ℤ`-series `diskGreenTerm aLog zLog` sums to `diskGreen a z`. -/
theorem tsum_diskGreenTerm_eq_of_exp_eq {a z aLog zLog : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : z ≠ a) (haLog : Complex.exp aLog = a) (hzLog : Complex.exp zLog = z) :
    (∑' k : ℤ, diskGreenTerm aLog zLog k) = diskGreen a z :=
  (hasSum_diskGreenTerm_of_exp_eq ha hz hza haLog hzLog).tsum_eq

/-- Two choices of complex logarithms `(aLog₁, zLog₁)` and `(aLog₂, zLog₂)` with the same
exponentials in `Metric.ball (0 : ℂ) 1 \ {0}` yield identical `tsum` values for `diskGreenTerm`. -/
theorem tsum_diskGreenTerm_eq_tsum_of_exp_eq {aLog₁ zLog₁ aLog₂ zLog₂ : ℂ}
    (ha : Complex.exp aLog₁ ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hz : Complex.exp zLog₁ ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : Complex.exp zLog₁ ≠ Complex.exp aLog₁)
    (haEq : Complex.exp aLog₁ = Complex.exp aLog₂)
    (hzEq : Complex.exp zLog₁ = Complex.exp zLog₂) :
    (∑' k : ℤ, diskGreenTerm aLog₁ zLog₁ k) = ∑' k : ℤ, diskGreenTerm aLog₂ zLog₂ k := by
  rw [tsum_diskGreenTerm_eq_of_exp_eq ha hz hza rfl rfl,
    tsum_diskGreenTerm_eq_of_exp_eq ha hz hza haEq.symm hzEq.symm]

/-- Summability of the unit-disk Green's function series `diskGreenTerm (Complex.log a)
(Complex.log z)` for `a, z ∈ Metric.ball (0 : ℂ) 1 \ {0}` with `z ≠ a`. -/
theorem summable_diskGreenTerm {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : z ≠ a) :
    Summable (diskGreenTerm (Complex.log a) (Complex.log z)) :=
  summable_diskGreenTerm_of_exp_eq ha hz hza (Complex.exp_log ha.2) (Complex.exp_log hz.2)

/-- `HasSum` form of the series expansion of `diskGreen a z` for `a, z ∈ Metric.ball (0 : ℂ) 1 \
{0}` with `z ≠ a`. -/
theorem hasSum_diskGreen {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : z ≠ a) :
    HasSum (diskGreenTerm (Complex.log a) (Complex.log z)) (diskGreen a z) :=
  hasSum_diskGreenTerm_of_exp_eq ha hz hza (Complex.exp_log ha.2) (Complex.exp_log hz.2)

/-- Series expansion of the unit-disk Green's function: for `a, z ∈ Metric.ball (0 : ℂ) 1 \ {0}`
with `z ≠ a`, `diskGreen a z = diskGreenSeries a z`. -/
theorem diskGreen_eq_tsum {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hza : z ≠ a) :
    diskGreen a z = diskGreenSeries a z :=
  (hasSum_diskGreen ha hz hza).tsum_eq.symm

/-- Combining uniqueness of the classical Green's function on `Metric.ball (0 : ℂ) 1` with the
series expansion: any function `G` satisfying `IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a G`
for `a ∈ Metric.ball (0 : ℂ) 1 \ {0}` equals `diskGreenSeries a z` for all
`z ∈ Metric.ball (0 : ℂ) 1 \ {0, a}`. -/
theorem eq_diskGreenSeries_of_isGreenFunctionOn {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1 \ {0}) {G : ℂ → ℝ}
    (hG : IsGreenFunctionOn (Metric.ball (0 : ℂ) 1) a G)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0, a}) :
    G z = diskGreenSeries a z := by
  have hz_ne0 : z ≠ 0 := fun h ↦ hz.2 (Or.inl h)
  have hz_nea : z ≠ a := fun h ↦ hz.2 (Or.inr h)
  rw [eqOn_diskGreen_of_isGreenFunctionOn_ball ha.1 hG ⟨hz.1, hz_nea⟩]
  exact diskGreen_eq_tsum ha ⟨hz.1, hz_ne0⟩ hz_nea

end Papers.arxiv_2511_03872
