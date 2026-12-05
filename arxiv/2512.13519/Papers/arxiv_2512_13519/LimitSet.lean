module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.Analysis.Complex.Fuchsian.Shimizu
public import TauCeti.Analysis.Complex.UpperHalfPlane.Compactification
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Topology.Compactification.OnePoint.Map

/-!
# Limit Set and Classification of Limit Points of Fuchsian Groups

This module formalizes Section 2.1 of Amadou Sy and Masseye Gaye (listed as Masseye Gaye et Amadou
Sy in the manuscript), *R\'ecurrence ou non minimalit\'e des adh\'erences des orbites
irr\'eguli\`eres du flot horocyclique de finesse infinie* (`arXiv:2512.13519v2`, `Minimality.tex`).

For a subgroup `Γ ≤ PSL(2, ℝ)` acting on the upper half-plane `ℍ` and its ideal boundary
`∂ℍ = OnePoint ℝ`, we embed `ℍ` and `OnePoint ℝ` into the Riemann sphere `OnePoint ℂ`, define
the limit set `Λ(Γ)`, decompose `Λ(Γ)` into horocyclic (`Λ_h`), discrete (`Λ_d`), parabolic
(`Λ_p`), and irregular (`Λ_irr`) limit points using open horoballs, establish `Γ`-invariance and
the partition theorem for discrete groups, prove the boundary-at-infinity criteria for `Λ_h` and
`Λ_d`, and formulate the Beardon--Maskit geometric finiteness characterization.

## Main declarations

* `Papers.arxiv_2512_13519.boundaryPointToSphere`,
  `Papers.arxiv_2512_13519.isClosedEmbedding_boundaryPointToSphere`,
  `Papers.arxiv_2512_13519.continuous_boundaryPointToSphere`, and
  `Papers.arxiv_2512_13519.upperHalfPlaneToSphere`: canonical embeddings of `OnePoint ℝ` and
  `ℍ` into `OnePoint ℂ`.
* `Papers.arxiv_2512_13519.tendsto_cobounded_of_tendsto_onePoint_infty`,
  `Papers.arxiv_2512_13519.tendsto_norm_atTop_of_tendsto_upperHalfPlaneToSphere`,
  `Papers.arxiv_2512_13519.tendsto_upperHalfPlaneToSphere_of_norm_atTop`, and
  `Papers.arxiv_2512_13519.tendsto_upperHalfPlaneToSphere_smul`: boundary convergence criteria in
  `OnePoint ℂ`.
* `Papers.arxiv_2512_13519.orbitPointSet` and `Papers.arxiv_2512_13519.limitSet`: the orbit
  `Γ • I` in `OnePoint ℂ` and the limit set `Λ(Γ) ⊆ OnePoint ℝ`, with `Γ`-invariance
  (`smul_mem_limitSet_iff`) and the identity `Λ(Γ) = \overline{Γ • I} \setminus (Γ • I)` for
  discrete `Γ` (`boundaryPointToSphere_image_limitSet_eq`).
* `Papers.arxiv_2512_13519.horoballAtInfty` and `Papers.arxiv_2512_13519.IsOpenHoroballAt`:
  open horoballs based at ideal points `ξ ∈ OnePoint ℝ`.
* `Papers.arxiv_2512_13519.horocyclicLimitSet`, `Papers.arxiv_2512_13519.discreteLimitSet`,
  `Papers.arxiv_2512_13519.parabolicLimitSet`, and
  `Papers.arxiv_2512_13519.irregularLimitSet`: the four limit-point classes `Λ_h`, `Λ_d`,
  `Λ_p`, and `Λ_irr`, together with their `Γ`-invariance and pairwise disjoint partition
  (`limitSet_partition`).
* `Papers.arxiv_2512_13519.infty_notMem_horocyclicLimitSet_iff` and
  `Papers.arxiv_2512_13519.infty_notMem_discreteLimitSet_of_tendsto`: criteria at `∞` for
  non-membership in `Λ_h` and `Λ_d`.
* `Papers.arxiv_2512_13519.IsGeometricallyFinite`,
  `Papers.arxiv_2512_13519.isGeometricallyFinite_iff_limitSet_eq_union`, and
  `Papers.arxiv_2512_13519.not_isGeometricallyFinite_of_nonempty_irregularLimitSet`:
  geometric finiteness characterized by `Λ(Γ) = Λ_h ∪ Λ_p`.

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`), Section 2.1:
  - Definition of `Λ`, `Λ_h`, `Λ_d`, `Λ_p`, `Λ_irr` -> `limitSet`,
    `boundaryPointToSphere_image_limitSet_eq`, `horocyclicLimitSet`, `discreteLimitSet`,
    `parabolicLimitSet`, `irregularLimitSet`.
  - `Γ`-invariant partition of `Λ` -> `smul_mem_horocyclicLimitSet_iff`,
    `smul_mem_discreteLimitSet_iff`, `smul_mem_parabolicLimitSet_iff`,
    `smul_mem_irregularLimitSet_iff`, `limitSet_partition`.
  - Remark 2.1 -> `infty_notMem_horocyclicLimitSet_iff`,
    `infty_notMem_discreteLimitSet_of_tendsto`.
  - Theorem 2.1 -> `IsGeometricallyFinite`, `isGeometricallyFinite_iff_limitSet_eq_union`,
    `not_isGeometricallyFinite_of_nonempty_irregularLimitSet`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

open Matrix.ProjectiveSpecialLinearGroup (IsParabolic isParabolic_conj_iff
  mk_smul_infty_eq_coe_iff mk_smul_infty_eq_infty_iff upperRightHom upperRightHom_apply
  upperRightHom_smul_infty)
open TauCeti.UpperHalfPlane (exists_coe_smul_eq_mul_add_of_smul_infty upperRightHom_smul)

/-! ### Boundary Embedding and Limit Set -/

/-- The canonical embedding of the ideal boundary `OnePoint ℝ` into the Riemann sphere
`OnePoint ℂ`, sending `x : ℝ` to `(x : ℂ)` and `∞` to `∞`. -/
@[expose] def boundaryPointToSphere (ξ : OnePoint ℝ) : OnePoint ℂ :=
  ξ.elim ∞ fun x : ℝ ↦ ((x : ℂ) : OnePoint ℂ)

/-- Unfolding lemma for `boundaryPointToSphere`. -/
theorem boundaryPointToSphere_def (ξ : OnePoint ℝ) :
    boundaryPointToSphere ξ = ξ.elim ∞ fun x : ℝ ↦ ((x : ℂ) : OnePoint ℂ) :=
  rfl

/-- `boundaryPointToSphere` maps a finite boundary point `x : ℝ` to `(x : ℂ)` in `OnePoint ℂ`. -/
@[simp]
theorem boundaryPointToSphere_coe (x : ℝ) :
    boundaryPointToSphere (x : OnePoint ℝ) = ((x : ℂ) : OnePoint ℂ) :=
  rfl

/-- `boundaryPointToSphere` maps `∞ : OnePoint ℝ` to `∞ : OnePoint ℂ`. -/
@[simp]
theorem boundaryPointToSphere_infty :
    boundaryPointToSphere ∞ = ∞ :=
  rfl

private theorem boundaryPointToSphere_eq_onePointMap :
    boundaryPointToSphere = OnePoint.map (Complex.ofReal : ℝ → ℂ) := by
  funext ξ
  induction ξ using OnePoint.rec <;> rfl

/-- `boundaryPointToSphere` is a closed embedding `OnePoint ℝ → OnePoint ℂ`. -/
theorem isClosedEmbedding_boundaryPointToSphere : IsClosedEmbedding boundaryPointToSphere := by
  rw [boundaryPointToSphere_eq_onePointMap]
  exact TauCeti.isClosedEmbedding_onePointMap Complex.isometry_ofReal.isClosedEmbedding

/-- `boundaryPointToSphere` is continuous. -/
theorem continuous_boundaryPointToSphere : Continuous boundaryPointToSphere :=
  isClosedEmbedding_boundaryPointToSphere.continuous

/-- `boundaryPointToSphere` is injective. -/
theorem boundaryPointToSphere_injective : Function.Injective boundaryPointToSphere :=
  isClosedEmbedding_boundaryPointToSphere.injective

/-- The canonical embedding of the upper half-plane `ℍ` into the Riemann sphere `OnePoint ℂ`. -/
@[expose] def upperHalfPlaneToSphere (z : ℍ) : OnePoint ℂ :=
  ((z : ℂ) : OnePoint ℂ)

/-- Unfolding lemma for `upperHalfPlaneToSphere`. -/
theorem upperHalfPlaneToSphere_def (z : ℍ) :
    upperHalfPlaneToSphere z = ((z : ℂ) : OnePoint ℂ) :=
  rfl

/-- Evaluation of `upperHalfPlaneToSphere` at `z : ℍ`. -/
@[simp]
theorem upperHalfPlaneToSphere_apply (z : ℍ) :
    upperHalfPlaneToSphere z = ((z : ℂ) : OnePoint ℂ) :=
  rfl

/-- `upperHalfPlaneToSphere` is injective. -/
theorem upperHalfPlaneToSphere_injective : Function.Injective upperHalfPlaneToSphere := by
  intro z₁ z₂ h
  exact UpperHalfPlane.coe_injective (OnePoint.coe_injective h)

/-- Ideal boundary points and points of `ℍ` have disjoint images in `OnePoint ℂ`. -/
theorem boundaryPointToSphere_ne_upperHalfPlaneToSphere (ξ : OnePoint ℝ) (z : ℍ) :
    boundaryPointToSphere ξ ≠ upperHalfPlaneToSphere z := by
  induction ξ using OnePoint.rec with
  | infty => exact OnePoint.infty_ne_coe _
  | coe x =>
    intro h
    have hc : (x : ℂ) = (z : ℂ) := OnePoint.coe_injective h
    have him : ((x : ℂ)).im = ((z : ℂ)).im := congrArg Complex.im hc
    simp only [Complex.ofReal_im, coe_im] at him
    exact z.im_ne_zero him.symm

/-- The orbit `Γ • I` embedded into the Riemann sphere `OnePoint ℂ`. -/
@[expose] def orbitPointSet (Γ : Subgroup PSL(2, ℝ)) : Set (OnePoint ℂ) :=
  Set.range fun γ : Γ ↦ upperHalfPlaneToSphere ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)

/-- Unfolding lemma for `orbitPointSet`. -/
theorem orbitPointSet_def (Γ : Subgroup PSL(2, ℝ)) :
    orbitPointSet Γ =
      Set.range fun γ : Γ ↦ upperHalfPlaneToSphere ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) :=
  rfl

/-- Membership characterization for `orbitPointSet`. -/
@[simp]
theorem mem_orbitPointSet_iff {Γ : Subgroup PSL(2, ℝ)} {w : OnePoint ℂ} :
    w ∈ orbitPointSet Γ ↔
      ∃ γ : Γ, upperHalfPlaneToSphere ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) = w :=
  Iff.rfl

/-- No ideal boundary point lies in `orbitPointSet Γ`. -/
theorem boundaryPointToSphere_notMem_orbitPointSet (Γ : Subgroup PSL(2, ℝ)) (ξ : OnePoint ℝ) :
    boundaryPointToSphere ξ ∉ orbitPointSet Γ := by
  rintro ⟨γ, hγ⟩
  exact boundaryPointToSphere_ne_upperHalfPlaneToSphere ξ _ hγ.symm

/-- The limit set `Λ(Γ) ⊆ OnePoint ℝ` of a subgroup `Γ ≤ PSL(2, ℝ)`, consisting of all ideal
boundary points lying in the closure of `Γ • I` inside `OnePoint ℂ`. -/
@[expose] def limitSet (Γ : Subgroup PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  {ξ : OnePoint ℝ | boundaryPointToSphere ξ ∈ closure (orbitPointSet Γ)}

/-- Unfolding lemma for `limitSet`. -/
theorem limitSet_def (Γ : Subgroup PSL(2, ℝ)) :
    limitSet Γ = {ξ : OnePoint ℝ | boundaryPointToSphere ξ ∈ closure (orbitPointSet Γ)} :=
  rfl

/-- Membership characterization for `limitSet`. -/
@[simp]
theorem mem_limitSet_iff {Γ : Subgroup PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    ξ ∈ limitSet Γ ↔ boundaryPointToSphere ξ ∈ closure (orbitPointSet Γ) :=
  Iff.rfl

/-- If a sequence in `ℂ` converges to `∞` in `OnePoint ℂ`, it tends to `cobounded ℂ`. -/
theorem tendsto_cobounded_of_tendsto_onePoint_infty {w : ℕ → ℂ}
    (h : Tendsto (fun n ↦ (w n : OnePoint ℂ)) atTop (𝓝 ∞)) :
    Tendsto w atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
  intro R
  have hcomp : IsCompact (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe
  have hmem : (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (∞ : OnePoint ℂ) :=
    hcomp.isClosed.isOpen_compl.mem_nhds fun hinf ↦ by
      rcases hinf with ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
  filter_upwards [h.eventually hmem] with n hn
  simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
    Metric.mem_closedBall, dist_zero_right, not_le] at hn
  exact hn.le

/-- If `upperHalfPlaneToSphere (f n) → ∞` in `OnePoint ℂ`, then `‖(f n : ℂ)‖ → +∞`. -/
theorem tendsto_norm_atTop_of_tendsto_upperHalfPlaneToSphere {f : ℕ → ℍ}
    (hf : Tendsto (fun n ↦ upperHalfPlaneToSphere (f n)) atTop (𝓝 (∞ : OnePoint ℂ))) :
    Tendsto (fun n ↦ ‖((f n : ℍ) : ℂ)‖) atTop atTop :=
  tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_tendsto_onePoint_infty hf)

/-- If `‖(f n : ℂ)‖ → +∞`, then `upperHalfPlaneToSphere (f n) → ∞` in `OnePoint ℂ`. -/
theorem tendsto_upperHalfPlaneToSphere_of_norm_atTop {f : ℕ → ℍ}
    (hf : Tendsto (fun n ↦ ‖((f n : ℍ) : ℂ)‖) atTop atTop) :
    Tendsto (fun n ↦ upperHalfPlaneToSphere (f n)) atTop (𝓝 (∞ : OnePoint ℂ)) :=
  TauCeti.tendsto_coe_infty_of_tendsto_cobounded (tendsto_norm_atTop_iff_cobounded.mp hf)

/-- Left multiplication by `g : PSL(2, ℝ)` preserves convergence of sequences in `ℍ` to ideal
boundary points in `OnePoint ℂ`. -/
theorem tendsto_upperHalfPlaneToSphere_smul (g : PSL(2, ℝ)) {z : ℕ → ℍ}
    {ξ : OnePoint ℝ}
    (hz : Tendsto (fun n ↦ upperHalfPlaneToSphere (z n)) atTop (𝓝 (boundaryPointToSphere ξ))) :
    Tendsto (fun n ↦ upperHalfPlaneToSphere (g • z n)) atTop
      (𝓝 (boundaryPointToSphere (g • ξ))) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.det_coe
  have hformula (w : ℍ) :
      (((((A : PSL(2, ℝ)) • w : ℍ) : ℂ))) =
        ((A 0 0 : ℂ) * (w : ℂ) + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ)) := by
    rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  induction ξ using OnePoint.rec with
  | infty =>
    rw [boundaryPointToSphere_infty] at hz
    have hcob : Tendsto (fun n ↦ (z n : ℂ)) atTop (cobounded ℂ) :=
      tendsto_cobounded_of_tendsto_onePoint_infty hz
    have hnorm : Tendsto (fun n ↦ ‖(z n : ℂ)‖) atTop atTop :=
      tendsto_norm_atTop_iff_cobounded.mpr hcob
    rcases eq_or_ne (A 1 0) 0 with hc0 | hcne
    · have hfix : (A : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ :=
        (mk_smul_infty_eq_infty_iff A).mpr hc0
      rw [hfix, boundaryPointToSphere_infty]
      have hd0 : A 1 1 ≠ 0 := by
        intro hd0
        rw [hc0, hd0] at hdet
        simp at hdet
      have ha0 : A 0 0 ≠ 0 := by
        intro ha0
        rw [ha0, hc0] at hdet
        simp at hdet
      apply TauCeti.tendsto_coe_infty_of_tendsto_cobounded
      rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
      intro R
      have hratio : 0 < ‖(A 0 0 : ℂ)‖ / ‖(A 1 1 : ℂ)‖ := by
        positivity [norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr ha0),
          norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hd0)]
      let B := (R + 1 + ‖(A 0 1 : ℂ)‖ / ‖(A 1 1 : ℂ)‖) / (‖(A 0 0 : ℂ)‖ / ‖(A 1 1 : ℂ)‖)
      filter_upwards [tendsto_atTop.mp hnorm B] with n hn
      rw [hformula, hc0]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, norm_div]
      have hdnorm : 0 < ‖(A 1 1 : ℂ)‖ :=
        norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hd0)
      rw [le_div_iff₀ hdnorm]
      have hB : R + 1 + ‖(A 0 1 : ℂ)‖ / ‖(A 1 1 : ℂ)‖ ≤
          (‖(A 0 0 : ℂ)‖ / ‖(A 1 1 : ℂ)‖) * ‖(z n : ℂ)‖ := by
        have := (div_le_iff₀' hratio).mp hn
        linarith
      have hB' : (R + 1) * ‖(A 1 1 : ℂ)‖ + ‖(A 0 1 : ℂ)‖ ≤ ‖(A 0 0 : ℂ)‖ * ‖(z n : ℂ)‖ := by
        have := (mul_le_mul_iff_left₀ hdnorm).mpr hB
        have h1 : (‖(A 0 1 : ℂ)‖ / ‖(A 1 1 : ℂ)‖) * ‖(A 1 1 : ℂ)‖ = ‖(A 0 1 : ℂ)‖ :=
          div_mul_cancel₀ _ hdnorm.ne'
        have h2 : (‖(A 0 0 : ℂ)‖ / ‖(A 1 1 : ℂ)‖) * ‖(z n : ℂ)‖ * ‖(A 1 1 : ℂ)‖ =
            ‖(A 0 0 : ℂ)‖ * ‖(z n : ℂ)‖ := by
          rw [mul_right_comm, div_mul_cancel₀ _ hdnorm.ne']
        linarith
      have htri := norm_sub_le ((A 0 0 : ℂ) * (z n : ℂ) + (A 0 1 : ℂ)) (A 0 1 : ℂ)
      rw [add_sub_cancel_right, norm_mul] at htri
      nlinarith
    · let y : ℝ := A 0 0 / A 1 0
      have hfix : (A : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = (y : OnePoint ℝ) :=
        (mk_smul_infty_eq_coe_iff).mpr ⟨hcne, (div_mul_cancel₀ _ hcne).symm⟩
      rw [hfix, boundaryPointToSphere_coe]
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcC : (A 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
      have hcnorm : 0 < ‖(A 1 0 : ℂ)‖ := norm_pos_iff.mpr hcC
      have hsub (n : ℕ) :
          ((((A : PSL(2, ℝ)) • z n : ℍ) : ℂ)) - (y : ℂ) =
            ((A 0 1 : ℂ) - (y : ℂ) * (A 1 1 : ℂ)) /
              ((A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ)) := by
        rw [hformula]
        have hden : (A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ) ≠ 0 := by
          have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) (z n)
          simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using this
        have ha : (A 0 0 : ℂ) = (y : ℂ) * (A 1 0 : ℂ) := by
          dsimp [y]
          push_cast
          exact (div_mul_cancel₀ _ hcC).symm
        rw [div_sub' hden, ha]
        congr 1
        ring
      have hden_norm : Tendsto (fun n ↦ ‖(A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ)‖) atTop atTop := by
        rw [tendsto_atTop]
        intro R
        filter_upwards [tendsto_atTop.mp hnorm ((R + ‖(A 1 1 : ℂ)‖) / ‖(A 1 0 : ℂ)‖)] with n hn
        have htri := norm_sub_le ((A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ)) (A 1 1 : ℂ)
        rw [add_sub_cancel_right, norm_mul] at htri
        have h1 : R + ‖(A 1 1 : ℂ)‖ ≤ ‖(A 1 0 : ℂ)‖ * ‖(z n : ℂ)‖ := by
          have := (div_le_iff₀' hcnorm).mp hn
          linarith
        linarith
      have htend : Tendsto
          (fun n ↦ ‖((A 0 1 : ℂ) - (y : ℂ) * (A 1 1 : ℂ))‖ /
            ‖(A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ)‖) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden_norm
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) htend
      rw [hsub n, norm_div]
  | coe x =>
    simp only [boundaryPointToSphere_coe, upperHalfPlaneToSphere_apply] at hz
    have hzc : Tendsto (fun n ↦ (z n : ℂ)) atTop (𝓝 (x : ℂ)) :=
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff.mpr hz
    rcases eq_or_ne (A 1 0 * x + A 1 1) 0 with hden0 | hdenne
    · have hfix : (A : PSL(2, ℝ)) • (x : OnePoint ℝ) = ∞ := by
        rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]
        simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using hden0
      rw [hfix, boundaryPointToSphere_infty]
      have hcne : A 1 0 ≠ 0 := by
        intro hc0
        rw [hc0, zero_mul, zero_add] at hden0
        rw [hc0, hden0] at hdet
        simp at hdet
      have hnum_ne : A 0 0 * x + A 0 1 ≠ 0 := by
        intro hnum0
        have hcomb : (A 0 0 * x + A 0 1) * A 1 0 - (A 1 0 * x + A 1 1) * A 0 0 = -1 := by
          linear_combination -hdet
        rw [hnum0, hden0] at hcomb
        simp at hcomb
      apply TauCeti.tendsto_coe_infty_of_tendsto_cobounded
      rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
      intro R
      let c₀ : ℝ := ‖(A 0 0 : ℂ) * (x : ℂ) + (A 0 1 : ℂ)‖
      have hc₀ : 0 < c₀ := by
        dsimp [c₀]
        rw [norm_pos_iff]
        exact_mod_cast hnum_ne
      let B : ℝ := max R 1
      have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      let ε : ℝ := c₀ / (2 * B)
      have hε : 0 < ε := by positivity
      have hnum_lim : Tendsto (fun n ↦ ‖(A 0 0 : ℂ) * (z n : ℂ) + (A 0 1 : ℂ)‖) atTop (𝓝 c₀) :=
        ((continuous_const.mul continuous_id).add continuous_const).norm.continuousAt.tendsto.comp
          hzc
      have hden_lim : Tendsto (fun n ↦ ‖(A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ)‖) atTop (𝓝 0) := by
        have h0 : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) = 0 := by exact_mod_cast hden0
        rw [← (norm_zero : ‖(0 : ℂ)‖ = 0), ← h0]
        exact ((continuous_const.mul continuous_id).add
          continuous_const).norm.continuousAt.tendsto.comp hzc
      have hden_pos : ∀ n, 0 < ‖(A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ)‖ := by
        intro n
        rw [norm_pos_iff]
        have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) (z n)
        simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using this
      filter_upwards [hnum_lim.eventually (Ioi_mem_nhds (half_lt_self hc₀)),
        hden_lim.eventually (Iio_mem_nhds hε)] with n hn_num hn_den
      rw [hformula, norm_div]
      refine le_trans (le_max_left R 1) ?_
      rw [le_div_iff₀ (hden_pos n)]
      have h1 : B * ‖(A 1 0 : ℂ) * (z n : ℂ) + (A 1 1 : ℂ)‖ ≤ B * ε :=
        mul_le_mul_of_nonneg_left hn_den.le hB.le
      have h2 : B * ε = c₀ / 2 := by
        dsimp [ε]
        field_simp
      linarith [hn_num.le]
    · let y : ℝ := (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)
      have hfix : (A : PSL(2, ℝ)) • (x : OnePoint ℝ) = (y : OnePoint ℝ) := by
        rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
        simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hdenne, y]
      rw [hfix, boundaryPointToSphere_coe]
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      have hdenC : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast hdenne
      have hcont : ContinuousAt
          (fun w : ℂ ↦ ((A 0 0 : ℂ) * w + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * w + (A 1 1 : ℂ)))
          (x : ℂ) :=
        ContinuousAt.div
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt hdenC
      have heval :
          ((A 0 0 : ℂ) * (x : ℂ) + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ)) =
            (y : ℂ) := by
        dsimp [y]
        push_cast
        rfl
      rw [← heval]
      exact (hcont.tendsto.comp hzc).congr fun n ↦ (hformula (z n)).symm

private theorem smul_mem_limitSet_of_mem {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    {ξ : OnePoint ℝ} (hξ : ξ ∈ limitSet Γ) : g • ξ ∈ limitSet Γ := by
  rw [mem_limitSet_iff, mem_closure_iff_seq_limit] at hξ ⊢
  obtain ⟨u, hu_mem, hu_tendsto⟩ := hξ
  choose γ hγ using hu_mem
  refine ⟨fun n ↦ upperHalfPlaneToSphere (g • ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)),
    fun n ↦ ?_, ?_⟩
  · refine ⟨⟨g, hg⟩ * γ n, ?_⟩
    simp [mul_smul]
  · exact tendsto_upperHalfPlaneToSphere_smul g
      (hu_tendsto.congr fun n ↦ (hγ n).symm)

/-- The limit set `Λ(Γ)` is `Γ`-invariant. -/
theorem smul_mem_limitSet_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    (ξ : OnePoint ℝ) : g • ξ ∈ limitSet Γ ↔ ξ ∈ limitSet Γ := by
  refine ⟨fun h ↦ ?_, smul_mem_limitSet_of_mem hg⟩
  have h1 := smul_mem_limitSet_of_mem (Γ.inv_mem hg) h
  rwa [inv_smul_smul] at h1

private theorem isClosed_orbit_upperHalfPlane (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    IsClosed (Set.range fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hp
  choose γ hγ using hu
  have hK : IsCompact ({p} ∪ Set.range u) := by
    rw [← Set.insert_eq]
    exact hp.isCompact_insert_range
  let S : Set Γ := {g : Γ | ((fun x : ℍ ↦ g • x) '' ({UpperHalfPlane.I} : Set ℍ) ∩
    ({p} ∪ Set.range u)).Nonempty}
  have hfin : S.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton hK
  have hmem (n : ℕ) : γ n ∈ S := by
    refine ⟨u n, ⟨UpperHalfPlane.I, rfl, ?_⟩, Or.inr ⟨n, rfl⟩⟩
    simpa [Subgroup.smul_def] using hγ n
  have hfin_type : Finite S := hfin.to_subtype
  obtain ⟨⟨g₀, _⟩, hfreq⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨γ n, hmem n⟩ : S))
  have hfreq' : Set.Infinite {n : ℕ | γ n = g₀} :=
    (Set.infinite_coe_iff.mp hfreq).mono fun n hn ↦ congrArg Subtype.val hn
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hfreq'.nonempty)
    fun _ prev ↦ Classical.choose (hfreq'.exists_gt prev)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hfreq'.exists_gt (φ k))).2
  have hφ_eq (k : ℕ) : γ (φ k) = g₀ := by
    cases k with
    | zero => exact Classical.choose_spec hfreq'.nonempty
    | succ k => exact (Classical.choose_spec (hfreq'.exists_gt (φ k))).1
  have hlim1 : Tendsto (u ∘ φ) atTop (𝓝 p) := hp.comp hφ_mono.tendsto_atTop
  have hlim2 : Tendsto (u ∘ φ) atTop (𝓝 ((g₀ : PSL(2, ℝ)) • UpperHalfPlane.I)) :=
    tendsto_const_nhds.congr fun k ↦ by
      simp only [Function.comp_apply, ← hγ (φ k), hφ_eq k]
  exact ⟨g₀, tendsto_nhds_unique hlim2 hlim1⟩

/-- For a discrete subgroup `Γ ≤ PSL(2, ℝ)`, the embedded limit set
`boundaryPointToSphere '' limitSet Γ` equals `closure (orbitPointSet Γ) \ orbitPointSet Γ`. -/
theorem boundaryPointToSphere_image_limitSet_eq (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    boundaryPointToSphere '' limitSet Γ = closure (orbitPointSet Γ) \ orbitPointSet Γ := by
  ext w
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨hξ, boundaryPointToSphere_notMem_orbitPointSet Γ ξ⟩
  · rintro ⟨hw_cl, hw_not⟩
    have hsub : orbitPointSet Γ ⊆ ((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet := by
      rintro _ ⟨γ, rfl⟩
      exact ⟨(((γ : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ),
        ((γ : PSL(2, ℝ)) • UpperHalfPlane.I).im_pos, rfl⟩
    have hw_half : w ∈ insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 0 ≤ z.im}) := by
      rw [← TauCeti.closure_coe_image_upperHalfPlaneSet]
      exact closure_mono hsub hw_cl
    induction w using OnePoint.rec with
    | infty =>
      exact ⟨∞, hw_cl, rfl⟩
    | coe z =>
      rcases hw_half with hinf | ⟨z', hz'_im, hz'_eq⟩
      · exact absurd hinf (OnePoint.coe_ne_infty z)
      · obtain rfl := OnePoint.coe_injective hz'_eq
        have hnot_pos : ¬(0 < z'.im) := by
          intro hz_pos
          let p : ℍ := ⟨z', hz_pos⟩
          have hp_mem : p ∈ closure (Set.range fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I) := by
            rw [mem_closure_iff_seq_limit] at hw_cl ⊢
            obtain ⟨u, hu_mem, hu_lim⟩ := hw_cl
            choose γ hγ using hu_mem
            refine ⟨fun n ↦ (γ n : PSL(2, ℝ)) • UpperHalfPlane.I,
              fun n ↦ ⟨γ n, rfl⟩, ?_⟩
            have hemb : Topology.IsEmbedding upperHalfPlaneToSphere :=
              OnePoint.isOpenEmbedding_coe.isEmbedding.comp UpperHalfPlane.isEmbedding_coe
            rw [hemb.tendsto_nhds_iff]
            exact hu_lim.congr fun n ↦ (hγ n).symm
          rw [(isClosed_orbit_upperHalfPlane Γ).closure_eq] at hp_mem
          obtain ⟨γ, hγ⟩ := hp_mem
          exact hw_not ⟨γ, congrArg upperHalfPlaneToSphere hγ⟩
        have hzim0 : z'.im = 0 := le_antisymm (not_lt.mp hnot_pos) hz'_im
        have hzre : ((z'.re : ℝ) : ℂ) = z' := Complex.ext rfl (by simp [hzim0])
        refine ⟨(z'.re : OnePoint ℝ), ?_, ?_⟩
        · rw [mem_limitSet_iff, boundaryPointToSphere_coe, hzre]
          exact hw_cl
        · rw [boundaryPointToSphere_coe, hzre]

/-! ### Open Horoballs and the Four Classes of Limit Points -/

/-- The open horoball `{z : ℍ | R < z.im}` based at `∞` of height `R`. -/
@[expose] def horoballAtInfty (R : ℝ) : Set ℍ :=
  {z : ℍ | R < z.im}

/-- Unfolding lemma for `horoballAtInfty`. -/
theorem horoballAtInfty_def (R : ℝ) :
    horoballAtInfty R = {z : ℍ | R < z.im} :=
  rfl

/-- Membership characterization for `horoballAtInfty`. -/
@[simp]
theorem mem_horoballAtInfty_iff {R : ℝ} {z : ℍ} :
    z ∈ horoballAtInfty R ↔ R < z.im :=
  Iff.rfl

/-- A subset `O ⊆ ℍ` is an open horoball based at `ξ ∈ OnePoint ℝ` if it is the image of
`horoballAtInfty R` (for some `R > 0`) under an element `g ∈ PSL(2, ℝ)` mapping `∞` to `ξ`. -/
def IsOpenHoroballAt (ξ : OnePoint ℝ) (O : Set ℍ) : Prop :=
  ∃ g : PSL(2, ℝ), g • (∞ : OnePoint ℝ) = ξ ∧ ∃ R : ℝ, 0 < R ∧ O = g • horoballAtInfty R

/-- Unfolding lemma for `IsOpenHoroballAt`. -/
theorem isOpenHoroballAt_def (ξ : OnePoint ℝ) (O : Set ℍ) :
    IsOpenHoroballAt ξ O ↔
      ∃ g : PSL(2, ℝ), g • (∞ : OnePoint ℝ) = ξ ∧ ∃ R : ℝ, 0 < R ∧ O = g • horoballAtInfty R :=
  Iff.rfl

/-- Open horoballs based at `∞` are precisely the sets `horoballAtInfty R` with `R > 0`. -/
@[simp]
theorem isOpenHoroballAt_infty_iff {O : Set ℍ} :
    IsOpenHoroballAt ∞ O ↔ ∃ R : ℝ, 0 < R ∧ O = horoballAtInfty R := by
  refine ⟨?_, fun ⟨R, hR, hO⟩ ↦ ⟨1, one_smul _ _, R, hR, by simpa using hO⟩⟩
  rintro ⟨g, hg, R, hR, rfl⟩
  obtain ⟨μ, hμ, c, hc⟩ := exists_coe_smul_eq_mul_add_of_smul_infty hg
  refine ⟨μ * R, mul_pos hμ hR, ?_⟩
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_horoballAtInfty_iff, mem_horoballAtInfty_iff]
  have hw_im : w.im = μ * (g⁻¹ • w).im := by
    have h1 := congrArg Complex.im (hc (g⁻¹ • w))
    rw [smul_inv_smul] at h1
    simpa using h1
  rw [hw_im]
  exact (mul_lt_mul_iff_right₀ hμ).symm

/-- Translating both the base point and the horoball by `h : PSL(2, ℝ)` preserves
`IsOpenHoroballAt`. -/
@[simp]
theorem isOpenHoroballAt_smul_iff (h : PSL(2, ℝ)) (ξ : OnePoint ℝ) (O : Set ℍ) :
    IsOpenHoroballAt (h • ξ) (h • O) ↔ IsOpenHoroballAt ξ O := by
  refine ⟨fun ⟨g, hg, R, hR, hO⟩ ↦ ?_, fun ⟨g, hg, R, hR, hO⟩ ↦ ?_⟩
  · refine ⟨h⁻¹ * g, ?_, R, hR, ?_⟩
    · rw [mul_smul, hg, inv_smul_smul]
    · rw [mul_smul, ← hO, inv_smul_smul]
  · refine ⟨h * g, ?_, R, hR, ?_⟩
    · rw [mul_smul, hg]
    · rw [mul_smul, hO]

/-- The set `Λ_h(Γ)` of horocyclic limit points: limit points `ξ ∈ Λ(Γ)` such that every open
horoball based at `ξ` meets the orbit `Γ • I` in infinitely many points. -/
@[expose] def horocyclicLimitSet (Γ : Subgroup PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  {ξ ∈ limitSet Γ | ∀ O : Set ℍ, IsOpenHoroballAt ξ O →
    (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Infinite}

/-- Unfolding lemma for `horocyclicLimitSet`. -/
theorem horocyclicLimitSet_def (Γ : Subgroup PSL(2, ℝ)) :
    horocyclicLimitSet Γ = {ξ ∈ limitSet Γ | ∀ O : Set ℍ, IsOpenHoroballAt ξ O →
      (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Infinite} :=
  rfl

/-- Membership characterization for `horocyclicLimitSet`. -/
@[simp]
theorem mem_horocyclicLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    ξ ∈ horocyclicLimitSet Γ ↔
      ξ ∈ limitSet Γ ∧ ∀ O : Set ℍ, IsOpenHoroballAt ξ O →
        (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Infinite :=
  Iff.rfl

/-- Every horocyclic limit point belongs to the limit set. -/
theorem horocyclicLimitSet_subset_limitSet (Γ : Subgroup PSL(2, ℝ)) :
    horocyclicLimitSet Γ ⊆ limitSet Γ :=
  fun _ h ↦ h.1

/-- The set `Λ_d(Γ)` of discrete limit points: limit points `ξ ∈ Λ(Γ)` such that every open
horoball based at `ξ` meets the orbit `Γ • I` in finitely many points. -/
@[expose] def discreteLimitSet (Γ : Subgroup PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  {ξ ∈ limitSet Γ | ∀ O : Set ℍ, IsOpenHoroballAt ξ O →
    (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite}

/-- Unfolding lemma for `discreteLimitSet`. -/
theorem discreteLimitSet_def (Γ : Subgroup PSL(2, ℝ)) :
    discreteLimitSet Γ = {ξ ∈ limitSet Γ | ∀ O : Set ℍ, IsOpenHoroballAt ξ O →
      (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite} :=
  rfl

/-- Membership characterization for `discreteLimitSet`. -/
@[simp]
theorem mem_discreteLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    ξ ∈ discreteLimitSet Γ ↔
      ξ ∈ limitSet Γ ∧ ∀ O : Set ℍ, IsOpenHoroballAt ξ O →
        (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite :=
  Iff.rfl

/-- Every discrete limit point belongs to the limit set. -/
theorem discreteLimitSet_subset_limitSet (Γ : Subgroup PSL(2, ℝ)) :
    discreteLimitSet Γ ⊆ limitSet Γ :=
  fun _ h ↦ h.1

/-- The set `Λ_p(Γ)` of parabolic limit points: limit points `ξ ∈ Λ(Γ)` fixed by some parabolic
element of `Γ`. -/
@[expose] def parabolicLimitSet (Γ : Subgroup PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  {ξ ∈ limitSet Γ | ∃ γ : Γ, IsParabolic (γ : PSL(2, ℝ)) ∧ (γ : PSL(2, ℝ)) • ξ = ξ}

/-- Unfolding lemma for `parabolicLimitSet`. -/
theorem parabolicLimitSet_def (Γ : Subgroup PSL(2, ℝ)) :
    parabolicLimitSet Γ =
      {ξ ∈ limitSet Γ | ∃ γ : Γ, IsParabolic (γ : PSL(2, ℝ)) ∧ (γ : PSL(2, ℝ)) • ξ = ξ} :=
  rfl

/-- Membership characterization for `parabolicLimitSet`. -/
@[simp]
theorem mem_parabolicLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    ξ ∈ parabolicLimitSet Γ ↔
      ξ ∈ limitSet Γ ∧ ∃ γ : Γ, IsParabolic (γ : PSL(2, ℝ)) ∧ (γ : PSL(2, ℝ)) • ξ = ξ :=
  Iff.rfl

/-- Every parabolic limit point belongs to the limit set. -/
theorem parabolicLimitSet_subset_limitSet (Γ : Subgroup PSL(2, ℝ)) :
    parabolicLimitSet Γ ⊆ limitSet Γ :=
  fun _ h ↦ h.1

/-- The set `Λ_irr(Γ)` of irregular limit points: limit points in `Λ(Γ)` that are neither
horocyclic, nor discrete, nor parabolic. -/
@[expose] def irregularLimitSet (Γ : Subgroup PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  limitSet Γ \ (horocyclicLimitSet Γ ∪ discreteLimitSet Γ ∪ parabolicLimitSet Γ)

/-- Unfolding lemma for `irregularLimitSet`. -/
theorem irregularLimitSet_def (Γ : Subgroup PSL(2, ℝ)) :
    irregularLimitSet Γ =
      limitSet Γ \ (horocyclicLimitSet Γ ∪ discreteLimitSet Γ ∪ parabolicLimitSet Γ) :=
  rfl

/-- Membership characterization for `irregularLimitSet`. -/
@[simp]
theorem mem_irregularLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    ξ ∈ irregularLimitSet Γ ↔
      ξ ∈ limitSet Γ ∧
        ξ ∉ horocyclicLimitSet Γ ∧ ξ ∉ discreteLimitSet Γ ∧ ξ ∉ parabolicLimitSet Γ := by
  simp [irregularLimitSet, not_or, and_assoc]

/-- Every irregular limit point belongs to the limit set. -/
theorem irregularLimitSet_subset_limitSet (Γ : Subgroup PSL(2, ℝ)) :
    irregularLimitSet Γ ⊆ limitSet Γ :=
  Set.sdiff_subset

/-! ### `Γ`-Invariance and Partition of the Limit Set -/

private theorem smul_range_orbit_eq {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ) :
    g • Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I) =
      Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I) := by
  ext z
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_range]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨⟨g, hg⟩ * γ, ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨⟨g, hg⟩⁻¹ * γ, ?_⟩⟩
  · simp [mul_smul, hγ]
  · simp [mul_smul, hγ]

private theorem smul_inter_orbit_infinite_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    (O : Set ℍ) :
    ((g • O) ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Infinite ↔
      (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Infinite := by
  have heq : (g • O) ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I) =
      g • (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)) := by
    conv_lhs => rw [← smul_range_orbit_eq hg]
    exact (Set.smul_set_inter).symm
  rw [heq]
  exact Set.infinite_image_iff (MulAction.injective g).injOn

private theorem smul_inter_orbit_finite_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    (O : Set ℍ) :
    ((g • O) ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite ↔
      (O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite := by
  rw [← Set.not_infinite, ← Set.not_infinite, smul_inter_orbit_infinite_iff hg O]

private theorem smul_mem_horocyclicLimitSet_of_mem {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hg : g ∈ Γ) {ξ : OnePoint ℝ} (hξ : ξ ∈ horocyclicLimitSet Γ) :
    g • ξ ∈ horocyclicLimitSet Γ := by
  refine ⟨(smul_mem_limitSet_iff hg ξ).mpr hξ.1, fun O hO ↦ ?_⟩
  have hO' : IsOpenHoroballAt ξ (g⁻¹ • O) := by
    simpa [inv_smul_smul] using (isOpenHoroballAt_smul_iff g⁻¹ (g • ξ) O).mpr hO
  have hinf := hξ.2 (g⁻¹ • O) hO'
  rwa [← smul_inter_orbit_infinite_iff hg (g⁻¹ • O), smul_inv_smul] at hinf

/-- The horocyclic limit set `Λ_h(Γ)` is `Γ`-invariant. -/
theorem smul_mem_horocyclicLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    (ξ : OnePoint ℝ) : g • ξ ∈ horocyclicLimitSet Γ ↔ ξ ∈ horocyclicLimitSet Γ := by
  refine ⟨fun h ↦ ?_, smul_mem_horocyclicLimitSet_of_mem hg⟩
  have h1 := smul_mem_horocyclicLimitSet_of_mem (Γ.inv_mem hg) h
  rwa [inv_smul_smul] at h1

private theorem smul_mem_discreteLimitSet_of_mem {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hg : g ∈ Γ) {ξ : OnePoint ℝ} (hξ : ξ ∈ discreteLimitSet Γ) :
    g • ξ ∈ discreteLimitSet Γ := by
  refine ⟨(smul_mem_limitSet_iff hg ξ).mpr hξ.1, fun O hO ↦ ?_⟩
  have hO' : IsOpenHoroballAt ξ (g⁻¹ • O) := by
    simpa [inv_smul_smul] using (isOpenHoroballAt_smul_iff g⁻¹ (g • ξ) O).mpr hO
  have hfin := hξ.2 (g⁻¹ • O) hO'
  rwa [← smul_inter_orbit_finite_iff hg (g⁻¹ • O), smul_inv_smul] at hfin

/-- The discrete limit set `Λ_d(Γ)` is `Γ`-invariant. -/
theorem smul_mem_discreteLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    (ξ : OnePoint ℝ) : g • ξ ∈ discreteLimitSet Γ ↔ ξ ∈ discreteLimitSet Γ := by
  refine ⟨fun h ↦ ?_, smul_mem_discreteLimitSet_of_mem hg⟩
  have h1 := smul_mem_discreteLimitSet_of_mem (Γ.inv_mem hg) h
  rwa [inv_smul_smul] at h1

private theorem smul_mem_parabolicLimitSet_of_mem {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hg : g ∈ Γ) {ξ : OnePoint ℝ} (hξ : ξ ∈ parabolicLimitSet Γ) :
    g • ξ ∈ parabolicLimitSet Γ := by
  obtain ⟨hlim, γ, hpar, hfix⟩ := hξ
  refine ⟨(smul_mem_limitSet_iff hg ξ).mpr hlim, ⟨g, hg⟩ * γ * ⟨g, hg⟩⁻¹, ?_, ?_⟩
  · exact (isParabolic_conj_iff g (γ : PSL(2, ℝ))).mpr hpar
  · simp [mul_smul, hfix]

/-- The parabolic limit set `Λ_p(Γ)` is `Γ`-invariant. -/
theorem smul_mem_parabolicLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    (ξ : OnePoint ℝ) : g • ξ ∈ parabolicLimitSet Γ ↔ ξ ∈ parabolicLimitSet Γ := by
  refine ⟨fun h ↦ ?_, smul_mem_parabolicLimitSet_of_mem hg⟩
  have h1 := smul_mem_parabolicLimitSet_of_mem (Γ.inv_mem hg) h
  rwa [inv_smul_smul] at h1

/-- The irregular limit set `Λ_irr(Γ)` is `Γ`-invariant. -/
theorem smul_mem_irregularLimitSet_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ)
    (ξ : OnePoint ℝ) : g • ξ ∈ irregularLimitSet Γ ↔ ξ ∈ irregularLimitSet Γ := by
  simp [mem_irregularLimitSet_iff, smul_mem_limitSet_iff hg,
    smul_mem_horocyclicLimitSet_iff hg, smul_mem_discreteLimitSet_iff hg,
    smul_mem_parabolicLimitSet_iff hg]

/-- `Λ_h(Γ)` and `Λ_d(Γ)` are disjoint. -/
theorem disjoint_horocyclicLimitSet_discreteLimitSet (Γ : Subgroup PSL(2, ℝ)) :
    Disjoint (horocyclicLimitSet Γ) (discreteLimitSet Γ) := by
  rw [Set.disjoint_left]
  intro ξ hh hd
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  have hO : IsOpenHoroballAt ξ (g • horoballAtInfty 1) :=
    ⟨g, hg, 1, one_pos, rfl⟩
  exact Set.not_infinite.mpr (hd.2 _ hO) (hh.2 _ hO)

private theorem im_smul_eq_of_mem_discrete_of_smul_infty {Γ' : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ'] {w : ℝ} (hw : w ≠ 0) (hT : upperRightHom w ∈ Γ')
    {h : PSL(2, ℝ)} (hh : h ∈ Γ') (hinf : h • (∞ : OnePoint ℝ) = ∞) (z : ℍ) :
    (h • z).im = z.im := by
  obtain ⟨μ, hμ, c, hc⟩ := exists_coe_smul_eq_mul_add_of_smul_infty hinf
  have hconj (k : PSL(2, ℝ)) {μ₀ c₀ : ℝ}
      (hk : ∀ τ : ℍ, ((k • τ : ℍ) : ℂ) = μ₀ * τ + c₀) (n : ℕ) :
      k ^ n * upperRightHom w * k⁻¹ ^ n = upperRightHom (μ₀ ^ n * w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : k * upperRightHom (μ₀ ^ n * w) * k⁻¹ = upperRightHom (μ₀ ^ (n + 1) * w) := by
        apply @eq_of_smul_eq_smul PSL(2, ℝ) ℍ _ _
        intro τ
        apply UpperHalfPlane.coe_injective
        rw [mul_smul, mul_smul, hk, upperRightHom_smul, UpperHalfPlane.coe_vadd,
          upperRightHom_smul, UpperHalfPlane.coe_vadd]
        have hk_inv : ((k • (k⁻¹ • τ) : ℍ) : ℂ) = ((τ : ℂ)) := by rw [smul_inv_smul]
        rw [hk] at hk_inv
        push_cast
        linear_combination hk_inv
      calc k ^ (n + 1) * upperRightHom w * k⁻¹ ^ (n + 1)
          = k * (k ^ n * upperRightHom w * k⁻¹ ^ n) * k⁻¹ := by
            rw [pow_succ', pow_succ]
            group
        _ = k * upperRightHom (μ₀ ^ n * w) * k⁻¹ := by rw [ih]
        _ = upperRightHom (μ₀ ^ (n + 1) * w) := hstep
  have hno_contract (k : PSL(2, ℝ)) (hkΓ : k ∈ Γ') {μ₀ c₀ : ℝ} (hμ₀_pos : 0 < μ₀)
      (hμ₀_lt : μ₀ < 1) (hk : ∀ τ : ℍ, ((k • τ : ℍ) : ℂ) = μ₀ * τ + c₀) : False := by
    have hmem (n : ℕ) : upperRightHom (μ₀ ^ n * w) ∈ Γ' := by
      rw [← hconj k hk n]
      exact Γ'.mul_mem (Γ'.mul_mem (Γ'.pow_mem hkΓ n) hT) (Γ'.pow_mem (Γ'.inv_mem hkΓ) n)
    have htend : Tendsto (fun n : ℕ ↦ (⟨upperRightHom (μ₀ ^ n * w), hmem n⟩ : Γ')) atTop
        (𝓝 (1 : Γ')) := by
      rw [tendsto_subtype_rng]
      have h0 : Tendsto (fun n : ℕ ↦ μ₀ ^ n * w) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ₀_pos.le hμ₀_lt).mul_const w
      have hmat : Tendsto
          (fun n : ℕ ↦ Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (μ₀ ^ n * w))
          atTop (𝓝 (1 : SL(2, ℝ))) := by
        refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
        fin_cases i <;> fin_cases j
        · simp [Matrix.SpecialLinearGroup.transvection_coe]
        · simpa [Matrix.SpecialLinearGroup.transvection_coe] using h0
        · simp [Matrix.SpecialLinearGroup.transvection_coe]
        · simp [Matrix.SpecialLinearGroup.transvection_coe]
      have hquot : Tendsto
          (fun n : ℕ ↦ ((Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2))
            (μ₀ ^ n * w) : SL(2, ℝ)) : PSL(2, ℝ)))
          atTop (𝓝 ((1 : SL(2, ℝ)) : PSL(2, ℝ))) :=
        continuous_quotient_mk'.continuousAt.tendsto.comp hmat
      simpa [upperRightHom_apply] using hquot
    obtain ⟨n, hn⟩ := (htend.eventually ((isOpen_discrete ({1} : Set Γ')).mem_nhds rfl)).exists
    have h1 : upperRightHom (μ₀ ^ n * w) = 1 := congrArg Subtype.val hn
    have hI := congrArg (fun g : PSL(2, ℝ) ↦ ((g • UpperHalfPlane.I : ℍ) : ℂ)) h1
    simp only [upperRightHom_smul, UpperHalfPlane.coe_vadd, one_smul] at hI
    have hzero : ((μ₀ ^ n * w : ℝ) : ℂ) = 0 := by simpa using hI
    have hzero' : μ₀ ^ n * w = 0 := Complex.ofReal_eq_zero.mp hzero
    rcases mul_eq_zero.mp hzero' with hpow | hw0
    · exact (pow_pos hμ₀_pos n).ne' hpow
    · exact hw hw0
  have hμ1 : μ = 1 := by
    rcases lt_trichotomy μ 1 with hlt | rfl | hgt
    · exact absurd (hno_contract h hh hμ hlt hc) id
    · rfl
    · have hinv : ∀ τ : ℍ, ((h⁻¹ • τ : ℍ) : ℂ) = (μ⁻¹ : ℝ) * τ + ((-(μ⁻¹ * c) : ℝ) : ℂ) := by
        intro τ
        have h1 := hc (h⁻¹ • τ)
        rw [smul_inv_smul] at h1
        have hne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
        push_cast
        rw [eq_add_neg_iff_add_eq]
        apply mul_left_cancel₀ hne
        calc (μ : ℂ) * (((h⁻¹ • τ : ℍ) : ℂ) + (μ : ℂ)⁻¹ * (c : ℂ))
            = (μ : ℂ) * ((h⁻¹ • τ : ℍ) : ℂ) + (c : ℂ) := by
              rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          _ = (τ : ℂ) := h1.symm
          _ = (μ : ℂ) * ((μ : ℂ)⁻¹ * (τ : ℂ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      exact absurd (hno_contract h⁻¹ (Γ'.inv_mem hh) (inv_pos.mpr hμ) (inv_lt_one_of_one_lt₀ hgt)
        hinv) id
  have him := congrArg Complex.im (hc z)
  simpa [hμ1] using him

/-- For a discrete subgroup `Γ ≤ PSL(2, ℝ)`, `Λ_p(Γ)` and `Λ_h(Γ)` are disjoint. -/
theorem disjoint_parabolicLimitSet_horocyclicLimitSet (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] :
    Disjoint (parabolicLimitSet Γ) (horocyclicLimitSet Γ) := by
  rw [Set.disjoint_left]
  intro ξ hp hh
  obtain ⟨-, γ, hpar, hfix⟩ := hp
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  have hξ_pfp : ξ = Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (γ : PSL(2, ℝ)) :=
    hpar.smul_eq_self_iff.mp hfix
  obtain ⟨w, hw, hconj⟩ := hpar.exists_conj_eq_upperRightHom (hσ.trans hξ_pfp)
  let Γ' : Subgroup PSL(2, ℝ) := Γ.map (MulAut.conj σ⁻¹).toMonoidHom
  have hΓ'_disc : DiscreteTopology Γ' := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : Γ' ↦ (⟨σ * (x : PSL(2, ℝ)) * σ⁻¹, by
        obtain ⟨g, hg, hxg⟩ := x.2
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hxg
        rw [← hxg]
        simpa [mul_assoc] using hg⟩ : Γ)) ?_ ?_
    · exact Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
    · intro x y hxy
      ext1
      have h1 : σ * (x : PSL(2, ℝ)) * σ⁻¹ = σ * (y : PSL(2, ℝ)) * σ⁻¹ :=
        congrArg Subtype.val hxy
      simp only [mul_left_inj, mul_right_inj] at h1
      exact h1
  have hT' : upperRightHom w ∈ Γ' :=
    ⟨(γ : PSL(2, ℝ)), γ.2, by simpa [MulAut.conj_apply] using hconj⟩
  let z₀ : ℍ := σ⁻¹ • UpperHalfPlane.I
  let R : ℝ := max (w ^ 2 / z₀.im) z₀.im + 1
  have hR : 0 < R := by
    have : 0 < z₀.im := z₀.im_pos
    linarith [le_max_right (w ^ 2 / z₀.im) z₀.im]
  have hO : IsOpenHoroballAt ξ (σ • horoballAtInfty R) := ⟨σ, hσ, R, hR, rfl⟩
  have hemp :
      (σ • horoballAtInfty R) ∩
        Set.range (fun g : Γ ↦ (g : PSL(2, ℝ)) • UpperHalfPlane.I) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, mem_horoballAtInfty_iff,
      Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hzR g rfl
    let h : PSL(2, ℝ) := σ⁻¹ * (g : PSL(2, ℝ)) * σ
    have hhΓ' : h ∈ Γ' :=
      ⟨(g : PSL(2, ℝ)), g.2, by simp [h]⟩
    have hsmul_eq : σ⁻¹ • ((g : PSL(2, ℝ)) • UpperHalfPlane.I) = h • z₀ := by
      dsimp [h, z₀]
      simp [mul_smul]
    rw [hsmul_eq] at hzR
    have hbound : (h • z₀).im ≤ max (w ^ 2 / z₀.im) z₀.im := by
      by_cases hinf : h • (∞ : OnePoint ℝ) = ∞
      · rw [im_smul_eq_of_mem_discrete_of_smul_infty hw hT' hhΓ' hinf z₀]
        exact le_max_right _ _
      · have hsh := Subgroup.im_smul_mul_im_le_sq_of_upperRightHom_mem hw hT' hhΓ' hinf z₀
        exact le_max_of_le_left ((le_div_iff₀ z₀.im_pos).mpr hsh)
    linarith
  have hfin : ((σ • horoballAtInfty R) ∩
      Set.range (fun g : Γ ↦ (g : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite := by
    rw [hemp]
    exact Set.finite_empty
  exact Set.not_infinite.mpr hfin (hh.2 _ hO)

/-- `Λ_p(Γ)` and `Λ_d(Γ)` are disjoint. -/
theorem disjoint_parabolicLimitSet_discreteLimitSet (Γ : Subgroup PSL(2, ℝ)) :
    Disjoint (parabolicLimitSet Γ) (discreteLimitSet Γ) := by
  rw [Set.disjoint_left]
  intro ξ hp hd
  obtain ⟨-, γ, hpar, hfix⟩ := hp
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  have hξ_pfp : ξ = Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (γ : PSL(2, ℝ)) :=
    hpar.smul_eq_self_iff.mp hfix
  obtain ⟨w, hw, hconj⟩ := hpar.exists_conj_eq_upperRightHom (hg.trans hξ_pfp)
  let z₀ : ℍ := g⁻¹ • UpperHalfPlane.I
  let R : ℝ := z₀.im / 2
  have hR : 0 < R := half_pos z₀.im_pos
  have hO : IsOpenHoroballAt ξ (g • horoballAtInfty R) := ⟨g, hg, R, hR, rfl⟩
  let f : ℤ → ℍ := fun n ↦ ((γ ^ n : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I
  have hf_im (n : ℤ) : ((g⁻¹ • f n : ℍ) : ℂ) = ((n : ℝ) * w : ℝ) + (z₀ : ℂ) := by
    have h1 : g⁻¹ • f n = (g⁻¹ * ((γ : PSL(2, ℝ)) ^ n) * g) • z₀ := by
      dsimp [f, z₀]
      simp [mul_smul]
    have h2 : g⁻¹ * ((γ : PSL(2, ℝ)) ^ n) * g = upperRightHom ((n : ℝ) * w) := by
      calc g⁻¹ * ((γ : PSL(2, ℝ)) ^ n) * g
          = g⁻¹ * ((γ : PSL(2, ℝ)) ^ n) * (g⁻¹)⁻¹ := by rw [inv_inv]
        _ = (g⁻¹ * (γ : PSL(2, ℝ)) * (g⁻¹)⁻¹) ^ n := by rw [conj_zpow]
        _ = (upperRightHom w) ^ n := by rw [inv_inv, hconj]
        _ = upperRightHom ((n : ℝ) * w) := by
            rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]
    rw [h1, h2, upperRightHom_smul, UpperHalfPlane.coe_vadd]
  have hf_mem (n : ℤ) :
      f n ∈ (g • horoballAtInfty R) ∩
        Set.range (fun α : Γ ↦ (α : PSL(2, ℝ)) • UpperHalfPlane.I) := by
    refine ⟨?_, ⟨γ ^ n, rfl⟩⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, mem_horoballAtInfty_iff]
    have him : (g⁻¹ • f n).im = z₀.im := by
      have := congrArg Complex.im (hf_im n)
      simpa using this
    rw [him]
    exact half_lt_self z₀.im_pos
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h1 := congrArg (fun τ : ℍ ↦ ((g⁻¹ • τ : ℍ) : ℂ)) hmn
    rw [hf_im m, hf_im n, add_left_inj, Complex.ofReal_inj, mul_eq_mul_right_iff] at h1
    rcases h1 with h1 | hw0
    · exact Int.cast_injective h1
    · exact absurd hw0 hw
  exact Set.not_infinite.mpr (hd.2 _ hO) (Set.infinite_of_injective_forall_mem hf_inj hf_mem)

/-- `Λ_h(Γ)` and `Λ_irr(Γ)` are disjoint. -/
theorem disjoint_horocyclicLimitSet_irregularLimitSet (Γ : Subgroup PSL(2, ℝ)) :
    Disjoint (horocyclicLimitSet Γ) (irregularLimitSet Γ) := by
  rw [Set.disjoint_left]
  intro ξ hh hirr
  exact hirr.2 (Or.inl (Or.inl hh))

/-- `Λ_d(Γ)` and `Λ_irr(Γ)` are disjoint. -/
theorem disjoint_discreteLimitSet_irregularLimitSet (Γ : Subgroup PSL(2, ℝ)) :
    Disjoint (discreteLimitSet Γ) (irregularLimitSet Γ) := by
  rw [Set.disjoint_left]
  intro ξ hd hirr
  exact hirr.2 (Or.inl (Or.inr hd))

/-- `Λ_p(Γ)` and `Λ_irr(Γ)` are disjoint. -/
theorem disjoint_parabolicLimitSet_irregularLimitSet (Γ : Subgroup PSL(2, ℝ)) :
    Disjoint (parabolicLimitSet Γ) (irregularLimitSet Γ) := by
  rw [Set.disjoint_left]
  intro ξ hp hirr
  exact hirr.2 (Or.inr hp)

/-- The limit set `Λ(Γ)` is the union of `Λ_h(Γ)`, `Λ_d(Γ)`, `Λ_p(Γ)`, and `Λ_irr(Γ)`. -/
theorem limitSet_eq_union (Γ : Subgroup PSL(2, ℝ)) :
    limitSet Γ =
      horocyclicLimitSet Γ ∪ discreteLimitSet Γ ∪ parabolicLimitSet Γ ∪ irregularLimitSet Γ := by
  ext ξ
  refine ⟨fun hlim ↦ ?_, fun hunion ↦ ?_⟩
  · by_cases h1 : ξ ∈ horocyclicLimitSet Γ
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : ξ ∈ discreteLimitSet Γ
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : ξ ∈ parabolicLimitSet Γ
        · exact Or.inl (Or.inr h3)
        · exact Or.inr (mem_irregularLimitSet_iff.mpr ⟨hlim, h1, h2, h3⟩)
  · rcases hunion with ((hh | hd) | hp) | hirr
    · exact horocyclicLimitSet_subset_limitSet Γ hh
    · exact discreteLimitSet_subset_limitSet Γ hd
    · exact parabolicLimitSet_subset_limitSet Γ hp
    · exact irregularLimitSet_subset_limitSet Γ hirr

/-- For a discrete subgroup `Γ ≤ PSL(2, ℝ)`, the sets `Λ_h(Γ)`, `Λ_d(Γ)`, `Λ_p(Γ)`, and
`Λ_irr(Γ)` form a pairwise disjoint partition of `Λ(Γ)`. -/
theorem limitSet_partition (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    limitSet Γ =
        horocyclicLimitSet Γ ∪ discreteLimitSet Γ ∪ parabolicLimitSet Γ ∪ irregularLimitSet Γ ∧
      Disjoint (horocyclicLimitSet Γ) (discreteLimitSet Γ) ∧
      Disjoint (horocyclicLimitSet Γ) (parabolicLimitSet Γ) ∧
      Disjoint (horocyclicLimitSet Γ) (irregularLimitSet Γ) ∧
      Disjoint (discreteLimitSet Γ) (parabolicLimitSet Γ) ∧
      Disjoint (discreteLimitSet Γ) (irregularLimitSet Γ) ∧
      Disjoint (parabolicLimitSet Γ) (irregularLimitSet Γ) :=
  ⟨limitSet_eq_union Γ,
    disjoint_horocyclicLimitSet_discreteLimitSet Γ,
    (disjoint_parabolicLimitSet_horocyclicLimitSet Γ).symm,
    disjoint_horocyclicLimitSet_irregularLimitSet Γ,
    (disjoint_parabolicLimitSet_discreteLimitSet Γ).symm,
    disjoint_discreteLimitSet_irregularLimitSet Γ,
    disjoint_parabolicLimitSet_irregularLimitSet Γ⟩

/-! ### Criteria at Infinity for `Λ_h` and `Λ_d` -/

/-- If `∞ ∈ Λ(Γ)` for a subgroup `Γ ≤ PSL(2, ℝ)`, then `∞ ∉ Λ_h(Γ)` if and only if
there exists `M > 0` such that `Im(γ • I) ≤ M` for all `γ ∈ Γ`. -/
theorem infty_notMem_horocyclicLimitSet_iff (Γ : Subgroup PSL(2, ℝ))
    (hinf : (∞ : OnePoint ℝ) ∈ limitSet Γ) :
    (∞ : OnePoint ℝ) ∉ horocyclicLimitSet Γ ↔
      ∃ M : ℝ, 0 < M ∧ ∀ γ : Γ, ((γ : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤ M := by
  refine ⟨fun hnot ↦ ?_, fun ⟨M, hM, hbound⟩ hmem ↦ ?_⟩
  · rw [mem_horocyclicLimitSet_iff, not_and] at hnot
    have hnot_all := hnot hinf
    push Not at hnot_all
    obtain ⟨O, hO, hfin⟩ := hnot_all
    obtain ⟨R, hR, rfl⟩ := isOpenHoroballAt_infty_iff.mp hO
    have hbdd : BddAbove (UpperHalfPlane.im ''
        (horoballAtInfty R ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I))) :=
      (hfin.image UpperHalfPlane.im).bddAbove
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨max R B, lt_of_lt_of_le hR (le_max_left R B), fun γ ↦ ?_⟩
    by_cases hgt : R < ((γ : PSL(2, ℝ)) • UpperHalfPlane.I).im
    · exact le_trans (hB ⟨_, ⟨hgt, ⟨γ, rfl⟩⟩, rfl⟩) (le_max_right R B)
    · exact le_trans (not_lt.mp hgt) (le_max_left R B)
  · have hO : IsOpenHoroballAt ∞ (horoballAtInfty M) :=
      isOpenHoroballAt_infty_iff.mpr ⟨M, hM, rfl⟩
    have hemp :
        horoballAtInfty M ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, mem_horoballAtInfty_iff, Set.mem_range,
        Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hzM γ rfl
      exact not_lt.mpr (hbound γ) hzM
    have hfin : (horoballAtInfty M ∩
        Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite := by
      rw [hemp]
      exact Set.finite_empty
    exact Set.not_infinite.mpr hfin (hmem.2 _ hO)

/-- If there exists a sequence `γ : ℕ → Γ` whose orbit points `γ n • I` form an infinite set and
have imaginary parts converging to `l > 0`, then `∞ ∉ Λ_d(Γ)` (in particular, this holds when
`∞ ∈ Λ(Γ)`). -/
theorem infty_notMem_discreteLimitSet_of_tendsto {Γ : Subgroup PSL(2, ℝ)}
    {γ : ℕ → Γ} {l : ℝ} (hl : 0 < l)
    (hinf_range : Set.Infinite (Set.range fun n ↦ (γ n : PSL(2, ℝ)) • UpperHalfPlane.I))
    (htend : Tendsto (fun n ↦ ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I).im) atTop (𝓝 l)) :
    (∞ : OnePoint ℝ) ∉ discreteLimitSet Γ := by
  intro hd
  have hO : IsOpenHoroballAt ∞ (horoballAtInfty (l / 2)) :=
    isOpenHoroballAt_infty_iff.mpr ⟨l / 2, half_pos hl, rfl⟩
  have hfin := hd.2 _ hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (half_lt_self hl)))
  let f : ℕ → ℍ := fun n ↦ (γ n : PSL(2, ℝ)) • UpperHalfPlane.I
  have hsub : Set.range f ⊆
      (f '' Set.Iio N) ∪
        (horoballAtInfty (l / 2) ∩
          Set.range (fun g : Γ ↦ (g : PSL(2, ℝ)) • UpperHalfPlane.I)) := by
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr ⟨hN n (not_lt.mp hn), ⟨γ n, rfl⟩⟩
  have hfin_range : (Set.range f).Finite :=
    ((Set.finite_Iio N).image f |>.union hfin).subset hsub
  exact Set.not_infinite.mpr hfin_range hinf_range

/-! ### Geometric Finiteness Characterization -/

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is geometrically finite when every point of its limit set is either
horocyclic or parabolic: `Λ(Γ) = Λ_h(Γ) ∪ Λ_p(Γ)`. -/
def IsGeometricallyFinite (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  limitSet Γ = horocyclicLimitSet Γ ∪ parabolicLimitSet Γ

/-- Unfolding lemma for `IsGeometricallyFinite`. -/
theorem isGeometricallyFinite_def (Γ : Subgroup PSL(2, ℝ)) :
    IsGeometricallyFinite Γ ↔ limitSet Γ = horocyclicLimitSet Γ ∪ parabolicLimitSet Γ :=
  Iff.rfl

/-- Characterization of geometric finiteness in terms of the limit set decomposition. -/
theorem isGeometricallyFinite_iff_limitSet_eq_union (Γ : Subgroup PSL(2, ℝ)) :
    IsGeometricallyFinite Γ ↔ limitSet Γ = horocyclicLimitSet Γ ∪ parabolicLimitSet Γ :=
  Iff.rfl

/-- If the irregular limit set `Λ_irr(Γ)` is nonempty, then `Γ` is not geometrically finite. -/
theorem not_isGeometricallyFinite_of_nonempty_irregularLimitSet {Γ : Subgroup PSL(2, ℝ)}
    (hirr : (irregularLimitSet Γ).Nonempty) : ¬IsGeometricallyFinite Γ := by
  intro hgf
  obtain ⟨ξ, hξ⟩ := hirr
  rw [mem_irregularLimitSet_iff] at hξ
  obtain ⟨hlim, hnh, -, hnp⟩ := hξ
  rw [isGeometricallyFinite_iff_limitSet_eq_union] at hgf
  rw [hgf] at hlim
  rcases hlim with hh | hp
  · exact hnh hh
  · exact hnp hp

end Papers.arxiv_2512_13519
