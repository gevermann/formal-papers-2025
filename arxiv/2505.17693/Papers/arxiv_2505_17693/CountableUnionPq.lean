module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17693.EdwardsJensenBoundary

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Sibony's Localization Lemmas and the Countable Union Theorem for Property ($P_q$)

This module formalizes the second half of Appendix A and Theorem 1.4 (`thm:Countable union of Pq`)
of Gian Maria Dall'Ara, Samuele Mongodi, and John N. Treuer, *The Levi $q$-core and Property
($P_q$)* (`arXiv:2505.17693`), establishing Sibony's vanishing theorem (`Proposition 1.6`) on the
relative interior of the $q$-Jensen boundary, continuous $q$-subharmonicity of the distance to the
complement of the relative interior, neighborhood extension and uniform density (`Lemme 1.8`),
restriction of $q$-Jensen measures (`Corollaire 1.7`), Straube's ball-localization lemma
(`[St10, Lemma 4.12]`), and the countable union theorem (`Theorem 1.4`).

## Main declarations

- `IsStrictlyQSubharmonicOn`, `measure_interior_qJensenBoundary_eq_zero`: $C^2$-strictly
  $q$-subharmonic functions and Sibony's vanishing theorem for $q$-Jensen measures outside the
  relative interior of the $q$-Jensen boundary.
- `isCompactQSubharmonic_infDist`, `exists_isQSubharmonicOn_approx_infDist`,
  `exists_isQSubharmonicOn_eqOn_nhd_of_pos`, `exists_isCompactQSubharmonic_norm_sub_lt_on_diff`,
  `isQJensenMeasure_of_notMem_interior`: continuous $q$-subharmonicity of the distance to the
  complement of the relative interior, uniform approximation by restrictions from `X`, and
  restriction of $q$-Jensen measures.
- `ball_inter_subset_qJensenBoundary_of_closedBall`, `hasPropertyPq_of_countable_iUnion`:
  Straube's ball localization of the $q$-Jensen boundary and the countable union theorem for
  Property ($P_q$).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2505_17693

/-! ### 1. Strictly $q$-Subharmonic Functions -/

section StrictlyQSubharmonic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A `C^2` function `f : V → ℝ` is **$C^2$-strictly $q$-subharmonic** on `U ⊆ V`
(`f ∈ C^2 ∩ SP_q(U)`, `q_core.tex`, equation `(A.2)`) if at every `z ∈ U` and for every
orthonormal `q`-tuple `v : Fin q → V`,
$$0 < \sum_{r=0}^{q-1} \mathrm{Re}\,\mathcal{L}_f(z; v_r, v_r).$$ -/
def IsStrictlyQSubharmonicOn (q : ℕ) (f : V → ℝ) (U : Set V) : Prop :=
  ContDiffOn ℝ 2 f U ∧
    ∀ z ∈ U, ∀ v : Fin q → V, Orthonormal ℂ v →
      0 < ∑ r : Fin q, (TauCeti.leviForm f z (v r) (v r)).re

/-- Definitional unfolding of `IsStrictlyQSubharmonicOn`. -/
theorem isStrictlyQSubharmonicOn_def (q : ℕ) (f : V → ℝ) (U : Set V) :
    IsStrictlyQSubharmonicOn q f U =
      (ContDiffOn ℝ 2 f U ∧
        ∀ z ∈ U, ∀ v : Fin q → V, Orthonormal ℂ v →
          0 < ∑ r : Fin q, (TauCeti.leviForm f z (v r) (v r)).re) :=
  rfl

/-- Logical equivalence unfolding `IsStrictlyQSubharmonicOn`. -/
theorem isStrictlyQSubharmonicOn_iff {q : ℕ} {f : V → ℝ} {U : Set V} :
    IsStrictlyQSubharmonicOn q f U ↔
      ContDiffOn ℝ 2 f U ∧
        ∀ z ∈ U, ∀ v : Fin q → V, Orthonormal ℂ v →
          0 < ∑ r : Fin q, (TauCeti.leviForm f z (v r) (v r)).re :=
  Iff.rfl

end StrictlyQSubharmonic

section StrictlyQSubharmonicProps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Every `C^2`-strictly $q$-subharmonic function on an open set `U` is continuous $q$-subharmonic
on `U`. -/
theorem IsStrictlyQSubharmonicOn.isQSubharmonicOn {q : ℕ} {f : V → ℝ} {U : Set V}
    (hU : IsOpen U) (hf : IsStrictlyQSubharmonicOn q f U) :
    Complex.IsQSubharmonicOn q f U :=
  (Complex.isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hU hf.1).mpr
    fun z hz v hv ↦ (hf.2 z hz v hv).le

end StrictlyQSubharmonicProps

/-! ### 2. Sibony's Proposition 1.6 -/

section SibonyVanishing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
private lemma leviForm_eq_zero_of_eventuallyEq {f g : V → ℝ} {z : V} (h : f =ᶠ[𝓝 z] g) :
    TauCeti.leviForm f z = TauCeti.leviForm g z := by
  have hf1 : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g := h.fderiv
  have hf2 : fderiv ℝ (fderiv ℝ f) z = fderiv ℝ (fderiv ℝ g) z := hf1.fderiv_eq
  rw [TauCeti.leviForm_def, TauCeti.leviForm_def, hf2]

omit [MeasurableSpace V] [BorelSpace V] in
private lemma exists_bound_re_leviForm_of_locally_const {f : V → ℝ} (hf : ContDiff ℝ 2 f)
    {R : ℝ} (hR : 0 < R) (p : V) (c : ℝ) (hconst : ∀ z, R < ‖z - p‖ → f z = c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z v : V), ‖v‖ = 1 →
      |(TauCeti.leviForm f z v v).re| ≤ M := by
  rcases subsingleton_or_nontrivial V with _ | _
  · refine ⟨0, le_rfl, fun _ v hv ↦ False.elim ?_⟩
    rw [Subsingleton.elim v 0, norm_zero] at hv
    exact zero_ne_one hv
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := ContDiff.fderiv_right hf (by norm_num)
  have hcont_f2 : Continuous (fderiv ℝ (fderiv ℝ f)) := ContDiff.continuous_fderiv hf1 one_ne_zero
  have hcont_pair : Continuous (fun q : V × V ↦ |(TauCeti.leviForm f q.1 q.2 q.2).re|) := by
    have heq (q : V × V) : (TauCeti.leviForm f q.1 q.2 q.2).re =
        ((fderiv ℝ (fderiv ℝ f) q.1) q.2 q.2 +
          (fderiv ℝ (fderiv ℝ f) q.1) ((Complex.I : ℂ) • q.2) ((Complex.I : ℂ) • q.2)) / 4 := by
      rw [TauCeti.leviForm_def, LinearMap.BilinForm.re_leviForm_apply]
      rfl
    simp_rw [heq]
    have heval0 : Continuous (fun q : V × V ↦ fderiv ℝ (fderiv ℝ f) q.1) :=
      hcont_f2.comp continuous_fst
    have heval2 : Continuous (fun q : V × V ↦ (fderiv ℝ (fderiv ℝ f) q.1) q.2 q.2) :=
      (heval0.clm_apply continuous_snd).clm_apply continuous_snd
    have hI_snd : Continuous (fun q : V × V ↦ (Complex.I : ℂ) • q.2) :=
      continuous_const.smul continuous_snd
    have hevalI2 : Continuous
        (fun q : V × V ↦
          (fderiv ℝ (fderiv ℝ f) q.1) ((Complex.I : ℂ) • q.2) ((Complex.I : ℂ) • q.2)) :=
      (heval0.clm_apply hI_snd).clm_apply hI_snd
    exact ((heval2.add hevalI2).div_const 4).abs
  have hcomp : IsCompact (Metric.closedBall p (R + 1) ×ˢ Metric.sphere (0 : V) 1) :=
    (isCompact_closedBall p (R + 1)).prod (isCompact_sphere (0 : V) 1)
  have hne : (Metric.closedBall p (R + 1) ×ˢ Metric.sphere (0 : V) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_norm_eq (E := V) zero_le_one
    exact ⟨(p, v), mem_closedBall_self (by positivity), mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨q₀, _, hq₀⟩ := hcomp.exists_isMaxOn hne hcont_pair.continuousOn
  refine ⟨max |(TauCeti.leviForm f q₀.1 q₀.2 q₀.2).re| 0, le_max_right _ _, fun z v hv ↦ ?_⟩
  by_cases hzb : ‖z - p‖ ≤ R + 1
  · have hmem : (z, v) ∈ Metric.closedBall p (R + 1) ×ˢ Metric.sphere (0 : V) 1 :=
      ⟨mem_closedBall.mpr (by simpa [dist_eq_norm] using hzb), mem_sphere_zero_iff_norm.mpr hv⟩
    exact (hq₀ hmem).trans (le_max_left _ _)
  · push Not at hzb
    have hnhds : f =ᶠ[𝓝 z] fun _ ↦ c := by
      have hopen : IsOpen {w : V | R < ‖w - p‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [hopen.mem_nhds (show R < ‖z - p‖ by linarith)] with w hw
      exact hconst w hw
    have hlevi0 : TauCeti.leviForm f z = 0 := by
      rw [leviForm_eq_zero_of_eventuallyEq hnhds]
      simpa using TauCeti.leviForm_re_eq_zero (x := z) (contDiffAt_const (c := (c : ℂ)))
    simp [hlevi0]

/-- **Proposition 1.6 of Sibony** (`q_core.tex`, Lemma A.8): for `1 ≤ q`, compact `X ⊆ V`, and
a point `z₀ ∈ X` not in the relative interior of `qJensenBoundary q X` in `X`, every $q$-Jensen
measure `μ` on `X` centered at `z₀` assigns measure zero to the relative interior of
`qJensenBoundary q X`. -/
theorem measure_interior_qJensenBoundary_eq_zero {q : ℕ} (hq : 1 ≤ q)
    {X : Set V} (hX : IsCompact X)
    {z₀ : V} (hz₀X : z₀ ∈ X)
    (hz₀ : (⟨z₀, hz₀X⟩ : ↥X) ∉
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))
    {μ : Measure V} (hμ : IsQJensenMeasure q X z₀ μ) :
    μ ((Subtype.val : ↥X → V) ''
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)) = 0 := by
  classical
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have : IsProbabilityMeasure μ := hμ.1
  let Irel : Set ↥X := interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)
  have hlocal : ∀ x ∈ Irel, ∃ r > 0, μ (Metric.ball x.1 (r / 8) ∩ X) = 0 := by
    intro x hx
    obtain ⟨r, hr, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
    refine ⟨r, hr, ?_⟩
    have hXr_sub : Metric.closedBall x.1 r ∩ X ⊆ (Subtype.val : ↥X → V) '' Irel := by
      rintro y ⟨hyb, hyX⟩
      refine ⟨⟨y, hyX⟩, ?_, rfl⟩
      have hyb' : dist (⟨y, hyX⟩ : ↥X) x ≤ r := mem_closedBall.mp hyb
      exact hr_sub (mem_closedBall.mpr hyb')
    have hz₀_not_ball : z₀ ∉ Metric.closedBall x.1 r := by
      intro hz₀b
      obtain ⟨y, hyI, hy_eq⟩ := hXr_sub ⟨hz₀b, hz₀X⟩
      exact hz₀ ((Subtype.ext hy_eq : y = ⟨z₀, hz₀X⟩) ▸ hyI)
    let b₁ : ContDiffBump (0 : ℝ) :=
      ⟨(r / 4) ^ 2, (3 * r / 4) ^ 2, by positivity, by nlinarith⟩
    let χ : V → ℝ := fun z ↦ 1 - b₁ (‖z - x.1‖ ^ 2)
    have hχ_cinf : ContDiff ℝ ∞ χ :=
      contDiff_const.sub
        (b₁.contDiff.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
    have hχ_c2 : ContDiff ℝ 2 χ := hχ_cinf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hχ_01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦
      ⟨sub_nonneg.mpr b₁.le_one, by linarith [b₁.nonneg' (‖z - x.1‖ ^ 2)]⟩
    have hχ_in : ∀ z ∈ Metric.ball x.1 (r / 4), χ z = 0 := by
      intro z hz
      have hle : |‖z - x.1‖ ^ 2 - 0| ≤ b₁.rIn := by
        rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
        have hlt : ‖z - x.1‖ < r / 4 := by simpa [dist_eq_norm] using mem_ball.mp hz
        dsimp [b₁]
        nlinarith [norm_nonneg (z - x.1)]
      simp [χ, b₁.one_of_mem_closedBall (mem_closedBall.mpr hle)]
    have hχ_out : ∀ z, 3 * r / 4 < ‖z - x.1‖ → χ z = 1 := by
      intro z hz
      have hge : b₁.rOut ≤ dist (‖z - x.1‖ ^ 2) 0 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        dsimp [b₁]
        nlinarith
      simp [χ, b₁.zero_of_le_dist hge]
    obtain ⟨C₀, _, hC₀⟩ := exists_bound_re_leviForm_of_locally_const hχ_c2
      (show (0 : ℝ) < 3 * r / 4 by positivity) x.1 1 hχ_out
    let C : ℝ := C₀ + 1
    let b₂ : ContDiffBump (0 : ℝ) :=
      ⟨(r / 8) ^ 2, (r / 5) ^ 2, by positivity, by nlinarith⟩
    let θ : V → ℝ := fun z ↦ b₂ (‖z - x.1‖ ^ 2)
    have hθ_cinf : ContDiff ℝ ∞ θ :=
      b₂.contDiff.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    have hθ_c2 : ContDiff ℝ 2 θ := hθ_cinf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hθ_nonneg : ∀ z, 0 ≤ θ z := fun _ ↦ b₂.nonneg
    have hθ_one : ∀ z ∈ Metric.ball x.1 (r / 8), θ z = 1 := by
      intro z hz
      have hle : |‖z - x.1‖ ^ 2 - 0| ≤ b₂.rIn := by
        rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
        have hlt : ‖z - x.1‖ < r / 8 := by simpa [dist_eq_norm] using mem_ball.mp hz
        dsimp [b₂]
        nlinarith [norm_nonneg (z - x.1)]
      exact b₂.one_of_mem_closedBall (mem_closedBall.mpr hle)
    have hθ_supp : ∀ z, r / 4 ≤ ‖z - x.1‖ → θ z = 0 := by
      intro z hz
      have hge : b₂.rOut ≤ dist (‖z - x.1‖ ^ 2) 0 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        dsimp [b₂]
        nlinarith
      exact b₂.zero_of_le_dist hge
    obtain ⟨Mθ, hMθ_nonneg, hMθ⟩ := exists_bound_re_leviForm_of_locally_const hθ_c2
      (show (0 : ℝ) < r / 4 by positivity) x.1 0 (fun z hz ↦ hθ_supp z hz.le)
    let δ : ℝ := 1 / (2 * (Mθ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hstep_mk : ∀ (k m : ℕ), 2 ≤ k → k < m →
        δ * ∫ z, θ z ∂μ ≤ 1 / (m : ℝ) + 1 / (k : ℝ) := by
      intro k m hk hkm
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨U_m, φ_m, hU_m, hXU_m, hφ_cinf, hφ_qsub, hφ_approx⟩ :=
        exists_smooth_isQSubharmonicOn_near_closedBall_of_subset_interior_qJensenBoundary
          hX hXr_sub C (by omega : 1 ≤ m)
      let g : V → ℝ := fun z ↦ φ_m z + C * ‖z‖ ^ 2 - χ z + 1 / (k : ℝ)
      let W : Set V := Metric.ball x.1 r ∩ U_m
      have hW : IsOpen W := isOpen_ball.inter hU_m
      have hWU : W ⊆ U_m := inter_subset_right
      have hφ_c2 : ContDiffOn ℝ 2 φ_m U_m := hφ_cinf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hg_c2 : ContDiffOn ℝ 2 g W :=
        (((hφ_c2.mono hWU).add ((contDiff_norm_sq ℝ).const_smul C).contDiffOn).sub
          hχ_c2.contDiffOn).add contDiffOn_const
      have hq_ge : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
      have hg_levi_ge : ∀ z ∈ W, ∀ v : Fin q → V, Orthonormal ℂ v →
          (q : ℝ) ≤ ∑ rᵢ : Fin q, (TauCeti.leviForm g z (v rᵢ) (v rᵢ)).re := by
        intro z hz v hv
        have hφ_levi :=
          (Complex.isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hU_m hφ_c2).mp
            hφ_qsub z hz.2 v hv
        have h1_at : ContDiffAt ℝ 2 φ_m z := hφ_c2.contDiffAt (hU_m.mem_nhds hz.2)
        have h2_at : ContDiffAt ℝ 2 (fun w : V ↦ C * ‖w‖ ^ 2) z :=
          ((contDiff_norm_sq ℝ).const_smul C).contDiffAt
        have h12_at : ContDiffAt ℝ 2 (φ_m + fun w : V ↦ C * ‖w‖ ^ 2) z := h1_at.add h2_at
        have h3_at : ContDiffAt ℝ 2 ((-1 : ℝ) • χ) z := (hχ_c2.const_smul (-1 : ℝ)).contDiffAt
        have h123_at : ContDiffAt ℝ 2 ((φ_m + fun w : V ↦ C * ‖w‖ ^ 2) + (-1 : ℝ) • χ) z :=
          h12_at.add h3_at
        have h4_at : ContDiffAt ℝ 2 (fun _ : V ↦ 1 / (k : ℝ)) z := contDiffAt_const
        have h4_zero : TauCeti.leviForm (fun _ : V ↦ 1 / (k : ℝ)) z = 0 := by
          simpa using TauCeti.leviForm_re_eq_zero (x := z)
            (contDiffAt_const (c := ((1 / (k : ℝ) : ℝ) : ℂ)))
        have hg_eq : g = ((φ_m + fun w : V ↦ C * ‖w‖ ^ 2) + (-1 : ℝ) • χ) +
            fun _ : V ↦ 1 / (k : ℝ) := by
          ext w; simp [g]; ring
        have hq_eq : (fun w : V ↦ C * ‖w‖ ^ 2) = C • fun w : V ↦ ‖w‖ ^ 2 := rfl
        have hsum_eq : ∑ rᵢ : Fin q, (TauCeti.leviForm g z (v rᵢ) (v rᵢ)).re =
            (∑ rᵢ : Fin q, (TauCeti.leviForm φ_m z (v rᵢ) (v rᵢ)).re) +
              C * (q : ℝ) - ∑ rᵢ : Fin q, (TauCeti.leviForm χ z (v rᵢ) (v rᵢ)).re := by
          rw [hg_eq, TauCeti.leviForm_add h123_at h4_at, h4_zero, add_zero,
            TauCeti.leviForm_add h12_at h3_at, TauCeti.leviForm_add h1_at h2_at,
            TauCeti.leviForm_smul (-1 : ℝ) χ z, hq_eq, TauCeti.leviForm_smul]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            TauCeti.leviForm_norm_sq]
          have horth : ∀ rᵢ : Fin q, (⟪v rᵢ, v rᵢ⟫_ℂ).re = 1 := fun rᵢ ↦ by
            rw [orthonormal_iff_ite.mp hv rᵢ rᵢ]; simp
          simp_rw [innerₛₗ_apply_apply, horth, mul_one]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        rw [hsum_eq]
        have hχ_sum : ∑ rᵢ : Fin q, (TauCeti.leviForm χ z (v rᵢ) (v rᵢ)).re ≤ C₀ * (q : ℝ) := by
          calc ∑ rᵢ : Fin q, (TauCeti.leviForm χ z (v rᵢ) (v rᵢ)).re
              ≤ ∑ _rᵢ : Fin q, C₀ := Finset.sum_le_sum fun rᵢ _ ↦
                (le_abs_self _).trans (hC₀ z (v rᵢ) (hv.1 rᵢ))
            _ = C₀ * (q : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        have hCq : C * (q : ℝ) = C₀ * (q : ℝ) + (q : ℝ) := by dsimp [C]; ring
        linarith
      have hg_strict : IsStrictlyQSubharmonicOn q g W :=
        ⟨hg_c2, fun z hz v hv ↦ by linarith [hg_levi_ge z hz v hv]⟩
      let ψ_mk : V → ℝ := fun z ↦ if z ∈ W then Max.max 0 (g z) else 0
      have hψ_qsub : Complex.IsQSubharmonicOn q ψ_mk U_m := by
        refine (Complex.isQSubharmonicOn_const q 0 U_m).gluing hU_m hW hWU
          (hg_strict.isQSubharmonicOn hW) fun y hy ↦ ?_
        have hy_fr : y ∈ frontier (Metric.ball x.1 r) := by
          have hy_cl : y ∈ closure (Metric.ball x.1 r) ∩ closure U_m :=
            closure_inter_subset_inter_closure _ _ hy.1.1
          refine ⟨hy_cl.1, fun hy_int ↦ hy.1.2 ?_⟩
          rw [isOpen_ball.interior_eq] at hy_int
          rw [hW.interior_eq]
          exact ⟨hy_int, hy.2⟩
        have hy_norm : ‖y - x.1‖ = r := by
          rw [frontier_ball x.1 hr.ne', mem_sphere_iff_norm] at hy_fr
          exact hy_fr
        let N : Set V := U_m ∩ {z : V | 3 * r / 4 < ‖z - x.1‖}
        refine ⟨N, hU_m.inter (isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm), inter_subset_left,
          ⟨hy.2, show 3 * r / 4 < ‖y - x.1‖ by rw [hy_norm]; linarith⟩, fun z hz ↦ ?_⟩
        have hz_cb : z ∈ Metric.closedBall x.1 r ∩ U_m :=
          ⟨ball_subset_closedBall hz.2.1, hz.2.2⟩
        have hz_approx : |φ_m z + C * ‖z‖ ^ 2| < 1 / (m : ℝ) := hφ_approx z hz_cb
        have hχ1 : χ z = 1 := hχ_out z hz.1.2
        have hk_le : 1 / (k : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (Nat.cast_le.mpr hk)
        have hm_lt : 1 / (m : ℝ) < 1 / 2 :=
          one_div_lt_one_div_of_lt (by norm_num) (Nat.cast_lt.mpr (by omega : 2 < m))
        have hg_le : g z ≤ 0 := by
          dsimp [g]
          rw [hχ1]
          linarith [lt_of_abs_lt hz_approx]
        exact max_eq_left hg_le
      let ψ_pert : V → ℝ := fun z ↦ ψ_mk z - δ * θ z
      have hpert_qsub : Complex.IsQSubharmonicOn q ψ_pert U_m := by
        refine Complex.isQSubharmonicOn_of_locally fun z hz ↦ ?_
        by_cases hzb : z ∈ Metric.ball x.1 (r / 4) ∩ U_m
        · refine ⟨Metric.ball x.1 (r / 4) ∩ U_m, isOpen_ball.inter hU_m, hzb, ?_⟩
          have heq_on : Set.EqOn ψ_pert (fun w ↦ g w - δ * θ w)
              (U_m ∩ (Metric.ball x.1 (r / 4) ∩ U_m)) := by
            intro w hw
            have hwb : w ∈ Metric.ball x.1 (r / 4) := hw.2.1
            have hwW : w ∈ W := ⟨Metric.ball_subset_ball (by linarith) hwb, hw.1⟩
            have hχ0 : χ w = 0 := hχ_in w hwb
            have hw_cb : w ∈ Metric.closedBall x.1 r ∩ U_m := ⟨ball_subset_closedBall hwW.1, hwW.2⟩
            have hw_approx : |φ_m w + C * ‖w‖ ^ 2| < 1 / (m : ℝ) := hφ_approx w hw_cb
            have h1m_lt_1k : 1 / (m : ℝ) < 1 / (k : ℝ) :=
              one_div_lt_one_div_of_lt hk_pos (Nat.cast_lt.mpr hkm)
            have hg_pos : 0 < g w := by
              dsimp [g]
              rw [hχ0]
              linarith [neg_lt_of_abs_lt hw_approx]
            simp [ψ_pert, ψ_mk, hwW, max_eq_right hg_pos.le]
          have hsub_open : IsOpen (U_m ∩ (Metric.ball x.1 (r / 4) ∩ U_m)) :=
            hU_m.inter (isOpen_ball.inter hU_m)
          have hsub_W : U_m ∩ (Metric.ball x.1 (r / 4) ∩ U_m) ⊆ W := fun w hw ↦
            ⟨Metric.ball_subset_ball (by linarith) hw.2.1, hw.1⟩
          refine Complex.IsQSubharmonicOn.congr ?_ hsub_open heq_on
          refine (Complex.isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hsub_open
            ((hg_c2.mono hsub_W).sub (hθ_c2.const_smul δ).contDiffOn)).mpr fun w hw v hv ↦ ?_
          have hg_levi := hg_levi_ge w (hsub_W hw) v hv
          have hg_at : ContDiffAt ℝ 2 g w := hg_c2.contDiffAt (hW.mem_nhds (hsub_W hw))
          have hθ_at : ContDiffAt ℝ 2 ((-δ) • θ) w := (hθ_c2.const_smul (-δ)).contDiffAt
          have hsub_fn : (fun x : V ↦ g x - δ • θ x) = g + (-δ) • θ := by
            ext x; simp [sub_eq_add_neg]
          rw [hsub_fn, TauCeti.leviForm_add hg_at hθ_at, TauCeti.leviForm_smul]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            neg_mul, ← sub_eq_add_neg]
          rw [Finset.sum_sub_distrib]
          have hθ_sum : ∑ rᵢ : Fin q, δ * (TauCeti.leviForm θ w (v rᵢ) (v rᵢ)).re ≤
              δ * Mθ * (q : ℝ) := by
            calc ∑ rᵢ : Fin q, δ * (TauCeti.leviForm θ w (v rᵢ) (v rᵢ)).re
                ≤ ∑ _rᵢ : Fin q, δ * Mθ := Finset.sum_le_sum fun rᵢ _ ↦
                  mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hMθ w (v rᵢ) (hv.1 rᵢ)))
                    hδ_pos.le
              _ = δ * Mθ * (q : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          have hδM : δ * Mθ ≤ 1 / 2 := by
            dsimp [δ]
            rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          nlinarith
        · have hnot_ball : r / 4 ≤ ‖z - x.1‖ := by
            by_contra! hlt
            exact hzb ⟨mem_ball.mpr (by simpa [dist_eq_norm] using hlt), hz⟩
          let N_out : Set V := {w : V | r / 5 < ‖w - x.1‖}
          refine ⟨N_out, isOpen_lt continuous_const (continuous_id.sub continuous_const).norm,
            by dsimp [N_out]; linarith, ?_⟩
          have heq_on : Set.EqOn ψ_pert ψ_mk (U_m ∩ N_out) := fun w hw ↦ by
            have hθ0 : θ w = 0 := by
              have hge : b₂.rOut ≤ dist (‖w - x.1‖ ^ 2) 0 := by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
                have hw' : r / 5 < ‖w - x.1‖ := hw.2
                dsimp [b₂]
                nlinarith
              exact b₂.zero_of_le_dist hge
            simp [ψ_pert, hθ0]
          exact (hψ_qsub.mono inter_subset_left).congr
            (hU_m.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
            heq_on
      have hpert_comp : Complex.IsCompactQSubharmonic q X ψ_pert :=
        Complex.IsCompactQSubharmonic.of_isQSubharmonicOn hU_m hXU_m hpert_qsub
      have hz₀_out : r < ‖z₀ - x.1‖ := by
        simpa [mem_closedBall, dist_eq_norm] using hz₀_not_ball
      have hpert_z₀ : ψ_pert z₀ = 0 := by
        have hnotW : z₀ ∉ W := fun h ↦
          (not_lt.mpr (mem_ball.mp h.1).le) (by simpa [dist_eq_norm] using hz₀_out)
        have hθz₀ : θ z₀ = 0 := hθ_supp z₀ (by linarith)
        simp [ψ_pert, ψ_mk, hnotW, hθz₀]
      have hjensen := hμ.2.2 ψ_pert hpert_comp
      rw [hpert_z₀] at hjensen
      have hψ_int : Integrable ψ_mk μ :=
        integrable_of_continuousOn_of_isCompact hX hμ.2.1 (hψ_qsub.continuousOn.mono hXU_m)
      have hθ_int : Integrable (fun z ↦ δ * θ z) μ :=
        integrable_of_continuousOn_of_isCompact hX hμ.2.1
          ((continuous_const.mul hθ_c2.continuous).continuousOn)
      rw [integral_sub hψ_int hθ_int, integral_const_mul] at hjensen
      have hψ_ub : ∫ z, ψ_mk z ∂μ ≤ ∫ _, (1 / (m : ℝ) + 1 / (k : ℝ)) ∂μ := by
        refine integral_mono_ae hψ_int (integrable_const _) ?_
        refine (ae_iff.mpr hμ.2.1).mono fun z hz ↦ ?_
        dsimp [ψ_mk]
        split_ifs with hzW
        · refine max_le (by positivity) ?_
          have hz_cb : z ∈ Metric.closedBall x.1 r ∩ U_m := ⟨ball_subset_closedBall hzW.1, hzW.2⟩
          have hz_approx := hφ_approx z hz_cb
          dsimp [g]
          linarith [lt_of_abs_lt hz_approx, (hχ_01 z).1]
        · positivity
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hψ_ub
      linarith
    have hθ_int0 : ∫ z, θ z ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg hθ_nonneg)
      have hmul : δ * ∫ z, θ z ∂μ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 / ε)
        let k : ℕ := max k₀ 2
        have hk2 : 2 ≤ k := le_max_right _ _
        have hkm : k < k + 1 := Nat.lt_succ_self k
        have h1 : 1 / ((k + 1 : ℕ) : ℝ) + 1 / (k : ℝ) ≤ 2 / (k : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          have hle1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hk1
          have hsum_eq2 : 1 / (k : ℝ) + 1 / (k : ℝ) = 2 / (k : ℝ) := by ring
          linarith
        have h2 : 2 / (k : ℝ) < ε := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          rw [div_lt_iff₀ hk_pos]
          have hk_ge : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
          have h0 : 2 < ε * (k₀ : ℝ) := by rwa [div_lt_iff₀' hε] at hk₀
          nlinarith
        exact (hstep_mk k (k + 1) hk2 hkm).trans (h1.trans h2.le)
      exact nonpos_of_mul_nonpos_right hmul hδ_pos
    have hae_θ : ∀ᵐ z ∂μ, θ z = 0 :=
      (integral_eq_zero_iff_of_nonneg hθ_nonneg
        (integrable_of_continuousOn_of_isCompact hX hμ.2.1 hθ_c2.continuous.continuousOn)).mp
        hθ_int0
    have hae_not : ∀ᵐ z ∂μ, z ∉ Metric.ball x.1 (r / 8) ∩ X := by
      filter_upwards [hae_θ] with z hz hmem
      have := hθ_one z hmem.1
      linarith
    have hset_eq : {z : V | ¬z ∉ Metric.ball x.1 (r / 8) ∩ X} = Metric.ball x.1 (r / 8) ∩ X := by
      ext z; exact not_not
    rw [← hset_eq]
    exact ae_iff.mp hae_not
  choose r hr hμ_ball using fun x : Irel ↦ hlocal x.1 x.2
  let B : Set (Set V) :=
    {b ∈ TopologicalSpace.countableBasis V | ∃ x : Irel, b ⊆ Metric.ball x.1.1 (r x / 8)}
  have hB_count : B.Countable :=
    (TopologicalSpace.countable_countableBasis V).mono fun _ hb ↦ hb.1
  have hIrel_sub : ((Subtype.val : ↥X → V) '' Irel) ⊆ ⋃ b ∈ B, (b ∩ X) := by
    rintro _ ⟨y, hy, rfl⟩
    have hr8 : 0 < r ⟨y, hy⟩ / 8 := by have := hr ⟨y, hy⟩; positivity
    obtain ⟨b, hb_basis, hyb, hb_sub⟩ :=
      (TopologicalSpace.isBasis_countableBasis V).exists_subset_of_mem_open
        (mem_ball_self hr8) isOpen_ball
    exact mem_iUnion₂.mpr ⟨b, ⟨hb_basis, ⟨y, hy⟩, hb_sub⟩, hyb, y.2⟩
  refine measure_mono_null hIrel_sub ?_
  refine (measure_biUnion_null_iff hB_count).mpr fun b hb ↦ ?_
  obtain ⟨x, hbx⟩ := hb.2
  exact measure_mono_null (inter_subset_inter_left X hbx) (hμ_ball x)

end SibonyVanishing

/-! ### 3. Distance Function and Restriction Lemmas on `X \ int J_q(X)` -/

section DistanceAndRestriction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma isClosed_sdiff_image_interior_qJensenBoundary {q : ℕ} {X : Set V}
    (hX : IsCompact X) :
    IsClosed (X \ ((Subtype.val : ↥X → V) ''
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))) := by
  let Irel : Set ↥X := interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)
  have heq : X \ ((Subtype.val : ↥X → V) '' Irel) = (Subtype.val : ↥X → V) '' Irelᶜ := by
    ext z
    simp only [Set.mem_sdiff, mem_image, mem_compl_iff]
    constructor
    · rintro ⟨hzX, hnot⟩
      exact ⟨⟨z, hzX⟩, fun hy ↦ hnot ⟨⟨z, hzX⟩, hy, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, fun ⟨y', hy', heq'⟩ ↦ hy ((Subtype.ext heq' : y' = y) ▸ hy')⟩
  rw [heq]
  exact hX.isClosed.isClosedMap_subtype_val _
    (isClosed_compl_iff.mpr (isOpen_interior : IsOpen Irel))

/-- **Lemma `distance function is Pq` (Part 1)** (`q_core.tex`, Lemma A.9): for compact `X` and
nonempty `F = X \ int J_q(X)`, the Euclidean distance `z ↦ Metric.infDist z F` is continuous
$q$-subharmonic on `X`. -/
theorem isCompactQSubharmonic_infDist {q : ℕ} {X : Set V} (hX : IsCompact X)
    (hFne : (X \ ((Subtype.val : ↥X → V) ''
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))).Nonempty) :
    Complex.IsCompactQSubharmonic q X
      (fun z ↦ Metric.infDist z (X \ ((Subtype.val : ↥X → V) ''
        interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)))) := by
  let F : Set V :=
    X \ ((Subtype.val : ↥X → V) '' interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))
  have hF_comp : IsCompact F :=
    hX.of_isClosed_subset (isClosed_sdiff_image_interior_qJensenBoundary hX) sdiff_subset
  let h : V → ℝ := fun z ↦ Metric.infDist z F
  have hh_cont : ContinuousOn h X := (Metric.continuous_infDist_pt F).continuousOn
  have henv_eq : ∀ z ∈ X, jensenEnvelope q X h z = h z := by
    intro z hz
    by_cases hzF : z ∈ F
    · refine le_antisymm (jensenEnvelope_le hX hz hh_cont) ?_
      have hh0 : h z = 0 := Metric.infDist_zero_of_mem hzF
      rw [hh0]
      refine le_jensenEnvelope hX hz hh_cont (Complex.IsCompactQSubharmonic.const q X 0)
        fun x _ ↦ ?_
      obtain ⟨y, _, hy⟩ := hF_comp.exists_infDist_eq_dist hFne x
      dsimp [h]
      rw [hy]
      exact dist_nonneg
    · have hzJ : z ∈ qJensenBoundary q X := by
        have hz_im : z ∈ (Subtype.val : ↥X → V) ''
            interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X) := by
          by_contra hnot
          exact hzF ⟨hz, hnot⟩
        rcases hz_im with ⟨y, hy, rfl⟩
        exact mem_preimage.mp (interior_subset hy)
      exact jensenEnvelope_eq_self_of_mem_qJensenBoundary hX hzJ hh_cont
  have henv_qsub : Complex.IsCompactQSubharmonic q X (jensenEnvelope q X h) :=
    isCompactQSubharmonic_jensenEnvelope_of_continuousOn hX hh_cont (hh_cont.congr henv_eq)
  refine ⟨hh_cont, fun ε hε ↦ ?_⟩
  obtain ⟨U, u, hU, hXU, hu, ha⟩ := henv_qsub.2 ε hε
  refine ⟨U, u, hU, hXU, hu, fun z hz ↦ ?_⟩
  simpa [henv_eq z hz] using ha z hz

/-- **Lemma `distance function is Pq` (Part 2)** (`q_core.tex`, Lemma A.10): for every `ε > 0`,
there exist an open neighborhood `W ⊇ X` and a continuous $q$-subharmonic function `ψ` on `W`
within `ε` of `Metric.infDist · F` everywhere on `W`. -/
theorem exists_isQSubharmonicOn_approx_infDist {q : ℕ} {X : Set V} (hX : IsCompact X)
    (hFne : (X \ ((Subtype.val : ↥X → V) ''
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set V) (ψ : V → ℝ),
      IsOpen W ∧ X ⊆ W ∧ Complex.IsQSubharmonicOn q ψ W ∧
      ∀ z ∈ W, |ψ z - Metric.infDist z
        (X \ ((Subtype.val : ↥X → V) ''
          interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)))| < ε := by
  let F : Set V :=
    X \ ((Subtype.val : ↥X → V) '' interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))
  let h : V → ℝ := fun z ↦ Metric.infDist z F
  obtain ⟨W₀, ψ, hW₀, hXW₀, hψ, ha⟩ :=
    (isCompactQSubharmonic_infDist (q := q) hX hFne).2 (ε / 2) (half_pos hε)
  let W : Set V := W₀ ∩ ((fun z : V ↦ |ψ z - h z|) ⁻¹' Iio ε)
  have hW : IsOpen W :=
    (hψ.continuousOn.sub (Metric.continuous_infDist_pt F).continuousOn).norm.isOpen_inter_preimage
      hW₀ isOpen_Iio
  have hXW : X ⊆ W := fun z hz ↦ ⟨hXW₀ hz, (ha z hz).trans (half_lt_self hε)⟩
  exact ⟨W, ψ, hW, hXW, hψ.mono inter_subset_left, fun z hz ↦ hz.2⟩

/-- **Lemma `break up of the longer lemma into a second part`** (`q_core.tex`, Lemma A.11):
for compact `X`, let `F = X \ int J_q(X)`. If `U` is an open neighborhood of `F` and `φ` is
positive and continuous $q$-subharmonic on `U`, then there exist an open neighborhood `W ⊇ X`, an
open neighborhood `N ⊇ F` with `N ⊆ W`, and a continuous $q$-subharmonic function `θ` on `W` that
agrees with `φ` on `N`. -/
theorem exists_isQSubharmonicOn_eqOn_nhd_of_pos {q : ℕ} {X U : Set V} (hX : IsCompact X)
    (hU : IsOpen U)
    (hFU : X \ ((Subtype.val : ↥X → V) ''
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)) ⊆ U)
    {φ : V → ℝ} (hφ : Complex.IsQSubharmonicOn q φ U) (hφ_pos : ∀ z ∈ U, 0 < φ z) :
    ∃ (W N : Set V) (θ : V → ℝ),
      IsOpen W ∧ X ⊆ W ∧ IsOpen N ∧
      X \ ((Subtype.val : ↥X → V) ''
        interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)) ⊆ N ∧
      N ⊆ W ∧ Complex.IsQSubharmonicOn q θ W ∧ Set.EqOn θ φ N := by
  classical
  let Irel : Set ↥X := interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)
  let F : Set V := X \ ((Subtype.val : ↥X → V) '' Irel)
  rcases F.eq_empty_or_nonempty with hemp | hFne
  · exact ⟨Set.univ, ∅, fun _ ↦ 0, isOpen_univ, subset_univ X, isOpen_empty, hemp.subset,
      empty_subset _, Complex.isQSubharmonicOn_const q 0 Set.univ, Set.eqOn_empty _ _⟩
  have hF_closed : IsClosed F := isClosed_sdiff_image_interior_qJensenBoundary hX
  have hF_comp : IsCompact F := hX.of_isClosed_subset hF_closed sdiff_subset
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, {z : V | Metric.infDist z F ≤ 4 * δ} ⊆ U := by
    rcases eq_or_ne U univ with rfl | hne
    · exact ⟨1, zero_lt_one, subset_univ _⟩
    · have hUc_ne : Uᶜ.Nonempty := nonempty_compl.mpr hne
      obtain ⟨x₀, hx₀F, hx₀⟩ :=
        hF_comp.exists_isMinOn hFne (Metric.continuous_infDist_pt Uᶜ).continuousOn
      have hd₀ : 0 < Metric.infDist x₀ Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (notMem_compl_iff.mpr (hFU hx₀F))
      refine ⟨Metric.infDist x₀ Uᶜ / 5, by positivity, fun z hz ↦ ?_⟩
      obtain ⟨y, hyF, hyz⟩ := hF_comp.exists_infDist_eq_dist hFne z
      by_contra hzU
      have hz' : Metric.infDist z F ≤ 4 * (Metric.infDist x₀ Uᶜ / 5) := hz
      have hle1 : Metric.infDist x₀ Uᶜ ≤ Metric.infDist y Uᶜ := hx₀ hyF
      have hle2 : Metric.infDist y Uᶜ ≤ dist y z := Metric.infDist_le_dist_of_mem hzU
      rw [dist_comm, ← hyz] at hle2
      linarith
  let K : Set V := {z : V | Metric.infDist z F ≤ 4 * δ}
  have hK_closed : IsClosed K := isClosed_le (Metric.continuous_infDist_pt F) continuous_const
  have hK_comp : IsCompact K := by
    rcases id hFne with ⟨p₀, hp₀F⟩
    obtain ⟨R, hFR⟩ := hF_comp.isBounded.subset_closedBall p₀
    refine (isCompact_closedBall p₀ (R + 4 * δ)).of_isClosed_subset hK_closed fun z hz ↦ ?_
    obtain ⟨y, hyF, hyz⟩ := hF_comp.exists_infDist_eq_dist hFne z
    rw [mem_closedBall]
    calc dist z p₀ ≤ dist z y + dist y p₀ := dist_triangle z y p₀
      _ ≤ 4 * δ + R := add_le_add (hyz ▸ hz) (mem_closedBall.mp (hFR hyF))
      _ = R + 4 * δ := add_comm _ _
  have hKne : K.Nonempty := by
    rcases id hFne with ⟨p₀, hp₀F⟩
    exact ⟨p₀, show Metric.infDist p₀ F ≤ 4 * δ by
      rw [Metric.infDist_zero_of_mem hp₀F]; positivity⟩
  obtain ⟨zmax, _, hzmax⟩ := hK_comp.exists_isMaxOn hKne (hφ.continuousOn.mono hδU)
  let Mφ : ℝ := max (φ zmax) 0 + 1
  have hMφ_pos : 0 < Mφ := by positivity
  obtain ⟨W, ψ₁, hW, hXW, hψ₁, hψ₁_approx⟩ :=
    exists_isQSubharmonicOn_approx_infDist (q := q) hX hFne hδ
  let c : ℝ := (Mφ + 1) / (δ / 2)
  have hc_pos : 0 < c := div_pos (by linarith) (half_pos hδ)
  let ψ₂ : V → ℝ := fun z ↦ c * (ψ₁ z - 2 * δ)
  have hψ₂ : Complex.IsQSubharmonicOn q ψ₂ W :=
    ((hψ₁.add (Complex.isQSubharmonicOn_const q (-2 * δ) W) hW).const_smul hc_pos.le).congr hW
      fun z _ ↦ by dsimp [ψ₂]; ring
  let W_in : Set V := W ∩ {z : V | Metric.infDist z F < 7 / 2 * δ}
  have hW_in : IsOpen W_in := hW.inter (isOpen_lt (Metric.continuous_infDist_pt F) continuous_const)
  have hW_in_U : W_in ⊆ U := fun z hz ↦
    hδU (show Metric.infDist z F ≤ 4 * δ by
      have hz2 : Metric.infDist z F < 7 / 2 * δ := hz.2
      linarith)
  let θ : V → ℝ := fun z ↦ if z ∈ W_in then Max.max (ψ₂ z) (φ z) else ψ₂ z
  have hθ_qsub : Complex.IsQSubharmonicOn q θ W := by
    refine hψ₂.gluing hW hW_in inter_subset_left (hφ.mono hW_in_U) fun y hy ↦ ?_
    have hy_fr : y ∈ frontier {z : V | Metric.infDist z F < 7 / 2 * δ} := by
      have hy_cl : y ∈ closure W ∩ closure {z : V | Metric.infDist z F < 7 / 2 * δ} :=
        closure_inter_subset_inter_closure _ _ hy.1.1
      refine ⟨hy_cl.2, fun hy_int ↦ hy.1.2 ?_⟩
      rw [(isOpen_lt (Metric.continuous_infDist_pt F) continuous_const).interior_eq] at hy_int
      rw [hW_in.interior_eq]
      exact ⟨hy.2, hy_int⟩
    have hy_dist : Metric.infDist y F = 7 / 2 * δ := by
      have hle : Metric.infDist y F ≤ 7 / 2 * δ := by
        have hcl := closure_mono (show {z : V | Metric.infDist z F < 7 / 2 * δ} ⊆
          {z : V | Metric.infDist z F ≤ 7 / 2 * δ} from
          fun _ hz ↦ show Metric.infDist _ F ≤ 7 / 2 * δ from le_of_lt hz) hy_fr.1
        rwa [(isClosed_le (Metric.continuous_infDist_pt F) continuous_const).closure_eq] at hcl
      have hge : 7 / 2 * δ ≤ Metric.infDist y F := by
        by_contra! hlt
        have hopen := isOpen_lt (Metric.continuous_infDist_pt F) (continuous_const (y := 7 / 2 * δ))
        have hy_not := hy_fr.2
        rw [hopen.interior_eq] at hy_not
        exact hy_not hlt
      linarith
    have hy_approx := hψ₁_approx y hy.2
    have hy_ψ₂ : Mφ < ψ₂ y := by
      have h1 : 7 / 2 * δ - δ < ψ₁ y := by
        rw [← hy_dist]
        linarith [neg_lt_of_abs_lt hy_approx]
      dsimp [ψ₂, c]
      have hdiv : (Mφ + 1) / (δ / 2) * (δ / 2) = Mφ + 1 := div_mul_cancel₀ _ (half_pos hδ).ne'
      nlinarith
    let N_y : Set V := W ∩ {z : V | Mφ < ψ₂ z} ∩ {z : V | Metric.infDist z F < 4 * δ}
    refine ⟨N_y, ((hψ₂.continuousOn.isOpen_inter_preimage hW isOpen_Ioi).inter
      (isOpen_lt (Metric.continuous_infDist_pt F) continuous_const)),
      fun z hz ↦ hz.1.1,
      ⟨⟨hy.2, hy_ψ₂⟩, show Metric.infDist y F < 4 * δ by rw [hy_dist]; linarith⟩,
      fun z hz ↦ ?_⟩
    have hzK : z ∈ K := show Metric.infDist z F ≤ 4 * δ from le_of_lt hz.1.2
    have hφz : φ z < Mφ := by
      have hle_max : φ z ≤ φ zmax := hzmax hzK
      dsimp [Mφ]
      linarith [le_max_left (φ zmax) 0]
    exact max_eq_left (hφz.trans hz.1.1.2).le
  let N : Set V := W ∩ {z : V | Metric.infDist z F < δ}
  have hN : IsOpen N := hW.inter (isOpen_lt (Metric.continuous_infDist_pt F) continuous_const)
  have hFN : F ⊆ N := fun z hz ↦
    ⟨hXW hz.1, show Metric.infDist z F < δ by rw [Metric.infDist_zero_of_mem hz]; exact hδ⟩
  refine ⟨W, N, θ, hW, hXW, hN, hFN, inter_subset_left, hθ_qsub, fun z hz ↦ ?_⟩
  have hz' : Metric.infDist z F < δ := hz.2
  have hzW_in : z ∈ W_in := ⟨hz.1, show Metric.infDist z F < 7 / 2 * δ by linarith⟩
  have hzU : z ∈ U := hW_in_U hzW_in
  have hz_approx := hψ₁_approx z hz.1
  have hψ₂_neg : ψ₂ z < 0 := by
    have h1 : ψ₁ z < Metric.infDist z F + δ := by
      linarith [lt_of_abs_lt hz_approx]
    dsimp [ψ₂]
    exact mul_neg_of_pos_of_neg hc_pos (by linarith)
  have hφ_z_pos : 0 < φ z := hφ_pos z hzU
  simp [θ, hzW_in, max_eq_right (hψ₂_neg.trans hφ_z_pos).le]

/-- **Lemme 1.8 of Sibony** (`q_core.tex`, Lemma A.12): the restrictions to
`F = X \ int J_q(X)` of functions in `P_q(X)` are uniformly dense in `P_q(F)`. -/
theorem exists_isCompactQSubharmonic_norm_sub_lt_on_diff {q : ℕ} {X : Set V}
    (hX : IsCompact X)
    (hFne : (X \ ((Subtype.val : ↥X → V) ''
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))).Nonempty)
    {f : V → ℝ}
    (hf : Complex.IsCompactQSubharmonic q
      (X \ ((Subtype.val : ↥X → V) ''
        interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → ℝ, Complex.IsCompactQSubharmonic q X g ∧
      ∀ z ∈ X \ ((Subtype.val : ↥X → V) ''
        interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)),
        |g z - f z| < ε := by
  let Irel : Set ↥X := interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)
  let F : Set V := X \ ((Subtype.val : ↥X → V) '' Irel)
  have hF_closed : IsClosed F := isClosed_sdiff_image_interior_qJensenBoundary hX
  have hF_comp : IsCompact F := hX.of_isClosed_subset hF_closed sdiff_subset
  obtain ⟨zmin, _, hzmin⟩ := hF_comp.exists_isMinOn hFne hf.continuousOn
  let c : ℝ := max (-f zmin + 1) 1
  have hc_pos : 0 < c := by positivity
  let f₁ : V → ℝ := fun z ↦ f z + c
  have hf₁ : Complex.IsCompactQSubharmonic q F f₁ :=
    hf.add (Complex.IsCompactQSubharmonic.const q F c)
  have hf₁_ge : ∀ z ∈ F, 1 ≤ f₁ z := fun z hz ↦ by
    have hmin_z : f zmin ≤ f z := hzmin hz
    dsimp [f₁, c]
    linarith [le_max_left (-f zmin + 1) 1]
  obtain ⟨U₀, φ, hU₀, hFU₀, hφ, hφ_approx⟩ :=
    hf₁.2 (min (ε / 2) (1 / 2)) (lt_min (half_pos hε) (by norm_num))
  let U : Set V := U₀ ∩ (φ ⁻¹' Ioi 0)
  have hU : IsOpen U := hφ.continuousOn.isOpen_inter_preimage hU₀ isOpen_Ioi
  have hFU : F ⊆ U := fun z hz ↦ ⟨hFU₀ hz, by
    have h1 : |φ z - f₁ z| < 1 / 2 :=
      (hφ_approx z hz).trans_le (min_le_right _ _)
    have h2 : 1 ≤ f₁ z := hf₁_ge z hz
    simp only [mem_preimage, mem_Ioi]
    linarith [neg_lt_of_abs_lt h1]⟩
  obtain ⟨W, N, θ, hW, hXW, _, hFN, _, hθ, hθφ⟩ :=
    exists_isQSubharmonicOn_eqOn_nhd_of_pos hX hU hFU (hφ.mono inter_subset_left)
      fun _ hz ↦ hz.2
  refine ⟨fun z ↦ θ z - c,
    Complex.IsCompactQSubharmonic.of_isQSubharmonicOn hW hXW
      ((hθ.add (Complex.isQSubharmonicOn_const q (-c) W) hW).congr hW fun _ _ ↦ by ring),
    fun z hz ↦ ?_⟩
  have h1 : θ z = φ z := hθφ (hFN hz)
  have h2 : |φ z - f₁ z| < ε / 2 := (hφ_approx z hz).trans_le (min_le_left _ _)
  have hsub : (θ z - c) - f z = φ z - f₁ z := by
    rw [h1]; dsimp [f₁]; ring
  rw [hsub]
  linarith [half_lt_self hε]

/-- **Proposition `pro:J(F) trivial`** (`q_core.tex`, Proposition A.13): for `1 ≤ q`, if
`z₀ ∈ F = X \ int J_q(X)`, then every $q$-Jensen measure on `X` centered at `z₀` is also a
$q$-Jensen measure on `F` centered at `z₀`. -/
theorem isQJensenMeasure_of_notMem_interior {q : ℕ} (hq : 1 ≤ q)
    {X : Set V} (hX : IsCompact X)
    {z₀ : V} (hz₀X : z₀ ∈ X)
    (hz₀ : (⟨z₀, hz₀X⟩ : ↥X) ∉
      interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))
    {μ : Measure V} (hμ : IsQJensenMeasure q X z₀ μ) :
    IsQJensenMeasure q
      (X \ ((Subtype.val : ↥X → V) ''
        interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))) z₀ μ := by
  have : IsProbabilityMeasure μ := hμ.1
  let Irel : Set ↥X := interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)
  let I_im : Set V := (Subtype.val : ↥X → V) '' Irel
  let F : Set V := X \ I_im
  have hz₀F : z₀ ∈ F := ⟨hz₀X, fun ⟨y, hy, heq⟩ ↦ hz₀ ((Subtype.ext heq : y = ⟨z₀, hz₀X⟩) ▸ hy)⟩
  have hF_closed : IsClosed F := isClosed_sdiff_image_interior_qJensenBoundary hX
  have hF_comp : IsCompact F := hX.of_isClosed_subset hF_closed sdiff_subset
  have hμ_I : μ I_im = 0 := measure_interior_qJensenBoundary_eq_zero hq hX hz₀X hz₀ hμ
  have hμF : μ Fᶜ = 0 := by
    have hsub : Fᶜ ⊆ Xᶜ ∪ I_im := by
      intro z hz
      simp only [F, mem_compl_iff, Set.mem_sdiff, not_and_or, not_not] at hz
      rcases hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    exact measure_mono_null hsub (measure_union_null hμ.2.1 hμ_I)
  refine ⟨hμ.1, hμF, fun h hh ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨g, hg, hgh⟩ :=
    exists_isCompactQSubharmonic_norm_sub_lt_on_diff hX ⟨z₀, hz₀F⟩ hh (half_pos hε)
  have hg_int : Integrable g μ :=
    integrable_of_continuousOn_of_isCompact hF_comp hμF (hg.continuousOn.mono sdiff_subset)
  have hh_int : Integrable h μ :=
    integrable_of_continuousOn_of_isCompact hF_comp hμF hh.continuousOn
  have h1 : h z₀ ≤ g z₀ + ε / 2 := by
    have := hgh z₀ hz₀F
    linarith [neg_lt_of_abs_lt this]
  have h2 : g z₀ ≤ ∫ x, g x ∂μ := hμ.2.2 g hg
  have h3 : ∫ x, g x ∂μ ≤ ∫ x, (h x + ε / 2) ∂μ := by
    refine integral_mono_ae hg_int (hh_int.add (integrable_const _)) ?_
    refine (ae_iff.mpr hμF).mono fun x hx ↦ ?_
    have := hgh x hx
    linarith [lt_of_abs_lt this]
  rw [integral_add hh_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at h3
  linarith

end DistanceAndRestriction

/-! ### 4. Ball Localization and the Countable Union Theorem -/

section CountableUnion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Straube's Ball Localization Lemma** (`[St10, Lemma 4.12]`, `q_core.tex`, equation `(A.11)`):
for any compact set `K ⊆ V`, `p : V`, and `r : ℝ`,
$$J_q(K \cap \overline{\mathbb{B}(p, r)}) \cap \mathbb{B}(p, r) \subseteq J_q(K).$$ -/
theorem ball_inter_subset_qJensenBoundary_of_closedBall {q : ℕ} {K : Set V}
    (hK : IsCompact K) (p : V) (r : ℝ) :
    Metric.ball p r ∩ qJensenBoundary q (Metric.closedBall p r ∩ K) ⊆
      qJensenBoundary q K := by
  classical
  let Kr : Set V := Metric.closedBall p r ∩ K
  have hKr_comp : IsCompact Kr := (isCompact_closedBall p r).inter_right hK.isClosed
  intro z₀ ⟨hz₀_ball, hz₀_J⟩
  rw [mem_qJensenBoundary_iff] at hz₀_J ⊢
  have hz₀_Kr : z₀ ∈ Kr := hz₀_J.1
  have hz₀_norm : ‖z₀ - p‖ < r := by simpa [mem_ball, dist_eq_norm] using hz₀_ball
  have hr_pos : 0 < r := (norm_nonneg (z₀ - p)).trans_lt hz₀_norm
  refine ⟨hz₀_Kr.2, fun μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1
  let d₀ : ℝ := (r - ‖z₀ - p‖) ^ 2
  have hd₀_pos : 0 < d₀ := sq_pos_of_pos (sub_pos.mpr hz₀_norm)
  let ε : ℝ := d₀ / 4
  have hε_pos : 0 < ε := by positivity
  let f₀ : V → ℝ := fun z ↦ -‖z - z₀‖ ^ 2
  have hf₀_cont : ContinuousOn f₀ Kr :=
    ((continuous_id.sub continuous_const).norm.pow 2).neg.continuousOn
  have hf₀_sphere : ∀ z ∈ Metric.sphere p r ∩ Kr, f₀ z ≤ -d₀ := by
    intro z hz
    have hzp : ‖z - p‖ = r := by simpa [mem_sphere_iff_norm] using hz.1
    have htri : r - ‖z₀ - p‖ ≤ ‖z - z₀‖ := by
      have h1 := norm_sub_norm_le (z - p) (z₀ - p)
      have h2 : (z - p) - (z₀ - p) = z - z₀ := by abel
      rw [hzp, h2] at h1
      exact h1
    have hsq : d₀ ≤ ‖z - z₀‖ ^ 2 := by
      dsimp [d₀]
      nlinarith [sub_nonneg.mpr hz₀_norm.le]
    dsimp [f₀]
    linarith
  have hbuild_h0 : ∀ δ ∈ Ioo (0 : ℝ) (ε / 2),
      ∃ (U₀ : Set V) (h₀ : V → ℝ),
        IsOpen U₀ ∧ K ⊆ U₀ ∧ Complex.IsQSubharmonicOn q h₀ U₀ ∧
        -3 * δ < h₀ z₀ ∧ (∀ z ∈ U₀, h₀ z ≤ 0) ∧
        ∀ z ∈ U₀ \ Metric.ball p r, h₀ z = -2 * ε := by
    intro δ hδ
    have henv0 : jensenEnvelope q Kr f₀ z₀ = 0 := by
      have h := jensenEnvelope_eq_self_of_mem_qJensenBoundary hKr_comp
        (mem_qJensenBoundary_iff.mpr hz₀_J) hf₀_cont
      simpa [f₀] using h
    have hsup_gt : -δ < jensenEnvelope q Kr f₀ z₀ := by linarith [hδ.1]
    obtain ⟨_, ⟨φ₀, hφ₀, hφ₀_le, rfl⟩, hφ₀_z₀⟩ :=
      exists_lt_of_lt_csSup (jensenEnvelope_nonempty_and_bddAbove hKr_comp hz₀_Kr hf₀_cont).1
        hsup_gt
    obtain ⟨W₀', ψ₀, hW₀', hKrW₀', hψ₀', hψ₀_approx⟩ := hφ₀.2 δ hδ.1
    let W₀ : Set V := W₀' ∩ (ψ₀ ⁻¹' Iio δ)
    have hW₀ : IsOpen W₀ := hψ₀'.continuousOn.isOpen_inter_preimage hW₀' isOpen_Iio
    have hψ₀ : Complex.IsQSubharmonicOn q ψ₀ W₀ := hψ₀'.mono inter_subset_left
    have hKrW₀ : Kr ⊆ W₀ := fun z hz ↦ ⟨hKrW₀' hz, by
      have h1 : |ψ₀ z - φ₀ z| < δ := hψ₀_approx z hz
      have h2 : φ₀ z ≤ 0 := (hφ₀_le z hz).trans (by dsimp [f₀]; linarith [sq_nonneg ‖z - z₀‖])
      simp only [mem_preimage, mem_Iio]
      linarith [lt_of_abs_lt h1]⟩
    let W_neg : Set V := W₀ ∩ (ψ₀ ⁻¹' Iio (-2 * ε))
    have hW_neg : IsOpen W_neg := hψ₀.continuousOn.isOpen_inter_preimage hW₀ isOpen_Iio
    have hsp_sub : Metric.sphere p r ∩ Kr ⊆ W_neg := by
      intro z hz
      refine ⟨hKrW₀ hz.2, ?_⟩
      have h1 : |ψ₀ z - φ₀ z| < δ := hψ₀_approx z hz.2
      have h2 : φ₀ z ≤ -d₀ := (hφ₀_le z hz.2).trans (hf₀_sphere z hz)
      have hδ2 : δ < ε / 2 := hδ.2
      simp only [mem_preimage, mem_Iio]
      dsimp [ε] at *
      linarith [lt_of_abs_lt h1]
    let W : Set V := (W₀ ∩ Metric.ball p r) ∪ W_neg
    have hW : IsOpen W := (hW₀.inter isOpen_ball).union hW_neg
    have hKrW : Kr ⊆ W := by
      intro z hz
      have hzb : ‖z - p‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz.1
      rcases eq_or_lt_of_le hzb with heq | hlt
      · right
        exact hsp_sub ⟨by simpa [mem_sphere_iff_norm] using heq, hz⟩
      · left
        exact ⟨hKrW₀ hz, mem_ball.mpr (by simpa [dist_eq_norm] using hlt)⟩
    have hWW₀ : W ⊆ W₀ := by
      rintro z (⟨hz₀, _⟩ | ⟨hz₀, _⟩) <;> exact hz₀
    let U₀ : Set V := W ∪ (Metric.closedBall p r)ᶜ
    have hU₀ : IsOpen U₀ := hW.union isClosed_closedBall.isOpen_compl
    have hKU₀ : K ⊆ U₀ := by
      intro z hz
      by_cases hzb : z ∈ Metric.closedBall p r
      · exact Or.inl (hKrW ⟨hzb, hz⟩)
      · exact Or.inr hzb
    let ψ_shift : V → ℝ := fun z ↦ ψ₀ z - δ
    have hψ_shift : Complex.IsQSubharmonicOn q ψ_shift W :=
      (((hψ₀.mono hWW₀).add (Complex.isQSubharmonicOn_const q (-δ) W) hW).congr hW
        fun z _ ↦ by dsimp [ψ_shift]; ring)
    let W_in : Set V := W ∩ Metric.ball p r
    have hW_in : IsOpen W_in := hW.inter isOpen_ball
    have hW_in_U₀ : W_in ⊆ U₀ := inter_subset_left.trans subset_union_left
    let h₀ : V → ℝ := fun z ↦ if z ∈ W_in then Max.max (-2 * ε) (ψ_shift z) else -2 * ε
    have hh₀_qsub : Complex.IsQSubharmonicOn q h₀ U₀ := by
      refine (Complex.isQSubharmonicOn_const q (-2 * ε) U₀).gluing hU₀ hW_in hW_in_U₀
        (hψ_shift.mono inter_subset_left) fun y hy ↦ ?_
      have hy_fr : y ∈ frontier (Metric.ball p r) := by
        have hy_cl : y ∈ closure W ∩ closure (Metric.ball p r) :=
          closure_inter_subset_inter_closure _ _ hy.1.1
        refine ⟨hy_cl.2, fun hy_int ↦ hy.1.2 ?_⟩
        rw [isOpen_ball.interior_eq] at hy_int
        rcases hy.2 with hyW | hy_out
        · rw [hW_in.interior_eq]
          exact ⟨hyW, hy_int⟩
        · exact False.elim (hy_out (ball_subset_closedBall hy_int))
      have hyW : y ∈ W := by
        rcases hy.2 with hyW | hy_out
        · exact hyW
        · have hy_cb : y ∈ Metric.closedBall p r := by
            rw [frontier_ball p hr_pos.ne'] at hy_fr
            exact sphere_subset_closedBall hy_fr
          exact False.elim (hy_out hy_cb)
      have hy_neg : y ∈ W_neg := by
        rcases hyW with ⟨_, hy_in⟩ | hy_neg
        · refine False.elim (hy_fr.2 ?_)
          rwa [isOpen_ball.interior_eq]
        · exact hy_neg
      refine ⟨W_neg, hW_neg, ?_, hy_neg, fun z hz ↦ ?_⟩
      · intro w hw; exact Or.inl (Or.inr hw)
      · have h1 : ψ₀ z < -2 * ε := hz.1.2
        have h2 : ψ_shift z ≤ -2 * ε := by dsimp [ψ_shift]; linarith [hδ.1]
        exact max_eq_left h2
    have hh₀_z₀ : -3 * δ < h₀ z₀ := by
      have hz₀W_in : z₀ ∈ W_in := ⟨hKrW hz₀_Kr, hz₀_ball⟩
      have h1 : |ψ₀ z₀ - φ₀ z₀| < δ := hψ₀_approx z₀ hz₀_Kr
      have h2 : -3 * δ < ψ_shift z₀ := by
        dsimp [ψ_shift]
        linarith [neg_lt_of_abs_lt h1]
      simp only [h₀, hz₀W_in, ↓reduceIte]
      exact h2.trans_le (le_max_right _ _)
    have hh₀_nonpos : ∀ z ∈ U₀, h₀ z ≤ 0 := by
      intro z _
      dsimp [h₀]
      split_ifs with hzW_in
      · refine max_le (by linarith) ?_
        have hzW₀ : z ∈ W₀ := hWW₀ hzW_in.1
        have hlt : ψ₀ z < δ := hzW₀.2
        dsimp [ψ_shift]
        linarith
      · linarith
    have hh₀_out : ∀ z ∈ U₀ \ Metric.ball p r, h₀ z = -2 * ε := by
      intro z hz
      have hnotW_in : z ∉ W_in := fun h ↦ hz.2 h.2
      simp [h₀, hnotW_in]
    exact ⟨U₀, h₀, hU₀, hKU₀, hh₀_qsub, hh₀_z₀, hh₀_nonpos, hh₀_out⟩
  have hμ_ball_compl : μ (K \ Metric.ball p r) = 0 := by
    have hreal0 : μ.real (K \ Metric.ball p r) ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      rw [zero_add]
      let δ : ℝ := min ((2 * ε * η) / 3) (ε / 4)
      have hδ : δ ∈ Ioo (0 : ℝ) (ε / 2) :=
        ⟨by positivity, (min_le_right _ _).trans_lt (by linarith)⟩
      obtain ⟨U₀, h₀, hU₀, hKU₀, hh₀_qsub, hh₀_z₀, hh₀_nonpos, hh₀_out⟩ := hbuild_h0 δ hδ
      have hh₀_comp : Complex.IsCompactQSubharmonic q K h₀ :=
        Complex.IsCompactQSubharmonic.of_isQSubharmonicOn hU₀ hKU₀ hh₀_qsub
      have hh₀_int : Integrable h₀ μ :=
        integrable_of_continuousOn_of_isCompact hK hμ.2.1 (hh₀_qsub.continuousOn.mono hKU₀)
      let S_out : Set V := K \ Metric.ball p r
      have hSout_meas : MeasurableSet S_out :=
        hK.isClosed.measurableSet.diff isOpen_ball.measurableSet
      have h_upper : ∀ᵐ z ∂μ, h₀ z ≤ S_out.indicator (fun _ ↦ -2 * ε) z := by
        refine (ae_iff.mpr hμ.2.1).mono fun z hz ↦ ?_
        by_cases hzs : z ∈ S_out
        · rw [indicator_of_mem hzs]
          exact (hh₀_out z ⟨hKU₀ hzs.1, hzs.2⟩).le
        · rw [indicator_of_notMem hzs]
          exact hh₀_nonpos z (hKU₀ hz)
      have hint_le : ∫ z, h₀ z ∂μ ≤ (-2 * ε) * μ.real S_out := by
        calc ∫ z, h₀ z ∂μ
            ≤ ∫ z, S_out.indicator (fun _ ↦ -2 * ε) z ∂μ :=
              integral_mono_ae hh₀_int ((integrable_const _).indicator hSout_meas) h_upper
          _ = (-2 * ε) * μ.real S_out := by
            rw [integral_indicator_const _ hSout_meas, smul_eq_mul, mul_comm]
      have hjensen := hμ.2.2 h₀ hh₀_comp
      have hmul : 2 * ε * μ.real S_out ≤ 3 * δ := by linarith
      have h3δ : 3 * δ ≤ 2 * ε * η := by
        have hle := min_le_left ((2 * ε * η) / 3) (ε / 4)
        linarith
      exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * ε)).mp (hmul.trans h3δ)
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (le_antisymm hreal0 measureReal_nonneg)
  have hμ_Kr_compl : μ Krᶜ = 0 := by
    have hsub : Krᶜ ⊆ Kᶜ ∪ (K \ Metric.ball p r) := by
      intro z hz
      by_cases hzK : z ∈ K
      · right
        refine ⟨hzK, fun hzb ↦ hz ⟨ball_subset_closedBall hzb, hzK⟩⟩
      · exact Or.inl hzK
    exact measure_mono_null hsub (measure_union_null hμ.2.1 hμ_ball_compl)
  have hμ_Kr : IsQJensenMeasure q Kr z₀ μ := by
    refine ⟨hμ.1, hμ_Kr_compl, fun φ hφ ↦ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    obtain ⟨W_φ', ψ_φ, hW_φ', hKrW_φ', hψ_φ', hψ_φ_approx⟩ := hφ.2 (η / 4) (by positivity)
    obtain ⟨zmax, _, hzmax⟩ := hKr_comp.exists_isMaxOn ⟨z₀, hz₀_Kr⟩ hφ.continuousOn
    obtain ⟨zmin, _, hzmin⟩ := hKr_comp.exists_isMinOn ⟨z₀, hz₀_Kr⟩ hφ.continuousOn
    let Mφ : ℝ := max (|φ zmax| + η) (|φ zmin| + η) + 1
    have hMφ_pos : 0 < Mφ := by positivity
    let W_φ : Set V := W_φ' ∩ (ψ_φ ⁻¹' Ioo (-Mφ) Mφ)
    have hW_φ : IsOpen W_φ := hψ_φ'.continuousOn.isOpen_inter_preimage hW_φ' isOpen_Ioo
    have hψ_φ : Complex.IsQSubharmonicOn q ψ_φ W_φ := hψ_φ'.mono inter_subset_left
    have hKrW_φ : Kr ⊆ W_φ := fun z hz ↦ ⟨hKrW_φ' hz, by
      have h1 : |ψ_φ z - φ z| < η / 4 := hψ_φ_approx z hz
      have h2 : φ zmin ≤ φ z := hzmin hz
      have h3 : φ z ≤ φ zmax := hzmax hz
      have hmax1 : |φ zmax| + η ≤ max (|φ zmax| + η) (|φ zmin| + η) := le_max_left _ _
      have hmax2 : |φ zmin| + η ≤ max (|φ zmax| + η) (|φ zmin| + η) := le_max_right _ _
      simp only [mem_preimage, mem_Ioo]
      dsimp [Mφ]
      constructor <;>
        linarith [lt_of_abs_lt h1, neg_lt_of_abs_lt h1,
          neg_abs_le (φ zmin), le_abs_self (φ zmax)]⟩
    let C : ℝ := (2 * Mφ + 2) / (2 * ε)
    have hC_pos : 0 < C := div_pos (by linarith) (by positivity)
    let δ₀ : ℝ := min (η / (12 * C)) (ε / 4)
    have hδ₀ : δ₀ ∈ Ioo (0 : ℝ) (ε / 2) :=
      ⟨by positivity, (min_le_right _ _).trans_lt (by linarith)⟩
    obtain ⟨U_peak, h₀, hU_peak, hKU_peak, hh₀_qsub, hh₀_z₀, hh₀_nonpos, hh₀_out⟩ :=
      hbuild_h0 δ₀ hδ₀
    let W_both : Set V := W_φ ∩ U_peak
    have hW_both : IsOpen W_both := hW_φ.inter hU_peak
    have hKrW_both : Kr ⊆ W_both := fun z hz ↦ ⟨hKrW_φ hz, hKU_peak hz.2⟩
    let U_K : Set V := W_both ∪ (Metric.closedBall p r)ᶜ
    have hU_K : IsOpen U_K := hW_both.union isClosed_closedBall.isOpen_compl
    have hKU_K : K ⊆ U_K := by
      intro z hz
      by_cases hzb : z ∈ Metric.closedBall p r
      · exact Or.inl (hKrW_both ⟨hzb, hz⟩)
      · exact Or.inr hzb
    let ω_both : Set V := W_both ∩ Metric.ball p r
    have hω_both : IsOpen ω_both := hW_both.inter isOpen_ball
    have hω_both_UK : ω_both ⊆ U_K := inter_subset_left.trans subset_union_left
    let v : V → ℝ := fun z ↦ ψ_φ z + C * h₀ z
    have hv_qsub : Complex.IsQSubharmonicOn q v ω_both :=
      (hψ_φ.mono (inter_subset_left.trans inter_subset_left)).add
        ((hh₀_qsub.mono (inter_subset_left.trans inter_subset_right)).const_smul hC_pos.le)
        hω_both
    let g_φ : V → ℝ := fun z ↦ if z ∈ ω_both then Max.max (-Mφ - 1) (v z) else -Mφ - 1
    have hg_qsub : Complex.IsQSubharmonicOn q g_φ U_K := by
      refine (Complex.isQSubharmonicOn_const q (-Mφ - 1) U_K).gluing hU_K hω_both hω_both_UK
        hv_qsub fun y hy ↦ ?_
      have hy_fr : y ∈ frontier (Metric.ball p r) := by
        have hy_cl : y ∈ closure W_both ∩ closure (Metric.ball p r) :=
          closure_inter_subset_inter_closure _ _ hy.1.1
        refine ⟨hy_cl.2, fun hy_int ↦ hy.1.2 ?_⟩
        rw [isOpen_ball.interior_eq] at hy_int
        rcases hy.2 with hyW | hy_out
        · rw [hω_both.interior_eq]
          exact ⟨hyW, hy_int⟩
        · exact False.elim (hy_out (ball_subset_closedBall hy_int))
      have hyW : y ∈ W_both := by
        rcases hy.2 with hyW | hy_out
        · exact hyW
        · have hy_cb : y ∈ Metric.closedBall p r := by
            rw [frontier_ball p hr_pos.ne'] at hy_fr
            exact sphere_subset_closedBall hy_fr
          exact False.elim (hy_out hy_cb)
      have hy_not_ball : y ∉ Metric.ball p r := fun hy_in ↦
        hy.1.2 (by rw [hω_both.interior_eq]; exact ⟨hyW, hy_in⟩)
      let N_y : Set V := W_both ∩ (v ⁻¹' Iio (-Mφ - 1))
      have hv_cont : ContinuousOn v W_both :=
        (hψ_φ.continuousOn.mono inter_subset_left).add
          ((hh₀_qsub.continuousOn.mono inter_subset_right).const_smul C)
      have hN_y : IsOpen N_y := hv_cont.isOpen_inter_preimage hW_both isOpen_Iio
      have hy_vy : v y < -Mφ - 1 := by
        have h1 : ψ_φ y < Mφ := hyW.1.2.2
        have h2 : h₀ y = -2 * ε := hh₀_out y ⟨hyW.2, hy_not_ball⟩
        have hC2ε : C * (2 * ε) = 2 * Mφ + 2 := div_mul_cancel₀ _ (by positivity)
        dsimp [v]
        rw [h2]
        linarith
      refine ⟨N_y, hN_y, inter_subset_left.trans subset_union_left, ⟨hyW, hy_vy⟩, fun z hz ↦ ?_⟩
      exact max_eq_left hz.1.2.le
    have hg_comp : Complex.IsCompactQSubharmonic q K g_φ :=
      Complex.IsCompactQSubharmonic.of_isQSubharmonicOn hU_K hKU_K hg_qsub
    have hg_z₀ : φ z₀ - η / 2 ≤ g_φ z₀ := by
      have hz₀ω : z₀ ∈ ω_both := ⟨hKrW_both hz₀_Kr, hz₀_ball⟩
      have h1 : |ψ_φ z₀ - φ z₀| < η / 4 := hψ_φ_approx z₀ hz₀_Kr
      have hmin_z₀ : φ zmin ≤ φ z₀ := hzmin hz₀_Kr
      have hmax2 : |φ zmin| + η ≤ max (|φ zmax| + η) (|φ zmin| + η) := le_max_right _ _
      have h3 : -η / 4 ≤ C * h₀ z₀ := by
        have hδ₀_le : δ₀ ≤ η / (12 * C) := min_le_left _ _
        have hmul_le : 3 * C * δ₀ ≤ η / 4 := by
          have : 12 * C * δ₀ ≤ η := (le_div_iff₀' (by positivity)).mp hδ₀_le
          linarith
        nlinarith [hh₀_z₀]
      have hv_z₀ : -Mφ - 1 ≤ v z₀ := by
        dsimp [v, Mφ]
        linarith [neg_lt_of_abs_lt h1, neg_abs_le (φ zmin)]
      have hg_eq : g_φ z₀ = Max.max (-Mφ - 1) (v z₀) :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hz₀ω)
      rw [hg_eq, max_eq_right hv_z₀]
      dsimp [v]
      linarith [neg_lt_of_abs_lt h1]
    have hg_Kr : ∀ z ∈ Kr, g_φ z ≤ φ z + η / 4 := by
      intro z hz
      have hzW : z ∈ W_both := hKrW_both hz
      have h1 : |ψ_φ z - φ z| < η / 4 := hψ_φ_approx z hz
      have h2 : -Mφ < ψ_φ z := (hKrW_φ hz).2.1
      have h3 : h₀ z ≤ 0 := hh₀_nonpos z (hKU_peak hz.2)
      have hv_le : v z ≤ ψ_φ z := by
        dsimp [v]
        nlinarith
      dsimp [g_φ]
      split_ifs with hzω
      · exact max_le (by linarith [lt_of_abs_lt h1])
          (hv_le.trans (by linarith [lt_of_abs_lt h1]))
      · linarith [lt_of_abs_lt h1]
    have hg_int : Integrable g_φ μ :=
      integrable_of_continuousOn_of_isCompact hKr_comp hμ_Kr_compl
        (hg_qsub.continuousOn.mono (hKrW_both.trans subset_union_left))
    have hφ_int : Integrable φ μ :=
      integrable_of_continuousOn_of_isCompact hKr_comp hμ_Kr_compl hφ.continuousOn
    have hjensen := hμ.2.2 g_φ hg_comp
    have hint_ub : ∫ z, g_φ z ∂μ ≤ ∫ z, (φ z + η / 4) ∂μ := by
      refine integral_mono_ae hg_int (hφ_int.add (integrable_const _)) ?_
      exact (ae_iff.mpr hμ_Kr_compl).mono fun z hz ↦ hg_Kr z hz
    rw [integral_add hφ_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hint_ub
    linarith
  exact hz₀_J.2 μ hμ_Kr

/-- **Countable Union Theorem for Property ($P_q$)** (`q_core.tex`, Theorem 1.4 /
`thm:Countable union of Pq`; Sibony 1987, Proposition 1.9 for `q = 1`; Straube 2010,
Corollary 4.14): if `1 ≤ q`, `X ⊆ V` is compact, and `X = ⋃ k, X_k` where each `X_k` is compact
and satisfies Property ($P_q$), then `X` satisfies Property ($P_q$). -/
theorem hasPropertyPq_of_countable_iUnion {q : ℕ} (hq : 1 ≤ q)
    {X : Set V} (hX : IsCompact X)
    {Xseq : ℕ → Set V} (hXseq_comp : ∀ k, IsCompact (Xseq k))
    (hXseq_Pq : ∀ k, Complex.HasPropertyPq q (Xseq k))
    (hX_eq : X = ⋃ k, Xseq k) :
    Complex.HasPropertyPq q X := by
  rw [hasPropertyPq_iff_subset_qJensenBoundary hq hX]
  let Irel : Set ↥X := interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X)
  let F : Set V := X \ ((Subtype.val : ↥X → V) '' Irel)
  suffices hF_empty : F = ∅ by
    intro z hzX
    by_contra hzJ
    have hz_not_I : z ∉ (Subtype.val : ↥X → V) '' Irel := by
      rintro ⟨y, hy, rfl⟩
      exact hzJ (mem_preimage.mp (interior_subset hy))
    have hzF : z ∈ F := ⟨hzX, hz_not_I⟩
    rw [hF_empty] at hzF
    exact hzF
  by_contra hF_ne_eq
  have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr hF_ne_eq
  have hF_closed : IsClosed F := isClosed_sdiff_image_interior_qJensenBoundary hX
  have hF_comp : IsCompact F := hX.of_isClosed_subset hF_closed sdiff_subset
  have : CompactSpace ↥F := isCompact_iff_compactSpace.mp hF_comp
  have : Nonempty ↥F := hFne.to_subtype
  let E : ℕ → Set ↥F := fun k ↦ Subtype.val ⁻¹' Xseq k
  have hE_closed : ∀ k, IsClosed (E k) := fun k ↦
    (hXseq_comp k).isClosed.preimage continuous_subtype_val
  have hE_union : (⋃ k, E k) = Set.univ := by
    ext x
    simp only [E, mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hxX : x.1 ∈ X := x.2.1
    rw [hX_eq, mem_iUnion] at hxX
    exact hxX
  have h_not_all_nwd : ¬ ∀ k, IsNowhereDense (E k) := by
    intro hall
    have hemp := interior_iUnion_eq_empty_of_isClosed_nat hE_closed hall
    rw [hE_union, interior_univ] at hemp
    exact Set.univ_nonempty.ne_empty hemp
  push Not at h_not_all_nwd
  obtain ⟨k, hk_nwd⟩ := h_not_all_nwd
  rw [IsNowhereDense, (hE_closed k).closure_eq] at hk_nwd
  obtain ⟨p₀, hp₀_int⟩ := nonempty_iff_ne_empty.mpr hk_nwd
  rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_closedBall.mem_iff] at hp₀_int
  obtain ⟨r, hr, hr_sub⟩ := hp₀_int
  let Fr : Set V := Metric.closedBall p₀.1 r ∩ F
  have hFr_comp : IsCompact Fr := (isCompact_closedBall p₀.1 r).inter_right hF_comp.isClosed
  have hFr_sub_Xk : Fr ⊆ Xseq k := by
    rintro z ⟨hzb, hzF⟩
    have hzb' : dist (⟨z, hzF⟩ : ↥F) p₀ ≤ r := mem_closedBall.mp hzb
    exact hr_sub (mem_closedBall.mpr hzb')
  have hFr_Pq : Complex.HasPropertyPq q Fr := (hXseq_Pq k).mono hFr_sub_Xk
  have hFr_J : Fr ⊆ qJensenBoundary q Fr :=
    (hasPropertyPq_iff_subset_qJensenBoundary hq hFr_comp).mp hFr_Pq
  have hball_F_sub_JF : Metric.ball p₀.1 r ∩ F ⊆ qJensenBoundary q F := by
    intro z ⟨hzb, hzF⟩
    have hzFr : z ∈ Fr := ⟨ball_subset_closedBall hzb, hzF⟩
    exact ball_inter_subset_qJensenBoundary_of_closedBall hF_comp p₀.1 r ⟨hzb, hFr_J hzFr⟩
  have hball_F_sub_JX : Metric.ball p₀.1 r ∩ F ⊆ qJensenBoundary q X := by
    intro z ⟨hzb, hzF⟩
    have hzJF : z ∈ qJensenBoundary q F := hball_F_sub_JF ⟨hzb, hzF⟩
    rw [mem_qJensenBoundary_iff] at hzJF ⊢
    refine ⟨hzF.1, fun μ hμ ↦ ?_⟩
    have hz_not_I : (⟨z, hzF.1⟩ : ↥X) ∉ Irel := fun hy ↦ hzF.2 ⟨⟨z, hzF.1⟩, hy, rfl⟩
    have hμF : IsQJensenMeasure q F z μ :=
      isQJensenMeasure_of_notMem_interior hq hX hzF.1 hz_not_I hμ
    exact hzJF.2 μ hμF
  have hball_X_sub_JX : Metric.ball p₀.1 r ∩ X ⊆ qJensenBoundary q X := by
    intro z ⟨hzb, hzX⟩
    by_cases hzF : z ∈ F
    · exact hball_F_sub_JX ⟨hzb, hzF⟩
    · have hz_im : z ∈ (Subtype.val : ↥X → V) '' Irel := by
        by_contra hnot
        exact hzF ⟨hzX, hnot⟩
      rcases hz_im with ⟨y, hy, rfl⟩
      exact mem_preimage.mp (interior_subset hy)
  have hp₀_I : (⟨p₀.1, p₀.2.1⟩ : ↥X) ∈ Irel := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset
      ((isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hr)) ?_
    intro y hy
    exact hball_X_sub_JX ⟨hy, y.2⟩
  exact p₀.2.2 ⟨⟨p₀.1, p₀.2.1⟩, hp₀_I, rfl⟩

end CountableUnion

end Papers.arxiv_2505_17693
