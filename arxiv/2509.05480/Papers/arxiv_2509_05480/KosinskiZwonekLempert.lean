module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05480.TridiscCSetDiscs
public import Papers.arxiv_2509_05480.StantonUniversalSet
public import PaperLib.Geometry.Complex.KobayashiProductExamples

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Lempert Property and Minimal 3-Element Universal Set for `D_{a,b}`

Under the strict triangle-inequality assumption `FormsTriangleSides ![a, b, 1]`, proves
connectedness, Kobayashi hyperbolicity, the explicit 3-map formulas for `caratheodoryPoincareDist`,
`kobayashiManifoldDist`, `lempertFun`, `caratheodoryReiffen`, and `kobayashiRoyden`, the Lempert
property `IsLempertManifold`, and that `{F₁, F₂, F₃}` forms a `3`-element minimal Carathéodory
universal set on `kzDomainOpens a b`, together with the degenerate biholomorphism
`kzDomainOpens (1 / 2) (1 / 2) ≃ bidiscOpens`, proved in Lean with standard Lean axioms.

## Source correspondence (`main.tex`, Section 1.2)

- `main.tex` L134–137: `kzUnivFun`, `kzUniversalSet`, `connectedSpace_kzDomainOpens`,
  `invariantDists_kzDomainOpens`, `invariantMetrics_kzDomainOpens`,
  `isLempertManifold_kzDomainOpens`, `isKobayashiHyperbolic_kzDomainOpens`,
  `isCaratheodoryUniversalSet_kzUniversalSet`, `isMinimalCaratheodoryUniversalSet_kzUniversalSet`,
  `ncard_kzUniversalSet`.
- `main.tex` L138, L156: `kzDomainOpens_half_half_diffeomorph_bidiscOpens`.

## Formalization Notes

None (uses the corrected `kzThirdMap` denominator `conj b · z₀ + conj a · z₁ - 1`).
-/

public section

namespace Papers.arxiv_2509_05480

open Complex Metric Set TauCeti TopologicalSpace
open scoped ComplexConjugate ENNReal ContDiff Manifold Topology

/-! ### The three universal maps `F₁, F₂, F₃` on `kzDomainOpens a b` -/

/-- The indexed family of three holomorphic disc-valued maps `F₁, F₂, F₃` on `kzDomainOpens a b`. -/
noncomputable def kzUnivFun (a b : ℂ) (j : Fin 3) (z : kzDomainOpens a b) : ℂ :=
  match j with
  | 0 => kzFirstMap z.1
  | 1 => kzSecondMap z.1
  | 2 => kzThirdMap a b z.1

/-- Evaluation of `kzUnivFun` at index `0`. -/
@[simp] theorem kzUnivFun_zero (a b : ℂ) (z : kzDomainOpens a b) :
    kzUnivFun a b 0 z = z.1 0 := by rw [kzUnivFun, kzFirstMap_def]

/-- Evaluation of `kzUnivFun` at index `1`. -/
@[simp] theorem kzUnivFun_one (a b : ℂ) (z : kzDomainOpens a b) :
    kzUnivFun a b 1 z = z.1 1 := by rw [kzUnivFun, kzSecondMap_def]

/-- Evaluation of `kzUnivFun` at index `2`. -/
@[simp] theorem kzUnivFun_two (a b : ℂ) (z : kzDomainOpens a b) :
    kzUnivFun a b 2 z = kzThirdMap a b z.1 := by rfl

/-- Definitional unfolding of `kzUnivFun` as coordinates of `kzLift`. -/
theorem kzUnivFun_def (a b : ℂ) (j : Fin 3) (z : kzDomainOpens a b) :
    kzUnivFun a b j z = kzLift a b z.1 j := by
  fin_cases j
  · simp [kzLift_apply_zero]
  · simp [kzLift_apply_one]
  · simp [kzLift_apply_two]

/-- The canonical 3-element family `{F₁, F₂, F₃}` on `kzDomainOpens a b`. -/
noncomputable def kzUniversalSet (a b : ℂ) : Set (kzDomainOpens a b → ℂ) :=
  Set.range (kzUnivFun a b)

/-- Definitional unfolding of `kzUniversalSet`. -/
theorem kzUniversalSet_def (a b : ℂ) :
    kzUniversalSet a b = Set.range (kzUnivFun a b) := by rfl

/-- Membership characterization for `kzUniversalSet`. -/
@[simp, grind =]
theorem mem_kzUniversalSet_iff {a b : ℂ} {F : kzDomainOpens a b → ℂ} :
    F ∈ kzUniversalSet a b ↔ ∃ j : Fin 3, kzUnivFun a b j = F := by rfl

/-- `kzUniversalSet a b` is finite. -/
theorem finite_kzUniversalSet (a b : ℂ) : (kzUniversalSet a b).Finite :=
  Set.finite_range _

/-- Each `kzUnivFun a b j` is complex manifold-differentiable on `kzDomainOpens a b`. -/
theorem mdifferentiable_kzUnivFun (a b : ℂ) (j : Fin 3) :
    MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) (kzUnivFun a b j) := by
  intro z
  rw [show kzUnivFun a b j = (fun w ↦ kzLift a b w j) ∘ Subtype.val from
    funext fun x ↦ kzUnivFun_def a b j x]
  rw [TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff,
    mdifferentiableAt_iff_differentiableAt]
  fin_cases j
  · change DifferentiableAt ℂ (fun w : Fin 2 → ℂ ↦ kzLift a b w 0) z.1
    rw [show (fun w : Fin 2 → ℂ ↦ kzLift a b w 0) = fun w ↦ w 0 from
      funext fun w ↦ kzLift_apply_zero a b w]
    exact (differentiable_apply (0 : Fin 2)).differentiableAt
  · change DifferentiableAt ℂ (fun w : Fin 2 → ℂ ↦ kzLift a b w 1) z.1
    rw [show (fun w : Fin 2 → ℂ ↦ kzLift a b w 1) = fun w ↦ w 1 from
      funext fun w ↦ kzLift_apply_one a b w]
    exact (differentiable_apply (1 : Fin 2)).differentiableAt
  · change DifferentiableAt ℂ (fun w : Fin 2 → ℂ ↦ kzLift a b w 2) z.1
    rw [show (fun w : Fin 2 → ℂ ↦ kzLift a b w 2) = kzThirdMap a b from
      funext fun w ↦ kzLift_apply_two a b w]
    exact (differentiableOn_kzThirdMap a b).differentiableAt
      ((isOpen_kzDomainSet a b).mem_nhds (mem_kzDomainOpens_iff.mp z.2))

/-- Each `kzUnivFun a b j` maps `kzDomainOpens a b` into the open unit disc `ball (0 : ℂ) 1`. -/
theorem mapsTo_kzUnivFun_ball (a b : ℂ) (j : Fin 3) (z : kzDomainOpens a b) :
    kzUnivFun a b j z ∈ Metric.ball (0 : ℂ) 1 := by
  have hz : z.1 ∈ kzDomainSet a b := mem_kzDomainOpens_iff.mp z.2
  have hzb := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp (mem_kzDomainSet_iff.mp hz).1)
  fin_cases j
  · change kzUnivFun a b 0 z ∈ Metric.ball (0 : ℂ) 1
    rw [kzUnivFun_zero]; exact mem_ball_zero_iff.mpr (hzb 0)
  · change kzUnivFun a b 1 z ∈ Metric.ball (0 : ℂ) 1
    rw [kzUnivFun_one]; exact mem_ball_zero_iff.mpr (hzb 1)
  · change kzUnivFun a b 2 z ∈ Metric.ball (0 : ℂ) 1
    rw [kzUnivFun_two]; exact mapsTo_kzThirdMap_unitDisc a b hz

/-! ### Connectedness and hyperbolicity of `kzDomainOpens a b` -/

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzDomainOpens a b` is a connected manifold. -/
theorem connectedSpace_kzDomainOpens {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    ConnectedSpace (kzDomainOpens a b) := by
  have hbij := (Complex.isBiholomorphicOn_iff.mp (isBiholomorphicOn_kzLift_tridiscCSet hα)).2.1
  have himg : kzProj '' tridiscCSet ![a, b, 1] = kzDomainSet a b := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hxw⟩ := hbij.surjOn hw
      have hpx : kzProj w = x := by
        rw [← hxw]; ext i; fin_cases i
        · change kzProj (kzLift a b x) 0 = x 0; rw [kzProj_apply_zero, kzLift_apply_zero]
        · change kzProj (kzLift a b x) 1 = x 1; rw [kzProj_apply_one, kzLift_apply_one]
      exact hpx ▸ hx
    · intro hz
      refine ⟨kzLift a b z, hbij.mapsTo hz, ?_⟩
      ext i; fin_cases i
      · change kzProj (kzLift a b z) 0 = z 0; rw [kzProj_apply_zero, kzLift_apply_zero]
      · change kzProj (kzLift a b z) 1 = z 1; rw [kzProj_apply_one, kzLift_apply_one]
  have hpc : IsPathConnected (kzDomainSet a b) := by
    rw [← himg]
    have hcont : Continuous kzProj := continuous_pi fun i ↦ by
      fin_cases i
      · change Continuous fun p : Fin 3 → ℂ ↦ kzProj p 0
        simpa only [kzProj_apply_zero] using continuous_apply (0 : Fin 3)
      · change Continuous fun p : Fin 3 → ℂ ↦ kzProj p 1
        simpa only [kzProj_apply_one] using continuous_apply (1 : Fin 3)
    exact (isPathConnected_tridiscCSet hα).image' hcont.continuousOn
  exact Subtype.connectedSpace (s := (kzDomainOpens a b : Set (Fin 2 → ℂ)))
    (by rw [coe_kzDomainOpens]; exact hpc.isConnected)

/-- `kzDomainOpens a b` is Kobayashi hyperbolic for all `a b : ℂ`. -/
theorem isKobayashiHyperbolic_kzDomainOpens (a b : ℂ) :
    Complex.IsKobayashiHyperbolic (Fin 2 → ℂ) (kzDomainOpens a b) := by
  rw [Complex.isKobayashiHyperbolic_iff]
  intro z w h0
  have hle : ∀ j : Fin 3, TauCeti.hyperbolicDist (kzUnivFun a b j z) (kzUnivFun a b j w) = 0 :=
    fun j ↦ le_antisymm (ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp (by
      have h1 := (Complex.le_caratheodoryPoincareDist z w (mdifferentiable_kzUnivFun a b j)
        (mapsTo_kzUnivFun_ball a b j)).trans
        (Complex.caratheodoryPoincareDist_le_kobayashiManifoldDist z w)
      exact h1.trans_eq h0))) (TauCeti.hyperbolicDist_nonneg _ _)
  have heq : ∀ j : Fin 2, z.1 j = w.1 j := fun j ↦ by
    let j3 : Fin 3 := ⟨j.1, by omega⟩
    have hj := hle j3
    rw [TauCeti.hyperbolicDist_def, Real.artanh_eq_zero_iff] at hj
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball
      (mapsTo_kzUnivFun_ball a b j3 z) (mapsTo_kzUnivFun_ball a b j3 w)
    have hnn := TauCeti.pseudoHyperbolicExpr_nonneg (kzUnivFun a b j3 z) (kzUnivFun a b j3 w)
    have hzero : TauCeti.pseudoHyperbolicExpr (kzUnivFun a b j3 z) (kzUnivFun a b j3 w) = 0 := by
      rcases hj with h | h | h <;> linarith
    have heq_f := (TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball
      (mapsTo_kzUnivFun_ball a b j3 z) (mapsTo_kzUnivFun_ball a b j3 w)).mp hzero
    fin_cases j
    · simpa [j3] using heq_f
    · simpa [j3] using heq_f
  exact Subtype.ext (funext heq)

/-! ### Exact invariant distances, Kobayashi–Royden metric, and Lempert property -/

private lemma kzLift_mem_tridiscCSet {a b : ℂ} {z : kzDomainOpens a b} :
    kzLift a b z.1 ∈ tridiscCSet ![a, b, 1] := by
  have hz : z.1 ∈ kzDomainSet a b := mem_kzDomainOpens_iff.mp z.2
  refine mem_tridiscCSet_iff.mpr ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr
    fun j ↦ ?_), ?_⟩
  · exact mem_ball_zero_iff.mp (by simpa only [kzUnivFun_def] using mapsTo_kzUnivFun_ball a b j z)
  · rw [cSetPoly_def, kzLift_apply_zero, kzLift_apply_one, kzLift_apply_two]
    have ha0 : (![a, b, (1 : ℂ)] : Fin 3 → ℂ) 0 = a := rfl
    have ha1 : (![a, b, (1 : ℂ)] : Fin 3 → ℂ) 1 = b := rfl
    have ha2 : (![a, b, (1 : ℂ)] : Fin 3 → ℂ) 2 = 1 := rfl
    rw [ha0, ha1, ha2, map_one, one_mul, one_mul]
    have h3 : kzThirdMap a b z.1 * kzDenom a b z.1 = kzNum a b z.1 := by
      rw [kzThirdMap_def]; exact div_mul_cancel₀ _ (kzDenom_ne_zero_of_mem_kzDomainSet hz)
    rw [kzDenom_def, kzNum_def] at h3
    linear_combination -h3

private lemma kzProj_mem_kzDomainSet {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1])
    {w : Fin 3 → ℂ} (hw : w ∈ tridiscCSet ![a, b, 1]) :
    kzProj w ∈ kzDomainSet a b ∧ kzLift a b (kzProj w) = w := by
  obtain ⟨x, hx, hxw⟩ :=
    (Complex.isBiholomorphicOn_iff.mp (isBiholomorphicOn_kzLift_tridiscCSet hα)).2.1.surjOn hw
  have hpx : kzProj w = x := by
    rw [← hxw]; ext i; fin_cases i
    · change kzProj (kzLift a b x) 0 = x 0; rw [kzProj_apply_zero, kzLift_apply_zero]
    · change kzProj (kzLift a b x) 1 = x 1; rw [kzProj_apply_one, kzLift_apply_one]
  exact ⟨hpx ▸ hx, hpx.symm ▸ hxw⟩

/-- Exact 3-map supremum formula for `caratheodoryPoincareDist`, `kobayashiManifoldDist`, and
`lempertFun` on `kzDomainOpens a b`. -/
theorem invariantDists_kzDomainOpens {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1])
    (z w : kzDomainOpens a b) :
    Complex.caratheodoryPoincareDist (Fin 2 → ℂ) (kzDomainOpens a b) z w =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 3 ↦ ENNReal.ofReal (TauCeti.hyperbolicDist
          (kzUnivFun a b j z) (kzUnivFun a b j w))) ∧
    Complex.kobayashiManifoldDist (Fin 2 → ℂ) (kzDomainOpens a b) z w =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 3 ↦ ENNReal.ofReal (TauCeti.hyperbolicDist
          (kzUnivFun a b j z) (kzUnivFun a b j w))) ∧
    Complex.lempertFun (Fin 2 → ℂ) (kzDomainOpens a b) z w =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 3 ↦ ENNReal.ofReal (TauCeti.hyperbolicDist
          (kzUnivFun a b j z) (kzUnivFun a b j w))) := by
  let S : ℝ≥0∞ := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin 3 ↦ ENNReal.ofReal (TauCeti.hyperbolicDist
      (kzUnivFun a b j z) (kzUnivFun a b j w)))
  have hlow : S ≤ Complex.caratheodoryPoincareDist (Fin 2 → ℂ) (kzDomainOpens a b) z w :=
    Finset.sup'_le _ _ fun j _ ↦ Complex.le_caratheodoryPoincareDist z w
      (mdifferentiable_kzUnivFun a b j) (mapsTo_kzUnivFun_ball a b j)
  have hupp : Complex.lempertFun (Fin 2 → ℂ) (kzDomainOpens a b) z w ≤ S := by
    by_cases hzw : z = w
    · subst hzw; rw [Complex.lempertFun_self]; exact bot_le
    · let p := kzLift a b z.1; let q := kzLift a b w.1
      have hp : p ∈ tridiscCSet ![a, b, 1] := kzLift_mem_tridiscCSet
      have hq : q ∈ tridiscCSet ![a, b, 1] := kzLift_mem_tridiscCSet
      have hp_b : p ∈ Metric.ball (0 : Fin 3 → ℂ) 1 := (mem_tridiscCSet_iff.mp hp).1
      have hq_b : q ∈ Metric.ball (0 : Fin 3 → ℂ) 1 := (mem_tridiscCSet_iff.mp hq).1
      let u : Fin 3 → ℂ := Complex.polydiscMoebius p q
      have hu_b : u ∈ Metric.ball (0 : Fin 3 → ℂ) 1 :=
        Complex.mapsTo_polydiscMoebius_ball hp_b hq_b
      have hneg_u : Complex.polydiscMoebius (-p) u = q :=
        Complex.polydiscMoebius_neg_apply hp_b hq_b
      have hu : u ∈ tridiscCSet (cSetMobiusCoeff ![a, b, 1] p) :=
        (polydiscMoebius_neg_mem_tridiscCSet_iff hp hu_b).mp (hneg_u ▸ hq)
      have hu0 : u ≠ 0 := fun h0 ↦ hzw <| by
        have hqp : q = p := by
          rw [← hneg_u, h0]; ext j; simp [Complex.polydiscMoebius_apply]
        exact Subtype.ext (by
          ext i; fin_cases i
          · change z.1 0 = w.1 0
            exact (kzLift_apply_zero a b z.1).symm.trans
              ((congrFun hqp.symm 0).trans (kzLift_apply_zero a b w.1))
          · change z.1 1 = w.1 1
            exact (kzLift_apply_one a b z.1).symm.trans
              ((congrFun hqp.symm 1).trans (kzLift_apply_one a b w.1)))
      obtain ⟨φ₀, hφ₀_diff, hφ₀_maps, hφ₀0, hφ₀u⟩ := exists_holomorphicDisc_tridiscCSet_through
        (formsTriangleSides_cSetMobiusCoeff hα hp) hu hu0
      let ψ : ℂ → Fin 3 → ℂ := fun ζ ↦ Complex.polydiscMoebius (-p) (φ₀ ζ)
      have hp_neg_b : -p ∈ Metric.ball (0 : Fin 3 → ℂ) 1 := by
        simpa only [mem_ball_zero_iff, norm_neg] using hp_b
      have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
        (Complex.differentiableOn_polydiscMoebius_ball hp_neg_b).comp hφ₀_diff
          fun ζ hζ ↦ (mem_tridiscCSet_iff.mp (hφ₀_maps hζ)).1
      have hψ_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ψ ζ ∈ tridiscCSet ![a, b, 1] := fun ζ hζ ↦
        (polydiscMoebius_neg_mem_tridiscCSet_iff hp
          (mem_tridiscCSet_iff.mp (hφ₀_maps hζ)).1).mpr (hφ₀_maps hζ)
      let g : ℂ → Fin 2 → ℂ := fun ζ ↦ kzProj (ψ ζ)
      have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
        rw [differentiableOn_pi]; intro i; fin_cases i
        · change DifferentiableOn ℂ (fun ζ ↦ g ζ 0) (Metric.ball (0 : ℂ) 1)
          rw [show (fun ζ ↦ g ζ 0) = fun ζ ↦ ψ ζ 0 from funext fun ζ ↦ kzProj_apply_zero _]
          exact differentiableOn_pi.mp hψ_diff 0
        · change DifferentiableOn ℂ (fun ζ ↦ g ζ 1) (Metric.ball (0 : ℂ) 1)
          rw [show (fun ζ ↦ g ζ 1) = fun ζ ↦ ψ ζ 1 from funext fun ζ ↦ kzProj_apply_one _]
          exact differentiableOn_pi.mp hψ_diff 1
      have hg_maps : ∀ ζ : ℂ, ‖ζ‖ < 1 → g ζ ∈ kzDomainOpens a b := fun ζ hζ ↦
        mem_kzDomainOpens_iff.mpr
          (kzProj_mem_kzDomainSet hα (hψ_maps ζ (mem_ball_zero_iff.mpr hζ))).1
      obtain ⟨φ, hφ_disc, hφ_eq⟩ := Complex.exists_holomorphicDisc_lift_opens
        (U := kzDomainOpens a b) ⟨0, mem_kzDomainOpens_iff.mpr (zero_mem_kzDomainSet a b)⟩
        hg_diff hg_maps
      have hφ0 : φ 0 = z := Subtype.ext <| by
        rw [hφ_eq 0 (by simp)]
        ext i
        have hψ0 : ψ 0 = p := by
          dsimp only [ψ]; rw [hφ₀0]; ext j; simp [Complex.polydiscMoebius_apply]
        change kzProj (ψ 0) i = z.1 i; rw [hψ0]
        fin_cases i
        · change kzProj p 0 = z.1 0; rw [kzProj_apply_zero]; exact kzLift_apply_zero a b z.1
        · change kzProj p 1 = z.1 1; rw [kzProj_apply_one]; exact kzLift_apply_one a b z.1
      have hr_ball : (‖u‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, norm_norm]; exact mem_ball_zero_iff.mp hu_b
      have hφr : φ (‖u‖ : ℂ) = w := Subtype.ext <| by
        rw [hφ_eq (‖u‖ : ℂ) (mem_ball_zero_iff.mp hr_ball)]
        have hψr : ψ (‖u‖ : ℂ) = q := by dsimp only [ψ]; rw [hφ₀u]; exact hneg_u
        ext i; change kzProj (ψ (‖u‖ : ℂ)) i = w.1 i; rw [hψr]
        fin_cases i
        · change kzProj q 0 = w.1 0; rw [kzProj_apply_zero]; exact kzLift_apply_zero a b w.1
        · change kzProj q 1 = w.1 1; rw [kzProj_apply_one]; exact kzLift_apply_one a b w.1
      have hlem := Complex.lempertFun_le hφ_disc (mem_ball_self zero_lt_one) hr_ball
      rw [hφ0, hφr, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right,
        Complex.norm_real, norm_norm] at hlem
      obtain ⟨j₀, _, hj₀⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image (fun j ↦ ‖u j‖)
        Finset.univ_nonempty
      have hu_norm : ‖u‖ = ‖u j₀‖ := le_antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hj₀ j (Finset.mem_univ j))
        (norm_le_pi_norm u j₀)
      have hj₀_dist : Real.artanh ‖u‖ =
          TauCeti.hyperbolicDist (kzUnivFun a b j₀ z) (kzUnivFun a b j₀ w) := by
        rw [hu_norm, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def]
        congr 1; dsimp only [u]
        rw [Complex.polydiscMoebius_apply, TauCeti.pseudoHyperbolicExpr_def, kzUnivFun_def,
          kzUnivFun_def]
      rw [hj₀_dist] at hlem
      exact hlem.trans (Finset.le_sup' (fun j ↦ ENNReal.ofReal (TauCeti.hyperbolicDist
        (kzUnivFun a b j z) (kzUnivFun a b j w))) (Finset.mem_univ j₀))
  have hck := Complex.caratheodoryPoincareDist_le_kobayashiManifoldDist (E := Fin 2 → ℂ) z w
  have hkl := Complex.kobayashiManifoldDist_le_lempertFun (E := Fin 2 → ℂ) z w
  exact ⟨le_antisymm (hck.trans (hkl.trans hupp)) hlow,
    le_antisymm (hkl.trans hupp) (hlow.trans hck),
    le_antisymm hupp (hlow.trans (hck.trans hkl))⟩

private lemma hasDerivAt_moebius_at_self {a : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (fun y ↦ (y - a) / (1 - starRingEnd ℂ a * y))
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ))⁻¹ a := by
  have hden : 1 - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  have hd := ((hasDerivAt_id a).sub_const a).div
    ((hasDerivAt_const a (1 : ℂ)).sub ((hasDerivAt_id a).const_mul (starRingEnd ℂ a))) hden
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change (1 * (1 - starRingEnd ℂ a * a) - (a - a) * (0 - starRingEnd ℂ a * 1)) /
      (1 - starRingEnd ℂ a * a) ^ 2 = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ))⁻¹
  conv_lhs =>
    rw [sub_self, zero_mul, sub_zero, one_mul, sq, div_mul_cancel_left₀ hden, mul_comm,
      Complex.mul_conj']
  push_cast; rfl

private lemma hasDerivAt_neg_moebius_at_zero (a : ℂ) :
    HasDerivAt (fun y ↦ (y + a) / (1 + starRingEnd ℂ a * y)) (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) 0 := by
  have hden : 1 + starRingEnd ℂ a * 0 ≠ 0 := by simp
  have hd := ((hasDerivAt_id (0 : ℂ)).add_const a).div
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ a)))
    hden
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change (1 * (1 + starRingEnd ℂ a * 0) - (0 + a) * (0 + starRingEnd ℂ a * 1)) /
      (1 + starRingEnd ℂ a * 0) ^ 2 = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ))
  conv_lhs =>
    simp only [mul_zero, add_zero, zero_add, mul_one, one_pow, div_one, Complex.mul_conj']
  push_cast; rfl

private lemma fderiv_cSetPoly_zero (β : Fin 3 → ℂ) :
    HasFDerivAt (cSetPoly β) ((ContinuousLinearMap.proj (R := ℂ) 0).smulRight (β 0) +
      (ContinuousLinearMap.proj (R := ℂ) 1).smulRight (β 1) +
      (ContinuousLinearMap.proj (R := ℂ) 2).smulRight (β 2)) 0 := by
  have hid : cSetPoly β = fun z ↦
      (β 0 * z 0 + β 1 * z 1 + β 2 * z 2) - (starRingEnd ℂ (β 0) * z 1 * z 2 +
        starRingEnd ℂ (β 1) * z 0 * z 2 + starRingEnd ℂ (β 2) * z 0 * z 1) :=
    funext (cSetPoly_def β)
  rw [hid]
  let p : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ := fun j ↦ ContinuousLinearMap.proj (R := ℂ) j
  have hp : ∀ j : Fin 3, HasFDerivAt (fun z : Fin 3 → ℂ ↦ z j) (p j) 0 :=
    fun j ↦ (p j).hasFDerivAt
  have hquad : ∀ (c : ℂ) (i j : Fin 3),
      HasFDerivAt (fun z : Fin 3 → ℂ ↦ c * z i * z j) 0 0 := fun c i j ↦ by
    have h1 := ((hp i).const_mul c).fun_mul (hp j)
    simpa using h1
  have hlin := (((hp 0).const_mul (β 0)).fun_add ((hp 1).const_mul (β 1))).fun_add
    ((hp 2).const_mul (β 2))
  have hsub := hlin.fun_sub (((hquad (starRingEnd ℂ (β 0)) 1 2).fun_add
    (hquad (starRingEnd ℂ (β 1)) 0 2)).fun_add (hquad (starRingEnd ℂ (β 2)) 0 1))
  exact hsub.congr_fderiv (by ext v; simp [p, mul_comm])

private lemma mvfderiv_kzUnivFun_eq {a b : ℂ} (j : Fin 3) (z : kzDomainOpens a b)
    (X : TangentSpace 𝓘(ℂ, Fin 2 → ℂ) z) :
    mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X =
      fderiv ℂ (fun x : Fin 2 → ℂ ↦ kzLift a b x j) z.1
        (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z X) := by
  have heq : kzUnivFun a b j = (fun x : Fin 2 → ℂ ↦ kzLift a b x j) ∘ Subtype.val :=
    funext fun x ↦ kzUnivFun_def a b j x
  rw [heq]
  have h1 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℂ) (kzLift a b z.1 j))
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℂ, ℂ))
      (J := 𝓘(ℂ, Fin 2 → ℂ)) (f := fun x : Fin 2 → ℂ ↦ kzLift a b x j) (x := z) X)
  have h1' : (NormedSpace.fromTangentSpace (𝕜 := ℂ) (kzLift a b z.1 j))
      (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) (fun x : Fin 2 → ℂ ↦ kzLift a b x j) z.1
        (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z X)) =
      mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (fun x : Fin 2 → ℂ ↦ kzLift a b x j) z.1
        (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z X) := rfl
  exact h1.trans (h1'.trans (by rw [mvfderiv_eq_fderiv]; rfl))

/-- Exact 3-map supremum formula for `caratheodoryReiffen` and `kobayashiRoyden` on
`kzDomainOpens a b`. -/
theorem invariantMetrics_kzDomainOpens {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1])
    (z : kzDomainOpens a b) (X : TangentSpace 𝓘(ℂ, Fin 2 → ℂ) z) :
    TauCeti.caratheodoryReiffen (Fin 2 → ℂ) (kzDomainOpens a b) z X =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X‖ / (1 - ‖kzUnivFun a b j z‖ ^ 2)) ∧
    Complex.kobayashiRoyden (Fin 2 → ℂ) (kzDomainOpens a b) z X =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X‖ / (1 - ‖kzUnivFun a b j z‖ ^ 2)) := by
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦
    ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X‖ / (1 - ‖kzUnivFun a b j z‖ ^ 2))
  have hlow : S ≤ TauCeti.caratheodoryReiffen (Fin 2 → ℂ) (kzDomainOpens a b) z X := by
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    let F : kzDomainOpens a b → ℂ := kzUnivFun a b j
    let pF := F z
    have hpF : ‖pF‖ < 1 := mem_ball_zero_iff.mp (mapsTo_kzUnivFun_ball a b j z)
    let Mf : kzDomainOpens a b → ℂ := fun x ↦ (F x - pF) / (1 - starRingEnd ℂ pF * F x)
    have hMf_diff : MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) Mf := fun x ↦ by
      have hx := mem_ball_zero_iff.mp (mapsTo_kzUnivFun_ball a b j x)
      have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hx.le hpF
      exact ((mdifferentiable_kzUnivFun a b j x).sub (mdifferentiableAt_const)).div
        ((mdifferentiableAt_const).sub ((mdifferentiableAt_const).mul
          (mdifferentiable_kzUnivFun a b j x))) hden
    have hMf_maps : ∀ x : kzDomainOpens a b, Mf x ∈ Metric.ball (0 : ℂ) 1 := fun x ↦
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hpF (mapsTo_kzUnivFun_ball a b j x)
    have hMf_z : Mf z = 0 := by simp [Mf, pF]
    have hle := TauCeti.le_caratheodoryReiffen z X hMf_diff hMf_maps hMf_z
    have hd := (hasDerivAt_moebius_at_self hpF).differentiableAt.mdifferentiableAt
    have hch := mvfderiv_comp_apply z hd (mdifferentiable_kzUnivFun a b j z) X
    change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) _ z X‖ ≤ _ at hle
    rw [show Mf = (fun y ↦ (y - pF) / (1 - starRingEnd ℂ pF * y)) ∘ F from rfl, hch,
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      (hasDerivAt_moebius_at_self hpF).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (one_sub_sq_norm_pos_of_norm_lt_one hpF).le,
      ← div_eq_mul_inv] at hle
    exact hle
  have hupp : Complex.kobayashiRoyden (Fin 2 → ℂ) (kzDomainOpens a b) z X ≤ S := by
    let v : Fin 2 → ℂ := tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z X
    by_cases hv : v = 0
    · have hX0 : X = 0 := (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z).injective (by simpa [v])
      rw [hX0, Complex.kobayashiRoyden_zero_vec]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) (div_nonneg (norm_nonneg _)
        (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp
          (mapsTo_kzUnivFun_ball a b 0 z))).le)
    · let p : Fin 3 → ℂ := kzLift a b z.1
      have hp : p ∈ tridiscCSet ![a, b, 1] := kzLift_mem_tridiscCSet
      have hp_b : p ∈ Metric.ball (0 : Fin 3 → ℂ) 1 := (mem_tridiscCSet_iff.mp hp).1
      have hL_diff : DifferentiableAt ℂ (kzLift a b) z.1 := by
        rw [differentiableAt_pi]; intro j
        change DifferentiableAt ℂ (fun x ↦ kzLift a b x j) z.1
        fin_cases j
        · change DifferentiableAt ℂ (fun x : Fin 2 → ℂ ↦ kzLift a b x 0) z.1
          rw [show (fun x : Fin 2 → ℂ ↦ kzLift a b x 0) = fun x ↦ x 0 from
            funext fun x ↦ kzLift_apply_zero a b x]
          exact (differentiable_apply (0 : Fin 2)).differentiableAt
        · change DifferentiableAt ℂ (fun x : Fin 2 → ℂ ↦ kzLift a b x 1) z.1
          rw [show (fun x : Fin 2 → ℂ ↦ kzLift a b x 1) = fun x ↦ x 1 from
            funext fun x ↦ kzLift_apply_one a b x]
          exact (differentiable_apply (1 : Fin 2)).differentiableAt
        · change DifferentiableAt ℂ (fun x : Fin 2 → ℂ ↦ kzLift a b x 2) z.1
          rw [show (fun x : Fin 2 → ℂ ↦ kzLift a b x 2) = kzThirdMap a b from
            funext fun x ↦ kzLift_apply_two a b x]
          exact (differentiableOn_kzThirdMap a b).differentiableAt
            ((isOpen_kzDomainSet a b).mem_nhds (mem_kzDomainOpens_iff.mp z.2))
      let Φ : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun x ↦ Complex.polydiscMoebius p (kzLift a b x)
      have hM_diff : DifferentiableAt ℂ (Complex.polydiscMoebius p) p :=
        (Complex.differentiableOn_polydiscMoebius_ball hp_b).differentiableAt
          (isOpen_ball.mem_nhds hp_b)
      have hΦ_diff : DifferentiableAt ℂ Φ z.1 := hM_diff.comp z.1 hL_diff
      let w_tan : Fin 3 → ℂ := fderiv ℂ Φ z.1 v
      have hw_coord : ∀ j : Fin 3, w_tan j = ((1 - ‖p j‖ ^ 2 : ℝ) : ℂ)⁻¹ *
          mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X := fun j ↦ by
        have h1 : fderiv ℂ (fun x ↦ Φ x j) z.1 v = w_tan j := by
          have := fderiv_pi (𝕜 := ℂ) (x := z.1) fun i ↦ (differentiableAt_pi.mp hΦ_diff i)
          exact congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ) ↦ L v j) this.symm
        have hpj : ‖p j‖ < 1 :=
          (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hp_b) j
        have hΦj : (fun x ↦ Φ x j) = (fun y ↦ (y - p j) / (1 - starRingEnd ℂ (p j) * y)) ∘
            (fun x ↦ kzLift a b x j) := funext fun x ↦ Complex.polydiscMoebius_apply _ _ _
        have hch := (hasDerivAt_moebius_at_self hpj).hasFDerivAt.comp z.1
          (differentiableAt_pi.mp hL_diff j).hasFDerivAt
        have h2 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ ↦ L v) hch.fderiv
        rw [← hΦj] at h2
        rw [← h1, h2, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mvfderiv_kzUnivFun_eq, mul_comm]
      have hw_norm : ∀ j : Fin 3,
          ‖w_tan j‖ = ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X‖ /
            (1 - ‖kzUnivFun a b j z‖ ^ 2) := fun j ↦ by
        have hpj := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hp_b) j
        have heq : kzUnivFun a b j z = p j := kzUnivFun_def a b j z
        rw [heq, hw_coord j, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (one_sub_sq_norm_pos_of_norm_lt_one hpj).le, inv_mul_eq_div]
      have hS_eq : ‖w_tan‖ = S := by
        obtain ⟨j₀, _, hj₀⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image (fun j ↦ ‖w_tan j‖)
          Finset.univ_nonempty
        have hw0 : ‖w_tan‖ = ‖w_tan j₀‖ := le_antisymm
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hj₀ j (Finset.mem_univ j))
          (norm_le_pi_norm w_tan j₀)
        rw [hw0, hw_norm j₀]
        exact le_antisymm (Finset.le_sup' (fun j : Fin 3 ↦
          ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X‖ / (1 - ‖kzUnivFun a b j z‖ ^ 2))
          (Finset.mem_univ j₀)) (Finset.sup'_le _ _ fun j _ ↦ by
            rw [← hw_norm j, ← hw_norm j₀]; exact hj₀ j (Finset.mem_univ j))
      have hw_ne : w_tan ≠ 0 := fun h0 ↦ hv <| by
        ext i; fin_cases i
        · change v 0 = 0
          have hi : w_tan 0 = 0 := congrFun h0 0
          rw [hw_coord 0, mvfderiv_kzUnivFun_eq,
            show (fun x : Fin 2 → ℂ ↦ kzLift a b x 0) =
                (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ ↦ ℂ) 0) from
              funext fun x ↦ kzLift_apply_zero a b x,
            ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply] at hi
          have hp0 := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hp_b) 0
          exact (mul_eq_zero.mp hi).resolve_left
            (inv_ne_zero (Complex.ofReal_ne_zero.mpr (one_sub_sq_norm_pos_of_norm_lt_one hp0).ne'))
        · change v 1 = 0
          have hi : w_tan 1 = 0 := congrFun h0 1
          rw [hw_coord 1, mvfderiv_kzUnivFun_eq,
            show (fun x : Fin 2 → ℂ ↦ kzLift a b x 1) =
                (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ ↦ ℂ) 1) from
              funext fun x ↦ kzLift_apply_one a b x,
            ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply] at hi
          have hp1 := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hp_b) 1
          exact (mul_eq_zero.mp hi).resolve_left
            (inv_ne_zero (Complex.ofReal_ne_zero.mpr (one_sub_sq_norm_pos_of_norm_lt_one hp1).ne'))
      let β : Fin 3 → ℂ := cSetMobiusCoeff ![a, b, 1] p
      have htan : β 0 * w_tan 0 + β 1 * w_tan 1 + β 2 * w_tan 2 = 0 := by
        have hΦ0 : Φ z.1 = 0 := Complex.polydiscMoebius_self p
        have hev : (fun x ↦ cSetPoly β (Φ x)) =ᶠ[𝓝 z.1] 0 := by
          filter_upwards [(isOpen_kzDomainSet a b).mem_nhds (mem_kzDomainOpens_iff.mp z.2)]
            with x hx
          have hlx : kzLift a b x ∈ tridiscCSet ![a, b, 1] :=
            kzLift_mem_tridiscCSet (z := ⟨x, mem_kzDomainOpens_iff.mpr hx⟩)
          have hlx_b := (mem_tridiscCSet_iff.mp hlx).1
          have hpx : Φ x ∈ tridiscCSet β := by
            have hmb := Complex.mapsTo_polydiscMoebius_ball hp_b hlx_b
            exact (polydiscMoebius_neg_mem_tridiscCSet_iff hp hmb).mp <| by
              rwa [Complex.polydiscMoebius_neg_apply hp_b hlx_b]
          exact (mem_tridiscCSet_iff.mp hpx).2
        have hfc : HasFDerivAt (cSetPoly β) ((ContinuousLinearMap.proj (R := ℂ) 0).smulRight (β 0) +
            (ContinuousLinearMap.proj (R := ℂ) 1).smulRight (β 1) +
            (ContinuousLinearMap.proj (R := ℂ) 2).smulRight (β 2)) (Φ z.1) := by
          rw [hΦ0]; exact fderiv_cSetPoly_zero β
        have hdf := hfc.comp z.1 hΦ_diff.hasFDerivAt
        have hdz := (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) z.1).congr_of_eventuallyEq hev
        have huniq := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ ↦ L v) (hdf.unique hdz)
        simpa [w_tan, mul_comm] using huniq
      let r : ℝ := ‖w_tan‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hw_ne
      let u : Fin 3 → ℂ := (r : ℂ)⁻¹ • w_tan
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ hr_pos.ne']
      have hu_tan : β 0 * u 0 + β 1 * u 1 + β 2 * u 2 = 0 := by
        dsimp only [u, Pi.smul_apply, smul_eq_mul]
        calc β 0 * ((r : ℂ)⁻¹ * w_tan 0) + β 1 * ((r : ℂ)⁻¹ * w_tan 1) +
              β 2 * ((r : ℂ)⁻¹ * w_tan 2)
            = (r : ℂ)⁻¹ * (β 0 * w_tan 0 + β 1 * w_tan 1 + β 2 * w_tan 2) := by ring
          _ = 0 := by rw [htan, mul_zero]
      obtain ⟨φ₀, hφ₀_diff, hφ₀_maps, hφ₀0, hφ₀_deriv⟩ :=
        exists_holomorphicDisc_tridiscCSet_deriv (formsTriangleSides_cSetMobiusCoeff hα hp)
          hu_norm hu_tan
      let ψ : ℂ → Fin 3 → ℂ := fun ζ ↦ Complex.polydiscMoebius (-p) (φ₀ ζ)
      have hp_neg_b : -p ∈ Metric.ball (0 : Fin 3 → ℂ) 1 := by
        simpa only [mem_ball_zero_iff, norm_neg] using hp_b
      have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
        (Complex.differentiableOn_polydiscMoebius_ball hp_neg_b).comp hφ₀_diff
          fun ζ hζ ↦ (mem_tridiscCSet_iff.mp (hφ₀_maps hζ)).1
      have hψ_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ψ ζ ∈ tridiscCSet ![a, b, 1] := fun ζ hζ ↦
        (polydiscMoebius_neg_mem_tridiscCSet_iff hp
          (mem_tridiscCSet_iff.mp (hφ₀_maps hζ)).1).mpr (hφ₀_maps hζ)
      let g : ℂ → Fin 2 → ℂ := fun ζ ↦ kzProj (ψ ζ)
      have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
        rw [differentiableOn_pi]; intro i; fin_cases i
        · change DifferentiableOn ℂ (fun ζ ↦ g ζ 0) (Metric.ball (0 : ℂ) 1)
          rw [show (fun ζ ↦ g ζ 0) = fun ζ ↦ ψ ζ 0 from funext fun ζ ↦ kzProj_apply_zero _]
          exact differentiableOn_pi.mp hψ_diff 0
        · change DifferentiableOn ℂ (fun ζ ↦ g ζ 1) (Metric.ball (0 : ℂ) 1)
          rw [show (fun ζ ↦ g ζ 1) = fun ζ ↦ ψ ζ 1 from funext fun ζ ↦ kzProj_apply_one _]
          exact differentiableOn_pi.mp hψ_diff 1
      have hg_maps : ∀ ζ : ℂ, ‖ζ‖ < 1 → g ζ ∈ kzDomainOpens a b := fun ζ hζ ↦
        mem_kzDomainOpens_iff.mpr
          (kzProj_mem_kzDomainSet hα (hψ_maps ζ (mem_ball_zero_iff.mpr hζ))).1
      obtain ⟨φ, hφ_disc, hφ_eq, hφ_deriv⟩ := Complex.exists_holomorphicDisc_lift_opens_deriv
        (U := kzDomainOpens a b) ⟨0, mem_kzDomainOpens_iff.mpr (zero_mem_kzDomainSet a b)⟩
        hg_diff hg_maps
      have hφ0 : φ 0 = z := Subtype.ext <| by
        rw [hφ_eq 0 (by simp)]
        ext i
        have hψ0 : ψ 0 = p := by
          dsimp only [ψ]; rw [hφ₀0]; ext j; simp [Complex.polydiscMoebius_apply]
        change kzProj (ψ 0) i = z.1 i; rw [hψ0]
        fin_cases i
        · change kzProj p 0 = z.1 0; rw [kzProj_apply_zero]; exact kzLift_apply_zero a b z.1
        · change kzProj p 1 = z.1 1; rw [kzProj_apply_one]; exact kzLift_apply_one a b z.1
      have hg_deriv : deriv g 0 = (r : ℂ)⁻¹ • v := by
        have hdg : HasDerivAt g ((r : ℂ)⁻¹ • v) 0 := by
          rw [hasDerivAt_iff_hasFDerivAt,
            show ContinuousLinearMap.toSpanSingleton ℂ ((r : ℂ)⁻¹ • v) =
              ContinuousLinearMap.pi fun i : Fin 2 ↦
                ContinuousLinearMap.toSpanSingleton ℂ (((r : ℂ)⁻¹ • v) i) from
              ContinuousLinearMap.ext fun x ↦ funext fun i ↦ by simp]
          refine hasFDerivAt_pi.mpr fun i ↦ ?_
          have hcoord : ∀ (j3 : Fin 3)
              (hl : (fun x : Fin 2 → ℂ ↦ kzLift a b x j3) =
                (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ ↦ ℂ) i))
              (hg_c : (fun ζ ↦ g ζ i) = fun ζ ↦ ψ ζ j3),
              HasFDerivAt (fun ζ ↦ g ζ i)
                (ContinuousLinearMap.toSpanSingleton ℂ (((r : ℂ)⁻¹ • v) i)) 0 := by
            intro j3 hl hg_c
            have hci : HasDerivAt (fun ζ ↦ φ₀ ζ j3) (u j3) 0 := by
              simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
                (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ ↦ ℂ)
                  j3).hasFDerivAt.comp_hasDerivAt 0 hφ₀_deriv
            have hmi := (hasDerivAt_neg_moebius_at_zero (p j3)).comp_of_eq 0 hci
              (congrFun hφ₀0 j3).symm
            have hgi_eq : (fun ζ ↦ g ζ i) = fun ζ ↦
                (φ₀ ζ j3 + p j3) / (1 + starRingEnd ℂ (p j3) * φ₀ ζ j3) := by
              ext ζ; rw [congrFun hg_c ζ]
              simp only [ψ, Complex.polydiscMoebius_apply, Pi.neg_apply, sub_neg_eq_add, map_neg,
                neg_mul]
            have hwj := hw_coord j3
            rw [mvfderiv_kzUnivFun_eq, hl, ContinuousLinearMap.fderiv,
              ContinuousLinearMap.proj_apply] at hwj
            have hpj := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hp_b) j3
            have hden_ne : ((1 - ‖p j3‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (one_sub_sq_norm_pos_of_norm_lt_one hpj).ne'
            have hcoeff : ((1 - ‖p j3‖ ^ 2 : ℝ) : ℂ) * u j3 = ((r : ℂ)⁻¹ • v) i := by
              dsimp only [u, Pi.smul_apply, smul_eq_mul]
              rw [hwj, mul_left_comm ((1 - ‖p j3‖ ^ 2 : ℝ) : ℂ), mul_inv_cancel_left₀ hden_ne]
            have hmi' : HasDerivAt (fun ζ ↦ g ζ i) (((r : ℂ)⁻¹ • v) i) 0 := by
              rw [← hcoeff]
              exact hmi.congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun ζ ↦ congrFun hgi_eq ζ)
            exact hmi'.hasFDerivAt
          fin_cases i
          · exact hcoord 0 (funext fun x ↦ kzLift_apply_zero a b x)
              (funext fun ζ ↦ kzProj_apply_zero _)
          · exact hcoord 1 (funext fun x ↦ kzLift_apply_one a b x)
              (funext fun ζ ↦ kzProj_apply_one _)
        exact hdg.deriv
      have hα_eq : (r : ℂ) • tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) (φ 0)
          (Complex.holomorphicDiscDeriv (Fin 2 → ℂ) (kzDomainOpens a b) φ) = v := by
        rw [hφ_deriv, hg_deriv, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          one_smul]
      have hle := Complex.kobayashiRoyden_le hφ_disc hφ0 hα_eq
      change Complex.kobayashiRoyden (Fin 2 → ℂ) (kzDomainOpens a b) z X ≤ ‖(r : ℂ)‖ at hle
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hle
      change Complex.kobayashiRoyden (Fin 2 → ℂ) (kzDomainOpens a b) z X ≤ ‖w_tan‖ at hle
      rwa [hS_eq] at hle
  have hle_γ_κ := Complex.caratheodoryReiffen_le_kobayashiRoyden z X
  exact ⟨le_antisymm (hle_γ_κ.trans hupp) hlow, le_antisymm hupp (hlow.trans hle_γ_κ)⟩

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzDomainOpens a b` is a Lempert manifold. -/
theorem isLempertManifold_kzDomainOpens {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    Complex.IsLempertManifold (Fin 2 → ℂ) (kzDomainOpens a b) := by
  rw [Complex.isLempertManifold_iff]
  refine ⟨isTautManifold_kzDomainOpens hα, fun z w ↦ ?_, fun z X ↦ ?_⟩
  · obtain ⟨hc, hk, hl⟩ := invariantDists_kzDomainOpens hα z w
    exact ⟨hl.trans hk.symm, hk.trans hc.symm⟩
  · obtain ⟨hγ, hκ⟩ := invariantMetrics_kzDomainOpens hα z X
    exact hκ.trans hγ.symm

/-! ### `kzUniversalSet a b` is a minimal Carathéodory universal set of cardinality `3` -/

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzUniversalSet a b` is a Carathéodory universal set
for `kzDomainOpens a b`. -/
theorem isCaratheodoryUniversalSet_kzUniversalSet {a b : ℂ}
    (hα : FormsTriangleSides ![a, b, 1]) :
    IsCaratheodoryUniversalSet (Fin 2 → ℂ) (kzDomainOpens a b) (kzUniversalSet a b) := by
  rw [isCaratheodoryUniversalSet_iff]
  refine ⟨?_, fun z w ↦ ?_, fun z X ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩; exact ⟨mdifferentiable_kzUnivFun a b j, mapsTo_kzUnivFun_ball a b j⟩
  · rw [(invariantDists_kzDomainOpens hα z w).1]
    have hset : {d : ℝ≥0∞ | ∃ F ∈ kzUniversalSet a b,
        d = ENNReal.ofReal (TauCeti.hyperbolicDist (F z) (F w))} =
        Set.range fun j : Fin 3 ↦
          ENNReal.ofReal (TauCeti.hyperbolicDist (kzUnivFun a b j z) (kzUnivFun a b j w)) := by
      ext d; constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [hset]
    exact le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ le_sSup ⟨j, rfl⟩)
      (sSup_le <| by
        rintro _ ⟨j, rfl⟩
        exact Finset.le_sup' (f := fun j : Fin 3 ↦
          ENNReal.ofReal (TauCeti.hyperbolicDist (kzUnivFun a b j z) (kzUnivFun a b j w)))
          (Finset.mem_univ j))
  · rw [(invariantMetrics_kzDomainOpens hα z X).1]
    have hset : {r : ℝ | ∃ F ∈ kzUniversalSet a b,
        r = ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) F z X‖ / (1 - ‖F z‖ ^ 2)} =
        Set.range fun j : Fin 3 ↦
          ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X‖ / (1 - ‖kzUnivFun a b j z‖ ^ 2) := by
      ext r; constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [hset]
    let f : Fin 3 → ℝ := fun j ↦
      ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z X‖ / (1 - ‖kzUnivFun a b j z‖ ^ 2)
    have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
    exact le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ le_csSup hbdd ⟨j, rfl⟩)
      (csSup_le (Set.range_nonempty f) <| by
        rintro _ ⟨j, rfl⟩; exact Finset.le_sup' f (Finset.mem_univ j))

private lemma mvfderiv_kzUnivFun_at_zero (a b : ℂ) (v : Fin 2 → ℂ) :
    let z₀ : kzDomainOpens a b := ⟨0, mem_kzDomainOpens_iff.mpr (zero_mem_kzDomainSet a b)⟩
    let X := (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀).symm v
    mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 0) z₀ X = v 0 ∧
    mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 1) z₀ X = v 1 ∧
    mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 2) z₀ X = -(a * v 0 + b * v 1) := by
  intro z₀ X
  have hv : tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀ X = v := by simp [X]
  refine ⟨?_, ?_, ?_⟩
  · rw [mvfderiv_kzUnivFun_eq, hv,
      show (fun x : Fin 2 → ℂ ↦ kzLift a b x 0) =
          (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ ↦ ℂ) 0) from
        funext fun x ↦ kzLift_apply_zero a b x,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
  · rw [mvfderiv_kzUnivFun_eq, hv,
      show (fun x : Fin 2 → ℂ ↦ kzLift a b x 1) =
          (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ ↦ ℂ) 1) from
        funext fun x ↦ kzLift_apply_one a b x,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
  · rw [mvfderiv_kzUnivFun_eq, hv,
      show (fun x : Fin 2 → ℂ ↦ kzLift a b x 2) = kzThirdMap a b from
        funext fun x ↦ kzLift_apply_two a b x]
    let L : (Fin 2 → ℂ) →L[ℂ] ℂ :=
      a • ContinuousLinearMap.proj (R := ℂ) 0 + b • ContinuousLinearMap.proj (R := ℂ) 1
    have hnum : HasFDerivAt (kzNum a b) L 0 := by
      have hid : kzNum a b = fun x ↦ a * x 0 + b * x 1 - x 0 * x 1 := funext (kzNum_def a b)
      rw [hid]
      let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) 0
      let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) 1
      have hp0 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 0) p0 0 := p0.hasFDerivAt
      have hp1 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 1) p1 0 := p1.hasFDerivAt
      have h1 := ((hp0.const_mul a).fun_add (hp1.const_mul b)).fun_sub (hp0.fun_mul hp1)
      exact h1.congr_fderiv (by ext w; simp [L, p0, p1])
    have hden_diff : DifferentiableAt ℂ (kzDenom a b) 0 := by
      rw [show kzDenom a b = fun x ↦ starRingEnd ℂ b * x 0 + starRingEnd ℂ a * x 1 - 1 from
        funext (kzDenom_def a b)]
      fun_prop
    have hden0 : kzDenom a b 0 = -1 := by rw [kzDenom_def]; simp
    have hden0_ne : kzDenom a b 0 ≠ 0 := by rw [hden0]; exact neg_ne_zero.mpr one_ne_zero
    have hinv : HasFDerivAt (fun x ↦ (kzDenom a b x)⁻¹)
        (ContinuousLinearMap.toSpanSingleton ℂ (-(kzDenom a b 0 ^ 2)⁻¹) ∘L
          fderiv ℂ (kzDenom a b) 0) 0 :=
      (hasDerivAt_inv hden0_ne).hasFDerivAt.comp 0 hden_diff.hasFDerivAt
    have h3 : HasFDerivAt (kzThirdMap a b) (-L) 0 := by
      rw [show kzThirdMap a b = fun x ↦ kzNum a b x * (kzDenom a b x)⁻¹ from
        funext fun x ↦ by rw [kzThirdMap_def, div_eq_mul_inv]]
      have hm := hnum.fun_mul hinv
      have hnum0 : kzNum a b 0 = 0 := by rw [kzNum_def]; simp
      rw [hnum0, hden0] at hm
      exact hm.congr_fderiv (by ext w; simp)
    have hval := congrArg (fun M : (Fin 2 → ℂ) →L[ℂ] ℂ ↦ M v) h3.fderiv
    simpa [L] using hval

private lemma exists_separating_vec_first {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    ∃ v : Fin 2 → ℂ, ‖v 0‖ = 1 ∧ ‖v 1‖ < 1 ∧ ‖a * v 0 + b * v 1‖ < 1 := by
  have htri : formsTriangleSides ‖a‖ ‖b‖ 1 := by
    have h := formsTriangleSides_finThree_iff.mp hα
    change formsTriangleSides ‖a‖ ‖b‖ ‖(1 : ℂ)‖ at h
    rwa [norm_one] at h
  rw [formsTriangleSides_iff] at htri
  rcases lt_or_ge ‖a‖ 1 with ha1 | ha1
  · exact ⟨![1, 0], by simp, by simp, by simpa using ha1⟩
  · have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one ha1
    have hb_pos : 0 < ‖b‖ := by linarith [htri.1, htri.2.2]
    have hlo : (‖a‖ - 1) / ‖b‖ < min 1 (‖a‖ / ‖b‖) :=
      lt_min ((div_lt_one hb_pos).mpr (by linarith [htri.1]))
        (div_lt_div_of_pos_right (by linarith) hb_pos)
    let r : ℝ := ((‖a‖ - 1) / ‖b‖ + min 1 (‖a‖ / ‖b‖)) / 2
    have hr_lo : (‖a‖ - 1) / ‖b‖ < r := by dsimp only [r]; linarith
    have hr_hi : r < min 1 (‖a‖ / ‖b‖) := by dsimp only [r]; linarith
    have hr0 : 0 ≤ r := le_trans (div_nonneg (sub_nonneg.mpr ha1) hb_pos.le) hr_lo.le
    have hr1 : r < 1 := hr_hi.trans_le (min_le_left _ _)
    have hrab : r < ‖a‖ / ‖b‖ := hr_hi.trans_le (min_le_right _ _)
    let u : ℂ := -((a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b))
    have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
    have hb_ne : b ≠ 0 := norm_pos_iff.mp hb_pos
    have hu : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_neg, norm_mul, norm_div, norm_div, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le,
        div_self ha_pos.ne', div_self hb_pos.ne', mul_one]
    refine ⟨![1, (r : ℂ) * u], by simp, ?_, ?_⟩
    · change ‖(r : ℂ) * u‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hu, mul_one]; exact hr1
    · change ‖a * 1 + b * ((r : ℂ) * u)‖ < 1
      have heq : a * 1 + b * ((r : ℂ) * u) = ((‖a‖ - r * ‖b‖ : ℝ) : ℂ) * (a / (‖a‖ : ℂ)) := by
        dsimp only [u]; push_cast
        have ha' : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
        field_simp [ha', hb_ne]; ring
      rw [heq, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne', mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr ((lt_div_iff₀ hb_pos).mp hrab).le)]
      linarith [(div_lt_iff₀ hb_pos).mp hr_lo]

private lemma exists_separating_vec_third {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    ∃ v : Fin 2 → ℂ, ‖v 0‖ < 1 ∧ ‖v 1‖ < 1 ∧ 1 < ‖a * v 0 + b * v 1‖ := by
  have htri : formsTriangleSides ‖a‖ ‖b‖ 1 := by
    have h := formsTriangleSides_finThree_iff.mp hα
    change formsTriangleSides ‖a‖ ‖b‖ ‖(1 : ℂ)‖ at h
    rwa [norm_one] at h
  rw [formsTriangleSides_iff] at htri
  have ha_pos : 0 < ‖a‖ := (norm_pos_of_formsTriangleSides hα) 0
  have hb_pos : 0 < ‖b‖ := (norm_pos_of_formsTriangleSides hα) 1
  let s : ℝ := ‖a‖ + ‖b‖
  have hs1 : 1 < s := by dsimp only [s]; linarith [htri.2.2]
  let r : ℝ := (1 / s + 1) / 2
  have hr_lo : 1 / s < r := by dsimp only [r]; linarith [(div_lt_one (by linarith : 0 < s)).mpr hs1]
  have hr1 : r < 1 := by dsimp only [r]; linarith [(div_lt_one (by linarith : 0 < s)).mpr hs1]
  have hr0 : 0 ≤ r := le_trans (by positivity) hr_lo.le
  refine ⟨![(r : ℂ) * ((‖a‖ : ℂ) / a), (r : ℂ) * ((‖b‖ : ℂ) / b)], ?_, ?_, ?_⟩
  · change ‖(r : ℂ) * ((‖a‖ : ℂ) / a)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne', mul_one]; exact hr1
  · change ‖(r : ℂ) * ((‖b‖ : ℂ) / b)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne', mul_one]; exact hr1
  · change 1 < ‖a * ((r : ℂ) * ((‖a‖ : ℂ) / a)) + b * ((r : ℂ) * ((‖b‖ : ℂ) / b))‖
    have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
    have hb_ne : b ≠ 0 := norm_pos_iff.mp hb_pos
    have heq : a * ((r : ℂ) * ((‖a‖ : ℂ) / a)) + b * ((r : ℂ) * ((‖b‖ : ℂ) / b)) =
        ((r * s : ℝ) : ℂ) := by
      dsimp only [s]; push_cast; field_simp [ha_ne, hb_ne]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr0 (by positivity))]
    exact (div_lt_iff₀ (by linarith : 0 < s)).mp hr_lo

private lemma formsTriangleSides_swap_first_two {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    FormsTriangleSides ![b, a, 1] := by
  rw [formsTriangleSides_finThree_iff, formsTriangleSides_iff] at hα ⊢
  have ha0 : (![a, b, (1 : ℂ)] : Fin 3 → ℂ) 0 = a := rfl
  have ha1 : (![a, b, (1 : ℂ)] : Fin 3 → ℂ) 1 = b := rfl
  have ha2 : (![a, b, (1 : ℂ)] : Fin 3 → ℂ) 2 = 1 := rfl
  have hb0 : (![b, a, (1 : ℂ)] : Fin 3 → ℂ) 0 = b := rfl
  have hb1 : (![b, a, (1 : ℂ)] : Fin 3 → ℂ) 1 = a := rfl
  have hb2 : (![b, a, (1 : ℂ)] : Fin 3 → ℂ) 2 = 1 := rfl
  rw [ha0, ha1, ha2] at hα
  rw [hb0, hb1, hb2]
  exact ⟨hα.2.1, hα.1, by linarith [hα.2.2]⟩

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzUniversalSet a b` is a minimal Carathéodory
universal set for `kzDomainOpens a b`. -/
theorem isMinimalCaratheodoryUniversalSet_kzUniversalSet {a b : ℂ}
    (hα : FormsTriangleSides ![a, b, 1]) :
    IsMinimalCaratheodoryUniversalSet (Fin 2 → ℂ) (kzDomainOpens a b) (kzUniversalSet a b) := by
  rw [isMinimalCaratheodoryUniversalSet_iff]
  refine ⟨isCaratheodoryUniversalSet_kzUniversalSet hα, fun 𝒢 hss h𝒢 ↦ ?_⟩
  have hba := formsTriangleSides_swap_first_two hα
  let z₀ : kzDomainOpens a b := ⟨0, mem_kzDomainOpens_iff.mpr (zero_mem_kzDomainSet a b)⟩
  have hsub := hss.subset
  have hne : ∃ j : Fin 3, kzUnivFun a b j ∉ 𝒢 := by
    by_contra hall; push Not at hall
    exact hss.ne (Set.Subset.antisymm hsub <| by rintro _ ⟨j, rfl⟩; exact hall j)
  obtain ⟨j₀, hj₀_not⟩ := hne
  have hsep : ∃ v : Fin 2 → ℂ, ∀ j : Fin 3, j ≠ j₀ →
      ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀
          ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀).symm v)‖ <
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j₀) z₀
          ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀).symm v)‖ := by
    fin_cases j₀
    · obtain ⟨v, hv0, hv1, hv2⟩ := exists_separating_vec_first hα
      refine ⟨v, fun j hj ↦ ?_⟩
      obtain ⟨h0, h1, h2⟩ := mvfderiv_kzUnivFun_at_zero a b v
      change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ _‖ <
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 0) z₀ _‖
      rw [h0]; fin_cases j
      · exact absurd rfl hj
      · change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 1) z₀ _‖ < ‖v 0‖
        rw [h1, hv0]; exact hv1
      · change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 2) z₀ _‖ < ‖v 0‖
        rw [h2, norm_neg, hv0]; exact hv2
    · obtain ⟨w, hw0, hw1, hw2⟩ := exists_separating_vec_first hba
      refine ⟨![w 1, w 0], fun j hj ↦ ?_⟩
      obtain ⟨h0, h1, h2⟩ := mvfderiv_kzUnivFun_at_zero a b ![w 1, w 0]
      change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ _‖ <
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 1) z₀ _‖
      rw [h1]; fin_cases j
      · change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 0) z₀ _‖ < ‖![w 1, w 0] 1‖
        rw [h0]; simpa [hw0] using hw1
      · exact absurd rfl hj
      · change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 2) z₀ _‖ < ‖![w 1, w 0] 1‖
        rw [h2, norm_neg]; simpa [hw0, add_comm, mul_comm] using hw2
    · obtain ⟨v, hv0, hv1, hv2⟩ := exists_separating_vec_third hα
      refine ⟨v, fun j hj ↦ ?_⟩
      obtain ⟨h0, h1, h2⟩ := mvfderiv_kzUnivFun_at_zero a b v
      change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ _‖ <
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 2) z₀ _‖
      rw [h2, norm_neg]; fin_cases j
      · change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 0) z₀ _‖ < ‖a * v 0 + b * v 1‖
        rw [h0]; exact hv0.trans hv2
      · change ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b 1) z₀ _‖ < ‖a * v 0 + b * v 1‖
        rw [h1]; exact hv1.trans hv2
      · exact absurd rfl hj
  obtain ⟨v, hv⟩ := hsep
  let X := (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀).symm v
  have hγ_eq := (isCaratheodoryUniversalSet_iff.mp h𝒢).2.2 z₀ X
  rw [(invariantMetrics_kzDomainOpens hα z₀ X).1] at hγ_eq
  have hF0 : ∀ j : Fin 3, kzUnivFun a b j z₀ = 0 := fun j ↦ by
    fin_cases j
    · change kzUnivFun a b 0 z₀ = 0; rw [kzUnivFun_zero]; rfl
    · change kzUnivFun a b 1 z₀ = 0; rw [kzUnivFun_one]; rfl
    · change kzUnivFun a b 2 z₀ = 0; rw [kzUnivFun_two, kzThirdMap_def, kzNum_def]; simp [z₀]
  have hS_ge : ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j₀) z₀ X‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖ / (1 - ‖kzUnivFun a b j z₀‖ ^ 2)) := by
    calc ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j₀) z₀ X‖
        = ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j₀) z₀ X‖ /
            (1 - ‖kzUnivFun a b j₀ z₀‖ ^ 2) := by rw [hF0 j₀]; simp
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦
            ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖ / (1 - ‖kzUnivFun a b j z₀‖ ^ 2)) :=
          Finset.le_sup' (f := fun j : Fin 3 ↦
            ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖ / (1 - ‖kzUnivFun a b j z₀‖ ^ 2))
            (Finset.mem_univ j₀)
  have h𝒢_ne : 𝒢.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hset0 : {r : ℝ | ∃ F ∈ 𝒢, r = ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) F z₀ X‖ / (1 - ‖F z₀‖ ^ 2)} =
        ∅ := by ext r; simp [hempty]
    rw [hset0, Real.sSup_empty] at hγ_eq
    have : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦
        ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖ / (1 - ‖kzUnivFun a b j z₀‖ ^ 2)) :=
      Finset.le_sup'_of_le _ (Finset.mem_univ 0) (div_nonneg (norm_nonneg _)
        (by rw [hF0 0]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero, zero_le_one]))
    have hj_pos : 0 < ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j₀) z₀ X‖ :=
      (norm_nonneg _).trans_lt (hv ⟨(j₀.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ (by
        fin_cases j₀ <;> decide))
    linarith
  have hmax : sSup {r : ℝ | ∃ F ∈ 𝒢,
      r = ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) F z₀ X‖ / (1 - ‖F z₀‖ ^ 2)} ≤
      ((Finset.univ.erase j₀).sup' (by fin_cases j₀ <;> decide)
        fun j : Fin 3 ↦ ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖) := by
    refine csSup_le (let ⟨F, hF⟩ := h𝒢_ne; ⟨_, F, hF, rfl⟩) ?_
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨j, rfl⟩ := mem_kzUniversalSet_iff.mp (hsub hF)
    have hj_ne : j ≠ j₀ := fun heq ↦ hj₀_not (heq ▸ hF)
    calc ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖ /
          (1 - ‖kzUnivFun a b j z₀‖ ^ 2)
        = ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖ := by rw [hF0 j]; simp
      _ ≤ (Finset.univ.erase j₀).sup' (by fin_cases j₀ <;> decide) (fun k : Fin 3 ↦
            ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b k) z₀ X‖) :=
          Finset.le_sup' (f := fun k : Fin 3 ↦ ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b k) z₀ X‖)
            (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)
  have hstrict : ((Finset.univ.erase j₀).sup' (by fin_cases j₀ <;> decide)
      fun j : Fin 3 ↦ ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀ X‖) <
      ‖mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j₀) z₀ X‖ :=
    (Finset.sup'_lt_iff _).mpr fun j hj ↦ hv j (Finset.mem_erase.mp hj).1
  linarith

/-- Under `FormsTriangleSides ![a, b, 1]`, the minimal Carathéodory universal set
`kzUniversalSet a b` has exact cardinality `3`. -/
theorem ncard_kzUniversalSet {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    (kzUniversalSet a b).ncard = 3 := by
  have hba := formsTriangleSides_swap_first_two hα
  let z₀ : kzDomainOpens a b := ⟨0, mem_kzDomainOpens_iff.mpr (zero_mem_kzDomainSet a b)⟩
  have hder : ∀ {i j : Fin 3} (v : Fin 2 → ℂ), kzUnivFun a b i = kzUnivFun a b j →
      mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b i) z₀
        ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀).symm v) =
      mvfderiv 𝓘(ℂ, Fin 2 → ℂ) (kzUnivFun a b j) z₀
        ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀).symm v) :=
    fun v heq ↦ congrArg (fun F ↦ mvfderiv 𝓘(ℂ, Fin 2 → ℂ) F z₀
      ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₀).symm v)) heq
  have h01 : kzUnivFun a b 0 ≠ kzUnivFun a b 1 := fun heq ↦ by
    have h := hder ![1, 0] heq
    obtain ⟨h0, h1, _⟩ := mvfderiv_kzUnivFun_at_zero a b ![1, 0]
    rw [h0, h1] at h; simp at h
  have h02 : kzUnivFun a b 0 ≠ kzUnivFun a b 2 := fun heq ↦ by
    obtain ⟨v, hv0, _, hv2⟩ := exists_separating_vec_first hα
    have h := congrArg norm (hder v heq)
    obtain ⟨h0, _, h2⟩ := mvfderiv_kzUnivFun_at_zero a b v
    rw [h0, h2, norm_neg, hv0] at h; linarith
  have h12 : kzUnivFun a b 1 ≠ kzUnivFun a b 2 := fun heq ↦ by
    obtain ⟨w, hw0, _, hw2⟩ := exists_separating_vec_first hba
    have h := congrArg norm (hder ![w 1, w 0] heq)
    obtain ⟨_, h1, h2⟩ := mvfderiv_kzUnivFun_at_zero a b ![w 1, w 0]
    rw [h1, h2, norm_neg] at h; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0] at h
    linarith [show ‖a * w 1 + b * w 0‖ = ‖b * w 0 + a * w 1‖ by rw [add_comm]]
  have hinj : Function.Injective (kzUnivFun a b) := fun i j heq ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact absurd heq h01 | exact absurd heq.symm h01
      | exact absurd heq h02 | exact absurd heq.symm h02
      | exact absurd heq h12 | exact absurd heq.symm h12
  rw [kzUniversalSet_def, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### Degenerate `a = b = 1 / 2` biholomorphism to the bidisc -/

/-- In the boundary degenerate case `a = b = 1 / 2`, `kzDomainOpens (1 / 2) (1 / 2)` is
biholomorphic to `Complex.bidiscOpens`. -/
noncomputable def kzDomainOpens_half_half_diffeomorph_bidiscOpens :
    kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ) ≃ₘ^∞⟮𝓘(ℂ, Fin 2 → ℂ), 𝓘(ℂ, ℂ × ℂ)⟯
      Complex.bidiscOpens :=
  let e : kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ) ≃ Complex.bidiscOpens :=
    { toFun := fun p ↦ ⟨(p.1 0, p.1 1), Complex.mem_bidiscOpens_iff.mpr <| by
        have h := (pi_norm_lt_iff zero_lt_one).mp
          (mem_ball_zero_iff.mp (mem_kzDomainSet_iff.mp (mem_kzDomainOpens_iff.mp p.2)).1)
        exact ⟨h 0, h 1⟩⟩
      invFun := fun q ↦ ⟨![q.1.1, q.1.2], by
        rw [mem_kzDomainOpens_iff, kzDomainSet_half_half_eq_ball, mem_ball_zero_iff,
          pi_norm_lt_iff zero_lt_one]
        have hq := Complex.mem_bidiscOpens_iff.mp q.2
        intro i; fin_cases i <;> [exact hq.1; exact hq.2]⟩
      left_inv := fun p ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
      right_inv := fun q ↦ Subtype.ext (Prod.ext rfl rfl) }
  { toEquiv := e
    contMDiff_toFun := by
      rw [← ContMDiff.subtypeVal_comp_iff Complex.bidiscOpens]
      let L : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
        (ContinuousLinearMap.proj (R := ℂ) 0).prod (ContinuousLinearMap.proj (R := ℂ) 1)
      have heq : (Subtype.val : Complex.bidiscOpens → ℂ × ℂ) ∘ e = L ∘ Subtype.val := by
        ext p <;> rfl
      rw [heq]; exact (L.contDiff.contMDiff).comp contMDiff_subtype_val
    contMDiff_invFun := by
      rw [← ContMDiff.subtypeVal_comp_iff (kzDomainOpens (1 / 2) (1 / 2))]
      let L : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
        ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ]
      have heq : (Subtype.val : kzDomainOpens (1 / 2) (1 / 2) → Fin 2 → ℂ) ∘ e.symm =
          L ∘ Subtype.val := by ext q i; fin_cases i <;> rfl
      rw [heq]; exact (L.contDiff.contMDiff).comp contMDiff_subtype_val }

end Papers.arxiv_2509_05480
