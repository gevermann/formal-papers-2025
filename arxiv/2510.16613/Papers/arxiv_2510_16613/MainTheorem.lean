module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.Defs
public import Papers.arxiv_2510_16613.Characteristics
public import Papers.arxiv_2510_16613.UniformTimeBound
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Global Lagrangian Diffeomorphism, Eulerian Solution, and Theorem 1 (`arXiv:2510.16613`)

Proof of Theorem 1 (`\label{T1,condn}`) and the repaired finite-time smooth existence corollary from
Rozanova & Chizhonkov (`arXiv:2510.16613v1`). Given `charQ P₀ E₀ θ ρ₀ > 0` uniformly on
`[0, tStar] × ℝ`, we globally invert `ρ₀ ↦ charRho P₀ E₀ θ ρ₀`, prove joint `C¹` regularity of the
Lagrangian inverse via `HasStrictFDerivAt.jointImplicitFunctionOfProdDomain`, reconstruct the
Eulerian solution `(eulerianP, eulerianE)` to `\eqref{u1}`–`\eqref{cd1}`, verify positivity of the
electron density `N = 1 - ∂_ρ E`, and deduce smooth existence beyond `n π` and up to any target
time `T > 0`.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter Set
open scoped Topology

/-! ### Global 1D Lagrangian Diffeomorphism & Joint `C¹` Inverse -/

private lemma continuous_charRho_space {P₀ E₀ : ℝ → ℝ} (hP₀ : Continuous P₀)
    (hE₀ : Continuous E₀) (θ : ℝ) : Continuous (fun ρ₀ ↦ charRho P₀ E₀ θ ρ₀) := by
  have heq : (fun ρ₀ ↦ charRho P₀ E₀ θ ρ₀) =
      fun ρ₀ ↦ (charStatePt (P₀ ρ₀) (E₀ ρ₀) ρ₀ θ).2.2 := by
    ext ρ₀
    rw [charRho_apply, charRhoPt_def]
  rw [heq]
  have hst : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ charStatePt p.2.1 p.2.2.1 p.2.2.2 p.1) :=
    contDiff_charStatePt.continuous
  have hin : Continuous (fun ρ₀ : ℝ ↦ (θ, (P₀ ρ₀, E₀ ρ₀, ρ₀))) :=
    continuous_const.prodMk (hP₀.prodMk (hE₀.prodMk continuous_id))
  exact (continuous_snd.comp continuous_snd).comp (hst.comp hin)

theorem exists_charRho_eq {P₀ E₀ : ℝ → ℝ} (hP₀ : Continuous P₀) (hE₀ : Continuous E₀)
    (θ ρ : ℝ) : ∃ ρ₀ : ℝ, charRho P₀ E₀ θ ρ₀ = ρ := by
  let a : ℝ := ρ - |θ| - 1
  let b : ℝ := ρ + |θ| + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith [abs_nonneg θ]
  have ha : charRho P₀ E₀ θ a ≤ ρ := by
    have h := (abs_le.mp (abs_charRho_sub_le P₀ E₀ θ a)).2
    dsimp [a] at h ⊢
    linarith
  have hb : ρ ≤ charRho P₀ E₀ θ b := by
    have h := (abs_le.mp (abs_charRho_sub_le P₀ E₀ θ b)).1
    dsimp [b] at h ⊢
    linarith
  obtain ⟨ρ₀, _, hρ₀⟩ := intermediate_value_Icc hab
    (continuous_charRho_space hP₀ hE₀ θ).continuousOn ⟨ha, hb⟩
  exact ⟨ρ₀, hρ₀⟩

/-- Global Lagrangian inverse `ρ₀ = lagInv P₀ E₀ θ ρ` satisfying `charRho P₀ E₀ θ ρ₀ = ρ` when
`P₀, E₀` are continuous. -/
def lagInv (P₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) : ℝ :=
  Classical.epsilon (fun ρ₀ : ℝ ↦ charRho P₀ E₀ θ ρ₀ = ρ)

theorem lagInv_def (P₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    lagInv P₀ E₀ θ ρ = Classical.epsilon (fun ρ₀ : ℝ ↦ charRho P₀ E₀ θ ρ₀ = ρ) := by rfl

theorem charRho_lagInv {P₀ E₀ : ℝ → ℝ} (hP₀ : Continuous P₀) (hE₀ : Continuous E₀)
    (θ ρ : ℝ) : charRho P₀ E₀ θ (lagInv P₀ E₀ θ ρ) = ρ :=
  Classical.epsilon_spec (exists_charRho_eq hP₀ hE₀ θ ρ)

theorem lagInv_zero (P₀ E₀ : ℝ → ℝ) (ρ : ℝ) : lagInv P₀ E₀ 0 ρ = ρ := by
  have hex : ∃ ρ₀ : ℝ, charRho P₀ E₀ 0 ρ₀ = ρ := ⟨ρ, charRho_zero P₀ E₀ ρ⟩
  have h : charRho P₀ E₀ 0 (lagInv P₀ E₀ 0 ρ) = ρ := Classical.epsilon_spec hex
  simpa only [charRho_zero] using h

theorem strictMono_charRho {P₀ E₀ : ℝ → ℝ} {tStar : ℝ}
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) : StrictMono (charRho P₀ E₀ θ) := by
  refine strictMono_of_deriv_pos fun ρ₀ ↦ ?_
  rw [← charQ_apply P₀ E₀ θ ρ₀]
  exact hq_pos θ hθ ρ₀

theorem lagInv_charRho {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {tStar : ℝ} (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) (ρ₀ : ℝ) :
    lagInv P₀ E₀ θ (charRho P₀ E₀ θ ρ₀) = ρ₀ := by
  refine (strictMono_charRho hq_pos hθ).injective ?_
  exact charRho_lagInv hP₀.continuous hE₀.continuous θ (charRho P₀ E₀ θ ρ₀)

private lemma charQ_eq_fderiv_charRho {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) (θ ρ₀ : ℝ) :
    charQ P₀ E₀ θ ρ₀ = fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) (θ, ρ₀) (0, 1) := by
  have hf_diff := ((contDiff_charRho hP₀ hE₀).differentiable_one (θ, ρ₀)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ ↦ (θ, r)) (0, 1) ρ₀ :=
    HasDerivAt.prodMk (hasDerivAt_const ρ₀ θ) (hasDerivAt_id ρ₀)
  have h1 := (hf_diff.comp_hasDerivAt ρ₀ hline).deriv
  dsimp only [Function.comp_def] at h1
  rw [charQ_apply, h1]

private lemma hasDerivAt_charRho_theta {P₀ E₀ : ℝ → ℝ} (θ ρ₀ : ℝ) :
    HasDerivAt (fun s ↦ charRho P₀ E₀ s ρ₀) (relVel (charP P₀ E₀ θ ρ₀)) θ := by
  have heq : (fun s ↦ charRho P₀ E₀ s ρ₀) = charRhoPt (P₀ ρ₀) (E₀ ρ₀) ρ₀ := by
    ext s; exact charRho_apply P₀ E₀ s ρ₀
  rw [heq, charP_apply]
  exact hasDerivAt_charRhoPt (P₀ ρ₀) (E₀ ρ₀) ρ₀ θ

private lemma hasDerivAt_charP_theta {P₀ E₀ : ℝ → ℝ} (θ ρ₀ : ℝ) :
    HasDerivAt (fun s ↦ charP P₀ E₀ s ρ₀) (-charE P₀ E₀ θ ρ₀) θ := by
  have heq : (fun s ↦ charP P₀ E₀ s ρ₀) = charPPt (P₀ ρ₀) (E₀ ρ₀) := by
    ext s; exact charP_apply P₀ E₀ s ρ₀
  rw [heq, charE_apply]
  exact hasDerivAt_charPPt (P₀ ρ₀) (E₀ ρ₀) θ

private lemma hasDerivAt_charE_theta {P₀ E₀ : ℝ → ℝ} (θ ρ₀ : ℝ) :
    HasDerivAt (fun s ↦ charE P₀ E₀ s ρ₀) (relVel (charP P₀ E₀ θ ρ₀)) θ := by
  have heq : (fun s ↦ charE P₀ E₀ s ρ₀) = charEPt (P₀ ρ₀) (E₀ ρ₀) := by
    ext s; exact charE_apply P₀ E₀ s ρ₀
  rw [heq, charP_apply]
  exact hasDerivAt_charEPt (P₀ ρ₀) (E₀ ρ₀) θ

private lemma fderiv_charRho_fst {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) (θ ρ₀ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) (θ, ρ₀) (1, 0) =
      relVel (charP P₀ E₀ θ ρ₀) := by
  have hf_diff := ((contDiff_charRho hP₀ hE₀).differentiable_one (θ, ρ₀)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (s, ρ₀)) (1, 0) θ :=
    HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ ρ₀)
  have h1 := (hf_diff.comp_hasDerivAt θ hline).deriv
  dsimp only [Function.comp_def] at h1
  exact h1.symm.trans (hasDerivAt_charRho_theta (P₀ := P₀) (E₀ := E₀) θ ρ₀).deriv

private lemma isInvertible_id_real : (ContinuousLinearMap.id ℝ ℝ).IsInvertible :=
  ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩

private lemma hasStrictFDerivAt_charRho {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) (u : ℝ × ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) u) u :=
  ((contDiff_charRho hP₀ hE₀).contDiffAt (x := u)).hasStrictFDerivAt
    ((contDiff_charRho hP₀ hE₀).differentiable_one u).hasFDerivAt one_ne_zero

private lemma fderiv_charRho_comp_inr {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) (u : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) u ∘L .inr ℝ ℝ ℝ =
      charQ P₀ E₀ u.1 u.2 • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    smul_apply, ContinuousLinearMap.id_apply]
  have hx : (0, x) = x • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hx, map_smul, ← charQ_eq_fderiv_charRho hP₀ hE₀, smul_eq_mul, smul_eq_mul, mul_comm]

private lemma isInvertible_fderiv_charRho_inr {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ}
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 tStar) (ρ₀ : ℝ) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) (θ₀, ρ₀) ∘L
      .inr ℝ ℝ ℝ).IsInvertible := by
  rw [fderiv_charRho_comp_inr hP₀ hE₀ (θ₀, ρ₀),
    ContinuousLinearMap.isInvertible_smul_iff (hq_pos θ₀ hθ₀ ρ₀).ne']
  exact isInvertible_id_real

private lemma lagInv_eventuallyEq_jointImplicit {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 tStar) (ρ : ℝ) :
    (fun p : ℝ × ℝ ↦ lagInv P₀ E₀ p.1 p.2) =ᶠ[𝓝 (θ₀, ρ)]
      (hasStrictFDerivAt_charRho hP₀ hE₀ (θ₀, lagInv P₀ E₀ θ₀ ρ)).jointImplicitFunctionOfProdDomain
        (isInvertible_fderiv_charRho_inr hP₀ hE₀ hq_pos hθ₀ (lagInv P₀ E₀ θ₀ ρ)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ charRho P₀ E₀ p.1 p.2
  let u : ℝ × ℝ := (θ₀, lagInv P₀ E₀ θ₀ ρ)
  let dfu := hasStrictFDerivAt_charRho hP₀ hE₀ u
  let if₂u := isInvertible_fderiv_charRho_inr hP₀ hE₀ hq_pos hθ₀ u.2
  let ψ := dfu.jointImplicitFunctionOfProdDomain if₂u
  have hfu : charRho P₀ E₀ θ₀ (lagInv P₀ E₀ θ₀ ρ) = ρ :=
    charRho_lagInv hP₀.continuous hE₀.continuous θ₀ ρ
  have hev_sol : ∀ᶠ p in 𝓝 (θ₀, ρ), f (p.1, ψ p) = p.2 := by
    have h := dfu.eventually_apply_jointImplicitFunctionOfProdDomain if₂u
    change ∀ᶠ p in 𝓝 (θ₀, charRho P₀ E₀ θ₀ (lagInv P₀ E₀ θ₀ ρ)), f (p.1, ψ p) = p.2 at h
    rwa [hfu] at h
  let K : Set ℝ := Icc (ρ - (tStar + 2)) (ρ + (tStar + 2))
  have hQ_cont : Continuous (fun p : ℝ × ℝ ↦ charQ P₀ E₀ p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ charQ P₀ E₀ p.1 p.2) = fun p ↦ fderiv ℝ f p (0, 1) := by
      ext p; exact charQ_eq_fderiv_charRho hP₀ hE₀ p.1 p.2
    rw [heq]
    exact ((contDiff_charRho hP₀ hE₀).continuous_fderiv one_ne_zero).clm_apply continuous_const
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < charQ P₀ E₀ p.1 p.2}
  have hU_open : IsOpen U := isOpen_lt continuous_const hQ_cont
  have hsub_U : ({θ₀} ×ˢ K) ⊆ U := by
    rintro ⟨θ, r⟩ ⟨hθ, _⟩
    simp only [mem_singleton_iff] at hθ
    change 0 < charQ P₀ E₀ θ r
    rw [hθ]
    exact hq_pos θ₀ hθ₀ r
  obtain ⟨V, W, hV_open, _, hθ₀V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU_open hsub_U
  have hθ₀_in_V : θ₀ ∈ V := hθ₀V (mem_singleton θ₀)
  let V' : Set ℝ := V ∩ Ioo (θ₀ - 1) (θ₀ + 1)
  have hV'_nhds : V' ∈ 𝓝 θ₀ :=
    inter_mem (hV_open.mem_nhds hθ₀_in_V) (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  let W' : Set ℝ := Ioo (ρ - 1 / 2) (ρ + 1 / 2)
  have hW'_nhds : W' ∈ 𝓝 ρ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  filter_upwards [hev_sol, prod_mem_nhds hV'_nhds hW'_nhds] with ⟨θ', ρ'⟩ hp_sol ⟨hpV', hpW'⟩
  have hmono : StrictMonoOn (charRho P₀ E₀ θ') K := by
    have hdiff : DifferentiableOn ℝ (charRho P₀ E₀ θ') K := fun r _ ↦
      (((contDiff_charRho hP₀ hE₀).differentiable_one (θ', r)).comp r
        ((differentiableAt_const θ').prodMk differentiableAt_id)).differentiableWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff.continuousOn fun r hr ↦ ?_
    have hrK : r ∈ K := interior_subset hr
    rw [← charQ_apply P₀ E₀ θ' r]
    exact hVW (mk_mem_prod hpV'.1 (hKW hrK))
  have hmem_K : ∀ r : ℝ, charRho P₀ E₀ θ' r = ρ' → r ∈ K := fun r hr ↦ by
    have hθ'_abs : |θ'| ≤ tStar + 1 := by
      have h1 : θ₀ - 1 < θ' := hpV'.2.1
      have h2 : θ' < θ₀ + 1 := hpV'.2.2
      rw [abs_le]
      constructor <;> linarith [hθ₀.1, hθ₀.2]
    have hρ'_abs : |ρ' - ρ| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hpW'.1, hpW'.2]
    have hsub : |charRho P₀ E₀ θ' r - r| ≤ |θ'| := abs_charRho_sub_le P₀ E₀ θ' r
    have htri : |r - ρ| ≤ |r - ρ'| + |ρ' - ρ| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (r - ρ') (ρ' - ρ)
    have heq : |r - ρ'| = |charRho P₀ E₀ θ' r - r| := by rw [hr, abs_sub_comm]
    have hr_abs : |r - ρ| ≤ tStar + 2 := by linarith
    have habs := abs_le.mp hr_abs
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hr1 : lagInv P₀ E₀ θ' ρ' ∈ K :=
    hmem_K _ (charRho_lagInv hP₀.continuous hE₀.continuous θ' ρ')
  have hr2 : ψ (θ', ρ') ∈ K := hmem_K _ hp_sol
  refine hmono.injOn hr1 hr2 ?_
  rw [charRho_lagInv hP₀.continuous hE₀.continuous θ' ρ']
  exact hp_sol.symm

theorem contDiffAt_lagInv {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 tStar) (ρ : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ lagInv P₀ E₀ p.1 p.2) (θ₀, ρ) := by
  let u₂ := lagInv P₀ E₀ θ₀ ρ
  let dfu := hasStrictFDerivAt_charRho hP₀ hE₀ (θ₀, u₂)
  let if₂u := isInvertible_fderiv_charRho_inr hP₀ hE₀ hq_pos hθ₀ u₂
  have hcd := dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u
    ((contDiff_charRho hP₀ hE₀).contDiffAt)
  have hfu : charRho P₀ E₀ θ₀ u₂ = ρ := charRho_lagInv hP₀.continuous hE₀.continuous θ₀ ρ
  rw [hfu] at hcd
  exact hcd.congr_of_eventuallyEq
    (lagInv_eventuallyEq_jointImplicit hP₀ hE₀ htStar hq_pos hθ₀ ρ)

private lemma hasStrictFDerivAt_lagInv {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 tStar) (ρ : ℝ) :
    let u₂ := lagInv P₀ E₀ θ₀ ρ
    let q := charQ P₀ E₀ θ₀ u₂
    let L : (ℝ × ℝ) →L[ℝ] ℝ :=
      (-relVel (charP P₀ E₀ θ₀ u₂) / q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / q) • ContinuousLinearMap.snd ℝ ℝ ℝ
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ lagInv P₀ E₀ p.1 p.2) L (θ₀, ρ) := by
  intro u₂ q L
  let u : ℝ × ℝ := (θ₀, u₂)
  let dfu := hasStrictFDerivAt_charRho hP₀ hE₀ u
  let if₂u := isInvertible_fderiv_charRho_inr hP₀ hE₀ hq_pos hθ₀ u₂
  have hd := dfu.hasStrictFDerivAt_jointImplicitFunctionOfProdDomain if₂u
  have hfu : charRho P₀ E₀ θ₀ u₂ = ρ := charRho_lagInv hP₀.continuous hE₀.continuous θ₀ ρ
  change HasStrictFDerivAt (dfu.jointImplicitFunctionOfProdDomain if₂u) _
    (θ₀, charRho P₀ E₀ θ₀ u₂) at hd
  rw [hfu] at hd
  have hd_congr := hd.congr_of_eventuallyEq
    (lagInv_eventuallyEq_jointImplicit hP₀ hE₀ htStar hq_pos hθ₀ ρ).symm
  refine hd_congr.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dθ, dρ⟩
  have hinv_id : (ContinuousLinearMap.id ℝ ℝ).inverse = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    exact (isInvertible_id_real.inverse_apply_eq).mpr rfl
  have hinv : (fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) u ∘L .inr ℝ ℝ ℝ).inverse =
      q⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
    rw [fderiv_charRho_comp_inr hP₀ hE₀ u, ContinuousLinearMap.inverse_smul, hinv_id]
  have h10 : fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) u (1, 0) =
      relVel (charP P₀ E₀ θ₀ u₂) :=
    fderiv_charRho_fst hP₀ hE₀ θ₀ u₂
  have hfst : fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) u (dθ, 0) =
      dθ * relVel (charP P₀ E₀ θ₀ u₂) := by
    have hsm : (dθ, (0 : ℝ)) = dθ • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, h10, smul_eq_mul]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', add_apply, smul_apply,
    smul_eq_mul, L]
  rw [hfst, hinv]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

theorem hasDerivAt_lagInv_rho {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 tStar) (ρ : ℝ) :
    HasDerivAt (fun y ↦ lagInv P₀ E₀ θ₀ y)
      (1 / charQ P₀ E₀ θ₀ (lagInv P₀ E₀ θ₀ ρ)) ρ := by
  have hd := (hasStrictFDerivAt_lagInv hP₀ hE₀ htStar hq_pos hθ₀ ρ).hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ ↦ (θ₀, y)) (0, 1) ρ :=
    HasDerivAt.prodMk (hasDerivAt_const ρ θ₀) (hasDerivAt_id ρ)
  refine (hd.comp_hasDerivAt ρ hline).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_add]

theorem hasDerivAt_lagInv_theta {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 tStar) (ρ : ℝ) :
    HasDerivAt (fun s ↦ lagInv P₀ E₀ s ρ)
      (-relVel (charP P₀ E₀ θ₀ (lagInv P₀ E₀ θ₀ ρ)) /
        charQ P₀ E₀ θ₀ (lagInv P₀ E₀ θ₀ ρ)) θ₀ := by
  have hd := (hasStrictFDerivAt_lagInv hP₀ hE₀ htStar hq_pos hθ₀ ρ).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (s, ρ)) (1, 0) θ₀ :=
    HasDerivAt.prodMk (hasDerivAt_id θ₀) (hasDerivAt_const θ₀ ρ)
  refine (hd.comp_hasDerivAt θ₀ hline).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]

/-! ### Eulerian Solution `(P, E)` & Density `N = 1 - ∂_ρ E` -/

/-- Eulerian momentum `P(θ, ρ)` reconstructed along characteristics via `lagInv`. -/
def eulerianP (P₀ E₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  charP P₀ E₀ p.1 (lagInv P₀ E₀ p.1 p.2)

theorem eulerianP_def (P₀ E₀ : ℝ → ℝ) (p : ℝ × ℝ) :
    eulerianP P₀ E₀ p = charP P₀ E₀ p.1 (lagInv P₀ E₀ p.1 p.2) := by rfl

@[simp]
theorem eulerianP_apply (P₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    eulerianP P₀ E₀ (θ, ρ) = charP P₀ E₀ θ (lagInv P₀ E₀ θ ρ) := by rfl

/-- Eulerian electric field `E(θ, ρ)` reconstructed along characteristics via `lagInv`. -/
def eulerianE (P₀ E₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  charE P₀ E₀ p.1 (lagInv P₀ E₀ p.1 p.2)

theorem eulerianE_def (P₀ E₀ : ℝ → ℝ) (p : ℝ × ℝ) :
    eulerianE P₀ E₀ p = charE P₀ E₀ p.1 (lagInv P₀ E₀ p.1 p.2) := by rfl

@[simp]
theorem eulerianE_apply (P₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    eulerianE P₀ E₀ (θ, ρ) = charE P₀ E₀ θ (lagInv P₀ E₀ θ ρ) := by rfl

private lemma hasDerivAt_eulerianP_theta {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) (ρ : ℝ) :
    HasDerivAt (fun s ↦ eulerianP P₀ E₀ (s, ρ))
      (-eulerianE P₀ E₀ (θ, ρ) -
        relVel (eulerianP P₀ E₀ (θ, ρ)) *
          (charPBar P₀ E₀ θ (lagInv P₀ E₀ θ ρ) / charQ P₀ E₀ θ (lagInv P₀ E₀ θ ρ))) θ := by
  let u₂ := lagInv P₀ E₀ θ ρ
  have hP_fd := ((contDiff_charP hP₀ hE₀).differentiable_one (θ, u₂)).hasFDerivAt
  have h_inv := hasDerivAt_lagInv_theta hP₀ hE₀ htStar hq_pos hθ ρ
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, lagInv P₀ E₀ s ρ))
      (1, -relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) θ :=
    HasDerivAt.prodMk (hasDerivAt_id θ) h_inv
  have hcomp := hP_fd.comp_hasDerivAt θ hpair
  have hθ_part : fderiv ℝ (fun p : ℝ × ℝ ↦ charP P₀ E₀ p.1 p.2) (θ, u₂) (1, 0) =
      -charE P₀ E₀ θ u₂ := by
    have hl : HasDerivAt (fun s : ℝ ↦ (s, u₂)) (1, 0) θ :=
      HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ u₂)
    have h1 := (hP_fd.comp_hasDerivAt θ hl).deriv
    dsimp only [Function.comp_def] at h1
    exact h1.symm.trans (hasDerivAt_charP_theta (P₀ := P₀) (E₀ := E₀) θ u₂).deriv
  have hρ_part : fderiv ℝ (fun p : ℝ × ℝ ↦ charP P₀ E₀ p.1 p.2) (θ, u₂) (0, 1) =
      charPBar P₀ E₀ θ u₂ := by
    have hl : HasDerivAt (fun r : ℝ ↦ (θ, r)) (0, 1) u₂ :=
      HasDerivAt.prodMk (hasDerivAt_const u₂ θ) (hasDerivAt_id u₂)
    have h1 := (hP_fd.comp_hasDerivAt u₂ hl).deriv
    dsimp only [Function.comp_def] at h1
    rw [charPBar_apply, h1]
  have hlin : fderiv ℝ (fun p : ℝ × ℝ ↦ charP P₀ E₀ p.1 p.2) (θ, u₂)
      (1, -relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) =
      -eulerianE P₀ E₀ (θ, ρ) -
        relVel (eulerianP P₀ E₀ (θ, ρ)) * (charPBar P₀ E₀ θ u₂ / charQ P₀ E₀ θ u₂) := by
    have hsplit : (1, -relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) =
        ((1 : ℝ), (0 : ℝ)) +
          (-relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hθ_part, hρ_part, smul_eq_mul]
    simp only [eulerianP_apply, eulerianE_apply, u₂]
    ring
  rw [hlin] at hcomp
  exact hcomp.congr_deriv rfl

private lemma hasDerivAt_eulerianP_rho {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) (ρ : ℝ) :
    HasDerivAt (fun y ↦ eulerianP P₀ E₀ (θ, y))
      (charPBar P₀ E₀ θ (lagInv P₀ E₀ θ ρ) / charQ P₀ E₀ θ (lagInv P₀ E₀ θ ρ)) ρ := by
  let u₂ := lagInv P₀ E₀ θ ρ
  have hP_diff : DifferentiableAt ℝ (fun r ↦ charP P₀ E₀ θ r) u₂ :=
    ((contDiff_charP hP₀ hE₀).differentiable_one (θ, u₂)).comp u₂
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  have hP_d : HasDerivAt (fun r ↦ charP P₀ E₀ θ r) (charPBar P₀ E₀ θ u₂) u₂ := by
    rw [charPBar_apply]; exact hP_diff.hasDerivAt
  have hcomp := hP_d.comp ρ (hasDerivAt_lagInv_rho hP₀ hE₀ htStar hq_pos hθ ρ)
  exact hcomp.congr_deriv (by dsimp only [u₂]; ring)

private lemma hasDerivAt_eulerianE_theta {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) (ρ : ℝ) :
    HasDerivAt (fun s ↦ eulerianE P₀ E₀ (s, ρ))
      (relVel (eulerianP P₀ E₀ (θ, ρ)) -
        relVel (eulerianP P₀ E₀ (θ, ρ)) *
          (charEBar P₀ E₀ θ (lagInv P₀ E₀ θ ρ) / charQ P₀ E₀ θ (lagInv P₀ E₀ θ ρ))) θ := by
  let u₂ := lagInv P₀ E₀ θ ρ
  have hE_fd := ((contDiff_charE hP₀ hE₀).differentiable_one (θ, u₂)).hasFDerivAt
  have h_inv := hasDerivAt_lagInv_theta hP₀ hE₀ htStar hq_pos hθ ρ
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, lagInv P₀ E₀ s ρ))
      (1, -relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) θ :=
    HasDerivAt.prodMk (hasDerivAt_id θ) h_inv
  have hcomp := hE_fd.comp_hasDerivAt θ hpair
  have hθ_part : fderiv ℝ (fun p : ℝ × ℝ ↦ charE P₀ E₀ p.1 p.2) (θ, u₂) (1, 0) =
      relVel (charP P₀ E₀ θ u₂) := by
    have hl : HasDerivAt (fun s : ℝ ↦ (s, u₂)) (1, 0) θ :=
      HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ u₂)
    have h1 := (hE_fd.comp_hasDerivAt θ hl).deriv
    dsimp only [Function.comp_def] at h1
    exact h1.symm.trans (hasDerivAt_charE_theta (P₀ := P₀) (E₀ := E₀) θ u₂).deriv
  have hρ_part : fderiv ℝ (fun p : ℝ × ℝ ↦ charE P₀ E₀ p.1 p.2) (θ, u₂) (0, 1) =
      charEBar P₀ E₀ θ u₂ := by
    have hl : HasDerivAt (fun r : ℝ ↦ (θ, r)) (0, 1) u₂ :=
      HasDerivAt.prodMk (hasDerivAt_const u₂ θ) (hasDerivAt_id u₂)
    have h1 := (hE_fd.comp_hasDerivAt u₂ hl).deriv
    dsimp only [Function.comp_def] at h1
    rw [charEBar_apply, h1]
  have hlin : fderiv ℝ (fun p : ℝ × ℝ ↦ charE P₀ E₀ p.1 p.2) (θ, u₂)
      (1, -relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) =
      relVel (eulerianP P₀ E₀ (θ, ρ)) -
        relVel (eulerianP P₀ E₀ (θ, ρ)) * (charEBar P₀ E₀ θ u₂ / charQ P₀ E₀ θ u₂) := by
    have hsplit : (1, -relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) =
        ((1 : ℝ), (0 : ℝ)) +
          (-relVel (charP P₀ E₀ θ u₂) / charQ P₀ E₀ θ u₂) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hθ_part, hρ_part, smul_eq_mul]
    simp only [eulerianP_apply, u₂]
    ring
  rw [hlin] at hcomp
  exact hcomp.congr_deriv rfl

private lemma hasDerivAt_eulerianE_rho {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) (ρ : ℝ) :
    HasDerivAt (fun y ↦ eulerianE P₀ E₀ (θ, y))
      (charEBar P₀ E₀ θ (lagInv P₀ E₀ θ ρ) / charQ P₀ E₀ θ (lagInv P₀ E₀ θ ρ)) ρ := by
  let u₂ := lagInv P₀ E₀ θ ρ
  have hE_diff : DifferentiableAt ℝ (fun r ↦ charE P₀ E₀ θ r) u₂ :=
    ((contDiff_charE hP₀ hE₀).differentiable_one (θ, u₂)).comp u₂
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  have hE_d : HasDerivAt (fun r ↦ charE P₀ E₀ θ r) (charEBar P₀ E₀ θ u₂) u₂ := by
    rw [charEBar_apply]; exact hE_diff.hasDerivAt
  have hcomp := hE_d.comp ρ (hasDerivAt_lagInv_rho hP₀ hE₀ htStar hq_pos hθ ρ)
  exact hcomp.congr_deriv (by dsimp only [u₂]; ring)

theorem isColdPlasma1DCauchySolOn_eulerian {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀) :
    IsColdPlasma1DCauchySolOn (Icc 0 tStar) P₀ E₀ (eulerianP P₀ E₀) (eulerianE P₀ E₀) := by
  rw [isColdPlasma1DCauchySolOn_iff, isColdPlasma1DSolOn_iff]
  refine ⟨⟨?_, ?_, fun θ hθ ρ ↦ ?_⟩, fun ρ ↦ ?_⟩
  · intro ⟨θ, ρ⟩ ⟨hθ, _⟩
    have hmap : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, lagInv P₀ E₀ p.1 p.2)) (θ, ρ) :=
      contDiffAt_fst.prodMk (contDiffAt_lagInv hP₀ hE₀ htStar hq_pos hθ ρ)
    have hcd := ((contDiff_charP hP₀ hE₀).contDiffAt (x := (θ, lagInv P₀ E₀ θ ρ))).comp
      (θ, ρ) hmap
    exact hcd.contDiffWithinAt
  · intro ⟨θ, ρ⟩ ⟨hθ, _⟩
    have hmap : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, lagInv P₀ E₀ p.1 p.2)) (θ, ρ) :=
      contDiffAt_fst.prodMk (contDiffAt_lagInv hP₀ hE₀ htStar hq_pos hθ ρ)
    have hcd := ((contDiff_charE hP₀ hE₀).contDiffAt (x := (θ, lagInv P₀ E₀ θ ρ))).comp
      (θ, ρ) hmap
    exact hcd.contDiffWithinAt
  · have dPθ := hasDerivAt_eulerianP_theta hP₀ hE₀ htStar hq_pos hθ ρ
    have dPρ := hasDerivAt_eulerianP_rho hP₀ hE₀ htStar hq_pos hθ ρ
    have dEθ := hasDerivAt_eulerianE_theta hP₀ hE₀ htStar hq_pos hθ ρ
    have dEρ := hasDerivAt_eulerianE_rho hP₀ hE₀ htStar hq_pos hθ ρ
    refine ⟨dPθ.differentiableAt, dPρ.differentiableAt, dEθ.differentiableAt,
      dEρ.differentiableAt, ?_, ?_⟩
    · rw [dPθ.deriv, dPρ.deriv]; ring
    · rw [dEθ.deriv, dEρ.deriv]; ring
  · simp [eulerianP_apply, eulerianE_apply, lagInv_zero]

theorem charQ_sub_charEBar {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (θ ρ₀ : ℝ) : charQ P₀ E₀ θ ρ₀ - charEBar P₀ E₀ θ ρ₀ = 1 - deriv E₀ ρ₀ := by
  have hlin := isExtLinCharSolOn_iff.mp (isExtLinCharSolOn_charDeriv hP₀ hE₀ ρ₀)
  let g : ℝ → ℝ := fun s ↦ charQ P₀ E₀ s ρ₀ - charEBar P₀ E₀ s ρ₀
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    obtain ⟨-, dE, dQ⟩ := hlin s (mem_univ s)
    exact ((hasDerivWithinAt_univ.mp dQ).sub (hasDerivWithinAt_univ.mp dE)).congr_deriv
      (sub_self _)
  have hc : g θ = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) θ 0
  simpa only [g, charQ_zero, charEBar_zero] using hc

theorem deriv_eulerianE_eq {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) (ρ : ℝ) :
    deriv (fun y ↦ eulerianE P₀ E₀ (θ, y)) ρ =
      charEBar P₀ E₀ θ (lagInv P₀ E₀ θ ρ) / charQ P₀ E₀ θ (lagInv P₀ E₀ θ ρ) :=
  (hasDerivAt_eulerianE_rho hP₀ hE₀ htStar hq_pos hθ ρ).deriv

theorem one_sub_deriv_eulerianE_eq {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hq_pos : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀)
    {θ : ℝ} (hθ : θ ∈ Icc 0 tStar) (ρ : ℝ) :
    1 - deriv (fun y ↦ eulerianE P₀ E₀ (θ, y)) ρ =
      (1 - deriv E₀ (lagInv P₀ E₀ θ ρ)) / charQ P₀ E₀ θ (lagInv P₀ E₀ θ ρ) := by
  rw [deriv_eulerianE_eq hP₀ hE₀ htStar hq_pos hθ ρ]
  have hq_ne : charQ P₀ E₀ θ (lagInv P₀ E₀ θ ρ) ≠ 0 :=
    (hq_pos θ hθ (lagInv P₀ E₀ θ ρ)).ne'
  rw [one_sub_div hq_ne, charQ_sub_charEBar hP₀ hE₀ θ (lagInv P₀ E₀ θ ρ)]

/-! ### Theorem 1 (`\label{T1,condn}`) and Repaired Target-Time Corollary -/

theorem deriv_lt_one_of_sufficientConditionExpr_pos {n : ℕ} {P₀ E₀ : ℝ → ℝ} {ρ : ℝ}
    (hpos : 0 < sufficientConditionExpr n P₀ E₀ ρ) : deriv E₀ ρ < 1 := by
  by_contra! hle
  rw [sufficientConditionExpr_apply] at hpos
  set K : ℝ := plasmaKMin P₀ E₀ ρ
  have hK_pos : 0 < K := plasmaKMin_pos P₀ E₀ ρ
  have hK_le : K ≤ 1 := plasmaKMin_le_one P₀ E₀ ρ
  have hpow : K ^ (n - 1) ≤ 1 := pow_le_one₀ hK_pos.le hK_le
  have hterm1 : K ^ (n - 1) * (1 - deriv E₀ ρ) ^ 2 ≤ (1 - deriv E₀ ρ) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hpow
  have hterm2 : (deriv E₀ ρ) ^ 2 ≤ (deriv E₀ ρ) ^ 2 / K := by
    rw [le_div_iff₀ hK_pos]
    exact mul_le_of_le_one_right (sq_nonneg _) hK_le
  have hsq : (1 - deriv E₀ ρ) ^ 2 < (deriv E₀ ρ) ^ 2 := by nlinarith
  have hp2 : 0 ≤ (deriv P₀ ρ) ^ 2 := sq_nonneg _
  linarith

theorem isColdPlasma1DSolOn_mono {I J : Set ℝ} (hIJ : I ⊆ J) {P E : ℝ × ℝ → ℝ}
    (hsol : IsColdPlasma1DSolOn J P E) : IsColdPlasma1DSolOn I P E := by
  rw [isColdPlasma1DSolOn_iff] at hsol ⊢
  exact ⟨hsol.1.mono (prod_mono_left hIJ), hsol.2.1.mono (prod_mono_left hIJ),
    fun θ hθ ρ ↦ hsol.2.2 θ (hIJ hθ) ρ⟩

theorem isColdPlasma1DCauchySolOn_mono {I J : Set ℝ} (hIJ : I ⊆ J) {P₀ E₀ : ℝ → ℝ}
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn J P₀ E₀ P E) :
    IsColdPlasma1DCauchySolOn I P₀ E₀ P E := by
  rw [isColdPlasma1DCauchySolOn_iff] at hsol ⊢
  exact ⟨isColdPlasma1DSolOn_mono hIJ hsol.1, hsol.2⟩

/-- **Theorem 1 (Uniform Margin Form)**: if `n ≥ 1`, `P₀, E₀ ∈ C¹(ℝ)`, and
`sufficientConditionExpr n P₀ E₀ ρ ≥ m > 0` for all `ρ : ℝ`, then there exists `tStar > n π`
and a smooth (`C¹`) classical solution `(P, E)` on `[0, tStar] × ℝ` with positive density
`N = 1 - ∂_ρ E > 0`. -/
theorem theorem1_smooth_existence_of_ge {n : ℕ} (hn : 1 ≤ n) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {m : ℝ} (hm : 0 < m)
    (hcond : ∀ ρ : ℝ, m ≤ sufficientConditionExpr n P₀ E₀ ρ) :
    ∃ tStar > (n : ℝ) * Real.pi, ∃ P E : ℝ × ℝ → ℝ,
      IsColdPlasma1DCauchySolOn (Icc 0 tStar) P₀ E₀ P E ∧
        (∀ θ ∈ Icc 0 tStar, ∀ ρ : ℝ, 0 < 1 - deriv (fun y ↦ E (θ, y)) ρ) := by
  obtain ⟨tStar, htStar_gt, hq_pos⟩ := exists_uniform_time_charQ_pos_of_ge hn hP₀ hE₀ hm hcond
  have hn_pos : (0 : ℝ) < (n : ℝ) * Real.pi :=
    mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
  have htStar_nn : 0 ≤ tStar := by linarith
  have hq_pos' : ∀ θ ∈ Icc 0 tStar, ∀ ρ₀ : ℝ, 0 < charQ P₀ E₀ θ ρ₀ :=
    fun θ hθ ρ₀ ↦ hq_pos ρ₀ θ hθ
  refine ⟨tStar, htStar_gt, eulerianP P₀ E₀, eulerianE P₀ E₀,
    isColdPlasma1DCauchySolOn_eulerian hP₀ hE₀ htStar_nn hq_pos', fun θ hθ ρ ↦ ?_⟩
  rw [one_sub_deriv_eulerianE_eq hP₀ hE₀ htStar_nn hq_pos' hθ ρ]
  have h1e : 0 < 1 - deriv E₀ (lagInv P₀ E₀ θ ρ) := by
    have hlt := deriv_lt_one_of_sufficientConditionExpr_pos
      (lt_of_lt_of_le hm (hcond (lagInv P₀ E₀ θ ρ)))
    linarith
  exact div_pos h1e (hq_pos' θ hθ (lagInv P₀ E₀ θ ρ))

/-- **Theorem 1 (`\label{T1,condn}`)**: if `n ≥ 1`, `P₀, E₀ ∈ C¹(ℝ)`, and
`0 < inf_ρ sufficientConditionExpr n P₀ E₀ ρ`, then there exists `tStar > n π` and a `C¹` solution
`(P, E)` on `[0, tStar] × ℝ` with `N = 1 - ∂_ρ E > 0`. -/
theorem theorem1_smooth_existence {n : ℕ} (hn : 1 ≤ n) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (hcond : 0 < sInf (Set.range (sufficientConditionExpr n P₀ E₀))) :
    ∃ tStar > (n : ℝ) * Real.pi, ∃ P E : ℝ × ℝ → ℝ,
      IsColdPlasma1DCauchySolOn (Icc 0 tStar) P₀ E₀ P E ∧
        (∀ θ ∈ Icc 0 tStar, ∀ ρ : ℝ, 0 < 1 - deriv (fun y ↦ E (θ, y)) ρ) := by
  have hbdd : BddBelow (Set.range (sufficientConditionExpr n P₀ E₀)) := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hcond
    exact lt_irrefl 0 hcond
  exact theorem1_smooth_existence_of_ge hn hP₀ hE₀ hcond
    (fun ρ ↦ csInf_le hbdd (Set.mem_range_self ρ))

/-- **Repaired Target-Time Existence Corollary**: for any target time `T > 0`, taking
`n := max 1 ⌈T / π⌉₊` gives `n π ≥ T`, so `0 < inf_ρ sufficientConditionExpr n P₀ E₀ ρ` guarantees
a smooth (`C¹`) classical solution `(P, E)` on `[0, T] × ℝ` with `N = 1 - ∂_ρ E > 0`. -/
theorem smooth_existence_up_to_time {T : ℝ} (hT : 0 < T) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (hcond : 0 < sInf (Set.range (sufficientConditionExpr (max 1 ⌈T / Real.pi⌉₊) P₀ E₀))) :
    ∃ P E : ℝ × ℝ → ℝ,
      IsColdPlasma1DCauchySolOn (Icc 0 T) P₀ E₀ P E ∧
        (∀ θ ∈ Icc 0 T, ∀ ρ : ℝ, 0 < 1 - deriv (fun y ↦ E (θ, y)) ρ) := by
  have hn_eq : max 1 ⌈T / Real.pi⌉₊ = ⌈T / Real.pi⌉₊ :=
    max_eq_right (Nat.ceil_pos.mpr (div_pos hT Real.pi_pos))
  let n : ℕ := max 1 ⌈T / Real.pi⌉₊
  have hn : 1 ≤ n := le_max_left 1 _
  obtain ⟨tStar, htStar_gt, P, E, hsol, hpos⟩ :=
    theorem1_smooth_existence hn hP₀ hE₀ hcond
  have hT_le_npi : T ≤ (n : ℝ) * Real.pi := by
    have h1 : T / Real.pi ≤ (⌈T / Real.pi⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈T / Real.pi⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_eq.symm.le
    exact (div_le_iff₀ Real.pi_pos).mp (h1.trans h2)
  have hsub : Icc 0 T ⊆ Icc 0 tStar := Icc_subset_Icc_right (hT_le_npi.trans htStar_gt.le)
  exact ⟨P, E, isColdPlasma1DCauchySolOn_mono hsub hsol,
    fun θ hθ ρ ↦ hpos θ (hsub hθ) ρ⟩

end

end

end Papers.arxiv_2510_16613
