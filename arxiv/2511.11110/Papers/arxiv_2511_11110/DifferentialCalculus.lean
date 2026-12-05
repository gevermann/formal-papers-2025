module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.RiemannStieltjesRadon

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Riemann-Stieltjes Differential Calculus, Radon-Nikodym Theorem 3.2, and Product Rule

This module develops the mixed Riemann-Stieltjes-Lebesgue differential calculus over oriented
hyperrectangles `[s, t]` in `Fin N → ℝ` under standard Lean axioms. It formalizes mixed
differentials `∫_s^t g(r) d_{-v} f(r) dr_v` via iterated Lebesgue outer integrals over `v` and
inner oriented Riemann-Stieltjes integrals over `vᶜ`, proves the 3D illustrative decomposition
(Example 2.25), proves the partial Radon-Nikodym theorem (Theorem 3.2), proves the multivariate
Riemann-Stieltjes product rule (Theorem 3.3), and derives the indefinite box-integral differential
identity (Lemma 3.4).

## Main declarations

* `Papers.arxiv_2511_11110.mixedRSIntegral` and
  `Papers.arxiv_2511_11110.mixedRSIntegral_eq_orientedSubBoxIntegral_rsIntegral`: mixed
  Riemann-Stieltjes-Lebesgue integral `∫_{s_v}^{t_v} (∫_{s_{-v}}^{t_{-v}} g(r) d_{-v} f(r)) dr_v`.
* `Papers.arxiv_2511_11110.mixedRSIntegral_compl_singleton_one` and
  `Papers.arxiv_2511_11110.mixedRSIntegral_3d_example`: single-coordinate RS differential
  formula and Example 2.25 (`N = 3`, `v = {0}`).
* `Papers.arxiv_2511_11110.rsIntegral_eq_mixedRSIntegral_mixedPartial`: partial Radon-Nikodym
  theorem (Theorem 3.2) equating `∫_s^t g(r) df(r)` and
  `∫_s^t g(r) d_{-v} f_{t_v}(r) dr_v` whenever `f` has continuous `v`-mixed partials and `g` has
  continuous full mixed partials.
* `Papers.arxiv_2511_11110.rsIntegral_mul_eq_sum_mixedRSIntegral`: multivariate Riemann-Stieltjes
  product rule (Theorem 3.3):
  `∫_s^t h(r) d(f(r) g(r)) = ∑ u, ∫_s^t h(r) f_{t_u}(r) d_{-u} g(r) dr_u`.
* `Papers.arxiv_2511_11110.rsIntegral_orientedSubBoxIntegral_indef` and
  `rsIntegral_indefBoxIncrement_eq_mixedRSIntegral`: Lemma 3.4 showing that integrating `h`
  against the indefinite box integral
  `F_v(t) = ∫_{a_v}^{t_v} [f(r)]_{a_{-v}}^{t_{-v}} dr_v` equals `∫_s^t h(r) d_{-v} f(r) dr_v`.

## Source correspondence

* Remark 2.24 & Example 2.25 (`versio6.tex`, lines 414–431): `mixedRSIntegral`,
  `mixedRSIntegral_3d_example`.
* Theorem 3.2 (`\label{theorem:radon2}`, lines 500–559):
  `rsIntegral_eq_mixedRSIntegral_mixedPartial`.
* Theorem 3.3 (`\label{theorem:productrule}`, lines 562–645):
  `rsIntegral_mul_eq_sum_mixedRSIntegral`.
* Lemma 3.4 (`\label{lemma:fundamental2}`, lines 647–707):
  `rsIntegral_orientedSubBoxIntegral_indef`, `rsIntegral_indefBoxIncrement_eq_mixedRSIntegral`.

## Formalization Notes

* **Lower-order mixed partial regularity (`Theorem 3.2` lines 500–559, `Theorem 3.3` lines
  562–645, `Lemma 3.4` lines 647–707)**: Continuity of only the top-order mixed partial does not
  yield continuous/integrable lower-order partials or `BVHK` regularity. Lean strengthens both
  `f` (`v`-partials) and `g` (all subsets) in Theorem 3.2, `f` and `h` in Theorem 3.3, and `g`
  in Lemma 3.4 to `HasContMixedPartialsOn`. See `MixedRegularityErrata.lean`
  (`not_exists_hasOrientedRSIntegral_theorem32_lemma34_oscillatory`,
  `not_integrable_theorem33_section32_oscillatorySnd2D`) and `README.md#formalization-notes` §1.
-/

public section

open scoped ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2511_11110

section MixedDifferentialCalculus

variable {N : ℕ}

/-! ### Helper box-integral and Fubini identities -/

private theorem subBoxSetIntegral_congr_fun {v : Finset (Fin N)} {g₁ g₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} (hz : z ∈ hyperrect s t)
    (h : ∀ r ∈ hyperrect s t, g₁ r = g₂ r) :
    subBoxSetIntegral v g₁ s t z = subBoxSetIntegral v g₂ s t z := by
  rw [subBoxSetIntegral_def, subBoxSetIntegral_def, subBoxIcc_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun u hu ↦ ?_
  rw [← subBoxIcc_def] at hu
  exact h _ (subBoxSplice_mem_hyperrect hz (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hu)

private theorem orientedSubBoxIntegral_congr_fun {v : Finset (Fin N)} {g₁ g₂ : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t))
    (h : ∀ r ∈ hyperrect (s ⊓ t) (s ⊔ t), g₁ r = g₂ r) :
    orientedSubBoxIntegral v g₁ s t z = orientedSubBoxIntegral v g₂ s t z := by
  rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def]
  exact congrArg (orientationSign v s t * ·) (subBoxSetIntegral_congr_fun hz h)

private theorem orientedSubBoxIntegral_const_mul {v : Finset (Fin N)} (c : ℝ)
    (g : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    orientedSubBoxIntegral v (fun r ↦ c * g r) s t z =
      c * orientedSubBoxIntegral v g s t z := by
  rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, subBoxSetIntegral_def,
    subBoxSetIntegral_def, MeasureTheory.integral_const_mul]
  ring

private theorem orientedSubBoxIntegral_finset_sum {ι : Type*} (I : Finset ι)
    {v : Finset (Fin N)} {g : ι → (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ∀ k ∈ I, ContinuousOn (g k) (hyperrect (s ⊓ t) (s ⊔ t)))
    (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    orientedSubBoxIntegral v (fun r ↦ ∑ k ∈ I, g k r) s t z =
      ∑ k ∈ I, orientedSubBoxIntegral v (g k) s t z := by
  classical
  have hint : ∀ k ∈ I,
      IntegrableOn (fun u ↦ g k (subBoxSplice v z u)) (subBoxIcc v (s ⊓ t) (s ⊔ t)) :=
    fun k hk ↦ integrableOn_subBoxIcc (hg k hk) hz (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  rw [orientedSubBoxIntegral_def, subBoxSetIntegral_def]
  change orientationSign v s t * ∫ u in subBoxIcc v (s ⊓ t) (s ⊔ t), ∑ k ∈ I,
      g k (subBoxSplice v z u) = _
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← subBoxSetIntegral_def, ← orientedSubBoxIntegral_def]

private theorem integrableOn_subBoxSplit {u w : Finset (Fin N)}
    {g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t) :
    IntegrableOn (fun p : (u → ℝ) × (w → ℝ) ↦
        g (subBoxSplice w (subBoxSplice u z p.1) p.2))
      (subBoxIcc u s t ×ˢ subBoxIcc w s t) := by
  have hfun : (fun p : (u → ℝ) × (w → ℝ) ↦ subBoxSplice w (subBoxSplice u z p.1) p.2) =
      fun p i ↦ if hiw : i ∈ w then p.2 ⟨i, hiw⟩
        else if hiu : i ∈ u then p.1 ⟨i, hiu⟩ else z i := by
    ext p i; rw [subBoxSplice_def, subBoxSplice_def]
  have hcont_sp : Continuous fun p : (u → ℝ) × (w → ℝ) ↦
      subBoxSplice w (subBoxSplice u z p.1) p.2 := by
    rw [hfun]
    refine continuous_pi fun i ↦ ?_
    by_cases hiw : i ∈ w
    · simp only [hiw, ↓reduceDIte]
      exact (continuous_apply (⟨i, hiw⟩ : ↥w)).comp continuous_snd
    · simp only [hiw, ↓reduceDIte]
      by_cases hiu : i ∈ u
      · simp only [hiu, ↓reduceDIte]
        exact (continuous_apply (⟨i, hiu⟩ : ↥u)).comp continuous_fst
      · simp only [hiu, ↓reduceDIte]; exact continuous_const
  refine (hg.comp hcont_sp.continuousOn ?_).integrableOn_compact
    ((isCompact_subBoxIcc u s t).prod (isCompact_subBoxIcc w s t))
  intro ⟨p1, p2⟩ ⟨hp1, hp2⟩
  refine subBoxSplice_mem_hyperrect ?_ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp2
  exact subBoxSplice_mem_hyperrect hz (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp1

private theorem continuousOn_subBoxSetIntegral_anchor {v : Finset (Fin N)}
    {g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hg : ContinuousOn g (hyperrect s t)) :
    ContinuousOn (fun z ↦ subBoxSetIntegral v g s t z) (hyperrect s t) := by
  intro z₀ hz₀
  have huc : UniformContinuousOn g (hyperrect s t) :=
    (isCompact_hyperrect s t).uniformContinuousOn_of_continuous hg
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let V : ℝ := volume.real (subBoxIcc v s t) + 1
  have hV_pos : 0 < V := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let η : ℝ := ε / V
  have hη_pos : 0 < η := div_pos hε hV_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  refine ⟨δ, hδ_pos, fun z hz hdist ↦ ?_⟩
  have hdist_sp : ∀ u ∈ subBoxIcc v s t, dist (subBoxSplice v z u) (subBoxSplice v z₀ u) < δ :=
    fun u _ ↦ by
      refine lt_of_le_of_lt ?_ hdist
      rw [dist_pi_le_iff dist_nonneg]
      intro i
      rw [subBoxSplice_def, subBoxSplice_def]
      dsimp only
      split_ifs with hiv
      · rw [dist_self]; exact dist_nonneg
      · exact dist_le_pi_dist z z₀ i
  have hint : IntegrableOn (fun u ↦ g (subBoxSplice v z u)) (subBoxIcc v s t) :=
    integrableOn_subBoxIcc hg hz (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  have hint₀ : IntegrableOn (fun u ↦ g (subBoxSplice v z₀ u)) (subBoxIcc v s t) :=
    integrableOn_subBoxIcc hg hz₀ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  have hint_const : IntegrableOn (fun _ : v → ℝ ↦ η) (subBoxIcc v s t) :=
    continuousOn_const.integrableOn_compact (isCompact_subBoxIcc v s t)
  have hmeas : MeasurableSet (subBoxIcc v s t) := by
    rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [Real.dist_eq, subBoxSetIntegral_def, subBoxSetIntegral_def, ← integral_sub hint hint₀]
  have hle : |∫ u in subBoxIcc v s t, (g (subBoxSplice v z u) - g (subBoxSplice v z₀ u))| ≤
      ∫ _ in subBoxIcc v s t, η := by
    calc
      |∫ u in subBoxIcc v s t, (g (subBoxSplice v z u) - g (subBoxSplice v z₀ u))| ≤
          ∫ u in subBoxIcc v s t, ‖g (subBoxSplice v z u) - g (subBoxSplice v z₀ u)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in subBoxIcc v s t, η := by
        refine setIntegral_mono_on (hint.sub hint₀).norm hint_const hmeas fun u hu ↦ ?_
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ _ (subBoxSplice_mem_hyperrect hz (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hu)
          _ (subBoxSplice_mem_hyperrect hz₀ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hu)
          (hdist_sp u hu)).le
  have hconst : (∫ _ in subBoxIcc v s t, η) = volume.real (subBoxIcc v s t) * η := by
    simp [smul_eq_mul]
  have hlt : volume.real (subBoxIcc v s t) * η < V * η :=
    mul_lt_mul_of_pos_right (lt_add_one _) hη_pos
  have hVη : V * η = ε := by dsimp [η]; field_simp [hV_pos.ne']
  linarith

private theorem continuousOn_orientedSubBoxIntegral_anchor {v : Finset (Fin N)}
    {g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t))) :
    ContinuousOn (fun z ↦ orientedSubBoxIntegral v g s t z) (hyperrect (s ⊓ t) (s ⊔ t)) := by
  simp only [orientedSubBoxIntegral_def]
  exact continuousOn_const.mul (continuousOn_subBoxSetIntegral_anchor hg)

private theorem continuousOn_subRectIncrement {v : Finset (Fin N)} {g : (Fin N → ℝ) → ℝ}
    {s t a b : Fin N → ℝ} (hg : ContinuousOn g (hyperrect s t))
    (ha : a ∈ hyperrect s t) (hb : b ∈ hyperrect s t) :
    ContinuousOn (fun z ↦ subRectIncrement v g a b z) (hyperrect s t) := by
  classical
  simp only [subRectIncrement_def]
  have hterm : ∀ q : Finset (Fin N), ContinuousOn
      (fun z ↦ (-1 : ℝ) ^ q.card * g (coordSplice v (coordSplice q a b) z)) (hyperrect s t) :=
    fun q ↦ by
      refine continuousOn_const.mul (hg.comp ?_ fun z hz ↦
        coordSplice_mem_hyperrect v (coordSplice_mem_hyperrect q ha hb) hz)
      refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
      have hcoord : (fun z : Fin N → ℝ ↦ coordSplice v (coordSplice q a b) z i) =
          fun z ↦ if i ∈ v then coordSplice q a b i else z i := by
        ext z; by_cases hiv : i ∈ v <;> simp [hiv]
      rw [hcoord]
      by_cases hiv : i ∈ v
      · simp only [hiv, ↓reduceIte]; exact continuous_const
      · simp only [hiv, ↓reduceIte]; exact continuous_apply i
  induction v.powerset using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert q S hqS ih =>
      have hsum : (fun z ↦ ∑ q' ∈ insert q S, (-1 : ℝ) ^ q'.card *
            g (coordSplice v (coordSplice q' a b) z)) =
          fun z ↦ (-1 : ℝ) ^ q.card * g (coordSplice v (coordSplice q a b) z) +
            ∑ q' ∈ S, (-1 : ℝ) ^ q'.card * g (coordSplice v (coordSplice q' a b) z) :=
        funext fun _ ↦ Finset.sum_insert hqS
      rw [hsum]
      exact (hterm q).add ih

private theorem subRectIncrement_congr_hyperrect {v : Finset (Fin N)} {f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s t a b z : Fin N → ℝ} (ha : a ∈ hyperrect s t) (hb : b ∈ hyperrect s t)
    (hz : z ∈ hyperrect s t) (h : ∀ r ∈ hyperrect s t, f₁ r = f₂ r) :
    subRectIncrement v f₁ a b z = subRectIncrement v f₂ a b z := by
  rw [subRectIncrement_def, subRectIncrement_def]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg ((-1 : ℝ) ^ q.card * ·) (h _ ?_)
  exact coordSplice_mem_hyperrect v (coordSplice_mem_hyperrect q ha hb) hz

private def unionLeftEquiv {u w : Finset (Fin N)} :
    {i : ↥(u ∪ w) // i.1 ∈ u} ≃ ↥u where
  toFun i := ⟨i.1.1, i.2⟩
  invFun j := ⟨⟨j.1, Finset.mem_union_left w j.2⟩, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def unionRightEquiv {u w : Finset (Fin N)} (huw : Disjoint u w) :
    {i : ↥(u ∪ w) // i.1 ∉ u} ≃ ↥w where
  toFun i := ⟨i.1.1, (Finset.mem_union.mp i.1.2).resolve_left i.2⟩
  invFun j := ⟨⟨j.1, Finset.mem_union_right u j.2⟩, Finset.disjoint_right.mp huw j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem subBoxSetIntegral_union {u w : Finset (Fin N)} (huw : Disjoint u w)
    {g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t) :
    subBoxSetIntegral (u ∪ w) g s t z =
      subBoxSetIntegral u (fun r ↦ subBoxSetIntegral w g s t r) s t z := by
  let eU : (↥u → ℝ) ≃ᵐ ({i : ↥(u ∪ w) // i.1 ∈ u} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {i : ↥(u ∪ w) // i.1 ∈ u} ↦ ℝ) unionLeftEquiv.symm
  let eW : (↥w → ℝ) ≃ᵐ ({i : ↥(u ∪ w) // i.1 ∉ u} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {i : ↥(u ∪ w) // i.1 ∉ u} ↦ ℝ) (unionRightEquiv huw).symm
  let ePair : (↥u → ℝ) × (↥w → ℝ) ≃ᵐ
      ({i : ↥(u ∪ w) // i.1 ∈ u} → ℝ) × ({i : ↥(u ∪ w) // i.1 ∉ u} → ℝ) :=
    eU.prodCongr eW
  let eMeas : ((u → ℝ) × (w → ℝ)) ≃ᵐ (↥(u ∪ w) → ℝ) :=
    ePair.trans (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : ↥(u ∪ w) ↦ ℝ) (fun i : ↥(u ∪ w) ↦ i.1 ∈ u)).symm
  have hmp : MeasurePreserving eMeas volume volume := by
    have h1 := (MeasureTheory.volume_preserving_piEquivPiSubtypeProd
      (fun _ : ↥(u ∪ w) ↦ ℝ) (fun i : ↥(u ∪ w) ↦ i.1 ∈ u)).symm
    have hU := MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : {i : ↥(u ∪ w) // i.1 ∈ u} ↦ ℝ) unionLeftEquiv.symm
    have hW := MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : {i : ↥(u ∪ w) // i.1 ∉ u} ↦ ℝ) (unionRightEquiv huw).symm
    rw [Measure.volume_eq_prod] at h1 ⊢
    exact h1.comp (hU.prod hW)
  have heMeas_apply : ∀ (p1 : u → ℝ) (p2 : w → ℝ) (i : ↥(u ∪ w)),
      eMeas (p1, p2) i =
        if hiu : i.1 ∈ u then p1 ⟨i.1, hiu⟩
        else p2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hiu⟩ := fun p1 p2 i ↦ by
    by_cases hiu : i.1 ∈ u
    · simp only [eMeas, ePair, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hiu, ↓reduceDIte]
      change eU p1 ⟨i, hiu⟩ = p1 ⟨i.1, hiu⟩
      simp [eU, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, unionLeftEquiv]
    · simp only [eMeas, ePair, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hiu, ↓reduceDIte]
      change eW p2 ⟨i, hiu⟩ = p2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hiu⟩
      simp [eW, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, unionRightEquiv]
  have hpre : eMeas ⁻¹' subBoxIcc (u ∪ w) s t = subBoxIcc u s t ×ˢ subBoxIcc w s t := by
    ext ⟨p1, p2⟩
    simp only [Set.mem_preimage, subBoxIcc_def, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := h ⟨i.1, Finset.mem_union_left w i.2⟩
        rw [heMeas_apply] at h1
        simpa [i.2] using h1
      · have h2 := h ⟨i.1, Finset.mem_union_right u i.2⟩
        rw [heMeas_apply] at h2
        have hni : i.1 ∉ u := Finset.disjoint_right.mp huw i.2
        simpa [hni] using h2
    · rintro ⟨h1, h2⟩ i
      rw [heMeas_apply]
      split_ifs with hiu
      · exact h1 ⟨i.1, hiu⟩
      · exact h2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hiu⟩
  have hsp : ∀ p : (u → ℝ) × (w → ℝ),
      subBoxSplice (u ∪ w) z (eMeas p) = subBoxSplice w (subBoxSplice u z p.1) p.2 :=
    fun ⟨p1, p2⟩ ↦ by
      ext i; rw [subBoxSplice_def, subBoxSplice_def, subBoxSplice_def]
      by_cases hiw : i ∈ w
      · have hni : i ∉ u := Finset.disjoint_right.mp huw hiw
        have hiuw : i ∈ u ∪ w := Finset.mem_union_right u hiw
        simp only [hiuw, hiw, ↓reduceDIte]
        rw [heMeas_apply]
        simp [hni]
      · by_cases hiu : i ∈ u
        · have hiuw : i ∈ u ∪ w := Finset.mem_union_left w hiu
          simp only [hiuw, hiw, hiu, ↓reduceDIte]
          rw [heMeas_apply]
          simp [hiu]
        · have hniuw : i ∉ u ∪ w := by simp [hiu, hiw]
          simp [hniuw, hiw, hiu]
  have hint := integrableOn_subBoxSplit (u := u) (w := w) hg hz
  rw [subBoxSetIntegral_def, ← hmp.setIntegral_preimage_emb eMeas.measurableEmbedding, hpre]
  simp_rw [hsp]
  rw [Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hint
  rw [setIntegral_prod _ hint]
  dsimp only
  rw [subBoxSetIntegral_def (v := u)]
  refine setIntegral_congr_fun ?_ fun p _ ↦ ?_
  · rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  · rw [← subBoxSetIntegral_def]

private theorem orientedSubBoxIntegral_union {u w : Finset (Fin N)} (huw : Disjoint u w)
    {g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t))) (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    orientedSubBoxIntegral (u ∪ w) g s t z =
      orientedSubBoxIntegral u (fun r ↦ orientedSubBoxIntegral w g s t r) s t z := by
  have hsign : orientationSign (u ∪ w) s t =
      orientationSign u s t * orientationSign w s t := by
    simp only [orientationSign_def]
    have hd : Disjoint {i ∈ u | t i < s i} {i ∈ w | t i < s i} :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        Finset.disjoint_left.mp huw (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hun : {i ∈ u ∪ w | t i < s i} = {i ∈ u | t i < s i} ∪ {i ∈ w | t i < s i} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hun, Finset.card_union_of_disjoint hd, pow_add]
  rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, hsign,
    subBoxSetIntegral_union huw hg hz]
  simp_rw [orientedSubBoxIntegral_def]
  rw [subBoxSetIntegral_def, subBoxSetIntegral_def, MeasureTheory.integral_const_mul]
  ring

private theorem orientedSubBoxIntegral_comm {u w : Finset (Fin N)} (huw : Disjoint u w)
    {g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t))) (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    orientedSubBoxIntegral u (fun r ↦ orientedSubBoxIntegral w g s t r) s t z =
      orientedSubBoxIntegral w (fun r ↦ orientedSubBoxIntegral u g s t r) s t z := by
  rw [← orientedSubBoxIntegral_union huw hg hz, Finset.union_comm,
    orientedSubBoxIntegral_union huw.symm hg hz]

private theorem subBoxSetIntegral_subRectIncrement_comm {u w : Finset (Fin N)} (huw : Disjoint u w)
    {g : (Fin N → ℝ) → ℝ} {s t a b z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (ha : a ∈ hyperrect s t) (hb : b ∈ hyperrect s t) :
    subBoxSetIntegral u (fun r ↦ subRectIncrement w g a b r) s t z =
      subRectIncrement w (fun r ↦ subBoxSetIntegral u g s t r) a b z := by
  simp only [subRectIncrement_def]
  have hint : ∀ q ∈ w.powerset,
      IntegrableOn (fun p ↦ (-1 : ℝ) ^ q.card *
          g (coordSplice w (coordSplice q a b) (subBoxSplice u z p)))
        (subBoxIcc u s t) := fun q _ ↦ by
    have hfun : (fun p : u → ℝ ↦ coordSplice w (coordSplice q a b) (subBoxSplice u z p)) =
        fun p i ↦ if hiw : i ∈ w then coordSplice q a b i
          else if hiu : i ∈ u then p ⟨i, hiu⟩ else z i := by
      ext p i
      by_cases hiw : i ∈ w
      · rw [coordSplice_of_mem (coordSplice q a b) (subBoxSplice u z p) hiw]
        simp only [hiw, ↓reduceDIte]
      · rw [coordSplice_of_notMem (coordSplice q a b) (subBoxSplice u z p) hiw, subBoxSplice_def]
        simp only [hiw, ↓reduceDIte]
    have hcont : Continuous (fun p : u → ℝ ↦
        coordSplice w (coordSplice q a b) (subBoxSplice u z p)) := by
      rw [hfun]
      refine continuous_pi fun i ↦ ?_
      by_cases hiw : i ∈ w
      · simp only [hiw, ↓reduceDIte]; exact continuous_const
      · by_cases hiu : i ∈ u
        · simp only [hiw, hiu, ↓reduceDIte]
          exact continuous_apply (⟨i, hiu⟩ : ↥u)
        · simp only [hiw, hiu, ↓reduceDIte]; exact continuous_const
    refine (continuousOn_const.mul (hg.comp hcont.continuousOn fun p hp ↦ ?_)).integrableOn_compact
      (isCompact_subBoxIcc u s t)
    refine coordSplice_mem_hyperrect w (coordSplice_mem_hyperrect q ha hb) ?_
    exact subBoxSplice_mem_hyperrect hz (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp
  rw [subBoxSetIntegral_def]
  change (∫ p in subBoxIcc u s t, ∑ q ∈ w.powerset,
      (-1 : ℝ) ^ q.card * g (coordSplice w (coordSplice q a b) (subBoxSplice u z p))) = _
  rw [integral_finsetSum _ fun q hq ↦ hint q hq]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hsp : ∀ p : u → ℝ,
      coordSplice w (coordSplice q a b) (subBoxSplice u z p) =
        subBoxSplice u (coordSplice w (coordSplice q a b) z) p :=
    fun p ↦ by
      ext i
      by_cases hiw : i ∈ w
      · have hiu : i ∉ u := Finset.disjoint_right.mp huw hiw
        rw [coordSplice_of_mem (coordSplice q a b) (subBoxSplice u z p) hiw, subBoxSplice_def]
        simp only [hiu, ↓reduceDIte, coordSplice_of_mem (coordSplice q a b) z hiw]
      · rw [coordSplice_of_notMem (coordSplice q a b) (subBoxSplice u z p) hiw,
          subBoxSplice_def, subBoxSplice_def]
        by_cases hiu : i ∈ u
        · simp only [hiu, ↓reduceDIte]
        · simp only [hiu, ↓reduceDIte, coordSplice_of_notMem (coordSplice q a b) z hiw]
  simp_rw [hsp]
  rw [← subBoxSetIntegral_def]

private theorem orientedSubBoxIntegral_subRectIncrement_comm {u w : Finset (Fin N)}
    (huw : Disjoint u w) {g : (Fin N → ℝ) → ℝ} {s t a b z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t))) (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t))
    (ha : a ∈ hyperrect (s ⊓ t) (s ⊔ t)) (hb : b ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    orientedSubBoxIntegral u (fun r ↦ subRectIncrement w g a b r) s t z =
      subRectIncrement w (fun r ↦ orientedSubBoxIntegral u g s t r) a b z := by
  rw [orientedSubBoxIntegral_def, subBoxSetIntegral_subRectIncrement_comm huw hg hz ha hb]
  simp_rw [orientedSubBoxIntegral_def, subRectIncrement_const_mul]

private theorem subBoxSetIntegral_singleton_eq_intervalIntegral (j : Fin N)
    (φ : (Fin N → ℝ) → ℝ) (a b z : Fin N → ℝ) :
    subBoxSetIntegral ({j} : Finset (Fin N)) φ a b z =
      ∫ c in Set.Icc (a j) (b j), φ (Function.update z j c) := by
  let e : ℝ ≃ᵐ (↥({j} : Finset (Fin N)) → ℝ) :=
    (MeasurableEquiv.funUnique (↥({j} : Finset (Fin N))) ℝ).symm
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (↥({j} : Finset (Fin N))) ℝ).symm
  have hpre : e ⁻¹' subBoxIcc ({j} : Finset (Fin N)) a b = Set.Icc (a j) (b j) := by
    ext x
    simp only [Set.mem_preimage, subBoxIcc_def, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, e, MeasurableEquiv.funUnique_symm_apply]
    exact ⟨fun h ↦ h ⟨j, Finset.mem_singleton_self j⟩,
      fun h ⟨i, hi⟩ ↦ (Finset.mem_singleton.mp hi) ▸ h⟩
  have hsp : ∀ c : ℝ, subBoxSplice ({j} : Finset (Fin N)) z (e c) = Function.update z j c :=
    fun c ↦ by
      ext i; rw [subBoxSplice_def]; by_cases hij : i = j
      · subst hij; simp [e]
      · have hni : i ∉ ({j} : Finset (Fin N)) := by simp [hij]
        simp [hni, hij]
  rw [subBoxSetIntegral_def, ← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
  simp_rw [hsp]

/-! ### Mixed Riemann-Stieltjes-Lebesgue integral API and Example 2.25 -/

/-- Mixed Riemann-Stieltjes-Lebesgue integral `∫_s^t g(r) d_{-v} f(r) dr_v`, integrating the
`(vᶜ)`-dimensional oriented sub-RS integral `subRSIntegral vᶜ g f s t` over the `v`-coordinates
`[s_v, t_v]` with orientation sign `orientationSign v s t`. -/
noncomputable def mixedRSIntegral (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) : ℝ :=
  orientedSubBoxIntegral v (fun z ↦ subRSIntegral vᶜ g f s t z) s t t

theorem mixedRSIntegral_def (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    mixedRSIntegral v g f s t =
      orientedSubBoxIntegral v (fun z ↦ subRSIntegral vᶜ g f s t z) s t t := by
  rfl

@[simp]
theorem mixedRSIntegral_empty (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    mixedRSIntegral ∅ g f s t = rsIntegral g f s t := by
  simp [mixedRSIntegral, rsIntegral_def, Finset.compl_empty]

@[simp]
theorem mixedRSIntegral_univ (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    mixedRSIntegral Finset.univ g f s t =
      orientationSign Finset.univ s t *
        ∫ r in hyperrect (s ⊓ t) (s ⊔ t), g r * f r := by
  rw [mixedRSIntegral, orientedSubBoxIntegral_def, subBoxSetIntegral_univ_eq_integral_hyperrect]
  congr 1
  have hmeas : MeasurableSet (hyperrect (s ⊓ t) (s ⊔ t)) := by
    rw [hyperrect_def]; exact measurableSet_Icc
  refine setIntegral_congr_fun hmeas fun r _ ↦ ?_
  rw [Finset.compl_univ, subRSIntegral_empty]

theorem mixedRSIntegral_eq_orientedSubBoxIntegral_rsIntegral (v : Finset (Fin N))
    (g f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    mixedRSIntegral v g f s t =
      orientedSubBoxIntegral v (fun z ↦ subRSIntegral vᶜ g f s t z) s t t := by
  rfl

theorem mixedRSIntegral_of_le (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (hst : ∀ m, s m ≤ t m) :
    mixedRSIntegral v g f s t =
      subBoxSetIntegral v (fun z ↦ subRSIntegral vᶜ g f s t z) s t t := by
  rw [mixedRSIntegral, orientedSubBoxIntegral_of_le v (fun z ↦ subRSIntegral vᶜ g f s t z)
    (fun m _ ↦ hst m) t]

/-- When `vᶜ` is a singleton `{j}`, integrating the constant function `1` in `mixedRSIntegral`
evaluates to the oriented `v`-box integral of `coordDiff j (s j) (t j) f`. -/
theorem mixedRSIntegral_compl_singleton_one (j : Fin N) (f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) :
    mixedRSIntegral ({j}ᶜ) (fun _ ↦ 1) f s t =
      orientedSubBoxIntegral ({j}ᶜ)
        (fun z ↦ f (Function.update z j (t j)) - f (Function.update z j (s j))) s t t := by
  rw [mixedRSIntegral_def, orientedSubBoxIntegral_def, orientedSubBoxIntegral_def]
  congr 1
  refine subBoxSetIntegral_congr_fun (right_mem_hyperrect_inf_sup s t) fun z _ ↦ ?_
  have hcompl : ({j}ᶜ : Finset (Fin N))ᶜ = {j} := compl_compl {j}
  rw [hcompl, (hasOrientedSubRSIntegral_one ({j} : Finset (Fin N)) f s t z).subRSIntegral_eq,
    subRectIncrement_singleton, coordDiff_apply]

/-- Three-dimensional mixed differential evaluation: in dimension `N = 3`, the mixed differential
`d_{\{1,2\}} X(s) ds_0` integrated from `0` to `t` with integrand `1` evaluates to the oriented 1D
integral over `[min 0 (t 0), max 0 (t 0)]` of the `(1, 2)`-rectangular increment
`X(s_0, t_1, t_2) - X(s_0, t_1, 0) - X(s_0, 0, t_2) + X(s_0, 0, 0)`. -/
theorem mixedRSIntegral_3d_example (X : (Fin 3 → ℝ) → ℝ) (t : Fin 3 → ℝ) :
    mixedRSIntegral ({0} : Finset (Fin 3)) (fun _ ↦ 1) X 0 t =
      orientationSign ({0} : Finset (Fin 3)) 0 t *
        ∫ r in Set.Icc (min 0 (t 0)) (max 0 (t 0)),
          (X ![r, t 1, t 2] - X ![r, t 1, 0] - X ![r, 0, t 2] + X ![r, 0, 0]) := by
  rw [mixedRSIntegral_def, orientedSubBoxIntegral_def]
  congr 1
  have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  rw [hcompl, subBoxSetIntegral_singleton_eq_intervalIntegral]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
  rw [(hasOrientedSubRSIntegral_one ({1, 2} : Finset (Fin 3)) X 0 t
    (Function.update t 0 r)).subRSIntegral_eq, subRectIncrement_def]
  have hpow : ({1, 2} : Finset (Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  rw [hpow]
  have hsum : (∑ w ∈ ({∅, {1}, {2}, {1, 2}} : Finset (Finset (Fin 3))),
        (-1 : ℝ) ^ w.card *
          X (coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice w 0 t)
            (Function.update t 0 r))) =
      X (coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice ∅ 0 t) (Function.update t 0 r)) -
        X (coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice {1} 0 t) (Function.update t 0 r)) -
        X (coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice {2} 0 t) (Function.update t 0 r)) +
        X (coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice {1, 2} 0 t)
          (Function.update t 0 r)) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring
  rw [hsum]
  have h00 : coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice ∅ 0 t) (Function.update t 0 r) =
      ![r, t 1, t 2] := by ext i; fin_cases i <;> simp
  have h01 : coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice {1} 0 t) (Function.update t 0 r) =
      ![r, 0, t 2] := by ext i; fin_cases i <;> simp
  have h10 : coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice {2} 0 t) (Function.update t 0 r) =
      ![r, t 1, 0] := by ext i; fin_cases i <;> simp
  have h11 : coordSplice ({1, 2} : Finset (Fin 3)) (coordSplice {1, 2} 0 t)
      (Function.update t 0 r) = ![r, 0, 0] := by ext i; fin_cases i <;> simp
  rw [h00, h01, h10, h11]
  ring

/-! ### Smooth integration by parts and Partial Radon-Nikodym theorem (Theorem 3.2) -/

private theorem orientationSign_sdiff_mul_self {u q : Finset (Fin N)} (hqu : q ⊆ u)
    (s t : Fin N → ℝ) :
    orientationSign u s t * orientationSign (u \ q) s t = orientationSign q s t := by
  have hdisj : Disjoint q (u \ q) := disjoint_sdiff_self_right
  have hsplit : orientationSign u s t = orientationSign q s t * orientationSign (u \ q) s t := by
    simp only [orientationSign_def]
    have hd : Disjoint {i ∈ q | t i < s i} {i ∈ u \ q | t i < s i} :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hfilt : {i ∈ u | t i < s i} = {i ∈ q | t i < s i} ∪ {i ∈ u \ q | t i < s i} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hiu, hlt⟩
        by_cases hiq : i ∈ q
        · exact Or.inl ⟨hiq, hlt⟩
        · exact Or.inr ⟨⟨hiu, hiq⟩, hlt⟩
      · rintro (⟨hiq, hlt⟩ | ⟨⟨hiu, _⟩, hlt⟩)
        · exact ⟨hqu hiq, hlt⟩
        · exact ⟨hiu, hlt⟩
    rw [hfilt, Finset.card_union_of_disjoint hd, pow_add]
  rw [hsplit, mul_assoc, orientationSign_mul_self, mul_one]

/-- Smooth sub-grid integration by parts formula: for any `u`, continuous `f` on `[s⊓t, s⊔t]`,
and `g` with continuous mixed partials along `u` on `[s⊓t, s⊔t]`,
`HasOrientedSubRSIntegral u g f s t z` holds at every `z ∈ [s⊓t, s⊔t]` with explicit value
`∑ q ⊆ u, (-1)^|q| [ ∫_{[s_q, t_q]} f(r) g_{t_q}(r) dr_q ]_{s_{u\q}}^{t_{u\q}}`. -/
theorem hasOrientedSubRSIntegral_of_cont_smooth {u : Finset (Fin N)}
    {f g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hf : ContinuousOn f (hyperrect (s ⊓ t) (s ⊔ t)))
    (hg : HasContMixedPartialsOn u g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    HasOrientedSubRSIntegral u g f s t z
      (∑ q ∈ u.powerset, (-1 : ℝ) ^ q.card *
        subRectIncrement (u \ q)
          (fun r ↦ orientedSubBoxIntegral q (fun x ↦ f x * mixedPartial q g x) s t r) s t z) := by
  by_cases hu : u = ∅
  · subst hu
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      Finset.sdiff_empty, subRectIncrement_empty, orientedSubBoxIntegral_empty,
      mixedPartial_empty, hasOrientedSubRSIntegral_empty_iff]
    ring
  have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu
  let J : Finset (Fin N) → Finset (Fin N) → ℝ := fun q w ↦
    orientationSign q s t *
      orientedSubBoxIntegral q (fun x ↦ f x * mixedPartial q g x) s t
        (coordSplice (u \ q) (coordSplice w (s ⊓ t) (s ⊔ t)) z)
  have hJ : ∀ q ∈ u.powerset.erase ∅, ∀ w ∈ (u \ q).powerset,
      HasSubRestrictedRSIntegral q f g (s ⊓ t) (s ⊔ t)
        (coordSplice (u \ q) (coordSplice w (s ⊓ t) (s ⊔ t)) z) (J q w) := by
    intro q hq w _
    have hq_ne : q.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hq).1
    have hq_sub : q ⊆ u := Finset.mem_powerset.mp (Finset.mem_erase.mp hq).2
    have h_or := hasOrientedSubRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial
      (v := q) (g := f) (f := g) (s := s) (t := t)
      (z := coordSplice (u \ q) (coordSplice w (s ⊓ t) (s ⊔ t)) z) hf (hg.mono_finset hq_sub)
      (coordSplice_mem_hyperrect (u \ q)
        (coordSplice_mem_hyperrect w (left_mem_hyperrect (fun _ ↦ inf_le_sup))
          (right_mem_hyperrect (fun _ ↦ inf_le_sup))) hz)
    rwa [hasOrientedSubRSIntegral_of_nonempty_iff hq_ne] at h_or
  have hres := hasSubRestrictedRSIntegral_by_parts_anchor (u := u) (f := g) (g := f)
    (s := s ⊓ t) (t := s ⊔ t) (z := z) (fun _ _ ↦ inf_le_sup) J hJ
  rw [hasOrientedSubRSIntegral_of_nonempty_iff hu_ne]
  have hval : orientationSign u s t *
        (∑ q ∈ u.powerset, (-1 : ℝ) ^ q.card *
          subRectIncrement (u \ q)
            (fun r ↦ orientedSubBoxIntegral q (fun x ↦ f x * mixedPartial q g x) s t r) s t z) =
      subRectIncrement u (fun r ↦ g r * f r) (s ⊓ t) (s ⊔ t) z +
        ∑ q ∈ u.powerset.erase ∅, (-1 : ℝ) ^ q.card *
          ∑ w ∈ (u \ q).powerset, (-1 : ℝ) ^ w.card * J q w := by
    rw [← Finset.add_sum_erase u.powerset _ (Finset.empty_mem_powerset u), mul_add,
      Finset.mul_sum]
    congr 1
    · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty,
        orientedSubBoxIntegral_empty, mixedPartial_empty]
      rw [subRectIncrement_eq_orientationSign_mul_inf_sup u _ s t z, ← mul_assoc,
        orientationSign_mul_self, one_mul]
      exact subRectIncrement_congr (fun _ ↦ mul_comm _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_sub : q ⊆ u := Finset.mem_powerset.mp (Finset.mem_erase.mp hq).2
      rw [mul_left_comm, subRectIncrement_eq_orientationSign_mul_inf_sup (u \ q) _ s t z,
        ← mul_assoc (orientationSign u s t), orientationSign_sdiff_mul_self hq_sub s t]
      congr 1
      rw [subRectIncrement_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [J]
      ring
  rw [hval]
  exact hres

theorem subRSIntegral_of_cont_smooth {u : Finset (Fin N)}
    {f g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hf : ContinuousOn f (hyperrect (s ⊓ t) (s ⊔ t)))
    (hg : HasContMixedPartialsOn u g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    subRSIntegral u g f s t z =
      ∑ q ∈ u.powerset, (-1 : ℝ) ^ q.card *
        subRectIncrement (u \ q)
          (fun r ↦ orientedSubBoxIntegral q (fun x ↦ f x * mixedPartial q g x) s t r) s t z :=
  (hasOrientedSubRSIntegral_of_cont_smooth hf hg hz).subRSIntegral_eq

private theorem subRectIncrement_pair_union {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (φ : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    subRectIncrement A (fun r ↦ subRectIncrement B φ s t r) s t z =
      subRectIncrement (A ∪ B) φ s t z := by
  rw [Finset.union_comm]
  exact subRectIncrement_disjoint_union hAB.symm φ s t z

/-- Partial Radon-Nikodym formula:
for any coordinate subset `v : Finset (Fin N)`, if `f` has continuous `v`-mixed partial
derivatives on `hyperrect (s ⊓ t) (s ⊔ t)` and `g` has continuous mixed partials of all orders on
`hyperrect (s ⊓ t) (s ⊔ t)`, then both `rsIntegral g f s t` and all inner `(vᶜ)`-dimensional
sub-RS integrals `subRSIntegral vᶜ g (mixedPartial v f) s t z` (`z ∈ hyperrect (s ⊓ t) (s ⊔ t)`)
exist and satisfy `rsIntegral g f s t = mixedRSIntegral v g (mixedPartial v f) s t`. -/
theorem rsIntegral_eq_mixedRSIntegral_mixedPartial (v : Finset (Fin N))
    {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hf : HasContMixedPartialsOn v f (hyperrect (s ⊓ t) (s ⊔ t)))
    (hg : HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t))) :
    (∃ I, HasOrientedRSIntegral g f s t I) ∧
    (∀ z ∈ hyperrect (s ⊓ t) (s ⊔ t),
      ∃ I, HasOrientedSubRSIntegral vᶜ g (mixedPartial v f) s t z I) ∧
    rsIntegral g f s t = mixedRSIntegral v g (mixedPartial v f) s t := by
  have hz_t : t ∈ hyperrect (s ⊓ t) (s ⊔ t) := right_mem_hyperrect_inf_sup s t
  have hs_mem : s ∈ hyperrect (s ⊓ t) (s ⊔ t) := left_mem_hyperrect_inf_sup s t
  have hf_cont : ContinuousOn f (hyperrect (s ⊓ t) (s ⊔ t)) := by
    simpa [mixedPartial_empty] using hf.continuousOn_mixedPartial (Finset.empty_subset v)
  have hfv_cont : ContinuousOn (mixedPartial v f) (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hf.continuousOn_mixedPartial Subset.rfl
  refine ⟨⟨_, hasOrientedRSIntegral_def g f s t _ ▸
      hasOrientedSubRSIntegral_of_cont_smooth hf_cont hg hz_t⟩,
    fun z hz ↦ ⟨_, hasOrientedSubRSIntegral_of_cont_smooth hfv_cont
      (hg.mono_finset (Finset.subset_univ _)) hz⟩, ?_⟩
  have hlhs_val : rsIntegral g f s t =
      ∑ q ∈ (Finset.univ : Finset (Fin N)).powerset, (-1 : ℝ) ^ q.card *
        subRectIncrement qᶜ
          (fun r ↦ orientedSubBoxIntegral q (fun x ↦ f x * mixedPartial q g x) s t r) s t t := by
    rw [rsIntegral_def, subRSIntegral_of_cont_smooth hf_cont hg hz_t]
    simp only [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  have hrhs_in : ∀ z ∈ hyperrect (s ⊓ t) (s ⊔ t),
      subRSIntegral vᶜ g (mixedPartial v f) s t z =
        ∑ u ∈ vᶜ.powerset, (-1 : ℝ) ^ u.card *
          subRectIncrement (vᶜ \ u)
            (fun r ↦ orientedSubBoxIntegral u
              (fun x ↦ mixedPartial v f x * mixedPartial u g x) s t r) s t z := fun z hz ↦
    subRSIntegral_of_cont_smooth hfv_cont (hg.mono_finset (Finset.subset_univ _)) hz
  have hrhs_cont : ∀ u ∈ vᶜ.powerset,
      ContinuousOn (fun z ↦ (-1 : ℝ) ^ u.card * subRectIncrement (vᶜ \ u)
        (fun r ↦ orientedSubBoxIntegral u (fun x ↦ mixedPartial v f x * mixedPartial u g x)
          s t r) s t z) (hyperrect (s ⊓ t) (s ⊔ t)) := fun u _ ↦ by
    refine continuousOn_const.mul (continuousOn_subRectIncrement ?_ hs_mem hz_t)
    exact continuousOn_orientedSubBoxIntegral_anchor
      (hfv_cont.mul (hg.continuousOn_mixedPartial (Finset.subset_univ u)))
  have hstep1 : mixedRSIntegral v g (mixedPartial v f) s t =
      ∑ u ∈ vᶜ.powerset, (-1 : ℝ) ^ u.card *
        subRectIncrement (vᶜ \ u)
          (fun r ↦ orientedSubBoxIntegral u (fun r₁ ↦ orientedSubBoxIntegral v
            (fun x ↦ mixedPartial u g x * mixedPartial v f x) s t r₁) s t r) s t t := by
    rw [mixedRSIntegral_def, orientedSubBoxIntegral_congr_fun hz_t hrhs_in,
      orientedSubBoxIntegral_finset_sum vᶜ.powerset hrhs_cont hz_t]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_compl : u ⊆ vᶜ := Finset.mem_powerset.mp hu
    have hdisj_vu : Disjoint v u := disjoint_compl_right.mono_right hu_compl
    have hdisj_vcu : Disjoint v (vᶜ \ u) :=
      disjoint_compl_right.mono_right Finset.sdiff_subset
    have hcont_prod : ContinuousOn (fun x ↦ mixedPartial v f x * mixedPartial u g x)
        (hyperrect (s ⊓ t) (s ⊔ t)) :=
      hfv_cont.mul (hg.continuousOn_mixedPartial (Finset.subset_univ u))
    rw [orientedSubBoxIntegral_const_mul,
      orientedSubBoxIntegral_subRectIncrement_comm hdisj_vcu
        (continuousOn_orientedSubBoxIntegral_anchor hcont_prod) hz_t hs_mem hz_t]
    congr 1
    refine subRectIncrement_congr_hyperrect hs_mem hz_t hz_t fun r hr ↦ ?_
    have hrw_prod : (fun x ↦ mixedPartial v f x * mixedPartial u g x) =
        fun x ↦ mixedPartial u g x * mixedPartial v f x := funext fun x ↦ mul_comm _ _
    rw [hrw_prod]
    exact orientedSubBoxIntegral_comm hdisj_vu
      ((hg.continuousOn_mixedPartial (Finset.subset_univ u)).mul hfv_cont) hr
  have hstep2 : ∀ u ∈ vᶜ.powerset, ∀ r ∈ hyperrect (s ⊓ t) (s ⊔ t),
      orientedSubBoxIntegral v (fun x ↦ mixedPartial u g x * mixedPartial v f x) s t r =
        ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card *
          subRectIncrement (v \ w)
            (fun y ↦ orientedSubBoxIntegral w
              (fun x ↦ f x * mixedPartial (u ∪ w) g x) s t y) s t r := by
    intro u hu r hr
    have hu_compl : u ⊆ vᶜ := Finset.mem_powerset.mp hu
    have hdisj_uv : Disjoint u v := disjoint_compl_left.mono_left hu_compl
    have hg_uv : HasContMixedPartialsOn (u ∪ v) g (hyperrect (s ⊓ t) (s ⊔ t)) :=
      hg.mono_finset (Finset.subset_univ _)
    have hgu_v : HasContMixedPartialsOn v (mixedPartial u g) (hyperrect (s ⊓ t) (s ⊔ t)) :=
      hg_uv.mixedPartial_disjoint hdisj_uv
    have h1 := hasOrientedSubRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial
      (hg.continuousOn_mixedPartial (Finset.subset_univ u)) hf hr
    have h2 := hasOrientedSubRSIntegral_of_cont_smooth hf_cont hgu_v hr
    rw [h1.unique h2]
    refine Finset.sum_congr rfl fun w hw ↦ congrArg ((-1 : ℝ) ^ w.card * ·) ?_
    have hwv : w ⊆ v := Finset.mem_powerset.mp hw
    have hdisj_uw : Disjoint u w := hdisj_uv.mono_right hwv
    have hg_uw : HasContMixedPartialsOn (u ∪ w) g (hyperrect (s ⊓ t) (s ⊔ t)) :=
      hg.mono_finset (Finset.subset_univ _)
    refine subRectIncrement_congr_hyperrect hs_mem hz_t hr fun y hy ↦ ?_
    refine orientedSubBoxIntegral_congr_fun hy fun x hx ↦ ?_
    rw [mixedPartial_disjoint_union hg_uw hdisj_uw x hx]
  have hstep3 : mixedRSIntegral v g (mixedPartial v f) s t =
      ∑ u ∈ vᶜ.powerset, ∑ w ∈ v.powerset, (-1 : ℝ) ^ (u ∪ w).card *
        subRectIncrement ((u ∪ w)ᶜ)
          (fun r ↦ orientedSubBoxIntegral (u ∪ w)
            (fun x ↦ f x * mixedPartial (u ∪ w) g x) s t r) s t t := by
    rw [hstep1]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_compl : u ⊆ vᶜ := Finset.mem_powerset.mp hu
    have hdisj_uv : Disjoint u v := disjoint_compl_left.mono_left hu_compl
    have hcont_inner : ∀ w ∈ v.powerset,
        ContinuousOn (fun r ↦ (-1 : ℝ) ^ w.card * subRectIncrement (v \ w)
          (fun y ↦ orientedSubBoxIntegral w
            (fun x ↦ f x * mixedPartial (u ∪ w) g x) s t y) s t r)
          (hyperrect (s ⊓ t) (s ⊔ t)) := fun w _ ↦ by
      refine continuousOn_const.mul (continuousOn_subRectIncrement ?_ hs_mem hz_t)
      exact continuousOn_orientedSubBoxIntegral_anchor
        (hf_cont.mul (hg.continuousOn_mixedPartial (Finset.subset_univ (u ∪ w))))
    have hrew1 : subRectIncrement (vᶜ \ u)
          (fun r ↦ orientedSubBoxIntegral u (fun r₁ ↦ orientedSubBoxIntegral v
            (fun x ↦ mixedPartial u g x * mixedPartial v f x) s t r₁) s t r) s t t =
        subRectIncrement (vᶜ \ u)
          (fun r ↦ ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card *
            orientedSubBoxIntegral u (fun r₁ ↦ subRectIncrement (v \ w)
              (fun y ↦ orientedSubBoxIntegral w
                (fun x ↦ f x * mixedPartial (u ∪ w) g x) s t y) s t r₁) s t r) s t t := by
      refine subRectIncrement_congr_hyperrect hs_mem hz_t hz_t fun r hr ↦ ?_
      rw [orientedSubBoxIntegral_congr_fun hr (hstep2 u hu),
        orientedSubBoxIntegral_finset_sum v.powerset hcont_inner hr]
      refine Finset.sum_congr rfl fun w _ ↦ orientedSubBoxIntegral_const_mul _ _ s t r
    rw [hrew1, subRectIncrement_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwv : w ⊆ v := Finset.mem_powerset.mp hw
    have hdisj_uw : Disjoint u w := hdisj_uv.mono_right hwv
    have hdisj_u_vw : Disjoint u (v \ w) := hdisj_uv.mono_right Finset.sdiff_subset
    have hdisj_vcu_vw : Disjoint (vᶜ \ u) (v \ w) :=
      disjoint_compl_left.mono Finset.sdiff_subset Finset.sdiff_subset
    have hcompl_eq : (vᶜ \ u) ∪ (v \ w) = (u ∪ w)ᶜ := by
      ext i
      have h1 : i ∈ u → i ∉ v := fun h ↦ Finset.mem_compl.mp (hu_compl h)
      have h2 : i ∈ w → i ∈ v := fun h ↦ hwv h
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      by_cases hiv : i ∈ v <;> by_cases hiu : i ∈ u <;> by_cases hiw : i ∈ w <;> simp_all
    have hcard_eq : (-1 : ℝ) ^ u.card * (-1 : ℝ) ^ w.card = (-1 : ℝ) ^ (u ∪ w).card := by
      rw [Finset.card_union_of_disjoint hdisj_uw, pow_add]
    have hcomm1 : subRectIncrement (vᶜ \ u)
          (fun r ↦ (-1 : ℝ) ^ w.card * orientedSubBoxIntegral u (fun r₁ ↦ subRectIncrement (v \ w)
            (fun y ↦ orientedSubBoxIntegral w
              (fun x ↦ f x * mixedPartial (u ∪ w) g x) s t y) s t r₁) s t r) s t t =
        (-1 : ℝ) ^ w.card * subRectIncrement (vᶜ \ u)
          (fun r ↦ subRectIncrement (v \ w) (fun y ↦ orientedSubBoxIntegral (u ∪ w)
            (fun x ↦ f x * mixedPartial (u ∪ w) g x) s t y) s t r) s t t := by
      rw [subRectIncrement_const_mul]
      congr 1
      refine subRectIncrement_congr_hyperrect hs_mem hz_t hz_t fun r hr ↦ ?_
      have hcont_w : ContinuousOn (fun y ↦ orientedSubBoxIntegral w
            (fun x ↦ f x * mixedPartial (u ∪ w) g x) s t y) (hyperrect (s ⊓ t) (s ⊔ t)) :=
        continuousOn_orientedSubBoxIntegral_anchor
          (hf_cont.mul (hg.continuousOn_mixedPartial (Finset.subset_univ (u ∪ w))))
      rw [orientedSubBoxIntegral_subRectIncrement_comm hdisj_u_vw hcont_w hr hs_mem hz_t]
      refine subRectIncrement_congr_hyperrect hs_mem hz_t hr fun y hy ↦ ?_
      exact (orientedSubBoxIntegral_union hdisj_uw
        (hf_cont.mul (hg.continuousOn_mixedPartial (Finset.subset_univ (u ∪ w)))) hy).symm
    rw [hcomm1, subRectIncrement_pair_union hdisj_vcu_vw, hcompl_eq, ← mul_assoc, hcard_eq]
  rw [hlhs_val, hstep3]
  let Φ : Finset (Fin N) → ℝ := fun q ↦
    (-1 : ℝ) ^ q.card * subRectIncrement qᶜ
      (fun r ↦ orientedSubBoxIntegral q (fun x ↦ f x * mixedPartial q g x) s t r) s t t
  let P := vᶜ.powerset.sigma fun _ : Finset (Fin N) ↦ v.powerset
  have hsig : (∑ p ∈ P, Φ (p.1 ∪ p.2)) = ∑ u ∈ vᶜ.powerset, ∑ w ∈ v.powerset, Φ (u ∪ w) := by
    simp only [P, Finset.sum_sigma]
  change ∑ q ∈ (Finset.univ : Finset (Fin N)).powerset, Φ q =
      ∑ u ∈ vᶜ.powerset, ∑ w ∈ v.powerset, Φ (u ∪ w)
  rw [← hsig]
  refine (Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun q _ ↦ ⟨⟨q ∩ vᶜ, q ∩ v⟩, ?_, ?_⟩)
    (fun _ _ ↦ rfl)).symm
  · have hpart : ∀ {a b : Finset (Fin N)}, a ⊆ vᶜ → b ⊆ v →
        a = (a ∪ b) ∩ vᶜ ∧ b = (a ∪ b) ∩ v := fun {a b} ha hb ↦ by
      refine ⟨?_, ?_⟩ <;> ext i <;> by_cases hiv : i ∈ v
      · have h1 : i ∉ a := fun h ↦ Finset.mem_compl.mp (ha h) hiv
        simp [hiv, h1]
      · have h2 : i ∉ b := fun h ↦ hiv (hb h)
        simp [hiv, h2]
      · have h1 : i ∉ a := fun h ↦ Finset.mem_compl.mp (ha h) hiv
        simp [hiv, h1]
      · have h2 : i ∉ b := fun h ↦ hiv (hb h)
        simp [hiv, h2]
    simp only [P, Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    obtain ⟨hp1_l, hp1_r⟩ := hpart hp₁.1 hp₁.2
    obtain ⟨hp2_l, hp2_r⟩ := hpart hp₂.1 hp₂.2
    ext1
    · rw [hp1_l, heq, ← hp2_l]
    · rw [hp1_r, heq, ← hp2_r]
  · simp only [P, Finset.mem_sigma, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto

/-! ### Multivariate Riemann-Stieltjes product rule (Theorem 3.3) -/

/-- Multivariate Riemann-Stieltjes product rule:
if `f` and `h` have continuous mixed partial derivatives on `hyperrect (s ⊓ t) (s ⊔ t)`
and `g` is continuous on `hyperrect (s ⊓ t) (s ⊔ t)`, then `rsIntegral h (fun r ↦ f r * g r) s t`
and every mixed integral `mixedRSIntegral u (fun r ↦ h r * mixedPartial u f r) g s t` exist and
satisfy `rsIntegral h (fun r ↦ f r * g r) s t = ∑ u, mixedRSIntegral u (h * f_{t_u}) g s t`. -/
theorem rsIntegral_mul_eq_sum_mixedRSIntegral {f g h : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hf : HasContMixedPartialsOn Finset.univ f (hyperrect (s ⊓ t) (s ⊔ t)))
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hh : HasContMixedPartialsOn Finset.univ h (hyperrect (s ⊓ t) (s ⊔ t))) :
    (∃ I, HasOrientedRSIntegral h (fun r ↦ f r * g r) s t I) ∧
    (∀ u : Finset (Fin N), ∀ z ∈ hyperrect (s ⊓ t) (s ⊔ t),
      ∃ I, HasOrientedSubRSIntegral uᶜ (fun r ↦ h r * mixedPartial u f r) g s t z I) ∧
    rsIntegral h (fun r ↦ f r * g r) s t =
      ∑ u : Finset (Fin N), mixedRSIntegral u (fun r ↦ h r * mixedPartial u f r) g s t := by
  have hz_t : t ∈ hyperrect (s ⊓ t) (s ⊔ t) := right_mem_hyperrect_inf_sup s t
  have hs_mem : s ∈ hyperrect (s ⊓ t) (s ⊔ t) := left_mem_hyperrect_inf_sup s t
  have hf_cont : ContinuousOn f (hyperrect (s ⊓ t) (s ⊔ t)) := by
    simpa [mixedPartial_empty] using hf.continuousOn_mixedPartial (Finset.empty_subset _)
  have hprod_cont : ContinuousOn (fun r ↦ f r * g r) (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hf_cont.mul hg
  have h_u_smooth : ∀ u : Finset (Fin N),
      HasContMixedPartialsOn uᶜ (fun r ↦ h r * mixedPartial u f r)
        (hyperrect (s ⊓ t) (s ⊔ t)) := fun u ↦ by
    have hdisj : Disjoint u uᶜ := disjoint_compl_right
    have hf_u : HasContMixedPartialsOn uᶜ (mixedPartial u f) (hyperrect (s ⊓ t) (s ⊔ t)) :=
      (hf.mono_finset (Finset.subset_univ (u ∪ uᶜ))).mixedPartial_disjoint hdisj
    exact (hh.mono_finset (Finset.subset_univ uᶜ)).mul hf_u
  refine ⟨⟨_, hasOrientedRSIntegral_def h (fun r ↦ f r * g r) s t _ ▸
      hasOrientedSubRSIntegral_of_cont_smooth hprod_cont hh hz_t⟩,
    fun u z hz ↦ ⟨_, hasOrientedSubRSIntegral_of_cont_smooth hg (h_u_smooth u) hz⟩, ?_⟩
  have hlhs_val : rsIntegral h (fun r ↦ f r * g r) s t =
      ∑ q ∈ (Finset.univ : Finset (Fin N)).powerset, (-1 : ℝ) ^ q.card *
        subRectIncrement qᶜ
          (fun r ↦ orientedSubBoxIntegral q (fun x ↦ g x * mixedPartial q h x * f x) s t r)
          s t t := by
    rw [rsIntegral_def, subRSIntegral_of_cont_smooth hprod_cont hh hz_t]
    simp only [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg ((-1 : ℝ) ^ q.card * ·) ?_
    refine subRectIncrement_congr_hyperrect hs_mem hz_t hz_t fun r hr ↦ ?_
    refine orientedSubBoxIntegral_congr_fun hr fun x _ ↦ ?_
    ring
  let summand : Finset (Fin N) → Finset (Fin N) → ℝ := fun q w ↦
    subRectIncrement qᶜ
      (fun r ↦ orientedSubBoxIntegral q
        (fun x ↦ g x * mixedPartial w h x * mixedPartial (q \ w) f x) s t r) s t t
  have hrhs_u : ∀ u : Finset (Fin N),
      mixedRSIntegral u (fun r ↦ h r * mixedPartial u f r) g s t =
        ∑ v ∈ uᶜ.powerset, ∑ w ∈ v.powerset,
          (-1 : ℝ) ^ v.card * summand (u ∪ v) w := by
    intro u
    have hin : ∀ z ∈ hyperrect (s ⊓ t) (s ⊔ t),
        subRSIntegral uᶜ (fun r ↦ h r * mixedPartial u f r) g s t z =
          ∑ v ∈ uᶜ.powerset, (-1 : ℝ) ^ v.card *
            subRectIncrement (uᶜ \ v)
              (fun r ↦ orientedSubBoxIntegral v
                (fun x ↦ g x * mixedPartial v (fun y ↦ h y * mixedPartial u f y) x) s t r)
              s t z := fun z hz ↦ subRSIntegral_of_cont_smooth hg (h_u_smooth u) hz
    have hcont_v : ∀ v ∈ uᶜ.powerset,
        ContinuousOn (fun z ↦ (-1 : ℝ) ^ v.card * subRectIncrement (uᶜ \ v)
          (fun r ↦ orientedSubBoxIntegral v
            (fun x ↦ g x * mixedPartial v (fun y ↦ h y * mixedPartial u f y) x) s t r)
          s t z) (hyperrect (s ⊓ t) (s ⊔ t)) := fun v hv ↦ by
      refine continuousOn_const.mul (continuousOn_subRectIncrement ?_ hs_mem hz_t)
      exact continuousOn_orientedSubBoxIntegral_anchor
        (hg.mul ((h_u_smooth u).continuousOn_mixedPartial (Finset.mem_powerset.mp hv)))
    rw [mixedRSIntegral_def, orientedSubBoxIntegral_congr_fun hz_t hin,
      orientedSubBoxIntegral_finset_sum uᶜ.powerset hcont_v hz_t]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvu : v ⊆ uᶜ := Finset.mem_powerset.mp hv
    have hdisj_uv : Disjoint u v := disjoint_compl_right.mono_right hvu
    have hdisj_u_cv : Disjoint u (uᶜ \ v) :=
      disjoint_compl_right.mono_right Finset.sdiff_subset
    have hf_u : HasContMixedPartialsOn uᶜ (mixedPartial u f) (hyperrect (s ⊓ t) (s ⊔ t)) :=
      (hf.mono_finset (Finset.subset_univ (u ∪ uᶜ))).mixedPartial_disjoint
        disjoint_compl_right
    have hleib : ∀ x ∈ hyperrect (s ⊓ t) (s ⊔ t),
        g x * mixedPartial v (fun y ↦ h y * mixedPartial u f y) x =
          ∑ w ∈ v.powerset, g x * mixedPartial w h x * mixedPartial (u ∪ (v \ w)) f x := by
      intro x hx
      rw [mixedPartial_mul_eq_sum (hh.mono_finset (Finset.subset_univ uᶜ)) hf_u hvu hx,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwv : w ⊆ v := Finset.mem_powerset.mp hw
      have hvw_disj : Disjoint u (v \ w) := hdisj_uv.mono_right Finset.sdiff_subset
      rw [mixedPartial_disjoint_union (hf.mono_finset (Finset.subset_univ _)) hvw_disj x hx]
      ring
    have hcont_inner : ∀ w ∈ v.powerset,
        ContinuousOn (fun x ↦ g x * mixedPartial w h x * mixedPartial (u ∪ (v \ w)) f x)
          (hyperrect (s ⊓ t) (s ⊔ t)) := fun w _ ↦
      (hg.mul (hh.continuousOn_mixedPartial (Finset.subset_univ w))).mul
        (hf.continuousOn_mixedPartial (Finset.subset_univ _))
    have hcont_sum : ContinuousOn
        (fun x ↦ g x * mixedPartial v (fun y ↦ h y * mixedPartial u f y) x)
        (hyperrect (s ⊓ t) (s ⊔ t)) :=
      hg.mul ((h_u_smooth u).continuousOn_mixedPartial hvu)
    rw [orientedSubBoxIntegral_const_mul,
      orientedSubBoxIntegral_subRectIncrement_comm hdisj_u_cv
        (continuousOn_orientedSubBoxIntegral_anchor hcont_sum) hz_t hs_mem hz_t]
    have hinner : subRectIncrement (uᶜ \ v)
          (fun r ↦ orientedSubBoxIntegral u (fun r₁ ↦ orientedSubBoxIntegral v
            (fun x ↦ g x * mixedPartial v (fun y ↦ h y * mixedPartial u f y) x) s t r₁)
            s t r) s t t =
        ∑ w ∈ v.powerset, summand (u ∪ v) w := by
      have hrw : subRectIncrement (uᶜ \ v)
            (fun r ↦ orientedSubBoxIntegral u (fun r₁ ↦ orientedSubBoxIntegral v
              (fun x ↦ g x * mixedPartial v (fun y ↦ h y * mixedPartial u f y) x) s t r₁)
              s t r) s t t =
          subRectIncrement (uᶜ \ v)
            (fun r ↦ ∑ w ∈ v.powerset, orientedSubBoxIntegral (u ∪ v)
              (fun x ↦ g x * mixedPartial w h x * mixedPartial (u ∪ (v \ w)) f x)
              s t r) s t t := by
        refine subRectIncrement_congr_hyperrect hs_mem hz_t hz_t fun r hr ↦ ?_
        rw [← orientedSubBoxIntegral_union hdisj_uv hcont_sum hr,
          orientedSubBoxIntegral_congr_fun hr hleib,
          orientedSubBoxIntegral_finset_sum v.powerset hcont_inner hr]
      rw [hrw, subRectIncrement_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwv : w ⊆ v := Finset.mem_powerset.mp hw
      have hdisj_uw : Disjoint u w := hdisj_uv.mono_right hwv
      have hcompl_uv : uᶜ \ v = (u ∪ v)ᶜ := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]; tauto
      have hdiff_eq : u ∪ (v \ w) = (u ∪ v) \ w := by
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff]
        by_cases hiu : i ∈ u
        · have hiw : i ∉ w := Finset.disjoint_left.mp hdisj_uw hiu
          simp [hiu, hiw]
        · simp [hiu]
      rw [hcompl_uv]
      dsimp only [summand]
      refine subRectIncrement_congr_hyperrect hs_mem hz_t hz_t fun r hr ↦ ?_
      refine orientedSubBoxIntegral_congr_fun hr fun x _ ↦ ?_
      rw [hdiff_eq]
    rw [hinner, Finset.mul_sum]
  simp_rw [hrhs_u]
  let S := (Finset.univ : Finset (Finset (Fin N))).sigma fun u ↦
    uᶜ.powerset.sigma fun v ↦ v.powerset
  let T := (Finset.univ : Finset (Finset (Fin N))).sigma fun q ↦
    q.powerset.sigma fun w ↦ (q \ w).powerset
  have hrew_rhs : (∑ u : Finset (Fin N), ∑ v ∈ uᶜ.powerset, ∑ w ∈ v.powerset,
        (-1 : ℝ) ^ v.card * summand (u ∪ v) w) =
      ∑ a ∈ S, (-1 : ℝ) ^ a.2.1.card * summand (a.1 ∪ a.2.1) a.2.2 := by
    simp only [S, Finset.sum_sigma]
  have hrew_T : (∑ b ∈ T, (-1 : ℝ) ^ (b.2.1 ∪ b.2.2).card * summand b.1 b.2.1) =
      ∑ q : Finset (Fin N), ∑ w ∈ q.powerset, ∑ p ∈ (q \ w).powerset,
        (-1 : ℝ) ^ (w ∪ p).card * summand q w := by
    simp only [T, Finset.sum_sigma]
  have hbij : (∑ a ∈ S, (-1 : ℝ) ^ a.2.1.card * summand (a.1 ∪ a.2.1) a.2.2) =
      ∑ b ∈ T, (-1 : ℝ) ^ (b.2.1 ∪ b.2.2).card * summand b.1 b.2.1 := by
    refine Finset.sum_bij
      (fun a _ ↦ ⟨a.1 ∪ a.2.1, ⟨a.2.2, a.2.1 \ a.2.2⟩⟩)
      (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
      (fun b hb ↦ ?_) (fun a ha ↦ ?_)
    · simp only [S, T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at ha ⊢
      rcases ha with ⟨hvu, hwv⟩
      refine ⟨hwv.trans Finset.subset_union_right, fun i hi ↦ ?_⟩
      obtain ⟨hiv, hiw⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hiv, hiw⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at ha₁ ha₂
      rcases ha₁ with ⟨hvu1, hwv1⟩
      rcases ha₂ with ⟨hvu2, hwv2⟩
      have he1 : a₁.1 ∪ a₁.2.1 = a₂.1 ∪ a₂.2.1 := congrArg Sigma.fst heq
      have he2 : a₁.2.2 = a₂.2.2 := by
        have := congrArg (fun x : Σ q, Σ _w : Finset (Fin N), Finset (Fin N) ↦ x.2.1) heq
        exact this
      have he3 : a₁.2.1 \ a₁.2.2 = a₂.2.1 \ a₂.2.2 := by
        have := congrArg (fun x : Σ q, Σ _w : Finset (Fin N), Finset (Fin N) ↦ x.2.2) heq
        exact this
      have hv_eq : a₁.2.1 = a₂.2.1 := by
        rw [← Finset.union_sdiff_of_subset hwv1, he3, he2, Finset.union_sdiff_of_subset hwv2]
      have hu_eq : a₁.1 = a₂.1 := by
        have hdisj1 : Disjoint a₁.1 a₁.2.1 := disjoint_compl_right.mono_right hvu1
        have hdisj2 : Disjoint a₂.1 a₂.2.1 := disjoint_compl_right.mono_right hvu2
        rw [← Finset.union_sdiff_cancel_right hdisj1, he1, hv_eq,
          Finset.union_sdiff_cancel_right hdisj2]
      rcases a₁ with ⟨u1, ⟨v1, w1⟩⟩
      rcases a₂ with ⟨u2, ⟨v2, w2⟩⟩
      simp only at hu_eq hv_eq he2
      subst hu_eq hv_eq he2; rfl
    · simp only [S, T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hb ⊢
      rcases hb with ⟨hwq, hpqw⟩
      refine ⟨⟨b.1 \ (b.2.1 ∪ b.2.2), ⟨b.2.1 ∪ b.2.2, b.2.1⟩⟩, ⟨?_, Finset.subset_union_left⟩, ?_⟩
      · intro i hi
        exact Finset.mem_compl.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 hi
      · have hdisj : Disjoint b.2.1 b.2.2 :=
          disjoint_sdiff_self_right.mono_right hpqw
        have hun : b.2.1 ∪ b.2.2 ⊆ b.1 := Finset.union_subset hwq (hpqw.trans Finset.sdiff_subset)
        have hdiff_self : (b.2.1 ∪ b.2.2) \ b.2.1 = b.2.2 :=
          Finset.union_sdiff_cancel_left hdisj
        rcases b with ⟨q, ⟨w, p⟩⟩
        simp only at hun hdiff_self ⊢
        rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr hun, hdiff_self]
    · simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at ha
      rw [Finset.union_sdiff_of_subset ha.2]
  rw [hlhs_val, hrew_rhs, hbij, hrew_T]
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.add_sum_erase q.powerset _ (Finset.mem_powerset.mpr Subset.rfl)]
  have hmain : (∑ p ∈ (q \ q).powerset, (-1 : ℝ) ^ (q ∪ p).card * summand q q) =
      (-1 : ℝ) ^ q.card * subRectIncrement qᶜ
        (fun r ↦ orientedSubBoxIntegral q (fun x ↦ g x * mixedPartial q h x * f x) s t r)
        s t t := by
    rw [Finset.sdiff_self, Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty]
    dsimp only [summand]
    rw [Finset.sdiff_self, mixedPartial_empty]
  have hrest : (∑ w ∈ q.powerset.erase q, ∑ p ∈ (q \ w).powerset,
      (-1 : ℝ) ^ (w ∪ p).card * summand q w) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwq : w ⊆ q := Finset.mem_powerset.mp (Finset.mem_erase.mp hw).2
    have hne : w ≠ q := (Finset.mem_erase.mp hw).1
    have hne_sdiff : (q \ w).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦ hne (hwq.antisymm h)
    have hrew_p : (∑ p ∈ (q \ w).powerset, (-1 : ℝ) ^ (w ∪ p).card * summand q w) =
        ((-1 : ℝ) ^ w.card * summand q w) * ∑ p ∈ (q \ w).powerset, (-1 : ℝ) ^ p.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hdisj : Disjoint w p := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hp)
      rw [Finset.card_union_of_disjoint hdisj, pow_add]
      ring
    rw [hrew_p, sum_powerset_neg_one_pow_eq_zero hne_sdiff, mul_zero]
  rw [hmain, hrest, add_zero]

/-! ### Indefinite box-integral differential identity (Lemma 3.4) -/

private noncomputable def singleBoxIntegral (i : Fin N) (a : Fin N → ℝ) (g : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∫ c in a i..x i, g (Function.update x i c)

private theorem continuous_singleBoxIntegral (i : Fin N) (a : Fin N → ℝ)
    {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (singleBoxIntegral i a g) := by
  have h_upper : Continuous (fun x : Fin N → ℝ ↦ ∫ c in (0 : ℝ)..x i,
      g (Function.update x i c)) := by fun_prop
  have h_lower : Continuous (fun x : Fin N → ℝ ↦ ∫ c in (0 : ℝ)..a i,
      g (Function.update x i c)) := by fun_prop
  have heq : singleBoxIntegral i a g = fun x ↦
      (∫ c in (0 : ℝ)..x i, g (Function.update x i c)) -
        ∫ c in (0 : ℝ)..a i, g (Function.update x i c) := by
    ext x
    have hc : Continuous (fun c : ℝ ↦ g (Function.update x i c)) :=
      hg.comp (continuous_const.update i continuous_id)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (a i))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (a i) (x i))
    unfold singleBoxIntegral; linarith
  rw [heq]; exact h_upper.sub h_lower

private theorem orientedSubBoxIntegral_eq_foldr (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (hf : Continuous f) (a x : Fin N → ℝ) :
    orientedSubBoxIntegral v f a x x =
      (v.sort (· ≤ ·)).foldr (fun i φ ↦ singleBoxIntegral i a φ) f x := by
  induction hn : v.card generalizing v x with
  | zero =>
      rw [Finset.card_eq_zero.mp hn, orientedSubBoxIntegral_empty, Finset.sort_empty,
        List.foldr_nil]
  | succ k ih =>
      have hv : v.Nonempty := Finset.card_pos.mp (by omega)
      let m := v.min' hv
      have hm_mem : m ∈ v := v.min'_mem hv
      have hm_lt : ∀ j ∈ v.erase m, m < j := fun j hj ↦
        lt_of_le_of_ne (v.min'_le j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
      have hm_le : ∀ j ∈ v.erase m, m ≤ j := fun j hj ↦ (hm_lt j hj).le
      have hcard : (v.erase m).card = k := by rw [Finset.card_erase_of_mem hm_mem, hn]; rfl
      have hdisj : Disjoint ({m} : Finset (Fin N)) (v.erase m) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase m v)
      have hsort : v.sort (· ≤ ·) = m :: (v.erase m).sort (· ≤ ·) := by
        conv_lhs => rw [← Finset.insert_erase hm_mem]
        exact Finset.sort_insert (· ≤ ·) hm_le (Finset.notMem_erase m v)
      rw [hsort, List.foldr_cons]
      have hun_eq : insert m (v.erase m) = v := Finset.insert_erase hm_mem
      have hun_disj : ({m} : Finset (Fin N)) ∪ (v.erase m) = v := by
        rw [Finset.singleton_union, Finset.insert_erase hm_mem]
      conv_lhs =>
        rw [← hun_disj, orientedSubBoxIntegral_union hdisj hf.continuousOn
          (right_mem_hyperrect_inf_sup a x),
          orientedSubBoxIntegral_def, subBoxSetIntegral_singleton_eq_intervalIntegral]
      have h1d : orientationSign ({m} : Finset (Fin N)) a x *
            ∫ c in Set.Icc ((a ⊓ x) m) ((a ⊔ x) m),
              orientedSubBoxIntegral (v.erase m) f a x (Function.update x m c) =
          ∫ c in a m..x m, orientedSubBoxIntegral (v.erase m) f a x (Function.update x m c) := by
        have horig : orientationSign ({m} : Finset (Fin N)) a x =
            if x m < a m then -1 else 1 := by
          simp only [orientationSign_def]
          by_cases hlt : x m < a m
          · have hfilt : {i ∈ ({m} : Finset (Fin N)) | x i < a i} = {m} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hlt⟩⟩
            simp [hlt, hfilt]
          · have hfilt : {i ∈ ({m} : Finset (Fin N)) | x i < a i} = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro rfl; exact hlt
            simp [hlt, hfilt]
        rw [horig]
        have hmin_def : (a ⊓ x) m = min (a m) (x m) := rfl
        have hmax_def : (a ⊔ x) m = max (a m) (x m) := rfl
        rw [hmin_def, hmax_def]
        by_cases hlt : x m < a m
        · have hmin : min (a m) (x m) = x m := min_eq_right hlt.le
          have hmax : max (a m) (x m) = a m := max_eq_left hlt.le
          simp only [hlt, ↓reduceIte, hmin, hmax]
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le,
            intervalIntegral.integral_symm]
          ring
        · have hle : a m ≤ x m := not_lt.mp hlt
          have hmin : min (a m) (x m) = a m := min_eq_left hle
          have hmax : max (a m) (x m) = x m := max_eq_right hle
          simp only [hlt, ↓reduceIte, hmin, hmax, one_mul]
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
      rw [h1d]
      change (∫ c in a m..x m, orientedSubBoxIntegral (v.erase m) f a x (Function.update x m c)) =
          ∫ c in a m..x m, ((v.erase m).sort (· ≤ ·)).foldr
            (fun i φ ↦ singleBoxIntegral i a φ) f (Function.update x m c)
      refine intervalIntegral.integral_congr fun c _ ↦ ?_
      rw [← ih (v.erase m) (Function.update x m c) hcard]
      have hcongr_sign : orientationSign (v.erase m) a x =
          orientationSign (v.erase m) a (Function.update x m c) := by
        simp only [orientationSign_def]
        congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases him : i = m
        · simp [him]
        · simp [him]
      have hcongr_box : subBoxSetIntegral (v.erase m) f (a ⊓ x) (a ⊔ x) (Function.update x m c) =
          subBoxSetIntegral (v.erase m) f (a ⊓ Function.update x m c)
            (a ⊔ Function.update x m c) (Function.update x m c) := by
        refine subBoxSetIntegral_congr f (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        · have him : i ≠ m := Finset.ne_of_mem_erase hi; simp [him]
        · have him : i ≠ m := Finset.ne_of_mem_erase hi; simp [him]
      rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, hcongr_sign, hcongr_box]

/-- Continuity of `x ↦ orientedSubBoxIntegral v f a x x` for any continuous `f`. -/
theorem continuous_orientedSubBoxIntegral_right (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (hf : Continuous f) (a : Fin N → ℝ) :
    Continuous (fun x ↦ orientedSubBoxIntegral v f a x x) := by
  have heq : (fun x ↦ orientedSubBoxIntegral v f a x x) =
      (v.sort (· ≤ ·)).foldr (fun i φ ↦ singleBoxIntegral i a φ) f :=
    funext fun x ↦ orientedSubBoxIntegral_eq_foldr v f hf a x
  rw [heq]
  induction v.sort (· ≤ ·) with
  | nil => exact hf
  | cons i _ ih => exact continuous_singleBoxIntegral i a ih

private theorem hasDerivAt_orientedSubBoxIntegral_right {w' : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ w') {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (a x : Fin N → ℝ) :
    HasDerivAt
      (fun y ↦ orientedSubBoxIntegral w' f a (Function.update x i y) (Function.update x i y))
      (orientedSubBoxIntegral (w'.erase i) f a x x) (x i) := by
  let g : ℝ → ℝ := fun c ↦
    orientedSubBoxIntegral (w'.erase i) f a (Function.update x i c) (Function.update x i c)
  have hg : Continuous g :=
    (continuous_orientedSubBoxIntegral_right (w'.erase i) f hf a).comp
      (continuous_const.update i continuous_id)
  have hfun : (fun y ↦
        orientedSubBoxIntegral w' f a (Function.update x i y) (Function.update x i y)) =
      fun y ↦ ∫ c in a i..y, orientedSubBoxIntegral (w'.erase i) f a x (Function.update x i c) := by
    ext y
    have hdisj : Disjoint ({i} : Finset (Fin N)) (w'.erase i) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i w')
    have hun : ({i} : Finset (Fin N)) ∪ (w'.erase i) = w' := by
      rw [Finset.singleton_union, Finset.insert_erase hi]
    conv_lhs =>
      rw [← hun, orientedSubBoxIntegral_union hdisj hf.continuousOn
        (right_mem_hyperrect_inf_sup a (Function.update x i y)),
        orientedSubBoxIntegral_def, subBoxSetIntegral_singleton_eq_intervalIntegral]
    have horig : orientationSign ({i} : Finset (Fin N)) a (Function.update x i y) =
        if y < a i then -1 else 1 := by
      simp only [orientationSign_def]
      by_cases hlt : y < a i
      · have hfilt : {k ∈ ({i} : Finset (Fin N)) | Function.update x i y k < a k} = {i} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; simpa using hlt⟩⟩
        simp [hlt, hfilt]
      · have hfilt : {k ∈ ({i} : Finset (Fin N)) | Function.update x i y k < a k} = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]; rintro rfl; simpa using hlt
        simp [hlt, hfilt]
    have h1d : orientationSign ({i} : Finset (Fin N)) a (Function.update x i y) *
          ∫ c in Set.Icc ((a ⊓ Function.update x i y) i) ((a ⊔ Function.update x i y) i),
            orientedSubBoxIntegral (w'.erase i) f a (Function.update x i y)
              (Function.update (Function.update x i y) i c) =
        ∫ c in a i..y,
          orientedSubBoxIntegral (w'.erase i) f a (Function.update x i y)
            (Function.update x i c) := by
      rw [horig]
      have hmin_def : (a ⊓ Function.update x i y) i = min (a i) y := by simp
      have hmax_def : (a ⊔ Function.update x i y) i = max (a i) y := by simp
      rw [hmin_def, hmax_def]
      have hupd : ∀ c : ℝ,
          Function.update (Function.update x i y) i c = Function.update x i c := fun c ↦ by
        simp [Function.update_idem]
      simp_rw [hupd]
      by_cases hlt : y < a i
      · simp only [hlt, ↓reduceIte, min_eq_right hlt.le, max_eq_left hlt.le]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le,
          intervalIntegral.integral_symm]
        ring
      · have hle : a i ≤ y := not_lt.mp hlt
        simp only [hlt, ↓reduceIte, min_eq_left hle, max_eq_right hle, one_mul]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    rw [h1d]
    refine intervalIntegral.integral_congr fun c _ ↦ ?_
    have hsign_c : orientationSign (w'.erase i) a (Function.update x i y) =
        orientationSign (w'.erase i) a x := by
      simp only [orientationSign_def]; congr 2; ext k
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases hki : k = i
      · simp [hki]
      · simp [hki]
    have hbox_c : subBoxSetIntegral (w'.erase i) f (a ⊓ Function.update x i y)
          (a ⊔ Function.update x i y) (Function.update x i c) =
        subBoxSetIntegral (w'.erase i) f (a ⊓ x) (a ⊔ x) (Function.update x i c) := by
      refine subBoxSetIntegral_congr f (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · have hki : k ≠ i := Finset.ne_of_mem_erase hk; simp [hki]
      · have hki : k ≠ i := Finset.ne_of_mem_erase hk; simp [hki]
    rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, hsign_c, hbox_c]
  have hfun2 : (fun c : ℝ ↦ orientedSubBoxIntegral (w'.erase i) f a x (Function.update x i c)) =
      g := by
    ext c
    have hsign_c : orientationSign (w'.erase i) a x =
        orientationSign (w'.erase i) a (Function.update x i c) := by
      simp only [orientationSign_def]; congr 2; ext k
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases hki : k = i
      · simp [hki]
      · simp [hki]
    have hbox_c : subBoxSetIntegral (w'.erase i) f (a ⊓ x) (a ⊔ x) (Function.update x i c) =
        subBoxSetIntegral (w'.erase i) f (a ⊓ Function.update x i c)
          (a ⊔ Function.update x i c) (Function.update x i c) := by
      refine subBoxSetIntegral_congr f (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · have hki : k ≠ i := Finset.ne_of_mem_erase hk; simp [hki]
      · have hki : k ≠ i := Finset.ne_of_mem_erase hk; simp [hki]
    rw [orientedSubBoxIntegral_def, hsign_c, hbox_c, ← orientedSubBoxIntegral_def]
  rw [hfun, hfun2]
  simpa [g, Function.update_eq_self] using (hg.integral_hasStrictDerivAt (a i) (x i)).hasDerivAt

private theorem hasContMixedPartialsOn_orientedSubBoxIntegral_right (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (a : Fin N → ℝ) :
    HasContMixedPartialsOn v (fun x ↦ orientedSubBoxIntegral v f a x x) Set.univ := by
  refine hasContMixedPartialsOn_of_family isOpen_univ (Set.Subset.refl Set.univ)
    (D := fun w x ↦ orientedSubBoxIntegral (v \ w) f a x x) (fun _ _ ↦ by simp)
    (fun w _ ↦ (continuous_orientedSubBoxIntegral_right (v \ w) f hf a).continuousOn)
    (fun w _ i hi hiw x _ ↦ ?_)
  have hivw : i ∈ v \ w := Finset.mem_sdiff.mpr ⟨hi, hiw⟩
  have hsdiff : (v \ w).erase i = v \ insert i w := by
    ext j; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]; tauto
  exact hsdiff ▸ hasDerivAt_orientedSubBoxIntegral_right hivw hf a x

private theorem mixedPartial_orientedSubBoxIntegral_right_self (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (a : Fin N → ℝ) :
    mixedPartial v (fun x ↦ orientedSubBoxIntegral v f a x x) = f := by
  ext x
  have heq := mixedPartial_eq_of_family (u := v)
    (f := fun x ↦ orientedSubBoxIntegral v f a x x) isOpen_univ
    (D := fun w x ↦ orientedSubBoxIntegral (v \ w) f a x x) (fun _ _ ↦ by simp)
    (fun w _ i hi hiw y _ ↦ by
      have hivw : i ∈ v \ w := Finset.mem_sdiff.mpr ⟨hi, hiw⟩
      have hsdiff : (v \ w).erase i = v \ insert i w := by
        ext j; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]; tauto
      exact hsdiff ▸ hasDerivAt_orientedSubBoxIntegral_right hivw hf a y)
    v (Finset.Subset.refl v) x trivial
  simpa using heq

/-- Indefinite slice-integral differential identity: integrating `g` with continuous full mixed
partials against `x ↦ orientedSubBoxIntegral v f a x x` (`= ∫_{a_v}^{x_v} f(r_v : x_{-v}) dr_v`)
over `[s, t]` equals `mixedRSIntegral v g f s t`. -/
theorem rsIntegral_orientedSubBoxIntegral_indef (v : Finset (Fin N))
    {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : Continuous f)
    (hg : HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)))
    (a : Fin N → ℝ) :
    (∃ I, HasOrientedRSIntegral g (fun x ↦ orientedSubBoxIntegral v f a x x) s t I) ∧
    (∀ z ∈ hyperrect (s ⊓ t) (s ⊔ t), ∃ I, HasOrientedSubRSIntegral vᶜ g f s t z I) ∧
    rsIntegral g (fun x ↦ orientedSubBoxIntegral v f a x x) s t = mixedRSIntegral v g f s t := by
  let F : (Fin N → ℝ) → ℝ := fun x ↦ orientedSubBoxIntegral v f a x x
  have hF_smooth : HasContMixedPartialsOn v F (hyperrect (s ⊓ t) (s ⊔ t)) :=
    (hasContMixedPartialsOn_orientedSubBoxIntegral_right v hf a).mono_set (Set.subset_univ _)
  have hF_mp : mixedPartial v F = f :=
    mixedPartial_orientedSubBoxIntegral_right_self v hf a
  have h32 := rsIntegral_eq_mixedRSIntegral_mixedPartial v hF_smooth hg
  rwa [hF_mp] at h32

/-- Indefinite box-integral differential identity: integrating `g` with continuous full mixed
partials against `F_v(x) = ∫_{a_v}^{x_v} [f(r)]_{a_{-v}}^{x_{-v}} dr_v` over `[s, t]` exists and
equals `mixedRSIntegral v g f s t`. -/
theorem rsIntegral_indefBoxIncrement_eq_mixedRSIntegral (v : Finset (Fin N))
    {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : Continuous f)
    (hg : HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)))
    (a : Fin N → ℝ) :
    (∃ I, HasOrientedRSIntegral g
      (fun x ↦ orientedSubBoxIntegral v (fun r ↦ subRectIncrement vᶜ f a x r) a x x) s t I) ∧
    rsIntegral g (fun x ↦ orientedSubBoxIntegral v (fun r ↦ subRectIncrement vᶜ f a x r) a x x)
      s t = mixedRSIntegral v g f s t := by
  let term : Finset (Fin N) → (Fin N → ℝ) → ℝ := fun w x ↦
    (-1 : ℝ) ^ w.card *
      orientedSubBoxIntegral v (fun r ↦ f (coordSplice vᶜ (coordSplice w a x) r)) a x x
  have hsplit : (fun x ↦ orientedSubBoxIntegral v (fun r ↦ subRectIncrement vᶜ f a x r) a x x) =
      fun x ↦ ∑ w ∈ vᶜ.powerset, term w x := by
    ext x
    have hinc : (fun r ↦ subRectIncrement vᶜ f a x r) =
        fun r ↦ ∑ w ∈ vᶜ.powerset, (-1 : ℝ) ^ w.card * f (coordSplice vᶜ (coordSplice w a x) r) :=
      funext fun r ↦ subRectIncrement_def vᶜ f a x r
    have hcont_w : ∀ w ∈ vᶜ.powerset,
        ContinuousOn (fun r ↦ (-1 : ℝ) ^ w.card * f (coordSplice vᶜ (coordSplice w a x) r))
          (hyperrect (a ⊓ x) (a ⊔ x)) := fun w _ ↦ by
      have hsp_eq : (fun r : Fin N → ℝ ↦ coordSplice vᶜ (coordSplice w a x) r) =
          fun r i ↦ if i ∈ vᶜ then coordSplice w a x i else r i :=
        funext fun r ↦ coordSplice_def _ _ _
      have hsp_cont : Continuous (fun r : Fin N → ℝ ↦ coordSplice vᶜ (coordSplice w a x) r) := by
        rw [hsp_eq]
        refine continuous_pi fun i ↦ ?_
        by_cases hiv : i ∈ vᶜ
        · simp only [hiv, ↓reduceIte]; exact continuous_const
        · simp only [hiv, ↓reduceIte]; exact continuous_apply i
      exact (continuousOn_const.mul (hf.comp hsp_cont).continuousOn)
    rw [hinc, orientedSubBoxIntegral_finset_sum vᶜ.powerset hcont_w
      (right_mem_hyperrect_inf_sup a x)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    exact orientedSubBoxIntegral_const_mul _ _ a x x
  have h0_eq : term ∅ = fun x ↦ orientedSubBoxIntegral v f a x x := by
    ext x
    simp only [term, Finset.card_empty, pow_zero, one_mul, orientedSubBoxIntegral_def,
      subBoxSetIntegral_def]
    congr 1
    rw [subBoxIcc_def]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun u _ ↦ ?_
    refine congrArg f ?_
    ext i
    by_cases hiv : i ∈ v
    · have hivc : i ∉ vᶜ := Finset.notMem_compl.mpr hiv
      simp [hivc]
    · have hivc : i ∈ vᶜ := Finset.mem_compl.mpr hiv
      rw [coordSplice_of_mem (coordSplice ∅ a x) (subBoxSplice v x u) hivc, coordSplice_empty,
        subBoxSplice_def]
      simp only [hiv, ↓reduceDIte]
  have hw_zero : ∀ w ∈ vᶜ.powerset.erase ∅,
      HasOrientedRSIntegral g (term w) s t 0 := by
    intro w hw
    obtain ⟨j, hjw⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hw).1
    have hw_sub : w ⊆ vᶜ := Finset.mem_powerset.mp (Finset.mem_erase.mp hw).2
    have hjv : j ∉ v := Finset.mem_compl.mp (hw_sub hjw)
    refine hasOrientedRSIntegral_zero_of_indep j g (fun x c ↦ ?_) s t
    have hsign : orientationSign v a (Function.update x j c) = orientationSign v a x := by
      simp only [orientationSign_def]; congr 2; ext i
      simp only [Finset.mem_filter]
      by_cases hiv : i ∈ v
      · have hij : i ≠ j := fun h ↦ hjv (h ▸ hiv)
        simp [hiv, hij]
      · simp [hiv]
    have hbox : subBoxIcc v (a ⊓ Function.update x j c) (a ⊔ Function.update x j c) =
        subBoxIcc v (a ⊓ x) (a ⊔ x) := by
      ext u; simp only [subBoxIcc_def, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
      refine forall_congr' fun m ↦ ?_
      have hmj : m.1 ≠ j := fun h ↦ hjv (h ▸ m.2)
      simp [hmj]
    have hsp : ∀ u : v → ℝ,
        coordSplice vᶜ (coordSplice w a (Function.update x j c))
            (subBoxSplice v (Function.update x j c) u) =
          coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x u) := fun u ↦ by
      ext i
      by_cases hiv : i ∈ v
      · have hivc : i ∉ vᶜ := Finset.notMem_compl.mpr hiv
        rw [coordSplice_of_notMem (coordSplice w a (Function.update x j c)) _ hivc,
          coordSplice_of_notMem (coordSplice w a x) _ hivc,
          subBoxSplice_def, subBoxSplice_def]
        simp only [hiv, ↓reduceDIte]
      · have hivc : i ∈ vᶜ := Finset.mem_compl.mpr hiv
        by_cases hiw : i ∈ w
        · simp [hivc, hiw]
        · have hij : i ≠ j := fun h ↦ hiw (h ▸ hjw)
          simp [hivc, hiw, hij]
    simp only [term, orientedSubBoxIntegral_def, subBoxSetIntegral_def, hsign, hbox]
    simp_rw [hsp]
  have hzero_fun : HasOrientedRSIntegral g (fun _ ↦ 0) s t 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hasOrientedRSIntegral_def, Finset.univ_eq_empty, hasOrientedSubRSIntegral_empty_iff]
      simp
    · exact hasOrientedRSIntegral_zero_of_indep ⟨0, hN⟩ g (fun _ _ ↦ rfl) s t
  have hsum_zero : ∀ I : Finset (Finset (Fin N)),
      (∀ w ∈ I, HasOrientedRSIntegral g (term w) s t 0) →
      HasOrientedRSIntegral g (fun x ↦ ∑ w ∈ I, term w x) s t 0 := by
    intro I hI
    classical
    induction I using Finset.induction_on with
    | empty => simpa using hzero_fun
    | insert w I hw_not ih =>
        have hsum_eq : (fun x ↦ ∑ u ∈ insert w I, term u x) =
            fun x ↦ term w x + ∑ u ∈ I, term u x :=
          funext fun _ ↦ Finset.sum_insert hw_not
        rw [hsum_eq]
        simpa using (hI w (Finset.mem_insert_self w I)).add_right
          (ih fun u hu ↦ hI u (Finset.mem_insert_of_mem hu))
  have h_er := hsum_zero (vᶜ.powerset.erase ∅) hw_zero
  obtain ⟨⟨I0, hI0⟩, _, hval0⟩ := rsIntegral_orientedSubBoxIntegral_indef v hf hg a
  have hI0_eq : HasOrientedRSIntegral g (term ∅) s t (mixedRSIntegral v g f s t) := by
    rw [h0_eq, ← hval0, hI0.rsIntegral_eq]
    exact hI0
  have hsplit_er : (fun x ↦ ∑ w ∈ vᶜ.powerset, term w x) =
      fun x ↦ term ∅ x + ∑ w ∈ vᶜ.powerset.erase ∅, term w x :=
    funext fun x ↦ (Finset.add_sum_erase vᶜ.powerset (fun w ↦ term w x)
      (Finset.empty_mem_powerset _)).symm
  have hfinal : HasOrientedRSIntegral g
      (fun x ↦ orientedSubBoxIntegral v (fun r ↦ subRectIncrement vᶜ f a x r) a x x)
      s t (mixedRSIntegral v g f s t) := by
    rw [hsplit, hsplit_er]
    simpa using hI0_eq.add_right h_er
  exact ⟨⟨_, hfinal⟩, hfinal.rsIntegral_eq⟩

end MixedDifferentialCalculus

end Papers.arxiv_2511_11110

end

