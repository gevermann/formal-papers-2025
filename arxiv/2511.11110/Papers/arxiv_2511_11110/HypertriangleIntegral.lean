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

public import Papers.arxiv_2511_11110.HypertriangleDomains
public import Papers.arxiv_2511_11110.DifferentialCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypertriangle Riemann-Stieltjes Integrals

This module defines multiple Riemann-Stieltjes integrals over hypertriangles `hypertriangle t`
and their hypercube complements `boundingCube t \ hypertriangle t` (`Section 3.2` of
`versio6.tex`), proves the hypercube additivity identity
`rsIntegral f g (dualCorner t) t =`
`  hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t`
for both `coordSum t ≥ 0` and `coordSum t < 0`, and establishes vanishing and continuity on the
diagonal hyperplane `coordSum t = 0` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.hypertriangleRSIntegralNonneg` and
  `Papers.arxiv_2511_11110.complHypertriangleRSIntegralNonneg`:
  hypertriangle and complementary-region RS integrals for `0 ≤ coordSum t`.
* `Papers.arxiv_2511_11110.hypertriangleRSIntegral` and
  `Papers.arxiv_2511_11110.complHypertriangleRSIntegral`:
  unified definitions over both signs of `coordSum t` (agreeing with Equations `(13)` and `(16)`).
* `Papers.arxiv_2511_11110.hypertriangleRSIntegral_add_complHypertriangleRSIntegral` and
  `Papers.arxiv_2511_11110.rsIntegral_boundingCube_eq_add`:
  hypercube decomposition into hypertriangle and complement integrals.
* `Papers.arxiv_2511_11110.hypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero`,
  `Papers.arxiv_2511_11110.complHypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero`,
  `Papers.arxiv_2511_11110.signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral_on`,
  `Papers.arxiv_2511_11110.continuousOn_orientedSimplexIntegral_closedBall`,
  `Papers.arxiv_2511_11110.continuousOn_signAdjustedHypertriangleRSIntegral_closedBall`,
  `Papers.arxiv_2511_11110.tendsto_hypertriangleRSIntegral_of_coordSum_zero`,
  `Papers.arxiv_2511_11110.tendsto_rsIntegral_boundingCube_of_coordSum_zero`, and
  `Papers.arxiv_2511_11110.tendsto_complHypertriangleRSIntegral_of_coordSum_zero`:
  degeneracy, local simplex-integral continuity, and continuity across `coordSum t = 0`.

## Source correspondence

* Section 3.2 (`versio6.tex`, lines 745–847 and 941–970, including Equations `(13)`, `(16)`,
  and Remark 3.7): `hypertriangleRSIntegral`, `complHypertriangleRSIntegral`,
  `hypertriangleRSIntegral_add_complHypertriangleRSIntegral`, and local continuity as
  `coordSum t → 0`.

## Formalization notes

* **Lower-order mixed partial regularity (`Section 3.2` / `Remark 3.7`, `versio6.tex:750`)**:
  The source assumes only continuity of `f_t` on `boundingCube t`; Lean strengthens this to
  `HasContMixedPartialsOn Finset.univ f` so all lower-dimensional face integrals over
  `hypertriangleSub v t` and `boundingSubCube v t` are well-defined and continuous. See
  `not_integrable_theorem33_section32_oscillatorySnd2D` in `MixedRegularityErrata.lean` and
  `Papers/arxiv_2511_11110/README.md` (`## Formalization Notes`, §1).
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2511_11110

section HypertriangleIntegral

variable {N : ℕ}

/-! ### Helper lemmas on symmetric corner averages, sub-cubes, and simplex integrals -/

private theorem continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ I, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a I ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ℝ} {s : Set X} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a I ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (I : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ I, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (nhds 0) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a I ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      simpa using (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_aux {ι α : Type*} {l : Filter α} (I : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ I, Tendsto (f i) l (nhds (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (nhds (∑ i ∈ I, c i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a I ha ih =>
      have hsum_f : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      have hsum_c : ∑ i ∈ insert a I, c i = c a + ∑ i ∈ I, c i := Finset.sum_insert ha
      rw [hsum_f, hsum_c]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem sum_powerset_erase_empty_split (Φ : Finset (Fin N) → ℝ) :
    Φ ∅ + ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card * Φ v =
      (Φ ∅ - (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1, Φ v) +
        (-(((N - 1 : ℝ) / N) * ∑ v ∈ Finset.univ with v.card = 1, Φ v) +
          ∑ v ∈ Finset.univ with 2 ≤ v.card, (-1 : ℝ) ^ v.card * Φ v) := by
  have hne_split : (Finset.univ : Finset (Fin N)).powerset.erase ∅ =
      (Finset.univ.filter fun v : Finset (Fin N) ↦ v.card = 1) ∪
        (Finset.univ.filter fun v : Finset (Fin N) ↦ 2 ≤ v.card) := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hpos : 0 < v.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    · rintro (h1 | h2) <;> intro h <;> simp_all
  have hdisj : Disjoint (Finset.univ.filter fun v : Finset (Fin N) ↦ v.card = 1)
      (Finset.univ.filter fun v : Finset (Fin N) ↦ 2 ≤ v.card) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hne_split, Finset.sum_union hdisj]
  have hcard1 : (∑ v ∈ Finset.univ with v.card = 1, (-1 : ℝ) ^ v.card * Φ v) =
      -∑ v ∈ Finset.univ with v.card = 1, Φ v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hc : v.card = 1 := (Finset.mem_filter.mp hv).2
    simp [hc]
  rw [hcard1]
  by_cases hN : N = 0
  · subst hN
    have hfilt1 : ((Finset.univ : Finset (Finset (Fin 0))).filter fun v ↦ v.card = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hc
      have hle : v.card ≤ 0 := by simpa using Finset.card_le_univ v
      omega
    have hfilt2 : ((Finset.univ : Finset (Finset (Fin 0))).filter fun v ↦ 2 ≤ v.card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hc
      have hle : v.card ≤ 0 := by simpa using Finset.card_le_univ v
      omega
    rw [hfilt1, hfilt2]
    simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hcoeff : (1 : ℝ) / N + (N - 1 : ℝ) / N = 1 := by
      field_simp [hN_ne]; ring
    linear_combination (∑ v ∈ Finset.univ with v.card = 1, Φ v) * hcoeff

private theorem subEmbed_eq_subBoxSplice (v : Finset (Fin N)) (u : v → ℝ) (z : Fin N → ℝ) :
    subEmbed v u z = subBoxSplice v z u := by
  ext i
  rw [subBoxSplice_def]
  by_cases hi : i ∈ v
  · simp [hi]
  · simp [hi]

private theorem subBoxIcc_boundingCube_eq_boundingSubCube (v : Finset (Fin N)) (t : Fin N → ℝ) :
    subBoxIcc v (dualCorner t ⊓ t) (dualCorner t ⊔ t) = boundingSubCube v t := by
  ext u
  rw [subBoxIcc_def, boundingSubCube_def]
  by_cases ht : 0 ≤ coordSum t
  · have hle : ∀ i : Fin N, dualCorner t i ≤ t i := dualCorner_le_of_coordSum_nonneg ht
    have hinf : dualCorner t ⊓ t = dualCorner t := funext fun i ↦ inf_eq_left.mpr (hle i)
    have hsup : dualCorner t ⊔ t = t := funext fun i ↦ sup_eq_right.mpr (hle i)
    simp only [ht, ↓reduceIte, hinf, hsup, Set.mem_univ_pi, Set.mem_Icc, Pi.le_def,
      subProj_apply, forall_and]
  · have hle : ∀ i : Fin N, t i ≤ dualCorner t i :=
      le_dualCorner_of_coordSum_nonpos (not_le.mp ht).le
    have hinf : dualCorner t ⊓ t = t := funext fun i ↦ inf_eq_right.mpr (hle i)
    have hsup : dualCorner t ⊔ t = dualCorner t := funext fun i ↦ sup_eq_left.mpr (hle i)
    simp only [ht, ↓reduceIte, hinf, hsup, Set.mem_univ_pi, Set.mem_Icc, Pi.le_def,
      subProj_apply, forall_and]

private theorem hyperrect_inf_sup_dualCorner_eq_boundingCube (t : Fin N → ℝ) :
    hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t) = boundingCube t := by
  rw [boundingCube_def]
  by_cases ht : 0 ≤ coordSum t
  · have hinf : dualCorner t ⊓ t = dualCorner t :=
      funext fun i ↦ inf_eq_left.mpr (dualCorner_le_of_coordSum_nonneg ht i)
    have hsup : dualCorner t ⊔ t = t :=
      funext fun i ↦ sup_eq_right.mpr (dualCorner_le_of_coordSum_nonneg ht i)
    simp [ht, hinf, hsup]
  · have hle : ∀ i, t i ≤ dualCorner t i :=
      le_dualCorner_of_coordSum_nonpos (not_le.mp ht).le
    have hinf : dualCorner t ⊓ t = t := funext fun i ↦ inf_eq_right.mpr (hle i)
    have hsup : dualCorner t ⊔ t = dualCorner t := funext fun i ↦ sup_eq_left.mpr (hle i)
    simp [ht, hinf, hsup]

private theorem integrableOn_subEmbed_boundingSubCube (v : Finset (Fin N)) (w : Finset (Fin N))
    (φ : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ} (hφ : ContinuousOn φ (boundingCube t)) :
    IntegrableOn (fun u : v → ℝ ↦ φ (coordSplice w (dualCorner t) (subEmbed v u t)))
      (boundingSubCube v t) := by
  have hcont : Continuous fun u : v → ℝ ↦ coordSplice w (dualCorner t) (subEmbed v u t) := by
    refine continuous_pi fun i ↦ ?_
    have hfun : (fun u : v → ℝ ↦ coordSplice w (dualCorner t) (subEmbed v u t) i) =
        fun u ↦ if hiw : i ∈ w then dualCorner t i
          else if hiv : i ∈ v then u ⟨i, hiv⟩ else t i := by
      ext u
      by_cases hiw : i ∈ w <;> by_cases hiv : i ∈ v <;> simp [hiw, hiv]
    rw [hfun]
    by_cases hiw : i ∈ w
    · simp only [hiw, ↓reduceDIte]; exact continuous_const
    · by_cases hiv : i ∈ v
      · simp only [hiw, hiv, ↓reduceDIte]; exact continuous_apply (⟨i, hiv⟩ : ↥v)
      · simp only [hiw, hiv, ↓reduceDIte]; exact continuous_const
  refine (hφ.comp hcont.continuousOn fun u hu ↦ ?_).integrableOn_compact
    (isCompact_boundingSubCube v t)
  rw [← hyperrect_inf_sup_dualCorner_eq_boundingCube t]
  rw [← subBoxIcc_boundingCube_eq_boundingSubCube v t] at hu
  refine coordSplice_mem_hyperrect w (left_mem_hyperrect_inf_sup (dualCorner t) t) ?_
  rw [subEmbed_eq_subBoxSplice]
  exact subBoxSplice_mem_hyperrect (right_mem_hyperrect_inf_sup (dualCorner t) t)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hu

private theorem integrableOn_subEmbed_boundingSubCube_simple (v : Finset (Fin N))
    (φ : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ} (hφ : ContinuousOn φ (boundingCube t)) :
    IntegrableOn (fun u : v → ℝ ↦ φ (subEmbed v u t)) (boundingSubCube v t) := by
  simpa using integrableOn_subEmbed_boundingSubCube v ∅ φ hφ

private theorem setIntegral_boundingSubCube_eq_add (v : Finset (Fin N)) (φ : (Fin N → ℝ) → ℝ)
    {t : Fin N → ℝ} (hφ : ContinuousOn φ (boundingCube t)) :
    ∫ u in boundingSubCube v t, φ (subEmbed v u t) =
      (∫ u in hypertriangleSub v t, φ (subEmbed v u t)) +
        ∫ u in boundingSubCube v t \ hypertriangleSub v t, φ (subEmbed v u t) := by
  have hsub : hypertriangleSub v t ⊆ boundingSubCube v t :=
    hypertriangleSub_subset_boundingSubCube v t
  have hmeas_tri : MeasurableSet (hypertriangleSub v t) := measurableSet_hypertriangleSub v t
  have hmeas_diff : MeasurableSet (boundingSubCube v t \ hypertriangleSub v t) :=
    (measurableSet_boundingSubCube v t).diff hmeas_tri
  have hint : IntegrableOn (fun u : v → ℝ ↦ φ (subEmbed v u t)) (boundingSubCube v t) :=
    integrableOn_subEmbed_boundingSubCube_simple v φ hφ
  have hdisj : Disjoint (hypertriangleSub v t) (boundingSubCube v t \ hypertriangleSub v t) :=
    disjoint_sdiff_self_right
  have hun : hypertriangleSub v t ∪ (boundingSubCube v t \ hypertriangleSub v t) =
      boundingSubCube v t :=
    Set.union_sdiff_cancel hsub
  rw [← hun] at hint
  conv_lhs => rw [← hun]
  exact setIntegral_union hdisj hmeas_diff
    (hint.mono_set Set.subset_union_left)
    (hint.mono_set Set.subset_union_right)

private theorem setIntegral_boundingSubCube_eq_subBoxSetIntegral (v : Finset (Fin N))
    (w : Finset (Fin N)) (φ : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) :
    subBoxSetIntegral v φ (dualCorner t ⊓ t) (dualCorner t ⊔ t) (coordSplice w (dualCorner t) t) =
      ∫ u in boundingSubCube v t,
        φ (coordSplice (w \ v) (dualCorner t) (subEmbed v u t)) := by
  rw [subBoxSetIntegral_def, subBoxIcc_boundingCube_eq_boundingSubCube v t]
  refine setIntegral_congr_fun (measurableSet_boundingSubCube v t) fun u _ ↦ ?_
  refine congrArg φ ?_
  ext i
  by_cases hiv : i ∈ v
  · have hiwv : i ∉ w \ v := fun h ↦ (Finset.mem_sdiff.mp h).2 hiv
    simp [subBoxSplice_def, hiv, hiwv]
  · by_cases hiw : i ∈ w
    · have hiwv : i ∈ w \ v := Finset.mem_sdiff.mpr ⟨hiw, hiv⟩
      simp [subBoxSplice_def, hiv, hiw, hiwv]
    · have hiwv : i ∉ w \ v := fun h ↦ hiw (Finset.mem_sdiff.mp h).1
      simp [subBoxSplice_def, hiv, hiw, hiwv]

private theorem subRectIncrement_subBoxSetIntegral_eq_sum (v : Finset (Fin N))
    (φ : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ} (hφ : ContinuousOn φ (boundingCube t)) :
    subRectIncrement vᶜ
        (fun r ↦ subBoxSetIntegral v φ (dualCorner t ⊓ t) (dualCorner t ⊔ t) r)
        (dualCorner t) t t =
      (∫ u in boundingSubCube v t, φ (subEmbed v u t)) +
        ∫ u in boundingSubCube v t,
          ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
            φ (coordSplice w (dualCorner t) (subEmbed v u t)) := by
  rw [subRectIncrement_def,
    ← Finset.add_sum_erase (vᶜ).powerset _ (Finset.empty_mem_powerset vᶜ)]
  have h0 : (-1 : ℝ) ^ (∅ : Finset (Fin N)).card *
      subBoxSetIntegral v φ (dualCorner t ⊓ t) (dualCorner t ⊔ t)
        (coordSplice vᶜ (coordSplice ∅ (dualCorner t) t) t) =
      ∫ u in boundingSubCube v t, φ (subEmbed v u t) := by
    simp only [Finset.card_empty, pow_zero, one_mul, coordSplice_empty, coordSplice_self]
    simpa using setIntegral_boundingSubCube_eq_subBoxSetIntegral v ∅ φ t
  have hrest : (∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
        subBoxSetIntegral v φ (dualCorner t ⊓ t) (dualCorner t ⊔ t)
          (coordSplice vᶜ (coordSplice w (dualCorner t) t) t)) =
      ∫ u in boundingSubCube v t,
        ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
          φ (coordSplice w (dualCorner t) (subEmbed v u t)) := by
    have hint : ∀ w ∈ (vᶜ).powerset.erase ∅,
        IntegrableOn (fun u : v → ℝ ↦
          (-1 : ℝ) ^ w.card * φ (coordSplice w (dualCorner t) (subEmbed v u t)))
          (boundingSubCube v t) := fun w _ ↦
      (integrableOn_subEmbed_boundingSubCube v w φ hφ).const_mul _
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_sub : w ⊆ vᶜ := Finset.mem_powerset.mp (Finset.mem_erase.mp hw).2
    have hsp_eq : coordSplice vᶜ (coordSplice w (dualCorner t) t) t =
        coordSplice w (dualCorner t) t := by
      ext i
      by_cases hivc : i ∈ vᶜ
      · simp [hivc]
      · have hiw : i ∉ w := fun h ↦ hivc (hw_sub h)
        simp [hivc, hiw]
    have hdiff_eq : w \ v = w := by
      ext i; simp only [Finset.mem_sdiff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_compl.mp (hw_sub h)⟩⟩
    rw [hsp_eq, setIntegral_boundingSubCube_eq_subBoxSetIntegral v w φ t, hdiff_eq,
      MeasureTheory.integral_const_mul]
  rw [h0, hrest]

private theorem hasOrientedRSIntegral_inf_sup_iff {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    {I : ℝ} :
    HasOrientedRSIntegral f g (s ⊓ t) (s ⊔ t) (orientationSign Finset.univ s t * I) ↔
      HasOrientedRSIntegral f g s t I := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hu : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rw [hasOrientedRSIntegral_def, hasOrientedRSIntegral_def, hu,
      hasOrientedSubRSIntegral_empty_iff, hasOrientedSubRSIntegral_empty_iff,
      orientationSign_empty, one_mul]
    have hst_eq : (s ⊔ t : Fin 0 → ℝ) = t := Subsingleton.elim _ _
    rw [hst_eq]
  · have hu : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    rw [hasOrientedRSIntegral_def, hasOrientedRSIntegral_def,
      hasOrientedSubRSIntegral_of_nonempty_iff hu,
      hasOrientedSubRSIntegral_of_nonempty_iff hu]
    have hsign : orientationSign Finset.univ (s ⊓ t) (s ⊔ t) = 1 :=
      orientationSign_of_le fun _ _ ↦ inf_le_sup
    have hinf : (s ⊓ t) ⊓ (s ⊔ t) = s ⊓ t := by ext i; simp
    have hsup : (s ⊓ t) ⊔ (s ⊔ t) = s ⊔ t := by ext i; simp
    rw [hsign, one_mul]
    constructor <;> intro h
    · exact h.congr_box hu (fun i _ ↦ congrFun hinf i) (fun i _ ↦ congrFun hsup i)
        fun _ hi ↦ (hi (Finset.mem_univ _)).elim
    · exact h.congr_box hu (fun i _ ↦ congrFun hinf.symm i) (fun i _ ↦ congrFun hsup.symm i)
        fun _ hi ↦ (hi (Finset.mem_univ _)).elim

private theorem rsIntegral_inf_sup (f g : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rsIntegral f g (s ⊓ t) (s ⊔ t) = orientationSign Finset.univ s t * rsIntegral f g s t := by
  classical
  by_cases hex : ∃ I, HasOrientedRSIntegral f g s t I
  · obtain ⟨I, hI⟩ := hex
    have hI' := hasOrientedRSIntegral_inf_sup_iff.mpr hI
    rw [hI.rsIntegral_eq, hI'.rsIntegral_eq]
  · have hex' : ¬ ∃ J, HasOrientedRSIntegral f g (s ⊓ t) (s ⊔ t) J := by
      rintro ⟨J, hJ⟩
      have hJ' : HasOrientedRSIntegral f g (s ⊓ t) (s ⊔ t)
          (orientationSign Finset.univ s t * (orientationSign Finset.univ s t * J)) := by
        simpa [← mul_assoc, orientationSign_mul_self] using hJ
      exact hex ⟨_, hasOrientedRSIntegral_inf_sup_iff.mp hJ'⟩
    rw [rsIntegral_def, subRSIntegral_def, rsIntegral_def, subRSIntegral_def]
    simp only [hasOrientedRSIntegral_def] at hex hex'
    simp [hex, hex']

/-! ### Nonnegative and negative cases of hypertriangle and complement RS integrals -/

/-- Hypertriangle Riemann-Stieltjes integral over `hypertriangle t` in the nonnegative half-space
`0 ≤ coordSum t`, defined via the integration-by-parts allocation over `hypertriangleSub v t`
(`v ≠ ∅`) and the symmetric `|v| = 1` corner average. -/
noncomputable def hypertriangleRSIntegralNonneg (f g : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) : ℝ :=
  f t * g t -
    (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
      f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
    ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
      ∫ u in hypertriangleSub v t,
        mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)

/-- Complementary-region Riemann-Stieltjes integral over `boundingCube t \ hypertriangle t` in
the nonnegative half-space `0 ≤ coordSum t`. -/
noncomputable def complHypertriangleRSIntegralNonneg (f g : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) :
    ℝ :=
  -((N - 1 : ℝ) / N) * ∑ v ∈ Finset.univ with v.card = 1,
      f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
    (∑ v ∈ Finset.univ with 2 ≤ v.card, (-1 : ℝ) ^ v.card *
      f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) +
    ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
      ((∫ u in boundingSubCube v t \ hypertriangleSub v t,
          mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
        ∫ u in boundingSubCube v t,
          ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
            mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
              g (coordSplice w (dualCorner t) (subEmbed v u t)))

/-- Unified hypertriangle Riemann-Stieltjes integral over `hypertriangle t` across both
coordinate-sum half-spaces `0 ≤ coordSum t` and `coordSum t < 0`. -/
noncomputable def hypertriangleRSIntegral (f g : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) : ℝ :=
  if 0 ≤ coordSum t then
    hypertriangleRSIntegralNonneg f g t
  else
    (-1 : ℝ) ^ N *
      (f t * g t -
        (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          ∫ u in hypertriangleSub v t,
            mixedPartial v f (subEmbed v u t) * g (subEmbed v u t))

/-- Unified complementary-region Riemann-Stieltjes integral over `boundingCube t \ hypertriangle t`
across both coordinate-sum half-spaces `0 ≤ coordSum t` and `coordSum t < 0`. -/
noncomputable def complHypertriangleRSIntegral (f g : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) : ℝ :=
  if 0 ≤ coordSum t then
    complHypertriangleRSIntegralNonneg f g t
  else
    (-1 : ℝ) ^ N *
      (-((N - 1 : ℝ) / N) * ∑ v ∈ Finset.univ with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
        (∑ v ∈ Finset.univ with 2 ≤ v.card, (-1 : ℝ) ^ v.card *
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          ((∫ u in boundingSubCube v t \ hypertriangleSub v t,
              mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
            ∫ u in boundingSubCube v t,
              ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
                mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
                  g (coordSplice w (dualCorner t) (subEmbed v u t))))

theorem hypertriangleRSIntegral_of_nonneg (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ}
    (ht : 0 ≤ coordSum t) :
    hypertriangleRSIntegral f g t = hypertriangleRSIntegralNonneg f g t := by
  simp [hypertriangleRSIntegral, ht]

theorem complHypertriangleRSIntegral_of_nonneg (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ}
    (ht : 0 ≤ coordSum t) :
    complHypertriangleRSIntegral f g t = complHypertriangleRSIntegralNonneg f g t := by
  simp [complHypertriangleRSIntegral, ht]

theorem hypertriangleRSIntegral_of_neg (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ}
    (ht : coordSum t < 0) :
    hypertriangleRSIntegral f g t =
      (-1 : ℝ) ^ N *
        (f t * g t -
          (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
            f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
          ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
            ∫ u in hypertriangleSub v t,
              mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) := by
  simp [hypertriangleRSIntegral, not_le.mpr ht]

theorem complHypertriangleRSIntegral_of_neg (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ}
    (ht : coordSum t < 0) :
    complHypertriangleRSIntegral f g t =
      (-1 : ℝ) ^ N *
        (-((N - 1 : ℝ) / N) * ∑ v ∈ Finset.univ with v.card = 1,
            f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
          (∑ v ∈ Finset.univ with 2 ≤ v.card, (-1 : ℝ) ^ v.card *
            f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) +
          ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
            ((∫ u in boundingSubCube v t \ hypertriangleSub v t,
                mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
              ∫ u in boundingSubCube v t,
                ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
                  mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
                    g (coordSplice w (dualCorner t) (subEmbed v u t)))) := by
  simp [complHypertriangleRSIntegral, not_le.mpr ht]

/-! ### Hypercube additivity decomposition: ∫_R f dg = ∫_T f dg + ∫_{R \ T} f dg -/

/-- Hypercube decomposition theorem: for `f` with continuous mixed partial derivatives of all orders
on `boundingCube t` and `g` continuous on `boundingCube t`, the oriented integral
`rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t)` over the bounding hypercube exists and
decomposes as `hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t` across both
`0 ≤ coordSum t` and `coordSum t < 0`. -/
theorem hypertriangleRSIntegral_add_complHypertriangleRSIntegral
    {f g : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ}
    (hf : HasContMixedPartialsOn Finset.univ f (boundingCube t))
    (hg : ContinuousOn g (boundingCube t)) :
    (∃ I, HasOrientedRSIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t) I) ∧
    hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t =
      rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t) := by
  have hrect : hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t) = boundingCube t :=
    hyperrect_inf_sup_dualCorner_eq_boundingCube t
  have hf' : HasContMixedPartialsOn Finset.univ f
      (hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t)) := hrect ▸ hf
  have hg' : ContinuousOn g (hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t)) := hrect ▸ hg
  have hz_t : t ∈ hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t) :=
    right_mem_hyperrect_inf_sup (dualCorner t) t
  have hIBP := hasOrientedSubRSIntegral_of_cont_smooth (u := Finset.univ)
    (f := g) (g := f) (s := dualCorner t) (t := t) (z := t) hg' hf' hz_t
  have hex_orig : ∃ I, HasOrientedRSIntegral f g (dualCorner t) t I :=
    ⟨_, hasOrientedRSIntegral_def f g (dualCorner t) t _ ▸ hIBP⟩
  obtain ⟨I0, hI0⟩ := hex_orig
  refine ⟨⟨orientationSign Finset.univ (dualCorner t) t * I0,
    hasOrientedRSIntegral_inf_sup_iff.mpr hI0⟩, ?_⟩
  rw [rsIntegral_inf_sup, rsIntegral_def, hIBP.subRSIntegral_eq]
  have hsub_eq : ∀ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
      subRectIncrement (Finset.univ \ v)
          (fun r ↦ orientedSubBoxIntegral v
            (fun x ↦ g x * mixedPartial v f x) (dualCorner t) t r)
          (dualCorner t) t t =
        orientationSign v (dualCorner t) t *
          ((∫ u in boundingSubCube v t, mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
            ∫ u in boundingSubCube v t,
              ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
                mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
                  g (coordSplice w (dualCorner t) (subEmbed v u t))) := by
    intro v _
    have hcomp : Finset.univ \ v = vᶜ := rfl
    rw [hcomp]
    simp_rw [orientedSubBoxIntegral_def, subRectIncrement_const_mul]
    congr 1
    have hcont_v : ContinuousOn (fun x ↦ mixedPartial v f x * g x) (boundingCube t) :=
      (hf.continuousOn_mixedPartial (Finset.subset_univ v)).mul hg
    have heq_mul : (fun x ↦ g x * mixedPartial v f x) = fun x ↦ mixedPartial v f x * g x :=
      funext fun x ↦ mul_comm _ _
    rw [heq_mul]
    simpa [mul_assoc] using subRectIncrement_subBoxSetIntegral_eq_sum v
      (fun x ↦ mixedPartial v f x * g x) hcont_v
  have h0_term : (-1 : ℝ) ^ (∅ : Finset (Fin N)).card *
      subRectIncrement (Finset.univ \ ∅)
        (fun r ↦ orientedSubBoxIntegral ∅
          (fun x ↦ g x * mixedPartial ∅ f x) (dualCorner t) t r)
        (dualCorner t) t t =
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset, (-1 : ℝ) ^ v.card *
        (f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) := by
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty,
      orientedSubBoxIntegral_empty, mixedPartial_empty, subRectIncrement_def,
      Finset.powerset_univ, coordSplice_univ]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  let Φ : Finset (Fin N) → ℝ := fun v ↦
    f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)
  let B : Finset (Fin N) → ℝ := fun v ↦
    (∫ u in boundingSubCube v t, mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
      ∫ u in boundingSubCube v t,
        ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
          mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
            g (coordSplice w (dualCorner t) (subEmbed v u t))
  let Tval : Finset (Fin N) → ℝ := fun v ↦
    ∫ u in hypertriangleSub v t, mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)
  have hB_split : ∀ v : Finset (Fin N), B v - Tval v =
      (∫ u in boundingSubCube v t \ hypertriangleSub v t,
          mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
        ∫ u in boundingSubCube v t,
          ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
            mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
              g (coordSplice w (dualCorner t) (subEmbed v u t)) := fun v ↦ by
    have hcont_v : ContinuousOn (fun x ↦ mixedPartial v f x * g x) (boundingCube t) :=
      (hf.continuousOn_mixedPartial (Finset.subset_univ v)).mul hg
    dsimp only [B, Tval]
    linarith [setIntegral_boundingSubCube_eq_add v (fun x ↦ mixedPartial v f x * g x) hcont_v]
  have hRHS_rew : (∑ q ∈ (Finset.univ : Finset (Fin N)).powerset, (-1 : ℝ) ^ q.card *
        subRectIncrement (Finset.univ \ q)
          (fun r ↦ orientedSubBoxIntegral q
            (fun x ↦ g x * mixedPartial q f x) (dualCorner t) t r)
          (dualCorner t) t t) =
      (Φ ∅ + ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * Φ v) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * (orientationSign v (dualCorner t) t * B v) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin N)).powerset _
      (Finset.empty_mem_powerset _), h0_term,
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin N)).powerset _
        (Finset.empty_mem_powerset _)]
    dsimp only [Φ]
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hsub_eq v hv]
  rw [hRHS_rew]
  have hcompl_eq : ∀ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
      (∫ u in boundingSubCube v t \ hypertriangleSub v t,
          mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
        ∫ u in boundingSubCube v t,
          ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
            mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
              g (coordSplice w (dualCorner t) (subEmbed v u t)) =
      B v - Tval v := fun v _ ↦ (hB_split v).symm
  have hsplit_c : (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℝ) ^ v.card *
          ((∫ u in boundingSubCube v t \ hypertriangleSub v t,
              mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
            ∫ u in boundingSubCube v t,
              ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
                mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
                  g (coordSplice w (dualCorner t) (subEmbed v u t)))) =
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℝ) ^ v.card * (B v - Tval v) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [hcompl_eq v hv]
  have h0_eval : Φ ∅ = f t * g t := by simp [Φ]
  have hcard1_eval : (∑ v ∈ Finset.univ with v.card = 1, Φ v) =
      ∑ v ∈ Finset.univ with v.card = 1,
        f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) := rfl
  have hcard2_eval : (∑ v ∈ Finset.univ with 2 ≤ v.card, (-1 : ℝ) ^ v.card * Φ v) =
      ∑ v ∈ Finset.univ with 2 ≤ v.card, (-1 : ℝ) ^ v.card *
        f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) :=
    Finset.sum_congr rfl fun v _ ↦ by dsimp [Φ]; ring
  by_cases ht : 0 ≤ coordSum t
  · rw [hypertriangleRSIntegral_of_nonneg f g ht, complHypertriangleRSIntegral_of_nonneg f g ht]
    have hsign_one : ∀ v : Finset (Fin N), orientationSign v (dualCorner t) t = 1 := fun v ↦
      orientationSign_of_le fun i _ ↦ dualCorner_le_of_coordSum_nonneg ht i
    have hB_sum : (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * (orientationSign v (dualCorner t) t * B v)) =
        (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * Tval v) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * (B v - Tval v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hsign_one v]
      ring
    rw [hsign_one Finset.univ, one_mul, sum_powerset_erase_empty_split Φ, hB_sum]
    dsimp only [hypertriangleRSIntegralNonneg, complHypertriangleRSIntegralNonneg, Φ, Tval]
    rw [hsplit_c, ← h0_eval, ← hcard1_eval, ← hcard2_eval]
    ring
  · have ht_neg : coordSum t < 0 := not_le.mp ht
    rw [hypertriangleRSIntegral_of_neg f g ht_neg, complHypertriangleRSIntegral_of_neg f g ht_neg]
    have hsign_neg : ∀ v : Finset (Fin N),
        orientationSign v (dualCorner t) t = (-1 : ℝ) ^ v.card := fun v ↦ by
      simp only [orientationSign_def]
      have hlt : ∀ i, t i < dualCorner t i := lt_dualCorner_of_coordSum_neg ht_neg
      have hfilt : {i ∈ v | t i < dualCorner t i} = v := by
        ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact hlt i
      rw [hfilt]
    have hB_sum : (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * (orientationSign v (dualCorner t) t * B v)) =
        (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, Tval v) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (B v - Tval v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hsign_neg v, ← mul_assoc, ← mul_pow]
      norm_num
    have hsplit_c_neg : (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          ((∫ u in boundingSubCube v t \ hypertriangleSub v t,
              mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
            ∫ u in boundingSubCube v t,
              ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
                mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
                  g (coordSplice w (dualCorner t) (subEmbed v u t)))) =
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (B v - Tval v) :=
      Finset.sum_congr rfl fun v hv ↦ hcompl_eq v hv
    have huniv_sign : orientationSign (Finset.univ : Finset (Fin N)) (dualCorner t) t =
        (-1 : ℝ) ^ N := by
      simpa [Finset.card_univ, Fintype.card_fin] using hsign_neg Finset.univ
    rw [huniv_sign, sum_powerset_erase_empty_split Φ, hB_sum]
    dsimp only [Tval]
    rw [hsplit_c_neg, ← h0_eval, ← hcard1_eval, ← hcard2_eval]
    ring

/-- Symmetric phrasing of hypercube decomposition: `rsIntegral` over the bounding cube splits as
`hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t`. -/
theorem rsIntegral_boundingCube_eq_add {f g : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ}
    (hf : HasContMixedPartialsOn Finset.univ f (boundingCube t))
    (hg : ContinuousOn g (boundingCube t)) :
    rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t) =
      hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t :=
  (hypertriangleRSIntegral_add_complHypertriangleRSIntegral hf hg).2.symm

/-- Nonnegative half-space specialization of hypercube decomposition: when `0 ≤ coordSum t`,
`hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t` equals
`rsIntegral f g (dualCorner t) t`. -/
theorem hypertriangleRSIntegral_add_complHypertriangleRSIntegral_of_nonneg
    {f g : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ} (ht : 0 ≤ coordSum t)
    (hf : HasContMixedPartialsOn Finset.univ f (boundingCube t))
    (hg : ContinuousOn g (boundingCube t)) :
    (∃ I, HasOrientedRSIntegral f g (dualCorner t) t I) ∧
    hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t =
      rsIntegral f g (dualCorner t) t := by
  have hle := dualCorner_le_of_coordSum_nonneg ht
  have hinf : dualCorner t ⊓ t = dualCorner t := funext fun i ↦ inf_eq_left.mpr (hle i)
  have hsup : dualCorner t ⊔ t = t := funext fun i ↦ sup_eq_right.mpr (hle i)
  simpa [hinf, hsup] using hypertriangleRSIntegral_add_complHypertriangleRSIntegral hf hg

/-- Negative half-space specialization of hypercube decomposition: when `coordSum t < 0`,
`hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t` equals
`rsIntegral f g t (dualCorner t)` (which is `(-1)^N * rsIntegral f g (dualCorner t) t`). -/
theorem hypertriangleRSIntegral_add_complHypertriangleRSIntegral_of_neg
    {f g : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ} (ht : coordSum t < 0)
    (hf : HasContMixedPartialsOn Finset.univ f (boundingCube t))
    (hg : ContinuousOn g (boundingCube t)) :
    (∃ I, HasOrientedRSIntegral f g t (dualCorner t) I) ∧
    hypertriangleRSIntegral f g t + complHypertriangleRSIntegral f g t =
      rsIntegral f g t (dualCorner t) := by
  have hle := le_dualCorner_of_coordSum_nonpos ht.le
  have hinf : dualCorner t ⊓ t = t := funext fun i ↦ inf_eq_right.mpr (hle i)
  have hsup : dualCorner t ⊔ t = dualCorner t := funext fun i ↦ sup_eq_left.mpr (hle i)
  simpa [hinf, hsup] using hypertriangleRSIntegral_add_complHypertriangleRSIntegral hf hg

/-! ### Degeneracy on the diagonal hyperplane `coordSum t = 0` -/

private theorem card_filter_card_eq_one (N : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter fun v ↦ v.card = 1).card = N := by
  have hbij : (Finset.univ : Finset (Fin N)).card =
      ((Finset.univ : Finset (Finset (Fin N))).filter fun v ↦ v.card = 1).card := by
    refine Finset.card_bij (fun i _ ↦ ({i} : Finset (Fin N))) ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
    · intro v hv
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hv).2
      exact ⟨i, Finset.mem_univ i, rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- On the hyperplane `coordSum t = 0` in positive dimension `[NeZero N]`, the hypertriangle
integral `hypertriangleRSIntegral f g t` vanishes identically. -/
theorem hypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero [NeZero N]
    (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ} (ht : coordSum t = 0) :
    hypertriangleRSIntegral f g t = 0 := by
  rw [hypertriangleRSIntegral_of_nonneg f g ht.ge, hypertriangleRSIntegralNonneg]
  have hdual : dualCorner t = t := dualCorner_eq_self_of_coordSum_eq_zero ht
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum1 : (1 / (N : ℝ)) * (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with v.card = 1,
        f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) =
      f t * g t := by
    simp only [hdual, coordSplice_self]
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_card_eq_one N]
    field_simp [hN_ne]
  have hint0 : ∀ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
      (-1 : ℝ) ^ v.card *
        (∫ u in hypertriangleSub v t, mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) =
      0 := by
    intro v hv
    have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
    rw [MeasureTheory.setIntegral_measure_zero _
      (volume_hypertriangleSub_eq_zero_of_coordSum_eq_zero hv_ne ht), mul_zero]
  rw [hsum1, Finset.sum_eq_zero hint0, sub_self, add_zero]

/-- On the hyperplane `coordSum t = 0` in positive dimension `[NeZero N]`, the bounding hypercube
integral `rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t)` vanishes identically. -/
theorem rsIntegral_boundingCube_eq_zero_of_coordSum_eq_zero [NeZero N]
    (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ} (ht : coordSum t = 0) :
    rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t) = 0 := by
  have hdual : dualCorner t = t := dualCorner_eq_self_of_coordSum_eq_zero ht
  rw [hdual, inf_idem, sup_idem]
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  have hzero : HasOrientedRSIntegral f g t t 0 := by
    rw [hasOrientedRSIntegral_of_le_iff fun _ ↦ le_rfl, hasRestrictedRSIntegral_def]
    exact (hasSubRestrictedRSIntegral_of_eq_iff huniv (fun _ _ ↦ le_rfl)
      ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _, rfl⟩).mpr rfl
  exact hzero.rsIntegral_eq

/-- On the hyperplane `coordSum t = 0` in positive dimension `[NeZero N]`, the complementary-region
integral `complHypertriangleRSIntegral f g t` vanishes identically. -/
theorem complHypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero [NeZero N]
    (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ} (ht : coordSum t = 0) :
    complHypertriangleRSIntegral f g t = 0 := by
  rw [complHypertriangleRSIntegral_of_nonneg f g ht.ge, complHypertriangleRSIntegralNonneg]
  have hdual : dualCorner t = t := dualCorner_eq_self_of_coordSum_eq_zero ht
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hbd_sum : -((N - 1 : ℝ) / N) *
        (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) +
      (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with 2 ≤ v.card, (-1 : ℝ) ^ v.card *
        f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) = 0 := by
    simp only [hdual, coordSplice_self]
    have hsplit1 : (∑ _v ∈ (Finset.univ : Finset (Finset (Fin N))) with _v.card = 1, f t * g t) =
        (N : ℝ) * (f t * g t) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_filter_card_eq_one N]
    have hpow0 : (∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card) = 0 := by
      have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
      simpa [Finset.powerset_univ] using sum_powerset_neg_one_pow_eq_zero huniv
    have hpart : (Finset.univ : Finset (Finset (Fin N))) =
        insert ∅ ((Finset.univ.filter fun v ↦ v.card = 1) ∪
          (Finset.univ.filter fun v ↦ 2 ≤ v.card)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases Nat.lt_trichotomy v.card 1 with h0 | h1 | h2
      · left; exact Finset.card_eq_zero.mp (by omega)
      · right; left; exact h1
      · right; right; exact h2
    have hnotmem_empty : (∅ : Finset (Fin N)) ∉
        (Finset.univ.filter fun v ↦ v.card = 1) ∪ (Finset.univ.filter fun v ↦ 2 ≤ v.card) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter fun v : Finset (Fin N) ↦ v.card = 1)
        (Finset.univ.filter fun v : Finset (Fin N) ↦ 2 ≤ v.card) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hsum_ge2 : (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with 2 ≤ v.card,
          (-1 : ℝ) ^ v.card) = (N : ℝ) - 1 := by
      have hfull : (∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card) =
          1 - (N : ℝ) + ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with 2 ≤ v.card,
            (-1 : ℝ) ^ v.card := by
        conv_lhs => rw [hpart, Finset.sum_insert hnotmem_empty, Finset.sum_union hdisj]
        have h1 : (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with v.card = 1,
              (-1 : ℝ) ^ v.card) = -(N : ℝ) := by
          have hcongr : (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with v.card = 1,
                (-1 : ℝ) ^ v.card) =
              ∑ _ ∈ Finset.univ.filter (fun v : Finset (Fin N) ↦ v.card = 1), (-1 : ℝ) :=
            Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_card_eq_one N]
          ring
        rw [Finset.card_empty, pow_zero, h1]
        ring
      linarith
    have hsum2 : (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with 2 ≤ v.card,
          (-1 : ℝ) ^ v.card * f t * g t) = ((N : ℝ) - 1) * (f t * g t) := by
      have hmul : (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with 2 ≤ v.card,
            (-1 : ℝ) ^ v.card * f t * g t) =
          (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))) with 2 ≤ v.card,
            (-1 : ℝ) ^ v.card) * (f t * g t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hmul, hsum_ge2]
    rw [hsplit1, hsum2]
    field_simp [hN_ne]
    ring
  have hint0 : ∀ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
      (-1 : ℝ) ^ v.card *
        ((∫ u in boundingSubCube v t \ hypertriangleSub v t,
            mixedPartial v f (subEmbed v u t) * g (subEmbed v u t)) +
          ∫ u in boundingSubCube v t,
            ∑ w ∈ (vᶜ).powerset.erase ∅, (-1 : ℝ) ^ w.card *
              mixedPartial v f (coordSplice w (dualCorner t) (subEmbed v u t)) *
                g (coordSplice w (dualCorner t) (subEmbed v u t))) = 0 := by
    intro v hv
    have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
    have hvol_b : MeasureTheory.volume (boundingSubCube v t) = 0 :=
      volume_boundingSubCube_eq_zero_of_coordSum_eq_zero hv_ne ht
    have hvol_diff : MeasureTheory.volume (boundingSubCube v t \ hypertriangleSub v t) = 0 :=
      MeasureTheory.measure_mono_null Set.sdiff_subset hvol_b
    rw [MeasureTheory.setIntegral_measure_zero _ hvol_diff,
      MeasureTheory.setIntegral_measure_zero _ hvol_b, add_zero, mul_zero]
  rw [hbd_sum, Finset.sum_eq_zero hint0, add_zero]

/-! ### Sign-adjusted hypertriangle RS integral and continuity on `coordSum t = 0` -/

/-- Sign-adjusted hypertriangle Riemann-Stieltjes integral equal to
`hypertriangleRSIntegral f g t` when `0 ≤ coordSum t` and `(-1)^N * hypertriangleRSIntegral f g t`
when `coordSum t < 0`. Across both half-spaces, for smooth `f` and continuous `g`, it admits a
single global continuous formula via `orientedSimplexIntegral`. -/
noncomputable def signAdjustedHypertriangleRSIntegral (f g : (Fin N → ℝ) → ℝ)
    (t : Fin N → ℝ) : ℝ :=
  if 0 ≤ coordSum t then hypertriangleRSIntegral f g t
  else (-1 : ℝ) ^ N * hypertriangleRSIntegral f g t

theorem signAdjustedHypertriangleRSIntegral_of_nonneg (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ}
    (ht : 0 ≤ coordSum t) :
    signAdjustedHypertriangleRSIntegral f g t = hypertriangleRSIntegral f g t := by
  simp [signAdjustedHypertriangleRSIntegral, ht]

theorem signAdjustedHypertriangleRSIntegral_of_neg (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ}
    (ht : coordSum t < 0) :
    signAdjustedHypertriangleRSIntegral f g t =
      (-1 : ℝ) ^ N * hypertriangleRSIntegral f g t := by
  simp [signAdjustedHypertriangleRSIntegral, not_le.mpr ht]

theorem abs_signAdjustedHypertriangleRSIntegral (f g : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) :
    |signAdjustedHypertriangleRSIntegral f g t| = |hypertriangleRSIntegral f g t| := by
  by_cases ht : 0 ≤ coordSum t
  · rw [signAdjustedHypertriangleRSIntegral_of_nonneg f g ht]
  · rw [signAdjustedHypertriangleRSIntegral_of_neg f g (not_le.mp ht), abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]

/-- When `[NeZero N]` and `coordSum t = 0`, `signAdjustedHypertriangleRSIntegral f g t` vanishes.
-/
theorem signAdjustedHypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero [NeZero N]
    (f g : (Fin N → ℝ) → ℝ) {t : Fin N → ℝ} (ht : coordSum t = 0) :
    signAdjustedHypertriangleRSIntegral f g t = 0 := by
  rw [signAdjustedHypertriangleRSIntegral_of_nonneg f g ht.ge,
    hypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero f g ht]

private noncomputable def clampBox (a b x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ max (a i) (min (b i) (x i))

private theorem continuous_clampBox (a b : Fin N → ℝ) : Continuous (clampBox a b) := by
  refine continuous_pi fun i ↦ ?_
  exact continuous_const.max (continuous_const.min (continuous_apply i))

private theorem clampBox_mem_hyperrect {a b : Fin N → ℝ} (hab : ∀ i, a i ≤ b i)
    (x : Fin N → ℝ) : clampBox a b x ∈ hyperrect a b := by
  rw [mem_hyperrect_iff]
  intro i
  exact ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩

private theorem clampBox_eq_self {a b x : Fin N → ℝ} (hx : x ∈ hyperrect a b) :
    clampBox a b x = x := by
  rw [mem_hyperrect_iff] at hx
  ext i
  have hi := hx i
  simp only [clampBox, min_eq_right hi.2, max_eq_right hi.1]

private theorem exists_continuous_ext_hyperrect {a b : Fin N → ℝ} (hab : ∀ i, a i ≤ b i)
    {φ : (Fin N → ℝ) → ℝ} (hφ : ContinuousOn φ (hyperrect a b)) :
    ∃ φ' : (Fin N → ℝ) → ℝ, Continuous φ' ∧ ∀ x ∈ hyperrect a b, φ' x = φ x :=
  ⟨φ ∘ clampBox a b, hφ.comp_continuous (continuous_clampBox a b) (clampBox_mem_hyperrect hab),
    fun _ hx ↦ congrArg φ (clampBox_eq_self hx)⟩

private theorem self_mem_boundingCube (t : Fin N → ℝ) : t ∈ boundingCube t := by
  rw [← hyperrect_inf_sup_dualCorner_eq_boundingCube]
  exact right_mem_hyperrect_inf_sup (dualCorner t) t

private theorem mem_boundingCube_iff_mem_uIcc (t x : Fin N → ℝ) :
    x ∈ boundingCube t ↔ ∀ i, x i ∈ Set.uIcc (dualCorner t i) (t i) := by
  by_cases ht : 0 ≤ coordSum t
  · rw [boundingCube_of_nonneg ht, mem_hyperrect_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Set.uIcc_of_le (dualCorner_le_of_coordSum_nonneg ht i), Set.mem_Icc]
  · have ht_neg : coordSum t < 0 := not_le.mp ht
    rw [boundingCube_of_neg ht_neg, mem_hyperrect_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Set.uIcc_of_ge (le_dualCorner_of_coordSum_nonpos ht_neg.le i), Set.mem_Icc]

private theorem boundingCube_update_subset {t : Fin N → ℝ} {i : Fin N} {c : ℝ}
    (hc : c ∈ Set.uIcc (dualCorner t i) (t i)) :
    boundingCube (Function.update t i c) ⊆ boundingCube t := by
  intro x hx
  rw [mem_boundingCube_iff_mem_uIcc] at hx ⊢
  intro j
  refine Set.uIcc_subset_uIcc ?_ ?_ (hx j)
  · by_cases hj : j = i
    · subst hj
      rw [dualCorner_update_self]
      exact Set.left_mem_uIcc
    · have hdual_j : dualCorner (Function.update t i c) j = dualCorner t j + (t i - c) := by
        rw [dualCorner_apply_eq_sub_coordSum, Function.update_of_ne hj,
          coordSum_update_eq_sub_dualCorner, dualCorner_apply_eq_sub_coordSum,
          dualCorner_apply_eq_sub_coordSum]
        ring
      rw [hdual_j]
      by_cases ht : 0 ≤ coordSum t
      · have hc' : dualCorner t i ≤ c ∧ c ≤ t i := by
          rwa [Set.uIcc_of_le (dualCorner_le_of_coordSum_nonneg ht i), Set.mem_Icc] at hc
        have hdi : dualCorner t i = t i - coordSum t := dualCorner_apply_eq_sub_coordSum t i
        have hdj : dualCorner t j = t j - coordSum t := dualCorner_apply_eq_sub_coordSum t j
        rw [Set.uIcc_of_le (dualCorner_le_of_coordSum_nonneg ht j), Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · have ht_neg : coordSum t < 0 := not_le.mp ht
        have hc' : t i ≤ c ∧ c ≤ dualCorner t i := by
          rwa [Set.uIcc_of_ge (le_dualCorner_of_coordSum_nonpos ht_neg.le i), Set.mem_Icc] at hc
        have hdi : dualCorner t i = t i - coordSum t := dualCorner_apply_eq_sub_coordSum t i
        have hdj : dualCorner t j = t j - coordSum t := dualCorner_apply_eq_sub_coordSum t j
        rw [Set.uIcc_of_ge (le_dualCorner_of_coordSum_nonpos ht_neg.le j), Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hc
    · rw [Function.update_of_ne hj]
      exact Set.right_mem_uIcc

private theorem foldr_singleSimplexIntegral_congr_boundingCube (L : List (Fin N))
    {φ₁ φ₂ : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ}
    (h : ∀ x ∈ boundingCube t, φ₁ x = φ₂ x) :
    L.foldr (fun i g x ↦ ∫ c in dualCorner x i..x i, g (Function.update x i c)) φ₁ t =
      L.foldr (fun i g x ↦ ∫ c in dualCorner x i..x i, g (Function.update x i c)) φ₂ t := by
  induction L generalizing t with
  | nil =>
      simp only [List.foldr_nil]
      exact h t (self_mem_boundingCube t)
  | cons i L' ih =>
      simp only [List.foldr_cons]
      refine intervalIntegral.integral_congr fun c hc ↦ ?_
      exact ih fun x hx ↦ h x (boundingCube_update_subset hc hx)

/-- Local congruence for `orientedSimplexIntegral`: `orientedSimplexIntegral v φ t` depends only
on the values of `φ` on `boundingCube t`. -/
theorem orientedSimplexIntegral_congr_boundingCube (v : Finset (Fin N))
    {φ₁ φ₂ : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ}
    (h : ∀ x ∈ boundingCube t, φ₁ x = φ₂ x) :
    orientedSimplexIntegral v φ₁ t = orientedSimplexIntegral v φ₂ t := by
  rw [orientedSimplexIntegral_def, orientedSimplexIntegral_def]
  exact foldr_singleSimplexIntegral_congr_boundingCube (v.sort (· ≤ ·)) h

private theorem setIntegral_hypertriangleSub_of_nonneg_on (v : Finset (Fin N))
    {φ : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ} (hφ : ContinuousOn φ (boundingCube t))
    (ht : 0 ≤ coordSum t) :
    (∫ u in hypertriangleSub v t, φ (subEmbed v u t)) = orientedSimplexIntegral v φ t := by
  have hrect : hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t) = boundingCube t :=
    hyperrect_inf_sup_dualCorner_eq_boundingCube t
  have hφ_rect : ContinuousOn φ (hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t)) := by
    rwa [hrect]
  obtain ⟨φ', hφ'_cont, heq⟩ := exists_continuous_ext_hyperrect
    (a := dualCorner t ⊓ t) (b := dualCorner t ⊔ t) (fun _ ↦ inf_le_sup) hφ_rect
  have heq_cube : ∀ x ∈ boundingCube t, φ' x = φ x := fun x hx ↦ heq x (by rwa [hrect])
  have heq_int : (∫ u in hypertriangleSub v t, φ (subEmbed v u t)) =
      ∫ u in hypertriangleSub v t, φ' (subEmbed v u t) :=
    setIntegral_congr_fun (measurableSet_hypertriangleSub v t) fun u hu ↦
      (heq_cube _ (hypertriangle_subset_boundingCube t
        ((subEmbed_mem_hypertriangle_iff v u t).mpr hu))).symm
  rw [heq_int, setIntegral_hypertriangleSub_of_nonneg v hφ'_cont ht]
  exact orientedSimplexIntegral_congr_boundingCube v heq_cube

private theorem neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg_on (v : Finset (Fin N))
    {φ : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ} (hφ : ContinuousOn φ (boundingCube t))
    (ht : coordSum t < 0) :
    (-1 : ℝ) ^ v.card * (∫ u in hypertriangleSub v t, φ (subEmbed v u t)) =
      orientedSimplexIntegral v φ t := by
  have hrect : hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t) = boundingCube t :=
    hyperrect_inf_sup_dualCorner_eq_boundingCube t
  have hφ_rect : ContinuousOn φ (hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t)) := by
    rwa [hrect]
  obtain ⟨φ', hφ'_cont, heq⟩ := exists_continuous_ext_hyperrect
    (a := dualCorner t ⊓ t) (b := dualCorner t ⊔ t) (fun _ ↦ inf_le_sup) hφ_rect
  have heq_cube : ∀ x ∈ boundingCube t, φ' x = φ x := fun x hx ↦ heq x (by rwa [hrect])
  have heq_int : (∫ u in hypertriangleSub v t, φ (subEmbed v u t)) =
      ∫ u in hypertriangleSub v t, φ' (subEmbed v u t) :=
    setIntegral_congr_fun (measurableSet_hypertriangleSub v t) fun u hu ↦
      (heq_cube _ (hypertriangle_subset_boundingCube t
        ((subEmbed_mem_hypertriangle_iff v u t).mpr hu))).symm
  rw [heq_int, neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg v hφ'_cont ht]
  exact orientedSimplexIntegral_congr_boundingCube v heq_cube

/-- Local simplex-integral representation of `signAdjustedHypertriangleRSIntegral` at `t` under
regularity of `f` and `g` on `boundingCube t` alone. -/
theorem signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral_on
    {f g : (Fin N → ℝ) → ℝ} {t : Fin N → ℝ}
    (hf : HasContMixedPartialsOn Finset.univ f (boundingCube t))
    (hg : ContinuousOn g (boundingCube t)) :
    signAdjustedHypertriangleRSIntegral f g t =
      f t * g t -
        (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          orientedSimplexIntegral v (fun u ↦ mixedPartial v f u * g u) t := by
  have hcont_v : ∀ v : Finset (Fin N),
      ContinuousOn (fun u ↦ mixedPartial v f u * g u) (boundingCube t) := fun v ↦
    (hf.continuousOn_mixedPartial (Finset.subset_univ v)).mul hg
  by_cases ht : 0 ≤ coordSum t
  · rw [signAdjustedHypertriangleRSIntegral_of_nonneg f g ht,
      hypertriangleRSIntegral_of_nonneg f g ht, hypertriangleRSIntegralNonneg]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [setIntegral_hypertriangleSub_of_nonneg_on v (hcont_v v) ht]
  · have ht_neg : coordSum t < 0 := not_le.mp ht
    have hsq : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    rw [signAdjustedHypertriangleRSIntegral_of_neg f g ht_neg,
      hypertriangleRSIntegral_of_neg f g ht_neg, ← mul_assoc, hsq, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv_sq : (-1 : ℝ) ^ v.card * (-1 : ℝ) ^ v.card = 1 := by rw [← mul_pow]; norm_num
    rw [← neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg_on v (hcont_v v) ht_neg,
      ← mul_assoc, hv_sq, one_mul]

/-- Unified simplex-integral representation of `signAdjustedHypertriangleRSIntegral`: across both
`0 ≤ coordSum t` and `coordSum t < 0`, it equals a single globally defined combination of corner
evaluations and `orientedSimplexIntegral` terms. -/
theorem signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral
    {f g : (Fin N → ℝ) → ℝ} (hf : HasContMixedPartialsOn Finset.univ f Set.univ)
    (hg : Continuous g) (t : Fin N → ℝ) :
    signAdjustedHypertriangleRSIntegral f g t =
      f t * g t -
        (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          orientedSimplexIntegral v (fun u ↦ mixedPartial v f u * g u) t :=
  signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral_on
    (hf.mono_set (Set.subset_univ _)) hg.continuousOn

private theorem closedBall_eq_hyperrect {t₀ : Fin N → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall t₀ r = hyperrect (fun i ↦ t₀ i - r) (fun i ↦ t₀ i + r) := by
  ext x
  rw [Metric.mem_closedBall, dist_pi_le_iff hr, mem_hyperrect_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Local continuity of `orientedSimplexIntegral v φ` on the set of points `t` whose bounding
cube `boundingCube t` lies inside a box `hyperrect a b` where `φ` is continuous. -/
theorem continuousOn_orientedSimplexIntegral_of_boundingCube_subset (v : Finset (Fin N))
    {φ : (Fin N → ℝ) → ℝ} {a b : Fin N → ℝ} (hab : ∀ i, a i ≤ b i)
    (hφ : ContinuousOn φ (hyperrect a b)) :
    ContinuousOn (orientedSimplexIntegral v φ) {t | boundingCube t ⊆ hyperrect a b} := by
  obtain ⟨φ', hφ'_cont, heq⟩ := exists_continuous_ext_hyperrect hab hφ
  refine (continuous_orientedSimplexIntegral v hφ'_cont).continuousOn.congr fun t ht ↦ ?_
  exact orientedSimplexIntegral_congr_boundingCube v fun x hx ↦ (heq x (ht hx)).symm

/-- Local continuity of `orientedSimplexIntegral v φ` on the set of points `t` whose bounding
cube `boundingCube t` lies inside `Metric.closedBall t₀ r` where `φ` is continuous. -/
theorem continuousOn_orientedSimplexIntegral_closedBall (v : Finset (Fin N))
    {φ : (Fin N → ℝ) → ℝ} {t₀ : Fin N → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hφ : ContinuousOn φ (Metric.closedBall t₀ r)) :
    ContinuousOn (orientedSimplexIntegral v φ)
      {t | boundingCube t ⊆ Metric.closedBall t₀ r} := by
  rw [closedBall_eq_hyperrect hr] at hφ ⊢
  exact continuousOn_orientedSimplexIntegral_of_boundingCube_subset v (fun _ ↦ by linarith) hφ

/-- Local continuity of `signAdjustedHypertriangleRSIntegral f g` on the set of points `t` whose
bounding cube `boundingCube t` lies inside `Metric.closedBall t₀ r` where `f` has continuous
mixed partials and `g` is continuous. -/
theorem continuousOn_signAdjustedHypertriangleRSIntegral_closedBall
    {f g : (Fin N → ℝ) → ℝ} {t₀ : Fin N → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : HasContMixedPartialsOn Finset.univ f (Metric.closedBall t₀ r))
    (hg : ContinuousOn g (Metric.closedBall t₀ r)) :
    ContinuousOn (signAdjustedHypertriangleRSIntegral f g)
      {t | boundingCube t ⊆ Metric.closedBall t₀ r} := by
  let S : Set (Fin N → ℝ) := {t | boundingCube t ⊆ Metric.closedBall t₀ r}
  have hf_cont : ContinuousOn f (Metric.closedBall t₀ r) := hf.continuousOn
  have hcont_rhs : ContinuousOn (fun t ↦
      f t * g t -
        (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          orientedSimplexIntegral v (fun u ↦ mixedPartial v f u * g u) t) S := by
    have hS_sub : S ⊆ Metric.closedBall t₀ r := fun t ht ↦ ht (self_mem_boundingCube t)
    have h0 : ContinuousOn (fun t ↦ f t * g t) S :=
      (hf_cont.mono hS_sub).mul (hg.mono hS_sub)
    have h1 : ContinuousOn (fun t ↦
        (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t)) S := by
      refine continuousOn_const.mul (continuousOn_finset_sum_aux _ fun v _ ↦ ?_)
      have hsp : Continuous fun t : Fin N → ℝ ↦ coordSplice v (dualCorner t) t :=
        continuous_coordSplice v continuous_dualCorner continuous_id
      have hmaps : Set.MapsTo (fun t ↦ coordSplice v (dualCorner t) t) S (Metric.closedBall t₀ r) :=
        fun t ht ↦ ht (coordSplice_dualCorner_mem_boundingCube v t)
      exact (hf_cont.comp' hsp.continuousOn hmaps).mul (hg.comp' hsp.continuousOn hmaps)
    have h2 : ContinuousOn (fun t ↦
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          orientedSimplexIntegral v (fun u ↦ mixedPartial v f u * g u) t) S := by
      refine continuousOn_finset_sum_aux _ fun v _ ↦ continuousOn_const.mul ?_
      have hcont_v : ContinuousOn (fun u ↦ mixedPartial v f u * g u) (Metric.closedBall t₀ r) :=
        (hf.continuousOn_mixedPartial (Finset.subset_univ v)).mul hg
      exact continuousOn_orientedSimplexIntegral_closedBall v hr hcont_v
    exact (h0.sub h1).add h2
  refine hcont_rhs.congr fun t ht ↦ ?_
  exact signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral_on
    (hf.mono_set ht) (hg.mono ht)

/-- Global continuity of `t ↦ signAdjustedHypertriangleRSIntegral f g t` whenever `f` has
continuous mixed partials of all orders on `ℝ^N` and `g` is continuous on `ℝ^N`. -/
@[fun_prop] theorem continuous_signAdjustedHypertriangleRSIntegral {f g : (Fin N → ℝ) → ℝ}
    (hf : HasContMixedPartialsOn Finset.univ f Set.univ) (hg : Continuous g) :
    Continuous (signAdjustedHypertriangleRSIntegral f g) := by
  have heq : signAdjustedHypertriangleRSIntegral f g = fun t ↦
      f t * g t -
        (1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
          f (coordSplice v (dualCorner t) t) * g (coordSplice v (dualCorner t) t) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          orientedSimplexIntegral v (fun u ↦ mixedPartial v f u * g u) t :=
    funext (signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral hf hg)
  rw [heq]
  have hf_cont : Continuous f := by
    have h0 := continuousOn_univ.mp (hf.continuousOn_mixedPartial (Finset.empty_subset Finset.univ))
    simpa [mixedPartial_empty] using h0
  have hcont_v : ∀ v : Finset (Fin N), Continuous (fun u ↦ mixedPartial v f u * g u) := fun v ↦
    (continuousOn_univ.mp (hf.continuousOn_mixedPartial (Finset.subset_univ v))).mul hg
  refine ((hf_cont.mul hg).sub (continuous_const.mul
    (continuous_finset_sum_aux _ fun v _ ↦ ?_))).add
    (continuous_finset_sum_aux _ fun v _ ↦
      continuous_const.mul (continuous_orientedSimplexIntegral v (hcont_v v)))
  exact (hf_cont.comp (continuous_coordSplice v continuous_dualCorner continuous_id)).mul
    (hg.comp (continuous_coordSplice v continuous_dualCorner continuous_id))

private theorem boundingCube_subset_closedBall_of_dist_le {t₀ t : Fin N → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h1 : dist (dualCorner t ⊓ t) t₀ ≤ r)
    (h2 : dist (dualCorner t ⊔ t) t₀ ≤ r) :
    boundingCube t ⊆ Metric.closedBall t₀ r := by
  intro x hx
  rw [← hyperrect_inf_sup_dualCorner_eq_boundingCube, mem_hyperrect_iff] at hx
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  intro i
  have hi := hx i
  have hi1 := (dist_pi_le_iff hr).mp h1 i
  have hi2 := (dist_pi_le_iff hr).mp h2 i
  rw [Real.dist_eq, abs_le] at hi1 hi2 ⊢
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem exists_closedBall_subset_of_isOpen {t₀ : Fin N → ℝ} {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) (ht₀U : t₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall t₀ r ⊆ U := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀U
  exact ⟨R / 2, half_pos hR, (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball⟩

private theorem eventually_boundingCube_subset_closedBall {t₀ : Fin N → ℝ}
    (ht₀ : coordSum t₀ = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in nhds t₀,
      dist (dualCorner t ⊓ t) t₀ ≤ r ∧ dist (dualCorner t ⊔ t) t₀ ≤ r ∧
        boundingCube t ⊆ Metric.closedBall t₀ r := by
  have ht_inf : Tendsto (fun t ↦ dualCorner t ⊓ t) (nhds t₀) (nhds t₀) := by
    have h := (continuous_dualCorner.inf continuous_id).tendsto t₀
    simpa [dualCorner_eq_self_of_coordSum_eq_zero ht₀] using h
  have ht_sup : Tendsto (fun t ↦ dualCorner t ⊔ t) (nhds t₀) (nhds t₀) := by
    have h := (continuous_dualCorner.sup continuous_id).tendsto t₀
    simpa [dualCorner_eq_self_of_coordSum_eq_zero ht₀] using h
  exact ((Metric.tendsto_nhds.mp ht_inf r hr).and
    (Metric.tendsto_nhds.mp ht_sup r hr)).mono fun _ ⟨h1, h2⟩ ↦
      ⟨h1.le, h2.le, boundingCube_subset_closedBall_of_dist_le hr.le h1.le h2.le⟩

/-- Continuity of `hypertriangleRSIntegral f g` on the diagonal hyperplane `coordSum t₀ = 0`:
if `f` has continuous mixed partials and `g` is continuous on an open neighborhood `U` of `t₀`,
and `[NeZero N]`, then `hypertriangleRSIntegral f g t → 0` as `t → t₀`. -/
theorem tendsto_hypertriangleRSIntegral_of_coordSum_zero [NeZero N] {f g : (Fin N → ℝ) → ℝ}
    {U : Set (Fin N → ℝ)} {t₀ : Fin N → ℝ} (hU : IsOpen U) (ht₀U : t₀ ∈ U)
    (hf : HasContMixedPartialsOn Finset.univ f U) (hg : ContinuousOn g U)
    (ht₀ : coordSum t₀ = 0) :
    Tendsto (hypertriangleRSIntegral f g) (nhds t₀) (nhds 0) := by
  obtain ⟨r, hr, hball⟩ := exists_closedBall_subset_of_isOpen hU ht₀U
  have hcont : ContinuousOn (signAdjustedHypertriangleRSIntegral f g)
      {t | boundingCube t ⊆ Metric.closedBall t₀ r} :=
    continuousOn_signAdjustedHypertriangleRSIntegral_closedBall hr.le
      (hf.mono_set hball) (hg.mono hball)
  have hnhds : {t | boundingCube t ⊆ Metric.closedBall t₀ r} ∈ nhds t₀ :=
    (eventually_boundingCube_subset_closedBall ht₀ hr).mono fun _ h ↦ h.2.2
  have htend : Tendsto (signAdjustedHypertriangleRSIntegral f g) (nhds t₀) (nhds 0) := by
    simpa [signAdjustedHypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero f g ht₀] using
      (hcont.continuousAt hnhds).tendsto
  rw [Metric.tendsto_nhds] at htend ⊢
  intro ε hε
  filter_upwards [htend ε hε] with t ht
  simpa [Real.dist_eq, abs_signAdjustedHypertriangleRSIntegral] using ht

private theorem abs_subBoxSetIntegral_boundingCube_le {v w : Finset (Fin N)}
    {φ : (Fin N → ℝ) → ℝ} {t₀ t : Fin N → ℝ} {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ x ∈ Metric.closedBall t₀ r, |φ x| ≤ M)
    (h1 : dist (dualCorner t ⊓ t) t₀ ≤ r) (h2 : dist (dualCorner t ⊔ t) t₀ ≤ r) :
    |subBoxSetIntegral v φ (dualCorner t ⊓ t) (dualCorner t ⊔ t)
        (coordSplice vᶜ (coordSplice w (dualCorner t ⊓ t) (dualCorner t ⊔ t))
          (dualCorner t ⊔ t))| ≤ M * |coordSum t| ^ v.card := by
  have hsp_mem : coordSplice w (dualCorner t ⊓ t) (dualCorner t ⊔ t) ∈
      hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t) :=
    coordSplice_mem_hyperrect w (left_mem_hyperrect fun _ ↦ inf_le_sup)
      (right_mem_hyperrect fun _ ↦ inf_le_sup)
  rw [subBoxSetIntegral_def]
  have hbox_eq : subBoxIcc v (dualCorner t ⊓ t) (dualCorner t ⊔ t) =
      Set.Icc (subProj v (dualCorner t ⊓ t)) (subProj v (dualCorner t ⊔ t)) := by
    ext u; simp [subBoxIcc_def, Pi.le_def]
  rw [hbox_eq]
  have hvol_eq : (MeasureTheory.volume
        (Set.Icc (subProj v (dualCorner t ⊓ t)) (subProj v (dualCorner t ⊔ t)))).toReal =
      |coordSum t| ^ v.card := by
    rw [Real.volume_Icc_pi, ENNReal.toReal_prod]
    have hfac : ∀ m ∈ (Finset.univ : Finset ↥v),
        (ENNReal.ofReal (subProj v (dualCorner t ⊔ t) m -
          subProj v (dualCorner t ⊓ t) m)).toReal = |coordSum t| := fun m _ ↦ by
      have hle : (dualCorner t ⊓ t) m.1 ≤ (dualCorner t ⊔ t) m.1 := inf_le_sup
      rw [subProj_apply, subProj_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
      have hd : dualCorner t m.1 = t m.1 - coordSum t :=
        dualCorner_apply_eq_sub_coordSum t m.1
      rw [Pi.sup_apply, Pi.inf_apply, hd]
      rcases le_total 0 (coordSum t) with hc | hc
      · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg hc]; ring
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos hc]; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hbound_u : ∀ u ∈ Set.Icc (subProj v (dualCorner t ⊓ t)) (subProj v (dualCorner t ⊔ t)),
      ‖φ (subBoxSplice v
          (coordSplice vᶜ (coordSplice w (dualCorner t ⊓ t) (dualCorner t ⊔ t))
            (dualCorner t ⊔ t)) u)‖ ≤ M := by
    intro u hu
    have hmem_rect : subBoxSplice v
        (coordSplice vᶜ (coordSplice w (dualCorner t ⊓ t) (dualCorner t ⊔ t))
          (dualCorner t ⊔ t)) u ∈ hyperrect (dualCorner t ⊓ t) (dualCorner t ⊔ t) := by
      refine subBoxSplice_mem_hyperrect (coordSplice_mem_hyperrect vᶜ hsp_mem
        (right_mem_hyperrect fun _ ↦ inf_le_sup)) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ?_
      rwa [hbox_eq]
    have hmem_ball : subBoxSplice v
        (coordSplice vᶜ (coordSplice w (dualCorner t ⊓ t) (dualCorner t ⊔ t))
          (dualCorner t ⊔ t)) u ∈ Metric.closedBall t₀ r :=
      boundingCube_subset_closedBall_of_dist_le hr h1 h2
        (hyperrect_inf_sup_dualCorner_eq_boundingCube t ▸ hmem_rect)
    simpa [Real.norm_eq_abs] using hM _ hmem_ball
  have hfin : MeasureTheory.volume
      (Set.Icc (subProj v (dualCorner t ⊓ t)) (subProj v (dualCorner t ⊔ t))) < ⊤ :=
    (isCompact_Icc (a := subProj v (dualCorner t ⊓ t))
      (b := subProj v (dualCorner t ⊔ t))).measure_lt_top
  have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin hbound_u
  simpa [Real.norm_eq_abs, MeasureTheory.measureReal_def, hvol_eq, mul_comm M] using hnorm

/-- Continuity of the bounding hypercube integral on `coordSum t₀ = 0`: if `f` has continuous
mixed partials and `g` is continuous on an open neighborhood `U` of `t₀`, then
`rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t) → 0` as `t → t₀`. -/
theorem tendsto_rsIntegral_boundingCube_of_coordSum_zero [NeZero N] {f g : (Fin N → ℝ) → ℝ}
    {U : Set (Fin N → ℝ)} {t₀ : Fin N → ℝ} (hU : IsOpen U) (ht₀U : t₀ ∈ U)
    (hf : HasContMixedPartialsOn Finset.univ f U) (hg : ContinuousOn g U)
    (ht₀ : coordSum t₀ = 0) :
    Tendsto (fun t ↦ rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t)) (nhds t₀) (nhds 0) := by
  obtain ⟨r, hr, hball⟩ := exists_closedBall_subset_of_isOpen hU ht₀U
  have hnear := eventually_boundingCube_subset_closedBall ht₀ hr
  have hf_at : ContinuousAt f t₀ := hf.continuousOn.continuousAt (hU.mem_nhds ht₀U)
  have hg_at : ContinuousAt g t₀ := hg.continuousAt (hU.mem_nhds ht₀U)
  have hIBP_ev :
      (fun t ↦ rectIncrement (fun r ↦ f r * g r) (dualCorner t ⊓ t) (dualCorner t ⊔ t) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          subRectIncrement vᶜ
            (fun r ↦ subBoxSetIntegral v (fun x ↦ g x * mixedPartial v f x)
              (dualCorner t ⊓ t) (dualCorner t ⊔ t) r)
            (dualCorner t ⊓ t) (dualCorner t ⊔ t) (dualCorner t ⊔ t)) =ᶠ[nhds t₀]
        fun t ↦ rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t) := by
    filter_upwards [hnear] with t ⟨_, _, hcube⟩
    have hinf_le : ∀ i : Fin N, (dualCorner t ⊓ t) i ≤ (dualCorner t ⊔ t) i := fun _ ↦ inf_le_sup
    have hinf_idem : (dualCorner t ⊓ t) ⊓ (dualCorner t ⊔ t) = dualCorner t ⊓ t := by ext i; simp
    have hsup_idem : (dualCorner t ⊓ t) ⊔ (dualCorner t ⊔ t) = dualCorner t ⊔ t := by ext i; simp
    have hrect_sub :
        hyperrect ((dualCorner t ⊓ t) ⊓ (dualCorner t ⊔ t))
          ((dualCorner t ⊓ t) ⊔ (dualCorner t ⊔ t)) ⊆ U := by
      rw [hinf_idem, hsup_idem, hyperrect_inf_sup_dualCorner_eq_boundingCube]
      exact hcube.trans hball
    have hIBP := hasOrientedSubRSIntegral_of_cont_smooth (u := Finset.univ)
      (f := g) (g := f) (s := dualCorner t ⊓ t) (t := dualCorner t ⊔ t)
      (z := dualCorner t ⊔ t) (hg.mono hrect_sub) (hf.mono_set hrect_sub)
      (right_mem_hyperrect_inf_sup (dualCorner t ⊓ t) (dualCorner t ⊔ t))
    symm
    rw [rsIntegral_def, hIBP.subRSIntegral_eq,
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin N)).powerset _
        (Finset.empty_mem_powerset _)]
    congr 1
    · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty,
        orientedSubBoxIntegral_empty, mixedPartial_empty, subRectIncrement_univ]
      simp_rw [mul_comm (g _) (f _)]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1
      have hcomp : Finset.univ \ v = vᶜ := rfl
      rw [hcomp]
      refine subRectIncrement_congr (fun r ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      rw [orientedSubBoxIntegral_def, orientationSign_of_le (fun i _ ↦ hinf_le i), one_mul,
        hinf_idem, hsup_idem]
  have hterm0 : Tendsto (fun t ↦
      rectIncrement (fun r ↦ f r * g r) (dualCorner t ⊓ t) (dualCorner t ⊔ t))
      (nhds t₀) (nhds 0) := by
    simp_rw [rectIncrement_def]
    have h0_sum : (∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * (f t₀ * g t₀)) = 0 := by
      have h0 := rectIncrement_eq_zero_of_eq (fun r ↦ f r * g r) (s := t₀) (t := t₀) ⟨0, rfl⟩
      simp only [rectIncrement_def, coordSplice_self] at h0
      exact h0
    rw [← h0_sum]
    refine tendsto_finset_sum_aux Finset.univ fun v _ ↦ ?_
    have hsp : Tendsto (fun t ↦ coordSplice v (dualCorner t ⊓ t) (dualCorner t ⊔ t))
        (nhds t₀) (nhds t₀) := by
      have hc := (continuous_coordSplice v (continuous_dualCorner.inf continuous_id)
        (continuous_dualCorner.sup continuous_id)).tendsto t₀
      dsimp only [id] at hc
      rw [dualCorner_eq_self_of_coordSum_eq_zero ht₀, inf_idem, sup_idem, coordSplice_self] at hc
      exact hc
    exact tendsto_const_nhds.mul ((hf_at.mul hg_at).tendsto.comp hsp)
  have hterm_sum : Tendsto (fun t ↦
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
        subRectIncrement vᶜ
          (fun r ↦ subBoxSetIntegral v (fun x ↦ g x * mixedPartial v f x)
            (dualCorner t ⊓ t) (dualCorner t ⊔ t) r)
          (dualCorner t ⊓ t) (dualCorner t ⊔ t) (dualCorner t ⊔ t))
      (nhds t₀) (nhds 0) := by
    refine tendsto_finset_sum_zero _ fun v hv ↦ ?_
    have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
    rw [← mul_zero ((-1 : ℝ) ^ v.card)]
    refine Tendsto.const_mul _ ?_
    simp_rw [subRectIncrement_def]
    refine tendsto_finset_sum_zero _ fun w _ ↦ ?_
    rw [← mul_zero ((-1 : ℝ) ^ w.card)]
    refine Tendsto.const_mul _ ?_
    have hcont_v : ContinuousOn (fun x ↦ g x * mixedPartial v f x) (Metric.closedBall t₀ r) :=
      (hg.mono hball).mul ((hf.continuousOn_mixedPartial (Finset.subset_univ v)).mono hball)
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall t₀ r).exists_isMaxOn
      ⟨t₀, Metric.mem_closedBall_self hr.le⟩ (continuous_abs.comp_continuousOn' hcont_v)
    let M : ℝ := |g x₀ * mixedPartial v f x₀|
    have hM : ∀ x ∈ Metric.closedBall t₀ r, |g x * mixedPartial v f x| ≤ M := fun x hx ↦ hx₀ hx
    have hpow_zero : Tendsto (fun t : Fin N → ℝ ↦ M * |coordSum t| ^ v.card) (nhds t₀)
        (nhds 0) := by
      have hc : Tendsto (fun t : Fin N → ℝ ↦ M * |coordSum t| ^ v.card) (nhds t₀)
          (nhds (M * |coordSum t₀| ^ v.card)) :=
        (continuous_const.mul ((continuous_abs.comp continuous_coordSum).pow v.card)).tendsto t₀
      simpa [ht₀, hv_ne.card_pos.ne'] using hc
    have hpow_neg : Tendsto (fun t : Fin N → ℝ ↦ -(M * |coordSum t| ^ v.card)) (nhds t₀)
        (nhds 0) := by simpa using hpow_zero.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow_neg hpow_zero ?_ ?_
    · filter_upwards [hnear] with t ⟨h1, h2, _⟩
      exact (abs_le.mp (abs_subBoxSetIntegral_boundingCube_le hr.le hM h1 h2)).1
    · filter_upwards [hnear] with t ⟨h1, h2, _⟩
      exact (abs_le.mp (abs_subBoxSetIntegral_boundingCube_le hr.le hM h1 h2)).2
  simpa using (hterm0.add hterm_sum).congr' hIBP_ev

/-- Continuity of `complHypertriangleRSIntegral f g` on the diagonal hyperplane `coordSum t₀ = 0`:
if `f` has continuous mixed partials and `g` is continuous on an open neighborhood `U` of `t₀`,
then `complHypertriangleRSIntegral f g t → 0` as `t → t₀`. -/
theorem tendsto_complHypertriangleRSIntegral_of_coordSum_zero [NeZero N] {f g : (Fin N → ℝ) → ℝ}
    {U : Set (Fin N → ℝ)} {t₀ : Fin N → ℝ} (hU : IsOpen U) (ht₀U : t₀ ∈ U)
    (hf : HasContMixedPartialsOn Finset.univ f U) (hg : ContinuousOn g U)
    (ht₀ : coordSum t₀ = 0) :
    Tendsto (complHypertriangleRSIntegral f g) (nhds t₀) (nhds 0) := by
  obtain ⟨r, hr, hball⟩ := exists_closedBall_subset_of_isOpen hU ht₀U
  have hev : (fun t ↦ rsIntegral f g (dualCorner t ⊓ t) (dualCorner t ⊔ t) -
        hypertriangleRSIntegral f g t) =ᶠ[nhds t₀] complHypertriangleRSIntegral f g := by
    filter_upwards [eventually_boundingCube_subset_closedBall ht₀ hr] with t ⟨_, _, hcube⟩
    have hcubeU : boundingCube t ⊆ U := hcube.trans hball
    linarith [rsIntegral_boundingCube_eq_add (f := f) (g := g) (t := t)
      (hf.mono_set hcubeU) (hg.mono hcubeU)]
  simpa using ((tendsto_rsIntegral_boundingCube_of_coordSum_zero hU ht₀U hf hg ht₀).sub
    (tendsto_hypertriangleRSIntegral_of_coordSum_zero hU ht₀U hf hg ht₀)).congr' hev

end HypertriangleIntegral

end Papers.arxiv_2511_11110

end
