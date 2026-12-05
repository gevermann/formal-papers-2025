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

public import Papers.arxiv_2511_11110.MThetaInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hypertriangle Transformation `𝓜_Θ` and Bijection Theorems

This module proves Lemma 4.2, Theorem 4.3, and
Corollary 4.4 of `versio6.tex` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.mTheta_rsIntegral_det` and
  `Papers.arxiv_2511_11110.mTheta_ae_rsIntegral_eq`: deterministic and pathwise Riemann-Stieltjes
  differential identity `d(𝓜_Θ Y)(t) = exp(-Θ · t) dY(e^t)` (`Lemma 4.2`).
* `Papers.arxiv_2511_11110.mTheta_hasAEContinuousPaths`,
  `Papers.arxiv_2511_11110.mTheta_hasStationaryIncrements`,
  `Papers.arxiv_2511_11110.mTheta_isImproperExpRSIntegral`,
  `Papers.arxiv_2511_11110.mTheta_hasContImproperExpRSIntegral`, and
  `Papers.arxiv_2511_11110.mTheta_memGThetaZero`: `𝓜_Θ Y ∈ 𝓖_{Θ,0}` (`Lemma 4.2`).
* `Papers.arxiv_2511_11110.mThetaInv_mTheta_indist`,
  `Papers.arxiv_2511_11110.mTheta_mThetaInv_equiv`,
  `Papers.arxiv_2511_11110.mTheta_mThetaInv_equiv_dimOne`,
  `Papers.arxiv_2511_11110.SelfSimilarQuotient`,
  `Papers.arxiv_2511_11110.GThetaZeroQuotient`,
  `Papers.arxiv_2511_11110.ContGThetaZeroQuotient`,
  `Papers.arxiv_2511_11110.mThetaQuotientEquiv`, and
  `Papers.arxiv_2511_11110.mThetaQuotientEquiv_dimOne`: mutual inverse laws and quotient
  bijections between `Θ`-self-similar fields and `𝓖_{Θ,0}` (`Theorem 4.3`).
* `Papers.arxiv_2511_11110.mTheta_lampertiTransform_memGThetaZero`,
  `Papers.arxiv_2511_11110.lampertiInv_mThetaInv_isStationaryField`,
  `Papers.arxiv_2511_11110.lampertiInv_mThetaInv_isStationary`,
  `Papers.arxiv_2511_11110.lampertiInv_mThetaInv_isStationary_dimOne`,
  `Papers.arxiv_2511_11110.StationaryQuotient`,
  `Papers.arxiv_2511_11110.stationaryToGThetaZeroEquiv`, and
  `Papers.arxiv_2511_11110.stationaryToGThetaZeroEquiv_dimOne`: composite Lamperti bijections
  between continuous stationary fields and `𝓖_{Θ,0}` (`Corollary 4.4`).

## Source correspondence

* Lemma 4.2 (`\label{lemma:G}`, lines 1114–1248): `mTheta_rsIntegral_det`,
  `mTheta_ae_rsIntegral_eq`, `mTheta_isImproperExpRSIntegral`,
  `mTheta_hasContImproperExpRSIntegral`, `mTheta_memGThetaZero`.
* Theorem 4.3 (`\label{theorem:bijection}`, lines 1251–1280): `mThetaInv_mTheta_indist`,
  `mTheta_mThetaInv_equiv`, `mTheta_mThetaInv_equiv_dimOne`, `mThetaQuotientEquiv`,
  `mThetaQuotientEquiv_dimOne`.
* Corollary 4.4 (`\label{cor:bijection}`, lines 1286–1289):
  `mTheta_lampertiTransform_memGThetaZero`, `lampertiInv_mThetaInv_isStationaryField`,
  `lampertiInv_mThetaInv_isStationary`, `lampertiInv_mThetaInv_isStationary_dimOne`,
  `stationaryToGThetaZeroEquiv`, `stationaryToGThetaZeroEquiv_dimOne`.

## Formalization notes

* **Path continuity of the improper exponential integral (`Theorem 4.3`, `Corollary 4.4`,
  `versio6.tex:1251–1289`)**: `Definition 2.26` (`IsImproperExpRSIntegral`) defines `𝓜_Θ⁻¹ G` as
  a limit in `P`-measure, which suffices unconditionally for `mThetaInv_isSelfSimilar` and
  `lampertiInv_mThetaInv_isStationaryField`. Applying `mTheta` pathwise to `mThetaInv Θ G P` in
  `mTheta_mThetaInv_equiv`, `mThetaQuotientEquiv`, `lampertiInv_mThetaInv_isStationary`, and
  `stationaryToGThetaZeroEquiv` requires an a.e. path-continuous improper integral witness
  `HasContImproperExpRSIntegral Θ G P` (represented on the quotient side by
  `ContGThetaZeroQuotient Θ P`). In dimension `N = 1`,
  `MemGTheta.hasContImproperExpRSIntegral_dimOne` constructs a continuous modification
  unconditionally, recovering `mTheta_mThetaInv_equiv_dimOne`, `mThetaQuotientEquiv_dimOne`,
  `lampertiInv_mThetaInv_isStationary_dimOne`, and `stationaryToGThetaZeroEquiv_dimOne` on the
  full raw quotient `GThetaZeroQuotient`; see `Papers/arxiv_2511_11110/README.md`
  (`## Formalization Notes`).
* **Lower-order mixed partial regularity (`Lemma 4.2`, `versio6.tex:1124`)**: The source assumes
  only continuity of `g_t` for `∫ g(r) d(𝓜_Θ Y)(r) = ∫ g(r) exp(-Θ · r) dY(e^r)`
  (`mTheta_rsIntegral_det`, `mTheta_ae_rsIntegral_eq`). Lean strengthens this to
  `HasContMixedPartialsOn Finset.univ g`; see
  `not_exists_hasOrientedRSIntegral_mTheta_det_oscillatory` in `MixedRegularityErrata.lean` and
  `Papers/arxiv_2511_11110/README.md` (`## Formalization Notes`). The statements below also adopt
  the standing positive-dimension convention `N ≥ 1` (`[NeZero N]`) so that `coordSum t = 0`
  defines a proper codimension-1 subspace on which `(𝓜_Θ Y)(t)` vanishes.
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2511_11110

section BijectionMTheta

variable {N : ℕ} {Ω : Type*}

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

/-! ### Deterministic differential formula `d(𝓜_Θ Y)(t) = e^{-Θ · t} dY(e^t)` -/

private theorem orientedSimplexIntegral_const_mul_aux (v : Finset (Fin N)) (c : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (x : Fin N → ℝ) :
    orientedSimplexIntegral v (fun u ↦ c * f u) x = c * orientedSimplexIntegral v f x := by
  suffices ∀ (k : ℕ) (w : Finset (Fin N)), w.card = k → ∀ y : Fin N → ℝ,
      orientedSimplexIntegral w (fun u ↦ c * f u) y = c * orientedSimplexIntegral w f y from
    this v.card v rfl x
  intro k
  induction k with
  | zero =>
      intro w hw y
      rw [Finset.card_eq_zero.mp hw]
      simp [orientedSimplexIntegral_empty]
  | succ k ih =>
      intro w hw y
      obtain ⟨i, hiw⟩ := Finset.card_pos.mp (by omega : 0 < w.card)
      have hcard : (w.erase i).card = k := by rw [Finset.card_erase_of_mem hiw, hw]; rfl
      rw [orientedSimplexIntegral_eq_intervalIntegral_erase hiw
          (show Continuous fun u ↦ c * f u from continuous_const.mul hf) y,
        orientedSimplexIntegral_eq_intervalIntegral_erase hiw hf y,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ ih (w.erase i) hcard _

private theorem hasContMixedPartialsOn_exp_neg_linear (Θ : Fin N → ℝ) (A : Set (Fin N → ℝ)) :
    HasContMixedPartialsOn Finset.univ (fun u ↦ Real.exp (-∑ i, Θ i * u i)) A := by
  have heq : (fun u : Fin N → ℝ ↦ Real.exp (-∑ i, Θ i * u i)) =
      fun u ↦ Real.exp (∑ i, (-Θ) i * u i) := by ext u; simp [Finset.sum_neg_distrib]
  rw [heq]
  exact hasContMixedPartialsOn_exp_linear Finset.univ (-Θ) A

/-- Deterministic differential formula: for `[NeZero N]`, continuous `fY`, and smooth `g` on
`hyperrect (s ⊓ t) (s ⊔ t)`, integrating `g` against
`signAdjustedHypertriangleRSIntegral (fun u ↦ exp (-∑ i, Θ i * u i)) fY` over `[s, t]` yields
`rsIntegral (fun r ↦ g r * exp (-∑ i, Θ i * r i)) fY s t`. -/
theorem mTheta_rsIntegral_det [NeZero N] (Θ : Fin N → ℝ)
    {fY g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hfY : Continuous fY)
    (hg : HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t))) :
    rsIntegral g
      (signAdjustedHypertriangleRSIntegral (fun u ↦ Real.exp (-∑ i, Θ i * u i)) fY) s t =
      rsIntegral (fun r ↦ g r * Real.exp (-∑ i, Θ i * r i)) fY s t := by
  let fNeg : (Fin N → ℝ) → ℝ := fun u ↦ Real.exp (-∑ i, Θ i * u i)
  have hfNeg_eq : fNeg = fun u ↦ Real.exp (∑ i, (-Θ) i * u i) := by
    ext u; simp [fNeg, Finset.sum_neg_distrib]
  have hfNeg_smooth : HasContMixedPartialsOn Finset.univ fNeg Set.univ :=
    hasContMixedPartialsOn_exp_neg_linear Θ Set.univ
  have hfNeg_cont : Continuous fNeg := by fun_prop
  have hmp_fNeg : ∀ (v : Finset (Fin N)) (u : Fin N → ℝ),
      (-1 : ℝ) ^ v.card * mixedPartial v fNeg u = (∏ j ∈ v, Θ j) * fNeg u := fun v u ↦ by
    have hprod_neg : (∏ j ∈ v, (-Θ) j) = (-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j := by
      have h1 : ∀ j ∈ v, (-Θ) j = (-1 : ℝ) * Θ j := fun j _ ↦ by simp
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
    have hsq : (-1 : ℝ) ^ v.card * (-1 : ℝ) ^ v.card = 1 := by rw [← mul_pow]; norm_num
    rw [hfNeg_eq, mixedPartial_exp_linear v (-Θ) u, hprod_neg]
    calc
      (-1 : ℝ) ^ v.card * (((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) *
          Real.exp (∑ i, (-Θ) i * u i)) =
        ((-1 : ℝ) ^ v.card * (-1 : ℝ) ^ v.card) * (∏ j ∈ v, Θ j) *
          Real.exp (∑ i, (-Θ) i * u i) := by ring
      _ = (∏ j ∈ v, Θ j) * Real.exp (∑ i, (-Θ) i * u i) := by rw [hsq, one_mul]
  let hProd : (Fin N → ℝ) → ℝ := fun u ↦ fNeg u * fY u
  have hhProd_cont : Continuous hProd := hfNeg_cont.mul hfY
  let Gdet : (Fin N → ℝ) → ℝ := signAdjustedHypertriangleRSIntegral fNeg fY
  have hGdet_eq : ∀ x : Fin N → ℝ,
      Gdet x = hProd x -
        (1 / (N : ℝ)) * (∑ v ∈ Finset.univ with v.card = 1,
          hProd (coordSplice v (dualCorner x) x)) +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (∏ j ∈ v, Θ j) * orientedSimplexIntegral v hProd x := fun x ↦ by
    dsimp only [Gdet, hProd]
    rw [signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral hfNeg_smooth hfY x]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfun : (fun u ↦ mixedPartial v fNeg u * fY u) =
        fun u ↦ ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) * hProd u := by
      ext u
      have h := hmp_fNeg v u
      have hsq : (-1 : ℝ) ^ v.card * (-1 : ℝ) ^ v.card = 1 := by rw [← mul_pow]; norm_num
      dsimp only [hProd]
      calc
        mixedPartial v fNeg u * fY u =
            ((-1 : ℝ) ^ v.card * (-1 : ℝ) ^ v.card) * mixedPartial v fNeg u * fY u := by
          rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ v.card * ((-1 : ℝ) ^ v.card * mixedPartial v fNeg u) * fY u := by ring
        _ = ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) * (fNeg u * fY u) := by rw [h]; ring
    have hsq : (-1 : ℝ) ^ v.card * (-1 : ℝ) ^ v.card = 1 := by rw [← mul_pow]; norm_num
    rw [hfun, orientedSimplexIntegral_const_mul_aux v _ hhProd_cont, ← mul_assoc, ← mul_assoc,
      hsq, one_mul]
  have hI_prod : HasOrientedRSIntegral g hProd s t (rsIntegral g hProd s t) :=
    hasOrientedRSIntegral_rsIntegral ⟨_, hasOrientedRSIntegral_def g hProd s t _ ▸
      hasOrientedSubRSIntegral_of_cont_smooth hhProd_cont.continuousOn hg
        (right_mem_hyperrect_inf_sup s t)⟩
  have hI_card1 : HasOrientedRSIntegral g
      (fun x ↦ -((1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
        hProd (coordSplice v (dualCorner x) x))) s t 0 := by
    have hsingle : ∀ v ∈ (Finset.univ.filter fun v : Finset (Fin N) ↦ v.card = 1),
        HasOrientedRSIntegral g (fun x ↦ hProd (coordSplice v (dualCorner x) x)) s t 0 := by
      intro v hv
      have hv1 : v.card = 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hv1
      refine hasOrientedRSIntegral_zero_of_indep j g (fun x c ↦ ?_) s t
      congr 1; ext k
      by_cases hkj : k = j
      · subst hkj
        simp only [Finset.mem_singleton, coordSplice_of_mem, dualCorner_update_self]
      · simp [hkj, Function.update]
    have hsum1 : ∀ A : Finset (Finset (Fin N)),
        (∀ v ∈ A,
          HasOrientedRSIntegral g (fun x ↦ hProd (coordSplice v (dualCorner x) x)) s t 0) →
        HasOrientedRSIntegral g
          (fun x ↦ ∑ v ∈ A, hProd (coordSplice v (dualCorner x) x)) s t 0 := by
      intro A hA
      classical
      induction A using Finset.induction_on with
      | empty =>
          simpa using hasOrientedRSIntegral_zero_of_indep ⟨0, NeZero.pos N⟩ g (fun _ _ ↦ rfl) s t
      | insert v A hv ih =>
          have hfn : (fun x ↦ ∑ w ∈ insert v A, hProd (coordSplice w (dualCorner x) x)) =
              fun x ↦ hProd (coordSplice v (dualCorner x) x) +
                ∑ w ∈ A, hProd (coordSplice w (dualCorner x) x) :=
            funext fun _ ↦ Finset.sum_insert hv
          rw [hfn]
          simpa using (hA v (Finset.mem_insert_self v A)).add_right
            (ih fun w hw ↦ hA w (Finset.mem_insert_of_mem hw))
    have hz := (hsum1 _ hsingle).const_mul_right (-(1 / (N : ℝ)))
    simpa [neg_mul] using hz
  have hI_simplex_v : ∀ v : Finset (Fin N),
      HasOrientedRSIntegral g
        (fun x ↦ (∏ j ∈ v, Θ j) * orientedSimplexIntegral v hProd x) s t
        ((∏ j ∈ v, Θ j) * mixedRSIntegral v g hProd s t) := fun v ↦ by
    have hsmooth_v : HasContMixedPartialsOn v (orientedSimplexIntegral v hProd)
        (hyperrect (s ⊓ t) (s ⊔ t)) :=
      (hasContMixedPartialsOn_orientedSimplexIntegral v hhProd_cont).mono_set (Set.subset_univ _)
    have hrad := rsIntegral_eq_mixedRSIntegral_mixedPartial v hsmooth_v hg
    have hI0 := hasOrientedRSIntegral_rsIntegral hrad.1
    rw [hrad.2.2, mixedPartial_orientedSimplexIntegral_self v hhProd_cont] at hI0
    exact hI0.const_mul_right (∏ j ∈ v, Θ j)
  have hI_simplex_sum : HasOrientedRSIntegral g
      (fun x ↦ ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (∏ j ∈ v, Θ j) * orientedSimplexIntegral v hProd x) s t
      (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (∏ j ∈ v, Θ j) * mixedRSIntegral v g hProd s t) := by
    classical
    suffices ∀ A : Finset (Finset (Fin N)),
        HasOrientedRSIntegral g
          (fun x ↦ ∑ v ∈ A, (∏ j ∈ v, Θ j) * orientedSimplexIntegral v hProd x) s t
          (∑ v ∈ A, (∏ j ∈ v, Θ j) * mixedRSIntegral v g hProd s t) from
      this ((Finset.univ : Finset (Fin N)).powerset.erase ∅)
    intro A
    induction A using Finset.induction_on with
    | empty =>
        simpa using hasOrientedRSIntegral_zero_of_indep ⟨0, NeZero.pos N⟩ g (fun _ _ ↦ rfl) s t
    | insert v A hv ih =>
        have hfn : (fun x ↦ ∑ w ∈ insert v A,
              (∏ j ∈ w, Θ j) * orientedSimplexIntegral w hProd x) =
            fun x ↦ (∏ j ∈ v, Θ j) * orientedSimplexIntegral v hProd x +
              ∑ w ∈ A, (∏ j ∈ w, Θ j) * orientedSimplexIntegral w hProd x :=
          funext fun _ ↦ Finset.sum_insert hv
        rw [hfn, Finset.sum_insert hv]
        exact (hI_simplex_v v).add_right ih
  have hGdet_sum : Gdet = fun x ↦
      (hProd x + -((1 / (N : ℝ)) * ∑ v ∈ Finset.univ with v.card = 1,
        hProd (coordSplice v (dualCorner x) x))) +
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (∏ j ∈ v, Θ j) * orientedSimplexIntegral v hProd x := by
    ext x; rw [hGdet_eq x]; ring
  have hI_total : HasOrientedRSIntegral g Gdet s t
      (rsIntegral g hProd s t +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (∏ j ∈ v, Θ j) * mixedRSIntegral v g hProd s t) := by
    rw [hGdet_sum]
    simpa using (hI_prod.add_right hI_card1).add_right hI_simplex_sum
  have hLHS : rsIntegral g Gdet s t =
      ∑ v : Finset (Fin N), (∏ j ∈ v, Θ j) * mixedRSIntegral v g hProd s t := by
    rw [hI_total.rsIntegral_eq, Finset.powerset_univ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin N)))]
    simp [mixedRSIntegral_empty]
  let fPos : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, Θ i * r i)
  have hfPos_smooth : HasContMixedPartialsOn Finset.univ fPos (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hasContMixedPartialsOn_exp_linear Finset.univ Θ (hyperrect (s ⊓ t) (s ⊔ t))
  have hgNeg_smooth : HasContMixedPartialsOn Finset.univ (fun r ↦ g r * fNeg r)
      (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hg.mul (hfNeg_smooth.mono_set (Set.subset_univ _))
  have hprod := (rsIntegral_mul_eq_sum_mixedRSIntegral hfPos_smooth hhProd_cont.continuousOn
    hgNeg_smooth).2.2
  have hcancel : (fun r ↦ fPos r * hProd r) = fY := by
    ext r
    have hexp1 : fPos r * fNeg r = 1 := by
      dsimp only [fPos, fNeg]; rw [← Real.exp_add]; simp
    calc
      fPos r * (fNeg r * fY r) = (fPos r * fNeg r) * fY r := by ring
      _ = fY r := by rw [hexp1, one_mul]
  rw [hcancel] at hprod
  rw [hLHS, hprod]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfun_v : (fun r ↦ (g r * fNeg r) * mixedPartial v fPos r) =
      fun r ↦ (∏ j ∈ v, Θ j) * g r := by
    ext r
    have hexp1 : fNeg r * fPos r = 1 := by
      dsimp only [fPos, fNeg]; rw [← Real.exp_add]; simp
    rw [mixedPartial_exp_linear v Θ r]
    calc
      (g r * fNeg r) * ((∏ j ∈ v, Θ j) * fPos r) =
          (∏ j ∈ v, Θ j) * g r * (fNeg r * fPos r) := by ring
      _ = (∏ j ∈ v, Θ j) * g r := by rw [hexp1, mul_one]
  rw [hfun_v, mixedRSIntegral_def, mixedRSIntegral_def]
  have hin_mul : ∀ z ∈ hyperrect (s ⊓ t) (s ⊔ t),
      subRSIntegral vᶜ (fun r ↦ (∏ j ∈ v, Θ j) * g r) hProd s t z =
        (∏ j ∈ v, Θ j) * subRSIntegral vᶜ g hProd s t z := fun z hz ↦ by
    have hI := hasOrientedSubRSIntegral_of_cont_smooth (u := vᶜ) (f := hProd)
      hhProd_cont.continuousOn (hg.mono_finset (Finset.subset_univ _)) hz
    rw [(hI.const_mul_left _).subRSIntegral_eq, hI.subRSIntegral_eq]
  rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, subBoxSetIntegral_def,
    subBoxSetIntegral_def]
  have hcongr_in : ∫ p in subBoxIcc v (s ⊓ t) (s ⊔ t),
        subRSIntegral vᶜ (fun r ↦ (∏ j ∈ v, Θ j) * g r) hProd s t (subBoxSplice v t p) =
      ∫ p in subBoxIcc v (s ⊓ t) (s ⊔ t),
        (∏ j ∈ v, Θ j) * subRSIntegral vᶜ g hProd s t (subBoxSplice v t p) := by
    rw [subBoxIcc_def]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun p hp ↦ ?_
    rw [← subBoxIcc_def] at hp
    exact hin_mul _ (subBoxSplice_mem_hyperrect (right_mem_hyperrect_inf_sup s t)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp)
  rw [hcongr_in, integral_const_mul]; ring

section ProbabilisticMTheta

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Pathwise differential relation: for `[NeZero N]` and `HasAEContinuousPosPaths Y P`,
`d(𝓜_Θ Y)(t) = exp(-Θ · t) dY(e^t)` holds `P`-almost surely across all compact boxes `[s, t]` and
smooth integrands `g`. -/
theorem mTheta_ae_rsIntegral_eq [NeZero N] (Θ : Fin N → ℝ)
    {Y : PosOrthant N → Ω → ℝ} (hY : HasAEContinuousPosPaths Y P) :
    ∀ᵐ ω ∂P, ∀ (s t : Fin N → ℝ) {g : (Fin N → ℝ) → ℝ},
      HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)) →
        rsIntegral g (fun r ↦ mTheta Θ Y r ω) s t =
          rsIntegral (fun r ↦ g r * Real.exp (-∑ i, Θ i * r i)) (fun r ↦ Y (expPos r) ω) s t := by
  have hYcont : ∀ᵐ ω ∂P, Continuous fun y ↦ Y y ω := (hasAEContinuousPosPaths_def Y P ▸ hY).2
  filter_upwards [hYcont] with ω hω s t g hg
  have hfn : (fun r ↦ mTheta Θ Y r ω) =
      signAdjustedHypertriangleRSIntegral (fun u ↦ Real.exp (-∑ i, Θ i * u i))
        (fun u ↦ Y (expPos u) ω) := funext fun r ↦ mTheta_def Θ Y r ω
  have hYe : Continuous fun r ↦ Y (expPos r) ω := hω.comp continuous_expPos
  rw [hfn]
  exact mTheta_rsIntegral_det Θ hYe hg

/-! ### Measurability and path continuity of `𝓜_Θ Y` -/

/-- Uniform Riemann sums converge to `∫ c in a..b, f c` for any continuous function `f : ℝ → ℝ`. -/
private theorem tendsto_uniform_interval_sum {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Tendsto (fun K : ℕ ↦ ((b - a) / ((K : ℝ) + 1)) *
      ∑ k : Fin (K + 1), f (a + (k : ℝ) * ((b - a) / ((K : ℝ) + 1))))
      atTop (nhds (∫ c in a..b, f c)) := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hab_pos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
    have huc : UniformContinuousOn f (Set.uIcc a b) :=
      isCompact_uIcc.uniformContinuousOn_of_continuous hf.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ, hδ, huc_δ⟩ := huc ((ε / 2) / |b - a|) (div_pos hε2 hab_pos)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (|b - a| / δ)
    filter_upwards [eventually_ge_atTop K₀] with K hK
    let n : ℕ := K + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let step : ℝ := (b - a) / (n : ℝ)
    let pts : ℕ → ℝ := fun j ↦ a + (j : ℝ) * step
    have hpts0 : pts 0 = a := by simp [pts]
    have hptsn : pts n = b := by
      dsimp only [pts, step]
      rw [mul_div_cancel₀ _ hn_pos.ne']; ring
    have hint_adj : ∀ j : ℕ, IntervalIntegrable f volume (pts j) (pts (j + 1)) :=
      fun _ ↦ hf.intervalIntegrable _ _
    have hsum_int : (∑ k : Fin n, ∫ c in pts k..pts (k + 1), f c) = ∫ c in a..b, f c := by
      have hrange := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := n)
        fun k _ ↦ hint_adj k
      rw [hpts0, hptsn] at hrange
      rwa [← Fin.sum_univ_eq_sum_range] at hrange
    have hterm_rewrite : ((b - a) / ((K : ℝ) + 1)) *
          (∑ k : Fin (K + 1), f (a + (k : ℝ) * ((b - a) / ((K : ℝ) + 1)))) =
        ∑ k : Fin n, ∫ c in pts k..pts (k + 1), f (pts k) := by
      have hn_cast : (n : ℝ) = (K : ℝ) + 1 := by dsimp [n]; push_cast; ring
      rw [← hn_cast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : pts (k + 1) - pts k = step := by
        dsimp only [pts]; push_cast; ring
      rw [hdiff]
    rw [Real.dist_eq, hterm_rewrite, ← hsum_int, ← Finset.sum_sub_distrib]
    have hstep_abs : |step| < δ := by
      dsimp only [step]
      rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
      have hK_lt : |b - a| / δ < (n : ℝ) := by
        have h1 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
        have h2 : (K : ℝ) < (n : ℝ) := by dsimp [n]; push_cast; linarith
        linarith
      linarith [(div_lt_iff₀ hδ).mp hK_lt]
    have hmem_uIcc : ∀ (k : Fin n), Set.uIcc (pts k) (pts (k + 1)) ⊆ Set.uIcc a b := fun k ↦ by
      intro x hx
      have hk_le : (0 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) + 1 ≤ (n : ℝ) := by
        refine ⟨Nat.cast_nonneg k, ?_⟩
        exact_mod_cast Nat.succ_le_of_lt k.isLt
      rcases le_total a b with hab_le | hba_le
      · have hst_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab_le) hn_pos.le
        have hp1 : a ≤ pts k := by dsimp [pts]; nlinarith [hk_le.1]
        have hp2 : pts k ≤ pts (k + 1) := by dsimp [pts]; push_cast; linarith
        have hp3 : pts (k + 1) ≤ b := by
          rw [← hptsn]; dsimp [pts]; push_cast; nlinarith [hk_le.2]
        rw [Set.uIcc_of_le hp2] at hx
        rw [Set.uIcc_of_le hab_le]
        exact ⟨hp1.trans hx.1, hx.2.trans hp3⟩
      · have hst_np : step ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba_le) hn_pos.le
        have hp1 : pts k ≤ a := by dsimp [pts]; nlinarith [hk_le.1]
        have hp2 : pts (k + 1) ≤ pts k := by dsimp [pts]; push_cast; linarith
        have hp3 : b ≤ pts (k + 1) := by
          rw [← hptsn]; dsimp [pts]; push_cast; nlinarith [hk_le.2]
        rw [Set.uIcc_comm, Set.uIcc_of_le hp2] at hx
        rw [Set.uIcc_comm, Set.uIcc_of_le hba_le]
        exact ⟨hp3.trans hx.1, hx.2.trans hp1⟩
    have hterm_bound : ∀ k : Fin n,
        |(∫ c in pts k..pts (k + 1), f (pts k)) - ∫ c in pts k..pts (k + 1), f c| ≤
          ((ε / 2) / |b - a|) * |step| := fun k ↦ by
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_adj k)]
      have hdiff : pts (k + 1) - pts k = step := by dsimp [pts]; push_cast; ring
      have hbd : ∀ c ∈ Set.uIoc (pts k) (pts (k + 1)),
          ‖f (pts k) - f c‖ ≤ (ε / 2) / |b - a| := by
        intro c hc
        have hc_icc : c ∈ Set.uIcc (pts k) (pts (k + 1)) := Set.uIoc_subset_uIcc hc
        have hpk_icc : pts k ∈ Set.uIcc (pts k) (pts (k + 1)) := Set.left_mem_uIcc
        have hdist : dist (pts k) c < δ := by
          rcases le_total (pts k) (pts (k + 1)) with hle | hge
          · rw [Set.uIcc_of_le hle] at hc_icc
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hc_icc.1), neg_sub]
            have hle' : c - pts k ≤ pts (k + 1) - pts k := by linarith [hc_icc.2]
            rw [hdiff] at hle'
            exact (le_trans hle' (le_abs_self step)).trans_lt hstep_abs
          · rw [Set.uIcc_comm, Set.uIcc_of_le hge] at hc_icc
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_icc.2)]
            have hle' : pts k - c ≤ pts k - pts (k + 1) := by linarith [hc_icc.1]
            have hneg_st : pts k - pts (k + 1) = -step := by linarith [hdiff]
            rw [hneg_st] at hle'
            exact (le_trans hle' (neg_le_abs step)).trans_lt hstep_abs
        exact (huc_δ (pts k) (hmem_uIcc k hpk_icc) c (hmem_uIcc k hc_icc) hdist).le
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      simpa [Real.norm_eq_abs, hdiff] using hnorm
    have hle_half :
        |∑ k : Fin n, ((∫ c in pts k..pts (k + 1), f (pts k)) - ∫ c in pts k..pts (k + 1), f c)| ≤
          ε / 2 := calc
      |∑ k : Fin n, ((∫ c in pts k..pts (k + 1), f (pts k)) - ∫ c in pts k..pts (k + 1), f c)| ≤
          ∑ k : Fin n,
            |(∫ c in pts k..pts (k + 1), f (pts k)) - ∫ c in pts k..pts (k + 1), f c| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, ((ε / 2) / |b - a|) * |step| := Finset.sum_le_sum fun k _ ↦ hterm_bound k
      _ = (n : ℝ) * (((ε / 2) / |b - a|) * (|b - a| / (n : ℝ))) := by
        simp [step, abs_div, abs_of_pos hn_pos]
      _ = ε / 2 := by
        field_simp [hn_pos.ne', hab_pos.ne']
    linarith

/-- If `φ u` is `P`-a.e. measurable for every `u` and `u ↦ φ u ω` is continuous for `P`-a.e. `ω`,
then `ω ↦ orientedSimplexIntegral v (fun u ↦ φ u ω) t` is `P`-a.e. measurable. -/
private theorem aemeasurable_orientedSimplexIntegral (v : Finset (Fin N))
    {φ : (Fin N → ℝ) → Ω → ℝ} (hmeas : ∀ u, AEMeasurable (φ u) P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun u ↦ φ u ω) (t : Fin N → ℝ) :
    AEMeasurable (fun ω ↦ orientedSimplexIntegral v (fun u ↦ φ u ω) t) P := by
  suffices ∀ (k : ℕ) (w : Finset (Fin N)), w.card = k → ∀ x : Fin N → ℝ,
      AEMeasurable (fun ω ↦ orientedSimplexIntegral w (fun u ↦ φ u ω) x) P from
    this v.card v rfl t
  intro k
  induction k with
  | zero =>
      intro w hw x
      rw [Finset.card_eq_zero.mp hw]
      simpa [orientedSimplexIntegral_empty] using hmeas x
  | succ k ih =>
      intro w hw x
      obtain ⟨i, hiw⟩ := Finset.card_pos.mp (by omega : 0 < w.card)
      have hcard_er : (w.erase i).card = k := by rw [Finset.card_erase_of_mem hiw, hw]; rfl
      let a : ℝ := -∑ l ∈ Finset.univ.erase i, x l
      let b : ℝ := x i
      let U : ℕ → Ω → ℝ := fun K ω ↦
        ((b - a) / ((K : ℝ) + 1)) * ∑ m : Fin (K + 1),
          orientedSimplexIntegral (w.erase i) (fun u ↦ φ u ω)
            (Function.update x i (a + (m : ℝ) * ((b - a) / ((K : ℝ) + 1))))
      have hU_meas : ∀ K, AEMeasurable (U K) P := fun K ↦
        (Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦ ih (w.erase i) hcard_er _).const_mul _
      have hU_ae : ∀ᵐ ω ∂P,
          Tendsto (fun K ↦ U K ω) atTop
            (nhds (orientedSimplexIntegral w (fun u ↦ φ u ω) x)) := by
        filter_upwards [hcont] with ω hω
        rw [orientedSimplexIntegral_eq_intervalIntegral_erase hiw hω x]
        have hcont_c : Continuous fun c : ℝ ↦
            orientedSimplexIntegral (w.erase i) (fun u ↦ φ u ω) (Function.update x i c) :=
          (continuous_orientedSimplexIntegral (w.erase i) hω).comp
            (continuous_const.update i continuous_id)
        exact tendsto_uniform_interval_sum hcont_c a b
      exact aemeasurable_of_tendsto_metrizable_ae atTop hU_meas hU_ae

/-- `mTheta Θ Y` inherits `HasAEContinuousPaths` from `HasAEContinuousPosPaths Y P`. -/
theorem mTheta_hasAEContinuousPaths (Θ : Fin N → ℝ)
    {Y : PosOrthant N → Ω → ℝ} (hY : HasAEContinuousPosPaths Y P) :
    HasAEContinuousPaths (mTheta Θ Y) P := by
  rw [hasAEContinuousPosPaths_def] at hY
  obtain ⟨hY_meas, hY_cont⟩ := hY
  let fNeg : (Fin N → ℝ) → ℝ := fun u ↦ Real.exp (-∑ i, Θ i * u i)
  have hfNeg_smooth : HasContMixedPartialsOn Finset.univ fNeg Set.univ :=
    hasContMixedPartialsOn_exp_neg_linear Θ Set.univ
  rw [hasAEContinuousPaths_def]
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hmeas_main : AEMeasurable (fun ω ↦
        fNeg t * Y (expPos t) ω -
          (1 / (N : ℝ)) * (∑ v ∈ Finset.univ with v.card = 1,
            fNeg (coordSplice v (dualCorner t) t) *
              Y (expPos (coordSplice v (dualCorner t) t)) ω) +
          ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
            (-1 : ℝ) ^ v.card * orientedSimplexIntegral v
              (fun u ↦ mixedPartial v fNeg u * Y (expPos u) ω) t) P := by
      refine ((hY_meas (expPos t)).const_mul (fNeg t) |>.sub
        ((Finset.aemeasurable_fun_sum _ fun v _ ↦
          (hY_meas _).const_mul _).const_mul _)).add
        (Finset.aemeasurable_fun_sum _ fun v _ ↦ ?_)
      refine (aemeasurable_orientedSimplexIntegral v
        (fun u ↦ (hY_meas (expPos u)).const_mul _) ?_ t).const_mul _
      filter_upwards [hY_cont] with ω hω
      exact (continuousOn_univ.mp
        (hfNeg_smooth.continuousOn_mixedPartial (Finset.subset_univ v))).mul
        (hω.comp continuous_expPos)
    refine hmeas_main.congr ?_
    filter_upwards [hY_cont] with ω hω
    have hYe : Continuous fun u ↦ Y (expPos u) ω := hω.comp continuous_expPos
    rw [mTheta_def]
    exact (signAdjustedHypertriangleRSIntegral_eq_orientedSimplexIntegral hfNeg_smooth hYe t).symm
  · filter_upwards [hY_cont] with ω hω
    have hYe : Continuous fun u ↦ Y (expPos u) ω := hω.comp continuous_expPos
    have hfn : (fun t ↦ mTheta Θ Y t ω) = signAdjustedHypertriangleRSIntegral fNeg
        (fun u ↦ Y (expPos u) ω) := funext fun t ↦ mTheta_def Θ Y t ω
    rw [hfn]
    exact continuous_signAdjustedHypertriangleRSIntegral hfNeg_smooth hYe

/-! ### Stationary increments and improper exponential integral of `𝓜_Θ Y` -/

/-- Stationary-increments property of `mTheta Θ Y`: for `[NeZero N]`, `[IsFiniteMeasure P]`, and
`IsSelfSimilarField Θ Y P` with a.e. continuous paths, `mTheta Θ Y` has stationary rectangular
increments. -/
theorem mTheta_hasStationaryIncrements [NeZero N] [IsFiniteMeasure P] (Θ : Fin N → ℝ)
    {Y : PosOrthant N → Ω → ℝ} (hY : IsSelfSimilarField Θ Y P)
    (hYcont : HasAEContinuousPosPaths Y P) :
    HasStationaryIncrements (mTheta Θ Y) P := by
  have hm_cont := mTheta_hasAEContinuousPaths Θ hYcont
  rw [hasStationaryIncrements_def]
  refine ⟨hm_cont.aemeasurable, fun n h s t ↦ ?_⟩
  let fNeg : (Fin N → ℝ) → ℝ := fun u ↦ Real.exp (-∑ i, Θ i * u i)
  have hfNeg_smooth : HasContMixedPartialsOn Finset.univ fNeg Set.univ :=
    hasContMixedPartialsOn_exp_neg_linear Θ Set.univ
  let c : ℝ := Real.exp (-∑ i, Θ i * h i)
  let U : ℕ → Ω → Fin n → ℝ := fun K ω j ↦
    c * uniformOrientedRSSum fNeg (fun r ↦ Y (expPos (r + h)) ω) (s j) (t j) K
  let V : ℕ → Ω → Fin n → ℝ := fun K ω j ↦
    uniformOrientedRSSum fNeg (fun r ↦ Y (expPos r) ω) (s j) (t j) K
  have hY_meas : ∀ y, AEMeasurable (Y y) P := (hasAEContinuousPosPaths_def Y P ▸ hYcont).1
  have hY_ae : ∀ᵐ ω ∂P, Continuous fun y ↦ Y y ω := (hasAEContinuousPosPaths_def Y P ▸ hYcont).2
  have hUV_map : ∀ K : ℕ, P.map (U K) = P.map (V K) := fun K ↦ by
    classical
    let Pj : ∀ j : Fin n, SubGridPartition Finset.univ (s j ⊓ t j) (s j ⊔ t j) :=
      fun j ↦ (uniformGridPartition (s j ⊓ t j) (s j ⊔ t j) (fun _ ↦ inf_le_sup) K).restrict
        Finset.univ
    let corners := Σ (j : Fin n) (_ : (Pj j).Idx), Finset (Fin N)
    let eCor : Fin (Fintype.card corners) ≃ corners := (Fintype.equivFin corners).symm
    let ptVec : Fin (Fintype.card corners) → Fin N → ℝ := fun idx ↦
      let j := (eCor idx).1
      let cell := (eCor idx).2.1
      let w := (eCor idx).2.2
      coordSplice Finset.univ
        (coordSplice w ((Pj j).cellLower cell (t j)) ((Pj j).cellUpper cell (t j))) (t j)
    let Φ : (Fin (Fintype.card corners) → ℝ) → (Fin n → ℝ) := fun vec j ↦
      orientationSign Finset.univ (s j) (t j) *
        ∑ cell : (Pj j).Idx,
          fNeg (prodTagPoint (Pj j) (t j) (fun m q ↦ (Pj j m).lower q) cell) *
            ∑ w : Finset (Fin N), (-1 : ℝ) ^ w.card * vec (eCor.symm ⟨j, cell, w⟩)
    have hΦ : Measurable Φ := .of_eval fun j ↦
      measurable_const.mul <| Finset.measurable_sum Finset.univ fun _ _ ↦
        measurable_const.mul <| Finset.measurable_sum Finset.univ fun _ _ ↦
          measurable_const.mul (measurable_pi_apply _)
    have hss := hY.map_fin_eq (Fintype.card corners) h ptVec
    have hmeas1 : AEMeasurable
        (fun ω idx ↦ Y (expPos (ptVec idx + h)) ω) P := .of_eval fun idx ↦ hY_meas _
    have hmeas2 : AEMeasurable
        (fun ω idx ↦ Real.exp (∑ i, Θ i * h i) * Y (expPos (ptVec idx)) ω) P :=
      .of_eval fun idx ↦ (hY_meas _).const_mul _
    have hc_inv : c * Real.exp (∑ i, Θ i * h i) = 1 := by
      dsimp only [c]; rw [← Real.exp_add]; simp
    let Ψ : (Fin (Fintype.card corners) → ℝ) → (Fin n → ℝ) := fun vec j ↦ c * Φ vec j
    have hΨ : Measurable Ψ :=
      .of_eval fun j ↦ measurable_const.mul ((measurable_pi_apply j).comp hΦ)
    have h1 : U K = Ψ ∘ fun ω idx ↦ Y (expPos (ptVec idx + h)) ω := by
      ext ω j
      simp only [U, Ψ, Φ, Function.comp_apply, uniformOrientedRSSum_def, subProdRSSum_def,
        subRSSum_def]
      congr 2
      refine Finset.sum_congr rfl fun cell _ ↦ congrArg (_ * ·) ?_
      rw [subRectIncrement_def, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun w _ ↦ congrArg ((-1 : ℝ) ^ w.card * ·) ?_
      have hcel : eCor (eCor.symm ⟨j, cell, w⟩) = ⟨j, cell, w⟩ := eCor.apply_symm_apply _
      dsimp only [ptVec]
      rw [hcel]
    have h2 : V K = Ψ ∘ fun ω idx ↦ Real.exp (∑ i, Θ i * h i) * Y (expPos (ptVec idx)) ω := by
      ext ω j
      simp only [V, Ψ, Φ, Function.comp_apply, uniformOrientedRSSum_def, subProdRSSum_def,
        subRSSum_def]
      have hinner : ∀ cell : (Pj j).Idx,
          Real.exp (∑ i, Θ i * h i) *
            subRectIncrement Finset.univ (fun r ↦ Y (expPos r) ω)
              ((Pj j).cellLower cell (t j)) ((Pj j).cellUpper cell (t j)) (t j) =
          ∑ w : Finset (Fin N), (-1 : ℝ) ^ w.card *
            (Real.exp (∑ i, Θ i * h i) *
              Y (expPos (ptVec (eCor.symm ⟨j, cell, w⟩))) ω) := fun cell ↦ by
        rw [subRectIncrement_def, Finset.powerset_univ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hcel : eCor (eCor.symm ⟨j, cell, w⟩) = ⟨j, cell, w⟩ := eCor.apply_symm_apply _
        dsimp only [ptVec]; rw [hcel]; ring
      calc
        orientationSign Finset.univ (s j) (t j) *
            ∑ cell : (Pj j).Idx,
              fNeg (prodTagPoint (Pj j) (t j) (fun m q ↦ (Pj j m).lower q) cell) *
                subRectIncrement Finset.univ (fun r ↦ Y (expPos r) ω)
                  ((Pj j).cellLower cell (t j)) ((Pj j).cellUpper cell (t j)) (t j) =
          (c * Real.exp (∑ i, Θ i * h i)) *
            (orientationSign Finset.univ (s j) (t j) *
              ∑ cell : (Pj j).Idx,
                fNeg (prodTagPoint (Pj j) (t j) (fun m q ↦ (Pj j m).lower q) cell) *
                  subRectIncrement Finset.univ (fun r ↦ Y (expPos r) ω)
                    ((Pj j).cellLower cell (t j)) ((Pj j).cellUpper cell (t j)) (t j)) := by
            rw [hc_inv, one_mul]
        _ = c * (orientationSign Finset.univ (s j) (t j) *
            (Real.exp (∑ i, Θ i * h i) * ∑ cell : (Pj j).Idx,
              fNeg (prodTagPoint (Pj j) (t j) (fun m q ↦ (Pj j m).lower q) cell) *
                subRectIncrement Finset.univ (fun r ↦ Y (expPos r) ω)
                  ((Pj j).cellLower cell (t j)) ((Pj j).cellUpper cell (t j)) (t j))) := by ring
        _ = c * (orientationSign Finset.univ (s j) (t j) *
            ∑ cell : (Pj j).Idx,
              fNeg (prodTagPoint (Pj j) (t j) (fun m q ↦ (Pj j m).lower q) cell) *
                ∑ w : Finset (Fin N), (-1 : ℝ) ^ w.card *
                  (Real.exp (∑ i, Θ i * h i) *
                    Y (expPos (ptVec (eCor.symm ⟨j, cell, w⟩))) ω)) := by
            congr 2; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun cell _ ↦ ?_
            rw [← mul_assoc, mul_comm (Real.exp _) (fNeg _), mul_assoc, hinner cell]
    rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hmeas1,
      ← AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hmeas2, hss]
  have hmeas_sum : ∀ (g_f : (Fin N → ℝ) → Ω → ℝ),
      (∀ r, AEMeasurable (g_f r) P) → ∀ (a_v b_v : Fin N → ℝ) (K : ℕ),
      AEMeasurable (fun ω ↦ uniformOrientedRSSum fNeg (fun r ↦ g_f r ω) a_v b_v K) P := by
    intro g_f hg_f a_v b_v K
    let Q := (uniformGridPartition (a_v ⊓ b_v) (a_v ⊔ b_v) (fun _ ↦ inf_le_sup) K).restrict
      Finset.univ
    have hfn : (fun ω ↦ uniformOrientedRSSum fNeg (fun r ↦ g_f r ω) a_v b_v K) =
        fun ω ↦ orientationSign Finset.univ a_v b_v *
          ∑ cell : Q.Idx,
            fNeg (prodTagPoint Q b_v (fun m q ↦ (Q m).lower q) cell) *
              subRectIncrement Finset.univ (fun r ↦ g_f r ω)
                (Q.cellLower cell b_v) (Q.cellUpper cell b_v) b_v :=
      funext fun ω ↦ by rw [uniformOrientedRSSum_def, subProdRSSum_def, subRSSum_def]
    rw [hfn]
    refine AEMeasurable.const_mul ?_ _
    refine Finset.aemeasurable_fun_sum Finset.univ fun _ _ ↦ AEMeasurable.const_mul ?_ _
    simp_rw [subRectIncrement_def]
    exact Finset.aemeasurable_fun_sum _ fun _ _ ↦ (hg_f _).const_mul _
  have hU_meas : ∀ K, AEMeasurable (U K) P := fun K ↦
    .of_eval fun j ↦ (hmeas_sum (fun r ↦ Y (expPos (r + h))) (fun _ ↦ hY_meas _) (s j) (t j) K)
      |>.const_mul c
  have hV_meas : ∀ K, AEMeasurable (V K) P := fun K ↦
    .of_eval fun j ↦ hmeas_sum (fun r ↦ Y (expPos r)) (fun _ ↦ hY_meas _) (s j) (t j) K
  have hU_ae : ∀ᵐ ω ∂P, Tendsto (fun K ↦ U K ω) atTop
      (nhds (fun j ↦ fieldRectIncrement (mTheta Θ Y) (s j + h) (t j + h) ω)) := by
    filter_upwards [hY_ae] with ω hω
    rw [tendsto_pi_nhds]
    intro j
    have hYe : Continuous fun r ↦ Y (expPos r) ω := hω.comp continuous_expPos
    have hYe_shift : Continuous fun r ↦ Y (expPos (r + h)) ω :=
      hω.comp (continuous_expPos.comp (continuous_id.add continuous_const))
    have hI0 : HasOrientedRSIntegral fNeg (fun r ↦ Y (expPos (r + h)) ω) (s j) (t j)
        (rsIntegral fNeg (fun r ↦ Y (expPos (r + h)) ω) (s j) (t j)) :=
      hasOrientedRSIntegral_rsIntegral ⟨_, hasOrientedRSIntegral_def _ _ _ _ _ ▸
        hasOrientedSubRSIntegral_of_cont_smooth hYe_shift.continuousOn
          (hfNeg_smooth.mono_set (Set.subset_univ _)) (right_mem_hyperrect_inf_sup (s j) (t j))⟩
    have hIc : HasOrientedRSIntegral (fun r ↦ fNeg (r + h))
        (fun r ↦ Y (expPos (r + h)) ω) (s j) (t j)
        (c * rsIntegral fNeg (fun r ↦ Y (expPos (r + h)) ω) (s j) (t j)) := by
      have hfun : (fun r : Fin N → ℝ ↦ fNeg (r + h)) = fun r ↦ c * fNeg r := by
        ext r; dsimp only [c, fNeg]
        rw [show -(∑ i, Θ i * (r + h) i) = (-∑ i, Θ i * h i) + (-∑ i, Θ i * r i) by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring, Real.exp_add]
      rw [hfun]; exact hI0.const_mul_left c
    have htr := (hasOrientedRSIntegral_translate_iff fNeg (fun r ↦ Y (expPos r) ω)
      (s j) (t j) h _).mp hIc
    have hfn_m : (fun r ↦ mTheta Θ Y r ω) =
        signAdjustedHypertriangleRSIntegral fNeg (fun u ↦ Y (expPos u) ω) :=
      funext fun r ↦ mTheta_def Θ Y r ω
    have hdet := mTheta_rsIntegral_det Θ hYe
      (hasContMixedPartialsOn_const Finset.univ (1 : ℝ)
        (hyperrect ((s j + h) ⊓ (t j + h)) ((s j + h) ⊔ (t j + h))))
    rw [fieldRectIncrement_apply,
      ← (hasOrientedRSIntegral_one (fun r ↦ mTheta Θ Y r ω) (s j + h) (t j + h)).rsIntegral_eq,
      hfn_m, hdet]
    simp only [one_mul]
    change Tendsto _ atTop
      (nhds (rsIntegral fNeg (fun r ↦ Y (expPos r) ω) (s j + h) (t j + h)))
    rw [htr.rsIntegral_eq]
    exact (tendsto_uniformOrientedRSSum hI0).const_mul c
  have hV_ae : ∀ᵐ ω ∂P, Tendsto (fun K ↦ V K ω) atTop
      (nhds (fun j ↦ fieldRectIncrement (mTheta Θ Y) (s j) (t j) ω)) := by
    filter_upwards [hY_ae] with ω hω
    rw [tendsto_pi_nhds]
    intro j
    have hYe : Continuous fun r ↦ Y (expPos r) ω := hω.comp continuous_expPos
    have hI0 : HasOrientedRSIntegral fNeg (fun r ↦ Y (expPos r) ω) (s j) (t j)
        (rsIntegral fNeg (fun r ↦ Y (expPos r) ω) (s j) (t j)) :=
      hasOrientedRSIntegral_rsIntegral ⟨_, hasOrientedRSIntegral_def _ _ _ _ _ ▸
        hasOrientedSubRSIntegral_of_cont_smooth hYe.continuousOn
          (hfNeg_smooth.mono_set (Set.subset_univ _)) (right_mem_hyperrect_inf_sup (s j) (t j))⟩
    have hfn_m : (fun r ↦ mTheta Θ Y r ω) =
        signAdjustedHypertriangleRSIntegral fNeg (fun u ↦ Y (expPos u) ω) :=
      funext fun r ↦ mTheta_def Θ Y r ω
    have hdet := mTheta_rsIntegral_det Θ hYe
      (hasContMixedPartialsOn_const Finset.univ (1 : ℝ)
        (hyperrect (s j ⊓ t j) (s j ⊔ t j)))
    rw [fieldRectIncrement_apply,
      ← (hasOrientedRSIntegral_one (fun r ↦ mTheta Θ Y r ω) (s j) (t j)).rsIntegral_eq,
      hfn_m, hdet]
    simp only [one_mul]
    exact tendsto_uniformOrientedRSSum hI0
  exact map_eq_of_ae_tendsto hU_meas hV_meas hU_ae hV_ae hUV_map

/-- Improper exponential Riemann-Stieltjes representation of `Y`: for `[NeZero N]`,
`[IsFiniteMeasure P]`, `Θ ∈ (0, ∞)^N`, and `Θ`-self-similar `Y` with a.e. continuous paths, `Y`
is the improper exponential Riemann-Stieltjes integral of `mTheta Θ Y`. -/
theorem mTheta_isImproperExpRSIntegral [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (hYcont : HasAEContinuousPosPaths Y P) :
    IsImproperExpRSIntegral Θ (mTheta Θ Y) Y P := by
  rw [isImproperExpRSIntegral_def]
  have hY_meas : ∀ y, AEMeasurable (Y y) P := (hasAEContinuousPosPaths_def Y P ▸ hYcont).1
  have hY_ae : ∀ᵐ ω ∂P, Continuous fun y ↦ Y y ω := (hasAEContinuousPosPaths_def Y P ▸ hYcont).2
  refine ⟨hY_meas, fun t ↦ ?_⟩
  have hae_eq : ∀ u : ℝ,
      expRSApprox Θ (mTheta Θ Y) u t =ᵐ[P]
        fun ω ↦ rectIncrement (fun r ↦ Y (expPos r) ω) (fun _ ↦ -u) t := fun u ↦ by
    filter_upwards [hY_ae] with ω hω
    have hYe : Continuous fun r ↦ Y (expPos r) ω := hω.comp continuous_expPos
    have hfn_m : (fun r ↦ mTheta Θ Y r ω) =
        signAdjustedHypertriangleRSIntegral (fun v ↦ Real.exp (-∑ i, Θ i * v i))
          (fun v ↦ Y (expPos v) ω) := funext fun r ↦ mTheta_def Θ Y r ω
    rw [expRSApprox_def, hfn_m, mTheta_rsIntegral_det Θ hYe
      (hasContMixedPartialsOn_exp_linear Finset.univ Θ
        (hyperrect ((fun _ ↦ -u) ⊓ t) ((fun _ ↦ -u) ⊔ t)))]
    have hone : (fun r : Fin N → ℝ ↦
        Real.exp (∑ i, Θ i * r i) * Real.exp (-∑ i, Θ i * r i)) = fun _ ↦ 1 := by
      ext r; rw [← Real.exp_add]; simp
    rw [hone, (hasOrientedRSIntegral_one (fun r ↦ Y (expPos r) ω) (fun _ ↦ -u) t).rsIntegral_eq]
  have hbase := hY.tendstoInMeasure_rectIncrement_neg_atTop hΘ t
  rw [tendstoInMeasure_iff_norm] at hbase ⊢
  intro ε hε
  refine (hbase ε hε).congr fun u ↦ measure_congr ?_
  filter_upwards [hae_eq u] with ω hω
  simp [hω]

/-- `mTheta Θ Y` admits an a.e. path-continuous improper exponential Riemann-Stieltjes integral
witness (namely `Y` itself) when `Y` is `Θ`-self-similar with a.e. continuous paths. -/
theorem mTheta_hasContImproperExpRSIntegral [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (hYcont : HasAEContinuousPosPaths Y P) :
    HasContImproperExpRSIntegral Θ (mTheta Θ Y) P :=
  (mTheta_isImproperExpRSIntegral hΘ hY hYcont).hasContImproperExpRSIntegral hYcont

/-- Membership of `mTheta Θ Y` in `𝓖_{Θ,0}`: for `[NeZero N]`, `[IsFiniteMeasure P]`,
`Θ ∈ (0, ∞)^N`, and any `Θ`-self-similar field `Y` with a.e. continuous paths,
`mTheta Θ Y ∈ 𝓖_{Θ,0}`. -/
theorem mTheta_memGThetaZero [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (hYcont : HasAEContinuousPosPaths Y P) :
    MemGThetaZero Θ (mTheta Θ Y) P := by
  rw [memGThetaZero_def, memGTheta_def]
  refine ⟨⟨mTheta_hasStationaryIncrements Θ hY hYcont, mTheta_hasAEContinuousPaths Θ hYcont,
    ⟨Y, mTheta_isImproperExpRSIntegral hΘ hY hYcont⟩⟩, fun t ht ↦ Eventually.of_forall fun ω ↦ ?_⟩
  rw [mTheta_def]
  exact signAdjustedHypertriangleRSIntegral_eq_zero_of_coordSum_eq_zero _ _ ht

/-! ### Theorem 4.3: Bijection between `Θ`-self-similar fields and `𝓖_{Θ,0}` -/

/-- Left-inverse identity: `𝓜_Θ⁻¹ (𝓜_Θ Y)` is `P`-indistinguishable from `Y`. -/
theorem mThetaInv_mTheta_indist [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (hYcont : HasAEContinuousPosPaths Y P) :
    FieldsIndistinguishable (mThetaInv Θ (mTheta Θ Y) P) Y P :=
  ((mTheta_isImproperExpRSIntegral hΘ hY hYcont).indistinguishable_mThetaInv hYcont).symm

/-- Right-inverse identity: for `G ∈ 𝓖_{Θ,0}` admitting a path-continuous improper exponential
Riemann-Stieltjes integral, `𝓜_Θ (𝓜_Θ⁻¹ G)` is equivalent to `G` under `GThetaZeroEquiv`. -/
theorem mTheta_mThetaInv_equiv [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGThetaZero Θ G P) (hGc : HasContImproperExpRSIntegral Θ G P) :
    GThetaZeroEquiv G (mTheta Θ (mThetaInv Θ G P)) P := by
  let Y := mThetaInv Θ G P
  have hY_ss : IsSelfSimilarField Θ Y P := mThetaInv_isSelfSimilar hΘ hG.memGTheta
  have hY_cont : HasAEContinuousPosPaths Y P := mThetaInv_hasAEContinuousPosPaths hGc
  have hGtilde_mem : MemGThetaZero Θ (mTheta Θ Y) P := mTheta_memGThetaZero hΘ hY_ss hY_cont
  have hdY := mThetaInv_ae_rsIntegral_eq hG.memGTheta hGc
  have hdGtilde := mTheta_ae_rsIntegral_eq Θ hY_cont
  rw [gThetaZeroEquiv_def]
  filter_upwards [hG.memGTheta.hasAEContinuousPaths.ae_continuous,
    hGtilde_mem.memGTheta.hasAEContinuousPaths.ae_continuous,
    hG.ae_forall_coordSum_zero, hGtilde_mem.ae_forall_coordSum_zero, hdY, hdGtilde] with
    ω hGω hGtω hG0 hGt0 hdYω hdGtω
  refine ⟨?_, fun t ht ↦ by dsimp only [Y] at hGt0; simp [hG0 t ht, hGt0 t ht]⟩
  have hF0 : ∀ t, ∑ i, t i = 0 → mTheta Θ Y t ω - G t ω = 0 := fun t ht ↦ by
    have hcs : coordSum t = 0 := by rwa [coordSum_def]
    simp [hG0 t hcs, hGt0 t hcs]
  refine (rectIncrement_eq_zero_iff_isNonemptyProperCoordDecomp_of_sum_zero hF0).mp fun s t ↦ ?_
  have hg1 : HasContMixedPartialsOn Finset.univ (fun _ : Fin N → ℝ ↦ (1 : ℝ))
      (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hasContMixedPartialsOn_const Finset.univ 1 _
  have hgNeg : HasContMixedPartialsOn Finset.univ (fun r : Fin N → ℝ ↦ Real.exp (-∑ i, Θ i * r i))
      (hyperrect (s ⊓ t) (s ⊔ t)) := by
    have heq : (fun r : Fin N → ℝ ↦ Real.exp (-∑ i, Θ i * r i)) =
        fun r ↦ Real.exp (∑ i, (-Θ) i * r i) := by ext r; simp [Finset.sum_neg_distrib]
    rw [heq]; exact hasContMixedPartialsOn_exp_linear Finset.univ (-Θ) _
  have h1 := hdGtω s t hg1
  simp only [one_mul] at h1
  have h2 := hdYω s t hgNeg
  have hexp_cancel : (fun r : Fin N → ℝ ↦
      Real.exp (-∑ i, Θ i * r i) * Real.exp (∑ i, Θ i * r i)) = fun _ ↦ 1 := by
    ext r; rw [← Real.exp_add]; simp
  rw [hexp_cancel] at h2
  have hGt_inc : rectIncrement (fun r ↦ mTheta Θ Y r ω) s t =
      rsIntegral (fun _ ↦ 1) (fun r ↦ mTheta Θ Y r ω) s t :=
    (hasOrientedRSIntegral_one (fun r ↦ mTheta Θ Y r ω) s t).rsIntegral_eq.symm
  have hG_inc : rectIncrement (fun r ↦ G r ω) s t =
      rsIntegral (fun _ ↦ 1) (fun r ↦ G r ω) s t :=
    (hasOrientedRSIntegral_one (fun r ↦ G r ω) s t).rsIntegral_eq.symm
  have hsub : (fun r ↦ mTheta Θ Y r ω - G r ω) =
      fun r ↦ mTheta Θ Y r ω + -(G r ω) := funext fun _ ↦ sub_eq_add_neg _ _
  dsimp only [Y] at hsub hGt_inc h1
  rw [hsub, rectIncrement_add, rectIncrement_neg, hGt_inc, hG_inc, h1, h2]
  ring

/-- In dimension `N = 1`, the right-inverse identity
`GThetaZeroEquiv G (mTheta Θ (mThetaInv Θ G P)) P` holds unconditionally for every `G ∈ 𝓖_{Θ,0}`.
-/
theorem mTheta_mThetaInv_equiv_dimOne [IsFiniteMeasure P]
    {Θ : Fin 1 → ℝ} (hΘ : IsPosParam Θ) {G : (Fin 1 → ℝ) → Ω → ℝ}
    (hG : MemGThetaZero Θ G P) :
    GThetaZeroEquiv G (mTheta Θ (mThetaInv Θ G P)) P :=
  mTheta_mThetaInv_equiv hΘ hG hG.memGTheta.hasContImproperExpRSIntegral_dimOne

/-- `mTheta` respects `P`-indistinguishability of positive-orthant fields. -/
theorem mTheta_indist_of_indist {Θ : Fin N → ℝ} {Y₁ Y₂ : PosOrthant N → Ω → ℝ}
    (h : FieldsIndistinguishable Y₁ Y₂ P) :
    FieldsIndistinguishable (mTheta Θ Y₁) (mTheta Θ Y₂) P := by
  rw [fieldsIndistinguishable_def] at h ⊢
  filter_upwards [h] with ω hω t
  have hfun : (fun u ↦ Y₁ (expPos u) ω) = fun u ↦ Y₂ (expPos u) ω := funext fun u ↦ hω (expPos u)
  simp only [mTheta_def, hfun]

/-- `IsSelfSimilarField Θ · P` is invariant under `FieldsIndistinguishable`. -/
theorem IsSelfSimilarField.of_indistinguishable {Θ : Fin N → ℝ}
    {Y₁ Y₂ : PosOrthant N → Ω → ℝ} (hY₁ : IsSelfSimilarField Θ Y₁ P)
    (h : FieldsIndistinguishable Y₁ Y₂ P) :
    IsSelfSimilarField Θ Y₂ P := by
  rw [isSelfSimilarField_def] at hY₁ ⊢
  refine ⟨fun y ↦ hY₁.1 y |>.congr (h.ae_eq y), fun s I ↦ ?_⟩
  rw [fieldsIndistinguishable_def] at h
  have hae1 : (fun ω (t : I) ↦ Y₁ (expPos (t.1 + s)) ω) =ᵐ[P]
      fun ω (t : I) ↦ Y₂ (expPos (t.1 + s)) ω := by
    filter_upwards [h] with ω hω using funext fun t ↦ hω _
  have hae2 : (fun ω (t : I) ↦ Real.exp (∑ i, Θ i * s i) * Y₁ (expPos t.1) ω) =ᵐ[P]
      fun ω (t : I) ↦ Real.exp (∑ i, Θ i * s i) * Y₂ (expPos t.1) ω := by
    filter_upwards [h] with ω hω using funext fun t ↦ by simp [hω _]
  exact (Measure.map_congr hae1).symm.trans ((hY₁.2 s I).trans (Measure.map_congr hae2))

/-- `HasAEContinuousPosPaths · P` is invariant under `FieldsIndistinguishable`. -/
theorem HasAEContinuousPosPaths.of_indistinguishable
    {Y₁ Y₂ : PosOrthant N → Ω → ℝ} (hY₁ : HasAEContinuousPosPaths Y₁ P)
    (h : FieldsIndistinguishable Y₁ Y₂ P) :
    HasAEContinuousPosPaths Y₂ P := by
  rw [hasAEContinuousPosPaths_def] at hY₁ ⊢
  refine ⟨fun y ↦ (hY₁.1 y).congr (h.ae_eq y), ?_⟩
  rw [fieldsIndistinguishable_def] at h
  filter_upwards [hY₁.2, h] with ω hcont hω
  exact hcont.congr fun y ↦ hω y

/-- `IsStationaryField · P` is invariant under `FieldsIndistinguishable`. -/
theorem IsStationaryField.of_indistinguishable
    {X₁ X₂ : (Fin N → ℝ) → Ω → ℝ} (hX₁ : IsStationaryField X₁ P)
    (h : FieldsIndistinguishable X₁ X₂ P) :
    IsStationaryField X₂ P := by
  rw [isStationaryField_def] at hX₁ ⊢
  refine ⟨fun t ↦ (hX₁.1 t).congr (h.ae_eq t), fun s I ↦ ?_⟩
  rw [fieldsIndistinguishable_def] at h
  have hae1 : (fun ω (t : I) ↦ X₁ (t.1 + s) ω) =ᵐ[P] fun ω (t : I) ↦ X₂ (t.1 + s) ω := by
    filter_upwards [h] with ω hω using funext fun t ↦ hω _
  have hae2 : (fun ω (t : I) ↦ X₁ t.1 ω) =ᵐ[P] fun ω (t : I) ↦ X₂ t.1 ω := by
    filter_upwards [h] with ω hω using funext fun t ↦ hω _
  exact (Measure.map_congr hae1).symm.trans ((hX₁.2 s I).trans (Measure.map_congr hae2))

/-- `HasAEContinuousPaths · P` is invariant under `FieldsIndistinguishable`. -/
theorem HasAEContinuousPaths.of_indistinguishable
    {X₁ X₂ : (Fin N → ℝ) → Ω → ℝ} (hX₁ : HasAEContinuousPaths X₁ P)
    (h : FieldsIndistinguishable X₁ X₂ P) :
    HasAEContinuousPaths X₂ P := by
  rw [hasAEContinuousPaths_def] at hX₁ ⊢
  refine ⟨fun t ↦ (hX₁.1 t).congr (h.ae_eq t), ?_⟩
  rw [fieldsIndistinguishable_def] at h
  filter_upwards [hX₁.2, h] with ω hcont hω
  exact hcont.congr fun t ↦ hω t

/-- Subtype setoid of a.e. path-continuous `Θ`-self-similar fields modulo `P`-indistinguishability.
-/
def selfSimilarSetoid (Θ : Fin N → ℝ) (P : Measure Ω) :
    Setoid {Y : PosOrthant N → Ω → ℝ //
      IsSelfSimilarField Θ Y P ∧ HasAEContinuousPosPaths Y P} where
  r Y₁ Y₂ := FieldsIndistinguishable Y₁.1 Y₂.1 P
  iseqv := ⟨fun Y ↦ FieldsIndistinguishable.refl Y.1 P, FieldsIndistinguishable.symm,
    FieldsIndistinguishable.trans⟩

/-- Quotient of continuous `Θ`-self-similar fields modulo `P`-indistinguishability. -/
def SelfSimilarQuotient (Θ : Fin N → ℝ) (P : Measure Ω) : Type _ :=
  Quotient (selfSimilarSetoid Θ P)

/-- Subtype setoid on `{G // MemGThetaZero Θ G P}` modulo `GThetaZeroEquiv · · P`. -/
def memGThetaZeroSetoid (Θ : Fin N → ℝ) (P : Measure Ω) :
    Setoid {G : (Fin N → ℝ) → Ω → ℝ // MemGThetaZero Θ G P} where
  r G₁ G₂ := GThetaZeroEquiv G₁.1 G₂.1 P
  iseqv := ⟨fun G ↦ GThetaZeroEquiv.refl G.1 P, GThetaZeroEquiv.symm, GThetaZeroEquiv.trans⟩

/-- Quotient of `𝓖_{Θ,0}` modulo the equivalence relation `GThetaZeroEquiv`. -/
def GThetaZeroQuotient (Θ : Fin N → ℝ) (P : Measure Ω) : Type _ :=
  Quotient (memGThetaZeroSetoid Θ P)

/-- Subtype setoid on `{G // MemGThetaZero Θ G P ∧ HasContImproperExpRSIntegral Θ G P}` modulo
`GThetaZeroEquiv · · P`. -/
def contMemGThetaZeroSetoid (Θ : Fin N → ℝ) (P : Measure Ω) :
    Setoid {G : (Fin N → ℝ) → Ω → ℝ //
      MemGThetaZero Θ G P ∧ HasContImproperExpRSIntegral Θ G P} where
  r G₁ G₂ := GThetaZeroEquiv G₁.1 G₂.1 P
  iseqv := ⟨fun G ↦ GThetaZeroEquiv.refl G.1 P, GThetaZeroEquiv.symm, GThetaZeroEquiv.trans⟩

/-- Quotient of `𝓖_{Θ,0}` fields admitting an a.e. path-continuous improper exponential
Riemann-Stieltjes integral modulo `GThetaZeroEquiv`. -/
def ContGThetaZeroQuotient (Θ : Fin N → ℝ) (P : Measure Ω) : Type _ :=
  Quotient (contMemGThetaZeroSetoid Θ P)

/-- Canonical bijection `SelfSimilarQuotient Θ P ≃ ContGThetaZeroQuotient Θ P` induced by `𝓜_Θ`
and `𝓜_Θ⁻¹`. -/
noncomputable def mThetaQuotientEquiv [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) :
    SelfSimilarQuotient Θ P ≃ ContGThetaZeroQuotient Θ P where
  toFun := Quotient.lift
    (fun Y ↦ Quotient.mk (contMemGThetaZeroSetoid Θ P)
      ⟨mTheta Θ Y.1, mTheta_memGThetaZero hΘ Y.2.1 Y.2.2,
        mTheta_hasContImproperExpRSIntegral hΘ Y.2.1 Y.2.2⟩)
    fun _ _ h ↦ Quotient.sound (mTheta_indist_of_indist h).gThetaZeroEquiv
  invFun := Quotient.lift
    (fun G ↦ Quotient.mk (selfSimilarSetoid Θ P)
      ⟨mThetaInv Θ G.1 P, mThetaInv_isSelfSimilar hΘ G.2.1.memGTheta,
        mThetaInv_hasAEContinuousPosPaths G.2.2⟩)
    fun G₁ _ h ↦ Quotient.sound (mThetaInv_indist_of_gThetaZeroEquiv G₁.2.1 G₁.2.2 h)
  left_inv := Quotient.ind fun Y ↦ Quotient.sound (mThetaInv_mTheta_indist hΘ Y.2.1 Y.2.2)
  right_inv := Quotient.ind fun G ↦
    Quotient.sound (mTheta_mThetaInv_equiv hΘ G.2.1 G.2.2).symm

/-- In dimension `N = 1`, `𝓜_Θ` and `𝓜_Θ⁻¹` induce an unconditional bijection
`SelfSimilarQuotient Θ P ≃ GThetaZeroQuotient Θ P` on the full raw quotient `GThetaZeroQuotient`.
-/
noncomputable def mThetaQuotientEquiv_dimOne [IsFiniteMeasure P]
    {Θ : Fin 1 → ℝ} (hΘ : IsPosParam Θ) :
    SelfSimilarQuotient Θ P ≃ GThetaZeroQuotient Θ P where
  toFun := Quotient.lift
    (fun Y ↦ Quotient.mk (memGThetaZeroSetoid Θ P)
      ⟨mTheta Θ Y.1, mTheta_memGThetaZero hΘ Y.2.1 Y.2.2⟩)
    fun _ _ h ↦ Quotient.sound (mTheta_indist_of_indist h).gThetaZeroEquiv
  invFun := Quotient.lift
    (fun G ↦ Quotient.mk (selfSimilarSetoid Θ P)
      ⟨mThetaInv Θ G.1 P, mThetaInv_isSelfSimilar hΘ G.2.memGTheta,
        mThetaInv_hasAEContinuousPosPaths_dimOne G.2.memGTheta⟩)
    fun G₁ _ h ↦ Quotient.sound
      (mThetaInv_indist_of_gThetaZeroEquiv G₁.2
        G₁.2.memGTheta.hasContImproperExpRSIntegral_dimOne h)
  left_inv := Quotient.ind fun Y ↦ Quotient.sound (mThetaInv_mTheta_indist hΘ Y.2.1 Y.2.2)
  right_inv := Quotient.ind fun G ↦ Quotient.sound (mTheta_mThetaInv_equiv_dimOne hΘ G.2).symm

/-! ### Corollary 4.4: Composite bijection between stationary fields and `𝓖_{Θ,0}` -/

/-- Forward composite map: `𝓜_Θ ∘ 𝓛_Θ` maps every a.e. continuous stationary field into
`𝓖_{Θ,0}`. -/
theorem mTheta_lampertiTransform_memGThetaZero [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : IsStationaryField X P) (hXcont : HasAEContinuousPaths X P) :
    MemGThetaZero Θ (mTheta Θ (lampertiTransform Θ X)) P :=
  mTheta_memGThetaZero hΘ (hX.lampertiTransform Θ) (hXcont.lampertiTransform Θ)

/-- Unconditional inverse composite map: `𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹` maps every `G ∈ 𝓖_Θ` to a stationary
random field. -/
theorem lampertiInv_mThetaInv_isStationaryField [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) :
    IsStationaryField (lampertiInv Θ (mThetaInv Θ G P)) P :=
  (mThetaInv_isSelfSimilar hΘ hG).lampertiInv

/-- Inverse composite map: `𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹` maps every `G ∈ 𝓖_Θ` admitting a path-continuous
improper exponential RS integral to an a.e. continuous stationary field. -/
theorem lampertiInv_mThetaInv_isStationary [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) (hGc : HasContImproperExpRSIntegral Θ G P) :
    IsStationaryField (lampertiInv Θ (mThetaInv Θ G P)) P ∧
      HasAEContinuousPaths (lampertiInv Θ (mThetaInv Θ G P)) P :=
  ⟨lampertiInv_mThetaInv_isStationaryField hΘ hG,
    (mThetaInv_hasAEContinuousPosPaths hGc).lampertiInv⟩

/-- In dimension `N = 1`, `𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹` unconditionally maps every `G ∈ 𝓖_Θ` to an a.e.
continuous stationary field. -/
theorem lampertiInv_mThetaInv_isStationary_dimOne [IsFiniteMeasure P]
    {Θ : Fin 1 → ℝ} (hΘ : IsPosParam Θ) {G : (Fin 1 → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) :
    IsStationaryField (lampertiInv Θ (mThetaInv Θ G P)) P ∧
      HasAEContinuousPaths (lampertiInv Θ (mThetaInv Θ G P)) P :=
  lampertiInv_mThetaInv_isStationary hΘ hG hG.hasContImproperExpRSIntegral_dimOne

/-- Subtype setoid of a.e. path-continuous stationary fields modulo `P`-indistinguishability. -/
def stationarySetoid (P : Measure Ω) :
    Setoid {X : (Fin N → ℝ) → Ω → ℝ // IsStationaryField X P ∧ HasAEContinuousPaths X P} where
  r X₁ X₂ := FieldsIndistinguishable X₁.1 X₂.1 P
  iseqv := ⟨fun X ↦ FieldsIndistinguishable.refl X.1 P, FieldsIndistinguishable.symm,
    FieldsIndistinguishable.trans⟩

/-- Quotient of continuous stationary random fields on `Fin N → ℝ` modulo `P`-indistinguishability.
-/
def StationaryQuotient (N : ℕ) (P : Measure Ω) : Type _ :=
  Quotient (stationarySetoid (N := N) P)

/-- Quotient equivalence `StationaryQuotient N P ≃ SelfSimilarQuotient Θ P` induced by the Lamperti
transformation `𝓛_Θ`. -/
noncomputable def lampertiQuotientEquiv (Θ : Fin N → ℝ) :
    StationaryQuotient N P ≃ SelfSimilarQuotient Θ P where
  toFun := Quotient.lift
    (fun X ↦ Quotient.mk (selfSimilarSetoid Θ P)
      ⟨lampertiTransform Θ X.1, X.2.1.lampertiTransform Θ, X.2.2.lampertiTransform Θ⟩)
    fun X₁ X₂ h ↦ Quotient.sound <| by
      change FieldsIndistinguishable _ _ P at h ⊢
      rw [fieldsIndistinguishable_def] at h ⊢
      filter_upwards [h] with ω hω y
      simp [lampertiTransform_apply, hω (logPos y)]
  invFun := Quotient.lift
    (fun Y ↦ Quotient.mk (stationarySetoid P)
      ⟨lampertiInv Θ Y.1, Y.2.1.lampertiInv, Y.2.2.lampertiInv⟩)
    fun Y₁ Y₂ h ↦ Quotient.sound <| by
      change FieldsIndistinguishable _ _ P at h ⊢
      rw [fieldsIndistinguishable_def] at h ⊢
      filter_upwards [h] with ω hω t
      simp [lampertiInv_apply, hω (expPos t)]
  left_inv := Quotient.ind fun X ↦ Quotient.sound <| by
    change FieldsIndistinguishable (lampertiInv Θ (lampertiTransform Θ X.1)) X.1 P
    rw [lampertiInv_lampertiTransform]
    exact FieldsIndistinguishable.refl X.1 P
  right_inv := Quotient.ind fun Y ↦ Quotient.sound <| by
    change FieldsIndistinguishable (lampertiTransform Θ (lampertiInv Θ Y.1)) Y.1 P
    rw [lampertiTransform_lampertiInv]
    exact FieldsIndistinguishable.refl Y.1 P

/-- Composite bijection `StationaryQuotient N P ≃ ContGThetaZeroQuotient Θ P` induced by
`𝓜_Θ ∘ 𝓛_Θ` and its inverse `𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹`. -/
noncomputable def stationaryToGThetaZeroEquiv [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) :
    StationaryQuotient N P ≃ ContGThetaZeroQuotient Θ P :=
  (lampertiQuotientEquiv Θ).trans (mThetaQuotientEquiv hΘ)

/-- In dimension `N = 1`, unconditional composite bijection
`StationaryQuotient 1 P ≃ GThetaZeroQuotient Θ P` induced by `𝓜_Θ ∘ 𝓛_Θ` and `𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹`. -/
noncomputable def stationaryToGThetaZeroEquiv_dimOne [IsFiniteMeasure P]
    {Θ : Fin 1 → ℝ} (hΘ : IsPosParam Θ) :
    StationaryQuotient 1 P ≃ GThetaZeroQuotient Θ P :=
  (lampertiQuotientEquiv Θ).trans (mThetaQuotientEquiv_dimOne hΘ)

end ProbabilisticMTheta

end BijectionMTheta

end Papers.arxiv_2511_11110

end
