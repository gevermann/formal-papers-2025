module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.DyadicFreezing
public import Papers.arxiv_2504_20881.NoGoGibbs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses

This module proves concrete counterexamples to the verbatim scale-$0$ formulations of Lemma 3.9
(`lem:hest`) and Theorem 3.6 (`thm:existence`) of Chazottes--Kucherenko--Quas (`arXiv:2504.20881`),
together with joint non-vacuity witnesses for the main freezing and no-freezing theorems (Theorems
A, 3.6, B, and B'), all under standard Lean axioms.

## Main declarations

* `erratum_lem_hest_counterexample`: refutes the verbatim Lemma 3.9 entropy upper bound when
  $\mathcal{L}_1(X_0) \subsetneq \mathcal{A}$ on $d = 1$, $\mathcal{A} = \mathrm{Fin}\, 25$,
  $X_0 = \{0^{\mathbb{Z}}\}$, and the i.i.d. uniform Bernoulli measure $\mu$ on
  $\{1, \dots, 24\}^{\mathbb{Z}}$ (giving $h(\mu) = \log 24 > 3$, whereas the verbatim right-hand
  side evaluates to $3$).
* `erratum_thm_existence_beta_one_counterexample`: refutes the verbatim $\beta = 1$ pressure and
  equilibrium-state conclusions of Theorem 3.6 on the same subshift $X_0 = \{0^{\mathbb{Z}}\}$ with
  an explicit positive decreasing sequence $a_j \to 0$ satisfying the verbatim dyadic decay bound
  at every scale $i \ge 0$, yet $p_\phi(1) > 0 = h_{\mathrm{top}}(X_0)$ and
  $\mathrm{ES}(\phi) \ne \mathrm{MME}(X_0)$.
* `witness_thm_A_and_existence`: joint non-vacuity witness on the $1$-dimensional golden-mean
  subshift over `Bool` satisfying all hypotheses of Theorems A and 3.6 (both repaired and verbatim
  since $|\mathcal{L}_1(X_0)| = |\mathcal{A}| = 2$) with at least two distinct configurations.
* `witness_thm_B_and_Gibbs`: joint non-vacuity witness on `Bool^(Fin 1 → ℤ)` for a genuinely
  non-constant $1$-coordinate potential $\phi$ and its shift-invariant finite-range interaction
  $\Phi \in \mathcal{S}$, satisfying all hypotheses of Theorem B (`no_freezing_of_summable_var`)
  and Theorem B' (`thm_full_support_Gibbs`).

## Source correspondence

* Lemma 3.9 (`lem:hest`), Theorem 3.6 (`thm:existence`), Theorem A (`thm:A`), Theorem B
  (`thm:full_support`), and Theorem B' (`thm:full_support_Gibbs`) of `arXiv:2504.20881`.

## Formalization Notes

* Erratum 1 (Lemma 3.9 `lem:hest` and Theorem 3.6 `thm:existence`): when
  $\mathcal{L}_1(X_0) \subsetneq \mathcal{A}$, symbols outside $\mathcal{L}_1(X_0)$ can occur on
  scale-$0$ tiles, so $n_0 = |\mathcal{L}_1(X_0)|$ must be replaced by $|\mathcal{A}|$ at scale
  $i = 0$ (as repaired in `DyadicFreezing.lean`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Erratum 1 Counterexample Construction (`d = 1`, `A = Fin 25`) -/

section Erratum1

/-- The singleton subshift `{0^ℤ}` on `Fin 25` in dimension `d = 1`. -/
private def zeroSingletonSubshift : Subshift (Fin 25) (Fin 1 → ℤ) where
  carrier := {fun _ ↦ (0 : Fin 25)}
  isClosed := isClosed_singleton
  mapsTo _ _ hx := by
    rw [Set.mem_singleton_iff] at hx ⊢
    subst hx; ext u; rfl

private lemma zeroSingletonSubshift_nonempty : zeroSingletonSubshift.carrier.Nonempty :=
  ⟨fun _ ↦ (0 : Fin 25), Set.mem_singleton _⟩

private lemma zeroSingletonSubshift_ne_univ : zeroSingletonSubshift.carrier ≠ Set.univ := by
  intro h
  have hmem : (fun _ : Fin 1 → ℤ ↦ (1 : Fin 25)) ∈ zeroSingletonSubshift.carrier :=
    h.symm ▸ Set.mem_univ _
  have h01 : (1 : Fin 25) = 0 := congrFun (Set.mem_singleton_iff.mp hmem) 0
  exact absurd h01 (by decide)

private lemma zdLanguageCard_zeroSingletonSubshift (n : ℕ) :
    zdLanguageCard zeroSingletonSubshift n = 1 := by
  have hpat : zdBoxPatterns zeroSingletonSubshift.carrier (ergBox 1 n) =
      {fun _ : ergBox 1 n ↦ (0 : Fin 25)} := by
    ext w
    simp only [mem_zdBoxPatterns, zeroSingletonSubshift, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun ⟨x, hx, hxw⟩ u ↦ (hxw u).symm.trans (hx u),
      fun h ↦ ⟨fun _ ↦ 0, fun _ ↦ rfl, fun u ↦ (h u).symm⟩⟩
  rw [zdLanguageCard_def, hpat, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma zdTopEntropy_zeroSingletonSubshift :
    zdTopEntropy zeroSingletonSubshift = 0 := by
  refine le_antisymm ?_ (zdTopEntropy_nonneg zeroSingletonSubshift_nonempty)
  have hle := zdTopEntropy_le_div zeroSingletonSubshift_nonempty (n := 1) le_rfl
  simpa [zdLanguageCard_zeroSingletonSubshift] using hle

/-- Coordinatewise embedding `Fin 24 ↪ Fin 25` avoiding `0` via `Fin.succ`. -/
private def succShiftEmb : ((Fin 1 → ℤ) → Fin 24) → ((Fin 1 → ℤ) → Fin 25) :=
  fun x v ↦ (x v).succ

private lemma measurable_succShiftEmb : Measurable succShiftEmb :=
  Measurable.of_eval fun v ↦ (measurable_of_countable _).comp (measurable_pi_apply v)

private lemma succShiftEmb_shift (v : Fin 1 → ℤ) (x : (Fin 1 → ℤ) → Fin 24) :
    succShiftEmb (shift v x) = shift v (succShiftEmb x) := rfl

/-- The i.i.d. uniform Bernoulli measure on `{1, ..., 24}^ℤ ⊆ (Fin 25)^ℤ`. -/
private def nonzeroBernMeasure : Measure ((Fin 1 → ℤ) → Fin 25) :=
  (zdUniformMeasure (Fin 24) 1).map succShiftEmb

private lemma isProbabilityMeasure_nonzeroBernMeasure :
    IsProbabilityMeasure nonzeroBernMeasure :=
  ⟨by rw [nonzeroBernMeasure, Measure.map_apply measurable_succShiftEmb MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma isZdShiftInvariant_nonzeroBernMeasure :
    IsZdShiftInvariant nonzeroBernMeasure := by
  rw [isZdShiftInvariant_iff]
  intro v
  have hmeas : Measurable (shift (A := Fin 25) (G := Fin 1 → ℤ) v) := measurable_zdShift v
  refine ⟨hmeas, ?_⟩
  rw [nonzeroBernMeasure, Measure.map_map hmeas measurable_succShiftEmb]
  have hcomp : shift v ∘ succShiftEmb = succShiftEmb ∘ shift v := rfl
  rw [hcomp, ← Measure.map_map measurable_succShiftEmb (measurable_zdShift v),
    ((isZdShiftInvariant_iff.mp (isZdShiftInvariant_zdUniformMeasure (Fin 24) 1)) v).map_eq]

private lemma isZdShiftErgodic_zdUniformMeasure_fin24 :
    IsZdShiftErgodic (zdUniformMeasure (Fin 24) 1) := by
  have hfull : (fullShift (Fin 24) (Fin 1 → ℤ)).carrier.Nonempty := ⟨fun _ ↦ 0, trivial⟩
  have hsub : zdMME (fullShift (Fin 24) (Fin 1 → ℤ)) ⊆ zdInvariantProb (Fin 24) 1 := fun _ h ↦
    (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp h).1).1
  obtain ⟨η, hη_mem, hη_erg⟩ := exists_isZdShiftErgodic_of_isCompact_face hsub
    (zdMME_nonempty hfull) (isCompact_zdMME hfull)
    (fun hμ hμ₁ hμ₂ ha hb hab hcomb ↦ zdMME_isFace (by omega : 0 < 1) hfull hμ hμ₁ hμ₂ ha hb hab
      hcomb)
  rw [zdMME_fullShift, Set.mem_singleton_iff] at hη_mem
  subst hη_mem
  simpa only [coe_zdUniformProbMeasure] using hη_erg

private lemma isZdShiftErgodic_nonzeroBernMeasure :
    IsZdShiftErgodic nonzeroBernMeasure := by
  rw [isZdShiftErgodic_iff]
  exact (isZdShiftErgodic_iff.mp isZdShiftErgodic_zdUniformMeasure_fin24).factor_strict
    (isZdShiftInvariant_iff.mp isZdShiftInvariant_nonzeroBernMeasure)
    ⟨measurable_succShiftEmb, rfl⟩ succShiftEmb_shift

private lemma nonzeroBernMeasure_origin_zero :
    nonzeroBernMeasure {x : (Fin 1 → ℤ) → Fin 25 | x 0 = 0} = 0 := by
  have hpre : {x : (Fin 1 → ℤ) → Fin 25 | x 0 = 0} =
      (fun x : (Fin 1 → ℤ) → Fin 25 ↦ x 0) ⁻¹' {0} := by ext x; simp
  have hmeas : MeasurableSet {x : (Fin 1 → ℤ) → Fin 25 | x 0 = 0} := by
    rw [hpre]
    exact measurable_pi_apply (0 : Fin 1 → ℤ) (measurableSet_singleton (0 : Fin 25))
  rw [nonzeroBernMeasure, Measure.map_apply measurable_succShiftEmb hmeas]
  have hemp : succShiftEmb ⁻¹' {x : (Fin 1 → ℤ) → Fin 25 | x 0 = 0} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, succShiftEmb, Set.mem_empty_iff_false,
      iff_false]
    exact Fin.succ_ne_zero (x 0)
  rw [hemp, measure_empty]

private lemma nonzeroBernMeasure_zeroSingleton :
    nonzeroBernMeasure zeroSingletonSubshift.carrier = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) nonzeroBernMeasure_origin_zero
  exact congrFun (Set.mem_singleton_iff.mp hx) 0

private lemma zdMeasureEntropy_nonzeroBernMeasure :
    zdMeasureEntropy nonzeroBernMeasure = Real.log 24 := by
  have hprob : IsProbabilityMeasure nonzeroBernMeasure := isProbabilityMeasure_nonzeroBernMeasure
  have hbox : ∀ n : ℕ, 1 ≤ n →
      setFamilyEntropy nonzeroBernMeasure (boxPartition (Fin 25) 1 (ergBox 1 n)) =
        setFamilyEntropy (zdUniformMeasure (Fin 24) 1) (boxPartition (Fin 24) 1 (ergBox 1 n)) := by
    intro n _
    rw [setFamilyEntropy_boxPartition, setFamilyEntropy_boxPartition]
    let embW : (ergBox 1 n → Fin 24) → (ergBox 1 n → Fin 25) := fun w u ↦ (w u).succ
    have hembW_inj : Function.Injective embW := fun w₁ w₂ h ↦
      funext fun u ↦ Fin.succ_injective _ (congrFun h u)
    have hpre_mem : ∀ w : ergBox 1 n → Fin 24,
        succShiftEmb ⁻¹' boxCylinder (ergBox 1 n) (embW w) = boxCylinder (ergBox 1 n) w := by
      intro w; ext x
      simp only [Set.mem_preimage, mem_boxCylinder, succShiftEmb, embW]
      exact forall_congr' fun u ↦ ⟨fun h ↦ Fin.succ_injective _ h, fun h ↦ congrArg Fin.succ h⟩
    have hmeas_mem : ∀ w : ergBox 1 n → Fin 24,
        nonzeroBernMeasure.real (boxCylinder (ergBox 1 n) (embW w)) =
          (zdUniformMeasure (Fin 24) 1).real (boxCylinder (ergBox 1 n) w) := by
      intro w
      rw [measureReal_def, measureReal_def, nonzeroBernMeasure,
        Measure.map_apply measurable_succShiftEmb (measurableSet_boxCylinder _ _), hpre_mem]
    have hzero_off : ∀ w : ergBox 1 n → Fin 25, w ∉ Finset.univ.image embW →
        Real.negMulLog (nonzeroBernMeasure.real (boxCylinder (ergBox 1 n) w)) = 0 := by
      intro w hw
      have hex0 : ∃ u : ergBox 1 n, w u = 0 := by
        by_contra hall
        push Not at hall
        refine hw (Finset.mem_image.mpr ⟨fun u ↦ (w u).pred (hall u), Finset.mem_univ _, ?_⟩)
        funext u; exact Fin.succ_pred (w u) (hall u)
      obtain ⟨u, hu⟩ := hex0
      have hemp : succShiftEmb ⁻¹' boxCylinder (ergBox 1 n) w = ∅ := by
        ext x
        simp only [Set.mem_preimage, mem_boxCylinder, succShiftEmb, Set.mem_empty_iff_false,
          iff_false]
        intro h
        exact Fin.succ_ne_zero (x u.1) ((h u).trans hu)
      have hm0 : nonzeroBernMeasure (boxCylinder (ergBox 1 n) w) = 0 := by
        rw [nonzeroBernMeasure,
          Measure.map_apply measurable_succShiftEmb (measurableSet_boxCylinder _ _), hemp,
          measure_empty]
      simp [measureReal_def, hm0]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embW))
        (fun w _ hw ↦ hzero_off w hw),
      Finset.sum_image (fun _ _ _ _ h ↦ hembW_inj h)]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hmeas_mem w]
  have heq : zdMeasureEntropy nonzeroBernMeasure =
      zdMeasureEntropy (zdUniformMeasure (Fin 24) 1) := by
    rw [zdMeasureEntropy_def, zdMeasureEntropy_def]
    congr 1; ext r
    simp only [Set.mem_image, Set.mem_Ici]
    exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by rw [← hbox n hn, h]⟩,
      fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by rw [hbox n hn, h]⟩⟩
  rw [heq, zdMeasureEntropy_zdUniformMeasure]
  norm_num

private lemma three_lt_log_24 : (3 : ℝ) < Real.log 24 := by
  have hexp3 : Real.exp 3 < 24 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    calc (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 hpos.le (by decide)
      _ < 24 := by norm_num
  calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
    _ < Real.log 24 := Real.log_lt_log (Real.exp_pos 3) hexp3

/-- **Erratum 1 (Lemma 3.9 `lem:hest`, counterexample to verbatim scale-`0` bound)**:
on `d = 1`, `A = Fin 25`, `X₀ = {0^ℤ}`, and `μ` the uniform Bernoulli measure on `{1, ..., 24}^ℤ`,
every standing and local hypothesis of Lemma 3.9 holds for an ergodic joining `μbar` of `μ` with
`odometerMeasure 1`, yet the verbatim Lemma 3.9 upper bound evaluates to `3`, strictly smaller than
`zdMeasureEntropy μ = Real.log 24`. -/
theorem erratum_lem_hest_counterexample :
    ∃ (X₀ : Subshift (Fin 25) (Fin 1 → ℤ))
      (μ : Measure ((Fin 1 → ℤ) → Fin 25))
      (μbar : Measure (((Fin 1 → ℤ) → Fin 25) × ZdOdometer 1)),
      X₀.carrier.Nonempty ∧
        X₀.carrier ≠ Set.univ ∧
        IsProbabilityMeasure μ ∧
        IsZdShiftErgodic μ ∧
        μ X₀.carrier = 0 ∧
        IsErgodicJoining μ (odometerMeasure 1) μbar ∧
        let c := μbar.real (dyadicBaseSet X₀)
        let p := fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i) / c
        c * ∑' i : ℕ, p i *
            (3 + 2 * max (Real.log i) 0 + Real.log (zdLanguageCard X₀ (2 ^ i))) = 3 ∧
          zdMeasureEntropy μ = Real.log 24 ∧
          c * ∑' i : ℕ, p i *
            (3 + 2 * max (Real.log i) 0 + Real.log (zdLanguageCard X₀ (2 ^ i))) <
            zdMeasureEntropy μ := by
  have : IsProbabilityMeasure nonzeroBernMeasure := isProbabilityMeasure_nonzeroBernMeasure
  obtain ⟨μbar, hμbar⟩ := exists_ergodicJoining isZdShiftErgodic_nonzeroBernMeasure
  refine ⟨zeroSingletonSubshift, nonzeroBernMeasure, μbar,
    zeroSingletonSubshift_nonempty, zeroSingletonSubshift_ne_univ,
    isProbabilityMeasure_nonzeroBernMeasure, isZdShiftErgodic_nonzeroBernMeasure,
    nonzeroBernMeasure_zeroSingleton, hμbar, ?_⟩
  have hjoin := (isErgodicJoining_def _ _ _).mp hμbar |>.1
  have : IsProbabilityMeasure μbar := (isJoining_def _ _ _).mp hjoin |>.1
  have hfst : μbar.map Prod.fst = nonzeroBernMeasure := (isJoining_def _ _ _).mp hjoin |>.2.2.1
  have hnull0 : μbar {q : ((Fin 1 → ℤ) → Fin 25) × ZdOdometer 1 | q.1 0 = 0} = 0 := by
    have hpre : {x : (Fin 1 → ℤ) → Fin 25 | x 0 = 0} =
        (fun x : (Fin 1 → ℤ) → Fin 25 ↦ x 0) ⁻¹' {0} := by ext x; simp
    have hmeas0 : MeasurableSet {x : (Fin 1 → ℤ) → Fin 25 | x 0 = 0} := by
      rw [hpre]
      exact measurable_pi_apply (0 : Fin 1 → ℤ) (measurableSet_singleton (0 : Fin 25))
    have hpre_fst : {q : ((Fin 1 → ℤ) → Fin 25) × ZdOdometer 1 | q.1 0 = 0} =
        Prod.fst ⁻¹' {x : (Fin 1 → ℤ) → Fin 25 | x 0 = 0} := by ext q; simp
    rw [hpre_fst, ← Measure.map_apply measurable_fst hmeas0, hfst, nonzeroBernMeasure_origin_zero]
  have hscale0 : ∀ q : ((Fin 1 → ℤ) → Fin 25) × ZdOdometer 1, q.1 0 ≠ 0 →
      dyadicScale zeroSingletonSubshift q.1 q.2 0 = 0 := by
    intro q hq
    by_contra hne
    have hadm := isAdmissibleDyadicTile_mono (Nat.zero_le _)
      (isAdmissibleDyadicTile_of_pos_dyadicScale (Nat.pos_of_ne_zero hne))
    obtain ⟨z, hzX, hzq⟩ := mem_zdBoxPatterns.mp (isAdmissibleDyadicTile_iff.mp hadm)
    have h0mem : (0 : Fin 1 → ℤ) ∈ dyadicGridTile 0 q.2 0 := by
      rw [dyadicGridTile_zero]; exact Finset.mem_singleton_self 0
    have hEq := hzq ⟨0, h0mem⟩
    have hz0 : z 0 = 0 := congrFun (Set.mem_singleton_iff.mp hzX) 0
    exact hq (hEq.symm.trans hz0)
  have horig0 : ∀ y : ZdOdometer 1, dyadicTileOrigin 0 y 0 = 0 := fun y ↦ by
    have hmem := dyadicTileOrigin_mem_dyadicGridTile 0 y 0
    rw [dyadicGridTile_zero, Finset.mem_singleton] at hmem
    exact hmem
  have hE0_compl : (dyadicAnchorSet zeroSingletonSubshift 0)ᶜ ⊆
      {q : ((Fin 1 → ℤ) → Fin 25) × ZdOdometer 1 | q.1 0 = 0} := by
    intro q hq
    by_contra hne
    exact hq (by rw [dyadicAnchorSet_def]; exact ⟨horig0 q.2, hscale0 q hne⟩)
  have hE0_meas : μbar (dyadicAnchorSet zeroSingletonSubshift 0) = 1 := by
    have hc0 : μbar (dyadicAnchorSet zeroSingletonSubshift 0)ᶜ = 0 :=
      measure_mono_null hE0_compl hnull0
    have hadd := measure_add_measure_compl (μ := μbar)
      (measurableSet_dyadicAnchorSet zeroSingletonSubshift 0)
    rw [hc0, add_zero, measure_univ] at hadd
    exact hadd
  have hE_meas : μbar (dyadicBaseSet zeroSingletonSubshift) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← hE0_meas, dyadicBaseSet_eq_iUnion]
    exact measure_mono (Set.subset_iUnion (dyadicAnchorSet zeroSingletonSubshift) 0)
  have hEi_zero : ∀ i : ℕ, i ≠ 0 → μbar (dyadicAnchorSet zeroSingletonSubshift i) = 0 := by
    intro i hi
    refine measure_mono_null (fun q hq ↦ ?_) hnull0
    rw [dyadicAnchorSet_def] at hq
    by_contra hne
    exact hi (hq.2.symm.trans (hscale0 q hne))
  have hc_eq : μbar.real (dyadicBaseSet zeroSingletonSubshift) = 1 := by
    simp [measureReal_def, hE_meas]
  have hp0 : μbar.real (dyadicAnchorSet zeroSingletonSubshift 0) /
      μbar.real (dyadicBaseSet zeroSingletonSubshift) = 1 := by
    simp [measureReal_def, hE0_meas, hE_meas]
  have hpi : ∀ i : ℕ, i ≠ 0 →
      μbar.real (dyadicAnchorSet zeroSingletonSubshift i) /
        μbar.real (dyadicBaseSet zeroSingletonSubshift) = 0 := by
    intro i hi
    simp [measureReal_def, hEi_zero i hi]
  have hrhs : μbar.real (dyadicBaseSet zeroSingletonSubshift) *
      ∑' i : ℕ, (μbar.real (dyadicAnchorSet zeroSingletonSubshift i) /
          μbar.real (dyadicBaseSet zeroSingletonSubshift)) *
        (3 + 2 * max (Real.log i) 0 +
          Real.log (zdLanguageCard zeroSingletonSubshift (2 ^ i))) = 3 := by
    rw [tsum_eq_single 0 (fun i hi ↦ by rw [hpi i hi, zero_mul]), hp0, hc_eq,
      zdLanguageCard_zeroSingletonSubshift]
    simp
  refine ⟨hrhs, zdMeasureEntropy_nonzeroBernMeasure, ?_⟩
  rw [hrhs, zdMeasureEntropy_nonzeroBernMeasure]
  exact three_lt_log_24

/-- Dyadic decay level `b i = (2 max(log i, 0) + 3) / 2^i` matching the verbatim Theorem 3.6
lower bound for `zeroSingletonSubshift` (where `zdLanguageCard = 1` and `zdTopEntropy = 0`). -/
private def erratumDecayLevel (i : ℕ) : ℝ :=
  (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ)

/-- Stepwise decreasing sequence `a j = erratumDecayLevel (Nat.log 2 (j - 1))`, satisfying
`a 0 = 3` and `a (2 ^ (i + 1)) = erratumDecayLevel i`. -/
private def erratumSeq (j : ℕ) : ℝ :=
  erratumDecayLevel (Nat.log 2 (j - 1))

private lemma erratumDecayLevel_pos (i : ℕ) : 0 < erratumDecayLevel i :=
  div_pos (by linarith [le_max_right (Real.log i) 0]) (by positivity)

private lemma erratumDecayLevel_antitone : Antitone erratumDecayLevel := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  dsimp only [erratumDecayLevel]
  have hpow : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * ((2 ^ i : ℕ) : ℝ) := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : 2 * max (Real.log (i + 1 : ℕ)) 0 + 3 ≤ 2 * (2 * max (Real.log i) 0 + 3) := by
    rcases i with _ | _ | m
    · simp
    · simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Real.log_one, max_self,
        mul_zero, zero_add]
      rw [max_eq_left (Real.log_nonneg (by norm_num))]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    · have hlog_nn : 0 ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 2 by omega))
      have hlog1_nn : 0 ≤ Real.log ((m + 3 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 3 by omega))
      have hsq : ((m + 3 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (show m + 3 ≤ (m + 2) ^ 2 by nlinarith)
      have hlog_sq : Real.log ((m + 3 : ℕ) : ℝ) ≤ 2 * Real.log ((m + 2 : ℕ) : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
      rw [max_eq_left hlog1_nn, max_eq_left hlog_nn]; nlinarith
  have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ))
  linarith

private lemma tendsto_erratumDecayLevel : Tendsto erratumDecayLevel atTop (𝓝 0) := by
  have hgeom1 : Tendsto (fun i : ℕ ↦ (i : ℝ) * ((2 : ℝ)⁻¹) ^ i) atTop (𝓝 0) := by
    simpa [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num)).tendsto_atTop_zero
  have hgeom0 : Tendsto (fun i : ℕ ↦ ((2 : ℝ)⁻¹) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hup : Tendsto (fun i : ℕ ↦ 2 * ((i : ℝ) * ((2 : ℝ)⁻¹) ^ i) + 3 * ((2 : ℝ)⁻¹) ^ i)
      atTop (𝓝 0) := by
    simpa using (hgeom1.const_mul 2).add (hgeom0.const_mul 3)
  refine squeeze_zero (fun i ↦ (erratumDecayLevel_pos i).le) (fun i ↦ ?_) hup
  have hmax_le : max (Real.log i) 0 ≤ (i : ℝ) := by
    refine max_le ?_ (Nat.cast_nonneg i)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hi)]
  have hcast : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; rfl
  dsimp only [erratumDecayLevel]
  rw [hcast]
  calc (2 * max (Real.log i) 0 + 3) / (2 : ℝ) ^ i
      ≤ (2 * (i : ℝ) + 3) / (2 : ℝ) ^ i :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * ((i : ℝ) * ((2 : ℝ)⁻¹) ^ i) + 3 * ((2 : ℝ)⁻¹) ^ i := by rw [inv_pow]; ring

private lemma erratumSeq_zero : erratumSeq 0 = 3 := by
  simp [erratumSeq, erratumDecayLevel]

private lemma erratumSeq_two_pow_succ (i : ℕ) :
    erratumSeq (2 ^ (i + 1)) = erratumDecayLevel i := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hne : 2 ^ (i + 1) - 1 ≠ 0 := by rw [pow_succ]; omega
  have hlog : Nat.log 2 (2 ^ (i + 1) - 1) = i :=
    (Nat.log_eq_iff (Or.inr ⟨by omega, hne⟩)).mpr
      ⟨by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
  simp only [erratumSeq, hlog]

private lemma tendsto_erratumSeq : Tendsto erratumSeq atTop (𝓝 0) := by
  have hlog : Tendsto (fun j : ℕ ↦ Nat.log 2 (j - 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro k
    refine ⟨2 ^ k + 1, fun j hj ↦ ?_⟩
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  exact tendsto_erratumDecayLevel.comp hlog

/-- **Erratum 1 (Theorem 3.6 `thm:existence`, counterexample at `β = 1`)**:
on `d = 1`, `A = Fin 25`, `X₀ = {0^ℤ}`, the positive antitone sequence `erratumSeq → 0` satisfies
the verbatim Theorem 3.6 dyadic decay inequality for every `i : ℕ`, yet for
`φ = potentialOfSeq X₀ erratumSeq` we have `zdTopEntropy X₀ < zdPressureFn φ 1`, hence
`zdPressureFn φ 1 ≠ zdTopEntropy X₀` and `zdEquilibriumStates φ ≠ zdMME X₀`. -/
theorem erratum_thm_existence_beta_one_counterexample :
    ∃ (X₀ : Subshift (Fin 25) (Fin 1 → ℤ)) (a : ℕ → ℝ),
      X₀.carrier.Nonempty ∧
        X₀.carrier ≠ Set.univ ∧
        (∀ j : ℕ, 0 < a j) ∧
        Antitone a ∧
        Tendsto a atTop (𝓝 0) ∧
        (∀ i : ℕ,
          (Real.log (zdLanguageCard X₀ (2 ^ i)) / ((2 ^ i : ℕ) : ℝ) ^ 1 - zdTopEntropy X₀) +
            (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ 1 ≤ a (2 ^ (i + 1))) ∧
        let φ := potentialOfSeq X₀ a
        zdTopEntropy X₀ < zdPressureFn φ 1 ∧
          zdPressureFn φ 1 ≠ zdTopEntropy X₀ ∧
          zdEquilibriumStates φ ≠ zdMME X₀ := by
  have ha_pos : ∀ j : ℕ, 0 < erratumSeq j := fun j ↦ erratumDecayLevel_pos _
  have ha_anti : Antitone erratumSeq := fun _ _ h ↦
    erratumDecayLevel_antitone (Nat.log_mono_right (Nat.sub_le_sub_right h 1))
  have ha_bound : ∀ i : ℕ,
      (Real.log (zdLanguageCard zeroSingletonSubshift (2 ^ i)) / ((2 ^ i : ℕ) : ℝ) ^ 1 -
          zdTopEntropy zeroSingletonSubshift) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ 1 ≤ erratumSeq (2 ^ (i + 1)) := by
    intro i
    rw [zdLanguageCard_zeroSingletonSubshift, zdTopEntropy_zeroSingletonSubshift,
      erratumSeq_two_pow_succ]
    simp [erratumDecayLevel]
  refine ⟨zeroSingletonSubshift, erratumSeq, zeroSingletonSubshift_nonempty,
    zeroSingletonSubshift_ne_univ, ha_pos, ha_anti, tendsto_erratumSeq, ha_bound, ?_⟩
  let φ := potentialOfSeq zeroSingletonSubshift erratumSeq
  have hφ_cont : Continuous φ :=
    continuous_potentialOfSeq ha_anti (fun j ↦ (ha_pos j).le) tendsto_erratumSeq
  have : IsProbabilityMeasure nonzeroBernMeasure := isProbabilityMeasure_nonzeroBernMeasure
  let μP : ProbabilityMeasure ((Fin 1 → ℤ) → Fin 25) := ⟨nonzeroBernMeasure, inferInstance⟩
  have hμP_inv : μP ∈ zdInvariantProb (Fin 25) 1 :=
    mem_zdInvariantProb_iff.mpr isZdShiftInvariant_nonzeroBernMeasure
  have hae_phi : φ =ᵐ[nonzeroBernMeasure] fun _ ↦ (-3 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp nonzeroBernMeasure_origin_zero] with x hx
    have hx0 : x 0 ≠ 0 := hx
    have hx_not : x ∉ zeroSingletonSubshift.carrier := fun hmem ↦
      hx0 (congrFun (Set.mem_singleton_iff.mp hmem) 0)
    have hnot_pat : (fun v : statBox 1 0 ↦ x v.1) ∉
        zdBoxPatterns zeroSingletonSubshift.carrier (statBox 1 0) := by
      intro hmem
      obtain ⟨z, hzX, hzx⟩ := mem_zdBoxPatterns.mp hmem
      have h0box : (0 : Fin 1 → ℤ) ∈ statBox 1 0 := mem_statBox_iff_abs_le.mpr fun _ ↦ by simp
      have hz0 : z 0 = 0 := congrFun (Set.mem_singleton_iff.mp hzX) 0
      exact hx0 ((hzx ⟨0, h0box⟩).symm.trans hz0)
    have hrad : subshiftBadRadius zeroSingletonSubshift x = 0 :=
      Nat.eq_zero_of_le_zero (subshiftBadRadius_le_of_not_mem hnot_pat)
    dsimp only [φ]
    rw [potentialOfSeq_of_not_mem hx_not, hrad, erratumSeq_zero]
  have hint_phi : ∫ x, φ x ∂nonzeroBernMeasure = -3 := by
    rw [integral_congr_ae hae_phi, integral_const, probReal_univ, one_smul]
  have hP_ge : Real.log 24 - 3 ≤ zdPressureFn φ 1 := by
    have hle := le_zdPressure hφ_cont hμP_inv
    have hP1 : zdPressureFn φ 1 = zdPressure φ := by simp [zdPressureFn_def]
    rw [hP1]
    have hcoe : (μP : Measure ((Fin 1 → ℤ) → Fin 25)) = nonzeroBernMeasure := rfl
    rw [hcoe, zdMeasureEntropy_nonzeroBernMeasure, hint_phi] at hle
    linarith
  have hP_gt : zdTopEntropy zeroSingletonSubshift < zdPressureFn φ 1 := by
    rw [zdTopEntropy_zeroSingletonSubshift]
    linarith [three_lt_log_24]
  refine ⟨hP_gt, hP_gt.ne', ?_⟩
  intro heq
  obtain ⟨ν, hν_mme⟩ := zdMME_nonempty zeroSingletonSubshift_nonempty
  have hν_es : ν ∈ zdEquilibriumStates φ := heq.symm ▸ hν_mme
  have hsupp : (ν : Measure ((Fin 1 → ℤ) → Fin 25)) zeroSingletonSubshift.carrierᶜ = 0 :=
    (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hν_mme).1).2
  have hae0 : φ =ᵐ[(ν : Measure ((Fin 1 → ℤ) → Fin 25))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsupp] with x hx
    exact potentialOfSeq_eq_zero_of_mem (not_not.mp hx)
  have hint0 : ∫ x, φ x ∂(ν : Measure ((Fin 1 → ℤ) → Fin 25)) = 0 := by
    rw [integral_congr_ae hae0, integral_zero]
  have hP_eq : zdPressureFn φ 1 = zdTopEntropy zeroSingletonSubshift := by
    have hP1 : zdPressureFn φ 1 = zdPressure φ := by simp [zdPressureFn_def]
    rw [hP1, ← (mem_zdEquilibriumStates_iff.mp hν_es).2, hint0, add_zero,
      (mem_zdMME_iff.mp hν_mme).2]
  exact hP_gt.ne' hP_eq

end Erratum1

/-! ### 2. Joint Non-Vacuity Witnesses for Main Theorems -/

section NonVacuityWitnesses

/-- The two-sided `1`-dimensional golden-mean subshift over `Bool`, forbidding adjacent
`true, true` symbols. -/
private def zdGoldenMeanSubshift : Subshift Bool (Fin 1 → ℤ) where
  carrier := {x : (Fin 1 → ℤ) → Bool |
    ∀ k : ℤ, ¬ (x (fun _ ↦ k) = true ∧ x (fun _ ↦ k + 1) = true)}
  isClosed := by
    have heq : {x : (Fin 1 → ℤ) → Bool |
        ∀ k : ℤ, ¬ (x (fun _ ↦ k) = true ∧ x (fun _ ↦ k + 1) = true)} =
        ⋂ k : ℤ, ((fun x : (Fin 1 → ℤ) → Bool ↦ x (fun _ ↦ k)) ⁻¹' {true} ∩
          (fun x : (Fin 1 → ℤ) → Bool ↦ x (fun _ ↦ k + 1)) ⁻¹' {true})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
    rw [heq]
    refine isClosed_iInter fun k ↦ (IsOpen.inter ?_ ?_).isClosed_compl
    · exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (fun _ : Fin 1 ↦ k))
    · exact (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (fun _ : Fin 1 ↦ k + 1))
  mapsTo v x hx := by
    intro k ⟨h1, h2⟩
    have hv1 : v + (fun _ : Fin 1 ↦ k) = fun _ ↦ v 0 + k := by
      ext i; fin_cases i; rfl
    have hv2 : v + (fun _ : Fin 1 ↦ k + 1) = fun _ ↦ v 0 + k + 1 := by
      ext i; fin_cases i; simp [add_assoc]
    simp only [shift_apply, hv1, hv2] at h1 h2
    exact hx (v 0 + k) ⟨h1, h2⟩

private lemma false_mem_zdGoldenMeanSubshift :
    (fun _ : Fin 1 → ℤ ↦ false) ∈ zdGoldenMeanSubshift.carrier := fun _ ⟨h, _⟩ ↦ by cases h

private lemma alt_mem_zdGoldenMeanSubshift :
    (fun v : Fin 1 → ℤ ↦ decide (Even (v 0))) ∈ zdGoldenMeanSubshift.carrier := by
  intro k ⟨h1, h2⟩
  have he1 : Even k := of_decide_eq_true h1
  have he2 : Even (k + 1) := of_decide_eq_true h2
  exact (Int.even_add_one.mp he2) he1

/-- **Joint non-vacuity witness for Theorem A (`thm_A`) and Theorem 3.6
(`thm_existence_repaired` / `thm_existence_of_all_symbols`)**:
on `d = 1`, `A = Bool`, the two-sided golden-mean subshift `X₀` is nonempty, proper, contains at
least two distinct configurations, and satisfies `zdLanguageCard X₀ 1 = Fintype.card Bool`, so
both `thm_A` and `thm_existence_of_all_symbols` apply nontrivially. -/
theorem witness_thm_A_and_existence :
    ∃ (X₀ : Subshift Bool (Fin 1 → ℤ)) (x₀ x₁ : (Fin 1 → ℤ) → Bool),
      0 < (1 : ℕ) ∧
        x₀ ∈ X₀.carrier ∧ x₁ ∈ X₀.carrier ∧ x₀ ≠ x₁ ∧
        X₀.carrier.Nonempty ∧
        X₀.carrier ≠ Set.univ ∧
        zdLanguageCard X₀ 1 = Fintype.card Bool ∧
        (let φ := explicitFreezingPotential X₀;
          Continuous φ ∧
            (∀ n : ℕ, shiftVar φ n ≤ explicitDyadicLevel X₀ (Nat.log 2 n)) ∧
            ∃ βc ∈ Set.Ioc (0 : ℝ) 1, HasSubshiftFreezingTransition X₀ φ βc) ∧
        (let a := explicitFreezingSeq X₀;
          (∀ j : ℕ, 0 < a j) ∧
            Antitone a ∧
            Tendsto a atTop (𝓝 0) ∧
            (∀ i : ℕ,
              (Real.log (zdLanguageCard X₀ (2 ^ i)) / ((2 ^ i : ℕ) : ℝ) ^ 1 -
                  zdTopEntropy X₀) +
                (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ 1 ≤ a (2 ^ (i + 1)))) := by
  let x₀ : (Fin 1 → ℤ) → Bool := fun _ ↦ false
  let x₁ : (Fin 1 → ℤ) → Bool := fun v ↦ decide (Even (v 0))
  have hx₀ : x₀ ∈ zdGoldenMeanSubshift.carrier := false_mem_zdGoldenMeanSubshift
  have hx₁ : x₁ ∈ zdGoldenMeanSubshift.carrier := alt_mem_zdGoldenMeanSubshift
  have hne : x₀ ≠ x₁ := by
    intro h
    have h0 := congrFun h 0
    simp [x₀, x₁] at h0
  have hX₀ : zdGoldenMeanSubshift.carrier.Nonempty := ⟨x₀, hx₀⟩
  have hproper : zdGoldenMeanSubshift.carrier ≠ Set.univ := by
    intro h
    have hmem : (fun _ : Fin 1 → ℤ ↦ true) ∈ zdGoldenMeanSubshift.carrier :=
      h.symm ▸ Set.mem_univ _
    exact hmem 0 ⟨rfl, rfl⟩
  have hcard1 : zdLanguageCard zdGoldenMeanSubshift 1 = Fintype.card Bool := by
    have hbox1 : ergBox 1 1 = {0} := by
      ext v
      simp only [mem_ergBox, Finset.mem_singleton, funext_iff, Pi.zero_apply]
      exact ⟨fun h i ↦ by have := h i; omega, fun h i ↦ by rw [h i]; omega⟩
    have huniv : zdBoxPatterns zdGoldenMeanSubshift.carrier (ergBox 1 1) = Set.univ := by
      ext w
      simp only [mem_zdBoxPatterns, Set.mem_univ, iff_true]
      have h0mem : (0 : Fin 1 → ℤ) ∈ ergBox 1 1 := by rw [hbox1]; exact Finset.mem_singleton_self 0
      cases hw : w ⟨0, h0mem⟩
      · refine ⟨x₀, hx₀, fun u ↦ ?_⟩
        have hu : u = ⟨0, h0mem⟩ := Subtype.ext (Finset.mem_singleton.mp (hbox1 ▸ u.2))
        rw [hu, hw]
      · refine ⟨x₁, hx₁, fun u ↦ ?_⟩
        have hu : u = ⟨0, h0mem⟩ := Subtype.ext (Finset.mem_singleton.mp (hbox1 ▸ u.2))
        rw [hu, hw]; simp [x₁]
    rw [zdLanguageCard_def, huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_coe, card_ergBox]
    simp
  have hA := thm_A (by omega : 0 < 1) hX₀ hproper
  have hbound : ∀ i : ℕ,
      (Real.log (zdLanguageCard zdGoldenMeanSubshift (2 ^ i)) / ((2 ^ i : ℕ) : ℝ) ^ 1 -
          zdTopEntropy zdGoldenMeanSubshift) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ 1 ≤
        explicitFreezingSeq zdGoldenMeanSubshift (2 ^ (i + 1)) := by
    intro i
    rw [explicitFreezingSeq_two_pow_succ, explicitDyadicLevel_def]
    rcases i with _ | m
    · simp [hcard1]
    · simp
  exact ⟨zdGoldenMeanSubshift, x₀, x₁, Nat.zero_lt_one, hx₀, hx₁, hne, hX₀, hproper, hcard1,
    hA, explicitFreezingSeq_pos hX₀, explicitFreezingSeq_antitone Nat.zero_lt_one hX₀,
    tendsto_explicitFreezingSeq Nat.zero_lt_one hX₀, hbound⟩

/-- The `1`-coordinate potential `φ(x) = 1` if `x 0 = true` and `0` otherwise. -/
private def oneCoordPotential : ((Fin 1 → ℤ) → Bool) → ℝ :=
  fun x ↦ if x 0 then (1 : ℝ) else 0

/-- The shift-invariant single-site interaction realizing `oneCoordPotential`:
`Φ_{v}(x) = 1` if `x v = true` else `0` on singletons `{v}`, and `0` on all other finite sets. -/
private def oneCoordInteraction : ZdInteraction Bool 1 where
  eval Λ x := if Λ.card = 1 then ∑ v ∈ Λ, (if x v then (1 : ℝ) else 0) else 0
  depends_on Λ x y hxy := by
    split_ifs
    · exact Finset.sum_congr rfl fun v hv ↦ by rw [hxy v hv]
    · rfl
  shift_inv v Λ x := by
    have hcard : (Λ.image (· + v)).card = Λ.card :=
      Finset.card_image_of_injective Λ (add_left_injective v)
    rw [hcard]
    split_ifs
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [shift_apply, add_comm]
    · rfl
  eval_empty _ := by simp

/-- **Joint non-vacuity witness for Theorem B (`no_freezing_of_summable_var`) and Theorem B'
(`thm_full_support_Gibbs`)**:
on `d = 1`, `A = Bool`, the non-constant `1`-coordinate potential `φ(x) = 1_{x 0 = true}` and its
shift-invariant single-site interaction `Φ` satisfy all hypotheses of both Theorem B and Theorem B',
with `potentialOfInteraction Φ = φ` and no freezing phase transition at any `βc : ℝ`. -/
theorem witness_thm_B_and_Gibbs :
    ∃ (φ : ((Fin 1 → ℤ) → Bool) → ℝ) (Φ : ZdInteraction Bool 1)
      (x₀ x₁ : (Fin 1 → ℤ) → Bool),
      0 < (1 : ℕ) ∧
        φ x₀ ≠ φ x₁ ∧
        Continuous φ ∧
        (Summable fun n : ℕ ↦ (n : ℝ) ^ (1 - 1) * shiftVar φ n) ∧
        IsInSpaceS Φ ∧
        potentialOfInteraction Φ = φ ∧
        (∀ βc : ℝ, ¬ HasFreezingPhaseTransition φ βc) := by
  let x₀ : (Fin 1 → ℤ) → Bool := fun _ ↦ false
  let x₁ : (Fin 1 → ℤ) → Bool := fun _ ↦ true
  have hne : oneCoordPotential x₀ ≠ oneCoordPotential x₁ := by
    simp [oneCoordPotential, x₀, x₁]
  have hcont : Continuous oneCoordPotential :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (continuous_apply (0 : Fin 1 → ℤ))
  have hvar0 : ∀ n : ℕ, shiftVar oneCoordPotential n = 0 := fun n ↦ by
    refine le_antisymm (shiftVar_le_of_forall fun x y heq ↦ ?_) (shiftVar_nonneg _ n)
    have h0 : (0 : Fin 1 → ℤ) ∈ statBox 1 n := mem_statBox_iff_abs_le.mpr fun _ ↦ by simp
    simp [oneCoordPotential, heq 0 h0]
  have hsum_var : Summable fun n : ℕ ↦ (n : ℝ) ^ (1 - 1) * shiftVar oneCoordPotential n := by
    simp [hvar0]
  let Λ₀ : ZeroFinset 1 := ⟨{0}, Finset.mem_singleton_self 0⟩
  have hzero_off : ∀ Λ : ZeroFinset 1, Λ ≠ Λ₀ → ∀ x, oneCoordInteraction.eval Λ.1 x = 0 := by
    intro Λ hneΛ x
    have hcard : Λ.1.card ≠ 1 := by
      intro h1
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hv0 : v = 0 := (Finset.mem_singleton.mp (hv ▸ Λ.2)).symm
      exact hneΛ (Subtype.ext (hv.trans (by rw [hv0])))
    simp [oneCoordInteraction, hcard]
  have hS : IsInSpaceS oneCoordInteraction := by
    rw [isInSpaceS_def]
    refine summable_of_ne_finset_zero (s := {Λ₀}) fun Λ hΛ ↦ ?_
    have hneΛ : Λ ≠ Λ₀ := by simpa [Finset.mem_singleton] using hΛ
    refine le_antisymm (interactionSupNorm_le_of_forall fun x ↦ ?_) (interactionSupNorm_nonneg _ _)
    rw [hzero_off Λ hneΛ x, abs_zero]
  have hpot : potentialOfInteraction oneCoordInteraction = oneCoordPotential := by
    ext x
    rw [potentialOfInteraction_def, tsum_eq_single Λ₀ (fun Λ hneΛ ↦ by
      rw [hzero_off Λ hneΛ x, mul_zero])]
    by_cases h : x 0 <;>
      simp [Λ₀, oneCoordInteraction, oneCoordPotential, Finset.filter_singleton, h]
  have hno : ∀ βc : ℝ, ¬ HasFreezingPhaseTransition oneCoordPotential βc :=
    no_freezing_of_summable_var Nat.zero_lt_one hcont hsum_var
  exact ⟨oneCoordPotential, oneCoordInteraction, x₀, x₁, Nat.zero_lt_one, hne, hcont, hsum_var,
    hS, hpot, hno⟩

end NonVacuityWitnesses

end Papers.arxiv_2504_20881
