module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20392.ProbSpace
public import PaperLib.Probability.Concentration.SelfBounding
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chernoff, Talagrand/McDiarmid–Reed, and First-Round Event Bounds for `arxiv-2512.20392`

This module formalizes the concentration inequalities and elementary Chernoff bounds from Marcus
Kühn, Lisa Sauermann, Raphael Steiner, and Yuval Wigderson, *Disproof of the Odd Hadwiger
Conjecture* (`arXiv:2512.20392`), under standard Lean axioms:

* `Papers.arxiv_2512_20392.iIndepFun.measureReal_sum_ge_le_exp_div_six` and
  `Papers.arxiv_2512_20392.measureReal_ge_le_exp_div_six_of_hasLaw_binomial`: upper-tail
  Chernoff bound (`lemma: chernoff`), $\mathbb{P}[X \ge t] \le \exp(-t / 6)$ for
  $t \ge 2 \mathbb{E}[X]$.
* `Papers.arxiv_2512_20392.lemma_talagrand`: lower-tail concentration inequality for
  lower-certifiable functions (`lemma: talagrand`), proved directly from McDiarmid–Reed's theorem
  in `PaperLib.Probability.Concentration.SelfBounding`.
* `Papers.arxiv_2512_20392.tendsto_measureReal_compl_eventDR`,
  `Papers.arxiv_2512_20392.tendsto_measureReal_compl_eventDB`,
  `Papers.arxiv_2512_20392.tendsto_measureReal_compl_eventFR`,
  `Papers.arxiv_2512_20392.tendsto_measureReal_compl_eventFB`: high-probability bounds for
  degree and fiber events $\mathcal{D}_R, \mathcal{D}_B, \mathcal{F}_R, \mathcal{F}_B$
  (`lem:easy chernoff`).
* `Papers.arxiv_2512_20392.tendsto_measureReal_compl_eventTR`,
  `Papers.arxiv_2512_20392.tendsto_measureReal_compl_eventTB`: high-probability bounds for
  codegree triangle events $\mathcal{T}_R, \mathcal{T}_B$ (`lem:easy chernoff triangles`), using
  a local disjoint-block independence helper built on `TauCeti.Probability.blockSigma`.

## Source correspondence

* `main.tex`:
  - Section 3 (`lem:easy chernoff`, `lem:easy chernoff triangles`, L302–322).
  - Section 6.1 (`lemma: talagrand`, L579–584).
  - Section 6.3 (`lemma: chernoff` and proofs of `lem:easy chernoff` and
    `lem:easy chernoff triangles`, L668–692).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset unitInterval

namespace Papers.arxiv_2512_20392

/-! ### 1. Linear-Threshold Chernoff (`lemma: chernoff`) and Talagrand (`lemma: talagrand`) -/

section ConcentrationInequalities

private lemma exp_neg_mul_div_le_exp_div_six {m t : ℝ} (hm : 0 < m) (ht : 2 * m ≤ t) :
    Real.exp (-m * (t / m - 1) ^ 2 / (2 + 2 * (t / m - 1) / 3)) ≤ Real.exp (-t / 6) := by
  set δ : ℝ := t / m - 1
  have hδ1 : 1 ≤ δ := by
    have h2 : 2 ≤ t / m := (le_div_iff₀ hm).mpr (by linarith)
    linarith
  have ht_eq : t = (1 + δ) * m := by
    dsimp only [δ]
    field_simp [hm.ne']
    ring
  refine Real.exp_le_exp.mpr ?_
  have hden : 0 < 2 + 2 * δ / 3 := by positivity
  have hdiff : t / 6 ≤ m * δ ^ 2 / (2 + 2 * δ / 3) := by
    rw [ht_eq, div_le_div_iff₀ (by positivity) hden]
    have hpoly : 0 ≤ 2 * m * (8 * (δ - 1) ^ 2 + 12 * (δ - 1) + 1) := by
      have hsq : 0 ≤ (δ - 1) ^ 2 := sq_nonneg (δ - 1)
      nlinarith
    linarith
  have hneg : -m * δ ^ 2 / (2 + 2 * δ / 3) = -(m * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
  linarith

/-- **Chernoff upper-tail bound (`lemma: chernoff`)** for mutually independent `[0, 1]`-valued
random variables: whenever `2 * (∑ i ∈ s, μ[X i]) ≤ t`,
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-t / 6)`. -/
theorem iIndepFun.measureReal_sum_ge_le_exp_div_six
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {t : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (ht : 2 * (∑ i ∈ s, μ[X i]) ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-t / 6) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set μSum : ℝ := ∑ i ∈ s, μ[X i]
  have hi_nn : ∀ i ∈ s, 0 ≤ μ[X i] := fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hμ_nn : 0 ≤ μSum := Finset.sum_nonneg hi_nn
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · rcases le_or_gt t 0 with ht0 | ht_pos
    · exact measureReal_le_one.trans (Real.one_le_exp (by linarith))
    · have hi_zero : ∀ i ∈ s, μ[X i] = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hi_nn).mp hμ0.symm
      have hi_ae : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 := fun i hi ↦ by
        have hXi_int : Integrable (X i) μ := Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)
        exact (integral_eq_zero_iff_of_nonneg_ae
          ((h01 i hi).mono fun _ hω ↦ hω.1) hXi_int).mp (hi_zero i hi)
      have hsum_ae : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
        filter_upwards [(Filter.eventually_all_finset s).mpr hi_ae] with ω hω
        exact Finset.sum_eq_zero hω
      have hnull : μ {ω | t ≤ ∑ i ∈ s, X i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hsum_ae)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ : ℝ := t / μSum - 1
    have hδ0 : 0 ≤ δ := by
      have h2 : 2 ≤ t / μSum := (le_div_iff₀ hμ_pos).mpr (by linarith)
      linarith
    have ht_eq : t = (1 + δ) * μSum := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
      ring
    have hset : {ω | t ≤ ∑ i ∈ s, X i ω} = {ω | (1 + δ) * μSum ≤ ∑ i ∈ s, X i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ht_eq]
    rw [hset]
    exact (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ0).trans
      (exp_neg_mul_div_le_exp_div_six hμ_pos ht)

/-- **Binomial Chernoff upper-tail bound (`lemma: chernoff`)**: if `X` has law `Bin(n, q)` under
`P` and `2 * ((q : ℝ) * n) ≤ t`, then `P.real {ω | t ≤ (X ω : ℝ)} ≤ Real.exp (-t / 6)`. -/
theorem measureReal_ge_le_exp_div_six_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {q : unitInterval} (hX : HasLaw X Bin(n, q) P)
    {t : ℝ} (ht : 2 * ((q : ℝ) * n) ≤ t) :
    P.real {ω | t ≤ (X ω : ℝ)} ≤ Real.exp (-t / 6) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set μ : ℝ := (q : ℝ) * n
  have hμ_nn : 0 ≤ μ := mul_nonneg (unitInterval.nonneg q) (Nat.cast_nonneg n)
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · rcases le_or_gt t 0 with ht0 | ht_pos
    · exact measureReal_le_one.trans (Real.one_le_exp (by linarith))
    · have hXr : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, q) P :=
        (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
          HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, q) Bin(n, q)).fun_comp hX
      have hXr_Icc : ∀ᵐ ω ∂P, (X ω : ℝ) ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
        (ae_le_of_hasLaw_binomial hX).mono fun ω hω ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast hω⟩
      have hXr_int : Integrable (fun ω ↦ (X ω : ℝ)) P :=
        Integrable.of_mem_Icc 0 (n : ℝ) hXr.aemeasurable hXr_Icc
      have hint0 : ∫ ω, (X ω : ℝ) ∂P = 0 := by
        rw [integral_of_hasLaw_binomial hXr]
        exact hμ0.symm
      have hX_ae0 : ∀ᵐ ω ∂P, (X ω : ℝ) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ Nat.cast_nonneg _) hXr_int).mp hint0
      have hnull : P {ω | t ≤ (X ω : ℝ)} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hX_ae0)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ : ℝ := t / μ - 1
    have hδ0 : 0 ≤ δ := by
      have h2 : 2 ≤ t / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
      linarith
    have ht_eq : t = (1 + δ) * μ := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
      ring
    have hset : {ω | t ≤ (X ω : ℝ)} = {ω | (1 + δ) * μ ≤ (X ω : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ht_eq]
    rw [hset]
    exact (measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hX hδ0).trans
      (exp_neg_mul_div_le_exp_div_six hμ_pos ht)

/-- **McDiarmid–Reed / Talagrand lower-tail inequality (`lemma: talagrand`)** for
lower-certifiable functions of independent finite-alphabet random variables. -/
theorem lemma_talagrand
    {ι Ω S : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace S] [Finite S]
    [DiscreteMeasurableSpace S] {P : Measure Ω} {X : ι → Ω → S}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    {f : (ι → S) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hbd : HasBoundedDifferences f (fun _ ↦ 1)) {r : ℝ} (hr : 0 < r)
    (hcert : IsLowerCertifiable f r) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ X i ω) ≤ ∫ ω', f (fun i ↦ X i ω') ∂P - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ ω', f (fun i ↦ X i ω') ∂P + t / 3)))) :=
  hX_indep.measureReal_comp_le_integral_sub_le_of_finite hX_meas hf_nn hbd hr.le hcert ht

end ConcentrationInequalities

/-! ### 2. Disjoint-Block Independence Helper -/

section DisjointBlocks

private lemma iIndepFun_disjointBlocks
    {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : ∀ i, Ω → α i} (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {B : κ → Finset ι} (hB : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂))
    {f : ∀ k, Ω → β k} (hf : ∀ k, Measurable[TauCeti.Probability.blockSigma Z (B k)] (f k)) :
    iIndepFun f μ := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k T hkT IH =>
    have hsetsT : ∀ j ∈ T, MeasurableSet (sets j) := fun j hj ↦
      hsets j (Finset.mem_insert_of_mem hj)
    have hdisjS : Disjoint (B k : Set ι) (⋃ j ∈ (T : Set κ), (B j : Set ι)) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        Finset.disjoint_coe.mpr (hB (fun heq ↦ hkT (heq ▸ hj)))
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisjS
    have hm₁ : MeasurableSet[TauCeti.Probability.blockSigma Z (B k : Set ι)] (f k ⁻¹' sets k) :=
      hf k (hsets k (Finset.mem_insert_self k T))
    have hm₂ : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ j ∈ (T : Set κ), (B j : Set ι))]
        (⋂ j ∈ T, f j ⁻¹' sets j) := by
      let _ : MeasurableSpace Ω :=
        TauCeti.Probability.blockSigma Z (⋃ j ∈ (T : Set κ), (B j : Set ι))
      refine Finset.measurableSet_biInter T fun j hj ↦ ?_
      have hsub : (B j : Set ι) ⊆ ⋃ i ∈ (T : Set κ), (B i : Set ι) :=
        Set.subset_biUnion_of_mem (u := fun i ↦ (B i : Set ι)) hj
      exact TauCeti.Probability.blockSigma_mono hsub _ (hf j (hsetsT j hj))
    have hsplit : μ ((f k ⁻¹' sets k) ∩ (⋂ j ∈ T, f j ⁻¹' sets j)) =
        μ (f k ⁻¹' sets k) * μ (⋂ j ∈ T, f j ⁻¹' sets j) :=
      (hind.indepSet_of_measurableSet hm₁ hm₂).measure_inter_eq_mul
    rw [Finset.set_biInter_insert, Finset.prod_insert hkT, hsplit, IH hsetsT]

end DisjointBlocks

/-! ### 3. Degree and Fiber Concentration (`lem:easy chernoff`) -/

section EasyChernoff

private lemma binomialRandom_real_degree_ge_le_exp
    (m : ℕ) (q : unitInterval) (v : Fin m) :
    (G(Fin m, q)).real {K : SimpleGraph (Fin m) |
        let _ := Classical.decRel K.Adj
        2 * (q : ℝ) * (m : ℝ) ≤ (K.degree v : ℝ)} ≤
      Real.exp (-((q : ℝ) * (m : ℝ) / 3)) := by
  classical
  let ι := {u : Fin m // u ≠ v}
  let e_v : ι → {e : Sym2 (Fin m) // ¬ e.IsDiag} := fun u ↦
    ⟨s(u.1, v), by simpa [Sym2.mk_isDiag_iff] using u.2⟩
  have he_inj : Function.Injective e_v := by
    intro u₁ u₂ heq
    have hval : s(u₁.1, v) = s(u₂.1, v) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact absurd h1 u₁.2
  let X : ι → SimpleGraph (Fin m) → ℝ := fun u K ↦
    if graphToBoolEquiv (Fin m) K (e_v u) then (1 : ℝ) else 0
  have hX_indep : iIndepFun X G(Fin m, q) :=
    ((iIndepFun_edgeIndicator_binomialRandom m q).precomp he_inj).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hX_meas : ∀ u ∈ (Finset.univ : Finset ι), AEMeasurable (X u) G(Fin m, q) := fun u _ ↦
    ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply (e_v u)).comp (graphToBoolEquiv (Fin m)).measurable)).aemeasurable
  have hX_01 : ∀ u ∈ (Finset.univ : Finset ι),
      ∀ᵐ K ∂G(Fin m, q), X u K ∈ Set.Icc (0 : ℝ) 1 := fun u _ ↦
    Filter.Eventually.of_forall fun K ↦ by dsimp only [X]; split_ifs <;> norm_num
  have hX_sum : ∀ K : SimpleGraph (Fin m), ∑ u : ι, X u K = (K.degree v : ℝ) := by
    intro K
    have hbool : ∀ u : ι,
        (graphToBoolEquiv (Fin m) K (e_v u) = true) ↔ K.Adj v u.1 := fun u ↦ by
      rw [graphToBoolEquiv_apply_eq_true, mem_edgeSet]
      exact adj_comm K u.1 v
    have hfilt : (Finset.univ.filter fun u : ι ↦ graphToBoolEquiv (Fin m) K (e_v u) = true).card =
        K.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset]
        exact (hbool u).mp (Finset.mem_filter.mp hu).2
      · rw [SimpleGraph.mem_neighborFinset] at hw
        have hwv : w ≠ v := (K.ne_of_adj hw).symm
        exact ⟨⟨w, hwv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbool ⟨w, hwv⟩).mpr hw⟩, rfl⟩
    have hsum : ∑ u : ι, X u K =
        ((Finset.univ.filter fun u : ι ↦
          graphToBoolEquiv (Fin m) K (e_v u) = true).card : ℝ) := by
      simp [X, Finset.sum_boole]
    rw [hsum, hfilt]
  have hX_int : ∀ u : ι, ∫ K, X u K ∂G(Fin m, q) = (q : ℝ) := by
    intro u
    have hind_eq : X u = ({K : SimpleGraph (Fin m) | (e_v u).1 ∈ K.edgeSet}).indicator
        (1 : SimpleGraph (Fin m) → ℝ) := by
      ext K
      change (if graphToBoolEquiv (Fin m) K (e_v u) then (1 : ℝ) else 0) =
        Set.indicator {K | (e_v u).1 ∈ K.edgeSet} (1 : SimpleGraph (Fin m) → ℝ) K
      rw [Set.indicator_apply]
      by_cases hmem : (e_v u).1 ∈ K.edgeSet
      · have ht : graphToBoolEquiv (Fin m) K (e_v u) = true :=
          (graphToBoolEquiv_apply_eq_true K (e_v u)).mpr hmem
        simp [ht, hmem]
      · have hf : graphToBoolEquiv (Fin m) K (e_v u) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hmem ((graphToBoolEquiv_apply_eq_true K (e_v u)).mp ht)
        simp [hf, hmem]
    rw [hind_eq, integral_indicator_one (Set.toFinite _).measurableSet]
    exact binomialRandom_real_edge_mem (Fin m) q (e_v u)
  have ht_le : 2 * (∑ u ∈ (Finset.univ : Finset ι), ∫ K, X u K ∂G(Fin m, q)) ≤
      2 * (q : ℝ) * (m : ℝ) := by
    have hsum_int : ∑ u ∈ (Finset.univ : Finset ι), ∫ K, X u K ∂G(Fin m, q) ≤
        (q : ℝ) * (m : ℝ) := by
      simp only [hX_int, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card ι : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Fintype.card_subtype_le fun u : Fin m ↦ u ≠ v).trans
          (by simp [Fintype.card_fin])
      rw [mul_comm (q : ℝ) (m : ℝ)]
      exact mul_le_mul_of_nonneg_right hcard (unitInterval.nonneg q)
    linarith
  have hset : {K : SimpleGraph (Fin m) |
        let _ := Classical.decRel K.Adj
        2 * (q : ℝ) * (m : ℝ) ≤ (K.degree v : ℝ)} =
      {K : SimpleGraph (Fin m) | 2 * (q : ℝ) * (m : ℝ) ≤ ∑ u ∈ Finset.univ, X u K} := by
    ext K
    simp only [Set.mem_ofPred_eq]
    convert Iff.rfl using 2
    exact hX_sum K
  rw [hset]
  have hch := iIndepFun.measureReal_sum_ge_le_exp_div_six hX_indep hX_meas hX_01 ht_le
  have hexp : -(2 * (q : ℝ) * (m : ℝ)) / 6 = -((q : ℝ) * (m : ℝ) / 3) := by ring
  rwa [hexp] at hch

/-- Asymptotic bound for `(eventDR n)ᶜ`: eventually `(sampleMeasure n).real (eventDR n)ᶜ ≤
(mParam n : ℝ)⁻¹`. -/
lemma eventually_measureReal_compl_eventDR_le :
    ∀ᶠ n : ℕ in atTop, (sampleMeasure n).real (eventDR n)ᶜ ≤ (mParam n : ℝ)⁻¹ := by
  classical
  have ht_m : Tendsto (fun n : ℕ ↦
        (Real.log (mParam n : ℝ)) ^ 3 / (mParam n : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (tendsto_log_pow_div_rpow 3 (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_mParam_atTop
  filter_upwards [eventually_mParam_bounds, eventually_probParams,
    ht_m.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
    eventually_ge_atTop 3] with n hm hpr hlog3 hn3
  obtain ⟨_, _, _, hm3⟩ := hm
  obtain ⟨hpU, _, _, _, _, _, _, _, _, hp_mul⟩ := hpr
  have : IsProbabilityMeasure (sampleMeasure n) := isProbabilityMeasure_sampleMeasure hn3
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 0 < mParam n)
  have hm_gt1 : (1 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 1 < mParam n)
  have hlog_pos : 0 < Real.log (mParam n : ℝ) := Real.log_pos hm_gt1
  have : Nonempty (Fin (mParam n)) := ⟨⟨0, by omega⟩⟩
  let bad (v : Fin (mParam n)) : Set (SimpleGraph (Fin (mParam n))) :=
    {K | let _ := Classical.decRel K.Adj; 2 * pParam n * (mParam n : ℝ) ≤ (K.degree v : ℝ)}
  have hsub : (eventDR n)ᶜ ⊆ Sample.hR ⁻¹' ⋃ v : Fin (mParam n), bad v := by
    intro ω hω
    let _ := Classical.decRel ω.hR.Adj
    simp only [Set.mem_compl_iff, mem_eventDR, not_le] at hω
    obtain ⟨v, hv⟩ := ω.hR.exists_maximal_degree_vertex
    refine Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨v, ?_⟩)
    dsimp only [bad, Set.mem_ofPred_eq]
    rw [hv] at hω
    convert hω.le
  have hmeas_hR : Measurable (@Sample.hR n) := fun _ _ ↦ Set.toFinite _ |>.measurableSet
  have hpush : (sampleMeasure n).real (Sample.hR ⁻¹' ⋃ v : Fin (mParam n), bad v) =
      (G(Fin (mParam n), pUnit n)).real (⋃ v : Fin (mParam n), bad v) := by
    rw [measureReal_def, ← Measure.map_apply hmeas_hR (Set.toFinite _ |>.measurableSet),
      map_hR_sampleMeasure hn3 hp_mul.symm, ← measureReal_def]
  have hstep : (sampleMeasure n).real (eventDR n)ᶜ ≤
      (mParam n : ℝ) * Real.exp (-(pParam n * (mParam n : ℝ) / 3)) := by
    calc
      (sampleMeasure n).real (eventDR n)ᶜ
        ≤ (sampleMeasure n).real (Sample.hR ⁻¹' ⋃ v : Fin (mParam n), bad v) :=
            measureReal_mono hsub
      _ = (G(Fin (mParam n), pUnit n)).real (⋃ v : Fin (mParam n), bad v) := hpush
      _ ≤ ∑ v : Fin (mParam n), (G(Fin (mParam n), pUnit n)).real (bad v) :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : Fin (mParam n), Real.exp (-((pUnit n : ℝ) * (mParam n : ℝ) / 3)) :=
            Finset.sum_le_sum fun v _ ↦ by
              have hb := binomialRandom_real_degree_ge_le_exp (mParam n) (pUnit n) v
              simpa only [bad, hpU] using hb
      _ = (mParam n : ℝ) * Real.exp (-(pParam n * (mParam n : ℝ) / 3)) := by simp [hpU]
  have hpm_lb : 2 * Real.log (mParam n : ℝ) ≤ pParam n * (mParam n : ℝ) / 3 := by
    have hsqrt_pos : 0 < (mParam n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    have hmul_sqrt : (mParam n : ℝ) ^ (1 / 2 : ℝ) * (mParam n : ℝ) ^ (1 / 2 : ℝ) =
        (mParam n : ℝ) := by
      rw [← Real.rpow_add hm_pos]
      norm_num
    have hdiv : (Real.log (mParam n : ℝ)) ^ 3 / (mParam n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 6 := hlog3
    rw [div_le_iff₀ hsqrt_pos] at hdiv
    have hpm_eq : pParam n * (mParam n : ℝ) / 3 =
        (mParam n : ℝ) ^ (1 / 2 : ℝ) / (3 * (Real.log (mParam n : ℝ)) ^ 2) := by
      calc
        pParam n * (mParam n : ℝ) / 3
          = 1 / ((mParam n : ℝ) ^ (1 / 2 : ℝ) * (Real.log (mParam n : ℝ)) ^ 2) *
              ((mParam n : ℝ) ^ (1 / 2 : ℝ) * (mParam n : ℝ) ^ (1 / 2 : ℝ)) / 3 := by
              rw [pParam_def, hmul_sqrt]
        _ = (mParam n : ℝ) ^ (1 / 2 : ℝ) / (3 * (Real.log (mParam n : ℝ)) ^ 2) := by
              have hl_ne : Real.log (mParam n : ℝ) ≠ 0 := hlog_pos.ne'
              have hs_ne : (mParam n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := hsqrt_pos.ne'
              field_simp [hl_ne, hs_ne]
    rw [hpm_eq, le_div_iff₀ (by positivity)]
    have hpow3 : 2 * Real.log (mParam n : ℝ) * (3 * (Real.log (mParam n : ℝ)) ^ 2) =
        6 * (Real.log (mParam n : ℝ)) ^ 3 := by ring
    linarith
  have hexp_le : Real.exp (-(pParam n * (mParam n : ℝ) / 3)) ≤ ((mParam n : ℝ) ^ 2)⁻¹ := by
    calc
      Real.exp (-(pParam n * (mParam n : ℝ) / 3))
        ≤ Real.exp (-(2 * Real.log (mParam n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = ((mParam n : ℝ) ^ 2)⁻¹ := by
          rw [Real.exp_neg, show (2 : ℝ) * Real.log (mParam n : ℝ) =
            Real.log ((mParam n : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos hm_pos 2)]
  calc
    (sampleMeasure n).real (eventDR n)ᶜ
      ≤ (mParam n : ℝ) * Real.exp (-(pParam n * (mParam n : ℝ) / 3)) := hstep
    _ ≤ (mParam n : ℝ) * ((mParam n : ℝ) ^ 2)⁻¹ := by gcongr
    _ = (mParam n : ℝ)⁻¹ := by field_simp [hm_pos.ne']

/-- **Lemma `lem:easy chernoff` ($\mathcal{D}_R$)**: `P[(eventDR n)ᶜ] → 0` as `n → ∞`. -/
theorem tendsto_measureReal_compl_eventDR :
    Tendsto (fun n ↦ (sampleMeasure n).real (eventDR n)ᶜ) atTop (nhds 0) := by
  have ht_inv : Tendsto (fun n : ℕ ↦ (mParam n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_mParam_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_inv
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    eventually_measureReal_compl_eventDR_le

/-- Asymptotic bound for `(eventDB n)ᶜ`: eventually `(sampleMeasure n).real (eventDB n)ᶜ ≤
(mParam n : ℝ)⁻¹`. -/
lemma eventually_measureReal_compl_eventDB_le :
    ∀ᶠ n : ℕ in atTop, (sampleMeasure n).real (eventDB n)ᶜ ≤ (mParam n : ℝ)⁻¹ := by
  filter_upwards [eventually_measureReal_compl_eventDR_le, eventually_ge_atTop 3] with n hn hn3
  rwa [measureReal_compl_eventDB_eq hn3]

/-- **Lemma `lem:easy chernoff` ($\mathcal{D}_B$)**: `P[(eventDB n)ᶜ] → 0` as `n → ∞`. -/
theorem tendsto_measureReal_compl_eventDB :
    Tendsto (fun n ↦ (sampleMeasure n).real (eventDB n)ᶜ) atTop (nhds 0) := by
  refine tendsto_measureReal_compl_eventDR.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  exact (measureReal_compl_eventDB_eq hn3).symm

private lemma unifMapMeasure_real_fiber_ge_le_exp {n : ℕ} (hn : 3 ≤ n) (x : Fin (mParam n)) :
    (unifMapMeasure n).real {π : Fin n → Fin (mParam n) |
        2 * (n : ℝ) / (mParam n : ℝ) ≤
          ((Finset.univ.filter fun u : Fin n ↦ π u = x).card : ℝ)} ≤
      Real.exp (-(n : ℝ) / (3 * (mParam n : ℝ))) := by
  let Y : Fin n → (Fin n → Fin (mParam n)) → ℝ := fun u π ↦ if π u = x then (1 : ℝ) else 0
  have hY_indep : iIndepFun Y (unifMapMeasure n) :=
    (iIndepFun_eval_unifMapMeasure hn).comp (fun _ y ↦ if y = x then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete)
  have hY_meas : ∀ u ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y u) (unifMapMeasure n) :=
    fun u _ ↦
      ((Measurable.of_discrete (f := fun y : Fin (mParam n) ↦ if y = x then (1 : ℝ) else 0)).comp
        (measurable_pi_apply u)).aemeasurable
  have hY_01 : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ π ∂(unifMapMeasure n), Y u π ∈ Set.Icc (0 : ℝ) 1 := fun u _ ↦
    Filter.Eventually.of_forall fun π ↦ by dsimp only [Y]; split_ifs <;> norm_num
  have hY_sum : ∀ π : Fin n → Fin (mParam n),
      ∑ u : Fin n, Y u π = ((Finset.univ.filter fun u : Fin n ↦ π u = x).card : ℝ) := fun π ↦ by
    simp [Y, Finset.sum_boole]
  have hY_int : ∀ u : Fin n, ∫ π, Y u π ∂(unifMapMeasure n) = 1 / (mParam n : ℝ) := by
    intro u
    have hind_eq : Y u = ({π : Fin n → Fin (mParam n) | π u = x}).indicator
        (1 : (Fin n → Fin (mParam n)) → ℝ) := by
      ext π
      change (if π u = x then (1 : ℝ) else 0) =
        Set.indicator {π | π u = x} (1 : (Fin n → Fin (mParam n)) → ℝ) π
      rw [Set.indicator_apply]
      by_cases h : π u = x <;> simp [h]
    have hm_set : MeasurableSet {π : Fin n → Fin (mParam n) | π u = x} :=
      (MeasurableSet.singleton x).preimage (measurable_pi_apply u)
    rw [hind_eq, integral_indicator_one hm_set]
    exact unifMapMeasure_real_eval_eq hn u x
  have ht_le : 2 * (∑ u ∈ (Finset.univ : Finset (Fin n)), ∫ π, Y u π ∂(unifMapMeasure n)) ≤
      2 * (n : ℝ) / (mParam n : ℝ) := by
    simp only [hY_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    rfl
  have hset : {π : Fin n → Fin (mParam n) |
      2 * (n : ℝ) / (mParam n : ℝ) ≤
        ((Finset.univ.filter fun u : Fin n ↦ π u = x).card : ℝ)} =
      {π : Fin n → Fin (mParam n) |
        2 * (n : ℝ) / (mParam n : ℝ) ≤ ∑ u ∈ Finset.univ, Y u π} := by
    ext π
    simp only [Set.mem_ofPred_eq, hY_sum π]
  rw [hset]
  have hch := iIndepFun.measureReal_sum_ge_le_exp_div_six hY_indep hY_meas hY_01 ht_le
  have hexp : -(2 * (n : ℝ) / (mParam n : ℝ)) / 6 = -(n : ℝ) / (3 * (mParam n : ℝ)) := by ring
  rwa [hexp] at hch

/-- Asymptotic bound for `(eventFR n)ᶜ`: eventually `(sampleMeasure n).real (eventFR n)ᶜ ≤
(n : ℝ)⁻¹`. -/
lemma eventually_measureReal_compl_eventFR_le :
    ∀ᶠ n : ℕ in atTop, (sampleMeasure n).real (eventFR n)ᶜ ≤ (n : ℝ)⁻¹ := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_mParam_bounds, hlog_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop 3] with n hm hlog2 hn3
  obtain ⟨_, hm_ub, hm_le_n, hm3⟩ := hm
  have : IsProbabilityMeasure (sampleMeasure n) := isProbabilityMeasure_sampleMeasure hn3
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 0 < mParam n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let bad (x : Fin (mParam n)) : Set (Fin n → Fin (mParam n)) :=
    {π | 2 * (n : ℝ) / (mParam n : ℝ) ≤
      ((Finset.univ.filter fun u : Fin n ↦ π u = x).card : ℝ)}
  have hsub : (eventFR n)ᶜ ⊆ Sample.piR ⁻¹' ⋃ x : Fin (mParam n), bad x := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_eventFR, not_forall, not_le] at hω
    obtain ⟨x, hx⟩ := hω
    exact Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨x, hx.le⟩)
  have hmeas_piR : Measurable (@Sample.piR n) := fun _ _ ↦ Set.toFinite _ |>.measurableSet
  have hpush : (sampleMeasure n).real (Sample.piR ⁻¹' ⋃ x : Fin (mParam n), bad x) =
      (unifMapMeasure n).real (⋃ x : Fin (mParam n), bad x) := by
    rw [measureReal_def, ← Measure.map_apply hmeas_piR (Set.toFinite _ |>.measurableSet),
      map_piR_sampleMeasure hn3, ← measureReal_def]
  have hstep : (sampleMeasure n).real (eventFR n)ᶜ ≤
      (mParam n : ℝ) * Real.exp (-(n : ℝ) / (3 * (mParam n : ℝ))) := by
    calc
      (sampleMeasure n).real (eventFR n)ᶜ
        ≤ (sampleMeasure n).real (Sample.piR ⁻¹' ⋃ x : Fin (mParam n), bad x) :=
            measureReal_mono hsub
      _ = (unifMapMeasure n).real (⋃ x : Fin (mParam n), bad x) := hpush
      _ ≤ ∑ x : Fin (mParam n), (unifMapMeasure n).real (bad x) :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _x : Fin (mParam n), Real.exp (-(n : ℝ) / (3 * (mParam n : ℝ))) :=
            Finset.sum_le_sum fun x _ ↦ unifMapMeasure_real_fiber_ge_le_exp hn3 x
      _ = (mParam n : ℝ) * Real.exp (-(n : ℝ) / (3 * (mParam n : ℝ))) := by simp
  have hexp_arg : 2 * Real.log (n : ℝ) ≤ (n : ℝ) / (3 * (mParam n : ℝ)) := by
    have hpow8_pos : 0 < (Real.log (n : ℝ)) ^ 8 := pow_pos hlog_pos 8
    have h3m_le : 3 * (mParam n : ℝ) ≤ 6 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by
      calc
        3 * (mParam n : ℝ) ≤ 3 * (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8) := by linarith
        _ = 6 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by ring
    have hdiv1 : (Real.log (n : ℝ)) ^ 8 / 6 ≤ (n : ℝ) / (3 * (mParam n : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc
        (Real.log (n : ℝ)) ^ 8 * (3 * (mParam n : ℝ))
          ≤ (Real.log (n : ℝ)) ^ 8 * (6 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8) :=
              mul_le_mul_of_nonneg_left h3m_le hpow8_pos.le
        _ = (n : ℝ) * 6 := by field_simp [hpow8_pos.ne']
    have hpow7 : (12 : ℝ) ≤ (Real.log (n : ℝ)) ^ 7 := by
      have : (12 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hlog2 7)
    have hdiv2 : 2 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 8 / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      calc
        2 * Real.log (n : ℝ) * 6 = 12 * Real.log (n : ℝ) := by ring
        _ ≤ (Real.log (n : ℝ)) ^ 7 * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hpow7 hlog_pos.le
        _ = (Real.log (n : ℝ)) ^ 8 := by ring
    exact hdiv2.trans hdiv1
  have hexp_le : Real.exp (-(n : ℝ) / (3 * (mParam n : ℝ))) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    calc
      Real.exp (-(n : ℝ) / (3 * (mParam n : ℝ)))
        ≤ Real.exp (-(2 * Real.log (n : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            have : -(n : ℝ) / (3 * (mParam n : ℝ)) = -((n : ℝ) / (3 * (mParam n : ℝ))) := by ring
            linarith
      _ = ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (2 : ℕ)) by
            rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 2)]
  have hm_real_le : (mParam n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
  calc
    (sampleMeasure n).real (eventFR n)ᶜ
      ≤ (mParam n : ℝ) * Real.exp (-(n : ℝ) / (3 * (mParam n : ℝ))) := hstep
    _ ≤ (mParam n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by gcongr
    _ ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by gcongr
    _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']

/-- **Lemma `lem:easy chernoff` ($\mathcal{F}_R$)**: `P[(eventFR n)ᶜ] → 0` as `n → ∞`. -/
theorem tendsto_measureReal_compl_eventFR :
    Tendsto (fun n ↦ (sampleMeasure n).real (eventFR n)ᶜ) atTop (nhds 0) := by
  have ht_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_inv
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    eventually_measureReal_compl_eventFR_le

/-- Asymptotic bound for `(eventFB n)ᶜ`: eventually `(sampleMeasure n).real (eventFB n)ᶜ ≤
(n : ℝ)⁻¹`. -/
lemma eventually_measureReal_compl_eventFB_le :
    ∀ᶠ n : ℕ in atTop, (sampleMeasure n).real (eventFB n)ᶜ ≤ (n : ℝ)⁻¹ := by
  filter_upwards [eventually_measureReal_compl_eventFR_le, eventually_ge_atTop 3] with n hn hn3
  rwa [measureReal_compl_eventFB_eq hn3]

/-- **Lemma `lem:easy chernoff` ($\mathcal{F}_B$)**: `P[(eventFB n)ᶜ] → 0` as `n → ∞`. -/
theorem tendsto_measureReal_compl_eventFB :
    Tendsto (fun n ↦ (sampleMeasure n).real (eventFB n)ᶜ) atTop (nhds 0) := by
  refine tendsto_measureReal_compl_eventFR.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  exact (measureReal_compl_eventFB_eq hn3).symm

end EasyChernoff

/-! ### 4. Codegree Triangle Concentration (`lem:easy chernoff triangles`) -/

section EasyChernoffTriangles

private lemma binomialRandom_real_commonNeighbors_ge_le_exp
    (m : ℕ) (q : unitInterval) {u v : Fin m} (huv : u ≠ v)
    {t : ℝ} (ht : 2 * ((m : ℝ) * (q : ℝ) ^ 2) ≤ t) :
    (G(Fin m, q)).real {K : SimpleGraph (Fin m) |
        let _ := Classical.decRel K.Adj
        t ≤ ((Finset.univ.filter fun w : Fin m ↦ K.Adj u w ∧ K.Adj v w).card : ℝ)} ≤
      Real.exp (-t / 6) := by
  classical
  let ι := {w : Fin m // w ≠ u ∧ w ≠ v}
  let e₁ : ι → {e : Sym2 (Fin m) // ¬ e.IsDiag} := fun w ↦
    ⟨s(u, w.1), by simpa [Sym2.mk_isDiag_iff] using w.2.1.symm⟩
  let e₂ : ι → {e : Sym2 (Fin m) // ¬ e.IsDiag} := fun w ↦
    ⟨s(v, w.1), by simpa [Sym2.mk_isDiag_iff] using w.2.2.symm⟩
  let B : ι → Finset {e : Sym2 (Fin m) // ¬ e.IsDiag} := fun w ↦ {e₁ w, e₂ w}
  have he_ne_12 : ∀ {w₁ w₂ : ι}, e₁ w₁ ≠ e₂ w₂ := by
    intro w₁ w₂ heq
    have hval : s(u, w₁.1) = s(v, w₂.1) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv h1
    · exact w₁.2.2 h2
  have hB_disj : Pairwise fun w₁ w₂ ↦ Disjoint (B w₁) (B w₂) := by
    intro w₁ w₂ hw
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with heq | heq
    · have hval : s(u, w₁.1) = s(u, w₂.1) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hw (Subtype.ext h2)
      · exact w₂.2.1 h1.symm
    · exact he_ne_12 heq
    · exact he_ne_12 heq.symm
    · have hval : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hw (Subtype.ext h2)
      · exact w₂.2.2 h1.symm
  let Z : {e : Sym2 (Fin m) // ¬ e.IsDiag} → SimpleGraph (Fin m) → Bool :=
    fun e K ↦ graphToBoolEquiv (Fin m) K e
  have hZ_meas : ∀ e, Measurable (Z e) := fun e ↦
    (measurable_pi_apply e).comp (graphToBoolEquiv (Fin m)).measurable
  let f : ι → SimpleGraph (Fin m) → ℝ := fun w K ↦
    if Z (e₁ w) K && Z (e₂ w) K then (1 : ℝ) else 0
  have hf_block : ∀ w : ι, Measurable[TauCeti.Probability.blockSigma Z (B w)] (f w) := by
    intro w
    have hz₁ : Measurable[TauCeti.Probability.blockSigma Z (B w)] (Z (e₁ w)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hz₂ : Measurable[TauCeti.Probability.blockSigma Z (B w)] (Z (e₂ w)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact (Measurable.of_discrete
      (f := fun p : Bool × Bool ↦ if p.1 && p.2 then (1 : ℝ) else 0)).comp (hz₁.prodMk hz₂)
  have hf_indep : iIndepFun f G(Fin m, q) :=
    iIndepFun_disjointBlocks (iIndepFun_edgeIndicator_binomialRandom m q) hZ_meas hB_disj hf_block
  have hf_meas : ∀ w ∈ (Finset.univ : Finset ι), AEMeasurable (f w) G(Fin m, q) := fun w _ ↦
    ((Measurable.of_discrete (f := fun p : Bool × Bool ↦ if p.1 && p.2 then (1 : ℝ) else 0)).comp
      ((hZ_meas (e₁ w)).prodMk (hZ_meas (e₂ w)))).aemeasurable
  have hf_01 : ∀ w ∈ (Finset.univ : Finset ι),
      ∀ᵐ K ∂G(Fin m, q), f w K ∈ Set.Icc (0 : ℝ) 1 := fun w _ ↦
    Filter.Eventually.of_forall fun K ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hf_sum : ∀ K : SimpleGraph (Fin m),
      ∑ w : ι, f w K =
        ((Finset.univ.filter fun w : Fin m ↦ K.Adj u w ∧ K.Adj v w).card : ℝ) := by
    intro K
    have hbool : ∀ w : ι,
        (Z (e₁ w) K && Z (e₂ w) K = true) ↔ K.Adj u w.1 ∧ K.Adj v w.1 := fun w ↦ by
      simp [Z, e₁, e₂]
    have hfilt : (Finset.univ.filter fun w : ι ↦ Z (e₁ w) K && Z (e₂ w) K = true).card =
        (Finset.univ.filter fun w : Fin m ↦ K.Adj u w ∧ K.Adj v w).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbool w).mp (Finset.mem_filter.mp hw).2⟩
      · obtain ⟨hadj1, hadj2⟩ := (Finset.mem_filter.mp hw).2
        have hwne : w ≠ u ∧ w ≠ v := ⟨(K.ne_of_adj hadj1).symm, (K.ne_of_adj hadj2).symm⟩
        exact ⟨⟨w, hwne⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hbool ⟨w, hwne⟩).mpr ⟨hadj1, hadj2⟩⟩, rfl⟩
    have hsum : ∑ w : ι, f w K =
        ((Finset.univ.filter fun w : ι ↦ Z (e₁ w) K && Z (e₂ w) K = true).card : ℝ) := by
      simp [f, Finset.sum_boole]
    rw [hsum, hfilt]
  have hf_int : ∀ w : ι, ∫ K, f w K ∂G(Fin m, q) = (q : ℝ) ^ 2 := by
    intro w
    let Hw : SimpleGraph (Fin m) := SimpleGraph.fromEdgeSet {(e₁ w).1, (e₂ w).1}
    have hHw_edge : Hw.edgeSet = {(e₁ w).1, (e₂ w).1} := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Hw, mem_edgeSet, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, ?_⟩
      rintro (h | h)
      · exact ⟨Or.inl h, fun heq ↦ (e₁ w).2 (h ▸ (by simp [heq]))⟩
      · exact ⟨Or.inr h, fun heq ↦ (e₂ w).2 (h ▸ (by simp [heq]))⟩
    have hne_val : (e₁ w).1 ≠ (e₂ w).1 := fun h ↦ he_ne_12 (Subtype.ext h)
    have hHw_ncard : Hw.edgeSet.ncard = 2 := by rw [hHw_edge, Set.ncard_pair hne_val]
    have hHw_fin : Hw.edgeSet.Finite := by rw [hHw_edge]; exact Set.toFinite _
    have hmem_iff : ∀ K : SimpleGraph (Fin m),
        (Z (e₁ w) K && Z (e₂ w) K = true) ↔ Hw ≤ K := fun K ↦ by
      rw [← edgeSet_subset_edgeSet, hHw_edge, Set.pair_subset_iff]
      simp [Z, graphToBoolEquiv_apply_eq_true]
    have hind_eq : f w =
        ({K : SimpleGraph (Fin m) | Hw ≤ K}).indicator (1 : SimpleGraph (Fin m) → ℝ) := by
      ext K
      change (if Z (e₁ w) K && Z (e₂ w) K then (1 : ℝ) else 0) =
        Set.indicator {K | Hw ≤ K} (1 : SimpleGraph (Fin m) → ℝ) K
      rw [Set.indicator_apply]
      by_cases h : Hw ≤ K
      · have htrue : (Z (e₁ w) K && Z (e₂ w) K) = true := (hmem_iff K).mpr h
        simp [htrue, h]
      · have hfalse : (Z (e₁ w) K && Z (e₂ w) K) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ h ((hmem_iff K).mp ht)
        simp [hfalse, h]
    rw [hind_eq, integral_indicator_one (Set.toFinite _).measurableSet,
      binomialRandom_real_le q hHw_fin, hHw_ncard]
  have ht_le : 2 * (∑ w ∈ (Finset.univ : Finset ι), ∫ K, f w K ∂G(Fin m, q)) ≤ t := by
    have hsum_int : ∑ w ∈ (Finset.univ : Finset ι), ∫ K, f w K ∂G(Fin m, q) ≤
        (m : ℝ) * (q : ℝ) ^ 2 := by
      simp only [hf_int, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card ι : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Fintype.card_subtype_le fun w : Fin m ↦ w ≠ u ∧ w ≠ v).trans
          (by simp [Fintype.card_fin])
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    linarith
  have hset : {K : SimpleGraph (Fin m) |
        let _ := Classical.decRel K.Adj
        t ≤ ((Finset.univ.filter fun w : Fin m ↦ K.Adj u w ∧ K.Adj v w).card : ℝ)} =
      {K : SimpleGraph (Fin m) | t ≤ ∑ w ∈ Finset.univ, f w K} := by
    ext K
    simp only [Set.mem_ofPred_eq]
    convert Iff.rfl using 2
    exact hf_sum K
  rw [hset]
  exact iIndepFun.measureReal_sum_ge_le_exp_div_six hf_indep hf_meas hf_01 ht_le

/-- Asymptotic bound for `(eventTR n)ᶜ`: eventually `(sampleMeasure n).real (eventTR n)ᶜ ≤
(mParam n : ℝ)⁻¹`. -/
lemma eventually_measureReal_compl_eventTR_le :
    ∀ᶠ n : ℕ in atTop, (sampleMeasure n).real (eventTR n)ᶜ ≤ (mParam n : ℝ)⁻¹ := by
  classical
  filter_upwards [eventually_mParam_bounds, eventually_probParams,
    eventually_ge_atTop 3] with n hm hpr hn3
  obtain ⟨_, _, _, hm3⟩ := hm
  obtain ⟨_, hqsU, _, _, _, _, _, _, _, _⟩ := hpr
  have : IsProbabilityMeasure (sampleMeasure n) := isProbabilityMeasure_sampleMeasure hn3
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 0 < mParam n)
  have hm_gt1 : (1 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 1 < mParam n)
  have hlog_ge1 : 1 ≤ Real.log (mParam n : ℝ) := by
    have hlog3 : 1 ≤ Real.log 3 := by
      have hexp1 : Real.exp 1 < 3 := by
        have h16 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        have hexp16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
          rw [Real.exp_neg] at h16
          calc
            Real.exp (1 / 6 : ℝ) = (Real.exp (1 / 6 : ℝ))⁻¹⁻¹ := (inv_inv _).symm
            _ ≤ (5 / 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
            _ = 6 / 5 := by norm_num
        calc
          Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (6 / 5 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hexp16 6
          _ < 3 := by norm_num
      exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1).le
    exact hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm3))
  have hqs_sq : (qStarUnit n : ℝ) ^ 2 = (mParam n : ℝ)⁻¹ := by
    rw [hqsU, qStarParam_def, Real.rpow_neg hm_pos.le, inv_pow,
      ← Real.rpow_natCast ((mParam n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hm_pos.le]
    norm_num
  have ht_ge : 2 * ((mParam n : ℝ) * (qStarUnit n : ℝ) ^ 2) ≤ 20 * Real.log (mParam n : ℝ) := by
    rw [hqs_sq, mul_inv_cancel₀ hm_pos.ne']
    linarith
  let PairIdx := {p : Fin (mParam n) × Fin (mParam n) // p.1 ≠ p.2}
  let bad (p : PairIdx) : Set (SimpleGraph (Fin (mParam n))) :=
    {K | let _ := Classical.decRel K.Adj
      20 * Real.log (mParam n : ℝ) ≤
        ((Finset.univ.filter fun w : Fin (mParam n) ↦ K.Adj p.1.1 w ∧ K.Adj p.1.2 w).card : ℝ)}
  have hsub : (eventTR n)ᶜ ⊆ Sample.hStarR ⁻¹' ⋃ p : PairIdx, bad p := by
    intro ω hω
    let _ := Classical.decRel ω.hStarR.Adj
    simp only [Set.mem_compl_iff, mem_eventTR, not_forall, not_le] at hω
    obtain ⟨u, v, huv_adj, hlt⟩ := hω
    refine Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨⟨(u, v), ω.hStarR.ne_of_adj huv_adj⟩, ?_⟩)
    dsimp only [bad, Set.mem_ofPred_eq]
    convert hlt.le
  have hmeas_hStarR : Measurable (@Sample.hStarR n) := fun _ _ ↦ Set.toFinite _ |>.measurableSet
  have hpush : (sampleMeasure n).real (Sample.hStarR ⁻¹' ⋃ p : PairIdx, bad p) =
      (G(Fin (mParam n), qStarUnit n)).real (⋃ p : PairIdx, bad p) := by
    rw [measureReal_def, ← Measure.map_apply hmeas_hStarR (Set.toFinite _ |>.measurableSet),
      map_hStarR_sampleMeasure hn3, ← measureReal_def]
  have hexp_le : Real.exp (-(20 * Real.log (mParam n : ℝ)) / 6) ≤ ((mParam n : ℝ) ^ 3)⁻¹ := by
    calc
      Real.exp (-(20 * Real.log (mParam n : ℝ)) / 6)
        ≤ Real.exp (-(3 * Real.log (mParam n : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            linarith [Real.log_nonneg hm_gt1.le]
      _ = ((mParam n : ℝ) ^ 3)⁻¹ := by
          rw [Real.exp_neg, show (3 : ℝ) * Real.log (mParam n : ℝ) =
            Real.log ((mParam n : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos hm_pos 3)]
  have hcard_le : (Fintype.card PairIdx : ℝ) ≤ (mParam n : ℝ) ^ 2 := by
    have hle : Fintype.card PairIdx ≤ Fintype.card (Fin (mParam n) × Fin (mParam n)) :=
      Fintype.card_subtype_le _
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
    exact_mod_cast hle
  calc
    (sampleMeasure n).real (eventTR n)ᶜ
      ≤ (sampleMeasure n).real (Sample.hStarR ⁻¹' ⋃ p : PairIdx, bad p) := measureReal_mono hsub
    _ = (G(Fin (mParam n), qStarUnit n)).real (⋃ p : PairIdx, bad p) := hpush
    _ ≤ ∑ p : PairIdx, (G(Fin (mParam n), qStarUnit n)).real (bad p) :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : PairIdx, Real.exp (-(20 * Real.log (mParam n : ℝ)) / 6) :=
          Finset.sum_le_sum fun p _ ↦
            binomialRandom_real_commonNeighbors_ge_le_exp (mParam n) (qStarUnit n) p.2 ht_ge
    _ = (Fintype.card PairIdx : ℝ) * Real.exp (-(20 * Real.log (mParam n : ℝ)) / 6) := by simp
    _ ≤ (mParam n : ℝ) ^ 2 * ((mParam n : ℝ) ^ 3)⁻¹ := by gcongr
    _ = (mParam n : ℝ)⁻¹ := by field_simp [hm_pos.ne']

/-- **Lemma `lem:easy chernoff triangles` ($\mathcal{T}_R$)**: `P[(eventTR n)ᶜ] → 0` as `n → ∞`.
-/
theorem tendsto_measureReal_compl_eventTR :
    Tendsto (fun n ↦ (sampleMeasure n).real (eventTR n)ᶜ) atTop (nhds 0) := by
  have ht_inv : Tendsto (fun n : ℕ ↦ (mParam n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_mParam_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_inv
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    eventually_measureReal_compl_eventTR_le

/-- Asymptotic bound for `(eventTB n)ᶜ`: eventually `(sampleMeasure n).real (eventTB n)ᶜ ≤
(mParam n : ℝ)⁻¹`. -/
lemma eventually_measureReal_compl_eventTB_le :
    ∀ᶠ n : ℕ in atTop, (sampleMeasure n).real (eventTB n)ᶜ ≤ (mParam n : ℝ)⁻¹ := by
  filter_upwards [eventually_measureReal_compl_eventTR_le, eventually_ge_atTop 3] with n hn hn3
  rwa [measureReal_compl_eventTB_eq hn3]

/-- **Lemma `lem:easy chernoff triangles` ($\mathcal{T}_B$)**: `P[(eventTB n)ᶜ] → 0` as `n → ∞`.
-/
theorem tendsto_measureReal_compl_eventTB :
    Tendsto (fun n ↦ (sampleMeasure n).real (eventTB n)ᶜ) atTop (nhds 0) := by
  refine tendsto_measureReal_compl_eventTR.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  exact (measureReal_compl_eventTB_eq hn3).symm

end EasyChernoffTriangles

end Papers.arxiv_2512_20392
