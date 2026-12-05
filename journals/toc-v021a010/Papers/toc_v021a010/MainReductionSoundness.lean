module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.MainReductionSoundnessCore
public import Papers.toc_v021a010.MainReductionSoundnessAux

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2b): Soundness of the Main Reduction (Lemma 5.1)

This module completes Section 5 of Khot–Minzer–Safra (`toc-v021a010`), proving **Lemma 5.1**
(`mainReduction_soundness_value_ge`): under `SideConditionHypothesis`, any `(j, δ)`-coloring of
`mainReductionGraph k ℓ F` yields strategies for the `k`-fold repeated smooth Equation-vs-Variable
projection game `G_{β, q}^{⊗ k}` winning with probability at least `δ * α * C ^ 2 / (2560 * j)`.

## Main results

* `Papers.«toc-v021a010».mainReduction_soundness_value_ge`: **Lemma 5.1**.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Cslib.Probability.PMF (iid pi uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Section 5.1–5.3: Prover strategies and Lemma 5.1 -/

private theorem paritySem_of_zmod2_sum (z0 z1 z2 : ZMod 2) (b : Bool)
    (h : z0 + z1 + z2 = if b then 1 else 0) :
    CSP.paritySem b [decide (z0 = 1), decide (z1 = 1), decide (z2 = 1)] = true := by
  revert h
  fin_cases z0 <;> fin_cases z1 <;> fin_cases z2 <;> cases b <;> decide

private theorem abs_toOuterMeasure_sub_le_dist {α : Type*} [Fintype α]
    (p q : PMF α) (s : Set α) :
    |(p.toOuterMeasure s).toReal - (q.toOuterMeasure s).toReal| ≤ dist p q := by
  classical
  let score : α → ℝ := fun a => if a ∈ s then 1 / 2 else -(1 / 2)
  have hbound : ∀ a, |score a| ≤ 1 / 2 := fun a => by
    dsimp only [score]; split_ifs <;> norm_num
  have hrew (μ : PMF α) : ∑ a, (μ a).toReal * score a = (μ.toOuterMeasure s).toReal - 1 / 2 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum1 : ∑ a, (μ a).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
    have hpt (a : α) : (μ a).toReal * score a =
        (if a ∈ s then (μ a).toReal else 0) - (μ a).toReal / 2 := by
      dsimp only [score]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div, hsum1]
  have h := Cslib.Probability.PMF.abs_sum_mul_sub_le p q score hbound
  rw [hrew p, hrew q] at h
  simpa [sub_sub_sub_cancel_right] using h

/-- Convert a local functional `g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2` respecting `stdSideCondition`
into an assignment `Fin k → Fin 3 → Bool` satisfying every equation `U i`! -/
private theorem satisfiesEq_of_globalRespects {F : CSP Bool ℕ} {k : ℕ}
    (U : Fin k → Fin F.length) (g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2)
    (hg : GlobalRespectsSideCondition (stdSideCondition k fun i => F[(U i).1].rel) g)
    (i : Fin k) :
    satisfiesEq (U i) (fun r : Fin 3 =>
      decide (g (Pi.single (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))) 1) = 1)) := by
  have hsum_vec : stdSideVec k i = ∑ r : Fin 3,
      Pi.single (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))) (1 : ZMod 2) := by
    funext idx
    simp only [Finset.sum_apply, Pi.single_apply, stdSideVec_apply]
    set p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
    by_cases hpi : p.1 = i
    · rw [ite_eq_left hpi, Finset.sum_eq_single p.2]
      · have heq : idx = Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, p.2)) := by
          rw [← hpi]
          simp only [p, Prod.mk.eta, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
        simp [heq]
      · intro r _ hne
        rw [ite_eq_right]; intro heq
        apply hne
        have := congrArg (fun z => (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) z)).2) heq
        simpa [p] using this.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hpi]
      symm; apply Finset.sum_eq_zero; intro r _
      rw [ite_eq_right]; intro heq
      apply hpi
      have := congrArg (fun z => (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) z)).1) heq
      simpa [p] using this
  have hgi : g (stdSideVec k i) = if F[(U i).1].rel then 1 else 0 := hg i
  rw [hsum_vec, map_sum, Fin.sum_univ_three] at hgi
  exact paritySem_of_zmod2_sum _ _ _ _ hgi

private noncomputable def inducedS {F : CSP Bool ℕ} {k ℓ : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U) :
    Finset (SideGrassmannVertex (3 * k) k ℓ (stdSideCondition k fun i => F[(U i).1].rel)) :=
  @Finset.filter _ (fun W => encodeMainVertex hU W ∈ X) (fun _ => Classical.propDecidable _)
    (@Finset.univ _ (Fintype.ofFinite _))

private noncomputable def inducedF {F : CSP Bool ℕ} {k ℓ : ℕ}
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ)))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (W : SideGrassmannVertex (3 * k) k ℓ (stdSideCondition k fun i => F[(U i).1].rel)) :
    Finset (W.1 →ₗ[ZMod 2] ZMod 2) :=
  @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
    (colorToLocalLin (fun i => F[(U i).1].rel) W) (A (encodeMainVertex hU W))

/-- Any dense legitimate block `Block[U]` induces a valid `(j, δ / 2)`-assignment respecting
`stdSideCondition k (rhs U)`. -/
private theorem induced_isGrassmannJDAssignmentWithSide {F : CSP Bool ℕ}
    (hreg : IsRegularThreeLin 5 F) {k ℓ j : ℕ} {δ : ℝ}
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hAcard : ∀ u ∈ X, (A u).card = j)
    (hAsat : ∀ e ∈ (mainReductionGraph k ℓ F).edges,
      ∀ (hu : e.src < (mainReductionGraph k ℓ F).vertices)
        (hv : e.dst < (mainReductionGraph k ℓ F).vertices),
        (⟨e.src, hu⟩ : Fin _) ∈ X → (⟨e.dst, hv⟩ : Fin _) ∈ X →
        (IsDToDRel 2 e.constraint →
          ∃ a ∈ A ⟨e.src, hu⟩, ∃ b ∈ A ⟨e.dst, hv⟩, e.constraint a b = true) ∧
        (IsDToDRel 1 e.constraint →
          ∀ a b, e.constraint a b = true → (a ∈ A ⟨e.src, hu⟩ ↔ b ∈ A ⟨e.dst, hv⟩)))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (hdens : δ / 2 ≤ density (inducedS X hU)) :
    IsGrassmannJDAssignmentWithSide (stdSideCondition k fun i => F[(U i).1].rel) ℓ j (δ / 2)
      (inducedS X hU) (inducedF A hU) := by
  classical
  refine ⟨hdens, ?_, ?_⟩
  · intro W hW
    have hvX : encodeMainVertex hU W ∈ X := (Finset.mem_filter.1 hW).2
    have hinj : Function.Injective (colorToLocalLin (fun i => F[(U i).1].rel) W) := by
      intro c₁ c₂ h
      have hb := colorToLocalLin_bijective (fun i => F[(U i).1].rel) W
      obtain ⟨c₀, _, hu⟩ := hb.2 _ (hb.1 c₁)
      exact (hu c₁ rfl).trans (hu c₂ h.symm).symm
    have hF_eq : inducedF A hU W =
        (A (encodeMainVertex hU W)).image (colorToLocalLin (fun i => F[(U i).1].rel) W) := by
      ext φ; simp [inducedF]
    refine ⟨by rw [hF_eq, Finset.card_image_of_injective _ hinj, hAcard _ hvX], ?_⟩
    intro a ha
    rw [hF_eq] at ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ha
    intro i
    exact (colorToLocalLin_bijective (fun i => F[(U i).1].rel) W).1 c i _
  · intro W₁ hW₁ W₂ hW₂ hadj
    have hv₁X : encodeMainVertex hU W₁ ∈ X := (Finset.mem_filter.1 hW₁).2
    have hv₂X : encodeMainVertex hU W₂ ∈ X := (Finset.mem_filter.1 hW₂).2
    have hdim_sup : Module.finrank (ZMod 2) ↥(W₁.1 ⊔ W₂.1) = ℓ + k + 1 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₁.1 W₂.1
      have h1 : Module.finrank (ZMod 2) ↥(W₁.1 ⊓ W₂.1) + 1 = ℓ + k := hadj
      rw [W₁.2.2, W₂.2.2] at hmod; omega
    have hW₁_ge : stdSideSpace k ≤ W₁.1 := W₁.2.1
    have hdimA : Module.finrank (ZMod 2)
        ↥(W₁.1.map (embedU hreg.1 U) ⊔ sideSpaceU hreg.1 U) = ℓ + k := by
      rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU, ← Submodule.map_sup,
        sup_eq_left.2 hW₁_ge, finrank_map_of_injective (embedU_injective hreg.1 hU), W₁.2.2]
    have hdimZ : Module.finrank (ZMod 2)
        ↥(W₁.1.map (embedU hreg.1 U) ⊔ W₂.1.map (embedU hreg.1 U)) = ℓ + k + 1 := by
      rw [← Submodule.map_sup, finrank_map_of_injective (embedU_injective hreg.1 hU), hdim_sup]
    have h2eq : Module.finrank (ZMod 2)
        ↥(W₁.1.map (embedU hreg.1 U) ⊔ sideSpaceU hreg.1 U) + 1 =
        Module.finrank (ZMod 2)
          ↥(W₁.1.map (embedU hreg.1 U) ⊔ W₂.1.map (embedU hreg.1 U)) := by
      omega
    set v₁ := encodeMainVertex hU W₁
    set v₂ := encodeMainVertex hU W₂
    have hd₁ : decodeMainVertex v₁ = (⟨U, hU⟩, W₁) := decodeMainVertex_encodeMainVertex hU W₁
    have hd₂ : decodeMainVertex v₂ = (⟨U, hU⟩, W₂) := decodeMainVertex_encodeMainVertex hU W₂
    let e : Edge (Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool) :=
      ⟨v₁.1, v₂.1, fun c₁ c₂ =>
        @decide (MainConstraintRel hreg.1 hU hU W₁ W₂ c₁ c₂) (Classical.propDecidable _)⟩
    have he_mem : e ∈ (mainReductionGraph k ℓ F).edges := by
      rw [mem_mainReductionGraph_edges_iff hreg]
      refine ⟨v₁.2, v₂.2, ?_, ?_⟩
      · dsimp only [e]; rw [Fin.eta, Fin.eta, hd₁, hd₂]; exact Or.inr h2eq
      · dsimp only [e]; rw [Fin.eta, Fin.eta, hd₁, hd₂]
    have h2to2 : IsDToDRel 2 e.constraint :=
      (mainConstraintRel_isDToD hreg hU hU W₁ W₂).2 h2eq
    obtain ⟨c₁, hc₁, c₂, hc₂, hrel⟩ :=
      (hAsat e he_mem v₁.2 v₂.2 (by simpa using hv₁X) (by simpa using hv₂X)).1 h2to2
    simp only [e, decide_eq_true_eq] at hrel
    obtain ⟨βf, hβ1', hβ2'⟩ := hrel
    have hF1_eq : inducedF A hU W₁ =
        (A (encodeMainVertex hU W₁)).image (colorToLocalLin (fun i => F[(U i).1].rel) W₁) := by
      ext φ; simp [inducedF]
    have hF2_eq : inducedF A hU W₂ =
        (A (encodeMainVertex hU W₂)).image (colorToLocalLin (fun i => F[(U i).1].rel) W₂) := by
      ext φ; simp [inducedF]
    refine ⟨colorToLocalLin (fun i => F[(U i).1].rel) W₁ c₁,
      hF1_eq ▸ Finset.mem_image.2 ⟨c₁, by simpa using hc₁, rfl⟩,
      colorToLocalLin (fun i => F[(U i).1].rel) W₂ c₂,
      hF2_eq ▸ Finset.mem_image.2 ⟨c₂, by simpa using hc₂, rfl⟩, fun x hx1 hx2 => ?_⟩
    have h1 := hβ1' (embedU hreg.1 U x) ⟨x, hx1, rfl⟩
    have h2 := hβ2' (embedU hreg.1 U x) ⟨x, hx2, rfl⟩
    have heq_amb : colorToAmbientLin hreg.1 hU W₁ c₁ ⟨embedU hreg.1 U x, ⟨x, hx1, rfl⟩⟩ =
        colorToAmbientLin hreg.1 hU W₂ c₂ ⟨embedU hreg.1 U x, ⟨x, hx2, rfl⟩⟩ :=
      h1.symm.trans h2
    rwa [colorToAmbientLin_embedU_apply hreg.1 hU W₁ c₁ ⟨x, hx1⟩,
      colorToAmbientLin_embedU_apply hreg.1 hU W₂ c₂ ⟨x, hx2⟩] at heq_amb

/-- Step 1 of Lemma 5.1: at least a `δ / 4` fraction of `k`-tuples `U : Fin k → Fin F.length`
are legitimate and have induced block density `≥ δ / 2`. -/
private theorem card_goodU_ge {F : CSP Bool ℕ} (hF : F ≠ []) (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓk : ℓ ≤ k) (hFlen : 450 * k ^ 2 ≤ F.length) {δ : ℝ} (hδ0 : 0 < δ)
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (hXdens : δ * ((mainReductionGraph k ℓ F).vertices : ℝ) ≤ (X.card : ℝ))
    [DecidablePred fun U : Fin k → Fin F.length =>
      ∃ hU : IsLegitimate F U, δ / 2 ≤ density (inducedS X hU)] :
    (δ / 4) * ((F.length : ℝ) ^ k) ≤
      ((Finset.univ.filter fun U : Fin k → Fin F.length =>
        ∃ hU : IsLegitimate F U, δ / 2 ≤ density (inducedS X hU)).card : ℝ) := by
  classical
  set leg := legitimateTuples k F
  set blocks := blockVerticesList k ℓ
  set B := blocks.length
  have hB_pos : 0 < B := blockVerticesList_length_pos (by omega)
  set goodU := Finset.univ.filter fun U : Fin k → Fin F.length =>
    ∃ hU : IsLegitimate F U, δ / 2 ≤ density (inducedS X hU)
  have hleg_card : leg.length =
      (Finset.univ.filter fun U : Fin k → Fin F.length => IsLegitimate F U).card := by
    rw [← List.toFinset_card_of_nodup (legitimateTuples_nodup k F)]
    refine Finset.card_bij (fun U hU => fun i =>
        ⟨U i, (mem_legitimateTuples_iff.1 (List.mem_toFinset.1 hU)).choose i⟩) ?_ ?_ ?_
    · intro U hU
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_legitimateTuples_iff.1 (List.mem_toFinset.1 hU)).choose_spec⟩
    · intro U₁ _ U₂ _ h; funext i; exact congrArg Fin.val (congrFun h i)
    · intro U hU
      refine ⟨fun i => (U i).1, List.mem_toFinset.2 (mem_legitimateTuples_iff.2
        ⟨fun i => (U i).2, (Finset.mem_filter.1 hU).2⟩), funext fun i => Fin.ext rfl⟩
  have hleg_ge_half : (F.length : ℝ) ^ k ≤ 2 * (leg.length : ℝ) := by
    have hnonleg := card_nonLegitimate_le hF hreg k
    have htot : (Finset.univ.filter fun U : Fin k → Fin F.length => IsLegitimate F U).card +
        (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ IsLegitimate F U).card =
        F.length ^ k := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hnat : F.length ^ k ≤ 2 * leg.length := by
      rw [hleg_card]
      have hpow : F.length ^ k = F.length * F.length ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      have hbad2 : 2 * (225 * k ^ 2 * F.length ^ (k - 1)) ≤ F.length ^ k := by
        rw [hpow]
        calc 2 * (225 * k ^ 2 * F.length ^ (k - 1)) = (450 * k ^ 2) * F.length ^ (k - 1) := by ring
          _ ≤ F.length * F.length ^ (k - 1) := Nat.mul_le_mul_right _ hFlen
      omega
    exact_mod_cast hnat
  set allLeg := Finset.univ.filter fun U : Fin k → Fin F.length => IsLegitimate F U
  have hX_sum : (X.card : ℝ) = ∑ U ∈ allLeg,
      if hU : IsLegitimate F U then ((inducedS X hU).card : ℝ) else 0 := by
    have hnat : X.card = ∑ U ∈ allLeg, if hU : IsLegitimate F U then (inducedS X hU).card else 0 :=
      by
      let encSide {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
          (W : SideGrassmannVertex (3 * k) k ℓ (stdSideCondition k fun i => F[(U i).1].rel)) :
          Fin (mainReductionGraph k ℓ F).vertices :=
        encodeMainVertex hU ⟨W.1, W.2.1, W.2.2⟩
      have hpart : X = allLeg.biUnion fun U =>
          if hU : IsLegitimate F U then (inducedS X hU).image (encSide hU) else ∅ := by
        ext v
        simp only [Finset.mem_biUnion, allLeg, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv
          set d := decodeMainVertex v
          refine ⟨d.1.1, d.1.2, ?_⟩
          rw [dite_eq_left d.1.2, Finset.mem_image]
          have henc : encodeMainVertex d.1.2 d.2 = v := by
            have h1 := decodeMainVertex_encodeMainVertex d.1.2 d.2
            have hdiv : (encodeMainVertex d.1.2 d.2).1 / B = v.1 / B := by
              have hUeq : (decodeMainVertex (encodeMainVertex d.1.2 d.2)).1.1 = d.1.1 :=
                congrArg (fun p => p.1.1) h1
              have hi1 : (encodeMainVertex d.1.2 d.2).1 / B < leg.length :=
                (Nat.div_lt_iff_lt_mul hB_pos).2 (encodeMainVertex d.1.2 d.2).2
              have hi2 : v.1 / B < leg.length := (Nat.div_lt_iff_lt_mul hB_pos).2 v.2
              have hraw : leg[(encodeMainVertex d.1.2 d.2).1 / B]'hi1 = leg[v.1 / B]'hi2 := by
                funext i; exact congrArg Fin.val (congrFun hUeq i)
              exact (List.Nodup.getElem_inj_iff (legitimateTuples_nodup k F)).1 hraw
            have hmod : (encodeMainVertex d.1.2 d.2).1 % B = v.1 % B := by
              have hSeq : (decodeMainVertex (encodeMainVertex d.1.2 d.2)).2 = d.2 :=
                congrArg Prod.snd h1
              exact (List.Nodup.getElem_inj_iff (blockVerticesList_nodup k ℓ)).1 hSeq
            apply Fin.ext
            rw [← Nat.div_add_mod (encodeMainVertex d.1.2 d.2).1 B, ← Nat.div_add_mod v.1 B,
              hdiv, hmod]
          refine ⟨⟨d.2.1, d.2.2.1, d.2.2.2⟩, ?_, henc⟩
          simp only [inducedS, Finset.mem_filter, Finset.mem_univ, true_and]
          exact henc.symm ▸ hv
        · rintro ⟨U, hU, hv⟩
          rw [dite_eq_left hU, Finset.mem_image] at hv
          obtain ⟨W, hW, rfl⟩ := hv
          exact (Finset.mem_filter.1 hW).2
      have hdisj : (allLeg : Set (Fin k → Fin F.length)).PairwiseDisjoint
          (fun U => if hU : IsLegitimate F U then (inducedS X hU).image (encSide hU) else ∅) := by
        intro U₁ hU₁ U₂ hU₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 : IsLegitimate F U₁ := (Finset.mem_filter.1 hU₁).2
        have h2 : IsLegitimate F U₂ := (Finset.mem_filter.1 hU₂).2
        rw [dite_eq_left h1, Finset.mem_image] at hv1
        rw [dite_eq_left h2, Finset.mem_image] at hv2
        obtain ⟨W₁, _, rfl⟩ := hv1
        obtain ⟨W₂, _, heq⟩ := hv2
        have := congrArg (fun v => (decodeMainVertex v).1.1) heq
        simp only [encSide, decodeMainVertex_encodeMainVertex] at this
        exact hne this.symm
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hlegU : IsLegitimate F U := (Finset.mem_filter.1 hU).2
      simp only [hlegU, ↓reduceDIte]
      exact Finset.card_image_of_injective _ fun W₁ W₂ h => by
        have := congrArg (fun v => (decodeMainVertex v).2.1) h
        simp only [encSide, decodeMainVertex_encodeMainVertex] at this
        exact Subtype.ext this
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp
  have hB_card : (Fintype.card (BlockVertex k ℓ) : ℝ) = (B : ℝ) := by
    rw [← blockVerticesList_length]
  have hB_card_U (U : Fin k → Fin F.length) :
      (Fintype.card (SideGrassmannVertex (3 * k) k ℓ
        (stdSideCondition k fun i => F[(U i).1].rel)) : ℝ) = (B : ℝ) := by
    let e : SideGrassmannVertex (3 * k) k ℓ (stdSideCondition k fun i => F[(U i).1].rel) ≃
        BlockVertex k ℓ :=
      { toFun := fun W => ⟨W.1, W.2.1, W.2.2⟩
        invFun := fun W => ⟨W.1, W.2.1, W.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, hB_card]
  have hsum_ub : (X.card : ℝ) ≤
      (goodU.card : ℝ) * (B : ℝ) + (δ / 2) * (leg.length : ℝ) * (B : ℝ) := by
    rw [hX_sum]
    have hsub_good : goodU ⊆ allLeg := fun U hU =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hU).2.choose⟩
    rw [← Finset.sum_sdiff hsub_good]
    have h1 : ∑ U ∈ goodU, (if hU : IsLegitimate F U then ((inducedS X hU).card : ℝ) else 0) ≤
        (goodU.card : ℝ) * (B : ℝ) := by
      calc _ ≤ ∑ _U ∈ goodU, (B : ℝ) := Finset.sum_le_sum fun U _ => by
            split_ifs with hU
            · rw [← hB_card_U U]; exact_mod_cast Finset.card_le_univ (inducedS X hU)
            · positivity
        _ = (goodU.card : ℝ) * (B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ U ∈ allLeg \ goodU,
          (if hU : IsLegitimate F U then ((inducedS X hU).card : ℝ) else 0) ≤
        (δ / 2) * (leg.length : ℝ) * (B : ℝ) := by
      calc _ ≤ ∑ _U ∈ allLeg \ goodU, (δ / 2) * (B : ℝ) := Finset.sum_le_sum fun U hU => by
            have hlegU : IsLegitimate F U := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hU).1).2
            have hnot : ¬ (δ / 2 ≤ density (inducedS X hlegU)) := fun hd =>
              (Finset.mem_sdiff.1 hU).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlegU, hd⟩)
            rw [dite_eq_left hlegU]
            push Not at hnot
            rw [density_eq_card_div, hB_card_U U] at hnot
            exact ((div_lt_iff₀ (Nat.cast_pos.2 hB_pos)).1 hnot).le
        _ = ((allLeg \ goodU).card : ℝ) * ((δ / 2) * (B : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (leg.length : ℝ) * ((δ / 2) * (B : ℝ)) := by
            have hle : (allLeg \ goodU).card ≤ leg.length := by
              rw [hleg_card]; exact Finset.card_le_card Finset.sdiff_subset
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
        _ = (δ / 2) * (leg.length : ℝ) * (B : ℝ) := by ring
    linarith
  have hX_lb : δ * (leg.length : ℝ) * (B : ℝ) ≤ (X.card : ℝ) := by
    simpa [mainReductionGraph_vertices, Nat.cast_mul, mul_assoc] using hXdens
  have hgood_ge_half : (δ / 2) * (leg.length : ℝ) ≤ (goodU.card : ℝ) := by
    have hBpos_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB_pos
    nlinarith
  nlinarith

/-- Prover 1's deterministic strategy for Lemma 5.1. -/
private noncomputable def prover1Strat {F : CSP Bool ℕ} {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))) (C : ℝ)
    (x : Fin k → OuterLargeQ F q) : Fin k → Fin 3 → Bool :=
  let U : Fin k → Fin F.length := fun i => (x i).1
  let sc := stdSideCondition k fun i => F[(U i).1].rel
  let adv := localAdvOfX x
  @dite _ _ (Classical.propDecidable _)
    (fun hU : IsLegitimate F U =>
      let Q := Submodule.span (ZMod 2) (Set.range adv)
      @dite _ _ (Classical.propDecidable _)
        (fun hg : ∃ g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2,
            GlobalRespectsSideCondition sc g ∧
              C ≤ sideZoomAgreement sc Q (inducedS X hU) (inducedF A hU) g =>
          let g := hg.choose
          fun i r =>
            decide (g (Pi.single (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))) 1) = 1))
        (fun _ => fun _ _ => false))
    (fun _ => fun _ _ => false)

@[instance_reducible]
private noncomputable def smallDualFintype {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k q : ℕ}
    (y : Fin k → OuterSmallQ F q) : Fintype (smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2) :=
  let _ : Finite (smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Fintype.ofFinite _

private noncomputable def prover2CandList {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))) (C : ℝ)
    (y : Fin k → OuterSmallQ F q) : List (smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2) :=
  (@Finset.filter (smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2)
    (fun h => C / 8 ≤ smallZoomAgreement h3 X A y h)
    (fun _ => Classical.propDecidable _) (@Finset.univ _ (smallDualFintype h3 y))).toList

/-- Prover 2's family of strategies indexed by `r : Fin (⌊16 j / C⌋₊ + 1)`. -/
private noncomputable def prover2Strat {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q j : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))) (C : ℝ)
    (r : Fin (Nat.floor (16 * (j : ℝ) / C) + 1))
    (y : Fin k → OuterSmallQ F q) : Fin k → OuterSmallA :=
  let h := (prover2CandList h3 X A C y).getD r.1 0
  fun i => match hy : y i with
    | Sum.inl (e, _) =>
      Sum.inl fun pos =>
        have hmem : (Pi.single (eqVar h3 e pos) (1 : ZMod 2) : AmbientSpace F) ∈
            smallVarSpace h3 y := by
          intro v hv; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
          apply hv; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
          rw [hy]; exact Finset.mem_image.2 ⟨pos, Finset.mem_univ _, heq.symm⟩
        decide (h ⟨Pi.single (eqVar h3 e pos) 1, hmem⟩ = 1)
    | Sum.inr (v, _) =>
      have hmem : (Pi.single v (1 : ZMod 2) : AmbientSpace F) ∈ smallVarSpace h3 y := by
        intro w hw; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
        apply hw; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
        rw [hy]; exact Finset.mem_singleton.2 heq
      Sum.inr (decide (h ⟨Pi.single v 1, hmem⟩ = 1))

/-- Local agreement fraction of `g` inside `{L : Q ≤ L ≤ maskSubspace mask}`. -/
private noncomputable def localAgreeFrac {F : CSP Bool ℕ} {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ)))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2) (mask : Fin k → Option (Fin 3)) : ℝ :=
  let sc := stdSideCondition k fun i => F[(U i).1].rel
  (({L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ |
      Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧
        ∃ W : SideGrassmannVertex (3 * k) k ℓ sc,
          W.1 = L.1 ⊔ sc.subspace ∧ W ∈ inducedS X hU ∧
            g.domRestrict W.1 ∈ inducedF A hU W}).ncard : ℝ) /
    (({L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ |
      Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask}).ncard : ℝ)

private theorem localAgreeFrac_eq_card_div {F : CSP Bool ℕ} {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ)))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2) (mask : Fin k → Option (Fin 3))
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
      Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧
        ∃ W : SideGrassmannVertex (3 * k) k ℓ (stdSideCondition k fun i => F[(U i).1].rel),
          W.1 = L.1 ⊔ (stdSideCondition k fun i => F[(U i).1].rel).subspace ∧
            W ∈ inducedS X hU ∧ g.domRestrict W.1 ∈ inducedF A hU W]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
      Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask] :
    localAgreeFrac X A hU Q g mask =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
          Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧
            ∃ W : SideGrassmannVertex (3 * k) k ℓ (stdSideCondition k fun i => F[(U i).1].rel),
              W.1 = L.1 ⊔ (stdSideCondition k fun i => F[(U i).1].rel).subspace ∧
                W ∈ inducedS X hU ∧ g.domRestrict W.1 ∈ inducedF A hU W).card : ℝ) /
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
          Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask).card : ℝ) := by
  simp only [localAgreeFrac, ← Set.ncard_coe_finset, Finset.coe_filter,
    Finset.mem_univ, true_and]

/-- Canonical linear equivalence `maskSubspace mask ≃ₗ smallVarSpace (yOfMaskAdv U mask adv)`. -/
private noncomputable def maskToSmallEquiv {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k q : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (mask : Fin k → Option (Fin 3)) (adv : Fin q → maskSubspace mask) :
    maskSubspace mask ≃ₗ[ZMod 2] smallVarSpace h3 (yOfMaskAdv h3 U mask adv) :=
  let hC := compatibleSmallU_yOfMaskAdv h3 hU mask adv
  (LinearEquiv.ofEq _ _ (congrArg maskSubspace (maskOfCompat_yOfMaskAdv h3 hU mask adv).symm)).trans
    (embedUCompatEquiv h3 hC)

private theorem maskToSmallEquiv_apply {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k q : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (mask : Fin k → Option (Fin 3)) (adv : Fin q → maskSubspace mask)
    (w : maskSubspace mask) :
    (maskToSmallEquiv h3 hU mask adv w).1 = embedU h3 U w.1 := by
  dsimp only [maskToSmallEquiv, LinearEquiv.trans_apply]
  exact embedUCompatEquiv_apply h3 (compatibleSmallU_yOfMaskAdv h3 hU mask adv) _

private theorem smallAmbQ_eq_map_and_finrank {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k q : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (mask : Fin k → Option (Fin 3)) (hQW : Q.1 ≤ maskSubspace mask)
    (adv : Fin q → maskSubspace mask)
    (hspan : Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q.1) :
    (Q.1.comap (maskSubspace mask).subtype).map (maskToSmallEquiv h3 hU mask adv).toLinearMap =
      smallAmbQ h3 (yOfMaskAdv h3 U mask adv) ∧
    Module.finrank (ZMod 2) (smallAmbQ h3 (yOfMaskAdv h3 U mask adv)) = q := by
  let eV := maskToSmallEquiv h3 hU mask adv
  have heV_apply (w : maskSubspace mask) : (eV w).1 = embedU h3 U w.1 :=
    maskToSmallEquiv_apply h3 hU mask adv w
  have hQ_map : (Q.1.comap (maskSubspace mask).subtype).map eV.toLinearMap =
      smallAmbQ h3 (yOfMaskAdv h3 U mask adv) := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_comap, smallAmbQ_eq_span,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨w, hwQ, rfl⟩
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hwQ
      obtain ⟨c, hc⟩ := hwQ
      refine ⟨c, Subtype.ext ?_⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul, LinearEquiv.coe_toLinearMap]
      rw [heV_apply]
      simp_rw [smallAmbAdv_yOfMaskAdv h3 mask adv, ← map_smul, ← map_sum]
      exact congrArg (embedU h3 U) hc
    · rintro ⟨c, hc⟩
      refine ⟨∑ t : Fin q, c t • adv t, ?_, Subtype.ext ?_⟩
      · rw [← hspan, Submodule.mem_span_range_iff_exists_fun]
        exact ⟨c, by simp⟩
      · have hval := congrArg Subtype.val hc
        change (eV (∑ t : Fin q, c t • adv t)).1 = v.1
        rw [heV_apply]
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
        simp_rw [← smallAmbAdv_yOfMaskAdv h3 mask adv]
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hval
  refine ⟨hQ_map, ?_⟩
  rw [← hQ_map, finrank_map_of_injective eV.injective,
    ← finrank_map_of_injective (Submodule.injective_subtype (maskSubspace mask)),
    map_comap_subtype_eq_self hQW, Q.2]

/-- Step 2a-i: local agreement fraction inside `{Q ≤ L ≤ W_mask}` is bounded by
`smallZoomAgreement` of the transported functional `hAmb` on `yOfMaskAdv U mask adv`. -/
private theorem localAgreeFrac_le_smallZoomAgreement {F : CSP Bool ℕ}
    (hreg : IsRegularThreeLin 5 F) {k ℓ q j : ℕ} (hℓk : ℓ ≤ k)
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hAcard : ∀ u ∈ X, (A u).card = j)
    (hAsat : ∀ e ∈ (mainReductionGraph k ℓ F).edges,
      ∀ (hu : e.src < (mainReductionGraph k ℓ F).vertices)
        (hv : e.dst < (mainReductionGraph k ℓ F).vertices),
        (⟨e.src, hu⟩ : Fin _) ∈ X → (⟨e.dst, hv⟩ : Fin _) ∈ X →
        (IsDToDRel 2 e.constraint →
          ∃ a ∈ A ⟨e.src, hu⟩, ∃ b ∈ A ⟨e.dst, hv⟩, e.constraint a b = true) ∧
        (IsDToDRel 1 e.constraint →
          ∀ a b, e.constraint a b = true → (a ∈ A ⟨e.src, hu⟩ ↔ b ∈ A ⟨e.dst, hv⟩)))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (gQ : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2)
    (mask : Fin k → Option (Fin 3)) (hQW : Q.1 ≤ maskSubspace mask)
    (adv : Fin q → maskSubspace mask)
    (hspan : Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q.1) :
    have h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup := hreg.1
    localAgreeFrac X A hU Q gQ mask ≤
      smallZoomAgreement h3 X A (yOfMaskAdv h3 U mask adv)
        ((gQ.comp (maskSubspace mask).subtype).comp
          (maskToSmallEquiv h3 hU mask adv).symm.toLinearMap) := by
  classical
  intro h3
  let rhs : Fin k → Bool := fun i => (F[(U i).1]'(U i).2).rel
  set sc := stdSideCondition k rhs
  set y := yOfMaskAdv h3 U mask adv
  have hC := compatibleSmallU_yOfMaskAdv h3 hU mask adv
  let eV := maskToSmallEquiv h3 hU mask adv
  have heV_apply (w : maskSubspace mask) : (eV w).1 = embedU h3 U w.1 :=
    maskToSmallEquiv_apply h3 hU mask adv w
  let hAmb : smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2 :=
    (gQ.comp (maskSubspace mask).subtype).comp eV.symm.toLinearMap
  have hQ_map : (Q.1.comap (maskSubspace mask).subtype).map eV.toLinearMap = smallAmbQ h3 y :=
    (smallAmbQ_eq_map_and_finrank h3 hU Q mask hQW adv hspan).1
  rw [localAgreeFrac_eq_card_div, smallZoomAgreement_eq_card_div]
  let mapL (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) (hLW : L.1 ≤ maskSubspace mask) :
      GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ :=
    ⟨(L.1.comap (maskSubspace mask).subtype).map eV.toLinearMap, by
      rw [finrank_map_of_injective eV.injective,
        ← finrank_map_of_injective (Submodule.injective_subtype (maskSubspace mask)),
        map_comap_subtype_eq_self hLW, L.2]⟩
  have hden_eq : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
        Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask).card =
      (Finset.univ.filter fun M : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ =>
        smallAmbQ h3 y ≤ M.1).card := by
    refine Finset.card_bij (fun L hL => mapL L (Finset.mem_filter.1 hL).2.2) ?_ ?_ ?_
    · intro L hL
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← hQ_map]
      exact Submodule.map_mono (Submodule.comap_mono (Finset.mem_filter.1 hL).2.1)
    · intro L₁ hL₁ L₂ hL₂ h
      apply Subtype.ext
      have hm := Submodule.map_injective_of_injective eV.injective (congrArg Subtype.val h)
      rw [← map_comap_subtype_eq_self (Finset.mem_filter.1 hL₁).2.2,
        ← map_comap_subtype_eq_self (Finset.mem_filter.1 hL₂).2.2, hm]
    · intro M hM
      let Lsub : Submodule (ZMod 2) (F2Vec (3 * k)) :=
        (M.1.map eV.symm.toLinearMap).map (maskSubspace mask).subtype
      have hLdim : Module.finrank (ZMod 2) Lsub = ℓ := by
        rw [finrank_map_of_injective (Submodule.injective_subtype _),
          finrank_map_of_injective eV.symm.injective, M.2]
      have hLle : Lsub ≤ maskSubspace mask := Submodule.map_subtype_le _ _
      have hQL : Q.1 ≤ Lsub := by
        have h1 := (Finset.mem_filter.1 hM).2
        rw [← hQ_map] at h1
        have h3' : Q.1.comap (maskSubspace mask).subtype ≤ M.1.map eV.symm.toLinearMap := by
          intro w hw
          exact ⟨eV w, h1 ⟨w, hw, rfl⟩, eV.symm_apply_apply w⟩
        rw [← map_comap_subtype_eq_self hQW]
        exact Submodule.map_mono h3'
      refine ⟨⟨Lsub, hLdim⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQL, hLle⟩, Subtype.ext ?_⟩
      dsimp only [mapL, Lsub]
      rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _)]
      ext z
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hzu⟩ => by rw [← hzu, eV.apply_symm_apply]; exact hu,
        fun hz => ⟨eV.symm z, ⟨z, hz, rfl⟩, eV.apply_symm_apply z⟩⟩
  have hM_ne : Nonempty (GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ) :=
    Fintype.card_pos_iff.1
      (card_grassmannVertex_pos (hℓk.trans (le_finrank_smallVarSpace h3 hC)))
  have hnum_le : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
        Q.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧
          ∃ W : SideGrassmannVertex (3 * k) k ℓ sc,
            W.1 = L.1 ⊔ sc.subspace ∧ W ∈ inducedS X hU ∧
              gQ.domRestrict W.1 ∈ inducedF A hU W).card ≤
      (Finset.univ.filter fun M : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ =>
        smallAmbQ h3 y ≤ M.1 ∧ M ∈ smallProverS h3 X y ∧
          hAmb.domRestrict M.1 ∈ smallProverF h3 X A y M).card := by
    refine Finset.card_le_card_of_injOn
      (fun L => if h : L.1 ≤ maskSubspace mask then mapL L h else Classical.choice hM_ne) ?_ ?_
    · intro L hL
      obtain ⟨hQL, hLW, W, hW_eq, hW_in, hgW_in⟩ := (Finset.mem_filter.1 hL).2
      dsimp only
      rw [dite_eq_left hLW]
      set M := mapL L hLW
      have hQM : smallAmbQ h3 y ≤ M.1 := by
        rw [← hQ_map]; exact Submodule.map_mono (Submodule.comap_mono hQL)
      have hdisj_loc : Disjoint L.1 (stdSideSpace k) := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.1 (stdSideSpace k)
        have hW' : W.1 = L.1 ⊔ stdSideSpace k := hW_eq
        rw [← hW', W.2.2, L.2, finrank_stdSideSpace] at hmod
        have h0 : Module.finrank (ZMod 2) ↥(L.1 ⊓ stdSideSpace k) = 0 := by omega
        exact disjoint_iff.2 (Submodule.finrank_eq_zero.1 h0)
      have hM_map : M.1.map (smallVarSpace h3 y).subtype = L.1.map (embedU h3 U) := by
        ext z; simp only [M, mapL, Submodule.mem_map, Submodule.mem_comap]
        constructor
        · rintro ⟨_, ⟨w, hwL, rfl⟩, rfl⟩
          exact ⟨w.1, hwL, (heV_apply w).symm⟩
        · rintro ⟨w, hwL, rfl⟩
          exact ⟨eV ⟨w, hLW hwL⟩, ⟨⟨w, hLW hwL⟩, hwL, rfl⟩, heV_apply ⟨w, hLW hwL⟩⟩
      have hdisj_M : Disjoint (M.1.map (smallVarSpace h3 y).subtype)
          (smallSideSpace h3 y) := by
        rw [hM_map, ← smallVarSpace_inf_sideSpaceU_eq h3 hC]
        refine Disjoint.mono_right inf_le_right ?_
        rw [← map_stdSideSpace_eq_sideSpaceU h3 hU, Submodule.disjoint_def]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have hab' := embedU_injective h3 hU hab.symm
        have ha0 : a = 0 := Submodule.disjoint_def.1 hdisj_loc a ha (hab' ▸ hb)
        simp [ha0]
      let Wblk : BlockVertex k ℓ := ⟨W.1, W.2.1, W.2.2⟩
      have hW_eq_blk : blockVertexOfSmallL h3 hC M hdisj_M = Wblk := by
        apply Subtype.ext
        apply Submodule.map_injective_of_injective (embedU_injective h3 hU)
        rw [map_blockVertexOfSmallL h3 hC M hdisj_M, hM_map,
          ← map_stdSideSpace_eq_sideSpaceU h3 hU, ← Submodule.map_sup,
          ← show Wblk.1 = L.1 ⊔ stdSideSpace k from hW_eq]
      have hM_inX : encodeMainVertex hU (blockVertexOfSmallL h3 hC M hdisj_M) ∈ X := by
        rw [hW_eq_blk]; exact (Finset.mem_filter.1 hW_in).2
      obtain ⟨hMS, hMF⟩ := smallProverF_eq_of_compat hreg ⟨hAcard, hAsat⟩ hC M hdisj_M hM_inX
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hQM, hMS, ?_⟩
      rw [hMF, Finset.mem_image]
      simp only [inducedF, Finset.mem_image] at hgW_in
      obtain ⟨c, hcA, hc_eq⟩ := hgW_in
      refine ⟨c, by rwa [hW_eq_blk], ?_⟩
      apply LinearMap.ext; intro ⟨u, huM⟩
      have ⟨w, hwL, hwu⟩ := huM
      have hwW : w.1 ∈ Wblk.1 := hW_eq ▸ Submodule.mem_sup_left hwL
      have h1 : (colorToAmbientLin h3 hU Wblk c) ⟨embedU h3 U w.1, ⟨w.1, hwW, rfl⟩⟩ =
          (colorToLocalLin rhs Wblk c) ⟨w.1, hwW⟩ :=
        colorToAmbientLin_embedU_apply h3 hU Wblk c ⟨w.1, hwW⟩
      have h2 : (colorToLocalLin rhs Wblk c) ⟨w.1, hwW⟩ = gQ w.1 :=
        congrArg (fun f : Wblk.1 →ₗ[ZMod 2] ZMod 2 => f ⟨w.1, hwW⟩) hc_eq
      have hu_val : u.1 = embedU h3 U w.1 := by rw [← hwu]; exact heV_apply w
      have h3' : restrictColorToSmallL h3 hC M hdisj_M c ⟨u, huM⟩ = gQ w.1 := by
        have hu_mem : u.1 ∈ (blockVertexOfSmallL h3 hC M hdisj_M).1.map (embedU h3 U) := by
          rw [map_blockVertexOfSmallL h3 hC M hdisj_M]
          exact Submodule.mem_sup_left ⟨u, huM, rfl⟩
        rw [restrictColorToSmallL_apply h3 hC M hdisj_M c ⟨u, huM⟩ hu_mem]
        have hsubst : ∀ (W' : BlockVertex k ℓ) (hEq : W' = Wblk)
            (hu' : u.1 ∈ W'.1.map (embedU h3 U)),
            colorToAmbientLin h3 hU W' c ⟨u.1, hu'⟩ = gQ w.1 := by
          rintro _ rfl hu'
          have hpt : (⟨u.1, hu'⟩ : ↥(Wblk.1.map (embedU h3 U))) =
              ⟨embedU h3 U w.1, ⟨w.1, hwW, rfl⟩⟩ := Subtype.ext hu_val
          rw [hpt, h1, h2]
        exact hsubst _ hW_eq_blk hu_mem
      have h4 : (hAmb.domRestrict M.1) ⟨u, huM⟩ = gQ w.1 := by
        dsimp only [hAmb, LinearMap.domRestrict_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        rw [← hwu, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]; rfl
      exact h3'.trans h4.symm
    · intro L₁ hL₁ L₂ hL₂ h
      have h1 := (Finset.mem_filter.1 hL₁).2.2.1
      have h2 := (Finset.mem_filter.1 hL₂).2.2.1
      dsimp only at h
      rw [dite_eq_left h1, dite_eq_left h2] at h
      apply Subtype.ext
      have hm := Submodule.map_injective_of_injective eV.injective (congrArg Subtype.val h)
      rw [← map_comap_subtype_eq_self h1, ← map_comap_subtype_eq_self h2, hm]
  rw [hden_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum_le) (Nat.cast_nonneg _)

/-- Step 2a (Core acceptance lemma): if `Q ≤ W_mask`, `adv` spans `Q`, `gQ` is Prover 1's chosen
functional on `Q`, and `C / 8 ≤ localAgreeFrac`, then some index `r` makes Prover 1 and Prover 2
accept on `(xOfMaskAdv U adv, yOfMaskAdv U mask adv)`. -/
private theorem exists_winning_r_of_localAgreeFrac {F : CSP Bool ℕ} (hF : F ≠ [])
    (hreg : IsRegularThreeLin 5 F) {k ℓ q j : ℕ} (hj : 1 ≤ j) (hqℓ : q ≤ ℓ) (hℓk : ℓ ≤ k)
    {β C : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hC0 : 0 < C)
    (hBlin : 128 * (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) ≤ C ^ 2)
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hAcard : ∀ u ∈ X, (A u).card = j)
    (hAsat : ∀ e ∈ (mainReductionGraph k ℓ F).edges,
      ∀ (hu : e.src < (mainReductionGraph k ℓ F).vertices)
        (hv : e.dst < (mainReductionGraph k ℓ F).vertices),
        (⟨e.src, hu⟩ : Fin _) ∈ X → (⟨e.dst, hv⟩ : Fin _) ∈ X →
        (IsDToDRel 2 e.constraint →
          ∃ a ∈ A ⟨e.src, hu⟩, ∃ b ∈ A ⟨e.dst, hv⟩, e.constraint a b = true) ∧
        (IsDToDRel 1 e.constraint →
          ∀ a b, e.constraint a b = true → (a ∈ A ⟨e.src, hu⟩ ↔ b ∈ A ⟨e.dst, hv⟩)))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (hg_ex : ∃ g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2,
      GlobalRespectsSideCondition (stdSideCondition k fun i => F[(U i).1].rel) g ∧
        C ≤ sideZoomAgreement (stdSideCondition k fun i => F[(U i).1].rel) Q.1
          (inducedS X hU) (inducedF A hU) g)
    (mask : Fin k → Option (Fin 3)) (hQW : Q.1 ≤ maskSubspace mask)
    (adv : Fin q → maskSubspace mask)
    (hspan : Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q.1)
    (ha_ge : C / 8 ≤ localAgreeFrac X A hU Q hg_ex.choose mask) :
    ∃ r : Fin (Nat.floor (16 * (j : ℝ) / C) + 1),
      ((smoothAdviceGame F hF hreg.1 β hβ0 hβ1 q).pow k).accepts
        (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
        (prover1Strat X A C (xOfMaskAdv U adv))
        (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv)) := by
  classical
  have h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup := hreg.1
  set sc := stdSideCondition k fun i => F[(U i).1].rel
  set gQ := hg_ex.choose
  have hgQ_resp : GlobalRespectsSideCondition sc gQ := hg_ex.choose_spec.1
  set x := xOfMaskAdv U adv
  set y := yOfMaskAdv h3 U mask adv
  have hC := compatibleSmallU_yOfMaskAdv h3 hU mask adv
  let eV := maskToSmallEquiv h3 hU mask adv
  have heV_apply (w : maskSubspace mask) : (eV w).1 = embedU h3 U w.1 :=
    maskToSmallEquiv_apply h3 hU mask adv w
  let hAmb : smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2 :=
    (gQ.comp (maskSubspace mask).subtype).comp eV.symm.toLinearMap
  have hQ_dim : Module.finrank (ZMod 2) (smallAmbQ h3 y) = q :=
    (smallAmbQ_eq_map_and_finrank h3 hU Q mask hQW adv hspan).2
  have hagree_le : localAgreeFrac X A hU Q gQ mask ≤ smallZoomAgreement h3 X A y hAmb :=
    localAgreeFrac_le_smallZoomAgreement hreg hℓk hAcard hAsat hU Q gQ mask hQW adv hspan
  let _ := smallDualFintype hreg.1 y
  have hhAmb_mem : hAmb ∈ prover2CandList hreg.1 X A C y := by
    dsimp only [prover2CandList]
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ha_ge.trans hagree_le⟩
  set M_list : ℕ := Nat.floor (16 * (j : ℝ) / C) + 1
  have hlen_lt : (prover2CandList hreg.1 X A C y).length < M_list := by
    have hbl := card_smallZoomAgreement_ge_le hreg.1 hj hAcard y hQ_dim hqℓ
      (hℓk.trans (le_finrank_smallVarSpace hreg.1 hC)) (show 0 < C / 8 by positivity)
      (by nlinarith)
    have hden_ge : C ^ 2 / 128 ≤ (C / 8) ^ 2 - (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) := by
      linarith
    have hle16 : ((prover2CandList hreg.1 X A C y).length : ℝ) ≤ 16 * (j : ℝ) / C := by
      dsimp only [prover2CandList]
      rw [Finset.length_toList]
      refine hbl.trans ?_
      rw [div_le_div_iff₀ (by linarith [sq_pos_of_pos hC0]) hC0]
      have h1 : (j : ℝ) * (C / 8) * C = 16 * (j : ℝ) * (C ^ 2 / 128) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hlt_floor : ((prover2CandList hreg.1 X A C y).length : ℝ) < (M_list : ℝ) := by
      dsimp only [M_list]; push_cast
      exact lt_of_le_of_lt hle16 (Nat.lt_floor_add_one _)
    exact_mod_cast hlt_floor
  let idx := (prover2CandList hreg.1 X A C y).idxOf hAmb
  have hidx_lt : idx < M_list := lt_trans (List.idxOf_lt_length_iff.2 hhAmb_mem) hlen_lt
  refine ⟨⟨idx, hidx_lt⟩, fun i => ?_⟩
  have hha_eq : prover1Strat X A C x = fun i' r' =>
      decide (gQ (Pi.single (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i', r'))) 1) = 1) := by
    have hQeq : Submodule.span (ZMod 2) (Set.range (localAdvOfX (xOfMaskAdv U adv))) = Q.1 := by
      rw [show localAdvOfX (xOfMaskAdv U adv) = fun t => (adv t).1 from
        funext (localAdvOfX_xOfMaskAdv U adv)]
      exact hspan
    dsimp only [prover1Strat, x]
    simp_rw [hQeq]
    split_ifs with h1 h2
    · rfl
    · exact absurd hg_ex h2
    · exact absurd hU h1
  have hget_h : (prover2CandList hreg.1 X A C y).getD idx 0 = hAmb := by
    dsimp only [idx]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hhAmb_mem), Option.getD_some]
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 hhAmb_mem)
  rw [hha_eq]
  obtain hm | ⟨r₀, hm⟩ : mask i = none ∨ ∃ r₀, mask i = some r₀ := by cases mask i <;> simp
  · have hyi : y i = Sum.inl (U i, fun t r =>
        (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r)))) := by
      dsimp only [y]; rw [yOfMaskAdv_apply, hm]
    have h2 : prover2Strat hreg.1 X A C ⟨idx, hidx_lt⟩ y i = Sum.inl fun pos =>
        decide (hAmb ⟨Pi.single (eqVar hreg.1 (U i) pos) 1, by
          intro v hv; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
          apply hv; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
          rw [hyi]; exact Finset.mem_image.2 ⟨pos, Finset.mem_univ _, heq.symm⟩⟩ = 1) := by
      dsimp only [prover2Strat]
      rw [hget_h]
      split
      · rename_i e' a' hy'
        rcases Prod.mk.inj (Sum.inl.inj (hy'.symm.trans hyi)) with ⟨rfl, rfl⟩
        rfl
      · rename_i v' a' hy'
        exact nomatch (hy'.symm.trans hyi)
    change (smoothAdviceGame F hF hreg.1 β hβ0 hβ1 q).accepts (xOfMaskAdv U adv i) (y i) _ _
    rw [hyi, h2, smoothAdviceGame_accepts_inl]
    refine ⟨satisfiesEq_of_globalRespects U gQ hgQ_resp i, rfl,
      congrArg Sum.inl (funext fun pos => ?_)⟩
    congr 2
    have he_single : eV ⟨Pi.single (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, pos))) 1, by
        intro idx' hf; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
        rw [heq] at hf; simp [maskKeeps_eq, hm] at hf⟩ =
        ⟨Pi.single (eqVar hreg.1 (U i) pos) 1, by
          intro v hv; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
          apply hv; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
          simp only [yOfMaskAdv_apply, hm]
          exact Finset.mem_image.2 ⟨pos, Finset.mem_univ _, heq.symm⟩⟩ := by
      apply Subtype.ext; funext v
      rw [heV_apply]
      simp only [embedU_apply, Pi.single_apply]
      rw [Finset.sum_eq_single (i, pos)]
      · simp [eq_comm]
      · intro p _ hne
        have hne' : Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv p) ≠
            Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, pos)) := fun h =>
          hne (finProdFinEquiv.injective (Fin.cast_injective _ h))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsymm := eV.symm_apply_eq.2 he_single.symm
    change gQ (eV.symm _).1 = gQ _
    rw [hsymm]
  · have hyi : y i = Sum.inr (eqVar hreg.1 (U i) r₀, fun t =>
        (adv t).1 (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r₀)))) := by
      dsimp only [y]; rw [yOfMaskAdv_apply, hm]
    have h2 : prover2Strat hreg.1 X A C ⟨idx, hidx_lt⟩ y i = Sum.inr
        (decide (hAmb ⟨Pi.single (eqVar hreg.1 (U i) r₀) 1, by
          intro v hv; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
          apply hv; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
          rw [hyi]; exact Finset.mem_singleton.2 heq⟩ = 1)) := by
      dsimp only [prover2Strat]
      rw [hget_h]
      split
      · rename_i e' a' hy'
        exact nomatch (hy'.symm.trans hyi)
      · rename_i v' a' hy'
        rcases Prod.mk.inj (Sum.inr.inj (hy'.symm.trans hyi)) with ⟨rfl, rfl⟩
        rfl
    change (smoothAdviceGame F hF hreg.1 β hβ0 hβ1 q).accepts (xOfMaskAdv U adv i) (y i) _ _
    rw [hyi, h2, smoothAdviceGame_accepts_inr]
    refine ⟨satisfiesEq_of_globalRespects U gQ hgQ_resp i, r₀, rfl, congrArg Sum.inr ?_⟩
    congr 2
    have he_single : eV ⟨Pi.single (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r₀))) 1, by
        intro idx' hf; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
        rw [heq] at hf; simp [maskKeeps_eq, hm] at hf⟩ =
        ⟨Pi.single (eqVar hreg.1 (U i) r₀) 1, by
          intro v hv; simp only [Pi.single_apply]; rw [ite_eq_right]; intro heq
          apply hv; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
          simp only [yOfMaskAdv_apply, hm]
          exact Finset.mem_singleton.2 heq⟩ := by
      apply Subtype.ext; funext v
      rw [heV_apply]
      simp only [embedU_apply, Pi.single_apply]
      rw [Finset.sum_eq_single (i, r₀)]
      · simp [eq_comm]
      · intro p _ hne
        have hne' : Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv p) ≠
            Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r₀)) := fun h =>
          hne (finProdFinEquiv.injective (Fin.cast_injective _ h))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsymm := eV.symm_apply_eq.2 he_single.symm
    change gQ (eV.symm _).1 = gQ _
    rw [hsymm]

/-- Step 2 of Lemma 5.1: for every good legitimate tuple `U`, summing conditional winning
probabilities over `r : Fin M_list` yields at least `α_val * C / 32`. -/
private theorem goodU_sum_win_ge {F : CSP Bool ℕ} (hF : F ≠ []) (hreg : IsRegularThreeLin 5 F)
    {k ℓ q j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hq1k : q + 1 ≤ k) (hqℓ : q ≤ ℓ) (hℓk : ℓ ≤ k)
    {β δ C α_val : ℝ} (hβ0 : 0 < β) (hβℓ : (2 : ℝ) ^ ℓ * β ≤ 1 / 8)
    (hβ1 : β ≤ 1) (hβlt1 : β < 1) (hC0 : 0 < C)
    (hBlin : 128 * (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) ≤ C ^ 2)
    (hSmoothFrac : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ α_val / 4)
    (hSmoothErr : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (ℓ + 5) ≤ C / 4)
    (hCovQ : β * Real.sqrt k * (2 : ℝ) ^ (q + 4) ≤ α_val / 4)
    (hSC : ∀ (sc : SideCondition (3 * k) k)
      (S : Finset (SideGrassmannVertex (3 * k) k ℓ sc))
      (Ftab : ∀ W : SideGrassmannVertex (3 * k) k ℓ sc, Finset (W.1 →ₗ[ZMod 2] ZMod 2)),
      IsGrassmannJDAssignmentWithSide sc ℓ j (δ / 2) S Ftab →
      α_val ≤ setDensity {Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q |
        ∃ g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2,
          GlobalRespectsSideCondition sc g ∧ C ≤ sideZoomAgreement sc Q.1 S Ftab g})
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hAcard : ∀ u ∈ X, (A u).card = j)
    (hAsat : ∀ e ∈ (mainReductionGraph k ℓ F).edges,
      ∀ (hu : e.src < (mainReductionGraph k ℓ F).vertices)
        (hv : e.dst < (mainReductionGraph k ℓ F).vertices),
        (⟨e.src, hu⟩ : Fin _) ∈ X → (⟨e.dst, hv⟩ : Fin _) ∈ X →
        (IsDToDRel 2 e.constraint →
          ∃ a ∈ A ⟨e.src, hu⟩, ∃ b ∈ A ⟨e.dst, hv⟩, e.constraint a b = true) ∧
        (IsDToDRel 1 e.constraint →
          ∀ a b, e.constraint a b = true → (a ∈ A ⟨e.src, hu⟩ ↔ b ∈ A ⟨e.dst, hv⟩)))
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (hUdens : δ / 2 ≤ density (inducedS X hU))
    [∀ mask : Fin k → Option (Fin 3), Fintype (maskSubspace mask)]
    [∀ (r : Fin (Nat.floor (16 * (j : ℝ) / C) + 1)) (mask : Fin k → Option (Fin 3)),
      DecidablePred fun adv : Fin q → maskSubspace mask =>
        ((smoothAdviceGame F hF hreg.1 β hβ0.le hβ1 q).pow k).accepts
          (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
          (prover1Strat X A C (xOfMaskAdv U adv))
          (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))] :
    let G := smoothAdviceGame F hF hreg.1 β hβ0.le hβ1 q
    α_val * C / 32 ≤
      ∑ r : Fin (Nat.floor (16 * (j : ℝ) / C) + 1),
        ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
            ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
              (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                (prover1Strat X A C (xOfMaskAdv U adv))
                (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
            (Fintype.card (Fin q → maskSubspace mask) : ℝ) := by
  classical
  intro G
  set sc := stdSideCondition k fun i => F[(U i).1].rel
  set M_list : ℕ := Nat.floor (16 * (j : ℝ) / C) + 1
  have hlucky := hSC sc (inducedS X hU) (inducedF A hU)
    (induced_isGrassmannJDAssignmentWithSide hreg hAcard hAsat hU hUdens)
  rw [setDensity_eq_density_filter] at hlucky
  have hsmooth := covering_cond_good_fraction hk hℓk hqℓ hβ0 hβℓ
  set LuckyQ := Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q =>
    ∃ g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2,
      GlobalRespectsSideCondition sc g ∧
        C ≤ sideZoomAgreement sc Q.1 (inducedS X hU) (inducedF A hU) g
  set SmoothQ := Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q =>
    dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q) ≤
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (ℓ + 5)
  set GoodQ := LuckyQ ∩ SmoothQ
  set 𝒬 := coveringDist k q (by omega)
  set 𝒬' := coveringDist' k q (hqℓ.trans hℓk) β hβ0.le hβ1
  have hNq_pos : (0 : ℝ) < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 (by omega)))
  have hGoodQ_mass : α_val / 2 ≤ (𝒬'.toOuterMeasure (GoodQ : Set _)).toReal := by
    have hQ_good : 3 * α_val / 4 ≤ (𝒬.toOuterMeasure (GoodQ : Set _)).toReal := by
      have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :=
        nonempty_grassmannVertex_f2 (by omega)
      dsimp only [𝒬]
      rw [coveringDist_eq_uniform, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ← div_eq_mul_inv]
      have hinc : LuckyQ.card + SmoothQ.card ≤
          GoodQ.card + Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) := by
        dsimp only [GoodQ]
        have := Finset.card_union_add_card_inter LuckyQ SmoothQ
        have hle := Finset.card_le_univ (LuckyQ ∪ SmoothQ)
        omega
      have hinc_r : (LuckyQ.card : ℝ) + (SmoothQ.card : ℝ) ≤
          (GoodQ.card : ℝ) + (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) : ℝ) := by
        exact_mod_cast hinc
      rw [density_eq_card_div] at hlucky
      rw [le_div_iff₀ hNq_pos] at hlucky hsmooth ⊢
      have hfilt_eq : (Finset.univ.filter fun x => x ∈ (GoodQ : Set _)) = GoodQ := by ext; simp
      rw [hfilt_eq]
      have hsf := mul_le_mul_of_nonneg_right hSmoothFrac hNq_pos.le
      linarith only [hlucky, hsmooth, hsf, hinc_r]
    have hcov_q := dist_coveringDist_le (hqℓ.trans hℓk) hβ0.le hβ1 (by
      have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hqℓ
      have hmul := mul_le_mul_of_nonneg_right hpow hβ0.le
      linarith only [hβℓ, hmul])
    have hdiff := abs_toOuterMeasure_sub_le_dist 𝒬 𝒬' (GoodQ : Set _)
    have habs : (𝒬.toOuterMeasure (GoodQ : Set _)).toReal -
        (𝒬'.toOuterMeasure (GoodQ : Set _)).toReal ≤ dist 𝒬 𝒬' :=
      (le_abs_self _).trans hdiff
    linarith only [hQ_good, hcov_q, hCovQ, habs]
  let agreePred (g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2)
      (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) : Prop :=
    ∃ W : SideGrassmannVertex (3 * k) k ℓ sc,
      W.1 = L.1 ⊔ sc.subspace ∧ W ∈ inducedS X hU ∧ g.domRestrict W.1 ∈ inducedF A hU W
  have hsum_swap :
      ∑ r : Fin M_list, ∑ mask : Fin k → Option (Fin 3),
        (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
          ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
            (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
              (prover1Strat X A C (xOfMaskAdv U adv))
              (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
          (Fintype.card (Fin q → maskSubspace mask) : ℝ) ≥
      ∑ mask : Fin k → Option (Fin 3),
        (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
          ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
            ∃ r : Fin M_list,
              (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                (prover1Strat X A C (xOfMaskAdv U adv))
                (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
          (Fintype.card (Fin q → maskSubspace mask) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun mask _ => ?_
    simp_rw [← Finset.sum_div, ← Finset.mul_sum]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
    have hcard_le : (Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
          ∃ r : Fin M_list,
            (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
              (prover1Strat X A C (xOfMaskAdv U adv))
              (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))).card ≤
        ∑ r : Fin M_list,
          (Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
            (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
              (prover1Strat X A C (xOfMaskAdv U adv))
              (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))).card := by
      have hsub : (Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
            ∃ r : Fin M_list,
              (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                (prover1Strat X A C (xOfMaskAdv U adv))
                (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))) ⊆
          (Finset.univ : Finset (Fin M_list)).biUnion fun r =>
            Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
              (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                (prover1Strat X A C (xOfMaskAdv U adv))
                (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv)) := by
        intro adv hadv
        obtain ⟨r, hr⟩ := (Finset.mem_filter.1 hadv).2
        exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hr⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hcard_le
  refine le_trans ?_ hsum_swap
  have hli_half (mask : Fin k → Option (Fin 3)) :
      (1 / 2 : ℝ) ≤
        ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
          LinearIndependent (ZMod 2) adv).card : ℝ) /
        (Fintype.card (Fin q → maskSubspace mask) : ℝ) := by
    have h1 := prob_linearIndependent_subspace_ge (q := q) (le_finrank_maskSubspace mask)
    have h2 : (2 : ℝ) ^ ((q : ℤ) - (k : ℤ)) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ ((q : ℤ) - (k : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    linarith
  have hstep_Q :
      (1 / 2 : ℝ) * ∑ Q ∈ GoodQ.attach,
        ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
            (if Q.1.1 ≤ maskSubspace mask then
              if C / 8 ≤ localAgreeFrac X A hU Q.1
                  (Finset.mem_filter.1 (Finset.mem_inter.1 Q.2).1).2.choose mask then
                ((Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
                  Q'.1 ≤ maskSubspace mask} : ℝ))⁻¹
              else 0
            else 0) ≤
      ∑ mask : Fin k → Option (Fin 3),
        (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
          ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
            ∃ r : Fin M_list,
              (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                (prover1Strat X A C (xOfMaskAdv U adv))
                (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
          (Fintype.card (Fin q → maskSubspace mask) : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun mask _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    let fib (Q : {Q // Q ∈ GoodQ}) : Finset (Fin q → maskSubspace mask) :=
      if Q.1.1 ≤ maskSubspace mask then
        if C / 8 ≤ localAgreeFrac X A hU Q.1
            (Finset.mem_filter.1 (Finset.mem_inter.1 Q.2).1).2.choose mask then
          Finset.univ.filter fun adv =>
            LinearIndependent (ZMod 2) adv ∧
              Submodule.span (ZMod 2) (Set.range fun t => (adv t).1) = Q.1.1
        else ∅
      else ∅
    have hdisj : (GoodQ.attach : Set {Q // Q ∈ GoodQ}).PairwiseDisjoint fib := by
      intro Q₁ _ Q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro adv h1 h2
      dsimp only [fib] at h1 h2
      split_ifs at h1 <;> split_ifs at h2 <;> try exact (Finset.notMem_empty _ h1)
      · exact hne (Subtype.ext (Subtype.ext ((Finset.mem_filter.1 h1).2.2.symm.trans
          (Finset.mem_filter.1 h2).2.2)))
      all_goals exact (Finset.notMem_empty _ h2)
    have hsub : GoodQ.attach.biUnion fib ⊆ Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
        ∃ r : Fin M_list,
          (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
            (prover1Strat X A C (xOfMaskAdv U adv))
            (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv)) := by
      intro adv hadv
      obtain ⟨Q, _, hQf⟩ := Finset.mem_biUnion.1 hadv
      dsimp only [fib] at hQf
      split_ifs at hQf with hQW ha_ge
      · obtain ⟨_, hspan⟩ := (Finset.mem_filter.1 hQf).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          exists_winning_r_of_localAgreeFrac hF hreg hj hqℓ hℓk hβ0.le hβ1 hC0 hBlin hAcard hAsat
            hU Q.1 (Finset.mem_filter.1 (Finset.mem_inter.1 Q.2).1).2 mask hQW adv hspan ha_ge⟩
      all_goals exact absurd hQf (Finset.notMem_empty _)
    have hcard_ge : (∑ Q ∈ GoodQ.attach, ((fib Q).card : ℝ)) /
          (Fintype.card (Fin q → maskSubspace mask) : ℝ) ≤
        ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
          ∃ r : Fin M_list,
            (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
              (prover1Strat X A C (xOfMaskAdv U adv))
              (prover2Strat hreg.1 X A C r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
          (Fintype.card (Fin q → maskSubspace mask) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hnat : ∑ Q ∈ GoodQ.attach, (fib Q).card ≤ _ :=
        (Finset.card_biUnion (fun a ha b hb h => hdisj ha hb h)).symm.trans_le
          (Finset.card_le_card hsub)
      exact_mod_cast hnat
    refine le_trans ?_ hcard_ge
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun Q _ => ?_
    dsimp only [fib]
    split_ifs with hQW ha_ge
    · rw [prob_linearIndependent_span_eq Q.1 hQW, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hli_half mask) (by positivity)
    · simp
    · simp
  refine le_trans ?_ hstep_Q
  have hper_Q (Q : {Q // Q ∈ GoodQ}) :
      (C / 8) * (𝒬' Q.1).toReal ≤
        ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
            if Q.1.1 ≤ maskSubspace mask then
              if C / 8 ≤ localAgreeFrac X A hU Q.1
                  (Finset.mem_filter.1 (Finset.mem_inter.1 Q.2).1).2.choose mask then
                ((Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
                  Q'.1 ≤ maskSubspace mask} : ℝ))⁻¹
              else 0
            else 0 := by
    set gQ := (Finset.mem_filter.1 (Finset.mem_inter.1 Q.2).1).2.choose
    have hgQ_agree : C ≤ sideZoomAgreement sc Q.1.1 (inducedS X hU) (inducedF A hU) gQ :=
      (Finset.mem_filter.1 (Finset.mem_inter.1 Q.2).1).2.choose_spec.2
    have hQ_smooth : dist (coveringDistCond (by omega) hqℓ Q.1)
        (coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1) ≤ C / 4 :=
      (Finset.mem_filter.1 (Finset.mem_inter.1 Q.2).2).2.trans hSmoothErr
    have hprob_unif : C ≤ ((coveringDistCond (by omega) hqℓ Q.1).toOuterMeasure
        {L | agreePred gQ L}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_ofPred_eq]
      have hcond_eq : ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
            (if agreePred gQ L then (coveringDistCond (by omega) hqℓ Q.1 L).toReal else 0) =
          sideZoomAgreement sc Q.1.1 (inducedS X hU) (inducedF A hU) gQ := by
        rw [sideZoomAgreement_eq_card_div]
        have hden_pos : (0 : ℝ) < (Finset.univ.filter fun L :
            GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ => Q.1.1 ≤ L.1).card := by
          have h1 := card_zoomSet Q.1.1 Q.1.2 hqℓ
          have h2 : 0 < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k) ⧸ Q.1.1) (ℓ - q)) :=
            by
            refine card_grassmannVertex_pos ?_
            have := Submodule.finrank_quotient_add_finrank Q.1.1
            rw [Module.finrank_fin_fun, Q.1.2] at this; omega
          have : 0 < (Finset.univ.filter fun L :
              GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ => Q.1.1 ≤ L.1).card := h1.symm ▸ h2
          exact_mod_cast this
        have htot_pos : (0 : ℝ) < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
          Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 (by omega)))
        have hpt (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
            (if agreePred gQ L then (coveringDistCond (by omega) hqℓ Q.1 L).toReal else 0) =
            if Q.1.1 ≤ L.1 ∧ agreePred gQ L then
              ((Finset.univ.filter fun L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                Q.1.1 ≤ L'.1).card : ℝ)⁻¹
            else 0 := by
          have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
            nonempty_grassmannVertex_f2 (by omega)
          have hne_cond : ∃ L' ∈ {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ | Q.1.1 ≤ L'.1},
              L' ∈ (coveringDist k ℓ (by omega)).support := by
            obtain ⟨L₀, hL₀⟩ := Finset.card_pos.1 (by exact_mod_cast hden_pos)
            exact ⟨L₀, (Finset.mem_filter.1 hL₀).2, by simp [coveringDist_eq_uniform]⟩
          rw [coveringDistCond_eq_filter (by omega) hqℓ Q.1 hne_cond,
            Cslib.Probability.PMF.filter_apply_toReal,
            coveringDist_eq_uniform, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
            uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_natCast]
          simp only [Set.mem_ofPred_eq]
          by_cases hA' : agreePred gQ L <;> by_cases hQL : Q.1.1 ≤ L.1
          · rw [ite_eq_left hA', ite_eq_left hQL, ite_eq_left ⟨hQL, hA'⟩]
            field_simp [htot_pos.ne', hden_pos.ne']
          · simp [hA', hQL]
          · simp [hA', hQL]
          · simp [hA', hQL]
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, div_eq_mul_inv]
        congr 2
      exact hgQ_agree.trans_eq (hcond_eq.symm.trans (Finset.sum_congr rfl fun L _ => by
        by_cases h : agreePred gQ L <;> simp [h]))
    have hprob_cov : 3 * C / 4 ≤ ((coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1).toOuterMeasure
        {L | agreePred gQ L}).toReal := by
      have hdiff := abs_toOuterMeasure_sub_le_dist
        (coveringDistCond (by omega) hqℓ Q.1) (coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1)
        {L | agreePred gQ L}
      have habs :
          ((coveringDistCond (by omega) hqℓ Q.1).toOuterMeasure {L | agreePred gQ L}).toReal -
          ((coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1).toOuterMeasure {L | agreePred gQ L}).toReal
          ≤ dist (coveringDistCond (by omega) hqℓ Q.1)
              (coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1) :=
        (le_abs_self _).trans hdiff
      linarith only [hprob_unif, hQ_smooth, habs]
    have hpost := coveringDistCond'_eq_posterior hℓk hqℓ hβ0.le hβlt1 Q.1 (agreePred gQ)
    have hQ_eval : (𝒬' Q.1).toReal = ∑ mask : Fin k → Option (Fin 3),
        (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
          if Q.1.1 ≤ maskSubspace mask then
            ((Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
              Q'.1 ≤ maskSubspace mask} : ℝ))⁻¹
          else 0 := by
      dsimp only [𝒬']
      rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
      refine Finset.sum_congr rfl fun mask _ => ?_
      congr 1
      have : Nonempty {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
          Q'.1 ≤ maskSubspace mask} := nonempty_subspace_le_maskSubspace (hqℓ.trans hℓk) mask
      rw [PMF.map_apply, tsum_fintype]
      by_cases hQW : Q.1.1 ≤ maskSubspace mask
      · rw [ite_eq_left hQW, Finset.sum_eq_single ⟨Q.1, hQW⟩]
        · simp [uniformOfFintype_apply]
        · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hQW,
          Finset.sum_eq_zero (fun a _ => ite_eq_right fun (h : Q.1 = a.1) => hQW (h ▸ a.2)),
          ENNReal.toReal_zero]
    have hmarkov :
        (𝒬' Q.1).toReal * ((coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1).toOuterMeasure
          {L | agreePred gQ L}).toReal ≤
        (C / 8) * (𝒬' Q.1).toReal +
        ∑ mask : Fin k → Option (Fin 3),
          (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
            if Q.1.1 ≤ maskSubspace mask then
              if C / 8 ≤ localAgreeFrac X A hU Q.1 gQ mask then
                ((Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
                  Q'.1 ≤ maskSubspace mask} : ℝ))⁻¹
              else 0
            else 0 := by
      rw [show (𝒬' Q.1).toReal *
            ((coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1).toOuterMeasure
              {L | agreePred gQ L}).toReal = _ from hpost,
        hQ_eval, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun mask _ => ?_
      by_cases hQW : Q.1.1 ≤ maskSubspace mask
      · rw [ite_eq_left hQW, ite_eq_left hQW, ite_eq_left hQW]
        set w := ((Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q //
          Q'.1 ≤ maskSubspace mask} : ℝ))⁻¹
        have hw_nn : 0 ≤ w := by positivity
        have hloc_eq :
            ∀ (inst1 : DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                Q.1.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧ agreePred gQ L)
              (inst2 : DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                Q.1.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask),
              ((@Finset.filter _ _ inst1 Finset.univ).card : ℝ) /
              ((@Finset.filter _ _ inst2 Finset.univ).card : ℝ) =
              localAgreeFrac X A hU Q.1 gQ mask := by
          intro inst1 inst2
          rw [localAgreeFrac_eq_card_div]
        have ha_le1 : localAgreeFrac X A hU Q.1 gQ mask ≤ 1 := by
          rw [localAgreeFrac_eq_card_div]
          rcases Nat.eq_zero_or_pos (Finset.univ.filter fun L :
              GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
              Q.1.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask).card with h0 | hpos
          · simp [h0]
          · rw [div_le_one (Nat.cast_pos.2 hpos)]
            have hsub : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                Q.1.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask ∧
                  ∃ W : SideGrassmannVertex (3 * k) k ℓ sc,
                    W.1 = L.1 ⊔ sc.subspace ∧ W ∈ inducedS X hU ∧
                      gQ.domRestrict W.1 ∈ inducedF A hU W) ⊆
                Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                Q.1.1 ≤ L.1 ∧ L.1 ≤ maskSubspace mask := fun L hL =>
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hL).2.1,
                (Finset.mem_filter.1 hL).2.2.1⟩
            exact_mod_cast Finset.card_le_card hsub
        have hpt : localAgreeFrac X A hU Q.1 gQ mask * w ≤
            (C / 8) * w + (if C / 8 ≤ localAgreeFrac X A hU Q.1 gQ mask then w else 0) := by
          by_cases hge : C / 8 ≤ localAgreeFrac X A hU Q.1 gQ mask
          · rw [ite_eq_left hge]
            have h1 := mul_le_mul_of_nonneg_right ha_le1 hw_nn
            have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ C / 8) hw_nn
            linarith only [h1, h2]
          · rw [ite_eq_right hge, add_zero]; push Not at hge
            exact mul_le_mul_of_nonneg_right hge.le hw_nn
        rw [hloc_eq, div_eq_mul_inv]
        calc (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
              (localAgreeFrac X A hU Q.1 gQ mask * w)
            ≤ (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
              ((C / 8) * w + if C / 8 ≤ localAgreeFrac X A hU Q.1 gQ mask then w else 0) :=
              mul_le_mul_of_nonneg_left hpt ENNReal.toReal_nonneg
          _ = _ := by ring
      · simp [hQW]
    have hlb : (3 * C / 4) * (𝒬' Q.1).toReal ≤
        (𝒬' Q.1).toReal * ((coveringDistCond' hℓk hqℓ hβ0.le hβlt1 Q.1).toOuterMeasure
          {L | agreePred gQ L}).toReal := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hprob_cov ENNReal.toReal_nonneg
    have hCq_nn : 0 ≤ C * (𝒬' Q.1).toReal := mul_nonneg hC0.le ENNReal.toReal_nonneg
    linarith only [hlb, hmarkov, hCq_nn]
  calc α_val * C / 32 = (1 / 2 : ℝ) * ((C / 8) * (α_val / 2)) := by ring
    _ ≤ (1 / 2 : ℝ) * ((C / 8) * (𝒬'.toOuterMeasure (GoodQ : Set _)).toReal) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGoodQ_mass (by positivity))
            (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ Q ∈ GoodQ.attach, (C / 8) * (𝒬' Q.1).toReal := by
          congr 1
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
            Finset.sum_attach GoodQ (fun Q => (C / 8) * (𝒬' Q).toReal), ← Finset.mul_sum]
          congr 1
          simp only [Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => hper_Q Q) (by norm_num)

/-- **Lemma 5.1 (Soundness of the main reduction, Section 5)**:
Given a nonempty `5`-regular `3`-Lin instance `F` with `450 * k^2 ≤ F.length`, a `(j, δ)`-coloring
of `mainReductionGraph k ℓ F`, and a `SideConditionConjecture` instance at `(3 * k, k, ℓ, j, δ / 2)`
yielding `(q, C, α_val)`, under the parameter inequalities on `(β, k, ℓ)`, the `k`-fold repeated
smooth projection game `G_{β, q}^{⊗ k}` has value at least `δ * α_val * C^2 / (2560 * j)`. -/
theorem mainReduction_soundness_value_ge {F : CSP Bool ℕ} (hF : F ≠ [])
    (hreg : IsRegularThreeLin 5 F) {k ℓ q j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hq1k : q + 1 ≤ k) (hqℓ : q ≤ ℓ) (hℓk : ℓ ≤ k)
    (hFlen : 450 * k ^ 2 ≤ F.length)
    {β δ C α_val : ℝ} (hβ0 : 0 < β) (hβℓ : (2 : ℝ) ^ ℓ * β ≤ 1 / 8)
    (hδ0 : 0 < δ) (hC0 : 0 < C) (hC1 : C < 1) (hα0 : 0 < α_val)
    (hBlin : 128 * (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) ≤ C ^ 2)
    (hSmoothFrac : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ α_val / 4)
    (hSmoothErr : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (ℓ + 5) ≤ C / 4)
    (hCovQ : β * Real.sqrt k * (2 : ℝ) ^ (q + 4) ≤ α_val / 4)
    (hSC : ∀ (sc : SideCondition (3 * k) k)
        (S : Finset (SideGrassmannVertex (3 * k) k ℓ sc))
        (Ftab : ∀ W : SideGrassmannVertex (3 * k) k ℓ sc, Finset (W.1 →ₗ[ZMod 2] ZMod 2)),
        IsGrassmannJDAssignmentWithSide sc ℓ j (δ / 2) S Ftab →
        α_val ≤ setDensity {Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q |
          ∃ g : F2Vec (3 * k) →ₗ[ZMod 2] ZMod 2,
            GlobalRespectsSideCondition sc g ∧ C ≤ sideZoomAgreement sc Q.1 S Ftab g})
    (hcol : HasJDColoring (mainReductionGraph k ℓ F) j δ) :
    have hβ1 : β ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      nlinarith
    δ * α_val * C ^ 2 / (2560 * (j : ℝ)) ≤
      ((smoothAdviceGame F hF hreg.1 β hβ0.le hβ1 q).pow k).value := by
  classical
  intro hβ1
  have hβlt1 : β < 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    nlinarith
  let _ : Nonempty (Fin F.length) := ⟨⟨0, List.length_pos_of_ne_nil hF⟩⟩
  obtain ⟨X, A, hXdens, hAcard, hAsat⟩ := hcol
  set G := smoothAdviceGame F hF hreg.1 β hβ0.le hβ1 q
  set M_list : ℕ := Nat.floor (16 * (j : ℝ) / C) + 1
  have hM_pos : 0 < M_list := Nat.succ_pos _
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hF
  set ha := prover1Strat X A C
  set hb := prover2Strat hreg.1 X A C (j := j)
  set goodU : Finset (Fin k → Fin F.length) :=
    Finset.univ.filter fun U => ∃ hU : IsLegitimate F U, δ / 2 ≤ density (inducedS X hU)
  have hgoodU_card : (δ / 4) * ((F.length : ℝ) ^ k) ≤ (goodU.card : ℝ) :=
    card_goodU_ge hF hreg hk hℓk hFlen hδ0 X hXdens
  have hgoodU_win (U : Fin k → Fin F.length) (hUgood : U ∈ goodU) :
      α_val * C / 32 ≤
        ∑ r : Fin M_list,
          ∑ mask : Fin k → Option (Fin 3),
            (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
              ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
                (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                  (ha (xOfMaskAdv U adv)) (hb r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
              (Fintype.card (Fin q → maskSubspace mask) : ℝ) := by
    obtain ⟨hU, hUdens⟩ := (Finset.mem_filter.1 hUgood).2
    exact goodU_sum_win_ge hF hreg hk hj hq1k hqℓ hℓk hβ0 hβℓ hβ1 hβlt1 hC0 hBlin
      hSmoothFrac hSmoothErr hCovQ hSC hAcard hAsat hU hUdens
  -- Step 3: Average `winProb ha (hb r)` over `r : Fin M_list` and conclude via `winProb_le_value`!
  have hsum_win : (δ / 4) * (α_val * C / 32) ≤ ∑ r : Fin M_list, (G.pow k).winProb ha (hb r) := by
    have hwin_eq (r : Fin M_list) :
        (G.pow k).winProb ha (hb r) =
          ∑ U : Fin k → Fin F.length, ((F.length : ℝ) ^ k)⁻¹ *
            ∑ mask : Fin k → Option (Fin 3),
              (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
                ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
                  (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                    (ha (xOfMaskAdv U adv)) (hb r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
                (Fintype.card (Fin q → maskSubspace mask) : ℝ) := by
      rw [TwoProverGame.winProb, smoothAdviceGame_pow_questions_eq hF hreg.1 hβ0.le hβ1 q k,
        Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
        Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      congr 1
      refine Finset.sum_congr rfl fun mask _ => ?_
      rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ← div_eq_mul_inv, mul_div_assoc]
      rfl
    simp_rw [hwin_eq]
    rw [Finset.sum_comm]
    calc (δ / 4) * (α_val * C / 32)
        ≤ ((goodU.card : ℝ) * ((F.length : ℝ) ^ k)⁻¹) * (α_val * C / 32) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            exact hgoodU_card
      _ = ∑ _U ∈ goodU, ((F.length : ℝ) ^ k)⁻¹ * (α_val * C / 32) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ U ∈ goodU, ((F.length : ℝ) ^ k)⁻¹ * ∑ r : Fin M_list,
            ∑ mask : Fin k → Option (Fin 3),
              (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
                ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
                  (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                    (ha (xOfMaskAdv U adv)) (hb r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
                (Fintype.card (Fin q → maskSubspace mask) : ℝ) :=
            Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hgoodU_win U hU) (by
            positivity)
      _ ≤ ∑ U : Fin k → Fin F.length, ((F.length : ℝ) ^ k)⁻¹ * ∑ r : Fin M_list,
            ∑ mask : Fin k → Option (Fin 3),
              (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
                ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
                  (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                    (ha (xOfMaskAdv U adv)) (hb r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
                (Fintype.card (Fin q → maskSubspace mask) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun U => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg
                _))
      _ = ∑ U : Fin k → Fin F.length, ∑ r : Fin M_list, ((F.length : ℝ) ^ k)⁻¹ *
            ∑ mask : Fin k → Option (Fin 3),
              (coveringMaskDist k β hβ0.le hβ1 mask).toReal *
                ((Finset.univ.filter fun adv : Fin q → maskSubspace mask =>
                  (G.pow k).accepts (xOfMaskAdv U adv) (yOfMaskAdv hreg.1 U mask adv)
                    (ha (xOfMaskAdv U adv)) (hb r (yOfMaskAdv hreg.1 U mask adv))).card : ℝ) /
                (Fintype.card (Fin q → maskSubspace mask) : ℝ) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  have hval_ge : ∑ r : Fin M_list, (G.pow k).winProb ha (hb r) ≤ (M_list : ℝ) * (G.pow k).value :=
  by
    calc _ ≤ ∑ _r : Fin M_list, (G.pow k).value :=
          Finset.sum_le_sum fun r _ => (G.pow k).winProb_le_value ha (hb r)
      _ = (M_list : ℝ) * (G.pow k).value := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_le : (M_list : ℝ) ≤ 20 * (j : ℝ) / C := by
    dsimp only [M_list]; push_cast
    have hfl : (Nat.floor (16 * (j : ℝ) / C) : ℝ) ≤ 16 * ((j : ℝ) / C) := by
      rw [← mul_div_assoc]; exact Nat.floor_le (by positivity)
    have h1le : (1 : ℝ) ≤ (j : ℝ) / C := by
      rw [one_le_div hC0]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have h20 : 20 * (j : ℝ) / C = 20 * ((j : ℝ) / C) := mul_div_assoc _ _ _
    linarith
  have hM_pos_r : (0 : ℝ) < (M_list : ℝ) := Nat.cast_pos.2 hM_pos
  have hval_nn : 0 ≤ (G.pow k).value :=
    le_trans (TwoProverGame.winProb_nonneg _ _ _) ((G.pow k).winProb_le_value ha (hb ⟨0, hM_pos⟩))
  have hcomb : (δ / 4) * (α_val * C / 32) ≤ (20 * (j : ℝ) / C) * (G.pow k).value :=
    (hsum_win.trans hval_ge).trans (mul_le_mul_of_nonneg_right hM_le hval_nn)
  rw [div_le_iff₀ (by positivity)]
  have hmulC := mul_le_mul_of_nonneg_right hcomb hC0.le
  have hsimp : (20 * (j : ℝ) / C) * (G.pow k).value * C = 20 * (j : ℝ) * (G.pow k).value := by
    field_simp [hC0.ne']
  rw [hsimp] at hmulC
  nlinarith

end Papers.toc_v021a010
