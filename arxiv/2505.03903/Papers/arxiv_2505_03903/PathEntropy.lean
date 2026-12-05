module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Felix Christian Clemen, Jonathan
   A. Noel, "Maximizing Alternating Paths via Entropy", arXiv:2505.03903,
   https://arxiv.org/abs/2505.03903v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03903.Basic
public import Papers.arxiv_2505_03903.Entropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Alternating Path Entropy and Homomorphism Density Lower Bounds

This module establishes the Markov-chain entropy decomposition for uniformly random homomorphisms
from an alternating path into an edge-colored graph, constructs entropy-preserving glued
distributions on acyclic graphs along one-degenerate vertex peelings, and derives the homomorphism
density lower bound under uniform edge-and-vertex coverings.

## Main declarations

- `uniformHomPMF`, `uniformHomPMF_eq_uniformFintype`: uniform probability mass function on the
  nonempty finite type of color-preserving homomorphisms.
- `entropy2_uniform_altPath`, `entropy2_uniform_altPath_odd`: base-2 entropy identity for a
  uniformly random homomorphism from an alternating path.
- `edgePairEntropy`, `exists_forest_pmf_entropy2`, `forest_entropy2_eq_mul_of_covers`,
  `entropy2_uniform_altPath_mul`: glued forest distributions on homomorphisms and their entropy
  under uniform coverings.
- `homCount_altPath_pow_le_of_covers`, `homDensity_altPath_le_of_covers_mul`,
  `homDensity_altPath_le_of_covers`, `homDensity_altPath_odd_le_of_covers`: homomorphism count and
  density bounds for alternating paths covered by finite acyclic edge-colored graphs.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`,
`arXiv:2505.03903`):
- `\label{prop:pathEntropy}`: `entropy2_uniform_altPath`, `entropy2_uniform_altPath_odd`.
- `\label{lem:entropy}`: `homDensity_altPath_le_of_covers`, `homDensity_altPath_odd_le_of_covers`,
  `homCount_altPath_pow_le_of_covers`.

All results in this module are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2505_03903

section MeasurabilityAndGluingHelpers

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private def measurableEquivOfFinite {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (e : α ≃ β) : α ≃ᵐ β where
  toEquiv := e
  measurable_toFun := measurable_of_finite e
  measurable_invFun := measurable_of_finite e.symm

private lemma entropy2_map_pmf {α β : Type*} [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (p : PMF α) (f : α → β) :
    entropy2 (p.map f).toMeasure id = entropy2 p.toMeasure f := by
  refine entropy2_eq_of_map_eq ?_
  rw [Measure.map_id, PMF.toMeasure_map f p (measurable_of_finite f)]

private lemma entropy2_comp_injective {Ω α : Type*} [Fintype Ω] [Fintype α]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF Ω) {g : Ω → α} (hg : Function.Injective g) :
    entropy2 p.toMeasure g = entropy2 p.toMeasure id := by
  rw [← entropy2_map_pmf p g, entropy2_toMeasure_pmf, entropy2_toMeasure_pmf,
    pmfShannonEntropyReal_map_of_injective p hg]

private lemma entropy2_gluedPMF {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (pAB : PMF (α × β)) (pBC : PMF (β × γ)) (h : pAB.map Prod.snd = pBC.map Prod.fst) :
    entropy2 (gluedPMF pAB pBC h).toMeasure id =
      entropy2 pAB.toMeasure id + entropy2 pBC.toMeasure id -
        entropy2 (pBC.map Prod.fst).toMeasure id := by
  let Q := gluedPMF pAB pBC h; let P := Q.toMeasure
  let eSwap : α × β × γ ≃ γ × (α × β) :=
    ⟨fun x ↦ (x.2.2, (x.1, x.2.1)), fun y ↦ (y.2.1, y.2.2, y.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hQ_id : entropy2 P id = entropy2 P (fun x ↦ (x.2.2, (x.1, x.2.1))) :=
    (entropy2_comp_equiv (measurableEquivOfFinite eSwap) aemeasurable_id).symm
  have hAB_map : P.map (fun x ↦ (x.1, x.2.1)) = pAB.toMeasure.map id := by
    rw [Measure.map_id, PMF.toMeasure_map _ _ (measurable_of_finite _), gluedPMF_map_left]
  have hBC_map : P.map (fun x ↦ (x.2.1, x.2.2)) = pBC.toMeasure.map id := by
    rw [Measure.map_id, PMF.toMeasure_map _ _ (measurable_of_finite _), gluedPMF_map_right]
  have hB_map : P.map (fun x ↦ x.2.1) = (pBC.map Prod.fst).toMeasure.map id := by
    have hm : Q.map (fun x ↦ x.2.1) = pBC.map Prod.fst := by
      change Q.map (Prod.fst ∘ fun x ↦ (x.2.1, x.2.2)) = pBC.map Prod.fst
      rw [← PMF.map_comp, gluedPMF_map_right]
    rw [Measure.map_id, PMF.toMeasure_map _ _ (measurable_of_finite _), hm]
  have hci : CondIndep P (fun x ↦ x.2.2) Prod.fst (fun x ↦ x.2.1) :=
    condIndep_symm (condIndep_gluedPMF pAB pBC h)
  have hcond :
      condEntropy2 P (fun x ↦ x.2.2) (fun x ↦ (x.1, x.2.1)) =
        condEntropy2 P (fun x ↦ x.2.2) (fun x ↦ x.2.1) :=
    (condEntropy2_prod_right_eq_iff (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).2 hci
  have hswapBC : entropy2 P (fun x ↦ (x.2.2, x.2.1)) = entropy2 P (fun x ↦ (x.2.1, x.2.2)) := by
    have hfun : (fun x : α × β × γ ↦ (x.2.2, x.2.1)) =
        MeasurableEquiv.prodComm ∘ (fun x ↦ (x.2.1, x.2.2)) := rfl
    rw [hfun]
    exact entropy2_comp_equiv MeasurableEquiv.prodComm (measurable_of_finite _).aemeasurable
  rw [hQ_id, entropy2_prod_eq_right (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable,
    hcond, condEntropy2_eq_sub (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable,
    hswapBC, entropy2_eq_of_map_eq hAB_map, entropy2_eq_of_map_eq hBC_map,
    entropy2_eq_of_map_eq hB_map]; ring

/-- The uniform probability mass function on `ColoredHom H G` when `0 < homCount H G`. -/
@[expose] def uniformHomPMF {V W : Type*} [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (G : EdgeColoredGraph W)
    (hpos : 0 < homCount H G) : PMF (ColoredHom H G) :=
  let _ : Nonempty (ColoredHom H G) := (Nat.card_pos_iff.mp hpos).1
  PMF.uniformFintype (ColoredHom H G)

/-- Definitional unfolding of `uniformHomPMF`. -/
theorem uniformHomPMF_def {V W : Type*} [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) (hpos : 0 < homCount H G) :
    uniformHomPMF H G hpos =
      @PMF.uniformFintype (ColoredHom H G) _ (Nat.card_pos_iff.mp hpos).1 := rfl

/-- When `[Nonempty (ColoredHom H G)]` is available, `uniformHomPMF` equals
`PMF.uniformFintype (ColoredHom H G)`. -/
@[simp]
theorem uniformHomPMF_eq_uniformFintype {V W : Type*} [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (G : EdgeColoredGraph W)
    [Nonempty (ColoredHom H G)] (hpos : 0 < homCount H G) :
    uniformHomPMF H G hpos = PMF.uniformFintype (ColoredHom H G) := rfl

end MeasurabilityAndGluingHelpers

section PathEntropy

private lemma uniformFintype_measureReal_eq_card {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : Ω → Prop) :
    (PMF.uniformFintype Ω).toMeasure.real {ω | p ω} =
      (Nat.card {ω : Ω // p ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  let F : Finset Ω := Finset.univ.filter p
  have hs : ({ω : Ω | p ω} : Set Ω) = (F : Set Ω) := by ext ω; simp [F]
  rw [hs, Measure.real, ← sum_measure_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]
  congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma coloredHom_altPath_iff {W : Type*} (m : ℕ) (G : EdgeColoredGraph W)
    (f : Fin (m + 1) → W) :
    (∃ φ : ColoredHom (altPath m) G, (φ : Fin (m + 1) → W) = f) ↔
      ∀ r : Fin m, if Even r.val then G.redGraph.Adj (f r.castSucc) (f r.succ)
        else G.blueGraph.Adj (f r.castSucc) (f r.succ) := by
  constructor
  · rintro ⟨φ, rfl⟩ r; split_ifs with he
    · exact φ.map_red_adj (altPath_redGraph_adj.mpr (Or.inl ⟨rfl, he⟩))
    · exact φ.map_blue_adj (altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, Nat.not_even_iff_odd.mp he⟩))
  · intro hf
    refine ⟨(ColoredHom.equivSubtype (altPath m) G).symm ⟨f, fun u v ↦ ⟨fun hadj ↦ ?_,
        fun hadj ↦ ?_⟩⟩, rfl⟩
    · rcases altPath_redGraph_adj.mp hadj with ⟨huv, he⟩ | ⟨hvu, he⟩
      · have hr := hf ⟨u.val, by omega⟩; simp only [he, ↓reduceIte] at hr
        rwa [show (⟨u.val, by omega⟩ : Fin m).castSucc = u from Fin.ext rfl,
          show (⟨u.val, by omega⟩ : Fin m).succ = v from Fin.ext huv] at hr
      · have hr := hf ⟨v.val, by omega⟩; simp only [he, ↓reduceIte] at hr
        rw [show (⟨v.val, by omega⟩ : Fin m).castSucc = v from Fin.ext rfl,
          show (⟨v.val, by omega⟩ : Fin m).succ = u from Fin.ext hvu] at hr; exact hr.symm
    · rcases altPath_blueGraph_adj.mp hadj with ⟨huv, ho⟩ | ⟨hvu, ho⟩
      · have hr := hf ⟨u.val, by omega⟩; simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hr
        rwa [show (⟨u.val, by omega⟩ : Fin m).castSucc = u from Fin.ext rfl,
          show (⟨u.val, by omega⟩ : Fin m).succ = v from Fin.ext huv] at hr
      · have hr := hf ⟨v.val, by omega⟩; simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hr
        rw [show (⟨v.val, by omega⟩ : Fin m).castSucc = v from Fin.ext rfl,
          show (⟨v.val, by omega⟩ : Fin m).succ = u from Fin.ext hvu] at hr; exact hr.symm

private def AltPathPrefix {W : Type*} (G : EdgeColoredGraph W) (i : ℕ) (y : W) : Type _ :=
  {p : Fin (i + 1) → W // p (Fin.last i) = y ∧
    ∀ r : Fin i, if Even r.val then G.redGraph.Adj (p r.castSucc) (p r.succ)
      else G.blueGraph.Adj (p r.castSucc) (p r.succ)}

private def AltPathSuffix {W : Type*} (G : EdgeColoredGraph W) (m : ℕ) (i : Fin m)
    (y : W) : Type _ :=
  {q : Fin (m + 1 - i.val) → W // q ⟨0, by omega⟩ = y ∧
    ∀ r : Fin (m - i.val),
      if Even (i.val + r.val) then
        G.redGraph.Adj (q ⟨r.val, by omega⟩) (q ⟨r.val + 1, by omega⟩)
      else
        G.blueGraph.Adj (q ⟨r.val, by omega⟩) (q ⟨r.val + 1, by omega⟩)}

private def altPathJoinFun {W : Type*} (m i : ℕ) (p : Fin (i + 1) → W)
    (q : Fin (m + 1 - i) → W) (k : Fin (m + 1)) : W :=
  if hk : k.val ≤ i then p ⟨k.val, by omega⟩ else q ⟨k.val - i, by omega⟩

private lemma altPathJoinFun_isHom {W : Type*} {G : EdgeColoredGraph W} {m : ℕ} (i : Fin m)
    {y : W} (p : AltPathPrefix G i.val y) (q : AltPathSuffix G m i y) (r : Fin m) :
    if Even r.val then
      G.redGraph.Adj (altPathJoinFun m i.val p.1 q.1 r.castSucc)
        (altPathJoinFun m i.val p.1 q.1 r.succ)
    else
      G.blueGraph.Adj (altPathJoinFun m i.val p.1 q.1 r.castSucc)
        (altPathJoinFun m i.val p.1 q.1 r.succ) := by
  by_cases hr : r.val < i.val
  · have h1 : (r.castSucc : Fin (m + 1)).val ≤ i.val := by simp; omega
    have h2 : (r.succ : Fin (m + 1)).val ≤ i.val := by simp; omega
    dsimp only [altPathJoinFun]; rw [dite_eq_left h1, dite_eq_left h2]; exact p.2.2 ⟨r.val, hr⟩
  · have hge : i.val ≤ r.val := by omega
    by_cases heq : r.val = i.val
    · have h1 : (r.castSucc : Fin (m + 1)).val ≤ i.val := by simp; omega
      have h2 : ¬ ((r.succ : Fin (m + 1)).val ≤ i.val) := by simp; omega
      dsimp only [altPathJoinFun]; rw [dite_eq_left h1, dite_eq_right h2]
      have hp_last : p.1 ⟨r.castSucc.val, by omega⟩ = y := by
        rw [show (⟨r.castSucc.val, by omega⟩ : Fin (i.val + 1)) = Fin.last i.val from
          Fin.ext (by simp [heq]), p.2.1]
      have hq := q.2.2 ⟨0, by omega⟩; simp only [Nat.add_zero] at hq; rw [q.2.1] at hq
      have hidx1 : (⟨r.succ.val - i.val, by omega⟩ : Fin (m + 1 - i.val)) =
          ⟨0 + 1, by omega⟩ := Fin.ext (by simp [heq])
      rw [hp_last, hidx1]; simpa [heq] using hq
    · have h1 : ¬ ((r.castSucc : Fin (m + 1)).val ≤ i.val) := by simp; omega
      have h2 : ¬ ((r.succ : Fin (m + 1)).val ≤ i.val) := by simp; omega
      dsimp only [altPathJoinFun]; rw [dite_eq_right h1, dite_eq_right h2]
      have hq := q.2.2 ⟨r.val - i.val, by omega⟩
      have hidx_even : Even (i.val + (r.val - i.val)) ↔ Even r.val := by rw [Nat.add_sub_of_le hge]
      have hidx1 : (⟨r.castSucc.val - i.val, by omega⟩ : Fin (m + 1 - i.val)) =
          ⟨r.val - i.val, by omega⟩ := Fin.ext rfl
      have hidx2 : (⟨r.succ.val - i.val, by omega⟩ : Fin (m + 1 - i.val)) =
          ⟨r.val - i.val + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hidx1, hidx2]; simpa [hidx_even] using hq

private def altPathJoinHom {W : Type*} {G : EdgeColoredGraph W} {m : ℕ} (i : Fin m)
    {y : W} (p : AltPathPrefix G i.val y) (q : AltPathSuffix G m i y) :
    {f : ColoredHom (altPath m) G // f i.castSucc = y} :=
  let f := altPathJoinFun m i.val p.1 q.1
  let h := (coloredHom_altPath_iff m G f).2 (altPathJoinFun_isHom i p q)
  ⟨Classical.choose h, by
    rw [Classical.choose_spec h]; dsimp only [f, altPathJoinFun]
    rw [dite_eq_left (by simp : (i.castSucc : Fin (m + 1)).val ≤ i.val)]; exact p.2.1⟩

private lemma altPathJoinHom_apply {W : Type*} {G : EdgeColoredGraph W} {m : ℕ} (i : Fin m)
    {y : W} (p : AltPathPrefix G i.val y) (q : AltPathSuffix G m i y) (k : Fin (m + 1)) :
    (altPathJoinHom i p q).1 k = altPathJoinFun m i.val p.1 q.1 k :=
  congrFun (Classical.choose_spec
    ((coloredHom_altPath_iff m G (altPathJoinFun m i.val p.1 q.1)).2
      (altPathJoinFun_isHom i p q))) k

private def altPathSplitEquiv {W : Type*} (G : EdgeColoredGraph W) (m : ℕ) (i : Fin m)
    (y : W) :
    {f : ColoredHom (altPath m) G // f i.castSucc = y} ≃
      AltPathPrefix G i.val y × AltPathSuffix G m i y where
  toFun f :=
    (⟨fun k ↦ f.1 ⟨k.val, by omega⟩, f.2, fun r ↦
        (coloredHom_altPath_iff m G f.1).1 ⟨f.1, rfl⟩ ⟨r.val, by omega⟩⟩,
      ⟨fun k ↦ f.1 ⟨i.val + k.val, by omega⟩, f.2, fun r ↦ by
        have h := (coloredHom_altPath_iff m G f.1).1 ⟨f.1, rfl⟩ ⟨i.val + r.val, by omega⟩
        have h2 : (⟨i.val + r.val, by omega⟩ : Fin m).succ =
            ⟨i.val + (r.val + 1), by omega⟩ := Fin.ext (by simp [Nat.add_assoc])
        rwa [h2] at h⟩)
  invFun pq := altPathJoinHom i pq.1 pq.2
  left_inv f := by
    apply Subtype.ext; ext k; rw [altPathJoinHom_apply]; dsimp only [altPathJoinFun]
    split_ifs with hk <;> [rfl; (congr 1; exact Fin.ext (by dsimp; omega))]
  right_inv pq := by
    refine Prod.ext (Subtype.ext (funext fun k ↦ ?_)) (Subtype.ext (funext fun k ↦ ?_))
    · dsimp only; rw [altPathJoinHom_apply]; dsimp only [altPathJoinFun]
      rw [dite_eq_left (by omega : k.val ≤ i.val)]
    · dsimp only; rw [altPathJoinHom_apply]; dsimp only [altPathJoinFun]
      by_cases hk0 : k.val = 0
      · rw [dite_eq_left (by omega : i.val + k.val ≤ i.val)]
        have hlast : (⟨i.val + k.val, by omega⟩ : Fin (i.val + 1)) = Fin.last i.val :=
          Fin.ext (by simp [hk0])
        rw [hlast, pq.1.2.1, show k = ⟨0, by omega⟩ from Fin.ext hk0, pq.2.2.1]
      · rw [dite_eq_right (by omega : ¬ (i.val + k.val ≤ i.val))]
        exact congrArg pq.2.1 (Fin.ext (by dsimp; omega))

private lemma altPathSplit_card_prod {W : Type*} {G : EdgeColoredGraph W} {m : ℕ} (i : Fin m)
    (y : W) (PA : (Fin i.val → W) → Prop) (PB : W → Prop) :
    Nat.card {f : ColoredHom (altPath m) G //
        PA (fun j : Fin i.val ↦ f ⟨j.val, by omega⟩) ∧ PB (f i.succ) ∧ f i.castSucc = y} =
      Nat.card {p : AltPathPrefix G i.val y // PA (fun j : Fin i.val ↦ p.1 j.castSucc)} *
        Nat.card {q : AltPathSuffix G m i y // PB (q.1 ⟨1, by omega⟩)} := by
  let e := altPathSplitEquiv G m i y
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨f, hpa, hpb, hfy⟩ ↦
        let pq := e ⟨f, hfy⟩
        (⟨pq.1, hpa⟩, ⟨pq.2, by
          change PB (f ⟨i.val + 1, by omega⟩)
          rw [show (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = i.succ from Fin.ext (by simp)]
          exact hpb⟩)
      invFun := fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦
        let f := e.symm (p, q)
        ⟨f.1,
          (congrArg (fun p' : AltPathPrefix G i.val y ↦ fun j : Fin i.val ↦ p'.1 j.castSucc)
            (congrArg Prod.fst (e.apply_symm_apply (p, q)))) ▸ hp,
          by
          have hq1 : PB ((e f).2.1 ⟨1, by omega⟩) :=
            (congrArg (fun q' : AltPathSuffix G m i y ↦ q'.1 ⟨1, by omega⟩)
              (congrArg Prod.snd (e.apply_symm_apply (p, q)))) ▸ hq
          change PB (f.1 ⟨i.val + 1, by omega⟩) at hq1
          rwa [show (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = i.succ from Fin.ext (by simp)] at hq1,
          f.2⟩
      left_inv := fun ⟨f, _, _, hfy⟩ ↦ Subtype.ext <|
        congrArg (fun z : {f : ColoredHom (altPath m) G // f i.castSucc = y} ↦ z.1)
          (e.symm_apply_apply ⟨f, hfy⟩)
      right_inv := fun ⟨⟨p, _⟩, ⟨q, _⟩⟩ ↦ Prod.ext
        (Subtype.ext (Subtype.ext (funext fun k ↦
          congrArg (fun z ↦ z.1.1 k) (e.apply_symm_apply (p, q)))))
        (Subtype.ext (Subtype.ext (funext fun k ↦
          congrArg (fun z ↦ z.2.1 k) (e.apply_symm_apply (p, q))))) }

private lemma altPath_condIndep {W : Type*} [Fintype W] {m : ℕ} (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath m) G)]
    [MeasurableSingletonClass (ColoredHom (altPath m) G)]
    [Nonempty (ColoredHom (altPath m) G)] (i : Fin m) :
    CondIndep (PMF.uniformFintype (ColoredHom (altPath m) G)).toMeasure
      (fun f ↦ f i.succ) (fun f (j : Fin i.val) ↦ f ⟨j.val, by omega⟩)
      (fun f ↦ f i.castSucc) := by
  refine condIndep_of_mul_eq fun x v y ↦ ?_
  let P := (PMF.uniformFintype (ColoredHom (altPath m) G)).toMeasure
  change P.real {f | f i.succ = x ∧ (fun j : Fin i.val ↦ f ⟨j.val, by omega⟩) = v ∧
      f i.castSucc = y} * P.real {f | f i.castSucc = y} =
    P.real {f | f i.succ = x ∧ f i.castSucc = y} *
      P.real {f | (fun j : Fin i.val ↦ f ⟨j.val, by omega⟩) = v ∧ f i.castSucc = y}
  rw [uniformFintype_measureReal_eq_card, uniformFintype_measureReal_eq_card,
    uniformFintype_measureReal_eq_card, uniformFintype_measureReal_eq_card]
  have hc1 : Nat.card {f : ColoredHom (altPath m) G // f i.succ = x ∧
        (fun j : Fin i.val ↦ f ⟨j.val, by omega⟩) = v ∧ f i.castSucc = y} =
      Nat.card {p : AltPathPrefix G i.val y // (fun j : Fin i.val ↦ p.1 j.castSucc) = v} *
        Nat.card {q : AltPathSuffix G m i y // q.1 ⟨1, by omega⟩ = x} := by
    rw [← altPathSplit_card_prod i y (· = v) (· = x)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by tauto)
  have hc2 : Nat.card {f : ColoredHom (altPath m) G // f i.castSucc = y} =
      Nat.card {p : AltPathPrefix G i.val y // True} *
        Nat.card {q : AltPathSuffix G m i y // True} := by
    rw [← altPathSplit_card_prod i y (fun _ ↦ True) (fun _ ↦ True)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have hc3 : Nat.card {f : ColoredHom (altPath m) G // f i.succ = x ∧ f i.castSucc = y} =
      Nat.card {p : AltPathPrefix G i.val y // True} *
        Nat.card {q : AltPathSuffix G m i y // q.1 ⟨1, by omega⟩ = x} := by
    rw [← altPathSplit_card_prod i y (fun _ ↦ True) (· = x)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have hc4 : Nat.card {f : ColoredHom (altPath m) G //
        (fun j : Fin i.val ↦ f ⟨j.val, by omega⟩) = v ∧ f i.castSucc = y} =
      Nat.card {p : AltPathPrefix G i.val y // (fun j : Fin i.val ↦ p.1 j.castSucc) = v} *
        Nat.card {q : AltPathSuffix G m i y // True} := by
    rw [← altPathSplit_card_prod i y (· = v) (fun _ ↦ True)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [hc1, hc2, hc3, hc4]; push_cast; ring

/-- **Path entropy decomposition** (with `[Nonempty (ColoredHom (altPath m) G)]`): for any `m ≥ 1`,
the base-2 Shannon entropy of a uniformly random homomorphism `f` from `altPath m` to `G` equals
`∑ i : Fin m, H(f i, f (i + 1)) - ∑ i : Fin (m - 1), H(f (i + 1))`. -/
theorem entropy2_uniformFintype_altPath {W : Type*} [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {m : ℕ} (hm : 1 ≤ m) (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath m) G)]
    [MeasurableSingletonClass (ColoredHom (altPath m) G)]
    [Nonempty (ColoredHom (altPath m) G)] :
    entropy2 (PMF.uniformFintype (ColoredHom (altPath m) G)).toMeasure id =
      ∑ i : Fin m, entropy2 (PMF.uniformFintype (ColoredHom (altPath m) G)).toMeasure
          (fun f ↦ (f i.castSucc, f i.succ)) -
        ∑ i : Fin (m - 1), entropy2 (PMF.uniformFintype (ColoredHom (altPath m) G)).toMeasure
          (fun f ↦ f ⟨i.val + 1, by omega⟩) := by
  let p := PMF.uniformFintype (ColoredHom (altPath m) G); let P := p.toMeasure
  let X : Fin (m + 1) → ColoredHom (altPath m) G → W := fun k f ↦ f k
  have hId : entropy2 P id = entropy2 P (fun f (k : Fin (m + 1)) ↦ X k f) :=
    (entropy2_comp_injective p DFunLike.coe_injective).symm
  have hChain : entropy2 P (fun f (k : Fin (m + 1)) ↦ X k f) =
      entropy2 P (X 0) + ∑ i : Fin m, condEntropy2 P (X i.succ)
        (fun f (j : Fin i.succ.val) ↦ X ⟨j.val, j.isLt.trans i.succ.isLt⟩ f) :=
    entropy2_pi_fin_succ fun k ↦ (measurable_of_finite (X k)).aemeasurable
  have hStep : ∀ i : Fin m,
      condEntropy2 P (X i.succ)
          (fun f (j : Fin i.succ.val) ↦ X ⟨j.val, j.isLt.trans i.succ.isLt⟩ f) =
        entropy2 P (fun f ↦ (f i.castSucc, f i.succ)) - entropy2 P (fun f ↦ f i.castSucc) := by
    intro i
    let eSplit : (Fin i.succ.val → W) ≃ (Fin i.val → W) × W :=
      { toFun := fun g ↦ (fun j ↦ g ⟨j.val, by
            have hj := j.isLt; have his : i.succ.val = i.val + 1 := Fin.val_succ i; omega⟩,
          g ⟨i.val, by simp⟩)
        invFun := fun ⟨v, y⟩ j ↦ if hj : j.val < i.val then v ⟨j.val, hj⟩ else y
        left_inv := fun g ↦ funext fun ⟨k, hk⟩ ↦ by
          have hk_lt : k < i.val + 1 := by simpa [Fin.val_succ] using hk
          dsimp only; split_ifs with hki
          · rfl
          · have hkeq : k = i.val := by omega
            subst hkeq; rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext
          (funext fun ⟨_, hk⟩ ↦ by dsimp only; rw [dite_eq_left hk])
          (by dsimp only; rw [dite_eq_right (lt_irrefl i.val)]) }
    have hcomp :
        condEntropy2 P (X i.succ)
            (fun f (j : Fin i.succ.val) ↦ X ⟨j.val, j.isLt.trans i.succ.isLt⟩ f) =
          condEntropy2 P (X i.succ)
            (fun f ↦ ((fun j : Fin i.val ↦ f ⟨j.val, by omega⟩), f i.castSucc)) := by
      change _ = condEntropy2 P (X i.succ)
        (eSplit ∘ fun f (j : Fin i.succ.val) ↦ X ⟨j.val, j.isLt.trans i.succ.isLt⟩ f)
      exact (condEntropy2_comp_equiv_right (measurableEquivOfFinite eSplit)
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).symm
    have hdecond :
        condEntropy2 P (X i.succ)
            (fun f ↦ ((fun j : Fin i.val ↦ f ⟨j.val, by omega⟩), f i.castSucc)) =
          condEntropy2 P (X i.succ) (X i.castSucc) :=
      (condEntropy2_prod_right_eq_iff (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).2
        (altPath_condIndep G i)
    have hsub : condEntropy2 P (X i.succ) (X i.castSucc) =
        entropy2 P (fun f ↦ (f i.succ, f i.castSucc)) - entropy2 P (fun f ↦ f i.castSucc) :=
      condEntropy2_eq_sub (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable
    have hswap : entropy2 P (fun f ↦ (f i.succ, f i.castSucc)) =
        entropy2 P (fun f ↦ (f i.castSucc, f i.succ)) := by
      have hfun : (fun f : ColoredHom (altPath m) G ↦ (f i.succ, f i.castSucc)) =
          MeasurableEquiv.prodComm ∘ (fun f ↦ (f i.castSucc, f i.succ)) := rfl
      rw [hfun]
      exact entropy2_comp_equiv MeasurableEquiv.prodComm (measurable_of_finite _).aemeasurable
    rw [hcomp, hdecond, hsub, hswap]
  rw [hId, hChain]; simp_rw [hStep, Finset.sum_sub_distrib]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Fin.sum_univ_succ (n := r) (f := fun i : Fin (r + 1) ↦ entropy2 P (fun f ↦ f i.castSucc))]
  have h0 : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 1 + 1)) := rfl
  have hsuc : ∀ i : Fin r, (i.succ : Fin (r + 1)).castSucc =
      (⟨i.val + 1, by omega⟩ : Fin (r + 1 + 1)) := fun _ ↦ Fin.ext rfl
  simp_rw [h0, hsuc]
  rw [Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel r 1)).toEquiv
    (fun i : Fin (r + 1 - 1) ↦ entropy2 P (fun f ↦ f ⟨i.val + 1, by omega⟩))
    (fun i : Fin r ↦ entropy2 P (fun f ↦ f ⟨i.val + 1, by omega⟩)) fun _ ↦ rfl]
  change entropy2 P (X 0) +
      ((∑ i : Fin (r + 1), entropy2 P (fun f ↦ (f i.castSucc, f i.succ))) -
        (entropy2 P (X 0) + ∑ i : Fin r, entropy2 P (fun f ↦ f ⟨i.val + 1, by omega⟩))) = _
  ring

/-- **Path entropy decomposition**: for any `m ≥ 1` and finite edge-colored graph `G` with
`0 < homCount (altPath m) G`, the base-2 entropy of the uniform distribution `P` on
`ColoredHom (altPath m) G` equals
`∑ i : Fin m, H(f i, f (i + 1)) - ∑ i : Fin (m - 1), H(f (i + 1))`. -/
theorem entropy2_uniform_altPath {W : Type*} [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {m : ℕ} (hm : 1 ≤ m) (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath m) G)]
    [MeasurableSingletonClass (ColoredHom (altPath m) G)]
    (hpos : 0 < homCount (altPath m) G) :
    entropy2 (uniformHomPMF (altPath m) G hpos).toMeasure id =
      ∑ i : Fin m, entropy2 (uniformHomPMF (altPath m) G hpos).toMeasure
          (fun f ↦ (f i.castSucc, f i.succ)) -
        ∑ i : Fin (m - 1), entropy2 (uniformHomPMF (altPath m) G hpos).toMeasure
          (fun f ↦ f ⟨i.val + 1, by omega⟩) := by
  let _ : Nonempty (ColoredHom (altPath m) G) := (Nat.card_pos_iff.mp hpos).1
  simpa only [uniformHomPMF_eq_uniformFintype] using entropy2_uniformFintype_altPath hm G

/-- **Odd alternating-path entropy decomposition**: specialization of `entropy2_uniform_altPath`
to `altPath (2 * k + 1)`. -/
theorem entropy2_uniform_altPath_odd {W : Type*} [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (k : ℕ) (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath (2 * k + 1)) G)]
    [MeasurableSingletonClass (ColoredHom (altPath (2 * k + 1)) G)]
    (hpos : 0 < homCount (altPath (2 * k + 1)) G) :
    entropy2 (uniformHomPMF (altPath (2 * k + 1)) G hpos).toMeasure id =
      ∑ i : Fin (2 * k + 1), entropy2 (uniformHomPMF (altPath (2 * k + 1)) G hpos).toMeasure
          (fun f ↦ (f i.castSucc, f i.succ)) -
        ∑ i : Fin (2 * k), entropy2 (uniformHomPMF (altPath (2 * k + 1)) G hpos).toMeasure
          (fun f ↦ f ⟨i.val + 1, by omega⟩) := by
  have h := entropy2_uniform_altPath (by omega : 1 ≤ 2 * k + 1) G hpos
  rwa [Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel (2 * k) 1)).toEquiv
    (fun i : Fin (2 * k + 1 - 1) ↦ entropy2 (uniformHomPMF (altPath (2 * k + 1)) G hpos).toMeasure
      (fun f ↦ f ⟨i.val + 1, by omega⟩))
    (fun i : Fin (2 * k) ↦ entropy2 (uniformHomPMF (altPath (2 * k + 1)) G hpos).toMeasure
      (fun f ↦ f ⟨i.val + 1, by omega⟩)) fun _ ↦ rfl] at h

end PathEntropy

section ForestEntropyAndCovering

/-- Symmetric base-2 joint entropy of the two endpoint variables along an unordered vertex pair
`e : Sym2 V`. -/
@[expose] def edgePairEntropy {Ω V W : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (P : Measure Ω) (ψ : V → Ω → W) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ entropy2 P (fun ω ↦ (ψ u ω, ψ v ω)), fun u v ↦ by
    dsimp only
    have hfun : (fun ω ↦ (ψ u ω, ψ v ω)) =
        MeasurableEquiv.prodComm ∘ (fun ω ↦ (ψ v ω, ψ u ω)) := rfl
    rw [hfun]
    exact entropy2_comp_equiv MeasurableEquiv.prodComm (measurable_of_finite _).aemeasurable⟩

/-- Definitional unfolding of `edgePairEntropy` on an unordered pair `s(u, v)`. -/
@[simp]
theorem edgePairEntropy_mk {Ω V W : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (P : Measure Ω) (ψ : V → Ω → W) (u v : V) :
    edgePairEntropy P ψ s(u, v) = entropy2 P (fun ω ↦ (ψ u ω, ψ v ω)) := rfl

private def vecSnoc {n : ℕ} {W : Type*} (g : Fin n → W) (c : W) : Fin (n + 1) → W :=
  Fin.snoc (α := fun _ ↦ W) g c

@[simp] private lemma vecSnoc_castSucc {n : ℕ} {W : Type*} (g : Fin n → W) (c : W) (i : Fin n) :
    vecSnoc g c i.castSucc = g i :=
  Fin.snoc_castSucc (α := fun _ ↦ W) (p := g) (x := c) i

@[simp] private lemma vecSnoc_last {n : ℕ} {W : Type*} (g : Fin n → W) (c : W) :
    vecSnoc g c (Fin.last n) = c :=
  Fin.snoc_last (α := fun _ ↦ W) (p := g) (x := c)

private def removeCoordEquiv {n : ℕ} (p : Fin n) (W : Type*) :
    (Fin n → W) ≃ ({j : Fin n // j ≠ p} → W) × W where
  toFun g := (fun j ↦ g j.1, g p)
  invFun ab k := if hk : k = p then ab.2 else ab.1 ⟨k, hk⟩
  left_inv g := funext fun k ↦ by dsimp only; split_ifs with hk <;> [subst hk; skip] <;> rfl
  right_inv ab := Prod.ext (funext fun ⟨_, hj⟩ ↦ by dsimp only; rw [dite_eq_right hj])
    (by dsimp only; rw [dite_eq_left rfl])

private lemma list_split_at_getElem {α : Type*} (S : List α) {n : ℕ} (hn : n < S.length) :
    S = S.take n ++ S[n] :: S.drop (n + 1) := by
  have h1 : S = S.take n ++ S.drop n := (List.take_append_drop n S).symm
  rw [List.drop_eq_getElem_cons hn] at h1; exact h1

private lemma support_preserved_of_lastCases {V W : Type*}
    {H : EdgeColoredGraph V} {G : EdgeColoredGraph W}
    (S : List V) {n : ℕ} (hn : n + 1 ≤ S.length) (g : Fin n → W) (c : W)
    (hg_hom : ∀ (i j : Fin n),
      (H.redGraph.Adj S[i.val] S[j.val] → G.redGraph.Adj (g i) (g j)) ∧
      (H.blueGraph.Adj S[i.val] S[j.val] → G.blueGraph.Adj (g i) (g j)))
    (hlast_red : ∀ j : Fin n, H.redGraph.Adj S[j.val] S[n] → G.redGraph.Adj (g j) c)
    (hlast_blue : ∀ j : Fin n, H.blueGraph.Adj S[j.val] S[n] → G.blueGraph.Adj (g j) c) :
    ∀ (i j : Fin (n + 1)),
      (H.redGraph.Adj S[i.val] S[j.val] → G.redGraph.Adj (vecSnoc g c i) (vecSnoc g c j)) ∧
      (H.blueGraph.Adj S[i.val] S[j.val] → G.blueGraph.Adj (vecSnoc g c i) (vecSnoc g c j)) := by
  let _ := hn; intro i j
  refine i.lastCases ?_ (fun i' ↦ j.lastCases ?_ (fun j' ↦ ?_))
  · refine j.lastCases ?_ (fun j' ↦ ?_)
    · exact ⟨fun h ↦ False.elim (H.redGraph.loopless.irrefl _ h),
        fun h ↦ False.elim (H.blueGraph.loopless.irrefl _ h)⟩
    · simp only [vecSnoc_last, vecSnoc_castSucc]
      exact ⟨fun h ↦ (hlast_red j' h.symm).symm, fun h ↦ (hlast_blue j' h.symm).symm⟩
  · simp only [vecSnoc_last, vecSnoc_castSucc]
    exact ⟨fun h ↦ hlast_red i' h, fun h ↦ hlast_blue i' h⟩
  · simp only [vecSnoc_castSucc]; exact hg_hom i' j'

private lemma snoc_gluedPMF_step {n : ℕ} {α β W : Type*}
    [Finite α] [Fintype β] [Fintype W]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (Y_n : PMF (Fin n → W)) (eBase : (Fin n → W) ≃ α × β) (pBC : PMF (β × W))
    (hmarg : (Y_n.map eBase).map Prod.snd = pBC.map Prod.fst) :
    ∃ Y_succ : PMF (Fin (n + 1) → W),
      (∀ g' ∈ Y_succ.support, ∃ g, g ∈ Y_n.support ∧
        ∃ d : W, pBC ((eBase g).2, d) ≠ 0 ∧ g' = vecSnoc g d) ∧
      Y_succ.map (fun g' ↦ g' (Fin.last n)) = pBC.map Prod.snd ∧
      (∀ i' : Fin n, Y_succ.map (fun g' ↦ g' i'.castSucc) = Y_n.map (fun g ↦ g i')) ∧
      entropy2 Y_succ.toMeasure id =
        entropy2 Y_n.toMeasure id + entropy2 pBC.toMeasure id -
          entropy2 (pBC.map Prod.fst).toMeasure id := by
  let _ := Fintype.ofFinite α
  let pAB := Y_n.map eBase; let Q := gluedPMF pAB pBC hmarg
  let eSnoc : (Fin n → W) × W ≃ (Fin (n + 1) → W) :=
    ⟨fun p ↦ vecSnoc p.1 p.2, fun g ↦ (fun k ↦ g k.castSucc, g (Fin.last n)),
      fun p ↦ Prod.ext (funext fun k ↦ vecSnoc_castSucc p.1 p.2 k) (vecSnoc_last p.1 p.2),
      fun g ↦ Fin.snoc_init_self (α := fun _ ↦ W) g⟩
  let eAssoc : α × β × W ≃ (α × β) × W :=
    ⟨fun x ↦ ((x.1, x.2.1), x.2.2), fun x ↦ (x.1.1, x.1.2, x.2),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  let eSucc : α × β × W ≃ (Fin (n + 1) → W) :=
    eAssoc.trans ((eBase.symm.prodCongr (Equiv.refl W)).trans eSnoc)
  refine ⟨Q.map eSucc, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    obtain ⟨x, hx, hxg⟩ := (PMF.mem_support_map_iff eSucc Q g').mp hg'
    have hxQ : Q x ≠ 0 := (Q.mem_support_iff x).1 hx; rw [gluedPMF_apply] at hxQ
    have hxAB : pAB (x.1, x.2.1) ≠ 0 := fun h0 ↦ by simp [h0] at hxQ
    have hxBC : pBC (x.2.1, x.2.2) ≠ 0 := fun h0 ↦ by simp [h0] at hxQ
    obtain ⟨g, hg, hxg_ab⟩ := (PMF.mem_support_map_iff eBase Y_n (x.1, x.2.1)).mp
      ((pAB.mem_support_iff _).2 hxAB)
    have hbase : eBase.symm (x.1, x.2.1) = g := by rw [← hxg_ab]; exact eBase.symm_apply_apply g
    refine ⟨g, hg, x.2.2, by rwa [congrArg Prod.snd hxg_ab], ?_⟩
    rw [← hxg]; change vecSnoc (eBase.symm (x.1, x.2.1)) x.2.2 = _; rw [hbase]
  · rw [PMF.map_comp]
    have hfn : ((fun g' : Fin (n + 1) → W ↦ g' (Fin.last n)) ∘ eSucc) =
        Prod.snd ∘ (fun x : α × β × W ↦ (x.2.1, x.2.2)) := by
      funext x; exact vecSnoc_last (eBase.symm (x.1, x.2.1)) x.2.2
    rw [hfn, ← PMF.map_comp, gluedPMF_map_right]
  · intro i'; rw [PMF.map_comp]
    have hfn : ((fun g' : Fin (n + 1) → W ↦ g' i'.castSucc) ∘ eSucc) =
        (fun ab ↦ eBase.symm ab i') ∘ (fun x : α × β × W ↦ (x.1, x.2.1)) := by
      funext x; exact vecSnoc_castSucc (eBase.symm (x.1, x.2.1)) x.2.2 i'
    rw [hfn, ← PMF.map_comp, gluedPMF_map_left, PMF.map_comp]
    have hinv : ((fun ab ↦ eBase.symm ab i') ∘ ⇑eBase) = (fun g ↦ g i') :=
      funext fun g ↦ by dsimp; rw [eBase.symm_apply_apply]
    rw [hinv]
  · have hY : entropy2 (Q.map eSucc).toMeasure id = entropy2 Q.toMeasure id := by
      rw [entropy2_map_pmf]; exact entropy2_comp_injective Q eSucc.injective
    have hpAB : entropy2 pAB.toMeasure id = entropy2 Y_n.toMeasure id := by
      rw [entropy2_map_pmf]; exact entropy2_comp_injective Y_n eBase.injective
    rw [hY, entropy2_gluedPMF pAB pBC hmarg, hpAB]

private lemma exists_prefix_forest_pmf {V V' W : Type*} [Finite V]
    [Finite V'] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (H : EdgeColoredGraph V) [DecidableRel H.graph.Adj]
    (F : EdgeColoredGraph V') (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom F G)] [MeasurableSingletonClass (ColoredHom F G)]
    (φ : ColoredHom H F) (P_F : PMF (ColoredHom F G))
    (S : List V) (hS_nodup : S.Nodup) (hS_ord : List.IsOneDegenerateOrder H.graph.Adj S) :
    ∀ (n : ℕ) (hn : n ≤ S.length),
      ∃ Y : PMF (Fin n → W),
        (∀ g ∈ Y.support, ∀ (i j : Fin n),
          (H.redGraph.Adj S[i.val] S[j.val] → G.redGraph.Adj (g i) (g j)) ∧
          (H.blueGraph.Adj S[i.val] S[j.val] → G.blueGraph.Adj (g i) (g j))) ∧
        (∀ i : Fin n, Y.map (fun g ↦ g i) = P_F.map (fun f ↦ f (φ S[i.val]))) ∧
        entropy2 Y.toMeasure id = ∑ k : Fin n,
          ((∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ H.graph.Adj S[p.val] S[k.val]),
            (entropy2 P_F.toMeasure (fun f ↦ (f (φ S[p.val]), f (φ S[k.val]))) -
              entropy2 P_F.toMeasure (fun f ↦ f (φ S[p.val])))) +
          if ∃ p : Fin k.val, H.graph.Adj S[p.val] S[k.val] then 0
          else entropy2 P_F.toMeasure (fun f ↦ f (φ S[k.val]))) := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite V'
  intro n; induction n with
  | zero =>
    intro _
    refine ⟨PMF.pure (fun i : Fin 0 ↦ Fin.elim0 i),
      fun _ _ i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    rw [entropy2_toMeasure_pmf, pmfShannonEntropyReal_pure, zero_div, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ n ih =>
    intro hn
    obtain ⟨Y_n, hsupp_n, hmarg_n, hent_n⟩ := ih (Nat.le_of_succ_le hn)
    let z : V := S[n]
    have hent_prefix :
        ∑ k : Fin (n + 1),
            ((∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ H.graph.Adj S[p.val] S[k.val]),
              (entropy2 P_F.toMeasure (fun f ↦ (f (φ S[p.val]), f (φ S[k.val]))) -
                entropy2 P_F.toMeasure (fun f ↦ f (φ S[p.val])))) +
            if ∃ p : Fin k.val, H.graph.Adj S[p.val] S[k.val] then 0
            else entropy2 P_F.toMeasure (fun f ↦ f (φ S[k.val]))) =
          entropy2 Y_n.toMeasure id +
            ((∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ H.graph.Adj S[p.val] z),
              (entropy2 P_F.toMeasure (fun f ↦ (f (φ S[p.val]), f (φ z))) -
                entropy2 P_F.toMeasure (fun f ↦ f (φ S[p.val])))) +
            if ∃ p : Fin n, H.graph.Adj S[p.val] z then 0
            else entropy2 P_F.toMeasure (fun f ↦ f (φ z))) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.val_castSucc, Fin.val_last]
      rw [← hent_n]
    by_cases hadj : ∃ p : Fin n, H.graph.Adj S[p.val] z
    · obtain ⟨p, hp⟩ := hadj
      have hp_uniq : ∀ q : Fin n, H.graph.Adj S[q.val] z → q = p := fun q hq ↦ by
        have heq := (List.isOneDegenerateOrder_iff.mp hS_ord) (S.take n) z (S.drop (n + 1))
          (list_split_at_getElem S hn) S[q.val]
          (List.mem_take_iff_getElem.mpr ⟨q.val, by simp; omega, rfl⟩)
          S[p.val] (List.mem_take_iff_getElem.mpr ⟨p.val, by simp; omega, rfl⟩)
          hq.symm hp.symm
        exact Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp heq)
      let eBase := removeCoordEquiv p W
      let pBC : PMF (W × W) := P_F.map (fun f ↦ (f (φ S[p.val]), f (φ z)))
      have hmarg : (Y_n.map eBase).map Prod.snd = pBC.map Prod.fst := by
        rw [PMF.map_comp, PMF.map_comp]; exact hmarg_n p
      obtain ⟨Y_succ, hsupp_s, hlast_s, hcast_s, hent_s⟩ := snoc_gluedPMF_step Y_n eBase pBC hmarg
      refine ⟨Y_succ, ?_, ?_, ?_⟩
      · intro g' hg'
        obtain ⟨g, hg, d, hd, rfl⟩ := hsupp_s g' hg'
        obtain ⟨f, _, hfd⟩ := (PMF.mem_support_map_iff
          (fun f : ColoredHom F G ↦ (f (φ S[p.val]), f (φ z))) P_F ((eBase g).2, d)).mp
          ((pBC.mem_support_iff _).2 hd)
        have hfp : f (φ S[p.val]) = g p := congrArg Prod.fst hfd
        have hfz : f (φ S[n]) = d := congrArg Prod.snd hfd
        refine support_preserved_of_lastCases S hn g d (hsupp_n g hg) ?_ ?_
        · intro q hq; obtain rfl := hp_uniq q (H.redGraph_le hq)
          simpa [hfp, hfz] using f.map_red_adj (φ.map_red_adj hq)
        · intro q hq; obtain rfl := hp_uniq q (H.blueGraph_le hq)
          simpa [hfp, hfz] using f.map_blue_adj (φ.map_blue_adj hq)
      · intro i; refine i.lastCases ?_ (fun i' ↦ ?_)
        · have hS : S[(Fin.last n : Fin (n + 1)).val] = z := by simp [z]
          rw [hS, hlast_s, PMF.map_comp]; rfl
        · have hS : S[(i'.castSucc : Fin (n + 1)).val] = S[i'.val] := rfl
          rw [hS, hcast_s, hmarg_n i']
      · have hfilt : Finset.univ.filter (fun q : Fin n ↦ H.graph.Adj S[q.val] z) = {p} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨hp_uniq q, fun h ↦ h ▸ hp⟩
        have hite : (if ∃ p : Fin n, H.graph.Adj S[p.val] z then (0 : ℝ) else
            entropy2 P_F.toMeasure (fun f ↦ f (φ z))) = 0 :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨p, hp⟩ h
        rw [hent_prefix, hfilt, Finset.sum_singleton, hite, add_zero, hent_s,
          entropy2_map_pmf, PMF.map_comp, entropy2_map_pmf]
        have hf : Prod.fst ∘ (fun f : ColoredHom F G ↦ (f (φ S[p.val]), f (φ z))) =
            fun f ↦ f (φ S[p.val]) := rfl
        rw [hf]
        ring
    · let eBase : (Fin n → W) ≃ (Fin n → W) × Unit := (Equiv.prodPUnit (Fin n → W)).symm
      let pBC : PMF (Unit × W) := P_F.map (fun f ↦ ((), f (φ z)))
      have hmarg : (Y_n.map eBase).map Prod.snd = pBC.map Prod.fst := by
        ext ⟨⟩
        simp only [PMF.map_comp, PMF.map_apply, ↓reduceIte, Y_n.tsum_coe, pBC.tsum_coe]
      obtain ⟨Y_succ, hsupp_s, hlast_s, hcast_s, hent_s⟩ := snoc_gluedPMF_step Y_n eBase pBC hmarg
      refine ⟨Y_succ, ?_, ?_, ?_⟩
      · intro g' hg'
        obtain ⟨g, hg, d, _, rfl⟩ := hsupp_s g' hg'
        refine support_preserved_of_lastCases S hn g d (hsupp_n g hg) ?_ ?_
        · intro q hq; exact False.elim (hadj ⟨q, H.redGraph_le hq⟩)
        · intro q hq; exact False.elim (hadj ⟨q, H.blueGraph_le hq⟩)
      · intro i; refine i.lastCases ?_ (fun i' ↦ ?_)
        · have hS : S[(Fin.last n : Fin (n + 1)).val] = z := by simp [z]
          rw [hS, hlast_s, PMF.map_comp]; rfl
        · have hS : S[(i'.castSucc : Fin (n + 1)).val] = S[i'.val] := rfl
          rw [hS, hcast_s, hmarg_n i']
      · have hfilt : Finset.univ.filter (fun q : Fin n ↦ H.graph.Adj S[q.val] z) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          exact fun hq ↦ hadj ⟨q, hq⟩
        have hpBC : entropy2 pBC.toMeasure id = entropy2 P_F.toMeasure (fun f ↦ f (φ z)) := by
          rw [entropy2_map_pmf]; let eUnit : Unit × W ≃ W := Equiv.punitProd W
          change entropy2 P_F.toMeasure (eUnit.symm ∘ fun f ↦ f (φ z)) = _
          exact entropy2_comp_equiv (measurableEquivOfFinite eUnit.symm)
            (measurable_of_finite _).aemeasurable
        have hpB : entropy2 (pBC.map Prod.fst).toMeasure id = 0 := by
          have : (pBC.map Prod.fst) = PMF.pure () := by
            ext ⟨⟩
            rw [PMF.map_apply, PMF.pure_apply]
            have h1 : (∑' a : Unit × W, if () = a.1 then pBC a else 0) =
                ∑' a : Unit × W, pBC a :=
              tsum_congr fun a ↦ ite_eq_left_iff.mpr fun h ↦ absurd (PUnit.eq_punit _) h
            simpa only [Set.mem_singleton_iff, ↓reduceIte] using h1.trans pBC.tsum_coe
          rw [this, entropy2_toMeasure_pmf, pmfShannonEntropyReal_pure, zero_div]
        have hite : (if ∃ p : Fin n, H.graph.Adj S[p.val] z then (0 : ℝ) else
            entropy2 P_F.toMeasure (fun f ↦ f (φ z))) =
            entropy2 P_F.toMeasure (fun f ↦ f (φ z)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hadj
        rw [hent_prefix, hfilt, Finset.sum_empty, zero_add, hite, hent_s, hpBC, hpB]; ring

private lemma isOneDegenerateOrder_before_unique {V : Type*} {G : SimpleGraph V}
    (S : List V) (hS_nodup : S.Nodup) (hS_ord : List.IsOneDegenerateOrder G.Adj S)
    {k : Fin S.length} {p q : Fin k.val}
    (hp : G.Adj S[p.val] S[k.val]) (hq : G.Adj S[q.val] S[k.val]) : p = q := by
  have hp' : S[p.val] ∈ S.take k.val :=
    List.mem_take_iff_getElem.mpr ⟨p.val, lt_min p.isLt (p.isLt.trans k.isLt), rfl⟩
  have hq' : S[q.val] ∈ S.take k.val :=
    List.mem_take_iff_getElem.mpr ⟨q.val, lt_min q.isLt (q.isLt.trans k.isLt), rfl⟩
  have heq := (List.isOneDegenerateOrder_iff.mp hS_ord) (S.take k.val) S[k.val]
    (S.drop (k.val + 1)) (list_split_at_getElem S k.isLt) S[p.val] hp' S[q.val] hq'
    hp.symm hq.symm
  exact Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp heq)

private lemma forest_sum_rearrange {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : List V) (hS_nodup : S.Nodup) (hS_ord : List.IsOneDegenerateOrder G.Adj S)
    (hS_mem : ∀ v : V, v ∈ S) (pairVal : Sym2 V → ℝ) (vertVal : V → ℝ) :
    ∑ k : Fin S.length,
        ((∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]),
          (pairVal s(S[p.val], S[k.val]) - vertVal S[p.val])) +
        if ∃ p : Fin k.val, G.Adj S[p.val] S[k.val] then 0 else vertVal S[k.val]) =
      ∑ e ∈ G.edgeFinset, pairVal e -
        ∑ v : V, ((G.degree v : ℝ) - 1) * vertVal v := by
  let eS : Fin S.length ≃ V := Equiv.ofBijective (fun k : Fin S.length ↦ S[k.val])
    ⟨fun a b hab ↦ Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp hab),
      fun v ↦ let ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hS_mem v); ⟨⟨k, hk⟩, hkv⟩⟩
  have hsplit1 :
      ∑ k : Fin S.length,
          ((∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]),
            (pairVal s(S[p.val], S[k.val]) - vertVal S[p.val])) +
          if ∃ p : Fin k.val, G.Adj S[p.val] S[k.val] then 0 else vertVal S[k.val]) =
        (∑ k : Fin S.length,
          ∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]),
            pairVal s(S[p.val], S[k.val])) -
        (∑ k : Fin S.length,
          ∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]),
            vertVal S[p.val]) +
        (∑ k : Fin S.length,
          if ∃ p : Fin k.val, G.Adj S[p.val] S[k.val] then 0 else vertVal S[k.val]) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hEdgeSum :
      ∑ k : Fin S.length,
          ∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]),
            pairVal s(S[p.val], S[k.val]) =
        ∑ e ∈ G.edgeFinset, pairVal e := by
    rw [← Finset.sum_sigma (s := Finset.univ)
      (t := fun k : Fin S.length ↦ Finset.univ.filter (fun p : Fin k.val ↦
        G.Adj S[p.val] S[k.val]))
      (f := fun x ↦ pairVal s(S[x.2.val], S[x.1.val]))]
    refine Finset.sum_bij (fun x _ ↦ s(S[x.2.val], S[x.1.val])) ?_ ?_ ?_ ?_
    · intro x hx; rw [G.mem_edgeFinset]
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
    · rintro ⟨k₁, p₁⟩ _ ⟨k₂, p₂⟩ _ heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hp, hk⟩ | ⟨hpk, hkp⟩
      · obtain rfl : k₁ = k₂ := Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp hk)
        obtain rfl : p₁ = p₂ := Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp hp); rfl
      · have := (List.Nodup.getElem_inj_iff hS_nodup).mp hkp
        have := (List.Nodup.getElem_inj_iff hS_nodup).mp hpk; omega
    · intro e he; induction e using Sym2.ind with | _ u v =>
      have hadj := G.mem_edgeFinset.mp he
      have hij : eS.symm u ≠ eS.symm v :=
        fun h ↦ G.ne_of_adj hadj (eS.symm.injective h)
      have hi : S[(eS.symm u).val] = u := eS.apply_symm_apply u
      have hj : S[(eS.symm v).val] = v := eS.apply_symm_apply v
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · refine ⟨⟨eS.symm v, ⟨(eS.symm u).val, hlt⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi, hj]⟩⟩, ?_⟩
        exact congrArg₂ Sym2.mk hi hj
      · refine ⟨⟨eS.symm u, ⟨(eS.symm v).val, hgt⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi, hj]; exact hadj.symm⟩⟩, ?_⟩
        exact (congrArg₂ Sym2.mk hj hi).trans Sym2.eq_swap
    · intro _ _; rfl
  let dAfter : Fin S.length → ℕ := fun j ↦
    (Finset.univ.filter (fun k : Fin S.length ↦
      j.val < k.val ∧ G.Adj S[j.val] S[k.val])).card
  let dBefore : Fin S.length → ℕ := fun k ↦
    (Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val])).card
  have hAfter :
      ∑ k : Fin S.length,
          ∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]),
            vertVal S[p.val] =
        ∑ j : Fin S.length, (dAfter j : ℝ) * vertVal S[j.val] := by
    have hk : ∀ k : Fin S.length,
        ∑ p ∈ Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]),
          vertVal S[p.val] =
        ∑ j : Fin S.length,
          if j.val < k.val ∧ G.Adj S[j.val] S[k.val] then vertVal S[j.val] else 0 := by
      intro k
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.val, p.isLt.trans k.isLt⟩) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.isLt, (Finset.mem_filter.mp hp).2⟩
      · intro a _ b _ hab
        exact Fin.ext (congrArg (Fin.val : Fin S.length → ℕ) hab)
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hj'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.2⟩, rfl⟩
      · intro _ _; rfl
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdBefore_le : ∀ k : Fin S.length, dBefore k ≤ 1 := fun k ↦
    Finset.card_le_one.mpr fun p hp q hq ↦
      isOneDegenerateOrder_before_unique S hS_nodup hS_ord
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hBefore :
      (∑ k : Fin S.length,
          if ∃ p : Fin k.val, G.Adj S[p.val] S[k.val] then 0 else vertVal S[k.val]) =
        ∑ k : Fin S.length, (1 - (dBefore k : ℝ)) * vertVal S[k.val] := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hex : ∃ p : Fin k.val, G.Adj S[p.val] S[k.val]
    · obtain ⟨p, hp⟩ := hex
      have hdeq : dBefore k = 1 := le_antisymm (hdBefore_le k)
        (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨p, hp⟩ h, hdeq]
      ring
    · have hfilt : Finset.univ.filter (fun p : Fin k.val ↦ G.Adj S[p.val] S[k.val]) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hp ↦ hex ⟨p, hp⟩
      have hd0 : dBefore k = 0 := by simp [dBefore, hfilt]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex, hd0]
      ring
  have hDegSum : ∀ j : Fin S.length, dBefore j + dAfter j = G.degree S[j.val] := by
    intro j
    let eN : {p : Fin j.val // G.Adj S[p.val] S[j.val]} ⊕
        {k : Fin S.length // j.val < k.val ∧ G.Adj S[j.val] S[k.val]} ≃
        G.neighborSet S[j.val] :=
      { toFun := fun | Sum.inl p => ⟨S[p.1.val], p.2.symm⟩ | Sum.inr k => ⟨S[k.1.val], k.2.2⟩
        invFun := fun ⟨w, hw⟩ ↦
          let k := eS.symm w; have hkval : S[k.val] = w := eS.apply_symm_apply w
          have hne : k ≠ j := fun heq ↦ G.ne_of_adj hw (by subst heq; exact hkval)
          if hlt : k.val < j.val then Sum.inl ⟨⟨k.val, hlt⟩, by rw [hkval]; exact hw.symm⟩
          else Sum.inr ⟨k, Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm,
            by rw [hkval]; exact hw⟩
        left_inv := fun
          | Sum.inl ⟨p, _⟩ => by
            have hsym : eS.symm S[p.val] = ⟨p.val, p.isLt.trans j.isLt⟩ :=
              eS.symm_apply_eq.mpr rfl
            have hlt : (eS.symm S[p.val]).val < j.val := by rw [hsym]; exact p.isLt
            dsimp only; rw [dite_eq_left hlt]
            exact congrArg Sum.inl (Subtype.ext (Fin.ext (by simp [hsym])))
          | Sum.inr ⟨k, hk1, _⟩ => by
            have hsym : eS.symm S[k.val] = k := eS.symm_apply_eq.mpr rfl
            have hlt : ¬ (eS.symm S[k.val]).val < j.val := by
              rw [hsym]; exact not_lt.mpr hk1.le
            dsimp only; rw [dite_eq_right hlt]
            exact congrArg Sum.inr (Subtype.ext hsym)
        right_inv := fun ⟨w, _⟩ ↦ by
          dsimp only; split_ifs <;> exact Subtype.ext (eS.apply_symm_apply w) }
    have hc := Fintype.card_congr eN
    rw [Fintype.card_sum, SimpleGraph.card_neighborSet_eq_degree,
      Fintype.card_subtype, Fintype.card_subtype] at hc
    exact hc
  have hVertSum :
      (∑ j : Fin S.length, (1 - (dBefore j : ℝ)) * vertVal S[j.val]) -
          ∑ j : Fin S.length, (dAfter j : ℝ) * vertVal S[j.val] =
        - ∑ v : V, ((G.degree v : ℝ) - 1) * vertVal v := by
    rw [← Finset.sum_sub_distrib, ← eS.sum_comp (fun v ↦ ((G.degree v : ℝ) - 1) * vertVal v),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : (dBefore j : ℝ) + (dAfter j : ℝ) = (G.degree S[j.val] : ℝ) := by
      exact_mod_cast hDegSum j
    change (1 - (dBefore j : ℝ)) * vertVal S[j.val] -
        (dAfter j : ℝ) * vertVal S[j.val] =
      -(((G.degree S[j.val] : ℝ) - 1) * vertVal S[j.val])
    rw [← hd]; ring
  rw [hsplit1, hEdgeSum, hAfter, hBefore]; linarith

/-- Given an acyclic finite edge-colored graph `H`, a color-preserving homomorphism
`φ : ColoredHom H F`, and a probability mass function `P_F` on `ColoredHom F G`, there exists a
probability mass function `Y : PMF (V → W)` supported on valid `ColoredHom H G` maps whose
base-2 entropy equals `∑ e ∈ H.graph.edgeFinset, edgePairEntropy P_F.toMeasure (fun v f ↦
f (φ v)) e - ∑ v, (deg_H(v) - 1) * entropy2 P_F.toMeasure (fun f ↦ f (φ v))`. -/
theorem exists_forest_pmf_entropy2 {V V' W : Type*} [Fintype V] [DecidableEq V]
    [Finite V'] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (H : EdgeColoredGraph V) [DecidableRel H.graph.Adj]
    (hH_acyc : H.graph.IsAcyclic) (F : EdgeColoredGraph V') (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom F G)] [MeasurableSingletonClass (ColoredHom F G)]
    (φ : ColoredHom H F) (P_F : PMF (ColoredHom F G)) :
    ∃ Y : PMF (V → W),
      (∀ g ∈ Y.support, ∃ h : ColoredHom H G, (h : V → W) = g) ∧
      entropy2 Y.toMeasure id =
        ∑ e ∈ H.graph.edgeFinset, edgePairEntropy P_F.toMeasure (fun v f ↦ f (φ v)) e -
          ∑ v : V, ((H.graph.degree v : ℝ) - 1) *
            entropy2 P_F.toMeasure (fun f ↦ f (φ v)) := by
  let _ := Fintype.ofFinite V'
  let l : List V := Finset.univ.toList; have hl : l.Nodup := Finset.nodup_toList Finset.univ
  obtain ⟨S, hS_perm, hS_ord⟩ := List.exists_perm_isOneDegenerateOrder hl
    (hH_acyc.embedding ⟨⟨Subtype.val, Subtype.coe_injective⟩, Iff.rfl⟩)
  have hS_nodup : S.Nodup := hS_perm.nodup_iff.mpr hl
  have hS_mem : ∀ v : V, v ∈ S := fun v ↦
    hS_perm.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ v))
  let eS : Fin S.length ≃ V := Equiv.ofBijective (fun k : Fin S.length ↦ S[k.val])
    ⟨fun a b hab ↦ Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp hab),
      fun v ↦ let ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hS_mem v); ⟨⟨k, hk⟩, hkv⟩⟩
  obtain ⟨Y_len, hsupp_len, _, hent_len⟩ :=
    exists_prefix_forest_pmf H F G φ P_F S hS_nodup hS_ord S.length le_rfl
  let eFun : (Fin S.length → W) ≃ (V → W) :=
    ⟨fun g v ↦ g (eS.symm v), fun h k ↦ h (eS k),
      fun g ↦ funext fun k ↦ congrArg g (eS.symm_apply_apply k),
      fun h ↦ funext fun v ↦ congrArg h (eS.apply_symm_apply v)⟩
  let Y : PMF (V → W) := Y_len.map eFun
  refine ⟨Y, ?_, ?_⟩
  · intro h hh; obtain ⟨g, hg, hgh⟩ := (PMF.mem_support_map_iff eFun Y_len h).mp hh
    refine ⟨(ColoredHom.equivSubtype H G).symm ⟨h, fun u v ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩⟩, rfl⟩
    · have hu : S[(eS.symm u).val] = u := eS.apply_symm_apply u
      have hv : S[(eS.symm v).val] = v := eS.apply_symm_apply v
      simpa [← hgh, eFun] using (hsupp_len g hg (eS.symm u) (eS.symm v)).1 (by rwa [hu, hv])
    · have hu : S[(eS.symm u).val] = u := eS.apply_symm_apply u
      have hv : S[(eS.symm v).val] = v := eS.apply_symm_apply v
      simpa [← hgh, eFun] using (hsupp_len g hg (eS.symm u) (eS.symm v)).2 (by rwa [hu, hv])
  · have hY_ent : entropy2 Y.toMeasure id = entropy2 Y_len.toMeasure id := by
      rw [entropy2_map_pmf]; exact entropy2_comp_injective Y_len eFun.injective
    rw [hY_ent, hent_len]
    simp_rw [← edgePairEntropy_mk P_F.toMeasure (fun v f ↦ f (φ v))]
    exact forest_sum_rearrange H.graph S hS_nodup hS_ord hS_mem
      (edgePairEntropy P_F.toMeasure (fun v f ↦ f (φ v)))
      (fun v ↦ entropy2 P_F.toMeasure (fun f ↦ f (φ v)))

private def altPathEdgeEquivFin {m : ℕ} : Fin m ≃ (altPath m).graph.edgeSet where
  toFun i := ⟨s(i.castSucc, i.succ), altPath_adj.mpr (Or.inl rfl)⟩
  invFun e :=
    let i := e.1.lift ⟨fun u v ↦ min u.val v.val, fun _ _ ↦ min_comm _ _⟩
    ⟨i, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      change (altPath m).graph.Adj u v at he
      rcases altPath_adj.mp he with huv | hvu
      · have : min u.val v.val = u.val := min_eq_left (by omega)
        change min u.val v.val < m; omega
      · have : min u.val v.val = v.val := min_eq_right (by omega)
        change min u.val v.val < m; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv e := by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    change (altPath m).graph.Adj u v at he; apply Subtype.ext
    rcases altPath_adj.mp he with huv | hvu
    · have hmin : min u.val v.val = u.val := min_eq_left (by omega)
      simp [show (⟨min u.val v.val, by omega⟩ : Fin m).castSucc = u from Fin.ext (by simp [hmin]),
        show (⟨min u.val v.val, by omega⟩ : Fin m).succ = v from Fin.ext (by simp [hmin, huv])]
    · have hmin : min u.val v.val = v.val := min_eq_right (by omega)
      simp [show (⟨min u.val v.val, by omega⟩ : Fin m).castSucc = v from Fin.ext (by simp [hmin]),
        show (⟨min u.val v.val, by omega⟩ : Fin m).succ = u from Fin.ext (by simp [hmin, hvu]),
        Sym2.eq_swap]

private def altPathDartEquivSum (m : ℕ) : Fin m ⊕ Fin m ≃ (altPath m).graph.Dart where
  toFun
    | Sum.inl i => ⟨(i.castSucc, i.succ), altPath_adj.mpr (Or.inl rfl)⟩
    | Sum.inr i => ⟨(i.succ, i.castSucc), altPath_adj.mpr (Or.inr rfl)⟩
  invFun d :=
    if h : d.fst.val < d.snd.val then
      Sum.inl ⟨d.fst.val, by rcases altPath_adj.mp d.adj with h1 | h2 <;> omega⟩
    else Sum.inr ⟨d.snd.val, by rcases altPath_adj.mp d.adj with h1 | h2 <;> omega⟩
  left_inv | Sum.inl _ => by simp | Sum.inr _ => by simp
  right_inv d := by
    dsimp only; rcases altPath_adj.mp d.adj with h1 | h2
    · rw [dite_eq_left (by omega : d.fst.val < d.snd.val)]; ext <;> simp [h1]
    · rw [dite_eq_right (by omega : ¬ d.fst.val < d.snd.val)]; ext <;> simp [h2]

/-- Algebraic double-counting identity: if `φ : ColoredHom H (altPath m)` (`m ≥ 1`) covers every
vertex and every edge of `altPath m` exactly `c` times, then the forest entropy expression
`∑ e ∈ H.graph.edgeFinset, edgePairEntropy P (fun v f ↦ f (φ v)) e - ∑ v, (deg_H(v) - 1) *
entropy2 P (fun f ↦ f (φ v))` equals `c * entropy2 P id`, where `P` is the uniform distribution on
`ColoredHom (altPath m) G`. -/
theorem forest_entropy2_eq_mul_of_covers {V W : Type*} [Fintype V]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (H : EdgeColoredGraph V) [DecidableRel H.graph.Adj]
    {m : ℕ} (hm : 1 ≤ m) (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath m) G)]
    [MeasurableSingletonClass (ColoredHom (altPath m) G)]
    (hpos : 0 < homCount (altPath m) G)
    (φ : ColoredHom H (altPath m)) (c : ℕ)
    (hv : ∀ v : Fin (m + 1), coversVertexTimes φ v c)
    (he : ∀ e : (altPath m).graph.edgeSet, coversEdgeTimes φ e c) :
    let P := (uniformHomPMF (altPath m) G hpos).toMeasure
    ∑ e ∈ H.graph.edgeFinset, edgePairEntropy P (fun v f ↦ f (φ v)) e -
        ∑ v : V, ((H.graph.degree v : ℝ) - 1) *
          entropy2 P (fun f ↦ f (φ v)) =
      (c : ℝ) * entropy2 P id := by
  classical
  dsimp only
  let P := (uniformHomPMF (altPath m) G hpos).toMeasure
  let ψ : V → ColoredHom (altPath m) G → W := fun v f ↦ f (φ v)
  let h : Fin (m + 1) → ℝ := fun i ↦ entropy2 P (fun f ↦ f i)
  let edgePairAlt : Sym2 (Fin (m + 1)) → ℝ := edgePairEntropy P (fun i f ↦ f i)
  have hEdgeFiber : ∀ e₀ ∈ (altPath m).graph.edgeFinset,
      ((H.graph.edgeFinset.filter (fun e ↦ Sym2.map φ e = e₀)).card : ℝ) = (c : ℝ) := by
    intro e₀ he₀
    have hc := he ⟨e₀, (altPath m).graph.mem_edgeFinset.mp he₀⟩
    rw [coversEdgeTimes_def, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    rw [← hc]; congr 1
    refine Finset.card_bij (fun e he' ↦ (⟨e, H.graph.mem_edgeFinset.mp
        (Finset.mem_filter.mp he').1⟩ : H.graph.edgeSet)) ?_ ?_ ?_
    · intro e he'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩
    · intro _ _ _ _ heq; exact congrArg Subtype.val heq
    · rintro ⟨e, he'⟩ hb
      exact ⟨e, Finset.mem_filter.mpr ⟨H.graph.mem_edgeFinset.mpr he',
        (Finset.mem_filter.mp hb).2⟩, Subtype.ext rfl⟩
  have hEdges :
      ∑ e ∈ H.graph.edgeFinset, edgePairEntropy P ψ e =
        (c : ℝ) * ∑ i : Fin m, entropy2 P (fun f ↦ (f i.castSucc, f i.succ)) := by
    have hEdgeMap : ∀ e ∈ H.graph.edgeFinset,
        edgePairEntropy P ψ e = edgePairAlt (Sym2.map φ e) := by
      intro e _; induction e using Sym2.ind with | _ u v => rfl
    calc
      ∑ e ∈ H.graph.edgeFinset, edgePairEntropy P ψ e
          = ∑ e ∈ H.graph.edgeFinset, edgePairAlt (Sym2.map φ e) := Finset.sum_congr rfl hEdgeMap
      _ = ∑ e₀ ∈ (altPath m).graph.edgeFinset,
            ∑ e ∈ H.graph.edgeFinset.filter (fun e ↦ Sym2.map φ e = e₀),
              edgePairAlt (Sym2.map φ e) := by
            rw [← Finset.sum_fiberwise_of_maps_to (t := (altPath m).graph.edgeFinset)
              (g := Sym2.map φ) (fun e he' ↦ by
                rw [(altPath m).graph.mem_edgeFinset]
                induction e using Sym2.ind with | _ u v =>
                rw [Sym2.map_mk]; exact φ.map_adj (H.graph.mem_edgeFinset.mp he'))]
      _ = ∑ e₀ ∈ (altPath m).graph.edgeFinset, (c : ℝ) * edgePairAlt e₀ := by
            refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
            have hcon : ∀ e ∈ H.graph.edgeFinset.filter (fun e ↦ Sym2.map φ e = e₀),
                edgePairAlt (Sym2.map φ e) = edgePairAlt e₀ := fun e he' ↦ by
              rw [(Finset.mem_filter.mp he').2]
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hEdgeFiber e₀ he₀]
      _ = (c : ℝ) * ∑ e₀ ∈ (altPath m).graph.edgeFinset, edgePairAlt e₀ := by rw [← Finset.mul_sum]
      _ = (c : ℝ) * ∑ i : Fin m, entropy2 P (fun f ↦ (f i.castSucc, f i.succ)) := by
            congr 1; rw [← Finset.sum_coe_sort (altPath m).graph.edgeFinset]
            let eFin : Fin m ≃ (altPath m).graph.edgeFinset :=
              altPathEdgeEquivFin.trans
                ⟨fun e ↦ ⟨e.1, (altPath m).graph.mem_edgeFinset.mpr e.2⟩,
                 fun e ↦ ⟨e.1, (altPath m).graph.mem_edgeFinset.mp e.2⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
            exact (Fintype.sum_equiv eFin (fun i ↦ edgePairAlt (eFin i).1)
              (fun e₀ ↦ edgePairAlt e₀.1) (fun _ ↦ rfl)).symm
  have hDart :
      ∑ v : V, (H.graph.degree v : ℝ) * h (φ v) =
        (c : ℝ) * (∑ i : Fin m, h i.castSucc + ∑ i : Fin m, h i.succ) := by
    have hV_dart :
        ∑ v : V, (H.graph.degree v : ℝ) * h (φ v) = ∑ d : H.graph.Dart, h (φ d.fst) := by
      have hfib : ∀ v : V, (H.graph.degree v : ℝ) * h (φ v) =
          ∑ d ∈ Finset.univ.filter (fun d : H.graph.Dart ↦ d.fst = v), h (φ d.fst) := fun v ↦ by
        have hc : ∀ d ∈ Finset.univ.filter (fun d : H.graph.Dart ↦ d.fst = v),
            h (φ d.fst) = h (φ v) := fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
        congr 2; exact (SimpleGraph.dart_fst_fiber_card_eq_degree (G := H.graph) v).symm
      simp_rw [hfib]
      exact Finset.sum_fiberwise Finset.univ (fun d : H.graph.Dart ↦ d.fst)
        (fun d : H.graph.Dart ↦ h (φ d.fst))
    let mapDart : H.graph.Dart → (altPath m).graph.Dart :=
      fun d ↦ ⟨(φ d.fst, φ d.snd), φ.map_adj d.adj⟩
    have hDart_fib : ∀ d₀ : (altPath m).graph.Dart,
        ((Finset.univ.filter (fun d : H.graph.Dart ↦ mapDart d = d₀)).card : ℝ) = (c : ℝ) := by
      intro d₀
      have hc := he ⟨d₀.edge, d₀.edge_mem⟩; rw [coversEdgeTimes_def] at hc
      let toEdge : {d : H.graph.Dart // mapDart d = d₀} →
          {e' : H.graph.edgeSet // Sym2.map φ e'.1 = d₀.edge} := fun d ↦
        ⟨⟨d.1.edge, d.1.edge_mem⟩, by
          have h1 : φ d.1.fst = d₀.fst := congrArg (fun x : (altPath m).graph.Dart ↦ x.fst) d.2
          have h2 : φ d.1.snd = d₀.snd := congrArg (fun x : (altPath m).graph.Dart ↦ x.snd) d.2
          change Sym2.map φ s(d.1.fst, d.1.snd) = s(d₀.fst, d₀.snd); rw [Sym2.map_mk, h1, h2]⟩
      have hbij : Function.Bijective toEdge := by
        constructor
        · rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
          have hs : s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) := congrArg (fun x ↦ x.1.1) heq
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨hf, hs⟩ | ⟨hf, _⟩
          · exact Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext hf hs))
          · exfalso
            have h1 : φ d₁.fst = d₀.fst := congrArg (fun x : (altPath m).graph.Dart ↦ x.fst) hd₁
            have h2 : φ d₂.snd = d₀.snd := congrArg (fun x : (altPath m).graph.Dart ↦ x.snd) hd₂
            exact d₀.adj.ne (h1.symm.trans (hf ▸ h2))
        · rintro ⟨⟨e, he'⟩, hmap⟩; induction e using Sym2.ind with | _ u v =>
          change Sym2.map φ s(u, v) = s(d₀.fst, d₀.snd) at hmap
          rw [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨⟨⟨(u, v), he'⟩, SimpleGraph.Dart.ext _ _ (Prod.ext hu hv)⟩,
              Subtype.ext (Subtype.ext rfl)⟩
          · exact ⟨⟨⟨(v, u), he'.symm⟩, SimpleGraph.Dart.ext _ _ (Prod.ext hv hu)⟩,
              Subtype.ext (Subtype.ext Sym2.eq_swap)⟩
      have hcard := Nat.card_congr (Equiv.ofBijective toEdge hbij)
      rw [hc, Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard; exact_mod_cast hcard
    calc
      ∑ v : V, (H.graph.degree v : ℝ) * h (φ v)
          = ∑ d : H.graph.Dart, h (φ d.fst) := hV_dart
      _ = ∑ d₀ : (altPath m).graph.Dart,
            ∑ d ∈ Finset.univ.filter (fun d : H.graph.Dart ↦ mapDart d = d₀), h (φ d.fst) := by
            rw [← Finset.sum_fiberwise Finset.univ mapDart (fun d : H.graph.Dart ↦ h (φ d.fst))]
      _ = ∑ d₀ : (altPath m).graph.Dart, (c : ℝ) * h d₀.fst := by
            refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
            have hcon : ∀ d ∈ Finset.univ.filter (fun d : H.graph.Dart ↦ mapDart d = d₀),
                h (φ d.fst) = h d₀.fst := fun d hd ↦ by
              have h1 : φ d.fst = d₀.fst :=
                congrArg (fun x : (altPath m).graph.Dart ↦ x.fst) (Finset.mem_filter.mp hd).2
              change h (φ d.fst) = h d₀.fst; rw [h1]
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hDart_fib d₀]
      _ = (c : ℝ) * ∑ d₀ : (altPath m).graph.Dart, h d₀.fst := by rw [← Finset.mul_sum]
      _ = (c : ℝ) * (∑ i : Fin m, h i.castSucc + ∑ i : Fin m, h i.succ) := by
            congr 1; rw [← Fintype.sum_equiv (altPathDartEquivSum m) _
              (fun d₀ : (altPath m).graph.Dart ↦ h d₀.fst) (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
  have hVert : ∑ v : V, h (φ v) = (c : ℝ) * ∑ i : Fin (m + 1), h i := by
    calc
      ∑ v : V, h (φ v)
          = ∑ i : Fin (m + 1), ∑ v ∈ Finset.univ.filter (fun v : V ↦ φ v = i), h (φ v) := by
            rw [← Finset.sum_fiberwise Finset.univ (fun v : V ↦ φ v) (fun v ↦ h (φ v))]
      _ = ∑ i : Fin (m + 1), (c : ℝ) * h i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcon : ∀ v ∈ Finset.univ.filter (fun v : V ↦ φ v = i), h (φ v) = h i :=
              fun v hv' ↦ by rw [(Finset.mem_filter.mp hv').2]
            have hcard : (Finset.univ.filter (fun v : V ↦ φ v = i)).card = c := by
              have := hv i
              rwa [coversVertexTimes_def, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hcard]
      _ = (c : ℝ) * ∑ i : Fin (m + 1), h i := by rw [← Finset.mul_sum]
  have hPathVerts :
      (∑ i : Fin m, h i.castSucc + ∑ i : Fin m, h i.succ) - ∑ i : Fin (m + 1), h i =
        ∑ i : Fin (m - 1), h ⟨i.val + 1, by omega⟩ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hs1 : ∑ i : Fin (r + 1), h i.castSucc =
        h 0 + ∑ i : Fin r, h ⟨i.val + 1, by omega⟩ := by rw [Fin.sum_univ_succ]; rfl
    have hs2 : ∑ i : Fin (r + 1), h i.succ =
        (∑ i : Fin r, h ⟨i.val + 1, by omega⟩) + h (Fin.last (r + 1)) := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hs3 : ∑ i : Fin (r + 1 + 1), h i =
        h 0 + ((∑ i : Fin r, h ⟨i.val + 1, by omega⟩) + h (Fin.last (r + 1))) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; rfl
    have hs4 : ∑ i : Fin (r + 1 - 1), h ⟨i.val + 1, by omega⟩ =
        ∑ i : Fin r, h ⟨i.val + 1, by omega⟩ :=
      Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel r 1)).toEquiv _ _ fun _ ↦ rfl
    rw [hs1, hs2, hs3, hs4]; ring
  have hVertDiff :
      ∑ v : V, ((H.graph.degree v : ℝ) - 1) * h (φ v) =
        (c : ℝ) * ∑ i : Fin (m - 1), h ⟨i.val + 1, by omega⟩ := by
    have hsplit : ∑ v : V, ((H.graph.degree v : ℝ) - 1) * h (φ v) =
        (∑ v : V, (H.graph.degree v : ℝ) * h (φ v)) - ∑ v : V, h (φ v) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsplit, hDart, hVert, ← mul_sub, hPathVerts]
  rw [hEdges, hVertDiff, ← mul_sub, entropy2_uniform_altPath hm G hpos]

/-- Given a nonempty finite acyclic edge-colored graph `H` and a homomorphism
`φ : ColoredHom H (altPath m)` (`m ≥ 1`) covering every vertex and edge of `altPath m` exactly
`c` times, there exists `Y : PMF (V → W)` supported on `ColoredHom H G` with base-2 entropy
`c * entropy2 P_path id`. -/
theorem entropy2_uniform_altPath_mul {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (H : EdgeColoredGraph V) (hH_acyc : H.graph.IsAcyclic)
    {m : ℕ} (hm : 1 ≤ m) (G : EdgeColoredGraph W)
    [MeasurableSpace (ColoredHom (altPath m) G)]
    [MeasurableSingletonClass (ColoredHom (altPath m) G)]
    (hpos : 0 < homCount (altPath m) G)
    (φ : ColoredHom H (altPath m)) (c : ℕ)
    (hv : ∀ v : Fin (m + 1), coversVertexTimes φ v c)
    (he : ∀ e : (altPath m).graph.edgeSet, coversEdgeTimes φ e c) :
    ∃ Y : PMF (V → W),
      (∀ g ∈ Y.support, ∃ h : ColoredHom H G, (h : V → W) = g) ∧
      entropy2 Y.toMeasure id =
        (c : ℝ) * entropy2 (uniformHomPMF (altPath m) G hpos).toMeasure id := by
  classical
  obtain ⟨Y, hsupp, hent⟩ :=
    exists_forest_pmf_entropy2 H hH_acyc (altPath m) G φ (uniformHomPMF (altPath m) G hpos)
  refine ⟨Y, hsupp, ?_⟩
  rw [hent]; exact forest_entropy2_eq_mul_of_covers H hm G hpos φ c hv he

/-- **Count bound for coverings**: if a nonempty finite acyclic edge-colored graph `H` admits a
homomorphism `φ : ColoredHom H (altPath m)` (`m ≥ 1`) covering every vertex and edge of
`altPath m` exactly `c` times, then `homCount (altPath m) G ^ c ≤ homCount H G` for every finite
edge-colored graph `G`. -/
theorem homCount_altPath_pow_le_of_covers {V W : Type*} [Finite V] [Nonempty V] [Finite W]
    (H : EdgeColoredGraph V) (hH_acyc : H.graph.IsAcyclic)
    {m : ℕ} (hm : 1 ≤ m) (G : EdgeColoredGraph W)
    (φ : ColoredHom H (altPath m)) (c : ℕ)
    (hv : ∀ v : Fin (m + 1), coversVertexTimes φ v c)
    (he : ∀ e : (altPath m).graph.edgeSet, coversEdgeTimes φ e c) :
    homCount (altPath m) G ^ c ≤ homCount H G := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  have hc_pos : 0 < c := by
    have hcard := card_eq_mul_of_coversVertexTimes hv
    have hV_pos : 0 < Nat.card V := Nat.card_pos
    rcases eq_or_ne c 0 with rfl | hne
    · simp at hcard
    · exact Nat.pos_of_ne_zero hne
  by_cases h0 : homCount (altPath m) G = 0
  · rw [h0, zero_pow hc_pos.ne']; exact Nat.zero_le _
  · have hpos : 0 < homCount (altPath m) G := Nat.pos_of_ne_zero h0
    let _ : MeasurableSpace W := ⊤; let _ : MeasurableSpace (ColoredHom (altPath m) G) := ⊤
    let _ : Nonempty (ColoredHom (altPath m) G) := (Nat.card_pos_iff.mp hpos).1
    obtain ⟨Y, hsupp, hent⟩ := entropy2_uniform_altPath_mul H hH_acyc hm G hpos φ c hv he
    have hunif : entropy2 (uniformHomPMF (altPath m) G hpos).toMeasure id =
        Real.logb 2 (homCount (altPath m) G : ℝ) := by
      rw [uniformHomPMF_eq_uniformFintype, entropy2_uniformFintype, homCount_def,
        Nat.card_eq_fintype_card]
    have hle : entropy2 Y.toMeasure id ≤ Real.logb 2 ((rvRange Y.toMeasure id).card : ℝ) :=
      entropy2_le_logb2_card_rvRange aemeasurable_id
    have hcard_le : (rvRange Y.toMeasure id).card ≤ homCount H G := by
      rw [homCount_def, Nat.card_eq_fintype_card]
      have hinj : ∀ g ∈ rvRange Y.toMeasure id, ∃ h : ColoredHom H G, (h : V → W) = g := by
        intro g hg; rw [mem_rvRange_iff_ne_zero] at hg; change Y.toMeasure {g} ≠ 0 at hg
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton g)] at hg
        exact hsupp g ((Y.mem_support_iff g).2 hg)
      let f : {g : V → W // g ∈ rvRange Y.toMeasure id} → ColoredHom H G :=
        fun g ↦ Classical.choose (hinj g.1 g.2)
      have hf_inj : Function.Injective f := fun g₁ g₂ hfeq ↦ Subtype.ext <| by
        have h1 : (f g₁ : V → W) = g₁.1 := Classical.choose_spec (hinj g₁.1 g₁.2)
        have h2 : (f g₂ : V → W) = g₂.1 := Classical.choose_spec (hinj g₂.1 g₂.2)
        rw [← h1, ← h2, hfeq]
      calc (rvRange Y.toMeasure id).card
          = Fintype.card {g : V → W // g ∈ rvRange Y.toMeasure id} := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (ColoredHom H G) := Fintype.card_le_of_injective f hf_inj
    have hrv_ne : (rvRange Y.toMeasure id).Nonempty := rvRange_nonempty aemeasurable_id
    have hrv_pos : (0 : ℝ) < (rvRange Y.toMeasure id).card := Nat.cast_pos.mpr hrv_ne.card_pos
    have hH_pos : (0 : ℝ) < (homCount H G : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hrv_ne.card_pos hcard_le)
    have hlogb_le : Real.logb 2 ((rvRange Y.toMeasure id).card : ℝ) ≤
        Real.logb 2 (homCount H G : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hrv_pos (by exact_mod_cast hcard_le)
    rw [hunif] at hent
    have hmain : (c : ℝ) * Real.logb 2 (homCount (altPath m) G : ℝ) ≤
        Real.logb 2 (homCount H G : ℝ) := by linarith [hent, hle, hlogb_le]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Real.logb] at hmain
    have hlog_le : (c : ℝ) * Real.log (homCount (altPath m) G : ℝ) ≤
        Real.log (homCount H G : ℝ) := by
      rw [mul_div_assoc'] at hmain; exact (div_le_div_iff_of_pos_right hlog2).mp hmain
    rw [← Real.log_pow] at hlog_le
    exact_mod_cast (Real.log_le_log_iff (pow_pos (Nat.cast_pos.mpr hpos) c) hH_pos).mp hlog_le

/-- **Density bound for coverings (explicit multiplicity)**: if `H` is a nonempty finite acyclic
edge-colored graph and `φ : ColoredHom H (altPath m)` (`m ≥ 1`) covers every vertex and edge of
`altPath m` exactly `c` times, then
`homDensity (altPath m) G ^ (1 / ((altPath m).edgeCount : ℝ)) ≤ homDensity H G ^ (1 /
(H.edgeCount : ℝ))`. -/
theorem homDensity_altPath_le_of_covers_mul {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (H : EdgeColoredGraph V) (hH_acyc : H.graph.IsAcyclic)
    {m : ℕ} (hm : 1 ≤ m) (G : EdgeColoredGraph W)
    (φ : ColoredHom H (altPath m)) (c : ℕ)
    (hv : ∀ v : Fin (m + 1), coversVertexTimes φ v c)
    (he : ∀ e : (altPath m).graph.edgeSet, coversEdgeTimes φ e c) :
    homDensity (altPath m) G ^ (1 / ((altPath m).edgeCount : ℝ)) ≤
      homDensity H G ^ (1 / (H.edgeCount : ℝ)) := by
  have hc_pos : 0 < c := by
    have hcard := card_eq_mul_of_coversVertexTimes hv
    have hV_pos : 0 < Nat.card V := Nat.card_pos
    rcases eq_or_ne c 0 with rfl | hne
    · simp at hcard
    · exact Nat.pos_of_ne_zero hne
  have hE_eq : H.edgeCount = c * (altPath m).edgeCount := edgeCount_eq_mul_of_coversEdgeTimes he
  have hV_eq : Fintype.card V = (m + 1) * c := by
    have h := fintype_card_eq_mul_of_coversVertexTimes hv
    simpa [Fintype.card_fin, mul_comm] using h
  rw [altPath_edgeCount] at hE_eq ⊢
  by_cases h0 : homCount (altPath m) G = 0
  · have hd0 : homDensity (altPath m) G = 0 := by simp [homDensity_def, h0]
    rw [hd0, Real.zero_rpow (by positivity)]
    exact Real.rpow_nonneg (homDensity_nonneg H G) _
  · have hpos : 0 < homCount (altPath m) G := Nat.pos_of_ne_zero h0
    have hW_ne : Nonempty W := by obtain ⟨f⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨f 0⟩
    have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcnt : homCount (altPath m) G ^ c ≤ homCount H G :=
      homCount_altPath_pow_le_of_covers H hH_acyc hm G φ c hv he
    have hdens_pow : homDensity (altPath m) G ^ c ≤ homDensity H G := by
      rw [homDensity_def, homDensity_def, div_pow, Fintype.card_fin, hV_eq, pow_mul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
    have hrpow : (homDensity (altPath m) G ^ c) ^ (1 / (H.edgeCount : ℝ)) ≤
        homDensity H G ^ (1 / (H.edgeCount : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg (homDensity_nonneg _ _) c) hdens_pow (by positivity)
    have hexp_eq : (homDensity (altPath m) G ^ c) ^ (1 / (H.edgeCount : ℝ)) =
        homDensity (altPath m) G ^ (1 / (m : ℝ)) := by
      rw [← Real.rpow_natCast (homDensity (altPath m) G) c,
        ← Real.rpow_mul (homDensity_nonneg _ _), hE_eq]
      congr 1; have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hcR, hmR]
    rwa [hexp_eq] at hrpow

/-- **Entropy covering lemma**: if `H` is a nonempty finite acyclic edge-colored graph admitting a
homomorphism `φ : ColoredHom H (altPath m)` (`m ≥ 1`) that covers every vertex and edge of
`altPath m` exactly `H.edgeCount / (altPath m).edgeCount` times, then for every finite edge-colored
graph `G`,
`homDensity (altPath m) G ^ (1 / ((altPath m).edgeCount : ℝ)) ≤ homDensity H G ^ (1 /
(H.edgeCount : ℝ))`. -/
theorem homDensity_altPath_le_of_covers {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (H : EdgeColoredGraph V) (hH_acyc : H.graph.IsAcyclic)
    {m : ℕ} (hm : 1 ≤ m) (G : EdgeColoredGraph W)
    (φ : ColoredHom H (altPath m))
    (hv : ∀ v : Fin (m + 1), coversVertexTimes φ v (H.edgeCount / (altPath m).edgeCount))
    (he : ∀ e : (altPath m).graph.edgeSet,
      coversEdgeTimes φ e (H.edgeCount / (altPath m).edgeCount)) :
    homDensity (altPath m) G ^ (1 / ((altPath m).edgeCount : ℝ)) ≤
      homDensity H G ^ (1 / (H.edgeCount : ℝ)) :=
  homDensity_altPath_le_of_covers_mul H hH_acyc hm G φ (H.edgeCount / (altPath m).edgeCount) hv he

/-- **Entropy covering lemma for odd alternating paths**: specialization of
`homDensity_altPath_le_of_covers` to `altPath (2 * k + 1)`. -/
theorem homDensity_altPath_odd_le_of_covers {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (H : EdgeColoredGraph V) (hH_acyc : H.graph.IsAcyclic)
    (k : ℕ) (G : EdgeColoredGraph W)
    (φ : ColoredHom H (altPath (2 * k + 1)))
    (hv : ∀ v : Fin (2 * k + 2),
      coversVertexTimes φ v (H.edgeCount / (altPath (2 * k + 1)).edgeCount))
    (he : ∀ e : (altPath (2 * k + 1)).graph.edgeSet,
      coversEdgeTimes φ e (H.edgeCount / (altPath (2 * k + 1)).edgeCount)) :
    homDensity (altPath (2 * k + 1)) G ^ (1 / ((altPath (2 * k + 1)).edgeCount : ℝ)) ≤
      homDensity H G ^ (1 / (H.edgeCount : ℝ)) :=
  homDensity_altPath_le_of_covers H hH_acyc (by omega) G φ hv he

end ForestEntropyAndCovering

end Papers.arxiv_2505_03903

end
