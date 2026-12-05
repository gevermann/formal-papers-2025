module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Colored.Counting
import Papers.arxiv_2503_17114.TriadicCounting
import Papers.arxiv_2503_17114.TriadicRegularity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Hypergraph.PairColor.Density
import TauCeti.Combinatorics.Hypergraph.Triadic.Basic
import TauCeti.Combinatorics.Hypergraph.Triadic.Placement

/-!
# Three-Uniform `K₄⁽³⁾` Removal Lemma

This module derives the `3`-uniform hypergraph removal lemma for the tetrahedron
`K₄⁽³⁾ = FiniteColored3Pattern.const 4 true` directly from simultaneous triadic regularity
(`TriadicRegularity.lean`) and the local `K₄⁽³⁾` counting lemma (`TriadicCounting.lean`), strictly
under standard Lean axioms.

## Main results

* `Papers.arxiv_2503_17114.k4_removal_lemma`: for every `ε > 0`, there exist `δ > 0` and `N₀`
  such that every `2`-colored `3`-uniform hypergraph on `|V| ≥ N₀` vertices with fewer than
  `δ |V|⁴` induced copies of `K₄⁽³⁾` can be made `K₄⁽³⁾`-free by deleting fewer than `ε |V|³`
  unordered triples.
-/

public section

namespace Papers.arxiv_2503_17114

open Finset Function TauCeti

private lemma vec3_injective {α : Type*} {x y z : α} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    Injective ![x, y, z] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp_all [h1.symm, h2.symm, h3.symm]

private def isGoodTripleOf {V : Type*} [Fintype V] [DecidableEq V]
    (H : Colored3Graph Bool V) (C : TriadicComplex3 V) (δ_top η ρ : ℝ) (r : ℕ)
    (s : Set.powersetCard V 3) : Prop :=
  H.color s = true ∧
  ∀ x : {x : Fin 3 → V // Injective x}, Set.powersetCard.ofFinEmb 3 V ⟨x.1, x.2⟩ = s →
    (∀ i j : Fin 3, i ≠ j →
      C.skeleton.vertexPart.part (x.1 i) ≠ C.skeleton.vertexPart.part (x.1 j)) ∧
    H.IsTopRegularOverPolyad (Polyad3.ofTriple C.skeleton x) δ_top r ∧
    η ≤ (H.relativeDensity true (Polyad3.ofTriple C.skeleton x) : ℝ) ∧
    ∀ (i j : Fin 3) (hij : i ≠ j),
      ρ ≤ (pairColorDensity C.skeleton.pairColors
        (C.skeleton.pairColors.color (coordPair x i j hij))
        (C.skeleton.vertexPart.part (x.1 i)) (C.skeleton.vertexPart.part (x.1 j)) : ℝ)

private lemma k4_removal_deleted_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : Colored3Graph Bool V) (C : TriadicComplex3 V)
    {ε₁ δ_top : ℝ} {t₀ M_parts M_p r : ℕ}
    (hε₁ : 0 < ε₁) (ht₀ : 1 ≤ t₀) (ht₀_ge : 24 / ε₁ ≤ (t₀ : ℝ))
    (hC_eq : C.skeleton.vertexPart.IsEquipartition)
    (hC_ge : t₀ ≤ #C.skeleton.vertexPart.parts)
    (hC_le : #C.skeleton.vertexPart.parts ≤ M_parts)
    (hMp : M_parts ≤ M_p) (hV_2M : 2 * M_p ≤ Fintype.card V) (hV_6 : 6 ≤ Fintype.card V)
    (hC_pol : C.polyads = univ)
    (hC_top : H.TopRegularOverMostPolyads C δ_top (ε₁ / 4) r) :
    let m := C.pairColorCount
    let ρ : ℝ := ε₁ / (24 * ((m : ℝ) + 1))
    let η : ℝ := ε₁ / 4
    let H' : Colored3Graph Bool V :=
      ⟨fun s => @decide (isGoodTripleOf H C δ_top η ρ r s) (Classical.propDecidable _)⟩
    (#(univ.filter fun s : Set.powersetCard V 3 =>
      H.color s = true ∧ H'.color s = false) : ℝ) < ε₁ * (Fintype.card V : ℝ) ^ 3 := by
  classical
  intro m ρ η H'
  have hη : 0 < η := by positivity
  have hρ : 0 < ρ := by positivity
  have hε_top : 0 < ε₁ / 4 := by positivity
  let delSet := univ.filter fun s : Set.powersetCard V 3 =>
    H.color s = true ∧ H'.color s = false
  let badA := univ.filter fun y : {y : Fin 3 → V // Injective y} =>
    ∃ i j : Fin 3, i ≠ j ∧
      C.skeleton.vertexPart.part (y.1 i) = C.skeleton.vertexPart.part (y.1 j)
  let badB := univ.filter fun y : {y : Fin 3 → V // Injective y} =>
    ¬H.IsTopRegularOverPolyad (Polyad3.ofTriple C.skeleton y) δ_top r
  let badC := univ.filter fun y : {y : Fin 3 → V // Injective y} =>
    H.color (Set.powersetCard.ofFinEmb 3 V ⟨y.1, y.2⟩) = true ∧
    (H.relativeDensity true (Polyad3.ofTriple C.skeleton y) : ℝ) < η
  let badD := univ.filter fun y : {y : Fin 3 → V // Injective y} =>
    ∃ (i j : Fin 3) (hij : i ≠ j),
      (pairColorDensity C.skeleton.pairColors
        (C.skeleton.pairColors.color (coordPair y i j hij))
        (C.skeleton.vertexPart.part (y.1 i)) (C.skeleton.vertexPart.part (y.1 j)) : ℝ) < ρ
  have hdel_le : #delSet ≤ #badA + #badB + #badC + #badD := by
    have hex : ∀ s ∈ delSet, ∃ y ∈ badA ∪ badB ∪ badC ∪ badD,
        Set.powersetCard.ofFinEmb 3 V ⟨y.1, y.2⟩ = s := by
      intro s hs
      obtain ⟨hHs, hH's⟩ := (mem_filter.mp hs).2
      have hnot : ¬isGoodTripleOf H C δ_top η ρ r s := by
        simpa [H', decide_eq_false_iff_not] using hH's
      dsimp only [isGoodTripleOf] at hnot
      push Not at hnot
      obtain ⟨y, hy_eq, hfail⟩ := hnot hHs
      refine ⟨y, ?_, hy_eq⟩
      simp only [mem_union, badA, badB, badC, badD, mem_filter, mem_univ, true_and]
      by_cases ha : ∃ i j : Fin 3, i ≠ j ∧
          C.skeleton.vertexPart.part (y.1 i) = C.skeleton.vertexPart.part (y.1 j)
      · exact Or.inl (Or.inl (Or.inl ha))
      · push Not at ha
        by_cases hb : ¬H.IsTopRegularOverPolyad (Polyad3.ofTriple C.skeleton y) δ_top r
        · exact Or.inl (Or.inl (Or.inr hb))
        · push Not at hb
          by_cases hc : (H.relativeDensity true (Polyad3.ofTriple C.skeleton y) : ℝ) < η
          · exact Or.inl (Or.inr ⟨hy_eq ▸ hHs, hc⟩)
          · push Not at hc
            exact Or.inr (hfail ha hb hc)
    have hcard_inj : #delSet ≤ #(badA ∪ badB ∪ badC ∪ badD) := by
      refine card_le_card_of_injOn (fun s => if h : s ∈ delSet then (hex s h).choose else
          ⟨fun i => (Fintype.equivFinOfCardEq (show Fintype.card V = Fintype.card V from rfl)).symm
            ⟨i.val, by omega⟩, fun a b hab => by
              have h1 := (Fintype.equivFinOfCardEq rfl).symm.injective hab
              exact Fin.ext (congrArg (Fin.val (n := Fintype.card V)) h1)⟩) ?_ ?_
      · intro s hs
        rw [mem_coe] at hs ⊢
        dsimp only
        simp only [hs, ↓reduceDIte]
        exact (hex s hs).choose_spec.1
      · intro s₁ hs₁ s₂ hs₂ h
        rw [mem_coe] at hs₁ hs₂
        dsimp only at h
        simp only [hs₁, hs₂, ↓reduceDIte] at h
        rw [← (hex s₁ hs₁).choose_spec.2, ← (hex s₂ hs₂).choose_spec.2, h]
    exact hcard_inj.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hV_pos : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have hbadA : (#badA : ℝ) ≤ (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 := by
    have hpart_le : ∀ v : V, #(C.skeleton.vertexPart.part v) ≤ Fintype.card V / t₀ + 1 := by
      intro v
      have hvc : C.VertexCellsControlled t₀ := C.vertexCellsControlled_iff.mpr ⟨hC_eq, hC_ge⟩
      exact hvc.card_le ht₀ (C.skeleton.vertexPart.part_mem.mpr (mem_univ v))
    have hpair_same : ∀ i j : Fin 3, i ≠ j →
        #{y : {y : Fin 3 → V // Injective y} |
          C.skeleton.vertexPart.part (y.1 i) = C.skeleton.vertexPart.part (y.1 j)} ≤
          Fintype.card V * (Fintype.card V / t₀ + 1) * Fintype.card V := by
      intro i j hij
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
        fin_cases i <;> fin_cases j <;> try contradiction
        · exact ⟨2, fun l => by fin_cases l <;> simp⟩
        · exact ⟨1, fun l => by fin_cases l <;> simp⟩
        · exact ⟨2, fun l => by fin_cases l <;> simp⟩
        · exact ⟨0, fun l => by fin_cases l <;> simp⟩
        · exact ⟨1, fun l => by fin_cases l <;> simp⟩
        · exact ⟨0, fun l => by fin_cases l <;> simp⟩
      let T := (univ : Finset V).sigma fun u =>
        (C.skeleton.vertexPart.part u) ×ˢ (univ : Finset V)
      have hT_card : #T ≤ Fintype.card V * (Fintype.card V / t₀ + 1) * Fintype.card V := by
        rw [card_sigma]
        calc ∑ u : V, #(C.skeleton.vertexPart.part u ×ˢ (univ : Finset V))
            ≤ ∑ _u : V, (Fintype.card V / t₀ + 1) * Fintype.card V := by
              refine sum_le_sum fun u _ => ?_
              rw [card_product, card_univ]
              exact Nat.mul_le_mul_right _ (hpart_le u)
          _ = Fintype.card V * ((Fintype.card V / t₀ + 1) * Fintype.card V) := by simp
          _ = _ := by ring
      refine (card_le_card_of_injOn (fun y => ⟨y.1 i, (y.1 j, y.1 k)⟩) ?_ ?_).trans hT_card
      · intro y hy
        have heq : C.skeleton.vertexPart.part (y.1 i) = C.skeleton.vertexPart.part (y.1 j) :=
          (mem_filter.mp hy).2
        refine mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨?_, mem_univ _⟩⟩
        rw [heq]; exact C.skeleton.vertexPart.mem_part (mem_univ _)
      · intro y₁ _ y₂ _ h
        have hi : y₁.1 i = y₂.1 i := congrArg Sigma.fst h
        have hjk : (y₁.1 j, y₁.1 k) = (y₂.1 j, y₂.1 k) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        refine Subtype.ext (funext fun l => ?_)
        rcases hk l with rfl | rfl | rfl
        · exact hi
        · exact congrArg Prod.fst hjk
        · exact congrArg Prod.snd hjk
    have hbadA_sub : badA ⊆
        (univ.filter fun y : {y : Fin 3 → V // Injective y} =>
          C.skeleton.vertexPart.part (y.1 0) = C.skeleton.vertexPart.part (y.1 1)) ∪
        ((univ.filter fun y : {y : Fin 3 → V // Injective y} =>
          C.skeleton.vertexPart.part (y.1 0) = C.skeleton.vertexPart.part (y.1 2)) ∪
         (univ.filter fun y : {y : Fin 3 → V // Injective y} =>
          C.skeleton.vertexPart.part (y.1 1) = C.skeleton.vertexPart.part (y.1 2))) := by
      intro y hy
      obtain ⟨i, j, hij, heq⟩ := (mem_filter.mp hy).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr heq)
      · exact Or.inr (Or.inl heq.symm)
      · exact Or.inr (Or.inr heq.symm)
    have hbadA_nat :
        #badA ≤ 3 * (Fintype.card V * (Fintype.card V / t₀ + 1) * Fintype.card V) := by
      have h1 := hpair_same 0 1 (by decide)
      have h2 := hpair_same 0 2 (by decide)
      have h3 := hpair_same 1 2 (by decide)
      have hu := (card_le_card hbadA_sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      omega
    have ht0_le_V : t₀ ≤ Fintype.card V := by omega
    have hdiv_le :
        ((Fintype.card V / t₀ + 1 : ℕ) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (t₀ : ℝ) := by
      have h1 : ((Fintype.card V / t₀ : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (t₀ : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (Fintype.card V) t₀
      have h2 : (1 : ℝ) ≤ (Fintype.card V : ℝ) / (t₀ : ℝ) := by
        rw [one_le_div (by positivity)]; exact_mod_cast ht0_le_V
      have hmul : 2 * (Fintype.card V : ℝ) / (t₀ : ℝ) = 2 * ((Fintype.card V : ℝ) / (t₀ : ℝ)) := by
        ring
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have h6_le : 6 / (t₀ : ℝ) ≤ ε₁ / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left ht₀_ge (by positivity : (0 : ℝ) ≤ ε₁ / 4)
      have h2 : (ε₁ / 4) * (24 / ε₁) = 6 := by field_simp; ring
      linarith
    calc (#badA : ℝ)
        ≤ 3 * ((Fintype.card V : ℝ) * ((Fintype.card V / t₀ + 1 : ℕ) : ℝ) *
            (Fintype.card V : ℝ)) := by exact_mod_cast hbadA_nat
      _ ≤ 3 * ((Fintype.card V : ℝ) * (2 * (Fintype.card V : ℝ) / (t₀ : ℝ)) *
            (Fintype.card V : ℝ)) := by gcongr
      _ = (6 / (t₀ : ℝ)) * (Fintype.card V : ℝ) ^ 3 := by ring
      _ ≤ (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right h6_le (pow_nonneg hV_pos.le 3)
  have hbadB : (#badB : ℝ) ≤ (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 := by
    have hsum_badB : (#badB : ℝ) = ∑ P : Polyad3 C.skeleton with
        ¬H.IsTopRegularOverPolyad P δ_top r, (#P.support : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [← card_biUnion]
      · congr 1; ext y
        simp only [badB, mem_filter, mem_univ, true_and, mem_biUnion,
          Polyad3.mem_support_iff_eq_ofTriple]
        exact ⟨fun h => ⟨Polyad3.ofTriple C.skeleton y, h, rfl⟩, fun ⟨P, hP, hEq⟩ => hEq ▸ hP⟩
      · intro P₁ _ P₂ _ hne; exact Polyad3.pairwise_disjoint_support hne
    have htop_sum := (Colored3Graph.topRegularOverMostPolyads_iff_sum_card_support_le
      (C := C) (H := H) hε_top.le).mp hC_top
    rw [hC_pol] at htop_sum
    have hsum_all : ∑ P : Polyad3 C.skeleton, (#P.support : ℝ) =
        ((Fintype.card V).descFactorial 3 : ℝ) := by
      have h := (C.isPolyadDecomposition_of_polyads_eq_univ hC_pol).sum_card_support
      rw [hC_pol] at h
      exact_mod_cast h
    have hdesc_le : ((Fintype.card V).descFactorial 3 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      have : (Fintype.card V).descFactorial 3 ≤ (Fintype.card V) ^ 3 :=
        Nat.descFactorial_le_pow _ _
      exact_mod_cast this
    rw [hsum_badB]
    calc _ ≤ (ε₁ / 4) * ∑ P : Polyad3 C.skeleton, (#P.support : ℝ) := by
          simpa only [mem_univ, true_and] using htop_sum
      _ = (ε₁ / 4) * ((Fintype.card V).descFactorial 3 : ℝ) := by rw [hsum_all]
      _ ≤ (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 := by gcongr
  have hbadC : (#badC : ℝ) ≤ (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 := by
    have hsumC : (#badC : ℝ) = ∑ P : Polyad3 C.skeleton with
        (H.relativeDensity true P : ℝ) < η,
        (#{y ∈ P.support | H.color (Set.powersetCard.ofFinEmb 3 V ⟨y.1, y.2⟩) = true} : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [← card_biUnion]
      · congr 1; ext y
        simp only [badC, mem_filter, mem_univ, true_and, mem_biUnion,
          Polyad3.mem_support_iff_eq_ofTriple]
        exact ⟨fun ⟨hc, hd⟩ => ⟨Polyad3.ofTriple C.skeleton y, hd, rfl, hc⟩,
          fun ⟨P, hd, hEq, hc⟩ => ⟨hc, hEq ▸ hd⟩⟩
      · intro P₁ _ P₂ _ hne
        exact (Polyad3.pairwise_disjoint_support hne).mono (filter_subset _ _) (filter_subset _ _)
    rw [hsumC]
    calc ∑ P : Polyad3 C.skeleton with (H.relativeDensity true P : ℝ) < η,
            (#{y ∈ P.support |
              H.color (Set.powersetCard.ofFinEmb 3 V ⟨y.1, y.2⟩) = true} : ℝ)
        ≤ ∑ P : Polyad3 C.skeleton with (H.relativeDensity true P : ℝ) < η,
            η * (#P.support : ℝ) := by
          refine sum_le_sum fun P hP => ?_
          have hmul : (H.relativeDensity true P : ℝ) * (#P.support : ℝ) =
              (#{y ∈ P.support |
                H.color (Set.powersetCard.ofFinEmb 3 V ⟨y.1, y.2⟩) = true} : ℝ) := by
            rw [H.relativeDensity_def]
            exact_mod_cast H.relDensityOn_mul_card true P.support
          rw [← hmul]
          exact mul_le_mul_of_nonneg_right (mem_filter.mp hP).2.le (Nat.cast_nonneg _)
      _ ≤ ∑ P : Polyad3 C.skeleton, η * (#P.support : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = η * ((Fintype.card V).descFactorial 3 : ℝ) := by
          rw [← mul_sum]
          congr 1
          have := (C.isPolyadDecomposition_of_polyads_eq_univ hC_pol).sum_card_support
          rw [hC_pol] at this
          exact_mod_cast this
      _ ≤ (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 := by
          have : ((Fintype.card V).descFactorial 3 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
            exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) 3
          dsimp only [η]; gcongr
  have hbadD : (#badD : ℝ) < (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 := by
    let E_sparse : Finset {p : V × V // p.1 ≠ p.2} := univ.filter fun p =>
      (pairColorDensity C.skeleton.pairColors (C.skeleton.pairColors.color p)
        (C.skeleton.vertexPart.part p.1.1) (C.skeleton.vertexPart.part p.1.2) : ℝ) < ρ
    have hE_card : (#E_sparse : ℝ) ≤ (m : ℝ) * ρ * (Fintype.card V : ℝ) ^ 2 := by
      have hsum_cells : (#E_sparse : ℝ) ≤
          ∑ A ∈ C.skeleton.vertexPart.parts, ∑ B ∈ C.skeleton.vertexPart.parts,
            ∑ c : Fin m,
              if (pairColorDensity C.skeleton.pairColors c A B : ℝ) < ρ then
                (#((A ×ˢ B).filter fun q =>
                  C.skeleton.pairColors.colorOfPair q.1 q.2 = some c) : ℝ)
              else 0 := by
        have hsub : E_sparse.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
            C.skeleton.vertexPart.parts.biUnion fun A =>
              C.skeleton.vertexPart.parts.biUnion fun B =>
                (univ.filter fun c : Fin m =>
                  (pairColorDensity C.skeleton.pairColors c A B : ℝ) < ρ).biUnion fun c =>
                    (A ×ˢ B).filter fun q =>
                      C.skeleton.pairColors.colorOfPair q.1 q.2 = some c := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_map.mp hq
          have hpd := (mem_filter.mp hp).2
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_product]
          exact ⟨C.skeleton.vertexPart.part p.1.1, C.skeleton.vertexPart.part_mem.mpr (mem_univ _),
            C.skeleton.vertexPart.part p.1.2, C.skeleton.vertexPart.part_mem.mpr (mem_univ _),
            C.skeleton.pairColors.color p, hpd,
            ⟨C.skeleton.vertexPart.mem_part (mem_univ _),
             C.skeleton.vertexPart.mem_part (mem_univ _)⟩,
            PairColorSystem.colorOfPair_of_ne _ p.2⟩
        have hnat : #E_sparse ≤
            ∑ A ∈ C.skeleton.vertexPart.parts, ∑ B ∈ C.skeleton.vertexPart.parts,
              ∑ c ∈ univ.filter (fun c : Fin m =>
                (pairColorDensity C.skeleton.pairColors c A B : ℝ) < ρ),
                #((A ×ˢ B).filter fun q =>
                  C.skeleton.pairColors.colorOfPair q.1 q.2 = some c) := by
          rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
          exact (card_le_card hsub).trans ((card_biUnion_le).trans (sum_le_sum fun A _ =>
            (card_biUnion_le).trans (sum_le_sum fun B _ => card_biUnion_le)))
        have hreal : (#E_sparse : ℝ) ≤
            ∑ A ∈ C.skeleton.vertexPart.parts, ∑ B ∈ C.skeleton.vertexPart.parts,
              ∑ c ∈ univ.filter (fun c : Fin m =>
                (pairColorDensity C.skeleton.pairColors c A B : ℝ) < ρ),
                (#((A ×ˢ B).filter fun q =>
                  C.skeleton.pairColors.colorOfPair q.1 q.2 = some c) : ℝ) := by
          exact_mod_cast hnat
        refine hreal.trans_eq ?_
        refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
        rw [sum_filter]
      have hpart_sum : ∑ A ∈ C.skeleton.vertexPart.parts, (#A : ℝ) = Fintype.card V := by
        have := C.skeleton.vertexPart.sum_card_parts
        rw [card_univ] at this
        exact_mod_cast this
      calc (#E_sparse : ℝ)
          ≤ ∑ A ∈ C.skeleton.vertexPart.parts, ∑ B ∈ C.skeleton.vertexPart.parts,
              ∑ _c : Fin m, ρ * ((#A : ℝ) * (#B : ℝ)) := by
            refine hsum_cells.trans (sum_le_sum fun A _ => sum_le_sum fun B _ =>
              sum_le_sum fun c _ => ?_)
            split_ifs with hlt
            · have hmul : (pairColorDensity C.skeleton.pairColors c A B : ℝ) *
                  (#((A ×ˢ B).filter fun q => q.1 ≠ q.2) : ℝ) =
                  (#((A ×ˢ B).filter fun q =>
                    C.skeleton.pairColors.colorOfPair q.1 q.2 = some c) : ℝ) := by
                exact_mod_cast pairColorDensity_mul_card_support C.skeleton.pairColors c A B
              have hle :
                  (#((A ×ˢ B).filter fun q => q.1 ≠ q.2) : ℝ) ≤ (#A : ℝ) * (#B : ℝ) := by
                have := card_filter_le (A ×ˢ B) (fun q => q.1 ≠ q.2)
                rw [card_product] at this
                exact_mod_cast this
              rw [← hmul]
              exact (mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)).trans
                (mul_le_mul_of_nonneg_left hle hρ.le)
            · positivity
        _ = ∑ A ∈ C.skeleton.vertexPart.parts,
              (m : ℝ) * ρ * (#A : ℝ) * (∑ B ∈ C.skeleton.vertexPart.parts, (#B : ℝ)) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            refine sum_congr rfl fun A _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun B _ => ?_; ring
        _ = (m : ℝ) * ρ * (∑ A ∈ C.skeleton.vertexPart.parts, (#A : ℝ)) *
              (∑ B ∈ C.skeleton.vertexPart.parts, (#B : ℝ)) := by
            rw [← sum_mul, ← mul_sum]
        _ = (m : ℝ) * ρ * (Fintype.card V : ℝ) ^ 2 := by rw [hpart_sum]; ring
    have hbadD_nat : #badD ≤ 6 * #E_sparse * Fintype.card V := by
      let P6 : Finset (Fin 3 × Fin 3) := (univ : Finset (Fin 3)).offDiag
      have hsub : badD ⊆ P6.biUnion fun q =>
          univ.filter fun y : {y : Fin 3 → V // Injective y} =>
            ∃ hq : q.1 ≠ q.2, coordPair y q.1 q.2 hq ∈ E_sparse := by
        intro y hy
        obtain ⟨i, j, hij, hlt⟩ := (mem_filter.mp hy).2
        refine mem_biUnion.mpr ⟨(i, j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩,
          mem_filter.mpr ⟨mem_univ _, hij, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
        simpa only [coe_coordPair] using hlt
      have hP6 : #P6 = 6 := by decide
      calc #badD ≤ ∑ q ∈ P6, #{y : {y : Fin 3 → V // Injective y} |
              ∃ hq : q.1 ≠ q.2, coordPair y q.1 q.2 hq ∈ E_sparse} :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _q ∈ P6, #E_sparse * Fintype.card V := by
            refine sum_le_sum fun q hq => ?_
            have hne : q.1 ≠ q.2 := (mem_offDiag.mp hq).2.2
            obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ l : Fin 3, l = q.1 ∨ l = q.2 ∨ l = k := by
              rcases q with ⟨i, j⟩
              fin_cases i <;> fin_cases j <;> try contradiction
              · exact ⟨2, fun l => by fin_cases l <;> simp⟩
              · exact ⟨1, fun l => by fin_cases l <;> simp⟩
              · exact ⟨2, fun l => by fin_cases l <;> simp⟩
              · exact ⟨0, fun l => by fin_cases l <;> simp⟩
              · exact ⟨1, fun l => by fin_cases l <;> simp⟩
              · exact ⟨0, fun l => by fin_cases l <;> simp⟩
            have hsubq : (univ.filter fun y : {y : Fin 3 → V // Injective y} =>
                ∃ hq' : q.1 ≠ q.2, coordPair y q.1 q.2 hq' ∈ E_sparse) ⊆
                (univ.filter fun y : {y : Fin 3 → V // Injective y} =>
                  coordPair y q.1 q.2 hne ∈ E_sparse) := by
              intro y hy
              obtain ⟨_, hmem⟩ := (mem_filter.mp hy).2
              exact mem_filter.mpr ⟨mem_univ _, hmem⟩
            exact (card_le_card hsubq).trans (card_filter_coordPair_mem_le E_sparse hne hk)
        _ = 6 * #E_sparse * Fintype.card V := by rw [sum_const, hP6, smul_eq_mul]; ring
    have hbadD_real : (#badD : ℝ) ≤ 6 * (#E_sparse : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hbadD_nat
    have hcoeff : 6 * (m : ℝ) * ρ < ε₁ / 4 := by
      dsimp only [ρ]
      rw [show 6 * (m : ℝ) * (ε₁ / (24 * ((m : ℝ) + 1))) =
          ε₁ * (6 * (m : ℝ) / (24 * ((m : ℝ) + 1))) by ring]
      have hlt : 6 * (m : ℝ) / (24 * ((m : ℝ) + 1)) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      nlinarith
    calc (#badD : ℝ)
        ≤ 6 * ((m : ℝ) * ρ * (Fintype.card V : ℝ) ^ 2) * (Fintype.card V : ℝ) := by
          have := mul_le_mul_of_nonneg_left hE_card (by norm_num : (0 : ℝ) ≤ 6)
          have := mul_le_mul_of_nonneg_right this hV_pos.le
          linarith
      _ = (6 * (m : ℝ) * ρ) * (Fintype.card V : ℝ) ^ 3 := by ring
      _ < (ε₁ / 4) * (Fintype.card V : ℝ) ^ 3 :=
          mul_lt_mul_of_pos_right hcoeff (pow_pos hV_pos 3)
  have hsum_all : (#delSet : ℝ) ≤ (#badA : ℝ) + (#badB : ℝ) + (#badC : ℝ) + (#badD : ℝ) := by
    exact_mod_cast hdel_le
  linarith

private lemma fin4_triple_cover (x y : Fin 4) (hxy : x ≠ y) :
    ∃ (i j l : Fin 4) (_ : i < j) (_ : j < l),
      (x = i ∨ x = j ∨ x = l) ∧ (y = i ∨ y = j ∨ y = l) := by
  fin_cases x <;> fin_cases y <;> try (exact absurd rfl hxy)
  all_goals first
    | exact ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, 3, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, 3, by decide, by decide, by decide, by decide⟩

private lemma k4_removal_no_copies {V : Type*} [Fintype V] [DecidableEq V]
    (H : Colored3Graph Bool V) (C : TriadicComplex3 V)
    {ε₁ : ℝ} {M_parts M_colors M_p : ℕ}
    (hε₁ : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1)
    (hC_eq : C.skeleton.vertexPart.IsEquipartition)
    (hC_le : #C.skeleton.vertexPart.parts ≤ M_parts)
    (hC_col : C.pairColorCount ≤ M_colors)
    (hC_pol : C.polyads = univ)
    (hMp_pos : 1 ≤ M_p) (hMp_ge : M_parts ≤ M_p) (hV_2M : 2 * M_p ≤ Fintype.card V)
    (hC_lower : C.skeleton.LowerSkeletonRegular
      (fun n => (ε₁ / (24 * ((n : ℝ) + 1))) ^ 12 / 200))
    (hcnt : (H.inducedCopyCount k4Pattern : ℝ) <
      (1 / 2 : ℝ) * (ε₁ / 4) ^ 4 * (ε₁ / (24 * ((M_colors : ℝ) + 1))) ^ 6 *
        (1 / (2 * (M_p : ℝ))) ^ 4 * (Fintype.card V : ℝ) ^ 4) :
    let η : ℝ := ε₁ / 4
    let δ_top : ℝ := (η ^ 4 / 100) ^ 4 / 64
    let ρ : ℝ := ε₁ / (24 * ((C.pairColorCount : ℝ) + 1))
    let r : ℕ := ⌈(η ^ 4 / 100) ^ 2 / (5 * (ε₁ / (24 * ((C.complexity : ℝ) + 1))) ^ 3)⌉₊ + 2
    let H' : Colored3Graph Bool V :=
      ⟨fun s => @decide (isGoodTripleOf H C δ_top η ρ r s) (Classical.propDecidable _)⟩
    H'.inducedCopyCount k4Pattern = 0 := by
  classical
  intro η δ_top ρ r H'
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ C.pairColorCount := Nat.cast_nonneg _
    linarith
  by_contra hne
  have hpos : 0 < H'.inducedCopyCount k4Pattern := Nat.pos_of_ne_zero hne
  obtain ⟨f, hf⟩ := (Colored3Graph.inducedCopyCount_pos_iff H' k4Pattern).mp hpos
  have hf_inj3 : ∀ (i j l : Fin 4), i < j → j < l → Injective ![f i, f j, f l] :=
    fun i j l hij hjl =>
    vec3_injective (f.injective.ne hij.ne) (f.injective.ne (hij.trans hjl).ne)
      (f.injective.ne hjl.ne)
  have hf_good : ∀ (i j l : Fin 4) (hij : i < j) (hjl : j < l),
      isGoodTripleOf H C δ_top η ρ r
        (Set.powersetCard.ofFinEmb 3 V ⟨![f i, f j, f l], hf_inj3 i j l hij hjl⟩) := by
    intro i j l hij hjl
    have hcol := (Colored3Graph.isInducedCopy_iff_forall_lt H' k4Pattern f).mp hf i j l hij hjl
    have hset : Set.powersetCard.ofCard (s := {f i, f j, f l}) (by
          have h1 : f i ≠ f j := f.injective.ne hij.ne
          have h2 : f i ≠ f l := f.injective.ne (hij.trans hjl).ne
          have h3 : f j ≠ f l := f.injective.ne hjl.ne
          simp [h1, h2, h3]) =
        Set.powersetCard.ofFinEmb 3 V ⟨![f i, f j, f l], hf_inj3 i j l hij hjl⟩ := by
      refine Subtype.ext (Finset.ext fun a => ?_)
      simp [Set.powersetCard.val_ofFinEmb, Fin.exists_fin_succ, eq_comm]
    rw [hset] at hcol
    exact of_decide_eq_true (hcol.trans (k4Pattern_tripleColor i j l hij hjl))
  let φ : PatternPlacement3 C k4Pattern :=
    ⟨fun i => C.skeleton.vertexPart.part (f i),
     fun i => C.skeleton.vertexPart.part_mem.mpr (mem_univ _)⟩
  have hφ_trans : φ.Transversal := by
    rw [PatternPlacement3.transversal_iff]
    intro a b heq
    by_contra hab
    have hex := fin4_triple_cover a b hab
    obtain ⟨i, j, l, hij, hjl, ha, hb⟩ := hex
    have hg := (hf_good i j l hij hjl).2 ⟨![f i, f j, f l], hf_inj3 i j l hij hjl⟩ rfl
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try contradiction
    · exact hg.1 0 1 (by decide) heq
    · exact hg.1 0 2 (by decide) heq
    · exact hg.1 1 0 (by decide) heq
    · exact hg.1 1 2 (by decide) heq
    · exact hg.1 2 0 (by decide) heq
    · exact hg.1 2 1 (by decide) heq
  let ψ : PairColorPlacement3 φ :=
    ⟨fun p => C.skeleton.pairColors.color ⟨(f p.1.1, f p.1.2), f.injective.ne p.2.ne⟩,
     fun _ _ _ _ _ => by rw [hC_pol]; exact mem_univ _⟩
  have hpoly_eq : ∀ (i j l : Fin k4Pattern.k) (hij : i < j) (hjl : j < l),
      ψ.polyad i j l hij hjl =
        Polyad3.ofTriple C.skeleton ⟨![f i, f j, f l], hf_inj3 i j l hij hjl⟩ := by
    intro i j l hij hjl
    refine Polyad3.ext_data ?_ ?_ ?_ ?_ ?_ ?_
    · rw [PairColorPlacement3.polyad_c₀, Polyad3.ofTriple_c₀]; rfl
    · rw [PairColorPlacement3.polyad_c₁, Polyad3.ofTriple_c₁]; rfl
    · rw [PairColorPlacement3.polyad_c₂, Polyad3.ofTriple_c₂]; rfl
    · rw [PairColorPlacement3.polyad_color₀₁, Polyad3.ofTriple_color₀₁]
      exact congrArg C.skeleton.pairColors.color (Subtype.ext (by simp [coe_coordPair]))
    · rw [PairColorPlacement3.polyad_color₀₂, Polyad3.ofTriple_color₀₂]
      exact congrArg C.skeleton.pairColors.color (Subtype.ext (by simp [coe_coordPair]))
    · rw [PairColorPlacement3.polyad_color₁₂, Polyad3.ofTriple_color₁₂]
      exact congrArg C.skeleton.pairColors.color (Subtype.ext (by simp [coe_coordPair]))
  have hpair_lb : ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      ρ ≤ (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
        (φ.vertexCell p.1.1) (φ.vertexCell p.1.2) : ℝ) := by
    intro ⟨⟨a, b⟩, hab⟩
    have hab' : a.val < b.val := hab
    have hex := fin4_triple_cover a b (ne_of_lt hab)
    obtain ⟨i, j, l, hij, hjl, ha, hb⟩ := hex
    have hij' : i.val < j.val := hij
    have hjl' : j.val < l.val := hjl
    have hg := (hf_good i j l hij hjl).2 ⟨![f i, f j, f l], hf_inj3 i j l hij hjl⟩ rfl
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try omega
    · have hcol : ψ.pairColor ⟨(a, b), hab⟩ =
          C.skeleton.pairColors.color
            (coordPair ⟨![f a, f b, f l], hf_inj3 a b l hij hjl⟩ 0 1 (by decide)) :=
        congrArg C.skeleton.pairColors.color (Subtype.ext (by simp [coe_coordPair]))
      rw [hcol]
      exact hg.2.2.2 0 1 (by decide)
    · have hcol : ψ.pairColor ⟨(a, b), hab⟩ =
          C.skeleton.pairColors.color
            (coordPair ⟨![f a, f j, f b], hf_inj3 a j b hij hjl⟩ 0 2 (by decide)) :=
        congrArg C.skeleton.pairColors.color (Subtype.ext (by simp [coe_coordPair]))
      rw [hcol]
      exact hg.2.2.2 0 2 (by decide)
    · have hcol : ψ.pairColor ⟨(a, b), hab⟩ =
          C.skeleton.pairColors.color
            (coordPair ⟨![f i, f a, f b], hf_inj3 i a b hij hjl⟩ 1 2 (by decide)) :=
        congrArg C.skeleton.pairColors.color (Subtype.ext (by simp [coe_coordPair]))
      rw [hcol]
      exact hg.2.2.2 1 2 (by decide)
  have htop_lb : ∀ (i j l : Fin 4) (hij : i < j) (hjl : j < l),
      η ≤ (H.relativeDensity true (ψ.polyad i j l hij hjl) : ℝ) := by
    intro i j l hij hjl
    rw [hpoly_eq i j l hij hjl]
    exact ((hf_good i j l hij hjl).2 ⟨![f i, f j, f l], hf_inj3 i j l hij hjl⟩ rfl).2.2.1
  have hroute_reg : ∀ (i j l : Fin 4) (hij : i < j) (hjl : j < l),
      H.IsTopRegularOverPolyad (ψ.polyad i j l hij hjl) δ_top r := by
    intro i j l hij hjl
    rw [hpoly_eq i j l hij hjl]
    exact ((hf_good i j l hij hjl).2 ⟨![f i, f j, f l], hf_inj3 i j l hij hjl⟩ rfl).2.1
  have hlower_reg : C.skeleton.IsPairColorRegular (ρ ^ 12 / 200) := by
    refine hC_lower.isPairColorRegular ?_
    dsimp only [ρ]
    gcongr
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _
  have hr_ge : ⌈(η ^ 4 / 100) ^ 2 / (5 * ρ ^ 3)⌉₊ + 2 ≤ r := by
    dsimp only [r]
    refine Nat.add_le_add_right (Nat.ceil_mono ?_) 2
    have hρ_le : ε₁ / (24 * ((C.complexity : ℝ) + 1)) ≤ ρ := by
      dsimp only [ρ]
      gcongr
      exact C.pairColorCount_le_complexity
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_le 3) (by norm_num))
  have hplaced := k4_placedInducedCopyCount_lower hφ_trans hρ hρ1 hη hη1 hpair_lb htop_lb
    hlower_reg le_rfl hroute_reg le_rfl hr_ge
  have hcell_lb :
      ∀ i : Fin 4, (Fintype.card V : ℝ) / (2 * (M_p : ℝ)) ≤ (#(φ.vertexCell i) : ℝ) := by
    intro i
    have hpart_le_Mp : #C.skeleton.vertexPart.parts ≤ M_p := hC_le.trans hMp_ge
    have hcard_ge : Fintype.card V / #C.skeleton.vertexPart.parts ≤ #(φ.vertexCell i) := by
      have h1 := hC_eq.average_le_card_part (φ.vertexCell_mem i)
      simpa [card_univ] using h1
    have hparts_pos : 0 < #C.skeleton.vertexPart.parts :=
      Finset.card_pos.mpr ⟨_, C.skeleton.vertexPart.part_mem.mpr (mem_univ (f ⟨0, by decide⟩))⟩
    have h1 : Fintype.card V / M_p ≤ #(φ.vertexCell i) :=
      (Nat.div_le_div_left hpart_le_Mp hparts_pos).trans hcard_ge
    have h2 :
        (Fintype.card V : ℝ) / (2 * (M_p : ℝ)) ≤ ((Fintype.card V / M_p : ℕ) : ℝ) := by
      have hnat : Fintype.card V ≤ 2 * (Fintype.card V / M_p) * M_p := by
        have hdm := Nat.div_add_mod (Fintype.card V) M_p
        have hmod : Fintype.card V % M_p < M_p := Nat.mod_lt _ (by positivity)
        have hq : 1 ≤ Fintype.card V / M_p := by
          rw [Nat.le_div_iff_mul_le (by positivity)]; omega
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      have hreal : (Fintype.card V : ℝ) ≤ 2 * ((Fintype.card V / M_p : ℕ) : ℝ) * (M_p : ℝ) := by
        exact_mod_cast hnat
      linarith
    exact h2.trans (by exact_mod_cast h1)
  have hvol_lb : ((1 / (2 * (M_p : ℝ))) ^ 4) * (Fintype.card V : ℝ) ^ 4 ≤
      ∏ i : Fin 4, (#(φ.vertexCell i) : ℝ) := by
    calc ((1 / (2 * (M_p : ℝ))) ^ 4) * (Fintype.card V : ℝ) ^ 4
        = ∏ _i : Fin 4, ((Fintype.card V : ℝ) / (2 * (M_p : ℝ))) := by
          rw [prod_const, card_univ, Fintype.card_fin]; ring
      _ ≤ ∏ i : Fin 4, (#(φ.vertexCell i) : ℝ) := by
          gcongr with i; exact hcell_lb i
  have hρ_ge : ε₁ / (24 * ((M_colors : ℝ) + 1)) ≤ ρ := by
    dsimp only [ρ]
    gcongr
  have htotal_lb :
      (1 / 2 : ℝ) * η ^ 4 * (ε₁ / (24 * ((M_colors : ℝ) + 1))) ^ 6 *
        (1 / (2 * (M_p : ℝ))) ^ 4 * (Fintype.card V : ℝ) ^ 4 ≤
      (H.placedInducedCopyCount φ ψ : ℝ) := by
    calc (1 / 2 : ℝ) * η ^ 4 * (ε₁ / (24 * ((M_colors : ℝ) + 1))) ^ 6 *
          (1 / (2 * (M_p : ℝ))) ^ 4 * (Fintype.card V : ℝ) ^ 4
        = (1 / 2 : ℝ) * η ^ 4 * (ε₁ / (24 * ((M_colors : ℝ) + 1))) ^ 6 *
            (((1 / (2 * (M_p : ℝ))) ^ 4) * (Fintype.card V : ℝ) ^ 4) := by ring
      _ ≤ (1 / 2 : ℝ) * η ^ 4 * ρ ^ 6 * (∏ i : Fin 4, (#(φ.vertexCell i) : ℝ)) := by
          gcongr
      _ ≤ (H.placedInducedCopyCount φ ψ : ℝ) := hplaced
  have hplaced_le_tot : H.placedInducedCopyCount φ ψ ≤ H.inducedCopyCount k4Pattern := by
    rw [Colored3Graph.placedInducedCopyCount_def, Colored3Graph.inducedCopyCount_def]
    exact card_le_card fun g hg =>
      (Colored3Graph.mem_inducedCopies H k4Pattern g).mpr
        (Colored3Graph.mem_placedInducedCopies.mp hg).1
  have hplaced_le_real : (H.placedInducedCopyCount φ ψ : ℝ) ≤
      (H.inducedCopyCount k4Pattern : ℝ) := by exact_mod_cast hplaced_le_tot
  dsimp only [η] at htotal_lb
  linarith

/-- **Three-Uniform `K₄⁽³⁾` Removal Lemma**: for every `ε > 0`, there exist `δ > 0` and `N₀` such
that every `2`-colored `3`-uniform hypergraph `H` on `|V| ≥ N₀` vertices with fewer than `δ |V|⁴`
induced copies of `K₄⁽³⁾` can be made `K₄⁽³⁾`-free by deleting fewer than `ε |V|³` unordered
triples. -/
theorem k4_removal_lemma (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : Colored3Graph Bool V),
        N₀ ≤ Fintype.card V →
        (H.inducedCopyCount (FiniteColored3Pattern.const 4 true) : ℝ) <
          δ * (Fintype.card V : ℝ) ^ 4 →
        ∃ H' : Colored3Graph Bool V,
          (∀ s, H'.color s = true → H.color s = true) ∧
          (#(univ.filter fun s : Set.powersetCard V 3 =>
            H.color s = true ∧ H'.color s = false) : ℝ) < ε * (Fintype.card V : ℝ) ^ 3 ∧
          H'.inducedCopyCount (FiniteColored3Pattern.const 4 true) = 0 := by
  classical
  let ε₁ : ℝ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right ε 1
  have hε₁_le : ε₁ ≤ ε := min_le_left ε 1
  let t₀ : ℕ := max 4 ⌈24 / ε₁⌉₊
  have ht₀ : 1 ≤ t₀ := by omega
  have ht₀_ge : 24 / ε₁ ≤ (t₀ : ℝ) :=
    (Nat.le_ceil (24 / ε₁)).trans (by exact_mod_cast le_max_right 4 ⌈24 / ε₁⌉₊)
  let η : ℝ := ε₁ / 4
  have hη : 0 < η := by positivity
  let δ_top : ℝ := (η ^ 4 / 100) ^ 4 / 64
  have hδ_top : 0 < δ_top := by positivity
  let ε_top : ℝ := ε₁ / 4
  have hε_top : 0 < ε_top := by positivity
  let ρ_sched (n : ℕ) : ℝ := ε₁ / (24 * ((n : ℝ) + 1))
  let F_sched (n : ℕ) : ℝ := (ρ_sched n) ^ 12 / 200
  let r_sched (n : ℕ) : ℕ := ⌈(η ^ 4 / 100) ^ 2 / (5 * (ρ_sched n) ^ 3)⌉₊ + 2
  have hF_pos : ∀ n, 0 < F_sched n := fun n => by dsimp only [F_sched, ρ_sched]; positivity
  obtain ⟨M_parts, M_colors, N_reg, hreg_all⟩ :=
    exists_simultaneous_regular_complex t₀ ht₀ hδ_top hε_top hF_pos r_sched
  let M_p : ℕ := max 1 M_parts
  let ρ_min : ℝ := ε₁ / (24 * ((M_colors : ℝ) + 1))
  have hρ_min : 0 < ρ_min := by positivity
  let δ : ℝ := (1 / 2 : ℝ) * η ^ 4 * ρ_min ^ 6 * (1 / (2 * (M_p : ℝ))) ^ 4
  have hδ : 0 < δ := by positivity
  let N₀ : ℕ := max N_reg (max (2 * M_p) 6)
  refine ⟨δ, N₀, hδ, fun V _ _ H hV hcnt => ?_⟩
  have hV_reg : N_reg ≤ Fintype.card V := (le_max_left _ _).trans hV
  have hV_2M : 2 * M_p ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hV
  have hV_6 : 6 ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hV
  obtain ⟨C, hC_eq, hC_ge, hC_le, hC_col, hC_pol, hC_lower, hC_top⟩ := hreg_all V H hV_reg
  let ρ : ℝ := ε₁ / (24 * ((C.pairColorCount : ℝ) + 1))
  let r : ℕ := r_sched C.complexity
  let H' : Colored3Graph Bool V :=
    ⟨fun s => @decide (isGoodTripleOf H C δ_top η ρ r s) (Classical.propDecidable _)⟩
  refine ⟨H', fun s hs => (of_decide_eq_true hs).1, ?_, ?_⟩
  · have hdel := k4_removal_deleted_lt H C hε₁ ht₀ ht₀_ge hC_eq hC_ge hC_le
      (le_max_right 1 M_parts) hV_2M hV_6 hC_pol hC_top
    have hV3 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
    exact hdel.trans_le (mul_le_mul_of_nonneg_right hε₁_le hV3)
  · rw [← k4Pattern_eq_const] at hcnt ⊢
    exact k4_removal_no_copies H C hε₁ hε₁_le1 hC_eq hC_le hC_col hC_pol
      (le_max_left 1 M_parts) (le_max_right 1 M_parts) hV_2M hC_lower hcnt

end Papers.arxiv_2503_17114
