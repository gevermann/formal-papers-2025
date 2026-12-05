module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Montellano-Ballesteros,
   Christian Rubio-Montiel, "On the dib-chromatic number of a digraph", arXiv:2511.08807v1,
   https://arxiv.org/abs/2511.08807. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_08807.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on the `dib`-Chromatic Number of Simple Bipartite Digraphs

This module formalizes the lower bounds for simple (oriented) bipartite digraphs and
orientations of complete bipartite graphs from Juan José Montellano-Ballesteros and
Christian Rubio-Montiel, *On the dib-chromatic number of a digraph* (`arXiv:2511.08807v1`),
under standard Lean axioms:

* Probabilistic equitable-partition lower bound
  (`ncard_left_le_dibChromaticNumber_of_equitable_partition_bound`).
* Logarithmic minimum-semidegree corollary
  (`ncard_left_le_dibChromaticNumber_of_log_degree_bound`).
* Greedy quadratic semidegree lower bounds for general simple bipartite digraphs
  (`ncard_left_le_dibChromaticNumber_of_two_mul_le_minPartDegree`) and for orientations of
  complete bipartite graphs
  (`ncard_left_le_dibChromaticNumber_of_orientation_sq_le_minPartDegree`).
* Two-step common-neighbor lower bound
  (`twoStepBetweenCount_add_one_le_dibChromaticNumber`).
* Directed-biclique coloring lemma (`le_dibChromaticNumber_of_directed_biclique`) and
  Zarankiewicz-type growth lower bound for orientations of complete bipartite graphs
  (`le_dibChromaticNumber_of_orientation_zarankiewicz`).
* Concrete joint-satisfiability witnesses for each main theorem on explicit regular
  orientations of complete bipartite graphs.
-/

public section

namespace Papers.arxiv_2511_08807

open Set Finset Relation

variable {V : Type*}

/-! ### Shared Bipartite Degree and Combinatorial Helpers -/

private theorem fintype_card_set_eq_ncard (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem two_mul_minPartDegree_le_ncard_right [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) (hA : A.Nonempty) :
    2 * minPartDegree D A ≤ B.ncard := by
  obtain ⟨x, hx⟩ := hA
  have hdisj : Disjoint (D.outNeighborSet x) (D.inNeighborSet x) :=
    Set.disjoint_left.mpr fun _ hout hin => hor.not_adj_symm hout hin
  have hsub : D.outNeighborSet x ∪ D.inNeighborSet x ⊆ B := by
    rintro y (hout | hin)
    · exact hbip.mem_right_of_adj_left hx hout
    · exact hbip.mem_right_of_adj_right hx hin
  have hsum : D.outDegree x + D.inDegree x ≤ B.ncard := by
    rw [Digraph.outDegree_eq_ncard, Digraph.inDegree_eq_ncard,
      ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hsub (Set.toFinite B)
  have h1 := minPartDegree_le_outDegree (D := D) hx
  have h2 := minPartDegree_le_inDegree (D := D) hx
  omega

private theorem outDegree_add_inDegree_eq_ncard_right [Fintype V] {D : Digraph V} {A B : Set V}
    (horK : IsOrientationOfCompleteBipartite D A B) {x : V} (hx : x ∈ A) :
    D.outDegree x + D.inDegree x = B.ncard := by
  have hdisj : Disjoint (D.outNeighborSet x) (D.inNeighborSet x) :=
    Set.disjoint_left.mpr fun _ hout hin => horK.isOriented.not_adj_symm hout hin
  have hunion : D.outNeighborSet x ∪ D.inNeighborSet x = B := by
    ext y
    simp only [Set.mem_union, Digraph.mem_outNeighborSet_iff, Digraph.mem_inNeighborSet_iff]
    rw [horK.adj_or_adj_iff]
    exact ⟨by rintro (⟨_, hyB⟩ | ⟨hxB, _⟩)
              · exact hyB
              · exact False.elim (Set.disjoint_left.mp horK.disjoint hx hxB),
           fun hyB => Or.inl ⟨hx, hyB⟩⟩
  rw [Digraph.outDegree_eq_ncard, Digraph.inDegree_eq_ncard,
    ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

private theorem IsOrientationOfCompleteBipartite.reverse {D : Digraph V} {A B : Set V}
    (horK : IsOrientationOfCompleteBipartite D A B) :
    IsOrientationOfCompleteBipartite D.reverse A B where
  isOriented := Digraph.isOriented_iff.mpr fun _ _ huv hvu => horK.isOriented.not_adj_symm hvu huv
  disjoint := horK.disjoint
  union_eq := horK.union_eq
  adj_or_adj_iff u v := by
    simpa [Digraph.reverse_adj, or_comm] using horK.adj_or_adj_iff (u := u) (v := v)

private theorem binomial_ratio_real_le (m δ s : ℕ) (hδ : δ < m) :
    ((m - δ).choose s : ℝ) * (m : ℝ) ^ s ≤ (m.choose s : ℝ) * ((m : ℝ) - (δ : ℝ)) ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hsub_pos : (0 : ℝ) < (m : ℝ) - (δ : ℝ) := by
      have : (δ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hδ; linarith
    by_cases hle : k + 1 ≤ m - δ
    · have hstep1 : ((k + 1 : ℕ) : ℝ) * ((m - δ).choose (k + 1) : ℝ) =
          ((m - δ).choose k : ℝ) * ((m - δ - k : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [Nat.choose_succ_right_eq (m - δ) k] :
          (k + 1) * (m - δ).choose (k + 1) = (m - δ).choose k * (m - δ - k))
      have hstep2 : ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
          (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [Nat.choose_succ_right_eq m k] :
          (k + 1) * m.choose (k + 1) = m.choose k * (m - k))
      have hineq : ((m - δ - k : ℕ) : ℝ) * (m : ℝ) ≤
          ((m - k : ℕ) : ℝ) * ((m : ℝ) - (δ : ℝ)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) δ]
      have hmul : ((k + 1 : ℕ) : ℝ) * (((m - δ).choose (k + 1) : ℝ) * (m : ℝ) ^ (k + 1)) ≤
          ((k + 1 : ℕ) : ℝ) * ((m.choose (k + 1) : ℝ) * ((m : ℝ) - (δ : ℝ)) ^ (k + 1)) := by
        calc
          ((k + 1 : ℕ) : ℝ) * (((m - δ).choose (k + 1) : ℝ) * (m : ℝ) ^ (k + 1))
              = (((k + 1 : ℕ) : ℝ) * ((m - δ).choose (k + 1) : ℝ)) * ((m : ℝ) ^ k * (m : ℝ)) := by
                ring
          _ = (((m - δ).choose k : ℝ) * (m : ℝ) ^ k) * (((m - δ - k : ℕ) : ℝ) * (m : ℝ)) := by
                rw [hstep1]; ring
          _ ≤ ((m.choose k : ℝ) * ((m : ℝ) - (δ : ℝ)) ^ k) *
                (((m - k : ℕ) : ℝ) * ((m : ℝ) - (δ : ℝ))) := by gcongr
          _ = (((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)) *
                (((m : ℝ) - (δ : ℝ)) ^ k * ((m : ℝ) - (δ : ℝ))) := by rw [hstep2]; ring
          _ = ((k + 1 : ℕ) : ℝ) * ((m.choose (k + 1) : ℝ) * ((m : ℝ) - (δ : ℝ)) ^ (k + 1)) := by
                ring
      exact le_of_mul_le_mul_left hmul (by positivity)
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]; positivity

private theorem exists_perm_image_eq {m : ℕ} {U₁ U₂ : Finset (Fin m)} (hcard : U₁.card = U₂.card) :
    ∃ τ : Equiv.Perm (Fin m), U₁.image τ = U₂ := by
  classical
  let e₁ := Fintype.equivOfCardEq (show Fintype.card {x : Fin m // x ∈ U₁} =
    Fintype.card {x : Fin m // x ∈ U₂} by simpa [Fintype.card_coe] using hcard)
  let e₂ := Fintype.equivOfCardEq (show Fintype.card {x : Fin m // x ∉ U₁} =
    Fintype.card {x : Fin m // x ∉ U₂} by
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard])
  let τ : Equiv.Perm (Fin m) :=
    { toFun := fun x => if hx : x ∈ U₁ then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ U₂ then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
      left_inv := fun x => by by_cases hx : x ∈ U₁ <;> simp [hx, (e₁ ⟨x, _⟩).2, (e₂ ⟨x, _⟩).2]
      right_inv := fun y => by
        by_cases hy : y ∈ U₂ <;> simp [hy, (e₁.symm ⟨y, _⟩).2, (e₂.symm ⟨y, _⟩).2] }
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ => by subst h; simp [τ, hx],
    fun hy => ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, by simp [τ, (e₁.symm ⟨y, hy⟩).2]⟩⟩

private theorem card_perm_image_eq_const {m : ℕ} (S U₁ U₂ : Finset (Fin m))
    (h1 : U₁.card = S.card) (h2 : U₂.card = S.card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun σ : Equiv.Perm (Fin m) =>
      S.image (⇑σ) = U₁).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun σ : Equiv.Perm (Fin m) =>
      S.image (⇑σ) = U₂).card := by
  classical
  obtain ⟨τ, hτ⟩ := exists_perm_image_eq (h1.trans h2.symm)
  have himg : ∀ (ρ σ : Equiv.Perm (Fin m)), S.image (⇑(ρ * σ)) = (S.image (⇑σ)).image (⇑ρ) := by
    intro ρ σ; ext y; simp only [Finset.mem_image, Equiv.Perm.mul_apply]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨σ x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩⟩
  refine Finset.card_bij (fun σ _ => τ * σ)
    (fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; rw [himg, hσ, hτ])
    (fun _ _ _ _ h => mul_left_cancel h) fun σ hσ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  refine ⟨τ⁻¹ * σ, ?_, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [himg, hσ, ← hτ]; ext x; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by simpa [← h] using hz,
    fun hx => ⟨τ x, ⟨x, hx, rfl⟩, by simp⟩⟩

private theorem card_perm_image_subset_mul_choose {m : ℕ} (S T : Finset (Fin m)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun σ : Equiv.Perm (Fin m) =>
      S.image (⇑σ) ⊆ T).card * m.choose S.card = T.card.choose S.card * m.factorial := by
  classical
  let F : Finset (Fin m) → Finset (Equiv.Perm (Fin m)) := fun U =>
    (Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun σ : Equiv.Perm (Fin m) =>
      S.image (⇑σ) = U
  have hdisj : ∀ P : Finset (Finset (Fin m)), (P : Set (Finset (Fin m))).PairwiseDisjoint F := by
    intro _ U₁ _ U₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro σ h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub_eq : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun σ : Equiv.Perm (Fin m) =>
      S.image (⇑σ) ⊆ T) = (T.powersetCard S.card).biUnion F := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, F]
    exact ⟨fun h => ⟨S.image (⇑σ), ⟨h, Finset.card_image_of_injective S σ.injective⟩, rfl⟩,
      fun ⟨_, ⟨hUT, _⟩, h⟩ => h ▸ hUT⟩
  have hall_eq : (Finset.univ : Finset (Equiv.Perm (Fin m))) =
      ((Finset.univ : Finset (Fin m)).powersetCard S.card).biUnion F := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard, F,
      Finset.mem_filter, true_and, true_iff]
    exact ⟨S.image (⇑σ), ⟨Finset.subset_univ _, Finset.card_image_of_injective S σ.injective⟩, rfl⟩
  have hcard_sub : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun σ : Equiv.Perm (Fin m) =>
      S.image (⇑σ) ⊆ T).card = T.card.choose S.card * (F S).card := by
    rw [hsub_eq, Finset.card_biUnion (hdisj _),
      Finset.sum_congr rfl fun U hU =>
        card_perm_image_eq_const S U S (Finset.mem_powersetCard.mp hU).2 rfl,
      Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hcard_all : m.factorial = m.choose S.card * (F S).card := by
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← h1, hall_eq, Finset.card_biUnion (hdisj _),
      Finset.sum_congr rfl fun U hU =>
        card_perm_image_eq_const S U S (Finset.mem_powersetCard.mp hU).2 rfl,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hcard_sub, hcard_all]; ring

private theorem div_le_card_mod_block {m n : ℕ} (j : Fin n) :
    m / n ≤ ((Finset.univ : Finset (Fin m)).filter fun t => t.1 % n = j.1).card := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
  let g : Fin (m / n) → Fin m := fun k =>
    ⟨k.1 * n + j.1, by
      have := le_trans (Nat.mul_le_mul_right n k.2) (Nat.div_mul_le_self m n); nlinarith [j.2]⟩
  have hginj : Function.Injective g := fun k₁ k₂ h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel (congrArg Fin.val h)))
  have hsub : (Finset.univ : Finset (Fin (m / n))).image g ⊆
      (Finset.univ : Finset (Fin m)).filter fun t => t.1 % n = j.1 := by
    intro t ht; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  simpa [Finset.card_image_of_injective _ hginj] using Finset.card_le_card hsub

private theorem card_filter_not_adj_le [Fintype V] {D : Digraph V} {A B : Set V}
    [DecidableRel D.Adj] (hbip : IsBipartiteWith D A B) {m : ℕ} (eB : Fin m ≃ B)
    {x : V} (hx : x ∈ A) :
    ((Finset.univ : Finset (Fin m)).filter fun t => ¬ D.Adj x (eB t).1).card ≤
      m - minPartDegree D A := by
  classical
  have hpos : ((Finset.univ : Finset (Fin m)).filter fun t => D.Adj x (eB t).1).card =
      D.outDegree x := by
    rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun t _ => (eB t).1)
      (fun t ht => by simpa [Digraph.mem_outNeighborSet_iff] using (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h => eB.injective (Subtype.ext h)) fun y hy => ?_
    have hxy : D.Adj x y := by simpa [Digraph.mem_outNeighborSet_iff] using hy
    exact ⟨eB.symm ⟨y, hbip.mem_right_of_adj_left hx hxy⟩, by simpa using hxy, by simp⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun t => D.Adj x (eB t).1)
  rw [Finset.card_univ, Fintype.card_fin, hpos] at hsum
  have := minPartDegree_le_outDegree (D := D) hx; omega

/-! ### Probabilistic Equitable-Partition Lower Bound and Logarithmic Corollary -/

private theorem exists_equitable_bColoring [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) (hA : A.Nonempty)
    (hAB : A.ncard ≤ B.ncard)
    (hbound : 2 * (A.ncard : ℝ) ^ 2 <
      ((B.ncard : ℝ) / ((B.ncard : ℝ) - (minPartDegree D A : ℝ))) ^ (B.ncard / A.ncard)) :
    ∃ c : V → Fin A.ncard,
      IsAcyclicBColoring D c ∧ (∀ x ∈ A, IsBVertex D c x) ∧
        (∀ j : Fin A.ncard, ∃ x ∈ A, c x = j) := by
  classical
  set n := A.ncard
  set m := B.ncard
  set δ := minPartDegree D A
  have hn_pos : 0 < n := (Set.ncard_pos (Set.toFinite A)).mpr hA
  by_cases hn1 : n = 1
  · let c : V → Fin n := fun _ => ⟨0, hn_pos⟩
    have hAsub : A.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
    have hacyc : D.IsAcyclicColoring c := Digraph.isAcyclicColoring_iff.mpr fun _ =>
      hbip.isAcyclic_induce_of_subsingleton_left hor (hAsub.anti Set.inter_subset_right)
    have hallb : ∀ x : V, IsBVertex D c x := fun x =>
      isBVertex_iff.mpr ⟨isBPlusVertex_iff.mpr fun j hj => False.elim (hj (by ext; omega)),
        isBMinusVertex_iff.mpr fun j hj => False.elim (hj (by ext; omega))⟩
    obtain ⟨a₀, ha₀⟩ := hA
    have hbc : IsBColoring D c := isBColoring_iff.mpr fun j =>
      ⟨⟨a₀, by ext; omega, (isBVertex_iff.mp (hallb a₀)).1⟩,
        ⟨a₀, by ext; omega, (isBVertex_iff.mp (hallb a₀)).2⟩⟩
    exact ⟨c, isAcyclicBColoring_iff.mpr ⟨hacyc, hbc⟩, fun x _ => hallb x,
      fun j => ⟨a₀, ha₀, by ext; omega⟩⟩
  · have h2δ : 2 * δ ≤ m := two_mul_minPartDegree_le_ncard_right hbip hor hA
    have hδm : δ < m := by omega
    have hmδ_pos : (0 : ℝ) < (m : ℝ) - (δ : ℝ) := by
      have : (δ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hδm; linarith
    have hbase_ge1 : (1 : ℝ) ≤ (m : ℝ) / ((m : ℝ) - (δ : ℝ)) := by
      rw [one_le_div hmδ_pos]; linarith [Nat.cast_nonneg (α := ℝ) δ]
    let eA : A ≃ Fin n := Fintype.equivOfCardEq (by simp [fintype_card_set_eq_ncard A, n])
    let eB : Fin m ≃ B := Fintype.equivOfCardEq (by simp [fintype_card_set_eq_ncard B, m])
    let I : Fin n → Finset (Fin m) := fun j =>
      (Finset.univ : Finset (Fin m)).filter fun t => t.1 % n = j.1
    let Tout : V → Finset (Fin m) := fun x =>
      (Finset.univ : Finset (Fin m)).filter fun t => ¬ D.Adj x (eB t).1
    let Tin : V → Finset (Fin m) := fun x =>
      (Finset.univ : Finset (Fin m)).filter fun t => ¬ D.Adj (eB t).1 x
    let badSet : Fin n → Finset (Fin m) → Finset (Equiv.Perm (Fin m)) := fun j T =>
      (Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun σ : Equiv.Perm (Fin m) =>
        (I j).image (⇑σ) ⊆ T
    have hTout_card : ∀ x ∈ A, (Tout x).card ≤ m - δ := fun x hx =>
      card_filter_not_adj_le hbip eB hx
    have hTin_card : ∀ x ∈ A, (Tin x).card ≤ m - δ := fun x hx => by
      have hrev : minPartDegree D.reverse A = minPartDegree D A := by
        simp only [minPartDegree_def, Digraph.outDegree_reverse, Digraph.inDegree_reverse, min_comm]
      simpa [Tin, hrev] using card_filter_not_adj_le hbip.reverse eB hx
    have hbad_single : ∀ (j : Fin n) (T : Finset (Fin m)), T.card ≤ m - δ →
        2 * (n : ℝ) ^ 2 * ((badSet j T).card : ℝ) < (m.factorial : ℝ) := by
      intro j T hTcard
      set s := (I j).card
      set P := (badSet j T).card
      have hs_le : s ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ (I j)
      have hstrict : 2 * (n : ℝ) ^ 2 < ((m : ℝ) / ((m : ℝ) - (δ : ℝ))) ^ s :=
        lt_of_lt_of_le hbound (pow_le_pow_right₀ hbase_ge1 (div_le_card_mod_block j))
      by_cases hP0 : P = 0
      · rw [hP0, Nat.cast_zero, mul_zero]; exact Nat.cast_pos.mpr (Nat.factorial_pos m)
      · have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
        have hcnt : (P : ℝ) * (m.choose s : ℝ) = (T.card.choose s : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast card_perm_image_subset_mul_choose (I j) T
        have hch_le : (T.card.choose s : ℝ) ≤ ((m - δ).choose s : ℝ) :=
          Nat.cast_le.mpr (Nat.choose_le_choose s hTcard)
        have hch_pos : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs_le)
        have hbin := binomial_ratio_real_le m δ s hδm
        have hPm : (P : ℝ) * (m : ℝ) ^ s ≤ ((m : ℝ) - (δ : ℝ)) ^ s * (m.factorial : ℝ) := by
          have h1 : (P : ℝ) * (m.choose s : ℝ) * (m : ℝ) ^ s ≤
              (m.choose s : ℝ) * (((m : ℝ) - (δ : ℝ)) ^ s * (m.factorial : ℝ)) := by
            calc
              (P : ℝ) * (m.choose s : ℝ) * (m : ℝ) ^ s
                  = (T.card.choose s : ℝ) * (m.factorial : ℝ) * (m : ℝ) ^ s := by rw [hcnt]
              _ ≤ ((m - δ).choose s : ℝ) * (m.factorial : ℝ) * (m : ℝ) ^ s := by gcongr
              _ = (((m - δ).choose s : ℝ) * (m : ℝ) ^ s) * (m.factorial : ℝ) := by ring
              _ ≤ ((m.choose s : ℝ) * ((m : ℝ) - (δ : ℝ)) ^ s) * (m.factorial : ℝ) := by gcongr
              _ = (m.choose s : ℝ) * (((m : ℝ) - (δ : ℝ)) ^ s * (m.factorial : ℝ)) := by ring
          exact le_of_mul_le_mul_left (by linarith) hch_pos
        have hpow_pos : (0 : ℝ) < ((m : ℝ) - (δ : ℝ)) ^ s := pow_pos hmδ_pos s
        have hstrict' : 2 * (n : ℝ) ^ 2 * ((m : ℝ) - (δ : ℝ)) ^ s < (m : ℝ) ^ s := by
          rw [div_pow] at hstrict; exact (lt_div_iff₀ hpow_pos).mp hstrict
        have hmul_lt : (2 * (n : ℝ) ^ 2 * (P : ℝ)) * ((m : ℝ) - (δ : ℝ)) ^ s <
            (m.factorial : ℝ) * ((m : ℝ) - (δ : ℝ)) ^ s := by
          calc
            (2 * (n : ℝ) ^ 2 * (P : ℝ)) * ((m : ℝ) - (δ : ℝ)) ^ s
                = (P : ℝ) * (2 * (n : ℝ) ^ 2 * ((m : ℝ) - (δ : ℝ)) ^ s) := by ring
            _ < (P : ℝ) * (m : ℝ) ^ s := mul_lt_mul_of_pos_left hstrict' hPpos
            _ ≤ (m.factorial : ℝ) * ((m : ℝ) - (δ : ℝ)) ^ s := by linarith
        exact lt_of_mul_lt_mul_right hmul_lt (le_of_lt hpow_pos)
    let bad : Finset (Equiv.Perm (Fin m)) :=
      A.toFinset.biUnion fun x => (Finset.univ : Finset (Fin n)).biUnion fun j =>
        badSet j (Tout x) ∪ badSet j (Tin x)
    have hbad_le : bad.card ≤
        ∑ x ∈ A.toFinset, ∑ j : Fin n, ((badSet j (Tout x)).card + (badSet j (Tin x)).card) :=
      le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ =>
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _))
    have hbad_lt : bad.card < m.factorial := by
      obtain ⟨a₀, ha₀⟩ := hA
      have hsum_lt :
          (∑ x ∈ A.toFinset, ∑ j : Fin n, (2 * (n : ℝ) ^ 2 *
            (((badSet j (Tout x)).card : ℝ) + ((badSet j (Tin x)).card : ℝ)))) <
          ∑ _x ∈ A.toFinset, ∑ _j : Fin n, (2 * (m.factorial : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨a₀, Set.mem_toFinset.mpr ha₀⟩ fun x hx =>
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ fun j _ => by
            linarith [hbad_single j (Tout x) (hTout_card x (Set.mem_toFinset.mp hx)),
              hbad_single j (Tin x) (hTin_card x (Set.mem_toFinset.mp hx))]
      have hAcard : A.toFinset.card = n := (Set.ncard_eq_toFinset_card' A).symm
      rw [show (∑ _x ∈ A.toFinset, ∑ _j : Fin n, (2 * (m.factorial : ℝ))) =
            2 * (n : ℝ) ^ 2 * (m.factorial : ℝ) by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hAcard, nsmul_eq_mul]
            ring,
          show (∑ x ∈ A.toFinset, ∑ j : Fin n, (2 * (n : ℝ) ^ 2 *
              (((badSet j (Tout x)).card : ℝ) + ((badSet j (Tin x)).card : ℝ)))) =
            2 * (n : ℝ) ^ 2 * ((∑ x ∈ A.toFinset, ∑ j : Fin n,
              ((badSet j (Tout x)).card + (badSet j (Tin x)).card) : ℕ) : ℝ) by
            simp only [Nat.cast_sum, Nat.cast_add, Finset.mul_sum]] at hsum_lt
      exact Nat.cast_lt.mp (lt_of_le_of_lt (Nat.cast_le.mpr hbad_le)
        (lt_of_mul_lt_mul_left hsum_lt (by positivity)))
    have hne_compl : (Finset.univ \ bad : Finset (Equiv.Perm (Fin m))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hle; omega
    obtain ⟨σ, hσ⟩ := hne_compl
    have hgood : ∀ x ∈ A, ∀ j : Fin n,
        (∃ t ∈ I j, D.Adj x (eB (σ t)).1) ∧ (∃ t ∈ I j, D.Adj (eB (σ t)).1 x) := by
      intro x hx j
      have hnot : σ ∉ bad := (Finset.mem_sdiff.mp hσ).2
      simp only [bad, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset,
        Finset.mem_union, badSet, Finset.mem_filter] at hnot
      push Not at hnot
      obtain ⟨hout, hin⟩ := hnot x hx j
      obtain ⟨_, hy₁_img, hy₁_not⟩ := Finset.not_subset.mp hout
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hy₁_img
      obtain ⟨_, hy₂_img, hy₂_not⟩ := Finset.not_subset.mp hin
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hy₂_img
      simp only [Tout, Tin, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        at hy₁_not hy₂_not
      exact ⟨⟨t₁, ht₁, hy₁_not⟩, ⟨t₂, ht₂, hy₂_not⟩⟩
    let c : V → Fin n := fun v =>
      if hv : v ∈ A then eA ⟨v, hv⟩
      else ⟨(σ.symm (eB.symm ⟨v, (hbip.mem_or_mem v).resolve_left hv⟩)).1 % n,
        Nat.mod_lt _ hn_pos⟩
    have hcA : ∀ x (hx : x ∈ A), c x = eA ⟨x, hx⟩ := fun x hx => by simp [c, hx]
    have hcB : ∀ t : Fin m, c (eB (σ t)).1 = ⟨t.1 % n, Nat.mod_lt _ hn_pos⟩ := fun t => by
      have hnotA : (eB (σ t)).1 ∉ A := hbip.not_mem_left (eB (σ t)).2
      simp only [c, dite_eq_right hnotA]
      rw [show (⟨(eB (σ t)).1, (hbip.mem_or_mem _).resolve_left hnotA⟩ : B) = eB (σ t) from rfl,
        eB.symm_apply_apply, Equiv.symm_apply_apply]
    have hacyc : D.IsAcyclicColoring c := Digraph.isAcyclicColoring_iff.mpr fun j =>
      hbip.isAcyclic_induce_of_subsingleton_left hor fun u ⟨hcu, huA⟩ v ⟨hcv, hvA⟩ =>
        congrArg Subtype.val (eA.injective
          ((by simpa [hcA u huA] using hcu : eA ⟨u, huA⟩ = j).trans
            (by simpa [hcA v hvA] using hcv : eA ⟨v, hvA⟩ = j).symm))
    have hallb : ∀ x ∈ A, IsBVertex D c x := fun x hx =>
      isBVertex_iff.mpr
        ⟨isBPlusVertex_iff.mpr fun j _ => by
          obtain ⟨⟨t, ht, hadj⟩, _⟩ := hgood x hx j
          exact ⟨(eB (σ t)).1, hadj, by rw [hcB t]; exact Fin.ext (Finset.mem_filter.mp ht).2⟩,
         isBMinusVertex_iff.mpr fun j _ => by
          obtain ⟨_, ⟨t, ht, hadj⟩⟩ := hgood x hx j
          exact ⟨(eB (σ t)).1, hadj, by rw [hcB t]; exact Fin.ext (Finset.mem_filter.mp ht).2⟩⟩
    have hsurj : ∀ j : Fin n, ∃ x ∈ A, c x = j := fun j =>
      ⟨(eA.symm j).1, (eA.symm j).2, by rw [hcA _ (eA.symm j).2]; exact eA.apply_symm_apply j⟩
    have hbc : IsBColoring D c := isBColoring_iff.mpr fun j => by
      obtain ⟨x, hxA, hcx⟩ := hsurj j
      exact ⟨⟨x, hcx, (isBVertex_iff.mp (hallb x hxA)).1⟩,
        ⟨x, hcx, (isBVertex_iff.mp (hallb x hxA)).2⟩⟩
    exact ⟨c, isAcyclicBColoring_iff.mpr ⟨hacyc, hbc⟩, hallb, hsurj⟩

/-- Probabilistic equitable-partition lower bound: for a finite simple (oriented) bipartite
digraph `D = (A, B)` with `A` nonempty and `|A| ≤ |B|`, if
`2 * |A| ^ 2 < (|B| / (|B| - δ_A)) ^ (|B| / |A|)`, then `|A| ≤ dibChromaticNumber D` and `D`
admits an acyclic `b`-coloring with `|A|` colors in which every vertex of `A` is a `b`-vertex. -/
theorem ncard_left_le_dibChromaticNumber_of_equitable_partition_bound [Fintype V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) (hA : A.Nonempty)
    (hAB : A.ncard ≤ B.ncard)
    (hbound : 2 * (A.ncard : ℝ) ^ 2 <
      ((B.ncard : ℝ) / ((B.ncard : ℝ) - (minPartDegree D A : ℝ))) ^ (B.ncard / A.ncard)) :
    A.ncard ≤ dibChromaticNumber D ∧
      ∃ c : V → Fin A.ncard, IsAcyclicBColoring D c ∧ ∀ x ∈ A, IsBVertex D c x := by
  obtain ⟨c, hcol, hallb, _⟩ := exists_equitable_bColoring hbip hor hA hAB hbound
  exact ⟨le_dibChromaticNumber_of_acyclicBColorable (acyclicBColorable_iff.mpr ⟨c, hcol⟩),
    ⟨c, hcol, hallb⟩⟩

/-- Logarithmic minimum-semidegree lower bound: for a finite simple bipartite digraph `D = (A, B)`
with `A` nonempty, `|A| ≤ |B|`, and `⌊|B| / |A|⌋ = p * (1 + 2 * log₂ |A|)`, if
`|B| * (1 - 1 / 2 ^ (1 / p)) < δ_A`, then `|A| ≤ dibChromaticNumber D`. -/
theorem ncard_left_le_dibChromaticNumber_of_log_degree_bound [Fintype V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) (hA : A.Nonempty)
    (hAB : A.ncard ≤ B.ncard) {p : ℝ}
    (hp : ((B.ncard / A.ncard : ℕ) : ℝ) = p * (1 + 2 * Real.logb 2 (A.ncard : ℝ)))
    (hdeg : (B.ncard : ℝ) * (1 - 1 / (2 : ℝ) ^ (1 / p)) < (minPartDegree D A : ℝ)) :
    A.ncard ≤ dibChromaticNumber D := by
  set n := A.ncard
  set m := B.ncard
  set δ := minPartDegree D A
  have hn_pos : 0 < n := (Set.ncard_pos (Set.toFinite A)).mpr hA
  have hq_pos : 0 < m / n := Nat.div_pos hAB hn_pos
  have h2δ : 2 * δ ≤ m := two_mul_minPartDegree_le_ncard_right hbip hor hA
  have hmδ_pos : (0 : ℝ) < (m : ℝ) - (δ : ℝ) := by
    have : (δ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega); linarith
  have hlog_nn : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn_pos)
  have hq_posR : (0 : ℝ) < ((m / n : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
  have hp_pos : (0 : ℝ) < p := by nlinarith
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hbase_lt : (2 : ℝ) ^ (1 / p) < (m : ℝ) / ((m : ℝ) - (δ : ℝ)) := by
    rw [lt_div_iff₀ hmδ_pos]
    have hsub : (m : ℝ) - (δ : ℝ) < (m : ℝ) / (2 : ℝ) ^ (1 / p) := by
      have : (m : ℝ) - (m : ℝ) / (2 : ℝ) ^ (1 / p) =
          (m : ℝ) * (1 - 1 / (2 : ℝ) ^ (1 / p)) := by ring
      linarith
    linarith [(lt_div_iff₀ h2p_pos).mp hsub]
  have hpow_lt := pow_lt_pow_left₀ hbase_lt (le_of_lt h2p_pos) (Nat.ne_of_gt hq_pos)
  have hlhs_eq : ((2 : ℝ) ^ (1 / p)) ^ (m / n) = 2 * (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : 1 / p * ((m / n : ℕ) : ℝ) = 1 + 2 * Real.logb 2 (n : ℝ) := by
      rw [hp]; field_simp [ne_of_gt hp_pos]
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      mul_comm 2 (Real.logb 2 (n : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn_pos),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hlhs_eq] at hpow_lt
  exact (ncard_left_le_dibChromaticNumber_of_equitable_partition_bound
    hbip hor hA hAB hpow_lt).1

/-! ### Greedy Quadratic Minimum-Semidegree Lower Bounds -/

private theorem exists_fresh_outNeighbor [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {x : V} (hx : x ∈ A) (S : Finset V)
    (hcard : S.card < D.outDegree x) :
    ∃ y : V, y ∈ B ∧ y ∉ S ∧ D.Adj x y := by
  classical
  have hdeg : (D.outNeighborSet x).toFinset.card = D.outDegree x := by
    rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
  have hnot : ¬ (D.outNeighborSet x).toFinset ⊆ S := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨y, hyN, hyS⟩ := Finset.not_subset.mp hnot
  have hadj : D.Adj x y := by simpa [Digraph.mem_outNeighborSet_iff] using hyN
  exact ⟨y, hbip.mem_right_of_adj_left hx hadj, hyS, hadj⟩

private theorem extend_two_neighbors [Fintype V] {D : Digraph V} {A B : Set V} {n : ℕ}
    (hbip : IsBipartiteWith D A B) {u : V} (hu : u ∈ A) (col : Fin n)
    (S : Finset V) (hSB : (S : Set V) ⊆ B) (f : V → Fin n)
    (hcard : S.card + 2 ≤ minPartDegree D A) :
    ∃ (S' : Finset V) (f' : V → Fin n),
      (S' : Set V) ⊆ B ∧ S'.card ≤ S.card + 2 ∧
      (∀ z ∈ S, z ∈ S' ∧ f' z = f z) ∧
      (∃ y ∈ S', D.Adj u y ∧ f' y = col) ∧ (∃ y ∈ S', D.Adj y u ∧ f' y = col) := by
  classical
  obtain ⟨y₁, hy₁B, hy₁S, hadj₁⟩ := exists_fresh_outNeighbor hbip hu S
    (by have := minPartDegree_le_outDegree (D := D) hu; omega)
  let S₁ := insert y₁ S
  let f₁ := Function.update f y₁ col
  have hS₁c : S₁.card = S.card + 1 := Finset.card_insert_of_notMem hy₁S
  obtain ⟨y₂, hy₂B, hy₂S, hadj₂⟩ := exists_fresh_outNeighbor hbip.reverse hu S₁
    (by rw [Digraph.outDegree_reverse]; have := minPartDegree_le_inDegree (D := D) hu; omega)
  let S₂ := insert y₂ S₁
  let f₂ := Function.update f₁ y₂ col
  have hne12 : y₁ ≠ y₂ := fun h => hy₂S (h ▸ Finset.mem_insert_self y₁ S)
  refine ⟨S₂, f₂, fun z hz => ?_, by rw [Finset.card_insert_of_notMem hy₂S, hS₁c], fun z hz => ?_,
    ⟨y₁, Finset.mem_insert_of_mem (Finset.mem_insert_self y₁ S), hadj₁, by simp [f₂, f₁, hne12]⟩,
    ⟨y₂, Finset.mem_insert_self y₂ S₁, hadj₂, by simp [f₂]⟩⟩
  · simp only [S₂, S₁, Finset.mem_coe, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz <;> [exact hy₂B; exact hy₁B; exact hSB hz]
  · have hne1 : z ≠ y₁ := fun h => hy₁S (h ▸ hz)
    have hne2 : z ≠ y₂ := fun h => hy₂S (Finset.mem_insert_of_mem (h ▸ hz))
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz), by simp [f₂, f₁, hne2, hne1]⟩

private theorem extend_one_of_orientation [Fintype V] {D : Digraph V} {A B : Set V} {n : ℕ}
    (horK : IsOrientationOfCompleteBipartite D A B) {u : V} (hu : u ∈ A) (col : Fin n)
    (S : Finset V) (hSB : (S : Set V) ⊆ B) (f : V → Fin n)
    {v₀ : V} (hv₀S : v₀ ∈ S) (hfv₀ : f v₀ = col) (hcard : S.card < minPartDegree D A) :
    ∃ (S' : Finset V) (f' : V → Fin n),
      (S' : Set V) ⊆ B ∧ S'.card ≤ S.card + 1 ∧
      (∀ z ∈ S, z ∈ S' ∧ f' z = f z) ∧
      (∃ y ∈ S', D.Adj u y ∧ f' y = col) ∧ (∃ y ∈ S', D.Adj y u ∧ f' y = col) := by
  classical
  have hstep : ∀ {P : V → Prop}, (∃ y ∈ B, y ∉ S ∧ P y) →
      ∃ (S' : Finset V) (f' : V → Fin n), (S' : Set V) ⊆ B ∧ S'.card ≤ S.card + 1 ∧
        (∀ z ∈ S, z ∈ S' ∧ f' z = f z) ∧ ∃ y ∈ S', P y ∧ f' y = col := by
    rintro P ⟨y, hyB, hyS, hPy⟩
    refine ⟨insert y S, Function.update f y col, fun z hz => ?_,
      by rw [Finset.card_insert_of_notMem hyS],
      fun z hz => ⟨Finset.mem_insert_of_mem hz,
        Function.update_of_ne (show z ≠ y from fun h => hyS (h ▸ hz)) col f⟩,
      ⟨y, Finset.mem_insert_self y S, hPy, Function.update_self y col f⟩⟩
    simp only [Finset.mem_coe, Finset.mem_insert] at hz
    rcases hz with rfl | hz <;> [exact hyB; exact hSB hz]
  rcases horK.adj_or_adj_iff.mpr (Or.inl ⟨hu, hSB hv₀S⟩) with hout | hin
  · have hdeg : S.card < D.reverse.outDegree u := by
      rw [Digraph.outDegree_reverse]
      exact lt_of_lt_of_le hcard (minPartDegree_le_inDegree hu)
    obtain ⟨S', f', hSB', hSc', hpres, hin'⟩ :=
      hstep (exists_fresh_outNeighbor horK.isBipartiteWith.reverse hu S hdeg)
    exact ⟨S', f', hSB', hSc', hpres,
      ⟨v₀, (hpres v₀ hv₀S).1, hout, (hpres v₀ hv₀S).2.trans hfv₀⟩, hin'⟩
  · obtain ⟨S', f', hSB', hSc', hpres, hout'⟩ := hstep
      (exists_fresh_outNeighbor horK.isBipartiteWith hu S
        (lt_of_lt_of_le hcard (minPartDegree_le_outDegree hu)))
    exact ⟨S', f', hSB', hSc', hpres, hout',
      ⟨v₀, (hpres v₀ hv₀S).1, hin, (hpres v₀ hv₀S).2.trans hfv₀⟩⟩

private theorem extend_many_of_orientation [Fintype V] {D : Digraph V} {A B : Set V} {n : ℕ}
    (horK : IsOrientationOfCompleteBipartite D A B) (S₀ : Finset V) (hS₀B : (S₀ : Set V) ⊆ B)
    (f₀ : V → Fin n) (k : ℕ) (u : Fin k → V) (hu : ∀ i, u i ∈ A) (col : Fin k → Fin n)
    (v : Fin k → V) (hv : ∀ i, v i ∈ S₀ ∧ f₀ (v i) = col i)
    (hcard : S₀.card + k ≤ minPartDegree D A) :
    ∃ (S : Finset V) (f : V → Fin n),
      (S : Set V) ⊆ B ∧ S.card ≤ S₀.card + k ∧
      (∀ z ∈ S₀, z ∈ S ∧ f z = f₀ z) ∧
      ∀ i : Fin k, (∃ y ∈ S, D.Adj (u i) y ∧ f y = col i) ∧
        (∃ y ∈ S, D.Adj y (u i) ∧ f y = col i) := by
  induction k with
  | zero => exact ⟨S₀, f₀, hS₀B, by simp, fun z hz => ⟨hz, rfl⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨S₁, f₁, hS₁B, hS₁c, hpres₁, hwit₁⟩ := ih (fun i => u i.castSucc)
      (fun i => hu i.castSucc) (fun i => col i.castSucc) (fun i => v i.castSucc)
      (fun i => hv i.castSucc) (by omega)
    obtain ⟨hvS₀, hfv₀⟩ := hv (Fin.last k)
    obtain ⟨hvS₁, hfv₁⟩ := hpres₁ (v (Fin.last k)) hvS₀
    obtain ⟨S₂, f₂, hS₂B, hS₂c, hpres12, hout, hin⟩ :=
      extend_one_of_orientation horK (hu (Fin.last k)) (col (Fin.last k)) S₁ hS₁B f₁ hvS₁
        (hfv₁.trans hfv₀) (by omega)
    refine ⟨S₂, f₂, hS₂B, by omega, fun z hz => by
      obtain ⟨hz1, hf1⟩ := hpres₁ z hz; obtain ⟨hz2, hf2⟩ := hpres12 z hz1
      exact ⟨hz2, hf2.trans hf1⟩, fun i => ?_⟩
    refine Fin.lastCases ⟨hout, hin⟩ (fun j => ?_) i
    obtain ⟨⟨w₁, hw₁, ha₁, hc₁⟩, ⟨w₂, hw₂, ha₂, hc₂⟩⟩ := hwit₁ j
    exact ⟨⟨w₁, (hpres12 w₁ hw₁).1, ha₁, (hpres12 w₁ hw₁).2.trans hc₁⟩,
      ⟨w₂, (hpres12 w₂ hw₂).1, ha₂, (hpres12 w₂ hw₂).2.trans hc₂⟩⟩

private theorem le_dibChromaticNumber_of_partial_coloring [Finite V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {n : ℕ} (hn : 0 < n)
    (eA : Fin n ≃ A) (S : Finset V) (hSB : (S : Set V) ⊆ B) (f : V → Fin n)
    (hwit : ∀ i j : Fin n, i ≠ j →
      (∃ y ∈ S, D.Adj (eA i).1 y ∧ f y = j) ∧ (∃ y ∈ S, D.Adj y (eA i).1 ∧ f y = j)) :
    n ≤ dibChromaticNumber D := by
  classical
  let c : V → Fin n := fun v =>
    if hv : v ∈ A then eA.symm ⟨v, hv⟩ else if v ∈ S then f v else ⟨0, hn⟩
  have hcA : ∀ i : Fin n, c (eA i).1 = i := fun i => by simp [c, (eA i).2]
  have hcS : ∀ y ∈ S, c y = f y := fun y hy => by simp [c, hbip.not_mem_left (hSB hy), hy]
  have hacyc : D.IsAcyclicColoring c := Digraph.isAcyclicColoring_iff.mpr fun j =>
    hbip.isAcyclic_induce_of_subsingleton_left hor fun u ⟨hcu, huA⟩ v ⟨hcv, hvA⟩ =>
      congrArg Subtype.val (eA.symm.injective
        ((by simpa [c, huA] using hcu : eA.symm ⟨u, huA⟩ = j).trans
          (by simpa [c, hvA] using hcv : eA.symm ⟨v, hvA⟩ = j).symm))
  have hbc : IsBColoring D c := isBColoring_iff.mpr fun i =>
    ⟨⟨(eA i).1, hcA i, isBPlusVertex_iff.mpr fun j hj => by
        obtain ⟨⟨y, hyS, hadj, hfy⟩, _⟩ := hwit i j (by rw [hcA i] at hj; exact hj.symm)
        exact ⟨y, hadj, by rw [hcS y hyS, hfy]⟩⟩,
     ⟨(eA i).1, hcA i, isBMinusVertex_iff.mpr fun j hj => by
        obtain ⟨_, ⟨y, hyS, hadj, hfy⟩⟩ := hwit i j (by rw [hcA i] at hj; exact hj.symm)
        exact ⟨y, hadj, by rw [hcS y hyS, hfy]⟩⟩⟩
  exact le_dibChromaticNumber_of_acyclicBColorable
    (acyclicBColorable_iff.mpr ⟨c, isAcyclicBColoring_iff.mpr ⟨hacyc, hbc⟩⟩)

/-- Greedy quadratic minimum-semidegree lower bound for simple bipartite digraphs:
if `D = (A, B)` is a finite oriented bipartite digraph with `2 * |A| * (|A| - 1) ≤ δ_A`, then
`|A| ≤ dibChromaticNumber D`. -/
theorem ncard_left_le_dibChromaticNumber_of_two_mul_le_minPartDegree [Fintype V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    (hdeg : 2 * A.ncard * (A.ncard - 1) ≤ minPartDegree D A) :
    A.ncard ≤ dibChromaticNumber D := by
  classical
  set n := A.ncard
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0]; exact Nat.zero_le _
  · let eA : Fin n ≃ A := Fintype.equivOfCardEq (by simp [fintype_card_set_eq_ncard A, n])
    let x : Fin n → V := fun i => (eA i).1
    have hxA : ∀ i : Fin n, x i ∈ A := fun i => (eA i).2
    have hstep : ∀ r ≤ n, ∃ (S : Finset V) (f : V → Fin n),
        (S : Set V) ⊆ B ∧ S.card ≤ 2 * r * (r - 1) ∧
        (∀ i j : Fin n, i.1 < r → j.1 < r → i ≠ j →
          (∃ y ∈ S, D.Adj (x i) y ∧ f y = j) ∧ (∃ y ∈ S, D.Adj y (x i) ∧ f y = j)) := by
      intro r hr
      induction r with
      | zero => exact ⟨∅, fun _ => ⟨0, hn_pos⟩, by simp, by simp, fun i _ hi => by omega⟩
      | succ r ih =>
        obtain ⟨S₀, f₀, hS₀B, hS₀card, hwit₀⟩ := ih (Nat.le_of_succ_le hr)
        let rFin : Fin n := ⟨r, hr⟩
        have h2r : 2 * r * (r - 1) + 4 * r ≤ 2 * (r + 1) * r := by
          rcases r with _ | r'
          · simp
          · change 2 * (r' + 1) * r' + 4 * (r' + 1) ≤ 2 * (r' + 2) * (r' + 1); nlinarith
        have h2n : 2 * (r + 1) * r ≤ 2 * n * (n - 1) := by
          have : r ≤ n - 1 := by omega
          nlinarith
        have hgrow : ∀ k ≤ r, ∃ (S : Finset V) (f : V → Fin n),
            (S : Set V) ⊆ B ∧ S.card ≤ S₀.card + 4 * k ∧
            (∀ y ∈ S₀, y ∈ S ∧ f y = f₀ y) ∧
            (∀ i : Fin n, i.1 < k →
              (∃ y ∈ S, D.Adj (x rFin) y ∧ f y = i) ∧ (∃ y ∈ S, D.Adj y (x rFin) ∧ f y = i) ∧
              (∃ y ∈ S, D.Adj (x i) y ∧ f y = rFin) ∧ (∃ y ∈ S, D.Adj y (x i) ∧ f y = rFin)) := by
          intro k hk
          induction k with
          | zero => exact ⟨S₀, f₀, hS₀B, by simp, fun y hy => ⟨hy, rfl⟩, fun i hi => by omega⟩
          | succ k ihk =>
            obtain ⟨S₁, f₁, hS₁B, hS₁card, hpres₁, hnew₁⟩ := ihk (Nat.le_of_succ_le hk)
            let kFin : Fin n := ⟨k, by omega⟩
            obtain ⟨S₂, f₂, hS₂B, hS₂c, hpres12, hout1, hin1⟩ :=
              extend_two_neighbors hbip (hxA rFin) kFin S₁ hS₁B f₁ (by omega)
            obtain ⟨S₃, f₃, hS₃B, hS₃c, hpres23, hout2, hin2⟩ :=
              extend_two_neighbors hbip (hxA kFin) rFin S₂ hS₂B f₂ (by omega)
            have hpres13 : ∀ z ∈ S₁, z ∈ S₃ ∧ f₃ z = f₁ z := fun z hz => by
              obtain ⟨hz2, hf2⟩ := hpres12 z hz; obtain ⟨hz3, hf3⟩ := hpres23 z hz2
              exact ⟨hz3, hf3.trans hf2⟩
            refine ⟨S₃, f₃, hS₃B, by omega, fun z hz => by
              obtain ⟨hz1, hf1⟩ := hpres₁ z hz; obtain ⟨hz3, hf3⟩ := hpres13 z hz1
              exact ⟨hz3, hf3.trans hf1⟩, fun i hi => ?_⟩
            by_cases hik : i.1 < k
            · obtain ⟨⟨w₁, hw₁, ha₁, hc₁⟩, ⟨w₂, hw₂, ha₂, hc₂⟩,
                ⟨w₃, hw₃, ha₃, hc₃⟩, ⟨w₄, hw₄, ha₄, hc₄⟩⟩ := hnew₁ i hik
              exact ⟨⟨w₁, (hpres13 w₁ hw₁).1, ha₁, (hpres13 w₁ hw₁).2.trans hc₁⟩,
                ⟨w₂, (hpres13 w₂ hw₂).1, ha₂, (hpres13 w₂ hw₂).2.trans hc₂⟩,
                ⟨w₃, (hpres13 w₃ hw₃).1, ha₃, (hpres13 w₃ hw₃).2.trans hc₃⟩,
                ⟨w₄, (hpres13 w₄ hw₄).1, ha₄, (hpres13 w₄ hw₄).2.trans hc₄⟩⟩
            · have hieq : i = kFin := Fin.ext (show i.1 = k by omega)
              subst hieq
              obtain ⟨w₁, hw₁, ha₁, hc₁⟩ := hout1; obtain ⟨w₂, hw₂, ha₂, hc₂⟩ := hin1
              exact ⟨⟨w₁, (hpres23 w₁ hw₁).1, ha₁, (hpres23 w₁ hw₁).2.trans hc₁⟩,
                ⟨w₂, (hpres23 w₂ hw₂).1, ha₂, (hpres23 w₂ hw₂).2.trans hc₂⟩, hout2, hin2⟩
        obtain ⟨S, f, hSB, hScard, hpres, hnew⟩ := hgrow r (le_refl r)
        refine ⟨S, f, hSB, by simp only [Nat.add_sub_cancel]; omega, fun i j hi hj hij => ?_⟩
        by_cases hir : i.1 < r
        · by_cases hjr : j.1 < r
          · obtain ⟨⟨w₁, hw₁, ha₁, hc₁⟩, ⟨w₂, hw₂, ha₂, hc₂⟩⟩ := hwit₀ i j hir hjr hij
            exact ⟨⟨w₁, (hpres w₁ hw₁).1, ha₁, (hpres w₁ hw₁).2.trans hc₁⟩,
              ⟨w₂, (hpres w₂ hw₂).1, ha₂, (hpres w₂ hw₂).2.trans hc₂⟩⟩
          · have hjeq : j = rFin := Fin.ext (show j.1 = r by omega)
            subst hjeq; exact ⟨(hnew i hir).2.2.1, (hnew i hir).2.2.2⟩
        · have hieq : i = rFin := Fin.ext (show i.1 = r by omega)
          subst hieq
          have hjr : j.1 < r := by have : j.1 ≠ r := fun h => hij (Fin.ext h.symm); omega
          exact ⟨(hnew j hjr).1, (hnew j hjr).2.1⟩
    obtain ⟨S, f, hSB, _, hwit⟩ := hstep n (le_refl n)
    exact le_dibChromaticNumber_of_partial_coloring hbip hor hn_pos eA S hSB f
      (fun i j hij => hwit i j i.2 j.2 hij)

/-- Greedy quadratic minimum-semidegree lower bound for orientations of complete bipartite graphs:
if `D` is an orientation of `K_{A, B}` with `|A| ^ 2 ≤ δ_A`, then `|A| ≤ dibChromaticNumber D`. -/
theorem ncard_left_le_dibChromaticNumber_of_orientation_sq_le_minPartDegree [Fintype V]
    {D : Digraph V} {A B : Set V} (horK : IsOrientationOfCompleteBipartite D A B)
    (hdeg : A.ncard ^ 2 ≤ minPartDegree D A) :
    A.ncard ≤ dibChromaticNumber D := by
  classical
  have hbip := horK.isBipartiteWith
  set n := A.ncard
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0]; exact Nat.zero_le _
  · let eA : Fin n ≃ A := Fintype.equivOfCardEq (by simp [fintype_card_set_eq_ncard A, n])
    let x : Fin n → V := fun i => (eA i).1
    have hxA : ∀ i : Fin n, x i ∈ A := fun i => (eA i).2
    have hstep : ∀ r ≤ n, ∃ (S : Finset V) (f : V → Fin n),
        (S : Set V) ⊆ B ∧ S.card ≤ r ^ 2 ∧
        (∀ i : Fin n, i.1 < r → ∃ y ∈ S, f y = i) ∧
        (∀ i j : Fin n, i.1 < r → j.1 < r → i ≠ j →
          (∃ y ∈ S, D.Adj (x i) y ∧ f y = j) ∧ (∃ y ∈ S, D.Adj y (x i) ∧ f y = j)) := by
      intro r hr
      induction r with
      | zero =>
        exact ⟨∅, fun _ => ⟨0, hn_pos⟩, by simp, by simp,
          fun i hi => by omega, fun i _ hi => by omega⟩
      | succ r ih =>
        obtain ⟨S₀, f₀, hS₀B, hS₀c, hcol₀, hwit₀⟩ := ih (Nat.le_of_succ_le hr)
        let rFin : Fin n := ⟨r, hr⟩
        have hr1_sq : (r + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hr 2
        let idx : Fin r → Fin n := fun i => ⟨i.1, by omega⟩
        choose v₀ hv₀ using fun i : Fin r => hcol₀ (idx i) i.2
        obtain ⟨SA, fA, hSAB, hSAc, hpresA, hnewA⟩ := extend_many_of_orientation horK S₀ hS₀B f₀ r
          (fun _ => x rFin) (fun _ => hxA rFin) idx v₀ hv₀ (by nlinarith)
        obtain ⟨y₀, hy₀B, hy₀SA, _⟩ := exists_fresh_outNeighbor hbip (hxA rFin) SA
          (by have := minPartDegree_le_outDegree (D := D) (hxA rFin); nlinarith)
        let SB := insert y₀ SA
        let fB := Function.update fA y₀ rFin
        have hSBB : (SB : Set V) ⊆ B := fun z hz => by
          simp only [SB, Finset.mem_coe, Finset.mem_insert] at hz
          rcases hz with rfl | hz <;> [exact hy₀B; exact hSAB hz]
        have hSBc : SB.card ≤ r ^ 2 + r + 1 := by rw [Finset.card_insert_of_notMem hy₀SA]; omega
        have hpresAB : ∀ z ∈ SA, z ∈ SB ∧ fB z = fA z := fun z hz =>
          ⟨Finset.mem_insert_of_mem hz,
            Function.update_of_ne (show z ≠ y₀ from fun h => hy₀SA (h ▸ hz)) rFin fA⟩
        obtain ⟨SC, fC, hSCB, hSCc, hpresBC, hnewC⟩ := extend_many_of_orientation horK SB hSBB fB r
          (fun i => x (idx i)) (fun i => hxA (idx i)) (fun _ => rFin) (fun _ => y₀)
          (fun _ => ⟨Finset.mem_insert_self y₀ SA, Function.update_self y₀ rFin fA⟩) (by nlinarith)
        have hpresAC : ∀ z ∈ SA, z ∈ SC ∧ fC z = fA z := fun z hz => by
          obtain ⟨hzB, hfB⟩ := hpresAB z hz; obtain ⟨hzC, hfC⟩ := hpresBC z hzB
          exact ⟨hzC, hfC.trans hfB⟩
        have hpres0C : ∀ z ∈ S₀, z ∈ SC ∧ fC z = f₀ z := fun z hz => by
          obtain ⟨hzA, hfA⟩ := hpresA z hz; obtain ⟨hzC, hfC⟩ := hpresAC z hzA
          exact ⟨hzC, hfC.trans hfA⟩
        refine ⟨SC, fC, hSCB, by nlinarith, fun i hi => ?_, fun i j hi hj hij => ?_⟩
        · by_cases hir : i.1 < r
          · obtain ⟨z, hz0, hfz⟩ := hcol₀ i hir
            exact ⟨z, (hpres0C z hz0).1, (hpres0C z hz0).2.trans hfz⟩
          · have hieq : i = rFin := Fin.ext (show i.1 = r by omega)
            subst hieq
            obtain ⟨hy₀C, hfy₀C⟩ := hpresBC y₀ (Finset.mem_insert_self y₀ SA)
            exact ⟨y₀, hy₀C, hfy₀C.trans (Function.update_self y₀ rFin fA)⟩
        · by_cases hir : i.1 < r
          · by_cases hjr : j.1 < r
            · obtain ⟨⟨w₁, hw₁, ha₁, hc₁⟩, ⟨w₂, hw₂, ha₂, hc₂⟩⟩ := hwit₀ i j hir hjr hij
              exact ⟨⟨w₁, (hpres0C w₁ hw₁).1, ha₁, (hpres0C w₁ hw₁).2.trans hc₁⟩,
                ⟨w₂, (hpres0C w₂ hw₂).1, ha₂, (hpres0C w₂ hw₂).2.trans hc₂⟩⟩
            · have hjeq : j = rFin := Fin.ext (show j.1 = r by omega)
              subst hjeq
              simpa [idx] using hnewC ⟨i.1, hir⟩
          · have hieq : i = rFin := Fin.ext (show i.1 = r by omega)
            subst hieq
            have hjr : j.1 < r := by have : j.1 ≠ r := fun h => hij (Fin.ext h.symm); omega
            obtain ⟨⟨w₁, hw₁, ha₁, hc₁⟩, ⟨w₂, hw₂, ha₂, hc₂⟩⟩ := hnewA ⟨j.1, hjr⟩
            have hc₁' : fA w₁ = j := by simpa [idx] using hc₁
            have hc₂' : fA w₂ = j := by simpa [idx] using hc₂
            exact ⟨⟨w₁, (hpresAC w₁ hw₁).1, ha₁, (hpresAC w₁ hw₁).2.trans hc₁'⟩,
              ⟨w₂, (hpresAC w₂ hw₂).1, ha₂, (hpresAC w₂ hw₂).2.trans hc₂'⟩⟩
    obtain ⟨S, f, hSB, _, _, hwit⟩ := hstep n (le_refl n)
    exact le_dibChromaticNumber_of_partial_coloring hbip horK.isOriented hn_pos eA S hSB f
      (fun i j hij => hwit i j i.2 j.2 hij)

/-! ### Two-Step Common-Neighbor Lower Bound -/

private theorem isAcyclic_induce_of_pair_right_no_twoStep {D : Digraph V} {A B S : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {y₁ y₂ : V}
    (hsubB : S ∩ B ⊆ {y₁, y₂}) (hno : ∀ a ∈ S, ¬ (D.Adj y₁ a ∧ D.Adj a y₂)) :
    (D.induce S).IsAcyclic := by
  have hstep2 : ∀ b : S, b.1 ∈ B → TransGen (D.induce S).Adj b b →
      ∃ a b' : S, D.Adj b.1 a.1 ∧ D.Adj a.1 b'.1 ∧ b'.1 ∈ B ∧ b'.1 ≠ b.1 ∧
        TransGen (D.induce S).Adj b' b' := by
    intro b hbB hcyc
    obtain ⟨a, hba, hab⟩ := TransGen.head'_iff.mp hcyc
    have hba' : D.Adj b.1 a.1 := Digraph.induce_adj.mp hba
    have haA : a.1 ∈ A := hbip.mem_left_of_adj_right hbB hba'
    rcases ReflTransGen.cases_head hab with rfl | ⟨b', hab', hb'b⟩
    · exact False.elim (hbip.not_mem_left hbB haA)
    · have hab'' : D.Adj a.1 b'.1 := Digraph.induce_adj.mp hab'
      have hb'B : b'.1 ∈ B := hbip.mem_right_of_adj_left haA hab''
      have hne : b'.1 ≠ b.1 := fun heq => hor.not_adj_symm hba' (heq ▸ hab'')
      rcases ReflTransGen.cases_head hb'b with rfl | ⟨z, hb'z, hzb⟩
      · exact False.elim (hne rfl)
      · exact ⟨a, b', hba', hab'', hb'B, hne,
          TransGen.tail (TransGen.tail (TransGen.head' hb'z hzb) hba) hab'⟩
  rw [Digraph.isAcyclic_iff]
  intro x hcyc
  have hexB : ∃ b : S, b.1 ∈ B ∧ TransGen (D.induce S).Adj b b := by
    rcases hbip.mem_or_mem x.1 with hxA | hxB
    · obtain ⟨b, hxb, hbx⟩ := TransGen.head'_iff.mp hcyc
      have hbB : b.1 ∈ B := hbip.mem_right_of_adj_left hxA (Digraph.induce_adj.mp hxb)
      rcases ReflTransGen.cases_head hbx with rfl | ⟨z, hbz, hzx⟩
      · exact False.elim (hbip.not_mem_left hbB hxA)
      · exact ⟨b, hbB, TransGen.tail (TransGen.head' hbz hzx) hxb⟩
    · exact ⟨x, hxB, hcyc⟩
  obtain ⟨b, hbB, hcycb⟩ := hexB
  obtain ⟨a₁, b', hba₁, ha₁b', hb'B, hne1, hcycb'⟩ := hstep2 b hbB hcycb
  rcases hsubB ⟨b.2, hbB⟩ with hb1 | hb2
  · have hb'2 : b'.1 = y₂ := (hsubB ⟨b'.2, hb'B⟩).resolve_left (by simpa [hb1] using hne1)
    exact hno a₁.1 a₁.2 ⟨hb1 ▸ hba₁, hb'2 ▸ ha₁b'⟩
  · have hb'1 : b'.1 = y₁ := (hsubB ⟨b'.2, hb'B⟩).resolve_right (hb2 ▸ hne1)
    obtain ⟨a₂, b'', hb'a₂, ha₂b'', hb''B, hne2, _⟩ := hstep2 b' hb'B hcycb'
    have hb''2 : b''.1 = y₂ := (hsubB ⟨b''.2, hb''B⟩).resolve_left (hb'1 ▸ hne2)
    exact hno a₂.1 a₂.2 ⟨hb'1 ▸ hb'a₂, hb''2 ▸ ha₂b''⟩

private theorem induce_outDegree_ge_sub_one [Fintype V] {D : Digraph V} {A B C : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) (hCA : C ⊆ A) {y₁ y₂ : V}
    [Fintype ↑(C ∪ (B \ {y₁, y₂}))] (hy₂ : y₂ ∈ B) {x : ↑(C ∪ (B \ {y₁, y₂}))} (hxA : x.1 ∈ A)
    (hy₁x : D.Adj y₁ x.1) (hxy₂ : D.Adj x.1 y₂) :
    minPartDegree D A - 1 ≤ (D.induce (C ∪ (B \ {y₁, y₂}))).outDegree x := by
  have hnot_xy₁ : ¬ D.Adj x.1 y₁ := hor.not_adj_symm hy₁x
  have himg : Subtype.val '' (D.induce (C ∪ (B \ {y₁, y₂}))).outNeighborSet x =
      D.outNeighborSet x.1 \ {y₂} := by
    ext u
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Subtype.exists]
    refine ⟨fun ⟨w, hwW, hadj, hw⟩ => ?_, fun ⟨hadj, hne⟩ => ?_⟩
    · subst hw; refine ⟨Digraph.induce_adj.mp hadj, fun h => ?_⟩; subst h
      rcases hwW with hC | hB'
      · exact hbip.not_mem_left hy₂ (hCA hC)
      · exact hB'.2 (Or.inr rfl)
    · have hne1 : u ≠ y₁ := fun h => hnot_xy₁ (h ▸ hadj)
      exact ⟨u, Or.inr ⟨hbip.mem_right_of_adj_left hxA hadj, by simp [hne1, hne]⟩,
        Digraph.induce_adj.mpr hadj, rfl⟩
  rw [Digraph.outDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_sdiff_singleton_of_mem (show y₂ ∈ D.outNeighborSet x.1 from hxy₂),
    ← Digraph.outDegree_eq_ncard]
  exact Nat.sub_le_sub_right (minPartDegree_le_outDegree (D := D) hxA) 1

/-- Two-step common-neighbor lower bound: for a finite simple bipartite digraph `D = (A, B)` with
distinct `y₁, y₂ ∈ B`, writing `c = twoStepBetweenCount D y₁ y₂`, if
`2 * c ^ 2 < ((|B| - 2) / ((|B| - 2) - (δ_A - 1))) ^ ((|B| - 2) / c)`, then
`c + 1 ≤ dibChromaticNumber D`. -/
theorem twoStepBetweenCount_add_one_le_dibChromaticNumber [Fintype V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hor : D.IsOriented)
    {y₁ y₂ : V} (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (hyne : y₁ ≠ y₂)
    (hbound : 2 * (twoStepBetweenCount D y₁ y₂ : ℝ) ^ 2 <
      (((B.ncard : ℝ) - 2) / (((B.ncard : ℝ) - 2) - ((minPartDegree D A : ℝ) - 1))) ^
        ((B.ncard - 2) / twoStepBetweenCount D y₁ y₂)) :
    twoStepBetweenCount D y₁ y₂ + 1 ≤ dibChromaticNumber D := by
  classical
  set c := twoStepBetweenCount D y₁ y₂
  set m := B.ncard
  set δ := minPartDegree D A
  have hpair : ({y₁, y₂} : Set V) ⊆ B := by rintro v (rfl | rfl) <;> assumption
  have hm2 : 2 ≤ m := by
    have hle := Set.ncard_le_ncard hpair (Set.toFinite B)
    rwa [Set.ncard_pair hyne] at hle
  rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
  · have : Nonempty V := ⟨y₁⟩
    simpa [c, hc0] using one_le_dibChromaticNumber hbip.isLoopless
  · have h2c2 : (2 : ℝ) ≤ 2 * (c : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
      nlinarith
    have hdiv_pos : 0 < (m - 2) / c := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hbound; linarith
    have hcm2 : c ≤ m - 2 := (Nat.div_pos_iff.mp hdiv_pos).2
    have hδ_ge1 : 1 ≤ δ := by
      by_contra h0
      have hδ0 : δ = 0 := by omega
      have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
        have : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (show 2 < m by omega)
        linarith
      have hbase_le1 : ((m : ℝ) - 2) / (((m : ℝ) - 2) - ((δ : ℝ) - 1)) ≤ 1 := by
        rw [hδ0, Nat.cast_zero, div_le_one (by linarith)]; linarith
      have hbase_nn : (0 : ℝ) ≤ ((m : ℝ) - 2) / (((m : ℝ) - 2) - ((δ : ℝ) - 1)) := by
        rw [hδ0, Nat.cast_zero]; exact div_nonneg (le_of_lt hm2_pos) (by linarith)
      linarith [pow_le_one₀ (n := (m - 2) / c) hbase_nn hbase_le1]
    let C : Set V := D.outNeighborSet y₁ ∩ D.inNeighborSet y₂
    let B' : Set V := B \ {y₁, y₂}
    let W : Set V := C ∪ B'
    have hCA : C ⊆ A := fun _ hx => hbip.mem_left_of_adj_right hy₁ hx.1
    have hCcard : C.ncard = c := (twoStepBetweenCount_def D y₁ y₂).symm
    have hCne : C.Nonempty := (Set.ncard_pos (Set.toFinite C)).mp (by omega)
    have hB'card : B'.ncard = m - 2 := by rw [Set.ncard_sdiff hpair, Set.ncard_pair hyne]
    let D' : Digraph W := D.induce W
    let C' : Set W := Subtype.val ⁻¹' C
    let B'' : Set W := Subtype.val ⁻¹' B'
    have hbip' : IsBipartiteWith D' C' B'' :=
      { disjoint := Set.disjoint_left.mpr fun _ hwC hwB => hbip.not_mem_right (hCA hwC) hwB.1
        union_eq := by ext w; exact ⟨fun _ => trivial, fun _ => w.2⟩
        adj_mem := fun u v huv => by
          rcases hbip.adj_mem (Digraph.induce_adj.mp huv) with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact Or.inl ⟨u.2.resolve_right fun h => hbip.not_mem_right huA h.1,
              v.2.resolve_left fun h => hbip.not_mem_left hvB (hCA h)⟩
          · exact Or.inr ⟨u.2.resolve_left fun h => hbip.not_mem_left huB (hCA h),
              v.2.resolve_right fun h => hbip.not_mem_right hvA h.1⟩ }
    have hor' : D'.IsOriented := Digraph.isOriented_iff.mpr fun _ _ huv hvu =>
      hor.not_adj_symm (Digraph.induce_adj.mp huv) (Digraph.induce_adj.mp hvu)
    have hC'card : C'.ncard = c := by
      have himg : Subtype.val '' C' = C := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, C', Subtype.exists]
        exact ⟨fun ⟨a, _, hx, h⟩ => h ▸ hx, fun hx => ⟨x, Or.inl hx, hx, rfl⟩⟩
      rw [← Set.ncard_image_of_injective C' Subtype.val_injective, himg, hCcard]
    have hB''card : B''.ncard = m - 2 := by
      have himg : Subtype.val '' B'' = B' := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, B'', Subtype.exists]
        exact ⟨fun ⟨a, _, hx, h⟩ => h ▸ hx, fun hx => ⟨x, Or.inr hx, hx, rfl⟩⟩
      rw [← Set.ncard_image_of_injective B'' Subtype.val_injective, himg, hB'card]
    have hC'ne : C'.Nonempty := by obtain ⟨x, hx⟩ := hCne; exact ⟨⟨x, Or.inl hx⟩, hx⟩
    have hδ'_ge : δ - 1 ≤ minPartDegree D' C' := by
      rw [le_minPartDegree_iff hC'ne]
      intro x hxC'
      refine ⟨induce_outDegree_ge_sub_one hbip hor hCA hy₂ (hCA hxC') hxC'.1 hxC'.2, ?_⟩
      have hpair_comm : ({y₂, y₁} : Set V) = {y₁, y₂} := Set.pair_comm y₂ y₁
      have hrevδ : minPartDegree D.reverse A = δ := by
        simp only [δ, minPartDegree_def, Digraph.outDegree_reverse, Digraph.inDegree_reverse,
          min_comm]
      have hhor_rev : D.reverse.IsOriented :=
        Digraph.isOriented_iff.mpr fun _ _ huv hvu => hor.not_adj_symm hvu huv
      have hxW' : x.1 ∈ C ∪ (B \ {y₂, y₁}) := by rw [hpair_comm]; exact x.2
      have hsub := induce_outDegree_ge_sub_one (D := D.reverse) hbip.reverse hhor_rev hCA hy₁
        (x := ⟨x.1, hxW'⟩) (hCA hxC') hxC'.2 hxC'.1
      rw [hrevδ] at hsub
      have hdeg_eq : (D.reverse.induce (C ∪ (B \ {y₂, y₁}))).outDegree ⟨x.1, hxW'⟩ =
          D'.inDegree x := by
        rw [Digraph.outDegree_eq_ncard, Digraph.inDegree_eq_ncard,
          ← Set.ncard_image_of_injective _ Subtype.val_injective,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        congr 1; ext u
        simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.mem_inNeighborSet_iff,
          D', W, B', Digraph.induce_adj, Digraph.reverse_adj, Subtype.exists, hpair_comm]
      omega
    have h2δ' : 2 * minPartDegree D' C' ≤ m - 2 := by
      simpa [hB''card] using two_mul_minPartDegree_le_ncard_right hbip' hor' hC'ne
    have hbound' : 2 * (C'.ncard : ℝ) ^ 2 <
        ((B''.ncard : ℝ) / ((B''.ncard : ℝ) - (minPartDegree D' C' : ℝ))) ^
          (B''.ncard / C'.ncard) := by
      rw [hC'card, hB''card]
      have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by simp [Nat.cast_sub hm2]
      have hδ1_cast : ((δ - 1 : ℕ) : ℝ) = (δ : ℝ) - 1 := by simp [Nat.cast_sub hδ_ge1]
      have hden_pos' : (0 : ℝ) < (m : ℝ) - 2 - (minPartDegree D' C' : ℝ) := by
        have : (minPartDegree D' C' : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hden_le : (m : ℝ) - 2 - (minPartDegree D' C' : ℝ) ≤
          ((m : ℝ) - 2) - ((δ : ℝ) - 1) := by
        have : ((δ - 1 : ℕ) : ℝ) ≤ (minPartDegree D' C' : ℝ) := Nat.cast_le.mpr hδ'_ge
        linarith
      have hnum_nn : (0 : ℝ) ≤ (m : ℝ) - 2 := by rw [← hm2_cast]; exact Nat.cast_nonneg _
      have hfrac_le :
          ((m : ℝ) - 2) / (((m : ℝ) - 2) - ((δ : ℝ) - 1)) ≤
            ((m - 2 : ℕ) : ℝ) / (((m - 2 : ℕ) : ℝ) - (minPartDegree D' C' : ℝ)) := by
        rw [hm2_cast]; exact div_le_div_of_nonneg_left hnum_nn hden_pos' hden_le
      exact lt_of_lt_of_le hbound
        (pow_le_pow_left₀ (div_nonneg hnum_nn (lt_of_lt_of_le hden_pos' hden_le).le) hfrac_le _)
    obtain ⟨Γ', hΓ'col, hΓ'b, hΓ'surj⟩ :=
      exists_equitable_bColoring hbip' hor' hC'ne (by omega) hbound'
    let Γ : V → Fin (c + 1) := fun v =>
      if hv : v ∈ W then ((Γ' ⟨v, hv⟩).cast hC'card).castSucc else Fin.last c
    have hΓ_cast : ∀ (v : V) (hv : v ∈ W), Γ v = ((Γ' ⟨v, hv⟩).cast hC'card).castSucc :=
      fun v hv => by simp [Γ, hv]
    have hΓ_y₁ : Γ y₁ = Fin.last c := by
      have hnot : y₁ ∉ W := by
        rintro (hC | hB')
        · exact hbip.not_mem_left hy₁ (hCA hC)
        · exact hB'.2 (Or.inl rfl)
      simp [Γ, hnot]
    have hΓ_y₂ : Γ y₂ = Fin.last c := by
      have hnot : y₂ ∉ W := by
        rintro (hC | hB')
        · exact hbip.not_mem_left hy₂ (hCA hC)
        · exact hB'.2 (Or.inr rfl)
      simp [Γ, hnot]
    have hacyc : D.IsAcyclicColoring Γ := Digraph.isAcyclicColoring_iff.mpr fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · refine isAcyclic_induce_of_pair_right_no_twoStep hbip hor (y₁ := y₁) (y₂ := y₂) ?_ ?_
        · rintro v ⟨hvcol, hvB⟩; by_contra hnot
          have h1 : Γ v = Fin.last c := hvcol
          rw [hΓ_cast v (Or.inr ⟨hvB, hnot⟩)] at h1; exact Fin.castSucc_ne_last _ h1
        · intro a ha ⟨hy₁a, hay₂⟩
          have h1 : Γ a = Fin.last c := ha
          rw [hΓ_cast a (Or.inl ⟨hy₁a, hay₂⟩)] at h1; exact Fin.castSucc_ne_last _ h1
      · let j' : Fin C'.ncard := j.cast hC'card.symm
        have hsub : Γ ⁻¹' {j.castSucc} ⊆ W := fun v hv => by
          by_contra hvW; have h1 : Γ v = j.castSucc := hv
          simp only [Γ, dite_eq_right hvW] at h1; exact Fin.castSucc_ne_last j h1.symm
        have hΓ'acyc := (Digraph.isAcyclicColoring_iff.mp (isAcyclicBColoring_iff.mp hΓ'col).1) j'
        rw [Digraph.isAcyclic_iff] at hΓ'acyc ⊢
        intro u hcyc
        have hlift : ∀ p q : ↑(Γ ⁻¹' {j.castSucc}),
            TransGen (D.induce (Γ ⁻¹' {j.castSucc})).Adj p q →
            TransGen (D'.induce (Γ' ⁻¹' {j'})).Adj
              ⟨⟨p.1, hsub p.2⟩, by
                have hp : Γ p.1 = j.castSucc := p.2; rw [hΓ_cast p.1 (hsub p.2)] at hp
                exact Fin.ext (by simpa [j'] using congrArg Fin.val (Fin.castSucc_inj.mp hp))⟩
              ⟨⟨q.1, hsub q.2⟩, by
                have hq : Γ q.1 = j.castSucc := q.2; rw [hΓ_cast q.1 (hsub q.2)] at hq
                exact Fin.ext (by simpa [j'] using congrArg Fin.val (Fin.castSucc_inj.mp hq))⟩ := by
          intro p q hpq
          induction hpq with
          | @single z hadj =>
            have hD : D.Adj p.1 z.1 := Digraph.induce_adj.mp hadj
            exact TransGen.single (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr hD))
          | @tail w z _ hadj ih =>
            have hD : D.Adj w.1 z.1 := Digraph.induce_adj.mp hadj
            exact TransGen.tail ih (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr hD))
        exact hΓ'acyc _ (hlift u u hcyc)
    have hbc : IsBColoring D Γ := isBColoring_iff.mpr fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · refine ⟨⟨y₁, hΓ_y₁, isBPlusVertex_iff.mpr fun k hk =>
            Fin.lastCases (fun h => False.elim (h hΓ_y₁.symm)) (fun j _ => by
              obtain ⟨x, hxC', hΓ'x⟩ := hΓ'surj (j.cast hC'card.symm)
              exact ⟨x.1, hxC'.1, by rw [hΓ_cast x.1 x.2]; ext; simpa using congrArg Fin.val hΓ'x⟩)
              k hk⟩,
          ⟨y₂, hΓ_y₂, isBMinusVertex_iff.mpr fun k hk =>
            Fin.lastCases (fun h => False.elim (h hΓ_y₂.symm)) (fun j _ => by
              obtain ⟨x, hxC', hΓ'x⟩ := hΓ'surj (j.cast hC'card.symm)
              exact ⟨x.1, hxC'.2, by rw [hΓ_cast x.1 x.2]; ext; simpa using congrArg Fin.val hΓ'x⟩)
              k hk⟩⟩
      · obtain ⟨x, hxC', hΓ'x⟩ := hΓ'surj (j.cast hC'card.symm)
        have hΓx : Γ x.1 = j.castSucc := by
          rw [hΓ_cast x.1 x.2]; ext; simpa using congrArg Fin.val hΓ'x
        have hx' := isBVertex_iff.mp (hΓ'b x hxC')
        refine ⟨⟨x.1, hΓx, isBPlusVertex_iff.mpr fun k hk =>
            Fin.lastCases (fun _ => ⟨y₂, hxC'.2, hΓ_y₂⟩) (fun l hl => by
              have hlne : l.cast hC'card.symm ≠ Γ' x := fun heq => hl (by
                rw [hΓx]; ext; simpa [hΓ'x] using congrArg Fin.val heq)
              obtain ⟨w, hxw, hΓ'w⟩ := isBPlusVertex_iff.mp hx'.1 (l.cast hC'card.symm) hlne
              exact ⟨w.1, Digraph.induce_adj.mp hxw,
                by rw [hΓ_cast w.1 w.2]; ext; simpa using congrArg Fin.val hΓ'w⟩) k hk⟩,
          ⟨x.1, hΓx, isBMinusVertex_iff.mpr fun k hk =>
            Fin.lastCases (fun _ => ⟨y₁, hxC'.1, hΓ_y₁⟩) (fun l hl => by
              have hlne : l.cast hC'card.symm ≠ Γ' x := fun heq => hl (by
                rw [hΓx]; ext; simpa [hΓ'x] using congrArg Fin.val heq)
              obtain ⟨w, hwx, hΓ'w⟩ := isBMinusVertex_iff.mp hx'.2 (l.cast hC'card.symm) hlne
              exact ⟨w.1, Digraph.induce_adj.mp hwx,
                by rw [hΓ_cast w.1 w.2]; ext; simpa using congrArg Fin.val hΓ'w⟩) k hk⟩⟩
    exact le_dibChromaticNumber_of_acyclicBColorable
      (acyclicBColorable_iff.mpr ⟨Γ, isAcyclicBColoring_iff.mpr ⟨hacyc, hbc⟩⟩)

/-! ### Directed Biclique Coloring and Zarankiewicz Lower Bound -/

/-- If a finite oriented bipartite digraph `D = (A, B)` contains a directed biclique from an
`r`-subset `A' ⊆ A` to an `r`-subset `B' ⊆ B`, then `r ≤ dibChromaticNumber D`. -/
theorem le_dibChromaticNumber_of_directed_biclique [Finite V] {D : Digraph V} {A B A' B' : Set V}
    (hbip : IsBipartiteWith D A B) (hor : D.IsOriented) {r : ℕ}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hcA' : A'.ncard = r) (hcB' : B'.ncard = r)
    (hdir : ∀ a ∈ A', ∀ b ∈ B', D.Adj a b) :
    r ≤ dibChromaticNumber D := by
  classical
  have := Fintype.ofFinite V
  rcases r with _ | _ | r'
  · exact Nat.zero_le _
  · obtain ⟨a, _⟩ := (Set.ncard_pos (Set.toFinite A')).mp (by omega : 0 < A'.ncard)
    have : Nonempty V := ⟨a⟩
    exact one_le_dibChromaticNumber hbip.isLoopless
  · set r := r' + 2
    let eA' : A' ≃ Fin r := Fintype.equivOfCardEq (by simp [fintype_card_set_eq_ncard A', hcA'])
    let eB' : B' ≃ Fin r := Fintype.equivOfCardEq (by simp [fintype_card_set_eq_ncard B', hcB'])
    let c : V → Fin r := fun v =>
      if hvA' : v ∈ A' then eA' ⟨v, hvA'⟩
      else if hvB' : v ∈ B' then eB' ⟨v, hvB'⟩
      else if v ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have hcA'_eq : ∀ a (ha : a ∈ A'), c a = eA' ⟨a, ha⟩ := fun a ha => by simp [c, ha]
    have hcB'_eq : ∀ b (hb : b ∈ B'), c b = eB' ⟨b, hb⟩ := fun b hb => by
      simp [c, show b ∉ A' from fun h => hbip.not_mem_left (hB' hb) (hA' h), hb]
    have hacyc : D.IsAcyclicColoring c := Digraph.isAcyclicColoring_iff.mpr fun i => by
      by_cases hi0 : i.1 = 0
      · refine hbip.isAcyclic_induce_of_subsingleton_right hor fun u ⟨hcu, huB⟩ v ⟨hcv, hvB⟩ => ?_
        have hmemB' : ∀ w, w ∈ B → c w = i → w ∈ B' := fun w hwB hcw => by
          by_contra hnot
          have hwA : w ∉ A := hbip.not_mem_left hwB
          have hwA' : w ∉ A' := fun h => hwA (hA' h)
          simp only [c, dite_eq_right hwA', dite_eq_right hnot, ite_eq_right hwA] at hcw
          have hval : (1 : ℕ) = i.1 := congrArg Fin.val hcw; omega
        exact congrArg Subtype.val (eB'.injective
          (((hcB'_eq u (hmemB' u huB hcu)).symm.trans hcu).trans
            ((hcB'_eq v (hmemB' v hvB hcv)).symm.trans hcv).symm))
      · refine hbip.isAcyclic_induce_of_subsingleton_left hor fun u ⟨hcu, huA⟩ v ⟨hcv, hvA⟩ => ?_
        have hmemA' : ∀ w, w ∈ A → c w = i → w ∈ A' := fun w hwA hcw => by
          by_contra hnot
          have hwB' : w ∉ B' := fun h => hbip.not_mem_right hwA (hB' h)
          simp only [c, dite_eq_right hnot, dite_eq_right hwB', ite_eq_left hwA] at hcw
          have hval : (0 : ℕ) = i.1 := congrArg Fin.val hcw; omega
        exact congrArg Subtype.val (eA'.injective
          (((hcA'_eq u (hmemA' u huA hcu)).symm.trans hcu).trans
            ((hcA'_eq v (hmemA' v hvA hcv)).symm.trans hcv).symm))
    have hbc : IsBColoring D c := isBColoring_iff.mpr fun i =>
      ⟨⟨(eA'.symm i).1, by rw [hcA'_eq _ (eA'.symm i).2]; exact eA'.apply_symm_apply i,
          isBPlusVertex_iff.mpr fun j _ => ⟨(eB'.symm j).1,
            hdir _ (eA'.symm i).2 _ (eB'.symm j).2,
            by rw [hcB'_eq _ (eB'.symm j).2]; exact eB'.apply_symm_apply j⟩⟩,
       ⟨(eB'.symm i).1, by rw [hcB'_eq _ (eB'.symm i).2]; exact eB'.apply_symm_apply i,
          isBMinusVertex_iff.mpr fun j _ => ⟨(eA'.symm j).1,
            hdir _ (eA'.symm j).2 _ (eB'.symm i).2,
            by rw [hcA'_eq _ (eA'.symm j).2]; exact eA'.apply_symm_apply j⟩⟩⟩
    exact le_dibChromaticNumber_of_acyclicBColorable
      (acyclicBColorable_iff.mpr ⟨c, isAcyclicBColoring_iff.mpr ⟨hacyc, hbc⟩⟩)

private theorem choose_tangent_int (d q k : ℕ) :
    (q.choose (k + 1) : ℤ) + ((d : ℤ) - (q : ℤ)) * (q.choose k : ℤ) ≤ (d.choose (k + 1) : ℤ) := by
  by_cases hqd : q ≤ d
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hqd; clear hqd
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : ((q + (t + 1)).choose (k + 1) : ℤ) =
          ((q + t).choose (k + 1) : ℤ) + ((q + t).choose k : ℤ) := by
        rw [← Nat.add_assoc]; exact_mod_cast (Nat.choose_succ_succ (q + t) k).trans (add_comm _ _)
      have hmono : (q.choose k : ℤ) ≤ ((q + t).choose k : ℤ) :=
        Nat.cast_le.mpr (Nat.choose_le_choose k (Nat.le_add_right q t))
      push_cast at ih ⊢; linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hqd); clear hqd
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : ((d + (t + 1)).choose (k + 1) : ℤ) =
          ((d + t).choose (k + 1) : ℤ) + ((d + t).choose k : ℤ) := by
        rw [← Nat.add_assoc]; exact_mod_cast (Nat.choose_succ_succ (d + t) k).trans (add_comm _ _)
      have hmono : ((d + t).choose k : ℤ) ≤ ((d + (t + 1)).choose k : ℤ) :=
        Nat.cast_le.mpr (Nat.choose_le_choose k (by omega))
      have ht_nn : (0 : ℤ) ≤ (t : ℤ) := Nat.cast_nonneg t
      push_cast at ih ⊢; nlinarith

private theorem choose_mul_sub_pow_le {m q r : ℕ} (hrq : r ≤ q) (hqm : q ≤ m) :
    m.choose r * (q - r + 1) ^ r ≤ q.choose r * (m - r + 1) ^ r := by
  have hprod : (∏ i ∈ Finset.range r, (m - i)) * (q - r + 1) ^ r ≤
      (∏ i ∈ Finset.range r, (q - i)) * (m - r + 1) ^ r := by
    rw [show (q - r + 1) ^ r = ∏ _i ∈ Finset.range r, (q - r + 1) by
          rw [Finset.prod_const, Finset.card_range],
        show (m - r + 1) ^ r = ∏ _i ∈ Finset.range r, (m - r + 1) by
          rw [Finset.prod_const, Finset.card_range],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    zify [show i ≤ m by omega, show i ≤ q by omega, hrq, le_trans hrq hqm]; nlinarith
  have hm_df : ∏ i ∈ Finset.range r, (m - i) = m.choose r * r.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hq_df : ∏ i ∈ Finset.range r, (q - i) = q.choose r * r.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [hm_df, hq_df] at hprod
  exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.factorial_pos r)

private theorem exists_directed_biclique_of_sum_outDegree [Fintype V] {D : Digraph V}
    {A B : Set V} [DecidablePred (· ∈ A)]
    (horK : IsOrientationOfCompleteBipartite D A B) (hAB : A.ncard ≤ B.ncard)
    {r : ℕ} (hr : 2 ≤ r)
    (hsum : ∑ x ∈ A.toFinset, D.inDegree x ≤ ∑ x ∈ A.toFinset, D.outDegree x)
    (hn : (r : ℝ) * (2 : ℝ) ^ r * (1 + 1 / (2 : ℝ) ^ r) ^ r + 2 * (r : ℝ) - 1 ≤ (A.ncard : ℝ)) :
    ∃ A' B' : Set V, A' ⊆ A ∧ B' ⊆ B ∧ A'.ncard = r ∧ B'.ncard = r ∧
      ∀ a ∈ A', ∀ b ∈ B', D.Adj a b := by
  classical
  set n := A.ncard
  set m := B.ncard
  set q := m / 2
  by_contra hno
  push Not at hno
  have hdouble :
      ∑ x ∈ A.toFinset, (D.outDegree x).choose r =
        ∑ S ∈ B.toFinset.powersetCard r,
          (A.toFinset.filter fun x => ∀ b ∈ S, D.Adj x b).card := by
    rw [show ∑ S ∈ B.toFinset.powersetCard r,
            (A.toFinset.filter fun x => ∀ b ∈ S, D.Adj x b).card =
          ∑ x ∈ A.toFinset,
            ((B.toFinset.powersetCard r).filter fun S => ∀ b ∈ S, D.Adj x b).card by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxA : x ∈ A := Set.mem_toFinset.mp hx
    have hpow_eq : (B.toFinset.powersetCard r).filter (fun S => ∀ b ∈ S, D.Adj x b) =
        (D.outNeighborSet x).toFinset.powersetCard r := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨fun ⟨⟨_, hc⟩, hadj⟩ => ⟨fun b hb => by simpa using hadj b hb, hc⟩,
        fun ⟨hsub, hc⟩ => ⟨⟨fun b hb => Set.mem_toFinset.mpr
          (horK.isBipartiteWith.mem_right_of_adj_left hxA (by simpa using hsub hb)), hc⟩,
          fun b hb => by simpa using hsub hb⟩⟩
    rw [hpow_eq, Finset.card_powersetCard, Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
  have hrhs_le :
      ∑ S ∈ B.toFinset.powersetCard r,
        (A.toFinset.filter fun x => ∀ b ∈ S, D.Adj x b).card ≤ (r - 1) * m.choose r := by
    calc
      ∑ S ∈ B.toFinset.powersetCard r, (A.toFinset.filter fun x => ∀ b ∈ S, D.Adj x b).card
          ≤ ∑ _S ∈ B.toFinset.powersetCard r, (r - 1) := Finset.sum_le_sum fun S hS => by
            by_contra hgt
            obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
              (show r ≤ (A.toFinset.filter fun x => ∀ b ∈ S, D.Adj x b).card by omega)
            obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
            obtain ⟨a, haT, b, hbS, hnotadj⟩ := hno (T : Set V) (S : Set V)
              (fun a ha => Set.mem_toFinset.mp (Finset.mem_filter.mp (hTsub ha)).1)
              (fun b hb => Set.mem_toFinset.mp (hSB hb))
              (by rw [Set.ncard_coe_finset, hTcard]) (by rw [Set.ncard_coe_finset, hScard])
            exact hnotadj ((Finset.mem_filter.mp (hTsub haT)).2 b hbS)
      _ = (r - 1) * m.choose r := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
            ← Set.ncard_eq_toFinset_card' B, mul_comm]
  have hsum_out : n * q ≤ ∑ x ∈ A.toFinset, D.outDegree x := by
    have htot : ∑ x ∈ A.toFinset, (D.outDegree x + D.inDegree x) = n * m := by
      rw [Finset.sum_congr rfl fun x hx =>
            outDegree_add_inDegree_eq_ncard_right horK (Set.mem_toFinset.mp hx),
          Finset.sum_const, ← Set.ncard_eq_toFinset_card' A, smul_eq_mul]
    rw [Finset.sum_add_distrib] at htot
    have h2q : 2 * q ≤ m := Nat.mul_div_le m 2
    nlinarith
  have hjensen : n * q.choose r ≤ ∑ x ∈ A.toFinset, (D.outDegree x).choose r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hAcard : A.toFinset.card = n := (Set.ncard_eq_toFinset_card' A).symm
    have hZ : (n : ℤ) * (q.choose (k + 1) : ℤ) ≤
        ∑ x ∈ A.toFinset, ((D.outDegree x).choose (k + 1) : ℤ) := by
      have hsum_tan :
          ∑ x ∈ A.toFinset,
            ((q.choose (k + 1) : ℤ) + ((D.outDegree x : ℤ) - (q : ℤ)) * (q.choose k : ℤ)) ≤
          ∑ x ∈ A.toFinset, ((D.outDegree x).choose (k + 1) : ℤ) :=
        Finset.sum_le_sum fun x _ => choose_tangent_int (D.outDegree x) q k
      have hlhs :
          ∑ x ∈ A.toFinset,
            ((q.choose (k + 1) : ℤ) + ((D.outDegree x : ℤ) - (q : ℤ)) * (q.choose k : ℤ)) =
          (n : ℤ) * (q.choose (k + 1) : ℤ) +
            ((∑ x ∈ A.toFinset, (D.outDegree x : ℤ)) - (n : ℤ) * (q : ℤ)) * (q.choose k : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hAcard, ← Finset.sum_mul,
          Finset.sum_sub_distrib, Finset.sum_const, hAcard]; simp
      have hdiff_nn : (0 : ℤ) ≤ (∑ x ∈ A.toFinset, (D.outDegree x : ℤ)) - (n : ℤ) * (q : ℤ) := by
        have h1 : ((n * q : ℕ) : ℤ) ≤ ((∑ x ∈ A.toFinset, D.outDegree x : ℕ) : ℤ) :=
          Nat.cast_le.mpr hsum_out
        push_cast at h1; linarith
      have hch_nn : (0 : ℤ) ≤ (q.choose k : ℤ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast hZ
  have hmain : n * q.choose r ≤ (r - 1) * m.choose r := by
    rw [hdouble] at hjensen; exact le_trans hjensen hrhs_le
  set L : ℝ := (r : ℝ) * (2 : ℝ) ^ r * (1 + 1 / (2 : ℝ) ^ r) ^ r
  have hpow_gt1 : (1 : ℝ) < (1 + 1 / (2 : ℝ) ^ r) ^ r :=
    one_lt_pow₀ (by have : (0 : ℝ) < 1 / (2 : ℝ) ^ r := (by positivity); linarith) (by omega)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hr_posR : (0 : ℝ) < (r : ℝ) := by positivity
  have hL_gt : (r : ℝ) * (2 : ℝ) ^ r < L := by dsimp only [L]; nlinarith [mul_pos hr_posR h2r_pos]
  have hm_ge_n : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hAB
  have hm_sub : L ≤ (m : ℝ) - 2 * (r : ℝ) + 1 := by linarith
  have hm_ge_2r : 2 * r ≤ m := by
    have hL_pos : (0 : ℝ) < L := lt_trans (mul_pos hr_posR h2r_pos) hL_gt
    have : (2 * r : ℕ) - 1 < m := (Nat.cast_lt (α := ℝ)).mp (by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    omega
  have hrq : r ≤ q := by omega
  have hqm : q ≤ m := Nat.div_le_self m 2
  have hqch_pos : (0 : ℝ) < (q.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrq)
  have hqr1_pos : (0 : ℝ) < ((q - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_le : (m.choose r : ℝ) / (q.choose r : ℝ) ≤
      (((m - r + 1 : ℕ) : ℝ) / ((q - r + 1 : ℕ) : ℝ)) ^ r := by
    have hnat : (m.choose r : ℝ) * ((q - r + 1 : ℕ) : ℝ) ^ r ≤
        (q.choose r : ℝ) * ((m - r + 1 : ℕ) : ℝ) ^ r := by
      exact_mod_cast choose_mul_sub_pow_le hrq hqm
    rw [div_pow, div_le_div_iff₀ hqch_pos (pow_pos hqr1_pos r)]; linarith
  have hbase_lt :
      ((m - r + 1 : ℕ) : ℝ) / ((q - r + 1 : ℕ) : ℝ) < 2 * (1 + 1 / (2 : ℝ) ^ r) := by
    have h2q : (m : ℝ) - 1 ≤ 2 * (q : ℝ) := by
      have hcast : ((m - 1 : ℕ) : ℝ) ≤ ((2 * q : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega)] at hcast; push_cast at hcast; exact hcast
    have hcast_m : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have hcast_q : ((q - r + 1 : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hrq, Nat.cast_one]
    rw [hcast_m, hcast_q, div_lt_iff₀ (by rw [← hcast_q]; exact hqr1_pos)]
    have hstep1 : (r : ℝ) < ((m : ℝ) - 2 * (r : ℝ) + 1) * (1 / (2 : ℝ) ^ r) := by
      rw [mul_one_div, lt_div_iff₀ h2r_pos]; linarith
    have hfac_pos : (0 : ℝ) < 1 + 1 / (2 : ℝ) ^ r := by positivity
    nlinarith
  have hratio_lt : (m.choose r : ℝ) / (q.choose r : ℝ) <
      (2 : ℝ) ^ r * (1 + 1 / (2 : ℝ) ^ r) ^ r := by
    have hpow := pow_lt_pow_left₀ hbase_lt (by positivity) (by omega : r ≠ 0)
    rw [mul_pow] at hpow; exact lt_of_le_of_lt hratio_le hpow
  have hmainR : (n : ℝ) * (q.choose r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (m.choose r : ℝ) := by
    exact_mod_cast hmain
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlower : (n : ℝ) / ((r - 1 : ℕ) : ℝ) ≤ (m.choose r : ℝ) / (q.choose r : ℝ) := by
    rw [div_le_div_iff₀ hr1_pos hqch_pos]; linarith
  have hgt : (2 : ℝ) ^ r * (1 + 1 / (2 : ℝ) ^ r) ^ r < (n : ℝ) / ((r - 1 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hr1_pos, show ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 by
      simp [Nat.cast_sub (show 1 ≤ r by omega)]]
    have h21_pos : (0 : ℝ) < (2 : ℝ) ^ r * (1 + 1 / (2 : ℝ) ^ r) ^ r := by positivity
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [L] at hn; nlinarith
  linarith

/-- Zarankiewicz-type growth lower bound for orientations of complete bipartite graphs:
if `D = (A, B)` is an orientation of `K_{n, m}` with `n = |A| ≤ |B| = m` and
`r * 2 ^ r * (1 + 1 / 2 ^ r) ^ r + 2 * r - 1 ≤ n`, then `r ≤ dibChromaticNumber D`. -/
theorem le_dibChromaticNumber_of_orientation_zarankiewicz [Finite V] {D : Digraph V}
    {A B : Set V} (horK : IsOrientationOfCompleteBipartite D A B) (hAB : A.ncard ≤ B.ncard)
    (r : ℕ)
    (hn : (r : ℝ) * (2 : ℝ) ^ r * (1 + 1 / (2 : ℝ) ^ r) ^ r + 2 * (r : ℝ) - 1 ≤ (A.ncard : ℝ)) :
    r ≤ dibChromaticNumber D := by
  classical
  have := Fintype.ofFinite V
  rcases r with _ | _ | r'
  · exact Nat.zero_le _
  · have hA_pos : 0 < A.ncard := by norm_num at hn; omega
    obtain ⟨a, _⟩ := (Set.ncard_pos (Set.toFinite A)).mp hA_pos
    have : Nonempty V := ⟨a⟩
    exact one_le_dibChromaticNumber horK.isBipartiteWith.isLoopless
  · set r := r' + 2
    rcases le_total (∑ x ∈ A.toFinset, D.inDegree x) (∑ x ∈ A.toFinset, D.outDegree x) with
        hle | hge
    · obtain ⟨A', B', hA', hB', hcA', hcB', hdir⟩ :=
        exists_directed_biclique_of_sum_outDegree horK hAB (by omega) hle hn
      exact le_dibChromaticNumber_of_directed_biclique horK.isBipartiteWith horK.isOriented
        hA' hB' hcA' hcB' hdir
    · rw [← dibChromaticNumber_reverse]
      have hge' : ∑ x ∈ A.toFinset, D.reverse.inDegree x ≤
          ∑ x ∈ A.toFinset, D.reverse.outDegree x := by
        simpa [Digraph.outDegree_reverse, Digraph.inDegree_reverse] using hge
      obtain ⟨A', B', hA', hB', hcA', hcB', hdir⟩ :=
        exists_directed_biclique_of_sum_outDegree horK.reverse hAB (by omega) hge' hn
      exact le_dibChromaticNumber_of_directed_biclique horK.reverse.isBipartiteWith
        horK.reverse.isOriented hA' hB' hcA' hcB' hdir

/-! ### Concrete Joint-Satisfiability Witnesses -/

/-- Parity orientation of the complete bipartite graph `K_{n, m}` on `Fin n ⊕ Fin m`:
`(inl i, inr j)` is oriented from left to right iff `(i + j) % 2 = 0`, and from right to left
iff `(i + j) % 2 = 1`. -/
def parityBipTournament (n m : ℕ) : Digraph (Fin n ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => (i.1 + j.1) % 2 = 0
    | Sum.inr j, Sum.inl i => (i.1 + j.1) % 2 = 1
    | _, _ => False

/-- Adjacency characterization of `parityBipTournament` from left to right. -/
@[simp]
theorem parityBipTournament_adj_inl_inr (n m : ℕ) (i : Fin n) (j : Fin m) :
    (parityBipTournament n m).Adj (Sum.inl i) (Sum.inr j) ↔ (i.1 + j.1) % 2 = 0 := by rfl

/-- Adjacency characterization of `parityBipTournament` from right to left. -/
@[simp]
theorem parityBipTournament_adj_inr_inl (n m : ℕ) (j : Fin m) (i : Fin n) :
    (parityBipTournament n m).Adj (Sum.inr j) (Sum.inl i) ↔ (i.1 + j.1) % 2 = 1 := by rfl

/-- No arcs within the left part of `parityBipTournament`. -/
@[simp]
theorem parityBipTournament_not_adj_inl_inl (n m : ℕ) (i i' : Fin n) :
    ¬ (parityBipTournament n m).Adj (Sum.inl i) (Sum.inl i') := id

/-- No arcs within the right part of `parityBipTournament`. -/
@[simp]
theorem parityBipTournament_not_adj_inr_inr (n m : ℕ) (j j' : Fin m) :
    ¬ (parityBipTournament n m).Adj (Sum.inr j) (Sum.inr j') := id

private theorem isOrientationOfCompleteBipartite_parityBipTournament (n m : ℕ) :
    IsOrientationOfCompleteBipartite (parityBipTournament n m)
      (Set.range Sum.inl) (Set.range Sum.inr) where
  isOriented := Digraph.isOriented_iff.mpr fun u v huv hvu => by
    cases u <;> cases v <;> simp at huv hvu <;> omega
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ => Sum.inl_ne_inr (h1.trans h2.symm)
  union_eq := by ext v; cases v <;> simp
  adj_or_adj_iff u v := by
    cases u <;> cases v <;> simp <;> omega

private theorem card_filter_mod2_eq (k a r : ℕ) (hr : r < 2) :
    ((Finset.univ : Finset (Fin (2 * k))).filter fun j => (a + j.1) % 2 = r).card = k := by
  let d : ℕ := if a % 2 = r then 0 else 1
  have hd : d < 2 := by dsimp [d]; split_ifs <;> omega
  have hmod : ∀ t : ℕ, (a + (2 * t + d)) % 2 = r := fun t => by dsimp [d]; split_ifs <;> omega
  let g : Fin k → Fin (2 * k) := fun t => ⟨2 * t.1 + d, by omega⟩
  have hginj : Function.Injective g := fun t₁ t₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have heq : ((Finset.univ : Finset (Fin (2 * k))).filter fun j => (a + j.1) % 2 = r) =
      (Finset.univ : Finset (Fin k)).image g := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    refine ⟨fun hj => ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by dsimp [d] at hj ⊢; split_ifs <;> omega)⟩,
      fun ⟨t, ht⟩ => by have := congrArg Fin.val ht; dsimp at this; rw [← this]; exact hmod t.1⟩
  rw [heq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

private theorem parityBipTournament_minPartDegree (n k : ℕ) (hn : 0 < n) :
    minPartDegree (parityBipTournament n (2 * k)) (Set.range Sum.inl) = k := by
  classical
  have hout : ∀ i : Fin n, (parityBipTournament n (2 * k)).outDegree (Sum.inl i) = k := fun i => by
    rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
    have heq : ((parityBipTournament n (2 * k)).outNeighborSet (Sum.inl i)).toFinset =
        ((Finset.univ : Finset (Fin (2 * k))).filter fun j => (i.1 + j.1) % 2 = 0).image
          Sum.inr := by
      ext v; cases v <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [heq, Finset.card_image_of_injective _ Sum.inr_injective]
    exact card_filter_mod2_eq k i.1 0 (by omega)
  have hin : ∀ i : Fin n, (parityBipTournament n (2 * k)).inDegree (Sum.inl i) = k := fun i => by
    rw [Digraph.inDegree_eq_ncard, Set.ncard_eq_toFinset_card']
    have heq : ((parityBipTournament n (2 * k)).inNeighborSet (Sum.inl i)).toFinset =
        ((Finset.univ : Finset (Fin (2 * k))).filter fun j => (i.1 + j.1) % 2 = 1).image
          Sum.inr := by
      ext v; cases v <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [heq, Finset.card_image_of_injective _ Sum.inr_injective]
    exact card_filter_mod2_eq k i.1 1 (by omega)
  have hset : {d : ℕ | ∃ x ∈ Set.range (Sum.inl : Fin n → Fin n ⊕ Fin (2 * k)),
      d = min ((parityBipTournament n (2 * k)).outDegree x)
        ((parityBipTournament n (2 * k)).inDegree x)} = {k} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨i, hi⟩, hd⟩ => by subst hi; rw [hd, hout i, hin i, min_self],
      fun hd => ⟨Sum.inl ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩, by rw [hd, hout, hin, min_self]⟩⟩
  rw [minPartDegree_def, hset, csInf_singleton]

private theorem parityBipTournament_twoStepBetweenCount (s k : ℕ) (hk : 0 < k) :
    twoStepBetweenCount (parityBipTournament (2 * s) (2 * k))
      (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩) = s := by
  classical
  rw [twoStepBetweenCount_def, Set.ncard_eq_toFinset_card']
  have heq :
      ((parityBipTournament (2 * s) (2 * k)).outNeighborSet (Sum.inr ⟨0, by omega⟩) ∩
        (parityBipTournament (2 * s) (2 * k)).inNeighborSet (Sum.inr ⟨1, by omega⟩)).toFinset =
      ((Finset.univ : Finset (Fin (2 * s))).filter fun i => (0 + i.1) % 2 = 1).image Sum.inl := by
    ext v; cases v with
    | inl i => simp [Digraph.mem_outNeighborSet_iff, Digraph.mem_inNeighborSet_iff]; omega
    | inr _ => simp [Digraph.mem_outNeighborSet_iff]
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
  exact card_filter_mod2_eq s 0 1 (by omega)

private theorem ncard_range_fin_sum (n m : ℕ) :
    (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin m)).ncard = n ∧
      (Set.range (Sum.inr : Fin m → Fin n ⊕ Fin m)).ncard = m :=
  ⟨by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin],
   by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin]⟩

/-- Joint-satisfiability witness for the equitable-partition lower bound, the logarithmic
semidegree bound, and both greedy quadratic semidegree bounds on `parityBipTournament 2 8`. -/
theorem nonvacuity_equitable_log_and_quadratic_bounds :
    let D := parityBipTournament 2 8
    let A : Set (Fin 2 ⊕ Fin 8) := Set.range Sum.inl
    let B : Set (Fin 2 ⊕ Fin 8) := Set.range Sum.inr
    let p : ℝ := 4 / 3
    IsOrientationOfCompleteBipartite D A B ∧ A.Nonempty ∧ A.ncard ≤ B.ncard ∧
    2 * (A.ncard : ℝ) ^ 2 <
      ((B.ncard : ℝ) / ((B.ncard : ℝ) - (minPartDegree D A : ℝ))) ^ (B.ncard / A.ncard) ∧
    ((B.ncard / A.ncard : ℕ) : ℝ) = p * (1 + 2 * Real.logb 2 (A.ncard : ℝ)) ∧
    (B.ncard : ℝ) * (1 - 1 / (2 : ℝ) ^ (1 / p)) < (minPartDegree D A : ℝ) ∧
    2 * A.ncard * (A.ncard - 1) ≤ minPartDegree D A ∧
    A.ncard ^ 2 ≤ minPartDegree D A := by
  dsimp only
  obtain ⟨hAcard, hBcard⟩ := ncard_range_fin_sum 2 8
  have hδ := parityBipTournament_minPartDegree 2 4 (by omega)
  refine ⟨isOrientationOfCompleteBipartite_parityBipTournament 2 8,
    ⟨Sum.inl 0, ⟨0, rfl⟩⟩, by omega, by rw [hAcard, hBcard, hδ]; norm_num, ?_, ?_,
    by simp [hAcard, hδ], by simp [hAcard, hδ]⟩
  · rw [hAcard, hBcard]; norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  · rw [hBcard, hδ]
    have hlt : (2 : ℝ) ^ (3 / 4 : ℝ) < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (3 / 4 : ℝ) < 1)
    have hinv : (1 : ℝ) / 2 < 1 / (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]; linarith
    rw [show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num]; linarith

/-- Joint-satisfiability witness for the two-step common-neighbor lower bound on
`parityBipTournament 4 10` with `twoStepBetweenCount = 2`. -/
theorem nonvacuity_twoStepBetweenCount_bound :
    let D := parityBipTournament 4 10
    let A : Set (Fin 4 ⊕ Fin 10) := Set.range Sum.inl
    let B : Set (Fin 4 ⊕ Fin 10) := Set.range Sum.inr
    let y₁ : Fin 4 ⊕ Fin 10 := Sum.inr 0
    let y₂ : Fin 4 ⊕ Fin 10 := Sum.inr 1
    IsBipartiteWith D A B ∧ D.IsOriented ∧ A.ncard ≤ B.ncard ∧
    y₁ ∈ B ∧ y₂ ∈ B ∧ y₁ ≠ y₂ ∧ twoStepBetweenCount D y₁ y₂ = 2 ∧
    2 * (twoStepBetweenCount D y₁ y₂ : ℝ) ^ 2 <
      (((B.ncard : ℝ) - 2) / (((B.ncard : ℝ) - 2) - ((minPartDegree D A : ℝ) - 1))) ^
        ((B.ncard - 2) / twoStepBetweenCount D y₁ y₂) := by
  dsimp only
  have horK := isOrientationOfCompleteBipartite_parityBipTournament 4 10
  obtain ⟨hAcard, hBcard⟩ := ncard_range_fin_sum 4 10
  have hδ : minPartDegree (parityBipTournament 4 10) (Set.range Sum.inl) = 5 :=
    parityBipTournament_minPartDegree 4 5 (by omega)
  have hc : twoStepBetweenCount (parityBipTournament 4 10) (Sum.inr 0) (Sum.inr 1) = 2 :=
    parityBipTournament_twoStepBetweenCount 2 5 (by omega)
  exact ⟨horK.isBipartiteWith, horK.isOriented, by omega, ⟨0, rfl⟩, ⟨1, rfl⟩,
    by decide, hc, by rw [hBcard, hδ, hc]; norm_num⟩

/-- Joint-satisfiability witness for the Zarankiewicz growth lower bound on
`parityBipTournament 16 16` with `r = 2`. -/
theorem nonvacuity_orientation_zarankiewicz_bound :
    let D := parityBipTournament 16 16
    let A : Set (Fin 16 ⊕ Fin 16) := Set.range Sum.inl
    let B : Set (Fin 16 ⊕ Fin 16) := Set.range Sum.inr
    IsOrientationOfCompleteBipartite D A B ∧ A.ncard ≤ B.ncard ∧
    (2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) * (1 + 1 / (2 : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) +
      2 * (2 : ℝ) - 1 ≤ (A.ncard : ℝ) := by
  dsimp only
  obtain ⟨hAcard, hBcard⟩ := ncard_range_fin_sum 16 16
  exact ⟨isOrientationOfCompleteBipartite_parityBipTournament 16 16, by omega,
    by rw [hAcard]; norm_num⟩

end Papers.arxiv_2511_08807
