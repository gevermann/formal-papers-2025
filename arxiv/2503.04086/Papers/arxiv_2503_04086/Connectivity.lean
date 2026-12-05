module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, "On
   gcd-graphs over finite rings", arXiv:2503.04086, https://arxiv.org/abs/2503.04086. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04086.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Order.Lattice.Nat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
# Section 3: Connectivity and Diameter of Gcd-Graphs

This module formalizes Section 3 of Tung T. Nguyen and
Nguyễn Duy Tân, "On gcd-graphs over finite rings" (`arXiv:2503.04086`), under standard Lean
axioms:

1. **Unitary Cayley graph reduction (Proposition 3.1 and Remark 3.2)**:
   `connected_gcdGraphOfIdeals_iff_of_connected_unitaryCayleyGraph`,
   `diam_gcdGraphOfIdeals_le_card_mul_diam_unitaryCayleyGraph`,
   `diam_unitaryCayleyGraph_le_three`, and `diam_gcdGraphOfIdeals_le_three_mul_card`.
2. **Quotient functoriality of gcd-graphs (Lemma 3.3)**:
   `quotientIdealSet`, `isPrincipal_map_of_surjective`, `image_gcdGeneratingSet_subset_insert_zero`,
   `adj_quotient_of_adj`, `gcdGraphOfIdeals_hom_of_surjective`,
   `counterexample_quotient_image_not_subset`, and `connected_gcdGraphOfIdeals_quotient`.
3. **Local unit-sum decompositions (Lemma 3.4 and Corollary 3.5)**:
   `exists_add_units_of_residueField_ne_zero_ne_one`,
   `exists_add_units_of_not_card_residueField_eq_two`, `F2MaximalSpectrum`, `f2FactorCount`,
   `f2QuotientHom`, `f2FinQuotientHom`, and `exists_add_units_of_mem_ker_f2QuotientHom`.
4. **Main connectivity and diameter theorem (Theorem 3.6, Remarks 3.7–3.8, Corollary 3.9)**:
   `minSpanningIdealCard`, `connected_gcdGraphOfIdeals_iff`,
   `minSpanningIdealCard_le_diam_gcdGraphOfIdeals`, `diam_gcdGraphOfIdeals_le`,
   `connectedComponentEquiv_f2Quotient`, `sharpness_witness_F3x2_prod_F2`,
   `connected_gcdGraphOfIdeals_of_f2FactorCount_le_one`, and
   `diam_gcdGraphOfIdeals_le_two_mul_add_one_of_f2FactorCount_le_one`.
## Main declarations

- `biSup_eq_top_of_connected_gcdGraphOfIdeals`,
  `connected_gcdGraphOfIdeals_iff_of_connected_unitaryCayleyGraph`,
  `diam_gcdGraphOfIdeals_le_card_mul_diam_unitaryCayleyGraph`,
  `diam_unitaryCayleyGraph_le_three`, `diam_gcdGraphOfIdeals_le_three_mul_card`:
  connectivity and diameter bounds when `unitaryCayleyGraph R` is connected.
- `quotientIdealSet`, `mem_quotientIdealSet`, `isPrincipal_map_of_surjective`,
  `image_gcdGeneratingSet_subset_insert_zero`, `adj_quotient_of_adj`,
  `image_gcdGeneratingSet_subset_of_map_ne_bot`, `gcdGraphOfIdeals_hom_of_surjective`,
  `counterexample_quotient_image_not_subset`, `connected_gcdGraphOfIdeals_quotient`:
  quotient ideal maps, weak and strict graph morphisms, boundary witness, and connectedness.
- `exists_add_units_of_residueField_ne_zero_ne_one`,
  `exists_add_units_of_not_card_residueField_eq_two`, `F2MaximalSpectrum`, `f2FactorCount`,
  `f2QuotientHom`, `f2FinQuotientHom`, `exists_add_units_of_mem_ker_f2QuotientHom`,
  `exists_add_units_of_mem_ker_f2FinQuotientHom`: local residue-field decomposition and sums of
  two units in `J(R₁) × R₂`.
- `minSpanningIdealCard`, `connected_gcdGraphOfIdeals_iff`,
  `minSpanningIdealCard_le_diam_gcdGraphOfIdeals`, `diam_gcdGraphOfIdeals_le`,
  `connectedComponentEquiv_f2Quotient`, `sharpness_witness_F3x2_prod_F2`,
  `connected_gcdGraphOfIdeals_of_f2FactorCount_le_one`,
  `diam_gcdGraphOfIdeals_le_two_mul_add_one_of_f2FactorCount_le_one`: main connectivity and
  diameter bounds, component bijection, sharpness witness, and `r ≤ 1` specialization.

## Source correspondence

- `\label{prop:case_G_R_connected}` (Proposition 3.1): `biSup_eq_top_of_connected_gcdGraphOfIdeals`,
  `connected_gcdGraphOfIdeals_iff_of_connected_unitaryCayleyGraph`.
- Remark 3.2 (`generalized_gcd_graphs_new.tex`, lines 380–382):
  `diam_gcdGraphOfIdeals_le_card_mul_diam_unitaryCayleyGraph`,
  `diam_unitaryCayleyGraph_le_three`, `diam_gcdGraphOfIdeals_le_three_mul_card`.
- `\label{lem:quotient_property}` (Lemma 3.3): `quotientIdealSet`,
  `isPrincipal_map_of_surjective`, `image_gcdGeneratingSet_subset_insert_zero`,
  `adj_quotient_of_adj`, `image_gcdGeneratingSet_subset_of_map_ne_bot`,
  `gcdGraphOfIdeals_hom_of_surjective`, `counterexample_quotient_image_not_subset`,
  `connected_gcdGraphOfIdeals_quotient`.
- `\label{lem:sum_two_units}` (Lemma 3.4) and `\label{cor:sum_two_units}` (Corollary 3.5):
  `exists_add_units_of_residueField_ne_zero_ne_one`,
  `exists_add_units_of_not_card_residueField_eq_two`, `f2QuotientHom`, `f2FinQuotientHom`,
  `exists_add_units_of_mem_ker_f2QuotientHom`, `exists_add_units_of_mem_ker_f2FinQuotientHom`.
- `\label{thm:connectitivy_main}` (Theorem 3.6): `minSpanningIdealCard`,
  `connected_gcdGraphOfIdeals_iff`, `minSpanningIdealCard_le_diam_gcdGraphOfIdeals`,
  `diam_gcdGraphOfIdeals_le`.
- Remarks 3.7–3.8 and `\label{fig:opitmal}`: `connectedComponentEquiv_f2Quotient`,
  `sharpness_witness_F3x2_prod_F2`.
- Corollary 3.9 (`generalized_gcd_graphs_new.tex`, lines 456–460):
  `connected_gcdGraphOfIdeals_of_f2FactorCount_le_one`,
  `diam_gcdGraphOfIdeals_le_two_mul_add_one_of_f2FactorCount_le_one`.

## Formalization Notes

See `README.md#formalization-notes` (Lemma 3.3(2) boundary case when `Φ(I) = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2503_04086

/-! ### 1. Additive Cayley Graph Walk Helpers -/

section CayleyWalkHelpers

private lemma cayleyGraph_reachable_add_of_mem {R : Type*} [AddCommGroup R] {S : Set R}
    (hsymm : ∀ s ∈ S, -s ∈ S) (v : R) {s : R} (hs : s ∈ S) :
    (cayleyGraph S).Reachable v (v + s) := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · refine SimpleGraph.Adj.reachable ?_
    rw [cayleyGraph_adj_of_symm hsymm]
    exact ⟨fun h ↦ hs0 (add_eq_left.mp h.symm), by simpa using hsymm s hs⟩

private lemma cayleyGraph_edist_add_le_one_of_mem {R : Type*} [AddCommGroup R] {S : Set R}
    (hsymm : ∀ s ∈ S, -s ∈ S) (v : R) {s : R} (hs : s ∈ S) :
    (cayleyGraph S).edist v (v + s) ≤ 1 := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · have hadj : (cayleyGraph S).Adj v (v + s) := by
      rw [cayleyGraph_adj_of_symm hsymm]
      exact ⟨fun h ↦ hs0 (add_eq_left.mp h.symm), by simpa using hsymm s hs⟩
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le

private lemma cayleyGraph_reachable_add_list_sum {R : Type*} [AddCommGroup R] {S : Set R}
    (hsymm : ∀ s ∈ S, -s ∈ S) (v : R) :
    ∀ {l : List R}, (∀ s ∈ l, s ∈ S) → (cayleyGraph S).Reachable v (v + l.sum)
  | [], _ => by simp
  | s :: l, hl => by
    rw [List.sum_cons, ← add_assoc]
    exact (cayleyGraph_reachable_add_of_mem hsymm v (hl s List.mem_cons_self)).trans
      (cayleyGraph_reachable_add_list_sum hsymm (v + s) fun t ht ↦ hl t (List.mem_cons_of_mem s ht))

private lemma cayleyGraph_edist_add_list_sum_le {R : Type*} [AddCommGroup R] {S : Set R}
    (hsymm : ∀ s ∈ S, -s ∈ S) (v : R) :
    ∀ {l : List R}, (∀ s ∈ l, s ∈ S) → (cayleyGraph S).edist v (v + l.sum) ≤ l.length
  | [], _ => by simp
  | s :: l, hl => by
    rw [List.sum_cons, List.length_cons, Nat.cast_succ, add_comm (l.length : ℕ∞) 1]
    calc
      (cayleyGraph S).edist v (v + (s + l.sum))
          ≤ (cayleyGraph S).edist v (v + s) + (cayleyGraph S).edist (v + s) (v + (s + l.sum)) :=
        SimpleGraph.edist_triangle
      _ ≤ 1 + l.length := by
        refine add_le_add (cayleyGraph_edist_add_le_one_of_mem hsymm v (hl s List.mem_cons_self)) ?_
        rw [← add_assoc]
        exact cayleyGraph_edist_add_list_sum_le hsymm (v + s) fun t ht ↦
          hl t (List.mem_cons_of_mem s ht)

private lemma exists_list_sum_of_cayleyGraph_walk {R : Type*} [AddCommGroup R] {S : Set R}
    (hsymm : ∀ s ∈ S, -s ∈ S) {x y : R} (p : (cayleyGraph S).Walk x y) :
    ∃ l : List R, (∀ s ∈ l, s ∈ S) ∧ l.length = p.length ∧ y = x + l.sum := by
  induction p with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | @cons u w z hadj q ih =>
    obtain ⟨l, hlS, hlen, hz⟩ := ih
    rw [cayleyGraph_adj_of_symm hsymm] at hadj
    have hwu : w - u ∈ S := by simpa [neg_sub] using hsymm (u - w) hadj.2
    refine ⟨(w - u) :: l, fun s hs ↦ ?_, by simp [hlen], by rw [List.sum_cons, hz]; abel⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hwu
    · exact hlS s hs'

private lemma cayleyGraph_edist_eq_zero_sub {R : Type*} [AddCommGroup R] (S : Set R) (x y : R) :
    (cayleyGraph S).edist x y = (cayleyGraph S).edist 0 (y - x) := by
  let φ : cayleyGraph S ≃g cayleyGraph S :=
    { toFun := fun z ↦ z - x, invFun := fun z ↦ z + x,
      left_inv := fun z ↦ sub_add_cancel z x, right_inv := fun z ↦ add_sub_cancel_right z x,
      map_rel_iff' := by simp [cayleyGraph_adj] }
  simpa [φ] using (φ.edist_eq x y).symm

private lemma cayleyGraph_connected_of_forall_reachable_zero {R : Type*} [AddCommGroup R]
    {S : Set R} (hsymm : ∀ s ∈ S, -s ∈ S)
    (h0 : ∀ a : R, (cayleyGraph S).Reachable 0 a) : (cayleyGraph S).Connected where
  preconnected x y := by
    obtain ⟨l, hlS, _, hyx⟩ := exists_list_sum_of_cayleyGraph_walk hsymm (h0 (y - x)).some
    rw [zero_add] at hyx
    have hsum : x + l.sum = y := by rw [← hyx, add_sub_cancel]
    exact hsum ▸ cayleyGraph_reachable_add_list_sum hsymm x hlS
  nonempty := ⟨0⟩

private lemma gcdGeneratingSet_symm {R : Type*} [CommRing R] (D : Finset (Ideal R)) :
    ∀ s ∈ gcdGeneratingSet D, -s ∈ gcdGeneratingSet D := fun s hs ↦ by
  simpa [mem_gcdGeneratingSet, Ideal.span_singleton_neg] using hs

private lemma exists_list_sum_of_gcdGraph_walk {R : Type*} [CommRing R] {D : Finset (Ideal R)}
    {x y : R} (p : (gcdGraphOfIdeals D).Walk x y) :
    ∃ l : List R, (∀ s ∈ l, s ∈ gcdGeneratingSet D) ∧ l.length = p.length ∧ y = x + l.sum := by
  cases gcdGraphOfIdeals_def D
  exact exists_list_sum_of_cayleyGraph_walk (gcdGeneratingSet_symm D) p

private lemma exists_list_sum_of_unitaryCayleyGraph_walk {R : Type*} [CommRing R]
    {x y : R} (p : (unitaryCayleyGraph R).Walk x y) :
    ∃ l : List R, (∀ s ∈ l, IsUnit s) ∧ l.length = p.length ∧ y = x + l.sum := by
  cases unitaryCayleyGraph_def R
  exact exists_list_sum_of_cayleyGraph_walk (fun _ hu ↦ IsUnit.neg hu) p

private lemma exists_sum_generators_of_biSup_eq_top {R : Type*} [CommRing R]
    {D : Finset (Ideal R)} (hspan : (⨆ I ∈ D, I) = ⊤) (x : D → R)
    (hx : ∀ I : D, I.1 = Ideal.span {x I}) :
    ∃ c : D → R, (1 : R) = ∑ I : D, c I * x I := by
  classical
  have h1 : (1 : R) ∈ ⨆ I ∈ (Finset.univ : Finset D), Ideal.span {x I} := by
    have heq : (⨆ I ∈ (Finset.univ : Finset D), Ideal.span {x I}) = ⨆ I ∈ D, I := by
      simp only [Finset.mem_univ, iSup_true]
      rw [iSup_subtype]
      exact iSup_congr fun I ↦ iSup_congr fun hI ↦ (hx ⟨I, hI⟩).symm
    rw [heq, hspan]
    trivial
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at h1
  obtain ⟨μ, hμ_sum⟩ := h1
  choose c hc using fun I : D ↦ Ideal.mem_span_singleton'.mp (μ I).2
  refine ⟨c, ?_⟩
  rw [← hμ_sum]
  exact Finset.sum_congr rfl fun I _ ↦ (hc I).symm

private lemma list_flatMap_pair_sum {R : Type*} [AddCommMonoid R] {ι : Type*} (a b : ι → R) :
    ∀ l : List ι,
      (l.flatMap fun i ↦ [a i, b i]).sum = (l.map fun i ↦ a i + b i).sum ∧
        (l.flatMap fun i ↦ [a i, b i]).length = 2 * l.length
  | [] => by simp
  | i :: l => by
    obtain ⟨hsum, hlen⟩ := list_flatMap_pair_sum a b l
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hsum,
      List.map_cons, List.length_append, List.length_cons, List.length_nil, hlen]
    exact ⟨trivial, by ring⟩

private lemma list_sum_flatMap_eq {R : Type*} [AddCommMonoid R] {ι : Type*} (f : ι → List R) :
    ∀ l : List ι, (l.flatMap f).sum = (l.map fun i ↦ (f i).sum).sum
  | [] => by simp
  | i :: l => by simp [List.flatMap_cons, List.sum_append, list_sum_flatMap_eq f l]

private lemma finset_sum_eq_toList_map_sum {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → M) : ∑ x ∈ s, f x = (s.toList.map f).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ((Finset.toList_insert ha).map f).sum_eq, List.map_cons,
      List.sum_cons]

/-- Any nonzero element of `ZMod 2` equals `1`. -/
theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases x with ⟨_ | _ | x, h⟩
  · exact absurd rfl hx
  · rfl
  · exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 x))

end CayleyWalkHelpers

/-! ### 2. Proposition 3.1 and Remark 3.2: Unitary Cayley Graph Case -/

section UnitaryCayleyCase

/-- If `gcdGraphOfIdeals D` is connected, then the ideals in `D` sum to `⊤`. -/
theorem biSup_eq_top_of_connected_gcdGraphOfIdeals {R : Type*} [CommRing R]
    {D : Finset (Ideal R)} (hconn : (gcdGraphOfIdeals D).Connected) :
    (⨆ I ∈ D, I) = ⊤ := by
  obtain ⟨l, hlS, _, h1⟩ := exists_list_sum_of_gcdGraph_walk (hconn 0 1).some
  rw [Ideal.eq_top_iff_one, h1, zero_add]
  have hmem : ∀ {m : List R}, (∀ s ∈ m, s ∈ gcdGeneratingSet D) → m.sum ∈ ⨆ I ∈ D, I := by
    intro m hm
    induction m with
    | nil => exact Submodule.zero_mem _
    | cons s t ih =>
      rw [List.sum_cons]
      refine Submodule.add_mem _ ?_ (ih fun u hu ↦ hm u (List.mem_cons_of_mem s hu))
      exact Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (hm s List.mem_cons_self) (Ideal.mem_span_singleton_self s))
  exact hmem hlS

/-- **Proposition 3.1**: if `unitaryCayleyGraph R` is connected
and `D` consists of principal ideals, then `gcdGraphOfIdeals D` is connected iff
`(⨆ I ∈ D, I) = ⊤`. -/
theorem connected_gcdGraphOfIdeals_iff_of_connected_unitaryCayleyGraph {R : Type*} [CommRing R]
    {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal)
    (hGR : (unitaryCayleyGraph R).Connected) :
    (gcdGraphOfIdeals D).Connected ↔ (⨆ I ∈ D, I) = ⊤ := by
  refine ⟨biSup_eq_top_of_connected_gcdGraphOfIdeals, fun hspan ↦ ?_⟩
  classical
  have hx0 : ∀ I : D, ∃ g : R, I.1 = Ideal.span {g} := fun I ↦
    let ⟨g, hg⟩ := hprin I.1 I.2; ⟨g, hg⟩
  choose x hx using hx0
  obtain ⟨c, hc⟩ := exists_sum_generators_of_biSup_eq_top hspan x hx
  rw [gcdGraphOfIdeals_def]
  refine cayleyGraph_connected_of_forall_reachable_zero (gcdGeneratingSet_symm D) fun a ↦ ?_
  have hterm : ∀ I : D, ∃ l : List R,
      (∀ s ∈ l, s ∈ gcdGeneratingSet D) ∧ (a * c I) * x I = l.sum := fun I ↦ by
    obtain ⟨lu, hlu, _, hsum⟩ :=
      exists_list_sum_of_unitaryCayleyGraph_walk (hGR 0 (a * c I)).some
    rw [zero_add] at hsum
    refine ⟨lu.map (· * x I), fun s hs ↦ ?_, by simp [hsum, List.sum_map_mul_right]⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    rw [mem_gcdGeneratingSet, Ideal.span_singleton_mul_left_unit (hlu u hu), ← hx I]
    exact I.2
  choose l hlS hlsum using hterm
  let L : List R := (Finset.univ : Finset D).toList.flatMap l
  have haL : a = L.sum := by
    calc
      a = a * 1 := (mul_one a).symm
      _ = ∑ I ∈ Finset.univ, (a * c I) * x I := by rw [hc, Finset.mul_sum]; simp [mul_assoc]
      _ = ∑ I ∈ Finset.univ, (l I).sum := Finset.sum_congr rfl fun I _ ↦ hlsum I
      _ = ((Finset.univ : Finset D).toList.map (fun I ↦ (l I).sum)).sum :=
        finset_sum_eq_toList_map_sum _ _
      _ = L.sum := (list_sum_flatMap_eq l _).symm
  rw [haL, ← zero_add L.sum]
  refine cayleyGraph_reachable_add_list_sum (gcdGeneratingSet_symm D) 0 fun s hs ↦ ?_
  obtain ⟨I, _, hsI⟩ := List.mem_flatMap.mp hs
  exact hlS I s hsI

/-- **Remark 3.2 (diameter bound via `unitaryCayleyGraph R`)**: when `unitaryCayleyGraph R` is
connected over a finite commutative ring `R`, `D` consists of principal ideals, and
`(⨆ I ∈ D, I) = ⊤`, `(gcdGraphOfIdeals D).diam ≤ D.card * (unitaryCayleyGraph R).diam`. -/
theorem diam_gcdGraphOfIdeals_le_card_mul_diam_unitaryCayleyGraph {R : Type*} [CommRing R]
    [Finite R] {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal)
    (hGR : (unitaryCayleyGraph R).Connected) (hspan : (⨆ I ∈ D, I) = ⊤) :
    (gcdGraphOfIdeals D).diam ≤ D.card * (unitaryCayleyGraph R).diam := by
  classical
  have hediam_ne_top : (unitaryCayleyGraph R).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hGR
  have hx0 : ∀ I : D, ∃ g : R, I.1 = Ideal.span {g} := fun I ↦
    let ⟨g, hg⟩ := hprin I.1 I.2; ⟨g, hg⟩
  choose x hx using hx0
  obtain ⟨c, hc⟩ := exists_sum_generators_of_biSup_eq_top hspan x hx
  have hbound : ∀ u v : R,
      (gcdGraphOfIdeals D).edist u v ≤ (D.card * (unitaryCayleyGraph R).diam : ℕ) := by
    intro u v
    rw [gcdGraphOfIdeals_def, cayleyGraph_edist_eq_zero_sub]
    have hterm : ∀ I : D, ∃ l : List R,
        (∀ s ∈ l, s ∈ gcdGeneratingSet D) ∧ l.length ≤ (unitaryCayleyGraph R).diam ∧
          ((v - u) * c I) * x I = l.sum := fun I ↦ by
      obtain ⟨p, hp⟩ := hGR.exists_walk_length_eq_dist 0 ((v - u) * c I)
      obtain ⟨lu, hlu, hlen, hsum⟩ := exists_list_sum_of_unitaryCayleyGraph_walk p
      rw [zero_add] at hsum
      refine ⟨lu.map (· * x I), fun s hs ↦ ?_, ?_, by simp [hsum, List.sum_map_mul_right]⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
        rw [mem_gcdGeneratingSet, Ideal.span_singleton_mul_left_unit (hlu w hw), ← hx I]
        exact I.2
      · rw [List.length_map, hlen, hp]
        exact SimpleGraph.dist_le_diam hediam_ne_top
    choose l hlS hllen hlsum using hterm
    let L : List R := (Finset.univ : Finset D).toList.flatMap l
    have haL : v - u = L.sum := by
      calc
        v - u = (v - u) * 1 := (mul_one (v - u)).symm
        _ = ∑ I ∈ Finset.univ, ((v - u) * c I) * x I := by rw [hc, Finset.mul_sum]; simp [mul_assoc]
        _ = ∑ I ∈ Finset.univ, (l I).sum := Finset.sum_congr rfl fun I _ ↦ hlsum I
        _ = ((Finset.univ : Finset D).toList.map (fun I ↦ (l I).sum)).sum :=
          finset_sum_eq_toList_map_sum _ _
        _ = L.sum := (list_sum_flatMap_eq l _).symm
    have hL_len : L.length ≤ D.card * (unitaryCayleyGraph R).diam := by
      rw [List.length_flatMap, ← finset_sum_eq_toList_map_sum]
      exact (Finset.sum_le_sum fun I _ ↦ hllen I).trans (by simp)
    have hL_mem : ∀ s ∈ L, s ∈ gcdGeneratingSet D := fun s hs ↦ by
      obtain ⟨I, _, hsI⟩ := List.mem_flatMap.mp hs
      exact hlS I s hsI
    rw [haL, ← zero_add L.sum]
    exact (cayleyGraph_edist_add_list_sum_le (gcdGeneratingSet_symm D) 0 hL_mem).trans
      (Nat.cast_le.mpr hL_len)
  exact ENat.toNat_le_toNat (SimpleGraph.ediam_le_of_edist_le hbound) (ENat.natCast_ne_top _)

end UnitaryCayleyCase

/-! ### 3. Lemma 3.3: Quotient Functoriality of Gcd-Graphs -/

section QuotientProperty

/-- The image ideal set `D' = {Φ(I) | I ∈ D} \ {⊥}` under a ring homomorphism `Φ : R →+* R'`. -/
noncomputable def quotientIdealSet {R R' : Type*} [CommRing R] [CommRing R'] (Φ : R →+* R')
    (D : Finset (Ideal R)) : Finset (Ideal R') := by
  classical
  exact (D.image (Ideal.map Φ)).erase ⊥

/-- Membership characterization for `quotientIdealSet Φ D`. -/
@[simp]
theorem mem_quotientIdealSet {R R' : Type*} [CommRing R] [CommRing R'] (Φ : R →+* R')
    (D : Finset (Ideal R)) (J : Ideal R') :
    J ∈ quotientIdealSet Φ D ↔ J ≠ ⊥ ∧ ∃ I ∈ D, Ideal.map Φ I = J := by
  classical
  simp [quotientIdealSet]

/-- **Lemma 3.3(1)**: under a surjective ring homomorphism `Φ : R →+* R'`, the image ideal
`Ideal.map Φ I` of a principal ideal `I` is principal. -/
theorem isPrincipal_map_of_surjective {R R' : Type*} [CommRing R] [CommRing R']
    {Φ : R →+* R'} (_hΦ : Function.Surjective Φ) {I : Ideal R} (hI : I.IsPrincipal) :
    (Ideal.map Φ I).IsPrincipal := by
  obtain ⟨x, rfl⟩ := hI
  rw [Ideal.map_span, Set.image_singleton]
  exact ⟨Φ x, rfl⟩

/-- **Lemma 3.3(2) (general quotient image)**: for any surjective ring homomorphism
`Φ : R →+* R'`, `Φ '' gcdGeneratingSet D ⊆ insert 0 (gcdGeneratingSet (quotientIdealSet Φ D))`. -/
theorem image_gcdGeneratingSet_subset_insert_zero {R R' : Type*} [CommRing R] [CommRing R']
    {Φ : R →+* R'} (_hΦ : Function.Surjective Φ) (D : Finset (Ideal R)) :
    Φ '' gcdGeneratingSet D ⊆ insert 0 (gcdGeneratingSet (quotientIdealSet Φ D)) := by
  rintro _ ⟨s, hs, rfl⟩
  rw [Set.mem_insert_iff, mem_gcdGeneratingSet, mem_quotientIdealSet]
  by_cases h0 : Φ s = 0
  · exact Or.inl h0
  · refine Or.inr ⟨?_, Ideal.span {s}, hs, by rw [Ideal.map_span, Set.image_singleton]⟩
    rwa [ne_eq, Ideal.span_singleton_eq_bot]

/-- Adjacent vertices in `gcdGraphOfIdeals D` map under `Φ` either to equal vertices (when
`Φ(x - y) = 0`) or to adjacent vertices in `gcdGraphOfIdeals (quotientIdealSet Φ D)`. -/
theorem adj_quotient_of_adj {R R' : Type*} [CommRing R] [CommRing R'] (Φ : R →+* R')
    {D : Finset (Ideal R)} {x y : R} (hadj : (gcdGraphOfIdeals D).Adj x y) :
    Φ x = Φ y ∨ (gcdGraphOfIdeals (quotientIdealSet Φ D)).Adj (Φ x) (Φ y) := by
  rw [gcdGraphOfIdeals_adj'] at hadj ⊢
  by_cases hxy : Φ x = Φ y
  · exact Or.inl hxy
  · refine Or.inr ⟨hxy, ?_⟩
    rw [mem_quotientIdealSet]
    refine ⟨?_, Ideal.span {x - y}, hadj.2, by rw [Ideal.map_span, Set.image_singleton, map_sub]⟩
    rw [ne_eq, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hxy

/-- **Lemma 3.3(2) (non-vanishing quotient image)**: when `Ideal.map Φ I ≠ ⊥` for every
`I ∈ D`, `Φ '' gcdGeneratingSet D ⊆ gcdGeneratingSet (quotientIdealSet Φ D)`. -/
theorem image_gcdGeneratingSet_subset_of_map_ne_bot {R R' : Type*} [CommRing R] [CommRing R']
    {Φ : R →+* R'} (hΦ : Function.Surjective Φ) {D : Finset (Ideal R)}
    (hbot : ∀ I ∈ D, Ideal.map Φ I ≠ ⊥) :
    Φ '' gcdGeneratingSet D ⊆ gcdGeneratingSet (quotientIdealSet Φ D) := by
  rintro _ ⟨s, hs, rfl⟩
  rcases Set.mem_insert_iff.mp
      (image_gcdGeneratingSet_subset_insert_zero hΦ D ⟨s, hs, rfl⟩) with h0 | hmem'
  · exfalso
    apply hbot (Ideal.span {s}) hs
    rw [Ideal.map_span, Set.image_singleton, h0, Ideal.span_singleton_zero]
  · exact hmem'

/-- **Lemma 3.3(2) (graph homomorphism)**: when `Ideal.map Φ I ≠ ⊥` for all `I ∈ D`, `Φ` defines
a graph homomorphism `gcdGraphOfIdeals D →g gcdGraphOfIdeals (quotientIdealSet Φ D)`. -/
def gcdGraphOfIdeals_hom_of_surjective {R R' : Type*} [CommRing R] [CommRing R']
    {Φ : R →+* R'} (_hΦ : Function.Surjective Φ) {D : Finset (Ideal R)}
    (hbot : ∀ I ∈ D, Ideal.map Φ I ≠ ⊥) :
    gcdGraphOfIdeals D →g gcdGraphOfIdeals (quotientIdealSet Φ D) where
  toFun := Φ
  map_rel' {x y} hadj := by
    rcases adj_quotient_of_adj Φ hadj with heq | hadj'
    · exfalso
      rw [gcdGraphOfIdeals_adj'] at hadj
      apply hbot (Ideal.span {x - y}) hadj.2
      rw [Ideal.map_span, Set.image_singleton, map_sub, heq, sub_self, Ideal.span_singleton_zero]
    · exact hadj'

/-- Concrete witness for the `Φ(I) = 0` boundary case of Lemma 3.3(2): for
`Φ : ZMod 6 →+* ZMod 2` and `D = {Ideal.span {1}, Ideal.span {2}}`, `(2 : ZMod 6)` lies in
`gcdGeneratingSet D` while `Φ 2 = 0 ∉ gcdGeneratingSet (quotientIdealSet Φ D)`. -/
theorem counterexample_quotient_image_not_subset :
    let Φ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
    let D : Finset (Ideal (ZMod 6)) := {Ideal.span {(1 : ZMod 6)}, Ideal.span {(2 : ZMod 6)}}
    Function.Surjective Φ ∧
      (2 : ZMod 6) ∈ gcdGeneratingSet D ∧
      Φ 2 = 0 ∧
      Φ 2 ∉ gcdGeneratingSet (quotientIdealSet Φ D) := by
  intro Φ D
  refine ⟨ZMod.castHom_surjective (by decide : 2 ∣ 6), ?_, rfl, ?_⟩
  · simp [D]
  · rw [mem_gcdGeneratingSet, mem_quotientIdealSet]
    rintro ⟨hne, _⟩
    exact hne (by rw [show Φ 2 = 0 from rfl, Ideal.span_singleton_zero])

/-- **Lemma 3.3(3)**: if `gcdGraphOfIdeals D` is connected and `Φ : R →+* R'` is surjective,
then `gcdGraphOfIdeals (quotientIdealSet Φ D)` is connected. -/
theorem connected_gcdGraphOfIdeals_quotient {R R' : Type*} [CommRing R] [CommRing R']
    {Φ : R →+* R'} (hΦ : Function.Surjective Φ) {D : Finset (Ideal R)}
    (hconn : (gcdGraphOfIdeals D).Connected) :
    (gcdGraphOfIdeals (quotientIdealSet Φ D)).Connected where
  preconnected x' y' := by
    obtain ⟨x, rfl⟩ := hΦ x'
    obtain ⟨y, rfl⟩ := hΦ y'
    obtain ⟨p⟩ := hconn x y
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons u w z hadj q ih =>
      rcases adj_quotient_of_adj Φ hadj with heq | hadj'
      · exact heq ▸ ih
      · exact hadj'.reachable.trans ih
  nonempty := ⟨0⟩

end QuotientProperty

/-! ### 4. Lemma 3.4 and Corollary 3.5: Sums of Two Units -/

section LocalUnitsDecomposition

/-- **Lemma 3.4 (field-element witness)**: in a commutative local ring `T` whose residue field
has an element distinct from `0` and `1`, every element of `T` is a sum of two units. -/
theorem exists_add_units_of_residueField_ne_zero_ne_one {T : Type*} [CommRing T] [IsLocalRing T]
    (hc : ∃ c : IsLocalRing.ResidueField T, c ≠ 0 ∧ c ≠ 1) (a : T) :
    ∃ u₁ u₂ : Tˣ, a = (u₁ : T) + (u₂ : T) := by
  let π := IsLocalRing.residue T
  by_cases ha : π a = 0
  · obtain ⟨u₂, hu₂⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit (a - 1)).mp
      (by rw [map_sub, map_one, ha, zero_sub]; exact neg_ne_zero.mpr one_ne_zero)
    exact ⟨1, u₂, by rw [Units.val_one, hu₂, add_sub_cancel]⟩
  · obtain ⟨c, hc0, hc1⟩ := hc
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective c
    obtain ⟨u₁, hu₁⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit (r * a)).mp
      (by rw [map_mul, hr]; exact mul_ne_zero hc0 ha)
    have hsub : π a - c * π a = (1 - c) * π a := by ring
    obtain ⟨u₂, hu₂⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit (a - r * a)).mp
      (by rw [map_sub, map_mul, hr, hsub]; exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) ha)
    exact ⟨u₁, u₂, by rw [hu₁, hu₂, add_sub_cancel]⟩

/-- **Lemma 3.4 (finite local ring form)**: in a finite commutative local ring `T` whose
residue field does not have cardinality `2`, every element of `T` is a sum of two units. -/
theorem exists_add_units_of_not_card_residueField_eq_two {T : Type*} [CommRing T] [IsLocalRing T]
    [Finite T] (hcard : Nat.card (IsLocalRing.ResidueField T) ≠ 2) (a : T) :
    ∃ u₁ u₂ : Tˣ, a = (u₁ : T) + (u₂ : T) := by
  classical
  have : Finite (IsLocalRing.ResidueField T) := Quotient.finite _
  let : Fintype (IsLocalRing.ResidueField T) := Fintype.ofFinite _
  have h2le : 2 ≤ Fintype.card (IsLocalRing.ResidueField T) := Fintype.one_lt_card
  have hne2 : Fintype.card (IsLocalRing.ResidueField T) ≠ 2 := by
    rwa [← Nat.card_eq_fintype_card]
  have hc : ∃ c : IsLocalRing.ResidueField T, c ≠ 0 ∧ c ≠ 1 := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (IsLocalRing.ResidueField T)) ⊆ {0, 1} := fun x _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact by_cases Or.inl fun hx0 ↦ Or.inr (hall x hx0)
    have hle : Fintype.card (IsLocalRing.ResidueField T) ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 {1})
    omega
  exact exists_add_units_of_residueField_ne_zero_ne_one hc a

/-- The subtype of maximal ideals `I` of `R` whose residue field `R ⧸ I.asIdeal` has
cardinality `2` (isomorphic to `𝔽₂`). -/
def F2MaximalSpectrum (R : Type*) [CommRing R] : Type _ :=
  {I : MaximalSpectrum R // Nat.card (R ⧸ I.asIdeal) = 2}

/-- The number `r` of maximal ideals of `R` with residue field `𝔽₂`. -/
noncomputable def f2FactorCount (R : Type*) [CommRing R] : ℕ :=
  Nat.card (F2MaximalSpectrum R)

/-- Canonical ring isomorphism `K ≃+* ZMod 2` for any commutative ring `K` with `Nat.card K = 2`. -/
noncomputable def ringEquivZModTwoOfCardEqTwo {K : Type*} [CommRing K] (hK : Nat.card K = 2) :
    K ≃+* ZMod 2 := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 := by rwa [← Nat.card_eq_fintype_card]
  have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htwo : (2 : K) = 0 := by
    have huniv : ({0, 1} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcardK])
    have h2mem : (2 : K) ∈ ({0, 1} : Finset K) := huniv ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    rcases h2mem with h20 | h21
    · exact h20
    · exfalso
      have h11 : (1 : K) + 1 = 0 + 1 := by rw [one_add_one_eq_two, h21, zero_add]
      exact one_ne_zero (add_right_cancel h11)
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦
    by_cases Or.inl fun hx0 ↦ Or.inr (zmod2_eq_one_of_ne_zero hx0)
  let f : ZMod 2 →+* K :=
    { toFun := fun x ↦ if x = 0 then 0 else 1,
      map_one' := ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
      map_zero' := ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      map_mul' := fun x y ↦ by
        rcases hZ2 x with rfl | rfl <;> rcases hZ2 y with rfl | rfl <;> simp,
      map_add' := fun x y ↦ by
        rcases hZ2 x with rfl | rfl <;> rcases hZ2 y with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          rw [h11, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, one_add_one_eq_two, htwo] }
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    rcases hZ2 x with rfl | rfl <;> rcases hZ2 y with rfl | rfl <;>
      simp [f, zero_ne_one, one_ne_zero] at hxy ⊢
  exact (RingEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcardK]⟩)).symm

/-- Canonical ring isomorphism `(R ⧸ I.1.asIdeal) ≃+* ZMod 2` for `I : F2MaximalSpectrum R`. -/
noncomputable def f2QuotientFactorEquiv {R : Type*} [CommRing R] (I : F2MaximalSpectrum R) :
    (R ⧸ I.1.asIdeal) ≃+* ZMod 2 :=
  ringEquivZModTwoOfCardEqTwo I.2

/-- The canonical quotient ring homomorphism `R →+* (F2MaximalSpectrum R → ZMod 2)` onto all
`𝔽₂`-residue factors of `R`. -/
noncomputable def f2QuotientHom (R : Type*) [CommRing R] :
    R →+* (F2MaximalSpectrum R → ZMod 2) :=
  RingHom.pi fun I ↦ (f2QuotientFactorEquiv I).toRingHom.comp (Ideal.Quotient.mk I.1.asIdeal)

/-- Membership in `RingHom.ker (f2QuotientHom R)` means lying in every maximal ideal with
residue field `𝔽₂`. -/
theorem mem_ker_f2QuotientHom_iff {R : Type*} [CommRing R] (b : R) :
    b ∈ RingHom.ker (f2QuotientHom R) ↔ ∀ I : F2MaximalSpectrum R, b ∈ I.1.asIdeal := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun I ↦ ?_
  change (f2QuotientFactorEquiv I) (Ideal.Quotient.mk I.1.asIdeal b) = 0 ↔ b ∈ I.1.asIdeal
  rw [map_eq_zero_iff _ (f2QuotientFactorEquiv I).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- For a finite commutative ring `R`, `f2QuotientHom R` is surjective. -/
theorem f2QuotientHom_surjective (R : Type*) [CommRing R] [Finite R] :
    Function.Surjective (f2QuotientHom R) := by
  have : Finite (MaximalSpectrum R) := finite_maximalSpectrum R
  have hcop : Pairwise (Function.onFun IsCoprime fun I : MaximalSpectrum R ↦ I.asIdeal) :=
    fun I J hIJ ↦ Ideal.isCoprime_iff_sup_eq.mpr
      (I.isMaximal.coprime_of_ne J.isMaximal fun h ↦ hIJ (MaximalSpectrum.ext h))
  intro y
  let g : ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal := fun I ↦
    if hI : Nat.card (R ⧸ I.asIdeal) = 2 then (f2QuotientFactorEquiv ⟨I, hI⟩).symm (y ⟨I, hI⟩)
    else 0
  obtain ⟨q, hq⟩ := Ideal.quotientInfToPiQuotient_surj hcop g
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨r, funext fun I ↦ ?_⟩
  have hri : Ideal.Quotient.mk I.1.asIdeal r = g I.1 := congrFun hq I.1
  change (f2QuotientFactorEquiv I) (Ideal.Quotient.mk I.1.asIdeal r) = y I
  rw [hri]
  dsimp [g]
  split_ifs with hI
  · exact (f2QuotientFactorEquiv I).apply_symm_apply (y I)
  · exact absurd I.2 hI

/-- Canonical equivalence `(F2MaximalSpectrum R → ZMod 2) ≃+* (Fin (f2FactorCount R) → ZMod 2)`
for a finite commutative ring `R`. -/
noncomputable def f2FinQuotientEquiv (R : Type*) [CommRing R] [Finite R] :
    (F2MaximalSpectrum R → ZMod 2) ≃+* (Fin (f2FactorCount R) → ZMod 2) := by
  have : Finite (F2MaximalSpectrum R) := Subtype.finite
  let : Fintype (F2MaximalSpectrum R) := Fintype.ofFinite _
  exact RingEquiv.piCongrLeft (fun _ ↦ ZMod 2)
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm))

/-- The canonical quotient ring homomorphism `R →+* (Fin (f2FactorCount R) → ZMod 2)` onto
`𝔽₂^r`. -/
noncomputable def f2FinQuotientHom (R : Type*) [CommRing R] [Finite R] :
    R →+* (Fin (f2FactorCount R) → ZMod 2) :=
  (f2FinQuotientEquiv R).toRingHom.comp (f2QuotientHom R)

/-- For a finite commutative ring `R`, `f2FinQuotientHom R` is surjective. -/
theorem f2FinQuotientHom_surjective (R : Type*) [CommRing R] [Finite R] :
    Function.Surjective (f2FinQuotientHom R) :=
  (f2FinQuotientEquiv R).surjective.comp (f2QuotientHom_surjective R)

/-- `RingHom.ker (f2FinQuotientHom R)` coincides with `RingHom.ker (f2QuotientHom R)`. -/
theorem ker_f2FinQuotientHom_eq (R : Type*) [CommRing R] [Finite R] :
    RingHom.ker (f2FinQuotientHom R) = RingHom.ker (f2QuotientHom R) := by
  ext b
  simp [f2FinQuotientHom, RingHom.mem_ker]

private lemma card_residueField_quotient_maximal_pow_succ {R : Type*} [CommRing R]
    (I : MaximalSpectrum R) (n : ℕ) :
    Nat.card (@IsLocalRing.ResidueField _ _ (isLocalRing_quotient_maximal_pow_succ I n)) =
      Nat.card (R ⧸ I.asIdeal) := by
  let instLoc : IsLocalRing (R ⧸ I.asIdeal ^ (n + 1)) :=
    isLocalRing_quotient_maximal_pow_succ I n
  let q : (R ⧸ I.asIdeal ^ (n + 1)) →+* (R ⧸ I.asIdeal) :=
    Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n))
  have hq_surj : Function.Surjective q := Ideal.Quotient.factor_surjective _
  have hq_ker : RingHom.ker q = @IsLocalRing.maximalIdeal _ _ instLoc :=
    @IsLocalRing.eq_maximalIdeal _ _ instLoc _
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (I := RingHom.ker q)).mpr
        ((RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField
          (@Ideal.Quotient.field _ _ I.asIdeal I.isMaximal).toIsField))
  let φ : @IsLocalRing.ResidueField _ _ instLoc ≃+* (R ⧸ I.asIdeal) :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  exact Nat.card_congr φ.toEquiv

/-- **Corollary 3.5**: every element
`b ∈ RingHom.ker (f2QuotientHom R)` (corresponding to `J(R₁) × R₂`) in a finite commutative ring `R`
is a sum of two units in `R`. -/
theorem exists_add_units_of_mem_ker_f2QuotientHom {R : Type*} [CommRing R] [Finite R] {b : R}
    (hb : b ∈ RingHom.ker (f2QuotientHom R)) :
    ∃ u₁ u₂ : Rˣ, b = (u₁ : R) + (u₂ : R) := by
  have : IsArtinianRing R := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨n, hn⟩ := exists_nilradical_pow_succ_eq_bot R
  let e := artinianLocalRingEquivPi R hn
  have hcomp : ∀ I : MaximalSpectrum R,
      ∃ v₁ v₂ : (R ⧸ I.asIdeal ^ (n + 1))ˣ,
        e b I = (v₁ : R ⧸ I.asIdeal ^ (n + 1)) + (v₂ : R ⧸ I.asIdeal ^ (n + 1)) := by
    intro I
    let instLoc : IsLocalRing (R ⧸ I.asIdeal ^ (n + 1)) :=
      isLocalRing_quotient_maximal_pow_succ I n
    have : Finite (R ⧸ I.asIdeal ^ (n + 1)) := Quotient.finite _
    by_cases hI2 : Nat.card (R ⧸ I.asIdeal) = 2
    · have hbI : b ∈ I.asIdeal := (mem_ker_f2QuotientHom_iff b).mp hb ⟨I, hI2⟩
      let q : (R ⧸ I.asIdeal ^ (n + 1)) →+* (R ⧸ I.asIdeal) :=
        Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n))
      have hq_surj : Function.Surjective q := Ideal.Quotient.factor_surjective _
      have hq_unit : IsUnit (q (e b I - 1)) := by
        have hqb : q (e b I) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hbI
        rw [map_sub, map_one, hqb, zero_sub]
        exact IsUnit.neg isUnit_one
      have hv2 : IsUnit (e b I - 1) := by
        by_contra hnu
        have hmem : e b I - 1 ∈ @IsLocalRing.maximalIdeal _ _ instLoc :=
          (@IsLocalRing.mem_maximalIdeal _ _ instLoc _).mpr hnu
        have hker : RingHom.ker q = @IsLocalRing.maximalIdeal _ _ instLoc :=
          @IsLocalRing.eq_maximalIdeal _ _ instLoc _
            ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (I := RingHom.ker q)).mpr
              ((RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField
                (@Ideal.Quotient.field _ _ I.asIdeal I.isMaximal).toIsField))
        rw [← hker, RingHom.mem_ker] at hmem
        exact not_isUnit_zero (hmem ▸ hq_unit)
      obtain ⟨v₂, hv₂⟩ := hv2
      exact ⟨1, v₂, by rw [Units.val_one, hv₂, add_sub_cancel]⟩
    · have hcardT : Nat.card (@IsLocalRing.ResidueField _ _ instLoc) ≠ 2 := by
        rwa [card_residueField_quotient_maximal_pow_succ I n]
      exact @exists_add_units_of_not_card_residueField_eq_two _ _ instLoc _ hcardT (e b I)
  choose v₁ hv₁ using hcomp
  choose v₂ hv using fun I ↦ hv₁ I
  let v₁Pi : (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ (n + 1))ˣ := MulEquiv.piUnits.symm v₁
  let v₂Pi : (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ (n + 1))ˣ := MulEquiv.piUnits.symm v₂
  let u₁ : Rˣ := Units.map e.symm.toMonoidHom v₁Pi
  let u₂ : Rˣ := Units.map e.symm.toMonoidHom v₂Pi
  refine ⟨u₁, u₂, e.injective ?_⟩
  ext I
  have hu₁ : e (u₁ : R) I = (v₁ I : R ⧸ I.asIdeal ^ (n + 1)) :=
    congrFun (e.apply_symm_apply (v₁Pi : ∀ J : MaximalSpectrum R, R ⧸ J.asIdeal ^ (n + 1))) I
  have hu₂ : e (u₂ : R) I = (v₂ I : R ⧸ I.asIdeal ^ (n + 1)) :=
    congrFun (e.apply_symm_apply (v₂Pi : ∀ J : MaximalSpectrum R, R ⧸ J.asIdeal ^ (n + 1))) I
  rw [map_add, Pi.add_apply, hu₁, hu₂, ← hv I]

/-- Variant of Corollary 3.5 for `RingHom.ker (f2FinQuotientHom R)`. -/
theorem exists_add_units_of_mem_ker_f2FinQuotientHom {R : Type*} [CommRing R] [Finite R] {b : R}
    (hb : b ∈ RingHom.ker (f2FinQuotientHom R)) :
    ∃ u₁ u₂ : Rˣ, b = (u₁ : R) + (u₂ : R) :=
  exists_add_units_of_mem_ker_f2QuotientHom ((ker_f2FinQuotientHom_eq R) ▸ hb)

end LocalUnitsDecomposition

/-! ### 5. Theorem 3.6, Remarks 3.7–3.8, and Corollary 3.9 -/

section MainConnectivityAndDiameter

/-- The minimum cardinality `t` of a subset `D₀ ⊆ D` such that `(⨆ I ∈ D₀, I) = ⊤`. -/
noncomputable def minSpanningIdealCard {R : Type*} [CommRing R] (D : Finset (Ideal R)) : ℕ :=
  sInf {k : ℕ | ∃ D₀ ⊆ D, D₀.card = k ∧ (⨆ I ∈ D₀, I) = ⊤}

/-- If `(⨆ I ∈ D, I) = ⊤`, there exists a subset `D₀ ⊆ D` of cardinality `minSpanningIdealCard D`
spanning `⊤`. -/
theorem exists_subset_spanning_eq_minSpanningIdealCard {R : Type*} [CommRing R]
    {D : Finset (Ideal R)} (hspan : (⨆ I ∈ D, I) = ⊤) :
    ∃ D₀ ⊆ D, D₀.card = minSpanningIdealCard D ∧ (⨆ I ∈ D₀, I) = ⊤ := by
  have hne : {k : ℕ | ∃ D₀ ⊆ D, D₀.card = k ∧ (⨆ I ∈ D₀, I) = ⊤}.Nonempty :=
    ⟨D.card, D, Finset.Subset.refl D, rfl, hspan⟩
  exact Nat.sInf_mem hne

/-- Any spanning subset `D₀ ⊆ D` bounds `minSpanningIdealCard D` from above by `D₀.card`. -/
theorem minSpanningIdealCard_le_of_subset {R : Type*} [CommRing R] {D D₀ : Finset (Ideal R)}
    (hsub : D₀ ⊆ D) (hspan : (⨆ I ∈ D₀, I) = ⊤) :
    minSpanningIdealCard D ≤ D₀.card :=
  Nat.sInf_le (⟨D₀, hsub, rfl, hspan⟩ :
    D₀.card ∈ {k : ℕ | ∃ E ⊆ D, E.card = k ∧ (⨆ I ∈ E, I) = ⊤})

/-- If `(⨆ I ∈ D, I) = ⊤`, then `minSpanningIdealCard D ≤ D.card`. -/
theorem minSpanningIdealCard_le_card {R : Type*} [CommRing R] {D : Finset (Ideal R)}
    (hspan : (⨆ I ∈ D, I) = ⊤) :
    minSpanningIdealCard D ≤ D.card :=
  minSpanningIdealCard_le_of_subset (Finset.Subset.refl D) hspan

private lemma exists_list_lift_f2Quotient_sum {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal)
    {l' : List (Fin (f2FactorCount R) → ZMod 2)}
    (hl'S : ∀ s' ∈ l', s' ∈ gcdGeneratingSet (quotientIdealSet (f2FinQuotientHom R) D)) :
    ∃ l₁ : List R,
      (∀ s ∈ l₁, s ∈ gcdGeneratingSet D) ∧
      l₁.length = l'.length ∧
      f2FinQuotientHom R l₁.sum = l'.sum := by
  have hsingle : ∀ s' ∈ l', ∃ s ∈ gcdGeneratingSet D, f2FinQuotientHom R s = s' := by
    intro s' hs'
    have hs'' := hl'S s' hs'
    rw [mem_gcdGeneratingSet, mem_quotientIdealSet] at hs''
    obtain ⟨_, I, hID, hmap⟩ := hs''
    obtain ⟨x, rfl⟩ := hprin I hID
    rw [Ideal.map_span, Set.image_singleton] at hmap
    have : IsArtinianRing (Fin (f2FactorCount R) → ZMod 2) :=
      Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨u', hu'⟩ := kaplansky_lemma hmap
    have hu'1 : (u' : Fin (f2FactorCount R) → ZMod 2) = 1 := by
      ext i
      have hui := (Pi.isUnit_iff.mp u'.isUnit) i
      exact by_cases (fun h0 ↦ absurd h0 (by intro h; simp [h] at hui)) zmod2_eq_one_of_ne_zero
    exact ⟨x, hID, by rw [hu', hu'1, one_mul]⟩
  choose f hfS hfΦ using hsingle
  refine ⟨l'.attach.map fun s' ↦ f s'.1 s'.2, fun s hs ↦ ?_, by simp, ?_⟩
  · obtain ⟨s', _, rfl⟩ := List.mem_map.mp hs
    exact hfS s'.1 s'.2
  · rw [map_list_sum, List.map_map]
    have hmap_eq :
        (l'.attach.map ((f2FinQuotientHom R) ∘ fun s' : {s' // s' ∈ l'} ↦ f s'.1 s'.2)) =
          l'.attach.map Subtype.val := List.map_congr_left fun s' _ ↦ hfΦ s'.1 s'.2
    simp [hmap_eq]

private lemma exists_list_ker_f2Quotient_sum {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal) (hspan : (⨆ I ∈ D, I) = ⊤)
    {b : R} (hb : b ∈ RingHom.ker (f2FinQuotientHom R)) :
    ∃ l₂ : List R,
      (∀ s ∈ l₂, s ∈ gcdGeneratingSet D) ∧
      l₂.length = 2 * minSpanningIdealCard D ∧
      b = l₂.sum := by
  classical
  obtain ⟨D₀, hD₀_sub, hD₀_card, hD₀_span⟩ := exists_subset_spanning_eq_minSpanningIdealCard hspan
  have hx0 : ∀ I : D₀, ∃ g : R, I.1 = Ideal.span {g} := fun I ↦
    let ⟨g, hg⟩ := hprin I.1 (hD₀_sub I.2); ⟨g, hg⟩
  choose x hx using hx0
  obtain ⟨c, hc⟩ := exists_sum_generators_of_biSup_eq_top hD₀_span x hx
  have hterm : ∀ I : D₀, ∃ u₁ u₂ : Rˣ,
      (b * c I) * x I = ((u₁ : R) * x I) + ((u₂ : R) * x I) := fun I ↦ by
    obtain ⟨u₁, u₂, hu⟩ :=
      exists_add_units_of_mem_ker_f2FinQuotientHom (Ideal.mul_mem_right (c I) _ hb)
    exact ⟨u₁, u₂, by rw [hu, add_mul]⟩
  choose u₁ hu₁ using hterm
  choose u₂ hu using fun I ↦ hu₁ I
  let l₂ : List R :=
    (Finset.univ : Finset D₀).toList.flatMap fun I ↦ [(u₁ I : R) * x I, (u₂ I : R) * x I]
  obtain ⟨hsum2, hlen2⟩ :=
    list_flatMap_pair_sum (fun I ↦ (u₁ I : R) * x I) (fun I ↦ (u₂ I : R) * x I)
      (Finset.univ : Finset D₀).toList
  refine ⟨l₂, fun s hs ↦ ?_, ?_, ?_⟩
  · obtain ⟨I, _, hsI⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsI
    rcases hsI with rfl | rfl
    · rw [mem_gcdGeneratingSet, Ideal.span_singleton_mul_left_unit (u₁ I).isUnit, ← hx I]
      exact hD₀_sub I.2
    · rw [mem_gcdGeneratingSet, Ideal.span_singleton_mul_left_unit (u₂ I).isUnit, ← hx I]
      exact hD₀_sub I.2
  · rw [hlen2, Finset.length_toList, Finset.card_univ, Fintype.card_coe, hD₀_card]
  · calc
      b = b * 1 := (mul_one b).symm
      _ = ∑ I ∈ Finset.univ, (b * c I) * x I := by rw [hc, Finset.mul_sum]; simp [mul_assoc]
      _ = ∑ I ∈ Finset.univ, (((u₁ I : R) * x I) + ((u₂ I : R) * x I)) :=
        Finset.sum_congr rfl fun I _ ↦ hu I
      _ = ((Finset.univ : Finset D₀).toList.map
            (fun I ↦ ((u₁ I : R) * x I) + ((u₂ I : R) * x I))).sum :=
        finset_sum_eq_toList_map_sum _ _
      _ = l₂.sum := hsum2.symm

private lemma reachable_and_edist_le_of_f2Quotient {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal) (hspan : (⨆ I ∈ D, I) = ⊤)
    (hquot : (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).Connected) (a : R) :
    (gcdGraphOfIdeals D).Reachable 0 a ∧
      (gcdGraphOfIdeals D).edist 0 a ≤
        (2 * minSpanningIdealCard D +
          (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).diam : ℕ) := by
  let Φ := f2FinQuotientHom R
  let D' := quotientIdealSet Φ D
  have hediam' : (gcdGraphOfIdeals D').ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hquot
  obtain ⟨p', hp'⟩ := hquot.exists_walk_length_eq_dist 0 (Φ a)
  obtain ⟨l', hl'S, hl'len, hΦa⟩ := exists_list_sum_of_gcdGraph_walk p'
  rw [zero_add] at hΦa
  obtain ⟨l₁, hl₁S, hl₁_len, hΦl₁⟩ := exists_list_lift_f2Quotient_sum hprin hl'S
  have hb_ker : a - l₁.sum ∈ RingHom.ker Φ := by
    rw [RingHom.mem_ker, map_sub, hΦl₁, ← hΦa, sub_self]
  obtain ⟨l₂, hl₂S, hl₂_len, hb_sum⟩ := exists_list_ker_f2Quotient_sum hprin hspan hb_ker
  let L := l₁ ++ l₂
  have hLS : ∀ s ∈ L, s ∈ gcdGeneratingSet D := fun s hs ↦
    (List.mem_append.mp hs).elim (hl₁S s) (hl₂S s)
  have haL : a = L.sum := by rw [List.sum_append, ← hb_sum, add_sub_cancel]
  have hL_len : L.length ≤ 2 * minSpanningIdealCard D + (gcdGraphOfIdeals D').diam := by
    have hl₁_diam : l₁.length ≤ (gcdGraphOfIdeals D').diam := by
      rw [hl₁_len, hl'len, hp']
      exact SimpleGraph.dist_le_diam hediam'
    rw [List.length_append, hl₂_len]
    omega
  rw [gcdGraphOfIdeals_def, haL, ← zero_add L.sum]
  exact ⟨cayleyGraph_reachable_add_list_sum (gcdGeneratingSet_symm D) 0 hLS,
    (cayleyGraph_edist_add_list_sum_le (gcdGeneratingSet_symm D) 0 hLS).trans
      (Nat.cast_le.mpr hL_len)⟩

/-- **Theorem 3.6 (connectivity equivalence)**: for a finite
commutative ring `R` and a finite set `D` of principal ideals, `gcdGraphOfIdeals D` is
connected iff `(⨆ I ∈ D, I) = ⊤` and `gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)`
is connected. -/
theorem connected_gcdGraphOfIdeals_iff {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal) :
    (gcdGraphOfIdeals D).Connected ↔
      (⨆ I ∈ D, I) = ⊤ ∧
        (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).Connected := by
  refine ⟨fun hconn ↦ ⟨biSup_eq_top_of_connected_gcdGraphOfIdeals hconn,
    connected_gcdGraphOfIdeals_quotient (f2FinQuotientHom_surjective R) hconn⟩, ?_⟩
  rintro ⟨hspan, hquot⟩
  rw [gcdGraphOfIdeals_def]
  exact cayleyGraph_connected_of_forall_reachable_zero (gcdGeneratingSet_symm D) fun a ↦
    (reachable_and_edist_le_of_f2Quotient hprin hspan hquot a).1

/-- **Theorem 3.6 (diameter lower bound)**: if `gcdGraphOfIdeals D` is connected over a finite
commutative ring `R`, then `minSpanningIdealCard D ≤ (gcdGraphOfIdeals D).diam`. -/
theorem minSpanningIdealCard_le_diam_gcdGraphOfIdeals {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} (hconn : (gcdGraphOfIdeals D).Connected) :
    minSpanningIdealCard D ≤ (gcdGraphOfIdeals D).diam := by
  classical
  have hediam : (gcdGraphOfIdeals D).ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 0 1
  obtain ⟨l, hlS, hlen, h1⟩ := exists_list_sum_of_gcdGraph_walk p
  rw [zero_add] at h1
  let D₀ : Finset (Ideal R) := l.toFinset.image (fun s ↦ Ideal.span {s})
  have hD₀_sub : D₀ ⊆ D := by
    intro I hI
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hI
    exact hlS s (List.mem_toFinset.mp hs)
  have hD₀_span : (⨆ I ∈ D₀, I) = ⊤ := by
    rw [Ideal.eq_top_iff_one, h1]
    have hmem : ∀ {m : List R}, (∀ s ∈ m, s ∈ l) → m.sum ∈ ⨆ I ∈ D₀, I := by
      intro m hm
      induction m with
      | nil => exact Submodule.zero_mem _
      | cons s t ih =>
        rw [List.sum_cons]
        refine Submodule.add_mem _ ?_ (ih fun u hu ↦ hm u (List.mem_cons_of_mem s hu))
        have hsD₀ : Ideal.span {s} ∈ D₀ :=
          Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hm s List.mem_cons_self))
        exact Submodule.mem_iSup_of_mem _
          (Submodule.mem_iSup_of_mem hsD₀ (Ideal.mem_span_singleton_self s))
    exact hmem fun _ hs ↦ hs
  calc
    minSpanningIdealCard D ≤ D₀.card := minSpanningIdealCard_le_of_subset hD₀_sub hD₀_span
    _ ≤ l.toFinset.card := Finset.card_image_le
    _ ≤ l.length := List.toFinset_card_le l
    _ = (gcdGraphOfIdeals D).dist 0 1 := hlen.trans hp
    _ ≤ (gcdGraphOfIdeals D).diam := SimpleGraph.dist_le_diam hediam

/-- **Theorem 3.6 (diameter upper bound)**: if `(⨆ I ∈ D, I) = ⊤` and the `𝔽₂`-quotient
gcd-graph is connected, then
`(gcdGraphOfIdeals D).diam ≤ 2 * minSpanningIdealCard D + (gcdGraphOfIdeals D').diam`. -/
theorem diam_gcdGraphOfIdeals_le {R : Type*} [CommRing R] [Finite R] {D : Finset (Ideal R)}
    (hprin : ∀ I ∈ D, I.IsPrincipal) (hspan : (⨆ I ∈ D, I) = ⊤)
    (hquot : (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).Connected) :
    (gcdGraphOfIdeals D).diam ≤
      2 * minSpanningIdealCard D +
        (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).diam := by
  have hediam :
      (gcdGraphOfIdeals D).ediam ≤
        (2 * minSpanningIdealCard D +
          (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).diam : ℕ) := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [gcdGraphOfIdeals_def, cayleyGraph_edist_eq_zero_sub]
    exact (reachable_and_edist_le_of_f2Quotient hprin hspan hquot (v - u)).2
  exact ENat.toNat_le_toNat hediam (ENat.natCast_ne_top _)

/-- Reachability in `gcdGraphOfIdeals D` descends along `f2FinQuotientHom R`. -/
theorem reachable_f2Quotient_of_reachable {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} {x y : R} (h : (gcdGraphOfIdeals D).Reachable x y) :
    (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).Reachable
      (f2FinQuotientHom R x) (f2FinQuotientHom R y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u w z hadj q ih =>
    rcases adj_quotient_of_adj (f2FinQuotientHom R) hadj with heq | hadj'
    · exact heq ▸ ih
    · exact hadj'.reachable.trans ih

/-- **Remark 3.7**: when `(⨆ I ∈ D, I) = ⊤` and `D` consists of principal ideals over a finite
commutative ring `R`, `f2FinQuotientHom R` induces a bijection between the connected components
of `gcdGraphOfIdeals D` and `gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)`. -/
noncomputable def connectedComponentEquiv_f2Quotient {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal) (hspan : (⨆ I ∈ D, I) = ⊤) :
    (gcdGraphOfIdeals D).ConnectedComponent ≃
      (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).ConnectedComponent where
  toFun :=
    SimpleGraph.ConnectedComponent.lift
      (fun x ↦ (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).connectedComponentMk
        (f2FinQuotientHom R x))
      fun _ _ p _ ↦
        SimpleGraph.ConnectedComponent.eq.mpr (reachable_f2Quotient_of_reachable p.reachable)
  invFun :=
    SimpleGraph.ConnectedComponent.lift
      (fun y' ↦ (gcdGraphOfIdeals D).connectedComponentMk
        (Function.surjInv (f2FinQuotientHom_surjective R) y'))
      fun x' y' p' _ ↦ SimpleGraph.ConnectedComponent.eq.mpr (by
        let Φ := f2FinQuotientHom R
        let G' := gcdGraphOfIdeals (quotientIdealSet Φ D)
        let x := Function.surjInv (f2FinQuotientHom_surjective R) x'
        let y := Function.surjInv (f2FinQuotientHom_surjective R) y'
        have hx : Φ x = x' := Function.surjInv_eq (f2FinQuotientHom_surjective R) x'
        have hy : Φ y = y' := Function.surjInv_eq (f2FinQuotientHom_surjective R) y'
        have hreach0' : G'.Reachable 0 (Φ (y - x)) := by
          have hed : G'.edist 0 (Φ (y - x)) ≠ ⊤ := by
            have heq : G'.edist 0 (Φ (y - x)) = G'.edist x' y' := by
              dsimp [G']
              rw [map_sub, gcdGraphOfIdeals_def, ← cayleyGraph_edist_eq_zero_sub,
                ← gcdGraphOfIdeals_def, hx, hy]
            rw [heq]
            exact SimpleGraph.edist_ne_top_iff_reachable.mpr p'.reachable
          exact SimpleGraph.reachable_of_edist_ne_top hed
        obtain ⟨l', hl'S, _, hΦyx⟩ := exists_list_sum_of_gcdGraph_walk hreach0'.some
        rw [zero_add] at hΦyx
        obtain ⟨l₁, hl₁S, _, hΦl₁⟩ := exists_list_lift_f2Quotient_sum hprin hl'S
        have hb_ker : (y - x) - l₁.sum ∈ RingHom.ker Φ := by
          rw [RingHom.mem_ker, map_sub, hΦl₁, ← hΦyx, sub_self]
        obtain ⟨l₂, hl₂S, _, hb_sum⟩ := exists_list_ker_f2Quotient_sum hprin hspan hb_ker
        have hLS : ∀ s ∈ l₁ ++ l₂, s ∈ gcdGeneratingSet D := fun s hs ↦
          (List.mem_append.mp hs).elim (hl₁S s) (hl₂S s)
        have hyx : y = x + (l₁ ++ l₂).sum := by
          have hyx0 : y - x = (l₁ ++ l₂).sum := by rw [List.sum_append, ← hb_sum, add_sub_cancel]
          rw [← hyx0, add_sub_cancel]
        change (gcdGraphOfIdeals D).Reachable x y
        rw [hyx, gcdGraphOfIdeals_def]
        exact cayleyGraph_reachable_add_list_sum (gcdGeneratingSet_symm D) x hLS)
  left_inv c := by
    refine SimpleGraph.ConnectedComponent.ind (fun x ↦ ?_) c
    rw [SimpleGraph.ConnectedComponent.lift_mk, SimpleGraph.ConnectedComponent.lift_mk]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    let Φ := f2FinQuotientHom R
    let y := Function.surjInv (f2FinQuotientHom_surjective R) (Φ x)
    have hy : Φ y = Φ x := Function.surjInv_eq (f2FinQuotientHom_surjective R) (Φ x)
    obtain ⟨l₂, hl₂S, _, hb_sum⟩ := exists_list_ker_f2Quotient_sum hprin hspan
      (show x - y ∈ RingHom.ker Φ by rw [RingHom.mem_ker, map_sub, hy, sub_self])
    have hx_eq : x = y + l₂.sum := by rw [← hb_sum, add_sub_cancel]
    change (gcdGraphOfIdeals D).Reachable y x
    rw [hx_eq, gcdGraphOfIdeals_def]
    exact cayleyGraph_reachable_add_list_sum (gcdGeneratingSet_symm D) y hl₂S
  right_inv c' := by
    refine SimpleGraph.ConnectedComponent.ind (fun y' ↦ ?_) c'
    rw [SimpleGraph.ConnectedComponent.lift_mk]
    exact congrArg
      (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).connectedComponentMk
      (Function.surjInv_eq (f2FinQuotientHom_surjective R) y')

private lemma f2Quotient_subsingleton_or_eq_top {R : Type*} [CommRing R] [Finite R]
    (hr : f2FactorCount R ≤ 1) {D : Finset (Ideal R)} (hspan : (⨆ I ∈ D, I) = ⊤) :
    Subsingleton (Fin (f2FactorCount R) → ZMod 2) ∨
      (Nontrivial (Fin (f2FactorCount R) → ZMod 2) ∧
        gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D) = ⊤) := by
  let Φ := f2FinQuotientHom R
  let R' := Fin (f2FactorCount R) → ZMod 2
  let D' := quotientIdealSet Φ D
  rcases subsingleton_or_nontrivial R' with hsub | hnt
  · exact Or.inl hsub
  · refine Or.inr ⟨hnt, ?_⟩
    have hr1 : f2FactorCount R = 1 := by
      by_contra hne1
      have hr0 : f2FactorCount R = 0 := by omega
      exact not_subsingleton_iff_nontrivial.mpr hnt
        ⟨fun f g ↦ funext fun i ↦ Fin.elim0 (hr0 ▸ i)⟩
    have hD'ne : D'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hmap0 : ∀ I ∈ D, Ideal.map Φ I = ⊥ := fun I hI ↦ by
        by_contra hne
        have hmem : Ideal.map Φ I ∈ D' := (mem_quotientIdealSet Φ D _).mpr ⟨hne, I, hI, rfl⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
      have htop : (⊤ : Ideal R') = ⊥ := by
        rw [← Ideal.map_top Φ, ← hspan]
        simp_rw [Ideal.map_iSup]
        exact iSup_eq_bot.mpr fun I ↦ iSup_eq_bot.mpr fun hI ↦ hmap0 I hI
      exact one_ne_zero ((Ideal.eq_top_iff_one _).mp htop.symm)
    obtain ⟨J, hJ⟩ := hD'ne
    have hJne : J ≠ ⊥ := ((mem_quotientIdealSet Φ D J).mp hJ).1
    have hJ1 : (1 : R') ∈ J := by
      obtain ⟨z, hzJ, hz0⟩ := (Submodule.ne_bot_iff J).mp hJne
      have hzu : IsUnit z := Pi.isUnit_iff.mpr fun i ↦ by
        have hi0 : z i ≠ 0 := fun hzi ↦ hz0 (funext fun j ↦ by
          have hij : j = i := Fin.ext (by omega)
          rw [hij, hzi, Pi.zero_apply])
        rw [zmod2_eq_one_of_ne_zero hi0]
        exact isUnit_one
      exact J.eq_top_of_isUnit_mem hzJ hzu ▸ Submodule.mem_top
    have h1D' : Ideal.span {(1 : R')} ∈ D' := by
      have hJtop : J = ⊤ := (Ideal.eq_top_iff_one J).mpr hJ1
      rwa [Ideal.span_singleton_one, ← hJtop]
    ext u v
    rw [gcdGraphOfIdeals_adj', SimpleGraph.top_adj]
    refine ⟨And.left, fun huv ↦ ⟨huv, ?_⟩⟩
    have huv1 : u - v = 1 := by
      ext i
      have hi : u i ≠ v i := fun h ↦ huv (funext fun j ↦ by
        have hji : j = i := Fin.ext (by omega)
        rw [hji, h])
      change u i - v i = 1
      by_cases hu0 : u i = 0 <;> by_cases hv0 : v i = 0
      · exact absurd (hu0.trans hv0.symm) hi
      · simp [hu0, zmod2_eq_one_of_ne_zero hv0]
      · simp [zmod2_eq_one_of_ne_zero hu0, hv0]
      · exact absurd ((zmod2_eq_one_of_ne_zero hu0).trans (zmod2_eq_one_of_ne_zero hv0).symm) hi
    rwa [huv1]

/-- **Corollary 3.9 (connectivity when `f2FactorCount R ≤ 1`)**: when `R` has at most one maximal
ideal with residue field `𝔽₂` and `D` consists of principal ideals, `gcdGraphOfIdeals D` is
connected iff `(⨆ I ∈ D, I) = ⊤`. -/
theorem connected_gcdGraphOfIdeals_of_f2FactorCount_le_one {R : Type*} [CommRing R] [Finite R]
    (hr : f2FactorCount R ≤ 1) {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal) :
    (gcdGraphOfIdeals D).Connected ↔ (⨆ I ∈ D, I) = ⊤ := by
  rw [connected_gcdGraphOfIdeals_iff hprin]
  refine ⟨And.left, fun hspan ↦ ⟨hspan, ?_⟩⟩
  rcases f2Quotient_subsingleton_or_eq_top hr hspan with hsub | ⟨_, htop⟩
  · exact SimpleGraph.Connected.of_subsingleton
  · rw [htop]
    exact SimpleGraph.connected_top

/-- **Corollary 3.9 (diameter bound when `f2FactorCount R ≤ 1`)**: when `R` has at most one
maximal ideal with residue field `𝔽₂`, `D` consists of principal ideals, and
`(⨆ I ∈ D, I) = ⊤`, `(gcdGraphOfIdeals D).diam ≤ 2 * minSpanningIdealCard D + 1`. -/
theorem diam_gcdGraphOfIdeals_le_two_mul_add_one_of_f2FactorCount_le_one {R : Type*} [CommRing R]
    [Finite R] (hr : f2FactorCount R ≤ 1) {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal)
    (hspan : (⨆ I ∈ D, I) = ⊤) :
    (gcdGraphOfIdeals D).diam ≤ 2 * minSpanningIdealCard D + 1 := by
  have hconn : (gcdGraphOfIdeals D).Connected :=
    (connected_gcdGraphOfIdeals_of_f2FactorCount_le_one hr hprin).mpr hspan
  have hquot : (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).Connected :=
    ((connected_gcdGraphOfIdeals_iff hprin).mp hconn).2
  have hdiam' : (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).diam ≤ 1 := by
    rcases f2Quotient_subsingleton_or_eq_top hr hspan with hsub | ⟨_, htop⟩
    · have h0 : (gcdGraphOfIdeals (quotientIdealSet (f2FinQuotientHom R) D)).diam = 0 := by
        simp [hsub]
      omega
    · rw [htop, SimpleGraph.diam_top]
  exact (diam_gcdGraphOfIdeals_le hprin hspan hquot).trans (Nat.add_le_add_left hdiam' _)

/-- **Remark 3.2 (`diam(G_R) ≤ 3`)**: if `unitaryCayleyGraph R` is connected over a finite
commutative ring `R`, then `(unitaryCayleyGraph R).diam ≤ 3`. -/
theorem diam_unitaryCayleyGraph_le_three {R : Type*} [CommRing R] [Finite R]
    (hGR : (unitaryCayleyGraph R).Connected) :
    (unitaryCayleyGraph R).diam ≤ 3 := by
  have heq : unitaryCayleyGraph R = gcdGraphOfIdeals {(⊤ : Ideal R)} := by
    ext u v
    rw [unitaryCayleyGraph_adj, gcdGraphOfIdeals_adj']
    simp [Ideal.span_singleton_eq_top]
  rw [heq] at hGR ⊢
  have hprin : ∀ I ∈ ({(⊤ : Ideal R)} : Finset (Ideal R)), I.IsPrincipal := fun I hI ↦ by
    rw [Finset.mem_singleton] at hI
    subst hI
    exact ⟨1, Ideal.span_singleton_one.symm⟩
  have hspan : (⨆ I ∈ ({(⊤ : Ideal R)} : Finset (Ideal R)), I) = ⊤ := by simp
  have hr : f2FactorCount R ≤ 1 := by
    by_contra hgt
    have hr2 : 2 ≤ f2FactorCount R := by omega
    let D' := quotientIdealSet (f2FinQuotientHom R) {(⊤ : Ideal R)}
    have hquot : (gcdGraphOfIdeals D').Connected :=
      ((connected_gcdGraphOfIdeals_iff hprin).mp hGR).2
    let i0 : Fin (f2FactorCount R) := ⟨0, by omega⟩
    let i1 : Fin (f2FactorCount R) := ⟨1, by omega⟩
    let v : Fin (f2FactorCount R) → ZMod 2 := Pi.single i0 1
    obtain ⟨p⟩ := hquot 0 v
    obtain ⟨l, hlS, _, hv⟩ := exists_list_sum_of_gcdGraph_walk p
    rw [zero_add] at hv
    have hl1 : ∀ s ∈ l, s = 0 ∨ s = 1 := fun s hs ↦ by
      have hs' := hlS s hs
      rw [mem_gcdGeneratingSet, mem_quotientIdealSet] at hs'
      obtain ⟨_, I, hI, hmap⟩ := hs'
      rw [Finset.mem_singleton] at hI
      subst hI
      rw [Ideal.map_top, eq_comm, Ideal.span_singleton_eq_top, Pi.isUnit_iff] at hmap
      refine Or.inr (funext fun i ↦ ?_)
      have hi := hmap i
      exact by_cases (fun h0 ↦ absurd h0 (by intro h; simp [h] at hi)) zmod2_eq_one_of_ne_zero
    have hv01 : ∀ m : List (Fin (f2FactorCount R) → ZMod 2),
        (∀ s ∈ m, s = 0 ∨ s = 1) → m.sum = 0 ∨ m.sum = 1 := fun m hm ↦ by
      induction m with
      | nil => exact Or.inl rfl
      | cons a t ih =>
        rw [List.sum_cons]
        rcases hm a List.mem_cons_self with rfl | rfl <;>
          rcases ih (fun u hu ↦ hm u (List.mem_cons_of_mem _ hu)) with hsum | hsum
        · exact Or.inl (by simp [hsum])
        · exact Or.inr (by simp [hsum])
        · exact Or.inr (by simp [hsum])
        · exact Or.inl (funext fun i ↦ by simp only [Pi.add_apply, Pi.one_apply, hsum,
            one_add_one_eq_two, Pi.zero_apply]; rfl)
    have hv01' := hv01 l hl1
    rw [← hv] at hv01'
    rcases hv01' with hv0 | hv1
    · have h0 := congrFun hv0 i0
      simp only [v, Pi.single_eq_same, Pi.zero_apply] at h0
      exact one_ne_zero h0
    · have h1 := congrFun hv1 i1
      have hi01 : i1 ≠ i0 := by simp [Fin.ext_iff, i0, i1]
      simp only [v, Pi.single_eq_of_ne hi01, Pi.one_apply] at h1
      exact zero_ne_one h1
  have ht : minSpanningIdealCard {(⊤ : Ideal R)} ≤ 1 := minSpanningIdealCard_le_card hspan
  exact (diam_gcdGraphOfIdeals_le_two_mul_add_one_of_f2FactorCount_le_one hr hprin hspan).trans
    (by omega)

/-- **Remark 3.2 (`diam(G_R(D)) ≤ 3 |D|`)**: when `unitaryCayleyGraph R` is connected over a
finite commutative ring `R`, `D` consists of principal ideals, and `(⨆ I ∈ D, I) = ⊤`,
`(gcdGraphOfIdeals D).diam ≤ 3 * D.card`. -/
theorem diam_gcdGraphOfIdeals_le_three_mul_card {R : Type*} [CommRing R] [Finite R]
    {D : Finset (Ideal R)} (hprin : ∀ I ∈ D, I.IsPrincipal)
    (hGR : (unitaryCayleyGraph R).Connected) (hspan : (⨆ I ∈ D, I) = ⊤) :
    (gcdGraphOfIdeals D).diam ≤ 3 * D.card := by
  calc
    (gcdGraphOfIdeals D).diam ≤ D.card * (unitaryCayleyGraph R).diam :=
      diam_gcdGraphOfIdeals_le_card_mul_diam_unitaryCayleyGraph hprin hGR hspan
    _ ≤ D.card * 3 := Nat.mul_le_mul_left D.card (diam_unitaryCayleyGraph_le_three hGR)
    _ = 3 * D.card := Nat.mul_comm _ _

private lemma adjoinRoot_X_sq_decomp (r : AdjoinRoot (Polynomial.X ^ 2 : Polynomial (ZMod 3))) :
    ∃ c₀ c₁ : ZMod 3,
      r = AdjoinRoot.of _ c₀ + AdjoinRoot.of _ c₁ * AdjoinRoot.root _ := by
  let f : Polynomial (ZMod 3) := Polynomial.X ^ 2
  have hα2 : (AdjoinRoot.root f) ^ 2 = 0 := by
    change AdjoinRoot.mk f f = 0
    exact AdjoinRoot.mk_self
  refine AdjoinRoot.induction_on (f := f) r fun p ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨a₀, a₁, ha⟩ := ihp
    obtain ⟨b₀, b₁, hb⟩ := ihq
    refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
    rw [map_add, ha, hb, map_add, map_add]
    ring
  | monomial n c =>
    rcases n with _ | _ | n
    · refine ⟨c, 0, ?_⟩
      rw [Polynomial.monomial_zero_left, map_zero, zero_mul, add_zero]
      rfl
    · refine ⟨0, c, ?_⟩
      rw [map_zero, zero_add, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul]
      exact (zero_add _).symm
    · refine ⟨0, 0, ?_⟩
      have hpow : AdjoinRoot.mk f (Polynomial.monomial (n + 2) c) = 0 := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, pow_add]
        change AdjoinRoot.of f c * ((AdjoinRoot.root f) ^ n * (AdjoinRoot.root f) ^ 2) = 0
        rw [hα2, mul_zero, mul_zero]
      rw [hpow, map_zero, zero_mul, add_zero]

/-- **Remark 3.8 / Figure 1 (sharpness witness)**: for `R = (𝔽₃[x]/(x²)) × 𝔽₂` and
`D = {R(1, 1), R(x, 0)}`, `minSpanningIdealCard D = 1` and `(gcdGraphOfIdeals D).diam = 3`,
showing sharpness of the upper bound `2t + 1 = 3`. -/
theorem sharpness_witness_F3x2_prod_F2 :
    let f : Polynomial (ZMod 3) := Polynomial.X ^ 2
    let R₀ := AdjoinRoot f
    let R := R₀ × ZMod 2
    let D : Finset (Ideal R) :=
      {Ideal.span {((1 : R₀), (1 : ZMod 2))}, Ideal.span {(AdjoinRoot.root f, (0 : ZMod 2))}}
    minSpanningIdealCard D = 1 ∧ (gcdGraphOfIdeals D).diam = 3 := by
  intro f R₀ R D
  let α : R₀ := AdjoinRoot.root f
  have hα2 : α ^ 2 = 0 := by
    change AdjoinRoot.mk f f = 0
    exact AdjoinRoot.mk_self
  have heval0 : f.eval₂ (RingHom.id (ZMod 3)) (0 : ZMod 3) = 0 := by simp [f]
  let π₀ : R₀ →+* ZMod 3 := AdjoinRoot.lift (RingHom.id (ZMod 3)) 0 heval0
  have hπ₀_of : ∀ c : ZMod 3, π₀ (AdjoinRoot.of f c) = c := fun _ ↦ AdjoinRoot.lift_of heval0
  have hπ₀_root : π₀ α = 0 := AdjoinRoot.lift_root heval0
  have hunitR₀ : ∀ r : R₀, IsUnit r ↔ π₀ r ≠ 0 := by
    intro r
    obtain ⟨c₀, c₁, rfl⟩ := adjoinRoot_X_sq_decomp r
    rw [map_add, map_mul, hπ₀_of, hπ₀_root, mul_zero, add_zero]
    have h01R₀ : (0 : R₀) ≠ 1 := fun h01 ↦
      (by decide : (0 : ZMod 3) ≠ 1) (by simpa [hπ₀_of] using congrArg π₀ h01)
    have : Nontrivial R₀ := ⟨⟨0, 1, h01R₀⟩⟩
    refine ⟨fun hu hc0 ↦ ?_, fun hc0 ↦ ?_⟩
    · subst hc0
      have hnil : IsNilpotent (AdjoinRoot.of f 0 + AdjoinRoot.of f c₁ * α) :=
        ⟨2, by simp only [map_zero, zero_add, mul_pow, hα2, mul_zero]⟩
      exact hnil.not_isUnit hu
    · have hc₀1 : c₀ * c₀ = 1 := by
        rcases c₀ with ⟨_ | _ | _ | c, hc⟩ <;>
          first | exact absurd rfl hc0 | rfl |
            exact absurd hc (Nat.not_lt_of_le (Nat.le_add_left 3 c))
      let inv : R₀ := AdjoinRoot.of f c₀ - AdjoinRoot.of f (c₀ ^ 2 * c₁) * α
      have hmid : c₁ * c₀ - c₀ * (c₀ ^ 2 * c₁) = 0 := by
        calc
          c₁ * c₀ - c₀ * (c₀ ^ 2 * c₁) = c₁ * c₀ - (c₀ * c₀) * c₀ * c₁ := by ring
          _ = c₁ * c₀ - 1 * c₀ * c₁ := by rw [hc₀1]
          _ = 0 := by ring
      have hmul : (AdjoinRoot.of f c₀ + AdjoinRoot.of f c₁ * α) * inv = 1 := by
        calc
          (AdjoinRoot.of f c₀ + AdjoinRoot.of f c₁ * α) * inv
              = AdjoinRoot.of f (c₀ * c₀) + AdjoinRoot.of f (c₁ * c₀ - c₀ * (c₀ ^ 2 * c₁)) * α -
                  AdjoinRoot.of f (c₁ * (c₀ ^ 2 * c₁)) * α ^ 2 := by
                simp only [inv, map_mul, map_sub]; ring
          _ = 1 := by
                rw [hc₀1, hmid, hα2, map_one, map_zero, zero_mul, add_zero, mul_zero, sub_zero]
      exact ⟨⟨_, inv, hmul, (mul_comm _ _).trans hmul⟩, rfl⟩
  have hfinR₀ : Finite R₀ :=
    Finite.of_surjective (fun p : ZMod 3 × ZMod 3 ↦ AdjoinRoot.of f p.1 + AdjoinRoot.of f p.2 * α)
      fun r ↦ let ⟨c₀, c₁, hc⟩ := adjoinRoot_X_sq_decomp r; ⟨(c₀, c₁), hc.symm⟩
  have hspan : (⨆ I ∈ D, I) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : Ideal.span {((1 : R₀), (1 : ZMod 2))} ∈ D := by simp [D]
    exact Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem h1 (Ideal.mem_span_singleton_self _))
  have ht : minSpanningIdealCard D = 1 := by
    have hle : minSpanningIdealCard D ≤ 1 :=
      minSpanningIdealCard_le_of_subset (D₀ := {Ideal.span {((1 : R₀), (1 : ZMod 2))}})
        (by simp [D]) (by simp [show ((1 : R₀), (1 : ZMod 2)) = (1 : R) from rfl])
    have hne0 : minSpanningIdealCard D ≠ 0 := by
      intro h0
      obtain ⟨D₀, _, hcard0, hspan0⟩ := exists_subset_spanning_eq_minSpanningIdealCard hspan
      rw [h0, Finset.card_eq_zero] at hcard0
      subst hcard0
      simp only [Finset.notMem_empty, iSup_false, iSup_bot] at hspan0
      exact one_ne_zero ((Ideal.eq_top_iff_one ⊥).mp hspan0)
    omega
  have hprin : ∀ I ∈ D, I.IsPrincipal := by
    intro I hI
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact ⟨((1 : R₀), (1 : ZMod 2)), rfl⟩
    · exact ⟨(α, (0 : ZMod 2)), rfl⟩
  have hr : f2FactorCount R ≤ 1 := by
    have huniq : Subsingleton (F2MaximalSpectrum R) := by
      refine ⟨fun I J ↦ Subtype.ext (MaximalSpectrum.ext ?_)⟩
      have hmem2 : ∀ K : F2MaximalSpectrum R,
          K.1.asIdeal = RingHom.ker (RingHom.snd R₀ (ZMod 2)) := by
        intro K
        have hprime : K.1.asIdeal.IsPrime := K.1.isMaximal.isPrime
        have hmul0 : ((1 : R₀), (0 : ZMod 2)) * ((0 : R₀), (1 : ZMod 2)) ∈ K.1.asIdeal := by
          have h0 : ((1 : R₀), (0 : ZMod 2)) * ((0 : R₀), (1 : ZMod 2)) = 0 := by ext <;> simp
          exact h0 ▸ K.1.asIdeal.zero_mem
        rcases hprime.mem_or_mem hmul0 with h10 | h01
        · refine le_antisymm ?_ ?_
          · intro x hx
            rw [RingHom.mem_ker]
            change x.2 = 0
            by_contra hx2
            have hx2_1 : x.2 = 1 := zmod2_eq_one_of_ne_zero hx2
            have h01_mem : ((0 : R₀), (1 : ZMod 2)) ∈ K.1.asIdeal := by
              have heq : ((0 : R₀), (1 : ZMod 2)) = x - ((x.1, 0) * ((1 : R₀), (0 : ZMod 2))) :=
                Prod.ext
                  (show (0 : R₀) = x.1 - x.1 * 1 by rw [mul_one, sub_self])
                  (show (1 : ZMod 2) = x.2 - 0 * 0 by simp [hx2_1])
              rw [heq]
              exact K.1.asIdeal.sub_mem hx (K.1.asIdeal.mul_mem_left _ h10)
            have h1_mem : (1 : R) ∈ K.1.asIdeal := by
              have : (1 : R) = ((1 : R₀), (0 : ZMod 2)) + ((0 : R₀), (1 : ZMod 2)) :=
                Prod.ext (add_zero 1).symm (zero_add 1).symm
              rw [this]
              exact K.1.asIdeal.add_mem h10 h01_mem
            exact K.1.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
          · intro x hx
            rw [RingHom.mem_ker] at hx
            change x.2 = 0 at hx
            have hx_eq : x = (x.1, 0) * ((1 : R₀), (0 : ZMod 2)) :=
              Prod.ext (mul_one x.1).symm (show x.2 = 0 * 0 by simp [hx])
            rw [hx_eq]
            exact K.1.asIdeal.mul_mem_left _ h10
        · exfalso
          have hα_mem : (α, (0 : ZMod 2)) ∈ K.1.asIdeal :=
            hprime.mem_of_pow_mem 2 (by
              have : (α, (0 : ZMod 2)) ^ 2 = 0 := by ext <;> simp [hα2]
              exact this ▸ K.1.asIdeal.zero_mem)
          let ψ : R →+* ZMod 3 := π₀.comp (RingHom.fst R₀ (ZMod 2))
          have hψ_surj : Function.Surjective ψ := fun c ↦ ⟨(AdjoinRoot.of f c, 0), hπ₀_of c⟩
          have hker_le : RingHom.ker ψ ≤ K.1.asIdeal := by
            intro x hx
            rw [RingHom.mem_ker] at hx
            change π₀ x.1 = 0 at hx
            obtain ⟨c₀, c₁, hx1⟩ := adjoinRoot_X_sq_decomp x.1
            rw [hx1, map_add, map_mul, hπ₀_of, hπ₀_root, mul_zero, add_zero] at hx
            subst hx
            have hx_eq : x = (AdjoinRoot.of f c₁, 0) * (α, (0 : ZMod 2)) +
                (0, x.2) * ((0 : R₀), (1 : ZMod 2)) :=
              Prod.ext
                (show x.1 = AdjoinRoot.of f c₁ * α + 0 * 0 by
                  rw [hx1, map_zero, zero_add, mul_zero, add_zero])
                (show x.2 = 0 + x.2 * 1 by simp)
            rw [hx_eq]
            exact K.1.asIdeal.add_mem (K.1.asIdeal.mul_mem_left _ hα_mem)
              (K.1.asIdeal.mul_mem_left _ h01)
          have hK_eq : K.1.asIdeal = RingHom.ker ψ :=
            ((RingHom.ker_isMaximal_of_surjective ψ hψ_surj).eq_of_le
              K.1.isMaximal.ne_top hker_le).symm
          let φ : (R ⧸ K.1.asIdeal) ≃+* ZMod 3 :=
            (Ideal.quotEquivOfEq hK_eq).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
          let : Fact (Nat.Prime 3) := ⟨by decide⟩
          have hcard3 : Nat.card (R ⧸ K.1.asIdeal) = 3 := by
            rw [Nat.card_congr φ.toEquiv, Nat.card_zmod]
          have hcard2 := K.2
          omega
      rw [hmem2 I, hmem2 J]
    rw [f2FactorCount, Finite.card_le_one_iff_subsingleton]
    exact huniq
  have hdiam_le : (gcdGraphOfIdeals D).diam ≤ 3 := by
    calc
      (gcdGraphOfIdeals D).diam ≤ 2 * minSpanningIdealCard D + 1 :=
        diam_gcdGraphOfIdeals_le_two_mul_add_one_of_f2FactorCount_le_one hr hprin hspan
      _ = 3 := by omega
  have hgen_rel : ∀ s ∈ gcdGeneratingSet D, s.2 = 1 ↔ π₀ s.1 ≠ 0 := by
    intro s hs
    rw [mem_gcdGeneratingSet] at hs
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hs1 | hs2
    · have h11 : ((1 : R₀), (1 : ZMod 2)) = (1 : R) := rfl
      rw [h11, Ideal.span_singleton_one, Ideal.span_singleton_eq_top, Prod.isUnit_iff,
        hunitR₀] at hs1
      refine ⟨fun _ ↦ hs1.1, fun _ ↦ ?_⟩
      exact by_cases (fun h0 ↦ absurd h0 (by intro h; have := hs1.2; simp [h] at this))
        zmod2_eq_one_of_ne_zero
    · obtain ⟨r, hr_eq⟩ := Ideal.mem_span_singleton'.mp (hs2 ▸ Ideal.mem_span_singleton_self s)
      have hs1_eq : s.1 = r.1 * α := congrArg Prod.fst hr_eq.symm
      have hs2_eq : s.2 = 0 := (congrArg Prod.snd hr_eq.symm).trans (mul_zero r.2)
      have hπs1 : π₀ s.1 = 0 := by rw [hs1_eq, map_mul, hπ₀_root, mul_zero]
      simp [hs2_eq, hπs1]
  have hdist_ge : 3 ≤ (gcdGraphOfIdeals D).edist (0 : R) ((0 : R₀), (1 : ZMod 2)) := by
    have hconn : (gcdGraphOfIdeals D).Connected :=
      (connected_gcdGraphOfIdeals_of_f2FactorCount_le_one hr hprin).mpr hspan
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist (0 : R) ((0 : R₀), (1 : ZMod 2))
    rw [← hp]
    obtain ⟨l, hlS, hlen, hsum⟩ := exists_list_sum_of_gcdGraph_walk p
    rw [← hlen]
    norm_cast
    rcases l with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, l'⟩⟩⟩
    · exact absurd (congrArg Prod.snd hsum) one_ne_zero
    · simp only [List.sum_cons, List.sum_nil, add_zero, zero_add] at hsum
      have hrel := hgen_rel s₁ (hlS s₁ List.mem_cons_self)
      rw [← hsum] at hrel
      simp at hrel
    · exfalso
      simp only [List.sum_cons, List.sum_nil, add_zero, zero_add] at hsum
      have hrel1 := hgen_rel s₁ (hlS s₁ List.mem_cons_self)
      have hrel2 := hgen_rel s₂ (hlS s₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hsum1 : s₁.1 + s₂.1 = 0 := congrArg Prod.fst hsum.symm
      have hsum2 : s₁.2 + s₂.2 = 1 := congrArg Prod.snd hsum.symm
      have hπsum : π₀ s₁.1 + π₀ s₂.1 = 0 := by rw [← map_add, hsum1, map_zero]
      by_cases hs12 : s₁.2 = 0 <;> by_cases hs22 : s₂.2 = 0
      · simp [hs12, hs22] at hsum2
      · have h10 : π₀ s₁.1 = 0 := by_contra fun hne ↦ by
          have := hrel1.mpr hne; simp [hs12] at this
        rw [h10, zero_add] at hπsum
        exact hrel2.mp (zmod2_eq_one_of_ne_zero hs22) hπsum
      · have h20 : π₀ s₂.1 = 0 := by_contra fun hne ↦ by
          have := hrel2.mpr hne; simp [hs22] at this
        rw [h20, add_zero] at hπsum
        exact hrel1.mp (zmod2_eq_one_of_ne_zero hs12) hπsum
      · simp only [zmod2_eq_one_of_ne_zero hs12, zmod2_eq_one_of_ne_zero hs22] at hsum2
        exact absurd hsum2 (by decide)
    · simp only [List.length_cons]
      omega
  have hdiam_ge : 3 ≤ (gcdGraphOfIdeals D).diam := by
    have hediam : (gcdGraphOfIdeals D).ediam ≠ ⊤ :=
      SimpleGraph.connected_iff_ediam_ne_top.mp
        ((connected_gcdGraphOfIdeals_of_f2FactorCount_le_one hr hprin).mpr hspan)
    exact ENat.toNat_le_toNat (hdist_ge.trans SimpleGraph.edist_le_ediam) hediam
  exact ⟨ht, le_antisymm hdiam_le hdiam_ge⟩

end MainConnectivityAndDiameter

end Papers.arxiv_2503_04086
