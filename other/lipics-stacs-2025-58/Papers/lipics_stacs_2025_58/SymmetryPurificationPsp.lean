module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_stacs_2025_58.Circuits
public import Papers.lipics_stacs_2025_58.DegreeDecreasing
public import Papers.lipics_stacs_2025_58.Hypergraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Symmetry Purification Part 1 (Lemma 14, reduction to `psp(V, C)`)

This file formalizes Lemma 14 of `lipics-stacs-2025-58` (DOI: `10.4230/LIPIcs.STACS.2025.58`):
every symmetric closure `s(G; u)` of an `𝔽_p`-labeled `d`-hypergraph with a maximal fully
symmetric subset `C` of size `|C| > |V| / 2` is equivalent over `{0, 1}^V` to an `𝔽_q`-linear
combination of expressions `s(H; r)` with `H ∈ sp(V, C)` (`d`-bounded).
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section Lemma14Part1

private noncomputable def badEdgesCross {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : LabeledHypergraph p V) (C : Finset V) : Finset (Finset V) :=
  Finset.univ.filter fun e : Finset V ↦
    H.lam e ≠ 0 ∧ (e ∩ C).Nonempty ∧ (e \ C).Nonempty

private theorem isPartiallySymmetryPurified_of_badEdgesCross_empty
    {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : LabeledHypergraph p V} {C : Finset V}
    (hfs : H.IsFullySymmetric C) (hemp : badEdgesCross H C = ∅) :
    IsPartiallySymmetryPurified H C := by
  refine ⟨hfs, fun e he ↦ ?_⟩
  have hnotin : e ∉ badEdgesCross H C := by rw [hemp]; simp
  simp only [badEdgesCross, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotin
  by_cases hC : (e ∩ C).Nonempty
  · left
    have hdiff : ¬ (e \ C).Nonempty := hnotin he hC
    rwa [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff
  · right
    intro v hv heC
    exact hC ⟨v, Finset.mem_inter.2 ⟨hv, heC⟩⟩

theorem perm_mem_iff_of_map_eq {V : Type*}
    {C : Finset V} {π : Equiv.Perm V} (hmap : C.map π.toEmbedding = C) (v : V) :
    π v ∈ C ↔ v ∈ C := by
  have hext := Finset.ext_iff.1 hmap (π v)
  simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hext
  constructor
  · intro h
    obtain ⟨w, hw, hwv⟩ := hext.2 h
    exact (π.injective hwv) ▸ hw
  · intro h
    exact hext.1 ⟨v, h, rfl⟩

private theorem ofFinset_eval {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (hne : ∀ e ∈ E, e.Nonempty) (x : V → Bool) :
    (LabeledHypergraph.ofFinset E : LabeledHypergraph p V).eval x =
      ∑ e ∈ E, LabeledHypergraph.edgeVal e x := by
  classical
  rw [LabeledHypergraph.eval_eq_sum]
  simp_rw [LabeledHypergraph.ofFinset_lam]
  have hterm : ∀ e : Finset V,
      (if ∀ v ∈ e, x v = true then (if e.Nonempty ∧ e ∈ E then (1 : ZMod p) else 0) else 0) =
        if e ∈ E then LabeledHypergraph.edgeVal e x else 0 := by
    intro e
    by_cases heE : e ∈ E
    · simp only [heE, and_true, hne e heE, ite_true, LabeledHypergraph.edgeVal_eq]
      convert rfl
    · simp only [heE, and_false, ite_false, ite_self]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

private theorem lemma_14_psp_step {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) {C : Finset V}
    (hC : G.IsFullySymmetric C)
    (hmax : ∀ D : Finset V, G.IsFullySymmetric D → C ⊆ D → D = C)
    (hbig : Fintype.card V < 2 * C.card) (_hGbd : G.IsBounded d)
    (H : LabeledHypergraph p V) (r : ZMod p)
    (hΓle : G.autGroup ≤ H.autGroup) (hHbd : H.IsBounded d)
    {e : Finset V} (he : e ∈ badEdgesCross H C) :
    ∃ E_H : Expr p q V,
      (∀ γ ∈ G.autGroup, γ • E_H = E_H) ∧
      (∀ x : V → Bool, E_H.eval x = bVal (H.eval x) r) ∧
      (∀ gr ∈ E_H.support, G.autGroup ≤ gr.1.autGroup ∧ gr.1.IsBounded d ∧
        (badEdgesCross gr.1 C).card < (badEdgesCross H C).card) := by
  classical
  have hmem := Finset.mem_filter.1 he
  have hlam : H.lam e ≠ 0 := hmem.2.1
  have heC : (e ∩ C).Nonempty := hmem.2.2.1
  have heCb : (e \ C).Nonempty := hmem.2.2.2
  have he_ne : e.Nonempty := by obtain ⟨v, hv⟩ := heC; exact ⟨v, (Finset.mem_inter.1 hv).1⟩
  have he_bd : e.card ≤ d := by
    by_contra hlt
    push Not at hlt
    exact hlam (hHbd e hlt)
  let γ₀ : ZMod p := H.lam e
  let O : Finset (Finset V) :=
    Finset.univ.filter fun f : Finset V ↦ ∃ γ ∈ G.autGroup, e.map γ.toEmbedding = f
  let P : Finset (Finset V) :=
    Finset.univ.filter fun w : Finset V ↦ ∃ γ ∈ G.autGroup, (e ∩ C).map γ.toEmbedding = w
  let Q : Finset (Finset V) :=
    Finset.univ.filter fun v : Finset V ↦ ∃ γ ∈ G.autGroup, (e \ C).map γ.toEmbedding = v
  have hγ_C : ∀ γ ∈ G.autGroup, C.map γ.toEmbedding = C :=
    fun _ hγ ↦ LabeledHypergraph.mem_map_of_mem_autGroup_of_maximal hC hmax hbig hγ
  have hsym_le : LabeledHypergraph.symSubgroup C ≤ G.autGroup :=
    (LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le G C).1 hC
  have hP_sub : ∀ w ∈ P, w ⊆ C ∧ w.Nonempty ∧ w.card ≤ d := by
    intro w hw
    obtain ⟨γ, hγ, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine ⟨?_, Finset.map_nonempty.2 heC, (Finset.card_map _).trans_le
      ((Finset.card_le_card Finset.inter_subset_left).trans he_bd)⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (perm_mem_iff_of_map_eq (hγ_C γ hγ) y).2 (Finset.mem_inter.1 hy).2
  have hQ_sub : ∀ v ∈ Q, (∀ x ∈ v, x ∉ C) ∧ v.Nonempty ∧ v.card ≤ d := by
    intro v hv
    obtain ⟨γ, hγ, rfl⟩ := (Finset.mem_filter.1 hv).2
    refine ⟨?_, Finset.map_nonempty.2 heCb, (Finset.card_map _).trans_le
      ((Finset.card_le_card Finset.sdiff_subset).trans he_bd)⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    intro hmemC
    exact (Finset.mem_sdiff.1 hy).2 ((perm_mem_iff_of_map_eq (hγ_C γ hγ) y).1 hmemC)
  have hO_ne : ∀ f ∈ O, f.Nonempty ∧ f.card ≤ d := by
    intro f hf
    obtain ⟨γ, _, rfl⟩ := (Finset.mem_filter.1 hf).2
    exact ⟨Finset.map_nonempty.2 he_ne, (Finset.card_map _).trans_le he_bd⟩
  have hO_lam : ∀ f ∈ O, H.lam f = γ₀ := by
    intro f hf
    obtain ⟨γ, hγ, rfl⟩ := (Finset.mem_filter.1 hf).2
    exact (LabeledHypergraph.mem_autGroup_iff_lam.1 (hΓle hγ)) e
  have hPQ_to_O : ∀ w ∈ P, ∀ v ∈ Q, w ∪ v ∈ O := by
    intro w hw v hv
    obtain ⟨γ₁, hγ₁, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨γ₂, hγ₂, rfl⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨π₁C, hπ₁C, π₁R, hπ₁R, hfac₁⟩ :=
      LabeledHypergraph.autGroup_factorization_of_maximal hC hmax hbig hγ₁
    obtain ⟨π₂C, hπ₂C, π₂R, hπ₂R, hfac₂⟩ :=
      LabeledHypergraph.autGroup_factorization_of_maximal hC hmax hbig hγ₂
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, π₁C * π₂R,
      G.autGroup.mul_mem (hsym_le hπ₁C) hπ₂R.1, ?_⟩
    have he_split : e = (e ∩ C) ∪ (e \ C) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    conv_lhs => rw [he_split]
    rw [Finset.map_union]
    congr 1
    · ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyC : y ∈ C := (Finset.mem_inter.1 hy).2
        have hfix1 : π₁R y = y := hπ₁R.2 y (by simp [hyC])
        have hfix2 : π₂R y = y := hπ₂R.2 y (by simp [hyC])
        refine ⟨y, hy, ?_⟩
        rw [hfac₁, Equiv.Perm.mul_apply, hfix1, hfix2]
      · rintro ⟨y, hy, rfl⟩
        have hyC : y ∈ C := (Finset.mem_inter.1 hy).2
        have hfix1 : π₁R y = y := hπ₁R.2 y (by simp [hyC])
        have hfix2 : π₂R y = y := hπ₂R.2 y (by simp [hyC])
        refine ⟨y, hy, ?_⟩
        rw [hfac₁, Equiv.Perm.mul_apply, hfix1, hfix2]
    · ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyCb : y ∉ C := (Finset.mem_sdiff.1 hy).2
        have hmem_map : π₂R y ∉ C := by
          intro hmem
          exact hyCb ((perm_mem_iff_of_map_eq (hγ_C π₂R hπ₂R.1) y).1 hmem)
        have hfix1 : π₁C (π₂R y) = π₂R y := hπ₁C _ hmem_map
        have hfix2 : π₂C (π₂R y) = π₂R y := hπ₂C _ hmem_map
        refine ⟨y, hy, ?_⟩
        rw [hfac₂, Equiv.Perm.mul_apply, hfix1, hfix2]
      · rintro ⟨y, hy, rfl⟩
        have hyCb : y ∉ C := (Finset.mem_sdiff.1 hy).2
        have hmem_map : π₂R y ∉ C := by
          intro hmem
          exact hyCb ((perm_mem_iff_of_map_eq (hγ_C π₂R hπ₂R.1) y).1 hmem)
        have hfix1 : π₁C (π₂R y) = π₂R y := hπ₁C _ hmem_map
        have hfix2 : π₂C (π₂R y) = π₂R y := hπ₂C _ hmem_map
        refine ⟨y, hy, ?_⟩
        rw [hfac₂, Equiv.Perm.mul_apply, hfix1, hfix2]
  have hO_split : ∀ f ∈ O, f ∩ C ∈ P ∧ f \ C ∈ Q ∧ (f ∩ C) ∪ (f \ C) = f := by
    intro f hf
    obtain ⟨γ, hγ, rfl⟩ := (Finset.mem_filter.1 hf).2
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, γ, hγ, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, γ, hγ, ?_⟩, ?_⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy.1, rfl⟩, (perm_mem_iff_of_map_eq (hγ_C γ hγ) y).2 hy.2⟩
      · rintro ⟨⟨y, hy, rfl⟩, hxC⟩
        exact ⟨y, ⟨hy, (perm_mem_iff_of_map_eq (hγ_C γ hγ) y).1 hxC⟩, rfl⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨y, hy.1, rfl⟩, fun hxC ↦ ?_⟩
        exact hy.2 ((perm_mem_iff_of_map_eq (hγ_C γ hγ) y).1 hxC)
      · rintro ⟨⟨y, hy, rfl⟩, hxC⟩
        refine ⟨y, ⟨hy, fun hyC ↦ ?_⟩, rfl⟩
        exact hxC ((perm_mem_iff_of_map_eq (hγ_C γ hγ) y).2 hyC)
    · ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  let z₁ : LabeledHypergraph p V := LabeledHypergraph.ofFinset P
  let z₂ : LabeledHypergraph p V := LabeledHypergraph.ofFinset Q
  let H' : LabeledHypergraph p V := H - ∑ f ∈ O, LabeledHypergraph.single f γ₀
  have hPQ_prod : ∀ x : V → Bool,
      (∑ f ∈ O, LabeledHypergraph.edgeVal (p := p) f x) = z₁.eval x * z₂.eval x := by
    intro x
    rw [ofFinset_eval P (fun w hw ↦ (hP_sub w hw).2.1),
      ofFinset_eval Q (fun v hv ↦ (hQ_sub v hv).2.1)]
    let φ : ↥P × ↥Q → ↥O := fun pq ↦ ⟨pq.1.1 ∪ pq.2.1, hPQ_to_O pq.1.1 pq.1.2 pq.2.1 pq.2.2⟩
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rintro ⟨⟨w₁, hw₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨v₂, hv₂⟩⟩ heq
        have hu : w₁ ∪ v₁ = w₂ ∪ v₂ := congrArg Subtype.val heq
        have hw_eq : w₁ = w₂ := by
          have h1 : (w₁ ∪ v₁) ∩ C = w₁ := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hz, hC⟩ ↦ hz.elim id fun h ↦ absurd hC ((hQ_sub v₁ hv₁).1 z h),
              fun hz ↦ ⟨Or.inl hz, (hP_sub w₁ hw₁).1 hz⟩⟩
          have h2 : (w₂ ∪ v₂) ∩ C = w₂ := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hz, hC⟩ ↦ hz.elim id fun h ↦ absurd hC ((hQ_sub v₂ hv₂).1 z h),
              fun hz ↦ ⟨Or.inl hz, (hP_sub w₂ hw₂).1 hz⟩⟩
          rw [← h1, ← h2, hu]
        have hv_eq : v₁ = v₂ := by
          have h1 : (w₁ ∪ v₁) \ C = v₁ := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨hz, hC⟩ ↦ hz.elim (fun h ↦ absurd ((hP_sub w₁ hw₁).1 h) hC) id,
              fun hz ↦ ⟨Or.inr hz, (hQ_sub v₁ hv₁).1 z hz⟩⟩
          have h2 : (w₂ ∪ v₂) \ C = v₂ := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨hz, hC⟩ ↦ hz.elim (fun h ↦ absurd ((hP_sub w₂ hw₂).1 h) hC) id,
              fun hz ↦ ⟨Or.inr hz, (hQ_sub v₂ hv₂).1 z hz⟩⟩
          rw [← h1, ← h2, hu]
        exact Prod.ext (Subtype.ext hw_eq) (Subtype.ext hv_eq)
      · rintro ⟨f, hf⟩
        obtain ⟨hfC, hfCb, hu⟩ := hO_split f hf
        exact ⟨⟨⟨f ∩ C, hfC⟩, ⟨f \ C, hfCb⟩⟩, Subtype.ext hu⟩
    have hedge_union : ∀ pq : ↥P × ↥Q,
        (LabeledHypergraph.edgeVal (p := p) (pq.1.1 ∪ pq.2.1) x) =
          LabeledHypergraph.edgeVal pq.1.1 x * LabeledHypergraph.edgeVal pq.2.1 x := by
      intro ⟨⟨w, _⟩, ⟨v, _⟩⟩
      simp only [LabeledHypergraph.edgeVal_eq]
      by_cases hw : ∀ a ∈ w, x a = true <;> by_cases hv : ∀ a ∈ v, x a = true
      · rw [ite_eq_left hw, ite_eq_left hv, mul_one, ite_eq_left]
        intro a ha
        rcases Finset.mem_union.1 ha with ha | ha
        · exact hw a ha
        · exact hv a ha
      · rw [ite_eq_left hw, ite_eq_right hv, mul_zero, ite_eq_right]
        intro h; exact hv fun a ha ↦ h a (Finset.mem_union_right _ ha)
      · rw [ite_eq_right hw, zero_mul, ite_eq_right]
        intro h; exact hw fun a ha ↦ h a (Finset.mem_union_left _ ha)
      · rw [ite_eq_right hw, zero_mul, ite_eq_right]
        intro h; exact hw fun a ha ↦ h a (Finset.mem_union_left _ ha)
    calc
      (∑ f ∈ O, LabeledHypergraph.edgeVal (p := p) f x)
          = ∑ f : ↥O, LabeledHypergraph.edgeVal f.1 x := (Finset.sum_coe_sort O fun f ↦
              LabeledHypergraph.edgeVal (p := p) f x).symm
      _ = ∑ pq : ↥P × ↥Q, LabeledHypergraph.edgeVal (φ pq).1 x :=
            (Fintype.sum_bijective φ hφ_bij _ _ fun _ ↦ rfl).symm
      _ = ∑ pq : ↥P × ↥Q,
            LabeledHypergraph.edgeVal pq.1.1 x * LabeledHypergraph.edgeVal pq.2.1 x := by
            refine Finset.sum_congr rfl fun pq _ ↦ hedge_union pq
      _ = (∑ w : ↥P, LabeledHypergraph.edgeVal w.1 x) *
            ∑ v : ↥Q, LabeledHypergraph.edgeVal v.1 x := by
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = (∑ w ∈ P, LabeledHypergraph.edgeVal w x) *
            ∑ v ∈ Q, LabeledHypergraph.edgeVal v x := by
            rw [Finset.sum_coe_sort P (fun w ↦ LabeledHypergraph.edgeVal (p := p) w x),
              Finset.sum_coe_sort Q (fun v ↦ LabeledHypergraph.edgeVal (p := p) v x)]
  have hH_eval : ∀ x : V → Bool, H.eval x = γ₀ * z₁.eval x * z₂.eval x + H'.eval x := by
    intro x
    have hH_eq : H = H' + ∑ f ∈ O, LabeledHypergraph.single f γ₀ := by
      simp only [H', sub_add_cancel]
    calc
      H.eval x = H'.eval x + (∑ f ∈ O, LabeledHypergraph.single (p := p) f γ₀).eval x := by
            conv_lhs => rw [hH_eq, LabeledHypergraph.eval_add]
      _ = H'.eval x + ∑ f ∈ O, γ₀ * LabeledHypergraph.edgeVal (p := p) f x := by
            congr 1
            rw [LabeledHypergraph.eval_finset_sum]
            refine Finset.sum_congr rfl fun f hf ↦ ?_
            rw [LabeledHypergraph.eval_single _ (hO_ne f hf).1]
            simp only [LabeledHypergraph.edgeVal_eq]
            split_ifs <;> ring
      _ = γ₀ * z₁.eval x * z₂.eval x + H'.eval x := by
            rw [← Finset.mul_sum, hPQ_prod x]
            ring
  have hΓ_O : ∀ γ ∈ G.autGroup, ∀ f : Finset V, f.map γ.toEmbedding ∈ O ↔ f ∈ O := by
    intro γ hγ f
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, hσ, hmap⟩
      refine ⟨γ⁻¹ * σ, G.autGroup.mul_mem (G.autGroup.inv_mem hγ) hσ, ?_⟩
      ext v
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hmem : (σ w) ∈ f.map γ.toEmbedding := hmap ▸ Finset.mem_map_of_mem _ hw
        obtain ⟨y, hy, hyw⟩ := Finset.mem_map.1 hmem
        have : y = γ⁻¹ (σ w) := by rw [← hyw]; simp
        exact this ▸ hy
      · intro hv
        have hmem : γ v ∈ e.map σ.toEmbedding := hmap.symm ▸ Finset.mem_map_of_mem _ hv
        obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hmem
        change σ w = γ v at hwv
        exact ⟨w, hw, by rw [hwv]; simp⟩
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨γ * σ, G.autGroup.mul_mem hγ hσ, ?_⟩
      rw [Finset.map_map]
      rfl
  have hz₁_aut : G.autGroup ≤ z₁.autGroup := by
    intro γ hγ
    rw [LabeledHypergraph.mem_autGroup_iff_lam]
    intro f
    simp only [z₁, LabeledHypergraph.ofFinset_lam]
    have hP_iff : f.map γ.toEmbedding ∈ P ↔ f ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, hσ, hmap⟩
        refine ⟨γ⁻¹ * σ, G.autGroup.mul_mem (G.autGroup.inv_mem hγ) hσ, ?_⟩
        ext v
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hm : σ w ∈ f.map γ.toEmbedding := hmap ▸ Finset.mem_map_of_mem _ hw
          obtain ⟨y, hy, hyw⟩ := Finset.mem_map.1 hm
          exact (show y = γ⁻¹ (σ w) by rw [← hyw]; simp) ▸ hy
        · intro hv
          have hm : γ v ∈ (e ∩ C).map σ.toEmbedding := hmap.symm ▸ Finset.mem_map_of_mem _ hv
          obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hm
          change σ w = γ v at hwv
          exact ⟨w, hw, by rw [hwv]; simp⟩
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨γ * σ, G.autGroup.mul_mem hγ hσ, ?_⟩
        rw [Finset.map_map]
        rfl
    have hne_iff : (f.map γ.toEmbedding).Nonempty ↔ f.Nonempty := Finset.map_nonempty
    simp only [hne_iff, hP_iff]
  have hz₂_aut : G.autGroup ≤ z₂.autGroup := by
    intro γ hγ
    rw [LabeledHypergraph.mem_autGroup_iff_lam]
    intro f
    simp only [z₂, LabeledHypergraph.ofFinset_lam]
    have hQ_iff : f.map γ.toEmbedding ∈ Q ↔ f ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, hσ, hmap⟩
        refine ⟨γ⁻¹ * σ, G.autGroup.mul_mem (G.autGroup.inv_mem hγ) hσ, ?_⟩
        ext v
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hm : σ w ∈ f.map γ.toEmbedding := hmap ▸ Finset.mem_map_of_mem _ hw
          obtain ⟨y, hy, hyw⟩ := Finset.mem_map.1 hm
          exact (show y = γ⁻¹ (σ w) by rw [← hyw]; simp) ▸ hy
        · intro hv
          have hm : γ v ∈ (e \ C).map σ.toEmbedding := hmap.symm ▸ Finset.mem_map_of_mem _ hv
          obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hm
          change σ w = γ v at hwv
          exact ⟨w, hw, by rw [hwv]; simp⟩
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨γ * σ, G.autGroup.mul_mem hγ hσ, ?_⟩
        rw [Finset.map_map]
        rfl
    have hne_iff : (f.map γ.toEmbedding).Nonempty ↔ f.Nonempty := Finset.map_nonempty
    simp only [hne_iff, hQ_iff]
  have hH'_aut : G.autGroup ≤ H'.autGroup := by
    intro γ hγ
    rw [LabeledHypergraph.mem_autGroup_iff_lam]
    intro f
    simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
      LabeledHypergraph.single_lam]
    have hH_eq := (LabeledHypergraph.mem_autGroup_iff_lam.1 (hΓle hγ)) f
    have hsum_eq : (∑ g ∈ O, if (f.map γ.toEmbedding).Nonempty ∧ f.map γ.toEmbedding = g
        then γ₀ else 0) =
        ∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0 := by
      let mapO : ↥O → ↥O := fun g ↦ ⟨g.1.map γ.toEmbedding, (hΓ_O γ hγ g.1).2 g.2⟩
      have hmap_inj : Function.Injective mapO := fun g₁ g₂ h ↦ by
        apply Subtype.ext
        have heq : g₁.1.map γ.toEmbedding = g₂.1.map γ.toEmbedding := congrArg Subtype.val h
        ext v
        simpa [Finset.mem_map] using Finset.ext_iff.1 heq (γ v)
      have hmap_bij : Function.Bijective mapO := Finite.injective_iff_bijective.1 hmap_inj
      calc
        (∑ g ∈ O, if (f.map γ.toEmbedding).Nonempty ∧ f.map γ.toEmbedding = g then γ₀ else 0)
            = ∑ g : ↥O, if (f.map γ.toEmbedding).Nonempty ∧ f.map γ.toEmbedding = g.1
                then γ₀ else 0 := (Finset.sum_coe_sort O fun g ↦
                  if (f.map γ.toEmbedding).Nonempty ∧ f.map γ.toEmbedding = g then γ₀ else 0).symm
        _ = ∑ g : ↥O, if (f.map γ.toEmbedding).Nonempty ∧
                f.map γ.toEmbedding = (mapO g).1 then γ₀ else 0 :=
              (Fintype.sum_bijective mapO hmap_bij _ _ fun _ ↦ rfl).symm
        _ = ∑ g : ↥O, if f.Nonempty ∧ f = g.1 then γ₀ else 0 := by
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              have hne : (f.map γ.toEmbedding).Nonempty ↔ f.Nonempty := Finset.map_nonempty
              have heq_f : f.map γ.toEmbedding = g.1.map γ.toEmbedding ↔ f = g.1 := by
                constructor
                · intro h
                  ext v
                  simpa [Finset.mem_map] using Finset.ext_iff.1 h (γ v)
                · intro h; rw [h]
              simp only [mapO, hne, heq_f]
        _ = ∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0 := Finset.sum_coe_sort O fun g ↦
              if f.Nonempty ∧ f = g then γ₀ else 0
    rw [hH_eq, hsum_eq]
  have hz₁_bd : z₁.IsBounded d := by
    intro f hf
    simp only [z₁, LabeledHypergraph.ofFinset_lam]
    rw [ite_eq_right]
    rintro ⟨_, hfP⟩
    have := (hP_sub f hfP).2.2
    omega
  have hz₂_bd : z₂.IsBounded d := by
    intro f hf
    simp only [z₂, LabeledHypergraph.ofFinset_lam]
    rw [ite_eq_right]
    rintro ⟨_, hfQ⟩
    have := (hQ_sub f hfQ).2.2
    omega
  have hH'_bd : H'.IsBounded d := by
    intro f hf
    simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
      LabeledHypergraph.single_lam]
    rw [hHbd f hf, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rw [ite_eq_right]
    rintro ⟨_, rfl⟩
    have := (hO_ne f hg).2
    omega
  obtain ⟨β, hβ⟩ := lemma_11 (q := q) hpq γ₀ r
  let E_H : Expr p q V :=
    ∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ t : ZMod p,
      β j₁ j₂ j₃ t • Finsupp.single (j₁ • z₁ + j₂ • z₂ + j₃ • H', t) 1
  refine ⟨E_H, ?_, ?_, ?_⟩
  · intro γ hγ
    dsimp only [E_H]
    simp only [Expr.perm_smul_finset_sum, Expr.perm_smul_smul, Expr.perm_smul_single]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    have hz1 : γ • z₁ = z₁ := hz₁_aut hγ
    have hz2 : γ • z₂ = z₂ := hz₂_aut hγ
    have hH's : γ • H' = H' := hH'_aut hγ
    rw [LabeledHypergraph.perm_smul_add, LabeledHypergraph.perm_smul_add,
      LabeledHypergraph.perm_smul_smul, LabeledHypergraph.perm_smul_smul,
      LabeledHypergraph.perm_smul_smul, hz1, hz2, hH's]
  · intro x
    dsimp only [E_H]
    simp only [Expr.eval_finset_sum, Expr.eval_smul, Expr.eval_single, one_mul,
      LabeledHypergraph.eval_add, LabeledHypergraph.eval_smul]
    rw [hH_eval x, hβ (z₁.eval x) (z₂.eval x) (H'.eval x)]
  · rintro ⟨K, t⟩ hKt
    rw [Finsupp.mem_support_iff] at hKt
    by_contra hnot
    apply hKt
    dsimp only [E_H]
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦
      Finset.sum_eq_zero fun j₃ _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    rw [ite_eq_right (fun heq ↦ by
      have hKeq : j₁ • z₁ + j₂ • z₂ + j₃ • H' = K := congrArg Prod.fst heq
      subst hKeq
      apply hnot
      have hK_aut : G.autGroup ≤ (j₁ • z₁ + j₂ • z₂ + j₃ • H').autGroup := by
        intro γ hγ
        rw [LabeledHypergraph.mem_autGroup_iff, LabeledHypergraph.perm_smul_add,
          LabeledHypergraph.perm_smul_add, LabeledHypergraph.perm_smul_smul,
          LabeledHypergraph.perm_smul_smul, LabeledHypergraph.perm_smul_smul,
          hz₁_aut hγ, hz₂_aut hγ, hH'_aut hγ]
      have hK_bd : (j₁ • z₁ + j₂ • z₂ + j₃ • H').IsBounded d :=
        ((hz₁_bd.smul j₁).add (hz₂_bd.smul j₂)).add (hH'_bd.smul j₃)
      have hsub : badEdgesCross (j₁ • z₁ + j₂ • z₂ + j₃ • H') C ⊂ badEdgesCross H C := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro f hf
          rw [badEdgesCross, Finset.mem_filter] at hf ⊢
          refine ⟨Finset.mem_univ _, ?_, hf.2.2⟩
          have hz1_0 : z₁.lam f = 0 := by
            simp only [z₁, LabeledHypergraph.ofFinset_lam]
            rw [ite_eq_right]
            rintro ⟨_, hfP⟩
            obtain ⟨x, hx⟩ := hf.2.2.2
            exact (Finset.mem_sdiff.1 hx).2 ((hP_sub f hfP).1 (Finset.mem_sdiff.1 hx).1)
          have hz2_0 : z₂.lam f = 0 := by
            simp only [z₂, LabeledHypergraph.ofFinset_lam]
            rw [ite_eq_right]
            rintro ⟨_, hfQ⟩
            obtain ⟨x, hx⟩ := hf.2.2.1
            exact (hQ_sub f hfQ).1 x (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2
          have hH'_nz : H'.lam f ≠ 0 := by
            intro h0
            apply hf.2.1
            simp [hz1_0, hz2_0, h0]
          have hf_not_O : f ∉ O := by
            intro hfO
            apply hH'_nz
            simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
              LabeledHypergraph.single_lam, hO_lam f hfO]
            rw [Finset.sum_eq_single f]
            · have hf_ne : f.Nonempty := by
                obtain ⟨x, hx⟩ := hf.2.2.1
                exact ⟨x, (Finset.mem_inter.1 hx).1⟩
              simp [hf_ne]
            · intro g _ hgf
              rw [ite_eq_right]
              rintro ⟨_, rfl⟩
              exact hgf rfl
            · intro h; exact absurd hfO h
          simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
            LabeledHypergraph.single_lam] at hH'_nz
          have hsum0 : (∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0) = 0 := by
            refine Finset.sum_eq_zero fun g hg ↦ ?_
            rw [ite_eq_right]
            rintro ⟨_, rfl⟩
            exact hf_not_O hg
          rw [hsum0, sub_zero] at hH'_nz
          exact hH'_nz
        · intro heq_bad
          have he_in : e ∈ badEdgesCross (j₁ • z₁ + j₂ • z₂ + j₃ • H') C := heq_bad ▸ he
          rw [badEdgesCross, Finset.mem_filter] at he_in
          have hz1_0 : z₁.lam e = 0 := by
            simp only [z₁, LabeledHypergraph.ofFinset_lam]
            rw [ite_eq_right]
            rintro ⟨_, heP⟩
            obtain ⟨x, hx⟩ := heCb
            exact (Finset.mem_sdiff.1 hx).2 ((hP_sub e heP).1 (Finset.mem_sdiff.1 hx).1)
          have hz2_0 : z₂.lam e = 0 := by
            simp only [z₂, LabeledHypergraph.ofFinset_lam]
            rw [ite_eq_right]
            rintro ⟨_, heQ⟩
            obtain ⟨x, hx⟩ := heC
            exact (hQ_sub e heQ).1 x (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2
          have he_O : e ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, G.autGroup.one_mem,
            by ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply,
              Equiv.Perm.coe_one, id_eq, exists_eq_right]⟩
          have hH'_0 : H'.lam e = 0 := by
            simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
              LabeledHypergraph.single_lam, γ₀]
            rw [Finset.sum_eq_single e]
            · simp [he_ne]
            · intro g _ hge
              rw [ite_eq_right]
              rintro ⟨_, rfl⟩
              exact hge rfl
            · intro h; exact absurd he_O h
          apply he_in.2.1
          simp [hz1_0, hz2_0, hH'_0]
      exact ⟨hK_aut, hK_bd, Finset.card_lt_card hsub⟩), mul_zero]

/-- **Lemma 14 (Part 1, Reduction to `psp(V, C)`)**: Every symmetric closure `s(G; u)`
(with `C` maximal fully symmetric in `G` and `|C| > |V| / 2`) evaluates identically to an
`𝔽_q`-linear combination of `s(H; r)` with `H ∈ psp(V, C)` and `d`-bounded. -/
theorem lemma_14_psp {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) {C : Finset V}
    (hC : G.IsFullySymmetric C)
    (hmax : ∀ D : Finset V, G.IsFullySymmetric D → C ⊆ D → D = C)
    (hbig : Fintype.card V < 2 * C.card) (hGbd : G.IsBounded d) (u : ZMod p) :
    ∃ (S : Finset (LabeledHypergraph p V × ZMod p))
      (β : (LabeledHypergraph p V × ZMod p) → ZMod q),
      (∀ hr ∈ S, hr.1.IsBounded d ∧ IsPartiallySymmetryPurified hr.1 C) ∧
      ∀ x : V → Bool,
        (Expr.symClosure G u : Expr p q V).eval x =
          ∑ hr ∈ S, β hr * (Expr.symClosure hr.1 hr.2 : Expr p q V).eval x := by
  classical
  have hsym_le : LabeledHypergraph.symSubgroup C ≤ G.autGroup :=
    (LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le G C).1 hC
  have hrec : ∀ k : ℕ, ∀ m : ℕ, ∀ E : Expr p q V,
      (∀ γ ∈ G.autGroup, γ • E = E) →
      (∀ gr ∈ E.support, G.autGroup ≤ gr.1.autGroup ∧ gr.1.IsBounded d ∧
        (badEdgesCross gr.1 C).card ≤ k) →
      (E.support.filter fun gr ↦ (badEdgesCross gr.1 C).card = k).card ≤ m →
      ∃ E₀ : Expr p q V,
        (∀ γ ∈ G.autGroup, γ • E₀ = E₀) ∧
        (∀ x : V → Bool, E₀.eval x = E.eval x) ∧
        (∀ gr ∈ E₀.support, gr.1.IsBounded d ∧ IsPartiallySymmetryPurified gr.1 C) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro E hEinv hEgood hEm
        by_cases hk0 : k = 0
        · refine ⟨E, hEinv, fun _ ↦ rfl, fun gr hgr ↦ ?_⟩
          obtain ⟨hΓ, hbd, hcard⟩ := hEgood gr hgr
          have hcard0 : (badEdgesCross gr.1 C).card = 0 := by omega
          have hemp : badEdgesCross gr.1 C = ∅ := Finset.card_eq_zero.1 hcard0
          have hfs : gr.1.IsFullySymmetric C :=
            (LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le gr.1 C).2 (hsym_le.trans hΓ)
          exact ⟨hbd, isPartiallySymmetryPurified_of_badEdgesCross_empty hfs hemp⟩
        · by_cases hemp : (E.support.filter fun gr ↦ (badEdgesCross gr.1 C).card = k) = ∅
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have hle_k' : ∀ gr ∈ E.support, G.autGroup ≤ gr.1.autGroup ∧ gr.1.IsBounded d ∧
                (badEdgesCross gr.1 C).card ≤ k' := by
              intro gr hgr
              obtain ⟨hΓ, hbd, hle⟩ := hEgood gr hgr
              have hne : (badEdgesCross gr.1 C).card ≠ k' + 1 := by
                intro heq
                have hmem : gr ∈ E.support.filter fun x ↦ (badEdgesCross x.1 C).card = k' + 1 :=
                  Finset.mem_filter.2 ⟨hgr, heq⟩
                rw [hemp] at hmem
                simp at hmem
              exact ⟨hΓ, hbd, by omega⟩
            exact ihk k' (Nat.lt_succ_self k') _ E hEinv hle_k' le_rfl
          · obtain ⟨⟨H, r⟩, hHr⟩ := Finset.nonempty_iff_ne_empty.2 hemp
            have hHr_mem : (H, r) ∈ E.support := (Finset.mem_filter.1 hHr).1
            have hHr_card : (badEdgesCross H C).card = k := (Finset.mem_filter.1 hHr).2
            obtain ⟨hΓH, hHbd, _⟩ := hEgood (H, r) hHr_mem
            have hbad_ne : (badEdgesCross H C).Nonempty :=
              Finset.card_pos.1 (by omega)
            obtain ⟨e, he⟩ := hbad_ne
            obtain ⟨E_H, hEH_inv, hEH_eval, hEH_good⟩ :=
              lemma_14_psp_step (q := q) hpq G hC hmax hbig hGbd H r hΓH hHbd he
            let c : ZMod q := E (H, r)
            let E' : Expr p q V := E - c • Finsupp.single (H, r) 1 + c • E_H
            have hE'_inv : ∀ γ ∈ G.autGroup, γ • E' = E' := by
              intro γ hγ
              rw [Expr.perm_smul_add, Expr.perm_smul_sub, Expr.perm_smul_smul,
                Expr.perm_smul_smul, Expr.perm_smul_single, hEinv γ hγ, hEH_inv γ hγ,
                LabeledHypergraph.mem_autGroup_iff.1 (hΓH hγ)]
            have hE'_eval : ∀ x : V → Bool, E'.eval x = E.eval x := by
              intro x
              simp only [E', Expr.eval_add, Expr.eval_sub, Expr.eval_smul, Expr.eval_single,
                one_mul, hEH_eval x]
              ring
            have hHr_not_EH : (H, r) ∉ E_H.support := by
              intro hmem
              have hlt := (hEH_good (H, r) hmem).2.2
              dsimp only at hlt
              omega
            have hE'_sup_sub : ∀ gr ∈ E'.support, gr ∈ E.support ∨ gr ∈ E_H.support := by
              intro gr hgr
              rw [Finsupp.mem_support_iff] at hgr
              by_cases h1 : gr ∈ E.support
              · exact Or.inl h1
              · by_cases h2 : gr ∈ E_H.support
                · exact Or.inr h2
                · exfalso
                  apply hgr
                  have hE0 : E gr = 0 := Finsupp.notMem_support_iff.1 h1
                  have hEH0 : E_H gr = 0 := Finsupp.notMem_support_iff.1 h2
                  have hne : gr ≠ (H, r) := fun heq ↦ h1 (heq ▸ hHr_mem)
                  simp [E', hE0, hEH0, hne]
            have hE'_good : ∀ gr ∈ E'.support, G.autGroup ≤ gr.1.autGroup ∧ gr.1.IsBounded d ∧
                (badEdgesCross gr.1 C).card ≤ k := by
              intro gr hgr
              rcases hE'_sup_sub gr hgr with h1 | h2
              · exact hEgood gr h1
              · obtain ⟨hΓ, hbd, hlt⟩ := hEH_good gr h2
                exact ⟨hΓ, hbd, (hlt.trans_eq hHr_card).le⟩
            have hE'_not_Hr : (H, r) ∉ E'.support := by
              rw [Finsupp.mem_support_iff, not_not]
              have hEH0 : E_H (H, r) = 0 := Finsupp.notMem_support_iff.1 hHr_not_EH
              simp [E', c, hEH0]
            have hsub_flt :
                (E'.support.filter fun gr ↦ (badEdgesCross gr.1 C).card = k) ⊂
                  (E.support.filter fun gr ↦ (badEdgesCross gr.1 C).card = k) := by
              rw [Finset.ssubset_iff_subset_ne]
              constructor
              · intro gr hgr
                rw [Finset.mem_filter] at hgr ⊢
                rcases hE'_sup_sub gr hgr.1 with h1 | h2
                · exact ⟨h1, hgr.2⟩
                · exfalso
                  have hlt := (hEH_good gr h2).2.2
                  omega
              · intro heq
                have : (H, r) ∈ E'.support.filter fun gr ↦ (badEdgesCross gr.1 C).card = k := by
                  rw [heq]; exact hHr
                exact hE'_not_Hr (Finset.mem_filter.1 this).1
            have hm_lt :
                (E'.support.filter fun gr ↦ (badEdgesCross gr.1 C).card = k).card < m :=
              (Finset.card_lt_card hsub_flt).trans_le hEm
            obtain ⟨E₀, hE₀inv, hE₀eval, hE₀good⟩ :=
              ihm _ hm_lt E' hE'_inv hE'_good le_rfl
            exact ⟨E₀, hE₀inv, fun x ↦ (hE₀eval x).trans (hE'_eval x), hE₀good⟩
  let E_init : Expr p q V := Finsupp.single (G, u) 1
  have hinit_inv : ∀ γ ∈ G.autGroup, γ • E_init = E_init := by
    intro γ hγ
    simp only [E_init, Expr.perm_smul_single, LabeledHypergraph.mem_autGroup_iff.1 hγ]
  have hinit_good : ∀ gr ∈ E_init.support,
      G.autGroup ≤ gr.1.autGroup ∧ gr.1.IsBounded d ∧
        (badEdgesCross gr.1 C).card ≤ (badEdgesCross G C).card := by
    intro gr hgr
    rw [Finsupp.mem_support_iff] at hgr
    have heq : gr = (G, u) := by
      by_contra hne
      exact hgr (Finsupp.single_eq_of_ne hne)
    subst heq
    exact ⟨le_rfl, hGbd, le_rfl⟩
  obtain ⟨E₀, hE₀inv, hE₀eval, hE₀good⟩ :=
    hrec (badEdgesCross G C).card _ E_init hinit_inv hinit_good le_rfl
  obtain ⟨β, hβ⟩ := exists_expr_eq_sum_symClosure_of_subgroup_invariant G u E₀ hE₀inv
    fun x ↦ by rw [hE₀eval x]; simp [E_init, Expr.eval_single]
  exact ⟨E₀.support, β, hE₀good, hβ⟩

end Lemma14Part1

end Papers.lipics_stacs_2025_58
