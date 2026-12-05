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

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Support

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases

/-!
# $\mathbb{F}_p$-Labeled Hypergraphs and Symmetry Subgroups

This file formalizes $\mathbb{F}_p$-labeled $d$-hypergraphs, their evaluation as multilinear
polynomials over $\{0, 1\}^V \to \mathbb{F}_p$, the permutation action of $\mathrm{Sym}(V)$,
fully symmetric vertex subsets, pseudo-cliques, and Fact 9 of
`lipics-stacs-2025-58` (DOI: `10.4230/LIPIcs.STACS.2025.58`).
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

/-- An $\mathbb{F}_p$-labeled hypergraph on vertex type `V`, represented by edge weights
`lam : Finset V → ZMod p` vanishing on the empty set. -/
@[ext]
structure LabeledHypergraph (p : ℕ) (V : Type*) where
  /-- Edge label function. -/
  lam : Finset V → ZMod p
  /-- The empty set carries weight zero. -/
  lam_empty : lam ∅ = 0

namespace LabeledHypergraph

section Algebra

variable {p : ℕ} {V : Type*}

instance : Zero (LabeledHypergraph p V) where
  zero := ⟨fun _ ↦ 0, rfl⟩

@[simp] theorem zero_lam (e : Finset V) : (0 : LabeledHypergraph p V).lam e = 0 := rfl

instance : Add (LabeledHypergraph p V) where
  add G H := ⟨fun e ↦ G.lam e + H.lam e, by simp [G.lam_empty, H.lam_empty]⟩

@[simp] theorem add_lam (G H : LabeledHypergraph p V) (e : Finset V) :
    (G + H).lam e = G.lam e + H.lam e := rfl

instance : Neg (LabeledHypergraph p V) where
  neg G := ⟨fun e ↦ -G.lam e, by simp [G.lam_empty]⟩

@[simp] theorem neg_lam (G : LabeledHypergraph p V) (e : Finset V) :
    (-G).lam e = -G.lam e := rfl

instance : Sub (LabeledHypergraph p V) where
  sub G H := ⟨fun e ↦ G.lam e - H.lam e, by simp [G.lam_empty, H.lam_empty]⟩

@[simp] theorem sub_lam (G H : LabeledHypergraph p V) (e : Finset V) :
    (G - H).lam e = G.lam e - H.lam e := rfl

instance : SMul (ZMod p) (LabeledHypergraph p V) where
  smul c G := ⟨fun e ↦ c * G.lam e, by simp [G.lam_empty]⟩

@[simp] theorem smul_lam (c : ZMod p) (G : LabeledHypergraph p V) (e : Finset V) :
    (c • G).lam e = c * G.lam e := rfl

instance : SMul ℕ (LabeledHypergraph p V) where
  smul n G := (n : ZMod p) • G

instance : SMul ℤ (LabeledHypergraph p V) where
  smul n G := (n : ZMod p) • G

instance : AddCommGroup (LabeledHypergraph p V) where
  add_assoc a b c := by ext e; simp [add_assoc]
  zero_add a := by ext e; simp
  add_zero a := by ext e; simp
  nsmul n a := n • a
  nsmul_zero a := by ext e; simp [HSMul.hSMul, SMul.smul]
  nsmul_succ n a := by ext e; simp [HSMul.hSMul, SMul.smul, add_mul]
  zsmul n a := n • a
  zsmul_zero' a := by ext e; simp [HSMul.hSMul, SMul.smul]
  zsmul_succ' n a := by ext e; simp [HSMul.hSMul, SMul.smul, add_mul]
  zsmul_neg' n a := by ext e; simp [HSMul.hSMul, SMul.smul, add_mul]
  neg_add_cancel a := by ext e; simp
  add_comm a b := by ext e; simp [add_comm]
  sub_eq_add_neg a b := by ext e; simp [sub_eq_add_neg]

instance : Module (ZMod p) (LabeledHypergraph p V) where
  one_smul a := by ext e; simp
  mul_smul c d a := by ext e; simp [mul_assoc]
  smul_zero c := by ext e; simp
  smul_add c a b := by ext e; simp [mul_add]
  add_smul c d a := by ext e; simp [add_mul]
  zero_smul a := by ext e; simp

/-- A hypergraph is `d`-bounded (`\mathcal{H}_p^d(V)`) if all edges of cardinality `> d` have
weight `0`. -/
@[expose] def IsBounded (d : ℕ) (G : LabeledHypergraph p V) : Prop :=
  ∀ e : Finset V, d < e.card → G.lam e = 0

theorem isBounded_zero (d : ℕ) : (0 : LabeledHypergraph p V).IsBounded d :=
  fun _ _ ↦ rfl

theorem IsBounded.add {d : ℕ} {G H : LabeledHypergraph p V} (hG : G.IsBounded d)
    (hH : H.IsBounded d) : (G + H).IsBounded d :=
  fun e he ↦ by simp [hG e he, hH e he]

theorem IsBounded.sub {d : ℕ} {G H : LabeledHypergraph p V} (hG : G.IsBounded d)
    (hH : H.IsBounded d) : (G - H).IsBounded d :=
  fun e he ↦ by simp [hG e he, hH e he]

theorem IsBounded.smul {d : ℕ} (c : ZMod p) {G : LabeledHypergraph p V} (hG : G.IsBounded d) :
    (c • G).IsBounded d :=
  fun e he ↦ by simp [hG e he]

theorem IsBounded.mono {d d' : ℕ} (hdd' : d ≤ d') {G : LabeledHypergraph p V}
    (hG : G.IsBounded d) : G.IsBounded d' :=
  fun e he ↦ hG e (lt_of_le_of_lt hdd' he)

/-- Indicator hypergraph of a single nonempty edge `e`, or `0` if `e = ∅`. -/
@[expose] def single [DecidableEq V] (e : Finset V) (c : ZMod p) : LabeledHypergraph p V where
  lam f := if f.Nonempty ∧ f = e then c else 0
  lam_empty := by simp

@[simp]
theorem single_lam [DecidableEq V] (e f : Finset V) (c : ZMod p) :
    (single e c : LabeledHypergraph p V).lam f = if f.Nonempty ∧ f = e then c else 0 := rfl

theorem isBounded_single [DecidableEq V] {d : ℕ} (e : Finset V) (he : e.card ≤ d) (c : ZMod p) :
    (single e c : LabeledHypergraph p V).IsBounded d := by
  intro f hf
  simp only [single_lam]
  split_ifs with h
  · exfalso; rw [h.2] at hf; omega
  · rfl

/-- Hypergraph whose edges are the nonempty sets in `E`, each with label `1`. -/
@[expose] def ofFinset [DecidableEq V] (E : Finset (Finset V)) : LabeledHypergraph p V where
  lam f := if f.Nonempty ∧ f ∈ E then 1 else 0
  lam_empty := by simp

@[simp]
theorem ofFinset_lam [DecidableEq V] (E : Finset (Finset V)) (f : Finset V) :
    (ofFinset E : LabeledHypergraph p V).lam f = if f.Nonempty ∧ f ∈ E then 1 else 0 := rfl

/-- Evaluation of an $\mathbb{F}_p$-labeled hypergraph as a multilinear polynomial on `V → Bool`. -/
@[expose] def eval [Fintype V] [DecidableEq V] (G : LabeledHypergraph p V) (x : V → Bool) :
    ZMod p :=
  ∑ e : Finset V, if ∀ v ∈ e, x v = true then G.lam e else 0

theorem eval_eq_sum [Fintype V] [DecidableEq V] (G : LabeledHypergraph p V) (x : V → Bool) :
    G.eval x = ∑ e : Finset V, if ∀ v ∈ e, x v = true then G.lam e else 0 := rfl

theorem eval_zero [Fintype V] [DecidableEq V] (x : V → Bool) :
    (0 : LabeledHypergraph p V).eval x = 0 := by
  simp [eval]

theorem eval_add [Fintype V] [DecidableEq V] (G H : LabeledHypergraph p V) (x : V → Bool) :
    (G + H).eval x = G.eval x + H.eval x := by
  simp only [eval, add_lam]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

theorem eval_sub [Fintype V] [DecidableEq V] (G H : LabeledHypergraph p V) (x : V → Bool) :
    (G - H).eval x = G.eval x - H.eval x := by
  simp only [eval, sub_lam]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

theorem eval_smul [Fintype V] [DecidableEq V] (c : ZMod p) (G : LabeledHypergraph p V)
    (x : V → Bool) :
    (c • G).eval x = c * G.eval x := by
  simp only [eval, smul_lam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

theorem eval_single [Fintype V] [DecidableEq V] (e : Finset V) (he : e.Nonempty) (c : ZMod p)
    (x : V → Bool) :
    (single e c : LabeledHypergraph p V).eval x =
      if ∀ v ∈ e, x v = true then c else 0 := by
  simp only [eval, single_lam]
  rw [Finset.sum_eq_single e]
  · split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 ⟨he, rfl⟩
    · rfl
  · intro f _ hf
    split_ifs with h1 h2
    · exfalso; exact hf h2.2
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ e) h

/-- Monomial value of an edge `e` on Boolean vector `x`. -/
@[expose] def edgeVal (e : Finset V) (x : V → Bool) : ZMod p :=
  if ∀ v ∈ e, x v = true then 1 else 0

theorem edgeVal_eq (e : Finset V) (x : V → Bool) :
    (edgeVal e x : ZMod p) = if ∀ v ∈ e, x v = true then 1 else 0 := rfl

theorem eval_eq_sum_edgeVal [Fintype V] [DecidableEq V] (G : LabeledHypergraph p V)
    (x : V → Bool) :
    G.eval x = ∑ e : Finset V, G.lam e * edgeVal e x := by
  simp only [eval, edgeVal]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

end Algebra

section Action

variable {p : ℕ} {V : Type*}

/-- Left permutation action of `Equiv.Perm V` on labeled hypergraphs:
`(π • G).lam e = G.lam (π⁻¹ e)`. -/
instance : MulAction (Equiv.Perm V) (LabeledHypergraph p V) where
  smul π G :=
    { lam := fun e ↦ G.lam (e.map π.symm.toEmbedding)
      lam_empty := by simpa using G.lam_empty }
  one_smul G := by
    ext e
    change G.lam (e.map (Equiv.refl V).toEmbedding) = G.lam e
    simp
  mul_smul π₁ π₂ G := by
    ext e
    change G.lam (e.map (π₁ * π₂).symm.toEmbedding) =
      G.lam ((e.map π₁.symm.toEmbedding).map π₂.symm.toEmbedding)
    rw [Finset.map_map]
    have h : (π₁ * π₂).symm.toEmbedding = π₁.symm.toEmbedding.trans π₂.symm.toEmbedding := by
      ext v; simp [Equiv.Perm.mul_def]
    rw [h]

@[simp]
theorem perm_smul_lam (π : Equiv.Perm V) (G : LabeledHypergraph p V) (e : Finset V) :
    (π • G).lam e = G.lam (e.map π.symm.toEmbedding) := rfl

theorem perm_smul_lam_map (π : Equiv.Perm V) (G : LabeledHypergraph p V) (e : Finset V) :
    (π • G).lam (e.map π.toEmbedding) = G.lam e := by
  simp only [perm_smul_lam, Finset.map_map]
  have h : (π.toEmbedding.trans π.symm.toEmbedding) = Function.Embedding.refl V := by
    ext v; simp
  rw [h, Finset.map_refl]

theorem perm_smul_isBounded {d : ℕ} (π : Equiv.Perm V) {G : LabeledHypergraph p V}
    (hG : G.IsBounded d) : (π • G).IsBounded d := by
  intro e he
  rw [perm_smul_lam]
  exact hG _ (by simpa using he)

theorem perm_smul_add (π : Equiv.Perm V) (G H : LabeledHypergraph p V) :
    π • (G + H) = π • G + π • H := by
  ext e; rfl

theorem perm_smul_sub (π : Equiv.Perm V) (G H : LabeledHypergraph p V) :
    π • (G - H) = π • G - π • H := by
  ext e; rfl

theorem perm_smul_smul (π : Equiv.Perm V) (c : ZMod p) (G : LabeledHypergraph p V) :
    π • (c • G) = c • (π • G) := by
  ext e; rfl

theorem perm_smul_eval [Fintype V] [DecidableEq V] (π : Equiv.Perm V) (G : LabeledHypergraph p V)
    (x : V → Bool) : (π • G).eval x = G.eval (x ∘ π) := by
  simp only [eval, perm_smul_lam]
  refine Fintype.sum_equiv (Equiv.finsetCongr π.symm) _ _ fun e ↦ ?_
  simp only [Equiv.finsetCongr_apply, Function.comp_apply, Finset.mem_map,
    Equiv.toEmbedding_apply]
  have hiff : (∀ v ∈ e, x v = true) ↔
      (∀ v, (∃ a ∈ e, π.symm a = v) → x (π v) = true) := by
    constructor
    · rintro h v ⟨a, ha, rfl⟩
      simpa using h a ha
    · intro h v hv
      simpa using h (π.symm v) ⟨v, hv, rfl⟩
  exact if_congr hiff rfl rfl

/-- Automorphism group of a labeled hypergraph `G`. -/
@[expose] def autGroup (G : LabeledHypergraph p V) : Subgroup (Equiv.Perm V) :=
  MulAction.stabilizer (Equiv.Perm V) G

theorem mem_autGroup_iff {π : Equiv.Perm V} {G : LabeledHypergraph p V} :
    π ∈ autGroup G ↔ π • G = G :=
  MulAction.mem_stabilizer_iff

theorem mem_autGroup_iff_lam {π : Equiv.Perm V} {G : LabeledHypergraph p V} :
    π ∈ autGroup G ↔ ∀ e : Finset V, G.lam (e.map π.toEmbedding) = G.lam e := by
  rw [mem_autGroup_iff]
  constructor
  · intro h e
    have heq := congrArg (fun H : LabeledHypergraph p V ↦ H.lam (e.map π.toEmbedding)) h
    rw [perm_smul_lam_map] at heq
    exact heq.symm
  · intro h
    ext e
    rw [perm_smul_lam, ← h (e.map π.symm.toEmbedding), Finset.map_map]
    have hid : π.symm.toEmbedding.trans π.toEmbedding = Function.Embedding.refl V := by
      ext v; simp
    rw [hid, Finset.map_refl]

theorem autGroup_isBounded_finite [Finite V] (G : LabeledHypergraph p V) :
    Finite (autGroup G) := inferInstance

end Action

section Symmetry

variable {p : ℕ} {V : Type*}

/-- Definition 8 (part 1): A subset `C ⊆ V` is *fully symmetric* in `G` if for all edges
`e₁, e₂` of equal cardinality with `e₁ \ C = e₂ \ C`, `G.lam e₁ = G.lam e₂`. -/
@[expose] def IsFullySymmetric [DecidableEq V] (G : LabeledHypergraph p V) (C : Finset V) : Prop :=
  ∀ e₁ e₂ : Finset V, e₁.card = e₂.card → e₁ \ C = e₂ \ C → G.lam e₁ = G.lam e₂

/-- Definition 8 (part 2): A hypergraph `G` is a *pseudo-clique* if `autGroup G = ⊤`. -/
@[expose] def IsPseudoClique (G : LabeledHypergraph p V) : Prop :=
  autGroup G = ⊤

theorem isPseudoClique_iff_autGroup (G : LabeledHypergraph p V) :
    G.IsPseudoClique ↔ G.autGroup = ⊤ := Iff.rfl

/-- Subgroup of permutations of `V` supported on `C` (fixing all elements outside `C`). -/
@[expose] def symSubgroup (C : Finset V) : Subgroup (Equiv.Perm V) where
  carrier := { π | ∀ v, v ∉ C → π v = v }
  mul_mem' {π₁ π₂} h₁ h₂ v hv := by
    rw [Equiv.Perm.mul_apply, h₂ v hv, h₁ v hv]
  one_mem' _ _ := rfl
  inv_mem' {π} h v hv := by
    rw [Equiv.Perm.inv_eq_iff_eq, h v hv]

theorem mem_symSubgroup_iff {C : Finset V} {π : Equiv.Perm V} :
    π ∈ symSubgroup C ↔ ∀ v, v ∉ C → π v = v := Iff.rfl

theorem symSubgroup_mem_map {C : Finset V} {π : Equiv.Perm V} (hπ : π ∈ symSubgroup C)
    {v : V} : π v ∈ C ↔ v ∈ C := by
  by_cases hv : v ∈ C
  · refine ⟨fun _ ↦ hv, fun _ ↦ ?_⟩
    by_contra hnv
    have h1 : π (π v) = π v := hπ (π v) hnv
    have h2 : π v = v := π.injective h1
    exact hnv (h2.symm ▸ hv)
  · rw [hπ v hv]

theorem isFullySymmetric_empty [DecidableEq V] (G : LabeledHypergraph p V) :
    IsFullySymmetric G ∅ := by
  intro e₁ e₂ _ h
  simp only [Finset.sdiff_empty] at h
  rw [h]

theorem isFullySymmetric_singleton [DecidableEq V] (G : LabeledHypergraph p V) (v : V) :
    IsFullySymmetric G {v} := by
  intro e₁ e₂ hcard hdiff
  by_cases hv₁ : v ∈ e₁
  · have hv₂ : v ∈ e₂ := by
      by_contra hv₂
      have hpos : 0 < e₁.card := Finset.card_pos.2 ⟨v, hv₁⟩
      have h1 : (e₁ \ {v}).card = e₁.card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv₁]
      have h2 : e₂ \ {v} = e₂ := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₂]
      rw [hdiff, h2] at h1
      omega
    have he₁ : e₁ = insert v (e₁ \ {v}) := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv₁]
    have he₂ : e₂ = insert v (e₂ \ {v}) := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv₂]
    rw [he₁, he₂, hdiff]
  · have hv₂ : v ∉ e₂ := by
      intro hv₂
      have hpos : 0 < e₂.card := Finset.card_pos.2 ⟨v, hv₂⟩
      have h1 : e₁ \ {v} = e₁ := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₁]
      have h2 : (e₂ \ {v}).card = e₂.card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv₂]
      rw [← hdiff, h1] at h2
      omega
    have he₁ : e₁ = e₁ \ {v} := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₁]
    have he₂ : e₂ = e₂ \ {v} := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₂]
    rw [he₁, he₂, hdiff]

/-- Equivalence between `Equiv.Perm C` and `symSubgroup C`. -/
@[expose] noncomputable def permSubtypeEquivSymSubgroup [DecidableEq V] (C : Finset V) :
    Equiv.Perm { v : V // v ∈ C } ≃* symSubgroup C where
  toFun σ :=
    ⟨Equiv.Perm.ofSubtype σ, fun v hv ↦ Equiv.Perm.ofSubtype_apply_of_not_mem σ hv⟩
  invFun π :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨(π : Equiv.Perm V) v, (symSubgroup_mem_map π.2).2 hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨(π⁻¹ : Equiv.Perm V) v, (symSubgroup_mem_map (inv_mem π.2)).2 hv⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by simp) }
  left_inv σ := by
    ext ⟨v, hv⟩
    simp [Equiv.Perm.ofSubtype_apply_of_mem]
  right_inv π := by
    ext v
    by_cases hv : v ∈ C
    · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hv]
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hv, mem_symSubgroup_iff.1 π.2 v hv]
  map_mul' σ₁ σ₂ := by
    ext v
    simp

theorem permSubtypeEquivSymSubgroup_apply_coe [DecidableEq V] (C : Finset V)
    (σ : Equiv.Perm { v : V // v ∈ C }) :
    ((permSubtypeEquivSymSubgroup C σ : symSubgroup C) : Equiv.Perm V) =
      Equiv.Perm.ofSubtype σ := rfl

/-- Fact 9 (part 1): `C` is fully symmetric in `G` iff `symSubgroup C ≤ autGroup G`. -/
theorem isFullySymmetric_iff_symSubgroup_le [DecidableEq V] (G : LabeledHypergraph p V)
    (C : Finset V) : IsFullySymmetric G C ↔ symSubgroup C ≤ autGroup G := by
  constructor
  · intro hC π hπ
    rw [mem_autGroup_iff_lam]
    intro e
    apply hC
    · simp
    · ext v
      simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hvC⟩
        have hwC : w ∉ C := fun h ↦ hvC ((symSubgroup_mem_map hπ).2 h)
        rw [hπ w hwC]
        exact ⟨hw, hwC⟩
      · rintro ⟨hv, hvC⟩
        refine ⟨⟨v, hv, hπ v hvC⟩, hvC⟩
  · intro hle e₁ e₂ hcard hdiff
    have hcard_inter : (e₁ ∩ C).card = (e₂ ∩ C).card := by
      have h1 : (e₁ ∩ C).card + (e₁ \ C).card = e₁.card := Finset.card_inter_add_card_sdiff e₁ C
      have h2 : (e₂ ∩ C).card + (e₂ \ C).card = e₂.card := Finset.card_inter_add_card_sdiff e₂ C
      rw [hdiff] at h1
      omega
    let f : ↥(e₁ ∩ C) ≃ ↥(e₂ ∩ C) := Finset.equivOfCardEq hcard_inter
    have hcard_rest : (C \ e₁).card = (C \ e₂).card := by
      have h1 : (C ∩ e₁).card + (C \ e₁).card = C.card := Finset.card_inter_add_card_sdiff C e₁
      have h2 : (C ∩ e₂).card + (C \ e₂).card = C.card := Finset.card_inter_add_card_sdiff C e₂
      rw [Finset.inter_comm C e₁] at h1
      rw [Finset.inter_comm C e₂] at h2
      omega
    let g : ↥(C \ e₁) ≃ ↥(C \ e₂) := Finset.equivOfCardEq hcard_rest
    let σ : Equiv.Perm { v : V // v ∈ C } :=
      { toFun := fun x ↦
          if h : x.1 ∈ e₁ then ⟨(f ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).1,
            (Finset.mem_inter.1 (f ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).2).2⟩
          else ⟨(g ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).1,
            (Finset.mem_sdiff.1 (g ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).2).1⟩
        invFun := fun x ↦
          if h : x.1 ∈ e₂ then ⟨(f.symm ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).1,
            (Finset.mem_inter.1 (f.symm ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).2).2⟩
          else ⟨(g.symm ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).1,
            (Finset.mem_sdiff.1 (g.symm ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).2).1⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          dsimp only
          split_ifs with h1 h2 h3
          · ext; simp
          · exfalso; exact h2 (Finset.mem_inter.1 (f ⟨v, Finset.mem_inter.2 ⟨h1, hv⟩⟩).2).1
          · exfalso; exact (Finset.mem_sdiff.1 (g ⟨v, Finset.mem_sdiff.2 ⟨hv, h1⟩⟩).2).2 h3
          · ext; simp
        right_inv := fun ⟨v, hv⟩ ↦ by
          dsimp only
          split_ifs with h1 h2 h3
          · ext; simp
          · exfalso; exact h2 (Finset.mem_inter.1 (f.symm ⟨v, Finset.mem_inter.2 ⟨h1, hv⟩⟩).2).1
          · exfalso; exact (Finset.mem_sdiff.1 (g.symm ⟨v, Finset.mem_sdiff.2 ⟨hv, h1⟩⟩).2).2 h3
          · ext; simp }
    let π : Equiv.Perm V := Equiv.Perm.ofSubtype σ
    have hπ_sym : π ∈ symSubgroup C := fun v hv ↦ Equiv.Perm.ofSubtype_apply_of_not_mem σ hv
    have hπ : π ∈ autGroup G := hle hπ_sym
    have hmap : e₁.map π.toEmbedding = e₂ := by
      ext v
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hwC : w ∈ C
        · dsimp only [π]
          rw [Equiv.Perm.ofSubtype_apply_of_mem σ hwC]
          change (σ.toFun ⟨w, hwC⟩).1 ∈ e₂
          dsimp only [σ]
          split_ifs
          exact (Finset.mem_inter.1 (f ⟨w, Finset.mem_inter.2 ⟨hw, hwC⟩⟩).2).1
        · rw [hπ_sym w hwC]
          have hmem : w ∈ e₂ \ C := hdiff ▸ Finset.mem_sdiff.2 ⟨hw, hwC⟩
          exact (Finset.mem_sdiff.1 hmem).1
      · intro hv
        by_cases hvC : v ∈ C
        · let wsub := f.symm ⟨v, Finset.mem_inter.2 ⟨hv, hvC⟩⟩
          have hwC : wsub.1 ∈ C := (Finset.mem_inter.1 wsub.2).2
          have hwe1 : wsub.1 ∈ e₁ := (Finset.mem_inter.1 wsub.2).1
          refine ⟨wsub.1, hwe1, ?_⟩
          dsimp only [π]
          rw [Equiv.Perm.ofSubtype_apply_of_mem σ hwC]
          change (σ.toFun ⟨wsub.1, hwC⟩).1 = v
          dsimp only [σ]
          split_ifs
          exact congrArg Subtype.val (f.apply_symm_apply ⟨v, Finset.mem_inter.2 ⟨hv, hvC⟩⟩)
        · refine ⟨v, ?_, hπ_sym v hvC⟩
          have hmem : v ∈ e₁ \ C := hdiff.symm ▸ Finset.mem_sdiff.2 ⟨hv, hvC⟩
          exact (Finset.mem_sdiff.1 hmem).1
    rw [← hmap, (mem_autGroup_iff_lam.1 hπ) e₁]

theorem isFullySymmetric_conj [DecidableEq V] {G : LabeledHypergraph p V} {C : Finset V}
    (hC : IsFullySymmetric G C) {π : Equiv.Perm V} (hπ : π ∈ autGroup G) :
    IsFullySymmetric G (C.map π.toEmbedding) := by
  rw [isFullySymmetric_iff_symSubgroup_le] at hC ⊢
  intro σ hσ
  have hconj : π⁻¹ * σ * π ∈ symSubgroup C := by
    intro v hvC
    have hnv : π v ∉ C.map π.toEmbedding := by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and]
      intro w hw heq
      exact hvC (π.injective heq ▸ hw)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ (π v) hnv]
    simp
  have hmem := hC hconj
  have heq : σ = π * (π⁻¹ * σ * π) * π⁻¹ := by group
  rw [heq]
  exact mul_mem (mul_mem hπ hmem) (inv_mem hπ)

theorem isPseudoClique_iff_isFullySymmetric_univ [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) :
    IsPseudoClique G ↔ IsFullySymmetric G Finset.univ := by
  rw [IsPseudoClique, isFullySymmetric_iff_symSubgroup_le]
  have htop : symSubgroup (Finset.univ : Finset V) = ⊤ := by
    ext π
    simp [mem_symSubgroup_iff]
  rw [htop, top_le_iff]

/-- Fact 9 (part 2): If `C` and `D` are fully symmetric in `G` and `C ∩ D` is nonempty, then
`C ∪ D` is fully symmetric in `G`. -/
theorem isFullySymmetric_union [DecidableEq V] {G : LabeledHypergraph p V} {C D : Finset V}
    (hC : IsFullySymmetric G C) (hD : IsFullySymmetric G D) (hCD : (C ∩ D).Nonempty) :
    IsFullySymmetric G (C ∪ D) := by
  rw [isFullySymmetric_iff_symSubgroup_le] at hC hD ⊢
  intro π hπ
  let supp := (C ∪ D).filter fun v ↦ π v ≠ v
  have hcard_ind : ∀ (k : ℕ) (π : Equiv.Perm V), π ∈ symSubgroup (C ∪ D) →
      ((C ∪ D).filter fun v ↦ π v ≠ v).card = k → π ∈ autGroup G := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro π hπ hlen
      by_cases hne : ((C ∪ D).filter fun v ↦ π v ≠ v) = ∅
      · have hone : π = 1 := by
          ext v
          by_cases hv : v ∈ C ∪ D
          · have hnotin : v ∉ (C ∪ D).filter fun u ↦ π u ≠ u := by rw [hne]; simp
            rw [Finset.mem_filter, not_and, not_not] at hnotin
            exact hnotin hv
          · exact hπ v hv
        subst hone
        exact one_mem _
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
        rw [Finset.mem_filter] at ha
        let b := π a
        have haCD : a ∈ C ∪ D := ha.1
        have hab : a ≠ b := ha.2.symm
        have hbCD : b ∈ C ∪ D := by
          by_contra hbn
          have h1 : π (π a) = π a := hπ (π a) hbn
          exact hab (π.injective h1).symm
        let τ := Equiv.swap a b
        have hτ_mem : τ ∈ autGroup G := by
          have hswap_in : ∀ x y : V, x ∈ C ∪ D → y ∈ C ∪ D → Equiv.swap x y ∈ autGroup G := by
            intro x y hx hy
            rcases Finset.mem_union.1 hx with hxC | hxD <;>
                rcases Finset.mem_union.1 hy with hyC | hyD
            · exact hC (fun v hv ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hv (h ▸ hxC))
                (fun h ↦ hv (h ▸ hyC)))
            · obtain ⟨c, hc⟩ := hCD
              rcases Finset.mem_inter.1 hc with ⟨hcC, hcD⟩
              have hxc : Equiv.swap x c ∈ autGroup G :=
                hC (fun v hv ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hv (h ▸ hxC))
                  (fun h ↦ hv (h ▸ hcC)))
              have hcy : Equiv.swap c y ∈ autGroup G :=
                hD (fun v hv ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hv (h ▸ hcD))
                  (fun h ↦ hv (h ▸ hyD)))
              by_cases hxc_eq : x = c
              · subst hxc_eq; exact hcy
              · by_cases hcy_eq : c = y
                · subst hcy_eq; exact hxc
                · by_cases hxy_eq : x = y
                  · subst hxy_eq; rw [Equiv.swap_self]; exact one_mem _
                  · have hdecomp :
                        Equiv.swap x y = Equiv.swap x c * Equiv.swap c y * Equiv.swap x c := by
                      ext z
                      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
                      split_ifs <;> simp_all
                    rw [hdecomp]
                    exact mul_mem (mul_mem hxc hcy) hxc
            · obtain ⟨c, hc⟩ := hCD
              rcases Finset.mem_inter.1 hc with ⟨hcC, hcD⟩
              have hxc : Equiv.swap x c ∈ autGroup G :=
                hD (fun v hv ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hv (h ▸ hxD))
                  (fun h ↦ hv (h ▸ hcD)))
              have hcy : Equiv.swap c y ∈ autGroup G :=
                hC (fun v hv ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hv (h ▸ hcC))
                  (fun h ↦ hv (h ▸ hyC)))
              by_cases hxc_eq : x = c
              · subst hxc_eq; exact hcy
              · by_cases hcy_eq : c = y
                · subst hcy_eq; exact hxc
                · by_cases hxy_eq : x = y
                  · subst hxy_eq; rw [Equiv.swap_self]; exact one_mem _
                  · have hdecomp :
                        Equiv.swap x y = Equiv.swap x c * Equiv.swap c y * Equiv.swap x c := by
                      ext z
                      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
                      split_ifs <;> simp_all
                    rw [hdecomp]
                    exact mul_mem (mul_mem hxc hcy) hxc
            · exact hD (fun v hv ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hv (h ▸ hxD))
                (fun h ↦ hv (h ▸ hyD)))
          exact hswap_in a b haCD hbCD
        let π' := τ * π
        have hπ'_mem : π' ∈ symSubgroup (C ∪ D) := by
          intro v hv
          rw [Equiv.Perm.mul_apply, hπ v hv]
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hv (h ▸ haCD)) (fun h ↦ hv (h ▸ hbCD))
        have hsupp' :
            ((C ∪ D).filter fun v ↦ π' v ≠ v) ⊂ ((C ∪ D).filter fun v ↦ π v ≠ v) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro v hv
            rw [Finset.mem_filter] at hv ⊢
            refine ⟨hv.1, fun hfix ↦ hv.2 ?_⟩
            rw [Equiv.Perm.mul_apply, hfix]
            by_cases hva : v = a
            · subst hva; exact absurd hfix hab.symm
            · by_cases hvb : v = b
              · subst hvb; exact absurd (π.injective hfix).symm hab
              · exact Equiv.swap_apply_of_ne_of_ne hva hvb
          · intro heq
            have ha_mem : a ∈ (C ∪ D).filter fun v ↦ π' v ≠ v := by
              rw [heq, Finset.mem_filter]; exact ha
            rw [Finset.mem_filter] at ha_mem
            exact ha_mem.2 (by rw [Equiv.Perm.mul_apply]; exact Equiv.swap_apply_right a b)
        have hlt : ((C ∪ D).filter fun v ↦ π' v ≠ v).card < k :=
          hlen ▸ Finset.card_lt_card hsupp'
        have hπ'_aut : π' ∈ autGroup G := ih _ hlt π' hπ'_mem rfl
        have heq : π = τ * π' := by ext v; simp [π', τ]
        rw [heq]
        exact mul_mem hτ_mem hπ'_aut
  exact hcard_ind _ π hπ rfl

/-- Fact 9 (part 3): If `C` is maximal among fully symmetric subsets of `G` and `2 * #C > #V`,
then every `π ∈ autGroup G` preserves `C` setwise (so `autGroup G` splits as `symSubgroup C`
times a subgroup of `symSubgroup Cᶜ`). -/
theorem mem_map_of_mem_autGroup_of_maximal [Fintype V] [DecidableEq V]
    {G : LabeledHypergraph p V} {C : Finset V}
    (hC : IsFullySymmetric G C)
    (hmax : ∀ D : Finset V, IsFullySymmetric G D → C ⊆ D → D = C)
    (hbig : Fintype.card V < 2 * C.card)
    {π : Equiv.Perm V} (hπ : π ∈ autGroup G) :
    C.map π.toEmbedding = C := by
  have hC' : IsFullySymmetric G (C.map π.toEmbedding) := isFullySymmetric_conj hC hπ
  have hinter : (C ∩ C.map π.toEmbedding).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint C (C.map π.toEmbedding) := Finset.disjoint_iff_inter_eq_empty.2 hempty
    have hle := Finset.card_le_univ (C ∪ C.map π.toEmbedding)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hle
    omega
  have hunion : IsFullySymmetric G (C ∪ C.map π.toEmbedding) :=
    isFullySymmetric_union hC hC' hinter
  have heq : C ∪ C.map π.toEmbedding = C := hmax _ hunion Finset.subset_union_left
  have hsub : C.map π.toEmbedding ⊆ C :=
    (Finset.subset_union_right : C.map π.toEmbedding ⊆ C ∪ C.map π.toEmbedding).trans heq.le
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

/-- Decomposition of `autGroup G` when `C` is maximal fully symmetric with `2 * #C > #V`:
every `π ∈ autGroup G` factors uniquely as `π_C * π_rest` with `π_C ∈ symSubgroup C` and
`π_rest ∈ autGroup G ⊓ symSubgroup Cᶜ`. -/
theorem autGroup_factorization_of_maximal [Fintype V] [DecidableEq V]
    {G : LabeledHypergraph p V} {C : Finset V}
    (hC : IsFullySymmetric G C)
    (hmax : ∀ D : Finset V, IsFullySymmetric G D → C ⊆ D → D = C)
    (hbig : Fintype.card V < 2 * C.card)
    {π : Equiv.Perm V} (hπ : π ∈ autGroup G) :
    ∃ πC ∈ symSubgroup C, ∃ πR ∈ autGroup G ⊓ symSubgroup Cᶜ, π = πC * πR := by
  have hmap := mem_map_of_mem_autGroup_of_maximal hC hmax hbig hπ
  have hCmem : ∀ v, π v ∈ C ↔ v ∈ C := by
    intro v
    have := Finset.ext_iff.1 hmap (π v)
    simp only [Finset.mem_map, Equiv.toEmbedding_apply] at this
    constructor
    · intro h
      obtain ⟨w, hw, heq⟩ := this.2 h
      exact (π.injective heq) ▸ hw
    · intro h
      exact this.1 ⟨v, h, rfl⟩
  let σC : Equiv.Perm { v : V // v ∈ C } :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨π v, (hCmem v).2 hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨π⁻¹ v, (hCmem (π⁻¹ v)).1 (by simpa using hv)⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by simp) }
  let πC : Equiv.Perm V := (permSubtypeEquivSymSubgroup C σC).1
  have hπC_mem : πC ∈ symSubgroup C := (permSubtypeEquivSymSubgroup C σC).2
  have hπC_aut : πC ∈ autGroup G :=
    (isFullySymmetric_iff_symSubgroup_le G C).1 hC hπC_mem
  refine ⟨πC, hπC_mem, πC⁻¹ * π,
    ⟨Subgroup.mul_mem (autGroup G) (Subgroup.inv_mem (autGroup G) hπC_aut) hπ, ?_⟩, by group⟩
  intro v hv
  simp only [Finset.mem_compl] at hv
  rw [not_not] at hv
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  change π v = Equiv.Perm.ofSubtype σC v
  rw [Equiv.Perm.ofSubtype_apply_of_mem σC hv]
  rfl

end Symmetry

end LabeledHypergraph

end Papers.lipics_stacs_2025_58
