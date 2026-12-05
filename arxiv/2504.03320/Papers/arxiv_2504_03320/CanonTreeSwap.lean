module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03320.Matching
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PHP Switching Lemma (Razborov Matching-Swap Encoding)

This module proves the finite combinatorial pigeonhole-principle switching lemma used in
Ajtai–Krajíček–Pudlák–Woods / Pitassi–Beame–Impagliazzo forcing constructions, unconditionally
under standard Lean axioms:
- `canonTree D ρ`: canonical PHP decision tree for a `t`-DNF `D : List (PMatch m)` under partial
  matching `ρ`, with soundness (`canonTree_sound_true`, `canonTree_sound_false`).
- `StageCover`, `AltPath`, `swapMatch`: bipartite alternating-path matching swap preserving
  vertex-disjointness, domain, range, and cardinality.
- `card_bad_canonTree_le`: pure `ℕ` Razborov counting bound
  `#(bad) * m ^ (s / 2) ≤ #(matchings m ℓ) * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)`.
- `exists_good_ext_family`: relativized multi-DNF switching lemma extending any base matching `ρ₀`.
-/

public section

namespace Papers.arxiv_2504_03320

open Finset PMatch

/-! ## Helper lemmas on `PMatch` edges and set-difference -/

section PMatchHelpers

variable {m : ℕ}

/-- Ordered list of edges `(p, h)` of a partial matching `π`. -/
@[expose] def PMatch.edges (π : PMatch m) : List (Fin (m + 1) × Fin m) :=
  (List.finRange (m + 1)).filterMap fun p => (π.toFun p).map fun h => (p, h)

theorem PMatch.edges_eq (π : PMatch m) :
    π.edges = (List.finRange (m + 1)).filterMap fun p => (π.toFun p).map fun h => (p, h) := rfl

theorem mem_edges_iff (π : PMatch m) (p : Fin (m + 1)) (h : Fin m) :
    (p, h) ∈ π.edges ↔ π.toFun p = some h := by
  simp only [PMatch.edges, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p', hp'⟩
    cases hval : π.toFun p' with
    | none => simp [hval] at hp'
    | some h' =>
      simp only [hval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl⟩
      exact hval
  · intro hp
    exact ⟨p, by simp [hp]⟩

theorem edges_length (π : PMatch m) : π.edges.length = π.card := by
  have h1 : π.edges.map Prod.fst =
      (List.finRange (m + 1)).filter fun p => (π.toFun p).isSome := by
    unfold PMatch.edges
    induction (List.finRange (m + 1)) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases hval : π.toFun p with
      | none => simpa [hval] using ih
      | some h => simpa [hval] using congrArg (List.cons p) ih
  have hlen : π.edges.length =
      ((List.finRange (m + 1)).filter fun p => (π.toFun p).isSome).length := by
    rw [← h1, List.length_map]
  rw [hlen, PMatch.card_eq, PMatch.dom_eq]
  have hnodup : ((List.finRange (m + 1)).filter fun p => (π.toFun p).isSome).Nodup :=
    (List.nodup_finRange (m + 1)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext p
  simp

/-- Edges of `π` not yet present in `ρ`. -/
@[expose] def missingEdges (π ρ : PMatch m) : List (Fin (m + 1) × Fin m) :=
  π.edges.filter fun ph => !(ρ.toFun ph.1 == some ph.2)

theorem mem_missingEdges_iff (π ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m) :
    (p, h) ∈ missingEdges π ρ ↔ π.toFun p = some h ∧ ρ.toFun p ≠ some h := by
  simp [missingEdges, mem_edges_iff]

theorem missingEdges_length_le (π ρ : PMatch m) : (missingEdges π ρ).length ≤ π.card := by
  rw [← edges_length]
  exact List.length_filter_le _ _

theorem sdiff_toFun_eq_some_iff (π ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m) :
    (π.sdiff ρ).toFun p = some h ↔ π.toFun p = some h ∧ ρ.toFun p ≠ some h := by
  simp only [PMatch.sdiff_toFun]
  by_cases heq : π.toFun p = ρ.toFun p
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    exact ⟨fun hp => ⟨hp, fun hr => heq (hp.trans hr.symm)⟩, fun ⟨hp, _⟩ => hp⟩

theorem sdiff_disjoint_of_consistent {π ρ : PMatch m} (hc : ρ.Consistent π) :
    ρ.Disjoint (π.sdiff ρ) := by
  refine ⟨fun p => ?_, fun h => ?_⟩
  · cases hr : ρ.toFun p with
    | none => exact Or.inl rfl
    | some h =>
      right
      cases hp : π.toFun p with
      | none => simp [PMatch.sdiff_toFun, hp]
      | some h' =>
        have hEq := hc.1 p h h' hr hp
        subst hEq
        simp [PMatch.sdiff_toFun, hr, hp]
  · cases hr : ρ.inv h with
    | none => exact Or.inl rfl
    | some p =>
      right
      rw [PMatch.inv_eq_none_iff]
      intro p' hp'
      rw [sdiff_toFun_eq_some_iff] at hp'
      have hpr : ρ.toFun p = some h := (ρ.inv_eq_some_iff p h).mp hr
      have hpeq := hc.2 p p' h hpr hp'.1
      subst hpeq
      exact hp'.2 hpr

theorem union_sdiff_eq_of_extends {ρ' ρ : PMatch m} (hext : ρ'.Extends ρ) :
    ρ.union (ρ'.sdiff ρ)
      (sdiff_disjoint_of_consistent (Consistent.of_extends hext (.refl ρ'))).consistent = ρ' := by
  ext p
  simp only [PMatch.union_toFun, PMatch.sdiff_toFun]
  cases hr : ρ.toFun p with
  | none =>
    by_cases h' : ρ'.toFun p = none <;> simp [h']
  | some h =>
    simp [hext p h hr]

theorem card_eq_m_extends_of_consistent {ρ π : PMatch m} (hcard : ρ.card = m)
    (hc : ρ.Consistent π) : ρ.Extends π := by
  intro p h hp
  have hfree : ρ.freeHoles.card = 0 := by rw [ρ.card_freeHoles, hcard]; omega
  have hnotfree : h ∉ ρ.freeHoles := by
    rw [Finset.card_eq_zero] at hfree; simp [hfree]
  rw [PMatch.mem_freeHoles_iff] at hnotfree
  cases hinv : ρ.inv h with
  | none => exact False.elim (hnotfree hinv)
  | some p' =>
    have hp' : ρ.toFun p' = some h := (ρ.inv_eq_some_iff p' h).mp hinv
    have hpeq : p' = p := hc.2 p' p h hp' hp
    subst hpeq
    exact hp'

theorem consistent_of_extends_left {ρ' ρ π : PMatch m} (hext : ρ'.Extends ρ)
    (hc : ρ'.Consistent π) : ρ.Consistent π :=
  ⟨fun p h₁ h₂ hp₁ hp₂ => hc.1 p h₁ h₂ (hext p h₁ hp₁) hp₂,
   fun p₁ p₂ h hp₁ hp₂ => hc.2 p₁ p₂ h (hext p₁ h hp₁) hp₂⟩

theorem extends_of_missingEdges_nil {π ρ : PMatch m} (h : missingEdges π ρ = []) :
    ρ.Extends π := by
  intro p h0 hp
  by_contra hne
  have hmem : (p, h0) ∈ missingEdges π ρ := (mem_missingEdges_iff π ρ p h0).mpr ⟨hp, hne⟩
  rw [h] at hmem
  exact nomatch hmem

theorem disjoint_symm {ρ₁ ρ₂ : PMatch m} (hd : ρ₁.Disjoint ρ₂) : ρ₂.Disjoint ρ₁ :=
  ⟨fun p => (hd.1 p).symm, fun h => (hd.2 h).symm⟩

theorem disjoint_union_right {ρ₁ ρ₂ ρ₃ : PMatch m}
    (h12 : ρ₁.Disjoint ρ₂) (h13 : ρ₁.Disjoint ρ₃) (h23 : ρ₂.Disjoint ρ₃) :
    (ρ₁.union ρ₂ h12.consistent).Disjoint ρ₃ := by
  refine ⟨fun p => ?_, fun h => ?_⟩
  · rcases h13.1 p with h1 | h3
    · rcases h23.1 p with h2 | h3'
      · left; simp [PMatch.union_toFun, h1, h2]
      · exact Or.inr h3'
    · exact Or.inr h3
  · rcases h13.2 h with h1 | h3
    · rcases h23.2 h with h2 | h3'
      · left; rw [PMatch.inv_eq_none_iff]
        intro p hp
        rw [PMatch.union_toFun_eq_some_iff] at hp
        rcases hp with hp1 | hp2
        · exact (ρ₁.inv_eq_none_iff h).mp h1 p hp1
        · exact (ρ₂.inv_eq_none_iff h).mp h2 p hp2
      · exact Or.inr h3'
    · exact Or.inr h3

theorem sdiff_card_le_left (π ρ : PMatch m) : (π.sdiff ρ).card ≤ π.card := by
  refine Finset.card_le_card fun p hp => ?_
  rw [PMatch.mem_dom_iff] at hp ⊢
  rcases hp with ⟨h, hh⟩
  exact ⟨h, ((sdiff_toFun_eq_some_iff π ρ p h).mp hh).1⟩

/-- Check injectivity decidably to package an arbitrary function as a `PMatch m`. -/
@[expose] def ofFunChecked (f : Fin (m + 1) → Option (Fin m)) : Option (PMatch m) :=
  if hf : ∀ p₁ p₂ h, f p₁ = some h → f p₂ = some h → p₁ = p₂ then
    some ⟨f, hf⟩
  else none

theorem ofFunChecked_eq_some {f : Fin (m + 1) → Option (Fin m)} {β : PMatch m}
    (heq : ∀ p, f p = β.toFun p) : ofFunChecked f = some β := by
  cases β with
  | mk g hg =>
    have hf : f = g := funext heq
    subst hf
    unfold ofFunChecked
    split_ifs
    rfl

/-- Erase all pigeons in `dom(β)` from `τ`. -/
@[expose] def eraseDom (τ β : PMatch m) : PMatch m where
  toFun p := if (β.toFun p).isSome then none else τ.toFun p
  inj p₁ p₂ h h1 h2 := by
    by_cases hb1 : (β.toFun p₁).isSome
    · simp [hb1] at h1
    · by_cases hb2 : (β.toFun p₂).isSome
      · simp [hb2] at h2
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact τ.inj p₁ p₂ h h1 h2

theorem eraseDom_toFun (τ β : PMatch m) (p : Fin (m + 1)) :
    (eraseDom τ β).toFun p = if (β.toFun p).isSome then none else τ.toFun p := rfl

end PMatchHelpers

/-! ## Canonical PHP decision tree for a DNF -/

section CanonTree

variable {m : ℕ}

/-- Query hole `h` if currently unmatched in `ρ`; otherwise continue immediately with `k ρ`. -/
@[expose] def queryHoleIfFree (k : PMatch m → PHPTree m) (h : Fin m) (ρ : PMatch m) :
    PHPTree m :=
  match hh : ρ.inv h with
  | some _ => k ρ
  | none =>
    PHPTree.queryHole h fun p' =>
      if _ : ρ.toFun p' = none then k (ρ.insert p' h hh)
      else PHPTree.leaf false

theorem queryHoleIfFree_eq (k : PMatch m → PHPTree m) (h : Fin m) (ρ : PMatch m) :
    queryHoleIfFree k h ρ =
      match hh : ρ.inv h with
      | some _ => k ρ
      | none =>
        PHPTree.queryHole h fun p' =>
          if _ : ρ.toFun p' = none then k (ρ.insert p' h hh)
          else PHPTree.leaf false := rfl

/-- Query pigeon `p` if currently unmatched in `ρ` and free holes remain; otherwise continue. -/
@[expose] def queryPigeonIfFree (k : PMatch m → PHPTree m) (p : Fin (m + 1)) (ρ : PMatch m) :
    PHPTree m :=
  match ρ.toFun p with
  | some _ => k ρ
  | none =>
    if ρ.card = m then k ρ
    else
      PHPTree.queryPigeon p fun h' =>
        if hh' : ρ.inv h' = none then k (ρ.insert p h' hh')
        else PHPTree.leaf false

theorem queryPigeonIfFree_eq (k : PMatch m → PHPTree m) (p : Fin (m + 1)) (ρ : PMatch m) :
    queryPigeonIfFree k p ρ =
      match ρ.toFun p with
      | some _ => k ρ
      | none =>
        if ρ.card = m then k ρ
        else
          PHPTree.queryPigeon p fun h' =>
            if hh' : ρ.inv h' = none then k (ρ.insert p h' hh')
            else PHPTree.leaf false := rfl

/-- Query both endpoints of every edge in `es` in order, then continue with `k`. -/
@[expose] def queryEdges (k : PMatch m → PHPTree m) :
    List (Fin (m + 1) × Fin m) → PMatch m → PHPTree m
  | [], ρ => k ρ
  | (p, h) :: rest, ρ =>
    queryPigeonIfFree (queryHoleIfFree (queryEdges k rest) h) p ρ

theorem queryEdges_nil (k : PMatch m → PHPTree m) (ρ : PMatch m) :
    queryEdges k [] ρ = k ρ := rfl

theorem queryEdges_cons (k : PMatch m → PHPTree m) (p : Fin (m + 1)) (h : Fin m)
    (rest : List (Fin (m + 1) × Fin m)) (ρ : PMatch m) :
    queryEdges k ((p, h) :: rest) ρ =
      queryPigeonIfFree (queryHoleIfFree (queryEdges k rest) h) p ρ := rfl

/-- Fueled canonical PHP decision tree for DNF `D` starting from partial matching `ρ`. -/
@[expose] def canonTreeAux (D : List (PMatch m)) : ℕ → PMatch m → PHPTree m
  | 0, ρ =>
    match D.find? fun π => decide (ρ.Consistent π) with
    | none => PHPTree.leaf false
    | some _ => PHPTree.leaf true
  | fuel + 1, ρ =>
    match D.find? fun π => decide (ρ.Consistent π) with
    | none => PHPTree.leaf false
    | some π =>
      match missingEdges π ρ with
      | [] => PHPTree.leaf true
      | es => queryEdges (canonTreeAux D fuel) es ρ

theorem canonTreeAux_zero (D : List (PMatch m)) (ρ : PMatch m) :
    canonTreeAux D 0 ρ =
      match D.find? fun π => decide (ρ.Consistent π) with
      | none => PHPTree.leaf false
      | some _ => PHPTree.leaf true := rfl

theorem canonTreeAux_succ (D : List (PMatch m)) (fuel : ℕ) (ρ : PMatch m) :
    canonTreeAux D (fuel + 1) ρ =
      match D.find? fun π => decide (ρ.Consistent π) with
      | none => PHPTree.leaf false
      | some π =>
        match missingEdges π ρ with
        | [] => PHPTree.leaf true
        | es => queryEdges (canonTreeAux D fuel) es ρ := rfl

/-- Canonical PHP decision tree for DNF `D` under partial matching `ρ`. -/
@[expose] def canonTree (D : List (PMatch m)) (ρ : PMatch m) : PHPTree m :=
  canonTreeAux D (m - ρ.card) ρ

theorem reachesLeaf_queryHoleIfFree {k : PMatch m → PHPTree m} {h : Fin m} {ρ τ : PMatch m}
    {b : Bool} (hext : τ.Extends ρ) (hr : (queryHoleIfFree k h ρ).ReachesLeaf τ b) :
    ∃ ρ', ρ'.Extends ρ ∧ τ.Extends ρ' ∧ ρ'.inv h ≠ none ∧ (k ρ').ReachesLeaf τ b := by
  unfold queryHoleIfFree at hr
  split at hr
  · rename_i p hh
    exact ⟨ρ, .refl ρ, hext, by simp [hh], hr⟩
  · rename_i hh
    cases hr with
    | @queryHole _ _ _ p _ hp hr' =>
      have hp_none : ρ.toFun p = none := by
        cases hval : ρ.toFun p with
        | none => rfl
        | some h' =>
          have hEq := Option.some.inj ((hext p h' hval).symm.trans hp)
          subst hEq
          exact False.elim ((ρ.inv_eq_none_iff h').mp hh p hval)
      simp only [hp_none, ↓reduceDIte] at hr'
      have hext1 : (ρ.insert p h hh).Extends ρ := PMatch.Extends.insert ρ p h hp_none hh
      have hext2 : τ.Extends (ρ.insert p h hh) := by
        intro p' h' hp'
        by_cases hpp : p' = p
        · subst hpp; simp only [PMatch.insert_toFun, ↓reduceIte] at hp'
          rcases Option.some.inj hp' with rfl; exact hp
        · simp only [PMatch.insert_toFun, hpp, ↓reduceIte] at hp'
          exact hext p' h' hp'
      have hinv : (ρ.insert p h hh).inv h ≠ none := by
        rw [ne_eq, PMatch.inv_eq_none_iff]; push Not
        exact ⟨p, by simp [PMatch.insert_toFun]⟩
      exact ⟨ρ.insert p h hh, hext1, hext2, hinv, hr'⟩

theorem reachesLeaf_queryPigeonIfFree {k : PMatch m → PHPTree m} {p : Fin (m + 1)} {ρ τ : PMatch m}
    {b : Bool} (hext : τ.Extends ρ) (hr : (queryPigeonIfFree k p ρ).ReachesLeaf τ b) :
    ∃ ρ', ρ'.Extends ρ ∧ τ.Extends ρ' ∧ (ρ'.toFun p ≠ none ∨ ρ'.card = m) ∧
      (k ρ').ReachesLeaf τ b := by
  unfold queryPigeonIfFree at hr
  split at hr
  · rename_i h hp
    exact ⟨ρ, .refl ρ, hext, Or.inl (by simp [hp]), hr⟩
  · rename_i hp
    split_ifs at hr with hcard
    · exact ⟨ρ, .refl ρ, hext, Or.inr hcard, hr⟩
    · cases hr with
      | @queryPigeon _ _ _ h _ hτp hr' =>
        have hh_none : ρ.inv h = none := by
          rw [PMatch.inv_eq_none_iff]
          intro p' hp'
          have hpeq := τ.inj p' p h (hext p' h hp') hτp
          subst hpeq; rw [hp] at hp'; exact nomatch hp'
        simp only [hh_none, ↓reduceDIte] at hr'
        have hext1 : (ρ.insert p h hh_none).Extends ρ := PMatch.Extends.insert ρ p h hp hh_none
        have hext2 : τ.Extends (ρ.insert p h hh_none) := by
          intro p' h' hp'
          by_cases hpp : p' = p
          · subst hpp; simp only [PMatch.insert_toFun, ↓reduceIte] at hp'
            rcases Option.some.inj hp' with rfl; exact hτp
          · simp only [PMatch.insert_toFun, hpp, ↓reduceIte] at hp'
            exact hext p' h' hp'
        exact ⟨ρ.insert p h hh_none, hext1, hext2, Or.inl (by simp [PMatch.insert_toFun]), hr'⟩

theorem reachesLeaf_queryEdges {k : PMatch m → PHPTree m} {es : List (Fin (m + 1) × Fin m)}
    {ρ τ : PMatch m} {b : Bool} (hext : τ.Extends ρ)
    (hr : (queryEdges k es ρ).ReachesLeaf τ b) :
    ∃ ρ', ρ'.Extends ρ ∧ τ.Extends ρ' ∧
      (∀ ph ∈ es, ρ'.inv ph.2 ≠ none) ∧ (k ρ').ReachesLeaf τ b := by
  induction es generalizing ρ with
  | nil => exact ⟨ρ, PMatch.Extends.refl ρ, hext, (fun _ h => nomatch h), hr⟩
  | cons ph rest ih =>
    rcases ph with ⟨p, h⟩
    simp only [queryEdges] at hr
    obtain ⟨ρ₁, h1e, h1t, _, hr1⟩ := reachesLeaf_queryPigeonIfFree hext hr
    obtain ⟨ρ₂, h2e, h2t, h2h, hr2⟩ := reachesLeaf_queryHoleIfFree h1t hr1
    obtain ⟨ρ₃, h3e, h3t, h3r, hr3⟩ := ih h2t hr2
    refine ⟨ρ₃, h3e.trans (h2e.trans h1e), h3t, ?_, hr3⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · intro hnone
      apply h2h
      rw [PMatch.inv_eq_none_iff] at hnone ⊢
      intro p' hp'
      exact hnone p' (h3e p' h hp')
    · exact h3r x hmem

theorem canonTreeAux_sound {D : List (PMatch m)} (fuel : ℕ) (ρ τ : PMatch m) (b : Bool)
    (hfuel : m - ρ.card ≤ fuel) (hext : τ.Extends ρ)
    (hr : (canonTreeAux D fuel ρ).ReachesLeaf τ b) :
    (b = true → ∃ π ∈ D, τ.Extends π) ∧ (b = false → ∀ π ∈ D, ¬ τ.Consistent π) := by
  induction fuel generalizing ρ with
  | zero =>
    have hcard : ρ.card = m := by have := ρ.card_le; omega
    simp only [canonTreeAux] at hr
    cases hf : D.find? (fun π => decide (ρ.Consistent π)) with
    | none =>
      simp only [hf] at hr; cases hr
      refine ⟨(fun h => nomatch h), fun _ π hπ hc => ?_⟩
      have hnone := List.find?_eq_none.mp hf π hπ
      simp [consistent_of_extends_left hext hc] at hnone
    | some π =>
      simp only [hf] at hr; cases hr
      refine ⟨fun _ => ?_, (fun h => nomatch h)⟩
      have hmem := List.mem_of_find?_eq_some hf
      have hcon : ρ.Consistent π := by simpa using List.find?_some hf
      exact ⟨π, hmem, hext.trans (card_eq_m_extends_of_consistent hcard hcon)⟩
  | succ fuel ih =>
    simp only [canonTreeAux] at hr
    cases hf : D.find? (fun π => decide (ρ.Consistent π)) with
    | none =>
      simp only [hf] at hr; cases hr
      refine ⟨(fun h => nomatch h), fun _ π hπ hc => ?_⟩
      have hnone := List.find?_eq_none.mp hf π hπ
      simp [consistent_of_extends_left hext hc] at hnone
    | some π =>
      simp only [hf] at hr
      have hmem := List.mem_of_find?_eq_some hf
      have hcon : ρ.Consistent π := by simpa using List.find?_some hf
      cases hes : missingEdges π ρ with
      | nil =>
        simp only [hes] at hr; cases hr
        exact ⟨fun _ => ⟨π, hmem, hext.trans (extends_of_missingEdges_nil hes)⟩,
          (fun h => nomatch h)⟩
      | cons ph rest =>
        simp only [hes] at hr
        obtain ⟨ρ', hρ'e, hτe, hinv, hr'⟩ := reachesLeaf_queryEdges hext hr
        have hph_mem : ph ∈ missingEdges π ρ := by rw [hes]; simp
        have hph := (mem_missingEdges_iff π ρ ph.1 ph.2).mp hph_mem
        have hρ_inv : ρ.inv ph.2 = none := by
          rw [PMatch.inv_eq_none_iff]
          intro p' hp'
          have hpeq := hcon.2 p' ph.1 ph.2 hp' hph.1
          subst hpeq
          exact hph.2 hp'
        have hlt_card : ρ.card < ρ'.card := by
          rw [← ρ.card_ran_eq_card, ← ρ'.card_ran_eq_card]
          refine Finset.card_lt_card ⟨fun h hh => ?_, ?_⟩
          · rw [PMatch.mem_ran_iff] at hh ⊢
            rcases hh with ⟨p, hp⟩
            exact ⟨p, hρ'e p h hp⟩
          · intro hsub
            have hin : ph.2 ∈ ρ'.ran := by
              rw [PMatch.mem_ran_iff]
              have hinv' := hinv ph (by simp)
              cases hv : ρ'.inv ph.2 with
              | none => exact False.elim (hinv' hv)
              | some p' => exact ⟨p', (ρ'.inv_eq_some_iff p' ph.2).mp hv⟩
            have hin0 := hsub hin
            rw [PMatch.mem_ran_iff] at hin0
            rcases hin0 with ⟨p', hp'⟩
            exact (ρ.inv_eq_none_iff ph.2).mp hρ_inv p' hp'
        exact ih ρ' (by omega) hτe hr'

theorem canonTree_sound_true {D : List (PMatch m)} {ρ τ : PMatch m}
    (hext : τ.Extends ρ) (hr : (canonTree D ρ).ReachesLeaf τ true) :
    ∃ π ∈ D, τ.Extends π :=
  (canonTreeAux_sound (m - ρ.card) ρ τ true le_rfl hext hr).1 rfl

theorem canonTree_sound_false {D : List (PMatch m)} {ρ τ : PMatch m}
    (hext : τ.Extends ρ) (hr : (canonTree D ρ).ReachesLeaf τ false) :
    ∀ π ∈ D, ¬ τ.Consistent π :=
  (canonTreeAux_sound (m - ρ.card) ρ τ false le_rfl hext hr).2 rfl

end CanonTree

/-! ## Bipartite alternating-path matching swap (`swapMatch`) -/

section SwapMatch

variable {m : ℕ}

/-- Stage covering condition: `β` covers every pigeon in `dom(σ)` and every hole in `ran(σ)`,
and every edge of `β` touches `dom(σ)` or `ran(σ)`. -/
structure StageCover (σ β : PMatch m) : Prop where
  dom_sub : ∀ p, σ.toFun p ≠ none → β.toFun p ≠ none
  ran_sub : ∀ h, σ.inv h ≠ none → β.inv h ≠ none
  edge_touch : ∀ p h, β.toFun p = some h → σ.toFun p ≠ none ∨ σ.inv h ≠ none

theorem StageCover.card_le_left {σ β : PMatch m} (hc : StageCover σ β) : σ.card ≤ β.card := by
  refine Finset.card_le_card fun p hp => ?_
  rw [PMatch.mem_dom_iff] at hp ⊢
  rcases hp with ⟨h, hh⟩
  have hb := hc.dom_sub p (by simp [hh])
  cases hval : β.toFun p with
  | none => exact False.elim (hb hval)
  | some h' => exact ⟨h', rfl⟩

theorem StageCover.card_le_two_mul {σ β : PMatch m} (hc : StageCover σ β) :
    β.card ≤ 2 * σ.card := by
  have hsub : β.dom ⊆ σ.dom ∪ (σ.ran.image fun h =>
      match β.inv h with | some p => p | none => ⟨0, Nat.succ_pos m⟩) := by
    intro p hp
    rw [PMatch.mem_dom_iff] at hp
    rcases hp with ⟨h, hh⟩
    rw [Finset.mem_union]
    rcases hc.edge_touch p h hh with hp' | hh'
    · left; rw [PMatch.mem_dom_iff]
      cases hv : σ.toFun p with
      | none => exact False.elim (hp' hv)
      | some h0 => exact ⟨h0, rfl⟩
    · right
      rw [Finset.mem_image]
      refine ⟨h, ?_, ?_⟩
      · rw [PMatch.mem_ran_iff]
        cases hv : σ.inv h with
        | none => exact False.elim (hh' hv)
        | some p0 => exact ⟨p0, (σ.inv_eq_some_iff p0 h).mp hv⟩
      · simp [(β.inv_eq_some_iff p h).mpr hh]
  calc β.card = β.dom.card := rfl
    _ ≤ (σ.dom ∪ _).card := Finset.card_le_card hsub
    _ ≤ σ.dom.card + (σ.ran.image _).card := Finset.card_union_le _ _
    _ ≤ σ.dom.card + σ.ran.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * σ.card := by rw [σ.card_ran_eq_card, PMatch.card_eq]; omega

/-- Alternating path `p --(β)--> h₁ --(σ⁻¹)--> p₁ --(β)--> ... --(β)--> h` of `k` `σ⁻¹`-hops. -/
inductive AltPath (σ β : PMatch m) : Fin (m + 1) → Fin m → ℕ → Prop
  | base {p h} : β.toFun p = some h → AltPath σ β p h 0
  | step {p h₁ p₁ h k} :
      β.toFun p = some h₁ → σ.inv h₁ = some p₁ → AltPath σ β p₁ h k →
      AltPath σ β p h (k + 1)

theorem AltPath.cases_snoc {σ β : PMatch m} {p h k} (hp : AltPath σ β p h (k + 1)) :
    ∃ h₁ p₁, AltPath σ β p h₁ k ∧ σ.inv h₁ = some p₁ ∧ β.toFun p₁ = some h := by
  induction k generalizing p with
  | zero =>
    cases hp with
    | step hb0 hs0 hp' =>
      cases hp' with
      | base hb1 => exact ⟨_, _, .base hb0, hs0, hb1⟩
  | succ k ih =>
    cases hp with
    | step hb0 hs0 hp' =>
      obtain ⟨h₁, p₁, hmid, hs1, hb1⟩ := ih hp'
      exact ⟨h₁, p₁, .step hb0 hs0 hmid, hs1, hb1⟩

theorem AltPath.det_bwd {σ β : PMatch m} {p₁ p₂ h k₁ k₂}
    (hp1 : AltPath σ β p₁ h k₁) (hp2 : AltPath σ β p₂ h k₂)
    (hn1 : σ.toFun p₁ = none) (hn2 : σ.toFun p₂ = none) : p₁ = p₂ := by
  induction k₁ generalizing p₁ p₂ h k₂ with
  | zero =>
    cases hp1 with
    | base hb1 =>
      cases k₂ with
      | zero =>
        cases hp2 with
        | base hb2 => exact β.inj p₁ p₂ h hb1 hb2
      | succ k₂ =>
        obtain ⟨h', p', _, hs', hb'⟩ := hp2.cases_snoc
        have hpeq := β.inj p₁ p' h hb1 hb'
        subst hpeq
        have hpσ := (σ.inv_eq_some_iff p₁ h').mp hs'
        rw [hn1] at hpσ; exact nomatch hpσ
  | succ k₁ ih =>
    obtain ⟨h₁', p₁', hp1', hs1', hb1'⟩ := hp1.cases_snoc
    cases k₂ with
    | zero =>
      cases hp2 with
      | base hb2 =>
        have hpeq := β.inj p₂ p₁' h hb2 hb1'
        subst hpeq
        have hpσ := (σ.inv_eq_some_iff p₂ h₁').mp hs1'
        rw [hn2] at hpσ; exact nomatch hpσ
    | succ k₂ =>
      obtain ⟨h₂', p₂', hp2', hs2', hb2'⟩ := hp2.cases_snoc
      have hpeq := β.inj p₁' p₂' h hb1' hb2'
      subst hpeq
      have hheq := Option.some.inj
        (((σ.inv_eq_some_iff p₁' h₁').mp hs1').symm.trans ((σ.inv_eq_some_iff p₁' h₂').mp hs2'))
      subst hheq
      exact ih hp1' hp2' hn1 hn2

theorem AltPath.ran_mem {σ β : PMatch m} {p h k} (hp : AltPath σ β p h k) :
    β.inv h ≠ none := by
  induction hp with
  | base hb =>
    rw [ne_eq, β.inv_eq_none_iff]; push Not; exact ⟨_, hb⟩
  | step _ _ _ ih => exact ih

/-- Forward alternating walk from pigeon `p` to an external hole outside `ran(σ)`. -/
@[expose] def walkFwdAux (σ β : PMatch m) : ℕ → Fin (m + 1) → Option (Fin m)
  | 0, p =>
    match β.toFun p with
    | some h => if σ.inv h = none then some h else none
    | none => none
  | fuel + 1, p =>
    match β.toFun p with
    | some h =>
      match σ.inv h with
      | none => some h
      | some p' => walkFwdAux σ β fuel p'
    | none => none

theorem walkFwdAux_eq_some_iff (σ β : PMatch m) (fuel : ℕ) (p : Fin (m + 1)) (h : Fin m) :
    walkFwdAux σ β fuel p = some h ↔ ∃ k ≤ fuel, AltPath σ β p h k ∧ σ.inv h = none := by
  induction fuel generalizing p with
  | zero =>
    simp only [walkFwdAux, Nat.le_zero, exists_eq_left]
    cases hb : β.toFun p with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hp, _⟩; cases hp with | base hb' => rw [hb] at hb'; exact nomatch hb'
    | some h' =>
      by_cases hn : σ.inv h' = none
      · simp only [hn, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨.base hb, hn⟩
        · rintro ⟨hp, _⟩; cases hp with | base hb' => exact Option.some.inj (hb.symm.trans hb')
      · simp only [hn, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hp, hn'⟩
        cases hp with
        | base hb' =>
          have hEq := Option.some.inj (hb.symm.trans hb'); subst hEq; exact hn hn'
  | succ fuel ih =>
    simp only [walkFwdAux]
    cases hb : β.toFun p with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨k, _, hp, _⟩
      cases hp with
      | base hb' => rw [hb] at hb'; exact nomatch hb'
      | step hb' _ _ => rw [hb] at hb'; exact nomatch hb'
    | some h' =>
      dsimp only
      cases hs : σ.inv h' with
      | none =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨0, Nat.zero_le _, .base hb, hs⟩
        · rintro ⟨k, _, hp, _⟩
          cases hp with
          | base hb' => exact Option.some.inj (hb.symm.trans hb')
          | step hb' hs' _ =>
            have hEq := Option.some.inj (hb.symm.trans hb')
            subst hEq; rw [hs] at hs'; exact nomatch hs'
      | some p' =>
        dsimp only
        rw [ih p']
        constructor
        · rintro ⟨k, hk, hp, hn⟩
          exact ⟨k + 1, Nat.succ_le_succ hk, .step hb hs hp, hn⟩
        · rintro ⟨k, hk, hp, hn⟩
          cases hp with
          | base hb' =>
            have hEq := Option.some.inj (hb.symm.trans hb')
            subst hEq; rw [hn] at hs; exact nomatch hs
          | step hb' hs' hp' =>
            have hEq := Option.some.inj (hb.symm.trans hb')
            subst hEq
            have hpEq := Option.some.inj (hs.symm.trans hs')
            subst hpEq
            exact ⟨_, Nat.le_of_succ_le_succ hk, hp', hn⟩

/-- For `p ∈ dom(β) \ dom(σ)`, the alternating walk terminates within `σ.card` steps. -/
theorem walkFwdAux_isSome {σ β : PMatch m} (hc : StageCover σ β) {p : Fin (m + 1)}
    (hb : β.toFun p ≠ none) (hs : σ.toFun p = none) :
    ∃ h, walkFwdAux σ β σ.card p = some h := by
  by_contra hnone
  push Not at hnone
  let step : Fin (m + 1) → Option (Fin (m + 1)) := fun q => (β.toFun q).bind σ.inv
  let iter : ℕ → Option (Fin (m + 1)) := fun k =>
    Nat.rec (some p) (fun _ acc => acc.bind step) k
  have hstep_inj : ∀ q₁ q₂ r, step q₁ = some r → step q₂ = some r → q₁ = q₂ := by
    intro q₁ q₂ r h1 h2
    simp only [step] at h1 h2
    cases hb1 : β.toFun q₁ with
    | none => simp [hb1] at h1
    | some v₁ =>
      cases hb2 : β.toFun q₂ with
      | none => simp [hb2] at h2
      | some v₂ =>
        simp only [hb1, hb2, Option.bind_some] at h1 h2
        have hv : v₁ = v₂ := Option.some.inj
          (((σ.inv_eq_some_iff r v₁).mp h1).symm.trans ((σ.inv_eq_some_iff r v₂).mp h2))
        subst hv
        exact β.inj q₁ q₂ v₁ hb1 hb2
  have hwalk_none : ∀ k ≤ σ.card,
      ∃ q, iter k = some q ∧ (k = 0 → q = p) ∧ (1 ≤ k → q ∈ σ.dom) ∧
        walkFwdAux σ β (σ.card - k) q = none := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨p, rfl, fun _ => rfl, fun h => by omega, ?_⟩
      cases hw : walkFwdAux σ β (σ.card - 0) p with
      | none => rfl
      | some h => exact False.elim (hnone h (by simpa using hw))
    | succ k ih =>
      obtain ⟨q, hq, hq0, hqdom, hwn⟩ := ih (by omega)
      have hqb : β.toFun q ≠ none := by
        cases k with
        | zero => rw [hq0 rfl]; exact hb
        | succ k' =>
          have hqd : q ∈ σ.dom := hqdom (by omega)
          rw [PMatch.mem_dom_iff] at hqd
          rcases hqd with ⟨h0, hh0⟩
          exact hc.dom_sub q (by simp [hh0])
      have hsub : σ.card - k = (σ.card - (k + 1)) + 1 := by omega
      rw [hsub, walkFwdAux] at hwn
      cases hbq : β.toFun q with
      | none => exact False.elim (hqb hbq)
      | some h0 =>
        simp only [hbq] at hwn
        cases hs0 : σ.inv h0 with
        | none => simp [hs0] at hwn
        | some q' =>
          simp only [hs0] at hwn
          refine ⟨q', ?_, fun h => by omega, fun _ => ?_, hwn⟩
          · change (iter k).bind step = some q'
            rw [hq]; simp [step, hbq, hs0]
          · rw [PMatch.mem_dom_iff]; exact ⟨h0, (σ.inv_eq_some_iff q' h0).mp hs0⟩
  have hiter_dom : ∀ i : Fin (σ.card + 1),
      ∃ q : { x // x ∈ σ.dom }, iter (i.1 + 1) = some q.1 := by
    intro ⟨i, hi⟩
    by_cases hilt : i < σ.card
    · obtain ⟨q, hq, _, hdom, _⟩ := hwalk_none (i + 1) (by omega)
      exact ⟨⟨q, hdom (by omega)⟩, hq⟩
    · have heq : i = σ.card := by omega
      subst heq
      obtain ⟨q, hq, hq0, hdom, hwn⟩ := hwalk_none σ.card le_rfl
      have hqb : β.toFun q ≠ none := by
        cases hc0 : σ.card with
        | zero => rw [hq0 hc0]; exact hb
        | succ k' =>
          have hqd : q ∈ σ.dom := hdom (by omega)
          rw [PMatch.mem_dom_iff] at hqd
          rcases hqd with ⟨h0, hh0⟩
          exact hc.dom_sub q (by simp [hh0])
      rw [Nat.sub_self, walkFwdAux] at hwn
      cases hbq : β.toFun q with
      | none => exact False.elim (hqb hbq)
      | some h0 =>
        simp only [hbq] at hwn
        cases hs0 : σ.inv h0 with
        | none => simp [hs0] at hwn
        | some q' =>
          refine ⟨⟨q', ?_⟩, ?_⟩
          · rw [PMatch.mem_dom_iff]; exact ⟨h0, (σ.inv_eq_some_iff q' h0).mp hs0⟩
          · change (iter σ.card).bind step = some q'
            rw [hq]; simp [step, hbq, hs0]
  choose f hf using hiter_dom
  have hlt : Fintype.card { x // x ∈ σ.dom } < Fintype.card (Fin (σ.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hiter_cancel : ∀ a b, iter (a + 1) = iter (b + 1) →
      (∃ x, iter (a + 1) = some x) → iter a = iter b := by
    intro a b heq ⟨x, hx⟩
    have hax : (iter a).bind step = some x := hx
    have hbx : (iter b).bind step = some x := heq.symm.trans hx
    cases ha : iter a with
    | none => simp [ha] at hax
    | some qa =>
      cases hb' : iter b with
      | none => simp [hb'] at hbx
      | some qb =>
        simp only [ha, hb', Option.bind_some] at hax hbx
        exact congrArg some (hstep_inj qa qb x hax hbx)
  have hdesc : ∀ a d, iter (a + d) = iter a → (∀ k ≤ a, ∃ x, iter (k + d) = some x) →
      iter d = iter 0 := by
    intro a d heq hsome
    induction a with
    | zero => simpa using heq
    | succ a ih =>
      apply ih
      · have h1 : iter (a + d + 1) = iter (a + 1) := by
          simpa [Nat.add_assoc, Nat.add_comm 1 d] using heq
        exact hiter_cancel (a + d) a h1 (by
          have := hsome (a + 1) le_rfl
          simpa [Nat.add_assoc, Nat.add_comm 1 d] using this)
      · intro k hk; exact hsome k (Nat.le_succ_of_le hk)
  have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hcol : ∀ a b : Fin (σ.card + 1), a.1 < b.1 → f a = f b → False := by
    intro a b hab hfab
    have heq_it : iter (a.1 + 1 + (b.1 - a.1)) = iter (a.1 + 1) := by
      have : a.1 + 1 + (b.1 - a.1) = b.1 + 1 := by omega
      rw [this, hf b, hf a, hfab]
    have hsome : ∀ k ≤ a.1 + 1, ∃ x, iter (k + (b.1 - a.1)) = some x := by
      intro k hk
      have hle : k + (b.1 - a.1) - 1 < σ.card + 1 := by omega
      refine ⟨(f ⟨k + (b.1 - a.1) - 1, hle⟩).1, ?_⟩
      have hidx : (k + (b.1 - a.1) - 1) + 1 = k + (b.1 - a.1) := by omega
      have hfk := hf ⟨k + (b.1 - a.1) - 1, hle⟩
      rw [hidx] at hfk
      exact hfk
    have h0 := hdesc (a.1 + 1) (b.1 - a.1) heq_it hsome
    have hd_lt : b.1 - a.1 - 1 < σ.card + 1 := by omega
    have hidx : (b.1 - a.1 - 1) + 1 = b.1 - a.1 := by omega
    have hfd := hf ⟨b.1 - a.1 - 1, hd_lt⟩
    rw [hidx, h0] at hfd
    have hp_eq : p = (f ⟨b.1 - a.1 - 1, hd_lt⟩).1 := Option.some.inj hfd
    have hp_dom : p ∈ σ.dom := hp_eq ▸ (f ⟨b.1 - a.1 - 1, hd_lt⟩).2
    rw [PMatch.mem_dom_iff] at hp_dom
    rcases hp_dom with ⟨h0, hh0⟩
    rw [hs] at hh0; exact nomatch hh0
  rcases Nat.lt_or_gt_of_ne hne_val with hlt_ij | hgt_ij
  · exact hcol i j hlt_ij hfeq
  · exact hcol j i hgt_ij hfeq.symm

/-- Swapped stage matching `σ* = swapMatch σ β`: equals `σ` on `dom(σ)` and follows
`walkFwdAux σ β σ.card` on `dom(β) \ dom(σ)`. -/
@[expose] def swapMatch (σ β : PMatch m) : PMatch m where
  toFun p :=
    match σ.toFun p with
    | some h => some h
    | none => walkFwdAux σ β σ.card p
  inj p₁ p₂ h h1 h2 := by
    cases hs1 : σ.toFun p₁ with
    | some v₁ =>
      simp only [hs1] at h1
      rcases Option.some.inj h1 with rfl
      cases hs2 : σ.toFun p₂ with
      | some v₂ =>
        simp only [hs2] at h2
        rcases Option.some.inj h2 with rfl
        exact σ.inj p₁ p₂ v₂ hs1 hs2
      | none =>
        simp only [hs2] at h2
        rw [walkFwdAux_eq_some_iff] at h2
        rcases h2 with ⟨_, _, _, hinv⟩
        exact False.elim ((σ.inv_eq_none_iff v₁).mp hinv p₁ hs1)
    | none =>
      simp only [hs1] at h1
      rw [walkFwdAux_eq_some_iff] at h1
      rcases h1 with ⟨k₁, _, hp₁, hinv₁⟩
      cases hs2 : σ.toFun p₂ with
      | some v₂ =>
        simp only [hs2] at h2
        rcases Option.some.inj h2 with rfl
        exact False.elim ((σ.inv_eq_none_iff v₂).mp hinv₁ p₂ hs2)
      | none =>
        simp only [hs2] at h2
        rw [walkFwdAux_eq_some_iff] at h2
        rcases h2 with ⟨k₂, _, hp₂, _⟩
        exact AltPath.det_bwd hp₁ hp₂ hs1 hs2

theorem swapMatch_extends (σ β : PMatch m) : (swapMatch σ β).Extends σ := by
  intro p h hp
  simp [swapMatch, hp]

theorem swapMatch_dom_eq {σ β : PMatch m} (hc : StageCover σ β) :
    (swapMatch σ β).dom = β.dom := by
  ext p
  simp only [PMatch.mem_dom_iff, swapMatch]
  constructor
  · rintro ⟨h, hh⟩
    cases hs : σ.toFun p with
    | some _ =>
      have hb := hc.dom_sub p (by simp [hs])
      cases hv : β.toFun p with
      | none => exact False.elim (hb hv)
      | some h' => exact ⟨h', rfl⟩
    | none =>
      simp only [hs] at hh
      rw [walkFwdAux_eq_some_iff] at hh
      rcases hh with ⟨_, _, hp, _⟩
      cases hp with
      | base hb => exact ⟨_, hb⟩
      | step hb _ _ => exact ⟨_, hb⟩
  · rintro ⟨h, hh⟩
    cases hs : σ.toFun p with
    | some v => exact ⟨v, rfl⟩
    | none => exact walkFwdAux_isSome hc (by simp [hh]) hs

theorem swapMatch_card_eq {σ β : PMatch m} (hc : StageCover σ β) :
    (swapMatch σ β).card = β.card := by
  simp only [PMatch.card_eq, swapMatch_dom_eq hc]

theorem swapMatch_ran_sub {σ β : PMatch m} (hc : StageCover σ β) :
    (swapMatch σ β).ran ⊆ β.ran := by
  intro h hh
  rw [PMatch.mem_ran_iff] at hh ⊢
  rcases hh with ⟨p, hp⟩
  simp only [swapMatch] at hp
  cases hs : σ.toFun p with
  | some v =>
    simp only [hs, Option.some.injEq] at hp; subst hp
    have hinv : σ.inv v ≠ none := by
      rw [ne_eq, σ.inv_eq_none_iff]; push Not; exact ⟨p, hs⟩
    have hb := hc.ran_sub v hinv
    cases hv : β.inv v with
    | none => exact False.elim (hb hv)
    | some p' => exact ⟨p', (β.inv_eq_some_iff p' v).mp hv⟩
  | none =>
    simp only [hs] at hp
    rw [walkFwdAux_eq_some_iff] at hp
    rcases hp with ⟨_, _, hpath, _⟩
    have hb := hpath.ran_mem
    cases hv : β.inv h with
    | none => exact False.elim (hb hv)
    | some p' => exact ⟨p', (β.inv_eq_some_iff p' h).mp hv⟩

theorem swapMatch_ran_eq {σ β : PMatch m} (hc : StageCover σ β) :
    (swapMatch σ β).ran = β.ran := by
  refine Finset.eq_of_subset_of_card_le (swapMatch_ran_sub hc) ?_
  rw [(swapMatch σ β).card_ran_eq_card, β.card_ran_eq_card, swapMatch_card_eq hc]

theorem swapMatch_disjoint {ρ σ β : PMatch m} (hc : StageCover σ β) (hd : ρ.Disjoint β) :
    ρ.Disjoint (swapMatch σ β) := by
  refine ⟨fun p => ?_, fun h => ?_⟩
  · rcases hd.1 p with h1 | h2
    · exact Or.inl h1
    · right
      by_contra hne
      have hp : p ∈ (swapMatch σ β).dom := by
        rw [PMatch.mem_dom_iff]
        cases hv : (swapMatch σ β).toFun p with
        | none => exact False.elim (hne hv)
        | some v => exact ⟨v, rfl⟩
      rw [swapMatch_dom_eq hc, PMatch.mem_dom_iff] at hp
      rcases hp with ⟨v, hv⟩; rw [h2] at hv; exact nomatch hv
  · rcases hd.2 h with h1 | h2
    · exact Or.inl h1
    · right
      by_contra hne
      have hh : h ∈ (swapMatch σ β).ran := by
        rw [PMatch.mem_ran_iff]
        cases hv : (swapMatch σ β).inv h with
        | none => exact False.elim (hne hv)
        | some p => exact ⟨p, ((swapMatch σ β).inv_eq_some_iff p h).mp hv⟩
      rw [swapMatch_ran_eq hc, PMatch.mem_ran_iff] at hh
      rcases hh with ⟨p, hp⟩
      exact (β.inv_eq_none_iff h).mp h2 p hp

/-- Restrict `β` to edges whose hole lies in `ran(σ)`. -/
@[expose] def restrictRan (σ β : PMatch m) : PMatch m where
  toFun p :=
    match β.toFun p with
    | some h => if σ.inv h ≠ none then some h else none
    | none => none
  inj p₁ p₂ h h1 h2 := by
    cases hb1 : β.toFun p₁ with
    | none => simp [hb1] at h1
    | some v₁ =>
      cases hb2 : β.toFun p₂ with
      | none => simp [hb2] at h2
      | some v₂ =>
        simp only [hb1, hb2] at h1 h2
        split_ifs at h1 h2
        rcases Option.some.inj h1 with rfl
        rcases Option.some.inj h2 with rfl
        exact β.inj p₁ p₂ _ hb1 hb2

theorem restrictRan_toFun (σ β : PMatch m) (p : Fin (m + 1)) :
    (restrictRan σ β).toFun p =
      match β.toFun p with
      | some h => if σ.inv h ≠ none then some h else none
      | none => none := rfl

/-- Follow `β_in` then `σ⁻¹` from pigeon `p` until hitting a pigeon where `β_in` is `none`. -/
@[expose] def walkInEnd (σ βin : PMatch m) : ℕ → Fin (m + 1) → Fin (m + 1)
  | 0, p => p
  | fuel + 1, p =>
    match βin.toFun p with
    | none => p
    | some h =>
      match σ.inv h with
      | none => p
      | some p' => walkInEnd σ βin fuel p'

theorem walkInEnd_altPath {σ β : PMatch m} {p p_end : Fin (m + 1)} {h : Fin m} {k fuel : ℕ}
    (hp : AltPath σ β p h k) (hn : σ.inv h = none) (hfuel : k ≤ fuel)
    (hend : β.toFun p_end = some h) :
    walkInEnd σ (restrictRan σ β) fuel p = p_end := by
  induction hp generalizing fuel with
  | @base p0 h0 hb0 =>
    have hpeq : p0 = p_end := β.inj p0 p_end h0 hb0 hend
    subst hpeq
    cases fuel with
    | zero => rfl
    | succ fuel' => simp [walkInEnd, restrictRan, hb0, hn]
  | @step p0 h1 p1 h0 k0 hb1 hs1 hp' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hrb : (restrictRan σ β).toFun p0 = some h1 := by
        simp [restrictRan, hb1, hs1]
      simp only [walkInEnd, hrb, hs1]
      exact ih hn (Nat.le_of_succ_le_succ hfuel) hend

/-- Reconstruct `β.toFun` from `σ`, `βin = restrictRan σ β`, and any matching `τ` extending
`swapMatch σ β`. -/
@[expose] def recoverBetaFun (σ βin τ : PMatch m) (p : Fin (m + 1)) : Option (Fin m) :=
  let extPairs : List (Fin (m + 1) × Fin m) :=
    (List.finRange (m + 1)).filterMap fun p' =>
      if (βin.toFun p').isSome && (σ.toFun p').isNone then
        (τ.toFun p').map fun h => (walkInEnd σ βin σ.card p', h)
      else none
  match βin.toFun p with
  | some h => some h
  | none => (extPairs.find? fun x => x.1 == p).map Prod.snd

theorem recoverBetaFun_eq {σ β τ : PMatch m} (hc : StageCover σ β)
    (hext : τ.Extends (swapMatch σ β)) (p : Fin (m + 1)) :
    recoverBetaFun σ (restrictRan σ β) τ p = β.toFun p := by
  unfold recoverBetaFun
  dsimp only
  set extPairs : List (Fin (m + 1) × Fin m) :=
    (List.finRange (m + 1)).filterMap fun p' =>
      if ((restrictRan σ β).toFun p').isSome && (σ.toFun p').isNone then
        (τ.toFun p').map fun h => (walkInEnd σ (restrictRan σ β) σ.card p', h)
      else none
  have hext_sound : ∀ x ∈ extPairs, β.toFun x.1 = some x.2 := by
    intro ⟨q, h⟩ hmem
    simp only [extPairs, List.mem_filterMap, List.mem_finRange, true_and] at hmem
    rcases hmem with ⟨p', hp'⟩
    split_ifs at hp' with hcond
    rw [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at hcond
    rcases hcond with ⟨⟨h1, hh1⟩, hs_none⟩
    have hb_ne : β.toFun p' ≠ none := by
      intro hn; simp [restrictRan, hn] at hh1
    obtain ⟨hstar, hw⟩ := walkFwdAux_isSome hc hb_ne hs_none
    have hsw : (swapMatch σ β).toFun p' = some hstar := by simp [swapMatch, hs_none, hw]
    have hτp : τ.toFun p' = some hstar := hext p' hstar hsw
    simp only [hτp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp'
    rcases hp' with ⟨rfl, rfl⟩
    obtain ⟨k, hk, hpath, hinv_none⟩ := (walkFwdAux_eq_some_iff σ β σ.card p' hstar).mp hw
    have hran := hpath.ran_mem
    cases hbi : β.inv hstar with
    | none => exact False.elim (hran hbi)
    | some p_end =>
      have hend : β.toFun p_end = some hstar := (β.inv_eq_some_iff p_end hstar).mp hbi
      rw [walkInEnd_altPath hpath hinv_none hk hend]
      exact hend
  cases hbi : (restrictRan σ β).toFun p with
  | some h =>
    simp only [restrictRan] at hbi
    cases hbp : β.toFun p with
    | none => simp [hbp] at hbi
    | some h' =>
      simp only [hbp] at hbi
      split_ifs at hbi
      rcases Option.some.inj hbi with rfl
      rfl
  | none =>
    cases hbp : β.toFun p with
    | none =>
      cases hfind : extPairs.find? (fun x => x.1 == p) with
      | none => simp
      | some x =>
        have hxmem := List.mem_of_find?_eq_some hfind
        have hxeq : x.1 = p := by simpa [beq_iff_eq] using List.find?_some hfind
        have hbx := hext_sound x hxmem
        rw [hxeq, hbp] at hbx
        exact nomatch hbx
    | some h =>
      have hs_inv_none : σ.inv h = none := by
        simp only [restrictRan, hbp] at hbi
        by_contra hne
        simp [hne] at hbi
      have hmem_ran : h ∈ (swapMatch σ β).ran := by
        rw [swapMatch_ran_eq hc, PMatch.mem_ran_iff]
        exact ⟨p, hbp⟩
      rw [PMatch.mem_ran_iff] at hmem_ran
      rcases hmem_ran with ⟨p', hp'⟩
      have hs_p'_none : σ.toFun p' = none := by
        cases hv : σ.toFun p' with
        | none => rfl
        | some h0 =>
          simp only [swapMatch, hv, Option.some.injEq] at hp'
          subst hp'
          exact False.elim ((σ.inv_eq_none_iff h0).mp hs_inv_none p' hv)
      have hw : walkFwdAux σ β σ.card p' = some h := by
        simpa [swapMatch, hs_p'_none] using hp'
      obtain ⟨k, hk, hpath, _⟩ := (walkFwdAux_eq_some_iff σ β σ.card p' h).mp hw
      have hrest_some : ((restrictRan σ β).toFun p').isSome = true := by
        cases hpath with
        | base hb0 =>
          rcases hc.edge_touch p' h hb0 with h1 | h2
          · exact False.elim (h1 hs_p'_none)
          · exact False.elim (h2 hs_inv_none)
        | @step _ h1 p1 _ _ hb1 hs1 _ =>
          have h1ne : σ.inv h1 ≠ none := by simp [hs1]
          simp [restrictRan, hb1, h1ne]
      have hτp' : τ.toFun p' = some h := hext p' h hp'
      have hwalk_end : walkInEnd σ (restrictRan σ β) σ.card p' = p :=
        walkInEnd_altPath hpath hs_inv_none hk hbp
      have hph_mem : (p, h) ∈ extPairs := by
        simp only [extPairs, List.mem_filterMap, List.mem_finRange, true_and]
        refine ⟨p', ?_⟩
        simp [hrest_some, hs_p'_none, hτp', hwalk_end]
      cases hfind : extPairs.find? (fun x => x.1 == p) with
      | none =>
        have hno := List.find?_eq_none.mp hfind (p, h) hph_mem
        simp at hno
      | some x =>
        have hxmem := List.mem_of_find?_eq_some hfind
        have hxeq : x.1 = p := by simpa [beq_iff_eq] using List.find?_some hfind
        have hbx := hext_sound x hxmem
        rw [hxeq, hbp] at hbx
        simpa using hbx.symm

/-- Replace `swapMatch σ β` by `β` inside `τ`, returning `some` when consistent. -/
@[expose] def replaceStage (τ β : PMatch m) : Option (PMatch m) :=
  ofFunChecked fun p => match β.toFun p with | some h => some h | none => τ.toFun p

theorem replaceStage_union {ρ σ β rem : PMatch m}
    (hc : StageCover σ β)
    (hρβ : ρ.Disjoint β) (hρrem : ρ.Disjoint rem) (hβrem : β.Disjoint rem) :
    let σs := swapMatch σ β
    have hρσs : ρ.Disjoint σs := swapMatch_disjoint hc hρβ
    have hσsrem : σs.Disjoint rem := disjoint_symm (swapMatch_disjoint hc (disjoint_symm hβrem))
    let τ := (ρ.union σs hρσs.consistent).union rem
      (disjoint_union_right hρσs hρrem hσsrem).consistent
    replaceStage τ β =
      some ((ρ.union β hρβ.consistent).union rem
        (disjoint_union_right hρβ hρrem hβrem).consistent) := by
  intro σs hρσs hσsrem τ
  apply ofFunChecked_eq_some
  intro p
  simp only [τ, PMatch.union_toFun]
  cases hb : β.toFun p with
  | some h =>
    have hρp : ρ.toFun p = none := by
      rcases hρβ.1 p with h1 | h2
      · exact h1
      · rw [hb] at h2; exact nomatch h2
    simp [hρp]
  | none =>
    have hσsp : σs.toFun p = none := by
      by_contra hne
      have hp : p ∈ σs.dom := by
        rw [PMatch.mem_dom_iff]
        cases hv : σs.toFun p with
        | none => exact False.elim (hne hv)
        | some v => exact ⟨v, rfl⟩
      rw [swapMatch_dom_eq hc, PMatch.mem_dom_iff] at hp
      rcases hp with ⟨v, hv⟩; rw [hb] at hv; exact nomatch hv
    simp [hσsp]

end SwapMatch

/-! ## Deep stage trace extraction from `canonTree` -/


end Papers.arxiv_2504_03320
