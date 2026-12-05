module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.MarkedFraisseLimit
import Mathlib.Data.Nat.Nth

/-!
# Counterexample to Generalized Fraïssé Existence Without Countable Embedding Orbits

Constructs a compiling counterexample (`exists_markedClass_without_countable_emb_no_limit`) to
Theorem 2.4 of Katrin Tent (`arXiv:2502.14813`) when infinite
marked structures are allowed without bounding the number of `Aut(B)`-orbits of marked embeddings
`A -> B` (`IsMarkedFraisse.countable_emb_quot`): the class `sharpClass` on `ULift (Nat ⊕ Fin n)`
with distances in `{1, 3/2, 2, 5/2}` is nonempty, essentially countable, has `Set.univ`
distinguished, and satisfies `(HP)`, `(JEP)`, and `(AP)`, yet admits no marked Fraïssé limit.

## Main declarations

- `exists_markedClass_without_countable_emb_no_limit`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{def:marked Fraisse class}`, `\label{thm:generalized Fraisse}`.

## Formalization Notes

Documents and proves sharpness of the countable embedding-orbit repair in
`README.md#formalization-notes`.
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2502_14813

universe u

/-! ### Sharpness of Countable Embedding Orbits -/

section Sharpness

private abbrev sharpCarrier (n : ℕ) : Type u := ULift.{u} (ℕ ⊕ Fin n)

private noncomputable def sharpDist {n : ℕ} (p : Fin n → Set ℕ)
    (x y : sharpCarrier.{u} n) : ℝ := by
  classical
  exact if x = y then 0
    else match x.down, y.down with
      | Sum.inl k, Sum.inr i | Sum.inr i, Sum.inl k => if k ∈ p i then 3 / 2 else 5 / 2
      | Sum.inl _, Sum.inl _ => 2
      | Sum.inr _, Sum.inr _ => 3

private lemma sharpDist_self {n : ℕ} (p : Fin n → Set ℕ) (x : sharpCarrier.{u} n) :
    sharpDist p x x = 0 := by classical simp [sharpDist]

private lemma sharpDist_ge_of_ne {n : ℕ} (p : Fin n → Set ℕ)
    {x y : sharpCarrier.{u} n} (h : x ≠ y) : (3 / 2 : ℝ) ≤ sharpDist p x y := by
  classical simp only [sharpDist, ite_eq_right h]; rcases x with ⟨k | i⟩ <;> rcases y with ⟨k' | i'⟩
  · norm_num
  · by_cases hk : k ∈ p i' <;> simp [hk]; norm_num
  · by_cases hk : k' ∈ p i <;> simp [hk]; norm_num
  · norm_num

private lemma sharpDist_le_three {n : ℕ} (p : Fin n → Set ℕ)
    (x y : sharpCarrier.{u} n) : sharpDist p x y ≤ 3 := by
  classical by_cases h : x = y
  · subst h; rw [sharpDist_self]; norm_num
  · simp only [sharpDist, ite_eq_right h]; rcases x with ⟨k | i⟩ <;> rcases y with ⟨k' | i'⟩
    · norm_num
    · by_cases hk : k ∈ p i' <;> simp [hk]; norm_num
    · by_cases hk : k' ∈ p i <;> simp [hk]; norm_num
    · norm_num

@[instance_reducible]
private noncomputable def sharpMetricSpace {n : ℕ} (p : Fin n → Set ℕ) :
    MetricSpace (sharpCarrier.{u} n) :=
  let _ : TopologicalSpace (sharpCarrier.{u} n) := ⊥
  let _ : DiscreteTopology (sharpCarrier.{u} n) := ⟨rfl⟩
  MetricSpace.ofDistTopology (sharpDist p) (sharpDist_self p)
    (fun x y ↦ by
      classical by_cases h : x = y
      · subst h; rfl
      · simp only [sharpDist, ite_eq_right h, ite_eq_right (Ne.symm h)]
        rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rfl)
    (fun x y z ↦ by
      by_cases hxz : x = z
      · subst hxz; rw [sharpDist_self]
        by_cases hxy : x = y
        · subst hxy; rw [sharpDist_self]; norm_num
        · linarith [sharpDist_ge_of_ne p hxy, sharpDist_ge_of_ne p (Ne.symm hxy)]
      · by_cases hxy : x = y
        · subst hxy; rw [sharpDist_self, zero_add]
        · by_cases hyz : y = z
          · subst hyz; rw [sharpDist_self, add_zero]
          · linarith [sharpDist_ge_of_ne p hxy, sharpDist_ge_of_ne p hyz, sharpDist_le_three p x z])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
        by_cases hxy : x = y
        · exact hxy ▸ hx
        · exfalso; linarith [sharpDist_ge_of_ne p hxy]⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun x y h ↦ by by_contra hne; linarith [sharpDist_ge_of_ne p hne])

private def sharpSet {n : ℕ} (S : Set (Fin n)) : Set (sharpCarrier.{u} n) :=
  {x | match x.down with | Sum.inl _ => True | Sum.inr i => i ∈ S}

private def sharpDistinguished (n : ℕ) : Set (Set (sharpCarrier.{u} n)) :=
  {A | ∃ S : Set (Fin n), A = sharpSet.{u} S}

private noncomputable def sharpSpace {n : ℕ} (p : Fin n → Set ℕ) : MarkedMetricSpace.{u} where
  carrier := sharpCarrier.{u} n
  metricSpace := sharpMetricSpace p
  distinguished := sharpDistinguished.{u} n
  countable_distinguished := by
    have _ : Finite (Set (Fin n)) := inferInstance
    have _ : Countable (Set (Fin n)) := inferInstance
    refine (Set.countable_range (sharpSet.{u} (n := n))).mono ?_
    rintro _ ⟨S, rfl⟩; exact ⟨S, rfl⟩
  inter_mem := by
    rintro A B ⟨S₁, rfl⟩ ⟨S₂, rfl⟩ _
    refine ⟨S₁ ∩ S₂, ?_⟩; ext x; rcases x with ⟨k | i⟩
    · change ((ULift.up (Sum.inl k) : sharpCarrier.{u} n) ∈ sharpSet.{u} S₁ ∧
        (ULift.up (Sum.inl k) : sharpCarrier.{u} n) ∈ sharpSet.{u} S₂) ↔ _
      exact iff_of_true ⟨trivial, trivial⟩ trivial
    · rfl

private abbrev sharpInl {n : ℕ} (p : Fin n → Set ℕ) (k : ℕ) : sharpSpace.{u} p :=
  ULift.up (Sum.inl k)

private abbrev sharpInr {n : ℕ} (p : Fin n → Set ℕ) (i : Fin n) : sharpSpace.{u} p :=
  ULift.up (Sum.inr i)

private lemma sharpSpace_dist_inl_inr {n : ℕ} (p : Fin n → Set ℕ) (k : ℕ) (i : Fin n) :
    @dist (sharpSpace.{u} p) _ (sharpInl p k) (sharpInr p i) =
      by classical exact if k ∈ p i then (3 / 2 : ℝ) else 5 / 2 := by
  classical change sharpDist p (ULift.up (Sum.inl k)) (ULift.up (Sum.inr i)) = _
  have hne : (ULift.up (Sum.inl k) : sharpCarrier.{u} n) ≠ ULift.up (Sum.inr i) :=
    fun h ↦ by cases congrArg ULift.down h
  simp only [sharpDist, ite_eq_right hne]

private lemma sharpSpace_dist_inl_inl {n : ℕ} (p : Fin n → Set ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    @dist (sharpSpace.{u} p) _ (sharpInl p k₁) (sharpInl p k₂) = 2 := by
  classical change sharpDist p (ULift.up (Sum.inl k₁)) (ULift.up (Sum.inl k₂)) = 2
  have hne' : (ULift.up (Sum.inl k₁) : sharpCarrier.{u} n) ≠ ULift.up (Sum.inl k₂) :=
    fun h ↦ hne (Sum.inl.inj (congrArg ULift.down h))
  rw [sharpDist, ite_eq_right hne']

private lemma sharpSpace_dist_inr_inr {n : ℕ} (p : Fin n → Set ℕ) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    @dist (sharpSpace.{u} p) _ (sharpInr p i₁) (sharpInr p i₂) = 3 := by
  classical change sharpDist p (ULift.up (Sum.inr i₁)) (ULift.up (Sum.inr i₂)) = 3
  have hne' : (ULift.up (Sum.inr i₁) : sharpCarrier.{u} n) ≠ ULift.up (Sum.inr i₂) :=
    fun h ↦ hne (Sum.inr.inj (congrArg ULift.down h))
  rw [sharpDist, ite_eq_right hne']

private lemma sharpSpace_univ_mem {n : ℕ} (p : Fin n → Set ℕ) :
    Set.univ ∈ (sharpSpace.{u} p).distinguished := by
  refine ⟨Set.univ, ?_⟩; ext x; rcases x with ⟨k | i⟩ <;> exact iff_of_true trivial trivial

private def sharpMap {m n : ℕ} (pm : Fin m → Set ℕ) (pD : Fin n → Set ℕ)
    (b : ℕ ≃ ℕ) (g : Fin m ↪ Fin n) (x : sharpSpace.{u} pm) : sharpSpace.{u} pD :=
  ULift.up (Sum.map b g x.down)

private lemma sharpMap_isometry {m n : ℕ} {pm : Fin m → Set ℕ} {pD : Fin n → Set ℕ}
    (b : ℕ ≃ ℕ) (g : Fin m ↪ Fin n) (hpb : ∀ k i, b k ∈ pD (g i) ↔ k ∈ pm i) :
    Isometry (sharpMap.{u} pm pD b g) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_; classical
  have hf_inl : ∀ k : ℕ, sharpMap.{u} pm pD b g (sharpInl pm k) = sharpInl pD (b k) :=
    fun _ ↦ rfl
  have hf_inr : ∀ i : Fin m, sharpMap.{u} pm pD b g (sharpInr pm i) = sharpInr pD (g i) :=
    fun _ ↦ rfl
  rcases hx : (x : sharpCarrier.{u} m).down with k₁ | i₁ <;>
    rcases hy : (y : sharpCarrier.{u} m).down with k₂ | i₂
  · rw [show x = sharpInl pm k₁ from ULift.ext hx, show y = sharpInl pm k₂ from ULift.ext hy,
      hf_inl, hf_inl]
    by_cases h : k₁ = k₂
    · subst h; rw [dist_self, dist_self]
    · exact (sharpSpace_dist_inl_inl pD (b.injective.ne h)).trans
        (sharpSpace_dist_inl_inl pm h).symm
  · rw [show x = sharpInl pm k₁ from ULift.ext hx, show y = sharpInr pm i₂ from ULift.ext hy,
      hf_inl, hf_inr]
    simp only [sharpSpace_dist_inl_inr pD, sharpSpace_dist_inl_inr pm, hpb]
  · rw [show x = sharpInr pm i₁ from ULift.ext hx, show y = sharpInl pm k₂ from ULift.ext hy,
      hf_inr, hf_inl, dist_comm, dist_comm (sharpInr pm i₁)]
    simp only [sharpSpace_dist_inl_inr pD, sharpSpace_dist_inl_inr pm, hpb]
  · rw [show x = sharpInr pm i₁ from ULift.ext hx, show y = sharpInr pm i₂ from ULift.ext hy,
      hf_inr, hf_inr]
    by_cases h : i₁ = i₂
    · subst h; rw [dist_self, dist_self]
    · exact (sharpSpace_dist_inr_inr pD (g.injective.ne h)).trans
        (sharpSpace_dist_inr_inr pm h).symm

private lemma sharp_inr_mem_range_iff {m n : ℕ} (b : ℕ ≃ ℕ) (g : Fin m ↪ Fin n)
    (j : Fin n) (U : Set (Fin m)) :
    (∃ x : sharpCarrier.{u} m, (∀ i : Fin m, x = ULift.up (Sum.inr i) → i ∈ U) ∧
      ULift.up (Sum.map b g x.down) = (ULift.up (Sum.inr j) : sharpCarrier.{u} n)) ↔
      j ∈ g '' U := by
  constructor
  · rintro ⟨x, hx, heq⟩; rcases x with ⟨k | i⟩
    · have hne : (Sum.inl (b k) : ℕ ⊕ Fin n) = Sum.inr j := congrArg ULift.down heq; cases hne
    · exact ⟨i, hx i rfl, Sum.inr.inj (congrArg ULift.down heq)⟩
  · rintro ⟨i, hi, rfl⟩; refine ⟨ULift.up (Sum.inr i), fun i' h' ↦ ?_, rfl⟩
    cases Sum.inr.inj (congrArg ULift.down h'); exact hi

private lemma sharpMap_image_mem_iff {m n : ℕ} (b : ℕ ≃ ℕ) (g : Fin m ↪ Fin n)
    (S : Set (sharpCarrier.{u} m)) :
    ((fun x : sharpCarrier.{u} m ↦ (ULift.up (Sum.map b g x.down) : sharpCarrier.{u} n)) '' S ∈
        sharpDistinguished.{u} n) ↔ S ∈ sharpDistinguished.{u} m := by
  let f : sharpCarrier.{u} m → sharpCarrier.{u} n := fun x ↦ ULift.up (Sum.map b g x.down)
  have hf_inj : Injective f := fun x y h ↦ ULift.ext (Sum.map_injective.mpr
    ⟨b.injective, g.injective⟩ (congrArg ULift.down h))
  constructor
  · rintro ⟨U, hU⟩; refine ⟨g ⁻¹' U, ?_⟩; ext x
    have hx : f x ∈ sharpSet.{u} U ↔ x ∈ S := by rw [← hU]; exact hf_inj.mem_set_image
    rcases x with ⟨k | i⟩
    · change (ULift.up (Sum.inl k) : sharpCarrier.{u} m) ∈ S ↔ True
      exact iff_of_true (hx.mp trivial) trivial
    · exact hx.symm
  · rintro ⟨U, rfl⟩; refine ⟨g '' U, ?_⟩; ext y; rcases y with ⟨k | j⟩
    · change (∃ x, x ∈ sharpSet.{u} U ∧ f x = ULift.up (Sum.inl k)) ↔ True
      refine iff_of_true ⟨ULift.up (Sum.inl (b.symm k)), trivial, ULift.ext ?_⟩ trivial
      change Sum.map b g (Sum.inl (b.symm k)) = Sum.inl k; simp
    · change (∃ x : sharpCarrier.{u} m,
          x ∈ sharpSet.{u} U ∧ ULift.up (Sum.map b g x.down) = ULift.up (Sum.inr j)) ↔ j ∈ g '' U
      have h1 : ∀ x : sharpCarrier.{u} m,
          x ∈ sharpSet.{u} U ↔ ∀ i : Fin m, x = ULift.up (Sum.inr i) → i ∈ U := fun x ↦ by
        rcases x with ⟨k | i⟩
        · exact ⟨fun _ _ h' ↦ False.elim (by cases congrArg ULift.down h'), fun _ ↦ trivial⟩
        · exact ⟨fun hi _ h' ↦ (Sum.inr.inj (congrArg ULift.down h')) ▸ hi, fun h ↦ h i rfl⟩
      simpa only [h1] using sharp_inr_mem_range_iff.{u} b g j U

private lemma sharpEmb_inl_inr {n m : ℕ} {p : Fin n → Set ℕ} {q : Fin m → Set ℕ}
    (f : MarkedMetricEmb (sharpSpace.{u} p) (sharpSpace.{u} q)) :
    (∀ k : ℕ, ∃ k' : ℕ, f (sharpInl p k) = sharpInl q k') ∧
    (∀ i : Fin n, ∃ j : Fin m, f (sharpInr p i) = sharpInr q j) := by
  classical
  have hinl : ∀ k : ℕ, ∃ k' : ℕ, f (sharpInl p k) = sharpInl q k' := fun k ↦ by
    have hdist : dist (f (sharpInl p k)) (f (sharpInl p (k + 1))) = 2 :=
      (f.dist_eq (sharpInl p k) (sharpInl p (k + 1))).trans (sharpSpace_dist_inl_inl p (by omega))
    rcases h1 : (f (sharpInl p k)).down with k' | i'
    · exact ⟨k', ULift.ext h1⟩
    · exfalso; have he1 : f (sharpInl p k) = sharpInr q i' := ULift.ext h1
      rcases h2 : (f (sharpInl p (k + 1))).down with k'' | i''
      · have he2 : f (sharpInl p (k + 1)) = sharpInl q k'' := ULift.ext h2
        rw [he1, he2, dist_comm, sharpSpace_dist_inl_inr q] at hdist
        split_ifs at hdist <;> norm_num at hdist
      · have he2 : f (sharpInl p (k + 1)) = sharpInr q i'' := ULift.ext h2
        rw [he1, he2] at hdist; by_cases hij : i' = i''
        · subst hij; rw [dist_self] at hdist; norm_num at hdist
        · rw [sharpSpace_dist_inr_inr q hij] at hdist; norm_num at hdist
  refine ⟨hinl, fun i ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hinl 0
  have hdist : dist (f (sharpInl p 0)) (f (sharpInr p i)) =
      if 0 ∈ p i then (3 / 2 : ℝ) else 5 / 2 := by
    simpa only [f.dist_eq (sharpInl p 0) (sharpInr p i)] using sharpSpace_dist_inl_inr p 0 i
  rcases h2 : (f (sharpInr p i)).down with k' | j
  · exfalso; have he2 : f (sharpInr p i) = sharpInl q k' := ULift.ext h2; rw [hk₀, he2] at hdist
    by_cases h0k : k₀ = k'
    · subst h0k; rw [dist_self] at hdist; split_ifs at hdist <;> norm_num at hdist
    · rw [sharpSpace_dist_inl_inl q h0k] at hdist; split_ifs at hdist <;> norm_num at hdist
  · exact ⟨j, ULift.ext h2⟩

private lemma sharpEmb_inl_surj {n m : ℕ} {p : Fin n → Set ℕ} {q : Fin m → Set ℕ}
    (f : MarkedMetricEmb (sharpSpace.{u} p) (sharpSpace.{u} q)) (k' : ℕ) :
    ∃ k : ℕ, f (sharpInl p k) = sharpInl q k' := by
  obtain ⟨S, hS⟩ := f.range_mem_distinguished
  have hmem : sharpInl.{u} q k' ∈ Set.range f := by rw [hS]; change True; trivial
  obtain ⟨x, hx⟩ := hmem
  rcases hxdown : x.down with k | i
  · exact ⟨k, (congrArg f (ULift.ext hxdown)).symm.trans hx⟩
  · exfalso; obtain ⟨j, hj⟩ := (sharpEmb_inl_inr f).2 i
    have hne : (Sum.inr j : ℕ ⊕ Fin m) = Sum.inl k' :=
      congrArg ULift.down (hj.symm.trans ((congrArg f (ULift.ext hxdown)).symm.trans hx))
    cases hne

private noncomputable def atomSig {n : ℕ} (p : Fin n → Set ℕ) (ε : Fin n → Bool) : Option ℕ := by
  classical
  let A : Set ℕ := ⋂ i : Fin n, if ε i then p i else (p i)ᶜ
  exact if h : A.Finite then some h.toFinset.card else none

private lemma sharpSpace_iso_of_atomSig_eq {n : ℕ} {p q : Fin n → Set ℕ}
    (hSig : atomSig p = atomSig q) :
    Nonempty (MarkedMetricIso (sharpSpace.{u} p) (sharpSpace.{u} q)) := by
  classical
  let atom (r : Fin n → Set ℕ) (ε : Fin n → Bool) : Set ℕ :=
    ⋂ i : Fin n, if ε i then r i else (r i)ᶜ
  let sig (r : Fin n → Set ℕ) (k : ℕ) : Fin n → Bool := fun i ↦ decide (k ∈ r i)
  have hmem_atom : ∀ r k, k ∈ atom r (sig r k) := fun r k ↦
    Set.mem_iInter.mpr fun i ↦ by by_cases h : k ∈ r i <;> simp [sig, h]
  have hequiv : ∀ ε : Fin n → Bool, Nonempty ((atom p ε) ≃ (atom q ε)) := fun ε ↦ by
    have hε := congrFun hSig ε
    change (if hp : (atom p ε).Finite then some hp.toFinset.card else none) =
      (if hq : (atom q ε).Finite then some hq.toFinset.card else none) at hε
    by_cases hp : (atom p ε).Finite <;> by_cases hq : (atom q ε).Finite
    · simp only [dite_eq_left hp, dite_eq_left hq] at hε
      have _ : Fintype (atom p ε) := hp.fintype; have _ : Fintype (atom q ε) := hq.fintype
      have hcard : Fintype.card (atom p ε) = Fintype.card (atom q ε) := by
        rw [← Set.Finite.card_toFinset hp, ← Set.Finite.card_toFinset hq]; exact Option.some.inj hε
      exact ⟨(Fintype.equivFin (atom p ε)).trans
        ((finCongr hcard).trans (Fintype.equivFin (atom q ε)).symm)⟩
    · simp only [dite_eq_left hp, dite_eq_right hq] at hε; cases hε
    · simp only [dite_eq_right hp, dite_eq_left hq] at hε; cases hε
    · have _ : Infinite (atom p ε) := Set.Infinite.to_subtype (Set.not_finite.mp hp)
      have _ : Infinite (atom q ε) := Set.Infinite.to_subtype (Set.not_finite.mp hq)
      exact ⟨(Nat.Subtype.orderIsoOfNat (atom p ε)).toEquiv.symm.trans
        (Nat.Subtype.orderIsoOfNat (atom q ε)).toEquiv⟩
  let fAtom : ∀ ε : Fin n → Bool, (atom p ε) ≃ (atom q ε) := fun ε ↦ (hequiv ε).some
  let invAtom (r s : Fin n → Set ℕ) (g : ∀ ε, (atom r ε) ≃ (atom s ε)) (k : ℕ) : ℕ :=
    (g (sig r k) ⟨k, hmem_atom r k⟩).1
  have hinv_atom : ∀ (r s : Fin n → Set ℕ) (g : ∀ ε, (atom r ε) ≃ (atom s ε))
      (g' : ∀ ε, (atom s ε) ≃ (atom r ε)) (hinv : ∀ ε x, g' ε (g ε x) = x) (k : ℕ),
      invAtom s r g' (invAtom r s g k) = k := by
    intro r s g g' hinv k
    let ε := sig r k; let m : atom s ε := g ε ⟨k, hmem_atom r k⟩
    have hsig : sig s m.1 = ε := by
      ext i; have hi := Set.mem_iInter.mp m.2 i
      cases hε : ε i <;> simp [hε] at hi <;> simp [sig, hi]
    have hgen : ∀ (ε' : Fin n → Bool) (hEq : ε' = ε) (hm : m.1 ∈ atom s ε'),
        (g' ε' ⟨m.1, hm⟩).1 = (g' ε m).1 := by
      rintro ε' rfl _; rfl
    change (g' (sig s m.1) ⟨m.1, hmem_atom s m.1⟩).1 = k
    rw [hgen (sig s m.1) hsig (hmem_atom s m.1)]
    exact congrArg Subtype.val (hinv ε ⟨k, hmem_atom r k⟩)
  let b : ℕ ≃ ℕ :=
    ⟨invAtom p q fAtom, invAtom q p (fun ε ↦ (fAtom ε).symm),
     hinv_atom p q fAtom (fun ε ↦ (fAtom ε).symm) (fun ε x ↦ (fAtom ε).symm_apply_apply x),
     hinv_atom q p (fun ε ↦ (fAtom ε).symm) fAtom (fun ε x ↦ (fAtom ε).apply_symm_apply x)⟩
  have hb_mem : ∀ k i, b k ∈ q i ↔ k ∈ p i := fun k i ↦ by
    have hi := Set.mem_iInter.mp (fAtom (sig p k) ⟨k, hmem_atom p k⟩).2 i
    by_cases hk : k ∈ p i
    · simp only [show sig p k i = true from decide_eq_true hk, ↓reduceIte] at hi
      exact iff_of_true hi hk
    · simp only [show sig p k i = false from decide_eq_false hk, Bool.false_eq_true,
        ↓reduceIte] at hi
      exact iff_of_false hi hk
  let e : sharpSpace.{u} p ≃ sharpSpace.{u} q :=
    ⟨sharpMap.{u} p q b (Embedding.refl (Fin n)), sharpMap.{u} q p b.symm (Embedding.refl (Fin n)),
     fun x ↦ ULift.ext (by rcases x with ⟨k | i⟩ <;> simp [sharpMap]),
     fun y ↦ ULift.ext (by rcases y with ⟨k | i⟩ <;> simp [sharpMap])⟩
  exact ⟨⟨⟨e, sharpMap_isometry b (Embedding.refl (Fin n)) hb_mem⟩,
    fun A ↦ sharpMap_image_mem_iff b (Embedding.refl (Fin n)) A⟩⟩

private noncomputable def sharpEmbOf {m n : ℕ} {pm : Fin m → Set ℕ} {pD : Fin n → Set ℕ}
    (b : ℕ ≃ ℕ) (g : Fin m ↪ Fin n) (hpb : ∀ k i, b k ∈ pD (g i) ↔ k ∈ pm i) :
    MarkedMetricEmb (sharpSpace.{u} pm) (sharpSpace.{u} pD) where
  toFun := sharpMap.{u} pm pD b g
  isometry' := sharpMap_isometry b g hpb
  range_mem := by
    refine ⟨Set.range g, ?_⟩; ext y; rcases y with ⟨k | j⟩
    · change (∃ x : sharpCarrier.{u} m,
          ULift.up (Sum.map b g x.down) = ULift.up (Sum.inl k)) ↔ True
      refine iff_of_true ⟨ULift.up (Sum.inl (b.symm k)), ULift.ext ?_⟩ trivial
      change Sum.map b g (Sum.inl (b.symm k)) = Sum.inl k; simp
    · change (∃ x : sharpCarrier.{u} m,
          ULift.up (Sum.map b g x.down) = ULift.up (Sum.inr j)) ↔ j ∈ Set.range g
      have h := sharp_inr_mem_range_iff.{u} b g j Set.univ
      simpa only [Set.image_univ] using Iff.trans ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun _ _ ↦ trivial, hx⟩,
        fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩ h
  image_mem_iff S := sharpMap_image_mem_iff b g S

private def sharpClass : Set MarkedMetricSpace.{u} :=
  {M | ∃ (n : ℕ) (p : Fin n → Set ℕ), Nonempty (MarkedMetricIso M (sharpSpace.{u} p))}

private lemma sharpClass_essentiallyCountable :
    MarkedMetricClass.IsEssentiallyCountable sharpClass.{u} := by
  classical
  let idx := Σ n : ℕ, {σ : (Fin n → Bool) → Option ℕ // ∃ p : Fin n → Set ℕ, atomSig p = σ}
  have _ : Countable idx := inferInstance
  let rep : idx → MarkedMetricSpace.{u} := fun ⟨n, _, h⟩ ↦ sharpSpace.{u} h.choose
  refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
  · rintro _ ⟨⟨n, σ, h⟩, rfl⟩; exact ⟨n, h.choose, ⟨MarkedMetricIso.refl _⟩⟩
  · rintro M ⟨n, p, ⟨φ⟩⟩; let x : idx := ⟨n, ⟨atomSig p, ⟨p, rfl⟩⟩⟩
    obtain ⟨ψ⟩ := sharpSpace_iso_of_atomSig_eq (p := p) (q := x.2.2.choose)
      x.2.2.choose_spec.symm
    exact ⟨rep x, ⟨x, rfl⟩, ⟨φ.trans ψ⟩⟩

private lemma sharpClass_hasHP : MarkedMetricClass.HasHP sharpClass.{u} := by
  classical
  rintro M ⟨n, p, ⟨φ⟩⟩ S hS
  have hS_img : φ '' S ∈ (sharpSpace.{u} p).distinguished :=
    (φ.image_mem_distinguished_iff S).mpr hS
  obtain ⟨T, hT⟩ := hS_img
  let eT := Fintype.equivFin T; let pT : Fin (Fintype.card T) → Set ℕ := fun j ↦ p (eT.symm j).1
  let incl := sharpEmbOf (pm := pT) (pD := p) (Equiv.refl ℕ)
    ⟨fun j ↦ (eT.symm j).1, fun a b h ↦ eT.symm.injective (Subtype.ext h)⟩ (fun _ _ ↦ Iff.rfl)
  have hRange : Set.range incl = φ '' S := by
    rw [hT]; ext y; rcases y with ⟨k | i⟩
    · change (∃ x, incl x = sharpInl p k) ↔ True; exact iff_of_true ⟨sharpInl pT k, rfl⟩ trivial
    · constructor
      · rintro ⟨x, hx⟩; rcases x with ⟨k | j⟩
        · have hne : (Sum.inl k : ℕ ⊕ Fin n) = Sum.inr i := congrArg ULift.down hx; cases hne
        · exact (Sum.inr.inj (congrArg ULift.down hx)) ▸ (eT.symm j).2
      · intro hi; refine ⟨sharpInr pT (eT ⟨i, hi⟩), ?_⟩
        change ULift.up (Sum.inr (eT.symm (eT ⟨i, hi⟩)).1) = ULift.up (Sum.inr i)
        rw [eT.symm_apply_apply]
  have hS_img' : φ '' S ∈ (sharpSpace.{u} p).distinguished :=
    (φ.image_mem_distinguished_iff S).mpr hS
  let toRestr : M.restrict S hS → (sharpSpace.{u} p).restrict (φ '' S) hS_img' :=
    fun x ↦ ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
  let β₁ : MarkedMetricIso (M.restrict S hS) ((sharpSpace.{u} p).restrict (φ '' S) hS_img') :=
    { toIsometryEquiv :=
        { toFun := toRestr
          invFun y := ⟨φ.symm y.1, by
            rcases y.2 with ⟨x, hx, heq⟩; rw [← heq, φ.symm_apply_apply]; exact hx⟩
          left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
          right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
          isometry_toFun := Isometry.of_dist_eq fun x y ↦ φ.dist_eq x.1 y.1 }
      map_distinguished_iff A := by
        change ((↑) : φ '' S → sharpSpace.{u} p) '' (toRestr '' A) ∈
            (sharpSpace.{u} p).distinguished ↔ ((↑) : S → M) '' A ∈ M.distinguished
        rw [← φ.image_mem_distinguished_iff]
        have hEq : ((↑) : φ '' S → sharpSpace.{u} p) '' (toRestr '' A) =
            φ '' (((↑) : S → M) '' A) := by
          ext z; constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨toRestr ⟨x.1, x.2⟩, ⟨x, hx, rfl⟩, rfl⟩
        rw [hEq] }
  let β₂ :=
    (restrictCongr (sharpSpace.{u} p) hS_img' incl.range_mem_distinguished hRange.symm).trans
      incl.toIsoRestrict.symm
  exact ⟨sharpSpace.{u} pT, ⟨Fintype.card T, pT, ⟨MarkedMetricIso.refl _⟩⟩, ⟨β₁.trans β₂⟩⟩

private lemma sharpClass_hasJEP : MarkedMetricClass.HasJEP sharpClass.{u} := by
  classical rintro A ⟨n₁, p₁, ⟨φ₁⟩⟩ B ⟨n₂, p₂, ⟨φ₂⟩⟩
  let pD : Fin (n₁ + n₂) → Set ℕ := fun i ↦ (finSumFinEquiv.symm i).elim p₁ p₂
  let e₁ := sharpEmbOf (pm := p₁) (pD := pD) (Equiv.refl ℕ)
    ⟨fun i ↦ finSumFinEquiv (Sum.inl i), fun a b h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩
    (fun _ _ ↦ by simp [pD])
  let e₂ := sharpEmbOf (pm := p₂) (pD := pD) (Equiv.refl ℕ)
    ⟨fun i ↦ finSumFinEquiv (Sum.inr i), fun a b h ↦ Sum.inr.inj (finSumFinEquiv.injective h)⟩
    (fun _ _ ↦ by simp [pD])
  exact ⟨sharpSpace.{u} pD, ⟨n₁ + n₂, pD, ⟨MarkedMetricIso.refl _⟩⟩,
    ⟨e₁.comp (φ₁.toEmb ((φ₁.preimage_mem_distinguished_iff Set.univ).mpr (sharpSpace_univ_mem _)))⟩,
    ⟨e₂.comp (φ₂.toEmb ((φ₂.preimage_mem_distinguished_iff Set.univ).mpr (sharpSpace_univ_mem _)))⟩⟩

private lemma sharpClass_hasAP : MarkedMetricClass.HasAP sharpClass.{u} := by
  classical
  rintro A ⟨n, pA, ⟨φA⟩⟩ B₁ ⟨m₁, p₁, ⟨φ₁⟩⟩ B₂ ⟨m₂, p₂, ⟨φ₂⟩⟩ i₁ i₂
  let j₁ := φ₁.compEmb (i₁.comp (φA.symm.toEmb (sharpSpace_univ_mem _)))
  let j₂ := φ₂.compEmb (i₂.comp (φA.symm.toEmb (sharpSpace_univ_mem _)))
  have hb₁_ex := (sharpEmb_inl_inr j₁).1; have hb₂_ex := (sharpEmb_inl_inr j₂).1
  have hg₁_ex := (sharpEmb_inl_inr j₁).2; have hg₂_ex := (sharpEmb_inl_inr j₂).2
  let b₁Fun := fun k ↦ (hb₁_ex k).choose; let b₂Fun := fun k ↦ (hb₂_ex k).choose
  let g₁Fun := fun i ↦ (hg₁_ex i).choose; let g₂Fun := fun i ↦ (hg₂_ex i).choose
  have hb_bij : ∀ {m : ℕ} {pm : Fin m → Set ℕ}
      (j : MarkedMetricEmb (sharpSpace.{u} pA) (sharpSpace.{u} pm)),
      Bijective (fun k ↦ ((sharpEmb_inl_inr j).1 k).choose) := fun {m pm} j ↦
    ⟨fun a b h ↦ Sum.inl.inj (congrArg ULift.down (j.injective
      (((sharpEmb_inl_inr j).1 a).choose_spec.trans
        ((congrArg (fun k ↦ sharpInl.{u} pm k) h).trans
          ((sharpEmb_inl_inr j).1 b).choose_spec.symm)))),
     fun k' ↦ let ⟨k, hk⟩ := sharpEmb_inl_surj j k'
        ⟨k, Sum.inl.inj (congrArg ULift.down
          (((sharpEmb_inl_inr j).1 k).choose_spec.symm.trans hk))⟩⟩
  have hg_inj : ∀ {m : ℕ} {pm : Fin m → Set ℕ}
      (j : MarkedMetricEmb (sharpSpace.{u} pA) (sharpSpace.{u} pm)),
      Injective (fun i ↦ ((sharpEmb_inl_inr j).2 i).choose) := fun {m pm} j a b h ↦
    Sum.inr.inj (congrArg ULift.down (j.injective (((sharpEmb_inl_inr j).2 a).choose_spec.trans
      ((congrArg (fun i ↦ sharpInr.{u} pm i) h).trans
        ((sharpEmb_inl_inr j).2 b).choose_spec.symm))))
  let b₁ := Equiv.ofBijective b₁Fun (hb_bij j₁); let b₂ := Equiv.ofBijective b₂Fun (hb_bij j₂)
  have hg₁_inj : Injective g₁Fun := hg_inj j₁; have hg₂_inj : Injective g₂Fun := hg_inj j₂
  let R := {i : Fin m₂ // ¬ ∃ a : Fin n, g₂Fun a = i}; let eR := Fintype.equivFin R
  let pD : Fin (m₁ + Fintype.card R) → Set ℕ := fun idx ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl i => p₁ i
    | Sum.inr r => {k : ℕ | b₂ (b₁.symm k) ∈ p₂ (eR.symm r).1}
  let D := sharpSpace.{u} pD
  let g₁Emb : Fin m₁ ↪ Fin (m₁ + Fintype.card R) :=
    ⟨fun i ↦ finSumFinEquiv (Sum.inl i), fun a b h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let g₂Map : Fin m₂ → Fin (m₁ + Fintype.card R) := fun i ↦
    if h : ∃ a : Fin n, g₂Fun a = i then finSumFinEquiv (Sum.inl (g₁Fun h.choose))
    else finSumFinEquiv (Sum.inr (eR ⟨i, h⟩))
  have hg₂Map_inj : Injective g₂Map := fun a b hab ↦ by
    by_cases ha : ∃ x : Fin n, g₂Fun x = a <;> by_cases hb : ∃ y : Fin n, g₂Fun y = b
    · simp only [g₂Map, dite_eq_left ha, dite_eq_left hb] at hab
      rw [← ha.choose_spec, ← hb.choose_spec,
        hg₁_inj (Sum.inl.inj (finSumFinEquiv.injective hab))]
    · simp only [g₂Map, dite_eq_left ha, dite_eq_right hb] at hab
      cases finSumFinEquiv.injective hab
    · simp only [g₂Map, dite_eq_right ha, dite_eq_left hb] at hab
      cases finSumFinEquiv.injective hab
    · simp only [g₂Map, dite_eq_right ha, dite_eq_right hb] at hab
      exact congrArg Subtype.val (eR.injective (Sum.inr.inj (finSumFinEquiv.injective hab)))
  let l₁ := sharpEmbOf (pm := p₁) (pD := pD) (Equiv.refl ℕ) g₁Emb (fun _ _ ↦ by simp [pD, g₁Emb])
  let l₂ := sharpEmbOf (pm := p₂) (pD := pD) (b₂.symm.trans b₁) ⟨g₂Map, hg₂Map_inj⟩ (fun k i ↦ by
    by_cases hi : ∃ a : Fin n, g₂Fun a = i
    · let a := hi.choose; have ha : g₂Fun a = i := hi.choose_spec
      have hg₂i : g₂Map i = finSumFinEquiv (Sum.inl (g₁Fun a)) := by
        change (if h : ∃ x : Fin n, g₂Fun x = i then _ else _) = _; rw [dite_eq_left hi]
      change b₁ (b₂.symm k) ∈ pD (g₂Map i) ↔ k ∈ p₂ i
      rw [hg₂i]; dsimp only [pD]; rw [finSumFinEquiv.symm_apply_apply]
      let k₀ := b₂.symm k; have hk₀ : b₂ k₀ = k := b₂.apply_symm_apply k
      have hd₁ : dist (j₁ (sharpInl pA k₀)) (j₁ (sharpInr pA a)) =
          dist (sharpInl pA k₀) (sharpInr pA a) := j₁.dist_eq _ _
      have hd₂ : dist (j₂ (sharpInl pA k₀)) (j₂ (sharpInr pA a)) =
          dist (sharpInl pA k₀) (sharpInr pA a) := j₂.dist_eq _ _
      rw [(hb₁_ex k₀).choose_spec, (hg₁_ex a).choose_spec, sharpSpace_dist_inl_inr p₁] at hd₁
      rw [(hb₂_ex k₀).choose_spec, show j₂ (sharpInr pA a) = sharpInr p₂ i from
        ha ▸ (hg₂_ex a).choose_spec, sharpSpace_dist_inl_inr p₂] at hd₂
      have heq := hd₁.trans hd₂.symm
      change (if b₁ k₀ ∈ p₁ (g₁Fun a) then (3 / 2 : ℝ) else 5 / 2) =
        (if b₂ k₀ ∈ p₂ i then 3 / 2 else 5 / 2) at heq
      have hiff : b₁ k₀ ∈ p₁ (g₁Fun a) ↔ b₂ k₀ ∈ p₂ i := by
        by_cases hL : b₁ k₀ ∈ p₁ (g₁Fun a) <;> by_cases hR : b₂ k₀ ∈ p₂ i
        · exact iff_of_true hL hR
        · rw [ite_eq_left hL, ite_eq_right hR] at heq; exfalso; norm_num at heq
        · rw [ite_eq_right hL, ite_eq_left hR] at heq; exfalso; norm_num at heq
        · exact iff_of_false hL hR
      simpa only [hk₀] using hiff
    · have hg₂i : g₂Map i = finSumFinEquiv (Sum.inr (eR ⟨i, hi⟩)) := by
        change (if h : ∃ x : Fin n, g₂Fun x = i then _ else _) = _; rw [dite_eq_right hi]
      change (b₂.symm.trans b₁) k ∈ pD (g₂Map i) ↔ k ∈ p₂ i
      rw [hg₂i]; dsimp only [pD]; rw [finSumFinEquiv.symm_apply_apply]; simp)
  let k₁ :=
    l₁.comp (φ₁.toEmb ((φ₁.preimage_mem_distinguished_iff Set.univ).mpr (sharpSpace_univ_mem _)))
  let k₂ :=
    l₂.comp (φ₂.toEmb ((φ₂.preimage_mem_distinguished_iff Set.univ).mpr (sharpSpace_univ_mem _)))
  refine ⟨D, ⟨m₁ + Fintype.card R, pD, ⟨MarkedMetricIso.refl _⟩⟩,
    k₁, k₂, MarkedMetricEmb.ext fun x ↦ ?_⟩
  let y := φA x; change k₁ (i₁ x) = k₂ (i₂ x)
  have hk1 : k₁ (i₁ x) = l₁ (j₁ y) := by
    change l₁ (φ₁ (i₁ x)) = l₁ (φ₁ (i₁ (φA.symm (φA x)))); rw [φA.symm_apply_apply]
  have hk2 : k₂ (i₂ x) = l₂ (j₂ y) := by
    change l₂ (φ₂ (i₂ x)) = l₂ (φ₂ (i₂ (φA.symm (φA x)))); rw [φA.symm_apply_apply]
  rw [hk1, hk2]; rcases hy : y.down with k | i
  · rw [ULift.ext hy, (hb₁_ex k).choose_spec, (hb₂_ex k).choose_spec]
    change sharpInl pD (b₁ k) = sharpInl pD ((b₂.symm.trans b₁) (b₂ k)); simp [b₂]
  · rw [ULift.ext hy, (hg₁_ex i).choose_spec, (hg₂_ex i).choose_spec]
    have hi : ∃ x : Fin n, g₂Fun x = g₂Fun i := ⟨i, rfl⟩
    change sharpInr pD (g₁Emb (g₁Fun i)) = sharpInr pD (g₂Map (g₂Fun i))
    have hg₂v : g₂Map (g₂Fun i) = finSumFinEquiv (Sum.inl (g₁Fun i)) := by
      change (if h : ∃ x : Fin n, g₂Fun x = g₂Fun i then _ else _) = _
      rw [dite_eq_left hi, hg₂_inj hi.choose_spec]
    rw [hg₂v]; rfl

/-- **Sharpness counterexample**: dropping `countable_emb_quot` from `IsMarkedFraisse` leaves a
class satisfying nonemptiness, `Set.univ ∈ M.distinguished`, essential countability, `HasHP`,
`HasJEP`, and `HasAP`, yet admitting no marked Fraïssé limit. -/
theorem exists_markedClass_without_countable_emb_no_limit :
    ∃ C : Set MarkedMetricSpace.{u},
      C.Nonempty ∧ (∀ M ∈ C, Set.univ ∈ M.distinguished) ∧
      MarkedMetricClass.IsEssentiallyCountable C ∧ MarkedMetricClass.HasHP C ∧
      MarkedMetricClass.HasJEP C ∧ MarkedMetricClass.HasAP C ∧
      (¬ ∃ L : MarkedMetricSpace.{u}, IsMarkedFraisseLimit C L) := by
  classical
  refine ⟨sharpClass.{u}, ⟨sharpSpace (fun _ : Fin 0 ↦ ∅), 0, _, ⟨MarkedMetricIso.refl _⟩⟩,
    fun M ⟨n, p, ⟨φ⟩⟩ ↦ (φ.preimage_mem_distinguished_iff Set.univ).mpr (sharpSpace_univ_mem _),
    sharpClass_essentiallyCountable, sharpClass_hasHP, sharpClass_hasJEP, sharpClass_hasAP, ?_⟩
  rintro ⟨L, hL⟩
  have _ : Countable L := hL.countable_of_countable fun M ⟨n, p, ⟨φ⟩⟩ ↦
    have : Countable (sharpSpace.{u} p) := inferInstanceAs (Countable (ULift.{u} (ℕ ⊕ Fin n)))
    Countable.of_equiv _ φ.toIsometryEquiv.toEquiv.symm
  let p₀ : Fin 0 → Set ℕ := fun _ ↦ ∅; let M₀ := sharpSpace.{u} p₀
  obtain ⟨e₀⟩ := hL.universal M₀ ⟨0, p₀, ⟨MarkedMetricIso.refl _⟩⟩
  let S₀ : Set L := Set.range e₀; have hS₀ : S₀ ∈ L.distinguished := e₀.range_mem_distinguished
  let inclOf (E : Set ℕ) : MarkedMetricEmb M₀ (sharpSpace.{u} (fun _ : Fin 1 ↦ E)) :=
    sharpEmbOf (Equiv.refl ℕ) ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩ (fun _ a ↦ Fin.elim0 a)
  let extOf (E : Set ℕ) := hL.exists_emb_extending S₀ hS₀ (sharpSpace.{u} (fun _ : Fin 1 ↦ E))
    ⟨1, fun _ ↦ E, ⟨MarkedMetricIso.refl _⟩⟩
    ((inclOf E).comp (e₀.toIsoRestrict.symm.toEmb (L.univ_mem_restrict S₀ hS₀)))
  let ptOf (E : Set ℕ) : L := (extOf E).choose (sharpInr (fun _ : Fin 1 ↦ E) 0)
  have hptOf_dist : ∀ (E : Set ℕ) (k : ℕ),
      dist (e₀ (sharpInl p₀ k)) (ptOf E) = if k ∈ E then (3 / 2 : ℝ) else 5 / 2 := fun E k ↦ by
    let s : S₀ := ⟨e₀ (sharpInl p₀ k), ⟨sharpInl p₀ k, rfl⟩⟩
    have hjs : ((inclOf E).comp (e₀.toIsoRestrict.symm.toEmb (L.univ_mem_restrict S₀ hS₀))) s =
        sharpInl (fun _ : Fin 1 ↦ E) k := by
      have h1 : e₀.toIsoRestrict.symm s = sharpInl p₀ k := e₀.toIsoRestrict.injective
        (Subtype.ext (congrArg Subtype.val (e₀.toIsoRestrict.apply_symm_apply s)))
      change inclOf E (e₀.toIsoRestrict.symm s) = _; rw [h1]; rfl
    have heq := (extOf E).choose.dist_eq (sharpInl (fun _ : Fin 1 ↦ E) k)
      (sharpInr (fun _ : Fin 1 ↦ E) 0)
    rw [sharpSpace_dist_inl_inr] at heq
    have hs_eq : (extOf E).choose
        (((inclOf E).comp (e₀.toIsoRestrict.symm.toEmb (L.univ_mem_restrict S₀ hS₀))) s) =
        e₀ (sharpInl p₀ k) := (extOf E).choose_spec s
    change dist (e₀ (sharpInl p₀ k)) ((extOf E).choose (sharpInr (fun _ : Fin 1 ↦ E) 0)) = _
    rw [← hs_eq, hjs]; exact heq
  have hptOf_inj : Injective ptOf := fun E₁ E₂ h ↦ by
    ext k; have heq := (hptOf_dist E₁ k).symm.trans (h ▸ hptOf_dist E₂ k)
    by_cases h1 : k ∈ E₁ <;> by_cases h2 : k ∈ E₂
    · exact iff_of_true h1 h2
    · rw [ite_eq_left h1, ite_eq_right h2] at heq; exfalso; norm_num at heq
    · rw [ite_eq_right h1, ite_eq_left h2] at heq; exfalso; norm_num at heq
    · exact iff_of_false h1 h2
  have _ : Countable (Set ℕ) := Function.Injective.countable hptOf_inj
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
  let D : Set ℕ := {n : ℕ | ∃ S : Set ℕ, f S = n ∧ n ∉ S}
  by_cases hD : f D ∈ D
  · have hmem : f D ∈ D := hD; obtain ⟨S, hS, hnS⟩ := hD; exact hnS (hf hS ▸ hmem)
  · exact hD ⟨D, rfl, hD⟩

end Sharpness

end Papers.arxiv_2502_14813
