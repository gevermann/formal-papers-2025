module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15746.SafeBlocks

/-!
# Polluted Modified Bootstrap Percolation: Augmented Final Configuration and Overrides

This module develops deterministic infrastructure needed for Section 2 (`main.tex:481-518`):
- Configuration overrides `overrideOn A s ξ` and monotonicity lemmas.
- Final-configuration API (`mbpVertAugFinal`), monotonicity, fixed-point / component-seed lemmas,
  and translation / reflection symmetries for the vertical-pair augmented dynamics
  (`EventuallyVertAugOccupied`, `main.tex:516-518`).
- `gridGraphZ2`-component initial-occupation lemmas for both `mbpFinal` and `mbpVertAugFinal`.
-/

public section

namespace Papers.arxiv_2503_15746

open Combinatorics.Grid

/-! ### Pointwise configuration override -/

/-- Pointwise override of configuration `ξ` on a subset `A ⊆ ℤ × ℤ` by constant state `s`. -/
noncomputable def overrideOn (A : Set (ℤ × ℤ)) (s : SiteState)
    (ξ : (ℤ × ℤ) → SiteState) : (ℤ × ℤ) → SiteState := by
  classical exact fun u ↦ if u ∈ A then s else ξ u

@[simp] lemma overrideOn_of_mem {A : Set (ℤ × ℤ)} {s : SiteState}
    {ξ : (ℤ × ℤ) → SiteState} {u : ℤ × ℤ} (hu : u ∈ A) :
    overrideOn A s ξ u = s := by
  classical simp [overrideOn, hu]

@[simp] lemma overrideOn_of_notMem {A : Set (ℤ × ℤ)} {s : SiteState}
    {ξ : (ℤ × ℤ) → SiteState} {u : ℤ × ℤ} (hu : u ∉ A) :
    overrideOn A s ξ u = ξ u := by
  classical simp [overrideOn, hu]

lemma overrideOn_closed_le_occupied (A : Set (ℤ × ℤ)) (ξ : (ℤ × ℤ) → SiteState) :
    overrideOn A .closed ξ ≤ overrideOn A .occupied ξ := by
  intro u
  by_cases hu : u ∈ A <;> simp [hu]

lemma le_overrideOn_occupied (A : Set (ℤ × ℤ)) (ξ : (ℤ × ℤ) → SiteState) :
    ξ ≤ overrideOn A .occupied ξ := by
  intro u
  by_cases hu : u ∈ A <;> simp [hu]

lemma overrideOn_closed_le (A : Set (ℤ × ℤ)) (ξ : (ℤ × ℤ) → SiteState) :
    overrideOn A .closed ξ ≤ ξ := by
  intro u
  by_cases hu : u ∈ A <;> simp [hu]

/-! ### Final configuration and symmetries for `mbpVertAugStep` -/

lemma EventuallyVertAugOccupied.of_occupied {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (h : ξ x = .occupied) : EventuallyVertAugOccupied ξ x :=
  eventuallyVertAugOccupied_iff.mpr ⟨0, by simpa using h⟩

lemma EventuallyVertAugOccupied.ne_closed {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (h : EventuallyVertAugOccupied ξ x) : ξ x ≠ .closed := by
  rw [eventuallyVertAugOccupied_iff] at h
  rcases h with ⟨n, hn⟩
  intro hc
  rw [← mbpVertAugIter_eq_closed_iff (n := n)] at hc
  rw [hc] at hn
  exact absurd hn (by decide)

lemma le_mbpVertAugStep (ξ : (ℤ × ℤ) → SiteState) : ξ ≤ mbpVertAugStep ξ :=
  (le_mbpStep ξ).trans (mbpStep_le_mbpVertAugStep ξ)

lemma mbpVertAugIter_mono_nat (ξ : (ℤ × ℤ) → SiteState) :
    Monotone fun n ↦ mbpVertAugIter n ξ :=
  monotone_nat_of_le_succ fun n ↦ by rw [mbpVertAugIter_succ]; exact le_mbpVertAugStep _

lemma mbpVertAugIter_eq_occupied_of_le {m n : ℕ} (hmn : m ≤ n) {ξ : (ℤ × ℤ) → SiteState}
    {x : ℤ × ℤ} (hm : mbpVertAugIter m ξ x = .occupied) :
    mbpVertAugIter n ξ x = .occupied := by
  have hle : mbpVertAugIter m ξ x ≤ mbpVertAugIter n ξ x := mbpVertAugIter_mono_nat ξ hmn x
  rw [hm, SiteState.occupied_le_iff] at hle
  exact hle

lemma mbpVertAugIter_mono (n : ℕ) : Monotone (mbpVertAugIter n) := by
  intro ξ₁ ξ₂ hle
  rw [mbpVertAugIter_def, mbpVertAugIter_def]
  exact mbpVertAugStep_mono.iterate n hle

lemma EventuallyVertAugOccupied.mono {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState} (hle : ξ₁ ≤ ξ₂) {x : ℤ × ℤ}
    (h : EventuallyVertAugOccupied ξ₁ x) : EventuallyVertAugOccupied ξ₂ x := by
  rw [eventuallyVertAugOccupied_iff] at h ⊢
  rcases h with ⟨n, hn⟩
  exact ⟨n, SiteState.occupied_le_iff.mp (hn ▸ mbpVertAugIter_mono n hle x)⟩

lemma EventuallyVertAugOccupied.of_neighbors {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (hc : ξ x ≠ .closed)
    (hH : EventuallyVertAugOccupied ξ (x.1 - 1, x.2) ∨
      EventuallyVertAugOccupied ξ (x.1 + 1, x.2))
    (hV : EventuallyVertAugOccupied ξ (x.1, x.2 - 1) ∨
      EventuallyVertAugOccupied ξ (x.1, x.2 + 1)) :
    EventuallyVertAugOccupied ξ x := by
  simp only [eventuallyVertAugOccupied_iff] at hH hV ⊢
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, hasHorizOccupied (mbpVertAugIter n₁ ξ) x := by
    rcases hH with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, by rw [hasHorizOccupied_iff]; exact Or.inl hn⟩
    · exact ⟨n, by rw [hasHorizOccupied_iff]; exact Or.inr hn⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, hasVertOccupied (mbpVertAugIter n₂ ξ) x := by
    rcases hV with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, by rw [hasVertOccupied_iff]; exact Or.inl hn⟩
    · exact ⟨n, by rw [hasVertOccupied_iff]; exact Or.inr hn⟩
  refine ⟨max n₁ n₂ + 1, ?_⟩
  rw [mbpVertAugIter_succ, mbpVertAugStep_eq_occupied_iff]
  right
  rw [hasHorizOccupied_iff, hasVertOccupied_iff]
  rw [hasHorizOccupied_iff] at hn₁
  rw [hasVertOccupied_iff] at hn₂
  refine ⟨fun h ↦ hc (mbpVertAugIter_eq_closed_iff.mp h), Or.inl ⟨?_, ?_⟩⟩
  · rcases hn₁ with h | h
    · left; exact mbpVertAugIter_eq_occupied_of_le (le_max_left n₁ n₂) h
    · right; exact mbpVertAugIter_eq_occupied_of_le (le_max_left n₁ n₂) h
  · rcases hn₂ with h | h
    · left; exact mbpVertAugIter_eq_occupied_of_le (le_max_right n₁ n₂) h
    · right; exact mbpVertAugIter_eq_occupied_of_le (le_max_right n₁ n₂) h

lemma EventuallyVertAugOccupied.of_bothVert {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (hc : ξ x ≠ .closed)
    (hS : EventuallyVertAugOccupied ξ (x.1, x.2 - 1))
    (hN : EventuallyVertAugOccupied ξ (x.1, x.2 + 1)) :
    EventuallyVertAugOccupied ξ x := by
  simp only [eventuallyVertAugOccupied_iff] at hS hN ⊢
  rcases hS with ⟨n₁, hn₁⟩; rcases hN with ⟨n₂, hn₂⟩
  refine ⟨max n₁ n₂ + 1, ?_⟩
  rw [mbpVertAugIter_succ, mbpVertAugStep_eq_occupied_iff, hasBothVertOccupied_iff]
  exact Or.inr ⟨fun h ↦ hc (mbpVertAugIter_eq_closed_iff.mp h), Or.inr
    ⟨mbpVertAugIter_eq_occupied_of_le (le_max_left n₁ n₂) hn₁,
      mbpVertAugIter_eq_occupied_of_le (le_max_right n₁ n₂) hn₂⟩⟩

/-- Final limiting configuration of the vertical-pair augmented dynamics (`main.tex:516-518`). -/
noncomputable def mbpVertAugFinal (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : SiteState := by
  classical
  exact if ξ x = .closed then .closed
    else if EventuallyVertAugOccupied ξ x then .occupied
    else .openSite

@[simp] lemma mbpVertAugFinal_eq_closed_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpVertAugFinal ξ x = .closed ↔ ξ x = .closed := by
  classical
  by_cases hc : ξ x = .closed
  · simp [mbpVertAugFinal, hc]
  · by_cases ho : EventuallyVertAugOccupied ξ x <;> simp [mbpVertAugFinal, hc, ho]

@[simp] lemma mbpVertAugFinal_eq_occupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpVertAugFinal ξ x = .occupied ↔ EventuallyVertAugOccupied ξ x := by
  classical
  constructor
  · intro h
    by_cases hc : ξ x = .closed
    · simp [mbpVertAugFinal, hc] at h
    · by_cases ho : EventuallyVertAugOccupied ξ x
      · exact ho
      · simp [mbpVertAugFinal, hc, ho] at h
  · intro ho
    have hc : ξ x ≠ .closed := ho.ne_closed
    simp [mbpVertAugFinal, hc, ho]

lemma mbpVertAugFinal_eq_openSite_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpVertAugFinal ξ x = .openSite ↔ ξ x ≠ .closed ∧ ¬ EventuallyVertAugOccupied ξ x := by
  classical
  by_cases hc : ξ x = .closed
  · simp [mbpVertAugFinal, hc]
  · by_cases ho : EventuallyVertAugOccupied ξ x <;> simp [mbpVertAugFinal, hc, ho]

lemma mbpVertAugFinal_mono : Monotone mbpVertAugFinal := by
  classical
  intro ξ₁ ξ₂ hle x
  have hx := hle x
  rcases h1 : mbpVertAugFinal ξ₁ x with _ | _ | _
  · exact SiteState.closed_le _
  · rw [mbpVertAugFinal_eq_openSite_iff] at h1
    have hc2 : ξ₂ x ≠ .closed := by
      intro hc2; rw [hc2, SiteState.le_closed_iff] at hx; exact h1.1 hx
    by_cases ho2 : EventuallyVertAugOccupied ξ₂ x <;> simp [mbpVertAugFinal, hc2, ho2]
  · rw [mbpVertAugFinal_eq_occupied_iff] at h1
    rw [mbpVertAugFinal_eq_occupied_iff.mpr (h1.mono hle)]

lemma mbpFinal_le_mbpVertAugFinal (ξ : (ℤ × ℤ) → SiteState) :
    mbpFinal ξ ≤ mbpVertAugFinal ξ := by
  intro x
  rcases h1 : mbpFinal ξ x with _ | _ | _
  · exact SiteState.closed_le _
  · have hc : ξ x ≠ .closed := (mbpFinal_eq_openSite_iff.mp h1).1
    by_cases ho : EventuallyVertAugOccupied ξ x
    · rw [mbpVertAugFinal_eq_occupied_iff.mpr ho]; exact SiteState.openSite_le_occupied
    · rw [mbpVertAugFinal_eq_openSite_iff.mpr ⟨hc, ho⟩]
  · rw [mbpVertAugFinal_eq_occupied_iff.mpr ((mbpFinal_eq_occupied_iff.mp h1).to_vertAug)]

/-- Any `gridGraphZ2`-connected component of `{v | mbpFinal ξ v = .occupied}` contains at
least one initially occupied site of `ξ`. -/
lemma exists_init_occupied_in_final_component {ξ : (ℤ × ℤ) → SiteState} {w : ℤ × ℤ}
    (hw : mbpFinal ξ w = .occupied) :
    ∃ v : ℤ × ℤ,
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧ mbpFinal ξ a = .occupied ∧ mbpFinal ξ b = .occupied)
        w v ∧
      ξ v = .occupied := by
  let R : (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
    fun a b ↦ gridGraphZ2.Adj a b ∧ mbpFinal ξ a = .occupied ∧ mbpFinal ξ b = .occupied
  let C : Set (ℤ × ℤ) := {v | Relation.ReflTransGen R w v}
  by_contra hnone
  push Not at hnone
  let S : Set (ℤ × ℤ) := {v | mbpFinal ξ v = .occupied} \ C
  have hocc_sub : {v | EventuallyOccupied ξ v} ⊆ S := by
    refine eventuallyOccupied_subset_of_closed (fun x hx ↦ ?_) (fun x hxc hH hV ↦ ?_)
    · exact ⟨mbpFinal_eq_occupied_iff.mpr (.of_occupied hx), fun hxC ↦ hnone x hxC hx⟩
    · have hH' : EventuallyOccupied ξ (x.1 - 1, x.2) ∨ EventuallyOccupied ξ (x.1 + 1, x.2) :=
        hH.elim (fun h ↦ Or.inl (mbpFinal_eq_occupied_iff.mp h.1))
          (fun h ↦ Or.inr (mbpFinal_eq_occupied_iff.mp h.1))
      have hV' : EventuallyOccupied ξ (x.1, x.2 - 1) ∨ EventuallyOccupied ξ (x.1, x.2 + 1) :=
        hV.elim (fun h ↦ Or.inl (mbpFinal_eq_occupied_iff.mp h.1))
          (fun h ↦ Or.inr (mbpFinal_eq_occupied_iff.mp h.1))
      have hfx : mbpFinal ξ x = .occupied :=
        mbpFinal_eq_occupied_iff.mpr (EventuallyOccupied.of_neighbors hxc hH' hV')
      refine ⟨hfx, fun hxC ↦ ?_⟩
      have h_in_C (u : ℤ × ℤ) (hadj : gridGraphZ2.Adj u x) (hu : u ∈ S) : False :=
        hu.2 (Relation.ReflTransGen.tail hxC ⟨hadj.symm, hfx, hu.1⟩)
      rcases hH with hl | hr <;> [exact h_in_C _ (gridGraphZ2_adj_sub_one_fst x.1 x.2).symm hl;
        exact h_in_C _ (gridGraphZ2_adj_add_one_fst x.1 x.2).symm hr]
  exact (hocc_sub (mbpFinal_eq_occupied_iff.mp hw)).2 Relation.ReflTransGen.refl

/-- Any `gridGraphZ2`-connected component of `{v | mbpVertAugFinal ξ v = .occupied}` contains at
least one initially occupied site of `ξ`. -/
lemma exists_init_occupied_in_vertAug_final_component {ξ : (ℤ × ℤ) → SiteState} {w : ℤ × ℤ}
    (hw : mbpVertAugFinal ξ w = .occupied) :
    ∃ v : ℤ × ℤ,
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧ mbpVertAugFinal ξ a = .occupied ∧
          mbpVertAugFinal ξ b = .occupied)
        w v ∧
      ξ v = .occupied := by
  let R : (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
    fun a b ↦ gridGraphZ2.Adj a b ∧ mbpVertAugFinal ξ a = .occupied ∧
      mbpVertAugFinal ξ b = .occupied
  let C : Set (ℤ × ℤ) := {v | Relation.ReflTransGen R w v}
  by_contra hnone
  push Not at hnone
  let S : Set (ℤ × ℤ) := {v | mbpVertAugFinal ξ v = .occupied} \ C
  have hocc_sub : {v | EventuallyVertAugOccupied ξ v} ⊆ S := by
    refine eventuallyVertAugOccupied_subset_of_closed (fun x hx ↦ ?_) (fun x hxc hcond ↦ ?_)
    · exact ⟨mbpVertAugFinal_eq_occupied_iff.mpr (.of_occupied hx), fun hxC ↦ hnone x hxC hx⟩
    · have hfx : mbpVertAugFinal ξ x = .occupied := by
        refine mbpVertAugFinal_eq_occupied_iff.mpr ?_
        rcases hcond with ⟨hH, hV⟩ | ⟨hS, hN⟩
        · exact EventuallyVertAugOccupied.of_neighbors hxc
            (hH.elim (fun h ↦ Or.inl (mbpVertAugFinal_eq_occupied_iff.mp h.1))
              (fun h ↦ Or.inr (mbpVertAugFinal_eq_occupied_iff.mp h.1)))
            (hV.elim (fun h ↦ Or.inl (mbpVertAugFinal_eq_occupied_iff.mp h.1))
              (fun h ↦ Or.inr (mbpVertAugFinal_eq_occupied_iff.mp h.1)))
        · exact EventuallyVertAugOccupied.of_bothVert hxc
            (mbpVertAugFinal_eq_occupied_iff.mp hS.1) (mbpVertAugFinal_eq_occupied_iff.mp hN.1)
      refine ⟨hfx, fun hxC ↦ ?_⟩
      have h_in_C (u : ℤ × ℤ) (hadj : gridGraphZ2.Adj u x) (hu : u ∈ S) : False :=
        hu.2 (Relation.ReflTransGen.tail hxC ⟨hadj.symm, hfx, hu.1⟩)
      rcases hcond with ⟨hl | hr, _⟩ | ⟨hS, _⟩
      · exact h_in_C _ (gridGraphZ2_adj_sub_one_fst x.1 x.2).symm hl
      · exact h_in_C _ (gridGraphZ2_adj_add_one_fst x.1 x.2).symm hr
      · exact h_in_C _ (gridGraphZ2_adj_sub_one_snd x.1 x.2).symm hS
  exact (hocc_sub (mbpVertAugFinal_eq_occupied_iff.mp hw)).2 Relation.ReflTransGen.refl

lemma eventuallyVertAugOccupied_comp_translate {v : ℤ × ℤ} {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyVertAugOccupied (fun y ↦ ξ (y + v)) x ↔ EventuallyVertAugOccupied ξ (x + v) := by
  have hiter : ∀ n, mbpVertAugIter n (fun y ↦ ξ (y + v)) = fun y ↦ mbpVertAugIter n ξ (y + v) := by
    intro n; induction n with
    | zero => ext y; simp
    | succ n ih => ext y; rw [mbpVertAugIter_succ, mbpVertAugIter_succ, ih,
        mbpVertAugStep_comp_translate]
  simp [eventuallyVertAugOccupied_iff, hiter]

lemma eventuallyVertAugOccupied_comp_negSnd {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyVertAugOccupied (negSndCfg ξ) x ↔ EventuallyVertAugOccupied ξ (x.1, -x.2) := by
  have hiter : ∀ n, mbpVertAugIter n (negSndCfg ξ) = negSndCfg (mbpVertAugIter n ξ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [mbpVertAugIter_succ, ih, mbpVertAugStep_comp_negSnd, mbpVertAugIter_succ]
  simp [eventuallyVertAugOccupied_iff, hiter]

lemma eventuallyVertAugOccupied_comp_negFst {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyVertAugOccupied (negFstCfg ξ) x ↔ EventuallyVertAugOccupied ξ (-x.1, x.2) := by
  have hiter : ∀ n, mbpVertAugIter n (negFstCfg ξ) = negFstCfg (mbpVertAugIter n ξ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [mbpVertAugIter_succ, ih, mbpVertAugStep_comp_negFst, mbpVertAugIter_succ]
  simp [eventuallyVertAugOccupied_iff, hiter]

lemma eventuallyVertAugOccupied_comp_negFstNegSnd {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyVertAugOccupied (negFstNegSndCfg ξ) x ↔
      EventuallyVertAugOccupied ξ (-x.1, -x.2) := by
  have hiter : ∀ n, mbpVertAugIter n (negFstNegSndCfg ξ) =
      negFstNegSndCfg (mbpVertAugIter n ξ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [mbpVertAugIter_succ, ih, mbpVertAugStep_comp_negFstNegSnd,
        mbpVertAugIter_succ]
  simp [eventuallyVertAugOccupied_iff, hiter]

end Papers.arxiv_2503_15746
