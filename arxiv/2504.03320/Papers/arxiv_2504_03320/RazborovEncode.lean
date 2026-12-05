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


public import Papers.arxiv_2504_03320.CanonTreeSwap
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2504_03320

open Finset PMatch

section DeepTrace

variable {m : ℕ}

theorem queryHoleIfFree_deep (k : PMatch m → PHPTree m) (h : Fin m) (ρ : PMatch m) :
    ∃ ρ', ρ'.Extends ρ ∧ ρ'.card ≤ ρ.card + 1 ∧ ρ'.inv h ≠ none ∧
      (∀ p' h', (ρ'.sdiff ρ).toFun p' = some h' → h' = h) ∧
      (queryHoleIfFree k h ρ).depth ≤ (ρ'.sdiff ρ).card + (k ρ').depth := by
  rw [queryHoleIfFree_eq]
  split
  · rename_i p hh
    refine ⟨ρ, PMatch.Extends.refl ρ, Nat.le_succ _, by simp [hh], ?_, ?_⟩
    · intro p' h' hp'; rw [sdiff_toFun_eq_some_iff] at hp'; exact False.elim (hp'.2 hp'.1)
    · exact Nat.le_add_left _ _
  · rename_i hh
    have hpos : 0 < ρ.freePigeons.card := by
      rw [ρ.card_freePigeons]; have := ρ.card_le; omega
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hpos
    have hp₀_none : ρ.toFun p₀ = none := (PMatch.mem_freePigeons_iff ρ p₀).mp hp₀
    simp only [PHPTree.depth]
    have hne : (univ : Finset (Fin (m + 1))).Nonempty := ⟨p₀, mem_univ p₀⟩
    obtain ⟨p₁, _, hsup⟩ := Finset.exists_mem_eq_sup univ hne
      (fun p' => (if _ : ρ.toFun p' = none then k (ρ.insert p' h hh) else PHPTree.leaf false).depth)
    rw [hsup]
    by_cases hp₁ : ρ.toFun p₁ = none
    · simp only [hp₁, ↓reduceDIte]
      let ρ' := ρ.insert p₁ h hh
      have hext : ρ'.Extends ρ := PMatch.Extends.insert ρ p₁ h hp₁ hh
      have hcard : ρ'.card = ρ.card + 1 := PMatch.card_insert ρ p₁ h hp₁ hh
      have hsd : (ρ'.sdiff ρ).card = 1 := by
        have hd := sdiff_disjoint_of_consistent (Consistent.of_extends hext (.refl ρ'))
        have hu := union_sdiff_eq_of_extends hext
        have hcu := hd.card_union
        rw [hu, hcard] at hcu
        omega
      have hkd : (k ρ').depth = (k (ρ.insert p₁ h hh)).depth := rfl
      refine ⟨ρ', hext, by omega, ?_, ?_, by omega⟩
      · rw [ne_eq, PMatch.inv_eq_none_iff]; push Not
        exact ⟨p₁, by simp [ρ', PMatch.insert_toFun]⟩
      · intro p' h' hs
        rw [sdiff_toFun_eq_some_iff] at hs
        by_cases hpp : p' = p₁
        · subst hpp; simp only [ρ', PMatch.insert_toFun, ↓reduceIte, Option.some.injEq] at hs
          exact hs.1.symm
        · simp only [ρ', PMatch.insert_toFun, hpp, ↓reduceIte] at hs
          exact False.elim (hs.2 hs.1)
    · simp only [hp₁, ↓reduceDIte, PHPTree.depth]
      let ρ' := ρ.insert p₀ h hh
      have hext : ρ'.Extends ρ := PMatch.Extends.insert ρ p₀ h hp₀_none hh
      have hcard : ρ'.card = ρ.card + 1 := PMatch.card_insert ρ p₀ h hp₀_none hh
      have hsd : (ρ'.sdiff ρ).card = 1 := by
        have hd := sdiff_disjoint_of_consistent (Consistent.of_extends hext (.refl ρ'))
        have hu := union_sdiff_eq_of_extends hext
        have hcu := hd.card_union
        rw [hu, hcard] at hcu
        omega
      refine ⟨ρ', hext, by omega, ?_, ?_, by omega⟩
      · rw [ne_eq, PMatch.inv_eq_none_iff]; push Not
        exact ⟨p₀, by simp [ρ', PMatch.insert_toFun]⟩
      · intro p' h' hs
        rw [sdiff_toFun_eq_some_iff] at hs
        by_cases hpp : p' = p₀
        · subst hpp; simp only [ρ', PMatch.insert_toFun, ↓reduceIte, Option.some.injEq] at hs
          exact hs.1.symm
        · simp only [ρ', PMatch.insert_toFun, hpp, ↓reduceIte] at hs
          exact False.elim (hs.2 hs.1)

theorem queryPigeonIfFree_deep (k : PMatch m → PHPTree m) (p : Fin (m + 1)) (ρ : PMatch m)
    (hlt : ρ.card < m) :
    ∃ ρ', ρ'.Extends ρ ∧ ρ'.card ≤ ρ.card + 1 ∧ ρ'.toFun p ≠ none ∧
      (∀ p' h', (ρ'.sdiff ρ).toFun p' = some h' → p' = p) ∧
      (queryPigeonIfFree k p ρ).depth ≤ (ρ'.sdiff ρ).card + (k ρ').depth := by
  rw [queryPigeonIfFree_eq]
  split
  · rename_i h hp
    refine ⟨ρ, PMatch.Extends.refl ρ, Nat.le_succ _, by simp [hp], ?_, ?_⟩
    · intro p' h' hp'; rw [sdiff_toFun_eq_some_iff] at hp'; exact False.elim (hp'.2 hp'.1)
    · exact Nat.le_add_left _ _
  · rename_i hp
    have hne_card : ρ.card ≠ m := by omega
    simp only [hne_card, ↓reduceIte, PHPTree.depth]
    have hpos : 0 < ρ.freeHoles.card := by rw [ρ.card_freeHoles]; omega
    obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp hpos
    have hh₀_none : ρ.inv h₀ = none := (PMatch.mem_freeHoles_iff ρ h₀).mp hh₀
    have hne : (univ : Finset (Fin m)).Nonempty := ⟨h₀, mem_univ h₀⟩
    obtain ⟨h₁, _, hsup⟩ := Finset.exists_mem_eq_sup univ hne
      (fun h' =>
        (if hh' : ρ.inv h' = none then k (ρ.insert p h' hh') else PHPTree.leaf false).depth)
    rw [hsup]
    by_cases hh₁ : ρ.inv h₁ = none
    · simp only [hh₁, ↓reduceDIte]
      let ρ' := ρ.insert p h₁ hh₁
      have hext : ρ'.Extends ρ := PMatch.Extends.insert ρ p h₁ hp hh₁
      have hcard : ρ'.card = ρ.card + 1 := PMatch.card_insert ρ p h₁ hp hh₁
      have hsd : (ρ'.sdiff ρ).card = 1 := by
        have hd := sdiff_disjoint_of_consistent (Consistent.of_extends hext (.refl ρ'))
        have hu := union_sdiff_eq_of_extends hext
        have hcu := hd.card_union
        rw [hu, hcard] at hcu
        omega
      have hkd : (k ρ').depth = (k (ρ.insert p h₁ hh₁)).depth := rfl
      refine ⟨ρ', hext, by omega, by simp [ρ', PMatch.insert_toFun], ?_, by omega⟩
      intro p' h' hs
      rw [sdiff_toFun_eq_some_iff] at hs
      by_cases hpp : p' = p
      · exact hpp
      · simp only [ρ', PMatch.insert_toFun, hpp, ↓reduceIte] at hs
        exact False.elim (hs.2 hs.1)
    · simp only [hh₁, ↓reduceDIte, PHPTree.depth]
      let ρ' := ρ.insert p h₀ hh₀_none
      have hext : ρ'.Extends ρ := PMatch.Extends.insert ρ p h₀ hp hh₀_none
      have hcard : ρ'.card = ρ.card + 1 := PMatch.card_insert ρ p h₀ hp hh₀_none
      have hsd : (ρ'.sdiff ρ).card = 1 := by
        have hd := sdiff_disjoint_of_consistent (Consistent.of_extends hext (.refl ρ'))
        have hu := union_sdiff_eq_of_extends hext
        have hcu := hd.card_union
        rw [hu, hcard] at hcu
        omega
      refine ⟨ρ', hext, by omega, by simp [ρ', PMatch.insert_toFun], ?_, by omega⟩
      intro p' h' hs
      rw [sdiff_toFun_eq_some_iff] at hs
      by_cases hpp : p' = p
      · exact hpp
      · simp only [ρ', PMatch.insert_toFun, hpp, ↓reduceIte] at hs
        exact False.elim (hs.2 hs.1)

theorem queryEdges_deep (k : PMatch m → PHPTree m) (es : List (Fin (m + 1) × Fin m)) (ρ : PMatch m)
    (hcap : ρ.card + 2 * es.length ≤ m) :
    ∃ ρ', ρ'.Extends ρ ∧ ρ'.card ≤ ρ.card + 2 * es.length ∧
      (∀ ph ∈ es, ρ'.toFun ph.1 ≠ none ∧ ρ'.inv ph.2 ≠ none) ∧
      (∀ p' h', (ρ'.sdiff ρ).toFun p' = some h' →
        (∃ h₀, (p', h₀) ∈ es) ∨ (∃ p₀, (p₀, h') ∈ es)) ∧
      (queryEdges k es ρ).depth ≤ (ρ'.sdiff ρ).card + (k ρ').depth := by
  induction es generalizing ρ with
  | nil =>
    refine ⟨ρ, PMatch.Extends.refl ρ, by simp, (fun _ h => nomatch h), ?_, Nat.le_add_left _ _⟩
    intro p' h' hs; rw [sdiff_toFun_eq_some_iff] at hs; exact False.elim (hs.2 hs.1)
  | cons ph rest ih =>
    rcases ph with ⟨p, h⟩
    simp only [List.length_cons] at hcap
    obtain ⟨ρ₁, h1e, h1c, h1p, h1t, h1d⟩ :=
      queryPigeonIfFree_deep (queryHoleIfFree (queryEdges k rest) h) p ρ (by omega)
    obtain ⟨ρ₂, h2e, h2c, h2h, h2t, h2d⟩ :=
      queryHoleIfFree_deep (queryEdges k rest) h ρ₁
    obtain ⟨ρ₃, h3e, h3c, h3cov, h3t, h3d⟩ := ih ρ₂ (by omega)
    have h31 : ρ₃.Extends ρ₁ := h3e.trans h2e
    have h30 : ρ₃.Extends ρ := h31.trans h1e
    -- Additive card identity: `(ρ₃ \ ρ).card = (ρ₃ \ ρ₂).card + (ρ₂ \ ρ₁).card + (ρ₁ \ ρ).card`
    have hcard_sdiff : ∀ {a b : PMatch m}, b.Extends a → (b.sdiff a).card + a.card = b.card := by
      intro a b hab
      have hd := sdiff_disjoint_of_consistent (Consistent.of_extends hab (.refl b))
      have hu := union_sdiff_eq_of_extends hab
      have hc := hd.card_union
      rw [hu] at hc; omega
    have hs30 := hcard_sdiff h30
    have hs32 := hcard_sdiff h3e
    have hs21 := hcard_sdiff h2e
    have hs10 := hcard_sdiff h1e
    refine ⟨ρ₃, h30, by simp only [List.length_cons]; omega, ?_, ?_,
      by simp only [queryEdges_cons]; omega⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · constructor
        · intro hn
          apply h1p
          cases hv : ρ₁.toFun p with
          | none => rfl
          | some v => have := h31 p v hv; rw [hn] at this; exact nomatch this
        · intro hn
          apply h2h
          rw [PMatch.inv_eq_none_iff] at hn ⊢
          intro q hq; exact hn q (h3e q h hq)
      · exact h3cov x hmem
    · intro p' h' hs
      rw [sdiff_toFun_eq_some_iff] at hs
      by_cases h1 : ρ₁.toFun p' = some h'
      · have hsd1 : (ρ₁.sdiff ρ).toFun p' = some h' :=
          (sdiff_toFun_eq_some_iff ρ₁ ρ p' h').mpr ⟨h1, hs.2⟩
        have hpeq := h1t p' h' hsd1
        subst hpeq
        exact Or.inl ⟨h, by simp⟩
      · by_cases h2 : ρ₂.toFun p' = some h'
        · have hsd2 : (ρ₂.sdiff ρ₁).toFun p' = some h' :=
            (sdiff_toFun_eq_some_iff ρ₂ ρ₁ p' h').mpr ⟨h2, h1⟩
          have hheq := h2t p' h' hsd2
          subst hheq
          exact Or.inr ⟨p, by simp⟩
        · have hsd3 : (ρ₃.sdiff ρ₂).toFun p' = some h' :=
            (sdiff_toFun_eq_some_iff ρ₃ ρ₂ p' h').mpr ⟨hs.1, h2⟩
          rcases h3t p' h' hsd3 with ⟨h₀, hh₀⟩ | ⟨p₀, hp₀⟩
          · exact Or.inl ⟨h₀, by simp [hh₀]⟩
          · exact Or.inr ⟨p₀, by simp [hp₀]⟩

/-- A valid multi-stage trace of `canonTreeAux` from initial partial matching `ρ₀`. -/
inductive StageTrace (D : List (PMatch m)) (t : ℕ) :
    PMatch m → PMatch m → List (PMatch m × PMatch m) → Prop
  | nil (ρ : PMatch m) : StageTrace D t ρ ρ []
  | cons {ρ₀ ρ₁ ρ₂ : PMatch m} {π σ β : PMatch m} {rest : List (PMatch m × PMatch m)} :
      D.find? (fun π' => decide (ρ₀.Consistent π')) = some π →
      π.card ≤ t →
      σ = π.sdiff ρ₀ →
      0 < σ.card →
      (hdisj : ρ₀.Disjoint β) →
      StageCover σ β →
      ρ₁ = ρ₀.union β hdisj.consistent →
      StageTrace D t ρ₁ ρ₂ rest →
      StageTrace D t ρ₀ ρ₂ ((σ, β) :: rest)

theorem StageTrace.extends {D : List (PMatch m)} {t : ℕ} {ρ₀ ρ₂ : PMatch m}
    {st : List (PMatch m × PMatch m)} (ht : StageTrace D t ρ₀ ρ₂ st) : ρ₂.Extends ρ₀ := by
  induction ht with
  | nil _ => exact .refl _
  | cons _ _ _ _ hd _ hρ₁ _ ih =>
    rw [hρ₁] at ih
    exact ih.trans (PMatch.union_extends_left _ _ hd.consistent)

theorem StageTrace.card_eq {D : List (PMatch m)} {t : ℕ} {ρ₀ ρ₂ : PMatch m}
    {st : List (PMatch m × PMatch m)} (ht : StageTrace D t ρ₀ ρ₂ st) :
    ρ₂.card = ρ₀.card + (st.map fun sb => sb.2.card).sum := by
  induction ht with
  | nil _ => simp
  | cons _ _ _ _ hd _ hρ₁ _ ih =>
    rw [hρ₁, hd.card_union] at ih
    simp [List.map_cons, List.sum_cons, ih, Nat.add_assoc]

theorem exists_deep_trace {D : List (PMatch m)} {t ℓ s : ℕ}
    (hD : ∀ π ∈ D, π.card ≤ t) (ht : 1 ≤ t) (hcap : s + 2 * t ≤ ℓ) (_hℓm : ℓ ≤ m)
    {ρ : PMatch m} (hρ : ρ ∈ matchings m ℓ) (hdeep : s ≤ (canonTree D ρ).depth) :
    ∃ (ρ_end : PMatch m) (st : List (PMatch m × PMatch m)),
      StageTrace D t ρ ρ_end st ∧
      s ≤ (st.map fun sb => sb.2.card).sum ∧
      (st.map fun sb => sb.2.card).sum < s + 2 * t := by
  have hρcard : ρ.card + ℓ = m := (Finset.mem_filter.mp hρ).2
  have hgen : ∀ (r fuel : ℕ) (ρ_cur : PMatch m),
      r ≤ (canonTreeAux D fuel ρ_cur).depth →
      ρ_cur.card + r + 2 * t ≤ m →
      ∃ (ρ_end : PMatch m) (st : List (PMatch m × PMatch m)),
        StageTrace D t ρ_cur ρ_end st ∧
        r ≤ (st.map fun sb => sb.2.card).sum ∧
        (st.map fun sb => sb.2.card).sum < r + 2 * t := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro fuel ρ_cur hdep hroom
      cases r with
      | zero =>
        exact ⟨ρ_cur, [], .nil ρ_cur, by simp, by simp; omega⟩
      | succ r' =>
        cases fuel with
        | zero =>
          simp only [canonTreeAux_zero] at hdep
          cases hf : D.find? (fun π => decide (ρ_cur.Consistent π)) <;>
            simp only [hf, PHPTree.depth_leaf] at hdep <;> omega
        | succ fuel' =>
          simp only [canonTreeAux_succ] at hdep
          cases hf : D.find? (fun π => decide (ρ_cur.Consistent π)) with
          | none => simp only [hf, PHPTree.depth_leaf] at hdep; omega
          | some π =>
            simp only [hf] at hdep
            have hπmem := List.mem_of_find?_eq_some hf
            have hπcon : ρ_cur.Consistent π := by simpa using List.find?_some hf
            have hπcard : π.card ≤ t := hD π hπmem
            cases hes : missingEdges π ρ_cur with
            | nil => simp only [hes, PHPTree.depth] at hdep; omega
            | cons ph rest =>
              simp only [hes] at hdep
              have hes_len : (ph :: rest).length ≤ t := by
                rw [← hes]; exact le_trans (missingEdges_length_le π ρ_cur) hπcard
              obtain ⟨ρ₁, h1e, h1c, h1cov, h1t, h1d⟩ :=
                queryEdges_deep (canonTreeAux D fuel') (ph :: rest) ρ_cur (by omega)
              let σ := π.sdiff ρ_cur
              let β := ρ₁.sdiff ρ_cur
              have hdisj : ρ_cur.Disjoint β :=
                sdiff_disjoint_of_consistent (Consistent.of_extends h1e (.refl ρ₁))
              have hρ₁_eq : ρ₁ = ρ_cur.union β hdisj.consistent :=
                (union_sdiff_eq_of_extends h1e).symm
              have hσpos : 0 < σ.card := by
                have hph_mem : ph ∈ missingEdges π ρ_cur := by rw [hes]; simp
                have hph := (mem_missingEdges_iff π ρ_cur ph.1 ph.2).mp hph_mem
                refine Finset.card_pos.mpr ⟨ph.1, ?_⟩
                rw [PMatch.mem_dom_iff]
                exact ⟨ph.2, (sdiff_toFun_eq_some_iff π ρ_cur ph.1 ph.2).mpr hph⟩
              have hsc : StageCover σ β := by
                refine ⟨fun p hp => ?_, fun h hh => ?_, fun p h hbp => ?_⟩
                · cases hv : σ.toFun p with
                  | none => exact False.elim (hp hv)
                  | some h0 =>
                    have hmem : (p, h0) ∈ ph :: rest := by
                      rw [← hes, mem_missingEdges_iff]
                      exact (sdiff_toFun_eq_some_iff π ρ_cur p h0).mp hv
                    have h1p := (h1cov (p, h0) hmem).1
                    have hρ0p : ρ_cur.toFun p = none := by
                      rcases (sdiff_disjoint_of_consistent hπcon).1 p with hnone | hnone
                      · exact hnone
                      · rw [hv] at hnone; exact nomatch hnone
                    cases h1v : ρ₁.toFun p with
                    | none => exact False.elim (h1p h1v)
                    | some h' =>
                      have : β.toFun p = some h' :=
                        (sdiff_toFun_eq_some_iff ρ₁ ρ_cur p h').mpr ⟨h1v, by simp [hρ0p]⟩
                      simp [this]
                · cases hv : σ.inv h with
                  | none => exact False.elim (hh hv)
                  | some p0 =>
                    have hσp : σ.toFun p0 = some h := (σ.inv_eq_some_iff p0 h).mp hv
                    have hmem : (p0, h) ∈ ph :: rest := by
                      rw [← hes, mem_missingEdges_iff]
                      exact (sdiff_toFun_eq_some_iff π ρ_cur p0 h).mp hσp
                    have h1h := (h1cov (p0, h) hmem).2
                    have hρ0h : ρ_cur.inv h = none := by
                      rcases (sdiff_disjoint_of_consistent hπcon).2 h with hnone | hnone
                      · exact hnone
                      · rw [hv] at hnone; exact nomatch hnone
                    cases h1v : ρ₁.inv h with
                    | none => exact False.elim (h1h h1v)
                    | some p' =>
                      have hp' : ρ₁.toFun p' = some h := (ρ₁.inv_eq_some_iff p' h).mp h1v
                      have hρ0p' : ρ_cur.toFun p' ≠ some h := fun hr =>
                        (ρ_cur.inv_eq_none_iff h).mp hρ0h p' hr
                      have hbp' : β.toFun p' = some h :=
                        (sdiff_toFun_eq_some_iff ρ₁ ρ_cur p' h).mpr ⟨hp', hρ0p'⟩
                      rw [ne_eq, β.inv_eq_none_iff]; push Not; exact ⟨p', hbp'⟩
                · rcases h1t p h hbp with ⟨h₀, hh₀⟩ | ⟨p₀, hp₀⟩
                  · left
                    rw [← hes, mem_missingEdges_iff] at hh₀
                    have : σ.toFun p = some h₀ :=
                      (sdiff_toFun_eq_some_iff π ρ_cur p h₀).mpr hh₀
                    simp [this]
                  · right
                    rw [← hes, mem_missingEdges_iff] at hp₀
                    have : σ.toFun p₀ = some h :=
                      (sdiff_toFun_eq_some_iff π ρ_cur p₀ h).mpr hp₀
                    rw [ne_eq, σ.inv_eq_none_iff]; push Not; exact ⟨p₀, this⟩
              have hβ_le : β.card ≤ 2 * t :=
                le_trans hsc.card_le_two_mul (Nat.mul_le_mul_left 2
                  (le_trans (sdiff_card_le_left π ρ_cur) hπcard))
              have hβ_pos : 0 < β.card := lt_of_lt_of_le hσpos hsc.card_le_left
              by_cases hdone : r' + 1 ≤ β.card
              · exact ⟨ρ₁, [(σ, β)], .cons hf hπcard rfl hσpos hdisj hsc hρ₁_eq (.nil ρ₁),
                  by simpa using hdone, by simp; omega⟩
              · have hnext_r : r' + 1 - β.card < r' + 1 := by omega
                have hβk : β.card = (ρ₁.sdiff ρ_cur).card := rfl
                have hnext_dep : r' + 1 - β.card ≤ (canonTreeAux D fuel' ρ₁).depth := by omega
                have hρ₁_card : ρ₁.card = ρ_cur.card + β.card := by
                  rw [hρ₁_eq, hdisj.card_union]
                obtain ⟨ρ_end, rest_st, htr, hge, hlt⟩ :=
                  ih (r' + 1 - β.card) hnext_r fuel' ρ₁ hnext_dep (by omega)
                exact ⟨ρ_end, (σ, β) :: rest_st,
                  .cons hf hπcard rfl hσpos hdisj hsc hρ₁_eq htr,
                  by simp [List.map_cons, List.sum_cons]; omega,
                  by simp [List.map_cons, List.sum_cons]; omega⟩
  exact hgen s (m - ρ.card) ρ hdeep (by omega)

end DeepTrace

/-! ## Razborov encoding and decoding of stage traces -/

section RazborovEncoding

variable {m : ℕ}

/-- One encoded edge of `σ` in Razborov's stage encoding. -/
structure StageEntry (m t : ℕ) where
  /-- Index of the queried edge within the current DNF term. -/
  idx : Fin t
  /-- Whether this entry terminates the current stage. -/
  endStage : Bool
  /-- Partner encoding: either an in-stage index or a free pigeon. -/
  partner : Sum (Fin t) (Fin (m + 1))
  deriving DecidableEq

/-- Set `endStage := true` on the last element of a list, `false` on all others. -/
@[expose] def markLast {t : ℕ} : List (StageEntry m t) → List (StageEntry m t)
  | [] => []
  | [e] => [{ e with endStage := true }]
  | e :: rest => { e with endStage := false } :: markLast rest

theorem markLast_length {t : ℕ} (l : List (StageEntry m t)) :
    (markLast l).length = l.length := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => rfl
    | cons e' rest' => simp [markLast, ih]

theorem markLast_countRight {t : ℕ} (l : List (StageEntry m t)) :
    ((markLast l).filter fun e => e.partner.isRight).length =
      (l.filter fun e => e.partner.isRight).length := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [markLast, List.filter_cons, List.filter_nil]
      cases e.partner.isRight <;> rfl
    | cons e' rest' =>
      change (({ e with endStage := false } :: markLast (e' :: rest')).filter
        fun e => e.partner.isRight).length =
        ((e :: e' :: rest').filter fun e => e.partner.isRight).length
      rw [List.filter_cons, List.filter_cons]
      dsimp only
      split_ifs <;> simp [ih]

/-- Split a list of `StageEntry`s at the first `endStage = true`. -/
@[expose] def splitStage {t : ℕ} :
    List (StageEntry m t) → List (StageEntry m t) × List (StageEntry m t)
  | [] => ([], [])
  | e :: rest =>
    if e.endStage then ([e], rest)
    else
      let p := splitStage rest
      (e :: p.1, p.2)

theorem splitStage_markLast_append {t : ℕ} (l rest : List (StageEntry m t)) (hne : l ≠ []) :
    splitStage (markLast l ++ rest) = (markLast l, rest) := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons e tl ih =>
    cases tl with
    | nil => simp [markLast, splitStage]
    | cons e' tl' =>
      simp only [markLast, List.cons_append, splitStage, Bool.false_eq_true, ↓reduceIte]
      rw [ih (List.cons_ne_nil e' tl')]

/-- Encode one stage `(π, σ, β)` into `σ.card` `StageEntry`s. -/
@[expose] def encodeOneStage {t : ℕ} (π σ β : PMatch m) (hπ : π.card ≤ t) :
    List (StageEntry m t) :=
  let es := π.edges
  let raw : List (StageEntry m t) :=
    (List.finRange es.length).filterMap fun i =>
      if σ.toFun (es[i]).1 == some (es[i]).2 then
        let idx : Fin t := ⟨i.1, lt_of_lt_of_le i.2 (by rw [edges_length]; exact hπ)⟩
        let partner : Sum (Fin t) (Fin (m + 1)) :=
          match β.inv (es[i]).2 with
          | none => Sum.inr (es[i]).1
          | some p' =>
            match (List.finRange es.length).find? fun j =>
                es[j].1 == p' && (σ.toFun p').isSome with
            | some j => Sum.inl ⟨j.1, lt_of_lt_of_le j.2 (by rw [edges_length]; exact hπ)⟩
            | none => Sum.inr p'
        some ⟨idx, false, partner⟩
      else none
  markLast raw

/-- Decode `σ` from `π.edges` and a stage's `StageEntry` chunk. -/
@[expose] def decodeSigma {t : ℕ} (π : PMatch m) (chunk : List (StageEntry m t)) :
    Option (PMatch m) :=
  let es := π.edges
  let pairs : List (Fin (m + 1) × Fin m) :=
    chunk.filterMap fun e => es[e.idx.1]?
  ofFunChecked fun p => (pairs.find? fun x => x.1 == p).map Prod.snd

/-- Decode `βin = restrictRan σ β` from `π.edges` and a stage's `StageEntry` chunk. -/
@[expose] def decodeBetaIn {t : ℕ} (π : PMatch m) (chunk : List (StageEntry m t)) :
    Option (PMatch m) :=
  let es := π.edges
  let pairs : List (Fin (m + 1) × Fin m) :=
    chunk.filterMap fun e =>
      (es[e.idx.1]?).bind fun (_, h) =>
        match e.partner with
        | Sum.inl j => (es[j.1]?).map fun (p', _) => (p', h)
        | Sum.inr p' => some (p', h)
  ofFunChecked fun p => (pairs.find? fun x => x.1 == p).map Prod.snd

/-- Decode `ρ₀` from `(τ, entries)` by peeling stages recursively. -/
@[expose] def decodeTrace {t : ℕ} (D : List (PMatch m)) :
    ℕ → PMatch m → List (StageEntry m t) → Option (PMatch m)
  | 0, τ, [] => some τ
  | 0, _, _ :: _ => none
  | _ + 1, τ, [] => some τ
  | fuel + 1, τ, e :: rest =>
    let (chunk, tail) := splitStage (e :: rest)
    match D.find? fun π => decide (τ.Consistent π) with
    | none => none
    | some π =>
      match decodeSigma π chunk, decodeBetaIn π chunk with
      | some σ, some βin =>
        match ofFunChecked (recoverBetaFun σ βin τ) with
        | none => none
        | some β =>
          match replaceStage τ β with
          | none => none
          | some τ' =>
            (decodeTrace D fuel τ' tail).map fun ρ₁ => eraseDom ρ₁ β
      | _, _ => none

theorem edges_nodup_fst (π : PMatch m) : (π.edges.map Prod.fst).Nodup := by
  have h1 : π.edges.map Prod.fst =
      (List.finRange (m + 1)).filter fun p => (π.toFun p).isSome := by
    rw [PMatch.edges_eq]
    induction (List.finRange (m + 1)) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases hval : π.toFun p with
      | none => simpa [hval] using ih
      | some h => simpa [hval] using congrArg (List.cons p) ih
  rw [h1]
  exact (List.nodup_finRange (m + 1)).filter _

theorem encodeOneStage_props {t : ℕ} {ρ₀ π σ β : PMatch m}
    (hπ : π.card ≤ t) (hσ : σ = π.sdiff ρ₀) (hc : StageCover σ β) :
    let chunk := encodeOneStage π σ β hπ
    chunk.length = σ.card ∧
    (chunk.filter fun e => e.partner.isRight).length = β.card - σ.card ∧
    decodeSigma π chunk = some σ ∧
    decodeBetaIn π chunk = some (restrictRan σ β) := by
  dsimp only
  unfold encodeOneStage
  set es := π.edges
  let mkEntry : Fin es.length → Option (StageEntry m t) := fun i =>
    if σ.toFun (es[i]).1 == some (es[i]).2 then
      let idx : Fin t := ⟨i.1, lt_of_lt_of_le i.2 (by rw [edges_length]; exact hπ)⟩
      let partner : Sum (Fin t) (Fin (m + 1)) :=
        match β.inv (es[i]).2 with
        | none => Sum.inr (es[i]).1
        | some p' =>
          match (List.finRange es.length).find? fun j =>
              es[j].1 == p' && (σ.toFun p').isSome with
          | some j => Sum.inl ⟨j.1, lt_of_lt_of_le j.2 (by rw [edges_length]; exact hπ)⟩
          | none => Sum.inr p'
      some ⟨idx, false, partner⟩
    else none
  set raw : List (StageEntry m t) := (List.finRange es.length).filterMap mkEntry
  have hσ_sub : ∀ p h, σ.toFun p = some h → π.toFun p = some h := by
    intro p h hp; rw [hσ, sdiff_toFun_eq_some_iff] at hp; exact hp.1
  have hes_edge : ∀ (i : Fin es.length), π.toFun (es[i]).1 = some (es[i]).2 := fun i =>
    (mem_edges_iff π _ _).mp (List.getElem_mem i.2)
  have hes_inj : ∀ (i j : Fin es.length), (es[i]).1 = (es[j]).1 → i = j := by
    intro i j hij
    have hnd := edges_nodup_fst π
    rw [List.nodup_iff_injective_getElem] at hnd
    have hlt1 : i.1 < (es.map Prod.fst).length := by simp [i.2]
    have hlt2 : j.1 < (es.map Prod.fst).length := by simp [j.2]
    have hEq := hnd (a₁ := ⟨i.1, hlt1⟩) (a₂ := ⟨j.1, hlt2⟩) (by simpa using hij)
    exact Fin.ext (Fin.mk.inj hEq)
  have hmark_idx : ∀ l : List (StageEntry m t),
      (markLast l).map StageEntry.idx = l.map StageEntry.idx := by
    intro l; induction l with
    | nil => rfl
    | cons e tl ih => cases tl with | nil => rfl | cons e' tl' => simp [markLast, ih]
  have hmark_pair : ∀ l : List (StageEntry m t),
      (markLast l).map (fun e => (e.idx, e.partner)) = l.map (fun e => (e.idx, e.partner)) := by
    intro l; induction l with
    | nil => rfl
    | cons e tl ih => cases tl with | nil => rfl | cons e' tl' => simp [markLast, ih]
  -- Index set of `σ`-edges inside `Fin es.length`
  let σIdxs : List (Fin es.length) :=
    (List.finRange es.length).filter fun i => σ.toFun (es[i]).1 == some (es[i]).2
  have hraw_len : raw.length = σIdxs.length := by
    have hgen : ∀ l : List (Fin es.length),
        (l.filterMap mkEntry).length =
          (l.filter fun i => σ.toFun (es[i]).1 == some (es[i]).2).length := by
      intro l; induction l with
      | nil => rfl
      | cons i is ih =>
        rw [List.filterMap_cons, List.filter_cons]
        have hmk : mkEntry i = if σ.toFun (es[i]).1 == some (es[i]).2 then
            some ⟨⟨i.1, lt_of_lt_of_le i.2 (by rw [edges_length]; exact hπ)⟩, false,
              match β.inv (es[i]).2 with
              | none => Sum.inr (es[i]).1
              | some p' =>
                match (List.finRange es.length).find? fun j =>
                    es[j].1 == p' && (σ.toFun p').isSome with
                | some j => Sum.inl ⟨j.1, lt_of_lt_of_le j.2 (by rw [edges_length]; exact hπ)⟩
                | none => Sum.inr p'⟩ else none := rfl
        rw [hmk]
        by_cases hcond : (σ.toFun (es[i]).1 == some (es[i]).2) = true
        · simp only [hcond, ↓reduceIte, List.length_cons, ih]
        · have hcond' : (σ.toFun (es[i]).1 == some (es[i]).2) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hcond', Bool.false_eq_true, ↓reduceIte, ih]
    exact hgen (List.finRange es.length)
  have hσIdxs_len : σIdxs.length = σ.card := by
    have hnd : σIdxs.Nodup := (List.nodup_finRange es.length).filter _
    rw [← List.toFinset_card_of_nodup hnd, PMatch.card_eq]
    refine Finset.card_bij (fun i _ => (es[i]).1) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, σIdxs, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq] at hi
      rw [PMatch.mem_dom_iff]; exact ⟨(es[i]).2, hi⟩
    · intro i₁ _ i₂ _ hEq; exact hes_inj i₁ i₂ hEq
    · intro p hp
      rw [PMatch.mem_dom_iff] at hp
      rcases hp with ⟨h, hh⟩
      have hmem : (p, h) ∈ es := (mem_edges_iff π p h).mpr (hσ_sub p h hh)
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨i, hi⟩, ?_, by simp [hget]⟩
      simp [σIdxs, hget, hh]
  -- Count external partners in `raw`
  have hraw_ext : (raw.filter fun e => e.partner.isRight).length = β.card - σ.card := by
    have hfilt : (raw.filter fun e => e.partner.isRight).length =
        (σIdxs.filter fun i =>
          match β.inv (es[i]).2 with
          | none => true
          | some p' => (σ.toFun p').isNone).length := by
      -- Compare item-by-item on any list `l : List (Fin es.length)`
      have hfind_isSome : ∀ (p' : Fin (m + 1)),
          ((List.finRange es.length).find? fun j =>
              es[j].1 == p' && (σ.toFun p').isSome).isSome = (σ.toFun p').isSome := by
        intro p'
        cases hsp : σ.toFun p' with
        | none =>
          simp only [Option.isSome_none, Bool.and_false]
          have hfn : (List.finRange es.length).find? (fun _ => false) = none :=
            List.find?_eq_none.mpr fun _ _ => by simp
          rw [hfn]; rfl
        | some h0 =>
          simp only [Option.isSome_some, Bool.and_true]
          have hmem : (p', h0) ∈ es := (mem_edges_iff π p' h0).mpr (hσ_sub p' h0 hsp)
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
          cases hf : (List.finRange es.length).find? (fun j => es[j].1 == p') with
          | some _ => rfl
          | none =>
            have := List.find?_eq_none.mp hf ⟨j, hj⟩ (List.mem_finRange _)
            simp [hget] at this
      have hgen : ∀ l : List (Fin es.length),
          ((l.filterMap mkEntry).filter fun e => e.partner.isRight).length =
            ((l.filter fun i => σ.toFun (es[i]).1 == some (es[i]).2).filter fun i =>
              match β.inv (es[i]).2 with
              | none => true
              | some p' => (σ.toFun p').isNone).length := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih =>
          rw [List.filterMap_cons, List.filter_cons]
          have hmk : mkEntry i = if σ.toFun (es[i]).1 == some (es[i]).2 then
              some ⟨⟨i.1, lt_of_lt_of_le i.2 (by rw [edges_length]; exact hπ)⟩, false,
                match β.inv (es[i]).2 with
                | none => Sum.inr (es[i]).1
                | some p' =>
                  match (List.finRange es.length).find? fun j =>
                      es[j].1 == p' && (σ.toFun p').isSome with
                  | some j => Sum.inl ⟨j.1, lt_of_lt_of_le j.2 (by rw [edges_length]; exact hπ)⟩
                  | none => Sum.inr p'⟩ else none := rfl
          rw [hmk]
          by_cases hcond : (σ.toFun (es[i]).1 == some (es[i]).2) = true
          · simp only [hcond, ↓reduceIte, List.filter_cons]
            have hright :
                Sum.isRight (α := Fin t) (β := Fin (m + 1))
                  (match β.inv (es[i]).2 with
                  | none => Sum.inr (es[i]).1
                  | some p' =>
                    match (List.finRange es.length).find? fun j =>
                        es[j].1 == p' && (σ.toFun p').isSome with
                    | some j => Sum.inl ⟨j.1, lt_of_lt_of_le j.2 (by rw [edges_length]; exact hπ)⟩
                    | none => Sum.inr p') =
                (match β.inv (es[i]).2 with
                | none => true
                | some p' => (σ.toFun p').isNone) := by
              cases hbi : β.inv (es[i]).2 with
              | none => rfl
              | some p' =>
                have hfs := hfind_isSome p'
                cases hf : (List.finRange es.length).find?
                    (fun j => es[j].1 == p' && (σ.toFun p').isSome) with
                | some j =>
                  rw [hf] at hfs; simp only [Option.isSome_some] at hfs
                  cases hv : σ.toFun p' with
                  | none => simp [hv] at hfs
                  | some _ => dsimp only; rw [hf]; simp [hv]
                | none =>
                  rw [hf] at hfs; simp only [Option.isSome_none] at hfs
                  cases hv : σ.toFun p' with
                  | none => dsimp only; rw [hf]; simp [hv]
                  | some _ => simp [hv] at hfs
            rw [hright]
            cases (match β.inv (es[i]).2 with
              | none => true
              | some p' => (σ.toFun p').isNone)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
            · simp only [↓reduceIte, List.length_cons, ih]
          · have hcond' : (σ.toFun (es[i]).1 == some (es[i]).2) = false :=
              Bool.eq_false_iff.mpr hcond
            simp only [hcond', Bool.false_eq_true, ↓reduceIte]
            exact ih
      exact hgen (List.finRange es.length)
    rw [hfilt]
    set extIdxs := σIdxs.filter fun i =>
      match β.inv (es[i]).2 with | none => true | some p' => (σ.toFun p').isNone
    have hnd : extIdxs.Nodup := ((List.nodup_finRange es.length).filter _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hdom_sub : σ.dom ⊆ β.dom := by
      intro p hp
      rw [PMatch.mem_dom_iff] at hp ⊢
      rcases hp with ⟨h, hh⟩
      have hb := hc.dom_sub p (by simp [hh])
      cases hv : β.toFun p with
      | none => exact False.elim (hb hv)
      | some h' => exact ⟨h', rfl⟩
    have hcard_sdiff : (β.dom \ σ.dom).card = β.card - σ.card := by
      rw [Finset.card_sdiff_of_subset hdom_sub]; rfl
    rw [← hcard_sdiff]
    refine Finset.card_bij
      (fun i hi => match β.inv (es[i]).2 with | some p' => p' | none => (es[i]).1) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, extIdxs, σIdxs, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq] at hi
      rcases hi with ⟨hσi, hbi⟩
      have hinv_ne : σ.inv (es[i]).2 ≠ none := by
        rw [ne_eq, σ.inv_eq_none_iff]; push Not; exact ⟨(es[i]).1, hσi⟩
      have hβ_ne := hc.ran_sub (es[i]).2 hinv_ne
      cases hv : β.inv (es[i]).2 with
      | none => exact False.elim (hβ_ne hv)
      | some p' =>
        simp only [hv, Option.isNone_iff_eq_none] at hbi ⊢
        rw [Finset.mem_sdiff, PMatch.mem_dom_iff, PMatch.mem_dom_iff]
        refine ⟨⟨(es[i]).2, (β.inv_eq_some_iff p' (es[i]).2).mp hv⟩, ?_⟩
        rintro ⟨h', hh'⟩; rw [hbi] at hh'; exact nomatch hh'
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [List.mem_toFinset, extIdxs, σIdxs, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq] at hi₁ hi₂
      have h1_ne : β.inv (es[i₁]).2 ≠ none := hc.ran_sub _ (by
        rw [ne_eq, σ.inv_eq_none_iff]; push Not; exact ⟨_, hi₁.1⟩)
      have h2_ne : β.inv (es[i₂]).2 ≠ none := hc.ran_sub _ (by
        rw [ne_eq, σ.inv_eq_none_iff]; push Not; exact ⟨_, hi₂.1⟩)
      cases hv1 : β.inv (es[i₁]).2 with
      | none => exact False.elim (h1_ne hv1)
      | some p₁ =>
        cases hv2 : β.inv (es[i₂]).2 with
        | none => exact False.elim (h2_ne hv2)
        | some p₂ =>
          simp only [hv1, hv2] at hEq
          subst hEq
          have hheq : (es[i₁]).2 = (es[i₂]).2 := Option.some.inj
            (((β.inv_eq_some_iff p₁ _).mp hv1).symm.trans ((β.inv_eq_some_iff p₁ _).mp hv2))
          have hpeq := σ.inj (es[i₁]).1 (es[i₂]).1 (es[i₁]).2 hi₁.1 (hheq ▸ hi₂.1)
          exact hes_inj i₁ i₂ hpeq
    · intro p' hp'
      rw [Finset.mem_sdiff, PMatch.mem_dom_iff, PMatch.mem_dom_iff] at hp'
      rcases hp' with ⟨⟨h, hbp'⟩, hnotσ⟩
      have hσp'_none : σ.toFun p' = none := by
        cases hv : σ.toFun p' with
        | none => rfl
        | some h0 => exact False.elim (hnotσ ⟨h0, hv⟩)
      rcases hc.edge_touch p' h hbp' with hp1 | hh1
      · exact False.elim (hp1 hσp'_none)
      · cases hsi : σ.inv h with
        | none => exact False.elim (hh1 hsi)
        | some p =>
          have hσp : σ.toFun p = some h := (σ.inv_eq_some_iff p h).mp hsi
          have hmem : (p, h) ∈ es := (mem_edges_iff π p h).mpr (hσ_sub p h hσp)
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
          have hbi : β.inv h = some p' := (β.inv_eq_some_iff p' h).mpr hbp'
          refine ⟨⟨i, hi⟩, ?_, by simp [hget, hbi]⟩
          simp [extIdxs, σIdxs, hget, hσp, hbi, hσp'_none]
  refine ⟨by rw [markLast_length, hraw_len, hσIdxs_len],
    by rw [markLast_countRight, hraw_ext], ?_, ?_⟩
  · -- `decodeSigma π (markLast raw) = some σ`
    unfold decodeSigma
    have hmap : (markLast raw).filterMap (fun e => es[e.idx.1]?) =
        raw.filterMap (fun e => es[e.idx.1]?) := by
      have h := hmark_idx raw
      clear hraw_len hraw_ext
      have hgen : ∀ l₁ l₂ : List (StageEntry m t),
          l₁.map StageEntry.idx = l₂.map StageEntry.idx →
          l₁.filterMap (fun e => es[e.idx.1]?) = l₂.filterMap (fun e => es[e.idx.1]?) := by
        intro l₁; induction l₁ with
        | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => simp at h
        | cons a as ih =>
          intro l₂ h; cases l₂ with
          | nil => simp at h
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq] at h
            simp only [List.filterMap_cons, h.1, ih bs h.2]
      exact hgen _ _ h
    apply ofFunChecked_eq_some
    intro p
    dsimp only
    rw [hmap]
    set pairs := raw.filterMap fun e => es[e.idx.1]?
    have hpairs_iff : ∀ q h, (q, h) ∈ pairs ↔ σ.toFun q = some h := by
      intro q h
      simp only [pairs, raw, mkEntry, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨e, ⟨i, hi⟩, hget⟩
        split_ifs at hi with hcond
        rcases Option.some.inj hi with rfl
        simp only [List.getElem?_eq_getElem i.2, Option.some.injEq] at hget
        change es[i] = (q, h) at hget
        rw [hget] at hcond
        simpa [beq_iff_eq] using hcond
      · intro hσq
        have hmem : (q, h) ∈ es := (mem_edges_iff π q h).mpr (hσ_sub q h hσq)
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        have hcond : (σ.toFun (es[(⟨i, hi⟩ : Fin es.length)]).1 ==
            some (es[(⟨i, hi⟩ : Fin es.length)]).2) = true := by
          change (σ.toFun es[i].1 == some es[i].2) = true
          simp [hget, hσq]
        cases hmk : mkEntry ⟨i, hi⟩ with
        | none => simp [mkEntry, hget, hσq] at hmk
        | some e =>
          have heidx : e.idx.1 = i := by
            simp only [mkEntry, hcond, ↓reduceIte, Option.some.injEq] at hmk
            rw [← hmk]
          refine ⟨e, ⟨⟨i, hi⟩, hmk⟩, by simp [heidx, List.getElem?_eq_getElem hi, hget]⟩
    cases hfind : pairs.find? (fun x => x.1 == p) with
    | none =>
      cases hv : σ.toFun p with
      | none => rfl
      | some h =>
        have hno := List.find?_eq_none.mp hfind (p, h) ((hpairs_iff p h).mpr hv)
        simp at hno
    | some x =>
      have hxmem := List.mem_of_find?_eq_some hfind
      have hxeq : x.1 = p := by simpa [beq_iff_eq] using List.find?_some hfind
      have hσx := (hpairs_iff x.1 x.2).mp hxmem
      rw [hxeq] at hσx; simp [hσx]
  · -- `decodeBetaIn π (markLast raw) = some (restrictRan σ β)`
    unfold decodeBetaIn
    have hmap : (markLast raw).filterMap (fun e =>
        (es[e.idx.1]?).bind fun (_, h) =>
          match e.partner with
          | Sum.inl j => (es[j.1]?).map fun (p', _) => (p', h)
          | Sum.inr p' => some (p', h)) =
        raw.filterMap (fun e =>
        (es[e.idx.1]?).bind fun (_, h) =>
          match e.partner with
          | Sum.inl j => (es[j.1]?).map fun (p', _) => (p', h)
          | Sum.inr p' => some (p', h)) := by
      have h := hmark_pair raw
      have hgen : ∀ l₁ l₂ : List (StageEntry m t),
          l₁.map (fun e => (e.idx, e.partner)) = l₂.map (fun e => (e.idx, e.partner)) →
          l₁.filterMap (fun e => (es[e.idx.1]?).bind fun (_, h) =>
            match e.partner with
            | Sum.inl j => (es[j.1]?).map fun (p', _) => (p', h)
            | Sum.inr p' => some (p', h)) =
          l₂.filterMap (fun e => (es[e.idx.1]?).bind fun (_, h) =>
            match e.partner with
            | Sum.inl j => (es[j.1]?).map fun (p', _) => (p', h)
            | Sum.inr p' => some (p', h)) := by
        intro l₁; induction l₁ with
        | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => simp at h
        | cons a as ih =>
          intro l₂ h; cases l₂ with
          | nil => simp at h
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
            simp only [List.filterMap_cons, h.1.1, h.1.2, ih bs h.2]
      exact hgen _ _ h
    apply ofFunChecked_eq_some
    intro p
    dsimp only
    rw [hmap]
    set pairs := raw.filterMap fun e =>
      (es[e.idx.1]?).bind fun (_, h) =>
        match e.partner with
        | Sum.inl j => (es[j.1]?).map fun (p', _) => (p', h)
        | Sum.inr p' => some (p', h)
    have hpairs_iff : ∀ q h, (q, h) ∈ pairs ↔ (restrictRan σ β).toFun q = some h := by
      intro q h
      simp only [pairs, raw, mkEntry, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨e, ⟨i, hi⟩, hpair⟩
        split_ifs at hi with hcond
        rcases Option.some.inj hi with rfl
        have hσi : σ.toFun (es[i]).1 = some (es[i]).2 := by simpa [beq_iff_eq] using hcond
        have hinvσ : σ.inv (es[i]).2 ≠ none := by
          rw [ne_eq, σ.inv_eq_none_iff]; push Not; exact ⟨_, hσi⟩
        have hβne := hc.ran_sub (es[i]).2 hinvσ
        simp only [List.getElem?_eq_getElem i.2, Option.bind_some] at hpair
        cases hbi : β.inv (es[i]).2 with
        | none => exact False.elim (hβne hbi)
        | some p' =>
          simp only [hbi] at hpair
          have hbp' : β.toFun p' = some (es[i]).2 := (β.inv_eq_some_iff p' _).mp hbi
          cases hf : (List.finRange es.length).find?
              (fun j => es[j].1 == p' && (σ.toFun p').isSome) with
          | none =>
            simp only [hf, Option.some.injEq, Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            have hinvσ' : σ.inv (es[i.1]).2 ≠ none := hinvσ
            simp [restrictRan_toFun, hbp', hinvσ']
          | some j =>
            have hj := List.find?_some hf
            rw [Bool.and_eq_true, beq_iff_eq] at hj
            simp only [hf, List.getElem?_eq_getElem j.2, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            have hbpj' : β.toFun (es[j.1]).1 = some (es[i.1]).2 := by
              change β.toFun (es[j]).1 = some (es[i]).2; rwa [hj.1]
            have hinvσ' : σ.inv (es[i.1]).2 ≠ none := hinvσ
            simp [restrictRan_toFun, hbpj', hinvσ']
      · intro hrq
        simp only [restrictRan_toFun] at hrq
        cases hbq : β.toFun q with
        | none => simp [hbq] at hrq
        | some h0 =>
          simp only [hbq] at hrq
          split_ifs at hrq with hinvσ
          rcases Option.some.inj hrq with rfl
          cases hsi : σ.inv h0 with
          | none => exact False.elim (hinvσ hsi)
          | some p0 =>
            have hσp0 : σ.toFun p0 = some h0 := (σ.inv_eq_some_iff p0 h0).mp hsi
            have hmem : (p0, h0) ∈ es := (mem_edges_iff π p0 h0).mpr (hσ_sub p0 h0 hσp0)
            obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
            have hbi : β.inv h0 = some q := (β.inv_eq_some_iff q h0).mpr hbq
            have hget' : es[(⟨i, hi⟩ : Fin es.length)] = (p0, h0) := hget
            have hcond : (σ.toFun (es[(⟨i, hi⟩ : Fin es.length)]).1 ==
                some (es[(⟨i, hi⟩ : Fin es.length)]).2) = true := by
              rw [hget']; simp [hσp0]
            cases hmk : mkEntry ⟨i, hi⟩ with
            | none => simp [mkEntry, hget, hσp0] at hmk
            | some e =>
              refine ⟨e, ⟨⟨i, hi⟩, hmk⟩, ?_⟩
              simp only [mkEntry, hcond, ↓reduceIte, Option.some.injEq] at hmk
              rw [← hmk]
              simp only [List.getElem?_eq_getElem hi, hget, Option.bind_some]
              rw [hget', hbi]
              dsimp only
              cases hf : (List.finRange es.length).find?
                  (fun j => es[j].1 == q && (σ.toFun q).isSome) with
              | none => rfl
              | some j =>
                have hj := List.find?_some hf
                rw [Bool.and_eq_true, beq_iff_eq] at hj
                have hjeq : (es[j.1]).1 = q := hj.1
                simp [hjeq]
    cases hfind : pairs.find? (fun x => x.1 == p) with
    | none =>
      cases hv : (restrictRan σ β).toFun p with
      | none => rfl
      | some h =>
        have hno := List.find?_eq_none.mp hfind (p, h) ((hpairs_iff p h).mpr hv)
        simp at hno
    | some x =>
      have hxmem := List.mem_of_find?_eq_some hfind
      have hxeq : x.1 = p := by simpa [beq_iff_eq] using List.find?_some hfind
      have hrx := (hpairs_iff x.1 x.2).mp hxmem
      rw [hxeq] at hrx; simp [hrx]

/-- From any `StageTrace`, produce `(ρ*, entries)` such that `decodeTrace` recovers `ρ₀`
and `entries` has exact length `K` and exact external count `C` with `K + C = b` and `C ≤ K`. -/
theorem stageTrace_encode_decode {D : List (PMatch m)} {t : ℕ} {ρ₀ ρ_end : PMatch m}
    {st : List (PMatch m × PMatch m)} (ht : StageTrace D t ρ₀ ρ_end st) :
    ∃ (rem : PMatch m) (entries : List (StageEntry m t)) (hdisj : ρ₀.Disjoint rem),
      rem.dom = (ρ_end.sdiff ρ₀).dom ∧
      rem.ran = (ρ_end.sdiff ρ₀).ran ∧
      entries.length = (st.map fun sb => sb.1.card).sum ∧
      (entries.filter fun e => e.partner.isRight).length =
        (st.map fun sb => sb.2.card - sb.1.card).sum ∧
      ∀ fuel, st.length ≤ fuel →
        decodeTrace D fuel (ρ₀.union rem hdisj.consistent) entries = some ρ₀ := by
  induction ht with
  | nil ρ =>
    refine ⟨PMatch.empty, [],
      ⟨fun _ => Or.inr rfl,
       fun h => Or.inr ((PMatch.empty.inv_eq_none_iff h).mpr fun _ h0 => nomatch h0)⟩,
      ?_, ?_, by simp, by simp, fun fuel _ => ?_⟩
    · ext p; simp [PMatch.mem_dom_iff, PMatch.empty_toFun, sdiff_toFun_eq_some_iff]
    · ext h; simp [PMatch.mem_ran_iff, PMatch.empty_toFun, sdiff_toFun_eq_some_iff]
    · cases fuel <;> simp only [decodeTrace, Option.some.injEq]
      all_goals
        apply PMatch.ext; funext p; simp only [PMatch.union_toFun,
          PMatch.empty_toFun]; cases ρ.toFun p <;> rfl
  | @cons ρ₀ ρ₁ ρ₂ π σ β rest hf hπ hσ hσpos hρβ hsc hρ₁ hrest ih =>
    obtain ⟨rem_r, ent_r, hρ₁rem, hdom_r, hran_r, hlen_r, hext_r, hdec_r⟩ := ih
    have hρ₀rem : ρ₀.Disjoint rem_r := by
      refine ⟨fun p => ?_, fun h => ?_⟩
      · rcases hρ₁rem.1 p with h1 | h2
        · left; rw [hρ₁] at h1; simp only [PMatch.union_toFun] at h1
          cases hv : ρ₀.toFun p with | none => rfl | some _ => simp [hv] at h1
        · exact Or.inr h2
      · rcases hρ₁rem.2 h with h1 | h2
        · left; rw [PMatch.inv_eq_none_iff]; intro p hp
          exact (ρ₁.inv_eq_none_iff h).mp h1 p
            (by rw [hρ₁]; exact PMatch.union_extends_left ρ₀ β hρβ.consistent p h hp)
        · exact Or.inr h2
    have hβrem : β.Disjoint rem_r := by
      refine ⟨fun p => ?_, fun h => ?_⟩
      · rcases hρ₁rem.1 p with h1 | h2
        · left; rw [hρ₁] at h1; simp only [PMatch.union_toFun] at h1
          cases hv : ρ₀.toFun p with
          | none => simpa [hv] using h1
          | some _ =>
            rcases hρβ.1 p with h0 | hb0
            · rw [h0] at hv; exact nomatch hv
            · exact hb0
        · exact Or.inr h2
      · rcases hρ₁rem.2 h with h1 | h2
        · left; rw [PMatch.inv_eq_none_iff]; intro p hp
          exact (ρ₁.inv_eq_none_iff h).mp h1 p
            (by rw [hρ₁]; exact PMatch.union_extends_right ρ₀ β hρβ.consistent p h hp)
        · exact Or.inr h2
    let σs := swapMatch σ β
    have hρ₀σs : ρ₀.Disjoint σs := swapMatch_disjoint hsc hρβ
    have hσsrem : σs.Disjoint rem_r := disjoint_symm (swapMatch_disjoint hsc (disjoint_symm hβrem))
    let rem := σs.union rem_r hσsrem.consistent
    have hρ₀rem' : ρ₀.Disjoint rem := by
      refine ⟨fun p => ?_, fun h => ?_⟩
      · rcases hρ₀σs.1 p with h1 | h2
        · exact Or.inl h1
        · rcases hρ₀rem.1 p with h1' | h3
          · exact Or.inl h1'
          · right; simp [rem, PMatch.union_toFun, h2, h3]
      · rcases hρ₀σs.2 h with h1 | h2
        · exact Or.inl h1
        · rcases hρ₀rem.2 h with h1' | h3
          · exact Or.inl h1'
          · right; rw [PMatch.inv_eq_none_iff]; intro p hp
            rw [PMatch.union_toFun_eq_some_iff] at hp
            rcases hp with hp1 | hp2
            · exact (σs.inv_eq_none_iff h).mp h2 p hp1
            · exact (rem_r.inv_eq_none_iff h).mp h3 p hp2
    have hρ₂_ext_ρ₁ : ρ₂.Extends ρ₁ := hrest.extends
    have hρ₁_ext_ρ₀ : ρ₁.Extends ρ₀ := by rw [hρ₁]; exact PMatch.union_extends_left _ _ _
    have hdom_eq : rem.dom = (ρ₂.sdiff ρ₀).dom := by
      ext p
      simp only [rem, PMatch.mem_dom_iff, PMatch.union_toFun_eq_some_iff, exists_or]
      rw [← PMatch.mem_dom_iff, ← PMatch.mem_dom_iff, swapMatch_dom_eq hsc, hdom_r]
      simp only [PMatch.mem_dom_iff, sdiff_toFun_eq_some_iff]
      constructor
      · rintro (⟨h, hb⟩ | ⟨h, h2, h1⟩)
        · refine ⟨h,
            hρ₂_ext_ρ₁ p h (by rw [hρ₁]; exact PMatch.union_extends_right _ _ _ p h hb), ?_⟩
          rcases hρβ.1 p with h0 | hb0
          · simp [h0]
          · rw [hb] at hb0; exact nomatch hb0
        · refine ⟨h, h2, fun h0 => h1 (hρ₁_ext_ρ₀ p h h0)⟩
      · rintro ⟨h, h2, h0⟩
        by_cases h1 : ρ₁.toFun p = some h
        · left
          rw [hρ₁, PMatch.union_toFun_eq_some_iff] at h1
          rcases h1 with h1a | h1b
          · exact False.elim (h0 h1a)
          · exact ⟨h, h1b⟩
        · exact Or.inr ⟨h, h2, h1⟩
    have hran_eq : rem.ran = (ρ₂.sdiff ρ₀).ran := by
      ext h
      simp only [rem, PMatch.mem_ran_iff, PMatch.union_toFun_eq_some_iff, exists_or]
      rw [← PMatch.mem_ran_iff, ← PMatch.mem_ran_iff, swapMatch_ran_eq hsc, hran_r]
      simp only [PMatch.mem_ran_iff, sdiff_toFun_eq_some_iff]
      constructor
      · rintro (⟨p, hb⟩ | ⟨p, h2, h1⟩)
        · refine ⟨p,
            hρ₂_ext_ρ₁ p h (by rw [hρ₁]; exact PMatch.union_extends_right _ _ _ p h hb), ?_⟩
          rcases hρβ.1 p with h0 | hb0
          · simp [h0]
          · rw [hb] at hb0; exact nomatch hb0
        · refine ⟨p, h2, fun h0 => h1 (hρ₁_ext_ρ₀ p h h0)⟩
      · rintro ⟨p, h2, h0⟩
        by_cases h1 : ρ₁.toFun p = some h
        · left
          rw [hρ₁, PMatch.union_toFun_eq_some_iff] at h1
          rcases h1 with h1a | h1b
          · exact False.elim (h0 h1a)
          · exact ⟨p, h1b⟩
        · exact Or.inr ⟨p, h2, h1⟩
    set chunk := encodeOneStage π σ β hπ
    obtain ⟨hch_len, hch_ext, hdec_σ, hdec_βin⟩ := encodeOneStage_props hπ hσ hsc
    have hch_len' : chunk.length = σ.card := hch_len
    have hch_ext' : (chunk.filter fun e => e.partner.isRight).length = β.card - σ.card := hch_ext
    have hdec_σ' : decodeSigma π chunk = some σ := hdec_σ
    have hdec_βin' : decodeBetaIn π chunk = some (restrictRan σ β) := hdec_βin
    have hch_ne : chunk ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hch_len'; omega
    refine ⟨rem, chunk ++ ent_r, hρ₀rem', hdom_eq, hran_eq, ?_, ?_, ?_⟩
    · simp [List.length_append, hch_len', hlen_r]
    · simp [List.filter_append, List.length_append, hch_ext', hext_r]
    · intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel' =>
        have hcons_eq : ∃ e rest_ch, chunk ++ ent_r = e :: rest_ch := by
          cases hch : chunk with
          | nil => exact False.elim (hch_ne hch)
          | cons e rest_ch => exact ⟨e, rest_ch ++ ent_r, rfl⟩
        rcases hcons_eq with ⟨e0, rest0, heq0⟩
        rw [heq0]
        simp only [decodeTrace]
        rw [← heq0]
        have hsplit : splitStage (chunk ++ ent_r) = (chunk, ent_r) := by
          change splitStage (markLast _ ++ ent_r) = (markLast _, ent_r)
          apply splitStage_markLast_append
          intro hnil
          have hlen0 : chunk.length = 0 := by
            dsimp only [chunk, encodeOneStage]
            rw [hnil]; rfl
          omega
        rw [hsplit]
        dsimp only
        set τ := ρ₀.union rem hρ₀rem'.consistent
        have hτ_eq : τ = (ρ₀.union σs hρ₀σs.consistent).union rem_r
            (disjoint_union_right hρ₀σs hρ₀rem hσsrem).consistent := by
          ext p
          simp only [τ, rem, PMatch.union_toFun]
          cases ρ₀.toFun p <;> simp
        have hτ_ext_ρ₀ : τ.Extends ρ₀ := PMatch.union_extends_left _ _ _
        have hτ_ext_σs : τ.Extends σs := by
          rw [hτ_eq]
          exact (PMatch.union_extends_left _ _ _).trans (PMatch.union_extends_right _ _ _)
        have hτ_ext_π : τ.Extends π := by
          intro p h hp
          by_cases h0 : ρ₀.toFun p = some h
          · exact hτ_ext_ρ₀ p h h0
          · have hσp : σ.toFun p = some h := by rw [hσ, sdiff_toFun_eq_some_iff]; exact ⟨hp, h0⟩
            exact hτ_ext_σs p h (swapMatch_extends σ β p h hσp)
        -- `D.find? (τ.Consistent ·) = some π`
        have hfind_τ : D.find? (fun π' => decide (τ.Consistent π')) = some π := by
          have hgen : ∀ l : List (PMatch m),
              l.find? (fun π' => decide (ρ₀.Consistent π')) = some π →
              τ.Consistent π →
              l.find? (fun π' => decide (τ.Consistent π')) = some π := by
            intro l hl hcπ
            induction l with
            | nil => simp at hl
            | cons a as ihl =>
              simp only [List.find?_cons] at hl ⊢
              cases ha : decide (ρ₀.Consistent a) with
              | true =>
                rw [ha] at hl
                rcases Option.some.inj hl with rfl
                simp [decide_eq_true hcπ]
              | false =>
                rw [ha] at hl
                have hnot : ¬ τ.Consistent a := fun hta => by
                  have := decide_eq_true (consistent_of_extends_left hτ_ext_ρ₀ hta)
                  rw [ha] at this; exact nomatch this
                simp [decide_eq_false hnot, ihl hl]
          exact hgen D hf (Consistent.of_extends (.refl τ) hτ_ext_π)
        rw [hfind_τ]; dsimp only
        rw [hdec_σ', hdec_βin']; dsimp only
        have hrecβ : ofFunChecked (recoverBetaFun σ (restrictRan σ β) τ) = some β :=
          ofFunChecked_eq_some (recoverBetaFun_eq hsc hτ_ext_σs)
        rw [hrecβ]; dsimp only
        have hrep : replaceStage τ β = some (ρ₁.union rem_r hρ₁rem.consistent) := by
          rw [hτ_eq]
          have h := replaceStage_union hsc hρβ hρ₀rem hβrem
          simpa [hρ₁] using h
        rw [hrep]; dsimp only
        have hrec := hdec_r fuel' (by simp at hfuel; omega)
        rw [hrec]
        simp only [Option.map_some, Option.some.injEq]
        apply PMatch.ext; funext p
        simp only [eraseDom_toFun, hρ₁, PMatch.union_toFun]
        cases hb : β.toFun p with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          cases ρ₀.toFun p <;> rfl
        | some h =>
          simp only [Option.isSome_some, ↓reduceIte]
          rcases hρβ.1 p with h0 | hb0
          · exact h0.symm
          · rw [hb] at hb0; exact nomatch hb0

/-! ## Packing `StageEntry` lists into fixed-size `Fintype`s and counting -/

/-- Packed auxiliary encoding for fixed `(K, C)` of exact cardinality `(4 * t^2)^K * (m + 1)^C`. -/
abbrev PackedAux (m t K C : ℕ) : Type :=
  (Fin K → Fin t) × (Fin K → Bool) × (Fin K → Bool) × (Fin K → Fin t) × (Fin C → Fin (m + 1))

theorem card_packedAux (m t K C : ℕ) :
    Fintype.card (PackedAux m t K C) = (4 * t ^ 2) ^ K * (m + 1) ^ C := by
  simp only [PackedAux, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have h : t ^ K * 2 ^ K * 2 ^ K * t ^ K = (4 * t ^ 2) ^ K := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
  rw [← h]; ring

/-- Unpack `PackedAux m t K C` back into a `List (StageEntry m t)`. -/
@[expose] def unpackAuxList {t : ℕ} :
    List (Fin t × Bool × Bool × Fin t) → List (Fin (m + 1)) → List (StageEntry m t)
  | [], _ => []
  | (idx, endSt, false, j) :: rest, exts =>
    ⟨idx, endSt, Sum.inl j⟩ :: unpackAuxList rest exts
  | (idx, endSt, true, _) :: rest, p :: exts =>
    ⟨idx, endSt, Sum.inr p⟩ :: unpackAuxList rest exts
  | (_, _, true, _) :: _, [] => []

/-- Unpack `PackedAux m t K C` into `List (StageEntry m t)`. -/
@[expose] def unpackAux {t K C : ℕ} (a : PackedAux m t K C) : List (StageEntry m t) :=
  let (fIdx, fEnd, fExt, fInt, fP) := a
  let rows := (List.finRange K).map fun i => (fIdx i, fEnd i, fExt i, fInt i)
  let exts := (List.finRange C).map fP
  unpackAuxList rows exts

theorem unpackAux_pack {t : ℕ} (ht : 1 ≤ t) (entries : List (StageEntry m t)) :
    let K := entries.length
    let C := (entries.filter fun e => e.partner.isRight).length
    ∃ a : PackedAux m t K C, unpackAux a = entries := by
  intro K C
  let extList : List (Fin (m + 1)) := entries.filterMap fun e =>
    match e.partner with | Sum.inr p => some p | Sum.inl _ => none
  have hextLen : extList.length = C := by
    dsimp only [extList, C]
    induction entries with
    | nil => rfl
    | cons e tl ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases e.partner <;> simp [ih]
  let fIdx : Fin K → Fin t := fun i => entries[i].idx
  let fEnd : Fin K → Bool := fun i => entries[i].endStage
  let fExt : Fin K → Bool := fun i => entries[i].partner.isRight
  let fInt : Fin K → Fin t := fun i =>
    match entries[i].partner with | Sum.inl j => j | Sum.inr _ => ⟨0, ht⟩
  let fP : Fin C → Fin (m + 1) := fun j => extList[j.1]'(by rw [hextLen]; exact j.2)
  refine ⟨(fIdx, fEnd, fExt, fInt, fP), ?_⟩
  unfold unpackAux
  dsimp only
  have hrows : (List.finRange K).map (fun i => (fIdx i, fEnd i, fExt i, fInt i)) =
      entries.map fun e => (e.idx, e.endStage, e.partner.isRight,
        match e.partner with | Sum.inl j => j | Sum.inr _ => ⟨0, ht⟩) := by
    apply List.ext_getElem (by simp [K])
    intro i hi1 hi2
    simp [fIdx, fEnd, fExt, fInt]
  have hexts : (List.finRange C).map fP = extList := by
    apply List.ext_getElem (by simp [hextLen])
    intro i hi1 hi2
    simp [fP]
  rw [hrows, hexts]
  dsimp only [extList]
  clear fIdx fEnd fExt fInt fP hrows hexts hextLen K C
  induction entries with
  | nil => rfl
  | cons e tl ih =>
    simp only [List.map_cons, List.filterMap_cons]
    cases hp : e.partner with
    | inl j =>
      simp only [Sum.isRight_inl, unpackAuxList]
      rw [ih]; cases e; simp_all
    | inr p =>
      simp only [Sum.isRight_inr, unpackAuxList]
      rw [ih]; cases e; simp_all

end RazborovEncoding

end Papers.arxiv_2504_03320
