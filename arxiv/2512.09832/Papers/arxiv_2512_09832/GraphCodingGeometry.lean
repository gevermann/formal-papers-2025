module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2512_09832.GraphCodingBase

/-!
# Rigid Graph Coding Geometry (Domain & Gadget Uniqueness)

Builds on `GraphCodingBase.lean` to establish:

- `isCodeDom` / `isCodeNonDom`: complementary existential (Σ₁) characterizations of domain
  vertices in `codeGraphConfig O`.
- `IsGadgetWitness` and `isGadgetWitness_unique_codeGraphConfig`: purely existential (Σ₁)
  uniqueness and rigidity of every slot gadget, plus exact recovery of the bit
  `O (slotQuery σ) ≠ 0` from the end-cap edge `e₁ — e₅`.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration

namespace Papers.arxiv_2512_09832

section CodingGeometry
/-! ### 4. Domain vertex characterization (`isCodeDom` / `isCodeNonDom`) -/

/-- A vertex `u` is a **domain vertex** if it has at least 5 pairwise distinct neighbors. -/
@[expose] def isCodeDom (d : RelationalConfiguration Language.graph ℕ) (u : ℕ) : Prop :=
  ∃ w : Fin 5 → ℕ, Function.Injective w ∧ ∀ i : Fin 5, d.eval (adjAtom u (w i)) = true

/-- Existential non-domain witness: distance `≤ 2` from a distinct domain vertex, or in a
triangle. -/
@[expose] def isCodeNonDom (d : RelationalConfiguration Language.graph ℕ) (u : ℕ) : Prop :=
  (∃ w : ℕ, w ≠ u ∧ isCodeDom d w ∧
    (d.eval (adjAtom u w) = true ∨
      ∃ z : ℕ, d.eval (adjAtom u z) = true ∧ d.eval (adjAtom z w) = true)) ∨
  (∃ x y : ℕ, d.eval (adjAtom u x) = true ∧ d.eval (adjAtom u y) = true ∧
    d.eval (adjAtom x y) = true)

theorem isCodeDom_of_perm_smul {c d : RelationalConfiguration Language.graph ℕ}
    {f : Equiv.Perm ℕ} (hf : f • c = d) (u : ℕ) :
    isCodeDom c u ↔ isCodeDom d (f u) := by
  have hrel : ∀ x y, c.eval (adjAtom x y) = true ↔ d.eval (adjAtom (f x) (f y)) = true := by
    intro x y; rw [← hf, eval_perm_smul_adjAtom]; simp
  constructor
  · rintro ⟨w, hinj, hadj⟩
    exact ⟨f ∘ w, f.injective.comp hinj, fun i => (hrel u (w i)).mp (hadj i)⟩
  · rintro ⟨w, hinj, hadj⟩
    exact ⟨f.symm ∘ w, f.symm.injective.comp hinj,
      fun i => (hrel u (f.symm (w i))).mpr (by simpa using hadj i)⟩

theorem isCodeNonDom_of_perm_smul {c d : RelationalConfiguration Language.graph ℕ}
    {f : Equiv.Perm ℕ} (hf : f • c = d) (u : ℕ) :
    isCodeNonDom c u ↔ isCodeNonDom d (f u) := by
  have hrel : ∀ x y, c.eval (adjAtom x y) = true ↔ d.eval (adjAtom (f x) (f y)) = true := by
    intro x y; rw [← hf, eval_perm_smul_adjAtom]; simp
  constructor
  · rintro (⟨w, hne, hdom, hdist⟩ | ⟨x, y, h1, h2, h3⟩)
    · refine .inl ⟨f w, f.injective.ne hne, (isCodeDom_of_perm_smul hf w).mp hdom, ?_⟩
      rcases hdist with h1 | ⟨z, h1, h2⟩
      · exact .inl ((hrel u w).mp h1)
      · exact .inr ⟨f z, (hrel u z).mp h1, (hrel z w).mp h2⟩
    · exact .inr ⟨f x, f y, (hrel u x).mp h1, (hrel u y).mp h2, (hrel x y).mp h3⟩
  · rintro (⟨w, hne, hdom, hdist⟩ | ⟨x, y, h1, h2, h3⟩)
    · refine .inl ⟨f.symm w, fun h => hne (by rw [← h, Equiv.apply_symm_apply]),
        (isCodeDom_of_perm_smul hf (f.symm w)).mpr (by simpa using hdom), ?_⟩
      rcases hdist with h1 | ⟨z, h1, h2⟩
      · exact .inl ((hrel u (f.symm w)).mpr (by simpa using h1))
      · exact .inr ⟨f.symm z, (hrel u (f.symm z)).mpr (by simpa using h1),
          (hrel (f.symm z) (f.symm w)).mpr (by simpa using h2)⟩
    · exact .inr ⟨f.symm x, f.symm y, (hrel u (f.symm x)).mpr (by simpa using h1),
        (hrel u (f.symm y)).mpr (by simpa using h2),
        (hrel (f.symm x) (f.symm y)).mpr (by simpa using h3)⟩

private theorem card_four_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have := Finset.card_insert_le a {b, c, d}
  have := Finset.card_insert_le b {c, d}
  have := Finset.card_insert_le c {d}
  simp at *; omega

/-- Every gadget vertex in `codeSimpleGraph O` has at most 4 neighbors. -/
private theorem exists_fin4_neighbors_gad (O : ℕ → ℕ) (σ : CodeSlot) (idx : Fin (slotSize σ)) :
    ∃ s : Finset CodeVertex, s.card ≤ 4 ∧
      ∀ v : CodeVertex, codeAdj O (.gad σ idx) v → v ∈ s := by
  classical
  set m := slotM σ; set k := slotK σ
  have hm : 0 < m := slotM_pos σ; have hk : 2 ≤ k := slotK_ge_two σ
  let mkG (t : ℕ) : CodeVertex := if ht : t < slotSize σ then .gad σ ⟨t, ht⟩ else .dom 0
  have hmkG : ∀ (j : Fin (slotSize σ)), mkG j.1 = .gad σ j := fun j => by simp [mkG, j.2]
  by_cases h1 : idx.1 < m
  · refine ⟨{(slotTup σ)[idx.1]?.map CodeVertex.dom |>.getD (.dom 0), mkG (m + idx.1),
        mkG (m + idx.1), mkG (m + idx.1)}, card_four_le _ _ _ _, fun v hv => ?_⟩
    cases v with
    | dom _ => rw [codeAdj_gad_dom] at hv; simp [hv.2]
    | gad σ₂ j =>
      obtain ⟨hσ, hadj⟩ := hv; subst σ₂
      have hj := localAdj_bridge hm hk hadj h1
      simp [← hmkG j, hj]
  · by_cases h2 : idx.1 < 2 * m
    · refine ⟨{mkG (idx.1 - m), mkG (idx.1 - 1), mkG (idx.1 + 1), mkG (2 * m)},
        card_four_le _ _ _ _, fun v hv => ?_⟩
      cases v with
      | dom _ => exact absurd hv.1 h1
      | gad σ₂ j =>
        obtain ⟨hσ, hadj⟩ := hv; subst σ₂
        rcases localAdj_spine hm hk hadj (by omega) h2 with hj | ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩ <;>
          simp [← hmkG j, hj]
    · by_cases h3 : idx.1 < 2 * m + k
      · by_cases h0 : idx.1 = 2 * m
        · refine ⟨{mkG m, mkG (idx.1 + 1), mkG (idx.1 + k + 1), mkG m},
            card_four_le _ _ _ _, fun v hv => ?_⟩
          cases v with
          | dom _ => exact absurd hv.1 h1
          | gad σ₂ j =>
            obtain ⟨hσ, hadj⟩ := hv; subst σ₂
            rcases localAdj_tBase hm hk hadj (by omega) h3 with
              ⟨_, hj⟩ | ⟨hlt, _⟩ | hj | ⟨hlt, _⟩ | hj
            · simp [← hmkG j, hj]
            · omega
            · simp [← hmkG j, hj]
            · omega
            · simp [← hmkG j, hj]
        · refine ⟨{mkG (idx.1 - 1), mkG (idx.1 + 1), mkG (idx.1 + k), mkG (idx.1 + k + 1)},
            card_four_le _ _ _ _, fun v hv => ?_⟩
          cases v with
          | dom _ => exact absurd hv.1 h1
          | gad σ₂ j =>
            obtain ⟨hσ, hadj⟩ := hv; subst σ₂
            rcases localAdj_tBase hm hk hadj (by omega) h3 with
              ⟨he, _⟩ | ⟨_, hj⟩ | hj | ⟨_, hj⟩ | hj
            · exact absurd he h0
            · simp [← hmkG j, hj]
            · simp [← hmkG j, hj]
            · simp [← hmkG j, hj]
            · simp [← hmkG j, hj]
      · by_cases h4 : idx.1 = 2 * m + k
        · refine ⟨{mkG (2 * m + k - 1), mkG (2 * m + 2 * k),
            mkG (2 * m + 2 * k + 1), mkG (2 * m + 2 * k + 2)},
            card_four_le _ _ _ _, fun v hv => ?_⟩
          cases v with
          | dom _ => exact absurd hv.1 h1
          | gad σ₂ j =>
            obtain ⟨hσ, hadj⟩ := hv; subst σ₂
            rcases localAdj_tEnd hm hk hadj h4 with hj | hj | hj | hj <;>
              simp [← hmkG j, hj]
        · by_cases h5 : idx.1 < 2 * m + 2 * k + 1
          · refine ⟨{mkG (idx.1 - k - 1), mkG (idx.1 - k), mkG (idx.1 - k), mkG (idx.1 - k)},
              card_four_le _ _ _ _, fun v hv => ?_⟩
            cases v with
            | dom _ => exact absurd hv.1 h1
            | gad σ₂ j =>
              obtain ⟨hσ, hadj⟩ := hv; subst σ₂
              rcases localAdj_pApex hm hk hadj (by omega) h5 with hj | hj <;>
                simp [← hmkG j, hj]
          · have hbound : idx.1 < 2 * m + 2 * k + 7 := idx.2
            have hcases : idx.1 = 2 * m + 2 * k + 1 ∨ idx.1 = 2 * m + 2 * k + 2 ∨
                idx.1 = 2 * m + 2 * k + 3 ∨ idx.1 = 2 * m + 2 * k + 4 ∨
                idx.1 = 2 * m + 2 * k + 5 ∨ idx.1 = 2 * m + 2 * k + 6 := by omega
            rcases hcases with he | he | he | he | he | he
            · refine ⟨{mkG (2 * m + k), mkG (2 * m + 2 * k + 2),
                mkG (2 * m + 2 * k + 3), mkG (2 * m + 2 * k + 4)},
                card_four_le _ _ _ _, fun v hv => ?_⟩
              cases v with
              | dom _ => exact absurd hv.1 h1
              | gad σ₂ j =>
                obtain ⟨hσ, hadj⟩ := hv; subst σ₂
                rcases localAdj_cap0 hm hk hadj he with hj | hj | hj | hj <;>
                  simp [← hmkG j, hj]
            · refine ⟨{mkG (2 * m + k), mkG (2 * m + 2 * k + 1),
                mkG (2 * m + 2 * k + 3), mkG (2 * m + 2 * k + 6)},
                card_four_le _ _ _ _, fun v hv => ?_⟩
              cases v with
              | dom _ => exact absurd hv.1 h1
              | gad σ₂ j =>
                obtain ⟨hσ, hadj⟩ := hv; subst σ₂
                rcases localAdj_cap1 hm hk hadj he with
                  hj | hj | hj | ⟨_, hj⟩ <;> simp [← hmkG j, hj]
            · refine ⟨{mkG (2 * m + 2 * k + 1), mkG (2 * m + 2 * k + 2),
                mkG (2 * m + 2 * k + 4), mkG (2 * m + 2 * k + 5)},
                card_four_le _ _ _ _, fun v hv => ?_⟩
              cases v with
              | dom _ => exact absurd hv.1 h1
              | gad σ₂ j =>
                obtain ⟨hσ, hadj⟩ := hv; subst σ₂
                rcases localAdj_cap2 hm hk hadj he with hj | hj | hj | hj <;>
                  simp [← hmkG j, hj]
            · refine ⟨{mkG (2 * m + 2 * k + 1), mkG (2 * m + 2 * k + 3),
                mkG (2 * m + 2 * k + 5), mkG (2 * m + 2 * k + 6)},
                card_four_le _ _ _ _, fun v hv => ?_⟩
              cases v with
              | dom _ => exact absurd hv.1 h1
              | gad σ₂ j =>
                obtain ⟨hσ, hadj⟩ := hv; subst σ₂
                rcases localAdj_cap3 hm hk hadj he with hj | hj | hj | hj <;>
                  simp [← hmkG j, hj]
            · refine ⟨{mkG (2 * m + 2 * k + 3), mkG (2 * m + 2 * k + 4),
                mkG (2 * m + 2 * k + 6), mkG (2 * m + 2 * k + 6)},
                card_four_le _ _ _ _, fun v hv => ?_⟩
              cases v with
              | dom _ => exact absurd hv.1 h1
              | gad σ₂ j =>
                obtain ⟨hσ, hadj⟩ := hv; subst σ₂
                rcases localAdj_cap4 hm hk hadj he with hj | hj | hj <;>
                  simp [← hmkG j, hj]
            · refine ⟨{mkG (2 * m + 2 * k + 2), mkG (2 * m + 2 * k + 4),
                mkG (2 * m + 2 * k + 5), mkG (2 * m + 2 * k + 5)},
                card_four_le _ _ _ _, fun v hv => ?_⟩
              cases v with
              | dom _ => exact absurd hv.1 h1
              | gad σ₂ j =>
                obtain ⟨hσ, hadj⟩ := hv; subst σ₂
                rcases localAdj_cap5 hm hk hadj he with
                  ⟨_, hj⟩ | hj | hj <;> simp [← hmkG j, hj]

theorem isCodeDom_codeGraphConfig_iff (O : ℕ → ℕ) (u : ℕ) :
    isCodeDom (codeGraphConfig O) u ↔ u % 2 = 0 := by
  constructor
  · intro ⟨w, hinj, hadj⟩
    by_contra hodd
    have hu : ∃ σ idx, codeVertexEquiv.symm u = .gad σ idx := by
      cases h : codeVertexEquiv.symm u with
      | dom v =>
        have : u = 2 * v := by simpa using congrArg codeVertexEquiv h
        omega
      | gad σ idx => exact ⟨σ, idx, rfl⟩
    obtain ⟨σ, idx, hu_eq⟩ := hu
    obtain ⟨s, hcard, hmem⟩ := exists_fin4_neighbors_gad O σ idx
    have hsub : (Finset.univ.image (fun i : Fin 5 => codeVertexEquiv.symm (w i))) ⊆ s := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      apply hmem
      have ha := (codeGraphConfig_adj_iff O u (w i)).mp (hadj i)
      rwa [hu_eq] at ha
    have hc1 : (Finset.univ.image (fun i : Fin 5 => codeVertexEquiv.symm (w i))).card = 5 := by
      have hinj' : Function.Injective (fun i : Fin 5 => codeVertexEquiv.symm (w i)) :=
        fun _ _ hab => hinj (codeVertexEquiv.symm.injective hab)
      rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hsub; omega
  · intro heven
    let v := u / 2; have hu : u = 2 * v := by omega
    refine ⟨fun i : Fin 5 => codeVertexEquiv (.gad (.inl (i.1, v)) ⟨0, slotSize_pos _⟩),
      ?_, fun i => ?_⟩
    · intro i j hij
      have h1 := codeVertexEquiv.injective hij
      injection h1 with hσ _; injection hσ with hp
      exact Fin.ext (congrArg Prod.fst hp)
    · rw [codeGraphConfig_adj_iff, hu, codeVertexEquiv_symm_even, Equiv.symm_apply_apply]
      simp [codeAdj_dom_gad, slotM_eq, slotTup_inl]

theorem isCodeNonDom_codeGraphConfig_iff (O : ℕ → ℕ) (u : ℕ) :
    isCodeNonDom (codeGraphConfig O) u ↔ u % 2 ≠ 0 := by
  constructor
  · intro h hmod
    let v := u / 2; have hu : u = 2 * v := by omega
    rcases h with ⟨w, hne, hdom, hdist⟩ | ⟨x, y, h1, h2, h3⟩
    · have hwmod := (isCodeDom_codeGraphConfig_iff O w).mp hdom
      let v' := w / 2; have hw : w = 2 * v' := by omega
      have hvv' : v' ≠ v := by omega
      rcases hdist with h1 | ⟨z, h1, h2⟩
      · rw [codeGraphConfig_adj_iff, hu, hw, codeVertexEquiv_symm_even,
          codeVertexEquiv_symm_even] at h1; exact h1
      · rw [codeGraphConfig_adj_iff, hu, codeVertexEquiv_symm_even] at h1
        rw [codeGraphConfig_adj_iff, hw, codeVertexEquiv_symm_even] at h2
        cases hz : codeVertexEquiv.symm z with
        | dom _ => rw [hz] at h1; exact h1
        | gad σ idx =>
          rw [hz] at h1 h2
          exact hvv' (Option.some.inj (h1.2.symm.trans h2.2)).symm
    · rw [codeGraphConfig_adj_iff, hu, codeVertexEquiv_symm_even] at h1 h2
      rw [codeGraphConfig_adj_iff] at h3
      cases hx : codeVertexEquiv.symm x with
      | dom _ => rw [hx] at h1; exact h1
      | gad σ₁ i₁ =>
        cases hy : codeVertexEquiv.symm y with
        | dom _ => rw [hy] at h2; exact h2
        | gad σ₂ i₂ =>
          rw [hx] at h1 h3; rw [hy] at h2 h3
          rcases h3 with ⟨rfl, hadj⟩
          have := localAdj_bridge (slotM_pos σ₁) (slotK_ge_two σ₁) hadj h1.1
          have := h2.1; omega
  · intro hodd
    cases hu : codeVertexEquiv.symm u with
    | dom v =>
      have : u = 2 * v := by simpa using congrArg codeVertexEquiv hu
      omega
    | gad σ idx =>
      set m := slotM σ; set k := slotK σ
      have hm := slotM_pos σ; have hk := slotK_ge_two σ
      have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
      by_cases h1 : idx.1 < m
      · let v := (slotTup σ)[idx.1]'h1
        refine .inl ⟨2 * v, by omega, (isCodeDom_codeGraphConfig_iff O (2 * v)).mpr (by omega),
          .inl ?_⟩
        rw [codeGraphConfig_adj_iff, hu, codeVertexEquiv_symm_even]
        exact ⟨h1, List.getElem?_eq_getElem h1⟩
      · by_cases h2 : idx.1 < 2 * m
        · have hlt : idx.1 - m < (slotTup σ).length := by
            have hm_eq : m = (slotTup σ).length := slotM_eq σ
            omega
          let v := (slotTup σ)[idx.1 - m]'hlt
          let bz := codeVertexEquiv (.gad σ ⟨idx.1 - m, by omega⟩)
          refine .inl ⟨2 * v, by omega, (isCodeDom_codeGraphConfig_iff O (2 * v)).mpr (by omega),
            .inr ⟨bz, ?_, ?_⟩⟩
          · rw [codeGraphConfig_adj_iff, hu, Equiv.symm_apply_apply]
            exact ⟨rfl, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
          · rw [codeGraphConfig_adj_iff, Equiv.symm_apply_apply, codeVertexEquiv_symm_even]
            exact ⟨by dsimp only; omega, List.getElem?_eq_getElem hlt⟩
        · have htri : ∀ a b : ℕ, a < slotSize σ → b < slotSize σ →
              localAdj m k false idx.1 a → localAdj m k false idx.1 b →
              localAdj m k false a b → isCodeNonDom (codeGraphConfig O) u := by
            intro a b ha hb hia hib hab
            refine .inr ⟨codeVertexEquiv (.gad σ ⟨a, ha⟩), codeVertexEquiv (.gad σ ⟨b, hb⟩),
              ?_, ?_, ?_⟩
            · rw [codeGraphConfig_adj_iff, hu, Equiv.symm_apply_apply]
              exact ⟨rfl, localAdj_mono_bool hia⟩
            · rw [codeGraphConfig_adj_iff, hu, Equiv.symm_apply_apply]
              exact ⟨rfl, localAdj_mono_bool hib⟩
            · rw [codeGraphConfig_adj_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              exact ⟨rfl, localAdj_mono_bool hab⟩
          by_cases h3 : idx.1 < 2 * m + k
          · let r := idx.1 - 2 * m
            apply htri (2 * m + r + 1) (2 * m + k + 1 + r) (by omega) (by omega)
            · exact .inl (.inr (.inr (.inr (.inl ⟨r, by omega, by omega, rfl⟩))))
            · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨r, by omega, .inl (by omega), rfl⟩)))))
            · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨r, by omega, .inr rfl, rfl⟩)))))
          · by_cases h4 : idx.1 = 2 * m + k
            · apply htri (2 * m + 2 * k + 1) (2 * m + 2 * k + 2) (by omega) (by omega)
              · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨h4, .inl rfl⟩))))))
              · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨h4, .inr rfl⟩))))))
              · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))))))
            · by_cases h5 : idx.1 < 2 * m + 2 * k + 1
              · let r := idx.1 - (2 * m + k + 1)
                apply htri (2 * m + r) (2 * m + r + 1) (by omega) (by omega)
                · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨r, by omega, .inl rfl, by omega⟩)))))
                · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨r, by omega, .inr rfl, by omega⟩)))))
                · exact .inl (.inr (.inr (.inr (.inl ⟨r, by omega, rfl, rfl⟩))))
              · have hcases : idx.1 = 2 * m + 2 * k + 1 ∨ idx.1 = 2 * m + 2 * k + 2 ∨
                    idx.1 = 2 * m + 2 * k + 3 ∨ idx.1 = 2 * m + 2 * k + 4 ∨
                    idx.1 = 2 * m + 2 * k + 5 ∨ idx.1 = 2 * m + 2 * k + 6 := by omega
                rcases hcases with he | he | he | he | he | he
                · apply htri (2 * m + 2 * k + 2) (2 * m + 2 * k + 3) (by omega) (by omega)
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨he, .inl rfl⟩)))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨he, .inr (.inl rfl)⟩)))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))
                · apply htri (2 * m + 2 * k + 1) (2 * m + 2 * k + 3) (by omega) (by omega)
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl he⟩)))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨he, rfl⟩))))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨rfl, .inr (.inl rfl)⟩)))))))
                · apply htri (2 * m + 2 * k + 1) (2 * m + 2 * k + 2) (by omega) (by omega)
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨rfl, .inr (.inl he)⟩)))))))
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, he⟩))))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))))))
                · apply htri (2 * m + 2 * k + 5) (2 * m + 2 * k + 6) (by omega) (by omega)
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨he, .inl rfl⟩))))))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨he, .inr rfl⟩))))))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inr (.inl ⟨rfl, rfl⟩)))))))))))
                · apply htri (2 * m + 2 * k + 4) (2 * m + 2 * k + 6) (by omega) (by omega)
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨rfl, .inl he⟩))))))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inr (.inl ⟨he, rfl⟩)))))))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨rfl, .inr rfl⟩))))))))))
                · apply htri (2 * m + 2 * k + 4) (2 * m + 2 * k + 5) (by omega) (by omega)
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨rfl, .inr he⟩))))))))))
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inr (.inl ⟨rfl, he⟩)))))))))))
                  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                      (.inl ⟨rfl, .inl rfl⟩))))))))))

theorem infinite_isCodeDom_codeGraphConfig (O : ℕ → ℕ) :
    {u | isCodeDom (codeGraphConfig O) u}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun v : ℕ => 2 * v)
    (fun _ _ h => by dsimp only at h; omega)
    fun v => (isCodeDom_codeGraphConfig_iff O (2 * v)).mpr (by omega)

theorem nth_isCodeDom_codeGraphConfig (O : ℕ → ℕ) (v : ℕ) :
    Nat.nth (isCodeDom (codeGraphConfig O)) v = 2 * v := by
  have hEq : isCodeDom (codeGraphConfig O) = fun u => u % 2 = 0 :=
    funext fun u => propext (isCodeDom_codeGraphConfig_iff O u)
  rw [hEq]
  have hcount : Nat.count (fun u => u % 2 = 0) (2 * v) = v := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [show 2 * (v + 1) = (2 * v + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
      simp [ih]
  conv_lhs => rw [← hcount]
  exact Nat.nth_count (p := fun u => u % 2 = 0) (show (2 * v) % 2 = 0 by omega)

/-! ### 5. Unique existential gadget witness (`IsGadgetWitness`) -/

/-- A purely existential (Σ₁) witness `ws : List ℕ` for a gadget attached to domain tuple `xs`
with chain length `k`. Only the fixed (bit-independent) edges are checked. -/
@[expose] def IsGadgetWitness (d : RelationalConfiguration Language.graph ℕ)
    (xs : List ℕ) (k : ℕ) (ws : List ℕ) : Prop :=
  let m := xs.length
  ∃ hlen : ws.length = 2 * m + 2 * k + 7,
  ws.Nodup ∧
  (∀ i (hi : i < m), d.eval (adjAtom (xs[i]'hi) (ws[i]'(by omega))) = true) ∧
  (∀ i j (hi : i < 2 * m + 2 * k + 7) (hj : j < 2 * m + 2 * k + 7),
    localAdj m k false i j → d.eval (adjAtom (ws[i]'(by omega)) (ws[j]'(by omega))) = true)

theorem isGadgetWitness_of_perm_smul {c d : RelationalConfiguration Language.graph ℕ}
    {f : Equiv.Perm ℕ} (hf : f • c = d) (xs : List ℕ) (k : ℕ) (ws : List ℕ) :
    IsGadgetWitness c xs k ws ↔ IsGadgetWitness d (xs.map f) k (ws.map f) := by
  have hrel : ∀ x y, c.eval (adjAtom x y) = true ↔ d.eval (adjAtom (f x) (f y)) = true := by
    intro x y; rw [← hf, eval_perm_smul_adjAtom]; simp
  constructor
  · rintro ⟨hlen, hnd, h1, h2⟩
    refine ⟨by simpa using hlen, (List.nodup_map_iff f.injective).mpr hnd, ?_, ?_⟩
    · intro i hi
      have hi' : i < xs.length := by simpa using hi
      simpa [List.getElem_map, hrel] using h1 i hi'
    · intro i j hi hj hadj
      have hi' : i < 2 * xs.length + 2 * k + 7 := by simpa using hi
      have hj' : j < 2 * xs.length + 2 * k + 7 := by simpa using hj
      simpa [List.getElem_map, hrel] using h2 i j hi' hj' (by simpa using hadj)
  · rintro ⟨hlen, hnd, h1, h2⟩
    refine ⟨by simpa using hlen, (List.nodup_map_iff f.injective).mp hnd, ?_, ?_⟩
    · intro i hi
      have hi' : i < (xs.map f).length := by simpa using hi
      have := h1 i hi'
      simpa [List.getElem_map, hrel] using this
    · intro i j hi hj hadj
      have hi' : i < 2 * (xs.map f).length + 2 * k + 7 := by simpa using hi
      have hj' : j < 2 * (xs.map f).length + 2 * k + 7 := by simpa using hj
      have := h2 i j hi' hj' (by simpa using hadj)
      simpa [List.getElem_map, hrel] using this

/-- Canonical gadget witness list for slot `σ` inside `codeGraphConfig O`. -/
@[expose] def canonGadgetList (σ : CodeSlot) : List ℕ :=
  List.ofFn fun idx : Fin (slotSize σ) => codeVertexEquiv (.gad σ idx)

theorem canonGadgetList_eq (σ : CodeSlot) :
    canonGadgetList σ = List.ofFn fun idx : Fin (slotSize σ) => codeVertexEquiv (.gad σ idx) :=
  rfl

theorem isGadgetWitness_canon (O : ℕ → ℕ) (σ : CodeSlot) :
    IsGadgetWitness (codeGraphConfig O) ((slotTup σ).map (fun v => 2 * v)) (slotK σ)
      (canonGadgetList σ) := by
  refine ⟨by simp [canonGadgetList, slotSize_eq, slotM_eq], ?_, ?_, ?_⟩
  · refine List.nodup_ofFn.mpr fun i j hij => ?_
    have h1 := codeVertexEquiv.injective hij
    cases h1; rfl
  · intro i hi
    have hi' : i < slotM σ := by simpa [slotM_eq] using hi
    simp only [canonGadgetList, List.getElem_map, List.getElem_ofFn, codeGraphConfig_adj_iff,
      codeVertexEquiv_symm_even, Equiv.symm_apply_apply]
    exact ⟨hi', List.getElem?_eq_getElem hi'⟩
  · intro i j hi hj hadj
    simp only [canonGadgetList, List.getElem_ofFn, codeGraphConfig_adj_iff, Equiv.symm_apply_apply]
    exact ⟨rfl, localAdj_mono_bool (by simpa [slotM_eq] using hadj)⟩

/-- Helper: every vertex lying in a triangle of `codeSimpleGraph O` is `.gad σ₁ j` with
`j ≥ 2 * slotM σ₁`. -/
private theorem triangle_vtx_ge {O : ℕ → ℕ} {a b c : CodeVertex}
    (hab : codeAdj O a b) (hac : codeAdj O a c) (hbc : codeAdj O b c) :
    ∃ σ₁ j, a = .gad σ₁ j ∧ 2 * slotM σ₁ ≤ j.1 := by
  cases a with
  | dom _ =>
    cases b with
    | dom _ => exact hab.elim
    | gad σ₁ j₁ =>
      cases c with
      | dom _ => exact hac.elim
      | gad σ₂ j₂ =>
        rcases hbc with ⟨rfl, hl⟩
        have := localAdj_bridge (slotM_pos σ₁) (slotK_ge_two σ₁) hl hab.1
        have := hac.1; omega
  | gad σ₁ j₁ =>
    refine ⟨σ₁, j₁, rfl, ?_⟩
    by_contra hlt; push Not at hlt
    cases b with
    | dom _ =>
      cases c with
      | dom _ => exact hbc.elim
      | gad σ₂ j₂ =>
        rcases hac with ⟨rfl, hl⟩
        have := localAdj_bridge (slotM_pos σ₁) (slotK_ge_two σ₁) hl hab.1
        have := hbc.1; omega
    | gad σ₂ j₂ =>
      cases c with
      | dom _ =>
        rcases hab with ⟨rfl, hl⟩
        have := localAdj_bridge (slotM_pos σ₁) (slotK_ge_two σ₁) hl hac.1
        have := hbc.1; omega
      | gad σ₃ j₃ =>
        rcases hab with ⟨rfl, h1⟩; rcases hac with ⟨rfl, h2⟩; rcases hbc with ⟨_, h3⟩
        have hm1 := slotM_pos σ₁; have hk1 := slotK_ge_two σ₁
        by_cases hj1 : j₁.1 < slotM σ₁
        · have hj2 := localAdj_bridge hm1 hk1 h1 hj1
          have hj3 := localAdj_bridge hm1 hk1 h2 hj1
          exact localAdj_irrefl hm1 _ (by rwa [hj2, ← hj3] at h3)
        · have h2z := localAdj_spine hm1 hk1 h1 (by omega) hlt
          have h3z := localAdj_spine hm1 hk1 h2 (by omega) hlt
          rcases h2z with hj2 | ⟨_, hj2⟩ | ⟨_, hj2⟩ | ⟨hjm, hj2⟩
          · have := localAdj_bridge hm1 hk1 h3 (by omega)
            rcases h3z with hj3 | ⟨_, hj3⟩ | ⟨_, hj3⟩ | ⟨_, hj3⟩ <;> omega
          · rcases h3z with hj3 | ⟨_, hj3⟩ | ⟨_, hj3⟩ | ⟨_, hj3⟩
            · have := localAdj_bridge hm1 hk1 (localAdj_symm h3) (by omega); omega
            · exact localAdj_irrefl hm1 _ (by rwa [hj2, ← hj3] at h3)
            · rcases localAdj_spine hm1 hk1 h3 (by omega) (by omega) with
                _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · omega
          · rcases h3z with hj3 | ⟨_, hj3⟩ | ⟨_, hj3⟩ | ⟨_, hj3⟩
            · have := localAdj_bridge hm1 hk1 (localAdj_symm h3) (by omega); omega
            · rcases localAdj_spine hm1 hk1 h3 (by omega) (by omega) with
                _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · exact localAdj_irrefl hm1 _ (by rwa [hj2, ← hj3] at h3)
            · rcases localAdj_spine hm1 hk1 h3 (by omega) (by omega) with
                _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · rcases h3z with hj3 | ⟨_, hj3⟩ | ⟨_, hj3⟩ | ⟨_, hj3⟩
            · have := localAdj_bridge hm1 hk1 (localAdj_symm h3) (by omega); omega
            · omega
            · rcases localAdj_spine hm1 hk1 (localAdj_symm h3) (by omega) (by omega) with
                _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · exact localAdj_irrefl hm1 _ (by rwa [hj2, ← hj3] at h3)

/-- Step 1–3 of gadget uniqueness: pin `vtx 0`, `vtx m`, `vtx (2m)`, and the triangle chain
`t_0..t_r`, `p_0..p_{r-1}` for all `r ≤ min k k'`. -/
private theorem witness_init_and_chain (O : ℕ → ℕ) (σ : CodeSlot) (vtx : ℕ → CodeVertex)
    (hvtx_inj : ∀ a b, a < slotSize σ → b < slotSize σ → vtx a = vtx b → a = b)
    (hvtx_dom : ∀ i (hi : i < slotM σ), codeAdj O (.dom ((slotTup σ)[i]'hi)) (vtx i))
    (hvtx_adj : ∀ a b, a < slotSize σ → b < slotSize σ →
      localAdj (slotM σ) (slotK σ) false a b → codeAdj O (vtx a) (vtx b)) :
    ∃ (σ' : CodeSlot),
      (∃ h0 : 0 < slotSize σ', vtx 0 = .gad σ' ⟨0, h0⟩) ∧
      (∃ hm0 : slotM σ' < slotSize σ', vtx (slotM σ) = .gad σ' ⟨slotM σ', hm0⟩) ∧
      (∀ r (_hrk : r ≤ slotK σ) (_hrk' : r ≤ slotK σ'),
        (∀ s ≤ r, ∃ ht : 2 * slotM σ' + s < slotSize σ',
          vtx (2 * slotM σ + s) = .gad σ' ⟨2 * slotM σ' + s, ht⟩) ∧
        (∀ s < r, ∃ hp : 2 * slotM σ' + slotK σ' + 1 + s < slotSize σ',
          vtx (2 * slotM σ + slotK σ + 1 + s) =
            .gad σ' ⟨2 * slotM σ' + slotK σ' + 1 + s, hp⟩)) := by
  set m := slotM σ; set k := slotK σ
  have hm : 0 < m := slotM_pos σ; have hk : 2 ≤ k := slotK_ge_two σ
  have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
  have h0_dom := hvtx_dom 0 hm
  obtain ⟨σ', i₀, hv0⟩ : ∃ σ' i₀, vtx 0 = .gad σ' i₀ := by
    cases h : vtx 0 with
    | dom _ => rw [h] at h0_dom; exact h0_dom.elim
    | gad σ' i₀ => exact ⟨σ', i₀, rfl⟩
  rw [hv0] at h0_dom
  set m' := slotM σ'; set k' := slotK σ'
  have hm' : 0 < m' := slotM_pos σ'; have hk' : 2 ≤ k' := slotK_ge_two σ'
  have hsz' : slotSize σ' = 2 * m' + 2 * k' + 7 := rfl
  have hi₀_lt : i₀.1 < m' := h0_dom.1
  have h0m : codeAdj O (.gad σ' i₀) (vtx m) := by
    rw [← hv0]; exact hvtx_adj 0 m (by omega) (by omega) (.inl (.inl ⟨hm, by omega⟩))
  have hm_2m : codeAdj O (vtx m) (vtx (2 * m)) :=
    hvtx_adj m (2 * m) (by omega) (by omega) (.inl (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  have h2m_tri1 := hvtx_adj (2 * m) (2 * m + 1) (by omega) (by omega)
    (.inl (.inr (.inr (.inr (.inl ⟨0, by omega, by omega, by omega⟩)))))
  have h2m_tri2 := hvtx_adj (2 * m) (2 * m + k + 1) (by omega) (by omega)
    (.inl (.inr (.inr (.inr (.inr (.inl ⟨0, by omega, .inl (by omega), by omega⟩))))))
  have h2m_tri3 := hvtx_adj (2 * m + 1) (2 * m + k + 1) (by omega) (by omega)
    (.inl (.inr (.inr (.inr (.inr (.inl ⟨0, by omega, .inr (by omega), by omega⟩))))))
  obtain ⟨σ'', j2m, hv2m, hj2m_ge⟩ := triangle_vtx_ge h2m_tri1 h2m_tri2 h2m_tri3
  have hvm_gad : ∃ jm : Fin (slotSize σ'), vtx m = .gad σ' jm ∧ jm.1 = m' + i₀.1 := by
    cases h : vtx m with
    | dom _ => rw [h, hv2m] at hm_2m; have := hm_2m.1; omega
    | gad σ₁ jm =>
      rw [h] at h0m; rcases h0m with ⟨rfl, hadj⟩
      exact ⟨jm, rfl, localAdj_bridge hm' hk' hadj hi₀_lt⟩
  obtain ⟨jm, hvm, hjm⟩ := hvm_gad
  rw [hvm, hv2m] at hm_2m
  rcases hm_2m with ⟨rfl, hloc_m2m⟩
  have hi₀_zero : i₀.1 = 0 ∧ j2m.1 = 2 * m' := by
    rcases localAdj_spine hm' hk' hloc_m2m (by omega) (by omega) with
      h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h1, h2⟩ <;> omega
  have hgad_same : ∀ (j : Fin (slotSize σ')) (y : CodeVertex), 2 * m' ≤ j.1 →
      codeAdj O (.gad σ' j) y →
      ∃ j' : Fin (slotSize σ'), y = .gad σ' j' ∧
        localAdj m' k' (decide (O (slotQuery σ') ≠ 0)) j.1 j'.1 := by
    intro j y hj hy
    cases y with
    | dom _ => exact absurd hy (by have := hy.1; omega)
    | gad _ j' => rcases hy with ⟨rfl, hadj⟩; exact ⟨j', rfl, hadj⟩
  refine ⟨σ',
    ⟨by omega, by rw [hv0]; congr 1; exact Fin.ext hi₀_zero.1⟩,
    ⟨by omega, by rw [hvm]; congr 1; exact Fin.ext (show jm.1 = m' by omega)⟩, ?_⟩
  intro r hrk hrk'
  induction r with
  | zero =>
    refine ⟨fun s hs => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain rfl : s = 0 := by omega
    exact ⟨by omega, by simp only [Nat.add_zero]; rw [hv2m]; congr 1; exact Fin.ext hi₀_zero.2⟩
  | succ r ih =>
    obtain ⟨iht, ihp⟩ := ih (by omega) (by omega)
    have hrt : r < k := by omega
    have hrt' : r < k' := by omega
    obtain ⟨ht_r, hvr⟩ := iht r le_rfl
    have hadj1 : codeAdj O (.gad σ' ⟨2 * m' + r, ht_r⟩) (vtx (2 * m + r + 1)) := by
      rw [← hvr]; exact hvtx_adj (2 * m + r) (2 * m + r + 1) (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inl ⟨r, hrt, rfl, rfl⟩)))))
    have hadj2 : codeAdj O (.gad σ' ⟨2 * m' + r, ht_r⟩) (vtx (2 * m + k + 1 + r)) := by
      rw [← hvr]; exact hvtx_adj (2 * m + r) (2 * m + k + 1 + r) (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inl ⟨r, hrt, .inl rfl, rfl⟩))))))
    obtain ⟨j1, hj1_eq, hj1_loc⟩ := hgad_same _ _ (by simp only; omega) hadj1
    obtain ⟨j2, hj2_eq, hj2_loc⟩ := hgad_same _ _ (by simp only; omega) hadj2
    have hnot_prev : ∀ a, a < slotSize σ → ∀ (j : Fin (slotSize σ')),
        vtx a = .gad σ' j → a ≠ m →
        (0 < r → a ≠ 2 * m + (r - 1) ∧ a ≠ 2 * m + k + 1 + (r - 1)) →
        localAdj m' k' (decide (O (slotQuery σ') ≠ 0)) (2 * m' + r) j.1 →
        j.1 = 2 * m' + r + 1 ∨ j.1 = 2 * m' + k' + 1 + r := by
      intro a ha j hva hne_m hne_prev hj
      rcases localAdj_tBase hm' hk' hj (by omega) (by omega) with
        ⟨hr0, hjv⟩ | ⟨hrp, hjv⟩ | hjv | ⟨hrp, hjv⟩ | hjv
      · exfalso; apply hne_m; apply hvtx_inj a m ha (by omega)
        rw [hva, hvm]; congr 1; apply Fin.ext; omega
      · exfalso; apply (hne_prev (by omega)).1
        obtain ⟨_, hvp⟩ := iht (r - 1) (by omega)
        apply hvtx_inj a (2 * m + (r - 1)) ha (by omega)
        rw [hva, hvp]; congr 1; apply Fin.ext; simp only; omega
      · exact .inl hjv
      · exfalso; apply (hne_prev (by omega)).2
        obtain ⟨_, hvpp⟩ := ihp (r - 1) (by omega)
        apply hvtx_inj a (2 * m + k + 1 + (r - 1)) ha (by omega)
        rw [hva, hvpp]; congr 1; apply Fin.ext; simp only; omega
      · exact .inr (by omega)
    have hj1_or := hnot_prev (2 * m + r + 1) (by omega) j1 hj1_eq (by omega)
      (fun _ => ⟨by omega, by omega⟩) (by simpa only [Fin.val_mk] using hj1_loc)
    have hj2_or := hnot_prev (2 * m + k + 1 + r) (by omega) j2 hj2_eq (by omega)
      (fun _ => ⟨by omega, by omega⟩) (by simpa only [Fin.val_mk] using hj2_loc)
    have hj12_ne : j1.1 ≠ j2.1 := fun heq => by
      have := hvtx_inj (2 * m + r + 1) (2 * m + k + 1 + r) (by omega) (by omega)
        (by rw [hj1_eq, hj2_eq]; congr 1; exact Fin.ext heq)
      omega
    have hj1_val : j1.1 = 2 * m' + r + 1 := by
      rcases hj1_or with h | h
      · exact h
      · exfalso
        have hex3 : ∃ c, c < slotSize σ ∧ c ≠ 2 * m + r ∧ c ≠ 2 * m + k + 1 + r ∧
            codeAdj O (vtx (2 * m + r + 1)) (vtx c) := by
          by_cases hlast : r + 1 < k
          · exact ⟨2 * m + r + 2, by omega, by omega, by omega,
              hvtx_adj (2 * m + r + 1) (2 * m + r + 2) (by omega) (by omega)
                (.inl (.inr (.inr (.inr (.inl ⟨r + 1, hlast, by omega, by omega⟩)))))⟩
          · exact ⟨2 * m + 2 * k + 1, by omega, by omega, by omega,
              hvtx_adj (2 * m + r + 1) (2 * m + 2 * k + 1) (by omega) (by omega)
                (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, .inl rfl⟩)))))))⟩
        obtain ⟨c, hc, hc1, hc2, hadjc⟩ := hex3
        rw [hj1_eq] at hadjc
        obtain ⟨jc, hjc_eq, hjc_loc⟩ := hgad_same _ _ (by omega) hadjc
        rcases localAdj_pApex hm' hk' hjc_loc (by omega) (by omega) with hcv | hcv
        · apply hc1; apply hvtx_inj c (2 * m + r) hc (by omega)
          rw [hjc_eq, hvr]; congr 1; apply Fin.ext; simp only; omega
        · apply hc2; apply hvtx_inj c (2 * m + k + 1 + r) hc (by omega)
          rw [hjc_eq, hj2_eq]; congr 1; apply Fin.ext; omega
    have hj2_val : j2.1 = 2 * m' + k' + 1 + r := by omega
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · by_cases hsl : s ≤ r
      · exact iht s hsl
      · obtain rfl : s = r + 1 := by omega
        exact ⟨by omega, by
          rw [show 2 * m + (r + 1) = 2 * m + r + 1 by omega, hj1_eq]
          congr 1; exact Fin.ext (show j1.1 = 2 * m' + (r + 1) by omega)⟩
    · by_cases hsl : s < r
      · exact ihp s hsl
      · obtain rfl : s = r := by omega
        exact ⟨by omega, by rw [hj2_eq]; congr 1; exact Fin.ext hj2_val⟩

/-- Step 4 of gadget uniqueness: chain lengths must coincide (`slotK σ = slotK σ'`). -/
private theorem witness_k_eq {O : ℕ → ℕ} {σ σ' : CodeSlot} {vtx : ℕ → CodeVertex}
    (hvtx_inj : ∀ a b, a < slotSize σ → b < slotSize σ → vtx a = vtx b → a = b)
    (hvtx_adj : ∀ a b, a < slotSize σ → b < slotSize σ →
      localAdj (slotM σ) (slotK σ) false a b → codeAdj O (vtx a) (vtx b))
    (hchain : ∀ r (_hrk : r ≤ slotK σ) (_hrk' : r ≤ slotK σ'),
      (∀ s ≤ r, ∃ ht : 2 * slotM σ' + s < slotSize σ',
        vtx (2 * slotM σ + s) = .gad σ' ⟨2 * slotM σ' + s, ht⟩) ∧
      (∀ s < r, ∃ hp : 2 * slotM σ' + slotK σ' + 1 + s < slotSize σ',
        vtx (2 * slotM σ + slotK σ + 1 + s) = .gad σ' ⟨2 * slotM σ' + slotK σ' + 1 + s, hp⟩)) :
    slotK σ = slotK σ' := by
  classical
  set m := slotM σ; set k := slotK σ; set m' := slotM σ'; set k' := slotK σ'
  have hm : 0 < m := slotM_pos σ; have hk : 2 ≤ k := slotK_ge_two σ
  have hm' : 0 < m' := slotM_pos σ'; have hk' : 2 ≤ k' := slotK_ge_two σ'
  have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
  have hsz' : slotSize σ' = 2 * m' + 2 * k' + 7 := rfl
  have hgad_same : ∀ (j : Fin (slotSize σ')) (y : CodeVertex), 2 * m' ≤ j.1 →
      codeAdj O (.gad σ' j) y →
      ∃ j' : Fin (slotSize σ'), y = .gad σ' j' ∧
        localAdj m' k' (decide (O (slotQuery σ') ≠ 0)) j.1 j'.1 := by
    intro j y hj hy
    cases y with
    | dom _ => exact absurd hy (by have := hy.1; omega)
    | gad _ j' => rcases hy with ⟨rfl, hadj⟩; exact ⟨j', rfl, hadj⟩
  by_contra hkne
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · obtain ⟨iht, ihp⟩ := hchain k le_rfl (by omega)
    obtain ⟨htk, hvtk⟩ := iht k le_rfl
    obtain ⟨je0, hje0_eq, hje0_loc⟩ := hgad_same _ _ (by simp only; omega) (hvtk ▸
      hvtx_adj (2 * m + k) (2 * m + 2 * k + 1) (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))))))))
    obtain ⟨je1, hje1_eq, hje1_loc⟩ := hgad_same _ _ (by simp only; omega) (hvtk ▸
      hvtx_adj (2 * m + k) (2 * m + 2 * k + 2) (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩))))))))
    have hne_prev : ∀ a, a < slotSize σ → ∀ (j : Fin (slotSize σ')),
        vtx a = .gad σ' j → 2 * m + 2 * k + 1 ≤ a →
        localAdj m' k' (decide (O (slotQuery σ') ≠ 0)) (2 * m' + k) j.1 →
        j.1 = 2 * m' + k + 1 ∨ j.1 = 2 * m' + k' + 1 + k := by
      intro a ha j hva hage hj
      rcases localAdj_tBase hm' hk' hj (by omega) (by omega) with
        ⟨_, _⟩ | ⟨_, hjv⟩ | hjv | ⟨_, hjv⟩ | hjv
      · omega
      · obtain ⟨_, hvp⟩ := iht (k - 1) (by omega)
        have := hvtx_inj a (2 * m + (k - 1)) ha (by omega)
          (by rw [hva, hvp]; congr 1; apply Fin.ext; simp only; omega); omega
      · exact .inl hjv
      · obtain ⟨_, hvpp⟩ := ihp (k - 1) (by omega)
        have := hvtx_inj a (2 * m + k + 1 + (k - 1)) ha (by omega)
          (by rw [hva, hvpp]; congr 1; apply Fin.ext; simp only; omega); omega
      · exact .inr (by omega)
    have h0or := hne_prev (2 * m + 2 * k + 1) (by omega) je0 hje0_eq (by omega)
      (by simpa only [Fin.val_mk] using hje0_loc)
    have h1or := hne_prev (2 * m + 2 * k + 2) (by omega) je1 hje1_eq (by omega)
      (by simpa only [Fin.val_mk] using hje1_loc)
    have h01ne : je0.1 ≠ je1.1 := fun heq => by
      have := hvtx_inj (2 * m + 2 * k + 1) (2 * m + 2 * k + 2) (by omega) (by omega)
        (by rw [hje0_eq, hje1_eq]; congr 1; exact Fin.ext heq); omega
    have hpk_adj : ∃ jp : Fin (slotSize σ'),
        jp.1 = 2 * m' + k' + 1 + k ∧ codeAdj O (.gad σ' jp) (vtx (2 * m + 2 * k + 3)) := by
      rcases h0or with h0 | h0
      · exact ⟨je1, by omega, hje1_eq ▸ hvtx_adj (2 * m + 2 * k + 2) (2 * m + 2 * k + 3)
          (by omega) (by omega)
          (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))))⟩
      · exact ⟨je0, h0, hje0_eq ▸ hvtx_adj (2 * m + 2 * k + 1) (2 * m + 2 * k + 3)
          (by omega) (by omega)
          (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inl rfl)⟩))))))))⟩
    obtain ⟨jp, hjp_val, hadj_e2⟩ := hpk_adj
    obtain ⟨je2, hje2_eq, hje2_loc⟩ := hgad_same _ _ (by omega) hadj_e2
    rcases localAdj_pApex hm' hk' hje2_loc (by omega) (by omega) with h2v | h2v
    · have := hvtx_inj (2 * m + 2 * k + 3) (2 * m + k) (by omega) (by omega)
        (by rw [hje2_eq, hvtk]; congr 1; apply Fin.ext; simp only; omega); omega
    · rcases h0or with h0 | h0
      · have := hvtx_inj (2 * m + 2 * k + 3) (2 * m + 2 * k + 1) (by omega) (by omega)
          (by rw [hje2_eq, hje0_eq]; congr 1; apply Fin.ext; omega); omega
      · have := hvtx_inj (2 * m + 2 * k + 3) (2 * m + 2 * k + 2) (by omega) (by omega)
          (by rw [hje2_eq, hje1_eq]; congr 1; apply Fin.ext; omega); omega
  · obtain ⟨iht, ihp⟩ := hchain k' (by omega) le_rfl
    obtain ⟨htk', hvtk'⟩ := iht k' le_rfl
    have hcap_step : ∀ a b, a < slotSize σ → b < slotSize σ →
        (∃ ja : Fin (slotSize σ'), vtx a = .gad σ' ja ∧ 2 * m' + 2 * k' + 1 ≤ ja.1) →
        b ≠ 2 * m + k' → codeAdj O (vtx a) (vtx b) →
        ∃ jb : Fin (slotSize σ'), vtx b = .gad σ' jb ∧ 2 * m' + 2 * k' + 1 ≤ jb.1 := by
      intro a b ha hb ⟨ja, hja_eq, hja_ge⟩ hbne hadj
      rw [hja_eq] at hadj
      obtain ⟨jb, hjb_eq, hjb_loc⟩ := hgad_same _ _ (by omega) hadj
      refine ⟨jb, hjb_eq, ?_⟩
      by_contra hlt_cap
      have hja_bound : ja.1 < 2 * m' + 2 * k' + 7 := ja.2
      have hcases : ja.1 = 2 * m' + 2 * k' + 1 ∨ ja.1 = 2 * m' + 2 * k' + 2 ∨
          ja.1 = 2 * m' + 2 * k' + 3 ∨ ja.1 = 2 * m' + 2 * k' + 4 ∨
          ja.1 = 2 * m' + 2 * k' + 5 ∨ ja.1 = 2 * m' + 2 * k' + 6 := by omega
      have hjb_tk' : jb.1 = 2 * m' + k' := by
        rcases hcases with he | he | he | he | he | he
        · rcases localAdj_cap0 hm' hk' hjb_loc he with h | h | h | h <;> omega
        · rcases localAdj_cap1 hm' hk' hjb_loc he with h | h | h | ⟨_, h⟩ <;> omega
        · rcases localAdj_cap2 hm' hk' hjb_loc he with h | h | h | h <;> omega
        · rcases localAdj_cap3 hm' hk' hjb_loc he with h | h | h | h <;> omega
        · rcases localAdj_cap4 hm' hk' hjb_loc he with h | h | h <;> omega
        · rcases localAdj_cap5 hm' hk' hjb_loc he with ⟨_, h⟩ | h | h <;> omega
      exact hbne (hvtx_inj b (2 * m + k') hb (by omega)
        (by rw [hjb_eq, hvtk']; congr 1; exact Fin.ext hjb_tk'))
    have hfirst : ∃ j : Fin (slotSize σ'),
        vtx (2 * m + k' + 1) = .gad σ' j ∧ 2 * m' + 2 * k' + 1 ≤ j.1 := by
      have hadj := hvtk' ▸ hvtx_adj (2 * m + k') (2 * m + k' + 1) (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inl ⟨k', hgt, rfl, rfl⟩)))))
      obtain ⟨j, hj_eq, hj_loc⟩ := hgad_same _ _ (by simp only; omega) hadj
      rcases localAdj_tEnd hm' hk' (by simpa only [Fin.val_mk] using hj_loc) rfl with h | h | h | h
      · obtain ⟨_, hvp⟩ := iht (k' - 1) (by omega)
        have := hvtx_inj (2 * m + k' + 1) (2 * m + (k' - 1)) (by omega) (by omega)
          (by rw [hj_eq, hvp]; congr 1; apply Fin.ext; simp only; omega); omega
      · obtain ⟨_, hvpp⟩ := ihp (k' - 1) (by omega)
        have := hvtx_inj (2 * m + k' + 1) (2 * m + k + 1 + (k' - 1)) (by omega) (by omega)
          (by rw [hj_eq, hvpp]; congr 1; apply Fin.ext; simp only; omega); omega
      · exact ⟨j, hj_eq, by omega⟩
      · exact ⟨j, hj_eq, by omega⟩
    have hwalk : ∀ d, k' + 1 + d ≤ k →
        ∃ j : Fin (slotSize σ'),
          vtx (2 * m + k' + 1 + d) = .gad σ' j ∧ 2 * m' + 2 * k' + 1 ≤ j.1 := by
      intro d hd
      induction d with
      | zero => simpa using hfirst
      | succ d ihd =>
        exact hcap_step (2 * m + k' + 1 + d) (2 * m + k' + 1 + (d + 1)) (by omega) (by omega)
          (ihd (by omega)) (by omega)
          (hvtx_adj (2 * m + k' + 1 + d) (2 * m + k' + 1 + (d + 1)) (by omega) (by omega)
            (.inl (.inr (.inr (.inr (.inl ⟨k' + 1 + d, by omega, by omega, by omega⟩))))))
    have htk_cap : ∃ j : Fin (slotSize σ'),
        vtx (2 * m + k) = .gad σ' j ∧ 2 * m' + 2 * k' + 1 ≤ j.1 := by
      have := hwalk (k - (k' + 1)) (by omega)
      have heq : 2 * m + k' + 1 + (k - (k' + 1)) = 2 * m + k := by omega
      rwa [heq] at this
    have he0_cap := hcap_step (2 * m + k) (2 * m + 2 * k + 1) (by omega) (by omega)
      htk_cap (by omega) (hvtx_adj _ _ (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))))))))
    have he1_cap := hcap_step (2 * m + k) (2 * m + 2 * k + 2) (by omega) (by omega)
      htk_cap (by omega) (hvtx_adj _ _ (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩))))))))
    have he2_cap := hcap_step (2 * m + 2 * k + 1) (2 * m + 2 * k + 3) (by omega) (by omega)
      he0_cap (by omega) (hvtx_adj _ _ (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inl rfl)⟩)))))))))
    have he3_cap := hcap_step (2 * m + 2 * k + 1) (2 * m + 2 * k + 4) (by omega) (by omega)
      he0_cap (by omega) (hvtx_adj _ _ (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inr rfl)⟩)))))))))
    have he4_cap := hcap_step (2 * m + 2 * k + 3) (2 * m + 2 * k + 5) (by omega) (by omega)
      he2_cap (by omega) (hvtx_adj _ _ (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩)))))))))))
    have he5_cap := hcap_step (2 * m + 2 * k + 4) (2 * m + 2 * k + 6) (by omega) (by omega)
      he3_cap (by omega) (hvtx_adj _ _ (by omega) (by omega)
        (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨rfl, .inr rfl⟩))))))))))))
    let idxs : Fin 7 → ℕ
      | ⟨0, _⟩ => 2 * m + k
      | ⟨1, _⟩ => 2 * m + 2 * k + 1
      | ⟨2, _⟩ => 2 * m + 2 * k + 2
      | ⟨3, _⟩ => 2 * m + 2 * k + 3
      | ⟨4, _⟩ => 2 * m + 2 * k + 4
      | ⟨5, _⟩ => 2 * m + 2 * k + 5
      | ⟨6, _⟩ => 2 * m + 2 * k + 6
    have hidxs_lt : ∀ q : Fin 7, idxs q < slotSize σ := by
      rintro ⟨q, hq⟩
      match q with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => dsimp only [idxs]; omega
    have hidxs_inj : Function.Injective idxs :=
      (Fin.strictMono_iff_lt_succ.mpr fun i => by
        fin_cases i <;> dsimp only [idxs, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;>
          omega).injective
    let capSet : Finset CodeVertex :=
      (Finset.univ : Finset (Fin 6)).image fun c : Fin 6 =>
        .gad σ' ⟨2 * m' + 2 * k' + 1 + c.1, by omega⟩
    have hsub : (Finset.univ.image fun q : Fin 7 => vtx (idxs q)) ⊆ capSet := by
      intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      have hq_cap : ∃ j : Fin (slotSize σ'),
          vtx (idxs q) = .gad σ' j ∧ 2 * m' + 2 * k' + 1 ≤ j.1 := by
        fin_cases q
        · exact htk_cap
        · exact he0_cap
        · exact he1_cap
        · exact he2_cap
        · exact he3_cap
        · exact he4_cap
        · exact he5_cap
      obtain ⟨j, hj_eq, hj_ge⟩ := hq_cap
      have hj_lt : j.1 < 2 * m' + 2 * k' + 7 := j.2
      refine Finset.mem_image.mpr ⟨⟨j.1 - (2 * m' + 2 * k' + 1), by omega⟩,
        Finset.mem_univ _, ?_⟩
      rw [hj_eq]; congr 1; apply Fin.ext; simp only; omega
    have hc7 : (Finset.univ.image fun q : Fin 7 => vtx (idxs q)).card = 7 := by
      rw [Finset.card_image_of_injective _ (fun a b hab =>
        hidxs_inj (hvtx_inj _ _ (hidxs_lt a) (hidxs_lt b) hab)),
        Finset.card_univ, Fintype.card_fin]
    have hc6 : capSet.card ≤ 6 := (Finset.card_image_le).trans (by simp)
    have := Finset.card_le_card hsub; omega

/-- Step 5 of gadget uniqueness: spine + bridge induction pins `σ' = σ` and `vtx a` for `a < 2m`. -/
private theorem witness_spine_eq {O : ℕ → ℕ} {σ σ' : CodeSlot} {vtx : ℕ → CodeVertex}
    (hvtx_inj : ∀ a b, a < slotSize σ → b < slotSize σ → vtx a = vtx b → a = b)
    (hvtx_dom : ∀ i (hi : i < slotM σ), codeAdj O (.dom ((slotTup σ)[i]'hi)) (vtx i))
    (hvtx_adj : ∀ a b, a < slotSize σ → b < slotSize σ →
      localAdj (slotM σ) (slotK σ) false a b → codeAdj O (vtx a) (vtx b))
    (hk_eq : slotK σ = slotK σ')
    (hv0 : ∃ h0 : 0 < slotSize σ', vtx 0 = .gad σ' ⟨0, h0⟩)
    (hvm : ∃ hm0 : slotM σ' < slotSize σ', vtx (slotM σ) = .gad σ' ⟨slotM σ', hm0⟩)
    (hv2m : ∃ h2 : 2 * slotM σ' < slotSize σ', vtx (2 * slotM σ) = .gad σ' ⟨2 * slotM σ', h2⟩) :
    σ' = σ ∧
    (∀ a (_ : a < 2 * slotM σ), ∃ h : a < slotSize σ', vtx a = .gad σ' ⟨a, h⟩) := by
  set m := slotM σ; set k := slotK σ; set m' := slotM σ'; set k' := slotK σ'
  have hm : 0 < m := slotM_pos σ; have hk : 2 ≤ k := slotK_ge_two σ
  have hm' : 0 < m' := slotM_pos σ'; have hk' : 2 ≤ k' := slotK_ge_two σ'
  have hm_eq : m = m' := slotM_eq_of_slotK_eq hk_eq
  have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
  have hsz' : slotSize σ' = 2 * m' + 2 * k' + 7 := rfl
  obtain ⟨_, hv0_eq⟩ := hv0
  obtain ⟨_, hvm_eq⟩ := hvm
  obtain ⟨_, hv2m_eq⟩ := hv2m
  have hspine : ∀ i, i < m →
      (∀ t ≤ i, ∃ hs : m' + t < slotSize σ', vtx (m + t) = .gad σ' ⟨m' + t, hs⟩) ∧
      (∀ t ≤ i, ∃ hb : t < slotSize σ', vtx t = .gad σ' ⟨t, hb⟩) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain rfl : t = 0 := by omega
        exact ⟨by omega, by simp only [Nat.add_zero]; exact hvm_eq⟩
      · obtain rfl : t = 0 := by omega
        exact ⟨by omega, hv0_eq⟩
    | succ i ih =>
      obtain ⟨ihs, ihb⟩ := ih (by omega)
      obtain ⟨hsi, hvsi⟩ := ihs i le_rfl
      obtain ⟨hbi, hvbi⟩ := ihb i le_rfl
      have hadj_s : codeAdj O (.gad σ' ⟨m' + i, hsi⟩) (vtx (m + (i + 1))) := by
        rw [← hvsi]; exact hvtx_adj (m + i) (m + (i + 1)) (by omega) (by omega)
          (.inl (.inr (.inl ⟨by omega, by omega, by omega⟩)))
      have hs_next : ∃ hs : m' + (i + 1) < slotSize σ',
          vtx (m + (i + 1)) = .gad σ' ⟨m' + (i + 1), hs⟩ := by
        cases h : vtx (m + (i + 1)) with
        | dom _ => rw [h] at hadj_s; have := hadj_s.1; simp only at this; omega
        | gad _ j =>
          rw [h] at hadj_s; rcases hadj_s with ⟨rfl, hloc_s⟩
          rcases localAdj_spine hm' hk' (by simpa only [Fin.val_mk] using hloc_s)
              (by omega) (by omega) with
            hj | ⟨hi_pos, hj⟩ | ⟨_, hj⟩ | ⟨hi0, hj⟩
          · have := hvtx_inj (m + (i + 1)) i (by omega) (by omega)
              (by rw [h, hvbi]; congr 1; apply Fin.ext; simp only; omega); omega
          · obtain ⟨_, hvsp⟩ := ihs (i - 1) (by omega)
            have := hvtx_inj (m + (i + 1)) (m + (i - 1)) (by omega) (by omega)
              (by rw [h, hvsp]; congr 1; apply Fin.ext; simp only; omega); omega
          · exact ⟨by omega, by congr 1; apply Fin.ext; simp only; omega⟩
          · have := hvtx_inj (m + (i + 1)) (2 * m) (by omega) (by omega)
              (by rw [h, hv2m_eq]; congr 1; apply Fin.ext; simp only; omega); omega
      obtain ⟨hsn, hvsn⟩ := hs_next
      have hdom_next := hvtx_dom (i + 1) hi
      have hadj_b : codeAdj O (.gad σ' ⟨m' + (i + 1), hsn⟩) (vtx (i + 1)) := by
        rw [← hvsn]; exact hvtx_adj (m + (i + 1)) (i + 1) (by omega) (by omega)
          (.inr (.inl ⟨by omega, by omega⟩))
      have hb_next : ∃ hb : i + 1 < slotSize σ', vtx (i + 1) = .gad σ' ⟨i + 1, hb⟩ := by
        cases h : vtx (i + 1) with
        | dom _ => rw [h] at hdom_next; exact hdom_next.elim
        | gad _ jb =>
          rw [h] at hdom_next hadj_b; rcases hadj_b with ⟨rfl, hloc_b⟩
          have hjb_lt : jb.1 < m' := hdom_next.1
          rcases localAdj_spine hm' hk' (by simpa only [Fin.val_mk] using hloc_b)
              (by omega) (by omega) with
            hj | ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩
          · exact ⟨by omega, by congr 1; apply Fin.ext; simp only; omega⟩
          · omega
          · omega
          · omega
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · by_cases htl : t ≤ i
        · exact ihs t htl
        · obtain rfl : t = i + 1 := by omega
          exact ⟨hsn, hvsn⟩
      · by_cases htl : t ≤ i
        · exact ihb t htl
        · obtain rfl : t = i + 1 := by omega
          exact hb_next
  obtain ⟨ihs, ihb⟩ := hspine (m - 1) (by omega)
  refine ⟨?_, fun a ha => ?_⟩
  · apply slot_eq_of_slotK_of_slotTup hk_eq.symm
    apply List.ext_getElem (by change m' = m; omega)
    intro i hi' hi
    have hi_m : i < m := hi
    obtain ⟨_, hvbi⟩ := ihb i (by omega)
    have hdom_i := hvtx_dom i hi_m
    rw [hvbi] at hdom_i
    have hget : (slotTup σ')[i]? = some ((slotTup σ)[i]'hi) := hdom_i.2
    rw [List.getElem?_eq_getElem hi'] at hget
    exact Option.some.inj hget
  · by_cases ham : a < m
    · exact ihb a (by omega)
    · obtain ⟨hs, hvs⟩ := ihs (a - m) (by omega)
      have heq1 : m + (a - m) = a := by omega
      have heq2 : m' + (a - m) = a := by omega
      have hvs' : vtx a = .gad σ' ⟨m' + (a - m), hs⟩ := by rwa [heq1] at hvs
      exact ⟨by omega, by rw [hvs']; congr 1; exact Fin.ext heq2⟩

/-- Step 6 of gadget uniqueness: given `σ' = σ` and the triangle chain, pin the 6-vertex end-cap. -/
private theorem witness_endcap_eq {O : ℕ → ℕ} {σ : CodeSlot} {vtx : ℕ → CodeVertex}
    (hvtx_inj : ∀ a b, a < slotSize σ → b < slotSize σ → vtx a = vtx b → a = b)
    (hvtx_adj : ∀ a b, a < slotSize σ → b < slotSize σ →
      localAdj (slotM σ) (slotK σ) false a b → codeAdj O (vtx a) (vtx b))
    (iht : ∀ s ≤ slotK σ, ∃ ht : 2 * slotM σ + s < slotSize σ,
      vtx (2 * slotM σ + s) = .gad σ ⟨2 * slotM σ + s, ht⟩)
    (ihp : ∀ s < slotK σ, ∃ hp : 2 * slotM σ + slotK σ + 1 + s < slotSize σ,
      vtx (2 * slotM σ + slotK σ + 1 + s) = .gad σ ⟨2 * slotM σ + slotK σ + 1 + s, hp⟩) :
    ∀ a (_ : 2 * slotM σ + 2 * slotK σ + 1 ≤ a) (hb : a < slotSize σ),
      vtx a = .gad σ ⟨a, hb⟩ := by
  set m := slotM σ; set k := slotK σ
  have hm : 0 < m := slotM_pos σ; have hk : 2 ≤ k := slotK_ge_two σ
  have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
  have hgad_same : ∀ (j : Fin (slotSize σ)) (y : CodeVertex), 2 * m ≤ j.1 →
      codeAdj O (.gad σ j) y →
      ∃ j' : Fin (slotSize σ), y = .gad σ j' ∧
        localAdj m k (decide (O (slotQuery σ) ≠ 0)) j.1 j'.1 := by
    intro j y hj hy
    cases y with
    | dom _ => exact absurd hy (by have := hy.1; omega)
    | gad _ j' => rcases hy with ⟨rfl, hadj⟩; exact ⟨j', rfl, hadj⟩
  obtain ⟨htk, hvtk⟩ := iht k le_rfl
  obtain ⟨je0, hje0_eq, hje0_loc⟩ := hgad_same _ _ (by simp only; omega) (hvtk ▸
    hvtx_adj (2 * m + k) (2 * m + 2 * k + 1) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))))))))
  obtain ⟨je1, hje1_eq, hje1_loc⟩ := hgad_same _ _ (by simp only; omega) (hvtk ▸
    hvtx_adj (2 * m + k) (2 * m + 2 * k + 2) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩))))))))
  have htk_unused : ∀ a, a < slotSize σ → ∀ (j : Fin (slotSize σ)),
      vtx a = .gad σ j → 2 * m + 2 * k + 1 ≤ a →
      localAdj m k (decide (O (slotQuery σ) ≠ 0)) (2 * m + k) j.1 →
      j.1 = 2 * m + 2 * k + 1 ∨ j.1 = 2 * m + 2 * k + 2 := by
    intro a ha j hva hage hj
    rcases localAdj_tEnd hm hk hj rfl with h | h | h | h
    · obtain ⟨_, hvp⟩ := iht (k - 1) (by omega)
      have := hvtx_inj a (2 * m + (k - 1)) ha (by omega)
        (by rw [hva, hvp]; congr 1; apply Fin.ext; simp only; omega); omega
    · obtain ⟨_, hvpp⟩ := ihp (k - 1) (by omega)
      have := hvtx_inj a (2 * m + k + 1 + (k - 1)) ha (by omega)
        (by rw [hva, hvpp]; congr 1; apply Fin.ext; simp only; omega); omega
    · exact .inl h
    · exact .inr h
  have h0or := htk_unused (2 * m + 2 * k + 1) (by omega) je0 hje0_eq (by omega)
    (by simpa only [Fin.val_mk] using hje0_loc)
  have h1or := htk_unused (2 * m + 2 * k + 2) (by omega) je1 hje1_eq (by omega)
    (by simpa only [Fin.val_mk] using hje1_loc)
  have h01ne : je0.1 ≠ je1.1 := fun heq => by
    have := hvtx_inj (2 * m + 2 * k + 1) (2 * m + 2 * k + 2) (by omega) (by omega)
      (by rw [hje0_eq, hje1_eq]; congr 1; exact Fin.ext heq); omega
  obtain ⟨je2, hje2_eq, hje2_loc0⟩ := hgad_same _ _ (by omega) (hje0_eq ▸
    hvtx_adj (2 * m + 2 * k + 1) (2 * m + 2 * k + 3) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inl rfl)⟩)))))))))
  have hje2_loc1 : localAdj m k (decide (O (slotQuery σ) ≠ 0)) je1.1 je2.1 := by
    have h := hvtx_adj (2 * m + 2 * k + 2) (2 * m + 2 * k + 3) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))))
    rw [hje1_eq, hje2_eq] at h; exact h.2
  have hje2_val : je2.1 = 2 * m + 2 * k + 3 := by
    have hne_tk : je2.1 ≠ 2 * m + k := fun heq => by
      have := hvtx_inj (2 * m + 2 * k + 3) (2 * m + k) (by omega) (by omega)
        (by rw [hje2_eq, hvtk]; congr 1; apply Fin.ext; simp only; omega); omega
    rcases h0or with h0 | h0
    · have h1 : je1.1 = 2 * m + 2 * k + 2 := by omega
      rcases localAdj_cap0 hm hk hje2_loc0 h0 with h | h | h | h
      · exact absurd h hne_tk
      · have := hvtx_inj (2 * m + 2 * k + 3) (2 * m + 2 * k + 2) (by omega) (by omega)
          (by rw [hje2_eq, hje1_eq]; congr 1; apply Fin.ext; omega); omega
      · exact h
      · rcases localAdj_cap1 hm hk hje2_loc1 h1 with h' | h' | h' | ⟨_, h'⟩ <;> omega
    · have h1 : je1.1 = 2 * m + 2 * k + 1 := by omega
      rcases localAdj_cap0 hm hk hje2_loc1 h1 with h | h | h | h
      · exact absurd h hne_tk
      · have := hvtx_inj (2 * m + 2 * k + 3) (2 * m + 2 * k + 1) (by omega) (by omega)
          (by rw [hje2_eq, hje0_eq]; congr 1; apply Fin.ext; omega); omega
      · exact h
      · rcases localAdj_cap1 hm hk hje2_loc0 h0 with h' | h' | h' | ⟨_, h'⟩ <;> omega
  obtain ⟨je3, hje3_eq, hje3_loc0⟩ := hgad_same _ _ (by omega) (hje0_eq ▸
    hvtx_adj (2 * m + 2 * k + 1) (2 * m + 2 * k + 4) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inr rfl)⟩)))))))))
  have hje3_loc2 : localAdj m k (decide (O (slotQuery σ) ≠ 0)) je2.1 je3.1 := by
    have h := hvtx_adj (2 * m + 2 * k + 3) (2 * m + 2 * k + 4) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))))))))))
    rw [hje2_eq, hje3_eq] at h; exact h.2
  have hje0_val : je0.1 = 2 * m + 2 * k + 1 := by
    rcases h0or with h0 | h0
    · exact h0
    · exfalso
      have h1 : je1.1 = 2 * m + 2 * k + 1 := by omega
      rcases localAdj_cap1 hm hk hje3_loc0 h0 with h | h | h | ⟨_, h⟩
      · have := hvtx_inj (2 * m + 2 * k + 4) (2 * m + k) (by omega) (by omega)
          (by rw [hje3_eq, hvtk]; congr 1; apply Fin.ext; simp only; omega); omega
      · have := hvtx_inj (2 * m + 2 * k + 4) (2 * m + 2 * k + 2) (by omega) (by omega)
          (by rw [hje3_eq, hje1_eq]; congr 1; apply Fin.ext; omega); omega
      · have := hvtx_inj (2 * m + 2 * k + 4) (2 * m + 2 * k + 3) (by omega) (by omega)
          (by rw [hje3_eq, hje2_eq]; congr 1; apply Fin.ext; omega); omega
      · rcases localAdj_cap2 hm hk hje3_loc2 hje2_val with h' | h' | h' | h' <;> omega
  have hje1_val : je1.1 = 2 * m + 2 * k + 2 := by omega
  have hje3_val : je3.1 = 2 * m + 2 * k + 4 := by
    rcases localAdj_cap0 hm hk hje3_loc0 hje0_val with h | h | h | h
    · have := hvtx_inj (2 * m + 2 * k + 4) (2 * m + k) (by omega) (by omega)
        (by rw [hje3_eq, hvtk]; congr 1; apply Fin.ext; simp only; omega); omega
    · have := hvtx_inj (2 * m + 2 * k + 4) (2 * m + 2 * k + 2) (by omega) (by omega)
        (by rw [hje3_eq, hje1_eq]; congr 1; apply Fin.ext; omega); omega
    · have := hvtx_inj (2 * m + 2 * k + 4) (2 * m + 2 * k + 3) (by omega) (by omega)
        (by rw [hje3_eq, hje2_eq]; congr 1; apply Fin.ext; omega); omega
    · exact h
  obtain ⟨je4, hje4_eq, hje4_loc2⟩ := hgad_same _ _ (by omega) (hje2_eq ▸
    hvtx_adj (2 * m + 2 * k + 3) (2 * m + 2 * k + 5) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩)))))))))))
  have hje4_val : je4.1 = 2 * m + 2 * k + 5 := by
    rcases localAdj_cap2 hm hk hje4_loc2 hje2_val with h | h | h | h
    · have := hvtx_inj (2 * m + 2 * k + 5) (2 * m + 2 * k + 1) (by omega) (by omega)
        (by rw [hje4_eq, hje0_eq]; congr 1; apply Fin.ext; omega); omega
    · have := hvtx_inj (2 * m + 2 * k + 5) (2 * m + 2 * k + 2) (by omega) (by omega)
        (by rw [hje4_eq, hje1_eq]; congr 1; apply Fin.ext; omega); omega
    · have := hvtx_inj (2 * m + 2 * k + 5) (2 * m + 2 * k + 4) (by omega) (by omega)
        (by rw [hje4_eq, hje3_eq]; congr 1; apply Fin.ext; omega); omega
    · exact h
  obtain ⟨je5, hje5_eq, hje5_loc3⟩ := hgad_same _ _ (by omega) (hje3_eq ▸
    hvtx_adj (2 * m + 2 * k + 4) (2 * m + 2 * k + 6) (by omega) (by omega)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩))))))))))))
  have hje5_val : je5.1 = 2 * m + 2 * k + 6 := by
    rcases localAdj_cap3 hm hk hje5_loc3 hje3_val with h | h | h | h
    · have := hvtx_inj (2 * m + 2 * k + 6) (2 * m + 2 * k + 1) (by omega) (by omega)
        (by rw [hje5_eq, hje0_eq]; congr 1; apply Fin.ext; omega); omega
    · have := hvtx_inj (2 * m + 2 * k + 6) (2 * m + 2 * k + 3) (by omega) (by omega)
        (by rw [hje5_eq, hje2_eq]; congr 1; apply Fin.ext; omega); omega
    · have := hvtx_inj (2 * m + 2 * k + 6) (2 * m + 2 * k + 5) (by omega) (by omega)
        (by rw [hje5_eq, hje4_eq]; congr 1; apply Fin.ext; omega); omega
    · exact h
  intro a ha hb
  have hcases : a = 2 * m + 2 * k + 1 ∨ a = 2 * m + 2 * k + 2 ∨ a = 2 * m + 2 * k + 3 ∨
      a = 2 * m + 2 * k + 4 ∨ a = 2 * m + 2 * k + 5 ∨ a = 2 * m + 2 * k + 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hje0_eq]; congr 1; exact Fin.ext hje0_val
  · rw [hje1_eq]; congr 1; exact Fin.ext hje1_val
  · rw [hje2_eq]; congr 1; exact Fin.ext hje2_val
  · rw [hje3_eq]; congr 1; exact Fin.ext hje3_val
  · rw [hje4_eq]; congr 1; exact Fin.ext hje4_val
  · rw [hje5_eq]; congr 1; exact Fin.ext hje5_val

/-- **Uniqueness & rigidity of gadget witnesses**: inside `codeGraphConfig O`, for any slot `σ`,
`canonGadgetList σ` is the **unique** `IsGadgetWitness` for `((slotTup σ).map (2 * ·), slotK σ)`. -/
theorem isGadgetWitness_unique_codeGraphConfig (O : ℕ → ℕ) (σ : CodeSlot) (ws : List ℕ)
    (hw : IsGadgetWitness (codeGraphConfig O) ((slotTup σ).map (fun v => 2 * v)) (slotK σ) ws) :
    ws = canonGadgetList σ := by
  rcases hw with ⟨hlen, hnodup, hbr, hloc⟩
  set m := slotM σ; set k := slotK σ
  have hmlen : ((slotTup σ).map (fun v => 2 * v)).length = m := by simp [m, slotM_eq]
  have hlen' : ws.length = slotSize σ := by simpa [hmlen, slotSize_eq, m, k] using hlen
  let vtx : ℕ → CodeVertex := fun a => codeVertexEquiv.symm (ws.getD a 0)
  have hvtx_eq : ∀ a (ha : a < ws.length), vtx a = codeVertexEquiv.symm (ws[a]'ha) := fun a ha => by
    simp [vtx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  have hvtx_inj : ∀ a b, a < slotSize σ → b < slotSize σ → vtx a = vtx b → a = b := by
    intro a b ha hb heq
    rw [hvtx_eq a (by omega), hvtx_eq b (by omega)] at heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp (codeVertexEquiv.symm.injective heq)
  have hvtx_dom : ∀ i (hi : i < slotM σ), codeAdj O (.dom ((slotTup σ)[i]'hi)) (vtx i) := by
    intro i hi
    have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
    have h1 := hbr i (by simpa [hmlen] using hi)
    simp only [List.getElem_map, codeGraphConfig_adj_iff, codeVertexEquiv_symm_even] at h1
    rw [hvtx_eq i (by omega)]
    exact h1
  have hvtx_adj : ∀ a b, a < slotSize σ → b < slotSize σ →
      localAdj (slotM σ) (slotK σ) false a b → codeAdj O (vtx a) (vtx b) := by
    intro a b ha hb hadj
    have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
    have h1 := hloc a b (by omega) (by omega) (by simpa [hmlen] using hadj)
    rw [codeGraphConfig_adj_iff] at h1
    rwa [hvtx_eq a (by omega), hvtx_eq b (by omega)]
  obtain ⟨σ', hv0, hvm, hchain⟩ := witness_init_and_chain O σ vtx hvtx_inj hvtx_dom hvtx_adj
  have hk_eq := witness_k_eq hvtx_inj hvtx_adj hchain
  obtain ⟨iht0, _⟩ := hchain 0 (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨hσ_eq, hspine⟩ :=
    witness_spine_eq hvtx_inj hvtx_dom hvtx_adj hk_eq hv0 hvm (iht0 0 le_rfl)
  subst σ'
  obtain ⟨iht, ihp⟩ := hchain k le_rfl le_rfl
  have hend := witness_endcap_eq hvtx_inj hvtx_adj iht ihp
  apply List.ext_getElem (by simp [canonGadgetList, hlen'])
  intro a ha1 ha2
  have ha : a < slotSize σ := by omega
  apply codeVertexEquiv.symm.injective
  simp only [canonGadgetList, List.getElem_ofFn, Equiv.symm_apply_apply, ← hvtx_eq a ha1]
  have hsz : slotSize σ = 2 * m + 2 * k + 7 := rfl
  by_cases h1 : a < 2 * m
  · obtain ⟨_, h⟩ := hspine a h1; exact h
  · by_cases h2 : a ≤ 2 * m + k
    · obtain ⟨_, h⟩ := iht (a - 2 * m) (by omega)
      have heq : 2 * m + (a - 2 * m) = a := by omega
      exact (congrArg vtx heq.symm).trans (h.trans (congrArg (CodeVertex.gad σ) (Fin.ext heq)))
    · by_cases h3 : a < 2 * m + 2 * k + 1
      · obtain ⟨_, h⟩ := ihp (a - (2 * m + k + 1)) (by omega)
        have heq : 2 * m + k + 1 + (a - (2 * m + k + 1)) = a := by omega
        exact (congrArg vtx heq.symm).trans (h.trans (congrArg (CodeVertex.gad σ) (Fin.ext heq)))
      · exact hend a (by omega) ha

/-- **Bit recovery from the unique gadget witness**: in `codeGraphConfig O`, `e₁` and `e₅` of
`canonGadgetList σ` are adjacent iff `O (slotQuery σ) ≠ 0`. -/
theorem codeGraph_bit_iff_canon (O : ℕ → ℕ) (σ : CodeSlot) :
    (codeGraphConfig O).eval
      (adjAtom
        ((canonGadgetList σ)[2 * slotM σ + 2 * slotK σ + 2]'(by simp [canonGadgetList, slotSize]))
        ((canonGadgetList σ)[2 * slotM σ + 2 * slotK σ + 6]'(by simp [canonGadgetList, slotSize])))
      = true ↔ O (slotQuery σ) ≠ 0 := by
  simp only [canonGadgetList, List.getElem_ofFn, codeGraphConfig_adj_iff, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨_, hadj⟩
    have hm := slotM_pos σ; have hk := slotK_ge_two σ
    rcases localAdj_cap1 hm hk hadj rfl with h | h | h | ⟨hb, _⟩
    · simp only at h; omega
    · simp only at h; omega
    · simp only at h; omega
    · exact decide_eq_true_eq.mp hb
  · intro hne
    refine ⟨rfl, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨decide_eq_true hne, rfl, rfl⟩)))))))))))⟩

end CodingGeometry

end Papers.arxiv_2512_09832

