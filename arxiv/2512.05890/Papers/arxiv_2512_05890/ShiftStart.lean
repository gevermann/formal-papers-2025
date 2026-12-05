module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05890.OddPartsIndex
public import Papers.arxiv_2512_05890.ConnectivityWord
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Prefix-Replacement Theorem

This module formalizes Theorem 2.4 on prefix replacement preserving
index differences across meanders sharing an `m`-connectivity word, together with concrete
verification of Example 2.5, from Section 2 of Kassie Archer, Aaron Geary, and Robert P. Laudone,
*Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.shiftStart_cycleCount`,
  `Papers.arxiv_2512_05890.shiftStart_pathCount`,
  `Papers.arxiv_2512_05890.shiftStart_meanderIndex`,
  `Papers.arxiv_2512_05890.shiftStart_meanderIndex_int`: Theorem 2.4
  for cycles, paths, natural-number index, and integer index difference `ε`.
- `Papers.arxiv_2512_05890.example_2_5_verification`: concrete verification of Example 2.5.

## Source correspondence

- Section 2 (`lines 355–419`): `shiftStart_cycleCount`,
  `shiftStart_pathCount`, `shiftStart_meanderIndex`, `shiftStart_meanderIndex_int`,
  `example_2_5_verification`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Component counting helpers -/

private noncomputable def compCard {α : Type*} [Fintype α] (p : α → Prop) : ℕ := by
  classical exact (Finset.univ.filter p).card

private lemma compCard_congr {α : Type*} [Fintype α] {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : compCard p = compCard q := by
  classical simp only [compCard, h]

private lemma compCard_split {α : Type*} [Fintype α] (p q : α → Prop) :
    compCard p = compCard (fun x ↦ p x ∧ q x) + compCard (fun x ↦ p x ∧ ¬ q x) := by
  classical
  simp only [compCard]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p) q,
    Finset.filter_filter, Finset.filter_filter]; convert rfl

private lemma compCard_bij {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {q : β → Prop} (f : α → β) (hf : ∀ a, p a → q (f a))
    (hinj : ∀ a₁ a₂, p a₁ → p a₂ → f a₁ = f a₂ → a₁ = a₂)
    (hsurj : ∀ b, q b → ∃ a, p a ∧ f a = b) : compCard p = compCard q := by
  classical
  refine Finset.card_bij (fun a _ ↦ f a)
    (fun a ha ↦ by simpa using hf a (Finset.mem_filter.mp ha).2)
    (fun a₁ h₁ a₂ h₂ ↦ hinj a₁ a₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
    (fun b hb ↦ by
      rcases hsurj b (Finset.mem_filter.mp hb).2 with ⟨a, ha, rfl⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩)

private lemma compCard_isCycleComponent {n : ℕ} (M : Meander n) :
    compCard M.IsCycleComponent = M.cycleCount := by
  classical simp only [compCard, M.cycleCount_def]

private lemma compCard_isPathComponent {n : ℕ} (M : Meander n) :
    compCard M.IsPathComponent = M.pathCount := by
  classical simp only [compCard, M.pathCount_def]

private lemma mk_eq_of_mem {V : Type*} {G : SimpleGraph V} {u : V}
    {C : G.ConnectedComponent} (h : u ∈ C.supp) : G.connectedComponentMk u = C := by
  simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using h

private lemma mem_supp_of_mk_eq {V : Type*} {G : SimpleGraph V} {u : V}
    {C : G.ConnectedComponent} (h : G.connectedComponentMk u = C) {v : V} :
    v ∈ C.supp ↔ G.Reachable u v := by
  rw [← h, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

/-! ### Theorem 2.4 -/

private lemma compArcPerm_append_left {n₁ n₂ : ℕ} (c₁ : Composition n₁) (c₂ : Composition n₂)
    (v : Fin n₁) :
    (compArcPerm (c₁.append c₂) ⟨v.val, by omega⟩).val = (compArcPerm c₁ v).val := by
  simp [coe_compArcPerm_apply, Composition.append, listArcVal_append, c₁.blocks_sum]

private lemma compArcPerm_append_right {n₁ n₂ : ℕ} (c₁ : Composition n₁) (c₂ : Composition n₂)
    (v : Fin n₂) :
    (compArcPerm (c₁.append c₂) ⟨n₁ + v.val, by omega⟩).val =
      n₁ + (compArcPerm c₂ v).val := by
  simp [coe_compArcPerm_apply, Composition.append, listArcVal_append, c₁.blocks_sum,
    show ¬ n₁ + v.val < n₁ by omega]

private lemma compArcPerm_cast_val {m n : ℕ} (c : Composition m) (hmn : m = n) (v : Fin n) :
    (compArcPerm (c.cast hmn) v).val = (compArcPerm c ⟨v.val, by omega⟩).val := by
  subst hmn; rfl

private def extToFinB {m a b : ℕ} (hab : a + m = b) : Fin m ⊕ Fin a ≃ Fin b where
  toFun
    | Sum.inl t => ⟨t.val, by omega⟩
    | Sum.inr j => ⟨m + j.val, by omega⟩
  invFun x := if hx : x.val < m then Sum.inl ⟨x.val, hx⟩ else Sum.inr ⟨x.val - m, by omega⟩
  left_inv
    | Sum.inl t => by simp [t.isLt]
    | Sum.inr j => by simp [show ¬ m + j.val < m by omega]
  right_inv x := by
    by_cases hx : x.val < m
    · simp [hx]
    · simp only [hx, ↓reduceDIte]; ext; dsimp; omega

private def betaPerm {m a b : ℕ} (beta : Composition b) (hab : a + m = b) :
    Equiv.Perm (Fin m ⊕ Fin a) :=
  Equiv.permCongr (extToFinB hab).symm (compArcPerm beta)

private def extGraph {m a b : ℕ} (R : Fin m → Fin m → Prop)
    (alpha : Composition a) (beta : Composition b) (hab : a + m = b) :
    SimpleGraph (Fin m ⊕ Fin a) where
  Adj x y :=
    x ≠ y ∧ (betaPerm beta hab x = y ∨
      (∃ t₁ t₂, x = Sum.inl t₁ ∧ y = Sum.inl t₂ ∧ (R t₁ t₂ ∨ R t₂ t₁)) ∨
      (∃ j₁ j₂, x = Sum.inr j₁ ∧ y = Sum.inr j₂ ∧ compArcPerm alpha j₁ = j₂))
  symm := ⟨fun x y ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hb | ⟨t₁, t₂, rfl, rfl, hr⟩ | ⟨j₁, j₂, rfl, rfl, ha⟩
    · exact Or.inl (by rw [← hb]; simp [betaPerm])
    · exact Or.inr (Or.inl ⟨t₂, t₁, rfl, rfl, hr.symm⟩)
    · exact Or.inr (Or.inr ⟨j₂, j₁, rfl, rfl, by rw [← ha, compArcPerm_apply_apply]⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def ExtIsPath {m a b : ℕ} (R : Fin m → Fin m → Prop)
    (alpha : Composition a) (beta : Composition b) (hab : a + m = b)
    (D : (extGraph R alpha beta hab).ConnectedComponent) : Prop :=
  ∃ x ∈ D.supp, betaPerm beta hab x = x ∨
    match x with
    | Sum.inl t => ¬ ∃ t' : Fin m, t' ≠ t ∧ (R t t' ∨ R t' t)
    | Sum.inr j => compArcPerm alpha j = j

private lemma exists_other_fixedInc_of_sum_eq_two {k : ℕ} {S : Finset (Fin k)} {f : Fin k → ℕ}
    (hsum : S.sum f = 2) {x : Fin k} (hx : x ∈ S) :
    (f x = 2 → ∀ y ∈ S, y ≠ x → f y = 0) ∧
    (f x = 1 → ∃ y ∈ S, y ≠ x ∧ 1 ≤ f y) ∧
    (∀ y ∈ S, y ≠ x → 1 ≤ f x → 1 ≤ f y → ∀ z ∈ S, z ≠ x → z ≠ y → f z = 0) := by
  refine ⟨fun hfx y hy hne ↦ ?_, fun hfx ↦ ?_, fun y hy hyx hfx hfy z hz hzx hzy ↦ ?_⟩
  · have h1 : f x + (S.erase x).sum f = 2 := hsum ▸ Finset.add_sum_erase S f hx
    exact (Finset.sum_eq_zero_iff.mp (by omega : (S.erase x).sum f = 0)) y
      (Finset.mem_erase.mpr ⟨hne, hy⟩)
  · have h1 : f x + (S.erase x).sum f = 2 := hsum ▸ Finset.add_sum_erase S f hx
    by_contra hnone; push Not at hnone
    have : (S.erase x).sum f = 0 := Finset.sum_eq_zero fun y hy ↦ by
      rcases Finset.mem_erase.mp hy with ⟨hyx, hyS⟩; have := hnone y hyS hyx; omega
    omega
  · have h1 : f x + (f y + ((S.erase x).erase y).sum f) = 2 := by
      rw [Finset.add_sum_erase (S.erase x) f (Finset.mem_erase.mpr ⟨hyx, hy⟩),
        Finset.add_sum_erase S f hx, hsum]
    exact (Finset.sum_eq_zero_iff.mp (by omega : ((S.erase x).erase y).sum f = 0)) z
      (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩)

private lemma sum_fixedInc_mk {n : ℕ} (M : Meander n) (u : Fin n)
    [DecidablePred fun v : Fin n ↦
      M.meanderGraph.connectedComponentMk v = M.meanderGraph.connectedComponentMk u]
    (hfix : 1 ≤ M.fixedInc u) :
    (Finset.univ.filter fun v : Fin n ↦
      M.meanderGraph.connectedComponentMk v = M.meanderGraph.connectedComponentMk u).sum
      M.fixedInc = 2 := by
  classical
  have hu : M.upperArc u = u ∨ M.lowerArc u = u := by
    by_contra h; push Not at h; simp [Meander.fixedInc_def, h.1, h.2] at hfix
  exact M.sum_fixedInc_of_isPathComponent
    ((M.isPathComponent_def (M.meanderGraph.connectedComponentMk u)).mpr ⟨u, by simp, hu⟩)

private lemma fixedInc_eq_zero_of_two {n : ℕ} (M : Meander n) {u v : Fin n}
    (hfix : M.fixedInc u = 2) (huv : M.meanderGraph.Reachable u v) (hne : v ≠ u) :
    M.fixedInc v = 0 := by
  classical
  exact (exists_other_fixedInc_of_sum_eq_two (sum_fixedInc_mk M u (by omega)) (by simp)).1 hfix v
    (by simpa [SimpleGraph.ConnectedComponent.eq] using huv.symm) hne

private lemma exists_other_endpoint {n : ℕ} (M : Meander n) {u : Fin n}
    (hfix : M.fixedInc u = 1) :
    ∃ w : Fin n, M.meanderGraph.Reachable u w ∧ w ≠ u ∧ 1 ≤ M.fixedInc w ∧
      ∀ z : Fin n, M.meanderGraph.Reachable u z → z ≠ u → z ≠ w → M.fixedInc z = 0 := by
  classical
  have hsum := sum_fixedInc_mk M u (by omega)
  rcases (exists_other_fixedInc_of_sum_eq_two hsum (by simp)).2.1 hfix with ⟨w, hw, hne, hfw⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.eq] at hw
  exact ⟨w, hw.symm, hne, hfw, fun z hz hzu hzw ↦
    (exists_other_fixedInc_of_sum_eq_two hsum (by simp)).2.2 w
      (by simpa [SimpleGraph.ConnectedComponent.eq] using hw) hne (by omega) hfw z
      (by simpa [SimpleGraph.ConnectedComponent.eq] using hz.symm) hzu hzw⟩

private lemma shiftStart_side_decomp {k ℓ m a b : ℕ}
    (lam : Composition k) (mu : Composition ℓ) (hkm : ℓ + m = k)
    (alpha : Composition a) (beta : Composition b) (hab : a + m = b) :
    let P : Meander k := ⟨lam, (mu.append (Composition.ones m)).cast hkm⟩
    let M : Meander (k + a) := ⟨lam.append alpha, (mu.append beta).cast (by omega)⟩
    let R : Fin m → Fin m → Prop := fun t₁ t₂ ↦
      P.meanderGraph.Reachable ⟨ℓ + t₁.val, by omega⟩ ⟨ℓ + t₂.val, by omega⟩
    let IsIntP : P.meanderGraph.ConnectedComponent → Prop := fun C ↦ ∀ v ∈ C.supp, v.val < ℓ
    P.cycleCount = compCard (fun C ↦ P.IsCycleComponent C ∧ IsIntP C) ∧
    M.cycleCount = compCard (fun C ↦ P.IsCycleComponent C ∧ IsIntP C) +
      compCard (fun D ↦ ¬ ExtIsPath R alpha beta hab D) ∧
    P.pathCount = compCard (fun C ↦ P.IsPathComponent C ∧ IsIntP C) +
      compCard (fun C ↦ ¬ IsIntP C) ∧
    M.pathCount = compCard (fun C ↦ P.IsPathComponent C ∧ IsIntP C) +
      compCard (fun D ↦ ExtIsPath R alpha beta hab D) := by
  intro P M R IsIntP
  let IsIntM : M.meanderGraph.ConnectedComponent → Prop := fun C ↦ ∀ v ∈ C.supp, v.val < ℓ
  let iface : Fin m → Fin k := fun t ↦ ⟨ℓ + t.val, by omega⟩
  let ιExt : Fin m ⊕ Fin a → Fin (k + a) := fun x ↦ ⟨ℓ + (extToFinB hab x).val, by
    rcases x with t | j <;> simp [extToFinB] <;> omega⟩
  have hιExt_inl : ∀ t, ιExt (Sum.inl t) = Fin.castAdd a (iface t) := fun t ↦ Fin.ext rfl
  have hιExt_inr : ∀ j : Fin a, ιExt (Sum.inr j) = ⟨k + j.val, by omega⟩ :=
    fun j ↦ Fin.ext (by simp [ιExt, extToFinB]; omega)
  have hιExt_inj : Function.Injective ιExt := fun _ _ h ↦
    (extToFinB hab).injective (Fin.ext (by
      have := congr_arg Fin.val h; dsimp [ιExt] at this; omega))
  have hιExt_ge : ∀ x, ℓ ≤ (ιExt x).val := fun x ↦ by dsimp [ιExt]; omega
  have hP_low_lt : ∀ {v : Fin k}, v.val < ℓ → (P.lowerArc v).val < ℓ := fun {v} hv ↦ by
    simp only [Meander.lowerArc_def, P, compArcPerm_cast_val,
      compArcPerm_append_left mu (Composition.ones m) ⟨v.val, hv⟩]
    exact (compArcPerm mu ⟨v.val, hv⟩).isLt
  have hP_low_ge : ∀ {v : Fin k}, ℓ ≤ v.val → P.lowerArc v = v := fun {v} hv ↦ by
    ext; simp only [Meander.lowerArc_def, P, compArcPerm_cast_val]
    let t : Fin m := ⟨v.val - ℓ, by omega⟩
    rw [show (⟨v.val, by omega⟩ : Fin (ℓ + m)) = ⟨ℓ + t.val, by omega⟩ from
        Fin.ext (by dsimp [t]; omega),
      compArcPerm_append_right mu (Composition.ones m) t, compArcPerm_ones]
    simp [t]; omega
  have hM_up_cast : ∀ v : Fin k, M.upperArc (Fin.castAdd a v) = Fin.castAdd a (P.upperArc v) :=
    fun v ↦ Fin.ext (compArcPerm_append_left lam alpha v)
  have hM_up_inr : ∀ j : Fin a,
      M.upperArc (ιExt (Sum.inr j)) = ιExt (Sum.inr (compArcPerm alpha j)) := fun j ↦ by
    ext; rw [hιExt_inr, hιExt_inr, Meander.upperArc_def]; exact compArcPerm_append_right lam alpha j
  have hM_low_lt : ∀ {v : Fin k}, v.val < ℓ →
      M.lowerArc (Fin.castAdd a v) = Fin.castAdd a (P.lowerArc v) := fun {v} hv ↦ by
    ext; simp only [Meander.lowerArc_def, M, P, Fin.val_castAdd, compArcPerm_cast_val]
    exact (compArcPerm_append_left mu beta ⟨v.val, hv⟩).trans
      (compArcPerm_append_left mu (Composition.ones m) ⟨v.val, hv⟩).symm
  have hM_low_ext : ∀ x, M.lowerArc (ιExt x) = ιExt (betaPerm beta hab x) := fun x ↦ by
    ext; simp only [Meander.lowerArc_def, M, compArcPerm_cast_val]
    have hidx :
        (⟨(ιExt x).val, by omega⟩ : Fin (ℓ + b)) = ⟨ℓ + (extToFinB hab x).val, by omega⟩ :=
      Fin.ext rfl
    rw [hidx, compArcPerm_append_right mu beta]
    simp [ιExt, betaPerm]
  have hP_to_M : ∀ {u v : Fin k}, P.meanderGraph.Reachable u v →
      M.meanderGraph.Reachable (Fin.castAdd a u) (Fin.castAdd a v) := fun hr ↦ by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ hadj ih =>
      rcases (P.meanderGraph_adj x y).mp hadj with ⟨hne, hu | hl⟩
      · exact ih.trans (SimpleGraph.Adj.reachable ((M.meanderGraph_adj _ _).mpr
          ⟨fun h ↦ hne (Fin.castAdd_injective k a h), Or.inl (by rw [hM_up_cast, hu])⟩))
      · by_cases hxl : x.val < ℓ
        · exact ih.trans (SimpleGraph.Adj.reachable ((M.meanderGraph_adj _ _).mpr
            ⟨fun h ↦ hne (Fin.castAdd_injective k a h), Or.inr (by rw [hM_low_lt hxl, hl])⟩))
        · exact absurd ((hP_low_ge (by omega)).symm.trans hl) hne
  have hM_int_to_P : ∀ {u : Fin k}, (∀ w, P.meanderGraph.Reachable u w → w.val < ℓ) →
      ∀ z : Fin (k + a), M.meanderGraph.Reachable (Fin.castAdd a u) z →
        ∃ w : Fin k, Fin.castAdd a w = z ∧ P.meanderGraph.Reachable u w := fun {u} hu z hr ↦ by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
    | refl => exact ⟨u, rfl, SimpleGraph.Reachable.refl _⟩
    | @tail b c _ hadj ih =>
      rcases ih with ⟨w, rfl, hr_uw⟩; have hwl : w.val < ℓ := hu w hr_uw
      rcases (M.meanderGraph_adj _ _).mp hadj with ⟨_, hu | hl⟩
      · exact ⟨P.upperArc w, by rw [← hu, hM_up_cast], hr_uw.trans (P.reachable_upperArc w)⟩
      · exact ⟨P.lowerArc w, by rw [← hl, hM_low_lt hwl], hr_uw.trans (P.reachable_lowerArc w)⟩
  let G := extGraph R alpha beta hab
  have hG_to_M : ∀ {x y : Fin m ⊕ Fin a},
      G.Reachable x y → M.meanderGraph.Reachable (ιExt x) (ιExt y) := fun hr ↦ by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hadj ih =>
      rcases hadj with ⟨_, hb | ⟨t₁, t₂, rfl, rfl, hr⟩ | ⟨j₁, j₂, rfl, rfl, ha⟩⟩
      · rw [← hb, ← hM_low_ext]; exact ih.trans (M.reachable_lowerArc _)
      · rw [hιExt_inl] at ih; rw [hιExt_inl]
        exact ih.trans (hP_to_M (hr.elim id SimpleGraph.Reachable.symm))
      · rw [← ha, ← hM_up_inr]; exact ih.trans (M.reachable_upperArc _)
  have hM_to_G_inv : ∀ (x : Fin m ⊕ Fin a) (z : Fin (k + a)),
      M.meanderGraph.Reachable (ιExt x) z →
        (∃ y : Fin m ⊕ Fin a, ιExt y = z ∧ G.Reachable x y) ∨
        (∃ (hz : z.val < k) (t : Fin m), z.val < ℓ ∧
          P.meanderGraph.Reachable (iface t) ⟨z.val, hz⟩ ∧ G.Reachable x (Sum.inl t)) := by
    have hstep_P_up : ∀ {x : Fin m ⊕ Fin a} {bw : Fin k} {c : Fin (k + a)} {t : Fin m},
        M.upperArc (Fin.castAdd a bw) = c → P.meanderGraph.Reachable (iface t) bw →
        G.Reachable x (Sum.inl t) →
        (∃ y : Fin m ⊕ Fin a, ιExt y = c ∧ G.Reachable x y) ∨
        (∃ (hz : c.val < k) (t₀ : Fin m), c.val < ℓ ∧
          P.meanderGraph.Reachable (iface t₀) ⟨c.val, hz⟩ ∧ G.Reachable x (Sum.inl t₀)) := by
      intro x bw c t h_u hpt hxt
      have hce : c = Fin.castAdd a (P.upperArc bw) := by rw [← h_u, hM_up_cast]
      by_cases hcl : (P.upperArc bw).val < ℓ
      · refine Or.inr ⟨by rw [hce]; exact (P.upperArc bw).isLt, t, by rw [hce]; exact hcl, ?_, hxt⟩
        rw [show (⟨c.val, by rw [hce]; exact (P.upperArc bw).isLt⟩ : Fin k) = P.upperArc bw from
          Fin.ext (by dsimp; rw [hce]; rfl)]
        exact hpt.trans (P.reachable_upperArc bw)
      · let t' : Fin m := ⟨(P.upperArc bw).val - ℓ, by omega⟩
        have ht'_eq : iface t' = P.upperArc bw := Fin.ext (by simp [iface, t']; omega)
        refine Or.inl ⟨Sum.inl t', by rw [hce, hιExt_inl, ht'_eq], ?_⟩
        by_cases htt' : t = t'
        · subst htt'; exact hxt
        · exact hxt.trans (SimpleGraph.Adj.reachable ⟨fun h ↦ htt' (Sum.inl.inj h),
            Or.inr (Or.inl ⟨t, t', rfl, rfl, Or.inl (by
              dsimp only [R]; rw [show ⟨ℓ + t'.val, _⟩ = iface t' from rfl, ht'_eq]
              exact hpt.trans (P.reachable_upperArc bw))⟩)⟩)
    intro x z hr; rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
    | refl => exact Or.inl ⟨x, rfl, SimpleGraph.Reachable.refl _⟩
    | @tail b c _ hadj ih =>
      rcases (M.meanderGraph_adj b c).mp hadj with ⟨_, h_u | h_l⟩
      · rcases ih with ⟨y, rfl, hxy⟩ | ⟨_, t, _, hpt, hxt⟩
        · rcases y with t | j
          · rw [hιExt_inl] at h_u; exact hstep_P_up h_u (SimpleGraph.Reachable.refl _) hxy
          · refine Or.inl ⟨Sum.inr (compArcPerm alpha j), by rw [← h_u, hM_up_inr], ?_⟩
            by_cases hj : j = compArcPerm alpha j
            · rw [← hj]; exact hxy
            · exact hxy.trans (SimpleGraph.Adj.reachable ⟨fun h ↦ hj (Sum.inr.inj h),
                Or.inr (Or.inr ⟨j, compArcPerm alpha j, rfl, rfl, rfl⟩)⟩)
        · exact hstep_P_up (by rw [← h_u]; rfl) hpt hxt
      · rcases ih with ⟨y, rfl, hxy⟩ | ⟨hb_k, t, hb_l, hpt, hxt⟩
        · refine Or.inl ⟨betaPerm beta hab y, by rw [← h_l, hM_low_ext], ?_⟩
          by_cases hy : y = betaPerm beta hab y
          · rw [← hy]; exact hxy
          · exact hxy.trans (SimpleGraph.Adj.reachable ⟨hy, Or.inl rfl⟩)
        · let bw : Fin k := ⟨b.val, hb_k⟩
          have hce : c = Fin.castAdd a (P.lowerArc bw) := by
            rw [← h_l, show b = Fin.castAdd a bw from Fin.ext rfl, hM_low_lt hb_l]
          refine Or.inr ⟨by rw [hce]; exact (P.lowerArc bw).isLt, t,
            by rw [hce]; exact hP_low_lt hb_l, ?_, hxt⟩
          rw [show (⟨c.val, by rw [hce]; exact (P.lowerArc bw).isLt⟩ : Fin k) = P.lowerArc bw from
            Fin.ext (by dsimp; rw [hce]; rfl)]
          exact hpt.trans (P.reachable_lowerArc bw)
  have hM_to_G : ∀ {x y}, M.meanderGraph.Reachable (ιExt x) (ιExt y) → G.Reachable x y := by
    intro x y hr
    rcases hM_to_G_inv x (ιExt y) hr with ⟨y', hy', hxy'⟩ | ⟨_, _, hlt, _, _⟩
    · rwa [hιExt_inj hy'] at hxy'
    · exact absurd hlt (not_lt.mpr (hιExt_ge y))
  have hP_no_ext_cyc : ∀ C, ¬ IsIntP C → P.IsPathComponent C := fun C hnot ↦ by
    dsimp [IsIntP] at hnot; push Not at hnot; rcases hnot with ⟨v, hv, hvl⟩
    exact (P.isPathComponent_def C).mpr ⟨v, hv, Or.inr (hP_low_ge hvl)⟩
  have hP_cyc_eq : P.cycleCount = compCard (fun C ↦ P.IsCycleComponent C ∧ IsIntP C) := by
    rw [← compCard_isCycleComponent P]; exact compCard_congr fun C ↦ ⟨fun hc ↦ ⟨hc, by
      by_contra hn; exact (P.isPathComponent_iff_not_isCycleComponent C).mp
        (hP_no_ext_cyc C hn) hc⟩, And.left⟩
  have hP_path_eq : P.pathCount =
      compCard (fun C ↦ P.IsPathComponent C ∧ IsIntP C) + compCard (fun C ↦ ¬ IsIntP C) := by
    rw [← compCard_isPathComponent P, compCard_split P.IsPathComponent IsIntP]
    congr 1; exact compCard_congr fun C ↦ ⟨And.right, fun hn ↦ ⟨hP_no_ext_cyc C hn, hn⟩⟩
  let mapPM : P.meanderGraph.ConnectedComponent → M.meanderGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦ M.meanderGraph.connectedComponentMk (Fin.castAdd a v))
      (fun _ _ p _ ↦ SimpleGraph.ConnectedComponent.eq.mpr (hP_to_M ⟨p⟩))
  have hmap_int : ∀ C, IsIntP C →
      IsIntM (mapPM C) ∧ (∀ C', IsIntP C' → mapPM C = mapPM C' → C = C') ∧
      (P.IsCycleComponent C ↔ M.IsCycleComponent (mapPM C)) := fun C hC ↦ by
    rcases C.nonempty_supp with ⟨u, hu⟩; have hCu := mk_eq_of_mem hu
    have hu_int : ∀ w, P.meanderGraph.Reachable u w → w.val < ℓ :=
      fun w hr ↦ hC w ((mem_supp_of_mk_eq hCu).mpr hr)
    have hmap_eq : mapPM C = M.meanderGraph.connectedComponentMk (Fin.castAdd a u) := by
      rw [← hCu]; rfl
    have hsupp_map : ∀ z, z ∈ (mapPM C).supp ↔ ∃ w ∈ C.supp, Fin.castAdd a w = z := fun z ↦ by
      rw [mem_supp_of_mk_eq hmap_eq.symm]
      refine ⟨fun hr ↦ ?_, fun ⟨w, hw, h⟩ ↦ h ▸ hP_to_M ((mem_supp_of_mk_eq hCu).mp hw)⟩
      rcases hM_int_to_P hu_int z hr with ⟨w, rfl, huw⟩
      exact ⟨w, (mem_supp_of_mk_eq hCu).mpr huw, rfl⟩
    refine ⟨fun z hz ↦ by rcases (hsupp_map z).mp hz with ⟨w, hw, rfl⟩; exact hC w hw,
      fun C' _ heq ↦ ?_, ?_⟩
    · rcases C'.nonempty_supp with ⟨u', hu'⟩; have hCu' := mk_eq_of_mem hu'
      rw [hmap_eq, show mapPM C' = M.meanderGraph.connectedComponentMk (Fin.castAdd a u') from by
        rw [← hCu']; rfl, SimpleGraph.ConnectedComponent.eq] at heq
      rcases hM_int_to_P hu_int (Fin.castAdd a u') heq with ⟨w, hw_eq, huw⟩
      rwa [← hCu, ← hCu', SimpleGraph.ConnectedComponent.eq, ← Fin.castAdd_injective k a hw_eq]
    · simp only [P.isCycleComponent_def, M.isCycleComponent_def]
      refine ⟨fun h z hz ↦ ?_, fun h w hw ↦ ?_⟩
      · rcases (hsupp_map z).mp hz with ⟨w, hw, rfl⟩
        have hw' := h w hw; rw [hM_up_cast, hM_low_lt (hC w hw)]
        exact ⟨fun e ↦ hw'.1 (Fin.castAdd_injective k a e),
          fun e ↦ hw'.2 (Fin.castAdd_injective k a e)⟩
      · have hz' := h (Fin.castAdd a w) ((hsupp_map _).mpr ⟨w, hw, rfl⟩)
        rw [hM_up_cast, hM_low_lt (hC w hw)] at hz'
        exact ⟨fun e ↦ hz'.1 (by rw [e]), fun e ↦ hz'.2 (by rw [e])⟩
  have hIntM_surj : ∀ C_M, IsIntM C_M → ∃ C_P, IsIntP C_P ∧ mapPM C_P = C_M := fun C_M hCM ↦ by
    rcases C_M.nonempty_supp with ⟨z, hz⟩; have hzl : z.val < ℓ := hCM z hz
    let v : Fin k := ⟨z.val, by omega⟩; have hzv : Fin.castAdd a v = z := Fin.ext rfl
    have hCz := mk_eq_of_mem hz
    refine ⟨P.meanderGraph.connectedComponentMk v, fun w hw ↦ ?_, ?_⟩
    · rw [mem_supp_of_mk_eq rfl] at hw
      simpa using hCM (Fin.castAdd a w)
        ((mem_supp_of_mk_eq hCz).mpr (by rw [← hzv]; exact hP_to_M hw))
    · change M.meanderGraph.connectedComponentMk (Fin.castAdd a v) = C_M; rw [hzv, hCz]
  have hInt_card : ∀ (QP : P.meanderGraph.ConnectedComponent → Prop)
      (QM : M.meanderGraph.ConnectedComponent → Prop),
      (∀ C, IsIntP C → (QP C ↔ QM (mapPM C))) →
      compCard (fun C ↦ QM C ∧ IsIntM C) = compCard (fun C ↦ QP C ∧ IsIntP C) := by
    intro QP QM hiff; symm
    refine compCard_bij mapPM (fun C hC ↦ ⟨(hiff C hC.2).mp hC.1, (hmap_int C hC.2).1⟩)
      (fun C₁ C₂ h₁ h₂ heq ↦ (hmap_int C₁ h₁.2).2.1 C₂ h₂.2 heq) fun C_M hCM ↦ ?_
    rcases hIntM_surj C_M hCM.2 with ⟨C_P, hCP, rfl⟩
    exact ⟨C_P, ⟨(hiff C_P hCP).mpr hCM.1, hCP⟩, rfl⟩
  have hInt_cyc_eq := hInt_card P.IsCycleComponent M.IsCycleComponent fun C hC ↦ (hmap_int C hC).2.2
  have hInt_path_eq := hInt_card P.IsPathComponent M.IsPathComponent fun C hC ↦ by
    simp only [P.isPathComponent_iff_not_isCycleComponent,
      M.isPathComponent_iff_not_isCycleComponent, (hmap_int C hC).2.2]
  let mapGM : G.ConnectedComponent → M.meanderGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun x ↦ M.meanderGraph.connectedComponentMk (ιExt x))
      (fun _ _ p _ ↦ SimpleGraph.ConnectedComponent.eq.mpr (hG_to_M ⟨p⟩))
  have hmapGM_not_int : ∀ D, ¬ IsIntM (mapGM D) := fun D hInt ↦ by
    rcases D.nonempty_supp with ⟨x, hx⟩
    exact absurd (hInt _ (by rw [← mk_eq_of_mem hx]; simp [mapGM])) (not_lt.mpr (hιExt_ge x))
  have hmapGM_inj : Function.Injective mapGM := fun D₁ D₂ heq ↦ by
    rcases D₁.nonempty_supp with ⟨x₁, hx₁⟩; rcases D₂.nonempty_supp with ⟨x₂, hx₂⟩
    rw [← mk_eq_of_mem hx₁, ← mk_eq_of_mem hx₂] at heq ⊢
    change M.meanderGraph.connectedComponentMk (ιExt x₁) =
      M.meanderGraph.connectedComponentMk (ιExt x₂) at heq
    rw [SimpleGraph.ConnectedComponent.eq] at heq ⊢; exact hM_to_G heq
  have hmapGM_surj : ∀ C_M, ¬ IsIntM C_M → ∃ D, mapGM D = C_M := fun C_M hnot ↦ by
    dsimp [IsIntM] at hnot; push Not at hnot; rcases hnot with ⟨z, hz, hzl⟩
    let x0 : Fin b := ⟨z.val - ℓ, by omega⟩
    have hxz : ιExt ((extToFinB hab).symm x0) = z := by
      ext; simp only [ιExt, Equiv.apply_symm_apply]; dsimp [x0]; omega
    exact ⟨G.connectedComponentMk ((extToFinB hab).symm x0),
      by simpa [mapGM, hxz, SimpleGraph.ConnectedComponent.mem_supp_iff] using hz⟩
  have hmapGM_path : ∀ D, M.IsPathComponent (mapGM D) ↔ ExtIsPath R alpha beta hab D := by
    intro D; rcases D.nonempty_supp with ⟨x₀, hx₀⟩; have hD_eq := mk_eq_of_mem hx₀
    have hmap_eq : mapGM D = M.meanderGraph.connectedComponentMk (ιExt x₀) := by rw [← hD_eq]; rfl
    have hG_supp : ∀ {x}, x ∈ D.supp → ιExt x ∈ (mapGM D).supp := fun {x} hx ↦
      (mem_supp_of_mk_eq hmap_eq.symm).mpr (hG_to_M ((mem_supp_of_mk_eq hD_eq).mp hx))
    have hno_partner : ∀ {t : Fin m} {w : Fin k},
        P.meanderGraph.Reachable (iface t) w → (P.upperArc w = w ∨ P.lowerArc w = w) →
        ((w ≠ iface t ∧ w.val < ℓ) ∨ P.upperArc (iface t) = iface t) →
        ¬ ∃ t' : Fin m, t' ≠ t ∧ (R t t' ∨ R t' t) := by
      intro t w hpt hPw_fix hw_case ⟨t', hne, hRtt'⟩
      have hRtt : R t t' := hRtt'.elim id SimpleGraph.Reachable.symm
      have hPl_t : P.lowerArc (iface t) = iface t := hP_low_ge (by simp [iface])
      have ht'_ne : iface t' ≠ iface t := fun h ↦ hne (Fin.ext (by
        have := congr_arg Fin.val h; simp [iface] at this; omega))
      have hPl' : P.lowerArc (iface t') = iface t' := hP_low_ge (by simp [iface])
      have hfz_nz : P.fixedInc (iface t') ≠ 0 := fun h ↦ by
        have : 1 ≤ P.fixedInc (iface t') := by simp [Meander.fixedInc_def, hPl']
        omega
      by_cases hPu : P.upperArc (iface t) = iface t
      · exact hfz_nz (fixedInc_eq_zero_of_two P
          (by rw [Meander.fixedInc_def, hPu, hPl_t]; dsimp only [iface]; simp) hRtt ht'_ne)
      · rcases hw_case with ⟨hwt, _⟩ | hPu'
        · have hfix_t : P.fixedInc (iface t) = 1 := by simp [Meander.fixedInc_def, hPu, hPl_t]
          rcases exists_other_endpoint P hfix_t with ⟨w₀, _, _, _, hw₀_uniq⟩
          have hww₀ : w = w₀ := by
            by_contra hne_w
            have hfw_pos : 1 ≤ P.fixedInc w := by
              rcases hPw_fix with h | h <;> simp [Meander.fixedInc_def, h]
            have := hw₀_uniq w hpt hwt hne_w; omega
          have ht'w : iface t' ≠ w₀ := fun h ↦ by
            have := congr_arg Fin.val h; rw [← hww₀] at this; simp [iface] at this; omega
          exact hfz_nz (hw₀_uniq (iface t') hRtt ht'_ne ht'w)
        · exact absurd hPu' hPu
    refine ⟨fun hP ↦ ?_, ?_⟩
    · rcases (M.isPathComponent_def _).mp hP with ⟨z, hz, hz_fix⟩
      rcases hM_to_G_inv x₀ z ((mem_supp_of_mk_eq hmap_eq.symm).mp hz) with
        ⟨y, rfl, hxy⟩ | ⟨hz_k, t, hzl, hpt, hxt⟩
      · have hyD : y ∈ D.supp := (mem_supp_of_mk_eq hD_eq).mpr hxy
        rcases hz_fix with hzu | hzl
        · refine ⟨y, hyD, Or.inr ?_⟩
          rcases y with t | j
          · rw [hιExt_inl, hM_up_cast] at hzu
            exact hno_partner (SimpleGraph.Reachable.refl _)
              (Or.inl (Fin.castAdd_injective k a hzu)) (Or.inr (Fin.castAdd_injective k a hzu))
          · rw [hM_up_inr] at hzu; exact Sum.inr.inj (hιExt_inj hzu)
        · exact ⟨y, hyD, Or.inl (by rw [hM_low_ext] at hzl; exact hιExt_inj hzl)⟩
      · let w : Fin k := ⟨z.val, hz_k⟩
        have hPw_fix : P.upperArc w = w ∨ P.lowerArc w = w := by
          rw [show z = Fin.castAdd a w from Fin.ext rfl, hM_up_cast, hM_low_lt hzl] at hz_fix
          exact hz_fix.imp (fun h ↦ Fin.castAdd_injective k a h)
            (fun h ↦ Fin.castAdd_injective k a h)
        exact ⟨Sum.inl t, (mem_supp_of_mk_eq hD_eq).mpr hxt, Or.inr (hno_partner hpt hPw_fix
          (Or.inl ⟨fun h ↦ by have := congr_arg Fin.val h; simp [iface] at this; omega, hzl⟩))⟩
    · rintro ⟨x, hx, hbx | hx_end⟩
      · exact (M.isPathComponent_def _).mpr ⟨ιExt x, hG_supp hx, Or.inr (by rw [hM_low_ext, hbx])⟩
      · have hx_supp := hG_supp hx
        rcases x with t | j
        · dsimp at hx_end
          by_cases hPu : P.upperArc (iface t) = iface t
          · exact (M.isPathComponent_def _).mpr
              ⟨ιExt (Sum.inl t), hx_supp, Or.inl (by rw [hιExt_inl, hM_up_cast, hPu])⟩
          · have hPl_t : P.lowerArc (iface t) = iface t := hP_low_ge (by simp [iface])
            have hfix_t : P.fixedInc (iface t) = 1 := by simp [Meander.fixedInc_def, hPu, hPl_t]
            rcases exists_other_endpoint P hfix_t with ⟨w, hw_reach, hwt_ne, hfw, _⟩
            have hwl : w.val < ℓ := by
              by_contra hge; push Not at hge
              let t' : Fin m := ⟨w.val - ℓ, by omega⟩
              have ht'_eq : iface t' = w := Fin.ext (by simp [iface, t']; omega)
              exact hx_end ⟨t', fun h ↦ hwt_ne (by rw [← ht'_eq, h]), Or.inl (by
                dsimp only [R]; rw [show ⟨ℓ + t'.val, _⟩ = iface t' from rfl, ht'_eq]
                exact hw_reach)⟩
            have hw_supp : Fin.castAdd a w ∈ (mapGM D).supp := by
              have htx₀ := (mem_supp_of_mk_eq hmap_eq.symm).mp hx_supp; rw [hιExt_inl] at htx₀
              exact (mem_supp_of_mk_eq hmap_eq.symm).mpr (htx₀.trans (hP_to_M hw_reach))
            have hPw : P.upperArc w = w ∨ P.lowerArc w = w := by
              by_contra hn; push Not at hn
              have : P.fixedInc w = 0 := by simp [Meander.fixedInc_def, hn.1, hn.2]
              omega
            exact (M.isPathComponent_def _).mpr ⟨Fin.castAdd a w, hw_supp,
              hPw.imp (fun h ↦ by rw [hM_up_cast, h]) (fun h ↦ by rw [hM_low_lt hwl, h])⟩
        · exact (M.isPathComponent_def _).mpr ⟨ιExt (Sum.inr j), hx_supp,
            Or.inl (by rw [hM_up_inr, hx_end])⟩
  have hExt_card : ∀ (QM : M.meanderGraph.ConnectedComponent → Prop)
      (QG : G.ConnectedComponent → Prop),
      (∀ D, QM (mapGM D) ↔ QG D) →
      compCard (fun C ↦ QM C ∧ ¬ IsIntM C) = compCard QG := by
    intro QM QG hiff; symm
    refine compCard_bij mapGM (fun D hD ↦ ⟨(hiff D).mpr hD, hmapGM_not_int D⟩)
      (fun _ _ _ _ h ↦ hmapGM_inj h) fun C_M hCM ↦ ?_
    rcases hmapGM_surj C_M hCM.2 with ⟨D, rfl⟩; exact ⟨D, (hiff D).mp hCM.1, rfl⟩
  have hExt_cyc_eq := hExt_card M.IsCycleComponent (fun D ↦ ¬ ExtIsPath R alpha beta hab D)
    fun D ↦ by
      rw [← not_iff_not, ← M.isPathComponent_iff_not_isCycleComponent, not_not]; exact hmapGM_path D
  have hExt_path_eq := hExt_card M.IsPathComponent (ExtIsPath R alpha beta hab) hmapGM_path
  refine ⟨hP_cyc_eq, ?_, hP_path_eq, ?_⟩
  · rw [← compCard_isCycleComponent M, compCard_split M.IsCycleComponent IsIntM,
      hInt_cyc_eq, hExt_cyc_eq]
  · rw [← compCard_isPathComponent M, compCard_split M.IsPathComponent IsIntM,
      hInt_path_eq, hExt_path_eq]

private lemma card_extP_eq {k₁ ℓ₁ k₂ ℓ₂ m : ℕ}
    (lam₁ : Composition k₁) (mu₁ : Composition ℓ₁) (hkm₁ : ℓ₁ + m = k₁)
    (lam₂ : Composition k₂) (mu₂ : Composition ℓ₂) (hkm₂ : ℓ₂ + m = k₂)
    (hreach : ∀ t₁ t₂ : Fin m,
      (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderGraph.Reachable
        ⟨ℓ₁ + t₁.val, by omega⟩ ⟨ℓ₁ + t₂.val, by omega⟩ ↔
      (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderGraph.Reachable
        ⟨ℓ₂ + t₁.val, by omega⟩ ⟨ℓ₂ + t₂.val, by omega⟩) :
    compCard (fun C : (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ :
        Meander k₁).meanderGraph.ConnectedComponent ↦ ¬ ∀ v ∈ C.supp, v.val < ℓ₁) =
    compCard (fun C : (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ :
        Meander k₂).meanderGraph.ConnectedComponent ↦ ¬ ∀ v ∈ C.supp, v.val < ℓ₂) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hzero : ∀ {k ℓ : ℕ} (lam : Composition k) (mu : Composition ℓ) (hkm : ℓ + 0 = k),
        compCard (fun C : (⟨lam, (mu.append (Composition.ones 0)).cast hkm⟩ :
          Meander k).meanderGraph.ConnectedComponent ↦ ¬ ∀ v ∈ C.supp, v.val < ℓ) = 0 := by
      intro k ℓ lam mu hkm
      simp only [compCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies, not_not]; intro C v _; omega
    rw [hzero lam₁ mu₁ hkm₁, hzero lam₂ mu₂ hkm₂]
  · set P₁ : Meander k₁ := ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩
    set P₂ : Meander k₂ := ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩
    have hmem : ∀ {k ℓ : ℕ} (hkm : ℓ + m = k) {P : Meander k}
        (C : P.meanderGraph.ConnectedComponent), (¬ ∀ v ∈ C.supp, v.val < ℓ) →
        ∃ t : Fin m, ⟨ℓ + t.val, by omega⟩ ∈ C.supp := fun {k ℓ} hkm {P} C hnot ↦ by
      push Not at hnot; rcases hnot with ⟨v, hv, hvl⟩
      exact ⟨⟨v.val - ℓ, by omega⟩, by rwa [show (⟨ℓ + (v.val - ℓ), by omega⟩ : Fin _) = v from
        Fin.ext (by dsimp; omega)]⟩
    let pick₁ : P₁.meanderGraph.ConnectedComponent → P₂.meanderGraph.ConnectedComponent := fun C ↦
      if h : ¬ ∀ v ∈ C.supp, v.val < ℓ₁ then
        P₂.meanderGraph.connectedComponentMk ⟨ℓ₂ + (Classical.choose (hmem hkm₁ C h)).val, by omega⟩
      else P₂.meanderGraph.connectedComponentMk ⟨0, by omega⟩
    have hpick_eq : ∀ C (h : ¬ ∀ v ∈ C.supp, v.val < ℓ₁) (t : Fin m),
        ⟨ℓ₁ + t.val, by omega⟩ ∈ C.supp →
          pick₁ C = P₂.meanderGraph.connectedComponentMk ⟨ℓ₂ + t.val, by omega⟩ := fun C h t ht ↦ by
      dsimp only [pick₁]; split_ifs; rw [SimpleGraph.ConnectedComponent.eq]
      have ht₀ := Classical.choose_spec (hmem hkm₁ C h)
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ht ht₀
      exact (hreach _ _).mp (SimpleGraph.ConnectedComponent.eq.mp (ht₀.trans ht.symm))
    refine compCard_bij pick₁ (fun C hC ↦ ?_) (fun C₁ C₂ h₁ h₂ heq ↦ ?_) (fun C₂ hC₂ ↦ ?_)
    · rcases hmem hkm₁ C hC with ⟨t, ht⟩; rw [hpick_eq C hC t ht]; push Not
      exact ⟨⟨ℓ₂ + t.val, by omega⟩, by simp, by dsimp; omega⟩
    · rcases hmem hkm₁ C₁ h₁ with ⟨t₁, ht₁⟩; rcases hmem hkm₁ C₂ h₂ with ⟨t₂, ht₂⟩
      rw [hpick_eq C₁ h₁ t₁ ht₁, hpick_eq C₂ h₂ t₂ ht₂, SimpleGraph.ConnectedComponent.eq] at heq
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ht₁ ht₂
      rw [← ht₁, ← ht₂, SimpleGraph.ConnectedComponent.eq]; exact (hreach t₁ t₂).mpr heq
    · rcases hmem hkm₂ C₂ hC₂ with ⟨t, ht⟩
      let C₁ := P₁.meanderGraph.connectedComponentMk ⟨ℓ₁ + t.val, by omega⟩
      have hC₁ : ¬ ∀ v ∈ C₁.supp, v.val < ℓ₁ := by
        push Not; exact ⟨⟨ℓ₁ + t.val, by omega⟩, by simp [C₁], by dsimp; omega⟩
      refine ⟨C₁, hC₁, ?_⟩; rw [hpick_eq C₁ hC₁ t (by simp [C₁])]
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using ht

private lemma reach_iface_eq_of_connectivityWord_eq {k₁ ℓ₁ k₂ ℓ₂ m : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega))
    (t₁ t₂ : Fin m) :
    (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderGraph.Reachable
      ⟨ℓ₁ + t₁.val, by omega⟩ ⟨ℓ₁ + t₂.val, by omega⟩ ↔
    (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderGraph.Reachable
      ⟨ℓ₂ + t₁.val, by omega⟩ ⟨ℓ₂ + t₂.val, by omega⟩ := by
  have h := (connectivityWord_eq_iff (by omega : m ≤ k₁) (by omega : m ≤ k₂)).mp hword
    ⟨m - 1 - t₁.val, by omega⟩ ⟨m - 1 - t₂.val, by omega⟩
  convert h using 2 <;> ext <;> dsimp <;> omega

private lemma reach_iface_fun_eq {k₁ ℓ₁ k₂ ℓ₂ m : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega)) :
    (fun t₁ t₂ : Fin m ↦
      (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderGraph.Reachable
        ⟨ℓ₁ + t₁.val, by omega⟩ ⟨ℓ₁ + t₂.val, by omega⟩) =
    (fun t₁ t₂ : Fin m ↦
      (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderGraph.Reachable
        ⟨ℓ₂ + t₁.val, by omega⟩ ⟨ℓ₂ + t₂.val, by omega⟩) :=
  funext fun t₁ ↦ funext fun t₂ ↦
    propext (reach_iface_eq_of_connectivityWord_eq hkm₁ hkm₂ hword t₁ t₂)

/-- Theorem 2.4, cycle count: equal `m`-connectivity words preserve
the cycle-count change upon appending any `(alpha, beta)`. -/
theorem shiftStart_cycleCount {k₁ ℓ₁ k₂ ℓ₂ m a b : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega))
    (alpha : Composition a) (beta : Composition b) (hab : a + m = b) :
    (⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ : Meander (k₁ + a)).cycleCount +
      (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).cycleCount =
    (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ : Meander (k₂ + a)).cycleCount +
      (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).cycleCount := by
  have h1 := shiftStart_side_decomp lam₁ mu₁ hkm₁ alpha beta hab
  have h2 := shiftStart_side_decomp lam₂ mu₂ hkm₂ alpha beta hab
  dsimp only at h1 h2; rw [reach_iface_fun_eq hkm₁ hkm₂ hword] at h1; omega

/-- Theorem 2.4, path count: equal `m`-connectivity words preserve
the path-count change upon appending any `(alpha, beta)`. -/
theorem shiftStart_pathCount {k₁ ℓ₁ k₂ ℓ₂ m a b : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega))
    (alpha : Composition a) (beta : Composition b) (hab : a + m = b) :
    (⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ : Meander (k₁ + a)).pathCount +
      (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).pathCount =
    (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ : Meander (k₂ + a)).pathCount +
      (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).pathCount := by
  have h1 := shiftStart_side_decomp lam₁ mu₁ hkm₁ alpha beta hab
  have h2 := shiftStart_side_decomp lam₂ mu₂ hkm₂ alpha beta hab
  have hextP := card_extP_eq lam₁ mu₁ hkm₁ lam₂ mu₂ hkm₂
    (reach_iface_eq_of_connectivityWord_eq hkm₁ hkm₂ hword)
  dsimp only at h1 h2 hextP; rw [reach_iface_fun_eq hkm₁ hkm₂ hword] at h1; omega

/-- Theorem 2.4, meander index in `ℕ`:
`\ind(\frac{\lambda_1|\alpha}{\mu_1|\beta}) + \ind(\frac{\lambda_2}{\mu_2|1^m}) =
 \ind(\frac{\lambda_2|\alpha}{\mu_2|\beta}) + \ind(\frac{\lambda_1}{\mu_1|1^m})`. -/
theorem shiftStart_meanderIndex {k₁ ℓ₁ k₂ ℓ₂ m a b : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega))
    (alpha : Composition a) (beta : Composition b) (hab : a + m = b) :
    (⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ : Meander (k₁ + a)).meanderIndex +
      (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderIndex =
    (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ : Meander (k₂ + a)).meanderIndex +
      (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderIndex := by
  have hc := shiftStart_cycleCount hkm₁ hkm₂ hword alpha beta hab
  have hp := shiftStart_pathCount hkm₁ hkm₂ hword alpha beta hab
  simp only [Meander.meanderIndex_def]; omega

/-- Theorem 2.4, meander index in `ℤ`:
`\ind(\frac{\lambda_1|\alpha}{\mu_1|\beta}) =
 \ind(\frac{\lambda_2|\alpha}{\mu_2|\beta}) + \epsilon`. -/
theorem shiftStart_meanderIndex_int {k₁ ℓ₁ k₂ ℓ₂ m a b : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega))
    (alpha : Composition a) (beta : Composition b) (hab : a + m = b) :
    ((⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ :
        Meander (k₁ + a)).meanderIndex : ℤ) =
      ((⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ :
          Meander (k₂ + a)).meanderIndex : ℤ) +
        (((⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ :
            Meander k₁).meanderIndex : ℤ) -
         ((⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ :
            Meander k₂).meanderIndex : ℤ)) := by
  have h := shiftStart_meanderIndex hkm₁ hkm₂ hword alpha beta hab; omega

/-- Verification of Example 2.5 (`lines 371–419`): `\frac{4|3}{3|3|1}` and `\frac{4}{3|1}` both
have `1`-connectivity word `[1]`, indices `2` and `1`, and appending `(alpha, beta)` satisfies
`M₁.meanderIndex + 1 = M₂.meanderIndex + 2`. -/
theorem example_2_5_verification :
    let lam₁ : Composition 7 := compOfList [4, 3] (by decide)
    let mu₁ : Composition 6 := compOfList [3, 3] (by decide)
    let lam₂ : Composition 4 := compOfList [4] (by decide)
    let mu₂ : Composition 3 := compOfList [3] (by decide)
    let P₁ : Meander 7 := ⟨lam₁, (mu₁.append (Composition.ones 1)).cast rfl⟩
    let P₂ : Meander 4 := ⟨lam₂, (mu₂.append (Composition.ones 1)).cast rfl⟩
    connectivityWord P₁ 1 (by decide) = [1] ∧
    connectivityWord P₂ 1 (by decide) = [1] ∧
    P₁.meanderIndex = 2 ∧ P₂.meanderIndex = 1 ∧
    ∀ {a b : ℕ} (alpha : Composition a) (beta : Composition b) (hab : a + 1 = b),
      (⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ : Meander (7 + a)).meanderIndex + 1 =
      (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ : Meander (4 + a)).meanderIndex +
        2 := by
  intro lam₁ mu₁ lam₂ mu₂ P₁ P₂
  have hw₁ : connectivityWord P₁ 1 (by decide) = [1] := by decide
  have hw₂ : connectivityWord P₂ 1 (by decide) = [1] := by decide
  have hi₁ : P₁.meanderIndex = 2 := by rw [Meander.meanderIndex_eq_compIndex]; decide
  have hi₂ : P₂.meanderIndex = 1 := by rw [Meander.meanderIndex_eq_compIndex]; decide
  refine ⟨hw₁, hw₂, hi₁, hi₂, fun alpha beta hab ↦ ?_⟩
  have h := shiftStart_meanderIndex (rfl : 6 + 1 = 7) (rfl : 3 + 1 = 4)
    (hw₁.trans hw₂.symm) alpha beta hab
  change _ + P₂.meanderIndex = _ + P₁.meanderIndex at h; omega

end Papers.arxiv_2512_05890
end
