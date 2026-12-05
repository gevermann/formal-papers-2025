/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Bilotta, "Growing a Modular
   Framework for Modal Systems- HOLMS: a HOL Light Library", arXiv:2506.10048 (v1),
   https://arxiv.org/abs/2506.10048v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10048.SequentCalculusDefs

/-!
# HOLMS Labelled Sequent Structural Properties: Label Renaming and Weakening

This module formalizes label substitution invariance, fresh eigenvariable construction, and
height-indexed weakening admissibility for the labelled sequent calculi from Section 1.8 of
Antonella Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`):

* **Label Renaming & Freshness**: `LSFormula.mapLabel`, injective label-renaming closure for
  `G3KDeriv`, `G3KExtDeriv`, and `G3KGLDeriv`, and `freshLabel` with `not_occurs_of_le_fresh`.
* **Weakening Admissibility (§1.8.2.2, §1.8.2.4)**: `G3cpDeriv.weak`, `G3KExtDeriv.weak`,
  `G3KDeriv.weak` (via `G3KExtDeriv.toG3K`), and `G3KGLDeriv.weak`, using height-indexed
  derivations and `Equiv.swap` to avoid eigenvariable capture.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

/-! ## Label Renaming and Fresh Eigenvariable Helpers -/

namespace LSFormula

/-- Applies a label substitution `σ : ℕ → ℕ` to an `LSFormula`. -/
def mapLabel (σ : ℕ → ℕ) : LSFormula → LSFormula
  | labelled w p => labelled (σ w) p
  | rel w x => rel (σ w) (σ x)

@[simp] theorem mapLabel_labelled (σ : ℕ → ℕ) (w : ℕ) (p : Form) :
    (labelled w p).mapLabel σ = labelled (σ w) p := rfl

@[simp] theorem mapLabel_rel (σ : ℕ → ℕ) (w x : ℕ) :
    (rel w x).mapLabel σ = rel (σ w) (σ x) := rfl

theorem occurs_mapLabel_of_inj {σ : ℕ → ℕ} (hinj : Function.Injective σ) (x : ℕ)
    {φ : LSFormula} : (φ.mapLabel σ).occurs (σ x) ↔ φ.occurs x := by
  cases φ with
  | labelled w p => simp only [mapLabel_labelled, occurs_labelled, hinj.eq_iff]
  | rel w y => simp only [mapLabel_rel, occurs_rel, hinj.eq_iff]

private theorem mapLabel_swap_of_not_occurs {x y : ℕ} {φ : LSFormula}
    (hx : ¬ φ.occurs x) (hy : ¬ φ.occurs y) :
    φ.mapLabel (Equiv.swap x y) = φ := by
  cases φ with
  | labelled u p =>
    simp only [occurs_labelled] at hx hy
    simp only [mapLabel_labelled, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm hy)]
  | rel u v =>
    simp only [occurs_rel, not_or] at hx hy
    simp only [mapLabel_rel,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hy.1),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2) (Ne.symm hy.2)]

end LSFormula

theorem not_occursInSeq_map_of_inj {σ : ℕ → ℕ} (hinj : Function.Injective σ) {x : ℕ}
    {Γ Δ : List LSFormula} (hfresh : ¬ occursInSeq x Γ Δ) :
    ¬ occursInSeq (σ x) (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) := by
  rw [occursInSeq_iff, not_or]
  constructor
  · rintro ⟨ψ, hψ, hocc⟩
    rw [List.mem_map] at hψ
    rcases hψ with ⟨φ, hφ, rfl⟩
    exact hfresh (Or.inl ⟨φ, hφ, (LSFormula.occurs_mapLabel_of_inj hinj x).mp hocc⟩)
  · rintro ⟨ψ, hψ, hocc⟩
    rw [List.mem_map] at hψ
    rcases hψ with ⟨φ, hφ, rfl⟩
    exact hfresh (Or.inr ⟨φ, hφ, (LSFormula.occurs_mapLabel_of_inj hinj x).mp hocc⟩)

/-- Computes a label strictly larger than every world label occurring in `Γ` or `Δ`. -/
def freshLabel (Γ Δ : List LSFormula) : ℕ :=
  (Γ ++ Δ).foldl
    (fun acc φ => max acc (match φ with | .labelled w _ => w + 1 | .rel w x => max w x + 1)) 0

/-- Any label `z ≥ freshLabel Γ Δ` does not occur anywhere in `Γ` or `Δ`. -/
theorem not_occurs_of_le_fresh (Γ Δ : List LSFormula) {z : ℕ}
    (hz : freshLabel Γ Δ ≤ z) : ¬ occursInSeq z Γ Δ := by
  let f : LSFormula → ℕ := fun φ =>
    match φ with | .labelled w _ => w + 1 | .rel w x => max w x + 1
  have hle : ∀ (m : List LSFormula) (k : ℕ),
      k ≤ m.foldl (fun acc ψ => max acc (f ψ)) k := by
    intro m
    induction m with
    | nil => intro k; exact le_refl k
    | cons b m ihm =>
      intro k
      exact le_trans (le_max_left _ _) (ihm _)
  have hfold : ∀ (l : List LSFormula) (n : ℕ),
      ∀ φ ∈ l, f φ ≤ l.foldl (fun acc ψ => max acc (f ψ)) n := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a l ih =>
      intro n φ hφ
      simp only [List.foldl_cons]
      rw [List.mem_cons] at hφ
      rcases hφ with rfl | hφ'
      · exact le_trans (le_max_right n (f φ)) (hle l _)
      · exact ih _ φ hφ'
  change (Γ ++ Δ).foldl (fun acc ψ => max acc (f ψ)) 0 ≤ z at hz
  rw [occursInSeq_iff, not_or]
  constructor
  · rintro ⟨φ, hφ, hocc⟩
    have hlt := le_trans (hfold (Γ ++ Δ) 0 φ (List.mem_append_left Δ hφ)) hz
    cases φ with
    | labelled w p =>
      simp only [LSFormula.occurs_labelled] at hocc
      change w + 1 ≤ z at hlt
      omega
    | rel w y =>
      simp only [LSFormula.occurs_rel] at hocc
      change max w y + 1 ≤ z at hlt
      omega
  · rintro ⟨ψ, hψ, hocc⟩
    have hlt := le_trans (hfold (Γ ++ Δ) 0 ψ (List.mem_append_right Γ hψ)) hz
    cases ψ with
    | labelled w p =>
      simp only [LSFormula.occurs_labelled] at hocc
      change w + 1 ≤ z at hlt
      omega
    | rel w y =>
      simp only [LSFormula.occurs_rel] at hocc
      change max w y + 1 ≤ z at hlt
      omega

private theorem not_occursInSeq_append_left {z : ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : List LSFormula}
    (h : ¬ occursInSeq z (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)) : ¬ occursInSeq z Γ₁ Δ₁ := by
  rw [occursInSeq_iff] at h ⊢
  rintro (⟨φ, hφ, ho⟩ | ⟨ψ, hψ, ho⟩)
  · exact h (Or.inl ⟨φ, List.mem_append_left Γ₂ hφ, ho⟩)
  · exact h (Or.inr ⟨ψ, List.mem_append_left Δ₂ hψ, ho⟩)

private theorem not_occursInSeq_append_right {z : ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : List LSFormula}
    (h : ¬ occursInSeq z (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)) : ¬ occursInSeq z Γ₂ Δ₂ := by
  rw [occursInSeq_iff] at h ⊢
  rintro (⟨φ, hφ, ho⟩ | ⟨ψ, hψ, ho⟩)
  · exact h (Or.inl ⟨φ, List.mem_append_right Γ₁ hφ, ho⟩)
  · exact h (Or.inr ⟨ψ, List.mem_append_right Δ₁ hψ, ho⟩)

private theorem list_map_eq_self {α : Type*} {f : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a List.mem_cons_self,
      list_map_eq_self (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem map_swap_eq_self {x y : ℕ} {Γ Δ : List LSFormula}
    (hx : ¬ occursInSeq x Γ Δ) (hy : ¬ occursInSeq y Γ Δ) :
    Γ.map (LSFormula.mapLabel (Equiv.swap x y)) = Γ ∧
      Δ.map (LSFormula.mapLabel (Equiv.swap x y)) = Δ := by
  refine ⟨list_map_eq_self fun φ hφ => ?_, list_map_eq_self fun ψ hψ => ?_⟩
  · exact LSFormula.mapLabel_swap_of_not_occurs
      (fun hc => hx (Or.inl ⟨φ, hφ, hc⟩)) (fun hc => hy (Or.inl ⟨φ, hφ, hc⟩))
  · exact LSFormula.mapLabel_swap_of_not_occurs
      (fun hc => hx (Or.inr ⟨ψ, hψ, hc⟩)) (fun hc => hy (Or.inr ⟨ψ, hψ, hc⟩))

private theorem subset_cons {α : Type*} {L₁ L₂ : List α} (a : α) (h : ∀ x ∈ L₁, x ∈ L₂) :
    ∀ x ∈ a :: L₁, x ∈ a :: L₂ := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem a (h x hx')

private theorem subset_cons2 {α : Type*} {L₁ L₂ : List α} (a b : α) (h : ∀ x ∈ L₁, x ∈ L₂) :
    ∀ x ∈ a :: b :: L₁, x ∈ a :: b :: L₂ :=
  subset_cons a (subset_cons b h)

/-- Injective label renaming preserves derivability in `G3KExtDeriv`. -/
theorem G3KExtDeriv.mapLabel {rules : G3Rule → Prop} {σ : ℕ → ℕ}
    (hinj : Function.Injective σ) {Γ Δ : List LSFormula} (hd : G3KExtDeriv rules Γ Δ) :
    G3KExtDeriv rules (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) := by
  induction hd with
  | ax w a hL hR =>
    exact .ax (σ w) a (List.mem_map.mpr ⟨_, hL, rfl⟩) (List.mem_map.mpr ⟨_, hR, rfl⟩)
  | botL w h => exact .botL (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | topR w h => exact .topR (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | negL w A h _ ih => exact .negL (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | negR w A h _ ih => exact .negR (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andL w A B h _ ih => exact .andL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andR w A B h _ _ ih1 ih2 => exact .andR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orR w A B h _ ih => exact .orR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | impL w A B h _ _ ih1 ih2 => exact .impL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | impR w A B h _ ih => exact .impR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | boxL w x A hr hb _ ih =>
    exact .boxL (σ w) (σ x) A (List.mem_map.mpr ⟨_, hr, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) ih
  | boxR w x A hmem hfresh _ ih =>
    exact .boxR (σ w) (σ x) A (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      (not_occursInSeq_map_of_inj hinj hfresh) ih
  | ser w y hr hne hfresh _ ih =>
    exact .ser (σ w) (σ y) hr (fun h => hne (hinj h)) (not_occursInSeq_map_of_inj hinj hfresh) ih
  | refl w hr _ ih => exact .refl (σ w) hr ih
  | trans w x z hr h1 h2 _ ih =>
    exact .trans (σ w) (σ x) (σ z) hr (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) ih
  | sym w x hr h1 _ ih => exact .sym (σ w) (σ x) hr (List.mem_map.mpr ⟨_, h1, rfl⟩) ih
  | eucl w x y hr h1 h2 _ ih =>
    exact .eucl (σ w) (σ x) (σ y) hr (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) ih

/-- Injective label renaming preserves derivability in `G3KDeriv`. -/
theorem G3KDeriv.mapLabel {σ : ℕ → ℕ} (hinj : Function.Injective σ) {Γ Δ : List LSFormula}
    (hd : G3KDeriv Γ Δ) :
    G3KDeriv (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) := by
  induction hd with
  | ax w a hL hR =>
    exact .ax (σ w) a (List.mem_map.mpr ⟨_, hL, rfl⟩) (List.mem_map.mpr ⟨_, hR, rfl⟩)
  | botL w h => exact .botL (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | topR w h => exact .topR (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | negL w A h _ ih => exact .negL (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | negR w A h _ ih => exact .negR (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andL w A B h _ ih => exact .andL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andR w A B h _ _ ih1 ih2 => exact .andR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orR w A B h _ ih => exact .orR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | impL w A B h _ _ ih1 ih2 => exact .impL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | impR w A B h _ ih => exact .impR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | boxL w x A hr hb _ ih =>
    exact .boxL (σ w) (σ x) A (List.mem_map.mpr ⟨_, hr, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) ih
  | boxR w x A hmem hfresh _ ih =>
    exact .boxR (σ w) (σ x) A (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      (not_occursInSeq_map_of_inj hinj hfresh) ih

/-- Injective label renaming preserves derivability in `G3KGLDeriv`. -/
theorem G3KGLDeriv.mapLabel {σ : ℕ → ℕ} (hinj : Function.Injective σ) {Γ Δ : List LSFormula}
    (hd : G3KGLDeriv Γ Δ) :
    G3KGLDeriv (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) := by
  induction hd with
  | ax w a hL hR =>
    exact .ax (σ w) a (List.mem_map.mpr ⟨_, hL, rfl⟩) (List.mem_map.mpr ⟨_, hR, rfl⟩)
  | botL w h => exact .botL (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | topR w h => exact .topR (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | negL w A h _ ih => exact .negL (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | negR w A h _ ih => exact .negR (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andL w A B h _ ih => exact .andL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andR w A B h _ _ ih1 ih2 => exact .andR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orR w A B h _ ih => exact .orR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | impL w A B h _ _ ih1 ih2 => exact .impL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | impR w A B h _ ih => exact .impR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | boxL w x A hr hb _ ih =>
    exact .boxL (σ w) (σ x) A (List.mem_map.mpr ⟨_, hr, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) ih
  | boxRLob w x A hmem hfresh _ ih =>
    exact .boxRLob (σ w) (σ x) A (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      (not_occursInSeq_map_of_inj hinj hfresh) ih
  | trans w x z h1 h2 _ ih =>
    exact .trans (σ w) (σ x) (σ z) (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) ih
  | irref w h => exact .irref (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)

/-- Exact conversion from `G3KExtDeriv G3KRules` back to `G3KDeriv`. -/
theorem G3KExtDeriv.toG3K {Γ Δ : List LSFormula} (hd : G3KExtDeriv G3KRules Γ Δ) :
    G3KDeriv Γ Δ := by
  induction hd with
  | ax w a hL hR => exact .ax w a hL hR
  | botL w h => exact .botL w h
  | topR w h => exact .topR w h
  | negL w A h _ ih => exact .negL w A h ih
  | negR w A h _ ih => exact .negR w A h ih
  | andL w A B h _ ih => exact .andL w A B h ih
  | andR w A B h _ _ ih1 ih2 => exact .andR w A B h ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL w A B h ih1 ih2
  | orR w A B h _ ih => exact .orR w A B h ih
  | impL w A B h _ _ ih1 ih2 => exact .impL w A B h ih1 ih2
  | impR w A B h _ ih => exact .impR w A B h ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL w A B h ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR w A B h ih1 ih2
  | boxL w x A hr hb _ ih => exact .boxL w x A hr hb ih
  | boxR w x A hmem hfresh _ ih => exact .boxR w x A hmem hfresh ih
  | ser _ _ hr => exact absurd hr (Set.notMem_empty _)
  | refl _ hr => exact absurd hr (Set.notMem_empty _)
  | trans _ _ _ hr => exact absurd hr (Set.notMem_empty _)
  | sym _ _ hr => exact absurd hr (Set.notMem_empty _)
  | eucl _ _ _ hr => exact absurd hr (Set.notMem_empty _)

/-! ## Height-Indexed Weakening Admissibility (`G3cp`, `G3K*`, `G3K`, `G3KGL`) -/

/-- Admissibility of weakening for propositional labelled calculus `G3cpDeriv`. -/
theorem G3cpDeriv.weak {Γ Γ' Δ Δ' : List LSFormula} (hd : G3cpDeriv Γ Δ)
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') : G3cpDeriv Γ' Δ' := by
  induction hd generalizing Γ' Δ' with
  | ax w a hl hr => exact .ax w a (hL _ hl) (hR _ hr)
  | botL w h => exact .botL w (hL _ h)
  | topR w h => exact .topR w (hR _ h)
  | negL w A h _ ih => exact .negL w A (hL _ h) (ih hL (subset_cons _ hR))
  | negR w A h _ ih => exact .negR w A (hR _ h) (ih (subset_cons _ hL) hR)
  | andL w A B h _ ih => exact .andL w A B (hL _ h) (ih (subset_cons2 _ _ hL) hR)
  | andR w A B h _ _ ih1 ih2 =>
    exact .andR w A B (hR _ h) (ih1 hL (subset_cons _ hR)) (ih2 hL (subset_cons _ hR))
  | orL w A B h _ _ ih1 ih2 =>
    exact .orL w A B (hL _ h) (ih1 (subset_cons _ hL) hR) (ih2 (subset_cons _ hL) hR)
  | orR w A B h _ ih => exact .orR w A B (hR _ h) (ih hL (subset_cons2 _ _ hR))
  | impL w A B h _ _ ih1 ih2 =>
    exact .impL w A B (hL _ h) (ih1 hL (subset_cons _ hR)) (ih2 (subset_cons _ hL) hR)
  | impR w A B h _ ih =>
    exact .impR w A B (hR _ h) (ih (subset_cons _ hL) (subset_cons _ hR))
  | iffL w A B h _ _ ih1 ih2 =>
    exact .iffL w A B (hL _ h) (ih1 (subset_cons2 _ _ hL) hR) (ih2 hL (subset_cons2 _ _ hR))
  | iffR w A B h _ _ ih1 ih2 =>
    exact .iffR w A B (hR _ h) (ih1 (subset_cons _ hL) (subset_cons _ hR))
      (ih2 (subset_cons _ hL) (subset_cons _ hR))

/-- Height-indexed labelled sequent derivation relation for `G3KExtDeriv`, used for
height-preserving label substitution, weakening, and cut elimination. -/
inductive G3KExtDerivH (rules : G3Rule → Prop) :
    ℕ → List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) :
      G3KExtDerivH rules 0 Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3KExtDerivH rules 0 Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3KExtDerivH rules 0 Γ Δ
  | negL {n : ℕ} (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3KExtDerivH rules n Γ (.labelled w A :: Δ) → G3KExtDerivH rules (n + 1) Γ Δ
  | negR {n : ℕ} (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3KExtDerivH rules n (.labelled w A :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ
  | andL {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3KExtDerivH rules n (.labelled w A :: .labelled w B :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ
  | andR {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.and A B) ∈ Δ) :
      G3KExtDerivH rules n₁ Γ (.labelled w A :: Δ) →
      G3KExtDerivH rules n₂ Γ (.labelled w B :: Δ) →
      G3KExtDerivH rules (max n₁ n₂ + 1) Γ Δ
  | orL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3KExtDerivH rules n₁ (.labelled w A :: Γ) Δ →
      G3KExtDerivH rules n₂ (.labelled w B :: Γ) Δ →
      G3KExtDerivH rules (max n₁ n₂ + 1) Γ Δ
  | orR {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3KExtDerivH rules n Γ (.labelled w A :: .labelled w B :: Δ) → G3KExtDerivH rules (n + 1) Γ Δ
  | impL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.imp A B) ∈ Γ) :
      G3KExtDerivH rules n₁ Γ (.labelled w A :: Δ) →
      G3KExtDerivH rules n₂ (.labelled w B :: Γ) Δ →
      G3KExtDerivH rules (max n₁ n₂ + 1) Γ Δ
  | impR {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3KExtDerivH rules n (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KExtDerivH rules (n + 1) Γ Δ
  | iffL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.iff A B) ∈ Γ) :
      G3KExtDerivH rules n₁ (.labelled w A :: .labelled w B :: Γ) Δ →
      G3KExtDerivH rules n₂ Γ (.labelled w A :: .labelled w B :: Δ) →
      G3KExtDerivH rules (max n₁ n₂ + 1) Γ Δ
  | iffR {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.iff A B) ∈ Δ) :
      G3KExtDerivH rules n₁ (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KExtDerivH rules n₂ (.labelled w B :: Γ) (.labelled w A :: Δ) →
      G3KExtDerivH rules (max n₁ n₂ + 1) Γ Δ
  | boxL {n : ℕ} (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hr : .rel w x ∈ Γ) (hb : .labelled w (.box A) ∈ Γ) :
      G3KExtDerivH rules n (.labelled x A :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ
  | boxR {n : ℕ} (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hmem : .labelled w (.box A) ∈ Δ) (hfresh : ¬ occursInSeq x Γ Δ) :
      G3KExtDerivH rules n (.rel w x :: Γ) (.labelled x A :: Δ) → G3KExtDerivH rules (n + 1) Γ Δ
  | ser {n : ℕ} (w y : ℕ) {Γ Δ : List LSFormula}
      (hr : rules .ser) (hne : y ≠ w) (hfresh : ¬ occursInSeq y Γ Δ) :
      G3KExtDerivH rules n (.rel w y :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ
  | refl {n : ℕ} (w : ℕ) {Γ Δ : List LSFormula} (hr : rules .refl) :
      G3KExtDerivH rules n (.rel w w :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ
  | trans {n : ℕ} (w x z : ℕ) {Γ Δ : List LSFormula}
      (hr : rules .trans) (h1 : .rel w x ∈ Γ) (h2 : .rel x z ∈ Γ) :
      G3KExtDerivH rules n (.rel w z :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ
  | sym {n : ℕ} (w x : ℕ) {Γ Δ : List LSFormula} (hr : rules .sym) (h1 : .rel w x ∈ Γ) :
      G3KExtDerivH rules n (.rel x w :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ
  | eucl {n : ℕ} (w x y : ℕ) {Γ Δ : List LSFormula}
      (hr : rules .eucl) (h1 : .rel w x ∈ Γ) (h2 : .rel w y ∈ Γ) :
      G3KExtDerivH rules n (.rel y x :: Γ) Δ → G3KExtDerivH rules (n + 1) Γ Δ

/-- Every `G3KExtDeriv` derivation admits a finite derivation height `n`. -/
theorem g3KExt_exists_height {rules : G3Rule → Prop} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ Δ) : ∃ n, G3KExtDerivH rules n Γ Δ := by
  induction hd with
  | ax w a hL hR => exact ⟨0, .ax w a hL hR⟩
  | botL w h => exact ⟨0, .botL w h⟩
  | topR w h => exact ⟨0, .topR w h⟩
  | negL w A h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .negL w A h d⟩
  | negR w A h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .negR w A h d⟩
  | andL w A B h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .andL w A B h d⟩
  | andR w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .andR w A B h d₁ d₂⟩
  | orL w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .orL w A B h d₁ d₂⟩
  | orR w A B h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .orR w A B h d⟩
  | impL w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .impL w A B h d₁ d₂⟩
  | impR w A B h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .impR w A B h d⟩
  | iffL w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .iffL w A B h d₁ d₂⟩
  | iffR w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .iffR w A B h d₁ d₂⟩
  | boxL w x A hr hb _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .boxL w x A hr hb d⟩
  | boxR w x A hm hf _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .boxR w x A hm hf d⟩
  | ser w y hr hne hf _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .ser w y hr hne hf d⟩
  | refl w hr _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .refl w hr d⟩
  | trans w x z hr h1 h2 _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .trans w x z hr h1 h2 d⟩
  | sym w x hr h1 _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .sym w x hr h1 d⟩
  | eucl w x y hr h1 h2 _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .eucl w x y hr h1 h2 d⟩

private theorem g3KExtH_mapLabel {rules : G3Rule → Prop} {σ : ℕ → ℕ}
    (hinj : Function.Injective σ) {n : ℕ} {Γ Δ : List LSFormula} (hd : G3KExtDerivH rules n Γ Δ) :
    G3KExtDerivH rules n (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) := by
  induction hd with
  | ax w a hL hR =>
    exact .ax (σ w) a (List.mem_map.mpr ⟨_, hL, rfl⟩) (List.mem_map.mpr ⟨_, hR, rfl⟩)
  | botL w h => exact .botL (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | topR w h => exact .topR (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | negL w A h _ ih => exact .negL (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | negR w A h _ ih => exact .negR (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andL w A B h _ ih => exact .andL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andR w A B h _ _ ih1 ih2 => exact .andR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orR w A B h _ ih => exact .orR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | impL w A B h _ _ ih1 ih2 => exact .impL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | impR w A B h _ ih => exact .impR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | boxL w x A hr hb _ ih =>
    exact .boxL (σ w) (σ x) A (List.mem_map.mpr ⟨_, hr, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) ih
  | boxR w x A hm hf _ ih =>
    exact .boxR (σ w) (σ x) A (List.mem_map.mpr ⟨_, hm, rfl⟩)
      (not_occursInSeq_map_of_inj hinj hf) ih
  | ser w y hr hne hf _ ih =>
    exact .ser (σ w) (σ y) hr (fun h => hne (hinj h)) (not_occursInSeq_map_of_inj hinj hf) ih
  | refl w hr _ ih => exact .refl (σ w) hr ih
  | trans w x z hr h1 h2 _ ih =>
    exact .trans (σ w) (σ x) (σ z) hr (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) ih
  | sym w x hr h1 _ ih => exact .sym (σ w) (σ x) hr (List.mem_map.mpr ⟨_, h1, rfl⟩) ih
  | eucl w x y hr h1 h2 _ ih =>
    exact .eucl (σ w) (σ x) (σ y) hr (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) ih

private theorem g3KExt_weakH {rules : G3Rule → Prop} :
    ∀ (n : ℕ) (Γ Γ' Δ Δ' : List LSFormula), G3KExtDerivH rules n Γ Δ →
      (∀ φ ∈ Γ, φ ∈ Γ') → (∀ ψ ∈ Δ, ψ ∈ Δ') → G3KExtDeriv rules Γ' Δ' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ Γ' Δ Δ' hd hL hR
    cases hd with
    | ax w a hl hr => exact .ax w a (hL _ hl) (hR _ hr)
    | botL w h => exact .botL w (hL _ h)
    | topR w h => exact .topR w (hR _ h)
    | negL w A h d =>
      exact .negL w A (hL _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d hL (subset_cons _ hR))
    | negR w A h d =>
      exact .negR w A (hR _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | andL w A B h d =>
      exact .andL w A B (hL _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons2 _ _ hL) hR)
    | andR w A B h d₁ d₂ =>
      exact .andR w A B (hR _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ hL (subset_cons _ hR))
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ hL (subset_cons _ hR))
    | orL w A B h d₁ d₂ =>
      exact .orL w A B (hL _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ (subset_cons _ hL) hR)
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ (subset_cons _ hL) hR)
    | orR w A B h d =>
      exact .orR w A B (hR _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d hL (subset_cons2 _ _ hR))
    | impL w A B h d₁ d₂ =>
      exact .impL w A B (hL _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ hL (subset_cons _ hR))
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ (subset_cons _ hL) hR)
    | impR w A B h d =>
      exact .impR w A B (hR _ h)
        (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) (subset_cons _ hR))
    | iffL w A B h d₁ d₂ =>
      exact .iffL w A B (hL _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ (subset_cons2 _ _ hL) hR)
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ hL (subset_cons2 _ _ hR))
    | iffR w A B h d₁ d₂ =>
      exact .iffR w A B (hR _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁
          (subset_cons _ hL) (subset_cons _ hR))
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂
          (subset_cons _ hL) (subset_cons _ hR))
    | boxL w x A hr hb d =>
      exact .boxL w x A (hL _ hr) (hL _ hb)
        (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | boxR w x A hmem hfresh d =>
      let y := max (freshLabel (Γ ++ Γ') (Δ ++ Δ')) (w + 1)
      have hy_all : ¬ occursInSeq y (Γ ++ Γ') (Δ ++ Δ') :=
        not_occurs_of_le_fresh (Γ ++ Γ') (Δ ++ Δ') (le_max_left _ _)
      have hy_orig : ¬ occursInSeq y Γ Δ := not_occursInSeq_append_left hy_all
      have hy_new : ¬ occursInSeq y Γ' Δ' := not_occursInSeq_append_right hy_all
      have hx_w : x ≠ w := fun h => hfresh (Or.inr ⟨.labelled w (.box A), hmem, h⟩)
      have hy_w : y ≠ w := by omega
      have hd' := g3KExtH_mapLabel (Equiv.swap x y).injective d
      obtain ⟨hΓ, hΔ⟩ := map_swap_eq_self hfresh hy_orig
      simp only [List.map_cons, LSFormula.mapLabel_rel, LSFormula.mapLabel_labelled,
        Equiv.swap_apply_of_ne_of_ne hx_w.symm hy_w.symm, Equiv.swap_apply_left, hΓ, hΔ] at hd'
      exact .boxR w y A (hR _ hmem) hy_new
        (ih _ (Nat.lt_succ_self _) _ _ _ _ hd' (subset_cons _ hL) (subset_cons _ hR))
    | ser w x hr hne hfresh d =>
      let y := max (freshLabel (Γ ++ Γ') (Δ ++ Δ')) (w + 1)
      have hy_all : ¬ occursInSeq y (Γ ++ Γ') (Δ ++ Δ') :=
        not_occurs_of_le_fresh (Γ ++ Γ') (Δ ++ Δ') (le_max_left _ _)
      have hy_orig : ¬ occursInSeq y Γ Δ := not_occursInSeq_append_left hy_all
      have hy_new : ¬ occursInSeq y Γ' Δ' := not_occursInSeq_append_right hy_all
      have hy_w : y ≠ w := by omega
      have hd' := g3KExtH_mapLabel (Equiv.swap x y).injective d
      obtain ⟨hΓ, hΔ⟩ := map_swap_eq_self hfresh hy_orig
      simp only [List.map_cons, LSFormula.mapLabel_rel,
        Equiv.swap_apply_of_ne_of_ne hne.symm hy_w.symm, Equiv.swap_apply_left, hΓ, hΔ] at hd'
      exact .ser w y hr hy_w hy_new (ih _ (Nat.lt_succ_self _) _ _ _ _ hd' (subset_cons _ hL) hR)
    | refl w hr d =>
      exact .refl w hr (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | trans w x z hr h1 h2 d =>
      exact .trans w x z hr (hL _ h1) (hL _ h2)
        (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | sym w x hr h1 d =>
      exact .sym w x hr (hL _ h1) (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | eucl w x y hr h1 h2 d =>
      exact .eucl w x y hr (hL _ h1) (hL _ h2)
        (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)

/-- Weakening from a height-indexed `G3KExtDerivH` derivation into `G3KExtDeriv`. -/
theorem G3KExtDerivH.weak {rules : G3Rule → Prop} {n : ℕ} {Γ Γ' Δ Δ' : List LSFormula}
    (hd : G3KExtDerivH rules n Γ Δ) (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') :
    G3KExtDeriv rules Γ' Δ' :=
  g3KExt_weakH n Γ Γ' Δ Δ' hd hL hR

/-- Admissibility of weakening/subsumption for `G3KExtDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem G3KExtDeriv.weak {rules : G3Rule → Prop} {Γ Γ' Δ Δ' : List LSFormula}
    (hd : G3KExtDeriv rules Γ Δ) (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') :
    G3KExtDeriv rules Γ' Δ' :=
  let ⟨_, hdn⟩ := g3KExt_exists_height hd
  hdn.weak hL hR

/-- Admissibility of weakening/subsumption for `G3KDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem G3KDeriv.weak {Γ Γ' Δ Δ' : List LSFormula} (hd : G3KDeriv Γ Δ)
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') : G3KDeriv Γ' Δ' :=
  (hd.toExt.weak hL hR).toG3K

private inductive G3KGLDerivH : ℕ → List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3KGLDerivH 0 Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3KGLDerivH 0 Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3KGLDerivH 0 Γ Δ
  | negL {n : ℕ} (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3KGLDerivH n Γ (.labelled w A :: Δ) → G3KGLDerivH (n + 1) Γ Δ
  | negR {n : ℕ} (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3KGLDerivH n (.labelled w A :: Γ) Δ → G3KGLDerivH (n + 1) Γ Δ
  | andL {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3KGLDerivH n (.labelled w A :: .labelled w B :: Γ) Δ → G3KGLDerivH (n + 1) Γ Δ
  | andR {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.and A B) ∈ Δ) :
      G3KGLDerivH n₁ Γ (.labelled w A :: Δ) →
      G3KGLDerivH n₂ Γ (.labelled w B :: Δ) →
      G3KGLDerivH (max n₁ n₂ + 1) Γ Δ
  | orL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3KGLDerivH n₁ (.labelled w A :: Γ) Δ →
      G3KGLDerivH n₂ (.labelled w B :: Γ) Δ →
      G3KGLDerivH (max n₁ n₂ + 1) Γ Δ
  | orR {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3KGLDerivH n Γ (.labelled w A :: .labelled w B :: Δ) → G3KGLDerivH (n + 1) Γ Δ
  | impL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.imp A B) ∈ Γ) :
      G3KGLDerivH n₁ Γ (.labelled w A :: Δ) →
      G3KGLDerivH n₂ (.labelled w B :: Γ) Δ →
      G3KGLDerivH (max n₁ n₂ + 1) Γ Δ
  | impR {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3KGLDerivH n (.labelled w A :: Γ) (.labelled w B :: Δ) → G3KGLDerivH (n + 1) Γ Δ
  | iffL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.iff A B) ∈ Γ) :
      G3KGLDerivH n₁ (.labelled w A :: .labelled w B :: Γ) Δ →
      G3KGLDerivH n₂ Γ (.labelled w A :: .labelled w B :: Δ) →
      G3KGLDerivH (max n₁ n₂ + 1) Γ Δ
  | iffR {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.iff A B) ∈ Δ) :
      G3KGLDerivH n₁ (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KGLDerivH n₂ (.labelled w B :: Γ) (.labelled w A :: Δ) →
      G3KGLDerivH (max n₁ n₂ + 1) Γ Δ
  | boxL {n : ℕ} (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hr : .rel w x ∈ Γ) (hb : .labelled w (.box A) ∈ Γ) :
      G3KGLDerivH n (.labelled x A :: Γ) Δ → G3KGLDerivH (n + 1) Γ Δ
  | boxRLob {n : ℕ} (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hmem : .labelled w (.box A) ∈ Δ) (hfresh : ¬ occursInSeq x Γ Δ) :
      G3KGLDerivH n (.rel w x :: .labelled x (.box A) :: Γ) (.labelled x A :: Δ) →
      G3KGLDerivH (n + 1) Γ Δ
  | trans {n : ℕ} (w x z : ℕ) {Γ Δ : List LSFormula}
      (h1 : .rel w x ∈ Γ) (h2 : .rel x z ∈ Γ) :
      G3KGLDerivH n (.rel w z :: Γ) Δ → G3KGLDerivH (n + 1) Γ Δ
  | irref (w : ℕ) {Γ Δ : List LSFormula} (h : .rel w w ∈ Γ) : G3KGLDerivH 0 Γ Δ

private theorem g3KGL_exists_height {Γ Δ : List LSFormula} (hd : G3KGLDeriv Γ Δ) :
    ∃ n, G3KGLDerivH n Γ Δ := by
  induction hd with
  | ax w a hL hR => exact ⟨0, .ax w a hL hR⟩
  | botL w h => exact ⟨0, .botL w h⟩
  | topR w h => exact ⟨0, .topR w h⟩
  | negL w A h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .negL w A h d⟩
  | negR w A h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .negR w A h d⟩
  | andL w A B h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .andL w A B h d⟩
  | andR w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .andR w A B h d₁ d₂⟩
  | orL w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .orL w A B h d₁ d₂⟩
  | orR w A B h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .orR w A B h d⟩
  | impL w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .impL w A B h d₁ d₂⟩
  | impR w A B h _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .impR w A B h d⟩
  | iffL w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .iffL w A B h d₁ d₂⟩
  | iffR w A B h _ _ ih1 ih2 =>
    let ⟨n₁, d₁⟩ := ih1; let ⟨n₂, d₂⟩ := ih2; exact ⟨max n₁ n₂ + 1, .iffR w A B h d₁ d₂⟩
  | boxL w x A hr hb _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .boxL w x A hr hb d⟩
  | boxRLob w x A hm hf _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .boxRLob w x A hm hf d⟩
  | trans w x z h1 h2 _ ih => let ⟨n, d⟩ := ih; exact ⟨n + 1, .trans w x z h1 h2 d⟩
  | irref w h => exact ⟨0, .irref w h⟩

private theorem g3KGLH_mapLabel {σ : ℕ → ℕ} (hinj : Function.Injective σ) {n : ℕ}
    {Γ Δ : List LSFormula} (hd : G3KGLDerivH n Γ Δ) :
    G3KGLDerivH n (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) := by
  induction hd with
  | ax w a hL hR =>
    exact .ax (σ w) a (List.mem_map.mpr ⟨_, hL, rfl⟩) (List.mem_map.mpr ⟨_, hR, rfl⟩)
  | botL w h => exact .botL (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | topR w h => exact .topR (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | negL w A h _ ih => exact .negL (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | negR w A h _ ih => exact .negR (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andL w A B h _ ih => exact .andL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | andR w A B h _ _ ih1 ih2 => exact .andR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | orR w A B h _ ih => exact .orR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | impL w A B h _ _ ih1 ih2 => exact .impL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | impR w A B h _ ih => exact .impR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) ih1 ih2
  | boxL w x A hr hb _ ih =>
    exact .boxL (σ w) (σ x) A (List.mem_map.mpr ⟨_, hr, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) ih
  | boxRLob w x A hm hf _ ih =>
    exact .boxRLob (σ w) (σ x) A (List.mem_map.mpr ⟨_, hm, rfl⟩)
      (not_occursInSeq_map_of_inj hinj hf) ih
  | trans w x z h1 h2 _ ih =>
    exact .trans (σ w) (σ x) (σ z) (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) ih
  | irref w h => exact .irref (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)

private theorem g3KGL_weakH :
    ∀ (n : ℕ) (Γ Γ' Δ Δ' : List LSFormula), G3KGLDerivH n Γ Δ →
      (∀ φ ∈ Γ, φ ∈ Γ') → (∀ ψ ∈ Δ, ψ ∈ Δ') → G3KGLDeriv Γ' Δ' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ Γ' Δ Δ' hd hL hR
    cases hd with
    | ax w a hl hr => exact .ax w a (hL _ hl) (hR _ hr)
    | botL w h => exact .botL w (hL _ h)
    | topR w h => exact .topR w (hR _ h)
    | negL w A h d =>
      exact .negL w A (hL _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d hL (subset_cons _ hR))
    | negR w A h d =>
      exact .negR w A (hR _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | andL w A B h d =>
      exact .andL w A B (hL _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons2 _ _ hL) hR)
    | andR w A B h d₁ d₂ =>
      exact .andR w A B (hR _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ hL (subset_cons _ hR))
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ hL (subset_cons _ hR))
    | orL w A B h d₁ d₂ =>
      exact .orL w A B (hL _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ (subset_cons _ hL) hR)
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ (subset_cons _ hL) hR)
    | orR w A B h d =>
      exact .orR w A B (hR _ h) (ih _ (Nat.lt_succ_self _) _ _ _ _ d hL (subset_cons2 _ _ hR))
    | impL w A B h d₁ d₂ =>
      exact .impL w A B (hL _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ hL (subset_cons _ hR))
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ (subset_cons _ hL) hR)
    | impR w A B h d =>
      exact .impR w A B (hR _ h)
        (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) (subset_cons _ hR))
    | iffL w A B h d₁ d₂ =>
      exact .iffL w A B (hL _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁ (subset_cons2 _ _ hL) hR)
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂ hL (subset_cons2 _ _ hR))
    | iffR w A B h d₁ d₂ =>
      exact .iffR w A B (hR _ h)
        (ih _ (Nat.lt_succ_of_le (le_max_left _ _)) _ _ _ _ d₁
          (subset_cons _ hL) (subset_cons _ hR))
        (ih _ (Nat.lt_succ_of_le (le_max_right _ _)) _ _ _ _ d₂
          (subset_cons _ hL) (subset_cons _ hR))
    | boxL w x A hr hb d =>
      exact .boxL w x A (hL _ hr) (hL _ hb)
        (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | boxRLob w x A hmem hfresh d =>
      let y := max (freshLabel (Γ ++ Γ') (Δ ++ Δ')) (w + 1)
      have hy_all : ¬ occursInSeq y (Γ ++ Γ') (Δ ++ Δ') :=
        not_occurs_of_le_fresh (Γ ++ Γ') (Δ ++ Δ') (le_max_left _ _)
      have hy_orig : ¬ occursInSeq y Γ Δ := not_occursInSeq_append_left hy_all
      have hy_new : ¬ occursInSeq y Γ' Δ' := not_occursInSeq_append_right hy_all
      have hx_w : x ≠ w := fun h => hfresh (Or.inr ⟨.labelled w (.box A), hmem, h⟩)
      have hy_w : y ≠ w := by omega
      have hd' := g3KGLH_mapLabel (Equiv.swap x y).injective d
      obtain ⟨hΓ, hΔ⟩ := map_swap_eq_self hfresh hy_orig
      simp only [List.map_cons, LSFormula.mapLabel_rel, LSFormula.mapLabel_labelled,
        Equiv.swap_apply_of_ne_of_ne hx_w.symm hy_w.symm, Equiv.swap_apply_left, hΓ, hΔ] at hd'
      exact .boxRLob w y A (hR _ hmem) hy_new
        (ih _ (Nat.lt_succ_self _) _ _ _ _ hd' (subset_cons2 _ _ hL) (subset_cons _ hR))
    | trans w x z h1 h2 d =>
      exact .trans w x z (hL _ h1) (hL _ h2)
        (ih _ (Nat.lt_succ_self _) _ _ _ _ d (subset_cons _ hL) hR)
    | irref w h => exact .irref w (hL _ h)

/-- Admissibility of weakening/subsumption for `G3KGLDeriv` (`Modal-Logic.tex`, §1.8.2.4). -/
theorem G3KGLDeriv.weak {Γ Γ' Δ Δ' : List LSFormula} (hd : G3KGLDeriv Γ Δ)
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') : G3KGLDeriv Γ' Δ' :=
  let ⟨n, hdn⟩ := g3KGL_exists_height hd
  g3KGL_weakH n Γ Γ' Δ Δ' hdn hL hR

end Papers.arxiv_2506_10048

end
