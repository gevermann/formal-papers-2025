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

public import Papers.arxiv_2506_10048.SequentCalculus

/-!
# HOLMS Labelled Sequent Structural Cut Elimination and Invertibility

This module establishes the proof-theoretic structural metatheory from Sections 1.8.1–1.8.2 of
Antonella Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Contraction Admissibility (§1.8.2.2, §1.8.2.4)**: `G3cpDeriv.contrL/R`, `G3KDeriv.contrL/R`,
  `G3KExtDeriv.contrL/R`, and `G3KGLDeriv.contrL/R`.
* **Height-Preserving Label Substitution**: arbitrary (not necessarily injective) label
  substitution `G3KExtDerivH.mapLabel_gen` and `G3KExtDeriv.mapLabel_gen`.
* **Syntactic Cut Elimination (§1.8.2.2)**: `G3cpDeriv.cut`, parametric `G3KExtDeriv.cut`
  (covering `G3K`, `G3KD`, `G3KT`, `G3KK4`, `G3KS4`, `G3KB`, `G3KS5`), and `G3KDeriv.cut`, via
  lexicographic induction on `(formSize A, n₁ + n₂)`.
* **Rule Invertibility & Modus Ponens (§1.8.2.2)**: admissibility of `MP`
  (`g3K_mp_admissible`, `g3KExt_mp_admissible`) and deletion-style invertibility of logical rules.
-/

public section

namespace Papers.arxiv_2506_10048

/-! ## Contraction Admissibility (`G3cp`, `G3K`, `G3K*`, `G3KGL`) -/

/-- Left contraction admissibility for `G3cpDeriv`. -/
theorem G3cpDeriv.contrL {φ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3cpDeriv (φ :: φ :: Γ) Δ) : G3cpDeriv (φ :: Γ) Δ :=
  hd.weak (fun _ h => (List.mem_cons.mp h).elim (fun heq => heq ▸ List.mem_cons_self) id)
    (fun _ h => h)

/-- Right contraction admissibility for `G3cpDeriv`. -/
theorem G3cpDeriv.contrR {ψ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3cpDeriv Γ (ψ :: ψ :: Δ)) : G3cpDeriv Γ (ψ :: Δ) :=
  hd.weak (fun _ h => h)
    (fun _ h => (List.mem_cons.mp h).elim (fun heq => heq ▸ List.mem_cons_self) id)

/-- Left contraction admissibility for `G3KExtDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem G3KExtDeriv.contrL {rules : G3Rule → Prop} {φ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules (φ :: φ :: Γ) Δ) : G3KExtDeriv rules (φ :: Γ) Δ :=
  hd.weak (fun _ h => (List.mem_cons.mp h).elim (fun heq => heq ▸ List.mem_cons_self) id)
    (fun _ h => h)

/-- Right contraction admissibility for `G3KExtDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem G3KExtDeriv.contrR {rules : G3Rule → Prop} {ψ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ (ψ :: ψ :: Δ)) : G3KExtDeriv rules Γ (ψ :: Δ) :=
  hd.weak (fun _ h => h)
    (fun _ h => (List.mem_cons.mp h).elim (fun heq => heq ▸ List.mem_cons_self) id)

/-- Left contraction admissibility for `G3KDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem G3KDeriv.contrL {φ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3KDeriv (φ :: φ :: Γ) Δ) : G3KDeriv (φ :: Γ) Δ :=
  (hd.toExt.contrL).toG3K

/-- Right contraction admissibility for `G3KDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem G3KDeriv.contrR {ψ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3KDeriv Γ (ψ :: ψ :: Δ)) : G3KDeriv Γ (ψ :: Δ) :=
  (hd.toExt.contrR).toG3K

/-- Left contraction admissibility for `G3KGLDeriv` (`Modal-Logic.tex`, §1.8.2.4). -/
theorem G3KGLDeriv.contrL {φ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3KGLDeriv (φ :: φ :: Γ) Δ) : G3KGLDeriv (φ :: Γ) Δ :=
  hd.weak (fun _ h => (List.mem_cons.mp h).elim (fun heq => heq ▸ List.mem_cons_self) id)
    (fun _ h => h)

/-- Right contraction admissibility for `G3KGLDeriv` (`Modal-Logic.tex`, §1.8.2.4). -/
theorem G3KGLDeriv.contrR {ψ : LSFormula} {Γ Δ : List LSFormula}
    (hd : G3KGLDeriv Γ (ψ :: ψ :: Δ)) : G3KGLDeriv Γ (ψ :: Δ) :=
  hd.weak (fun _ h => h)
    (fun _ h => (List.mem_cons.mp h).elim (fun heq => heq ▸ List.mem_cons_self) id)

/-! ## Height-Preserving General Label Substitution -/

private theorem mapLabel_id (φ : LSFormula) : φ.mapLabel id = φ := by
  cases φ <;> rfl

private theorem list_mapLabel_id (L : List LSFormula) :
    L.map (LSFormula.mapLabel id) = L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [mapLabel_id, ih]

private theorem mapLabel_update_of_not_occurs (σ : ℕ → ℕ) {x z : ℕ} {φ : LSFormula}
    (hx : ¬ φ.occurs x) :
    φ.mapLabel (Function.update σ x z) = φ.mapLabel σ := by
  cases φ with
  | labelled u p =>
    simp only [LSFormula.occurs_labelled] at hx
    simp only [LSFormula.mapLabel_labelled, Function.update_of_ne (Ne.symm hx)]
  | rel u v =>
    simp only [LSFormula.occurs_rel, not_or] at hx
    simp only [LSFormula.mapLabel_rel, Function.update_of_ne (Ne.symm hx.1),
      Function.update_of_ne (Ne.symm hx.2)]

private theorem map_update_eq_of_not_occurs (σ : ℕ → ℕ) {x z : ℕ} {Γ Δ : List LSFormula}
    (hx : ¬ occursInSeq x Γ Δ) :
    Γ.map (LSFormula.mapLabel (Function.update σ x z)) = Γ.map (LSFormula.mapLabel σ) ∧
      Δ.map (LSFormula.mapLabel (Function.update σ x z)) = Δ.map (LSFormula.mapLabel σ) := by
  constructor
  · apply List.map_congr_left
    intro φ hφ
    exact mapLabel_update_of_not_occurs σ (fun hc => hx (Or.inl ⟨φ, hφ, hc⟩))
  · apply List.map_congr_left
    intro ψ hψ
    exact mapLabel_update_of_not_occurs σ (fun hc => hx (Or.inr ⟨ψ, hψ, hc⟩))

/-- Arbitrary (not necessarily injective) label substitution preserves derivation height in
`G3KExtDerivH`, using fresh eigenvariables via `Function.update` in `boxR` and `ser`. -/
theorem G3KExtDerivH.mapLabel_gen {rules : G3Rule → Prop} {n : ℕ} {Γ Δ : List LSFormula}
    (hd : G3KExtDerivH rules n Γ Δ) (σ : ℕ → ℕ) :
    G3KExtDerivH rules n (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) := by
  induction hd generalizing σ with
  | ax w a hL hR =>
    exact .ax (σ w) a (List.mem_map.mpr ⟨_, hL, rfl⟩) (List.mem_map.mpr ⟨_, hR, rfl⟩)
  | botL w h => exact .botL (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | topR w h => exact .topR (σ w) (List.mem_map.mpr ⟨_, h, rfl⟩)
  | negL w A h _ ih => exact .negL (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) (ih σ)
  | negR w A h _ ih => exact .negR (σ w) A (List.mem_map.mpr ⟨_, h, rfl⟩) (ih σ)
  | andL w A B h _ ih => exact .andL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih σ)
  | andR w A B h _ _ ih1 ih2 =>
    exact .andR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih1 σ) (ih2 σ)
  | orL w A B h _ _ ih1 ih2 =>
    exact .orL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih1 σ) (ih2 σ)
  | orR w A B h _ ih => exact .orR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih σ)
  | impL w A B h _ _ ih1 ih2 =>
    exact .impL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih1 σ) (ih2 σ)
  | impR w A B h _ ih => exact .impR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih σ)
  | iffL w A B h _ _ ih1 ih2 =>
    exact .iffL (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih1 σ) (ih2 σ)
  | iffR w A B h _ _ ih1 ih2 =>
    exact .iffR (σ w) A B (List.mem_map.mpr ⟨_, h, rfl⟩) (ih1 σ) (ih2 σ)
  | boxL w x A hr hb _ ih =>
    exact .boxL (σ w) (σ x) A (List.mem_map.mpr ⟨_, hr, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) (ih σ)
  | @boxR _ w x A Γ₀ Δ₀ hmem hfresh _ ih =>
    let z := freshLabel (Γ₀.map (LSFormula.mapLabel σ)) (Δ₀.map (LSFormula.mapLabel σ))
    have hz : ¬ occursInSeq z (Γ₀.map (LSFormula.mapLabel σ)) (Δ₀.map (LSFormula.mapLabel σ)) :=
      not_occurs_of_le_fresh _ _ (le_refl _)
    have hxw : w ≠ x := fun h => hfresh (Or.inr ⟨.labelled w (.box A), hmem, h.symm⟩)
    have hstep := ih (Function.update σ x z)
    obtain ⟨hΓ, hΔ⟩ := map_update_eq_of_not_occurs σ (z := z) hfresh
    simp only [List.map_cons, LSFormula.mapLabel_rel, LSFormula.mapLabel_labelled,
      Function.update_of_ne hxw, Function.update_self, hΓ, hΔ] at hstep
    exact .boxR (σ w) z A (List.mem_map.mpr ⟨_, hmem, rfl⟩) hz hstep
  | @ser _ w y Γ₀ Δ₀ hr hne hfresh _ ih =>
    let z := max (freshLabel (Γ₀.map (LSFormula.mapLabel σ)) (Δ₀.map (LSFormula.mapLabel σ)))
      (σ w + 1)
    have hz : ¬ occursInSeq z (Γ₀.map (LSFormula.mapLabel σ)) (Δ₀.map (LSFormula.mapLabel σ)) :=
      not_occurs_of_le_fresh _ _ (le_max_left _ _)
    have hzw : z ≠ σ w := by omega
    have hstep := ih (Function.update σ y z)
    obtain ⟨hΓ, hΔ⟩ := map_update_eq_of_not_occurs σ (z := z) hfresh
    simp only [List.map_cons, LSFormula.mapLabel_rel,
      Function.update_of_ne hne.symm, Function.update_self, hΓ, hΔ] at hstep
    exact .ser (σ w) z hr hzw hz hstep
  | refl w hr _ ih => exact .refl (σ w) hr (ih σ)
  | trans w x z hr h1 h2 _ ih =>
    exact .trans (σ w) (σ x) (σ z) hr (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) (ih σ)
  | sym w x hr h1 _ ih => exact .sym (σ w) (σ x) hr (List.mem_map.mpr ⟨_, h1, rfl⟩) (ih σ)
  | eucl w x y hr h1 h2 _ ih =>
    exact .eucl (σ w) (σ x) (σ y) hr (List.mem_map.mpr ⟨_, h1, rfl⟩)
      (List.mem_map.mpr ⟨_, h2, rfl⟩) (ih σ)

/-- Arbitrary label substitution preserves derivability in `G3KExtDeriv`. -/
theorem G3KExtDeriv.mapLabel_gen {rules : G3Rule → Prop} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ Δ) (σ : ℕ → ℕ) :
    G3KExtDeriv rules (Γ.map (LSFormula.mapLabel σ)) (Δ.map (LSFormula.mapLabel σ)) :=
  let ⟨_, hdn⟩ := g3KExt_exists_height hd
  (hdn.mapLabel_gen σ).weak (fun _ h => h) (fun _ h => h)

/-! ## Syntactic Cut Elimination (`G3K*`, `G3K`, and `G3cp`) -/

private def formSize : Form → ℕ
  | .bot | .top | .atom _ => 0
  | .neg A | .box A => formSize A + 1
  | .and A B | .or A B | .imp A B | .iff A B => formSize A + formSize B + 1

private def LeftCutPremises (rules : G3Rule → Prop) (w : ℕ) :
    Form → List LSFormula → List LSFormula → Prop
  | .bot, _, _ => False
  | .atom _, _, _ => False
  | .top, _, _ => True
  | .neg B, Γ, Δ => G3KExtDeriv rules (.labelled w B :: Γ) Δ
  | .and B C, Γ, Δ =>
      G3KExtDeriv rules Γ (.labelled w B :: Δ) ∧ G3KExtDeriv rules Γ (.labelled w C :: Δ)
  | .or B C, Γ, Δ => G3KExtDeriv rules Γ (.labelled w B :: .labelled w C :: Δ)
  | .imp B C, Γ, Δ => G3KExtDeriv rules (.labelled w B :: Γ) (.labelled w C :: Δ)
  | .iff B C, Γ, Δ =>
      G3KExtDeriv rules (.labelled w B :: Γ) (.labelled w C :: Δ) ∧
        G3KExtDeriv rules (.labelled w C :: Γ) (.labelled w B :: Δ)
  | .box B, Γ, Δ => ∀ y, .rel w y ∈ Γ → G3KExtDeriv rules Γ (.labelled y B :: Δ)

private theorem cons_sub_or {a c : LSFormula} {L L' : List LSFormula}
    (h : ∀ x ∈ L, x = c ∨ x ∈ L') : ∀ x ∈ a :: L, x = c ∨ x ∈ a :: L' := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact Or.inr List.mem_cons_self
  · rcases h x hx' with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem a hm)

private theorem cons2_sub_or {a b c : LSFormula} {L L' : List LSFormula}
    (h : ∀ x ∈ L, x = c ∨ x ∈ L') : ∀ x ∈ a :: b :: L, x = c ∨ x ∈ a :: b :: L' :=
  cons_sub_or (cons_sub_or h)

private theorem sub_or_cons {a c : LSFormula} {L L' : List LSFormula}
    (h : ∀ x ∈ L, x = c ∨ x ∈ L') : ∀ x ∈ L, x = c ∨ x ∈ a :: L' := by
  intro x hx
  rcases h x hx with rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (List.mem_cons_of_mem a hm)

private theorem sub_or_cons2 {a b c : LSFormula} {L L' : List LSFormula}
    (h : ∀ x ∈ L, x = c ∨ x ∈ L') : ∀ x ∈ L, x = c ∨ x ∈ a :: b :: L' :=
  sub_or_cons (sub_or_cons h)

private theorem cons_sub {a : LSFormula} {L L' : List LSFormula}
    (h : ∀ x ∈ L, x ∈ L') : ∀ x ∈ a :: L, x ∈ a :: L' := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem a (h x hx')

private theorem cons2_sub {a b : LSFormula} {L L' : List LSFormula}
    (h : ∀ x ∈ L, x ∈ L') : ∀ x ∈ a :: b :: L, x ∈ a :: b :: L' :=
  cons_sub (cons_sub h)

private theorem g3KExt_cut_aux (rules : G3Rule → Prop) :
    ∀ (s : ℕ) (A : Form), formSize A ≤ s →
    ∀ (h : ℕ) (n₁ n₂ : ℕ), n₁ + n₂ ≤ h →
    ∀ (w : ℕ) (Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List LSFormula),
      G3KExtDerivH rules n₁ Γ₁ Δ₁ →
      G3KExtDerivH rules n₂ Γ₂ Δ₂ →
      (∀ φ ∈ Γ₁, φ ∈ Γ) →
      (∀ ψ ∈ Δ₁, ψ = .labelled w A ∨ ψ ∈ Δ) →
      (∀ φ ∈ Γ₂, φ = .labelled w A ∨ φ ∈ Γ) →
      (∀ ψ ∈ Δ₂, ψ ∈ Δ) →
      G3KExtDeriv rules Γ Δ := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihS =>
    intro A hA h
    induction h using Nat.strongRecOn with
    | ind h ihH =>
      intro n₁ n₂ hn w Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ d₁ d₂ hΓ₁ hΔ₁ hΓ₂ hΔ₂
      have cutSmall : ∀ {B : Form}, formSize B < formSize A →
          ∀ (u : ℕ) {Γ' Δ' : List LSFormula},
            G3KExtDeriv rules Γ' (.labelled u B :: Δ') →
            G3KExtDeriv rules (.labelled u B :: Γ') Δ' →
            G3KExtDeriv rules Γ' Δ' := by
        intro B hB u Γ' Δ' p₁ p₂
        obtain ⟨m₁, dm₁⟩ := g3KExt_exists_height p₁
        obtain ⟨m₂, dm₂⟩ := g3KExt_exists_height p₂
        exact ihS (formSize B) (Nat.lt_of_lt_of_le hB hA) B (le_refl _)
          (m₁ + m₂) m₁ m₂ (le_refl _) u _ _ _ _ Γ' Δ' dm₁ dm₂
          (fun _ hm => hm)
          (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hm
            · exact Or.inl rfl
            · exact Or.inr hm)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hm
            · exact Or.inl rfl
            · exact Or.inr hm)
          (fun _ hm => hm)
      have finishFromLeftPrin : LeftCutPremises rules w A Γ Δ → G3KExtDeriv rules Γ Δ := by
        intro hPrin
        cases d₂ with
        | ax u a hL hR =>
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            exact False.elim hPrin
          · exact .ax u a hmem (hΔ₂ _ hR)
        | botL u hL =>
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            exact False.elim hPrin
          · exact .botL u hmem
        | topR u hR => exact .topR u (hΔ₂ _ hR)
        | negL u B hL d₂' =>
          have hstep : G3KExtDeriv rules Γ (.labelled u B :: Δ) :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂' hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂)
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            exact cutSmall (by simp [formSize]) w hstep hPrin
          · exact .negL u B hmem hstep
        | negR u B hR d₂' =>
          exact .negR u B (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂)
        | andL u B C hL d₂' =>
          have hstep : G3KExtDeriv rules (.labelled u B :: .labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ φ hφ))) hΔ₁
              (cons2_sub_or hΓ₂) hΔ₂
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hC : G3KExtDeriv rules (.labelled w C :: Γ) Δ :=
              cutSmall (by simp [formSize]) w
                (hPrin.1.weak (fun φ hφ => List.mem_cons_of_mem _ hφ) (fun _ hm => hm)) hstep
            exact cutSmall (by simp [formSize]) w hPrin.2 hC
          · exact .andL u B C hmem hstep
        | andR u B C hR d₂a d₂b =>
          exact .andR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂))
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂))
        | orL u B C hL d₂a d₂b =>
          have hstepA : G3KExtDeriv rules (.labelled u B :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂
          have hstepB : G3KExtDeriv rules (.labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hC : G3KExtDeriv rules Γ (.labelled w C :: Δ) :=
              cutSmall (by simp [formSize]) w hPrin
                (hstepA.weak (fun _ hm => hm) (fun ψ hψ => List.mem_cons_of_mem _ hψ))
            exact cutSmall (by simp [formSize]) w hC hstepB
          · exact .orL u B C hmem hstepA hstepB
        | orR u B C hR d₂' =>
          exact .orR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂' hΓ₁ (sub_or_cons2 hΔ₁) hΓ₂
              (cons2_sub hΔ₂))
        | impL u B C hL d₂a d₂b =>
          have hstepA : G3KExtDeriv rules Γ (.labelled u B :: Δ) :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂)
          have hstepB : G3KExtDeriv rules (.labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hC : G3KExtDeriv rules Γ (.labelled w C :: Δ) :=
              cutSmall (by simp [formSize]) w
                (hstepA.weak (fun _ hm => hm) (fun ψ hψ => by
                  rcases List.mem_cons.mp hψ with rfl | hm
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hPrin
            exact cutSmall (by simp [formSize]) w hC hstepB
          · exact .impL u B C hmem hstepA hstepB
        | impR u B C hR d₂' =>
          exact .impR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) (sub_or_cons hΔ₁)
              (cons_sub_or hΓ₂) (cons_sub hΔ₂))
        | iffL u B C hL d₂a d₂b =>
          have hstep1 : G3KExtDeriv rules (.labelled u B :: .labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a
              (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ φ hφ))) hΔ₁
              (cons2_sub_or hΓ₂) hΔ₂
          have hstep2 : G3KExtDeriv rules Γ (.labelled u B :: .labelled u C :: Δ) :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b hΓ₁ (sub_or_cons2 hΔ₁) hΓ₂
              (cons2_sub hΔ₂)
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hRC : G3KExtDeriv rules Γ (.labelled w C :: Δ) :=
              cutSmall (by simp [formSize]) w hstep2 hPrin.1
            have hLC : G3KExtDeriv rules (.labelled w C :: Γ) Δ :=
              cutSmall (by simp [formSize]) w hPrin.2 hstep1
            exact cutSmall (by simp [formSize]) w hRC hLC
          · exact .iffL u B C hmem hstep1 hstep2
        | iffR u B C hR d₂a d₂b =>
          exact .iffR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) (sub_or_cons hΔ₁)
              (cons_sub_or hΓ₂) (cons_sub hΔ₂))
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) (sub_or_cons hΔ₁)
              (cons_sub_or hΓ₂) (cons_sub hΔ₂))
        | boxL u y B hr hb d₂' =>
          have hrΓ : .rel u y ∈ Γ := by
            rcases hΓ₂ _ hr with hcontra | hmem
            · cases hcontra
            · exact hmem
          have hstep : G3KExtDeriv rules (.labelled y B :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂
          rcases hΓ₂ _ hb with heq | hmem
          · cases heq
            exact cutSmall (by simp [formSize]) y (hPrin y hrΓ) hstep
          · exact .boxL u y B hrΓ hmem hstep
        | boxR u x B hmem hfresh d₂' =>
          let z := max (freshLabel Γ Δ) (u + 1)
          have hz : ¬ occursInSeq z Γ Δ := not_occurs_of_le_fresh Γ Δ (le_max_left _ _)
          have hxu : u ≠ x := fun heq => hfresh (Or.inr ⟨.labelled u (.box B), hmem, heq.symm⟩)
          have d₂'' := d₂'.mapLabel_gen (Function.update id x z)
          obtain ⟨hΓ2, hΔ2⟩ := map_update_eq_of_not_occurs id (z := z) hfresh
          rw [list_mapLabel_id] at hΓ2 hΔ2
          simp only [List.map_cons, LSFormula.mapLabel_rel, LSFormula.mapLabel_labelled,
            Function.update_of_ne hxu, Function.update_self, id_eq, hΓ2, hΔ2] at d₂''
          exact .boxR u z B (hΔ₂ _ hmem) hz
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂''
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) (sub_or_cons hΔ₁)
              (cons_sub_or hΓ₂) (cons_sub hΔ₂))
        | ser u y hr hne hfresh d₂' =>
          let z := max (freshLabel Γ Δ) (u + 1)
          have hz : ¬ occursInSeq z Γ Δ := not_occurs_of_le_fresh Γ Δ (le_max_left _ _)
          have hzu : z ≠ u := by omega
          have d₂'' := d₂'.mapLabel_gen (Function.update id y z)
          obtain ⟨hΓ2, hΔ2⟩ := map_update_eq_of_not_occurs id (z := z) hfresh
          rw [list_mapLabel_id] at hΓ2 hΔ2
          simp only [List.map_cons, LSFormula.mapLabel_rel,
            Function.update_of_ne hne.symm, Function.update_self, id_eq, hΓ2, hΔ2] at d₂''
          exact .ser u z hr hzu hz
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂''
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂)
        | refl u hr d₂' =>
          exact .refl u hr
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂)
        | trans u x z hr h1 h2 d₂' =>
          have h1Γ : .rel u x ∈ Γ := (hΓ₂ _ h1).resolve_left (by simp)
          have h2Γ : .rel x z ∈ Γ := (hΓ₂ _ h2).resolve_left (by simp)
          exact .trans u x z hr h1Γ h2Γ
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂)
        | sym u x hr h1 d₂' =>
          have h1Γ : .rel u x ∈ Γ := (hΓ₂ _ h1).resolve_left (by simp)
          exact .sym u x hr h1Γ
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂)
        | eucl u x y hr h1 h2 d₂' =>
          have h1Γ : .rel u x ∈ Γ := (hΓ₂ _ h1).resolve_left (by simp)
          have h2Γ : .rel u y ∈ Γ := (hΓ₂ _ h2).resolve_left (by simp)
          exact .eucl u x y hr h1Γ h2Γ
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂)
      cases d₁ with
      | ax u a hL hR =>
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact d₂.weak (fun φ hφ => by
            rcases hΓ₂ φ hφ with rfl | hm
            · exact hΓ₁ _ hL
            · exact hm) hΔ₂
        · exact .ax u a (hΓ₁ _ hL) hmem
      | botL u hL => exact .botL u (hΓ₁ _ hL)
      | topR u hR =>
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact finishFromLeftPrin trivial
        · exact .topR u hmem
      | negL u B hL d₁' =>
        exact .negL u B (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ)))
      | negR u B hR d₁' =>
        have hstep : G3KExtDeriv rules (.labelled u B :: Γ) Δ :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact finishFromLeftPrin hstep
        · exact .negR u B hmem hstep
      | andL u B C hL d₁' =>
        exact .andL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons2_sub hΓ₁) hΔ₁
            (sub_or_cons2 hΓ₂) hΔ₂)
      | andR u B C hR d₁a d₁b =>
        have hstepA : G3KExtDeriv rules Γ (.labelled u B :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        have hstepB : G3KExtDeriv rules Γ (.labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact finishFromLeftPrin ⟨hstepA, hstepB⟩
        · exact .andR u B C hmem hstepA hstepB
      | orL u B C hL d₁a d₁b =>
        exact .orL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | orR u B C hR d₁' =>
        have hstep : G3KExtDeriv rules Γ (.labelled u B :: .labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ hΓ₁ (cons2_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ₂ ψ hψ)))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact finishFromLeftPrin hstep
        · exact .orR u B C hmem hstep
      | impL u B C hL d₁a d₁b =>
        exact .impL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ)))
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | impR u B C hR d₁' =>
        have hstep : G3KExtDeriv rules (.labelled u B :: Γ) (.labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) (cons_sub_or hΔ₁)
            (sub_or_cons hΓ₂) (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact finishFromLeftPrin hstep
        · exact .impR u B C hmem hstep
      | iffL u B C hL d₁a d₁b =>
        exact .iffL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ (cons2_sub hΓ₁) hΔ₁
            (sub_or_cons2 hΓ₂) hΔ₂)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ hΓ₁ (cons2_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ₂ ψ hψ))))
      | iffR u B C hR d₁a d₁b =>
        have hstepA : G3KExtDeriv rules (.labelled u B :: Γ) (.labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ (cons_sub hΓ₁) (cons_sub_or hΔ₁)
            (sub_or_cons hΓ₂) (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        have hstepB : G3KExtDeriv rules (.labelled u C :: Γ) (.labelled u B :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ (cons_sub hΓ₁) (cons_sub_or hΔ₁)
            (sub_or_cons hΓ₂) (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact finishFromLeftPrin ⟨hstepA, hstepB⟩
        · exact .iffR u B C hmem hstepA hstepB
      | boxL u x B hr hb d₁' =>
        exact .boxL u x B (hΓ₁ _ hr) (hΓ₁ _ hb)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | boxR u x B hmem hfresh d₁' =>
        have hxu : u ≠ x := fun heq => hfresh (Or.inr ⟨.labelled u (.box B), hmem, heq.symm⟩)
        rcases hΔ₁ _ hmem with heq | hmemΔ
        · cases heq
          apply finishFromLeftPrin
          intro y hy
          have d₁_sub := d₁'.mapLabel_gen (Function.update id x y)
          obtain ⟨hΓ1, hΔ1⟩ := map_update_eq_of_not_occurs id (z := y) hfresh
          rw [list_mapLabel_id] at hΓ1 hΔ1
          simp only [List.map_cons, LSFormula.mapLabel_rel, LSFormula.mapLabel_labelled,
            Function.update_of_ne hxu, Function.update_self, id_eq, hΓ1, hΔ1] at d₁_sub
          exact ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ Γ (.labelled y B :: Δ) d₁_sub d₂
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hm
              · exact hy
              · exact hΓ₁ φ hm)
            (cons_sub_or hΔ₁) hΓ₂ (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        · let z := max (freshLabel Γ Δ) (u + 1)
          have hz : ¬ occursInSeq z Γ Δ := not_occurs_of_le_fresh Γ Δ (le_max_left _ _)
          have d₁'' := d₁'.mapLabel_gen (Function.update id x z)
          obtain ⟨hΓ1, hΔ1⟩ := map_update_eq_of_not_occurs id (z := z) hfresh
          rw [list_mapLabel_id] at hΓ1 hΔ1
          simp only [List.map_cons, LSFormula.mapLabel_rel, LSFormula.mapLabel_labelled,
            Function.update_of_ne hxu, Function.update_self, id_eq, hΓ1, hΔ1] at d₁''
          exact .boxR u z B hmemΔ hz
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁'' d₂ (cons_sub hΓ₁)
              (cons_sub_or hΔ₁) (sub_or_cons hΓ₂)
              (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ)))
      | ser u y hr hne hfresh d₁' =>
        let z := max (freshLabel Γ Δ) (u + 1)
        have hz : ¬ occursInSeq z Γ Δ := not_occurs_of_le_fresh Γ Δ (le_max_left _ _)
        have hzu : z ≠ u := by omega
        have d₁'' := d₁'.mapLabel_gen (Function.update id y z)
        obtain ⟨hΓ1, hΔ1⟩ := map_update_eq_of_not_occurs id (z := z) hfresh
        rw [list_mapLabel_id] at hΓ1 hΔ1
        simp only [List.map_cons, LSFormula.mapLabel_rel,
          Function.update_of_ne hne.symm, Function.update_self, id_eq, hΓ1, hΔ1] at d₁''
        exact .ser u z hr hzu hz
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁'' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | refl u hr d₁' =>
        exact .refl u hr
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | trans u x z hr h1 h2 d₁' =>
        exact .trans u x z hr (hΓ₁ _ h1) (hΓ₁ _ h2)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | sym u x hr h1 d₁' =>
        exact .sym u x hr (hΓ₁ _ h1)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | eucl u x y hr h1 h2 d₁' =>
        exact .eucl u x y hr (hΓ₁ _ h1) (hΓ₁ _ h2)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)

/-- **Syntactic Cut Admissibility for `G3KExtDeriv` (`Modal-Logic.tex`, §1.8.2.2)**:
for any subset `rules : G3Rule → Prop` of geometric rules (covering `G3K`, `G3KD`, `G3KT`, `G3KK4`,
`G3KS4`, `G3KB`, and `G3KS5`), if `Γ ⇒ w : A, Δ` and `w : A, Γ ⇒ Δ` are derivable, then
`Γ ⇒ Δ` is derivable without cut. -/
theorem G3KExtDeriv.cut {rules : G3Rule → Prop} {w : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (h₁ : G3KExtDeriv rules Γ (.labelled w A :: Δ))
    (h₂ : G3KExtDeriv rules (.labelled w A :: Γ) Δ) :
    G3KExtDeriv rules Γ Δ := by
  obtain ⟨n₁, d₁⟩ := g3KExt_exists_height h₁
  obtain ⟨n₂, d₂⟩ := g3KExt_exists_height h₂
  exact g3KExt_cut_aux rules (formSize A) A (le_refl _) (n₁ + n₂) n₁ n₂ (le_refl _) w
    Γ (.labelled w A :: Δ) (.labelled w A :: Γ) Δ Γ Δ d₁ d₂
    (fun _ h => h)
    (fun ψ hψ => (List.mem_cons.mp hψ).elim Or.inl Or.inr)
    (fun φ hφ => (List.mem_cons.mp hφ).elim Or.inl Or.inr)
    (fun _ h => h)

/-- **Syntactic Cut Admissibility for `G3KDeriv` (`Modal-Logic.tex`, §1.8.2.2)**. -/
theorem G3KDeriv.cut {w : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (h₁ : G3KDeriv Γ (.labelled w A :: Δ)) (h₂ : G3KDeriv (.labelled w A :: Γ) Δ) :
    G3KDeriv Γ Δ :=
  (h₁.toExt.cut h₂.toExt).toG3K

/-- Height-indexed propositional derivations for direct cut elimination in `G3cpDeriv`. -/
private inductive G3cpDerivH : ℕ → List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3cpDerivH 0 Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3cpDerivH 0 Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3cpDerivH 0 Γ Δ
  | negL {n : ℕ} (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3cpDerivH n Γ (.labelled w A :: Δ) → G3cpDerivH (n + 1) Γ Δ
  | negR {n : ℕ} (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3cpDerivH n (.labelled w A :: Γ) Δ → G3cpDerivH (n + 1) Γ Δ
  | andL {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3cpDerivH n (.labelled w A :: .labelled w B :: Γ) Δ → G3cpDerivH (n + 1) Γ Δ
  | andR {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.and A B) ∈ Δ) :
      G3cpDerivH n₁ Γ (.labelled w A :: Δ) → G3cpDerivH n₂ Γ (.labelled w B :: Δ) →
      G3cpDerivH (max n₁ n₂ + 1) Γ Δ
  | orL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3cpDerivH n₁ (.labelled w A :: Γ) Δ → G3cpDerivH n₂ (.labelled w B :: Γ) Δ →
      G3cpDerivH (max n₁ n₂ + 1) Γ Δ
  | orR {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3cpDerivH n Γ (.labelled w A :: .labelled w B :: Δ) → G3cpDerivH (n + 1) Γ Δ
  | impL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.imp A B) ∈ Γ) :
      G3cpDerivH n₁ Γ (.labelled w A :: Δ) → G3cpDerivH n₂ (.labelled w B :: Γ) Δ →
      G3cpDerivH (max n₁ n₂ + 1) Γ Δ
  | impR {n : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3cpDerivH n (.labelled w A :: Γ) (.labelled w B :: Δ) → G3cpDerivH (n + 1) Γ Δ
  | iffL {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.iff A B) ∈ Γ) :
      G3cpDerivH n₁ (.labelled w A :: .labelled w B :: Γ) Δ →
      G3cpDerivH n₂ Γ (.labelled w A :: .labelled w B :: Δ) →
      G3cpDerivH (max n₁ n₂ + 1) Γ Δ
  | iffR {n₁ n₂ : ℕ} (w : ℕ) (A B : Form) {Γ Δ : List LSFormula}
      (h : .labelled w (.iff A B) ∈ Δ) :
      G3cpDerivH n₁ (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3cpDerivH n₂ (.labelled w B :: Γ) (.labelled w A :: Δ) →
      G3cpDerivH (max n₁ n₂ + 1) Γ Δ

private theorem g3cp_exists_height {Γ Δ : List LSFormula} (hd : G3cpDeriv Γ Δ) :
    ∃ n, G3cpDerivH n Γ Δ := by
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

private theorem G3cpDerivH.toDeriv {n : ℕ} {Γ Δ : List LSFormula} (hd : G3cpDerivH n Γ Δ) :
    G3cpDeriv Γ Δ := by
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

private def LeftCutPremisesCP (w : ℕ) : Form → List LSFormula → List LSFormula → Prop
  | .bot, _, _ => False
  | .atom _, _, _ => False
  | .box _, _, _ => False
  | .top, _, _ => True
  | .neg B, Γ, Δ => G3cpDeriv (.labelled w B :: Γ) Δ
  | .and B C, Γ, Δ => G3cpDeriv Γ (.labelled w B :: Δ) ∧ G3cpDeriv Γ (.labelled w C :: Δ)
  | .or B C, Γ, Δ => G3cpDeriv Γ (.labelled w B :: .labelled w C :: Δ)
  | .imp B C, Γ, Δ => G3cpDeriv (.labelled w B :: Γ) (.labelled w C :: Δ)
  | .iff B C, Γ, Δ =>
      G3cpDeriv (.labelled w B :: Γ) (.labelled w C :: Δ) ∧
        G3cpDeriv (.labelled w C :: Γ) (.labelled w B :: Δ)

private theorem g3cp_cut_aux :
    ∀ (s : ℕ) (A : Form), formSize A ≤ s →
    ∀ (h : ℕ) (n₁ n₂ : ℕ), n₁ + n₂ ≤ h →
    ∀ (w : ℕ) (Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List LSFormula),
      G3cpDerivH n₁ Γ₁ Δ₁ → G3cpDerivH n₂ Γ₂ Δ₂ →
      (∀ φ ∈ Γ₁, φ ∈ Γ) →
      (∀ ψ ∈ Δ₁, ψ = .labelled w A ∨ ψ ∈ Δ) →
      (∀ φ ∈ Γ₂, φ = .labelled w A ∨ φ ∈ Γ) →
      (∀ ψ ∈ Δ₂, ψ ∈ Δ) →
      G3cpDeriv Γ Δ := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihS =>
    intro A hA h
    induction h using Nat.strongRecOn with
    | ind h ihH =>
      intro n₁ n₂ hn w Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ d₁ d₂ hΓ₁ hΔ₁ hΓ₂ hΔ₂
      have cutSmall : ∀ {B : Form}, formSize B < formSize A →
          ∀ (u : ℕ) {Γ' Δ' : List LSFormula},
            G3cpDeriv Γ' (.labelled u B :: Δ') → G3cpDeriv (.labelled u B :: Γ') Δ' →
            G3cpDeriv Γ' Δ' := by
        intro B hB u Γ' Δ' p₁ p₂
        obtain ⟨m₁, dm₁⟩ := g3cp_exists_height p₁
        obtain ⟨m₂, dm₂⟩ := g3cp_exists_height p₂
        exact ihS (formSize B) (Nat.lt_of_lt_of_le hB hA) B (le_refl _)
          (m₁ + m₂) m₁ m₂ (le_refl _) u _ _ _ _ Γ' Δ' dm₁ dm₂ (fun _ hm => hm)
          (fun ψ hψ => (List.mem_cons.mp hψ).elim Or.inl Or.inr)
          (fun φ hφ => (List.mem_cons.mp hφ).elim Or.inl Or.inr)
          (fun _ hm => hm)
      have finishFromLeftPrin : LeftCutPremisesCP w A Γ Δ → G3cpDeriv Γ Δ := by
        intro hPrin
        cases d₂ with
        | ax u a hL hR =>
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq; exact False.elim hPrin
          · exact .ax u a hmem (hΔ₂ _ hR)
        | botL u hL =>
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq; exact False.elim hPrin
          · exact .botL u hmem
        | topR u hR => exact .topR u (hΔ₂ _ hR)
        | negL u B hL d₂' =>
          have hstep : G3cpDeriv Γ (.labelled u B :: Δ) :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂' hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂)
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq; exact cutSmall (by simp [formSize]) w hstep hPrin
          · exact .negL u B hmem hstep
        | negR u B hR d₂' =>
          exact .negR u B (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂)
        | andL u B C hL d₂' =>
          have hstep : G3cpDeriv (.labelled u B :: .labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ φ hφ))) hΔ₁
              (cons2_sub_or hΓ₂) hΔ₂
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hC : G3cpDeriv (.labelled w C :: Γ) Δ :=
              cutSmall (by simp [formSize]) w
                (hPrin.1.weak (fun φ hφ => List.mem_cons_of_mem _ hφ) (fun _ hm => hm)) hstep
            exact cutSmall (by simp [formSize]) w hPrin.2 hC
          · exact .andL u B C hmem hstep
        | andR u B C hR d₂a d₂b =>
          exact .andR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂))
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂))
        | orL u B C hL d₂a d₂b =>
          have hstepA : G3cpDeriv (.labelled u B :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂
          have hstepB : G3cpDeriv (.labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hC : G3cpDeriv Γ (.labelled w C :: Δ) :=
              cutSmall (by simp [formSize]) w hPrin
                (hstepA.weak (fun _ hm => hm) (fun ψ hψ => List.mem_cons_of_mem _ hψ))
            exact cutSmall (by simp [formSize]) w hC hstepB
          · exact .orL u B C hmem hstepA hstepB
        | orR u B C hR d₂' =>
          exact .orR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂' hΓ₁ (sub_or_cons2 hΔ₁) hΓ₂
              (cons2_sub hΔ₂))
        | impL u B C hL d₂a d₂b =>
          have hstepA : G3cpDeriv Γ (.labelled u B :: Δ) :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a hΓ₁ (sub_or_cons hΔ₁) hΓ₂
              (cons_sub hΔ₂)
          have hstepB : G3cpDeriv (.labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) hΔ₁ (cons_sub_or hΓ₂) hΔ₂
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hC : G3cpDeriv Γ (.labelled w C :: Δ) :=
              cutSmall (by simp [formSize]) w
                (hstepA.weak (fun _ hm => hm) (fun ψ hψ => by
                  rcases List.mem_cons.mp hψ with rfl | hm
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hPrin
            exact cutSmall (by simp [formSize]) w hC hstepB
          · exact .impL u B C hmem hstepA hstepB
        | impR u B C hR d₂' =>
          exact .impR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂'
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) (sub_or_cons hΔ₁)
              (cons_sub_or hΓ₂) (cons_sub hΔ₂))
        | iffL u B C hL d₂a d₂b =>
          have hstep1 : G3cpDeriv (.labelled u B :: .labelled u C :: Γ) Δ :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a
              (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ φ hφ))) hΔ₁
              (cons2_sub_or hΓ₂) hΔ₂
          have hstep2 : G3cpDeriv Γ (.labelled u B :: .labelled u C :: Δ) :=
            ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b hΓ₁ (sub_or_cons2 hΔ₁) hΓ₂
              (cons2_sub hΔ₂)
          rcases hΓ₂ _ hL with heq | hmem
          · cases heq
            have hRC : G3cpDeriv Γ (.labelled w C :: Δ) :=
              cutSmall (by simp [formSize]) w hstep2 hPrin.1
            have hLC : G3cpDeriv (.labelled w C :: Γ) Δ :=
              cutSmall (by simp [formSize]) w hPrin.2 hstep1
            exact cutSmall (by simp [formSize]) w hRC hLC
          · exact .iffL u B C hmem hstep1 hstep2
        | iffR u B C hR d₂a d₂b =>
          exact .iffR u B C (hΔ₂ _ hR)
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂a
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) (sub_or_cons hΔ₁)
              (cons_sub_or hΓ₂) (cons_sub hΔ₂))
            (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁ d₂b
              (fun φ hφ => List.mem_cons_of_mem _ (hΓ₁ φ hφ)) (sub_or_cons hΔ₁)
              (cons_sub_or hΓ₂) (cons_sub hΔ₂))
      cases d₁ with
      | ax u a hL hR =>
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq
          exact d₂.toDeriv.weak
            (fun φ hφ => (hΓ₂ φ hφ).elim (fun h => h ▸ hΓ₁ _ hL) id) hΔ₂
        · exact .ax u a (hΓ₁ _ hL) hmem
      | botL u hL => exact .botL u (hΓ₁ _ hL)
      | topR u hR =>
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq; exact finishFromLeftPrin trivial
        · exact .topR u hmem
      | negL u B hL d₁' =>
        exact .negL u B (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ)))
      | negR u B hR d₁' =>
        have hstep : G3cpDeriv (.labelled u B :: Γ) Δ :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq; exact finishFromLeftPrin hstep
        · exact .negR u B hmem hstep
      | andL u B C hL d₁' =>
        exact .andL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons2_sub hΓ₁) hΔ₁
            (sub_or_cons2 hΓ₂) hΔ₂)
      | andR u B C hR d₁a d₁b =>
        have hstepA : G3cpDeriv Γ (.labelled u B :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        have hstepB : G3cpDeriv Γ (.labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq; exact finishFromLeftPrin ⟨hstepA, hstepB⟩
        · exact .andR u B C hmem hstepA hstepB
      | orL u B C hL d₁a d₁b =>
        exact .orL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | orR u B C hR d₁' =>
        have hstep : G3cpDeriv Γ (.labelled u B :: .labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ hΓ₁ (cons2_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ₂ ψ hψ)))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq; exact finishFromLeftPrin hstep
        · exact .orR u B C hmem hstep
      | impL u B C hL d₁a d₁b =>
        exact .impL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ hΓ₁ (cons_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ)))
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ (cons_sub hΓ₁) hΔ₁
            (sub_or_cons hΓ₂) hΔ₂)
      | impR u B C hR d₁' =>
        have hstep : G3cpDeriv (.labelled u B :: Γ) (.labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁' d₂ (cons_sub hΓ₁) (cons_sub_or hΔ₁)
            (sub_or_cons hΓ₂) (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq; exact finishFromLeftPrin hstep
        · exact .impR u B C hmem hstep
      | iffL u B C hL d₁a d₁b =>
        exact .iffL u B C (hΓ₁ _ hL)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ (cons2_sub hΓ₁) hΔ₁
            (sub_or_cons2 hΓ₂) hΔ₂)
          (ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ hΓ₁ (cons2_sub_or hΔ₁) hΓ₂
            (fun ψ hψ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ₂ ψ hψ))))
      | iffR u B C hR d₁a d₁b =>
        have hstepA : G3cpDeriv (.labelled u B :: Γ) (.labelled u C :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁a d₂ (cons_sub hΓ₁) (cons_sub_or hΔ₁)
            (sub_or_cons hΓ₂) (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        have hstepB : G3cpDeriv (.labelled u C :: Γ) (.labelled u B :: Δ) :=
          ihH _ (by omega) _ _ (le_refl _) w _ _ _ _ _ _ d₁b d₂ (cons_sub hΓ₁) (cons_sub_or hΔ₁)
            (sub_or_cons hΓ₂) (fun ψ hψ => List.mem_cons_of_mem _ (hΔ₂ ψ hψ))
        rcases hΔ₁ _ hR with heq | hmem
        · cases heq; exact finishFromLeftPrin ⟨hstepA, hstepB⟩
        · exact .iffR u B C hmem hstepA hstepB

/-- **Syntactic Cut Admissibility for `G3cpDeriv` (`Modal-Logic.tex`, §1.8.1)**. -/
theorem G3cpDeriv.cut {w : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (h₁ : G3cpDeriv Γ (.labelled w A :: Δ)) (h₂ : G3cpDeriv (.labelled w A :: Γ) Δ) :
    G3cpDeriv Γ Δ := by
  obtain ⟨n₁, d₁⟩ := g3cp_exists_height h₁
  obtain ⟨n₂, d₂⟩ := g3cp_exists_height h₂
  exact g3cp_cut_aux (formSize A) A (le_refl _) (n₁ + n₂) n₁ n₂ (le_refl _) w
    Γ (.labelled w A :: Δ) (.labelled w A :: Γ) Δ Γ Δ d₁ d₂
    (fun _ h => h)
    (fun ψ hψ => (List.mem_cons.mp hψ).elim Or.inl Or.inr)
    (fun φ hφ => (List.mem_cons.mp hφ).elim Or.inl Or.inr)
    (fun _ h => h)

/-! ## Admissibility of Modus Ponens and Rule Invertibility -/

/-- Syntactic admissibility of Modus Ponens (`MP`) in `G3KExtDeriv`
(`Modal-Logic.tex`, §1.8.2.2). -/
theorem g3KExt_mp_admissible {rules : G3Rule → Prop} {w : ℕ} {A B : Form}
    (himp : G3KExtDeriv rules [] [.labelled w (.imp A B)])
    (hA : G3KExtDeriv rules [] [.labelled w A]) :
    G3KExtDeriv rules [] [.labelled w B] := by
  have hL : G3KExtDeriv rules [.labelled w (.imp A B)] [.labelled w B] := by
    apply G3KExtDeriv.impL w A B List.mem_cons_self
    · exact hA.weak (fun _ h => by cases h)
        (fun ψ hψ => by rw [List.mem_singleton] at hψ; exact hψ ▸ List.mem_cons_self)
    · exact g3KExt_ax_general B w List.mem_cons_self List.mem_cons_self
  exact (himp.weak (fun _ h => h)
    (fun ψ hψ => by rw [List.mem_singleton] at hψ; exact hψ ▸ List.mem_cons_self)).cut hL

/-- Syntactic admissibility of Modus Ponens (`MP`) in `G3KDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem g3K_mp_admissible {w : ℕ} {A B : Form}
    (himp : G3KDeriv [] [.labelled w (.imp A B)]) (hA : G3KDeriv [] [.labelled w A]) :
    G3KDeriv [] [.labelled w B] :=
  (g3KExt_mp_admissible himp.toExt hA.toExt).toG3K

/-- Deletion-style invertibility of `L¬` in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_negL {rules : G3Rule → Prop} {w : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules (.labelled w (.neg A) :: Γ) Δ) :
    G3KExtDeriv rules Γ (.labelled w A :: Δ) :=
  (G3KExtDeriv.negR w A List.mem_cons_self
    (g3KExt_ax_general A w List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))).cut
      (hd.weak (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h))

/-- Deletion-style invertibility of `R¬` in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_negR {rules : G3Rule → Prop} {w : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ (.labelled w (.neg A) :: Δ)) :
    G3KExtDeriv rules (.labelled w A :: Γ) Δ :=
  (hd.weak (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)).cut
    (G3KExtDeriv.negL w A List.mem_cons_self
      (g3KExt_ax_general A w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))

/-- Deletion-style invertibility of `L∧` in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_andL {rules : G3Rule → Prop} {w : ℕ} {A B : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules (.labelled w (.and A B) :: Γ) Δ) :
    G3KExtDeriv rules (.labelled w A :: .labelled w B :: Γ) Δ :=
  (G3KExtDeriv.andR w A B List.mem_cons_self
    (g3KExt_ax_general A w List.mem_cons_self List.mem_cons_self)
    (g3KExt_ax_general B w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)).cut
      (hd.weak (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        (fun _ h => h))

/-- Deletion-style invertibility of `R∧` (left and right components) in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_andR {rules : G3Rule → Prop} {w : ℕ} {A B : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ (.labelled w (.and A B) :: Δ)) :
    G3KExtDeriv rules Γ (.labelled w A :: Δ) ∧ G3KExtDeriv rules Γ (.labelled w B :: Δ) := by
  constructor
  · exact (hd.weak (fun _ h => h) (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))).cut
      (G3KExtDeriv.andL w A B List.mem_cons_self
        (g3KExt_ax_general A w List.mem_cons_self List.mem_cons_self))
  · exact (hd.weak (fun _ h => h) (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))).cut
      (G3KExtDeriv.andL w A B List.mem_cons_self
        (g3KExt_ax_general B w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))

/-- Deletion-style invertibility of `L∨` (left and right components) in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_orL {rules : G3Rule → Prop} {w : ℕ} {A B : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules (.labelled w (.or A B) :: Γ) Δ) :
    G3KExtDeriv rules (.labelled w A :: Γ) Δ ∧ G3KExtDeriv rules (.labelled w B :: Γ) Δ := by
  constructor
  · exact (G3KExtDeriv.orR w A B List.mem_cons_self
      (g3KExt_ax_general A w List.mem_cons_self List.mem_cons_self)).cut
      (hd.weak (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (fun _ h => h))
  · exact (G3KExtDeriv.orR w A B List.mem_cons_self
      (g3KExt_ax_general B w List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))).cut
      (hd.weak (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (fun _ h => h))

/-- Deletion-style invertibility of `R∨` in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_orR {rules : G3Rule → Prop} {w : ℕ} {A B : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ (.labelled w (.or A B) :: Δ)) :
    G3KExtDeriv rules Γ (.labelled w A :: .labelled w B :: Δ) :=
  (hd.weak (fun _ h => h) (fun ψ hψ => by
    rcases List.mem_cons.mp hψ with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))).cut
    (G3KExtDeriv.orL w A B List.mem_cons_self
      (g3KExt_ax_general A w List.mem_cons_self List.mem_cons_self)
      (g3KExt_ax_general B w List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Deletion-style invertibility of `L→` in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_impL {rules : G3Rule → Prop} {w : ℕ} {A B : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules (.labelled w (.imp A B) :: Γ) Δ) :
    G3KExtDeriv rules Γ (.labelled w A :: Δ) ∧ G3KExtDeriv rules (.labelled w B :: Γ) Δ := by
  constructor
  · exact (G3KExtDeriv.impR w A B List.mem_cons_self
      (g3KExt_ax_general A w List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).cut
      (hd.weak (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h))
  · exact (G3KExtDeriv.impR w A B List.mem_cons_self
      (g3KExt_ax_general B w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)).cut
      (hd.weak (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (fun _ h => h))

/-- Deletion-style invertibility of `R→` in `G3KExtDeriv`. -/
theorem G3KExtDeriv.inv_impR {rules : G3Rule → Prop} {w : ℕ} {A B : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ (.labelled w (.imp A B) :: Δ)) :
    G3KExtDeriv rules (.labelled w A :: Γ) (.labelled w B :: Δ) :=
  (hd.weak (fun _ h => List.mem_cons_of_mem _ h) (fun ψ hψ => by
    rcases List.mem_cons.mp hψ with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))).cut
    (G3KExtDeriv.impL w A B List.mem_cons_self
      (g3KExt_ax_general A w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (g3KExt_ax_general B w List.mem_cons_self List.mem_cons_self))

/-- Deletion-style invertibility of `R□` in `G3KExtDeriv` for any world label `x`. -/
theorem G3KExtDeriv.inv_boxR {rules : G3Rule → Prop} {w x : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (hd : G3KExtDeriv rules Γ (.labelled w (.box A) :: Δ)) :
    G3KExtDeriv rules (.rel w x :: Γ) (.labelled x A :: Δ) :=
  (hd.weak (fun _ h => List.mem_cons_of_mem _ h) (fun ψ hψ => by
    rcases List.mem_cons.mp hψ with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))).cut
    (G3KExtDeriv.boxL w x A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (g3KExt_ax_general A x List.mem_cons_self List.mem_cons_self))

/-- Deletion-style invertibility of `R□` in `G3KDeriv`. -/
theorem G3KDeriv.inv_boxR {w x : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (hd : G3KDeriv Γ (.labelled w (.box A) :: Δ)) :
    G3KDeriv (.rel w x :: Γ) (.labelled x A :: Δ) :=
  (hd.toExt.inv_boxR).toG3K

end Papers.arxiv_2506_10048

end
