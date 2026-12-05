module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Suzuki, Katsuhiko Sano, "Undecidability
   of Linear Logics without Weakening", arXiv:2509.00644, https://arxiv.org/abs/2509.00644.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00644.Syntax

/-!
# Simulation of CLL in CLLR

This module formalizes Section 3 of Suzuki and Sano, *Undecidability of Linear Logics without
Weakening* (`arXiv:2509.00644`), establishing the exact simulation of $\mathbf{CLL}$ inside
$\mathbf{CLLR}$ via the polarized translations $t_l, t_r : \mathcal{L} \to \mathcal{L}$:

* `transL` and `transR` (Definition at `main.tex:382-394`);
* `proposition_simulation` (Proposition `\ref{Prop for simulation}`, `main.tex:397-399`);
* `lemma_simulateCLLbyCLLR1` (Lemma `\ref{simulateCLLbyCLLR1}`, `main.tex:448-450`);
* `proposition_equivalence` (Proposition `\ref{equivalence}`, `main.tex:482-484`);
* `lemma_simulateCLLbyCLLR2` (Lemma `\ref{simulateCLLbyCLLR2}`, `main.tex:516-518`);
* `corollary_cllr_iff_cll` (Corollary at `main.tex:526-528`).
-/

public section

namespace Papers.arxiv_2509_00644

universe u

/-! ## Polarized Translations $t_l, t_r$ (`main.tex:382-394`) -/

mutual
  /-- Left-side translation $t_l : \mathcal{L} \to \mathcal{L}$ (Definition at `main.tex:382-394`
  of `arXiv:2509.00644`). -/
  @[expose]
  def transL {α : Type u} : Formula α → Formula α
    | .var p => .var p
    | .one => .one
    | .bot => .bot
    | .top => .top
    | .zero => .zero
    | .neg A => .neg (transR A)
    | .tensor A B => .tensor (transL A) (transL B)
    | .parr A B => .parr (transL A) (transL B)
    | .amp A B => .amp (transL A) (transL B)
    | .oplus A B => .oplus (transL A) (transL B)
    | .lolli A B => .lolli (transR A) (transL B)
    | .bang A => .bang (.amp (transL A) .one)
    | .quest A => .quest (transL A)

  /-- Right-side translation $t_r : \mathcal{L} \to \mathcal{L}$ (Definition at `main.tex:382-394`
  of `arXiv:2509.00644`). -/
  @[expose]
  def transR {α : Type u} : Formula α → Formula α
    | .var p => .var p
    | .one => .one
    | .bot => .bot
    | .top => .top
    | .zero => .zero
    | .neg A => .neg (transL A)
    | .tensor A B => .tensor (transR A) (transR B)
    | .parr A B => .parr (transR A) (transR B)
    | .amp A B => .amp (transR A) (transR B)
    | .oplus A B => .oplus (transR A) (transR B)
    | .lolli A B => .lolli (transL A) (transR B)
    | .bang A => .bang (transR A)
    | .quest A => .quest (.oplus (transR A) .bot)
end

/-! ## Proposition `\ref{Prop for simulation}` (`main.tex:397-447`) -/

private theorem multiset_pair_swap {α : Type u} (a b : α) :
    (a ::ₘ {b} : Multiset α) = b ::ₘ {a} := by
  rw [← Multiset.cons_zero b, ← Multiset.cons_zero a, Multiset.cons_swap]

/-- **Proposition `\ref{Prop for simulation}`** (`main.tex:397-399` of `arXiv:2509.00644`):
for every formula $A \in \mathcal{L}$, the sequent $t_l(A) \Rightarrow t_r(A)$ is provable in
$\mathbf{CLLR}$. -/
theorem proposition_simulation {α : Type u} (A : Formula α) :
    CLLRProvable {transL A} {transR A} := by
  induction A with
  | var p => exact CLLRProvable.id (.var p)
  | one => exact CLLRProvable.id .one
  | bot => exact CLLRProvable.id .bot
  | top => exact CLLRProvable.id .top
  | zero => exact CLLRProvable.id .zero
  | neg B ih =>
      have h1 : CLLRProvable 0 ((Formula.neg (transL B)) ::ₘ {transR B}) :=
        CLLRProvable.negR (Γ := 0) (Δ := {transR B}) (by simpa using ih)
      have h2 : CLLRProvable 0 (transR B ::ₘ {Formula.neg (transL B)}) := by
        rwa [multiset_pair_swap] at h1
      simpa only [transL, transR, Multiset.cons_zero] using CLLRProvable.negL h2
  | tensor B C ihB ihC =>
      have h1 := CLLRProvable.tensorR (Δ := 0) (Δ' := 0) ihB ihC
      have h2 : CLLRProvable (transL B ::ₘ transL C ::ₘ 0)
          {Formula.tensor (transR B) (transR C)} := by
        simpa only [Multiset.singleton_add, Multiset.zero_add, Multiset.cons_zero] using h1
      simpa only [transL, transR, Multiset.cons_zero] using CLLRProvable.tensorL h2
  | parr B C ihB ihC =>
      have h1 := CLLRProvable.parrL (Γ := 0) (Γ' := 0) ihB ihC
      have h2 : CLLRProvable {Formula.parr (transL B) (transL C)}
          (transR B ::ₘ transR C ::ₘ 0) := by
        simpa only [Multiset.zero_add, Multiset.singleton_add, Multiset.cons_zero] using h1
      simpa only [transL, transR, Multiset.cons_zero] using CLLRProvable.parrR h2
  | amp B C ihB ihC =>
      have hB : CLLRProvable {Formula.amp (transL B) (transL C)} {transR B} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.withL0 (transL C) (Γ := 0) ihB
      have hC : CLLRProvable {Formula.amp (transL B) (transL C)} {transR C} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.withL1 (transL B) (Γ := 0) ihC
      simpa only [transL, transR, Multiset.cons_zero] using CLLRProvable.withR (Δ := 0) hB hC
  | oplus B C ihB ihC =>
      have hB : CLLRProvable {transL B} {Formula.oplus (transR B) (transR C)} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.oplusR0 (transR C) (Δ := 0) ihB
      have hC : CLLRProvable {transL C} {Formula.oplus (transR B) (transR C)} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.oplusR1 (transR B) (Δ := 0) ihC
      simpa only [transL, transR, Multiset.cons_zero] using CLLRProvable.oplusL (Γ := 0) hB hC
  | lolli B C ihB ihC =>
      have h1 := CLLRProvable.lolliL (Δ := 0) (Γ' := 0) ihB ihC
      have h2 : CLLRProvable (transL B ::ₘ {Formula.lolli (transR B) (transL C)}) {transR C} := by
        simpa only [Multiset.add_zero, Multiset.zero_add, multiset_pair_swap] using h1
      simpa only [transL, transR, Multiset.cons_zero] using CLLRProvable.lolliR (Δ := 0) h2
  | bang B ih =>
      have h1 : CLLRProvable {Formula.amp (transL B) .one} {transR B} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.withL0 .one (Γ := 0) ih
      have h2 : CLLRProvable {Formula.bang (Formula.amp (transL B) .one)} {transR B} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.bangL (Γ := 0) h1
      have h3 : CLLRProvable (({Formula.amp (transL B) .one} : Multiset _).map .bang)
          (transR B ::ₘ (0 : Multiset _).map .quest) := by
        simpa using h2
      simpa only [transL, transR, Multiset.map_singleton, Multiset.map_zero,
        Multiset.cons_zero] using CLLRProvable.bangR h3
  | quest B ih =>
      have h1 : CLLRProvable {transL B} {Formula.oplus (transR B) .bot} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.oplusR0 .bot (Δ := 0) ih
      have h2 : CLLRProvable {transL B} {Formula.quest (Formula.oplus (transR B) .bot)} := by
        simpa only [Multiset.cons_zero] using CLLRProvable.questR (Δ := 0) h1
      have h3 : CLLRProvable (transL B ::ₘ (0 : Multiset _).map .bang)
          (({Formula.oplus (transR B) .bot} : Multiset _).map .quest) := by
        simpa using h2
      simpa only [transL, transR, Multiset.map_singleton, Multiset.map_zero,
        Multiset.cons_zero] using CLLRProvable.questL h3

/-! ## Auxiliary Symmetric Translation for Lemma `\ref{simulateCLLbyCLLR1}` -/

/-- Auxiliary symmetric translation $s : \mathcal{L} \to \mathcal{L}$ satisfying both
`t_l(A) ⇒ s(A)` and `s(A) ⇒ t_r(A)` in $\mathbf{CLLR}$, allowing direct simulation of
$\mathbf{CLL}$ proofs including `Cut`. -/
private def transSym {α : Type u} : Formula α → Formula α
  | .var p => .var p
  | .one => .one
  | .bot => .bot
  | .top => .top
  | .zero => .zero
  | .neg A => .neg (transSym A)
  | .tensor A B => .tensor (transSym A) (transSym B)
  | .parr A B => .parr (transSym A) (transSym B)
  | .amp A B => .amp (transSym A) (transSym B)
  | .oplus A B => .oplus (transSym A) (transSym B)
  | .lolli A B => .lolli (transSym A) (transSym B)
  | .bang A => .bang (.amp (transSym A) .one)
  | .quest A => .quest (.oplus (transSym A) .bot)

private theorem cllr_bang_one_weaken {α : Type u} (A : Formula α)
    {Γ Δ : Multiset (Formula α)} (h : CLLRProvable Γ Δ) :
    CLLRProvable (Formula.bang (.amp A .one) ::ₘ Γ) Δ :=
  CLLRProvable.bangL (CLLRProvable.withL1 A (CLLRProvable.oneL h))

private theorem cllr_quest_bot_weaken {α : Type u} (A : Formula α)
    {Γ Δ : Multiset (Formula α)} (h : CLLRProvable Γ Δ) :
    CLLRProvable Γ (Formula.quest (.oplus A .bot) ::ₘ Δ) :=
  CLLRProvable.questR (CLLRProvable.oplusR1 A (CLLRProvable.botR h))

private theorem cllr_weaken_sym_contexts {α : Type u} (Γ Δ : Multiset (Formula α))
    {Γ₀ Δ₀ : Multiset (Formula α)} (h : CLLRProvable Γ₀ Δ₀) :
    CLLRProvable (Γ₀ + (Γ.map Formula.bang).map transSym)
      (Δ₀ + (Δ.map Formula.quest).map transSym) := by
  induction Γ using Multiset.induction_on generalizing Γ₀ Δ₀ with
  | empty =>
      induction Δ using Multiset.induction_on generalizing Δ₀ with
      | empty => simpa using h
      | cons B Δ ihΔ =>
          have h1 : CLLRProvable Γ₀ (transSym (.quest B) ::ₘ Δ₀) :=
            cllr_quest_bot_weaken (transSym B) h
          have h2 := ihΔ h1
          simpa only [Multiset.map_zero, Multiset.add_zero, Multiset.map_cons,
            Multiset.cons_add, Multiset.add_cons] using h2
  | cons A Γ ihΓ =>
      have h1 : CLLRProvable (transSym (.bang A) ::ₘ Γ₀) Δ₀ :=
        cllr_bang_one_weaken (transSym A) h
      have h2 := ihΓ h1
      simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h2

private theorem simulateCLLbyCLLR_sym {α : Type u} {Γ Δ : Multiset (Formula α)}
    (h : CLLProvable Γ Δ) : CLLRProvable (Γ.map transSym) (Δ.map transSym) := by
  induction h with
  | id A => simpa using CLLRProvable.id (transSym A)
  | cut A _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add] at ih₁ ih₂ ⊢
      exact CLLRProvable.cut (transSym A) ih₁ ih₂
  | negR _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.negR ih
  | negL _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.negL ih
  | botR _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.botR ih
  | botL => simpa only [Multiset.map_singleton, Multiset.map_zero, transSym] using CLLRProvable.botL
  | oneR => simpa only [Multiset.map_singleton, Multiset.map_zero, transSym] using CLLRProvable.oneR
  | oneL _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.oneL ih
  | topR Γ Δ =>
      simp only [Multiset.map_cons, transSym]
      exact CLLRProvable.topR _ _
  | zeroL Γ Δ =>
      simp only [Multiset.map_cons, transSym]
      exact CLLRProvable.zeroL _ _
  | tensorR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, transSym] at ih₁ ih₂ ⊢
      exact CLLRProvable.tensorR ih₁ ih₂
  | tensorL _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.tensorL ih
  | withR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, transSym] at ih₁ ih₂ ⊢
      exact CLLRProvable.withR ih₁ ih₂
  | withL0 B _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.withL0 (transSym B) ih
  | withL1 A _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.withL1 (transSym A) ih
  | parrR _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.parrR ih
  | parrL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, transSym] at ih₁ ih₂ ⊢
      exact CLLRProvable.parrL ih₁ ih₂
  | oplusR0 B _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.oplusR0 (transSym B) ih
  | oplusR1 A _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.oplusR1 (transSym A) ih
  | oplusL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, transSym] at ih₁ ih₂ ⊢
      exact CLLRProvable.oplusL ih₁ ih₂
  | lolliR _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.lolliR ih
  | lolliL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, transSym] at ih₁ ih₂ ⊢
      exact CLLRProvable.lolliL ih₁ ih₂
  | bangW A _ ih =>
      simp only [Multiset.map_cons, transSym]
      exact cllr_bang_one_weaken (transSym A) ih
  | bangC _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.bangC ih
  | @bangR A Γ Δ _ ih =>
      have h1 : (Γ.map Formula.bang).map transSym =
          (Γ.map fun B => Formula.amp (transSym B) .one).map Formula.bang := by
        simp [Multiset.map_map, Function.comp_def, transSym]
      have h2 : (Δ.map Formula.quest).map transSym =
          (Δ.map fun B => Formula.oplus (transSym B) .bot).map Formula.quest := by
        simp [Multiset.map_map, Function.comp_def, transSym]
      have hone : CLLRProvable ((Γ.map Formula.bang).map transSym)
          (.one ::ₘ (Δ.map Formula.quest).map transSym) := by
        simpa only [Multiset.zero_add, Multiset.singleton_add] using
          cllr_weaken_sym_contexts Γ Δ CLLRProvable.oneR
      rw [Multiset.map_cons] at ih ⊢
      have hwith : CLLRProvable ((Γ.map Formula.bang).map transSym)
          (Formula.amp (transSym A) .one ::ₘ (Δ.map Formula.quest).map transSym) :=
        CLLRProvable.withR ih hone
      rw [h1, h2] at hwith ⊢
      simpa only [transSym] using CLLRProvable.bangR hwith
  | bangL _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.bangL (CLLRProvable.withL0 .one ih)
  | questW A _ ih =>
      simp only [Multiset.map_cons, transSym]
      exact cllr_quest_bot_weaken (transSym A) ih
  | questC _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.questC ih
  | questR _ ih =>
      simp only [Multiset.map_cons, transSym] at ih ⊢
      exact CLLRProvable.questR (CLLRProvable.oplusR0 .bot ih)
  | @questL A Γ Δ _ ih =>
      have h1 : (Γ.map Formula.bang).map transSym =
          (Γ.map fun B => Formula.amp (transSym B) .one).map Formula.bang := by
        simp [Multiset.map_map, Function.comp_def, transSym]
      have h2 : (Δ.map Formula.quest).map transSym =
          (Δ.map fun B => Formula.oplus (transSym B) .bot).map Formula.quest := by
        simp [Multiset.map_map, Function.comp_def, transSym]
      have hbot : CLLRProvable (.bot ::ₘ (Γ.map Formula.bang).map transSym)
          ((Δ.map Formula.quest).map transSym) := by
        simpa only [Multiset.zero_add, Multiset.singleton_add] using
          cllr_weaken_sym_contexts Γ Δ CLLRProvable.botL
      rw [Multiset.map_cons] at ih ⊢
      have hoplus : CLLRProvable (Formula.oplus (transSym A) .bot ::ₘ
          (Γ.map Formula.bang).map transSym) ((Δ.map Formula.quest).map transSym) :=
        CLLRProvable.oplusL ih hbot
      rw [h1, h2] at hoplus ⊢
      simpa only [transSym] using CLLRProvable.questL hoplus

private theorem cllr_transL_sym_and_sym_transR {α : Type u} (A : Formula α) :
    CLLRProvable {transL A} {transSym A} ∧ CLLRProvable {transSym A} {transR A} := by
  induction A with
  | var p => exact ⟨CLLRProvable.id _, CLLRProvable.id _⟩
  | one => exact ⟨CLLRProvable.id _, CLLRProvable.id _⟩
  | bot => exact ⟨CLLRProvable.id _, CLLRProvable.id _⟩
  | top => exact ⟨CLLRProvable.id _, CLLRProvable.id _⟩
  | zero => exact ⟨CLLRProvable.id _, CLLRProvable.id _⟩
  | neg B ih =>
      refine ⟨?_, ?_⟩
      · have h1 : CLLRProvable 0 ((Formula.neg (transSym B)) ::ₘ {transR B}) :=
          CLLRProvable.negR (Γ := 0) (Δ := {transR B}) (by simpa using ih.2)
        have h2 : CLLRProvable 0 (transR B ::ₘ {Formula.neg (transSym B)}) := by
          rwa [multiset_pair_swap] at h1
        simpa only [transL, transSym, Multiset.cons_zero] using CLLRProvable.negL h2
      · have h1 : CLLRProvable 0 ((Formula.neg (transL B)) ::ₘ {transSym B}) :=
          CLLRProvable.negR (Γ := 0) (Δ := {transSym B}) (by simpa using ih.1)
        have h2 : CLLRProvable 0 (transSym B ::ₘ {Formula.neg (transL B)}) := by
          rwa [multiset_pair_swap] at h1
        simpa only [transSym, transR, Multiset.cons_zero] using CLLRProvable.negL h2
  | tensor B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have h1 := CLLRProvable.tensorR (Δ := 0) (Δ' := 0) ihB.1 ihC.1
        have h2 : CLLRProvable (transL B ::ₘ transL C ::ₘ 0)
            {Formula.tensor (transSym B) (transSym C)} := by
          simpa only [Multiset.singleton_add, Multiset.zero_add, Multiset.cons_zero] using h1
        simpa only [transL, transSym, Multiset.cons_zero] using CLLRProvable.tensorL h2
      · have h1 := CLLRProvable.tensorR (Δ := 0) (Δ' := 0) ihB.2 ihC.2
        have h2 : CLLRProvable (transSym B ::ₘ transSym C ::ₘ 0)
            {Formula.tensor (transR B) (transR C)} := by
          simpa only [Multiset.singleton_add, Multiset.zero_add, Multiset.cons_zero] using h1
        simpa only [transSym, transR, Multiset.cons_zero] using CLLRProvable.tensorL h2
  | parr B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have h1 := CLLRProvable.parrL (Γ := 0) (Γ' := 0) ihB.1 ihC.1
        have h2 : CLLRProvable {Formula.parr (transL B) (transL C)}
            (transSym B ::ₘ transSym C ::ₘ 0) := by
          simpa only [Multiset.zero_add, Multiset.singleton_add, Multiset.cons_zero] using h1
        simpa only [transL, transSym, Multiset.cons_zero] using CLLRProvable.parrR h2
      · have h1 := CLLRProvable.parrL (Γ := 0) (Γ' := 0) ihB.2 ihC.2
        have h2 : CLLRProvable {Formula.parr (transSym B) (transSym C)}
            (transR B ::ₘ transR C ::ₘ 0) := by
          simpa only [Multiset.zero_add, Multiset.singleton_add, Multiset.cons_zero] using h1
        simpa only [transSym, transR, Multiset.cons_zero] using CLLRProvable.parrR h2
  | amp B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have hB : CLLRProvable {Formula.amp (transL B) (transL C)} {transSym B} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.withL0 (transL C) (Γ := 0) ihB.1
        have hC : CLLRProvable {Formula.amp (transL B) (transL C)} {transSym C} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.withL1 (transL B) (Γ := 0) ihC.1
        simpa only [transL, transSym, Multiset.cons_zero] using CLLRProvable.withR (Δ := 0) hB hC
      · have hB : CLLRProvable {Formula.amp (transSym B) (transSym C)} {transR B} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.withL0 (transSym C) (Γ := 0) ihB.2
        have hC : CLLRProvable {Formula.amp (transSym B) (transSym C)} {transR C} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.withL1 (transSym B) (Γ := 0) ihC.2
        simpa only [transSym, transR, Multiset.cons_zero] using CLLRProvable.withR (Δ := 0) hB hC
  | oplus B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have hB : CLLRProvable {transL B} {Formula.oplus (transSym B) (transSym C)} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.oplusR0 (transSym C) (Δ := 0) ihB.1
        have hC : CLLRProvable {transL C} {Formula.oplus (transSym B) (transSym C)} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.oplusR1 (transSym B) (Δ := 0) ihC.1
        simpa only [transL, transSym, Multiset.cons_zero] using CLLRProvable.oplusL (Γ := 0) hB hC
      · have hB : CLLRProvable {transSym B} {Formula.oplus (transR B) (transR C)} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.oplusR0 (transR C) (Δ := 0) ihB.2
        have hC : CLLRProvable {transSym C} {Formula.oplus (transR B) (transR C)} := by
          simpa only [Multiset.cons_zero] using CLLRProvable.oplusR1 (transR B) (Δ := 0) ihC.2
        simpa only [transSym, transR, Multiset.cons_zero] using CLLRProvable.oplusL (Γ := 0) hB hC
  | lolli B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have h1 := CLLRProvable.lolliL (Δ := 0) (Γ' := 0) ihB.2 ihC.1
        have h2 : CLLRProvable (transSym B ::ₘ {Formula.lolli (transR B) (transL C)})
            {transSym C} := by
          simpa only [Multiset.add_zero, Multiset.zero_add, multiset_pair_swap] using h1
        simpa only [transL, transSym, Multiset.cons_zero] using CLLRProvable.lolliR (Δ := 0) h2
      · have h1 := CLLRProvable.lolliL (Δ := 0) (Γ' := 0) ihB.1 ihC.2
        have h2 : CLLRProvable (transL B ::ₘ {Formula.lolli (transSym B) (transSym C)})
            {transR C} := by
          simpa only [Multiset.add_zero, Multiset.zero_add, multiset_pair_swap] using h1
        simpa only [transSym, transR, Multiset.cons_zero] using CLLRProvable.lolliR (Δ := 0) h2
  | bang B ih =>
      refine ⟨?_, ?_⟩
      · have h1 : CLLRProvable {Formula.bang (Formula.amp (transL B) .one)} {transSym B} := by
          simpa only [Multiset.cons_zero] using
            CLLRProvable.bangL (CLLRProvable.withL0 .one (Γ := 0) ih.1)
        have h2 : CLLRProvable {Formula.bang (Formula.amp (transL B) .one)} {.one} := by
          simpa only [Multiset.cons_zero] using
            cllr_bang_one_weaken (transL B) CLLRProvable.oneR
        have h3 : CLLRProvable (({Formula.amp (transL B) .one} : Multiset _).map .bang)
            (Formula.amp (transSym B) .one ::ₘ (0 : Multiset _).map .quest) := by
          simpa using CLLRProvable.withR (Δ := 0) h1 h2
        simpa only [transL, transSym, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLRProvable.bangR h3
      · have h1 : CLLRProvable {Formula.bang (Formula.amp (transSym B) .one)} {transR B} := by
          simpa only [Multiset.cons_zero] using
            CLLRProvable.bangL (CLLRProvable.withL0 .one (Γ := 0) ih.2)
        have h2 : CLLRProvable (({Formula.amp (transSym B) .one} : Multiset _).map .bang)
            (transR B ::ₘ (0 : Multiset _).map .quest) := by
          simpa using h1
        simpa only [transSym, transR, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLRProvable.bangR h2
  | quest B ih =>
      refine ⟨?_, ?_⟩
      · have h1 : CLLRProvable {transL B}
            {Formula.quest (Formula.oplus (transSym B) .bot)} := by
          simpa only [Multiset.cons_zero] using
            CLLRProvable.questR (CLLRProvable.oplusR0 .bot (Δ := 0) ih.1)
        have h2 : CLLRProvable (transL B ::ₘ (0 : Multiset _).map .bang)
            (({Formula.oplus (transSym B) .bot} : Multiset _).map .quest) := by
          simpa using h1
        simpa only [transL, transSym, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLRProvable.questL h2
      · have h1 : CLLRProvable {transSym B}
            {Formula.quest (Formula.oplus (transR B) .bot)} := by
          simpa only [Multiset.cons_zero] using
            CLLRProvable.questR (CLLRProvable.oplusR0 .bot (Δ := 0) ih.2)
        have h2 : CLLRProvable {.bot} {Formula.quest (Formula.oplus (transR B) .bot)} := by
          simpa only [Multiset.cons_zero] using
            cllr_quest_bot_weaken (transR B) CLLRProvable.botL
        have h3 : CLLRProvable (Formula.oplus (transSym B) .bot ::ₘ (0 : Multiset _).map .bang)
            (({Formula.oplus (transR B) .bot} : Multiset _).map .quest) := by
          simpa using CLLRProvable.oplusL (Γ := 0) h1 h2
        simpa only [transSym, transR, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLRProvable.questL h3

/-! ## Lemma `\ref{simulateCLLbyCLLR1}` (`main.tex:448-480`) -/

/-- **Lemma `\ref{simulateCLLbyCLLR1}`** (`main.tex:448-450` of `arXiv:2509.00644`): if
$\Gamma \Rightarrow \Delta$ is provable in $\mathbf{CLL}$, then
$t_l[\Gamma] \Rightarrow t_r[\Delta]$ is provable in $\mathbf{CLLR}$. -/
theorem lemma_simulateCLLbyCLLR1 {α : Type u} {Γ Δ : Multiset (Formula α)}
    (h : CLLProvable Γ Δ) : CLLRProvable (Γ.map transL) (Δ.map transR) := by
  have h1 : CLLRProvable (0 + Γ.map transSym) (Δ.map transSym) := by
    simpa only [Multiset.zero_add] using simulateCLLbyCLLR_sym h
  have h2 : CLLRProvable (Γ.map transL) (0 + Δ.map transSym) := by
    simpa only [Multiset.zero_add] using
      CLLRProvable.cut_map_left transSym transL
        (fun A => (cllr_transL_sym_and_sym_transR A).1) h1
  simpa only [Multiset.zero_add] using
    CLLRProvable.cut_map_right transSym transR
      (fun A => (cllr_transL_sym_and_sym_transR A).2) h2

/-! ## Proposition `\ref{equivalence}` (`main.tex:482-514`) -/

/-- **Proposition `\ref{equivalence}`** (`main.tex:482-484` of `arXiv:2509.00644`): for every
formula $A \in \mathcal{L}$, both $A \Rightarrow t_l(A)$ and $t_r(A) \Rightarrow A$ are provable
in $\mathbf{CLL}$. -/
theorem proposition_equivalence {α : Type u} (A : Formula α) :
    CLLProvable {A} {transL A} ∧ CLLProvable {transR A} {A} := by
  induction A with
  | var p => exact ⟨CLLProvable.id _, CLLProvable.id _⟩
  | one => exact ⟨CLLProvable.id _, CLLProvable.id _⟩
  | bot => exact ⟨CLLProvable.id _, CLLProvable.id _⟩
  | top => exact ⟨CLLProvable.id _, CLLProvable.id _⟩
  | zero => exact ⟨CLLProvable.id _, CLLProvable.id _⟩
  | neg B ih =>
      refine ⟨?_, ?_⟩
      · have h1 : CLLProvable 0 ((Formula.neg (transR B)) ::ₘ {B}) :=
          CLLProvable.negR (Γ := 0) (Δ := {B}) (by simpa using ih.2)
        have h3 : CLLProvable 0 (B ::ₘ {Formula.neg (transR B)}) := by
          rwa [multiset_pair_swap] at h1
        simpa only [transL, Multiset.cons_zero] using CLLProvable.negL h3
      · have h1 : CLLProvable 0 ((Formula.neg B) ::ₘ {transL B}) :=
          CLLProvable.negR (Γ := 0) (Δ := {transL B}) (by simpa using ih.1)
        have h3 : CLLProvable 0 (transL B ::ₘ {Formula.neg B}) := by
          rwa [multiset_pair_swap] at h1
        simpa only [transR, Multiset.cons_zero] using CLLProvable.negL h3
  | tensor B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have h1 := CLLProvable.tensorR (Δ := 0) (Δ' := 0) ihB.1 ihC.1
        have h2 : CLLProvable (B ::ₘ C ::ₘ 0) {Formula.tensor (transL B) (transL C)} := by
          simpa only [Multiset.singleton_add, Multiset.zero_add, Multiset.cons_zero] using h1
        simpa only [transL, Multiset.cons_zero] using CLLProvable.tensorL h2
      · have h1 := CLLProvable.tensorR (Δ := 0) (Δ' := 0) ihB.2 ihC.2
        have h2 : CLLProvable (transR B ::ₘ transR C ::ₘ 0) {Formula.tensor B C} := by
          simpa only [Multiset.singleton_add, Multiset.zero_add, Multiset.cons_zero] using h1
        simpa only [transR, Multiset.cons_zero] using CLLProvable.tensorL h2
  | parr B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have h1 := CLLProvable.parrL (Γ := 0) (Γ' := 0) ihB.1 ihC.1
        have h2 : CLLProvable {Formula.parr B C} (transL B ::ₘ transL C ::ₘ 0) := by
          simpa only [Multiset.zero_add, Multiset.singleton_add, Multiset.cons_zero] using h1
        simpa only [transL, Multiset.cons_zero] using CLLProvable.parrR h2
      · have h1 := CLLProvable.parrL (Γ := 0) (Γ' := 0) ihB.2 ihC.2
        have h2 : CLLProvable {Formula.parr (transR B) (transR C)} (B ::ₘ C ::ₘ 0) := by
          simpa only [Multiset.zero_add, Multiset.singleton_add, Multiset.cons_zero] using h1
        simpa only [transR, Multiset.cons_zero] using CLLProvable.parrR h2
  | amp B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have hB : CLLProvable {Formula.amp B C} {transL B} := by
          simpa only [Multiset.cons_zero] using CLLProvable.withL0 C (Γ := 0) ihB.1
        have hC : CLLProvable {Formula.amp B C} {transL C} := by
          simpa only [Multiset.cons_zero] using CLLProvable.withL1 B (Γ := 0) ihC.1
        simpa only [transL, Multiset.cons_zero] using CLLProvable.withR (Δ := 0) hB hC
      · have hB : CLLProvable {Formula.amp (transR B) (transR C)} {B} := by
          simpa only [Multiset.cons_zero] using CLLProvable.withL0 (transR C) (Γ := 0) ihB.2
        have hC : CLLProvable {Formula.amp (transR B) (transR C)} {C} := by
          simpa only [Multiset.cons_zero] using CLLProvable.withL1 (transR B) (Γ := 0) ihC.2
        simpa only [transR, Multiset.cons_zero] using CLLProvable.withR (Δ := 0) hB hC
  | oplus B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have hB : CLLProvable {B} {Formula.oplus (transL B) (transL C)} := by
          simpa only [Multiset.cons_zero] using CLLProvable.oplusR0 (transL C) (Δ := 0) ihB.1
        have hC : CLLProvable {C} {Formula.oplus (transL B) (transL C)} := by
          simpa only [Multiset.cons_zero] using CLLProvable.oplusR1 (transL B) (Δ := 0) ihC.1
        simpa only [transL, Multiset.cons_zero] using CLLProvable.oplusL (Γ := 0) hB hC
      · have hB : CLLProvable {transR B} {Formula.oplus B C} := by
          simpa only [Multiset.cons_zero] using CLLProvable.oplusR0 C (Δ := 0) ihB.2
        have hC : CLLProvable {transR C} {Formula.oplus B C} := by
          simpa only [Multiset.cons_zero] using CLLProvable.oplusR1 B (Δ := 0) ihC.2
        simpa only [transR, Multiset.cons_zero] using CLLProvable.oplusL (Γ := 0) hB hC
  | lolli B C ihB ihC =>
      refine ⟨?_, ?_⟩
      · have h1 := CLLProvable.lolliL (Δ := 0) (Γ' := 0) ihB.2 ihC.1
        have h2 : CLLProvable (transR B ::ₘ {Formula.lolli B C}) {transL C} := by
          simpa only [Multiset.add_zero, Multiset.zero_add, multiset_pair_swap] using h1
        simpa only [transL, Multiset.cons_zero] using CLLProvable.lolliR (Δ := 0) h2
      · have h1 := CLLProvable.lolliL (Δ := 0) (Γ' := 0) ihB.1 ihC.2
        have h2 : CLLProvable (B ::ₘ {Formula.lolli (transL B) (transR C)}) {C} := by
          simpa only [Multiset.add_zero, Multiset.zero_add, multiset_pair_swap] using h1
        simpa only [transR, Multiset.cons_zero] using CLLProvable.lolliR (Δ := 0) h2
  | bang B ih =>
      refine ⟨?_, ?_⟩
      · have h1 : CLLProvable {Formula.bang B} {transL B} := by
          simpa only [Multiset.cons_zero] using CLLProvable.bangL (Γ := 0) ih.1
        have h2 : CLLProvable {Formula.bang B} {.one} := by
          simpa only [Multiset.cons_zero] using CLLProvable.bangW B CLLProvable.oneR
        have h3 : CLLProvable (({B} : Multiset _).map .bang)
            (Formula.amp (transL B) .one ::ₘ (0 : Multiset _).map .quest) := by
          simpa using CLLProvable.withR (Δ := 0) h1 h2
        simpa only [transL, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLProvable.bangR h3
      · have h1 : CLLProvable {Formula.bang (transR B)} {B} := by
          simpa only [Multiset.cons_zero] using CLLProvable.bangL (Γ := 0) ih.2
        have h2 : CLLProvable (({transR B} : Multiset _).map .bang)
            (B ::ₘ (0 : Multiset _).map .quest) := by
          simpa using h1
        simpa only [transR, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLProvable.bangR h2
  | quest B ih =>
      refine ⟨?_, ?_⟩
      · have h1 : CLLProvable {B} {Formula.quest (transL B)} := by
          simpa only [Multiset.cons_zero] using CLLProvable.questR (Δ := 0) ih.1
        have h2 : CLLProvable (B ::ₘ (0 : Multiset _).map .bang)
            (({transL B} : Multiset _).map .quest) := by
          simpa using h1
        simpa only [transL, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLProvable.questL h2
      · have h1 : CLLProvable {transR B} {Formula.quest B} := by
          simpa only [Multiset.cons_zero] using CLLProvable.questR (Δ := 0) ih.2
        have h2 : CLLProvable {.bot} {Formula.quest B} := by
          simpa only [Multiset.cons_zero] using CLLProvable.questW B CLLProvable.botL
        have h3 : CLLProvable (Formula.oplus (transR B) .bot ::ₘ (0 : Multiset _).map .bang)
            (({B} : Multiset _).map .quest) := by
          simpa using CLLProvable.oplusL (Γ := 0) h1 h2
        simpa only [transR, Multiset.map_singleton, Multiset.map_zero,
          Multiset.cons_zero] using CLLProvable.questL h3

/-! ## Lemma `\ref{simulateCLLbyCLLR2}` and Corollary (`main.tex:516-528`) -/

/-- **Lemma `\ref{simulateCLLbyCLLR2}`** (`main.tex:516-518` of `arXiv:2509.00644`): if
$t_l[\Gamma] \Rightarrow t_r[\Delta]$ is provable in $\mathbf{CLLR}$, then
$\Gamma \Rightarrow \Delta$ is provable in $\mathbf{CLL}$. -/
theorem lemma_simulateCLLbyCLLR2 {α : Type u} {Γ Δ : Multiset (Formula α)}
    (h : CLLRProvable (Γ.map transL) (Δ.map transR)) : CLLProvable Γ Δ := by
  have h1 : CLLProvable (0 + Γ.map transL) (Δ.map transR) := by
    simpa only [Multiset.zero_add] using h.toCLL
  have h2 : CLLProvable Γ (0 + Δ.map transR) := by
    simpa only [Multiset.zero_add, Multiset.map_id] using
      CLLProvable.cut_map_left transL id (fun A => (proposition_equivalence A).1) h1
  simpa only [Multiset.zero_add, Multiset.map_id] using
    CLLProvable.cut_map_right transR id (fun A => (proposition_equivalence A).2) h2

/-- **Corollary** (`main.tex:526-528` of `arXiv:2509.00644`):
$t_l[\Gamma] \Rightarrow t_r[\Delta]$ is provable in $\mathbf{CLLR}$ if and only if
$\Gamma \Rightarrow \Delta$ is provable in $\mathbf{CLL}$. -/
theorem corollary_cllr_iff_cll {α : Type u} (Γ Δ : Multiset (Formula α)) :
    CLLRProvable (Γ.map transL) (Δ.map transR) ↔ CLLProvable Γ Δ :=
  ⟨lemma_simulateCLLbyCLLR2, lemma_simulateCLLbyCLLR1⟩

end Papers.arxiv_2509_00644
