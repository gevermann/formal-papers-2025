module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.MatchingGluing
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Associativity, Disjoint Sum, and Involution Product Orbit Counts for Matching Gluing

Associativity (`glueMatching_sumAssoc`, `glueLoopCount_sumAssoc`), disjoint sum
(`sumPerfectMatching`, `glueMatching_sumPerfectMatching`, `glueLoopCount_sumPerfectMatching`),
and the fixed-point-free involution product orbit count (`orbitCount_involutive_mul_div_two`).

## Main declarations

* `Papers.arxiv_2508_10410.glueMatching_sumAssoc`, `glueLoopCount_sumAssoc`: associativity of
  sequential matching gluing.
* `Papers.arxiv_2508_10410.sumPerfectMatching`, `glueMatching_sumPerfectMatching`,
  `glueLoopCount_sumPerfectMatching`: disjoint sum compatibility.
* `Papers.arxiv_2508_10410.orbitCount_involutive_mul_div_two`: orbit count of `I * G` expressed
  via `glueLoopCount`.

## Source correspondence

* Supporting combinatorial infrastructure for `main.tex`
  (`\label{sec:tangle framework}`, Definition 4.1, and Lemma 4.5).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm

section GluingAlgebra

private def GlueBridge {α β γ : Type*} [Fintype γ]
    (E : PerfectMatching ((α ⊕ β) ⊕ γ)) (Iβ : Perm β) (Iγ : Perm γ)
    (hIγ : ∀ c, Iγ (Iγ c) = c) (hIγne : ∀ c, Iγ c ≠ c) :
    ((α ⊕ β) ⊕ γ) → ((α ⊕ β) ⊕ γ) → Prop
  | .inl a, .inl b => Relation.EqvGen (GlueRel (glueMatching E Iγ hIγ hIγne) Iβ) a b
  | .inl a, .inr c => ∃ b, Relation.EqvGen (GlueRel (glueMatching E Iγ hIγ hIγne) Iβ) a b ∧
      Relation.EqvGen (GlueRel E Iγ) (.inl b) (.inr c)
  | .inr c, .inl b => ∃ a, Relation.EqvGen (GlueRel E Iγ) (.inr c) (.inl a) ∧
      Relation.EqvGen (GlueRel (glueMatching E Iγ hIγ hIγne) Iβ) a b
  | .inr c₁, .inr c₂ => Relation.EqvGen (GlueRel E Iγ) (.inr c₁) (.inr c₂) ∨
      ∃ a b, Relation.EqvGen (GlueRel E Iγ) (.inr c₁) (.inl a) ∧
        Relation.EqvGen (GlueRel (glueMatching E Iγ hIγ hIγne) Iβ) a b ∧
        Relation.EqvGen (GlueRel E Iγ) (.inl b) (.inr c₂)

private theorem eqvGen_glueRel_sumAssoc_iff_bridge {α β γ : Type*} [Fintype γ]
    (E : PerfectMatching ((α ⊕ β) ⊕ γ)) (Iβ : Perm β) (Iγ : Perm γ)
    (hIγ : ∀ c, Iγ (Iγ c) = c) (hIγne : ∀ c, Iγ c ≠ c) (w₁ w₂ : (α ⊕ β) ⊕ γ) :
    GlueBridge E Iβ Iγ hIγ hIγne w₁ w₂ ↔
      Relation.EqvGen (GlueRel (congrPM (Equiv.sumAssoc α β γ) E) (Perm.sumCongr Iβ Iγ))
        (Equiv.sumAssoc α β γ w₁) (Equiv.sumAssoc α β γ w₂) := by
  let e := Equiv.sumAssoc α β γ
  let E' : PerfectMatching (α ⊕ (β ⊕ γ)) := congrPM e E
  let Iβγ := Perm.sumCongr Iβ Iγ
  let E₁ := glueMatching E Iγ hIγ hIγne
  have hlift : ∀ z₁ z₂ : (α ⊕ β) ⊕ γ,
      Relation.EqvGen (GlueRel E Iγ) z₁ z₂ →
      Relation.EqvGen (GlueRel E' Iβγ) (e z₁) (e z₂) := by
    intro z₁ z₂ hw
    induction hw with
    | rel a b hab =>
        rcases hab with hab | hab
        · rw [hab]
          rcases a with u | c
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · rw [hab]
          exact Relation.EqvGen.rel _ _ (Or.inr (by simp [E']))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hlift₁ : ∀ u v : α ⊕ β,
      Relation.EqvGen (GlueRel E₁ Iβ) u v →
      Relation.EqvGen (GlueRel E' Iβγ) (e (.inl u)) (e (.inl v)) := by
    intro u v huv
    induction huv with
    | rel a b hab =>
        rcases hab with hab | hab
        · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
          rw [hab]
          rcases a with x | y <;> rfl
        · rw [hab]
          exact hlift (.inl a) (.inl _)
            ((eqvGen_glueRel_inl_inl_iff E Iγ hIγ hIγne a _).mpr (Or.inr rfl))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  constructor
  · rcases w₁ with a | c₁ <;> rcases w₂ with b | c₂
    · exact hlift₁ a b
    · rintro ⟨x, h1, h2⟩
      exact Relation.EqvGen.trans _ _ _ (hlift₁ a x h1) (hlift (.inl x) (.inr c₂) h2)
    · rintro ⟨x, h1, h2⟩
      exact Relation.EqvGen.trans _ _ _ (hlift (.inr c₁) (.inl x) h1) (hlift₁ x b h2)
    · rintro (h | ⟨x, y, h1, h2, h3⟩)
      · exact hlift (.inr c₁) (.inr c₂) h
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _ (hlift (.inr c₁) (.inl x) h1) (hlift₁ x y h2))
          (hlift (.inl y) (.inr c₂) h3)
  · intro h
    have hE₁_rel : ∀ a b : α ⊕ β,
        Relation.EqvGen (GlueRel E Iγ) (.inl a) (.inl b) →
        Relation.EqvGen (GlueRel E₁ Iβ) a b := by
      intro a b hab
      rcases (eqvGen_glueRel_inl_inl_iff E Iγ hIγ hIγne a b).mp hab with rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    have hBridge_refl : ∀ w, GlueBridge E Iβ Iγ hIγ hIγne w w := by
      rintro (a | c)
      · exact Relation.EqvGen.refl _
      · exact Or.inl (Relation.EqvGen.refl _)
    have hBridge_symm : ∀ z₁ z₂,
        GlueBridge E Iβ Iγ hIγ hIγne z₁ z₂ → GlueBridge E Iβ Iγ hIγ hIγne z₂ z₁ := by
      rintro (a | c₁) (b | c₂) h
      · exact Relation.EqvGen.symm _ _ h
      · rcases h with ⟨x, h1, h2⟩
        exact ⟨x, Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩
      · rcases h with ⟨x, h1, h2⟩
        exact ⟨x, Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩
      · rcases h with h | ⟨x, y, h1, h2, h3⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr ⟨y, x, Relation.EqvGen.symm _ _ h3,
            Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩
    have hBridge_trans : ∀ z₁ z₂ z₃,
        GlueBridge E Iβ Iγ hIγ hIγne z₁ z₂ →
        GlueBridge E Iβ Iγ hIγ hIγne z₂ z₃ →
        GlueBridge E Iβ Iγ hIγ hIγne z₁ z₃ := by
      rintro (a | c₁) (b | c₂) (d | c₃) h12 h23
      · exact Relation.EqvGen.trans _ _ _ h12 h23
      · rcases h23 with ⟨x, h2, h3⟩
        exact ⟨x, Relation.EqvGen.trans _ _ _ h12 h2, h3⟩
      · rcases h12 with ⟨x, h1, h2⟩
        rcases h23 with ⟨y, h3, h4⟩
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _ h1 (hE₁_rel x y (Relation.EqvGen.trans _ _ _ h2 h3))) h4
      · rcases h12 with ⟨x, h1, h2⟩
        rcases h23 with h23 | ⟨y, z, h3, h4, h5⟩
        · exact ⟨x, h1, Relation.EqvGen.trans _ _ _ h2 h23⟩
        · exact ⟨z, Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.trans _ _ _ h1 (hE₁_rel x y (Relation.EqvGen.trans _ _ _ h2 h3))) h4,
            h5⟩
      · rcases h12 with ⟨x, h1, h2⟩
        exact ⟨x, h1, Relation.EqvGen.trans _ _ _ h2 h23⟩
      · rcases h12 with ⟨x, h1, h2⟩
        rcases h23 with ⟨y, h3, h4⟩
        exact Or.inr ⟨x, y, h1, Relation.EqvGen.trans _ _ _ h2 h3, h4⟩
      · rcases h23 with ⟨z, h4, h5⟩
        rcases h12 with h12 | ⟨x, y, h1, h2, h3⟩
        · exact ⟨z, Relation.EqvGen.trans _ _ _ h12 h4, h5⟩
        · exact ⟨x, h1, Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.trans _ _ _ h2 (hE₁_rel y z (Relation.EqvGen.trans _ _ _ h3 h4))) h5⟩
      · rcases h12 with h12 | ⟨x, y, h1, h2, h3⟩
        · rcases h23 with h23 | ⟨z, w, h4, h5, h6⟩
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h12 h23)
          · exact Or.inr ⟨z, w, Relation.EqvGen.trans _ _ _ h12 h4, h5, h6⟩
        · rcases h23 with h23 | ⟨z, w, h4, h5, h6⟩
          · exact Or.inr ⟨x, y, h1, h2, Relation.EqvGen.trans _ _ _ h3 h23⟩
          · exact Or.inr ⟨x, w, h1,
              Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.trans _ _ _ h2 (hE₁_rel y z (Relation.EqvGen.trans _ _ _ h3 h4)))
                h5,
              h6⟩
    have hBridge_step : ∀ z₁ z₂ : α ⊕ (β ⊕ γ),
        Relation.EqvGen (GlueRel E' Iβγ) z₁ z₂ →
        GlueBridge E Iβ Iγ hIγ hIγne (e.symm z₁) (e.symm z₂) := by
      intro z₁ z₂ hz
      induction hz with
      | refl a => exact hBridge_refl _
      | symm a b _ ih => exact hBridge_symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact hBridge_trans _ _ _ ih₁ ih₂
      | rel a b hab =>
          rcases hab with hab | hab
          · rw [hab]
            rcases a with x | (y | c)
            · exact hBridge_refl (.inl (.inl x))
            · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
            · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl rfl))
          · rw [hab]
            have hrelE : Relation.EqvGen (GlueRel E Iγ) (e.symm a) (E.val (e.symm a)) :=
              Relation.EqvGen.rel _ _ (Or.inr rfl)
            have heq : e.symm (E'.val a) = E.val (e.symm a) := e.symm_apply_apply _
            rw [heq]
            generalize hu : e.symm a = w₁ at hrelE ⊢
            generalize hv : E.val w₁ = w₂ at hrelE ⊢
            rcases w₁ with u | c₁ <;> rcases w₂ with v | c₂
            · exact hE₁_rel u v hrelE
            · exact ⟨u, Relation.EqvGen.refl _, hrelE⟩
            · exact ⟨v, hrelE, Relation.EqvGen.refl _⟩
            · exact Or.inl hrelE
    simpa [e] using hBridge_step (e w₁) (e w₂) h

private theorem eqvGen_glueRel_sumAssoc_iff {α β γ : Type*} [Fintype γ]
    (E : PerfectMatching ((α ⊕ β) ⊕ γ)) (Iβ : Perm β) (Iγ : Perm γ)
    (hIγ : ∀ c, Iγ (Iγ c) = c) (hIγne : ∀ c, Iγ c ≠ c) (u v : α ⊕ β) :
    Relation.EqvGen (GlueRel (glueMatching E Iγ hIγ hIγne) Iβ) u v ↔
      Relation.EqvGen (GlueRel (congrPM (Equiv.sumAssoc α β γ) E) (Perm.sumCongr Iβ Iγ))
        (Equiv.sumAssoc α β γ (.inl u)) (Equiv.sumAssoc α β γ (.inl v)) :=
  eqvGen_glueRel_sumAssoc_iff_bridge E Iβ Iγ hIγ hIγne (.inl u) (.inl v)

theorem glueMatching_sumAssoc {α β γ : Type*} [Fintype β] [Fintype γ]
    (E : PerfectMatching ((α ⊕ β) ⊕ γ)) (Iβ : Perm β) (Iγ : Perm γ)
    (hIβ : ∀ b, Iβ (Iβ b) = b) (hIβne : ∀ b, Iβ b ≠ b)
    (hIγ : ∀ c, Iγ (Iγ c) = c) (hIγne : ∀ c, Iγ c ≠ c)
    (hIβγ : ∀ x, Perm.sumCongr Iβ Iγ (Perm.sumCongr Iβ Iγ x) = x)
    (hIβγne : ∀ x, Perm.sumCongr Iβ Iγ x ≠ x) :
    glueMatching (glueMatching E Iγ hIγ hIγne) Iβ hIβ hIβne =
      glueMatching (congrPM (Equiv.sumAssoc α β γ) E) (Perm.sumCongr Iβ Iγ) hIβγ hIβγne := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  have h1 : Relation.EqvGen (GlueRel (glueMatching E Iγ hIγ hIγne) Iβ) (.inl x)
      (.inl ((glueMatching (glueMatching E Iγ hIγ hIγne) Iβ hIβ hIβne).val x)) :=
    (eqvGen_glueRel_inl_inl_iff (glueMatching E Iγ hIγ hIγne) Iβ hIβ hIβne x _).mpr (Or.inr rfl)
  have h2 := (eqvGen_glueRel_sumAssoc_iff E Iβ Iγ hIγ hIγne (.inl x) (.inl _)).mp h1
  rcases (eqvGen_glueRel_inl_inl_iff (congrPM (Equiv.sumAssoc α β γ) E)
      (Perm.sumCongr Iβ Iγ) hIβγ hIβγne x _).mp h2 with heq | heq
  · exact False.elim ((glueMatching (glueMatching E Iγ hIγ hIγne) Iβ hIβ hIβne).apply_ne x heq)
  · exact heq

private theorem sameCycle_iff_eq_or_apply_of_involutive {α : Type*} (f : Perm α)
    (hf : ∀ x, f (f x) = x) (x y : α) :
    f.SameCycle x y ↔ y = x ∨ y = f x := by
  have hev : ∀ (q : ℕ) (z : α), (f ^ (q + q)) z = z := by
    intro q; induction q with
    | zero => intro z; rfl
    | succ q ih =>
        intro z
        rw [show q + 1 + (q + 1) = (q + q) + 2 by omega, pow_add, Perm.mul_apply, ih,
          pow_two, Perm.mul_apply, hf]
  have hodd : ∀ (q : ℕ) (z : α), (f ^ (2 * q + 1)) z = f z := by
    intro q; induction q with
    | zero => intro z; simp
    | succ q ih =>
        intro z
        rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega, pow_add, Perm.mul_apply, ih,
          pow_two, Perm.mul_apply, hf]
  constructor
  · rintro ⟨k, hk⟩; cases k with
    | ofNat n =>
        change (f ^ n) x = y at hk
        rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [hev] at hk; exact Or.inl hk.symm
        · rw [hodd] at hk; exact Or.inr hk.symm
    | negSucc n =>
        rw [zpow_negSucc, Perm.inv_eq_iff_eq] at hk
        rcases Nat.even_or_odd (n + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
        · rw [hq, hev] at hk; exact Or.inl hk.symm
        · rw [hq, hodd] at hk; rw [hk, hf]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

theorem glueLoopCount_sumAssoc {α β γ : Type*} [Finite α] [Fintype β] [Fintype γ]
    (rankβ : β → ℕ) (hrankβ : Function.Injective rankβ)
    (rankγ : γ → ℕ) (hrankγ : Function.Injective rankγ)
    (rankβγ : β ⊕ γ → ℕ) (hrankβγ : Function.Injective rankβγ)
    (E : PerfectMatching ((α ⊕ β) ⊕ γ)) (Iβ : Perm β) (Iγ : Perm γ)
    (hIβ : ∀ b, Iβ (Iβ b) = b) (hIβne : ∀ b, Iβ b ≠ b)
    (hIγ : ∀ c, Iγ (Iγ c) = c) (hIγne : ∀ c, Iγ c ≠ c) :
    glueLoopCount rankγ E Iγ + glueLoopCount rankβ (glueMatching E Iγ hIγ hIγne) Iβ =
      glueLoopCount rankβγ (congrPM (Equiv.sumAssoc α β γ) E) (Perm.sumCongr Iβ Iγ) := by
  classical
  let _ := Fintype.ofFinite α
  let e := Equiv.sumAssoc α β γ
  let E' := congrPM e E
  let Iβγ := Perm.sumCongr Iβ Iγ
  let E₁ := glueMatching E Iγ hIγ hIγne
  let Q' := Quotient (Relation.EqvGen.setoid (GlueRel E' Iβγ))
  let Q₀ := Quotient (Relation.EqvGen.setoid (GlueRel E Iγ))
  let isAB' : Q' → Prop := fun q ↦ ∃ u : α ⊕ β, (⟦e (.inl u)⟧ : Q') = q
  let isAB₀ : Q₀ → Prop := fun q ↦ ∃ u : α ⊕ β, (⟦.inl u⟧ : Q₀) = q
  have hIβγ : ∀ x, Iβγ (Iβγ x) = x := fun x ↦ by rcases x with b | c <;> simp [Iβγ, hIβ, hIγ]
  have hIβγne : ∀ x, Iβγ x ≠ x := fun x hx ↦ by
    rcases x with b | c
    · exact hIβne b (Sum.inl.inj hx)
    · exact hIγne c (Sum.inr.inj hx)
  have hsplit' : Nat.card Q' = Nat.card {q : Q' // isAB' q} + Nat.card {q : Q' // ¬ isAB' q} := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl isAB').symm
  have hsplit₀ : Nat.card Q₀ = Nat.card {q : Q₀ // isAB₀ q} + Nat.card {q : Q₀ // ¬ isAB₀ q} := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl isAB₀).symm
  have h_in : Nat.card {q : Q' // isAB' q} = Fintype.card α / 2 + glueLoopCount rankβ E₁ Iβ := by
    let eIn : Quotient (Relation.EqvGen.setoid (GlueRel E₁ Iβ)) ≃ {q : Q' // isAB' q} :=
      Equiv.ofBijective
        (Quotient.lift (fun u : α ⊕ β ↦ (⟨⟦e (.inl u)⟧, ⟨u, rfl⟩⟩ : {q : Q' // isAB' q}))
          (fun u v huv ↦ Subtype.ext
            (Quotient.sound ((eqvGen_glueRel_sumAssoc_iff E Iβ Iγ hIγ hIγne u v).mp huv))))
        ⟨fun a b hab ↦ by
           induction a using Quotient.ind with | _ u
           induction b using Quotient.ind with | _ v
           exact Quotient.sound ((eqvGen_glueRel_sumAssoc_iff E Iβ Iγ hIγ hIγne u v).mpr
             (Quotient.exact (Subtype.ext_iff.mp hab))),
         fun ⟨q, ⟨u, hu⟩⟩ ↦ ⟨⟦u⟧, Subtype.ext hu⟩⟩
    rw [← Nat.card_congr eIn]
    exact card_quotient_glueRel rankβ hrankβ E₁ Iβ hIβ hIβne
  have h_ab₀ : Nat.card {q : Q₀ // isAB₀ q} = Fintype.card (α ⊕ β) / 2 := by
    have hrel : ∀ u v : α ⊕ β, E₁.val.SameCycle u v ↔ (⟦.inl u⟧ : Q₀) = ⟦.inl v⟧ := by
      intro u v
      rw [sameCycle_iff_eq_or_apply_of_involutive E₁.val E₁.apply_apply, Quotient.eq]
      exact (eqvGen_glueRel_inl_inl_iff E Iγ hIγ hIγne u v).symm
    let e₀ : Quotient (SameCycle.setoid E₁.val) ≃ {q : Q₀ // isAB₀ q} :=
      Equiv.ofBijective
        (Quotient.lift (fun u ↦ (⟨⟦.inl u⟧, ⟨u, rfl⟩⟩ : {q : Q₀ // isAB₀ q}))
          (fun u v huv ↦ Subtype.ext ((hrel u v).mp huv)))
        ⟨fun a b hab ↦ by
           induction a using Quotient.ind with | _ u
           induction b using Quotient.ind with | _ v
           exact Quotient.sound ((hrel u v).mpr (Subtype.ext_iff.mp hab)),
         fun ⟨q, ⟨u, hu⟩⟩ ↦ ⟨⟦u⟧, Subtype.ext hu⟩⟩
    rw [← Nat.card_congr e₀, Nat.card_eq_fintype_card]
    have h2 := E₁.prop.two_mul_orbitCount
    rw [orbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2
    omega
  have h_out : Nat.card {q : Q' // ¬ isAB' q} = Nat.card {q : Q₀ // ¬ isAB₀ q} := by
    let toQ' : Q₀ → Q' := Quotient.lift (fun w ↦ ⟦e w⟧)
      (fun w₁ w₂ hw ↦ Quotient.sound
        ((eqvGen_glueRel_sumAssoc_iff_bridge E Iβ Iγ hIγ hIγne w₁ w₂).mp (by
          rcases w₁ with u | c₁ <;> rcases w₂ with v | c₂
          · rcases (eqvGen_glueRel_inl_inl_iff E Iγ hIγ hIγne u v).mp hw with rfl | rfl
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
          · exact ⟨u, Relation.EqvGen.refl _, hw⟩
          · exact ⟨v, hw, Relation.EqvGen.refl _⟩
          · exact Or.inl hw)))
    have hpres : ∀ q₀ : Q₀, isAB₀ q₀ ↔ isAB' (toQ' q₀) := by
      intro q₀
      induction q₀ using Quotient.ind with | _ w
      rcases w with u | c
      · exact ⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ ⟨u, rfl⟩⟩
      · constructor
        · rintro ⟨u, hu⟩; exact ⟨u, congrArg toQ' hu⟩
        · rintro ⟨u, hu⟩
          rcases (eqvGen_glueRel_sumAssoc_iff_bridge E Iβ Iγ hIγ hIγne (.inl u) (.inr c)).mpr
              (Quotient.exact hu) with ⟨b, _, hb⟩
          exact ⟨b, Quotient.sound hb⟩
    let eOut : {q : Q₀ // ¬ isAB₀ q} ≃ {q : Q' // ¬ isAB' q} :=
      Equiv.ofBijective
        (fun ⟨q₀, hq₀⟩ ↦ ⟨toQ' q₀, fun h ↦ hq₀ ((hpres q₀).mpr h)⟩)
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
           induction a using Quotient.ind with | _ w₁
           induction b using Quotient.ind with | _ w₂
           have hbr := (eqvGen_glueRel_sumAssoc_iff_bridge E Iβ Iγ hIγ hIγne w₁ w₂).mpr
             (Quotient.exact (Subtype.ext_iff.mp hab))
           rcases w₁ with u | c₁
           · exact False.elim (ha ⟨u, rfl⟩)
           · rcases w₂ with v | c₂
             · exact False.elim (hb ⟨v, rfl⟩)
             · rcases hbr with h12 | ⟨x, _, h1, _, _⟩
               · exact Subtype.ext (Quotient.sound h12)
               · exact False.elim (ha ⟨x, Quotient.sound h1.symm⟩),
         fun ⟨q', hq'⟩ ↦ by
           induction q' using Quotient.ind with | _ z
           obtain ⟨w, rfl⟩ := e.surjective z
           have hw : ¬ isAB₀ ⟦w⟧ := fun h ↦ hq' ((hpres ⟦w⟧).mp h)
           exact ⟨⟨⟦w⟧, hw⟩, rfl⟩⟩
    exact (Nat.card_congr eOut).symm
  have hc' := card_quotient_glueRel rankβγ hrankβγ E' Iβγ hIβγ hIβγne
  have hc₀ := card_quotient_glueRel rankγ hrankγ E Iγ hIγ hIγne
  dsimp only [Q', Q₀, E', Iβγ, E₁, e] at hsplit' hsplit₀ h_in h_ab₀ h_out hc' hc₀
  omega

/-- Disjoint sum of two perfect matchings `E₁` on `α` and `E₂` on `β`. -/
def sumPerfectMatching {α β : Type*} (E₁ : PerfectMatching α) (E₂ : PerfectMatching β) :
    PerfectMatching (α ⊕ β) :=
  ⟨Perm.sumCongr E₁.val E₂.val, isPerfectMatching_iff.mpr
    ⟨fun z ↦ by rcases z with a | b <;> simp [E₁.apply_apply, E₂.apply_apply],
     fun z hz ↦ by
       rcases z with a | b
       · exact E₁.apply_ne a (Sum.inl.inj hz)
       · exact E₂.apply_ne b (Sum.inr.inj hz)⟩⟩

@[simp] theorem sumPerfectMatching_val_inl {α β : Type*} (E₁ : PerfectMatching α)
    (E₂ : PerfectMatching β) (a : α) :
    (sumPerfectMatching E₁ E₂).val (.inl a) = .inl (E₁.val a) := rfl

@[simp] theorem sumPerfectMatching_val_inr {α β : Type*} (E₁ : PerfectMatching α)
    (E₂ : PerfectMatching β) (b : β) :
    (sumPerfectMatching E₁ E₂).val (.inr b) = .inr (E₂.val b) := rfl

private def SumRel {X Y : Type*} (R₁ : X → X → Prop) (R₂ : Y → Y → Prop) :
    X ⊕ Y → X ⊕ Y → Prop
  | .inl x₁, .inl x₂ => R₁ x₁ x₂
  | .inr y₁, .inr y₂ => R₂ y₁ y₂
  | _, _ => False

private theorem eqvGen_glueRel_sumPerfectMatching_iff {α₁ γ₁ α₂ γ₂ : Type*}
    (E₁ : PerfectMatching (α₁ ⊕ γ₁)) (I₁ : Perm γ₁)
    (E₂ : PerfectMatching (α₂ ⊕ γ₂)) (I₂ : Perm γ₂)
    (z w : (α₁ ⊕ γ₁) ⊕ (α₂ ⊕ γ₂)) :
    Relation.EqvGen
        (GlueRel (congrPM (Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂) (sumPerfectMatching E₁ E₂))
          (Perm.sumCongr I₁ I₂))
        (Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂ z) (Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂ w) ↔
      SumRel (Relation.EqvGen (GlueRel E₁ I₁)) (Relation.EqvGen (GlueRel E₂ I₂)) z w := by
  let φ := Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂
  let E₁₂ := congrPM φ (sumPerfectMatching E₁ E₂)
  let I₁₂ := Perm.sumCongr I₁ I₂
  have hE₁₂ : ∀ u,
      (congrPM (Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂) (sumPerfectMatching E₁ E₂)).val (φ u) =
        φ ((sumPerfectMatching E₁ E₂).val u) := fun u ↦ by
    dsimp only [E₁₂, φ]
    rw [congrPM_val_apply_apply]
  constructor
  · intro h
    have hback : ∀ u v : (α₁ ⊕ α₂) ⊕ (γ₁ ⊕ γ₂),
        Relation.EqvGen (GlueRel E₁₂ I₁₂) u v →
        SumRel (Relation.EqvGen (GlueRel E₁ I₁)) (Relation.EqvGen (GlueRel E₂ I₂))
          (φ.symm u) (φ.symm v) := by
      intro u v huv
      induction huv with
      | refl a => rcases φ.symm a with x | y <;> exact Relation.EqvGen.refl _
      | symm a b _ ih =>
          generalize ha : φ.symm a = za at ih ⊢
          generalize hb : φ.symm b = zb at ih ⊢
          rcases za with x₁ | y₁ <;> rcases zb with x₂ | y₂
          · exact Relation.EqvGen.symm _ _ ih
          · exact False.elim ih
          · exact False.elim ih
          · exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ =>
          generalize ha : φ.symm a = za at ih₁ ⊢
          generalize hb : φ.symm b = zb at ih₁ ih₂
          generalize hc : φ.symm c = zc at ih₂ ⊢
          rcases za with x₁ | y₁ <;> rcases zb with x₂ | y₂ <;>
            rcases zc with x₃ | y₃ <;> first
            | exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
            | exact False.elim ih₁
            | exact False.elim ih₂
      | rel a b hab =>
          rcases hab with hab | hab
          · rw [hab]
            rcases a with (x₁ | x₂) | (c₁ | c₂)
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
            · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          · rw [hab]
            have heq : φ.symm (E₁₂.val a) = (sumPerfectMatching E₁ E₂).val (φ.symm a) :=
              φ.symm_apply_apply _
            rw [heq]
            rcases φ.symm a with x | y
            · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
            · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    simpa using hback (φ z) (φ w) h
  · rcases z with x₁ | y₁ <;> rcases w with x₂ | y₂
    · intro h
      induction h with
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      | rel a b hab =>
          rcases hab with hab | hab
          · rw [hab]
            refine Relation.EqvGen.rel _ _ (Or.inl ?_)
            rcases a with u | c <;> rfl
          · rw [hab]
            exact Relation.EqvGen.rel _ _ (Or.inr (hE₁₂ (.inl a)).symm)
    · exact False.elim
    · exact False.elim
    · intro h
      induction h with
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      | rel a b hab =>
          rcases hab with hab | hab
          · rw [hab]
            refine Relation.EqvGen.rel _ _ (Or.inl ?_)
            rcases a with u | c <;> rfl
          · rw [hab]
            exact Relation.EqvGen.rel _ _ (Or.inr (hE₁₂ (.inr a)).symm)

theorem glueMatching_sumPerfectMatching {α₁ γ₁ α₂ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (E₁ : PerfectMatching (α₁ ⊕ γ₁)) (I₁ : Perm γ₁)
    (hI₁ : ∀ c, I₁ (I₁ c) = c) (hI₁ne : ∀ c, I₁ c ≠ c)
    (E₂ : PerfectMatching (α₂ ⊕ γ₂)) (I₂ : Perm γ₂)
    (hI₂ : ∀ c, I₂ (I₂ c) = c) (hI₂ne : ∀ c, I₂ c ≠ c)
    (hI₁₂ : ∀ c, Perm.sumCongr I₁ I₂ (Perm.sumCongr I₁ I₂ c) = c)
    (hI₁₂ne : ∀ c, Perm.sumCongr I₁ I₂ c ≠ c) :
    glueMatching
        (congrPM (Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂) (sumPerfectMatching E₁ E₂))
        (Perm.sumCongr I₁ I₂) hI₁₂ hI₁₂ne =
      sumPerfectMatching (glueMatching E₁ I₁ hI₁ hI₁ne) (glueMatching E₂ I₂ hI₂ hI₂ne) := by
  let φ := Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂
  let E₁₂ := congrPM φ (sumPerfectMatching E₁ E₂)
  let I₁₂ := Perm.sumCongr I₁ I₂
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with x₁ | x₂
  · have h1 : Relation.EqvGen (GlueRel E₁ I₁) (.inl x₁)
        (.inl ((glueMatching E₁ I₁ hI₁ hI₁ne).val x₁)) :=
      (eqvGen_glueRel_inl_inl_iff E₁ I₁ hI₁ hI₁ne x₁ _).mpr (Or.inr rfl)
    have h2 := (eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂
      (.inl (.inl x₁)) (.inl (.inl ((glueMatching E₁ I₁ hI₁ hI₁ne).val x₁)))).mpr h1
    rcases (eqvGen_glueRel_inl_inl_iff E₁₂ I₁₂ hI₁₂ hI₁₂ne (.inl x₁) _).mp h2 with heq | heq
    · exact False.elim ((glueMatching E₁ I₁ hI₁ hI₁ne).apply_ne x₁ (Sum.inl.inj heq))
    · exact heq.symm
  · have h1 : Relation.EqvGen (GlueRel E₂ I₂) (.inl x₂)
        (.inl ((glueMatching E₂ I₂ hI₂ hI₂ne).val x₂)) :=
      (eqvGen_glueRel_inl_inl_iff E₂ I₂ hI₂ hI₂ne x₂ _).mpr (Or.inr rfl)
    have h2 := (eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂
      (.inr (.inl x₂)) (.inr (.inl ((glueMatching E₂ I₂ hI₂ hI₂ne).val x₂)))).mpr h1
    rcases (eqvGen_glueRel_inl_inl_iff E₁₂ I₁₂ hI₁₂ hI₁₂ne (.inr x₂) _).mp h2 with heq | heq
    · exact False.elim ((glueMatching E₂ I₂ hI₂ hI₂ne).apply_ne x₂ (Sum.inr.inj heq))
    · exact heq.symm

theorem glueLoopCount_sumPerfectMatching {α₁ γ₁ α₂ γ₂ : Type*}
    [Finite α₁] [Fintype γ₁] [Finite α₂] [Fintype γ₂]
    (rank₁ : γ₁ → ℕ) (hrank₁ : Function.Injective rank₁)
    (rank₂ : γ₂ → ℕ) (hrank₂ : Function.Injective rank₂)
    (rank₁₂ : γ₁ ⊕ γ₂ → ℕ) (hrank₁₂ : Function.Injective rank₁₂)
    (E₁ : PerfectMatching (α₁ ⊕ γ₁)) (I₁ : Perm γ₁)
    (hI₁ : ∀ c, I₁ (I₁ c) = c) (hI₁ne : ∀ c, I₁ c ≠ c)
    (E₂ : PerfectMatching (α₂ ⊕ γ₂)) (I₂ : Perm γ₂)
    (hI₂ : ∀ c, I₂ (I₂ c) = c) (hI₂ne : ∀ c, I₂ c ≠ c) :
    glueLoopCount rank₁₂
        (congrPM (Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂) (sumPerfectMatching E₁ E₂))
        (Perm.sumCongr I₁ I₂) =
      glueLoopCount rank₁ E₁ I₁ + glueLoopCount rank₂ E₂ I₂ := by
  let _ := Fintype.ofFinite α₁
  let _ := Fintype.ofFinite α₂
  let φ := Equiv.sumSumSumComm α₁ γ₁ α₂ γ₂
  let E₁₂ := congrPM φ (sumPerfectMatching E₁ E₂)
  let I₁₂ := Perm.sumCongr I₁ I₂
  have hI₁₂ : ∀ c, I₁₂ (I₁₂ c) = c := fun c ↦ by rcases c with a | b <;> simp [I₁₂, hI₁, hI₂]
  have hI₁₂ne : ∀ c, I₁₂ c ≠ c := fun c hc ↦ by
    rcases c with a | b
    · exact hI₁ne a (Sum.inl.inj hc)
    · exact hI₂ne b (Sum.inr.inj hc)
  let Q₁ := Quotient (Relation.EqvGen.setoid (GlueRel E₁ I₁))
  let Q₂ := Quotient (Relation.EqvGen.setoid (GlueRel E₂ I₂))
  let Q₁₂ := Quotient (Relation.EqvGen.setoid (GlueRel E₁₂ I₁₂))
  let eQ : Q₁ ⊕ Q₂ ≃ Q₁₂ :=
    Equiv.ofBijective
      (Sum.elim
        (Quotient.lift (fun z ↦ ⟦φ (.inl z)⟧)
          (fun z w h ↦ Quotient.sound
            ((eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂ (.inl z) (.inl w)).mpr h)))
        (Quotient.lift (fun z ↦ ⟦φ (.inr z)⟧)
          (fun z w h ↦ Quotient.sound
            ((eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂ (.inr z) (.inr w)).mpr h))))
      ⟨fun a b hab ↦ by
         rcases a with a | a <;> rcases b with b | b
         · induction a using Quotient.ind with | _ z
           induction b using Quotient.ind with | _ w
           exact congrArg Sum.inl (Quotient.sound
             ((eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂ (.inl z) (.inl w)).mp
               (Quotient.exact hab)))
         · induction a using Quotient.ind with | _ z
           induction b using Quotient.ind with | _ w
           exact False.elim ((eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂
             (.inl z) (.inr w)).mp (Quotient.exact hab))
         · induction a using Quotient.ind with | _ z
           induction b using Quotient.ind with | _ w
           exact False.elim ((eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂
             (.inr z) (.inl w)).mp (Quotient.exact hab))
         · induction a using Quotient.ind with | _ z
           induction b using Quotient.ind with | _ w
           exact congrArg Sum.inr (Quotient.sound
             ((eqvGen_glueRel_sumPerfectMatching_iff E₁ I₁ E₂ I₂ (.inr z) (.inr w)).mp
               (Quotient.exact hab))),
       fun q ↦ by
         induction q using Quotient.ind with | _ u
         obtain ⟨z, rfl⟩ := φ.surjective u
         rcases z with z | z
         · exact ⟨.inl ⟦z⟧, rfl⟩
         · exact ⟨.inr ⟦z⟧, rfl⟩⟩
  have hcard := Nat.card_congr eQ
  rw [Nat.card_sum] at hcard
  have hc₁ := card_quotient_glueRel rank₁ hrank₁ E₁ I₁ hI₁ hI₁ne
  have hc₂ := card_quotient_glueRel rank₂ hrank₂ E₂ I₂ hI₂ hI₂ne
  have hc₁₂ := card_quotient_glueRel rank₁₂ hrank₁₂ E₁₂ I₁₂ hI₁₂ hI₁₂ne
  have heven : 2 ∣ Fintype.card α₁ := by
    have h2 := (glueMatching E₁ I₁ hI₁ hI₁ne).prop.two_mul_orbitCount
    rw [orbitCount_def, Nat.card_eq_fintype_card (α := α₁)] at h2
    omega
  rw [Fintype.card_sum, Nat.add_div_of_dvd_right heven] at hc₁₂
  dsimp only [Q₁, Q₂, Q₁₂, E₁₂, I₁₂, φ] at hcard hc₁₂
  omega

theorem orbitCount_involutive_mul_div_two {γ : Type*} [Fintype γ]
    (rank : γ → ℕ) (hrank : Function.Injective rank)
    (I G : Perm γ) (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c)
    (hG : ∀ c, G (G c) = c) (hGne : ∀ c, G c ≠ c) :
    orbitCount (I * G) / 2 =
      glueLoopCount rank
        (congrPM (Equiv.emptySum Empty γ).symm ⟨G, isPerfectMatching_iff.mpr ⟨hG, hGne⟩⟩) I := by
  classical
  let E : PerfectMatching (Empty ⊕ γ) :=
    congrPM (Equiv.emptySum Empty γ).symm ⟨G, isPerfectMatching_iff.mpr ⟨hG, hGne⟩⟩
  let Q_sc := Quotient (SameCycle.setoid (I * G))
  let Q_gl := Quotient (Relation.EqvGen.setoid (GlueRel E I))
  have hE_inr : ∀ c : γ, E.val (.inr c) = .inr (G c) := fun _ ↦ rfl
  have hrel : ∀ c d : γ,
      (⟦.inr c⟧ : Q_gl) = ⟦.inr d⟧ ↔
        (I * G).SameCycle d c ∨ (I * G).SameCycle (G d) c := by
    intro c d
    rw [eq_comm, Quotient.eq, ← (Function.Involutive.eqvGen_iff_sameCycle hI hG (x := d) (y := c))]
    constructor
    · intro h
      have hback : ∀ u v : Empty ⊕ γ,
          Relation.EqvGen (GlueRel E I) u v →
          ∀ a b : γ, u = .inr a → v = .inr b →
            Relation.EqvGen (fun x y ↦ y = G x ∨ y = I x) a b := by
        intro u v huv
        induction huv with
        | refl z =>
            intro a b hx hy
            cases Sum.inr.inj (hx.symm.trans hy)
            exact Relation.EqvGen.refl _
        | symm x y _ ih => intro a b hx hy; exact Relation.EqvGen.symm _ _ (ih b a hy hx)
        | trans x y z _ _ ih₁ ih₂ =>
            intro a b hx hz
            rcases y with e | c₁
            · exact e.elim
            · exact Relation.EqvGen.trans _ _ _ (ih₁ a c₁ hx rfl) (ih₂ c₁ b rfl hz)
        | rel x y hxy =>
            intro a b hx hy
            subst hx; subst hy
            rcases hxy with hxy | hxy
            · exact Relation.EqvGen.rel _ _ (Or.inr (Sum.inr.inj hxy))
            · rw [hE_inr] at hxy
              exact Relation.EqvGen.rel _ _ (Or.inl (Sum.inr.inj hxy))
      exact hback (.inr d) (.inr c) h d c rfl rfl
    · intro h
      have hfwd : ∀ a b : γ, Relation.EqvGen (fun x y ↦ y = G x ∨ y = I x) a b →
          Relation.EqvGen (GlueRel E I) (.inr a) (.inr b) := by
        intro a b hab
        induction hab with
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
        | rel a b hab =>
            rcases hab with rfl | rfl
            · exact Relation.EqvGen.rel _ _ (Or.inr (hE_inr a))
            · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      exact hfwd d c h
  let f : Q_sc → Q_gl :=
    Quotient.lift (fun c : γ ↦ (⟦.inr c⟧ : Q_gl))
      (fun c d hcd ↦ (hrel c d).mpr (Or.inl hcd.symm))
  have hfiber : ∀ q : Q_gl, (Finset.univ.filter fun x : Q_sc ↦ f x = q).card = 2 := by
    intro q
    induction q using Quotient.ind with | _ z
    rcases z with e | c
    · exact e.elim
    · have hne : (⟦c⟧ : Q_sc) ≠ ⟦G c⟧ := by
        intro heq
        have hsc : (I * G).SameCycle (G c) c := (Quotient.exact heq).symm
        let E' : PerfectMatching (Empty ⊕ γ) :=
          congrPM (Equiv.emptySum Empty γ).symm ⟨I, isPerfectMatching_iff.mpr ⟨hI, hIne⟩⟩
        have hstep : ∀ d : γ, walkStep E' G (.inr d) = .inr ((I * G) d) := fun _ ↦ rfl
        have hzpow : ∀ (k : ℤ) (d : γ), (walkStep E' G ^ k) (.inr d) = .inr (((I * G) ^ k) d) := by
          have hnat : ∀ (n : ℕ) (d : γ), (walkStep E' G ^ n) (.inr d) = .inr (((I * G) ^ n) d) := by
            intro n
            induction n with
            | zero => intro d; rfl
            | succ n ih =>
                intro d
                rw [pow_succ', Perm.mul_apply, ih, hstep, ← Perm.mul_apply, ← pow_succ']
          intro k d
          cases k with
          | ofNat n => exact hnat n d
          | negSucc n =>
              rw [zpow_negSucc, Perm.inv_eq_iff_eq, hnat, zpow_negSucc]
              simp
        obtain ⟨k, hk⟩ := hsc
        refine not_sameCycle_inr_inv E' G hG hGne c (fun n ↦ ?_)
          (Perm.SameCycle.symm ⟨k, by rw [hzpow, hk]⟩)
        have h1 := hzpow (n : ℤ) c
        rw [zpow_natCast] at h1
        rw [h1]; rfl
      have hset : (Finset.univ.filter fun x : Q_sc ↦ f x = ⟦.inr c⟧) = {⟦c⟧, ⟦G c⟧} := by
        ext x
        induction x using Quotient.ind with | _ d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f, Quotient.lift_mk, hrel]
        constructor
        · rintro (h | h)
          · exact Or.inl (Quotient.sound h).symm
          · exact Or.inr (Quotient.sound h).symm
        · rintro (heq | heq)
          · exact Or.inl (Quotient.exact heq).symm
          · exact Or.inr (Quotient.exact heq).symm
      rw [hset, Finset.card_pair hne]
  have hsum : Fintype.card Q_sc =
      ∑ q : Q_gl, (Finset.univ.filter fun x : Q_sc ↦ f x = q).card := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hc := card_quotient_glueRel rank hrank E I hI hIne
  rw [Fintype.card_empty, Nat.zero_div, zero_add] at hc
  rw [orbitCount_def, Nat.card_eq_fintype_card, ← hc, Nat.card_eq_fintype_card]
  dsimp only [Q_gl] at hsum
  dsimp only [Q_sc] at hsum
  omega

end GluingAlgebra


end Papers.arxiv_2508_10410
