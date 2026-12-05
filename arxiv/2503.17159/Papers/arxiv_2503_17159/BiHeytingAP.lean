module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Logic.AlgebraicLogic.BridgeInterpolation
public import PaperLib.Logic.NonClassical.EsakiaDuality
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2503_17159.Syntax

/-!
# Amalgamation Property for Bi-Heyting Algebras via Prime Filters

This module proves under standard Lean axioms that the variety `biHeytingClass` of bi-Heyting
algebras has the amalgamation property (`FirstOrder.Language.Amalgamation biHeytingClass`).
Rather than importing an external strong-amalgamation result as an axiom, we give a direct
prime-filter proof using dual Esakia spaces (`HeytingSpectrum` and `OrderDual (UpperSet Y)`).

## Main declarations

- `Papers.arxiv_2503_17159.mem_ofDual_himp_iff`,
  `Papers.arxiv_2503_17159.mem_ofDual_sdiff_iff`,
  `Papers.arxiv_2503_17159.mem_ofDual_compl_iff`,
  `Papers.arxiv_2503_17159.mem_ofDual_hnot_iff`,
  `Papers.arxiv_2503_17159.orderDual_upperSet_mem_biHeytingClass`:
  relational Kripke characterization of Heyting and co-Heyting operations on
  `OrderDual (UpperSet Y)` and membership in `biHeytingClass`.
- `Papers.arxiv_2503_17159.spectrum_sdiff_mem_iff`,
  `Papers.arxiv_2503_17159.spectrum_sdiff_notMem_iff`,
  `Papers.arxiv_2503_17159.spectrum_hnot_mem_iff`: co-Heyting prime-filter witness lemma on
  `HeytingSpectrum A`.
- `Papers.arxiv_2503_17159.spectrumComap`,
  `Papers.arxiv_2503_17159.spectrumComap_def`,
  `Papers.arxiv_2503_17159.mem_spectrumComap_iff`,
  `Papers.arxiv_2503_17159.spectrumComap_mono`,
  `Papers.arxiv_2503_17159.spectrumComap_surjective`,
  `Papers.arxiv_2503_17159.exists_ge_spectrumComap_eq`,
  `Papers.arxiv_2503_17159.exists_le_spectrumComap_eq`: prime-filter pullback along an
  injective `BiheytingHom` together with surjectivity, Esakia upward lifting, and co-Esakia
  downward lifting.
- `Papers.arxiv_2503_17159.biheytingHomOfLangHom`,
  `Papers.arxiv_2503_17159.langHomOfBiheytingHom`,
  `Papers.arxiv_2503_17159.langEmbeddingOfBiheytingHom`,
  `Papers.arxiv_2503_17159.AmalgPoint`,
  `Papers.arxiv_2503_17159.amalgLeftHom`,
  `Papers.arxiv_2503_17159.amalgLeftHom_injective`,
  `Papers.arxiv_2503_17159.amalgRightHom`,
  `Papers.arxiv_2503_17159.amalgRightHom_injective`,
  `Papers.arxiv_2503_17159.amalgLeftHom_comp_eq`,
  `Papers.arxiv_2503_17159.BiheytingAlgebra.amalgamation`,
  `Papers.arxiv_2503_17159.amalgamation_biHeytingClass`: direct amalgamation of bi-Heyting
  algebras in `OrderDual (UpperSet (AmalgPoint F₁ F₂))` and `Amalgamation biHeytingClass`.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`, Subsec. 5.1):
  - Corollary 5.4 (`\sbil` has Craig interpolation and `\biha` has amalgamation, citing
    Galli–Reyes–Sagastume 2003): `Papers.arxiv_2503_17159.BiheytingAlgebra.amalgamation`,
    `Papers.arxiv_2503_17159.amalgamation_biHeytingClass`.

## Formalization Notes

None.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace Papers.arxiv_2503_17159

/-! ### 1. Complete Bi-Heyting Algebra of Upper Sets Ordered by Inclusion -/

section UpperSetBiheyting

variable {Y : Type w} [Preorder Y]

private lemma orderDual_upperSet_le_iff (U V : OrderDual (UpperSet Y)) :
    U ≤ V ↔
      ((OrderDual.ofDual U : UpperSet Y) : Set Y) ⊆
        ((OrderDual.ofDual V : UpperSet Y) : Set Y) := Iff.rfl

private lemma mem_ofDual_top (y : Y) :
    y ∈ (OrderDual.ofDual (⊤ : OrderDual (UpperSet Y)) : UpperSet Y) :=
  UpperSet.mem_bot

private lemma notMem_ofDual_bot (y : Y) :
    y ∉ (OrderDual.ofDual (⊥ : OrderDual (UpperSet Y)) : UpperSet Y) :=
  UpperSet.notMem_top

private lemma mem_ofDual_sup_iff (U V : OrderDual (UpperSet Y)) (y : Y) :
    y ∈ (OrderDual.ofDual (U ⊔ V) : UpperSet Y) ↔
      y ∈ (OrderDual.ofDual U : UpperSet Y) ∨ y ∈ (OrderDual.ofDual V : UpperSet Y) :=
  UpperSet.mem_inf_iff

private lemma mem_ofDual_inf_iff (U V : OrderDual (UpperSet Y)) (y : Y) :
    y ∈ (OrderDual.ofDual (U ⊓ V) : UpperSet Y) ↔
      y ∈ (OrderDual.ofDual U : UpperSet Y) ∧ y ∈ (OrderDual.ofDual V : UpperSet Y) :=
  UpperSet.mem_sup_iff

/-- Kripke-style membership characterization for Heyting implication `U ⇨ V` in
`OrderDual (UpperSet Y)`. -/
theorem mem_ofDual_himp_iff (U V : OrderDual (UpperSet Y)) (y : Y) :
    y ∈ (OrderDual.ofDual (U ⇨ V) : UpperSet Y) ↔
      ∀ z : Y, y ≤ z → z ∈ (OrderDual.ofDual U : UpperSet Y) →
        z ∈ (OrderDual.ofDual V : UpperSet Y) := by
  refine ⟨fun hy z hyz hzU ↦ ?_, fun h ↦ ?_⟩
  · have hzUV : z ∈ (OrderDual.ofDual (U ⇨ V) : UpperSet Y) :=
      (OrderDual.ofDual (U ⇨ V) : UpperSet Y).upper hyz hy
    have hinf : U ⊓ (U ⇨ V) ≤ V := inf_himp_le
    exact (orderDual_upperSet_le_iff _ _).mp hinf ⟨hzU, hzUV⟩
  · let W : OrderDual (UpperSet Y) :=
      OrderDual.toDual ⟨{z : Y | y ≤ z}, fun _ _ hle ha ↦ ha.trans hle⟩
    have hW : W ≤ U ⇨ V := le_himp_iff.mpr fun _ hz ↦ h _ hz.1 hz.2
    exact (orderDual_upperSet_le_iff _ _).mp hW le_rfl

/-- Kripke-style membership characterization for Heyting pseudocomplement `Uᶜ` in
`OrderDual (UpperSet Y)`. -/
theorem mem_ofDual_compl_iff (U : OrderDual (UpperSet Y)) (y : Y) :
    y ∈ (OrderDual.ofDual Uᶜ : UpperSet Y) ↔
      ∀ z : Y, y ≤ z → z ∉ (OrderDual.ofDual U : UpperSet Y) := by
  rw [← himp_bot, mem_ofDual_himp_iff]
  simp only [notMem_ofDual_bot, imp_false]

/-- Dual Kripke-style membership characterization for co-Heyting difference `U \ V` in
`OrderDual (UpperSet Y)`. -/
theorem mem_ofDual_sdiff_iff (U V : OrderDual (UpperSet Y)) (y : Y) :
    y ∈ (OrderDual.ofDual (U \ V) : UpperSet Y) ↔
      ∃ z : Y, z ≤ y ∧ z ∈ (OrderDual.ofDual U : UpperSet Y) ∧
        z ∉ (OrderDual.ofDual V : UpperSet Y) := by
  classical
  refine ⟨fun hy ↦ ?_, fun ⟨z, hzy, hzU, hzV⟩ ↦ ?_⟩
  · let S : Set Y :=
      {w : Y | ∃ z : Y, z ≤ w ∧ z ∈ (OrderDual.ofDual U : UpperSet Y) ∧
        z ∉ (OrderDual.ofDual V : UpperSet Y)}
    have hS : IsUpperSet S := fun _ _ hle ⟨z, hzw, hzU, hzV⟩ ↦ ⟨z, hzw.trans hle, hzU, hzV⟩
    let W : OrderDual (UpperSet Y) := OrderDual.toDual ⟨S, hS⟩
    have hUW : U ≤ V ⊔ W := by
      rw [orderDual_upperSet_le_iff]
      intro z hzU
      by_cases hzV : z ∈ (OrderDual.ofDual V : UpperSet Y)
      · exact (mem_ofDual_sup_iff V W z).mpr (Or.inl hzV)
      · exact (mem_ofDual_sup_iff V W z).mpr (Or.inr ⟨z, le_rfl, hzU, hzV⟩)
    exact (orderDual_upperSet_le_iff _ _).mp (sdiff_le_iff.mpr hUW) hy
  · have hzsup : z ∈ (OrderDual.ofDual (V ⊔ (U \ V)) : UpperSet Y) :=
      (orderDual_upperSet_le_iff _ _).mp le_sup_sdiff hzU
    rcases (mem_ofDual_sup_iff V (U \ V) z).mp hzsup with hzV' | hzdiff
    · exact False.elim (hzV hzV')
    · exact (OrderDual.ofDual (U \ V) : UpperSet Y).upper hzy hzdiff

/-- Dual Kripke-style membership characterization for co-Heyting negation `￢U` in
`OrderDual (UpperSet Y)`. -/
theorem mem_ofDual_hnot_iff (U : OrderDual (UpperSet Y)) (y : Y) :
    y ∈ (OrderDual.ofDual (￢U) : UpperSet Y) ↔
      ∃ z : Y, z ≤ y ∧ z ∉ (OrderDual.ofDual U : UpperSet Y) := by
  rw [← top_sdiff', mem_ofDual_sdiff_iff]
  simp only [mem_ofDual_top, true_and]

/-- `OrderDual (UpperSet Y)` equipped with `biIntStructureOfBiheyting` belongs to
`biHeytingClass`. -/
theorem orderDual_upperSet_mem_biHeytingClass :
    Bundled.mk (OrderDual (UpperSet Y)) (biIntStructureOfBiheyting (OrderDual (UpperSet Y))) ∈
      biHeytingClass.{w} :=
  mem_biHeytingClass_iff.mpr ⟨inferInstance, rfl⟩

end UpperSetBiheyting

/-! ### 2. Co-Heyting Prime-Filter Witness Lemma -/

section CoheytingSpectrum

variable {A : Type*} [BiheytingAlgebra A]

private def coheytingWitnessIdeal (P : HeytingSpectrum A) (b : A) : Order.Ideal A :=
  Order.IsIdeal.toIdeal (I := {x : A | ∃ c ∉ P, x ≤ b ⊔ c})
    { IsLowerSet := fun _ _ hle ⟨c, hcP, hxc⟩ ↦ ⟨c, hcP, hle.trans hxc⟩
      Nonempty := ⟨⊥, ⊥, P.bot_notMem, bot_le⟩
      Directed := fun _ ⟨c₁, hc₁, hx₁⟩ _ ⟨c₂, hc₂, hx₂⟩ ↦ by
        refine ⟨b ⊔ (c₁ ⊔ c₂), ⟨c₁ ⊔ c₂, fun hsup ↦ ?_, le_rfl⟩, ?_, ?_⟩
        · exact (P.sup_mem_iff.mp hsup).elim hc₁ hc₂
        · exact hx₁.trans (sup_le_sup_left le_sup_left b)
        · exact hx₂.trans (sup_le_sup_left le_sup_right b) }

private lemma mem_coheytingWitnessIdeal_iff {P : HeytingSpectrum A} {b x : A} :
    x ∈ coheytingWitnessIdeal P b ↔ ∃ c ∉ P, x ≤ b ⊔ c := Iff.rfl

/-- Spectral co-Heyting difference witness lemma: `a \ b ∈ P` holds iff there exists a prime
filter `Q ≤ P` containing `a` and omitting `b`. -/
theorem spectrum_sdiff_mem_iff (P : HeytingSpectrum A) (a b : A) :
    a \ b ∈ P ↔ ∃ Q : HeytingSpectrum A, Q ≤ P ∧ a ∈ Q ∧ b ∉ Q := by
  refine ⟨fun hab ↦ ?_, fun ⟨Q, hQP, haQ, hbQ⟩ ↦ ?_⟩
  · let F : Order.PFilter A := Order.PFilter.principal a
    let I : Order.Ideal A := coheytingWitnessIdeal P b
    have hdisj : Disjoint (F : Set A) (I : Set A) := by
      rw [Set.disjoint_left]
      intro z hzF hzI
      rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hzF
      rw [SetLike.mem_coe, mem_coheytingWitnessIdeal_iff] at hzI
      rcases hzI with ⟨c, hcP, hzc⟩
      exact hcP (P.mem_of_le (sdiff_le_iff.mpr (hzF.trans hzc)) hab)
    obtain ⟨Q, hQ, hFQ, hIQ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨Q, hQ⟩, fun c hcQ ↦ ?_, hFQ (Order.PFilter.mem_principal.mpr le_rfl), ?_⟩
    · by_contra hcP
      have hcI : c ∈ I := mem_coheytingWitnessIdeal_iff.mpr ⟨c, hcP, le_sup_right⟩
      exact Set.disjoint_left.mp hIQ hcQ hcI
    · have hbI : b ∈ I := mem_coheytingWitnessIdeal_iff.mpr ⟨⊥, P.bot_notMem, le_sup_left⟩
      exact Set.disjoint_right.mp hIQ hbI
  · have hsup : b ⊔ (a \ b) ∈ Q := Q.mem_of_le le_sup_sdiff haQ
    exact hQP ((Q.sup_mem_iff.mp hsup).resolve_left hbQ)

/-- Dual spectral characterization of `a \ b ∉ P`: every prime filter `Q ≤ P` containing `a`
also contains `b`. -/
theorem spectrum_sdiff_notMem_iff (P : HeytingSpectrum A) (a b : A) :
    a \ b ∉ P ↔ ∀ Q : HeytingSpectrum A, Q ≤ P → a ∈ Q → b ∈ Q := by
  classical
  rw [spectrum_sdiff_mem_iff]
  push Not
  rfl

/-- Spectral co-Heyting negation witness lemma: `￢a ∈ P` iff there exists a prime filter
`Q ≤ P` omitting `a`. -/
theorem spectrum_hnot_mem_iff (P : HeytingSpectrum A) (a : A) :
    ￢a ∈ P ↔ ∃ Q : HeytingSpectrum A, Q ≤ P ∧ a ∉ Q := by
  rw [← top_sdiff', spectrum_sdiff_mem_iff]
  simp only [HeytingSpectrum.top_mem, true_and]

end CoheytingSpectrum

/-! ### 3. Prime-Filter Pullback and Lifting Lemmas for Bi-Heyting Homomorphisms -/

section SpectrumPullback

variable {A B : Type*} [BiheytingAlgebra A] [BiheytingAlgebra B]

/-- Prime-filter spectrum pullback `HeytingSpectrum B → HeytingSpectrum A` induced by a
`BiheytingHom A B` via preimage. -/
@[expose] def spectrumComap (f : BiheytingHom A B) (P : HeytingSpectrum B) : HeytingSpectrum A where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := f ⁻¹' (P : Set B))
      ⟨⊤, by simp⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, by
        change f (a ⊓ b) ∈ P
        rw [map_inf]
        exact P.inf_mem_iff.mpr ⟨ha, hb⟩, inf_le_left, inf_le_right⟩)
      (fun hab ha ↦ P.mem_of_le (OrderHomClass.mono f hab) ha)
  isPrime' :=
    { compl_ideal :=
        { IsLowerSet := fun _ _ hab hnb ha ↦ hnb (P.mem_of_le (OrderHomClass.mono f hab) ha)
          Nonempty := ⟨⊥, show f ⊥ ∉ P by simp⟩
          Directed := fun a ha b hb ↦ by
            refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
            change f (a ⊔ b) ∉ P
            rw [map_sup, P.sup_mem_iff]
            exact not_or.mpr ⟨ha, hb⟩ } }

/-- Definitional unfolding of `spectrumComap`. -/
theorem spectrumComap_def (f : BiheytingHom A B) (P : HeytingSpectrum B) :
    (spectrumComap f P : Set A) = f ⁻¹' (P : Set B) := rfl

/-- Membership in `spectrumComap f P` is equivalent to membership of `f a` in `P`. -/
@[simp, grind =] theorem mem_spectrumComap_iff {f : BiheytingHom A B} {P : HeytingSpectrum B}
    {a : A} : a ∈ spectrumComap f P ↔ f a ∈ P := Iff.rfl

/-- `spectrumComap f` is monotone with respect to inclusion on prime filter spectra. -/
theorem spectrumComap_mono (f : BiheytingHom A B) : Monotone (spectrumComap f) :=
  fun _ _ hPQ _ ha ↦ hPQ ha

private lemma le_of_map_le {f : BiheytingHom A B} (hf : Function.Injective f) {a b : A}
    (hab : f a ≤ f b) : a ≤ b := by
  have hinf : f (a ⊓ b) = f a := by rw [map_inf f, inf_eq_left.mpr hab]
  exact inf_eq_left.mp (hf hinf)

private def pushforwardPFilter (f : BiheytingHom A B) (Q₀ : HeytingSpectrum A) :
    Order.PFilter B :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {z : B | ∃ a ∈ Q₀, f a ≤ z})
      ⟨⊤, ⊤, Q₀.top_mem, le_top⟩
      (fun _ ⟨a₁, ha₁, hx⟩ _ ⟨a₂, ha₂, hy⟩ ↦
        ⟨_, ⟨a₁ ⊓ a₂, Q₀.inf_mem_iff.mpr ⟨ha₁, ha₂⟩,
          by rw [map_inf]; exact inf_le_inf hx hy⟩, inf_le_left, inf_le_right⟩)
      (fun hxy ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax.trans hxy⟩)

private lemma mem_pushforwardPFilter_iff {f : BiheytingHom A B} {Q₀ : HeytingSpectrum A}
    {z : B} : z ∈ pushforwardPFilter f Q₀ ↔ ∃ a ∈ Q₀, f a ≤ z := Iff.rfl

private def pushforwardComplIdeal (f : BiheytingHom A B) (Q₀ : HeytingSpectrum A) :
    Order.Ideal B :=
  Order.IsIdeal.toIdeal (I := {z : B | ∃ b ∉ Q₀, z ≤ f b})
    { IsLowerSet := fun _ _ hle ⟨b, hb, hxb⟩ ↦ ⟨b, hb, hle.trans hxb⟩
      Nonempty := ⟨⊥, ⊥, Q₀.bot_notMem, bot_le⟩
      Directed := fun _ ⟨b₁, hb₁, hx⟩ _ ⟨b₂, hb₂, hy⟩ ↦
        ⟨f (b₁ ⊔ b₂), ⟨b₁ ⊔ b₂, fun hmem ↦ (Q₀.sup_mem_iff.mp hmem).elim hb₁ hb₂, le_rfl⟩,
          by rw [map_sup]; exact hx.trans le_sup_left,
          by rw [map_sup]; exact hy.trans le_sup_right⟩ }

private lemma mem_pushforwardComplIdeal_iff {f : BiheytingHom A B} {Q₀ : HeytingSpectrum A}
    {z : B} : z ∈ pushforwardComplIdeal f Q₀ ↔ ∃ b ∉ Q₀, z ≤ f b := Iff.rfl

/-- Surjectivity of `spectrumComap f` for every injective `BiheytingHom A B`. -/
theorem spectrumComap_surjective {f : BiheytingHom A B} (hf : Function.Injective f) :
    Function.Surjective (spectrumComap f) := by
  intro P₀
  let F : Order.PFilter B := pushforwardPFilter f P₀
  let I : Order.Ideal B := pushforwardComplIdeal f P₀
  have hdisj : Disjoint (F : Set B) (I : Set B) := by
    rw [Set.disjoint_left]
    intro z hzF hzI
    rw [SetLike.mem_coe, mem_pushforwardPFilter_iff] at hzF
    rw [SetLike.mem_coe, mem_pushforwardComplIdeal_iff] at hzI
    rcases hzF with ⟨a, haP, hfa⟩
    rcases hzI with ⟨b, hbP, hfb⟩
    exact hbP (P₀.mem_of_le (le_of_map_le hf (hfa.trans hfb)) haP)
  obtain ⟨Q, hQ, hFQ, hIQ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q, hQ⟩, HeytingSpectrum.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
  · by_contra haP
    have hfaI : f a ∈ I := mem_pushforwardComplIdeal_iff.mpr ⟨a, haP, le_rfl⟩
    exact Set.disjoint_right.mp hIQ hfaI ha
  · have hfaF : f a ∈ F := mem_pushforwardPFilter_iff.mpr ⟨a, ha, le_rfl⟩
    exact hFQ hfaF

private def upwardLiftPFilter (f : BiheytingHom A B) (P : HeytingSpectrum B)
    (Q₀ : HeytingSpectrum A) : Order.PFilter B :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {z : B | ∃ p ∈ P, ∃ a ∈ Q₀, p ⊓ f a ≤ z})
      ⟨⊤, ⊤, P.top_mem, ⊤, Q₀.top_mem, le_top⟩
      (fun _ ⟨p₁, hp₁, a₁, ha₁, hx⟩ _ ⟨p₂, hp₂, a₂, ha₂, hy⟩ ↦ by
        refine ⟨_, ⟨p₁ ⊓ p₂, P.inf_mem_iff.mpr ⟨hp₁, hp₂⟩, a₁ ⊓ a₂,
          Q₀.inf_mem_iff.mpr ⟨ha₁, ha₂⟩, ?_⟩, inf_le_left, inf_le_right⟩
        have hperm : (p₁ ⊓ p₂) ⊓ f (a₁ ⊓ a₂) = (p₁ ⊓ f a₁) ⊓ (p₂ ⊓ f a₂) := by
          rw [map_inf]
          ac_rfl
        exact hperm.le.trans (inf_le_inf hx hy))
      (fun hxy ⟨p, hp, a, ha, hpa⟩ ↦ ⟨p, hp, a, ha, hpa.trans hxy⟩)

private lemma mem_upwardLiftPFilter_iff {f : BiheytingHom A B} {P : HeytingSpectrum B}
    {Q₀ : HeytingSpectrum A} {z : B} :
    z ∈ upwardLiftPFilter f P Q₀ ↔ ∃ p ∈ P, ∃ a ∈ Q₀, p ⊓ f a ≤ z := Iff.rfl

/-- Esakia upward lifting lemma for injective `BiheytingHom`: if `spectrumComap f P ≤ Q₀`, then
there exists `Q ≥ P` in `HeytingSpectrum B` with `spectrumComap f Q = Q₀`. -/
theorem exists_ge_spectrumComap_eq {f : BiheytingHom A B} (hf : Function.Injective f)
    (P : HeytingSpectrum B) (Q₀ : HeytingSpectrum A) (hle : spectrumComap f P ≤ Q₀) :
    ∃ Q : HeytingSpectrum B, P ≤ Q ∧ spectrumComap f Q = Q₀ := by
  let _ := hf
  let F : Order.PFilter B := upwardLiftPFilter f P Q₀
  let I : Order.Ideal B := pushforwardComplIdeal f Q₀
  have hdisj : Disjoint (F : Set B) (I : Set B) := by
    rw [Set.disjoint_left]
    intro z hzF hzI
    rw [SetLike.mem_coe, mem_upwardLiftPFilter_iff] at hzF
    rw [SetLike.mem_coe, mem_pushforwardComplIdeal_iff] at hzI
    rcases hzF with ⟨p, hpP, a, haQ₀, hpaz⟩
    rcases hzI with ⟨b, hbQ₀, hzb⟩
    have hpab : p ≤ f (a ⇨ b) := by
      rw [map_himp, le_himp_iff]
      exact hpaz.trans hzb
    have hfmem : a ⇨ b ∈ spectrumComap f P := P.mem_of_le hpab hpP
    have hmemQ₀ : a ⇨ b ∈ Q₀ := hle hfmem
    exact hbQ₀ (Q₀.mem_of_le inf_himp_le (Q₀.inf_mem_iff.mpr ⟨haQ₀, hmemQ₀⟩))
  obtain ⟨Q, hQ, hFQ, hIQ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q, hQ⟩, fun p hpP ↦ ?_, HeytingSpectrum.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
  · exact hFQ (mem_upwardLiftPFilter_iff.mpr ⟨p, hpP, ⊤, Q₀.top_mem, inf_le_left⟩)
  · by_contra haQ₀
    have hfaI : f a ∈ I := mem_pushforwardComplIdeal_iff.mpr ⟨a, haQ₀, le_rfl⟩
    exact Set.disjoint_right.mp hIQ hfaI ha
  · exact hFQ (mem_upwardLiftPFilter_iff.mpr ⟨⊤, P.top_mem, a, ha, inf_le_right⟩)

private def downwardLiftIdeal (f : BiheytingHom A B) (P : HeytingSpectrum B)
    (Q₀ : HeytingSpectrum A) : Order.Ideal B :=
  Order.IsIdeal.toIdeal (I := {z : B | ∃ c ∉ P, ∃ b ∉ Q₀, z ≤ c ⊔ f b})
    { IsLowerSet := fun _ _ hle ⟨c, hcP, b, hbQ₀, hxcb⟩ ↦ ⟨c, hcP, b, hbQ₀, hle.trans hxcb⟩
      Nonempty := ⟨⊥, ⊥, P.bot_notMem, ⊥, Q₀.bot_notMem, bot_le⟩
      Directed := fun _ ⟨c₁, hc₁, b₁, hb₁, hx⟩ _ ⟨c₂, hc₂, b₂, hb₂, hy⟩ ↦ by
        refine ⟨(c₁ ⊔ c₂) ⊔ f (b₁ ⊔ b₂), ⟨c₁ ⊔ c₂, fun hmem ↦ ?_, b₁ ⊔ b₂, fun hmem ↦ ?_,
          le_rfl⟩, ?_, ?_⟩
        · exact (P.sup_mem_iff.mp hmem).elim hc₁ hc₂
        · exact (Q₀.sup_mem_iff.mp hmem).elim hb₁ hb₂
        · rw [map_sup]
          exact hx.trans (sup_le_sup le_sup_left le_sup_left)
        · rw [map_sup]
          exact hy.trans (sup_le_sup le_sup_right le_sup_right) }

private lemma mem_downwardLiftIdeal_iff {f : BiheytingHom A B} {P : HeytingSpectrum B}
    {Q₀ : HeytingSpectrum A} {z : B} :
    z ∈ downwardLiftIdeal f P Q₀ ↔ ∃ c ∉ P, ∃ b ∉ Q₀, z ≤ c ⊔ f b := Iff.rfl

/-- Co-Esakia downward lifting lemma for injective `BiheytingHom`: if `Q₀ ≤ spectrumComap f P`,
then there exists `Q ≤ P` in `HeytingSpectrum B` with `spectrumComap f Q = Q₀`. -/
theorem exists_le_spectrumComap_eq {f : BiheytingHom A B} (hf : Function.Injective f)
    (P : HeytingSpectrum B) (Q₀ : HeytingSpectrum A) (hle : Q₀ ≤ spectrumComap f P) :
    ∃ Q : HeytingSpectrum B, Q ≤ P ∧ spectrumComap f Q = Q₀ := by
  let _ := hf
  let F : Order.PFilter B := pushforwardPFilter f Q₀
  let I : Order.Ideal B := downwardLiftIdeal f P Q₀
  have hdisj : Disjoint (F : Set B) (I : Set B) := by
    rw [Set.disjoint_left]
    intro z hzF hzI
    rw [SetLike.mem_coe, mem_pushforwardPFilter_iff] at hzF
    rw [SetLike.mem_coe, mem_downwardLiftIdeal_iff] at hzI
    rcases hzF with ⟨a, haQ₀, hfa⟩
    rcases hzI with ⟨c, hcP, b, hbQ₀, hzc⟩
    have hdiff : f (a \ b) ≤ c := by
      rw [map_sdiff, sdiff_le_iff, sup_comm]
      exact hfa.trans hzc
    have hnotP : a \ b ∉ spectrumComap f P := fun hmem ↦ hcP (P.mem_of_le hdiff hmem)
    have hnotQ₀ : a \ b ∉ Q₀ := fun hmem ↦ hnotP (hle hmem)
    have hsup : b ⊔ (a \ b) ∈ Q₀ := Q₀.mem_of_le le_sup_sdiff haQ₀
    exact (Q₀.sup_mem_iff.mp hsup).elim hbQ₀ hnotQ₀
  obtain ⟨Q, hQ, hFQ, hIQ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q, hQ⟩, fun c hcQ ↦ ?_, HeytingSpectrum.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
  · by_contra hcP
    have hcI : c ∈ I :=
      mem_downwardLiftIdeal_iff.mpr ⟨c, hcP, ⊥, Q₀.bot_notMem, le_sup_left⟩
    exact Set.disjoint_left.mp hIQ hcQ hcI
  · by_contra haQ₀
    have hfaI : f a ∈ I :=
      mem_downwardLiftIdeal_iff.mpr ⟨⊥, P.bot_notMem, a, haQ₀, le_sup_right⟩
    exact Set.disjoint_right.mp hIQ hfaI ha
  · exact hFQ (mem_pushforwardPFilter_iff.mpr ⟨a, ha, le_rfl⟩)

end SpectrumPullback

/-! ### 4. Direct Prime-Filter Amalgamation of Bi-Heyting Algebras -/

section LanguageHomBridge

variable {A B : Type*} [BiheytingAlgebra A] [BiheytingAlgebra B]

attribute [local instance] biIntStructureOfBiheyting

/-- Convert a `biIntLang`-homomorphism between `BiheytingAlgebra`s carrying
`biIntStructureOfBiheyting` into a Mathlib `BiheytingHom`. -/
@[expose] def biheytingHomOfLangHom (h : A →[biIntLang] B) : BiheytingHom A B where
  toFun := h
  map_sup' a b := h.map_fun orOp ![a, b]
  map_inf' a b := h.map_fun andOp ![a, b]
  map_himp' a b := h.map_fun impOp ![a, b]
  map_sdiff' a b := h.map_fun exclOp ![a, b]

/-- Definitional unfolding of `biheytingHomOfLangHom`. -/
theorem biheytingHomOfLangHom_def (h : A →[biIntLang] B) :
    ⇑(biheytingHomOfLangHom h) = h := rfl

/-- Pointwise evaluation of `biheytingHomOfLangHom`. -/
@[simp, grind =] theorem biheytingHomOfLangHom_apply (h : A →[biIntLang] B) (a : A) :
    biheytingHomOfLangHom h a = h a := rfl

/-- Convert a Mathlib `BiheytingHom` into a `biIntLang`-homomorphism between
`biIntStructureOfBiheyting` structures. -/
@[expose] def langHomOfBiheytingHom (h : BiheytingHom A B) : A →[biIntLang] B where
  toFun := h
  map_fun' {n} fn x := by
    cases fn with
    | top => exact map_top h
    | bot => exact map_bot h
    | and => exact map_inf h (x 0) (x 1)
    | or => exact map_sup h (x 0) (x 1)
    | imp => exact map_himp h (x 0) (x 1)
    | excl => exact map_sdiff h (x 0) (x 1)
  map_rel' {_} r := PEmpty.elim r

/-- Definitional unfolding of `langHomOfBiheytingHom`. -/
theorem langHomOfBiheytingHom_def (h : BiheytingHom A B) :
    ⇑(langHomOfBiheytingHom h) = h := rfl

/-- Pointwise evaluation of `langHomOfBiheytingHom`. -/
@[simp, grind =] theorem langHomOfBiheytingHom_apply (h : BiheytingHom A B) (a : A) :
    langHomOfBiheytingHom h a = h a := rfl

/-- Convert an injective Mathlib `BiheytingHom` into a `biIntLang`-embedding between
`biIntStructureOfBiheyting` structures. -/
@[expose] def langEmbeddingOfBiheytingHom (h : BiheytingHom A B) (hh : Function.Injective h) :
    A ↪[biIntLang] B where
  toFun := h
  inj' := hh
  map_fun' {_} fn x := (langHomOfBiheytingHom h).map_fun' fn x
  map_rel' {_} r := PEmpty.elim r

/-- Definitional unfolding of `langEmbeddingOfBiheytingHom`. -/
theorem langEmbeddingOfBiheytingHom_def (h : BiheytingHom A B) (hh : Function.Injective h) :
    ⇑(langEmbeddingOfBiheytingHom h hh) = h := rfl

/-- Pointwise evaluation of `langEmbeddingOfBiheytingHom`. -/
@[simp, grind =] theorem langEmbeddingOfBiheytingHom_apply (h : BiheytingHom A B)
    (hh : Function.Injective h) (a : A) :
    langEmbeddingOfBiheytingHom h hh a = h a := rfl

end LanguageHomBridge

section AmalgamationProof

variable {A₀ : Type u} {A₁ : Type v} {A₂ : Type w}
  [BiheytingAlgebra A₀] [BiheytingAlgebra A₁] [BiheytingAlgebra A₂]

/-- Amalgamation poset `Y` for a span `A₁ ← A₀ → A₂` of bi-Heyting algebras: pairs `(P₁, P₂)`
of prime filters whose pullbacks to `HeytingSpectrum A₀` coincide, ordered pointwise. -/
abbrev AmalgPoint (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂) :
    Type (max v w) :=
  {p : HeytingSpectrum A₁ × HeytingSpectrum A₂ // spectrumComap F₁ p.1 = spectrumComap F₂ p.2}

private def amalgLeftFun (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂) (a₁ : A₁) :
    OrderDual (UpperSet (AmalgPoint F₁ F₂)) :=
  OrderDual.toDual ⟨{p : AmalgPoint F₁ F₂ | a₁ ∈ p.1.1}, fun _ _ hpq ha ↦ hpq.1 ha⟩

private lemma mem_amalgLeftFun_iff (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂)
    {a₁ : A₁} {p : AmalgPoint F₁ F₂} :
    p ∈ (OrderDual.ofDual (amalgLeftFun F₁ F₂ a₁) : UpperSet (AmalgPoint F₁ F₂)) ↔
      a₁ ∈ p.1.1 := Iff.rfl

/-- Left canonical embedding `A₁ → OrderDual (UpperSet (AmalgPoint F₁ F₂))` as a
`BiheytingHom`. -/
def amalgLeftHom (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂)
    (hF₂ : Function.Injective F₂) :
    BiheytingHom A₁ (OrderDual (UpperSet (AmalgPoint F₁ F₂))) where
  toFun := amalgLeftFun F₁ F₂
  map_sup' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a ⊔ b ∈ p.1.1 ↔ p ∈ (OrderDual.ofDual (amalgLeftFun F₁ F₂ a ⊔ amalgLeftFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_sup_iff, mem_amalgLeftFun_iff, mem_amalgLeftFun_iff, p.1.1.sup_mem_iff]
  map_inf' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a ⊓ b ∈ p.1.1 ↔ p ∈ (OrderDual.ofDual (amalgLeftFun F₁ F₂ a ⊓ amalgLeftFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_inf_iff, mem_amalgLeftFun_iff, mem_amalgLeftFun_iff, p.1.1.inf_mem_iff]
  map_himp' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a ⇨ b ∈ p.1.1 ↔ p ∈ (OrderDual.ofDual (amalgLeftFun F₁ F₂ a ⇨ amalgLeftFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_himp_iff]
    refine ⟨fun hab q hpq ha ↦ ?_, fun h ↦ ?_⟩
    · exact (HeytingSpectrum.himp_mem_iff p.1.1 a b).mp hab q.1.1 hpq.1 ha
    · by_contra hnot
      obtain ⟨Q₁, hP₁Q₁, haQ₁, hbQ₁⟩ := (HeytingSpectrum.himp_notMem_iff p.1.1 a b).mp hnot
      have hle : spectrumComap F₂ p.1.2 ≤ spectrumComap F₁ Q₁ :=
        p.2.symm.le.trans (spectrumComap_mono F₁ hP₁Q₁)
      obtain ⟨Q₂, hP₂Q₂, hQ₂⟩ := exists_ge_spectrumComap_eq hF₂ p.1.2 (spectrumComap F₁ Q₁) hle
      exact hbQ₁ (h ⟨(Q₁, Q₂), hQ₂.symm⟩ ⟨hP₁Q₁, hP₂Q₂⟩ haQ₁)
  map_sdiff' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a \ b ∈ p.1.1 ↔ p ∈ (OrderDual.ofDual (amalgLeftFun F₁ F₂ a \ amalgLeftFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_sdiff_iff]
    refine ⟨fun hab ↦ ?_, fun ⟨q, hqp, haq, hbq⟩ ↦ ?_⟩
    · obtain ⟨Q₁, hQ₁P₁, haQ₁, hbQ₁⟩ := (spectrum_sdiff_mem_iff p.1.1 a b).mp hab
      have hle : spectrumComap F₁ Q₁ ≤ spectrumComap F₂ p.1.2 :=
        (spectrumComap_mono F₁ hQ₁P₁).trans p.2.le
      obtain ⟨Q₂, hQ₂P₂, hQ₂⟩ := exists_le_spectrumComap_eq hF₂ p.1.2 (spectrumComap F₁ Q₁) hle
      exact ⟨⟨(Q₁, Q₂), hQ₂.symm⟩, ⟨hQ₁P₁, hQ₂P₂⟩, haQ₁, hbQ₁⟩
    · exact (spectrum_sdiff_mem_iff p.1.1 a b).mpr ⟨q.1.1, hqp.1, haq, hbq⟩

/-- Membership characterization for `amalgLeftHom`. -/
@[simp, grind =] theorem mem_ofDual_amalgLeftHom_iff (F₁ : BiheytingHom A₀ A₁)
    (F₂ : BiheytingHom A₀ A₂) (hF₂ : Function.Injective F₂) (a₁ : A₁)
    (p : AmalgPoint F₁ F₂) :
    p ∈ (OrderDual.ofDual (amalgLeftHom F₁ F₂ hF₂ a₁) : UpperSet (AmalgPoint F₁ F₂)) ↔
      a₁ ∈ p.1.1 := Iff.rfl

/-- `amalgLeftHom` is injective whenever `F₂` is injective. -/
theorem amalgLeftHom_injective (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂)
    (hF₂ : Function.Injective F₂) : Function.Injective (amalgLeftHom F₁ F₂ hF₂) := by
  intro a b hab
  have hle : ∀ x y : A₁, amalgLeftHom F₁ F₂ hF₂ x = amalgLeftHom F₁ F₂ hF₂ y → x ≤ y := by
    intro x y hxy
    refine Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P₁ hP₁ hxP₁ ↦ ?_
    obtain ⟨P₂, hP₂⟩ := spectrumComap_surjective hF₂ (spectrumComap F₁ ⟨P₁, hP₁⟩)
    let p : AmalgPoint F₁ F₂ := ⟨(⟨P₁, hP₁⟩, P₂), hP₂.symm⟩
    have hp : p ∈ (OrderDual.ofDual (amalgLeftHom F₁ F₂ hF₂ x) :
        UpperSet (AmalgPoint F₁ F₂)) := hxP₁
    rw [hxy] at hp
    exact hp
  exact le_antisymm (hle a b hab) (hle b a hab.symm)

private def amalgRightFun (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂) (a₂ : A₂) :
    OrderDual (UpperSet (AmalgPoint F₁ F₂)) :=
  OrderDual.toDual ⟨{p : AmalgPoint F₁ F₂ | a₂ ∈ p.1.2}, fun _ _ hpq ha ↦ hpq.2 ha⟩

private lemma mem_amalgRightFun_iff (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂)
    {a₂ : A₂} {p : AmalgPoint F₁ F₂} :
    p ∈ (OrderDual.ofDual (amalgRightFun F₁ F₂ a₂) : UpperSet (AmalgPoint F₁ F₂)) ↔
      a₂ ∈ p.1.2 := Iff.rfl

/-- Right canonical embedding `A₂ → OrderDual (UpperSet (AmalgPoint F₁ F₂))` as a
`BiheytingHom`. -/
def amalgRightHom (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂)
    (hF₁ : Function.Injective F₁) :
    BiheytingHom A₂ (OrderDual (UpperSet (AmalgPoint F₁ F₂))) where
  toFun := amalgRightFun F₁ F₂
  map_sup' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a ⊔ b ∈ p.1.2 ↔ p ∈ (OrderDual.ofDual (amalgRightFun F₁ F₂ a ⊔ amalgRightFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_sup_iff, mem_amalgRightFun_iff, mem_amalgRightFun_iff, p.1.2.sup_mem_iff]
  map_inf' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a ⊓ b ∈ p.1.2 ↔ p ∈ (OrderDual.ofDual (amalgRightFun F₁ F₂ a ⊓ amalgRightFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_inf_iff, mem_amalgRightFun_iff, mem_amalgRightFun_iff, p.1.2.inf_mem_iff]
  map_himp' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a ⇨ b ∈ p.1.2 ↔ p ∈ (OrderDual.ofDual (amalgRightFun F₁ F₂ a ⇨ amalgRightFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_himp_iff]
    refine ⟨fun hab q hpq ha ↦ ?_, fun h ↦ ?_⟩
    · exact (HeytingSpectrum.himp_mem_iff p.1.2 a b).mp hab q.1.2 hpq.2 ha
    · by_contra hnot
      obtain ⟨Q₂, hP₂Q₂, haQ₂, hbQ₂⟩ := (HeytingSpectrum.himp_notMem_iff p.1.2 a b).mp hnot
      have hle : spectrumComap F₁ p.1.1 ≤ spectrumComap F₂ Q₂ :=
        p.2.le.trans (spectrumComap_mono F₂ hP₂Q₂)
      obtain ⟨Q₁, hP₁Q₁, hQ₁⟩ := exists_ge_spectrumComap_eq hF₁ p.1.1 (spectrumComap F₂ Q₂) hle
      exact hbQ₂ (h ⟨(Q₁, Q₂), hQ₁⟩ ⟨hP₁Q₁, hP₂Q₂⟩ haQ₂)
  map_sdiff' a b := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun p ↦ by
    change a \ b ∈ p.1.2 ↔ p ∈ (OrderDual.ofDual (amalgRightFun F₁ F₂ a \ amalgRightFun F₁ F₂ b) :
      UpperSet (AmalgPoint F₁ F₂))
    rw [mem_ofDual_sdiff_iff]
    refine ⟨fun hab ↦ ?_, fun ⟨q, hqp, haq, hbq⟩ ↦ ?_⟩
    · obtain ⟨Q₂, hQ₂P₂, haQ₂, hbQ₂⟩ := (spectrum_sdiff_mem_iff p.1.2 a b).mp hab
      have hle : spectrumComap F₂ Q₂ ≤ spectrumComap F₁ p.1.1 :=
        (spectrumComap_mono F₂ hQ₂P₂).trans p.2.symm.le
      obtain ⟨Q₁, hQ₁P₁, hQ₁⟩ := exists_le_spectrumComap_eq hF₁ p.1.1 (spectrumComap F₂ Q₂) hle
      exact ⟨⟨(Q₁, Q₂), hQ₁⟩, ⟨hQ₁P₁, hQ₂P₂⟩, haQ₂, hbQ₂⟩
    · exact (spectrum_sdiff_mem_iff p.1.2 a b).mpr ⟨q.1.2, hqp.2, haq, hbq⟩

/-- Membership characterization for `amalgRightHom`. -/
@[simp, grind =] theorem mem_ofDual_amalgRightHom_iff (F₁ : BiheytingHom A₀ A₁)
    (F₂ : BiheytingHom A₀ A₂) (hF₁ : Function.Injective F₁) (a₂ : A₂)
    (p : AmalgPoint F₁ F₂) :
    p ∈ (OrderDual.ofDual (amalgRightHom F₁ F₂ hF₁ a₂) : UpperSet (AmalgPoint F₁ F₂)) ↔
      a₂ ∈ p.1.2 := Iff.rfl

/-- `amalgRightHom` is injective whenever `F₁` is injective. -/
theorem amalgRightHom_injective (F₁ : BiheytingHom A₀ A₁) (F₂ : BiheytingHom A₀ A₂)
    (hF₁ : Function.Injective F₁) : Function.Injective (amalgRightHom F₁ F₂ hF₁) := by
  intro a b hab
  have hle : ∀ x y : A₂, amalgRightHom F₁ F₂ hF₁ x = amalgRightHom F₁ F₂ hF₁ y → x ≤ y := by
    intro x y hxy
    refine Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P₂ hP₂ hxP₂ ↦ ?_
    obtain ⟨P₁, hP₁⟩ := spectrumComap_surjective hF₁ (spectrumComap F₂ ⟨P₂, hP₂⟩)
    let p : AmalgPoint F₁ F₂ := ⟨(P₁, ⟨P₂, hP₂⟩), hP₁⟩
    have hp : p ∈ (OrderDual.ofDual (amalgRightHom F₁ F₂ hF₁ x) :
        UpperSet (AmalgPoint F₁ F₂)) := hxP₂
    rw [hxy] at hp
    exact hp
  exact le_antisymm (hle a b hab) (hle b a hab.symm)

/-- Commutativity of the amalgamation square: `amalgLeftHom (F₁ a₀) = amalgRightHom (F₂ a₀)`. -/
theorem amalgLeftHom_comp_eq (F₁ : BiheytingHom A₀ A₁) (hF₁ : Function.Injective F₁)
    (F₂ : BiheytingHom A₀ A₂) (hF₂ : Function.Injective F₂) (a₀ : A₀) :
    amalgLeftHom F₁ F₂ hF₂ (F₁ a₀) = amalgRightHom F₁ F₂ hF₁ (F₂ a₀) := by
  apply OrderDual.ofDual_inj.mp
  apply UpperSet.ext
  ext p
  simp only [SetLike.mem_coe, mem_ofDual_amalgLeftHom_iff, mem_ofDual_amalgRightHom_iff]
  exact SetLike.ext_iff.mp p.2 a₀

end AmalgamationProof

private lemma funMap_eq_of_str_eq {R : Type w} {s₁ s₂ : biIntLang.Structure R} (h : s₁ = s₂)
    {n : ℕ} (fn : biIntLang.Functions n) (x : Fin n → R) :
    @Structure.funMap biIntLang R s₁ n fn x = @Structure.funMap biIntLang R s₂ n fn x :=
  congrArg (fun s ↦ @Structure.funMap biIntLang R s n fn x) h

private def bundledToBiheytingHom {A B : Bundled.{w} biIntLang.Structure}
    (instA : BiheytingAlgebra A) (hA : @biIntStructureOfBiheyting A instA = A.str)
    (instB : BiheytingAlgebra B) (hB : @biIntStructureOfBiheyting B instB = B.str)
    (f : A ↪[biIntLang] B) : @BiheytingHom A B instA instB :=
  let _ := instA
  let _ := instB
  { toFun := f
    map_sup' := fun a b ↦ by
      have hfun := f.map_fun orOp ![a, b]
      have hL := funMap_eq_of_str_eq hA.symm orOp ![a, b]
      have hR := funMap_eq_of_str_eq hB.symm orOp (f ∘ ![a, b])
      exact (congrArg f hL).symm.trans (hfun.trans hR)
    map_inf' := fun a b ↦ by
      have hfun := f.map_fun andOp ![a, b]
      have hL := funMap_eq_of_str_eq hA.symm andOp ![a, b]
      have hR := funMap_eq_of_str_eq hB.symm andOp (f ∘ ![a, b])
      exact (congrArg f hL).symm.trans (hfun.trans hR)
    map_himp' := fun a b ↦ by
      have hfun := f.map_fun impOp ![a, b]
      have hL := funMap_eq_of_str_eq hA.symm impOp ![a, b]
      have hR := funMap_eq_of_str_eq hB.symm impOp (f ∘ ![a, b])
      exact (congrArg f hL).symm.trans (hfun.trans hR)
    map_sdiff' := fun a b ↦ by
      have hfun := f.map_fun exclOp ![a, b]
      have hL := funMap_eq_of_str_eq hA.symm exclOp ![a, b]
      have hR := funMap_eq_of_str_eq hB.symm exclOp (f ∘ ![a, b])
      exact (congrArg f hL).symm.trans (hfun.trans hR) }

private def bundledEmbeddingOfBiheytingHom {A D : Bundled.{w} biIntLang.Structure}
    (instA : BiheytingAlgebra A) (hA : @biIntStructureOfBiheyting A instA = A.str)
    (instD : BiheytingAlgebra D) (hD : @biIntStructureOfBiheyting D instD = D.str)
    (g : @BiheytingHom A D instA instD) (hg : Function.Injective g) :
    A ↪[biIntLang] D :=
  let _ := instA
  let _ := instD
  { toFun := g
    inj' := hg
    map_fun' := fun {_} fn x ↦ by
      rw [funMap_eq_of_str_eq hA.symm fn x, funMap_eq_of_str_eq hD.symm fn (g ∘ x)]
      cases fn with
      | top => exact map_top g
      | bot => exact map_bot g
      | and => exact map_inf g (x 0) (x 1)
      | or => exact map_sup g (x 0) (x 1)
      | imp => exact map_himp g (x 0) (x 1)
      | excl => exact map_sdiff g (x 0) (x 1)
    map_rel' := fun {_} r _ ↦ PEmpty.elim r }

/-- Algebraic amalgamation property for Mathlib `BiheytingAlgebra`s and `BiheytingHom`
embeddings. -/
theorem BiheytingAlgebra.amalgamation {A₀ : Type u} {A₁ : Type v} {A₂ : Type w}
    [BiheytingAlgebra A₀] [BiheytingAlgebra A₁] [BiheytingAlgebra A₂]
    (F₁ : BiheytingHom A₀ A₁) (hF₁ : Function.Injective F₁)
    (F₂ : BiheytingHom A₀ A₂) (hF₂ : Function.Injective F₂) :
    ∃ (D : Type (max v w)) (_ : BiheytingAlgebra D)
      (g₁ : BiheytingHom A₁ D) (g₂ : BiheytingHom A₂ D),
      Function.Injective g₁ ∧ Function.Injective g₂ ∧
        (g₁ : A₁ → D) ∘ F₁ = (g₂ : A₂ → D) ∘ F₂ :=
  ⟨OrderDual (UpperSet (AmalgPoint F₁ F₂)), inferInstance,
    amalgLeftHom F₁ F₂ hF₂, amalgRightHom F₁ F₂ hF₁,
    amalgLeftHom_injective F₁ F₂ hF₂, amalgRightHom_injective F₁ F₂ hF₁,
    funext (amalgLeftHom_comp_eq F₁ hF₁ F₂ hF₂)⟩

/-- The equational variety `biHeytingClass` of bi-Heyting algebras has the amalgamation
property `FirstOrder.Language.Amalgamation`. -/
theorem amalgamation_biHeytingClass :
    FirstOrder.Language.Amalgamation biHeytingClass.{w} := by
  intro A₀ A₁ A₂ f₁ f₂ hA₀ hA₁ hA₂
  obtain ⟨inst₀, hstr₀⟩ := mem_biHeytingClass_iff.mp hA₀
  obtain ⟨inst₁, hstr₁⟩ := mem_biHeytingClass_iff.mp hA₁
  obtain ⟨inst₂, hstr₂⟩ := mem_biHeytingClass_iff.mp hA₂
  let _ := inst₀
  let _ := inst₁
  let _ := inst₂
  let F₁ : BiheytingHom A₀ A₁ := bundledToBiheytingHom inst₀ hstr₀ inst₁ hstr₁ f₁
  let F₂ : BiheytingHom A₀ A₂ := bundledToBiheytingHom inst₀ hstr₀ inst₂ hstr₂ f₂
  have hF₁ : Function.Injective F₁ := f₁.injective
  have hF₂ : Function.Injective F₂ := f₂.injective
  let D : Bundled.{w} biIntLang.Structure :=
    Bundled.mk (OrderDual (UpperSet (AmalgPoint F₁ F₂)))
      (biIntStructureOfBiheyting (OrderDual (UpperSet (AmalgPoint F₁ F₂))))
  let instD : BiheytingAlgebra D := inferInstanceAs
    (BiheytingAlgebra (OrderDual (UpperSet (AmalgPoint F₁ F₂))))
  have hstrD : @biIntStructureOfBiheyting D instD = D.str := rfl
  refine ⟨D,
    bundledEmbeddingOfBiheytingHom inst₁ hstr₁ instD hstrD (amalgLeftHom F₁ F₂ hF₂)
      (amalgLeftHom_injective F₁ F₂ hF₂),
    bundledEmbeddingOfBiheytingHom inst₂ hstr₂ instD hstrD (amalgRightHom F₁ F₂ hF₁)
      (amalgRightHom_injective F₁ F₂ hF₁),
    orderDual_upperSet_mem_biHeytingClass, ?_⟩
  exact DFunLike.coe_injective (funext (amalgLeftHom_comp_eq F₁ hF₁ F₂ hF₂))

end Papers.arxiv_2503_17159
