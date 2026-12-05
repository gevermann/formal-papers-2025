module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Semigroup
   Congruences and Subsemigroups of the Direct Square", arXiv:2504.02428v1,
   https://arxiv.org/abs/2504.02428v1, DOI: https://doi.org/10.1017/S0004972725100166. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2504_02428.ByleenMonoid
public import Papers.arxiv_2504_02428.InfiniteNonDSC

/-!
# Non-Group DSC Semigroups: Theorem 4.3 and Corollary 4.4

This module formalizes the second half of Section 4 (*Non-Group DSC Semigroups*, lines 532–720) of
Callum Barber and Nik Ruškuc, *Semigroup Congruences and Subsemigroups of the Direct Square*
(`arXiv:2504.02428`):

- **2-transitivity cardinality consequences (line 532)**: When $A$ (or $B$) is nontrivial and
  $P : A \to B \to A \cup B \cup S$ is 2-transitive, both $A$ and $B$ are nontrivial and infinite
  (`IsTwoTransitiveMatrix.nontrivial_right_of_left`,
  `IsTwoTransitiveMatrix.nontrivial_left_of_right`,
  `IsTwoTransitiveMatrix.infinite_left`, `IsTwoTransitiveMatrix.infinite_right`).
- **Theorem 4.3 (`\label{byleen}`, lines 538–680)**:
  - For faithful actions $\alpha, \beta$ and a 2-transitive matrix $P$ with nontrivial $A$,
    every diagonal subsemigroup of $\mathcal{C}^1(S; \alpha, \beta; P)$ is either $\Delta$ or
    $T \times T$ (`byleen_diagonalSubsemigroup_eq_or_top`), so $\mathcal{C}^1(S; \alpha, \beta; P)$
    is DSC (`isDSC_byleenMonoid`).
  - Under the matrix compatibility condition `IsCompatibleByleenMatrix α β P`
    ($p_{a \triangleright s, b} = p_{a, s \triangleleft b}$), $\Delta \neq T \times T$, so
    $\mathcal{C}^1(S; \alpha, \beta; P)$ has precisely two diagonal subsemigroups
    (`byleen_diagonalSubsemigroups_eq_pair`).
- **Structure of $\mathcal{C}^1(S; \alpha, \beta; P)$ for Corollary 4.4 (lines 684–720)**:
  - Non-group property (`not_isGroupSemigroup_byleenMonoid`).
  - Byleen's bisimplicity theorem: if $S$ is bisimple then $\mathcal{C}^1(S; \alpha, \beta; P)$ is
    bisimple (`isBisimple_byleenMonoid`).
  - Regularity: if $S$ is regular then $\mathcal{C}^1(S; \alpha, \beta; P)$ is regular
    (`isRegular_byleenMonoid`).
  - Non-DSC subsemigroup $A^\ast \le \mathcal{C}^1(S; \alpha, \beta; P)$
    (`not_isDSC_byleenSubsemigroupA`).
- **Explicit compatible 2-transitive construction & Corollary 4.4(i)–(iii)**:
  For every countable monoid $S$, `regRightAction S`, `regLeftAction S`, and
  `countableCompatibleTwoTransitiveP S` realize faithful actions and a compatible 2-transitive
  matrix on $\mathbb{N} \times S$ (instantiated on the nontrivial group `ℤˣ`), yielding
  **Corollary 4.4(i)–(iii)** (`exists_nonGroup_isDSC`,
  `exists_nonGroup_isDSC_isRegular_isBisimple`, `exists_isDSC_subsemigroup_not_isDSC`).
-/

public section

namespace Papers.arxiv_2504_02428

open Semigroup

/-! ### 1. Cardinality Consequences of 2-Transitivity (line 532) -/

section TwoTransitiveCardinality

variable {A B S : Type*} [Monoid S] {P : A → B → ByleenAlphabet A B S}

/-- If $A$ has at least two elements and $P : A \to B \to A \cup B \cup S$ is 2-transitive, then
$B$ also has at least two elements. -/
theorem IsTwoTransitiveMatrix.nontrivial_right_of_left [Nontrivial A]
    (hP : IsTwoTransitiveMatrix P) : Nontrivial B := by
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne A
  obtain ⟨b₁, hb₁, _⟩ := hP.exists_col_of_ne ha (inlA a₁) (inrS 1)
  obtain ⟨b₂, hb₂, _⟩ := hP.exists_col_of_ne ha (inrS 1) (inlA a₁)
  refine ⟨⟨b₁, b₂, ?_⟩⟩
  rintro rfl
  have hEq : (inlA a₁ : ByleenAlphabet A B S) = inrS 1 := hb₁.symm.trans hb₂
  exact Sum.inl_ne_inr hEq

/-- If $B$ has at least two elements and $P : A \to B \to A \cup B \cup S$ is 2-transitive, then
$A$ also has at least two elements. -/
theorem IsTwoTransitiveMatrix.nontrivial_left_of_right [Nontrivial B]
    (hP : IsTwoTransitiveMatrix P) : Nontrivial A := by
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  obtain ⟨a₁, ha₁, _⟩ := hP.exists_row_of_ne hb (inrB b₁) (inrS 1)
  obtain ⟨a₂, ha₂, _⟩ := hP.exists_row_of_ne hb (inrS 1) (inrB b₁)
  refine ⟨⟨a₁, a₂, ?_⟩⟩
  rintro rfl
  have hEq : (inrB b₁ : ByleenAlphabet A B S) = inrS 1 := ha₁.symm.trans ha₂
  exact Sum.inl_ne_inr (Sum.inr.inj hEq)

/-- Remark on line 532: if $A$ is nontrivial and $P : A \to B \to A \cup B \cup S$ is
2-transitive, then $B$ is infinite. -/
theorem IsTwoTransitiveMatrix.infinite_right [Nontrivial A] (hP : IsTwoTransitiveMatrix P) :
    Infinite B := by
  have : Nontrivial B := hP.nontrivial_right_of_left
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne A
  let f : B → ByleenAlphabet A B S × ByleenAlphabet A B S := fun b ↦ (P a₁ b, P a₂ b)
  have hsurj : Function.Surjective f := fun ⟨c₁, c₂⟩ ↦ by
    obtain ⟨b, hb₁, hb₂⟩ := hP.exists_col_of_ne ha c₁ c₂
    exact ⟨b, Prod.ext hb₁ hb₂⟩
  have hfinProd : Finite (ByleenAlphabet A B S × ByleenAlphabet A B S) :=
    Finite.of_surjective f hsurj
  have hfinW : Finite (ByleenAlphabet A B S) :=
    Finite.of_surjective
      (Prod.fst : ByleenAlphabet A B S × ByleenAlphabet A B S → ByleenAlphabet A B S)
      (fun w ↦ ⟨(w, inrS (1 : S)), rfl⟩)
  let _ : Fintype (ByleenAlphabet A B S) := Fintype.ofFinite _
  have hcard : Fintype.card (ByleenAlphabet A B S × ByleenAlphabet A B S) ≤ Fintype.card B :=
    Fintype.card_le_of_surjective f hsurj
  have hB_lt : Fintype.card B < Fintype.card (ByleenAlphabet A B S) := by
    have hinj : Function.Injective (inrB (A := A) (S := S) : B → ByleenAlphabet A B S) :=
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
    have hnot_surj :
        ¬ Function.Surjective (inrB (A := A) (S := S) : B → ByleenAlphabet A B S) := by
      intro hs
      obtain ⟨b, hb⟩ := hs (inrS 1)
      exact Sum.inl_ne_inr (Sum.inr.inj hb)
    exact lt_of_le_of_ne (Fintype.card_le_of_injective _ hinj) fun hEq ↦
      hnot_surj ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hEq⟩).2
  have hsq : Fintype.card (ByleenAlphabet A B S) ≤
      Fintype.card (ByleenAlphabet A B S) * Fintype.card (ByleenAlphabet A B S) :=
    Nat.le_mul_self _
  rw [Fintype.card_prod] at hcard
  omega

/-- Remark on line 532: if $A$ is nontrivial and $P : A \to B \to A \cup B \cup S$ is
2-transitive, then $A$ is infinite. -/
theorem IsTwoTransitiveMatrix.infinite_left [Nontrivial A] (hP : IsTwoTransitiveMatrix P) :
    Infinite A := by
  have : Nontrivial B := hP.nontrivial_right_of_left
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  let f : A → ByleenAlphabet A B S × ByleenAlphabet A B S := fun a ↦ (P a b₁, P a b₂)
  have hsurj : Function.Surjective f := fun ⟨c₁, c₂⟩ ↦ by
    obtain ⟨a, ha₁, ha₂⟩ := hP.exists_row_of_ne hb c₁ c₂
    exact ⟨a, Prod.ext ha₁ ha₂⟩
  have hfinProd : Finite (ByleenAlphabet A B S × ByleenAlphabet A B S) :=
    Finite.of_surjective f hsurj
  have hfinW : Finite (ByleenAlphabet A B S) :=
    Finite.of_surjective
      (Prod.fst : ByleenAlphabet A B S × ByleenAlphabet A B S → ByleenAlphabet A B S)
      (fun w ↦ ⟨(w, inrS (1 : S)), rfl⟩)
  let _ : Fintype (ByleenAlphabet A B S) := Fintype.ofFinite _
  have hcard : Fintype.card (ByleenAlphabet A B S × ByleenAlphabet A B S) ≤ Fintype.card A :=
    Fintype.card_le_of_surjective f hsurj
  have hA_lt : Fintype.card A < Fintype.card (ByleenAlphabet A B S) := by
    have hinj : Function.Injective (inlA (B := B) (S := S) : A → ByleenAlphabet A B S) :=
      fun _ _ h ↦ Sum.inl.inj h
    have hnot_surj :
        ¬ Function.Surjective (inlA (B := B) (S := S) : A → ByleenAlphabet A B S) := by
      intro hs
      obtain ⟨a, ha⟩ := hs (inrS 1)
      exact Sum.inl_ne_inr ha
    exact lt_of_le_of_ne (Fintype.card_le_of_injective _ hinj) fun hEq ↦
      hnot_surj ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hEq⟩).2
  have hsq : Fintype.card (ByleenAlphabet A B S) ≤
      Fintype.card (ByleenAlphabet A B S) * Fintype.card (ByleenAlphabet A B S) :=
    Nat.le_mul_self _
  rw [Fintype.card_prod] at hcard
  omega

end TwoTransitiveCardinality

/-! ### 2. Theorem 4.3 (`\label{byleen}`, lines 538–680) -/

section Theorem43

variable {A B S : Type*} [Monoid S]
variable {α : A → S → A} {β : S → B → B} {P : A → B → ByleenAlphabet A B S}

private lemma byleen_mem_top_of_generators_mem
    {ρ : Subsemigroup (ByleenMonoid α β P × ByleenMonoid α β P)}
    (hdiag : IsDiagonalSubsemigroup ρ)
    (hW : ∀ w₁ w₂ : ByleenAlphabet A B S, (byleenOfW w₁, byleenOfW w₂) ∈ ρ) :
    ρ = ⊤ := by
  have hW_one : ∀ w : ByleenAlphabet A B S,
      (byleenOfW w, (1 : ByleenMonoid α β P)) ∈ ρ := fun w ↦ by
    simpa only [byleenOfW_inrS, byleenOfS_one] using hW w (inrS 1)
  have hone_W : ∀ w : ByleenAlphabet A B S,
      ((1 : ByleenMonoid α β P), byleenOfW w) ∈ ρ := fun w ↦ by
    simpa only [byleenOfW_inrS, byleenOfS_one] using hW (inrS 1) w
  have hword_one : ∀ w : FreeMonoid (ByleenAlphabet A B S),
      ((byleenMk w : ByleenMonoid α β P), (1 : ByleenMonoid α β P)) ∈ ρ := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [map_one]
      exact isDiagonalSubsemigroup_iff.mp hdiag 1
    | of_mul c w ih =>
      have hmul := ρ.mul_mem (hW_one c) ih
      simpa only [Prod.mk_mul_mk, map_mul, byleenMk_of, one_mul] using hmul
  have hone_word : ∀ w : FreeMonoid (ByleenAlphabet A B S),
      ((1 : ByleenMonoid α β P), (byleenMk w : ByleenMonoid α β P)) ∈ ρ := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [map_one]
      exact isDiagonalSubsemigroup_iff.mp hdiag 1
    | of_mul c w ih =>
      have hmul := ρ.mul_mem (hone_W c) ih
      simpa only [Prod.mk_mul_mk, map_mul, byleenMk_of, one_mul] using hmul
  ext ⟨t₁, t₂⟩
  simp only [Subsemigroup.mem_top, iff_true]
  obtain ⟨w₁, rfl⟩ := byleenMk_surjective (α := α) (β := β) (P := P) t₁
  obtain ⟨w₂, rfl⟩ := byleenMk_surjective (α := α) (β := β) (P := P) t₂
  have hmul := ρ.mul_mem (hword_one w₁) (hone_word w₂)
  simpa only [Prod.mk_mul_mk, mul_one, one_mul] using hmul

private lemma byleen_pair_ofW_mem_of_ne [Nontrivial A] [Nontrivial B]
    (hα : IsFaithfulRightAction α) (hP : IsTwoTransitiveMatrix P)
    {ρ : Subsemigroup (ByleenMonoid α β P × ByleenMonoid α β P)}
    (hdiag : IsDiagonalSubsemigroup ρ)
    {t₁ t₂ : ByleenMonoid α β P} (ht : (t₁, t₂) ∈ ρ) (hne : t₁ ≠ t₂)
    (w₁ w₂ : ByleenAlphabet A B S) :
    ((byleenOfW w₁ : ByleenMonoid α β P), (byleenOfW w₂ : ByleenMonoid α β P)) ∈ ρ := by
  have hdiag' := isDiagonalSubsemigroup_iff.mp hdiag
  obtain ⟨v, s, u, rfl⟩ := exists_byleen_normalForm t₁
  obtain ⟨y, t, x, rfl⟩ := exists_byleen_normalForm t₂
  have hconj : ∀ (d₁ d₂ : ByleenMonoid α β P) {z₁ z₂ : ByleenMonoid α β P},
      (z₁, z₂) ∈ ρ → (d₂, d₂) * (z₁, z₂) * (d₁, d₁) ∈ ρ :=
    fun d₁ d₂ _ _ hz ↦ ρ.mul_mem (ρ.mul_mem (hdiag' d₂) hz) (hdiag' d₁)
  by_cases huv : u = x
  · subst huv
    by_cases hvy : v = y
    · subst hvy
      have hst : s ≠ t := fun h ↦ hne (by rw [h])
      obtain ⟨dR, hdR⟩ := byleen_claim1 (α := α) (β := β) hP u
      obtain ⟨dL, hdL⟩ := byleen_claim4 (α := α) (β := β) hP v
      have hst_mem : ((byleenOfS s : ByleenMonoid α β P), byleenOfS t) ∈ ρ := by
        have hstep := hconj dR dL ht
        have hEq : (dL, dL) * (byleenWordB v * byleenOfS s * byleenWordA u,
            byleenWordB v * byleenOfS t * byleenWordA u) * (dR, dR) =
            (byleenOfS s, byleenOfS t) := by
          have hdL₁ : dL * byleenWordB v = 1 := (congrArg Prod.fst hdL).symm
          have hdR₁ : byleenWordA u * dR = 1 := (congrArg Prod.fst hdR).symm
          ext <;> dsimp only [Prod.fst_mul, Prod.snd_mul]
          · calc dL * (byleenWordB v * byleenOfS s * byleenWordA u) * dR
                = (dL * byleenWordB v) * byleenOfS s * (byleenWordA u * dR) := by
                    simp only [mul_assoc]
              _ = byleenOfS s := by rw [hdL₁, hdR₁, one_mul, mul_one]
          · calc dL * (byleenWordB v * byleenOfS t * byleenWordA u) * dR
                = (dL * byleenWordB v) * byleenOfS t * (byleenWordA u * dR) := by
                    simp only [mul_assoc]
              _ = byleenOfS t := by rw [hdL₁, hdR₁, one_mul, mul_one]
        exact hEq ▸ hstep
      obtain ⟨a, ha⟩ := hα.exists_ne hst
      have ha_mem : ((byleenOfA (α a s) : ByleenMonoid α β P), byleenOfA (α a t)) ∈ ρ := by
        have h1 := ρ.mul_mem (hdiag' (byleenOfA a)) hst_mem
        simpa only [Prod.mk_mul_mk, byleenOfA_mul_byleenOfS] using h1
      have hne_word : FreeMonoid.of (α a s) ≠ FreeMonoid.of (α a t) :=
        fun h ↦ ha (FreeMonoid.of_injective h)
      obtain ⟨d₁, d₂, hd⟩ := byleen_claim3 (α := α) (β := β) hP hne_word w₁ w₂
      have hfinal := hconj d₁ d₂ ha_mem
      simp only [byleenWordA_of] at hd
      exact hd ▸ hfinal
    · obtain ⟨dR, hdR⟩ := byleen_claim1 (α := α) (β := β) hP u
      obtain ⟨dL, q, hq, hcase⟩ := byleen_claim5 (α := α) (β := β) hP hvy
      let b₀ : B := Classical.arbitrary B
      have hstep : ((dL * byleenWordB v : ByleenMonoid α β P) * byleenOfS s,
          (dL * byleenWordB y) * byleenOfS t) ∈ ρ := by
        have h1 := hconj dR dL ht
        have hdR₁ : byleenWordA u * dR = 1 := (congrArg Prod.fst hdR).symm
        have hEq : (dL, dL) * (byleenWordB v * byleenOfS s * byleenWordA u,
            byleenWordB y * byleenOfS t * byleenWordA u) * (dR, dR) =
            ((dL * byleenWordB v) * byleenOfS s, (dL * byleenWordB y) * byleenOfS t) := by
          ext <;> dsimp only [Prod.fst_mul, Prod.snd_mul]
          · calc dL * (byleenWordB v * byleenOfS s * byleenWordA u) * dR
                = (dL * byleenWordB v) * byleenOfS s * (byleenWordA u * dR) := by
                    simp only [mul_assoc]
              _ = (dL * byleenWordB v) * byleenOfS s := by rw [hdR₁, mul_one]
          · calc dL * (byleenWordB y * byleenOfS t * byleenWordA u) * dR
                = (dL * byleenWordB y) * byleenOfS t * (byleenWordA u * dR) := by
                    simp only [mul_assoc]
              _ = (dL * byleenWordB y) * byleenOfS t := by rw [hdR₁, mul_one]
        exact hEq ▸ h1
      have hlen_q : 0 < q.toList.length := by
        rcases q with ⟨_ | ⟨b, l⟩⟩
        · exact (hq rfl).elim
        · simp
      rcases hcase with h1 | h2
      · have hdLv : dL * byleenWordB v = 1 := (congrArg Prod.fst h1).symm
        have hdLy : dL * byleenWordB y = byleenWordB q := (congrArg Prod.snd h1).symm
        rw [hdLv, hdLy, one_mul] at hstep
        have hb_mem := ρ.mul_mem hstep (hdiag' (byleenOfB b₀))
        have hb_eq : ((byleenOfS s, byleenWordB q * byleenOfS t) :
            ByleenMonoid α β P × ByleenMonoid α β P) *
            (byleenOfB b₀, byleenOfB b₀) =
            (byleenWordB (FreeMonoid.of (β s b₀)),
              byleenWordB (q * FreeMonoid.of (β t b₀))) := by
          ext <;> simp [map_mul, mul_assoc]
        rw [hb_eq] at hb_mem
        have hne_w : FreeMonoid.of (β s b₀) ≠ q * FreeMonoid.of (β t b₀) := by
          intro hEq
          have hlen := congrArg (fun w : FreeMonoid B ↦ w.toList.length) hEq
          simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul,
            List.length_append] at hlen
          omega
        obtain ⟨d₁, d₂, hd⟩ := byleen_claim6 (α := α) (β := β) hP hne_w w₁ w₂
        exact hd ▸ hconj d₁ d₂ hb_mem
      · have hdLv : dL * byleenWordB v = byleenWordB q := (congrArg Prod.fst h2).symm
        have hdLy : dL * byleenWordB y = 1 := (congrArg Prod.snd h2).symm
        rw [hdLv, hdLy, one_mul] at hstep
        have hb_mem := ρ.mul_mem hstep (hdiag' (byleenOfB b₀))
        have hb_eq : ((byleenWordB q * byleenOfS s, byleenOfS t) :
            ByleenMonoid α β P × ByleenMonoid α β P) *
            (byleenOfB b₀, byleenOfB b₀) =
            (byleenWordB (q * FreeMonoid.of (β s b₀)),
              byleenWordB (FreeMonoid.of (β t b₀))) := by
          ext <;> simp [map_mul, mul_assoc]
        rw [hb_eq] at hb_mem
        have hne_w : q * FreeMonoid.of (β s b₀) ≠ FreeMonoid.of (β t b₀) := by
          intro hEq
          have hlen := congrArg (fun w : FreeMonoid B ↦ w.toList.length) hEq
          simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul,
            List.length_append] at hlen
          omega
        obtain ⟨d₁, d₂, hd⟩ := byleen_claim6 (α := α) (β := β) hP hne_w w₁ w₂
        exact hd ▸ hconj d₁ d₂ hb_mem
  · by_cases hvy : v = y
    · subst hvy
      obtain ⟨dR, p, hp, hcase⟩ := byleen_claim2 (α := α) (β := β) hP huv
      obtain ⟨dL, hdL⟩ := byleen_claim4 (α := α) (β := β) hP v
      let a₀ : A := Classical.arbitrary A
      have hstep : (byleenOfS s * (byleenWordA u * dR : ByleenMonoid α β P),
          byleenOfS t * (byleenWordA x * dR)) ∈ ρ := by
        have h1 := hconj dR dL ht
        have hdL₁ : dL * byleenWordB v = 1 := (congrArg Prod.fst hdL).symm
        have hEq : (dL, dL) * (byleenWordB v * byleenOfS s * byleenWordA u,
            byleenWordB v * byleenOfS t * byleenWordA x) * (dR, dR) =
            (byleenOfS s * (byleenWordA u * dR), byleenOfS t * (byleenWordA x * dR)) := by
          ext <;> dsimp only [Prod.fst_mul, Prod.snd_mul]
          · calc dL * (byleenWordB v * byleenOfS s * byleenWordA u) * dR
                = (dL * byleenWordB v) * byleenOfS s * (byleenWordA u * dR) := by
                    simp only [mul_assoc]
              _ = byleenOfS s * (byleenWordA u * dR) := by rw [hdL₁, one_mul]
          · calc dL * (byleenWordB v * byleenOfS t * byleenWordA x) * dR
                = (dL * byleenWordB v) * byleenOfS t * (byleenWordA x * dR) := by
                    simp only [mul_assoc]
              _ = byleenOfS t * (byleenWordA x * dR) := by rw [hdL₁, one_mul]
        exact hEq ▸ h1
      have hlen_p : 0 < p.toList.length := by
        rcases p with ⟨_ | ⟨a, l⟩⟩
        · exact (hp rfl).elim
        · simp
      rcases hcase with h1 | h2
      · have huR : byleenWordA u * dR = 1 := (congrArg Prod.fst h1).symm
        have hxR : byleenWordA x * dR = byleenWordA p := (congrArg Prod.snd h1).symm
        rw [huR, hxR, mul_one] at hstep
        have ha_mem := ρ.mul_mem (hdiag' (byleenOfA a₀)) hstep
        have ha_eq : ((byleenOfA a₀, byleenOfA a₀) :
            ByleenMonoid α β P × ByleenMonoid α β P) *
            (byleenOfS s, byleenOfS t * byleenWordA p) =
            (byleenWordA (FreeMonoid.of (α a₀ s)),
              byleenWordA (FreeMonoid.of (α a₀ t) * p)) := by
          ext <;> simp [map_mul, ← mul_assoc]
        rw [ha_eq] at ha_mem
        have hne_w : FreeMonoid.of (α a₀ s) ≠ FreeMonoid.of (α a₀ t) * p := by
          intro hEq
          have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hEq
          simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul,
            List.length_append] at hlen
          omega
        obtain ⟨d₁, d₂, hd⟩ := byleen_claim3 (α := α) (β := β) hP hne_w w₁ w₂
        exact hd ▸ hconj d₁ d₂ ha_mem
      · have huR : byleenWordA u * dR = byleenWordA p := (congrArg Prod.fst h2).symm
        have hxR : byleenWordA x * dR = 1 := (congrArg Prod.snd h2).symm
        rw [huR, hxR, mul_one] at hstep
        have ha_mem := ρ.mul_mem (hdiag' (byleenOfA a₀)) hstep
        have ha_eq : ((byleenOfA a₀, byleenOfA a₀) :
            ByleenMonoid α β P × ByleenMonoid α β P) *
            (byleenOfS s * byleenWordA p, byleenOfS t) =
            (byleenWordA (FreeMonoid.of (α a₀ s) * p),
              byleenWordA (FreeMonoid.of (α a₀ t))) := by
          ext <;> simp [map_mul, ← mul_assoc]
        rw [ha_eq] at ha_mem
        have hne_w : FreeMonoid.of (α a₀ s) * p ≠ FreeMonoid.of (α a₀ t) := by
          intro hEq
          have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hEq
          simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul,
            List.length_append] at hlen
          omega
        obtain ⟨d₁, d₂, hd⟩ := byleen_claim3 (α := α) (β := β) hP hne_w w₁ w₂
        exact hd ▸ hconj d₁ d₂ ha_mem
    · obtain ⟨dR, p, hp, hcaseA⟩ := byleen_claim2 (α := α) (β := β) hP huv
      obtain ⟨dL, q, _, hcaseB⟩ := byleen_claim5 (α := α) (β := β) hP hvy
      let a₀ : A := Classical.arbitrary A
      obtain ⟨a₁, ha₁⟩ := exists_byleenOfA_left_reduce (α := α) (β := β) hP q a₀
      have hp_ne_len : ∀ {p₁ p₂ : FreeMonoid A},
          (p₁ = 1 ∧ p₂ = p) ∨ (p₁ = p ∧ p₂ = 1) →
            p₁.toList.length ≠ p₂.toList.length := by
        intro p₁ p₂ h
        have hlen_p : 0 < p.toList.length := by
          rcases p with ⟨_ | ⟨a, l⟩⟩
          · exact (hp rfl).elim
          · simp
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [FreeMonoid.toList_one, List.length_nil]
          omega
        · simp only [FreeMonoid.toList_one, List.length_nil]
          omega
      obtain ⟨p₁, p₂, hp_cases, huR, hxR⟩ :
          ∃ p₁ p₂ : FreeMonoid A,
            ((p₁ = 1 ∧ p₂ = p) ∨ (p₁ = p ∧ p₂ = 1)) ∧
              (byleenWordA u : ByleenMonoid α β P) * dR = byleenWordA p₁ ∧
              (byleenWordA x : ByleenMonoid α β P) * dR = byleenWordA p₂ := by
        rcases hcaseA with h1 | h2
        · exact ⟨1, p, Or.inl ⟨rfl, rfl⟩,
            by simpa using (congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
        · exact ⟨p, 1, Or.inr ⟨rfl, rfl⟩,
            (congrArg Prod.fst h2).symm, by simpa using (congrArg Prod.snd h2).symm⟩
      have hstep : ((dL * byleenWordB v : ByleenMonoid α β P) * byleenOfS s * byleenWordA p₁,
          (dL * byleenWordB y) * byleenOfS t * byleenWordA p₂) ∈ ρ := by
        have h1 := hconj dR dL ht
        have hEq : (dL, dL) * (byleenWordB v * byleenOfS s * byleenWordA u,
            byleenWordB y * byleenOfS t * byleenWordA x) * (dR, dR) =
            ((dL * byleenWordB v) * byleenOfS s * byleenWordA p₁,
             (dL * byleenWordB y) * byleenOfS t * byleenWordA p₂) := by
          ext <;> dsimp only [Prod.fst_mul, Prod.snd_mul]
          · calc dL * (byleenWordB v * byleenOfS s * byleenWordA u) * dR
                = (dL * byleenWordB v) * byleenOfS s * (byleenWordA u * dR) := by
                    simp only [mul_assoc]
              _ = (dL * byleenWordB v) * byleenOfS s * byleenWordA p₁ := by rw [huR]
          · calc dL * (byleenWordB y * byleenOfS t * byleenWordA x) * dR
                = (dL * byleenWordB y) * byleenOfS t * (byleenWordA x * dR) := by
                    simp only [mul_assoc]
              _ = (dL * byleenWordB y) * byleenOfS t * byleenWordA p₂ := by rw [hxR]
        exact hEq ▸ h1
      have hlen_ne := hp_ne_len hp_cases
      rcases hcaseB with h1 | h2
      · have hdLv : dL * byleenWordB v = 1 := (congrArg Prod.fst h1).symm
        have hdLy : dL * byleenWordB y = byleenWordB q := (congrArg Prod.snd h1).symm
        rw [hdLv, hdLy, one_mul] at hstep
        have ha_mem := ρ.mul_mem (hdiag' (byleenOfA a₁)) hstep
        have ha_eq : ((byleenOfA a₁, byleenOfA a₁) :
            ByleenMonoid α β P × ByleenMonoid α β P) *
            (byleenOfS s * byleenWordA p₁, byleenWordB q * byleenOfS t * byleenWordA p₂) =
            (byleenWordA (FreeMonoid.of (α a₁ s) * p₁),
              byleenWordA (FreeMonoid.of (α a₀ t) * p₂)) := by
          ext <;> dsimp only [Prod.fst_mul, Prod.snd_mul]
          · simp [map_mul, ← mul_assoc]
          · calc byleenOfA a₁ * (byleenWordB q * byleenOfS t * byleenWordA p₂)
                = ((byleenOfA a₁ * byleenWordB q) * byleenOfS t) * byleenWordA p₂ := by
                    simp only [mul_assoc]
              _ = (byleenOfA a₀ * byleenOfS t) * byleenWordA p₂ := by rw [ha₁]
              _ = byleenWordA (FreeMonoid.of (α a₀ t) * p₂) := by simp [map_mul]
        rw [ha_eq] at ha_mem
        have hne_w : FreeMonoid.of (α a₁ s) * p₁ ≠ FreeMonoid.of (α a₀ t) * p₂ := by
          intro hEq
          have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hEq
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
            List.length_singleton] at hlen
          omega
        obtain ⟨d₁, d₂, hd⟩ := byleen_claim3 (α := α) (β := β) hP hne_w w₁ w₂
        exact hd ▸ hconj d₁ d₂ ha_mem
      · have hdLv : dL * byleenWordB v = byleenWordB q := (congrArg Prod.fst h2).symm
        have hdLy : dL * byleenWordB y = 1 := (congrArg Prod.snd h2).symm
        rw [hdLv, hdLy, one_mul] at hstep
        have ha_mem := ρ.mul_mem (hdiag' (byleenOfA a₁)) hstep
        have ha_eq : ((byleenOfA a₁, byleenOfA a₁) :
            ByleenMonoid α β P × ByleenMonoid α β P) *
            (byleenWordB q * byleenOfS s * byleenWordA p₁, byleenOfS t * byleenWordA p₂) =
            (byleenWordA (FreeMonoid.of (α a₀ s) * p₁),
              byleenWordA (FreeMonoid.of (α a₁ t) * p₂)) := by
          ext <;> dsimp only [Prod.fst_mul, Prod.snd_mul]
          · calc byleenOfA a₁ * (byleenWordB q * byleenOfS s * byleenWordA p₁)
                = ((byleenOfA a₁ * byleenWordB q) * byleenOfS s) * byleenWordA p₁ := by
                    simp only [mul_assoc]
              _ = (byleenOfA a₀ * byleenOfS s) * byleenWordA p₁ := by rw [ha₁]
              _ = byleenWordA (FreeMonoid.of (α a₀ s) * p₁) := by simp [map_mul]
          · simp [map_mul, ← mul_assoc]
        rw [ha_eq] at ha_mem
        have hne_w : FreeMonoid.of (α a₀ s) * p₁ ≠ FreeMonoid.of (α a₁ t) * p₂ := by
          intro hEq
          have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hEq
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
            List.length_singleton] at hlen
          omega
        obtain ⟨d₁, d₂, hd⟩ := byleen_claim3 (α := α) (β := β) hP hne_w w₁ w₂
        exact hd ▸ hconj d₁ d₂ ha_mem

/-- **Theorem 4.3 (`\label{byleen}`, dichotomy direction, lines 538–680)**:
When $A$ is nontrivial, $\alpha$ is a faithful right monoid action, and $P$ is 2-transitive,
every diagonal subsemigroup of $\mathcal{C}^1(S; \alpha, \beta; P)$ is either the diagonal
$\Delta$ or the full direct square $\top$. -/
theorem byleen_diagonalSubsemigroup_eq_or_top [Nontrivial A]
    (hα : IsFaithfulRightAction α) (hP : IsTwoTransitiveMatrix P)
    (ρ : Subsemigroup (ByleenMonoid α β P × ByleenMonoid α β P))
    (hdiag : IsDiagonalSubsemigroup ρ) :
    ρ = diagonalSubsemigroup (ByleenMonoid α β P) ∨ ρ = ⊤ := by
  have : Nontrivial B := hP.nontrivial_right_of_left
  by_cases hex : ∃ t₁ t₂ : ByleenMonoid α β P, (t₁, t₂) ∈ ρ ∧ t₁ ≠ t₂
  · rcases hex with ⟨t₁, t₂, ht, hne⟩
    refine Or.inr (byleen_mem_top_of_generators_mem hdiag fun w₁ w₂ ↦
      byleen_pair_ofW_mem_of_ne hα hP hdiag ht hne w₁ w₂)
  · left
    ext ⟨t₁, t₂⟩
    rw [mem_diagonalSubsemigroup_iff]
    refine ⟨fun hmem ↦ ?_, fun hEq ↦ ?_⟩
    · by_contra hne
      exact hex ⟨t₁, t₂, hmem, hne⟩
    · dsimp only at hEq
      subst hEq
      exact isDiagonalSubsemigroup_iff.mp hdiag t₁

/-- Every Byleen monoid $\mathcal{C}^1(S; \alpha, \beta; P)$ with nontrivial $A$, faithful right
action $\alpha$, and 2-transitive $P$ is DSC. -/
theorem isDSC_byleenMonoid [Nontrivial A]
    (hα : IsFaithfulRightAction α) (hP : IsTwoTransitiveMatrix P) :
    IsDSC (ByleenMonoid α β P) := by
  rw [isDSC_iff]
  intro ρ hdiag
  rcases byleen_diagonalSubsemigroup_eq_or_top hα hP ρ hdiag with rfl | rfl
  · exact isCongruenceSubsemigroup_diagonalSubsemigroup _
  · exact isCongruenceSubsemigroup_top _

/-- **Theorem 4.3 (`\label{byleen}`, exact two-element characterization, repaired with
`IsCompatibleByleenMatrix` and `[Nontrivial A]`)**: Under faithful actions $\alpha, \beta$,
nontrivial $A$, and a compatible 2-transitive matrix $P$, $\mathcal{C}^1(S; \alpha, \beta; P)$ has
precisely two diagonal subsemigroups: $\Delta$ and $\top$, with $\Delta \neq \top$. -/
theorem byleen_diagonalSubsemigroups_eq_pair [Nontrivial A]
    (hα : IsFaithfulRightAction α) (hβ : IsFaithfulLeftAction β)
    (hP : IsTwoTransitiveMatrix P) (hCompat : IsCompatibleByleenMatrix α β P) :
    {ρ : Subsemigroup (ByleenMonoid α β P × ByleenMonoid α β P) |
        IsDiagonalSubsemigroup ρ} =
      {diagonalSubsemigroup (ByleenMonoid α β P), ⊤} ∧
      diagonalSubsemigroup (ByleenMonoid α β P) ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨byleen_diagonalSubsemigroup_eq_or_top hα hP ρ, ?_⟩
    rintro (rfl | rfl)
    · exact isDiagonalSubsemigroup_diagonalSubsemigroup _
    · exact isDiagonalSubsemigroup_top _
  · intro hEq
    let a : A := Classical.arbitrary A
    have hmem : ((byleenOfA a : ByleenMonoid α β P), (1 : ByleenMonoid α β P)) ∈
        diagonalSubsemigroup (ByleenMonoid α β P) := by
      rw [hEq]
      exact Subsemigroup.mem_top _
    have ha1 : (byleenOfA a : ByleenMonoid α β P) = 1 :=
      mem_diagonalSubsemigroup_iff.mp hmem
    have hnf := congrArg (fun t ↦ (byleenToNF hα.isRightMonoidAction
      hβ.isLeftMonoidAction hCompat t).u)
      (show byleenWordB 1 * byleenOfS 1 * byleenWordA (FreeMonoid.of a) =
        byleenWordB 1 * byleenOfS 1 * byleenWordA 1 by simpa using ha1)
    simp only [byleenToNF_eval] at hnf
    have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hnf
    simp at hlen

end Theorem43

/-! ### 3. Non-Group, Bisimplicity, Regularity, and Non-DSC Subsemigroup Properties -/

section ByleenStructureProperties

variable {A B S : Type*} [Monoid S]
variable {α : A → S → A} {β : S → B → B} {P : A → B → ByleenAlphabet A B S}

/-- **Corollary 4.4(i) structure lemma (lines 699–701)**: Under compatible actions and nonempty $A$,
no element of $A$ has a left inverse in $\mathcal{C}^1(S; \alpha, \beta; P)$, so
$\mathcal{C}^1(S; \alpha, \beta; P)$ is not a group. -/
theorem not_isGroupSemigroup_byleenMonoid [Nonempty A]
    (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) :
    ¬ IsGroupSemigroup (ByleenMonoid α β P) := by
  intro hG
  obtain ⟨e, hid, hinv⟩ := isGroupSemigroup_iff_exists_identity_and_inv.mp hG
  have he1 : e = 1 := by
    have h1 := (hid 1).2
    rwa [one_mul] at h1
  let a : A := Classical.arbitrary A
  obtain ⟨t, _, hta⟩ := hinv (byleenOfA a)
  rw [he1] at hta
  obtain ⟨v, s, u, rfl⟩ := exists_byleen_normalForm t
  have hprod : (byleenWordB v * byleenOfS s * byleenWordA u : ByleenMonoid α β P) * byleenOfA a =
      byleenWordB v * byleenOfS s * byleenWordA (u * FreeMonoid.of a) := by
    simp [map_mul, mul_assoc]
  rw [hprod] at hta
  have hnf := congrArg (fun z ↦ (byleenToNF hα hβ hCompat z).u)
    (show byleenWordB v * byleenOfS s * byleenWordA (u * FreeMonoid.of a) =
      byleenWordB 1 * byleenOfS 1 * byleenWordA 1 by simpa using hta)
  simp only [byleenToNF_eval] at hnf
  have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hnf
  simp at hlen

private lemma greenR_of_mulHom {T₁ T₂ : Type*} [Semigroup T₁] [Semigroup T₂]
    (f : T₁ →ₙ* T₂) {a b : T₁} (h : GreenR a b) : GreenR (f a) (f b) := by
  have step : ∀ {x y : T₁}, GreenRLE x y → GreenRLE (f x) (f y) := by
    intro x y hxy
    rcases greenRLE_iff.mp hxy with ⟨u, hu⟩
    cases u with
    | one =>
      simp only [mul_one, WithOne.coe_inj] at hu
      rw [hu]
    | coe c =>
      simp only [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have hfx : f x = f y * f c := by rw [← hu, map_mul]
      rw [hfx]
      exact greenRLE_mul_right (f y) (f c)
  exact greenR_iff.mpr ⟨step (greenR_iff.mp h).1, step (greenR_iff.mp h).2⟩

private lemma greenL_of_mulHom {T₁ T₂ : Type*} [Semigroup T₁] [Semigroup T₂]
    (f : T₁ →ₙ* T₂) {a b : T₁} (h : GreenL a b) : GreenL (f a) (f b) := by
  have step : ∀ {x y : T₁}, GreenLLE x y → GreenLLE (f x) (f y) := by
    intro x y hxy
    rcases greenLLE_iff.mp hxy with ⟨u, hu⟩
    cases u with
    | one =>
      simp only [one_mul, WithOne.coe_inj] at hu
      rw [hu]
    | coe c =>
      simp only [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have hfx : f x = f c * f y := by rw [← hu, map_mul]
      rw [hfx]
      exact greenLLE_mul_left (f c) (f y)
  exact greenL_iff.mpr ⟨step (greenL_iff.mp h).1, step (greenL_iff.mp h).2⟩

private lemma greenD_of_mulHom {T₁ T₂ : Type*} [Semigroup T₁] [Semigroup T₂]
    (f : T₁ →ₙ* T₂) {a b : T₁} (h : GreenD a b) : GreenD (f a) (f b) := by
  rcases greenD_iff.mp h with ⟨c, hac, hcb⟩
  exact greenD_iff.mpr ⟨f c, greenL_of_mulHom f hac, greenR_of_mulHom f hcb⟩

/-- **Byleen's bisimplicity theorem (cited on line 704)**: If $S$ is bisimple, $A$ is nontrivial,
and $P$ is 2-transitive, then $\mathcal{C}^1(S; \alpha, \beta; P)$ is bisimple. -/
theorem isBisimple_byleenMonoid [Nontrivial A] (hP : IsTwoTransitiveMatrix P)
    (hS : IsBisimple S) : IsBisimple (ByleenMonoid α β P) := by
  have : Nontrivial B := hP.nontrivial_right_of_left
  have hD_ofS : ∀ t : ByleenMonoid α β P, ∃ s : S, GreenD t (byleenOfS s) := by
    intro t
    obtain ⟨v, s, u, rfl⟩ := exists_byleen_normalForm t
    obtain ⟨y, hy⟩ := exists_byleenWordB_right_inv (α := α) (β := β) hP u
    obtain ⟨x, hx⟩ := exists_byleenWordA_left_inv (α := α) (β := β) hP v
    have hR : GreenR (byleenWordB v * byleenOfS s * byleenWordA u : ByleenMonoid α β P)
        (byleenWordB v * byleenOfS s) := by
      refine greenR_iff.mpr ⟨greenRLE_mul_right _ _, ?_⟩
      have hmul : (byleenWordB v * byleenOfS s * byleenWordA u : ByleenMonoid α β P) *
          byleenWordB y = byleenWordB v * byleenOfS s := by
        rw [mul_assoc, hy, mul_one]
      have hle := greenRLE_mul_right
        (byleenWordB v * byleenOfS s * byleenWordA u : ByleenMonoid α β P) (byleenWordB y)
      rwa [hmul] at hle
    have hL : GreenL (byleenWordB v * byleenOfS s : ByleenMonoid α β P) (byleenOfS s) := by
      refine greenL_iff.mpr ⟨greenLLE_mul_left _ _, ?_⟩
      have hmul : (byleenWordA x : ByleenMonoid α β P) * (byleenWordB v * byleenOfS s) =
          byleenOfS s := by
        rw [← mul_assoc, hx, one_mul]
      have hle := greenLLE_mul_left (byleenWordA x : ByleenMonoid α β P)
        (byleenWordB v * byleenOfS s)
      rwa [hmul] at hle
    exact ⟨s, hR.greenD.trans hL.greenD⟩
  rw [isBisimple_iff]
  intro t₁ t₂
  obtain ⟨s₁, hs₁⟩ := hD_ofS t₁
  obtain ⟨s₂, hs₂⟩ := hD_ofS t₂
  have hsD : GreenD (byleenOfS s₁ : ByleenMonoid α β P) (byleenOfS s₂) :=
    greenD_of_mulHom (byleenOfS (α := α) (β := β) (P := P)).toMulHom
      (isBisimple_iff.mp hS s₁ s₂)
  exact (hs₁.trans hsD).trans hs₂.symm

/-- **Corollary 4.4(ii) regularity theorem (lines 705–715)**: If $S$ is regular, $A$ is nontrivial,
and $P$ is 2-transitive, then $\mathcal{C}^1(S; \alpha, \beta; P)$ is regular. -/
theorem isRegular_byleenMonoid [Nontrivial A] (hP : IsTwoTransitiveMatrix P)
    (hS : Semigroup.IsRegular S) : Semigroup.IsRegular (ByleenMonoid α β P) := by
  have : Nontrivial B := hP.nontrivial_right_of_left
  rw [Semigroup.isRegular_iff]
  intro t
  obtain ⟨v, s, u, rfl⟩ := exists_byleen_normalForm t
  obtain ⟨s', hs'⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp
    (Semigroup.isRegular_iff.mp hS s)
  obtain ⟨hs₁, hs₂⟩ := isSemigroupInverse_iff.mp hs'
  obtain ⟨y, hy⟩ := exists_byleenWordB_right_inv (α := α) (β := β) hP u
  obtain ⟨x, hx⟩ := exists_byleenWordA_left_inv (α := α) (β := β) hP v
  refine isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr
    ⟨byleenWordB y * byleenOfS s' * byleenWordA x, isSemigroupInverse_iff.mpr ⟨?_, ?_⟩⟩
  · calc
      (byleenWordB v * byleenOfS s * byleenWordA u : ByleenMonoid α β P) *
          (byleenWordB y * byleenOfS s' * byleenWordA x) *
          (byleenWordB v * byleenOfS s * byleenWordA u)
        = byleenWordB v * byleenOfS s * (byleenWordA u * byleenWordB y) * byleenOfS s' *
            (byleenWordA x * byleenWordB v) * byleenOfS s * byleenWordA u := by
            simp only [mul_assoc]
      _ = byleenWordB v * (byleenOfS s * byleenOfS s' * byleenOfS s) * byleenWordA u := by
            rw [hy, hx]; simp only [mul_one, mul_assoc]
      _ = byleenWordB v * byleenOfS s * byleenWordA u := by
            rw [byleenOfS_mul_byleenOfS, byleenOfS_mul_byleenOfS, hs₁]
  · calc
      (byleenWordB y * byleenOfS s' * byleenWordA x : ByleenMonoid α β P) *
          (byleenWordB v * byleenOfS s * byleenWordA u) *
          (byleenWordB y * byleenOfS s' * byleenWordA x)
        = byleenWordB y * byleenOfS s' * (byleenWordA x * byleenWordB v) * byleenOfS s *
            (byleenWordA u * byleenWordB y) * byleenOfS s' * byleenWordA x := by
            simp only [mul_assoc]
      _ = byleenWordB y * (byleenOfS s' * byleenOfS s * byleenOfS s') * byleenWordA x := by
            rw [hx, hy]; simp only [mul_one, mul_assoc]
      _ = byleenWordB y * byleenOfS s' * byleenWordA x := by
            rw [byleenOfS_mul_byleenOfS, byleenOfS_mul_byleenOfS, hs₂]

/-- For any nonempty alphabet $A$, the free monoid $A^\ast$ is not simple (the nonempty words form
a proper nonempty two-sided ideal), and therefore is not DSC (line 719). -/
theorem not_isDSC_freeMonoid [Nonempty A] : ¬ IsDSC (FreeMonoid A) := by
  intro hDSC
  let I : Set (FreeMonoid A) := {w : FreeMonoid A | w ≠ 1}
  have hI : IsTwoSidedIdeal I := by
    refine isTwoSidedIdeal_iff.mpr ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
    · intro hEq
      have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hEq
      simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
        List.length_nil] at hlen
      have hxlen : x.toList.length = 0 := by omega
      exact hx (FreeMonoid.ext (List.eq_nil_of_length_eq_zero hxlen))
    · intro hEq
      have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) hEq
      simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
        List.length_nil] at hlen
      have hxlen : x.toList.length = 0 := by omega
      exact hx (FreeMonoid.ext (List.eq_nil_of_length_eq_zero hxlen))
  let a : A := Classical.arbitrary A
  have hne : I.Nonempty := ⟨FreeMonoid.of a, fun h ↦ by
    have hlen := congrArg (fun w : FreeMonoid A ↦ w.toList.length) h
    simp at hlen⟩
  have huniv := hDSC.eq_univ_of_isTwoSidedIdeal hI hne
  have h1 : (1 : FreeMonoid A) ∈ I := by rw [huniv]; trivial
  exact h1 rfl

/-- The subsemigroup $A^\ast$ inside $\mathcal{C}^1(S; \alpha, \beta; P)$ (line 719). -/
def byleenSubsemigroupA (α : A → S → A) (β : S → B → B)
    (P : A → B → ByleenAlphabet A B S) : Subsemigroup (ByleenMonoid α β P) where
  carrier := Set.range (byleenWordA (α := α) (β := β) (P := P))
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, map_mul byleenWordA u v⟩

@[simp] theorem mem_byleenSubsemigroupA_iff {t : ByleenMonoid α β P} :
    t ∈ byleenSubsemigroupA α β P ↔ ∃ u : FreeMonoid A, byleenWordA u = t := Iff.rfl

/-- **Corollary 4.4(iii) subsemigroup lemma (line 719)**: When $A$ is nonempty and $P$ is
compatible, the subsemigroup $A^\ast \le \mathcal{C}^1(S; \alpha, \beta; P)$ is isomorphic to
`FreeMonoid A` and hence is not DSC. -/
theorem not_isDSC_byleenSubsemigroupA [Nonempty A]
    (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) :
    ¬ IsDSC (byleenSubsemigroupA α β P) := by
  have hinj := byleenWordA_injective (α := α) (β := β) (P := P) hα hβ hCompat
  let f : FreeMonoid A →ₙ* byleenSubsemigroupA α β P :=
    { toFun := fun u ↦ ⟨byleenWordA u, mem_byleenSubsemigroupA_iff.mpr ⟨u, rfl⟩⟩
      map_mul' := fun u v ↦ Subtype.ext (map_mul byleenWordA u v) }
  let e : FreeMonoid A ≃* byleenSubsemigroupA α β P :=
    MulEquiv.ofBijective f
      ⟨fun u v h ↦ hinj (congrArg Subtype.val h),
       fun ⟨t, ht⟩ ↦ let ⟨u, hu⟩ := mem_byleenSubsemigroupA_iff.mp ht; ⟨u, Subtype.ext hu⟩⟩
  intro hDSC
  exact not_isDSC_freeMonoid (A := A) ((isDSC_iff_of_mulEquiv e).mpr hDSC)

end ByleenStructureProperties

/-! ### 4. Explicit Compatible 2-Transitive Construction and Corollary 4.4 -/

section ExplicitConstructionAndCorollary44

/-- Right regular action of $S$ on $\mathbb{N} \times S$: $(n, g) \triangleright s = (n, g s)$. -/
def regRightAction (S : Type*) [Monoid S] : (ℕ × S) → S → (ℕ × S) :=
  fun a s ↦ (a.1, a.2 * s)

/-- Left regular action of $S$ on $\mathbb{N} \times S$: $s \triangleleft (m, h) = (m, s h)$. -/
def regLeftAction (S : Type*) [Monoid S] : S → (ℕ × S) → (ℕ × S) :=
  fun s b ↦ (b.1, s * b.2)

theorem isFaithfulRightAction_regRightAction (S : Type*) [Monoid S] :
    IsFaithfulRightAction (regRightAction S) := by
  refine isFaithfulRightAction_iff.mpr
    ⟨isRightMonoidAction_iff.mpr
      ⟨fun a s t ↦ Prod.ext rfl (mul_assoc a.2 s t),
       fun a ↦ Prod.ext rfl (mul_one a.2)⟩, fun s t hst ↦ ?_⟩
  refine ⟨(0, 1), fun h ↦ hst ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [regRightAction] using h2

theorem isFaithfulLeftAction_regLeftAction (S : Type*) [Monoid S] :
    IsFaithfulLeftAction (regLeftAction S) := by
  refine isFaithfulLeftAction_iff.mpr
    ⟨isLeftMonoidAction_iff.mpr
      ⟨fun s t b ↦ Prod.ext rfl (mul_assoc s t b.2).symm,
       fun b ↦ Prod.ext rfl (one_mul b.2)⟩, fun s t hst ↦ ?_⟩
  refine ⟨(0, 1), fun h ↦ hst ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [regLeftAction] using h2

/-- Explicit compatible 2-transitive matrix $P : (\mathbb{N} \times S) \times (\mathbb{N} \times S)
\to W$ constructed from surjections $\mathbb{N} \twoheadrightarrow S$ and
$\mathbb{N} \twoheadrightarrow W$ using Cantor pairing. -/
noncomputable def countableCompatibleTwoTransitiveP (S : Type*) [Monoid S] [Countable S] :
    (ℕ × S) → (ℕ × S) → ByleenAlphabet (ℕ × S) (ℕ × S) S :=
  let decS : ℕ → S := (@exists_surjective_nat S ⟨1⟩ _).choose
  let decW : ℕ → ByleenAlphabet (ℕ × S) (ℕ × S) S :=
    (@exists_surjective_nat (ByleenAlphabet (ℕ × S) (ℕ × S) S) ⟨inrS 1⟩ _).choose
  let Q : ℕ → ℕ → S → ByleenAlphabet (ℕ × S) (ℕ × S) S := fun n m x ↦
    if n < m then
      let code := (Nat.unpair m).1
      let lhs := (Nat.unpair code).1
      let rhs := (Nat.unpair code).2
      let n₁ := (Nat.unpair lhs).1
      let g₁ := decS (Nat.unpair lhs).2
      let k₁ := (Nat.unpair rhs).1
      let k₂ := (Nat.unpair rhs).2
      @ite _ (n = n₁ ∧ x = g₁) (Classical.propDecidable _) (decW k₁) (decW k₂)
    else if m < n then
      let code := (Nat.unpair n).1
      let lhs := (Nat.unpair code).1
      let rhs := (Nat.unpair code).2
      let m₁ := (Nat.unpair lhs).1
      let h₁ := decS (Nat.unpair lhs).2
      let k₁ := (Nat.unpair rhs).1
      let k₂ := (Nat.unpair rhs).2
      @ite _ (m = m₁ ∧ x = h₁) (Classical.propDecidable _) (decW k₁) (decW k₂)
    else
      inrS 1
  fun a b ↦ Q a.1 b.1 (a.2 * b.2)

theorem isCompatibleByleenMatrix_countableCompatibleTwoTransitiveP (S : Type*) [Monoid S]
    [Countable S] :
    IsCompatibleByleenMatrix (regRightAction S) (regLeftAction S)
      (countableCompatibleTwoTransitiveP S) := by
  rw [isCompatibleByleenMatrix_iff]
  intro a s b
  dsimp only [countableCompatibleTwoTransitiveP, regRightAction, regLeftAction]
  rw [mul_assoc]

theorem isTwoTransitiveMatrix_countableCompatibleTwoTransitiveP (S : Type*) [Monoid S]
    [Countable S] :
    IsTwoTransitiveMatrix (countableCompatibleTwoTransitiveP S) := by
  have hdecS : Function.Surjective (@exists_surjective_nat S ⟨1⟩ _).choose :=
    (@exists_surjective_nat S ⟨1⟩ _).choose_spec
  have hdecW : Function.Surjective
      (@exists_surjective_nat (ByleenAlphabet (ℕ × S) (ℕ × S) S) ⟨inrS 1⟩ _).choose :=
    (@exists_surjective_nat (ByleenAlphabet (ℕ × S) (ℕ × S) S) ⟨inrS 1⟩ _).choose_spec
  refine isTwoTransitiveMatrix_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨n₁, g₁⟩ ⟨n₂, g₂⟩ hne c₁ c₂
    obtain ⟨j₁, hj₁⟩ := hdecS g₁
    obtain ⟨k₁, hk₁⟩ := hdecW c₁
    obtain ⟨k₂, hk₂⟩ := hdecW c₂
    let code := Nat.pair (Nat.pair n₁ j₁) (Nat.pair k₁ k₂)
    let m := Nat.pair code (max n₁ n₂ + 1)
    have hm_ge : max n₁ n₂ + 1 ≤ m := Nat.right_le_pair code (max n₁ n₂ + 1)
    have hn₁_lt : n₁ < m := by omega
    have hn₂_lt : n₂ < m := by omega
    refine ⟨(m, 1), ?_, ?_⟩
    · simp only [countableCompatibleTwoTransitiveP, mul_one, hn₁_lt, ↓reduceIte,
        m, code, Nat.unpair_pair, hj₁, and_self, hk₁]
    · have hne' : ¬ (n₂ = n₁ ∧ g₂ = g₁) := fun ⟨hn, hg⟩ ↦ hne (Prod.ext hn.symm hg.symm)
      simp only [countableCompatibleTwoTransitiveP, mul_one, hn₂_lt, ↓reduceIte,
        m, code, Nat.unpair_pair, hj₁, hne', hk₂]
  · rintro ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ hne c₁ c₂
    obtain ⟨j₁, hj₁⟩ := hdecS h₁
    obtain ⟨k₁, hk₁⟩ := hdecW c₁
    obtain ⟨k₂, hk₂⟩ := hdecW c₂
    let code := Nat.pair (Nat.pair m₁ j₁) (Nat.pair k₁ k₂)
    let n := Nat.pair code (max m₁ m₂ + 1)
    have hn_ge : max m₁ m₂ + 1 ≤ n := Nat.right_le_pair code (max m₁ m₂ + 1)
    have hm₁_lt : m₁ < n := by omega
    have hm₂_lt : m₂ < n := by omega
    have hn_not_lt₁ : ¬ n < m₁ := by omega
    have hn_not_lt₂ : ¬ n < m₂ := by omega
    refine ⟨(n, 1), ?_, ?_⟩
    · simp only [countableCompatibleTwoTransitiveP, one_mul, hn_not_lt₁, hm₁_lt, ↓reduceIte,
        n, code, Nat.unpair_pair, hj₁, and_self, hk₁]
    · have hne' : ¬ (m₂ = m₁ ∧ h₂ = h₁) := fun ⟨hm, hh⟩ ↦ hne (Prod.ext hm.symm hh.symm)
      simp only [countableCompatibleTwoTransitiveP, one_mul, hn_not_lt₂, hm₂_lt, ↓reduceIte,
        n, code, Nat.unpair_pair, hj₁, hne', hk₂]

/-- Non-vacuity witness for the repaired Theorem 4.3 on the nontrivial group `ℤˣ`: every hypothesis
of `byleen_diagonalSubsemigroups_eq_pair` holds jointly on a non-degenerate carrier. -/
theorem theorem43_nonvacuity_unitsInt :
    let T := ByleenMonoid (regRightAction ℤˣ) (regLeftAction ℤˣ)
      (countableCompatibleTwoTransitiveP ℤˣ)
    ({ρ : Subsemigroup (T × T) | IsDiagonalSubsemigroup ρ} =
        {diagonalSubsemigroup T, ⊤} ∧ diagonalSubsemigroup T ≠ ⊤) ∧
      IsDSC T ∧ ¬ IsGroupSemigroup T ∧ Semigroup.IsRegular T ∧ IsBisimple T := by
  have : Nontrivial (ℕ × ℤˣ) := ⟨⟨(0, 1), (1, 1), by simp⟩⟩
  have hα := isFaithfulRightAction_regRightAction ℤˣ
  have hβ := isFaithfulLeftAction_regLeftAction ℤˣ
  have hP := isTwoTransitiveMatrix_countableCompatibleTwoTransitiveP ℤˣ
  have hCompat := isCompatibleByleenMatrix_countableCompatibleTwoTransitiveP ℤˣ
  have hReg : Semigroup.IsRegular ℤˣ := Semigroup.isRegular_iff.mpr fun g ↦
    isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr
      ⟨g⁻¹, isSemigroupInverse_iff.mpr ⟨by simp, by simp⟩⟩
  exact ⟨byleen_diagonalSubsemigroups_eq_pair hα hβ hP hCompat,
    isDSC_byleenMonoid hα hP,
    not_isGroupSemigroup_byleenMonoid hα.isRightMonoidAction hβ.isLeftMonoidAction hCompat,
    isRegular_byleenMonoid hP hReg,
    isBisimple_byleenMonoid hP (Group.isBisimple (G := ℤˣ))⟩

/-- **Corollary 4.4(i) (`\label{it:D1}`, line 691)**: There exist non-group DSC semigroups. -/
theorem exists_nonGroup_isDSC :
    ∃ (T : Type) (_ : Semigroup T), IsDSC T ∧ ¬ IsGroupSemigroup T := by
  have h := theorem43_nonvacuity_unitsInt
  exact ⟨ByleenMonoid (regRightAction ℤˣ) (regLeftAction ℤˣ)
    (countableCompatibleTwoTransitiveP ℤˣ), inferInstance, h.2.1, h.2.2.1⟩

/-- **Corollary 4.4(ii) (`\label{it:D2}`, line 692)**: There exist non-group DSC semigroups that
are regular and bisimple. -/
theorem exists_nonGroup_isDSC_isRegular_isBisimple :
    ∃ (T : Type) (_ : Semigroup T),
      IsDSC T ∧ ¬ IsGroupSemigroup T ∧ Semigroup.IsRegular T ∧ IsBisimple T := by
  have h := theorem43_nonvacuity_unitsInt
  exact ⟨ByleenMonoid (regRightAction ℤˣ) (regLeftAction ℤˣ)
    (countableCompatibleTwoTransitiveP ℤˣ), inferInstance,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Corollary 4.4(iii) (`\label{it:D3}`, line 693)**: Subsemigroups of DSC semigroups are not
necessarily DSC. -/
theorem exists_isDSC_subsemigroup_not_isDSC :
    ∃ (T : Type) (_ : Semigroup T) (U : Subsemigroup T), IsDSC T ∧ ¬ IsDSC U := by
  have : Nontrivial (ℕ × ℤˣ) := ⟨⟨(0, 1), (1, 1), by simp⟩⟩
  have hα := isFaithfulRightAction_regRightAction ℤˣ
  have hβ := isFaithfulLeftAction_regLeftAction ℤˣ
  have hP := isTwoTransitiveMatrix_countableCompatibleTwoTransitiveP ℤˣ
  have hCompat := isCompatibleByleenMatrix_countableCompatibleTwoTransitiveP ℤˣ
  exact ⟨ByleenMonoid (regRightAction ℤˣ) (regLeftAction ℤˣ)
    (countableCompatibleTwoTransitiveP ℤˣ), inferInstance,
    byleenSubsemigroupA (regRightAction ℤˣ) (regLeftAction ℤˣ)
      (countableCompatibleTwoTransitiveP ℤˣ),
    isDSC_byleenMonoid hα hP,
    not_isDSC_byleenSubsemigroupA hα.isRightMonoidAction hβ.isLeftMonoidAction hCompat⟩

end ExplicitConstructionAndCorollary44

end Papers.arxiv_2504_02428
