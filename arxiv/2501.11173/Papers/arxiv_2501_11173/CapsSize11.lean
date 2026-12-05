module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karianne Calta, Timothy E. Goldberg, Lauren
   L. Rose, "How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in
   AG(7,2)", arXiv:2501.11173, https://arxiv.org/abs/2501.11173v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11173.QuadsAndSmallCaps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Caps of Size $11$ in $\mathrm{AG}(n, 2)$

This module formalizes the basis-type analysis, forbidden-triple theorem, template classification,
basis-exchange reductions, and affine-equivalence uniqueness of $7$-dimensional $11$-caps in
$\mathrm{AG}(n, 2)$ (and of $11$-caps in $\mathrm{AG}(7, 2)$), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11173.hasBasisType_555_or_755_of_dim7_11cap`: every set basis of a
  $7$-dimensional $11$-cap has cardinality $8$, $3$ dependent points, and basis type
  `[5, 5, 5]` or `[7, 5, 5]`.
* `Papers.arxiv_2501_11173.card_inter_eq_three_of_seven_five_five_in_dim7_cap`,
  `Papers.arxiv_2501_11173.hasBasisExtendedType_755_443_of_hasBasisType_755`: in any
  $7$-dimensional cap, a dependent element of support size $7$ and two distinct dependent elements
  of support size $5$ have pairwise support intersections $4, 4, 3$; hence every `[7, 5, 5]` basis
  of a $7$-dimensional $11$-cap has extended type `7-5-5-(4,4,3)` and fits `template11_755_443`.
* `Papers.arxiv_2501_11173.exists_basis_555_233_of_fitsTemplate_755_443`,
  `Papers.arxiv_2501_11173.exists_basis_555_233_of_hasBasisExtendedType_755_443`,
  `Papers.arxiv_2501_11173.exists_hasBasisType_555_of_dim7_11cap`: affine basis exchange converts
  any `7-5-5-(4,4,3)` basis into a `5-5-5-(2,3,3)` (and reordered `5-5-5-(3,3,2)`) basis, so every
  $7$-dimensional $11$-cap possesses a `[5, 5, 5]` basis.
* `Papers.arxiv_2501_11173.card_inter_three_basisSupport_add_seven`,
  `Papers.arxiv_2501_11173.card_inter_three_basisSupport_int`,
  `Papers.arxiv_2501_11173.card_inter_three_basisSupport_eq_sub`,
  `Papers.arxiv_2501_11173.card_inter_three_of_dim7_11cap_ordered_555`: triple-intersection
  identities $|B_{123}| = |B_{12}| + |B_{13}| + |B_{23}| - 7$ for three support-$5$ dependent
  points in a $7$-dimensional cap and for `[5, 5, 5]` bases of $11$-caps.
* `Papers.arxiv_2501_11173.not_two_inter_eq_two_of_five_five_five_in_dim7_cap`,
  `Papers.arxiv_2501_11173.inter_eq_three_of_inter_eq_two_of_five_five_five_in_dim7_cap`,
  `Papers.arxiv_2501_11173.forbiddenTriples_of_dim7_11cap`,
  `Papers.arxiv_2501_11173.card_inter_three_eq_one_of_exists_inter_eq_two`,
  `Papers.arxiv_2501_11173.card_inter_three_eq_two_of_all_inter_eq_three`,
  `Papers.arxiv_2501_11173.card_inter_three_of_dim7_cap_ordered_555`: the Forbidden Triples
  theorem and triple-intersection values ($1$ or $2$) for three support-$5$ dependent elements.
* `Papers.arxiv_2501_11173.isCap_iff_of_dim7_card_eleven`,
  `Papers.arxiv_2501_11173.counterexample11_555_333`,
  `Papers.arxiv_2501_11173.counterexample11_555_333_props`: characterization of $7$-dimensional
  $11$-caps via extended types `5-5-5-(3,3,3)` (with $|B_1 \cup B_2 \cup B_3| = 8$) and
  `5-5-5-(3,3,2)`, plus the concrete $\mathrm{AG}(7, 2)$ counterexample when the support-union
  hypothesis is omitted.
* `Papers.arxiv_2501_11173.exists_hasBasisExtendedType_555_332_of_dim7_11cap`,
  `Papers.arxiv_2501_11173.isCap_iff_exists_basis_555_332`,
  `Papers.arxiv_2501_11173.affinelyEquivalent_of_dim7_11cap`,
  `Papers.arxiv_2501_11173.natCard_quotient_dim7_11caps`,
  `Papers.arxiv_2501_11173.natCard_quotient_11caps_ag2_7`,
  `Papers.arxiv_2501_11173.rep11_555_332`: reduction of `5-5-5-(3,3,3)` to `5-5-5-(3,3,2)` and
  uniqueness up to affine equivalence of $7$-dimensional $11$-caps.

## Source correspondence

* `arXiv:2501.11173v1` (`main.tex`), Section 2, Example 2.16
  (lines 432–451): affine basis exchange from extended type $7\text{-}5\text{-}5\text{-}(4, 4, 3)$
  to $5\text{-}5\text{-}5\text{-}(2, 3, 3)$.
* `arXiv:2501.11173v1`, Section 6: Table 2, basis-type dichotomy
  (line 819), Theorem 6.1, Theorem 6.2, Lemma 6.3
  (`\label{tripintersect}`, eq. `\label{eq5}`), Theorem 6.4,
  Theorem 6.5, Corollary 6.6, Proposition 6.8, and Corollary 6.9.

## Formalization Notes

* In `arXiv:2501.11173v1`, the converse ("if") direction of Theorem 6.5
  claims that any $11$-element subset $C \subseteq \mathbb{Z}_2^n$ of affine dimension $7$
  possessing a basis $B$ of extended type $5\text{-}5\text{-}5\text{-}(3, 3, 3)$ is a cap, using
  Lemma 6.3 to write $|B_{123}| = (3 + 3 + 3) - 7 = 2$. However,
  Lemma 6.3 relies on Lemma 4.3 (`\label{sumiseight}`, $|B_1 \cup B_2 \cup B_3| = 8$), which itself
  assumes that $C$ is already a cap. Without $|B_1 \cup B_2 \cup B_3| = 8$, three distinct
  $5$-element subsets $B_1, B_2, B_3$ of an $8$-element basis $B$ can satisfy $|B_{ij}| = 3$ for
  all pairs while having $|B_1 \cup B_2 \cup B_3| = 7$, $|B_{123}| = 1$, and
  $|B_1 \mathbin{\triangle} B_2 \mathbin{\triangle} B_3| = 1$, creating a quad in $C$. We exhibit
  this explicitly in `AG2 7` via `counterexample11_555_333` (`counterexample11_555_333_props`),
  prove the unconditional sufficiency of $5\text{-}5\text{-}5\text{-}(3, 3, 2)$
  (`fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_332`), and prove the repaired equivalence
  with `((C \ B).biUnion (basisSupport B)).card = 8` on the $5\text{-}5\text{-}5\text{-}(3, 3, 3)$
  branch (`isCap_iff_of_dim7_card_eleven`), as well as the unconditional characterization
  `IsCap C ↔ ∃ B, HasBasisExtendedType B C [5, 5, 5] [3, 3, 2]` (`isCap_iff_exists_basis_555_332`).
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2501_11173

/-! ### Internal helpers for set bases, template permutations, and basis exchange -/

private theorem isSetBasis_iff {n : ℕ} {B S : Finset (AG2 n)} :
    IsSetBasis B S ↔ B ⊆ S ∧ B.Nonempty ∧
      AffineIndependent (ZMod 2) ((↑) : B → AG2 n) ∧
      affineSpan (ZMod 2) (B : Set (AG2 n)) = affineSpan (ZMod 2) (S : Set (AG2 n)) := by
  rw [isSetBasis_def]

private theorem coe_ne_of_ne {α : Type*} {s : Finset α} {r : ℕ} (x : Fin r ≃ ↑s)
    {i j : Fin r} (hij : i ≠ j) : (x i : α) ≠ (x j : α) :=
  fun h ↦ hij (x.injective (Subtype.ext h))

private theorem basisSupport_subset_of_mem_sdiff {n : ℕ} {B S : Finset (AG2 n)}
    (hB : IsSetBasis B S) {x : AG2 n} (hx : x ∈ S \ B) : basisSupport B x ⊆ B := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_iff.mp hB
  refine basisSupport_subset hind ?_
  rw [hspan]
  exact mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx).1

private theorem biUnion_sdiff_eq_union_three {n : ℕ} {B S : Finset (AG2 n)}
    (x : Fin 3 ≃ ↑(S \ B)) :
    (S \ B).biUnion (basisSupport B) =
      basisSupport B (x 0 : AG2 n) ∪ basisSupport B (x 1 : AG2 n) ∪
        basisSupport B (x 2 : AG2 n) := by
  ext b; simp only [Finset.mem_biUnion, Finset.mem_union]; constructor
  · rintro ⟨y, hy, hb⟩
    obtain ⟨j, hj⟩ := x.surjective ⟨y, hy⟩
    have hjv : (x j : AG2 n) = y := congr_arg Subtype.val hj
    rw [← hjv] at hb
    match j with
    | 0 => exact Or.inl (Or.inl hb)
    | 1 => exact Or.inl (Or.inr hb)
    | 2 => exact Or.inr hb
  · have hm (j : Fin 3) (hb : b ∈ basisSupport B (x j : AG2 n)) :
        ∃ a ∈ S \ B, b ∈ basisSupport B a := ⟨(x j : AG2 n), (x j).2, hb⟩
    rintro ((hb | hb) | hb); exacts [hm 0 hb, hm 1 hb, hm 2 hb]

private theorem card_familySymmDiff_three_basisSupport_ne_one {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hB : IsSetBasis B C) {x₁ x₂ x₃ : AG2 n}
    (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    (familySymmDiff Finset.univ
      ![basisSupport B x₁, basisSupport B x₂, basisSupport B x₃]).card ≠ 1 := by
  intro hc1; rw [familySymmDiff_univ_fin_three] at hc1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hc1
  let D₀ : Finset (AG2 n) := {x₁, x₂, x₃}
  have hD₀sub : D₀ ⊆ C \ B := fun z hz ↦ by
    simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hnot1 : x₁ ∉ ({x₂, x₃} : Finset (AG2 n)) := by simp [h12, h13]
  have hdep : depSymmDiff B D₀ = (basisSupport B x₁ ∆ basisSupport B x₂) ∆ basisSupport B x₃ := by
    rw [depSymmDiff_insert B hnot1, depSymmDiff_insert B (Finset.notMem_singleton.mpr h23),
      depSymmDiff_singleton, symmDiff_assoc]
  let R : Finset (AG2 n) := depSymmDiff B D₀ ∪ D₀
  have hR : IsAffineDepRel R C := (isAffineDepRel_iff_exists_depSymmDiff hB).mpr
    ⟨D₀, hD₀sub, ⟨x₁, Finset.mem_insert_self _ _⟩, rfl⟩
  have hRcard : R.card = 4 := by
    rw [Finset.card_union_of_disjoint (disjoint_depSymmDiff_of_subset_sdiff hB hD₀sub), hdep, hc1,
      Finset.card_insert_of_notMem hnot1, Finset.card_pair h23]
  exact isCap_iff_forall_isAffineDepRel_card_ne_four.mp hC R hR hRcard

private theorem fitsTemplate_comp_perm {n b r : ℕ} {B S : Finset (AG2 n)}
    {T : Fin r → Finset (Fin b)} (hfit : FitsTemplate B S T) (σ : Equiv.Perm (Fin r)) :
    FitsTemplate B S (T ∘ σ) := by
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  exact fitsTemplate_iff.mpr ⟨hB, a, σ.trans x, fun j ↦ hsup (σ j)⟩

private theorem fitsTemplate_affineBasisExchange_fin3 {n : ℕ} {B S : Finset (AG2 n)}
    {T : Fin 3 → Finset (Fin 8)} (hfit : FitsTemplate B S T)
    {i₀ : Fin 8} (hi0 : i₀ ∈ T 0) (hi1 : i₀ ∈ T 1) (hi2 : i₀ ∉ T 2) :
    ∃ a₀ ∈ B, ∃ y₀ ∈ S \ B,
      FitsTemplate ((B \ {a₀}) ∪ {y₀}) S ![insert i₀ (T 0 ∆ T 1), T 1, T 2] := by
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  let emb : Fin 8 ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  have hsup_emb : ∀ j : Fin 3, basisSupport B (x j : AG2 n) = (T j).map emb := hsup
  have ha0 : (a i₀ : AG2 n) ∈ basisSupport B (x 0 : AG2 n) :=
    hsup_emb 0 ▸ Finset.mem_map_of_mem emb hi0
  have ha1 : (a i₀ : AG2 n) ∈ basisSupport B (x 1 : AG2 n) :=
    hsup_emb 1 ▸ Finset.mem_map_of_mem emb hi1
  have ha_other : ∀ y ∈ (S \ B) \ {(x 0 : AG2 n), (x 1 : AG2 n)},
      (a i₀ : AG2 n) ∉ basisSupport B y := by
    intro y hy; obtain ⟨hyD, hyne⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨j, hj⟩ := x.surjective ⟨y, hyD⟩
    have hjv : (x j : AG2 n) = y := congr_arg Subtype.val hj
    rw [← hjv] at hyne ⊢
    match j with
    | 0 => exact absurd (by simp) hyne
    | 1 => exact absurd (by simp) hyne
    | 2 => rw [hsup_emb 2]; exact fun hm ↦ hi2 ((Finset.mem_map' emb).mp hm)
  obtain ⟨hB', hsdiff', hx0B', hsup_x0, hsup_a, hsup_y⟩ :=
    affineBasisExchange hB (x 0).2 (x 1).2 (coe_ne_of_ne x (by decide)) ha0 ha1 ha_other
  set B' : Finset (AG2 n) := (B \ {(a i₀ : AG2 n)}) ∪ {(x 1 : AG2 n)}
  have hx1_notB : (x 1 : AG2 n) ∉ B := (Finset.mem_sdiff.mp (x 1).2).2
  let fa' : Fin 8 → ↑B' := fun i ↦
    if h : i = i₀ then ⟨(x 1 : AG2 n), Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    else ⟨(a i : AG2 n), Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨(a i).2, Finset.notMem_singleton.mpr (coe_ne_of_ne a h)⟩)⟩
  have hfa'_inj : Function.Injective fa' := fun i₁ i₂ heq ↦ by
    have hv := congr_arg Subtype.val heq
    by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
    · exact h1.trans h2.symm
    · simp only [fa', h1, h2, ↓reduceDIte] at hv; exact absurd (hv ▸ (a i₂).2) hx1_notB
    · simp only [fa', h1, h2, ↓reduceDIte] at hv; exact absurd (hv.symm ▸ (a i₁).2) hx1_notB
    · simp only [fa', h1, h2, ↓reduceDIte] at hv; exact a.injective (Subtype.ext hv)
  have hBcard : B.card = 8 := by rw [← Fintype.card_coe, ← Fintype.card_congr a, Fintype.card_fin]
  have hB'card : B'.card = 8 := by
    rw [hB'.card_eq_affineDim_add_one, ← hB.card_eq_affineDim_add_one, hBcard]
  let a' : Fin 8 ≃ ↑B' := Equiv.ofBijective fa'
    ((Fintype.bijective_iff_injective_and_card fa').mpr
      ⟨hfa'_inj, by rw [Fintype.card_fin, Fintype.card_coe, hB'card]⟩)
  let emb' : Fin 8 ↪ AG2 n := ⟨fun i ↦ (a' i : AG2 n), fun _ _ h ↦ a'.injective (Subtype.ext h)⟩
  have hemb'_i0 : emb' i₀ = (x 1 : AG2 n) := by simp [emb', a', fa']
  have hemb'_ne : ∀ i : Fin 8, i ≠ i₀ → emb' i = emb i := fun i hi ↦ by
    simp [emb', a', fa', hi]; rfl
  have map_eq_of_notMem {U : Finset (Fin 8)} (hU : i₀ ∉ U) : U.map emb' = U.map emb := by
    ext z; simp only [Finset.mem_map]
    refine ⟨fun ⟨i, hi, hz⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, hz⟩ ↦ ⟨i, hi, ?_⟩⟩
    · rwa [hemb'_ne i (fun h ↦ hU (h ▸ hi))] at hz
    · rwa [hemb'_ne i (fun h ↦ hU (h ▸ hi))]
  have haB' : (a i₀ : AG2 n) ∈ S \ B' :=
    hsdiff' ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hx2_sdiff : (x 2 : AG2 n) ∈ (S \ B) \ {(x 0 : AG2 n), (x 1 : AG2 n)} :=
    Finset.mem_sdiff.mpr ⟨(x 2).2, by
      simp [coe_ne_of_ne x (by decide : (2 : Fin 3) ≠ 0),
        coe_ne_of_ne x (by decide : (2 : Fin 3) ≠ 1)]⟩
  have hx2B' : (x 2 : AG2 n) ∈ S \ B' := hsdiff' ▸ Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨(x 2).2, Finset.notMem_singleton.mpr (coe_ne_of_ne x (by decide))⟩)
  let fx' : Fin 3 → ↑(S \ B') :=
    ![⟨(x 0 : AG2 n), hx0B'⟩, ⟨(a i₀ : AG2 n), haB'⟩, ⟨(x 2 : AG2 n), hx2B'⟩]
  have hfx'_inj : Function.Injective fx' := by
    have hx0_ne_a : (x 0 : AG2 n) ≠ (a i₀ : AG2 n) :=
      fun h ↦ (Finset.mem_sdiff.mp (x 0).2).2 (h ▸ (a i₀).2)
    have hx2_ne_a : (x 2 : AG2 n) ≠ (a i₀ : AG2 n) :=
      fun h ↦ (Finset.mem_sdiff.mp (x 2).2).2 (h ▸ (a i₀).2)
    have hx0_ne_x2 : (x 0 : AG2 n) ≠ (x 2 : AG2 n) := coe_ne_of_ne x (by decide)
    intro j₁ j₂ heq; have hv := congr_arg Subtype.val heq
    match j₁, j₂ with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => exact absurd hv hx0_ne_a
    | 1, 0 => exact absurd hv.symm hx0_ne_a
    | 0, 2 => exact absurd hv hx0_ne_x2
    | 2, 0 => exact absurd hv.symm hx0_ne_x2
    | 1, 2 => exact absurd hv.symm hx2_ne_a
    | 2, 1 => exact absurd hv hx2_ne_a
  have hD'card : (S \ B').card = 3 := by
    have hDcard : (S \ B).card = 3 := by
      rw [← Fintype.card_coe, ← Fintype.card_congr x, Fintype.card_fin]
    have := Finset.card_sdiff_add_card_eq_card (isSetBasis_iff.mp hB).1
    have := Finset.card_sdiff_add_card_eq_card (isSetBasis_iff.mp hB').1; omega
  let x' : Fin 3 ≃ ↑(S \ B') := Equiv.ofBijective fx'
    ((Fintype.bijective_iff_injective_and_card fx').mpr
      ⟨hfx'_inj, by rw [Fintype.card_fin, Fintype.card_coe, hD'card]⟩)
  refine ⟨(a i₀ : AG2 n), (a i₀).2, (x 1 : AG2 n), (x 1).2,
    fitsTemplate_iff.mpr ⟨hB', a', x', fun j ↦ ?_⟩⟩
  match j with
  | 0 =>
    change basisSupport B' (x 0 : AG2 n) = (insert i₀ (T 0 ∆ T 1)).map emb'
    have hnot : i₀ ∉ T 0 ∆ T 1 := by simp [Finset.mem_symmDiff, hi0, hi1]
    have hmap_sd : (T 0 ∆ T 1).map emb = (T 0).map emb ∆ (T 1).map emb := by
      simp only [Finset.map_eq_image, Finset.image_symmDiff _ _ emb.injective]
    rw [hsup_x0, hsup_emb 0, hsup_emb 1, Finset.map_insert, hemb'_i0, map_eq_of_notMem hnot,
      hmap_sd, Finset.union_comm, Finset.singleton_union]
  | 1 =>
    change basisSupport B' (a i₀ : AG2 n) = (T 1).map emb'
    have hins : insert i₀ (T 1 \ {i₀}) = T 1 := by
      ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (· ▸ hi1) (·.1), fun hz ↦ if h : z = i₀ then .inl h else .inr ⟨hz, h⟩⟩
    have hmap_sd : (T 1 \ {i₀}).map emb = (T 1).map emb \ {(a i₀ : AG2 n)} := by
      ext z; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun ⟨i, ⟨hi, hne⟩, hz⟩ ↦ ⟨⟨i, hi, hz⟩, fun hza ↦ hne (emb.injective (hz.trans hza))⟩,
        fun ⟨⟨i, hi, hz⟩, hza⟩ ↦ ⟨i, ⟨hi, fun h ↦ hza (hz.symm.trans (congr_arg emb h))⟩, hz⟩⟩
    rw [hsup_a, hsup_emb 1, ← hmap_sd, ← map_eq_of_notMem (by simp : i₀ ∉ T 1 \ {i₀}),
      ← hemb'_i0, Finset.union_comm, Finset.singleton_union, ← Finset.map_insert, hins]
  | 2 =>
    change basisSupport B' (x 2 : AG2 n) = (T 2).map emb'
    rw [hsup_y (x 2 : AG2 n) hx2_sdiff, hsup_emb 2, map_eq_of_notMem hi2]

/-! ### Basis-type dichotomy and the $7\text{-}5\text{-}5$ extended type -/

/-- Every set basis `B` of a `7`-dimensional `11`-cap `C` has cardinality `8`, `3` dependent
elements, and basis type `[5, 5, 5]` or `[7, 5, 5]`. -/
theorem hasBasisType_555_or_755_of_dim7_11cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C) :
    B.card = 8 ∧ (C \ B).card = 3 ∧
      (HasBasisType B C [5, 5, 5] ∨ HasBasisType B C [7, 5, 5]) := by
  obtain ⟨hCap, hC11⟩ := isKCap_iff.mp hC
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hD3 : (C \ B).card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card (isSetBasis_iff.mp hB).1; omega
  have hdic := hasBasisType_all_five_or_seven_five_of_dim7_cap hCap hdim hB (by omega)
  rw [hD3] at hdic
  exact ⟨hB8, hD3, hdic⟩

/-- In any `7`-dimensional cap `C` with set basis `B`, if `x₁ ∈ C \ B` has support size `7` and
distinct `x₂, x₃ ∈ C \ B` each have support size `5`, then the pairwise support intersections have
cardinalities `4`, `4`, and `3`. -/
theorem card_inter_eq_three_of_seven_five_five_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h23 : x₂ ≠ x₃) (hs₁ : (basisSupport B x₁).card = 7)
    (hs₂ : (basisSupport B x₂).card = 5) (hs₃ : (basisSupport B x₃).card = 5) :
    (basisSupport B x₁ ∩ basisSupport B x₂).card = 4 ∧
      (basisSupport B x₁ ∩ basisSupport B x₃).card = 4 ∧
      (basisSupport B x₂ ∩ basisSupport B x₃).card = 3 := by
  have h12 : x₁ ≠ x₂ := fun h ↦ by subst h; omega
  have h13 : x₁ ≠ x₃ := fun h ↦ by subst h; omega
  have hi12 := card_inter_basisSupport_eq_four_of_seven_five hC hdim hB hx₁ hx₂ hs₁ hs₂
  have hi13 := card_inter_basisSupport_eq_four_of_seven_five hC hdim hB hx₁ hx₃ hs₁ hs₃
  refine ⟨hi12, hi13, ?_⟩
  rcases card_inter_basisSupport_eq_two_or_three hC hdim hB hx₂ hx₃ h23 hs₂ hs₃ with hi23 | hi23
  · let F : Fin 3 → Finset (AG2 n) := ![basisSupport B x₁, basisSupport B x₂, basisSupport B x₃]
    have hFB : ∀ j, F j ⊆ B := fun j ↦ by
      fin_cases j <;> exact basisSupport_subset_of_mem_sdiff hB ‹_›
    have hc1 := card_familySymmDiff_eq_one_of_755_442 hFB (hB.card_eq_dim_add_one hdim)
      hs₁ hs₂ hs₃ hi12 hi13 hi23
    exact absurd hc1 (card_familySymmDiff_three_basisSupport_ne_one hC hB hx₁ hx₂ hx₃ h12 h13 h23)
  · exact hi23

private theorem unpack_hasBasisExtendedType_three_dim7 {n s₀ s₁ s₂ p₀₁ p₀₂ p₁₂ : ℕ}
    {B S : Finset (AG2 n)} (hdim : HasAffineDim S 7)
    (hext : HasBasisExtendedType B S [s₀, s₁, s₂] [p₀₁, p₀₂, p₁₂]) :
    IsSetBasis B S ∧ B.card = 8 ∧ ∃ x : Fin 3 ≃ ↑(S \ B),
      (∀ j : Fin 3, basisSupport B (x j : AG2 n) ⊆ B) ∧
      (basisSupport B (x 0 : AG2 n)).card = s₀ ∧
      (basisSupport B (x 1 : AG2 n)).card = s₁ ∧
      (basisSupport B (x 2 : AG2 n)).card = s₂ ∧
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card = p₀₁ ∧
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card = p₀₂ ∧
      (basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card = p₁₂ := by
  obtain ⟨x, hot⟩ := hasBasisExtendedType_iff.mp hext
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  let x₃ : Fin 3 ≃ ↑(S \ B) := x
  have hs : [s₀, s₁, s₂] = [(basisSupport B (x₃ 0 : AG2 n)).card,
      (basisSupport B (x₃ 1 : AG2 n)).card, (basisSupport B (x₃ 2 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₃] using hsizes
  have hp : [p₀₁, p₀₂, p₁₂] =
      [(basisSupport B (x₃ 0 : AG2 n) ∩ basisSupport B (x₃ 1 : AG2 n)).card,
       (basisSupport B (x₃ 0 : AG2 n) ∩ basisSupport B (x₃ 2 : AG2 n)).card,
       (basisSupport B (x₃ 1 : AG2 n) ∩ basisSupport B (x₃ 2 : AG2 n)).card] := by
    simpa [orderedPairInterCards_three, x₃] using hpairs
  simp only [List.cons.injEq, and_true] at hs hp
  exact ⟨hB, hB.card_eq_dim_add_one hdim, x₃, fun j ↦ basisSupport_subset_of_mem_sdiff hB (x₃ j).2,
    hs.1.symm, hs.2.1.symm, hs.2.2.symm, hp.1.symm, hp.2.1.symm, hp.2.2.symm⟩

/-- Any `7`-dimensional subset `S` possessing a set basis `B` of extended type
`7-5-5-(4,4,3)` fits `template11_755_443`. -/
theorem fitsTemplate_755_443_of_hasBasisExtendedType {n : ℕ} {B S : Finset (AG2 n)}
    (hdim : HasAffineDim S 7) (hext : HasBasisExtendedType B S [7, 5, 5] [4, 4, 3]) :
    FitsTemplate B S template11_755_443 := by
  obtain ⟨hB, hB8, x, hFB, hs0, hs1, hs2, hp01, hp02, hp12⟩ :=
    unpack_hasBasisExtendedType_three_dim7 hdim hext
  obtain ⟨a, ha⟩ := match_template11_755_443 hFB hB8 hs0 hs1 hs2 hp01 hp02 hp12
  exact fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩

/-- Every basis `B` of type `[7, 5, 5]` for a `7`-dimensional `11`-cap `C` has extended type
`7-5-5-(4,4,3)` and fits `template11_755_443`. -/
theorem hasBasisExtendedType_755_443_of_hasBasisType_755 {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7) (htype : HasBasisType B C [7, 5, 5]) :
    HasBasisExtendedType B C [7, 5, 5] [4, 4, 3] ∧ FitsTemplate B C template11_755_443 := by
  obtain ⟨pairs, x, hot⟩ := hasBasisType_iff.mp htype
  obtain ⟨hB, hsizes, hpw, _⟩ := hasOrderedExtendedType_iff.mp hot
  let x₃ : Fin 3 ≃ ↑(C \ B) := x
  have hs : [7, 5, 5] = [(basisSupport B (x₃ 0 : AG2 n)).card,
      (basisSupport B (x₃ 1 : AG2 n)).card, (basisSupport B (x₃ 2 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₃] using hsizes
  simp only [List.cons.injEq, and_true] at hs
  obtain ⟨hi01, hi02, hi12⟩ := card_inter_eq_three_of_seven_five_five_in_dim7_cap
    (isKCap_iff.mp hC).1 hdim hB (x₃ 0).2 (x₃ 1).2 (x₃ 2).2 (coe_ne_of_ne x₃ (by decide))
    hs.1.symm hs.2.1.symm hs.2.2.symm
  have hext : HasBasisExtendedType B C [7, 5, 5] [4, 4, 3] :=
    hasBasisExtendedType_iff.mpr ⟨x₃, hasOrderedExtendedType_iff.mpr
      ⟨hB, hsizes, hpw, by rw [orderedPairInterCards_three, hi01, hi02, hi12]⟩⟩
  exact ⟨hext, fitsTemplate_755_443_of_hasBasisExtendedType hdim hext⟩

/-! ### Reordering `[5, 5, 5]` extended types and basis exchange from $7\text{-}5\text{-}5$ -/

private theorem perm_hasBasisExtendedType_555 {n : ℕ} {B S : Finset (AG2 n)} {p q : List ℕ}
    (hext : HasBasisExtendedType B S [5, 5, 5] p) (σ : Equiv.Perm (Fin 3))
    (hq : ∀ x : Fin 3 ≃ ↑(S \ B), p = orderedPairInterCards B (fun i ↦ (x i : AG2 n)) →
      q = orderedPairInterCards B (fun i ↦ (x (σ i) : AG2 n))) :
    HasBasisExtendedType B S [5, 5, 5] q := by
  obtain ⟨x, hot⟩ := hasBasisExtendedType_iff.mp hext
  obtain ⟨hB, hsizes, hpw, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  let x₃ : Fin 3 ≃ ↑(S \ B) := x
  have hs : [5, 5, 5] = [(basisSupport B (x₃ 0 : AG2 n)).card,
      (basisSupport B (x₃ 1 : AG2 n)).card, (basisSupport B (x₃ 2 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₃] using hsizes
  simp only [List.cons.injEq, and_true] at hs
  have h5 : ∀ j : Fin 3, (basisSupport B (x₃ j : AG2 n)).card = 5 := fun j ↦ by
    fin_cases j; exacts [hs.1.symm, hs.2.1.symm, hs.2.2.symm]
  exact hasBasisExtendedType_iff.mpr ⟨σ.trans x₃, hasOrderedExtendedType_iff.mpr
    ⟨hB, by simp [List.ofFn_succ, h5], hpw, hq x₃ hpairs⟩⟩

/-- Reordering the dependent elements converts a `5-5-5-(2,3,3)` basis into a `5-5-5-(3,3,2)`
basis. -/
theorem hasBasisExtendedType_555_332_of_233 {n : ℕ} {B S : Finset (AG2 n)}
    (hext : HasBasisExtendedType B S [5, 5, 5] [2, 3, 3]) :
    HasBasisExtendedType B S [5, 5, 5] [3, 3, 2] := by
  refine perm_hasBasisExtendedType_555 hext (Equiv.ofBijective ![2, 0, 1] (by decide))
    fun x hpairs ↦ ?_
  rw [orderedPairInterCards_three] at hpairs ⊢
  simp only [List.cons.injEq, and_true] at hpairs
  change [3, 3, 2] = [(basisSupport B (x 2 : AG2 n) ∩ basisSupport B (x 0 : AG2 n)).card,
    (basisSupport B (x 2 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card,
    (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card]
  rw [Finset.inter_comm (basisSupport B (x 2 : AG2 n)) (basisSupport B (x 0 : AG2 n)),
    Finset.inter_comm (basisSupport B (x 2 : AG2 n)) (basisSupport B (x 1 : AG2 n)),
    hpairs.2.1.symm, hpairs.2.2.symm, hpairs.1.symm]

/-- Reordering the dependent elements converts a `5-5-5-(3,2,3)` basis into a `5-5-5-(3,3,2)`
basis. -/
theorem hasBasisExtendedType_555_332_of_323 {n : ℕ} {B S : Finset (AG2 n)}
    (hext : HasBasisExtendedType B S [5, 5, 5] [3, 2, 3]) :
    HasBasisExtendedType B S [5, 5, 5] [3, 3, 2] := by
  refine perm_hasBasisExtendedType_555 hext (Equiv.ofBijective ![1, 0, 2] (by decide))
    fun x hpairs ↦ ?_
  rw [orderedPairInterCards_three] at hpairs ⊢
  simp only [List.cons.injEq, and_true] at hpairs
  change [3, 3, 2] = [(basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 0 : AG2 n)).card,
    (basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card,
    (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card]
  rw [Finset.inter_comm (basisSupport B (x 1 : AG2 n)) (basisSupport B (x 0 : AG2 n)),
    hpairs.1.symm, hpairs.2.2.symm, hpairs.2.1.symm]

/-- If `(B, S)` fits `template11_755_443`, exchanging one basis element `a ∈ B` with one dependent
element `y ∈ S \ B` yields a basis `B' = (B \ {a}) ∪ {y}` of `S` of extended type
`5-5-5-(2,3,3)` (and reordered extended type `5-5-5-(3,3,2)` and type `[5, 5, 5]`). -/
theorem exists_basis_555_233_of_fitsTemplate_755_443 {n : ℕ} {B S : Finset (AG2 n)}
    (hfit : FitsTemplate B S template11_755_443) :
    ∃ a ∈ B, ∃ y ∈ S \ B,
      HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5] [2, 3, 3] ∧
        HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5] [3, 3, 2] ∧
        HasBasisType ((B \ {a}) ∪ {y}) S [5, 5, 5] := by
  obtain ⟨a, haB, y, hyD, hfit'⟩ :=
    fitsTemplate_affineBasisExchange_fin3 hfit (i₀ := 3) (by decide) (by decide) (by decide)
  have hext233 : HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5] [2, 3, 3] :=
    hasBasisExtendedType_of_fitsTemplate3 hfit' 5 5 5 2 3 3 (by decide) (by decide) (by decide)
  have hext332 := hasBasisExtendedType_555_332_of_233 hext233
  exact ⟨a, haB, y, hyD, hext233, hext332, hasBasisType_iff.mpr ⟨[2, 3, 3], hext233⟩⟩

/-- For any `7`-dimensional subset `S` with basis `B` of extended type `7-5-5-(4,4,3)`, affine
basis exchange produces `B' = (B \ {a}) ∪ {y}` of extended type `5-5-5-(2,3,3)` (and reordered
extended type `5-5-5-(3,3,2)`). -/
theorem exists_basis_555_233_of_hasBasisExtendedType_755_443 {n : ℕ} {B S : Finset (AG2 n)}
    (hdim : HasAffineDim S 7) (hext : HasBasisExtendedType B S [7, 5, 5] [4, 4, 3]) :
    ∃ a ∈ B, ∃ y ∈ S \ B,
      HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5] [2, 3, 3] ∧
        HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5] [3, 3, 2] ∧
        HasBasisType ((B \ {a}) ∪ {y}) S [5, 5, 5] :=
  exists_basis_555_233_of_fitsTemplate_755_443
    (fitsTemplate_755_443_of_hasBasisExtendedType hdim hext)

/-- Every `7`-dimensional `11`-cap `C` in `AG2 n` has a set basis of type `[5, 5, 5]`. -/
theorem exists_hasBasisType_555_of_dim7_11cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7) :
    ∃ B, HasBasisType B C [5, 5, 5] := by
  obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hdim).1
  rcases (hasBasisType_555_or_755_of_dim7_11cap hC hdim hB).2.2 with h555 | h755
  · exact ⟨B, h555⟩
  · obtain ⟨_, hfit⟩ := hasBasisExtendedType_755_443_of_hasBasisType_755 hC hdim h755
    obtain ⟨a, _, y, _, _, _, h555'⟩ := exists_basis_555_233_of_fitsTemplate_755_443 hfit
    exact ⟨(B \ {a}) ∪ {y}, h555'⟩

/-! ### Triple intersections, Forbidden Triples, and pairwise-intersection values -/

/-- Additive triple-intersection formula for any three pairwise distinct dependent points of
support size `5` in a `7`-dimensional cap `C`. -/
theorem card_inter_three_basisSupport_add_seven {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs₁ : (basisSupport B x₁).card = 5) (hs₂ : (basisSupport B x₂).card = 5)
    (hs₃ : (basisSupport B x₃).card = 5) :
    (basisSupport B x₁ ∩ basisSupport B x₂ ∩ basisSupport B x₃).card + 7 =
      (basisSupport B x₁ ∩ basisSupport B x₂).card +
        (basisSupport B x₁ ∩ basisSupport B x₃).card +
        (basisSupport B x₂ ∩ basisSupport B x₃).card :=
  card_inter_three_add_seven_of_card_five
    (card_union_three_basisSupport_eq_eight hC hdim hB hx₁ hx₂ hx₃ h12 h13 h23) hs₁ hs₂ hs₃

/-- Integer subtraction form of the triple-intersection formula for three pairwise distinct
dependent points of support size `5` in a `7`-dimensional cap `C`. -/
theorem card_inter_three_basisSupport_int {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs₁ : (basisSupport B x₁).card = 5) (hs₂ : (basisSupport B x₂).card = 5)
    (hs₃ : (basisSupport B x₃).card = 5) :
    ((basisSupport B x₁ ∩ basisSupport B x₂ ∩ basisSupport B x₃).card : ℤ) =
      ((basisSupport B x₁ ∩ basisSupport B x₂).card : ℤ) +
        (basisSupport B x₁ ∩ basisSupport B x₃).card +
        (basisSupport B x₂ ∩ basisSupport B x₃).card - 7 := by
  have := card_inter_three_basisSupport_add_seven hC hdim hB hx₁ hx₂ hx₃ h12 h13 h23 hs₁ hs₂ hs₃
  omega

/-- Natural-number subtraction form of the triple-intersection formula for three pairwise distinct
dependent points of support size `5` in a `7`-dimensional cap `C`. -/
theorem card_inter_three_basisSupport_eq_sub {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs₁ : (basisSupport B x₁).card = 5) (hs₂ : (basisSupport B x₂).card = 5)
    (hs₃ : (basisSupport B x₃).card = 5) :
    (basisSupport B x₁ ∩ basisSupport B x₂ ∩ basisSupport B x₃).card =
      (basisSupport B x₁ ∩ basisSupport B x₂).card +
        (basisSupport B x₁ ∩ basisSupport B x₃).card +
        (basisSupport B x₂ ∩ basisSupport B x₃).card - 7 := by
  have := card_inter_three_basisSupport_add_seven hC hdim hB hx₁ hx₂ hx₃ h12 h13 h23 hs₁ hs₂ hs₃
  omega

/-- Triple-intersection formula $|B_{123}| = |B_{12}| + |B_{13}| + |B_{23}| - 7$ for an ordered
`[5, 5, 5]` basis of a `7`-dimensional `11`-cap `C`. -/
theorem card_inter_three_of_dim7_11cap_ordered_555 {n : ℕ} {B C : Finset (AG2 n)}
    {x : Fin 3 ≃ ↑(C \ B)} {pairs : List ℕ}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7)
    (hot : HasOrderedExtendedType B C x [5, 5, 5] pairs) :
    (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n) ∩
        basisSupport B (x 2 : AG2 n)).card + 7 =
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card +
        (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card +
        (basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card ∧
    ((basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n) ∩
        basisSupport B (x 2 : AG2 n)).card : ℤ) =
      ((basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card : ℤ) +
        (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card +
        (basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card - 7 ∧
    (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n) ∩
        basisSupport B (x 2 : AG2 n)).card =
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card +
        (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card +
        (basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card - 7 := by
  obtain ⟨hB, hsizes, _, _⟩ := hasOrderedExtendedType_iff.mp hot
  simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.cons.injEq, and_true] at hsizes
  have h := card_inter_three_basisSupport_add_seven (isKCap_iff.mp hC).1 hdim hB
    (x 0).2 (x 1).2 (x 2).2 (coe_ne_of_ne x (by decide)) (coe_ne_of_ne x (by decide))
    (coe_ne_of_ne x (by decide)) hsizes.1.symm hsizes.2.1.symm hsizes.2.2.symm
  exact ⟨h, by omega, by omega⟩

/-- General Forbidden Triples obstruction: for three pairwise distinct dependent points
`x₁, x₂, x₃ ∈ C \ B` of support size `5` in a `7`-dimensional cap `C`, `x₁` cannot have support
intersection `2` with both `x₂` and `x₃`. -/
theorem not_two_inter_eq_two_of_five_five_five_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs₁ : (basisSupport B x₁).card = 5) (hs₂ : (basisSupport B x₂).card = 5)
    (hs₃ : (basisSupport B x₃).card = 5) :
    ¬((basisSupport B x₁ ∩ basisSupport B x₂).card = 2 ∧
      (basisSupport B x₁ ∩ basisSupport B x₃).card = 2) := by
  rintro ⟨hi12, hi13⟩
  rcases card_inter_basisSupport_eq_two_or_three hC hdim hB hx₂ hx₃ h23 hs₂ hs₃ with hi23 | hi23
  · have := card_inter_three_basisSupport_add_seven hC hdim hB hx₁ hx₂ hx₃
      h12 h13 h23 hs₁ hs₂ hs₃
    omega
  · have hU := card_union_three_basisSupport_eq_eight hC hdim hB hx₂ hx₃ hx₁
      h23 h12.symm h13.symm
    have hi21 : (basisSupport B x₂ ∩ basisSupport B x₁).card = 2 := by
      rwa [Finset.inter_comm]
    have hi31 : (basisSupport B x₃ ∩ basisSupport B x₁).card = 2 := by
      rwa [Finset.inter_comm]
    have hc1 := card_familySymmDiff_eq_one_of_555_322
      (F := ![basisSupport B x₂, basisSupport B x₃, basisSupport B x₁])
      hU hs₂ hs₃ hs₁ hi23 hi21 hi31
    exact card_familySymmDiff_three_basisSupport_ne_one hC hB hx₂ hx₃ hx₁
      h23 h12.symm h13.symm hc1

/-- For three pairwise distinct dependent points `x₁, x₂, x₃ ∈ C \ B` of support size `5` in a
`7`-dimensional cap `C`, if `(basisSupport B x₁ ∩ basisSupport B x₂).card = 2`, then the other two
pairwise support intersections both have cardinality `3`. -/
theorem inter_eq_three_of_inter_eq_two_of_five_five_five_in_dim7_cap {n : ℕ}
    {B C : Finset (AG2 n)} (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs₁ : (basisSupport B x₁).card = 5) (hs₂ : (basisSupport B x₂).card = 5)
    (hs₃ : (basisSupport B x₃).card = 5)
    (hi12 : (basisSupport B x₁ ∩ basisSupport B x₂).card = 2) :
    (basisSupport B x₁ ∩ basisSupport B x₃).card = 3 ∧
      (basisSupport B x₂ ∩ basisSupport B x₃).card = 3 := by
  refine ⟨?_, ?_⟩
  · rcases card_inter_basisSupport_eq_two_or_three hC hdim hB hx₁ hx₃ h13 hs₁ hs₃ with h2 | h3
    · exact absurd ⟨hi12, h2⟩ (not_two_inter_eq_two_of_five_five_five_in_dim7_cap
        hC hdim hB hx₁ hx₂ hx₃ h12 h13 h23 hs₁ hs₂ hs₃)
    · exact h3
  · rcases card_inter_basisSupport_eq_two_or_three hC hdim hB hx₂ hx₃ h23 hs₂ hs₃ with h2 | h3
    · have hi21 : (basisSupport B x₂ ∩ basisSupport B x₁).card = 2 := by
        rwa [Finset.inter_comm]
      exact absurd ⟨hi21, h2⟩ (not_two_inter_eq_two_of_five_five_five_in_dim7_cap
        hC hdim hB hx₂ hx₁ hx₃ h12.symm h23 h13 hs₂ hs₁ hs₃)
    · exact h3

/-- Forbidden Triples for an ordered `[5, 5, 5]` basis of a `7`-dimensional `11`-cap `C`: at most
one pairwise support intersection equals `2`, so `pairs` is one of `[3, 3, 3]`, `[3, 3, 2]`,
`[3, 2, 3]`, or `[2, 3, 3]`. -/
theorem forbiddenTriples_of_dim7_11cap {n : ℕ} {B C : Finset (AG2 n)}
    {x : Fin 3 ≃ ↑(C \ B)} {pairs : List ℕ}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7)
    (hot : HasOrderedExtendedType B C x [5, 5, 5] pairs) :
    pairs.count 2 ≤ 1 ∧
      pairs ∈ ({[3, 3, 3], [3, 3, 2], [3, 2, 3], [2, 3, 3]} : Set (List ℕ)) := by
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  have hCap := (isKCap_iff.mp hC).1
  simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.cons.injEq, and_true] at hsizes
  have hs0 := hsizes.1.symm; have hs1 := hsizes.2.1.symm; have hs2 := hsizes.2.2.symm
  have h01_ne : (x 0 : AG2 n) ≠ (x 1 : AG2 n) := coe_ne_of_ne x (by decide)
  have h02_ne : (x 0 : AG2 n) ≠ (x 2 : AG2 n) := coe_ne_of_ne x (by decide)
  have h12_ne : (x 1 : AG2 n) ≠ (x 2 : AG2 n) := coe_ne_of_ne x (by decide)
  rw [orderedPairInterCards_three] at hpairs
  have hmem : pairs ∈ ({[3, 3, 3], [3, 3, 2], [3, 2, 3], [2, 3, 3]} : Set (List ℕ)) := by
    rcases card_inter_basisSupport_eq_two_or_three hCap hdim hB (x 0).2 (x 1).2 h01_ne hs0 hs1
      with p01 | p01
    · obtain ⟨p02, p12⟩ := inter_eq_three_of_inter_eq_two_of_five_five_five_in_dim7_cap
        hCap hdim hB (x 0).2 (x 1).2 (x 2).2 h01_ne h02_ne h12_ne hs0 hs1 hs2 p01
      rw [hpairs, p01, p02, p12]; simp
    · rcases card_inter_basisSupport_eq_two_or_three hCap hdim hB (x 0).2 (x 2).2 h02_ne hs0 hs2
        with p02 | p02
      · obtain ⟨_, p21⟩ := inter_eq_three_of_inter_eq_two_of_five_five_five_in_dim7_cap
          hCap hdim hB (x 0).2 (x 2).2 (x 1).2 h02_ne h01_ne h12_ne.symm hs0 hs2 hs1 p02
        rw [Finset.inter_comm] at p21
        rw [hpairs, p01, p02, p21]; simp
      · rcases card_inter_basisSupport_eq_two_or_three hCap hdim hB (x 1).2 (x 2).2 h12_ne hs1 hs2
          with p12 | p12
        · rw [hpairs, p01, p02, p12]; simp
        · rw [hpairs, p01, p02, p12]; simp
  refine ⟨?_, hmem⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> decide

/-- Existential-ordering form of Forbidden Triples for any `[5, 5, 5]` extended type of a
`7`-dimensional `11`-cap `C`. -/
theorem forbiddenTriples_of_hasBasisExtendedType_555 {n : ℕ} {B C : Finset (AG2 n)}
    {pairs : List ℕ} (hC : IsKCap C 11) (hdim : HasAffineDim C 7)
    (hext : HasBasisExtendedType B C [5, 5, 5] pairs) :
    pairs.count 2 ≤ 1 ∧
      pairs ∈ ({[3, 3, 3], [3, 3, 2], [3, 2, 3], [2, 3, 3]} : Set (List ℕ)) := by
  obtain ⟨_, hot⟩ := hasBasisExtendedType_iff.mp hext
  exact forbiddenTriples_of_dim7_11cap hC hdim hot

/-- For three pairwise distinct dependent points `x₁, x₂, x₃ ∈ C \ B` of support size `5` in a
`7`-dimensional cap `C`, if some pair has support intersection `2`, then the triple intersection
has cardinality `1`. -/
theorem card_inter_three_eq_one_of_exists_inter_eq_two {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs₁ : (basisSupport B x₁).card = 5) (hs₂ : (basisSupport B x₂).card = 5)
    (hs₃ : (basisSupport B x₃).card = 5)
    (h2 : (basisSupport B x₁ ∩ basisSupport B x₂).card = 2 ∨
      (basisSupport B x₁ ∩ basisSupport B x₃).card = 2 ∨
      (basisSupport B x₂ ∩ basisSupport B x₃).card = 2) :
    (basisSupport B x₁ ∩ basisSupport B x₂ ∩ basisSupport B x₃).card = 1 := by
  have hsum := card_inter_three_basisSupport_add_seven hC hdim hB hx₁ hx₂ hx₃
    h12 h13 h23 hs₁ hs₂ hs₃
  rcases h2 with hi12 | hi13 | hi23
  · obtain ⟨hi13, hi23⟩ := inter_eq_three_of_inter_eq_two_of_five_five_five_in_dim7_cap
      hC hdim hB hx₁ hx₂ hx₃ h12 h13 h23 hs₁ hs₂ hs₃ hi12
    omega
  · obtain ⟨hi12, hi32⟩ := inter_eq_three_of_inter_eq_two_of_five_five_five_in_dim7_cap
      hC hdim hB hx₁ hx₃ hx₂ h13 h12 h23.symm hs₁ hs₃ hs₂ hi13
    rw [Finset.inter_comm] at hi32; omega
  · obtain ⟨hi21, hi31⟩ := inter_eq_three_of_inter_eq_two_of_five_five_five_in_dim7_cap
      hC hdim hB hx₂ hx₃ hx₁ h23 h12.symm h13.symm hs₂ hs₃ hs₁ hi23
    rw [Finset.inter_comm] at hi21 hi31; omega

/-- For three pairwise distinct dependent points `x₁, x₂, x₃ ∈ C \ B` of support size `5` in a
`7`-dimensional cap `C`, if all three pairwise support intersections equal `3`, then the triple
intersection has cardinality `2`. -/
theorem card_inter_three_eq_two_of_all_inter_eq_three {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs₁ : (basisSupport B x₁).card = 5) (hs₂ : (basisSupport B x₂).card = 5)
    (hs₃ : (basisSupport B x₃).card = 5)
    (hi12 : (basisSupport B x₁ ∩ basisSupport B x₂).card = 3)
    (hi13 : (basisSupport B x₁ ∩ basisSupport B x₃).card = 3)
    (hi23 : (basisSupport B x₂ ∩ basisSupport B x₃).card = 3) :
    (basisSupport B x₁ ∩ basisSupport B x₂ ∩ basisSupport B x₃).card = 2 := by
  have := card_inter_three_basisSupport_add_seven hC hdim hB hx₁ hx₂ hx₃
    h12 h13 h23 hs₁ hs₂ hs₃
  omega

/-- Triple-intersection dichotomy for an ordered `[5, 5, 5]` basis of a `7`-dimensional cap `C`:
`(1)` if `2 ∈ pairs`, then `|B_{123}| = 1`; `(2)` if every entry of `pairs` is `3`, then
`|B_{123}| = 2`. -/
theorem card_inter_three_of_dim7_cap_ordered_555 {n : ℕ} {B C : Finset (AG2 n)}
    {x : Fin 3 ≃ ↑(C \ B)} {pairs : List ℕ}
    (hC : IsCap C) (hdim : HasAffineDim C 7)
    (hot : HasOrderedExtendedType B C x [5, 5, 5] pairs) :
    (2 ∈ pairs →
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n) ∩
        basisSupport B (x 2 : AG2 n)).card = 1) ∧
    ((∀ p ∈ pairs, p = 3) →
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n) ∩
        basisSupport B (x 2 : AG2 n)).card = 2) := by
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.cons.injEq, and_true] at hsizes
  rw [orderedPairInterCards_three] at hpairs
  refine ⟨fun h2 ↦ ?_, fun hall3 ↦ ?_⟩
  · rw [hpairs] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    exact card_inter_three_eq_one_of_exists_inter_eq_two hC hdim hB
      (x 0).2 (x 1).2 (x 2).2 (coe_ne_of_ne x (by decide)) (coe_ne_of_ne x (by decide))
      (coe_ne_of_ne x (by decide)) hsizes.1.symm hsizes.2.1.symm hsizes.2.2.symm
      (h2.elim (fun h ↦ .inl h.symm) (fun h ↦ h.elim (fun h ↦ .inr (.inl h.symm))
        (fun h ↦ .inr (.inr h.symm))))
  · rw [hpairs] at hall3
    exact card_inter_three_eq_two_of_all_inter_eq_three hC hdim hB
      (x 0).2 (x 1).2 (x 2).2 (coe_ne_of_ne x (by decide)) (coe_ne_of_ne x (by decide))
      (coe_ne_of_ne x (by decide)) hsizes.1.symm hsizes.2.1.symm hsizes.2.2.symm
      (hall3 _ (by simp)) (hall3 _ (by simp)) (hall3 _ (by simp))

/-! ### Extended-type characterization of $7$-dimensional $11$-caps and erratum counterexample -/

/-- Every `7`-dimensional `11`-cap `C` has either a `5-5-5-(3,3,3)` basis whose dependent supports
union to all `8` basis elements, or a `5-5-5-(3,3,2)` basis. -/
theorem exists_basis_555_333_or_332_of_dim7_11cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7) :
    (∃ B, HasBasisExtendedType B C [5, 5, 5] [3, 3, 3] ∧
        ((C \ B).biUnion (basisSupport B)).card = 8) ∨
      (∃ B, HasBasisExtendedType B C [5, 5, 5] [3, 3, 2]) := by
  obtain ⟨B, h555⟩ := exists_hasBasisType_555_of_dim7_11cap hC hdim
  obtain ⟨pairs, x, hot⟩ := hasBasisType_iff.mp h555
  have hmem := (forbiddenTriples_of_dim7_11cap hC hdim hot).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · refine Or.inl ⟨B, hasBasisExtendedType_iff.mpr ⟨x, hot⟩, ?_⟩
    rw [biUnion_sdiff_eq_union_three x]
    exact card_union_three_basisSupport_eq_eight (isKCap_iff.mp hC).1 hdim
      (hasOrderedExtendedType_iff.mp hot).1 (x 0).2 (x 1).2 (x 2).2
      (coe_ne_of_ne x (by decide)) (coe_ne_of_ne x (by decide)) (coe_ne_of_ne x (by decide))
  · exact Or.inr ⟨B, hasBasisExtendedType_iff.mpr ⟨x, hot⟩⟩
  · exact Or.inr ⟨B, hasBasisExtendedType_555_332_of_323 (hasBasisExtendedType_iff.mpr ⟨x, hot⟩)⟩
  · exact Or.inr ⟨B, hasBasisExtendedType_555_332_of_233 (hasBasisExtendedType_iff.mpr ⟨x, hot⟩)⟩

/-- Unconditional sufficiency of `5-5-5-(3,3,2)`: any `7`-dimensional subset `C` with a set basis
`B` of extended type `5-5-5-(3,3,2)` fits `template11_555_332` and is an `11`-cap. -/
theorem fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_332 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [5, 5, 5] [3, 3, 2]) :
    FitsTemplate B C template11_555_332 ∧ IsKCap C 11 := by
  obtain ⟨hB, hB8, x, hFB, hs0, hs1, hs2, hp01, hp02, hp12⟩ :=
    unpack_hasBasisExtendedType_three_dim7 hdim hext
  obtain ⟨a, ha⟩ := match_template11_555_332 hFB hB8 hs0 hs1 hs2 hp01 hp02 hp12
  have hfit : FitsTemplate B C template11_555_332 := fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩
  exact ⟨hfit, isKCap_iff.mpr ⟨isCap_of_fitsTemplate_isCapTemplate hfit
    isCapTemplate_template11_555_332, (fitsTemplate_props hfit).2.1⟩⟩

/-- Guarded sufficiency of `5-5-5-(3,3,3)`: any `7`-dimensional subset `C` with a set basis `B`
of extended type `5-5-5-(3,3,3)` satisfying `((C \ B).biUnion (basisSupport B)).card = 8` fits
`template11_555_333` and is an `11`-cap. -/
theorem fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_333 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [5, 5, 5] [3, 3, 3])
    (hU : ((C \ B).biUnion (basisSupport B)).card = 8) :
    FitsTemplate B C template11_555_333 ∧ IsKCap C 11 := by
  obtain ⟨hB, hB8, x, hFB, hs0, hs1, hs2, hp01, hp02, hp12⟩ :=
    unpack_hasBasisExtendedType_three_dim7 hdim hext
  have hFU : (basisSupport B (x 0 : AG2 n) ∪ basisSupport B (x 1 : AG2 n) ∪
      basisSupport B (x 2 : AG2 n)).card = 8 := by rwa [← biUnion_sdiff_eq_union_three x]
  obtain ⟨a, ha⟩ := match_template11_555_333 hFB hB8 hFU hs0 hs1 hs2 hp01 hp02 hp12
  have hfit : FitsTemplate B C template11_555_333 := fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩
  exact ⟨hfit, isKCap_iff.mpr ⟨isCap_of_fitsTemplate_isCapTemplate hfit
    isCapTemplate_template11_555_333, (fitsTemplate_props hfit).2.1⟩⟩

/-- Repaired characterization of `7`-dimensional `11`-caps: for any `7`-dimensional subset
`C ⊆ AG2 n` of cardinality `11`, `C` is a cap if and only if `C` has either a `5-5-5-(3,3,3)` basis
whose dependent supports cover all `8` basis elements or a `5-5-5-(3,3,2)` basis. -/
theorem isCap_iff_of_dim7_card_eleven {n : ℕ} {C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hcard : C.card = 11) :
    IsCap C ↔
      (∃ B, HasBasisExtendedType B C [5, 5, 5] [3, 3, 3] ∧
          ((C \ B).biUnion (basisSupport B)).card = 8) ∨
        (∃ B, HasBasisExtendedType B C [5, 5, 5] [3, 3, 2]) := by
  refine ⟨fun hCap ↦ exists_basis_555_333_or_332_of_dim7_11cap (isKCap_iff.mpr ⟨hCap, hcard⟩) hdim,
    ?_⟩
  rintro (⟨B, hext, hU⟩ | ⟨B, hext⟩)
  · exact (isKCap_iff.mp (fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_333 hdim hext hU).2).1
  · exact (isKCap_iff.mp (fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_332 hdim hext).2).1

/-- Concrete `11`-element subset of `AG2 7` realizing `badTemplate11_555_333`, which has affine
dimension `7` and a `5-5-5-(3,3,3)` basis (whose supports union to only `7` basis elements) yet
contains a quad. -/
@[expose] def counterexample11_555_333 : Finset (AG2 7) :=
  realizeTemplate 7 (by decide) (by decide) badTemplate11_555_333

/-- Unfolding equation for `counterexample11_555_333`. -/
theorem counterexample11_555_333_def :
    counterexample11_555_333 =
      realizeTemplate 7 (by decide) (by decide) badTemplate11_555_333 := rfl

/-- Verification that `counterexample11_555_333` has cardinality `11`, affine dimension `7`, and
extended type `5-5-5-(3,3,3)` with respect to `stdAffineBasis 7 8`, yet fails `IsCap`. -/
theorem counterexample11_555_333_props :
    counterexample11_555_333.card = 11 ∧
      HasAffineDim counterexample11_555_333 7 ∧
      HasBasisExtendedType (stdAffineBasis 7 8 (by decide) (by decide))
        counterexample11_555_333 [5, 5, 5] [3, 3, 3] ∧
      ¬IsCap counterexample11_555_333 := by
  obtain ⟨hinj, hc5, h01, h02, h12, hnotCapT⟩ := badTemplate11_555_333_props
  have hodd : ∀ j, Odd (badTemplate11_555_333 j).card := fun j ↦ by rw [hc5 j]; exact ⟨2, rfl⟩
  have h3 : ∀ j, 3 ≤ (badTemplate11_555_333 j).card := fun j ↦ by rw [hc5 j]; decide
  have h5 : ∀ j, 5 ≤ (badTemplate11_555_333 j).card := fun j ↦ by rw [hc5 j]
  have hfit : FitsTemplate (stdAffineBasis 7 8 (by decide) (by decide))
      counterexample11_555_333 badTemplate11_555_333 := by
    rw [counterexample11_555_333_def]
    exact fitsTemplate_realizeTemplate (by decide) (by decide) hinj hodd h3
  obtain ⟨_, hcard, hdim, _⟩ := fitsTemplate_props hfit
  have hext := hasBasisExtendedType_of_fitsTemplate3 hfit 5 5 5 3 3 3
    ⟨hc5 0, hc5 1, hc5 2⟩ (by decide) ⟨h01, h02, h12⟩
  have hnotCap := not_isCap_of_fitsTemplate_not_isCapTemplate hfit hinj
    (fun j ↦ ⟨hodd j, h5 j⟩) hnotCapT
  exact ⟨hcard, hdim, hext, hnotCap⟩

/-! ### Reduction to `5-5-5-(3,3,2)` and uniqueness of $7$-dimensional $11$-caps -/

/-- Any subset `S` fitting `template11_555_333` admits a two-element basis swap yielding a set
basis `B'` of extended type `5-5-5-(3,3,2)` fitting `template11_555_332`. -/
theorem exists_basis_555_332_of_fitsTemplate_555_333 {n : ℕ} {B S : Finset (AG2 n)}
    (hfit : FitsTemplate B S template11_555_333) :
    ∃ B', HasBasisExtendedType B' S [5, 5, 5] [3, 3, 2] ∧
      FitsTemplate B' S template11_555_332 := by
  have hdim : HasAffineDim S 7 := (fitsTemplate_props hfit).2.2.1
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![2, 0, 1] (by decide)
  obtain ⟨a₁, _, y₁, _, hfit₁⟩ := fitsTemplate_affineBasisExchange_fin3
    (fitsTemplate_comp_perm hfit σ₁) (i₀ := 0) (by decide) (by decide) (by decide)
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![1, 2, 0] (by decide)
  obtain ⟨a₂, _, y₂, _, hfit₂⟩ := fitsTemplate_affineBasisExchange_fin3
    (fitsTemplate_comp_perm hfit₁ σ₂) (i₀ := 2) (by decide) (by decide) (by decide)
  have hext : HasBasisExtendedType (((B \ {a₁}) ∪ {y₁}) \ {a₂} ∪ {y₂}) S [5, 5, 5] [3, 3, 2] :=
    hasBasisExtendedType_of_fitsTemplate3 hfit₂ 5 5 5 3 3 2 (by decide) (by decide) (by decide)
  exact ⟨_, hext, (fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_332 hdim hext).1⟩

/-- Every `7`-dimensional `11`-cap `C` in `AG2 n` has a set basis of extended type
`5-5-5-(3,3,2)` fitting `template11_555_332`. -/
theorem exists_hasBasisExtendedType_555_332_of_dim7_11cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7) :
    ∃ B, HasBasisExtendedType B C [5, 5, 5] [3, 3, 2] ∧
      FitsTemplate B C template11_555_332 := by
  rcases exists_basis_555_333_or_332_of_dim7_11cap hC hdim with ⟨B, hext333, hU⟩ | ⟨B, hext332⟩
  · exact exists_basis_555_332_of_fitsTemplate_555_333
      (fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_333 hdim hext333 hU).1
  · exact ⟨B, hext332, (fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_332 hdim hext332).1⟩

/-- Unconditional single-type characterization: a `7`-dimensional subset `C ⊆ AG2 n` of
cardinality `11` is a cap if and only if `C` possesses a basis of extended type `5-5-5-(3,3,2)`. -/
theorem isCap_iff_exists_basis_555_332 {n : ℕ} {C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hcard : C.card = 11) :
    IsCap C ↔ ∃ B, HasBasisExtendedType B C [5, 5, 5] [3, 3, 2] :=
  ⟨fun hCap ↦ let ⟨B, hext, _⟩ :=
      exists_hasBasisExtendedType_555_332_of_dim7_11cap (isKCap_iff.mpr ⟨hCap, hcard⟩) hdim
    ⟨B, hext⟩,
   fun ⟨_, hext⟩ ↦
      (isKCap_iff.mp (fitsTemplate_and_isKCap_of_hasBasisExtendedType_555_332 hdim hext).2).1⟩

/-- Any two `7`-dimensional `11`-caps in `AG2 n` are affinely equivalent. -/
theorem affinelyEquivalent_of_dim7_11cap {n : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (hC₁ : IsKCap C₁ 11) (hdim₁ : HasAffineDim C₁ 7)
    (hC₂ : IsKCap C₂ 11) (hdim₂ : HasAffineDim C₂ 7) :
    AffinelyEquivalent C₁ C₂ := by
  obtain ⟨_, _, hfit₁⟩ := exists_hasBasisExtendedType_555_332_of_dim7_11cap hC₁ hdim₁
  obtain ⟨_, _, hfit₂⟩ := exists_hasBasisExtendedType_555_332_of_dim7_11cap hC₂ hdim₂
  exact affinelyEquivalent_of_fitsTemplate hfit₁ hfit₂

/-- Canonical `11`-cap representative in `AG2 7` realizing `template11_555_332`. -/
@[expose] def rep11_555_332 : Finset (AG2 7) :=
  realizeTemplate 7 (by decide) (by decide) template11_555_332

/-- Unfolding equation for `rep11_555_332`. -/
theorem rep11_555_332_def :
    rep11_555_332 = realizeTemplate 7 (by decide) (by decide) template11_555_332 := rfl

/-- Verification that `rep11_555_332` is a `7`-dimensional `11`-cap in `AG2 7` with standard basis
of extended type `5-5-5-(3,3,2)`. -/
theorem rep11_555_332_props :
    IsKCap rep11_555_332 11 ∧ HasAffineDim rep11_555_332 7 ∧
      HasBasisExtendedType (stdAffineBasis 7 8 (by decide) (by decide))
        rep11_555_332 [5, 5, 5] [3, 3, 2] := by
  have hT := isCapTemplate_template11_555_332
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def template11_555_332).mp hT
  have hfit : FitsTemplate (stdAffineBasis 7 8 (by decide) (by decide))
      rep11_555_332 template11_555_332 := by
    rw [rep11_555_332_def]
    exact fitsTemplate_realizeTemplate (by decide) (by decide) hinj
      (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hcard, hdim, _⟩ := fitsTemplate_props hfit
  have hCap : IsCap rep11_555_332 := by
    rw [rep11_555_332_def]; exact realizeTemplate_isCap (by decide) (by decide) hT
  exact ⟨isKCap_iff.mpr ⟨hCap, hcard⟩, hdim,
    hasBasisExtendedType_of_fitsTemplate3 hfit 5 5 5 3 3 2 (by decide) (by decide) (by decide)⟩

/-- For `7 ≤ n`, the `7`-dimensional `11`-caps in `AG2 n` form a single affine equivalence
class. -/
theorem natCard_quotient_dim7_11caps {n : ℕ} (hn : 7 ≤ n) :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 n) ↦ IsKCap C 11 ∧ HasAffineDim C 7))) = 1 := by
  have hT := isCapTemplate_template11_555_332
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def template11_555_332).mp hT
  have hfit₀ := fitsTemplate_realizeTemplate (n := n) (b := 8) (by omega) (by omega)
    hinj (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hc₀, hd₀, _⟩ := fitsTemplate_props hfit₀
  exact natCard_quotient_capClass_eq_one
    ⟨realizeTemplate n (by omega) (by omega) template11_555_332,
      isKCap_iff.mpr ⟨realizeTemplate_isCap (by omega) (by omega) hT, hc₀⟩, hd₀⟩
    fun _ _ h₁ h₂ ↦ affinelyEquivalent_of_dim7_11cap h₁.1 h₁.2 h₂.1 h₂.2

/-- Any two `11`-caps in `AG2 7` are affinely equivalent. -/
theorem affinelyEquivalent_of_11cap_ag2_7 {C₁ C₂ : Finset (AG2 7)}
    (hC₁ : IsKCap C₁ 11) (hC₂ : IsKCap C₂ 11) :
    AffinelyEquivalent C₁ C₂ := by
  obtain ⟨hc₁, h11₁⟩ := isKCap_iff.mp hC₁
  obtain ⟨hc₂, h11₂⟩ := isKCap_iff.mp hC₂
  exact affinelyEquivalent_of_dim7_11cap hC₁
    (hasAffineDim_seven_of_isCap_ag2_7 hc₁ (by omega)) hC₂
    (hasAffineDim_seven_of_isCap_ag2_7 hc₂ (by omega))

/-- In `AG2 7`, all `11`-caps form a single affine equivalence class. -/
theorem natCard_quotient_11caps_ag2_7 :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 7) ↦ IsKCap C 11))) = 1 :=
  natCard_quotient_capClass_eq_one ⟨rep11_555_332, rep11_555_332_props.1⟩
    fun _ _ h₁ h₂ ↦ affinelyEquivalent_of_11cap_ag2_7 h₁ h₂

end Papers.arxiv_2501_11173
