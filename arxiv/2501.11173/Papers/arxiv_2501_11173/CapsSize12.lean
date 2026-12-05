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

public import Papers.arxiv_2501_11173.CapsSize10
public import Papers.arxiv_2501_11173.CapsSize11
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Incompleteness of $10$- and $11$-Caps and Classification of $12$-Caps in $\mathrm{AG}(n, 2)$

This module formalizes the incompleteness of $10$-caps and $11$-caps in $\mathrm{AG}(n, 2)$ for
arbitrary $n$, together with the basis-type analysis, forbidden-quadruple lemma, pairwise and
four-fold intersection theorems, template classification, basis-exchange reductions, and
affine-equivalence uniqueness of $7$-dimensional $12$-caps in $\mathrm{AG}(n, 2)$ (and of
$12$-caps in $\mathrm{AG}(7, 2)$), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11173.exists_cap_extension_in_affineSpan_of_fitsTemplate`,
  `Papers.arxiv_2501_11173.exists_dim7_11cap_superset_of_dim7_10cap`,
  `Papers.arxiv_2501_11173.not_isCompleteCap_of_isKCap_ten`: template extension inside
  $\mathrm{aff}(C)$ and proof that no $10$-cap in $\mathrm{AG}(n, 2)$ is complete.
* `Papers.arxiv_2501_11173.hasBasisType_5555_or_7555_of_dim7_12cap`,
  `Papers.arxiv_2501_11173.hasBasisExtendedType_7555_of_hasBasisType_7555`,
  `Papers.arxiv_2501_11173.exists_basis_5555_233333_of_fitsTemplate_7555`,
  `Papers.arxiv_2501_11173.exists_hasBasisType_5555_of_dim7_12cap`: basis-type dichotomy,
  template matching for `[7, 5, 5, 5]` bases, and affine basis exchange to `[5, 5, 5, 5]`.
* `Papers.arxiv_2501_11173.not_all_inter_eq_three_of_four_five_in_dim7_cap`,
  `Papers.arxiv_2501_11173.not_hasBasisExtendedType_5555_all_three_of_dim7_12cap`,
  `Papers.arxiv_2501_11173.pairwise_inter_structure_of_four_five_in_dim7_cap`,
  `Papers.arxiv_2501_11173.ordered_extendedType_structure_of_dim7_12cap_5555`: the Forbidden
  Quadruples obstruction and pairwise support-intersection structure ($1$ or $2$ disjoint pairs of
  size $2$).
* `Papers.arxiv_2501_11173.isCap_iff_of_dim7_card_twelve`,
  `Papers.arxiv_2501_11173.fitsTemplate_and_isKCap_of_hasBasisExtendedType_233332`,
  `Papers.arxiv_2501_11173.fitsTemplate_and_isKCap_of_hasBasisExtendedType_233333`,
  `Papers.arxiv_2501_11173.counterexample12_233333`,
  `Papers.arxiv_2501_11173.counterexample12_233333_props`: characterization of $7$-dimensional
  $12$-caps via extended types `5-5-5-5-(2,3,3,3,3,3)` (with $3$-element support unions of size
  $8$) and `5-5-5-5-(2,3,3,3,3,2)`, plus the concrete $\mathrm{AG}(7, 2)$ counterexample when the
  triple-union hypothesis is omitted.
* `Papers.arxiv_2501_11173.card_inter_four_of_unique_pair_eq_two_in_dim7_cap`,
  `Papers.arxiv_2501_11173.card_inter_four_of_two_disjoint_pairs_eq_two_in_dim7_cap`,
  `Papers.arxiv_2501_11173.card_inter_four_of_four_five_in_dim7_cap`: four-fold support
  intersection cardinalities ($1$ or $0$) for four support-$5$ dependent elements.
* `Papers.arxiv_2501_11173.exists_dim7_12cap_superset_of_dim7_11cap`,
  `Papers.arxiv_2501_11173.not_isCompleteCap_of_isKCap_eleven`: no $11$-cap in $\mathrm{AG}(n, 2)$
  is complete.
* `Papers.arxiv_2501_11173.exists_basis_233333_of_fitsTemplate_233332`,
  `Papers.arxiv_2501_11173.exists_hasBasisExtendedType_233333_of_dim7_12cap`,
  `Papers.arxiv_2501_11173.isCap_iff_exists_basis_233332`,
  `Papers.arxiv_2501_11173.affinelyEquivalent_of_dim7_12cap`,
  `Papers.arxiv_2501_11173.natCard_quotient_dim7_12caps`,
  `Papers.arxiv_2501_11173.natCard_quotient_12caps_ag2_7`,
  `Papers.arxiv_2501_11173.rep12_233333`: affine basis exchange from `5-5-5-5-(2,3,3,3,3,2)` to
  `5-5-5-5-(2,3,3,3,3,3)` and uniqueness up to affine equivalence of $7$-dimensional $12$-caps.

## Source correspondence

* `arXiv:2501.11173v1` (`main.tex`), Section 6: Corollary 6.7.
* `arXiv:2501.11173v1`, Section 7: Table 3, Theorem 7.1, Lemma 7.2, Proposition 7.3, Theorem
  7.4, Corollary 7.5,
  Corollary 7.6, Proposition 7.7, and
  Corollary 7.8.

## Formalization Notes

* In `arXiv:2501.11173v1`, the converse ("if") direction of Theorem 7.4
  claims that any $12$-element subset $C \subseteq \mathbb{Z}_2^n$ of affine dimension $7$
  possessing a basis $B$ of extended type $5\text{-}5\text{-}5\text{-}5\text{-}(2, 3, 3, 3, 3, 3)$
  (up to permuting dependent elements) is a cap, invoking Theorem 6.5
  to conclude that every $11$-element subset $C_{i j k} = B \cup \{x_i, x_j, x_k\}$ is a cap and
  citing Lemma 4.3. Because the $5\text{-}5\text{-}5\text{-}(3, 3, 3)$
  branch of Theorem 6.5 requires $|B_i \cup B_j \cup B_k| = 8$, an unguarded
  $5\text{-}5\text{-}5\text{-}5\text{-}(2, 3, 3, 3, 3, 3)$ set can satisfy
  $|B_2 \cup B_3 \cup B_4| = 7$ and contain a quad; we exhibit this explicitly in `AG2 7` via
  `counterexample12_233333` (`counterexample12_233333_props`), prove unconditional sufficiency of
  $5\text{-}5\text{-}5\text{-}5\text{-}(2, 3, 3, 3, 3, 2)$
  (`fitsTemplate_and_isKCap_of_hasBasisExtendedType_233332`), and prove both the repaired two-type
  equivalence (`isCap_iff_of_dim7_card_twelve`) and the unconditional characterization
  `IsCap C ↔ ∃ B, HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 2]`
  (`isCap_iff_exists_basis_233332`).
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2501_11173

/-! ### Template extension in `affineSpan` and incompleteness of $10$-caps -/

private theorem coe_ne_of_ne {α : Type*} {s : Finset α} {r : ℕ} (x : Fin r ≃ ↑s)
    {i j : Fin r} (hij : i ≠ j) : (x i : α) ≠ (x j : α) :=
  fun h ↦ hij (x.injective (Subtype.ext h))

private theorem basisSupport_subset_of_mem_sdiff {n : ℕ} {B S : Finset (AG2 n)}
    (hB : IsSetBasis B S) {x : AG2 n} (hx : x ∈ S \ B) : basisSupport B x ⊆ B := by
  obtain ⟨_, _, hind, hspan⟩ := (isSetBasis_def B S).mp hB
  exact basisSupport_subset hind (hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx).1)

/-- If `(B, C)` fits template `T : Fin r → Finset (Fin b)` and appending `S_new` via `Fin.snoc`
forms a valid `IsCapTemplate`, then summing the `B`-elements indexed by `S_new` produces a point
`p ∈ affineSpan (ZMod 2) C` outside `C` such that `(B, insert p C)` fits `Fin.snoc T S_new` and
`insert p C` is a cap. -/
theorem exists_cap_extension_in_affineSpan_of_fitsTemplate {n b r : ℕ}
    {B C : Finset (AG2 n)} {T : Fin r → Finset (Fin b)} (hfit : FitsTemplate B C T)
    {S_new : Finset (Fin b)} (hT' : IsCapTemplate (Fin.snoc T S_new)) :
    ∃ p ∈ affineSpan (ZMod 2) (C : Set (AG2 n)),
      p ∉ C ∧ FitsTemplate B (insert p C) (Fin.snoc T S_new) ∧ IsCap (insert p C) := by
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  obtain ⟨hBC, hBne, hind, hspan⟩ := (isSetBasis_def B C).mp hB
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def (Fin.snoc T S_new)).mp hT'
  have hlast : Odd S_new.card ∧ 5 ≤ S_new.card := by
    simpa [Fin.snoc_last] using hodd5 (Fin.last r)
  let emb : Fin b ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  let P : Finset (AG2 n) := S_new.map emb
  have hPB : P ⊆ B := fun z hz ↦ by
    rcases Finset.mem_map.mp hz with ⟨i, _, rfl⟩; exact (a i).2
  have hPodd : Odd P.card := by simpa [P] using hlast.1
  let p : AG2 n := ∑ z ∈ P, z
  have hp_spB : p ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
    mem_affineSpan_finset_iff_odd_finset_sum.mpr ⟨P, hPB, hPodd, rfl⟩
  have hp_spC : p ∈ affineSpan (ZMod 2) (C : Set (AG2 n)) := hspan ▸ hp_spB
  have hp_sup : basisSupport B p = P := (basisSupport_eq_iff hind hp_spB P).mpr ⟨hPB, hPodd, rfl⟩
  have hp_notB : p ∉ B := fun hpB ↦ by
    have hc1 : (basisSupport B p).card = 1 := by rw [basisSupport_mem_self hind hpB]; simp
    have hc5 : 5 ≤ (basisSupport B p).card := by rw [hp_sup, Finset.card_map]; exact hlast.2
    omega
  have hp_notD : p ∉ C \ B := fun hpD ↦ by
    let j : Fin r := x.symm ⟨p, hpD⟩
    have hxj : (x j : AG2 n) = p := congr_arg Subtype.val (x.apply_symm_apply ⟨p, hpD⟩)
    have hTeq : T j = S_new := Finset.map_injective emb (by rw [← hsup j, hxj, hp_sup])
    have hsnoc : Fin.snoc (α := fun _ ↦ Finset (Fin b)) T S_new j.castSucc =
        Fin.snoc (α := fun _ ↦ Finset (Fin b)) T S_new (Fin.last r) := by
      simp [Fin.snoc_castSucc, Fin.snoc_last, hTeq]
    exact Fin.castSucc_ne_last j (hinj hsnoc)
  have hp_notC : p ∉ C := fun hpC ↦ hp_notD (Finset.mem_sdiff.mpr ⟨hpC, hp_notB⟩)
  have hB_ins : IsSetBasis B (insert p C) := (isSetBasis_def B (insert p C)).mpr
    ⟨hBC.trans (Finset.subset_insert p C), hBne, hind, le_antisymm
      (hspan.trans_le (affineSpan_mono (ZMod 2) (Finset.coe_subset.mpr (Finset.subset_insert p C))))
      (affineSpan_le.mpr fun z hz ↦ (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim
        (fun hzp ↦ hzp ▸ hp_spB) (fun hzC ↦ hspan ▸ mem_affineSpan (ZMod 2) hzC))⟩
  have hsdiff_ins : insert p C \ B = insert p (C \ B) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim .inl fun hC ↦ .inr ⟨hC, h2⟩,
      fun h ↦ h.elim (fun r ↦ ⟨.inl r, r ▸ hp_notB⟩) fun ⟨hC, h2⟩ ↦ ⟨.inr hC, h2⟩⟩
  let fx' : Fin (r + 1) → ↑(insert p C \ B) :=
    Fin.lastCases ⟨p, hsdiff_ins ▸ Finset.mem_insert_self p _⟩ fun j ↦
      ⟨(x j : AG2 n), hsdiff_ins ▸ Finset.mem_insert_of_mem (x j).2⟩
  have hfx'_inj : Function.Injective fx' := by
    intro i₁ i₂
    refine i₁.lastCases ?_ (fun j₁ ↦ ?_) <;> refine i₂.lastCases ?_ (fun j₂ ↦ ?_) <;> intro heq
    · rfl
    · have hv : p = (x j₂ : AG2 n) := by
        simpa [fx', Fin.lastCases_last, Fin.lastCases_castSucc] using congr_arg Subtype.val heq
      exact absurd (hv ▸ (x j₂).2) hp_notD
    · have hv : (x j₁ : AG2 n) = p := by
        simpa [fx', Fin.lastCases_last, Fin.lastCases_castSucc] using congr_arg Subtype.val heq
      exact absurd (hv.symm ▸ (x j₁).2) hp_notD
    · have hv : (x j₁ : AG2 n) = (x j₂ : AG2 n) := by
        simpa [fx', Fin.lastCases_castSucc] using congr_arg Subtype.val heq
      exact congr_arg Fin.castSucc (x.injective (Subtype.ext hv))
  have hD'card : (insert p C \ B).card = r + 1 := by
    have hDr : (C \ B).card = r := by
      rw [← Fintype.card_coe]; simpa using (Fintype.card_congr x).symm
    rw [hsdiff_ins, Finset.card_insert_of_notMem hp_notD, hDr]
  let x' : Fin (r + 1) ≃ ↑(insert p C \ B) := Equiv.ofBijective fx'
    ((Fintype.bijective_iff_injective_and_card fx').mpr
      ⟨hfx'_inj, by rw [Fintype.card_fin, Fintype.card_coe, hD'card]⟩)
  have hfit' : FitsTemplate B (insert p C) (Fin.snoc T S_new) :=
    fitsTemplate_iff.mpr ⟨hB_ins, a, x', fun j ↦ j.lastCases
      (by simpa [x', fx', Fin.snoc_last] using hp_sup)
      (fun i ↦ by simpa [x', fx', Fin.snoc_castSucc] using hsup i)⟩
  exact ⟨p, hp_spC, hp_notC, hfit', isCap_of_fitsTemplate_isCapTemplate hfit' hT'⟩

/-- Every `7`-dimensional `10`-cap `C` in `AG2 n` admits an element `p ∈ affineSpan (ZMod 2) C \ C`
such that `insert p C` is a `7`-dimensional `11`-cap possessing a basis of extended type
`5-5-5-(3,3,2)`. -/
theorem exists_dim7_11cap_superset_of_dim7_10cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 10) (hdim : HasAffineDim C 7) :
    ∃ p ∈ affineSpan (ZMod 2) (C : Set (AG2 n)),
      p ∉ C ∧ IsKCap (insert p C) 11 ∧ HasAffineDim (insert p C) 7 ∧
        ∃ B, HasBasisExtendedType B (insert p C) [5, 5, 5] [3, 3, 2] := by
  obtain ⟨hcap, hcard⟩ := isKCap_iff.mp hC
  rcases (isCap_iff_exists_basis_552_or_553 hdim hcard).mp hcap with ⟨B, h552⟩ | ⟨B, h553⟩
  · have hfit := fitsTemplate_template10_552_of_hasBasisExtendedType hdim h552
    have hT' : IsCapTemplate (Fin.snoc template10_552 ({0, 1, 4, 5, 6} : Finset (Fin 8))) := by
      decide
    obtain ⟨p, hp_sp, hp_not, hfit', hcap'⟩ :=
      exists_cap_extension_in_affineSpan_of_fitsTemplate hfit hT'
    obtain ⟨_, hcard', hdim', _⟩ := fitsTemplate_props hfit'
    have hext233 : HasBasisExtendedType B (insert p C) [5, 5, 5] [2, 3, 3] :=
      hasBasisExtendedType_of_fitsTemplate3 hfit' 5 5 5 2 3 3 (by decide) (by decide) (by decide)
    exact ⟨p, hp_sp, hp_not, isKCap_iff.mpr ⟨hcap', hcard'⟩, hdim',
      ⟨B, hasBasisExtendedType_555_332_of_233 hext233⟩⟩
  · have hfit := fitsTemplate_template10_553_of_hasBasisExtendedType hdim h553
    have hT' : IsCapTemplate (Fin.snoc template10_553 ({0, 1, 2, 6, 7} : Finset (Fin 8))) := by
      decide
    obtain ⟨p, hp_sp, hp_not, hfit', hcap'⟩ :=
      exists_cap_extension_in_affineSpan_of_fitsTemplate hfit hT'
    obtain ⟨_, hcard', hdim', _⟩ := fitsTemplate_props hfit'
    have hext332 : HasBasisExtendedType B (insert p C) [5, 5, 5] [3, 3, 2] :=
      hasBasisExtendedType_of_fitsTemplate3 hfit' 5 5 5 3 3 2 (by decide) (by decide) (by decide)
    exact ⟨p, hp_sp, hp_not, isKCap_iff.mpr ⟨hcap', hcard'⟩, hdim', ⟨B, hext332⟩⟩

/-- No `10`-cap in `AG2 n` is complete, for any ambient dimension `n`. -/
theorem not_isCompleteCap_of_isKCap_ten {n : ℕ} {C : Finset (AG2 n)} (hC : IsKCap C 10) :
    ¬IsCompleteCap C := by
  have hcard : C.card = 10 := (isKCap_iff.mp hC).2
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have h7 : 7 ≤ affineDim C := seven_le_affineDim_of_ten_cap hC
  by_cases hdim7 : affineDim C = 7
  · intro hcomp
    obtain ⟨p, hp_sp, hp_not, hK11, _, _⟩ :=
      exists_dim7_11cap_superset_of_dim7_10cap hC (hasAffineDim_iff.mpr ⟨hne, hdim7⟩)
    exact (isCompleteCap_def C ▸ hcomp).2 p hp_sp hp_not (isKCap_iff.mp hK11).1
  · have h8 : 8 ≤ affineDim C := by omega
    have hpow : 2 ^ 8 ≤ 2 ^ affineDim C := Nat.pow_le_pow_right (by decide) h8
    have hqc : C.card + C.card.choose 3 = 130 := by rw [hcard]; decide
    exact not_isCompleteCap_of_card_firstQuadClosure_lt_two_pow hne (by omega)

/-! ### Basis-type dichotomy and `[7, 5, 5, 5]` basis exchange for $7$-dimensional $12$-caps -/

private theorem fitsTemplate_comp_perm4 {n : ℕ} {B S : Finset (AG2 n)}
    {T : Fin 4 → Finset (Fin 8)} (hfit : FitsTemplate B S T) (σ : Equiv.Perm (Fin 4)) :
    FitsTemplate B S (T ∘ σ) := by
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  exact fitsTemplate_iff.mpr ⟨hB, a, σ.trans x, fun j ↦ hsup (σ j)⟩

private theorem fitsTemplate_affineBasisExchange_fin4 {n : ℕ} {B S : Finset (AG2 n)}
    {T : Fin 4 → Finset (Fin 8)} (hfit : FitsTemplate B S T)
    {i₀ : Fin 8} (hi0 : i₀ ∈ T 0) (hi1 : i₀ ∈ T 1) (hi2 : i₀ ∉ T 2) (hi3 : i₀ ∉ T 3) :
    ∃ a₀ ∈ B, ∃ y₀ ∈ S \ B,
      FitsTemplate ((B \ {a₀}) ∪ {y₀}) S ![insert i₀ (T 0 ∆ T 1), T 1, T 2, T 3] := by
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  let emb : Fin 8 ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  have hsup_emb : ∀ j : Fin 4, basisSupport B (x j : AG2 n) = (T j).map emb := hsup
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
    | 3 => rw [hsup_emb 3]; exact fun hm ↦ hi3 ((Finset.mem_map' emb).mp hm)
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
      simp [coe_ne_of_ne x (by decide : (2 : Fin 4) ≠ 0),
        coe_ne_of_ne x (by decide : (2 : Fin 4) ≠ 1)]⟩
  have hx3_sdiff : (x 3 : AG2 n) ∈ (S \ B) \ {(x 0 : AG2 n), (x 1 : AG2 n)} :=
    Finset.mem_sdiff.mpr ⟨(x 3).2, by
      simp [coe_ne_of_ne x (by decide : (3 : Fin 4) ≠ 0),
        coe_ne_of_ne x (by decide : (3 : Fin 4) ≠ 1)]⟩
  have hx2B' : (x 2 : AG2 n) ∈ S \ B' := hsdiff' ▸ Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨(x 2).2, Finset.notMem_singleton.mpr (coe_ne_of_ne x (by decide))⟩)
  have hx3B' : (x 3 : AG2 n) ∈ S \ B' := hsdiff' ▸ Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨(x 3).2, Finset.notMem_singleton.mpr (coe_ne_of_ne x (by decide))⟩)
  let fx' : Fin 4 → ↑(S \ B') :=
    ![⟨(x 0 : AG2 n), hx0B'⟩, ⟨(a i₀ : AG2 n), haB'⟩, ⟨(x 2 : AG2 n), hx2B'⟩,
      ⟨(x 3 : AG2 n), hx3B'⟩]
  have hfx'_inj : Function.Injective fx' := by
    have hx0_ne_a : (x 0 : AG2 n) ≠ (a i₀ : AG2 n) :=
      fun h ↦ (Finset.mem_sdiff.mp (x 0).2).2 (h ▸ (a i₀).2)
    have hx2_ne_a : (x 2 : AG2 n) ≠ (a i₀ : AG2 n) :=
      fun h ↦ (Finset.mem_sdiff.mp (x 2).2).2 (h ▸ (a i₀).2)
    have hx3_ne_a : (x 3 : AG2 n) ≠ (a i₀ : AG2 n) :=
      fun h ↦ (Finset.mem_sdiff.mp (x 3).2).2 (h ▸ (a i₀).2)
    have hx02 : (x 0 : AG2 n) ≠ (x 2 : AG2 n) := coe_ne_of_ne x (by decide)
    have hx03 : (x 0 : AG2 n) ≠ (x 3 : AG2 n) := coe_ne_of_ne x (by decide)
    have hx23 : (x 2 : AG2 n) ≠ (x 3 : AG2 n) := coe_ne_of_ne x (by decide)
    intro j₁ j₂ heq; have hv := congr_arg Subtype.val heq
    match j₁, j₂ with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact absurd hv hx0_ne_a
    | 1, 0 => exact absurd hv.symm hx0_ne_a
    | 0, 2 => exact absurd hv hx02
    | 2, 0 => exact absurd hv.symm hx02
    | 0, 3 => exact absurd hv hx03
    | 3, 0 => exact absurd hv.symm hx03
    | 1, 2 => exact absurd hv.symm hx2_ne_a
    | 2, 1 => exact absurd hv hx2_ne_a
    | 1, 3 => exact absurd hv.symm hx3_ne_a
    | 3, 1 => exact absurd hv hx3_ne_a
    | 2, 3 => exact absurd hv hx23
    | 3, 2 => exact absurd hv.symm hx23
  have hD'card : (S \ B').card = 4 := by
    have hDcard : (S \ B).card = 4 := by
      rw [← Fintype.card_coe, ← Fintype.card_congr x, Fintype.card_fin]
    have := Finset.card_sdiff_add_card_eq_card ((isSetBasis_def B S).mp hB).1
    have := Finset.card_sdiff_add_card_eq_card ((isSetBasis_def B' S).mp hB').1; omega
  let x' : Fin 4 ≃ ↑(S \ B') := Equiv.ofBijective fx'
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
  | 3 =>
    change basisSupport B' (x 3 : AG2 n) = (T 3).map emb'
    rw [hsup_y (x 3 : AG2 n) hx3_sdiff, hsup_emb 3, map_eq_of_notMem hi3]

/-- Every set basis `B` of a `7`-dimensional `12`-cap `C` has cardinality `8`, `4` dependent
elements, and basis type `[5, 5, 5, 5]` or `[7, 5, 5, 5]`. -/
theorem hasBasisType_5555_or_7555_of_dim7_12cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 12) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C) :
    B.card = 8 ∧ (C \ B).card = 4 ∧
      (HasBasisType B C [5, 5, 5, 5] ∨ HasBasisType B C [7, 5, 5, 5]) := by
  obtain ⟨hCap, hC12⟩ := isKCap_iff.mp hC
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hD4 : (C \ B).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card ((isSetBasis_def B C).mp hB).1; omega
  have hdic := hasBasisType_all_five_or_seven_five_of_dim7_cap hCap hdim hB (by omega)
  rw [hD4] at hdic
  exact ⟨hB8, hD4, hdic⟩

/-- Every basis `B` of type `[7, 5, 5, 5]` for a `7`-dimensional `12`-cap `C` has extended type
`7-5-5-5-(4,4,4,3,3,3)` and fits `template12_7555`. -/
theorem hasBasisExtendedType_7555_of_hasBasisType_7555 {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 12) (hdim : HasAffineDim C 7) (htype : HasBasisType B C [7, 5, 5, 5]) :
    HasBasisExtendedType B C [7, 5, 5, 5] [4, 4, 4, 3, 3, 3] ∧
      FitsTemplate B C template12_7555 := by
  obtain ⟨pairs, x, hot⟩ := hasBasisType_iff.mp htype
  obtain ⟨hB, hsizes, hpw, _⟩ := hasOrderedExtendedType_iff.mp hot
  have hCap := (isKCap_iff.mp hC).1
  let x₄ : Fin 4 ≃ ↑(C \ B) := x
  have hs : [7, 5, 5, 5] =
      [(basisSupport B (x₄ 0 : AG2 n)).card, (basisSupport B (x₄ 1 : AG2 n)).card,
       (basisSupport B (x₄ 2 : AG2 n)).card, (basisSupport B (x₄ 3 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₄] using hsizes
  simp only [List.cons.injEq, and_true] at hs
  obtain ⟨hi01, hi02, hi12⟩ := card_inter_eq_three_of_seven_five_five_in_dim7_cap
    hCap hdim hB (x₄ 0).2 (x₄ 1).2 (x₄ 2).2 (coe_ne_of_ne x₄ (by decide))
    hs.1.symm hs.2.1.symm hs.2.2.1.symm
  obtain ⟨_, hi03, hi13⟩ := card_inter_eq_three_of_seven_five_five_in_dim7_cap
    hCap hdim hB (x₄ 0).2 (x₄ 1).2 (x₄ 3).2 (coe_ne_of_ne x₄ (by decide))
    hs.1.symm hs.2.1.symm hs.2.2.2.symm
  obtain ⟨_, _, hi23⟩ := card_inter_eq_three_of_seven_five_five_in_dim7_cap
    hCap hdim hB (x₄ 0).2 (x₄ 2).2 (x₄ 3).2 (coe_ne_of_ne x₄ (by decide))
    hs.1.symm hs.2.2.1.symm hs.2.2.2.symm
  have hU123 := card_union_three_basisSupport_eq_eight hCap hdim hB
    (x₄ 1).2 (x₄ 2).2 (x₄ 3).2 (coe_ne_of_ne x₄ (by decide))
    (coe_ne_of_ne x₄ (by decide)) (coe_ne_of_ne x₄ (by decide))
  obtain ⟨a, ha⟩ := match_template12_7555
    (fun j ↦ basisSupport_subset_of_mem_sdiff hB (x₄ j).2) (hB.card_eq_dim_add_one hdim)
    hs.1.symm hs.2.1.symm hs.2.2.1.symm hs.2.2.2.symm hi01 hi02 hi03 hi12 hi13 hi23 hU123
  exact ⟨hasBasisExtendedType_iff.mpr ⟨x₄, hasOrderedExtendedType_iff.mpr
    ⟨hB, hsizes, hpw, by rw [orderedPairInterCards_four, hi01, hi02, hi03, hi12, hi13, hi23]⟩⟩,
    fitsTemplate_iff.mpr ⟨hB, a, x₄, ha⟩⟩

/-- If `(B, S)` fits `template12_7555`, affine basis exchange produces `B' = (B \ {a}) ∪ {y}` of
extended type `5-5-5-5-(2,3,3,3,3,3)` and basis type `[5, 5, 5, 5]`. -/
theorem exists_basis_5555_233333_of_fitsTemplate_7555 {n : ℕ} {B S : Finset (AG2 n)}
    (hfit : FitsTemplate B S template12_7555) :
    ∃ a ∈ B, ∃ y ∈ S \ B,
      HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] ∧
        HasBasisType ((B \ {a}) ∪ {y}) S [5, 5, 5, 5] := by
  obtain ⟨a, haB, y, hyD, hfit'⟩ := fitsTemplate_affineBasisExchange_fin4 hfit
    (i₀ := 3) (by decide) (by decide) (by decide) (by decide)
  have hext : HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] :=
    hasBasisExtendedType_of_fitsTemplate4 hfit' 5 5 5 5 2 3 3 3 3 3
      (by decide) (by decide) (by decide)
  exact ⟨a, haB, y, hyD, hext, hasBasisType_iff.mpr ⟨[2, 3, 3, 3, 3, 3], hext⟩⟩

/-- Every `7`-dimensional `12`-cap `C` in `AG2 n` has a set basis of type `[5, 5, 5, 5]`. -/
theorem exists_hasBasisType_5555_of_dim7_12cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 12) (hdim : HasAffineDim C 7) :
    ∃ B, HasBasisType B C [5, 5, 5, 5] := by
  obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hdim).1
  rcases (hasBasisType_5555_or_7555_of_dim7_12cap hC hdim hB).2.2 with h5555 | h7555
  · exact ⟨B, h5555⟩
  · obtain ⟨_, hfit⟩ := hasBasisExtendedType_7555_of_hasBasisType_7555 hC hdim h7555
    obtain ⟨a, _, y, _, _, h5555'⟩ := exists_basis_5555_233333_of_fitsTemplate_7555 hfit
    exact ⟨(B \ {a}) ∪ {y}, h5555'⟩

/-! ### Forbidden Quadruples and pairwise intersection structure -/

/-- General Forbidden Quadruples obstruction: in any `7`-dimensional cap `C` with set basis `B`,
four pairwise distinct dependent elements `x : Fin 4 → AG2 n` in `C \ B` of support size `5`
cannot have all six pairwise support intersections equal to `3`. -/
theorem not_all_inter_eq_three_of_four_five_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : Fin 4 → AG2 n} (hx : ∀ j, x j ∈ C \ B) (hinj : Function.Injective x)
    (hcard : ∀ j, (basisSupport B (x j)).card = 5)
    (hpair : ∀ i j, i < j → (basisSupport B (x i) ∩ basisSupport B (x j)).card = 3) : False := by
  let F : Fin 4 → Finset (AG2 n) := fun j ↦ basisSupport B (x j)
  have hFB : ∀ j, F j ⊆ B := fun j ↦ basisSupport_subset_of_mem_sdiff hB (hx j)
  have htriple : ∀ i j k : Fin 4, i < j → j < k → (F i ∪ F j ∪ F k).card = 8 :=
    fun i j k hij hjk ↦ card_union_three_basisSupport_eq_eight hC hdim hB (hx i) (hx j) (hx k)
      (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne) (hinj.ne hjk.ne)
  have hempty : familySymmDiff Finset.univ F = ∅ :=
    familySymmDiff_eq_empty_of_5555_all_three hFB (hB.card_eq_dim_add_one hdim) hcard hpair htriple
  rw [familySymmDiff_univ_fin_four] at hempty
  let D₀ : Finset (AG2 n) := {x 0, x 1, x 2, x 3}
  have hD₀sub : D₀ ⊆ C \ B := fun z hz ↦ by
    simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact hx _
  have hn0 : x 0 ∉ ({x 1, x 2, x 3} : Finset (AG2 n)) := by
    simp [hinj.ne (by decide : (0 : Fin 4) ≠ 1), hinj.ne (by decide : (0 : Fin 4) ≠ 2),
      hinj.ne (by decide : (0 : Fin 4) ≠ 3)]
  have hn1 : x 1 ∉ ({x 2, x 3} : Finset (AG2 n)) := by
    simp [hinj.ne (by decide : (1 : Fin 4) ≠ 2), hinj.ne (by decide : (1 : Fin 4) ≠ 3)]
  have hn2 : x 2 ∉ ({x 3} : Finset (AG2 n)) :=
    Finset.notMem_singleton.mpr (hinj.ne (by decide : (2 : Fin 4) ≠ 3))
  have hdep : depSymmDiff B D₀ = ∅ := by
    rw [depSymmDiff_insert B hn0, depSymmDiff_insert B hn1, depSymmDiff_insert B hn2,
      depSymmDiff_singleton]
    have hsym : F 0 ∆ (F 1 ∆ (F 2 ∆ F 3)) = ((F 0 ∆ F 1) ∆ F 2) ∆ F 3 := by ac_rfl
    exact hsym.trans hempty
  let R : Finset (AG2 n) := depSymmDiff B D₀ ∪ D₀
  have hR : IsAffineDepRel R C := (isAffineDepRel_iff_exists_depSymmDiff hB).mpr
    ⟨D₀, hD₀sub, ⟨x 0, Finset.mem_insert_self _ _⟩, rfl⟩
  have hRcard : R.card = 4 := by
    rw [Finset.card_union_of_disjoint (disjoint_depSymmDiff_of_subset_sdiff hB hD₀sub), hdep,
      Finset.card_empty, zero_add, Finset.card_insert_of_notMem hn0,
      Finset.card_insert_of_notMem hn1, Finset.card_pair (hinj.ne (by decide))]
  exact isCap_iff_forall_isAffineDepRel_card_ne_four.mp hC R hR hRcard

/-- Forbidden Quadruples for `12`-caps: no `7`-dimensional `12`-cap has a set basis of extended
type `5-5-5-5-(3,3,3,3,3,3)`. -/
theorem not_hasBasisExtendedType_5555_all_three_of_dim7_12cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 12) (hdim : HasAffineDim C 7) :
    ¬HasBasisExtendedType B C [5, 5, 5, 5] [3, 3, 3, 3, 3, 3] := by
  rintro ⟨x, hot⟩
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  let x₄ : Fin 4 ≃ ↑(C \ B) := x
  have hs : [5, 5, 5, 5] =
      [(basisSupport B (x₄ 0 : AG2 n)).card, (basisSupport B (x₄ 1 : AG2 n)).card,
       (basisSupport B (x₄ 2 : AG2 n)).card, (basisSupport B (x₄ 3 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₄] using hsizes
  have hp : [3, 3, 3, 3, 3, 3] = orderedPairInterCards B (fun i ↦ (x₄ i : AG2 n)) := hpairs
  rw [orderedPairInterCards_four] at hp
  simp only [List.cons.injEq, and_true] at hs hp
  exact not_all_inter_eq_three_of_four_five_in_dim7_cap (isKCap_iff.mp hC).1 hdim hB
    (fun j ↦ (x₄ j).2) (fun _ _ h ↦ x₄.injective (Subtype.ext h))
    (fun j ↦ by fin_cases j; exacts [hs.1.symm, hs.2.1.symm, hs.2.2.1.symm, hs.2.2.2.symm])
    (fun i j hij ↦ by
      match i, j with
      | 0, 1 => exact hp.1.symm
      | 0, 2 => exact hp.2.1.symm
      | 0, 3 => exact hp.2.2.1.symm
      | 1, 2 => exact hp.2.2.2.1.symm
      | 1, 3 => exact hp.2.2.2.2.1.symm
      | 2, 3 => exact hp.2.2.2.2.2.symm
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
          exact absurd hij (by decide))

/-- Two unordered pairs `{i, j}` and `{k, ℓ}` of distinct elements with intersection size `2` among
four support-`5` dependent elements in a `7`-dimensional cap are either equal or disjoint. -/
theorem eq_or_disjoint_of_inter_eq_two_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : Fin 4 → AG2 n} (hx : ∀ j, x j ∈ C \ B) (hinj : Function.Injective x)
    (hcard : ∀ j, (basisSupport B (x j)).card = 5)
    {i j k ℓ : Fin 4} (hij : i ≠ j) (hkℓ : k ≠ ℓ)
    (h2₁ : (basisSupport B (x i) ∩ basisSupport B (x j)).card = 2)
    (h2₂ : (basisSupport B (x k) ∩ basisSupport B (x ℓ)).card = 2) :
    ({i, j} : Finset (Fin 4)) = {k, ℓ} ∨ Disjoint ({i, j} : Finset (Fin 4)) {k, ℓ} := by
  by_cases hdisj : Disjoint ({i, j} : Finset (Fin 4)) {k, ℓ}
  · exact Or.inr hdisj
  · refine Or.inl ?_
    obtain ⟨u, hu₁, hu₂⟩ := Finset.not_disjoint_iff.mp hdisj
    have pick {a b : Fin 4} (hab : a ≠ b) (hu : u ∈ ({a, b} : Finset (Fin 4)))
        (h2 : (basisSupport B (x a) ∩ basisSupport B (x b)).card = 2) :
        ∃ v : Fin 4, u ≠ v ∧ ({u, v} : Finset (Fin 4)) = {a, b} ∧
          (basisSupport B (x u) ∩ basisSupport B (x v)).card = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨b, hab, rfl, h2⟩
      · exact ⟨a, hab.symm, Finset.pair_comm u a, by rwa [Finset.inter_comm]⟩
    obtain ⟨v, huv, pair_uv, h2_uv⟩ := pick hij hu₁ h2₁
    obtain ⟨w, huw, pair_uw, h2_uw⟩ := pick hkℓ hu₂ h2₂
    have hvw : v = w := by
      by_contra hne_vw
      exact not_two_inter_eq_two_of_five_five_five_in_dim7_cap hC hdim hB
        (hx u) (hx v) (hx w) (hinj.ne huv) (hinj.ne huw) (hinj.ne hne_vw)
        (hcard u) (hcard v) (hcard w) ⟨h2_uv, h2_uw⟩
    rw [← pair_uv, ← pair_uw, hvw]

/-- Pairwise support-intersection dichotomy for four support-`5` dependent elements in a
`7`-dimensional cap: either a unique unordered pair has intersection size `2` (and the remaining
five equal `3`), or two disjoint unordered pairs have intersection size `2` (and the remaining four
equal `3`). -/
theorem pairwise_inter_structure_of_four_five_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : Fin 4 → AG2 n} (hx : ∀ j, x j ∈ C \ B) (hinj : Function.Injective x)
    (hcard : ∀ j, (basisSupport B (x j)).card = 5) :
    (∃ i₀ j₀ : Fin 4, i₀ < j₀ ∧ (basisSupport B (x i₀) ∩ basisSupport B (x j₀)).card = 2 ∧
      ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} →
        (basisSupport B (x i) ∩ basisSupport B (x j)).card = 3) ∨
    (∃ i₀ j₀ k₀ ℓ₀ : Fin 4, i₀ < j₀ ∧ k₀ < ℓ₀ ∧
      Disjoint ({i₀, j₀} : Finset (Fin 4)) {k₀, ℓ₀} ∧
      (basisSupport B (x i₀) ∩ basisSupport B (x j₀)).card = 2 ∧
      (basisSupport B (x k₀) ∩ basisSupport B (x ℓ₀)).card = 2 ∧
      ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} →
        ({i, j} : Finset (Fin 4)) ≠ {k₀, ℓ₀} →
        (basisSupport B (x i) ∩ basisSupport B (x j)).card = 3) := by
  have h23 : ∀ i j : Fin 4, i ≠ j →
      (basisSupport B (x i) ∩ basisSupport B (x j)).card = 2 ∨
        (basisSupport B (x i) ∩ basisSupport B (x j)).card = 3 :=
    fun i j hij ↦ card_inter_basisSupport_eq_two_or_three hC hdim hB (hx i) (hx j)
      (hinj.ne hij) (hcard i) (hcard j)
  have hex2 : ∃ i₀ j₀ : Fin 4, i₀ < j₀ ∧
      (basisSupport B (x i₀) ∩ basisSupport B (x j₀)).card = 2 := by
    by_contra hnone; push Not at hnone
    exact not_all_inter_eq_three_of_four_five_in_dim7_cap hC hdim hB hx hinj hcard fun i j hij ↦
      (h23 i j hij.ne).resolve_left (hnone i j hij)
  obtain ⟨i₀, j₀, hij₀, h2₀⟩ := hex2
  by_cases hex2' : ∃ k₀ ℓ₀ : Fin 4, k₀ < ℓ₀ ∧ ({k₀, ℓ₀} : Finset (Fin 4)) ≠ {i₀, j₀} ∧
      (basisSupport B (x k₀) ∩ basisSupport B (x ℓ₀)).card = 2
  · obtain ⟨k₀, ℓ₀, hkℓ₀, hne_pair, h2₁⟩ := hex2'
    have hdisj : Disjoint ({i₀, j₀} : Finset (Fin 4)) {k₀, ℓ₀} :=
      (eq_or_disjoint_of_inter_eq_two_in_dim7_cap hC hdim hB hx hinj hcard hij₀.ne hkℓ₀.ne
        h2₀ h2₁).resolve_left hne_pair.symm
    refine Or.inr ⟨i₀, j₀, k₀, ℓ₀, hij₀, hkℓ₀, hdisj, h2₀, h2₁, fun i j hij hne₁ hne₂ ↦ ?_⟩
    refine (h23 i j hij).resolve_left fun h2_ij ↦ ?_
    have hd₁ := (eq_or_disjoint_of_inter_eq_two_in_dim7_cap hC hdim hB hx hinj hcard
      hij hij₀.ne h2_ij h2₀).resolve_left hne₁
    have hd₂ := (eq_or_disjoint_of_inter_eq_two_in_dim7_cap hC hdim hB hx hinj hcard
      hij hkℓ₀.ne h2_ij h2₁).resolve_left hne₂
    have hcard_u : (({i₀, j₀} ∪ {k₀, ℓ₀}) : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hij₀.ne, Finset.card_pair hkℓ₀.ne]
    have huniv : ({i₀, j₀} ∪ {k₀, ℓ₀} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard_u]; decide)
    have himem : i ∈ ({i₀, j₀} ∪ {k₀, ℓ₀} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp himem with hi₁ | hi₂
    · exact Finset.disjoint_left.mp hd₁ (Finset.mem_insert_self i {j}) hi₁
    · exact Finset.disjoint_left.mp hd₂ (Finset.mem_insert_self i {j}) hi₂
  · push Not at hex2'
    refine Or.inl ⟨i₀, j₀, hij₀, h2₀, fun i j hij hne_pair ↦ ?_⟩
    refine (h23 i j hij).resolve_left fun h2_ij ↦ ?_
    rcases hij.lt_or_gt with hlt | hgt
    · exact hex2' i j hlt hne_pair h2_ij
    · rw [Finset.inter_comm] at h2_ij
      exact hex2' j i hgt (by rwa [Finset.pair_comm]) h2_ij

/-- Pairwise intersection structure for `[5, 5, 5, 5]` bases of `7`-dimensional `12`-caps: `C`
possesses a `[5, 5, 5, 5]` basis, and for any ordered `[5, 5, 5, 5]` basis, `(1)` `pairs` contains
`2` either once or twice and `3` elsewhere, and `(2)` any two pairs of intersection `2` are equal
or disjoint. -/
theorem ordered_extendedType_structure_of_dim7_12cap_5555 {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 12) (hdim : HasAffineDim C 7) :
    (∃ B, HasBasisType B C [5, 5, 5, 5]) ∧
      ∀ {B : Finset (AG2 n)} {x : Fin 4 ≃ ↑(C \ B)} {pairs : List ℕ},
        HasOrderedExtendedType B C x [5, 5, 5, 5] pairs →
        (pairs.count 2 = 1 ∨ pairs.count 2 = 2) ∧ (∀ p ∈ pairs, p = 2 ∨ p = 3) ∧
          ∀ i j k ℓ : Fin 4, i ≠ j → k ≠ ℓ →
            (basisSupport B (x i : AG2 n) ∩ basisSupport B (x j : AG2 n)).card = 2 →
            (basisSupport B (x k : AG2 n) ∩ basisSupport B (x ℓ : AG2 n)).card = 2 →
            ({i, j} : Finset (Fin 4)) = {k, ℓ} ∨ Disjoint ({i, j} : Finset (Fin 4)) {k, ℓ} := by
  refine ⟨exists_hasBasisType_5555_of_dim7_12cap hC hdim, fun {B x pairs} hot ↦ ?_⟩
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  have hCap := (isKCap_iff.mp hC).1
  have hs : [5, 5, 5, 5] =
      [(basisSupport B (x 0 : AG2 n)).card, (basisSupport B (x 1 : AG2 n)).card,
       (basisSupport B (x 2 : AG2 n)).card, (basisSupport B (x 3 : AG2 n)).card] := by
    simpa [List.ofFn_succ] using hsizes
  simp only [List.cons.injEq, and_true] at hs
  have hcard : ∀ j : Fin 4, (basisSupport B (x j : AG2 n)).card = 5 := fun j ↦ by
    fin_cases j; exacts [hs.1.symm, hs.2.1.symm, hs.2.2.1.symm, hs.2.2.2.symm]
  have hinj : Function.Injective (fun j : Fin 4 ↦ (x j : AG2 n)) :=
    fun _ _ h ↦ x.injective (Subtype.ext h)
  have hdisj_prop : ∀ i j k ℓ : Fin 4, i ≠ j → k ≠ ℓ →
      (basisSupport B (x i : AG2 n) ∩ basisSupport B (x j : AG2 n)).card = 2 →
      (basisSupport B (x k : AG2 n) ∩ basisSupport B (x ℓ : AG2 n)).card = 2 →
      ({i, j} : Finset (Fin 4)) = {k, ℓ} ∨ Disjoint ({i, j} : Finset (Fin 4)) {k, ℓ} :=
    fun _ _ _ _ hij hkℓ h₁ h₂ ↦
      eq_or_disjoint_of_inter_eq_two_in_dim7_cap hCap hdim hB (fun j ↦ (x j).2) hinj hcard
        hij hkℓ h₁ h₂
  rw [orderedPairInterCards_four] at hpairs
  rcases pairwise_inter_structure_of_four_five_in_dim7_cap hCap hdim hB (fun j ↦ (x j).2)
      hinj hcard with ⟨i₀, j₀, hij₀, h2₀, h3⟩ | ⟨i₀, j₀, k₀, ℓ₀, hij₀, hkℓ₀, hdisj, h2₀, h2₁, h3⟩
  · have hcnt : pairs.count 2 = 1 ∧ (∀ p ∈ pairs, p = 2 ∨ p = 3) := by
      have p3 (a b : Fin 4) (hab : a ≠ b) (hne : ({a, b} : Finset (Fin 4)) ≠ {i₀, j₀}) :=
        h3 a b hab hne
      fin_cases i₀ <;> fin_cases j₀ <;>
        dsimp only at hij₀ h2₀ p3 <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij₀ h2₀ p3 <;>
        (try exact absurd hij₀ (by decide)) <;>
        (rw [hpairs, h2₀];
         try rw [p3 0 1 (by decide) (by decide)];
         try rw [p3 0 2 (by decide) (by decide)];
         try rw [p3 0 3 (by decide) (by decide)];
         try rw [p3 1 2 (by decide) (by decide)];
         try rw [p3 1 3 (by decide) (by decide)];
         try rw [p3 2 3 (by decide) (by decide)];
         decide)
    exact ⟨Or.inl hcnt.1, hcnt.2, hdisj_prop⟩
  · have hcnt : pairs.count 2 = 2 ∧ (∀ p ∈ pairs, p = 2 ∨ p = 3) := by
      have p3 (a b : Fin 4) (hab : a ≠ b) (h₁ : ({a, b} : Finset (Fin 4)) ≠ {i₀, j₀})
          (h₂ : ({a, b} : Finset (Fin 4)) ≠ {k₀, ℓ₀}) := h3 a b hab h₁ h₂
      fin_cases i₀ <;> fin_cases j₀ <;> fin_cases k₀ <;> fin_cases ℓ₀ <;>
        dsimp only at hij₀ hkℓ₀ hdisj h2₀ h2₁ p3 <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij₀ hkℓ₀ hdisj h2₀ h2₁ p3 <;>
        (try exact absurd hij₀ (by decide)) <;>
        (try exact absurd hkℓ₀ (by decide)) <;>
        (try exact absurd hdisj (by decide)) <;>
        (rw [hpairs, h2₀, h2₁];
         try rw [p3 0 1 (by decide) (by decide) (by decide)];
         try rw [p3 0 2 (by decide) (by decide) (by decide)];
         try rw [p3 0 3 (by decide) (by decide) (by decide)];
         try rw [p3 1 2 (by decide) (by decide) (by decide)];
         try rw [p3 1 3 (by decide) (by decide) (by decide)];
         try rw [p3 2 3 (by decide) (by decide) (by decide)];
         decide)
    exact ⟨Or.inr hcnt.1, hcnt.2, hdisj_prop⟩

/-! ### Characterization of $7$-dimensional $12$-caps and erratum counterexample -/

private theorem unpack_hasBasisExtendedType_four_dim7
    {n s₀ s₁ s₂ s₃ p₀₁ p₀₂ p₀₃ p₁₂ p₁₃ p₂₃ : ℕ} {B S : Finset (AG2 n)}
    (hdim : HasAffineDim S 7)
    (hext : HasBasisExtendedType B S [s₀, s₁, s₂, s₃] [p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃]) :
    IsSetBasis B S ∧ B.card = 8 ∧ ∃ x : Fin 4 ≃ ↑(S \ B),
      (∀ j : Fin 4, basisSupport B (x j : AG2 n) ⊆ B) ∧
      (basisSupport B (x 0 : AG2 n)).card = s₀ ∧ (basisSupport B (x 1 : AG2 n)).card = s₁ ∧
      (basisSupport B (x 2 : AG2 n)).card = s₂ ∧ (basisSupport B (x 3 : AG2 n)).card = s₃ ∧
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card = p₀₁ ∧
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card = p₀₂ ∧
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 3 : AG2 n)).card = p₀₃ ∧
      (basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 2 : AG2 n)).card = p₁₂ ∧
      (basisSupport B (x 1 : AG2 n) ∩ basisSupport B (x 3 : AG2 n)).card = p₁₃ ∧
      (basisSupport B (x 2 : AG2 n) ∩ basisSupport B (x 3 : AG2 n)).card = p₂₃ := by
  obtain ⟨x, hot⟩ := hasBasisExtendedType_iff.mp hext
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  let x₄ : Fin 4 ≃ ↑(S \ B) := x
  have hs : [s₀, s₁, s₂, s₃] =
      [(basisSupport B (x₄ 0 : AG2 n)).card, (basisSupport B (x₄ 1 : AG2 n)).card,
       (basisSupport B (x₄ 2 : AG2 n)).card, (basisSupport B (x₄ 3 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₄] using hsizes
  have hp : [p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃] =
      orderedPairInterCards B (fun i ↦ (x₄ i : AG2 n)) := hpairs
  rw [orderedPairInterCards_four] at hp
  simp only [List.cons.injEq, and_true] at hs hp
  exact ⟨hB, hB.card_eq_dim_add_one hdim, x₄, fun j ↦ basisSupport_subset_of_mem_sdiff hB (x₄ j).2,
    hs.1.symm, hs.2.1.symm, hs.2.2.1.symm, hs.2.2.2.symm,
    hp.1.symm, hp.2.1.symm, hp.2.2.1.symm, hp.2.2.2.1.symm, hp.2.2.2.2.1.symm, hp.2.2.2.2.2.symm⟩

/-- Every `7`-dimensional `12`-cap `C` has a `[5, 5, 5, 5]` basis that either has extended type
`5-5-5-5-(2,3,3,3,3,3)` (with every `3`-element dependent subset covering all `8` basis elements,
fitting `template12_233333`) or has extended type `5-5-5-5-(2,3,3,3,3,2)` (fitting
`template12_233332`). Note that `HasBasisExtendedType` existentially quantifies over enumerations
`Fin 4 ≃ ↑(C \ B)`, capturing reordering of dependent elements. -/
theorem exists_basis_233333_or_233332_of_dim7_12cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 12) (hdim : HasAffineDim C 7) :
    (∃ B, HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] ∧
        (∀ D₃ ⊆ C \ B, D₃.card = 3 → (D₃.biUnion (basisSupport B)).card = 8) ∧
        FitsTemplate B C template12_233333) ∨
      (∃ B, HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 2] ∧
        FitsTemplate B C template12_233332) := by
  obtain ⟨B, h5555⟩ := exists_hasBasisType_5555_of_dim7_12cap hC hdim
  obtain ⟨pairs, x, hot⟩ := hasBasisType_iff.mp h5555
  obtain ⟨hB, hsizes, _, _⟩ := hasOrderedExtendedType_iff.mp hot
  have hCap := (isKCap_iff.mp hC).1
  let x₄ : Fin 4 ≃ ↑(C \ B) := x
  have hs : [5, 5, 5, 5] =
      [(basisSupport B (x₄ 0 : AG2 n)).card, (basisSupport B (x₄ 1 : AG2 n)).card,
       (basisSupport B (x₄ 2 : AG2 n)).card, (basisSupport B (x₄ 3 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₄] using hsizes
  simp only [List.cons.injEq, and_true] at hs
  have hcard : ∀ j : Fin 4, (basisSupport B (x₄ j : AG2 n)).card = 5 := fun j ↦ by
    fin_cases j; exacts [hs.1.symm, hs.2.1.symm, hs.2.2.1.symm, hs.2.2.2.symm]
  have hFB : ∀ j : Fin 4, basisSupport B (x₄ j : AG2 n) ⊆ B :=
    fun j ↦ basisSupport_subset_of_mem_sdiff hB (x₄ j).2
  have hinj : Function.Injective (fun j : Fin 4 ↦ (x₄ j : AG2 n)) :=
    fun _ _ h ↦ x₄.injective (Subtype.ext h)
  have htriple : ∀ i j k : Fin 4, i < j → j < k →
      (basisSupport B (x₄ i : AG2 n) ∪ basisSupport B (x₄ j : AG2 n) ∪
        basisSupport B (x₄ k : AG2 n)).card = 8 :=
    fun i j k hij hjk ↦ card_union_three_basisSupport_eq_eight hCap hdim hB
      (x₄ i).2 (x₄ j).2 (x₄ k).2 (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne) (hinj.ne hjk.ne)
  rcases pairwise_inter_structure_of_four_five_in_dim7_cap hCap hdim hB (fun j ↦ (x₄ j).2)
      hinj hcard with ⟨i₀, j₀, hij₀, h2₀, h3⟩ | ⟨i₀, j₀, k₀, ℓ₀, hij₀, hkℓ₀, hdisj, h2₀, h2₁, h3⟩
  · obtain ⟨a, σ, _, _, ha⟩ := match_template12_233333_perm hFB (hB.card_eq_dim_add_one hdim)
      hcard hij₀.ne h2₀ h3 htriple
    have hfit : FitsTemplate B C template12_233333 := fitsTemplate_iff.mpr ⟨hB, a, σ.trans x₄, ha⟩
    have hD₃ : ∀ D₃ ⊆ C \ B, D₃.card = 3 → (D₃.biUnion (basisSupport B)).card = 8 := by
      intro D₃ hD₃sub hD₃c
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hD₃c
      rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
        ← Finset.union_assoc]
      exact card_union_three_basisSupport_eq_eight hCap hdim hB
        (hD₃sub (by simp)) (hD₃sub (by simp)) (hD₃sub (by simp)) huv huw hvw
    exact Or.inl ⟨B, hasBasisExtendedType_of_fitsTemplate4 hfit 5 5 5 5 2 3 3 3 3 3
      (by decide) (by decide) (by decide), hD₃, hfit⟩
  · obtain ⟨a, σ, _, _, _, _, ha⟩ := match_template12_233332_perm hFB (hB.card_eq_dim_add_one hdim)
      hcard hij₀.ne hkℓ₀.ne hdisj h2₀ h2₁ h3
    have hfit : FitsTemplate B C template12_233332 := fitsTemplate_iff.mpr ⟨hB, a, σ.trans x₄, ha⟩
    exact Or.inr ⟨B, hasBasisExtendedType_of_fitsTemplate4 hfit 5 5 5 5 2 3 3 3 3 2
      (by decide) (by decide) (by decide), hfit⟩

/-- Unconditional sufficiency of `5-5-5-5-(2,3,3,3,3,2)`: any `7`-dimensional subset `C` with a
set basis `B` of extended type `5-5-5-5-(2,3,3,3,3,2)` fits `template12_233332` and is a
`12`-cap. -/
theorem fitsTemplate_and_isKCap_of_hasBasisExtendedType_233332 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7)
    (hext : HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 2]) :
    FitsTemplate B C template12_233332 ∧ IsKCap C 12 := by
  obtain ⟨hB, hB8, x, hFB, hs0, hs1, hs2, hs3, p01, p02, p03, p12, p13, p23⟩ :=
    unpack_hasBasisExtendedType_four_dim7 hdim hext
  have hcard : ∀ j : Fin 4, (basisSupport B (x j : AG2 n)).card = 5 := fun j ↦ by
    fin_cases j; exacts [hs0, hs1, hs2, hs3]
  obtain ⟨a, ha⟩ := match_template12_233332 hFB hB8 hcard p01 p02 p03 p12 p13 p23
  have hfit : FitsTemplate B C template12_233332 := fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩
  exact ⟨hfit, isKCap_iff.mpr ⟨isCap_of_fitsTemplate_isCapTemplate hfit
    isCapTemplate_template12_233332, (fitsTemplate_props hfit).2.1⟩⟩

/-- Guarded sufficiency of `5-5-5-5-(2,3,3,3,3,3)`: any `7`-dimensional subset `C` with a set
basis `B` of extended type `5-5-5-5-(2,3,3,3,3,3)` whose `3`-element dependent subsets each have
basis-support union of size `8` fits `template12_233333` and is a `12`-cap. -/
theorem fitsTemplate_and_isKCap_of_hasBasisExtendedType_233333 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7)
    (hext : HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 3])
    (hU3 : ∀ D₃ ⊆ C \ B, D₃.card = 3 → (D₃.biUnion (basisSupport B)).card = 8) :
    FitsTemplate B C template12_233333 ∧ IsKCap C 12 := by
  obtain ⟨hB, hB8, x, hFB, hs0, hs1, hs2, hs3, p01, p02, p03, p12, p13, p23⟩ :=
    unpack_hasBasisExtendedType_four_dim7 hdim hext
  have hcard : ∀ j : Fin 4, (basisSupport B (x j : AG2 n)).card = 5 := fun j ↦ by
    fin_cases j; exacts [hs0, hs1, hs2, hs3]
  have union_eq_8 (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (basisSupport B (x i : AG2 n) ∪ basisSupport B (x j : AG2 n) ∪
        basisSupport B (x k : AG2 n)).card = 8 := by
    let D₃ : Finset (AG2 n) := {(x i : AG2 n), (x j : AG2 n), (x k : AG2 n)}
    have hsub : D₃ ⊆ C \ B := fun z hz ↦ by
      simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (x _).2
    have hc3 : D₃.card = 3 := Finset.card_eq_three.mpr
      ⟨_, _, _, coe_ne_of_ne x hij, coe_ne_of_ne x hik, coe_ne_of_ne x hjk, rfl⟩
    have hbi := hU3 D₃ hsub hc3
    rwa [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
      ← Finset.union_assoc] at hbi
  obtain ⟨a, ha⟩ := match_template12_233333 hFB hB8 hcard p01 p02 p03 p12 p13 p23
    (union_eq_8 0 2 3 (by decide) (by decide) (by decide))
    (union_eq_8 1 2 3 (by decide) (by decide) (by decide))
  have hfit : FitsTemplate B C template12_233333 := fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩
  exact ⟨hfit, isKCap_iff.mpr ⟨isCap_of_fitsTemplate_isCapTemplate hfit
    isCapTemplate_template12_233333, (fitsTemplate_props hfit).2.1⟩⟩

/-- Repaired characterization of `7`-dimensional `12`-caps: a `7`-dimensional subset `C ⊆ AG2 n`
of cardinality `12` is a cap if and only if `C` possesses either a `5-5-5-5-(2,3,3,3,3,3)` basis
whose `3`-element dependent subsets cover all `8` basis elements or a `5-5-5-5-(2,3,3,3,3,2)`
basis (with permutation of dependent elements built into `HasBasisExtendedType`). -/
theorem isCap_iff_of_dim7_card_twelve {n : ℕ} {C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hcard : C.card = 12) :
    IsCap C ↔
      (∃ B, HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] ∧
          ∀ D₃ ⊆ C \ B, D₃.card = 3 → (D₃.biUnion (basisSupport B)).card = 8) ∨
        (∃ B, HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 2]) := by
  constructor
  · intro hCap
    rcases exists_basis_233333_or_233332_of_dim7_12cap (isKCap_iff.mpr ⟨hCap, hcard⟩) hdim with
      ⟨B, hext, hU3, _⟩ | ⟨B, hext, _⟩
    · exact Or.inl ⟨B, hext, hU3⟩
    · exact Or.inr ⟨B, hext⟩
  · rintro (⟨B, hext, hU3⟩ | ⟨B, hext⟩)
    · exact (isKCap_iff.mp
        (fitsTemplate_and_isKCap_of_hasBasisExtendedType_233333 hdim hext hU3).2).1
    · exact (isKCap_iff.mp
        (fitsTemplate_and_isKCap_of_hasBasisExtendedType_233332 hdim hext).2).1

/-- Concrete `12`-element subset of `AG2 7` realizing `badTemplate12_233333`, which has affine
dimension `7` and a `5-5-5-5-(2,3,3,3,3,3)` basis yet contains a quad. -/
@[expose] def counterexample12_233333 : Finset (AG2 7) :=
  realizeTemplate 7 (by decide) (by decide) badTemplate12_233333

/-- Unfolding equation for `counterexample12_233333`. -/
theorem counterexample12_233333_def :
    counterexample12_233333 =
      realizeTemplate 7 (by decide) (by decide) badTemplate12_233333 := rfl

/-- Verification that `counterexample12_233333` has cardinality `12`, affine dimension `7`, and
extended type `5-5-5-5-(2,3,3,3,3,3)` with respect to `stdAffineBasis 7 8`, yet fails `IsCap`. -/
theorem counterexample12_233333_props :
    counterexample12_233333.card = 12 ∧
      HasAffineDim counterexample12_233333 7 ∧
      HasBasisExtendedType (stdAffineBasis 7 8 (by decide) (by decide))
        counterexample12_233333 [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] ∧
      ¬IsCap counterexample12_233333 := by
  obtain ⟨hinj, hc5, h01, h02, h03, h12, h13, h23, hnotCapT⟩ := badTemplate12_233333_props
  have hodd : ∀ j, Odd (badTemplate12_233333 j).card := fun j ↦ by rw [hc5 j]; exact ⟨2, rfl⟩
  have h3 : ∀ j, 3 ≤ (badTemplate12_233333 j).card := fun j ↦ by rw [hc5 j]; decide
  have h5 : ∀ j, 5 ≤ (badTemplate12_233333 j).card := fun j ↦ by rw [hc5 j]
  have hfit : FitsTemplate (stdAffineBasis 7 8 (by decide) (by decide))
      counterexample12_233333 badTemplate12_233333 := by
    rw [counterexample12_233333_def]
    exact fitsTemplate_realizeTemplate (by decide) (by decide) hinj hodd h3
  obtain ⟨_, hcard, hdim, _⟩ := fitsTemplate_props hfit
  have hext := hasBasisExtendedType_of_fitsTemplate4 hfit 5 5 5 5 2 3 3 3 3 3
    ⟨hc5 0, hc5 1, hc5 2, hc5 3⟩ (by decide) ⟨h01, h02, h03, h12, h13, h23⟩
  have hnotCap := not_isCap_of_fitsTemplate_not_isCapTemplate hfit hinj
    (fun j ↦ ⟨hodd j, h5 j⟩) hnotCapT
  exact ⟨hcard, hdim, hext, hnotCap⟩

/-! ### Four-fold support intersection cardinalities -/

private theorem inter_four_perm_eq {α : Type*} [DecidableEq α] (F : Fin 4 → Finset α)
    (σ : Equiv.Perm (Fin 4)) :
    F (σ 0) ∩ F (σ 1) ∩ F (σ 2) ∩ F (σ 3) = F 0 ∩ F 1 ∩ F 2 ∩ F 3 := by
  ext z; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hall : ∀ j : Fin 4, z ∈ F (σ j) := fun j ↦ by fin_cases j <;> assumption
    have hm : ∀ k : Fin 4, z ∈ F k := fun k ↦ by simpa using hall (σ.symm k)
    exact ⟨⟨⟨hm 0, hm 1⟩, hm 2⟩, hm 3⟩
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hm : ∀ k : Fin 4, z ∈ F k := fun k ↦ by fin_cases k <;> assumption
    exact ⟨⟨⟨hm _, hm _⟩, hm _⟩, hm _⟩

/-- For four pairwise distinct support-`5` dependent elements `x : Fin 4 → AG2 n` in a
`7`-dimensional cap `C` with set basis `B`, if `{i₀, j₀}` is the unique unordered pair with
pairwise support intersection `2`, then the four-fold support intersection has cardinality `1`. -/
theorem card_inter_four_of_unique_pair_eq_two_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : Fin 4 → AG2 n} (hx : ∀ j, x j ∈ C \ B) (hinj : Function.Injective x)
    (hcard : ∀ j, (basisSupport B (x j)).card = 5)
    {i₀ j₀ : Fin 4} (hne : i₀ ≠ j₀)
    (hpair2 : (basisSupport B (x i₀) ∩ basisSupport B (x j₀)).card = 2)
    (hpair_ne2 : ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} →
      (basisSupport B (x i) ∩ basisSupport B (x j)).card ≠ 2) :
    (basisSupport B (x 0) ∩ basisSupport B (x 1) ∩ basisSupport B (x 2) ∩
      basisSupport B (x 3)).card = 1 := by
  let F : Fin 4 → Finset (AG2 n) := fun j ↦ basisSupport B (x j)
  have hFB : ∀ j, F j ⊆ B := fun j ↦ basisSupport_subset_of_mem_sdiff hB (hx j)
  have hpair3 : ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} →
      (F i ∩ F j).card = 3 := fun i j hij hset ↦
    (card_inter_basisSupport_eq_two_or_three hC hdim hB (hx i) (hx j) (hinj.ne hij)
      (hcard i) (hcard j)).resolve_left (hpair_ne2 i j hij hset)
  have htriple : ∀ i j k : Fin 4, i < j → j < k → (F i ∪ F j ∪ F k).card = 8 :=
    fun i j k hij hjk ↦ card_union_three_basisSupport_eq_eight hC hdim hB (hx i) (hx j) (hx k)
      (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne) (hinj.ne hjk.ne)
  obtain ⟨a, σ, _, _, ha⟩ := match_template12_233333_perm hFB (hB.card_eq_dim_add_one hdim)
    hcard hne hpair2 hpair3 htriple
  let emb : Fin 8 ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  change (F 0 ∩ F 1 ∩ F 2 ∩ F 3).card = 1
  rw [← inter_four_perm_eq F σ, ha 0, ha 1, ha 2, ha 3,
    ← Finset.map_inter, ← Finset.map_inter, ← Finset.map_inter, Finset.card_map]
  decide

/-- For four pairwise distinct support-`5` dependent elements `x : Fin 4 → AG2 n` in a
`7`-dimensional cap `C` with set basis `B`, if two disjoint unordered pairs `{i₀, j₀}` and
`{k₀, ℓ₀}` have pairwise support intersection `2`, then the four-fold support intersection has
cardinality `0`. -/
theorem card_inter_four_of_two_disjoint_pairs_eq_two_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : Fin 4 → AG2 n} (hx : ∀ j, x j ∈ C \ B) (hinj : Function.Injective x)
    (hcard : ∀ j, (basisSupport B (x j)).card = 5)
    {i₀ j₀ k₀ ℓ₀ : Fin 4} (hne₁ : i₀ ≠ j₀) (hne₂ : k₀ ≠ ℓ₀)
    (hdisj : Disjoint ({i₀, j₀} : Finset (Fin 4)) {k₀, ℓ₀})
    (hpair2₁ : (basisSupport B (x i₀) ∩ basisSupport B (x j₀)).card = 2)
    (hpair2₂ : (basisSupport B (x k₀) ∩ basisSupport B (x ℓ₀)).card = 2) :
    (basisSupport B (x 0) ∩ basisSupport B (x 1) ∩ basisSupport B (x 2) ∩
      basisSupport B (x 3)).card = 0 := by
  let F : Fin 4 → Finset (AG2 n) := fun j ↦ basisSupport B (x j)
  have hFB : ∀ j, F j ⊆ B := fun j ↦ basisSupport_subset_of_mem_sdiff hB (hx j)
  have hpair3 : ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} →
      ({i, j} : Finset (Fin 4)) ≠ {k₀, ℓ₀} → (F i ∩ F j).card = 3 := by
    intro i j hij hne_a hne_b
    refine (card_inter_basisSupport_eq_two_or_three hC hdim hB (hx i) (hx j) (hinj.ne hij)
      (hcard i) (hcard j)).resolve_left fun h2_ij ↦ ?_
    have hd₁ := (eq_or_disjoint_of_inter_eq_two_in_dim7_cap hC hdim hB hx hinj hcard
      hij hne₁ h2_ij hpair2₁).resolve_left hne_a
    have hd₂ := (eq_or_disjoint_of_inter_eq_two_in_dim7_cap hC hdim hB hx hinj hcard
      hij hne₂ h2_ij hpair2₂).resolve_left hne_b
    have hcard_u : (({i₀, j₀} ∪ {k₀, ℓ₀}) : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne₁, Finset.card_pair hne₂]
    have huniv : ({i₀, j₀} ∪ {k₀, ℓ₀} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard_u]; decide)
    have himem : i ∈ ({i₀, j₀} ∪ {k₀, ℓ₀} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp himem with hi₁ | hi₂
    · exact Finset.disjoint_left.mp hd₁ (Finset.mem_insert_self i {j}) hi₁
    · exact Finset.disjoint_left.mp hd₂ (Finset.mem_insert_self i {j}) hi₂
  obtain ⟨a, σ, _, _, _, _, ha⟩ := match_template12_233332_perm hFB (hB.card_eq_dim_add_one hdim)
    hcard hne₁ hne₂ hdisj hpair2₁ hpair2₂ hpair3
  let emb : Fin 8 ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  change (F 0 ∩ F 1 ∩ F 2 ∩ F 3).card = 0
  rw [← inter_four_perm_eq F σ, ha 0, ha 1, ha 2, ha 3,
    ← Finset.map_inter, ← Finset.map_inter, ← Finset.map_inter, Finset.card_map]
  decide

/-- Bundled four-fold support-intersection theorem for four pairwise distinct support-`5` dependent
elements in a `7`-dimensional cap `C`. -/
theorem card_inter_four_of_four_five_in_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : Fin 4 → AG2 n} (hx : ∀ j, x j ∈ C \ B) (hinj : Function.Injective x)
    (hcard : ∀ j, (basisSupport B (x j)).card = 5) :
    ((∃ i₀ j₀ : Fin 4, i₀ ≠ j₀ ∧
        (basisSupport B (x i₀) ∩ basisSupport B (x j₀)).card = 2 ∧
        ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} →
          (basisSupport B (x i) ∩ basisSupport B (x j)).card ≠ 2) →
      (basisSupport B (x 0) ∩ basisSupport B (x 1) ∩ basisSupport B (x 2) ∩
        basisSupport B (x 3)).card = 1) ∧
    ((∃ i₀ j₀ k₀ ℓ₀ : Fin 4, i₀ ≠ j₀ ∧ k₀ ≠ ℓ₀ ∧
        Disjoint ({i₀, j₀} : Finset (Fin 4)) {k₀, ℓ₀} ∧
        (basisSupport B (x i₀) ∩ basisSupport B (x j₀)).card = 2 ∧
        (basisSupport B (x k₀) ∩ basisSupport B (x ℓ₀)).card = 2) →
      (basisSupport B (x 0) ∩ basisSupport B (x 1) ∩ basisSupport B (x 2) ∩
        basisSupport B (x 3)).card = 0) :=
  ⟨fun ⟨_, _, hne, hp2, hne2⟩ ↦
      card_inter_four_of_unique_pair_eq_two_in_dim7_cap hC hdim hB hx hinj hcard hne hp2 hne2,
    fun ⟨_, _, _, _, hne₁, hne₂, hd, hp₁, hp₂⟩ ↦
      card_inter_four_of_two_disjoint_pairs_eq_two_in_dim7_cap hC hdim hB hx hinj hcard
        hne₁ hne₂ hd hp₁ hp₂⟩

/-! ### Incompleteness of $11$-caps -/

/-- Every `7`-dimensional `11`-cap `C` in `AG2 n` admits an element `p ∈ affineSpan (ZMod 2) C \ C`
such that `insert p C` is a `7`-dimensional `12`-cap possessing a basis of extended type
`5-5-5-5-(2,3,3,3,3,3)`. -/
theorem exists_dim7_12cap_superset_of_dim7_11cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 11) (hdim : HasAffineDim C 7) :
    ∃ p ∈ affineSpan (ZMod 2) (C : Set (AG2 n)),
      p ∉ C ∧ IsKCap (insert p C) 12 ∧ HasAffineDim (insert p C) 7 ∧
        ∃ B, HasBasisExtendedType B (insert p C) [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] := by
  obtain ⟨B, _, hfit⟩ := exists_hasBasisExtendedType_555_332_of_dim7_11cap hC hdim
  have hT' : IsCapTemplate (Fin.snoc template11_555_332 ({1, 2, 3, 5, 7} : Finset (Fin 8))) := by
    decide
  obtain ⟨p, hp_sp, hp_not, hfit', hcap'⟩ :=
    exists_cap_extension_in_affineSpan_of_fitsTemplate hfit hT'
  obtain ⟨_, hcard', hdim', _⟩ := fitsTemplate_props hfit'
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 1, 0, 3] (by decide)
  have hfit_perm := fitsTemplate_comp_perm4 hfit' σ
  have hext : HasBasisExtendedType B (insert p C) [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] :=
    hasBasisExtendedType_of_fitsTemplate4 hfit_perm 5 5 5 5 2 3 3 3 3 3
      (by decide) (by decide) (by decide)
  exact ⟨p, hp_sp, hp_not, isKCap_iff.mpr ⟨hcap', hcard'⟩, hdim', ⟨B, hext⟩⟩

/-- No `11`-cap in `AG2 n` is complete, for any ambient dimension `n`. -/
theorem not_isCompleteCap_of_isKCap_eleven {n : ℕ} {C : Finset (AG2 n)} (hC : IsKCap C 11) :
    ¬IsCompleteCap C := by
  obtain ⟨hcap, hcard⟩ := isKCap_iff.mp hC
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have h7 : 7 ≤ affineDim C := seven_le_affineDim_of_isCap_of_ten_le_card hcap (by omega)
  by_cases hdim7 : affineDim C = 7
  · intro hcomp
    obtain ⟨p, hp_sp, hp_not, hK12, _, _⟩ :=
      exists_dim7_12cap_superset_of_dim7_11cap hC (hasAffineDim_iff.mpr ⟨hne, hdim7⟩)
    exact (isCompleteCap_def C ▸ hcomp).2 p hp_sp hp_not (isKCap_iff.mp hK12).1
  · have h8 : 8 ≤ affineDim C := by omega
    have hpow : 2 ^ 8 ≤ 2 ^ affineDim C := Nat.pow_le_pow_right (by decide) h8
    have hqc : C.card + C.card.choose 3 = 176 := by rw [hcard]; decide
    exact not_isCompleteCap_of_card_firstQuadClosure_lt_two_pow hne (by omega)

/-! ### Reduction to `5-5-5-5-(2,3,3,3,3,3)` and uniqueness of $7$-dimensional $12$-caps -/

/-- Any subset `S` fitting `template12_233332` admits a single-element affine basis exchange
producing a set basis `B'` of extended type `5-5-5-5-(2,3,3,3,3,3)` fitting `template12_233333`. -/
theorem exists_basis_233333_of_fitsTemplate_233332 {n : ℕ} {B S : Finset (AG2 n)}
    (hfit : FitsTemplate B S template12_233332) :
    ∃ a ∈ B, ∃ y ∈ S \ B,
      HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] ∧
        FitsTemplate ((B \ {a}) ∪ {y}) S template12_233333 := by
  have hdim : HasAffineDim S 7 := (fitsTemplate_props hfit).2.2.1
  have hCap : IsCap S := isCap_of_fitsTemplate_isCapTemplate hfit isCapTemplate_template12_233332
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0, 3, 1, 2] (by decide)
  obtain ⟨a, haB, y, hyD, hfit₁⟩ := fitsTemplate_affineBasisExchange_fin4
    (fitsTemplate_comp_perm4 hfit σ₀) (i₀ := 4) (by decide) (by decide) (by decide) (by decide)
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![1, 3, 0, 2] (by decide)
  have hfit₂ := fitsTemplate_comp_perm4 hfit₁ σ₁
  have hext : HasBasisExtendedType ((B \ {a}) ∪ {y}) S [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] :=
    hasBasisExtendedType_of_fitsTemplate4 hfit₂ 5 5 5 5 2 3 3 3 3 3
      (by decide) (by decide) (by decide)
  have hB' : IsSetBasis ((B \ {a}) ∪ {y}) S := (fitsTemplate_iff.mp hfit₂).1
  have hU3 : ∀ D₃ ⊆ S \ ((B \ {a}) ∪ {y}), D₃.card = 3 →
      (D₃.biUnion (basisSupport ((B \ {a}) ∪ {y}))).card = 8 := by
    intro D₃ hsub hc3
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hc3
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
      ← Finset.union_assoc]
    exact card_union_three_basisSupport_eq_eight hCap hdim hB'
      (hsub (by simp)) (hsub (by simp)) (hsub (by simp)) huv huw hvw
  exact ⟨a, haB, y, hyD, hext,
    (fitsTemplate_and_isKCap_of_hasBasisExtendedType_233333 hdim hext hU3).1⟩

/-- Every `7`-dimensional `12`-cap `C` in `AG2 n` has a set basis of extended type
`5-5-5-5-(2,3,3,3,3,3)` fitting `template12_233333`. -/
theorem exists_hasBasisExtendedType_233333_of_dim7_12cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 12) (hdim : HasAffineDim C 7) :
    ∃ B, HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] ∧
      FitsTemplate B C template12_233333 := by
  rcases exists_basis_233333_or_233332_of_dim7_12cap hC hdim with
    ⟨B, hext, _, hfit⟩ | ⟨B, _, hfit⟩
  · exact ⟨B, hext, hfit⟩
  · obtain ⟨a, _, y, _, hext', hfit'⟩ := exists_basis_233333_of_fitsTemplate_233332 hfit
    exact ⟨(B \ {a}) ∪ {y}, hext', hfit'⟩

/-- Any two `7`-dimensional `12`-caps in `AG2 n` are affinely equivalent. -/
theorem affinelyEquivalent_of_dim7_12cap {n : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (hC₁ : IsKCap C₁ 12) (hdim₁ : HasAffineDim C₁ 7)
    (hC₂ : IsKCap C₂ 12) (hdim₂ : HasAffineDim C₂ 7) :
    AffinelyEquivalent C₁ C₂ := by
  obtain ⟨_, _, hfit₁⟩ := exists_hasBasisExtendedType_233333_of_dim7_12cap hC₁ hdim₁
  obtain ⟨_, _, hfit₂⟩ := exists_hasBasisExtendedType_233333_of_dim7_12cap hC₂ hdim₂
  exact affinelyEquivalent_of_fitsTemplate hfit₁ hfit₂

/-- Unconditional single-type characterization: a `7`-dimensional subset `C ⊆ AG2 n` of
cardinality `12` is a cap if and only if `C` possesses a basis of extended type
`5-5-5-5-(2,3,3,3,3,2)`. -/
theorem isCap_iff_exists_basis_233332 {n : ℕ} {C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hcard : C.card = 12) :
    IsCap C ↔ ∃ B, HasBasisExtendedType B C [5, 5, 5, 5] [2, 3, 3, 3, 3, 2] := by
  refine ⟨fun hCap ↦ ?_, fun ⟨_, hext⟩ ↦
    (isKCap_iff.mp (fitsTemplate_and_isKCap_of_hasBasisExtendedType_233332 hdim hext).2).1⟩
  have hn : 7 ≤ n := by
    have := affineDim_le_ambient C; rw [(hasAffineDim_iff.mp hdim).2] at this; exact this
  have hT := isCapTemplate_template12_233332
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def template12_233332).mp hT
  have hfit₀ := fitsTemplate_realizeTemplate (n := n) (b := 8) (by omega) (by omega)
    hinj (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hc₀, hd₀, _⟩ := fitsTemplate_props hfit₀
  have hext₀ : HasBasisExtendedType (stdAffineBasis n 8 (by omega) (by omega))
      (realizeTemplate n (by omega) (by omega) template12_233332)
      [5, 5, 5, 5] [2, 3, 3, 3, 3, 2] :=
    hasBasisExtendedType_of_fitsTemplate4 hfit₀ 5 5 5 5 2 3 3 3 3 2
      (by decide) (by decide) (by decide)
  have heq := affinelyEquivalent_of_dim7_12cap
    (isKCap_iff.mpr ⟨realizeTemplate_isCap (by omega) (by omega) hT, hc₀⟩) hd₀
    (isKCap_iff.mpr ⟨hCap, hcard⟩) hdim
  obtain ⟨e, he⟩ := affinelyEquivalent_def _ C ▸ heq
  rw [← he]
  exact ⟨_, hext₀.image_affineEquiv e⟩

/-- Canonical `12`-cap representative in `AG2 7` realizing `template12_233333`. -/
@[expose] def rep12_233333 : Finset (AG2 7) :=
  realizeTemplate 7 (by decide) (by decide) template12_233333

/-- Unfolding equation for `rep12_233333`. -/
theorem rep12_233333_def :
    rep12_233333 = realizeTemplate 7 (by decide) (by decide) template12_233333 := rfl

/-- Verification that `rep12_233333` is a `7`-dimensional `12`-cap in `AG2 7` with standard basis
of extended type `5-5-5-5-(2,3,3,3,3,3)` and also admitting a basis of extended type
`5-5-5-5-(2,3,3,3,3,2)`. -/
theorem rep12_233333_props :
    IsKCap rep12_233333 12 ∧ HasAffineDim rep12_233333 7 ∧
      HasBasisExtendedType (stdAffineBasis 7 8 (by decide) (by decide))
        rep12_233333 [5, 5, 5, 5] [2, 3, 3, 3, 3, 3] ∧
      ∃ B, HasBasisExtendedType B rep12_233333 [5, 5, 5, 5] [2, 3, 3, 3, 3, 2] := by
  have hT := isCapTemplate_template12_233333
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def template12_233333).mp hT
  have hfit : FitsTemplate (stdAffineBasis 7 8 (by decide) (by decide))
      rep12_233333 template12_233333 := by
    rw [rep12_233333_def]
    exact fitsTemplate_realizeTemplate (by decide) (by decide) hinj
      (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hcard, hdim, _⟩ := fitsTemplate_props hfit
  have hCap : IsCap rep12_233333 := by
    rw [rep12_233333_def]; exact realizeTemplate_isCap (by decide) (by decide) hT
  exact ⟨isKCap_iff.mpr ⟨hCap, hcard⟩, hdim,
    hasBasisExtendedType_of_fitsTemplate4 hfit 5 5 5 5 2 3 3 3 3 3
      (by decide) (by decide) (by decide),
    (isCap_iff_exists_basis_233332 hdim hcard).mp hCap⟩

/-- For `7 ≤ n`, the `7`-dimensional `12`-caps in `AG2 n` form a single affine equivalence
class. -/
theorem natCard_quotient_dim7_12caps {n : ℕ} (hn : 7 ≤ n) :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 n) ↦ IsKCap C 12 ∧ HasAffineDim C 7))) = 1 := by
  have hT := isCapTemplate_template12_233333
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def template12_233333).mp hT
  have hfit₀ := fitsTemplate_realizeTemplate (n := n) (b := 8) (by omega) (by omega)
    hinj (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hc₀, hd₀, _⟩ := fitsTemplate_props hfit₀
  exact natCard_quotient_capClass_eq_one
    ⟨realizeTemplate n (by omega) (by omega) template12_233333,
      isKCap_iff.mpr ⟨realizeTemplate_isCap (by omega) (by omega) hT, hc₀⟩, hd₀⟩
    fun _ _ h₁ h₂ ↦ affinelyEquivalent_of_dim7_12cap h₁.1 h₁.2 h₂.1 h₂.2

/-- Any two `12`-caps in `AG2 7` are affinely equivalent. -/
theorem affinelyEquivalent_of_12cap_ag2_7 {C₁ C₂ : Finset (AG2 7)}
    (hC₁ : IsKCap C₁ 12) (hC₂ : IsKCap C₂ 12) :
    AffinelyEquivalent C₁ C₂ := by
  obtain ⟨hc₁, h12₁⟩ := isKCap_iff.mp hC₁
  obtain ⟨hc₂, h12₂⟩ := isKCap_iff.mp hC₂
  exact affinelyEquivalent_of_dim7_12cap hC₁
    (hasAffineDim_seven_of_isCap_ag2_7 hc₁ (by omega)) hC₂
    (hasAffineDim_seven_of_isCap_ag2_7 hc₂ (by omega))

/-- In `AG2 7`, all `12`-caps form a single affine equivalence class. -/
theorem natCard_quotient_12caps_ag2_7 :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 7) ↦ IsKCap C 12))) = 1 :=
  natCard_quotient_capClass_eq_one ⟨rep12_233333, rep12_233333_props.1⟩
    fun _ _ h₁ h₂ ↦ affinelyEquivalent_of_12cap_ag2_7 h₁ h₂

end Papers.arxiv_2501_11173
