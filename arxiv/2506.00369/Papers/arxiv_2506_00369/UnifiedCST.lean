module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pintu Debnath, Sayan Goswami, Chunlin Liu, "The Interplay between Additive and Multiplicative
Central Sets Theorems", arXiv:2506.00369, https://arxiv.org/abs/2506.00369. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.StrongerTheorem
public import Papers.arxiv_2506_00369.MinimalIdempotents

import Mathlib.Data.Finset.Max

/-!
# Unified Central Sets Theorem (`arXiv:2506.00369`)

This module formalizes Theorems 1.1, 1.2, and 1.3 from Sections 1 and 3 of Pintu Debnath, Sayan
Goswami, and
Chunlin Liu, *The Interplay between Additive and Multiplicative Central Sets Theorems*
(`arXiv:2506.00369`):

1. **Historical Central Sets Theorems (`Theorems 1.1–1.2`)**:
   - `Papers.arxiv_2506_00369.centralSetsTheorem_pnat` (Theorem 1.1):
     Furstenberg's Central Sets Theorem on $(\mathbb{N}_+, +)$.
   - `Papers.arxiv_2506_00369.strongerCentralSetsTheorem` (Theorem 1.2):
     De--Hindman--Strauss's Stronger Central Sets Theorem for arbitrary commutative additive
     semigroups $(S, +)$.
2. **Unified Central Sets Theorem (`Theorem 1.3`)**:
   - `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_of_mem_inter`: for any $p \in
     \overline{E(K(\beta \mathbb{N}_+, +))} \cap E(K(\beta \mathbb{N}_+, \cdot))$ and any
     $A \in p$, there exist $\alpha, \beta : \mathcal{P}_f({}^{\mathbb{N}_+}\mathbb{N}_+) \to
     \mathbb{N}_+$ and $H : \mathcal{P}_f({}^{\mathbb{N}_+}\mathbb{N}_+) \to
     \mathcal{P}_f(\mathbb{N}_+)$ taking nonempty finite blocks such that `(1)`
     $\max H(F) < \min H(G)$ for nonempty $F \subsetneq G$, `(2a)` all iterated additive block
     sums $\sum_{i=1}^m (\alpha(G_i) + \sum_{t \in H(G_i)} f_i(t))$ lie in $A$, `(2b)` all
     iterated multiplicative block products $\prod_{i=1}^m (\beta(G_i) \cdot \prod_{t \in H(G_i)}
     f_i(t))$ lie in $A$, and `(2c)` for every $1 \le N \le m$, the mixed product
     $\bigl(\sum_{i=1}^N (\alpha(G_i) + \sum_{t \in H(G_i)} f_i(t))\bigr) \cdot
     \bigl(\prod_{i=N+1}^m (\beta(G_i) \cdot \prod_{t \in H(G_i)} f_i(t))\bigr)$ lies in $A$.
   - `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem` (`[Finite C] (χ : ℕ+ → C)`) and
     `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_fin` (`(r : ℕ+) (χ : ℕ+ → Fin r)`):
     every finite coloring of $\mathbb{N}_+$ admits a color class $A$ satisfying `(1)`, `(2a)`,
     `(2b)`, and `(2c)` for all $1 \le N \le m$.
   - `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_witness`: concrete witness on the
     nontrivial 2-coloring of $\mathbb{N}_+$.

## Main declarations

- `Papers.arxiv_2506_00369.centralSetsTheorem_pnat`
- `Papers.arxiv_2506_00369.strongerCentralSetsTheorem`
- `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_of_mem_inter`
- `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem`
- `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_fin`
- `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_witness`

## Source correspondence

- `CST_Add_Mul.tex`:
  - Theorem 1.1 (`\label{cst}`, lines 94–108):
    `Papers.arxiv_2506_00369.centralSetsTheorem_pnat`.
  - Theorem 1.2 (`\label{gcst}`, lines 118–141):
    `Papers.arxiv_2506_00369.strongerCentralSetsTheorem`.
  - Theorem 1.3 (`\label{central commutative}`, lines 152–186 and proof lines 351–550):
    `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_of_mem_inter`,
    `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem`,
    `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_fin`,
    `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_witness`.

## Formalization Notes

See `README.md#formalization-notes` for paper-level errata (Section 2.1 `Example 1(2)`).
Theorem 1.3 uses $\mathbb{N} = \mathbb{N}_+$ (`line 86`), so `N ≤ m` means $1 \le N \le m$ with
empty product $\prod_{i=m+1}^m (\cdots) = 1$ at $N = m$.
-/

@[expose] public section

namespace Papers.arxiv_2506_00369

open Filter Hindman Set Topology
open PaperLib (PartialSemigroup)
open scoped PaperLib.UltrafilterSemigroup Hindman.UltrafilterPartialSemigroup

/-! ### 1. Historical Central Sets Theorems (`Theorems 1.1–1.2`) -/

section HistoricalTheorems

/-- **Central Sets Theorem** (`Theorem 1.1`, Furstenberg): for any central subset `A ⊆ ℕ+` and
`l : ℕ+` sequences `x : Fin l → ℕ+ → ℕ+`, there exist `b : ℕ+ → ℕ+` and nonempty finite blocks
`K : ℕ+ → Finset ℕ+` with `max (K m) < min (K (m + 1))` such that all nonempty finite sums
`∑ m ∈ H, (b m + ∑ t ∈ K m, x i t)` lie in `A`. -/
theorem centralSetsTheorem_pnat {A : Set ℕ+} (hA : Set.IsAddCentralSet A)
    (l : ℕ+) (x : Fin l → ℕ+ → ℕ+) :
    ∃ (b : ℕ+ → ℕ+) (K : ℕ+ → Finset ℕ+) (hKne : ∀ m : ℕ+, (K m).Nonempty),
      (∀ m : ℕ+, (K m).max' (hKne m) < (K (m + 1)).min' (hKne (m + 1))) ∧
      (∀ (i : Fin l) (H : Finset ℕ+) (hH : H.Nonempty),
        Finset.sortedAddSemigroupSum H hH
          (fun m ↦ b m + Finset.sortedAddSemigroupSum (K m) (hKne m) (x i)) ∈ A) :=
  hA.exists_centralSetsTheorem_pnat l x

/-- **Stronger Central Sets Theorem** (`Theorem 1.2`, De--Hindman--Strauss): for any commutative
additive semigroup `(S, +)` and central set `C ⊆ S`, there exist `α : Finset (ℕ+ → S) → S` and
`H : Finset (ℕ+ → S) → Finset ℕ+` taking nonempty finite blocks such that `max (H F) < min (H G)`
for nonempty `F ⊂ G`, and every strictly increasing chain `G₁ ⊂ … ⊂ Gₘ` with `fᵢ ∈ Gᵢ` satisfies
`∑ i, (α (Gᵢ) + ∑ t ∈ H (Gᵢ), fᵢ t) ∈ C`. -/
theorem strongerCentralSetsTheorem {S : Type*} [AddCommSemigroup S] {C : Set S}
    (hC : Set.IsAddCentralSet C) :
    ∃ (α : Finset (ℕ+ → S) → S) (H : Finset (ℕ+ → S) → Finset ℕ+)
      (hHne : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H F).Nonempty),
      (∀ {F G : Finset (ℕ+ → S)} (hF : F.Nonempty) (hG : G.Nonempty), F ⊂ G →
        (H F).max' (hHne F hF) < (H G).min' (hHne G hG)) ∧
      (∀ (m : ℕ+) (G : Fin m → Finset (ℕ+ → S)) (hGne : ∀ i, (G i).Nonempty),
        StrictMono G → ∀ (f : Fin m → ℕ+ → S), (∀ i, f i ∈ G i) →
        Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ C) :=
  hC.exists_stronger

end HistoricalTheorems

/-! ### 2. Unified Central Sets Theorem (`Theorem 1.3`) -/

section UnifiedCST

@[to_additive]
private lemma sortedSemigroupProd_congr_aux {S ι : Type*} [Semigroup S] [LinearOrder ι]
    (K : Finset ι) (hK : K.Nonempty) {f g : ι → S} (hfg : ∀ x ∈ K, f x = g x) :
    Finset.sortedSemigroupProd K hK f = Finset.sortedSemigroupProd K hK g := by
  classical
  have hrec : ∀ n : ℕ, ∀ K : Finset ι, K.card = n → (hK : K.Nonempty) →
      (∀ x ∈ K, f x = g x) →
      Finset.sortedSemigroupProd K hK f = Finset.sortedSemigroupProd K hK g := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hK hfg
      rcases eq_or_ne K.card 1 with h1 | hne1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        simpa [Finset.sortedSemigroupProd_singleton] using hfg x (Finset.mem_singleton_self x)
      · have hx : K.min' hK ∈ K := Finset.min'_mem K hK
        let x := K.min' hK; let K' := K.erase x
        have hK'_ne : K'.Nonempty := by
          by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
          exact hne1 (by rw [← Finset.insert_erase hx]; change (insert x K').card = 1; simp [hmt])
        have hlt : ∀ a ∈ ({x} : Finset ι), ∀ b ∈ K', a < b := by
          intro a ha b hb; rw [Finset.mem_singleton] at ha; subst ha
          exact lt_of_le_of_ne (Finset.min'_le K b (Finset.erase_subset _ _ hb))
            (Finset.ne_of_mem_erase hb).symm
        have hU : ({x} : Finset ι) ∪ K' = K := by
          ext y; simp only [K', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          refine ⟨?_, fun hy ↦ ?_⟩
          · rintro (rfl | ⟨_, hy⟩)
            · exact hx
            · exact hy
          · by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨hyx, hy⟩
        have hf := Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty x) hK'_ne hlt f
        have hg := Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty x) hK'_ne hlt g
        simp only [hU, Finset.sortedSemigroupProd_singleton] at hf hg
        rw [hf, hg, hfg x hx, ih _ (hcard ▸ Finset.card_erase_lt_of_mem hx) _ rfl hK'_ne
          fun y hy ↦ hfg y (Finset.erase_subset _ _ hy)]
  exact hrec K.card K rfl hK hfg

@[to_additive]
private lemma sortedSemigroupProd_image_orderEmbedding {S ι₁ ι₂ : Type*} [Semigroup S]
    [LinearOrder ι₁] [LinearOrder ι₂] [DecidableEq ι₂] (e : ι₁ ↪o ι₂) (K : Finset ι₁)
    (hK : K.Nonempty) (g : ι₂ → S) :
    Finset.sortedSemigroupProd (K.image e) (hK.image e) g =
      Finset.sortedSemigroupProd K hK (g ∘ e) := by
  classical
  have hrec : ∀ n : ℕ, ∀ K : Finset ι₁, K.card = n → (hK : K.Nonempty) →
      Finset.sortedSemigroupProd (K.image e) (hK.image e) g =
        Finset.sortedSemigroupProd K hK (g ∘ e) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hK
      rcases eq_or_ne K.card 1 with h1 | hne1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        simp only [Finset.image_singleton, Finset.sortedSemigroupProd_singleton]
        rfl
      · let x := K.min' hK; let K' := K.erase x
        have hx : x ∈ K := Finset.min'_mem K hK
        have hK'_ne : K'.Nonempty := by
          by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
          exact hne1 (by rw [← Finset.insert_erase hx]; change (insert x K').card = 1; simp [hmt])
        have hlt : ∀ a ∈ ({x} : Finset ι₁), ∀ b ∈ K', a < b := fun a ha b hb ↦ by
          rw [Finset.mem_singleton] at ha; subst ha
          exact lt_of_le_of_ne (Finset.min'_le K b (Finset.erase_subset _ _ hb))
            (Finset.ne_of_mem_erase hb).symm
        have hlt_e : ∀ a ∈ ({e x} : Finset ι₂), ∀ b ∈ K'.image e, a < b := fun a ha b hb ↦ by
          rw [Finset.mem_singleton] at ha; subst ha
          obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
          exact e.lt_iff_lt.mpr (hlt x (Finset.mem_singleton_self x) b₀ hb₀)
        have hU : ({x} : Finset ι₁) ∪ K' = K := by
          ext y; simp only [K', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hx) (fun h ↦ h.2), fun hy ↦ ?_⟩
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hyx, hy⟩
        have hUe : ({e x} : Finset ι₂) ∪ K'.image e = K.image e := by
          rw [← Finset.image_singleton (f := e), ← Finset.image_union, hU]
        have h1 := Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty x)
          hK'_ne hlt (g ∘ e)
        have h2 := Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty (e x))
          (hK'_ne.image e) hlt_e g
        simp only [hU, hUe, Finset.sortedSemigroupProd_singleton, Function.comp_apply] at h1 h2
        rw [h1, h2, ih _ (hcard ▸ Finset.card_erase_lt_of_mem hx) _ rfl hK'_ne]
  exact hrec K.card K rfl hK

@[to_additive]
private lemma sortedSemigroupProd_congr_set {S ι : Type*} [Semigroup S] [LinearOrder ι]
    {K₁ K₂ : Finset ι} (heq : K₁ = K₂) (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) (f : ι → S) :
    Finset.sortedSemigroupProd K₁ h₁ f = Finset.sortedSemigroupProd K₂ h₂ f := by
  subst heq; rfl

private lemma max'_congr_set {ι : Type*} [LinearOrder ι] {K₁ K₂ : Finset ι} (heq : K₁ = K₂)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : K₁.max' h₁ = K₂.max' h₂ := by
  subst heq; rfl

private lemma min'_congr_set {ι : Type*} [LinearOrder ι] {K₁ K₂ : Finset ι} (heq : K₁ = K₂)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : K₁.min' h₁ = K₂.min' h₂ := by
  subst heq; rfl

private noncomputable def pickUnifiedBlock {Astar Astarstar : Set ℕ+}
    {q : Ultrafilter ℕ+} (hq : AddSemigroup.IsMinimalIdempotentElem q)
    (hAssq : Astarstar ∈ q)
    {p : Ultrafilter ℕ+} (hp : p ∈ mulMinimalIdempotents) (hAsp : Astar ∈ p)
    (M1 M2 M3 : Finset ℕ+)
    (hM1 : ∀ x ∈ M1, x ∈ Astarstar) (hM2 : ∀ x ∈ M2, x ∈ Astar) (hM3 : ∀ x ∈ M3, x ∈ Astar)
    (hM1_sub : Astarstar ⊆ Astar)
    (hadd_star : ∀ x ∈ Astarstar, Set.leftAddPreimageSet x Astarstar ∈ q)
    (hmul_star : ∀ x ∈ Astar, Set.leftPreimageSet x Astar ∈ p)
    (F : Finset (ℕ+ → ℕ+)) (maxPrev : ℕ+) :
    {tr : ℕ+ × ℕ+ × Finset ℕ+ // ∃ hL : tr.2.2.Nonempty, maxPrev < tr.2.2.min' hL ∧
      (∀ f ∈ F, tr.1 + Finset.sortedAddSemigroupSum tr.2.2 hL f ∈ Astarstar) ∧
      (∀ f ∈ F, tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f ∈ Astar) ∧
      (∀ x ∈ M1, ∀ f ∈ F,
        x + (tr.1 + Finset.sortedAddSemigroupSum tr.2.2 hL f) ∈ Astarstar) ∧
      (∀ x ∈ M1, ∀ f ∈ F,
        x * (tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f) ∈ Astar) ∧
      (∀ y ∈ M2, ∀ f ∈ F,
        y * (tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f) ∈ Astar) ∧
      (∀ z ∈ M3, ∀ f ∈ F,
        z * (tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f) ∈ Astar)} := by
  classical
  let B₁ : Set ℕ+ := Astarstar ∩ ⋂ x ∈ M1, Set.leftAddPreimageSet x Astarstar
  let C₁ : Set ℕ+ := Astar ∩
    (⋂ x ∈ M1, Set.leftPreimageSet x Astar) ∩
    (⋂ y ∈ M2, Set.leftPreimageSet y Astar) ∩
    (⋂ z ∈ M3, Set.leftPreimageSet z Astar)
  have hB₁_mem : B₁ ∈ q := Filter.inter_mem hAssq
    ((Filter.biInter_finset_mem M1).mpr fun x hx ↦ hadd_star x (hM1 x hx))
  have hC₁_mem : C₁ ∈ p := Filter.inter_mem
    (Filter.inter_mem
      (Filter.inter_mem hAsp
        ((Filter.biInter_finset_mem M1).mpr fun x hx ↦ hmul_star x (hM1_sub (hM1 x hx))))
      ((Filter.biInter_finset_mem M2).mpr fun y hy ↦ hmul_star y (hM2 y hy)))
    ((Filter.biInter_finset_mem M3).mpr fun z hz ↦ hmul_star z (hM3 z hz))
  have hqK : q ∈ AddSemigroup.minimalIdeal (Ultrafilter ℕ+) :=
    (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq).1
  have hpK : p ∈ Semigroup.minimalIdeal (Ultrafilter ℕ+) :=
    (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp).1
  have hB₁_ps : Set.IsAddPiecewiseSyndeticSet B₁ :=
    Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨q, hqK, hB₁_mem⟩
  have hC₁_ps : Set.IsPiecewiseSyndeticSet C₁ :=
    Set.isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨p, hpK, hC₁_mem⟩
  let hex := UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet Hindman.BlockSeq
  let r := hex.choose
  have hr_delta : r ∈ Hindman.deltaSet Hindman.BlockSeq := hex.choose_spec.1
  have hr_idem : PartialSemigroup.pmul r r = some r := hex.choose_spec.2
  have hinter :
      (Hindman.blockAddEvalSet B₁ F ∩ Hindman.blockEvalSet C₁ F ∩
        {bs : Hindman.BlockSeq | maxPrev < bs.minElem}) ∈ r :=
    Filter.inter_mem
      (Filter.inter_mem
        (Hindman.blockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet hB₁_ps F hr_idem)
        (Hindman.blockEvalSet_mem_of_isPiecewiseSyndeticSet hC₁_ps F hr_idem))
      (Hindman.BlockSeq.mem_deltaSet_iff_forall_minElem_gt.mp hr_delta maxPrev)
  let bs : Hindman.BlockSeq := (Ultrafilter.nonempty_of_mem hinter).some
  have hbs := (Ultrafilter.nonempty_of_mem hinter).some_mem
  let a := Classical.choose hbs.1.1
  have ha := Classical.choose_spec hbs.1.1
  let b := Classical.choose hbs.1.2
  have hb := Classical.choose_spec hbs.1.2
  let c₁ := Hindman.blockCoeffSum bs.blocks a
  let c₂ := Hindman.blockCoeffProd bs.blocks b
  let L := bs.unionFinset
  have hL : L.Nonempty := bs.unionFinset_nonempty
  refine ⟨(c₁, c₂, L), hL, bs.minElem_unionFinset.symm ▸ hbs.2,
    fun f hf ↦ ?_, fun f hf ↦ ?_, fun x hx f hf ↦ ?_, fun x hx f hf ↦ ?_,
    fun y hy f hf ↦ ?_, fun z hz f hf ↦ ?_⟩
  · change c₁ + Finset.sortedAddSemigroupSum L hL f ∈ Astarstar
    rw [← Hindman.blockSeqAddEval_eq_blockCoeffSum_add bs a f]; exact (ha f hf).1
  · change c₂ * Finset.sortedSemigroupProd L hL f ∈ Astar
    rw [← Hindman.blockSeqEval_eq_blockCoeffProd_mul bs b f]; exact (hb f hf).1.1.1
  · have hpre := Set.mem_iInter₂.mp (ha f hf).2 x hx
    rw [Set.mem_leftAddPreimageSet_iff] at hpre
    change x + (c₁ + Finset.sortedAddSemigroupSum L hL f) ∈ Astarstar
    rwa [← Hindman.blockSeqAddEval_eq_blockCoeffSum_add bs a f]
  · have hpre := Set.mem_iInter₂.mp (hb f hf).1.1.2 x hx
    rw [Set.mem_leftPreimageSet_iff] at hpre
    change x * (c₂ * Finset.sortedSemigroupProd L hL f) ∈ Astar
    rwa [← Hindman.blockSeqEval_eq_blockCoeffProd_mul bs b f]
  · have hpre := Set.mem_iInter₂.mp (hb f hf).1.2 y hy
    rw [Set.mem_leftPreimageSet_iff] at hpre
    change y * (c₂ * Finset.sortedSemigroupProd L hL f) ∈ Astar
    rwa [← Hindman.blockSeqEval_eq_blockCoeffProd_mul bs b f]
  · have hpre := Set.mem_iInter₂.mp (hb f hf).2 z hz
    rw [Set.mem_leftPreimageSet_iff] at hpre
    change z * (c₂ * Finset.sortedSemigroupProd L hL f) ∈ Astar
    rwa [← Hindman.blockSeqEval_eq_blockCoeffProd_mul bs b f]

private def addTerm (α : Finset (ℕ+ → ℕ+) → ℕ+) (H : Finset (ℕ+ → ℕ+) → Finset ℕ+)
    (hHne : ∀ F, (H F).Nonempty) (G : Finset (ℕ+ → ℕ+)) (f : ℕ+ → ℕ+) : ℕ+ :=
  α G + Finset.sortedAddSemigroupSum (H G) (hHne G) f

private def mulTerm (β : Finset (ℕ+ → ℕ+) → ℕ+) (H : Finset (ℕ+ → ℕ+) → Finset ℕ+)
    (hHne : ∀ F, (H F).Nonempty) (G : Finset (ℕ+ → ℕ+)) (f : ℕ+ → ℕ+) : ℕ+ :=
  β G * Finset.sortedSemigroupProd (H G) (hHne G) f

private def prodFin {S : Type*} [Semigroup S] (k : ℕ) (g : Fin (k + 1) → S) : S :=
  Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty g

private def sumFin {S : Type*} [AddSemigroup S] (k : ℕ) (g : Fin (k + 1) → S) : S :=
  Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty g

private def mixedProdFin (k N : ℕ) (s : Fin (k + 1) → ℕ+) (m : Fin (k + 1) → ℕ+) : ℕ+ :=
  ⟨∑ i : Fin (k + 1), if i.1 ≤ N then (s i : ℕ) else 0,
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_univ _, by simp⟩⟩ *
    ∏ i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ N < j.1), m i

private lemma sumFin_castSucc {S : Type*} [AddSemigroup S] (k : ℕ) (g : Fin (k + 2) → S) :
    sumFin (k + 1) g = sumFin k (g ∘ Fin.castSucc) + g (Fin.last (k + 1)) := by
  let e : Fin (k + 1) ↪o Fin (k + 2) :=
    ⟨Fin.castSuccEmb, fun {_ _} ↦ Fin.castSucc_le_castSucc_iff⟩
  have hlt : ∀ a ∈ (Finset.univ : Finset (Fin (k + 1))).image e,
      ∀ b ∈ ({Fin.last (k + 1)} : Finset (Fin (k + 2))), a < b := by
    intro a ha b hb; rw [Finset.mem_singleton] at hb; subst hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact Fin.castSucc_lt_last i
  have hU : (Finset.univ : Finset (Fin (k + 1))).image e ∪ {Fin.last (k + 1)} =
      Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine iff_true_intro ?_
    rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hlt'
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨i.1, hlt'⟩, rfl⟩
  have h := Finset.sortedAddSemigroupSum_union_of_lt
    ((Finset.univ_nonempty (α := Fin (k + 1))).image e)
    (Finset.singleton_nonempty (Fin.last (k + 1))) hlt g
  simp only [hU, Finset.sortedAddSemigroupSum_singleton] at h
  change Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty g = _
  rw [h]; congr 1
  exact sortedAddSemigroupSum_image_orderEmbedding e Finset.univ Finset.univ_nonempty g

private lemma prodFin_castSucc {S : Type*} [Semigroup S] (k : ℕ) (g : Fin (k + 2) → S) :
    prodFin (k + 1) g = prodFin k (g ∘ Fin.castSucc) * g (Fin.last (k + 1)) := by
  let e : Fin (k + 1) ↪o Fin (k + 2) :=
    ⟨Fin.castSuccEmb, fun {_ _} ↦ Fin.castSucc_le_castSucc_iff⟩
  have hlt : ∀ a ∈ (Finset.univ : Finset (Fin (k + 1))).image e,
      ∀ b ∈ ({Fin.last (k + 1)} : Finset (Fin (k + 2))), a < b := by
    intro a ha b hb; rw [Finset.mem_singleton] at hb; subst hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact Fin.castSucc_lt_last i
  have hU : (Finset.univ : Finset (Fin (k + 1))).image e ∪ {Fin.last (k + 1)} =
      Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine iff_true_intro ?_
    rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hlt'
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨i.1, hlt'⟩, rfl⟩
  have h := Finset.sortedSemigroupProd_union_of_lt
    ((Finset.univ_nonempty (α := Fin (k + 1))).image e)
    (Finset.singleton_nonempty (Fin.last (k + 1))) hlt g
  simp only [hU, Finset.sortedSemigroupProd_singleton] at h
  change Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty g = _
  rw [h]; congr 1
  exact sortedSemigroupProd_image_orderEmbedding e Finset.univ Finset.univ_nonempty g

private lemma prod_filter_gt_castSucc {k N : ℕ} (hN : N ≤ k) (m : Fin (k + 2) → ℕ+) :
    (∏ i ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ N < j.1), m i) =
      (∏ i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ N < j.1), m i.castSucc) *
        m (Fin.last (k + 1)) := by
  have hpart : Finset.univ.filter (fun j : Fin (k + 2) ↦ N < j.1) =
      insert (Fin.last (k + 1))
        ((Finset.univ.filter (fun j : Fin (k + 1) ↦ N < j.1)).image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hj
      rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨j.1, hlt⟩, hj, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · simp; omega
      · exact hi
  have hnotmem : Fin.last (k + 1) ∉
      (Finset.univ.filter (fun j : Fin (k + 1) ↦ N < j.1)).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, _, hi⟩
    exact absurd (Fin.castSucc_lt_last i) (by rw [hi]; exact lt_irrefl _)
  rw [hpart, Finset.prod_insert hnotmem,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h), mul_comm]

private lemma sum_filter_le_castSucc {k N : ℕ} (hN : N ≤ k) (s : Fin (k + 2) → ℕ+) :
    (∑ i : Fin (k + 2), if i.1 ≤ N then (s i : ℕ) else 0) =
      ∑ i : Fin (k + 1), if i.1 ≤ N then (s i.castSucc : ℕ) else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last (k + 1) : Fin (k + 2)).1 ≤ N) := by
    rw [Fin.val_last]; omega
  rw [ite_eq_right hlast, add_zero]
  rfl

private lemma mixedProdFin_coe (k N : ℕ) (s m : Fin (k + 1) → ℕ+) :
    (mixedProdFin k N s m : ℕ) =
      (∑ i : Fin (k + 1), if i.1 ≤ N then (s i : ℕ) else 0) *
        ((∏ i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ N < j.1), m i : ℕ+) : ℕ) :=
  rfl

private lemma mixedProdFin_castSucc {k N : ℕ} (hN : N ≤ k)
    (s m : Fin (k + 2) → ℕ+) :
    mixedProdFin (k + 1) N s m =
      mixedProdFin k N (s ∘ Fin.castSucc) (m ∘ Fin.castSucc) * m (Fin.last (k + 1)) := by
  have hsum := sum_filter_le_castSucc hN s
  have hprod := prod_filter_gt_castSucc hN m
  apply PNat.coe_inj.mp
  rw [mixedProdFin_coe, PNat.mul_coe, mixedProdFin_coe, hsum, hprod, PNat.mul_coe, Nat.mul_assoc]
  rfl

private lemma mixedProdFin_eq_sumFin_of_eq {k : ℕ} (s m : Fin (k + 1) → ℕ+) :
    mixedProdFin k k s m = sumFin k s := by
  have hsum : (∑ i : Fin (k + 1), if i.1 ≤ k then (s i : ℕ) else 0) =
      ((sumFin k s : ℕ+) : ℕ) := by
    have h1 : (∑ i : Fin (k + 1), if i.1 ≤ k then (s i : ℕ) else 0) =
        ∑ i : Fin (k + 1), (s i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left (Nat.le_of_lt_succ i.isLt)
    rw [h1]
    exact (PNat.coe_sortedAddSemigroupSum Finset.univ Finset.univ_nonempty s).symm
  have hem : Finset.univ.filter (fun j : Fin (k + 1) ↦ k < j.1) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; omega
  apply PNat.coe_inj.mp
  rw [mixedProdFin_coe, hsum, hem, Finset.prod_empty, PNat.val_ofNat, mul_one]

private lemma mixedProdFin_zero_zero (s m : Fin 1 → ℕ+) :
    mixedProdFin 0 0 s m = s 0 := by
  rw [mixedProdFin_eq_sumFin_of_eq]
  exact Finset.sortedAddSemigroupSum_singleton (0 : Fin 1) s

private lemma addTerm_congr {α α' : Finset (ℕ+ → ℕ+) → ℕ+}
    {H H' : Finset (ℕ+ → ℕ+) → Finset ℕ+} (hHne : ∀ F, (H F).Nonempty)
    (hHne' : ∀ F, (H' F).Nonempty) (G : Finset (ℕ+ → ℕ+))
    (hα : α G = α' G) (hH : H G = H' G) (f : ℕ+ → ℕ+) :
    addTerm α H hHne G f = addTerm α' H' hHne' G f := by
  dsimp only [addTerm]; rw [hα]; congr 1
  exact sortedAddSemigroupSum_congr_set hH _ _ f

private lemma mulTerm_congr {β β' : Finset (ℕ+ → ℕ+) → ℕ+}
    {H H' : Finset (ℕ+ → ℕ+) → Finset ℕ+} (hHne : ∀ F, (H F).Nonempty)
    (hHne' : ∀ F, (H' F).Nonempty) (G : Finset (ℕ+ → ℕ+))
    (hβ : β G = β' G) (hH : H G = H' G) (f : ℕ+ → ℕ+) :
    mulTerm β H hHne G f = mulTerm β' H' hHne' G f := by
  dsimp only [mulTerm]; rw [hβ]; congr 1
  exact sortedSemigroupProd_congr_set hH _ _ f

private lemma sumFin_congr {k : ℕ} {α α' : Finset (ℕ+ → ℕ+) → ℕ+}
    {H H' : Finset (ℕ+ → ℕ+) → Finset ℕ+} (hHne : ∀ F, (H F).Nonempty)
    (hHne' : ∀ F, (H' F).Nonempty) (G : Fin (k + 1) → Finset (ℕ+ → ℕ+))
    (hα : ∀ i, α (G i) = α' (G i)) (hH : ∀ i, H (G i) = H' (G i))
    (f : Fin (k + 1) → ℕ+ → ℕ+) :
    sumFin k (fun i ↦ addTerm α H hHne (G i) (f i)) =
      sumFin k (fun i ↦ addTerm α' H' hHne' (G i) (f i)) :=
  sortedAddSemigroupSum_congr_aux Finset.univ Finset.univ_nonempty fun i _ ↦
    addTerm_congr hHne hHne' (G i) (hα i) (hH i) (f i)

private lemma prodFin_congr {k : ℕ} {β β' : Finset (ℕ+ → ℕ+) → ℕ+}
    {H H' : Finset (ℕ+ → ℕ+) → Finset ℕ+} (hHne : ∀ F, (H F).Nonempty)
    (hHne' : ∀ F, (H' F).Nonempty) (G : Fin (k + 1) → Finset (ℕ+ → ℕ+))
    (hβ : ∀ i, β (G i) = β' (G i)) (hH : ∀ i, H (G i) = H' (G i))
    (f : Fin (k + 1) → ℕ+ → ℕ+) :
    prodFin k (fun i ↦ mulTerm β H hHne (G i) (f i)) =
      prodFin k (fun i ↦ mulTerm β' H' hHne' (G i) (f i)) :=
  sortedSemigroupProd_congr_aux Finset.univ Finset.univ_nonempty fun i _ ↦
    mulTerm_congr hHne hHne' (G i) (hβ i) (hH i) (f i)

private lemma mixedProdFin_congr {k N : ℕ} {s s' m m' : Fin (k + 1) → ℕ+}
    (hs : ∀ i, s i = s' i) (hm : ∀ i, m i = m' i) :
    mixedProdFin k N s m = mixedProdFin k N s' m' := by
  have hs' : s = s' := funext hs
  have hm' : m = m' := funext hm
  subst hs'; subst hm'; rfl

private structure UnifiedStep (Astar Astarstar : Set ℕ+) (n : ℕ) : Type where
  alpha : Finset (ℕ+ → ℕ+) → ℕ+
  beta : Finset (ℕ+ → ℕ+) → ℕ+
  blocks : Finset (ℕ+ → ℕ+) → Finset ℕ+
  blocks_ne : ∀ F : Finset (ℕ+ → ℕ+), (blocks F).Nonempty
  strict_mono_blocks : ∀ {F G : Finset (ℕ+ → ℕ+)}, F.Nonempty → G.Nonempty → G.card ≤ n →
    F ⊂ G → (blocks F).max' (blocks_ne F) < (blocks G).min' (blocks_ne G)
  add_mem : ∀ (k : ℕ) (G : Fin (k + 1) → Finset (ℕ+ → ℕ+)), (∀ i, (G i).Nonempty) →
    (G (Fin.last k)).card ≤ n → StrictMono G → ∀ (f : Fin (k + 1) → ℕ+ → ℕ+),
    (∀ i, f i ∈ G i) → sumFin k (fun i ↦ addTerm alpha blocks blocks_ne (G i) (f i)) ∈ Astarstar
  mul_mem : ∀ (k : ℕ) (G : Fin (k + 1) → Finset (ℕ+ → ℕ+)), (∀ i, (G i).Nonempty) →
    (G (Fin.last k)).card ≤ n → StrictMono G → ∀ (f : Fin (k + 1) → ℕ+ → ℕ+),
    (∀ i, f i ∈ G i) → prodFin k (fun i ↦ mulTerm beta blocks blocks_ne (G i) (f i)) ∈ Astar
  mixed_mem : ∀ (k : ℕ) (G : Fin (k + 1) → Finset (ℕ+ → ℕ+)), (∀ i, (G i).Nonempty) →
    (G (Fin.last k)).card ≤ n → StrictMono G → ∀ (f : Fin (k + 1) → ℕ+ → ℕ+),
    (∀ i, f i ∈ G i) → ∀ N : ℕ, N < k + 1 →
      mixedProdFin k N (fun i ↦ addTerm alpha blocks blocks_ne (G i) (f i))
        (fun i ↦ mulTerm beta blocks blocks_ne (G i) (f i)) ∈ Astar

private noncomputable def unifiedStepZero (Astar Astarstar : Set ℕ+) :
    UnifiedStep Astar Astarstar 0 where
  alpha := fun _ ↦ 1
  beta := fun _ ↦ 1
  blocks := fun _ ↦ {1}
  blocks_ne _ := Finset.singleton_nonempty 1
  strict_mono_blocks hF _ h0 hFG := by
    have := hF.card_pos; have := Finset.card_lt_card hFG; omega
  add_mem _ G hGne h0 _ _ _ := absurd (hGne (Fin.last _)).card_pos (by omega)
  mul_mem _ G hGne h0 _ _ _ := absurd (hGne (Fin.last _)).card_pos (by omega)
  mixed_mem _ G hGne h0 _ _ _ _ _ := absurd (hGne (Fin.last _)).card_pos (by omega)

private noncomputable def unifiedStepAtF {Astar Astarstar : Set ℕ+}
    {q : Ultrafilter ℕ+} (hq : AddSemigroup.IsMinimalIdempotentElem q) (hAssq : Astarstar ∈ q)
    {p : Ultrafilter ℕ+} (hp : p ∈ mulMinimalIdempotents) (hAsp : Astar ∈ p)
    (hM1_sub : Astarstar ⊆ Astar)
    (hadd_star : ∀ x ∈ Astarstar, Set.leftAddPreimageSet x Astarstar ∈ q)
    (hmul_star : ∀ x ∈ Astar, Set.leftPreimageSet x Astar ∈ p)
    (n : ℕ) (prev : UnifiedStep Astar Astarstar n) (F : Finset (ℕ+ → ℕ+))
    (hFc : F.card = n + 1) :
    {tr : ℕ+ × ℕ+ × Finset ℕ+ // ∃ hL : tr.2.2.Nonempty,
      (∀ (G : Finset (ℕ+ → ℕ+)), G.Nonempty → G ⊂ F →
        (prev.blocks G).max' (prev.blocks_ne G) < tr.2.2.min' hL) ∧
      (∀ f ∈ F, tr.1 + Finset.sortedAddSemigroupSum tr.2.2 hL f ∈ Astarstar) ∧
      (∀ f ∈ F, tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f ∈ Astar) ∧
      (∀ (k : Fin n) (G : Fin (k.1 + 1) → Finset (ℕ+ → ℕ+)), (∀ i, (G i).Nonempty) →
        (∀ i, G i ⊂ F) → StrictMono G → ∀ (g : Fin (k.1 + 1) → ℕ+ → ℕ+),
        (∀ i, g i ∈ G i) → ∀ f ∈ F,
        sumFin k.1 (fun i ↦ addTerm prev.alpha prev.blocks prev.blocks_ne (G i) (g i)) +
          (tr.1 + Finset.sortedAddSemigroupSum tr.2.2 hL f) ∈ Astarstar ∧
        sumFin k.1 (fun i ↦ addTerm prev.alpha prev.blocks prev.blocks_ne (G i) (g i)) *
          (tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f) ∈ Astar ∧
        prodFin k.1 (fun i ↦ mulTerm prev.beta prev.blocks prev.blocks_ne (G i) (g i)) *
          (tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f) ∈ Astar ∧
        ∀ N : Fin k.1,
          mixedProdFin k.1 N.1
            (fun i ↦ addTerm prev.alpha prev.blocks prev.blocks_ne (G i) (g i))
            (fun i ↦ mulTerm prev.beta prev.blocks prev.blocks_ne (G i) (g i)) *
            (tr.2.1 * Finset.sortedSemigroupProd tr.2.2 hL f) ∈ Astar)} := by
  classical
  let SubF := {G : Finset (ℕ+ → ℕ+) // G.Nonempty ∧ G ⊂ F}
  let toSS : SubF → {G : Finset (ℕ+ → ℕ+) // G ∈ F.ssubsets} := fun G ↦
    ⟨G.1, Finset.mem_ssubsets.mpr G.2.2⟩
  have htoSS : Function.Injective toSS := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : {G : Finset (ℕ+ → ℕ+) // G ∈ F.ssubsets} → _) h)
  have _ : Fintype SubF := Fintype.ofInjective toSS htoSS
  let Chain (k : Fin n) := {G : Fin (k.1 + 1) → SubF // StrictMono (fun i ↦ (G i).1)}
  let Choice (k : Fin n) (c : Chain k) := ∀ i : Fin (k.1 + 1), (c.1 i).1
  let eval1 (k : Fin n) (z : Σ c : Chain k, Choice k c) : ℕ+ :=
    sumFin k.1 (fun i ↦ addTerm prev.alpha prev.blocks prev.blocks_ne (z.1.1 i).1 (z.2 i).1)
  let eval2 (k : Fin n) (z : Σ c : Chain k, Choice k c) : ℕ+ :=
    prodFin k.1 (fun i ↦ mulTerm prev.beta prev.blocks prev.blocks_ne (z.1.1 i).1 (z.2 i).1)
  let eval3 (k : Fin n) (z : (Σ c : Chain k, Choice k c) × Fin k.1) : ℕ+ :=
    mixedProdFin k.1 z.2.1
      (fun i ↦ addTerm prev.alpha prev.blocks prev.blocks_ne (z.1.1.1 i).1 (z.1.2 i).1)
      (fun i ↦ mulTerm prev.beta prev.blocks prev.blocks_ne (z.1.1.1 i).1 (z.1.2 i).1)
  let M1 : Finset ℕ+ := Finset.univ.biUnion fun k : Fin n ↦ Finset.univ.image (eval1 k)
  let M2 : Finset ℕ+ := Finset.univ.biUnion fun k : Fin n ↦ Finset.univ.image (eval2 k)
  let M3 : Finset ℕ+ := Finset.univ.biUnion fun k : Fin n ↦ Finset.univ.image (eval3 k)
  have hM1 : ∀ x ∈ M1, x ∈ Astarstar := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨z, _, rfl⟩
    exact prev.add_mem k.1 (fun i ↦ (z.1.1 i).1) (fun i ↦ (z.1.1 i).2.1)
      (Nat.le_of_lt_succ (lt_of_lt_of_eq (Finset.card_lt_card (z.1.1 (Fin.last k.1)).2.2) hFc))
      z.1.2 (fun i ↦ (z.2 i).1) (fun i ↦ (z.2 i).2)
  have hM2 : ∀ x ∈ M2, x ∈ Astar := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨z, _, rfl⟩
    exact prev.mul_mem k.1 (fun i ↦ (z.1.1 i).1) (fun i ↦ (z.1.1 i).2.1)
      (Nat.le_of_lt_succ (lt_of_lt_of_eq (Finset.card_lt_card (z.1.1 (Fin.last k.1)).2.2) hFc))
      z.1.2 (fun i ↦ (z.2 i).1) (fun i ↦ (z.2 i).2)
  have hM3 : ∀ x ∈ M3, x ∈ Astar := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨⟨z, N⟩, _, rfl⟩
    exact prev.mixed_mem k.1 (fun i ↦ (z.1.1 i).1) (fun i ↦ (z.1.1 i).2.1)
      (Nat.le_of_lt_succ (lt_of_lt_of_eq (Finset.card_lt_card (z.1.1 (Fin.last k.1)).2.2) hFc))
      z.1.2 (fun i ↦ (z.2 i).1) (fun i ↦ (z.2 i).2) N.1 (Nat.lt_succ_of_lt N.2)
  let maxPrev : ℕ+ :=
    (Finset.univ : Finset SubF).sup fun G ↦ (prev.blocks G.1).max' (prev.blocks_ne G.1)
  let picked := pickUnifiedBlock hq hAssq hp hAsp M1 M2 M3 hM1 hM2 hM3 hM1_sub
    hadd_star hmul_star F maxPrev
  refine ⟨picked.1, picked.2.choose, fun G hG hGF ↦ ?_,
    picked.2.choose_spec.2.1, picked.2.choose_spec.2.2.1, ?_⟩
  · exact lt_of_le_of_lt (Finset.le_sup (f := fun X : SubF ↦ (prev.blocks X.1).max' _)
      (Finset.mem_univ ⟨G, hG, hGF⟩)) picked.2.choose_spec.1
  · intro k G hGne hGF hG g hg f hf
    let c : Chain k := ⟨fun i ↦ ⟨G i, hGne i, hGF i⟩, hG⟩
    let ch : Choice k c := fun i ↦ ⟨g i, hg i⟩
    have hx1 : eval1 k ⟨c, ch⟩ ∈ M1 :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hx2 : eval2 k ⟨c, ch⟩ ∈ M2 :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine ⟨picked.2.choose_spec.2.2.2.1 _ hx1 f hf,
      picked.2.choose_spec.2.2.2.2.1 _ hx1 f hf,
      picked.2.choose_spec.2.2.2.2.2.1 _ hx2 f hf, fun N ↦ ?_⟩
    have hx3 : eval3 k ⟨⟨c, ch⟩, N⟩ ∈ M3 :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact picked.2.choose_spec.2.2.2.2.2.2 _ hx3 f hf

private lemma card_add_one_le_of_strictMono {k : ℕ} (G : Fin k → Finset (ℕ+ → ℕ+))
    (hGne : ∀ i, (G i).Nonempty) (hG : StrictMono G) :
    ∀ i : Fin k, i.1 + 1 ≤ (G i).card := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact (hGne ⟨0, hi⟩).card_pos
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi))
      (Finset.card_lt_card (hG (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))))

private noncomputable def unifiedStepSucc {Astar Astarstar : Set ℕ+}
    {q : Ultrafilter ℕ+} (hq : AddSemigroup.IsMinimalIdempotentElem q) (hAssq : Astarstar ∈ q)
    {p : Ultrafilter ℕ+} (hp : p ∈ mulMinimalIdempotents) (hAsp : Astar ∈ p)
    (hM1_sub : Astarstar ⊆ Astar)
    (hadd_star : ∀ x ∈ Astarstar, Set.leftAddPreimageSet x Astarstar ∈ q)
    (hmul_star : ∀ x ∈ Astar, Set.leftPreimageSet x Astar ∈ p)
    (n : ℕ) (prev : UnifiedStep Astar Astarstar n) :
    {next : UnifiedStep Astar Astarstar (n + 1) //
      ∀ F : Finset (ℕ+ → ℕ+), F.card ≤ n →
        next.alpha F = prev.alpha F ∧ next.beta F = prev.beta F ∧
          next.blocks F = prev.blocks F} := by
  classical
  let alpha' : Finset (ℕ+ → ℕ+) → ℕ+ := fun F ↦
    if hFc : F.card = n + 1 then
      (unifiedStepAtF hq hAssq hp hAsp hM1_sub hadd_star hmul_star n prev F hFc).1.1
    else prev.alpha F
  let beta' : Finset (ℕ+ → ℕ+) → ℕ+ := fun F ↦
    if hFc : F.card = n + 1 then
      (unifiedStepAtF hq hAssq hp hAsp hM1_sub hadd_star hmul_star n prev F hFc).1.2.1
    else prev.beta F
  let blocks' : Finset (ℕ+ → ℕ+) → Finset ℕ+ := fun F ↦
    if hFc : F.card = n + 1 then
      (unifiedStepAtF hq hAssq hp hAsp hM1_sub hadd_star hmul_star n prev F hFc).1.2.2
    else prev.blocks F
  have hag : ∀ F : Finset (ℕ+ → ℕ+), F.card ≤ n →
      alpha' F = prev.alpha F ∧ beta' F = prev.beta F ∧ blocks' F = prev.blocks F :=
    fun F hFc ↦ by
      have hnot : F.card ≠ n + 1 := by omega
      exact ⟨dite_eq_right hnot, dite_eq_right hnot, dite_eq_right hnot⟩
  have hblocks_ne : ∀ F : Finset (ℕ+ → ℕ+), (blocks' F).Nonempty := fun F ↦ by
    by_cases hFc : F.card = n + 1
    · dsimp only [blocks']; rw [dite_eq_left hFc]
      exact (unifiedStepAtF hq hAssq hp hAsp hM1_sub hadd_star hmul_star n prev F hFc).2.choose
    · dsimp only [blocks']; rw [dite_eq_right hFc]; exact prev.blocks_ne F
  have hstrict : ∀ {F G : Finset (ℕ+ → ℕ+)}, F.Nonempty → G.Nonempty → G.card ≤ n + 1 →
      F ⊂ G → (blocks' F).max' (hblocks_ne F) < (blocks' G).min' (hblocks_ne G) := by
    intro F G hF hG hcard hFG
    have hFeq := (hag F (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hFG) hcard))).2.2
    rcases Nat.lt_or_eq_of_le hcard with hGlt | hGeq
    · have hlt := prev.strict_mono_blocks hF hG (Nat.le_of_lt_succ hGlt) hFG
      have hGeq' := (hag G (Nat.le_of_lt_succ hGlt)).2.2
      rwa [max'_congr_set hFeq (hblocks_ne F) (prev.blocks_ne F),
        min'_congr_set hGeq' (hblocks_ne G) (prev.blocks_ne G)]
    · let hstep := unifiedStepAtF hq hAssq hp hAsp hM1_sub hadd_star hmul_star n prev G hGeq
      have hlt := hstep.2.choose_spec.1 F hF hFG
      have hGe : blocks' G = hstep.1.2.2 := by
        change (if hFc : G.card = n + 1 then _ else _) = _; rw [dite_eq_left hGeq]
      rwa [max'_congr_set hFeq (hblocks_ne F) (prev.blocks_ne F),
        min'_congr_set hGe (hblocks_ne G) hstep.2.choose]
  have hmem_core : ∀ (k : ℕ) (G : Fin (k + 1) → Finset (ℕ+ → ℕ+)), (∀ i, (G i).Nonempty) →
      (G (Fin.last k)).card ≤ n + 1 → StrictMono G → ∀ (f : Fin (k + 1) → ℕ+ → ℕ+),
      (∀ i, f i ∈ G i) →
      sumFin k (fun i ↦ addTerm alpha' blocks' hblocks_ne (G i) (f i)) ∈ Astarstar ∧
      prodFin k (fun i ↦ mulTerm beta' blocks' hblocks_ne (G i) (f i)) ∈ Astar ∧
      ∀ N : ℕ, N < k + 1 →
        mixedProdFin k N (fun i ↦ addTerm alpha' blocks' hblocks_ne (G i) (f i))
          (fun i ↦ mulTerm beta' blocks' hblocks_ne (G i) (f i)) ∈ Astar := by
    intro k G hGne hGcard hG f hf
    rcases Nat.lt_or_eq_of_le hGcard with hlt | hlast_eq
    · have hG_le : ∀ i, (G i).card ≤ n := fun i ↦ by
        by_cases hlast : i = Fin.last k
        · subst hlast; exact Nat.le_of_lt_succ hlt
        · exact Nat.le_of_lt_succ (lt_trans
            (Finset.card_lt_card (hG (lt_of_le_of_ne (Fin.le_last i) hlast))) hlt)
      refine ⟨?_, ?_, fun N hN ↦ ?_⟩
      · rw [sumFin_congr hblocks_ne prev.blocks_ne G (fun i ↦ (hag (G i) (hG_le i)).1)
          (fun i ↦ (hag (G i) (hG_le i)).2.2) f]
        exact prev.add_mem k G hGne (Nat.le_of_lt_succ hlt) hG f hf
      · rw [prodFin_congr hblocks_ne prev.blocks_ne G (fun i ↦ (hag (G i) (hG_le i)).2.1)
          (fun i ↦ (hag (G i) (hG_le i)).2.2) f]
        exact prev.mul_mem k G hGne (Nat.le_of_lt_succ hlt) hG f hf
      · rw [mixedProdFin_congr
          (fun i ↦ addTerm_congr hblocks_ne prev.blocks_ne (G i)
            (hag (G i) (hG_le i)).1 (hag (G i) (hG_le i)).2.2 (f i))
          (fun i ↦ mulTerm_congr hblocks_ne prev.blocks_ne (G i)
            (hag (G i) (hG_le i)).2.1 (hag (G i) (hG_le i)).2.2 (f i))]
        exact prev.mixed_mem k G hGne (Nat.le_of_lt_succ hlt) hG f hf N hN
    · let F := G (Fin.last k)
      let hstep := unifiedStepAtF hq hAssq hp hAsp hM1_sub hadd_star hmul_star n prev F hlast_eq
      have hF_alpha : alpha' F = hstep.1.1 := by
        change (if hFc : F.card = n + 1 then _ else _) = _; rw [dite_eq_left hlast_eq]
      have hF_beta : beta' F = hstep.1.2.1 := by
        change (if hFc : F.card = n + 1 then _ else _) = _; rw [dite_eq_left hlast_eq]
      have hF_blocks : blocks' F = hstep.1.2.2 := by
        change (if hFc : F.card = n + 1 then _ else _) = _; rw [dite_eq_left hlast_eq]
      cases k with
      | zero =>
        have huniq : (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} := by
          ext i; simp [Fin.eq_zero i]
        have hs1 : sumFin 0 (fun i ↦ addTerm alpha' blocks' hblocks_ne (G i) (f i)) =
            hstep.1.1 + Finset.sortedAddSemigroupSum hstep.1.2.2 hstep.2.choose (f 0) := by
          change Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty _ = _
          rw [sortedAddSemigroupSum_congr_set huniq Finset.univ_nonempty
              (Finset.singleton_nonempty 0), Finset.sortedAddSemigroupSum_singleton]
          change addTerm alpha' blocks' hblocks_ne F (f 0) =
            addTerm (fun _ ↦ hstep.1.1) (fun _ ↦ hstep.1.2.2) (fun _ ↦ hstep.2.choose) F (f 0)
          exact addTerm_congr hblocks_ne (fun _ ↦ hstep.2.choose) F hF_alpha hF_blocks (f 0)
        have hp1 : prodFin 0 (fun i ↦ mulTerm beta' blocks' hblocks_ne (G i) (f i)) =
            hstep.1.2.1 * Finset.sortedSemigroupProd hstep.1.2.2 hstep.2.choose (f 0) := by
          change Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty _ = _
          rw [sortedSemigroupProd_congr_set huniq Finset.univ_nonempty
              (Finset.singleton_nonempty 0), Finset.sortedSemigroupProd_singleton]
          change mulTerm beta' blocks' hblocks_ne F (f 0) =
            mulTerm (fun _ ↦ hstep.1.2.1) (fun _ ↦ hstep.1.2.2) (fun _ ↦ hstep.2.choose) F (f 0)
          exact mulTerm_congr hblocks_ne (fun _ ↦ hstep.2.choose) F hF_beta hF_blocks (f 0)
        have ha_mem := hstep.2.choose_spec.2.1 (f 0) (hf 0)
        have hm_mem := hstep.2.choose_spec.2.2.1 (f 0) (hf 0)
        refine ⟨hs1 ▸ ha_mem, hp1 ▸ hm_mem, fun N hN ↦ ?_⟩
        obtain rfl : N = 0 := Nat.lt_one_iff.mp hN
        rw [mixedProdFin_zero_zero]
        change addTerm alpha' blocks' hblocks_ne F (f 0) ∈ Astar
        have hadd0 : addTerm alpha' blocks' hblocks_ne F (f 0) =
            addTerm (fun _ ↦ hstep.1.1) (fun _ ↦ hstep.1.2.2) (fun _ ↦ hstep.2.choose) F (f 0) :=
          addTerm_congr hblocks_ne (fun _ ↦ hstep.2.choose) F hF_alpha hF_blocks (f 0)
        rw [hadd0]
        exact hM1_sub ha_mem
      | succ k' =>
        have hcle := card_add_one_le_of_strictMono G hGne hG (Fin.last (k' + 1))
        have hkn : k' < n := by simp only [Fin.val_last] at hcle; omega
        let G0 : Fin (k' + 1) → Finset (ℕ+ → ℕ+) := fun i ↦ G i.castSucc
        let f0 : Fin (k' + 1) → ℕ+ → ℕ+ := fun i ↦ f i.castSucc
        have hG0_ne : ∀ i : Fin (k' + 1), (G0 i).Nonempty := fun i ↦ hGne _
        have hG0_ssub : ∀ i : Fin (k' + 1), G0 i ⊂ F := fun i ↦ hG (Fin.castSucc_lt_last i)
        have hG0_card : ∀ i : Fin (k' + 1), (G0 i).card ≤ n := fun i ↦
          Nat.le_of_lt_succ (lt_of_lt_of_eq (Finset.card_lt_card (hG0_ssub i)) hlast_eq)
        have hspec := hstep.2.choose_spec.2.2.2 ⟨k', hkn⟩ G0 hG0_ne hG0_ssub
          (hG.comp Fin.strictMono_castSucc) f0 (fun i ↦ hf _) (f (Fin.last (k' + 1))) (hf _)
        have hadd_last : addTerm alpha' blocks' hblocks_ne F (f (Fin.last (k' + 1))) =
            hstep.1.1 +
              Finset.sortedAddSemigroupSum hstep.1.2.2 hstep.2.choose
                (f (Fin.last (k' + 1))) := by
          change addTerm alpha' blocks' hblocks_ne F (f (Fin.last (k' + 1))) =
            addTerm (fun _ ↦ hstep.1.1) (fun _ ↦ hstep.1.2.2) (fun _ ↦ hstep.2.choose)
              F (f (Fin.last (k' + 1)))
          exact addTerm_congr hblocks_ne (fun _ ↦ hstep.2.choose) F hF_alpha hF_blocks _
        have hmul_last : mulTerm beta' blocks' hblocks_ne F (f (Fin.last (k' + 1))) =
            hstep.1.2.1 *
              Finset.sortedSemigroupProd hstep.1.2.2 hstep.2.choose
                (f (Fin.last (k' + 1))) := by
          change mulTerm beta' blocks' hblocks_ne F (f (Fin.last (k' + 1))) =
            mulTerm (fun _ ↦ hstep.1.2.1) (fun _ ↦ hstep.1.2.2) (fun _ ↦ hstep.2.choose)
              F (f (Fin.last (k' + 1)))
          exact mulTerm_congr hblocks_ne (fun _ ↦ hstep.2.choose) F hF_beta hF_blocks _
        have hsum_split : sumFin (k' + 1) (fun i ↦ addTerm alpha' blocks' hblocks_ne (G i) (f i)) =
            sumFin k' (fun i ↦ addTerm prev.alpha prev.blocks prev.blocks_ne (G0 i) (f0 i)) +
              (hstep.1.1 + Finset.sortedAddSemigroupSum hstep.1.2.2 hstep.2.choose
                (f (Fin.last (k' + 1)))) := by
          rw [sumFin_castSucc, hadd_last]
          congr 1
          exact sumFin_congr hblocks_ne prev.blocks_ne G0
            (fun i ↦ (hag (G0 i) (hG0_card i)).1) (fun i ↦ (hag (G0 i) (hG0_card i)).2.2) f0
        have hprod_split :
            prodFin (k' + 1) (fun i ↦ mulTerm beta' blocks' hblocks_ne (G i) (f i)) =
            prodFin k' (fun i ↦ mulTerm prev.beta prev.blocks prev.blocks_ne (G0 i) (f0 i)) *
              (hstep.1.2.1 * Finset.sortedSemigroupProd hstep.1.2.2 hstep.2.choose
                (f (Fin.last (k' + 1)))) := by
          rw [prodFin_castSucc, hmul_last]
          congr 1
          exact prodFin_congr hblocks_ne prev.blocks_ne G0
            (fun i ↦ (hag (G0 i) (hG0_card i)).2.1) (fun i ↦ (hag (G0 i) (hG0_card i)).2.2) f0
        refine ⟨hsum_split ▸ hspec.1, hprod_split ▸ hspec.2.2.1, fun N hN ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hN) with hN_lt | rfl
        · rw [mixedProdFin_castSucc (Nat.lt_succ_iff.mp hN_lt)]
          change mixedProdFin k' N (fun i ↦ addTerm alpha' blocks' hblocks_ne (G0 i) (f0 i))
              (fun i ↦ mulTerm beta' blocks' hblocks_ne (G0 i) (f0 i)) *
            mulTerm beta' blocks' hblocks_ne F (f (Fin.last (k' + 1))) ∈ Astar
          rw [mixedProdFin_congr
            (fun i ↦ addTerm_congr hblocks_ne prev.blocks_ne (G0 i)
              (hag (G0 i) (hG0_card i)).1 (hag (G0 i) (hG0_card i)).2.2 (f0 i))
            (fun i ↦ mulTerm_congr hblocks_ne prev.blocks_ne (G0 i)
              (hag (G0 i) (hG0_card i)).2.1 (hag (G0 i) (hG0_card i)).2.2 (f0 i)),
            hmul_last]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hN_lt) with hN_lt' | rfl
          · exact hspec.2.2.2 ⟨N, hN_lt'⟩
          · rw [mixedProdFin_eq_sumFin_of_eq]
            exact hspec.2.1
        · rw [mixedProdFin_eq_sumFin_of_eq]
          exact hM1_sub (hsum_split ▸ hspec.1)
  refine ⟨⟨alpha', beta', blocks', hblocks_ne, @hstrict,
    fun k G hGne hGcard hG f hf ↦ (hmem_core k G hGne hGcard hG f hf).1,
    fun k G hGne hGcard hG f hf ↦ (hmem_core k G hGne hGcard hG f hf).2.1,
    fun k G hGne hGcard hG f hf N hN ↦ (hmem_core k G hGne hGcard hG f hf).2.2 N hN⟩, hag⟩

/-- **Unified Central Sets Theorem for ultrafilters (`Theorem 1.3`)**: for any
$p \in \overline{E(K(\beta \mathbb{N}_+, +))} \cap E(K(\beta \mathbb{N}_+, \cdot))$ and any
$A \in p$, there exist $\alpha, \beta : \mathcal{P}_f({}^{\mathbb{N}_+}\mathbb{N}_+) \to
\mathbb{N}_+$ and $H : \mathcal{P}_f({}^{\mathbb{N}_+}\mathbb{N}_+) \to
\mathcal{P}_f(\mathbb{N}_+)$ taking nonempty finite blocks such that:
1. For nonempty $F \subsetneq G$, $\max H(F) < \min H(G)$.
2. For any $m \in \mathbb{N}_+$, strictly increasing chain $G_0 \subsetneq \dots \subsetneq G_{m-1}$
   of nonempty finite sets of sequences, and choices $f_i \in G_i$:
   - `(a)` $\sum_{i=0}^{m-1} (\alpha(G_i) + \sum_{t \in H(G_i)} f_i(t)) \in A$;
   - `(b)` $\prod_{i=0}^{m-1} (\beta(G_i) \cdot \prod_{t \in H(G_i)} f_i(t)) \in A$;
   - `(c)` for every $1 \le N \le m$,
     $(\sum_{i < N} (\alpha(G_i) + \sum_{t \in H(G_i)} f_i(t))) \cdot
      (\prod_{N \le i} (\beta(G_i) \cdot \prod_{t \in H(G_i)} f_i(t))) \in A$. -/
theorem unifiedCentralSetsTheorem_of_mem_inter {p : Ultrafilter ℕ+}
    (hp : p ∈ closure addMinimalIdempotents ∩ mulMinimalIdempotents) {A : Set ℕ+}
    (hAp : A ∈ p) :
    ∃ (α β : Finset (ℕ+ → ℕ+) → ℕ+) (H : Finset (ℕ+ → ℕ+) → Finset ℕ+)
      (hHne : ∀ F : Finset (ℕ+ → ℕ+), F.Nonempty → (H F).Nonempty),
      (∀ {F G : Finset (ℕ+ → ℕ+)} (hF : F.Nonempty) (hG : G.Nonempty), F ⊂ G →
        (H F).max' (hHne F hF) < (H G).min' (hHne G hG)) ∧
      (∀ (m : ℕ+) (G : Fin m → Finset (ℕ+ → ℕ+)) (hGne : ∀ i, (G i).Nonempty),
        StrictMono G → ∀ (f : Fin m → ℕ+ → ℕ+), (∀ i, f i ∈ G i) →
        (Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ A) ∧
        (Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ β (G i) *
            Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ A) ∧
        (∀ N : ℕ+, N ≤ m →
          ⟨∑ i : Fin m, if i.1 < (N : ℕ) then
              (α (G i) +
                Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i) : ℕ)
              else 0,
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨⟨0, m.pos⟩, Finset.mem_univ _, by
                have hpos : (0 : ℕ) < (N : ℕ) := N.pos
                simp [hpos, PNat.pos]⟩⟩ *
            (∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ (N : ℕ) ≤ j.1),
              β (G i) *
                Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ A)) := by
  classical
  have hp_idem : p * p = p := (mem_mulMinimalIdempotents_iff_mem_minimalIdeal.mp hp.2).2.eq
  let Astar : Set ℕ+ := Ultrafilter.betaStar p A
  have hAsp : Astar ∈ p := Ultrafilter.betaStar_mem_of_isIdempotentElem hp_idem hAp
  have hmul_star : ∀ x ∈ Astar, Set.leftPreimageSet x Astar ∈ p := fun x hx ↦
    Ultrafilter.leftPreimageSet_betaStar_mem hp_idem hx
  obtain ⟨q, hqAstar, hq_add⟩ :=
    mem_closure_iff.mp hp.1 {u : Ultrafilter ℕ+ | Astar ∈ u} (ultrafilter_isOpen_basic Astar) hAsp
  have hq : AddSemigroup.IsMinimalIdempotentElem q := hq_add
  let Astarstar : Set ℕ+ := Ultrafilter.betaAddStar q Astar
  have hAssq : Astarstar ∈ q := Ultrafilter.betaAddStar_mem_of_add_self hq.add_self hqAstar
  have hAss_sub : Astarstar ⊆ Astar := Ultrafilter.betaAddStar_subset q Astar
  have hadd_star : ∀ x ∈ Astarstar, Set.leftAddPreimageSet x Astarstar ∈ q := fun x hx ↦
    Ultrafilter.leftAddPreimageSet_betaAddStar_mem hq.add_self hx
  let step : ∀ n : ℕ, UnifiedStep Astar Astarstar n :=
    Nat.rec (unifiedStepZero Astar Astarstar) fun n prev ↦
      (unifiedStepSucc hq hAssq hp.2 hAsp hAss_sub hadd_star hmul_star n prev).1
  have hstep_agree : ∀ (n k : ℕ) (F : Finset (ℕ+ → ℕ+)), F.card ≤ n → n ≤ k →
      (step k).alpha F = (step n).alpha F ∧
        (step k).beta F = (step n).beta F ∧
        (step k).blocks F = (step n).blocks F := by
    intro n k F hFn hnk
    induction hnk with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | step hle ih =>
      have hsucc :=
        (unifiedStepSucc hq hAssq hp.2 hAsp hAss_sub hadd_star hmul_star _ (step _)).2
          F (le_trans hFn hle)
      exact ⟨hsucc.1.trans ih.1, hsucc.2.1.trans ih.2.1, hsucc.2.2.trans ih.2.2⟩
  let α : Finset (ℕ+ → ℕ+) → ℕ+ := fun F ↦ (step F.card).alpha F
  let β : Finset (ℕ+ → ℕ+) → ℕ+ := fun F ↦ (step F.card).beta F
  let H : Finset (ℕ+ → ℕ+) → Finset ℕ+ := fun F ↦ (step F.card).blocks F
  have hHne : ∀ F : Finset (ℕ+ → ℕ+), F.Nonempty → (H F).Nonempty :=
    fun F _ ↦ (step F.card).blocks_ne F
  refine ⟨α, β, H, hHne, ?_, ?_⟩
  · intro F G hF hG hFG
    have hHF : H F = (step G.card).blocks F :=
      (hstep_agree F.card G.card F le_rfl (Finset.card_lt_card hFG).le).2.2.symm
    have hlt := (step G.card).strict_mono_blocks hF hG le_rfl hFG
    rwa [max'_congr_set hHF (hHne F hF) ((step G.card).blocks_ne F)]
  · intro m G hGne hG f hf
    let k : ℕ := (m : ℕ) - 1
    have hkm : k + 1 = (m : ℕ) := Nat.sub_add_cancel m.pos
    let e : Fin (k + 1) ≃o Fin m := Fin.castOrderIso hkm
    let G' : Fin (k + 1) → Finset (ℕ+ → ℕ+) := fun i ↦ G (e i)
    let f' : Fin (k + 1) → ℕ+ → ℕ+ := fun i ↦ f (e i)
    let n := (G' (Fin.last k)).card
    have hle : ∀ i : Fin (k + 1), (G' i).card ≤ n := fun i ↦ by
      by_cases hlast : i = Fin.last k
      · subst hlast; exact le_rfl
      · exact (Finset.card_lt_card (hG (e.strictMono (lt_of_le_of_ne (Fin.le_last i) hlast)))).le
    have hG'ne : ∀ i, (G' i).Nonempty := fun i ↦ hGne _
    have hG'mono : StrictMono G' := hG.comp e.strictMono
    have hf' : ∀ i, f' i ∈ G' i := fun i ↦ hf _
    have hmem_add := (step n).add_mem k G' hG'ne le_rfl hG'mono f' hf'
    have hmem_mul := (step n).mul_mem k G' hG'ne le_rfl hG'mono f' hf'
    have himg : (Finset.univ : Finset (Fin m)) =
        (Finset.univ : Finset (Fin (k + 1))).image e.toOrderEmbedding := by
      ext x; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨e.symm x, e.apply_symm_apply x⟩
    have hreidx_add :
        Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) =
        sumFin k (fun i ↦ addTerm (step n).alpha (step n).blocks (step n).blocks_ne
          (G' i) (f' i)) := by
      refine (sortedAddSemigroupSum_congr_set himg Finset.univ_nonempty
        (Finset.univ_nonempty.image e.toOrderEmbedding) _).trans ?_
      rw [sortedAddSemigroupSum_image_orderEmbedding e.toOrderEmbedding Finset.univ
        Finset.univ_nonempty]
      change sumFin k (fun i ↦ addTerm α H (fun F ↦ (step F.card).blocks_ne F) (G' i) (f' i)) = _
      exact sumFin_congr (fun F ↦ (step F.card).blocks_ne F)
        (step n).blocks_ne G'
        (fun i ↦ (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).1.symm)
        (fun i ↦ (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).2.2.symm) f'
    have hreidx_mul :
        Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ β (G i) *
            Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) =
        prodFin k (fun i ↦ mulTerm (step n).beta (step n).blocks (step n).blocks_ne
          (G' i) (f' i)) := by
      refine (sortedSemigroupProd_congr_set himg Finset.univ_nonempty
        (Finset.univ_nonempty.image e.toOrderEmbedding) _).trans ?_
      rw [sortedSemigroupProd_image_orderEmbedding e.toOrderEmbedding Finset.univ
        Finset.univ_nonempty]
      change prodFin k (fun i ↦ mulTerm β H (fun F ↦ (step F.card).blocks_ne F) (G' i) (f' i)) = _
      exact prodFin_congr (fun F ↦ (step F.card).blocks_ne F) (step n).blocks_ne G'
        (fun i ↦ (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).2.1.symm)
        (fun i ↦ (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).2.2.symm) f'
    have hA_sub : Astar ⊆ A := Ultrafilter.betaStar_subset p A
    refine ⟨hA_sub (hAss_sub (hreidx_add ▸ hmem_add)), hA_sub (hreidx_mul ▸ hmem_mul), ?_⟩
    intro N hNm
    have hN_lt : (N : ℕ) - 1 < k + 1 := by
      have hm_le : (N : ℕ) ≤ m := hNm
      have hNpos : 0 < (N : ℕ) := N.pos
      omega
    have hmem_mixed := (step n).mixed_mem k G' hG'ne le_rfl hG'mono f' hf' ((N : ℕ) - 1) hN_lt
    have hreidx_mixed :
        ⟨∑ i : Fin m, if i.1 < (N : ℕ) then
            (α (G i) +
              Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i) : ℕ) else 0,
          Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨⟨0, m.pos⟩, Finset.mem_univ _, by simp [N.pos, PNat.pos]⟩⟩ *
          (∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ (N : ℕ) ≤ j.1),
            β (G i) *
              Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) =
        mixedProdFin k ((N : ℕ) - 1)
          (fun i ↦ addTerm (step n).alpha (step n).blocks (step n).blocks_ne (G' i) (f' i))
          (fun i ↦ mulTerm (step n).beta (step n).blocks (step n).blocks_ne (G' i) (f' i)) := by
      have hNpos : 0 < (N : ℕ) := N.pos
      have hlt_iff : ∀ i : Fin (k + 1), (e i).1 < (N : ℕ) ↔ i.1 ≤ (N : ℕ) - 1 := fun i ↦ by
        simp only [e, Fin.castOrderIso_apply, Fin.val_cast]
        omega
      have hle_iff : ∀ i : Fin (k + 1), (N : ℕ) ≤ (e i).1 ↔ (N : ℕ) - 1 < i.1 := fun i ↦ by
        simp only [e, Fin.castOrderIso_apply, Fin.val_cast]
        omega
      have hsum_eq :
          (∑ i : Fin m, if i.1 < (N : ℕ) then
            (α (G i) +
              Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i) : ℕ) else 0) =
          ∑ i : Fin (k + 1), if i.1 ≤ (N : ℕ) - 1 then
            (addTerm (step n).alpha (step n).blocks (step n).blocks_ne (G' i) (f' i) : ℕ)
            else 0 := by
        rw [← Equiv.sum_comp e.toEquiv]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (if (e i).1 < (N : ℕ) then
            (α (G (e i)) +
              Finset.sortedAddSemigroupSum (H (G (e i)))
                (hHne (G (e i)) (hGne (e i))) (f (e i)) : ℕ)
            else 0) = _
        rw [if_congr (hlt_iff i) rfl rfl]
        split_ifs
        · exact congrArg PNat.val
            (addTerm_congr (fun F ↦ (step F.card).blocks_ne F) (step n).blocks_ne (G' i)
              (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).1.symm
              (hstep_agree (G' i).card n (G' i) le_rfl (hle i)).2.2.symm (f' i))
        · rfl
      have hprod_eq :
          (∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ (N : ℕ) ≤ j.1),
            β (G i) *
              Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) =
          ∏ i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ (N : ℕ) - 1 < j.1),
            mulTerm (step n).beta (step n).blocks (step n).blocks_ne (G' i) (f' i) := by
        refine Finset.prod_bij (fun i _ ↦ e.symm i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have he := hle_iff (e.symm i)
          simpa using he.mp (by simpa using hi.2)
        · intro i₁ _ i₂ _ h
          exact e.symm.injective h
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hle_iff j).mpr hj.2⟩,
            e.symm_apply_apply j⟩
        · intro i _
          rw [← mulTerm_congr (fun F ↦ (step F.card).blocks_ne F) (step n).blocks_ne
            (G' (e.symm i))
            (hstep_agree (G' (e.symm i)).card n (G' (e.symm i)) le_rfl (hle _)).2.1.symm
            (hstep_agree (G' (e.symm i)).card n (G' (e.symm i)) le_rfl (hle _)).2.2.symm
            (f' (e.symm i))]
          dsimp only [mulTerm, G', f', α, β, H]
          have hg : e (e.symm i) = i := e.apply_symm_apply i
          revert hg
          generalize e (e.symm i) = j
          rintro rfl
          rfl
      apply PNat.coe_inj.mp
      simp only [mixedProdFin, hprod_eq]
      change (∑ i : Fin m, if i.1 < (N : ℕ) then
          (α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i) : ℕ) else 0) *
          ((∏ i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ (N : ℕ) - 1 < j.1),
            mulTerm (step n).beta (step n).blocks (step n).blocks_ne (G' i) (f' i) : ℕ+) : ℕ) =
        (∑ i : Fin (k + 1), if i.1 ≤ (N : ℕ) - 1 then
          (addTerm (step n).alpha (step n).blocks (step n).blocks_ne (G' i) (f' i) : ℕ)
          else 0) *
          ((∏ i ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ (N : ℕ) - 1 < j.1),
            mulTerm (step n).beta (step n).blocks (step n).blocks_ne (G' i) (f' i) : ℕ+) : ℕ)
      rw [hsum_eq]
    exact hA_sub (hreidx_mixed ▸ hmem_mixed)

/-- **Unified Central Sets Theorem** (`Theorem 1.3`): for every
finite coloring `χ : ℕ+ → C` of the positive integers, there exists a color class
`A = χ ⁻¹' {c}` and maps `α, β : Finset (ℕ+ → ℕ+) → ℕ+` and
`H : Finset (ℕ+ → ℕ+) → Finset ℕ+` taking nonempty finite blocks such that:
1. `max (H F) < min (H G)` whenever `F ⊂ G` are nonempty;
2. For every `m : ℕ+`, strictly increasing chain `G₁ ⊂ ⋯ ⊂ Gₘ`, and choices `fᵢ ∈ Gᵢ`, all
   additive block sums (a), multiplicative block products (b), and mixed prefix-sum /
   suffix-product combinations (c) for `1 ≤ N ≤ m` belong to `A`. -/
theorem unifiedCentralSetsTheorem {C : Type*} [Finite C] (χ : ℕ+ → C) :
    ∃ (c : C) (α β : Finset (ℕ+ → ℕ+) → ℕ+) (H : Finset (ℕ+ → ℕ+) → Finset ℕ+)
      (hHne : ∀ F : Finset (ℕ+ → ℕ+), F.Nonempty → (H F).Nonempty),
      (∀ {F G : Finset (ℕ+ → ℕ+)} (hF : F.Nonempty) (hG : G.Nonempty), F ⊂ G →
        (H F).max' (hHne F hF) < (H G).min' (hHne G hG)) ∧
      (∀ (m : ℕ+) (G : Fin m → Finset (ℕ+ → ℕ+)) (hGne : ∀ i, (G i).Nonempty),
        StrictMono G → ∀ (f : Fin m → ℕ+ → ℕ+), (∀ i, f i ∈ G i) →
        (Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ χ ⁻¹' {c}) ∧
        (Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ β (G i) *
            Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ χ ⁻¹' {c}) ∧
        (∀ N : ℕ+, N ≤ m →
          ⟨∑ i : Fin m, if i.1 < (N : ℕ) then
              (α (G i) +
                Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i) : ℕ)
              else 0,
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨⟨0, m.pos⟩, Finset.mem_univ _, by
                have hpos : (0 : ℕ) < (N : ℕ) := N.pos
                simp [hpos, PNat.pos]⟩⟩ *
            (∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ (N : ℕ) ≤ j.1),
              β (G i) *
                Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈
              χ ⁻¹' {c})) := by
  obtain ⟨c, p, hp, hcp, _, _⟩ := exists_color_isAddCentral_and_isCentral χ
  obtain ⟨α, β, H, hHne, hmono, hmem⟩ := unifiedCentralSetsTheorem_of_mem_inter hp hcp
  exact ⟨c, α, β, H, hHne, hmono, hmem⟩

/-- Finite-type specialization of `unifiedCentralSetsTheorem` for `r`-colorings
`χ : ℕ+ → Fin r`. -/
theorem unifiedCentralSetsTheorem_fin (r : ℕ+) (χ : ℕ+ → Fin r) :
    ∃ (c : Fin r) (α β : Finset (ℕ+ → ℕ+) → ℕ+) (H : Finset (ℕ+ → ℕ+) → Finset ℕ+)
      (hHne : ∀ F : Finset (ℕ+ → ℕ+), F.Nonempty → (H F).Nonempty),
      (∀ {F G : Finset (ℕ+ → ℕ+)} (hF : F.Nonempty) (hG : G.Nonempty), F ⊂ G →
        (H F).max' (hHne F hF) < (H G).min' (hHne G hG)) ∧
      (∀ (m : ℕ+) (G : Fin m → Finset (ℕ+ → ℕ+)) (hGne : ∀ i, (G i).Nonempty),
        StrictMono G → ∀ (f : Fin m → ℕ+ → ℕ+), (∀ i, f i ∈ G i) →
        (Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ χ ⁻¹' {c}) ∧
        (Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ β (G i) *
            Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈ χ ⁻¹' {c}) ∧
        (∀ N : ℕ+, N ≤ m →
          ⟨∑ i : Fin m, if i.1 < (N : ℕ) then
              (α (G i) +
                Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i) : ℕ)
              else 0,
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨⟨0, m.pos⟩, Finset.mem_univ _, by
                have hpos : (0 : ℕ) < (N : ℕ) := N.pos
                simp [hpos, PNat.pos]⟩⟩ *
            (∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ (N : ℕ) ≤ j.1),
              β (G i) *
                Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈
              χ ⁻¹' {c})) :=
  unifiedCentralSetsTheorem χ

/-- Intended-domain non-vacuity witness for `unifiedCentralSetsTheorem_fin` on the nontrivial
parity 2-coloring `n ↦ (n : ℕ) % 2` of `ℕ+`. -/
theorem unifiedCentralSetsTheorem_witness :
    ∃ (c : Fin 2) (α β : Finset (ℕ+ → ℕ+) → ℕ+) (H : Finset (ℕ+ → ℕ+) → Finset ℕ+)
      (hHne : ∀ F : Finset (ℕ+ → ℕ+), F.Nonempty → (H F).Nonempty),
      (∀ {F G : Finset (ℕ+ → ℕ+)} (hF : F.Nonempty) (hG : G.Nonempty), F ⊂ G →
        (H F).max' (hHne F hF) < (H G).min' (hHne G hG)) ∧
      (∀ (m : ℕ+) (G : Fin m → Finset (ℕ+ → ℕ+)) (hGne : ∀ i, (G i).Nonempty),
        StrictMono G → ∀ (f : Fin m → ℕ+ → ℕ+), (∀ i, f i ∈ G i) →
        (Finset.sortedAddSemigroupSum Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ α (G i) +
            Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈
              (fun n : ℕ+ ↦ (⟨(n : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ⁻¹' {c}) ∧
        (Finset.sortedSemigroupProd Finset.univ Finset.univ_nonempty
          (fun i : Fin m ↦ β (G i) *
            Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈
              (fun n : ℕ+ ↦ (⟨(n : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ⁻¹' {c}) ∧
        (∀ N : ℕ+, N ≤ m →
          ⟨∑ i : Fin m, if i.1 < (N : ℕ) then
              (α (G i) +
                Finset.sortedAddSemigroupSum (H (G i)) (hHne (G i) (hGne i)) (f i) : ℕ)
              else 0,
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨⟨0, m.pos⟩, Finset.mem_univ _, by
                have hpos : (0 : ℕ) < (N : ℕ) := N.pos
                simp [hpos, PNat.pos]⟩⟩ *
            (∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ (N : ℕ) ≤ j.1),
              β (G i) *
                Finset.sortedSemigroupProd (H (G i)) (hHne (G i) (hGne i)) (f i)) ∈
              (fun n : ℕ+ ↦ (⟨(n : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ⁻¹' {c})) :=
  unifiedCentralSetsTheorem_fin 2 fun n : ℕ+ ↦ ⟨(n : ℕ) % 2, Nat.mod_lt _ (by decide)⟩

end UnifiedCST

end Papers.arxiv_2506_00369
