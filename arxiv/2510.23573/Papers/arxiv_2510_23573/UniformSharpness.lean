module

/- Source paper attribution (adapted work):
Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan,
"An Erdős–Szekeres type result for words with repeats", arXiv:2510.23573,
https://arxiv.org/abs/2510.23573 (Discrete Mathematics & Theoretical Computer Science,
vol. 28:1, Permutation Patterns 2025, DOI: 10.46298/dmtcs.16801, 2026).
Copyright © 2026 Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2510_23573.Extremal

import PaperLib.Order.Monotone.ErdosSzekeres

/-!
# Sharpness for Uniform Multiplicity Bounds and Modified Construction (`arXiv:2510.23573`)

Sharpness analysis for the Section 4 uniform `(k + 1)`-occurrence threshold and the modified
`1^k 2^k ⋯ n^k` construction in Celano, Ollson, Velankar, and Yan, *An Erdős–Szekeres type result
for words with repeats* (`arXiv:2510.23573`, DMTCS vol. 28:1, 2026), under standard Lean axioms:

1. **Sharpened uniform `(k + 1)`-occurrence bound and `n ^ 6 + 1` optimality boundaries**:
   `containsUniformRepeatPattern_of_card_ge_two_le` forces `ContainsUniformRepeatPattern k n w`
   from `n ^ 2 * (n ^ 4 - 1) + 1` letters of multiplicity `≥ k + 1` when `2 ≤ n` and `2 ≤ k`,
   yielding `not_sharp_uniformRepeatPattern_of_two_le` (`n ^ 2 * (n ^ 4 - 1) + 1 ≤ n ^ 6`), while
   `sharp_uniformRepeatPattern_one`, `sharp_uniformRepeatPattern_zero`, and
   `sharp_uniformRepeatPattern_at_k_one` combine into the complete characterization
   `sharp_uniformRepeatPattern_iff` (`↔ k = 1 ∨ n ≤ 1` for `1 ≤ k`).
2. **Modified `1^k 2^k ⋯ n^k` construction and `k = 2, n = 2` counterexample**:
   `modifiedExtremalT`, `modifiedExtremalR`, `modifiedExtremalR'`, `modifiedExtremalQ`, and
   `modifiedExtremalS` formalize the construction replacing `t = 12⋯n` with `1^k 2^k ⋯ n^k`
   (`modifiedExtremalT_eq_flatMap`) while keeping all other direct- and skew-sum steps of
   `symExtremalS` unchanged, proving general multiplicity (`count_modifiedExtremalS`) and repeat
   count (`repeatCount_modifiedExtremalS`) for `1 ≤ k`, together with the `k = 2, n = 2` theorems
   `count_modifiedExtremalS_two_two`, `repeatCount_modifiedExtremalS_two_two`,
   `modifiedExtremalQ_two_two_contains_biMonotone`,
   `modifiedExtremalS_two_two_contains_biMonotone`,
   `modifiedExtremalS_two_two_containsUniformRepeatPattern`, and
   `modifiedExtremalS_two_two_containsUnavoidableRepeatPattern`.

## Source correspondence

- `final.tex` (line 464): modified `1^k 2^k ⋯ n^k` construction
  (`modifiedExtremalT`, `modifiedExtremalR`, `modifiedExtremalR'`, `modifiedExtremalQ`,
  `modifiedExtremalS`, `modifiedExtremalT_eq_flatMap`, `count_modifiedExtremalS`,
  `repeatCount_modifiedExtremalS`) and `k = 2, n = 2` analysis (`count_modifiedExtremalS_two_two`,
  `repeatCount_modifiedExtremalS_two_two`, `modifiedExtremalQ_two_two_contains_biMonotone`,
  `modifiedExtremalS_two_two_contains_biMonotone`,
  `modifiedExtremalS_two_two_containsUniformRepeatPattern`,
  `modifiedExtremalS_two_two_containsUnavoidableRepeatPattern`).
- `final.tex` (lines 486–493): optimality boundaries for the
  uniform `(k + 1)`-occurrence proposition (`containsUniformRepeatPattern_of_card_ge_two_le`,
  `not_sharp_uniformRepeatPattern_of_two_le`, `sharp_uniformRepeatPattern_one`,
  `sharp_uniformRepeatPattern_zero`, `sharp_uniformRepeatPattern_iff`).

## Formalization Notes

- **`final.tex` line 464 (modified `1^k 2^k ⋯ n^k` construction for `k > 1`)**: Line 464 states
  that changing `t = 12⋯n` to `1^k 2^k ⋯ n^k` produces a word `s` with `k + 1` occurrences of each
  number in `[n^6]` (printed as `[n]` in line 464) and `k * n ^ 6` repeats that avoids `0^{k+2}`,
  `(0^{k+1}1^{k+1}⋯n^{k+1})^e`, and `(012⋯n)^{e₁}(012⋯n)^{e₂}`. While the multiplicity and repeat
  count hold for all `1 ≤ k`, at `n = 2, k = 2` the block `modifiedExtremalQ 2 2` (and hence
  `modifiedExtremalS 2 2`) contains `012210` via `[9, 11, 16, 16, 11, 9]` at 0-based indices
  `[4, 6, 34, 35, 40, 44]` (`modifiedExtremalQ_two_two_contains_biMonotone`,
  `modifiedExtremalS_two_two_containsUnavoidableRepeatPattern`).
- **`final.tex` line 492 (`n ^ 6 + 1` optimality for every `k ≥ 1`)**: Line 492 asserts that the
  threshold `n ^ 6 + 1` is best possible for every `k`. This holds for `k = 1` and for
  `n ∈ {0, 1}` at all `k` (`sharp_uniformRepeatPattern_one`, `sharp_uniformRepeatPattern_zero`),
  but is refuted for `2 ≤ n, 2 ≤ k` by `n ^ 2 * (n ^ 4 - 1) + 1 ≤ n ^ 6`
  (`containsUniformRepeatPattern_of_card_ge_two_le`, `not_sharp_uniformRepeatPattern_of_two_le`).
-/

public section

namespace Papers.arxiv_2510_23573

open List

/-! ### 1. Sharpness Boundaries for the Uniform `(k + 1)`-Occurrence Threshold -/

section UniformSharpness

private noncomputable def posetRank {X : Type*} [Fintype X]
    (R : X → X → Prop) (μ : X → ℕ) (hμ : ∀ x y, R x y → μ x < μ y) (y : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun x ↦ R x y).attach.sup fun x ↦
    have : μ x.1 < μ y := hμ x.1 y (Finset.mem_filter.mp x.2).2
    posetRank R μ hμ x.1 + 1
termination_by μ y

private lemma posetRank_lt_of_rel {X : Type*} [Fintype X]
    (R : X → X → Prop) (μ : X → ℕ) (hμ : ∀ x y, R x y → μ x < μ y)
    {x y : X} (hxy : R x y) : posetRank R μ hμ x < posetRank R μ hμ y := by
  classical
  conv_rhs => rw [posetRank]
  let F := Finset.univ.filter fun z ↦ R z y
  have hmem : (⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩⟩ : { z : X // z ∈ F }) ∈
      F.attach := Finset.mem_attach F _
  exact lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun z : { z : X // z ∈ F } ↦ posetRank R μ hμ z.1 + 1) hmem)

private lemma exists_chain_of_eq_posetRank {X : Type*} [Fintype X]
    (R : X → X → Prop) (μ : X → ℕ) (hμ : ∀ x y, R x y → μ x < μ y)
    (htrans : ∀ x y z, R x y → R y z → R x z) :
    ∀ (d : ℕ) (y : X), posetRank R μ hμ y = d →
      ∃ c : Fin (d + 1) → X, c (Fin.last d) = y ∧
        ∀ i j : Fin (d + 1), i < j → R (c i) (c j) := by
  classical
  intro d
  induction d with
  | zero =>
    intro y _
    exact ⟨fun _ ↦ y, rfl, fun i j hij ↦ absurd hij (by omega)⟩
  | succ d ih =>
    intro y hy
    let F := Finset.univ.filter fun x ↦ R x y
    have hne : F.attach.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hy0 : posetRank R μ hμ y = 0 := by
        rw [posetRank]; change F.attach.sup _ = 0; rw [h]; rfl
      omega
    have hsup : F.attach.sup (fun x ↦ posetRank R μ hμ x.1 + 1) = d + 1 := by
      rw [posetRank] at hy; exact hy
    obtain ⟨⟨x, hx⟩, -, hxeq⟩ := Finset.exists_mem_eq_sup F.attach hne
      (fun x ↦ posetRank R μ hμ x.1 + 1)
    have hrx : R x y := (Finset.mem_filter.mp hx).2
    have hdx : posetRank R μ hμ x = d := by
      have h1 : d + 1 = posetRank R μ hμ x + 1 := hsup.symm.trans hxeq; omega
    obtain ⟨c', hc'_last, hc'_chain⟩ := ih x hdx
    let c : Fin (d + 2) → X := fun i ↦ if hi : i.val < d + 1 then c' ⟨i.val, hi⟩ else y
    refine ⟨c, ?_, fun i j hij ↦ ?_⟩
    · simp only [c, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    · have hi : i.val < d + 1 := by omega
      by_cases hj : j.val < d + 1
      · simp only [c, hi, hj, ↓reduceDIte]; exact hc'_chain ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · simp only [c, hi, hj, ↓reduceDIte]
        by_cases heq : i.val = d
        · rw [show (⟨i.val, hi⟩ : Fin (d + 1)) = Fin.last d from Fin.ext heq, hc'_last]; exact hrx
        · have hci := hc'_chain ⟨i.val, hi⟩ (Fin.last d) (by change i.val < d; omega)
          rw [hc'_last] at hci; exact htrans _ x y hci hrx

private lemma posetRank_lt_of_no_chain {X : Type*} [Fintype X]
    (R : X → X → Prop) (μ : X → ℕ) (hμ : ∀ x y, R x y → μ x < μ y)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (B : ℕ) (hno : ¬ ∃ c : Fin (B + 1) → X, ∀ i j : Fin (B + 1), i < j → R (c i) (c j))
    (y : X) : posetRank R μ hμ y < B := by
  by_contra hge
  obtain ⟨c, -, hchain⟩ := exists_chain_of_eq_posetRank R μ hμ htrans (posetRank R μ hμ y) y rfl
  let emb : Fin (B + 1) ↪o Fin (posetRank R μ hμ y + 1) :=
    Fin.castLEOrderEmb (Nat.add_le_add_right (Nat.le_of_not_lt hge) 1)
  exact hno ⟨fun i ↦ c (emb i), fun i j hij ↦ hchain _ _ (emb.strictMono hij)⟩

private lemma exists_biMonotone_of_finset_monotone {α : Type*} [LinearOrder α]
    {w : List α} {n : ℕ} {T : Type*} [LinearOrder T]
    (val : T → α) (hval : StrictMono val)
    (f l : T → Fin w.length) (hf_inj : Function.Injective f) (hl_inj : Function.Injective l)
    (hwf : ∀ x, w.get (f x) = val x) (hwl : ∀ x, w.get (l x) = val x)
    (hfl : ∀ x y : T, f x < l y)
    {U : Finset T} (hU : U.card = n + 1) (e₁ e₂ : WordDir)
    (hf_mono : ∀ x ∈ U, ∀ y ∈ U, f x < f y → match e₁ with | .id => x < y | .rev => y < x)
    (hl_mono : ∀ x ∈ U, ∀ y ∈ U, l x < l y → match e₂ with | .id => x < y | .rev => y < x) :
    w.ContainsPattern (biMonotonePattern n e₁ e₂) := by
  classical
  let S₁ : Finset (Fin w.length) := U.image f
  let S₂ : Finset (Fin w.length) := U.image l
  have hS₁ : S₁.card = n + 1 := by rwa [Finset.card_image_of_injective U hf_inj]
  have hS₂ : S₂.card = n + 1 := by rwa [Finset.card_image_of_injective U hl_inj]
  let p₁ : Fin (n + 1) ↪o Fin w.length := S₁.orderEmbOfFin hS₁
  let p₂ : Fin (n + 1) ↪o Fin w.length := S₂.orderEmbOfFin hS₂
  let uOf₁ : Fin (n + 1) → T := fun a ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₁ hS₁ a)).choose
  let uOf₂ : Fin (n + 1) → T := fun b ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₂ hS₂ b)).choose
  have hu₁_mem : ∀ a, uOf₁ a ∈ U := fun a ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₁ hS₁ a)).choose_spec.1
  have hu₁_eq : ∀ a, f (uOf₁ a) = p₁ a := fun a ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₁ hS₁ a)).choose_spec.2
  have hu₂_mem : ∀ b, uOf₂ b ∈ U := fun b ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₂ hS₂ b)).choose_spec.1
  have hu₂_eq : ∀ b, l (uOf₂ b) = p₂ b := fun b ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₂ hS₂ b)).choose_spec.2
  refine containsPattern_biMonotonePattern_of_image_eq p₁ p₂
    (fun a b ↦ by rw [← hu₁_eq a, ← hu₂_eq b]; exact hfl _ _)
    (by
      cases e₁ <;> intro a b hab <;> dsimp only <;>
        rw [← hu₁_eq a, ← hu₁_eq b, hwf, hwf] <;>
        exact hval (hf_mono _ (hu₁_mem a) _ (hu₁_mem b)
          (by rw [hu₁_eq a, hu₁_eq b]; exact p₁.strictMono hab)))
    (by
      cases e₂ <;> intro a b hab <;> dsimp only <;>
        rw [← hu₂_eq a, ← hu₂_eq b, hwl, hwl] <;>
        exact hval (hl_mono _ (hu₂_mem a) _ (hu₂_mem b)
          (by rw [hu₂_eq a, hu₂_eq b]; exact p₂.strictMono hab))) ?_
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := (Finset.range_orderEmbOfFin S₂ hS₂).symm.subset
      (Finset.mem_image.mpr ⟨uOf₁ a, hu₁_mem a, rfl⟩)
    exact ⟨b, by rw [hb, hwl, ← hu₁_eq a, hwf]⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := (Finset.range_orderEmbOfFin S₁ hS₁).symm.subset
      (Finset.mem_image.mpr ⟨uOf₂ b, hu₂_mem b, rfl⟩)
    exact ⟨a, by rw [ha, hwf, ← hu₂_eq b, hwl]⟩

private lemma exists_subset_monotone_pos_of_le {α : Type*} [LinearOrder α]
    {w : List α} {M r s : ℕ} {T : Type*} [LinearOrder T]
    (val : T → α) (hval : StrictMono val)
    (pos : T → Fin w.length) (hpos_inj : Function.Injective pos)
    (hw : ∀ x, w.get (pos x) = val x)
    (c : Fin M → T) (hc_inj : Function.Injective c) (hM : r * s + 1 ≤ M) :
    (∃ U ⊆ Finset.univ.image c, U.card = r + 1 ∧ ∀ x ∈ U, ∀ y ∈ U, pos x < pos y → x < y) ∨
    (∃ U ⊆ Finset.univ.image c, U.card = s + 1 ∧ ∀ x ∈ U, ∀ y ∈ U, pos x < pos y → y < x) := by
  classical
  let S : Finset (Fin w.length) := Finset.univ.image (fun i ↦ pos (c i))
  have hS : S.card = M := by
    change (Finset.univ.image (pos ∘ c)).card = M
    rw [Finset.card_image_of_injective _ (hpos_inj.comp hc_inj), Finset.card_fin]
  let emb : Fin M ↪o Fin w.length := S.orderEmbOfFin hS
  have hemb_inj : Function.Injective (fun j ↦ w.get (emb j)) := fun j₁ j₂ h ↦ by
    obtain ⟨i₁, -, hi₁⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS j₁)
    obtain ⟨i₂, -, hi₂⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS j₂)
    dsimp only at h
    have heq : i₁ = i₂ := hc_inj (hval.injective (by rw [← hw (c i₁), ← hw (c i₂), hi₁, hi₂, h]))
    exact emb.injective (hi₁.symm.trans (by rw [heq]; exact hi₂))
  have extract : ∀ (m : ℕ) (e : WordDir) (g : Fin (m + 1) ↪o Fin M),
      (match e with
        | .id => StrictMono (fun k ↦ w.get (emb (g k)))
        | .rev => StrictAnti (fun k ↦ w.get (emb (g k)))) →
      ∃ U ⊆ Finset.univ.image c, U.card = m + 1 ∧
        ∀ x ∈ U, ∀ y ∈ U, pos x < pos y → match e with | .id => x < y | .rev => y < x := by
    intro m e g hg
    let pick : Fin (m + 1) → T := fun k ↦
      c (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS (g k))).choose
    have hpick_pos : ∀ k, pos (pick k) = emb (g k) := fun k ↦
      (Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS (g k))).choose_spec.2
    have hpick_inj : Function.Injective pick := fun k₁ k₂ hk ↦
      g.injective (emb.injective (by rw [← hpick_pos k₁, ← hpick_pos k₂, hk]))
    refine ⟨Finset.univ.image pick, fun x hx ↦ ?_, ?_, fun x hx y hy hlt ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
    · obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp hy
      have hlt_emb : emb (g k₁) < emb (g k₂) := by rwa [← hpick_pos k₁, ← hpick_pos k₂]
      have hk12 : k₁ < k₂ := g.strictMono.lt_iff_lt.mp (emb.strictMono.lt_iff_lt.mp hlt_emb)
      cases e <;>
      · have hwk := hg hk12
        dsimp only at hwk
        rw [← hpick_pos k₁, ← hpick_pos k₂, hw, hw] at hwk
        exact hval.lt_iff_lt.mp hwk
  rcases exists_strictMono_or_strictAnti_succ_of_injective_of_le hM hemb_inj with
      ⟨g, hg⟩ | ⟨h, hh⟩
  · exact Or.inl (extract r .id g hg)
  · exact Or.inr (extract s .rev h hh)

private lemma biMonotone_id_rev_of_insert_top {α : Type*} [LinearOrder α]
    {w : List α} {n : ℕ} {T : Type*} [LinearOrder T]
    (val : T → α) (hval : StrictMono val)
    (u : Fin n → T) (hu : StrictMono u) (top : T) (hutop : ∀ i : Fin n, u i < top)
    (mid lastP : Fin w.length) (fpos lpos : Fin n → Fin w.length)
    (hfpos : StrictMono fpos) (hfmid : ∀ i : Fin n, fpos i < mid)
    (hmid_last : mid < lastP) (hlpos_last : ∀ i : Fin n, lastP < lpos i)
    (hlpos_anti : StrictAnti lpos)
    (hwf : ∀ i : Fin n, w.get (fpos i) = val (u i))
    (hwl : ∀ i : Fin n, w.get (lpos i) = val (u i))
    (hwmid : w.get mid = val top) (hwlast : w.get lastP = val top) :
    w.ContainsPattern (biMonotonePattern n .id .rev) := by
  let g₁ : Fin (n + 1) → Fin w.length := fun a ↦
    if ha : a.val < n then fpos ⟨a.val, ha⟩ else mid
  let g₂ : Fin (n + 1) → Fin w.length := fun b ↦
    if hb : b.val = 0 then lastP else lpos ⟨n - b.val, by omega⟩
  have hg₁_mono : StrictMono g₁ := by
    intro a₁ a₂ ha
    have ha₁ : a₁.val < n := by omega
    by_cases ha₂ : a₂.val < n
    · simp only [g₁, ha₁, ha₂, ↓reduceDIte]
      exact hfpos (show (⟨a₁.val, ha₁⟩ : Fin n) < ⟨a₂.val, ha₂⟩ from ha)
    · simp only [g₁, ha₁, ha₂, ↓reduceDIte]; exact hfmid ⟨a₁.val, ha₁⟩
  have hg₂_mono : StrictMono g₂ := by
    intro b₁ b₂ hb
    by_cases hb1 : b₁.val = 0 <;> by_cases hb2 : b₂.val = 0
    · exact absurd (Fin.ext (hb1.trans hb2.symm)) hb.ne
    · simp only [g₂, hb1, hb2, ↓reduceDIte]; exact hlpos_last _
    · exact absurd (Nat.pos_of_ne_zero hb1) (by omega)
    · simp only [g₂, hb1, hb2, ↓reduceDIte]
      exact hlpos_anti (show (⟨n - b₂.val, by omega⟩ : Fin n) < ⟨n - b₁.val, by omega⟩ by
        change n - b₂.val < n - b₁.val; omega)
  let p₁ : Fin (n + 1) ↪o Fin w.length := OrderEmbedding.ofStrictMono g₁ hg₁_mono
  let p₂ : Fin (n + 1) ↪o Fin w.length := OrderEmbedding.ofStrictMono g₂ hg₂_mono
  let vals : Fin (n + 1) → T := fun a ↦ if ha : a.val < n then u ⟨a.val, ha⟩ else top
  have hvals_mono : StrictMono vals := by
    intro a₁ a₂ ha
    have ha₁ : a₁.val < n := by omega
    by_cases ha₂ : a₂.val < n
    · simp only [vals, ha₁, ha₂, ↓reduceDIte]
      exact hu (show (⟨a₁.val, ha₁⟩ : Fin n) < ⟨a₂.val, ha₂⟩ from ha)
    · simp only [vals, ha₁, ha₂, ↓reduceDIte]; exact hutop ⟨a₁.val, ha₁⟩
  have hget₁ : ∀ a, w.get (p₁ a) = val (vals a) := fun a ↦ by
    change w.get (g₁ a) = val (vals a); dsimp only [g₁, vals]
    split_ifs with ha <;> [exact hwf ⟨a.val, ha⟩; exact hwmid]
  have hget₂ : ∀ b, w.get (p₂ b) = val (vals b.rev) := fun b ↦ by
    change w.get (g₂ b) = val (vals b.rev); dsimp only [g₂, vals]
    by_cases hb : b.val = 0
    · have hrev : ¬ b.rev.val < n := by simp [Fin.val_rev, hb]
      simp only [hb, ↓reduceDIte, hrev]; exact hwlast
    · have hb_lt : b.val < n + 1 := b.isLt
      have hrev : b.rev.val < n := by simp only [Fin.val_rev]; omega
      have hidx : (⟨n - b.val, by omega⟩ : Fin n) = ⟨b.rev.val, hrev⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      simp only [hb, ↓reduceDIte, hrev]; rw [← hidx]; exact hwl ⟨n - b.val, by omega⟩
  refine containsPattern_biMonotonePattern_of_image_eq p₁ p₂ (fun a b ↦ ?_)
    (fun a b hab ↦ by
      change w.get (p₁ a) < w.get (p₁ b); rw [hget₁, hget₁]; exact hval (hvals_mono hab))
    (fun a b hab ↦ by
      change w.get (p₂ b) < w.get (p₂ a); rw [hget₂, hget₂]
      exact hval (hvals_mono (Fin.rev_lt_rev.mpr hab))) ?_
  · have hle₁ : p₁ a ≤ mid := by
      change g₁ a ≤ mid; dsimp only [g₁]
      split_ifs with ha <;> [exact (hfmid ⟨a.val, ha⟩).le; exact le_rfl]
    have hle₂ : lastP ≤ p₂ b := by
      change lastP ≤ g₂ b; dsimp only [g₂]
      split_ifs with hb <;> [exact le_rfl; exact (hlpos_last _).le]
    exact lt_of_le_of_lt hle₁ (lt_of_lt_of_le hmid_last hle₂)
  · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, h⟩ ↦ ⟨a.rev, by rw [← h, hget₂ a.rev, Fin.rev_rev, hget₁ a]⟩,
      fun ⟨b, h⟩ ↦ ⟨b.rev, by rw [← h, hget₁ b.rev, hget₂ b]⟩⟩

private lemma extract_pred_chain_before_top {T : Type*} [LinearOrder T] [Fintype T] [Nonempty T]
    {N : ℕ} (hN : 0 < N) (hcard : N * N ≤ Fintype.card T)
    (μ : T → ℕ) (hμ_inj : Function.Injective μ)
    (hno₁ : ¬ ∃ c : Fin (N + 1) → T, ∀ i j, i < j → c i < c j ∧ μ (c i) < μ (c j))
    (hno₂ : ¬ ∃ c : Fin (N + 1) → T, ∀ i j, i < j → c j < c i ∧ μ (c i) < μ (c j)) :
    ∃ a' : Fin (N - 1) → T, Function.Injective a' ∧
      (∀ i, a' i < Finset.univ.max' Finset.univ_nonempty ∧
        μ (a' i) < μ (Finset.univ.max' Finset.univ_nonempty)) ∧
      (∀ i j, i < j → a' i < a' j ∧ μ (a' i) < μ (a' j)) := by
  let R₁ : T → T → Prop := fun x y ↦ x < y ∧ μ x < μ y
  let R₂ : T → T → Prop := fun x y ↦ y < x ∧ μ x < μ y
  have ht₁ : ∀ x y z, R₁ x y → R₁ y z → R₁ x z := fun _ _ _ h1 h2 ↦
    ⟨lt_trans h1.1 h2.1, lt_trans h1.2 h2.2⟩
  have ht₂ : ∀ x y z, R₂ x y → R₂ y z → R₂ x z := fun _ _ _ h1 h2 ↦
    ⟨lt_trans h2.1 h1.1, lt_trans h1.2 h2.2⟩
  let hlt₁ := posetRank_lt_of_no_chain R₁ μ (fun _ _ h ↦ h.2) ht₁ N hno₁
  let hlt₂ := posetRank_lt_of_no_chain R₂ μ (fun _ _ h ↦ h.2) ht₂ N hno₂
  let r₁ := posetRank R₁ μ (fun _ _ h ↦ h.2)
  let r₂ := posetRank R₂ μ (fun _ _ h ↦ h.2)
  let φ : T → Fin N × Fin N := fun x ↦ (⟨r₁ x, hlt₁ x⟩, ⟨r₂ x, hlt₂ x⟩)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    by_contra hne
    have hr1 : r₁ x = r₁ y := congrArg (Fin.val ∘ Prod.fst) hxy
    have hr2 : r₂ x = r₂ y := congrArg (Fin.val ∘ Prod.snd) hxy
    rcases lt_trichotomy (μ x) (μ y) with hm | hm | hm
    · rcases lt_trichotomy x y with hxy' | rfl | hyx'
      · exact (posetRank_lt_of_rel R₁ μ (fun _ _ h ↦ h.2) ⟨hxy', hm⟩).ne hr1
      · exact hne rfl
      · exact (posetRank_lt_of_rel R₂ μ (fun _ _ h ↦ h.2) ⟨hyx', hm⟩).ne hr2
    · exact hne (hμ_inj hm)
    · rcases lt_trichotomy x y with hxy' | rfl | hyx'
      · exact (posetRank_lt_of_rel R₂ μ (fun _ _ h ↦ h.2) ⟨hxy', hm⟩).ne hr2.symm
      · exact hne rfl
      · exact (posetRank_lt_of_rel R₁ μ (fun _ _ h ↦ h.2) ⟨hyx', hm⟩).ne hr1.symm
  have hcard_eq : Fintype.card T = Fintype.card (Fin N × Fin N) :=
    le_antisymm (Fintype.card_le_of_injective φ hφ_inj)
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using hcard)
  obtain ⟨xStar, hxStar⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, hcard_eq⟩).surjective (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ⟨0, hN⟩)
  have hr1_x : r₁ xStar = N - 1 := congrArg (Fin.val ∘ Prod.fst) hxStar
  have hr2_x : r₂ xStar = 0 := congrArg (Fin.val ∘ Prod.snd) hxStar
  let top : T := Finset.univ.max' Finset.univ_nonempty
  have htop_eq : xStar = top := by
    by_contra hne
    have hlt_top : xStar < top :=
      lt_of_le_of_ne (Finset.le_max' Finset.univ xStar (Finset.mem_univ _)) hne
    rcases lt_trichotomy (μ xStar) (μ top) with hm | hm | hm
    · have h1 := posetRank_lt_of_rel R₁ μ (fun _ _ h ↦ h.2) ⟨hlt_top, hm⟩
      have h2 := hlt₁ top
      change r₁ xStar < r₁ top at h1; change r₁ top < N at h2; omega
    · exact hne (hμ_inj hm)
    · have h2 := posetRank_lt_of_rel R₂ μ (fun _ _ h ↦ h.2) ⟨hlt_top, hm⟩
      change r₂ top < r₂ xStar at h2; omega
  have htop : r₁ top = N - 1 := htop_eq ▸ hr1_x
  obtain ⟨a, ha_top, ha_chain⟩ :=
    exists_chain_of_eq_posetRank R₁ μ (fun _ _ h ↦ h.2) ht₁ (N - 1) top htop
  refine ⟨fun i ↦ a i.castSucc, fun i j h ↦ ?_, fun i ↦ ?_,
    fun i j hij ↦ ha_chain i.castSucc j.castSucc hij⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd h (ha_chain i.castSucc j.castSucc hij).1.ne
    · rfl
    · exact absurd h.symm (ha_chain j.castSucc i.castSucc hji).1.ne
  · simpa only [ha_top] using ha_chain i.castSucc (Fin.last (N - 1)) i.castSucc_lt_last

private lemma no_chain_of_fpos_rel {α : Type*} [LinearOrder α] {w : List α} {n : ℕ}
    {T : Type*} [LinearOrder T] (valT : T → α) (hvalT : StrictMono valT)
    (fT lT : T → Fin w.length) (hfT_inj : Function.Injective fT)
    (hlT_inj : Function.Injective lT)
    (hwfT : ∀ x, w.get (fT x) = valT x) (hwlT : ∀ x, w.get (lT x) = valT x)
    (hflT : ∀ x y : T, fT x < lT y)
    (hno_bi : ∀ e₁ e₂ : WordDir, ¬ w.ContainsPattern (biMonotonePattern n e₁ e₂))
    (e₁ : WordDir) (c : Fin (n ^ 2 + 1) → T)
    (hc_pos : ∀ i j, i < j → fT (c i) < fT (c j))
    (hc_ord : ∀ i j, i < j → match e₁ with | .id => c i < c j | .rev => c j < c i) : False := by
  have hc_inj : Function.Injective c := fun i j h ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd (congrArg fT h) (hc_pos i j hij).ne
    · rfl
    · exact absurd (congrArg fT h.symm) (hc_pos j i hji).ne
  have hsq : n * n + 1 ≤ n ^ 2 + 1 := by rw [sq]
  have hpair : ∀ (U : Finset T), U ⊆ Finset.univ.image c →
      ∀ x ∈ U, ∀ y ∈ U, fT x < fT y → ∃ i j, i < j ∧ c i = x ∧ c j = y := by
    intro U hU x hx y hy hlt
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hU hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hU hy)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨i, j, hij, rfl, rfl⟩
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (hc_pos j i hji)) (lt_irrefl _)
  rcases exists_subset_monotone_pos_of_le valT hvalT lT hlT_inj hwlT c hc_inj hsq with
      ⟨U, hU_sub, hU_card, hU_l⟩ | ⟨U, hU_sub, hU_card, hU_l⟩
  · exact hno_bi e₁ .id (exists_biMonotone_of_finset_monotone valT hvalT fT lT hfT_inj
      hlT_inj hwfT hwlT hflT hU_card e₁ .id (fun x hx y hy hlt ↦ by
        obtain ⟨i, j, hij, rfl, rfl⟩ := hpair U hU_sub x hx y hy hlt
        cases e₁ <;> exact hc_ord i j hij) hU_l)
  · exact hno_bi e₁ .rev (exists_biMonotone_of_finset_monotone valT hvalT fT lT hfT_inj
      hlT_inj hwfT hwlT hflT hU_card e₁ .rev (fun x hx y hy hlt ↦ by
        obtain ⟨i, j, hij, rfl, rfl⟩ := hpair U hU_sub x hx y hy hlt
        cases e₁ <;> exact hc_ord i j hij) hU_l)

private lemma no_chain_of_lpos_rel {α : Type*} [LinearOrder α] {w : List α} {n : ℕ}
    {T : Type*} [LinearOrder T] (valT : T → α) (hvalT : StrictMono valT)
    (fT lT : T → Fin w.length) (hfT_inj : Function.Injective fT)
    (hlT_inj : Function.Injective lT)
    (hwfT : ∀ x, w.get (fT x) = valT x) (hwlT : ∀ x, w.get (lT x) = valT x)
    (hflT : ∀ x y : T, fT x < lT y)
    (hno_bi : ∀ e₁ e₂ : WordDir, ¬ w.ContainsPattern (biMonotonePattern n e₁ e₂))
    (e₂ : WordDir) (c : Fin (n ^ 2 + 1) → T)
    (hc_pos : ∀ i j, i < j → lT (c j) < lT (c i))
    (hc_ord : ∀ i j, i < j → match e₂ with | .id => c j < c i | .rev => c i < c j) : False := by
  have hc_inj : Function.Injective c := fun i j h ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd (congrArg lT h.symm) (hc_pos i j hij).ne
    · rfl
    · exact absurd (congrArg lT h) (hc_pos j i hji).ne
  have hsq : n * n + 1 ≤ n ^ 2 + 1 := by rw [sq]
  have hpair : ∀ (U : Finset T), U ⊆ Finset.univ.image c →
      ∀ x ∈ U, ∀ y ∈ U, lT x < lT y → ∃ i j, i < j ∧ c j = x ∧ c i = y := by
    intro U hU x hx y hy hlt
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hU hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hU hy)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd (hc_pos i j hij) (asymm hlt)
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨j, i, hji, rfl, rfl⟩
  rcases exists_subset_monotone_pos_of_le valT hvalT fT hfT_inj hwfT c hc_inj hsq with
      ⟨U, hU_sub, hU_card, hU_f⟩ | ⟨U, hU_sub, hU_card, hU_f⟩
  · exact hno_bi .id e₂ (exists_biMonotone_of_finset_monotone valT hvalT fT lT hfT_inj
      hlT_inj hwfT hwlT hflT hU_card .id e₂ hU_f (fun x hx y hy hlt ↦ by
        obtain ⟨i, j, hij, rfl, rfl⟩ := hpair U hU_sub x hx y hy hlt
        cases e₂ <;> exact hc_ord i j hij))
  · exact hno_bi .rev e₂ (exists_biMonotone_of_finset_monotone valT hvalT fT lT hfT_inj
      hlT_inj hwfT hwlT hflT hU_card .rev e₂ hU_f (fun x hx y hy hlt ↦ by
        obtain ⟨i, j, hij, rfl, rfl⟩ := hpair U hU_sub x hx y hy hlt
        cases e₂ <;> exact hc_ord i j hij))

private lemma subset_chain_props {T : Type*} [LinearOrder T] {M : ℕ}
    (a' : Fin M → T) (top : T) {β : Type*} [Preorder β] (μ : T → β)
    (ha_top : ∀ i : Fin M, a' i < top ∧ μ (a' i) < μ top)
    (ha_chain : ∀ i j : Fin M, i < j → a' i < a' j ∧ μ (a' i) < μ (a' j))
    (U : Finset T) (hU : U ⊆ Finset.univ.image a') :
    (∀ x ∈ U, x < top ∧ μ x < μ top) ∧ (∀ x ∈ U, ∀ y ∈ U, x < y → μ x < μ y) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hU hx); exact ha_top i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hU hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hU hy)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (ha_chain i j hij).2
    · exact absurd hxy (lt_irrefl _)
    · exact absurd (lt_trans hxy (ha_chain j i hji).1) (lt_irrefl _)

private lemma uniform_two_le_contradiction {α : Type*} [LinearOrder α] {w : List α} {n : ℕ}
    (hn : 2 ≤ n) (hno_bi : ∀ e₁ e₂ : WordDir, ¬ w.ContainsPattern (biMonotonePattern n e₁ e₂))
    {T : Type*} [LinearOrder T] [Fintype T] (hT_card : n ^ 4 ≤ Fintype.card T)
    (valT : T → α) (hvalT : StrictMono valT)
    (fT mT lT : T → Fin w.length)
    (hfT_inj : Function.Injective fT) (hlT_inj : Function.Injective lT)
    (hwfT : ∀ x, w.get (fT x) = valT x) (hwmT : ∀ x, w.get (mT x) = valT x)
    (hwlT : ∀ x, w.get (lT x) = valT x)
    (hfmT : ∀ x, fT x < mT x) (hmlT : ∀ x, mT x < lT x)
    (hflT : ∀ x y : T, fT x < lT y) : False := by
  classical
  have hT_ne : Nonempty T := Fintype.card_pos_iff.mp (by
    have hpos : 0 < n ^ 4 := pow_pos (by omega) 4; omega)
  have hn2_pos : 0 < n ^ 2 := pow_pos (by omega) 2
  have hn4_mul : n ^ 2 * n ^ 2 ≤ Fintype.card T := by
    have h4 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
    omega
  let top : T := Finset.univ.max' Finset.univ_nonempty
  obtain ⟨a', ha'_inj, ha'_top, ha'_chain⟩ := extract_pred_chain_before_top hn2_pos hn4_mul
    (fun x ↦ (fT x).val) (fun _ _ h ↦ hfT_inj (Fin.ext h))
    (fun ⟨c, hc⟩ ↦ no_chain_of_fpos_rel valT hvalT fT lT hfT_inj hlT_inj hwfT hwlT hflT hno_bi
      .id c (fun i j h ↦ (hc i j h).2) (fun i j h ↦ (hc i j h).1))
    (fun ⟨c, hc⟩ ↦ no_chain_of_fpos_rel valT hvalT fT lT hfT_inj hlT_inj hwfT hwlT hflT hno_bi
      .rev c (fun i j h ↦ (hc i j h).2) (fun i j h ↦ (hc i j h).1))
  let μL : T → ℕ := fun x ↦ w.length - (lT x).val
  have hμL_iff : ∀ x y : T, μL x < μL y ↔ lT y < lT x := fun x y ↦ by
    have hx := (lT x).isLt; have hy := (lT y).isLt
    change w.length - (lT x).val < w.length - (lT y).val ↔ (lT y).val < (lT x).val; omega
  have hμL_inj : Function.Injective μL := fun x y h ↦ by
    have hx := (lT x).isLt; have hy := (lT y).isLt
    exact hlT_inj (Fin.ext (by change w.length - (lT x).val = w.length - (lT y).val at h; omega))
  obtain ⟨b', hb'_inj, hb'_top0, hb'_chain0⟩ := extract_pred_chain_before_top hn2_pos hn4_mul
    μL hμL_inj
    (fun ⟨c, hc⟩ ↦ no_chain_of_lpos_rel valT hvalT fT lT hfT_inj hlT_inj hwfT hwlT hflT hno_bi
      .rev c (fun i j h ↦ (hμL_iff _ _).mp (hc i j h).2) (fun i j h ↦ (hc i j h).1))
    (fun ⟨c, hc⟩ ↦ no_chain_of_lpos_rel valT hvalT fT lT hfT_inj hlT_inj hwfT hwlT hflT hno_bi
      .id c (fun i j h ↦ (hμL_iff _ _).mp (hc i j h).2) (fun i j h ↦ (hc i j h).1))
  have hb'_top : ∀ i, b' i < top ∧ lT top < lT (b' i) :=
    fun i ↦ ⟨(hb'_top0 i).1, (hμL_iff _ _).mp (hb'_top0 i).2⟩
  have hb'_chain : ∀ i j, i < j → b' i < b' j ∧ lT (b' j) < lT (b' i) :=
    fun i j hij ↦ ⟨(hb'_chain0 i j hij).1, (hμL_iff _ _).mp (hb'_chain0 i j hij).2⟩
  have hmul_a : n * (n - 1) + 1 ≤ n ^ 2 - 1 := by
    have hn_le : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← sq]; omega
  have hf_lt_mtop : ∀ x : T, fT x < mT top := by
    rcases exists_subset_monotone_pos_of_le valT hvalT lT hlT_inj hwlT a' ha'_inj hmul_a with
        ⟨U, hU_sub, hU_card, hU_l⟩ | ⟨U, hU_sub, hU_card, hU_l⟩
    · exfalso
      obtain ⟨-, hU_f⟩ := subset_chain_props a' top fT ha'_top ha'_chain U hU_sub
      exact hno_bi .id .id (exists_biMonotone_of_finset_monotone valT hvalT fT lT hfT_inj
        hlT_inj hwfT hwlT hflT hU_card .id .id (fun x hx y hy hlt ↦ by
          rcases lt_trichotomy x y with h | rfl | h
          · exact h
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans hlt (hU_f y hy x hx h)) (lt_irrefl _)) hU_l)
    · have hU_n : U.card = n := by omega
      let embU : Fin n ↪o T := U.orderEmbOfFin hU_n
      have hu_mem : ∀ i, embU i ∈ U := fun i ↦ Finset.orderEmbOfFin_mem U hU_n i
      obtain ⟨hu_top, hu_f⟩ := subset_chain_props a' top fT ha'_top ha'_chain U hU_sub
      have hu_l_anti : StrictAnti (fun i ↦ lT (embU i)) := fun i j hij ↦ by
        have hlt_emb : embU i < embU j := embU.strictMono hij
        rcases lt_trichotomy (lT (embU j)) (lT (embU i)) with hlt | heq | hgt
        · exact hlt
        · exact absurd (hlT_inj heq) hlt_emb.ne'
        · exact absurd (hU_l _ (hu_mem i) _ (hu_mem j) hgt) (asymm hlt_emb)
      let uLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
      have hl_lt_m : lT (embU uLast) < mT top := by
        by_contra hge
        have hne : mT top ≠ lT (embU uLast) := fun heq ↦ by
          have hget := congrArg w.get heq; rw [hwmT, hwlT] at hget
          exact (hu_top _ (hu_mem uLast)).1.ne' (hvalT.injective hget)
        have hml_last : mT top < lT (embU uLast) := lt_of_le_of_ne (Nat.le_of_not_lt hge) hne
        have hl_all : ∀ i : Fin n, mT top < lT (embU i) := fun i ↦ by
          rcases eq_or_lt_of_le (show i ≤ uLast from Nat.le_pred_of_lt i.isLt) with rfl | hi
          · exact hml_last
          · exact lt_trans hml_last (hu_l_anti hi)
        exact hno_bi .id .rev (biMonotone_id_rev_of_insert_top valT hvalT embU
          embU.strictMono top (fun i ↦ (hu_top _ (hu_mem i)).1) (fT top) (mT top)
          (fun i ↦ fT (embU i)) (fun i ↦ lT (embU i))
          (fun _ _ hij ↦ hu_f _ (hu_mem _) _ (hu_mem _) (embU.strictMono hij))
          (fun i ↦ (hu_top _ (hu_mem i)).2) (hfmT top) hl_all hu_l_anti
          (fun i ↦ hwfT _) (fun i ↦ hwlT _) (hwfT top) (hwmT top))
      exact fun x ↦ lt_trans (hflT x (embU uLast)) hl_lt_m
  have hmul_b : (n - 1) * n + 1 ≤ n ^ 2 - 1 := by rwa [Nat.mul_comm] at hmul_a
  rcases exists_subset_monotone_pos_of_le valT hvalT fT hfT_inj hwfT b' hb'_inj hmul_b with
      ⟨V, hV_sub, hV_card, hV_f⟩ | ⟨V, hV_sub, hV_card, hV_f⟩
  · have hV_n : V.card = n := by omega
    let embV : Fin n ↪o T := V.orderEmbOfFin hV_n
    have hv_mem : ∀ i, embV i ∈ V := fun i ↦ Finset.orderEmbOfFin_mem V hV_n i
    obtain ⟨hv_top, hv_l⟩ := subset_chain_props b' top (fun x ↦ OrderDual.toDual (lT x))
      hb'_top hb'_chain V hV_sub
    have hv_f_mono : StrictMono (fun i ↦ fT (embV i)) := fun i j hij ↦ by
      have hlt_emb : embV i < embV j := embV.strictMono hij
      rcases lt_trichotomy (fT (embV i)) (fT (embV j)) with hlt | heq | hgt
      · exact hlt
      · exact absurd (hfT_inj heq) hlt_emb.ne
      · exact absurd (hV_f _ (hv_mem j) _ (hv_mem i) hgt) (asymm hlt_emb)
    exact hno_bi .id .rev (biMonotone_id_rev_of_insert_top valT hvalT embV
      embV.strictMono top (fun i ↦ (hv_top _ (hv_mem i)).1) (mT top) (lT top)
      (fun i ↦ fT (embV i)) (fun i ↦ lT (embV i)) hv_f_mono (fun i ↦ hf_lt_mtop (embV i))
      (hmlT top) (fun i ↦ (hv_top _ (hv_mem i)).2)
      (fun _ _ hij ↦ hv_l _ (hv_mem _) _ (hv_mem _) (embV.strictMono hij))
      (fun i ↦ hwfT _) (fun i ↦ hwlT _) (hwmT top) (hwlT top))
  · obtain ⟨-, hV_l⟩ := subset_chain_props b' top (fun x ↦ OrderDual.toDual (lT x))
      hb'_top hb'_chain V hV_sub
    exact hno_bi .rev .rev (exists_biMonotone_of_finset_monotone valT hvalT fT lT hfT_inj
      hlT_inj hwfT hwlT hflT hV_card .rev .rev hV_f (fun x hx y hy hlt ↦ by
        rcases lt_trichotomy x y with h | rfl | h
        · exact absurd (hV_l x hx y hy h) (asymm hlt)
        · exact absurd hlt (lt_irrefl _)
        · exact h))

/-- **Sharpened uniform `(k + 1)`-occurrence upper bound for `2 ≤ n` and `2 ≤ k`**: any word `w`
over a linear order `α` with a finite set `S` of at least `n ^ 2 * (n ^ 4 - 1) + 1` letters each
occurring at least `k + 1` times contains either `(0^{k+1}1^{k+1}⋯n^{k+1})^e` or
`(012⋯n)^{e₁}(012⋯n)^{e₂}`. Since `n ^ 2 * (n ^ 4 - 1) + 1 ≤ n ^ 6`, `n ^ 6` letters already force
a uniform repeat pattern. -/
theorem containsUniformRepeatPattern_of_card_ge_two_le {α : Type*} [LinearOrder α]
    {k n : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {w : List α} {S : Finset α}
    (hcard : n ^ 2 * (n ^ 4 - 1) + 1 ≤ S.card) (hcnt : ∀ x ∈ S, k + 1 ≤ w.count x) :
    ContainsUniformRepeatPattern k n w := by
  classical
  by_contra havoid
  rw [containsUniformRepeatPattern_iff] at havoid
  push Not at havoid
  obtain ⟨hno_blk, hno_bi⟩ := havoid
  let X := { x : α // x ∈ S }
  let occ : X → Fin (k + 1) ↪o Fin w.length := fun x ↦
    have hx : k + 1 ≤ (w.letterPositions x.1).card := by
      rw [card_letterPositions]; exact hcnt x.1 x.2
    (Fin.castLEOrderEmb hx).trans ((w.letterPositions x.1).orderEmbOfFin rfl)
  have hocc_get : ∀ x r, w.get (occ x r) = x.1 := fun x r ↦
    mem_letterPositions.mp (Finset.orderEmbOfFin_mem (w.letterPositions x.1) rfl _)
  let f₀ : X → Fin w.length := fun x ↦ occ x 0
  let m₀ : X → Fin w.length := fun x ↦ occ x ⟨1, by omega⟩
  let l₀ : X → Fin w.length := fun x ↦ occ x ⟨k, Nat.lt_succ_self k⟩
  have hfm : ∀ x, f₀ x < m₀ x := fun x ↦
    (occ x).strictMono (show (0 : Fin (k + 1)) < ⟨1, by omega⟩ by change 0 < 1; omega)
  have hml : ∀ x, m₀ x < l₀ x := fun x ↦
    (occ x).strictMono (show (⟨1, by omega⟩ : Fin (k + 1)) < ⟨k, Nat.lt_succ_self k⟩ by
      change 1 < k; omega)
  have hfl₀ : ∀ x, f₀ x < l₀ x := fun x ↦ lt_trans (hfm x) (hml x)
  have hf₀_inj : Function.Injective f₀ := fun x₁ x₂ h ↦ Subtype.ext (by
    dsimp only [f₀] at h; rw [← hocc_get x₁ 0, ← hocc_get x₂ 0, h])
  have hl₀_inj : Function.Injective l₀ := fun x₁ x₂ h ↦ Subtype.ext (by
    dsimp only [l₀] at h
    rw [← hocc_get x₁ ⟨k, Nat.lt_succ_self k⟩, ← hocc_get x₂ ⟨k, Nat.lt_succ_self k⟩, h])
  let rel₁ : X → X → Prop := fun x y ↦ x < y ∧ l₀ x < f₀ y
  let rel₂ : X → X → Prop := fun x y ↦ y < x ∧ l₀ x < f₀ y
  let μl : X → ℕ := fun x ↦ (l₀ x).val
  have hμ₁ : ∀ x y, rel₁ x y → μl x < μl y := fun _ y ⟨_, hxy⟩ ↦ lt_trans hxy (hfl₀ y)
  have hμ₂ : ∀ x y, rel₂ x y → μl x < μl y := fun _ y ⟨_, hxy⟩ ↦ lt_trans hxy (hfl₀ y)
  have ht₁ : ∀ x y z, rel₁ x y → rel₁ y z → rel₁ x z := fun _ y _ ⟨h1, l1⟩ ⟨h2, l2⟩ ↦
    ⟨lt_trans h1 h2, lt_trans (lt_trans l1 (hfl₀ y)) l2⟩
  have ht₂ : ∀ x y z, rel₂ x y → rel₂ y z → rel₂ x z := fun _ y _ ⟨h1, l1⟩ ⟨h2, l2⟩ ↦
    ⟨lt_trans h2 h1, lt_trans (lt_trans l1 (hfl₀ y)) l2⟩
  have hno_rel : ∀ (e : WordDir) (R : X → X → Prop),
      (∀ x y, R x y → (match e with | .id => x < y | .rev => y < x) ∧ l₀ x < f₀ y) →
      ¬ ∃ c : Fin (n + 1) → X, ∀ i j : Fin (n + 1), i < j → R (c i) (c j) := by
    rintro e R hR ⟨c, hc⟩
    refine hno_blk e (containsPattern_blockRepeatPattern_orient_iff.mpr
      ⟨fun i ↦ (c i).1, fun i r ↦ occ (c i) r, fun i ↦ (occ (c i)).strictMono, ?_,
        fun i r ↦ hocc_get (c i) r, by
        cases e <;> exact fun i j hij ↦ (hR _ _ (hc i j hij)).1⟩)
    intro i j hij r₁ r₂
    exact lt_of_le_of_lt ((occ (c i)).monotone (Nat.le_of_lt_succ r₁.isLt))
      (lt_of_lt_of_le (hR _ _ (hc i j hij)).2 ((occ (c j)).monotone (Nat.zero_le r₂.val)))
  let c₁ : X → Fin n := fun x ↦
    ⟨posetRank rel₁ μl hμ₁ x,
      posetRank_lt_of_no_chain rel₁ μl hμ₁ ht₁ n (hno_rel .id rel₁ fun _ _ h ↦ h) x⟩
  let c₂ : X → Fin n := fun x ↦
    ⟨posetRank rel₂ μl hμ₂ x,
      posetRank_lt_of_no_chain rel₂ μl hμ₂ ht₂ n (hno_rel .rev rel₂ fun _ _ h ↦ h) x⟩
  let col : X → Fin n × Fin n := fun x ↦ (c₁ x, c₂ x)
  have hfib : ∃ p : Fin n × Fin n, n ^ 4 ≤ (Finset.univ.filter fun x ↦ col x = p).card := by
    by_contra hlt
    push Not at hlt
    have hsum : (Finset.univ : Finset X).card =
        ∑ p : Fin n × Fin n, (Finset.univ.filter fun x ↦ col x = p).card :=
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (fun x _ ↦ Finset.mem_univ (col x))
    have hle_sum : ∑ p : Fin n × Fin n, (Finset.univ.filter fun x ↦ col x = p).card ≤
        ∑ _p : Fin n × Fin n, (n ^ 4 - 1) :=
      Finset.sum_le_sum fun p _ ↦ Nat.le_pred_of_lt (hlt p)
    have hconst : ∑ _p : Fin n × Fin n, (n ^ 4 - 1) = n ^ 2 * (n ^ 4 - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
        sq]
    have hX_card : n ^ 2 * (n ^ 4 - 1) + 1 ≤ (Finset.univ : Finset X).card := by
      dsimp only [X]; rw [Finset.card_univ, Fintype.card_coe]; exact hcard
    omega
  obtain ⟨p₀, hp₀⟩ := hfib
  let T := { x : X // x ∈ Finset.univ.filter fun x ↦ col x = p₀ }
  have hT_card : n ^ 4 ≤ Fintype.card T := by dsimp only [T]; rw [Fintype.card_coe]; exact hp₀
  let valT : T → α := fun x ↦ x.1.1
  have hvalT : StrictMono valT := fun _ _ h ↦ h
  let fT : T → Fin w.length := fun x ↦ f₀ x.1
  let mT : T → Fin w.length := fun x ↦ m₀ x.1
  let lT : T → Fin w.length := fun x ↦ l₀ x.1
  have hfT_inj : Function.Injective fT := fun x y h ↦ Subtype.ext (hf₀_inj h)
  have hlT_inj : Function.Injective lT := fun x y h ↦ Subtype.ext (hl₀_inj h)
  have hwfT : ∀ x, w.get (fT x) = valT x := fun x ↦ hocc_get x.1 0
  have hwmT : ∀ x, w.get (mT x) = valT x := fun x ↦ hocc_get x.1 ⟨1, by omega⟩
  have hwlT : ∀ x, w.get (lT x) = valT x := fun x ↦ hocc_get x.1 ⟨k, Nat.lt_succ_self k⟩
  have hflT : ∀ x y : T, fT x < lT y := fun x y ↦ by
    have hx : col x.1 = p₀ := (Finset.mem_filter.mp x.2).2
    have hy : col y.1 = p₀ := (Finset.mem_filter.mp y.2).2
    have hstep : x.1 ≠ y.1 → ¬ lT y < fT x → fT x < lT y := fun hne hnot ↦
      lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦
        hne (Subtype.ext (by have hg := congrArg w.get heq; rwa [hwfT, hwlT] at hg))
    rcases lt_trichotomy x.1 y.1 with hxy | heq | hyx
    · exact hstep hxy.ne fun hlt ↦ (posetRank_lt_of_rel rel₂ μl hμ₂ ⟨hxy, hlt⟩).ne
        (congrArg (Fin.val ∘ Prod.snd) (hy.trans hx.symm))
    · rw [Subtype.ext heq]; exact hfl₀ y.1
    · exact hstep hyx.ne' fun hlt ↦ (posetRank_lt_of_rel rel₁ μl hμ₁ ⟨hyx, hlt⟩).ne
        (congrArg (Fin.val ∘ Prod.fst) (hy.trans hx.symm))
  exact uniform_two_le_contradiction hn hno_bi hT_card valT hvalT fT mT lT hfT_inj hlT_inj
    hwfT hwmT hwlT (fun x ↦ hfm x.1) (fun x ↦ hml x.1) hflT

/-- **Refutation of `n ^ 6 + 1` optimality for `2 ≤ n` and `2 ≤ k`**: there is no word over `ℕ`
consisting of `k + 1` occurrences of each number in `{1, ..., n ^ 6}` that avoids the uniform
repeat pattern family `(0^{k+1}1^{k+1}⋯n^{k+1})^e` and `(012⋯n)^{e₁}(012⋯n)^{e₂}`. -/
theorem not_sharp_uniformRepeatPattern_of_two_le {k n : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ¬ ∃ w : List ℕ,
      (∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 (n ^ 6) then k + 1 else 0) ∧
        ¬ ContainsUniformRepeatPattern k n w := by
  rintro ⟨w, hw, havoid⟩
  have hcard : n ^ 2 * (n ^ 4 - 1) + 1 ≤ (Finset.Icc 1 (n ^ 6)).card := by
    rw [Nat.card_Icc]
    have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    have hle6 : n ^ 2 ≤ n ^ 6 := by
      have h : n ^ 2 ≤ n ^ 2 * n ^ 4 := Nat.le_mul_of_pos_right (n ^ 2) hn4
      simpa only [← pow_add] using h
    have hmul : n ^ 2 * (n ^ 4 - 1) = n ^ 6 - n ^ 2 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_add]
    omega
  refine havoid (containsUniformRepeatPattern_of_card_ge_two_le hn hk hcard fun x hx ↦ ?_)
  have h := hw x; simp only [hx, ↓reduceIte] at h; omega

/-- **Optimality at `n = 1`**: for every `k : ℕ`, `List.replicate (k + 1) 1` consists of `k + 1`
occurrences of each element of `{1, ..., 1 ^ 6}` and avoids every uniform repeat pattern at
`n = 1`. -/
theorem sharp_uniformRepeatPattern_one (k : ℕ) :
    let w : List ℕ := List.replicate (k + 1) 1
    (∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 (1 ^ 6) then k + 1 else 0) ∧
      ¬ ContainsUniformRepeatPattern k 1 w := by
  intro w
  refine ⟨fun x ↦ ?_, fun hpat ↦ ?_⟩
  · rw [show Finset.Icc 1 (1 ^ 6) = {1} by decide]
    by_cases hx : x = 1
    · subst hx; simp [w]
    · simp [w, hx, count_replicate, beq_false_of_ne (Ne.symm hx)]
  · have hno : ∀ {p : List ℕ}, 0 ∈ p → 1 ∈ p → ¬ w.ContainsPattern p := by
      rintro p h0 h1 ⟨f, hiso⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp h0
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp h1
      have hlt : w.get (f i) < w.get (f j) := (hiso i j).mpr (by rw [hi, hj]; decide)
      simp [w] at hlt
    rw [containsUniformRepeatPattern_iff] at hpat
    rcases hpat with ⟨e, hp⟩ | ⟨e₁, e₂, hp⟩
    · exact hno (mem_orient.mpr (mem_blockRepeatPattern.mpr (by omega)))
        (mem_orient.mpr (mem_blockRepeatPattern.mpr (by omega))) hp
    · exact hno (mem_biMonotonePattern.mpr (by omega)) (mem_biMonotonePattern.mpr (by omega)) hp

/-- **Optimality at `n = 0`**: for every `k : ℕ`, the empty word `[]` vacuously consists of
`k + 1` occurrences of each element of `{1, ..., 0 ^ 6}` and avoids every uniform repeat pattern
at `n = 0`. -/
theorem sharp_uniformRepeatPattern_zero (k : ℕ) :
    let w : List ℕ := []
    (∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 (0 ^ 6) then k + 1 else 0) ∧
      ¬ ContainsUniformRepeatPattern k 0 w := by
  intro w
  refine ⟨fun x ↦ ?_, fun hpat ↦ ?_⟩
  · rw [show Finset.Icc 1 (0 ^ 6) = ∅ by decide]; simp [w]
  · rw [containsUniformRepeatPattern_iff] at hpat
    rcases hpat with ⟨e, f, -⟩ | ⟨e₁, e₂, f, -⟩
    · exact Fin.elim0 (f ⟨0, by simp⟩)
    · exact Fin.elim0 (f ⟨0, by simp⟩)

/-- **Complete optimality characterization for the uniform `(k + 1)`-occurrence bound**: for every
`1 ≤ k`, there exists a word over `ℕ` consisting of `k + 1` occurrences of each number in
`{1, ..., n ^ 6}` and avoiding all uniform repeat patterns of parameter `(k, n)` if and only if
`k = 1` or `n ≤ 1`. -/
theorem sharp_uniformRepeatPattern_iff {k n : ℕ} (hk : 1 ≤ k) :
    (∃ w : List ℕ,
      (∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 (n ^ 6) then k + 1 else 0) ∧
      ¬ ContainsUniformRepeatPattern k n w) ↔ k = 1 ∨ n ≤ 1 := by
  constructor
  · intro hex
    by_contra hnot
    have hk2 : 2 ≤ k := by omega
    have hn2 : 2 ≤ n := by omega
    exact not_sharp_uniformRepeatPattern_of_two_le hn2 hk2 hex
  · rintro (rfl | hn1)
    · exact sharp_uniformRepeatPattern_at_k_one n
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · exact ⟨[], sharp_uniformRepeatPattern_zero k⟩
      · exact ⟨List.replicate (k + 1) 1, sharp_uniformRepeatPattern_one k⟩

end UniformSharpness

/-! ### 2. Modified `1^k 2^k ⋯ n^k` Extremal Construction and `k = 2, n = 2` Counterexample -/

section ModifiedConstruction

private lemma pos_of_mem_replicate_one (k : ℕ) : ∀ x ∈ List.replicate k 1, 0 < x := by
  intro x hx; rw [mem_replicate] at hx; omega

private lemma wordMax_replicate_one {k : ℕ} (hk : 1 ≤ k) :
    (List.replicate k 1).wordMax = 1 :=
  le_antisymm (wordMax_le_iff.mpr fun _ hx ↦ by rw [mem_replicate] at hx; omega)
    (le_wordMax (mem_replicate.mpr ⟨by omega, rfl⟩))

private lemma count_replicate_one (k x : ℕ) :
    (List.replicate k 1).count x = if x ∈ Finset.Icc 1 1 then k else 0 := by
  rw [count_replicate]; simp only [Finset.mem_Icc, beq_iff_eq]; split_ifs <;> omega

private lemma count_wordDirectSumPow_of_Icc_mul {w : List ℕ} {L M : ℕ}
    (hw_pos : ∀ y ∈ w, 0 < y) (hw_max : w.wordMax = L)
    (hw_cnt : ∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 L then M else 0) (m x : ℕ) :
    (w.wordDirectSumPow m).count x = if x ∈ Finset.Icc 1 (m * L) then M else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordDirectSumPow_succ, count_wordDirectSum_of_pos hw_pos, wordMax_wordDirectSumPow,
      hw_max, ih, hw_cnt]
    simp only [Finset.mem_Icc, Nat.add_mul, Nat.one_mul]; split_ifs <;> omega

private lemma count_wordSkewSumPow_of_Icc_mul {w : List ℕ} {L M : ℕ}
    (hw_pos : ∀ y ∈ w, 0 < y) (hw_max : w.wordMax = L)
    (hw_cnt : ∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 L then M else 0) (m x : ℕ) :
    (w.wordSkewSumPow m).count x = if x ∈ Finset.Icc 1 (m * L) then M else 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [wordSkewSumPow_succ,
      count_wordSkewSum_of_pos (fun _ hy ↦ pos_of_mem_wordSkewSumPow hw_pos m hy),
      hw_max, hw_cnt, ih]
    simp only [Finset.mem_Icc, Nat.add_mul, Nat.one_mul]; split_ifs <;> omega

/-- Modified block `t = (1^k)^{\oplus n}` replacing `12⋯n` with `1^k 2^k ⋯ n^k`. -/
def modifiedExtremalT (k n : ℕ) : List ℕ := (List.replicate k 1).wordDirectSumPow n

/-- Definitional equation for `modifiedExtremalT`. -/
theorem modifiedExtremalT_def (k n : ℕ) :
    modifiedExtremalT k n = (List.replicate k 1).wordDirectSumPow n := by rfl

/-- Modified skew-summed block `r = t^{\ominus n}` built from `modifiedExtremalT k n`. -/
def modifiedExtremalR (k n : ℕ) : List ℕ := (modifiedExtremalT k n).wordSkewSumPow n

/-- Definitional equation for `modifiedExtremalR`. -/
theorem modifiedExtremalR_def (k n : ℕ) :
    modifiedExtremalR k n = (modifiedExtremalT k n).wordSkewSumPow n := by rfl

/-- Modified nested block `r' = (r^{\ominus n})^{\oplus n}` built from `modifiedExtremalR k n`. -/
def modifiedExtremalR' (k n : ℕ) : List ℕ :=
  ((modifiedExtremalR k n).wordSkewSumPow n).wordDirectSumPow n

/-- Definitional equation for `modifiedExtremalR'`. -/
theorem modifiedExtremalR'_def (k n : ℕ) :
    modifiedExtremalR' k n =
      ((modifiedExtremalR k n).wordSkewSumPow n).wordDirectSumPow n := by rfl

/-- Modified building block `q = p^{\ominus n^2} ++ r'` concatenating the unchanged `p`-prefix
with `modifiedExtremalR' k n`. -/
def modifiedExtremalQ (k n : ℕ) : List ℕ :=
  (asymP n n).wordSkewSumPow (n ^ 2) ++ modifiedExtremalR' k n

/-- Definitional equation for `modifiedExtremalQ`. -/
theorem modifiedExtremalQ_def (k n : ℕ) :
    modifiedExtremalQ k n =
      (asymP n n).wordSkewSumPow (n ^ 2) ++ modifiedExtremalR' k n := by rfl

/-- Modified full word `s = (q^{\oplus n})^{\ominus n}` built from `modifiedExtremalQ k n`. -/
def modifiedExtremalS (k n : ℕ) : List ℕ :=
  ((modifiedExtremalQ k n).wordDirectSumPow n).wordSkewSumPow n

/-- Definitional equation for `modifiedExtremalS`. -/
theorem modifiedExtremalS_def (k n : ℕ) :
    modifiedExtremalS k n =
      ((modifiedExtremalQ k n).wordDirectSumPow n).wordSkewSumPow n := by rfl

/-- Length of `modifiedExtremalT k n`. -/
@[simp, grind =] theorem length_modifiedExtremalT (k n : ℕ) :
    (modifiedExtremalT k n).length = k * n := by
  rw [modifiedExtremalT_def, length_wordDirectSumPow, length_replicate, Nat.mul_comm]

/-- Length of `modifiedExtremalR k n`. -/
@[simp, grind =] theorem length_modifiedExtremalR (k n : ℕ) :
    (modifiedExtremalR k n).length = k * n ^ 2 := by
  rw [modifiedExtremalR_def, length_wordSkewSumPow, length_modifiedExtremalT]; ring

/-- Length of `modifiedExtremalR' k n`. -/
@[simp, grind =] theorem length_modifiedExtremalR' (k n : ℕ) :
    (modifiedExtremalR' k n).length = k * n ^ 4 := by
  rw [modifiedExtremalR'_def, length_wordDirectSumPow, length_wordSkewSumPow,
    length_modifiedExtremalR]; ring

/-- Length of `modifiedExtremalQ k n`. -/
@[simp, grind =] theorem length_modifiedExtremalQ (k n : ℕ) :
    (modifiedExtremalQ k n).length = (k + 1) * n ^ 4 := by
  rw [modifiedExtremalQ_def, length_append, length_wordSkewSumPow, length_asymP,
    length_modifiedExtremalR']; ring

/-- Length of `modifiedExtremalS k n`. -/
@[simp, grind =] theorem length_modifiedExtremalS (k n : ℕ) :
    (modifiedExtremalS k n).length = (k + 1) * n ^ 6 := by
  rw [modifiedExtremalS_def, length_wordSkewSumPow, length_wordDirectSumPow,
    length_modifiedExtremalQ]; ring

private lemma wordMax_modifiedExtremalT {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (modifiedExtremalT k n).wordMax = n := by
  rw [modifiedExtremalT_def, wordMax_wordDirectSumPow, wordMax_replicate_one hk, Nat.mul_one]

/-- For `1 ≤ k`, `modifiedExtremalT k n` equals the explicit block word `1^k 2^k ⋯ n^k`. -/
theorem modifiedExtremalT_eq_flatMap (k n : ℕ) (hk : 1 ≤ k) :
    modifiedExtremalT k n = (List.range n).flatMap (fun i ↦ List.replicate k (i + 1)) := by
  induction n with
  | zero => simp [modifiedExtremalT_def]
  | succ m ih =>
    have hmax : ((List.replicate k 1).wordDirectSumPow m).wordMax = m := by
      rw [← modifiedExtremalT_def, wordMax_modifiedExtremalT hk]
    rw [modifiedExtremalT_def, wordDirectSumPow_succ, wordDirectSum_def, hmax,
      ← modifiedExtremalT_def, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_replicate, Nat.add_comm 1 m]

private lemma wordMax_modifiedExtremalR {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (modifiedExtremalR k n).wordMax = n ^ 2 := by
  rw [modifiedExtremalR_def, wordMax_wordSkewSumPow, wordMax_modifiedExtremalT hk, sq]

private lemma wordMax_modifiedExtremalQ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (modifiedExtremalQ k n).wordMax = n ^ 4 := by
  rw [modifiedExtremalQ_def, wordMax_append, wordMax_wordSkewSumPow, wordMax_asymP,
    modifiedExtremalR'_def, wordMax_wordDirectSumPow, wordMax_wordSkewSumPow,
    wordMax_modifiedExtremalR hk, show n ^ 2 * (n * n) = n ^ 4 by ring,
    show n * (n * n ^ 2) = n ^ 4 by ring, max_self]

private lemma pos_of_mem_modifiedExtremalR {k n x : ℕ} (hx : x ∈ modifiedExtremalR k n) : 0 < x :=
  pos_of_mem_wordSkewSumPow (fun _ h ↦ pos_of_mem_wordDirectSumPow (pos_of_mem_replicate_one k) n
    (modifiedExtremalT_def k n ▸ h)) n (modifiedExtremalR_def k n ▸ hx)

private lemma pos_of_mem_modifiedExtremalQ {k n x : ℕ}
    (hx : x ∈ modifiedExtremalQ k n) : 0 < x := by
  rw [modifiedExtremalQ_def, mem_append] at hx
  refine hx.elim (fun h ↦ pos_of_mem_wordSkewSumPow (fun _ h' ↦ pos_of_mem_asymP h') (n ^ 2) h) ?_
  exact fun h ↦ pos_of_mem_wordDirectSumPow (fun _ h₁ ↦ pos_of_mem_wordSkewSumPow
    (fun _ h₂ ↦ pos_of_mem_modifiedExtremalR h₂) n h₁) n (modifiedExtremalR'_def k n ▸ h)

private lemma count_modifiedExtremalR {k n : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (modifiedExtremalR k n).count x = if x ∈ Finset.Icc 1 (n ^ 2) then k else 0 := by
  have hcntT : ∀ y, (modifiedExtremalT k n).count y = if y ∈ Finset.Icc 1 n then k else 0 := by
    intro y; rw [modifiedExtremalT_def]; simpa only [Nat.mul_one] using
      count_wordDirectSumPow_of_Icc_mul (pos_of_mem_replicate_one k) (wordMax_replicate_one hk)
        (count_replicate_one k) n y
  rw [modifiedExtremalR_def, count_wordSkewSumPow_of_Icc_mul
    (fun _ h ↦ pos_of_mem_wordDirectSumPow (pos_of_mem_replicate_one k) n
      (modifiedExtremalT_def k n ▸ h))
    (wordMax_modifiedExtremalT hk n) hcntT n x, sq]

private lemma count_modifiedExtremalQ {k n : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (modifiedExtremalQ k n).count x = if x ∈ Finset.Icc 1 (n ^ 4) then k + 1 else 0 := by
  rw [modifiedExtremalQ_def, count_append, count_wordSkewSumPow_of_Icc_mul
    (fun _ h ↦ pos_of_mem_asymP h) (wordMax_asymP n n) (count_asymP n n) (n ^ 2) x,
    modifiedExtremalR'_def, count_wordDirectSumPow_of_Icc_mul
      (fun _ h ↦ pos_of_mem_wordSkewSumPow (fun _ h' ↦ pos_of_mem_modifiedExtremalR h') n h)
      (by rw [wordMax_wordSkewSumPow, wordMax_modifiedExtremalR hk])
      (count_wordSkewSumPow_of_Icc_mul (fun _ h ↦ pos_of_mem_modifiedExtremalR h)
        (wordMax_modifiedExtremalR hk n) (count_modifiedExtremalR hk) n) n x,
    show n ^ 2 * (n * n) = n ^ 4 by ring, show n * (n * n ^ 2) = n ^ 4 by ring]
  split_ifs <;> omega

/-- Exact letter multiplicity in `modifiedExtremalS k n` for `1 ≤ k`: each number in
`{1, ..., n ^ 6}` occurs `k + 1` times and all other numbers occur `0` times. -/
theorem count_modifiedExtremalS {k n : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (modifiedExtremalS k n).count x = if x ∈ Finset.Icc 1 (n ^ 6) then k + 1 else 0 := by
  rw [modifiedExtremalS_def, count_wordSkewSumPow_of_Icc_mul
    (fun _ h ↦ pos_of_mem_wordDirectSumPow (fun _ h' ↦ pos_of_mem_modifiedExtremalQ h') n h)
    (by rw [wordMax_wordDirectSumPow, wordMax_modifiedExtremalQ hk])
    (count_wordDirectSumPow_of_Icc_mul (fun _ h ↦ pos_of_mem_modifiedExtremalQ h)
      (wordMax_modifiedExtremalQ hk n) (count_modifiedExtremalQ hk) n) n x,
    show n * (n * n ^ 4) = n ^ 6 by ring]

/-- Repeat count of `modifiedExtremalS k n` for `1 ≤ k` equals `k * n ^ 6`. -/
theorem repeatCount_modifiedExtremalS {k n : ℕ} (hk : 1 ≤ k) :
    (modifiedExtremalS k n).repeatCount = k * n ^ 6 := by
  have hfin : (modifiedExtremalS k n).toFinset = Finset.Icc 1 (n ^ 6) := by
    ext x; rw [mem_toFinset, ← count_pos_iff, count_modifiedExtremalS hk]
    split_ifs with hx <;> simp [hx]
  rw [repeatCount_eq_length_sub_card_toFinset, length_modifiedExtremalS, hfin, Nat.card_Icc,
    Nat.add_one_sub_one, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]

private lemma self_sublist_wordDirectSumPow {w : List ℕ} {n : ℕ} (hn : 1 ≤ n) :
    w <+ w.wordDirectSumPow n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    simp only [Nat.add_zero, wordDirectSumPow_succ, wordDirectSumPow_zero, wordDirectSum_nil_left]
    exact Sublist.refl w
  | succ m ih =>
    rw [← Nat.add_assoc, wordDirectSumPow_succ, wordDirectSum_def]
    exact ih.trans (List.sublist_append_left _ _)

private lemma self_sublist_wordSkewSumPow (w : List ℕ) {n : ℕ} (hn : 1 ≤ n) :
    w <+ w.wordSkewSumPow n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, wordSkewSumPow_succ, wordSkewSum_def]
  exact List.sublist_append_right _ w

/-- For `1 ≤ n`, `modifiedExtremalQ k n` embeds as a subword of `modifiedExtremalS k n`. -/
theorem modifiedExtremalQ_sublist_modifiedExtremalS (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    modifiedExtremalQ k n <+ modifiedExtremalS k n := by
  rw [modifiedExtremalS_def]
  exact (self_sublist_wordDirectSumPow hn).trans (self_sublist_wordSkewSumPow _ hn)

/-- Explicit 48-letter expansion of `modifiedExtremalQ 2 2`. -/
theorem modifiedExtremalQ_two_two_eq :
    modifiedExtremalQ 2 2 =
      [13, 14, 15, 16, 9, 10, 11, 12, 5, 6, 7, 8, 1, 2, 3, 4,
       7, 7, 8, 8, 5, 5, 6, 6, 3, 3, 4, 4, 1, 1, 2, 2,
       15, 15, 16, 16, 13, 13, 14, 14, 11, 11, 12, 12, 9, 9, 10, 10] := by
  rw [modifiedExtremalQ_def, asymP_def, modifiedExtremalR'_def, modifiedExtremalR_def,
    modifiedExtremalT_def]
  decide

/-- At `k = 2, n = 2`, `modifiedExtremalS 2 2` consists of `3` occurrences of each number in
`{1, ..., 2 ^ 6}` and `0` occurrences of all other numbers. -/
theorem count_modifiedExtremalS_two_two (x : ℕ) :
    (modifiedExtremalS 2 2).count x = if x ∈ Finset.Icc 1 (2 ^ 6) then 3 else 0 := by
  simpa using count_modifiedExtremalS (k := 2) (n := 2) (by decide) x

/-- At `k = 2, n = 2`, `modifiedExtremalS 2 2` has `2 * 2 ^ 6 = 128` repeats. -/
theorem repeatCount_modifiedExtremalS_two_two :
    (modifiedExtremalS 2 2).repeatCount = 2 * 2 ^ 6 :=
  repeatCount_modifiedExtremalS (k := 2) (n := 2) (by decide)

private def modQIdx₁ : Fin 3 ↪o Fin 48 :=
  OrderEmbedding.ofStrictMono
    (fun | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨6, by decide⟩ | ⟨2, _⟩ => ⟨34, by decide⟩)
    (by intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide)

private def modQIdx₂ : Fin 3 ↪o Fin 48 :=
  OrderEmbedding.ofStrictMono
    (fun | ⟨0, _⟩ => ⟨35, by decide⟩ | ⟨1, _⟩ => ⟨40, by decide⟩ | ⟨2, _⟩ => ⟨44, by decide⟩)
    (by intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide)

private def modQVals : Fin 3 → ℕ
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 16

/-- Counterexample at `k = 2, n = 2`: `modifiedExtremalQ 2 2` contains
`biMonotonePattern 2 .id .rev` (`012210`), witnessed at 0-based indices `[4, 6, 34, 35, 40, 44]`
with values `[9, 11, 16, 16, 11, 9]`. -/
theorem modifiedExtremalQ_two_two_contains_biMonotone :
    (modifiedExtremalQ 2 2).ContainsPattern (biMonotonePattern 2 .id .rev) := by
  rw [modifiedExtremalQ_two_two_eq, containsPattern_biMonotonePattern_iff]
  refine ⟨modQVals, modQIdx₁, modQIdx₂, ?_, ?_, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · intro a b; fin_cases a <;> fin_cases b <;> decide
  · intro a; fin_cases a <;> rfl
  · intro b; fin_cases b <;> rfl

/-- Counterexample at `k = 2, n = 2`: `modifiedExtremalS 2 2` contains
`biMonotonePattern 2 .id .rev` (`012210`). -/
theorem modifiedExtremalS_two_two_contains_biMonotone :
    (modifiedExtremalS 2 2).ContainsPattern (biMonotonePattern 2 .id .rev) :=
  modifiedExtremalQ_two_two_contains_biMonotone.of_sublist
    (modifiedExtremalQ_sublist_modifiedExtremalS 2 (by decide))

/-- Counterexample at `k = 2, n = 2`: `modifiedExtremalS 2 2` contains a uniform multiplicity-`3`
repeat pattern (`ContainsUniformRepeatPattern 2 2`). -/
theorem modifiedExtremalS_two_two_containsUniformRepeatPattern :
    ContainsUniformRepeatPattern 2 2 (modifiedExtremalS 2 2) :=
  containsUniformRepeatPattern_iff.mpr
    (Or.inr ⟨.id, .rev, modifiedExtremalS_two_two_contains_biMonotone⟩)

/-- Counterexample at `k = 2, n = 2`: `modifiedExtremalS 2 2` contains one of the seven
unavoidable repeat patterns (`ContainsUnavoidableRepeatPattern 2 2`), refuting the avoidance
claim for the modified `1^k 2^k ⋯ n^k` construction when `k > 1`. -/
theorem modifiedExtremalS_two_two_containsUnavoidableRepeatPattern :
    ContainsUnavoidableRepeatPattern 2 2 (modifiedExtremalS 2 2) :=
  containsUnavoidableRepeatPattern_of_uniform (by decide)
    modifiedExtremalS_two_two_containsUniformRepeatPattern

end ModifiedConstruction

end Papers.arxiv_2510_23573

end
