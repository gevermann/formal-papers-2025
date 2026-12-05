module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02715.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Factorial Upper Bound for the Restaurant Supply Problem

Formalizes Section 2 of Mats Bierwirth, Julia Hütte, Patrick Schnider, and Bettina Speckmann,
"Bounds for $k$-centers of point sets under $L_{\infty}$-bottleneck distance" (`arXiv:2503.02715`):

- **Permutation annotations** (`main.tex:90`): `xOrderPerm`, `yOrderPerm`, and `chainPerm`.
- **Lemma 2.2** (`\label{lem:UpperBound}`, `main.tex:92-107`):
  `dist_le_two_mul_of_same_chainPerm`.
- **Theorem 2.1** (`\label{thm:upper_bound}`, `main.tex:86-88, 109-111`):
  `satisfiableByK_factorial_of_pairwiseSatisfiable`.
-/

public section

namespace Papers.arxiv_2503_02715

section PermutationAnnotation

/-- Permutation ordering the `m` stores of a chain `R` from left to right by `x`-coordinate
(breaking ties consistently via `Tuple.sort`, `main.tex:90`). -/
noncomputable def xOrderPerm {m : ℕ} (R : Fin m → ℝ × ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun j ↦ (R j).1)

/-- Permutation ordering the `m` stores of a chain `R` from bottom to top by `y`-coordinate
(breaking ties consistently via `Tuple.sort`, `main.tex:90`). -/
noncomputable def yOrderPerm {m : ℕ} (R : Fin m → ℝ × ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun j ↦ (R j).2)

/-- The permutation `π` of a restaurant chain `R` obtained by annotating stores from left to right
with `1, …, m` and enumerating them from bottom to top (`main.tex:90`). -/
noncomputable def chainPerm {m : ℕ} (R : Fin m → ℝ × ℝ) : Equiv.Perm (Fin m) :=
  (yOrderPerm R).trans (xOrderPerm R).symm

/-- One-sided coordinate separation bound: if two monotone orderings `o₁, o₂` of real sequences
`f₁, f₂` admit a bijection `τ` with pointwise difference at most `2 * δ`, then matching elements of
the same rank `r` also differ by at most `2 * δ`. -/
private lemma coord_sub_le_two_mul {m : ℕ} {δ : ℝ} {f₁ f₂ : Fin m → ℝ}
    {o₁ o₂ : Equiv.Perm (Fin m)} (ho₁ : Monotone (f₁ ∘ o₁)) (ho₂ : Monotone (f₂ ∘ o₂))
    {τ : Equiv.Perm (Fin m)} (hτ : ∀ t : Fin m, |f₁ (τ t) - f₂ t| ≤ 2 * δ) (r : Fin m) :
    f₂ (o₂ r) - f₁ (o₁ r) ≤ 2 * δ := by
  by_contra hgt
  push Not at hgt
  let U₂ : Finset (Fin m) := Finset.univ.filter fun t ↦ r ≤ o₂.symm t
  let V₁ : Finset (Fin m) := Finset.univ.filter fun u ↦ r < o₁.symm u
  have hsub : U₂.image τ ⊆ V₁ := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have hrt : r ≤ o₂.symm t := (Finset.mem_filter.mp ht).2
    have hf₂ : f₂ (o₂ r) ≤ f₂ t := by
      simpa using ho₂ hrt
    have hdiff : f₂ t - f₁ (τ t) ≤ 2 * δ := by
      have h1 := (abs_le.mp (hτ t)).1
      linarith
    have hlt : f₁ (o₁ r) < f₁ (τ t) := by linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hle
    push Not at hle
    have hf₁ : f₁ (τ t) ≤ f₁ (o₁ r) := by
      simpa using ho₁ hle
    linarith
  have hcard_le : U₂.card ≤ V₁.card := by
    calc U₂.card = (U₂.image τ).card := (Finset.card_image_of_injective _ τ.injective).symm
      _ ≤ V₁.card := Finset.card_le_card hsub
  have hU₂_eq : U₂ = (Finset.univ.filter fun k : Fin m ↦ r ≤ k).map o₂.toEmbedding := by
    ext t
    simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨o₂.symm t, h, o₂.apply_symm_apply t⟩,
      fun ⟨k, hk, hkt⟩ ↦ by simpa [← hkt] using hk⟩
  have hV₁_eq : V₁ = (Finset.univ.filter fun k : Fin m ↦ r < k).map o₁.toEmbedding := by
    ext u
    simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨o₁.symm u, h, o₁.apply_symm_apply u⟩,
      fun ⟨k, hk, hku⟩ ↦ by simpa [← hku] using hk⟩
  have hssub : (Finset.univ.filter fun k : Fin m ↦ r < k) ⊂
      (Finset.univ.filter fun k : Fin m ↦ r ≤ k) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hk).2⟩
    · have hr : r ∈ Finset.univ.filter (fun k : Fin m ↦ r ≤ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [← heq] at hr
      exact lt_irrefl r (Finset.mem_filter.mp hr).2
  have hlt_card : V₁.card < U₂.card := by
    rw [hU₂_eq, hV₁_eq, Finset.card_map, Finset.card_map]
    exact Finset.card_lt_card hssub
  omega

private lemma abs_coord_sub_le_two_mul {m : ℕ} {δ : ℝ} {f₁ f₂ : Fin m → ℝ}
    {o₁ o₂ : Equiv.Perm (Fin m)} (ho₁ : Monotone (f₁ ∘ o₁)) (ho₂ : Monotone (f₂ ∘ o₂))
    {τ : Equiv.Perm (Fin m)} (hτ : ∀ t : Fin m, |f₁ (τ t) - f₂ t| ≤ 2 * δ) (r : Fin m) :
    |f₁ (o₁ r) - f₂ (o₂ r)| ≤ 2 * δ := by
  have hτ_symm : ∀ t : Fin m, |f₂ (τ.symm t) - f₁ t| ≤ 2 * δ := by
    intro t
    have h := hτ (τ.symm t)
    rw [Equiv.apply_symm_apply, abs_sub_comm] at h
    exact h
  have h1 : f₂ (o₂ r) - f₁ (o₁ r) ≤ 2 * δ := coord_sub_le_two_mul ho₁ ho₂ hτ r
  have h2 : f₁ (o₁ r) - f₂ (o₂ r) ≤ 2 * δ := coord_sub_le_two_mul ho₂ ho₁ hτ_symm r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Lemma 2.2** (`\label{lem:UpperBound}`, `main.tex:92-107`): if two restaurant chains `R₁, R₂`
in `(ℝ × ℝ, L_∞)` have the same permutation `chainPerm R₁ = chainPerm R₂` and can be `δ`-satisfied
by a single supermarket chain, then any two stores annotated with the same left-to-right index `j`
have $L_\infty$-distance at most `2 * δ`. -/
theorem dist_le_two_mul_of_same_chainPerm {m : ℕ} {δ : ℝ} {R₁ R₂ : Fin m → ℝ × ℝ}
    (hperm : chainPerm R₁ = chainPerm R₂)
    (hpair : ∃ s : Fin m → ℝ × ℝ, SatisfiesChain δ R₁ s ∧ SatisfiesChain δ R₂ s)
    (j : Fin m) :
    dist (R₁ (xOrderPerm R₁ j)) (R₂ (xOrderPerm R₂ j)) ≤ 2 * δ := by
  obtain ⟨s, h₁, h₂⟩ := hpair
  obtain ⟨τ, hτ⟩ := exists_perm_dist_le_two_mul_of_common_supermarket h₁ h₂
  rw [dist_plane_le_iff]
  have hx : |(R₁ (xOrderPerm R₁ j)).1 - (R₂ (xOrderPerm R₂ j)).1| ≤ 2 * δ :=
    abs_coord_sub_le_two_mul (Tuple.monotone_sort (fun t ↦ (R₁ t).1))
      (Tuple.monotone_sort (fun t ↦ (R₂ t).1))
      (fun t ↦ (dist_plane_le_iff.mp (hτ t)).1) j
  let k : Fin m := (chainPerm R₁).symm j
  have hk₁ : yOrderPerm R₁ k = xOrderPerm R₁ j := by
    have h : xOrderPerm R₁ ((chainPerm R₁) k) = yOrderPerm R₁ k := by
      simp [chainPerm]
    simpa [k] using h.symm
  have hk₂ : yOrderPerm R₂ k = xOrderPerm R₂ j := by
    have h : xOrderPerm R₂ ((chainPerm R₂) k) = yOrderPerm R₂ k := by
      simp [chainPerm]
    rw [← hperm] at h
    simpa [k] using h.symm
  have hy : |(R₁ (xOrderPerm R₁ j)).2 - (R₂ (xOrderPerm R₂ j)).2| ≤ 2 * δ := by
    rw [← hk₁, ← hk₂]
    exact abs_coord_sub_le_two_mul (Tuple.monotone_sort (fun t ↦ (R₁ t).2))
      (Tuple.monotone_sort (fun t ↦ (R₂ t).2))
      (fun t ↦ (dist_plane_le_iff.mp (hτ t)).2) k
  exact ⟨hx, hy⟩

/-- **Theorem 2.1** (`\label{thm:upper_bound}`, `main.tex:86-88, 109-111`): let `R` be `n`
restaurant chains with `m` stores each in `(ℝ × ℝ, L_∞)` such that any two of them can be
`δ`-satisfied by a single supermarket chain. Then all `n` chains can be `δ`-satisfied by
`k = m!` supermarket chains. -/
theorem satisfiableByK_factorial_of_pairwiseSatisfiable {n m : ℕ} {δ : ℝ}
    {R : Fin n → Fin m → ℝ × ℝ} (hpair : PairwiseSatisfiable δ R) :
    SatisfiableByK δ R m.factorial := by
  classical
  let e : Equiv.Perm (Fin m) ≃ Fin m.factorial :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])
  have hgroup : ∀ c : Fin m.factorial, ∃ sc : Fin m → ℝ × ℝ,
      ∀ i : Fin n, e (chainPerm (R i)) = c → SatisfiesChain δ (R i) sc := by
    intro c
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ e (chainPerm (R i)) = c
    by_cases hne : S.Nonempty
    · have : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have hcoord : ∀ j : Fin m, ∃ pt : ℝ × ℝ,
          ∀ a : S, dist pt (R a.1 (xOrderPerm (R a.1) j)) ≤ δ := by
        intro j
        refine helly_boxes_plane (P := fun a : S ↦ R a.1 (xOrderPerm (R a.1) j)) fun a b ↦ ?_
        have ha : e (chainPerm (R a.1)) = c := (Finset.mem_filter.mp a.2).2
        have hb : e (chainPerm (R b.1)) = c := (Finset.mem_filter.mp b.2).2
        have hperm : chainPerm (R a.1) = chainPerm (R b.1) := e.injective (ha.trans hb.symm)
        exact dist_le_two_mul_of_same_chainPerm hperm (hpair a.1 b.1) j
      choose sc hsc using hcoord
      refine ⟨sc, fun i hi ↦ ⟨xOrderPerm (R i), fun j ↦ ?_⟩⟩
      exact hsc j ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    · refine ⟨fun _ ↦ (0, 0), fun i hi ↦ ?_⟩
      exact False.elim (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  choose s hs using hgroup
  exact ⟨fun i ↦ e (chainPerm (R i)), s, fun i ↦ hs (e (chainPerm (R i))) i rfl⟩

/-- Non-degenerate non-vacuity witness for Theorem 2.1 on `n = 3` distinct chains of `m = 2`
stores (a single city) satisfied by `2! = 2` supermarket chains. -/
theorem exists_upperBound_nondegenerate_witness :
    ∃ (R : Fin 3 → Fin 2 → ℝ × ℝ),
      PairwiseSatisfiable (1 : ℝ) R ∧ SatisfiableByK (1 : ℝ) R (Nat.factorial 2) := by
  let R : Fin 3 → Fin 2 → ℝ × ℝ := fun i j ↦
    match i.1, j.1 with
    | 0, 0 => (0, 2)
    | 0, _ => (0, -2)
    | 1, 0 => (2, 1)
    | 1, _ => (-2, -1)
    | _, 0 => (2, -1)
    | _, _ => (-2, 1)
  have hpair : PairwiseSatisfiable (1 : ℝ) R := by
    intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂
    · refine ⟨R 0, ⟨Equiv.refl _, fun j ↦ by simp⟩, ⟨Equiv.refl _, fun j ↦ by simp⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (1, 1) else (-1, -1),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (-1, 1) else (1, -1),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩,
        ⟨Equiv.swap 0 1, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (1, 1) else (-1, -1),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩⟩
    · refine ⟨R 1, ⟨Equiv.refl _, fun j ↦ by simp⟩, ⟨Equiv.refl _, fun j ↦ by simp⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (2, 0) else (-2, 0),
        ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> (rw [dist_plane_le_iff]; simp [R])⟩,
        ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> (rw [dist_plane_le_iff]; simp [R])⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (-1, 1) else (1, -1),
        ⟨Equiv.swap 0 1, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;> (rw [dist_plane_le_iff]; simp [R]; norm_num)⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (2, 0) else (-2, 0),
        ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> (rw [dist_plane_le_iff]; simp [R])⟩,
        ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> (rw [dist_plane_le_iff]; simp [R])⟩⟩
    · refine ⟨R 2, ⟨Equiv.refl _, fun j ↦ by simp⟩, ⟨Equiv.refl _, fun j ↦ by simp⟩⟩
  exact ⟨R, hpair, satisfiableByK_factorial_of_pairwiseSatisfiable hpair⟩

end PermutationAnnotation

end Papers.arxiv_2503_02715
