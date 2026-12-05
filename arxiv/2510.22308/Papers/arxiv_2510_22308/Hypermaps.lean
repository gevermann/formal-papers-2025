module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.RibbonGraphs

import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Bipartite Ribbon Graphs and Combinatorial Hypermaps

Formalization of the Section 3 preamble of Rahman, Munoz George, and Mingo (`arXiv:2510.22308`,
2025-10-25): the black/white bipartition `B(n)` / `W(n)` of quarter-edges, bipartite orientable
(`ã_{g,p}(n)`) and non-orientable (`b̃_{k,p}(n)`) ribbon graphs (Definition 10), orientable
(`â_{g,p}(n)`) and non-orientable (`b̂_{k,p}(n)`) combinatorial hypermaps (Definition 11), and
the bijections `ã_{g,p}(n) ≃ â_{g,p}(n)` and `b̃_{k,p}(n) ≃ b̂_{k,p}(n)` (Lemma 3).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `isPosBlack`, `isPosWhite`, `isPosBlack_tau0_iff`, `isPosBlack_tau2_iff`: black (`B(n)`) and
  white (`W(n)`) quarter-edges on `Fin (2 * n) × Bool` and their behavior under `τ₀` and `τ₂`.
- `evenFinEquiv`, `oddFinEquiv`, `wToSigned`: identifications of even/odd indices with `Fin n` and
  white quarter-edges `W(n)` with `Fin n × Bool`.
- `bipartiteOrientableRibbonGraphs`, `bipartiteNonorientableRibbonGraphs`: bipartite ribbon graphs
  (Definition 10).
- `orientableHypermaps`, `nonorientableHypermaps`: combinatorial hypermaps (Definition 11).
- `bipartiteOrientableEquivHypermap`, `bipartiteNonorientableEquivHypermap`: Lemma 3 bijections.

## Source correspondence

- `AnnularPairings.tex` (`\label{s3}` preamble, lines 859–918):
  - `\label{def10}`: `isPosBlack`, `isPosWhite`, `bipartiteOrientableRibbonGraphs`,
    `bipartiteNonorientableRibbonGraphs`.
  - `\label{def11}`: `orientableHypermaps`, `nonorientableHypermaps`.
  - `\label{lemma3}`: `bipartiteOrientableEquivHypermap`, `bipartiteNonorientableEquivHypermap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti

private theorem orbitCount_subtype_add {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (P : α → Prop) (hP : ∀ x, P (σ x) ↔ P x) :
    TauCeti.orbitCount (σ.subtypePerm hP) +
      TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x)) =
      TauCeti.orbitCount σ := by
  classical
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ α := Equiv.sumCompl P
  have hσe : e.permCongr (Equiv.Perm.sumCongr (σ.subtypePerm hP)
      (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x))) = σ := by
    ext x; by_cases hx : P x <;> simp [e, Equiv.permCongr_apply, hx]
  rw [← Equiv.Perm.orbitCount_sumCongr, ← Equiv.orbitCount_permCongr e, hσe]

/-! ### Black/White Bipartition and Definitions 10–11 -/

section BipartiteAndHypermaps

/-- Black quarter-edges `B(n) = (2[n] - 1) ∪ (-2[n])` on `Fin (2 * n) × Bool`:
even 0-based indices with `true` (1-based positive odd) and odd 0-based indices with `false`
(1-based negative even). -/
@[expose] def isPosBlack (n : ℕ) (x : Fin (2 * n) × Bool) : Prop := x.2 = decide (Even x.1.1)

/-- Definitional equality for `isPosBlack`. -/
theorem isPosBlack_def (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosBlack n x = (x.2 = decide (Even x.1.1)) := rfl

/-- Characterization of `isPosBlack`. -/
@[simp, grind =] theorem isPosBlack_iff (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosBlack n x ↔ x.2 = decide (Even x.1.1) := Iff.rfl

/-- Decidability of `isPosBlack`. -/
instance instDecidablePredIsPosBlack (n : ℕ) : DecidablePred (isPosBlack n) := fun x ↦
  inferInstanceAs (Decidable (x.2 = decide (Even x.1.1)))

/-- White quarter-edges `W(n) = 2[n] ∪ (1 - 2[n])` on `Fin (2 * n) × Bool`, the complement of
`B(n)`. -/
@[expose] def isPosWhite (n : ℕ) (x : Fin (2 * n) × Bool) : Prop := ¬ isPosBlack n x

/-- Definitional equality for `isPosWhite`. -/
theorem isPosWhite_def (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosWhite n x = ¬ isPosBlack n x := rfl

/-- Characterization of `isPosWhite`. -/
@[simp, grind =] theorem isPosWhite_iff (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosWhite n x ↔ ¬ isPosBlack n x := Iff.rfl

/-- Decidability of `isPosWhite`. -/
instance instDecidablePredIsPosWhite (n : ℕ) : DecidablePred (isPosWhite n) := fun x ↦
  inferInstanceAs (Decidable (¬ isPosBlack n x))

/-- `tau0 (2 * n)` swaps black and white quarter-edges. -/
theorem isPosBlack_tau0_iff (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosBlack n (tau0 (2 * n) x) ↔ ¬ isPosBlack n x := by rcases x with ⟨i, (_ | _)⟩ <;> simp

/-- `tau0 (2 * n)` sends white quarter-edges to black ones and conversely. -/
theorem isPosWhite_tau0_iff (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosWhite n (tau0 (2 * n) x) ↔ isPosBlack n x := by
  rw [isPosWhite_iff, isPosBlack_tau0_iff, not_not]

private theorem val_finRotate_eq_ite {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if i.1 + 1 = m then 0 else i.1 + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    by_cases h : i.1 + 1 = k + 1
    · have hl : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hl, finRotate_last]; simp
    · have hlt : i.1 < k := by omega
      have heq : (⟨i.1, hlt.trans_le k.le_succ⟩ : Fin (k + 1)) = i := rfl
      rw [← heq, finRotate_of_lt hlt]; simp; omega

private theorem even_finRotate_two_mul {n : ℕ} (i : Fin (2 * n)) :
    Even (finRotate (2 * n) i).1 ↔ ¬ Even i.1 := by
  rw [val_finRotate_eq_ite]; split_ifs with h
  · have hn : 0 < n := by omega
    simp [Nat.not_even_iff_odd.2 (⟨n - 1, by omega⟩ : Odd i.1)]
  · simp [Nat.even_add_one]

private theorem even_finRotate_symm_two_mul {n : ℕ} (i : Fin (2 * n)) :
    Even ((finRotate (2 * n)).symm i).1 ↔ ¬ Even i.1 := by
  have h := even_finRotate_two_mul ((finRotate (2 * n)).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact ⟨fun h1 h2 ↦ (h.mp h2) h1, fun h1 ↦ by_contra fun h2 ↦ h1 (h.mpr h2)⟩

/-- `tau2 (2 * n)` preserves black quarter-edges. -/
theorem isPosBlack_tau2_iff (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosBlack n (tau2 (2 * n) x) ↔ isPosBlack n x := by
  rcases x with ⟨i, (_ | _)⟩
  · simp only [isPosBlack_iff, tau2_apply_false, eq_comm (a := true), eq_comm (a := false),
      decide_eq_true_eq, decide_eq_false_iff_not]
    exact even_finRotate_two_mul i
  · simp only [isPosBlack_iff, tau2_apply_true, eq_comm (a := false), eq_comm (a := true),
      decide_eq_false_iff_not, decide_eq_true_eq]
    have h := even_finRotate_symm_two_mul i
    exact ⟨fun h1 ↦ by_contra fun h2 ↦ h1 (h.mpr h2), fun h1 h2 ↦ (h.mp h2) h1⟩

/-- `tau2 (2 * n)` preserves white quarter-edges. -/
theorem isPosWhite_tau2_iff (n : ℕ) (x : Fin (2 * n) × Bool) :
    isPosWhite n (tau2 (2 * n) x) ↔ isPosWhite n x := not_congr (isPosBlack_tau2_iff n x)

private theorem perm_mapsTo_iff {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (P : α → Prop) (hP : ∀ x, P x → P (σ x)) (x : α) : P (σ x) ↔ P x := by
  classical
  let _ := Fintype.ofFinite α
  refine ⟨fun hσx ↦ ?_, hP x⟩
  let s := (Finset.univ : Finset α).filter P
  have hsub : s.image σ ⊆ s := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP z (Finset.mem_filter.1 hz).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ σ.injective])
  have hmem : σ x ∈ s.image σ := by rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hσx⟩
  rcases Finset.mem_image.1 hmem with ⟨y, hy, hyx⟩
  rw [← σ.injective hyx]; exact (Finset.mem_filter.1 hy).2

/-- Equivalence between `Fin n` and the even indices of `Fin (2 * n)` (`k ↦ 2 * k`). -/
@[expose] def evenFinEquiv (n : ℕ) : Fin n ≃ {a : Fin (2 * n) // Even a.1} where
  toFun k := ⟨⟨2 * k.1, by have hk := k.isLt; omega⟩, ⟨k.1, by dsimp; omega⟩⟩
  invFun a := ⟨a.1.1 / 2, by have ha := a.1.isLt; omega⟩
  left_inv k := Fin.ext (by simp)
  right_inv a := by
    obtain ⟨⟨v, hv⟩, ⟨r, hr⟩⟩ := a; exact Subtype.ext (Fin.ext (by dsimp at hr ⊢; omega))

/-- Equivalence between `Fin n` and the odd indices of `Fin (2 * n)` (`k ↦ 2 * k + 1`). -/
@[expose] def oddFinEquiv (n : ℕ) : Fin n ≃ {a : Fin (2 * n) // Odd a.1} where
  toFun k := ⟨⟨2 * k.1 + 1, by have hk := k.isLt; omega⟩, ⟨k.1, rfl⟩⟩
  invFun a := ⟨a.1.1 / 2, by have ha := a.1.isLt; omega⟩
  left_inv k := Fin.ext (by simp; omega)
  right_inv a := by
    obtain ⟨⟨v, hv⟩, ⟨r, hr⟩⟩ := a; exact Subtype.ext (Fin.ext (by dsimp at hr ⊢; omega))

private theorem odd_to_even_bijection {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) (a : Fin (2 * n)) :
    Even (π a).1 ↔ Odd a.1 := by
  let sOdd := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Odd x.1
  let sEven := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Even x.1
  have hcardOdd : sOdd.card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (oddFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hcardEven : sEven.card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (evenFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hsub : sOdd.image π ⊆ sEven := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hodd z (Finset.mem_filter.1 hz).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ π.injective, hcardOdd, hcardEven])
  refine ⟨fun hπa ↦ ?_, hodd a⟩
  have hmem : π a ∈ sOdd.image π := by rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hπa⟩
  rcases Finset.mem_image.1 hmem with ⟨z, hz, hza⟩
  rw [← π.injective hza]; exact (Finset.mem_filter.1 hz).2

/-- If `π` maps every odd index of `Fin (2 * n)` to an even index, then `π⁻¹ * finRotate (2 * n)`
preserves parity (`Even`). -/
theorem even_inv_mul_finRotate_iff_of_odd {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) (a : Fin (2 * n)) :
    Even ((π⁻¹ * finRotate (2 * n)) a).1 ↔ Even a.1 := by
  have hbij := odd_to_even_bijection hodd
  have hinv : ∀ b : Fin (2 * n), Odd (π⁻¹ b).1 ↔ Even b.1 :=
    fun b ↦ by simpa using (hbij (π⁻¹ b)).symm
  rw [Equiv.Perm.mul_apply, ← Nat.not_odd_iff_even, hinv, even_finRotate_two_mul, not_not]

/-- If `τ₁` maps `B(n)` to `B(n)`, then `tau2 (2 * n) * τ₁` preserves `W(n)`. -/
theorem isPosWhite_tau2_mul_iff_of_black {n : ℕ} {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hB : ∀ x, isPosBlack n x → isPosBlack n (τ₁ x)) (x : Fin (2 * n) × Bool) :
    isPosWhite n ((tau2 (2 * n) * τ₁) x) ↔ isPosWhite n x := by
  rw [Equiv.Perm.mul_apply, isPosWhite_tau2_iff, isPosWhite_iff, isPosWhite_iff]
  exact not_congr (perm_mapsTo_iff τ₁ (isPosBlack n) hB x)

/-- **Definition 10 (`ã_{g,p}(n)`, bipartite orientable ribbon graphs)**: genus-`g` orientable
ribbon graphs on `2 * n` half-edges sending odd 0-based indices (`2[n]`) to even 0-based indices
(`2[n] - 1`) whose boundary permutation `π⁻¹ * finRotate (2 * n)` has `p` cycles on the even
0-based indices. -/
@[expose] def bipartiteOrientableRibbonGraphs (g p n : ℕ) : Set (Equiv.Perm (Fin (2 * n))) :=
  {π : Equiv.Perm (Fin (2 * n)) | π ∈ orientableRibbonGraphs g (2 * n) ∧
    ∃ hodd : (∀ a : Fin (2 * n), Odd a.1 → Even (π a).1),
      TauCeti.orbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
        (even_inv_mul_finRotate_iff_of_odd hodd)) = p}

/-- Membership characterization for `bipartiteOrientableRibbonGraphs`. -/
@[simp, grind =] theorem mem_bipartiteOrientableRibbonGraphs_iff {g p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} :
    π ∈ bipartiteOrientableRibbonGraphs g p n ↔
      π ∈ orientableRibbonGraphs g (2 * n) ∧ (∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) ∧
        ∀ h : (∀ a : Fin (2 * n), Even ((π⁻¹ * finRotate (2 * n)) a).1 ↔ Even a.1),
          TauCeti.orbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1) h) =
            p :=
  ⟨fun ⟨hm, ho, hc⟩ ↦ ⟨hm, ho, fun _ ↦ hc⟩, fun ⟨hm, ho, hc⟩ ↦ ⟨hm, ho, hc _⟩⟩

/-- Decidability of membership in `bipartiteOrientableRibbonGraphs`. -/
instance instDecidablePredMemBipartiteOrientableRibbonGraphs (g p n : ℕ) :
    DecidablePred (· ∈ bipartiteOrientableRibbonGraphs g p n) := fun π ↦
  decidable_of_iff (π ∈ orientableRibbonGraphs g (2 * n) ∧
      ∃ hodd : (∀ a : Fin (2 * n), Odd a.1 → Even (π a).1),
        computedOrbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
          (even_inv_mul_finRotate_iff_of_odd hodd)) = p)
    (by
      dsimp only; rw [mem_bipartiteOrientableRibbonGraphs_iff]; constructor
      · rintro ⟨hm, ho, hc⟩; exact ⟨hm, ho, fun _ ↦ by rwa [← computedOrbitCount_eq_orbitCount]⟩
      · rintro ⟨hm, ho, hc⟩; exact ⟨hm, ho, by rw [computedOrbitCount_eq_orbitCount]; exact hc _⟩)

/-- **Definition 10 (`b̃_{k,p}(n)`, bipartite non-orientable ribbon graphs)**: Euler genus-`k`
non-orientable ribbon graphs on `2 * n` half-edges preserving black quarter-edges `B(n)` such
that `(tau2 (2 * n) * τ₁)|_{W(n)}` has `2 * p` cycles. -/
@[expose] def bipartiteNonorientableRibbonGraphs (k p n : ℕ) :
    Set (Equiv.Perm (Fin (2 * n) × Bool)) :=
  {τ₁ : Equiv.Perm (Fin (2 * n) × Bool) | τ₁ ∈ nonorientableRibbonGraphs k (2 * n) ∧
    ∃ hB : (∀ x, isPosBlack n x → isPosBlack n (τ₁ x)),
      TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ isPosWhite n x)
        (isPosWhite_tau2_mul_iff_of_black hB)) = 2 * p}

/-- Membership characterization for `bipartiteNonorientableRibbonGraphs`. -/
@[simp, grind =] theorem mem_bipartiteNonorientableRibbonGraphs_iff {k p n : ℕ}
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)} :
    τ₁ ∈ bipartiteNonorientableRibbonGraphs k p n ↔
      τ₁ ∈ nonorientableRibbonGraphs k (2 * n) ∧
        (∀ x, isPosBlack n x → isPosBlack n (τ₁ x)) ∧
        ∀ h : (∀ x, isPosWhite n ((tau2 (2 * n) * τ₁) x) ↔ isPosWhite n x),
          TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ isPosWhite n x) h) =
            2 * p :=
  ⟨fun ⟨hm, hB, hc⟩ ↦ ⟨hm, hB, fun _ ↦ hc⟩, fun ⟨hm, hB, hc⟩ ↦ ⟨hm, hB, hc _⟩⟩

/-- Decidability of membership in `bipartiteNonorientableRibbonGraphs`. -/
instance instDecidablePredMemBipartiteNonorientableRibbonGraphs (k p n : ℕ) :
    DecidablePred (· ∈ bipartiteNonorientableRibbonGraphs k p n) := fun τ₁ ↦
  decidable_of_iff (τ₁ ∈ nonorientableRibbonGraphs k (2 * n) ∧
      ∃ hB : (∀ x, isPosBlack n x → isPosBlack n (τ₁ x)),
        computedOrbitCount ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ isPosWhite n x)
          (isPosWhite_tau2_mul_iff_of_black hB)) = 2 * p)
    (by
      dsimp only; rw [mem_bipartiteNonorientableRibbonGraphs_iff]; constructor
      · rintro ⟨hm, hB, hc⟩; exact ⟨hm, hB, fun _ ↦ by rwa [← computedOrbitCount_eq_orbitCount]⟩
      · rintro ⟨hm, hB, hc⟩; exact ⟨hm, hB, by rw [computedOrbitCount_eq_orbitCount]; exact hc _⟩)

/-- **Definition 11 (`â_{g,p}(n)`, orientable combinatorial hypermaps)**: permutations `π` on
`Fin n` with `p` cycles such that `orbitCount (π⁻¹ * finRotate n) + p + 2 * g = n + 1`. -/
@[expose] def orientableHypermaps (g p n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) | TauCeti.orbitCount π = p ∧
    TauCeti.orbitCount (π⁻¹ * finRotate n) + p + 2 * g = n + 1}

/-- Membership characterization for `orientableHypermaps`. -/
@[simp, grind =] theorem mem_orientableHypermaps_iff {g p n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ orientableHypermaps g p n ↔
      TauCeti.orbitCount π = p ∧ TauCeti.orbitCount (π⁻¹ * finRotate n) + p + 2 * g = n + 1 :=
  Iff.rfl

/-- Decidability of membership in `orientableHypermaps`. -/
instance instDecidablePredMemOrientableHypermaps (g p n : ℕ) :
    DecidablePred (· ∈ orientableHypermaps g p n) := fun π ↦
  decidable_of_iff
    (computedOrbitCount π = p ∧ computedOrbitCount (π⁻¹ * finRotate n) + p + 2 * g = n + 1)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Subtraction form of membership in `orientableHypermaps` when `p + 2 * g ≤ n + 1`. -/
theorem mem_orientableHypermaps_iff_sub {g p n : ℕ} (h : p + 2 * g ≤ n + 1)
    {π : Equiv.Perm (Fin n)} :
    π ∈ orientableHypermaps g p n ↔
      TauCeti.orbitCount π = p ∧ TauCeti.orbitCount (π⁻¹ * finRotate n) = n + 1 - p - 2 * g := by
  rw [mem_orientableHypermaps_iff]
  exact and_congr_right fun _ ↦ ⟨fun h1 ↦ by omega, fun h1 ↦ by omega⟩

/-- **Definition 11 (`b̂_{k,p}(n)`, non-orientable combinatorial hypermaps)**: permutations `τ₁` on
`Fin n × Bool` with `2 * p` cycles satisfying
`orbitCount (tildeOne n * τ₁) + 2 * p + 2 * k = 2 * n + 2`, `tau0 n * τ₁ * tau0 n = τ₁⁻¹`,
`tau0 n * τ₁` fixed-point-free, and `∃ a : Fin n, (τ₁ (a, true)).2 = false`. -/
@[expose] def nonorientableHypermaps (k p n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {τ₁ : Equiv.Perm (Fin n × Bool) | TauCeti.orbitCount τ₁ = 2 * p ∧
    TauCeti.orbitCount (tildeOne n * τ₁) + 2 * p + 2 * k = 2 * n + 2 ∧
    tau0 n * τ₁ * tau0 n = τ₁⁻¹ ∧ (∀ x, (tau0 n * τ₁) x ≠ x) ∧
    ∃ a : Fin n, (τ₁ (a, true)).2 = false}

/-- Membership characterization for `nonorientableHypermaps`. -/
@[simp, grind =] theorem mem_nonorientableHypermaps_iff {k p n : ℕ}
    {τ₁ : Equiv.Perm (Fin n × Bool)} :
    τ₁ ∈ nonorientableHypermaps k p n ↔
      TauCeti.orbitCount τ₁ = 2 * p ∧
        TauCeti.orbitCount (tildeOne n * τ₁) + 2 * p + 2 * k = 2 * n + 2 ∧
        tau0 n * τ₁ * tau0 n = τ₁⁻¹ ∧ (∀ x, (tau0 n * τ₁) x ≠ x) ∧
        ∃ a : Fin n, (τ₁ (a, true)).2 = false := Iff.rfl

/-- Decidability of membership in `nonorientableHypermaps`. -/
instance instDecidablePredMemNonorientableHypermaps (k p n : ℕ) :
    DecidablePred (· ∈ nonorientableHypermaps k p n) := fun τ₁ ↦
  decidable_of_iff (computedOrbitCount τ₁ = 2 * p ∧
      computedOrbitCount (tildeOne n * τ₁) + 2 * p + 2 * k = 2 * n + 2 ∧
      tau0 n * τ₁ * tau0 n = τ₁⁻¹ ∧ (∀ x, (tau0 n * τ₁) x ≠ x) ∧
      ∃ a : Fin n, (τ₁ (a, true)).2 = false)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Subtraction form of membership in `nonorientableHypermaps` when `p + k ≤ n + 1`. -/
theorem mem_nonorientableHypermaps_iff_sub {k p n : ℕ} (h : p + k ≤ n + 1)
    {τ₁ : Equiv.Perm (Fin n × Bool)} :
    τ₁ ∈ nonorientableHypermaps k p n ↔
      TauCeti.orbitCount τ₁ = 2 * p ∧
        TauCeti.orbitCount (tildeOne n * τ₁) = 2 * (n + 1 - p - k) ∧
        tau0 n * τ₁ * tau0 n = τ₁⁻¹ ∧ (∀ x, (tau0 n * τ₁) x ≠ x) ∧
        ∃ a : Fin n, (τ₁ (a, true)).2 = false := by
  rw [mem_nonorientableHypermaps_iff]
  exact and_congr_right fun _ ↦ and_congr ⟨fun h1 ↦ by omega, fun h1 ↦ by omega⟩ Iff.rfl

end BipartiteAndHypermaps

/-! ### Lemma 3: Orientable and Non-Orientable Bipartite Ribbon Graph Bijections -/

section Lemma3

private theorem finRotate_evenFinEquiv {n : ℕ} (k : Fin n) :
    finRotate (2 * n) (evenFinEquiv n k).1 = (oddFinEquiv n k).1 := by
  apply Fin.ext; have hk := k.isLt; dsimp [evenFinEquiv, oddFinEquiv]
  rw [val_finRotate_eq_ite]; simp; omega

private theorem finRotate_oddFinEquiv {n : ℕ} (k : Fin n) :
    finRotate (2 * n) (oddFinEquiv n k).1 = (evenFinEquiv n (finRotate n k)).1 := by
  apply Fin.ext; have hk := k.isLt; dsimp [evenFinEquiv, oddFinEquiv]
  rw [val_finRotate_eq_ite, val_finRotate_eq_ite]; simp; split_ifs <;> omega

private theorem finRotate_symm_evenFinEquiv {n : ℕ} (k : Fin n) :
    (finRotate (2 * n)).symm (evenFinEquiv n k).1 = (oddFinEquiv n ((finRotate n).symm k)).1 :=
  (finRotate (2 * n)).injective (by rw [Equiv.apply_symm_apply, finRotate_oddFinEquiv,
    Equiv.apply_symm_apply])

private theorem finRotate_symm_oddFinEquiv {n : ℕ} (k : Fin n) :
    (finRotate (2 * n)).symm (oddFinEquiv n k).1 = (evenFinEquiv n k).1 :=
  (finRotate (2 * n)).injective (by rw [Equiv.apply_symm_apply, finRotate_evenFinEquiv])

private theorem orientable_hypermap_orbitCount {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hpm : TauCeti.IsPerfectMatching π) (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) :
    TauCeti.orbitCount (π⁻¹ * finRotate (2 * n)) =
      TauCeti.orbitCount ((evenFinEquiv n).symm.permCongr
        ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
          (even_inv_mul_finRotate_iff_of_odd hodd))) +
      TauCeti.orbitCount (((evenFinEquiv n).symm.permCongr
        ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
          (even_inv_mul_finRotate_iff_of_odd hodd)))⁻¹ * finRotate n) := by
  have hpresE := even_inv_mul_finRotate_iff_of_odd hodd
  set π' := (evenFinEquiv n).symm.permCongr
    ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1) hpresE)
  have hinvπ : π⁻¹ = π := inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hpm.apply_apply x])
  have hpresO : ∀ a : Fin (2 * n), Odd ((π⁻¹ * finRotate (2 * n)) a).1 ↔ Odd a.1 := fun a ↦ by
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]; exact not_congr (hpresE a)
  have hπ'k : ∀ k : Fin n, (evenFinEquiv n (π' k)).1 = π (oddFinEquiv n k).1 := fun k ↦ by
    simp only [π', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinvπ, finRotate_evenFinEquiv]
  have hconjO : (oddFinEquiv n).symm.permCongr
      ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Odd a.1) hpresO) =
      π'⁻¹ * finRotate n := by
    ext1 k; apply (oddFinEquiv n).injective; apply Subtype.ext
    have h1 : (oddFinEquiv n ((oddFinEquiv n).symm.permCongr
        ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Odd a.1) hpresO) k)).1 =
        π (evenFinEquiv n (finRotate n k)).1 := by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinvπ, finRotate_oddFinEquiv]
    have h2 := congrArg π (hπ'k (π'⁻¹ (finRotate n k)))
    rw [← Equiv.Perm.mul_apply π' π'⁻¹, mul_inv_cancel, Equiv.Perm.one_apply,
      hpm.apply_apply] at h2
    exact h1.trans h2
  have hsplit := orbitCount_subtype_add (π⁻¹ * finRotate (2 * n)) (fun a ↦ Even a.1) hpresE
  let enot : {a : Fin (2 * n) // ¬ Even a.1} ≃ {a : Fin (2 * n) // Odd a.1} :=
    Equiv.subtypeEquivRight fun _ ↦ Nat.not_even_iff_odd
  have hsub : enot.permCongr ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ ¬ Even a.1)
      fun a ↦ not_congr (hpresE a)) =
      (π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Odd a.1) hpresO := by
    ext ⟨a, ha⟩; rfl
  have hcO : TauCeti.orbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm
      (p := fun a ↦ ¬ Even a.1) fun a ↦ not_congr (hpresE a)) =
      TauCeti.orbitCount (π'⁻¹ * finRotate n) := by
    rw [← Equiv.orbitCount_permCongr enot, hsub, ← Equiv.orbitCount_permCongr (oddFinEquiv n).symm,
      hconjO]
  rw [← hsplit, Equiv.orbitCount_permCongr, hcO]

private def hypermapToBipartiteFn {n : ℕ} (π' : Equiv.Perm (Fin n)) (a : Fin (2 * n)) :
    Fin (2 * n) :=
  if h : Even a.1 then (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩))).1
  else (evenFinEquiv n (π' ((oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩))).1

private theorem hypermapToBipartiteFn_involutive {n : ℕ} (π' : Equiv.Perm (Fin n)) :
    Function.Involutive (hypermapToBipartiteFn π') := fun a ↦ by
  by_cases h : Even a.1
  · have h1 : hypermapToBipartiteFn π' a =
        (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩))).1 := dite_eq_left h
    have hodd : ¬ Even (hypermapToBipartiteFn π' a).1 := by
      rw [h1]; exact Nat.not_even_iff_odd.2 (oddFinEquiv n _).2
    have h2 : hypermapToBipartiteFn π' (hypermapToBipartiteFn π' a) =
        (evenFinEquiv n (π' ((oddFinEquiv n).symm
          ⟨hypermapToBipartiteFn π' a, Nat.not_even_iff_odd.1 hodd⟩))).1 := dite_eq_right hodd
    have hsub : (⟨hypermapToBipartiteFn π' a, Nat.not_even_iff_odd.1 hodd⟩ :
        {x : Fin (2 * n) // Odd x.1}) = oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩)) :=
      Subtype.ext h1
    rw [h2, hsub, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply π' π'⁻¹, mul_inv_cancel,
      Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  · have h1 : hypermapToBipartiteFn π' a =
        (evenFinEquiv n (π' ((oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩))).1 :=
      dite_eq_right h
    have hev : Even (hypermapToBipartiteFn π' a).1 := by rw [h1]; exact (evenFinEquiv n _).2
    have h2 : hypermapToBipartiteFn π' (hypermapToBipartiteFn π' a) =
        (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨hypermapToBipartiteFn π' a, hev⟩))).1 :=
      dite_eq_left hev
    have hsub : (⟨hypermapToBipartiteFn π' a, hev⟩ : {x : Fin (2 * n) // Even x.1}) =
        evenFinEquiv n (π' ((oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩)) :=
      Subtype.ext h1
    rw [h2, hsub, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply π'⁻¹ π', inv_mul_cancel,
      Equiv.Perm.one_apply, Equiv.apply_symm_apply]

private def hypermapToBipartitePerm {n : ℕ} (π' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  (hypermapToBipartiteFn_involutive π').toPerm (hypermapToBipartiteFn π')

private theorem hypermapToBipartitePerm_conj {n : ℕ} (π' : Equiv.Perm (Fin n)) :
    let π := hypermapToBipartitePerm π'
    let hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1 := fun a ha ↦ by
      have hnot : ¬ Even a.1 := Nat.not_even_iff_odd.2 ha
      change Even (hypermapToBipartiteFn π' a).1
      rw [hypermapToBipartiteFn, dite_eq_right hnot]; exact (evenFinEquiv n _).2
    TauCeti.IsPerfectMatching π ∧
      (evenFinEquiv n).symm.permCongr
        ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
          (even_inv_mul_finRotate_iff_of_odd hodd)) = π' := by
  intro π hodd
  have hpm : TauCeti.IsPerfectMatching π := by
    refine TauCeti.isPerfectMatching_iff.2 ⟨hypermapToBipartiteFn_involutive π', fun a ha ↦ ?_⟩
    by_cases h : Even a.1
    · have h1 : π a = (oddFinEquiv n (π'⁻¹ ((evenFinEquiv n).symm ⟨a, h⟩))).1 := dite_eq_left h
      have hodd' : Odd (π a).1 := h1 ▸ (oddFinEquiv n _).2
      rw [ha] at hodd'; exact Nat.not_even_iff_odd.2 hodd' h
    · have h1 := hodd a (Nat.not_even_iff_odd.1 h); rw [ha] at h1; exact h h1
  have hinvπ : π⁻¹ = π := inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hpm.apply_apply x])
  refine ⟨hpm, ?_⟩
  ext1 k; apply (evenFinEquiv n).injective; apply Subtype.ext
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinvπ, finRotate_evenFinEquiv]
  have hnot : ¬ Even ((oddFinEquiv n k).1 : Fin (2 * n)).1 :=
    Nat.not_even_iff_odd.2 (oddFinEquiv n k).2
  change hypermapToBipartiteFn π' (oddFinEquiv n k).1 = _
  rw [hypermapToBipartiteFn, dite_eq_right hnot]
  have hsub : (⟨(oddFinEquiv n k).1, Nat.not_even_iff_odd.1 hnot⟩ :
      {x : Fin (2 * n) // Odd x.1}) = oddFinEquiv n k := rfl
  rw [hsub, Equiv.symm_apply_apply]

private theorem hypermapToBipartitePerm_mem {g p n : ℕ} {π' : Equiv.Perm (Fin n)}
    (hπ' : π' ∈ orientableHypermaps g p n) :
    hypermapToBipartitePerm π' ∈ bipartiteOrientableRibbonGraphs g p n := by
  let π := hypermapToBipartitePerm π'
  have hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1 := fun a ha ↦ by
    have hnot : ¬ Even a.1 := Nat.not_even_iff_odd.2 ha
    change Even (hypermapToBipartiteFn π' a).1
    rw [hypermapToBipartiteFn, dite_eq_right hnot]; exact (evenFinEquiv n _).2
  obtain ⟨hpm, hconjE⟩ := hypermapToBipartitePerm_conj π'
  have hsplit := orientable_hypermap_orbitCount hpm hodd; rw [hconjE] at hsplit
  have hp : TauCeti.orbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
      (even_inv_mul_finRotate_iff_of_odd hodd)) = p := by
    rw [← Equiv.orbitCount_permCongr (evenFinEquiv n).symm, hconjE]; exact hπ'.1
  have hmemO : π ∈ orientableRibbonGraphs g (2 * n) := by
    rw [mem_orientableRibbonGraphs_iff, Nat.mul_div_right _ two_pos]
    exact ⟨hpm, by have h1 := hπ'.1; have h2 := hπ'.2; rw [hsplit, h1]; omega⟩
  exact (mem_bipartiteOrientableRibbonGraphs_iff).2 ⟨hmemO, hodd, fun _ ↦ hp⟩

/-- **Lemma 3 (Orientable case)**: bijection `ã_{g,p}(n) ≃ â_{g,p}(n)` sending `π` to the
hyperedge permutation `k ↦ ⟨(π ⟨2 * k + 1, ...⟩).1 / 2, ...⟩` (conjugate of
`(π⁻¹ * finRotate (2 * n))|_{Even}`). -/
def bipartiteOrientableEquivHypermap (g p n : ℕ) :
    bipartiteOrientableRibbonGraphs g p n ≃ orientableHypermaps g p n where
  toFun π :=
    ⟨(evenFinEquiv n).symm.permCongr
        ((π.1⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
          (even_inv_mul_finRotate_iff_of_odd
            ((mem_bipartiteOrientableRibbonGraphs_iff).1 π.2).2.1)), by
      have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 π.2
      have hpresE := even_inv_mul_finRotate_iff_of_odd hmem.2.1
      set π' := (evenFinEquiv n).symm.permCongr
        ((π.1⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1) hpresE)
      have hp : TauCeti.orbitCount π' = p := by
        dsimp only [π']; rw [Equiv.orbitCount_permCongr]; exact hmem.2.2 hpresE
      have hsplit := orientable_hypermap_orbitCount hmem.1.1 hmem.2.1
      change TauCeti.orbitCount (π.1⁻¹ * finRotate (2 * n)) =
          TauCeti.orbitCount π' + TauCeti.orbitCount (π'⁻¹ * finRotate n) at hsplit
      have h2 := hmem.1.2; rw [Nat.mul_div_right _ two_pos] at h2; exact ⟨hp, by omega⟩⟩
  invFun π' := ⟨hypermapToBipartitePerm π'.1, hypermapToBipartitePerm_mem π'.2⟩
  left_inv π := by
    apply Subtype.ext; ext1 a
    have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 π.2; have hpm := hmem.1.1
    have hinvπ : π.1⁻¹ = π.1 :=
      inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hpm.apply_apply x])
    set π' := (evenFinEquiv n).symm.permCongr
      ((π.1⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
        (even_inv_mul_finRotate_iff_of_odd hmem.2.1))
    have hπ'k : ∀ k : Fin n, (evenFinEquiv n (π' k)).1 = π.1 (oddFinEquiv n k).1 := fun k ↦ by
      simp only [π', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinvπ, finRotate_evenFinEquiv]
    change hypermapToBipartiteFn π' a = π.1 a
    by_cases h : Even a.1
    · rw [hypermapToBipartiteFn, dite_eq_left h]
      let k := (evenFinEquiv n).symm ⟨a, h⟩
      have h2 := congrArg π.1 (hπ'k (π'⁻¹ k))
      rw [← Equiv.Perm.mul_apply π' π'⁻¹, mul_inv_cancel, Equiv.Perm.one_apply,
        hpm.apply_apply] at h2
      have hka : (evenFinEquiv n k).1 = a :=
        congrArg Subtype.val ((evenFinEquiv n).apply_symm_apply ⟨a, h⟩)
      exact (hka ▸ h2).symm
    · rw [hypermapToBipartiteFn, dite_eq_right h]
      let k := (oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩
      have hka : (oddFinEquiv n k).1 = a :=
        congrArg Subtype.val ((oddFinEquiv n).apply_symm_apply ⟨a, Nat.not_even_iff_odd.1 h⟩)
      rw [hπ'k k, hka]
  right_inv π' := Subtype.ext (hypermapToBipartitePerm_conj π'.1).2

/-- Evaluation formula for `bipartiteOrientableEquivHypermap` (Lemma 3 orientable):
`π'(k) = (π(2k + 1)) / 2` in 0-based `Fin n`. -/
@[simp, grind =] theorem bipartiteOrientableEquivHypermap_apply {g p n : ℕ}
    (π : bipartiteOrientableRibbonGraphs g p n) (k : Fin n) :
    ((bipartiteOrientableEquivHypermap g p n π).1 k : ℕ) =
      (π.1 ⟨2 * k.1 + 1, by omega⟩ : ℕ) / 2 := by
  have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 π.2
  have hinvπ : π.1⁻¹ = π.1 :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hmem.1.1.apply_apply x])
  change ((evenFinEquiv n).symm ((π.1⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
    (even_inv_mul_finRotate_iff_of_odd hmem.2.1) (evenFinEquiv n k))).1 = _
  simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, hinvπ, finRotate_evenFinEquiv]
  dsimp [evenFinEquiv, oddFinEquiv]

/-- Bijection between `Fin n × Bool` and white quarter-edges `W(n)` on `Fin (2 * n) × Bool`,
sending `(i, true) ↦ (2i, false)` (`1 - 2(i+1)`) and `(i, false) ↦ (2i + 1, true)` (`2(i+1)`). -/
@[expose] def wToSigned (n : ℕ) : Fin n × Bool ≃ {x : Fin (2 * n) × Bool // isPosWhite n x} where
  toFun p :=
    ⟨(⟨2 * p.1.1 + cond p.2 0 1,
        by have hp := p.1.isLt; cases p.2 with | false => simp; omega | true => simp⟩, !p.2),
      by rcases p with ⟨i, (_ | _)⟩ <;> simp [isPosWhite_iff, isPosBlack_iff]⟩
  invFun x := (⟨x.1.1.1 / 2, by have hx := x.1.1.isLt; omega⟩, !x.1.2)
  left_inv p := by
    rcases p with ⟨i, (_ | _)⟩
    · exact Prod.ext (Fin.ext (by simp; omega)) rfl
    · exact Prod.ext (Fin.ext (by simp)) rfl
  right_inv x := by
    rcases x with ⟨⟨⟨v, hv⟩, b⟩, hw⟩; simp only [isPosWhite_iff, isPosBlack_iff] at hw
    cases b
    · have hev : Even v := by simp_all
      rcases hev with ⟨r, hr⟩
      exact Subtype.ext (Prod.ext (Fin.ext (by simp; omega)) rfl)
    · have hodd : ¬ Even v := by simp_all
      rcases Nat.not_even_iff_odd.1 hodd with ⟨r, hr⟩
      exact Subtype.ext (Prod.ext (Fin.ext (by simp; omega)) rfl)

private theorem wToSigned_tau0 (n : ℕ) (p : Fin n × Bool) :
    (wToSigned n (tau0 n p)).1 = tau2 (2 * n) (wToSigned n p).1 := by
  rcases p with ⟨i, (_ | _)⟩
  · refine Prod.ext (Fin.ext ?_) rfl
    have h := congrArg Fin.val (finRotate_symm_oddFinEquiv i).symm
    simpa [wToSigned, evenFinEquiv, oddFinEquiv] using h
  · refine Prod.ext (Fin.ext ?_) rfl
    have h := congrArg Fin.val (finRotate_evenFinEquiv i).symm
    simpa [wToSigned, evenFinEquiv, oddFinEquiv] using h

private theorem wToSigned_tau2 (n : ℕ) (p : Fin n × Bool) :
    (wToSigned n (tau2 n p)).1 =
      (tau0 (2 * n) * tau2 (2 * n) * tau0 (2 * n)) (wToSigned n p).1 := by
  rcases p with ⟨i, (_ | _)⟩
  · refine Prod.ext (Fin.ext ?_) rfl
    have h := congrArg Fin.val (finRotate_oddFinEquiv i).symm
    simpa [wToSigned, evenFinEquiv, oddFinEquiv, Equiv.Perm.mul_apply] using h
  · refine Prod.ext (Fin.ext ?_) rfl
    have h := congrArg Fin.val (finRotate_symm_evenFinEquiv i).symm
    simpa [wToSigned, evenFinEquiv, oddFinEquiv, Equiv.Perm.mul_apply] using h

private theorem wToSigned_tildeOne (n : ℕ) (p : Fin n × Bool) :
    (wToSigned n (tildeOne n p)).1 =
      (tau0 (2 * n) * tau2 (2 * n) * tau0 (2 * n) * tau2 (2 * n)) (wToSigned n p).1 := by
  rw [← tau2_mul_tau0_eq_tildeOne, Equiv.Perm.mul_apply, wToSigned_tau2, wToSigned_tau0]; rfl

private def whiteBlackSwap (n : ℕ) :
    {x : Fin (2 * n) × Bool // isPosWhite n x} ≃ {x : Fin (2 * n) × Bool // ¬ isPosWhite n x} where
  toFun x := ⟨tau0 (2 * n) x.1, by rw [isPosWhite_tau0_iff]; exact (isPosWhite_iff n x.1).1 x.2⟩
  invFun x := ⟨tau0 (2 * n) x.1, by
    rw [isPosWhite_iff, isPosBlack_tau0_iff]; exact (isPosWhite_iff n x.1).not.1 x.2⟩
  left_inv x := Subtype.ext (tau0_involutive (2 * n) x.1)
  right_inv x := Subtype.ext (tau0_involutive (2 * n) x.1)

private theorem bipartite_to_hypermap_conj_and_ne {n : ℕ} {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 (2 * n) * τ₁ = τ₁ * tau0 (2 * n))
    (hB : ∀ x, isPosBlack n x → isPosBlack n (τ₁ x)) :
    let τ₁' := (wToSigned n).symm.permCongr
      ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ isPosWhite n x)
        (isPosWhite_tau2_mul_iff_of_black hB))
    TauCeti.orbitCount (tau2 (2 * n) * τ₁) =
      TauCeti.orbitCount τ₁' + TauCeti.orbitCount (tildeOne n * τ₁') ∧
      tau0 n * τ₁' * tau0 n = τ₁'⁻¹ ∧ ∀ q, (tau0 n * τ₁') q ≠ q := by
  intro τ₁'; have hρW := isPosWhite_tau2_mul_iff_of_black hB
  have hcomm_fn : ∀ x, tau0 (2 * n) (τ₁ x) = τ₁ (tau0 (2 * n) x) :=
    fun x ↦ DFunLike.congr_fun hcomm x
  have hτ' : ∀ z, (wToSigned n (τ₁' z)).1 = (tau2 (2 * n) * τ₁) (wToSigned n z).1 := fun z ↦ by
    simp only [τ₁', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply]
  have hconjB : ((wToSigned n).trans (whiteBlackSwap n)).symm.permCongr
      ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ ¬ isPosWhite n x)
        fun x ↦ not_congr (hρW x)) = tildeOne n * τ₁' := by
    ext1 q; apply ((wToSigned n).trans (whiteBlackSwap n)).injective; apply Subtype.ext
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply]
    dsimp only [Equiv.trans_apply, whiteBlackSwap, Equiv.coe_fn_mk]
    rw [← hcomm_fn, wToSigned_tildeOne]
    have h2 : tau2 (2 * n) (tau0 (2 * n) (τ₁ (wToSigned n q).1)) =
        (tau2 (2 * n) * tau0 (2 * n) * tau2 (2 * n)) (tau2 (2 * n) (τ₁ (wToSigned n q).1)) := by
      simp [Equiv.Perm.mul_apply]
    rw [h2, ← Equiv.Perm.mul_apply (tau2 (2 * n)) τ₁, ← hτ']; simp [Equiv.Perm.mul_apply]
  have hsplit := orbitCount_subtype_add (tau2 (2 * n) * τ₁) (isPosWhite n) hρW
  have hcW : TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ isPosWhite n x)
      hρW) = TauCeti.orbitCount τ₁' := by dsimp only [τ₁']; rw [Equiv.orbitCount_permCongr]
  have hcB : TauCeti.orbitCount
      ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ ¬ isPosWhite n x)
        fun x ↦ not_congr (hρW x)) = TauCeti.orbitCount (tildeOne n * τ₁') := by
    rw [← Equiv.orbitCount_permCongr ((wToSigned n).trans (whiteBlackSwap n)).symm, hconjB]
  have hinvτ₁ : τ₁⁻¹ = τ₁ :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hpm.apply_apply x])
  refine ⟨by rw [← hsplit, hcW, hcB], ?_, fun q hfix ↦ ?_⟩
  · ext1 q; apply (wToSigned n).injective; apply Subtype.ext
    have hτ'inv : (wToSigned n (τ₁'⁻¹ q)).1 = (tau2 (2 * n) * τ₁)⁻¹ (wToSigned n q).1 := by
      apply (tau2 (2 * n) * τ₁).injective
      rw [← Equiv.Perm.mul_apply (tau2 (2 * n) * τ₁), mul_inv_cancel, Equiv.Perm.one_apply, ← hτ',
        ← Equiv.Perm.mul_apply τ₁' τ₁'⁻¹, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, wToSigned_tau0, hτ', wToSigned_tau0, hτ'inv]
    simp [Equiv.Perm.mul_apply, mul_inv_rev, hinvτ₁]
  · have h := congrArg (fun z ↦ (wToSigned n z).1) hfix
    rw [Equiv.Perm.mul_apply, wToSigned_tau0, hτ', Equiv.Perm.mul_apply, tau2_involutive] at h
    exact hpm.apply_ne _ h

private noncomputable def hypermapToBipartiteNonorientablePerm {n : ℕ}
    (τ₁' : Equiv.Perm (Fin n × Bool)) : Equiv.Perm (Fin (2 * n) × Bool) :=
  let τ₁W := (wToSigned n).permCongr (tau0 n * τ₁')
  let τ₁B := (whiteBlackSwap n).permCongr τ₁W
  (Equiv.sumCompl (isPosWhite n)).permCongr (Equiv.Perm.sumCongr τ₁W τ₁B)

private theorem hypermapToBipartiteNonorientablePerm_conj {n : ℕ}
    {τ₁' : Equiv.Perm (Fin n × Bool)} (hconj : tau0 n * τ₁' * tau0 n = τ₁'⁻¹)
    (hne : ∀ x, (tau0 n * τ₁') x ≠ x) :
    let τ₁ := hypermapToBipartiteNonorientablePerm τ₁'
    TauCeti.IsPerfectMatching τ₁ ∧ tau0 (2 * n) * τ₁ = τ₁ * tau0 (2 * n) ∧
      TauCeti.IsPerfectMatching (tau0 (2 * n) * τ₁) ∧
      (∀ x, isPosBlack n x → isPosBlack n (τ₁ x)) ∧
      ∃ hB : (∀ x, isPosBlack n x → isPosBlack n (τ₁ x)),
        (wToSigned n).symm.permCongr ((tau2 (2 * n) * τ₁).subtypePerm
          (p := fun x ↦ isPosWhite n x) (isPosWhite_tau2_mul_iff_of_black hB)) = τ₁' := by
  intro τ₁; let σ' := tau0 n * τ₁'
  have hσ'_inv : Function.Involutive σ' := fun x ↦ by
    have hsq : σ' * σ' = 1 := by
      calc σ' * σ' = (tau0 n * τ₁' * tau0 n) * τ₁' := by dsimp only [σ']; group
        _ = τ₁'⁻¹ * τ₁' := by rw [hconj]
        _ = 1 := inv_mul_cancel τ₁'
    simpa using DFunLike.congr_fun hsq x
  have hσ'_pm : TauCeti.IsPerfectMatching σ' := TauCeti.isPerfectMatching_iff.2 ⟨hσ'_inv, hne⟩
  have hW : ∀ x, isPosWhite n x → isPosWhite n (τ₁ x) := fun x hx ↦ by
    simp only [τ₁, hypermapToBipartiteNonorientablePerm, Equiv.permCongr_apply,
      Equiv.sumCompl_symm_apply_of_pos hx, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]; exact Subtype.prop _
  have hB : ∀ x, isPosBlack n x → isPosBlack n (τ₁ x) := fun x hx ↦ by
    have hnw : ¬ isPosWhite n x := by simpa using hx
    have hprop := ((whiteBlackSwap n).permCongr ((wToSigned n).permCongr σ') ⟨x, hnw⟩).2
    have hτx : τ₁ x = ((whiteBlackSwap n).permCongr ((wToSigned n).permCongr σ') ⟨x, hnw⟩).1 := by
      simp only [τ₁, hypermapToBipartiteNonorientablePerm, Equiv.permCongr_apply,
        Equiv.sumCompl_symm_apply_of_neg hnw, Equiv.Perm.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr]; rfl
    rw [hτx]; simpa [isPosWhite_iff] using hprop
  have hpm : TauCeti.IsPerfectMatching τ₁ := by
    have hWpm := TauCeti.PerfectMatching.isPerfectMatching_permCongr (wToSigned n) hσ'_pm
    have hBpm := TauCeti.PerfectMatching.isPerfectMatching_permCongr (whiteBlackSwap n) hWpm
    refine TauCeti.PerfectMatching.isPerfectMatching_permCongr _ (TauCeti.isPerfectMatching_iff.2
      ⟨fun z ↦ by
        rcases z with z | z
        · exact congrArg Sum.inl (hWpm.apply_apply z)
        · exact congrArg Sum.inr (hBpm.apply_apply z),
       fun z hz ↦ by
        rcases z with z | z
        · exact hWpm.apply_ne z (Sum.inl.inj hz)
        · exact hBpm.apply_ne z (Sum.inr.inj hz)⟩)
  have hcomm : tau0 (2 * n) * τ₁ = τ₁ * tau0 (2 * n) := by
    ext1 x; by_cases hx : isPosWhite n x
    · have hnx : ¬ isPosWhite n (tau0 (2 * n) x) := by rw [isPosWhite_tau0_iff]; simpa using hx
      have hsub : (whiteBlackSwap n).symm ⟨tau0 (2 * n) x, hnx⟩ = ⟨x, hx⟩ :=
        Subtype.ext (tau0_involutive (2 * n) x)
      simp only [Equiv.Perm.mul_apply, τ₁, hypermapToBipartiteNonorientablePerm,
        Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_pos hx,
        Equiv.sumCompl_symm_apply_of_neg hnx, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      rw [hsub]; rfl
    · have hpx : isPosWhite n (tau0 (2 * n) x) := by
        rw [isPosWhite_tau0_iff]; simpa [isPosWhite_iff] using hx
      have hsub : (whiteBlackSwap n).symm ⟨x, hx⟩ = ⟨tau0 (2 * n) x, hpx⟩ := rfl
      simp only [Equiv.Perm.mul_apply, τ₁, hypermapToBipartiteNonorientablePerm,
        Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_neg hx,
        Equiv.sumCompl_symm_apply_of_pos hpx, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      change (tau0 (2 * n)) ((tau0 (2 * n)) ((wToSigned n (σ' ((wToSigned n).symm
        ((whiteBlackSwap n).symm ⟨x, hx⟩)))).1)) = _
      rw [hsub, tau0_involutive]; rfl
  have hprod : TauCeti.IsPerfectMatching (tau0 (2 * n) * τ₁) := by
    refine TauCeti.isPerfectMatching_iff.2 ⟨fun x ↦ ?_, fun x hfix ↦ ?_⟩
    · have hsq : (tau0 (2 * n) * τ₁) * (tau0 (2 * n) * τ₁) = 1 := by
        calc (tau0 (2 * n) * τ₁) * (tau0 (2 * n) * τ₁)
            = tau0 (2 * n) * (τ₁ * tau0 (2 * n)) * τ₁ := by group
          _ = (tau0 (2 * n) * tau0 (2 * n)) * (τ₁ * τ₁) := by rw [← hcomm]; group
          _ = 1 := by rw [tau0_mul_self, one_mul]; exact Equiv.ext hpm.apply_apply
      simpa using DFunLike.congr_fun hsq x
    · rw [Equiv.Perm.mul_apply] at hfix; by_cases hx : isPosWhite n x
      · have h1 := hW x hx; have h2 : isPosWhite n (tau0 (2 * n) (τ₁ x)) := hfix.symm ▸ hx
        rw [isPosWhite_tau0_iff] at h2; exact h1 h2
      · have h1 := hB x (by simpa [isPosWhite_iff] using hx)
        have h2 : isPosBlack n (tau0 (2 * n) (τ₁ x)) :=
          hfix.symm ▸ by simpa [isPosWhite_iff] using hx
        rw [isPosBlack_tau0_iff] at h2; exact h2 h1
  refine ⟨hpm, hcomm, hprod, hB, hB, ?_⟩
  ext1 q; apply (wToSigned n).injective; apply Subtype.ext
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply]
  have hw := (wToSigned n q).2
  have h1 : τ₁ (wToSigned n q).1 = (wToSigned n (σ' q)).1 := by
    simp only [τ₁, hypermapToBipartiteNonorientablePerm, Equiv.permCongr_apply,
      Equiv.sumCompl_symm_apply_of_pos hw, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    have hsub : (⟨(wToSigned n q).1, hw⟩ : {x // isPosWhite n x}) = wToSigned n q := rfl
    rw [hsub, Equiv.symm_apply_apply]
  rw [h1, ← wToSigned_tau0]; simp [σ']

private theorem hypermapToBipartiteNonorientablePerm_mem {k p n : ℕ}
    {τ₁' : Equiv.Perm (Fin n × Bool)} (hτ₁' : τ₁' ∈ nonorientableHypermaps k p n) :
    hypermapToBipartiteNonorientablePerm τ₁' ∈ bipartiteNonorientableRibbonGraphs k p n := by
  obtain ⟨hc1, hc2, hconj, hne, ⟨a, ha⟩⟩ := (mem_nonorientableHypermaps_iff).1 hτ₁'
  obtain ⟨hpm, hcomm, hprod, hB, _, hconjW⟩ := hypermapToBipartiteNonorientablePerm_conj hconj hne
  let τ₁ := hypermapToBipartiteNonorientablePerm τ₁'
  have htw : ∃ c : Fin (2 * n), (τ₁ (c, true)).2 = true := by
    let j := (τ₁' (a, true)).1
    have hσ'at : (tau0 n * τ₁') (a, true) = (j, true) := by
      rw [Equiv.Perm.mul_apply]
      rcases hval : τ₁' (a, true) with ⟨jv, bv⟩
      have hbv : bv = false := by rw [hval] at ha; exact ha
      have hjv : jv = j := by simp [j, hval]
      rw [hbv, hjv]; rfl
    have hτw : τ₁ (wToSigned n (a, true)).1 = (wToSigned n (j, true)).1 := by
      have hw := (wToSigned n (a, true)).2
      simp only [τ₁, hypermapToBipartiteNonorientablePerm, Equiv.permCongr_apply,
        Equiv.sumCompl_symm_apply_of_pos hw, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      have hsub : (⟨(wToSigned n (a, true)).1, hw⟩ : {x // isPosWhite n x}) =
          wToSigned n (a, true) := rfl
      rw [hsub, Equiv.symm_apply_apply]; exact congrArg (fun z ↦ (wToSigned n z).1) hσ'at
    have hwa : (wToSigned n (a, true)).1 = (⟨2 * a.1, by omega⟩, false) :=
      Prod.ext (Fin.ext (by simp [wToSigned])) rfl
    have hwj : (wToSigned n (j, true)).1 = (⟨2 * j.1, by omega⟩, false) :=
      Prod.ext (Fin.ext (by simp [wToSigned])) rfl
    rw [hwa, hwj] at hτw
    have hτt := congrArg (tau0 (2 * n)) hτw
    have hcomm_a := DFunLike.congr_fun hcomm (⟨2 * a.1, by omega⟩, false)
    change (tau0 (2 * n)) (τ₁ (⟨2 * a.1, _⟩, false)) =
      τ₁ (tau0 (2 * n) (⟨2 * a.1, _⟩, false)) at hcomm_a
    simp only [tau0_apply, Bool.not_false] at hτt hcomm_a
    exact ⟨⟨2 * a.1, by omega⟩, by rw [← hcomm_a, hτt]⟩
  have hsplit := (bipartite_to_hypermap_conj_and_ne hpm hcomm hB).1
  rw [hconjW] at hsplit
  have hcntW : TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm (p := fun x ↦ isPosWhite n x)
      (isPosWhite_tau2_mul_iff_of_black hB)) = 2 * p := by
    rw [← Equiv.orbitCount_permCongr (wToSigned n).symm, hconjW]; exact hc1
  exact (mem_bipartiteNonorientableRibbonGraphs_iff).2
    ⟨⟨hpm, hcomm, hprod, htw, by omega⟩, hB, fun _ ↦ hcntW⟩

/-- **Lemma 3 (Non-orientable case)**: bijection `b̃_{k,p}(n) ≃ b̂_{k,p}(n)` via conjugation of
`(tau2 (2 * n) * τ₁)|_{W(n)}` along `wToSigned n`. -/
noncomputable def bipartiteNonorientableEquivHypermap (k p n : ℕ) :
    bipartiteNonorientableRibbonGraphs k p n ≃ nonorientableHypermaps k p n where
  toFun τ₁ :=
    let hmem := (mem_bipartiteNonorientableRibbonGraphs_iff).1 τ₁.2
    let hρW := isPosWhite_tau2_mul_iff_of_black hmem.2.1
    ⟨(wToSigned n).symm.permCongr
        ((tau2 (2 * n) * τ₁.1).subtypePerm (p := fun x ↦ isPosWhite n x) hρW), by
      have hpm := hmem.1.1; have hcomm := hmem.1.2.1; have htw := hmem.1.2.2.2.1
      have hcnt := hmem.1.2.2.2.2; have hB := hmem.2.1
      set τ₁' := (wToSigned n).symm.permCongr
        ((tau2 (2 * n) * τ₁.1).subtypePerm (p := fun x ↦ isPosWhite n x) hρW)
      have hc1 : TauCeti.orbitCount τ₁' = 2 * p := by
        dsimp only [τ₁']; rw [Equiv.orbitCount_permCongr]; exact hmem.2.2 hρW
      obtain ⟨hsplit, hconj, hne⟩ := bipartite_to_hypermap_conj_and_ne hpm hcomm hB
      change TauCeti.orbitCount (tau2 (2 * n) * τ₁.1) =
          TauCeti.orbitCount τ₁' + TauCeti.orbitCount (tildeOne n * τ₁') at hsplit
      have hc2 : TauCeti.orbitCount (tildeOne n * τ₁') + 2 * p + 2 * k = 2 * n + 2 := by omega
      have hτ' : ∀ z, (wToSigned n (τ₁' z)).1 = (tau2 (2 * n) * τ₁.1) (wToSigned n z).1 :=
        fun z ↦ by
          simp only [τ₁', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
            Equiv.Perm.subtypePerm_apply]
      have htw' : ∃ a : Fin n, (τ₁' (a, true)).2 = false := by
        obtain ⟨a₀, ha₀⟩ := htw
        have hW_tau1 := fun x ↦ (perm_mapsTo_iff τ₁.1 (isPosBlack n) hB x).not
        by_cases hev : Even a₀.1
        · let i := (evenFinEquiv n).symm ⟨a₀, hev⟩
          have hi : (evenFinEquiv n i).1 = a₀ :=
            congrArg Subtype.val ((evenFinEquiv n).apply_symm_apply ⟨a₀, hev⟩)
          have hwi : (wToSigned n (i, true)).1 = (a₀, false) :=
            Prod.ext (Fin.ext (by simpa [wToSigned, evenFinEquiv] using congrArg Fin.val hi)) rfl
          have hτa0 : τ₁.1 (a₀, false) = ((τ₁.1 (a₀, true)).1, false) := by
            have hc := DFunLike.congr_fun hcomm (a₀, true)
            simp only [Equiv.Perm.mul_apply, tau0_apply, Bool.not_true, ha₀] at hc
            exact hc.symm
          have hwτ : isPosWhite n (τ₁.1 (a₀, false)) := by
            rw [isPosWhite_iff, hW_tau1, ← isPosWhite_iff, ← hwi]; exact (wToSigned n (i, true)).2
          have h1 : (tau0 n * τ₁') (i, true) = (wToSigned n).symm ⟨τ₁.1 (a₀, false), hwτ⟩ := by
            apply (wToSigned n).injective; apply Subtype.ext
            rw [Equiv.Perm.mul_apply, wToSigned_tau0, hτ', Equiv.Perm.mul_apply, tau2_involutive,
              hwi, Equiv.apply_symm_apply]
          have h2 : ((wToSigned n).symm ⟨τ₁.1 (a₀, false), hwτ⟩).2 = true := by
            simp [wToSigned, hτa0]
          have h3 := congrArg Prod.snd h1; rw [h2, Equiv.Perm.mul_apply, tau0_apply] at h3
          exact ⟨i, by cases hb : (τ₁' (i, true)).2 <;> simp_all⟩
        · let i := (oddFinEquiv n).symm ⟨a₀, Nat.not_even_iff_odd.1 hev⟩
          have hi : (oddFinEquiv n i).1 = a₀ :=
            congrArg Subtype.val ((oddFinEquiv n).apply_symm_apply ⟨a₀, Nat.not_even_iff_odd.1 hev⟩)
          have hwi : (wToSigned n (i, false)).1 = (a₀, true) :=
            Prod.ext (Fin.ext (by simpa [wToSigned, oddFinEquiv] using congrArg Fin.val hi)) rfl
          have hwτ : isPosWhite n (τ₁.1 (a₀, true)) := by
            rw [isPosWhite_iff, hW_tau1, ← isPosWhite_iff, ← hwi]; exact (wToSigned n (i, false)).2
          have h1 : (tau0 n * τ₁') (i, false) = (wToSigned n).symm ⟨τ₁.1 (a₀, true), hwτ⟩ := by
            apply (wToSigned n).injective; apply Subtype.ext
            rw [Equiv.Perm.mul_apply, wToSigned_tau0, hτ', Equiv.Perm.mul_apply, tau2_involutive,
              hwi, Equiv.apply_symm_apply]
          have h2 : ((wToSigned n).symm ⟨τ₁.1 (a₀, true), hwτ⟩).2 = false := by
            simp [wToSigned, ha₀]
          have h3 := congrArg Prod.snd h1; rw [h2, Equiv.Perm.mul_apply, tau0_apply] at h3
          have hif : (τ₁' (i, false)).2 = true := by cases hb : (τ₁' (i, false)).2 <;> simp_all
          by_contra hno; push Not at hno
          have htrue : ∀ c : Fin n, (τ₁' (c, true)).2 = true := fun c ↦ by
            cases hb : (τ₁' (c, true)).2 <;> [exact absurd hb (hno c); rfl]
          let sT := (Finset.univ : Finset (Fin n × Bool)).filter fun q ↦ q.2 = true
          have hcardT : sT.card = n := by
            rw [← Fintype.card_subtype]
            refine (Fintype.card_congr ⟨fun j ↦ ⟨(j, true), by simp⟩, fun q ↦ q.1.1,
              fun _ ↦ rfl, fun ⟨⟨_, b⟩, hb⟩ ↦ by
                have hb' : b = true := by simpa using hb
                subst hb'; rfl⟩).symm.trans (Fintype.card_fin n)
          let fT : Fin n → Fin n × Bool := fun c ↦ τ₁' (c, true)
          have hinj : Function.Injective fT := fun _ _ hc ↦ congrArg Prod.fst (τ₁'.injective hc)
          have hsub : Finset.univ.image fT ⊆ sT := fun q hq ↦ by
            rcases Finset.mem_image.1 hq with ⟨c, _, rfl⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, htrue c⟩
          have heq := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
              hcardT])
          have hmemT : τ₁' (i, false) ∈ Finset.univ.image fT := by
            rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hif⟩
          rcases Finset.mem_image.1 hmemT with ⟨c, _, hc⟩
          exact (by simp : (c, true) ≠ (i, false)) (τ₁'.injective hc)
      exact ⟨hc1, hc2, hconj, hne, htw'⟩⟩
  invFun τ₁' :=
    ⟨hypermapToBipartiteNonorientablePerm τ₁'.1, hypermapToBipartiteNonorientablePerm_mem τ₁'.2⟩
  left_inv τ₁ := by
    apply Subtype.ext; ext1 x
    have hmem := (mem_bipartiteNonorientableRibbonGraphs_iff).1 τ₁.2
    have hpm := hmem.1.1; have hcomm := hmem.1.2.1; have hB := hmem.2.1
    let τ₁' := (wToSigned n).symm.permCongr
      ((tau2 (2 * n) * τ₁.1).subtypePerm (p := fun x ↦ isPosWhite n x)
        (isPosWhite_tau2_mul_iff_of_black hB))
    have hOnW : ∀ y, isPosWhite n y → hypermapToBipartiteNonorientablePerm τ₁' y = τ₁.1 y := by
      intro y hy
      simp only [hypermapToBipartiteNonorientablePerm, Equiv.permCongr_apply,
        Equiv.sumCompl_symm_apply_of_pos hy, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      change (wToSigned n ((tau0 n * τ₁') ((wToSigned n).symm ⟨y, hy⟩))).1 = τ₁.1 y
      rw [Equiv.Perm.mul_apply, wToSigned_tau0]
      simp only [τ₁', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply]
      exact tau2_involutive (2 * n) (τ₁.1 y)
    by_cases hx : isPosWhite n x
    · exact hOnW x hx
    · have hpx : isPosWhite n (tau0 (2 * n) x) := by
        rw [isPosWhite_tau0_iff]; simpa [isPosWhite_iff] using hx
      obtain ⟨_, hconj, hne⟩ := bipartite_to_hypermap_conj_and_ne hpm hcomm hB
      have hcomm1 := DFunLike.congr_fun hcomm x
      have hcomm2 := DFunLike.congr_fun (hypermapToBipartiteNonorientablePerm_conj hconj hne).2.1 x
      simp only [Equiv.Perm.mul_apply] at hcomm1 hcomm2
      apply (tau0 (2 * n)).injective; rw [hcomm1, hcomm2, hOnW _ hpx]
  right_inv τ₁' := Subtype.ext
    (hypermapToBipartiteNonorientablePerm_conj τ₁'.2.2.2.1 τ₁'.2.2.2.2.1).2.2.2.2.2

/-- Evaluation formula for `bipartiteNonorientableEquivHypermap` (Lemma 3 non-orientable):
`τ₁'` is the conjugate of `(tau2 (2 * n) * τ₁)|_{W(n)}` along `wToSigned n`. -/
@[simp, grind =] theorem bipartiteNonorientableEquivHypermap_apply {k p n : ℕ}
    (τ₁ : bipartiteNonorientableRibbonGraphs k p n) (q : Fin n × Bool) :
    (wToSigned n ((bipartiteNonorientableEquivHypermap k p n τ₁).1 q)).1 =
      (tau2 (2 * n) * τ₁.1) (wToSigned n q).1 := by
  have h :=
    isPosWhite_tau2_mul_iff_of_black ((mem_bipartiteNonorientableRibbonGraphs_iff).1 τ₁.2).2.1
  change (wToSigned n (((wToSigned n).symm.permCongr
    ((tau2 (2 * n) * τ₁.1).subtypePerm (p := fun x ↦ isPosWhite n x) h)) q)).1 = _
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.Perm.subtypePerm_apply]

end Lemma3

end Papers.arxiv_2510_22308
