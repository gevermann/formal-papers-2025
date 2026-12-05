module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12083.DomainLabel
public import Papers.arxiv_2501_12083.Step1Counting

/-!
# Construction and Properties of $\delta_{n,g,\ell}$ on $\mathcal{W}_{n,g,\ell}$

This module defines the insertion map $\delta_{m+1, g, \ell}$ (`deltaAt`, `deltaMap`) on
$\mathcal{W}_{m+1, g, \ell}$, shows that on $\mathcal{W}_{m+1, g, \ell}$ it coincides with Liu's
$(g, g+\ell)$-insertion `Equiv.Perm.gapLevelLiuInsert`, proves Facts A--C (`deltaAt_factA`,
`deltaAt_factB`, `deltaAt_factC`), Lemma 3.10 (`gapLevelExc_deltaMap`, `gapLevelDen_add_deltaMap`,
`gapLevelDen_deltaMap`), Claim 1 and Lemma 3.11 (`deltaAt_isGapLevelGrandeFixedAt_self`,
`deltaAt_not_isGapLevelGrandeFixedAt_of_lt`, `deltaMap_mem_not_inPermSet`, `deltaMap_injOn`), and
Lemma 4.4 (`deltaMap_eq_addLevel`, `deltaMap_spec_addLevel`).

## Main declarations

* `deltaAt`, `deltaAt_def`, `deltaMap`, `deltaMap_def`, `deltaMap_eq_gapLevelLiuInsert`:
  construction and agreement with `Equiv.Perm.gapLevelLiuInsert` on $\mathcal{W}_{m+1,g,\ell}$.
* `deltaAt_factA`, `deltaAt_factB`, `deltaAt_factC`: excedance characterizations (Facts A--C).
* `gapLevelExc_deltaMap`, `gapLevelDen_add_deltaMap`, `gapLevelDen_deltaMap`: Lemma 3.10.
* `deltaAt_isGapLevelGrandeFixedAt_self`, `deltaAt_not_isGapLevelGrandeFixedAt_of_lt`,
  `deltaMap_mem_not_inPermSet`, `deltaMap_injOn`: Claim 1 and Lemma 3.11.
* `deltaMap_eq_addLevel`, `deltaMap_spec_addLevel`: Lemma 4.4.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L1275--1471:
    construction of $\delta_{n,g,\ell}$, Facts A--C, Claim 1, Lemmas 3.10 and 3.11.
  - L1611--1625: Section 4
    analog (Lemma 4.4) with respect to `addLevelDenLabel`.

## Formalization Notes

None.
-/

public section

open Equiv

namespace Papers.arxiv_2501_12083

/-! ### Private Word-Inversion Helpers -/

section PrivateHelpers

private lemma wordInvCount_gapLevelExcWord_eq_card {N : ℕ} (τ : Perm (Fin N)) (g L : ℕ) :
    (τ.gGapLevelExcWord g L).wordInvCount =
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ p.1 ∈ τ.gGapLevelExcedanceLetterPos g L ∧
          p.2 ∈ τ.gGapLevelExcedanceLetterPos g L ∧ τ p.2 < τ p.1).card := by
  rw [Perm.gGapLevelExcWord_def, ← Finset.card_inversions_eq_wordInvCount]
  congr 1; ext ⟨a, b⟩
  simp only [Finset.mem_inversions, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma wordInvCount_gapLevelNexcWord_eq_card {N : ℕ} (τ : Perm (Fin N)) (g L : ℕ) :
    (τ.gGapLevelNexcWord g L).wordInvCount =
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ p.1 ∉ τ.gGapLevelExcedanceLetterPos g L ∧
          p.2 ∉ τ.gGapLevelExcedanceLetterPos g L ∧ τ p.2 < τ p.1).card := by
  rw [Perm.gGapLevelNexcWord_def,
    show ((List.finRange N).filter fun i ↦ decide (i ∉ τ.gGapLevelExcedanceLetterPos g L)) =
        (List.finRange N).filter fun i ↦ decide (i ∈ (τ.gGapLevelExcedanceLetterPos g L)ᶜ) from
      List.filter_congr fun i _ ↦ decide_eq_decide.mpr Finset.mem_compl.symm,
    ← Finset.card_inversions_eq_wordInvCount]
  congr 1; ext ⟨a, b⟩
  simp only [Finset.mem_inversions, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and]
  tauto

end PrivateHelpers

/-! ### Section 1: Construction of $\delta_{m+1,g,\ell}$ -/

section Construction

variable {m : ℕ}

/-- The permutation $\delta(x, \pi) = \mathrm{gapLevelLiuInsertAt}\,\pi\,g\,(g + \ell)\,x$
obtained by inserting `m` at space `x` after cyclically shifting all `(g, g + ℓ)`-excedance letters
`v` with `x.val ≤ v.val + 1 - g`. -/
noncomputable def deltaAt (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  Perm.gapLevelLiuInsertAt π g (g + ℓ) x

/-- Definitional expansion of `deltaAt`. -/
theorem deltaAt_def (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin (m + 1)) :
    deltaAt π g ℓ x = Perm.gapLevelLiuInsertAt π g (g + ℓ) x := by rfl

/-- The map $\delta_{m+1,g,\ell}(\pi, c)$ inserting `m` at `(denLabel π g ℓ hg hℓ hn).symm c`.
-/
noncomputable def deltaMap (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  deltaAt π g ℓ ((denLabel π g ℓ hg hℓ hn).symm c)

/-- Definitional expansion of `deltaMap`. -/
theorem deltaMap_def (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    deltaMap g ℓ hg hℓ hn π c = deltaAt π g ℓ ((denLabel π g ℓ hg hℓ hn).symm c) := by rfl

/-- On $\mathcal{W}_{m+1,g,\ell}$, `deltaMap` coincides with generalized Liu insertion
`Perm.gapLevelLiuInsert m g (g + ℓ)`. -/
theorem deltaMap_eq_gapLevelLiuInsert {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hW : InDomainW g ℓ hg hℓ hn π c) :
    deltaMap g ℓ hg hℓ hn π c =
      Perm.gapLevelLiuInsert m g (g + ℓ) hg (by omega) (by rw [max_le_iff]; omega) (π, c) := by
  rw [inDomainW_iff] at hW
  have hlbl := denLabel_eq_gapLevelLiuLabel_of_ge π hg hℓ hn hW
  rw [Equiv.apply_symm_apply] at hlbl
  have hsymm : (denLabel π g ℓ hg hℓ hn).symm c =
      (π.gapLevelLiuLabel g (g + ℓ) hg (by omega) (by rw [max_le_iff]; omega)).symm c :=
    (π.gapLevelLiuLabel g (g + ℓ) hg (by omega) (by rw [max_le_iff]; omega)).injective
      (by rw [Equiv.apply_symm_apply, ← hlbl])
  rw [deltaMap_def, deltaAt_def, hsymm, Perm.gapLevelLiuInsert_apply]

end Construction

/-! ### Section 2: Facts A, B, and C -/

section FactsABC

variable {m : ℕ}

private lemma mem_excp_add_deltaAt_succAbove_iff (π : Perm (Fin m)) (g ℓ : ℕ)
    (x : Fin (m + 1)) (i : Fin m) :
    x.succAbove i ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
  rw [deltaAt_def]
  exact Perm.mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g (g + ℓ) x i

/-- **Fact A (`main.tex` L1336)**: for `i.castSucc < x`, `i.castSucc` is a `(g, ℓ)`-excedance
(resp. `(g, g + ℓ)`-excedance) place of `deltaAt π g ℓ x` iff `i` is one of `π`. -/
theorem deltaAt_factA (π : Perm (Fin m)) (g ℓ : ℕ) {x : Fin (m + 1)} {i : Fin m}
    (hix : i.castSucc < x) :
    (i.castSucc ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ) ∧
    (i.castSucc ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)) := by
  have hadd : i.castSucc ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
    rw [← Fin.succAbove_of_castSucc_lt x i hix]
    exact mem_excp_add_deltaAt_succAbove_iff π g ℓ x i
  refine ⟨?_, hadd⟩
  by_cases hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
  · have hτE := hadd.mpr hiE
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE hτE
    have h1 : i.castSucc ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ := by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]; exact ⟨hτE.1, by omega⟩
    have h2 : i ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]; exact ⟨hiE.1, by omega⟩
    exact iff_of_true h1 h2
  · have hnt : π i ∉ π.gapLevelLiuTail g (g + ℓ) x := fun hm ↦ by
      rw [Perm.mem_gapLevelLiuTail_iff, Perm.mem_gGapLevelExcl_iff_symm] at hm
      exact hiE ((Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr (by simpa using hm.1))
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff,
      ← Fin.succAbove_of_castSucc_lt x i hix, deltaAt_def,
      Perm.gapLevelLiuInsertAt_apply_succAbove,
      Perm.formPerm_gapLevelLiuCycleList_notMem π g (g + ℓ) x hnt,
      Fin.succAbove_of_castSucc_lt x i hix, Fin.val_castSucc, Fin.val_castSucc]

/-- **Fact B (`main.tex` L1337)**: for `ℓ - 1 ≤ x.val` and `x ≤ i.castSucc`, `i.succ` is a
`(g, ℓ)`-excedance (resp. `(g, g + ℓ)`-excedance) place of `deltaAt π g ℓ x` iff `i` is one of
`π`. -/
theorem deltaAt_factB (π : Perm (Fin m)) {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Fin (m + 1)}
    (hx : ℓ - 1 ≤ x.val) {i : Fin m} (hxi : x ≤ i.castSucc) :
    (i.succ ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ) ∧
    (i.succ ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)) := by
  have hadd : i.succ ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
    rw [← Fin.succAbove_of_le_castSucc x i hxi]
    exact mem_excp_add_deltaAt_succAbove_iff π g ℓ x i
  refine ⟨?_, hadd⟩
  have hxi' : x.val ≤ i.val := hxi
  have h1 : i.succ ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ ↔
      i.succ ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) := by
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff,
      Fin.val_succ]
    constructor <;> intro ⟨hgap, hlev⟩ <;> exact ⟨hgap, by omega⟩
  have h2 : i ∈ π.gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff]
    constructor <;> intro ⟨hgap, hlev⟩ <;> exact ⟨hgap, by omega⟩
  exact h1.trans (hadd.trans h2.symm)

private lemma mem_excp_add_deltaAt_self_iff (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (x : Fin (m + 1)) :
    x ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      x.val < m + 1 - g ∧ ∀ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g ≠ x.val := by
  rw [deltaAt_def, Perm.mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff
      π hg (by rw [max_le_iff]; omega) x,
    Perm.mem_gapLevelLiuRemSpaces_iff]

/-- **Fact C (`main.tex` L1338--1339)**: for `ℓ - 1 ≤ x.val`, `x` fails to be a
`(g, g + ℓ)`-excedance place of `deltaAt π g ℓ x` iff `m + 1 - g ≤ x.val` or
`x.val = v.val + 1 - g` for some `v ∈ π.gGapLevelExcl g (g + ℓ)`, and `x` is a `(g, ℓ)`-excedance
place iff it is a `(g, g + ℓ)`-excedance place. -/
theorem deltaAt_factC (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin (m + 1)} (hx : ℓ - 1 ≤ x.val) :
    (x ∉ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      m + 1 - g ≤ x.val ∨ ∃ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g = x.val) ∧
    (x ∉ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ ↔
      x ∉ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ)) := by
  have hself := mem_excp_add_deltaAt_self_iff π hg hn x
  refine ⟨?_, ?_⟩
  · constructor
    · intro hnot; rw [hself] at hnot
      by_cases hge : m + 1 - g ≤ x.val
      · exact Or.inl hge
      · right; by_contra hno; push Not at hno
        exact hnot ⟨Nat.lt_of_not_ge hge, hno⟩
    · rintro (hge | ⟨v, hv, hveq⟩) hmem
      · rw [hself] at hmem; omega
      · rw [hself] at hmem; exact hmem.2 v hv hveq
  · have heq : x ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ ↔
        x ∈ (deltaAt π g ℓ x).gGapLevelExcedanceLetterPos g (g + ℓ) := by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff]
      constructor <;> intro ⟨hgap, hlev⟩ <;> exact ⟨hgap, by omega⟩
    exact not_congr heq

end FactsABC

/-! ### Section 3: Lemma 3.10 (Excedance Recurrence and Denert Additivity) -/

section Lemma310

variable {m : ℕ}

/-- **Lemma 3.10**: `gGapLevelExcedanceCount g ℓ`
recurrence for `deltaMap` on $\mathcal{W}_{m+1,g,\ell}$. -/
theorem gapLevelExc_deltaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hW : InDomainW g ℓ hg hℓ hn π c) :
    (deltaMap g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
      if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
        π.gGapLevelExcedanceCount g ℓ
      else π.gGapLevelExcedanceCount g ℓ + 1 := by
  have hx_ge : ℓ - 1 ≤ ((denLabel π g ℓ hg hℓ hn).symm c).val :=
    (inDomainW_iff g ℓ hg hℓ hn π c).mp hW
  set x := (denLabel π g ℓ hg hℓ hn).symm c
  set τ := deltaAt π g ℓ x
  have hc_eq : denLabel π g ℓ hg hℓ hn x = c := Equiv.apply_symm_apply _ c
  have hthresh :
      c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 ↔ x ∉ denRemSpaces π g ℓ := by
    rw [← hc_eq]; exact denLabel_le_threshold_iff π hg hℓ hn x
  have hx_rem : x ∈ denRemSpaces π g ℓ ↔ x ∈ τ.gGapLevelExcedanceLetterPos g ℓ := by
    rw [mem_denRemSpaces_iff_cases π hℓ hn]
    have hC := deltaAt_factC π hg hℓ hn hx_ge
    constructor
    · rintro (⟨i, hiA, hieq⟩ | ⟨_, hxlt, hnotE⟩)
      · have := ((mem_prefixA_iff π g ℓ i).mp hiA).2
        have hv := congrArg Fin.val hieq; dsimp at hv; omega
      · by_contra hnot
        rcases hC.1.mp (hC.2.mp hnot) with hge | ⟨v, hvE, hveq⟩
        · omega
        · exact hnotE v hvE hveq
    · intro hmem
      right
      by_contra hnot
      have hdisj : m + 1 - g ≤ x.val ∨
          ∃ v ∈ π.gGapLevelExcl g (g + ℓ), v.val + 1 - g = x.val := by
        by_cases hge : m + 1 - g ≤ x.val
        · exact Or.inl hge
        · right; by_contra hno; push Not at hno
          exact hnot ⟨hx_ge, Nat.lt_of_not_ge hge, hno⟩
      exact (hC.2.mpr (hC.1.mpr hdisj)) hmem
  have hrest :
      ((τ.gGapLevelExcedanceLetterPos g ℓ).filter fun j ↦ j ≠ x ∧ ℓ ≤ j.val + 1).card =
        π.gGapLevelExcedanceCount g ℓ := by
    rw [Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos]
    symm
    refine Finset.card_bij (fun i _ ↦ x.succAbove i)
      (fun i hi ↦ by
        obtain ⟨hiE, hiℓ⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨?_, Fin.succAbove_ne x i, ?_⟩
        · rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix]
            exact (deltaAt_factA π g ℓ hix).1.mpr hiE
          · rw [Fin.succAbove_of_le_castSucc x i hxi]
            exact (deltaAt_factB π hℓ hx_ge hxi).1.mpr hiE
        · rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix, Fin.val_castSucc]; exact hiℓ
          · rw [Fin.succAbove_of_le_castSucc x i hxi, Fin.val_succ]; omega)
      (fun _ _ _ _ h ↦ x.succAbove_right_injective h)
      (fun j hj ↦ by
        obtain ⟨hjE, hjx, hjℓ⟩ := Finset.mem_filter.mp hj
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjx
        refine ⟨i, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix] at hjE
            exact (deltaAt_factA π g ℓ hix).1.mp hjE
          · rw [Fin.succAbove_of_le_castSucc x i hxi] at hjE
            exact (deltaAt_factB π hℓ hx_ge hxi).1.mp hjE
        · rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix, Fin.val_castSucc] at hjℓ; exact hjℓ
          · have hxi' : x.val ≤ i.val := hxi
            omega)
  rw [deltaMap_def, show (denLabel π g ℓ hg hℓ hn).symm c = x from rfl,
    Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos]
  change ((τ.gGapLevelExcedanceLetterPos g ℓ).filter fun j ↦ ℓ ≤ j.val + 1).card = _
  by_cases hle : c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2
  · simp only [hle, ↓reduceIte]
    have hx_not : x ∉ τ.gGapLevelExcedanceLetterPos g ℓ := fun hm ↦
      (hthresh.mp hle) (hx_rem.mpr hm)
    rw [show (τ.gGapLevelExcedanceLetterPos g ℓ).filter (fun j ↦ ℓ ≤ j.val + 1) =
        (τ.gGapLevelExcedanceLetterPos g ℓ).filter (fun j ↦ j ≠ x ∧ ℓ ≤ j.val + 1) from by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hjE, hjℓ⟩
        exact ⟨hjE, fun heq ↦ hx_not (heq ▸ hjE), hjℓ⟩
      · rintro ⟨hjE, _, hjℓ⟩; exact ⟨hjE, hjℓ⟩]
    exact hrest
  · simp only [hle, ↓reduceIte]
    have hx_in : x ∈ τ.gGapLevelExcedanceLetterPos g ℓ := by
      by_contra hnot
      exact hle (hthresh.mpr (mt hx_rem.mp hnot))
    rw [show (τ.gGapLevelExcedanceLetterPos g ℓ).filter (fun j ↦ ℓ ≤ j.val + 1) =
        insert x ((τ.gGapLevelExcedanceLetterPos g ℓ).filter
          (fun j ↦ j ≠ x ∧ ℓ ≤ j.val + 1)) from by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter]; constructor
      · rintro ⟨hjE, hjℓ⟩
        rcases eq_or_ne j x with rfl | hjx
        · exact Or.inl rfl
        · exact Or.inr ⟨hjE, hjx, hjℓ⟩
      · rintro (rfl | ⟨hjE, _, hjℓ⟩)
        · exact ⟨hx_in, by omega⟩
        · exact ⟨hjE, hjℓ⟩,
      Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_filter.mp h).2.1 rfl), hrest]

/-- **Lemma 3.10**: `deltaMap` increments
`gGapLevelDenert g (g + ℓ)` by `c.val` on $\mathcal{W}_{m+1,g,\ell}$. -/
theorem gapLevelDen_add_deltaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hW : InDomainW g ℓ hg hℓ hn π c) :
    (deltaMap g ℓ hg hℓ hn π c).gGapLevelDenert g (g + ℓ) =
      π.gGapLevelDenert g (g + ℓ) + c.val := by
  rw [deltaMap_eq_gapLevelLiuInsert hg hℓ hn hW]
  exact Perm.gGapLevelDenert_gapLevelLiuInsert hg (by omega) (by rw [max_le_iff]; omega) π c

private lemma gapLevelDen_eq_add_decomp {N : ℕ} (σ : Perm (Fin N)) (g ℓ : ℕ) :
    let D := σ.gGapLevelExcedanceLetterPos g ℓ \ σ.gGapLevelExcedanceLetterPos g (g + ℓ)
    let I_ExcD := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ p.1 ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) ∧ p.2 ∈ D
    let I_DNexc := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ p.1 ∈ D ∧ p.2 ∉ σ.gGapLevelExcedanceLetterPos g ℓ ∧ σ p.2 < σ p.1
    σ.gGapLevelDenert g ℓ + I_DNexc.card =
      σ.gGapLevelDenert g (g + ℓ) + (∑ d ∈ D, (d.val + g)) + I_ExcD.card := by
  intro D I_ExcD I_DNexc
  have hsub := Perm.gGapLevelExcedanceLetterPos_add_subset σ g ℓ
  have hExcp_split :
      σ.gGapLevelExcedanceLetterPos g ℓ = σ.gGapLevelExcedanceLetterPos g (g + ℓ) ∪ D :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hExcp_disj : Disjoint (σ.gGapLevelExcedanceLetterPos g (g + ℓ)) D :=
    disjoint_sdiff_self_right
  have hsum_eq : ∑ i ∈ σ.gGapLevelExcedanceLetterPos g ℓ, ((i : ℕ) + g) =
      (∑ i ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ), ((i : ℕ) + g)) +
        ∑ d ∈ D, (d.val + g) := by
    rw [hExcp_split, Finset.sum_union hExcp_disj]
  let I_DD := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ D ∧ p.2 ∈ D ∧ σ p.2 < σ p.1
  have hmem_D_lt : ∀ {d : Fin N}, d ∈ D → (σ d).val + 1 < g + ℓ := fun hd ↦ by
    have h := Finset.mem_sdiff.mp hd
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff] at h
    omega
  have hExcWord : (σ.gGapLevelExcWord g ℓ).wordInvCount =
      (σ.gGapLevelExcWord g (g + ℓ)).wordInvCount + I_ExcD.card + I_DD.card := by
    rw [wordInvCount_gapLevelExcWord_eq_card, wordInvCount_gapLevelExcWord_eq_card]
    let S_all := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ p.1 ∈ σ.gGapLevelExcedanceLetterPos g ℓ ∧
        p.2 ∈ σ.gGapLevelExcedanceLetterPos g ℓ ∧ σ p.2 < σ p.1
    let S_EE := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ p.1 ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) ∧
        p.2 ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) ∧ σ p.2 < σ p.1
    change S_all.card = S_EE.card + I_ExcD.card + I_DD.card
    have hdisj1 : Disjoint S_EE I_ExcD := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2).2.2.2).2
        (Finset.mem_filter.mp hp1).2.2.2.1
    have hdisj2 : Disjoint (S_EE ∪ I_ExcD) I_DD := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have hpD := (Finset.mem_filter.mp hp2).2.2.1
      rcases Finset.mem_union.mp hp1 with h | h
      · exact (Finset.mem_sdiff.mp hpD).2 (Finset.mem_filter.mp h).2.2.1
      · exact (Finset.mem_sdiff.mp hpD).2 (Finset.mem_filter.mp h).2.2.1
    have hunion : S_all = S_EE ∪ I_ExcD ∪ I_DD := by
      ext ⟨a, b⟩
      simp only [S_all, S_EE, I_ExcD, I_DD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hab, haE, hbE, hinv⟩
        by_cases ha_add : a ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ)
        · by_cases hb_add : b ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ)
          · exact Or.inl (Or.inl ⟨hab, ha_add, hb_add, hinv⟩)
          · exact Or.inl (Or.inr ⟨hab, ha_add, Finset.mem_sdiff.mpr ⟨hbE, hb_add⟩⟩)
        · by_cases hb_add : b ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ)
          · have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨haE, ha_add⟩
            have h1 := hmem_D_lt haD
            have h2 := ((Perm.mem_gGapLevelExcedanceLetterPos_iff σ g (g + ℓ) b).mp hb_add).2
            have : (σ b).val < (σ a).val := hinv
            omega
          · exact Or.inr ⟨hab, Finset.mem_sdiff.mpr ⟨haE, ha_add⟩,
              Finset.mem_sdiff.mpr ⟨hbE, hb_add⟩, hinv⟩
      · rintro ((⟨hab, ha_add, hb_add, hinv⟩ | ⟨hab, ha_add, hbD⟩) | ⟨hab, haD, hbD, hinv⟩)
        · exact ⟨hab, hsub ha_add, hsub hb_add, hinv⟩
        · have h1 := ((Perm.mem_gGapLevelExcedanceLetterPos_iff σ g (g + ℓ) a).mp ha_add).2
          have h2 := hmem_D_lt hbD
          exact ⟨hab, hsub ha_add, (Finset.mem_sdiff.mp hbD).1, Fin.lt_def.mpr (by omega)⟩
        · exact ⟨hab, (Finset.mem_sdiff.mp haD).1, (Finset.mem_sdiff.mp hbD).1, hinv⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hNexcWord : (σ.gGapLevelNexcWord g (g + ℓ)).wordInvCount =
      (σ.gGapLevelNexcWord g ℓ).wordInvCount + I_DNexc.card + I_DD.card := by
    rw [wordInvCount_gapLevelNexcWord_eq_card, wordInvCount_gapLevelNexcWord_eq_card]
    let S_all := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ p.1 ∉ σ.gGapLevelExcedanceLetterPos g (g + ℓ) ∧
        p.2 ∉ σ.gGapLevelExcedanceLetterPos g (g + ℓ) ∧ σ p.2 < σ p.1
    let S_NN := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ p.1 ∉ σ.gGapLevelExcedanceLetterPos g ℓ ∧
        p.2 ∉ σ.gGapLevelExcedanceLetterPos g ℓ ∧ σ p.2 < σ p.1
    change S_all.card = S_NN.card + I_DNexc.card + I_DD.card
    have hdisj1 : Disjoint S_NN I_DNexc := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      (Finset.mem_filter.mp hp1).2.2.1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2).2.2.1).1
    have hdisj2 : Disjoint (S_NN ∪ I_DNexc) I_DD := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have hp2D := (Finset.mem_filter.mp hp2).2.2.2.1
      rcases Finset.mem_union.mp hp1 with h | h
      · exact (Finset.mem_filter.mp h).2.2.2.1 (Finset.mem_sdiff.mp hp2D).1
      · exact (Finset.mem_filter.mp h).2.2.2.1 (Finset.mem_sdiff.mp hp2D).1
    have hunion : S_all = S_NN ∪ I_DNexc ∪ I_DD := by
      ext ⟨a, b⟩
      simp only [S_all, S_NN, I_DNexc, I_DD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hab, haN_add, hbN_add, hinv⟩
        by_cases haE : a ∈ σ.gGapLevelExcedanceLetterPos g ℓ
        · have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨haE, haN_add⟩
          by_cases hbE : b ∈ σ.gGapLevelExcedanceLetterPos g ℓ
          · exact Or.inr ⟨hab, haD, Finset.mem_sdiff.mpr ⟨hbE, hbN_add⟩, hinv⟩
          · exact Or.inl (Or.inr ⟨hab, haD, hbE, hinv⟩)
        · by_cases hbE : b ∈ σ.gGapLevelExcedanceLetterPos g ℓ
          · have hbE' := (Perm.mem_gGapLevelExcedanceLetterPos_iff σ g ℓ b).mp hbE
            have ha_lt : a.val < b.val := hab
            have hσ_lt : (σ b).val < (σ a).val := hinv
            exfalso
            exact haE ((Perm.mem_gGapLevelExcedanceLetterPos_iff σ g ℓ a).mpr ⟨by omega, by omega⟩)
          · exact Or.inl (Or.inl ⟨hab, haE, hbE, hinv⟩)
      · rintro ((⟨hab, haN, hbN, hinv⟩ | ⟨hab, haD, hbN, hinv⟩) | ⟨hab, haD, hbD, hinv⟩)
        · exact ⟨hab, fun h ↦ haN (hsub h), fun h ↦ hbN (hsub h), hinv⟩
        · exact ⟨hab, (Finset.mem_sdiff.mp haD).2, fun h ↦ hbN (hsub h), hinv⟩
        · exact ⟨hab, (Finset.mem_sdiff.mp haD).2, (Finset.mem_sdiff.mp hbD).2, hinv⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  rw [Perm.gGapLevelDenert_eq_sum_add_wordInvCount, Perm.gGapLevelDenert_eq_sum_add_wordInvCount,
    hsum_eq, hExcWord, hNexcWord]
  omega

/-- **Lemma 3.10**: `deltaMap` increments
`gGapLevelDenert g ℓ` by `c.val` on $\mathcal{W}_{m+1,g,\ell}$. -/
theorem gapLevelDen_deltaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hW : InDomainW g ℓ hg hℓ hn π c) :
    (deltaMap g ℓ hg hℓ hn π c).gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val := by
  have hx_ge : ℓ - 1 ≤ ((denLabel π g ℓ hg hℓ hn).symm c).val :=
    (inDomainW_iff g ℓ hg hℓ hn π c).mp hW
  set x := (denLabel π g ℓ hg hℓ hn).symm c
  set τ := deltaAt π g ℓ x
  have hadd : τ.gGapLevelDenert g (g + ℓ) = π.gGapLevelDenert g (g + ℓ) + c.val :=
    gapLevelDen_add_deltaMap hg hℓ hn hW
  let Dπ := π.gGapLevelExcedanceLetterPos g ℓ \ π.gGapLevelExcedanceLetterPos g (g + ℓ)
  let Dτ := τ.gGapLevelExcedanceLetterPos g ℓ \ τ.gGapLevelExcedanceLetterPos g (g + ℓ)
  have hd_lt : ∀ {d : Fin m}, d ∈ Dπ → d.castSucc < x ∧ (π d).val + 1 < g + ℓ := fun {d} hd ↦ by
    have h := Finset.mem_sdiff.mp hd
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff] at h
    have hlt : (π d).val + 1 < g + ℓ := by omega
    exact ⟨Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega), hlt⟩
  have hτ_not_add : ∀ {i : Fin m}, i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) →
      τ (x.succAbove i) = (π i).castSucc := fun {i} hiN ↦ by
    have hnt : π i ∉ π.gapLevelLiuTail g (g + ℓ) x := fun hm ↦ by
      rw [Perm.mem_gapLevelLiuTail_iff, Perm.mem_gGapLevelExcl_iff_symm] at hm
      exact hiN ((Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr (by simpa using hm.1))
    rw [show τ = deltaAt π g ℓ x from rfl, deltaAt_def,
      Perm.gapLevelLiuInsertAt_apply_succAbove,
      Perm.formPerm_gapLevelLiuCycleList_notMem π g (g + ℓ) x hnt]
  have hτx_ge : g + ℓ ≤ (τ x).val + 1 := by
    rw [show τ = deltaAt π g ℓ x from rfl, deltaAt_def, Perm.gapLevelLiuInsertAt_apply_same,
      Perm.formPerm_gapLevelLiuCycleList_last]
    split_ifs with hnil
    · rw [Fin.val_last]; omega
    · have hm := (Perm.mem_gapLevelLiuTail_iff π g (g + ℓ) x _).mp (List.head_mem hnil)
      have hvs := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) _).mp hm.1
      rw [Fin.val_castSucc]; exact hvs.2
  have hD_eq : Dτ = Dπ.map Fin.castSuccEmb := by
    ext j
    simp only [Dτ, Dπ, Finset.mem_sdiff, Finset.mem_map, Fin.castSuccEmb_apply]
    rcases eq_or_ne j x with rfl | hjx
    · constructor
      · rintro ⟨hx1, hx2⟩
        dsimp only [τ] at hx1 hx2
        exact absurd ((deltaAt_factC π hg hℓ hn hx_ge).2.mpr hx2) (not_not.mpr hx1)
      · rintro ⟨d, hd, hdx⟩
        have := (hd_lt (Finset.mem_sdiff.mpr hd)).1
        exact absurd hdx this.ne
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjx
      rcases lt_or_ge i.castSucc x with hix | hxi
      · rw [Fin.succAbove_of_castSucc_lt x i hix]
        have hA := deltaAt_factA π g ℓ hix
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨i, ⟨hA.1.mp h1, fun hi2 ↦ h2 (hA.2.mpr hi2)⟩, rfl⟩, ?_⟩
        rintro ⟨d, hd, hdi⟩
        obtain rfl := Fin.castSucc_inj.mp hdi
        exact ⟨hA.1.mpr hd.1, fun h ↦ hd.2 (hA.2.mp h)⟩
      · rw [Fin.succAbove_of_le_castSucc x i hxi]
        have hB := deltaAt_factB (g := g) π hℓ hx_ge hxi
        have hxi' : x.val ≤ i.val := hxi
        constructor
        · rintro ⟨h1, h2⟩
          have hi1 := hB.1.mp h1
          have hi2 := mt hB.2.mpr h2
          have hiE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mp hi1
          exact absurd
            ((Perm.mem_gGapLevelExcedanceLetterPos_iff π g (g + ℓ) i).mpr ⟨hiE.1, by omega⟩)
            hi2
        · rintro ⟨d, hd, hdi⟩
          have hd_lt' := (hd_lt (Finset.mem_sdiff.mpr hd)).1
          have h1 : d.val < x.val := hd_lt'
          have h2 : d.val = i.val + 1 := by simpa using congrArg Fin.val hdi
          omega
  have hsum_D : ∑ d ∈ Dτ, (d.val + g) = ∑ d ∈ Dπ, (d.val + g) := by
    rw [hD_eq, Finset.sum_map]; rfl
  let I_ExcDπ := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) ∧ p.2 ∈ Dπ
  let I_ExcDτ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) ∧ p.2 ∈ Dτ
  have hcard_ExcD : I_ExcDπ.card = I_ExcDτ.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc))
      (fun ⟨a, b⟩ hab ↦ by
        obtain ⟨hlt, haE, hbD⟩ := (Finset.mem_filter.mp hab).2
        have hbx := (hd_lt hbD).1
        have hax : a.castSucc < x := lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) hbx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.mpr hlt,
          (deltaAt_factA π g ℓ hax).2.mpr haE,
          hD_eq ▸ Finset.mem_map.mpr ⟨b, hbD, rfl⟩⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj h).1)
        (Fin.castSucc_inj.mp (Prod.mk.inj h).2))
      (fun ⟨a, b⟩ hab ↦ by
        obtain ⟨hlt, haE, hbD⟩ := (Finset.mem_filter.mp hab).2
        rw [hD_eq, Finset.mem_map] at hbD
        obtain ⟨d, hdD, rfl⟩ := hbD
        have hdx := (hd_lt hdD).1
        have hax : a < x := lt_trans hlt hdx
        have ha_lt_m : a.val < m := by
          have : a.val < d.castSucc.val := hlt
          rw [Fin.val_castSucc] at this; exact lt_trans this d.isLt
        let i : Fin m := ⟨a.val, ha_lt_m⟩
        have hia : i.castSucc = a := Fin.ext rfl
        have hix : i.castSucc < x := hia ▸ hax
        exact ⟨(i, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.mp (hia ▸ hlt),
          (deltaAt_factA π g ℓ hix).2.mp (hia ▸ haE), hdD⟩,
          Prod.ext hia rfl⟩)
  let I_DNexcπ := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ Dπ ∧ p.2 ∉ π.gGapLevelExcedanceLetterPos g ℓ ∧ π p.2 < π p.1
  let I_DNexcτ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ Dτ ∧ p.2 ∉ τ.gGapLevelExcedanceLetterPos g ℓ ∧ τ p.2 < τ p.1
  have hcard_DNexc : I_DNexcπ.card = I_DNexcτ.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1.castSucc, x.succAbove p.2))
      (fun ⟨d, i⟩ hdi ↦ by
        obtain ⟨hdi_lt, hdD, hiN, hinv⟩ := (Finset.mem_filter.mp hdi).2
        have hdx := (hd_lt hdD).1
        have hdN_add : d ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := (Finset.mem_sdiff.mp hdD).2
        have hiN_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦
          hiN (Perm.gGapLevelExcedanceLetterPos_add_subset π g ℓ hm)
        have hτd : τ d.castSucc = (π d).castSucc := by
          rw [← Fin.succAbove_of_castSucc_lt x d hdx]
          exact hτ_not_add hdN_add
        have hτi : τ (x.succAbove i) = (π i).castSucc := hτ_not_add hiN_add
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
          hD_eq ▸ Finset.mem_map.mpr ⟨d, hdD, rfl⟩, ?_, ?_⟩
        · rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix]
            exact Fin.castSucc_lt_castSucc_iff.mpr hdi_lt
          · rw [Fin.succAbove_of_le_castSucc x i hxi]
            exact Fin.lt_def.mpr (by
              have : x.val ≤ i.val := hxi; have : d.val < x.val := hdx; dsimp; omega)
        · rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix]
            exact mt (deltaAt_factA π g ℓ hix).1.mp hiN
          · rw [Fin.succAbove_of_le_castSucc x i hxi]
            exact mt (deltaAt_factB π hℓ hx_ge hxi).1.mp hiN
        · rw [hτi, hτd, Fin.castSucc_lt_castSucc_iff]; exact hinv)
      (fun ⟨d₁, i₁⟩ _ ⟨d₂, i₂⟩ _ h ↦
        Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj h).1)
          (x.succAbove_right_injective (Prod.mk.inj h).2))
      (fun ⟨a, b⟩ hab ↦ by
        obtain ⟨hlt, haD, hbN, hinv⟩ := (Finset.mem_filter.mp hab).2
        simp only [hD_eq, Finset.mem_map, Fin.castSuccEmb_apply] at haD
        obtain ⟨d, hdD, rfl⟩ := haD
        have hdx := (hd_lt hdD).1
        have hd_val_lt := (hd_lt hdD).2
        have hdN_add : d ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := (Finset.mem_sdiff.mp hdD).2
        have hτd : τ d.castSucc = (π d).castSucc := by
          rw [← Fin.succAbove_of_castSucc_lt x d hdx]
          exact hτ_not_add hdN_add
        have hbx : b ≠ x := fun hbx ↦ by
          subst hbx
          have h1 : (τ x).val < (τ d.castSucc).val := hinv
          rw [hτd, Fin.val_castSucc] at h1
          omega
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hbx
        have hiN : i ∉ π.gGapLevelExcedanceLetterPos g ℓ := by
          rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix] at hbN
            exact mt (deltaAt_factA π g ℓ hix).1.mpr hbN
          · rw [Fin.succAbove_of_le_castSucc x i hxi] at hbN
            exact mt (deltaAt_factB π hℓ hx_ge hxi).1.mpr hbN
        have hiN_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦
          hiN (Perm.gGapLevelExcedanceLetterPos_add_subset π g ℓ hm)
        have hτi : τ (x.succAbove i) = (π i).castSucc := hτ_not_add hiN_add
        have hdi_lt : d < i := by
          dsimp only at hlt
          rcases lt_or_ge i.castSucc x with hix | hxi
          · rw [Fin.succAbove_of_castSucc_lt x i hix, Fin.castSucc_lt_castSucc_iff] at hlt
            exact hlt
          · exact Fin.castSucc_lt_castSucc_iff.mp (lt_of_lt_of_le hdx hxi)
        have hinv_π : π i < π d := by
          dsimp only at hinv
          rw [hτi, hτd, Fin.castSucc_lt_castSucc_iff] at hinv; exact hinv
        exact ⟨(d, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi_lt, hdD, hiN, hinv_π⟩, rfl⟩)
  have hπ := gapLevelDen_eq_add_decomp π g ℓ
  have hτ := gapLevelDen_eq_add_decomp τ g ℓ
  dsimp only at hπ hτ
  change π.gGapLevelDenert g ℓ + I_DNexcπ.card =
      π.gGapLevelDenert g (g + ℓ) + (∑ d ∈ Dπ, (d.val + g)) + I_ExcDπ.card at hπ
  change τ.gGapLevelDenert g ℓ + I_DNexcτ.card =
      τ.gGapLevelDenert g (g + ℓ) + (∑ d ∈ Dτ, (d.val + g)) + I_ExcDτ.card at hτ
  rw [deltaMap_def, show (denLabel π g ℓ hg hℓ hn).symm c = x from rfl]
  change τ.gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val
  omega

end Lemma310

/-! ### Section 4: Claim 1, Lemma 3.11, and Lemma 4.4 -/

section Lemma311And44

variable {m : ℕ}

/-- **Claim 1 (`main.tex` L1416)**: `x` is a `(g, g + ℓ)`-grande-fixed place of
`deltaAt π g ℓ x`. -/
theorem deltaAt_isGapLevelGrandeFixedAt_self (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (x : Fin (m + 1)) :
    (deltaAt π g ℓ x).IsGapLevelGrandeFixedAt g (g + ℓ) x := by
  rw [deltaAt_def]
  exact Perm.isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_self
    π hg (by rw [max_le_iff]; omega) x

/-- **Claim 1 (`main.tex` L1416)**, strict-right half: no position `z > x` is a
`(g, g + ℓ)`-grande-fixed place of `deltaAt π g ℓ x`. -/
theorem deltaAt_not_isGapLevelGrandeFixedAt_of_lt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x z : Fin (m + 1)} (hxz : x < z) :
    ¬ (deltaAt π g ℓ x).IsGapLevelGrandeFixedAt g (g + ℓ) z := by
  rw [deltaAt_def]
  exact Perm.not_isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_of_lt
    π hg (by rw [max_le_iff]; omega) hxz

/-- **Lemma 3.11, part 1**: on $\mathcal{W}_{m+1,g,\ell}$, `deltaMap`
maps outside $\mathfrak{S}_{m+1,g,\ell}$. -/
theorem deltaMap_mem_not_inPermSet {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hW : InDomainW g ℓ hg hℓ hn π c) :
    ¬ InPermSet g ℓ (deltaMap g ℓ hg hℓ hn π c) := by
  have hx_ge : ℓ - 1 ≤ ((denLabel π g ℓ hg hℓ hn).symm c).val :=
    (inDomainW_iff g ℓ hg hℓ hn π c).mp hW
  rw [inPermSet_iff]; push Not
  exact ⟨(denLabel π g ℓ hg hℓ hn).symm c, hx_ge,
    deltaAt_isGapLevelGrandeFixedAt_self π hg hn _⟩

/-- **Lemma 3.11, part 2**: `deltaMap` is injective on
$\mathcal{W}_{m+1,g,\ell}$. -/
theorem deltaMap_injOn {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Set.InjOn (fun p : Perm (Fin m) × Fin (m + 1) ↦ deltaMap g ℓ hg hℓ hn p.1 p.2)
      {p | InDomainW g ℓ hg hℓ hn p.1 p.2} := by
  rintro ⟨π₁, c₁⟩ hW₁ ⟨π₂, c₂⟩ hW₂ heq
  dsimp only at heq
  rw [deltaMap_eq_gapLevelLiuInsert hg hℓ hn hW₁,
    deltaMap_eq_gapLevelLiuInsert hg hℓ hn hW₂] at heq
  exact (Perm.gapLevelLiuInsert m g (g + ℓ) hg (by omega)
    (by rw [max_le_iff]; omega)).injective heq

/-- Section 4 coincidence: on $\mathcal{W}_{m+1,g,\ell}$, the `addLevelDenLabel` preimage agrees
with the `denLabel` preimage, so `deltaMap` matches direct insertion at `(addLevelDenLabel).symm c`.
-/
theorem deltaMap_eq_addLevel {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hge : ℓ - 1 ≤ ((addLevelDenLabel π g ℓ hg hℓ hn).symm c).val) :
    deltaMap g ℓ hg hℓ hn π c =
      deltaAt π g ℓ ((addLevelDenLabel π g ℓ hg hℓ hn).symm c) := by
  have heq := addLevelDenLabel_eq_denLabel_of_ge π hg hℓ hn hge
  rw [Equiv.apply_symm_apply] at heq
  have hsymm : (denLabel π g ℓ hg hℓ hn).symm c = (addLevelDenLabel π g ℓ hg hℓ hn).symm c :=
    (denLabel π g ℓ hg hℓ hn).injective (by rw [Equiv.apply_symm_apply, ← heq])
  rw [deltaMap_def, hsymm]

/-- **Lemma 4.4**: Section 4
specification of `deltaMap` on $\mathcal{W}_{m+1,g,\ell}$ with respect to `addLevelDenLabel`. -/
theorem deltaMap_spec_addLevel {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    (∀ π c, (c = 0 ∨ ℓ - 1 ≤ ((addLevelDenLabel π g ℓ hg hℓ hn).symm c).val) →
      ¬ InPermSet g ℓ (deltaMap g ℓ hg hℓ hn π c) ∧
      (deltaMap g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
        (if c.val ≤ π.gGapLevelExcedanceCount g ℓ + g + ℓ - 2 then
          π.gGapLevelExcedanceCount g ℓ
        else π.gGapLevelExcedanceCount g ℓ + 1) ∧
      (deltaMap g ℓ hg hℓ hn π c).gGapLevelDenert g (g + ℓ) =
        π.gGapLevelDenert g (g + ℓ) + c.val) ∧
    Set.InjOn (fun p : Perm (Fin m) × Fin (m + 1) ↦ deltaMap g ℓ hg hℓ hn p.1 p.2)
      {p | p.2 = 0 ∨ ℓ - 1 ≤ ((addLevelDenLabel p.1 g ℓ hg hℓ hn).symm p.2).val} := by
  have heq_set :
      {p : Perm (Fin m) × Fin (m + 1) |
        p.2 = 0 ∨ ℓ - 1 ≤ ((addLevelDenLabel p.1 g ℓ hg hℓ hn).symm p.2).val} =
      {p : Perm (Fin m) × Fin (m + 1) | InDomainW g ℓ hg hℓ hn p.1 p.2} := by
    ext ⟨π, c⟩
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, inDomainW_iff_addLevel]
    exact ⟨fun h ↦ h.elim
      (fun h0 ↦ by subst h0; simp only [addLevelDenLabel_symm_zero, Fin.val_last]; omega) id,
      Or.inr⟩
  refine ⟨fun π c hc ↦ ?_, heq_set ▸ deltaMap_injOn hg hℓ hn⟩
  have hW : InDomainW g ℓ hg hℓ hn π c := by
    rw [inDomainW_iff_addLevel]
    exact hc.elim
      (fun h0 ↦ by subst h0; simp only [addLevelDenLabel_symm_zero, Fin.val_last]; omega) id
  exact ⟨deltaMap_mem_not_inPermSet hg hℓ hn hW, gapLevelExc_deltaMap hg hℓ hn hW,
    gapLevelDen_add_deltaMap hg hℓ hn hW⟩

end Lemma311And44

end Papers.arxiv_2501_12083
