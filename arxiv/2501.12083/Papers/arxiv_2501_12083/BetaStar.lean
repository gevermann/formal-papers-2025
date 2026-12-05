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

public import Papers.arxiv_2501_12083.BetaGenDen

/-!
# The Map $\beta^*_{n,g,\ell}$ for `arxiv-2501.12083`

This module instantiates the unified Step 1--3 construction from `BetaGen` and `BetaGenDen` on the
prefix set `prefixBStar π g ℓ` to define `betaStarMid`, `betaStarAt`, and `betaStarMap`, and
proves Lemma 4.3 (`gapLevelExc_betaStarMap`, `gapLevelDen_add_betaStarMap`,
`betaStarMap_mem_inPermSet_diff`, `betaStarMap_injOn`).

## Main declarations

* `betaStarMid`, `betaStarAt`, `betaStarMap`, `betaStarMap_eq_betaStarAt`: the
  $\beta^*_{n,g,\ell}$ construction on `prefixBStar π g ℓ`.
* `prefixBStar_spec`, `prefixBStar_iff_not_excp_add`, `gapLevelExcp_add_betaStarMid`,
  `gapLevelExcl_add_betaStarMid`: `prefixBStar` specifications and Step 1--2 characterizations.
* `gapLevelExc_betaStarMap`, `gapLevelDen_add_betaStarMap`, `betaStarMap_mem_inPermSet_diff`,
  `betaStarMap_injOn`: Lemma 4.3.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L1561--1581: definition of $\beta^*_{n,g,\ell}$ on $\mathcal{Y}^*_{n,g,\ell}$.
  - L1596--1607: Lemma 4.3.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

/-! ### Section 1: Definition of $\beta^*_{m+1,g,\ell}$ -/

section BetaStarDef

variable {m : ℕ}

/-- The intermediate Step 1+2 permutation $\theta$ for $\beta^*_{m+1,g,\ell}$ at `x : Fin m`. -/
noncomputable def betaStarMid (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) : Perm (Fin (m + 1)) :=
  prefixPermMid π g ℓ hn (prefixBStar π g ℓ) x

theorem betaStarMid_def (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (x : Fin m) :
    betaStarMid π g ℓ hn x = prefixPermMid π g ℓ hn (prefixBStar π g ℓ) x := by rfl

/-- The Step 1+2+3 permutation $\beta^*_{m+1,g,\ell}(\pi, c)$ evaluated at explicit `x : Fin m`.
-/
noncomputable def betaStarAt (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) : Perm (Fin (m + 1)) :=
  betaGen π g ℓ hn (prefixBStar π g ℓ) x

theorem betaStarAt_def (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (x : Fin m) :
    betaStarAt π g ℓ hn x = betaGen π g ℓ hn (prefixBStar π g ℓ) x := by rfl

/-- The map $\beta^*_{m+1,g,\ell} : \mathcal{Y}^*_{m+1,g,\ell} \to
\mathfrak{S}_{m+1,g,\ell} \setminus \mathfrak{S}^{(1)}_{m+1,g,\ell}$ (totalized to `1` outside
$\mathcal{Y}^*_{m+1,g,\ell}$). -/
noncomputable def betaStarMap (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  let x₀ := (addLevelDenLabel π g ℓ hg hℓ hn).symm c
  if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixBStar π g ℓ then
    betaStarAt π g ℓ hn ⟨x₀.val, hx.1⟩
  else 1

theorem betaStarMap_def (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    betaStarMap g ℓ hg hℓ hn π c =
      let x₀ := (addLevelDenLabel π g ℓ hg hℓ hn).symm c
      if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixBStar π g ℓ then
        betaStarAt π g ℓ hn ⟨x₀.val, hx.1⟩
      else 1 := by rfl

/-- Evaluation of `betaStarMap` when `c` is the `addLevelDenLabel` of `x.castSucc` for
`x ∈ prefixBStar π g ℓ`. -/
theorem betaStarMap_eq_betaStarAt {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} {x : Fin m} (hx : x ∈ prefixBStar π g ℓ)
    (hcx : addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = c) :
    betaStarMap g ℓ hg hℓ hn π c = betaStarAt π g ℓ hn x := by
  have hx₀ : (addLevelDenLabel π g ℓ hg hℓ hn).symm c = x.castSucc :=
    (Equiv.symm_apply_eq _).mpr hcx.symm
  have hlt_x : ((addLevelDenLabel π g ℓ hg hℓ hn).symm c).val < m := by
    rw [hx₀]; exact x.isLt
  have hx_eq₀ : (⟨((addLevelDenLabel π g ℓ hg hℓ hn).symm c).val, hlt_x⟩ : Fin m) = x :=
    Fin.ext (by simpa using congrArg Fin.val hx₀)
  rw [betaStarMap_def]; dsimp only
  split_ifs with hcond
  · have hxeq : (⟨((addLevelDenLabel π g ℓ hg hℓ hn).symm c).val, hcond.1⟩ : Fin m) = x :=
      Fin.ext (by simpa using congrArg Fin.val hx₀)
    rw [hxeq]
  · exact absurd ⟨hlt_x, hx_eq₀ ▸ hx⟩ hcond

end BetaStarDef

/-! ### Section 2: `prefixBStar` Specifications and Step 1--2 Characterizations -/

section PrefixBStarSpecs

variable {m : ℕ}

/-- Every `i ∈ prefixBStar π g ℓ` satisfies `i.val + 1 < ℓ` and `(π i).val + 1 < g + ℓ`. -/
theorem prefixBStar_spec (π : Perm (Fin m)) (g ℓ : ℕ) :
    ∀ i ∈ prefixBStar π g ℓ, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ := by
  intro i hi
  rw [mem_prefixBStar_iff] at hi
  exact ⟨hi.2, hi.1⟩

/-- Left of `ℓ - 1`, `prefixBStar π g ℓ` coincides with non-`(g, g + ℓ)`-excedance indices of
`π`. -/
theorem prefixBStar_iff_not_excp_add (π : Perm (Fin m)) (g ℓ : ℕ) :
    ∀ i : Fin m, i.val + 1 < ℓ →
      (i ∈ prefixBStar π g ℓ ↔ i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ)) := by
  intro i hi
  rw [mem_prefixBStar_iff_not_excp_add]
  exact and_iff_left hi

/-- Exact characterization of `(betaStarMid π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ)`.
-/
theorem gapLevelExcp_add_betaStarMid {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1}
    {x : Fin m} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hx : x ∈ prefixBStar π g ℓ) :
    (betaStarMid π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ) =
      insert x.castSucc
        ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).map
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) := by
  rw [betaStarMid_def]
  exact gapLevelExcp_prefixPermMid_eq_of_level hg hℓ (prefixBStar_spec π g ℓ) hx
    (Nat.le_add_left ℓ g) le_rfl (prefixBStar_iff_not_excp_add π g ℓ)

/-- The `(g, g + ℓ)`-excedance letters of `betaStarMid π g ℓ hn x` are
`insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)`. -/
theorem gapLevelExcl_add_betaStarMid {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1}
    {x : Fin m} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hx : x ∈ prefixBStar π g ℓ) :
    (betaStarMid π g ℓ hn x).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  rw [betaStarMid_def]
  exact gapLevelExcl_add_prefixPermMid hg hℓ (prefixBStar_spec π g ℓ) hx

end PrefixBStarSpecs

/-! ### Section 3: Excedance, `(g + ℓ)`-Denert Increment, Codomain, and Injectivity for $\beta^*$
-/

section Lemma43

variable {m : ℕ}

/-- `betaStarMap` preserves `gGapLevelExcedanceCount g ℓ` on `InDomainYStar`. -/
theorem gapLevelExc_betaStarMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hYS : InDomainYStar g ℓ hg hℓ hn π c) :
    (betaStarMap g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
      π.gGapLevelExcedanceCount g ℓ := by
  obtain ⟨x, hxBS, hcx⟩ := (inDomainYStar_iff g ℓ hg hℓ hn π c).mp hYS
  rw [betaStarMap_eq_betaStarAt hg hℓ hn hxBS hcx, betaStarAt_def]
  exact betaGen_gapLevelExc hg hℓ (prefixBStar_spec π g ℓ) hxBS

/-- On `InDomainYStar`, `betaStarMap` increments `gGapLevelDenert g (g + ℓ)` by `c.val`. -/
theorem gapLevelDen_add_betaStarMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hYS : InDomainYStar g ℓ hg hℓ hn π c) :
    (betaStarMap g ℓ hg hℓ hn π c).gGapLevelDenert g (g + ℓ) =
      π.gGapLevelDenert g (g + ℓ) + c.val := by
  obtain ⟨x, hxBS, hcx⟩ := (inDomainYStar_iff g ℓ hg hℓ hn π c).mp hYS
  rw [betaStarMap_eq_betaStarAt hg hℓ hn hxBS hcx, betaStarAt_def]
  have hgen := betaGen_gapLevelDen (π := π) (g := g) (ℓ := ℓ) (hn := hn) (S := prefixBStar π g ℓ)
    (x := x) hg hℓ (prefixBStar_spec π g ℓ) hxBS (Nat.le_add_left ℓ g) le_rfl
    (prefixBStar_iff_not_excp_add π g ℓ)
  have hden : c.val =
      g + (π.gGapLevelExcl g (g + ℓ)).card +
        ((prefixBStar π g ℓ).filter fun j ↦ j < x).card :=
    hcx ▸ addLevelDenLabel_apply_prefixBStar π hg hℓ hn hxBS
  have hexcl := card_prefixA_add_gapLevelExc π g ℓ
  have hx_not_A : x ∉ prefixA π g ℓ :=
    Finset.disjoint_right.mp (disjoint_prefixA_prefixBStar π g ℓ) hxBS
  have hA_split : (prefixA π g ℓ).card =
      ((prefixA π g ℓ).filter fun j ↦ j < x).card +
        ((prefixA π g ℓ).filter fun j ↦ x < j).card := by
    have h := Finset.card_filter_add_card_filter_not (s := prefixA π g ℓ) (p := fun j ↦ j < x)
    have hnot : (prefixA π g ℓ).filter (fun j ↦ ¬ j < x) =
        (prefixA π g ℓ).filter fun j ↦ x < j := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hj, hnot⟩ ↦ ⟨hj, lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦
        hx_not_A (heq ▸ hj)⟩, fun ⟨hj, hxj⟩ ↦ ⟨hj, lt_asymm hxj⟩⟩
    rw [hnot] at h; exact h.symm
  have hA_gt : ((prefixA π g ℓ).filter fun j ↦ x < j).card =
      ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i ↦
        x < i ∧ i.val + 1 < ℓ).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, mem_prefixA_iff_excp_add]
    tauto
  have hlt_disj : Disjoint ((prefixA π g ℓ).filter fun j ↦ j < x)
      ((prefixBStar π g ℓ).filter fun j ↦ j < x) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      Finset.disjoint_left.mp (disjoint_prefixA_prefixBStar π g ℓ)
        (Finset.mem_filter.mp hj1).1 (Finset.mem_filter.mp hj2).1
  have hlt_union : ((prefixA π g ℓ).filter fun j ↦ j < x) ∪
        ((prefixBStar π g ℓ).filter fun j ↦ j < x) =
      Finset.univ.filter fun j : Fin m ↦ j < x := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_prefixA_iff, mem_prefixBStar_iff]
    have hxℓ := (prefixBStar_spec π g ℓ x hxBS).1
    constructor
    · rintro (⟨⟨_, _⟩, hjx⟩ | ⟨⟨_, _⟩, hjx⟩) <;> exact hjx
    · intro hjx
      have hjℓ : j.val + 1 < ℓ := by have : j.val < x.val := hjx; omega
      by_cases hgl : g + ℓ ≤ (π j).val + 1
      · exact Or.inl ⟨⟨hgl, hjℓ⟩, hjx⟩
      · exact Or.inr ⟨⟨Nat.lt_of_not_ge hgl, hjℓ⟩, hjx⟩
  have hlt_card : (Finset.univ.filter fun j : Fin m ↦ j < x).card = x.val :=
    (Finset.card_bij
      (s := Finset.univ.filter fun j : Fin m ↦ j < x)
      (t := (Finset.univ : Finset (Fin x.val)))
      (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin x.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin x.val → ℕ) h))
      (fun b _ ↦ ⟨⟨b.val, Nat.lt_trans b.isLt x.isLt⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
  have hx_sum : ((prefixA π g ℓ).filter fun j ↦ j < x).card +
      ((prefixBStar π g ℓ).filter fun j ↦ j < x).card = x.val := by
    rw [← Finset.card_union_of_disjoint hlt_disj, hlt_union, hlt_card]
  omega

/-- On `InDomainYStar`, `betaStarMap` lands in `InPermSet g ℓ` outside `InPermSet1 g ℓ hn`. -/
theorem betaStarMap_mem_inPermSet_diff {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hYS : InDomainYStar g ℓ hg hℓ hn π c) :
    InPermSet g ℓ (betaStarMap g ℓ hg hℓ hn π c) ∧
      ¬ InPermSet1 g ℓ hn (betaStarMap g ℓ hg hℓ hn π c) := by
  obtain ⟨x, hxBS, hcx⟩ := (inDomainYStar_iff g ℓ hg hℓ hn π c).mp hYS
  rw [betaStarMap_eq_betaStarAt hg hℓ hn hxBS hcx, betaStarAt_def]
  exact ⟨betaGen_inPermSet hg hℓ (prefixBStar_spec π g ℓ) hxBS,
    betaGen_not_inPermSet1 hℓ (prefixBStar_spec π g ℓ) hxBS⟩

/-- `betaStarMap` is injective on `InDomainYStar`. -/
theorem betaStarMap_injOn {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Set.InjOn (fun p : Perm (Fin m) × Fin (m + 1) ↦ betaStarMap g ℓ hg hℓ hn p.1 p.2)
      {p | InDomainYStar g ℓ hg hℓ hn p.1 p.2} := by
  rintro ⟨π₁, c₁⟩ hYS₁ ⟨π₂, c₂⟩ hYS₂ heq
  obtain ⟨x₁, hx₁, hcx₁⟩ := (inDomainYStar_iff g ℓ hg hℓ hn π₁ c₁).mp hYS₁
  obtain ⟨x₂, hx₂, hcx₂⟩ := (inDomainYStar_iff g ℓ hg hℓ hn π₂ c₂).mp hYS₂
  dsimp only at heq
  rw [betaStarMap_eq_betaStarAt hg hℓ hn hx₁ hcx₁,
    betaStarMap_eq_betaStarAt hg hℓ hn hx₂ hcx₂, betaStarAt_def, betaStarAt_def] at heq
  obtain ⟨rfl, rfl⟩ := betaGen_eq_imp_recover hg hℓ hn (Nat.le_add_left ℓ g) le_rfl
    (prefixBStar_spec π₁ g ℓ) hx₁ (prefixBStar_iff_not_excp_add π₁ g ℓ)
    (prefixBStar_spec π₂ g ℓ) hx₂ (prefixBStar_iff_not_excp_add π₂ g ℓ) heq
  rw [← hcx₁, ← hcx₂]

end Lemma43

end Papers.arxiv_2501_12083
