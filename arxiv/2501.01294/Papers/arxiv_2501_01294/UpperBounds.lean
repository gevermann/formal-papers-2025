module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_01294.Defs

/-!
# Existence of `alpha` and Upper Bound Constructions

Formalization of Section 2 of Reiher and Schülke (*Minimum degree in
simplicial complexes*, `arXiv:2501.01294v1`).

## Main declarations

- `Papers.arxiv_2501_01294.powerComplex`: the complete simplicial complex `𝒫([n])` on `n`
  vertices, with `#edges = 2 ^ n`, `#vertices = n`, and `minDegree = 2 ^ (n - 1)` for `1 ≤ n`.
- `Papers.arxiv_2501_01294.alpha_isGreatest`: `alpha d` is the greatest element of
  `admissibleSet d`, together with `Papers.arxiv_2501_01294.le_alpha_iff`,
  `Papers.arxiv_2501_01294.le_alpha_of_forall_type`, and
  `Papers.arxiv_2501_01294.alpha_le_of_lt_minDegree`.
- `Papers.arxiv_2501_01294.alpha_le_card_sub_one_div_card_vertices`: taking arbitrarily many
  disjoint copies of a non-trivial complex `𝒮` with `d < δ(𝒮)` gives
  `α(d) ≤ (|𝒮| - 1) / |V(𝒮)|`.
- `Papers.arxiv_2501_01294.alpha_two_pow_sub_one_le`:
  `α(2 ^ d - 1) ≤ (2 ^ (d + 1) - 1) / (d + 1)`.
- `Papers.arxiv_2501_01294.truncatedPowerComplex`,
  `Papers.arxiv_2501_01294.alpha_two_pow_sub_le`: for `1 ≤ m ≤ d`,
  `α(2 ^ d - m) ≤ (2 ^ (d + 1) - m) / (d + 1)`.
- `Papers.arxiv_2501_01294.beyondComplex`,
  `Papers.arxiv_2501_01294.alpha_two_pow_sub_sub_one_le`,
  `Papers.arxiv_2501_01294.alpha_eleven_le`: for `d ≥ 2`,
  `α(2 ^ d - d - 1) ≤ (2 ^ (d + 1) - d - 3 / 2) / (d + 1)`, and for `d = 4`, `α(11) ≤ 53 / 10`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:upperbounds}`, lines 628–730):
  - Lines 630–651 (existence of `α(d)`): `alpha_isGreatest`, `le_alpha_iff`,
    `le_alpha_of_forall_type`, `alpha_le_of_lt_minDegree`.
  - Lemma 2.1: `alpha_le_card_sub_one_div_card_vertices`.
  - Construction 1: `powerComplex`, `alpha_two_pow_sub_one_le`.
  - Construction 2: `truncatedPowerComplex`, `alpha_two_pow_sub_le`.
  - Construction 3 (`\label{constr:beyond}`, `\eqref{eq:1551}`): `beyondComplex`,
    `alpha_two_pow_sub_sub_one_le`, `alpha_eleven_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2501_01294

universe u

section PowerComplex

/-- The full powerset simplicial complex `𝒫([n])` on vertex set `{0, ..., n - 1}`. -/
def powerComplex (n : ℕ) : FinSimplicialComplex ℕ where
  edges := (Finset.range n).powerset
  nonempty := Finset.powerset_nonempty _
  down_closed _ _ hS hsub := Finset.mem_powerset.mpr (hsub.trans (Finset.mem_powerset.mp hS))

/-- Explicit edge set of `powerComplex n`. -/
theorem edges_powerComplex (n : ℕ) :
    (powerComplex n).edges = (Finset.range n).powerset :=
  rfl

@[simp, grind =]
theorem mem_powerComplex_iff {n : ℕ} {S : Finset ℕ} :
    S ∈ powerComplex n ↔ S ⊆ Finset.range n := by
  rw [← FinSimplicialComplex.mem_edges_iff, edges_powerComplex, Finset.mem_powerset]

/-- `powerComplex n` has `2 ^ n` edges. -/
theorem card_edges_powerComplex (n : ℕ) :
    #(powerComplex n).edges = 2 ^ n := by
  rw [edges_powerComplex, Finset.card_powerset, Finset.card_range]

/-- The vertex set of `powerComplex n` is `Finset.range n`. -/
theorem vertices_powerComplex (n : ℕ) :
    (powerComplex n).vertices = Finset.range n := by
  ext x
  rw [FinSimplicialComplex.mem_vertices_iff]
  constructor
  · rintro ⟨F, hF, hx⟩
    exact (mem_powerComplex_iff.mp hF) hx
  · intro hx
    exact ⟨{x}, mem_powerComplex_iff.mpr (Finset.singleton_subset_iff.mpr hx),
      Finset.mem_singleton_self x⟩

/-- `powerComplex n` has `n` vertices. -/
theorem card_vertices_powerComplex (n : ℕ) :
    #(powerComplex n).vertices = n := by
  rw [vertices_powerComplex, Finset.card_range]

private lemma card_powerset_filter_mem {V : Finset ℕ} {x : ℕ} (hx : x ∈ V) :
    #(V.powerset.filter (x ∈ ·)) = 2 ^ (#V - 1) := by
  have himg : V.powerset.filter (x ∈ ·) = (V.erase x).powerset.image (insert x) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hS, hxS⟩
      exact ⟨S.erase x, Finset.erase_subset_erase x hS, Finset.insert_erase hxS⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Finset.insert_subset hx (hT.trans (Finset.erase_subset x V)),
        Finset.mem_insert_self x T⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_erase_of_mem hx]
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    have h1 : x ∉ T₁ := fun h ↦ Finset.notMem_erase x V (hT₁ h)
    have h2 : x ∉ T₂ := fun h ↦ Finset.notMem_erase x V (hT₂ h)
    have hEr := congrArg (·.erase x) hEq
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at hEr

/-- Every vertex `x < n` has degree `2 ^ (n - 1)` in `powerComplex n`. -/
theorem degree_powerComplex {n x : ℕ} (hx : x < n) :
    (powerComplex n).degree x = 2 ^ (n - 1) := by
  rw [FinSimplicialComplex.degree_def, edges_powerComplex,
    card_powerset_filter_mem (Finset.mem_range.mpr hx), Finset.card_range]

/-- For `1 ≤ n`, `powerComplex n` has minimum degree `2 ^ (n - 1)`. -/
theorem minDegree_powerComplex {n : ℕ} (hn : 1 ≤ n) :
    (powerComplex n).minDegree = ((2 ^ (n - 1) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · have h0 : 0 ∈ (powerComplex n).vertices := by
      rw [vertices_powerComplex, Finset.mem_range]
      exact hn
    have hle := FinSimplicialComplex.minDegree_le_degree h0
    rwa [degree_powerComplex hn] at hle
  · rw [FinSimplicialComplex.le_minDegree_iff]
    intro x hx
    rw [vertices_powerComplex, Finset.mem_range] at hx
    rw [degree_powerComplex hx]

end PowerComplex

section ExistenceAndReduction

/-- For every `d : ℕ`, `alpha d` is the maximum element of `admissibleSet d`. -/
theorem alpha_isGreatest (d : ℕ) : IsGreatest (admissibleSet d) (alpha d) := by
  have hne : (admissibleSet d).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_admissibleSet_iff]
    intro 𝒮 hle
    have h1 : (1 : ℝ) ≤ (#𝒮.edges : ℝ) := by exact_mod_cast 𝒮.one_le_card_edges
    linarith
  have hbdd : BddAbove (admissibleSet d) := by
    refine ⟨((2 : ℝ) ^ (d + 1)) / ((d : ℝ) + 1), ?_⟩
    intro a ha
    by_contra hlt
    push Not at hlt
    let 𝒮 := powerComplex (d + 1)
    have hcard_e : (#𝒮.edges : ℝ) = (2 : ℝ) ^ (d + 1) := by
      rw [card_edges_powerComplex]
      push_cast
      rfl
    have hcard_v : (#𝒮.vertices : ℝ) = (d : ℝ) + 1 := by
      rw [card_vertices_powerComplex]
      push_cast
      rfl
    have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hmul : (#𝒮.edges : ℝ) ≤ a * (#𝒮.vertices : ℝ) := by
      rw [hcard_e, hcard_v]
      have h1 : ((2 : ℝ) ^ (d + 1)) / ((d : ℝ) + 1) * ((d : ℝ) + 1) ≤ a * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hlt.le hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at h1
    have hdeg := mem_admissibleSet_iff.mp ha 𝒮 hmul
    rw [minDegree_powerComplex (Nat.succ_pos d), Nat.succ_sub_one, Nat.cast_le] at hdeg
    exact absurd (Nat.lt_two_pow_self (n := d)) (not_lt.mpr hdeg)
  refine ⟨?_, fun a ha ↦ le_csSup hbdd ha⟩
  rw [mem_admissibleSet_iff]
  intro 𝒮 hle
  by_cases hv : #𝒮.vertices = 0
  · have h1 : (1 : ℝ) ≤ (#𝒮.edges : ℝ) := by exact_mod_cast 𝒮.one_le_card_edges
    rw [hv, Nat.cast_zero, mul_zero] at hle
    linarith
  · have hv_pos : (0 : ℝ) < (#𝒮.vertices : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
    let 𝒮' := 𝒮.disjointCopies 2
    have hcard_v : #𝒮'.vertices = 2 * #𝒮.vertices := 𝒮.card_vertices_disjointCopies 2
    have hcard_e : #𝒮'.edges = 2 * (#𝒮.edges - 1) + 1 := 𝒮.card_edges_disjointCopies 2
    have h1 : 1 ≤ #𝒮.edges := 𝒮.one_le_card_edges
    have hcard_eR : (#𝒮'.edges : ℝ) = 2 * (#𝒮.edges : ℝ) - 1 := by
      rw [hcard_e]
      push_cast [Nat.cast_sub h1]
      ring
    have hcard_vR : (#𝒮'.vertices : ℝ) = 2 * (#𝒮.vertices : ℝ) := by
      rw [hcard_v]
      push_cast
      rfl
    have hlt : (#𝒮'.edges : ℝ) < alpha d * (#𝒮'.vertices : ℝ) := by
      rw [hcard_eR, hcard_vR]
      linarith
    have hv'_pos : (0 : ℝ) < (#𝒮'.vertices : ℝ) := by
      rw [hcard_vR]
      linarith
    have hdiv : (#𝒮'.edges : ℝ) / (#𝒮'.vertices : ℝ) < alpha d :=
      (div_lt_iff₀ hv'_pos).mpr hlt
    rw [alpha_def] at hdiv
    obtain ⟨a', ha', ha'_lt⟩ := exists_lt_of_lt_csSup hne hdiv
    have hle' : (#𝒮'.edges : ℝ) ≤ a' * (#𝒮'.vertices : ℝ) :=
      ((div_lt_iff₀ hv'_pos).mp ha'_lt).le
    have hdeg := mem_admissibleSet_iff.mp ha' 𝒮' hle'
    rwa [𝒮.minDegree_disjointCopies (by norm_num)] at hdeg

/-- Lower-bound characterization of `alpha d`: `a ≤ alpha d` iff every simplicial complex with
`d < δ(𝒮)` satisfies `a * |V(𝒮)| < |𝒮|`. -/
theorem le_alpha_iff {d : ℕ} {a : ℝ} :
    a ≤ alpha d ↔
      ∀ 𝒮 : FinSimplicialComplex ℕ,
        (d : ℕ∞) < 𝒮.minDegree → a * (#𝒮.vertices : ℝ) < (#𝒮.edges : ℝ) := by
  constructor
  · intro ha 𝒮 hdeg
    have hα : alpha d ∈ admissibleSet d := (alpha_isGreatest d).1
    have hnot : ¬(#𝒮.edges : ℝ) ≤ alpha d * (#𝒮.vertices : ℝ) := by
      intro hle
      exact not_le.mpr hdeg (mem_admissibleSet_iff.mp hα 𝒮 hle)
    have hlt : alpha d * (#𝒮.vertices : ℝ) < (#𝒮.edges : ℝ) := not_le.mp hnot
    have hmul : a * (#𝒮.vertices : ℝ) ≤ alpha d * (#𝒮.vertices : ℝ) :=
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    exact hmul.trans_lt hlt
  · intro h
    refine (alpha_isGreatest d).2 ?_
    rw [mem_admissibleSet_iff]
    intro 𝒮 hle
    by_contra hlt
    exact not_lt.mpr hle (h 𝒮 (not_le.mp hlt))

/-- Type-polymorphic sufficient condition for `a ≤ alpha d`. -/
theorem le_alpha_of_forall_type {d : ℕ} {a : ℝ}
    (h : ∀ {α : Type u} [DecidableEq α] (𝒮 : FinSimplicialComplex α),
      (d : ℕ∞) < 𝒮.minDegree → a * (#𝒮.vertices : ℝ) < (#𝒮.edges : ℝ)) :
    a ≤ alpha d := by
  refine (alpha_isGreatest d).2 ?_
  rw [mem_admissibleSet_iff_forall_type.{u}]
  intro α _ 𝒮 hle
  by_contra hlt
  exact not_lt.mpr hle (h 𝒮 (not_le.mp hlt))

/-- Every non-trivial complex `𝒮` with `d < δ(𝒮)` gives the upper bound `α(d) ≤ |𝒮| / |V(𝒮)|`. -/
theorem alpha_le_of_lt_minDegree {α : Type*} [DecidableEq α] {d : ℕ}
    {𝒮 : FinSimplicialComplex α} (hne : 𝒮.vertices.Nonempty) (hdeg : (d : ℕ∞) < 𝒮.minDegree) :
    alpha d ≤ (#𝒮.edges : ℝ) / (#𝒮.vertices : ℝ) := by
  have hα : alpha d ∈ admissibleSet d := (alpha_isGreatest d).1
  have hnot : ¬(#𝒮.edges : ℝ) ≤ alpha d * (#𝒮.vertices : ℝ) := by
    intro hle
    have hle_deg := (mem_admissibleSet_iff_forall_type.mp hα) 𝒮 hle
    exact not_le.mpr hdeg hle_deg
  have hv_pos : (0 : ℝ) < (#𝒮.vertices : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact ((lt_div_iff₀ hv_pos).mpr (not_le.mp hnot)).le

/-- If `d < δ(𝒮)` and `𝒮` is non-trivial (`𝒮.vertices.Nonempty`), then
`α(d) ≤ (|𝒮| - 1) / |V(𝒮)|`. -/
theorem alpha_le_card_sub_one_div_card_vertices {α : Type*} [DecidableEq α] {d : ℕ}
    {𝒮 : FinSimplicialComplex α} (hne : 𝒮.vertices.Nonempty) (hdeg : (d : ℕ∞) < 𝒮.minDegree) :
    alpha d ≤ ((#𝒮.edges : ℝ) - 1) / (#𝒮.vertices : ℝ) := by
  obtain ⟨𝒮₀, he, hv, hmin⟩ := 𝒮.exists_nat_iso
  rw [← he, ← hv]
  have hv0 : 0 < #𝒮₀.vertices := by
    rw [hv]
    exact hne.card_pos
  have hvR : (0 : ℝ) < (#𝒮₀.vertices : ℝ) := Nat.cast_pos.mpr hv0
  have hdeg0 : (d : ℕ∞) < 𝒮₀.minDegree := hmin ▸ hdeg
  by_contra hlt
  push Not at hlt
  set ε : ℝ := alpha d - ((#𝒮₀.edges : ℝ) - 1) / (#𝒮₀.vertices : ℝ)
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε * (#𝒮₀.vertices : ℝ)))
  let n : ℕ := max m 1
  have hn1 : 1 ≤ n := le_max_right m 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm_lt : 1 / (ε * (#𝒮₀.vertices : ℝ)) < (n : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  have hinv_lt : 1 / ((n : ℝ) * (#𝒮₀.vertices : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hn_pos hvR), mul_left_comm]
    exact (div_lt_iff₀ (mul_pos hε hvR)).mp hm_lt
  let 𝒮ₙ := 𝒮₀.disjointCopies n
  have hne_n : 𝒮ₙ.vertices.Nonempty := by
    rw [← Finset.card_pos, 𝒮₀.card_vertices_disjointCopies n]
    exact Nat.mul_pos hn1 hv0
  have hdeg_n : (d : ℕ∞) < 𝒮ₙ.minDegree := by
    rwa [𝒮₀.minDegree_disjointCopies hn1]
  have hbound := alpha_le_of_lt_minDegree hne_n hdeg_n
  have h1 : 1 ≤ #𝒮₀.edges := 𝒮₀.one_le_card_edges
  have hcalc : (#𝒮ₙ.edges : ℝ) / (#𝒮ₙ.vertices : ℝ) =
      ((#𝒮₀.edges : ℝ) - 1) / (#𝒮₀.vertices : ℝ) + 1 / ((n : ℝ) * (#𝒮₀.vertices : ℝ)) := by
    rw [𝒮₀.card_edges_disjointCopies n, 𝒮₀.card_vertices_disjointCopies n]
    push_cast [Nat.cast_sub h1]
    field_simp
  rw [hcalc] at hbound
  linarith

end ExistenceAndReduction

section Constructions

/-- Construction 1: `α(2 ^ d - 1) ≤ (2 ^ (d + 1) - 1) / (d + 1)` for every `d : ℕ`. -/
theorem alpha_two_pow_sub_one_le (d : ℕ) :
    alpha (2 ^ d - 1) ≤ ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) := by
  let 𝒮 := powerComplex (d + 1)
  have hne : 𝒮.vertices.Nonempty := by
    rw [← Finset.card_pos, card_vertices_powerComplex]
    exact Nat.succ_pos d
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hdeg : ((2 ^ d - 1 : ℕ) : ℕ∞) < 𝒮.minDegree := by
    rw [minDegree_powerComplex (Nat.succ_pos d), Nat.succ_sub_one, Nat.cast_lt]
    omega
  have h := alpha_le_card_sub_one_div_card_vertices hne hdeg
  rw [card_edges_powerComplex, card_vertices_powerComplex] at h
  simpa using h

/-- Construction 2: for `2 ≤ m ≤ d`, the truncated powerset complex obtained from `𝒫([d + 1])` by
deleting `[d + 1]` and `[d + 1] \ {i}` for `i ∈ Finset.range (m - 2)`. -/
def truncatedPowerComplex (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) : FinSimplicialComplex ℕ where
  edges :=
    (Finset.range (d + 1)).powerset \
      insert (Finset.range (d + 1)) ((Finset.range (m - 2)).image ((Finset.range (d + 1)).erase ·))
  nonempty := by
    refine ⟨∅, Finset.mem_sdiff.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨(Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)).ne_empty.symm, fun i hi hEq ↦ ?_⟩
    have hid : i < d + 1 := by omega
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hid), Finset.card_range,
      Nat.add_sub_cancel, Finset.card_empty] at hcard
    omega
  down_closed S S' hS hsub := by
    rw [Finset.mem_sdiff] at hS ⊢
    refine ⟨Finset.mem_powerset.mpr (hsub.trans (Finset.mem_powerset.mp hS.1)), ?_⟩
    intro hS'
    apply hS.2
    rcases Finset.mem_insert.mp hS' with rfl | hImg
    · have hEq : S = Finset.range (d + 1) :=
        Finset.Subset.antisymm (Finset.mem_powerset.mp hS.1) hsub
      rw [hEq]
      exact Finset.mem_insert_self _ _
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hImg
      rw [Finset.mem_range] at hi
      have hid : i < d + 1 := by omega
      by_cases hiS : i ∈ S
      · have hV : Finset.range (d + 1) ⊆ S := by
          intro x hx
          by_cases hxi : x = i
          · exact hxi ▸ hiS
          · exact hsub (Finset.mem_erase.mpr ⟨hxi, hx⟩)
        have hEq : S = Finset.range (d + 1) :=
          Finset.Subset.antisymm (Finset.mem_powerset.mp hS.1) hV
        rw [hEq]
        exact Finset.mem_insert_self _ _
      · have hsub' : S ⊆ (Finset.range (d + 1)).erase i :=
          Finset.subset_erase.mpr ⟨Finset.mem_powerset.mp hS.1, hiS⟩
        have hEq : S = (Finset.range (d + 1)).erase i := Finset.Subset.antisymm hsub' hsub
        rw [hEq]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

/-- Explicit edge set of `truncatedPowerComplex d m hm hmd`. -/
theorem edges_truncatedPowerComplex (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    (truncatedPowerComplex d m hm hmd).edges =
      (Finset.range (d + 1)).powerset \
        insert (Finset.range (d + 1))
          ((Finset.range (m - 2)).image ((Finset.range (d + 1)).erase ·)) :=
  rfl

private lemma injOn_range_erase {n : ℕ} (V : Finset ℕ) (hsub : ∀ i ∈ Finset.range n, i ∈ V) :
    Set.InjOn (V.erase ·) ↑(Finset.range n) := by
  intro i hi j hj hEq
  rw [Finset.mem_coe] at hi hj
  dsimp only at hEq
  by_contra hij
  have hmem : j ∈ V.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hsub j hj⟩
  rw [hEq] at hmem
  exact Finset.notMem_erase j V hmem

private lemma range_notMem_image_erase (d m : ℕ) (hmd : m ≤ d) :
    Finset.range (d + 1) ∉ (Finset.range (m - 2)).image ((Finset.range (d + 1)).erase ·) := by
  intro hmem
  obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_range] at hi
  have hid : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hnot := Finset.notMem_erase i (Finset.range (d + 1))
  rw [hEq] at hnot
  exact hnot hid

/-- `truncatedPowerComplex d m hm hmd` has `2 ^ (d + 1) - m + 1` edges. -/
theorem card_edges_truncatedPowerComplex (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    #(truncatedPowerComplex d m hm hmd).edges = 2 ^ (d + 1) - m + 1 := by
  rw [edges_truncatedPowerComplex]
  set V := Finset.range (d + 1)
  set om := insert V ((Finset.range (m - 2)).image (V.erase ·))
  have hsub : om ⊆ V.powerset := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hImg
    · exact Finset.mem_powerset_self V
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hImg
      exact Finset.mem_powerset.mpr (Finset.erase_subset i V)
  have hcard_om : #om = m - 1 := by
    rw [Finset.card_insert_of_notMem (range_notMem_image_erase d m hmd),
      Finset.card_image_of_injOn (injOn_range_erase V fun i hi ↦
        Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)),
      Finset.card_range]
    omega
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_powerset, Finset.card_range, hcard_om]
  have h2d : m ≤ 2 ^ (d + 1) := by
    have := Nat.lt_two_pow_self (n := d + 1)
    omega
  omega

/-- The vertex set of `truncatedPowerComplex d m hm hmd` is `Finset.range (d + 1)`. -/
theorem vertices_truncatedPowerComplex (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    (truncatedPowerComplex d m hm hmd).vertices = Finset.range (d + 1) := by
  ext x
  rw [FinSimplicialComplex.mem_vertices_iff]
  constructor
  · rintro ⟨F, hF, hx⟩
    rw [← FinSimplicialComplex.mem_edges_iff, edges_truncatedPowerComplex, Finset.mem_sdiff,
      Finset.mem_powerset] at hF
    exact hF.1 hx
  · intro hx
    refine ⟨{x}, ?_, Finset.mem_singleton_self x⟩
    rw [← FinSimplicialComplex.mem_edges_iff, edges_truncatedPowerComplex, Finset.mem_sdiff,
      Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨fun hEq ↦ ?_, fun i hi hEq ↦ ?_⟩
    · have hcard := congrArg Finset.card hEq
      rw [Finset.card_singleton, Finset.card_range] at hcard
      omega
    · have hid : i < d + 1 := by omega
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_range.mpr hid),
        Finset.card_range, Nat.add_sub_cancel] at hcard
      omega

/-- `truncatedPowerComplex d m hm hmd` has `d + 1` vertices. -/
theorem card_vertices_truncatedPowerComplex (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    #(truncatedPowerComplex d m hm hmd).vertices = d + 1 := by
  rw [vertices_truncatedPowerComplex, Finset.card_range]

private theorem degree_truncatedPowerComplex_lt {d m x : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    (hx : x < m - 2) :
    (truncatedPowerComplex d m hm hmd).degree x = 2 ^ d - m + 2 := by
  have hxd : x < d + 1 := by omega
  set V := Finset.range (d + 1)
  set om := insert V ((Finset.range (m - 2)).image (V.erase ·))
  have hfilt : (truncatedPowerComplex d m hm hmd).edges.filter (x ∈ ·) =
      V.powerset.filter (x ∈ ·) \ om.filter (x ∈ ·) := by
    rw [edges_truncatedPowerComplex]
    ext F
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : om.filter (x ∈ ·) ⊆ V.powerset.filter (x ∈ ·) := by
    intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨?_, hF.2⟩
    rcases Finset.mem_insert.mp hF.1 with rfl | hImg
    · exact Finset.mem_powerset_self V
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hImg
      exact Finset.mem_powerset.mpr (Finset.erase_subset i V)
  have hom_filt : om.filter (x ∈ ·) =
      insert V (((Finset.range (m - 2)).erase x).image (V.erase ·)) := by
    ext F
    simp only [om, Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨i, hi, rfl⟩, hxF⟩
      · exact Or.inl rfl
      · right
        refine ⟨i, ⟨fun hxi ↦ ?_, hi⟩, rfl⟩
        rw [hxi] at hxF
        exact Finset.notMem_erase x V hxF
    · rintro (rfl | ⟨i, ⟨hix, hi⟩, rfl⟩)
      · exact ⟨Or.inl rfl, Finset.mem_range.mpr hxd⟩
      · exact ⟨Or.inr ⟨i, hi, rfl⟩, Finset.mem_erase.mpr ⟨Ne.symm hix, Finset.mem_range.mpr hxd⟩⟩
  have hnot_V : V ∉ ((Finset.range (m - 2)).erase x).image (V.erase ·) := by
    intro hmem
    apply range_notMem_image_erase d m hmd
    obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_image.mpr ⟨i, (Finset.mem_erase.mp hi).2, hEq⟩
  have hcard_om : #(om.filter (x ∈ ·)) = m - 2 := by
    rw [hom_filt, Finset.card_insert_of_notMem hnot_V,
      Finset.card_image_of_injOn ((injOn_range_erase V fun i hi ↦
        Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)).mono
        (Finset.erase_subset x (Finset.range (m - 2)))),
      Finset.card_erase_of_mem (Finset.mem_range.mpr hx), Finset.card_range]
    omega
  rw [FinSimplicialComplex.degree_def, hfilt, Finset.card_sdiff_of_subset hsub,
    card_powerset_filter_mem (Finset.mem_range.mpr hxd), Finset.card_range, Nat.add_sub_cancel,
    hcard_om]
  have h2d : m ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le.trans' hmd
  omega

private theorem degree_truncatedPowerComplex_ge {d m x : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    (hx : m - 2 ≤ x) (hxd : x < d + 1) :
    (truncatedPowerComplex d m hm hmd).degree x = 2 ^ d - m + 1 := by
  set V := Finset.range (d + 1)
  set om := insert V ((Finset.range (m - 2)).image (V.erase ·))
  have hfilt : (truncatedPowerComplex d m hm hmd).edges.filter (x ∈ ·) =
      V.powerset.filter (x ∈ ·) \ om.filter (x ∈ ·) := by
    rw [edges_truncatedPowerComplex]
    ext F
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : om.filter (x ∈ ·) ⊆ V.powerset.filter (x ∈ ·) := by
    intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨?_, hF.2⟩
    rcases Finset.mem_insert.mp hF.1 with rfl | hImg
    · exact Finset.mem_powerset_self V
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hImg
      exact Finset.mem_powerset.mpr (Finset.erase_subset i V)
  have hom_filt : om.filter (x ∈ ·) = om := by
    apply Finset.filter_eq_self.mpr
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hImg
    · exact Finset.mem_range.mpr hxd
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hImg
      rw [Finset.mem_range] at hi
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hxd⟩
  have hcard_om : #om = m - 1 := by
    rw [Finset.card_insert_of_notMem (range_notMem_image_erase d m hmd),
      Finset.card_image_of_injOn (injOn_range_erase V fun i hi ↦
        Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)),
      Finset.card_range]
    omega
  rw [FinSimplicialComplex.degree_def, hfilt, Finset.card_sdiff_of_subset hsub,
    card_powerset_filter_mem (Finset.mem_range.mpr hxd), Finset.card_range, Nat.add_sub_cancel,
    hom_filt, hcard_om]
  have h2d : m ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le.trans' hmd
  omega

/-- For `2 ≤ m ≤ d`, `truncatedPowerComplex d m hm hmd` has minimum degree `2 ^ d - m + 1`. -/
theorem minDegree_truncatedPowerComplex (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    (truncatedPowerComplex d m hm hmd).minDegree = ((2 ^ d - m + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · have hd_mem : d ∈ (truncatedPowerComplex d m hm hmd).vertices := by
      rw [vertices_truncatedPowerComplex, Finset.mem_range]
      exact Nat.lt_succ_self d
    have hle := FinSimplicialComplex.minDegree_le_degree hd_mem
    rwa [degree_truncatedPowerComplex_ge hm hmd (by omega) (Nat.lt_succ_self d)] at hle
  · rw [FinSimplicialComplex.le_minDegree_iff]
    intro x hx
    rw [vertices_truncatedPowerComplex, Finset.mem_range] at hx
    by_cases hxm : x < m - 2
    · rw [degree_truncatedPowerComplex_lt hm hmd hxm]
      omega
    · rw [degree_truncatedPowerComplex_ge hm hmd (not_lt.mp hxm) hx]

/-- Construction 2: `α(2 ^ d - m) ≤ (2 ^ (d + 1) - m) / (d + 1)` for `1 ≤ m ≤ d`. -/
theorem alpha_two_pow_sub_le (d m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    alpha (2 ^ d - m) ≤ ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simpa using alpha_two_pow_sub_one_le d
  · have hm' : 2 ≤ m := hm2
    let 𝒮 := truncatedPowerComplex d m hm' hmd
    have hne : 𝒮.vertices.Nonempty := by
      rw [← Finset.card_pos, card_vertices_truncatedPowerComplex]
      exact Nat.succ_pos d
    have h2d : m ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le.trans' hmd
    have hdeg : ((2 ^ d - m : ℕ) : ℕ∞) < 𝒮.minDegree := by
      rw [minDegree_truncatedPowerComplex, Nat.cast_lt]
      omega
    have h := alpha_le_card_sub_one_div_card_vertices hne hdeg
    rw [card_edges_truncatedPowerComplex, card_vertices_truncatedPowerComplex] at h
    have hm_le : m ≤ 2 ^ (d + 1) := by
      have := Nat.lt_two_pow_self (n := d + 1)
      omega
    have he_eq : ((2 ^ (d + 1) - m + 1 : ℕ) : ℝ) - 1 = (2 : ℝ) ^ (d + 1) - (m : ℝ) := by
      push_cast [Nat.cast_sub hm_le]
      ring
    rw [he_eq] at h
    simpa using h

private lemma card_powerset_filter_le_sub_one {V : Finset ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hcard : #V = d + 1) :
    #(V.powerset.filter (#· ≤ d - 1)) = 2 ^ (d + 1) - (d + 2) := by
  have hsplit : V.powerset.filter (#· ≤ d - 1) = V.powerset \ insert V (V.powersetCard d) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_insert,
      Finset.mem_powersetCard, not_or]
    constructor
    · rintro ⟨hSV, hle⟩
      refine ⟨hSV, fun hEq ↦ ?_, fun ⟨_, hcd⟩ ↦ ?_⟩
      · rw [hEq, hcard] at hle
        omega
      · omega
    · rintro ⟨hSV, hneV, hncd⟩
      refine ⟨hSV, ?_⟩
      have hle : #S ≤ d + 1 := (Finset.card_le_card hSV).trans_eq hcard
      by_contra hgt
      have hcases : #S = d ∨ #S = d + 1 := by omega
      rcases hcases with hd_eq | hd1
      · exact hncd ⟨hSV, hd_eq⟩
      · exact hneV (Finset.eq_of_subset_of_card_le hSV (by omega))
  have hsub : insert V (V.powersetCard d) ⊆ V.powerset := by
    intro S hS
    rcases Finset.mem_insert.mp hS with hEq | hcd
    · rw [hEq]
      exact Finset.mem_powerset_self V
    · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hcd).1
  have hnotV : V ∉ V.powersetCard d := by
    rw [Finset.mem_powersetCard]
    intro ⟨_, hc⟩
    omega
  rw [hsplit, Finset.card_sdiff_of_subset hsub, Finset.card_powerset, hcard,
    Finset.card_insert_of_notMem hnotV, Finset.card_powersetCard, hcard, Nat.choose_succ_self_right]

private lemma card_powerset_filter_le_mem {V : Finset ℕ} {d x : ℕ} (hd : 1 ≤ d)
    (hcard : #V = d + 1) (hx : x ∈ V) :
    #((V.powerset.filter (#· ≤ d - 1)).filter (x ∈ ·)) = 2 ^ d - (d + 1) := by
  have hsplit : (V.powerset.filter (#· ≤ d - 1)).filter (x ∈ ·) =
      V.powerset.filter (x ∈ ·) \ insert V ((V.powersetCard d).filter (x ∈ ·)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_insert,
      Finset.mem_powersetCard, not_or]
    constructor
    · rintro ⟨⟨hSV, hle⟩, hxS⟩
      refine ⟨⟨hSV, hxS⟩, fun hEq ↦ ?_, fun ⟨⟨_, hcd⟩, _⟩ ↦ ?_⟩
      · rw [hEq, hcard] at hle
        omega
      · omega
    · rintro ⟨⟨hSV, hxS⟩, hneV, hncd⟩
      refine ⟨⟨hSV, ?_⟩, hxS⟩
      have hle : #S ≤ d + 1 := (Finset.card_le_card hSV).trans_eq hcard
      by_contra hgt
      have hcases : #S = d ∨ #S = d + 1 := by omega
      rcases hcases with hd_eq | hd1
      · exact hncd ⟨⟨hSV, hd_eq⟩, hxS⟩
      · exact hneV (Finset.eq_of_subset_of_card_le hSV (by omega))
  have hsub : insert V ((V.powersetCard d).filter (x ∈ ·)) ⊆ V.powerset.filter (x ∈ ·) := by
    intro S hS
    rcases Finset.mem_insert.mp hS with hEq | hcd
    · rw [hEq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset_self V, hx⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hcd
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcd.1.1, hcd.2⟩
  have hnotV : V ∉ (V.powersetCard d).filter (x ∈ ·) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    intro ⟨⟨_, hc⟩, _⟩
    omega
  have himg : (V.powersetCard d).filter (x ∈ ·) = (V.erase x).image (V.erase ·) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hSV, hcS⟩, hxS⟩
      have hne : (V \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSV, hcard, hcS]
        omega
      obtain ⟨y, hy⟩ := hne
      rw [Finset.mem_sdiff] at hy
      have hyx : y ≠ x := fun hEq ↦ hy.2 (hEq ▸ hxS)
      refine ⟨y, ⟨hyx, hy.1⟩, ?_⟩
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.subset_erase.mpr ⟨hSV, hy.2⟩
      · rw [Finset.card_erase_of_mem hy.1, hcard, Nat.add_sub_cancel, hcS]
    · rintro ⟨y, ⟨hyx, hyV⟩, rfl⟩
      refine ⟨⟨Finset.erase_subset y V, ?_⟩, Finset.mem_erase.mpr ⟨hyx.symm, hx⟩⟩
      rw [Finset.card_erase_of_mem hyV, hcard, Nat.add_sub_cancel]
  have hinj : Set.InjOn (V.erase ·) ↑(V.erase x) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [Finset.mem_coe, Finset.mem_erase] at hy₁ hy₂
    dsimp only at hEq
    by_contra hne
    have hmem : y₂ ∈ V.erase y₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hy₂.2⟩
    rw [hEq] at hmem
    exact Finset.notMem_erase y₂ V hmem
  rw [hsplit, Finset.card_sdiff_of_subset hsub, card_powerset_filter_mem hx, hcard,
    Nat.add_sub_cancel, Finset.card_insert_of_notMem hnotV, himg,
    Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hx, hcard, Nat.add_sub_cancel]

/-- Construction 3: for `d ≥ 2`, the simplicial complex on `2(d + 1)` vertices attaining
`α(2 ^ d - d - 1) ≤ (2 ^ (d + 1) - d - 3 / 2) / (d + 1)`. -/
def beyondComplex (d : ℕ) (hd : 2 ≤ d) : FinSimplicialComplex ℕ where
  edges :=
    (Finset.range (d + 1)).powerset.filter (#· ≤ d - 1) ∪
      (Finset.Ico (d + 1) (2 * (d + 1))).powerset.filter (#· ≤ d - 1) ∪
      {{0, d + 1}, (Finset.range (d + 1)).erase 0, (Finset.Ico (d + 1) (2 * (d + 1))).erase (d + 1)}
  nonempty := by
    refine ⟨∅, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
    exact Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩
  down_closed S S' hS hsub := by
    rcases Finset.mem_union.mp hS with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rw [Finset.mem_filter, Finset.mem_powerset] at h1
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ?_))
        exact ⟨Finset.mem_powerset.mpr (hsub.trans h1.1), (Finset.card_le_card hsub).trans h1.2⟩
      · rw [Finset.mem_filter, Finset.mem_powerset] at h2
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ?_))
        exact ⟨Finset.mem_powerset.mpr (hsub.trans h2.1), (Finset.card_le_card hsub).trans h2.2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl
      · by_cases h0 : 0 ∈ S'
        · by_cases h1 : d + 1 ∈ S'
          · refine Finset.mem_union_right _ ?_
            have hEq : S' = {0, d + 1} := by
              apply Finset.Subset.antisymm hsub
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact h0
              · rw [Finset.mem_singleton.mp hx]
                exact h1
            rw [hEq]
            exact Finset.mem_insert_self _ _
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ?_))
            have hS'0 : S' ⊆ {0} := by
              intro x hx
              have hx' := hsub hx
              rcases Finset.mem_insert.mp hx' with rfl | hx''
              · exact Finset.mem_singleton_self 0
              · exact absurd (Finset.mem_singleton.mp hx'' ▸ hx) h1
            refine ⟨Finset.mem_powerset.mpr (hS'0.trans (Finset.singleton_subset_iff.mpr
              (Finset.mem_range.mpr (Nat.succ_pos d)))), ?_⟩
            have hle := Finset.card_le_card hS'0
            rw [Finset.card_singleton] at hle
            omega
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ?_))
          have hS'1 : S' ⊆ {d + 1} := by
            intro x hx
            have hx' := hsub hx
            rcases Finset.mem_insert.mp hx' with rfl | hx''
            · exact absurd hx h0
            · exact hx''
          refine ⟨Finset.mem_powerset.mpr (hS'1.trans (Finset.singleton_subset_iff.mpr
            (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))), ?_⟩
          have hle := Finset.card_le_card hS'1
          rw [Finset.card_singleton] at hle
          omega
      · by_cases hEq : S' = (Finset.range (d + 1)).erase 0
        · rw [hEq]
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have hssub : S' ⊂ (Finset.range (d + 1)).erase 0 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩
          have hlt := Finset.card_lt_card hssub
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos d)),
            Finset.card_range, Nat.succ_sub_one] at hlt
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ?_))
          exact ⟨Finset.mem_powerset.mpr (hsub.trans (Finset.erase_subset _ _)), by omega⟩
      · by_cases hEq : S' = (Finset.Ico (d + 1) (2 * (d + 1))).erase (d + 1)
        · rw [hEq]
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · have hssub : S' ⊂ (Finset.Ico (d + 1) (2 * (d + 1))).erase (d + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩
          have hlt := Finset.card_lt_card hssub
          rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩),
            Nat.card_Ico] at hlt
          have hle : #S' ≤ d - 1 := by omega
          refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ?_))
          exact ⟨Finset.mem_powerset.mpr (hsub.trans (Finset.erase_subset _ _)), hle⟩

/-- Explicit edge set of `beyondComplex d hd`. -/
theorem edges_beyondComplex (d : ℕ) (hd : 2 ≤ d) :
    (beyondComplex d hd).edges =
      (Finset.range (d + 1)).powerset.filter (#· ≤ d - 1) ∪
        (Finset.Ico (d + 1) (2 * (d + 1))).powerset.filter (#· ≤ d - 1) ∪
        {{0, d + 1}, (Finset.range (d + 1)).erase 0,
          (Finset.Ico (d + 1) (2 * (d + 1))).erase (d + 1)} :=
  rfl

private lemma disjoint_range_ico (d : ℕ) :
    Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) (2 * (d + 1))) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_range] at hx₁
  rw [Finset.mem_Ico] at hx₂
  omega

private lemma disjoint_beyond_left_right (d : ℕ) (hd : 2 ≤ d) :
    Disjoint
      ((Finset.range (d + 1)).powerset.filter (#· ≤ d - 1) ∪
        (Finset.Ico (d + 1) (2 * (d + 1))).powerset.filter (#· ≤ d - 1))
      {{0, d + 1}, (Finset.range (d + 1)).erase 0,
        (Finset.Ico (d + 1) (2 * (d + 1))).erase (d + 1)} := by
  rw [Finset.disjoint_right]
  intro S hS hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl
  · rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [Finset.mem_filter, Finset.mem_powerset] at h1
      have hd1 := h1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self (d + 1)))
      rw [Finset.mem_range] at hd1
      omega
    · rw [Finset.mem_filter, Finset.mem_powerset] at h2
      have h0 := h2.1 (Finset.mem_insert_self 0 {d + 1})
      rw [Finset.mem_Ico] at h0
      omega
  · rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [Finset.mem_filter] at h1
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos d)), Finset.card_range]
        at h1
      omega
    · rw [Finset.mem_filter, Finset.mem_powerset] at h2
      have h1 : 1 ∈ (Finset.range (d + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have h1' := h2.1 h1
      rw [Finset.mem_Ico] at h1'
      omega
  · rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [Finset.mem_filter, Finset.mem_powerset] at h1
      have h1' : d + 2 ∈ (Finset.Ico (d + 1) (2 * (d + 1))).erase (d + 1) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      have h1'' := h1.1 h1'
      rw [Finset.mem_range] at h1''
      omega
    · rw [Finset.mem_filter] at h2
      rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩), Nat.card_Ico] at h2
      omega

/-- `beyondComplex d hd` has `2 * (2 ^ (d + 1) - d - 1)` edges. -/
theorem card_edges_beyondComplex (d : ℕ) (hd : 2 ≤ d) :
    #(beyondComplex d hd).edges = 2 * (2 ^ (d + 1) - d - 1) := by
  rw [edges_beyondComplex]
  set V₁ := Finset.range (d + 1)
  set V₂ := Finset.Ico (d + 1) (2 * (d + 1))
  set B₁ := V₁.powerset.filter (#· ≤ d - 1)
  set B₂ := V₂.powerset.filter (#· ≤ d - 1)
  set T : Finset (Finset ℕ) := {{0, d + 1}, V₁.erase 0, V₂.erase (d + 1)}
  have hB1 : #B₁ = 2 ^ (d + 1) - (d + 2) :=
    card_powerset_filter_le_sub_one (by omega) (Finset.card_range (d + 1))
  have hB2 : #B₂ = 2 ^ (d + 1) - (d + 2) := by
    refine card_powerset_filter_le_sub_one (by omega) ?_
    rw [Nat.card_Ico]
    omega
  have hinter : B₁ ∩ B₂ = {∅} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩,
      Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩, fun S hS ↦ ?_⟩
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_filter,
      Finset.mem_powerset] at hS
    have hdisj := disjoint_range_ico d
    exact Finset.subset_empty.mp
      (Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸ Finset.subset_inter hS.1.1 hS.2.1)
  have hB12 : #(B₁ ∪ B₂) = #B₁ + #B₂ - 1 := by
    have h := Finset.card_union_add_card_inter B₁ B₂
    rw [hinter, Finset.card_singleton] at h
    omega
  have hne1 : ({0, d + 1} : Finset ℕ) ∉ ({V₁.erase 0, V₂.erase (d + 1)} : Finset (Finset ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hEq | hEq)
    · have : 0 ∈ ({0, d + 1} : Finset ℕ) := Finset.mem_insert_self _ _
      rw [hEq] at this
      exact Finset.notMem_erase 0 V₁ this
    · have : 0 ∈ ({0, d + 1} : Finset ℕ) := Finset.mem_insert_self _ _
      rw [hEq] at this
      have h0 := (Finset.mem_erase.mp this).2
      rw [Finset.mem_Ico] at h0
      omega
  have hne2 : V₁.erase 0 ≠ V₂.erase (d + 1) := by
    intro hEq
    have h1 : 1 ∈ V₁.erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [hEq] at h1
    have h1' := (Finset.mem_erase.mp h1).2
    rw [Finset.mem_Ico] at h1'
    omega
  have hT : #T = 3 := by
    rw [Finset.card_insert_of_notMem hne1, Finset.card_pair hne2]
  rw [Finset.card_union_of_disjoint (disjoint_beyond_left_right d hd), hB12, hB1, hB2, hT]
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  omega

/-- The vertex set of `beyondComplex d hd` is `Finset.range (2 * (d + 1))`. -/
theorem vertices_beyondComplex (d : ℕ) (hd : 2 ≤ d) :
    (beyondComplex d hd).vertices = Finset.range (2 * (d + 1)) := by
  ext x
  rw [FinSimplicialComplex.mem_vertices_iff]
  constructor
  · rintro ⟨F, hF, hx⟩
    rw [← FinSimplicialComplex.mem_edges_iff, edges_beyondComplex] at hF
    rcases Finset.mem_union.mp hF with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rw [Finset.mem_filter, Finset.mem_powerset] at h1
        have := h1.1 hx
        rw [Finset.mem_range] at this ⊢
        omega
      · rw [Finset.mem_filter, Finset.mem_powerset] at h2
        have := h2.1 hx
        rw [Finset.mem_Ico] at this
        rw [Finset.mem_range]
        omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        rcases hx with rfl | rfl <;> omega
      · have := Finset.erase_subset _ _ hx
        rw [Finset.mem_range] at this ⊢
        omega
      · have := Finset.erase_subset _ _ hx
        rw [Finset.mem_Ico] at this
        rw [Finset.mem_range]
        omega
  · intro hx
    rw [Finset.mem_range] at hx
    refine ⟨{x}, ?_, Finset.mem_singleton_self x⟩
    rw [← FinSimplicialComplex.mem_edges_iff, edges_beyondComplex]
    by_cases hxd : x < d + 1
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ?_))
      exact ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hxd)),
        by simp; omega⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ?_))
      exact ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
        (Finset.mem_Ico.mpr ⟨not_lt.mp hxd, hx⟩)), by simp; omega⟩

/-- `beyondComplex d hd` has `2 * (d + 1)` vertices. -/
theorem card_vertices_beyondComplex (d : ℕ) (hd : 2 ≤ d) :
    #(beyondComplex d hd).vertices = 2 * (d + 1) := by
  rw [vertices_beyondComplex, Finset.card_range]

private lemma degree_beyondComplex_eq {d x : ℕ} (hd : 2 ≤ d) (hx : x < 2 * (d + 1)) :
    (beyondComplex d hd).degree x = 2 ^ d - d := by
  set V₁ := Finset.range (d + 1)
  set V₂ := Finset.Ico (d + 1) (2 * (d + 1))
  set B₁ := V₁.powerset.filter (#· ≤ d - 1)
  set B₂ := V₂.powerset.filter (#· ≤ d - 1)
  set T : Finset (Finset ℕ) := {{0, d + 1}, V₁.erase 0, V₂.erase (d + 1)}
  have hsplit : (beyondComplex d hd).edges.filter (x ∈ ·) =
      (B₁ ∪ B₂).filter (x ∈ ·) ∪ T.filter (x ∈ ·) := by
    rw [edges_beyondComplex, Finset.filter_union]
  have hdisj : Disjoint ((B₁ ∪ B₂).filter (x ∈ ·)) (T.filter (x ∈ ·)) :=
    (disjoint_beyond_left_right d hd).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2d : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  rw [FinSimplicialComplex.degree_def, hsplit, Finset.card_union_of_disjoint hdisj]
  by_cases hx1 : x ∈ V₁
  · have hB_filt : (B₁ ∪ B₂).filter (x ∈ ·) = B₁.filter (x ∈ ·) := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hxF⟩
        · exact ⟨h1, hxF⟩
        · exfalso
          rw [Finset.mem_filter, Finset.mem_powerset] at h2
          exact Finset.disjoint_left.mp (disjoint_range_ico d) hx1 (h2.1 hxF)
      · rintro ⟨h1, hxF⟩
        exact ⟨Or.inl h1, hxF⟩
    have hT_card : #(T.filter (x ∈ ·)) = 1 := by
      have hxV1 : x < d + 1 := Finset.mem_range.mp hx1
      by_cases hx0 : x = 0
      · subst hx0
        have hTf : T.filter (0 ∈ ·) = {{0, d + 1}} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
            Finset.mem_insert_self _ _⟩, fun F hF ↦ ?_⟩
          rw [Finset.mem_filter] at hF
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF.1 with rfl | rfl | rfl
          · rfl
          · exact absurd hF.2 (Finset.notMem_erase 0 V₁)
          · have h0 := (Finset.mem_erase.mp hF.2).2
            rw [Finset.mem_Ico] at h0
            omega
        rw [hTf, Finset.card_singleton]
      · have hTf : T.filter (x ∈ ·) = {V₁.erase 0} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_erase.mpr ⟨hx0, hx1⟩⟩, fun F hF ↦ ?_⟩
          rw [Finset.mem_filter] at hF
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF.1 with rfl | rfl | rfl
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF.2 with h0 | hd1
            · exact hx0 h0
            · omega
          · rfl
          · exfalso
            have hxV2 := (Finset.mem_erase.mp hF.2).2
            rw [Finset.mem_Ico] at hxV2
            omega
        rw [hTf, Finset.card_singleton]
    rw [hB_filt, card_powerset_filter_le_mem (by omega) (Finset.card_range (d + 1)) hx1, hT_card]
    omega
  · have hx2 : x ∈ V₂ := Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hx1; omega, hx⟩
    have hB_filt : (B₁ ∪ B₂).filter (x ∈ ·) = B₂.filter (x ∈ ·) := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hxF⟩
        · exfalso
          rw [Finset.mem_filter, Finset.mem_powerset] at h1
          exact Finset.disjoint_right.mp (disjoint_range_ico d) hx2 (h1.1 hxF)
        · exact ⟨h2, hxF⟩
      · rintro ⟨h2, hxF⟩
        exact ⟨Or.inr h2, hxF⟩
    have hT_card : #(T.filter (x ∈ ·)) = 1 := by
      have hxV2 := Finset.mem_Ico.mp hx2
      by_cases hxd1 : x = d + 1
      · subst hxd1
        have hTf : T.filter (d + 1 ∈ ·) = {{0, d + 1}} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun F hF ↦ ?_⟩
          rw [Finset.mem_filter] at hF
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF.1 with rfl | rfl | rfl
          · rfl
          · have h1 := (Finset.mem_erase.mp hF.2).2
            rw [Finset.mem_range] at h1
            omega
          · exact absurd hF.2 (Finset.notMem_erase (d + 1) V₂)
        rw [hTf, Finset.card_singleton]
      · have hTf : T.filter (x ∈ ·) = {V₂.erase (d + 1)} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            Finset.mem_erase.mpr ⟨hxd1, hx2⟩⟩, fun F hF ↦ ?_⟩
          rw [Finset.mem_filter] at hF
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF.1 with rfl | rfl | rfl
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF.2 with rfl | hd1
            · omega
            · exact hxd1 hd1
          · exfalso
            have h1 := (Finset.mem_erase.mp hF.2).2
            rw [Finset.mem_range] at h1
            omega
          · rfl
        rw [hTf, Finset.card_singleton]
    have hcardV2 : #V₂ = d + 1 := by
      rw [Nat.card_Ico]
      omega
    rw [hB_filt, card_powerset_filter_le_mem (by omega) hcardV2 hx2, hT_card]
    omega

/-- For `d ≥ 2`, `beyondComplex d hd` has minimum degree `2 ^ d - d`. -/
theorem minDegree_beyondComplex (d : ℕ) (hd : 2 ≤ d) :
    (beyondComplex d hd).minDegree = ((2 ^ d - d : ℕ) : ℕ∞) := by
  apply le_antisymm
  · have h0 : 0 ∈ (beyondComplex d hd).vertices := by
      rw [vertices_beyondComplex, Finset.mem_range]
      omega
    have hle := FinSimplicialComplex.minDegree_le_degree h0
    rwa [degree_beyondComplex_eq hd (by omega)] at hle
  · rw [FinSimplicialComplex.le_minDegree_iff]
    intro x hx
    rw [vertices_beyondComplex, Finset.mem_range] at hx
    rw [degree_beyondComplex_eq hd hx]

/-- Construction 3: `α(2 ^ d - d - 1) ≤ (2 ^ (d + 1) - d - 3 / 2) / (d + 1)` for `d ≥ 2`. -/
theorem alpha_two_pow_sub_sub_one_le (d : ℕ) (hd : 2 ≤ d) :
    alpha (2 ^ d - d - 1) ≤ ((2 : ℝ) ^ (d + 1) - (d : ℝ) - 3 / 2) / ((d : ℝ) + 1) := by
  let 𝒮 := beyondComplex d hd
  have hne : 𝒮.vertices.Nonempty := by
    rw [← Finset.card_pos, card_vertices_beyondComplex]
    omega
  have h2d : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have hdeg : ((2 ^ d - d - 1 : ℕ) : ℕ∞) < 𝒮.minDegree := by
    rw [minDegree_beyondComplex, Nat.cast_lt]
    omega
  have h := alpha_le_card_sub_one_div_card_vertices hne hdeg
  rw [card_edges_beyondComplex, card_vertices_beyondComplex] at h
  have hd1 : d + 1 ≤ 2 ^ (d + 1) := by
    have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    omega
  have he_eq : ((2 * (2 ^ (d + 1) - d - 1) : ℕ) : ℝ) - 1 =
      2 * ((2 : ℝ) ^ (d + 1) - (d : ℝ)) - 3 := by
    have hsub : 2 ^ (d + 1) - d - 1 = 2 ^ (d + 1) - (d + 1) := by omega
    rw [hsub]
    push_cast [Nat.cast_sub hd1]
    ring
  have hv_eq : ((2 * (d + 1) : ℕ) : ℝ) = 2 * ((d : ℝ) + 1) := by
    push_cast
    ring
  rw [he_eq, hv_eq] at h
  refine h.trans_eq ?_
  field_simp

/-- Upper bound `α(11) ≤ 53 / 10` (the `d = 4` case of Construction 3). -/
theorem alpha_eleven_le : alpha 11 ≤ 53 / 10 := by
  have h := alpha_two_pow_sub_sub_one_le 4 (by norm_num)
  norm_num at h
  exact h

end Constructions

end Papers.arxiv_2501_01294
