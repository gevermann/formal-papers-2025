module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital H. Joshi and Ekta Shah,
"Topological (F,G)-shadowing property", arXiv:2507.03982 (v1),
https://arxiv.org/abs/2507.03982. Original paper copyright (c) 2025 Shital H. Joshi and
Ekta Shah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and
Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2507_03982/README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Combinatorics.Ramsey.Syndetic

import TauCeti.NumberTheory.FrobeniusNumber

/-!
# Furstenberg Families of Subsets of Natural Numbers and Additive Subsemigroup Thresholds

This module formalizes the upward-hereditary families of subsets of `ℕ`, Furstenberg dual
families, inclusion and duality relations among canonical families, and the gcd threshold property
for additively closed subsets of positive integers used in the study of topological
`(ℱ, 𝒢)`-shadowing on uniform spaces (`arXiv:2507.03982v1`).

## Main declarations

- **Semigroup bridges on `Set ℕ`**:
  `isSyndetic_iff_isAddSyndeticSet`, `isThick_iff_isAddThickSet`,
  `isThick_iff_not_isSyndetic_compl`.
- **Thickly syndetic sets**:
  `IsThicklySyndetic`, `isThicklySyndetic_def`, `isThicklySyndetic_iff`,
  `IsThicklySyndetic.mono`, `IsThicklySyndetic.isSyndetic`,
  `IsThicklySyndetic.isThick`, `isThicklySyndetic_univ`,
  `not_isThicklySyndetic_empty`, `isThicklySyndetic_of_cofinite`,
  `IsThicklySyndetic.inter_nonempty_of_isPiecewiseSyndetic`,
  `IsThicklySyndetic.not_isPiecewiseSyndetic_of_disjoint`,
  `IsThicklySyndetic.not_isPiecewiseSyndetic_compl`,
  `isThicklySyndetic_iff_not_isPiecewiseSyndetic_compl`,
  `isPiecewiseSyndetic_iff_not_isThicklySyndetic_compl`,
  `isThicklySyndetic_iff_forall_isPiecewiseSyndetic_inter_nonempty`,
  `IsThicklySyndetic.inter`.
- **Furstenberg dual family and canonical families on `Set (Set ℕ)`**:
  `dualFamily`, `cofiniteFamily`, `thickFamily`, `syndeticFamily`,
  `piecewiseSyndeticFamily`, `thicklySyndeticFamily`, `densityOneFamily`,
  `singletonUnivFamily` (each with `_def`, `mem_*_iff`, and `isUpperSet_*`),
  `dualFamily_anti`, `mem_densityOneFamily_iff_lower_eq_upper`,
  `mem_densityOneFamily_iff_lowerAsymptoticDensity_eq_one`,
  `singletonUnivFamily_subset_cofiniteFamily`,
  `cofiniteFamily_subset_densityOneFamily`,
  `singletonUnivFamily_subset_densityOneFamily`,
  `densityOneFamily_subset_thickFamily`,
  `cofiniteFamily_subset_thicklySyndeticFamily`,
  `thicklySyndeticFamily_subset_syndeticFamily`,
  `thicklySyndeticFamily_subset_thickFamily`,
  `syndeticFamily_subset_piecewiseSyndeticFamily`,
  `thickFamily_subset_piecewiseSyndeticFamily`,
  `dualFamily_syndeticFamily_eq_thickFamily`,
  `dualFamily_thickFamily_eq_syndeticFamily`,
  `dualFamily_piecewiseSyndeticFamily_eq_thicklySyndeticFamily`,
  `dualFamily_thicklySyndeticFamily_eq_piecewiseSyndeticFamily`.
- **Additive subsemigroup gcd threshold**:
  `existsUnique_pos_gcd_of_subset`, `exists_forall_mul_mem_of_addClosed`.

## Source correspondence

- `Draft_7.tex` (`arXiv:2507.03982v1`), Section 2.1 ("Subsets of `ℕ`", L119–124): definitions,
  upward-hereditary property, inclusions (`{ℕ} ⊆ ℱ_cf ⊆ 𝒟 ⊆ ℱ_t`, `ℱ_cf ⊆ ℱ_ts ⊆ ℱ_s ⊆ ℱ_ps`,
  `ℱ_t ⊆ ℱ_ps`), and Furstenberg duals (`ℱ_s^* = ℱ_t`, `ℱ_t^* = ℱ_s`, `ℱ_ps^* = ℱ_ts`).
- `Draft_7.tex` (`arXiv:2507.03982v1`), Section 3: unique positive
  greatest common divisor and Schur threshold for additively closed subsets of `ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2507_03982

open Set

/-! ### 1. Semigroup bridges for syndetic and thick subsets of `ℕ` -/

/-- On `ℕ`, bounded-gap syndeticity `Set.IsSyndetic` coincides with additive semigroup syndeticity
`Set.IsAddSyndeticSet`. -/
theorem isSyndetic_iff_isAddSyndeticSet (A : Set ℕ) :
    A.IsSyndetic ↔ Set.IsAddSyndeticSet A := by
  rw [isSyndetic_iff_exists_forall_mem_Ico, isAddSyndeticSet_iff]
  constructor
  · rintro ⟨d, _, hwin⟩
    refine ⟨Finset.range d, fun s ↦ ?_⟩
    obtain ⟨y, hyA, hsy, hlt⟩ := hwin s
    exact ⟨y - s, Finset.mem_range.mpr (by omega),
      by simpa [show y - s + s = y by omega] using hyA⟩
  · rintro ⟨F, hF⟩
    refine ⟨F.sup id + 1, by omega, fun a ↦ ?_⟩
    obtain ⟨t, htF, hmem⟩ := hF a
    have htle : t ≤ F.sup id := Finset.le_sup (f := id) htF
    exact ⟨t + a, hmem, by omega, by omega⟩

/-- On `ℕ`, contiguous-block thickness `Set.IsThick` coincides with additive semigroup thickness
`Set.IsAddThickSet`. -/
theorem isThick_iff_isAddThickSet (A : Set ℕ) :
    A.IsThick ↔ Set.IsAddThickSet A := by
  rw [isThick_iff, isAddThickSet_iff]
  constructor
  · intro h F
    obtain ⟨a, ha⟩ := h (F.sup id + 1)
    refine ⟨a, fun t htF ↦ ?_⟩
    have htle : t ≤ F.sup id := Finset.le_sup (f := id) htF
    simpa [Nat.add_comm] using ha t (by omega)
  · intro h n
    obtain ⟨s, hs⟩ := h (Finset.range n)
    exact ⟨s, fun i hi ↦ by simpa [Nat.add_comm] using hs i (Finset.mem_range.mpr hi)⟩

/-- Complement duality for thick sets on `ℕ`: `A` is thick if and only if `Aᶜ` is not syndetic. -/
theorem isThick_iff_not_isSyndetic_compl (A : Set ℕ) :
    A.IsThick ↔ ¬ Aᶜ.IsSyndetic := by
  rw [isSyndetic_iff_not_isThick_compl, compl_compl, not_not]

/-! ### 2. Thickly syndetic subsets of `ℕ` -/

/-- A subset `A ⊆ ℕ` is thickly syndetic if for every block length `n : ℕ`, the set of starting
positions `{k : ℕ | ∀ j < n, k + j ∈ A}` of length-`n` blocks in `A` is syndetic. -/
def IsThicklySyndetic (A : Set ℕ) : Prop :=
  ∀ n : ℕ, {k : ℕ | ∀ j < n, k + j ∈ A}.IsSyndetic

/-- Definitional equality for `IsThicklySyndetic`. -/
theorem isThicklySyndetic_def (A : Set ℕ) :
    IsThicklySyndetic A = (∀ n : ℕ, {k : ℕ | ∀ j < n, k + j ∈ A}.IsSyndetic) := rfl

@[simp, grind =]
theorem isThicklySyndetic_iff {A : Set ℕ} :
    IsThicklySyndetic A ↔ ∀ n : ℕ, {k : ℕ | ∀ j < n, k + j ∈ A}.IsSyndetic := Iff.rfl

/-- Upward closure of thickly syndetic sets under set inclusion. -/
theorem IsThicklySyndetic.mono {A B : Set ℕ} (hA : IsThicklySyndetic A) (hAB : A ⊆ B) :
    IsThicklySyndetic B :=
  fun n ↦ (hA n).mono fun _ hk j hj ↦ hAB (hk j hj)

/-- Every thickly syndetic subset of `ℕ` is syndetic. -/
theorem IsThicklySyndetic.isSyndetic {A : Set ℕ} (hA : IsThicklySyndetic A) : A.IsSyndetic :=
  (hA 1).mono fun k hk ↦ by simpa using hk 0 Nat.zero_lt_one

/-- Every thickly syndetic subset of `ℕ` is thick. -/
theorem IsThicklySyndetic.isThick {A : Set ℕ} (hA : IsThicklySyndetic A) : A.IsThick := by
  rw [isThick_iff]
  intro n
  obtain ⟨_, hd⟩ := isSyndetic_iff.mp (hA n)
  obtain ⟨k, hk⟩ := (isSyndeticWith_iff.mp hd).1.nonempty
  exact ⟨k, hk⟩

/-- The full set `Set.univ : Set ℕ` is thickly syndetic. -/
theorem isThicklySyndetic_univ : IsThicklySyndetic (Set.univ : Set ℕ) := by
  intro n
  have heq : {k : ℕ | ∀ j < n, k + j ∈ (Set.univ : Set ℕ)} = Set.univ := by ext; simp
  rw [heq, isSyndetic_iff_isAddSyndeticSet]
  exact isAddSyndeticSet_univ

/-- The empty subset of `ℕ` is not thickly syndetic. -/
theorem not_isThicklySyndetic_empty : ¬ IsThicklySyndetic (∅ : Set ℕ) :=
  fun h ↦ not_isAddSyndeticSet_empty ((isSyndetic_iff_isAddSyndeticSet ∅).mp h.isSyndetic)

/-- Every cofinite subset of `ℕ` is thickly syndetic. -/
theorem isThicklySyndetic_of_cofinite {A : Set ℕ} (hA : Aᶜ.Finite) : IsThicklySyndetic A := by
  classical
  intro n
  rw [isSyndetic_iff_exists_forall_mem_Ico]
  let M : ℕ := hA.toFinset.sup id + 1
  refine ⟨M + 1, by omega, fun a ↦ ⟨max a M, fun j _ ↦ ?_, le_max_left a M, by omega⟩⟩
  by_contra hnot
  have hle : max a M + j ≤ hA.toFinset.sup id :=
    Finset.le_sup (f := id) (hA.mem_toFinset.mpr hnot)
  have hM : M ≤ max a M := le_max_right a M
  dsimp only [M] at hM
  omega

/-- Every thickly syndetic set has nonempty intersection with every piecewise syndetic set. -/
theorem IsThicklySyndetic.inter_nonempty_of_isPiecewiseSyndetic {A B : Set ℕ}
    (hA : IsThicklySyndetic A) (hB : B.IsPiecewiseSyndetic) : (A ∩ B).Nonempty := by
  obtain ⟨Y, Z, hY, hZ, rfl⟩ := (isPiecewiseSyndetic_iff_exists_syndetic_inter_thick B).mp hB
  obtain ⟨d, _, hwin⟩ := (isSyndetic_iff_exists_forall_mem_Ico Y).mp hY
  let W : Set ℕ := {k : ℕ | ∀ j < d, k + j ∈ A}
  let Z' : Set ℕ := {k : ℕ | ∀ j < d, k + j ∈ Z}
  have hW : Set.IsAddSyndeticSet W := (isSyndetic_iff_isAddSyndeticSet W).mp (hA d)
  have hZ'_thick : Z'.IsThick := by
    rw [isThick_iff] at hZ ⊢
    intro n
    obtain ⟨a, ha⟩ := hZ (n + d)
    exact ⟨a, fun i hi j hj ↦ by simpa [Nat.add_assoc] using ha (i + j) (by omega)⟩
  obtain ⟨k, hkW, hkZ'⟩ :=
    hW.inter_nonempty_of_isAddThickSet ((isThick_iff_isAddThickSet Z').mp hZ'_thick)
  obtain ⟨y, hyY, hky, hlt⟩ := hwin k
  have hj : y - k < d := by omega
  have heq : k + (y - k) = y := by omega
  exact ⟨y, heq ▸ hkW (y - k) hj, hyY, heq ▸ hkZ' (y - k) hj⟩

/-- A subset disjoint from a thickly syndetic set cannot be piecewise syndetic. -/
theorem IsThicklySyndetic.not_isPiecewiseSyndetic_of_disjoint {A B : Set ℕ}
    (hA : IsThicklySyndetic A) (hdisj : Disjoint A B) : ¬ B.IsPiecewiseSyndetic := by
  intro hB
  obtain ⟨x, hxA, hxB⟩ := hA.inter_nonempty_of_isPiecewiseSyndetic hB
  exact Set.disjoint_left.mp hdisj hxA hxB

/-- The complement of a thickly syndetic set is not piecewise syndetic. -/
theorem IsThicklySyndetic.not_isPiecewiseSyndetic_compl {A : Set ℕ}
    (hA : IsThicklySyndetic A) : ¬ Aᶜ.IsPiecewiseSyndetic :=
  hA.not_isPiecewiseSyndetic_of_disjoint disjoint_compl_right

private lemma isPiecewiseSyndetic_compl_of_not_isThicklySyndetic {A : Set ℕ}
    (hA : ¬ IsThicklySyndetic A) : Aᶜ.IsPiecewiseSyndetic := by
  classical
  rw [isThicklySyndetic_iff] at hA
  push Not at hA
  obtain ⟨n, hnW⟩ := hA
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exfalso
      have heq : {k : ℕ | ∀ j < 0, k + j ∈ A} = Set.univ := by ext; simp
      rw [heq, isSyndetic_iff_isAddSyndeticSet] at hnW
      exact hnW isAddSyndeticSet_univ
    · exact hpos
  let W : Set ℕ := {k : ℕ | ∀ j < n, k + j ∈ A}
  have hWc : Wᶜ.IsThick := by
    by_contra hnt
    exact hnW ((isSyndetic_iff_not_isThick_compl W).mpr hnt)
  refine isPiecewiseSyndetic_iff.mpr ⟨n, (isPiecewiseSyndeticWith_iff_exists_le_card Aᶜ n).mpr ?_⟩
  intro m
  obtain ⟨a, ha⟩ := isThick_iff.mp hWc (m * n)
  have hex : ∀ i < m * n, ∃ j < n, a + i + j ∈ Aᶜ := by
    intro i hi
    have hmem : a + i ∉ W := ha i hi
    simp only [W, mem_ofPred_eq, not_forall] at hmem
    obtain ⟨j, hj, hjA⟩ := hmem
    exact ⟨j, hj, hjA⟩
  let H : Finset ℕ := (Finset.Ico a (a + m * n + n)).filter (· ∈ Aᶜ)
  refine ⟨H, fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_, ?_⟩
  · have hblock : ∀ q : Fin m, ∃ z ∈ H, a + q.1 * n ≤ z ∧ z < a + (q.1 + 1) * n := by
      intro q
      have hqn : q.1 * n < m * n := Nat.mul_lt_mul_of_pos_right q.2 hn_pos
      obtain ⟨j, hj, hjmem⟩ := hex (q.1 * n) hqn
      refine ⟨a + q.1 * n + j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hjmem⟩, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    choose f hf_mem hf_lo hf_hi using hblock
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hfeq
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (q₁.1 + 1) * n ≤ q₂.1 * n := Nat.mul_le_mul_right n hlt
        have h1 := hf_hi q₁
        have h2 := hf_lo q₂
        omega
      · have hmul : (q₂.1 + 1) * n ≤ q₁.1 * n := Nat.mul_le_mul_right n hgt
        have h1 := hf_hi q₂
        have h2 := hf_lo q₁
        omega
    calc m = ((Finset.univ : Finset (Fin m)).image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ H.card := Finset.card_le_card fun z hz ↦ by
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
            exact hf_mem q
  · rw [Finset.hasBoundedGaps_iff]
    intro x hx y hy hxy hcons
    have hx_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have hy_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
    by_cases hlt : x + 1 < a + m * n
    · obtain ⟨j, hj, hjmem⟩ := hex (x + 1 - a) (by omega)
      have hz_eq : a + (x + 1 - a) + j = x + 1 + j := by omega
      rw [hz_eq] at hjmem
      have hzH : x + 1 + j ∈ H :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hjmem⟩
      by_contra hgt
      exact hcons (x + 1 + j) hzH ⟨by omega, by omega⟩
    · omega

/-- Complement duality between thickly syndetic and piecewise syndetic subsets of `ℕ`: `A` is
thickly syndetic if and only if `Aᶜ` is not piecewise syndetic. -/
theorem isThicklySyndetic_iff_not_isPiecewiseSyndetic_compl (A : Set ℕ) :
    IsThicklySyndetic A ↔ ¬ Aᶜ.IsPiecewiseSyndetic :=
  ⟨IsThicklySyndetic.not_isPiecewiseSyndetic_compl,
    fun h ↦ by_contra fun hnA ↦ h (isPiecewiseSyndetic_compl_of_not_isThicklySyndetic hnA)⟩

/-- Complement duality for piecewise syndetic sets: `A` is piecewise syndetic if and only if `Aᶜ`
is not thickly syndetic. -/
theorem isPiecewiseSyndetic_iff_not_isThicklySyndetic_compl (A : Set ℕ) :
    A.IsPiecewiseSyndetic ↔ ¬ IsThicklySyndetic Aᶜ := by
  rw [isThicklySyndetic_iff_not_isPiecewiseSyndetic_compl, compl_compl, not_not]

/-- Intersection characterization of thickly syndetic sets: `A` is thickly syndetic if and only if
`A` meets every piecewise syndetic subset of `ℕ`. -/
theorem isThicklySyndetic_iff_forall_isPiecewiseSyndetic_inter_nonempty (A : Set ℕ) :
    IsThicklySyndetic A ↔ ∀ B : Set ℕ, B.IsPiecewiseSyndetic → (A ∩ B).Nonempty :=
  ⟨fun hA _ hB ↦ hA.inter_nonempty_of_isPiecewiseSyndetic hB, fun h ↦
    (isThicklySyndetic_iff_not_isPiecewiseSyndetic_compl A).mpr fun hAc ↦
      let ⟨_, hxA, hxAc⟩ := h Aᶜ hAc; hxAc hxA⟩

/-- The intersection of two thickly syndetic subsets of `ℕ` is thickly syndetic (proved via
complement duality and the partition regularity of piecewise syndetic sets). -/
theorem IsThicklySyndetic.inter {A B : Set ℕ}
    (hA : IsThicklySyndetic A) (hB : IsThicklySyndetic B) : IsThicklySyndetic (A ∩ B) := by
  classical
  rw [isThicklySyndetic_iff_not_isPiecewiseSyndetic_compl]
  intro hPS
  let f : ℕ → Fin 2 := fun x ↦ if x ∈ Aᶜ then 0 else 1
  obtain ⟨i, hi⟩ :=
    (isPartitionRegular_iff.mp isPartitionRegular_piecewiseSyndetic) (A ∩ B)ᶜ hPS 2 f
  rw [mem_ofPred_eq] at hi
  match i with
  | ⟨0, _⟩ =>
    exact hA.not_isPiecewiseSyndetic_compl (hi.mono fun _ hx ↦ by simpa [f] using hx.2)
  | ⟨1, _⟩ =>
    exact hB.not_isPiecewiseSyndetic_compl (hi.mono fun _ hx ↦
      (Set.compl_inter A B ▸ hx.1).resolve_left (by simpa [f] using hx.2))

/-! ### 3. Furstenberg dual family and canonical families of subsets of `ℕ` -/

/-- The Furstenberg dual family `ℱ* = {A ⊆ ℕ | ∀ B ∈ ℱ, (A ∩ B).Nonempty}` of a family `ℱ` of
subsets of `ℕ`. -/
def dualFamily (ℱ : Set (Set ℕ)) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ B ∈ ℱ, (A ∩ B).Nonempty}

/-- Definitional equality for `dualFamily`. -/
theorem dualFamily_def (ℱ : Set (Set ℕ)) :
    dualFamily ℱ = {A : Set ℕ | ∀ B ∈ ℱ, (A ∩ B).Nonempty} := rfl

@[simp, grind =]
theorem mem_dualFamily_iff {ℱ : Set (Set ℕ)} {A : Set ℕ} :
    A ∈ dualFamily ℱ ↔ ∀ B ∈ ℱ, (A ∩ B).Nonempty := Iff.rfl

/-- For every `ℱ : Set (Set ℕ)`, the dual family `dualFamily ℱ` is upward hereditary. -/
theorem isUpperSet_dualFamily (ℱ : Set (Set ℕ)) : IsUpperSet (dualFamily ℱ) :=
  fun _ _ hAB hA C hC ↦ (hA C hC).mono (Set.inter_subset_inter_left C hAB)

/-- Taking the Furstenberg dual reverses family inclusions (`ℱ ⊆ 𝒢 → 𝒢* ⊆ ℱ*`). -/
theorem dualFamily_anti : Antitone dualFamily :=
  fun _ _ hFG _ hA B hB ↦ hA B (hFG hB)

/-- The family `ℱ_cf` of cofinite subsets of `ℕ`. -/
def cofiniteFamily : Set (Set ℕ) :=
  {A : Set ℕ | Aᶜ.Finite}

/-- Definitional equality for `cofiniteFamily`. -/
theorem cofiniteFamily_def : cofiniteFamily = {A : Set ℕ | Aᶜ.Finite} := rfl

@[simp, grind =]
theorem mem_cofiniteFamily_iff {A : Set ℕ} :
    A ∈ cofiniteFamily ↔ Aᶜ.Finite := Iff.rfl

/-- `cofiniteFamily` is upward hereditary. -/
theorem isUpperSet_cofiniteFamily : IsUpperSet cofiniteFamily :=
  fun _ _ hAB hA ↦ hA.subset (Set.compl_subset_compl.mpr hAB)

/-- The family `ℱ_t` of thick subsets of `ℕ`. -/
def thickFamily : Set (Set ℕ) :=
  {A : Set ℕ | A.IsThick}

/-- Definitional equality for `thickFamily`. -/
theorem thickFamily_def : thickFamily = {A : Set ℕ | A.IsThick} := rfl

@[simp, grind =]
theorem mem_thickFamily_iff {A : Set ℕ} :
    A ∈ thickFamily ↔ A.IsThick := Iff.rfl

/-- `thickFamily` is upward hereditary. -/
theorem isUpperSet_thickFamily : IsUpperSet thickFamily :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- The family `ℱ_s` of syndetic subsets of `ℕ`. -/
def syndeticFamily : Set (Set ℕ) :=
  {A : Set ℕ | A.IsSyndetic}

/-- Definitional equality for `syndeticFamily`. -/
theorem syndeticFamily_def : syndeticFamily = {A : Set ℕ | A.IsSyndetic} := rfl

@[simp, grind =]
theorem mem_syndeticFamily_iff {A : Set ℕ} :
    A ∈ syndeticFamily ↔ A.IsSyndetic := Iff.rfl

/-- `syndeticFamily` is upward hereditary. -/
theorem isUpperSet_syndeticFamily : IsUpperSet syndeticFamily :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- The family `ℱ_ps` of piecewise syndetic subsets of `ℕ`. -/
def piecewiseSyndeticFamily : Set (Set ℕ) :=
  {A : Set ℕ | A.IsPiecewiseSyndetic}

/-- Definitional equality for `piecewiseSyndeticFamily`. -/
theorem piecewiseSyndeticFamily_def :
    piecewiseSyndeticFamily = {A : Set ℕ | A.IsPiecewiseSyndetic} := rfl

@[simp, grind =]
theorem mem_piecewiseSyndeticFamily_iff {A : Set ℕ} :
    A ∈ piecewiseSyndeticFamily ↔ A.IsPiecewiseSyndetic := Iff.rfl

/-- `piecewiseSyndeticFamily` is upward hereditary. -/
theorem isUpperSet_piecewiseSyndeticFamily : IsUpperSet piecewiseSyndeticFamily :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- The family `ℱ_ts` of thickly syndetic subsets of `ℕ`. -/
def thicklySyndeticFamily : Set (Set ℕ) :=
  {A : Set ℕ | IsThicklySyndetic A}

/-- Definitional equality for `thicklySyndeticFamily`. -/
theorem thicklySyndeticFamily_def :
    thicklySyndeticFamily = {A : Set ℕ | IsThicklySyndetic A} := rfl

@[simp, grind =]
theorem mem_thicklySyndeticFamily_iff {A : Set ℕ} :
    A ∈ thicklySyndeticFamily ↔ IsThicklySyndetic A := Iff.rfl

/-- `thicklySyndeticFamily` is upward hereditary. -/
theorem isUpperSet_thicklySyndeticFamily : IsUpperSet thicklySyndeticFamily :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- The family `𝒟` of subsets of `ℕ` having asymptotic natural density `1`. -/
def densityOneFamily : Set (Set ℕ) :=
  {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 1}

/-- Definitional equality for `densityOneFamily`. -/
theorem densityOneFamily_def :
    densityOneFamily = {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 1} := rfl

@[simp, grind =]
theorem mem_densityOneFamily_iff {A : Set ℕ} :
    A ∈ densityOneFamily ↔ ProbabilityTheory.HasAsymptoticDensity A 1 := Iff.rfl

/-- Characterization of `densityOneFamily` via lower and upper asymptotic natural densities:
`A ∈ 𝒟` if and only if both `lowerAsymptoticDensity A = 1` and `upperNaturalDensity A = 1`. -/
theorem mem_densityOneFamily_iff_lower_eq_upper {A : Set ℕ} :
    A ∈ densityOneFamily ↔
      ProbabilityTheory.lowerAsymptoticDensity A = 1 ∧ Dynamics.upperNaturalDensity A = 1 :=
  ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper

/-- Characterization of `densityOneFamily` via lower asymptotic density alone: `A ∈ 𝒟` if and
only if `lowerAsymptoticDensity A = 1`. -/
theorem mem_densityOneFamily_iff_lowerAsymptoticDensity_eq_one {A : Set ℕ} :
    A ∈ densityOneFamily ↔ ProbabilityTheory.lowerAsymptoticDensity A = 1 :=
  ProbabilityTheory.hasAsymptoticDensity_one_iff_lower_eq_one A

/-- `densityOneFamily` is upward hereditary. -/
theorem isUpperSet_densityOneFamily : IsUpperSet densityOneFamily := by
  intro A B hAB hA
  rw [mem_densityOneFamily_iff_lowerAsymptoticDensity_eq_one] at hA ⊢
  exact le_antisymm (ProbabilityTheory.lowerAsymptoticDensity_le_one B)
    (hA ▸ ProbabilityTheory.lowerAsymptoticDensity_mono hAB)

/-- The singleton family `{Set.univ}` consisting solely of the full set `ℕ`. -/
def singletonUnivFamily : Set (Set ℕ) :=
  {Set.univ}

/-- Definitional equality for `singletonUnivFamily`. -/
theorem singletonUnivFamily_def : singletonUnivFamily = {Set.univ} := rfl

@[simp, grind =]
theorem mem_singletonUnivFamily_iff {A : Set ℕ} :
    A ∈ singletonUnivFamily ↔ A = Set.univ := Iff.rfl

/-- `singletonUnivFamily` is upward hereditary. -/
theorem isUpperSet_singletonUnivFamily : IsUpperSet singletonUnivFamily :=
  fun _ _ hAB hA ↦ mem_singletonUnivFamily_iff.mpr
    (Set.eq_univ_of_subset hAB (mem_singletonUnivFamily_iff.mp hA))

/-! ### 4. Inclusions and Furstenberg dualities among canonical families -/

/-- `{ℕ} ⊆ ℱ_cf`: the singleton full-set family is contained in the cofinite family. -/
theorem singletonUnivFamily_subset_cofiniteFamily :
    singletonUnivFamily ⊆ cofiniteFamily := by
  intro A hA
  rw [mem_singletonUnivFamily_iff.mp hA, mem_cofiniteFamily_iff, Set.compl_univ]
  exact Set.finite_empty

/-- `ℱ_cf ⊆ 𝒟`: every cofinite subset of `ℕ` has asymptotic natural density `1`. -/
theorem cofiniteFamily_subset_densityOneFamily :
    cofiniteFamily ⊆ densityOneFamily := by
  intro A hA
  rw [mem_densityOneFamily_iff]
  simpa using hA.hasAsymptoticDensity_zero.compl

/-- `{ℕ} ⊆ 𝒟`: the singleton full-set family is contained in the density-one family. -/
theorem singletonUnivFamily_subset_densityOneFamily :
    singletonUnivFamily ⊆ densityOneFamily :=
  singletonUnivFamily_subset_cofiniteFamily.trans cofiniteFamily_subset_densityOneFamily

/-- `𝒟 ⊆ ℱ_t`: every subset of `ℕ` with asymptotic natural density `1` is thick. -/
theorem densityOneFamily_subset_thickFamily :
    densityOneFamily ⊆ thickFamily := by
  classical
  intro A hA
  rw [mem_thickFamily_iff, isThick_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨n, hn⟩ := hnot
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨i, hi, _⟩ := hn 0; exact (Nat.not_lt_zero i hi).elim
    · exact hpos
  have hex : ∀ q : ℕ, ∃ i < n, q * n + i ∈ Aᶜ := fun q ↦ hn (q * n)
  choose g hg_lt hg_mem using hex
  let f : ℕ → ℕ := fun q ↦ q * n + g q
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hfeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (q₁ + 1) * n ≤ q₂ * n := Nat.mul_le_mul_right n hlt
      have h1 := hg_lt q₁
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [f] at hfeq
      omega
    · have hmul : (q₂ + 1) * n ≤ q₁ * n := Nat.mul_le_mul_right n hgt
      have h1 := hg_lt q₂
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [f] at hfeq
      omega
  have hcount_ge : ∀ k : ℕ, k + 1 ≤ ProbabilityTheory.natInitialCount Aᶜ ((k + 1) * n) := by
    intro k
    rw [ProbabilityTheory.natInitialCount_eq_card_filter]
    have hsub : (Finset.range (k + 1)).image f ⊆
        (Finset.range ((k + 1) * n)).filter (· ∈ Aᶜ) := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      have hq_lt : q < k + 1 := Finset.mem_range.mp hq
      have hmul : (q + 1) * n ≤ (k + 1) * n := Nat.mul_le_mul_right n hq_lt
      have h1 := hg_lt q
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega), hg_mem q⟩
    calc k + 1 = ((Finset.range (k + 1)).image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
      _ ≤ ((Finset.range ((k + 1) * n)).filter (· ∈ Aᶜ)).card := Finset.card_le_card hsub
  have hAc : ProbabilityTheory.HasAsymptoticDensity Aᶜ 0 := by
    simpa using (mem_densityOneFamily_iff.mp hA).compl
  have hmono : StrictMono (fun k : ℕ ↦ (k + 1) * n) :=
    fun a b hab ↦ Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) hn_pos
  have htend := (ProbabilityTheory.hasAsymptoticDensity_iff.mp hAc).comp hmono.tendsto_atTop
  have hge : (1 : ℝ) / (n : ℝ) ≤ 0 := by
    refine ge_of_tendsto' htend fun k ↦ ?_
    rw [Function.comp_apply, ProbabilityTheory.natInitialDensity_def]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    calc (1 : ℝ) / (n : ℝ)
        = ((k + 1 : ℕ) : ℝ) * 1 / (((k + 1 : ℕ) : ℝ) * (n : ℝ)) :=
            (mul_div_mul_left 1 (n : ℝ) hk_pos.ne').symm
      _ = ((k + 1 : ℕ) : ℝ) / (((k + 1) * n : ℕ) : ℝ) := by rw [mul_one, Nat.cast_mul]
      _ ≤ (ProbabilityTheory.natInitialCount Aᶜ ((k + 1) * n) : ℝ) /
            (((k + 1) * n : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcount_ge k)) (Nat.cast_nonneg _)
  have hpos : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn_pos)
  linarith

/-- `ℱ_cf ⊆ ℱ_ts`: every cofinite subset of `ℕ` is thickly syndetic. -/
theorem cofiniteFamily_subset_thicklySyndeticFamily :
    cofiniteFamily ⊆ thicklySyndeticFamily :=
  fun _ hA ↦ isThicklySyndetic_of_cofinite hA

/-- `ℱ_ts ⊆ ℱ_s`: every thickly syndetic subset of `ℕ` is syndetic. -/
theorem thicklySyndeticFamily_subset_syndeticFamily :
    thicklySyndeticFamily ⊆ syndeticFamily :=
  fun _ hA ↦ hA.isSyndetic

/-- `ℱ_ts ⊆ ℱ_t`: every thickly syndetic subset of `ℕ` is thick. -/
theorem thicklySyndeticFamily_subset_thickFamily :
    thicklySyndeticFamily ⊆ thickFamily :=
  fun _ hA ↦ hA.isThick

/-- `ℱ_s ⊆ ℱ_ps`: every syndetic subset of `ℕ` is piecewise syndetic. -/
theorem syndeticFamily_subset_piecewiseSyndeticFamily :
    syndeticFamily ⊆ piecewiseSyndeticFamily :=
  fun _ hA ↦ hA.isPiecewiseSyndetic

/-- `ℱ_t ⊆ ℱ_ps`: every thick subset of `ℕ` is piecewise syndetic. -/
theorem thickFamily_subset_piecewiseSyndeticFamily :
    thickFamily ⊆ piecewiseSyndeticFamily :=
  fun _ hA ↦ hA.isPiecewiseSyndetic

/-- Furstenberg duality `ℱ_s* = ℱ_t`: the dual of the syndetic family is the thick family. -/
theorem dualFamily_syndeticFamily_eq_thickFamily :
    dualFamily syndeticFamily = thickFamily := by
  ext A
  simp only [mem_dualFamily_iff, mem_syndeticFamily_iff, mem_thickFamily_iff,
    isSyndetic_iff_isAddSyndeticSet, isThick_iff_isAddThickSet,
    isAddThickSet_iff_forall_isAddSyndeticSet_inter_nonempty]

/-- Furstenberg duality `ℱ_t* = ℱ_s`: the dual of the thick family is the syndetic family. -/
theorem dualFamily_thickFamily_eq_syndeticFamily :
    dualFamily thickFamily = syndeticFamily := by
  ext A
  simp only [mem_dualFamily_iff, mem_thickFamily_iff, mem_syndeticFamily_iff,
    isSyndetic_iff_isAddSyndeticSet, isThick_iff_isAddThickSet,
    isAddSyndeticSet_iff_forall_isAddThickSet_inter_nonempty]

/-- Furstenberg duality `ℱ_ps* = ℱ_ts`: the dual of the piecewise syndetic family is the thickly
syndetic family. -/
theorem dualFamily_piecewiseSyndeticFamily_eq_thicklySyndeticFamily :
    dualFamily piecewiseSyndeticFamily = thicklySyndeticFamily := by
  ext A
  simp only [mem_dualFamily_iff, mem_piecewiseSyndeticFamily_iff, mem_thicklySyndeticFamily_iff,
    isThicklySyndetic_iff_forall_isPiecewiseSyndetic_inter_nonempty]

/-- Furstenberg duality `ℱ_ts* = ℱ_ps`: the dual of the thickly syndetic family is the piecewise
syndetic family. -/
theorem dualFamily_thicklySyndeticFamily_eq_piecewiseSyndeticFamily :
    dualFamily thicklySyndeticFamily = piecewiseSyndeticFamily := by
  ext B
  simp only [mem_dualFamily_iff, mem_thicklySyndeticFamily_iff, mem_piecewiseSyndeticFamily_iff]
  refine ⟨fun h ↦ ?_,
    fun hB A hA ↦ Set.inter_comm A B ▸ hA.inter_nonempty_of_isPiecewiseSyndetic hB⟩
  rw [isPiecewiseSyndetic_iff_not_isThicklySyndetic_compl]
  intro hBc
  obtain ⟨_, hxB, hxBc⟩ := h Bᶜ hBc
  exact hxBc hxB

/-! ### 5. Schur's gcd threshold for additively closed subsets of `ℕ` -/

/-- Every subset `S ⊆ ℕ` containing at least one positive element admits a unique positive greatest
common divisor `k > 0` characterized by `∀ d : ℕ, d ∣ k ↔ ∀ n ∈ S, d ∣ n`. -/
theorem existsUnique_pos_gcd_of_subset {S : Set ℕ} (hS : ∃ n₀ ∈ S, 0 < n₀) :
    ∃! k : ℕ, 0 < k ∧ ∀ d : ℕ, d ∣ k ↔ ∀ n ∈ S, d ∣ n := by
  refine ⟨Nat.setGcd S, ⟨?_, fun d ↦ Nat.dvd_setGcd_iff⟩, fun k' ⟨_, hk'⟩ ↦ ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    obtain ⟨n₀, hn₀, hpos⟩ := hS
    exact hpos.ne' (Set.mem_singleton_iff.mp (Nat.setGcd_eq_zero_iff.mp h0 hn₀))
  · exact Nat.dvd_antisymm
      (Nat.dvd_setGcd_iff.mpr ((hk' k').mp dvd_rfl))
      ((hk' (Nat.setGcd S)).mpr fun _ hn ↦ Nat.setGcd_dvd_of_mem hn)

/-- **Schur's gcd threshold theorem**: if `S ⊆ ℕ` is closed under addition (`∀ a ∈ S, ∀ b ∈ S,
a + b ∈ S`) and `k > 0` is its positive greatest common divisor (`∀ d : ℕ, d ∣ k ↔ ∀ n ∈ S, d ∣ n`),
then there exists `M₀ : ℕ` such that `m * k ∈ S` for every `m ≥ M₀`. -/
theorem exists_forall_mul_mem_of_addClosed {S : Set ℕ} {k : ℕ}
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (hk : 0 < k)
    (hdvd : ∀ d : ℕ, d ∣ k ↔ ∀ n ∈ S, d ∣ n) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, m * k ∈ S := by
  have hk_eq : k = Nat.setGcd S :=
    Nat.dvd_antisymm
      (Nat.dvd_setGcd_iff.mpr ((hdvd k).mp dvd_rfl))
      ((hdvd (Nat.setGcd S)).mpr fun _ hn ↦ Nat.setGcd_dvd_of_mem hn)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Nat.eventually_mem_of_setGcd_dvd hadd)
  refine ⟨M₀, fun m hm ↦ hM₀ (m * k) (hm.trans (Nat.le_mul_of_pos_right m hk)) ?_⟩
  rw [← hk_eq]
  exact Nat.dvd_mul_left k m

end Papers.arxiv_2507_03982
