module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I.D. Shkredov, "On common energies and
   sumsets II", arXiv:2502.20702, https://arxiv.org/abs/2502.20702, DOI:
   https://doi.org/10.1016/j.disc.2026.115296. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CommonEnergy

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Linarith

/-!
# Schoen's Energy Covering and Sumset Doubling of Large Subsets

Formalization of Schoen's greedy energy-covering lemma and Shkredov's doubling bound for sets
containing a large subset of small doubling from
`main.tex` (Section 3).

## Main declarations

* `Papers.arxiv_2502_20702.schoen_energy_covering_eq`: equality-parameter form of Schoen's greedy
  energy-covering lemma for finite subsets of an additive commutative group.
* `Papers.arxiv_2502_20702.schoen_energy_covering_empty_B_sharpness`: sharpness check on `ℤ`
  showing that `B.Nonempty` is necessary in
  `Papers.arxiv_2502_20702.schoen_energy_covering_eq`.
* `Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst`: explicit doubling bound
  `#(A + A) ≤ 1024 * K ^ 4 * (disjointAddCommonEnergyRatio A) ^ 2 * #A` whenever `#A ≠ 1`,
  `A' ⊆ A` has `#(A' + A') ≤ K * #A'`, and
  `(1 - (64 * disjointAddCommonEnergyRatio A)⁻¹) * #A ≤ #A'`.
* `Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst_singleton_sharpness`: sharpness
  check on `ℤ` showing that `#A ≠ 1` is necessary for
  `Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst`.
* `Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst_witness_int`: non-vacuous
  proper-subset witness on `ℤ` with `A = {0, ..., 128}`, `A' = {0, ..., 127}`, and `K = 2`.

## Source correspondence

* `main.tex`:
  - `\label{l:E(A,B)_Schoen}`:
    `Papers.arxiv_2502_20702.schoen_energy_covering_eq`.
  - `\label{p:A'_large}`:
    `Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst`,
    `Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst_witness_int`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Papers.arxiv_2502_20702

open Finset

/-- Equality-parameter form of Schoen's greedy energy-covering lemma: given nonempty `B` with
`#B ≤ #A` and `E[A, B] = #A * #B ^ 2 / K` in an additive commutative group, produces `X` with
`#A / (4 * K * #B) ≤ #X ≤ 2 * K * #A / #B` and `#A / (4 * K) ≤ #(A ∩ (B + X))`. -/
theorem schoen_energy_covering_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {K : ℝ} (hB : B.Nonempty) (hAB : #B ≤ #A)
    (hE : (E[A, B] : ℝ) = (#A : ℝ) * (#B : ℝ) ^ 2 / K) :
    ∃ X : Finset G,
      (#A : ℝ) / (4 * K * (#B : ℝ)) ≤ (#X : ℝ) ∧
      (#X : ℝ) ≤ 2 * K * (#A : ℝ) / (#B : ℝ) ∧
      (#A : ℝ) / (4 * K) ≤ (#(A ∩ (B + X)) : ℝ) := by
  have hAne : A.Nonempty := card_pos.1 (lt_of_lt_of_le hB.card_pos hAB)
  have hEpos : (0 : ℝ) < (E[A, B] : ℝ) := by exact_mod_cast addEnergy_pos hAne hB
  have hnum : 0 ≤ (#A : ℝ) * (#B : ℝ) ^ 2 := by positivity
  have hK : 0 < K := by
    by_contra! hKle
    have hdiv : (#A : ℝ) * (#B : ℝ) ^ 2 / K ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnum hKle
    linarith
  obtain ⟨X, hX₁, hX₂, hX₃⟩ := exists_vadd_card_inter_ge_of_le_addEnergy hB hK hE.ge
  refine ⟨X, hX₁, hX₂, ?_⟩
  rwa [add_comm B X]

/-- Sharpness check on `ℤ` showing that `B.Nonempty` is necessary in
`Papers.arxiv_2502_20702.schoen_energy_covering_eq`: for `A = {0}`, `B = ∅`, and `K = 1`, we have
`0 < K`, `#B ≤ #A`, and `E[A, B] = #A * #B ^ 2 / K`, yet no `X` satisfies
`#A / (4 * K) ≤ #(A ∩ (B + X))`. -/
theorem schoen_energy_covering_empty_B_sharpness :
    let A : Finset ℤ := {0}
    let B : Finset ℤ := ∅
    let K : ℝ := 1
    0 < K ∧ #B ≤ #A ∧ (E[A, B] : ℝ) = (#A : ℝ) * (#B : ℝ) ^ 2 / K ∧
      ¬ ∃ X : Finset ℤ,
        (#A : ℝ) / (4 * K * (#B : ℝ)) ≤ (#X : ℝ) ∧
        (#X : ℝ) ≤ 2 * K * (#A : ℝ) / (#B : ℝ) ∧
        (#A : ℝ) / (4 * K) ≤ (#(A ∩ (B + X)) : ℝ) := by
  refine ⟨by norm_num, by decide, by simp, ?_⟩
  rintro ⟨X, -, -, h⟩
  simp only [empty_add, inter_empty, card_empty, Nat.cast_zero, card_singleton,
    Nat.cast_one] at h
  norm_num at h

private lemma card_add_self_le_half {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    2 * #(A + A) ≤ #A * (#A + 1) := by
  have himg : A.sym2.image (Sym2.lift ⟨(· + ·), add_comm⟩) = A + A := by
    ext x
    simp only [mem_image, Sym2.exists, mk_mem_sym2_iff, Sym2.lift_mk, mem_add]
    tauto
  have hle : #(A + A) ≤ (#A + 1).choose 2 := by
    rw [← himg, ← card_sym2]
    exact card_image_le
  calc
    2 * #(A + A) ≤ 2 * (#A + 1).choose 2 := Nat.mul_le_mul_left 2 hle
    _ = 2 * ((#A + 1) * #A / 2) := by rw [Nat.choose_two_right, Nat.add_sub_cancel]
    _ ≤ (#A + 1) * #A := Nat.mul_div_le _ 2
    _ = #A * (#A + 1) := mul_comm _ _

private lemma addEnergy_le_addEnergy_sdiff_add_two_mul_card_inter
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A B S : Finset G) :
    E[A, B] ≤ E[A \ S, B] + 2 * #(A ∩ S) * #B ^ 2 := by
  let Q := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2
  let Q₁ := Q.filter fun q ↦ q.1.1 ∈ A ∩ S
  let Q₂ := Q.filter fun q ↦ q.1.2 ∈ A ∩ S
  have hsub : Q ⊆ (((A \ S) ×ˢ (A \ S)) ×ˢ (B ×ˢ B)).filter
      (fun q ↦ q.1.1 + q.2.1 = q.1.2 + q.2.2) ∪ (Q₁ ∪ Q₂) := by
    intro q hq
    have hq' := mem_filter.1 hq
    have hp := mem_product.1 hq'.1
    have hp1 := mem_product.1 hp.1
    by_cases h1 : q.1.1 ∈ S
    · exact mem_union.2 <| Or.inr <| mem_union.2 <| Or.inl <|
        mem_filter.2 ⟨hq, mem_inter.2 ⟨hp1.1, h1⟩⟩
    · by_cases h2 : q.1.2 ∈ S
      · exact mem_union.2 <| Or.inr <| mem_union.2 <| Or.inr <|
          mem_filter.2 ⟨hq, mem_inter.2 ⟨hp1.2, h2⟩⟩
      · exact mem_union.2 <| Or.inl <| mem_filter.2 ⟨mem_product.2 ⟨mem_product.2
          ⟨mem_sdiff.2 ⟨hp1.1, h1⟩, mem_sdiff.2 ⟨hp1.2, h2⟩⟩, hp.2⟩, hq'.2⟩
  have hQ₁ : #Q₁ ≤ #(A ∩ S) * #B ^ 2 := by
    calc
      #Q₁ ≤ #((A ∩ S) ×ˢ (B ×ˢ B)) := by
        refine card_le_card_of_injOn (fun q ↦ (q.1.1, q.2)) (fun ⟨⟨_, _⟩, _, _⟩ h ↦ by
          simp only [Q₁, Q, mem_coe, mem_filter, mem_product] at h ⊢; exact ⟨h.2, h.1.1.2⟩) ?_
        rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ hy hxy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl, rfl⟩ := hxy
        simp only [Q₁, Q, mem_coe, mem_filter] at hx hy
        rw [add_right_cancel (hx.1.2.symm.trans hy.1.2)]
      _ = #(A ∩ S) * #B ^ 2 := by rw [card_product, card_product, sq]
  have hQ₂ : #Q₂ ≤ #(A ∩ S) * #B ^ 2 := by
    calc
      #Q₂ ≤ #((A ∩ S) ×ˢ (B ×ˢ B)) := by
        refine card_le_card_of_injOn (fun q ↦ (q.1.2, q.2)) (fun ⟨⟨_, _⟩, _, _⟩ h ↦ by
          simp only [Q₂, Q, mem_coe, mem_filter, mem_product] at h ⊢; exact ⟨h.2, h.1.1.2⟩) ?_
        rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ hy hxy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl, rfl⟩ := hxy
        simp only [Q₂, Q, mem_coe, mem_filter] at hx hy
        rw [add_right_cancel (hx.1.2.trans hy.1.2.symm)]
      _ = #(A ∩ S) * #B ^ 2 := by rw [card_product, card_product, sq]
  have hmain := (card_le_card hsub).trans (card_union_le _ _)
  have hunion := card_union_le Q₁ Q₂
  rw [addEnergy, addEnergy]
  linarith

private lemma four_mul_card_le_three_mul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A' Z : Finset G} (hA2 : 2 ≤ #A) (hA'A : A' ⊆ A)
    (hZA'_le : #Z * #A' ≤ #(A + A)) (hsize' : (31 / 32 : ℝ) * (#A : ℝ) ≤ (#A' : ℝ)) :
    4 * (#Z : ℝ) ≤ 3 * (#A : ℝ) := by
  rcases eq_or_lt_of_le hA2 with hAeq2 | hA3
  · have hA'gt1 : (1 : ℝ) < (#A' : ℝ) := by
      have : (31 / 16 : ℝ) ≤ (#A' : ℝ) := by
        calc
          (31 / 16 : ℝ) = (31 / 32 : ℝ) * 2 := by norm_num
          _ = (31 / 32 : ℝ) * (#A : ℝ) := by rw [← hAeq2]; norm_num
          _ ≤ (#A' : ℝ) := hsize'
      linarith
    have hA'ge2 : 2 ≤ #A' := by
      have hlt : 1 < #A' := by exact_mod_cast hA'gt1
      omega
    have hA'eq2 : #A' = 2 := le_antisymm ((card_le_card hA'A).trans hAeq2.symm.le) hA'ge2
    have hAA3 : #(A + A) ≤ 3 := by
      have h2 := card_add_self_le_half A
      rw [← hAeq2] at h2
      omega
    have hZ1 : #Z ≤ 1 := by nlinarith
    have hZr : (#Z : ℝ) ≤ 1 := by exact_mod_cast hZ1
    have hAr : (#A : ℝ) = 2 := by exact_mod_cast hAeq2.symm
    linarith
  · have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
    have hhalf : 2 * (#(A + A) : ℝ) ≤ (#A : ℝ) * ((#A : ℝ) + 1) := by
      exact_mod_cast card_add_self_le_half A
    have hZAr : 2 * (#Z : ℝ) * (#A' : ℝ) ≤ (#A : ℝ) * ((#A : ℝ) + 1) := by
      have : (#Z : ℝ) * (#A' : ℝ) ≤ (#(A + A) : ℝ) := by exact_mod_cast hZA'_le
      linarith
    have h31 : (31 / 16 : ℝ) * (#Z : ℝ) * (#A : ℝ) ≤ ((#A : ℝ) + 1) * (#A : ℝ) := by
      have hZnonneg : (0 : ℝ) ≤ (#Z : ℝ) := Nat.cast_nonneg _
      calc
        (31 / 16 : ℝ) * (#Z : ℝ) * (#A : ℝ) = 2 * (#Z : ℝ) * ((31 / 32 : ℝ) * (#A : ℝ)) := by ring
        _ ≤ 2 * (#Z : ℝ) * (#A' : ℝ) := by gcongr
        _ ≤ (#A : ℝ) * ((#A : ℝ) + 1) := hZAr
        _ = ((#A : ℝ) + 1) * (#A : ℝ) := mul_comm _ _
    have h31' : (31 / 16 : ℝ) * (#Z : ℝ) ≤ (#A : ℝ) + 1 :=
      le_of_mul_le_mul_right h31 hApos
    have hA3r : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
    linarith

/-- If `#A ≠ 1` in an additive commutative group and `A' ⊆ A` satisfies `#(A' + A') ≤ K * #A'`
and `(1 - (64 * disjointAddCommonEnergyRatio A)⁻¹) * #A ≤ #A'`, then
`#(A + A) ≤ 1024 * K ^ 4 * (disjointAddCommonEnergyRatio A) ^ 2 * #A`. -/
theorem card_add_self_le_of_subset_addConst {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A' : Finset G} {K : ℝ} (hA : #A ≠ 1) (hA'A : A' ⊆ A)
    (hK : (#(A' + A') : ℝ) ≤ K * (#A' : ℝ))
    (hsize : (1 - (64 * disjointAddCommonEnergyRatio A)⁻¹) * (#A : ℝ) ≤ (#A' : ℝ)) :
    (#(A + A) : ℝ) ≤ 1024 * K ^ 4 * (disjointAddCommonEnergyRatio A) ^ 2 * (#A : ℝ) := by
  by_cases hA0 : #A = 0
  · rw [card_eq_zero.1 hA0]
    simp
  have hA2 : 2 ≤ #A := by omega
  let M : ℝ := disjointAddCommonEnergyRatio A
  have hMhalf : (1 : ℝ) / 2 ≤ M := half_le_disjointAddCommonEnergyRatio hA2
  have hMpos : 0 < M := by linarith
  let ε : ℝ := (64 * M)⁻¹
  have hεle : ε ≤ 1 / 32 := by
    rw [show (1 : ℝ) / 32 = (32 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hsize' : (31 / 32 : ℝ) * (#A : ℝ) ≤ (#A' : ℝ) := by
    have hAn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    have h1 : (31 / 32 : ℝ) ≤ 1 - ε := by linarith
    calc
      (31 / 32 : ℝ) * (#A : ℝ) ≤ (1 - ε) * (#A : ℝ) := mul_le_mul_of_nonneg_right h1 hAn
      _ ≤ (#A' : ℝ) := hsize
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  have hA'ne : A'.Nonempty := by
    have h2r : (2 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA2
    exact card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < (#A' : ℝ)))
  have hA'pos : (0 : ℝ) < (#A' : ℝ) := by exact_mod_cast hA'ne.card_pos
  obtain ⟨Z, hZA, -, hZA'card, hAcov⟩ := ruzsa_covering_direct_add (A := A) (B := A') hA'ne
  have hZA'_le : #Z * #A' ≤ #(A + A) := by
    rw [← hZA'card]
    exact card_le_card (add_subset_add hZA hA'A)
  have hZ34 : 4 * (#Z : ℝ) ≤ 3 * (#A : ℝ) :=
    four_mul_card_le_three_mul hA2 hA'A hZA'_le hsize'
  let Zc := A \ Z
  have hZccard : (#Zc : ℝ) = (#A : ℝ) - (#Z : ℝ) := by
    have hsub : #Zc = #A - #Z := card_sdiff_of_subset hZA
    have hle : #Z ≤ #A := card_le_card hZA
    exact_mod_cast (by omega : (#Zc : ℤ) = #A - #Z)
  have hZc_ge : (#A : ℝ) / 4 ≤ (#Zc : ℝ) := by linarith
  have hMbound : (#Z : ℝ) ^ 2 * (#Zc : ℝ) ^ 2 ≤ M * (#A : ℝ) * (E[Z, Zc] : ℝ) :=
    card_pow_mul_le_disjointAddCommonEnergyRatio disjoint_sdiff_self_right
      (union_sdiff_of_subset hZA)
  let Ω := Zc \ A'
  have hΩsub : Ω ⊆ A \ A' := sdiff_subset_sdiff sdiff_subset Subset.rfl
  have hΩle : (#Ω : ℝ) ≤ ε * (#A : ℝ) := by
    have h1 : (#Ω : ℝ) ≤ (#(A \ A') : ℝ) := by exact_mod_cast card_le_card hΩsub
    have h2 : (#(A \ A') : ℝ) = (#A : ℝ) - (#A' : ℝ) := by
      have hsub : #(A \ A') = #A - #A' := card_sdiff_of_subset hA'A
      have hle : #A' ≤ #A := card_le_card hA'A
      exact_mod_cast (by omega : (#(A \ A') : ℤ) = #A - #A')
    linarith
  have hEcut : E[Z, Zc] ≤ E[Z, A'] + 2 * #Ω * #Z ^ 2 := by
    have h1 := addEnergy_le_addEnergy_sdiff_add_two_mul_card_inter Zc Z Ω
    have hsub : Zc \ Ω ⊆ A' := by
      intro x hx
      rw [mem_sdiff] at hx
      by_contra hxA'
      exact hx.2 (mem_sdiff.2 ⟨hx.1, hxA'⟩)
    have hinter : Zc ∩ Ω = Ω := inter_eq_right.2 sdiff_subset
    have hmono : E[Zc \ Ω, Z] ≤ E[A', Z] := addEnergy_mono_left hsub
    rw [addEnergy_comm Z Zc, addEnergy_comm Z A']
    rw [hinter] at h1
    exact h1.trans (Nat.add_le_add_right hmono _)
  have hEZA' : E[Z, A'] = #Z * #A' := addEnergy_eq_card_mul_of_card_add_eq hZA'card
  have hEupper : (E[Z, Zc] : ℝ) ≤ (#Z : ℝ) * (#A : ℝ) + 2 * ε * (#A : ℝ) * (#Z : ℝ) ^ 2 := by
    have hE1 : (E[Z, Zc] : ℝ) ≤ (E[Z, A'] : ℝ) + 2 * (#Ω : ℝ) * (#Z : ℝ) ^ 2 := by
      exact_mod_cast hEcut
    have hE2 : (E[Z, A'] : ℝ) ≤ (#Z : ℝ) * (#A : ℝ) := by
      rw [hEZA']
      have hA'le : (#A' : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card hA'A
      have hZnn : (0 : ℝ) ≤ (#Z : ℝ) := Nat.cast_nonneg _
      calc
        ((#Z * #A' : ℕ) : ℝ) = (#Z : ℝ) * (#A' : ℝ) := by push_cast; rfl
        _ ≤ (#Z : ℝ) * (#A : ℝ) := mul_le_mul_of_nonneg_left hA'le hZnn
    calc
      (E[Z, Zc] : ℝ) ≤ (E[Z, A'] : ℝ) + 2 * (#Ω : ℝ) * (#Z : ℝ) ^ 2 := hE1
      _ ≤ (#Z : ℝ) * (#A : ℝ) + 2 * (ε * (#A : ℝ)) * (#Z : ℝ) ^ 2 := by gcongr
      _ = (#Z : ℝ) * (#A : ℝ) + 2 * ε * (#A : ℝ) * (#Z : ℝ) ^ 2 := by ring
  have hMε : 2 * M * ε = 1 / 32 := by
    dsimp [ε]
    field_simp
    norm_num
  have hsq_bound : (1 / 16 : ℝ) * (#Z : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤
      M * (#Z : ℝ) * (#A : ℝ) ^ 2 + (1 / 32 : ℝ) * (#Z : ℝ) ^ 2 * (#A : ℝ) ^ 2 := by
    have hZc2 : ((#A : ℝ) / 4) ^ 2 ≤ (#Zc : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hZc_ge 2
    have hZ2nn : (0 : ℝ) ≤ (#Z : ℝ) ^ 2 := by positivity
    calc
      (1 / 16 : ℝ) * (#Z : ℝ) ^ 2 * (#A : ℝ) ^ 2 = (#Z : ℝ) ^ 2 * ((#A : ℝ) / 4) ^ 2 := by ring
      _ ≤ (#Z : ℝ) ^ 2 * (#Zc : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hZc2 hZ2nn
      _ ≤ M * (#A : ℝ) * (E[Z, Zc] : ℝ) := hMbound
      _ ≤ M * (#A : ℝ) * ((#Z : ℝ) * (#A : ℝ) + 2 * ε * (#A : ℝ) * (#Z : ℝ) ^ 2) := by gcongr
      _ = M * (#Z : ℝ) * (#A : ℝ) ^ 2 + (2 * M * ε) * (#Z : ℝ) ^ 2 * (#A : ℝ) ^ 2 := by ring
      _ = M * (#Z : ℝ) * (#A : ℝ) ^ 2 + (1 / 32 : ℝ) * (#Z : ℝ) ^ 2 * (#A : ℝ) ^ 2 := by rw [hMε]
  have hZ_step : (1 / 32 : ℝ) * (#Z : ℝ) ^ 2 ≤ M * (#Z : ℝ) := by
    have hA2pos : (0 : ℝ) < (#A : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hA2pos
    linarith
  have hZle : (#Z : ℝ) ≤ 32 * M := by
    by_cases hZ0 : #Z = 0
    · rw [hZ0, Nat.cast_zero]
      positivity
    · have hZpos : (0 : ℝ) < (#Z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hZ0
      have h1 : (1 / 32 : ℝ) * (#Z : ℝ) ≤ M := by
        refine le_of_mul_le_mul_right ?_ hZpos
        linarith
      linarith
  have hAA_sub : A + A ⊆ (Z + Z) + (2 • A' - 2 • A') := by
    have h1 : A + A ⊆ (Z + (A' - A')) + (Z + (A' - A')) := add_subset_add hAcov hAcov
    refine h1.trans_eq ?_
    rw [two_nsmul, add_add_add_comm]
    congr 1
    ext x
    simp only [mem_add, mem_sub]
    constructor
    · rintro ⟨_, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, _, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, rfl⟩
      exact ⟨a₁ + a₂, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, b₁ + b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩,
        add_sub_add_comm a₁ a₂ b₁ b₂⟩
    · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, _, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, rfl⟩
      exact ⟨a₁ - b₁, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, a₂ - b₂, ⟨a₂, ha₂, b₂, hb₂, rfl⟩,
        (add_sub_add_comm a₁ a₂ b₁ b₂).symm⟩
  have hcard_AA : (#(A + A) : ℝ) ≤ (#Z : ℝ) ^ 2 * (#(2 • A' - 2 • A') : ℝ) := by
    have hnat : #(A + A) ≤ #Z ^ 2 * #(2 • A' - 2 • A') := by
      calc
        #(A + A) ≤ #((Z + Z) + (2 • A' - 2 • A')) := card_le_card hAA_sub
        _ ≤ #(Z + Z) * #(2 • A' - 2 • A') := card_add_le
        _ ≤ (#Z * #Z) * #(2 • A' - 2 • A') := Nat.mul_le_mul_right _ card_add_le
        _ = #Z ^ 2 * #(2 • A' - 2 • A') := by rw [sq]
    exact_mod_cast hnat
  have hPR : (#(2 • A' - 2 • A') : ℝ) ≤ K ^ 4 * (#A' : ℝ) := by
    have hq0 : (#(2 • A' - 2 • A') : ℚ≥0) ≤
        ((#(A' + A') : ℚ≥0) / (#A' : ℚ≥0)) ^ 4 * (#A' : ℚ≥0) := by
      simpa only [show 2 + 2 = 4 by rfl] using
        pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA'ne A' 2 2
    have hq : (#(2 • A' - 2 • A') : ℝ) ≤
        ((#(A' + A') : ℝ) / (#A' : ℝ)) ^ 4 * (#A' : ℝ) := by
      have hcast := NNRat.cast_le (K := ℝ).2 hq0
      simpa only [← NNRat.coe_castHom, map_mul, map_pow, map_div₀, map_natCast] using hcast
    have hdivK : (#(A' + A') : ℝ) / (#A' : ℝ) ≤ K := (div_le_iff₀ hA'pos).2 hK
    have hpow : ((#(A' + A') : ℝ) / (#A' : ℝ)) ^ 4 ≤ K ^ 4 :=
      pow_le_pow_left₀ (by positivity) hdivK 4
    exact hq.trans (mul_le_mul_of_nonneg_right hpow hA'pos.le)
  have hZ2le : (#Z : ℝ) ^ 2 ≤ 1024 * M ^ 2 := by
    calc
      (#Z : ℝ) ^ 2 ≤ (32 * M) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZle 2
      _ = 1024 * M ^ 2 := by ring
  have hA'leA : (#A' : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card hA'A
  calc
    (#(A + A) : ℝ) ≤ (#Z : ℝ) ^ 2 * (#(2 • A' - 2 • A') : ℝ) := hcard_AA
    _ ≤ (1024 * M ^ 2) * (K ^ 4 * (#A' : ℝ)) := by gcongr
    _ ≤ (1024 * M ^ 2) * (K ^ 4 * (#A : ℝ)) := by gcongr
    _ = 1024 * K ^ 4 * M ^ 2 * (#A : ℝ) := by ring

/-- Sharpness check on `ℤ` showing that `#A ≠ 1` is necessary in
`Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst`: taking `A = {0}`, `A' = {0}`, and
`K = 1`, we have `disjointAddCommonEnergyRatio A = 0`, so all subset and doubling hypotheses hold
while `#(A + A) = 1 > C * K ^ 4 * (disjointAddCommonEnergyRatio A) ^ 2 * #A` for every `C : ℝ`. -/
theorem card_add_self_le_of_subset_addConst_singleton_sharpness (C : ℝ) :
    let A : Finset ℤ := {0}
    let A' : Finset ℤ := {0}
    let K : ℝ := 1
    A' ⊆ A ∧ (#(A' + A') : ℝ) ≤ K * (#A' : ℝ) ∧
      (1 - (64 * disjointAddCommonEnergyRatio A)⁻¹) * (#A : ℝ) ≤ (#A' : ℝ) ∧
      C * K ^ 4 * (disjointAddCommonEnergyRatio A) ^ 2 * (#A : ℝ) < (#(A + A) : ℝ) := by
  refine ⟨Subset.rfl, ?_, ?_, ?_⟩
  · norm_num
  · rw [disjointAddCommonEnergyRatio_singleton]
    norm_num
  · rw [disjointAddCommonEnergyRatio_singleton]
    norm_num

private lemma image_range_add_image_range_subset {n : ℕ} (hn : 0 < n) :
    (range n).image (Nat.cast : ℕ → ℤ) + (range n).image (Nat.cast : ℕ → ℤ) ⊆
      (range (2 * n - 1)).image (Nat.cast : ℕ → ℤ) := by
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
  rw [mem_range] at hi hj
  exact mem_image.2 ⟨i + j, mem_range.2 (by omega), by rw [← hab, Nat.cast_add]⟩

/-- Non-vacuous proper-subset witness on `ℤ` for
`Papers.arxiv_2502_20702.card_add_self_le_of_subset_addConst`
using `A = {0, ..., 128}`, `A' = {0, ..., 127}`, and `K = 2`. -/
theorem card_add_self_le_of_subset_addConst_witness_int :
    let A : Finset ℤ := (range 129).image (Nat.cast : ℕ → ℤ)
    let A' : Finset ℤ := (range 128).image (Nat.cast : ℕ → ℤ)
    let K : ℝ := 2
    A' ⊂ A ∧ #A ≠ 1 ∧ (#(A' + A') : ℝ) ≤ K * (#A' : ℝ) ∧
      (1 - (64 * disjointAddCommonEnergyRatio A)⁻¹) * (#A : ℝ) ≤ (#A' : ℝ) ∧
      (#(A + A) : ℝ) ≤ 1024 * K ^ 4 * (disjointAddCommonEnergyRatio A) ^ 2 * (#A : ℝ) := by
  intro A A' K
  have hAcard : #A = 129 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hA'card : #A' = 128 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hA'sub : A' ⊆ A := image_subset_image (range_mono (by norm_num))
  have hA'ssub : A' ⊂ A := Finset.ssubset_iff_subset_ne.2 ⟨hA'sub, fun h ↦ by
    have h128 : (128 : ℤ) ∈ A := mem_image.2 ⟨128, mem_range.2 (by decide), rfl⟩
    rw [← h, mem_image] at h128
    obtain ⟨n, hn, hn128⟩ := h128
    rw [mem_range] at hn
    have hneq : (n : ℤ) = 128 := hn128
    omega⟩
  have hAA_le : #(A + A) ≤ 257 :=
    (card_le_card (image_range_add_image_range_subset (n := 129) (by decide))).trans
      (card_image_le.trans_eq (card_range 257))
  have hA'A'_le : #(A' + A') ≤ 255 :=
    (card_le_card (image_range_add_image_range_subset (n := 128) (by decide))).trans
      (card_image_le.trans_eq (card_range 255))
  have hK : (#(A' + A') : ℝ) ≤ K * (#A' : ℝ) := by
    have h1 : (#(A' + A') : ℝ) ≤ 255 := by exact_mod_cast hA'A'_le
    have h2 : (#A' : ℝ) = 128 := by exact_mod_cast hA'card
    dsimp [K]
    linarith
  have hMlt2 : disjointAddCommonEnergyRatio A < 2 := by
    calc
      disjointAddCommonEnergyRatio A ≤ addCommonEnergyRatio A 2 :=
        disjointAddCommonEnergyRatio_le_two A
      _ ≤ (σ[A] : ℝ) := addCommonEnergyRatio_le_addConst A 2
      _ = (#(A + A) : ℝ) / (#A : ℝ) := cast_addConst A A
      _ ≤ 257 / 129 := by
        rw [show (#A : ℝ) = 129 by exact_mod_cast hAcard]
        gcongr
        exact_mod_cast hAA_le
      _ < 2 := by norm_num
  have hMpos : 0 < disjointAddCommonEnergyRatio A := by
    have hhalf : (1 : ℝ) / 2 ≤ disjointAddCommonEnergyRatio A :=
      half_le_disjointAddCommonEnergyRatio (by rw [hAcard]; omega)
    linarith
  have hinv_gt : (128 : ℝ)⁻¹ < (64 * disjointAddCommonEnergyRatio A)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have hsize : (1 - (64 * disjointAddCommonEnergyRatio A)⁻¹) * (#A : ℝ) ≤ (#A' : ℝ) := by
    have hA_r : (#A : ℝ) = 129 := by exact_mod_cast hAcard
    have hA'_r : (#A' : ℝ) = 128 := by exact_mod_cast hA'card
    rw [hA_r, hA'_r]
    linarith only [hinv_gt]
  have hAne1 : #A ≠ 1 := by rw [hAcard]; omega
  exact ⟨hA'ssub, hAne1, hK, hsize,
    card_add_self_le_of_subset_addConst hAne1 hA'sub hK hsize⟩

end Papers.arxiv_2502_20702
