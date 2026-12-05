module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep R. Murthy, "A note on the triple
   product property for finite groups with abelian normal subgroups of prime index",
   arXiv:2512.16730 (2026-01-09), https://arxiv.org/abs/2512.16730v7.
   Original paper copyright (c) 2025-2026 Sandeep R. Murthy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied.
   See README.md. -/

public import PaperLib.GroupTheory.Finite.TripleProduct.Capacity
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2512_16730.CosetDecomposition

import PaperLib.GroupTheory.Finite.TripleProduct.Conjectures
import Mathlib.GroupTheory.IndexNormal

/-!
# Subgroup TPP Ratio Bounds for Groups with Abelian Normal Subgroups of Prime Index

This module formalizes the prime-index subgroup triple product property (TPP) ratio bound,
its equality characterization, its divisibility and `p`-group specializations, and the resulting
dihedral group subgroup TPP ratio evaluations from Sections 4 and 5 of Sandeep R. Murthy,
*A note on the triple product property for finite groups with abelian normal subgroups of prime
index* (`arXiv:2512.16730v7`), proved under standard Lean axioms:

1. **Prime-index support dichotomy, ambient normality, and coset-counting bounds**: for a normal
   subgroup `H ◁ G` of prime index `H.index = p`, every subgroup `S ≤ G` satisfies
   `H.relIndex S = 1 ∨ H.relIndex S = p`, with `cosetSupport H S = Set.univ` whenever
   `H.relIndex S = p`. When `[IsMulCommutative H]` also holds, `H.relIndex T = p` implies ambient
   normality `(T ⊓ H : Subgroup G).Normal`. For a subgroup TPP triple `(S, T, U)` in a finite
   group `G`:
   - if `H.relIndex S = p`, `H.relIndex T = p`, and `H.relIndex U = 1`, then
     `2 ≤ (restrictionJoin H S T U).index`, `2 * (Nat.card S * Nat.card T * Nat.card U) ≤
     p * Nat.card G`, and strictly `(Nat.card S * Nat.card T * Nat.card U : ℝ) <
     (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * Nat.card G`;
   - if `H.relIndex S = H.relIndex T = H.relIndex U = p`, injecting `Option (C ⊕ C)` (for
     `C = {c : G ⧸ H // c ≠ 1}`) into `H ⧸ restrictionJoin H S T U` yields
     `2 * p - 1 ≤ (restrictionJoin H S T U).index`, `(2 * p - 1) *
     Nat.card (restrictionJoin H S T U) ≤ Nat.card H`, and
     `(2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) ≤ p ^ 2 * Nat.card G`.
2. **Main prime-index subgroup TPP ratio bound and equality characterization**: every finite group
   `G` containing an abelian normal subgroup `H` of prime index `p` satisfies
   `Group.subgroupTppRatio G ≤ p ^ 2 / (2 * p - 1)`. For any achieving subgroup TPP triple
   `(S, T, U)` (and hence whenever `Group.subgroupTppRatio G = p ^ 2 / (2 * p - 1)` is attained),
   `(2 * p - 1) ∣ Nat.card H`, the associated restricted join `restrictionJoin H S T U` is a
   proper subgroup of `H` (`restrictionJoin H S T U < ⊤`) of index
   `(restrictionJoin H S T U).index = 2 * p - 1`, and
   `Nat.card G = p * (2 * p - 1) * Nat.card (restrictionJoin H S T U)` (for an achieving triple
   `(S, T, U)` with `Nat.card S * Nat.card T * Nat.card U = Group.subgroupTppCapacity G`).
3. **Divisibility and `p`-group corollaries**: if `¬ (2 * p - 1) ∣ Nat.card G`, then
   `Group.subgroupTppRatio G ≤ p / 2` (forcing `Group.subgroupTppRatio G = 1` at `p = 2` without
   assuming normality of `H`, and `3 ≤ p` whenever `1 < Group.subgroupTppRatio G`); if `G` is a
   finite `p`-group with an abelian subgroup `H` of prime index `p`, then `H` is automatically
   normal and `Group.subgroupTppRatio G = 1`.
4. **Dihedral group evaluations and exact dichotomy**: in `DihedralGroup n` (`[NeZero n]`), the
   cyclic rotation subgroup `Subgroup.zpowers (DihedralGroup.r 1)` is normal and commutative of
   index `2`, establishing Hedtke–Murthy Conjecture 7.5
   (`Group.subgroupTppRatio (DihedralGroup n) ≤ 4 / 3`) and the exact dichotomy
   `Group.subgroupTppRatio (DihedralGroup n) = if 3 ∣ n then 4 / 3 else 1`.

## Main declarations

- **Normality and coset-counting bounds for prime-index abelian normal subgroups**:
  `Papers.arxiv_2512_16730.relIndex_eq_one_or_prime`,
  `Papers.arxiv_2512_16730.cosetSupport_eq_univ_of_relIndex_eq_prime`,
  `Papers.arxiv_2512_16730.normal_inf_of_relIndex_eq_prime`,
  `Papers.arxiv_2512_16730.two_le_index_restrictionJoin`,
  `Papers.arxiv_2512_16730.two_mul_natCard_triple_le_of_relIndex_one`,
  `Papers.arxiv_2512_16730.natCard_triple_lt_primeIndexBound_of_relIndex_one`,
  `Papers.arxiv_2512_16730.two_mul_sub_one_le_index_restrictionJoin`,
  `Papers.arxiv_2512_16730.mul_natCard_restrictionJoin_le_natCard`,
  `Papers.arxiv_2512_16730.mul_natCard_triple_le_of_relIndex_eq_prime`,
  `Papers.arxiv_2512_16730.mul_natCard_triple_le_prime_sq_mul_natCard`,
  `Papers.arxiv_2512_16730.natCard_triple_le_primeIndexBound`.
- **Main prime-index subgroup TPP ratio bound and equality characterization**:
  `Papers.arxiv_2512_16730.subgroupTppRatio_le_of_isMulCommutative_normal_index_prime`,
  `Papers.arxiv_2512_16730.eq_primeIndexBound_imp_restrictionJoin`,
  `Papers.arxiv_2512_16730.dvd_and_exists_natCard_eq_of_subgroupTppRatio_eq`.
- **Divisibility and `p`-group specializations**:
  `Papers.arxiv_2512_16730.subgroupTppRatio_le_half_prime_of_not_dvd`,
  `Papers.arxiv_2512_16730.subgroupTppRatio_eq_one_of_index_two_of_not_three_dvd`,
  `Papers.arxiv_2512_16730.three_le_of_one_lt_subgroupTppRatio_of_not_dvd`,
  `Papers.arxiv_2512_16730.subgroupTppCapacity_eq_natCard_of_isPGroup_index_prime`,
  `Papers.arxiv_2512_16730.subgroupTppRatio_eq_one_of_isPGroup_index_prime`.
- **Dihedral rotation subgroup properties and exact subgroup TPP ratio dichotomy**:
  `Papers.arxiv_2512_16730.dihedralGroup_index_zpowers_r_one`,
  `Papers.arxiv_2512_16730.dihedralGroup_normal_zpowers_r_one`,
  `Papers.arxiv_2512_16730.subgroupTppRatio_dihedralGroup_le_four_thirds`,
  `Papers.arxiv_2512_16730.subgroupTppRatio_dihedralGroup_eq_one_of_not_three_dvd`,
  `Papers.arxiv_2512_16730.subgroupTppRatio_dihedralGroup_eq_four_thirds_of_three_dvd`,
  `Papers.arxiv_2512_16730.subgroupTppRatio_dihedralGroup`.

## Source correspondence

- `subgroup-tpp-ratio-paper.tex`:
  - Section 4, Theorem 4.1 (`\label{MABQuoPrime}`, L316–356): prime-index subgroup TPP ratio upper
    bound `ρ₀(G) ≤ p ^ 2 / (2 * p - 1)`, ambient normality of `T ∩ H` and `U ∩ H`, two-family
    coset count `2 * p - 1` in `H`, and equality divisibility, properness
    (`restrictionJoin H S T U < ⊤`), index `2 * p - 1`, and order characterization for achieving
    triples.
  - Section 4, Example 4.2 (`\label{DihedralGroupExm}`, L360–388): dihedral group `D_{2n}` with
    `3 ∣ n` achieving `ρ₀(D_{2n}) = 4 / 3` at `p = 2` via `H = ⟨r⟩` of index `2`.
  - Section 4, Corollary 4.3 (L394–402): part (1), `(2 * p - 1) ∤ |G|` implies `ρ₀(G) ≤ p / 2`
    (hence `ρ₀(G) = 1` at `p = 2` and `3 ≤ p` whenever `1 < ρ₀(G)`); part (2), finite `p`-group
    with an abelian subgroup of index `p` satisfies `ρ₀(G) = 1`.
  - Section 5, Concluding Remarks (L406–423): Hedtke–Murthy Conjecture 7.5 (`ρ₀(D_{2n}) ≤ 4 / 3`),
    triviality `ρ₀(D_{2n}) = 1` when `3 ∤ n`, and exact dichotomy on `DihedralGroup n`.
-/

public section

/-! ### 1. Normality and Coset-Counting Bounds for Prime-Index Abelian Normal Subgroups -/

namespace Papers.arxiv_2512_16730

open PaperLib

section PrimeIndexSupport

open Subgroup

variable {G : Type*} [Group G]

/-- If `H ◁ G` has prime index `H.index = p`, then for every subgroup `S ≤ G` the relative index
`H.relIndex S` (`|S : S ∩ H|`) equals either `1` or `p`. -/
theorem relIndex_eq_one_or_prime (H : Subgroup G) [H.Normal] {p : ℕ} (hp : p.Prime)
    (hidx : H.index = p) (S : Subgroup G) :
    H.relIndex S = 1 ∨ H.relIndex S = p := by
  have hdvd : Nat.card (cosetSupportSubgroup H S) ∣ Nat.card (G ⧸ H) :=
    card_subgroup_dvd_card (cosetSupportSubgroup H S)
  rw [natCard_cosetSupportSubgroup H S, ← H.index_eq_card, hidx] at hdvd
  exact hp.eq_one_or_self_of_dvd (H.relIndex S) hdvd

/-- If `H ◁ G` has prime index `H.index = p` and `S ≤ G` satisfies `H.relIndex S = p`, then `S` is
supported on all left cosets of `H` in `G` (`cosetSupport H S = Set.univ`). -/
theorem cosetSupport_eq_univ_of_relIndex_eq_prime (H : Subgroup G) [H.Normal] {p : ℕ}
    (hp : p.Prime) (hidx : H.index = p) {S : Subgroup G} (hrel : H.relIndex S = p) :
    cosetSupport H (S : Set G) = Set.univ := by
  have hmul :
      (cosetSupportSubgroup H S).index * Nat.card (cosetSupportSubgroup H S) =
        Nat.card (G ⧸ H) :=
    (cosetSupportSubgroup H S).index_mul_card
  rw [natCard_cosetSupportSubgroup H S, hrel, ← H.index_eq_card, hidx] at hmul
  have hidx1 : (cosetSupportSubgroup H S).index = 1 :=
    Nat.mul_right_cancel hp.pos (hmul.trans (one_mul p).symm)
  have htop : cosetSupportSubgroup H S = ⊤ := index_eq_one.mp hidx1
  rw [← coe_cosetSupportSubgroup H S, htop, coe_top]

/-- If `H ◁ G` is an abelian normal subgroup of prime index `H.index = p` and `T ≤ G` satisfies
`H.relIndex T = p`, then the intersection `T ⊓ H` is normal in `G`. -/
theorem normal_inf_of_relIndex_eq_prime (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p) {T : Subgroup G} (hrel : H.relIndex T = p) :
    (T ⊓ H : Subgroup G).Normal := by
  have hsup_idx : (T ⊔ H).index = 1 := by
    have hmul : H.relIndex (T ⊔ H) * (T ⊔ H).index = H.index := relIndex_mul_index le_sup_right
    rw [relIndex_sup_right, hrel, hidx] at hmul
    exact Nat.mul_left_cancel hp.pos (hmul.trans (mul_one p).symm)
  have hsup_top : T ⊔ H = ⊤ := index_eq_one.mp hsup_idx
  have hT_norm : T ≤ normalizer ((T ⊓ H : Subgroup G) : Set G) := by
    intro t ht
    rw [mem_normalizer_iff]
    intro x
    simp only [mem_inf]
    refine ⟨fun ⟨hxT, hxH⟩ ↦ ⟨T.mul_mem (T.mul_mem ht hxT) (T.inv_mem ht),
      Subgroup.Normal.conj_mem x hxH t⟩, fun ⟨hconjT, hconjH⟩ ↦ ?_⟩
    have hx_eq : t⁻¹ * (t * x * t⁻¹) * (t⁻¹)⁻¹ = x := by simp [mul_assoc]
    refine ⟨?_, ?_⟩
    · have hmem := T.mul_mem (T.mul_mem (T.inv_mem ht) hconjT) ht
      simpa [mul_assoc] using hmem
    · rw [← hx_eq]
      exact Subgroup.Normal.conj_mem (t * x * t⁻¹) hconjH t⁻¹
  have hH_norm : H ≤ normalizer ((T ⊓ H : Subgroup G) : Set G) := by
    intro h hh
    rw [mem_normalizer_iff]
    intro x
    simp only [mem_inf]
    constructor
    · rintro ⟨hxT, hxH⟩
      have hcomm : h * x = x * h :=
        congr_arg Subtype.val (mul_comm' (⟨h, hh⟩ : H) ⟨x, hxH⟩)
      have hconj : h * x * h⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
      rw [hconj]
      exact ⟨hxT, hxH⟩
    · rintro ⟨hconjT, hconjH⟩
      have hxH : x ∈ H := by
        have hmem := H.mul_mem (H.mul_mem (H.inv_mem hh) hconjH) hh
        simpa [mul_assoc] using hmem
      have hcomm : h * x = x * h :=
        congr_arg Subtype.val (mul_comm' (⟨h, hh⟩ : H) ⟨x, hxH⟩)
      have hconj : h * x * h⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
      rw [hconj] at hconjT
      exact ⟨hconjT, hxH⟩
  have hnorm_top : normalizer ((T ⊓ H : Subgroup G) : Set G) = ⊤ :=
    top_le_iff.mp (hsup_top ▸ sup_le hT_norm hH_norm)
  exact normalizer_eq_top_iff.mp hnorm_top

private lemma natCard_triple_eq_relIndex_mul_restrictionJoin {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [IsMulCommutative H] :
    Nat.card S * Nat.card T * Nat.card U =
      H.relIndex S * H.relIndex T * H.relIndex U * Nat.card (restrictionJoin H S T U) := by
  have hcard : ∀ K : Subgroup G, Nat.card K = H.relIndex K * Nat.card (K ⊓ H : Subgroup G) :=
    fun K ↦ by
      rw [natCard_eq_natCard_cosetSupport_mul_natCard_inf H K, natCard_cosetSupport_eq_relIndex H]
  rw [hcard S, hcard T, hcard U, natCard_restrictionJoin h H]
  ring

end PrimeIndexSupport

section FinitePrimeIndexBounds

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- In a finite group `G` with an abelian normal subgroup `H` of prime index `p`, if `(S, T, U)` is
a subgroup TPP triple with `H.relIndex S = p` and `H.relIndex T = p`, then
`2 ≤ (restrictionJoin H S T U).index`. -/
theorem two_le_index_restrictionJoin {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (hS : H.relIndex S = p) (hT : H.relIndex T = p) :
    2 ≤ (restrictionJoin H S T U).index := by
  have hcardQ : 1 < Nat.card (G ⧸ H) := by
    rw [← H.index_eq_card, hidx]
    exact hp.one_lt
  have hexists : ∃ c : G ⧸ H, c ≠ 1 := by
    by_contra! hall_one
    have : Subsingleton (G ⧸ H) := ⟨fun a b ↦ (hall_one a).trans (hall_one b).symm⟩
    exact hcardQ.ne' Nat.card_unique
  rcases hexists with ⟨c, hc1⟩
  have hS_univ : cosetSupport H (S : Set G) = Set.univ :=
    cosetSupport_eq_univ_of_relIndex_eq_prime H hp hidx hS
  have hT_univ : cosetSupport H (T : Set G) = Set.univ :=
    cosetSupport_eq_univ_of_relIndex_eq_prime H hp hidx hT
  have hc : c ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G) := by
    rw [hS_univ, hT_univ]
    exact ⟨trivial, trivial⟩
  have hne : leftCosetOfSupport H U hc ≠ 1 := leftCosetOfSupport_ne_one h hc hc1
  let f : Bool → H ⧸ restrictionJoin H S T U := fun b ↦
    if b then leftCosetOfSupport H U hc else 1
  have hf : Function.Injective f := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hne hb.symm)
    · exact False.elim (hne hb)
    · rfl
  have hbool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [index_eq_card, ← hbool]
  exact Nat.card_le_card_of_injective f hf

/-- Two-support subgroup TPP size bound: if `H ◁ G` is abelian of prime index `p` and `(S, T, U)` is
a subgroup TPP triple with `H.relIndex S = p`, `H.relIndex T = p`, and `H.relIndex U = 1`, then
`2 * (Nat.card S * Nat.card T * Nat.card U) ≤ p * Nat.card G`. -/
theorem two_mul_natCard_triple_le_of_relIndex_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (hS : H.relIndex S = p) (hT : H.relIndex T = p) (hU : H.relIndex U = 1) :
    2 * (Nat.card S * Nat.card T * Nat.card U) ≤ p * Nat.card G := by
  have hidx2 : 2 ≤ (restrictionJoin H S T U).index :=
    two_le_index_restrictionJoin h H hp hidx hS hT
  have hH : 2 * Nat.card (restrictionJoin H S T U) ≤ Nat.card H := by
    calc 2 * Nat.card (restrictionJoin H S T U)
        ≤ (restrictionJoin H S T U).index * Nat.card (restrictionJoin H S T U) :=
          Nat.mul_le_mul_right _ hidx2
      _ = Nat.card H := (restrictionJoin H S T U).index_mul_card
  have htriple :
      Nat.card S * Nat.card T * Nat.card U = p ^ 2 * Nat.card (restrictionJoin H S T U) := by
    rw [natCard_triple_eq_relIndex_mul_restrictionJoin h H, hS, hT, hU]
    ring
  have hG : p * Nat.card H = Nat.card G := by
    rw [← hidx]
    exact H.index_mul_card
  calc 2 * (Nat.card S * Nat.card T * Nat.card U)
      = p ^ 2 * (2 * Nat.card (restrictionJoin H S T U)) := by
        rw [htriple]
        ring
    _ ≤ p ^ 2 * Nat.card H := Nat.mul_le_mul_left (p ^ 2) hH
    _ = p * (p * Nat.card H) := by ring
    _ = p * Nat.card G := by rw [hG]

private lemma two_mul_le_implies_lt_primeIndexBound {p X N : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hle : 2 * X ≤ p * N) :
    (X : ℝ) < (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * (N : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
  have hle_real : 2 * (X : ℝ) ≤ (p : ℝ) * (N : ℝ) := by exact_mod_cast hle
  have hhalf : (X : ℝ) ≤ (p : ℝ) / 2 * (N : ℝ) := by linarith
  have hfrac_lt : (p : ℝ) / 2 < (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
    nlinarith
  exact hhalf.trans_lt (mul_lt_mul_of_pos_right hfrac_lt hN_pos)

/-- Two-support strict subgroup TPP ratio inequality: when `H.relIndex S = p`, `H.relIndex T = p`,
and `H.relIndex U = 1` for an abelian normal subgroup `H ◁ G` of prime index `p` in a finite group
`G`, `(Nat.card S * Nat.card T * Nat.card U : ℝ)` is strictly smaller than
`(p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * Nat.card G`. -/
theorem natCard_triple_lt_primeIndexBound_of_relIndex_one {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (hS : H.relIndex S = p) (hT : H.relIndex T = p) (hU : H.relIndex U = 1) :
    (Nat.card S * Nat.card T * Nat.card U : ℝ) <
      (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * (Nat.card G : ℝ) := by
  simpa only [Nat.cast_mul] using two_mul_le_implies_lt_primeIndexBound hp Nat.card_pos
    (two_mul_natCard_triple_le_of_relIndex_one h H hp hidx hS hT hU)

private lemma two_mul_natCard_triple_le_of_not_all_prime {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (hnot : ¬ (H.relIndex S = p ∧ H.relIndex T = p ∧ H.relIndex U = p)) :
    2 * (Nat.card S * Nat.card T * Nat.card U) ≤ p * Nat.card G := by
  have le_natCard_of_two_one :
      H.relIndex S * H.relIndex T * H.relIndex U ≤ p →
        2 * (Nat.card S * Nat.card T * Nat.card U) ≤ p * Nat.card G := by
    intro hprod
    have hleG : Nat.card S * Nat.card T * Nat.card U ≤ Nat.card G := by
      calc Nat.card S * Nat.card T * Nat.card U
          ≤ H.relIndex S * H.relIndex T * H.relIndex U * Nat.card H :=
            natCard_triple_mul_le_relIndex_mul_natCard h H
        _ ≤ p * Nat.card H := Nat.mul_le_mul_right _ hprod
        _ = H.index * Nat.card H := by rw [hidx]
        _ = Nat.card G := H.index_mul_card
    calc 2 * (Nat.card S * Nat.card T * Nat.card U)
        ≤ 2 * Nat.card G := Nat.mul_le_mul_left 2 hleG
      _ ≤ p * Nat.card G := Nat.mul_le_mul_right (Nat.card G) hp.two_le
  rcases relIndex_eq_one_or_prime H hp hidx S with hS1 | hSp <;>
    rcases relIndex_eq_one_or_prime H hp hidx T with hT1 | hTp <;>
    rcases relIndex_eq_one_or_prime H hp hidx U with hU1 | hUp
  · exact le_natCard_of_two_one (by rw [hS1, hT1, hU1]; exact hp.one_lt.le)
  · exact le_natCard_of_two_one (by rw [hS1, hT1, hUp]; simp)
  · exact le_natCard_of_two_one (by rw [hS1, hTp, hU1]; simp)
  · have hrot := two_mul_natCard_triple_le_of_relIndex_one (h.rotate) H hp hidx hTp hUp hS1
    linarith
  · exact le_natCard_of_two_one (by rw [hSp, hT1, hU1]; simp)
  · have hswap := two_mul_natCard_triple_le_of_relIndex_one (h.swap_mid_right) H hp hidx hSp hUp hT1
    linarith
  · exact two_mul_natCard_triple_le_of_relIndex_one h H hp hidx hSp hTp hU1
  · exact False.elim (hnot ⟨hSp, hTp, hUp⟩)

private noncomputable def optionSubtypeNeOneEquiv (Q : Type*) [One Q] :
    Option { c : Q // c ≠ 1 } ≃ Q := by
  classical
  refine
    { toFun := fun o ↦ match o with | none => 1 | some c => c.1
      invFun := fun q ↦ if hq : q = 1 then none else some ⟨q, hq⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (_ | ⟨c, hc⟩)
    · simp
    · simp [hc]
  · intro q
    by_cases hq : q = 1 <;> simp [hq]

/-- Three-support coset-index bound: in a finite group `G` with an abelian normal subgroup `H` of
prime index `p`, if `(S, T, U)` is a subgroup TPP triple with
`H.relIndex S = H.relIndex T = H.relIndex U = p`, then
`2 * p - 1 ≤ (restrictionJoin H S T U).index`. -/
theorem two_mul_sub_one_le_index_restrictionJoin {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (hS : H.relIndex S = p) (hT : H.relIndex T = p) (hU : H.relIndex U = p) :
    2 * p - 1 ≤ (restrictionJoin H S T U).index := by
  have : (T ⊓ H : Subgroup G).Normal := normal_inf_of_relIndex_eq_prime H hp hidx hT
  have : (U ⊓ H : Subgroup G).Normal := normal_inf_of_relIndex_eq_prime H hp hidx hU
  have hS_univ : cosetSupport H (S : Set G) = Set.univ :=
    cosetSupport_eq_univ_of_relIndex_eq_prime H hp hidx hS
  have hT_univ : cosetSupport H (T : Set G) = Set.univ :=
    cosetSupport_eq_univ_of_relIndex_eq_prime H hp hidx hT
  have hU_univ : cosetSupport H (U : Set G) = Set.univ :=
    cosetSupport_eq_univ_of_relIndex_eq_prime H hp hidx hU
  let C := { c : G ⧸ H // c ≠ 1 }
  have hcST : ∀ c : C, c.1 ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (T : Set G) := fun _ ↦ by
    rw [hS_univ, hT_univ]
    exact ⟨trivial, trivial⟩
  have hcSU : ∀ c : C, c.1 ∈ cosetSupport H (S : Set G) ∩ cosetSupport H (U : Set G) := fun _ ↦ by
    rw [hS_univ, hU_univ]
    exact ⟨trivial, trivial⟩
  let e := Subgroup.quotientEquivOfEq (restrictionJoin_swap_mid_right H S T U)
  let φ : Option (C ⊕ C) → H ⧸ restrictionJoin H S T U := fun x ↦
    match x with
    | none => 1
    | some (Sum.inl c) => leftCosetOfSupport H U (hcST c)
    | some (Sum.inr c) => e (leftCosetOfSupport H T (hcSU c))
  have hφ : Function.Injective φ := by
    intro x y hxy
    rcases x with (_ | (c₁ | c₁)) <;> rcases y with (_ | (c₂ | c₂))
    · rfl
    · exact False.elim (leftCosetOfSupport_ne_one h (hcST c₂) c₂.2 hxy.symm)
    · have he1 : e 1 = 1 := rfl
      have h1 : leftCosetOfSupport H T (hcSU c₂) = 1 := e.injective (hxy.symm.trans he1.symm)
      exact False.elim (leftCosetOfSupport_ne_one (h.swap_mid_right) (hcSU c₂) c₂.2 h1)
    · exact False.elim (leftCosetOfSupport_ne_one h (hcST c₁) c₁.2 hxy)
    · by_contra hne
      have hc_ne : c₁.1 ≠ c₂.1 := fun hval ↦ hne (congr_arg some (congr_arg Sum.inl
        (Subtype.ext hval)))
      exact leftCosetOfSupport_ne_of_ne h (hcST c₁) (hcST c₂) hc_ne hxy
    · exact False.elim
        (leftCosetOfSupport_ne_quotientEquivOfEq_of_ne_one h (hcST c₁) (hcSU c₂) (Or.inl c₁.2) hxy)
    · have he1 : e 1 = 1 := rfl
      have h1 : leftCosetOfSupport H T (hcSU c₁) = 1 := e.injective (hxy.trans he1.symm)
      exact False.elim (leftCosetOfSupport_ne_one (h.swap_mid_right) (hcSU c₁) c₁.2 h1)
    · exact False.elim
        (leftCosetOfSupport_ne_quotientEquivOfEq_of_ne_one h (hcST c₂) (hcSU c₁) (Or.inl c₂.2)
          hxy.symm)
    · by_contra hne
      have hc_ne : c₁.1 ≠ c₂.1 := fun hval ↦ hne (congr_arg some (congr_arg Sum.inr
        (Subtype.ext hval)))
      exact leftCosetOfSupport_ne_of_ne (h.swap_mid_right) (hcSU c₁) (hcSU c₂) hc_ne
        (e.injective hxy)
  have hcardC_succ : Nat.card C + 1 = p := by
    calc Nat.card C + 1
        = Nat.card C + Nat.card Unit := by rw [Nat.card_unique (α := Unit)]
      _ = Nat.card (C ⊕ Unit) := Nat.card_sum.symm
      _ = Nat.card (Option C) := (Nat.card_congr (Equiv.optionEquivSumPUnit C)).symm
      _ = Nat.card (G ⧸ H) := Nat.card_congr (optionSubtypeNeOneEquiv (G ⧸ H))
      _ = H.index := H.index_eq_card.symm
      _ = p := hidx
  have hcardDom : Nat.card (Option (C ⊕ C)) = 2 * p - 1 := by
    have hsum : Nat.card (Option (C ⊕ C)) = Nat.card C + Nat.card C + 1 := by
      calc Nat.card (Option (C ⊕ C))
          = Nat.card ((C ⊕ C) ⊕ Unit) := Nat.card_congr (Equiv.optionEquivSumPUnit (C ⊕ C))
        _ = Nat.card (C ⊕ C) + Nat.card Unit := Nat.card_sum
        _ = Nat.card C + Nat.card C + 1 := by rw [Nat.card_sum, Nat.card_unique (α := Unit)]
    have hp2 : 2 ≤ p := hp.two_le
    omega
  rw [index_eq_card, ← hcardDom]
  exact Nat.card_le_card_of_injective φ hφ

/-- Three-support restricted-join cardinality bound: when
`H.relIndex S = H.relIndex T = H.relIndex U = p` for an abelian normal subgroup `H ◁ G` of prime
index `p` in a finite group `G`, `(2 * p - 1) * Nat.card (restrictionJoin H S T U) ≤ Nat.card H`. -/
theorem mul_natCard_restrictionJoin_le_natCard {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (hS : H.relIndex S = p) (hT : H.relIndex T = p) (hU : H.relIndex U = p) :
    (2 * p - 1) * Nat.card (restrictionJoin H S T U) ≤ Nat.card H := by
  calc (2 * p - 1) * Nat.card (restrictionJoin H S T U)
      ≤ (restrictionJoin H S T U).index * Nat.card (restrictionJoin H S T U) :=
        Nat.mul_le_mul_right _ (two_mul_sub_one_le_index_restrictionJoin h H hp hidx hS hT hU)
    _ = Nat.card H := (restrictionJoin H S T U).index_mul_card

/-- Three-support subgroup TPP size bound: when `H.relIndex S = H.relIndex T = H.relIndex U = p` for
an abelian normal subgroup `H ◁ G` of prime index `p` in a finite group `G`,
`(2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) ≤ p ^ 2 * Nat.card G`. -/
theorem mul_natCard_triple_le_of_relIndex_eq_prime {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (hS : H.relIndex S = p) (hT : H.relIndex T = p) (hU : H.relIndex U = p) :
    (2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) ≤ p ^ 2 * Nat.card G := by
  have htriple :
      Nat.card S * Nat.card T * Nat.card U = p ^ 3 * Nat.card (restrictionJoin H S T U) := by
    rw [natCard_triple_eq_relIndex_mul_restrictionJoin h H, hS, hT, hU]
    ring
  have hH := mul_natCard_restrictionJoin_le_natCard h H hp hidx hS hT hU
  have hG : p * Nat.card H = Nat.card G := by
    rw [← hidx]
    exact H.index_mul_card
  calc (2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U)
      = p ^ 3 * ((2 * p - 1) * Nat.card (restrictionJoin H S T U)) := by
        rw [htriple]
        ring
    _ ≤ p ^ 3 * Nat.card H := Nat.mul_le_mul_left (p ^ 3) hH
    _ = p ^ 2 * (p * Nat.card H) := by ring
    _ = p ^ 2 * Nat.card G := by rw [hG]

/-- In any finite group `G` containing an abelian normal subgroup `H` of prime index `p`, every
subgroup TPP triple `(S, T, U)` satisfies
`(2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) ≤ p ^ 2 * Nat.card G`. -/
theorem mul_natCard_triple_le_prime_sq_mul_natCard {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p) :
    (2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) ≤ p ^ 2 * Nat.card G := by
  by_cases hall : H.relIndex S = p ∧ H.relIndex T = p ∧ H.relIndex U = p
  · exact mul_natCard_triple_le_of_relIndex_eq_prime h H hp hidx hall.1 hall.2.1 hall.2.2
  · have htwo := two_mul_natCard_triple_le_of_not_all_prime h H hp hidx hall
    have hmul :
        2 * ((2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U)) ≤
          2 * (p ^ 2 * Nat.card G) := by
      calc 2 * ((2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U))
          = (2 * p - 1) * (2 * (Nat.card S * Nat.card T * Nat.card U)) := by ring
        _ ≤ (2 * p - 1) * (p * Nat.card G) := Nat.mul_le_mul_left _ htwo
        _ ≤ (2 * p) * (p * Nat.card G) := Nat.mul_le_mul_right _ (Nat.sub_le (2 * p) 1)
        _ = 2 * (p ^ 2 * Nat.card G) := by ring
    exact Nat.le_of_mul_le_mul_left hmul Nat.zero_lt_two

/-- Real-valued per-triple bound: in any finite group `G` containing an abelian normal subgroup `H`
of prime index `p`, every subgroup TPP triple `(S, T, U)` satisfies
`(Nat.card S * Nat.card T * Nat.card U : ℝ) ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * Nat.card G`. -/
theorem natCard_triple_le_primeIndexBound {S T U : Subgroup G}
    (h : Subgroup.IsTripleProduct S T U) (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p) :
    (Nat.card S * Nat.card T * Nat.card U : ℝ) ≤
      (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * (Nat.card G : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1le : 1 ≤ 2 * p := by omega
  have hden_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by
    have hp2_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hnat := mul_natCard_triple_le_prime_sq_mul_natCard h H hp hidx
  have hcast :
      (((2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) : ℕ) : ℝ) ≤
        ((p ^ 2 * Nat.card G : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_sub h1le] at hcast
  push_cast at hcast
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]
  exact hcast

end FinitePrimeIndexBounds

/-! ### 2. Main Subgroup TPP Ratio Bound and Equality Characterization -/

section MainTheorem

open Group

/-- **Murthy's Prime-Index Subgroup TPP Ratio Bound**: if a finite group `G` contains an abelian
normal subgroup `H` of prime index `p`, then
`Group.subgroupTppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1)`. -/
theorem subgroupTppRatio_le_of_isMulCommutative_normal_index_prime
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p) :
    Group.subgroupTppRatio G ≤ (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) := by
  rw [subgroupTppRatio_le_iff]
  rcases exists_isTripleProduct_natCard_eq_subgroupTppCapacity G with ⟨S, T, U, hSTU, hcap⟩
  rw [← hcap]
  simpa only [Nat.cast_mul] using natCard_triple_le_primeIndexBound hSTU H hp hidx

/-- **Per-Triple Equality Characterization for the Prime-Index Subgroup TPP Ratio Bound**: if
`(S, T, U)` is a subgroup TPP triple in a finite group `G` with an abelian normal subgroup `H` of
prime index `p` achieving `(Nat.card S * Nat.card T * Nat.card U : ℝ) =
(p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * (Nat.card G : ℝ)`, then `(2 * p - 1) ∣ Nat.card H`,
`restrictionJoin H S T U < ⊤`, `(restrictionJoin H S T U).index = 2 * p - 1`, and
`Nat.card G = p * (2 * p - 1) * Nat.card (restrictionJoin H S T U)`. -/
theorem eq_primeIndexBound_imp_restrictionJoin
    {G : Type*} [Group G] [Finite G] {S T U : Subgroup G}
    (hSTU : Subgroup.IsTripleProduct S T U)
    (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (heq : (Nat.card S * Nat.card T * Nat.card U : ℝ) =
      (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * (Nat.card G : ℝ)) :
    (2 * p - 1) ∣ Nat.card H ∧
      restrictionJoin H S T U < ⊤ ∧
      (restrictionJoin H S T U).index = 2 * p - 1 ∧
      Nat.card G = p * (2 * p - 1) * Nat.card (restrictionJoin H S T U) := by
  have hall : H.relIndex S = p ∧ H.relIndex T = p ∧ H.relIndex U = p := by
    by_contra hnot
    have htwo := two_mul_natCard_triple_le_of_not_all_prime hSTU H hp hidx hnot
    have hlt := two_mul_le_implies_lt_primeIndexBound hp Nat.card_pos htwo
    rw [Nat.cast_mul, Nat.cast_mul] at hlt
    exact hlt.ne heq
  have hp2 : 2 ≤ p := hp.two_le
  have h1le : 1 ≤ 2 * p := by omega
  have hden_ne : (2 * (p : ℝ) - 1) ≠ 0 := by
    have hp2_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hmul_real :
      (((2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) : ℕ) : ℝ) =
        ((p ^ 2 * Nat.card G : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub h1le]
    push_cast
    calc (2 * (p : ℝ) - 1) * ((Nat.card S : ℝ) * (Nat.card T : ℝ) * (Nat.card U : ℝ))
        = (2 * (p : ℝ) - 1) * ((p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * (Nat.card G : ℝ)) := by
          rw [heq]
      _ = (p : ℝ) ^ 2 * (Nat.card G : ℝ) := by
          rw [← mul_assoc, mul_div_cancel₀ _ hden_ne]
  have hmul_nat : (2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) = p ^ 2 * Nat.card G :=
    Nat.cast_inj.mp hmul_real
  let m : ℕ := Nat.card (restrictionJoin H S T U)
  have hm_pos : 0 < m := Nat.card_pos
  have htriple : Nat.card S * Nat.card T * Nat.card U = p ^ 3 * m := by
    rw [natCard_triple_eq_relIndex_mul_restrictionJoin hSTU H,
      hall.1, hall.2.1, hall.2.2]
    ring
  have hG : Nat.card G = p * Nat.card H := by
    rw [← hidx]
    exact H.index_mul_card.symm
  have hp3_eq : p ^ 3 * ((2 * p - 1) * m) = p ^ 3 * Nat.card H := by
    calc p ^ 3 * ((2 * p - 1) * m)
        = (2 * p - 1) * (p ^ 3 * m) := by ring
      _ = (2 * p - 1) * (Nat.card S * Nat.card T * Nat.card U) := by rw [← htriple]
      _ = p ^ 2 * Nat.card G := hmul_nat
      _ = p ^ 2 * (p * Nat.card H) := by rw [hG]
      _ = p ^ 3 * Nat.card H := by ring
  have hH_eq : (2 * p - 1) * m = Nat.card H :=
    Nat.mul_left_cancel (pow_pos hp.pos 3) hp3_eq
  have hK_idx : (restrictionJoin H S T U).index = 2 * p - 1 :=
    Nat.mul_right_cancel hm_pos ((restrictionJoin H S T U).index_mul_card.trans hH_eq.symm)
  have hK_lt : restrictionJoin H S T U < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, Subgroup.index_top] at hK_idx
    omega
  refine ⟨⟨m, hH_eq.symm⟩, hK_lt, hK_idx, ?_⟩
  rw [hG, ← hH_eq, mul_assoc]

/-- **Equality Characterization for the Prime-Index Subgroup TPP Ratio Bound**: if a finite group
`G` with an abelian normal subgroup `H` of prime index `p` attains
`Group.subgroupTppRatio G = (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1)`, then `(2 * p - 1) ∣ Nat.card H` and
there exists an achieving subgroup TPP triple `(S, T, U)` of `G` with
`Nat.card S * Nat.card T * Nat.card U = Group.subgroupTppCapacity G`,
`restrictionJoin H S T U < ⊤`, `(restrictionJoin H S T U).index = 2 * p - 1`, and
`Nat.card G = p * (2 * p - 1) * Nat.card (restrictionJoin H S T U)`. -/
theorem dvd_and_exists_natCard_eq_of_subgroupTppRatio_eq
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p)
    (heq : Group.subgroupTppRatio G = (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1)) :
    (2 * p - 1) ∣ Nat.card H ∧
      ∃ S T U : Subgroup G,
        Subgroup.IsTripleProduct S T U ∧
        Nat.card S * Nat.card T * Nat.card U = Group.subgroupTppCapacity G ∧
        restrictionJoin H S T U < ⊤ ∧
        (restrictionJoin H S T U).index = 2 * p - 1 ∧
        Nat.card G = p * (2 * p - 1) * Nat.card (restrictionJoin H S T U) := by
  rcases exists_isTripleProduct_natCard_eq_subgroupTppCapacity G with ⟨S, T, U, hSTU, hcap⟩
  have hcap_real :
      (Nat.card S * Nat.card T * Nat.card U : ℝ) =
        (p : ℝ) ^ 2 / (2 * (p : ℝ) - 1) * (Nat.card G : ℝ) := by
    have hr := subgroupTppRatio_eq_iff.mp heq
    rw [← hcap] at hr
    simpa only [Nat.cast_mul] using hr
  rcases eq_primeIndexBound_imp_restrictionJoin hSTU H hp hidx hcap_real with
    ⟨hdvd, hK_lt, hK_idx, hG⟩
  exact ⟨hdvd, S, T, U, hSTU, hcap, hK_lt, hK_idx, hG⟩

end MainTheorem

/-! ### 3. Divisibility and `p`-Group Corollaries -/

section Corollaries

open Group

/-- If a finite group `G` contains an abelian normal subgroup `H` of prime index `p` and
`¬ (2 * p - 1) ∣ Nat.card G`, then `Group.subgroupTppRatio G ≤ (p : ℝ) / 2`. -/
theorem subgroupTppRatio_le_half_prime_of_not_dvd
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p) (hndvd : ¬ (2 * p - 1) ∣ Nat.card G) :
    Group.subgroupTppRatio G ≤ (p : ℝ) / 2 := by
  rw [subgroupTppRatio_le_iff]
  rcases exists_isTripleProduct_natCard_eq_subgroupTppCapacity G with ⟨S, T, U, hSTU, hcap⟩
  suffices hnat : 2 * (Nat.card S * Nat.card T * Nat.card U) ≤ p * Nat.card G by
    have hreal : 2 * (subgroupTppCapacity G : ℝ) ≤ (p : ℝ) * (Nat.card G : ℝ) := by
      rw [← hcap]
      exact_mod_cast hnat
    linarith
  by_cases hall : H.relIndex S = p ∧ H.relIndex T = p ∧ H.relIndex U = p
  · let K : Subgroup H := restrictionJoin H S T U
    have hK_le : 2 * p - 1 ≤ K.index :=
      two_mul_sub_one_le_index_restrictionJoin hSTU H hp hidx hall.1 hall.2.1 hall.2.2
    have hK_dvd_G : K.index ∣ Nat.card G :=
      dvd_trans K.index_dvd_card (Subgroup.card_subgroup_dvd_card H)
    have hK_ne : K.index ≠ 2 * p - 1 := fun heq ↦ hndvd (heq ▸ hK_dvd_G)
    have hK_ge : 2 * p ≤ K.index := by omega
    have hH_le : 2 * p * Nat.card K ≤ Nat.card H := by
      calc 2 * p * Nat.card K
          ≤ K.index * Nat.card K := Nat.mul_le_mul_right _ hK_ge
        _ = Nat.card H := K.index_mul_card
    have htriple : Nat.card S * Nat.card T * Nat.card U = p ^ 3 * Nat.card K := by
      rw [natCard_triple_eq_relIndex_mul_restrictionJoin hSTU H,
        hall.1, hall.2.1, hall.2.2]
      ring
    have hG : p * Nat.card H = Nat.card G := by
      rw [← hidx]
      exact H.index_mul_card
    calc 2 * (Nat.card S * Nat.card T * Nat.card U)
        = p ^ 2 * (2 * p * Nat.card K) := by
          rw [htriple]
          ring
      _ ≤ p ^ 2 * Nat.card H := Nat.mul_le_mul_left (p ^ 2) hH_le
      _ = p * (p * Nat.card H) := by ring
      _ = p * Nat.card G := by rw [hG]
  · exact two_mul_natCard_triple_le_of_not_all_prime hSTU H hp hidx hall

/-- If a finite group `G` contains an abelian subgroup `H` of index `2` and `¬ 3 ∣ Nat.card G`,
then `Group.subgroupTppRatio G = 1`. -/
theorem subgroupTppRatio_eq_one_of_index_two_of_not_three_dvd
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [IsMulCommutative H]
    (hidx : H.index = 2) (hndvd : ¬ 3 ∣ Nat.card G) :
    Group.subgroupTppRatio G = 1 := by
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hle := subgroupTppRatio_le_half_prime_of_not_dvd H Nat.prime_two hidx hndvd
  norm_num at hle
  exact le_antisymm hle (one_le_subgroupTppRatio G)

/-- If a finite group `G` contains an abelian normal subgroup `H` of prime index `p` with
`¬ (2 * p - 1) ∣ Nat.card G` and `1 < Group.subgroupTppRatio G`, then `3 ≤ p`. -/
theorem three_le_of_one_lt_subgroupTppRatio_of_not_dvd
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {p : ℕ} (hp : p.Prime) (hidx : H.index = p) (hndvd : ¬ (2 * p - 1) ∣ Nat.card G)
    (hlt : 1 < Group.subgroupTppRatio G) :
    3 ≤ p := by
  have hle := subgroupTppRatio_le_half_prime_of_not_dvd H hp hidx hndvd
  have hp_gt : (2 : ℝ) < (p : ℝ) := by linarith
  have hp_nat : 2 < p := by exact_mod_cast hp_gt
  omega

/-- If `G` is a finite `p`-group for a prime `p` and contains an abelian subgroup `H` of index `p`,
then `Group.subgroupTppCapacity G = Nat.card G`. -/
theorem subgroupTppCapacity_eq_natCard_of_isPGroup_index_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (H : Subgroup G) [IsMulCommutative H] (hidx : H.index = p) :
    Group.subgroupTppCapacity G = Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  rcases IsPGroup.iff_card.mp hG with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hdvd : p ∣ Nat.card G := hidx ▸ H.index_dvd_card
    rw [hk, hk0, pow_zero] at hdvd
    exact hp.not_dvd_one hdvd
  have hmin : (Nat.card G).minFac = p := by
    have hgt1 : 1 < p ^ k := Nat.one_lt_pow hk_ne hp.one_lt
    have hq_prime : (p ^ k).minFac.Prime := Nat.minFac_prime hgt1.ne'
    have hq_dvd : (p ^ k).minFac ∣ p := hq_prime.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    rw [hk]
    exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hq_dvd
  have : H.Normal := H.normal_of_index_eq_minFac_card (hidx.trans hmin.symm)
  refine le_antisymm (subgroupTppCapacity_le_iff.mpr fun S T U hSTU ↦ ?_)
    (natCard_le_subgroupTppCapacity G)
  rcases IsPGroup.iff_card.mp (hG.to_subgroup S) with ⟨a, ha⟩
  rcases IsPGroup.iff_card.mp (hG.to_subgroup T) with ⟨b, hb⟩
  rcases IsPGroup.iff_card.mp (hG.to_subgroup U) with ⟨c, hc⟩
  let m : ℕ := a + b + c
  have hpm : Nat.card S * Nat.card T * Nat.card U = p ^ m := by
    rw [ha, hb, hc, ← pow_add, ← pow_add]
  have hbound := mul_natCard_triple_le_prime_sq_mul_natCard hSTU H hp hidx
  rw [hpm, hk, ← pow_add, add_comm 2 k] at hbound
  have hp_lt : p < 2 * p - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hpow_lt : p ^ (m + 1) < p ^ (k + 2) := by
    calc p ^ (m + 1)
        = p * p ^ m := pow_succ' p m
      _ < (2 * p - 1) * p ^ m := Nat.mul_lt_mul_of_pos_right hp_lt (pow_pos hp.pos m)
      _ ≤ p ^ (k + 2) := hbound
  have hmk : m ≤ k := by
    by_contra hnot_le
    have hge : k + 2 ≤ m + 1 := by omega
    exact (Nat.pow_le_pow_right hp.pos hge).not_gt hpow_lt
  rw [hpm, hk]
  exact Nat.pow_le_pow_right hp.pos hmk

/-- If `G` is a finite `p`-group for a prime `p` and contains an abelian subgroup `H` of index `p`,
then `Group.subgroupTppRatio G = 1`. -/
theorem subgroupTppRatio_eq_one_of_isPGroup_index_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (H : Subgroup G) [IsMulCommutative H] (hidx : H.index = p) :
    Group.subgroupTppRatio G = 1 := by
  have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupTppRatio_def,
    subgroupTppCapacity_eq_natCard_of_isPGroup_index_prime hp hG H hidx, div_self hne]

end Corollaries

/-! ### 4. Dihedral Subgroup TPP Ratio Corollaries and Exact Dichotomy -/

section DihedralRotations

/-- For every `n ≥ 1` (`[NeZero n]`), the cyclic rotation subgroup
`Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))` has index `2` in `DihedralGroup n`. -/
theorem dihedralGroup_index_zpowers_r_one (n : ℕ) [NeZero n] :
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))).index = 2 := by
  have hn_pos : 0 < n := NeZero.pos n
  have hmul := (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))).index_mul_card
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, DihedralGroup.nat_card] at hmul
  exact Nat.mul_right_cancel hn_pos hmul

/-- For every `n ≥ 1` (`[NeZero n]`), the cyclic rotation subgroup
`Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))` is normal in `DihedralGroup n`. -/
theorem dihedralGroup_normal_zpowers_r_one (n : ℕ) [NeZero n] :
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))).Normal :=
  Subgroup.normal_of_index_eq_two (dihedralGroup_index_zpowers_r_one n)

end DihedralRotations

section Dihedral

open Group

/-- **Hedtke–Murthy Dihedral Subgroup TPP Ratio Bound**: for every `n ≥ 1` (`[NeZero n]`), the
dihedral group `DihedralGroup n` of order `2 * n` satisfies
`Group.subgroupTppRatio (DihedralGroup n) ≤ 4 / 3`. -/
theorem subgroupTppRatio_dihedralGroup_le_four_thirds (n : ℕ) [NeZero n] :
    Group.subgroupTppRatio (DihedralGroup n) ≤ 4 / 3 := by
  let H : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))
  have : H.Normal := dihedralGroup_normal_zpowers_r_one n
  have h2 := subgroupTppRatio_le_of_isMulCommutative_normal_index_prime
    H Nat.prime_two (dihedralGroup_index_zpowers_r_one n)
  norm_num at h2
  exact h2

/-- For every `n ≥ 1` (`[NeZero n]`) with `¬ 3 ∣ n`, the dihedral group `DihedralGroup n` satisfies
`Group.subgroupTppRatio (DihedralGroup n) = 1`. -/
theorem subgroupTppRatio_dihedralGroup_eq_one_of_not_three_dvd (n : ℕ) [NeZero n]
    (h3 : ¬ 3 ∣ n) :
    Group.subgroupTppRatio (DihedralGroup n) = 1 := by
  have hndvd : ¬ 3 ∣ Nat.card (DihedralGroup n) := by
    rw [DihedralGroup.nat_card]
    intro hdvd
    rcases Nat.prime_three.dvd_mul.mp hdvd with h32 | h3n
    · exact absurd h32 (by decide)
    · exact h3 h3n
  exact subgroupTppRatio_eq_one_of_index_two_of_not_three_dvd
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)))
    (dihedralGroup_index_zpowers_r_one n) hndvd

/-- For every `n ≥ 1` (`[NeZero n]`) with `3 ∣ n`, the dihedral group `DihedralGroup n` satisfies
`Group.subgroupTppRatio (DihedralGroup n) = 4 / 3`. -/
theorem subgroupTppRatio_dihedralGroup_eq_four_thirds_of_three_dvd (n : ℕ) [NeZero n]
    (h3 : 3 ∣ n) :
    Group.subgroupTppRatio (DihedralGroup n) = 4 / 3 := by
  rcases h3 with ⟨k, rfl⟩
  have : NeZero k := ⟨fun hk ↦ NeZero.ne (3 * k) (by rw [hk, mul_zero])⟩
  exact le_antisymm
    (subgroupTppRatio_dihedralGroup_le_four_thirds (3 * k))
    (four_thirds_le_subgroupTppRatio_dihedralGroup_three_mul (k := k))

/-- Exact subgroup TPP ratio evaluation for all finite dihedral groups `DihedralGroup n`
(`[NeZero n]`): `Group.subgroupTppRatio (DihedralGroup n)` equals `4 / 3` if `3 ∣ n` and `1`
otherwise. -/
theorem subgroupTppRatio_dihedralGroup (n : ℕ) [NeZero n] :
    Group.subgroupTppRatio (DihedralGroup n) = if 3 ∣ n then 4 / 3 else 1 := by
  split_ifs with h3
  · exact subgroupTppRatio_dihedralGroup_eq_four_thirds_of_three_dvd n h3
  · exact subgroupTppRatio_dihedralGroup_eq_one_of_not_three_dvd n h3

end Dihedral

end Papers.arxiv_2512_16730
