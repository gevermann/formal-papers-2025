module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaël Dillies, Matthew Johnson, Aleksandra
   Kowalska, "A Generalisation of Sperner's Theorem Using Weighted Chains", arXiv:2509.26493,
   https://arxiv.org/abs/2509.26493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2509_26493.TernaryChains
public import Papers.arxiv_2509_26493.TernaryOuter

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Canonical Ternary Chain Orbits and Induced Chain Weights

This module constructs canonical orbit equivalence classes on `ternaryChainFamilyFinset n k` via
canonical starting types, proves that dividing `ternaryTypeWeightW n k` uniformly across each
chain orbit induces weight `1` at every point of $\{0, 1, 2\}^n$, and connects
`TernaryOuter.ternaryTypeWeightW_nonneg` / `TernaryOuter.ternaryTypeWeightW_pos` to non-negativity
and strict positivity of `ternaryChainWeight` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_26493.sum_ternaryTypeWeightW_of_ternaryOrbitCovers`,
  `Papers.arxiv_2509_26493.chainCanonicalStart`,
  `Papers.arxiv_2509_26493.chainStartsAt_chainCanonicalStart`,
  `Papers.arxiv_2509_26493.chainCanonicalType`,
  `Papers.arxiv_2509_26493.ternaryChainOrbit`,
  `Papers.arxiv_2509_26493.mem_ternaryChainOrbit`.
- `Papers.arxiv_2509_26493.chainCanonicalType_valid_and_covers`,
  `Papers.arxiv_2509_26493.card_ternaryChainOrbit_pos`,
  `Papers.arxiv_2509_26493.card_ternaryTypeSet_mul_card_orbit_filter`.
- `Papers.arxiv_2509_26493.ternaryChainWeight`,
  `Papers.arxiv_2509_26493.ternaryChainWeight_def`,
  `Papers.arxiv_2509_26493.sum_ternaryChainWeight_eq_one`,
  `Papers.arxiv_2509_26493.chainCanonicalType_eq_zero_zero_iff`,
  `Papers.arxiv_2509_26493.ternaryChainWeight_nonneg_of_typeWeight_nonneg`,
  `Papers.arxiv_2509_26493.ternaryChainWeight_pos_of_typeWeight_pos`,
  `Papers.arxiv_2509_26493.ternaryChainWeight_nonneg`,
  `Papers.arxiv_2509_26493.ternaryChainWeight_pos`.

## Source correspondence

Source: `main.tex` (`arXiv:2509.26493`):
- `\label{assigning_weights}` (lines 496–538): canonical starting endpoints and types,
  orbit-uniform rational weights `ternaryChainWeight`, unit induced weight
  `sum_ternaryChainWeight_eq_one`, and non-negativity/positivity transfer to chains.

## Formalization notes

None (all results in this module hold verbatim; `ternaryTypeWeightW_zero_zero = 0` for $n \ge 1$
matches `\label{b11111_can_be_0}`).
-/

public section

namespace Papers.arxiv_2509_26493

open scoped Finset

/-! ### Canonical chain orbits, orbit-cover summation, and induced point weight $1$ -/

private theorem map_comp_perm_symm {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → α)) : (γ.map (· ∘ σ)).map (· ∘ σ.symm) = γ := by
  rw [List.map_map]; convert List.map_id γ; funext x i; simp

private theorem ternaryOrbitCovers_natAbs_le {n k p₁ p₂ a c : ℕ}
    (h : ternaryOrbitCovers n k p₁ p₂ a c) :
    Int.natAbs ((a : ℤ) - c) ≤ Int.natAbs ((p₁ : ℤ) - p₂) ∧
      (Int.natAbs ((a : ℤ) - c) = Int.natAbs ((p₁ : ℤ) - p₂) ↔
        (p₁, p₂) = if c ≤ a ∨ a + k < c then (a, c) else (c, a)) := by
  rcases ternaryOrbitCovers_iff.mp h with ⟨_, ⟨_, ⟨rfl, rfl⟩ | ⟨_, ht, h12⟩⟩ |
      ⟨_, ⟨rfl, rfl⟩ | ⟨_, ht, h12⟩⟩⟩
  · simp [*]
  · have := Finset.mem_Icc.mp ht; have := le_min_iff.mp this.2
    rcases h12 with _ | _ <;> split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · simp [*]
  · have := Finset.mem_Icc.mp ht
    rcases h12 with _ | _ <;> split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- Summing `ternaryTypeWeightW` over all canonical orbits covering type $(a, c)$ yields the
trinomial count $\binom{n}{a, c}$. -/
theorem sum_ternaryTypeWeightW_of_ternaryOrbitCovers {n k a c : ℕ} (hac : a + c ≤ n) :
    ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p : ℕ × ℕ ↦ ternaryOrbitCovers n k p.1 p.2 a c),
      ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ) = trinomial n (a : ℤ) (c : ℤ) := by
  let p₀ : ℕ × ℕ := if c ≤ a ∨ a + k < c then (a, c) else (c, a)
  have hp₀_cov : ternaryOrbitCovers n k p₀.1 p₀.2 a c := by
    dsimp [p₀]; split_ifs with h
    · exact ternaryOrbitCovers_iff.mpr ⟨hac, h.imp (fun hca ↦ ⟨hca, Or.inl ⟨rfl, rfl⟩⟩)
        fun hgt ↦ ⟨hgt, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ternaryOrbitCovers_iff.mpr ⟨by omega, Or.inl ⟨by omega, Or.inr ⟨c - a,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩⟩⟩
  have hp₀_mem : p₀ ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p : ℕ × ℕ ↦ ternaryOrbitCovers n k p.1 p.2 a c) :=
    Finset.mem_filter.mpr ⟨by dsimp [p₀]; split_ifs <;> simp <;> omega, hp₀_cov⟩
  rw [← Finset.add_sum_erase _ _ hp₀_mem]
  have herase : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p : ℕ × ℕ ↦ ternaryOrbitCovers n k p.1 p.2 a c)).erase p₀ =
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p : ℕ × ℕ ↦
        Int.natAbs ((a : ℤ) - c) < Int.natAbs ((p.1 : ℤ) - p.2) ∧
          ternaryOrbitCovers n k p.1 p.2 a c) := by
    ext p; simp only [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun ⟨hne, hpr, hcov⟩ ↦ ⟨hpr, lt_of_le_of_ne (ternaryOrbitCovers_natAbs_le hcov).1
        fun heq ↦ hne ((ternaryOrbitCovers_natAbs_le hcov).2.mp heq), hcov⟩,
      fun ⟨hpr, hlt, hcov⟩ ↦
        ⟨fun heq ↦ (ne_of_lt hlt) ((ternaryOrbitCovers_natAbs_le hcov).2.mpr heq), hpr, hcov⟩⟩
  have hp₀_w : ternaryTypeWeightW n k (p₀.1 : ℤ) (p₀.2 : ℤ) =
      ternaryTypeWeightW n k (a : ℤ) (c : ℤ) := by
    dsimp [p₀]; split_ifs <;> [rfl; exact ternaryTypeWeightW_symm n k c a]
  rw [herase, hp₀_w, ternaryTypeWeightW_eq_of_mem hac]; ring

/-- Canonical starting endpoint of a nonempty chain $\gamma$ in $\{0, 1, 2\}^n$. -/
def chainCanonicalStart {n : ℕ} (γ : List (Fin n → Fin 3)) (hne : γ ≠ []) : Fin n → Fin 3 :=
  if Int.natAbs ((coordSum (γ.getLast hne) : ℤ) - (n : ℤ)) ≤
      Int.natAbs ((coordSum (γ.head hne) : ℤ) - (n : ℤ)) then γ.head hne else γ.getLast hne

/-- The canonical starting endpoint satisfies `ChainStartsAt`. -/
theorem chainStartsAt_chainCanonicalStart {n : ℕ} {γ : List (Fin n → Fin 3)} (hne : γ ≠ []) :
    ChainStartsAt γ (chainCanonicalStart γ hne) := by
  rw [chainStartsAt_def]; refine ⟨hne, ?_⟩; dsimp [chainCanonicalStart]; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, by omega⟩

/-- Canonical start type $(a_0, c_0)$ of a chain $\gamma$ in $\{0, 1, 2\}^n$. -/
def chainCanonicalType {n : ℕ} (γ : List (Fin n → Fin 3)) : ℕ × ℕ :=
  if hne : γ ≠ [] then
    (ternaryCount 0 (chainCanonicalStart γ hne), ternaryCount 2 (chainCanonicalStart γ hne))
  else (0, 0)

/-- Orbit of chains in `ternaryChainFamilyFinset n k` with canonical start type $(a_0, c_0)$. -/
def ternaryChainOrbit (n k a₀ c₀ : ℕ) : Finset (List (Fin n → Fin 3)) :=
  (ternaryChainFamilyFinset n k).filter fun γ ↦ chainCanonicalType γ = (a₀, c₀)

@[simp]
theorem mem_ternaryChainOrbit {n k a₀ c₀ : ℕ} {γ : List (Fin n → Fin 3)} :
    γ ∈ ternaryChainOrbit n k a₀ c₀ ↔
      γ ∈ ternaryChainFamilyFinset n k ∧ chainCanonicalType γ = (a₀, c₀) := Finset.mem_filter

private theorem exists_mem_basicChainOfCoords_ternaryType_iff {n a₁ b₁ c₁ a c : ℕ}
    {x₁ : Fin n → Fin 3} {coords : List (Fin n)} (hnd : coords.Nodup)
    (hz : ∀ j ∈ coords, x₁ j = 0) (hx₁ : ternaryType x₁ = (a₁, b₁, c₁)) (hac : a + c ≤ n) :
    (∃ x ∈ basicChainOfCoords x₁ coords, ternaryType x = (a, n - a - c, c)) ↔
      (a = a₁ ∧ c = c₁) ∨ ∃ t ∈ Finset.Icc 1 coords.length,
        (a + t = a₁ ∧ c = c₁ + t - 1) ∨ (a + t = a₁ ∧ c = c₁ + t) := by
  let γ := basicChainOfCoords x₁ coords
  have hw_le := length_coords_le_of_ternaryType hnd hz hx₁
  have hsum₁ := (ternaryType_eq_relations hx₁).1
  obtain ⟨h0, hsteps⟩ := ternaryType_basicChainOfCoords_steps hnd hz hx₁; constructor
  · rintro ⟨x, hx_mem, hx_type⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_mem
    have hlen := length_basicChainOfCoords x₁ coords
    rcases Nat.eq_zero_or_pos i with rfl | _
    · rw [h0, Prod.mk.injEq, Prod.mk.injEq] at hx_type
      exact Or.inl ⟨hx_type.1.symm, hx_type.2.2.symm⟩
    · rcases (by omega : i % 2 = 1 ∨ i % 2 = 0) with _ | _
      · let t := (i + 1) / 2
        rw [show γ[i] = γ[2 * t - 1]'(by simp [γ]; omega) by congr 1; omega,
          (hsteps t (by omega) (by omega)).1, Prod.mk.injEq, Prod.mk.injEq] at hx_type
        exact Or.inr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
      · let t := i / 2
        rw [show γ[i] = γ[2 * t]'(by simp [γ]; omega) by congr 1; omega,
          (hsteps t (by omega) (by omega)).2, Prod.mk.injEq, Prod.mk.injEq] at hx_type
        exact Or.inr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact ⟨γ[0]'(by simp [γ]), List.getElem_mem _, by rw [h0]; congr 2; omega⟩
    · obtain ⟨ht1, htw⟩ := Finset.mem_Icc.mp ht
      exact ⟨γ[2 * t - 1]'(by simp [γ]; omega), List.getElem_mem _,
        by rw [(hsteps t ht1 htw).1, Prod.mk.injEq, Prod.mk.injEq]; omega⟩
    · obtain ⟨ht1, htw⟩ := Finset.mem_Icc.mp ht
      exact ⟨γ[2 * t]'(by simp [γ]; omega), List.getElem_mem _,
        by rw [(hsteps t ht1 htw).2, Prod.mk.injEq, Prod.mk.injEq]; omega⟩

private theorem chain_steps_flip_iff {k a₁ c₁ a c : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ a₁) :
    ((a = a₁ ∧ c = c₁) ∨ ∃ s ∈ Finset.Icc 1 k,
        (a + s = a₁ ∧ c = c₁ + s - 1) ∨ (a + s = a₁ ∧ c = c₁ + s)) ↔
      ((a = a₁ - k ∧ c = c₁ + k) ∨ ∃ t ∈ Finset.Icc 1 k,
        (a = a₁ - k + t - 1 ∧ c + t = c₁ + k) ∨ (a = a₁ - k + t ∧ c + t = c₁ + k)) := by
  have aux : ∀ (u v x y : ℕ), u + k = x → y + k = v →
      ((a = x ∧ c = y) ∨ ∃ s ∈ Finset.Icc 1 k,
          (a + s = x ∧ c = y + s - 1) ∨ (a + s = x ∧ c = y + s)) →
      ((a = u ∧ c = v) ∨ ∃ t ∈ Finset.Icc 1 k,
          (a = u + t - 1 ∧ c + t = v) ∨ (a = u + t ∧ c + t = v)) := by
    rintro u v x y rfl rfl (⟨rfl, rfl⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inr ⟨k, Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩, Or.inr ⟨by omega, by omega⟩⟩
    · have := Finset.mem_Icc.mp hs
      exact Or.inr ⟨k + 1 - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
    · have := Finset.mem_Icc.mp hs; rcases eq_or_ne s k with rfl | _
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨k - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
  refine ⟨aux (a₁ - k) (c₁ + k) a₁ c₁ (by omega) rfl, fun h ↦ ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact Or.inr ⟨k, Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩, Or.inr ⟨by omega, by omega⟩⟩
  · have := Finset.mem_Icc.mp ht
    exact Or.inr ⟨k + 1 - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
  · have := Finset.mem_Icc.mp ht; rcases eq_or_ne t k with rfl | _
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨k - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩

/-- Canonical start types are valid (`a₀ + c₀ ≤ n` and `c₀ ≤ a₀ ∨ a₀ + k < c₀`) and characterize
all ternary types visited by `γ ∈ ternaryChainFamilyFinset n k` via `ternaryOrbitCovers`. -/
theorem chainCanonicalType_valid_and_covers {n k : ℕ} {γ : List (Fin n → Fin 3)}
    (hγ : γ ∈ ternaryChainFamilyFinset n k) :
    ((chainCanonicalType γ).1 + (chainCanonicalType γ).2 ≤ n ∧
        ((chainCanonicalType γ).2 ≤ (chainCanonicalType γ).1 ∨
          (chainCanonicalType γ).1 + k < (chainCanonicalType γ).2)) ∧
      ∀ a c : ℕ, a + c ≤ n →
        ((∃ x ∈ γ, ternaryType x = (a, n - a - c, c)) ↔
          ternaryOrbitCovers n k (chainCanonicalType γ).1 (chainCanonicalType γ).2 a c) := by
  obtain ⟨hbasic, hfam⟩ := isInTernaryChainFamily_iff.mp (mem_ternaryChainFamilyFinset.mp hγ)
  obtain ⟨x₁, coords, hnd, hz, rfl⟩ := isBasicTernaryChain_iff_exists_coords.mp hbasic
  have hcw := chainWidth_basicChainOfCoords hnd hz; have hne := basicChainOfCoords_ne_nil x₁ coords
  obtain ⟨a₁, b₁, c₁, hx₁⟩ : ∃ a₁ b₁ c₁, ternaryType x₁ = (a₁, b₁, c₁) :=
    ⟨_, _, _, ternaryType_apply x₁⟩
  have hx₁' := hx₁; rw [ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hx₁'
  have hhead_t : ternaryType ((basicChainOfCoords x₁ coords).head hne) = (a₁, b₁, c₁) := by
    rw [head_basicChainOfCoords]; exact hx₁
  have hsum₁ := (ternaryType_eq_relations hx₁).1
  have hhead_rel := (ternaryType_eq_relations hhead_t).2.2.1
  obtain ⟨hw_le, hlast_type⟩ := hbasic.ternaryType_getLast hne hhead_t
  rw [hcw] at hw_le hlast_type; have hlast_rel := (ternaryType_eq_relations hlast_type).2.2.1
  have hsymm_crit := (hbasic.isSymmetricCubeChain_iff_ternaryType hne hhead_t).2
  rw [hcw] at hsymm_crit hfam
  have hct_eq : chainCanonicalType (basicChainOfCoords x₁ coords) =
      if Int.natAbs ((coordSum ((basicChainOfCoords x₁ coords).getLast hne) : ℤ) - n) ≤
          Int.natAbs ((coordSum ((basicChainOfCoords x₁ coords).head hne) : ℤ) - n)
      then (a₁, c₁) else (a₁ - coords.length, c₁ + coords.length) := by
    dsimp [chainCanonicalType, chainCanonicalStart]; rw [dite_eq_left_of_eq_true (eq_true hne)]
    split_ifs
    · rw [head_basicChainOfCoords, hx₁'.1, hx₁'.2.2]
    · rw [ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hlast_type
      exact Prod.ext hlast_type.1 hlast_type.2.2
  rw [hct_eq]; split_ifs with hdist <;> dsimp only
  · rcases Nat.eq_zero_or_pos k with rfl | _
    · have hw0 : coords.length = 0 := by rcases hfam with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      refine ⟨⟨by omega, by omega⟩, fun a c hac ↦ ?_⟩
      rw [exists_mem_basicChainOfCoords_ternaryType_iff hnd hz hx₁ hac, ternaryOrbitCovers_iff,
        hw0, show min 0 (a₁ - c₁) = 0 from Nat.zero_min _]
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.notMem_empty,
        false_and, exists_false, or_false]
      refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
      · rcases le_or_gt c₁ a₁ with hle | _; exacts [Or.inl ⟨hle, h⟩, Or.inr ⟨by omega, h⟩]
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    · have hc₁_le : c₁ ≤ a₁ ∧ coords.length = min k (a₁ - c₁) := by
        rcases hfam with ⟨hw, _⟩ | ⟨hsymm, hw, _⟩; · omega
        have := hsymm_crit.mp hsymm; omega
      refine ⟨⟨by omega, Or.inl hc₁_le.1⟩, fun a c hac ↦ ?_⟩
      rw [exists_mem_basicChainOfCoords_ternaryType_iff hnd hz hx₁ hac,
        ternaryOrbitCovers_iff, hc₁_le.2]
      exact ⟨fun h ↦ ⟨by omega, Or.inl ⟨hc₁_le.1, h⟩⟩, fun ⟨_, h⟩ ↦ by
        rcases h with ⟨_, h⟩ | ⟨hgt, _⟩ <;> [exact h; omega]⟩
  · have hwk : coords.length = k ∧ 1 ≤ k ∧ a₁ < c₁ + k := by
      rcases hfam with ⟨hw, _⟩ | ⟨hsymm, _, _⟩; · omega
      have := hsymm_crit.mp hsymm; omega
    rcases hwk with ⟨hw, hk1, _⟩; rw [hw] at hw_le
    have hnot_le : ¬ (c₁ + k ≤ a₁ - k) := by omega
    refine ⟨⟨by omega, Or.inr (by omega)⟩, fun a c hac ↦ ?_⟩
    rw [exists_mem_basicChainOfCoords_ternaryType_iff hnd hz hx₁ hac,
      ternaryOrbitCovers_iff, hw, chain_steps_flip_iff hk1 hw_le]
    exact ⟨fun h ↦ ⟨by omega, Or.inr ⟨by omega, h⟩⟩, fun ⟨_, h⟩ ↦ by
      rcases h with ⟨hle, _⟩ | ⟨_, h⟩ <;> [exact absurd hle hnot_le; exact h]⟩

/-- Every valid canonical orbit in `ternaryChainFamilyFinset n k` is nonempty. -/
theorem card_ternaryChainOrbit_pos {n k a₀ c₀ : ℕ} (hsum : a₀ + c₀ ≤ n)
    (hstart : c₀ ≤ a₀ ∨ a₀ + k < c₀) : 0 < #(ternaryChainOrbit n k a₀ c₀) := by
  rw [Finset.card_pos]
  obtain ⟨x, hx⟩ := ternaryTypeSet_nonempty (n := n) (a := a₀) (b := n - a₀ - c₀) (c := c₀)
    (by omega)
  have hx_type := mem_ternaryTypeSet.mp hx; have hx_rel := (ternaryType_eq_relations hx_type).2.2.1
  have hx_t := hx_type; rw [ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hx_t
  rcases hx_t with ⟨hx0, _, hx2⟩; rcases hstart with hca | _
  · obtain ⟨γ, hγ_mem, hne, _, _, hhead, hlast_sum⟩ :=
      exists_basicChain_head_of_width (k := k) (w := min k (a₀ - c₀)) (x := x)
        (min_le_left _ _) (by omega)
        (if h : min k (a₀ - c₀) = k then Or.inl h else Or.inr (by omega))
    refine ⟨γ, mem_ternaryChainOrbit.mpr ⟨hγ_mem, ?_⟩⟩
    dsimp [chainCanonicalType, chainCanonicalStart]; rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hle : Int.natAbs ((coordSum (γ.getLast hne) : ℤ) - n) ≤
        Int.natAbs ((coordSum (γ.head hne) : ℤ) - n) := by rw [hhead, hlast_sum]; omega
    split_ifs with hc <;> [rw [hhead, hx0, hx2]; exact absurd hle hc]
  · obtain ⟨γ, hγ_mem, hne, _, hlen_γ, hlast_eq, hsum_last⟩ :=
      exists_basicChain_mem_family_getLast_eq (k := k) (x := x) (by omega)
    refine ⟨γ, mem_ternaryChainOrbit.mpr ⟨hγ_mem, ?_⟩⟩
    dsimp [chainCanonicalType, chainCanonicalStart]; rw [dite_eq_left_of_eq_true (eq_true hne)]
    rcases Nat.eq_zero_or_pos k with rfl | _
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen_γ
      simp only [List.getLast_singleton] at hlast_eq; subst hlast_eq
      rw [ternaryCount_apply] at hx0 hx2; split_ifs <;> simp [hx0, hx2]
    · have hnot : ¬ (Int.natAbs ((coordSum (γ.getLast hne) : ℤ) - n) ≤
          Int.natAbs ((coordSum (γ.head hne) : ℤ) - n)) := by rw [hlast_eq]; omega
      split_ifs with hc <;> [exact absurd hc hnot; rw [hlast_eq, hx0, hx2]]

private theorem chainCanonicalType_map_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → Fin 3)) : chainCanonicalType (γ.map (· ∘ σ)) = chainCanonicalType γ := by
  dsimp [chainCanonicalType, chainCanonicalStart]; rcases eq_or_ne γ [] with rfl | hne; · simp
  rw [dite_eq_left_of_eq_true (eq_true (by simpa using hne)),
    dite_eq_left_of_eq_true (eq_true hne)]
  simp only [List.getLast_map, List.head_map, coordSum_comp_perm]
  split_ifs <;> rw [ternaryCount_comp_perm, ternaryCount_comp_perm]

private theorem card_ternaryTypeSet_filter_mem_orbit {n k a₀ c₀ a c : ℕ} (hac : a + c ≤ n)
    {γ : List (Fin n → Fin 3)} (hγ : γ ∈ ternaryChainOrbit n k a₀ c₀) :
    #((ternaryTypeSet n a (n - a - c) c).filter (· ∈ γ)) =
      if ternaryOrbitCovers n k a₀ c₀ a c then 1 else 0 := by
  obtain ⟨hγ_fam, hct⟩ := mem_ternaryChainOrbit.mp hγ
  have hchain :=
    (isInTernaryChainFamily_iff.mp (mem_ternaryChainFamilyFinset.mp hγ_fam)).1.isCubeChain
  have hle1 : #((ternaryTypeSet n a (n - a - c) c).filter (· ∈ γ)) ≤ 1 := by
    rw [Finset.card_le_one_iff]; intro u v hu hv
    simp only [Finset.mem_filter, mem_ternaryTypeSet] at hu hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu.2
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv.2
    have hcu := (ternaryType_eq_relations hu.1).2.1
    have hcv := (ternaryType_eq_relations hv.1).2.1
    have hi_s := hchain.coordSum_getElem i hi; have hj_s := hchain.coordSum_getElem j hj
    obtain rfl : i = j := by omega
    rfl
  have hcov_iff := (chainCanonicalType_valid_and_covers hγ_fam).2 a c hac; rw [hct] at hcov_iff
  split_ifs with hcov
  · obtain ⟨x, hx_mem, hx_type⟩ := hcov_iff.mpr hcov
    have : 0 < #((ternaryTypeSet n a (n - a - c) c).filter (· ∈ γ)) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_ternaryTypeSet.mpr hx_type, hx_mem⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ hcov (hcov_iff.mp
      ⟨x, (Finset.mem_filter.mp hx).2, mem_ternaryTypeSet.mp (Finset.mem_filter.mp hx).1⟩)

/-- Double-counting incidence between `ternaryTypeSet n a (n - a - c) c` and
`ternaryChainOrbit n k a₀ c₀`. -/
theorem card_ternaryTypeSet_mul_card_orbit_filter {n k a₀ c₀ a c : ℕ} (hac : a + c ≤ n)
    {x : Fin n → Fin 3} (hx : x ∈ ternaryTypeSet n a (n - a - c) c) :
    #(ternaryTypeSet n a (n - a - c) c) * #((ternaryChainOrbit n k a₀ c₀).filter (x ∈ ·)) =
      if ternaryOrbitCovers n k a₀ c₀ a c then #(ternaryChainOrbit n k a₀ c₀) else 0 := by
  let T := ternaryTypeSet n a (n - a - c) c; let O := ternaryChainOrbit n k a₀ c₀
  have hperm_eq : ∀ y ∈ T, #(O.filter (y ∈ ·)) = #(O.filter (x ∈ ·)) := fun y hy ↦ by
    obtain ⟨σ, rfl⟩ := exists_perm_of_ternaryType_eq
      ((mem_ternaryTypeSet.mp hx).trans (mem_ternaryTypeSet.mp hy).symm)
    refine (Finset.card_bij (fun γ _ ↦ γ.map (· ∘ σ)) (fun γ hγ ↦ ?_)
      (fun γ₁ _ γ₂ _ h ↦ by rw [← map_comp_perm_symm σ γ₁, ← map_comp_perm_symm σ γ₂, h])
      (fun δ hδ ↦ ⟨δ.map (· ∘ σ.symm), ?_, map_comp_perm_symm σ.symm δ⟩)).symm <;>
    · simp only [O, Finset.mem_filter, mem_ternaryChainOrbit, mem_ternaryChainFamilyFinset,
        isInTernaryChainFamily_map_comp_perm, chainCanonicalType_map_comp_perm] at *
      first | exact ⟨hγ.1, List.mem_map_of_mem hγ.2⟩ | exact ⟨hδ.1, by
        convert List.mem_map_of_mem (f := (· ∘ σ.symm)) hδ.2 using 1; funext i; simp⟩
  have hlhs : (∑ y ∈ T, ∑ γ ∈ O, if y ∈ γ then 1 else 0) = #T * #(O.filter (x ∈ ·)) := by
    rw [Finset.sum_congr rfl fun y hy ↦ by rw [← Finset.card_filter, hperm_eq y hy],
      Finset.sum_const, smul_eq_mul]
  have hrhs : (∑ γ ∈ O, ∑ y ∈ T, if y ∈ γ then 1 else 0) =
      if ternaryOrbitCovers n k a₀ c₀ a c then #O else 0 := by
    rw [Finset.sum_congr rfl fun γ hγ ↦ by
      rw [← Finset.card_filter, card_ternaryTypeSet_filter_mem_orbit hac hγ],
      Finset.sum_const, smul_eq_mul]; split_ifs <;> simp
  exact hlhs.symm.trans (Finset.sum_comm.trans hrhs)

/-- Rational chain weight $w(\gamma)$ dividing $W(a_0, c_0)$ equally over `γ`'s orbit. -/
def ternaryChainWeight (n k : ℕ) (γ : List (Fin n → Fin 3)) : ℚ :=
  let p := chainCanonicalType γ
  if γ ∈ ternaryChainFamilyFinset n k then
    (ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ) : ℚ) / (#(ternaryChainOrbit n k p.1 p.2) : ℚ)
  else 0

theorem ternaryChainWeight_def (n k : ℕ) (γ : List (Fin n → Fin 3)) :
    ternaryChainWeight n k γ = let p := chainCanonicalType γ
      if γ ∈ ternaryChainFamilyFinset n k then
        (ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ) : ℚ) /
          (#(ternaryChainOrbit n k p.1 p.2) : ℚ)
      else 0 := by rfl

/-- At every point $x \in \{0, 1, 2\}^n$, the rational chain weights `ternaryChainWeight n k`
sum to $1$ across all chains in `ternaryChainFamilyFinset n k` containing $x$. -/
theorem sum_ternaryChainWeight_eq_one (n k : ℕ) (x : Fin n → Fin 3) :
    (∑ γ ∈ (ternaryChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ),
      ternaryChainWeight n k γ) = 1 := by
  set a := ternaryCount 0 x; set b := ternaryCount 1 x; set c := ternaryCount 2 x
  have hsum : a + b + c = n := ternaryType_sum x; have hac : a + c ≤ n := by omega
  have hxT : x ∈ ternaryTypeSet n a (n - a - c) c := mem_ternaryTypeSet.mpr
    (by rw [show n - a - c = b by omega]; exact ternaryType_apply x)
  let T := ternaryTypeSet n a (n - a - c) c
  have hT_ne : (#T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr ⟨x, hxT⟩))
  let P := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hpart : (ternaryChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ) =
      P.biUnion fun p ↦ (ternaryChainOrbit n k p.1 p.2).filter (x ∈ ·) := by
    ext γ; simp only [P, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_range, mem_ternaryChainOrbit]
    exact ⟨fun ⟨hγ, hxγ⟩ ↦ ⟨chainCanonicalType γ,
        by have := (chainCanonicalType_valid_and_covers hγ).1.1; omega, ⟨hγ, rfl⟩, hxγ⟩,
      fun ⟨_, _, ⟨hγ, _⟩, hxγ⟩ ↦ ⟨hγ, hxγ⟩⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (ℕ × ℕ))
      (fun p ↦ (ternaryChainOrbit n k p.1 p.2).filter (x ∈ ·)) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne (by
      simp only [Finset.mem_filter, mem_ternaryChainOrbit] at h1 h2
      exact h1.1.2.symm.trans h2.1.2)
  refine mul_left_cancel₀ hT_ne ?_
  rw [mul_one, hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
  have hterm : ∀ p ∈ P, (#T : ℚ) * (∑ γ ∈ (ternaryChainOrbit n k p.1 p.2).filter (x ∈ ·),
        ternaryChainWeight n k γ) =
      if ternaryOrbitCovers n k p.1 p.2 a c then (ternaryTypeWeightW n k p.1 p.2 : ℚ)
      else 0 := fun p _ ↦ by
    rw [Finset.sum_congr rfl fun γ hγ ↦ show ternaryChainWeight n k γ =
        (ternaryTypeWeightW n k p.1 p.2 : ℚ) / (#(ternaryChainOrbit n k p.1 p.2) : ℚ) by
      obtain ⟨hγ_fam, hct⟩ := mem_ternaryChainOrbit.mp (Finset.mem_filter.mp hγ).1
      rw [ternaryChainWeight_def]; simp only [hγ_fam, ↓reduceIte, hct],
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hinc : (#T : ℚ) * (#((ternaryChainOrbit n k p.1 p.2).filter (x ∈ ·)) : ℚ) =
        if ternaryOrbitCovers n k p.1 p.2 a c then (#(ternaryChainOrbit n k p.1 p.2) : ℚ)
        else 0 := by
      have hmul := card_ternaryTypeSet_mul_card_orbit_filter
        (k := k) (a₀ := p.1) (c₀ := p.2) hac hxT
      split_ifs with hcov <;> simp only [hcov, ↓reduceIte] at hmul <;> exact_mod_cast hmul
    rw [hinc]; split_ifs with hcov
    · obtain ⟨hps, hbr⟩ := ternaryOrbitCovers_iff.mp hcov
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt (card_ternaryChainOrbit_pos
        (k := k) hps (by rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))))
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (∑ p ∈ P.filter (fun p ↦ ternaryOrbitCovers n k p.1 p.2 a c),
      (ternaryTypeWeightW n k p.1 p.2 : ℚ)) = (trinomial n a c : ℚ) by
      exact_mod_cast sum_ternaryTypeWeightW_of_ternaryOrbitCovers (k := k) hac]
  have hcardT : (#T : ℤ) = trinomial n a c := by
    dsimp only [T]; rw [card_ternaryTypeSet]; split_ifs <;> [rfl; omega]
  exact_mod_cast hcardT.symm

/-- A chain in `ternaryChainFamilyFinset n k` has canonical type `(0, 0)` if and only if it is
the singleton chain `[allOnesTernary n]`. -/
theorem chainCanonicalType_eq_zero_zero_iff {n k : ℕ} {γ : List (Fin n → Fin 3)}
    (hγ : γ ∈ ternaryChainFamilyFinset n k) :
    chainCanonicalType γ = (0, 0) ↔ γ = [allOnesTernary n] := by
  obtain ⟨hbasic, _⟩ := isInTernaryChainFamily_iff.mp (mem_ternaryChainFamilyFinset.mp hγ)
  have hchain := hbasic.isCubeChain; have hne := hchain.ne_nil; constructor
  · intro h00; dsimp [chainCanonicalType] at h00
    rw [dite_eq_left_of_eq_true (eq_true hne), Prod.mk.injEq] at h00
    generalize hs_def : chainCanonicalStart γ hne = s at h00
    have hs_ones : s = allOnesTernary n := by
      rw [eq_allOnesTernary_iff, ternaryType_apply]
      have hs1 : ternaryCount 1 s = n := by have := ternaryType_sum s; omega
      exact Prod.ext h00.1 (Prod.ext hs1 h00.2)
    have hs_sum : coordSum (chainCanonicalStart γ hne) = n :=
      hs_def ▸ hs_ones ▸ coordSum_allOnesTernary n
    have hlen1 : γ.length = 1 := by
      dsimp [chainCanonicalStart] at hs_sum
      have hc := hchain.coordSum_getElem (γ.length - 1)
        (Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))
      rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne] at hc
      have := List.length_pos_of_ne_nil hne; split_ifs at hs_sum <;> omega
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen1
    rw [show y = s by rw [← hs_def]; simp [chainCanonicalStart], hs_ones]
  · rintro rfl; dsimp [chainCanonicalType, chainCanonicalStart]; simp [ternaryCount_apply]

/-- Non-negativity of `ternaryChainWeight` transferred from type weights. -/
theorem ternaryChainWeight_nonneg_of_typeWeight_nonneg {n k : ℕ}
    (hW : ∀ a₀ c₀ : ℕ, a₀ + c₀ ≤ n → (c₀ ≤ a₀ ∨ a₀ + k < c₀) →
      0 ≤ ternaryTypeWeightW n k (a₀ : ℤ) (c₀ : ℤ))
    {γ : List (Fin n → Fin 3)} (hγ : γ ∈ ternaryChainFamilyFinset n k) :
    0 ≤ ternaryChainWeight n k γ := by
  rw [ternaryChainWeight_def]; dsimp only; split_ifs
  obtain ⟨⟨hsum, hstart⟩, _⟩ := chainCanonicalType_valid_and_covers hγ
  exact div_nonneg (by exact_mod_cast hW _ _ hsum hstart) (Nat.cast_nonneg _)

/-- Strict positivity of `ternaryChainWeight` off `[allOnesTernary n]` transferred from
type weights. -/
theorem ternaryChainWeight_pos_of_typeWeight_pos {n k : ℕ}
    (hW : ∀ a₀ c₀ : ℕ, a₀ + c₀ ≤ n → (c₀ ≤ a₀ ∨ a₀ + k < c₀) → (a₀, c₀) ≠ (0, 0) →
      0 < ternaryTypeWeightW n k (a₀ : ℤ) (c₀ : ℤ))
    {γ : List (Fin n → Fin 3)} (hγ : γ ∈ ternaryChainFamilyFinset n k)
    (hne : γ ≠ [allOnesTernary n]) : 0 < ternaryChainWeight n k γ := by
  rw [ternaryChainWeight_def]; dsimp only; split_ifs
  obtain ⟨⟨hsum, hstart⟩, _⟩ := chainCanonicalType_valid_and_covers hγ
  have hne00 : chainCanonicalType γ ≠ (0, 0) :=
    fun h00 ↦ hne ((chainCanonicalType_eq_zero_zero_iff hγ).mp h00)
  exact div_pos (by exact_mod_cast hW _ _ hsum hstart (by simpa using hne00))
    (Nat.cast_pos.mpr (card_ternaryChainOrbit_pos hsum hstart))

/-- For all `1 ≤ k` and `n : ℕ`, every chain in `ternaryChainFamilyFinset n k` has
non-negative rational weight `ternaryChainWeight n k γ`. -/
theorem ternaryChainWeight_nonneg {n k : ℕ} (hk : 1 ≤ k) {γ : List (Fin n → Fin 3)}
    (hγ : γ ∈ ternaryChainFamilyFinset n k) : 0 ≤ ternaryChainWeight n k γ :=
  ternaryChainWeight_nonneg_of_typeWeight_nonneg
    (fun _ _ hsum _ ↦ ternaryTypeWeightW_nonneg hk hsum) hγ

/-- For `2 ≤ k` and `1 ≤ n`, every chain in `ternaryChainFamilyFinset n k` other than
`[allOnesTernary n]` has strictly positive rational weight `ternaryChainWeight n k γ`. -/
theorem ternaryChainWeight_pos {n k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {γ : List (Fin n → Fin 3)} (hγ : γ ∈ ternaryChainFamilyFinset n k)
    (hne : γ ≠ [allOnesTernary n]) : 0 < ternaryChainWeight n k γ :=
  ternaryChainWeight_pos_of_typeWeight_pos
    (fun _ _ hsum _ hne0 ↦ ternaryTypeWeightW_pos hk hn hsum fun ⟨ha, hc⟩ ↦
      hne0 (Prod.ext ha hc)) hγ hne

end Papers.arxiv_2509_26493
