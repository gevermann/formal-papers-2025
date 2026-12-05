module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2504_11656.TreeConstruction

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Additive-to-Tree Upper Bound on Short Leaf-to-Leaf Path Lengths

This module formalizes Section 3.2 ("Upper bound on path lengths in `[N]`"), the poly-sublinear
upper bound on short leaf-to-leaf path lengths in 1--3 trees, the resulting disproof of
Conjecture 6.4 of Narins, Pokrovskiy, and Szabó, and the Section 5 Ruzsa triangle inequality
limitation in Di Braccio, Katsamaktsis, Ma, Malekshahian, and Zhao, *Leaf-to-leaf paths and
cycles in degree-critical graphs* (arXiv:2504.11656):

1. **Graph transfer to `Fin n` (`exists_fin_oneThreeTree_of_card_eq`)**: transfers any finite
   1--3 tree of cardinality `n` to `SimpleGraph (Fin n)` while preserving `IsOneThreeTree` and
   all leaf-to-leaf path-length finsets.
2. **Additive-to-tree reduction (`prop_additive_to_tree`)**: given integer sets `U, V ⊆ ℤ` with
   `U + V ⊆ [1, m] ⊆ U - V`, `|U + V| = m ^ β` (`0 < β < 1`), and `m ^ (1 - β) ≥ 4`, constructs
   for every even `n ≥ M = ⌊m ^ (2 - β)⌋` an `n`-vertex 1--3 tree with at most
   `26 * M ^ (1 / (2 - β))` distinct leaf-to-leaf path lengths in `[0, M]` (and in `[1, M]`).
3. **Base-13 Ruzsa digit sets and poly-sublinear upper bound (`ruzsaBaseX`, `ruzsaBaseY`,
   `baseThirteenDigits`, `ruzsaU`, `ruzsaV`, `upperBoundExponent`,
   `exists_oneThreeTree_leafToLeafPathLengthsIn_le`, `thm_upper_bound_lengths`)**: builds
   `U_k, V_k ⊆ ℤ` with `U_k + V_k ⊆ [1, 13 ^ k] = U_k - V_k` and `|U_k + V_k| = 10 ^ k`, proving
   that for `c = (2 - log 10 / log 13)⁻¹ ∈ (0, 1)`, every `N ≥ 1` and even `n ≥ N` admit an
   `n`-vertex 1--3 tree with at most `500 * N ^ c` distinct leaf-to-leaf path lengths in `[0, N]`.
4. **Disproof of Conjecture 6.4 of Narins–Pokrovskiy–Szabó (`not_npsz_small_lengths`)**: no
   constant `α > 0` and function `N : ℕ → ℕ` tending to infinity can force every `n`-vertex 1--3
   tree to contain at least `α * N(n)` distinct leaf-to-leaf path lengths in `[0, N(n)]`.
5. **Ruzsa triangle / Plünnecke–Ruzsa limitation (`card_sub_sq_le_card_add_cube`,
   `rpow_two_thirds_card_sub_le_card_add`, `two_thirds_le_beta_of_additive_cover`,
   `two_thirds_le_beta_of_prop_hypotheses`)**: proves `|U - V| ^ 2 ≤ |U + V| ^ 3` in any
   commutative group and deduces `β ≥ 2 / 3` and `1 / (2 - β) ≥ 3 / 4` under the additive-cover
   hypotheses.

## Main declarations

- `exists_fin_oneThreeTree_of_card_eq`
- `prop_additive_to_tree`
- `ruzsaBaseX`, `ruzsaBaseY`, `baseThirteenDigits`, `ruzsaU`, `ruzsaV`
- `mem_ruzsaU_iff`, `mem_ruzsaV_iff`, `ruzsaU_sub_ruzsaV`, `ruzsaU_add_ruzsaV_subset`,
  `card_ruzsaU_add_ruzsaV`
- `upperBoundExponent`, `upperBoundExponent_pos`, `upperBoundExponent_lt_one`
- `exists_oneThreeTree_leafToLeafPathLengthsIn_le`, `thm_upper_bound_lengths`
- `not_npsz_small_lengths`
- `card_sub_sq_le_card_add_cube`, `rpow_two_thirds_card_sub_le_card_add`,
  `two_thirds_le_beta_of_additive_cover`, `two_thirds_le_beta_of_prop_hypotheses`

## Source correspondence

Corresponds to `main.tex`:
- Conjecture `\label{conj:smalllengths}` (lines 158–160): `not_npsz_small_lengths`.
- Theorem `\label{thm:upper-bound-lengths}` (lines 165–171, 566–585):
  `upperBoundExponent`, `exists_oneThreeTree_leafToLeafPathLengthsIn_le`,
  `thm_upper_bound_lengths`.
- Proposition `\label{prop:additive-to-tree}` (lines 499–564): `prop_additive_to_tree`.
- Section 5 Ruzsa triangle inequality remark (lines 1003–1004):
  `card_sub_sq_le_card_add_cube`, `rpow_two_thirds_card_sub_le_card_add`,
  `two_thirds_le_beta_of_additive_cover`, `two_thirds_le_beta_of_prop_hypotheses`.

## Formalization Notes

In the proof of Proposition `\label{prop:additive-to-tree}` (Case 3, line 555 of `main.tex`),
the distance from `v_0` to a leaf in `T_j` (`1 ≤ j < t`) is written as `a_{(j)_m^*} + j + 1 =
2 u_{(j)_m^*} + 1 + ℓ_j m`; since leaves of `T_j` lie at distance `a_{(j)_m^*} - 1` from the
subtree root `r_j`, the exact distance is `a_{(j)_m^*} + j = 2 u_{(j)_m^*} + ℓ_j m` (without
`+ 1`), which has the same cardinality bound `≤ |U + V| * (2 M / m) ≤ 2 m`.
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph
open scoped Pointwise

/-! ### 1. Graph Transfer to `SimpleGraph (Fin n)` -/

section Transfer

/-- Transfers any finite 1--3 tree `G` on `W` with `Fintype.card W = n` to an isomorphic 1--3
tree on `Fin n` with decidable adjacency, preserving all leaf-to-leaf path-length finsets. -/
theorem exists_fin_oneThreeTree_of_card_eq {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {n : ℕ} (hn : Fintype.card W = n) (hG : IsOneThreeTree G) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsOneThreeTree T ∧
      leafToLeafPathLengths T = leafToLeafPathLengths G ∧
      (∀ N, leafToLeafPathLengthsIn T N = leafToLeafPathLengthsIn G N) ∧
      (∀ N, leafToLeafPathLengthsPosIn T N = leafToLeafPathLengthsPosIn G N) := by
  let e : W ≃ Fin n := (Fintype.equivFin W).trans (finCongr hn)
  let T : SimpleGraph (Fin n) := G.comap e.symm
  let inst : DecidableRel T.Adj := Classical.decRel T.Adj
  let iso : G ≃g T :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b; change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp }
  exact ⟨T, inst, (@iso_isOneThreeTree_iff _ _ G T _ _ _ inst iso).mp hG,
    (@iso_leafToLeafPathLengths_eq _ _ G T _ _ _ inst iso).symm,
    fun N ↦ (@iso_leafToLeafPathLengthsIn_eq _ _ G T _ _ _ inst iso N).symm,
    fun N ↦ (@iso_leafToLeafPathLengthsPosIn_eq _ _ G T _ _ _ inst iso N).symm⟩

private lemma card_leafToLeafPathLengthsPosIn_le_in {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) :
    (leafToLeafPathLengthsPosIn G N).card ≤ (leafToLeafPathLengthsIn G N).card :=
  Finset.card_le_card fun _ hl ↦
    let ⟨h1, _, h3⟩ := mem_leafToLeafPathLengthsPosIn_iff.mp hl
    mem_leafToLeafPathLengthsIn_iff.mpr ⟨h1, h3⟩

private lemma card_leafToLeafPathLengthsIn_mono {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    (leafToLeafPathLengthsIn G N₁).card ≤ (leafToLeafPathLengthsIn G N₂).card :=
  Finset.card_le_card fun _ hl ↦
    let ⟨h1, h2⟩ := mem_leafToLeafPathLengthsIn_iff.mp hl
    mem_leafToLeafPathLengthsIn_iff.mpr ⟨h1, le_trans h2 hN⟩

private lemma card_leafToLeafPathLengthsIn_le_succ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) :
    (leafToLeafPathLengthsIn G N).card ≤ N + 1 :=
  (Finset.card_le_card (t := Finset.range (N + 1)) fun _ hl ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_leafToLeafPathLengthsIn_iff.mp hl).2)).trans_eq
    (Finset.card_range _)

end Transfer

/-! ### 2. Additive-to-Tree Upper Bound Reduction -/

section AdditiveToTree

private lemma add_div_le_add_div_add_one (a M : ℕ) {m : ℕ} (hm : 0 < m) :
    (a + M) / m ≤ a / m + M / m + 1 := by
  have hlt_mul : ∀ x : ℕ, x < (x / m + 1) * m := fun x ↦ by
    rw [add_one_mul]; have := Nat.mod_lt x hm
    have : x / m * m + x % m = x := by rw [mul_comm, Nat.div_add_mod]
    omega
  have hlt : a + M < (a / m + M / m + 2) * m :=
    (Nat.add_lt_add (hlt_mul a) (hlt_mul M)).trans_eq (by ring)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hlt)

private lemma card_image_prod_bound {α β γ : Type*} [DecidableEq γ]
    {A : Finset α} {B : Finset β} (f : α × β → γ) {s q K : ℕ}
    (hA : A.card ≤ s) (hB : B.card ≤ q) (hsq : s * q ≤ K) :
    ((A ×ˢ B).image f).card ≤ K :=
  (Finset.card_image_le.trans (Finset.card_product A B).le).trans
    ((Nat.mul_le_mul hA hB).trans hsq)

private lemma mem_union8 {α : Type*} [DecidableEq α]
    {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Finset α} {z : α}
    (h : z ∈ A₁ ∨ z ∈ A₂ ∨ z ∈ A₃ ∨ z ∈ A₄ ∨ z ∈ A₅ ∨ z ∈ A₆ ∨ z ∈ A₇ ∨ z ∈ A₈) :
    z ∈ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ ∪ A₇ ∪ A₈ := by
  simp only [Finset.mem_union]; tauto

private lemma card_union8_le {α : Type*} [DecidableEq α]
    (A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Finset α) :
    (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ ∪ A₇ ∪ A₈).card ≤
      A₁.card + A₂.card + A₃.card + A₄.card + A₅.card + A₆.card + A₇.card + A₈.card := by
  have u1 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ ∪ A₇) A₈
  have u2 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆) A₇
  have u3 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) A₆
  have u4 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
  have u5 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
  have u6 := Finset.card_union_le (A₁ ∪ A₂) A₃
  have u7 := Finset.card_union_le A₁ A₂
  omega

/-- Given sets `U, V ⊆ ℤ` with `U + V ⊆ [1, m] ⊆ U - V`, `|U + V| = m ^ β` (`0 < β < 1`), and
`4 ≤ m ^ (1 - β)`, for every even `n ≥ M = ⌊m ^ (2 - β)⌋` there exists an `n`-vertex 1--3 tree on
`Fin n` having at most `26 * M ^ (1 / (2 - β))` distinct leaf-to-leaf path lengths in `[0, M]`
(and in `[1, M]`). -/
theorem prop_additive_to_tree {m : ℕ} (hm : 1 ≤ m) {U V : Set ℤ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsum_sub : U + V ⊆ Set.Icc (1 : ℤ) (m : ℤ))
    (hsub_diff : Set.Icc (1 : ℤ) (m : ℤ) ⊆ U - V)
    (hcard_sum : ((U + V).ncard : ℝ) = (m : ℝ) ^ β)
    {n : ℕ} (hn_ge : Nat.floor ((m : ℝ) ^ (2 - β)) ≤ n) (hne : Even n)
    (hm4 : 4 ≤ (m : ℝ) ^ (1 - β)) :
    let M := Nat.floor ((m : ℝ) ^ (2 - β))
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsOneThreeTree T ∧
      ((leafToLeafPathLengthsPosIn T M).card : ℝ) ≤ 26 * (M : ℝ) ^ (1 / (2 - β)) ∧
      ((leafToLeafPathLengthsIn T M).card : ℝ) ≤ 26 * (M : ℝ) ^ (1 / (2 - β)) := by
  classical
  intro M
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm4_nat : 4 ≤ m := by
    have hle := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith : 1 - β ≤ 1)
    rw [Real.rpow_one] at hle; exact_mod_cast le_trans hm4 hle
  have hpow2 : (4 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ (2 - β) := by
    rw [show (2 : ℝ) - β = (1 - β) + 1 by ring, Real.rpow_add hm_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hm4 (Nat.cast_nonneg m)
  have h4m_le_M : 4 * m ≤ M := Nat.le_floor (by exact_mod_cast hpow2)
  have hn4 : 4 ≤ n := by omega
  have h4_le_div : 4 ≤ M / m := (Nat.le_div_iff_mul_le hm0).mpr h4m_le_M
  -- Finite sumset `S` and representation `(u k, v k)` of `1, ..., m`.
  have hfin_sum : (U + V).Finite := (Set.finite_Icc (1 : ℤ) (m : ℤ)).subset hsum_sub
  let S : Finset ℤ := hfin_sum.toFinset
  have hS_card : (S.card : ℝ) = (m : ℝ) ^ β := by
    rw [← Set.ncard_eq_toFinset_card (U + V) hfin_sum, hcard_sum]
  have hex_uv : ∀ k : Fin m, ∃ x ∈ U, ∃ y ∈ V, x - y = (k.val : ℤ) + 1 := fun k ↦ by
    simpa [Set.mem_sub] using hsub_diff ⟨by omega, by have := k.isLt; omega⟩
  let u : Fin m → ℤ := fun k ↦ (hex_uv k).choose
  let v : Fin m → ℤ := fun k ↦ (hex_uv k).choose_spec.2.choose
  have hu_mem : ∀ k, u k ∈ U := fun k ↦ (hex_uv k).choose_spec.1
  have hv_mem : ∀ k, v k ∈ V := fun k ↦ (hex_uv k).choose_spec.2.choose_spec.1
  have huv_sub : ∀ k : Fin m, u k - v k = (k.val : ℤ) + 1 :=
    fun k ↦ (hex_uv k).choose_spec.2.choose_spec.2
  have huv_mem_S : ∀ k₁ k₂ : Fin m, u k₁ + v k₂ ∈ S := fun k₁ k₂ ↦
    hfin_sum.mem_toFinset.mpr (Set.add_mem_add (hu_mem k₁) (hv_mem k₂))
  have huv_bounds : ∀ k₁ k₂ : Fin m, 1 ≤ u k₁ + v k₂ ∧ u k₁ + v k₂ ≤ (m : ℤ) := fun k₁ k₂ ↦
    hsum_sub (Set.add_mem_add (hu_mem k₁) (hv_mem k₂))
  let a : Fin m → ℕ := fun k ↦ (u k + v k).toNat
  have ha_int : ∀ k : Fin m, (a k : ℤ) = u k + v k := fun k ↦
    Int.toNat_of_nonneg (by have := (huv_bounds k k).1; omega)
  have ha : ∀ k : Fin m, 1 ≤ a k := fun k ↦ by have := (huv_bounds k k).1; have := ha_int k; omega
  have ha_le : ∀ k : Fin m, a k ≤ m := fun k ↦ by
    have := (huv_bounds k k).2; have := ha_int k; omega
  let k0 : Fin m := ⟨0, hm0⟩
  have hcard_u : (Finset.univ.image u).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (· + v k0) (fun z hz ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ by dsimp at h; omega)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact Finset.mem_coe.mpr (huv_mem_S k k0)
  have hcard_v : (Finset.univ.image v).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (u k0 + ·) (fun z hz ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ by dsimp at h; omega)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact Finset.mem_coe.mpr (huv_mem_S k0 k)
  have hprod_bound : S.card * (M / m + 2) ≤ 2 * m := by
    have hq_real : ((M / m + 2 : ℕ) : ℝ) ≤ 2 * ((M : ℝ) / (m : ℝ)) := by
      calc ((M / m + 2 : ℕ) : ℝ) ≤ ((2 * (M / m) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        _ = 2 * ((M / m : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 2 * ((M : ℝ) / (m : ℝ)) := by gcongr; exact Nat.cast_div_le
    have hM_le : (M : ℝ) ≤ (m : ℝ) ^ (2 - β) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc (S.card : ℝ) * ((M / m + 2 : ℕ) : ℝ)
        ≤ (m : ℝ) ^ β * (2 * ((m : ℝ) ^ (2 - β) / (m : ℝ))) := by
          rw [hS_card]
          exact mul_le_mul_of_nonneg_left (hq_real.trans (by gcongr)) (by positivity)
      _ = 2 * ((m : ℝ) ^ (β + (2 - β)) / (m : ℝ)) := by rw [Real.rpow_add hm_pos]; ring
      _ = 2 * (m : ℝ) := by
          rw [show β + (2 - β) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          field_simp [hm_pos.ne']
  -- Periodic tree and cyclic residue/quotient identities.
  let T₀ := periodicBinaryTree hm0 a n
  let t := truncLen hm0 a n
  let L := Nat.log 2 (lastTreeSize hm0 a n)
  let res : ℕ → Fin m := fun idx ↦ ⟨idx % m, Nat.mod_lt _ hm0⟩
  have hcyc_eq : ∀ idx : ℕ, cyclicA hm0 a (idx + 1) = a (res idx) := fun idx ↦ by
    simp [cyclicA_def, res]
  have hidx_decomp : ∀ idx : ℕ, (idx : ℤ) = (res idx).val + (idx / m : ℕ) * (m : ℤ) := fun idx ↦ by
    have h : idx % m + idx / m * m = idx := by rw [mul_comm (idx / m), add_comm, Nat.div_add_mod]
    dsimp [res]; exact_mod_cast h.symm
  have hcyc_add : ∀ idx : ℕ, (cyclicA hm0 a (idx + 1) : ℤ) + ((idx : ℤ) + 1) =
      2 * u (res idx) + (idx / m : ℕ) * (m : ℤ) := fun idx ↦ by
    rw [hcyc_eq, ha_int, hidx_decomp idx]; have := huv_sub (res idx); linarith
  have hcyc_sub : ∀ idx : ℕ, (cyclicA hm0 a (idx + 1) : ℤ) - ((idx : ℤ) + 1) =
      2 * v (res idx) - (idx / m : ℕ) * (m : ℤ) := fun idx ↦ by
    rw [hcyc_eq, ha_int, hidx_decomp idx]; have := huv_sub (res idx); linarith
  -- Covering finsets for `(l : ℤ)` across all leaf-to-leaf cases.
  let Q0 : Finset ℕ := Finset.Icc 0 (M / m)
  let i2 : ℕ := (t - 1) - M
  let Q2 : Finset ℕ := Finset.Icc (i2 / m) (i2 / m + (M / m + 1))
  let i4 : ℕ := t - M
  let Q4 : Finset ℕ := Finset.Icc (i4 / m) (i4 / m + (M / m + 1))
  let F_same : Finset ℤ := Finset.Icc 0 (2 * (m : ℤ) - 2)
  let F1 : Finset ℤ := (S ×ˢ Q0).image fun p ↦ 2 * p.1 + (p.2 : ℤ) * m
  let F2a : Finset ℤ := ((Finset.univ.image v) ×ˢ Q2).image
    fun p ↦ 2 * p.1 - (p.2 : ℤ) * m + (t : ℤ) + (L : ℤ)
  let F2b : Finset ℤ := ((Finset.univ.image v) ×ˢ Q2).image
    fun p ↦ 2 * p.1 - (p.2 : ℤ) * m + (t : ℤ) + (L : ℤ) + 1
  let F3_main : Finset ℤ := ((Finset.univ.image u) ×ˢ Q0).image fun p ↦ 2 * p.1 + (p.2 : ℤ) * m
  let F3_extra : Finset ℤ := {(t : ℤ) + 1, (t : ℤ) + (L : ℤ), (t : ℤ) + (L : ℤ) + 1}
  let F4_main : Finset ℤ := ((Finset.univ.image v) ×ˢ Q4).image
    fun p ↦ 2 * p.1 - (p.2 : ℤ) * m + (t : ℤ) + 1
  let F4_extra : Finset ℤ := {(L : ℤ) + 1, (L : ℤ) + 2}
  let F_all : Finset ℤ := F_same ∪ F1 ∪ F2a ∪ F2b ∪ F3_main ∪ F3_extra ∪ F4_main ∪ F4_extra
  have hsub_all : (leafToLeafPathLengthsIn T₀ M).image (Nat.cast : ℕ → ℤ) ⊆ F_all := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hl_mem, hl_le⟩ := mem_leafToLeafPathLengthsIn_iff.mp hl
    obtain ⟨w₁', hw₁', w₂', hw₂', hdist'⟩ :=
      (mem_leafToLeafPathLengths_iff_dist (isTree_periodicBinaryTree ha hn4 hne)).mp hl_mem
    obtain ⟨w₁, hw₁, w₂, hw₂, hsp_le, hl_eq⟩ :
        ∃ w₁ ∈ treeLeaves T₀, ∃ w₂ ∈ treeLeaves T₀,
          w₁.spineIdx ≤ w₂.spineIdx ∧
            (periodicBinaryTree hm0 a n).dist w₁ w₂ = l := by
      rcases le_total w₁'.spineIdx w₂'.spineIdx with hle | hle
      · exact ⟨w₁', hw₁', w₂', hw₂', hle, hdist'⟩
      · exact ⟨w₂', hw₂', w₁', hw₁', hle,
          (SimpleGraph.dist_comm (G := T₀) (u := w₂') (v := w₁')).trans hdist'⟩
    rw [← hl_eq] at hl_le ⊢
    have hleaf₁ := (mem_treeLeaves_periodicBinaryTree_iff ha hn4 hne w₁).mp hw₁
    have hleaf₂ := (mem_treeLeaves_periodicBinaryTree_iff ha hn4 hne w₂).mp hw₂
    rcases w₁ with _ | _ | ⟨i, _ | x⟩
    · rcases w₂ with _ | _ | ⟨j, _ | y⟩
      · rw [SimpleGraph.dist_self]
        exact mem_union8 (Or.inl <| Finset.mem_Icc.mpr ⟨by simp, by omega⟩)
      · exact mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| by
          rw [dist_periodicBinaryTree_spineStart_spineEnd ha hn4 hne]; simp [F3_extra, t])
      · cases hleaf₂
      · by_cases hjt : j.val + 1 < t
        · refine mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
            Finset.mem_image.mpr ⟨(u (res j.val), j.val / m), ?_, ?_⟩)
          · refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
            have hsp := spineIdx_sub_le_dist_periodicBinaryTree ha hn4 hne
              (u := .spineStart) (v := .branch j (some y)) (by simp)
            simp only [PeriodicTreeVert.spineIdx_spineStart,
              PeriodicTreeVert.spineIdx_branch, Nat.sub_zero] at hsp
            exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega : j.val ≤ M)⟩
          · rw [dist_periodicBinaryTree_spineStart_branch_leaf ha hn4 hne hjt hw₂]
            push_cast; exact (hcyc_add j.val).symm
        · have hjt_eq : j.val + 1 = t := by have := j.isLt; omega
          rcases dist_periodicBinaryTree_spineStart_branch_last_leaf ha hn4 hne hjt_eq hw₂ with
            hd | hd
          · exact mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| by
              rw [hd]; simp [F3_extra, t, L, add_assoc])
          · exact mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| by
              rw [hd]; simp [F3_extra, t, L])
    · rcases w₂ with _ | _ | ⟨j, _⟩
      · simp at hsp_le
      · rw [SimpleGraph.dist_self]
        exact mem_union8 (Or.inl <| Finset.mem_Icc.mpr ⟨by simp, by omega⟩)
      · simp only [PeriodicTreeVert.spineIdx_spineEnd,
          PeriodicTreeVert.spineIdx_branch] at hsp_le
        have := j.isLt; omega
    · cases hleaf₁
    · rcases w₂ with _ | _ | ⟨j, _ | y⟩
      · simp at hsp_le
      · by_cases hit : i.val + 1 < t
        · refine mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
            Finset.mem_image.mpr ⟨(v (res i.val), i.val / m), ?_, ?_⟩)
          · refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
            have hsp := spineIdx_sub_le_dist_periodicBinaryTree ha hn4 hne
              (u := .branch i (some x)) (v := .spineEnd) hsp_le
            simp only [PeriodicTreeVert.spineIdx_branch,
              PeriodicTreeVert.spineIdx_spineEnd] at hsp
            have hi_lo : i4 ≤ i.val := by dsimp [i4, t]; omega
            have hi_hi : i.val ≤ i4 + M := by have := i.isLt; dsimp [i4, t]; omega
            exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hi_lo,
              le_trans (Nat.div_le_div_right hi_hi) (add_div_le_add_div_add_one i4 M hm0)⟩
          · rw [dist_periodicBinaryTree_branch_leaf_spineEnd ha hn4 hne hit hw₁,
              Nat.cast_add, Nat.cast_sub (le_of_lt i.isLt)]
            have hsub := hcyc_sub i.val
            dsimp [F4_main, t]; push_cast at hsub ⊢; linarith
        · have hit_eq : i.val + 1 = t := by have := i.isLt; omega
          rcases dist_periodicBinaryTree_branch_last_leaf_spineEnd ha hn4 hne hit_eq hw₁ with
            hd | hd
          · exact mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              by rw [hd]; simp [F4_extra, L]; omega)
          · exact mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              by rw [hd]; simp [F4_extra, L])
      · cases hleaf₂
      · simp only [PeriodicTreeVert.spineIdx_branch] at hsp_le
        rcases eq_or_lt_of_le (by omega : i.val ≤ j.val) with hij_eq | hij_lt
        · have hij_fin : i = j := Fin.ext hij_eq
          subst hij_fin
          have hd_le := dist_periodicBinaryTree_branch_some_same_le ha hn4 hne i x y
          have hcyc_le : cyclicA hm0 a (i.val + 1) ≤ m := by rw [hcyc_eq]; exact ha_le _
          exact mem_union8 (Or.inl <| Finset.mem_Icc.mpr ⟨by positivity, by omega⟩)
        · by_cases hjt : j.val + 1 < t
          · have hd :=
              dist_periodicBinaryTree_branch_leaf_branch_leaf ha hn4 hne hij_lt hjt hw₁ hw₂
            have hqi_le : i.val / m ≤ j.val / m := Nat.div_le_div_right (le_of_lt hij_lt)
            have hd_int : ((periodicBinaryTree hm0 a n).dist
                  (.branch i (some x)) (.branch j (some y)) : ℤ) =
                2 * (u (res j.val) + v (res i.val)) + ((j.val / m - i.val / m : ℕ) : ℤ) * m := by
              rw [hd, Nat.cast_add, Nat.cast_add,
                Nat.cast_sub (le_of_lt hij_lt), Nat.cast_sub hqi_le]
              have := hcyc_sub i.val; have := hcyc_add j.val; linarith
            refine mem_union8 (Or.inr <| Or.inl <| Finset.mem_image.mpr
              ⟨(u (res j.val) + v (res i.val), j.val / m - i.val / m), ?_, hd_int.symm⟩)
            refine Finset.mem_product.mpr ⟨huv_mem_S _ _, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩⟩
            have := (huv_bounds (res j.val) (res i.val)).1
            have hq_mul : (j.val / m - i.val / m) * m ≤ M := by omega
            exact (Nat.le_div_iff_mul_le hm0).mpr hq_mul
          · have hjt_eq : j.val + 1 = t := by have := j.isLt; omega
            have hsp := spineIdx_sub_le_dist_periodicBinaryTree ha hn4 hne
              (u := .branch i (some x)) (v := .branch j (some y)) (by simp; omega)
            simp only [PeriodicTreeVert.spineIdx_branch] at hsp
            have hi_lo : i2 ≤ i.val := by dsimp [i2]; omega
            have hi_hi : i.val ≤ i2 + M := by dsimp [i2]; omega
            have hqi_mem : i.val / m ∈ Q2 := Finset.mem_Icc.mpr
              ⟨Nat.div_le_div_right hi_lo,
                le_trans (Nat.div_le_div_right hi_hi) (add_div_le_add_div_add_one i2 M hm0)⟩
            have hv_mem_img : v (res i.val) ∈ Finset.univ.image v :=
              Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have h1 := hcyc_sub i.val
            have hjt_int : (j.val : ℤ) + 1 = (t : ℤ) := by exact_mod_cast hjt_eq
            rcases dist_periodicBinaryTree_branch_leaf_branch_last_leaf ha hn4 hne hij_lt hjt_eq
                hw₁ hw₂ with hd | hd
            · refine mem_union8 (Or.inr <| Or.inr <| Or.inr <| Or.inl <|
                Finset.mem_image.mpr ⟨(v (res i.val), i.val / m),
                  Finset.mem_product.mpr ⟨hv_mem_img, hqi_mem⟩, ?_⟩)
              rw [hd, Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt hij_lt)]
              dsimp [F2b, t, L] at hjt_int ⊢; push_cast at h1 ⊢; linarith
            · refine mem_union8 (Or.inr <| Or.inr <| Or.inl <|
                Finset.mem_image.mpr ⟨(v (res i.val), i.val / m),
                  Finset.mem_product.mpr ⟨hv_mem_img, hqi_mem⟩, ?_⟩)
              rw [hd, Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt hij_lt)]
              dsimp [F2a, t, L] at hjt_int ⊢; push_cast at h1 ⊢; linarith
  -- Sum cardinalities (`≤ 13 * m`) and deduce `13 * m ≤ 26 * M ^ (1 / (2 - β))`.
  have hQ0 : Q0.card ≤ M / m + 2 := by simp [Q0]
  have hQ2 : Q2.card ≤ M / m + 2 := by simp [Q2]; omega
  have hQ4 : Q4.card ≤ M / m + 2 := by simp [Q4]; omega
  have hFsame : F_same.card ≤ 2 * m - 1 := by rw [Int.card_Icc]; omega
  have hF1 : F1.card ≤ 2 * m := card_image_prod_bound _ le_rfl hQ0 hprod_bound
  have hF2a : F2a.card ≤ 2 * m := card_image_prod_bound _ hcard_v hQ2 hprod_bound
  have hF2b : F2b.card ≤ 2 * m := card_image_prod_bound _ hcard_v hQ2 hprod_bound
  have hF3m : F3_main.card ≤ 2 * m := card_image_prod_bound _ hcard_u hQ0 hprod_bound
  have hF3e : F3_extra.card ≤ 3 := by
    dsimp [F3_extra]; exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
  have hF4m : F4_main.card ≤ 2 * m := card_image_prod_bound _ hcard_v hQ4 hprod_bound
  have hF4e : F4_extra.card ≤ 2 := by
    dsimp [F4_extra]; exact (Finset.card_insert_le _ _).trans (by simp)
  have hcard_T0 : (leafToLeafPathLengthsIn T₀ M).card ≤ 13 * m := by
    have hinj := (Finset.card_image_of_injective (leafToLeafPathLengthsIn T₀ M)
      (Nat.cast_injective (R := ℤ))).symm
    have hle := (Finset.card_le_card hsub_all).trans
      (card_union8_le F_same F1 F2a F2b F3_main F3_extra F4_main F4_extra)
    omega
  have h13m_le : 13 * (m : ℝ) ≤ 26 * (M : ℝ) ^ (1 / (2 - β)) := by
    have h2sub_pos : 0 < 2 - β := by linarith
    have hc_le1 : 1 / (2 - β) ≤ 1 := by rw [div_le_one h2sub_pos]; linarith
    have hpow_ge16 : (16 : ℝ) ≤ (m : ℝ) ^ (2 - β) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4_nat
      linarith
    have hfloor_gt : (m : ℝ) ^ (2 - β) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hm_div_two : (m : ℝ) / 2 ≤ (M : ℝ) ^ (1 / (2 - β)) := by
      have h2c_le : (2 : ℝ) ^ (1 / (2 - β)) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc_le1
      calc (m : ℝ) / 2
          ≤ (m : ℝ) / (2 : ℝ) ^ (1 / (2 - β)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) h2c_le
        _ = ((m : ℝ) ^ (2 - β)) ^ (1 / (2 - β)) / (2 : ℝ) ^ (1 / (2 - β)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg m),
              mul_one_div_cancel h2sub_pos.ne', Real.rpow_one]
        _ = ((m : ℝ) ^ (2 - β) / 2) ^ (1 / (2 - β)) :=
            (Real.div_rpow (by positivity) (by norm_num) _).symm
        _ ≤ (M : ℝ) ^ (1 / (2 - β)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    linarith
  obtain ⟨T, hdec, hT, -, hIn, hPosIn⟩ := exists_fin_oneThreeTree_of_card_eq T₀
    (card_periodicTreeVert hm0 a hn4) (isOneThreeTree_periodicBinaryTree ha hn4 hne)
  refine ⟨T, hdec, hT, ?_, ?_⟩
  · have hpos_le : (leafToLeafPathLengthsPosIn T M).card ≤ 13 * m := by
      rw [hPosIn]; exact (card_leafToLeafPathLengthsPosIn_le_in T₀ M).trans hcard_T0
    exact (Nat.cast_le.mpr hpos_le).trans (by push_cast; exact h13m_le)
  · rw [hIn]
    exact (Nat.cast_le.mpr hcard_T0).trans (by push_cast; exact h13m_le)

end AdditiveToTree

/-! ### 3. Base-13 Ruzsa Digit Sets and Poly-Sublinear Upper Bound -/

section Base13AndMainTheorem

/-- The base-13 digit finset `X = {1, 2, 5, 7}` in the Ruzsa-type difference-cover construction. -/
def ruzsaBaseX : Finset ℤ := {1, 2, 5, 7}

/-- The base-13 digit finset `Y = {-5, -4, -1, 1}` in the Ruzsa-type difference-cover
construction. -/
def ruzsaBaseY : Finset ℤ := {-5, -4, -1, 1}

theorem ruzsaBaseX_def : ruzsaBaseX = ({1, 2, 5, 7} : Finset ℤ) := by rfl

theorem ruzsaBaseY_def : ruzsaBaseY = ({-5, -4, -1, 1} : Finset ℤ) := by rfl

/-- The difference set `X - Y` covers `[0, 12]`. -/
theorem ruzsaBaseX_sub_ruzsaBaseY : ruzsaBaseX - ruzsaBaseY = Finset.Icc 0 12 := by decide

/-- Explicit elements of the sumset `X + Y = {-4, -3, -2, 0, 1, 2, 3, 4, 6, 8}`. -/
theorem ruzsaBaseX_add_ruzsaBaseY :
    ruzsaBaseX + ruzsaBaseY = ({-4, -3, -2, 0, 1, 2, 3, 4, 6, 8} : Finset ℤ) := by decide

/-- The sumset `X + Y` has cardinality `10`. -/
theorem card_ruzsaBaseX_add_ruzsaBaseY : (ruzsaBaseX + ruzsaBaseY).card = 10 := by decide

private lemma mem_ruzsaBaseX_add_ruzsaBaseY_bounds {s : ℤ} (hs : s ∈ ruzsaBaseX + ruzsaBaseY) :
    -4 ≤ s ∧ s ≤ 8 := by revert s; decide

/-- Unshifted `k`-digit base-13 finset `{∑_{i=0}^{k-1} d_i 13^i : d_i ∈ D}`. -/
def baseThirteenDigits (D : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | k + 1 => (baseThirteenDigits D k).image (13 * ·) + D

@[simp]
theorem baseThirteenDigits_zero (D : Finset ℤ) : baseThirteenDigits D 0 = {0} := by rfl

@[simp]
theorem baseThirteenDigits_succ (D : Finset ℤ) (k : ℕ) :
    baseThirteenDigits D (k + 1) = (baseThirteenDigits D k).image (13 * ·) + D := by rfl

/-- Exact digit-expansion characterization of `baseThirteenDigits D k`. -/
theorem mem_baseThirteenDigits_iff (D : Finset ℤ) (k : ℕ) (z : ℤ) :
    z ∈ baseThirteenDigits D k ↔
      ∃ x : Fin k → ℤ, (∀ i, x i ∈ D) ∧ z = ∑ i : Fin k, x i * (13 : ℤ) ^ i.val := by
  induction k generalizing z with
  | zero =>
      simp only [baseThirteenDigits_zero, Finset.mem_singleton, Fin.sum_univ_zero]
      exact ⟨fun hz ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  | succ k ih =>
      rw [baseThirteenDigits_succ, Finset.mem_add]
      constructor
      · rintro ⟨u', hu', d, hd, rfl⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨x', hx'D, rfl⟩ := (ih u).mp hu
        refine ⟨Fin.cons d x', fun i ↦ Fin.cases hd hx'D i, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ,
          pow_succ']
        have hmul : (∑ j : Fin k, x' j * (13 * (13 : ℤ) ^ j.val)) =
            13 * ∑ j : Fin k, x' j * (13 : ℤ) ^ j.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      · rintro ⟨x, hxD, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        let u := ∑ j : Fin k, x j.succ * (13 : ℤ) ^ j.val
        have hu : u ∈ baseThirteenDigits D k :=
          (ih u).mpr ⟨fun j ↦ x j.succ, fun j ↦ hxD j.succ, rfl⟩
        refine ⟨13 * u, Finset.mem_image_of_mem _ hu, x 0, hxD 0, ?_⟩
        have hmul : 13 * u = ∑ j : Fin k, x j.succ * (13 * (13 : ℤ) ^ j.val) := by
          dsimp [u]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        linarith

/-- Shifted `k`-digit Ruzsa finset `U_k = {∑_{i=0}^{k-1} x_i 13^i : x_i ∈ X} + (13^k - 1)/6 + 1`. -/
def ruzsaU (k : ℕ) : Finset ℤ :=
  (baseThirteenDigits ruzsaBaseX k).image (· + (((13 : ℤ) ^ k - 1) / 6 + 1))

/-- Shifted `k`-digit Ruzsa finset `V_k = {∑_{i=0}^{k-1} y_i 13^i : y_i ∈ Y} + (13^k - 1)/6`. -/
def ruzsaV (k : ℕ) : Finset ℤ :=
  (baseThirteenDigits ruzsaBaseY k).image (· + (((13 : ℤ) ^ k - 1) / 6))

/-- Membership characterization of `ruzsaU k` matching the explicit base-13 digit formula. -/
theorem mem_ruzsaU_iff (k : ℕ) (z : ℤ) :
    z ∈ ruzsaU k ↔
      ∃ x : Fin k → ℤ, (∀ i, x i ∈ ruzsaBaseX) ∧
        z = (∑ i : Fin k, x i * (13 : ℤ) ^ i.val) + ((13 : ℤ) ^ k - 1) / 6 + 1 := by
  simp only [ruzsaU, Finset.mem_image, mem_baseThirteenDigits_iff]
  constructor
  · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by ring⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, by ring⟩

/-- Membership characterization of `ruzsaV k` matching the explicit base-13 digit formula. -/
theorem mem_ruzsaV_iff (k : ℕ) (z : ℤ) :
    z ∈ ruzsaV k ↔
      ∃ y : Fin k → ℤ, (∀ i, y i ∈ ruzsaBaseY) ∧
        z = (∑ i : Fin k, y i * (13 : ℤ) ^ i.val) + ((13 : ℤ) ^ k - 1) / 6 := by
  simp only [ruzsaV, Finset.mem_image, mem_baseThirteenDigits_iff]
  constructor
  · rintro ⟨v, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩

private lemma twelve_dvd_pow_thirteen_sub_one (k : ℕ) : (12 : ℤ) ∣ ((13 : ℤ) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih => obtain ⟨d, hd⟩ := ih; exact ⟨13 * d + 1, by rw [pow_succ']; linarith⟩

private lemma image_mul_add_add_image_mul_add (A B C D : Finset ℤ) :
    (A.image (13 * ·) + C) + (B.image (13 * ·) + D) = (A + B).image (13 * ·) + (C + D) := by
  ext z; simp only [Finset.mem_add, Finset.mem_image]; constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, d, hd, rfl⟩, rfl⟩
    exact ⟨13 * (a + b), ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, c + d, ⟨c, hc, d, hd, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    exact ⟨13 * a + c, ⟨13 * a, ⟨a, ha, rfl⟩, c, hc, rfl⟩,
      13 * b + d, ⟨13 * b, ⟨b, hb, rfl⟩, d, hd, rfl⟩, by ring⟩

private lemma image_mul_add_sub_image_mul_add (A B C D : Finset ℤ) :
    (A.image (13 * ·) + C) - (B.image (13 * ·) + D) = (A - B).image (13 * ·) + (C - D) := by
  ext z; simp only [Finset.mem_add, Finset.mem_sub, Finset.mem_image]; constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, d, hd, rfl⟩, rfl⟩
    exact ⟨13 * (a - b), ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, c - d, ⟨c, hc, d, hd, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    exact ⟨13 * a + c, ⟨13 * a, ⟨a, ha, rfl⟩, c, hc, rfl⟩,
      13 * b + d, ⟨13 * b, ⟨b, hb, rfl⟩, d, hd, rfl⟩, by ring⟩

private lemma raw_sub_eq (k : ℕ) :
    baseThirteenDigits ruzsaBaseX k - baseThirteenDigits ruzsaBaseY k =
      Finset.Icc 0 ((13 : ℤ) ^ k - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [baseThirteenDigits_succ, baseThirteenDigits_succ, image_mul_add_sub_image_mul_add, ih,
        ruzsaBaseX_sub_ruzsaBaseY]
      ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_Icc]; constructor
      · rintro ⟨_, ⟨q, ⟨hq0, hq1⟩, rfl⟩, r, ⟨hr0, hr1⟩, rfl⟩
        exact ⟨by omega, by rw [pow_succ']; omega⟩
      · rintro ⟨hz0, hz1⟩
        exact ⟨13 * (z / 13), ⟨z / 13, ⟨by omega, by rw [pow_succ'] at hz1; omega⟩, rfl⟩,
          z % 13, ⟨by omega, by omega⟩, by omega⟩

private lemma raw_add_bounds (k : ℕ) {z : ℤ}
    (hz : z ∈ baseThirteenDigits ruzsaBaseX k + baseThirteenDigits ruzsaBaseY k) :
    -4 * (((13 : ℤ) ^ k - 1) / 12) ≤ z ∧ z ≤ 8 * (((13 : ℤ) ^ k - 1) / 12) := by
  induction k generalizing z with
  | zero =>
      have : z = 0 := by simpa using hz
      subst this; simp
  | succ k ih =>
      rw [baseThirteenDigits_succ, baseThirteenDigits_succ, image_mul_add_add_image_mul_add] at hz
      obtain ⟨w', hw', s, hs, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨hw1, hw2⟩ := ih hw
      obtain ⟨hs1, hs2⟩ := mem_ruzsaBaseX_add_ruzsaBaseY_bounds hs
      obtain ⟨d, hd⟩ := twelve_dvd_pow_thirteen_sub_one k
      have hd1 : ((13 : ℤ) ^ k - 1) / 12 = d := by rw [hd]; omega
      have hd2 : ((13 : ℤ) ^ (k + 1) - 1) / 12 = 13 * d + 1 := by
        rw [pow_succ', show 13 * (13 : ℤ) ^ k - 1 = 12 * (13 * d + 1) by linarith]; omega
      rw [hd1] at hw1 hw2; rw [hd2]; omega

private lemma raw_add_card (k : ℕ) :
    (baseThirteenDigits ruzsaBaseX k + baseThirteenDigits ruzsaBaseY k).card = 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [baseThirteenDigits_succ, baseThirteenDigits_succ, image_mul_add_add_image_mul_add]
      let raw := baseThirteenDigits ruzsaBaseX k + baseThirteenDigits ruzsaBaseY k
      have heq : raw.image (13 * ·) + (ruzsaBaseX + ruzsaBaseY) =
          (raw ×ˢ (ruzsaBaseX + ruzsaBaseY)).image (fun p ↦ 13 * p.1 + p.2) := by
        ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, s, hs, rfl⟩; exact ⟨w, s, ⟨hw, hs⟩, rfl⟩
        · rintro ⟨w, s, ⟨hw, hs⟩, rfl⟩; exact ⟨13 * w, ⟨w, hw, rfl⟩, s, hs, rfl⟩
      rw [heq, Finset.card_image_of_injOn, Finset.card_product, ih,
        card_ruzsaBaseX_add_ruzsaBaseY, pow_succ]
      intro ⟨w₁, s₁⟩ h₁ ⟨w₂, s₂⟩ h₂ hfeq; dsimp at hfeq
      obtain ⟨_, _⟩ := mem_ruzsaBaseX_add_ruzsaBaseY_bounds
        (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2
      obtain ⟨_, _⟩ := mem_ruzsaBaseX_add_ruzsaBaseY_bounds
        (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).2
      exact Prod.ext (by omega) (by omega)

/-- The shifted `k`-digit Ruzsa sets satisfy `U_k - V_k = [1, 13 ^ k]`. -/
theorem ruzsaU_sub_ruzsaV (k : ℕ) :
    ruzsaU k - ruzsaV k = Finset.Icc 1 ((13 : ℤ) ^ k) := by
  have hshift : ruzsaU k - ruzsaV k =
      (baseThirteenDigits ruzsaBaseX k - baseThirteenDigits ruzsaBaseY k).image (· + 1) := by
    ext z; simp only [ruzsaU, ruzsaV, Finset.mem_sub, Finset.mem_image]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨u - v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨u + (((13 : ℤ) ^ k - 1) / 6 + 1), ⟨u, hu, rfl⟩,
        v + ((13 : ℤ) ^ k - 1) / 6, ⟨v, hv, rfl⟩, by ring⟩
  rw [hshift, raw_sub_eq]; ext z; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨_, ⟨_, _⟩, _⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨z - 1, ⟨by omega, by omega⟩, by omega⟩⟩

/-- The shifted `k`-digit Ruzsa sumset satisfies `U_k + V_k ⊆ [1, 13 ^ k]`. -/
theorem ruzsaU_add_ruzsaV_subset (k : ℕ) :
    ruzsaU k + ruzsaV k ⊆ Finset.Icc 1 ((13 : ℤ) ^ k) := by
  intro z hz
  simp only [ruzsaU, ruzsaV, Finset.mem_add, Finset.mem_image] at hz
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := hz
  obtain ⟨hb1, hb2⟩ := raw_add_bounds k (Finset.add_mem_add hu hv)
  obtain ⟨d, hd⟩ := twelve_dvd_pow_thirteen_sub_one k
  have hd12 : ((13 : ℤ) ^ k - 1) / 12 = d := by rw [hd]; omega
  have hd6 : ((13 : ℤ) ^ k - 1) / 6 = 2 * d := by rw [hd]; omega
  rw [hd12] at hb1 hb2; rw [Finset.mem_Icc, hd6]; omega

/-- The shifted `k`-digit Ruzsa sumset has cardinality `10 ^ k`. -/
theorem card_ruzsaU_add_ruzsaV (k : ℕ) :
    (ruzsaU k + ruzsaV k).card = 10 ^ k := by
  let s : ℤ := 2 * (((13 : ℤ) ^ k - 1) / 6) + 1
  have hshift : ruzsaU k + ruzsaV k =
      (baseThirteenDigits ruzsaBaseX k + baseThirteenDigits ruzsaBaseY k).image (· + s) := by
    ext z; simp only [ruzsaU, ruzsaV, Finset.mem_add, Finset.mem_image, s]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨u + (((13 : ℤ) ^ k - 1) / 6 + 1), ⟨u, hu, rfl⟩,
        v + ((13 : ℤ) ^ k - 1) / 6, ⟨v, hv, rfl⟩, by ring⟩
  rw [hshift, Finset.card_image_of_injective _ (add_left_injective s), raw_add_card]

/-- The explicit poly-sublinear upper-bound exponent `(2 - log₂ 10 / log₂ 13)⁻¹ ≈ 0.9073`. -/
noncomputable def upperBoundExponent : ℝ :=
  (2 - Real.logb 2 10 / Real.logb 2 13)⁻¹

theorem upperBoundExponent_def :
    upperBoundExponent = (2 - Real.logb 2 10 / Real.logb 2 13)⁻¹ := by rfl

/-- Ratio of base-2 logarithms equals ratio of natural logarithms in `upperBoundExponent`. -/
theorem upperBoundExponent_eq_inv_sub_log_div_log :
    upperBoundExponent = (2 - Real.log 10 / Real.log 13)⁻¹ := by
  rw [upperBoundExponent_def, Real.logb, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  congr 1; congr 1; field_simp [hlog2]

private lemma log_ten_div_log_thirteen_bounds :
    (8 : ℝ) / 9 < Real.log 10 / Real.log 13 ∧ Real.log 10 / Real.log 13 < 1 := by
  have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  refine ⟨?_, (div_lt_one hlog13).mpr (Real.log_lt_log (by norm_num) (by norm_num))⟩
  rw [div_lt_div_iff₀ (by norm_num) hlog13]
  have hlog := Real.log_lt_log (by positivity) (by norm_num : ((13 : ℝ) ^ (8 : ℕ)) < 10 ^ (9 : ℕ))
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

/-- The explicit exponent `upperBoundExponent` is strictly greater than `9 / 10`. -/
theorem nine_tenths_lt_upperBoundExponent : (9 : ℝ) / 10 < upperBoundExponent := by
  rw [upperBoundExponent_eq_inv_sub_log_div_log, ← one_div]
  obtain ⟨h1, h2⟩ := log_ten_div_log_thirteen_bounds
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- The explicit exponent `upperBoundExponent` is strictly positive. -/
theorem upperBoundExponent_pos : 0 < upperBoundExponent :=
  lt_trans (by norm_num) nine_tenths_lt_upperBoundExponent

/-- The explicit exponent `upperBoundExponent` is strictly less than `1`. -/
theorem upperBoundExponent_lt_one : upperBoundExponent < 1 := by
  rw [upperBoundExponent_eq_inv_sub_log_div_log]
  exact inv_lt_one_of_one_lt₀ (by linarith [log_ten_div_log_thirteen_bounds.2])

private lemma nat_log_two_sq_le (d : ℕ) : d ^ 2 ≤ 2 * 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
      match d with
      | 0 | 1 | 2 => decide
      | m + 3 =>
          have hid : (m + 4) ^ 2 + (m ^ 2 + 4 * m + 2) = 2 * (m + 3) ^ 2 := by ring
          calc (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by omega
            _ ≤ 2 * (2 * 2 ^ (m + 3)) := Nat.mul_le_mul_left 2 ih
            _ = 2 * 2 ^ (m + 4) := by rw [pow_succ']; ring

private lemma nat_log_two_le_two_mul_rpow {n : ℕ} (hn1 : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ) ^ upperBoundExponent := by
  let d := Nat.log 2 n
  have h1 : d ^ 2 ≤ 2 * n :=
    (nat_log_two_sq_le d).trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  have hsq : (d : ℝ) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    linarith
  have hd_sqrt : (d : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := le_of_sq_le_sq hsq (by positivity)
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ upperBoundExponent := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
      (le_of_lt (lt_trans (by norm_num : (1 : ℝ) / 2 < 9 / 10) nine_tenths_lt_upperBoundExponent))
  linarith

private lemma thirteen_pow_rpow_beta (k : ℕ) :
    let β₀ := Real.log 10 / Real.log 13
    (((13 ^ k : ℕ) : ℝ) ^ β₀ = ((10 ^ k : ℕ) : ℝ)) ∧
    (((13 ^ k : ℕ) : ℝ) ^ (1 - β₀) = (13 / 10 : ℝ) ^ k) ∧
    (((13 ^ k : ℕ) : ℝ) ^ (2 - β₀) = (169 / 10 : ℝ) ^ k) := by
  intro β₀
  have h13_pos : (0 : ℝ) < 13 := by norm_num
  have hlog13 : Real.log 13 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hbase : (13 : ℝ) ^ β₀ = 10 := by
    rw [Real.rpow_def_of_pos h13_pos]
    have : Real.log 13 * β₀ = Real.log 10 := by dsimp [β₀]; field_simp [hlog13]
    rw [this, Real.exp_log (by norm_num)]
  have hpow_eq : ∀ x : ℝ, ((13 ^ k : ℕ) : ℝ) ^ x = ((13 : ℝ) ^ x) ^ k := fun x ↦ by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact ⟨by rw [hpow_eq, hbase]; norm_cast,
    by rw [hpow_eq, Real.rpow_sub h13_pos, Real.rpow_one, hbase],
    by rw [hpow_eq, Real.rpow_sub h13_pos, show (13 : ℝ) ^ (2 : ℝ) = 169 by norm_num, hbase]⟩

/-- Explicit form of the poly-sublinear upper bound: for every `N ≥ 1` and every even `n ≥ 2`
(in particular every even `n ≥ N`), there exists an `n`-vertex 1--3 tree on `Fin n` with at most
`500 * N ^ upperBoundExponent` distinct leaf-to-leaf path lengths in `[0, N]` (and in `[1, N]`). -/
theorem exists_oneThreeTree_leafToLeafPathLengthsIn_le {N n : ℕ} (hN : 1 ≤ N) (hn2 : 2 ≤ n)
    (hne : Even n) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsOneThreeTree T ∧
      ((leafToLeafPathLengthsPosIn T N).card : ℝ) ≤ 500 * (N : ℝ) ^ upperBoundExponent ∧
      ((leafToLeafPathLengthsIn T N).card : ℝ) ≤ 500 * (N : ℝ) ^ upperBoundExponent := by
  let c := upperBoundExponent
  have hc_pos : 0 < c := upperBoundExponent_pos
  have hc_lt1 : c < 1 := upperBoundExponent_lt_one
  have hc9 : (9 : ℝ) / 10 < c := nine_tenths_lt_upperBoundExponent
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hNc_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ c := Real.one_le_rpow hN_ge1 hc_pos.le
  obtain ⟨T_ap, hdec_ap, hT_ap, -, hIn_ap, -⟩ :=
    exists_fin_oneThreeTree_of_card_eq (almostPerfectOneThreeTree n)
      (card_almostPerfectOneThreeTree_verts (by omega))
      (isOneThreeTree_almostPerfectOneThreeTree hn2 hne)
  have finish_with : ∀ (T : SimpleGraph (Fin n)) (inst : DecidableRel T.Adj),
      IsOneThreeTree T → ((leafToLeafPathLengthsIn T N).card : ℝ) ≤ 500 * (N : ℝ) ^ c →
      ∃ (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj),
        IsOneThreeTree T' ∧
        ((leafToLeafPathLengthsPosIn T' N).card : ℝ) ≤ 500 * (N : ℝ) ^ c ∧
        ((leafToLeafPathLengthsIn T' N).card : ℝ) ≤ 500 * (N : ℝ) ^ c :=
    fun T inst hT hle ↦ ⟨T, inst, hT,
      le_trans (Nat.cast_le.mpr (@card_leafToLeafPathLengthsPosIn_le_in _ _ T inst N)) hle, hle⟩
  by_cases hN_small : (N : ℝ) ≤ (169 / 10 : ℝ) ^ (5 : ℕ)
  · refine finish_with T_ap hdec_ap hT_ap ?_
    have hcard_le : ((leafToLeafPathLengthsIn T_ap N).card : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast @card_leafToLeafPathLengthsIn_le_succ _ _ T_ap hdec_ap N
    have hN_1subc : (N : ℝ) ^ (1 - c) ≤ 10 := by
      calc (N : ℝ) ^ (1 - c) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ ≤ ((10 : ℝ) ^ (7 : ℕ)) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (hN_small.trans (by norm_num)) (by norm_num)
        _ = (10 : ℝ) ^ (7 / 10 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (10 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 10 := Real.rpow_one 10
    have hN_le_10Nc : (N : ℝ) ≤ 10 * (N : ℝ) ^ c := by
      calc (N : ℝ) = (N : ℝ) ^ (1 - c + c) := by ring_nf; rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 - c) * (N : ℝ) ^ c := Real.rpow_add hN_pos _ _
        _ ≤ 10 * (N : ℝ) ^ c := mul_le_mul_of_nonneg_right hN_1subc (by positivity)
    linarith
  · push Not at hN_small
    have hex_k : ∃ k : ℕ, (N : ℝ) ≤ (169 / 10 : ℝ) ^ k :=
      ⟨N, (show (N : ℝ) ≤ (2 : ℝ) ^ N by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) N)⟩
    classical
    let k : ℕ := Nat.find hex_k
    have hk_spec : (N : ℝ) ≤ (169 / 10 : ℝ) ^ k := Nat.find_spec hex_k
    have hk6 : 6 ≤ k := by
      by_contra hlt
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 169 / 10) (by omega : k ≤ 5)]
    have hk_prev : (169 / 10 : ℝ) ^ (k - 1) < (N : ℝ) := by
      by_contra hle; push Not at hle; exact Nat.find_min hex_k (by omega : k - 1 < k) hle
    let β₀ : ℝ := Real.log 10 / Real.log 13
    obtain ⟨hβ_lo, hβ_hi⟩ := log_ten_div_log_thirteen_bounds
    obtain ⟨h13_β, h13_1β, h13_2β⟩ := thirteen_pow_rpow_beta k
    let M : ℕ := Nat.floor (((13 ^ k : ℕ) : ℝ) ^ (2 - β₀))
    have hN_le_M : N ≤ M := Nat.le_floor (by rw [h13_2β]; exact hk_spec)
    have hM_le_17N : (M : ℝ) ≤ (169 / 10 : ℝ) * (N : ℝ) := by
      calc (M : ℝ) ≤ ((13 ^ k : ℕ) : ℝ) ^ (2 - β₀) := Nat.floor_le (by positivity)
        _ = (169 / 10 : ℝ) * (169 / 10 : ℝ) ^ (k - 1) := by
            rw [h13_2β]; conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
        _ ≤ (169 / 10 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hk_prev.le (by norm_num)
    by_cases hnM : n < M
    · refine finish_with T_ap hdec_ap hT_ap ?_
      have hcard_ap : (leafToLeafPathLengthsIn T_ap N).card ≤ 2 * Nat.log 2 n + 2 := by
        rw [hIn_ap, leafToLeafPathLengthsIn_def]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (card_leafToLeafPathLengths_almostPerfectOneThreeTree_le hn2)
      have hn_le_17N : (n : ℝ) ≤ 17 * (N : ℝ) := by
        have : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt hnM)
        linarith
      have hlog_le : (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ) ^ c :=
        nat_log_two_le_two_mul_rpow (by omega)
      have hnc_le : (n : ℝ) ^ c ≤ 17 * (N : ℝ) ^ c := by
        calc (n : ℝ) ^ c ≤ (17 * (N : ℝ)) ^ c :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_17N hc_pos.le
          _ = (17 : ℝ) ^ c * (N : ℝ) ^ c := Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)
          _ ≤ 17 * (N : ℝ) ^ c := by
              gcongr
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 17) hc_lt1.le
      have hcast_ap : ((leafToLeafPathLengthsIn T_ap N).card : ℝ) ≤
          2 * (Nat.log 2 n : ℝ) + 2 := by exact_mod_cast hcard_ap
      linarith
    · have hM_le_n : M ≤ n := le_of_not_gt hnM
      let U : Set ℤ := (ruzsaU k : Set ℤ)
      let V : Set ℤ := (ruzsaV k : Set ℤ)
      have hsum_sub : U + V ⊆ Set.Icc (1 : ℤ) ((13 ^ k : ℕ) : ℤ) := by
        rw [← Finset.coe_add, Nat.cast_pow, Nat.cast_ofNat, ← Finset.coe_Icc]
        exact Finset.coe_subset.mpr (ruzsaU_add_ruzsaV_subset k)
      have hsub_diff : Set.Icc (1 : ℤ) ((13 ^ k : ℕ) : ℤ) ⊆ U - V := by
        rw [← Finset.coe_sub, Nat.cast_pow, Nat.cast_ofNat, ← Finset.coe_Icc, ruzsaU_sub_ruzsaV]
      have hcard_sum : ((U + V).ncard : ℝ) = ((13 ^ k : ℕ) : ℝ) ^ β₀ := by
        rw [← Finset.coe_add, Set.ncard_coe_finset, card_ruzsaU_add_ruzsaV, h13_β]
      have hm4 : 4 ≤ ((13 ^ k : ℕ) : ℝ) ^ (1 - β₀) := by
        rw [h13_1β]; exact le_trans (by norm_num : (4 : ℝ) ≤ (13 / 10) ^ (6 : ℕ))
          (pow_le_pow_right₀ (by norm_num) hk6)
      obtain ⟨T, hdec, hT, -, hTM⟩ := prop_additive_to_tree
        (Nat.one_le_pow k 13 (by omega)) (by linarith) hβ_hi hsum_sub hsub_diff
        hcard_sum hM_le_n hne hm4
      refine finish_with T hdec hT ?_
      have hc_eq : 1 / (2 - β₀) = c := by
        dsimp [c, β₀]; rw [upperBoundExponent_eq_inv_sub_log_div_log, one_div]
      rw [hc_eq] at hTM
      have hmono : ((leafToLeafPathLengthsIn T N).card : ℝ) ≤
          ((leafToLeafPathLengthsIn T M).card : ℝ) :=
        Nat.cast_le.mpr (@card_leafToLeafPathLengthsIn_mono _ _ T hdec N M hN_le_M)
      have hMc_le : 26 * (M : ℝ) ^ c ≤ 500 * (N : ℝ) ^ c := by
        calc 26 * (M : ℝ) ^ c ≤ 26 * ((169 / 10 : ℝ) * (N : ℝ)) ^ c := by gcongr
          _ = 26 * (169 / 10 : ℝ) ^ c * (N : ℝ) ^ c := by
              rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N), mul_assoc]
          _ ≤ 26 * (169 / 10 : ℝ) * (N : ℝ) ^ c := by
              gcongr
              simpa using Real.rpow_le_rpow_of_exponent_le
                (by norm_num : (1 : ℝ) ≤ 169 / 10) hc_lt1.le
          _ ≤ 500 * (N : ℝ) ^ c := by linarith
      exact le_trans hmono (le_trans hTM hMc_le)

/-- Poly-sublinear upper bound on short leaf-to-leaf path lengths in 1--3 trees: there exist
constants `c ∈ (0, 1)` and `C > 0` such that for every `N ≥ 1` and every even `n ≥ N`, there is an
`n`-vertex 1--3 tree on `Fin n` with at most `C * N ^ c` distinct leaf-to-leaf path lengths in
`[0, N]`. -/
theorem thm_upper_bound_lengths :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ C > (0 : ℝ),
      ∀ (N : ℕ), 1 ≤ N → ∀ (n : ℕ), N ≤ n → Even n →
        ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
          IsOneThreeTree T ∧
          ((leafToLeafPathLengthsIn T N).card : ℝ) ≤ C * (N : ℝ) ^ c := by
  refine ⟨upperBoundExponent, upperBoundExponent_pos, upperBoundExponent_lt_one, 500,
    by norm_num, fun N hN n hnN hne ↦ ?_⟩
  have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hne; omega
  obtain ⟨T, hdec, hT, -, hle⟩ := exists_oneThreeTree_leafToLeafPathLengthsIn_le hN hn2 hne
  exact ⟨T, hdec, hT, hle⟩

end Base13AndMainTheorem

/-! ### 4. Disproof of Conjecture 6.4 of Narins–Pokrovskiy–Szabó -/

section Disproof

/-- Disproof of the short-lengths conjecture of Narins, Pokrovskiy, and Szabó: there do not exist
`α > 0` and `N : ℕ → ℕ` tending to infinity such that every `n`-vertex 1--3 tree contains at
least `α * N(n)` distinct leaf-to-leaf path lengths in `[0, N(n)]`. -/
theorem not_npsz_small_lengths :
    ¬ ∃ α > (0 : ℝ), ∃ N : ℕ → ℕ, Filter.Tendsto N Filter.atTop Filter.atTop ∧
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        IsOneThreeTree T →
        α * (N n : ℝ) ≤ ((leafToLeafPathLengthsIn T (N n)).card : ℝ) := by
  rintro ⟨α, hα, N, hN_tendsto, hforall⟩
  let c := upperBoundExponent
  have hc_pos : 0 < c := upperBoundExponent_pos
  have hc_lt1 : c < 1 := upperBoundExponent_lt_one
  have h1subc : 0 < 1 - c := by linarith
  let K₀ : ℕ := Nat.ceil ((500 / α) ^ (1 / (1 - c))) + 2
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (hN_tendsto.eventually (Filter.eventually_ge_atTop K₀))
  let n : ℕ := 2 * (n₀ + 1)
  have hK_ge : K₀ ≤ N n := hn₀ n (by omega)
  have hNn1 : 1 ≤ N n := by dsimp [K₀] at hK_ge; omega
  obtain ⟨T, hdec, hT, -, hle⟩ := exists_oneThreeTree_leafToLeafPathLengthsIn_le hNn1
    (by omega : 2 ≤ n) ⟨n₀ + 1, by ring⟩
  have hlow : α * (N n : ℝ) ≤ ((leafToLeafPathLengthsIn T (N n)).card : ℝ) :=
    @hforall n T hdec hT
  have hgt_ceil : (500 / α) ^ (1 / (1 - c)) < (N n : ℝ) := by
    have h1 : (Nat.ceil ((500 / α) ^ (1 / (1 - c))) : ℝ) < (K₀ : ℝ) := by
      dsimp [K₀]; push_cast; linarith
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_of_lt_of_le h1 (Nat.cast_le.mpr hK_ge))
  have hdiv_lt : 500 / α < (N n : ℝ) ^ (1 - c) := by
    calc 500 / α = ((500 / α) ^ (1 / (1 - c))) ^ (1 - c) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1subc.ne', Real.rpow_one]
      _ < (N n : ℝ) ^ (1 - c) := Real.rpow_lt_rpow (by positivity) hgt_ceil h1subc
  have hNn_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict : 500 * (N n : ℝ) ^ c < α * (N n : ℝ) := by
    calc 500 * (N n : ℝ) ^ c
        < (α * (N n : ℝ) ^ (1 - c)) * (N n : ℝ) ^ c :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀' hα).mp hdiv_lt) (Real.rpow_pos_of_pos hNn_pos c)
      _ = α * ((N n : ℝ) ^ (1 - c) * (N n : ℝ) ^ c) := by ring
      _ = α * (N n : ℝ) := by
          rw [← Real.rpow_add hNn_pos, show 1 - c + c = 1 by ring, Real.rpow_one]
  linarith

end Disproof

/-! ### 5. Ruzsa Triangle / Plünnecke–Ruzsa Lower Bound on `β` -/

section RuzsaLowerBound

/-- For any two finsets `U, V` in an additive commutative group, `|U - V| ^ 2 ≤ |U + V| ^ 3`. -/
theorem card_sub_sq_le_card_add_cube {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V : Finset G) : (U - V).card ^ 2 ≤ (U + V).card ^ 3 := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  · have hpluenn : (V + V).card * U.card ≤ (U + V).card ^ 2 := by
      have hq := Finset.pluennecke_ruzsa_inequality_nsmul_add hU V 2
      rw [two_nsmul] at hq
      have hU_ne : (U.card : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
      have hq' : ((V + V).card : NNRat) * (U.card : NNRat) ≤ ((U + V).card : NNRat) ^ 2 := by
        calc ((V + V).card : NNRat) * (U.card : NNRat)
            ≤ ((U + V).card / U.card : NNRat) ^ 2 * U.card * U.card := by gcongr
          _ = ((U + V).card : NNRat) ^ 2 := by field_simp [hU_ne]
      exact_mod_cast hq'
    calc (U - V).card ^ 2
        = (U - V).card * (U - V).card := sq _
      _ ≤ (U - V).card * (V.card * U.card) :=
          Nat.mul_le_mul_left _ (by rw [mul_comm]; exact Finset.card_sub_le)
      _ = ((U - V).card * V.card) * U.card := (mul_assoc _ _ _).symm
      _ ≤ ((U + V).card * (V + V).card) * U.card :=
          Nat.mul_le_mul_right _ (Finset.ruzsa_triangle_inequality_sub_add_add U V V)
      _ = (U + V).card * ((V + V).card * U.card) := mul_assoc _ _ _
      _ ≤ (U + V).card * (U + V).card ^ 2 := Nat.mul_le_mul_left _ hpluenn
      _ = (U + V).card ^ 3 := by ring

/-- Real-exponent form `|U - V| ^ (2 / 3) ≤ |U + V|` of Ruzsa's sum-difference inequality. -/
theorem rpow_two_thirds_card_sub_le_card_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V : Finset G) : ((U - V).card : ℝ) ^ ((2 : ℝ) / 3) ≤ ((U + V).card : ℝ) := by
  have hsq : (((U - V).card : ℝ) ^ (2 : ℕ)) ≤ (((U + V).card : ℝ) ^ (3 : ℕ)) := by
    exact_mod_cast card_sub_sq_le_card_add_cube U V
  calc ((U - V).card : ℝ) ^ ((2 : ℝ) / 3)
      = (((U - V).card : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ (((U + V).card : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    _ = ((U + V).card : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

/-- Limitation of the additive-to-tree method via Ruzsa's sum-difference bound: for any `m ≥ 2`
and `U, V ⊆ ℤ` with `U + V ⊆ [1, m] ⊆ U - V` and `|U + V| = m ^ β` (`β < 2`), necessarily
`2 / 3 ≤ β` and `3 / 4 ≤ 1 / (2 - β)`. -/
theorem two_thirds_le_beta_of_additive_cover {m : ℕ} (hm : 2 ≤ m) {U V : Set ℤ} {β : ℝ}
    (hβ2 : β < 2)
    (hsum_sub : U + V ⊆ Set.Icc (1 : ℤ) (m : ℤ))
    (hsub_diff : Set.Icc (1 : ℤ) (m : ℤ) ⊆ U - V)
    (hcard_sum : ((U + V).ncard : ℝ) = (m : ℝ) ^ β) :
    (2 : ℝ) / 3 ≤ β ∧ (3 : ℝ) / 4 ≤ 1 / (2 - β) := by
  obtain ⟨u₀, hu₀, v₀, hv₀, -⟩ :=
    Set.mem_sub.mp (hsub_diff ⟨le_rfl, by exact_mod_cast (by omega : 1 ≤ m)⟩)
  have hfin_sum : (U + V).Finite := (Set.finite_Icc (1 : ℤ) (m : ℤ)).subset hsum_sub
  have hU_fin : U.Finite :=
    (hfin_sum.preimage (add_left_injective v₀).injOn).subset fun u hu ↦ Set.add_mem_add hu hv₀
  have hV_fin : V.Finite :=
    (hfin_sum.preimage (add_right_injective u₀).injOn).subset fun v hv ↦ Set.add_mem_add hu₀ hv
  classical
  let Uf : Finset ℤ := hU_fin.toFinset
  let Vf : Finset ℤ := hV_fin.toFinset
  have hm_le_sub : m ≤ (Uf - Vf).card := by
    have hsub_fin : Finset.Icc (1 : ℤ) (m : ℤ) ⊆ Uf - Vf := by
      rw [← Finset.coe_subset, Finset.coe_Icc, Finset.coe_sub, hU_fin.coe_toFinset,
        hV_fin.coe_toFinset]
      exact hsub_diff
    calc m = (Finset.Icc (1 : ℤ) (m : ℤ)).card := by rw [Int.card_Icc]; omega
      _ ≤ (Uf - Vf).card := Finset.card_le_card hsub_fin
  have hadd_card : ((Uf + Vf).card : ℝ) = (m : ℝ) ^ β := by
    rw [← Set.ncard_coe_finset, Finset.coe_add, hU_fin.coe_toFinset, hV_fin.coe_toFinset, hcard_sum]
  have hm_pow : (m : ℝ) ^ (2 : ℝ) ≤ (m : ℝ) ^ (3 * β) := by
    have hnat := (Nat.pow_le_pow_left hm_le_sub 2).trans (card_sub_sq_le_card_add_cube Uf Vf)
    have hreal : ((m : ℝ) ^ (2 : ℕ)) ≤ ((Uf + Vf).card : ℝ) ^ (3 : ℕ) := by exact_mod_cast hnat
    rw [hadd_card] at hreal
    calc (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (2 : ℕ) := by norm_cast
      _ ≤ ((m : ℝ) ^ β) ^ (3 : ℕ) := hreal
      _ = (m : ℝ) ^ (3 * β) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; ring_nf
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hβ_ge : (2 : ℝ) / 3 ≤ β := by linarith [(Real.rpow_le_rpow_left_iff hm_gt1).mp hm_pow]
  exact ⟨hβ_ge, by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith⟩

/-- Under the hypotheses of `prop_additive_to_tree`, `2 / 3 ≤ β` and `3 / 4 ≤ 1 / (2 - β)` hold
automatically (since `4 ≤ m ^ (1 - β)` and `0 < β < 1` force `4 ≤ m`). -/
theorem two_thirds_le_beta_of_prop_hypotheses {m : ℕ} (hm : 1 ≤ m) {U V : Set ℤ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsum_sub : U + V ⊆ Set.Icc (1 : ℤ) (m : ℤ))
    (hsub_diff : Set.Icc (1 : ℤ) (m : ℤ) ⊆ U - V)
    (hcard_sum : ((U + V).ncard : ℝ) = (m : ℝ) ^ β)
    (hm4 : 4 ≤ (m : ℝ) ^ (1 - β)) :
    (2 : ℝ) / 3 ≤ β ∧ (3 : ℝ) / 4 ≤ 1 / (2 - β) := by
  have hm4_nat : 4 ≤ m := by
    have hle := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)
      (by linarith : 1 - β ≤ 1)
    rw [Real.rpow_one] at hle
    exact_mod_cast le_trans hm4 hle
  exact two_thirds_le_beta_of_additive_cover (by omega) (by linarith) hsum_sub hsub_diff hcard_sum

end RuzsaLowerBound

end Papers.arxiv_2504_11656
