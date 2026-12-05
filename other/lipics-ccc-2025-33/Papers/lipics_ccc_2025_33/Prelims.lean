module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for "A Min-Entropy Approach to Multi-Party Communication Lower Bounds"

This module formalizes the general preliminary lemmas and shared density-restoring tools:
- **Lemma 1** (`pinsker_inequality`): Pinsker's inequality `D_TV(P, Q) ≤ √(1/2 D_KL(P ‖ Q))`
  (recalled from `PaperLib.Probability.two_mul_pmfTV_sq_le_pmfKL`).
- **Lemma 13 / Lemma 34** (`density_restoring_partition`): existence of a density-restoring
  partition (recalled from `PaperLib.CommunicationComplexity.exists_densityRestoringPartition`).
- **Proposition 14** (`prop_14_partition_log_bound`): for any partition `Z₁, ..., Z_T` of `Z`,
  `∑ i, (|Z_i| / |Z|) * log₂ |Z_i| ≥ log₂ |Z| - log₂ T`.
- **Lemma 15** (`lemma_15_dense_prod_inter_bound`): union/independence bound on `Pr[a ∈ ⋂ X_i]`
  for `ℓ` independent `(1 - 1 / (10 k log N))`-dense random variables.
- **Fact 23** (`fact_23_nih_leaf_rectangle`, `fact_23_oneWay_vertex_rectangle`): protocol tree
  nodes/leaves induce combinatorial product rectangles.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity PaperLib.Probability
open scoped BigOperators

/-! ### 1. Lemma 1 (Pinsker's Inequality) and Lemma 13 (Density-Restoring Partition) -/

/-- **Lemma 1** (Pinsker's inequality, `paper.md` line 44):
`D_TV(P, Q) ≤ √((1 / 2) D_KL(P ‖ Q))` when `P.support ⊆ Q.support`. -/
theorem pinsker_inequality {α : Type*} [Fintype α] {P Q : PMF α}
    (hsupp : P.support ⊆ Q.support) :
    pmfTV P Q ≤ Real.sqrt ((1 / 2 : ℝ) * pmfKL P Q) := by
  have hsq : pmfTV P Q ^ 2 ≤ (1 / 2 : ℝ) * pmfKL P Q := by
    have h := two_mul_pmfTV_sq_le_pmfKL hsupp
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Lemma 13 / Lemma 34** (Density-restoring partition, `paper.md` lines 254 & 978):
recalled from `PaperLib.CommunicationComplexity.exists_densityRestoringPartition`. -/
theorem density_restoring_partition {M N : ℕ} [NeZero N] (γ : ℝ)
    (J : Finset (Fin M)) (X : Finset (Fin M → Fin N))
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∉ J, x i = y i) :
    ∃ pieces : List (DensityPiece (Fin M) (Fin N)),
      IsDensityRestoringPartition N γ J X pieces :=
  exists_densityRestoringPartition γ J X hfix

/-! ### 2. Proposition 14 (Partition Logarithm Inequality) -/

/-- **Proposition 14** (`paper.md` line 269): for any finite partition `Z₁, ..., Z_T` of a
nonempty finite set `Z` (`T ≥ 1`),
`∑ i, (|Z_i| / |Z|) * log₂ |Z_i| ≥ log₂ |Z| - log₂ T`. -/
theorem prop_14_partition_log_bound {α : Type*} [DecidableEq α] {T : ℕ} (hT : 0 < T)
    (Z : Finset α) (hZ : Z.Nonempty) (parts : Fin T → Finset α)
    (hpart_nonempty : ∀ i, (parts i).Nonempty)
    (hpart_cov : (Finset.univ.biUnion parts) = Z)
    (hpart_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin T)) parts) :
    Real.logb 2 #Z - Real.logb 2 T ≤
      ∑ i : Fin T, ((#(parts i) : ℝ) / #Z) * Real.logb 2 #(parts i) := by
  have hsum_card : (∑ i : Fin T, (#(parts i) : ℝ)) = #Z := by
    have hdisj' : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin T)) : Set (Fin T)) parts :=
      fun i _ j _ hij => hpart_disj (Set.mem_univ i) (Set.mem_univ j) hij
    exact_mod_cast ((Finset.card_biUnion hdisj').symm.trans (congrArg Finset.card hpart_cov))
  have hZ_pos : (0 : ℝ) < #Z := Nat.cast_pos.mpr (Finset.card_pos.mpr hZ)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ i : Fin T,
      ((#(parts i) : ℝ) * T / #Z) - 1 ≤
        ((#(parts i) : ℝ) * T / #Z) * Real.log ((#(parts i) : ℝ) * T / #Z) := by
    intro i
    have hx_pos : (0 : ℝ) < (#(parts i) : ℝ) * T / #Z := by positivity
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hsimp : ((#(parts i) : ℝ) * T / #Z) * (((#(parts i) : ℝ) * T / #Z)⁻¹ - 1) =
        1 - (#(parts i) : ℝ) * T / #Z := by
      field_simp
    linarith
  have hsum_ge : 0 ≤ ∑ i : Fin T,
      ((#(parts i) : ℝ) * T / #Z) * Real.log ((#(parts i) : ℝ) * T / #Z) := by
    calc (0 : ℝ)
        = (∑ i : Fin T, ((#(parts i) : ℝ) * T / #Z)) - T := by
            rw [← Finset.sum_div, ← Finset.sum_mul, hsum_card]
            field_simp
            ring
      _ = ∑ i : Fin T, (((#(parts i) : ℝ) * T / #Z) - 1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin T,
            ((#(parts i) : ℝ) * T / #Z) * Real.log ((#(parts i) : ℝ) * T / #Z) :=
            Finset.sum_le_sum fun i _ => hterm i
  have hsplit : ∑ i : Fin T,
      ((#(parts i) : ℝ) * T / #Z) * Real.log ((#(parts i) : ℝ) * T / #Z) =
      T * (∑ i : Fin T, ((#(parts i) : ℝ) / #Z) * Real.log #(parts i)) -
        T * (Real.log #Z - Real.log T) := by
    have hrewrite : ∀ i : Fin T,
        ((#(parts i) : ℝ) * T / #Z) * Real.log ((#(parts i) : ℝ) * T / #Z) =
          T * (((#(parts i) : ℝ) / #Z) * Real.log #(parts i)) -
            ((#(parts i) : ℝ) * T / #Z) * (Real.log #Z - Real.log T) := by
      intro i
      have hi_pos : (0 : ℝ) < #(parts i) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hpart_nonempty i))
      rw [Real.log_div (mul_pos hi_pos hT_pos).ne' hZ_pos.ne',
        Real.log_mul hi_pos.ne' hT_pos.ne']
      ring
    simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hsum_card]
    field_simp
  have hln_ineq : Real.log #Z - Real.log T ≤
      ∑ i : Fin T, ((#(parts i) : ℝ) / #Z) * Real.log #(parts i) := by
    nlinarith [hT_pos]
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hln_ineq hlog2_pos.le

/-! ### 3. Lemma 15 (Dense Product Intersection Bound) -/

/-- Single-party union bound for a `γ`-dense set `X ⊆ (Fin M → Fin N)` with
`γ = 1 - 1 / (10 k ln N)`: for any `a : Fin N`, the fraction of `x ∈ X` containing `a` on `J`
is at most `(#J : ℝ) * (N : ℝ)⁻¹ * Real.exp (1 / (10 * k))`. -/
theorem dense_single_party_hit_le {k M N : ℕ} [NeZero N] (hk : 1 ≤ k) (hN : 2 ≤ N)
    {J : Finset (Fin M)} {X : Finset (Fin M → Fin N)} (hX : X.Nonempty)
    (hd : IsBlockwiseDense N (1 - 1 / (10 * (k : ℝ) * Real.log N)) J (flatProjPMF X hX J))
    (a : Fin N) :
    (#(X.filter fun x => ∃ j ∈ J, x j = a) : ℝ) / #X ≤
      (#J : ℝ) / N * (1 + 1 / (k : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hfilt_sub : (X.filter fun x => ∃ j ∈ J, x j = a) ⊆
      J.biUnion (fun j => X.filter fun x => x j = a) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨hxX, j, hjJ, hxa⟩ := hx
    exact ⟨j, hjJ, hxX, hxa⟩
  have hcard_le : (#(X.filter fun x => ∃ j ∈ J, x j = a) : ℝ) ≤
      ∑ j ∈ J, (#(X.filter fun x => x j = a) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hfilt_sub).trans Finset.card_biUnion_le
  have hcoord : ∀ j ∈ J,
      (#(X.filter fun x => x j = a) : ℝ) / #X ≤
        (N : ℝ) ^ (-(1 - 1 / (10 * (k : ℝ) * Real.log N))) :=
    fun j hj => flatProjPMF_singleton_le_rpow hX hd hj a
  have hrpow : (N : ℝ) ^ (-(1 - 1 / (10 * (k : ℝ) * Real.log N))) =
      (N : ℝ)⁻¹ * Real.exp (1 / (10 * (k : ℝ))) := by
    have hsplit : -(1 - 1 / (10 * (k : ℝ) * Real.log N)) =
        -1 + 1 / (10 * (k : ℝ) * Real.log N) := by ring
    rw [hsplit, Real.rpow_add hN_pos, Real.rpow_neg_one, Real.rpow_def_of_pos hN_pos]
    congr 1
    congr 1
    field_simp
  have hexp_le : Real.exp (1 / (10 * (k : ℝ))) ≤ 1 + 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    set t : ℝ := 1 / (10 * (k : ℝ))
    have ht_half : t ≤ 1 / 2 := by
      dsimp only [t]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hexp_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h1mt_pos : 0 < 1 - t := by linarith
    have hexp_inv : Real.exp t ≤ (1 - t)⁻¹ := by
      conv_lhs => rw [← neg_neg t, Real.exp_neg]
      exact inv_anti₀ h1mt_pos hexp_neg
    have hinv_le : (1 - t)⁻¹ ≤ 1 + 1 / (k : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ h1mt_pos]
      have hdiff : 1 / (k : ℝ) - t - t * (1 / (k : ℝ)) ≥ 0 := by
        dsimp only [t]
        have : 1 / (k : ℝ) - 1 / (10 * (k : ℝ)) - 1 / (10 * (k : ℝ)) * (1 / (k : ℝ)) =
            (9 * (k : ℝ) - 1) / (10 * (k : ℝ) ^ 2) := by
          field_simp
          ring
        rw [this]
        have : (0 : ℝ) ≤ 9 * (k : ℝ) - 1 := by linarith
        positivity
      nlinarith
    exact hexp_inv.trans hinv_le
  calc (#(X.filter fun x => ∃ j ∈ J, x j = a) : ℝ) / #X
      ≤ (∑ j ∈ J, (#(X.filter fun x => x j = a) : ℝ)) / #X :=
          div_le_div_of_nonneg_right hcard_le hX_pos.le
    _ = ∑ j ∈ J, (#(X.filter fun x => x j = a) : ℝ) / #X := Finset.sum_div _ _ _
    _ ≤ ∑ _j ∈ J, (N : ℝ) ^ (-(1 - 1 / (10 * (k : ℝ) * Real.log N))) :=
          Finset.sum_le_sum fun j hj => hcoord j hj
    _ = (#J : ℝ) * ((N : ℝ)⁻¹ * Real.exp (1 / (10 * (k : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hrpow]
    _ ≤ (#J : ℝ) * ((N : ℝ)⁻¹ * (1 + 1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (Nat.cast_nonneg _)
    _ = (#J : ℝ) / N * (1 + 1 / (k : ℝ)) := by ring

/-- **Lemma 15** (`paper.md` line 277): if `X₁, ..., X_ℓ` (`ℓ ≤ k`) are independent subsets
of `(Fin (M i) → Fin N)` that are `(1 - 1 / (10 k ln N))`-dense on `J_i` with
`#J_i ≤ c * N^{1 - α_i}` (`c ≥ 0`), then for any `a : Fin N`, the fraction of tuples
`(x_1, ..., x_ℓ) ∈ ∏_i X_i` where every `x_i` hits `a` on `J_i` is at most
`Real.exp 1 * c ^ ℓ / N ^ (∑ i, α i)`. -/
theorem lemma_15_dense_prod_inter_bound {k ℓ N : ℕ} [NeZero N] (hk : 1 ≤ k) (hℓ : ℓ ≤ k)
    (hN : 2 ≤ N) {M : Fin ℓ → ℕ} {J : ∀ i : Fin ℓ, Finset (Fin (M i))}
    {X : ∀ i : Fin ℓ, Finset (Fin (M i) → Fin N)} (hX : ∀ i, (X i).Nonempty)
    (hd : ∀ i, IsBlockwiseDense N (1 - 1 / (10 * (k : ℝ) * Real.log N)) (J i)
      (flatProjPMF (X i) (hX i) (J i)))
    {c : ℝ} (hc : 0 ≤ c) {α : Fin ℓ → ℝ}
    (hJ : ∀ i, (#(J i) : ℝ) ≤ c * (N : ℝ) ^ (1 - α i)) (a : Fin N) :
    (∏ i : Fin ℓ, ((#(X i |>.filter fun x => ∃ j ∈ J i, x j = a) : ℝ) / #(X i))) ≤
      Real.exp 1 * c ^ ℓ / (N : ℝ) ^ (∑ i : Fin ℓ, α i) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsingle : ∀ i : Fin ℓ,
      (#(X i |>.filter fun x => ∃ j ∈ J i, x j = a) : ℝ) / #(X i) ≤
        c * (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (-α i) := by
    intro i
    have h1 := dense_single_party_hit_le hk hN (hX i) (hd i) a
    have h2 : (#(J i) : ℝ) / N ≤ c * (N : ℝ) ^ (-α i) := by
      calc (#(J i) : ℝ) / N
          ≤ (c * (N : ℝ) ^ (1 - α i)) / N := div_le_div_of_nonneg_right (hJ i) hN_pos.le
        _ = c * ((N : ℝ) ^ (1 - α i) * (N : ℝ)⁻¹) := by ring
        _ = c * ((N : ℝ) ^ (1 - α i) * (N : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]
        _ = c * (N : ℝ) ^ (-α i) := by
            rw [← Real.rpow_add hN_pos]
            congr 2
            ring
    calc (#(X i |>.filter fun x => ∃ j ∈ J i, x j = a) : ℝ) / #(X i)
        ≤ (#(J i) : ℝ) / N * (1 + 1 / (k : ℝ)) := h1
      _ ≤ (c * (N : ℝ) ^ (-α i)) * (1 + 1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c * (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (-α i) := by ring
  have hprod_le :
      (∏ i : Fin ℓ, (#(X i |>.filter fun x => ∃ j ∈ J i, x j = a) : ℝ) / #(X i)) ≤
        ∏ i : Fin ℓ, (c * (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (-α i)) := by
    gcongr with i
    exact hsingle i
  have he_bound : (1 + 1 / (k : ℝ)) ^ ℓ ≤ Real.exp 1 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (k : ℝ))]
    calc (1 + 1 / (k : ℝ)) ^ ℓ
        ≤ (Real.exp (1 / (k : ℝ))) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) h1 ℓ
      _ = Real.exp ((ℓ : ℝ) / k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [div_le_one hk_pos]
          exact_mod_cast hℓ
  have hpow_eq : (∏ i : Fin ℓ, (N : ℝ) ^ (-α i)) = ((N : ℝ) ^ (∑ i : Fin ℓ, α i))⁻¹ := by
    rw [← Real.rpow_sum_of_pos hN_pos, Finset.sum_neg_distrib, Real.rpow_neg hN_pos.le]
  calc (∏ i : Fin ℓ, (#(X i |>.filter fun x => ∃ j ∈ J i, x j = a) : ℝ) / #(X i))
      ≤ ∏ i : Fin ℓ, (c * (1 + 1 / (k : ℝ)) * (N : ℝ) ^ (-α i)) := hprod_le
    _ = (c * (1 + 1 / (k : ℝ))) ^ ℓ * ∏ i : Fin ℓ, (N : ℝ) ^ (-α i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = c ^ ℓ * (1 + 1 / (k : ℝ)) ^ ℓ * ((N : ℝ) ^ (∑ i : Fin ℓ, α i))⁻¹ := by
        rw [mul_pow, hpow_eq]
    _ ≤ c ^ ℓ * Real.exp 1 * ((N : ℝ) ^ (∑ i : Fin ℓ, α i))⁻¹ := by
        gcongr
    _ = Real.exp 1 * c ^ ℓ / (N : ℝ) ^ (∑ i : Fin ℓ, α i) := by ring

/-! ### 4. Fact 23 (Protocol Tree Rectangles) -/

/-- **Fact 23** (`paper.md` line 636): every leaf of an `NIHProtocol` corresponds to a product
rectangle on which the protocol output is constant (recalled from
`PaperLib.CommunicationComplexity.NIHProtocol.isRectangle_leafSet`). -/
theorem fact_23_nih_leaf_rectangle {t : ℕ} {X : Fin t → Type*} {Z : Type*}
    (P : NIHProtocol X Z) (ℓ : Fin P.leafCount) :
    IsProductRectangle {x | P.leaf x = ℓ} ∧ ∀ x, P.leaf x = ℓ → P.run x = P.leafValue ℓ :=
  P.isRectangle_leafSet ℓ

/-- Predicate that input `x` follows bit-path `path` from the root of `P : OneWayTree k X Z i`. -/
@[expose] def OneWayTree.Reaches {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    {i : ℕ} → OneWayTree k X Z i → List Bool → (∀ j : Fin k, X j) → Prop
  | _, _, [], _ => True
  | _, .output _ _, _ :: _, _ => False
  | _, .nextParty _ cont, path, x => cont.Reaches path x
  | i, .send hi bit b0 b1, b :: rest, x =>
      bit (x ⟨i, hi⟩) = b ∧ (if b then b1 else b0).Reaches rest x

/-- Coordinate acceptance sets along a path in a `OneWayTree k X Z i`. -/
@[expose] def OneWayTree.rootRect {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    {i : ℕ} → OneWayTree k X Z i → List Bool → ∀ j : Fin k, Set (X j)
  | _, .output _ _, [], _ => Set.univ
  | _, .output hk _, _ :: _, j => if j = ⟨0, hk⟩ then ∅ else Set.univ
  | _, .nextParty _ cont, path, j => cont.rootRect path j
  | _, .send _ _ _ _, [], _ => Set.univ
  | i, .send hi bit b0 b1, b :: rest, j =>
      let restSet := if b then b1.rootRect rest j else b0.rootRect rest j
      if h : j = ⟨i, hi⟩ then
        restSet ∩ {x | bit (h ▸ x) = b}
      else
        restSet

/-- An input `x` reaches the node at bit-path `path` in `P` iff every coordinate `x j` lies in
`P.rootRect path j`. -/
theorem OneWayTree.reaches_iff_mem_rootRect {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    ∀ {i : ℕ} (P : OneWayTree k X Z i) (path : List Bool) (x : ∀ j : Fin k, X j),
      P.Reaches path x ↔ ∀ j : Fin k, x j ∈ P.rootRect path j := by
  intro i P
  induction P with
  | output hk out =>
      intro path x
      cases path with
      | nil => simp [OneWayTree.Reaches, OneWayTree.rootRect]
      | cons b rest =>
          simp only [OneWayTree.Reaches, OneWayTree.rootRect, false_iff, not_forall]
          exact ⟨⟨0, hk⟩, by simp⟩
  | nextParty hi cont ih =>
      intro path x
      cases path with
      | nil => simpa [OneWayTree.Reaches, OneWayTree.rootRect] using ih [] x
      | cons b rest => simpa [OneWayTree.Reaches, OneWayTree.rootRect] using ih (b :: rest) x
  | send hi bit b0 b1 ih0 ih1 =>
      intro path x
      cases path with
      | nil => simp [OneWayTree.Reaches, OneWayTree.rootRect]
      | cons b rest =>
          cases b
          · simp only [OneWayTree.Reaches, OneWayTree.rootRect, Bool.false_eq_true, ↓reduceIte]
            rw [ih0 rest x]
            constructor
            · rintro ⟨hbit, hrest⟩ j
              split_ifs with h
              · have hmem := hrest j
                subst h
                exact ⟨hmem, hbit⟩
              · exact hrest j
            · intro hall
              refine ⟨?_, fun j => ?_⟩
              · have h0 := hall ⟨_, hi⟩
                simp only [↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at h0
                exact h0.2
              · have hj := hall j
                split_ifs at hj with h
                · exact hj.1
                · exact hj
          · simp only [OneWayTree.Reaches, OneWayTree.rootRect, ↓reduceIte]
            rw [ih1 rest x]
            constructor
            · rintro ⟨hbit, hrest⟩ j
              split_ifs with h
              · have hmem := hrest j
                subst h
                exact ⟨hmem, hbit⟩
              · exact hrest j
            · intro hall
              refine ⟨?_, fun j => ?_⟩
              · have h0 := hall ⟨_, hi⟩
                simp only [↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at h0
                exact h0.2
              · have hj := hall j
                split_ifs at hj with h
                · exact hj.1
                · exact hj

/-- **Fact 23** (One-way protocol vertex rectangle, `paper.md` line 636): the set of inputs
reaching any node at bit-path `path` in a `OneWayTree` is a combinatorial product rectangle. -/
theorem fact_23_oneWay_vertex_rectangle {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    ∀ {i : ℕ} (P : OneWayTree k X Z i) (path : List Bool),
      IsProductRectangle {x : ∀ j, X j | P.Reaches path x}
  | _, P, path => ⟨P.rootRect path, by
      ext x
      simpa [Set.mem_pi] using P.reaches_iff_mem_rootRect path x⟩

end Papers.lipics_ccc_2025_33
